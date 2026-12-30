import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1

/-! Proof of `H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2` (Fano7 with two degree-1 vertices). -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace E19H4H3H4H2R1H4R1H2

open E19NineStar

abbrev Pt := Fin 12
abbrev Blk := Finset Pt
abbrev Spc := Finset Blk
abbrev Col7 := Fin 7

abbrev TriplesLocal (M : Spc) : Spc := M.filter fun a => 3 ≤ a.card
abbrev PairsLocal (M : Spc) : Spc := M.filter fun a => a.card = 2

lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hy' : y ∈ e.erase x := hy ▸ mem_singleton_self y
  refine ⟨y, (mem_erase.mp hy').1, ?_⟩
  ext v
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hv
    by_cases hvx : v = x
    · exact Or.inl hvx
    · right
      have : v ∈ e.erase x := mem_erase.mpr ⟨hvx, hv⟩
      rw [hy] at this
      exact mem_singleton.mp this
  · rintro (rfl | rfl)
    · exact hx
    · exact (mem_erase.mp hy').2

lemma pair_comm (u v : Pt) : ({u, v} : Blk) = {v, u} := by
  ext w; simp [or_comm]

lemma triples_complete {T : Spc} (hT : Packing T) :
    TriplesLocal (complete T) = T := by
  ext a
  simp only [TriplesLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨ha | ha, h3⟩
    · exact ha
    · have h2 := (mem_powersetCard.mp ha.1).2
      omega
  · intro ha
    exact ⟨Or.inl ha, by rw [Packing.size hT a ha]⟩

lemma mem_pairs_complete {T : Spc} (hT : Packing T) {u v : Pt} (huv : u ≠ v) :
    ({u, v} : Blk) ∈ PairsLocal (complete T) ↔ ∀ t ∈ T, ¬ (u ∈ t ∧ v ∈ t) := by
  simp only [PairsLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨hTmem | ⟨_, hmiss⟩, _⟩
    · have := Packing.size hT {u, v} hTmem
      rw [card_pair huv] at this
      omega
    · intro t ht ⟨hut, hvt⟩
      have hsubt : ({u, v} : Blk) ⊆ t := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact hmiss t ht hsubt
  · intro hmiss
    refine ⟨Or.inr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩, ?_⟩, card_pair huv⟩
    intro t ht hsub
    exact hmiss t ht ⟨hsub (mem_insert_self u {v}), hsub (mem_insert_of_mem (mem_singleton_self v))⟩

lemma complete_size {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, 2 ≤ a.card := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]; omega
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]

lemma complete_upper {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, a.card ≤ 3 := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]; omega

lemma complete_linear {T : Spc} (hT : Packing T) :
    ∀ a ∈ complete T, ∀ b ∈ complete T, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hne
  rcases mem_union.mp ha with haT | haP <;> rcases mem_union.mp hb with hbT | hbP
  · exact Packing.linear hT a haT b hbT hne
  · obtain ⟨hp1, hmiss⟩ := mem_filter.mp hbP
    have hcard : b.card = 2 := (mem_powersetCard.mp hp1).2
    by_contra! h2
    have heq : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hmiss a haT (heq ▸ inter_subset_left)
  · obtain ⟨hp1, hmiss⟩ := mem_filter.mp haP
    have hcard : a.card = 2 := (mem_powersetCard.mp hp1).2
    by_contra! h2
    have heq : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hmiss b hbT (heq ▸ inter_subset_right)
  · have hca : a.card = 2 := (mem_powersetCard.mp (mem_filter.mp haP).1).2
    have hcb : b.card = 2 := (mem_powersetCard.mp (mem_filter.mp hbP).1).2
    by_contra! h2
    have h1 : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2' : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h1.symm.trans h2')

lemma complete_cover {T : Spc} :
    ∀ u v : Pt, u ≠ v → ∃ a ∈ complete T, u ∈ a ∧ v ∈ a := by
  intro u v huv
  by_cases hex : ∃ t ∈ T, ({u, v} : Blk) ⊆ t
  · obtain ⟨t, ht, hsub⟩ := hex
    exact ⟨t, mem_union_left _ ht, hsub (by simp), hsub (by simp)⟩
  · push Not at hex
    refine ⟨{u, v}, mem_union_right _ (mem_filter.mpr ⟨?_, hex⟩), by simp, by simp⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩

lemma pair_deg_complete {T : Spc} (hT : Packing T) (v : Pt) :
    d (PairsLocal (complete T)) v + 2 * d T v = 11 := by
  have h := pair_degree_eq (complete_size hT) (complete_linear hT) complete_cover (complete_upper hT) v
  have ht : TriplesLocal (complete T) = T := triples_complete hT
  simpa only [PairsLocal, TriplesLocal, ht] using h

/-- Compatibility of a 7-color matching family `N : Col7 → Spc` with a proper 7-coloring `c` of `T`. -/
structure Compat7 (T : Spc) (c : ↑T → Col7) (N : Col7 → Spc) : Prop where
  sub : ∀ i, N i ⊆ PairsLocal (complete T)
  match_ : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoid : ∀ A : ↑T, ∀ e ∈ N (c A), Disjoint A.1 e
  disj : ∀ i j, i ≠ j → Disjoint (N i) (N j)

abbrev usedEdges (N : Col7 → Spc) : Spc := (univ : Finset Col7).biUnion N
abbrev degN (N : Col7 → Spc) (v : Pt) : ℕ := d (usedEdges N) v

/-- Bridge from `Compat7` with `degN N x ≥ 4` and `∀ y, d T y = 2 → degN N y ≥ 3`
to `SaturatedRecovery T` (using the star-forest theorem on `B₇ ⊆ {x} ∪ H`). -/

theorem hall_defect {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Inhabited α]
    (F : Finset ι) (A : ι → Finset α) (t : ℕ) (ht : t ≤ F.card)
    (hhall : ∀ S ⊆ F, S.card + t ≤ F.card + (S.biUnion A).card) :
    ∃ (K : Finset ι), K ⊆ F ∧ K.card = t ∧
      ∃ f : ι → α, Set.InjOn f (K : Set ι) ∧ ∀ i ∈ K, f i ∈ A i := by
  let d := F.card - t
  let A' : ↑F → Finset (α ⊕ Fin d) := fun i =>
    (A i.1).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr
  have hcond : ∀ s : Finset ↑F, s.card ≤ (s.biUnion A').card := by
    intro s
    let S : Finset ι := s.image Subtype.val
    have hSF : S ⊆ F := fun i hi => by obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact a.2
    have hScard : S.card = s.card := card_image_of_injective _ Subtype.val_injective
    by_cases hse : s = ∅
    · subst hse; simp
    · have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr hse
      have heq : s.biUnion A' =
          (S.biUnion A).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr := by
        ext z
        simp only [mem_biUnion, A', S, mem_union, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, his, ⟨a, ha, rfl⟩ | ⟨k, rfl⟩⟩
          · exact Or.inl ⟨a, ⟨i.1, ⟨i, his, rfl⟩, ha⟩, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨a, ⟨j, ⟨i, his, rfl⟩, ha⟩, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨i, his, Or.inl ⟨a, ha, rfl⟩⟩
          · obtain ⟨i, his⟩ := hsne
            exact ⟨i, his, Or.inr ⟨k, rfl⟩⟩
      rw [heq, card_union_of_disjoint]
      · rw [card_image_of_injective _ Sum.inl_injective,
          card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
        have := hhall S hSF
        omega
      · rw [disjoint_left]
        intro z hz1 hz2
        obtain ⟨a, _, rfl⟩ := mem_image.mp hz1
        obtain ⟨k, _, h⟩ := mem_image.mp hz2
        exact Sum.inl_ne_inr h.symm
  obtain ⟨g, hginj, hgam⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective A').mp hcond
  let K0 : Finset ↑F := univ.filter fun i => (g i).isLeft
  let K1 : Finset ↑F := univ.filter fun i => ¬ (g i).isLeft
  have hK1_le : K1.card ≤ d := by
    have hsub : K1.image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hnl := (mem_filter.mp hi).2
      cases hg : g i with
      | inl a => rw [hg] at hnl; simp at hnl
      | inr k => exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hginj, card_image_of_injective _ Sum.inr_injective,
      card_univ, Fintype.card_fin] at h1
    exact h1
  have hK0_ge : t ≤ K0.card := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset ↑F)) (p := fun i => (g i).isLeft)
    change K0.card + K1.card = (univ : Finset ↑F).card at hsp
    rw [card_univ, Fintype.card_coe] at hsp
    omega
  obtain ⟨K', hK'K0, hK't⟩ := exists_subset_card_eq hK0_ge
  let K : Finset ι := K'.image Subtype.val
  have hKF : K ⊆ F := fun i hi => by obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact a.2
  have hKt : K.card = t := by rw [card_image_of_injective _ Subtype.val_injective, hK't]
  let f : ι → α := fun i =>
    if hi : i ∈ F then match g ⟨i, hi⟩ with | Sum.inl a => a | Sum.inr _ => default else default
  have hgl : ∀ i (hi : i ∈ K), g ⟨i, hKF hi⟩ = Sum.inl (f i) := fun i hi => by
    obtain ⟨a, haK', haeq⟩ := mem_image.mp hi
    have ha_eq : a = ⟨i, hKF hi⟩ := Subtype.ext haeq
    have hl : (g ⟨i, hKF hi⟩).isLeft := ha_eq ▸ (mem_filter.mp (hK'K0 haK')).2
    dsimp only [f]
    rw [dif_pos (hKF hi)]
    cases hg : g ⟨i, hKF hi⟩ with
    | inl v => simp
    | inr k => rw [hg] at hl; simp at hl
  refine ⟨K, hKF, hKt, f, ?_, ?_⟩
  · intro i hi j hj heq
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have hgi : g ⟨i, hKF hi'⟩ = g ⟨j, hKF hj'⟩ := by rw [hgl i hi', hgl j hj', heq]
    exact congrArg Subtype.val (hginj hgi)
  · intro i hi
    have hmem : Sum.inl (f i) ∈ A' ⟨i, hKF hi⟩ := hgl i hi ▸ hgam ⟨i, hKF hi⟩
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨a, ha, heq⟩ := mem_image.mp h1
      exact Sum.inl.inj heq ▸ ha
    · obtain ⟨k, _, heq⟩ := mem_image.mp h2
      exact absurd heq (Sum.inl_ne_inr.symm)

/-- Triples of color `i`. -/
abbrev colClass {T : Spc} (c : ↑T → Col7) (i : Col7) : Spc :=
  (T.attach.filter fun A => c A = i).image Subtype.val

/-- Vertices covered by triples of color `i`. -/
abbrev covV {T : Spc} (c : ↑T → Col7) (i : Col7) : Blk :=
  (colClass c i).biUnion id

/-- Vertices uncovered by triples of color `i`. -/
abbrev uncV {T : Spc} (c : ↑T → Col7) (i : Col7) : Blk :=
  univ \ covV c i

/-- Pair-neighbors of `v` in `complete T`. -/
abbrev pNbr (T : Spc) (v : Pt) : Blk :=
  univ.filter fun w => w ≠ v ∧ ∀ t ∈ T, ¬ (v ∈ t ∧ w ∈ t)

/-- Free colors of `v` under `c`. -/
abbrev freeC {T : Spc} (c : ↑T → Col7) (v : Pt) : Finset Col7 :=
  univ.filter fun i => v ∈ uncV c i

lemma mem_colClass {T : Spc} {c : ↑T → Col7} {i : Col7} {t : Blk} :
    t ∈ colClass c i ↔ ∃ h : t ∈ T, c ⟨t, h⟩ = i := by
  simp only [colClass, mem_image, mem_filter, mem_attach, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, hci, rfl⟩; exact ⟨ha, hci⟩
  · rintro ⟨ht, hci⟩; exact ⟨⟨t, ht⟩, hci, rfl⟩

lemma card_colClass {T : Spc} (c : ↑T → Col7) (i : Col7) :
    (colClass c i).card = (T.attach.filter fun A => c A = i).card :=
  card_image_of_injective _ Subtype.val_injective

lemma mem_covV {T : Spc} {c : ↑T → Col7} {i : Col7} {v : Pt} :
    v ∈ covV c i ↔ ∃ A : ↑T, c A = i ∧ v ∈ A.1 := by
  simp only [covV, mem_biUnion, id_eq, mem_colClass]
  constructor
  · rintro ⟨t, ⟨ht, hci⟩, hvt⟩; exact ⟨⟨t, ht⟩, hci, hvt⟩
  · rintro ⟨⟨t, ht⟩, hci, hvt⟩; exact ⟨t, ⟨ht, hci⟩, hvt⟩

lemma mem_uncV {T : Spc} {c : ↑T → Col7} {i : Col7} {v : Pt} :
    v ∈ uncV c i ↔ ∀ A : ↑T, c A = i → v ∉ A.1 := by
  simp [uncV, mem_sdiff]


lemma card_pNbr {T : Spc} (hT : Packing T) (v : Pt) :
    (pNbr T v).card + 2 * d T v = 11 := by
  have heq : (pNbr T v).card = d (PairsLocal (complete T)) v := by
    let f : Pt → Blk := fun w => {v, w}
    have hinj : Set.InjOn f (pNbr T v : Set Pt) := by
      intro w1 hw1 w2 hw2 hfeq
      have h1 : w1 ≠ v := (mem_filter.mp (Finset.mem_coe.mp hw1)).2.1
      have h2 : w2 ≠ v := (mem_filter.mp (Finset.mem_coe.mp hw2)).2.1
      have hfeq' : ({v, w1} : Blk) = {v, w2} := hfeq
      have hmem : w1 ∈ ({v, w2} : Blk) := hfeq' ▸ mem_insert_of_mem (mem_singleton_self w1)
      rcases mem_insert.mp hmem with h | h
      · exact (h1 h).elim
      · exact mem_singleton.mp h
    have himg : (pNbr T v).image f = (PairsLocal (complete T)).filter fun e => v ∈ e := by
      ext e
      simp only [mem_image, mem_filter, pNbr, mem_univ, true_and, f]
      constructor
      · rintro ⟨w, ⟨hwv, hmiss⟩, rfl⟩
        have hP := (mem_pairs_complete hT hwv.symm).mpr hmiss
        exact ⟨mem_filter.mp hP, mem_insert_self v {w}⟩
      · rintro ⟨heP, hve⟩
        have heP' : e ∈ PairsLocal (complete T) := mem_filter.mpr heP
        obtain ⟨w, hwv, rfl⟩ := pair_other heP.2 hve
        exact ⟨w, ⟨hwv, (mem_pairs_complete hT hwv.symm).mp heP'⟩, rfl⟩
    rw [← card_image_of_injOn hinj, himg]
  rw [heq]
  exact pair_deg_complete hT v

/-- Empty `Compat7`. -/
lemma compat7_empty {T : Spc} (c : ↑T → Col7) : Compat7 T c (fun _ => ∅) :=
  ⟨fun _ => empty_subset _, fun _ _ ha => (notMem_empty _ ha).elim,
   fun _ _ he => (notMem_empty _ he).elim, fun _ _ _ => disjoint_empty_left _⟩

/-- Vertices already matched in color `i` of `N`. -/
abbrev usedV (N : Col7 → Spc) (i : Col7) : Blk := (N i).biUnion id

/-- Insert one edge `{u, v}` into color `i` of `N`. -/
def addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) : Col7 → Spc :=
  fun j => if j = i then insert ({u, v} : Blk) (N i) else N j

lemma compat7_addEdge {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) {i : Col7} {u v : Pt}
    (huv : u ≠ v) (hp : v ∈ pNbr T u)
    (huU : u ∈ uncV c i) (hvU : v ∈ uncV c i)
    (huM : u ∉ usedV N i) (hvM : v ∉ usedV N i)
    (hnew : ({u, v} : Blk) ∉ usedEdges N) :
    Compat7 T c (addEdge N i u v) := by
  have heP : ({u, v} : Blk) ∈ PairsLocal (complete T) :=
    (mem_pairs_complete hT huv).mpr (mem_filter.mp hp).2.2
  have hdisj_Ni : ∀ b ∈ N i, Disjoint ({u, v} : Blk) b := by
    intro b hb
    rw [disjoint_left]
    intro w hw hwb
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact huM (mem_biUnion.mpr ⟨b, hb, hwb⟩)
    · exact hvM (mem_biUnion.mpr ⟨b, hb, hwb⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [addEdge]
    split_ifs with hji
    · exact insert_subset heP (hN.sub i)
    · exact hN.sub j
  · intro j a ha b hb hab
    dsimp only [addEdge] at ha hb
    split_ifs at ha hb with hji
    · rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hdisj_Ni b hb'
      · exact (hdisj_Ni a ha').symm
      · exact hN.match_ i a ha' b hb' hab
    · exact hN.match_ j a ha b hb hab
  · intro A e he
    dsimp only [addEdge] at he
    split_ifs at he with hci
    · rcases mem_insert.mp he with rfl | he'
      · rw [disjoint_right]
        intro w hw hwA
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_uncV.mp huU A hci hwA
        · exact mem_uncV.mp hvU A hci hwA
      · exact hN.avoid A e (hci.symm ▸ he')
    · exact hN.avoid A e he
  · intro j1 j2 hne
    dsimp only [addEdge]
    split_ifs with h1 h2 h3
    · exact (hne (h1.trans h2.symm)).elim
    · rw [disjoint_insert_left]
      exact ⟨fun h => hnew (mem_biUnion.mpr ⟨j2, mem_univ _, h⟩), hN.disj i j2 (h1 ▸ hne)⟩
    · rw [disjoint_insert_right]
      exact ⟨fun h => hnew (mem_biUnion.mpr ⟨j1, mem_univ _, h⟩), hN.disj j1 i (by intro heq; exact hne (heq.trans h3.symm))⟩
    · exact hN.disj j1 j2 hne

lemma usedEdges_addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) :
    usedEdges (addEdge N i u v) = insert ({u, v} : Blk) (usedEdges N) := by
  ext e
  simp only [usedEdges, addEdge, mem_biUnion, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with hji
    · rcases mem_insert.mp hj with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr ⟨i, h'⟩
    · exact Or.inr ⟨j, hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨i, by simp⟩
    · refine ⟨j, ?_⟩
      split_ifs with hji
      · exact mem_insert_of_mem (hji ▸ hj)
      · exact hj

lemma degN_addEdge_le (N : Col7 → Spc) (i : Col7) (u v w : Pt) :
    degN N w ≤ degN (addEdge N i u v) w := by
  unfold degN d
  rw [usedEdges_addEdge]
  exact card_le_card (filter_subset_filter _ (subset_insert _ _))

lemma degN_addEdge_inc (N : Col7 → Spc) (i : Col7) {u v : Pt}
    (hnew : ({u, v} : Blk) ∉ usedEdges N) :
    degN (addEdge N i u v) u = degN N u + 1 ∧ degN (addEdge N i u v) v = degN N v + 1 := by
  constructor <;> {
    unfold degN d
    rw [usedEdges_addEdge, filter_insert]
    simp only [mem_insert, mem_singleton, true_or, or_true, ↓reduceIte]
    rw [card_insert_of_notMem (fun h => hnew (mem_filter.mp h).1)]
  }

/-- Insert a star `{{u, f i} | i ∈ K}` into `N` across colors `K`. -/
def addStar (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) : Col7 → Spc :=
  fun i => if i ∈ K then insert ({u, f i} : Blk) (N i) else N i


lemma recovery_of_hard_star {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Col7 → Spc} (hN : Compat7 T c N)
    (hdeg : ∀ v : Pt, d T v = 1 → 4 ≤ degN N v)
    (hdeg2 : ∀ v : Pt, d T v = 2 → 2 ≤ degN N v)
    (v0 : Pt)
    (hstar : ∀ u v : Pt, u ≠ v → v ∈ pNbr T u → ({u, v} : Blk) ∉ usedEdges N →
      d (PairsLocal (complete T) \ usedEdges N) u = 5 →
      d (PairsLocal (complete T) \ usedEdges N) v = 5 →
      d T u + d T v ≤ 5 → u = v0 ∨ v = v0) :
    SaturatedRecovery T := by
  have htrip : TriplesLocal (complete T) = T := triples_complete hT
  have htrip_mem : ∀ a, a ∈ TriplesLocal (complete T) → a ∈ T := fun a ha => htrip ▸ ha
  let c' : ↑(TriplesLocal (complete T)) → Col7 := fun A => c ⟨A.1, htrip_mem A.1 A.2⟩
  have hc' : ∀ A B : ↑(TriplesLocal (complete T)), A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B := fun A B hne hmeet =>
    hc ⟨A.1, htrip_mem A.1 A.2⟩ ⟨B.1, htrip_mem B.1 B.2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
  let P := PairsLocal (complete T)
  let U := usedEdges N
  let E := P \ U
  have hU_sub : U ⊆ P := fun e he => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN.sub i hi
  have hsplit : ∀ v : Pt, d E v + degN N v = d P v := fun v => by
    have h := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => v ∈ e) hU_sub)
    have heq : (P.filter fun e => v ∈ e) \ (U.filter fun e => v ∈ e) = E.filter (fun e => v ∈ e) := by
      ext e; simp only [E, mem_sdiff, mem_filter]; tauto
    rwa [heq] at h
  have hdE_le5 : ∀ v : Pt, d E v ≤ 5 := fun v => by
    have hsp := hsplit v
    have hpd := pair_deg_complete hT v
    change d P v + 2 * d T v = 11 at hpd
    have hfull := Packing.full hT v
    by_cases h1 : d T v = 1; have := hdeg v h1; omega
    by_cases h2 : d T v = 2; have := hdeg2 v h2; omega
    omega
  refine ⟨7, by decide, c', N, hc', hN.sub, hN.match_, fun A e he => hN.avoid ⟨A.1, htrip_mem A.1 A.2⟩ e he, hN.disj, ?_, ?_⟩
  · intro v; change d E v ≤ 12 - 7; have := hdE_le5 v; omega
  · intro B hB hBn
    change B ⊆ univ.filter (fun v => d E v = 5) at hB
    change ∃ v ∈ B, (E.filter fun e => v ∈ e ∧ e ⊆ B ∧ 2 + ∑ z ∈ e, d T z ≤ 7).card ≤ 1
    by_cases hB1 : B.card ≤ 1
    · obtain ⟨w, hwB⟩ := hBn
      refine ⟨w, hwB, ?_⟩
      have hemp : (E.filter fun e => w ∈ e ∧ e ⊆ B ∧ 2 + ∑ z ∈ e, d T z ≤ 7) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun e he => by
          obtain ⟨heE, _, heB, _⟩ := mem_filter.mp he
          have h2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
          have := card_le_card heB; omega
      rw [hemp, card_empty]; omega
    · have hge2 : 1 < B.card := by omega
      obtain ⟨w, hwB, hwv0⟩ : ∃ w ∈ B, w ≠ v0 := by
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hge2
        by_cases ha0 : a = v0
        · exact ⟨b, hb, fun h => hab (ha0.trans h.symm)⟩
        · exact ⟨a, ha, ha0⟩
      refine ⟨w, hwB, ?_⟩
      have hsub : (E.filter fun e => w ∈ e ∧ e ⊆ B ∧ 2 + ∑ z ∈ e, d T z ≤ 7) ⊆ {({w, v0} : Blk)} := by
        intro e he
        obtain ⟨heE, hwe, heB, hsum⟩ := mem_filter.mp he
        obtain ⟨heP, henU⟩ := mem_sdiff.mp heE
        have h2 : e.card = 2 := (mem_filter.mp heP).2
        obtain ⟨z, hzw, rfl⟩ := pair_other h2 hwe
        rw [sum_pair hzw.symm] at hsum
        have hw5 : d E w = 5 := (mem_filter.mp (hB hwB)).2
        have hz5 : d E z = 5 := (mem_filter.mp (hB (heB (by simp)))).2
        have hz_pn : z ∈ pNbr T w :=
          mem_filter.mpr ⟨mem_univ z, hzw, (mem_pairs_complete hT hzw.symm).mp heP⟩
        have hdisj := hstar w z hzw.symm hz_pn henU hw5 hz5 (by omega)
        rcases hdisj with hw0 | hz0
        · exact absurd hw0 hwv0
        · rw [hz0]; exact mem_singleton_self _
      exact (card_le_card hsub).trans (by simp)



/- ## Section 1: Fano 7-clique structure -/

private lemma deg_T_le_five {T : Spc} (hT : Packing T) (v : Pt) : d T v ≤ 5 := by
  have h := pair_deg_complete hT v
  omega

private lemma fano_structure {T F : Spc} (hT : Packing T)
    (hFT : F ⊆ T) (hF7 : F.card = 7)
    (hFint : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) :
    let W7 := F.biUnion id
    let U5 := (univ : Blk) \ W7
    W7.card = 7 ∧ U5.card = 5 ∧
    (∀ w ∈ W7, d F w = 3) ∧
    (∀ w ∈ W7, 3 ≤ d T w) ∧
    (∀ w1 ∈ W7, ∀ w2 ∈ W7, w1 ≠ w2 → ∃ a ∈ F, w1 ∈ a ∧ w2 ∈ a) ∧
    (∀ t ∈ T \ F, (t ∩ W7).card ≤ 1) := by
  intro W7 U5
  have hF3 : ∀ a ∈ F, a.card = 3 := fun a ha => Packing.size hT a (hFT ha)
  have hdF_le3 : ∀ w : Pt, d F w ≤ 3 := by
    intro w
    by_contra h4
    push Not at h4
    have hlt : d F w < F.card := by
      have := deg_T_le_five hT w
      have hmono : d F w ≤ d T w := card_le_card (filter_subset_filter _ hFT)
      omega
    obtain ⟨a, haF, hwa⟩ : ∃ a ∈ F, w ∉ a := by
      have hpos : 0 < (F \ F.filter (fun b => w ∈ b)).card := by
        have := card_sdiff_add_card_eq_card (filter_subset (fun b : Blk => w ∈ b) F)
        change (F \ F.filter (fun b => w ∈ b)).card + d F w = F.card at this
        omega
      obtain ⟨a, ha⟩ := card_pos.mp hpos
      exact ⟨a, (mem_sdiff.mp ha).1, fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)⟩
    have hex : ∀ b ∈ F.filter (fun b => w ∈ b), ∃ z ∈ a, z ∈ b := fun b hb => by
      have hbF := (mem_filter.mp hb).1
      have hne : a ≠ b := fun h => hwa (h ▸ (mem_filter.mp hb).2)
      obtain ⟨z, hz⟩ := hFint a haF b hbF hne
      exact ⟨z, (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    let pick : Blk → Pt := fun b =>
      if h : b ∈ F.filter (fun b => w ∈ b) then (hex b h).choose else w
    have hmap : Set.MapsTo pick ↑(F.filter fun b => w ∈ b) ↑a := fun b hb => by
      have hb' := mem_coe.mp hb; dsimp only [pick]; rw [dif_pos hb']
      exact (hex b hb').choose_spec.1
    have hinj : Set.InjOn pick ↑(F.filter fun b => w ∈ b) := fun b1 hb1 b2 hb2 heq => by
      by_contra hne
      have hb1F := (mem_filter.mp hb1).1
      have hb2F := (mem_filter.mp hb2).1
      have hw1 := (mem_filter.mp hb1).2
      have hw2 := (mem_filter.mp hb2).2
      have hz1 : pick b1 ∈ a ∧ pick b1 ∈ b1 := by
        have hb1' := mem_coe.mp hb1; dsimp only [pick]; rw [dif_pos hb1']; exact (hex b1 hb1').choose_spec
      have hz2 : pick b2 ∈ a ∧ pick b2 ∈ b2 := by
        have hb2' := mem_coe.mp hb2; dsimp only [pick]; rw [dif_pos hb2']; exact (hex b2 hb2').choose_spec
      have hzw : pick b1 ≠ w := fun h => hwa (h ▸ hz1.1)
      have hsub : ({w, pick b1} : Blk) ⊆ b1 ∩ b2 := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_inter.mpr ⟨hw1, hw2⟩
        · exact mem_inter.mpr ⟨hz1.2, heq ▸ hz2.2⟩
      have h2 : 2 ≤ (b1 ∩ b2).card := by
        have := card_le_card hsub
        rw [card_pair hzw.symm] at this; exact this
      have h1 := Packing.linear hT b1 (hFT hb1F) b2 (hFT hb2F) hne
      omega
    have hle := card_le_card_of_injOn pick hmap hinj
    have ha3 := hF3 a haF
    change d F w ≤ a.card at hle
    omega
  have hdF_eq3 : ∀ w ∈ W7, d F w = 3 := by
    intro w hwW
    obtain ⟨a, haF, hwa⟩ := mem_biUnion.mp hwW
    have hsum : (F.erase a).card = ∑ v ∈ a, ((F.erase a).filter fun b => v ∈ b).card := by
      have hmaps : ∀ b ∈ F.erase a, ∃! v ∈ a, b ∈ (F.erase a).filter (fun c => v ∈ c) := by
        intro b hb
        obtain ⟨hne, hbF⟩ := mem_erase.mp hb
        obtain ⟨v, hv⟩ := hFint a haF b hbF hne.symm
        obtain ⟨hva, hvb⟩ := mem_inter.mp hv
        refine ⟨v, ⟨hva, mem_filter.mpr ⟨hb, hvb⟩⟩, ?_⟩
        intro v' ⟨hv'a, hv'b⟩
        by_contra hvv'
        have hsub : ({v', v} : Blk) ⊆ a ∩ b := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hv'a, (mem_filter.mp hv'b).2⟩
          · exact mem_inter.mpr ⟨hva, hvb⟩
        have h2 := card_le_card hsub
        rw [card_pair hvv'] at h2
        have := Packing.linear hT a (hFT haF) b (hFT hbF) hne.symm
        omega
      have hdisj : (a : Set Pt).PairwiseDisjoint fun v => (F.erase a).filter fun b => v ∈ b := by
        intro v1 hv1 v2 hv2 hne
        simp only [Function.onFun, disjoint_left]
        intro b hb1 hb2
        have hbF := (mem_erase.mp (mem_filter.mp hb1).1).2
        have hba := (mem_erase.mp (mem_filter.mp hb1).1).1
        have hsub : ({v1, v2} : Blk) ⊆ a ∩ b := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hv1, (mem_filter.mp hb1).2⟩
          · exact mem_inter.mpr ⟨hv2, (mem_filter.mp hb2).2⟩
        have h2 := card_le_card hsub
        rw [card_pair hne] at h2
        have := Packing.linear hT a (hFT haF) b (hFT hbF) hba.symm
        omega
      have hunion : F.erase a = a.biUnion fun v => (F.erase a).filter fun b => v ∈ b := by
        ext b; simp only [mem_biUnion, mem_filter]
        constructor
        · intro hb; obtain ⟨v, ⟨hva, hvb⟩, _⟩ := hmaps b hb; exact ⟨v, hva, (mem_filter.mp hvb).1, (mem_filter.mp hvb).2⟩
        · rintro ⟨_, _, hb, _⟩; exact hb
      conv_lhs => rw [hunion]
      exact card_biUnion hdisj
    have her : (F.erase a).card = 6 := by rw [card_erase_of_mem haF, hF7]
    have hterm : ∀ v ∈ a, ((F.erase a).filter fun b => v ∈ b).card = d F v - 1 := fun v hv => by
      have heq : (F.erase a).filter (fun b => v ∈ b) = (F.filter fun b => v ∈ b).erase a := by
        ext b; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨haF, hv⟩)]
    rw [her, sum_congr rfl hterm] at hsum
    have hle_sum : ∑ v ∈ a, (d F v - 1) ≤ ∑ _v ∈ a, 2 := sum_le_sum fun v _ => by have := hdF_le3 v; omega
    have ha3 := hF3 a haF
    have h2eq : ∑ _v ∈ a, 2 = 6 := by simp [ha3]
    have hge : d F w - 1 ≥ 2 := by
      by_contra hlt; push Not at hlt
      have hlt_sum : ∑ v ∈ a, (d F v - 1) < ∑ _v ∈ a, 2 :=
        sum_lt_sum (fun v _ => by have := hdF_le3 v; omega) ⟨w, hwa, by omega⟩
      omega
    have := hdF_le3 w
    omega
  have hW7_card : W7.card = 7 := by
    have hinc : ∑ a ∈ F, a.card = ∑ w ∈ W7, d F w := by
      have h1 : ∑ a ∈ F, a.card = ∑ a ∈ F, ∑ w ∈ W7, if w ∈ a then 1 else 0 :=
        sum_congr rfl fun a ha => by
          rw [sum_boole, Nat.cast_id]; congr 1; ext w; simp only [mem_filter, W7, mem_biUnion, id_eq]
          exact ⟨fun h => ⟨⟨a, ha, h⟩, h⟩, fun h => h.2⟩
      rw [h1, sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_boole, Nat.cast_id]
    have hlhs : ∑ a ∈ F, a.card = 21 := by
      rw [sum_congr rfl fun a ha => hF3 a ha]; simp [hF7]
    have hrhs : ∑ w ∈ W7, d F w = 3 * W7.card := by
      rw [sum_congr rfl fun w hw => hdF_eq3 w hw]; simp [mul_comm]
    omega
  have hU5_card : U5.card = 5 := by
    have := card_sdiff_add_card_eq_card (subset_univ W7)
    simp only [card_univ, Fintype.card_fin] at this
    change U5.card + W7.card = 12 at this
    omega
  have hW7_deg3 : ∀ w ∈ W7, 3 ≤ d T w := fun w hw => by
    have := hdF_eq3 w hw
    have hmono : d F w ≤ d T w := card_le_card (filter_subset_filter _ hFT)
    omega
  have hF_cover_W7 : ∀ w1 ∈ W7, ∀ w2 ∈ W7, w1 ≠ w2 → ∃ a ∈ F, w1 ∈ a ∧ w2 ∈ a := by
    intro w1 hw1 w2 hw2 hne
    let S := (F.filter fun a => w1 ∈ a).biUnion fun a => a.erase w1
    have hS_sub : S ⊆ W7.erase w1 := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := mem_biUnion.mp hz
      obtain ⟨hzw1, hza'⟩ := mem_erase.mp hza
      exact mem_erase.mpr ⟨hzw1, mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, hza'⟩⟩
    have hS_disj : ((F.filter fun a => w1 ∈ a) : Set Blk).PairwiseDisjoint fun a => a.erase w1 := by
      intro a1 ha1 a2 ha2 hab
      simp only [Function.onFun, disjoint_left]
      intro z hz1 hz2
      have hzw1 := (mem_erase.mp hz1).1
      have hsub : ({w1, z} : Blk) ⊆ a1 ∩ a2 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha1).2, (mem_filter.mp ha2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩
      have h2 := card_le_card hsub; rw [card_pair hzw1.symm] at h2
      have := Packing.linear hT a1 (hFT (mem_filter.mp ha1).1) a2 (hFT (mem_filter.mp ha2).1) hab
      omega
    have hS_card : S.card = 6 := by
      rw [card_biUnion hS_disj]
      have hterm : ∀ a ∈ F.filter (fun a => w1 ∈ a), (a.erase w1).card = 2 := fun a ha => by
        rw [card_erase_of_mem (mem_filter.mp ha).2, hF3 a (mem_filter.mp ha).1]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
      change d F w1 * 2 = 6
      rw [hdF_eq3 w1 hw1]
    have hS_eq : S = W7.erase w1 := eq_of_subset_of_card_le hS_sub (by rw [card_erase_of_mem hw1, hW7_card, hS_card])
    have hw2S : w2 ∈ S := hS_eq ▸ mem_erase.mpr ⟨hne.symm, hw2⟩
    obtain ⟨a, ha, hwa2⟩ := mem_biUnion.mp hw2S
    exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, (mem_erase.mp hwa2).2⟩
  have hTF_inter_W7 : ∀ t ∈ T \ F, (t ∩ W7).card ≤ 1 := by
    intro t ht
    by_contra h2; push Not at h2
    obtain ⟨w1, hw1, w2, hw2, hne⟩ := one_lt_card.mp h2
    obtain ⟨a, haF, hw1a, hw2a⟩ := hF_cover_W7 w1 (mem_inter.mp hw1).2 w2 (mem_inter.mp hw2).2 hne
    have hta : t ≠ a := fun h => (mem_sdiff.mp ht).2 (h ▸ haF)
    have hsub : ({w1, w2} : Blk) ⊆ t ∩ a := by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp hw1).1, hw1a⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hw2).1, hw2a⟩
    have hc2 := card_le_card hsub; rw [card_pair hne] at hc2
    have := Packing.linear hT t (mem_sdiff.mp ht).1 a (hFT haF) hta
    omega
  exact ⟨hW7_card, hU5_card, hdF_eq3, hW7_deg3, hF_cover_W7, hTF_inter_W7⟩

/- ## Section 2: PairedSeven coloring for Fano7 -/

private lemma fano_paired7 {T F : Spc} (hT : Packing T) (hT12 : T.card ≤ 12)
    (hFT : F ⊆ T) (hF7 : F.card = 7)
    (hFint : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) :
    let W7 := F.biUnion id
    ∃ c : ↑T → Col7,
      (∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ j : Col7, ∃ a, ∃ ha : a ∈ F, c ⟨a, hFT ha⟩ = j) ∧
      (∀ a (ha : a ∈ F) b (hb : b ∈ F), c ⟨a, hFT ha⟩ = c ⟨b, hFT hb⟩ → a = b) ∧
      (∀ a (ha : a ∈ T \ F) b (hb : b ∈ T \ F),
        c ⟨a, (mem_sdiff.mp ha).1⟩ = c ⟨b, (mem_sdiff.mp hb).1⟩ → a = b) ∧
      (∀ j : Col7, (W7 \ covV c j).card =
        if (∃ t, ∃ ht : t ∈ T \ F, c ⟨t, (mem_sdiff.mp ht).1⟩ = j ∧ (t ∩ W7).Nonempty) then 3 else 4) := by
  intro W7
  obtain ⟨hW7_card, _, hdF_eq3, _, _, hTF_inter_W7⟩ := fano_structure hT hFT hF7 hFint
  have hF3 : ∀ a ∈ F, a.card = 3 := fun a ha => Packing.size hT a (hFT ha)
  let eF : ↑F ≃ Col7 := Fintype.equivOfCardEq (by simp [hF7])
  let L : Col7 → Blk := fun j => (eF.symm j).1
  have hL_mem : ∀ j : Col7, L j ∈ F := fun j => (eF.symm j).2
  have hL_inj : Function.Injective L := fun j1 j2 h => by
    have : eF.symm j1 = eF.symm j2 := Subtype.ext h
    exact eF.symm.injective this
  have hTF_le5 : (T \ F).card ≤ 5 := by
    have := card_sdiff_add_card_eq_card hFT; omega
  let B : ↑(T \ F) → Finset Col7 := fun t => univ.filter fun j => Disjoint t.1 (L j)
  have hB_card_ge4 : ∀ t : ↑(T \ F), 4 ≤ (B t).card := by
    intro t
    have hi : (t.1 ∩ W7).card ≤ 1 := hTF_inter_W7 t.1 t.2
    by_cases h0 : (t.1 ∩ W7).card = 0
    · have hall : B t = univ := eq_univ_iff_forall.mpr fun j => mem_filter.mpr ⟨mem_univ j, by
        rw [disjoint_left]; intro v hvt hvL
        have hvW : v ∈ W7 := mem_biUnion.mpr ⟨L j, hL_mem j, hvL⟩
        have hpos : 0 < (t.1 ∩ W7).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvt, hvW⟩⟩
        omega⟩
      rw [hall, card_univ, Fintype.card_fin]; omega
    · have h1 : (t.1 ∩ W7).card = 1 := by omega
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hw' : w ∈ t.1 ∩ W7 := hw ▸ mem_singleton_self w
      have hw_t : w ∈ t.1 := (mem_inter.mp hw').1
      have hw_W : w ∈ W7 := (mem_inter.mp hw').2
      have hbad : (univ.filter fun j : Col7 => ¬ Disjoint t.1 (L j)).card = 3 := by
        have hbij : (univ.filter fun j : Col7 => ¬ Disjoint t.1 (L j)).card = d F w := by
          refine card_bij (fun j _ => L j) ?_ ?_ ?_
          · intro j hj
            rw [mem_filter] at hj
            obtain ⟨v, hvt, hvL⟩ := not_disjoint_iff.mp hj.2
            have hvW : v ∈ W7 := mem_biUnion.mpr ⟨L j, hL_mem j, hvL⟩
            have hvw : v = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hvt, hvW⟩)
            exact mem_filter.mpr ⟨hL_mem j, hvw ▸ hvL⟩
          · intro j1 _ j2 _ h; exact hL_inj h
          · intro a ha
            obtain ⟨haF, hwa⟩ := mem_filter.mp ha
            refine ⟨eF ⟨a, haF⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · rw [not_disjoint_iff]; exact ⟨w, hw_t, by simp [L, hwa]⟩
            · simp [L]
        rw [hbij, hdF_eq3 w hw_W]
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset Col7)) (fun j => Disjoint t.1 (L j))
      rw [card_univ, Fintype.card_fin] at hpart
      change (B t).card + (univ.filter fun j : Col7 => ¬ Disjoint t.1 (L j)).card = 7 at hpart
      omega
  have hhall : ∀ S : Finset ↑(T \ F), S.card ≤ (S.biUnion B).card := by
    intro S
    by_cases hS0 : S.card = 0
    · omega
    obtain ⟨t1, ht1S⟩ := card_pos.mp (Nat.pos_of_ne_zero hS0)
    by_cases hS4 : S.card ≤ 4
    · exact hS4.trans ((hB_card_ge4 t1).trans (card_le_card (subset_biUnion_of_mem B ht1S)))
    · have hS5 : S.card = 5 := by
        have hle : S.card ≤ (T \ F).card := by
          have := card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      by_cases hex0 : ∃ t ∈ S, (t.1 ∩ W7).card = 0
      · obtain ⟨t0, ht0S, h0⟩ := hex0
        have hall : B t0 = univ := eq_univ_iff_forall.mpr fun j => mem_filter.mpr ⟨mem_univ j, by
          rw [disjoint_left]; intro v hvt hvL
          have hvW : v ∈ W7 := mem_biUnion.mpr ⟨L j, hL_mem j, hvL⟩
          have hpos : 0 < (t0.1 ∩ W7).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvt, hvW⟩⟩
          omega⟩
        have h7 : 7 ≤ (S.biUnion B).card := by
          have := card_le_card (subset_biUnion_of_mem B ht0S)
          rw [hall, card_univ, Fintype.card_fin] at this; exact this
        omega
      · push Not at hex0
        have h1_all : ∀ t ∈ S, (t.1 ∩ W7).card = 1 := fun t ht => by
          have : (t.1 ∩ W7).card ≤ 1 := hTF_inter_W7 t.1 t.2; have := hex0 t ht; omega
        obtain ⟨w1, hw1⟩ := card_eq_one.mp (h1_all t1 ht1S)
        have hw1' : w1 ∈ t1.1 ∩ W7 := hw1 ▸ mem_singleton_self w1
        have hw1_t1 : w1 ∈ t1.1 := (mem_inter.mp hw1').1
        have hw1_W : w1 ∈ W7 := (mem_inter.mp hw1').2
        have hex2 : ∃ t2 ∈ S, w1 ∉ t2.1 := by
          by_contra hall1; push Not at hall1
          have hsub : S.image Subtype.val ⊆ (T \ F).filter (fun a => w1 ∈ a) := by
            intro a ha
            obtain ⟨t, htS, rfl⟩ := mem_image.mp ha
            exact mem_filter.mpr ⟨t.2, hall1 t htS⟩
          have hcard5 : 5 ≤ ((T \ F).filter fun a => w1 ∈ a).card := by
            have := card_le_card hsub
            rw [card_image_of_injective S Subtype.val_injective, hS5] at this
            exact this
          have hsplit : d F w1 + ((T \ F).filter fun a => w1 ∈ a).card = d T w1 := by
            have h1 := card_sdiff_add_card_eq_card (filter_subset_filter (fun a => w1 ∈ a) hFT)
            have heq : (T.filter fun a => w1 ∈ a) \ (F.filter fun a => w1 ∈ a) = (T \ F).filter fun a => w1 ∈ a := by
              ext a; simp only [mem_sdiff, mem_filter]; tauto
            rw [heq] at h1; change ((T \ F).filter fun a => w1 ∈ a).card + d F w1 = d T w1 at h1; omega
          have := hdF_eq3 w1 hw1_W
          have := deg_T_le_five hT w1
          omega
        obtain ⟨t2, ht2S, hw1_nt2⟩ := hex2
        obtain ⟨w2, hw2⟩ := card_eq_one.mp (h1_all t2 ht2S)
        have hw2' : w2 ∈ t2.1 ∩ W7 := hw2 ▸ mem_singleton_self w2
        have hw2_t2 : w2 ∈ t2.1 := (mem_inter.mp hw2').1
        have hw2_W : w2 ∈ W7 := (mem_inter.mp hw2').2
        have hw12 : w1 ≠ w2 := fun h => hw1_nt2 (h ▸ hw2_t2)
        have hbad_le1 : (univ.filter fun j : Col7 => j ∉ B t1 ∧ j ∉ B t2).card ≤ 1 := by
          by_contra h2; push Not at h2
          obtain ⟨j1, hj1, j2, hj2, hj12⟩ := one_lt_card.mp h2
          have hhit : ∀ j, j ∉ B t1 → j ∉ B t2 → w1 ∈ L j ∧ w2 ∈ L j := fun j h1 h2 => by
            have hnd1 : ¬ Disjoint t1.1 (L j) := fun hd => h1 (mem_filter.mpr ⟨mem_univ j, hd⟩)
            have hnd2 : ¬ Disjoint t2.1 (L j) := fun hd => h2 (mem_filter.mpr ⟨mem_univ j, hd⟩)
            obtain ⟨v1, hv1t, hv1L⟩ := not_disjoint_iff.mp hnd1
            obtain ⟨v2, hv2t, hv2L⟩ := not_disjoint_iff.mp hnd2
            have hv1w : v1 = w1 := mem_singleton.mp (hw1 ▸ mem_inter.mpr ⟨hv1t, mem_biUnion.mpr ⟨L j, hL_mem j, hv1L⟩⟩)
            have hv2w : v2 = w2 := mem_singleton.mp (hw2 ▸ mem_inter.mpr ⟨hv2t, mem_biUnion.mpr ⟨L j, hL_mem j, hv2L⟩⟩)
            exact ⟨hv1w ▸ hv1L, hv2w ▸ hv2L⟩
          have h1 := hhit j1 (mem_filter.mp hj1).2.1 (mem_filter.mp hj1).2.2
          have h2 := hhit j2 (mem_filter.mp hj2).2.1 (mem_filter.mp hj2).2.2
          have hsub : ({w1, w2} : Blk) ⊆ L j1 ∩ L j2 := by
            intro v hv; simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl; exact mem_inter.mpr ⟨h1.1, h2.1⟩; exact mem_inter.mpr ⟨h1.2, h2.2⟩
          have hc2 := card_le_card hsub; rw [card_pair hw12] at hc2
          have := Packing.linear hT (L j1) (hFT (hL_mem j1)) (L j2) (hFT (hL_mem j2)) (fun h => hj12 (hL_inj h))
          omega
        have hunion_ge6 : 6 ≤ (B t1 ∪ B t2).card := by
          have hpart := card_filter_add_card_filter_not (s := (univ : Finset Col7)) (fun j => j ∈ B t1 ∪ B t2)
          rw [card_univ, Fintype.card_fin] at hpart
          have heq1 : (univ.filter fun j => j ∈ B t1 ∪ B t2) = B t1 ∪ B t2 := by ext j; simp
          have heq2 : (univ.filter fun j => j ∉ B t1 ∪ B t2) = univ.filter (fun j => j ∉ B t1 ∧ j ∉ B t2) := by
            ext j; simp [mem_union, not_or]
          rw [heq1, heq2] at hpart; omega
        have hsub : B t1 ∪ B t2 ⊆ S.biUnion B := by
          intro j hj; rcases mem_union.mp hj with h | h
          · exact mem_biUnion.mpr ⟨t1, ht1S, h⟩
          · exact mem_biUnion.mpr ⟨t2, ht2S, h⟩
        have := card_le_card hsub; omega
  obtain ⟨K, hKu, hKc, g, hg_inj, hg_mem⟩ := hall_defect (univ : Finset ↑(T \ F)) B (univ : Finset ↑(T \ F)).card le_rfl
    (by intro S _; have := hhall S; omega)
  have hK_univ : K = univ := eq_univ_of_card K (by rw [hKc, card_univ])
  subst hK_univ
  let c : ↑T → Col7 := fun A =>
    if h : A.1 ∈ F then eF ⟨A.1, h⟩ else g ⟨A.1, mem_sdiff.mpr ⟨A.2, h⟩⟩
  have hc_F : ∀ a (ha : a ∈ F), c ⟨a, hFT ha⟩ = eF ⟨a, ha⟩ := fun a ha => dif_pos ha
  have hc_TF : ∀ a (ha : a ∈ T \ F), c ⟨a, (mem_sdiff.mp ha).1⟩ = g ⟨a, ha⟩ := fun a ha => dif_neg (mem_sdiff.mp ha).2
  have hc_prop : ∀ A B' : ↑T, A ≠ B' → (A.1 ∩ B'.1).Nonempty → c A ≠ c B' := by
    intro A B' hne hmeet heq
    by_cases hAF : A.1 ∈ F <;> by_cases hBF : B'.1 ∈ F
    · dsimp only [c] at heq; rw [dif_pos hAF, dif_pos hBF] at heq
      have := eF.injective heq
      exact hne (Subtype.ext (Subtype.mk.inj this))
    · dsimp only [c] at heq; rw [dif_pos hAF, dif_neg hBF] at heq
      have hdisj : Disjoint B'.1 (L (g ⟨B'.1, mem_sdiff.mpr ⟨B'.2, hBF⟩⟩)) :=
        (mem_filter.mp (hg_mem ⟨B'.1, mem_sdiff.mpr ⟨B'.2, hBF⟩⟩ (mem_univ _))).2
      rw [← heq] at hdisj
      have hLeq : L (eF ⟨A.1, hAF⟩) = A.1 := by simp [L]
      rw [hLeq] at hdisj
      obtain ⟨v, hv⟩ := hmeet
      exact disjoint_left.mp hdisj (mem_inter.mp hv).2 (mem_inter.mp hv).1
    · dsimp only [c] at heq; rw [dif_neg hAF, dif_pos hBF] at heq
      have hdisj : Disjoint A.1 (L (g ⟨A.1, mem_sdiff.mpr ⟨A.2, hAF⟩⟩)) :=
        (mem_filter.mp (hg_mem ⟨A.1, mem_sdiff.mpr ⟨A.2, hAF⟩⟩ (mem_univ _))).2
      rw [heq] at hdisj
      have hLeq : L (eF ⟨B'.1, hBF⟩) = B'.1 := by simp [L]
      rw [hLeq] at hdisj
      obtain ⟨v, hv⟩ := hmeet
      exact disjoint_left.mp hdisj (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · dsimp only [c] at heq; rw [dif_neg hAF, dif_neg hBF] at heq
      have := hg_inj (mem_univ _) (mem_univ _) heq
      exact hne (Subtype.ext (Subtype.mk.inj this))
  refine ⟨c, hc_prop, ?_, ?_, ?_, ?_⟩
  · intro j; exact ⟨L j, hL_mem j, by rw [hc_F (L j) (hL_mem j)]; simp [L]⟩
  · intro a ha b hb heq
    rw [hc_F a ha, hc_F b hb] at heq
    exact congrArg Subtype.val (eF.injective heq)
  · intro a ha b hb heq
    rw [hc_TF a ha, hc_TF b hb] at heq
    exact congrArg Subtype.val (hg_inj (mem_univ _) (mem_univ _) heq)
  · intro j
    have hLj_sub : L j ⊆ W7 := fun v hv => mem_biUnion.mpr ⟨L j, hL_mem j, hv⟩
    have hLj_cov : L j ⊆ covV c j := fun v hv =>
      mem_covV.mpr ⟨⟨L j, hFT (hL_mem j)⟩, by rw [hc_F (L j) (hL_mem j)]; simp [L], hv⟩
    split_ifs with hex
    · obtain ⟨t, htTF, hct, hne⟩ := hex
      have h1 : (t ∩ W7).card = 1 := by
        have : (t ∩ W7).card ≤ 1 := hTF_inter_W7 t htTF
        have := card_pos.mpr hne; omega
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hw' : w ∈ t ∩ W7 := hw ▸ mem_singleton_self w
      have hw_nL : w ∉ L j := by
        have hdisj : Disjoint t (L (g ⟨t, htTF⟩)) := (mem_filter.mp (hg_mem ⟨t, htTF⟩ (mem_univ _))).2
        rw [← hc_TF t htTF, hct] at hdisj
        exact disjoint_left.mp hdisj (mem_inter.mp hw').1
      have hcov_inter : covV c j ∩ W7 = insert w (L j) := by
        ext v; simp only [mem_inter, mem_covV, mem_insert]
        constructor
        · rintro ⟨⟨A, hcA, hvA⟩, hvW⟩
          by_cases hAF : A.1 ∈ F
          · right
            dsimp only [c] at hcA; rw [dif_pos hAF] at hcA
            have hAeq : A.1 = L j := by
              have : ⟨A.1, hAF⟩ = eF.symm j := by apply eF.injective; simpa using hcA
              exact congrArg Subtype.val this
            exact hAeq ▸ hvA
          · left
            have hATF : A.1 ∈ T \ F := mem_sdiff.mpr ⟨A.2, hAF⟩
            have hAeq : A.1 = t := by
              dsimp only [c] at hcA; rw [dif_neg hAF] at hcA
              rw [hc_TF t htTF] at hct
              exact congrArg Subtype.val (hg_inj (mem_univ _) (mem_univ _) (hcA.trans hct.symm))
            exact mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hAeq ▸ hvA, hvW⟩)
        · rintro (rfl | hvL)
          · exact ⟨⟨⟨t, (mem_sdiff.mp htTF).1⟩, hct, (mem_inter.mp hw').1⟩, (mem_inter.mp hw').2⟩
          · exact ⟨mem_covV.mp (hLj_cov hvL), hLj_sub hvL⟩
      have hpart := card_sdiff_add_card_inter W7 (covV c j)
      rw [inter_comm, hcov_inter, card_insert_of_notMem hw_nL, hF3 (L j) (hL_mem j), hW7_card] at hpart
      omega
    · have hcov_inter : covV c j ∩ W7 = L j := by
        ext v; simp only [mem_inter, mem_covV]
        constructor
        · rintro ⟨⟨A, hcA, hvA⟩, hvW⟩
          by_cases hAF : A.1 ∈ F
          · dsimp only [c] at hcA; rw [dif_pos hAF] at hcA
            have hAeq : A.1 = L j := by
              have : ⟨A.1, hAF⟩ = eF.symm j := by apply eF.injective; simpa using hcA
              exact congrArg Subtype.val this
            exact hAeq ▸ hvA
          · exfalso
            exact hex ⟨A.1, mem_sdiff.mpr ⟨A.2, hAF⟩, hcA, ⟨v, mem_inter.mpr ⟨hvA, hvW⟩⟩⟩
        · intro hvL; exact ⟨mem_covV.mp (hLj_cov hvL), hLj_sub hvL⟩
      have hpart := card_sdiff_add_card_inter W7 (covV c j)
      rw [inter_comm, hcov_inter, hF3 (L j) (hL_mem j), hW7_card] at hpart
      omega

/- ## Section 3: General Bipartite b-Matching / Max-Flow Cut Lemma -/

private def reachU {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (J : Finset β) (avail : α → Finset β) (u0 : α)
    (D : α → Finset β) : ℕ → Finset α
  | 0 => {u0}
  | n + 1 => reachU U J avail u0 D n ∪
      U.filter fun u => ∃ j ∈ J, (∃ v ∈ reachU U J avail u0 D n, j ∈ avail v \ D v) ∧ j ∈ D u

private lemma bmatching_cut {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (J : Finset β)
    (avail : α → Finset β) (hav : ∀ u ∈ U, avail u ⊆ J)
    (rem : α → ℕ) (cap : β → ℕ)
    (hcut : ∀ S ⊆ U, ∀ K ⊆ J,
      ∑ u ∈ S, rem u ≤ ∑ j ∈ K, cap j + ∑ u ∈ S, (avail u \ K).card) :
    ∃ C : α → Finset β,
      (∀ u ∈ U, C u ⊆ avail u ∧ (C u).card = rem u) ∧
      (∀ j ∈ J, (U.filter fun u => j ∈ C u).card ≤ cap j) := by
  let Valid (C : α → Finset β) : Prop :=
    (∀ u ∈ U, C u ⊆ avail u ∧ (C u).card ≤ rem u) ∧
    (∀ j ∈ J, (U.filter fun u => j ∈ C u).card ≤ cap j)
  let tot (C : α → Finset β) : ℕ := ∑ u ∈ U, (C u).card
  have hvalid0 : Valid (fun _ => ∅) :=
    ⟨fun u _ => ⟨empty_subset _, Nat.zero_le _⟩, fun j _ => by simp⟩
  have htot_le : ∀ C, Valid C → tot C ≤ ∑ u ∈ U, rem u := fun C hC =>
    sum_le_sum fun u hu => (hC.1 u hu).2
  -- Maximality by strong induction on remaining deficit
  have hmax : ∃ C, Valid C ∧ ∀ C', Valid C' → tot C' ≤ tot C := by
    let P : ℕ → Prop := fun m => ∃ C, Valid C ∧ tot C = m
    have hP0 : P 0 := ⟨fun _ => ∅, hvalid0, by simp [tot]⟩
    have hbd : ∀ m, P m → m ≤ ∑ u ∈ U, rem u := fun m ⟨C, hC, hm⟩ => hm ▸ htot_le C hC
    let S := (range ((∑ u ∈ U, rem u) + 1)).filter P
    have hSne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), hP0⟩⟩
    let M := S.max' hSne
    have hMS : M ∈ S := max'_mem S hSne
    obtain ⟨C, hC, hCM⟩ := (mem_filter.mp hMS).2
    refine ⟨C, hC, fun C' hC' => ?_⟩
    have hmem : tot C' ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (htot_le C' hC')), ⟨C', hC', rfl⟩⟩
    rw [hCM]
    exact le_max' S (tot C') hmem
  obtain ⟨C, hC, hCmax⟩ := hmax
  by_cases hdone : ∀ u ∈ U, (C u).card = rem u
  · exact ⟨C, fun u hu => ⟨(hC.1 u hu).1, hdone u hu⟩, hC.2⟩
  · exfalso
    push Not at hdone
    obtain ⟨u0, hu0U, hne0⟩ := hdone
    have hlt0 : (C u0).card < rem u0 := lt_of_le_of_ne (hC.1 u0 hu0U).2 hne0
    let reachU' := reachU U J avail u0
    let reachJ (D : α → Finset β) (n : ℕ) : Finset β :=
      J.filter fun j => ∃ v ∈ reachU' D n, j ∈ avail v \ D v
    have hreachU_sub : ∀ D n, reachU' D n ⊆ U := by
      intro D n; induction n with
      | zero => intro v hv; rw [mem_singleton.mp hv]; exact hu0U
      | succ n ih =>
        intro v hv; rcases mem_union.mp hv with h | h
        · exact ih h
        · exact (mem_filter.mp h).1
    have hreachU_mono : ∀ D {m n}, m ≤ n → reachU' D m ⊆ reachU' D n := by
      intro D m n hmn; induction hmn with
      | refl => exact Subset.rfl
      | step _ ih => exact ih.trans subset_union_left
    have hreachJ_mono : ∀ D {m n}, m ≤ n → reachJ D m ⊆ reachJ D n := by
      intro D m n hmn j hj
      obtain ⟨hjJ, v, hv, hjv⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hjJ, v, hreachU_mono D hmn hv, hjv⟩
    -- Augmenting-path induction: if any j in reachJ D n has cnt D j < cap j, we can strictly increase tot D
    have haug : ∀ n D, Valid D → (D u0).card < rem u0 →
        (∃ j ∈ reachJ D n, (U.filter fun u => j ∈ D u).card < cap j) →
        ∃ D', Valid D' ∧ tot D < tot D' := by
      intro n
      induction n with
      | zero =>
        intro D hD hDlt0 ⟨j, hj0, hjcap⟩
        obtain ⟨hjJ, v, hv0, hjv⟩ := mem_filter.mp hj0
        have hvu0 : v = u0 := mem_singleton.mp hv0
        rw [hvu0] at hjv
        obtain ⟨hjav, hjnD⟩ := mem_sdiff.mp hjv
        let D' : α → Finset β := fun u => if u = u0 then insert j (D u0) else D u
        refine ⟨D', ⟨?_, ?_⟩, ?_⟩
        · intro u hu
          by_cases hu0 : u = u0
          · rw [hu0]; simp only [D', if_pos rfl]
            refine ⟨insert_subset hjav (hD.1 u0 hu0U).1, ?_⟩
            rw [card_insert_of_notMem hjnD]; omega
          · simp only [D', if_neg hu0]; exact hD.1 u hu
        · intro k hk
          by_cases hkj : k = j
          · subst hkj
            have heq : (U.filter fun u => k ∈ D' u) = insert u0 (U.filter fun u => k ∈ D u) := by
              ext u; simp only [mem_filter, mem_insert, D']
              by_cases hu0 : u = u0
              · rw [hu0]; simp [hu0U]
              · simp [hu0]
            rw [heq, card_insert_of_notMem (by simp [hjnD])]; omega
          · have heq : (U.filter fun u => k ∈ D' u) = U.filter fun u => k ∈ D u := by
              ext u; simp only [mem_filter, D']
              by_cases hu0 : u = u0
              · rw [hu0]; simp [hkj]
              · simp [hu0]
            rw [heq]; exact hD.2 k hk
        · have h1 : tot D' = tot D + 1 := by
            simp only [tot, D']
            rw [← add_sum_erase _ _ hu0U, ← add_sum_erase _ (fun u => (D u).card) hu0U]
            rw [if_pos rfl, card_insert_of_notMem hjnD]
            have hrest : ∑ u ∈ U.erase u0, (if u = u0 then insert j (D u0) else D u).card =
                ∑ u ∈ U.erase u0, (D u).card :=
              sum_congr rfl fun u hu => by rw [if_neg (mem_erase.mp hu).1]
            rw [hrest]; omega
          omega
      | succ n ih =>
        intro D hD hDlt0 ⟨j, hjn1, hjcap⟩
        by_cases hjn : j ∈ reachJ D n
        · exact ih D hD hDlt0 ⟨j, hjn, hjcap⟩
        · obtain ⟨hjJ, u, hu_n1, hju⟩ := mem_filter.mp hjn1
          have hu_nn : u ∉ reachU' D n := fun hun => hjn (mem_filter.mpr ⟨hjJ, u, hun, hju⟩)
          have hu_filt : u ∈ U.filter fun u => ∃ j1 ∈ J, (∃ v ∈ reachU' D n, j1 ∈ avail v \ D v) ∧ j1 ∈ D u := by
            rcases mem_union.mp hu_n1 with h | h
            · exact absurd h hu_nn
            · exact h
          obtain ⟨huU, j1, hj1J, ⟨v1, hv1n, hj1v1⟩, hj1u⟩ := mem_filter.mp hu_filt
          obtain ⟨hjav, hjnDu⟩ := mem_sdiff.mp hju
          have hj1_ne_j : j1 ≠ j := fun h => hjnDu (h ▸ hj1u)
          have hu_ne_u0 : u ≠ u0 := fun h => hu_nn (hreachU_mono D (Nat.zero_le n) (h ▸ mem_singleton_self u0))
          let D1 : α → Finset β := fun w => if w = u then insert j ((D u).erase j1) else D w
          have hD1_valid : Valid D1 := by
            refine ⟨?_, ?_⟩
            · intro w hw
              by_cases hwu : w = u
              · subst hwu; simp only [D1, if_pos rfl]
                refine ⟨insert_subset hjav ((erase_subset _ _).trans (hD.1 w hw).1), ?_⟩
                rw [card_insert_of_notMem (fun h => hjnDu (mem_of_mem_erase h)), card_erase_of_mem hj1u]
                have hpos : 1 ≤ (D w).card := card_pos.mpr ⟨j1, hj1u⟩
                have := (hD.1 w hw).2; omega
              · simp only [D1, if_neg hwu]; exact hD.1 w hw
            · intro k hk
              by_cases hkj : k = j
              · subst hkj
                have heq : (U.filter fun w => k ∈ D1 w) = insert u (U.filter fun w => k ∈ D w) := by
                  ext w; simp only [mem_filter, mem_insert, D1]
                  by_cases hwu : w = u
                  · subst hwu; simp [huU]
                  · simp [hwu]
                rw [heq, card_insert_of_notMem (by simp [hjnDu])]; omega
              · by_cases hkj1 : k = j1
                · subst hkj1
                  have heq : (U.filter fun w => k ∈ D1 w) = (U.filter fun w => k ∈ D w).erase u := by
                    ext w; simp only [mem_filter, mem_erase, D1]
                    by_cases hwu : w = u
                    · subst hwu; simp [hkj]
                    · simp [hwu]
                  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨huU, hj1u⟩)]
                  have := hD.2 k hk; omega
                · have heq : (U.filter fun w => k ∈ D1 w) = U.filter fun w => k ∈ D w := by
                    ext w; simp only [mem_filter, D1]
                    by_cases hwu : w = u
                    · subst hwu; simp [hkj, hkj1]
                    · simp [hwu]
                  rw [heq]; exact hD.2 k hk
          have hD1_tot : tot D1 = tot D := by
            simp only [tot, D1]
            rw [← add_sum_erase _ _ huU, ← add_sum_erase _ (fun w => (D w).card) huU]
            rw [if_pos rfl, card_insert_of_notMem (fun h => hjnDu (mem_of_mem_erase h)), card_erase_of_mem hj1u]
            have hpos : 1 ≤ (D u).card := card_pos.mpr ⟨j1, hj1u⟩
            have hrest : ∑ w ∈ U.erase u, (if w = u then insert j ((D u).erase j1) else D w).card =
                ∑ w ∈ U.erase u, (D w).card :=
              sum_congr rfl fun w hw => by rw [if_neg (mem_erase.mp hw).1]
            rw [hrest]; omega
          have hD1_lt0 : (D1 u0).card < rem u0 := by
            simp only [D1, if_neg hu_ne_u0.symm]; exact hDlt0
          have hsame : ∀ k ≤ n, reachU' D1 k = reachU' D k ∧ reachJ D1 k = reachJ D k := by
            intro k; induction k with
            | zero =>
              intro _
              have hU0 : reachU' D1 0 = reachU' D 0 := rfl
              refine ⟨hU0, ?_⟩
              ext l; simp only [reachJ, mem_filter, reachU', reachU, mem_singleton]
              constructor
              · rintro ⟨hlJ, w, hw0, hlw⟩
                exact ⟨hlJ, u0, rfl, by rw [hw0] at hlw; simpa [D1, hu_ne_u0.symm] using hlw⟩
              · rintro ⟨hlJ, w, hw0, hlw⟩
                exact ⟨hlJ, u0, rfl, by rw [hw0] at hlw; simpa [D1, hu_ne_u0.symm] using hlw⟩
            | succ k ihk =>
              intro hk1
              obtain ⟨hUk, hJk⟩ := ihk (Nat.le_of_succ_le hk1)
              have hUk1 : reachU' D1 (k + 1) = reachU' D (k + 1) := by
                ext w
                simp only [reachU', reachU, mem_union, mem_filter, hUk]
                constructor
                · rintro (h | ⟨hwU, l, hlJ, ⟨v, hvk, hlv⟩, hlw⟩)
                  · exact Or.inl h
                  · have hlv' : l ∈ avail v \ D v := by
                      have hvu : v ≠ u := fun h => hu_nn (hreachU_mono D (Nat.le_of_succ_le hk1) (h ▸ hvk))
                      simpa [D1, hvu] using hlv
                    have hlJk : l ∈ reachJ D k := mem_filter.mpr ⟨hlJ, v, hvk, hlv'⟩
                    by_cases hwu : w = u
                    · subst hwu
                      simp only [D1, if_pos rfl, mem_insert, mem_erase] at hlw
                      rcases hlw with rfl | ⟨_, hlwD⟩
                      · exact absurd (hreachJ_mono D (Nat.le_of_succ_le hk1) hlJk) hjn
                      · exfalso
                        have hu_in : w ∈ reachU' D (k + 1) :=
                          mem_union.mpr (Or.inr (mem_filter.mpr ⟨hwU, l, hlJ, ⟨v, hvk, hlv'⟩, hlwD⟩))
                        exact hu_nn (hreachU_mono D hk1 hu_in)
                    · simp only [D1, if_neg hwu] at hlw
                      exact Or.inr ⟨hwU, l, hlJ, ⟨v, hvk, hlv'⟩, hlw⟩
                · rintro (h | ⟨hwU, l, hlJ, ⟨v, hvk, hlv⟩, hlw⟩)
                  · exact Or.inl h
                  · have hwu : w ≠ u := fun h => hu_nn (hreachU_mono D hk1 (h ▸ mem_union.mpr (Or.inr (mem_filter.mpr ⟨hwU, l, hlJ, ⟨v, hvk, hlv⟩, hlw⟩))))
                    have hvu : v ≠ u := fun h => hu_nn (hreachU_mono D (Nat.le_of_succ_le hk1) (h ▸ hvk))
                    refine Or.inr ⟨hwU, l, hlJ, ⟨v, hvk, ?_⟩, ?_⟩
                    · simpa [D1, hvu] using hlv
                    · simpa [D1, hwu] using hlw
              refine ⟨hUk1, ?_⟩
              ext l; simp only [reachJ, mem_filter, hUk1]
              constructor
              · rintro ⟨hlJ, v, hvk1, hlv⟩
                have hvu : v ≠ u := fun h => hu_nn (hreachU_mono D hk1 (h ▸ hvk1))
                exact ⟨hlJ, v, hvk1, by simpa [D1, hvu] using hlv⟩
              · rintro ⟨hlJ, v, hvk1, hlv⟩
                have hvu : v ≠ u := fun h => hu_nn (hreachU_mono D hk1 (h ▸ hvk1))
                exact ⟨hlJ, v, hvk1, by simpa [D1, hvu] using hlv⟩
          have hj1_reach : j1 ∈ reachJ D1 n := (hsame n le_rfl).2 ▸ mem_filter.mpr ⟨hj1J, v1, hv1n, hj1v1⟩
          have hj1_cap : (U.filter fun w => j1 ∈ D1 w).card < cap j1 := by
            have heq : (U.filter fun w => j1 ∈ D1 w) = (U.filter fun w => j1 ∈ D w).erase u := by
              ext w; simp only [mem_filter, mem_erase, D1]
              by_cases hwu : w = u
              · subst hwu; simp [hj1_ne_j]
              · simp [hwu]
            rw [heq, card_erase_of_mem (mem_filter.mpr ⟨huU, hj1u⟩)]
            have hpos : 1 ≤ (U.filter fun w => j1 ∈ D w).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨huU, hj1u⟩⟩
            have := hD.2 j1 hj1J; omega
          obtain ⟨D', hD', hlt⟩ := ih D1 hD1_valid hD1_lt0 ⟨j1, hj1_reach, hj1_cap⟩
          exact ⟨D', hD', hD1_tot ▸ hlt⟩
    -- Find a stabilization step N ≤ U.card where reachU' C (N+1) = reachU' C N
    have hex_stab : ∃ N ≤ U.card, reachU' C (N + 1) = reachU' C N := by
      by_contra hno; push Not at hno
      have hstrict : ∀ k ≤ U.card + 1, k + 1 ≤ (reachU' C k).card := by
        intro k; induction k with
        | zero => intro _; simp [reachU', reachU', reachU]
        | succ k ih =>
          intro hk
          have hsub : reachU' C k ⊆ reachU' C (k + 1) := subset_union_left
          have hne : reachU' C k ≠ reachU' C (k + 1) := fun h => hno k (by omega) h.symm
          have hss : reachU' C k ⊂ reachU' C (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
          have hlt := card_lt_card hss
          have := ih (by omega); omega
      have h1 := hstrict (U.card + 1) le_rfl
      have h2 := card_le_card (hreachU_sub C (U.card + 1))
      omega
    obtain ⟨N, _, hstab⟩ := hex_stab
    let S := reachU' C N
    let K := reachJ C N
    have hS_sub : S ⊆ U := hreachU_sub C N
    have hK_sub : K ⊆ J := filter_subset _ _
    have hK_full : ∀ j ∈ K, (U.filter fun u => j ∈ C u).card = cap j := fun j hj => by
      have hle := hC.2 j (hK_sub hj)
      by_contra hne
      obtain ⟨C', hC', hlt⟩ := haug N C hC hlt0 ⟨j, hj, lt_of_le_of_ne hle hne⟩
      have := hCmax C' hC'; omega
    have hK_inS : ∀ j ∈ K, (U.filter fun u => j ∈ C u) = S.filter fun u => j ∈ C u := fun j hj => by
      ext u; simp only [mem_filter]
      constructor
      · rintro ⟨huU, hju⟩
        have hmem : u ∈ reachU' C (N + 1) :=
          mem_union.mpr (Or.inr (mem_filter.mpr ⟨huU, j, (mem_filter.mp hj).1, (mem_filter.mp hj).2, hju⟩))
        exact ⟨show u ∈ reachU' C N from hstab ▸ hmem, hju⟩
      · rintro ⟨huS, hju⟩; exact ⟨hS_sub huS, hju⟩
    have hS_out : ∀ u ∈ S, avail u \ K ⊆ C u \ K := fun u hu j hj => by
      obtain ⟨hjav, hjnK⟩ := mem_sdiff.mp hj
      refine mem_sdiff.mpr ⟨?_, hjnK⟩
      by_contra hjnC
      exact hjnK (mem_filter.mpr ⟨hav u (hS_sub hu) hjav, u, hu, mem_sdiff.mpr ⟨hjav, hjnC⟩⟩)
    have hS_out_eq : ∀ u ∈ S, (C u \ K).card = (avail u \ K).card := fun u hu => by
      have h1 : C u \ K ⊆ avail u \ K := sdiff_subset_sdiff (hC.1 u (hS_sub hu)).1 Subset.rfl
      exact le_antisymm (card_le_card h1) (card_le_card (hS_out u hu))
    have hsum_K : ∑ u ∈ S, (C u ∩ K).card = ∑ j ∈ K, cap j := by
      have h1 : ∑ u ∈ S, (C u ∩ K).card = ∑ u ∈ S, ∑ j ∈ K, if j ∈ C u then 1 else 0 :=
        sum_congr rfl fun u _ => by
          rw [sum_boole, Nat.cast_id]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
      rw [h1, sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_boole, Nat.cast_id, ← hK_inS j hj, hK_full j hj]
    have hsum_C : ∑ u ∈ S, (C u).card = ∑ j ∈ K, cap j + ∑ u ∈ S, (avail u \ K).card := by
      have hsplit : ∑ u ∈ S, (C u).card = ∑ u ∈ S, (C u ∩ K).card + ∑ u ∈ S, (C u \ K).card := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        have := card_sdiff_add_card_inter (C u) K; omega
      rw [hsplit, hsum_K, sum_congr rfl hS_out_eq]
    have hlt_S : ∑ u ∈ S, (C u).card < ∑ u ∈ S, rem u :=
      sum_lt_sum (fun u hu => (hC.1 u (hS_sub hu)).2) ⟨u0, hreachU_mono C (Nat.zero_le N) (mem_singleton_self u0), hlt0⟩
    have hcut_SK := hcut S hS_sub K hK_sub
    omega

/- ## Section 4: Fano7 Phase 0 (InjN0 + b-matching C) and Shape 6 -/

private lemma pairs_U5_hit_bound {U5 : Blk} (hU5 : U5.card = 5)
    {Q K : Spc} (hQsub : ∀ e ∈ Q, e ⊆ U5 ∧ e.card = 2)
    (hKsub : ∀ t ∈ K, t ⊆ U5 ∧ t.card = 2)
    (hdisj : Disjoint Q K) (hQne : Q.Nonempty) (hKne : K.Nonempty)
    (hhit : ∀ e ∈ Q, ∀ t ∈ K, (e ∩ t).Nonempty) :
    Q.card + K.card ≤ 7 := by
  let P10 := U5.powersetCard 2
  have hP10 : P10.card = 10 := by rw [card_powersetCard, hU5]; decide
  have hQP : Q ⊆ P10 := fun e he => mem_powersetCard.mpr (hQsub e he)
  have hKP : K ⊆ P10 := fun t ht => mem_powersetCard.mpr (hKsub t ht)
  have hQK_sub : Q ∪ K ⊆ P10 := union_subset hQP hKP
  have hQK_card : (Q ∪ K).card = Q.card + K.card := card_union_of_disjoint hdisj
  obtain ⟨t1, ht1K⟩ := hKne
  by_cases hex2 : ∃ t2 ∈ K, Disjoint t1 t2
  · obtain ⟨t2, ht2K, ht12⟩ := hex2
    have hU5_rest : (U5 \ (t1 ∪ t2)).card = 1 := by
      have hsub : t1 ∪ t2 ⊆ U5 := union_subset (hKsub t1 ht1K).1 (hKsub t2 ht2K).1
      have hcard := card_sdiff_add_card_eq_card hsub
      rw [card_union_of_disjoint ht12, (hKsub t1 ht1K).2, (hKsub t2 ht2K).2, hU5] at hcard
      omega
    obtain ⟨z, hz_eq⟩ := card_eq_one.mp hU5_rest
    have hz_mem : z ∈ U5 \ (t1 ∪ t2) := hz_eq ▸ mem_singleton_self z
    have hzU : z ∈ U5 := (mem_sdiff.mp hz_mem).1
    have hzt1 : z ∉ t1 := fun h => (mem_sdiff.mp hz_mem).2 (mem_union.mpr (Or.inl h))
    have hzt2 : z ∉ t2 := fun h => (mem_sdiff.mp hz_mem).2 (mem_union.mpr (Or.inr h))
    -- Every e in Q meets both t1 and t2, hence z ∉ e
    have hz_not_Q : ∀ e ∈ Q, z ∉ e := fun e he hze => by
      obtain ⟨a, ha⟩ := hhit e he t1 ht1K
      obtain ⟨b, hb⟩ := hhit e he t2 ht2K
      have haz : a ≠ z := fun h => hzt1 (h ▸ (mem_inter.mp ha).2)
      have hbz : b ≠ z := fun h => hzt2 (h ▸ (mem_inter.mp hb).2)
      have hab : a ≠ b := fun h => disjoint_left.mp ht12 (mem_inter.mp ha).2 (h ▸ (mem_inter.mp hb).2)
      have hsub : ({z, a, b} : Blk) ⊆ e := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hze
        · exact (mem_inter.mp ha).1
        · exact (mem_inter.mp hb).1
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem (by simp [haz.symm, hbz.symm]), card_pair hab, (hQsub e he).2] at h3
      omega
    obtain ⟨e, heQ⟩ := hQne
    obtain ⟨a, ha⟩ := hhit e heQ t1 ht1K
    obtain ⟨b, hb⟩ := hhit e heQ t2 ht2K
    obtain ⟨a', ha'a, ht1_eq⟩ := pair_other (hKsub t1 ht1K).2 (mem_inter.mp ha).2
    obtain ⟨b', hb'b, ht2_eq⟩ := pair_other (hKsub t2 ht2K).2 (mem_inter.mp hb).2
    have hab : a ≠ b := fun h => disjoint_left.mp ht12 (mem_inter.mp ha).2 (h ▸ (mem_inter.mp hb).2)
    have ha'b : a' ≠ b := fun h => disjoint_left.mp ht12 (by rw [ht1_eq]; simp) (h ▸ (mem_inter.mp hb).2)
    have hab' : a ≠ b' := fun h => disjoint_left.mp ht12 (mem_inter.mp ha).2 (h ▸ (by rw [ht2_eq]; simp : b' ∈ t2))
    have ha'b' : a' ≠ b' := fun h => disjoint_left.mp ht12 (by rw [ht1_eq]; simp) (h ▸ (by rw [ht2_eq]; simp : b' ∈ t2))
    have hza : z ≠ a := fun h => hzt1 (h ▸ (mem_inter.mp ha).2)
    have hzb : z ≠ b := fun h => hzt2 (h ▸ (mem_inter.mp hb).2)
    have hza' : z ≠ a' := fun h => hzt1 (h ▸ (by rw [ht1_eq]; simp : a' ∈ t1))
    have hzb' : z ≠ b' := fun h => hzt2 (h ▸ (by rw [ht2_eq]; simp : b' ∈ t2))
    have he_eq : e = {a, b} := by
      have hsub : ({a, b} : Blk) ⊆ e := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl; exact (mem_inter.mp ha).1; exact (mem_inter.mp hb).1
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hab, (hQsub e heQ).2])).symm
    have hmiss_e : ∀ p : Blk, Disjoint p e → p ∉ K := fun p hpe hpK => by
      obtain ⟨v, hv⟩ := hhit e heQ p hpK
      exact disjoint_left.mp hpe (mem_inter.mp hv).2 (mem_inter.mp hv).1
    have haU : a ∈ U5 := (hKsub t1 ht1K).1 (mem_inter.mp ha).2
    have hbU : b ∈ U5 := (hKsub t2 ht2K).1 (mem_inter.mp hb).2
    have ha'U : a' ∈ U5 := (hKsub t1 ht1K).1 (by rw [ht1_eq]; simp)
    have hb'U : b' ∈ U5 := (hKsub t2 ht2K).1 (by rw [ht2_eq]; simp)
    by_cases he2 : ({a', b'} : Blk) ∈ Q
    · -- All 4 pairs on z miss both Q and K
      let M4 : Spc := {{z, a}, {z, a'}, {z, b}, {z, b'}}
      have hM4_sub : M4 ⊆ P10 \ (Q ∪ K) := by
        intro p hp
        simp only [M4, mem_insert, mem_singleton] at hp
        refine mem_sdiff.mpr ⟨?_, fun hQK => ?_⟩
        · rcases hp with rfl | rfl | rfl | rfl
          · exact mem_powersetCard.mpr ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hzU; exact haU, card_pair hza⟩
          · exact mem_powersetCard.mpr ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hzU; exact ha'U, card_pair hza'⟩
          · exact mem_powersetCard.mpr ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hzU; exact hbU, card_pair hzb⟩
          · exact mem_powersetCard.mpr ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hzU; exact hb'U, card_pair hzb'⟩
        · rcases mem_union.mp hQK with hpQ | hpK
          · rcases hp with rfl | rfl | rfl | rfl <;> exact hz_not_Q _ hpQ (by simp)
          · rcases hp with rfl | rfl | rfl | rfl
            · obtain ⟨v, hv⟩ := hhit _ he2 _ hpK
              simp only [mem_inter, mem_insert, mem_singleton] at hv
              rcases hv.2 with rfl | rfl
              · rcases hv.1 with h | h; exact hza' h; exact hzb' h
              · rcases hv.1 with h | h; exact ha'a h.symm; exact hab' h
            · exact hmiss_e _ (by rw [he_eq, disjoint_left]; intro v hv1 hv2; simp at hv1 hv2; rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> contradiction) hpK
            · obtain ⟨v, hv⟩ := hhit _ he2 _ hpK
              simp only [mem_inter, mem_insert, mem_singleton] at hv
              rcases hv.2 with rfl | rfl
              · rcases hv.1 with h | h; exact hza' h; exact hzb' h
              · rcases hv.1 with h | h; exact ha'b h.symm; exact hb'b h.symm
            · exact hmiss_e _ (by rw [he_eq, disjoint_left]; intro v hv1 hv2; simp at hv1 hv2; rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> contradiction) hpK
      have hM4_card : M4.card = 4 := by
        have hne_pair : ∀ x y : Pt, x ≠ z → y ≠ z → x ≠ y → ({z, x} : Blk) ≠ {z, y} := fun x y _ _ hxy h => by
          have : x ∈ ({z, y} : Blk) := h ▸ by simp
          simp at this; rcases this with rfl | rfl; exact absurd rfl ‹_›; exact hxy rfl
        simp only [M4]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hne_pair b b' hzb.symm hzb'.symm hb'b.symm]
        · simp [hne_pair a' b hza'.symm hzb.symm ha'b, hne_pair a' b' hza'.symm hzb'.symm ha'b']
        · simp [hne_pair a a' hza.symm hza'.symm ha'a.symm, hne_pair a b hza.symm hzb.symm hab, hne_pair a b' hza.symm hzb'.symm hab']
      have hsd := card_sdiff_add_card_eq_card hQK_sub
      have h4 := card_le_card hM4_sub
      omega
    · -- {z, a'}, {z, b'}, {a', b'} all miss Q ∪ K
      let M3 : Spc := {{z, a'}, {z, b'}, {a', b'}}
      have hM3_sub : M3 ⊆ P10 \ (Q ∪ K) := by
        intro p hp
        simp only [M3, mem_insert, mem_singleton] at hp
        refine mem_sdiff.mpr ⟨?_, fun hQK => ?_⟩
        · rcases hp with rfl | rfl | rfl
          · exact mem_powersetCard.mpr ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hzU; exact ha'U, card_pair hza'⟩
          · exact mem_powersetCard.mpr ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hzU; exact hb'U, card_pair hzb'⟩
          · exact mem_powersetCard.mpr ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl; exact ha'U; exact hb'U, card_pair ha'b'⟩
        · rcases mem_union.mp hQK with hpQ | hpK
          · rcases hp with rfl | rfl | rfl
            · exact hz_not_Q _ hpQ (by simp)
            · exact hz_not_Q _ hpQ (by simp)
            · exact he2 hpQ
          · rcases hp with rfl | rfl | rfl
            · exact hmiss_e _ (by rw [he_eq, disjoint_left]; intro v hv1 hv2; simp at hv1 hv2; rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> contradiction) hpK
            · exact hmiss_e _ (by rw [he_eq, disjoint_left]; intro v hv1 hv2; simp at hv1 hv2; rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> contradiction) hpK
            · exact hmiss_e _ (by rw [he_eq, disjoint_left]; intro v hv1 hv2; simp at hv1 hv2; rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> contradiction) hpK
      have hM3_card : M3.card = 3 := by
        have h1 : ({z, a'} : Blk) ≠ {z, b'} := fun h => by
          have : a' ∈ ({z, b'} : Blk) := h ▸ by simp
          simp at this; rcases this with h' | h'; exact hza' h'.symm; exact ha'b' h'
        have h2 : ({z, a'} : Blk) ≠ {a', b'} := fun h => by
          have : z ∈ ({a', b'} : Blk) := h ▸ by simp
          simp at this; rcases this with h' | h'; exact hza' h'; exact hzb' h'
        have h3 : ({z, b'} : Blk) ≠ {a', b'} := fun h => by
          have : z ∈ ({a', b'} : Blk) := h ▸ by simp
          simp at this; rcases this with h' | h'; exact hza' h'; exact hzb' h'
        simp only [M3]
        rw [card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem (by simp [h3]), card_singleton]
      have hsd := card_sdiff_add_card_eq_card hQK_sub
      have h3 := card_le_card hM3_sub
      omega
  · push Not at hex2
    -- All 3 pairs inside U5 \ t1 miss Q ∪ K
    let M3 := (U5 \ t1).powersetCard 2
    have hU3 : (U5 \ t1).card = 3 := by
      have := card_sdiff_add_card_eq_card (hKsub t1 ht1K).1
      rw [(hKsub t1 ht1K).2, hU5] at this; omega
    have hM3_card : M3.card = 3 := by rw [card_powersetCard, hU3]; decide
    have hM3_sub : M3 ⊆ P10 \ (Q ∪ K) := by
      intro p hp
      obtain ⟨hpU, hp2⟩ := mem_powersetCard.mp hp
      have hdisj_t1 : Disjoint t1 p := disjoint_left.mpr fun v hvt1 hvp => (mem_sdiff.mp (hpU hvp)).2 hvt1
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hpU.trans sdiff_subset, hp2⟩, fun hQK => ?_⟩
      rcases mem_union.mp hQK with hpQ | hpK
      · obtain ⟨v, hv⟩ := hhit p hpQ t1 ht1K
        exact disjoint_left.mp hdisj_t1 (mem_inter.mp hv).2 (mem_inter.mp hv).1
      · exact hex2 p hpK hdisj_t1
    have hsd := card_sdiff_add_card_eq_card hQK_sub
    have h3 := card_le_card hM3_sub
    omega

/- ## Section 5: Complete Fano7 Solver -/

private lemma card_sdiff_ge {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card - B.card ≤ (A \ B).card := by
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
  omega

set_option maxHeartbeats 2400000 in
private theorem solve_fano7 {T F : Spc} (hT : Packing T)
    {x y : Pt} (hyx : y ≠ x) (hx : d T x = 1) (hy : d T y = 1)
    (hT12 : T.card ≤ 12)
    (hFT : F ⊆ T) (hF7 : F.card = 7)
    (hFint : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) :
    SaturatedRecovery T := by
  let W7 : Blk := F.biUnion id
  let U5 : Blk := (univ : Blk) \ W7
  obtain ⟨hW7_card, hU5_card, hdF_eq3, hW7_deg3, hF_cover_W7, hTF_inter_W7⟩ :=
    fano_structure hT hFT hF7 hFint
  obtain ⟨c, hc_prop, hc_F_surj, hc_F_inj, hc_TF_inj, hfreeW_card⟩ :=
    fano_paired7 hT hT12 hFT hF7 hFint
  have hxU : x ∈ U5 := mem_sdiff.mpr ⟨mem_univ x, fun h => by have := hW7_deg3 x h; omega⟩
  have hyU : y ∈ U5 := mem_sdiff.mpr ⟨mem_univ y, fun h => by have := hW7_deg3 y h; omega⟩
  let T30 : Spc := (T \ F).filter fun t => Disjoint t W7
  let T21 : Spc := (T \ F).filter fun t => (t ∩ W7).Nonempty
  have hT30_sub : T30 ⊆ T \ F := filter_subset _ _
  have hT21_sub : T21 ⊆ T \ F := filter_subset _ _
  have hT30_T21_disj : Disjoint T30 T21 := disjoint_left.mpr fun t h1 h2 => by
    obtain ⟨w, hw⟩ := (mem_filter.mp h2).2
    exact disjoint_left.mp (mem_filter.mp h1).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
  have hTF_eq : T \ F = T30 ∪ T21 := by
    ext t; simp only [T30, T21, mem_union, mem_filter]
    constructor
    · intro ht
      by_cases hne : (t ∩ W7).Nonempty
      · exact Or.inr ⟨ht, hne⟩
      · exact Or.inl ⟨ht, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hT30_card_3 : ∀ t ∈ T30, t ⊆ U5 ∧ t.card = 3 := fun t ht => by
    obtain ⟨htTF, hdisj⟩ := mem_filter.mp ht
    refine ⟨fun v hv => mem_sdiff.mpr ⟨mem_univ v, disjoint_left.mp hdisj hv⟩,
      Packing.size hT t (mem_sdiff.mp htTF).1⟩
  have hT21_card_2 : ∀ t ∈ T21, (t ∩ U5).card = 2 ∧ (t ∩ W7).card = 1 := fun t ht => by
    obtain ⟨htTF, hne⟩ := mem_filter.mp ht
    have hle : (t ∩ W7).card ≤ 1 := hTF_inter_W7 t htTF
    have hpos := card_pos.mpr hne
    have h1 : (t ∩ W7).card = 1 := by omega
    have hpart : (t ∩ U5).card + (t ∩ W7).card = t.card := by
      have heq : t ∩ U5 = t \ W7 := by ext v; simp [U5]
      rw [heq]; exact card_sdiff_add_card_inter t W7
    have ht3 := Packing.size hT t (mem_sdiff.mp htTF).1
    exact ⟨by omega, h1⟩
  let a_deg (u : Pt) : ℕ := d T30 u
  let b_deg (u : Pt) : ℕ := d T21 u
  have hd_split : ∀ u ∈ U5, d T u = a_deg u + b_deg u := fun u hu => by
    have hFu : d F u = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht =>
      (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩))
    have h1 : T.filter (fun t => u ∈ t) = (T \ F).filter (fun t => u ∈ t) := by
      ext t; simp only [mem_filter, mem_sdiff]
      constructor
      · intro ⟨htT, hut⟩; exact ⟨⟨htT, fun htF => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, htF, hut⟩)⟩, hut⟩
      · intro ⟨⟨htT, _⟩, hut⟩; exact ⟨htT, hut⟩
    change (T.filter fun t => u ∈ t).card = (T30.filter fun t => u ∈ t).card + (T21.filter fun t => u ∈ t).card
    rw [h1, hTF_eq, filter_union, card_union_of_disjoint (disjoint_filter_filter hT30_T21_disj)]
  -- Pairs inside U5 not covered by T
  let GU5 : Spc := (PairsLocal (complete T)).filter fun e => e ⊆ U5
  have hmem_GU5 : ∀ u ∈ U5, ∀ v ∈ U5, u ≠ v →
      (({u, v} : Blk) ∈ GU5 ↔ (∀ t ∈ T30, ¬ (u ∈ t ∧ v ∈ t)) ∧ (∀ t ∈ T21, ¬ (u ∈ t ∧ v ∈ t))) := by
    intro u hu v hv huv
    change ({u, v} : Blk) ∈ (PairsLocal (complete T)).filter (fun e => e ⊆ U5) ↔ _
    rw [mem_filter]
    constructor
    · rintro ⟨heP, _⟩
      have hnt := (mem_pairs_complete hT huv).mp heP
      exact ⟨fun t ht => hnt t (mem_sdiff.mp (hT30_sub ht)).1,
             fun t ht => hnt t (mem_sdiff.mp (hT21_sub ht)).1⟩
    · rintro ⟨h30, h21⟩
      refine ⟨(mem_pairs_complete hT huv).mpr fun t htT hmem => ?_, ?_⟩
      · have hntF : t ∉ F := fun htF => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨t, htF, hmem.1⟩)
        have htTF : t ∈ T \ F := mem_sdiff.mpr ⟨htT, hntF⟩
        rw [hTF_eq] at htTF
        rcases mem_union.mp htTF with ht30 | ht21
        · exact h30 t ht30 hmem
        · exact h21 t ht21 hmem
      · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have hGU5_card : GU5.card + 3 * T30.card + T21.card = 10 := by
    let P10 := U5.powersetCard 2
    have hP10 : P10.card = 10 := by rw [card_powersetCard, hU5_card]; decide
    let C30 := T30.biUnion fun t => t.powersetCard 2
    let C21 := T21.image fun t => t ∩ U5
    have hC30_card : C30.card = 3 * T30.card := by
      have hdisj : (T30 : Set Blk).PairwiseDisjoint fun t => t.powersetCard 2 := by
        intro t1 ht1 t2 ht2 hne
        simp only [Function.onFun, disjoint_left]; intro p hp1 hp2
        have hsub : p ⊆ t1 ∩ t2 := subset_inter (mem_powersetCard.mp hp1).1 (mem_powersetCard.mp hp2).1
        have h2 := card_le_card hsub; rw [(mem_powersetCard.mp hp1).2] at h2
        have := Packing.linear hT t1 (mem_sdiff.mp (hT30_sub ht1)).1 t2 (mem_sdiff.mp (hT30_sub ht2)).1 hne
        omega
      rw [card_biUnion hdisj]
      have h3 : ∀ t ∈ T30, (t.powersetCard 2).card = 3 := fun t ht => by
        rw [card_powersetCard, (hT30_card_3 t ht).2]; decide
      rw [sum_congr rfl h3]; simp [mul_comm]
    have hC21_card : C21.card = T21.card := card_image_of_injOn fun t1 ht1 t2 ht2 heq => by
      by_contra hne
      (try dsimp only at heq); have hsub : t1 ∩ U5 ⊆ t1 ∩ t2 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (heq ▸ hv)).1⟩
      have h2 := card_le_card hsub; rw [(hT21_card_2 t1 ht1).1] at h2
      have := Packing.linear hT t1 (mem_sdiff.mp (hT21_sub ht1)).1 t2 (mem_sdiff.mp (hT21_sub ht2)).1 hne
      omega
    have hdisj_30_21 : Disjoint C30 C21 := disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨t1, ht1, hp_t1⟩ := mem_biUnion.mp hp1
      obtain ⟨t2, ht2, rfl⟩ := mem_image.mp hp2
      have hne : t1 ≠ t2 := fun h => disjoint_left.mp hT30_T21_disj ht1 (h ▸ ht2)
      have hsub : t2 ∩ U5 ⊆ t1 ∩ t2 := subset_inter (mem_powersetCard.mp hp_t1).1 inter_subset_left
      have h2 := card_le_card hsub; rw [(hT21_card_2 t2 ht2).1] at h2
      have := Packing.linear hT t1 (mem_sdiff.mp (hT30_sub ht1)).1 t2 (mem_sdiff.mp (hT21_sub ht2)).1 hne
      omega
    have hpart : P10 = GU5 ∪ (C30 ∪ C21) := by
      ext p; simp only [P10, mem_powersetCard, mem_union, C30, C21, mem_biUnion, mem_image]
      constructor
      · intro ⟨hpU, hp2⟩
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < p.card)
        obtain ⟨v, hvu, rfl⟩ := pair_other hp2 hu
        have huU : u ∈ U5 := hpU (by simp)
        have hvU : v ∈ U5 := hpU (by simp)
        by_cases hG : ({u, v} : Blk) ∈ GU5
        · exact Or.inl hG
        · right
          rw [hmem_GU5 u huU v hvU hvu.symm] at hG
          push Not at hG
          by_cases h30 : ∃ t ∈ T30, u ∈ t ∧ v ∈ t
          · obtain ⟨t, ht, hut, hvt⟩ := h30
            left; refine ⟨t, ht, ?_, card_pair hvu.symm⟩
            intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hut; exact hvt
          · push Not at h30
            obtain ⟨t, ht, hut, hvt⟩ := hG h30
            right; refine ⟨t, ht, ?_⟩
            have hsub : ({u, v} : Blk) ⊆ t ∩ U5 := by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact mem_inter.mpr ⟨hut, huU⟩
              · exact mem_inter.mpr ⟨hvt, hvU⟩
            exact (eq_of_subset_of_card_le hsub (by rw [card_pair hvu.symm, (hT21_card_2 t ht).1])).symm
      · rintro (hpG | ⟨t, ht, hp⟩ | ⟨t, ht, rfl⟩)
        · obtain ⟨hpP, hpU⟩ := mem_filter.mp hpG
          exact ⟨hpU, (mem_filter.mp hpP).2⟩
        · exact ⟨hp.1.trans (hT30_card_3 t ht).1, hp.2⟩
        · exact ⟨inter_subset_right, (hT21_card_2 t ht).1⟩
    have hdisj_G : Disjoint GU5 (C30 ∪ C21) := disjoint_left.mpr fun p hpG hpC => by
      obtain ⟨hpP, hpU⟩ := mem_filter.mp hpG
      have hp2 : p.card = 2 := (mem_filter.mp hpP).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < p.card)
      obtain ⟨v, hvu, rfl⟩ := pair_other hp2 hu
      have hnt := (hmem_GU5 u (hpU (by simp)) v (hpU (by simp)) hvu.symm).mp hpG
      rcases mem_union.mp hpC with h30 | h21
      · obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp h30
        exact hnt.1 t ht ⟨(mem_powersetCard.mp hpt).1 (by simp), (mem_powersetCard.mp hpt).1 (by simp)⟩
      · obtain ⟨t, ht, heq⟩ := mem_image.mp h21
        have hu' : u ∈ t ∩ U5 := heq ▸ by simp
        have hv' : v ∈ t ∩ U5 := heq ▸ by simp
        exact hnt.2 t ht ⟨(mem_inter.mp hu').1, (mem_inter.mp hv').1⟩
    have htot : P10.card = GU5.card + (C30.card + C21.card) := by
      rw [hpart, card_union_of_disjoint hdisj_G, card_union_of_disjoint hdisj_30_21]
    omega
  -- Per-vertex degree in GU5 and W7-neighbors
  have hdeg_GU5 : ∀ u ∈ U5, d GU5 u + 2 * a_deg u + b_deg u = 4 := fun u hu => by
    let N30 := (T30.filter fun t => u ∈ t).biUnion fun t => t.erase u
    let N21 := (T21.filter fun t => u ∈ t).biUnion fun t => (t ∩ U5).erase u
    let NG := (GU5.filter fun e => u ∈ e).biUnion fun e => e.erase u
    have hN30_card : N30.card = 2 * a_deg u := by
      have hdisj : ((T30.filter fun t => u ∈ t) : Set Blk).PairwiseDisjoint fun t => t.erase u := by
        intro t1 ht1 t2 ht2 hne; simp only [Function.onFun, disjoint_left]; intro z hz1 hz2
        have hsub : ({u, z} : Blk) ⊆ t1 ∩ t2 := by
          intro v hv; simp at hv; rcases hv with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩
        have h2 := card_le_card hsub; rw [card_pair (mem_erase.mp hz1).1.symm] at h2
        have := Packing.linear hT t1 (mem_sdiff.mp (hT30_sub (mem_filter.mp ht1).1)).1 t2 (mem_sdiff.mp (hT30_sub (mem_filter.mp ht2).1)).1 hne
        omega
      rw [card_biUnion hdisj]
      have h2 : ∀ t ∈ T30.filter (fun t => u ∈ t), (t.erase u).card = 2 := fun t ht => by
        rw [card_erase_of_mem (mem_filter.mp ht).2, (hT30_card_3 t (mem_filter.mp ht).1).2]
      rw [sum_congr rfl h2]; simp [a_deg, d, mul_comm]
    have hN21_card : N21.card = b_deg u := by
      have hdisj : ((T21.filter fun t => u ∈ t) : Set Blk).PairwiseDisjoint fun t => (t ∩ U5).erase u := by
        intro t1 ht1 t2 ht2 hne; simp only [Function.onFun, disjoint_left]; intro z hz1 hz2
        have hsub : ({u, z} : Blk) ⊆ t1 ∩ t2 := by
          intro v hv; simp at hv; rcases hv with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
          · exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hz1).2).1, (mem_inter.mp (mem_erase.mp hz2).2).1⟩
        have h2 := card_le_card hsub; rw [card_pair (mem_erase.mp hz1).1.symm] at h2
        have := Packing.linear hT t1 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht1).1)).1 t2 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht2).1)).1 hne
        omega
      rw [card_biUnion hdisj]
      have h1 : ∀ t ∈ T21.filter (fun t => u ∈ t), ((t ∩ U5).erase u).card = 1 := fun t ht => by
        rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hu⟩), (hT21_card_2 t (mem_filter.mp ht).1).1]
      rw [sum_congr rfl h1]; simp [b_deg, d]
    have hNG_card : NG.card = d GU5 u := by
      have hdisj : ((GU5.filter fun e => u ∈ e) : Set Blk).PairwiseDisjoint fun e => e.erase u := by
        intro e1 he1 e2 he2 hne; simp only [Function.onFun, disjoint_left]; intro z hz1 hz2
        have h1 : e1 = {u, z} := by
          obtain ⟨v, hvu, hv⟩ := pair_other (mem_filter.mp (mem_filter.mp (mem_filter.mp he1).1).1).2 (mem_filter.mp he1).2
          have hzv : z = v := by
            have hz' := (mem_erase.mp hz1).2; rw [hv] at hz'; simp at hz'
            rcases hz' with h | h; exact absurd h (mem_erase.mp hz1).1; exact h
          rw [hv, hzv]
        have h2 : e2 = {u, z} := by
          obtain ⟨v, hvu, hv⟩ := pair_other (mem_filter.mp (mem_filter.mp (mem_filter.mp he2).1).1).2 (mem_filter.mp he2).2
          have hzv : z = v := by
            have hz' := (mem_erase.mp hz2).2; rw [hv] at hz'; simp at hz'
            rcases hz' with h | h; exact absurd h (mem_erase.mp hz2).1; exact h
          rw [hv, hzv]
        exact hne (h1.trans h2.symm)
      rw [card_biUnion hdisj]
      have h1 : ∀ e ∈ GU5.filter (fun e => u ∈ e), (e.erase u).card = 1 := fun e he => by
        rw [card_erase_of_mem (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2]
      rw [sum_congr rfl h1]; simp [d]
    have hpart : U5.erase u = NG ∪ (N30 ∪ N21) := by
      ext v; simp only [mem_erase, mem_union, NG, N30, N21, mem_biUnion, mem_filter, mem_inter]
      constructor
      · rintro ⟨hvu, hvU⟩
        by_cases hG : ({u, v} : Blk) ∈ GU5
        · left; exact ⟨{u, v}, ⟨hG, by simp⟩, hvu, by simp⟩
        · right; rw [hmem_GU5 u hu v hvU hvu.symm] at hG; push Not at hG
          by_cases h30 : ∃ t ∈ T30, u ∈ t ∧ v ∈ t
          · obtain ⟨t, ht, hut, hvt⟩ := h30; left; exact ⟨t, ⟨ht, hut⟩, hvu, hvt⟩
          · push Not at h30; obtain ⟨t, ht, hut, hvt⟩ := hG h30
            right; exact ⟨t, ⟨ht, hut⟩, hvu, hvt, hvU⟩
      · rintro (⟨e, ⟨heG, hue⟩, hvu, hve⟩ | ⟨t, ⟨ht, _⟩, hvu, hvt⟩ | ⟨t, _, hvu, _, hvU⟩)
        · exact ⟨hvu, (mem_filter.mp heG).2 hve⟩
        · exact ⟨hvu, (hT30_card_3 t ht).1 hvt⟩
        · exact ⟨hvu, hvU⟩
    have hdisj_30_21 : Disjoint N30 N21 := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨t1, ht1, hv1⟩ := mem_biUnion.mp h1; obtain ⟨hvu, hvt1⟩ := mem_erase.mp hv1
      obtain ⟨t2, ht2, hv2⟩ := mem_biUnion.mp h2; obtain ⟨_, hvt2⟩ := mem_erase.mp hv2
      have hne : t1 ≠ t2 := fun h => disjoint_left.mp hT30_T21_disj (mem_filter.mp ht1).1 (h ▸ (mem_filter.mp ht2).1)
      have hsub : ({u, v} : Blk) ⊆ t1 ∩ t2 := by
        intro z hz; simp at hz; rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨hvt1, (mem_inter.mp hvt2).1⟩
      have h2 := card_le_card hsub; rw [card_pair hvu.symm] at h2
      have := Packing.linear hT t1 (mem_sdiff.mp (hT30_sub (mem_filter.mp ht1).1)).1 t2 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht2).1)).1 hne
      omega
    have hdisj_G : Disjoint NG (N30 ∪ N21) := disjoint_left.mpr fun v hG hC => by
      obtain ⟨e, he, hvG⟩ := mem_biUnion.mp hG; obtain ⟨hvu, hve⟩ := mem_erase.mp hvG
      have he_eq : e = {u, v} := by
        obtain ⟨w, hwu, hw⟩ := pair_other (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2 (mem_filter.mp he).2
        rw [hw] at hve; simp at hve; rcases hve with rfl | rfl
        · exact absurd rfl hvu
        · exact hw
      have hnt := (hmem_GU5 u hu v ((mem_filter.mp (mem_filter.mp he).1).2 hve) hvu.symm).mp (he_eq ▸ (mem_filter.mp he).1)
      rcases mem_union.mp hC with h30 | h21
      · obtain ⟨t, ht, hvt'⟩ := mem_biUnion.mp h30; have hvt := (mem_erase.mp hvt').2
        exact hnt.1 t (mem_filter.mp ht).1 ⟨(mem_filter.mp ht).2, hvt⟩
      · obtain ⟨t, ht, hvt'⟩ := mem_biUnion.mp h21; have hvt := (mem_erase.mp hvt').2
        exact hnt.2 t (mem_filter.mp ht).1 ⟨(mem_filter.mp ht).2, (mem_inter.mp hvt).1⟩
    have htot : (U5.erase u).card = NG.card + (N30.card + N21.card) := by
      rw [hpart, card_union_of_disjoint hdisj_G, card_union_of_disjoint hdisj_30_21]
    rw [card_erase_of_mem hu, hU5_card, hNG_card, hN30_card, hN21_card] at htot
    omega
  have hpNbr_W7 : ∀ u ∈ U5, (pNbr T u ∩ W7).card = 7 - b_deg u := fun u hu => by
    have hsplit : (pNbr T u ∩ U5).card + (pNbr T u ∩ W7).card = (pNbr T u).card := by
      have heq : pNbr T u ∩ U5 = pNbr T u \ W7 := by ext v; simp [U5]
      rw [heq]; exact card_sdiff_add_card_inter (pNbr T u) W7
    have hU : (pNbr T u ∩ U5).card = d GU5 u := by
      refine card_bij (fun v _ => ({u, v} : Blk)) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvP, hvU⟩ := mem_inter.mp hv
        obtain ⟨_, hvu, hnt⟩ := mem_filter.mp hvP
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_pairs_complete hT hvu.symm).mpr hnt, ?_⟩, by simp⟩
        intro z hz; simp at hz; rcases hz with rfl | rfl; exact hu; exact hvU
      · intro v1 hv1 v2 hv2 heq
        have hv1u : v1 ≠ u := (mem_filter.mp (mem_inter.mp hv1).1).2.1
        have : v1 ∈ ({u, v2} : Blk) := heq ▸ by simp
        simp at this; rcases this with rfl | rfl; exact absurd rfl hv1u; rfl
      · intro e he
        obtain ⟨heG, hue⟩ := mem_filter.mp he
        obtain ⟨heP, heU⟩ := mem_filter.mp heG
        obtain ⟨v, hvu, rfl⟩ := pair_other (mem_filter.mp heP).2 hue
        exact ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hvu, (mem_pairs_complete hT hvu.symm).mp heP⟩, heU (by simp)⟩, rfl⟩
    have hpn := card_pNbr hT u
    have hdu := hd_split u hu
    have hgu := hdeg_GU5 u hu
    omega
  -- Color capacities for W7-matching: cap j = 1 if j has a T21 triple, else 2
  let is21 (j : Col7) : Prop := ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j
  let cap (j : Col7) : ℕ := if is21 j then 1 else 2
  have hfreeW_cap : ∀ j : Col7, (W7 \ covV c j).card = cap j + 2 := fun j => by
    rw [hfreeW_card j]
    simp only [cap, is21]
    have hiff : (∃ t, ∃ ht : t ∈ T \ F, c ⟨t, (mem_sdiff.mp ht).1⟩ = j ∧ (t ∩ W7).Nonempty) ↔
        (∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j) := by
      constructor
      · rintro ⟨t, htTF, hct, hne⟩; exact ⟨t, mem_filter.mpr ⟨htTF, hne⟩, hct⟩
      · rintro ⟨t, ht21, hct⟩; exact ⟨t, (mem_filter.mp ht21).1, hct, (mem_filter.mp ht21).2⟩
    by_cases h : ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  -- Finish helper: given u0 ∈ U5 with d T u0 = 1, N0 covering GU5, and C : Pt → Finset Col7 with
  -- C u ⊆ free colors of u after N0, |C u| = rem(u0, u), and color load ≤ cap j,
  -- greedily assign W7-edges color by color and finish via recovery_of_hard_star!
  have hfinish : ∀ (u0 : Pt), u0 ∈ U5 → d T u0 = 1 →
      ∀ (N0 : Col7 → Spc), Compat7 T c N0 →
        usedEdges N0 = GU5 →
        ∀ (C : Pt → Finset Col7),
          (∀ u ∈ U5, ∀ j ∈ C u, u ∈ uncV c j ∧ ∀ e ∈ N0 j, u ∉ e) →
          (∀ u ∈ U5, (C u).card = (if u = u0 then 2 else 3) - b_deg u) →
          (∀ j : Col7, (U5.filter fun u => j ∈ C u).card ≤ cap j) →
          SaturatedRecovery T := by
    intro u0 hu0U hdu0 N0 hN0 hN0_eq C hC_free hC_card hC_cap
    -- By induction on J : Finset Col7, add W7-edges for all (u, j) with u ∈ U5, j ∈ C u ∩ J
    have hN0_inU5 : ∀ j : Col7, ∀ e ∈ N0 j, e ⊆ U5 := fun j e he => by
      have h1 : e ∈ usedEdges N0 := mem_biUnion.mpr ⟨j, mem_univ j, he⟩
      rw [hN0_eq] at h1; exact (mem_filter.mp h1).2
    have hstep : ∀ J : Finset Col7, ∃ N : Col7 → Spc,
        Compat7 T c N ∧
        (∀ j ∉ J, N j = N0 j) ∧
        (∀ j, N0 j ⊆ N j) ∧
        (∀ j ∈ J, ∀ u ∈ U5, (∃ e ∈ N j, u ∈ e ∧ (e ∩ W7).Nonempty) ↔ j ∈ C u) ∧
        (∀ u ∈ U5, ((usedEdges N \ GU5).filter fun e => u ∈ e).card = (C u ∩ J).card) ∧
        (∀ e ∈ usedEdges N \ GU5, ∃ u ∈ U5, ∃ w ∈ W7, e = {u, w}) := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
        refine ⟨N0, hN0, fun _ _ => rfl, fun _ => Subset.rfl, fun _ h => absurd h (notMem_empty _), ?_, ?_⟩
        · intro u _; simp [hN0_eq]
        · intro e he; rw [hN0_eq, sdiff_self] at he; exact absurd he (notMem_empty _)
      | @insert j J hjJ ih =>
        obtain ⟨N, hN, hN_out, hN0_sub, hN_J, hN_cnt, hN_cross⟩ := ih
        let Sj := U5.filter fun u => j ∈ C u
        have hSj_le : Sj.card ≤ cap j := hC_cap j
        have hSj_le2 : Sj.card ≤ 2 := by
          have : cap j ≤ 2 := by simp only [cap]; split_ifs <;> omega
          omega
        -- Helper: for any u ∈ Sj and any forbidden set Fw ⊆ W7 of size ≤ 1 (if |freeW| - 2 ≥ |Fw| + 1), pick w ∈ freeW \ Fw
        have hpick : ∀ u ∈ Sj, ∀ Fw : Blk, Fw.card + 2 < (W7 \ covV c j).card →
            ∃ w ∈ W7 \ covV c j, w ∈ pNbr T u ∧ ({u, w} : Blk) ∉ usedEdges N ∧ w ∉ Fw := by
          intro u huSj Fw hFw
          have huU : u ∈ U5 := (mem_filter.mp huSj).1
          have hju : j ∈ C u := (mem_filter.mp huSj).2
          have hused_W : (((usedEdges N \ GU5).filter fun e => u ∈ e).biUnion fun e => e ∩ W7).card ≤ (C u ∩ J).card := by
            have h1 : ∀ e ∈ (usedEdges N \ GU5).filter (fun e => u ∈ e), (e ∩ W7).card = 1 := fun e he => by
              obtain ⟨u', hu'U, w', hw'W, rfl⟩ := hN_cross e (mem_filter.mp he).1
              have hne : u' ≠ w' := fun h => (mem_sdiff.mp hu'U).2 (h ▸ hw'W)
              have heq : ({u', w'} : Blk) ∩ W7 = {w'} := by
                ext z; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hzW⟩; exact absurd hzW (mem_sdiff.mp hu'U).2; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hw'W⟩
              rw [heq, card_singleton]
            calc (((usedEdges N \ GU5).filter fun e => u ∈ e).biUnion fun e => e ∩ W7).card
                ≤ ∑ e ∈ (usedEdges N \ GU5).filter (fun e => u ∈ e), (e ∩ W7).card := card_biUnion_le
              _ = ((usedEdges N \ GU5).filter fun e => u ∈ e).card := by rw [sum_congr rfl h1]; simp
              _ = (C u ∩ J).card := hN_cnt u huU
          have hCuJ_lt : (C u ∩ J).card + 1 ≤ (C u).card := by
            have hsub : insert j (C u ∩ J) ⊆ C u := insert_subset hju inter_subset_left
            have := card_le_card hsub
            rw [card_insert_of_notMem (fun h => hjJ (mem_inter.mp h).2)] at this
            exact this
          have hCu_eq := hC_card u huU
          have hmiss_W : (W7 \ (pNbr T u ∩ W7)).card = b_deg u := by
            have h1 := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := pNbr T u) (s₂ := W7))
            rw [hpNbr_W7 u huU, hW7_card] at h1
            have hb_le7 : b_deg u ≤ 7 := by have := hdeg_GU5 u huU; omega
            omega
          let BadW := (W7 \ (pNbr T u ∩ W7)) ∪ (((usedEdges N \ GU5).filter fun e => u ∈ e).biUnion fun e => e ∩ W7) ∪ Fw
          have hBad_lt : BadW.card < (W7 \ covV c j).card := by
            have h1 : BadW.card ≤ ((W7 \ (pNbr T u ∩ W7)) ∪ (((usedEdges N \ GU5).filter fun e => u ∈ e).biUnion fun e => e ∩ W7)).card + Fw.card :=
              card_union_le _ _
            have h2 := card_union_le (W7 \ (pNbr T u ∩ W7)) (((usedEdges N \ GU5).filter fun e => u ∈ e).biUnion fun e => e ∩ W7)
            have hbound : b_deg u + (C u ∩ J).card ≤ 2 := by
              by_cases hu0 : u = u0
              · rw [if_pos hu0] at hCu_eq; omega
              · rw [if_neg hu0] at hCu_eq; omega
            omega
          have hpos : 0 < ((W7 \ covV c j) \ BadW).card := by
            have := card_sdiff_ge (W7 \ covV c j) BadW; omega
          obtain ⟨w, hw⟩ := card_pos.mp hpos
          obtain ⟨hw_free, hwnBad⟩ := mem_sdiff.mp hw
          have hwW : w ∈ W7 := (mem_sdiff.mp hw_free).1
          have hwn1 : w ∉ W7 \ (pNbr T u ∩ W7) := fun h => hwnBad (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h))))
          have hwn2 : w ∉ ((usedEdges N \ GU5).filter fun e => u ∈ e).biUnion fun e => e ∩ W7 :=
            fun h => hwnBad (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h))))
          have hwnFw : w ∉ Fw := fun h => hwnBad (mem_union.mpr (Or.inr h))
          have hw_pn : w ∈ pNbr T u := by
            by_contra hnpn
            exact hwn1 (mem_sdiff.mpr ⟨hwW, fun h => hnpn (mem_inter.mp h).1⟩)
          have hne_used : ({u, w} : Blk) ∉ usedEdges N := fun hused => by
            have hnotG : ({u, w} : Blk) ∉ GU5 := fun hG =>
              (mem_sdiff.mp ((mem_filter.mp hG).2 (by simp))).2 hwW
            exact hwn2 (mem_biUnion.mpr ⟨{u, w}, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hused, hnotG⟩, by simp⟩,
              mem_inter.mpr ⟨by simp, hwW⟩⟩)
          exact ⟨w, hw_free, hw_pn, hne_used, hwnFw⟩
        -- Helper for adding one (u, w) in color j
        have hadd1 : ∀ (M : Col7 → Spc), Compat7 T c M →
            (∀ u ∈ Sj, ∀ e ∈ M j, u ∉ e) →
            ∀ u ∈ Sj, ∀ w ∈ W7 \ covV c j, w ∈ pNbr T u → ({u, w} : Blk) ∉ usedEdges M →
            (∀ e ∈ M j, w ∉ e) →
            Compat7 T c (addEdge M j u w) := by
          intro M hM hMj_u u huSj w hw_free hw_pn hne_used hMj_w
          have huU : u ∈ U5 := (mem_filter.mp huSj).1
          have hju : j ∈ C u := (mem_filter.mp huSj).2
          have huw : u ≠ w := fun h => (mem_sdiff.mp huU).2 (h ▸ (mem_sdiff.mp hw_free).1)
          have hw_unc : w ∈ uncV c j := mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp hw_free).2⟩
          exact compat7_addEdge hT hM huw hw_pn (hC_free u huU j hju).1 hw_unc
            (fun h => by obtain ⟨e, he, hue⟩ := mem_biUnion.mp h; exact hMj_u u huSj e he hue)
            (fun h => by obtain ⟨e, he, hwe⟩ := mem_biUnion.mp h; exact hMj_w e he hwe) hne_used
        -- Helper: N j = N0 j has no vertices in W7, and no vertex u ∈ Sj
        have hNj_noW : ∀ w ∈ W7, ∀ e ∈ N j, w ∉ e := fun w hwW e he hwe => by
          rw [hN_out j hjJ] at he
          exact (mem_sdiff.mp (hN0_inU5 j e he hwe)).2 hwW
        have hNj_noSj : ∀ u ∈ Sj, ∀ e ∈ N j, u ∉ e := fun u huSj e he => by
          rw [hN_out j hjJ] at he
          exact (hC_free u (mem_filter.mp huSj).1 j (mem_filter.mp huSj).2).2 e he
        -- Case split on Sj.card ∈ {0, 1, 2}
        by_cases hS0 : Sj.card = 0
        · have hSj_emp : Sj = ∅ := card_eq_zero.mp hS0
          refine ⟨N, hN, fun k hk => hN_out k (fun h => hk (mem_insert_of_mem h)), hN0_sub, ?_, ?_, hN_cross⟩
          · intro k hk u huU
            rcases mem_insert.mp hk with rfl | hkJ
            · constructor
              · rintro ⟨e, he, _, ⟨w, hw⟩⟩
                exact absurd (mem_inter.mp hw).1 (hNj_noW w (mem_inter.mp hw).2 e he)
              · intro hju; exact absurd (mem_filter.mpr ⟨huU, hju⟩) (hSj_emp ▸ notMem_empty u)
            · exact hN_J k hkJ u huU
          · intro u huU
            have hjn : j ∉ C u := fun hju => absurd (mem_filter.mpr ⟨huU, hju⟩) (hSj_emp ▸ notMem_empty u)
            have heq : C u ∩ insert j J = C u ∩ J := by
              ext k; simp only [mem_inter, mem_insert]
              constructor
              · rintro ⟨hkC, rfl | hkJ⟩; exact absurd hkC hjn; exact ⟨hkC, hkJ⟩
              · rintro ⟨hkC, hkJ⟩; exact ⟨hkC, Or.inr hkJ⟩
            rw [heq]; exact hN_cnt u huU
        · by_cases hS1 : Sj.card = 1
          · obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp hS1
            have hu1Sj : u1 ∈ Sj := hu1_eq ▸ mem_singleton_self u1
            have hu1U : u1 ∈ U5 := (mem_filter.mp hu1Sj).1
            have hju1 : j ∈ C u1 := (mem_filter.mp hu1Sj).2
            have hfw3 : 3 ≤ (W7 \ covV c j).card := by
              rw [hfreeW_cap j]; simp only [cap]; split_ifs <;> omega
            obtain ⟨w1, hw1_free, hw1_pn, hne1, _⟩ := hpick u1 hu1Sj ∅ (by simp; omega)
            have hw1W : w1 ∈ W7 := (mem_sdiff.mp hw1_free).1
            let N1 := addEdge N j u1 w1
            have hN1 : Compat7 T c N1 := hadd1 N hN hNj_noSj u1 hu1Sj w1 hw1_free hw1_pn hne1 (hNj_noW w1 hw1W)
            have hN1_used : usedEdges N1 = insert {u1, w1} (usedEdges N) := usedEdges_addEdge N j u1 w1
            have hnotG1 : ({u1, w1} : Blk) ∉ GU5 := fun hG => (mem_sdiff.mp ((mem_filter.mp hG).2 (by simp))).2 hw1W
            have hnotU1 : ({u1, w1} : Blk) ∉ usedEdges N \ GU5 := fun h => hne1 (mem_sdiff.mp h).1
            have hsd1 : usedEdges N1 \ GU5 = insert {u1, w1} (usedEdges N \ GU5) := by
              rw [hN1_used]; ext e; simp only [mem_sdiff, mem_insert]
              constructor
              · rintro ⟨rfl | he, hnG⟩; exact Or.inl rfl; exact Or.inr ⟨he, hnG⟩
              · rintro (rfl | ⟨he, hnG⟩); exact ⟨Or.inl rfl, hnotG1⟩; exact ⟨Or.inr he, hnG⟩
            refine ⟨N1, hN1, ?_, ?_, ?_, ?_, ?_⟩
            · intro k hk
              have hkj : k ≠ j := fun h => hk (h ▸ mem_insert_self j J)
              simp only [N1, addEdge, if_neg hkj]
              exact hN_out k (fun h => hk (mem_insert_of_mem h))
            · intro k; dsimp only [N1, addEdge]; by_cases hkj : k = j
              · subst hkj; rw [if_pos rfl]; exact (hN0_sub k).trans (subset_insert _ _)
              · rw [if_neg hkj]; exact hN0_sub k
            · intro k hk u huU
              rcases mem_insert.mp hk with rfl | hkJ
              · simp only [N1, addEdge]
                constructor
                · rintro ⟨e, he, hue, ⟨w, hw⟩⟩
                  rcases mem_insert.mp he with rfl | heN
                  · simp only [mem_insert, mem_singleton] at hue
                    rcases hue with rfl | rfl
                    · exact hju1
                    · exact absurd hw1W (mem_sdiff.mp huU).2
                  · exact absurd (mem_inter.mp hw).1 (hNj_noW w (mem_inter.mp hw).2 e heN)
                · intro hju
                  have hu_eq : u = u1 := mem_singleton.mp (hu1_eq ▸ mem_filter.mpr ⟨huU, hju⟩)
                  subst hu_eq
                  exact ⟨{u, w1}, mem_insert_self _ _, by simp, ⟨w1, mem_inter.mpr ⟨by simp, hw1W⟩⟩⟩
              · have hkj : k ≠ j := fun h => hjJ (h ▸ hkJ)
                simp only [N1, addEdge, if_neg hkj]
                exact hN_J k hkJ u huU
            · intro u huU
              rw [hsd1]
              by_cases hu_eq : u = u1
              · subst hu_eq
                have hfilt : (insert ({u, w1} : Blk) (usedEdges N \ GU5)).filter (fun e => u ∈ e) =
                    insert {u, w1} ((usedEdges N \ GU5).filter fun e => u ∈ e) := by
                  ext e; simp only [mem_filter, mem_insert]
                  constructor
                  · rintro ⟨rfl | he, hue⟩; exact Or.inl rfl; exact Or.inr ⟨he, hue⟩
                  · rintro (rfl | ⟨he, hue⟩); exact ⟨Or.inl rfl, by simp⟩; exact ⟨Or.inr he, hue⟩
                rw [hfilt, card_insert_of_notMem (fun h => hnotU1 (mem_filter.mp h).1), hN_cnt u huU]
                have heq : C u ∩ insert j J = insert j (C u ∩ J) := by
                  ext k; simp only [mem_inter, mem_insert]
                  constructor
                  · rintro ⟨hkC, rfl | hkJ⟩; exact Or.inl rfl; exact Or.inr ⟨hkC, hkJ⟩
                  · rintro (rfl | ⟨hkC, hkJ⟩); exact ⟨hju1, Or.inl rfl⟩; exact ⟨hkC, Or.inr hkJ⟩
                rw [heq, card_insert_of_notMem (fun h => hjJ (mem_inter.mp h).2)]
              · have hjn : j ∉ C u := fun hju => hu_eq (mem_singleton.mp (hu1_eq ▸ mem_filter.mpr ⟨huU, hju⟩))
                have hu_nw1 : u ≠ w1 := fun h => (mem_sdiff.mp huU).2 (h ▸ hw1W)
                have hfilt : (insert ({u1, w1} : Blk) (usedEdges N \ GU5)).filter (fun e => u ∈ e) =
                    (usedEdges N \ GU5).filter fun e => u ∈ e := by
                  ext e; simp only [mem_filter, mem_insert]
                  constructor
                  · rintro ⟨rfl | he, hue⟩
                    · simp only [mem_insert, mem_singleton] at hue
                      rcases hue with rfl | rfl; exact absurd rfl hu_eq; exact absurd rfl hu_nw1
                    · exact ⟨he, hue⟩
                  · rintro ⟨he, hue⟩; exact ⟨Or.inr he, hue⟩
                rw [hfilt, hN_cnt u huU]
                have heq : C u ∩ insert j J = C u ∩ J := by
                  ext k; simp only [mem_inter, mem_insert]
                  constructor
                  · rintro ⟨hkC, rfl | hkJ⟩; exact absurd hkC hjn; exact ⟨hkC, hkJ⟩
                  · rintro ⟨hkC, hkJ⟩; exact ⟨hkC, Or.inr hkJ⟩
                rw [heq]
            · intro e he
              rw [hsd1] at he
              rcases mem_insert.mp he with rfl | heN
              · exact ⟨u1, hu1U, w1, hw1W, rfl⟩
              · exact hN_cross e heN
          · -- Sj.card = 2, so cap j = 2 and (W7 \ covV c j).card = 4!
            have hS2 : Sj.card = 2 := by omega
            have hcap2 : cap j = 2 := by
              have : cap j ≤ 2 := by simp only [cap]; split_ifs <;> omega
              omega
            have hfw4 : (W7 \ covV c j).card = 4 := by rw [hfreeW_cap j, hcap2]
            obtain ⟨u1, u2, hu12, hSj_eq⟩ := card_eq_two.mp hS2
            have hu1Sj : u1 ∈ Sj := hSj_eq ▸ by simp
            have hu2Sj : u2 ∈ Sj := hSj_eq ▸ by simp
            have hu1U : u1 ∈ U5 := (mem_filter.mp hu1Sj).1
            have hu2U : u2 ∈ U5 := (mem_filter.mp hu2Sj).1
            have hju1 : j ∈ C u1 := (mem_filter.mp hu1Sj).2
            have hju2 : j ∈ C u2 := (mem_filter.mp hu2Sj).2
            obtain ⟨w1, hw1_free, hw1_pn, hne1, _⟩ := hpick u1 hu1Sj ∅ (by simp [hfw4])
            obtain ⟨w2, hw2_free, hw2_pn, hne2, hw2_nw1⟩ := hpick u2 hu2Sj {w1} (by simp [hfw4])
            have hw1W : w1 ∈ W7 := (mem_sdiff.mp hw1_free).1
            have hw2W : w2 ∈ W7 := (mem_sdiff.mp hw2_free).1
            have hw21 : w2 ≠ w1 := fun h => hw2_nw1 (mem_singleton.mpr h)
            have hu1w2 : u1 ≠ w2 := fun h => (mem_sdiff.mp hu1U).2 (h ▸ hw2W)
            have hu2w1 : u2 ≠ w1 := fun h => (mem_sdiff.mp hu2U).2 (h ▸ hw1W)
            let N1 := addEdge N j u1 w1
            have hN1 : Compat7 T c N1 := hadd1 N hN hNj_noSj u1 hu1Sj w1 hw1_free hw1_pn hne1 (hNj_noW w1 hw1W)
            have hN1_used : usedEdges N1 = insert {u1, w1} (usedEdges N) := usedEdges_addEdge N j u1 w1
            have hne2' : ({u2, w2} : Blk) ∉ usedEdges N1 := by
              rw [hN1_used, mem_insert]; rintro (heq | h)
              · have : u2 ∈ ({u1, w1} : Blk) := heq ▸ by simp
                simp at this; rcases this with rfl | rfl; exact hu12 rfl; exact hu2w1 rfl
              · exact hne2 h
            have hN1_no_u2 : ∀ e ∈ N1 j, u2 ∉ e := fun e he hu2e => by
              dsimp only [N1, addEdge] at he; rw [if_pos rfl] at he
              rcases mem_insert.mp he with rfl | heN
              · simp only [mem_insert, mem_singleton] at hu2e; rcases hu2e with rfl | rfl; exact hu12 rfl; exact hu2w1 rfl
              · exact hNj_noSj u2 hu2Sj e heN hu2e
            have hN1_no_w2 : ∀ e ∈ N1 j, w2 ∉ e := fun e he hw2e => by
              dsimp only [N1, addEdge] at he; rw [if_pos rfl] at he
              rcases mem_insert.mp he with rfl | heN
              · simp only [mem_insert, mem_singleton] at hw2e; rcases hw2e with rfl | rfl; exact hu1w2 rfl; exact hw21 rfl
              · exact hNj_noW w2 hw2W e heN hw2e
            let N2 := addEdge N1 j u2 w2
            have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 (fun h => (mem_sdiff.mp hu2U).2 (h ▸ hw2W))
              hw2_pn (hC_free u2 hu2U j hju2).1 (mem_sdiff.mpr ⟨mem_univ w2, (mem_sdiff.mp hw2_free).2⟩)
              (fun h => by obtain ⟨e, he, hu2e⟩ := mem_biUnion.mp h; exact hN1_no_u2 e he hu2e)
              (fun h => by obtain ⟨e, he, hw2e⟩ := mem_biUnion.mp h; exact hN1_no_w2 e he hw2e) hne2'
            have hN2_used : usedEdges N2 = insert {u2, w2} (insert {u1, w1} (usedEdges N)) := by
              rw [usedEdges_addEdge N1 j u2 w2, hN1_used]
            have hnotG1 : ({u1, w1} : Blk) ∉ GU5 := fun hG => (mem_sdiff.mp ((mem_filter.mp hG).2 (by simp))).2 hw1W
            have hnotG2 : ({u2, w2} : Blk) ∉ GU5 := fun hG => (mem_sdiff.mp ((mem_filter.mp hG).2 (by simp))).2 hw2W
            have hsd2 : usedEdges N2 \ GU5 = insert {u2, w2} (insert {u1, w1} (usedEdges N \ GU5)) := by
              rw [hN2_used]; ext e; simp only [mem_sdiff, mem_insert]
              constructor
              · rintro ⟨rfl | rfl | he, hnG⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr ⟨he, hnG⟩)
              · rintro (rfl | rfl | ⟨he, hnG⟩); exact ⟨Or.inl rfl, hnotG2⟩; exact ⟨Or.inr (Or.inl rfl), hnotG1⟩; exact ⟨Or.inr (Or.inr he), hnG⟩
            refine ⟨N2, hN2, ?_, ?_, ?_, ?_, ?_⟩
            · intro k hk
              have hkj : k ≠ j := fun h => hk (h ▸ mem_insert_self j J)
              simp only [N2, N1, addEdge, if_neg hkj]
              exact hN_out k (fun h => hk (mem_insert_of_mem h))
            · intro k; dsimp only [N2, N1, addEdge]; by_cases hkj : k = j
              · subst hkj; rw [if_pos rfl, if_pos rfl]; exact (hN0_sub k).trans ((subset_insert _ _).trans (subset_insert _ _))
              · rw [if_neg hkj, if_neg hkj]; exact hN0_sub k
            · intro k hk u huU
              rcases mem_insert.mp hk with rfl | hkJ
              · simp only [N2, N1, addEdge]
                constructor
                · rintro ⟨e, he, hue, ⟨w, hw⟩⟩
                  rcases mem_insert.mp he with rfl | he1
                  · simp at hue; rcases hue with rfl | rfl; exact hju2; exact absurd hw2W (mem_sdiff.mp huU).2
                  · rcases mem_insert.mp he1 with rfl | heN
                    · simp at hue; rcases hue with rfl | rfl; exact hju1; exact absurd hw1W (mem_sdiff.mp huU).2
                    · exact absurd (mem_inter.mp hw).1 (hNj_noW w (mem_inter.mp hw).2 e heN)
                · intro hju
                  have hu_mem : u ∈ ({u1, u2} : Blk) := hSj_eq ▸ mem_filter.mpr ⟨huU, hju⟩
                  simp at hu_mem; rcases hu_mem with rfl | rfl
                  · exact ⟨{u, w1}, mem_insert_of_mem (mem_insert_self _ _), by simp, ⟨w1, mem_inter.mpr ⟨by simp, hw1W⟩⟩⟩
                  · exact ⟨{u, w2}, mem_insert_self _ _, by simp, ⟨w2, mem_inter.mpr ⟨by simp, hw2W⟩⟩⟩
              · have hkj : k ≠ j := fun h => hjJ (h ▸ hkJ)
                simp only [N2, N1, addEdge, if_neg hkj]
                exact hN_J k hkJ u huU
            · intro u huU
              rw [hsd2]
              by_cases hu_1 : u = u1
              · subst hu_1
                have hfilt : (insert ({u2, w2} : Blk) (insert {u, w1} (usedEdges N \ GU5))).filter (fun e => u ∈ e) =
                    insert {u, w1} ((usedEdges N \ GU5).filter fun e => u ∈ e) := by
                  ext e; simp only [mem_filter, mem_insert]
                  constructor
                  · rintro ⟨rfl | rfl | he, hue⟩
                    · simp at hue; rcases hue with rfl | rfl; exact absurd rfl hu12; exact absurd rfl hu1w2
                    · exact Or.inl rfl
                    · exact Or.inr ⟨he, hue⟩
                  · rintro (rfl | ⟨he, hue⟩); exact ⟨Or.inr (Or.inl rfl), by simp⟩; exact ⟨Or.inr (Or.inr he), hue⟩
                rw [hfilt, card_insert_of_notMem (fun h => hne1 (mem_sdiff.mp (mem_filter.mp h).1).1), hN_cnt u huU]
                have heq : C u ∩ insert j J = insert j (C u ∩ J) := by
                  ext k; simp only [mem_inter, mem_insert]
                  constructor
                  · rintro ⟨hkC, rfl | hkJ⟩; exact Or.inl rfl; exact Or.inr ⟨hkC, hkJ⟩
                  · rintro (rfl | ⟨hkC, hkJ⟩); exact ⟨hju1, Or.inl rfl⟩; exact ⟨hkC, Or.inr hkJ⟩
                rw [heq, card_insert_of_notMem (fun h => hjJ (mem_inter.mp h).2)]
              · by_cases hu_2 : u = u2
                · subst hu_2
                  have hfilt : (insert ({u, w2} : Blk) (insert {u1, w1} (usedEdges N \ GU5))).filter (fun e => u ∈ e) =
                      insert {u, w2} ((usedEdges N \ GU5).filter fun e => u ∈ e) := by
                    ext e; simp only [mem_filter, mem_insert]
                    constructor
                    · rintro ⟨rfl | rfl | he, hue⟩
                      · exact Or.inl rfl
                      · simp at hue; rcases hue with rfl | rfl; exact absurd rfl hu_1; exact absurd rfl hu2w1
                      · exact Or.inr ⟨he, hue⟩
                    · rintro (rfl | ⟨he, hue⟩); exact ⟨Or.inl rfl, by simp⟩; exact ⟨Or.inr (Or.inr he), hue⟩
                  rw [hfilt, card_insert_of_notMem (fun h => hne2 (mem_sdiff.mp (mem_filter.mp h).1).1), hN_cnt u huU]
                  have heq : C u ∩ insert j J = insert j (C u ∩ J) := by
                    ext k; simp only [mem_inter, mem_insert]
                    constructor
                    · rintro ⟨hkC, rfl | hkJ⟩; exact Or.inl rfl; exact Or.inr ⟨hkC, hkJ⟩
                    · rintro (rfl | ⟨hkC, hkJ⟩); exact ⟨hju2, Or.inl rfl⟩; exact ⟨hkC, Or.inr hkJ⟩
                  rw [heq, card_insert_of_notMem (fun h => hjJ (mem_inter.mp h).2)]
                · have hjn : j ∉ C u := fun hju => by
                    have hmem : u ∈ ({u1, u2} : Blk) := hSj_eq ▸ mem_filter.mpr ⟨huU, hju⟩
                    simp at hmem; rcases hmem with rfl | rfl; exact hu_1 rfl; exact hu_2 rfl
                  have huw1 : u ≠ w1 := fun h => (mem_sdiff.mp huU).2 (h ▸ hw1W)
                  have huw2 : u ≠ w2 := fun h => (mem_sdiff.mp huU).2 (h ▸ hw2W)
                  have hfilt : (insert ({u2, w2} : Blk) (insert {u1, w1} (usedEdges N \ GU5))).filter (fun e => u ∈ e) =
                      (usedEdges N \ GU5).filter fun e => u ∈ e := by
                    ext e; simp only [mem_filter, mem_insert]
                    constructor
                    · rintro ⟨rfl | rfl | he, hue⟩
                      · simp at hue; rcases hue with rfl | rfl; exact absurd rfl hu_2; exact absurd rfl huw2
                      · simp at hue; rcases hue with rfl | rfl; exact absurd rfl hu_1; exact absurd rfl huw1
                      · exact ⟨he, hue⟩
                    · rintro ⟨he, hue⟩; exact ⟨Or.inr (Or.inr he), hue⟩
                  rw [hfilt, hN_cnt u huU]
                  have heq : C u ∩ insert j J = C u ∩ J := by
                    ext k; simp only [mem_inter, mem_insert]
                    constructor
                    · rintro ⟨hkC, rfl | hkJ⟩; exact absurd hkC hjn; exact ⟨hkC, hkJ⟩
                    · rintro ⟨hkC, hkJ⟩; exact ⟨hkC, Or.inr hkJ⟩
                  rw [heq]
            · intro e he
              rw [hsd2] at he
              rcases mem_insert.mp he with rfl | he1
              · exact ⟨u2, hu2U, w2, hw2W, rfl⟩
              · rcases mem_insert.mp he1 with rfl | heN
                · exact ⟨u1, hu1U, w1, hw1W, rfl⟩
                · exact hN_cross e heN
    obtain ⟨N, hN, _, hN0_sub, _, hN_cnt, _⟩ := hstep univ
    have hGU5_sub : GU5 ⊆ usedEdges N := by
      rw [← hN0_eq]; intro e he
      obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨j, hj, hN0_sub j hej⟩
    have hdegN_U5 : ∀ u ∈ U5, degN N u = d GU5 u + ((if u = u0 then 2 else 3) - b_deg u) := fun u hu => by
      have h1 := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => u ∈ e) hGU5_sub)
      have heq : (usedEdges N).filter (fun e => u ∈ e) \ GU5.filter (fun e => u ∈ e) =
          (usedEdges N \ GU5).filter (fun e => u ∈ e) := by
        ext e; simp only [mem_sdiff, mem_filter]; tauto
      rw [heq, hN_cnt u hu, inter_univ, hC_card u hu] at h1
      change ((if u = u0 then 2 else 3) - b_deg u) + d GU5 u = degN N u at h1
      omega
    have hdE_U5 : ∀ u ∈ U5, d (PairsLocal (complete T) \ usedEdges N) u ≤ if u = u0 then 5 else 4 := fun u hu => by
      have hU_sub : usedEdges N ⊆ PairsLocal (complete T) := fun e he => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; exact hN.sub j hj
      have hsplit : d (PairsLocal (complete T) \ usedEdges N) u + degN N u = d (PairsLocal (complete T)) u := by
        have h := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => u ∈ e) hU_sub)
        have heq : (PairsLocal (complete T)).filter (fun e => u ∈ e) \ (usedEdges N).filter (fun e => u ∈ e) =
            (PairsLocal (complete T) \ usedEdges N).filter (fun e => u ∈ e) := by
          ext e; simp only [mem_sdiff, mem_filter]; tauto
        rwa [heq] at h
      have hpd := pair_deg_complete hT u
      have hdu := hd_split u hu
      have hgu := hdeg_GU5 u hu
      have hdn := hdegN_U5 u hu
      split_ifs at hdn ⊢ <;> omega
    refine recovery_of_hard_star hT hc_prop hN ?_ ?_ u0 ?_
    · intro v hv1
      have hvU : v ∈ U5 := mem_sdiff.mpr ⟨mem_univ v, fun h => by have := hW7_deg3 v h; omega⟩
      have hdv := hd_split v hvU; have hgv := hdeg_GU5 v hvU; have hdn := hdegN_U5 v hvU
      split_ifs at hdn <;> omega
    · intro v hv2
      have hvU : v ∈ U5 := mem_sdiff.mpr ⟨mem_univ v, fun h => by have := hW7_deg3 v h; omega⟩
      have hdv := hd_split v hvU; have hgv := hdeg_GU5 v hvU; have hdn := hdegN_U5 v hvU
      split_ifs at hdn <;> omega
    · intro u v _ _ _ hu5 hv5 hsum
      by_contra hnot; push Not at hnot
      have huW : u ∈ W7 := by
        by_contra hnu; have huU : u ∈ U5 := mem_sdiff.mpr ⟨mem_univ u, hnu⟩
        have := hdE_U5 u huU; rw [if_neg hnot.1] at this; omega
      have hvW : v ∈ W7 := by
        by_contra hnv; have hvU : v ∈ U5 := mem_sdiff.mpr ⟨mem_univ v, hnv⟩
        have := hdE_U5 v hvU; rw [if_neg hnot.2] at this; omega
      have := hW7_deg3 u huW; have := hW7_deg3 v hvW; omega
  -- Now split into Shape 6 vs General Case (InjN0 + bmatching_cut)
  by_cases hshape6 : T30.card = 1 ∧ T21.card = 1 ∧ ∀ t3 ∈ T30, ∀ t2 ∈ T21, Disjoint t3 (t2 ∩ U5)
  · obtain ⟨hA1, hB1, hdisj6⟩ := hshape6
    obtain ⟨t3, ht3_eq⟩ := card_eq_one.mp hA1
    obtain ⟨t2, ht2_eq⟩ := card_eq_one.mp hB1
    have ht3_mem : t3 ∈ T30 := ht3_eq ▸ mem_singleton_self t3
    have ht2_mem : t2 ∈ T21 := ht2_eq ▸ mem_singleton_self t2
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, ht3_pts⟩ := card_eq_three.mp (hT30_card_3 t3 ht3_mem).2
    obtain ⟨v3, v4, hv34, ht2_pts⟩ := card_eq_two.mp (hT21_card_2 t2 ht2_mem).1
    have hdisj_32 : Disjoint t3 (t2 ∩ U5) := hdisj6 t3 ht3_mem t2 ht2_mem
    have hne_03 : v0 ≠ v3 := fun h => disjoint_left.mp hdisj_32 (by rw [ht3_pts]; simp : v0 ∈ t3) (by rw [ht2_pts, h]; simp : v0 ∈ t2 ∩ U5)
    have hne_04 : v0 ≠ v4 := fun h => disjoint_left.mp hdisj_32 (by rw [ht3_pts]; simp : v0 ∈ t3) (by rw [ht2_pts, h]; simp : v0 ∈ t2 ∩ U5)
    have hne_13 : v1 ≠ v3 := fun h => disjoint_left.mp hdisj_32 (by rw [ht3_pts]; simp : v1 ∈ t3) (by rw [ht2_pts, h]; simp : v1 ∈ t2 ∩ U5)
    have hne_14 : v1 ≠ v4 := fun h => disjoint_left.mp hdisj_32 (by rw [ht3_pts]; simp : v1 ∈ t3) (by rw [ht2_pts, h]; simp : v1 ∈ t2 ∩ U5)
    have hne_23 : v2 ≠ v3 := fun h => disjoint_left.mp hdisj_32 (by rw [ht3_pts]; simp : v2 ∈ t3) (by rw [ht2_pts, h]; simp : v2 ∈ t2 ∩ U5)
    have hne_24 : v2 ≠ v4 := fun h => disjoint_left.mp hdisj_32 (by rw [ht3_pts]; simp : v2 ∈ t3) (by rw [ht2_pts, h]; simp : v2 ∈ t2 ∩ U5)
    have hv0U : v0 ∈ U5 := (hT30_card_3 t3 ht3_mem).1 (ht3_pts ▸ by simp)
    have hv1U : v1 ∈ U5 := (hT30_card_3 t3 ht3_mem).1 (ht3_pts ▸ by simp)
    have hv2U : v2 ∈ U5 := (hT30_card_3 t3 ht3_mem).1 (ht3_pts ▸ by simp)
    have hv3U : v3 ∈ U5 := (mem_inter.mp (ht2_pts ▸ by simp : v3 ∈ t2 ∩ U5)).2
    have hv4U : v4 ∈ U5 := (mem_inter.mp (ht2_pts ▸ by simp : v4 ∈ t2 ∩ U5)).2
    have hU5_eq : U5 = {v0, v1, v2, v3, v4} := by
      have hsub : ({v0, v1, v2, v3, v4} : Blk) ⊆ U5 := by
        intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcard5 : ({v0, v1, v2, v3, v4} : Blk).card = 5 := by
        rw [card_insert_of_notMem (by simp [hv01, hv02, hne_03, hne_04]),
            card_insert_of_notMem (by simp [hv12, hne_13, hne_14]),
            card_insert_of_notMem (by simp [hne_23, hne_24]),
            card_pair hv34]
      exact (eq_of_subset_of_card_le hsub (by rw [hcard5, hU5_card])).symm
    let j0 : Col7 := c ⟨t3, (mem_sdiff.mp (hT30_sub ht3_mem)).1⟩
    let j1 : Col7 := c ⟨t2, (mem_sdiff.mp (hT21_sub ht2_mem)).1⟩
    have hj01 : j0 ≠ j1 := fun h => by
      have := hc_TF_inj t3 (hT30_sub ht3_mem) t2 (hT21_sub ht2_mem) h
      exact disjoint_left.mp hT30_T21_disj ht3_mem (this ▸ ht2_mem)
    let J5 : Finset Col7 := (univ : Finset Col7) \ {j0, j1}
    have hJ5_card : J5.card = 5 := by
      have := card_sdiff_add_card_eq_card (subset_univ ({j0, j1} : Finset Col7))
      rw [card_univ, Fintype.card_fin, card_pair hj01] at this; change J5.card + 2 = 7 at this; omega
    let eJ5 : Fin 5 ≃ ↑J5 := (Fintype.equivOfCardEq (by simp [hJ5_card])).symm
    let j2 : Col7 := (eJ5 0).1
    let j3 : Col7 := (eJ5 1).1
    let j4 : Col7 := (eJ5 2).1
    let j5 : Col7 := (eJ5 3).1
    let j6 : Col7 := (eJ5 4).1
    have hj_inj : ∀ a b : Fin 5, a ≠ b → (eJ5 a).1 ≠ (eJ5 b).1 := fun a b hab h =>
      hab (eJ5.injective (Subtype.ext h))
    have hj_not01 : ∀ a : Fin 5, (eJ5 a).1 ≠ j0 ∧ (eJ5 a).1 ≠ j1 := fun a => by
      have hm := (mem_sdiff.mp (eJ5 a).2).2; simp at hm; exact hm
    have h23 : j2 ≠ j3 := hj_inj 0 1 (by decide)
    have h24 : j2 ≠ j4 := hj_inj 0 2 (by decide)
    have h25 : j2 ≠ j5 := hj_inj 0 3 (by decide)
    have h26 : j2 ≠ j6 := hj_inj 0 4 (by decide)
    have h34 : j3 ≠ j4 := hj_inj 1 2 (by decide)
    have h35 : j3 ≠ j5 := hj_inj 1 3 (by decide)
    have h36 : j3 ≠ j6 := hj_inj 1 4 (by decide)
    have h45 : j4 ≠ j5 := hj_inj 2 3 (by decide)
    have h46 : j4 ≠ j6 := hj_inj 2 4 (by decide)
    have h56 : j5 ≠ j6 := hj_inj 3 4 (by decide)
    have h02 : j0 ≠ j2 := (hj_not01 0).1.symm; have h12 : j1 ≠ j2 := (hj_not01 0).2.symm
    have h03 : j0 ≠ j3 := (hj_not01 1).1.symm; have h13 : j1 ≠ j3 := (hj_not01 1).2.symm
    have h04 : j0 ≠ j4 := (hj_not01 2).1.symm; have h14 : j1 ≠ j4 := (hj_not01 2).2.symm
    have h05 : j0 ≠ j5 := (hj_not01 3).1.symm; have h15 : j1 ≠ j5 := (hj_not01 3).2.symm
    have h06 : j0 ≠ j6 := (hj_not01 4).1.symm; have h16 : j1 ≠ j6 := (hj_not01 4).2.symm
    -- Helper: u ∈ U5 is uncovered in any color j ≠ j0 (if u ∈ t3) and j ≠ j1 (if u ∈ t2)
    have hunc : ∀ u ∈ U5, ∀ j : Col7, (u ∈ t3 → j ≠ j0) → (u ∈ t2 → j ≠ j1) → u ∈ uncV c j := by
      intro u huU j hnt3 hnt2
      rw [mem_uncV]; intro A hcA huA
      have hntF : A.1 ∉ F := fun hF => (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨A.1, hF, huA⟩)
      have hATF : A.1 ∈ T \ F := mem_sdiff.mpr ⟨A.2, hntF⟩
      rw [hTF_eq] at hATF
      rcases mem_union.mp hATF with h30 | h21
      · have hAeq : A.1 = t3 := mem_singleton.mp (ht3_eq ▸ h30)
        exact hnt3 (hAeq ▸ huA) (by rw [← hcA]; congr 1; exact Subtype.ext hAeq)
      · have hAeq : A.1 = t2 := mem_singleton.mp (ht2_eq ▸ h21)
        exact hnt2 (hAeq ▸ huA) (by rw [← hcA]; congr 1; exact Subtype.ext hAeq)
    have hpair_mem : ∀ u ∈ ({v0, v1, v2} : Blk), ∀ v ∈ ({v3, v4} : Blk), ({u, v} : Blk) ∈ GU5 := by
      intro u hu v hv
      have huU : u ∈ U5 := (hT30_card_3 t3 ht3_mem).1 (ht3_pts ▸ hu)
      have hvU : v ∈ U5 := (mem_inter.mp (ht2_pts ▸ hv : v ∈ t2 ∩ U5)).2
      have huv : u ≠ v := fun h => disjoint_left.mp hdisj_32 (ht3_pts ▸ hu) (ht2_pts ▸ h ▸ hv)
      rw [hmem_GU5 u huU v hvU huv]
      refine ⟨fun t ht ⟨hut, hvt⟩ => ?_, fun t ht ⟨hut, hvt⟩ => ?_⟩
      · have : t = t3 := mem_singleton.mp (ht3_eq ▸ ht)
        exact disjoint_left.mp hdisj_32 (this ▸ hvt) (ht2_pts ▸ hv)
      · have : t = t2 := mem_singleton.mp (ht2_eq ▸ ht)
        exact disjoint_left.mp hdisj_32 (ht3_pts ▸ hu) (mem_inter.mpr ⟨this ▸ hut, huU⟩)
    -- Build N0 explicitly by 6 addEdge calls
    let N0a := addEdge (fun _ => ∅) j2 v0 v3
    let N0b := addEdge N0a j2 v1 v4
    let N0c := addEdge N0b j3 v0 v4
    let N0d := addEdge N0c j4 v1 v3
    let N0e := addEdge N0d j5 v2 v3
    let N0f := addEdge N0e j6 v2 v4
    have hGU5_p : ∀ e ∈ GU5, e ∈ ({({v0, v3} : Blk), {v1, v4}, {v0, v4}, {v1, v3}, {v2, v3}, {v2, v4}} : Spc) := by
      intro e he
      have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
      have heU : e ⊆ U5 := (mem_filter.mp he).2
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < e.card)
      obtain ⟨b, hba, rfl⟩ := pair_other he2 ha
      have hnt := (hmem_GU5 a (heU (by simp)) b (heU (by simp)) hba.symm).mp he
      have ha5 : a ∈ ({v0, v1, v2, v3, v4} : Blk) := hU5_eq ▸ heU (by simp)
      have hb5 : b ∈ ({v0, v1, v2, v3, v4} : Blk) := hU5_eq ▸ heU (by simp)
      simp only [mem_insert, mem_singleton] at ha5 hb5 ⊢
      have hv3_t2 : v3 ∈ t2 := (mem_inter.mp (by rw [ht2_pts]; simp : v3 ∈ t2 ∩ U5)).1
      have hv4_t2 : v4 ∈ t2 := (mem_inter.mp (by rw [ht2_pts]; simp : v4 ∈ t2 ∩ U5)).1
      have hv0_t3 : v0 ∈ t3 := by rw [ht3_pts]; simp
      have hv1_t3 : v1 ∈ t3 := by rw [ht3_pts]; simp
      have hv2_t3 : v2 ∈ t3 := by rw [ht3_pts]; simp
      rcases ha5 with ha | ha | ha | ha | ha <;> rcases hb5 with hb | hb | hb | hb | hb <;>
        (rw [ha, hb] at hba hnt ⊢)
      all_goals first
        | exact absurd rfl hba
        | (exfalso; exact hnt.1 t3 ht3_mem ⟨by assumption, by assumption⟩)
        | (exfalso; exact hnt.2 t2 ht2_mem ⟨by assumption, by assumption⟩)
        | simp [pair_comm]
    have hpe_ne : ∀ (a b c d : Pt), a ∈ ({v0, v1, v2} : Blk) → c ∈ ({v0, v1, v2} : Blk) →
        b ∈ ({v3, v4} : Blk) → d ∈ ({v3, v4} : Blk) → (a ≠ c ∨ b ≠ d) → ({a, b} : Blk) ≠ {c, d} := by
      intro a b c d ha hc hb hd hne heq
      have ha' : a ∈ ({c, d} : Blk) := heq ▸ by simp
      have hb' : b ∈ ({c, d} : Blk) := heq ▸ by simp
      simp at ha' hb'
      have h1 : a = c := ha'.resolve_right fun h => disjoint_left.mp hdisj_32 (ht3_pts ▸ ha) (ht2_pts ▸ h ▸ hd)
      have h2 : b = d := hb'.resolve_left fun h => disjoint_left.mp hdisj_32 (ht3_pts ▸ hc) (ht2_pts ▸ h ▸ hb)
      rcases hne with h | h; exact h h1; exact h h2
    have hpNbr_of_GU5 : ∀ u v : Pt, u ≠ v → ({u, v} : Blk) ∈ GU5 → v ∈ pNbr T u := fun u v huv hG =>
      mem_filter.mpr ⟨mem_univ v, huv.symm, (mem_pairs_complete hT huv).mp (mem_filter.mp hG).1⟩
    have hN0a : Compat7 T c N0a := compat7_addEdge hT (compat7_empty c) hne_03
      (hpNbr_of_GU5 v0 v3 hne_03 (hpair_mem v0 (by simp) v3 (by simp)))
      (hunc v0 hv0U j2 (fun _ => h02.symm) (fun _ => h12.symm))
      (hunc v3 hv3U j2 (fun _ => h02.symm) (fun _ => h12.symm))
      (by simp [usedV]) (by simp [usedV]) (by simp [usedEdges])
    have hN0b : Compat7 T c N0b := compat7_addEdge hT hN0a hne_14
      (hpNbr_of_GU5 v1 v4 hne_14 (hpair_mem v1 (by simp) v4 (by simp)))
      (hunc v1 hv1U j2 (fun _ => h02.symm) (fun _ => h12.symm))
      (hunc v4 hv4U j2 (fun _ => h02.symm) (fun _ => h12.symm))
      (by simp [usedV, N0a, addEdge, hv01.symm, hne_13])
      (by simp [usedV, N0a, addEdge, hne_04.symm, hv34.symm])
      (by rw [usedEdges_addEdge]; simp [usedEdges, hpe_ne v1 v4 v0 v3 (by simp) (by simp) (by simp) (by simp) (Or.inl hv01.symm)])
    have hN0c : Compat7 T c N0c := compat7_addEdge hT hN0b hne_04
      (hpNbr_of_GU5 v0 v4 hne_04 (hpair_mem v0 (by simp) v4 (by simp)))
      (hunc v0 hv0U j3 (fun _ => h03.symm) (fun _ => h13.symm))
      (hunc v4 hv4U j3 (fun _ => h03.symm) (fun _ => h13.symm))
      (by simp [usedV, N0b, N0a, addEdge, h23.symm])
      (by simp [usedV, N0b, N0a, addEdge, h23.symm])
      (by rw [usedEdges_addEdge, usedEdges_addEdge]; simp [usedEdges,
        hpe_ne v0 v4 v1 v4 (by simp) (by simp) (by simp) (by simp) (Or.inl hv01),
        hpe_ne v0 v4 v0 v3 (by simp) (by simp) (by simp) (by simp) (Or.inr hv34.symm)])
    have hN0d : Compat7 T c N0d := compat7_addEdge hT hN0c hne_13
      (hpNbr_of_GU5 v1 v3 hne_13 (hpair_mem v1 (by simp) v3 (by simp)))
      (hunc v1 hv1U j4 (fun _ => h04.symm) (fun _ => h14.symm))
      (hunc v3 hv3U j4 (fun _ => h04.symm) (fun _ => h14.symm))
      (by simp [usedV, N0c, N0b, N0a, addEdge, h24.symm, h34.symm])
      (by simp [usedV, N0c, N0b, N0a, addEdge, h24.symm, h34.symm])
      (by rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]; simp [usedEdges,
        hpe_ne v1 v3 v0 v4 (by simp) (by simp) (by simp) (by simp) (Or.inl hv01.symm),
        hpe_ne v1 v3 v1 v4 (by simp) (by simp) (by simp) (by simp) (Or.inr hv34),
        hpe_ne v1 v3 v0 v3 (by simp) (by simp) (by simp) (by simp) (Or.inl hv01.symm)])
    have hN0e : Compat7 T c N0e := compat7_addEdge hT hN0d hne_23
      (hpNbr_of_GU5 v2 v3 hne_23 (hpair_mem v2 (by simp) v3 (by simp)))
      (hunc v2 hv2U j5 (fun _ => h05.symm) (fun _ => h15.symm))
      (hunc v3 hv3U j5 (fun _ => h05.symm) (fun _ => h15.symm))
      (by simp [usedV, N0d, N0c, N0b, N0a, addEdge, h25.symm, h35.symm, h45.symm])
      (by simp [usedV, N0d, N0c, N0b, N0a, addEdge, h25.symm, h35.symm, h45.symm])
      (by rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]; simp [usedEdges,
        hpe_ne v2 v3 v1 v3 (by simp) (by simp) (by simp) (by simp) (Or.inl hv12.symm),
        hpe_ne v2 v3 v0 v4 (by simp) (by simp) (by simp) (by simp) (Or.inl hv02.symm),
        hpe_ne v2 v3 v1 v4 (by simp) (by simp) (by simp) (by simp) (Or.inl hv12.symm),
        hpe_ne v2 v3 v0 v3 (by simp) (by simp) (by simp) (by simp) (Or.inl hv02.symm)])
    have hN0f : Compat7 T c N0f := compat7_addEdge hT hN0e hne_24
      (hpNbr_of_GU5 v2 v4 hne_24 (hpair_mem v2 (by simp) v4 (by simp)))
      (hunc v2 hv2U j6 (fun _ => h06.symm) (fun _ => h16.symm))
      (hunc v4 hv4U j6 (fun _ => h06.symm) (fun _ => h16.symm))
      (by simp [usedV, N0e, N0d, N0c, N0b, N0a, addEdge, h26.symm, h36.symm, h46.symm, h56.symm])
      (by simp [usedV, N0e, N0d, N0c, N0b, N0a, addEdge, h26.symm, h36.symm, h46.symm, h56.symm])
      (by rw [usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge, usedEdges_addEdge]; simp [usedEdges,
        hpe_ne v2 v4 v2 v3 (by simp) (by simp) (by simp) (by simp) (Or.inr hv34.symm),
        hpe_ne v2 v4 v1 v3 (by simp) (by simp) (by simp) (by simp) (Or.inl hv12.symm),
        hpe_ne v2 v4 v0 v4 (by simp) (by simp) (by simp) (by simp) (Or.inl hv02.symm),
        hpe_ne v2 v4 v1 v4 (by simp) (by simp) (by simp) (by simp) (Or.inl hv12.symm),
        hpe_ne v2 v4 v0 v3 (by simp) (by simp) (by simp) (by simp) (Or.inl hv02.symm)])
    have hN0f_eq : usedEdges N0f = GU5 := by
      have hu6 : usedEdges N0f = {{v2, v4}, {v2, v3}, {v1, v3}, {v0, v4}, {v1, v4}, {v0, v3}} := by
        ext e; simp [N0f, N0e, N0d, N0c, N0b, N0a, usedEdges_addEdge, usedEdges]
      rw [hu6]; ext e; constructor
      · intro he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpair_mem v2 (by simp) v4 (by simp)
        · exact hpair_mem v2 (by simp) v3 (by simp)
        · exact hpair_mem v1 (by simp) v3 (by simp)
        · exact hpair_mem v0 (by simp) v4 (by simp)
        · exact hpair_mem v1 (by simp) v4 (by simp)
        · exact hpair_mem v0 (by simp) v3 (by simp)
      · intro he; have := hGU5_p e he; simp only [mem_insert, mem_singleton] at this ⊢; tauto
    -- Explicit C for Shape 6 with u0 = v0:
    -- v0 ↦ {j4, j5}, v1 ↦ {j3, j5, j6}, v2 ↦ {j1, j2, j3}, v3 ↦ {j0, j6}, v4 ↦ {j0, j4}
    let C6 : Pt → Finset Col7 := fun u =>
      if u = v0 then {j4, j5}
      else if u = v1 then {j3, j5, j6}
      else if u = v2 then {j1, j2, j3}
      else if u = v3 then {j0, j6}
      else {j0, j4}
    have hdv0 : d T v0 = 1 := by
      rw [hd_split v0 hv0U]
      have ha : a_deg v0 = 1 := by
        simp only [a_deg, d, ht3_eq, filter_singleton, if_pos (ht3_pts ▸ by simp : v0 ∈ t3), card_singleton]
      have hb : b_deg v0 = 0 := by
        simp only [b_deg, d, ht2_eq, filter_singleton]
        rw [if_neg (fun h => disjoint_left.mp hdisj_32 (ht3_pts ▸ by simp) (mem_inter.mpr ⟨h, hv0U⟩)), card_empty]
      omega
    refine hfinish v0 hv0U hdv0 N0f hN0f hN0f_eq C6 ?_ ?_ ?_
    · intro u huU j hjC
      have hu5 : u ∈ ({v0, v1, v2, v3, v4} : Blk) := hU5_eq ▸ huU
      simp only [mem_insert, mem_singleton] at hu5
      rcases hu5 with hu | hu | hu | hu | hu <;> rw [hu] at hjC ⊢
      · dsimp only [C6] at hjC; rw [if_pos rfl] at hjC
        simp only [mem_insert, mem_singleton] at hjC
        rcases hjC with hj | hj <;> rw [hj]
        · exact ⟨hunc v0 hv0U j4 (fun _ => h04.symm) (fun _ => h14.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h46, h45, h34.symm, h24.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hv01, hne_03]⟩
        · exact ⟨hunc v0 hv0U j5 (fun _ => h05.symm) (fun _ => h15.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h56, h45.symm, h35.symm, h25.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hv02, hne_03]⟩
      · dsimp only [C6] at hjC; rw [if_neg hv01.symm, if_pos rfl] at hjC
        simp only [mem_insert, mem_singleton] at hjC
        rcases hjC with hj | hj | hj <;> rw [hj]
        · exact ⟨hunc v1 hv1U j3 (fun _ => h03.symm) (fun _ => h13.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h36, h35, h34, h23.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hv01.symm, hne_14]⟩
        · exact ⟨hunc v1 hv1U j5 (fun _ => h05.symm) (fun _ => h15.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h56, h45.symm, h35.symm, h25.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hv12, hne_13]⟩
        · exact ⟨hunc v1 hv1U j6 (fun _ => h06.symm) (fun _ => h16.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h56.symm, h46.symm, h36.symm, h26.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hv12, hne_14]⟩
      · dsimp only [C6] at hjC; rw [if_neg hv02.symm, if_neg hv12.symm, if_pos rfl] at hjC
        simp only [mem_insert, mem_singleton] at hjC
        rcases hjC with hj | hj | hj <;> rw [hj]
        · exact ⟨hunc v2 hv2U j1 (fun _ => hj01.symm) (fun h => absurd (mem_inter.mpr ⟨h, hv2U⟩) (disjoint_left.mp hdisj_32 (by rw [ht3_pts]; simp))),
            by intro e he; simp [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h16, h15, h14, h13, h12] at he⟩
        · exact ⟨hunc v2 hv2U j2 (fun _ => h02.symm) (fun _ => h12.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h26, h25, h24, h23, if_false, if_true, mem_insert, notMem_empty, or_false] at he
               rcases he with rfl | rfl; simp [hv12.symm, hne_24]; simp [hv02.symm, hne_23]⟩
        · exact ⟨hunc v2 hv2U j3 (fun _ => h03.symm) (fun _ => h13.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h36, h35, h34, h23.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hv02.symm, hne_24]⟩
      · dsimp only [C6] at hjC; rw [if_neg hne_03.symm, if_neg hne_13.symm, if_neg hne_23.symm, if_pos rfl] at hjC
        simp only [mem_insert, mem_singleton] at hjC
        rcases hjC with hj | hj <;> rw [hj]
        · exact ⟨hunc v3 hv3U j0 (fun h => absurd h (disjoint_right.mp hdisj_32 (by rw [ht2_pts]; simp))) (fun _ => hj01),
            by intro e he; simp [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h06, h05, h04, h03, h02] at he⟩
        · exact ⟨hunc v3 hv3U j6 (fun _ => h06.symm) (fun _ => h16.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h56.symm, h46.symm, h36.symm, h26.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hne_23.symm, hv34]⟩
      · dsimp only [C6] at hjC; rw [if_neg hne_04.symm, if_neg hne_14.symm, if_neg hne_24.symm, if_neg hv34.symm] at hjC
        simp only [mem_insert, mem_singleton] at hjC
        rcases hjC with hj | hj <;> rw [hj]
        · exact ⟨hunc v4 hv4U j0 (fun h => absurd h (disjoint_right.mp hdisj_32 (by rw [ht2_pts]; simp))) (fun _ => hj01),
            by intro e he; simp [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h06, h05, h04, h03, h02] at he⟩
        · exact ⟨hunc v4 hv4U j4 (fun _ => h04.symm) (fun _ => h14.symm),
            by intro e he; simp only [N0f, N0e, N0d, N0c, N0b, N0a, addEdge, h46, h45, h34.symm, h24.symm, if_false, if_true, mem_insert, notMem_empty, or_false] at he; rw [he]; simp [hne_14.symm, hv34.symm]⟩
    · intro u huU
      have hu5 : u ∈ ({v0, v1, v2, v3, v4} : Blk) := hU5_eq ▸ huU
      have hb_val : ∀ w ∈ U5, b_deg w = if w ∈ ({v3, v4} : Blk) then 1 else 0 := fun w hwU => by
        simp only [b_deg, d, ht2_eq, filter_singleton]
        by_cases hw34 : w ∈ ({v3, v4} : Blk)
        · rw [if_pos (mem_inter.mp (ht2_pts ▸ hw34)).1, if_pos hw34, card_singleton]
        · rw [if_neg (fun h => hw34 (ht2_pts ▸ mem_inter.mpr ⟨h, hwU⟩)), if_neg hw34, card_empty]
      rw [hb_val u huU]
      simp only [mem_insert, mem_singleton] at hu5
      rcases hu5 with hu | hu | hu | hu | hu <;> rw [hu] <;> dsimp only [C6]
      · rw [if_pos rfl, if_pos rfl, if_neg (by simp [hne_03, hne_04]), card_pair h45]
      · rw [if_neg hv01.symm, if_pos rfl, if_neg hv01.symm, if_neg (by simp [hne_13, hne_14]),
            card_insert_of_notMem (by simp [h35, h36]), card_pair h56]
      · rw [if_neg hv02.symm, if_neg hv12.symm, if_pos rfl, if_neg hv02.symm, if_neg (by simp [hne_23, hne_24]),
            card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
      · rw [if_neg hne_03.symm, if_neg hne_13.symm, if_neg hne_23.symm, if_pos rfl, if_neg hne_03.symm, if_pos (by simp),
            card_pair h06]
      · rw [if_neg hne_04.symm, if_neg hne_14.symm, if_neg hne_24.symm, if_neg hv34.symm, if_neg hne_04.symm, if_pos (by simp),
            card_pair h04]
    · intro j
      have his21 : is21 j ↔ j = j1 := by
        simp only [is21, ht2_eq, mem_singleton]
        constructor
        · rintro ⟨t, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨t2, rfl, rfl⟩
      have hcap_eq : cap j = if j = j1 then 1 else 2 := by
        simp only [cap]; by_cases h : j = j1; rw [if_pos (his21.mpr h), if_pos h]; rw [if_neg (fun h' => h (his21.mp h')), if_neg h]
      rw [hcap_eq, hU5_eq]
      by_cases hj_1 : j = j1
      · subst hj_1
        have hsub : ({v0, v1, v2, v3, v4} : Blk).filter (fun u => j1 ∈ C6 u) ⊆ {v2} := by
          intro u hu; simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl | rfl | rfl | rfl
          · simp [C6, h14, h15] at hu
          · simp [C6, hv01.symm, h13, h15, h16] at hu
          · rfl
          · simp [C6, hne_03.symm, hne_13.symm, hne_23.symm, hj01.symm, h16] at hu
          · simp [C6, hne_04.symm, hne_14.symm, hne_24.symm, hv34.symm, hj01.symm, h14] at hu
        rw [if_pos rfl]; exact (card_le_card hsub).trans (by simp)
      · rw [if_neg hj_1]
        have hle2 : ∀ a b : Pt, ({v0, v1, v2, v3, v4} : Blk).filter (fun u => j ∈ C6 u) ⊆ {a, b} →
            (({v0, v1, v2, v3, v4} : Blk).filter fun u => j ∈ C6 u).card ≤ 2 := fun a b hs =>
          (card_le_card hs).trans card_le_two
        by_cases h0 : j = j0
        · subst h0; refine hle2 v3 v4 fun u hu => ?_
          simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl | rfl | rfl | rfl
          · simp [C6, h04, h05] at hu
          · simp [C6, hv01.symm, h03, h05, h06] at hu
          · simp [C6, hv02.symm, hv12.symm, hj01, h02, h03] at hu
          · exact Or.inl rfl
          · exact Or.inr rfl
        by_cases h2 : j = j2
        · subst h2; refine hle2 v2 v2 fun u hu => ?_
          simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl | rfl | rfl | rfl
          · simp [C6, h24, h25] at hu
          · simp [C6, hv01.symm, h23, h25, h26] at hu
          · exact Or.inl rfl
          · simp [C6, hne_03.symm, hne_13.symm, hne_23.symm, h02.symm, h26] at hu
          · simp [C6, hne_04.symm, hne_14.symm, hne_24.symm, hv34.symm, h02.symm, h24] at hu
        by_cases h3 : j = j3
        · subst h3; refine hle2 v1 v2 fun u hu => ?_
          simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl | rfl | rfl | rfl
          · simp [C6, h34, h35] at hu
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [C6, hne_03.symm, hne_13.symm, hne_23.symm, h03.symm, h36] at hu
          · simp [C6, hne_04.symm, hne_14.symm, hne_24.symm, hv34.symm, h03.symm, h34] at hu
        by_cases h4 : j = j4
        · subst h4; refine hle2 v0 v4 fun u hu => ?_
          simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · simp [C6, hv01.symm, h34.symm, h45, h46] at hu
          · simp [C6, hv02.symm, hv12.symm, h14.symm, h24.symm, h34.symm] at hu
          · simp [C6, hne_03.symm, hne_13.symm, hne_23.symm, h04.symm, h46] at hu
          · exact Or.inr rfl
        by_cases h5 : j = j5
        · subst h5; refine hle2 v0 v1 fun u hu => ?_
          simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [C6, hv02.symm, hv12.symm, h15.symm, h25.symm, h35.symm] at hu
          · simp [C6, hne_03.symm, hne_13.symm, hne_23.symm, h05.symm, h56] at hu
          · simp [C6, hne_04.symm, hne_14.symm, hne_24.symm, hv34.symm, h05.symm, h45.symm] at hu
        · refine hle2 v1 v3 fun u hu => ?_
          simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl | rfl | rfl | rfl
          · simp [C6, h4, h5] at hu
          · exact Or.inl rfl
          · simp [C6, hv02.symm, hv12.symm, hj_1, h2, h3] at hu
          · exact Or.inr rfl
          · simp [C6, hne_04.symm, hne_14.symm, hne_24.symm, hv34.symm, h0, h4] at hu
  · -- GENERAL CASE: ¬ Shape 6
    -- Substep 4a: InjN0 (opaque existential N0 so gE never leaks into whnf!)
    have hA_le2 : T30.card ≤ 2 := by
      have := hGU5_card; by_contra h3; push Not at h3
      have h3e : T30.card = 3 := by omega
      -- 3 linear 3-subsets on 5 points is impossible (two share 1 pt, leaving K_{2,2} triangle-free)
      obtain ⟨t1, ht1, t2, ht2, h12⟩ := one_lt_card.mp (by omega : 1 < T30.card)
      have hsub12 : t1 ∪ t2 ⊆ U5 := union_subset (hT30_card_3 t1 ht1).1 (hT30_card_3 t2 ht2).1
      have hi12 : (t1 ∩ t2).card = 1 := by
        have hu := card_union_add_card_inter t1 t2
        have hle := card_le_card hsub12
        have hl := Packing.linear hT t1 (mem_sdiff.mp (hT30_sub ht1)).1 t2 (mem_sdiff.mp (hT30_sub ht2)).1 h12
        rw [(hT30_card_3 t1 ht1).2, (hT30_card_3 t2 ht2).2] at hu; rw [hU5_card] at hle; omega
      have h3rd : 0 < ((T30.erase t1).erase t2).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, ht2⟩), card_erase_of_mem ht1, h3e]; omega
      obtain ⟨t3, ht3'⟩ := card_pos.mp h3rd
      have ht32 := (mem_erase.mp ht3').1
      have ht31 := (mem_erase.mp (mem_erase.mp ht3').2).1
      have ht3 := (mem_erase.mp (mem_erase.mp ht3').2).2
      have hu12_eq : t1 ∪ t2 = U5 := eq_of_subset_of_card_le hsub12 (by
        have := card_union_add_card_inter t1 t2
        rw [(hT30_card_3 t1 ht1).2, (hT30_card_3 t2 ht2).2, hi12] at this; rw [hU5_card]; omega)
      have hcov3 : t3 ⊆ (t3 ∩ t1) ∪ (t3 ∩ t2) := fun v hv => by
        have hv12 : v ∈ t1 ∪ t2 := hu12_eq ▸ (hT30_card_3 t3 ht3).1 hv
        rcases mem_union.mp hv12 with h | h
        · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hv, h⟩))
        · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hv, h⟩))
      have hle := (card_le_card hcov3).trans (card_union_le _ _)
      have hl1 := Packing.linear hT t3 (mem_sdiff.mp (hT30_sub ht3)).1 t1 (mem_sdiff.mp (hT30_sub ht1)).1 ht31
      have hl2 := Packing.linear hT t3 (mem_sdiff.mp (hT30_sub ht3)).1 t2 (mem_sdiff.mp (hT30_sub ht2)).1 ht32
      rw [(hT30_card_3 t3 ht3).2] at hle; omega
    have hN0_ex : ∃ N0 : Col7 → Spc, Compat7 T c N0 ∧ usedEdges N0 = GU5 ∧ ∀ j : Col7, (N0 j).card ≤ 1 := by
      let allowE : ↑GU5 → Finset Col7 := fun e => univ.filter fun j => Disjoint e.1 (covV c j)
      have hhall_E : ∀ Q : Finset ↑GU5, Q.card ≤ (Q.biUnion allowE).card := by
        intro Q
        by_cases hQ0 : Q.card = 0
        · omega
        have hQne : Q.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hQ0)
        let K : Spc := (T \ F).filter fun t => ∀ e ∈ Q, (e.1 ∩ t).Nonempty
        have hbad_le : (univ.filter fun j : Col7 => j ∉ Q.biUnion allowE).card ≤ K.card := by
          refine card_le_card_of_injOn (fun j =>
            if h : ∃ t, ∃ ht : t ∈ T \ F, c ⟨t, (mem_sdiff.mp ht).1⟩ = j then h.choose else ∅) ?_ ?_
          · intro j hj
            simp only [mem_coe, mem_filter, mem_biUnion, not_exists, not_and] at hj ⊢
            have hex : ∃ t, ∃ ht : t ∈ T \ F, c ⟨t, (mem_sdiff.mp ht).1⟩ = j := by
              obtain ⟨e, heQ⟩ := hQne
              have hna : j ∉ allowE e := hj.2 e heQ
              have hnd : ¬ Disjoint e.1 (covV c j) := fun hd => hna (mem_filter.mpr ⟨mem_univ j, hd⟩)
              obtain ⟨v, hve, hv_cov⟩ := not_disjoint_iff.mp hnd
              obtain ⟨A, hcA, hvA⟩ := mem_covV.mp hv_cov
              have hvU : v ∈ U5 := (mem_filter.mp e.2).2 hve
              have hntF : A.1 ∉ F := fun hF => (mem_sdiff.mp hvU).2 (mem_biUnion.mpr ⟨A.1, hF, hvA⟩)
              exact ⟨A.1, mem_sdiff.mpr ⟨A.2, hntF⟩, hcA⟩
            rw [dif_pos hex]
            refine mem_filter.mpr ⟨hex.choose_spec.1, fun e heQ => ?_⟩
            have hna : j ∉ allowE e := hj.2 e heQ
            have hnd : ¬ Disjoint e.1 (covV c j) := fun hd => hna (mem_filter.mpr ⟨mem_univ j, hd⟩)
            obtain ⟨v, hve, hv_cov⟩ := not_disjoint_iff.mp hnd
            obtain ⟨A, hcA, hvA⟩ := mem_covV.mp hv_cov
            have hvU : v ∈ U5 := (mem_filter.mp e.2).2 hve
            have hntF : A.1 ∉ F := fun hF => (mem_sdiff.mp hvU).2 (mem_biUnion.mpr ⟨A.1, hF, hvA⟩)
            have hAeq : A.1 = hex.choose :=
              hc_TF_inj A.1 (mem_sdiff.mpr ⟨A.2, hntF⟩) hex.choose hex.choose_spec.1 (hcA.trans hex.choose_spec.2.symm)
            exact ⟨v, mem_inter.mpr ⟨hve, hAeq ▸ hvA⟩⟩
          · intro j1 hj1 j2 hj2 heq
            have hex : ∀ j, j ∈ univ.filter (fun j : Col7 => j ∉ Q.biUnion allowE) →
                ∃ t, ∃ ht : t ∈ T \ F, c ⟨t, (mem_sdiff.mp ht).1⟩ = j := fun j hj => by
              obtain ⟨e, heQ⟩ := hQne
              have hna : j ∉ allowE e := by
                have := (mem_filter.mp hj).2; simp only [mem_biUnion, not_exists, not_and] at this; exact this e heQ
              obtain ⟨v, hve, hv_cov⟩ := not_disjoint_iff.mp (fun hd => hna (mem_filter.mpr ⟨mem_univ j, hd⟩))
              obtain ⟨A, hcA, hvA⟩ := mem_covV.mp hv_cov
              have hvU : v ∈ U5 := (mem_filter.mp e.2).2 hve
              exact ⟨A.1, mem_sdiff.mpr ⟨A.2, fun hF => (mem_sdiff.mp hvU).2 (mem_biUnion.mpr ⟨A.1, hF, hvA⟩)⟩, hcA⟩
            have h1 := hex j1 hj1; have h2 := hex j2 hj2
            dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
            have hc1 := h1.choose_spec.2; have hc2 := h2.choose_spec.2
            rw [← hc1, ← hc2]; congr 1; exact Subtype.ext heq
        have hpart := card_filter_add_card_filter_not (s := (univ : Finset Col7)) (fun j => j ∈ Q.biUnion allowE)
        rw [card_univ, Fintype.card_fin] at hpart
        have heq1 : (univ.filter fun j => j ∈ Q.biUnion allowE) = Q.biUnion allowE := by ext j; simp
        rw [heq1] at hpart
        suffices hQK : Q.card + K.card ≤ 7 by omega
        have hQ_le_G : Q.card ≤ GU5.card := by have := card_le_univ Q; rwa [Fintype.card_coe] at this
        have hK_le_TF : K.card ≤ T30.card + T21.card := by
          have h1 : K.card ≤ (T \ F).card := card_le_card (filter_subset (fun t => ∀ e ∈ Q, (e.1 ∩ t).Nonempty) (T \ F))
          rw [hTF_eq, card_union_of_disjoint hT30_T21_disj] at h1; exact h1
        by_cases hA2 : T30.card = 2
        · omega
        by_cases hA1 : T30.card = 1
        · by_contra h8; push Not at h8
          have hQ_eq_G : Q.card = GU5.card := by omega
          have hK_eq_TF : K.card = T30.card + T21.card := by omega
          have hQ_univ : Q = univ := eq_univ_of_card Q (by rw [Fintype.card_coe]; exact hQ_eq_G)
          have hK_eq : K = T \ F := eq_of_subset_of_card_le (filter_subset _ _) (by
            rw [hTF_eq, card_union_of_disjoint hT30_T21_disj]; omega)
          obtain ⟨t3, ht3_eq⟩ := card_eq_one.mp hA1
          have ht3_mem : t3 ∈ T30 := ht3_eq ▸ mem_singleton_self t3
          have ht3_K : t3 ∈ K := hK_eq ▸ hT30_sub ht3_mem
          -- U5 \ t3 has size 2 and cannot be in GU5 (since t3 ∈ K hits every e ∈ GU5), so it must be in T21!
          have hrest2 : (U5 \ t3).card = 2 := by
            have := card_sdiff_add_card_eq_card (hT30_card_3 t3 ht3_mem).1
            rw [(hT30_card_3 t3 ht3_mem).2, hU5_card] at this; omega
          obtain ⟨r1, r2, hr12, hrest_eq⟩ := card_eq_two.mp hrest2
          have hr1U : r1 ∈ U5 := (mem_sdiff.mp (hrest_eq ▸ by simp : r1 ∈ U5 \ t3)).1
          have hr2U : r2 ∈ U5 := (mem_sdiff.mp (hrest_eq ▸ by simp : r2 ∈ U5 \ t3)).1
          have hr1_nt3 : r1 ∉ t3 := (mem_sdiff.mp (hrest_eq ▸ by simp : r1 ∈ U5 \ t3)).2
          have hr2_nt3 : r2 ∉ t3 := (mem_sdiff.mp (hrest_eq ▸ by simp : r2 ∈ U5 \ t3)).2
          have hnotG_r : ({r1, r2} : Blk) ∉ GU5 := fun hG => by
            obtain ⟨v, hv⟩ := (mem_filter.mp ht3_K).2 ⟨{r1, r2}, hG⟩ (hQ_univ ▸ mem_univ _)
            simp only [mem_inter, mem_insert, mem_singleton] at hv
            rcases hv.1 with rfl | rfl; exact hr1_nt3 hv.2; exact hr2_nt3 hv.2
          rw [hmem_GU5 r1 hr1U r2 hr2U hr12] at hnotG_r; push Not at hnotG_r
          obtain ⟨t2, ht2_mem, hr1_t2, hr2_t2⟩ := hnotG_r (fun t ht h1 _ => hr1_nt3 (mem_singleton.mp (ht3_eq ▸ ht) ▸ h1))
          have ht2_U5 : t2 ∩ U5 = {r1, r2} := by
            have hsub : ({r1, r2} : Blk) ⊆ t2 ∩ U5 := by
              intro v hv; simp at hv; rcases hv with rfl | rfl
              · exact mem_inter.mpr ⟨hr1_t2, hr1U⟩
              · exact mem_inter.mpr ⟨hr2_t2, hr2U⟩
            exact (eq_of_subset_of_card_le hsub (by rw [card_pair hr12, (hT21_card_2 t2 ht2_mem).1])).symm
          by_cases hB1 : T21.card = 1
          · apply hshape6
            refine ⟨hA1, hB1, fun t3' ht3' t2' ht2' => ?_⟩
            have h1 : t3' = t3 := mem_singleton.mp (ht3_eq ▸ ht3')
            have h2 : t2' = t2 := by
              obtain ⟨s, hs⟩ := card_eq_one.mp hB1
              exact (mem_singleton.mp (hs ▸ ht2')).trans (mem_singleton.mp (hs ▸ ht2_mem)).symm
            rw [h1, h2, ht2_U5, disjoint_right]; intro v hv; simp at hv
            rcases hv with rfl | rfl; exact hr1_nt3; exact hr2_nt3
          · have hB_ge2 : 2 ≤ T21.card := by
              have := card_pos.mpr ⟨t2, ht2_mem⟩; omega
            obtain ⟨t2', ht2'er⟩ := card_pos.mp (by rw [card_erase_of_mem ht2_mem]; omega : 0 < (T21.erase t2).card)
            obtain ⟨ht2'_ne, ht2'_mem⟩ := mem_erase.mp ht2'er
            -- t2' ∩ U5 has size 2, cannot be ⊆ t3 (linear with t3) and cannot be = {r1, r2} (linear with t2)
            -- so |t2' ∩ t3| = 1 and |t2' ∩ {r1, r2}| = 1!
            have h1_t3 : (t2' ∩ t3).card = 1 := by
              have hle := Packing.linear hT t2' (mem_sdiff.mp (hT21_sub ht2'_mem)).1 t3 (mem_sdiff.mp (hT30_sub ht3_mem)).1
                (fun h => disjoint_left.mp hT30_T21_disj (h ▸ ht3_mem) ht2'_mem)
              by_contra hne1
              have h0 : (t2' ∩ t3).card = 0 := by omega
              have hsub : t2' ∩ U5 ⊆ U5 \ t3 := fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hvt3 => by
                have hpos : 0 < (t2' ∩ t3).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hvt3⟩⟩; omega⟩
              have heq : t2' ∩ U5 = U5 \ t3 := eq_of_subset_of_card_le hsub (by rw [(hT21_card_2 t2' ht2'_mem).1, hrest2])
              have hsub2 : ({r1, r2} : Blk) ⊆ t2' ∩ t2 := by
                rw [← hrest_eq, ← heq]; exact subset_inter inter_subset_left (by rw [heq, hrest_eq, ← ht2_U5]; exact inter_subset_left)
              have h2 := card_le_card hsub2; rw [card_pair hr12] at h2
              have := Packing.linear hT t2' (mem_sdiff.mp (hT21_sub ht2'_mem)).1 t2 (mem_sdiff.mp (hT21_sub ht2_mem)).1 ht2'_ne
              omega
            obtain ⟨a0, ha0_eq⟩ := card_eq_one.mp h1_t3
            have ha0_in : a0 ∈ t2' ∩ t3 := ha0_eq ▸ mem_singleton_self a0
            have h1_r : (t2' ∩ {r1, r2}).card = 1 := by
              have hsub : t2' ∩ U5 ⊆ (t2' ∩ t3) ∪ (t2' ∩ {r1, r2}) := fun v hv => by
                by_cases hvt3 : v ∈ t3
                · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨(mem_inter.mp hv).1, hvt3⟩))
                · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨(mem_inter.mp hv).1, hrest_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hv).2, hvt3⟩⟩))
              have hle := (card_le_card hsub).trans (card_union_le _ _)
              rw [(hT21_card_2 t2' ht2'_mem).1, h1_t3] at hle
              have hle2 : (t2' ∩ {r1, r2}).card ≤ 1 := by
                have hsub2 : t2' ∩ {r1, r2} ⊆ t2' ∩ t2 := fun v hv =>
                  mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (ht2_U5.symm ▸ (mem_inter.mp hv).2)).1⟩
                exact (card_le_card hsub2).trans (Packing.linear hT t2' (mem_sdiff.mp (hT21_sub ht2'_mem)).1 t2 (mem_sdiff.mp (hT21_sub ht2_mem)).1 ht2'_ne)
              omega
            obtain ⟨ra, hra_eq⟩ := card_eq_one.mp h1_r
            have hra_in : ra ∈ t2' ∩ {r1, r2} := hra_eq ▸ mem_singleton_self ra
            obtain ⟨rb, hrba, hr_eq⟩ := pair_other (card_pair hr12) (mem_inter.mp hra_in).2
            have hrb_nt2' : rb ∉ t2' := fun h => hrba (mem_singleton.mp (hra_eq ▸ mem_inter.mpr ⟨h, hr_eq ▸ by simp⟩))
            have hrbU : rb ∈ U5 := (mem_sdiff.mp (hrest_eq ▸ (hr_eq ▸ by simp : rb ∈ ({r1, r2} : Blk)))).1
            have hrb_nt3 : rb ∉ t3 := (mem_sdiff.mp (hrest_eq ▸ (hr_eq ▸ by simp : rb ∈ ({r1, r2} : Blk)))).2
            -- Since t2' ∈ K hits every e ∈ GU5, for BOTH a1 ∈ t3 \ {a0}, {a1, rb} ∉ GU5, hence ∈ T21!
            have hboth_T21 : ∀ a1 ∈ t3.erase a0, ∃ s ∈ T21, a1 ∈ s ∧ rb ∈ s := fun a1 ha1 => by
              obtain ⟨ha10, ha1_t3⟩ := mem_erase.mp ha1
              have ha1U : a1 ∈ U5 := (hT30_card_3 t3 ht3_mem).1 ha1_t3
              have ha1_nt2' : a1 ∉ t2' := fun h => ha10 (mem_singleton.mp (ha0_eq ▸ mem_inter.mpr ⟨h, ha1_t3⟩))
              have ha1_nrb : a1 ≠ rb := fun h => hrb_nt3 (h ▸ ha1_t3)
              have hnotG : ({a1, rb} : Blk) ∉ GU5 := fun hG => by
                have ht2'_K : t2' ∈ K := hK_eq ▸ hT21_sub ht2'_mem
                obtain ⟨v, hv⟩ := (mem_filter.mp ht2'_K).2 ⟨{a1, rb}, hG⟩ (hQ_univ ▸ mem_univ _)
                simp at hv; rcases hv.1 with rfl | rfl; exact ha1_nt2' hv.2; exact hrb_nt2' hv.2
              rw [hmem_GU5 a1 ha1U rb hrbU ha1_nrb] at hnotG; push Not at hnotG
              exact hnotG (fun t ht _ hrb => hrb_nt3 (mem_singleton.mp (ht3_eq ▸ ht) ▸ hrb))
            -- Then EVERY u ∈ U5 has d T u ≥ 2, contradicting hx : d T x = 1!
            have hall_ge2 : ∀ u ∈ U5, 2 ≤ d T u := fun u huU => by
              rw [hd_split u huU]
              by_cases hut3 : u ∈ t3
              · have ha1 : 1 ≤ a_deg u := card_pos.mpr ⟨t3, mem_filter.mpr ⟨ht3_mem, hut3⟩⟩
                by_cases hu0 : u = a0
                · subst hu0
                  have hb1 : 1 ≤ b_deg u := card_pos.mpr ⟨t2', mem_filter.mpr ⟨ht2'_mem, (mem_inter.mp ha0_in).1⟩⟩
                  omega
                · obtain ⟨s, hs, hus, _⟩ := hboth_T21 u (mem_erase.mpr ⟨hu0, hut3⟩)
                  have hb1 : 1 ≤ b_deg u := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hus⟩⟩
                  omega
              · have hur : u ∈ ({ra, rb} : Blk) := hr_eq ▸ hrest_eq ▸ mem_sdiff.mpr ⟨huU, hut3⟩
                simp only [mem_insert, mem_singleton] at hur; rcases hur with hur1 | hur2
                · rw [hur1]; have h2 : ({t2, t2'} : Spc) ⊆ T21.filter (fun t => ra ∈ t) := by
                    intro s hs; simp at hs; rcases hs with rfl | rfl
                    · exact mem_filter.mpr ⟨ht2_mem, (mem_inter.mp (ht2_U5.symm ▸ (mem_inter.mp hra_in).2)).1⟩
                    · exact mem_filter.mpr ⟨ht2'_mem, (mem_inter.mp hra_in).1⟩
                  have hc := card_le_card h2; rw [card_pair ht2'_ne.symm] at hc; change 2 ≤ b_deg ra at hc; omega
                · rw [hur2]; obtain ⟨a1, ha1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp ha0_in).2, (hT30_card_3 t3 ht3_mem).2]; omega : 0 < (t3.erase a0).card)
                  obtain ⟨s1, hs1, ha1s, hrbs⟩ := hboth_T21 a1 ha1
                  have hs1_ne : s1 ≠ t2 := fun h => (mem_sdiff.mp (hrest_eq ▸ (ht2_U5 ▸ mem_inter.mpr ⟨h ▸ ha1s, (hT30_card_3 t3 ht3_mem).1 (mem_erase.mp ha1).2⟩))).2 (mem_erase.mp ha1).2
                  have h2 : ({t2, s1} : Spc) ⊆ T21.filter (fun t => rb ∈ t) := by
                    intro s hs; simp at hs; rcases hs with rfl | rfl
                    · exact mem_filter.mpr ⟨ht2_mem, (mem_inter.mp (ht2_U5.symm ▸ (hr_eq ▸ by simp : rb ∈ ({r1, r2} : Blk)))).1⟩
                    · exact mem_filter.mpr ⟨hs1, hrbs⟩
                  have hc := card_le_card h2; rw [card_pair hs1_ne.symm] at hc; change 2 ≤ b_deg rb at hc; omega
            have := hall_ge2 x hxU; omega
        · -- T30.card = 0!
          have hA0 : T30.card = 0 := by omega
          have hT30_emp : T30 = ∅ := card_eq_zero.mp hA0
          have hK_T21 : K ⊆ T21 := fun t ht => by
            have htTF := (mem_filter.mp ht).1
            rw [hTF_eq, hT30_emp, empty_union] at htTF; exact htTF
          by_cases hK0 : K.card = 0
          · -- Need GU5.card ≤ 7, i.e., B ≥ 3 (from Full T on U5: ∑ b_deg = 2B ≥ 5)
            have hsum_b : ∑ u ∈ U5, b_deg u = 2 * T21.card := by
              have h1 : ∑ u ∈ U5, b_deg u = ∑ t ∈ T21, (t ∩ U5).card := by
                have hl : ∑ u ∈ U5, b_deg u = ∑ u ∈ U5, ∑ t ∈ T21, if u ∈ t then 1 else 0 :=
                  sum_congr rfl fun u _ => by rw [sum_boole, Nat.cast_id]
                rw [hl, sum_comm]
                refine sum_congr rfl fun t _ => ?_
                rw [sum_boole, Nat.cast_id]; congr 1; ext u; simp [mem_filter, mem_inter, and_comm]
              rw [h1, sum_congr rfl fun t ht => (hT21_card_2 t ht).1]; simp [mul_comm]
            have hsum_ge5 : 5 ≤ ∑ u ∈ U5, b_deg u := by
              calc 5 = U5.card := hU5_card.symm
                _ = ∑ _u ∈ U5, 1 := by simp
                _ ≤ ∑ u ∈ U5, b_deg u := sum_le_sum fun u hu => by
                    have hdu := hd_split u hu
                    have ha0 : a_deg u = 0 := by simp [a_deg, d, hT30_emp]
                    have hfull := Packing.full hT u; omega
            omega
          · -- Both Q and K nonempty: apply pairs_U5_hit_bound to Q.image Subtype.val and K.image (· ∩ U5)
            let Qi : Spc := Q.image Subtype.val
            let Ki : Spc := K.image fun t => t ∩ U5
            have hQi_card : Qi.card = Q.card := card_image_of_injective Q Subtype.val_injective
            have hKi_card : Ki.card = K.card := card_image_of_injOn fun t1 ht1 t2 ht2 heq => by
              by_contra hne
              (try dsimp only at heq); have hsub : t1 ∩ U5 ⊆ t1 ∩ t2 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (heq ▸ hv)).1⟩
              have h2 := card_le_card hsub; rw [(hT21_card_2 t1 (hK_T21 ht1)).1] at h2
              have := Packing.linear hT t1 (mem_sdiff.mp (hT21_sub (hK_T21 ht1))).1 t2 (mem_sdiff.mp (hT21_sub (hK_T21 ht2))).1 hne
              omega
            have hbound := pairs_U5_hit_bound hU5_card
              (Q := Qi) (K := Ki)
              (fun e he => by
                obtain ⟨e', _, rfl⟩ := mem_image.mp he
                exact ⟨(mem_filter.mp e'.2).2, (mem_filter.mp (mem_filter.mp e'.2).1).2⟩)
              (fun p hp => by
                obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
                exact ⟨inter_subset_right, (hT21_card_2 t (hK_T21 ht)).1⟩)
              (disjoint_left.mpr fun p hpQ hpK => by
                obtain ⟨e', _, rfl⟩ := mem_image.mp hpQ
                obtain ⟨t, htK, heq⟩ := mem_image.mp hpK
                have he2 : e'.1.card = 2 := (mem_filter.mp (mem_filter.mp e'.2).1).2
                have heU : e'.1 ⊆ U5 := (mem_filter.mp e'.2).2
                obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < e'.1.card)
                obtain ⟨v, hvu, hpair⟩ := pair_other he2 hu
                have hnt := (hmem_GU5 u (heU (hpair ▸ by simp)) v (heU (hpair ▸ by simp)) hvu.symm).mp (hpair ▸ e'.2)
                have hu' : u ∈ t ∩ U5 := heq.symm ▸ hpair ▸ by simp
                have hv' : v ∈ t ∩ U5 := heq.symm ▸ hpair ▸ by simp
                exact hnt.2 t (hK_T21 htK) ⟨(mem_inter.mp hu').1, (mem_inter.mp hv').1⟩)
              (hQne.image _)
              ((card_pos.mp (Nat.pos_of_ne_zero hK0)).image _)
              (fun e he p hp => by
                obtain ⟨e', he'Q, rfl⟩ := mem_image.mp he
                obtain ⟨t, htK, rfl⟩ := mem_image.mp hp
                obtain ⟨v, hv⟩ := (mem_filter.mp htK).2 e' he'Q
                exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_inter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp e'.2).2 (mem_inter.mp hv).1⟩⟩⟩)
            omega
      obtain ⟨KE, hKEu, hKEc, gE, hgE_inj, hgE_mem⟩ := hall_defect (univ : Finset ↑GU5) allowE (univ : Finset ↑GU5).card le_rfl
        (by intro Q _; have := hhall_E Q; omega)
      have hKE_univ : KE = univ := eq_univ_of_card KE (by rw [hKEc, card_univ])
      subst hKE_univ
      let N0 : Col7 → Spc := fun j => (GU5.attach.filter fun e => gE e = j).image Subtype.val
      have hN0_card_le1 : ∀ j : Col7, (N0 j).card ≤ 1 := fun j => by
        refine card_le_one.mpr fun e1 he1 e2 he2 => ?_
        obtain ⟨a1, ha1, rfl⟩ := mem_image.mp he1
        obtain ⟨a2, ha2, rfl⟩ := mem_image.mp he2
        have := hgE_inj (mem_univ a1) (mem_univ a2) ((mem_filter.mp ha1).2.trans (mem_filter.mp ha2).2.symm)
        exact congrArg Subtype.val this
      have hN0_compat : Compat7 T c N0 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j e he
          obtain ⟨a, _, rfl⟩ := mem_image.mp he
          exact (mem_filter.mp a.2).1
        · intro j e1 he1 e2 he2 hne
          have hle1 := hN0_card_le1 j
          exact absurd (card_le_one.mp hle1 e1 he1 e2 he2) hne
        · intro A e he
          obtain ⟨a, ha, rfl⟩ := mem_image.mp he
          have hdisj : Disjoint a.1 (covV c (gE a)) := (mem_filter.mp (hgE_mem a (mem_univ a))).2
          rw [(mem_filter.mp ha).2] at hdisj
          exact disjoint_left.mpr fun v hvA hve =>
            disjoint_left.mp hdisj hve (mem_covV.mpr ⟨A, rfl, hvA⟩)
        · intro i j hij
          rw [disjoint_left]; intro e hei hej
          obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hei
          obtain ⟨a2, ha2, h12⟩ := mem_image.mp hej
          have : a1 = a2 := Subtype.ext h12.symm
          exact hij ((mem_filter.mp ha1).2.symm.trans (this ▸ (mem_filter.mp ha2).2))
      have hN0_used : usedEdges N0 = GU5 := by
        ext e; simp only [usedEdges, N0, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, mem_attach]
        constructor
        · rintro ⟨_, a, _, rfl⟩; exact a.2
        · intro he; exact ⟨gE ⟨e, he⟩, ⟨e, he⟩, rfl, rfl⟩
      exact ⟨N0, hN0_compat, hN0_used, hN0_card_le1⟩
    obtain ⟨N0, hN0_compat, hN0_used, hN0_card_le1⟩ := hN0_ex
    -- Substep 4b: b-matching C via bmatching_cut!
    let avail (u : Pt) : Finset Col7 := univ.filter fun j => u ∈ uncV c j ∧ ∀ e ∈ N0 j, u ∉ e
    let rem (u : Pt) : ℕ := (if u = x then 2 else 3) - b_deg u
    have hC_exists : ∃ C : Pt → Finset Col7,
        (∀ u ∈ U5, C u ⊆ avail u ∧ (C u).card = rem u) ∧
        (∀ j ∈ (univ : Finset Col7), (U5.filter fun u => j ∈ C u).card ≤ cap j) := by
      apply bmatching_cut U5 univ avail (fun _ _ => subset_univ _) rem cap
      -- Verify cut condition for every S ⊆ U5, K ⊆ univ!
      intro S hSU K _
      -- First: for each u ∈ U5, |avail u| = 3 + a_deg u!
      have havail_card : ∀ u ∈ U5, (avail u).card = 3 + a_deg u := fun u hu => by
        let Ct : Finset Col7 := univ.filter fun j => u ∉ uncV c j
        let Ce : Finset Col7 := univ.filter fun j => ∃ e ∈ N0 j, u ∈ e
        have hCt_card : Ct.card = d T u := by
          refine card_bij (fun j hj => (by
            have h1 := (mem_filter.mp hj).2
            rw [mem_uncV] at h1; push Not at h1; exact h1.choose.1 : Blk)) ?_ ?_ ?_
          · intro j hj
            have h1 := (mem_filter.mp hj).2; rw [mem_uncV] at h1; push Not at h1
            exact mem_filter.mpr ⟨h1.choose.2, h1.choose_spec.2⟩
          · intro j1 hj1 j2 hj2 heq
            have h1 := (mem_filter.mp hj1).2; rw [mem_uncV] at h1; push Not at h1
            have h2 := (mem_filter.mp hj2).2; rw [mem_uncV] at h2; push Not at h2
            rw [← h1.choose_spec.1, ← h2.choose_spec.1]; congr 1; exact Subtype.ext heq
          · intro t ht
            obtain ⟨htT, hut⟩ := mem_filter.mp ht
            let j := c ⟨t, htT⟩
            have hjCt : j ∈ Ct := mem_filter.mpr ⟨mem_univ j, fun h => by
              rw [mem_uncV] at h; exact h ⟨t, htT⟩ rfl hut⟩
            refine ⟨j, hjCt, ?_⟩
            have h1 := (mem_filter.mp hjCt).2; rw [mem_uncV] at h1; push Not at h1
            by_contra hne
            exact hc_prop h1.choose ⟨t, htT⟩ (fun h => hne (congrArg Subtype.val h))
              ⟨u, mem_inter.mpr ⟨h1.choose_spec.2, hut⟩⟩ h1.choose_spec.1
        have hCe_card : Ce.card = d GU5 u := by
          refine card_bij (fun j hj => (mem_filter.mp hj).2.choose) ?_ ?_ ?_
          · intro j hj
            have hs := (mem_filter.mp hj).2.choose_spec
            exact mem_filter.mpr ⟨hN0_used ▸ mem_biUnion.mpr ⟨j, mem_univ j, hs.1⟩, hs.2⟩
          · intro j1 hj1 j2 hj2 heq
            by_contra hne
            have h1 := (mem_filter.mp hj1).2.choose_spec.1
            have h2 := (mem_filter.mp hj2).2.choose_spec.1
            exact disjoint_left.mp (hN0_compat.disj j1 j2 hne) h1 (heq ▸ h2)
          · intro e he
            obtain ⟨heG, hue⟩ := mem_filter.mp he
            have heU : e ∈ usedEdges N0 := hN0_used.symm ▸ heG
            obtain ⟨j, _, hej⟩ := mem_biUnion.mp heU
            have hjCe : j ∈ Ce := mem_filter.mpr ⟨mem_univ j, ⟨e, hej, hue⟩⟩
            refine ⟨j, hjCe, ?_⟩
            exact card_le_one.mp (hN0_card_le1 j) _ (mem_filter.mp hjCe).2.choose_spec.1 _ hej
        have hCtCe_disj : Disjoint Ct Ce := disjoint_left.mpr fun j hj1 hj2 => by
          have h1 := (mem_filter.mp hj1).2; rw [mem_uncV] at h1; push Not at h1
          obtain ⟨A, hcA, huA⟩ := h1
          obtain ⟨e, hej, hue⟩ := (mem_filter.mp hj2).2
          exact disjoint_left.mp (hN0_compat.avoid A e (hcA ▸ hej)) huA hue
        have hcomp : avail u = univ \ (Ct ∪ Ce) := by
          ext j; simp only [avail, Ct, Ce, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, not_or, not_not, not_exists, not_and]
        have hsd := card_sdiff_add_card_eq_card (subset_univ (Ct ∪ Ce))
        rw [← hcomp, card_union_of_disjoint hCtCe_disj, hCt_card, hCe_card, card_univ, Fintype.card_fin] at hsd
        have hdu := hd_split u hu; have hgu := hdeg_GU5 u hu; omega
      -- Rewrite cut condition as: ∑ j ∈ K, (|S ∩ inF j| - cap j) ≤ ∑ u ∈ S, (|avail u| - rem u)
      -- Even simpler: work directly in ℤ or with Nat excess:
      -- ∑ u ∈ S, (avail u).card = ∑ u ∈ S, (avail u ∩ K).card + ∑ u ∈ S, (avail u \ K).card
      -- Let inF j := U5.filter (fun u => j ∈ avail u).
      let inF (j : Col7) : Blk := U5.filter fun u => j ∈ avail u
      let defect (u : Pt) : ℕ := (3 + a_deg u) - rem u
      have hrem_le : ∀ u ∈ U5, rem u ≤ 3 + a_deg u := fun u hu => by
        simp only [rem]; split_ifs <;> omega
      have hdef_val : ∀ u ∈ U5, defect u = a_deg u + b_deg u + (if u = x then 1 else 0) - (if b_deg u = 4 then 1 else 0) := by
        intro u hu
        have hgu := hdeg_GU5 u hu
        simp only [defect, rem]
        by_cases hux : u = x
        · subst hux
          have hdu := hd_split u hu; rw [hx] at hdu
          rw [if_pos rfl, if_pos rfl, if_neg (by omega)]; omega
        · rw [if_neg hux, if_neg hux]
          by_cases hb4 : b_deg u = 4
          · rw [if_pos hb4]; omega
          · rw [if_neg hb4]; omega
      have hdef_pos : ∀ u ∈ U5, 1 ≤ defect u := fun u hu => by
        have hfull := Packing.full hT u; have hdu := hd_split u hu
        have hdv := hdef_val u hu; split_ifs at hdv <;> omega
      -- Rewrite goal via excess: ∑ j ∈ univ, ((S ∩ inF j).card - cap j) ≤ ∑ u ∈ S, defect u!
      suffices hexc : ∑ j : Col7, ((S ∩ inF j).card - cap j) ≤ ∑ u ∈ S, defect u by
        have hsum_avail : ∑ u ∈ S, (avail u).card = ∑ u ∈ S, (avail u ∩ K).card + ∑ u ∈ S, (avail u \ K).card := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun u _ => ?_
          have := card_sdiff_add_card_inter (avail u) K; omega
        have hsum_K : ∑ u ∈ S, (avail u ∩ K).card = ∑ j ∈ K, (S ∩ inF j).card := by
          have h1 : ∑ u ∈ S, (avail u ∩ K).card = ∑ u ∈ S, ∑ j ∈ K, if j ∈ avail u then 1 else 0 :=
            sum_congr rfl fun u _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
          rw [h1, sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_boole, Nat.cast_id]; congr 1; ext u; simp only [mem_filter, mem_inter, inF]
          exact ⟨fun ⟨huS, hju⟩ => ⟨huS, hSU huS, hju⟩, fun ⟨huS, _, hju⟩ => ⟨huS, hju⟩⟩
        have hsum_def : ∑ u ∈ S, (avail u).card = ∑ u ∈ S, rem u + ∑ u ∈ S, defect u := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun u hu => ?_
          rw [havail_card u (hSU hu)]; simp only [defect]; have := hrem_le u (hSU hu); omega
        have hK_le : ∑ j ∈ K, (S ∩ inF j).card ≤ ∑ j ∈ K, cap j + ∑ j ∈ K, ((S ∩ inF j).card - cap j) := by
          rw [← sum_add_distrib]; exact sum_le_sum fun j _ => by omega
        have hK_univ : ∑ j ∈ K, ((S ∩ inF j).card - cap j) ≤ ∑ j : Col7, ((S ∩ inF j).card - cap j) :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      -- Helper: characterize inF j for every color j!
      -- Every color j is either:
      --  (1) a T30-color (∃ t ∈ T30, c t = j): then inF j ⊆ U5 \ t, so |inF j| ≤ 2 = cap j ⇒ excess = 0!
      --  (2) a T21-color (∃ t ∈ T21, c t = j): cap j = 1, inF j = (U5 \ (t ∩ U5)) \ (e_j if N0 j = {e_j})
      --  (3) an empty color (no T\F in j): cap j = 2, inF j = U5 \ (e_j if N0 j = {e_j})
      let is30 (j : Col7) : Prop := ∃ t, ∃ ht : t ∈ T30, c ⟨t, (mem_sdiff.mp (hT30_sub ht)).1⟩ = j
      have his30_disj_21 : ∀ j : Col7, ¬ (is30 j ∧ is21 j) := fun j ⟨⟨t3, ht3, hc3⟩, ⟨t2, ht2, hc2⟩⟩ => by
        have := hc_TF_inj t3 (hT30_sub ht3) t2 (hT21_sub ht2) (hc3.trans hc2.symm)
        exact disjoint_left.mp hT30_T21_disj ht3 (this ▸ ht2)
      have hinF_eq : ∀ j : Col7,
          (∀ t (ht : t ∈ T30), c ⟨t, (mem_sdiff.mp (hT30_sub ht)).1⟩ = j →
            inF j = (U5 \ t) \ (N0 j).biUnion id) ∧
          (∀ t (ht : t ∈ T21), c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j →
            inF j = (U5 \ (t ∩ U5)) \ (N0 j).biUnion id) ∧
          (¬ is30 j → ¬ is21 j → inF j = U5 \ (N0 j).biUnion id) := by
        intro j
        have hmem_inF : ∀ u ∈ U5, u ∈ inF j ↔ u ∈ uncV c j ∧ u ∉ (N0 j).biUnion id := fun u hu => by
          simp only [inF, avail, mem_filter, mem_univ, true_and, mem_biUnion, id_eq, not_exists, not_and]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hu, h1, h2⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · intro t ht hct; ext u
          simp only [mem_sdiff]
          by_cases huU : u ∈ U5
          · rw [hmem_inF u huU]
            have hiff : u ∈ uncV c j ↔ u ∉ t := by
              rw [mem_uncV]; constructor
              · intro h hut; exact h ⟨t, (mem_sdiff.mp (hT30_sub ht)).1⟩ hct hut
              · intro hnt A hcA huA
                have hntF : A.1 ∉ F := fun hF => (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨A.1, hF, huA⟩)
                have hAeq := hc_TF_inj A.1 (mem_sdiff.mpr ⟨A.2, hntF⟩) t (hT30_sub ht) (hcA.trans hct.symm)
                exact hnt (hAeq ▸ huA)
            rw [hiff]; tauto
          · exact ⟨fun h => absurd (mem_filter.mp h).1 huU, fun h => absurd h.1.1 huU⟩
        · intro t ht hct; ext u
          simp only [mem_sdiff, mem_inter]
          by_cases huU : u ∈ U5
          · rw [hmem_inF u huU]
            have hiff : u ∈ uncV c j ↔ ¬ (u ∈ t ∧ u ∈ U5) := by
              rw [mem_uncV]; constructor
              · intro h ⟨hut, _⟩; exact h ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ hct hut
              · intro hnt A hcA huA
                have hntF : A.1 ∉ F := fun hF => (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨A.1, hF, huA⟩)
                have hAeq := hc_TF_inj A.1 (mem_sdiff.mpr ⟨A.2, hntF⟩) t (hT21_sub ht) (hcA.trans hct.symm)
                exact hnt ⟨hAeq ▸ huA, huU⟩
            rw [hiff]; tauto
          · exact ⟨fun h => absurd (mem_filter.mp h).1 huU, fun h => absurd h.1.1 huU⟩
        · intro hn30 hn21; ext u
          simp only [mem_sdiff]
          by_cases huU : u ∈ U5
          · rw [hmem_inF u huU]
            have hunc : u ∈ uncV c j := by
              rw [mem_uncV]; intro A hcA huA
              have hntF : A.1 ∉ F := fun hF => (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨A.1, hF, huA⟩)
              have hATF : A.1 ∈ T \ F := mem_sdiff.mpr ⟨A.2, hntF⟩
              rw [hTF_eq] at hATF
              rcases mem_union.mp hATF with h30 | h21
              · exact hn30 ⟨A.1, h30, hcA⟩
              · exact hn21 ⟨A.1, h21, hcA⟩
            tauto
          · exact ⟨fun h => absurd (mem_filter.mp h).1 huU, fun h => absurd h.1 huU⟩
      -- Note: (N0 j).card ≤ 1; if N0 j = {e}, then (N0 j).biUnion id = e (card 2, subset of U5)
      have hN0_bi_card : ∀ j : Col7, ((N0 j).biUnion id).card = 2 * (N0 j).card := fun j => by
        have hle := hN0_card_le1 j
        by_cases h0 : (N0 j).card = 0
        · rw [card_eq_zero.mp h0]; simp
        · obtain ⟨e, heq⟩ := card_eq_one.mp (by omega : (N0 j).card = 1)
          have heG : e ∈ GU5 := hN0_used ▸ mem_biUnion.mpr ⟨j, mem_univ j, heq ▸ mem_singleton_self e⟩
          rw [heq, Finset.singleton_biUnion, id_eq, (mem_filter.mp (mem_filter.mp heG).1).2, card_singleton]
      have hN0_bi_sub : ∀ j : Col7, (N0 j).biUnion id ⊆ U5 := fun j v hv => by
        obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
        have heG : e ∈ GU5 := hN0_used ▸ mem_biUnion.mpr ⟨j, mem_univ j, he⟩
        exact (mem_filter.mp heG).2 hve
      have hN0_bi_disj_t : ∀ j : Col7, ∀ t (ht : t ∈ T \ F), c ⟨t, (mem_sdiff.mp ht).1⟩ = j →
          Disjoint ((N0 j).biUnion id) t := fun j t ht hct => by
        rw [disjoint_left]; intro v hv hvt
        obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
        exact disjoint_left.mp (hN0_compat.avoid ⟨t, (mem_sdiff.mp ht).1⟩ e (hct ▸ he)) hvt hve
      have hsum_N0 : ∑ j : Col7, (N0 j).card = GU5.card := by
        rw [← hN0_used, usedEdges, card_biUnion (fun i _ j _ hij => hN0_compat.disj i j hij)]
      -- Every T30 color has excess 0!
      have hexc_30 : ∀ j : Col7, is30 j → (S ∩ inF j).card - cap j = 0 := fun j ⟨t, ht, hct⟩ => by
        have hcap2 : cap j = 2 := by
          simp only [cap]; rw [if_neg (fun h => his30_disj_21 j ⟨⟨t, ht, hct⟩, h⟩)]
        have hinF_le : (inF j).card ≤ 2 := by
          rw [(hinF_eq j).1 t ht hct]
          have h1 := card_le_card (sdiff_subset : (U5 \ t) \ (N0 j).biUnion id ⊆ U5 \ t)
          have h2 := card_sdiff_add_card_eq_card (hT30_card_3 t ht).1
          rw [(hT30_card_3 t ht).2, hU5_card] at h2; omega
        have hle := (card_le_card (inter_subset_right (s₁ := S) (s₂ := inF j))).trans hinF_le
        omega
      -- Every T21 color with (N0 j).card = 1 has excess 0!
      have hexc_21_n1 : ∀ j : Col7, is21 j → (N0 j).card = 1 → (S ∩ inF j).card - cap j = 0 := fun j ⟨t, ht, hct⟩ hn1 => by
        have hcap1 : cap j = 1 := by simp only [cap]; rw [if_pos ⟨t, ht, hct⟩]
        have hinF_le : (inF j).card ≤ 1 := by
          rw [(hinF_eq j).2.1 t ht hct]
          have hsub : (N0 j).biUnion id ⊆ U5 \ (t ∩ U5) := fun v hv =>
            mem_sdiff.mpr ⟨hN0_bi_sub j hv, fun h => disjoint_left.mp (hN0_bi_disj_t j t (hT21_sub ht) hct) hv (mem_inter.mp h).1⟩
          have h1 := card_sdiff_add_card_eq_card hsub
          have h2 := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := t) (s₂ := U5))
          rw [(hT21_card_2 t ht).1, hU5_card] at h2
          rw [hN0_bi_card j, hn1] at h1; omega
        have hle := (card_le_card (inter_subset_right (s₁ := S) (s₂ := inF j))).trans hinF_le
        omega
      -- Helper: if some u ∈ U5 has b_deg u = 4, then T30.card = 0 (else at most 1 deg-1 vertex in U5!)
      have hb4_no_T30 : ∀ u ∈ U5, b_deg u = 4 → T30.card = 0 ∧ 4 ≤ T21.card := fun u hu hb4 => by
        have hB4 : 4 ≤ T21.card := by
          have := card_le_card (filter_subset (fun t : Blk => u ∈ t) T21); change b_deg u ≤ T21.card at this; omega
        refine ⟨?_, hB4⟩
        by_contra hA_pos
        have hA1 : T30.card = 1 := by
          have := hGU5_card; have hTF5 : T30.card + T21.card ≤ 5 := by
            have h1 := card_sdiff_add_card_eq_card hFT
            rw [hF7, hTF_eq, card_union_of_disjoint hT30_T21_disj] at h1; omega
          omega
        obtain ⟨t3, ht3_eq⟩ := card_eq_one.mp hA1
        have ht3_mem : t3 ∈ T30 := ht3_eq ▸ mem_singleton_self t3
        have ha_u : a_deg u = 0 := by have := hdeg_GU5 u hu; omega
        have hu_nt3 : u ∉ t3 := fun h => by
          have : 1 ≤ a_deg u := card_pos.mpr ⟨t3, mem_filter.mpr ⟨ht3_mem, h⟩⟩; omega
        -- Every v ∈ U5 \ {u} is paired with u in one of the 4 T21 triples at u!
        have hb_other : ∀ v ∈ U5, v ≠ u → 1 ≤ b_deg v := fun v hv hvu => by
          -- If {u, v} were not in any T21 at u, it would be in GU5, contradicting d GU5 u = 0!
          have hgu0 : d GU5 u = 0 := by have := hdeg_GU5 u hu; omega
          have hnotG : ({u, v} : Blk) ∉ GU5 := fun hG => by
            have : 1 ≤ d GU5 u := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨hG, by simp⟩⟩; omega
          rw [hmem_GU5 u hu v hv hvu.symm] at hnotG; push Not at hnotG
          obtain ⟨t, ht21, _, hvt⟩ := hnotG (fun t ht hut _ => hu_nt3 (mem_singleton.mp (ht3_eq ▸ ht) ▸ hut))
          exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht21, hvt⟩⟩
        -- So every v ∈ t3 has a_deg v ≥ 1 AND b_deg v ≥ 1 (d T v ≥ 2), and u has d T u ≥ 4!
        -- That leaves AT MOST 1 vertex in U5 \ ({u} ∪ t3) with d T = 1, contradicting x ≠ y!
        have hx_nt3 : x ∉ t3 := fun hxt => by
          have ha1 : 1 ≤ a_deg x := card_pos.mpr ⟨t3, mem_filter.mpr ⟨ht3_mem, hxt⟩⟩
          have hxu : x ≠ u := fun h => hu_nt3 (h ▸ hxt)
          have hb1 := hb_other x hxU hxu
          have := hd_split x hxU; omega
        have hy_nt3 : y ∉ t3 := fun hyt => by
          have ha1 : 1 ≤ a_deg y := card_pos.mpr ⟨t3, mem_filter.mpr ⟨ht3_mem, hyt⟩⟩
          have hyu : y ≠ u := fun h => hu_nt3 (h ▸ hyt)
          have hb1 := hb_other y hyU hyu
          have := hd_split y hyU; omega
        have hxu : x ≠ u := fun h => by have := hd_split x hxU; rw [← h] at hb4; omega
        have hyu : y ≠ u := fun h => by have := hd_split y hyU; rw [← h] at hb4; omega
        have hsub : insert u (insert x (insert y t3)) ⊆ U5 :=
          insert_subset hu (insert_subset hxU (insert_subset hyU (hT30_card_3 t3 ht3_mem).1))
        have h6 := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hxu.symm, hyu.symm, hu_nt3]),
            card_insert_of_notMem (by simp [hyx.symm, hx_nt3]),
            card_insert_of_notMem hy_nt3, (hT30_card_3 t3 ht3_mem).2, hU5_card] at h6
        omega
      -- Helper: at most one vertex in U5 has b_deg u = 4
      have hb4_uniq : (U5.filter fun u => b_deg u = 4).card ≤ 1 := by
        refine card_le_one.mpr fun u1 hu1 u2 hu2 => ?_
        by_contra h12
        have hB4 : 4 ≤ T21.card := (hb4_no_T30 u1 (mem_filter.mp hu1).1 (mem_filter.mp hu1).2).2
        have hT21_le5 : T21.card ≤ 5 := by
          have h1 := card_sdiff_add_card_eq_card hFT
          rw [hF7, hTF_eq, card_union_of_disjoint hT30_T21_disj] at h1; omega
        -- At most 1 T21 triple contains both u1 and u2, so 4 + 4 - 1 = 7 ≤ T21.card ≤ 5!
        have hinter : ((T21.filter fun t => u1 ∈ t) ∩ (T21.filter fun t => u2 ∈ t)).card ≤ 1 := by
          refine card_le_one.mpr fun t1 ht1 t2 ht2 => ?_
          by_contra ht12
          have hsub : ({u1, u2} : Blk) ⊆ t1 ∩ t2 := by
            intro v hv; simp at hv; rcases hv with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ht1).1).2, (mem_filter.mp (mem_inter.mp ht2).1).2⟩
            · exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp ht1).2).2, (mem_filter.mp (mem_inter.mp ht2).2).2⟩
          have h2 := card_le_card hsub; rw [card_pair h12] at h2
          have := Packing.linear hT t1 (mem_sdiff.mp (hT21_sub (mem_filter.mp (mem_inter.mp ht1).1).1)).1
            t2 (mem_sdiff.mp (hT21_sub (mem_filter.mp (mem_inter.mp ht2).1).1)).1 ht12
          omega
        have hu := card_union_add_card_inter (T21.filter fun t => u1 ∈ t) (T21.filter fun t => u2 ∈ t)
        have hle := card_le_card (union_subset (filter_subset (fun t : Blk => u1 ∈ t) T21) (filter_subset (fun t : Blk => u2 ∈ t) T21))
        have h41 := (mem_filter.mp hu1).2; have h42 := (mem_filter.mp hu2).2
        change _ = b_deg u1 + b_deg u2 at hu; omega
      -- Helper: e30 := #{j : is30 j ∧ (N0 j).card = 1} satisfies:
      --   if A = 0: e30 = 0; if A = 2: e30 = 0; if A = 1 and e30 = 1: B ≥ 2!
      let C30_cols : Finset Col7 := univ.filter is30
      let C21_cols : Finset Col7 := univ.filter is21
      let Cemp_cols : Finset Col7 := univ.filter fun j => ¬ is30 j ∧ ¬ is21 j
      have hC30_card : C30_cols.card = T30.card := by
        refine card_bij (fun j _ => (mem_filter.mp (by assumption : j ∈ C30_cols)).2.choose) ?_ ?_ ?_
        · intro j hj; exact (mem_filter.mp hj).2.choose_spec.1
        · intro j1 hj1 j2 hj2 heq
          have h1 := (mem_filter.mp hj1).2.choose_spec.2
          have h2 := (mem_filter.mp hj2).2.choose_spec.2
          rw [← h1, ← h2]; congr 1; exact Subtype.ext heq
        · intro t ht
          have hmem : c ⟨t, (mem_sdiff.mp (hT30_sub ht)).1⟩ ∈ C30_cols := mem_filter.mpr ⟨mem_univ _, ⟨t, ht, rfl⟩⟩
          refine ⟨c ⟨t, (mem_sdiff.mp (hT30_sub ht)).1⟩, hmem, ?_⟩
          exact hc_TF_inj _ (hT30_sub (mem_filter.mp hmem).2.choose_spec.1) t (hT30_sub ht) (mem_filter.mp hmem).2.choose_spec.2
      have hC21_card : C21_cols.card = T21.card := by
        refine card_bij (fun j _ => (mem_filter.mp (by assumption : j ∈ C21_cols)).2.choose) ?_ ?_ ?_
        · intro j hj; exact (mem_filter.mp hj).2.choose_spec.1
        · intro j1 hj1 j2 hj2 heq
          have h1 := (mem_filter.mp hj1).2.choose_spec.2
          have h2 := (mem_filter.mp hj2).2.choose_spec.2
          rw [← h1, ← h2]; congr 1; exact Subtype.ext heq
        · intro t ht
          have hmem : c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ ∈ C21_cols := mem_filter.mpr ⟨mem_univ _, ⟨t, ht, rfl⟩⟩
          refine ⟨c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩, hmem, ?_⟩
          exact hc_TF_inj _ (hT21_sub (mem_filter.mp hmem).2.choose_spec.1) t (hT21_sub ht) (mem_filter.mp hmem).2.choose_spec.2
      have hdisj_C30_21 : Disjoint C30_cols C21_cols := disjoint_left.mpr fun j h1 h2 =>
        his30_disj_21 j ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
      have hdisj_Cemp : Disjoint Cemp_cols (C30_cols ∪ C21_cols) := disjoint_left.mpr fun j h1 h2 => by
        obtain ⟨hn30, hn21⟩ := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with h | h
        · exact hn30 (mem_filter.mp h).2
        · exact hn21 (mem_filter.mp h).2
      have huniv_cols : (univ : Finset Col7) = Cemp_cols ∪ (C30_cols ∪ C21_cols) := by
        ext j; simp only [mem_univ, mem_union, Cemp_cols, C30_cols, C21_cols, mem_filter, true_and, true_iff]
        by_cases h1 : is30 j
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : is21 j
          · exact Or.inr (Or.inr h2)
          · exact Or.inl ⟨h1, h2⟩
      have hCemp_card : Cemp_cols.card + T30.card + T21.card = 7 := by
        have h7 : (univ : Finset Col7).card = 7 := by simp
        rw [huniv_cols, card_union_of_disjoint hdisj_Cemp, card_union_of_disjoint hdisj_C30_21, hC30_card, hC21_card] at h7
        omega
      let e30 : ℕ := ∑ j ∈ C30_cols, (N0 j).card
      let e21 : ℕ := ∑ j ∈ C21_cols, (N0 j).card
      let eemp : ℕ := ∑ j ∈ Cemp_cols, (N0 j).card
      have he_sum : eemp + e30 + e21 = GU5.card := by
        have h := hsum_N0
        rw [huniv_cols, sum_union hdisj_Cemp, sum_union hdisj_C30_21] at h
        change eemp + (e30 + e21) = GU5.card at h; omega
      have he30_le_A : e30 ≤ T30.card := by
        calc e30 = ∑ j ∈ C30_cols, (N0 j).card := rfl
          _ ≤ ∑ _j ∈ C30_cols, 1 := sum_le_sum fun j _ => hN0_card_le1 j
          _ = C30_cols.card := by simp
          _ = T30.card := hC30_card
      have he30_zero_of_A2 : T30.card = 2 → e30 = 0 := fun hA2 => by
        obtain ⟨t1, t2, h12, hT30_eq⟩ := card_eq_two.mp hA2
        have ht1 : t1 ∈ T30 := hT30_eq ▸ by simp
        have ht2 : t2 ∈ T30 := hT30_eq ▸ by simp
        have hu12 : t1 ∪ t2 = U5 := by
          have hsub := union_subset (hT30_card_3 t1 ht1).1 (hT30_card_3 t2 ht2).1
          have hi := Packing.linear hT t1 (mem_sdiff.mp (hT30_sub ht1)).1 t2 (mem_sdiff.mp (hT30_sub ht2)).1 h12
          have hu := card_union_add_card_inter t1 t2
          rw [(hT30_card_3 t1 ht1).2, (hT30_card_3 t2 ht2).2] at hu
          exact eq_of_subset_of_card_le hsub (by rw [hU5_card]; omega)
        have hzero : ∀ j ∈ C30_cols, (N0 j).card = 0 := fun j hj => by
          obtain ⟨t, ht, hct⟩ := (mem_filter.mp hj).2
          by_contra hpos
          obtain ⟨e, hej⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
          have heG : e ∈ GU5 := hN0_used ▸ mem_biUnion.mpr ⟨j, mem_univ j, hej⟩
          have hdisj := hN0_compat.avoid ⟨t, (mem_sdiff.mp (hT30_sub ht)).1⟩ e (hct ▸ hej)
          have ht_or : t = t1 ∨ t = t2 := by rw [hT30_eq] at ht; simpa using ht
          -- e ⊆ U5 \ t ⊆ the other triple, contradicting e ∈ GU5!
          have he_sub : e ⊆ (if t = t1 then t2 else t1) := fun v hv => by
            have hvU : v ∈ U5 := (mem_filter.mp heG).2 hv
            have hvt : v ∉ t := fun h => disjoint_left.mp hdisj h hv
            have hv12 : v ∈ t1 ∪ t2 := hu12 ▸ hvU
            rcases ht_or with rfl | rfl
            · rw [if_pos rfl]; exact (mem_union.mp hv12).resolve_left hvt
            · rw [if_neg h12.symm]; exact (mem_union.mp hv12).resolve_right hvt
          have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp heG).1).2
          obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < e.card)
          obtain ⟨v, hvu, rfl⟩ := pair_other he2 hu
          have hnt := (hmem_GU5 u ((mem_filter.mp heG).2 (by simp)) v ((mem_filter.mp heG).2 (by simp)) hvu.symm).mp heG
          split_ifs at he_sub
          · exact hnt.1 t2 ht2 ⟨he_sub (by simp), he_sub (by simp)⟩
          · exact hnt.1 t1 ht1 ⟨he_sub (by simp), he_sub (by simp)⟩
        simp only [e30, sum_congr rfl hzero, sum_const_zero]
      have he30_B_ge2 : T30.card = 1 → e30 = 1 → 2 ≤ T21.card := fun hA1 he1 => by
        obtain ⟨t3, ht3_eq⟩ := card_eq_one.mp hA1
        have ht3 : t3 ∈ T30 := ht3_eq ▸ mem_singleton_self t3
        -- Since e30 = 1, the color j3 of t3 contains an edge e ∈ GU5 disjoint from t3, so e = U5 \ t3!
        have hex_e : ∃ e ∈ GU5, Disjoint e t3 := by
          have hpos : 0 < ∑ j ∈ C30_cols, (N0 j).card := by omega
          obtain ⟨j, hj, hjpos⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
          obtain ⟨e, hej⟩ := card_pos.mp (Nat.pos_of_ne_zero hjpos)
          obtain ⟨t, ht, hct⟩ := (mem_filter.mp hj).2
          have hteq : t = t3 := mem_singleton.mp (ht3_eq ▸ ht)
          exact ⟨e, hN0_used ▸ mem_biUnion.mpr ⟨j, mem_univ j, hej⟩,
            (hN0_compat.avoid ⟨t, (mem_sdiff.mp (hT30_sub ht)).1⟩ e (hct ▸ hej)).symm.mono_right (hteq ▸ Subset.rfl)⟩
        obtain ⟨e, heG, hed⟩ := hex_e
        have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp heG).1).2
        obtain ⟨r1, r2, hr12, rfl⟩ := card_eq_two.mp he2
        have hr1U : r1 ∈ U5 := (mem_filter.mp heG).2 (by simp)
        have hr2U : r2 ∈ U5 := (mem_filter.mp heG).2 (by simp)
        have hr1_nt3 : r1 ∉ t3 := fun h => disjoint_left.mp hed (by simp) h
        have hr2_nt3 : r2 ∉ t3 := fun h => disjoint_left.mp hed (by simp) h
        -- Both r1 and r2 have a_deg = 0, so by Full T each has b_deg ≥ 1, and {r1, r2} ∈ GU5 so they can't share a T21!
        have hb1 : 1 ≤ b_deg r1 := by
          have := Packing.full hT r1; have := hd_split r1 hr1U
          have ha0 : a_deg r1 = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht =>
            hr1_nt3 (mem_singleton.mp (ht3_eq ▸ (mem_filter.mp ht).1) ▸ (mem_filter.mp ht).2))
          omega
        have hb2 : 1 ≤ b_deg r2 := by
          have := Packing.full hT r2; have := hd_split r2 hr2U
          have ha0 : a_deg r2 = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht =>
            hr2_nt3 (mem_singleton.mp (ht3_eq ▸ (mem_filter.mp ht).1) ▸ (mem_filter.mp ht).2))
          omega
        obtain ⟨s1, hs1⟩ := card_pos.mp hb1
        obtain ⟨s2, hs2⟩ := card_pos.mp hb2
        have hs12 : s1 ≠ s2 := fun h =>
          ((hmem_GU5 r1 hr1U r2 hr2U hr12).mp heG).2 s1 (mem_filter.mp hs1).1 ⟨(mem_filter.mp hs1).2, h ▸ (mem_filter.mp hs2).2⟩
        have hsub : ({s1, s2} : Spc) ⊆ T21 := by
          intro s hs; simp at hs; rcases hs with rfl | rfl; exact (mem_filter.mp hs1).1; exact (mem_filter.mp hs2).1
        have h2 := card_le_card hsub; rw [card_pair hs12] at h2; exact h2
      -- Incidence sums on U5: ∑ u ∈ U5, a_deg u = 3 * T30.card, ∑ u ∈ U5, b_deg u = 2 * T21.card
      have hsum_aU : ∑ u ∈ U5, a_deg u = 3 * T30.card := by
        have h1 : ∑ u ∈ U5, a_deg u = ∑ t ∈ T30, (t ∩ U5).card := by
          have hl : ∑ u ∈ U5, a_deg u = ∑ u ∈ U5, ∑ t ∈ T30, if u ∈ t then 1 else 0 :=
            sum_congr rfl fun u _ => by rw [sum_boole, Nat.cast_id]
          rw [hl, sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_boole, Nat.cast_id]; congr 1; ext u; simp [mem_filter, mem_inter, and_comm]
        rw [h1, sum_congr rfl fun t ht => by rw [inter_eq_left.mpr (hT30_card_3 t ht).1, (hT30_card_3 t ht).2]]
        simp [mul_comm]
      have hsum_bU : ∑ u ∈ U5, b_deg u = 2 * T21.card := by
        have h1 : ∑ u ∈ U5, b_deg u = ∑ t ∈ T21, (t ∩ U5).card := by
          have hl : ∑ u ∈ U5, b_deg u = ∑ u ∈ U5, ∑ t ∈ T21, if u ∈ t then 1 else 0 :=
            sum_congr rfl fun u _ => by rw [sum_boole, Nat.cast_id]
          rw [hl, sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_boole, Nat.cast_id]; congr 1; ext u; simp [mem_filter, mem_inter, and_comm]
        rw [h1, sum_congr rfl fun t ht => (hT21_card_2 t ht).1]
        simp [mul_comm]
      -- Split excess sum by Cemp_cols, C30_cols, C21_cols
      have hsum_exc_split : ∑ j : Col7, ((S ∩ inF j).card - cap j) =
          (∑ j ∈ Cemp_cols, ((S ∩ inF j).card - cap j)) + (∑ j ∈ C21_cols, ((S ∩ inF j).card - cap j)) := by
        rw [huniv_cols, sum_union hdisj_Cemp, sum_union hdisj_C30_21]
        have h30z : ∑ j ∈ C30_cols, ((S ∩ inF j).card - cap j) = 0 :=
          sum_eq_zero fun j hj => hexc_30 j (mem_filter.mp hj).2
        rw [h30z, zero_add]
      rw [hsum_exc_split]
      -- Case split on S.card ∈ {0, 1, 2, 3, 4, 5}!
      have hS_le5 : S.card ≤ 5 := (card_le_card hSU).trans hU5_card.le
      by_cases hS1 : S.card ≤ 1
      · -- |S| ≤ 1: every color has cap j ≥ 1, so excess = 0!
        have hz : ∀ j : Col7, (S ∩ inF j).card - cap j = 0 := fun j => by
          have h1 : (S ∩ inF j).card ≤ 1 := (card_le_card inter_subset_left).trans hS1
          have hcap : 1 ≤ cap j := by simp only [cap]; split_ifs <;> omega
          omega
        rw [sum_eq_zero fun j _ => hz j, sum_eq_zero fun j _ => hz j]; omega
      by_cases hS2 : S.card = 2
      · -- |S| = 2: Cemp has cap = 2 (excess 0), C21 has excess ≤ 1 ONLY when t2 ∩ S = ∅ (so t2 ∩ U5 ⊆ U5 \ S)!
        have hz_emp : ∑ j ∈ Cemp_cols, ((S ∩ inF j).card - cap j) = 0 := sum_eq_zero fun j hj => by
          have hcap2 : cap j = 2 := by simp only [cap]; rw [if_neg (mem_filter.mp hj).2.2]
          have hle : (S ∩ inF j).card ≤ 2 := (card_le_card inter_subset_left).trans hS2.le
          omega
        rw [hz_emp, zero_add]
        let R := U5 \ S
        have hR3 : R.card = 3 := by have := card_sdiff_add_card_eq_card hSU; rw [hS2, hU5_card] at this; exact by change R.card + 2 = 5 at this; omega
        have h21_le : ∑ j ∈ C21_cols, ((S ∩ inF j).card - cap j) ≤ (T21.filter fun t => Disjoint (t ∩ U5) S).card := by
          have hterm : ∀ j ∈ C21_cols, (S ∩ inF j).card - cap j ≤
              if ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ Disjoint (t ∩ U5) S then 1 else 0 := fun j hj => by
            obtain ⟨t, ht, hct⟩ := (mem_filter.mp hj).2
            have hcap1 : cap j = 1 := by simp only [cap]; rw [if_pos ⟨t, ht, hct⟩]
            by_cases hdisj : Disjoint (t ∩ U5) S
            · rw [if_pos ⟨t, ht, hct, hdisj⟩]
              have hle : (S ∩ inF j).card ≤ 2 := (card_le_card inter_subset_left).trans hS2.le
              omega
            · rw [if_neg]
              · obtain ⟨v, hv⟩ := not_disjoint_iff.mp hdisj
                have hvn : v ∉ inF j := by rw [(hinF_eq j).2.1 t ht hct]; intro h; exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 hv.1
                have hsub : S ∩ inF j ⊆ S.erase v := fun z hz =>
                  mem_erase.mpr ⟨fun h => hvn (h ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
                have hle := card_le_card hsub; rw [card_erase_of_mem hv.2, hS2] at hle; omega
              · rintro ⟨t', ht', hct', hd'⟩
                have hteq := hc_TF_inj t' (hT21_sub ht') t (hT21_sub ht) (hct'.trans hct.symm)
                exact hdisj (hteq ▸ hd')
          calc ∑ j ∈ C21_cols, ((S ∩ inF j).card - cap j)
              ≤ ∑ j ∈ C21_cols, if ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ Disjoint (t ∩ U5) S then 1 else 0 := sum_le_sum hterm
            _ = (C21_cols.filter fun j => ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ Disjoint (t ∩ U5) S).card := by
                rw [sum_boole, Nat.cast_id]
            _ ≤ (T21.filter fun t => Disjoint (t ∩ U5) S).card := by
                refine card_le_card_of_injOn (fun j => if h : ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ Disjoint (t ∩ U5) S then h.choose else ∅) ?_ ?_
                · intro j hj; have h := (mem_filter.mp hj).2; simp only [mem_coe, dif_pos h]
                  exact mem_filter.mpr ⟨h.choose_spec.1, h.choose_spec.2.2⟩
                · intro j1 hj1 j2 hj2 heq
                  have h1 := (mem_filter.mp hj1).2; have h2 := (mem_filter.mp hj2).2
                  dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
                  rw [← h1.choose_spec.2.1, ← h2.choose_spec.2.1]; congr 1; exact Subtype.ext heq
        have hdisj_le3 : (T21.filter fun t => Disjoint (t ∩ U5) S).card ≤ 3 := by
          have hinj : (T21.filter fun t => Disjoint (t ∩ U5) S).card ≤ (R.powersetCard 2).card := by
            refine card_le_card_of_injOn (fun t => t ∩ U5) ?_ ?_
            · intro t ht
              obtain ⟨ht21, hdt⟩ := mem_filter.mp ht
              refine mem_powersetCard.mpr ⟨fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2, disjoint_left.mp hdt hv⟩,
                (hT21_card_2 t ht21).1⟩
            · intro t1 ht1 t2 ht2 heq
              by_contra hne
              (try dsimp only at heq); have hsub : t1 ∩ U5 ⊆ t1 ∩ t2 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (heq ▸ hv)).1⟩
              have h2 := card_le_card hsub; rw [(hT21_card_2 t1 (mem_filter.mp ht1).1).1] at h2
              have := Packing.linear hT t1 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht1).1)).1
                t2 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht2).1)).1 hne
              omega
          rw [card_powersetCard, hR3] at hinj; exact hinj.trans (by decide)
        have hdef_ge2 : 2 ≤ ∑ u ∈ S, defect u := by
          calc 2 = ∑ _u ∈ S, 1 := by simp [hS2]
            _ ≤ ∑ u ∈ S, defect u := sum_le_sum fun u hu => hdef_pos u (hSU hu)
        by_cases h3 : (T21.filter fun t => Disjoint (t ∩ U5) S).card ≤ 2
        · omega
        · -- = 3: all 3 pairs of R are T21 triples, so every v ∈ R has b_deg v ≥ 2, hence x ∈ S (defect x = 2)!
          have heq3 : (T21.filter fun t => Disjoint (t ∩ U5) S).card = 3 := by omega
          have himg_eq : (T21.filter fun t => Disjoint (t ∩ U5) S).image (fun t => t ∩ U5) = R.powersetCard 2 := by
            refine eq_of_subset_of_card_le ?_ ?_
            · intro p hp; obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
              exact mem_powersetCard.mpr ⟨fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2, disjoint_left.mp (mem_filter.mp ht).2 hv⟩,
                (hT21_card_2 t (mem_filter.mp ht).1).1⟩
            · rw [card_image_of_injOn, heq3, card_powersetCard, hR3]; decide
              intro t1 ht1 t2 ht2 heq; by_contra hne
              (try dsimp only at heq); have hsub : t1 ∩ U5 ⊆ t1 ∩ t2 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (heq ▸ hv)).1⟩
              have h2 := card_le_card hsub; rw [(hT21_card_2 t1 (mem_filter.mp ht1).1).1] at h2
              have := Packing.linear hT t1 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht1).1)).1
                t2 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht2).1)).1 hne; omega
          have hxS : x ∈ S := by
            by_contra hxnS
            have hxR : x ∈ R := mem_sdiff.mpr ⟨hxU, hxnS⟩
            obtain ⟨r1, r2, hr12, hr_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hxR, hR3] : (R.erase x).card = 2)
            have hr1x : r1 ≠ x := (mem_erase.mp (hr_eq ▸ by simp : r1 ∈ R.erase x)).1
            have hr2x : r2 ≠ x := (mem_erase.mp (hr_eq ▸ by simp : r2 ∈ R.erase x)).1
            have hr1R : r1 ∈ R := (mem_erase.mp (hr_eq ▸ by simp : r1 ∈ R.erase x)).2
            have hr2R : r2 ∈ R := (mem_erase.mp (hr_eq ▸ by simp : r2 ∈ R.erase x)).2
            have hp1 : ({x, r1} : Blk) ∈ R.powersetCard 2 := mem_powersetCard.mpr ⟨by
              intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact hxR; exact hr1R, card_pair hr1x.symm⟩
            have hp2 : ({x, r2} : Blk) ∈ R.powersetCard 2 := mem_powersetCard.mpr ⟨by
              intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact hxR; exact hr2R, card_pair hr2x.symm⟩
            rw [← himg_eq] at hp1 hp2
            obtain ⟨s1, hs1, h1eq⟩ := mem_image.mp hp1
            obtain ⟨s2, hs2, h2eq⟩ := mem_image.mp hp2
            have hs12 : s1 ≠ s2 := fun h => by
              have hpeq : ({x, r1} : Blk) = {x, r2} := h1eq.symm.trans (h ▸ h2eq)
              have : r1 ∈ ({x, r2} : Blk) := hpeq ▸ by simp
              simp at this; rcases this with rfl | rfl; exact hr1x rfl; exact hr12 rfl
            have hsub : ({s1, s2} : Spc) ⊆ T21.filter (fun t => x ∈ t) := by
              intro s hs; simp only [mem_insert, mem_singleton] at hs; rcases hs with hs' | hs'
              · rw [hs']; exact mem_filter.mpr ⟨(mem_filter.mp hs1).1, (mem_inter.mp (h1eq.symm ▸ by simp : x ∈ s1 ∩ U5)).1⟩
              · rw [hs']; exact mem_filter.mpr ⟨(mem_filter.mp hs2).1, (mem_inter.mp (h2eq.symm ▸ by simp : x ∈ s2 ∩ U5)).1⟩
            have h2 := card_le_card hsub; rw [card_pair hs12] at h2
            have := hd_split x hxU; change 2 ≤ b_deg x at h2; omega
          have hdx2 : defect x = 2 := by
            have := hdef_val x hxU; have hdu := hd_split x hxU; rw [hx] at hdu
            rw [if_pos rfl, if_neg (by omega)] at this; omega
          have hdef_ge3 : 3 ≤ ∑ u ∈ S, defect u := by
            rw [← add_sum_erase _ _ hxS, hdx2]
            have hrest : 1 ≤ ∑ u ∈ S.erase x, defect u := by
              calc 1 = ∑ _u ∈ S.erase x, 1 := by simp [card_erase_of_mem hxS, hS2]
                _ ≤ ∑ u ∈ S.erase x, defect u := sum_le_sum fun u hu => hdef_pos u (hSU (mem_erase.mp hu).2)
            omega
          omega
      by_cases hS5 : S.card = 5
      · -- |S| = 5 ⇒ S = U5!
        have hSeq : S = U5 := eq_of_subset_of_card_le hSU (by rw [hS5, hU5_card])
        subst hSeq
        have hemp_sum : ∑ j ∈ Cemp_cols, ((U5 ∩ inF j).card - cap j) = 3 * Cemp_cols.card - 2 * eemp := by
          have hterm : ∀ j ∈ Cemp_cols, (U5 ∩ inF j).card - cap j = 3 - 2 * (N0 j).card := fun j hj => by
            have hcap2 : cap j = 2 := by simp only [cap]; rw [if_neg (mem_filter.mp hj).2.2]
            have hinF_eq' := (hinF_eq j).2.2 (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
            have hinter : U5 ∩ inF j = inF j := inter_eq_right.mpr (filter_subset _ _)
            rw [hinter, hinF_eq', hcap2]
            have hsd := card_sdiff_add_card_eq_card (hN0_bi_sub j)
            rw [hN0_bi_card j, hU5_card] at hsd
            have hle1 := hN0_card_le1 j; omega
          rw [sum_congr rfl hterm]
          have hadd : ∑ j ∈ Cemp_cols, (3 - 2 * (N0 j).card) + ∑ j ∈ Cemp_cols, 2 * (N0 j).card = ∑ _j ∈ Cemp_cols, 3 := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            have := hN0_card_le1 j; omega
          rw [← mul_sum, sum_const, smul_eq_mul, mul_comm Cemp_cols.card 3] at hadd
          change ∑ j ∈ Cemp_cols, (3 - 2 * (N0 j).card) + 2 * eemp = 3 * Cemp_cols.card at hadd
          omega
        have h21_sum : ∑ j ∈ C21_cols, ((U5 ∩ inF j).card - cap j) = 2 * C21_cols.card - 2 * e21 := by
          have hterm : ∀ j ∈ C21_cols, (U5 ∩ inF j).card - cap j = 2 - 2 * (N0 j).card := fun j hj => by
            obtain ⟨t, ht, hct⟩ := (mem_filter.mp hj).2
            have hcap1 : cap j = 1 := by simp only [cap]; rw [if_pos ⟨t, ht, hct⟩]
            have hinF_eq' := (hinF_eq j).2.1 t ht hct
            have hinter : U5 ∩ inF j = inF j := inter_eq_right.mpr (filter_subset _ _)
            rw [hinter, hinF_eq', hcap1]
            have hsub : (N0 j).biUnion id ⊆ U5 \ (t ∩ U5) := fun v hv =>
              mem_sdiff.mpr ⟨hN0_bi_sub j hv, fun h => disjoint_left.mp (hN0_bi_disj_t j t (hT21_sub ht) hct) hv (mem_inter.mp h).1⟩
            have hsd1 := card_sdiff_add_card_eq_card hsub
            have hsd2 := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := t) (s₂ := U5))
            rw [(hT21_card_2 t ht).1, hU5_card] at hsd2
            rw [hN0_bi_card j] at hsd1
            have hle1 := hN0_card_le1 j; omega
          rw [sum_congr rfl hterm]
          have hadd : ∑ j ∈ C21_cols, (2 - 2 * (N0 j).card) + ∑ j ∈ C21_cols, 2 * (N0 j).card = ∑ _j ∈ C21_cols, 2 := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            have := hN0_card_le1 j; omega
          rw [← mul_sum, sum_const, smul_eq_mul, mul_comm C21_cols.card 2] at hadd
          change ∑ j ∈ C21_cols, (2 - 2 * (N0 j).card) + 2 * e21 = 2 * C21_cols.card at hadd
          omega
        have hdef_sum : ∑ u ∈ U5, defect u + (U5.filter fun u => b_deg u = 4).card = 3 * T30.card + 2 * T21.card + 1 := by
          have hterm : ∀ u ∈ U5, defect u + (if b_deg u = 4 then 1 else 0) = a_deg u + b_deg u + (if u = x then 1 else 0) := fun u hu => by
            have hdv := hdef_val u hu; split_ifs at hdv ⊢ <;> omega
          have hsum := sum_congr rfl hterm
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hsum_aU, hsum_bU] at hsum
          have hb4s : ∑ u ∈ U5, (if b_deg u = 4 then 1 else 0) = (U5.filter fun u => b_deg u = 4).card := by
            rw [sum_boole, Nat.cast_id]
          have hxs : ∑ u ∈ U5, (if u = x then 1 else 0) = 1 := by simp [hxU]
          rw [hb4s, hxs] at hsum; exact hsum
        rw [hemp_sum, h21_sum, hC21_card]
        by_cases hb4 : (U5.filter fun u => b_deg u = 4).card = 0
        · have he30_le_B : 2 * e30 ≤ T21.card := by
            by_cases hA0 : T30.card = 0; omega
            by_cases hA2 : T30.card = 2; rw [he30_zero_of_A2 hA2]; omega
            have hA1 : T30.card = 1 := by omega
            by_cases he0 : e30 = 0; omega
            have he1 : e30 = 1 := by omega
            have := he30_B_ge2 hA1 he1; omega
          have heemp_le : 2 * eemp ≤ 3 * Cemp_cols.card := by
            have hle : eemp ≤ Cemp_cols.card := by
              calc eemp = ∑ j ∈ Cemp_cols, (N0 j).card := rfl
                _ ≤ ∑ _j ∈ Cemp_cols, 1 := sum_le_sum fun j _ => hN0_card_le1 j
                _ = Cemp_cols.card := by simp
            omega
          have he21_le : 2 * e21 ≤ 2 * T21.card := by
            have hle : e21 ≤ T21.card := by
              calc e21 = ∑ j ∈ C21_cols, (N0 j).card := rfl
                _ ≤ ∑ _j ∈ C21_cols, 1 := sum_le_sum fun j _ => hN0_card_le1 j
                _ = C21_cols.card := by simp
                _ = T21.card := hC21_card
            omega
          omega
        · obtain ⟨u4, hu4⟩ := card_pos.mp (Nat.pos_of_ne_zero hb4)
          obtain ⟨hA0, hB4⟩ := hb4_no_T30 u4 (mem_filter.mp hu4).1 (mem_filter.mp hu4).2
          have heemp_le : eemp ≤ Cemp_cols.card := by
            calc eemp = ∑ j ∈ Cemp_cols, (N0 j).card := rfl
              _ ≤ ∑ _j ∈ Cemp_cols, 1 := sum_le_sum fun j _ => hN0_card_le1 j
              _ = Cemp_cols.card := by simp
          have he21_le : e21 ≤ T21.card := by
            calc e21 = ∑ j ∈ C21_cols, (N0 j).card := rfl
              _ ≤ ∑ _j ∈ C21_cols, 1 := sum_le_sum fun j _ => hN0_card_le1 j
              _ = C21_cols.card := by simp
              _ = T21.card := hC21_card
          omega
      by_cases hS4 : S.card = 4
      · -- |S| = 4: R = U5 \ S = {r}! Use our 6-line algebraic identity!
        have hR1 : (U5 \ S).card = 1 := by have := card_sdiff_add_card_eq_card hSU; rw [hS4, hU5_card] at this; omega
        obtain ⟨r, hr_eq⟩ := card_eq_one.mp hR1
        have hrU : r ∈ U5 := (mem_sdiff.mp (hr_eq ▸ mem_singleton_self r)).1
        have hrnS : r ∉ S := (mem_sdiff.mp (hr_eq ▸ mem_singleton_self r)).2
        have hSeq : S = U5.erase r := by
          ext u; simp only [mem_erase]
          constructor
          · intro huS; exact ⟨fun h => hrnS (h ▸ huS), hSU huS⟩
          · rintro ⟨hur, huU⟩; by_contra hunS
            exact hur (mem_singleton.mp (hr_eq ▸ mem_sdiff.mpr ⟨huU, hunS⟩))
        -- For empty j: exc = 2 if n0=0, else (1 if r ∈ N0 j else 0) = 2 - 2*(N0 j).card + [r ∈ (N0 j).biUnion id]
        let x_emp_r : ℕ := ∑ j ∈ Cemp_cols, if r ∈ (N0 j).biUnion id then 1 else 0
        let x_21_r : ℕ := ∑ j ∈ C21_cols, if (N0 j).card = 1 ∧ (∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t) then 1 else 0
        have hemp_sum : ∑ j ∈ Cemp_cols, ((S ∩ inF j).card - cap j) + 2 * eemp = 2 * Cemp_cols.card + x_emp_r := by
          have hterm : ∀ j ∈ Cemp_cols, ((S ∩ inF j).card - cap j) + 2 * (N0 j).card =
              2 + (if r ∈ (N0 j).biUnion id then 1 else 0) := fun j hj => by
            have hcap2 : cap j = 2 := by simp only [cap]; rw [if_neg (mem_filter.mp hj).2.2]
            have hinF_eq' := (hinF_eq j).2.2 (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
            rw [hcap2, hinF_eq']
            have hle1 := hN0_card_le1 j
            by_cases hn0 : (N0 j).card = 0
            · have hbi0 : (N0 j).biUnion id = ∅ := by rw [card_eq_zero.mp hn0, biUnion_empty]
              rw [hbi0, sdiff_empty, inter_eq_left.mpr hSU, hS4, hn0]; simp
            · have hn1 : (N0 j).card = 1 := by omega
              have hbi2 : ((N0 j).biUnion id).card = 2 := by rw [hN0_bi_card j, hn1]
              have heq : S ∩ (U5 \ (N0 j).biUnion id) = S \ (N0 j).biUnion id := by
                ext u; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSU h1, h2⟩⟩
              rw [heq]
              by_cases hrin : r ∈ (N0 j).biUnion id
              · rw [if_pos hrin]
                have hi1 : (S ∩ (N0 j).biUnion id).card = 1 := by
                  have h1 : (N0 j).biUnion id \ S = {r} := by
                    ext u; simp only [mem_sdiff, mem_singleton]
                    constructor
                    · intro ⟨hu1, hu2⟩; exact mem_singleton.mp (hr_eq ▸ mem_sdiff.mpr ⟨hN0_bi_sub j hu1, hu2⟩)
                    · rintro rfl; exact ⟨hrin, hrnS⟩
                  have hsd := card_sdiff_add_card_inter ((N0 j).biUnion id) S
                  rw [h1, card_singleton, hbi2, inter_comm] at hsd; omega
                have hsd := card_sdiff_add_card_inter S ((N0 j).biUnion id)
                rw [hS4, hi1] at hsd; omega
              · rw [if_neg hrin]
                have hsubS : (N0 j).biUnion id ⊆ S := fun u hu => by
                  rw [hSeq]; exact mem_erase.mpr ⟨fun h => hrin (h ▸ hu), hN0_bi_sub j hu⟩
                have hsd := card_sdiff_add_card_eq_card hsubS
                rw [hbi2, hS4] at hsd; omega
          have h := sum_congr rfl hterm
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm Cemp_cols.card 2] at h
          exact h
        -- For T21 j: exc = 0 if n0=1; if n0=0: exc = 1 + [r ∈ t]
        -- So sum_{C21} exc + e21 + x_21_r = T21.card + b_deg r!
        have h21_sum : ∑ j ∈ C21_cols, ((S ∩ inF j).card - cap j) + e21 + x_21_r = T21.card + b_deg r := by
          have hterm : ∀ j ∈ C21_cols, ((S ∩ inF j).card - cap j) + (N0 j).card +
              (if (N0 j).card = 1 ∧ (∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t) then 1 else 0) =
              1 + (if ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t then 1 else 0) := fun j hj => by
            obtain ⟨t, ht, hct⟩ := (mem_filter.mp hj).2
            have hcap1 : cap j = 1 := by simp only [cap]; rw [if_pos ⟨t, ht, hct⟩]
            have hle1 := hN0_card_le1 j
            have hiff : (∃ t', ∃ ht' : t' ∈ T21, c ⟨t', (mem_sdiff.mp (hT21_sub ht')).1⟩ = j ∧ r ∈ t') ↔ r ∈ t := by
              constructor
              · rintro ⟨t', ht', hct', hrt'⟩
                have := hc_TF_inj t' (hT21_sub ht') t (hT21_sub ht) (hct'.trans hct.symm)
                exact this ▸ hrt'
              · intro hrt; exact ⟨t, ht, hct, hrt⟩
            by_cases hn1 : (N0 j).card = 1
            · rw [hexc_21_n1 j ⟨t, ht, hct⟩ hn1, hn1]
              by_cases hrt : r ∈ t
              · rw [if_pos ⟨rfl, hiff.mpr hrt⟩, if_pos (hiff.mpr hrt)]
              · rw [if_neg (fun h => hrt (hiff.mp h.2)), if_neg (fun h => hrt (hiff.mp h))]
            · have hn0 : (N0 j).card = 0 := by omega
              have hbi0 : (N0 j).biUnion id = ∅ := by rw [card_eq_zero.mp hn0, biUnion_empty]
              rw [(hinF_eq j).2.1 t ht hct, hbi0, sdiff_empty, hcap1, hn0, if_neg (by omega)]
              have heq : S ∩ (U5 \ (t ∩ U5)) = S \ (t ∩ U5) := by
                ext u; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSU h1, h2⟩⟩
              rw [heq]
              by_cases hrt : r ∈ t
              · rw [if_pos (hiff.mpr hrt)]
                have hi1 : (S ∩ (t ∩ U5)).card = 1 := by
                  have h1 : (t ∩ U5) \ S = {r} := by
                    ext u; simp only [mem_sdiff, mem_inter, mem_singleton]
                    constructor
                    · intro ⟨⟨_, huU⟩, hunS⟩; exact mem_singleton.mp (hr_eq ▸ mem_sdiff.mpr ⟨huU, hunS⟩)
                    · rintro rfl; exact ⟨⟨hrt, hrU⟩, hrnS⟩
                  have hsd := card_sdiff_add_card_inter (t ∩ U5) S
                  rw [h1, card_singleton, (hT21_card_2 t ht).1, inter_comm] at hsd; omega
                have hsd := card_sdiff_add_card_inter S (t ∩ U5)
                rw [hS4, hi1] at hsd; omega
              · rw [if_neg (fun h => hrt (hiff.mp h))]
                have hsubS : t ∩ U5 ⊆ S := fun u hu => by
                  rw [hSeq]; exact mem_erase.mpr ⟨fun h => hrt (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩
                have hsd := card_sdiff_add_card_eq_card hsubS
                rw [(hT21_card_2 t ht).1, hS4] at hsd; omega
          have h := sum_congr rfl hterm
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hC21_card] at h
          have hbr : ∑ j ∈ C21_cols, (if ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t then 1 else 0) = b_deg r := by
            rw [sum_boole, Nat.cast_id]
            refine card_bij (fun j hj => (mem_filter.mp hj).2.choose) ?_ ?_ ?_
            · intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).2.choose_spec.1, (mem_filter.mp hj).2.choose_spec.2.2⟩
            · intro j1 hj1 j2 hj2 heq
              rw [← (mem_filter.mp hj1).2.choose_spec.2.1, ← (mem_filter.mp hj2).2.choose_spec.2.1]
              congr 1; exact Subtype.ext heq
            · intro t ht
              obtain ⟨ht21, hrt⟩ := mem_filter.mp ht
              have hjmem : c ⟨t, (mem_sdiff.mp (hT21_sub ht21)).1⟩ ∈ C21_cols.filter (fun j => ∃ t', ∃ ht' : t' ∈ T21, c ⟨t', (mem_sdiff.mp (hT21_sub ht')).1⟩ = j ∧ r ∈ t') :=
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨t, ht21, rfl⟩⟩, ⟨t, ht21, rfl, hrt⟩⟩
              refine ⟨_, hjmem, hc_TF_inj _ (hT21_sub (mem_filter.mp hjmem).2.choose_spec.1) t (hT21_sub ht21) (mem_filter.mp hjmem).2.choose_spec.2.1⟩
          rw [hbr] at h; exact h
        -- Bound x_emp_r + (e21 - x_21_r):
        -- 1. x_emp_r + x_30_r ≤ d GU5 r = 4 - 2*a_deg r - b_deg r
        let x_30_r : ℕ := ∑ j ∈ C30_cols, if r ∈ (N0 j).biUnion id then 1 else 0
        have hxr_le : x_emp_r + x_30_r ≤ d GU5 r := by
          have h1 : x_emp_r + x_30_r = ((Cemp_cols ∪ C30_cols).filter fun j => r ∈ (N0 j).biUnion id).card := by
            rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (hdisj_Cemp.mono_right subset_union_left))]
            simp only [x_emp_r, x_30_r, sum_boole, Nat.cast_id]
          rw [h1]
          refine card_le_card_of_injOn (fun j => if h : (N0 j).Nonempty then h.choose else ∅) ?_ ?_
          · intro j hj
            obtain ⟨e, hej, hre⟩ := mem_biUnion.mp (mem_filter.mp hj).2
            have hne : (N0 j).Nonempty := ⟨e, hej⟩
            have heq : hne.choose = e := card_le_one.mp (hN0_card_le1 j) _ hne.choose_spec _ hej
            simp only [mem_coe, dif_pos hne, heq]
            exact mem_filter.mpr ⟨hN0_used ▸ mem_biUnion.mpr ⟨j, mem_univ j, hej⟩, hre⟩
          · intro j1 hj1 j2 hj2 heq
            obtain ⟨e1, he1, _⟩ := mem_biUnion.mp (mem_filter.mp hj1).2
            obtain ⟨e2, he2, _⟩ := mem_biUnion.mp (mem_filter.mp hj2).2
            have hne1 : (N0 j1).Nonempty := ⟨e1, he1⟩
            have hne2 : (N0 j2).Nonempty := ⟨e2, he2⟩
            dsimp only at heq; rw [dif_pos hne1, dif_pos hne2] at heq
            by_contra hj12
            exact disjoint_left.mp (hN0_compat.disj j1 j2 hj12) hne1.choose_spec (heq ▸ hne2.choose_spec)
        -- 2. e21 - x_21_r ≤ T21.card - b_deg r (since every color counted in e21 - x_21_r has r ∉ t)
        have he21_diff : e21 - x_21_r ≤ T21.card - b_deg r := by
          have hsum_le : e21 ≤ x_21_r + (C21_cols.filter fun j => ¬ ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t).card := by
            have h1 : (C21_cols.filter fun j => ¬ ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t).card =
                ∑ j ∈ C21_cols, if ¬ ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t then 1 else 0 := by
              rw [sum_boole, Nat.cast_id]
            rw [h1]; dsimp only [e21, x_21_r]; rw [← sum_add_distrib]
            exact sum_le_sum fun j _ => by
              have hle := hN0_card_le1 j
              by_cases h2 : ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t
              · rw [if_neg (not_not.mpr h2)]
                by_cases h1 : (N0 j).card = 1
                · rw [if_pos ⟨h1, h2⟩]; omega
                · rw [if_neg (fun h => h1 h.1)]; omega
              · rw [if_pos h2, if_neg (fun h => h2 h.2)]; omega
          have hpart := card_filter_add_card_filter_not (s := C21_cols) (fun j => ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t)
          have hbr : (C21_cols.filter fun j => ∃ t, ∃ ht : t ∈ T21, c ⟨t, (mem_sdiff.mp (hT21_sub ht)).1⟩ = j ∧ r ∈ t).card = b_deg r := by
            refine card_bij (fun j hj => (mem_filter.mp hj).2.choose) ?_ ?_ ?_
            · intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).2.choose_spec.1, (mem_filter.mp hj).2.choose_spec.2.2⟩
            · intro j1 hj1 j2 hj2 heq
              rw [← (mem_filter.mp hj1).2.choose_spec.2.1, ← (mem_filter.mp hj2).2.choose_spec.2.1]
              congr 1; exact Subtype.ext heq
            · intro t ht
              obtain ⟨ht21, hrt⟩ := mem_filter.mp ht
              have hjmem : c ⟨t, (mem_sdiff.mp (hT21_sub ht21)).1⟩ ∈ C21_cols.filter (fun j => ∃ t', ∃ ht' : t' ∈ T21, c ⟨t', (mem_sdiff.mp (hT21_sub ht')).1⟩ = j ∧ r ∈ t') :=
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨t, ht21, rfl⟩⟩, ⟨t, ht21, rfl, hrt⟩⟩
              refine ⟨_, hjmem, hc_TF_inj _ (hT21_sub (mem_filter.mp hjmem).2.choose_spec.1) t (hT21_sub ht21) (mem_filter.mp hjmem).2.choose_spec.2.1⟩
          rw [hbr, hC21_card] at hpart; omega
        -- 3. Also if T30.card = 1 and e30 = 1 and a_deg r = 0, then x_30_r = 1!
        have hx30_of_a0 : T30.card = 1 → e30 = 1 → a_deg r = 0 → x_30_r = 1 := fun hA1 he1 ha0 => by
          obtain ⟨t3, ht3_eq⟩ := card_eq_one.mp hA1
          have ht3 : t3 ∈ T30 := ht3_eq ▸ mem_singleton_self t3
          have hr_nt3 : r ∉ t3 := fun h => by have : 1 ≤ a_deg r := card_pos.mpr ⟨t3, mem_filter.mpr ⟨ht3, h⟩⟩; omega
          have hC30_eq : C30_cols = {c ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩} := by
            ext j; simp only [C30_cols, mem_filter, mem_univ, true_and, mem_singleton, is30]
            constructor
            · rintro ⟨t, ht, rfl⟩; congr 1; exact Subtype.ext (mem_singleton.mp (ht3_eq ▸ ht))
            · rintro rfl; exact ⟨t3, ht3, rfl⟩
          dsimp only [e30] at he1; rw [hC30_eq, sum_singleton] at he1
          obtain ⟨e, he_eq⟩ := card_eq_one.mp he1
          have he_mem : e ∈ N0 (c ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩) := he_eq ▸ mem_singleton_self e
          have heG : e ∈ GU5 := hN0_used ▸ mem_biUnion.mpr ⟨_, mem_univ _, he_mem⟩
          have hdisj := hN0_compat.avoid ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩ e he_mem
          have he_sub : e ⊆ U5 \ t3 := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp heG).2 hv, fun h => disjoint_left.mp hdisj h hv⟩
          have he_eq_sdiff : e = U5 \ t3 := eq_of_subset_of_card_le he_sub (by
            have hsd := card_sdiff_add_card_eq_card (hT30_card_3 t3 ht3).1
            rw [(hT30_card_3 t3 ht3).2, hU5_card] at hsd
            rw [(mem_filter.mp (mem_filter.mp heG).1).2]; omega)
          have hrin : r ∈ (N0 (c ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩)).biUnion id :=
            mem_biUnion.mpr ⟨e, he_mem, he_eq_sdiff ▸ mem_sdiff.mpr ⟨hrU, hr_nt3⟩⟩
          simp only [x_30_r, hC30_eq, sum_singleton, if_pos hrin]
        -- 4. Compute ∑ u ∈ S, defect u via ∑ u ∈ U5, defect u - defect r!
        have hdef_sumU : ∑ u ∈ U5, defect u + (U5.filter fun u => b_deg u = 4).card = 3 * T30.card + 2 * T21.card + 1 := by
          have hterm : ∀ u ∈ U5, defect u + (if b_deg u = 4 then 1 else 0) = a_deg u + b_deg u + (if u = x then 1 else 0) := fun u hu => by
            have hdv := hdef_val u hu; split_ifs at hdv ⊢ <;> omega
          have hsum := sum_congr rfl hterm
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hsum_aU, hsum_bU] at hsum
          have hb4s : ∑ u ∈ U5, (if b_deg u = 4 then 1 else 0) = (U5.filter fun u => b_deg u = 4).card := by
            rw [sum_boole, Nat.cast_id]
          have hxs : ∑ u ∈ U5, (if u = x then 1 else 0) = 1 := by simp [hxU]
          rw [hb4s, hxs] at hsum; exact hsum
        have hdef_S : ∑ u ∈ S, defect u + defect r = ∑ u ∈ U5, defect u := by
          rw [hSeq, add_comm, add_sum_erase _ _ hrU]
        have hdef_r := hdef_val r hrU
        have hgr := hdeg_GU5 r hrU
        have hx21_le_e21 : x_21_r ≤ e21 := sum_le_sum fun j _ => by split_ifs <;> omega
        have hbr_le_B : b_deg r ≤ T21.card := card_le_card (filter_subset (fun t : Blk => r ∈ t) T21)
        have hfull_r := Packing.full hT r
        have hdr := hd_split r hrU
        -- Combine everything with omega (clear_value keeps omega instant)!
        by_cases hA0 : T30.card = 0
        · have har0 : a_deg r = 0 := by
            have := card_le_card (filter_subset (fun t : Blk => r ∈ t) T30); change a_deg r ≤ T30.card at this; omega
          clear_value eemp e21 e30 x_emp_r x_21_r x_30_r
          split_ifs at hdef_r <;> omega
        by_cases hA2 : T30.card = 2
        · have he30_0 := he30_zero_of_A2 hA2
          have hb4_0 : (U5.filter fun u => b_deg u = 4).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
            have := (hb4_no_T30 u (mem_filter.mp hu).1 (mem_filter.mp hu).2).1; omega)
          have hbr_ne4 : b_deg r ≠ 4 := fun h => by have := (hb4_no_T30 r hrU h).1; omega
          clear_value eemp e21 e30 x_emp_r x_21_r x_30_r
          split_ifs at hdef_r <;> omega
        · have hA1 : T30.card = 1 := by omega
          have hb4_0 : (U5.filter fun u => b_deg u = 4).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
            have := (hb4_no_T30 u (mem_filter.mp hu).1 (mem_filter.mp hu).2).1; omega)
          have hbr_ne4 : b_deg r ≠ 4 := fun h => by have := (hb4_no_T30 r hrU h).1; omega
          by_cases he0 : e30 = 0
          · clear_value eemp e21 e30 x_emp_r x_21_r x_30_r
            split_ifs at hdef_r <;> omega
          · have he1 : e30 = 1 := by omega
            by_cases har0 : a_deg r = 0
            · have hx30_1 := hx30_of_a0 hA1 he1 har0
              clear_value eemp e21 e30 x_emp_r x_21_r x_30_r
              split_ifs at hdef_r <;> omega
            · clear_value eemp e21 e30 x_emp_r x_21_r x_30_r
              split_ifs at hdef_r <;> omega
      · -- |S| = 3: R = U5 \ S has size 2! Use our exact closed-form bound (max = -1)!
        have hS3 : S.card = 3 := by omega
        let R := U5 \ S
        have hR2 : R.card = 2 := by have := card_sdiff_add_card_eq_card hSU; rw [hS3, hU5_card] at this; change R.card + 3 = 5 at this; omega
        -- Empty colors: exc = 1 if n0=0 OR (n0=1 and N0 j = {R}); else 0!
        let e_R_emp : ℕ := ∑ j ∈ Cemp_cols, if (N0 j).biUnion id = R then 1 else 0
        have he_R_emp_le : e_R_emp ≤ if R ∈ GU5 then 1 else 0 := by
          by_cases hRG : R ∈ GU5
          · rw [if_pos hRG]
            have h1 : e_R_emp = (Cemp_cols.filter fun j => (N0 j).biUnion id = R).card := by
              dsimp only [e_R_emp]; rw [sum_boole, Nat.cast_id]
            rw [h1]; refine card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
            have hbi1 := (mem_filter.mp hj1).2; have hbi2 := (mem_filter.mp hj2).2
            have hn1 : (N0 j1).card = 1 := by have := hN0_bi_card j1; rw [hbi1, hR2] at this; omega
            have hn2 : (N0 j2).card = 1 := by have := hN0_bi_card j2; rw [hbi2, hR2] at this; omega
            obtain ⟨e1, he1⟩ := card_eq_one.mp hn1
            obtain ⟨e2, he2⟩ := card_eq_one.mp hn2
            rw [he1, Finset.singleton_biUnion, id_eq] at hbi1
            rw [he2, Finset.singleton_biUnion, id_eq] at hbi2
            by_contra hj12
            exact disjoint_left.mp (hN0_compat.disj j1 j2 hj12) (he1 ▸ mem_singleton_self e1) (he2 ▸ (hbi1.trans hbi2.symm) ▸ mem_singleton_self e2)
          · rw [if_neg hRG]
            have hz : ∀ j ∈ Cemp_cols, (if (N0 j).biUnion id = R then 1 else 0) = 0 := fun j _ => if_neg fun hbi => by
              have hn1 : (N0 j).card = 1 := by have := hN0_bi_card j; rw [hbi, hR2] at this; omega
              obtain ⟨e, heq⟩ := card_eq_one.mp hn1
              rw [heq, Finset.singleton_biUnion, id_eq] at hbi
              exact hRG (hbi ▸ hN0_used ▸ mem_biUnion.mpr ⟨j, mem_univ j, heq ▸ mem_singleton_self e⟩)
            dsimp only [e_R_emp]; rw [sum_congr rfl hz, sum_const_zero]
        have hemp_sum : ∑ j ∈ Cemp_cols, ((S ∩ inF j).card - cap j) + eemp = Cemp_cols.card + e_R_emp := by
          have hterm : ∀ j ∈ Cemp_cols, ((S ∩ inF j).card - cap j) + (N0 j).card = 1 + (if (N0 j).biUnion id = R then 1 else 0) := fun j hj => by
            have hcap2 : cap j = 2 := by simp only [cap]; rw [if_neg (mem_filter.mp hj).2.2]
            have hinF_eq' := (hinF_eq j).2.2 (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
            rw [hcap2, hinF_eq']
            have hle1 := hN0_card_le1 j
            by_cases hn0 : (N0 j).card = 0
            · have hbi0 : (N0 j).biUnion id = ∅ := by rw [card_eq_zero.mp hn0, biUnion_empty]
              have hne : (N0 j).biUnion id ≠ R := fun h => by rw [hbi0] at h; rw [← h] at hR2; simp at hR2
              rw [if_neg hne, hbi0, sdiff_empty, inter_eq_left.mpr hSU, hS3, hn0]
            · have hn1 : (N0 j).card = 1 := by omega
              have hbi2 : ((N0 j).biUnion id).card = 2 := by rw [hN0_bi_card j, hn1]
              have heq : S ∩ (U5 \ (N0 j).biUnion id) = S \ (N0 j).biUnion id := by
                ext u; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSU h1, h2⟩⟩
              rw [heq, hn1]
              by_cases hbiR : (N0 j).biUnion id = R
              · rw [if_pos hbiR]
                have hdisj : Disjoint S R := disjoint_sdiff
                rw [hbiR, sdiff_eq_left.mpr hdisj, hS3]
              · rw [if_neg hbiR]
                have hne : (S ∩ (N0 j).biUnion id).Nonempty := by
                  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
                  have hsubR : (N0 j).biUnion id ⊆ R := fun v hv =>
                    mem_sdiff.mpr ⟨hN0_bi_sub j hv, fun hvS => by
                      have : v ∈ S ∩ (N0 j).biUnion id := mem_inter.mpr ⟨hvS, hv⟩
                      rw [hemp] at this; exact notMem_empty v this⟩
                  exact hbiR (eq_of_subset_of_card_le hsubR (by rw [hbi2, hR2]))
                have hpos := card_pos.mpr hne
                have hsd := card_sdiff_add_card_inter S ((N0 j).biUnion id)
                rw [hS3] at hsd; omega
          have h := sum_congr rfl hterm
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h; exact h
        -- T21 colors: for j ∈ C21_cols with triple t:
        --   exc = 0 if (N0 j).card = 1, else 2 - (S ∩ t).card = (R ∩ t).card!
        -- Therefore: exc + (N0 j).card ≤ (R ∩ t).card + (if t ∩ U5 ⊆ S then 1 else 0)!
        let B_S : ℕ := (T21.filter fun t => t ∩ U5 ⊆ S).card
        let B_R : ℕ := (T21.filter fun t => t ∩ U5 = R).card
        let B_1 : ℕ := (T21.filter fun t => (t ∩ S).card = 1).card
        have h21_bound : ∑ j ∈ C21_cols, ((S ∩ inF j).card - cap j) + e21 ≤ B_S + B_1 + 2 * B_R := by
          have hterm : ∀ j ∈ C21_cols, ((S ∩ inF j).card - cap j) + (N0 j).card ≤
              ∑ t ∈ T21.attach, if c ⟨t.1, (mem_sdiff.mp (hT21_sub t.2)).1⟩ = j then
                (if t.1 ∩ U5 ⊆ S then 1 else 0) + (if (t.1 ∩ S).card = 1 then 1 else 0) + (if t.1 ∩ U5 = R then 2 else 0) else 0 := by
            intro j hj
            obtain ⟨t, ht, hct⟩ := (mem_filter.mp hj).2
            have hrhs : (∑ t' ∈ T21.attach, if c ⟨t'.1, (mem_sdiff.mp (hT21_sub t'.2)).1⟩ = j then
                (if t'.1 ∩ U5 ⊆ S then 1 else 0) + (if (t'.1 ∩ S).card = 1 then 1 else 0) + (if t'.1 ∩ U5 = R then 2 else 0) else 0) =
                (if t ∩ U5 ⊆ S then 1 else 0) + (if (t ∩ S).card = 1 then 1 else 0) + (if t ∩ U5 = R then 2 else 0) := by
              rw [sum_eq_single ⟨t, ht⟩]
              · rw [if_pos hct]
              · intro t' _ hne; rw [if_neg fun h => hne (Subtype.ext (hc_TF_inj t'.1 (hT21_sub t'.2) t (hT21_sub ht) (h.trans hct.symm)))]
              · intro h; exact absurd (mem_attach _ _) h
            rw [hrhs]
            have hcap1 : cap j = 1 := by simp only [cap]; rw [if_pos ⟨t, ht, hct⟩]
            have hle1 := hN0_card_le1 j
            have hpart : (t ∩ S).card + (t ∩ R).card = 2 := by
              have h1 : t ∩ S = (t ∩ U5) ∩ S := by ext v; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hSU h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
              have h2 : t ∩ R = (t ∩ U5) \ S := by ext v; simp only [mem_inter, mem_sdiff, R]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
              rw [h1, h2, add_comm, card_sdiff_add_card_inter, (hT21_card_2 t ht).1]
            have hiff0 : t ∩ U5 ⊆ S ↔ (t ∩ S).card = 2 := by
              constructor
              · intro hsub; have h1 : t ∩ U5 ⊆ t ∩ S := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, hsub hv⟩
                have := card_le_card h1; rw [(hT21_card_2 t ht).1] at this; omega
              · intro h2; have hsub : t ∩ S ⊆ t ∩ U5 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, hSU (mem_inter.mp hv).2⟩
                have heq := eq_of_subset_of_card_le hsub (by rw [(hT21_card_2 t ht).1, h2])
                rw [← heq]; exact inter_subset_right
            have hiff2 : t ∩ U5 = R ↔ (t ∩ S).card = 0 := by
              constructor
              · intro heq; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro v hv
                have : v ∈ R := heq ▸ mem_inter.mpr ⟨(mem_inter.mp hv).1, hSU (mem_inter.mp hv).2⟩
                exact (mem_sdiff.mp this).2 (mem_inter.mp hv).2
              · intro h0
                have hsub : t ∩ U5 ⊆ R := fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hvS => by
                  have : 0 < (t ∩ S).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hvS⟩⟩; omega⟩
                exact eq_of_subset_of_card_le hsub (by rw [(hT21_card_2 t ht).1, hR2])
            by_cases hn1 : (N0 j).card = 1
            · rw [hexc_21_n1 j ⟨t, ht, hct⟩ hn1, hn1]
              by_cases hc2 : (t ∩ S).card = 2
              · rw [if_pos (hiff0.mpr hc2)]; omega
              by_cases hc1 : (t ∩ S).card = 1
              · rw [if_pos hc1]; omega
              · have hc0 : (t ∩ S).card = 0 := by omega
                rw [if_pos (hiff2.mpr hc0)]; omega
            · have hn0 : (N0 j).card = 0 := by omega
              have hbi0 : (N0 j).biUnion id = ∅ := by rw [card_eq_zero.mp hn0, biUnion_empty]
              rw [(hinF_eq j).2.1 t ht hct, hbi0, sdiff_empty, hcap1, hn0]
              have heq : S ∩ (U5 \ (t ∩ U5)) = S \ (t ∩ S) := by
                ext v; simp only [mem_inter, mem_sdiff]
                exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, fun ⟨h3, _⟩ => h2 ⟨h3, hSU h1⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, hSU h1, fun ⟨h3, _⟩ => h2 ⟨h3, h1⟩⟩⟩
              rw [heq]
              have hsd := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := t) (s₂ := S))
              rw [hS3] at hsd
              by_cases hc2 : (t ∩ S).card = 2
              · rw [if_pos (hiff0.mpr hc2)]; omega
              by_cases hc1 : (t ∩ S).card = 1
              · rw [if_pos hc1]; omega
              · have hc0 : (t ∩ S).card = 0 := by omega
                rw [if_pos (hiff2.mpr hc0)]; omega
          have hsum := sum_le_sum hterm
          rw [sum_add_distrib, sum_comm] at hsum
          have hrhs_eq : (∑ t ∈ T21.attach, ∑ j ∈ C21_cols, if c ⟨t.1, (mem_sdiff.mp (hT21_sub t.2)).1⟩ = j then
              (if t.1 ∩ U5 ⊆ S then 1 else 0) + (if (t.1 ∩ S).card = 1 then 1 else 0) + (if t.1 ∩ U5 = R then 2 else 0) else 0) =
              B_S + B_1 + 2 * B_R := by
            have hinner : ∀ t ∈ T21.attach, (∑ j ∈ C21_cols, if c ⟨t.1, (mem_sdiff.mp (hT21_sub t.2)).1⟩ = j then
                (if t.1 ∩ U5 ⊆ S then 1 else 0) + (if (t.1 ∩ S).card = 1 then 1 else 0) + (if t.1 ∩ U5 = R then 2 else 0) else 0) =
                (if t.1 ∩ U5 ⊆ S then 1 else 0) + (if (t.1 ∩ S).card = 1 then 1 else 0) + (if t.1 ∩ U5 = R then 2 else 0) := fun t _ => by
              rw [sum_ite_eq C21_cols (c ⟨t.1, (mem_sdiff.mp (hT21_sub t.2)).1⟩)]
              rw [if_pos (mem_filter.mpr ⟨mem_univ _, ⟨t.1, t.2, rfl⟩⟩)]
            rw [sum_congr rfl hinner, sum_attach T21 (fun t => (if t ∩ U5 ⊆ S then 1 else 0) + (if (t ∩ S).card = 1 then 1 else 0) + (if t ∩ U5 = R then 2 else 0)),
                sum_add_distrib, sum_add_distrib]
            have h1 : ∑ t ∈ T21, (if t ∩ U5 ⊆ S then 1 else 0) = B_S := by rw [sum_boole, Nat.cast_id]
            have h2 : ∑ t ∈ T21, (if (t ∩ S).card = 1 then 1 else 0) = B_1 := by rw [sum_boole, Nat.cast_id]
            have h3 : ∑ t ∈ T21, (if t ∩ U5 = R then 2 else 0) = 2 * B_R := by
              have : ∀ t ∈ T21, (if t ∩ U5 = R then 2 else 0) = 2 * (if t ∩ U5 = R then 1 else 0) := fun _ _ => by split_ifs <;> rfl
              rw [sum_congr rfl this, ← mul_sum, sum_boole, Nat.cast_id]
            rw [h1, h2, h3]
          rw [hrhs_eq] at hsum; exact hsum
        -- Express ∑ u ∈ S, b_deg u = 2 * B_S + B_1!
        have hsum_bS : ∑ u ∈ S, b_deg u = 2 * B_S + B_1 := by
          have h1 : ∑ u ∈ S, b_deg u = ∑ t ∈ T21, (t ∩ S).card := by
            have hl : ∑ u ∈ S, b_deg u = ∑ u ∈ S, ∑ t ∈ T21, if u ∈ t then 1 else 0 :=
              sum_congr rfl fun u _ => by rw [sum_boole, Nat.cast_id]
            rw [hl, sum_comm]
            refine sum_congr rfl fun t _ => ?_
            rw [sum_boole, Nat.cast_id]; congr 1; ext u; simp [mem_filter, mem_inter, and_comm]
          rw [h1]
          have hterm : ∀ t ∈ T21, (t ∩ S).card = 2 * (if t ∩ U5 ⊆ S then 1 else 0) + (if (t ∩ S).card = 1 then 1 else 0) := fun t ht => by
            have hle2 : (t ∩ S).card ≤ 2 := by
              have hsub : t ∩ S ⊆ t ∩ U5 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, hSU (mem_inter.mp hv).2⟩
              exact (card_le_card hsub).trans (hT21_card_2 t ht).1.le
            have hiff0 : t ∩ U5 ⊆ S ↔ (t ∩ S).card = 2 := by
              constructor
              · intro hsub; have h1 : t ∩ U5 ⊆ t ∩ S := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, hsub hv⟩
                have := card_le_card h1; rw [(hT21_card_2 t ht).1] at this; omega
              · intro h2; have hsub : t ∩ S ⊆ t ∩ U5 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, hSU (mem_inter.mp hv).2⟩
                have heq := eq_of_subset_of_card_le hsub (by rw [(hT21_card_2 t ht).1, h2])
                rw [← heq]; exact inter_subset_right
            by_cases hc2 : (t ∩ S).card = 2
            · rw [if_pos (hiff0.mpr hc2), if_neg (by omega)]; omega
            by_cases hc1 : (t ∩ S).card = 1
            · rw [if_neg (fun h => hc2 (hiff0.mp h)), if_pos hc1]; omega
            · rw [if_neg (fun h => hc2 (hiff0.mp h)), if_neg hc1]; omega
          rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
        -- Also B_R ≤ 1, and B_R = 1 → R ∉ GU5!
        have hBR_le1 : B_R ≤ 1 := card_le_one.mpr fun t1 ht1 t2 ht2 => by
          by_contra h12
          have hsub : R ⊆ t1 ∩ t2 := by
            intro v hv
            have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2
            exact mem_inter.mpr ⟨(mem_inter.mp (h1.symm ▸ hv)).1, (mem_inter.mp (h2.symm ▸ hv)).1⟩
          have h2 := card_le_card hsub; rw [hR2] at h2
          have := Packing.linear hT t1 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht1).1)).1
            t2 (mem_sdiff.mp (hT21_sub (mem_filter.mp ht2).1)).1 h12
          omega
        have hBR_nG : B_R = 1 → R ∉ GU5 := fun h1 hRG => by
          obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < B_R)
          obtain ⟨r1, r2, hr12, hr_eq⟩ := card_eq_two.mp hR2
          have htR := (mem_filter.mp ht).2
          have hnt := (hmem_GU5 r1 (sdiff_subset (by rw [hr_eq]; simp : r1 ∈ R)) r2 (sdiff_subset (by rw [hr_eq]; simp : r2 ∈ R)) hr12).mp (hr_eq ▸ hRG)
          exact hnt.2 t (mem_filter.mp ht).1 ⟨(mem_inter.mp (htR.symm ▸ hr_eq ▸ by simp : r1 ∈ t ∩ U5)).1,
            (mem_inter.mp (htR.symm ▸ hr_eq ▸ by simp : r2 ∈ t ∩ U5)).1⟩
        -- Express ∑ u ∈ S, a_deg u = ∑ t ∈ T30, (t ∩ S).card ≥ T30.card!
        have hsum_aS : ∑ u ∈ S, a_deg u = ∑ t ∈ T30, (t ∩ S).card := by
          have hl : ∑ u ∈ S, a_deg u = ∑ u ∈ S, ∑ t ∈ T30, if u ∈ t then 1 else 0 :=
            sum_congr rfl fun u _ => by rw [sum_boole, Nat.cast_id]
          rw [hl, sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_boole, Nat.cast_id]; congr 1; ext u; simp [mem_filter, mem_inter, and_comm]
        have haS_term : ∀ t ∈ T30, 1 ≤ (t ∩ S).card := fun t ht => by
          have h1 : t \ S ⊆ R := fun v hv => mem_sdiff.mpr ⟨(hT30_card_3 t ht).1 (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
          have h2 := card_le_card h1
          have hsd := card_sdiff_add_card_inter t S
          rw [(hT30_card_3 t ht).2] at hsd; omega
        -- Crucial: if t ∈ T30 has (t ∩ S).card = 1, then R ⊆ t, so B_R = 0 AND R ∉ GU5!
        have haS_1_noR : ∀ t ∈ T30, (t ∩ S).card = 1 → B_R = 0 ∧ R ∉ GU5 := fun t ht h1 => by
          have hsub : t \ S ⊆ R := fun v hv => mem_sdiff.mpr ⟨(hT30_card_3 t ht).1 (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
          have hsd := card_sdiff_add_card_inter t S
          rw [(hT30_card_3 t ht).2, h1] at hsd
          have heq : t \ S = R := eq_of_subset_of_card_le hsub (by rw [hR2]; omega)
          have hRt : R ⊆ t := heq ▸ sdiff_subset
          obtain ⟨r1, r2, hr12, hr_eq⟩ := card_eq_two.mp hR2
          refine ⟨card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun s hs => ?_), fun hRG => ?_⟩
          · have hsub2 : R ⊆ s ∩ t := subset_inter ((mem_filter.mp hs).2 ▸ inter_subset_left) hRt
            have h2 := card_le_card hsub2; rw [hR2] at h2
            have hne : s ≠ t := fun h => disjoint_left.mp hT30_T21_disj (h ▸ ht) (mem_filter.mp hs).1
            have := Packing.linear hT s (mem_sdiff.mp (hT21_sub (mem_filter.mp hs).1)).1 t (mem_sdiff.mp (hT30_sub ht)).1 hne
            omega
          · have hnt := (hmem_GU5 r1 (sdiff_subset (by rw [hr_eq]; simp : r1 ∈ R)) r2 (sdiff_subset (by rw [hr_eq]; simp : r2 ∈ R)) hr12).mp (hr_eq ▸ hRG)
            exact hnt.1 t ht ⟨hRt (hr_eq ▸ by simp), hRt (hr_eq ▸ by simp)⟩
        -- Also if T30.card = 1 and e30 = 1 and R = U5 \ t3, then e_R_emp = 0 (since R is in C30_cols, not Cemp_cols!)
        have he30_emp_R : T30.card = 1 → e30 = 1 → e_R_emp = 1 → (∑ u ∈ S, a_deg u) ≤ 2 := by
          intro hA1 he1 heR1
          by_contra h3; push Not at h3
          obtain ⟨t3, ht3_eq⟩ := card_eq_one.mp hA1
          have ht3 : t3 ∈ T30 := ht3_eq ▸ mem_singleton_self t3
          rw [hsum_aS, ht3_eq, sum_singleton] at h3
          have hsub : t3 ⊆ S := by
            have hle := card_le_card (inter_subset_left (s₁ := t3) (s₂ := S))
            have heq := eq_of_subset_of_card_le (inter_subset_left (s₁ := t3) (s₂ := S)) (by rw [(hT30_card_3 t3 ht3).2]; omega)
            rw [← heq]; exact inter_subset_right
          have hReq : R = U5 \ t3 := eq_of_subset_of_card_le (sdiff_subset_sdiff Subset.rfl hsub) (by
            have hsd := card_sdiff_add_card_eq_card (hT30_card_3 t3 ht3).1
            rw [(hT30_card_3 t3 ht3).2, hU5_card] at hsd; rw [hR2]; omega)
          -- Then N0 of C30_cols uses edge R, AND N0 of some j ∈ Cemp_cols uses edge R, contradicting hN0_compat.disj!
          have hC30_eq : C30_cols = {c ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩} := by
            ext j; simp only [C30_cols, mem_filter, mem_univ, true_and, mem_singleton, is30]
            constructor
            · rintro ⟨t, ht, rfl⟩; congr 1; exact Subtype.ext (mem_singleton.mp (ht3_eq ▸ ht))
            · rintro rfl; exact ⟨t3, ht3, rfl⟩
          dsimp only [e30] at he1; rw [hC30_eq, sum_singleton] at he1
          obtain ⟨e1, he1_eq⟩ := card_eq_one.mp he1
          have he1_mem : e1 ∈ N0 (c ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩) := he1_eq ▸ mem_singleton_self e1
          have he1G : e1 ∈ GU5 := hN0_used ▸ mem_biUnion.mpr ⟨_, mem_univ _, he1_mem⟩
          have hdisj := hN0_compat.avoid ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩ e1 he1_mem
          have he1_R : e1 = R := by
            rw [hReq]; refine eq_of_subset_of_card_le (fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp he1G).2 hv, fun h => disjoint_left.mp hdisj h hv⟩) ?_
            have hsd := card_sdiff_add_card_eq_card (hT30_card_3 t3 ht3).1
            rw [(hT30_card_3 t3 ht3).2, hU5_card] at hsd
            rw [(mem_filter.mp (mem_filter.mp he1G).1).2]; omega
          have hpos_emp : 0 < (Cemp_cols.filter fun j => (N0 j).biUnion id = R).card := by
            have : e_R_emp = (Cemp_cols.filter fun j => (N0 j).biUnion id = R).card := by dsimp only [e_R_emp]; rw [sum_boole, Nat.cast_id]
            omega
          obtain ⟨j2, hj2⟩ := card_pos.mp hpos_emp
          have hbi2 := (mem_filter.mp hj2).2
          have hn2 : (N0 j2).card = 1 := by have := hN0_bi_card j2; rw [hbi2, hR2] at this; omega
          obtain ⟨e2, he2_eq⟩ := card_eq_one.mp hn2
          rw [he2_eq, Finset.singleton_biUnion, id_eq] at hbi2
          have hj_ne : c ⟨t3, (mem_sdiff.mp (hT30_sub ht3)).1⟩ ≠ j2 := fun h =>
            (mem_filter.mp (mem_filter.mp hj2).1).2.1 (h ▸ ⟨t3, ht3, rfl⟩)
          exact disjoint_left.mp (hN0_compat.disj _ _ hj_ne) (he1_R ▸ he1_mem) (he2_eq ▸ hbi2.symm ▸ mem_singleton_self R)
        -- Express ∑ u ∈ S, defect u:
        have hdef_S_sum : ∑ u ∈ S, defect u + (S.filter fun u => b_deg u = 4).card =
            (∑ u ∈ S, a_deg u) + (2 * B_S + B_1) + (if x ∈ S then 1 else 0) := by
          have hterm : ∀ u ∈ S, defect u + (if b_deg u = 4 then 1 else 0) = a_deg u + b_deg u + (if u = x then 1 else 0) := fun u hu => by
            have hdv := hdef_val u (hSU hu); split_ifs at hdv ⊢ <;> omega
          have hsum := sum_congr rfl hterm
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hsum_bS] at hsum
          have hb4s : ∑ u ∈ S, (if b_deg u = 4 then 1 else 0) = (S.filter fun u => b_deg u = 4).card := by
            rw [sum_boole, Nat.cast_id]
          have hxs : ∑ u ∈ S, (if u = x then 1 else 0) = if x ∈ S then 1 else 0 := by
            by_cases hxS : x ∈ S <;> simp [hxS]
          rw [hb4s, hxs] at hsum; exact hsum
        have hb4_S_le1 : (S.filter fun u => b_deg u = 4).card ≤ 1 :=
          (card_le_card (filter_subset_filter _ hSU)).trans hb4_uniq
        -- Finish |S| = 3 by A ∈ {0, 1, 2}!
        by_cases hA0 : T30.card = 0
        · by_cases hBR1 : B_R = 1
          · have hnG := hBR_nG hBR1
            rw [if_neg hnG] at he_R_emp_le
            clear_value eemp e21 e30 e_R_emp B_S B_R B_1; omega
          · have hBR0 : B_R = 0 := by omega
            clear_value eemp e21 e30 e_R_emp B_S B_R B_1; split_ifs at he_R_emp_le <;> omega
        by_cases hA2 : T30.card = 2
        · have he30_0 := he30_zero_of_A2 hA2
          have hb4_0 : (S.filter fun u => b_deg u = 4).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
            have := (hb4_no_T30 u (hSU (mem_filter.mp hu).1) (mem_filter.mp hu).2).1; omega)
          have haS_ge2 : 2 ≤ ∑ u ∈ S, a_deg u := by
            rw [hsum_aS]
            calc 2 = ∑ _t ∈ T30, 1 := by simp [hA2]
              _ ≤ ∑ t ∈ T30, (t ∩ S).card := sum_le_sum haS_term
          by_cases hex1 : ∃ t ∈ T30, (t ∩ S).card = 1
          · obtain ⟨t, ht, h1⟩ := hex1
            obtain ⟨hBR0, hnG⟩ := haS_1_noR t ht h1
            rw [if_neg hnG] at he_R_emp_le
            clear_value eemp e21 e30 e_R_emp B_S B_R B_1; omega
          · push Not at hex1
            have haS_ge4 : 4 ≤ ∑ u ∈ S, a_deg u := by
              rw [hsum_aS]
              calc 4 = ∑ _t ∈ T30, 2 := by simp [hA2]
                _ ≤ ∑ t ∈ T30, (t ∩ S).card := sum_le_sum fun t ht => by have := haS_term t ht; have := hex1 t ht; omega
            by_cases hBR1 : B_R = 1
            · have hnG := hBR_nG hBR1; rw [if_neg hnG] at he_R_emp_le; clear_value eemp e21 e30 e_R_emp B_S B_R B_1; omega
            · clear_value eemp e21 e30 e_R_emp B_S B_R B_1; split_ifs at he_R_emp_le <;> omega
        · have hA1 : T30.card = 1 := by omega
          have hb4_0 : (S.filter fun u => b_deg u = 4).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => by
            have := (hb4_no_T30 u (hSU (mem_filter.mp hu).1) (mem_filter.mp hu).2).1; omega)
          obtain ⟨t3, ht3_eq⟩ := card_eq_one.mp hA1
          have ht3 : t3 ∈ T30 := ht3_eq ▸ mem_singleton_self t3
          have haS_eq : ∑ u ∈ S, a_deg u = (t3 ∩ S).card := by rw [hsum_aS, ht3_eq, sum_singleton]
          have ha1 := haS_term t3 ht3
          by_cases ht1 : (t3 ∩ S).card = 1
          · obtain ⟨hBR0, hnG⟩ := haS_1_noR t3 ht3 ht1
            rw [if_neg hnG] at he_R_emp_le; clear_value eemp e21 e30 e_R_emp B_S B_R B_1; omega
          by_cases ht2 : (t3 ∩ S).card = 2
          · by_cases hBR1 : B_R = 1
            · have hnG := hBR_nG hBR1; rw [if_neg hnG] at he_R_emp_le; clear_value eemp e21 e30 e_R_emp B_S B_R B_1; omega
            · clear_value eemp e21 e30 e_R_emp B_S B_R B_1; split_ifs at he_R_emp_le <;> omega
          · have ht3_ge3 : 3 ≤ (t3 ∩ S).card := by omega
            by_cases hBR1 : B_R = 1
            · have hnG := hBR_nG hBR1; rw [if_neg hnG] at he_R_emp_le; clear_value eemp e21 e30 e_R_emp B_S B_R B_1; omega
            · by_cases he1 : e30 = 1
              · by_cases heR1 : e_R_emp = 1
                · have := he30_emp_R hA1 he1 heR1; omega
                · have heR_le1 : e_R_emp ≤ 1 := by clear_value eemp e21 e30 e_R_emp B_S B_R B_1; split_ifs at he_R_emp_le <;> omega
                  omega
              · clear_value eemp e21 e30 e_R_emp B_S B_R B_1; split_ifs at he_R_emp_le <;> omega
    obtain ⟨C, hC1, hC2⟩ := hC_exists
    exact hfinish x hxU hx N0 hN0_compat hN0_used C
      (fun u hu j hj => (mem_filter.mp ((hC1 u hu).1 hj)).2)
      (fun u hu => (hC1 u hu).2)
      (fun j => hC2 j (mem_univ j))

end E19H4H3H4H2R1H4R1H2

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro T hT x y hyx hx hy _ hT12 ⟨F, hFT, hF7, hFint⟩
  exact E19H4H3H4H2R1H4R1H2.solve_fano7 hT hyx hx hy hT12 hFT hF7 hFint
