import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-! Three-high-point pentad closure: three-star Hall for <= 12 big blocks and exact classification for 13. -/

open private Space IsProper Colorable inc deg E2 L3
  IsLinSpace IsLinSpace.mk sum_inc_card_sub_one_eq_11 kempe_color_hits_partner_12 identities_12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private E19H1H2H4.Setup
  E19H1H2H4.Setup.size E19H1H2H4.Setup.linear E19H1H2H4.Setup.covers
  E19H1H2H4.Setup.upper E19H1H2H4.Setup.five_lower E19H1H2H4.Setup.lines_upper
  E19H1H2H4.Setup.support E19H1H2H4.Setup.five_upper E19H1H2H4.Setup.not_six E19H1H2H4.Colorable E19H1H2H4.L3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

open private E19HighPairs.Frame E19HighPairs.Frame.mk E19HighPairs.Frame.size
  E19HighPairs.Frame.linear E19HighPairs.Frame.cover E19HighPairs.Frame.upper
  E19HighPairs.Frame.pentad E19HighPairs.Frame.card_upper E19HighPairs.Frame.full
  E19HighPairs.MinCritical E19HighPairs.high E19HighPairs.degree
  E19HighPairs.pairDegree E19HighPairs.largeDegree E19HighPairs.Big
  E19HighPairs.Block E19HighPairs.volume
  E19HighPairs.pair_lower E19HighPairs.pentad_budget E19HighPairs.high_incidence
  E19HighPairs.sum_degree E19HighPairs.volume_upper E19HighPairs.degree_split E19HighPairs.degree_upper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1

namespace E19PentadThreeHigh

open Finset
open scoped Classical

open E19HighPairs (Frame)

private abbrev Block := E19HighPairs.Block
private abbrev volume := E19HighPairs.volume

private structure CriticalCore (L S : Space) : Prop where
  sub : S ⊆ L
  uncolorable : ¬ Colorable S
  erase_colorable : ∀ e ∈ S, Colorable (S.erase e)
  volume_le : volume S ≤ 85

private def neighbors (S : Space) (v : Fin 12) : Block :=
  univ.filter fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S

private lemma pair_mem_of_neighbor {S : Space} {v w : Fin 12} (hw : w ∈ neighbors S v) :
    w ≠ v ∧ ({v, w} : Block) ∈ S :=
  ⟨(mem_filter.mp hw).2.1, (mem_filter.mp (mem_filter.mp hw).2.2).1⟩

private lemma neighbors_card_eq_pairDegree (S : Space) (v : Fin 12) :
    (neighbors S v).card = E19HighPairs.pairDegree S v := by
  apply card_bij (fun w _ => ({v, w} : Block))
  · intro w hw
    obtain ⟨_, hne, he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨he, by simp⟩
  · intro w hw z hz heq
    have hne := (mem_filter.mp hw).2.1
    have hm : w ∈ ({v, z} : Block) := heq ▸ (by simp : w ∈ ({v, w} : Block))
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_left hne
  · intro e he
    obtain ⟨he2, hve⟩ := mem_filter.mp he
    obtain ⟨heS, hcard⟩ := mem_filter.mp he2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    simp only [mem_insert, mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact ⟨b, mem_filter.mpr ⟨mem_univ _, hab.symm, mem_filter.mpr ⟨heS, card_pair hab⟩⟩, rfl⟩
    · rw [pair_comm] at heS
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, hab, mem_filter.mpr ⟨heS, card_pair hab.symm⟩⟩, pair_comm _ _⟩

private def used (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  (inc M v).image c

private def free (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  univ \ used M c v

private lemma used_inj {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : Set.InjOn c (inc M x : Set Block) := by
  intro a ha b hb heq
  by_contra hne
  obtain ⟨haM, hxa⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM, hxb⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hne ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩ heq

private lemma card_used {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : (used M c x).card = deg M x :=
  card_image_of_injOn (used_inj hp x)

private lemma mem_used {M : Space} {c : Block → Fin 12} {x : Fin 12}
    {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ∈ used M c x :=
  mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, rfl⟩

private lemma free_spec {M : Space} {c : Block → Fin 12} {x i : Fin 12}
    (hi : i ∈ free M c x) {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ≠ i := by
  intro h
  exact (mem_sdiff.mp hi).2 (h ▸ mem_used hb hxb)


private lemma free_size {M : Space} {c : Block → Fin 12} (hp : IsProper M c) (x : Fin 12) :
    (free M c x).card + deg M x = 12 := by
  change (univ \ used M c x).card + deg M x = 12
  rw [← card_used hp, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

private lemma erase_degree {S : Space} {e : Block} (he : e ∈ S) {x : Fin 12} (hx : x ∈ e) :
    deg (S.erase e) x + 1 = deg S x := by
  have heq : inc (S.erase e) x = (inc S x).erase e := by
    ext b
    simp only [inc, mem_erase, mem_filter]
    tauto
  unfold deg
  rw [heq]
  exact card_erase_add_one (mem_filter.mpr ⟨he, hx⟩)

private lemma used_cover {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) :
    used (S.erase {x,y}) c x ∪ used (S.erase {x,y}) c y = univ := by
  let e : Block := {x,y}
  let M := S.erase e
  have he : e ∈ S := (pair_mem_of_neighbor hy).2
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert e M) f := by
    rw [show insert e M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  ext i
  simp only [mem_union,mem_univ,iff_true]
  by_contra! h
  have hx' : i ∈ free M c x := mem_sdiff.mpr ⟨mem_univ _,h.1⟩
  have hy' : i ∈ free M c y := mem_sdiff.mpr ⟨mem_univ _,h.2⟩
  exact (kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm
    (notMem_erase _ _) hn hp (fun _ => free_spec hx') (fun _ => free_spec hy')).1 rfl

private lemma one_shared {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    ∃ k : Fin 12, used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k} := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  have hh := card_union_add_card_inter (used M c x) (used M c y)
  rw [used_cover hc hy hp,card_univ,Fintype.card_fin,card_used hp,card_used hp] at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  change 12 + (used M c x ∩ used M c y).card = deg M x + deg M y at hh
  apply card_eq_one.mp
  change (used M c x ∩ used M c y).card = 1
  omega

private def support (M : Space) (c : Block → Fin 12) (i : Fin 12) : Block :=
  (M.filter fun b => c b = i).biUnion id

private lemma support_iff {M : Space} {c : Block → Fin 12} {z i : Fin 12} :
    z ∈ support M c i ↔ i ∈ used M c z := by
  simp only [support,mem_biUnion,mem_filter,id_eq,used,mem_image,inc]
  tauto

private lemma support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (i : Fin 12) : (support M c i).card = ∑ b ∈ M.filter (fun b => c b = i), b.card := by
  apply card_biUnion
  intro a ha b hb hab
  rw [Function.onFun,disjoint_left]
  intro z hza hzb
  obtain ⟨haM,hai⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM,hbi⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hab ⟨z,mem_inter.mpr ⟨hza,hzb⟩⟩ (hai.trans hbi.symm)

private lemma sum_support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c) :
    ∑ i : Fin 12, (support M c i).card = ∑ b ∈ M, b.card := by
  simp only [support_card hp]
  exact sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ _) _

private lemma frame_unique {L : Space} (h : Frame L) {a b : Block}
    (ha : a ∈ L) (hb : b ∈ L) {x z : Fin 12} (hxz : x ≠ z)
    (hxa : x ∈ a) (hza : z ∈ a) (hxb : x ∈ b) (hzb : z ∈ b) : a = b := by
  by_contra hn
  have hs : ({x,z} : Block) ⊆ a ∩ b := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨hxa,hxb⟩
    · obtain rfl := mem_singleton.mp hw
      exact mem_inter.mpr ⟨hza,hzb⟩
  have hc := card_le_card hs
  rw [card_pair hxz] at hc
  have hl := Frame.linear h a ha b hb hn
  omega

set_option maxHeartbeats 800000 in
/-- A color needs a distinct point for every block it hits through the
center, in addition to its point at the other endpoint. -/
theorem support_load {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (P : Space) (hP : P ⊆ inc (S.erase {x,y}) x)
    (hHit : ∀ b ∈ P, ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z) :
    P.card + 1 ≤ (support (S.erase {x,y}) c i).card := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hyU : y ∈ U := support_iff.mpr hi
  choose p hp hp' using hHit
  let f : Block → Fin 12 := fun b => if hb : b ∈ P then p b hb else x
  have hpt (b : Block) (hb : b ∈ P) :
      f b ∈ b.erase x ∧ f b ∈ U := by
    simpa only [f,dif_pos hb] using And.intro (hp b hb) (support_iff.mpr (hp' b hb))
  have hsub : P.image f ⊆ U.erase y := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb)
    obtain ⟨hzb,hzU⟩ := hpt b hb
    refine mem_erase.mpr ⟨fun heq => ?_,hzU⟩
    have he' : b = ({x,y} : Block) := frame_unique h
      (CriticalCore.sub hc (mem_of_mem_erase hbM)) (CriticalCore.sub hc he) hxy
      hxb (heq ▸ mem_of_mem_erase hzb) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _))
    exact (mem_erase.mp hbM).1 he'
  have hfi : Set.InjOn f (P : Set Block) := by
    intro b hb a ha hba
    have hb' := mem_coe.mp hb
    have ha' := mem_coe.mp ha
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb')
    obtain ⟨haM,hxa⟩ := mem_filter.mp (hP ha')
    have hzb := (hpt b hb').1
    have hza := (hpt a ha').1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase hbM))
      (CriticalCore.sub hc (mem_of_mem_erase haM)) (mem_erase.mp hzb).1.symm hxb
      (mem_of_mem_erase hzb) hxa (hba.symm ▸ mem_of_mem_erase hza)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hfi] at hcard
  have heq := card_erase_add_one hyU
  change P.card + 1 ≤ U.card
  omega


private lemma neighbor_rev {S : Space} {x y : Fin 12} (h : y ∈ neighbors S x) :
    x ∈ neighbors S y := by
  obtain ⟨_,hyx,he⟩ := mem_filter.mp h
  rw [pair_comm x y] at he
  exact mem_filter.mpr ⟨mem_univ _,hyx.symm,he⟩

private lemma hit {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hj : c b ∈ free (S.erase {x,y}) c y) :
    ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z := by
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert {x,y} (S.erase {x,y})) f := by
    rw [insert_erase (pair_mem_of_neighbor hy).2]
    exact CriticalCore.uncolorable hc
  obtain ⟨_,X,hXM,hcX,hxX,_,_,_,_,z,hzX,Z,hZM,hcZ,hzZ⟩ :=
    kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm (notMem_erase _ _) hn hp
      (fun _ => free_spec hi) (fun _ => free_spec hj)
  have hX : X = b := used_inj hp x
    (mem_coe.mpr (mem_filter.mpr ⟨hXM,hxX⟩))
    (mem_coe.mpr (mem_filter.mpr ⟨hb,hx⟩)) hcX
  exact ⟨z,hX ▸ hzX,hcZ ▸ mem_used hZM hzZ⟩

private lemma unique_shared {M : Space} {c : Block → Fin 12} {x y k : Fin 12}
    (hC : used M c x ∩ used M c y = {k}) {b : Block} (hb : b ∈ M)
    (hx : x ∈ b) (hn : c b ≠ k) : c b ∈ free M c y := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hy => ?_⟩
  exact hn (mem_singleton.mp (hC ▸ mem_inter.mpr ⟨mem_used hb hx,hy⟩))

private lemma mem_pair_other {x z w : Fin 12} (h : w ∈ ({x,z} : Block)) (hne : w ≠ x) :
    w = z := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)

private def Hits (M : Space) (c : Block → Fin 12) (x : Fin 12)
    (b : Block) (i : Fin 12) : Prop :=
  ∃ z ∈ b.erase x, i ∈ used M c z

private lemma hits_reverse {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hyb : y ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c y)
    (hj : c b ∈ free (S.erase {x,y}) c x) :
    Hits (S.erase {x,y}) c y b i := by
  rw [← pair_comm y x] at hp hb hi hj ⊢
  exact hit hc (neighbor_rev hy) hp hb hyb hi hj

private lemma update_proper {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X : Block} {i : Fin 12} (hi : ∀ z ∈ X, i ∈ free M c z) :
    IsProper M (fun b => if b = X then i else c b) := by
  classical
  have havoid (b : Block) (hb : b ∈ M) (h : (X ∩ b).Nonempty) : c b ≠ i := by
    obtain ⟨v,hv⟩ := h
    exact free_spec (hi v (mem_inter.mp hv).1) hb (mem_inter.mp hv).2
  intro a ha b hb hab hint
  change (if a = X then i else c a) ≠ (if b = X then i else c b)
  by_cases haX : a = X
  · rw [if_pos haX, if_neg (haX ▸ hab).symm]
    exact (havoid b hb (haX ▸ hint)).symm
  · by_cases hbX : b = X
    · rw [if_neg haX, if_pos hbX]
      rw [inter_comm, hbX] at hint
      exact havoid a ha hint
    · simpa only [if_neg haX, if_neg hbX] using hp a ha b hb hab hint

private lemma endpoint_separate {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b) : y ∉ b := by
  intro hyb
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  exact (mem_erase.mp hb).1 (frame_unique h
    (CriticalCore.sub hc (mem_of_mem_erase hb)) (CriticalCore.sub hc he) hxy
    hx hyb (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))

/- If the shared block at the first endpoint can take a missing color, the
other shared block meets every color missing at its endpoint. The old shared
color also covers the first block in addition to its new first-step targets. -/
set_option maxHeartbeats 1000000 in
private lemma deficit_transfer {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {k : Fin 12} {X Y : Block} (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) :
    (∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) ∧
      deg (S.erase {x,y}) x + X.card ≤ (support (S.erase {x,y}) c k).card := by
  classical
  let M := S.erase ({x,y} : Block)
  have hik : i ≠ k := fun hh => free_spec hi hxM hxX (hxk.trans hh.symm)
  have hnY : Y ≠ X := fun hh => endpoint_separate h hc hy hxM hxX (hh ▸ hyY)
  let f : Block → Fin 12 := fun b => if b = X then i else c b
  have hfX : f X = i := if_pos rfl
  have hfY : f Y = k := (if_neg hnY).trans hyk
  have hf : IsProper M f := update_proper hp (fun z hz => by
    by_cases hzx : z = x
    · exact hzx.symm ▸ hi
    · exact mem_sdiff.mpr ⟨mem_univ _,fun hh => hmiss ⟨z,mem_erase.mpr ⟨hzx,hz⟩,hh⟩⟩)
  have hkfree : k ∈ free M f x := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hused
    obtain ⟨b,hb,hbk⟩ := mem_image.mp hused
    by_cases hbX : b = X
    · exact hik (hfX.symm.trans (hbX ▸ hbk))
    · have hbc : c b = k := (if_neg hbX).symm.trans hbk
      exact hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
  have hjne (j : Fin 12) (hj : j ∈ free M c y) : j ≠ i ∧ j ≠ k := by
    refine ⟨fun hji => ?_, fun hjk => free_spec hj hyM hyY (hyk.trans hjk.symm)⟩
    rcases mem_union.mp (used_cover hc hy hp ▸ mem_univ i) with hu | hu
    · exact (mem_sdiff.mp hi).2 hu
    · exact (mem_sdiff.mp hj).2 (hji.symm ▸ hu)
  have hpres (z j : Fin 12) (hji : j ≠ i) (hjk : j ≠ k) :
      j ∈ used M f z ↔ j ∈ used M c z := by
    simp only [used,mem_image]
    constructor <;> rintro ⟨b,hb,hcol⟩ <;> refine ⟨b,hb,?_⟩
    · have hbX : b ≠ X := fun hh => hji ((hh ▸ hcol).symm.trans hfX)
      exact (if_neg hbX).symm.trans hcol
    · have hbX : b ≠ X := fun hh => hjk ((hh ▸ hcol).symm.trans hxk)
      exact (if_neg hbX).trans hcol
  constructor
  · intro j hj
    have hh := hjne j hj
    have hjf : j ∈ free M f y := mem_sdiff.mpr
      ⟨mem_univ _,fun hh' => (mem_sdiff.mp hj).2 ((hpres y j hh.1 hh.2).mp hh')⟩
    obtain ⟨z,hz,hu⟩ := hits_reverse hc hy hf hyM hyY hjf (hfY.symm ▸ hkfree)
    exact ⟨z,hz,(hpres z j hh.1 hh.2).mp hu⟩
  · let P := (inc M x).erase X
    have hhit (b : Block) (hb : b ∈ P) : Hits M f x b k := by
      obtain ⟨hbX,hb⟩ := mem_erase.mp hb
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hh => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hh.trans hxk.symm))
      have hbi : c b ≠ i := free_spec hi hbM hxb
      have hfree := unique_shared hk hbM hxb hbk
      have hfb : f b ∈ free M f y := by
        rw [show f b = c b from if_neg hbX]
        exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hfree).2
          ((hpres y (c b) hbi hbk).mp hh)⟩
      exact hit hc hy hf hbM hxb hkfree hfb
    have hload := support_load h hc hy (hfY ▸ mem_used (c := f) hyM hyY)
      P (erase_subset _ _) hhit
    have hPc : P.card + 1 = deg M x :=
      card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
    have hsub : support M f k ⊆ support M c k := by
      intro z hz
      obtain ⟨b,hb,hfbk⟩ := mem_image.mp (support_iff.mp hz)
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hfbk))
      exact support_iff.mpr (mem_image.mpr ⟨b,hb,(if_neg hbX).symm.trans hfbk⟩)
    have hXS : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    have hdis : Disjoint X (support M f k) := by
      rw [disjoint_left]
      intro z hz hs
      obtain ⟨b,hb,hbk⟩ := mem_image.mp (support_iff.mp hs)
      obtain ⟨hbM,hzb⟩ := mem_filter.mp hb
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hbk))
      exact hp b hbM X hxM hbX ⟨z,mem_inter.mpr ⟨hzb,hz⟩⟩
        ((if_neg hbX).symm.trans (hbk.trans hxk.symm))
    have hh := card_le_card (union_subset hXS hsub)
    rw [card_union_of_disjoint hdis] at hh
    change P.card + 1 ≤ (support M f k).card at hload
    change deg M x + X.card ≤ (support M c k).card
    omega

set_option maxHeartbeats 1200000 in
private lemma shared_volume {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    (extra : ℕ) (hext : extra ≤ 1)
    (hsatX : extra = 1 → ∀ i ∈ free (S.erase {x,y}) c x, Hits (S.erase {x,y}) c x X i)
    (hsatY : ∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) :
    let M := S.erase ({x,y} : Block)
    (free M c x).card * (deg M x + extra) +
      (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := free M c x
  let B := free M c y
  let K : Block := {k}
  let P := (inc M x).erase X
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hdx := erase_degree he (mem_insert_self x {y})
  have hdy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have hxsize := free_size hp x
  have hysize := free_size hp y
  have hxk' := hxk ▸ mem_used (c := c) hxM hxX
  have hyk' := hyk ▸ mem_used (c := c) hyM hyY
  have hcov := used_cover hc hy hp
  have hAB : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    rcases mem_union.mp (hcov.symm ▸ mem_univ i) with hx | hy
    · exact (mem_sdiff.mp hi).2 hx
    · exact (mem_sdiff.mp hj).2 hy
  have hABK : Disjoint (A ∪ B) K := disjoint_left.mpr fun i hab hik => by
    obtain rfl := mem_singleton.mp hik
    rcases mem_union.mp hab with hx | hy
    · exact (mem_sdiff.mp hx).2 hxk'
    · exact (mem_sdiff.mp hy).2 hyk'
  have hall : A ∪ B ∪ K = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hABK,card_union_of_disjoint hAB,
      show K.card = 1 from card_singleton _,card_univ,Fintype.card_fin]
    change A.card + deg M x = 12 at hxsize
    change B.card + deg M y = 12 at hysize
    change deg M x + 1 = deg S x at hdx
    change deg M y + 1 = deg S y at hdy
    omega
  have hA (i : Fin 12) (hi : i ∈ A) : deg M x + extra ≤ (support M c i).card := by
    have hiY := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
    have hh (b : Block) (hb : b ∈ inc M x) (hbX : b ≠ X) : Hits M c x b i := by
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hbc => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
      exact hit hc hy hp hbM hxb hi (unique_shared hk hbM hxb hbk)
    by_cases hzero : extra = 0
    · rw [hzero,add_zero]
      have hload := support_load h hc hy hiY P (erase_subset _ _) (fun b hb =>
        hh b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
      have hPc : P.card + 1 = deg M x := card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
      change P.card + 1 ≤ (support M c i).card at hload
      rwa [hPc] at hload
    · have hone : extra = 1 := by omega
      rw [hone]
      exact support_load h hc hy hiY (inc M x) (Subset.rfl) (fun b hb => by
        by_cases heq : b = X
        · exact heq ▸ hsatX hone i hi
        · exact hh b hb heq)
  have hB (i : Fin 12) (hi : i ∈ B) : deg M y + 1 ≤ (support M c i).card := by
    have hiX := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
    have hrev := neighbor_rev hy
    rw [← pair_comm y x] at hiX
    have hload := support_load h hc hrev hiX (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      obtain ⟨hbM,hyb⟩ := mem_filter.mp hb
      by_cases hbk : c b = k
      · have heq := used_inj hp y (mem_coe.mpr hb)
          (mem_coe.mpr (mem_filter.mpr ⟨hyM,hyY⟩)) (hbk.trans hyk.symm)
        exact heq ▸ hsatY i hi
      · exact hits_reverse hc hy hp hbM hyb hi (unique_shared
          (show used M c y ∩ used M c x = {k} by rwa [inter_comm]) hbM hyb hbk))
    rwa [pair_comm y x] at hload
  have hAs := sum_le_sum (s := A) (fun i hi => hA i hi)
  have hBs := sum_le_sum (s := B) (fun i hi => hB i hi)
  rw [sum_const,smul_eq_mul] at hAs hBs
  have hs := sum_support_card hp
  rw [← hall,sum_union hABK,sum_union hAB,show K = {k} from rfl,sum_singleton] at hs
  have hvol := add_sum_erase S (fun b => b.card) he
  rw [card_pair hxy] at hvol
  change 2 + ∑ b ∈ M, b.card = volume S at hvol
  change (∑ i ∈ A, (support M c i).card) + (∑ i ∈ B, (support M c i).card) +
    (support M c k).card = ∑ b ∈ M, b.card at hs
  change A.card * (deg M x + extra) + B.card * (deg M y + 1) + (support M c k).card + 2 ≤ _
  omega

set_option maxHeartbeats 1000000 in
private lemma deficit_impossible {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x)
    (hdeg : (deg S x = 8 ∧ deg S y = 7) ∨ (deg S x = 7 ∧ deg S y = 8))
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) : False := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨hsat,hload⟩ := deficit_transfer h hc hy hp hxM hyM hxX hyY hxk hyk hk hi hmiss
  have hsum : deg S x + deg S y = 15 := by rcases hdeg with hdeg | hdeg <;> omega
  have hvol := shared_volume h hc hy hsum hp hxM hyM hxX hyY hxk hyk hk 0 (by decide)
    (by omega) hsat
  have he := (pair_mem_of_neighbor hy).2
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have hX := Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 0) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  change deg M x + X.card ≤ (support M c k).card at hload
  rcases hdeg with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h1 : (free M c x).card = 5 := by omega
    have h2 : (free M c y).card = 6 := by omega
    rw [h1,h2] at hvol
    omega
  · have h1 : (free M c x).card = 6 := by omega
    have h2 : (free M c y).card = 5 := by omega
    rw [h1,h2] at hvol
    omega

set_option maxHeartbeats 1100000 in
theorem no_eight_seven {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx : deg S x = 8) (hy7 : deg S y = 7) :
    False := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc e he
  obtain ⟨k,hk⟩ := one_shared hc hy (by omega : deg S x + deg S y = 15) hp
  have hkm : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self k
  obtain ⟨hkx,hky⟩ := mem_inter.mp hkm
  obtain ⟨X,hX,hxk⟩ := mem_image.mp hkx
  obtain ⟨Y,hY,hyk⟩ := mem_image.mp hky
  obtain ⟨hxM,hxX⟩ := mem_filter.mp hX
  obtain ⟨hyM,hyY⟩ := mem_filter.mp hY
  have hsatX (i : Fin 12) (hi : i ∈ free M c x) : Hits M c x X i := by
    by_contra hf
    exact deficit_impossible h hc hy (Or.inl ⟨hx,hy7⟩) hp hxM hyM hxX hyY hxk hyk hk hi hf
  have hsatY (i : Fin 12) (hi : i ∈ free M c y) : Hits M c y Y i := by
    by_contra hf
    have hrev := neighbor_rev hy
    refine deficit_impossible h hc hrev (Or.inr ⟨hy7,hx⟩) (by rwa [pair_comm y x])
      (by rwa [pair_comm y x]) (by rwa [pair_comm y x]) hyY hxX hyk hxk ?_ (i := i) ?_ ?_
    · rw [pair_comm y x, inter_comm]
      exact hk
    · rwa [pair_comm y x]
    · rwa [pair_comm y x]
  have hvol := shared_volume h hc hy (by omega : deg S x + deg S y = 15)
    hp hxM hyM hxX hyY hxk hyk hk 1 (by decide) (fun _ => hsatX) hsatY
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have h1 : (free M c x).card = 5 := by omega
  have h2 : (free M c y).card = 6 := by omega
  have h3 : 2 ≤ (support M c k).card := by
    have hs : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    exact (Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))).trans (card_le_card hs)
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 1) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  rw [h1,h2] at hvol
  omega


/-- A color with minimum support meets each required block at exactly one point
away from the first endpoint. -/
private lemma no_double_hit {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (hh : ∀ b ∈ inc (S.erase {x,y}) x, Hits (S.erase {x,y}) c x b i)
    (hcard : (support (S.erase {x,y}) c i).card = deg (S.erase {x,y}) x + 1)
    {b : Block} (hb : b ∈ inc (S.erase {x,y}) x)
    {z w : Fin 12} (hz : z ∈ b.erase x) (hw : w ∈ b.erase x)
    (hzi : i ∈ used (S.erase {x,y}) c z) (hwi : i ∈ used (S.erase {x,y}) c w) : z = w := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  let I := inc M x
  by_contra hne
  have hpt (a : Block) (ha : a ∈ I) : ∃ v ∈ a.erase x, v ∈ U ∧ v ≠ w := by
    by_cases hab : a = b
    · exact ⟨z,hab.symm ▸ hz,support_iff.mpr hzi,hne⟩
    · obtain ⟨v,hv,hvi⟩ := hh a ha
      refine ⟨v,hv,support_iff.mpr hvi,fun hvw => ?_⟩
      have ha' := mem_filter.mp ha
      have hb' := mem_filter.mp hb
      exact hab (frame_unique h (CriticalCore.sub hc (mem_of_mem_erase ha'.1))
        (CriticalCore.sub hc (mem_of_mem_erase hb'.1)) (mem_erase.mp hv).1.symm
        ha'.2 (mem_of_mem_erase hv) hb'.2 (hvw.symm ▸ mem_of_mem_erase hw))
  choose f hf hf' using hpt
  let g : Block → Fin 12 := fun a => if ha : a ∈ I then f a ha else x
  have hg (a : Block) (ha : a ∈ I) : g a ∈ a.erase x ∧ g a ∈ U ∧ g a ≠ w := by
    simpa only [g,dif_pos ha] using And.intro (hf a ha) (hf' a ha)
  have hfi : Set.InjOn g (I : Set Block) := by
    intro a ha b hb hab
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have hga := (hg a (mem_coe.mp ha)).1
    have hgb := (hg b (mem_coe.mp hb)).1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase ha'.1))
      (CriticalCore.sub hc (mem_of_mem_erase hb'.1)) (mem_erase.mp hga).1.symm
      ha'.2 (mem_of_mem_erase hga) hb'.2 (hab.symm ▸ mem_of_mem_erase hgb)
  have hwy : w ≠ y := fun heq => endpoint_separate h hc hy (mem_filter.mp hb).1
    (mem_filter.mp hb).2 (heq ▸ mem_of_mem_erase hw)
  have hsub : I.image g ⊆ (U.erase y).erase w := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨hga,hgu,hgw⟩ := hg a ha
    have ha' := mem_filter.mp ha
    exact mem_erase.mpr ⟨hgw,mem_erase.mpr ⟨fun heq =>
      endpoint_separate h hc hy ha'.1 ha'.2 (heq ▸ mem_of_mem_erase hga),hgu⟩⟩
  have hle := card_le_card hsub
  rw [card_image_of_injOn hfi,card_erase_of_mem
    (mem_erase.mpr ⟨hwy,support_iff.mpr hwi⟩),card_erase_of_mem (support_iff.mpr hi)] at hle
  change deg M x ≤ U.card - 1 - 1 at hle
  change U.card = deg M x + 1 at hcard
  have hi0 : 0 < deg M x := card_pos.mpr ⟨b,hb⟩
  omega

private lemma pair_swap {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X Y : Block} (_hX : X ∈ M) (_hY : Y ∈ M) (hXY : X ≠ Y)
    (hcolor : c X ≠ c Y)
    (hAX : ∀ b ∈ M, c b = c Y → (X ∩ b).Nonempty → b = Y)
    (hBY : ∀ b ∈ M, c b = c X → (Y ∩ b).Nonempty → b = X) :
    IsProper M (fun b => if b = X then c Y else if b = Y then c X else c b) := by
  classical
  intro a ha b hb hab hint
  change (if a = X then c Y else if a = Y then c X else c a) ≠
    (if b = X then c Y else if b = Y then c X else c b)
  by_cases haX : a = X
  · subst a
    rw [if_pos rfl,if_neg hab.symm]
    by_cases hbY : b = Y
    · rwa [if_pos hbY, ne_comm]
    · rw [if_neg hbY]
      exact fun heq => hbY (hAX b hb heq.symm hint)
  · by_cases haY : a = Y
    · subst a
      rw [if_neg hXY.symm,if_pos rfl]
      by_cases hbX : b = X
      · rwa [if_pos hbX]
      · rw [if_neg hbX,if_neg hab.symm]
        exact fun heq => hbX (hBY b hb heq.symm hint)
    · rw [if_neg haX,if_neg haY]
      by_cases hbX : b = X
      · subst b
        rw [if_pos rfl]
        exact fun heq => haY (hAX a ha heq (inter_comm a X ▸ hint))
      · by_cases hbY : b = Y
        · subst b
          rw [if_neg hXY.symm,if_pos rfl]
          exact fun heq => haX (hBY a ha heq (inter_comm a Y ▸ hint))
        · rw [if_neg hbX,if_neg hbY]
          exact hp a ha b hb hab hint

private lemma support_swap {M : Space} {c : Block → Fin 12} {X Y : Block}
    (hX : X ∈ M) (hY : Y ∈ M) (hXY : X ≠ Y) (hcolor : c X ≠ c Y)
    (hp : IsProper M c)
    (hf : IsProper M (fun b => if b = X then c Y else if b = Y then c X else c b)) :
    (support M (fun b => if b = X then c Y else if b = Y then c X else c b) (c X)).card +
      X.card = (support M c (c X)).card + Y.card := by
  classical
  let T := (M.filter fun b => c b = c X).erase X
  let f : Block → Fin 12 := fun b => if b = X then c Y else if b = Y then c X else c b
  have hfib : M.filter (fun b => f b = c X) = insert Y T := by
    ext b
    by_cases hbX : b = X
    · subst b
      simp [f,T,hXY,hcolor.symm]
    · by_cases hbY : b = Y
      · subst b
        simp [f,hY,hXY.symm]
      · simp [f,T,hbX,hbY]
  have hcold : M.filter (fun b => c b = c X) = insert X T :=
    (insert_erase (mem_filter.mpr ⟨hX,rfl⟩ : X ∈ M.filter (fun b => c b = c X))).symm
  change (support M f (c X)).card + X.card = _
  rw [support_card hp, support_card (show IsProper M f from hf), hcold, hfib,
    sum_insert (show X ∉ T from notMem_erase _ _),
    sum_insert (show Y ∉ T from fun hn => hcolor ((mem_filter.mp (mem_of_mem_erase hn)).2.symm))]
  omega

private lemma tight_palettes {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    let M := S.erase ({x,y} : Block)
    let A := used M c y
    let B := used M c x
    A ∪ B = univ ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 7 ∧
      A = free M c x ∧ B = free M c y := by
  let M := S.erase ({x,y} : Block)
  let A := used M c y
  let B := used M c x
  have hcov : A ∪ B = univ := by rw [union_comm]; exact used_cover hc hy hp
  have he := (pair_mem_of_neighbor hy).2
  have ha : A.card = 5 := by
    have hd := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
    change deg M y + 1 = _ at hd
    rw [show A.card = deg M y from card_used hp y]
    omega
  have hb : B.card = 7 := by
    have hd := erase_degree he (mem_insert_self x {y})
    change deg M x + 1 = _ at hd
    rw [show B.card = deg M x from card_used hp x]
    omega
  have hdis : Disjoint A B := by
    have h := card_union_add_card_inter A B
    rw [hcov, card_univ,Fintype.card_fin,ha,hb] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨hcov,hdis,ha,hb,?_,?_⟩
  · ext j
    change j ∈ A ↔ j ∈ univ \ B
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h => fun hj => disjoint_left.mp hdis h hj,
      fun h => (mem_union.mp (hcov.symm ▸ mem_univ j)).resolve_right h⟩
  · ext j
    change j ∈ B ↔ j ∈ univ \ A
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h => fun hj => disjoint_left.mp hdis hj h,
      fun h => (mem_union.mp (hcov.symm ▸ mem_univ j)).resolve_left h⟩

private lemma tight_hits {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c)
    (ha : used (S.erase {x,y}) c y = free (S.erase {x,y}) c x)
    (hb : used (S.erase {x,y}) c x = free (S.erase {x,y}) c y) :
    (∀ i ∈ used (S.erase {x,y}) c y, ∀ b ∈ inc (S.erase {x,y}) x, Hits (S.erase {x,y}) c x b i) ∧
    (∀ i ∈ used (S.erase {x,y}) c x, ∀ b ∈ inc (S.erase {x,y}) y, Hits (S.erase {x,y}) c y b i) := by
  constructor
  · intro i hi b h
    exact hit hc hy hp (mem_filter.mp h).1 (mem_filter.mp h).2
      (ha ▸ hi) (hb ▸ mem_used (mem_filter.mp h).1 (mem_filter.mp h).2)
  · intro i hi b h
    exact hits_reverse hc hy hp (mem_filter.mp h).1 (mem_filter.mp h).2
      (hb ▸ hi) (ha ▸ mem_used (mem_filter.mp h).1 (mem_filter.mp h).2)

private lemma tight_loads {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    (∀ i ∈ used (S.erase {x,y}) c y, 8 ≤ (support (S.erase {x,y}) c i).card) ∧
    (∀ i ∈ used (S.erase {x,y}) c x, 6 ≤ (support (S.erase {x,y}) c i).card) := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨_,_,ha,hb,heqa,heqb⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hha,hhb⟩ := tight_hits hc hy hp heqa heqb
  have hdx : deg M x + 1 = 8 := by rw [← card_used hp x, hb]
  have hdy : deg M y + 1 = 6 := by rw [← card_used hp y, ha]
  constructor
  · intro i hi
    have hl := support_load h hc hy hi (inc M x) (Subset.rfl) (hha i hi)
    exact hdx ▸ hl
  · intro i hi
    have hrev := neighbor_rev hy
    have hi' : i ∈ used (S.erase {y,x}) c x := by rwa [pair_comm y x]
    have hl := support_load h hc hrev hi' (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      exact hhb i hi b hb)
    rw [pair_comm y x] at hl
    exact hdy ▸ hl

/- Two minimum-support colors that meet on their endpoint blocks can exchange
colors on those blocks. The new support bound requires a size difference of two. -/
set_option maxHeartbeats 850000 in
private lemma tight_meeting {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) {X Y : Block}
    (hx : X ∈ inc (S.erase {x,y}) x) (hy' : Y ∈ inc (S.erase {x,y}) y)
    (hint : (X ∩ Y).Nonempty)
    (hXmass : (support (S.erase {x,y}) c (c X)).card = 6)
    (hYmass : (support (S.erase {x,y}) c (c Y)).card = 8) :
    X.card + 2 ≤ Y.card := by
  classical
  let M := S.erase ({x,y} : Block)
  obtain ⟨_,hd,ha,hb,heqa,heqb⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hha,hhb⟩ := tight_hits hc hy hp heqa heqb
  have hdx : deg M x + 1 = 8 := by rw [← card_used hp x, hb]
  have hdy : deg M y + 1 = 6 := by rw [← card_used hp y, ha]
  obtain ⟨hXM,hxX⟩ := mem_filter.mp hx
  obtain ⟨hYM,hyY⟩ := mem_filter.mp hy'
  have hyX := endpoint_separate h hc hy hXM hxX
  have hxY : x ∉ Y := endpoint_separate h hc (neighbor_rev hy)
    (by rwa [pair_comm y x]) hyY
  have hXY : X ≠ Y := fun he => hxY (he ▸ hxX)
  have hcX := mem_used (c := c) hXM hxX
  have hcY := mem_used (c := c) hYM hyY
  have hdif : c X ≠ c Y := fun he => disjoint_left.mp hd hcY (he ▸ hcX)
  obtain ⟨z,hz⟩ := hint
  obtain ⟨hzX,hzY⟩ := mem_inter.mp hz
  have hAX (b : Block) (hb : b ∈ M) (hbc : c b = c Y) (hm : (X ∩ b).Nonempty) : b = Y := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hwX,hwb⟩ := mem_inter.mp hw
    have hwx : w ≠ x := fun he =>
      free_spec (heqa ▸ hcY) hb (he ▸ hwb) hbc
    have hwz := no_double_hit h hc hy hcY (hha _ hcY) (by rw [hYmass]; exact hdx.symm)
      hx (mem_erase.mpr ⟨hwx,hwX⟩) (mem_erase.mpr ⟨fun he => hxY (he ▸ hzY),hzX⟩)
      (hbc ▸ mem_used hb hwb) (mem_used hYM hzY)
    by_contra hn
    exact hp b hb Y hYM hn ⟨z,mem_inter.mpr ⟨hwz ▸ hwb,hzY⟩⟩ hbc
  have hBY (b : Block) (hb : b ∈ M) (hbc : c b = c X) (hm : (Y ∩ b).Nonempty) : b = X := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hwY,hwb⟩ := mem_inter.mp hw
    have hwy : w ≠ y := fun he => free_spec (heqb ▸ hcX) hb (he ▸ hwb) hbc
    have hrev := neighbor_rev hy
    have hrevM : S.erase ({y,x} : Block) = M := by rw [pair_comm y x]
    have hwz := no_double_hit (c := c) (i := c X) h hc hrev
      (hrevM.symm ▸ hcX) (hrevM.symm ▸ hhb _ hcX)
      (by rw [hrevM,hXmass]; exact hdy.symm)
      (hrevM.symm ▸ hy') (mem_erase.mpr ⟨hwy,hwY⟩)
      (mem_erase.mpr ⟨fun he => hyX (he ▸ hzX),hzY⟩)
      (hrevM.symm ▸ (hbc ▸ mem_used hb hwb)) (hrevM.symm ▸ mem_used hXM hzX)
    by_contra hn
    exact hp b hb X hXM hn ⟨z,mem_inter.mpr ⟨hwz ▸ hwb,hzX⟩⟩ hbc
  let f : Block → Fin 12 := fun b => if b = X then c Y else if b = Y then c X else c b
  have hf : IsProper M f := pair_swap hp hXM hYM hXY hdif hAX hBY
  have hfY : f Y = c X := by simp [f,hXY.symm]
  have hfload := (tight_loads h hc hy hx8 hy6 hf).1 (c X) (hfY ▸ mem_used (c := f) hYM hyY)
  have hmass := support_swap hXM hYM hXY hdif hp hf
  change (support M f (c X)).card + X.card = (support M c (c X)).card + Y.card at hmass
  change 8 ≤ (support M f (c X)).card at hfload
  change (support M c (c X)).card = 6 at hXmass
  omega

set_option maxHeartbeats 900000 in
private lemma tight_excess {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    let M := S.erase ({x,y} : Block)
    let A := used M c y
    let D := univ.filter fun i => (if i ∈ A then 8 else 6) < (support M c i).card
    84 + D.card ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := used M c y
  let B := used M c x
  let base : Fin 12 → ℕ := fun i => if i ∈ A then 8 else 6
  let D : Block := univ.filter fun i => base i < (support M c i).card
  obtain ⟨hcovers,hdis,ha,hb,_,_⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hla,hlb⟩ := tight_loads h hc hy hx8 hy6 hp
  have hbase : ∑ i : Fin 12, base i = 82 := by
    rw [← hcovers,sum_union hdis]
    have h1 : ∑ i ∈ A, base i = 8 * A.card := by
      calc
        _ = ∑ _i ∈ A, 8 := sum_congr rfl fun i hi => if_pos hi
        _ = _ := by simp [Nat.mul_comm]
    have h2 : ∑ i ∈ B, base i = 6 * B.card := by
      calc
        _ = ∑ _i ∈ B, 6 :=
          sum_congr rfl fun i hi => if_neg fun hj => disjoint_left.mp hdis hj hi
        _ = _ := by simp [Nat.mul_comm]
    rw [h1,h2,ha,hb]
  have hpoint (i : Fin 12) : base i + (if i ∈ D then 1 else 0) ≤ (support M c i).card := by
    have hl : base i ≤ (support M c i).card := by
      by_cases ha' : i ∈ A
      · simpa only [base,if_pos ha'] using hla i ha'
      · have hb' := (mem_union.mp (hcovers.symm ▸ mem_univ i)).resolve_left ha'
        simpa only [base,if_neg ha'] using hlb i hb'
    by_cases hd : i ∈ D
    · rw [if_pos hd]
      exact (mem_filter.mp hd).2
    · simpa only [if_neg hd,add_zero] using hl
  have hsum := sum_le_sum (s := (univ : Block)) (fun i _ => hpoint i)
  rw [sum_add_distrib,hbase,sum_boole,sum_support_card hp] at hsum
  simp only [filter_mem_eq_inter,univ_inter,Nat.cast_id] at hsum
  have hvol := add_sum_erase S (fun b => b.card) (pair_mem_of_neighbor hy).2
  rw [card_pair (pair_mem_of_neighbor hy).1.symm] at hvol
  change 2 + (∑ i ∈ M, i.card) = volume S at hvol
  change 82 + D.card ≤ (∑ i ∈ M, i.card) at hsum
  change 84 + D.card ≤ volume S
  omega


private lemma edge_degree_sum {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) : 14 ≤ deg S x + deg S y := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc _ he
  have hh := card_union_le (used M c x) (used M c y)
  rw [used_cover hc hy hp, card_univ, Fintype.card_fin, card_used hp, card_used hp] at hh
  change 12 ≤ deg M x + deg M y at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  omega

set_option maxHeartbeats 1200000 in
theorem no_eight_six_le84 {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : volume S ≤ 84)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6) :
    False := by
  classical
  let e : Block := {x, y}
  let M := S.erase e
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc e he
  have hv := tight_excess h hc hy hx8 hy6 hp
  let A := used M c y
  let B := used M c x
  let D : Block := univ.filter fun i => (if i ∈ A then 8 else 6) < (support M c i).card
  change 84 + D.card ≤ volume S at hv
  have hD0 : D.card = 0 := by omega
  have hSL : S = L := by
    have hLv : volume L ≤ 84 := E19HighPairs.volume_upper h Subset.rfl
    by_contra hne
    obtain ⟨b, hbL, hbS⟩ := not_subset.mp fun hsub =>
      hne (Subset.antisymm (CriticalCore.sub hc) hsub)
    have hvol : (∑ a ∈ insert b S, a.card) ≤ volume L :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hbL (CriticalCore.sub hc))
        fun _ _ _ => Nat.zero_le _
    rw [sum_insert hbS] at hvol
    have hb2 := Frame.size h b hbL
    change b.card + volume S ≤ volume L at hvol
    omega
  subst S
  obtain ⟨_, hdis, _, _, _, _⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hla, hlb⟩ := tight_loads h hc hy hx8 hy6 hp
  have hnotD (i : Fin 12) : i ∉ D := fun hi => by
    have := card_pos.mpr ⟨i, hi⟩
    omega
  have hAmass (i : Fin 12) (hi : i ∈ A) : (support M c i).card = 8 := by
    have hle : ¬ 8 < (support M c i).card := fun hlt =>
      hnotD i (mem_filter.mpr ⟨mem_univ _, by simpa only [if_pos hi] using hlt⟩)
    exact le_antisymm (Nat.le_of_not_gt hle) (hla i hi)
  have hBmass (i : Fin 12) (hi : i ∈ B) : (support M c i).card = 6 := by
    have hnotA : i ∉ A := fun ha => disjoint_left.mp hdis ha hi
    have hle : ¬ 6 < (support M c i).card := fun hlt =>
      hnotD i (mem_filter.mpr ⟨mem_univ _, by simpa only [if_neg hnotA] using hlt⟩)
    exact le_antisymm (Nat.le_of_not_gt hle) (hlb i hi)
  have hY4 (Y : Block) (hY : Y ∈ inc M y) : 4 ≤ Y.card := by
    obtain ⟨hYM, hyY⟩ := mem_filter.mp hY
    have hYL : Y ∈ L := mem_of_mem_erase hYM
    have hY2 : 2 ≤ Y.card := Frame.size h Y hYL
    have hpos : 0 < (Y.erase y).card := by rw [card_erase_of_mem hyY]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    obtain ⟨hwy, hwY⟩ := mem_erase.mp hw
    have hwx : w ≠ x := fun hwx' =>
      (mem_erase.mp hYM).1 (frame_unique h hYL he hxy (hwx' ▸ hwY) hyY
        (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨X, hXL, hxX, hwX⟩ := Frame.cover h x w hwx.symm
    have hXne : X ≠ e := fun hXe => hwy (mem_pair_other (by simpa only [e, hXe] using hwX) hwx)
    have hXinc : X ∈ inc M x := mem_filter.mpr ⟨mem_erase.mpr ⟨hXne, hXL⟩, hxX⟩
    have hcX : c X ∈ B := mem_used (mem_filter.mp hXinc).1 hxX
    have hcY : c Y ∈ A := mem_used hYM hyY
    have hmeet := tight_meeting h hc hy hx8 hy6 hp hXinc hY
      ⟨w, mem_inter.mpr ⟨hwX, hwY⟩⟩ (hBmass _ hcX) (hAmass _ hcY)
    have hX2 : 2 ≤ X.card := Frame.size h X hXL
    omega
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have h11 : ∑ b ∈ inc L y, (b.card - 1) = 11 := sum_inc_card_sub_one_eq_11 hL y
  have he_inc : e ∈ inc L y := mem_filter.mpr ⟨he, mem_insert_of_mem (mem_singleton_self _)⟩
  have hinc_eq : inc M y = (inc L y).erase e := by
    ext b
    simp only [M, inc, mem_filter, mem_erase]
    tauto
  have hsplit := add_sum_erase (inc L y) (fun b => b.card - 1) he_inc
  rw [card_pair hxy, ← hinc_eq] at hsplit
  have hcardM : (inc M y).card = 5 := by
    have hdy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
    change (inc M y).card + 1 = deg L y at hdy
    omega
  have hlb15 : 15 ≤ ∑ Y ∈ inc M y, (Y.card - 1) := by
    calc
      15 = ∑ _Y ∈ inc M y, 3 := by simp [hcardM]
      _ ≤ _ := sum_le_sum fun Y hY => by have := hY4 Y hY; omega
  omega

private lemma deg_eight_neighbors_in_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : volume S ≤ 84) {x : Fin 12} (hx8 : deg S x = 8) :
    neighbors S x ⊆ (E19HighPairs.high S).erase x := by
  intro y hy
  refine mem_erase.mpr ⟨(pair_mem_of_neighbor hy).1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change 8 ≤ deg S y
  have hh := edge_degree_sum hc hy
  by_contra hn
  have hc' : deg S y = 6 ∨ deg S y = 7 := by omega
  exact hc'.elim (no_eight_six_le84 h hc hv84 hy hx8) (no_eight_seven h hc hy hx8)

private lemma mk_frame {L : Space} (h : E19H1H2H4.Setup L) : Frame L := by
  obtain ⟨b, hb⟩ := card_pos.mp (E19H1H2H4.Setup.five_lower h)
  exact E19HighPairs.Frame.mk (E19H1H2H4.Setup.size h) (E19H1H2H4.Setup.linear h)
    (E19H1H2H4.Setup.covers h) (E19H1H2H4.Setup.upper h)
    ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    (E19H1H2H4.Setup.lines_upper h) (E19H1H2H4.Setup.support h)

private lemma mk_core {L M S : Space} (hmin : E19HighPairs.MinCritical L M S)
    (hv84 : volume S ≤ 84) : CriticalCore L S :=
  ⟨hmin.1.trans hmin.2.1, hmin.2.2.1, hmin.2.2.2, by omega⟩

private lemma pentad_disjoint_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : volume S ≤ 84) (hU6 : (E19HighPairs.high S).card ≤ 6)
    {P : Block} (hPL : P ∈ L) (hP5 : P.card = 5) :
    Disjoint P (E19HighPairs.high S) := by
  rw [disjoint_left]
  intro x hxP hxU
  have hbud := E19HighPairs.pentad_budget h Subset.rfl hPL hP5 hxP
  have hPbig : P ∈ E19HighPairs.Big L := mem_filter.mpr ⟨hPL, by omega⟩
  have hl1 : 1 ≤ E19HighPairs.largeDegree L x := card_pos.mpr ⟨P, mem_filter.mpr ⟨hPbig, hxP⟩⟩
  have hS_le_L : deg S x ≤ deg L x := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have hx8_ge : 8 ≤ deg S x := (mem_filter.mp hxU).2
  change deg L x + E19HighPairs.largeDegree L x ≤ 9 at hbud
  have hx8 : deg S x = 8 := by omega
  have hlL1 : E19HighPairs.largeDegree L x = 1 := by omega
  have hlS_le : E19HighPairs.largeDegree S x ≤ E19HighPairs.largeDegree L x :=
    card_le_card (filter_subset_filter _ (filter_subset_filter _ (CriticalCore.sub hc)))
  have hsplit := E19HighPairs.degree_split (fun a ha => Frame.size h a (CriticalCore.sub hc ha)) x
  change deg S x = E19HighPairs.pairDegree S x + E19HighPairs.largeDegree S x at hsplit
  have hsub := deg_eight_neighbors_in_high h hc hv84 hx8
  have hcard := card_le_card hsub
  rw [neighbors_card_eq_pairDegree, card_erase_of_mem hxU] at hcard
  omega



-- Part A: Three-star Hall closure when (E19HighPairs.Big S).card ≤ 12 (allowing pentads, at most 2)

private def fiber (P : Space) (c : Block → Fin 12) (i : Fin 12) : Space :=
  P.filter fun b => c b = i

private def hits (P : Space) (W : Block) : ℕ :=
  ∑ b ∈ P, (b ∩ W).card

private def pairs (P : Space) (W : Block) : ℕ :=
  ∑ b ∈ P, (b ∩ W).card * ((b ∩ W).card - 1)

private lemma sum_pairs_in_subset {N : Space}
    (hlin : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → (a ∩ b).card ≤ 1) (W : Block) :
    pairs N W ≤ W.card * (W.card - 1) := by
  let P := W.offDiag
  have hP : P.card = W.card * (W.card - 1) := by
    rw [offDiag_card]
    cases hW : W.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  rw [← hP]
  have hpair (b : Block) : (b ∩ W).card * ((b ∩ W).card - 1) = (b ∩ W).offDiag.card := by
    rw [offDiag_card]
    cases h : (b ∩ W).card with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have hsum : pairs N W = ∑ b ∈ N, (b ∩ W).offDiag.card :=
    sum_congr rfl fun b _ => hpair b
  rw [hsum]
  have hdisj : (N : Set Block).PairwiseDisjoint fun b => (b ∩ W).offDiag := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro p hpa hpb
    obtain ⟨h1a, h2a, hne⟩ := mem_offDiag.mp hpa
    obtain ⟨h1b, h2b, _⟩ := mem_offDiag.mp hpb
    have hsub : ({p.1, p.2} : Block) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp h1a).1, (mem_inter.mp h1b).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h2a).1, (mem_inter.mp h2b).1⟩))
    have hc := card_le_card hsub
    rw [card_pair hne] at hc
    have hl := hlin a (mem_coe.mp ha) b (mem_coe.mp hb) hab
    omega
  rw [← card_biUnion hdisj]
  apply card_le_card
  intro p hp
  obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
  obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpb
  exact mem_offDiag.mpr ⟨(mem_inter.mp h1).2, (mem_inter.mp h2).2, hne⟩

private lemma arith_pentad
    (a b s d H Q : ℕ)
    (ha : a ≤ 9) (hb : b ≤ 6) (hs : s ≤ 5)
    (hds : d ≤ 10) (hsd : s + a ≤ d)
    (hlim : s ≤ 2 + (11 - d)) (hbad : 12 < a + b + s)
    (hcover : a * b ≤ H + 2 * a)
    (hpair : Q ≤ a * (a - 1))
    (htwo : 2 * H ≤ Q + 2 * b)
    (hfour : 4 * H ≤ Q + 6 * b)
    (hsix : 6 * H ≤ Q + 12 * b)
    (hlarge : b ≠ 0 → a ≤ 7)
    (hseven : a = 7 → b ≤ 2)
    (hfive : a = 5 → 6 * b ≤ Q)
    (hsix' : a = 6 → 12 * b ≤ Q) : False := by
  interval_cases a <;> interval_cases b <;> simp_all <;> omega

private lemma hit_count {P : Space} {c : Block → Fin 12} (W B : Block)
    (hcolor : ∀ w ∈ W, ∀ i ∈ B, ∃ b ∈ P, c b = i ∧ w ∈ b) :
    W.card * B.card ≤ hits (P.filter fun b => c b ∈ B) W := by
  have hB (i : Fin 12) (hi : i ∈ B) : W.card ≤ hits (fiber P c i) W := by
    have hsub : W ⊆ (fiber P c i).biUnion (fun b => b ∩ W) := by
      intro w hw
      obtain ⟨b, hb, hc, hwb⟩ := hcolor w hw i hi
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, hc⟩, mem_inter.mpr ⟨hwb, hw⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  calc
    _ = ∑ _i ∈ B, W.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ B, hits (fiber P c i) W := sum_le_sum hB
    _ = _ := sum_fiberwise_eq_sum_filter _ _ _ _

private lemma hit_le_of_incidence {P : Space} {W : Block} {k : ℕ}
    (hW : ∀ w ∈ W, (inc P w).card ≤ k) : hits P W ≤ k * W.card := by
  calc
    _ = ∑ w ∈ W, (inc P w).card := by
      symm
      calc
        _ = ∑ w ∈ W, ∑ b ∈ P, (if w ∈ b then 1 else 0) :=
          sum_congr rfl fun w _ => card_filter _ _
        _ = ∑ b ∈ P, ∑ w ∈ W, (if w ∈ b then 1 else 0) := sum_comm
        _ = _ := by
          refine sum_congr rfl fun b _ => ?_
          rw [← card_filter]
          congr 1
          ext w
          simp [and_comm]
    _ ≤ ∑ _w ∈ W, k := sum_le_sum hW
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

set_option maxHeartbeats 500000 in
private lemma singleton_hall_pentad {K P : Space} {c : Block → Fin 12}
    {W B : Block} {s d : ℕ} (hds : d ≤ 10)
    (ha : W.card ≤ 9) (hb : B.card ≤ 6)
    (hs : s ≤ 5) (hsd : s + W.card ≤ d) (hlim : s ≤ 2 + (11 - d))
    (hbad : 12 < W.card + B.card + s)
    (hsize : ∀ b ∈ K, b.card ≤ 5)
    (hfiveK : (K.filter fun b => b.card = 5).card ≤ 2)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hsolo : ∀ i ∈ B, ((fiber K c i).filter fun b => (b ∩ W).Nonempty).card ≤ 1)
    (hP : ∀ w ∈ W, (inc P w).card ≤ 2)
    (hPcolor : ∀ i ∈ B, ∀ b ∈ fiber P c i, (b ∩ W).card ≤ 1)
    (hPtwo : ∀ i ∈ B, (fiber P c i).card ≤ 2)
    (hcolor : ∀ w ∈ W, ∀ i ∈ B, ∃ b ∈ K ∪ P, c b = i ∧ w ∈ b) : False := by
  let N := K.filter fun b => c b ∈ B
  let H := hits N W
  let Q := pairs N W
  have hcover : W.card * B.card ≤ H + 2 * W.card := by
    have h := hit_count W B hcolor
    have hu : ((K ∪ P).filter fun b => c b ∈ B) = N ∪ (P.filter fun b => c b ∈ B) := by
      ext b; simp only [N, mem_filter, mem_union]; tauto
    rw [hu] at h
    have hle : hits (N ∪ (P.filter fun b => c b ∈ B)) W ≤
        hits N W + hits (P.filter fun b => c b ∈ B) W := by
      have h' := sum_union_inter (s₁ := N) (s₂ := P.filter fun b => c b ∈ B)
        (f := fun b => (b ∩ W).card)
      change hits (N ∪ (P.filter fun b => c b ∈ B)) W +
        hits (N ∩ (P.filter fun b => c b ∈ B)) W = _ at h'
      exact Nat.le.intro (by simpa [hits] using h')
    have hp := hit_le_of_incidence (P := P.filter fun b => c b ∈ B)
      (W := W) (k := 2) (fun w hw => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (hP w hw))
    change hits (N ∪ (P.filter fun b => c b ∈ B)) W ≤ H + hits (P.filter fun b => c b ∈ B) W at hle
    change W.card * B.card ≤ hits (N ∪ (P.filter fun b => c b ∈ B)) W at h
    omega
  have hpair : Q ≤ W.card * (W.card - 1) :=
    sum_pairs_in_subset (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) W
  have hH : (∑ i ∈ B, hits (fiber K c i) W) = H := sum_fiberwise_eq_sum_filter _ _ _ _
  have hQ : (∑ i ∈ B, pairs (fiber K c i) W) = Q := sum_fiberwise_eq_sum_filter _ _ _ _
  have hlocal (i : Fin 12) (hi : i ∈ B) :
      let n := hits (fiber K c i) W
      let p := pairs (fiber K c i) W
      n ≤ 5 ∧ W.card ≤ n + 2 ∧ p = n * (n - 1) ∧
        (W.card = 7 → ∃ e ∈ K.filter (fun b => b.card = 5), c e = i) := by
    intro n p
    have hW : W.card ≤ n + 2 := by
      have hsub : W ⊆ (fiber K c i).biUnion (fun b => b ∩ W) ∪
          (fiber P c i).biUnion (fun b => b ∩ W) := by
        intro w hw
        obtain ⟨b, hb, hc, hwb⟩ := hcolor w hw i hi
        rcases mem_union.mp hb with hk | hp
        · exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hk, hc⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hp, hc⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
      have hk : ((fiber K c i).biUnion fun b => b ∩ W).card ≤ n := card_biUnion_le
      have hp : ((fiber P c i).biUnion fun b => b ∩ W).card ≤ 2 := by
        apply card_biUnion_le.trans
        exact (sum_le_sum (hPcolor i hi)).trans (by simpa using hPtwo i hi)
      have h := (card_le_card hsub).trans (card_union_le _ _)
      omega
    let F := (fiber K c i).filter fun b => (b ∩ W).Nonempty
    have hn : hits F W = n := by
      apply sum_filter_of_ne
      intro b _ hn
      exact card_pos.mp (Nat.pos_of_ne_zero hn)
    have hp : pairs F W = p := by
      apply sum_filter_of_ne
      intro b _ hn
      apply card_pos.mp
      by_contra he
      have he' : (b ∩ W).card = 0 := by omega
      simp [he'] at hn
    by_cases h : F.Nonempty
    · obtain ⟨e, he⟩ := h
      have heq : F = {e} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr he) (by simpa using hsolo i hi)).symm
      rw [heq, hits, sum_singleton] at hn
      rw [heq, pairs, sum_singleton] at hp
      have heF := mem_filter.mp (mem_filter.mp he).1
      have h5 := (card_le_card (show e ∩ W ⊆ e from inter_subset_left)).trans (hsize e heF.1)
      refine ⟨by omega, hW, by rw [← hn, ← hp], fun h7 => ?_⟩
      have he5 : e.card = 5 := by
        have hle5 := hsize e heF.1
        have hle_e := card_le_card (show e ∩ W ⊆ e from inter_subset_left)
        omega
      exact ⟨e, mem_filter.mpr ⟨heF.1, he5⟩, heF.2⟩
    · have hzero : F = ∅ := not_nonempty_iff_eq_empty.mp h
      rw [hzero, hits, sum_empty] at hn
      rw [hzero, pairs, sum_empty] at hp
      refine ⟨by omega, hW, ?_, fun h7 => by omega⟩
      simp [← hn, ← hp]
  have hlinear (k z : ℕ) (hk : ∀ n ≤ 5, k * n ≤ n * (n - 1) + z) : k * H ≤ Q + z * B.card := by
    have hz : z * B.card = ∑ _i ∈ B, z := by simp [Nat.mul_comm]
    rw [← hH, ← hQ, mul_sum, hz, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨h5, _, hcost, _⟩ := hlocal i hi
    rw [hcost]
    exact hk _ h5
  have hcase (a n : ℕ) (hf : W.card = a)
      (hk : ∀ t ≤ 5, a ≤ t + 2 → n ≤ t * (t - 1)) : n * B.card ≤ Q := by
    have hn : n * B.card = ∑ _i ∈ B, n := by simp [Nat.mul_comm]
    rw [← hQ, hn]
    apply sum_le_sum
    intro i hi
    obtain ⟨h5, hc, hcost, _⟩ := hlocal i hi
    rw [hcost]
    exact hk _ h5 (hf ▸ hc)
  apply arith_pentad W.card B.card s d H Q ha hb hs hds hsd hlim hbad hcover hpair
  · simpa [Nat.mul_comm] using hlinear 2 2 (fun n hn => by interval_cases n <;> decide)
  · simpa [Nat.mul_comm] using hlinear 4 6 (fun n hn => by interval_cases n <;> decide)
  · simpa [Nat.mul_comm] using hlinear 6 12 (fun n hn => by interval_cases n <;> decide)
  · intro h
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have := hlocal i hi
    omega
  · intro h7
    let f (i : Fin 12) : Block := if hi : i ∈ B then ((hlocal i hi).2.2.2 h7).choose else ∅
    have hf (i : Fin 12) (hi : i ∈ B) : f i ∈ K.filter (fun b => b.card = 5) ∧ c (f i) = i := by
      simp only [f, dif_pos hi]
      exact ((hlocal i hi).2.2.2 h7).choose_spec
    have hle := card_le_card_of_injOn f (fun i hi => (hf i hi).1) (fun i hi j hj heq => by
      have h1 := (hf i (mem_coe.mp hi)).2
      have h2 := (hf j (mem_coe.mp hj)).2
      rw [← h1, ← h2, heq])
    exact hle.trans hfiveK
  · intro h
    exact hcase 5 6 h (fun t ht h => by interval_cases t <;> simp_all)
  · intro h
    exact hcase 6 12 h (fun t ht h => by interval_cases t <;> simp_all)

private lemma end_eq {x y z : Fin 12} (hy : y ≠ x) (h : ({x, y} : Block) = {x, z}) : y = z := by
  have hm : y ∈ ({x, z} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self y)
  rcases mem_insert.mp hm with he | he
  · exact (hy he).elim
  · exact mem_singleton.mp he

private lemma inc_pair_repr {P : Space} {v : Fin 12} (hP : P ⊆ E2 P)
    {b : Block} (hb : b ∈ inc P v) :
    ∃ w : Fin 12, w ≠ v ∧ b = {v, w} := by
  obtain ⟨hbP, hvb⟩ := mem_filter.mp hb
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp (hP hbP)).2
  rcases mem_insert.mp hvb with rfl | hvy
  · exact ⟨y, hxy.symm, rfl⟩
  · obtain rfl := mem_singleton.mp hvy
    exact ⟨x, hxy, pair_comm _ _⟩

private def cross (S : Space) (v : Fin 12) : Space :=
  (inc (E2 S) v).filter fun b => ¬ b ⊆ E19HighPairs.high S

private lemma cross_repr {S : Space} {v : Fin 12} (hv : v ∈ E19HighPairs.high S)
    {b : Block} (hb : b ∈ cross S v) :
    ∃ w ∈ neighbors S v \ E19HighPairs.high S, b = {v, w} := by
  obtain ⟨hb', hn⟩ := mem_filter.mp hb
  obtain ⟨w, hw, rfl⟩ := inc_pair_repr (P := E2 S)
    (fun a ha => mem_filter.mpr ⟨ha, (mem_filter.mp ha).2⟩) hb'
  refine ⟨w, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw, (mem_filter.mp hb').1⟩, ?_⟩, rfl⟩
  intro hw'
  exact hn (insert_subset hv (singleton_subset_iff.mpr hw'))

private lemma cross_edge {S : Space} {v w : Fin 12}
    (hw : w ∈ neighbors S v \ E19HighPairs.high S) :
    ({v, w} : Block) ∈ cross S v := by
  obtain ⟨hwn, hwl⟩ := mem_sdiff.mp hw
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hwn).2.2, mem_insert_self _ _⟩, ?_⟩
  exact fun h => hwl (h (mem_insert_of_mem (mem_singleton_self w)))

private lemma cross_sub {S : Space} {v : Fin 12} : cross S v ⊆ E2 S :=
  (filter_subset _ _).trans (filter_subset _ _)

private lemma two_small {P : Space} {H : Block} {v w : Fin 12}
    (h3 : H.card = 3) (hv : v ∈ H) (hw : w ∉ H)
    (hP : ∀ b ∈ P, b.card = 2)
    (hC : ∀ b ∈ P, ∃ u ∈ H, u ∈ b)
    (hn : ({v, w} : Block) ∉ P) :
    (inc P w).card ≤ 2 := by
  have hre (b : Block) (hb : b ∈ inc P w) : ∃ u ∈ H.erase v, b = {w, u} := by
    obtain ⟨u, hu, he⟩ := inc_pair_repr (fun b hb => mem_filter.mpr ⟨hb, hP b hb⟩) hb
    obtain ⟨a, ha, hab⟩ := hC b (mem_filter.mp hb).1
    have hau : a = u := by
      rw [he, mem_insert, mem_singleton] at hab
      rcases hab with rfl | rfl
      · exact (hw ha).elim
      · rfl
    subst a
    have huv : u ≠ v := by
      intro heq
      subst u
      have hbw : b ∈ P := (mem_filter.mp hb).1
      rw [he, pair_comm w v] at hbw
      exact hn hbw
    exact ⟨u, mem_erase.mpr ⟨huv, ha⟩, he⟩
  let f (b : Block) := if hb : b ∈ inc P w then (hre b hb).choose else v
  have hf (b : Block) (hb : b ∈ inc P w) : f b ∈ H.erase v ∧ b = {w, f b} := by
    simp only [f, dif_pos hb]
    exact (hre b hb).choose_spec
  have h := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
    intro a ha b hb he
    exact (hf a (mem_coe.mp ha)).2.trans
      ((congrArg (fun u : Fin 12 => ({w, u} : Block)) he).trans
        (hf b (mem_coe.mp hb)).2.symm))
  rwa [card_erase_of_mem hv, h3] at h

private lemma inc_partition {A B : Space} (h : Disjoint A B) (v : Fin 12) :
    deg (A ∪ B) v = deg A v + deg B v := by
  have hi : inc (A ∪ B) v = inc A v ∪ inc B v := by
    ext b; simp only [inc, mem_filter, mem_union]; tauto
  change (inc (A ∪ B) v).card = (inc A v).card + (inc B v).card
  rw [hi]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

private lemma cover_pair_inter {H W e : Block} (hHW : Disjoint H W) (he : e.card = 2)
    (hcover : ∃ x ∈ H, x ∈ e) : (e ∩ W).card ≤ 1 := by
  obtain ⟨x, hx, hxe⟩ := hcover
  apply (card_le_card (show e ∩ W ⊆ e.erase x from ?_)).trans
  · rw [card_erase_of_mem hxe, he]
  · intro y hy
    obtain ⟨hye, hyW⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun h => disjoint_left.mp hHW hx (h ▸ hyW), hye⟩

private lemma degree_mono {M S : Space} (hM : M ⊆ S) (v : Fin 12) :
    deg M v ≤ deg S v := card_le_card (filter_subset_filter _ hM)

private lemma two_fiber {S P : Space} {c : Block → Fin 12}
    (hvc : ∀ e ∈ E2 S, ∃ v ∈ E19HighPairs.high S, v ∈ e)
    (hh : (E19HighPairs.high S).card = 3)
    (hP : P ⊆ E2 S) (hp : IsProper P c) (v : Fin 12) (hv : v ∈ E19HighPairs.high S)
    (i : Fin 12) (hi : ∀ b ∈ P, c b = i → v ∉ b) : (fiber P c i).card ≤ 2 := by
  have hc' (b : Block) (hb : b ∈ fiber P c i) :
      ∃ u ∈ (E19HighPairs.high S).erase v, u ∈ b := by
    obtain ⟨hbP, hbi⟩ := mem_filter.mp hb
    obtain ⟨u, hu, hub⟩ := hvc b (hP hbP)
    exact ⟨u, mem_erase.mpr ⟨fun he => hi b hbP hbi (he ▸ hub), hu⟩, hub⟩
  let f (b : Block) := if hb : b ∈ fiber P c i then (hc' b hb).choose else v
  have hf (b : Block) (hb : b ∈ fiber P c i) :
      f b ∈ (E19HighPairs.high S).erase v ∧ f b ∈ b := by
    simp only [f, dif_pos hb]
    exact (hc' b hb).choose_spec
  have h := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
    intro b hb a ha h
    obtain ⟨hbP, hbi⟩ := mem_filter.mp (mem_coe.mp hb)
    obtain ⟨haP, hai⟩ := mem_filter.mp (mem_coe.mp ha)
    by_contra hne
    exact hp b hbP a haP hne ⟨_, mem_inter.mpr
      ⟨(hf b (mem_coe.mp hb)).2, h.symm ▸ (hf a (mem_coe.mp ha)).2⟩⟩ (hbi.trans hai.symm))
  rwa [card_erase_of_mem hv, hh] at h

set_option maxHeartbeats 2000000 in
private lemma extend_pentad {L S P : Space} (h : Frame L) (hc : CriticalCore L S)
    (hvc : ∀ e ∈ E2 S, ∃ v ∈ E19HighPairs.high S, v ∈ e)
    (hfiveL : (L.filter fun b => b.card = 5).card ≤ 2)
    (hh : (E19HighPairs.high S).card = 3) {v : Fin 12} (hv : v ∈ E19HighPairs.high S)
    (hP : P ⊆ E2 S) (hdis : Disjoint P (cross S v))
    {c : Block → Fin 12} (hp : IsProper (E19HighPairs.Big S ∪ P) c)
    (hsolo : ∀ i, ((fiber (E19HighPairs.Big S) c i).filter fun b =>
      (b ∩ (neighbors S v \ E19HighPairs.high S)).Nonempty).card ≤ 1) :
    ∃ c' : Block → Fin 12, IsProper ((E19HighPairs.Big S ∪ P) ∪ cross S v) c' ∧
      ∀ b ∈ E19HighPairs.Big S ∪ P, c' b = c b := by
  let K := E19HighPairs.Big S
  let M := K ∪ P
  let N := neighbors S v \ E19HighPairs.high S
  let C := free M c v
  have hKP : Disjoint K P := by
    rw [disjoint_left]
    intro b hb hb'
    have h2 := (mem_filter.mp (hP hb')).2
    have h3 := (mem_filter.mp hb).2
    omega
  have hM : M ⊆ S := union_subset (filter_subset _ _) (hP.trans (filter_subset _ _))
  have hX : cross S v ⊆ S := cross_sub.trans (filter_subset _ _)
  have hKX : Disjoint K (cross S v) := by
    rw [disjoint_left]
    intro b hb hx
    have h2 := (mem_filter.mp (cross_sub hx)).2
    have h3 := (mem_filter.mp hb).2
    omega
  have hMX : Disjoint M (cross S v) := disjoint_union_left.mpr ⟨hKX, hdis⟩
  have hPno (w : Fin 12) (hw : w ∈ N) : ({v, w} : Block) ∉ P :=
    fun hm => disjoint_left.mp hdis hm (cross_edge hw)
  have hMno (w : Fin 12) (hw : w ∈ N) : ({v, w} : Block) ∉ M :=
    fun hm => disjoint_left.mp hMX hm (cross_edge hw)
  have hpairScard : N.card = deg (cross S v) v := by
    refine card_bij (fun w _ => ({v, w} : Block)) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨cross_edge hw, mem_insert_self _ _⟩
    · intro w hw z _ he
      exact end_eq (pair_mem_of_neighbor (mem_sdiff.mp hw).1).1 he
    · intro b hb
      obtain ⟨w, hw, he⟩ := cross_repr hv (mem_filter.mp hb).1
      exact ⟨w, hw, he.symm⟩
  have hD (w : Fin 12) (hw : w ∈ N) : deg M w ≤ 6 := by
    have hw7 : deg S w ≤ 7 := by
      by_contra hge
      exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, by change 8 ≤ deg S w; omega⟩)
    have hwX : 0 < deg (cross S v) w :=
      card_pos.mpr ⟨_, mem_filter.mpr ⟨cross_edge hw, mem_insert_of_mem (mem_singleton_self w)⟩⟩
    have ht := degree_mono (union_subset hM hX) w
    rw [inc_partition hMX] at ht
    omega
  have hs2 : deg P v ≤ 2 := by
    have hH : ((E19HighPairs.high S).erase v).card = 2 := by rw [card_erase_of_mem hv, hh]
    let J := (E19HighPairs.high S).erase v
    have hre (b : Block) (hb : b ∈ inc P v) : ∃ w ∈ J, b = {v, w} := by
      obtain ⟨w, hw, rfl⟩ := inc_pair_repr (fun b hb => mem_filter.mpr ⟨hb, (mem_filter.mp (hP hb)).2⟩) hb
      have hbP := (mem_filter.mp hb).1
      have hwH : w ∈ E19HighPairs.high S := by
        by_contra hwH
        exact hPno w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw, hP hbP⟩, hwH⟩) hbP
      exact ⟨w, mem_erase.mpr ⟨hw, hwH⟩, rfl⟩
    let f (b : Block) := if hb : b ∈ inc P v then (hre b hb).choose else v
    have hf (b : Block) (hb : b ∈ inc P v) : f b ∈ J ∧ b = {v, f b} := by
      simp only [f, dif_pos hb]
      exact (hre b hb).choose_spec
    have hd := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
      intro a ha b hb he
      exact (hf a (mem_coe.mp ha)).2.trans
        ((congrArg (fun w : Fin 12 => ({v, w} : Block)) he).trans
          (hf b (mem_coe.mp hb)).2.symm))
    exact hd.trans_eq hH
  have hsize : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (CriticalCore.sub hc hb)
  have hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb he => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) he
  have hpl := E19HighPairs.pair_lower h (CriticalCore.sub hc) v
  change 2 * deg S v ≤ 11 + E19HighPairs.pairDegree S v at hpl
  have hlD := E19HighPairs.degree_split hsize v
  change deg S v = E19HighPairs.pairDegree S v + E19HighPairs.largeDegree S v at hlD
  have hdeg : deg S v ≤ 10 := E19HighPairs.degree_upper h (CriticalCore.sub hc) v
  have hdeg8 : 8 ≤ deg S v := (mem_filter.mp hv).2
  have hs : deg M v ≤ 2 + (11 - deg S v) := by
    change deg (K ∪ P) v ≤ _
    rw [inc_partition hKP]
    change E19HighPairs.largeDegree S v + deg P v ≤ _
    omega
  have hC : C.card + deg M v = 12 := free_size hp v
  have hfiveK : (K.filter fun b => b.card = 5).card ≤ 2 := by
    refine (card_le_card ?_).trans hfiveL
    intro b hb
    exact mem_filter.mpr ⟨CriticalCore.sub hc (mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
  let avail := fun w : {w // w ∈ N} => C \ used M c w.1
  have hall : ∀ T : Finset {w // w ∈ N}, T.card ≤ (T.biUnion avail).card := by
    intro T
    by_contra hT
    let W := T.image Subtype.val
    let B := C \ T.biUnion avail
    have hW : W.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hsub (w : Fin 12) (hw : w ∈ W) : w ∈ N := by
      obtain ⟨r, _, rfl⟩ := mem_image.mp hw
      exact r.2
    have htC : T.biUnion avail ⊆ C := by
      intro i hi
      obtain ⟨w, _, hwi⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hwi).1
    have hB : B.card + (T.biUnion avail).card = C.card := by
      rw [card_sdiff_of_subset htC]
      have := card_le_card htC
      omega
    have hhits : ∀ w ∈ W, ∀ i ∈ B, i ∈ used M c w := by
      intro w hw i hi
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hw
      obtain ⟨hiC, hiT⟩ := mem_sdiff.mp hi
      by_contra hni
      exact hiT (mem_biUnion.mpr ⟨r, hr, mem_sdiff.mpr ⟨hiC, hni⟩⟩)
    have hB6 : B.card ≤ 6 := by
      have hWp : 0 < W.card := by omega
      obtain ⟨w, hw⟩ := card_pos.mp hWp
      exact (card_le_card (hhits w hw)).trans (card_image_le.trans (hD w (hsub w hw)))
    have hWa := card_le_card hsub
    have hWN := hWa.trans hpairScard.le
    have hW9 : W.card ≤ 9 := by
      have hsubU : W ⊆ univ \ E19HighPairs.high S := fun w hw =>
        mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hsub w hw)).2⟩
      have hle := card_le_card hsubU
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hh] at hle
      exact hle
    have hds := degree_mono (union_subset hM hX) v
    rw [inc_partition hMX] at hds
    apply singleton_hall_pentad (K := K) (P := P) (c := c) (W := W) (B := B)
      (s := deg M v) (d := deg S v) hdeg hW9 hB6 (by omega) (by omega) hs (by omega)
    · exact fun b hb => Frame.upper h b (CriticalCore.sub hc (mem_filter.mp hb).1)
    · exact hfiveK
    · exact fun a ha b hb he => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 he
    · intro i _
      exact (card_le_card (
        show ((fiber K c i).filter fun b => (b ∩ W).Nonempty) ⊆
          ((fiber K c i).filter fun b => (b ∩ N).Nonempty) from by
            intro b hb
            obtain ⟨hbf, w, hw⟩ := mem_filter.mp hb
            exact mem_filter.mpr ⟨hbf, w, mem_inter.mpr ⟨(mem_inter.mp hw).1,
              hsub w (mem_inter.mp hw).2⟩⟩)).trans (hsolo i)
    · intro w hw
      have hwN := hsub w hw
      exact two_small hh hv (mem_sdiff.mp hwN).2 (fun b hb => (mem_filter.mp (hP hb)).2)
        (fun b hb => hvc b (hP hb)) (hPno w hwN)
    · intro i _ b hb
      have hbP := (mem_filter.mp hb).1
      have hd : Disjoint (E19HighPairs.high S) W :=
        disjoint_left.mpr fun w hw hwW => (mem_sdiff.mp (hsub w hwW)).2 hw
      exact cover_pair_inter hd (mem_filter.mp (hP hbP)).2 (hvc b (hP hbP))
    · intro i hi
      exact two_fiber hvc hh hP (fun a ha b hb => hp a (mem_union_right _ ha) b (mem_union_right _ hb))
        v hv i (fun b hb he hvb => free_spec (mem_sdiff.mp hi).1 (mem_union_right _ hb) hvb he)
    · intro w hw i hi
      obtain ⟨b, hb, hc⟩ := mem_image.mp (hhits w hw i hi)
      exact ⟨b, (mem_filter.mp hb).1, hc, (mem_filter.mp hb).2⟩
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hall
  let c' (b : Block) : Fin 12 := if he : ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b then f he.choose else c b
  have hOld (b : Block) (hb : b ∈ M) : c' b = c b := by
    apply dif_neg
    rintro ⟨w, rfl⟩
    exact hMno w w.2 hb
  have hNew (w : {w // w ∈ N}) : c' {v, w.1} = f w := by
    have he : ∃ z : {w // w ∈ N}, ({v, z.1} : Block) = {v, w.1} := ⟨w, rfl⟩
    have heq := end_eq (pair_mem_of_neighbor (mem_sdiff.mp he.choose.2).1).1 he.choose_spec
    dsimp only [c']
    rw [dif_pos he, Subtype.ext heq]
  have hr (b : Block) (hb : b ∈ cross S v) : ∃ w : {w // w ∈ N}, b = {v, w.1} := by
    obtain ⟨w, hw, hr⟩ := cross_repr hv hb
    exact ⟨⟨w, hw⟩, hr⟩
  have hmix (a : Block) (ha : a ∈ M) (w : {w // w ∈ N})
      (hi : (a ∩ ({v, w.1} : Block)).Nonempty) : c a ≠ f w := by
    obtain ⟨x, hx⟩ := hi
    obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxb with rfl | h
    · exact free_spec (mem_sdiff.mp (hf w)).1 ha hxa
    · obtain rfl := mem_singleton.mp h
      intro he
      exact (mem_sdiff.mp (hf w)).2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, he⟩)
  refine ⟨c', ?_, hOld⟩
  intro a ha b hb hne hi
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · rw [hOld a ha, hOld b hb]
    exact hp a ha b hb hne hi
  · obtain ⟨w, rfl⟩ := hr b hb
    rw [hOld a ha, hNew w]
    exact hmix a ha w hi
  · obtain ⟨w, rfl⟩ := hr a ha
    rw [hNew w, hOld b hb]
    exact (hmix b hb w (by rwa [inter_comm])).symm
  · obtain ⟨w, rfl⟩ := hr a ha
    obtain ⟨z, rfl⟩ := hr b hb
    rw [hNew w, hNew z]
    exact fun h => hne (congrArg (fun w : {w // w ∈ N} => ({v, w.1} : Block)) (hfinj h))

private def inner (S : Space) : Space := (E2 S).filter fun b => b ⊆ E19HighPairs.high S

private lemma inner_small {S : Space} (hh : (E19HighPairs.high S).card = 3)
    {v : Fin 12} (hv : v ∈ E19HighPairs.high S) : deg (inner S) v ≤ 2 := by
  let I := inner S
  let J := (E19HighPairs.high S).erase v
  have hJ : J.card = 2 := by rw [show J = (E19HighPairs.high S).erase v from rfl, card_erase_of_mem hv, hh]
  have hre (b : Block) (hb : b ∈ inc I v) : ∃ w ∈ J, b = {v, w} := by
    obtain ⟨w, hw, he⟩ := inc_pair_repr (P := I)
      (fun b hb => mem_filter.mpr ⟨hb, (mem_filter.mp (mem_filter.mp hb).1).2⟩) hb
    have hwH := (mem_filter.mp (mem_filter.mp hb).1).2
      (show w ∈ b from he.symm ▸ mem_insert_of_mem (mem_singleton_self w))
    exact ⟨w, mem_erase.mpr ⟨hw, hwH⟩, he⟩
  let f (b : Block) := if hb : b ∈ inc I v then (hre b hb).choose else v
  have hf (b : Block) (hb : b ∈ inc I v) : f b ∈ J ∧ b = {v, f b} := by
    simp only [f, dif_pos hb]
    exact (hre b hb).choose_spec
  have h := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
    intro a ha b hb he
    exact (hf a (mem_coe.mp ha)).2.trans
      ((congrArg (fun w : Fin 12 => ({v, w} : Block)) he).trans
        (hf b (mem_coe.mp hb)).2.symm))
  exact h.trans_eq hJ

private lemma insert_pair_color {M : Space} {v w : Fin 12} (hn : ({v, w} : Block) ∉ M)
    {c : Block → Fin 12} (hp : IsProper M c)
    (hd : deg M v + deg M w < 12) :
    ∃ c' : Block → Fin 12, IsProper (insert ({v, w} : Block) M) c' ∧
      ∀ b ∈ M, c' b = c b := by
  have hused : (used M c v ∪ used M c w).card < 12 :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add card_image_le card_image_le).trans_lt hd)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ used M c v ∪ used M c w := by
    by_contra hh
    push Not at hh
    have heq := eq_univ_of_forall hh
    rw [heq, card_univ, Fintype.card_fin] at hused
    omega
  let c' (b : Block) := if b = {v, w} then i else c b
  have hold (b : Block) (hb : b ∈ M) : c' b = c b := if_neg (fun he : b = {v, w} => hn (he ▸ hb))
  have hnew : c' {v, w} = i := if_pos rfl
  have hmix (a : Block) (ha : a ∈ M) (hi' : (a ∩ ({v, w} : Block)).Nonempty) : c a ≠ i := by
    obtain ⟨x, hx⟩ := hi'
    obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
    intro he
    apply hi
    rcases mem_insert.mp hxb with rfl | h
    · exact mem_union_left _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, he⟩)
    · obtain rfl := mem_singleton.mp h
      exact mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, he⟩)
  refine ⟨c', ?_, hold⟩
  intro a ha b hb hne hi'
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · exact (hne rfl).elim
  · rw [hnew, hold b hb]
    exact (hmix b hb (by rwa [inter_comm])).symm
  · rw [hnew, hold a ha]
    exact hmix a ha hi'
  · rw [hold a ha, hold b hb]
    exact hp a ha b hb hne hi'

private lemma color_inner {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (E19HighPairs.high S).card = 3) {c : Block → Fin 12}
    (hp : IsProper (E19HighPairs.Big S) c) :
    ∃ c' : Block → Fin 12, IsProper (E19HighPairs.Big S ∪ inner S) c' ∧
      ∀ b ∈ E19HighPairs.Big S, c' b = c b := by
  let K := E19HighPairs.Big S
  have hl (v : Fin 12) (hv : v ∈ E19HighPairs.high S) : deg K v ≤ 3 := by
    have hd8 : 8 ≤ deg S v := (mem_filter.mp hv).2
    have hpl := E19HighPairs.pair_lower h (CriticalCore.sub hc) v
    change 2 * deg S v ≤ 11 + E19HighPairs.pairDegree S v at hpl
    have hsplit := E19HighPairs.degree_split (fun a ha => Frame.size h a (CriticalCore.sub hc ha)) v
    change deg S v = E19HighPairs.pairDegree S v + E19HighPairs.largeDegree S v at hsplit
    change E19HighPairs.largeDegree S v ≤ 3
    omega
  have build (P : Space) (hP : P ⊆ inner S) :
      ∃ c' : Block → Fin 12, IsProper (K ∪ P) c' ∧ ∀ b ∈ K, c' b = c b := by
    induction P using Finset.induction_on with
    | empty => exact ⟨c, by simpa using hp, fun _ _ => rfl⟩
    | insert b P hb ih =>
      have hbI := hP (mem_insert_self _ _)
      have hP' := (subset_insert _ _).trans hP
      obtain ⟨c₁, hp₁, he₁⟩ := ih hP'
      obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hbI).1).2
      have hv := (mem_filter.mp hbI).2 (mem_insert_self _ _)
      have hw := (mem_filter.mp hbI).2 (mem_insert_of_mem (mem_singleton_self w))
      have hd : Disjoint K P := by
        rw [disjoint_left]
        intro b h1 h2
        have h3 := (mem_filter.mp h1).2
        have h2' := (mem_filter.mp (mem_filter.mp (hP' h2)).1).2
        omega
      have hno : ({v, w} : Block) ∉ K ∪ P := by
        intro hm
        rcases mem_union.mp hm with hm | hm
        · have h3 := (mem_filter.mp hm).2
          have h2 := card_pair hvw
          omega
        · exact hb hm
      have hv5 : deg (K ∪ P) v ≤ 5 := by
        rw [inc_partition hd]
        exact Nat.add_le_add (hl v hv) ((degree_mono hP' v).trans (inner_small hh hv))
      have hw5 : deg (K ∪ P) w ≤ 5 := by
        rw [inc_partition hd]
        exact Nat.add_le_add (hl w hw) ((degree_mono hP' w).trans (inner_small hh hw))
      obtain ⟨c₂, hp₂, he₂⟩ := insert_pair_color hno hp₁ (by omega)
      refine ⟨c₂, ?_, fun a ha => (he₂ a (mem_union_left _ ha)).trans (he₁ a ha)⟩
      simpa only [← insert_union, union_comm] using hp₂
  exact build _ (subset_refl _)

private lemma cross_disjoint {S : Space} {v w : Fin 12}
    (hv : v ∈ E19HighPairs.high S) (hw : w ∈ E19HighPairs.high S) (hvw : v ≠ w) :
    Disjoint (cross S v) (cross S w) := by
  rw [disjoint_left]
  intro b hb hbw
  obtain ⟨x, hx, rfl⟩ := cross_repr hv hb
  have hw' := (mem_filter.mp (mem_filter.mp hbw).1).2
  rcases mem_insert.mp hw' with eq | eq
  · exact hvw eq.symm
  · exact (mem_sdiff.mp hx).2 (mem_singleton.mp eq ▸ hw)

private lemma cross_inner_disjoint {S : Space} {v : Fin 12} :
    Disjoint (inner S) (cross S v) := by
  rw [disjoint_left]
  intro b hb hb'
  exact (mem_filter.mp hb').2 (mem_filter.mp hb).2

private lemma close_small_pentad {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hvc : ∀ e ∈ E2 S, ∃ v ∈ E19HighPairs.high S, v ∈ e)
    (hfiveL : (L.filter fun b => b.card = 5).card ≤ 2)
    (hh : (E19HighPairs.high S).card = 3) (hm : (E19HighPairs.Big S).card ≤ 12) : False := by
  let K := E19HighPairs.Big S
  let H := E19HighPairs.high S
  let I := inner S
  have hK : Fintype.card (↥K) ≤ Fintype.card (Fin 12) := by simpa using hm
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hK)
  let c (b : Block) : Fin 12 := if hb : b ∈ K then f ⟨b, hb⟩ else 0
  have hinj : Set.InjOn c (K : Set Block) := by
    intro a ha b hb hca
    have ha' := mem_coe.mp ha
    have hb' := mem_coe.mp hb
    have h := f.injective (by simpa only [c, dif_pos ha', dif_pos hb'] using hca)
    exact congrArg Subtype.val h
  have hc₀ : IsProper K c := fun a ha b hb hne _ he => hne (hinj (mem_coe.mpr ha) (mem_coe.mpr hb) he)
  obtain ⟨c₁, hc₁, he₁⟩ := color_inner h hc hh hc₀
  let collected (T : Block) := I ∪ T.biUnion (cross S)
  have color (T : Block) (hT : T ⊆ H) :
      ∃ g : Block → Fin 12, IsProper (K ∪ collected T) g ∧ ∀ b ∈ K, g b = c b := by
    induction T using Finset.induction_on with
    | empty => exact ⟨c₁, by simpa [collected] using hc₁, he₁⟩
    | insert v T hv ih =>
      have hTsub : T ⊆ H := (subset_insert _ _).trans hT
      have hvH := hT (mem_insert_self _ _)
      obtain ⟨g, hg, heg⟩ := ih hTsub
      have hP : collected T ⊆ E2 S :=
        union_subset (filter_subset _ _) (biUnion_subset.mpr fun _ _ => cross_sub)
      have hd : Disjoint (collected T) (cross S v) := by
        rw [disjoint_union_left]
        refine ⟨cross_inner_disjoint, ?_⟩
        rw [disjoint_left]
        intro b hb hbx
        obtain ⟨w, hw, hbw⟩ := mem_biUnion.mp hb
        exact disjoint_left.mp (cross_disjoint (hTsub hw) hvH (fun heq => hv (heq ▸ hw))) hbw hbx
      have hsingle (i : Fin 12) : (fiber K g i).card ≤ 1 := by
        refine card_le_one.mpr fun a ha b hb => hinj ?_ ?_ ?_
        · exact mem_coe.mpr (mem_filter.mp ha).1
        · exact mem_coe.mpr (mem_filter.mp hb).1
        · rw [← heg a (mem_filter.mp ha).1, ← heg b (mem_filter.mp hb).1]
          exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      obtain ⟨g', hg', heg'⟩ := extend_pentad h hc hvc hfiveL hh hvH hP hd hg
        (fun i => (card_le_card (filter_subset _ _)).trans (hsingle i))
      refine ⟨g', ?_, fun b hb => (heg' b (mem_union_left _ hb)).trans (heg b hb)⟩
      simpa [collected, biUnion_insert, union_assoc, union_comm, union_left_comm] using hg'
  obtain ⟨g, hg, _⟩ := color H (subset_refl _)
  have hS : K ∪ collected H = S := by
    apply Subset.antisymm
    · exact union_subset (filter_subset _ _) (union_subset
        ((filter_subset _ _).trans (filter_subset _ _))
        (biUnion_subset.mpr fun _ _ => cross_sub.trans (filter_subset _ _)))
    · intro b hb
      by_cases h3 : 3 ≤ b.card
      · exact mem_union_left _ (mem_filter.mpr ⟨hb, h3⟩)
      have hb2 : b ∈ E2 S := mem_filter.mpr ⟨hb, by have := Frame.size h b (CriticalCore.sub hc hb); omega⟩
      apply mem_union_right
      by_cases hbH : b ⊆ H
      · exact mem_union_left _ (mem_filter.mpr ⟨hb2, hbH⟩)
      · obtain ⟨v, hv, hvb⟩ := hvc b hb2
        exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2, hvb⟩, hbH⟩⟩)
  rw [hS] at hg
  exact CriticalCore.uncolorable hc ⟨g, hg⟩

-- Part B: Bitmask helpers, Pattern 0 (11 12-colorings), Patterns 1-2 (1416 5-colorings)

private inductive WTree where
  | nil
  | leaf (k v : Nat)
  | node (k v : Nat) (l r : WTree)

private def WTree.find (key : Nat) : WTree → Nat
  | .nil => 0
  | .leaf k v => if key == k then v else 0
  | .node k v l r =>
    if key == k then v
    else if key < k then l.find key
    else r.find key

private def mkMask2 (a b : Nat) : Nat := (1 <<< a) ||| (1 <<< b)
private def mkMask3 (a b c : Nat) : Nat := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

private lemma testBit_31 {k : Nat} (hk : k < 12) :
    (31 : Nat).testBit k = true ↔ k < 5 := by
  interval_cases k <;> decide

private lemma testBit_mkMask2 {a b k : Nat} (_ha : a < 12) (_hb : b < 12) (_hk : k < 12) :
    (mkMask2 a b).testBit k = true ↔ k = a ∨ k = b := by
  unfold mkMask2
  rw [Nat.testBit_or, Bool.or_eq_true]
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun h => by rcases h with rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl <;> simp⟩

private lemma testBit_mkMask3 {a b c k : Nat} (_ha : a < 12) (_hb : b < 12) (_hc : c < 12) (_hk : k < 12) :
    (mkMask3 a b c).testBit k = true ↔ k = a ∨ k = b ∨ k = c := by
  unfold mkMask3
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, or_assoc]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
         fun h => by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma testBit_mkMask2_ge {a b k : Nat} (ha : a < 12) (hb : b < 12) (hk : 12 ≤ k) :
    (mkMask2 a b).testBit k = false := by
  unfold mkMask2
  rw [Nat.testBit_or]
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  omega

private lemma testBit_mkMask3_ge {a b c k : Nat} (ha : a < 12) (hb : b < 12) (hc : c < 12) (hk : 12 ≤ k) :
    (mkMask3 a b c).testBit k = false := by
  unfold mkMask3
  rw [Nat.testBit_or, Nat.testBit_or]
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  omega

private lemma testBit_31_ge {k : Nat} (hk : 12 ≤ k) : (31 : Nat).testBit k = false :=
  Nat.testBit_eq_false_of_lt (by
    have : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega)

private def bMaskAux (p : Fin 12 → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bMaskAux p n ||| (if h : n < 12 then if p ⟨n, h⟩ then 1 <<< n else 0 else 0)

private lemma testBit_bMaskAux (p : Fin 12 → Bool) (n k : Nat) :
    (bMaskAux p n).testBit k = (decide (k < n) && if h : k < 12 then p ⟨k, h⟩ else false) := by
  induction n with
  | zero => simp [bMaskAux]
  | succ m ih =>
    simp only [bMaskAux, Nat.testBit_or, ih]
    by_cases hm : m < 12
    · rw [dif_pos hm]
      by_cases hkm : k = m
      · subst hkm
        rw [dif_pos hm]
        cases hpm : p ⟨k, hm⟩
        · simp
        · simp [Nat.shiftLeft_eq]
      · have hlt_iff : k < m + 1 ↔ k < m := by omega
        have hbit : (if p ⟨m, hm⟩ = true then 1 <<< m else 0).testBit k = false := by
          cases p ⟨m, hm⟩
          · simp
          · simp [Nat.shiftLeft_eq, Ne.symm hkm]
        rw [hbit, Bool.or_false]
        by_cases hk : k < m
        · simp [hk, hlt_iff.mpr hk]
        · have hk' : ¬ (k < m + 1) := by omega
          simp [hk, hk']
    · rw [dif_neg hm, Nat.zero_testBit, Bool.or_false]
      by_cases hk : k < 12
      · have h1 : k < m := by omega
        have h2 : k < m + 1 := by omega
        simp [hk, h1, h2]
      · simp [hk]

private def bMask (e : Fin 12 ≃ Fin 12) (b : Block) : Nat :=
  bMaskAux (fun i => decide (e.symm i ∈ b)) 12

private lemma testBit_bMask (e : Fin 12 ≃ Fin 12) (b : Block) (i : Fin 12) :
    (bMask e b).testBit i.val = true ↔ e.symm i ∈ b := by
  unfold bMask
  rw [testBit_bMaskAux, decide_eq_true i.isLt, dif_pos i.isLt]
  simp

private lemma testBit_bMask_ge (e : Fin 12 ≃ Fin 12) (b : Block) {k : Nat} (hk : 12 ≤ k) :
    (bMask e b).testBit k = false := by
  unfold bMask
  rw [testBit_bMaskAux]
  have : ¬ (k < 12) := by omega
  simp [this]

private lemma bMask_eq_of_iff {e : Fin 12 ≃ Fin 12} {b : Block} {m : Nat}
    (hge : ∀ k, 12 ≤ k → m.testBit k = false)
    (hiff : ∀ i : Fin 12, m.testBit i.val = true ↔ e.symm i ∈ b) :
    bMask e b = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 12
  · have h1 := testBit_bMask e b ⟨k, hk⟩
    have h2 := hiff ⟨k, hk⟩
    cases ha : (bMask e b).testBit k <;> cases hb : m.testBit k <;> simp_all
  · rw [testBit_bMask_ge e b (by omega), hge k (by omega)]

private lemma bMask_inj {e : Fin 12 ≃ Fin 12} {a b : Block} (h : bMask e a = bMask e b) : a = b := by
  ext x
  have h1 := testBit_bMask e a (e x)
  have h2 := testBit_bMask e b (e x)
  rw [Equiv.symm_apply_apply] at h1 h2
  rw [← h1, ← h2, h]

private lemma bMask_and_ne_zero {e : Fin 12 ≃ Fin 12} {a b : Block} (hi : (a ∩ b).Nonempty) :
    (bMask e a &&& bMask e b) ≠ 0 := by
  obtain ⟨x, hx⟩ := hi
  intro h0
  have hb := congrArg (fun n => n.testBit (e x).val) h0
  rw [Nat.testBit_and, Nat.zero_testBit] at hb
  have h1 : (bMask e a).testBit (e x).val = true :=
    (testBit_bMask e a (e x)).mpr (by rw [Equiv.symm_apply_apply]; exact (mem_inter.mp hx).1)
  have h2 : (bMask e b).testBit (e x).val = true :=
    (testBit_bMask e b (e x)).mpr (by rw [Equiv.symm_apply_apply]; exact (mem_inter.mp hx).2)
  rw [h1, h2] at hb
  simp at hb

private lemma mask_and_ne_zero {e : Fin 12 ≃ Fin 12} {a b : Block} {ma mb : Nat}
    (ha : ∀ x : Fin 12, x ∈ a ↔ ma.testBit (e x).val = true)
    (hb : ∀ x : Fin 12, x ∈ b ↔ mb.testBit (e x).val = true)
    (hi : (a ∩ b).Nonempty) : (ma &&& mb) ≠ 0 := by
  obtain ⟨x, hx⟩ := hi
  intro h0
  have hbit := congrArg (fun n => n.testBit (e x).val) h0
  rw [Nat.testBit_and, Nat.zero_testBit] at hbit
  rw [(ha x).mp (mem_inter.mp hx).1, (hb x).mp (mem_inter.mp hx).2] at hbit
  simp at hbit



private def pat0Table (y0 y1 y2 : Fin 4) : List (Nat × Fin 12) :=
  match y0.val, y1.val, y2.val with
  | 1, 0, 3 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 4), (592, 5), (1072, 4), (2320, 6), (513, 7), (1025, 6), (2049, 5), (514, 6), (1026, 2), (2050, 1), (516, 4), (1028, 7), (2052, 2), (264, 1), (144, 1), (2080, 0), (2112, 7), (640, 0), (1152, 5), (768, 8), (1280, 0), (1536, 1), (2560, 3), (3072, 8)]
  | 1, 2, 0 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 4), (592, 5), (1168, 1), (2096, 6), (513, 4), (1025, 5), (2049, 3), (514, 6), (1026, 2), (2050, 5), (516, 3), (1028, 4), (2052, 2), (264, 1), (272, 3), (1056, 9), (2112, 0), (640, 0), (768, 7), (1280, 0), (2304, 8), (1536, 8), (2560, 1), (3072, 7)]
  | 1, 2, 3 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 4), (592, 5), (1168, 1), (2320, 3), (513, 3), (1025, 4), (2049, 5), (514, 1), (1026, 5), (2050, 2), (516, 4), (1028, 2), (2052, 1), (264, 1), (48, 4), (1056, 7), (2080, 6), (2112, 0), (640, 0), (768, 8), (1280, 0), (1536, 6), (2560, 7), (3072, 8)]
  | 1, 3, 0 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 1), (592, 5), (1296, 1), (2096, 6), (513, 6), (1025, 4), (2049, 3), (514, 7), (1026, 6), (2050, 5), (516, 1), (1028, 2), (2052, 8), (264, 6), (144, 4), (1056, 0), (2112, 2), (640, 0), (1152, 5), (768, 3), (2304, 0), (1536, 8), (2560, 4), (3072, 7)]
  | 2, 0, 1 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 4), (656, 1), (1072, 4), (2128, 2), (513, 4), (1025, 5), (2049, 3), (514, 5), (1026, 2), (2050, 6), (516, 8), (1028, 7), (2052, 1), (264, 6), (272, 7), (2080, 0), (576, 0), (1152, 0), (768, 3), (1280, 1), (2304, 9), (1536, 6), (2560, 7), (3072, 8)]
  | 2, 0, 3 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 4), (656, 1), (1072, 4), (2320, 3), (513, 3), (1025, 5), (2049, 6), (514, 5), (1026, 7), (2050, 8), (516, 4), (1028, 8), (2052, 1), (264, 6), (80, 2), (2080, 0), (576, 0), (2112, 5), (1152, 0), (768, 8), (1280, 1), (1536, 6), (2560, 7), (3072, 2)]
  | 2, 3, 0 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 1), (656, 4), (1296, 1), (2096, 6), (513, 3), (1025, 6), (2049, 4), (514, 6), (1026, 5), (2050, 2), (516, 1), (1028, 2), (2052, 3), (264, 6), (80, 2), (1056, 4), (576, 7), (2112, 0), (1152, 0), (768, 0), (2304, 8), (1536, 8), (2560, 5), (3072, 7)]
  | 2, 3, 1 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 1), (656, 4), (1296, 1), (2128, 2), (513, 7), (1025, 5), (2049, 3), (514, 1), (1026, 6), (2050, 5), (516, 3), (1028, 2), (2052, 4), (264, 6), (48, 6), (1056, 4), (2080, 0), (576, 5), (1152, 0), (768, 0), (2304, 8), (1536, 8), (2560, 6), (3072, 7)]
  | 3, 0, 1 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 1), (784, 1), (1072, 4), (2128, 2), (513, 4), (1025, 5), (2049, 7), (514, 6), (1026, 2), (2050, 5), (516, 8), (1028, 1), (2052, 4), (264, 7), (144, 7), (2080, 6), (576, 0), (640, 5), (1152, 0), (1280, 6), (2304, 0), (1536, 7), (2560, 3), (3072, 8)]
  | 3, 2, 0 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 1), (784, 1), (1168, 5), (2096, 4), (513, 5), (1025, 4), (2049, 6), (514, 6), (1026, 1), (2050, 5), (516, 3), (1028, 8), (2052, 7), (264, 6), (80, 2), (1056, 6), (576, 0), (2112, 8), (640, 4), (1280, 0), (2304, 3), (1536, 7), (2560, 9), (3072, 2)]
  | 3, 2, 1 => [(31, 0), (97, 1), (385, 2), (162, 3), (322, 4), (292, 5), (196, 6), (552, 2), (1096, 3), (2184, 4), (784, 3), (1168, 1), (2128, 2), (513, 4), (1025, 6), (2049, 5), (514, 6), (1026, 5), (2050, 1), (516, 1), (1028, 2), (2052, 3), (264, 1), (48, 7), (1056, 4), (2080, 6), (576, 5), (640, 7), (1280, 0), (2304, 8), (1536, 8), (2560, 0), (3072, 7)]
  | _, _, _ => []

private def pat0Big (y0 y1 y2 : Fin 4) : List Nat :=
  [31,
    mkMask3 0 5 6, mkMask3 0 7 8,
    mkMask3 1 5 7, mkMask3 1 6 8,
    mkMask3 2 5 8, mkMask3 2 6 7,
    mkMask3 3 5 9, mkMask3 3 6 10, mkMask3 3 7 11,
    mkMask3 4 (5 + y0.val) 9, mkMask3 4 (5 + y1.val) 10, mkMask3 4 (5 + y2.val) 11]

private def pat0Mask (y0 y1 y2 : Fin 4) (k : Fin 13) : Nat :=
  match k.val with
  | 0 => 31
  | 1 => mkMask3 0 5 6
  | 2 => mkMask3 0 7 8
  | 3 => mkMask3 1 5 7
  | 4 => mkMask3 1 6 8
  | 5 => mkMask3 2 5 8
  | 6 => mkMask3 2 6 7
  | 7 => mkMask3 3 5 9
  | 8 => mkMask3 3 6 10
  | 9 => mkMask3 3 7 11
  | 10 => mkMask3 4 (5 + y0.val) 9
  | 11 => mkMask3 4 (5 + y1.val) 10
  | _ => mkMask3 4 (5 + y2.val) 11

private def pat0Valid (y0 y1 y2 : Fin 4) : Bool :=
  y0 != y1 && y0 != y2 && y1 != y2 && y0 != 0 && y1 != 1 && y2 != 2

private def pat0Lookup (y0 y1 y2 : Fin 4) (m : Nat) : Fin 12 :=
  match (pat0Table y0 y1 y2).find? (fun p => p.1 == m) with
  | some p => p.2
  | none => 0

private def pat0CheckOne (y0 y1 y2 : Fin 4) : Bool :=
  let t := pat0Table y0 y1 y2
  let big := pat0Big y0 y1 y2
  let proper := t.all fun pi =>
    t.all fun pj =>
      if pi.1 == pj.1 then true
      else if (pi.1 &&& pj.1) != 0 then pi.2 != pj.2 else true
  let hasBig := big.all fun m => t.any fun p => p.1 == m
  let hasPairs := (List.range 12).all fun i =>
    (List.range 12).all fun j =>
      if j <= i then true
      else
        let m := mkMask2 i j
        if big.any (fun bm => (bm &&& m) == m) then true
        else t.any fun p => p.1 == m
  proper && hasBig && hasPairs

private lemma pat0_all_ok :
    (List.finRange 4).all (fun y0 => (List.finRange 4).all fun y1 =>
      (List.finRange 4).all fun y2 =>
        !pat0Valid y0 y1 y2 || pat0CheckOne y0 y1 y2) = true := by
  decide +kernel

private lemma pat0Big_mem (y0 y1 y2 : Fin 4) (m : Nat) :
    m ∈ pat0Big y0 y1 y2 ↔ ∃ k : Fin 13, pat0Mask y0 y1 y2 k = m := by
  constructor
  · intro hm
    simp only [pat0Big, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [pat0Mask, pat0Big]

private lemma pat0_finalize {L S : Space} (hF : Frame L) (hc : CriticalCore L S)
    (e : Fin 12 ≃ Fin 12) (y0 y1 y2 : Fin 4) (hval : pat0Valid y0 y1 y2 = true)
    (blk : Fin 13 → Block)
    (hblk_mem : ∀ k : Fin 13, blk k ∈ E19HighPairs.Big L)
    (hblk_mask : ∀ k : Fin 13, bMask e (blk k) = pat0Mask y0 y1 y2 k)
    (hBig_card : (E19HighPairs.Big L).card = 13) : False := by
  have hchk : pat0CheckOne y0 y1 y2 = true := by
    have h1 := List.all_eq_true.mp pat0_all_ok y0 (List.mem_finRange y0)
    have h2 := List.all_eq_true.mp h1 y1 (List.mem_finRange y1)
    have h3 := List.all_eq_true.mp h2 y2 (List.mem_finRange y2)
    simp [hval] at h3
    exact h3
  have hparts : (pat0Table y0 y1 y2).all (fun pi => (pat0Table y0 y1 y2).all fun pj =>
      if pi.1 == pj.1 then true else if (pi.1 &&& pj.1) != 0 then pi.2 != pj.2 else true) = true ∧
      (pat0Big y0 y1 y2).all (fun m => (pat0Table y0 y1 y2).any fun p => p.1 == m) = true ∧
      (List.range 12).all (fun i => (List.range 12).all fun j =>
        if j <= i then true else
          let m := mkMask2 i j
          if (pat0Big y0 y1 y2).any (fun bm => (bm &&& m) == m) then true
          else (pat0Table y0 y1 y2).any fun p => p.1 == m) = true := by
    unfold pat0CheckOne at hchk
    simp only [Bool.and_eq_true] at hchk
    exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
  have hmask_inj : Function.Injective (pat0Mask y0 y1 y2) := by
    have hdec : (List.finRange 4).all (fun a0 => (List.finRange 4).all fun a1 =>
        (List.finRange 4).all fun a2 =>
          !pat0Valid a0 a1 a2 || (List.finRange 13).all fun i => (List.finRange 13).all fun j =>
            i == j || pat0Mask a0 a1 a2 i != pat0Mask a0 a1 a2 j) = true := by
      decide +kernel
    intro i j hij
    have h1 := List.all_eq_true.mp hdec y0 (List.mem_finRange y0)
    have h2 := List.all_eq_true.mp h1 y1 (List.mem_finRange y1)
    have h3 := List.all_eq_true.mp h2 y2 (List.mem_finRange y2)
    simp only [hval, Bool.not_true, Bool.false_or] at h3
    have h4 := List.all_eq_true.mp h3 i (List.mem_finRange i)
    have h5 := List.all_eq_true.mp h4 j (List.mem_finRange j)
    simp [hij] at h5
    exact h5
  have hblk_inj : Function.Injective blk := fun i j hij =>
    hmask_inj (by rw [← hblk_mask i, ← hblk_mask j, hij])
  have hBig_eq : (univ : Finset (Fin 13)).image blk = E19HighPairs.Big L :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun k _ => hblk_mem k)
      (by rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_fin, hBig_card])
  have hlookup (m : Nat) (hmem : (pat0Table y0 y1 y2).any (fun p => p.1 == m) = true) :
      (m, pat0Lookup y0 y1 y2 m) ∈ pat0Table y0 y1 y2 := by
    unfold pat0Lookup
    cases hf : (pat0Table y0 y1 y2).find? (fun p => p.1 == m) with
    | none =>
      obtain ⟨p, hp, hpm⟩ := List.any_eq_true.mp hmem
      exact (List.find?_eq_none.mp hf p hp hpm).elim
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq : p.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf)
      rcases p with ⟨m', c'⟩
      dsimp at hp_eq ⊢
      subst hp_eq
      exact hp_mem
  have hL_in_tbl (b : Block) (hb : b ∈ L) :
      (bMask e b, pat0Lookup y0 y1 y2 (bMask e b)) ∈ pat0Table y0 y1 y2 := by
    apply hlookup
    by_cases h3 : 3 ≤ b.card
    · have hbBig : b ∈ (univ : Finset (Fin 13)).image blk := hBig_eq.symm ▸ mem_filter.mpr ⟨hb, h3⟩
      obtain ⟨k, _, rfl⟩ := mem_image.mp hbBig
      rw [hblk_mask k]
      exact List.all_eq_true.mp hparts.2.1 _ ((pat0Big_mem y0 y1 y2 _).mpr ⟨k, rfl⟩)
    · have hb2 : b.card = 2 := by have := Frame.size hF b hb; omega
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hb2
      have hex_ne : (e x).val ≠ (e y).val := fun h => hxy (e.injective (Fin.ext h))
      have hpair_in (u v : Fin 12) (huv : (e u).val < (e v).val) (hmem : ({u, v} : Block) ∈ L) :
          (pat0Table y0 y1 y2).any (fun p => p.1 == bMask e {u, v}) = true := by
        have hbm : bMask e {u, v} = mkMask2 (e u).val (e v).val := by
          apply bMask_eq_of_iff (fun k hk => testBit_mkMask2_ge (e u).isLt (e v).isLt hk)
          intro i
          rw [testBit_mkMask2 (e u).isLt (e v).isLt i.isLt]
          simp only [mem_insert, mem_singleton]
          constructor
          · rintro (h | h)
            · left; apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
            · right; apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
          · rintro (h | h)
            · left; have := congrArg e h; rw [Equiv.apply_symm_apply] at this; exact congrArg Fin.val this
            · right; have := congrArg e h; rw [Equiv.apply_symm_apply] at this; exact congrArg Fin.val this
        rw [hbm]
        have h1 := List.all_eq_true.mp hparts.2.2 (e u).val (List.mem_range.mpr (e u).isLt)
        have h2 := List.all_eq_true.mp h1 (e v).val (List.mem_range.mpr (e v).isLt)
        have hnotle : ¬ ((e v).val ≤ (e u).val) := by omega
        rw [if_neg hnotle] at h2
        by_cases hany : (pat0Big y0 y1 y2).any (fun bm => (bm &&& mkMask2 (e u).val (e v).val) == mkMask2 (e u).val (e v).val) = true
        · exfalso
          obtain ⟨bm, hbm_in, hband⟩ := List.any_eq_true.mp hany
          obtain ⟨k, rfl⟩ := (pat0Big_mem y0 y1 y2 bm).mp hbm_in
          have hand_eq := beq_iff_eq.mp hband
          have hbit_u : (pat0Mask y0 y1 y2 k).testBit (e u).val = true := by
            have h' := congrArg (fun n => n.testBit (e u).val) hand_eq
            rw [Nat.testBit_and, (testBit_mkMask2 (e u).isLt (e v).isLt (e u).isLt).mpr (Or.inl rfl)] at h'
            simpa using h'
          have hbit_v : (pat0Mask y0 y1 y2 k).testBit (e v).val = true := by
            have h' := congrArg (fun n => n.testBit (e v).val) hand_eq
            rw [Nat.testBit_and, (testBit_mkMask2 (e u).isLt (e v).isLt (e v).isLt).mpr (Or.inr rfl)] at h'
            simpa using h'
          have hu_blk : u ∈ blk k := by
            have := (testBit_bMask e (blk k) (e u)).mp (by rw [hblk_mask k]; exact hbit_u)
            rwa [Equiv.symm_apply_apply] at this
          have hv_blk : v ∈ blk k := by
            have := (testBit_bMask e (blk k) (e v)).mp (by rw [hblk_mask k]; exact hbit_v)
            rwa [Equiv.symm_apply_apply] at this
          have huv_ne : u ≠ v := fun h => by rw [h] at huv; omega
          have hEq := frame_unique hF hmem (mem_filter.mp (hblk_mem k)).1 huv_ne
            (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hu_blk hv_blk
          have hc2 : ({u, v} : Block).card = 2 := card_pair huv_ne
          have hc3 : 3 ≤ (blk k).card := (mem_filter.mp (hblk_mem k)).2
          rw [← hEq, hc2] at hc3
          omega
        · rw [if_neg hany] at h2
          exact h2
      by_cases hlt : (e x).val < (e y).val
      · exact hpair_in x y hlt hb
      · rw [pair_comm] at hb ⊢
        exact hpair_in y x (by omega) hb
  apply CriticalCore.uncolorable hc
  refine ⟨fun b => pat0Lookup y0 y1 y2 (bMask e b), fun a ha b hb hne hi => ?_⟩
  have haL := CriticalCore.sub hc ha
  have hbL := CriticalCore.sub hc hb
  have hta := hL_in_tbl a haL
  have htb := hL_in_tbl b hbL
  have h1 := List.all_eq_true.mp hparts.1 _ hta
  have h2 := List.all_eq_true.mp h1 _ htb
  have hne_m : bMask e a ≠ bMask e b := fun h => hne (bMask_inj h)
  have hand : (bMask e a &&& bMask e b) ≠ 0 := bMask_and_ne_zero hi
  have hne_b : (bMask e a == bMask e b) = false := beq_false_of_ne hne_m
  have hand_b : ((bMask e a &&& bMask e b) != 0) = true := bne_iff_ne.mpr hand
  dsimp only at h2
  rw [if_neg (by simp [hne_b]), if_pos hand_b] at h2
  exact bne_iff_ne.mp h2

private def bTuple (bi : Fin 12) : Nat × Nat × Nat :=
  match bi.val with
  | 0 => (0, 1, 3)
  | 1 => (0, 1, 4)
  | 2 => (0, 3, 2)
  | 3 => (0, 3, 4)
  | 4 => (0, 4, 2)
  | 5 => (0, 4, 3)
  | 6 => (3, 1, 2)
  | 7 => (3, 1, 4)
  | 8 => (3, 4, 2)
  | 9 => (4, 1, 2)
  | 10 => (4, 1, 3)
  | 11 => (4, 3, 2)
  | _ => (0, 0, 0)
private def prEntry (bi : Fin 12) (idx : Fin 8) : Nat × Nat :=
  match bi.val, idx.val with
  | 0, 0 => (2, 6)
  | 0, 1 => (2, 7)
  | 0, 2 => (3, 5)
  | 0, 3 => (3, 8)
  | 0, 4 => (4, 5)
  | 0, 5 => (4, 6)
  | 0, 6 => (4, 7)
  | 0, 7 => (4, 8)
  | 1, 0 => (2, 6)
  | 1, 1 => (2, 7)
  | 1, 2 => (3, 5)
  | 1, 3 => (3, 6)
  | 1, 4 => (3, 7)
  | 1, 5 => (3, 8)
  | 1, 6 => (4, 5)
  | 1, 7 => (4, 8)
  | 2, 0 => (1, 6)
  | 2, 1 => (1, 8)
  | 2, 2 => (3, 5)
  | 2, 3 => (3, 7)
  | 2, 4 => (4, 5)
  | 2, 5 => (4, 6)
  | 2, 6 => (4, 7)
  | 2, 7 => (4, 8)
  | 3, 0 => (1, 6)
  | 3, 1 => (1, 8)
  | 3, 2 => (2, 6)
  | 3, 3 => (2, 7)
  | 3, 4 => (3, 5)
  | 3, 5 => (3, 7)
  | 3, 6 => (4, 5)
  | 3, 7 => (4, 8)
  | 4, 0 => (1, 6)
  | 4, 1 => (1, 8)
  | 4, 2 => (3, 5)
  | 4, 3 => (3, 6)
  | 4, 4 => (3, 7)
  | 4, 5 => (3, 8)
  | 4, 6 => (4, 5)
  | 4, 7 => (4, 7)
  | 5, 0 => (1, 6)
  | 5, 1 => (1, 8)
  | 5, 2 => (2, 6)
  | 5, 3 => (2, 7)
  | 5, 4 => (3, 5)
  | 5, 5 => (3, 8)
  | 5, 6 => (4, 5)
  | 5, 7 => (4, 7)
  | 6, 0 => (0, 7)
  | 6, 1 => (0, 8)
  | 6, 2 => (3, 5)
  | 6, 3 => (3, 6)
  | 6, 4 => (4, 5)
  | 6, 5 => (4, 6)
  | 6, 6 => (4, 7)
  | 6, 7 => (4, 8)
  | 7, 0 => (0, 7)
  | 7, 1 => (0, 8)
  | 7, 2 => (2, 6)
  | 7, 3 => (2, 7)
  | 7, 4 => (3, 5)
  | 7, 5 => (3, 6)
  | 7, 6 => (4, 5)
  | 7, 7 => (4, 8)
  | 8, 0 => (0, 7)
  | 8, 1 => (0, 8)
  | 8, 2 => (1, 6)
  | 8, 3 => (1, 8)
  | 8, 4 => (3, 5)
  | 8, 5 => (3, 6)
  | 8, 6 => (4, 5)
  | 8, 7 => (4, 7)
  | 9, 0 => (0, 7)
  | 9, 1 => (0, 8)
  | 9, 2 => (3, 5)
  | 9, 3 => (3, 6)
  | 9, 4 => (3, 7)
  | 9, 5 => (3, 8)
  | 9, 6 => (4, 5)
  | 9, 7 => (4, 6)
  | 10, 0 => (0, 7)
  | 10, 1 => (0, 8)
  | 10, 2 => (2, 6)
  | 10, 3 => (2, 7)
  | 10, 4 => (3, 5)
  | 10, 5 => (3, 8)
  | 10, 6 => (4, 5)
  | 10, 7 => (4, 6)
  | 11, 0 => (0, 7)
  | 11, 1 => (0, 8)
  | 11, 2 => (1, 6)
  | 11, 3 => (1, 8)
  | 11, 4 => (3, 5)
  | 11, 5 => (3, 7)
  | 11, 6 => (4, 5)
  | 11, 7 => (4, 6)
  | _, _ => (0, 0)
private def pat12Tree0 : WTree := (WTree.node 25373 17364829832 (WTree.node 17111 1348880008 (WTree.node 13079 20535723656 (WTree.node 9180 8865072776 (WTree.node 9052 8865072776 (WTree.node 8990 25910724232 (WTree.leaf 8989 17320789640) WTree.nil) (WTree.leaf 9054 26044941960)) (WTree.node 13077 20535723656 (WTree.node 9182 26044941960 (WTree.leaf 9181 8861140616) WTree.nil) (WTree.leaf 13078 3406186120))) (WTree.node 17053 17320789640 (WTree.node 13269 18308548232 (WTree.node 13143 1346782856 (WTree.leaf 13142 27112392328) WTree.nil) (WTree.leaf 13270 27112392328)) (WTree.node 17109 18528749192 (WTree.leaf 17054 2338735752) (WTree.leaf 17110 1130776200)))) (WTree.node 17821 17203349128 (WTree.node 17366 1399211656 (WTree.node 17246 2472953480 (WTree.node 17239 1348880008 (WTree.leaf 17238 1399211656) WTree.nil) (WTree.leaf 17365 18310645384)) (WTree.node 17374 26041009800 (WTree.leaf 17373 8865334920) (WTree.leaf 17758 2439399048))) (WTree.node 25301 18304353928 (WTree.node 25244 25954764424 (WTree.node 17886 27970389640 (WTree.leaf 17885 10761160328) WTree.nil) (WTree.leaf 25245 17364829832)) (WTree.node 25365 20586055304 (WTree.leaf 25303 18304353928) (WTree.leaf 25367 20586055304))))) (WTree.node 29526 27112392328 (WTree.node 29340 28051916424 (WTree.node 25565 8909375112 (WTree.node 25557 12130600584 (WTree.node 25436 8909112968 (WTree.leaf 25431 1348880008) WTree.nil) (WTree.leaf 25564 8909112968)) (WTree.node 26076 26055427720 (WTree.leaf 25948 26055427720) (WTree.leaf 26077 8875820680))) (WTree.node 29461 20535723656 (WTree.node 29397 18522457736 (WTree.node 29342 28051916424 (WTree.leaf 29341 10872309384) WTree.nil) (WTree.leaf 29398 27112392328)) (WTree.node 29469 11140744840 (WTree.leaf 29462 3410380424) (WTree.leaf 29470 28051916424)))) (WTree.node 50653 10760636040 (WTree.node 30108 25791186568 (WTree.node 30044 28202911368 (WTree.node 29534 28186134152 (WTree.leaf 29532 11006264968) WTree.nil) (WTree.leaf 30046 28202911368)) (WTree.node 50526 26090817160 (WTree.leaf 30109 11157522056) (WTree.leaf 50589 17233233544))) (WTree.node 62812 28203435656 (WTree.node 54748 27936310920 (WTree.node 54684 25789613704 (WTree.leaf 50654 27969865352) WTree.nil) (WTree.leaf 54750 27936310920)) (WTree.node 62876 25791710856 (WTree.leaf 62814 25958696584) (WTree.leaf 62877 9013708424))))))
private def pat12Tree1 : WTree := (WTree.node 21222 12080006792 (WTree.node 17070 28102248072 (WTree.node 9182 11012556424 (WTree.node 9055 1349142152 (WTree.node 8942 8865072776 (WTree.node 8935 17505339016 (WTree.leaf 8934 8915404424) WTree.nil) (WTree.leaf 9054 10794452616)) (WTree.node 9119 2288404104 (WTree.node 9063 3492431496 (WTree.leaf 9062 8915404424) WTree.nil) (WTree.leaf 9127 17371121288))) (WTree.node 10222 10761160328 (WTree.node 10151 17354344072 (WTree.node 9198 8865072776 (WTree.leaf 9190 8646968968) WTree.nil) (WTree.leaf 10214 8630191752)) (WTree.node 17054 28102248072 (WTree.leaf 10734 27970389640) (WTree.leaf 17055 2332444296)))) (WTree.node 17390 10788161160 (WTree.node 17247 1393182344 (WTree.node 17239 1392920200 (WTree.node 17134 8865072776 (WTree.leaf 17111 1392920200) WTree.nil) (WTree.leaf 17246 27162986120)) (WTree.node 17311 2332444296 (WTree.leaf 17303 3406186120) (WTree.leaf 17374 10788161160))) (WTree.node 21151 18656937608 (WTree.node 18414 10754868872 (WTree.node 17902 27934475912 (WTree.leaf 17886 27934475912) WTree.nil) (WTree.leaf 21150 28051916424)) (WTree.node 21159 20535723656 (WTree.leaf 21158 25958958728) (WTree.leaf 21207 18522457736))))) (WTree.node 29342 28051916424 (WTree.node 22439 20569278088 (WTree.node 21470 11006264968 (WTree.node 21407 18388502152 (WTree.node 21399 20535723656 (WTree.leaf 21223 20669941384) WTree.nil) (WTree.leaf 21415 20535723656)) (WTree.node 21982 28202911368 (WTree.leaf 21478 12080006792) (WTree.leaf 21990 25791186568))) (WTree.node 25319 3496363656 (WTree.node 25255 3362145928 (WTree.node 25247 2288404104 (WTree.leaf 22502 12097046152) WTree.nil) (WTree.leaf 25303 1348880008)) (WTree.node 25439 1344947848 (WTree.leaf 25431 1348880008) (WTree.leaf 25447 3496363656)))) (WTree.node 42990 10760636040 (WTree.node 29534 10792355464 (WTree.node 29414 12080006792 (WTree.node 29358 28051916424 (WTree.leaf 29350 25954764424) WTree.nil) (WTree.leaf 29422 8862975624)) (WTree.node 42919 3659679368 (WTree.leaf 29542 12080006792) (WTree.leaf 42982 25806390920))) (WTree.node 54750 28203435656 (WTree.node 46574 10789996168 (WTree.node 46566 8643298952 (WTree.leaf 43502 27969865352) WTree.nil) (WTree.leaf 47598 10789996168)) (WTree.node 55207 3644999304 (WTree.leaf 54758 25791710856) (WTree.leaf 55270 11832280712))))))
private def pat12Tree2 : WTree := (WTree.node 25367 4502992008 (WTree.node 17111 1149645960 (WTree.node 13079 4496700552 (WTree.node 9116 9001383048 (WTree.node 9052 9001383048 (WTree.node 8991 34502751368 (WTree.leaf 8989 25912816776) WTree.nil) (WTree.leaf 9055 34771186824)) (WTree.node 13077 30199395464 (WTree.node 9119 34771186824 (WTree.leaf 9117 8995615880) WTree.nil) (WTree.leaf 13078 30199395464))) (WTree.node 17053 25912816776 (WTree.node 13205 26917352584 (WTree.node 13143 35836540040 (WTree.leaf 13142 1483093128) WTree.nil) (WTree.leaf 13207 35836540040)) (WTree.node 17109 27254994056 (WTree.leaf 17055 3431347336) (WTree.leaf 17110 1485190280)))) (WTree.node 17821 11837256840 (WTree.node 17303 1552299144 (WTree.node 17247 3699782792 (WTree.node 17239 1552299144 (WTree.leaf 17238 1485190280) WTree.nil) (WTree.leaf 17301 26919449736)) (WTree.node 17311 34765419656 (WTree.leaf 17309 9001907336) (WTree.leaf 17759 3649451144))) (WTree.node 25247 37715588232 (WTree.node 25244 37715588232 (WTree.node 17885 25795376264 (WTree.leaf 17823 37651100808) WTree.nil) (WTree.leaf 25245 11946308744)) (WTree.node 25303 35836540040 (WTree.leaf 25301 27246605448) (WTree.leaf 25365 30199395464))))) (WTree.node 29532 9060103304 (WTree.node 26077 12365739144 (WTree.node 25439 37984023688 (WTree.node 25431 35836540040 (WTree.node 25375 37715588232 (WTree.leaf 25373 12348961928) WTree.nil) (WTree.leaf 25436 12214219912)) (WTree.node 25951 38000800904 (WTree.leaf 25948 38000800904) (WTree.leaf 26076 34383213704))) (WTree.node 29461 30266504328 (WTree.node 29397 26911061128 (WTree.node 29341 25971537032 (WTree.leaf 29340 34561471624) WTree.nil) (WTree.leaf 29398 26911061128)) (WTree.node 29469 25971537032 (WTree.leaf 29462 30266504328) (WTree.leaf 29526 1485190280)))) (WTree.node 50591 37650314376 (WTree.node 30108 34779575432 (WTree.node 29597 9060627592 (WTree.node 29596 9060103304 (WTree.leaf 29589 13355594888) WTree.nil) (WTree.leaf 30044 34779575432)) (WTree.node 50527 34831742088 (WTree.leaf 30109 9010295944) (WTree.leaf 50589 11836470408))) (WTree.node 58716 38001587336 (WTree.node 54687 37599982728 (WTree.node 54684 37599982728 (WTree.leaf 50653 25840202888) WTree.nil) (WTree.leaf 54748 34379805832)) (WTree.node 58844 34384000136 (WTree.leaf 58719 34567500936) (WTree.leaf 58845 9150018696))))))
private def pat12Tree3 : WTree := (WTree.node 25327 4370838664 (WTree.node 17758 34916643976 (WTree.node 13735 4496667784 (WTree.node 13143 35971511432 (WTree.node 13079 4496667784 (WTree.node 12975 3423483016 (WTree.node 12974 13422146696 (WTree.leaf 12967 35970725000) WTree.nil) (WTree.node 13078 13422146696 (WTree.leaf 13077 35568858248) WTree.nil)) (WTree.node 13140 13422146696 (WTree.node 13103 4496667784 (WTree.leaf 13102 34502718600) WTree.nil) (WTree.leaf 13142 13422146696))) (WTree.node 13223 4496667784 (WTree.node 13205 35568858248 (WTree.node 13204 13422146696 (WTree.leaf 13159 35970725000) WTree.nil) (WTree.leaf 13207 4496667784)) (WTree.node 13615 4496667784 (WTree.node 13614 12365739144 (WTree.leaf 13231 4496667784) WTree.nil) (WTree.leaf 13671 1628550280)))) (WTree.node 17134 9135568008 (WTree.node 17070 9135568008 (WTree.node 14830 34385278088 (WTree.node 13806 12952384648 (WTree.leaf 13743 4496667784) WTree.nil) (WTree.node 17055 34905371784 (WTree.leaf 17054 9135568008) WTree.nil)) (WTree.node 17110 12960773256 (WTree.node 17109 1613870216 (WTree.leaf 17071 34905371784) WTree.nil) (WTree.leaf 17111 4370838664))) (WTree.node 17247 4370838664 (WTree.node 17239 4370838664 (WTree.node 17238 12960773256 (WTree.leaf 17135 34905371784) WTree.nil) (WTree.leaf 17246 12960773256)) (WTree.node 17311 34502718600 (WTree.node 17303 4505056392 (WTree.leaf 17301 4437947528) WTree.nil) (WTree.leaf 17327 34502718600))))) (WTree.node 21399 4496667784 (WTree.node 21159 35970725000 (WTree.node 18351 34569827464 (WTree.node 17839 34569827464 (WTree.node 17823 34569827464 (WTree.leaf 17759 4315001992) WTree.nil) (WTree.node 17902 8665805960 (WTree.leaf 17886 8665805960) WTree.nil)) (WTree.node 21150 9135568008 (WTree.node 21148 9135568008 (WTree.leaf 18414 8665805960) WTree.nil) (WTree.leaf 21151 34905371784))) (WTree.node 21270 13422146696 (WTree.node 21207 4370838664 (WTree.node 21206 12960773256 (WTree.leaf 21204 12960773256) WTree.nil) (WTree.leaf 21223 35970725000)) (WTree.node 21279 4496667784 (WTree.node 21278 13422146696 (WTree.leaf 21271 4496667784) WTree.nil) (WTree.leaf 21396 13422146696)))) (WTree.node 21982 8665805960 (WTree.node 21791 34569827464 (WTree.node 21415 4496667784 (WTree.node 21407 4496667784 (WTree.leaf 21404 13422146696) WTree.nil) (WTree.leaf 21790 34569827464)) (WTree.node 21927 4496667784 (WTree.node 21919 34569827464 (WTree.leaf 21916 13439710344) WTree.nil) (WTree.leaf 21980 8665805960))) (WTree.node 25263 34497213576 (WTree.node 25247 34497213576 (WTree.node 25244 9135568008 (WTree.leaf 22439 4496667784) WTree.nil) (WTree.leaf 25255 4499321992)) (WTree.node 25303 4370838664 (WTree.node 25301 1613870216 (WTree.leaf 25300 12960773256) WTree.nil) (WTree.leaf 25319 1149613192)))))) (WTree.node 42798 34563273864 (WTree.node 29397 26911585416 (WTree.node 25903 4505056392 (WTree.node 25431 4370838664 (WTree.node 25375 4505056392 (WTree.node 25367 4505056392 (WTree.leaf 25365 4437947528) WTree.nil) (WTree.node 25428 13430535304 (WTree.leaf 25391 4505056392) WTree.nil)) (WTree.node 25447 1149613192 (WTree.node 25439 4370838664 (WTree.leaf 25436 9135568008) WTree.nil) (WTree.leaf 25887 34916643976))) (WTree.node 26415 4437947528 (WTree.node 25959 1149613192 (WTree.node 25951 4315001992 (WTree.leaf 25948 34782196872) WTree.nil) (WTree.leaf 26076 8665805960)) (WTree.node 29358 9135568008 (WTree.node 29342 9135568008 (WTree.leaf 29340 9135568008) WTree.nil) (WTree.leaf 29396 12952384648)))) (WTree.node 29534 12952384648 (WTree.node 29470 34561438856 (WTree.node 29461 4496667784 (WTree.node 29422 12952384648 (WTree.leaf 29398 12952384648) WTree.nil) (WTree.leaf 29462 13430535304)) (WTree.node 29526 12952384648 (WTree.node 29524 12952384648 (WTree.leaf 29486 34561438856) WTree.nil) (WTree.leaf 29532 12952384648))) (WTree.node 29998 34561438856 (WTree.node 29596 34561438856 (WTree.node 29589 4496667784 (WTree.leaf 29588 35635737736) WTree.nil) (WTree.leaf 29982 34561438856)) (WTree.node 30108 34561438856 (WTree.node 30046 12902839432 (WTree.leaf 30044 12902839432) WTree.nil) (WTree.leaf 30510 34561438856))))) (WTree.node 54558 34569565320 (WTree.node 46574 9152083080 (WTree.node 46382 9152083080 (WTree.node 42927 34563273864 (WTree.node 42919 4432442504 (WTree.leaf 42799 34563273864) WTree.nil) (WTree.node 43502 34379773064 (WTree.leaf 42990 13423981704) WTree.nil)) (WTree.node 46503 1628550280 (WTree.node 46439 35458757768 (WTree.leaf 46383 34921886856) WTree.nil) (WTree.leaf 46511 4849775752))) (WTree.node 50607 34569565320 (WTree.node 50527 34915595400 (WTree.node 50526 34915595400 (WTree.leaf 47598 11879462024) WTree.nil) (WTree.leaf 50591 34569565320)) (WTree.node 51119 34569565320 (WTree.node 50670 9152083080 (WTree.leaf 50654 9152083080) WTree.nil) (WTree.leaf 51182 34430104712)))) (WTree.node 58716 12910179464 (WTree.node 54748 9152083080 (WTree.node 54687 34569565320 (WTree.node 54684 9152083080 (WTree.leaf 54559 34569565320) WTree.nil) (WTree.leaf 54695 1628550280)) (WTree.node 58655 34915595400 (WTree.node 55207 4497454216 (WTree.leaf 54750 9152083080) WTree.nil) (WTree.leaf 58671 34915595400))) (WTree.node 83887 34569827464 (WTree.node 58844 34915595400 (WTree.node 58727 4315001992 (WTree.leaf 58719 34915595400) WTree.nil) (WTree.leaf 59183 3761386632)) (WTree.node 91951 4437947528 (WTree.node 87975 4496667784 (WTree.leaf 83950 8665805960) WTree.nil) (WTree.leaf 96046 34561438856)))))))
private def pat12Tree4 : WTree := (WTree.node 21222 9001383048 (WTree.node 17070 34567763080 (WTree.node 9182 12222608520 (WTree.node 8991 1485714568 (WTree.node 8943 26248361096 (WTree.node 8942 9068491912 (WTree.leaf 8934 9001383048) WTree.nil) (WTree.leaf 8990 11887064200)) (WTree.node 9119 3364238472 (WTree.node 9007 4700648584 (WTree.leaf 9006 9068491912) WTree.nil) (WTree.leaf 9135 25979925640))) (WTree.node 10222 8649061512 (WTree.node 10159 25963148424 (WTree.node 9198 8665838728 (WTree.leaf 9190 9001383048) WTree.nil) (WTree.leaf 10214 11837256840)) (WTree.node 17054 37715588232 (WTree.leaf 10671 30604670088) (WTree.leaf 17055 27381347464)))) (WTree.node 17390 13287961736 (WTree.node 17303 30199395464 (WTree.node 17134 13287961736 (WTree.node 17111 27246605448 (WTree.leaf 17071 30199395464) WTree.nil) (WTree.leaf 17135 30467830920)) (WTree.node 17327 30199395464 (WTree.leaf 17311 26978694280) (WTree.leaf 17374 12214219912))) (WTree.node 21150 37782697096 (WTree.node 18351 30249727112 (WTree.node 17902 34383213704 (WTree.leaf 17886 38000800904) WTree.nil) (WTree.leaf 18414 13305263240)) (WTree.node 21158 37782697096 (WTree.leaf 21151 3422958728) (WTree.leaf 21207 1543910536))))) (WTree.node 29342 37715588232 (WTree.node 21990 37598147720 (WTree.node 21407 3422958728 (WTree.node 21279 1544434824 (WTree.node 21278 35904173192 (WTree.leaf 21271 1543910536) WTree.nil) (WTree.leaf 21399 4496700552)) (WTree.node 21478 11878675592 (WTree.leaf 21470 11878675592) (WTree.leaf 21982 37598147720))) (WTree.node 25327 4706415752 (WTree.node 25263 4437980296 (WTree.node 25247 3364238472 (WTree.leaf 22502 11828868232) WTree.nil) (WTree.leaf 25303 1485190280)) (WTree.node 25375 1479423112 (WTree.leaf 25367 1485190280) (WTree.leaf 25391 4706415752)))) (WTree.node 42990 34413360264 (WTree.node 29470 11884967048 (WTree.node 29414 8999285896 (WTree.node 29358 34561471624 (WTree.leaf 29350 37715588232) WTree.nil) (WTree.leaf 29422 13287961736)) (WTree.node 42927 4884411528 (WTree.leaf 29486 13287961736) (WTree.leaf 42982 11836470408))) (WTree.node 50654 38001587336 (WTree.node 46574 8660333704 (WTree.node 46566 11880510600 (WTree.leaf 43439 30603883656) WTree.nil) (WTree.leaf 47535 30201230472)) (WTree.node 51119 4855051400 (WTree.leaf 50670 34384000136) (WTree.leaf 51182 12908115080))))))
private def pat12Tree5 : WTree := (WTree.node 25365 4505056392 (WTree.node 17390 8665805960 (WTree.node 13735 27398124680 (WTree.node 13207 35568858248 (WTree.node 13079 35568858248 (WTree.node 12975 25972061320 (WTree.node 12974 13422146696 (WTree.leaf 12967 35970725000) WTree.nil) (WTree.node 13078 13422146696 (WTree.leaf 13077 4496667784) WTree.nil)) (WTree.node 13204 13422146696 (WTree.node 13103 34561438856 (WTree.leaf 13102 34561438856) WTree.nil) (WTree.leaf 13205 4496667784))) (WTree.node 13270 13422146696 (WTree.node 13268 13422146696 (WTree.node 13231 34561438856 (WTree.leaf 13223 4437947528) WTree.nil) (WTree.leaf 13269 35971511432)) (WTree.node 13615 34561438856 (WTree.node 13614 34561438856 (WTree.leaf 13294 13422146696) WTree.nil) (WTree.leaf 13671 35500962952)))) (WTree.node 17134 8665805960 (WTree.node 17070 34564093064 (WTree.node 14830 34385278088 (WTree.node 13806 9144743048 (WTree.leaf 13743 34561438856) WTree.nil) (WTree.node 17054 9135568008 (WTree.leaf 17053 34497213576) WTree.nil)) (WTree.node 17110 12960773256 (WTree.node 17109 4370838664 (WTree.leaf 17071 4432442504) WTree.nil) (WTree.leaf 17111 1613870216))) (WTree.node 17327 34569827464 (WTree.node 17303 4437947528 (WTree.node 17301 4505056392 (WTree.leaf 17135 34435609736) WTree.nil) (WTree.leaf 17309 4505056392)) (WTree.node 17373 4370838664 (WTree.node 17366 13430535304 (WTree.leaf 17365 4370838664) WTree.nil) (WTree.leaf 17374 9135568008))))) (WTree.node 21415 4496667784 (WTree.node 21204 12952384648 (WTree.node 17902 8665805960 (WTree.node 17839 34569827464 (WTree.node 17821 34916643976 (WTree.leaf 17758 8665805960) WTree.nil) (WTree.node 17886 34782196872 (WTree.leaf 17885 4315001992) WTree.nil)) (WTree.node 21150 9135568008 (WTree.node 21148 9135568008 (WTree.leaf 18351 34502718600) WTree.nil) (WTree.leaf 21159 1619375240))) (WTree.node 21271 4496667784 (WTree.node 21223 35500962952 (WTree.node 21207 26911585416 (WTree.leaf 21206 12952384648) WTree.nil) (WTree.leaf 21270 35635737736)) (WTree.node 21399 4496667784 (WTree.node 21396 13430535304 (WTree.leaf 21278 34561438856) WTree.nil) (WTree.leaf 21404 34561438856)))) (WTree.node 22439 4496667784 (WTree.node 21790 34561438856 (WTree.node 21468 12952384648 (WTree.node 21462 12952384648 (WTree.leaf 21460 12952384648) WTree.nil) (WTree.leaf 21470 12952384648)) (WTree.node 21980 12902839432 (WTree.node 21927 4496667784 (WTree.leaf 21916 34561438856) WTree.nil) (WTree.leaf 21982 12902839432))) (WTree.node 25300 12960773256 (WTree.node 25255 1619375240 (WTree.node 25245 34905371784 (WTree.leaf 25244 9135568008) WTree.nil) (WTree.leaf 25263 4840600712)) (WTree.node 25319 1619375240 (WTree.node 25303 1613870216 (WTree.leaf 25301 4370838664) WTree.nil) (WTree.leaf 25327 4840600712)))))) (WTree.node 42798 34497213576 (WTree.node 29397 4370838664 (WTree.node 25959 1149613192 (WTree.node 25564 12960773256 (WTree.node 25391 4437947528 (WTree.node 25373 34502718600 (WTree.leaf 25367 4437947528) WTree.nil) (WTree.node 25557 4370838664 (WTree.leaf 25556 12960773256) WTree.nil)) (WTree.node 25903 4505056392 (WTree.node 25885 34569827464 (WTree.leaf 25565 4370838664) WTree.nil) (WTree.leaf 25948 8665805960))) (WTree.node 29340 9135568008 (WTree.node 26415 4505056392 (WTree.node 26077 4315001992 (WTree.leaf 26076 34916643976) WTree.nil) (WTree.leaf 26471 1149613192)) (WTree.node 29358 13422146696 (WTree.node 29342 9135568008 (WTree.leaf 29341 34905371784) WTree.nil) (WTree.leaf 29396 12960773256)))) (WTree.node 29596 13422146696 (WTree.node 29469 4496667784 (WTree.node 29461 4496667784 (WTree.node 29422 13422146696 (WTree.leaf 29398 12960773256) WTree.nil) (WTree.leaf 29462 13422146696)) (WTree.node 29588 13422146696 (WTree.node 29486 34561438856 (WTree.leaf 29470 13422146696) WTree.nil) (WTree.leaf 29589 4496667784))) (WTree.node 30044 8665805960 (WTree.node 29982 13439710344 (WTree.node 29981 34569827464 (WTree.leaf 29597 4496667784) WTree.nil) (WTree.leaf 29998 34561438856)) (WTree.node 30109 34569827464 (WTree.node 30108 34569827464 (WTree.leaf 30046 8665805960) WTree.nil) (WTree.leaf 30510 34561438856))))) (WTree.node 58671 4504794248 (WTree.node 46574 12910179464 (WTree.node 46382 9144743048 (WTree.node 42919 4498502792 (WTree.node 42855 35972560008 (WTree.leaf 42799 4498502792) WTree.nil) (WTree.node 43502 34379773064 (WTree.leaf 42927 4498502792) WTree.nil)) (WTree.node 46503 1635890312 (WTree.node 46439 1635890312 (WTree.leaf 46383 34914546824) WTree.nil) (WTree.leaf 46511 4857115784))) (WTree.node 50653 34915595400 (WTree.node 50589 34915595400 (WTree.node 50526 34915595400 (WTree.leaf 47598 34780361864) WTree.nil) (WTree.leaf 50607 4850824328)) (WTree.node 51119 26309964936 (WTree.node 50670 34379773064 (WTree.leaf 50654 12910179464) WTree.nil) (WTree.leaf 58653 34569565320)))) (WTree.node 62812 9152083080 (WTree.node 59183 4504794248 (WTree.node 58844 34915595400 (WTree.node 58727 1635890312 (WTree.leaf 58716 9152083080) WTree.nil) (WTree.leaf 58845 34915595400)) (WTree.node 62750 9152083080 (WTree.node 62749 34569565320 (WTree.leaf 59239 4365333640) WTree.nil) (WTree.leaf 62766 9144743048))) (WTree.node 83887 34502718600 (WTree.node 62877 34569565320 (WTree.node 62876 34569565320 (WTree.leaf 62814 9152083080) WTree.nil) (WTree.leaf 63278 34562225288)) (WTree.node 92007 1149613192 (WTree.node 91951 4505056392 (WTree.leaf 87975 4496667784) WTree.nil) (WTree.leaf 96046 34561438856)))))))
private def pat12Tree6 : WTree := (WTree.node 21271 13227406400 (WTree.node 17111 10947802176 (WTree.node 13079 13223212096 (WTree.node 9055 35861967936 (WTree.node 9052 18682098752 (WTree.node 8991 35727750208 (WTree.leaf 8990 27137815616) WTree.nil) (WTree.leaf 9054 18678166592)) (WTree.node 13077 30352749632 (WTree.node 9119 35861967936 (WTree.leaf 9116 18682098752) WTree.nil) (WTree.leaf 13078 30352749632))) (WTree.node 17054 27137815616 (WTree.node 13205 11163808832 (WTree.node 13143 36929418304 (WTree.leaf 13142 28125574208) WTree.nil) (WTree.leaf 13207 36929418304)) (WTree.node 17109 11165905984 (WTree.leaf 17055 12155761728) (WTree.leaf 17110 28345775168)))) (WTree.node 17759 37787415616 (WTree.node 17301 11165905984 (WTree.node 17246 18682360896 (WTree.node 17239 11216237632 (WTree.leaf 17238 28127671360) WTree.nil) (WTree.leaf 17247 35858035776)) (WTree.node 17311 12289979456 (WTree.leaf 17303 11216237632) (WTree.leaf 17758 20578186304))) (WTree.node 21151 37868942400 (WTree.node 21148 37868942400 (WTree.node 17886 27020375104 (WTree.leaf 17823 12256425024) WTree.nil) (WTree.leaf 21150 20689335360)) (WTree.node 21207 36929418304 (WTree.leaf 21206 28339483712) (WTree.leaf 21270 30352749632))))) (WTree.node 29532 18726138944 (WTree.node 21982 20974548032 (WTree.node 21407 38003160128 (WTree.node 21399 36929418304 (WTree.node 21279 37868942400 (WTree.leaf 21278 20957770816) WTree.nil) (WTree.leaf 21404 20823290944)) (WTree.node 21919 38019937344 (WTree.leaf 21916 38019937344) (WTree.leaf 21980 35608212544))) (WTree.node 29461 30403081280 (WTree.node 29397 28121379904 (WTree.node 29342 27181855808 (WTree.leaf 29340 35771790400) WTree.nil) (WTree.leaf 29398 28121379904)) (WTree.node 29470 27181855808 (WTree.leaf 29462 30403081280) (WTree.leaf 29526 21947626560)))) (WTree.node 50591 35907843136 (WTree.node 30046 18692846656 (WTree.node 29596 18726138944 (WTree.node 29589 11165905984 (WTree.leaf 29534 18726401088) WTree.nil) (WTree.leaf 30044 35872453696)) (WTree.node 50526 20577662016 (WTree.leaf 30108 35872453696) (WTree.leaf 50527 37786891328))) (WTree.node 54750 18830734400 (WTree.node 54687 35775722560 (WTree.node 54684 38020461632 (WTree.leaf 50654 27050259520) WTree.nil) (WTree.leaf 54748 35608736832)) (WTree.node 58719 37753336896 (WTree.leaf 58716 37753336896) (WTree.leaf 58844 35606639680))))))
private def pat12Tree7 : WTree := (WTree.node 25327 35724047424 (WTree.node 17821 37066224704 (WTree.node 10151 13223179328 (WTree.node 9055 37064127552 (WTree.node 8991 13223179328 (WTree.node 8943 12149732416 (WTree.node 8942 22031217728 (WTree.leaf 8935 37063603264) WTree.nil) (WTree.node 8990 22031217728 (WTree.leaf 8989 36795692096) WTree.nil)) (WTree.node 9052 22031217728 (WTree.node 9007 13223179328 (WTree.leaf 9006 35727717440) WTree.nil) (WTree.leaf 9054 22031217728))) (WTree.node 9127 13223179328 (WTree.node 9117 36795692096 (WTree.node 9116 22031217728 (WTree.leaf 9063 37063603264) WTree.nil) (WTree.leaf 9119 13223179328)) (WTree.node 10031 13223179328 (WTree.node 10030 20974548032 (WTree.leaf 9135 13223179328) WTree.nil) (WTree.leaf 10087 11311100992)))) (WTree.node 17134 18816283712 (WTree.node 17055 13095253056 (WTree.node 10734 35610276928 (WTree.node 10222 21678896192 (WTree.leaf 10159 13223179328) WTree.nil) (WTree.node 17054 21685187648 (WTree.leaf 17053 11296420928) WTree.nil)) (WTree.node 17110 18816283712 (WTree.node 17071 35996152896 (WTree.leaf 17070 18816283712) WTree.nil) (WTree.leaf 17111 35996152896))) (WTree.node 17247 13095253056 (WTree.node 17239 13095253056 (WTree.node 17238 21685187648 (WTree.leaf 17135 35996152896) WTree.nil) (WTree.leaf 17246 21685187648)) (WTree.node 17311 13229470784 (WTree.node 17309 13179139136 (WTree.leaf 17303 35727717440) WTree.nil) (WTree.leaf 17327 35727717440))))) (WTree.node 21399 13223179328 (WTree.node 21159 37063603264 (WTree.node 18351 35778049088 (WTree.node 17885 37066224704 (WTree.node 17839 35778049088 (WTree.leaf 17823 13179139136) WTree.nil) (WTree.node 17902 18463962176 (WTree.leaf 17886 22037509184) WTree.nil)) (WTree.node 21150 21685187648 (WTree.node 21148 21685187648 (WTree.leaf 18414 18463962176) WTree.nil) (WTree.leaf 21151 13095253056))) (WTree.node 21270 22031217728 (WTree.node 21207 35996152896 (WTree.node 21206 18816283712 (WTree.leaf 21204 18816283712) WTree.nil) (WTree.leaf 21223 37063603264)) (WTree.node 21279 13223179328 (WTree.node 21278 22031217728 (WTree.leaf 21271 13223179328) WTree.nil) (WTree.leaf 21396 22031217728)))) (WTree.node 21982 22037509184 (WTree.node 21791 13179139136 (WTree.node 21415 13223179328 (WTree.node 21407 13223179328 (WTree.leaf 21404 22031217728) WTree.nil) (WTree.leaf 21790 36846023744)) (WTree.node 21927 13223179328 (WTree.node 21919 13179139136 (WTree.leaf 21916 22037509184) WTree.nil) (WTree.leaf 21980 22037509184))) (WTree.node 25255 10947769408 (WTree.node 25245 11296420928 (WTree.node 25244 21685187648 (WTree.leaf 22439 13223179328) WTree.nil) (WTree.leaf 25247 13095253056)) (WTree.node 25303 35724047424 (WTree.node 25300 18816283712 (WTree.leaf 25263 13095253056) WTree.nil) (WTree.leaf 25319 13225571392)))))) (WTree.node 42798 18832798784 (WTree.node 29396 18816283712 (WTree.node 25887 13179139136 (WTree.node 25431 13095253056 (WTree.node 25375 13229470784 (WTree.node 25373 13179139136 (WTree.leaf 25367 13229470784) WTree.nil) (WTree.node 25428 18816283712 (WTree.leaf 25391 13229470784) WTree.nil)) (WTree.node 25447 10947769408 (WTree.node 25439 13095253056 (WTree.leaf 25436 22037509184) WTree.nil) (WTree.leaf 25885 28476060736))) (WTree.node 26471 10947769408 (WTree.node 26077 37066224704 (WTree.node 26076 37066224704 (WTree.leaf 25903 13179139136) WTree.nil) (WTree.leaf 26415 13229470784)) (WTree.node 29342 21678896192 (WTree.node 29341 28121642048 (WTree.leaf 29340 21678896192) WTree.nil) (WTree.leaf 29358 21678896192)))) (WTree.node 29534 21678896192 (WTree.node 29470 22037509184 (WTree.node 29462 35771757632 (WTree.node 29422 18816283712 (WTree.leaf 29398 18816283712) WTree.nil) (WTree.leaf 29469 13223179328)) (WTree.node 29526 21678896192 (WTree.node 29524 21678896192 (WTree.leaf 29486 35771757632) WTree.nil) (WTree.leaf 29532 21678896192))) (WTree.node 29982 22031217728 (WTree.node 29597 13223179328 (WTree.node 29596 36845794368 (WTree.leaf 29588 35771757632) WTree.nil) (WTree.leaf 29981 36795692096)) (WTree.node 30109 36795692096 (WTree.node 30108 22031217728 (WTree.leaf 29998 35771757632) WTree.nil) (WTree.leaf 30510 35771757632))))) (WTree.node 54558 36801197120 (WTree.node 46574 22033052736 (WTree.node 43502 20605711424 (WTree.node 42919 11311100992 (WTree.node 42855 36683756608 (WTree.leaf 42799 36012667968) WTree.nil) (WTree.node 42990 18832798784 (WTree.leaf 42927 13458584640) WTree.nil)) (WTree.node 46503 13175469120 (WTree.node 46383 35773592640 (WTree.leaf 46382 35773592640) WTree.nil) (WTree.leaf 46511 35773592640))) (WTree.node 50653 37065438272 (WTree.node 50591 36801197120 (WTree.node 50589 37065438272 (WTree.leaf 47598 35606606912) WTree.nil) (WTree.leaf 50607 35777786944)) (WTree.node 51119 35777786944 (WTree.node 50670 35640161344 (WTree.leaf 50654 22037247040) WTree.nil) (WTree.leaf 51182 18832798784)))) (WTree.node 58671 12370195520 (WTree.node 54748 22037247040 (WTree.node 54687 36801197120 (WTree.node 54684 22037247040 (WTree.leaf 54559 36801197120) WTree.nil) (WTree.leaf 54695 13223703616)) (WTree.node 58653 36801197120 (WTree.node 55207 11311100992 (WTree.leaf 54750 22037247040) WTree.nil) (WTree.leaf 58655 37065438272))) (WTree.node 83887 13459895360 (WTree.node 59183 36008473664 (WTree.node 58845 37065438272 (WTree.leaf 58844 37065438272) WTree.nil) (WTree.leaf 59239 13058028608)) (WTree.node 92007 11316606016 (WTree.node 91951 13229208640 (WTree.leaf 83950 35606606912) WTree.nil) (WTree.leaf 96046 18827293760)))))))
private def pat12Tree8 : WTree := (WTree.node 21396 28513509952 (WTree.node 13270 28513509952 (WTree.node 10087 37908750912 (WTree.node 9117 20879876672 (WTree.node 9052 37925528128 (WTree.node 8991 38059745856 (WTree.node 8990 38059745856 (WTree.leaf 8989 20879876672) WTree.nil) (WTree.node 9007 37103444544 (WTree.leaf 9006 28513509952) WTree.nil)) (WTree.node 9063 37908750912 (WTree.node 9055 37925528128 (WTree.leaf 9054 37925528128) WTree.nil) (WTree.leaf 9116 38059745856))) (WTree.node 9181 13311292480 (WTree.node 9135 36986004032 (WTree.node 9127 20993647168 (WTree.leaf 9119 38059745856) WTree.nil) (WTree.leaf 9180 30388888128)) (WTree.node 10030 28513509952 (WTree.node 9198 28513509952 (WTree.leaf 9182 30388888128) WTree.nil) (WTree.leaf 10031 37103444544)))) (WTree.node 13103 36983906880 (WTree.node 12974 30407238208 (WTree.node 10222 28513509952 (WTree.node 10159 22067388992 (WTree.leaf 10151 20993647168) WTree.nil) (WTree.node 12967 37923430976 (WTree.leaf 10734 35876648000) WTree.nil)) (WTree.node 13079 36983906880 (WTree.node 13078 36983906880 (WTree.leaf 12975 27272033344) WTree.nil) (WTree.leaf 13102 36983906880))) (WTree.node 13204 36983906880 (WTree.node 13143 37103444544 (WTree.node 13142 30407238208 (WTree.leaf 13140 30407238208) WTree.nil) (WTree.leaf 13159 37923430976)) (WTree.node 13231 36983906880 (WTree.node 13223 28479992896 (WTree.leaf 13207 36983906880) WTree.nil) (WTree.leaf 13268 28513509952))))) (WTree.node 17366 28513509952 (WTree.node 17070 37101347392 (WTree.node 13806 30642119232 (WTree.node 13615 36983906880 (WTree.node 13614 36983906880 (WTree.leaf 13294 28513509952) WTree.nil) (WTree.node 13743 36983906880 (WTree.leaf 13735 21918491200) WTree.nil)) (WTree.node 17054 37923430976 (WTree.node 17053 37923430976 (WTree.leaf 14830 36833436224) WTree.nil) (WTree.leaf 17055 37923430976))) (WTree.node 17247 37923430976 (WTree.node 17239 37101347392 (WTree.node 17238 37101347392 (WTree.leaf 17071 37101347392) WTree.nil) (WTree.leaf 17246 37923430976)) (WTree.node 17311 38059745856 (WTree.node 17309 22068961856 (WTree.leaf 17303 36986004032) WTree.nil) (WTree.leaf 17327 36986004032)))) (WTree.node 18351 36986004032 (WTree.node 17823 38026191424 (WTree.node 17390 28513509952 (WTree.node 17374 30660993600 (WTree.leaf 17373 22068961856) WTree.nil) (WTree.leaf 17821 38158312000)) (WTree.node 17886 30644216384 (WTree.node 17885 38158312000 (WTree.leaf 17839 36986004032) WTree.nil) (WTree.leaf 17902 36850213440))) (WTree.node 21159 37908750912 (WTree.node 21150 30392558144 (WTree.node 21148 30392558144 (WTree.leaf 18414 28513509952) WTree.nil) (WTree.leaf 21151 37925528128)) (WTree.node 21278 38059745856 (WTree.node 21271 36986004032 (WTree.leaf 21270 36986004032) WTree.nil) (WTree.leaf 21279 38059745856)))))) (WTree.node 42798 35775722560 (WTree.node 25263 37101347392 (WTree.node 21916 30644216384 (WTree.node 21462 28513509952 (WTree.node 21407 38059745856 (WTree.node 21404 30660993600 (WTree.leaf 21399 36986004032) WTree.nil) (WTree.node 21460 28513509952 (WTree.leaf 21415 20993647168) WTree.nil)) (WTree.node 21790 38026191424 (WTree.node 21470 30660993600 (WTree.leaf 21468 30660993600) WTree.nil) (WTree.leaf 21791 38026191424))) (WTree.node 22439 20993647168 (WTree.node 21980 30644216384 (WTree.node 21927 21949948480 (WTree.leaf 21919 38026191424) WTree.nil) (WTree.leaf 21982 30644216384)) (WTree.node 25247 37923430976 (WTree.node 25245 37923430976 (WTree.leaf 25244 37923430976) WTree.nil) (WTree.leaf 25255 21801050688)))) (WTree.node 25556 37101347392 (WTree.node 25428 30392558144 (WTree.node 25375 22069486144 (WTree.node 25373 22068961856 (WTree.leaf 25367 37101347392) WTree.nil) (WTree.leaf 25391 37101347392)) (WTree.node 25439 37923430976 (WTree.node 25436 37923430976 (WTree.leaf 25431 37101347392) WTree.nil) (WTree.leaf 25447 21801050688))) (WTree.node 25903 27171370048 (WTree.node 25885 38026191424 (WTree.node 25565 22068961856 (WTree.leaf 25564 21903324224) WTree.nil) (WTree.leaf 25887 38158312000)) (WTree.node 26415 37101347392 (WTree.node 26077 38158312000 (WTree.leaf 26076 38158312000) WTree.nil) (WTree.leaf 26471 21801050688))))) (WTree.node 54750 30644478528 (WTree.node 50654 30644478528 (WTree.node 43502 36835271232 (WTree.node 42919 21949686336 (WTree.node 42855 20993647168 (WTree.leaf 42799 21949686336) WTree.nil) (WTree.node 42990 30405403200 (WTree.leaf 42927 21949686336) WTree.nil)) (WTree.node 50607 36986266176 (WTree.node 50591 21920326208 (WTree.leaf 50589 38158836288) WTree.nil) (WTree.leaf 50653 38158836288))) (WTree.node 54559 21920326208 (WTree.node 51182 28262113856 (WTree.node 51119 36986266176 (WTree.leaf 50670 28262113856) WTree.nil) (WTree.leaf 54558 38056075840)) (WTree.node 54695 21949686336 (WTree.node 54687 21920326208 (WTree.leaf 54684 30644478528) WTree.nil) (WTree.leaf 54748 30644478528)))) (WTree.node 62750 30640284224 (WTree.node 58844 38158836288 (WTree.node 58655 21920326208 (WTree.node 58653 13212464192 (WTree.leaf 55207 21949686336) WTree.nil) (WTree.leaf 58671 21920326208)) (WTree.node 59239 20745921088 (WTree.node 59183 21953880640 (WTree.leaf 58845 38158836288) WTree.nil) (WTree.leaf 62749 38022521408))) (WTree.node 83887 22068961856 (WTree.node 62877 38022521408 (WTree.node 62876 30640284224 (WTree.leaf 62766 36982071872) WTree.nil) (WTree.leaf 63278 36982071872)) (WTree.node 92007 20997317184 (WTree.node 91951 21953618496 (WTree.leaf 83950 36833436224) WTree.nil) (WTree.leaf 96046 28509839936)))))))
private def pat12Tree9 : WTree := (WTree.node 21222 36980012096 (WTree.node 12974 35775984704 (WTree.node 9182 18682098752 (WTree.node 8990 18682098752 (WTree.node 8942 18732430400 (WTree.node 8935 11166168128 (WTree.leaf 8934 20611478592) WTree.nil) (WTree.leaf 8943 13309457472)) (WTree.node 9127 12105430080 (WTree.node 9007 27322364992 (WTree.leaf 9006 18732430400) WTree.nil) (WTree.leaf 9135 27188147264))) (WTree.node 10671 27171370048 (WTree.node 10151 28211819584 (WTree.node 9198 18463994944 (WTree.leaf 9190 20829582400) WTree.nil) (WTree.leaf 10159 30623544384)) (WTree.node 12966 37868942400 (WTree.leaf 10734 18447217728) (WTree.leaf 12967 28473963584)))) (WTree.node 13294 21897032768 (WTree.node 13207 30352749632 (WTree.node 13102 21897032768 (WTree.node 13079 28339483712 (WTree.leaf 12975 30352749632) WTree.nil) (WTree.leaf 13103 30486967360)) (WTree.node 13231 30352749632 (WTree.leaf 13223 28205528128) (WTree.leaf 13286 20823290944))) (WTree.node 21150 37919274048 (WTree.node 14767 30386304064 (WTree.node 13806 35608212544 (WTree.leaf 13798 38019937344) WTree.nil) (WTree.leaf 14830 21914072128)) (WTree.node 21159 12149470272 (WTree.leaf 21158 37919274048) (WTree.leaf 21207 11209946176))))) (WTree.node 29342 37868942400 (WTree.node 21990 37751501888 (WTree.node 21415 12149470272 (WTree.node 21278 18682098752 (WTree.node 21271 11209946176 (WTree.leaf 21223 11210208320) WTree.nil) (WTree.leaf 21399 13223212096)) (WTree.node 21478 20605187136 (WTree.leaf 21470 20605187136) (WTree.leaf 21982 37751501888))) (WTree.node 25319 11161973824 (WTree.node 25263 13179171904 (WTree.node 25255 12105430080 (WTree.leaf 22439 11059213376) WTree.nil) (WTree.leaf 25303 11165905984)) (WTree.node 25367 11165905984 (WTree.leaf 25327 13313389632) (WTree.leaf 25391 13313389632)))) (WTree.node 43439 13476705344 (WTree.node 29470 18680001600 (WTree.node 29414 20609381440 (WTree.node 29358 35771790400 (WTree.leaf 29350 37868942400) WTree.nil) (WTree.leaf 29422 21897032768)) (WTree.node 42919 28211295296 (WTree.leaf 29486 21897032768) (WTree.leaf 42927 30623020096))) (WTree.node 47598 21649306688 (WTree.node 46574 35608736832 (WTree.node 46566 38020461632 (WTree.leaf 43502 35623416896) WTree.nil) (WTree.leaf 47535 13462025280)) (WTree.node 50670 18460324928 (WTree.leaf 50654 20607022144) (WTree.leaf 51119 30354584640))))))
private def pat12Tree10 : WTree := (WTree.node 25365 35727717440 (WTree.node 17390 18463962176 (WTree.node 10151 28490740800 (WTree.node 9119 36795692096 (WTree.node 8991 36795692096 (WTree.node 8943 27182117952 (WTree.node 8942 22031217728 (WTree.leaf 8935 37063603264) WTree.nil) (WTree.node 8990 22031217728 (WTree.leaf 8989 13223179328) WTree.nil)) (WTree.node 9116 22031217728 (WTree.node 9007 35771757632 (WTree.leaf 9006 35771757632) WTree.nil) (WTree.leaf 9117 13223179328))) (WTree.node 9182 22031217728 (WTree.node 9180 22031217728 (WTree.node 9135 35771757632 (WTree.leaf 9127 13179139136) WTree.nil) (WTree.leaf 9181 37064127552)) (WTree.node 10031 35771757632 (WTree.node 10030 35771757632 (WTree.leaf 9198 22031217728) WTree.nil) (WTree.leaf 10087 36711281728)))) (WTree.node 17134 35774149696 (WTree.node 17055 11296420928 (WTree.node 10734 35610276928 (WTree.node 10222 18827293760 (WTree.leaf 10159 35771757632) WTree.nil) (WTree.node 17054 21685187648 (WTree.leaf 17053 13095253056) WTree.nil)) (WTree.node 17109 35724047424 (WTree.node 17071 35643831360 (WTree.leaf 17070 18463962176) WTree.nil) (WTree.leaf 17110 18816283712))) (WTree.node 17327 35778049088 (WTree.node 17309 13229470784 (WTree.node 17301 13229470784 (WTree.leaf 17135 13175469120) WTree.nil) (WTree.leaf 17311 13179139136)) (WTree.node 17373 13095253056 (WTree.node 17366 18816283712 (WTree.leaf 17365 13095253056) WTree.nil) (WTree.leaf 17374 22037509184))))) (WTree.node 21415 13223179328 (WTree.node 21159 36711281728 (WTree.node 18351 35778049088 (WTree.node 17821 13179139136 (WTree.node 17759 37066224704 (WTree.leaf 17758 37066224704) WTree.nil) (WTree.node 17839 35727717440 (WTree.leaf 17823 28476060736) WTree.nil)) (WTree.node 21150 21678896192 (WTree.node 21148 21678896192 (WTree.leaf 18414 18463962176) WTree.nil) (WTree.leaf 21151 28121642048))) (WTree.node 21278 36845794368 (WTree.node 21223 11300090944 (WTree.node 21206 18816283712 (WTree.leaf 21204 18816283712) WTree.nil) (WTree.leaf 21270 35771757632)) (WTree.node 21404 22037509184 (WTree.node 21396 35771757632 (WTree.leaf 21279 13223179328) WTree.nil) (WTree.leaf 21407 13223179328)))) (WTree.node 22439 13223179328 (WTree.node 21790 22031217728 (WTree.node 21468 21678896192 (WTree.node 21462 21678896192 (WTree.leaf 21460 21678896192) WTree.nil) (WTree.leaf 21470 21678896192)) (WTree.node 21919 36795692096 (WTree.node 21916 22031217728 (WTree.leaf 21791 36795692096) WTree.nil) (WTree.leaf 21927 13223179328))) (WTree.node 25263 13447574592 (WTree.node 25247 11296420928 (WTree.node 25245 13095253056 (WTree.leaf 25244 21685187648) WTree.nil) (WTree.leaf 25255 11300090944)) (WTree.node 25319 11300090944 (WTree.node 25301 35996152896 (WTree.leaf 25300 18816283712) WTree.nil) (WTree.leaf 25327 13447574592)))))) (WTree.node 42798 18827293760 (WTree.node 29397 35996152896 (WTree.node 25948 22037509184 (WTree.node 25564 21685187648 (WTree.node 25391 13179139136 (WTree.node 25375 13179139136 (WTree.leaf 25373 13229470784) WTree.nil) (WTree.node 25557 13095253056 (WTree.leaf 25556 21685187648) WTree.nil)) (WTree.node 25887 37066224704 (WTree.node 25885 13179139136 (WTree.leaf 25565 13095253056) WTree.nil) (WTree.leaf 25903 13229470784))) (WTree.node 29340 21685187648 (WTree.node 26415 13229470784 (WTree.node 25959 10947769408 (WTree.leaf 25951 37066224704) WTree.nil) (WTree.leaf 26471 10947769408)) (WTree.node 29358 22031217728 (WTree.node 29342 21685187648 (WTree.leaf 29341 13095253056) WTree.nil) (WTree.leaf 29396 18816283712)))) (WTree.node 29596 22031217728 (WTree.node 29469 13223179328 (WTree.node 29461 13223179328 (WTree.node 29422 22031217728 (WTree.leaf 29398 18816283712) WTree.nil) (WTree.leaf 29462 22031217728)) (WTree.node 29588 22031217728 (WTree.node 29486 35771757632 (WTree.leaf 29470 22031217728) WTree.nil) (WTree.leaf 29589 13223179328))) (WTree.node 30044 22037509184 (WTree.node 29982 22037509184 (WTree.node 29981 13179139136 (WTree.leaf 29597 13223179328) WTree.nil) (WTree.leaf 29998 35771757632)) (WTree.node 30109 13179139136 (WTree.node 30108 36846023744 (WTree.leaf 30046 22037509184) WTree.nil) (WTree.leaf 30510 35771757632))))) (WTree.node 58655 37065438272 (WTree.node 46511 13225014336 (WTree.node 43502 35872977984 (WTree.node 42919 11316606016 (WTree.node 42855 11316606016 (WTree.leaf 42799 36007162944) WTree.nil) (WTree.node 42990 21651371072 (WTree.leaf 42927 13464089664) WTree.nil)) (WTree.node 46439 37065438272 (WTree.node 46383 13225014336 (WTree.leaf 46382 35724047424) WTree.nil) (WTree.leaf 46503 13225014336))) (WTree.node 50591 36801197120 (WTree.node 50527 37065438272 (WTree.node 50526 37065438272 (WTree.leaf 47598 35606606912) WTree.nil) (WTree.leaf 50589 37065438272)) (WTree.node 51182 35606606912 (WTree.node 51119 13459895360 (WTree.leaf 50607 27402581056) WTree.nil) (WTree.leaf 58653 36801197120)))) (WTree.node 62812 22037247040 (WTree.node 59183 13229208640 (WTree.node 58719 37065438272 (WTree.node 58716 22037247040 (WTree.leaf 58671 13229208640) WTree.nil) (WTree.leaf 58727 13091583040)) (WTree.node 62750 22037247040 (WTree.node 62749 36801197120 (WTree.leaf 59239 11316606016) WTree.nil) (WTree.leaf 62766 35772281920))) (WTree.node 83887 35777786944 (WTree.node 62877 36801197120 (WTree.node 62876 36801197120 (WTree.leaf 62814 22037247040) WTree.nil) (WTree.leaf 63278 18827293760)) (WTree.node 91951 36008473664 (WTree.node 87975 11311100992 (WTree.leaf 83950 18832798784) WTree.nil) (WTree.leaf 92007 13058028608)))))))
private def pat12Tree11 : WTree := (WTree.node 25428 28513509952 (WTree.node 13270 30407238208 (WTree.node 10087 20997317184 (WTree.node 9117 38059745856 (WTree.node 9052 30388888128 (WTree.node 8991 20879876672 (WTree.node 8990 38059745856 (WTree.leaf 8989 38059745856) WTree.nil) (WTree.node 9007 21953618496 (WTree.leaf 9006 28509839936) WTree.nil)) (WTree.node 9063 20997317184 (WTree.node 9055 13311292480 (WTree.leaf 9054 30388888128) WTree.nil) (WTree.leaf 9116 38059745856))) (WTree.node 9181 37925528128 (WTree.node 9135 22071059008 (WTree.node 9127 20997317184 (WTree.leaf 9119 20879876672) WTree.nil) (WTree.leaf 9180 37925528128)) (WTree.node 10030 28509839936 (WTree.node 9198 30392558144 (WTree.leaf 9182 37925528128) WTree.nil) (WTree.leaf 10031 37099774528)))) (WTree.node 13103 21951521344 (WTree.node 12974 30407238208 (WTree.node 10222 30392558144 (WTree.node 10159 22071059008 (WTree.leaf 10151 20997317184) WTree.nil) (WTree.node 12967 37923430976 (WTree.leaf 10734 20609381440) WTree.nil)) (WTree.node 13078 36983906880 (WTree.node 13077 36983906880 (WTree.leaf 12975 12239647808) WTree.nil) (WTree.leaf 13102 20963800128))) (WTree.node 13205 36983906880 (WTree.node 13159 20997317184 (WTree.node 13142 28513509952 (WTree.leaf 13140 28513509952) WTree.nil) (WTree.leaf 13204 36983906880)) (WTree.node 13268 30407238208 (WTree.node 13231 21951521344 (WTree.leaf 13223 21951521344) WTree.nil) (WTree.leaf 13269 37103444544))))) (WTree.node 17366 30392558144 (WTree.node 17070 36833436224 (WTree.node 13743 21951521344 (WTree.node 13615 21951521344 (WTree.node 13614 36950876736 (WTree.leaf 13294 30407238208) WTree.nil) (WTree.node 13735 21951521344 (WTree.leaf 13671 38158312000) WTree.nil)) (WTree.node 17054 37923430976 (WTree.node 17053 37923430976 (WTree.leaf 14830 36833436224) WTree.nil) (WTree.leaf 17055 37923430976))) (WTree.node 17301 37101347392 (WTree.node 17246 21903324224 (WTree.node 17238 37101347392 (WTree.leaf 17071 22068961856) WTree.nil) (WTree.leaf 17247 22068961856)) (WTree.node 17327 22068961856 (WTree.node 17311 22068961856 (WTree.leaf 17309 22069486144) WTree.nil) (WTree.leaf 17365 37101347392)))) (WTree.node 18414 36833436224 (WTree.node 17759 38158312000 (WTree.node 17390 36833436224 (WTree.node 17374 37923430976 (WTree.leaf 17373 37923430976) WTree.nil) (WTree.leaf 17758 38158312000)) (WTree.node 17839 12138984512 (WTree.node 17823 38026191424 (WTree.leaf 17821 38158312000) WTree.nil) (WTree.leaf 18351 22068961856))) (WTree.node 25263 22068961856 (WTree.node 25247 37923430976 (WTree.node 25245 37923430976 (WTree.leaf 25244 37923430976) WTree.nil) (WTree.leaf 25255 22068961856)) (WTree.node 25375 22068961856 (WTree.node 25373 38059745856 (WTree.leaf 25365 36986004032) WTree.nil) (WTree.leaf 25391 21953618496)))))) (WTree.node 42798 36982071872 (WTree.node 29462 28513509952 (WTree.node 25948 30644216384 (WTree.node 25564 37923430976 (WTree.node 25447 20997317184 (WTree.node 25439 22068961856 (WTree.leaf 25436 30660993600) WTree.nil) (WTree.node 25557 37101347392 (WTree.leaf 25556 37101347392) WTree.nil)) (WTree.node 25887 38158312000 (WTree.node 25885 38026191424 (WTree.leaf 25565 37923430976) WTree.nil) (WTree.leaf 25903 21953618496))) (WTree.node 29340 30392558144 (WTree.node 26415 21953618496 (WTree.node 25959 21817827904 (WTree.leaf 25951 38158312000) WTree.nil) (WTree.leaf 26471 20997317184)) (WTree.node 29358 30392558144 (WTree.node 29342 30392558144 (WTree.leaf 29341 37925528128) WTree.nil) (WTree.leaf 29461 36986004032)))) (WTree.node 29596 38059745856 (WTree.node 29526 28513509952 (WTree.node 29486 28509839936 (WTree.node 29470 30660993600 (WTree.leaf 29469 38059745856) WTree.nil) (WTree.leaf 29524 28513509952)) (WTree.node 29588 36986004032 (WTree.node 29534 30660993600 (WTree.leaf 29532 30660993600) WTree.nil) (WTree.leaf 29589 36986004032))) (WTree.node 30044 30644216384 (WTree.node 29982 30644216384 (WTree.node 29981 38026191424 (WTree.leaf 29597 38059745856) WTree.nil) (WTree.leaf 29998 36982334016)) (WTree.node 30109 38026191424 (WTree.node 30108 38026191424 (WTree.leaf 30046 30644216384) WTree.nil) (WTree.leaf 30510 28509839936))))) (WTree.node 58655 38158836288 (WTree.node 50607 36952711744 (WTree.node 43502 36835271232 (WTree.node 42919 13227144256 (WTree.node 42855 37921595968 (WTree.leaf 42799 36982071872) WTree.nil) (WTree.node 42990 28509839936 (WTree.leaf 42927 36982071872) WTree.nil)) (WTree.node 50589 21920326208 (WTree.node 50527 38158836288 (WTree.leaf 50526 38158836288) WTree.nil) (WTree.leaf 50591 13212464192))) (WTree.node 54684 30640284224 (WTree.node 54558 30640284224 (WTree.node 51182 28262113856 (WTree.leaf 51119 36986266176) WTree.nil) (WTree.leaf 54559 38022521408)) (WTree.node 55207 21949686336 (WTree.node 54695 21949686336 (WTree.leaf 54687 38022521408) WTree.nil) (WTree.leaf 58653 21920326208)))) (WTree.node 62812 30644478528 (WTree.node 59183 21953880640 (WTree.node 58719 38158836288 (WTree.node 58716 30644478528 (WTree.leaf 58671 21953880640) WTree.nil) (WTree.leaf 58727 20745921088)) (WTree.node 62750 30644478528 (WTree.node 62749 21920326208 (WTree.leaf 59239 20745921088) WTree.nil) (WTree.leaf 62766 36982071872))) (WTree.node 83887 36986004032 (WTree.node 62877 21920326208 (WTree.node 62876 38056075840 (WTree.leaf 62814 30644478528) WTree.nil) (WTree.leaf 63278 36982071872)) (WTree.node 91951 37101347392 (WTree.node 87975 20993647168 (WTree.leaf 83950 28513509952) WTree.nil) (WTree.leaf 92007 21801050688)))))))
private def pat12Tree (bi : Fin 12) : WTree :=
  match bi.val with
  | 0 => pat12Tree0
  | 1 => pat12Tree1
  | 2 => pat12Tree2
  | 3 => pat12Tree3
  | 4 => pat12Tree4
  | 5 => pat12Tree5
  | 6 => pat12Tree6
  | 7 => pat12Tree7
  | 8 => pat12Tree8
  | 9 => pat12Tree9
  | 10 => pat12Tree10
  | 11 => pat12Tree11
  | _ => .nil

private def pat12Key (i1 i2 j1 j2 k1 k2 : Fin 8) : Nat :=
  ((((i1.val * 8 + i2.val) * 8 + j1.val) * 8 + j2.val) * 8 + k1.val) * 8 + k2.val

private def pat12Mask (bi : Fin 12) (i1 i2 j1 j2 k1 k2 : Fin 8) (m : Fin 12) : Nat :=
  let (b1, b2, b3) := bTuple bi
  match m.val with
  | 0 => mkMask3 0 5 6
  | 1 => mkMask3 b1 7 8
  | 2 => mkMask3 1 5 7
  | 3 => mkMask3 b2 6 8
  | 4 => mkMask3 2 5 8
  | 5 => mkMask3 b3 6 7
  | 6 => let e := prEntry bi i1; mkMask3 e.1 e.2 9
  | 7 => let e := prEntry bi i2; mkMask3 e.1 e.2 9
  | 8 => let e := prEntry bi j1; mkMask3 e.1 e.2 10
  | 9 => let e := prEntry bi j2; mkMask3 e.1 e.2 10
  | 10 => let e := prEntry bi k1; mkMask3 e.1 e.2 11
  | _ => let e := prEntry bi k2; mkMask3 e.1 e.2 11

private def check5Step (m c : Nat) (u0 u1 u2 u3 u4 : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match c with
  | 0 => if (u0 &&& m) == 0 then some (u0 ||| m, u1, u2, u3, u4) else none
  | 1 => if (u1 &&& m) == 0 then some (u0, u1 ||| m, u2, u3, u4) else none
  | 2 => if (u2 &&& m) == 0 then some (u0, u1, u2 ||| m, u3, u4) else none
  | 3 => if (u3 &&& m) == 0 then some (u0, u1, u2, u3 ||| m, u4) else none
  | 4 => if (u4 &&& m) == 0 then some (u0, u1, u2, u3, u4 ||| m) else none
  | _ => none

private def check5List : List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _ => true
  | (m, c) :: rest, u0, u1, u2, u3, u4 =>
    match check5Step m c u0 u1 u2 u3 u4 with
    | none => false
    | some (v0, v1, v2, v3, v4) => check5List rest v0 v1 v2 v3 v4

private def pat12CheckOne (bi : Fin 12) (i1 i2 j1 j2 k1 k2 : Fin 8) : Bool :=
  let code := (pat12Tree bi).find (pat12Key i1 i2 j1 j2 k1 k2)
  check5List
    [(pat12Mask bi i1 i2 j1 j2 k1 k2 0, code &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 1, (code >>> 3) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 2, (code >>> 6) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 3, (code >>> 9) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 4, (code >>> 12) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 5, (code >>> 15) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 6, (code >>> 18) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 7, (code >>> 21) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 8, (code >>> 24) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 9, (code >>> 27) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 10, (code >>> 30) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 11, (code >>> 33) &&& 7)] 0 0 0 0 0

private def pat12CheckBi (bi : Fin 12) : Bool :=
  (List.finRange 8).all fun i1 =>
    (List.finRange 8).all fun i2 =>
      if i2.val <= i1.val || (prEntry bi i1).1 == (prEntry bi i2).1 || (prEntry bi i1).2 == (prEntry bi i2).2 then true
      else (List.finRange 8).all fun j1 =>
        if j1.val <= i1.val || j1 == i2 then true
        else (List.finRange 8).all fun j2 =>
          if j2.val <= j1.val || j2 == i2 || (prEntry bi j1).1 == (prEntry bi j2).1 || (prEntry bi j1).2 == (prEntry bi j2).2 then true
          else (List.finRange 8).all fun k1 =>
            if k1.val <= j1.val || k1 == i2 || k1 == j2 then true
            else (List.finRange 8).all fun k2 =>
              if k2.val <= k1.val || k2 == i2 || k2 == j2 || (prEntry bi k1).1 == (prEntry bi k2).1 || (prEntry bi k1).2 == (prEntry bi k2).2 then true
              else pat12CheckOne bi i1 i2 j1 j2 k1 k2

private lemma pat12_all_ok : (List.finRange 12).all pat12CheckBi = true := by decide +kernel

private lemma or_and_eq_zero {a b d : Nat} (h : ((a ||| b) &&& d) = 0) :
    (a &&& d) = 0 ∧ (b &&& d) = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro k <;>
    have hk := congrArg (fun n => n.testBit k) h <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢ <;>
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hd : d.testBit k <;> simp_all

private def getSlot (u0 u1 u2 u3 u4 : Nat) : Nat → Nat
  | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | _ => 0

private lemma check5List_sound : ∀ (xs : List (Nat × Nat)) (u0 u1 u2 u3 u4 : Nat),
    check5List xs u0 u1 u2 u3 u4 = true →
    (∀ x ∈ xs, x.2 < 5 ∧ (getSlot u0 u1 u2 u3 u4 x.2 &&& x.1) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
      xs[i].2 = xs[j].2 → (xs[i].1 &&& xs[j].1) = 0)
  | [], _, _, _, _, _, _ => ⟨fun _ h => (by cases h), fun _ _ _ hj _ _ => (by simp at hj)⟩
  | (m, c) :: rest, u0, u1, u2, u3, u4, h => by
    unfold check5List at h
    cases hst : check5Step m c u0 u1 u2 u3 u4 with
    | none => rw [hst] at h; cases h
    | some v =>
      rcases v with ⟨v0, v1, v2, v3, v4⟩
      rw [hst] at h
      have hstep : c < 5 ∧ (getSlot u0 u1 u2 u3 u4 c &&& m) = 0 ∧
          (∀ c' : Nat, getSlot v0 v1 v2 v3 v4 c' =
            if c' = c then getSlot u0 u1 u2 u3 u4 c ||| m else getSlot u0 u1 u2 u3 u4 c') := by
        unfold check5Step at hst
        match c with
        | 0 =>
          by_cases hz : (u0 &&& m) == 0
          · simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            rcases hst with ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨by decide, beq_iff_eq.mp hz, fun c' => by
              match c' with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [getSlot]⟩
          · simp [hz] at hst
        | 1 =>
          by_cases hz : (u1 &&& m) == 0
          · simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            rcases hst with ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨by decide, beq_iff_eq.mp hz, fun c' => by
              match c' with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [getSlot]⟩
          · simp [hz] at hst
        | 2 =>
          by_cases hz : (u2 &&& m) == 0
          · simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            rcases hst with ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨by decide, beq_iff_eq.mp hz, fun c' => by
              match c' with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [getSlot]⟩
          · simp [hz] at hst
        | 3 =>
          by_cases hz : (u3 &&& m) == 0
          · simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            rcases hst with ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨by decide, beq_iff_eq.mp hz, fun c' => by
              match c' with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [getSlot]⟩
          · simp [hz] at hst
        | 4 =>
          by_cases hz : (u4 &&& m) == 0
          · simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            rcases hst with ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨by decide, beq_iff_eq.mp hz, fun c' => by
              match c' with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [getSlot]⟩
          · simp [hz] at hst
        | _ + 5 => simp at hst
      obtain ⟨ih1, ih2⟩ := check5List_sound rest v0 v1 v2 v3 v4 h
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hstep.1, hstep.2.1⟩
        · obtain ⟨h5, hvx⟩ := ih1 x hx'
          rw [hstep.2.2 x.2] at hvx
          split_ifs at hvx with hceq
          · subst hceq; exact ⟨h5, (or_and_eq_zero hvx).1⟩
          · exact ⟨h5, hvx⟩
      · intro i j hi hj hij hceq
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
            have hmem : rest[j']'hj' ∈ rest := List.getElem_mem hj'
            obtain ⟨_, hvx⟩ := ih1 _ hmem
            have hce : (rest[j']'hj').2 = c := hceq.symm
            rw [hstep.2.2, if_pos hce] at hvx
            exact (or_and_eq_zero hvx).2
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact ih2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
              (Nat.lt_of_succ_lt_succ hij) hceq

private lemma pat12_uncovered_ok :
    (List.finRange 12).all (fun bi =>
      let (b1, b2, b3) := bTuple bi
      let k0 := [mkMask3 0 5 6, mkMask3 b1 7 8, mkMask3 1 5 7, mkMask3 b2 6 8, mkMask3 2 5 8, mkMask3 b3 6 7]
      (List.finRange 5).all fun p =>
        (List.finRange 4).all fun r =>
          k0.any (fun m => m.testBit p.val && m.testBit (5 + r.val)) ||
          (List.finRange 8).any (fun idx => (prEntry bi idx).1 == p.val && (prEntry bi idx).2 == 5 + r.val)) = true := by
  decide +kernel

private lemma prEntry_bounds (bi : Fin 12) (idx : Fin 8) :
    (prEntry bi idx).1 < 5 ∧ 5 ≤ (prEntry bi idx).2 ∧ (prEntry bi idx).2 < 9 := by
  have hdec : (List.finRange 12).all (fun bi' => (List.finRange 8).all fun idx' =>
      decide ((prEntry bi' idx').1 < 5) && decide (5 ≤ (prEntry bi' idx').2) &&
      decide ((prEntry bi' idx').2 < 9)) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hdec bi (List.mem_finRange bi)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_finRange idx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

private lemma prEntry_inj (bi : Fin 12) {a b : Fin 8} (h : prEntry bi a = prEntry bi b) : a = b := by
  have hdec : (List.finRange 12).all (fun bi' => (List.finRange 8).all fun a' =>
      (List.finRange 8).all fun b' => a' == b' || prEntry bi' a' != prEntry bi' b') = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hdec bi (List.mem_finRange bi)
  have h2 := List.all_eq_true.mp h1 a (List.mem_finRange a)
  have h3 := List.all_eq_true.mp h2 b (List.mem_finRange b)
  simp [h] at h3
  exact h3

private lemma bTuple_bounds (bi : Fin 12) :
    (bTuple bi).1 < 5 ∧ (bTuple bi).2.1 < 5 ∧ (bTuple bi).2.2 < 5 := by
  fin_cases bi <;> decide

private lemma pat12_exists_col5 {bi : Fin 12} {i1 i2 j1 j2 k1 k2 : Fin 8}
    (h1 : i1.val < i2.val) (h2 : i1.val < j1.val) (h3 : j1.val < j2.val)
    (h4 : j1.val < k1.val) (h5 : k1.val < k2.val)
    (h6 : j1 ≠ i2) (h7 : j2 ≠ i2) (h8 : k1 ≠ i2) (h9 : k1 ≠ j2) (h10 : k2 ≠ i2) (h11 : k2 ≠ j2)
    (hp1 : (prEntry bi i1).1 ≠ (prEntry bi i2).1) (hr1 : (prEntry bi i1).2 ≠ (prEntry bi i2).2)
    (hp2 : (prEntry bi j1).1 ≠ (prEntry bi j2).1) (hr2 : (prEntry bi j1).2 ≠ (prEntry bi j2).2)
    (hp3 : (prEntry bi k1).1 ≠ (prEntry bi k2).1) (hr3 : (prEntry bi k1).2 ≠ (prEntry bi k2).2) :
    ∃ col : Fin 12 → Fin 5, ∀ a b : Fin 12, a ≠ b →
      (pat12Mask bi i1 i2 j1 j2 k1 k2 a &&& pat12Mask bi i1 i2 j1 j2 k1 k2 b) ≠ 0 →
      col a ≠ col b := by
  have hchk : pat12CheckOne bi i1 i2 j1 j2 k1 k2 = true := by
    have ha := List.all_eq_true.mp pat12_all_ok bi (List.mem_finRange bi)
    unfold pat12CheckBi at ha
    have ha1 := List.all_eq_true.mp ha i1 (List.mem_finRange i1)
    have ha2 := List.all_eq_true.mp ha1 i2 (List.mem_finRange i2)
    have hf1 : ¬ ((decide (i2.val ≤ i1.val) || (prEntry bi i1).1 == (prEntry bi i2).1 ||
        (prEntry bi i1).2 == (prEntry bi i2).2) = true) := by
      simp [show ¬ (i2.val ≤ i1.val) by omega, hp1, hr1]
    rw [if_neg hf1] at ha2
    have ha3 := List.all_eq_true.mp ha2 j1 (List.mem_finRange j1)
    have hf2 : ¬ ((decide (j1.val ≤ i1.val) || j1 == i2) = true) := by
      simp [show ¬ (j1.val ≤ i1.val) by omega, h6]
    rw [if_neg hf2] at ha3
    have ha4 := List.all_eq_true.mp ha3 j2 (List.mem_finRange j2)
    have hf3 : ¬ ((decide (j2.val ≤ j1.val) || j2 == i2 ||
        (prEntry bi j1).1 == (prEntry bi j2).1 || (prEntry bi j1).2 == (prEntry bi j2).2) = true) := by
      simp [show ¬ (j2.val ≤ j1.val) by omega, h7, hp2, hr2]
    rw [if_neg hf3] at ha4
    have ha5 := List.all_eq_true.mp ha4 k1 (List.mem_finRange k1)
    have hf4 : ¬ ((decide (k1.val ≤ j1.val) || k1 == i2 || k1 == j2) = true) := by
      simp [show ¬ (k1.val ≤ j1.val) by omega, h8, h9]
    rw [if_neg hf4] at ha5
    have ha6 := List.all_eq_true.mp ha5 k2 (List.mem_finRange k2)
    have hf5 : ¬ ((decide (k2.val ≤ k1.val) || k2 == i2 || k2 == j2 ||
        (prEntry bi k1).1 == (prEntry bi k2).1 || (prEntry bi k1).2 == (prEntry bi k2).2) = true) := by
      simp [show ¬ (k2.val ≤ k1.val) by omega, h10, h11, hp3, hr3]
    rw [if_neg hf5] at ha6
    exact ha6
  set code := (pat12Tree bi).find (pat12Key i1 i2 j1 j2 k1 k2)
  let xs : List (Nat × Nat) :=
    [(pat12Mask bi i1 i2 j1 j2 k1 k2 0, code &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 1, (code >>> 3) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 2, (code >>> 6) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 3, (code >>> 9) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 4, (code >>> 12) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 5, (code >>> 15) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 6, (code >>> 18) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 7, (code >>> 21) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 8, (code >>> 24) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 9, (code >>> 27) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 10, (code >>> 30) &&& 7),
     (pat12Mask bi i1 i2 j1 j2 k1 k2 11, (code >>> 33) &&& 7)]
  have hxs_len : xs.length = 12 := rfl
  have hxs_get (a : Fin 12) : xs[a.val]'(by omega) =
      (pat12Mask bi i1 i2 j1 j2 k1 k2 a, (code >>> (3 * a.val)) &&& 7) := by
    fin_cases a <;> rfl
  obtain ⟨hs1, hs2⟩ := check5List_sound xs 0 0 0 0 0 hchk
  have hlt5 (a : Fin 12) : ((code >>> (3 * a.val)) &&& 7) < 5 := by
    have hmem : xs[a.val]'(by omega) ∈ xs := List.getElem_mem _
    have h := (hs1 _ hmem).1
    rw [hxs_get a] at h
    exact h
  refine ⟨fun a => ⟨(code >>> (3 * a.val)) &&& 7, hlt5 a⟩, fun a b hab hmeet hceq => ?_⟩
  have hval_eq : (code >>> (3 * a.val)) &&& 7 = (code >>> (3 * b.val)) &&& 7 := congrArg Fin.val hceq
  have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
  by_cases hlt : a.val < b.val
  · have hz := hs2 a.val b.val (by omega) (by omega) hlt (by rw [hxs_get a, hxs_get b]; exact hval_eq)
    rw [hxs_get a, hxs_get b] at hz
    exact hmeet hz
  · have hz := hs2 b.val a.val (by omega) (by omega) (by omega) (by rw [hxs_get b, hxs_get a]; exact hval_eq.symm)
    rw [hxs_get b, hxs_get a, Nat.and_comm] at hz
    exact hmeet hz

private lemma pat12_finalize {L : Space} {P : Block} (hF : Frame L)
    (hnot6 : ¬ E19H1H2H4.Colorable (E19H1H2H4.L3 L) 6)
    (e : Fin 12 ≃ Fin 12) (bi : Fin 12) (i1 i2 j1 j2 k1 k2 : Fin 8)
    (h1 : i1.val < i2.val) (h2 : i1.val < j1.val) (h3 : j1.val < j2.val)
    (h4 : j1.val < k1.val) (h5 : k1.val < k2.val)
    (h6 : j1 ≠ i2) (h7 : j2 ≠ i2) (h8 : k1 ≠ i2) (h9 : k1 ≠ j2) (h10 : k2 ≠ i2) (h11 : k2 ≠ j2)
    (hp1 : (prEntry bi i1).1 ≠ (prEntry bi i2).1) (hr1 : (prEntry bi i1).2 ≠ (prEntry bi i2).2)
    (hp2 : (prEntry bi j1).1 ≠ (prEntry bi j2).1) (hr2 : (prEntry bi j1).2 ≠ (prEntry bi j2).2)
    (hp3 : (prEntry bi k1).1 ≠ (prEntry bi k2).1) (hr3 : (prEntry bi k1).2 ≠ (prEntry bi k2).2)
    (_hPBig : P ∈ E19HighPairs.Big L)
    (blk : Fin 12 → Block)
    (hblk_mem : ∀ m : Fin 12, blk m ∈ (E19HighPairs.Big L).erase P)
    (hblk_mask : ∀ m : Fin 12, bMask e (blk m) = pat12Mask bi i1 i2 j1 j2 k1 k2 m)
    (hK_card : ((E19HighPairs.Big L).erase P).card = 12) : False := by
  obtain ⟨col5, hcol5⟩ := pat12_exists_col5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hp1 hr1 hp2 hr2 hp3 hr3
  have hblk_inj : Function.Injective blk := by
    intro a b hab
    by_contra hne
    have hm_eq : pat12Mask bi i1 i2 j1 j2 k1 k2 a = pat12Mask bi i1 i2 j1 j2 k1 k2 b := by
      rw [← hblk_mask a, ← hblk_mask b, hab]
    have hK0_ne : ∀ u v : Fin 6, u ≠ v →
        pat12Mask bi i1 i2 j1 j2 k1 k2 (Fin.castLE (by decide) u) ≠
        pat12Mask bi i1 i2 j1 j2 k1 k2 (Fin.castLE (by decide) v) := by
      have hdec : (List.finRange 12).all (fun bi' => (List.finRange 6).all fun u =>
          (List.finRange 6).all fun v => u == v ||
            pat12Mask bi' 0 0 0 0 0 0 (Fin.castLE (by decide) u) !=
            pat12Mask bi' 0 0 0 0 0 0 (Fin.castLE (by decide) v)) = true := by decide +kernel
      intro u v huv
      have hd1 := List.all_eq_true.mp hdec bi (List.mem_finRange bi)
      have hd2 := List.all_eq_true.mp hd1 u (List.mem_finRange u)
      have hd3 := List.all_eq_true.mp hd2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, huv, false_or] at hd3
      have hcast (w : Fin 6) :
          pat12Mask bi i1 i2 j1 j2 k1 k2 (Fin.castLE (by decide) w) =
          pat12Mask bi 0 0 0 0 0 0 (Fin.castLE (by decide) w) := by
        fin_cases w <;> rfl
      rw [hcast u, hcast v]
      exact hd3
    have hb_hi (m : Fin 12) (hm : 6 ≤ m.val) :
        (pat12Mask bi i1 i2 j1 j2 k1 k2 m).testBit (9 + (m.val - 6) / 2) = true := by
      have hb_i1 := prEntry_bounds bi i1; have hb_i2 := prEntry_bounds bi i2
      have hb_j1 := prEntry_bounds bi j1; have hb_j2 := prEntry_bounds bi j2
      have hb_k1 := prEntry_bounds bi k1; have hb_k2 := prEntry_bounds bi k2
      rcases m with ⟨v, hv⟩; dsimp only at hm ⊢; interval_cases v
      all_goals
        simp only [pat12Mask]
        rw [testBit_mkMask3 (by omega) (by omega) (by decide) (by decide)]
        right; right; rfl
    have hb_hi_low (m : Fin 12) (hm : m.val < 6) (u : Nat) (hu : 9 ≤ u) :
        (pat12Mask bi i1 i2 j1 j2 k1 k2 m).testBit u = false := by
      have hcast : pat12Mask bi i1 i2 j1 j2 k1 k2 m =
          pat12Mask bi 0 0 0 0 0 0 (Fin.castLE (by decide) ⟨m.val, hm⟩) := by
        rcases m with ⟨v, hv⟩; dsimp only at hm ⊢; interval_cases v <;> rfl
      rw [hcast]
      by_cases hu12 : u < 12
      · have hdec : (List.finRange 12).all (fun bi' => (List.finRange 6).all fun m' =>
            (List.finRange 12).all fun u' =>
              decide (u'.val < 9) || !(pat12Mask bi' 0 0 0 0 0 0 (Fin.castLE (by decide) m')).testBit u'.val) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp hdec bi (List.mem_finRange bi)
        have h2 := List.all_eq_true.mp h1 ⟨m.val, hm⟩ (List.mem_finRange _)
        have h3 := List.all_eq_true.mp h2 ⟨u, hu12⟩ (List.mem_finRange _)
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
        exact h3.resolve_left (by omega)
      · have hdec : (List.finRange 12).all (fun bi' => (List.finRange 6).all fun m' =>
            decide (pat12Mask bi' 0 0 0 0 0 0 (Fin.castLE (by decide) m') < 2 ^ 12)) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp hdec bi (List.mem_finRange bi)
        have h2 := List.all_eq_true.mp h1 ⟨m.val, hm⟩ (List.mem_finRange _)
        have hlt := of_decide_eq_true h2
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hbit (k : Nat) : (pat12Mask bi i1 i2 j1 j2 k1 k2 a).testBit k =
        (pat12Mask bi i1 i2 j1 j2 k1 k2 b).testBit k := congrArg (fun n => n.testBit k) hm_eq
    by_cases ha6 : a.val < 6
    · by_cases hb6 : b.val < 6
      · have hne6 : (⟨a.val, ha6⟩ : Fin 6) ≠ ⟨b.val, hb6⟩ := fun h =>
          hne (Fin.ext (by simpa using congrArg Fin.val h))
        exact hK0_ne ⟨a.val, ha6⟩ ⟨b.val, hb6⟩ hne6 hm_eq
      · have h1' := hb_hi b (by omega)
        have h2' := hb_hi_low a ha6 (9 + (b.val - 6) / 2) (by omega)
        rw [← hbit] at h1'; rw [h1'] at h2'; cases h2'
    · by_cases hb6 : b.val < 6
      · have h1' := hb_hi a (by omega)
        have h2' := hb_hi_low b hb6 (9 + (a.val - 6) / 2) (by omega)
        rw [hbit] at h1'; rw [h1'] at h2'; cases h2'
      · have hpair_eq (u v : Fin 8) (c1 c2 : Nat) (hc1 : c1 < 12) (hc2 : c2 < 12)
            (h91 : 9 ≤ c1) (h92 : 9 ≤ c2)
            (heq : mkMask3 (prEntry bi u).1 (prEntry bi u).2 c1 =
              mkMask3 (prEntry bi v).1 (prEntry bi v).2 c2) : u = v ∧ c1 = c2 := by
          have hu := prEntry_bounds bi u
          have hv := prEntry_bounds bi v
          have hp_in : (mkMask3 (prEntry bi v).1 (prEntry bi v).2 c2).testBit (prEntry bi u).1 = true := by
            rw [← heq, testBit_mkMask3 (by omega) (by omega) hc1 (by omega)]; left; rfl
          rw [testBit_mkMask3 (by omega) (by omega) hc2 (by omega)] at hp_in
          have hr_in : (mkMask3 (prEntry bi v).1 (prEntry bi v).2 c2).testBit (prEntry bi u).2 = true := by
            rw [← heq, testBit_mkMask3 (by omega) (by omega) hc1 (by omega)]; right; left; rfl
          rw [testBit_mkMask3 (by omega) (by omega) hc2 (by omega)] at hr_in
          have hc_in : (mkMask3 (prEntry bi v).1 (prEntry bi v).2 c2).testBit c1 = true := by
            rw [← heq, testBit_mkMask3 (by omega) (by omega) hc1 hc1]; right; right; rfl
          rw [testBit_mkMask3 (by omega) (by omega) hc2 hc1] at hc_in
          have hpe : (prEntry bi u).1 = (prEntry bi v).1 := by omega
          have hre : (prEntry bi u).2 = (prEntry bi v).2 := by omega
          exact ⟨prEntry_inj bi (Prod.ext hpe hre), by omega⟩
        rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
        dsimp only at ha6 hb6
        interval_cases va <;> interval_cases vb
        all_goals
          first
          | exact hne rfl
          | (simp only [pat12Mask] at hm_eq
             obtain ⟨he1, he2⟩ := hpair_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide) hm_eq
             first | omega | (have := congrArg Fin.val he1; omega)
                   | exact h6 he1.symm | exact h6 he1 | exact h7 he1.symm | exact h7 he1
                   | exact h8 he1.symm | exact h8 he1 | exact h9 he1.symm | exact h9 he1
                   | exact h10 he1.symm | exact h10 he1 | exact h11 he1.symm | exact h11 he1)
  have hK_eq : (univ : Finset (Fin 12)).image blk = (E19HighPairs.Big L).erase P :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun m _ => hblk_mem m)
      (by rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_fin, hK_card])
  apply hnot6
  have hex_idx (A : {b // b ∈ E19H1H2H4.L3 L}) (hAP : A.1 ≠ P) : ∃ m : Fin 12, blk m = A.1 := by
    have hmem : A.1 ∈ (univ : Finset (Fin 12)).image blk := hK_eq.symm ▸ mem_erase.mpr ⟨hAP, A.2⟩
    obtain ⟨m, _, hm⟩ := mem_image.mp hmem
    exact ⟨m, hm⟩
  refine ⟨fun A => if hAP : A.1 = P then (5 : Fin 6) else ⟨(col5 (hex_idx A hAP).choose).val, by omega⟩,
    fun A B hAB hint => ?_⟩
  dsimp only
  by_cases hA : A.1 = P <;> by_cases hB : B.1 = P
  · exact (hAB (Subtype.ext (hA.trans hB.symm))).elim
  · rw [dif_pos hA, dif_neg hB]
    intro hEq; have := congrArg Fin.val hEq; dsimp at this; have := (col5 (hex_idx B hB).choose).isLt; omega
  · rw [dif_neg hA, dif_pos hB]
    intro hEq; have := congrArg Fin.val hEq; dsimp at this; have := (col5 (hex_idx A hA).choose).isLt; omega
  · rw [dif_neg hA, dif_neg hB]
    set i := (hex_idx A hA).choose
    set j := (hex_idx B hB).choose
    have hi : blk i = A.1 := (hex_idx A hA).choose_spec
    have hj : blk j = B.1 := (hex_idx B hB).choose_spec
    have hij : i ≠ j := fun hEq => hAB (Subtype.ext (hi.symm.trans (hEq ▸ hj)))
    have hmeet : (pat12Mask bi i1 i2 j1 j2 k1 k2 i &&& pat12Mask bi i1 i2 j1 j2 k1 k2 j) ≠ 0 := by
      rw [← hblk_mask i, ← hblk_mask j]
      exact bMask_and_ne_zero (hi.symm ▸ hj.symm ▸ hint)
    intro hEq
    exact hcol5 i j hij hmeet (Fin.ext (by simpa using congrArg Fin.val hEq))


-- Part C: Exact classification when |Big L| = 13 (e5=1, e4=0, e3=12, e2=20, |L|=33)

private lemma block_split_three {P R U : Block}
    (hPR : Disjoint P R) (hPU : Disjoint P U) (hRU : Disjoint R U)
    (hcov : P ∪ R ∪ U = univ) (b : Block) :
    b.card = (b ∩ P).card + (b ∩ R).card + (b ∩ U).card := by
  have h1 : b = (b ∩ P) ∪ (b ∩ R) ∪ (b ∩ U) := by
    ext x
    have hx : x ∈ P ∪ R ∪ U := hcov.symm ▸ mem_univ x
    simp only [mem_union, mem_inter] at hx ⊢
    tauto
  have hd1 : Disjoint (b ∩ P) (b ∩ R) := hPR.mono inter_subset_right inter_subset_right
  have hd2 : Disjoint ((b ∩ P) ∪ (b ∩ R)) (b ∩ U) := by
    rw [disjoint_union_left]
    exact ⟨hPU.mono inter_subset_right inter_subset_right,
      hRU.mono inter_subset_right inter_subset_right⟩
  conv_lhs => rw [h1]
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]

private lemma weight_ineq_u3 {p r u : ℕ} (hp : p ≤ 1) (h3 : p + r + u = 3) :
    2 ≤ 2 * r.choose 2 + 2 * u := by
  have hr : r ≤ 3 := by omega
  have hu : u ≤ 3 := by omega
  have hc0 : (0 : ℕ).choose 2 = 0 := rfl
  have hc1 : (1 : ℕ).choose 2 = 0 := rfl
  have hc2 : (2 : ℕ).choose 2 = 1 := rfl
  have hc3 : (3 : ℕ).choose 2 = 3 := rfl
  interval_cases p <;> interval_cases r <;> interval_cases u <;> simp only [hc0, hc1, hc2, hc3] <;> omega

private lemma weight_eq_u3 {p r u : ℕ} (hp : p ≤ 1) (h3 : p + r + u = 3)
    (heq : 2 = 2 * r.choose 2 + 2 * u) :
    p = 1 ∧ ((r = 2 ∧ u = 0) ∨ (r = 1 ∧ u = 1)) := by
  have hr : r ≤ 3 := by omega
  have hu : u ≤ 3 := by omega
  have hc0 : (0 : ℕ).choose 2 = 0 := rfl
  have hc1 : (1 : ℕ).choose 2 = 0 := rfl
  have hc2 : (2 : ℕ).choose 2 = 1 := rfl
  have hc3 : (3 : ℕ).choose 2 = 3 := rfl
  interval_cases p <;> interval_cases r <;> interval_cases u <;> simp only [hc0, hc1, hc2, hc3] at heq <;> omega


private lemma quad_p1 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {b, a, c, d} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p2 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {c, d, a, b} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p3 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {d, c, a, b} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p4 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {a, c, b, d} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p5 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {c, a, b, d} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p6 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {b, d, a, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p7 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {d, b, a, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p8 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {a, d, b, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p9 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {d, a, b, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p10 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {b, c, a, d} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma quad_p11 (a b c d : Fin 12) : ({a, b, c, d} : Block) = {c, b, a, d} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private lemma tri_acb (a b c : Fin 12) : ({a, c, b} : Block) = {a, b, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma tri_cab (a b c : Fin 12) : ({c, a, b} : Block) = {a, b, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma tri_bac (a b c : Fin 12) : ({b, a, c} : Block) = {a, b, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma tri_bca (a b c : Fin 12) : ({b, c, a} : Block) = {a, b, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto
private lemma tri_cba (a b c : Fin 12) : ({c, b, a} : Block) = {a, b, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private lemma five_replace {a b c d e a' b' c' : Fin 12}
    (h : ({a', b', c'} : Block) = {a, b, c}) :
    ({a, b, c, d, e} : Block) = {a', b', c', d, e} := by
  ext w
  have hw : w ∈ ({a', b', c'} : Block) ↔ w ∈ ({a, b, c} : Block) := by rw [h]
  simp only [mem_insert, mem_singleton] at hw ⊢
  tauto

private lemma card_eq_four_ext {A : Block} (hA : A.card = 4) :
    ∃ a b c d : Fin 12, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have h3 : (A.erase a).card = 3 := by rw [card_erase_of_mem ha, hA]
  obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := card_eq_three.mp h3
  have hab : a ≠ b := (mem_erase.mp (hbcd.symm ▸ mem_insert_self _ _)).1.symm
  have hac : a ≠ c := (mem_erase.mp (hbcd.symm ▸ mem_insert_of_mem (mem_insert_self _ _))).1.symm
  have had : a ≠ d := (mem_erase.mp (hbcd.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1.symm
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, hbcd]

set_option maxHeartbeats 1200000 in
private lemma u3_pat0_branch {L S : Space} (hF : Frame L) (hc : CriticalCore L S)
    {P R U : Block} {K0 K1 : Space}
    (hPR : Disjoint P R) (hPU : Disjoint P U) (hRU : Disjoint R U) (hcov : P ∪ R ∪ U = univ)
    (hPBig : P ∈ E19HighPairs.Big L) (hBig13 : (E19HighPairs.Big L).card = 13)
    (hK0sub : K0 ⊆ (E19HighPairs.Big L).erase P) (hK1sub : K1 ⊆ (E19HighPairs.Big L).erase P)
    (hK01disj : Disjoint K0 K1)
    (hU3 : U.card = 3) (hR4 : R.card = 4)
    (hUdeg : ∀ u ∈ U, (inc K1 u).card = 2)
    (hK1_decomp : ∀ b ∈ K1, ∃ p ∈ P, ∃ r ∈ R, ∃ u ∈ U, b = {p, r, u})
    (_hK0_pair : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → ∃ b ∈ K0, r1 ∈ b ∧ r2 ∈ b)
    {p0 p1 p2 p3 p4 r0 r1 r2 r3 : Fin 12}
    (hPeq5 : P = {p0, p1, p2, p3, p4}) (hReq4 : R = {r0, r1, r2, r3})
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2) (hp34 : p3 ≠ p4)
    (hp3n : p3 ∉ ({p0, p1, p2} : Block)) (hp4n : p4 ∉ ({p0, p1, p2} : Block))
    (_hr01 : r0 ≠ r1) (_hr02 : r0 ≠ r2) (_hr03 : r0 ≠ r3)
    (_hr12 : r1 ≠ r2) (_hr13 : r1 ≠ r3) (_hr23 : r2 ≠ r3)
    (hB0 : ({p0, r0, r1} : Block) ∈ K0) (hB1 : ({p0, r2, r3} : Block) ∈ K0)
    (hB2 : ({p1, r0, r2} : Block) ∈ K0) (hB3 : ({p1, r1, r3} : Block) ∈ K0)
    (hB4 : ({p2, r0, r3} : Block) ∈ K0) (hB5 : ({p2, r1, r2} : Block) ∈ K0) : False := by
  have hK0L : ∀ b ∈ K0, b ∈ L := fun b hb => (mem_filter.mp (mem_erase.mp (hK0sub hb)).2).1
  have hK1L : ∀ b ∈ K1, b ∈ L := fun b hb => (mem_filter.mp (mem_erase.mp (hK1sub hb)).2).1
  have hP03 : ∀ p ∈ ({p0, p1, p2} : Block), ∀ r ∈ R, ∃ B ∈ K0, p ∈ B ∧ r ∈ B := by
    intro p hp r hr
    rw [hReq4] at hr
    simp only [mem_insert, mem_singleton] at hp hr
    rcases hp with hp | hp | hp <;> rcases hr with hr | hr | hr | hr <;> rw [hp, hr]
    · exact ⟨{p0, r0, r1}, hB0, by simp, by simp⟩
    · exact ⟨{p0, r0, r1}, hB0, by simp, by simp⟩
    · exact ⟨{p0, r2, r3}, hB1, by simp, by simp⟩
    · exact ⟨{p0, r2, r3}, hB1, by simp, by simp⟩
    · exact ⟨{p1, r0, r2}, hB2, by simp, by simp⟩
    · exact ⟨{p1, r1, r3}, hB3, by simp, by simp⟩
    · exact ⟨{p1, r0, r2}, hB2, by simp, by simp⟩
    · exact ⟨{p1, r1, r3}, hB3, by simp, by simp⟩
    · exact ⟨{p2, r0, r3}, hB4, by simp, by simp⟩
    · exact ⟨{p2, r1, r2}, hB5, by simp, by simp⟩
    · exact ⟨{p2, r1, r2}, hB5, by simp, by simp⟩
    · exact ⟨{p2, r0, r3}, hB4, by simp, by simp⟩
  have hK1_p34 (b : Block) (hb : b ∈ K1) :
      ∃ p ∈ ({p3, p4} : Block), ∃ r ∈ R, ∃ u ∈ U, b = {p, r, u} := by
    obtain ⟨p, hpP, r, hrR, u, huU, rfl⟩ := hK1_decomp b hb
    have hnot012 : p ∉ ({p0, p1, p2} : Block) := by
      intro hp012
      obtain ⟨B, hBK0, hpB, hrB⟩ := hP03 p hp012 r hrR
      have hpr : p ≠ r := fun h => disjoint_left.mp hPR hpP (h ▸ hrR)
      have hEq := frame_unique hF (hK1L _ hb) (hK0L B hBK0) hpr
        (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hpB hrB
      exact disjoint_left.mp hK01disj (hEq ▸ hBK0) hb
    rw [hPeq5] at hpP
    simp only [mem_insert, mem_singleton] at hpP hnot012
    have hp34' : p ∈ ({p3, p4} : Block) := by
      simp only [mem_insert, mem_singleton]; tauto
    exact ⟨p, hp34', r, hrR, u, huU, rfl⟩
  have hU_has_p3_p4 (u : Fin 12) (hu : u ∈ U) :
      (∃ x ∈ R, ({p3, x, u} : Block) ∈ K1) ∧ (∃ z ∈ R, ({p4, z, u} : Block) ∈ K1) := by
    obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp (hUdeg u hu)
    have hA : A ∈ inc K1 u := hABeq.symm ▸ mem_insert_self _ _
    have hB : B ∈ inc K1 u := hABeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨pA, hpA, rA, hrA, uA, huA, hAeq⟩ := hK1_p34 A (mem_filter.mp hA).1
    obtain ⟨pB, hpB, rB, hrB, uB, huB, hBeq⟩ := hK1_p34 B (mem_filter.mp hB).1
    have hpAP : pA ∈ P := by rw [hPeq5]; simp only [mem_insert, mem_singleton] at hpA ⊢; tauto
    have hpBP : pB ∈ P := by rw [hPeq5]; simp only [mem_insert, mem_singleton] at hpB ⊢; tauto
    have huA_eq : uA = u := by
      have hm := (mem_filter.mp hA).2; rw [hAeq] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (disjoint_left.mp hPU hpAP hu).elim
      · exact (disjoint_left.mp hRU hrA hu).elim
      · rfl
    have huB_eq : uB = u := by
      have hm := (mem_filter.mp hB).2; rw [hBeq] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (disjoint_left.mp hPU hpBP hu).elim
      · exact (disjoint_left.mp hRU hrB hu).elim
      · rfl
    subst uA; subst uB
    have hpAB : pA ≠ pB := fun h => by
      have hpu : pA ≠ u := fun h' => disjoint_left.mp hPU hpAP (h' ▸ hu)
      exact hAB (frame_unique hF (hK1L A (mem_filter.mp hA).1) (hK1L B (mem_filter.mp hB).1) hpu
        (hAeq.symm ▸ mem_insert_self _ _) (hAeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        (h ▸ hBeq.symm ▸ mem_insert_self _ _) (hBeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    simp only [mem_insert, mem_singleton] at hpA hpB
    rcases hpA with rfl | rfl <;> rcases hpB with rfl | rfl
    · exact (hpAB rfl).elim
    · exact ⟨⟨rA, hrA, hAeq ▸ (mem_filter.mp hA).1⟩, ⟨rB, hrB, hBeq ▸ (mem_filter.mp hB).1⟩⟩
    · exact ⟨⟨rB, hrB, hBeq ▸ (mem_filter.mp hB).1⟩, ⟨rA, hrA, hAeq ▸ (mem_filter.mp hA).1⟩⟩
    · exact (hpAB rfl).elim
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hUeq3⟩ := card_eq_three.mp hU3
  have hu0U : u0 ∈ U := hUeq3.symm ▸ mem_insert_self _ _
  have hu1U : u1 ∈ U := hUeq3.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hu2U : u2 ∈ U := hUeq3.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨⟨x0, hx0R, hX0⟩, ⟨z0, hz0R, hZ0⟩⟩ := hU_has_p3_p4 u0 hu0U
  obtain ⟨⟨x1, hx1R, hX1⟩, ⟨z1, hz1R, hZ1⟩⟩ := hU_has_p3_p4 u1 hu1U
  obtain ⟨⟨x2, hx2R, hX2⟩, ⟨z2, hz2R, hZ2⟩⟩ := hU_has_p3_p4 u2 hu2U
  have hp3P : p3 ∈ P := by rw [hPeq5]; simp
  have hp4P : p4 ∈ P := by rw [hPeq5]; simp
  have hne_of_p3 (a b u v : Fin 12) (haR : a ∈ R) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
      (h1 : ({p3, a, u} : Block) ∈ K1) (h2 : ({p3, b, v} : Block) ∈ K1) : a ≠ b := by
    intro h; subst h
    have hpa : p3 ≠ a := fun h' => disjoint_left.mp hPR hp3P (h' ▸ haR)
    have hEq := frame_unique hF (hK1L _ h1) (hK1L _ h2) hpa (by simp) (by simp) (by simp) (by simp)
    have hu_in : u ∈ ({p3, a, v} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hu_in
    rcases hu_in with rfl | rfl | rfl
    · exact disjoint_left.mp hPU hp3P huU
    · exact disjoint_left.mp hRU haR huU
    · exact huv rfl
  have hx01 : x0 ≠ x1 := hne_of_p3 x0 x1 u0 u1 hx0R hu0U hu1U hu01 hX0 hX1
  have hx02 : x0 ≠ x2 := hne_of_p3 x0 x2 u0 u2 hx0R hu0U hu2U hu02 hX0 hX2
  have hx12 : x1 ≠ x2 := hne_of_p3 x1 x2 u1 u2 hx1R hu1U hu2U hu12 hX1 hX2
  have hne_of_p4 (a b u v : Fin 12) (haR : a ∈ R) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
      (h1 : ({p4, a, u} : Block) ∈ K1) (h2 : ({p4, b, v} : Block) ∈ K1) : a ≠ b := by
    intro h; subst h
    have hpa : p4 ≠ a := fun h' => disjoint_left.mp hPR hp4P (h' ▸ haR)
    have hEq := frame_unique hF (hK1L _ h1) (hK1L _ h2) hpa (by simp) (by simp) (by simp) (by simp)
    have hu_in : u ∈ ({p4, a, v} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hu_in
    rcases hu_in with rfl | rfl | rfl
    · exact disjoint_left.mp hPU hp4P huU
    · exact disjoint_left.mp hRU haR huU
    · exact huv rfl
  have hz01 : z0 ≠ z1 := hne_of_p4 z0 z1 u0 u1 hz0R hu0U hu1U hu01 hZ0 hZ1
  have hz02 : z0 ≠ z2 := hne_of_p4 z0 z2 u0 u2 hz0R hu0U hu2U hu02 hZ0 hZ2
  have hz12 : z1 ≠ z2 := hne_of_p4 z1 z2 u1 u2 hz1R hu1U hu2U hu12 hZ1 hZ2
  have hxz_ne (x z u : Fin 12) (hxR : x ∈ R) (huU : u ∈ U)
      (h1 : ({p3, x, u} : Block) ∈ K1) (h2 : ({p4, z, u} : Block) ∈ K1) : x ≠ z := by
    intro h; subst h
    have hxu : x ≠ u := fun h' => disjoint_left.mp hRU hxR (h' ▸ huU)
    have hEq := frame_unique hF (hK1L _ h1) (hK1L _ h2) hxu (by simp) (by simp) (by simp) (by simp)
    have hp3_in : p3 ∈ ({p4, x, u} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hp3_in
    rcases hp3_in with rfl | rfl | rfl
    · exact hp34 rfl
    · exact disjoint_left.mp hPR hp3P hxR
    · exact disjoint_left.mp hPU hp3P huU
  have hxz0 : z0 ≠ x0 := (hxz_ne x0 z0 u0 hx0R hu0U hX0 hZ0).symm
  have hxz1 : z1 ≠ x1 := (hxz_ne x1 z1 u1 hx1R hu1U hX1 hZ1).symm
  have hxz2 : z2 ≠ x2 := (hxz_ne x2 z2 u2 hx2R hu2U hX2 hZ2).symm
  have hXsub : ({x0, x1, x2} : Block) ⊆ R :=
    insert_subset hx0R (insert_subset hx1R (singleton_subset_iff.mpr hx2R))
  have hX3c : ({x0, x1, x2} : Block).card = 3 := by
    rw [card_insert_of_notMem (by simp [hx01, hx02]), card_pair hx12]
  have hRrem : (R \ {x0, x1, x2}).card = 1 := by rw [card_sdiff_of_subset hXsub, hR4, hX3c]
  obtain ⟨x3, hx3eq⟩ := card_eq_one.mp hRrem
  have hx3R : x3 ∈ R := (mem_sdiff.mp (hx3eq.symm ▸ mem_singleton_self x3)).1
  have hx3n : x3 ∉ ({x0, x1, x2} : Block) := (mem_sdiff.mp (hx3eq.symm ▸ mem_singleton_self x3)).2
  have hReqX : R = {x0, x1, x2, x3} := by
    have := union_sdiff_of_subset hXsub
    rw [hx3eq] at this
    ext a; rw [← this]; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hx03 : x0 ≠ x3 := fun h => hx3n (by simp [h])
  have hx13 : x1 ≠ x3 := fun h => hx3n (by simp [h])
  have hx23 : x2 ≠ x3 := fun h => hx3n (by simp [h])
  -- Each matching of {x0, x1, x2, x3} corresponds to a unique point in {p0, p1, p2}
  have hsw (q u v : Fin 12) (h : ({q, u, v} : Block) ∈ K0) : ({q, v, u} : Block) ∈ K0 := by
    have heq : ({q, v, u} : Block) = {q, u, v} := by ext w; simp only [mem_insert, mem_singleton]; tauto
    rwa [heq]
  have hmatch (a b c d : Fin 12) (ha : a ∈ R) (hb : b ∈ R) (hc' : c ∈ R) (hd : d ∈ R)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      ∃ q ∈ ({p0, p1, p2} : Block), ({q, a, b} : Block) ∈ K0 ∧ ({q, c, d} : Block) ∈ K0 := by
    have hrem (u v w1 w2 : Fin 12) (hR : R = {u, v, w1, w2}) (ha' : a = u) (hb' : b = v) :
        (c = w1 ∧ d = w2) ∨ (c = w2 ∧ d = w1) := by
      rw [hR] at hc' hd; simp only [mem_insert, mem_singleton] at hc' hd
      subst ha' hb'
      rcases hc' with rfl | rfl | rfl | rfl
      · exact (hac rfl).elim
      · exact (hbc rfl).elim
      · rcases hd with rfl | rfl | rfl | rfl
        · exact (had rfl).elim
        · exact (hbd rfl).elim
        · exact (hcd rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hd with rfl | rfl | rfl | rfl
        · exact (had rfl).elim
        · exact (hbd rfl).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hcd rfl).elim
    have hpair_cd (q u v w1 w2 : Fin 12) (hq : q ∈ ({p0, p1, p2} : Block))
        (hR : R = {u, v, w1, w2}) (ha' : a = u) (hb' : b = v)
        (h1 : ({q, u, v} : Block) ∈ K0) (h2 : ({q, w1, w2} : Block) ∈ K0) :
        ∃ q' ∈ ({p0, p1, p2} : Block), ({q', a, b} : Block) ∈ K0 ∧ ({q', c, d} : Block) ∈ K0 := by
      rcases hrem u v w1 w2 hR ha' hb' with ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩
      · exact ⟨q, hq, by rw [ha', hb']; exact h1, by rw [hc1, hd1]; exact h2⟩
      · exact ⟨q, hq, by rw [ha', hb']; exact h1, by rw [hc1, hd1]; exact hsw q w1 w2 h2⟩
    have hR01 : R = {r0, r1, r2, r3} := hReq4
    have hR10 : R = {r1, r0, r2, r3} := hReq4.trans (quad_p1 r0 r1 r2 r3)
    have hR23 : R = {r2, r3, r0, r1} := hReq4.trans (quad_p2 r0 r1 r2 r3)
    have hR32 : R = {r3, r2, r0, r1} := hReq4.trans (quad_p3 r0 r1 r2 r3)
    have hR02 : R = {r0, r2, r1, r3} := hReq4.trans (quad_p4 r0 r1 r2 r3)
    have hR20 : R = {r2, r0, r1, r3} := hReq4.trans (quad_p5 r0 r1 r2 r3)
    have hR13 : R = {r1, r3, r0, r2} := hReq4.trans (quad_p6 r0 r1 r2 r3)
    have hR31 : R = {r3, r1, r0, r2} := hReq4.trans (quad_p7 r0 r1 r2 r3)
    have hR03 : R = {r0, r3, r1, r2} := hReq4.trans (quad_p8 r0 r1 r2 r3)
    have hR30 : R = {r3, r0, r1, r2} := hReq4.trans (quad_p9 r0 r1 r2 r3)
    have hR12 : R = {r1, r2, r0, r3} := hReq4.trans (quad_p10 r0 r1 r2 r3)
    have hR21 : R = {r2, r1, r0, r3} := hReq4.trans (quad_p11 r0 r1 r2 r3)
    rw [hReq4] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · exact hpair_cd p0 r0 r1 r2 r3 (by simp) hR01 ha hb hB0 hB1
    · exact hpair_cd p1 r0 r2 r1 r3 (by simp) hR02 ha hb hB2 hB3
    · exact hpair_cd p2 r0 r3 r1 r2 (by simp) hR03 ha hb hB4 hB5
    · exact hpair_cd p0 r1 r0 r2 r3 (by simp) hR10 ha hb (hsw _ _ _ hB0) hB1
    · exact (hab (ha.trans hb.symm)).elim
    · exact hpair_cd p2 r1 r2 r0 r3 (by simp) hR12 ha hb hB5 hB4
    · exact hpair_cd p1 r1 r3 r0 r2 (by simp) hR13 ha hb hB3 hB2
    · exact hpair_cd p1 r2 r0 r1 r3 (by simp) hR20 ha hb (hsw _ _ _ hB2) hB3
    · exact hpair_cd p2 r2 r1 r0 r3 (by simp) hR21 ha hb (hsw _ _ _ hB5) hB4
    · exact (hab (ha.trans hb.symm)).elim
    · exact hpair_cd p0 r2 r3 r0 r1 (by simp) hR23 ha hb hB1 hB0
    · exact hpair_cd p2 r3 r0 r1 r2 (by simp) hR30 ha hb (hsw _ _ _ hB4) hB5
    · exact hpair_cd p1 r3 r1 r0 r2 (by simp) hR31 ha hb (hsw _ _ _ hB3) hB2
    · exact hpair_cd p0 r3 r2 r0 r1 (by simp) hR32 ha hb (hsw _ _ _ hB1) hB0
    · exact (hab (ha.trans hb.symm)).elim
  obtain ⟨q0, hq0, hM0a, hM0b⟩ := hmatch x0 x1 x2 x3 hx0R hx1R hx2R hx3R hx01 hx02 hx03 hx12 hx13 hx23
  obtain ⟨q1, hq1, hM1a, hM1b⟩ := hmatch x0 x2 x1 x3 hx0R hx2R hx1R hx3R hx02 hx01 hx03 hx12.symm hx23 hx13
  obtain ⟨q2, hq2, hM2a, hM2b⟩ := hmatch x0 x3 x1 x2 hx0R hx3R hx1R hx2R hx03 hx01 hx02 hx13.symm hx23.symm hx12
  have hq0P : q0 ∈ P := by rw [hPeq5]; simp only [mem_insert, mem_singleton] at hq0 ⊢; tauto
  have hq1P : q1 ∈ P := by rw [hPeq5]; simp only [mem_insert, mem_singleton] at hq1 ⊢; tauto
  have hq2P : q2 ∈ P := by rw [hPeq5]; simp only [mem_insert, mem_singleton] at hq2 ⊢; tauto

  have hq01 : q0 ≠ q1 := fun h => by
    have hqx : q0 ≠ x0 := fun h' => disjoint_left.mp hPR hq0P (h' ▸ hx0R)
    have hEq := frame_unique hF (hK0L _ hM0a) (hK0L _ hM1a) hqx (by simp) (by simp) (by simp [h]) (by simp)
    have h1 : x1 ∈ ({q1, x0, x2} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · exact disjoint_left.mp hPR hq1P hx1R
    · exact hx01 rfl
    · exact hx12 rfl
  have hq02 : q0 ≠ q2 := fun h => by
    have hqx : q0 ≠ x0 := fun h' => disjoint_left.mp hPR hq0P (h' ▸ hx0R)
    have hEq := frame_unique hF (hK0L _ hM0a) (hK0L _ hM2a) hqx (by simp) (by simp) (by simp [h]) (by simp)
    have h1 : x1 ∈ ({q2, x0, x3} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · exact disjoint_left.mp hPR hq2P hx1R
    · exact hx01 rfl
    · exact hx13 rfl
  have hq12 : q1 ≠ q2 := fun h => by
    have hqx : q1 ≠ x0 := fun h' => disjoint_left.mp hPR hq1P (h' ▸ hx0R)
    have hEq := frame_unique hF (hK0L _ hM1a) (hK0L _ hM2a) hqx (by simp) (by simp) (by simp [h]) (by simp)
    have h1 : x2 ∈ ({q2, x0, x3} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · exact disjoint_left.mp hPR hq2P hx2R
    · exact hx02 rfl
    · exact hx23 rfl
  have hqeq : ({q0, q1, q2} : Block) = {p0, p1, p2} := by
    have hq3 : ({q0, q1, q2} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [hq01, hq02]), card_pair hq12]
    have hp3 : ({p0, p1, p2} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [hp01, hp02]), card_pair hp12]
    refine eq_of_subset_of_card_le (insert_subset hq0 (insert_subset hq1 (singleton_subset_iff.mpr hq2))) ?_
    rw [hq3, hp3]
  have hPeqQ : P = {q0, q1, q2, p3, p4} := hPeq5.trans (five_replace hqeq)
  let pt : Fin 12 → Fin 12 := fun i =>
    match i.val with
    | 0 => q0 | 1 => q1 | 2 => q2 | 3 => p3 | 4 => p4
    | 5 => x0 | 6 => x1 | 7 => x2 | 8 => x3
    | 9 => u0 | 10 => u1 | _ => u2
  have hpt_surj : Function.Surjective pt := by
    intro w
    have hw : w ∈ P ∪ R ∪ U := hcov.symm ▸ mem_univ w
    rw [hPeqQ, hReqX, hUeq3] at hw
    simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl))
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
  have hpt_bij : Function.Bijective pt := Finite.surjective_iff_bijective.mp hpt_surj
  let e : Fin 12 ≃ Fin 12 := (Equiv.ofBijective pt hpt_bij).symm
  have he_pt (i : Fin 12) : e (pt i) = i := Equiv.symm_apply_apply _ i
  have he_symm (i : Fin 12) : e.symm i = pt i := rfl
  have hR_idx (z : Fin 12) (hz : z ∈ R) : 5 ≤ (e z).val ∧ (e z).val < 9 := by
    rw [hReqX] at hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · change 5 ≤ (e (pt 5)).val ∧ (e (pt 5)).val < 9; rw [he_pt]; decide
    · change 5 ≤ (e (pt 6)).val ∧ (e (pt 6)).val < 9; rw [he_pt]; decide
    · change 5 ≤ (e (pt 7)).val ∧ (e (pt 7)).val < 9; rw [he_pt]; decide
    · change 5 ≤ (e (pt 8)).val ∧ (e (pt 8)).val < 9; rw [he_pt]; decide
  let toR (z : Fin 12) (hz : z ∈ R) : Fin 4 := ⟨(e z).val - 5, by have := hR_idx z hz; omega⟩
  have htoR_eq (z : Fin 12) (hz : z ∈ R) : 5 + (toR z hz).val = (e z).val := by
    dsimp [toR]; have := hR_idx z hz; omega
  let y0 := toR z0 hz0R
  let y1 := toR z1 hz1R
  let y2 := toR z2 hz2R
  have htoR_ne (a b : Fin 12) (ha : a ∈ R) (hb : b ∈ R) (hne : a ≠ b) : toR a ha ≠ toR b hb := fun h => by
    apply hne; apply e.injective; apply Fin.ext
    have h1 := htoR_eq a ha; have h2 := htoR_eq b hb; have h3 := congrArg Fin.val h; omega
  have hy0_ne0 : y0 ≠ 0 := fun h => hxz0 (e.injective (Fin.ext (by
    have h1 := htoR_eq z0 hz0R; have h2 : (e (pt 5)).val = 5 := by rw [he_pt]; rfl
    change (e x0).val = 5 at h2; have h3 := congrArg Fin.val h; dsimp [y0] at h3; omega)))
  have hy1_ne1 : y1 ≠ 1 := fun h => hxz1 (e.injective (Fin.ext (by
    have h1 := htoR_eq z1 hz1R; have h2 : (e (pt 6)).val = 6 := by rw [he_pt]; rfl
    change (e x1).val = 6 at h2; have h3 := congrArg Fin.val h; dsimp [y1] at h3; omega)))
  have hy2_ne2 : y2 ≠ 2 := fun h => hxz2 (e.injective (Fin.ext (by
    have h1 := htoR_eq z2 hz2R; have h2 : (e (pt 7)).val = 7 := by rw [he_pt]; rfl
    change (e x2).val = 7 at h2; have h3 := congrArg Fin.val h; dsimp [y2] at h3; omega)))
  have hval : pat0Valid y0 y1 y2 = true := by
    simp only [pat0Valid, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨htoR_ne z0 z1 hz0R hz1R hz01, htoR_ne z0 z2 hz0R hz2R hz02⟩,
      htoR_ne z1 z2 hz1R hz2R hz12⟩, hy0_ne0⟩, hy1_ne1⟩, hy2_ne2⟩
  let blk : Fin 13 → Block := fun k =>
    match k.val with
    | 0 => P
    | 1 => {q0, x0, x1} | 2 => {q0, x2, x3}
    | 3 => {q1, x0, x2} | 4 => {q1, x1, x3}
    | 5 => {q2, x0, x3} | 6 => {q2, x1, x2}
    | 7 => {p3, x0, u0} | 8 => {p3, x1, u1} | 9 => {p3, x2, u2}
    | 10 => {p4, z0, u0} | 11 => {p4, z1, u1} | _ => {p4, z2, u2}
  have hblk_mem (k : Fin 13) : blk k ∈ E19HighPairs.Big L := by
    fin_cases k
    · exact hPBig
    · exact mem_of_mem_erase (hK0sub hM0a)
    · exact mem_of_mem_erase (hK0sub hM0b)
    · exact mem_of_mem_erase (hK0sub hM1a)
    · exact mem_of_mem_erase (hK0sub hM1b)
    · exact mem_of_mem_erase (hK0sub hM2a)
    · exact mem_of_mem_erase (hK0sub hM2b)
    · exact mem_of_mem_erase (hK1sub hX0)
    · exact mem_of_mem_erase (hK1sub hX1)
    · exact mem_of_mem_erase (hK1sub hX2)
    · exact mem_of_mem_erase (hK1sub hZ0)
    · exact mem_of_mem_erase (hK1sub hZ1)
    · exact mem_of_mem_erase (hK1sub hZ2)
  have hmask3 (a b c : Fin 12) :
      bMask e {pt a, pt b, pt c} = mkMask3 a.val b.val c.val := by
    apply bMask_eq_of_iff (fun k hk => testBit_mkMask3_ge a.isLt b.isLt c.isLt hk)
    intro i
    rw [testBit_mkMask3 a.isLt b.isLt c.isLt i.isLt, he_symm]
    simp only [mem_insert, mem_singleton]
    have hpt_inj : Function.Injective pt := hpt_bij.1
    constructor
    · rintro (h | h | h)
      · left; exact congrArg pt (Fin.ext h)
      · right; left; exact congrArg pt (Fin.ext h)
      · right; right; exact congrArg pt (Fin.ext h)
    · rintro (h | h | h)
      · left; exact congrArg Fin.val (hpt_inj h)
      · right; left; exact congrArg Fin.val (hpt_inj h)
      · right; right; exact congrArg Fin.val (hpt_inj h)
  have hz_pt (z : Fin 12) (hz : z ∈ R) : pt ⟨5 + (toR z hz).val, by omega⟩ = z := by
    have h1 : (⟨5 + (toR z hz).val, by omega⟩ : Fin 12) = e z := Fin.ext (htoR_eq z hz)
    rw [h1]
    exact Equiv.apply_symm_apply (Equiv.ofBijective pt hpt_bij) z
  have hblk_mask (k : Fin 13) : bMask e (blk k) = pat0Mask y0 y1 y2 k := by
    fin_cases k
    · change bMask e P = 31
      apply bMask_eq_of_iff (fun m hm => testBit_31_ge hm)
      intro i
      rw [testBit_31 i.isLt, he_symm, hPeqQ]
      simp only [mem_insert, mem_singleton]
      have hpt_inj : Function.Injective pt := hpt_bij.1
      have hi (a : Fin 12) : pt i = pt a ↔ i.val = a.val :=
        ⟨fun h => congrArg Fin.val (hpt_inj h), fun h => congrArg pt (Fin.ext h)⟩
      have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4
      change pt i = q0 ↔ i.val = 0 at h0; change pt i = q1 ↔ i.val = 1 at h1
      change pt i = q2 ↔ i.val = 2 at h2; change pt i = p3 ↔ i.val = 3 at h3
      change pt i = p4 ↔ i.val = 4 at h4
      rw [h0, h1, h2, h3, h4]; omega
    · exact hmask3 0 5 6
    · exact hmask3 0 7 8
    · exact hmask3 1 5 7
    · exact hmask3 1 6 8
    · exact hmask3 2 5 8
    · exact hmask3 2 6 7
    · exact hmask3 3 5 9
    · exact hmask3 3 6 10
    · exact hmask3 3 7 11
    · change bMask e {p4, z0, u0} = mkMask3 4 (5 + y0.val) 9
      have hp4 : pt 4 = p4 := rfl; have hu0 : pt 9 = u0 := rfl
      have hm := hmask3 4 ⟨5 + y0.val, by omega⟩ 9
      rw [hp4, hz_pt z0 hz0R, hu0] at hm; exact hm
    · change bMask e {p4, z1, u1} = mkMask3 4 (5 + y1.val) 10
      have hp4 : pt 4 = p4 := rfl; have hu1 : pt 10 = u1 := rfl
      have hm := hmask3 4 ⟨5 + y1.val, by omega⟩ 10
      rw [hp4, hz_pt z1 hz1R, hu1] at hm; exact hm
    · change bMask e {p4, z2, u2} = mkMask3 4 (5 + y2.val) 11
      have hp4 : pt 4 = p4 := rfl; have hu2 : pt 11 = u2 := rfl
      have hm := hmask3 4 ⟨5 + y2.val, by omega⟩ 11
      rw [hp4, hz_pt z2 hz2R, hu2] at hm; exact hm
  exact pat0_finalize hF hc e y0 y1 y2 hval blk hblk_mem hblk_mask hBig13

set_option maxHeartbeats 1500000 in
private lemma u3_pat12_branch {L : Space} (hF : Frame L)
    (hnot6 : ¬ E19H1H2H4.Colorable (E19H1H2H4.L3 L) 6)
    {P R U : Block} {K0 K1 : Space}
    (hPR : Disjoint P R) (hPU : Disjoint P U) (hRU : Disjoint R U) (hcov : P ∪ R ∪ U = univ)
    (hPBig : P ∈ E19HighPairs.Big L) (hK_card : ((E19HighPairs.Big L).erase P).card = 12)
    (hK0sub : K0 ⊆ (E19HighPairs.Big L).erase P) (hK1sub : K1 ⊆ (E19HighPairs.Big L).erase P)
    (hK01disj : Disjoint K0 K1)
    (hU3 : U.card = 3) (hUdeg : ∀ u ∈ U, (inc K1 u).card = 2)
    (hK1_decomp : ∀ b ∈ K1, ∃ p ∈ P, ∃ r ∈ R, ∃ u ∈ U, b = {p, r, u})
    {p0 p1 p2 p3 p4 r0 r1 r2 r3 b1 b2 b3 : Fin 12}
    (hPeq5 : P = {p0, p1, p2, p3, p4}) (hReq4 : R = {r0, r1, r2, r3})
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2) (hp34 : p3 ≠ p4)
    (hp3n : p3 ∉ ({p0, p1, p2} : Block)) (hp4n : p4 ∉ ({p0, p1, p2} : Block))
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr03 : r0 ≠ r3)
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (hb1_in : b1 ∈ ({p0, p3, p4} : Block)) (hb2_in : b2 ∈ ({p1, p3, p4} : Block))
    (hb3_in : b3 ∈ ({p2, p3, p4} : Block))
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (hnot0 : ¬ (b1 = p0 ∧ b2 = p1 ∧ b3 = p2))
    (hB0 : ({p0, r0, r1} : Block) ∈ K0) (hB1 : ({b1, r2, r3} : Block) ∈ K0)
    (hB2 : ({p1, r0, r2} : Block) ∈ K0) (hB3 : ({b2, r1, r3} : Block) ∈ K0)
    (hB4 : ({p2, r0, r3} : Block) ∈ K0) (hB5 : ({b3, r1, r2} : Block) ∈ K0) : False := by
  have hK0L : ∀ b ∈ K0, b ∈ L := fun b hb => (mem_filter.mp (mem_erase.mp (hK0sub hb)).2).1
  have hK1L : ∀ b ∈ K1, b ∈ L := fun b hb => (mem_filter.mp (mem_erase.mp (hK1sub hb)).2).1
  let ptP : Fin 5 → Fin 12 := fun i =>
    match i.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4
  let ptR : Fin 4 → Fin 12 := fun i =>
    match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3
  -- Identify bi : Fin 12 from (b1, b2, b3)
  have hbi_ex : ∃ bi : Fin 12,
      b1 = ptP ⟨(bTuple bi).1, (bTuple_bounds bi).1⟩ ∧
      b2 = ptP ⟨(bTuple bi).2.1, (bTuple_bounds bi).2.1⟩ ∧
      b3 = ptP ⟨(bTuple bi).2.2, (bTuple_bounds bi).2.2⟩ := by
    simp only [mem_insert, mem_singleton] at hb1_in hb2_in hb3_in
    rcases hb1_in with rfl | rfl | rfl <;> rcases hb2_in with rfl | rfl | rfl <;>
      rcases hb3_in with rfl | rfl | rfl
    · exact (hnot0 ⟨rfl, rfl, rfl⟩).elim
    · exact ⟨0, rfl, rfl, rfl⟩
    · exact ⟨1, rfl, rfl, rfl⟩
    · exact ⟨2, rfl, rfl, rfl⟩
    · exact (hb23 rfl).elim
    · exact ⟨3, rfl, rfl, rfl⟩
    · exact ⟨4, rfl, rfl, rfl⟩
    · exact ⟨5, rfl, rfl, rfl⟩
    · exact (hb23 rfl).elim
    · exact ⟨6, rfl, rfl, rfl⟩
    · exact (hb13 rfl).elim
    · exact ⟨7, rfl, rfl, rfl⟩
    · exact (hb12 rfl).elim
    · exact (hb12 rfl).elim
    · exact (hb12 rfl).elim
    · exact ⟨8, rfl, rfl, rfl⟩
    · exact (hb13 rfl).elim
    · exact (hb23 rfl).elim
    · exact ⟨9, rfl, rfl, rfl⟩
    · exact ⟨10, rfl, rfl, rfl⟩
    · exact (hb13 rfl).elim
    · exact ⟨11, rfl, rfl, rfl⟩
    · exact (hb23 rfl).elim
    · exact (hb13 rfl).elim
    · exact (hb12 rfl).elim
    · exact (hb12 rfl).elim
    · exact (hb12 rfl).elim
  obtain ⟨bi, hb1eq, hb2eq, hb3eq⟩ := hbi_ex
  -- For any b = {p, r, u} ∈ K1, find its unique idx : Fin 8 in prEntry bi
  have hK1_idx (b : Block) (hb : b ∈ K1) :
      ∃ idx : Fin 8, ∃ u ∈ U,
        b = {ptP ⟨(prEntry bi idx).1, (prEntry_bounds bi idx).1⟩,
             ptR ⟨(prEntry bi idx).2 - 5, by have := prEntry_bounds bi idx; omega⟩, u} := by
    obtain ⟨p, hpP, r, hrR, u, huU, hbeq⟩ := hK1_decomp b hb
    have hp_ex : ∃ pi : Fin 5, ptP pi = p := by
      rw [hPeq5] at hpP; simp only [mem_insert, mem_singleton] at hpP
      rcases hpP with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    have hr_ex : ∃ ri : Fin 4, ptR ri = r := by
      rw [hReq4] at hrR; simp only [mem_insert, mem_singleton] at hrR
      rcases hrR with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨pi, rfl⟩ := hp_ex
    obtain ⟨ri, rfl⟩ := hr_ex
    have hnot_cov : [mkMask3 0 5 6, mkMask3 (bTuple bi).1 7 8, mkMask3 1 5 7,
        mkMask3 (bTuple bi).2.1 6 8, mkMask3 2 5 8, mkMask3 (bTuple bi).2.2 6 7].any
        (fun m => m.testBit pi.val && m.testBit (5 + ri.val)) = false := by
      rw [Bool.eq_false_iff]; intro hcov'
      have hpr : ptP pi ≠ ptR ri := fun h => disjoint_left.mp hPR hpP (h ▸ hrR)
      have hcontra (B : Block) (hBK0 : B ∈ K0) (hpB : ptP pi ∈ B) (hrB : ptR ri ∈ B) : False := by
        have hEq := frame_unique hF (hK1L b hb) (hK0L B hBK0) hpr
          (hbeq.symm ▸ mem_insert_self _ _) (hbeq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)) hpB hrB
        exact disjoint_left.mp hK01disj (hEq ▸ hBK0) hb
      have hbb := bTuple_bounds bi
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at hcov'
      have hpi_lt := pi.isLt
      have hri_lt := ri.isLt
      have htb (a c d : Nat) (ha : a < 5) (hc : 5 ≤ c) (hc' : c < 9) (hd : 5 ≤ d) (hd' : d < 9)
          (h1 : (mkMask3 a c d).testBit pi.val = true) (h2 : (mkMask3 a c d).testBit (5 + ri.val) = true) :
          pi.val = a ∧ (5 + ri.val = c ∨ 5 + ri.val = d) := by
        rw [testBit_mkMask3 (by omega) (by omega) (by omega) (by omega)] at h1
        rw [testBit_mkMask3 (by omega) (by omega) (by omega) (by omega)] at h2
        omega
      have hpi_eq (a : Nat) (ha : a < 5) (he : pi.val = a) : ptP pi = ptP ⟨a, ha⟩ :=
        congrArg ptP (Fin.ext he)
      have hri_eq (c : Nat) (hc1 : 5 ≤ c) (hc2 : c < 9) (he : 5 + ri.val = c) : ptR ri = ptR ⟨c - 5, by omega⟩ :=
        congrArg ptR (Fin.ext (show ri.val = c - 5 by omega))
      rcases hcov' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨hp', hr'⟩ := htb 0 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2
        rw [hpi_eq 0 (by decide) hp'] at hcontra
        rcases hr' with hr' | hr' <;> rw [hri_eq _ (by decide) (by decide) hr'] at hcontra <;>
          exact hcontra {p0, r0, r1} hB0 (by simp [ptP]) (by simp [ptR])
      · obtain ⟨hp', hr'⟩ := htb _ 7 8 hbb.1 (by decide) (by decide) (by decide) (by decide) h1 h2
        rw [hpi_eq _ hbb.1 hp', ← hb1eq] at hcontra
        rcases hr' with hr' | hr' <;> rw [hri_eq _ (by decide) (by decide) hr'] at hcontra <;>
          exact hcontra {b1, r2, r3} hB1 (by simp) (by simp [ptR])
      · obtain ⟨hp', hr'⟩ := htb 1 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2
        rw [hpi_eq 1 (by decide) hp'] at hcontra
        rcases hr' with hr' | hr' <;> rw [hri_eq _ (by decide) (by decide) hr'] at hcontra <;>
          exact hcontra {p1, r0, r2} hB2 (by simp [ptP]) (by simp [ptR])
      · obtain ⟨hp', hr'⟩ := htb _ 6 8 hbb.2.1 (by decide) (by decide) (by decide) (by decide) h1 h2
        rw [hpi_eq _ hbb.2.1 hp', ← hb2eq] at hcontra
        rcases hr' with hr' | hr' <;> rw [hri_eq _ (by decide) (by decide) hr'] at hcontra <;>
          exact hcontra {b2, r1, r3} hB3 (by simp) (by simp [ptR])
      · obtain ⟨hp', hr'⟩ := htb 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2
        rw [hpi_eq 2 (by decide) hp'] at hcontra
        rcases hr' with hr' | hr' <;> rw [hri_eq _ (by decide) (by decide) hr'] at hcontra <;>
          exact hcontra {p2, r0, r3} hB4 (by simp [ptP]) (by simp [ptR])
      · obtain ⟨hp', hr'⟩ := htb _ 6 7 hbb.2.2 (by decide) (by decide) (by decide) (by decide) h1 h2
        rw [hpi_eq _ hbb.2.2 hp', ← hb3eq] at hcontra
        rcases hr' with hr' | hr' <;> rw [hri_eq _ (by decide) (by decide) hr'] at hcontra <;>
          exact hcontra {b3, r1, r2} hB5 (by simp) (by simp [ptR])
    have hu1 := List.all_eq_true.mp pat12_uncovered_ok bi (List.mem_finRange bi)
    have hu2 := List.all_eq_true.mp hu1 pi (List.mem_finRange pi)
    have hu3 := List.all_eq_true.mp hu2 ri (List.mem_finRange ri)
    change ([mkMask3 0 5 6, mkMask3 (bTuple bi).1 7 8, mkMask3 1 5 7, mkMask3 (bTuple bi).2.1 6 8, mkMask3 2 5 8, mkMask3 (bTuple bi).2.2 6 7].any (fun m => m.testBit pi.val && m.testBit (5 + ri.val)) || (List.finRange 8).any (fun idx => (prEntry bi idx).1 == pi.val && (prEntry bi idx).2 == 5 + ri.val)) = true at hu3
    rw [hnot_cov, Bool.false_or] at hu3
    obtain ⟨idx, _, hidx⟩ := List.any_eq_true.mp hu3
    simp only [Bool.and_eq_true, beq_iff_eq] at hidx
    refine ⟨idx, u, huU, ?_⟩
    have hp_eq : pi = ⟨(prEntry bi idx).1, (prEntry_bounds bi idx).1⟩ := Fin.ext hidx.1.symm
    have hr_eq : ri = ⟨(prEntry bi idx).2 - 5, by have := prEntry_bounds bi idx; omega⟩ := Fin.ext (show ri.val = (prEntry bi idx).2 - 5 by omega)
    rw [← hp_eq, ← hr_eq]
    exact hbeq
  have hptP_mem (i : Fin 5) : ptP i ∈ P := by rw [hPeq5]; fin_cases i <;> simp [ptP]
  have hptR_mem (i : Fin 4) : ptR i ∈ R := by rw [hReq4]; fin_cases i <;> simp [ptR]

  let mkB (idx : Fin 8) (u : Fin 12) : Block :=
    {ptP ⟨(prEntry bi idx).1, (prEntry_bounds bi idx).1⟩,
     ptR ⟨(prEntry bi idx).2 - 5, by have := prEntry_bounds bi idx; omega⟩, u}
  have hU_pair (u : Fin 12) (hu : u ∈ U) :
      ∃ a b : Fin 8, a.val < b.val ∧
        (prEntry bi a).1 ≠ (prEntry bi b).1 ∧ (prEntry bi a).2 ≠ (prEntry bi b).2 ∧
        mkB a u ∈ K1 ∧ mkB b u ∈ K1 := by
    obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp (hUdeg u hu)
    have hA : A ∈ inc K1 u := hABeq.symm ▸ mem_insert_self _ _
    have hB : B ∈ inc K1 u := hABeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨a, uA, huA, hAeq⟩ := hK1_idx A (mem_filter.mp hA).1
    obtain ⟨b, uB, huB, hBeq⟩ := hK1_idx B (mem_filter.mp hB).1
    have huA_eq : uA = u := by
      have hm := (mem_filter.mp hA).2; rw [hAeq] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (disjoint_left.mp hPU (hptP_mem _) hu).elim
      · exact (disjoint_left.mp hRU (hptR_mem _) hu).elim
      · rfl
    have huB_eq : uB = u := by
      have hm := (mem_filter.mp hB).2; rw [hBeq] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (disjoint_left.mp hPU (hptP_mem _) hu).elim
      · exact (disjoint_left.mp hRU (hptR_mem _) hu).elim
      · rfl
    subst uA; subst uB
    have hAK1 : mkB a u ∈ K1 := by change {ptP _, ptR _, u} ∈ K1; rw [← hAeq]; exact (mem_filter.mp hA).1
    have hBK1 : mkB b u ∈ K1 := by change {ptP _, ptR _, u} ∈ K1; rw [← hBeq]; exact (mem_filter.mp hB).1
    have hpne : (prEntry bi a).1 ≠ (prEntry bi b).1 := fun h => by
      have hpu : ptP ⟨(prEntry bi a).1, (prEntry_bounds bi a).1⟩ ≠ u :=
        fun h' => disjoint_left.mp hPU (hptP_mem _) (h' ▸ hu)
      have hpe : ptP ⟨(prEntry bi a).1, (prEntry_bounds bi a).1⟩ =
          ptP ⟨(prEntry bi b).1, (prEntry_bounds bi b).1⟩ := congrArg ptP (Fin.ext h)
      have hEq := frame_unique hF (hK1L _ hAK1) (hK1L _ hBK1) hpu (by simp [mkB]) (by simp [mkB])
        (by rw [hpe]; simp [mkB]) (by simp [mkB])
      exact hAB (hAeq.trans (hEq.trans hBeq.symm))
    have hrne : (prEntry bi a).2 ≠ (prEntry bi b).2 := fun h => by
      have hru : ptR ⟨(prEntry bi a).2 - 5, by have := prEntry_bounds bi a; omega⟩ ≠ u :=
        fun h' => disjoint_left.mp hRU (hptR_mem _) (h' ▸ hu)
      have hre : ptR ⟨(prEntry bi a).2 - 5, by have := prEntry_bounds bi a; omega⟩ =
          ptR ⟨(prEntry bi b).2 - 5, by have := prEntry_bounds bi b; omega⟩ :=
        congrArg ptR (Fin.ext (show (prEntry bi a).2 - 5 = (prEntry bi b).2 - 5 by rw [h]))
      have hEq := frame_unique hF (hK1L _ hAK1) (hK1L _ hBK1) hru (by simp [mkB]) (by simp [mkB])
        (by rw [hre]; simp [mkB]) (by simp [mkB])
      exact hAB (hAeq.trans (hEq.trans hBeq.symm))
    have hab : a ≠ b := fun h => hpne (by rw [h])
    by_cases hlt : a.val < b.val
    · exact ⟨a, b, hlt, hpne, hrne, hAK1, hBK1⟩
    · exact ⟨b, a, by omega, hpne.symm, hrne.symm, hBK1, hAK1⟩
  have hidx_disj (u v : Fin 12) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
      (a b : Fin 8) (ha : mkB a u ∈ K1) (hb : mkB b v ∈ K1) : a ≠ b := by
    intro h; subst h
    have hpr : ptP ⟨(prEntry bi a).1, (prEntry_bounds bi a).1⟩ ≠
        ptR ⟨(prEntry bi a).2 - 5, by have := prEntry_bounds bi a; omega⟩ :=
      fun h' => disjoint_left.mp hPR (hptP_mem _) (h' ▸ hptR_mem _)
    have hEq := frame_unique hF (hK1L _ ha) (hK1L _ hb) hpr (by simp [mkB]) (by simp [mkB])
      (by simp [mkB]) (by simp [mkB])
    have hu_in : u ∈ mkB a v := hEq ▸ (by simp [mkB])
    simp only [mkB, mem_insert, mem_singleton] at hu_in
    rcases hu_in with rfl | rfl | rfl
    · exact disjoint_left.mp hPU (hptP_mem _) hu
    · exact disjoint_left.mp hRU (hptR_mem _) hu
    · exact huv rfl
  obtain ⟨v0, v1, v2, hv01, hv02, hv12, hUeqV⟩ := card_eq_three.mp hU3
  have hv0U : v0 ∈ U := hUeqV.symm ▸ mem_insert_self _ _
  have hv1U : v1 ∈ U := hUeqV.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hv2U : v2 ∈ U := hUeqV.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨a0, b0, ha0b0, hp0', hr0', hA0, hB0'⟩ := hU_pair v0 hv0U
  obtain ⟨a1, b1', ha1b1, hp1', hr1', hA1, hB1'⟩ := hU_pair v1 hv1U
  obtain ⟨a2, b2', ha2b2, hp2', hr2', hA2, hB2'⟩ := hU_pair v2 hv2U
  have ha01 : a0 ≠ a1 := hidx_disj v0 v1 hv0U hv1U hv01 a0 a1 hA0 hA1
  have ha02 : a0 ≠ a2 := hidx_disj v0 v2 hv0U hv2U hv02 a0 a2 hA0 hA2
  have ha12 : a1 ≠ a2 := hidx_disj v1 v2 hv1U hv2U hv12 a1 a2 hA1 hA2
  -- Sort (v0, v1, v2) so their first indices satisfy i1 < j1 < k1
  have hsort : ∃ (u0 u1 u2 : Fin 12) (i1 i2 j1 j2 k1 k2 : Fin 8),
      U = {u0, u1, u2} ∧ u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
      i1.val < i2.val ∧ i1.val < j1.val ∧ j1.val < j2.val ∧ j1.val < k1.val ∧ k1.val < k2.val ∧
      (prEntry bi i1).1 ≠ (prEntry bi i2).1 ∧ (prEntry bi i1).2 ≠ (prEntry bi i2).2 ∧
      (prEntry bi j1).1 ≠ (prEntry bi j2).1 ∧ (prEntry bi j1).2 ≠ (prEntry bi j2).2 ∧
      (prEntry bi k1).1 ≠ (prEntry bi k2).1 ∧ (prEntry bi k1).2 ≠ (prEntry bi k2).2 ∧
      mkB i1 u0 ∈ K1 ∧ mkB i2 u0 ∈ K1 ∧
      mkB j1 u1 ∈ K1 ∧ mkB j2 u1 ∈ K1 ∧
      mkB k1 u2 ∈ K1 ∧ mkB k2 u2 ∈ K1 := by
    have hperm (x y z : Fin 12) (h : ({x, y, z} : Block) = {v0, v1, v2}) : U = {x, y, z} :=
      hUeqV.trans h.symm
    by_cases h01 : a0.val < a1.val
    · by_cases h12 : a1.val < a2.val
      · exact ⟨v0, v1, v2, a0, b0, a1, b1', a2, b2', hUeqV, hv01, hv02, hv12,
          ha0b0, h01, ha1b1, h12, ha2b2, hp0', hr0', hp1', hr1', hp2', hr2', hA0, hB0', hA1, hB1', hA2, hB2'⟩
      · by_cases h02 : a0.val < a2.val
        · exact ⟨v0, v2, v1, a0, b0, a2, b2', a1, b1', hperm v0 v2 v1 (tri_acb v0 v1 v2),
            hv02, hv01, hv12.symm, ha0b0, h02, ha2b2, by have := Fin.val_ne_of_ne ha12; omega, ha1b1,
            hp0', hr0', hp2', hr2', hp1', hr1', hA0, hB0', hA2, hB2', hA1, hB1'⟩
        · exact ⟨v2, v0, v1, a2, b2', a0, b0, a1, b1', hperm v2 v0 v1 (tri_cab v0 v1 v2),
            hv02.symm, hv12.symm, hv01, ha2b2, by have := Fin.val_ne_of_ne ha02; omega, ha0b0, h01, ha1b1,
            hp2', hr2', hp0', hr0', hp1', hr1', hA2, hB2', hA0, hB0', hA1, hB1'⟩
    · by_cases h02 : a0.val < a2.val
      · exact ⟨v1, v0, v2, a1, b1', a0, b0, a2, b2', hperm v1 v0 v2 (tri_bac v0 v1 v2),
          hv01.symm, hv12, hv02, ha1b1, by have := Fin.val_ne_of_ne ha01; omega, ha0b0, h02, ha2b2,
          hp1', hr1', hp0', hr0', hp2', hr2', hA1, hB1', hA0, hB0', hA2, hB2'⟩
      · by_cases h12 : a1.val < a2.val
        · exact ⟨v1, v2, v0, a1, b1', a2, b2', a0, b0, hperm v1 v2 v0 (tri_bca v0 v1 v2),
            hv12, hv01.symm, hv02.symm, ha1b1, h12, ha2b2, by have := Fin.val_ne_of_ne ha02; omega, ha0b0,
            hp1', hr1', hp2', hr2', hp0', hr0', hA1, hB1', hA2, hB2', hA0, hB0'⟩
        · exact ⟨v2, v1, v0, a2, b2', a1, b1', a0, b0, hperm v2 v1 v0 (tri_cba v0 v1 v2),
            hv12.symm, hv02.symm, hv01.symm, ha2b2, by have := Fin.val_ne_of_ne ha12; omega, ha1b1,
            by have := Fin.val_ne_of_ne ha01; omega, ha0b0,
            hp2', hr2', hp1', hr1', hp0', hr0', hA2, hB2', hA1, hB1', hA0, hB0'⟩
  obtain ⟨u0, u1, u2, i1, i2, j1, j2, k1, k2, hUeq, hu01, hu02, hu12,
    hi12, hij1, hj12, hjk1, hk12, hpi, hri, hpj, hrj, hpk, hrk,
    hK_i1, hK_i2, hK_j1, hK_j2, hK_k1, hK_k2⟩ := hsort
  have hu0U : u0 ∈ U := hUeq.symm ▸ mem_insert_self _ _
  have hu1U : u1 ∈ U := hUeq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hu2U : u2 ∈ U := hUeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  let pt : Fin 12 → Fin 12 := fun i =>
    match i.val with
    | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
    | 5 => r0 | 6 => r1 | 7 => r2 | 8 => r3
    | 9 => u0 | 10 => u1 | _ => u2
  have hpt_surj : Function.Surjective pt := by
    intro w
    have hw : w ∈ P ∪ R ∪ U := hcov.symm ▸ mem_univ w
    rw [hPeq5, hReq4, hUeq] at hw
    simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl))
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
  have hpt_bij : Function.Bijective pt := Finite.surjective_iff_bijective.mp hpt_surj
  let e : Fin 12 ≃ Fin 12 := (Equiv.ofBijective pt hpt_bij).symm
  have he_symm (i : Fin 12) : e.symm i = pt i := rfl
  have hpt_P (a : Fin 5) : pt ⟨a.val, by omega⟩ = ptP a := by fin_cases a <;> rfl
  have hpt_R (a : Fin 4) : pt ⟨5 + a.val, by omega⟩ = ptR a := by fin_cases a <;> rfl
  have hmask3 (a b c : Fin 12) :
      bMask e {pt a, pt b, pt c} = mkMask3 a.val b.val c.val := by
    apply bMask_eq_of_iff (fun k hk => testBit_mkMask3_ge a.isLt b.isLt c.isLt hk)
    intro i
    rw [testBit_mkMask3 a.isLt b.isLt c.isLt i.isLt, he_symm]
    simp only [mem_insert, mem_singleton]
    have hpt_inj : Function.Injective pt := hpt_bij.1
    constructor
    · rintro (h | h | h)
      · left; exact congrArg pt (Fin.ext h)
      · right; left; exact congrArg pt (Fin.ext h)
      · right; right; exact congrArg pt (Fin.ext h)
    · rintro (h | h | h)
      · left; exact congrArg Fin.val (hpt_inj h)
      · right; left; exact congrArg Fin.val (hpt_inj h)
      · right; right; exact congrArg Fin.val (hpt_inj h)
  have hmask_mkB (idx : Fin 8) (c : Fin 12) :
      bMask e (mkB idx (pt c)) = mkMask3 (prEntry bi idx).1 (prEntry bi idx).2 c.val := by
    have hb := prEntry_bounds bi idx
    have h1 : pt ⟨(prEntry bi idx).1, by omega⟩ = ptP ⟨(prEntry bi idx).1, hb.1⟩ := hpt_P ⟨(prEntry bi idx).1, hb.1⟩
    have h2 : pt ⟨(prEntry bi idx).2, by omega⟩ = ptR ⟨(prEntry bi idx).2 - 5, by omega⟩ := by
      have h' := hpt_R ⟨(prEntry bi idx).2 - 5, by omega⟩
      have hfin : (⟨5 + ((prEntry bi idx).2 - 5), by omega⟩ : Fin 12) = ⟨(prEntry bi idx).2, by omega⟩ :=
        Fin.ext (show 5 + ((prEntry bi idx).2 - 5) = (prEntry bi idx).2 by omega)
      rwa [hfin] at h'
    simpa only [mkB, h1, h2] using hmask3 ⟨(prEntry bi idx).1, by omega⟩ ⟨(prEntry bi idx).2, by omega⟩ c
  let blk : Fin 12 → Block := fun m =>
    match m.val with
    | 0 => {p0, r0, r1} | 1 => {b1, r2, r3}
    | 2 => {p1, r0, r2} | 3 => {b2, r1, r3}
    | 4 => {p2, r0, r3} | 5 => {b3, r1, r2}
    | 6 => mkB i1 u0 | 7 => mkB i2 u0
    | 8 => mkB j1 u1 | 9 => mkB j2 u1
    | 10 => mkB k1 u2 | _ => mkB k2 u2
  have hblk_mem (m : Fin 12) : blk m ∈ (E19HighPairs.Big L).erase P := by
    fin_cases m
    · exact hK0sub hB0
    · exact hK0sub hB1
    · exact hK0sub hB2
    · exact hK0sub hB3
    · exact hK0sub hB4
    · exact hK0sub hB5
    · exact hK1sub hK_i1
    · exact hK1sub hK_i2
    · exact hK1sub hK_j1
    · exact hK1sub hK_j2
    · exact hK1sub hK_k1
    · exact hK1sub hK_k2
  have hblk_mask (m : Fin 12) : bMask e (blk m) = pat12Mask bi i1 i2 j1 j2 k1 k2 m := by
    have hbb := bTuple_bounds bi
    fin_cases m
    · exact hmask3 0 5 6
    · change bMask e {b1, r2, r3} = mkMask3 (bTuple bi).1 7 8
      have h1 : pt ⟨(bTuple bi).1, by omega⟩ = b1 := (hpt_P ⟨(bTuple bi).1, hbb.1⟩).trans hb1eq.symm
      have h7 : pt 7 = r2 := rfl; have h8 : pt 8 = r3 := rfl
      have hm := hmask3 ⟨(bTuple bi).1, by omega⟩ 7 8
      rw [h1, h7, h8] at hm; exact hm
    · exact hmask3 1 5 7
    · change bMask e {b2, r1, r3} = mkMask3 (bTuple bi).2.1 6 8
      have h1 : pt ⟨(bTuple bi).2.1, by omega⟩ = b2 := (hpt_P ⟨(bTuple bi).2.1, hbb.2.1⟩).trans hb2eq.symm
      have h6 : pt 6 = r1 := rfl; have h8 : pt 8 = r3 := rfl
      have hm := hmask3 ⟨(bTuple bi).2.1, by omega⟩ 6 8
      rw [h1, h6, h8] at hm; exact hm
    · exact hmask3 2 5 8
    · change bMask e {b3, r1, r2} = mkMask3 (bTuple bi).2.2 6 7
      have h1 : pt ⟨(bTuple bi).2.2, by omega⟩ = b3 := (hpt_P ⟨(bTuple bi).2.2, hbb.2.2⟩).trans hb3eq.symm
      have h6 : pt 6 = r1 := rfl; have h7 : pt 7 = r2 := rfl
      have hm := hmask3 ⟨(bTuple bi).2.2, by omega⟩ 6 7
      rw [h1, h6, h7] at hm; exact hm
    · exact hmask_mkB i1 9
    · exact hmask_mkB i2 9
    · exact hmask_mkB j1 10
    · exact hmask_mkB j2 10
    · exact hmask_mkB k1 11
    · exact hmask_mkB k2 11
  exact pat12_finalize hF hnot6 e bi i1 i2 j1 j2 k1 k2 hi12 hij1 hj12 hjk1 hk12
    (hidx_disj u1 u0 hu1U hu0U hu01.symm j1 i2 hK_j1 hK_i2)
    (hidx_disj u1 u0 hu1U hu0U hu01.symm j2 i2 hK_j2 hK_i2)
    (hidx_disj u2 u0 hu2U hu0U hu02.symm k1 i2 hK_k1 hK_i2)
    (hidx_disj u2 u1 hu2U hu1U hu12.symm k1 j2 hK_k1 hK_j2)
    (hidx_disj u2 u0 hu2U hu0U hu02.symm k2 i2 hK_k2 hK_i2)
    (hidx_disj u2 u1 hu2U hu1U hu12.symm k2 j2 hK_k2 hK_j2)
    hpi hri hpj hrj hpk hrk hPBig blk hblk_mem hblk_mask hK_card

set_option maxHeartbeats 1500000 in
private lemma close_thirteen_pentad {L M S : Space} (h : E19H1H2H4.Setup L)
    (hmin : E19HighPairs.MinCritical L M S) (hv84 : volume S ≤ 84)
    (h3 : (E19HighPairs.high S).card = 3)
    (hpairU : ∀ u ∈ E19HighPairs.high S, 7 ≤ E19HighPairs.pairDegree L u)
    (hn5 : (L.filter fun a => a.card = 5).card = 1)
    (hn4 : (L.filter fun a => a.card = 4).card = 0)
    (hn3 : (L.filter fun a => a.card = 3).card = 12) : False := by
  have hF := mk_frame h
  have hc := mk_core hmin hv84
  let U := E19HighPairs.high S
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size hF) (Frame.linear hF) (Frame.cover hF)
  obtain ⟨P, hPL, hP5⟩ := Frame.pentad hF
  have hPU : Disjoint P U := pentad_disjoint_high hF hc hv84 (by omega) hPL hP5
  let R : Block := (univ \ P) \ U
  have hPR : Disjoint P R := disjoint_left.mpr fun x hxP hxR =>
    (mem_sdiff.mp (mem_sdiff.mp hxR).1).2 hxP
  have hRU : Disjoint R U := disjoint_left.mpr fun x hxR hxU =>
    (mem_sdiff.mp hxR).2 hxU
  have hcov : P ∪ R ∪ U = univ := by
    ext x
    simp only [R, mem_union, mem_sdiff, mem_univ, true_and, iff_true]
    by_cases hxP : x ∈ P
    · exact Or.inl (Or.inl hxP)
    · by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl (Or.inr ⟨hxP, hxU⟩)
  have hRcard : R.card = 4 := by
    have hu : (P ∪ R ∪ U).card = 12 := by rw [hcov, card_univ, Fintype.card_fin]
    have hd1 : Disjoint (P ∪ R) U := disjoint_union_left.mpr ⟨hPU, hRU⟩
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hPR, hP5, h3] at hu
    omega
  let K := (E19HighPairs.Big L).erase P
  have hPBig : P ∈ E19HighPairs.Big L := mem_filter.mpr ⟨hPL, by omega⟩
  have hKsub : K ⊆ L := (erase_subset _ _).trans (filter_subset _ _)
  have hBig13 : (E19HighPairs.Big L).card = 13 := by
    have hpart : E19HighPairs.Big L = (L.filter fun a => a.card = 3) ∪
        ((L.filter fun a => a.card = 4) ∪ (L.filter fun a => a.card = 5)) := by
      ext b; simp only [E19HighPairs.Big, mem_union, mem_filter]
      constructor
      · rintro ⟨hbL, hb3⟩
        have := Frame.upper hF b hbL
        rcases (by omega : b.card = 3 ∨ b.card = 4 ∨ b.card = 5) with h3' | h4' | h5'
        · exact Or.inl ⟨hbL, h3'⟩
        · exact Or.inr (Or.inl ⟨hbL, h4'⟩)
        · exact Or.inr (Or.inr ⟨hbL, h5'⟩)
      · rintro (⟨hbL, h'⟩ | ⟨hbL, h'⟩ | ⟨hbL, h'⟩) <;> exact ⟨hbL, by omega⟩
    have hd1 : Disjoint (L.filter fun a => a.card = 4) (L.filter fun a => a.card = 5) :=
      disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (L.filter fun a => a.card = 3)
        ((L.filter fun a => a.card = 4) ∪ (L.filter fun a => a.card = 5)) :=
      disjoint_left.mpr fun b h1 h2 => by
        have := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with h' | h' <;> have := (mem_filter.mp h').2 <;> omega
    rw [hpart, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hn3, hn4, hn5]
  have hKcard : K.card = 12 := by
    have h1 := card_erase_add_one hPBig; change K.card + 1 = (E19HighPairs.Big L).card at h1; omega
  have hK3 (b : Block) (hb : b ∈ K) : b.card = 3 ∧ (b ∩ P).card ≤ 1 := by
    obtain ⟨hbP, hbBig⟩ := mem_erase.mp hb
    obtain ⟨hbL, hb3⟩ := mem_filter.mp hbBig
    have hlin := Frame.linear hF b hbL P hPL hbP
    have hup := Frame.upper hF b hbL
    have hne4 : b.card ≠ 4 := fun h4' => by
      have hpos : 0 < (L.filter fun a => a.card = 4).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4'⟩⟩
      omega
    have hne5 : b.card ≠ 5 := fun h5' => by
      have hsub : ({P, b} : Space) ⊆ L.filter fun a => a.card = 5 :=
        insert_subset (mem_filter.mpr ⟨hPL, hP5⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbL, h5'⟩))
      have hc2 := card_le_card hsub
      rw [card_pair hbP.symm, hn5] at hc2
      omega
    exact ⟨by omega, hlin⟩
  have hUdeg_le (u : Fin 12) (hu : u ∈ U) : (inc K u).card ≤ 2 := by
    have h11 : ∑ b ∈ inc L u, (b.card - 1) = 11 := sum_inc_card_sub_one_eq_11 hL u
    have hpart : inc L u = inc (E2 L) u ∪ inc K u := by
      ext b
      simp only [inc, E2, K, E19HighPairs.Big, mem_union, mem_filter, mem_erase]
      constructor
      · rintro ⟨hbL, hub⟩
        have hb2 := Frame.size hF b hbL
        by_cases h2 : b.card = 2
        · exact Or.inl ⟨⟨hbL, h2⟩, hub⟩
        · refine Or.inr ⟨⟨fun hEq => disjoint_left.mp hPU (hEq ▸ hub) hu, ⟨hbL, by omega⟩⟩, hub⟩
      · rintro (⟨⟨hbL, _⟩, hub⟩ | ⟨⟨_, hbL, _⟩, hub⟩) <;> exact ⟨hbL, hub⟩
    have hdisj_inc : Disjoint (inc (E2 L) u) (inc K u) := disjoint_left.mpr fun b hb1 hb2 => by
      have := (mem_filter.mp (mem_filter.mp hb1).1).2
      have := (hK3 b (mem_filter.mp hb2).1).1; omega
    rw [hpart, sum_union hdisj_inc] at h11
    have hp2 : ∑ b ∈ inc (E2 L) u, (b.card - 1) = E19HighPairs.pairDegree L u := by
      have h1 : ∀ b ∈ inc (E2 L) u, b.card - 1 = 1 := fun b hb => by
        have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
      rfl
    have hk2 : ∑ b ∈ inc K u, (b.card - 1) = 2 * (inc K u).card := by
      rw [sum_congr rfl fun b hb => by rw [(hK3 b (mem_filter.mp hb).1).1]]
      simp [Nat.mul_comm]
    rw [hp2, hk2] at h11
    have hp7 := hpairU u hu
    omega
  have hW_point (b : Block) (hb : b ∈ K) :
      2 ≤ 2 * (b ∩ R).card.choose 2 + 2 * (b ∩ U).card := by
    obtain ⟨hb3, hbp⟩ := hK3 b hb
    have hsp := block_split_three hPR hPU hRU hcov b
    exact weight_ineq_u3 hbp (by omega)
  have hR_bound : ∑ b ∈ K, (b ∩ R).card.choose 2 ≤ 6 := by
    have hi := E19HighPairs.high_incidence hF hKsub R
    rw [hRcard] at hi; exact hi
  have hU_bound : ∑ b ∈ K, (b ∩ U).card ≤ 6 := by
    rw [← E19HighPairs.sum_degree K U]
    calc
      ∑ u ∈ U, (inc K u).card ≤ ∑ _u ∈ U, 2 := sum_le_sum hUdeg_le
      _ = 6 := by simp [U, h3]
  have hsum_ineq : 24 ≤ 2 * (∑ b ∈ K, (b ∩ R).card.choose 2) + 2 * (∑ b ∈ K, (b ∩ U).card) := by
    have h1 := sum_le_sum hW_point
    rw [sum_const, smul_eq_mul, hKcard, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    exact h1
  have hR_eq : ∑ b ∈ K, (b ∩ R).card.choose 2 = 6 := by omega
  have hU_eq (u : Fin 12) (hu : u ∈ U) : (inc K u).card = 2 := by
    by_contra hne
    have hlt : (inc K u).card < 2 := by have := hUdeg_le u hu; omega
    have hstr : ∑ x ∈ U, (inc K x).card < 6 := by
      have h1 := sum_lt_sum hUdeg_le ⟨u, hu, hlt⟩
      rw [sum_const, smul_eq_mul, h3] at h1; exact h1
    change ∑ x ∈ U, E19HighPairs.degree K x < 6 at hstr
    rw [E19HighPairs.sum_degree K U] at hstr
    omega
  have hW_eq (b : Block) (hb : b ∈ K) :
      2 = 2 * (b ∩ R).card.choose 2 + 2 * (b ∩ U).card := by
    by_contra hne
    have hlt : 2 < 2 * (b ∩ R).card.choose 2 + 2 * (b ∩ U).card := by have := hW_point b hb; omega
    have hstr : 24 < 2 * (∑ b ∈ K, (b ∩ R).card.choose 2) + 2 * (∑ b ∈ K, (b ∩ U).card) := by
      have h1 := sum_lt_sum hW_point ⟨b, hb, hlt⟩
      rw [sum_const, smul_eq_mul, hKcard, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
      exact h1
    omega
  have hK_types (b : Block) (hb : b ∈ K) :
      b.card = 3 ∧ (b ∩ P).card = 1 ∧
      (((b ∩ R).card = 2 ∧ (b ∩ U).card = 0) ∨ ((b ∩ R).card = 1 ∧ (b ∩ U).card = 1)) := by
    obtain ⟨hb3, hbp⟩ := hK3 b hb
    have hsp := block_split_three hPR hPU hRU hcov b
    obtain ⟨hp1, hru⟩ := weight_eq_u3 hbp (by omega) (hW_eq b hb)
    exact ⟨hb3, hp1, hru⟩
  let K0 : Space := K.filter fun b => (b ∩ R).card = 2
  let K1 : Space := K.filter fun b => (b ∩ R).card = 1
  have hKsplit : K = K0 ∪ K1 := by
    ext b; simp only [K0, K1, mem_union, mem_filter]
    constructor
    · intro hb; rcases (hK_types b hb).2.2 with ⟨h2, _⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨hb, h2⟩
      · exact Or.inr ⟨hb, h1⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hK01disj : Disjoint K0 K1 := disjoint_left.mpr fun b h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hK0card : K0.card = 6 := by
    have hsum0 : ∑ b ∈ K, (b ∩ R).card.choose 2 = K0.card := by
      rw [hKsplit, sum_union hK01disj]
      have h0 : ∑ b ∈ K0, (b ∩ R).card.choose 2 = K0.card := by
        rw [sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]]; simp
      have h1 : ∑ b ∈ K1, (b ∩ R).card.choose 2 = 0 := by
        rw [sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]]; simp
      rw [h0, h1, add_zero]
    omega
  have hUdegK1 (u : Fin 12) (hu : u ∈ U) : (inc K1 u).card = 2 := by
    have heq : inc K1 u = inc K u := by
      ext b; simp only [inc, K1, mem_filter]
      constructor
      · rintro ⟨⟨hbK, _⟩, hub⟩; exact ⟨hbK, hub⟩
      · rintro ⟨hbK, hub⟩
        refine ⟨⟨hbK, ?_⟩, hub⟩
        have hpos : 0 < (b ∩ U).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨hub, hu⟩⟩
        rcases (hK_types b hbK).2.2 with ⟨_, h0⟩ | ⟨h1, _⟩
        · omega
        · exact h1
    rw [heq]; exact hU_eq u hu
  have hK0_pair (r1 : Fin 12) (hr1 : r1 ∈ R) (r2 : Fin 12) (hr2 : r2 ∈ R) (hne : r1 ≠ r2) :
      ∃ b ∈ K0, r1 ∈ b ∧ r2 ∈ b := by
    let f : Block → Block := fun b => b ∩ R
    have hf_maps : ∀ b ∈ K0, f b ∈ R.powersetCard 2 := fun b hb =>
      mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hb).2⟩
    have hf_inj : Set.InjOn f (K0 : Set Block) := by
      intro a ha b hb heq
      dsimp only [f] at heq
      obtain ⟨x, y, hxy, hxyEq⟩ := card_eq_two.mp (mem_filter.mp (mem_coe.mp ha)).2
      exact frame_unique hF (hKsub (mem_filter.mp (mem_coe.mp ha)).1)
        (hKsub (mem_filter.mp (mem_coe.mp hb)).1) hxy
        (mem_inter.mp (hxyEq ▸ mem_insert_self x {y})).1
        (mem_inter.mp (hxyEq ▸ mem_insert_of_mem (mem_singleton_self y))).1
        (mem_inter.mp (heq ▸ hxyEq ▸ mem_insert_self x {y})).1
        (mem_inter.mp (heq ▸ hxyEq ▸ mem_insert_of_mem (mem_singleton_self y))).1
    have himg : K0.image f = R.powersetCard 2 :=
      eq_of_subset_of_card_le (image_subset_iff.mpr hf_maps)
        (by rw [card_image_of_injOn hf_inj, hK0card, card_powersetCard, hRcard]; decide)
    have hmem : ({r1, r2} : Block) ∈ K0.image f := by
      rw [himg]
      exact mem_powersetCard.mpr ⟨insert_subset hr1 (singleton_subset_iff.mpr hr2), card_pair hne⟩
    obtain ⟨b, hb, hfb⟩ := mem_image.mp hmem
    exact ⟨b, hb, (mem_inter.mp (hfb.symm ▸ mem_insert_self r1 {r2})).1,
      (mem_inter.mp (hfb.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).1⟩
  have hK1_decomp (b : Block) (hb : b ∈ K1) :
      ∃ p ∈ P, ∃ r ∈ R, ∃ u ∈ U, b = {p, r, u} := by
    have hbK := (mem_filter.mp hb).1
    obtain ⟨hb3, hbP, hru⟩ := hK_types b hbK
    have hbR : (b ∩ R).card = 1 := (mem_filter.mp hb).2
    have hbU : (b ∩ U).card = 1 := by rcases hru with ⟨h2, _⟩ | ⟨_, h1⟩ <;> omega
    obtain ⟨p, hpeq⟩ := card_eq_one.mp hbP
    obtain ⟨r, hreq⟩ := card_eq_one.mp hbR
    obtain ⟨u, hueq⟩ := card_eq_one.mp hbU
    have hp := mem_inter.mp (hpeq.symm ▸ mem_singleton_self p)
    have hr := mem_inter.mp (hreq.symm ▸ mem_singleton_self r)
    have hu := mem_inter.mp (hueq.symm ▸ mem_singleton_self u)
    have hpr : p ≠ r := fun h => disjoint_left.mp hPR hp.2 (h ▸ hr.2)
    have hpu : p ≠ u := fun h => disjoint_left.mp hPU hp.2 (h ▸ hu.2)
    have hru' : r ≠ u := fun h => disjoint_left.mp hRU hr.2 (h ▸ hu.2)
    have hsub : ({p, r, u} : Block) ⊆ b :=
      insert_subset hp.1 (insert_subset hr.1 (singleton_subset_iff.mpr hu.1))
    have hc3 : ({p, r, u} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [hpr, hpu]), card_pair hru']
    exact ⟨p, hp.2, r, hr.2, u, hu.2, (eq_of_subset_of_card_le hsub (by rw [hc3, hb3])).symm⟩
  -- Enumerate R = {r0, r1, r2, r3} and extract the 6 blocks of K0
  obtain ⟨r0, r1, r2, r3, hr01, hr02, hr03, hr12, hr13, hr23, hReq4⟩ := card_eq_four_ext hRcard
  have hr0R : r0 ∈ R := hReq4.symm ▸ mem_insert_self _ _
  have hr1R : r1 ∈ R := hReq4.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hr2R : r2 ∈ R := hReq4.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hr3R : r3 ∈ R := hReq4.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hK0_triple (a b : Fin 12) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
      ∃ q ∈ P, ({q, a, b} : Block) ∈ K0 := by
    obtain ⟨B, hBK0, haB, hbB⟩ := hK0_pair a ha b hb hab
    obtain ⟨q, hqeq⟩ := card_eq_one.mp (hK_types B (mem_filter.mp hBK0).1).2.1
    have hq := mem_inter.mp (hqeq.symm ▸ mem_singleton_self q)
    have hqa : q ≠ a := fun h => disjoint_left.mp hPR hq.2 (h ▸ ha)
    have hqb : q ≠ b := fun h => disjoint_left.mp hPR hq.2 (h ▸ hb)
    have hsub : ({q, a, b} : Block) ⊆ B := insert_subset hq.1 (insert_subset haB (singleton_subset_iff.mpr hbB))
    have hc3 : ({q, a, b} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [hqa, hqb]), card_pair hab]
    have hBeq : B = {q, a, b} :=
      (eq_of_subset_of_card_le hsub (by rw [hc3, (hK_types B (mem_filter.mp hBK0).1).1])).symm
    exact ⟨q, hq.2, hBeq ▸ hBK0⟩
  obtain ⟨p0, hp0P, hB0⟩ := hK0_triple r0 r1 hr0R hr1R hr01
  obtain ⟨b1, hb1P, hB1⟩ := hK0_triple r2 r3 hr2R hr3R hr23
  obtain ⟨p1, hp1P, hB2⟩ := hK0_triple r0 r2 hr0R hr2R hr02
  obtain ⟨b2, hb2P, hB3⟩ := hK0_triple r1 r3 hr1R hr3R hr13
  obtain ⟨p2, hp2P, hB4⟩ := hK0_triple r0 r3 hr0R hr3R hr03
  obtain ⟨b3, hb3P, hB5⟩ := hK0_triple r1 r2 hr1R hr2R hr12
  have hK0_share_ne (pa pb ra rb rc : Fin 12) (hpaP : pa ∈ P) (hraR : ra ∈ R) (hrbR : rb ∈ R)
      (hrab : ra ≠ rb) (hrbc : rb ≠ rc)
      (h1 : ({pa, ra, rb} : Block) ∈ K0) (h2 : ({pb, ra, rc} : Block) ∈ K0) : pa ≠ pb := by
    intro h; subst h
    have hpr : pa ≠ ra := fun h' => disjoint_left.mp hPR hpaP (h' ▸ hraR)
    have hEq := frame_unique hF (hKsub (mem_filter.mp h1).1) (hKsub (mem_filter.mp h2).1) hpr
      (by simp) (by simp) (by simp) (by simp)
    have hrb_in : rb ∈ ({pa, ra, rc} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hrb_in
    rcases hrb_in with rfl | rfl | rfl
    · exact disjoint_left.mp hPR hpaP hrbR
    · exact hrab rfl
    · exact hrbc rfl
  have hp01 : p0 ≠ p1 := hK0_share_ne p0 p1 r0 r1 r2 hp0P hr0R hr1R hr01 hr12 hB0 hB2
  have hp02 : p0 ≠ p2 := hK0_share_ne p0 p2 r0 r1 r3 hp0P hr0R hr1R hr01 hr13 hB0 hB4
  have hp12 : p1 ≠ p2 := hK0_share_ne p1 p2 r0 r2 r3 hp1P hr0R hr2R hr02 hr23 hB2 hB4
  have hPsub3 : ({p0, p1, p2} : Block) ⊆ P :=
    insert_subset hp0P (insert_subset hp1P (singleton_subset_iff.mpr hp2P))
  have hP3c : ({p0, p1, p2} : Block).card = 3 := by
    rw [card_insert_of_notMem (by simp [hp01, hp02]), card_pair hp12]
  have hPrem : (P \ {p0, p1, p2}).card = 2 := by rw [card_sdiff_of_subset hPsub3, hP5, hP3c]
  obtain ⟨p3, p4, hp34, hP34eq⟩ := card_eq_two.mp hPrem
  have hp3n : p3 ∉ ({p0, p1, p2} : Block) := (mem_sdiff.mp (hP34eq.symm ▸ mem_insert_self _ _)).2
  have hp4n : p4 ∉ ({p0, p1, p2} : Block) := (mem_sdiff.mp (hP34eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
  have hPeq5 : P = {p0, p1, p2, p3, p4} := by
    have := union_sdiff_of_subset hPsub3; rw [hP34eq] at this
    ext x; rw [← this]; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hB_swap (q a b : Fin 12) (hb : ({q, a, b} : Block) ∈ K0) : ({q, b, a} : Block) ∈ K0 := by
    convert hb using 1; ext w; simp; tauto
  have hb1_ne1 : b1 ≠ p1 := hK0_share_ne b1 p1 r2 r3 r0 hb1P hr2R hr3R hr23 hr03.symm hB1 (hB_swap p1 r0 r2 hB2)
  have hb1_ne2 : b1 ≠ p2 := hK0_share_ne b1 p2 r3 r2 r0 hb1P hr3R hr2R hr23.symm hr02.symm (hB_swap b1 r2 r3 hB1) (hB_swap p2 r0 r3 hB4)
  have hb2_ne0 : b2 ≠ p0 := hK0_share_ne b2 p0 r1 r3 r0 hb2P hr1R hr3R hr13 hr03.symm hB3 (hB_swap p0 r0 r1 hB0)
  have hb2_ne2 : b2 ≠ p2 := hK0_share_ne b2 p2 r3 r1 r0 hb2P hr3R hr1R hr13.symm hr01.symm (hB_swap b2 r1 r3 hB3) (hB_swap p2 r0 r3 hB4)
  have hb3_ne0 : b3 ≠ p0 := hK0_share_ne b3 p0 r1 r2 r0 hb3P hr1R hr2R hr12 hr02.symm hB5 (hB_swap p0 r0 r1 hB0)
  have hb3_ne1 : b3 ≠ p1 := hK0_share_ne b3 p1 r2 r1 r0 hb3P hr2R hr1R hr12.symm hr01.symm (hB_swap b3 r1 r2 hB5) (hB_swap p1 r0 r2 hB2)
  have hb12 : b1 ≠ b2 := hK0_share_ne b1 b2 r3 r2 r1 hb1P hr3R hr2R hr23.symm hr12.symm (hB_swap b1 r2 r3 hB1) (hB_swap b2 r1 r3 hB3)
  have hb13 : b1 ≠ b3 := hK0_share_ne b1 b3 r2 r3 r1 hb1P hr2R hr3R hr23 hr13.symm hB1 (hB_swap b3 r1 r2 hB5)
  have hb23 : b2 ≠ b3 := hK0_share_ne b2 b3 r1 r3 r2 hb2P hr1R hr3R hr13 hr23.symm hB3 hB5
  have hb1_in : b1 ∈ ({p0, p3, p4} : Block) := by
    rw [hPeq5] at hb1P; simp only [mem_insert, mem_singleton] at hb1P ⊢; tauto
  have hb2_in : b2 ∈ ({p1, p3, p4} : Block) := by
    rw [hPeq5] at hb2P; simp only [mem_insert, mem_singleton] at hb2P ⊢; tauto
  have hb3_in : b3 ∈ ({p2, p3, p4} : Block) := by
    rw [hPeq5] at hb3P; simp only [mem_insert, mem_singleton] at hb3P ⊢; tauto
  by_cases hpat0 : b1 = p0 ∧ b2 = p1 ∧ b3 = p2
  · rcases hpat0 with ⟨rfl, rfl, rfl⟩
    exact u3_pat0_branch hF hc hPR hPU hRU hcov hPBig hBig13 (filter_subset _ _) (filter_subset _ _)
      hK01disj h3 hRcard hUdegK1 hK1_decomp hK0_pair hPeq5 hReq4
      hp01 hp02 hp12 hp34 hp3n hp4n hr01 hr02 hr03 hr12 hr13 hr23 hB0 hB1 hB2 hB3 hB4 hB5
  · exact u3_pat12_branch hF (E19H1H2H4.Setup.not_six h) hPR hPU hRU hcov hPBig hKcard
      (filter_subset _ _) (filter_subset _ _) hK01disj h3 hUdegK1 hK1_decomp hPeq5 hReq4
      hp01 hp02 hp12 hp34 hp3n hp4n hr01 hr02 hr03 hr12 hr13 hr23
      hb1_in hb2_in hb3_in hb12 hb13 hb23 hpat0 hB0 hB1 hB2 hB3 hB4 hB5

theorem close_three {L M S : Space} (h : E19H1H2H4.Setup L)
    (hmin : E19HighPairs.MinCritical L M S) (hv84 : volume S ≤ 84)
    (hvc : ∀ e ∈ E2 S, ∃ v ∈ E19HighPairs.high S, v ∈ e)
    (h3 : (E19HighPairs.high S).card = 3) : False := by
  have hF := mk_frame h
  have hc := mk_core hmin hv84
  let U := E19HighPairs.high S
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size hF) (Frame.linear hF) (Frame.cover hF)
  have h9S (v : Fin 12) (hv : v ∈ U) : 9 ≤ deg S v := by
    have h8 : 8 ≤ deg S v := (mem_filter.mp hv).2
    by_cases hveq : deg S v = 8
    · have hsub := deg_eight_neighbors_in_high hF hc hv84 hveq
      have hcard := card_le_card hsub
      rw [neighbors_card_eq_pairDegree, card_erase_of_mem hv, h3] at hcard
      have hpl := E19HighPairs.pair_lower hF (CriticalCore.sub hc) v
      change 2 * deg S v ≤ 11 + E19HighPairs.pairDegree S v at hpl
      omega
    · omega
  have hpairS (v : Fin 12) (hv : v ∈ U) : 7 ≤ E19HighPairs.pairDegree S v := by
    have h9 := h9S v hv
    have hpl := E19HighPairs.pair_lower hF (CriticalCore.sub hc) v
    change 2 * deg S v ≤ 11 + E19HighPairs.pairDegree S v at hpl
    omega
  have hpairU (v : Fin 12) (hv : v ∈ U) : 7 ≤ E19HighPairs.pairDegree L v :=
    (hpairS v hv).trans (card_le_card (filter_subset_filter _ (filter_subset_filter _ (CriticalCore.sub hc))))
  by_cases h12 : (E19HighPairs.Big S).card ≤ 12
  · exact close_small_pentad hF hc hvc (E19H1H2H4.Setup.five_upper h) h3 h12
  · have hBig13_le : 13 ≤ (E19HighPairs.Big L).card :=
      (by omega : 13 ≤ (E19HighPairs.Big S).card).trans
        (card_le_card (filter_subset_filter _ (CriticalCore.sub hc)))
    have hE2S_ge : 18 ≤ (E2 S).card := by
      have h21 : 21 ≤ ∑ u ∈ U, E19HighPairs.pairDegree S u := by
        calc
          21 = ∑ _u ∈ U, 7 := by simp [U, h3]
          _ ≤ _ := sum_le_sum hpairS
      have hsum : ∑ u ∈ U, E19HighPairs.pairDegree S u = ∑ e ∈ E2 S, (e ∩ U).card :=
        E19HighPairs.sum_degree (E2 S) U
      have hterm (e : Block) (he : e ∈ E2 S) : (e ∩ U).card ≤ 1 + (e ∩ U).card.choose 2 := by
        have h2 := (card_le_card (inter_subset_left : e ∩ U ⊆ e)).trans_eq (mem_filter.mp he).2
        interval_cases (e ∩ U).card <;> decide
      have hbd := sum_le_sum hterm
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hbd
      have hinc := E19HighPairs.high_incidence hF ((filter_subset (fun b : Block => b.card = 2) S).trans (CriticalCore.sub hc)) U
      change (∑ e ∈ E2 S, (e ∩ U).card.choose 2) ≤ U.card.choose 2 at hinc
      rw [h3] at hinc
      change (∑ e ∈ E2 S, (e ∩ U).card.choose 2) ≤ 3 at hinc
      rw [hsum] at h21
      change (∑ e ∈ E2 S, (e ∩ U).card) ≤ (E2 S).card + ∑ e ∈ E2 S, (e ∩ U).card.choose 2 at hbd
      omega
    have hE2L_ge : 18 ≤ (E2 L).card := hE2S_ge.trans (card_le_card (filter_subset_filter (fun b : Block => b.card = 2) (CriticalCore.sub hc)))
    obtain ⟨hc_id, hp_id, _, _, _⟩ := identities_12 hL (Frame.upper hF)
    have hBig_eq_sum : (E19HighPairs.Big L).card = (L.filter fun a => a.card = 3).card +
        (L.filter fun a => a.card = 4).card + (L.filter fun a => a.card = 5).card := by
      have hpart : E19HighPairs.Big L = (L.filter fun a => a.card = 3) ∪
          ((L.filter fun a => a.card = 4) ∪ (L.filter fun a => a.card = 5)) := by
        ext b; simp only [E19HighPairs.Big, mem_union, mem_filter]
        constructor
        · rintro ⟨hbL, hb3⟩
          have := Frame.upper hF b hbL
          rcases (by omega : b.card = 3 ∨ b.card = 4 ∨ b.card = 5) with h3' | h4' | h5'
          · exact Or.inl ⟨hbL, h3'⟩
          · exact Or.inr (Or.inl ⟨hbL, h4'⟩)
          · exact Or.inr (Or.inr ⟨hbL, h5'⟩)
        · rintro (⟨hbL, h'⟩ | ⟨hbL, h'⟩ | ⟨hbL, h'⟩) <;> exact ⟨hbL, by omega⟩
      have hd1 : Disjoint (L.filter fun a => a.card = 4) (L.filter fun a => a.card = 5) :=
        disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hd2 : Disjoint (L.filter fun a => a.card = 3)
          ((L.filter fun a => a.card = 4) ∪ (L.filter fun a => a.card = 5)) :=
        disjoint_left.mpr fun b h1 h2 => by
          have := (mem_filter.mp h1).2
          rcases mem_union.mp h2 with h' | h' <;> have := (mem_filter.mp h').2 <;> omega
      rw [hpart, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; omega
    have h5_lo : 1 ≤ (L.filter fun a => a.card = 5).card := E19H1H2H4.Setup.five_lower h
    have hL35 := Frame.card_upper hF
    have hn2_eq : (L.filter fun a => a.card = 2).card = (E2 L).card := rfl
    exact close_thirteen_pentad h hmin hv84 h3 hpairU (by omega) (by omega) (by omega)

end E19PentadThreeHigh

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro L M S h _ _ _ hmin hv84 hvc h3
  exact E19PentadThreeHigh.close_three h hmin hv84 hvc h3
