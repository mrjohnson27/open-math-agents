import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-! Exact weight equality and six-coloring of large blocks rule out four high points. -/

open private Space IsProper Colorable inc deg E2 L3
  IsLinSpace IsLinSpace.mk sum_inc_card_sub_one_eq_11 kempe_color_hits_partner_12
  identities_12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private E19H1H2H4.Setup E19H1H2H4.ProperCol E19H1H2H4.Colorable E19H1H2H4.L3
  E19H1H2H4.Setup.size E19H1H2H4.Setup.linear E19H1H2H4.Setup.covers
  E19H1H2H4.Setup.upper E19H1H2H4.Setup.five_lower E19H1H2H4.Setup.lines_upper
  E19H1H2H4.Setup.support E19H1H2H4.Setup.not_six
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

open private E19HighPairs.Frame E19HighPairs.Frame.mk E19HighPairs.Frame.size
  E19HighPairs.Frame.linear E19HighPairs.Frame.cover E19HighPairs.Frame.upper
  E19HighPairs.Frame.pentad E19HighPairs.Frame.card_upper E19HighPairs.Frame.full
  E19HighPairs.MinCritical E19HighPairs.high E19HighPairs.degree
  E19HighPairs.pairDegree E19HighPairs.largeDegree E19HighPairs.Big
  E19HighPairs.Block E19HighPairs.volume
  E19HighPairs.pair_lower E19HighPairs.pentad_budget E19HighPairs.high_incidence
  E19HighPairs.sum_degree E19HighPairs.volume_upper E19HighPairs.degree_split
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1

namespace E19PentadFourHigh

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




private def pPair : Fin 3 → Fin 5 × Fin 5
  | 0 => (2, 3)
  | 1 => (2, 4)
  | 2 => (3, 4)

private def mkMask (a b c : Nat) : Nat := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

private def u4Mask (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3) : Fin 12 → Nat
  | 0 => 31
  | 1 => mkMask 0 6 7
  | 2 => mkMask 1 5 7
  | 3 => mkMask 2 5 6
  | 4 => mkMask 0 5 8
  | 5 => mkMask 3 5 9
  | 6 => mkMask 4 5 10
  | 7 => mkMask 1 6 (8 + b0.val)
  | 8 => mkMask 3 6 (8 + b1.val)
  | 9 => mkMask 4 6 (8 + b2.val)
  | 10 => mkMask (pPair pi).1.val 7 (8 + c0.val)
  | 11 => mkMask (pPair pi).2.val 7 (8 + c1.val)

private def u4Valid (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3) : Bool :=
  let us : List (Fin 4) := [0, 1, 2, b0, b1, b2, c0, c1]
  let pA := (pPair pi).1.val
  let pB := (pPair pi).2.val
  (b0 != b1) && (b0 != b2) && (b1 != b2) && (c0 != c1) &&
  (b1 != 1) && (b2 != 2) &&
  ((List.finRange 4).all fun u => (us.count u) == 2) &&
  (pA != 3 || (c0 != 1 && c0 != b1)) &&
  (pA != 4 || (c0 != 2 && c0 != b2)) &&
  (pB != 3 || (c1 != 1 && c1 != b1)) &&
  (pB != 4 || (c1 != 2 && c1 != b2))

private def u4ColorOf (xi yi zi : Bool) (bits : Nat) (idx : Fin 12) : Fin 6 :=
  match idx.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => if bits.testBit 0 then 4 else 5
  | 5 => if !xi then 1 else if bits.testBit 1 then 4 else 5
  | 6 => if xi then 1 else if bits.testBit 1 then 4 else 5
  | 7 => if bits.testBit 2 then 4 else 5
  | 8 => if !yi then 2 else if bits.testBit 3 then 4 else 5
  | 9 => if yi then 2 else if bits.testBit 3 then 4 else 5
  | 10 => if !zi then 3 else if bits.testBit 4 then 4 else 5
  | _ => if zi then 3 else if bits.testBit 4 then 4 else 5

private def u4IsProper (m : Fin 12 → Nat) (col : Fin 12 → Fin 6) : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 12).all fun j =>
      (i == j) || ((m i &&& m j) == 0) || (col i != col j)

private def u4Witness (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3) : Bool × Bool × Bool × Nat :=
  match (((((b0.val * 4 + b1.val) * 4 + b2.val) * 4 + c0.val) * 4 + c1.val) * 3 + pi.val) with
  | 549 => (false, false, true, 6)
  | 568 => (false, false, true, 9)
  | 569 => (false, false, true, 9)
  | 658 => (false, false, true, 6)
  | 659 => (false, false, true, 6)
  | 666 => (false, false, true, 6)
  | 945 => (false, false, true, 6)
  | 954 => (false, false, true, 9)
  | 1305 => (false, false, true, 9)
  | 1332 => (false, false, true, 9)
  | 1333 => (false, false, true, 9)
  | 1334 => (false, false, true, 9)
  | 1378 => (false, true, true, 6)
  | 1379 => (false, true, false, 10)
  | 1386 => (false, true, true, 9)
  | 1701 => (false, true, true, 5)
  | 1720 => (false, true, true, 5)
  | 1721 => (false, true, false, 10)
  | 2134 => (false, true, true, 5)
  | 2152 => (false, true, true, 10)
  | 2170 => (false, true, true, 5)
  | 2171 => (false, true, false, 10)
  | 2196 => (false, true, true, 10)
  | 2197 => (false, true, true, 10)
  | 2385 => (false, false, true, 6)
  | 2386 => (false, false, true, 6)
  | 2387 => (false, false, true, 6)
  | 2394 => (false, false, true, 6)
  | 2709 => (false, true, true, 6)
  | 2710 => (false, true, true, 6)
  | 2728 => (false, true, true, 6)
  | 2729 => (false, true, false, 6)
  | 2745 => (false, false, true, 9)
  | 2746 => (false, false, true, 9)
  | 2747 => (false, false, true, 9)
  | 2772 => (false, false, true, 6)
  | 2773 => (false, false, true, 6)
  | 2774 => (false, false, true, 6)
  | _ => (false, false, false, 0)

private def u4HasCol6 (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3) : Bool :=
  let w := u4Witness b0 b1 b2 c0 c1 pi
  u4IsProper (u4Mask b0 b1 b2 c0 c1 pi) (u4ColorOf w.1 w.2.1 w.2.2.1 w.2.2.2)

private def u4CheckAll : Bool :=
  (List.finRange 4).all fun b0 =>
    (List.finRange 4).all fun b1 =>
      (List.finRange 4).all fun b2 =>
        (List.finRange 4).all fun c0 =>
          (List.finRange 4).all fun c1 =>
            (List.finRange 3).all fun pi =>
              !(u4Valid b0 b1 b2 c0 c1 pi) || u4HasCol6 b0 b1 b2 c0 c1 pi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem u4_check_all_ok : u4CheckAll = true := by decide +kernel

private theorem u4_all_col6 (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3)
    (hv : u4Valid b0 b1 b2 c0 c1 pi = true) : u4HasCol6 b0 b1 b2 c0 c1 pi = true := by
  have h0 := u4_check_all_ok
  unfold u4CheckAll at h0
  have h1 := List.all_eq_true.mp h0 b0 (List.mem_finRange b0)
  have h2 := List.all_eq_true.mp h1 b1 (List.mem_finRange b1)
  have h3 := List.all_eq_true.mp h2 b2 (List.mem_finRange b2)
  have h4 := List.all_eq_true.mp h3 c0 (List.mem_finRange c0)
  have h5 := List.all_eq_true.mp h4 c1 (List.mem_finRange c1)
  have h6 := List.all_eq_true.mp h5 pi (List.mem_finRange pi)
  rw [hv] at h6
  simpa using h6

private lemma u4_exists_col6 {b0 b1 b2 c0 c1 : Fin 4} {pi : Fin 3}
    (hv : u4Valid b0 b1 b2 c0 c1 pi = true) :
    ∃ col : Fin 12 → Fin 6,
      ∀ i j : Fin 12, i ≠ j →
        (u4Mask b0 b1 b2 c0 c1 pi i &&& u4Mask b0 b1 b2 c0 c1 pi j) ≠ 0 →
        col i ≠ col j := by
  have hp := u4_all_col6 b0 b1 b2 c0 c1 pi hv
  unfold u4HasCol6 at hp
  let w := u4Witness b0 b1 b2 c0 c1 pi
  refine ⟨u4ColorOf w.1 w.2.1 w.2.2.1 w.2.2.2, fun i j hij hmeet => ?_⟩
  have h1 := List.all_eq_true.mp hp i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
  rcases h2 with (hEq | hZero) | hNe
  · exact (hij hEq).elim
  · exact (hmeet hZero).elim
  · exact hNe

private lemma mask_and_ne_zero {a b : Block} {e : Fin 12 ≃ Fin 12} {ma mb : Nat}
    (hma : ∀ x : Fin 12, x ∈ a ↔ ma.testBit (e x).val = true)
    (hmb : ∀ x : Fin 12, x ∈ b ↔ mb.testBit (e x).val = true)
    (hint : (a ∩ b).Nonempty) : (ma &&& mb) ≠ 0 := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
  intro h0
  have ht : (ma &&& mb).testBit (e x).val = false := by rw [h0]; simp
  rw [Nat.testBit_and, (hma x).mp hxa, (hmb x).mp hxb] at ht
  simp at ht

private lemma testBit_mkMask {a b c k : Nat} (_ha : a < 12) (_hb : b < 12) (_hc : c < 12)
    (_hk : k < 12) :
    (mkMask a b c).testBit k = true ↔ k = a ∨ k = b ∨ k = c := by
  unfold mkMask
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  have h1 (n : Nat) : (n ≤ k ∧ (1 : Nat).testBit (k - n) = true) ↔ k = n := by
    constructor
    · rintro ⟨hle, htb⟩
      have h0 : k - n = 0 := by
        by_contra hne
        have : (1 : Nat).testBit (k - n) = false := by
          cases hkn : k - n with
          | zero => exact (hne hkn).elim
          | succ m => simp [Nat.testBit_succ]
        rw [this] at htb
        exact Bool.false_ne_true htb
      omega
    · rintro rfl
      simp
  rw [h1 a, h1 b, h1 c, or_assoc]

private lemma testBit_31 {k : Nat} (hk : k < 12) :
    (31 : Nat).testBit k = true ↔ k < 5 := by
  interval_cases k <;> decide

private lemma testBit_mkMask_low {a b c1 c2 k : Nat} (hc1 : 8 ≤ c1) (hc2 : 8 ≤ c2) (hk : k < 8) :
    (mkMask a b c1).testBit k = (mkMask a b c2).testBit k := by
  unfold mkMask
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : ¬ (c1 ≤ k) := by omega
  have h2 : ¬ (c2 ≤ k) := by omega
  simp [h1, h2]

private def u4LowDiffCheck : Bool :=
  (List.finRange 3).all fun pi =>
    (List.finRange 12).all fun i =>
      (List.finRange 12).all fun j =>
        (i == j) || (List.finRange 8).any fun k =>
          (u4Mask 0 0 0 0 0 pi i).testBit k.val != (u4Mask 0 0 0 0 0 pi j).testBit k.val

set_option maxRecDepth 20000 in
private theorem u4_low_diff_ok : u4LowDiffCheck = true := by decide +kernel

private lemma u4Mask_low_ne (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3) (i j : Fin 12) (hne : i ≠ j) :
    ∃ k : Fin 8, (u4Mask b0 b1 b2 c0 c1 pi i).testBit k.val ≠
      (u4Mask b0 b1 b2 c0 c1 pi j).testBit k.val := by
  have h0 := u4_low_diff_ok
  unfold u4LowDiffCheck at h0
  have h1 := List.all_eq_true.mp h0 pi (List.mem_finRange pi)
  have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
  have h3 := List.all_eq_true.mp h2 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and, bne_iff_ne] at h3
  obtain ⟨k, hk⟩ := h3.resolve_left hne
  refine ⟨k, ?_⟩
  have hinv (x : Fin 12) : (u4Mask b0 b1 b2 c0 c1 pi x).testBit k.val =
      (u4Mask 0 0 0 0 0 pi x).testBit k.val := by
    fin_cases x <;> try rfl
    · exact testBit_mkMask_low (by omega) (by decide) k.isLt
    · exact testBit_mkMask_low (by omega) (by decide) k.isLt
    · exact testBit_mkMask_low (by omega) (by decide) k.isLt
    · exact testBit_mkMask_low (by omega) (by decide) k.isLt
    · exact testBit_mkMask_low (by omega) (by decide) k.isLt
  rw [hinv i, hinv j]
  exact hk

private lemma u4_count_eq (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3) (u : Fin 4) :
    (∑ i : Fin 12, if (u4Mask b0 b1 b2 c0 c1 pi i).testBit (8 + u.val) = true then 1 else 0) =
      ([0, 1, 2, b0, b1, b2, c0, c1] : List (Fin 4)).count u := by
  have hz0 : (u4Mask b0 b1 b2 c0 c1 pi 0).testBit (8 + u.val) = false := by change (31 : Nat).testBit (8 + u.val) = false; fin_cases u <;> decide
  have hz1 : (u4Mask b0 b1 b2 c0 c1 pi 1).testBit (8 + u.val) = false := by dsimp only [u4Mask, mkMask]; fin_cases u <;> decide
  have hz2 : (u4Mask b0 b1 b2 c0 c1 pi 2).testBit (8 + u.val) = false := by dsimp only [u4Mask, mkMask]; fin_cases u <;> decide
  have hz3 : (u4Mask b0 b1 b2 c0 c1 pi 3).testBit (8 + u.val) = false := by dsimp only [u4Mask, mkMask]; fin_cases u <;> decide
  have hb_eq (a b : Nat) (ha : a < 8) (hb : b < 8) (v : Fin 4) :
      (mkMask a b (8 + v.val)).testBit (8 + u.val) = true ↔ v = u := by
    rw [testBit_mkMask (by omega) (by omega) (by omega) (by omega)]
    constructor
    · rintro (h | h | h) <;> omega
    · rintro rfl; right; right; rfl
  have h4' : (u4Mask b0 b1 b2 c0 c1 pi 4).testBit (8 + u.val) = true ↔ (0 : Fin 4) = u :=
    hb_eq 0 5 (by decide) (by decide) 0
  have h5' : (u4Mask b0 b1 b2 c0 c1 pi 5).testBit (8 + u.val) = true ↔ (1 : Fin 4) = u :=
    hb_eq 3 5 (by decide) (by decide) 1
  have h6' : (u4Mask b0 b1 b2 c0 c1 pi 6).testBit (8 + u.val) = true ↔ (2 : Fin 4) = u :=
    hb_eq 4 5 (by decide) (by decide) 2
  have h7' : (u4Mask b0 b1 b2 c0 c1 pi 7).testBit (8 + u.val) = true ↔ b0 = u :=
    hb_eq 1 6 (by decide) (by decide) b0
  have h8' : (u4Mask b0 b1 b2 c0 c1 pi 8).testBit (8 + u.val) = true ↔ b1 = u :=
    hb_eq 3 6 (by decide) (by decide) b1
  have h9' : (u4Mask b0 b1 b2 c0 c1 pi 9).testBit (8 + u.val) = true ↔ b2 = u :=
    hb_eq 4 6 (by decide) (by decide) b2
  have h10' : (u4Mask b0 b1 b2 c0 c1 pi 10).testBit (8 + u.val) = true ↔ c0 = u :=
    hb_eq (pPair pi).1.val 7 (by omega) (by decide) c0
  have h11' : (u4Mask b0 b1 b2 c0 c1 pi 11).testBit (8 + u.val) = true ↔ c1 = u :=
    hb_eq (pPair pi).2.val 7 (by omega) (by decide) c1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (if (u4Mask b0 b1 b2 c0 c1 pi 0).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 1).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 2).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 3).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 4).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 5).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 6).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 7).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 8).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 9).testBit (8 + u.val) = true then 1 else 0) +
    ((if (u4Mask b0 b1 b2 c0 c1 pi 10).testBit (8 + u.val) = true then 1 else 0) +
     (if (u4Mask b0 b1 b2 c0 c1 pi 11).testBit (8 + u.val) = true then 1 else 0))))))))))) = _
  simp only [hz0, hz1, hz2, hz3, h4', h5', h6', h7', h8', h9', h10', h11',
    Bool.false_eq_true, ↓reduceIte, zero_add, List.count_cons, List.count_nil, beq_iff_eq]
  have hflip (x : Fin 4) : (if x = u then (1 : Nat) else 0) = (if u = x then 1 else 0) := by
    simp [eq_comm]
  simp only [hflip]
  ac_rfl

private lemma u4_finalize {L : Space} (hF : Frame L) (hnot6 : ¬ E19H1H2H4.Colorable (E19H1H2H4.L3 L) 6)
    (e : Fin 12 ≃ Fin 12) (pt : Fin 12 → Fin 12) (hpt_inj : Function.Injective pt)
    (he_pt : ∀ i : Fin 12, e (pt i) = i)
    (b0 b1 b2 c0 c1 : Fin 4) (pi : Fin 3) (blk : Fin 12 → Block)
    (hblk_mem : ∀ i : Fin 12, blk i ∈ E19HighPairs.Big L)
    (hblk_mask : ∀ i x : Fin 12, x ∈ blk i ↔ (u4Mask b0 b1 b2 c0 c1 pi i).testBit (e x).val = true)
    (hBig_card : (E19HighPairs.Big L).card = 12)
    (hdeg_u_big : ∀ u : Fin 4, (inc (E19HighPairs.Big L) (pt ⟨8 + u.val, by omega⟩)).card = 2) :
    False := by
  have hblk_inj : Function.Injective blk := by
    intro i j hij
    by_contra hne
    obtain ⟨k, hk⟩ := u4Mask_low_ne b0 b1 b2 c0 c1 pi i j hne
    have h1 := hblk_mask i (pt ⟨k.val, by omega⟩)
    have h2 := hblk_mask j (pt ⟨k.val, by omega⟩)
    rw [he_pt, hij] at h1
    rw [he_pt] at h2
    have hiff : (u4Mask b0 b1 b2 c0 c1 pi i).testBit k.val = true ↔
        (u4Mask b0 b1 b2 c0 c1 pi j).testBit k.val = true := h1.symm.trans h2
    cases ha : (u4Mask b0 b1 b2 c0 c1 pi i).testBit k.val <;>
      cases hb : (u4Mask b0 b1 b2 c0 c1 pi j).testBit k.val <;>
      simp_all
  have hBig_eq : (univ : Finset (Fin 12)).image blk = E19HighPairs.Big L :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hblk_mem i)
      (by rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_fin, hBig_card])
  have hshare (i j : Fin 12) (hij : i ≠ j) (a b : Fin 12) (hab : a ≠ b)
      (h1 : (u4Mask b0 b1 b2 c0 c1 pi i).testBit a.val = true)
      (h2 : (u4Mask b0 b1 b2 c0 c1 pi i).testBit b.val = true)
      (h3 : (u4Mask b0 b1 b2 c0 c1 pi j).testBit a.val = true)
      (h4 : (u4Mask b0 b1 b2 c0 c1 pi j).testBit b.val = true) : False :=
    hblk_inj.ne hij (frame_unique hF (mem_filter.mp (hblk_mem i)).1
      (mem_filter.mp (hblk_mem j)).1 (hpt_inj.ne hab)
      ((hblk_mask i (pt a)).mpr (by rwa [he_pt]))
      ((hblk_mask i (pt b)).mpr (by rwa [he_pt]))
      ((hblk_mask j (pt a)).mpr (by rwa [he_pt]))
      ((hblk_mask j (pt b)).mpr (by rwa [he_pt])))
  have hb01 : b0 ≠ b1 := fun h => hshare 7 8 (by decide) 6 ⟨8 + b0.val, by omega⟩
    (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; rfl)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; simp [h])
  have hb02 : b0 ≠ b2 := fun h => hshare 7 9 (by decide) 6 ⟨8 + b0.val, by omega⟩
    (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; rfl)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; simp [h])
  have hb12 : b1 ≠ b2 := fun h => hshare 8 9 (by decide) 6 ⟨8 + b1.val, by omega⟩
    (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; rfl)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; simp [h])
  have hc01 : c0 ≠ c1 := fun h => hshare 10 11 (by decide) 7 ⟨8 + c0.val, by omega⟩
    (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
    (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; right; left; rfl)
    (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by omega)]; right; right; rfl)
    (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; right; left; rfl)
    (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by omega)]; right; right; simp [h])
  have hb1_ne1 : b1 ≠ 1 := fun h => hshare 5 8 (by decide) 3 9 (by decide)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by decide)]; right; right; simp [h])
  have hb2_ne2 : b2 ≠ 2 := fun h => hshare 6 9 (by decide) 4 10 (by decide)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp)
    (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by decide)]; right; right; simp [h])
  have hdeg_u (u : Fin 4) :
      (univ.filter fun i : Fin 12 => pt ⟨8 + u.val, by omega⟩ ∈ blk i).card = 2 := by
    have hd := hdeg_u_big u
    have hinc_eq : inc (E19HighPairs.Big L) (pt ⟨8 + u.val, by omega⟩) =
        (univ.filter fun i : Fin 12 => pt ⟨8 + u.val, by omega⟩ ∈ blk i).image blk := by
      ext b
      constructor
      · intro hb
        obtain ⟨hbBig, hmb⟩ := mem_filter.mp hb
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hBig_eq.symm ▸ hbBig)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hmb⟩, rfl⟩
      · intro hb
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
        exact mem_filter.mpr ⟨hblk_mem i, (mem_filter.mp hi).2⟩
    rw [hinc_eq, card_image_of_injective _ hblk_inj] at hd
    exact hd
  have hcount (u : Fin 4) : ([0, 1, 2, b0, b1, b2, c0, c1] : List (Fin 4)).count u = 2 := by
    have hd := hdeg_u u
    rw [card_filter] at hd
    have hcongr : (∑ i : Fin 12, if pt ⟨8 + u.val, by omega⟩ ∈ blk i then 1 else 0) =
        ∑ i : Fin 12, if (u4Mask b0 b1 b2 c0 c1 pi i).testBit (8 + u.val) = true then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      have hm := hblk_mask i (pt ⟨8 + u.val, by omega⟩)
      rw [he_pt] at hm
      simp [hm]
    rw [hcongr, u4_count_eq] at hd
    exact hd
  have hD0_col : ((pPair pi).1.val ≠ 3 ∨ (c0 ≠ 1 ∧ c0 ≠ b1)) ∧
      ((pPair pi).1.val ≠ 4 ∨ (c0 ≠ 2 ∧ c0 ≠ b2)) := by
    refine ⟨?_, ?_⟩
    · by_cases hp : (pPair pi).1.val = 3
      · right
        refine ⟨fun hc0 => hshare 10 5 (by decide) 3 9 (by decide)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; right; right; simp [hc0])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp),
          fun hc0 => hshare 10 8 (by decide) 3 ⟨8 + b1.val, by omega⟩
          (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by omega)]; right; right; simp [hc0])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp)
          (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; rfl)⟩
      · exact Or.inl hp
    · by_cases hp : (pPair pi).1.val = 4
      · right
        refine ⟨fun hc0 => hshare 10 6 (by decide) 4 10 (by decide)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; right; right; simp [hc0])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp),
          fun hc0 => hshare 10 9 (by decide) 4 ⟨8 + b2.val, by omega⟩
          (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by omega)]; right; right; simp [hc0])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp)
          (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; rfl)⟩
      · exact Or.inl hp
  have hD1_col : ((pPair pi).2.val ≠ 3 ∨ (c1 ≠ 1 ∧ c1 ≠ b1)) ∧
      ((pPair pi).2.val ≠ 4 ∨ (c1 ≠ 2 ∧ c1 ≠ b2)) := by
    refine ⟨?_, ?_⟩
    · by_cases hp : (pPair pi).2.val = 3
      · right
        refine ⟨fun hc1 => hshare 11 5 (by decide) 3 9 (by decide)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; right; right; simp [hc1])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp),
          fun hc1 => hshare 11 8 (by decide) 3 ⟨8 + b1.val, by omega⟩
          (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by omega)]; right; right; simp [hc1])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp)
          (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; rfl)⟩
      · exact Or.inl hp
    · by_cases hp : (pPair pi).2.val = 4
      · right
        refine ⟨fun hc1 => hshare 11 6 (by decide) 4 10 (by decide)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; right; right; simp [hc1])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp) (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp),
          fun hc1 => hshare 11 9 (by decide) 4 ⟨8 + b2.val, by omega⟩
          (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by decide)]; left; omega)
          (by rw [u4Mask, testBit_mkMask (by omega) (by decide) (by omega) (by omega)]; right; right; simp [hc1])
          (by rw [u4Mask, testBit_mkMask (by omega) (by omega) (by omega) (by omega)]; simp)
          (by rw [u4Mask, testBit_mkMask (by decide) (by decide) (by omega) (by omega)]; right; right; rfl)⟩
      · exact Or.inl hp
  have hvalid : u4Valid b0 b1 b2 c0 c1 pi = true := by
    simp only [u4Valid, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      List.all_eq_true, List.mem_finRange, true_implies]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb01, hb02⟩, hb12⟩, hc01⟩, hb1_ne1⟩, hb2_ne2⟩, hcount⟩, hD0_col.1⟩, hD0_col.2⟩, hD1_col.1⟩, hD1_col.2⟩
  obtain ⟨col, hcol⟩ := u4_exists_col6 hvalid
  apply hnot6
  have hex_idx (A : {b // b ∈ E19H1H2H4.L3 L}) : ∃ i : Fin 12, blk i = A.1 := by
    have hmem : A.1 ∈ (univ : Finset (Fin 12)).image blk := hBig_eq.symm ▸ A.2
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    exact ⟨i, hi⟩
  refine ⟨fun A => col (hex_idx A).choose, fun A B hAB hint => ?_⟩
  set i := (hex_idx A).choose
  set j := (hex_idx B).choose
  have hi : blk i = A.1 := (hex_idx A).choose_spec
  have hj : blk j = B.1 := (hex_idx B).choose_spec
  have hij : i ≠ j := fun hEq => hAB (Subtype.ext (hi.symm.trans (hEq ▸ hj)))
  have hmeet : (u4Mask b0 b1 b2 c0 c1 pi i &&& u4Mask b0 b1 b2 c0 c1 pi j) ≠ 0 :=
    mask_and_ne_zero (hblk_mask i) (hblk_mask j) (hi.symm ▸ hj.symm ▸ hint)
  exact hcol i j hij hmeet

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

private lemma excess_sum_L {L : Space} (h : Frame L) :
    ∑ b ∈ E19HighPairs.Big L, (b.card.choose 2 - 1) = 66 - L.card := by
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  obtain ⟨hc, hp, _, _, _⟩ := identities_12 hL (Frame.upper h)
  have hsplit (b : Block) (hb : b ∈ L) :
      b.card.choose 2 - 1 =
        (if b.card = 3 then 2 else 0) + (if b.card = 4 then 5 else 0) +
        (if b.card = 5 then 9 else 0) := by
    have h2 := Frame.size h b hb
    have h5 := Frame.upper h b hb
    interval_cases b.card <;> decide
  have hBig : ∑ b ∈ E19HighPairs.Big L, (b.card.choose 2 - 1) =
      ∑ b ∈ L, (b.card.choose 2 - 1) := by
    apply sum_subset (filter_subset _ _)
    intro b hb hnot
    have h2 := Frame.size h b hb
    have hlt : ¬ (3 ≤ b.card) := fun h3 => hnot (mem_filter.mpr ⟨hb, h3⟩)
    have hb2 : b.card = 2 := by omega
    rw [hb2]
    decide
  rw [hBig, sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
  rw [← sum_filter, ← sum_filter, ← sum_filter]; simp only [sum_const, smul_eq_mul]
  change (L.filter fun a => a.card = 3).card * 2 + (L.filter fun a => a.card = 4).card * 5 +
    (L.filter fun a => a.card = 5).card * 9 = 66 - L.card
  omega

private lemma weight_ineq_u4 {p r u : ℕ} (hp : p ≤ 1) (hr : r ≤ 3) (hu : u ≤ 4)
    (hlo : 3 ≤ p + r + u) (hhi : p + r + u ≤ 4) :
    (p + r + u).choose 2 - 1 ≤ 2 * r.choose 2 + u * (p + r + u - 1) := by
  interval_cases p <;> interval_cases r <;> interval_cases u <;> first | omega | decide

private lemma weight_eq_u4 {p r u : ℕ} (hp : p ≤ 1) (hr : r ≤ 3) (hu : u ≤ 4)
    (hlo : 3 ≤ p + r + u) (hhi : p + r + u ≤ 4)
    (hu3 : 0 < u → p + r + u = 3)
    (heq : (p + r + u).choose 2 - 1 = 2 * r.choose 2 + u * (p + r + u - 1)) :
    p = 1 ∧ ((r = 2 ∧ u = 0) ∨ (r = 1 ∧ u = 1)) := by
  interval_cases p <;> interval_cases r <;> interval_cases u <;> simp_all [Nat.choose]

set_option maxHeartbeats 2500000 in
theorem close_four {L M S : Space} (h : E19H1H2H4.Setup L)
    (hmin : E19HighPairs.MinCritical L M S) (hv84 : volume S ≤ 84)
    (h4 : (E19HighPairs.high S).card = 4) : False := by
  have hF := mk_frame h
  have hc := mk_core hmin hv84
  let U := E19HighPairs.high S
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size hF) (Frame.linear hF) (Frame.cover hF)
  have h9S (v : Fin 12) (hv : v ∈ U) : 9 ≤ deg S v := by
    have h8 : 8 ≤ deg S v := (mem_filter.mp hv).2
    by_cases hveq : deg S v = 8
    · have hsub := deg_eight_neighbors_in_high hF hc hv84 hveq
      have hcard := card_le_card hsub
      rw [neighbors_card_eq_pairDegree, card_erase_of_mem hv, h4] at hcard
      have hpl := E19HighPairs.pair_lower hF (CriticalCore.sub hc) v
      change 2 * deg S v ≤ 11 + E19HighPairs.pairDegree S v at hpl
      omega
    · omega
  have hpairU (v : Fin 12) (hv : v ∈ U) : 7 ≤ E19HighPairs.pairDegree L v := by
    have h9 := h9S v hv
    have hpl := E19HighPairs.pair_lower hF (CriticalCore.sub hc) v
    change 2 * deg S v ≤ 11 + E19HighPairs.pairDegree S v at hpl
    have hle : E19HighPairs.pairDegree S v ≤ E19HighPairs.pairDegree L v :=
      card_le_card (filter_subset_filter _ (filter_subset_filter _ (CriticalCore.sub hc)))
    omega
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
  have hRcard : R.card = 3 := by
    have hu : (P ∪ R ∪ U).card = 12 := by rw [hcov, card_univ, Fintype.card_fin]
    have hd1 : Disjoint (P ∪ R) U := disjoint_union_left.mpr ⟨hPU, hRU⟩
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hPR, hP5, h4] at hu
    omega
  let K := (E19HighPairs.Big L).erase P
  have hPBig : P ∈ E19HighPairs.Big L := mem_filter.mpr ⟨hPL, by omega⟩
  have hKsub : K ⊆ L := (erase_subset _ _).trans (filter_subset _ _)
  have hKb (b : Block) (hb : b ∈ K) :
      (b ∩ P).card ≤ 1 ∧ 3 ≤ b.card ∧ b.card ≤ 4 := by
    obtain ⟨hbP, hbBig⟩ := mem_erase.mp hb
    obtain ⟨hbL, hb3⟩ := mem_filter.mp hbBig
    have hlin := Frame.linear hF b hbL P hPL hbP
    have hup := Frame.upper hF b hbL
    have hne5 : b.card ≠ 5 := by
      intro hb5
      have hbU := pentad_disjoint_high hF hc hv84 (by omega) hbL hb5
      have hbU0 : (b ∩ U).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hbU)
      have hbR : (b ∩ R).card ≤ 3 := (card_le_card inter_subset_right).trans_eq hRcard
      have hsp := block_split_three hPR hPU hRU hcov b
      omega
    exact ⟨hlin, hb3, by omega⟩
  have hUsum (u : Fin 12) (hu : u ∈ U) :
      ∑ b ∈ inc K u, (b.card - 1) ≤ 4 := by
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
    have hdisj_inc : Disjoint (inc (E2 L) u) (inc K u) := by
      rw [disjoint_left]
      intro b hb1 hb2
      have h2 := (mem_filter.mp (mem_filter.mp hb1).1).2
      have h3 := (mem_filter.mp (mem_erase.mp (mem_filter.mp hb2).1).2).2
      omega
    rw [hpart, sum_union hdisj_inc] at h11
    have hp2 : ∑ b ∈ inc (E2 L) u, (b.card - 1) = E19HighPairs.pairDegree L u := by
      have h1 : ∀ b ∈ inc (E2 L) u, b.card - 1 = 1 := fun b hb => by
        have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
      rfl
    rw [hp2] at h11
    have hp7 := hpairU u hu
    omega
  have hW_point (b : Block) (hb : b ∈ K) :
      b.card.choose 2 - 1 ≤ 2 * (b ∩ R).card.choose 2 + (b ∩ U).card * (b.card - 1) := by
    obtain ⟨hbp, hb3, hb4⟩ := hKb b hb
    have hsp := block_split_three hPR hPU hRU hcov b
    have hbr : (b ∩ R).card ≤ 3 := (card_le_card inter_subset_right).trans_eq hRcard
    have hbu : (b ∩ U).card ≤ 4 := (card_le_card inter_subset_right).trans_eq h4
    rw [hsp]
    exact weight_ineq_u4 hbp hbr hbu (by omega) (by omega)
  have hLHS : 22 ≤ ∑ b ∈ K, (b.card.choose 2 - 1) := by
    have htot := excess_sum_L hF
    have hsplit := add_sum_erase (E19HighPairs.Big L) (fun b => b.card.choose 2 - 1) hPBig
    rw [hP5] at hsplit
    have hL35 := Frame.card_upper hF
    change 9 + ∑ b ∈ K, (b.card.choose 2 - 1) = ∑ b ∈ E19HighPairs.Big L, (b.card.choose 2 - 1) at hsplit
    omega
  have hR_bound : ∑ b ∈ K, (b ∩ R).card.choose 2 ≤ 3 := by
    have hi := E19HighPairs.high_incidence hF hKsub R
    rw [hRcard] at hi
    exact hi
  have hU_swap : ∑ b ∈ K, (b ∩ U).card * (b.card - 1) =
      ∑ u ∈ U, ∑ b ∈ inc K u, (b.card - 1) := by
    calc
      ∑ b ∈ K, (b ∩ U).card * (b.card - 1)
        = ∑ b ∈ K, ∑ u ∈ U, (if u ∈ b then b.card - 1 else 0) := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul,
            show U.filter (· ∈ b) = b ∩ U by ext u; simp [and_comm]]
      _ = ∑ u ∈ U, ∑ b ∈ K, (if u ∈ b then b.card - 1 else 0) := sum_comm
      _ = ∑ u ∈ U, ∑ b ∈ inc K u, (b.card - 1) := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter]
          rfl
  have hU_bound : ∑ u ∈ U, ∑ b ∈ inc K u, (b.card - 1) ≤ 16 := by
    calc
      ∑ u ∈ U, ∑ b ∈ inc K u, (b.card - 1) ≤ ∑ _u ∈ U, 4 := sum_le_sum hUsum
      _ = 16 := by simp [U, h4]
  have hsum_ineq : ∑ b ∈ K, (b.card.choose 2 - 1) ≤
      2 * (∑ b ∈ K, (b ∩ R).card.choose 2) + ∑ u ∈ U, ∑ b ∈ inc K u, (b.card - 1) := by
    have h1 := sum_le_sum hW_point
    rw [sum_add_distrib, ← mul_sum, hU_swap] at h1
    exact h1
  have hU_eq (u : Fin 12) (hu : u ∈ U) : ∑ b ∈ inc K u, (b.card - 1) = 4 := by
    by_contra hne
    have hlt : ∑ b ∈ inc K u, (b.card - 1) < 4 := by have := hUsum u hu; omega
    have hstr : ∑ u ∈ U, ∑ b ∈ inc K u, (b.card - 1) < 16 := by
      have h1 := sum_lt_sum hUsum ⟨u, hu, hlt⟩
      rw [sum_const, smul_eq_mul, h4] at h1
      exact h1
    omega
  have hR_eq : ∑ b ∈ K, (b ∩ R).card.choose 2 = 3 := by omega
  have hW_eq (b : Block) (hb : b ∈ K) :
      b.card.choose 2 - 1 = 2 * (b ∩ R).card.choose 2 + (b ∩ U).card * (b.card - 1) := by
    by_contra hne
    have hlt : b.card.choose 2 - 1 < 2 * (b ∩ R).card.choose 2 + (b ∩ U).card * (b.card - 1) := by
      have := hW_point b hb; omega
    have hstr : ∑ b ∈ K, (b.card.choose 2 - 1) <
        2 * (∑ b ∈ K, (b ∩ R).card.choose 2) + ∑ u ∈ U, ∑ b ∈ inc K u, (b.card - 1) := by
      have h1 := sum_lt_sum hW_point ⟨b, hb, hlt⟩
      rw [sum_add_distrib, ← mul_sum, hU_swap] at h1
      exact h1
    omega
  have hU_three (u : Fin 12) (hu : u ∈ U) :
      (inc K u).card = 2 ∧ ∀ b ∈ inc K u, b.card = 3 := by
    have h4u := hU_eq u hu
    have hle3 (b : Block) (hb : b ∈ inc K u) : 2 ≤ b.card - 1 ∧ b.card - 1 ≤ 3 := by
      have := hKb b (mem_filter.mp hb).1; omega
    have hall3 : ∀ b ∈ inc K u, b.card = 3 := by
      intro b hb
      by_contra hne3
      have hb4 : b.card - 1 = 3 := by have := hle3 b hb; omega
      have hsp := add_sum_erase (inc K u) (fun a => a.card - 1) hb
      rw [hb4, h4u] at hsp
      have hrem : ∑ a ∈ (inc K u).erase b, (a.card - 1) = 1 := by omega
      have hpos : ((inc K u).erase b).Nonempty := by
        by_contra hem
        rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hrem
        omega
      obtain ⟨a, ha⟩ := hpos
      have hge2 : 2 ≤ ∑ x ∈ (inc K u).erase b, (x.card - 1) :=
        (hle3 a (mem_of_mem_erase ha)).1.trans
          (single_le_sum (f := fun x : Block => x.card - 1) (fun _ _ => Nat.zero_le _) ha)
      omega
    have hsum2 : ∑ b ∈ inc K u, (b.card - 1) = 2 * (inc K u).card := by
      rw [sum_congr rfl fun b hb => by rw [hall3 b hb]]
      simp [Nat.mul_comm]
    exact ⟨by omega, hall3⟩
  have hK_types (b : Block) (hb : b ∈ K) :
      b.card = 3 ∧ (b ∩ P).card = 1 ∧
      (((b ∩ R).card = 2 ∧ (b ∩ U).card = 0) ∨ ((b ∩ R).card = 1 ∧ (b ∩ U).card = 1)) := by
    obtain ⟨hbp, hb3, hb4⟩ := hKb b hb
    have hsp := block_split_three hPR hPU hRU hcov b
    have hbr : (b ∩ R).card ≤ 3 := (card_le_card inter_subset_right).trans_eq hRcard
    have hbu : (b ∩ U).card ≤ 4 := (card_le_card inter_subset_right).trans_eq h4
    have hu3 : 0 < (b ∩ U).card → b.card = 3 := fun hpos => by
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      exact (hU_three u (mem_inter.mp hu).2).2 b (mem_filter.mpr ⟨hb, (mem_inter.mp hu).1⟩)
    have hweq := hW_eq b hb
    rw [hsp] at hweq hu3
    obtain ⟨hp1, hru⟩ := weight_eq_u4 hbp hbr hbu (by omega) (by omega) hu3 hweq
    exact ⟨by omega, hp1, hru⟩
  -- Split K into K0 (type 1,2,0) and K1 (type 1,1,1)
  let K0 : Space := K.filter fun b => (b ∩ R).card = 2
  let K1 : Space := K.filter fun b => (b ∩ R).card = 1
  have hKsplit : K = K0 ∪ K1 := by
    ext b
    simp only [K0, K1, mem_union, mem_filter]
    constructor
    · intro hb
      rcases (hK_types b hb).2.2 with ⟨h2, _⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨hb, h2⟩
      · exact Or.inr ⟨hb, h1⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hK01disj : Disjoint K0 K1 := by
    rw [disjoint_left]
    intro b hb0 hb1
    have h2 := (mem_filter.mp hb0).2
    have h1 := (mem_filter.mp hb1).2
    omega
  have hK0card : K0.card = 3 := by
    have hsum0 : ∑ b ∈ K, (b ∩ R).card.choose 2 = K0.card := by
      rw [hKsplit, sum_union hK01disj]
      have h0 : ∑ b ∈ K0, (b ∩ R).card.choose 2 = K0.card := by
        rw [sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]]
        simp
      have h1 : ∑ b ∈ K1, (b ∩ R).card.choose 2 = 0 := by
        rw [sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]]
        simp
      rw [h0, h1, add_zero]
    omega
  have hK1card : K1.card = 8 := by
    have h1 : ∑ b ∈ K1, (b ∩ U).card = ∑ u ∈ U, (inc K u).card := by
      calc
        ∑ b ∈ K1, (b ∩ U).card = ∑ b ∈ K, (b ∩ U).card := by
          rw [hKsplit, sum_union hK01disj]
          have h0 : ∑ b ∈ K0, (b ∩ U).card = 0 := by
            refine sum_eq_zero fun b hb => ?_
            rcases (hK_types b (mem_filter.mp hb).1).2.2 with ⟨_, hu0⟩ | ⟨h1, _⟩
            · exact hu0
            · have := (mem_filter.mp hb).2; omega
          rw [h0, zero_add]
        _ = ∑ u ∈ U, (inc K u).card := (E19HighPairs.sum_degree K U).symm
    have h2 : ∑ b ∈ K1, (b ∩ U).card = K1.card := by
      have h1b : ∀ b ∈ K1, (b ∩ U).card = 1 := fun b hb => by
        rcases (hK_types b (mem_filter.mp hb).1).2.2 with ⟨h2, _⟩ | ⟨_, hu1⟩
        · have := (mem_filter.mp hb).2; omega
        · exact hu1
      rw [sum_congr rfl h1b]
      simp
    have h3 : ∑ u ∈ U, (inc K u).card = 8 := by
      rw [sum_congr rfl fun u hu => (hU_three u hu).1]
      simp [U, h4]
    omega
  -- Every block in K1 hits R in 1 point, P in 1 point, U in 1 point.
  -- Each r in R has at most 3 blocks in K1 (since r has 2 blocks in K0 using 4 pairs, leaving 7 pairs).
  have hK0_pair (r1 r2 : Fin 12) (hr1 : r1 ∈ R) (hr2 : r2 ∈ R) (hne : r1 ≠ r2) :
      ∃ b ∈ K0, r1 ∈ b ∧ r2 ∈ b := by
    -- The map b ↦ b ∩ R from K0 to R.powersetCard 2 is injective and K0.card = 3 = (R.powersetCard 2).card
    let f : Block → Block := fun b => b ∩ R
    have hf_maps : ∀ b ∈ K0, f b ∈ R.powersetCard 2 := fun b hb =>
      mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hb).2⟩
    have hf_inj : Set.InjOn f (K0 : Set Block) := by
      intro a ha b hb heq
      dsimp only [f] at heq
      have h2 : (a ∩ R).card = 2 := (mem_filter.mp (mem_coe.mp ha)).2
      obtain ⟨x, y, hxy, hxyEq⟩ := card_eq_two.mp h2
      have hxa : x ∈ a := (mem_inter.mp (hxyEq ▸ mem_insert_self x {y})).1
      have hya : y ∈ a := (mem_inter.mp (hxyEq ▸ mem_insert_of_mem (mem_singleton_self y))).1
      have hxb : x ∈ b := (mem_inter.mp (heq ▸ hxyEq ▸ mem_insert_self x {y})).1
      have hyb : y ∈ b := (mem_inter.mp (heq ▸ hxyEq ▸ mem_insert_of_mem (mem_singleton_self y))).1
      exact frame_unique hF (hKsub (mem_filter.mp (mem_coe.mp ha)).1)
        (hKsub (mem_filter.mp (mem_coe.mp hb)).1) hxy hxa hya hxb hyb
    have himg : K0.image f = R.powersetCard 2 :=
      eq_of_subset_of_card_le (image_subset_iff.mpr hf_maps)
        (by rw [card_image_of_injOn hf_inj, hK0card, card_powersetCard, hRcard]; decide)
    have hmem : ({r1, r2} : Block) ∈ K0.image f := by
      rw [himg]
      exact mem_powersetCard.mpr ⟨insert_subset hr1 (singleton_subset_iff.mpr hr2), card_pair hne⟩
    obtain ⟨b, hb, hfb⟩ := mem_image.mp hmem
    exact ⟨b, hb, (mem_inter.mp (hfb.symm ▸ mem_insert_self r1 {r2})).1,
      (mem_inter.mp (hfb.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).1⟩
  have hK1_degR (r : Fin 12) (hr : r ∈ R) : (inc K1 r).card ≤ 3 := by
    have hrem : (R.erase r).card = 2 := by rw [card_erase_of_mem hr, hRcard]
    obtain ⟨r', r'', hrne, hReq⟩ := card_eq_two.mp hrem
    have hr'R : r' ∈ R := mem_of_mem_erase (hReq.symm ▸ mem_insert_self r' {r''})
    have hr''R : r'' ∈ R := mem_of_mem_erase (hReq.symm ▸ mem_insert_of_mem (mem_singleton_self r''))
    have hne1 : r ≠ r' := (mem_erase.mp (hReq.symm ▸ mem_insert_self r' {r''})).1.symm
    have hne2 : r ≠ r'' := (mem_erase.mp (hReq.symm ▸ mem_insert_of_mem (mem_singleton_self r''))).1.symm
    obtain ⟨b1, hb1, hrb1, hr'b1⟩ := hK0_pair r r' hr hr'R hne1
    obtain ⟨b2, hb2, hrb2, hr''b2⟩ := hK0_pair r r'' hr hr''R hne2
    have hb12 : b1 ≠ b2 := by
      intro hEq
      have hsub : ({r, r', r''} : Block) ⊆ b1 ∩ R := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_inter.mpr ⟨hrb1, hr⟩
        · exact mem_inter.mpr ⟨hr'b1, hr'R⟩
        · exact mem_inter.mpr ⟨hEq ▸ hr''b2, hr''R⟩
      have hc3 := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hrne] at hc3
      have := (mem_filter.mp hb1).2
      omega
    have hsub : ({b1, b2} : Space) ∪ inc K1 r ⊆ inc L r := by
      refine union_subset ?_ (filter_subset_filter _ ((filter_subset _ _).trans hKsub))
      intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨hKsub (mem_filter.mp hb1).1, hrb1⟩
      · exact mem_filter.mpr ⟨hKsub (mem_filter.mp hb2).1, hrb2⟩
    have hdisj_b : Disjoint ({b1, b2} : Space) (inc K1 r) := by
      rw [disjoint_left]
      intro b hb12' hbk1
      have hbk0 : b ∈ K0 := by
        simp only [mem_insert, mem_singleton] at hb12'
        rcases hb12' with rfl | rfl <;> assumption
      exact disjoint_left.mp hK01disj hbk0 (mem_filter.mp hbk1).1
    have h11 : ∑ b ∈ inc L r, (b.card - 1) = 11 := sum_inc_card_sub_one_eq_11 hL r
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun b : Block => b.card - 1) hsub (fun _ _ _ => Nat.zero_le _)
    rw [h11, sum_union hdisj_b, sum_pair hb12] at hle
    have hc1 := (hK_types b1 (mem_filter.mp hb1).1).1
    have hc2 := (hK_types b2 (mem_filter.mp hb2).1).1
    have hk1s : ∑ b ∈ inc K1 r, (b.card - 1) = 2 * (inc K1 r).card := by
      rw [sum_congr rfl fun b hb => by rw [(hK_types b (mem_filter.mp (mem_filter.mp hb).1).1).1]]
      simp [Nat.mul_comm]
    rw [hc1, hc2, hk1s] at hle
    omega
  -- Pick r0, r1, r2 in R with deg K1 r0 = 3, deg K1 r1 = 3, deg K1 r2 = 2
  have hsumK1R : ∑ r ∈ R, (inc K1 r).card = 8 := by
    calc
      ∑ r ∈ R, (inc K1 r).card = ∑ b ∈ K1, (b ∩ R).card := E19HighPairs.sum_degree K1 R
      _ = K1.card := by
        have h1b : ∀ b ∈ K1, (b ∩ R).card = 1 := fun b hb => (mem_filter.mp hb).2
        rw [sum_congr rfl h1b]
        simp
      _ = 8 := hK1card
  have hex_r2 : ∃ r2 ∈ R, (inc K1 r2).card = 2 := by
    by_contra! hne2
    have h3 : ∀ r ∈ R, (inc K1 r).card = 3 ∨ (inc K1 r).card ≤ 1 := fun r hr => by
      have := hK1_degR r hr; have := hne2 r hr; omega
    -- Wait: if all 3 are 3, sum = 9 != 8; if at least one <= 1, sum <= 1 + 3 + 3 = 7 != 8!
    by_cases hall3 : ∀ r ∈ R, (inc K1 r).card = 3
    · have : ∑ r ∈ R, (inc K1 r).card = 9 := by rw [sum_congr rfl hall3]; simp [hRcard]
      omega
    · push Not at hall3
      obtain ⟨r, hr, hne3⟩ := hall3
      have hr1 : (inc K1 r).card ≤ 1 := by rcases h3 r hr with h' | h' <;> omega
      have hsp := add_sum_erase R (fun x => (inc K1 x).card) hr
      have hrest : ∑ x ∈ R.erase r, (inc K1 x).card ≤ 6 := by
        calc
          _ ≤ ∑ _x ∈ R.erase r, 3 := sum_le_sum fun x hx => hK1_degR x (mem_of_mem_erase hx)
          _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hr, hRcard]
      omega
  obtain ⟨r2, hr2R, hr2deg⟩ := hex_r2
  have hRer : (R.erase r2).card = 2 := by rw [card_erase_of_mem hr2R, hRcard]
  obtain ⟨r0, r1, hr01, hR01eq⟩ := card_eq_two.mp hRer
  have hr0R : r0 ∈ R := mem_of_mem_erase (hR01eq.symm ▸ mem_insert_self r0 {r1})
  have hr1R : r1 ∈ R := mem_of_mem_erase (hR01eq.symm ▸ mem_insert_of_mem (mem_singleton_self r1))
  have hr02 : r0 ≠ r2 := (mem_erase.mp (hR01eq.symm ▸ mem_insert_self r0 {r1})).1
  have hr12 : r1 ≠ r2 := (mem_erase.mp (hR01eq.symm ▸ mem_insert_of_mem (mem_singleton_self r1))).1
  have hReq3 : R = {r0, r1, r2} := by
    have := insert_erase hr2R
    rw [hR01eq] at this
    ext x
    rw [← this]
    simp only [mem_insert, mem_singleton]
    tauto
  have hdeg01 : (inc K1 r0).card = 3 ∧ (inc K1 r1).card = 3 := by
    have hsp := add_sum_erase R (fun x => (inc K1 x).card) hr2R
    rw [hR01eq, sum_pair hr01, hr2deg, hsumK1R] at hsp
    have h0 := hK1_degR r0 hr0R
    have h1 := hK1_degR r1 hr1R
    omega
  -- Extract B0, B1, B2 in K0 and p0, p1, p2 in P
  obtain ⟨B0, hB0, hr1B0, hr2B0⟩ := hK0_pair r1 r2 hr1R hr2R hr12
  obtain ⟨B1, hB1, hr0B1, hr2B1⟩ := hK0_pair r0 r2 hr0R hr2R hr02
  obtain ⟨B2, hB2, hr0B2, hr1B2⟩ := hK0_pair r0 r1 hr0R hr1R hr01
  have hB0P : (B0 ∩ P).card = 1 := (hK_types B0 (mem_filter.mp hB0).1).2.1
  have hB1P : (B1 ∩ P).card = 1 := (hK_types B1 (mem_filter.mp hB1).1).2.1
  have hB2P : (B2 ∩ P).card = 1 := (hK_types B2 (mem_filter.mp hB2).1).2.1
  obtain ⟨p0, hp0eq⟩ := card_eq_one.mp hB0P
  obtain ⟨p1, hp1eq⟩ := card_eq_one.mp hB1P
  obtain ⟨p2, hp2eq⟩ := card_eq_one.mp hB2P
  have hp0B0 : p0 ∈ B0 := (mem_inter.mp (hp0eq.symm ▸ mem_singleton_self p0)).1
  have hp0P : p0 ∈ P := (mem_inter.mp (hp0eq.symm ▸ mem_singleton_self p0)).2
  have hp1B1 : p1 ∈ B1 := (mem_inter.mp (hp1eq.symm ▸ mem_singleton_self p1)).1
  have hp1P : p1 ∈ P := (mem_inter.mp (hp1eq.symm ▸ mem_singleton_self p1)).2
  have hp2B2 : p2 ∈ B2 := (mem_inter.mp (hp2eq.symm ▸ mem_singleton_self p2)).1
  have hp2P : p2 ∈ P := (mem_inter.mp (hp2eq.symm ▸ mem_singleton_self p2)).2
  have hB0eq : B0 = {p0, r1, r2} := by
    have hsub : ({p0, r1, r2} : Block) ⊆ B0 :=
      insert_subset hp0B0 (insert_subset hr1B0 (singleton_subset_iff.mpr hr2B0))
    have hne1 : p0 ≠ r1 := fun h => disjoint_left.mp hPR hp0P (h ▸ hr1R)
    have hne2 : p0 ≠ r2 := fun h => disjoint_left.mp hPR hp0P (h ▸ hr2R)
    have hc3 : ({p0, r1, r2} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hr12]
    exact (eq_of_subset_of_card_le hsub (by rw [hc3, (hK_types B0 (mem_filter.mp hB0).1).1])).symm
  have hB1eq : B1 = {p1, r0, r2} := by
    have hsub : ({p1, r0, r2} : Block) ⊆ B1 :=
      insert_subset hp1B1 (insert_subset hr0B1 (singleton_subset_iff.mpr hr2B1))
    have hne1 : p1 ≠ r0 := fun h => disjoint_left.mp hPR hp1P (h ▸ hr0R)
    have hne2 : p1 ≠ r2 := fun h => disjoint_left.mp hPR hp1P (h ▸ hr2R)
    have hc3 : ({p1, r0, r2} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hr02]
    exact (eq_of_subset_of_card_le hsub (by rw [hc3, (hK_types B1 (mem_filter.mp hB1).1).1])).symm
  have hB2eq : B2 = {p2, r0, r1} := by
    have hsub : ({p2, r0, r1} : Block) ⊆ B2 :=
      insert_subset hp2B2 (insert_subset hr0B2 (singleton_subset_iff.mpr hr1B2))
    have hne1 : p2 ≠ r0 := fun h => disjoint_left.mp hPR hp2P (h ▸ hr0R)
    have hne2 : p2 ≠ r1 := fun h => disjoint_left.mp hPR hp2P (h ▸ hr1R)
    have hc3 : ({p2, r0, r1} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hr01]
    exact (eq_of_subset_of_card_le hsub (by rw [hc3, (hK_types B2 (mem_filter.mp hB2).1).1])).symm
  have hB01 : B0 ≠ B1 := fun h => by
    have h0 : r0 ∈ B0 := h ▸ hr0B1
    rw [hB0eq] at h0
    simp only [mem_insert, mem_singleton] at h0
    rcases h0 with h' | h' | h'
    · exact disjoint_left.mp hPR (h' ▸ hp0P) hr0R
    · exact hr01 h'
    · exact hr02 h'
  have hB02 : B0 ≠ B2 := fun h => by
    have h0 : r0 ∈ B0 := h ▸ hr0B2
    rw [hB0eq] at h0
    simp only [mem_insert, mem_singleton] at h0
    rcases h0 with h' | h' | h'
    · exact disjoint_left.mp hPR (h' ▸ hp0P) hr0R
    · exact hr01 h'
    · exact hr02 h'
  have hB12 : B1 ≠ B2 := fun h => by
    have h1 : r1 ∈ B1 := h ▸ hr1B2
    rw [hB1eq] at h1
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with h' | h' | h'
    · exact disjoint_left.mp hPR (h' ▸ hp1P) hr1R
    · exact hr01 h'.symm
    · exact hr12 h'
  have hp01 : p0 ≠ p1 := fun h => by
    have hne : p0 ≠ r2 := fun h' => disjoint_left.mp hPR hp0P (h' ▸ hr2R)
    exact hB01 (frame_unique hF (hKsub (mem_filter.mp hB0).1) (hKsub (mem_filter.mp hB1).1)
      hne hp0B0 hr2B0 (h ▸ hp1B1) hr2B1)
  have hp02 : p0 ≠ p2 := fun h => by
    have hne : p0 ≠ r1 := fun h' => disjoint_left.mp hPR hp0P (h' ▸ hr1R)
    exact hB02 (frame_unique hF (hKsub (mem_filter.mp hB0).1) (hKsub (mem_filter.mp hB2).1)
      hne hp0B0 hr1B0 (h ▸ hp2B2) hr1B2)
  have hp12 : p1 ≠ p2 := fun h => by
    have hne : p1 ≠ r0 := fun h' => disjoint_left.mp hPR hp1P (h' ▸ hr0R)
    exact hB12 (frame_unique hF (hKsub (mem_filter.mp hB1).1) (hKsub (mem_filter.mp hB2).1)
      hne hp1B1 hr0B1 (h ▸ hp2B2) hr0B2)
  have hK0eq : K0 = {B0, B1, B2} := by
    have hsub : ({B0, B1, B2} : Space) ⊆ K0 :=
      insert_subset hB0 (insert_subset hB1 (singleton_subset_iff.mpr hB2))
    have hc3 : ({B0, B1, B2} : Space).card = 3 := by
      rw [card_insert_of_notMem (by simp [hB01, hB02]), card_pair hB12]
    exact (eq_of_subset_of_card_le hsub (by rw [hc3, hK0card])).symm
  -- Extract p3, p4 in P \ {p0, p1, p2}
  have hPsub3 : ({p0, p1, p2} : Block) ⊆ P :=
    insert_subset hp0P (insert_subset hp1P (singleton_subset_iff.mpr hp2P))
  have hP3card : ({p0, p1, p2} : Block).card = 3 := by
    rw [card_insert_of_notMem (by simp [hp01, hp02]), card_pair hp12]
  have hPrem : (P \ {p0, p1, p2}).card = 2 := by
    rw [card_sdiff_of_subset hPsub3, hP5, hP3card]
  obtain ⟨p3, p4, hp34, hP34eq⟩ := card_eq_two.mp hPrem
  have hp3P : p3 ∈ P := (mem_sdiff.mp (hP34eq.symm ▸ mem_insert_self p3 {p4})).1
  have hp4P : p4 ∈ P := (mem_sdiff.mp (hP34eq.symm ▸ mem_insert_of_mem (mem_singleton_self p4))).1
  have hp3n : p3 ∉ ({p0, p1, p2} : Block) :=
    (mem_sdiff.mp (hP34eq.symm ▸ mem_insert_self p3 {p4})).2
  have hp4n : p4 ∉ ({p0, p1, p2} : Block) :=
    (mem_sdiff.mp (hP34eq.symm ▸ mem_insert_of_mem (mem_singleton_self p4))).2
  have hPeq5 : P = {p0, p1, p2, p3, p4} := by
    have := union_sdiff_of_subset hPsub3
    rw [hP34eq] at this
    ext x
    rw [← this]
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  -- Helper: any b ∈ inc K1 r has unique p ∈ P and unique u ∈ U, with b = {p, r, u}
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
  -- For a given r ∈ R and forbidden p-set F (from K0), map b ∈ inc K1 r to its p ∈ P \ F
  have hK1_p_in (r : Fin 12) (hr : r ∈ R) (b : Block) (hb : b ∈ inc K1 r) :
      ∃ p ∈ P, ∃ u ∈ U, b = {p, r, u} := by
    obtain ⟨hbK1, hrb⟩ := mem_filter.mp hb
    obtain ⟨p, hpP, r', hr'R, u, huU, hbeq⟩ := hK1_decomp b hbK1
    have hrr' : r' = r := by
      rw [hbeq] at hrb
      simp only [mem_insert, mem_singleton] at hrb
      rcases hrb with rfl | rfl | rfl
      · exact (disjoint_left.mp hPR hpP hr).elim
      · rfl
      · exact (disjoint_left.mp hRU hr huU).elim
    exact ⟨p, hpP, u, huU, hrr' ▸ hbeq⟩
  -- Blocks in inc K1 r0 cannot contain p1 or p2, so their P-points are {p0, p3, p4}
  have hK1_r0_has (p : Fin 12) (hp : p ∈ ({p0, p3, p4} : Block)) :
      ∃ u ∈ U, ({p, r0, u} : Block) ∈ inc K1 r0 := by
    let fP (b : Block) : Fin 12 :=
      if hb : b ∈ inc K1 r0 then (hK1_p_in r0 hr0R b hb).choose else 0
    have hfP (b : Block) (hb : b ∈ inc K1 r0) :
        fP b ∈ P ∧ ∃ u ∈ U, b = {fP b, r0, u} := by
      simpa only [fP, dif_pos hb] using (hK1_p_in r0 hr0R b hb).choose_spec
    have hmaps : (inc K1 r0).image fP ⊆ {p0, p3, p4} := by
      intro q hq
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
      obtain ⟨hqP, u, _, hbeq⟩ := hfP b hb
      have hqne : fP b ≠ r0 := fun h => disjoint_left.mp hPR hqP (h ▸ hr0R)
      have hbL : b ∈ L := hKsub (mem_filter.mp (mem_filter.mp hb).1).1
      have hqB : fP b ∈ b := by set q := fP b; rw [hbeq]; simp
      have hr0b : r0 ∈ b := by rw [hbeq]; simp
      have hne1 : fP b ≠ p1 := fun h => by
        have hEq := frame_unique hF hbL (hKsub (mem_filter.mp hB1).1) hqne hqB hr0b (h ▸ hp1B1) hr0B1
        exact disjoint_left.mp hK01disj (hEq ▸ hB1) (mem_filter.mp hb).1
      have hne2 : fP b ≠ p2 := fun h => by
        have hEq := frame_unique hF hbL (hKsub (mem_filter.mp hB2).1) hqne hqB hr0b (h ▸ hp2B2) hr0B2
        exact disjoint_left.mp hK01disj (hEq ▸ hB2) (mem_filter.mp hb).1
      rw [hPeq5] at hqP
      simp only [mem_insert, mem_singleton] at hqP ⊢
      tauto
    have hinj : Set.InjOn fP (inc K1 r0 : Set Block) := by
      intro a ha b hb heq
      obtain ⟨hpa, _, _, haeq⟩ := hfP a (mem_coe.mp ha)
      obtain ⟨_, _, _, hbeq⟩ := hfP b (mem_coe.mp hb)
      have hne : fP a ≠ r0 := fun h => disjoint_left.mp hPR hpa (h ▸ hr0R)
      exact frame_unique hF (hKsub (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).1)
        (hKsub (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).1) hne
        (by set q := fP a; rw [haeq]; simp) (by rw [haeq]; simp)
        (by rw [heq]; set q := fP b; rw [hbeq]; simp) (by rw [hbeq]; simp)
    have hc3 : ({p0, p3, p4} : Block).card = 3 := by
      have h03 : p0 ≠ p3 := fun h => hp3n (by simp [h])
      have h04 : p0 ≠ p4 := fun h => hp4n (by simp [h])
      rw [card_insert_of_notMem (by simp [h03, h04]), card_pair hp34]
    have himg : (inc K1 r0).image fP = {p0, p3, p4} :=
      eq_of_subset_of_card_le hmaps (by rw [card_image_of_injOn hinj, hdeg01.1, hc3])
    obtain ⟨b, hb, hfb⟩ := mem_image.mp (himg.symm ▸ hp)
    obtain ⟨_, u, huU, hbeq⟩ := hfP b hb
    exact ⟨u, huU, hfb ▸ hbeq ▸ hb⟩
  obtain ⟨u0, hu0U, hA0⟩ := hK1_r0_has p0 (by simp)
  obtain ⟨u1, hu1U, hA1⟩ := hK1_r0_has p3 (by simp)
  obtain ⟨u2, hu2U, hA2⟩ := hK1_r0_has p4 (by simp)
  have hu01 : u0 ≠ u1 := fun h => by
    have hne : u0 ≠ r0 := fun h' => disjoint_left.mp hRU hr0R (h' ▸ hu0U)
    have hEq := frame_unique hF (hKsub (mem_filter.mp (mem_filter.mp hA0).1).1)
      (hKsub (mem_filter.mp (mem_filter.mp hA1).1).1) hne
      (by simp) (by simp) (by simp [h]) (by simp)
    have hp0_in : p0 ∈ ({p3, r0, u1} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hp0_in
    rcases hp0_in with h' | h' | h'
    · exact hp3n (by simp [h'])
    · exact disjoint_left.mp hPR hp0P (h' ▸ hr0R)
    · exact disjoint_left.mp hPU hp0P (h' ▸ hu1U)
  have hu02 : u0 ≠ u2 := fun h => by
    have hne : u0 ≠ r0 := fun h' => disjoint_left.mp hRU hr0R (h' ▸ hu0U)
    have hEq := frame_unique hF (hKsub (mem_filter.mp (mem_filter.mp hA0).1).1)
      (hKsub (mem_filter.mp (mem_filter.mp hA2).1).1) hne
      (by simp) (by simp) (by simp [h]) (by simp)
    have hp0_in : p0 ∈ ({p4, r0, u2} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hp0_in
    rcases hp0_in with h' | h' | h'
    · exact hp4n (by simp [h'])
    · exact disjoint_left.mp hPR hp0P (h' ▸ hr0R)
    · exact disjoint_left.mp hPU hp0P (h' ▸ hu2U)
  have hu12 : u1 ≠ u2 := fun h => by
    have hne : u1 ≠ r0 := fun h' => disjoint_left.mp hRU hr0R (h' ▸ hu1U)
    have hEq := frame_unique hF (hKsub (mem_filter.mp (mem_filter.mp hA1).1).1)
      (hKsub (mem_filter.mp (mem_filter.mp hA2).1).1) hne
      (by simp) (by simp) (by simp [h]) (by simp)
    have hp3_in : p3 ∈ ({p4, r0, u2} : Block) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hp3_in
    rcases hp3_in with h' | h' | h'
    · exact hp34 h'
    · exact disjoint_left.mp hPR hp3P (h' ▸ hr0R)
    · exact disjoint_left.mp hPU hp3P (h' ▸ hu2U)
  have hUsub3 : ({u0, u1, u2} : Block) ⊆ U :=
    insert_subset hu0U (insert_subset hu1U (singleton_subset_iff.mpr hu2U))
  have hU3card : ({u0, u1, u2} : Block).card = 3 := by
    rw [card_insert_of_notMem (by simp [hu01, hu02]), card_pair hu12]
  have hUrem : (U \ {u0, u1, u2}).card = 1 := by
    rw [card_sdiff_of_subset hUsub3, h4, hU3card]
  obtain ⟨u3, hu3eq⟩ := card_eq_one.mp hUrem
  have hu3U : u3 ∈ U := (mem_sdiff.mp (hu3eq.symm ▸ mem_singleton_self u3)).1
  have hu3n : u3 ∉ ({u0, u1, u2} : Block) :=
    (mem_sdiff.mp (hu3eq.symm ▸ mem_singleton_self u3)).2
  have hUeq4 : U = {u0, u1, u2, u3} := by
    have := union_sdiff_of_subset hUsub3
    rw [hu3eq] at this
    ext x
    rw [← this]
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  -- Similarly inc K1 r1 has P-points {p1, p3, p4}
  have hK1_r1_has (p : Fin 12) (hp : p ∈ ({p1, p3, p4} : Block)) :
      ∃ u ∈ U, ({p, r1, u} : Block) ∈ inc K1 r1 := by
    let fP (b : Block) : Fin 12 :=
      if hb : b ∈ inc K1 r1 then (hK1_p_in r1 hr1R b hb).choose else 0
    have hfP (b : Block) (hb : b ∈ inc K1 r1) :
        fP b ∈ P ∧ ∃ u ∈ U, b = {fP b, r1, u} := by
      simpa only [fP, dif_pos hb] using (hK1_p_in r1 hr1R b hb).choose_spec
    have hmaps : (inc K1 r1).image fP ⊆ {p1, p3, p4} := by
      intro q hq
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
      obtain ⟨hqP, u, _, hbeq⟩ := hfP b hb
      have hqne : fP b ≠ r1 := fun h => disjoint_left.mp hPR hqP (h ▸ hr1R)
      have hbL : b ∈ L := hKsub (mem_filter.mp (mem_filter.mp hb).1).1
      have hqB : fP b ∈ b := by set q := fP b; rw [hbeq]; simp
      have hr1b : r1 ∈ b := by rw [hbeq]; simp
      have hne0 : fP b ≠ p0 := fun h => by
        have hEq := frame_unique hF hbL (hKsub (mem_filter.mp hB0).1) hqne hqB hr1b (h ▸ hp0B0) hr1B0
        exact disjoint_left.mp hK01disj (hEq ▸ hB0) (mem_filter.mp hb).1
      have hne2 : fP b ≠ p2 := fun h => by
        have hEq := frame_unique hF hbL (hKsub (mem_filter.mp hB2).1) hqne hqB hr1b (h ▸ hp2B2) hr1B2
        exact disjoint_left.mp hK01disj (hEq ▸ hB2) (mem_filter.mp hb).1
      rw [hPeq5] at hqP
      simp only [mem_insert, mem_singleton] at hqP ⊢
      tauto
    have hinj : Set.InjOn fP (inc K1 r1 : Set Block) := by
      intro a ha b hb heq
      obtain ⟨hpa, _, _, haeq⟩ := hfP a (mem_coe.mp ha)
      obtain ⟨_, _, _, hbeq⟩ := hfP b (mem_coe.mp hb)
      have hne : fP a ≠ r1 := fun h => disjoint_left.mp hPR hpa (h ▸ hr1R)
      exact frame_unique hF (hKsub (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).1)
        (hKsub (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).1) hne
        (by set q := fP a; rw [haeq]; simp) (by rw [haeq]; simp)
        (by rw [heq]; set q := fP b; rw [hbeq]; simp) (by rw [hbeq]; simp)
    have hc3 : ({p1, p3, p4} : Block).card = 3 := by
      have h13 : p1 ≠ p3 := fun h => hp3n (by simp [h])
      have h14 : p1 ≠ p4 := fun h => hp4n (by simp [h])
      rw [card_insert_of_notMem (by simp [h13, h14]), card_pair hp34]
    have himg : (inc K1 r1).image fP = {p1, p3, p4} :=
      eq_of_subset_of_card_le hmaps (by rw [card_image_of_injOn hinj, hdeg01.2, hc3])
    obtain ⟨b, hb, hfb⟩ := mem_image.mp (himg.symm ▸ hp)
    obtain ⟨_, u, huU, hbeq⟩ := hfP b hb
    exact ⟨u, huU, hfb ▸ hbeq ▸ hb⟩
  obtain ⟨v0, hv0U, hC0⟩ := hK1_r1_has p1 (by simp)
  obtain ⟨v1, hv1U, hC1⟩ := hK1_r1_has p3 (by simp)
  obtain ⟨v2, hv2U, hC2⟩ := hK1_r1_has p4 (by simp)
  -- inc K1 r2 has 2 blocks with distinct P-points in {p2, p3, p4}
  obtain ⟨D0, D1, hD01, hD_eq⟩ := card_eq_two.mp hr2deg
  have hD0inc : D0 ∈ inc K1 r2 := hD_eq.symm ▸ mem_insert_self D0 {D1}
  have hD1inc : D1 ∈ inc K1 r2 := hD_eq.symm ▸ mem_insert_of_mem (mem_singleton_self D1)
  obtain ⟨q0, hq0P, w0, hw0U, hD0eq⟩ := hK1_p_in r2 hr2R D0 hD0inc
  obtain ⟨q1, hq1P, w1, hw1U, hD1eq⟩ := hK1_p_in r2 hr2R D1 hD1inc
  have hq_in (D : Block) (hD : D ∈ inc K1 r2) (q w : Fin 12) (hqP : q ∈ P)
      (hDeq : D = {q, r2, w}) : q ∈ ({p2, p3, p4} : Block) := by
    have hqne : q ≠ r2 := fun h => disjoint_left.mp hPR hqP (h ▸ hr2R)
    have hDL : D ∈ L := hKsub (mem_filter.mp (mem_filter.mp hD).1).1
    have hqD : q ∈ D := hDeq.symm ▸ mem_insert_self _ _
    have hr2D : r2 ∈ D := hDeq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hne0 : q ≠ p0 := fun h => by
      have hEq := frame_unique hF hDL (hKsub (mem_filter.mp hB0).1) hqne hqD hr2D (h ▸ hp0B0) hr2B0
      exact disjoint_left.mp hK01disj (hEq ▸ hB0) (mem_filter.mp hD).1
    have hne1 : q ≠ p1 := fun h => by
      have hEq := frame_unique hF hDL (hKsub (mem_filter.mp hB1).1) hqne hqD hr2D (h ▸ hp1B1) hr2B1
      exact disjoint_left.mp hK01disj (hEq ▸ hB1) (mem_filter.mp hD).1
    rw [hPeq5] at hqP
    simp only [mem_insert, mem_singleton] at hqP ⊢
    tauto
  have hq0_in := hq_in D0 hD0inc q0 w0 hq0P hD0eq
  have hq1_in := hq_in D1 hD1inc q1 w1 hq1P hD1eq
  have hq01 : q0 ≠ q1 := fun h => by
    have hne : q0 ≠ r2 := fun h' => disjoint_left.mp hPR hq0P (h' ▸ hr2R)
    exact hD01 (frame_unique hF (hKsub (mem_filter.mp (mem_filter.mp hD0inc).1).1)
      (hKsub (mem_filter.mp (mem_filter.mp hD1inc).1).1) hne
      (hD0eq.symm ▸ mem_insert_self _ _) (hD0eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
      (h ▸ hD1eq.symm ▸ mem_insert_self _ _) (hD1eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)))
  -- Build the bijection e : Fin 12 ≃ Fin 12 sending p0..p4 -> 0..4, r0..r2 -> 5..7, u0..u3 -> 8..11
  let pt : Fin 12 → Fin 12 := fun i =>
    match i.val with
    | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
    | 5 => r0 | 6 => r1 | 7 => r2
    | 8 => u0 | 9 => u1 | 10 => u2 | _ => u3
  have hpt_surj : Function.Surjective pt := by
    intro x
    have hx : x ∈ P ∪ R ∪ U := hcov.symm ▸ mem_univ x
    rw [hPeq5, hReq3, hUeq4] at hx
    simp only [mem_union, mem_insert, mem_singleton] at hx
    rcases hx with (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl))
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
  have hpt_inj : Function.Injective pt := hpt_bij.1
  let e : Fin 12 ≃ Fin 12 := (Equiv.ofBijective pt hpt_bij).symm
  have he_pt (i : Fin 12) : e (pt i) = i := Equiv.symm_apply_apply _ i
  -- Decode v0, v1, v2, w0, w1 into Fin 4
  have hU_idx (u : Fin 12) (hu : u ∈ U) : 8 ≤ (e u).val := by
    rw [hUeq4] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · change 8 ≤ (e (pt 8)).val; rw [he_pt]; decide
    · change 8 ≤ (e (pt 9)).val; rw [he_pt]; decide
    · change 8 ≤ (e (pt 10)).val; rw [he_pt]; decide
    · change 8 ≤ (e (pt 11)).val; rw [he_pt]; decide
  let toU (u : Fin 12) (hu : u ∈ U) : Fin 4 := ⟨(e u).val - 8, by have := (e u).isLt; have := hU_idx u hu; omega⟩
  have htoU_eq (u : Fin 12) (hu : u ∈ U) : 8 + (toU u hu).val = (e u).val := by
    dsimp [toU]; have := hU_idx u hu; omega
  have htoU_inj (x y : Fin 12) (hx : x ∈ U) (hy : y ∈ U) (h : toU x hx = toU y hy) : x = y := by
    apply e.injective
    apply Fin.ext
    have h1 := htoU_eq x hx
    have h2 := htoU_eq y hy
    have h3 := congrArg Fin.val h
    omega
  -- Order (D0, D1) so (qA, qB) matches pPair pi!
  have hD_ord : ∃ pi : Fin 3, ∃ c0 c1 : Fin 4, ∃ d0 d1 : Block,
      ({d0, d1} : Space) = inc K1 r2 ∧
      d0 = {pt ⟨(pPair pi).1.val, by omega⟩, r2, pt ⟨8 + c0.val, by omega⟩} ∧
      d1 = {pt ⟨(pPair pi).2.val, by omega⟩, r2, pt ⟨8 + c1.val, by omega⟩} := by
    have he_inv (u : Fin 12) (hu : u ∈ U) : pt ⟨8 + (toU u hu).val, by omega⟩ = u := by
      have h1 : (⟨8 + (toU u hu).val, by omega⟩ : Fin 12) = e u := Fin.ext (htoU_eq u hu)
      rw [h1]
      exact Equiv.apply_symm_apply (Equiv.ofBijective pt hpt_bij) u
    simp only [mem_insert, mem_singleton] at hq0_in hq1_in
    rcases hq0_in with rfl | rfl | rfl <;> rcases hq1_in with rfl | rfl | rfl
    · exact (hq01 rfl).elim
    · exact ⟨0, toU w0 hw0U, toU w1 hw1U, D0, D1, hD_eq.symm,
        by simpa [pPair, pt, he_inv w0 hw0U] using hD0eq,
        by simpa [pPair, pt, he_inv w1 hw1U] using hD1eq⟩
    · exact ⟨1, toU w0 hw0U, toU w1 hw1U, D0, D1, hD_eq.symm,
        by simpa [pPair, pt, he_inv w0 hw0U] using hD0eq,
        by simpa [pPair, pt, he_inv w1 hw1U] using hD1eq⟩
    · exact ⟨0, toU w1 hw1U, toU w0 hw0U, D1, D0, by rw [pair_comm, hD_eq],
        by simpa [pPair, pt, he_inv w1 hw1U] using hD1eq,
        by simpa [pPair, pt, he_inv w0 hw0U] using hD0eq⟩
    · exact (hq01 rfl).elim
    · exact ⟨2, toU w0 hw0U, toU w1 hw1U, D0, D1, hD_eq.symm,
        by simpa [pPair, pt, he_inv w0 hw0U] using hD0eq,
        by simpa [pPair, pt, he_inv w1 hw1U] using hD1eq⟩
    · exact ⟨1, toU w1 hw1U, toU w0 hw0U, D1, D0, by rw [pair_comm, hD_eq],
        by simpa [pPair, pt, he_inv w1 hw1U] using hD1eq,
        by simpa [pPair, pt, he_inv w0 hw0U] using hD0eq⟩
    · exact ⟨2, toU w1 hw1U, toU w0 hw0U, D1, D0, by rw [pair_comm, hD_eq],
        by simpa [pPair, pt, he_inv w1 hw1U] using hD1eq,
        by simpa [pPair, pt, he_inv w0 hw0U] using hD0eq⟩
    · exact (hq01 rfl).elim
  obtain ⟨pi, c0, c1, d0, d1, hd_eq, hd0_eq, hd1_eq⟩ := hD_ord
  let b0 := toU v0 hv0U
  let b1 := toU v1 hv1U
  let b2 := toU v2 hv2U
  -- Define the 12 blocks of Big L explicitly
  -- Define the 12 blocks of Big L explicitly
  let blk : Fin 12 → Block := fun i =>
    match i.val with
    | 0 => P | 1 => B0 | 2 => B1 | 3 => B2
    | 4 => {p0, r0, u0} | 5 => {p3, r0, u1} | 6 => {p4, r0, u2}
    | 7 => {p1, r1, v0} | 8 => {p3, r1, v1} | 9 => {p4, r1, v2}
    | 10 => d0 | _ => d1
  have hblk_mem (i : Fin 12) : blk i ∈ E19HighPairs.Big L := by
    fin_cases i
    · exact hPBig
    · exact (mem_erase.mp (mem_filter.mp hB0).1).2
    · exact (mem_erase.mp (mem_filter.mp hB1).1).2
    · exact (mem_erase.mp (mem_filter.mp hB2).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hA0).1).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hA1).1).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hA2).1).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hC0).1).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hC1).1).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hC2).1).1).2
    · have h0 : d0 ∈ inc K1 r2 := hd_eq ▸ mem_insert_self d0 {d1}
      exact (mem_erase.mp (mem_filter.mp (mem_filter.mp h0).1).1).2
    · have h1 : d1 ∈ inc K1 r2 := hd_eq ▸ mem_insert_of_mem (mem_singleton_self d1)
      exact (mem_erase.mp (mem_filter.mp (mem_filter.mp h1).1).1).2
  have hblk_mask (i : Fin 12) (x : Fin 12) :
      x ∈ blk i ↔ (u4Mask b0 b1 b2 c0 c1 pi i).testBit (e x).val = true := by
    have hpt_iff (a : Fin 12) : x = pt a ↔ (e x).val = a.val := by
      constructor
      · rintro rfl; rw [he_pt]
      · intro h; apply e.injective; rw [he_pt]; exact Fin.ext h
    have hU_iff (u : Fin 12) (hu : u ∈ U) : x = u ↔ (e x).val = 8 + (toU u hu).val := by
      rw [htoU_eq u hu]
      constructor
      · rintro rfl; rfl
      · intro h; exact e.injective (Fin.ext h)
    have h0 : x = p0 ↔ (e x).val = 0 := hpt_iff 0
    have h1 : x = p1 ↔ (e x).val = 1 := hpt_iff 1
    have h2 : x = p2 ↔ (e x).val = 2 := hpt_iff 2
    have h3 : x = p3 ↔ (e x).val = 3 := hpt_iff 3
    have h4 : x = p4 ↔ (e x).val = 4 := hpt_iff 4
    have h5 : x = r0 ↔ (e x).val = 5 := hpt_iff 5
    have h6 : x = r1 ↔ (e x).val = 6 := hpt_iff 6
    have h7 : x = r2 ↔ (e x).val = 7 := hpt_iff 7
    have h8 : x = u0 ↔ (e x).val = 8 := hpt_iff 8
    have h9 : x = u1 ↔ (e x).val = 9 := hpt_iff 9
    have h10 : x = u2 ↔ (e x).val = 10 := hpt_iff 10
    fin_cases i
    · change x ∈ P ↔ (31 : Nat).testBit (e x).val = true
      rw [testBit_31 (e x).isLt, hPeq5]
      simp only [mem_insert, mem_singleton]
      rw [h0, h1, h2, h3, h4]
      omega
    · change x ∈ B0 ↔ (mkMask 0 6 7).testBit (e x).val = true
      rw [hB0eq, testBit_mkMask (by decide) (by decide) (by decide) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h0, h6, h7]
    · change x ∈ B1 ↔ (mkMask 1 5 7).testBit (e x).val = true
      rw [hB1eq, testBit_mkMask (by decide) (by decide) (by decide) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h1, h5, h7]
    · change x ∈ B2 ↔ (mkMask 2 5 6).testBit (e x).val = true
      rw [hB2eq, testBit_mkMask (by decide) (by decide) (by decide) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h2, h5, h6]
    · change x ∈ ({p0, r0, u0} : Block) ↔ (mkMask 0 5 8).testBit (e x).val = true
      rw [testBit_mkMask (by decide) (by decide) (by decide) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h0, h5, h8]
    · change x ∈ ({p3, r0, u1} : Block) ↔ (mkMask 3 5 9).testBit (e x).val = true
      rw [testBit_mkMask (by decide) (by decide) (by decide) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h3, h5, h9]
    · change x ∈ ({p4, r0, u2} : Block) ↔ (mkMask 4 5 10).testBit (e x).val = true
      rw [testBit_mkMask (by decide) (by decide) (by decide) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h4, h5, h10]
    · change x ∈ ({p1, r1, v0} : Block) ↔ (mkMask 1 6 (8 + b0.val)).testBit (e x).val = true
      rw [testBit_mkMask (by decide) (by decide) (by omega) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h1, h6, hU_iff v0 hv0U]
    · change x ∈ ({p3, r1, v1} : Block) ↔ (mkMask 3 6 (8 + b1.val)).testBit (e x).val = true
      rw [testBit_mkMask (by decide) (by decide) (by omega) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h3, h6, hU_iff v1 hv1U]
    · change x ∈ ({p4, r1, v2} : Block) ↔ (mkMask 4 6 (8 + b2.val)).testBit (e x).val = true
      rw [testBit_mkMask (by decide) (by decide) (by omega) (e x).isLt]
      simp only [mem_insert, mem_singleton]; rw [h4, h6, hU_iff v2 hv2U]
    · change x ∈ d0 ↔ (mkMask (pPair pi).1.val 7 (8 + c0.val)).testBit (e x).val = true
      rw [hd0_eq, testBit_mkMask (by omega) (by decide) (by omega) (e x).isLt]
      simp only [mem_insert, mem_singleton]
      rw [hpt_iff ⟨(pPair pi).1.val, by omega⟩, h7, hpt_iff ⟨8 + c0.val, by omega⟩]
    · change x ∈ d1 ↔ (mkMask (pPair pi).2.val 7 (8 + c1.val)).testBit (e x).val = true
      rw [hd1_eq, testBit_mkMask (by omega) (by decide) (by omega) (e x).isLt]
      simp only [mem_insert, mem_singleton]
      rw [hpt_iff ⟨(pPair pi).2.val, by omega⟩, h7, hpt_iff ⟨8 + c1.val, by omega⟩]
  have hBig_card : (E19HighPairs.Big L).card = 12 := by
    have h1 := card_erase_add_one hPBig
    change K.card + 1 = (E19HighPairs.Big L).card at h1
    rw [hKsplit, card_union_of_disjoint hK01disj, hK0card, hK1card] at h1
    omega
  refine u4_finalize hF (E19H1H2H4.Setup.not_six h) e pt hpt_inj he_pt b0 b1 b2 c0 c1 pi blk
    hblk_mem hblk_mask hBig_card (fun u => ?_)
  have huU : pt ⟨8 + u.val, by omega⟩ ∈ U := by
    fin_cases u <;> (rw [hUeq4]; simp [pt])
  have hdeg2 : (inc K (pt ⟨8 + u.val, by omega⟩)).card = 2 := (hU_three _ huU).1
  have hkeq : inc (E19HighPairs.Big L) (pt ⟨8 + u.val, by omega⟩) = inc K (pt ⟨8 + u.val, by omega⟩) := by
    ext b
    simp only [inc, K, mem_filter, mem_erase]
    constructor
    · rintro ⟨hbBig, hmb⟩
      exact ⟨⟨fun hEq => disjoint_left.mp hPU (hEq ▸ hmb) huU, hbBig⟩, hmb⟩
    · rintro ⟨⟨_, hbBig⟩, hmb⟩
      exact ⟨hbBig, hmb⟩
  rw [hkeq]
  exact hdeg2

end E19PentadFourHigh

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro L M S h _ _ _ hmin hv84 _ h4
  exact E19PentadFourHigh.close_four h hmin hv84 h4
