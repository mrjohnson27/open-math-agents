import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-! First-step Kempe obstruction eliminates every eight-seven pair in the full 35-block frame. -/

open private Block Space Frame CriticalCore E2 neighbors deg inc IsProper
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable
  CriticalCore.volume_le volume
  Frame.linear Frame.size Frame.cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private kempe_color_hits_partner_12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

namespace E19SixFullNoEightSeven

open Finset
open scoped Classical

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


private lemma pair_mem_of_neighbor {S : Space} {v w : Fin 12} (hw : w ∈ neighbors S v) :
    w ≠ v ∧ ({v, w} : Block) ∈ S :=
  ⟨(mem_filter.mp hw).2.1, (mem_filter.mp (mem_filter.mp hw).2.2).1⟩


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


end E19SixFullNoEightSeven

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro L h hc _ _ _ _ _ _ hp7 _ _ _
  obtain ⟨u, v, huv, he, hu8, hv7⟩ := hp7
  have hv : v ∈ neighbors L u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm,
      Finset.mem_filter.mpr ⟨he, Finset.card_pair huv⟩⟩
  exact E19SixFullNoEightSeven.no_eight_seven h hc hv hu8 hv7
