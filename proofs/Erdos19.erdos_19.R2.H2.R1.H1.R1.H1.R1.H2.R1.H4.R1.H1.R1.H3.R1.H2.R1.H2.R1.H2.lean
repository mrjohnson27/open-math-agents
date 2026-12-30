import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! First-step Kempe obstructions rule out degree-eight vertices in the four-high case with sum at most 35. -/

open private Block Space Frame CriticalCore E2 neighbors deg inc IsProper
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable
  CriticalCore.volume_le CriticalCore.degree_le volume highPoints
  CriticalCore.two_degree_lower
  Frame.linear Frame.size Frame.size_le Frame.has_four Frame.card_le Frame.cover counts L3 Colorable g2_nbr_card_eq_deg
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private used free used_inj card_used mem_used free_spec pair_mem_of_neighbor
  spoke_mem
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

open private kempe_color_hits_partner_12 IsLinSpace IsLinSpace.mk sum_inc_card_sub_one_eq_11
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private E19FourHighProfiles.Obstruction E19FourHighProfiles.Obstruction.frame
  E19FourHighProfiles.Obstruction.core E19FourHighProfiles.Obstruction.four
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

namespace E19FourHighNoEight

open Finset
open scoped Classical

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

private def quads (L : Space) : Space := L.filter fun b => b.card = 4

private lemma dense_full {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv : 84 ≤ volume S) : S = L ∧ (85 ≤ volume S → (quads L).card ≤ 1) := by
  have hq : 1 ≤ (quads L).card := by
    obtain ⟨b,hb,h4⟩ := Frame.has_four h
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h4⟩⟩
  have hcount := (counts h).2.2
  change 2 * volume L + (quads L).card = 3 * L.card + 66 at hcount
  have hcard := Frame.card_le h
  have hmono : volume S ≤ volume L :=
    sum_le_sum_of_subset_of_nonneg (CriticalCore.sub hc) fun _ _ _ => Nat.zero_le _
  refine ⟨?_,by omega⟩
  by_contra heq
  obtain ⟨b,hbL,hbS⟩ := not_subset.mp
    (fun hSL : L ⊆ S => heq (Subset.antisymm (CriticalCore.sub hc) hSL))
  have hvol : (∑ b ∈ insert b S, b.card) ≤ volume L :=
    sum_le_sum_of_subset_of_nonneg (insert_subset hbL (CriticalCore.sub hc))
      fun _ _ _ => Nat.zero_le _
  rw [sum_insert hbS] at hvol
  change b.card + volume S ≤ volume L at hvol
  have hb2 := Frame.size h b hbL
  omega

private lemma pair_degree_full {L : Space} (h : Frame L) (y : Fin 12) :
    11 + (inc (E2 L) y).card = 2 * deg L y + (inc (quads L) y).card := by
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have hsum : ∑ b ∈ inc L y, (b.card - 1) = 11 := sum_inc_card_sub_one_eq_11 hL y
  have heq (b : Block) (hb : b ∈ inc L y) :
      (b.card - 1) + (if b.card = 2 then 1 else 0) =
        2 + (if b.card = 4 then 1 else 0) := by
    have hbL := (mem_filter.mp hb).1
    have := Frame.size h b hbL
    have := Frame.size_le h b hbL
    interval_cases b.card <;> decide
  have hh := sum_congr rfl heq
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,hsum] at hh
  have h2 : (inc L y).filter (fun b => b.card = 2) = inc (E2 L) y := by
    ext b
    simp only [inc,E2,mem_filter]
    tauto
  have h4 : (inc L y).filter (fun b => b.card = 4) = inc (quads L) y := by
    ext b
    simp only [inc,quads,mem_filter]
    tauto
  rw [h2,h4] at hh
  change 11 + (inc (E2 L) y).card = deg L y * 2 + (inc (quads L) y).card at hh
  omega

private lemma crossing_block {L : Space} (h : Frame L) {x y u : Fin 12}
    (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ b ∈ inc (L.erase {x,y}) y, u ∈ b := by
  obtain ⟨b,hb,hyb,hub⟩ := Frame.cover h y u hyu
  have hbe : b ≠ ({x,y} : Block) := by
    intro heq
    exact hyu (mem_pair_other (heq ▸ hub) hxu.symm).symm
  exact ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨hbe,hb⟩,hyb⟩,hub⟩

/- There is room for at most one color above its minimum support. Four or more
pair partners at the degree-eight point force incompatible uses of this color
or more space on four-point blocks than the frame allows. -/
set_option maxHeartbeats 1800000 in
theorem no_eight_six {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6) :
    False := by
  classical
  obtain ⟨c₀,hp₀⟩ := CriticalCore.erase_colorable hc _ (pair_mem_of_neighbor hy).2
  have hv₀ := tight_excess h hc hy hx8 hy6 hp₀
  have ⟨hf,hqcap⟩ := dense_full h hc (by omega : 84 ≤ volume S)
  subst S
  let e : Block := {x,y}
  let M := L.erase e
  let N := (neighbors L x).erase y
  let A := used M c₀ y
  let B := used M c₀ x
  let D : Block := univ.filter fun i => (if i ∈ A then 8 else 6) < (support M c₀ i).card
  have hp : IsProper M c₀ := hp₀
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  obtain ⟨_,hdis,_,_,_,_⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hla,hlb⟩ := tight_loads h hc hy hx8 hy6 hp
  have hcap := CriticalCore.volume_le hc
  have hv : 84 + D.card ≤ volume L := hv₀
  have hD : D.card ≤ 1 := by omega
  have eq_bad (i j : Fin 12) (hi : i ∈ D) (hj : j ∈ D) : i = j :=
    card_le_one.mp hD i hi j hj
  have hqone (i : Fin 12) (hi : i ∈ D) : (quads L).card ≤ 1 := by
    have hh := card_pos.mpr ⟨i,hi⟩
    exact hqcap (by omega)
  have hN : 4 ≤ N.card := by
    change 4 ≤ ((neighbors L x).erase y).card
    rw [card_erase_of_mem hy, show (neighbors L x).card = deg (E2 L) x from g2_nbr_card_eq_deg x]
    have hh := CriticalCore.two_degree_lower hc x
    omega
  have hcommon (u : Fin 12) (hu : u ∈ N) : u ∉ neighbors L y := by
    intro h'
    exact E19H4CommonKempe.tight_triangle hc hxy he
      (mem_inter.mpr ⟨mem_of_mem_erase hu,h'⟩) (by omega : deg L x + deg L y = 14)
  have hn' (u : Fin 12) (hu : u ∈ N) : u ≠ x ∧ u ≠ y :=
    ⟨(pair_mem_of_neighbor (mem_of_mem_erase hu)).1,(mem_erase.mp hu).1⟩
  have hsp (u : Fin 12) (hu : u ∈ N) : ({x,u} : Block) ∈ inc M x :=
    mem_filter.mpr ⟨spoke_mem (mem_of_mem_erase hu) (hn' u hu).2,mem_insert_self _ _⟩
  have hiA (Y : Block) (hY : Y ∈ inc M y) : c₀ Y ∈ A :=
    mem_used (mem_filter.mp hY).1 (mem_filter.mp hY).2
  have hiB (X : Block) (hX : X ∈ inc M x) : c₀ X ∈ B :=
    mem_used (mem_filter.mp hX).1 (mem_filter.mp hX).2
  have hbad (X Y : Block) (hX : X ∈ inc M x) (hY : Y ∈ inc M y)
      (hm : (X ∩ Y).Nonempty) (hsize : Y.card < X.card + 2) :
      c₀ X ∈ D ∨ c₀ Y ∈ D := by
    by_contra! hh
    have hAX : c₀ X ∉ A := fun ha => disjoint_left.mp hdis ha (hiB X hX)
    have hBex : ¬ 6 < (support M c₀ (c₀ X)).card := by
      intro hn
      exact hh.1 (mem_filter.mpr ⟨mem_univ _,(if_neg hAX).symm ▸ hn⟩)
    have hAex : ¬ 8 < (support M c₀ (c₀ Y)).card := by
      intro hn
      exact hh.2 (mem_filter.mpr ⟨mem_univ _,(if_pos (hiA Y hY)).symm ▸ hn⟩)
    have hXmass := le_antisymm (Nat.le_of_not_gt hBex) (hlb _ (hiB X hX))
    have hYmass := le_antisymm (Nat.le_of_not_gt hAex) (hla _ (hiA Y hY))
    exact (not_lt_of_ge (tight_meeting h hc hy hx8 hy6 hp hX hY hm hXmass hYmass)) hsize
  have hcross (u : Fin 12) (hu : u ∈ N) : ∃ Y ∈ inc M y, u ∈ Y :=
    crossing_block h (hn' u hu).1.symm (hn' u hu).2.symm
  have hbad_cross (u : Fin 12) (hu : u ∈ N)
      (Y : Block) (hY : Y ∈ inc M y) (huY : u ∈ Y) (hlt : Y.card < 4) :
      c₀ {x,u} ∈ D ∨ c₀ Y ∈ D := by
    have hh : ({x,u} : Block).card = 2 := card_pair (hn' u hu).1.symm
    exact hbad {x,u} Y (hsp u hu) hY
      ⟨u,mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),huY⟩⟩ (by omega)
  have hYbound (Y : Block) (hY : Y ∈ inc M y) : Y.card ≤ 4 :=
    Frame.size_le h Y (mem_of_mem_erase (mem_filter.mp hY).1)
  by_cases hyQ : (inc (quads L) y).Nonempty
  · obtain ⟨Q,hQ⟩ := hyQ
    obtain ⟨hQq,hyQ⟩ := mem_filter.mp hQ
    have hQ4 : Q.card = 4 := (mem_filter.mp hQq).2
    have hqpos : 1 ≤ (inc (quads L) y).card := card_pos.mpr ⟨Q,hQ⟩
    have hP := pair_degree_full h y
    have hcard : 2 ≤ (neighbors L y).card := by
      rw [show (neighbors L y).card = deg (E2 L) y from g2_nbr_card_eq_deg y]
      change 2 ≤ (inc (E2 L) y).card
      omega
    have hrem : 0 < ((neighbors L y).erase x).card := by
      rw [card_erase_of_mem (neighbor_rev hy)]
      omega
    obtain ⟨w,hw⟩ := card_pos.mp hrem
    obtain ⟨hwx,hwn⟩ := mem_erase.mp hw
    have hwy := (pair_mem_of_neighbor hwn).1
    let Yw : Block := {y,w}
    have hyw : Yw ∈ inc M y := by
      refine mem_filter.mpr ⟨?_,mem_insert_self _ _⟩
      change ({y,w} : Block) ∈ L.erase {x,y}
      rw [pair_comm x y]
      exact spoke_mem hwn hwx
    obtain ⟨Xw,hXw,hwX⟩ := crossing_block (x := y) (y := x) h hwy.symm hwx.symm
    rw [pair_comm y x] at hXw
    have hXw2 := Frame.size h Xw (mem_of_mem_erase (mem_filter.mp hXw).1)
    have hYw2 : Yw.card = 2 := card_pair hwy.symm
    have hbady := hbad Xw Yw hXw hyw
      ⟨w,mem_inter.mpr ⟨hwX,mem_insert_of_mem (mem_singleton_self _)⟩⟩ (by omega)
    have hqcap' : (quads L).card ≤ 1 :=
      hbady.elim (hqone _) (hqone _)
    have hnQ : N ⊆ Q.erase y := by
      intro u hu
      obtain ⟨Y,hY,huY⟩ := hcross u hu
      have hY4 : Y.card = 4 := by
        by_contra hn
        have hle := hYbound Y hY
        have hbadx := hbad_cross u hu Y hY huY (by omega)
        have hb (hbX : c₀ Xw ∈ D) (hbU : c₀ {x,u} ∈ D) : False := by
          have hcol := eq_bad _ _ hbX hbU
          have heq := used_inj hp x (mem_coe.mpr hXw) (mem_coe.mpr (hsp u hu)) hcol
          have hwu := mem_pair_other (heq ▸ hwX) hwx
          exact hcommon u hu (hwu ▸ hwn)
        have ha (hbY : c₀ Yw ∈ D) (hbU : c₀ Y ∈ D) : False := by
          have hcol := eq_bad _ _ hbU hbY
          have heq := used_inj hp y (mem_coe.mpr hY) (mem_coe.mpr hyw) hcol
          have huw := mem_pair_other (heq ▸ huY) (hn' u hu).2
          exact hcommon u hu (huw.symm ▸ hwn)
        rcases hbady with hwD | hwD <;> rcases hbadx with huD | huD
        · exact hb hwD huD
        · exact disjoint_left.mp hdis (hiA Y hY) (eq_bad _ _ hwD huD ▸ hiB Xw hXw)
        · exact disjoint_left.mp hdis (hiA Yw hyw) (eq_bad _ _ huD hwD ▸ hiB _ (hsp u hu))
        · exact ha hwD huD
      have hYq : Y ∈ quads L := mem_filter.mpr
        ⟨mem_of_mem_erase (mem_filter.mp hY).1,hY4⟩
      have heq := card_le_one.mp hqcap' Y hYq Q hQq
      exact mem_erase.mpr ⟨(hn' u hu).2,heq ▸ huY⟩
    have hl := card_le_card hnQ
    rw [card_erase_of_mem hyQ,hQ4] at hl
    omega
  · have hcY (u : Fin 12) (hu : u ∈ N) :
        ∃ Y ∈ inc M y, u ∈ Y ∧ (c₀ {x,u} ∈ D ∨ c₀ Y ∈ D) := by
      obtain ⟨Y,hY,huY⟩ := hcross u hu
      have hlt : Y.card < 4 := by
        have hle := hYbound Y hY
        by_contra! hn
        exact hyQ ⟨Y,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hY).1,by omega⟩,(mem_filter.mp hY).2⟩⟩
      exact ⟨Y,hY,huY,hbad_cross u hu Y hY huY hlt⟩
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < N.card by omega)
    obtain ⟨Y,hY,huY,hbU | hbY⟩ := hcY u hu
    · have hsub : N ⊆ ({u} : Block) := by
        intro v hv
        obtain ⟨Z,hZ,_,hz | hz⟩ := hcY v hv
        · have hcol := eq_bad _ _ hz hbU
          have heq := used_inj hp x (mem_coe.mpr (hsp v hv)) (mem_coe.mpr (hsp u hu)) hcol
          exact mem_singleton.mpr (mem_pair_other
            (heq ▸ mem_insert_of_mem (mem_singleton_self _)) (hn' v hv).1)
        · exact (disjoint_left.mp hdis (hiA Z hZ)
            (eq_bad _ _ hbU hz ▸ hiB _ (hsp u hu))).elim
      have hl := card_le_card hsub
      rw [card_singleton] at hl
      omega
    · have hsub : N ⊆ Y.erase y := by
        intro v hv
        obtain ⟨Z,hZ,hvZ,hz | hz⟩ := hcY v hv
        · exact (disjoint_left.mp hdis (hiA Y hY)
            (eq_bad _ _ hz hbY ▸ hiB _ (hsp v hv))).elim
        · have hcol := eq_bad _ _ hz hbY
          have heq := used_inj hp y (mem_coe.mpr hZ) (mem_coe.mpr hY) hcol
          exact mem_erase.mpr ⟨(hn' v hv).2,heq ▸ hvZ⟩
      have hl := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mp hY).2] at hl
      have hYle := hYbound Y hY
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

theorem close_four_sum35 {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (h4 : (highPoints S).card = 4) (hsum : (∑ v ∈ highPoints S, deg S v) ≤ 35) : False := by
  have hex : ∃ x ∈ highPoints S, deg S x = 8 := by
    by_contra! hall
    have h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v := fun v hv => by
      have h8 : 8 ≤ deg S v := (mem_filter.mp hv).2
      have hne := hall v hv
      omega
    have hlb : 36 ≤ ∑ v ∈ highPoints S, deg S v := by
      calc
        36 = ∑ _v ∈ highPoints S, 9 := by simp [h4]
        _ ≤ _ := sum_le_sum h9
    omega
  obtain ⟨x, hxH, hx8⟩ := hex
  have hsub : neighbors S x ⊆ (highPoints S).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨(pair_mem_of_neighbor hy).1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hh := edge_degree_sum hc hy
    by_contra hn
    have hc' : deg S y = 6 ∨ deg S y = 7 := by omega
    exact hc'.elim (no_eight_six h hc hy hx8) (no_eight_seven h hc hy hx8)
  have hle := card_le_card hsub
  rw [card_erase_of_mem hxH, h4,
    show (neighbors S x).card = deg (E2 S) x from g2_nbr_card_eq_deg x] at hle
  have htwo := CriticalCore.two_degree_lower hc x
  omega

end E19FourHighNoEight

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro L S h _ _ _ _ _ hsum _
  exact E19FourHighNoEight.close_four_sum35
    (E19FourHighProfiles.Obstruction.frame h)
    (E19FourHighProfiles.Obstruction.core h)
    (E19FourHighProfiles.Obstruction.four h)
    hsum
