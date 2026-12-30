import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! Pair large blocks and extend the three stars in degree order. -/

open private Block Space Frame CriticalCore E2 L3 highPoints inc deg volume
  IsProper Colorable Frame.size Frame.linear Frame.size_le Frame.cover Frame.support_full Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.vertex_cover CriticalCore.high_degree_sum_pairs counts
  space_card_eq_E2_add_L3 deg_eq_E2_add_L3 deg_E2_add_two_L3_le_11 sum_pairs_in_subset g2_nbr_card_eq_deg neighbors
  pairwiseDisjoint_inc_erase
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private used used_inj card_used free free_spec pair_mem_of_neighbor RecoloringObstruction
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

open private fiber hits pairs end_eq inc_pair_repr cross cross_repr cross_edge cross_sub
  inc_partition cover_pair_inter degree_mono two_fiber support_two_le extend inner inner_small
  color_inner cross_disjoint cross_inner_disjoint lowSeven quads nbr_symm
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

namespace E19LowSeven

private lemma hit_sum (P : Space) (W : Block) :
    hits P W = ∑ w ∈ W, deg P w := by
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

private def outer (S : Space) (U : Block) : Space :=
  (L3 S).filter fun b => (b ∩ U).Nonempty

private def low (S : Space) : Block := univ \ highPoints S

private lemma low_card {S : Space} (hh : (highPoints S).card = 3) : (low S).card = 9 := by
  rw [low, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hh]

private lemma low_mem {S : Space} {x : Fin 12} : x ∈ low S ↔ x ∉ highPoints S := by
  simp [low]

private lemma lowSeven_sub (S : Space) : lowSeven S ⊆ low S := by
  intro w hw
  apply low_mem.mpr
  intro hwh
  have := (mem_filter.mp hw).2
  have := (mem_filter.mp hwh).2
  omega

private lemma outer_properties {S : Space}
    (hU : ∀ w ∈ lowSeven S, deg (L3 S) w = 4 ∧
      ∀ b ∈ inc (L3 S) w, b.card = 3 ∧ Disjoint b (highPoints S)) :
    (∀ b ∈ outer S (lowSeven S), b.card = 3 ∧ b ⊆ low S) ∧
    (∀ w ∈ lowSeven S, deg (outer S (lowSeven S)) w = 4) := by
  constructor
  · intro b hb
    obtain ⟨hbK, w, hw⟩ := mem_filter.mp hb
    obtain ⟨hwb,hwU⟩ := mem_inter.mp hw
    obtain ⟨h3,hd⟩ := (hU w hwU).2 b (mem_filter.mpr ⟨hbK,hwb⟩)
    exact ⟨h3,fun x hx => low_mem.mpr (fun hxH => disjoint_left.mp hd hx hxH)⟩
  · intro w hw
    have heq : inc (outer S (lowSeven S)) w = inc (L3 S) w := by
      ext b
      simp only [inc, outer, mem_filter]
      exact ⟨fun ⟨⟨hb,_⟩,hwb⟩ => ⟨hb,hwb⟩, fun ⟨hb,hwb⟩ =>
        ⟨⟨hb,w,mem_inter.mpr ⟨hwb,hw⟩⟩,hwb⟩⟩
    simpa only [deg, heq] using (hU w hw).1

private lemma outer_lower {S : Space} (hU : 3 ≤ (lowSeven S).card)
    (hA : ∀ w ∈ lowSeven S, deg (outer S (lowSeven S)) w = 4)
    (hlin : ∀ a ∈ L3 S, ∀ b ∈ L3 S, a ≠ b → (a ∩ b).card ≤ 1) :
    9 ≤ (outer S (lowSeven S)).card := by
  let A := outer S (lowSeven S)
  obtain ⟨T,hT,hT3⟩ := exists_subset_card_eq hU
  have h12 : hits A T = 12 := by
    rw [hit_sum, sum_congr rfl (fun w hw => hA w (hT hw)), sum_const, smul_eq_mul, hT3]
  have hQ : pairs A T ≤ 6 := by
    have h := sum_pairs_in_subset
      (S := A) (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) T
    simpa only [pairs,hT3] using h
  have hpoint (b : Block) (_ : b ∈ A) :
      2 * (b ∩ T).card ≤ 2 + (b ∩ T).card * ((b ∩ T).card - 1) := by
    have hb := card_le_card (inter_subset_right : b ∩ T ⊆ T)
    rw [hT3] at hb
    interval_cases (b ∩ T).card <;> decide
  have hs := sum_le_sum hpoint
  simp only [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hs
  change 2 * hits A T ≤ A.card * 2 + pairs A T at hs
  change 9 ≤ A.card
  omega

private lemma enough_good {S : Space} (hh : (highPoints S).card = 3)
    (hA : ∀ b ∈ outer S (lowSeven S), b.card = 3 ∧ b ⊆ low S)
    (hlin : ∀ a ∈ L3 S, ∀ b ∈ L3 S, a ≠ b → (a ∩ b).card ≤ 1) :
    (L3 S).card - 12 ≤ ((L3 S \ outer S (lowSeven S)).filter
      fun b => (b ∩ low S).card ≤ 2).card := by
  let A := outer S (lowSeven S)
  let G := (L3 S \ A).filter fun b => (b ∩ low S).card ≤ 2
  let B := (L3 S).filter fun b => b ∈ A ∨ 3 ≤ (b ∩ low S).card
  have hpart : L3 S \ G = B := by
    ext b
    simp only [G,B,mem_sdiff,mem_filter]
    have hn : (¬ (b ∩ low S).card ≤ 2) ↔ 3 ≤ (b ∩ low S).card := by omega
    rw [← hn]
    tauto
  have hq : pairs B (low S) ≤ 72 := by
    have h := sum_pairs_in_subset
      (S := B) (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) (low S)
    simpa only [pairs, low_card hh] using h
  have h3 : ∀ b ∈ B, 3 ≤ (b ∩ low S).card := by
    intro b hb
    rcases (mem_filter.mp hb).2 with ha | hb
    · obtain ⟨hc,hs⟩ := hA b ha
      rw [inter_eq_left.mpr hs, hc]
    · exact hb
  have h6 : 6 * B.card ≤ pairs B (low S) := by
    calc
      _ = ∑ _b ∈ B, 6 := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun b hb =>
        Nat.mul_le_mul (h3 b hb) (show 2 ≤ (b ∩ low S).card - 1 by have := h3 b hb; omega)
  have hsub : G ⊆ L3 S := (filter_subset _ _).trans sdiff_subset
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hpart] at hcard
  change (L3 S).card - 12 ≤ G.card
  omega

private lemma inc_outer_bound {S : Space} {A : Space}
    (hA : ∀ b ∈ A, b.card = 3 ∧ b ⊆ low S)
    (hh : (highPoints S).card = 3)
    (hlin : ∀ a ∈ L3 S, ∀ b ∈ L3 S, a ≠ b → (a ∩ b).card ≤ 1)
    (hsub : A ⊆ L3 S) {e : Block} (he : e ∈ L3 S) (heA : e ∉ A)
    {x : Fin 12} (hx : x ∈ e ∩ low S) : 2 * deg A x + (e ∩ low S).card ≤ 9 := by
  have hcover : (inc A x).biUnion (fun b => b.erase x) ⊆ low S \ (e ∩ low S) := by
    intro y hy
    obtain ⟨b,hb,hyb⟩ := mem_biUnion.mp hy
    obtain ⟨hbA,hxb⟩ := mem_filter.mp hb
    obtain ⟨hyx,hyb'⟩ := mem_erase.mp hyb
    have hyl := (hA b hbA).2 hyb'
    apply mem_sdiff.mpr
    refine ⟨hyl, ?_⟩
    intro hye
    have hsubset : ({x,y} : Block) ⊆ b ∩ e := by
      apply insert_subset
      · exact mem_inter.mpr ⟨hxb,(mem_inter.mp hx).1⟩
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hyb',(mem_inter.mp hye).1⟩)
    have hlo := card_le_card hsubset
    rw [card_pair hyx.symm] at hlo
    have hhi := hlin b (hsub hbA) e he (fun eq => heA (eq ▸ hbA))
    omega
  have hbi : ((inc A x).biUnion (fun b => b.erase x)).card = 2 * deg A x := by
    rw [card_biUnion (pairwiseDisjoint_inc_erase
      (fun a ha b hb => hlin a (hsub ha) b (hsub hb)) x)]
    have heq (b : Block) (hb : b ∈ inc A x) : (b.erase x).card = 2 := by
      rw [card_erase_of_mem (mem_filter.mp hb).2, (hA b (mem_filter.mp hb).1).1]
    rw [sum_congr rfl heq, sum_const, smul_eq_mul, mul_comm]
    rfl
  have hcard := card_le_card hcover
  rw [hbi, card_sdiff_of_subset inter_subset_right,low_card hh] at hcard
  have hle := card_le_card (inter_subset_right : e ∩ low S ⊆ low S)
  rw [low_card hh] at hle
  omega

private def hitsBlock (A : Space) (e : Block) : Space :=
  A.filter fun b => (b ∩ e).Nonempty

private lemma hitsBlock_eq {S : Space} {A : Space}
    (hA : ∀ b ∈ A, b ⊆ low S) (e : Block) :
    hitsBlock A e = (e ∩ low S).biUnion (inc A) := by
  ext b
  constructor
  · intro hb
    obtain ⟨hbA,x,hx⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).2,hA b hbA (mem_inter.mp hx).1⟩,
      mem_filter.mpr ⟨hbA,(mem_inter.mp hx).1⟩⟩
  · intro hb
    obtain ⟨x,hxe,hxb⟩ := mem_biUnion.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp hxb).1,x,mem_inter.mpr
      ⟨(mem_filter.mp hxb).2,(mem_inter.mp hxe).1⟩⟩

private lemma distinct_footprints {A : Space} {x y : Fin 12} (hxy : x ≠ y)
    (hlin : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).card ≤ 1) :
    ((inc A x) ∩ (inc A y)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  by_contra hne
  obtain ⟨hax,hay⟩ := mem_inter.mp ha
  obtain ⟨hbx,hby⟩ := mem_inter.mp hb
  have hp : ({x,y} : Block) ⊆ a ∩ b :=
    insert_subset (mem_inter.mpr ⟨(mem_filter.mp hax).2,(mem_filter.mp hbx).2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hay).2,(mem_filter.mp hby).2⟩))
  have hlo := card_le_card hp
  rw [card_pair hxy] at hlo
  have hhi := hlin a (mem_filter.mp hax).1 b (mem_filter.mp hbx).1 hne
  omega

private lemma good_matching {S : Space} (hh : (highPoints S).card = 3)
    (hU : 3 ≤ (lowSeven S).card)
    (hA : ∀ b ∈ outer S (lowSeven S), b.card = 3 ∧ b ⊆ low S)
    (ha : 9 ≤ (outer S (lowSeven S)).card)
    (hlin : ∀ a ∈ L3 S, ∀ b ∈ L3 S, a ≠ b → (a ∩ b).card ≤ 1)
    {T : Space} (hT4 : T.card ≤ 4)
    (hT : ∀ b ∈ T, b ∈ L3 S ∧ b ∉ outer S (lowSeven S) ∧ (b ∩ low S).card ≤ 2) :
    ∃ f : T → Block, Function.Injective f ∧
      ∀ b : T, f b ∈ outer S (lowSeven S) ∧ Disjoint (f b) b.1 := by
  let A := outer S (lowSeven S)
  change 9 ≤ A.card at ha
  let avail (e : T) := A \ hitsBlock A e.1
  have hsub (e : T) : hitsBlock A e.1 ⊆ A := filter_subset _ _
  have hcover (e : T) (x : Fin 12) (hx : x ∈ e.1 ∩ low S) :
      2 * deg A x + (e.1 ∩ low S).card ≤ 9 :=
    inc_outer_bound hA hh hlin (filter_subset _ _) (hT e.1 e.2).1 (hT e.1 e.2).2.1 hx
  have hfew (e : T) : (hitsBlock A e.1).card ≤
      if (e.1 ∩ low S).card < 2 then 4 else 6 := by
    have hs : (hitsBlock A e.1).card ≤
        ∑ x ∈ e.1 ∩ low S, deg A x := by
      rw [hitsBlock_eq (fun b hb => (hA b hb).2)]
      exact card_biUnion_le
    by_cases he : (e.1 ∩ low S).card < 2
    · rw [if_pos he]
      have ht := sum_le_sum (s := e.1 ∩ low S) (fun x hx =>
        show deg A x ≤ 4 by have := hcover e x hx; omega)
      rw [sum_const, smul_eq_mul] at ht
      omega
    · rw [if_neg he]
      have hc : (e.1 ∩ low S).card = 2 := by have := (hT e.1 e.2).2.2; omega
      have ht := sum_le_sum (s := e.1 ∩ low S) (fun x hx =>
        show deg A x ≤ 3 by have := hcover e x hx; omega)
      rw [sum_const, smul_eq_mul, hc] at ht
      exact hs.trans ht
  have hsum (e : T) : (avail e).card + (hitsBlock A e.1).card = A.card :=
    card_sdiff_add_card_eq_card (hsub e)
  have h3 (e : T) : 3 ≤ (avail e).card := by
    have := hsum e
    have h := hfew e
    split at h <;> omega
  have hsharp (e : T) (he : (avail e).card ≤ 3) :
      (e.1 ∩ low S).card = 2 ∧ ∀ x ∈ e.1 ∩ low S, deg A x = 3 := by
    have hs := hsum e
    have h := hfew e
    have h2 : (e.1 ∩ low S).card = 2 := by
      have := (hT e.1 e.2).2.2
      split at h <;> omega
    refine ⟨h2, ?_⟩
    intro x hx
    have hb := hcover e x hx
    by_contra hn
    have h2x : deg A x ≤ 2 := by omega
    have hs' : (hitsBlock A e.1).card ≤ ∑ y ∈ e.1 ∩ low S, deg A y := by
      rw [hitsBlock_eq (fun b hb => (hA b hb).2)]
      exact card_biUnion_le
    have hr := sum_erase_add (e.1 ∩ low S) (deg A) hx
    have hrest := sum_le_sum (s := (e.1 ∩ low S).erase x) (fun y hy =>
      show deg A y ≤ 3 by have := hcover e y (mem_of_mem_erase hy); omega)
    rw [sum_const,smul_eq_mul, card_erase_of_mem hx,h2] at hrest
    simp only [h2, Nat.lt_irrefl, if_false] at h
    omega
  have hall (D : Finset T) : D.card ≤ (D.biUnion avail).card := by
    by_contra hbad
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < D.card by omega)
    have hd4 : D.card ≤ 4 := (card_le_univ D).trans (by simpa using hT4)
    have hinc (e : T) (he : e ∈ D) : avail e ⊆ D.biUnion avail :=
      fun _ h => mem_biUnion.mpr ⟨e, he, h⟩
    have hsize (e : T) (he : e ∈ D) : (avail e).card ≤ 3 := by
      have := card_le_card (hinc e he)
      omega
    have hD4 : D.card = 4 := by
      have := card_le_card (hinc e he)
      have := h3 e
      omega
    have havi (e₁ e₂ : T) (he₁ : e₁ ∈ D) (he₂ : e₂ ∈ D) : avail e₁ = avail e₂ := by
      have hu (b : T) (hb : b ∈ D) : avail b = D.biUnion avail :=
        eq_of_subset_of_card_le (hinc b hb) (by have := h3 b; omega)
      exact (hu e₁ he₁).trans (hu e₂ he₂).symm
    let C (b : T) := b.1 ∩ low S
    have hdis : (D : Set T).PairwiseDisjoint C := by
      intro b hb b' hb' hne
      have hbD := mem_coe.mp hb
      have hb'D := mem_coe.mp hb'
      obtain ⟨hC,hdeg⟩ := hsharp b (hsize b hbD)
      obtain ⟨hC',hdeg'⟩ := hsharp b' (hsize b' hb'D)
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      obtain ⟨y,heq⟩ := card_eq_one.mp (show ((C b).erase x).card = 1 by
        rw [card_erase_of_mem hx]; exact congrArg (· - 1) hC)
      obtain ⟨z,heq'⟩ := card_eq_one.mp (show ((C b').erase x).card = 1 by
        rw [card_erase_of_mem hx']; exact congrArg (· - 1) hC')
      have hyC : y ∈ C b := mem_of_mem_erase (heq.symm ▸ mem_singleton_self y)
      have hzC : z ∈ C b' := mem_of_mem_erase (heq'.symm ▸ mem_singleton_self z)
      have hyx := (mem_erase.mp (heq.symm ▸ mem_singleton_self y)).1
      have hzx := (mem_erase.mp (heq'.symm ▸ mem_singleton_self z)).1
      have hCb : C b = {x,y} := (insert_erase hx).symm.trans (congrArg (insert x) heq)
      have hCb' : C b' = {x,z} := (insert_erase hx').symm.trans (congrArg (insert x) heq')
      have hyz : y ≠ z := by
        intro eq
        have hs : ({x,y} : Block) ⊆ b.1 ∩ b'.1 :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hx').1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr
              ⟨(mem_inter.mp hyC).1,eq ▸ (mem_inter.mp hzC).1⟩))
        have hlo := card_le_card hs
        rw [card_pair (Ne.symm hyx)] at hlo
        have hhi := hlin b.1 (hT b.1 b.2).1 b'.1 (hT b'.1 b'.2).1
          (fun heq => hne (Subtype.ext heq))
        omega
      have hfoot : hitsBlock A b.1 = hitsBlock A b'.1 := by
        have hc := congrArg (fun X : Space => A \ X) (havi b b' hbD hb'D)
        simpa only [avail, Finset.sdiff_sdiff_eq_self (hsub b), Finset.sdiff_sdiff_eq_self (hsub b')] using hc
      have hf (b : T) (y : Fin 12) (hxy : x ≠ y) (he : C b = {x,y}) :
          hitsBlock A b.1 \ inc A x = inc A y := by
        rw [hitsBlock_eq (fun a ha => (hA a ha).2), show b.1 ∩ low S = C b from rfl, he]
        rw [biUnion_insert]
        have hs : ({y} : Block).biUnion (inc A) = inc A y := by
          ext a
          simp
        rw [hs]
        ext a
        simp only [mem_sdiff, mem_union]
        have hdis : Disjoint (inc A x) (inc A y) := by
          rw [disjoint_left]
          intro a hax hay
          have hs : ({x,y} : Block) ⊆ a ∩ b.1 := by
            have hx' : x ∈ C b := he.symm ▸ mem_insert_self x _
            have hy' : y ∈ C b := he.symm ▸ mem_insert_of_mem (mem_singleton_self y)
            exact insert_subset (mem_inter.mpr ⟨(mem_filter.mp hax).2,(mem_inter.mp hx').1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hay).2,(mem_inter.mp hy').1⟩))
          have hlo := card_le_card hs
          rw [card_pair hxy] at hlo
          have hax' := (mem_filter.mp hax).1
          have hhi := hlin a (mem_filter.mp hax').1 b.1 (hT b.1 b.2).1
            (fun heq => (hT b.1 b.2).2.1 (heq ▸ hax'))
          omega
        constructor
        · tauto
        · intro ha
          exact ⟨Or.inr ha, fun hx => disjoint_left.mp hdis hx ha⟩
      have hsame : inc A y = inc A z := by
        rw [← hf b y (Ne.symm hyx) hCb, hfoot, hf b' z (Ne.symm hzx) hCb']
      have hlim := distinct_footprints hyz (A := A)
        (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
      rw [← hsame, inter_self] at hlim
      have h3y : (inc A y).card = 3 := hdeg y hyC
      omega
    have hu : D.biUnion C ⊆ low S \ lowSeven S := by
      intro x hx
      obtain ⟨b,_,hxb⟩ := mem_biUnion.mp hx
      obtain ⟨hxB,hxL⟩ := mem_inter.mp hxb
      exact mem_sdiff.mpr ⟨hxL,fun hxU => (hT b.1 b.2).2.1
        (mem_filter.mpr ⟨(hT b.1 b.2).1,x,mem_inter.mpr ⟨hxB,hxU⟩⟩)⟩
    have h8 : (D.biUnion C).card = 8 := by
      rw [card_biUnion hdis, sum_congr rfl (fun b hb => (hsharp b (hsize b hb)).1),
        sum_const, smul_eq_mul, hD4]
    have hcard := card_le_card hu
    rw [h8, card_sdiff_of_subset (lowSeven_sub S), low_card hh] at hcard
    omega
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hall
  refine ⟨f,hf,fun b => ⟨(mem_sdiff.mp (hmem b)).1,?_⟩⟩
  exact disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp fun h => (mem_sdiff.mp (hmem b)).2
      (mem_filter.mpr ⟨(mem_sdiff.mp (hmem b)).1,h⟩))

private lemma pack_large {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (hU : 3 ≤ (lowSeven S).card)
    (hprofile : ∀ w ∈ lowSeven S, deg (L3 S) w = 4 ∧
      ∀ b ∈ inc (L3 S) w, b.card = 3 ∧ Disjoint b (highPoints S))
    (hmin : 12 ≤ (L3 S).card) (hmax : (L3 S).card ≤ 16) :
    ∃ (c : Block → Fin 12) (D : Block), IsProper (L3 S) c ∧
      D.card ≤ (L3 S).card - 12 ∧
      (∀ i, (fiber (L3 S) c i).card ≤ 2) ∧
      (∀ i ∉ D, (fiber (L3 S) c i).card ≤ 1) ∧
      (∀ i, ((fiber (L3 S) c i).filter fun b => (b ∩ lowSeven S).Nonempty).card ≤ 1) := by
  let K := L3 S
  let A := outer S (lowSeven S)
  let G := (K \ A).filter fun b => (b ∩ low S).card ≤ 2
  have hlin (a : Block) (ha : a ∈ K) (b : Block) (hb : b ∈ K) (hne : a ≠ b) :
      (a ∩ b).card ≤ 1 :=
    Frame.linear h _ (CriticalCore.sub hc (mem_filter.mp ha).1)
      _ (CriticalCore.sub hc (mem_filter.mp hb).1) hne
  have ⟨hA,hdeg⟩ := outer_properties hprofile
  have ha := outer_lower hU hdeg hlin
  obtain ⟨T,hT,hTcard⟩ := exists_subset_card_eq (enough_good hh hA hlin)
  have ht (b : Block) (hb : b ∈ T) : b ∈ K ∧ b ∉ A ∧ (b ∩ low S).card ≤ 2 := by
    obtain ⟨hb,hc⟩ := mem_filter.mp (hT hb)
    exact ⟨(mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2,hc⟩
  have hT4 : T.card ≤ 4 := by rw [hTcard]; omega
  obtain ⟨f,hf,hfd⟩ := good_matching hh hU hA ha hlin hT4 ht
  let B := K \ T
  have hTsub : T ⊆ K := fun b hb => (ht b hb).1
  have hb12 : B.card = 12 := by
    rw [card_sdiff_of_subset hTsub,hTcard]
    change K.card - (K.card - 12) = 12
    change 12 ≤ K.card at hmin
    omega
  have hcard : Fintype.card (↥B) ≤ Fintype.card (Fin 12) := by simp [hb12]
  let emb := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let rep (b : Block) := if hb : b ∈ T then f ⟨b,hb⟩ else b
  have hrep (b : Block) (hb : b ∈ K) : rep b ∈ B := by
    by_cases hbT : b ∈ T
    · have hfA := (hfd ⟨b,hbT⟩).1
      simp only [rep,dif_pos hbT]
      exact mem_sdiff.mpr ⟨(mem_filter.mp hfA).1,fun hb => (ht _ hb).2.1 hfA⟩
    · simp only [rep,dif_neg hbT]
      exact mem_sdiff.mpr ⟨hb,hbT⟩
  let c (b : Block) := if hb : b ∈ K then emb ⟨rep b,hrep b hb⟩ else 0
  have hsame {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (he : c a = c b) : rep a = rep b := by
    simpa only [c,dif_pos ha,dif_pos hb,emb.injective.eq_iff,Subtype.mk.injEq] using he
  have hout (i : Fin 12) : ((fiber K c i) \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,haT⟩ := mem_sdiff.mp ha
    obtain ⟨hb,hbT⟩ := mem_sdiff.mp hb
    obtain ⟨ha,hai⟩ := mem_filter.mp ha
    obtain ⟨hb,hbi⟩ := mem_filter.mp hb
    simpa only [rep,dif_neg haT,dif_neg hbT] using hsame ha hb (hai.trans hbi.symm)
  have hin (i : Fin 12) : ((fiber K c i) ∩ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,haT⟩ := mem_inter.mp ha
    obtain ⟨hb,hbT⟩ := mem_inter.mp hb
    obtain ⟨ha,hai⟩ := mem_filter.mp ha
    obtain ⟨hb,hbi⟩ := mem_filter.mp hb
    have he := hsame ha hb (hai.trans hbi.symm)
    simp only [rep,dif_pos haT,dif_pos hbT] at he
    exact congrArg Subtype.val (hf he)
  let D := T.image c
  refine ⟨c,D,?_,card_image_le.trans_eq hTcard,?_,?_,?_⟩
  · intro a ha b hb hne hhit he
    have hr := hsame ha hb he
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
    · simp only [rep,dif_pos haT,dif_pos hbT] at hr
      exact hne (congrArg Subtype.val (hf hr))
    · simp only [rep,dif_pos haT,dif_neg hbT] at hr
      exact (disjoint_left.mp (hfd ⟨a,haT⟩).2 (hr.symm ▸ (mem_inter.mp hhit.choose_spec).2)
        (mem_inter.mp hhit.choose_spec).1)
    · simp only [rep,dif_neg haT,dif_pos hbT] at hr
      exact (disjoint_left.mp (hfd ⟨b,hbT⟩).2 (hr ▸ (mem_inter.mp hhit.choose_spec).1)
        (mem_inter.mp hhit.choose_spec).2)
    · simp only [rep,dif_neg haT,dif_neg hbT] at hr
      exact hne hr
  · intro i
    have hs := card_sdiff_add_card_eq_card (s := (fiber K c i) ∩ T)
      (t := fiber K c i) inter_subset_left
    rw [show fiber K c i \ (fiber K c i ∩ T) = fiber K c i \ T by ext b; simp] at hs
    have := hout i
    have := hin i
    change (fiber K c i).card ≤ 2
    omega
  · intro i hi
    apply (card_le_card (show fiber K c i ⊆ fiber K c i \ T from ?_)).trans (hout i)
    intro b hb
    exact mem_sdiff.mpr ⟨hb,fun hbT => hi (mem_image.mpr ⟨b,hbT,(mem_filter.mp hb).2⟩)⟩
  · intro i
    apply (card_le_card (show ((fiber K c i).filter fun b => (b ∩ lowSeven S).Nonempty)
      ⊆ fiber K c i \ T from ?_)).trans (hout i)
    intro b hb
    obtain ⟨hb,hi⟩ := mem_filter.mp hb
    exact mem_sdiff.mpr ⟨hb,fun hbT => (ht b hbT).2.1 (mem_filter.mpr ⟨(mem_filter.mp hb).1,hi⟩)⟩

private def balance (n : ℕ) : ℕ :=
  (n / 2) * (n / 2 - 1) + ((n + 1) / 2) * ((n + 1) / 2 - 1)

private lemma balance_bound_fin : ∀ (x y : Fin 5) (n : Fin 10),
    n.val ≤ x.val + y.val →
    balance n.val ≤ x.val * (x.val - 1) + y.val * (y.val - 1) := by decide

private lemma balance_bound {x y n : ℕ} (hx : x ≤ 4) (hy : y ≤ 4) (hn : n ≤ x + y) :
    balance n ≤ x * (x - 1) + y * (y - 1) :=
  balance_bound_fin ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨n,by omega⟩ hn

private lemma early_arith (a b s d k t : ℕ)
    (ha : a ≤ 9) (hb : b ≤ 5) (hd : 8 ≤ d ∧ d ≤ 10)
    (hs : s ≤ 13 - d) (hda : s + a ≤ d) (hbad : 12 < s + a + b)
    (ht : (t = 0 ∧ k ≤ 4) ∨
      (t = 1 ∧ ((d = 9 ∧ k ≤ 3) ∨ (d = 10 ∧ k ≤ 2))))
    (hlarge : 4 + t < a → b ≤ k)
    (hq : let n := a - t
      b * balance n + (b - k) * (n * (n-1) - balance n) ≤ a * (a-1)) : False := by
  dsimp only at hq
  rcases ht with ⟨rfl,hk⟩ | ⟨rfl,⟨rfl,hk⟩ | ⟨rfl,hk⟩⟩ <;>
    interval_cases a <;> norm_num [balance] at hq hlarge <;> omega

private lemma early_hall {K P : Space} {c : Block → Fin 12} {W B D : Block}
    {s d k t : ℕ} (ha : W.card ≤ 9) (hb : B.card ≤ 5)
    (hd : 8 ≤ d ∧ d ≤ 10) (hs : s ≤ 13 - d) (hda : s + W.card ≤ d)
    (hbad : 12 < s + W.card + B.card)
    (ht : (t = 0 ∧ k ≤ 4) ∨
      (t = 1 ∧ ((d = 9 ∧ k ≤ 3) ∨ (d = 10 ∧ k ≤ 2))))
    (hD : D.card ≤ k)
    (hsize : ∀ b ∈ K, b.card ≤ 4)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (htwo : ∀ i, (fiber K c i).card ≤ 2)
    (hone : ∀ i ∉ D, (fiber K c i).card ≤ 1)
    (hPH : ∀ i ∈ B, hits (fiber P c i) W ≤ t)
    (hcolor : ∀ w ∈ W, ∀ i ∈ B, ∃ b ∈ K ∪ P, c b = i ∧ w ∈ b) : False := by
  let n := W.card - t
  let l := balance n
  let u := n * (n - 1)
  let N := K.filter fun b => c b ∈ B
  have hl : l ≤ u := by
    have hn : n ≤ 9 := by dsimp [n]; omega
    change balance n ≤ n*(n-1)
    interval_cases n <;> decide
  have hlocal (i : Fin 12) (hi : i ∈ B) :
      l ≤ pairs (fiber K c i) W ∧
      (i ∉ D → W.card ≤ 4 + t ∧ u ≤ pairs (fiber K c i) W) := by
    let F := fiber K c i
    have hsub : W ⊆ (F.biUnion fun b => b ∩ W) ∪ ((fiber P c i).biUnion fun b => b ∩ W) := by
      intro w hw
      obtain ⟨e,he,hci,hwe⟩ := hcolor w hw i hi
      rcases mem_union.mp he with he | he
      · exact mem_union_left _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hci⟩,mem_inter.mpr ⟨hwe,hw⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hci⟩,mem_inter.mpr ⟨hwe,hw⟩⟩)
    have hhit : W.card ≤ hits F W + t := by
      have h₀ := (card_le_card hsub).trans (card_union_le _ _)
      have h₁ : (F.biUnion fun b => b ∩ W).card ≤ hits F W := card_biUnion_le
      have h₂ : ((fiber P c i).biUnion fun b => b ∩ W).card ≤ t :=
        card_biUnion_le.trans (hPH i hi)
      omega
    have hg (b : Block) (hb : b ∈ F) : (b ∩ W).card ≤ 4 :=
      (card_le_card inter_subset_left).trans (hsize b (mem_filter.mp hb).1)
    have hF : F.card ≤ 2 := htwo i
    rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h0 | h1 | h2
    · have hn : n = 0 := by
        rw [card_eq_zero.mp h0, hits,sum_empty] at hhit
        dsimp only [n]
        omega
      have h0' : l = 0 ∧ u = 0 := by simp [l,u,hn,balance]
      exact ⟨by omega,fun _ => ⟨by dsimp only [n] at hn; omega,by omega⟩⟩
    · obtain ⟨e,he⟩ := card_eq_one.mp h1
      have heF : e ∈ F := he.symm ▸ mem_singleton_self e
      have h4 := hg e heF
      rw [he,hits,sum_singleton] at hhit
      have hn : n ≤ (e ∩ W).card := by dsimp only [n]; omega
      have hu : u ≤ pairs F W := by
        rw [he,pairs,sum_singleton]
        exact Nat.mul_le_mul hn (Nat.sub_le_sub_right hn 1)
      exact ⟨hl.trans hu,fun _ => ⟨by omega,hu⟩⟩
    · obtain ⟨e,f,hef,he⟩ := card_eq_two.mp h2
      have h4e := hg e (he.symm ▸ mem_insert_self _ _)
      have h4f := hg f (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have hs : n ≤ (e ∩ W).card + (f ∩ W).card := by
        rw [he,hits,sum_insert (by simpa using hef),sum_singleton] at hhit
        dsimp only [n]
        omega
      refine ⟨?_,fun h => ?_⟩
      · change l ≤ pairs F W
        rw [he,pairs,sum_insert (by simpa using hef),sum_singleton]
        exact balance_bound h4e h4f hs
      · have hh : F.card ≤ 1 := hone i h
        omega
  have hlarge (h : 4 + t < W.card) : B.card ≤ k := by
    have hBD : B ⊆ D := fun i hi => by
      by_contra hid
      have := ((hlocal i hi).2 hid).1
      omega
    exact (card_le_card hBD).trans hD
  let C := B \ D
  let E := B ∩ D
  have hCE : C ∪ E = B := by
    ext i
    simp only [C,E,mem_union,mem_sdiff,mem_inter]
    tauto
  have hdis : Disjoint C E := disjoint_left.mpr fun i hi he => (mem_sdiff.mp hi).2 (mem_inter.mp he).2
  have hcard := card_union_of_disjoint hdis
  rw [hCE] at hcard
  have hE : E.card ≤ k := (card_le_card inter_subset_right).trans hD
  have hcost := Nat.mul_le_mul_left (u-l) (show B.card - k ≤ C.card by omega)
  have hsum : u*C.card + l*E.card ≤ pairs N W := by
    have hC : u*C.card ≤ ∑ i ∈ C, pairs (fiber K c i) W := by
      calc
        _ = ∑ _i ∈ C, u := by rw [sum_const,smul_eq_mul,mul_comm]
        _ ≤ _ := sum_le_sum fun i hi => ((hlocal i (mem_sdiff.mp hi).1).2 (mem_sdiff.mp hi).2).2
    have hE : l*E.card ≤ ∑ i ∈ E, pairs (fiber K c i) W := by
      calc
        _ = ∑ _i ∈ E, l := by rw [sum_const,smul_eq_mul,mul_comm]
        _ ≤ _ := sum_le_sum fun i hi => (hlocal i (mem_inter.mp hi).1).1
    have hz := Nat.add_le_add hC hE
    rw [← sum_union hdis,hCE] at hz
    exact hz.trans_eq (sum_fiberwise_eq_sum_filter _ _ _ _)
  have hrewrite : l * B.card + (u-l) * C.card = u * C.card + l * E.card := by
    rw [hcard,Nat.mul_add,add_right_comm,← add_mul,Nat.add_sub_of_le hl]
  have hlimit : pairs N W ≤ W.card * (W.card-1) :=
    sum_pairs_in_subset (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) W
  apply early_arith W.card B.card s d k t ha hb hd hs hda hbad ht hlarge
  change B.card*l + (B.card-k)*(u-l) ≤ W.card*(W.card-1)
  rw [mul_comm B.card, mul_comm (B.card-k)]
  exact ((Nat.add_le_add_left hcost _).trans_eq hrewrite).trans (hsum.trans hlimit)
set_option maxHeartbeats 2000000 in
private lemma extend_early {L S P : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {v : Fin 12} (hv : v ∈ highPoints S)
    (hP : P ⊆ E2 S) (hdis : Disjoint P (cross S v))
    {c : Block → Fin 12} (hp : IsProper (L3 S ∪ P) c)
    {D : Block} {k t : ℕ} (hDcard : D.card ≤ k)
    (ht : (t = 0 ∧ k ≤ 4) ∨
      (t = 1 ∧ ((deg S v = 9 ∧ k ≤ 3) ∨ (deg S v = 10 ∧ k ≤ 2))))
    (htwo : ∀ i, (fiber (L3 S) c i).card ≤ 2)
    (hone : ∀ i ∉ D, (fiber (L3 S) c i).card ≤ 1)
    (hcap : ∀ w ∈ neighbors S v \ highPoints S, deg (L3 S ∪ P) w ≤ 5)
    (hPH : ∀ W ⊆ neighbors S v \ highPoints S, ∀ i, hits (fiber P c i) W ≤ t) :
    ∃ c' : Block → Fin 12, IsProper ((L3 S ∪ P) ∪ cross S v) c' ∧
      ∀ b ∈ L3 S ∪ P, c' b = c b := by
  let K := L3 S
  let M := K ∪ P
  let N := neighbors S v \ highPoints S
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
  have hMX : Disjoint M (cross S v) :=
    disjoint_union_left.mpr ⟨hKX, hdis⟩
  have hPno (w : Fin 12) (hw : w ∈ N) : ({v,w} : Block) ∉ P :=
    fun hm => disjoint_left.mp hdis hm (cross_edge hw)
  have hMno (w : Fin 12) (hw : w ∈ N) : ({v,w} : Block) ∉ M :=
    fun hm => disjoint_left.mp hMX hm (cross_edge hw)
  have hpairScard : N.card = deg (cross S v) v := by
    refine card_bij (fun w _ => ({v,w} : Block)) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨cross_edge hw,mem_insert_self _ _⟩
    · intro w hw z _ he
      exact end_eq (pair_mem_of_neighbor (mem_sdiff.mp hw).1).1 he
    · intro b hb
      obtain ⟨w,hw,he⟩ := cross_repr hv (mem_filter.mp hb).1
      exact ⟨w,hw,he.symm⟩
  have hs2 : deg P v ≤ 2 := by
    have hH : ((highPoints S).erase v).card = 2 := by rw [card_erase_of_mem hv,hh]
    let J := (highPoints S).erase v
    have hre (b : Block) (hb : b ∈ inc P v) :
        ∃ w ∈ J, b = {v,w} := by
      obtain ⟨w,hw,rfl⟩ := inc_pair_repr (fun b hb => mem_filter.mpr ⟨hb,(mem_filter.mp (hP hb)).2⟩) hb
      have hbP := (mem_filter.mp hb).1
      have hwH : w ∈ highPoints S := by
        by_contra hwH
        exact hPno w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw, hP hbP⟩,hwH⟩) hbP
      exact ⟨w,mem_erase.mpr ⟨hw,hwH⟩,rfl⟩
    let f (b : Block) := if hb : b ∈ inc P v then (hre b hb).choose else v
    have hf (b : Block) (hb : b ∈ inc P v) :
        f b ∈ J ∧ b = {v,f b} := by
      simp only [f,dif_pos hb]
      exact (hre b hb).choose_spec
    have hd := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
      intro a ha b hb he
      exact (hf a (mem_coe.mp ha)).2.trans
        ((congrArg (fun w : Fin 12 => ({v,w} : Block)) he).trans
          (hf b (mem_coe.mp hb)).2.symm))
    exact hd.trans_eq hH
  have hsize : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (CriticalCore.sub hc hb)
  have hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb he => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) he
  have hdlim := deg_E2_add_two_L3_le_11 hsize hlin v
  have hlD := deg_eq_E2_add_L3 hsize v
  have hdeg := CriticalCore.degree_le hc v
  have hdeg8 := (mem_filter.mp hv).2
  have hs : deg M v ≤ 13 - deg S v := by
    change deg (K ∪ P) v ≤ _
    rw [inc_partition hKP]
    change deg (L3 S) v + deg P v ≤ _
    omega
  have hC : C.card + deg M v = 12 := by
    change (univ \ used M c v).card + deg M v = 12
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have hv' : (used M c v).card = deg M v := card_image_of_injOn (used_inj hp v)
    omega
  let avail := fun w : {w // w ∈ N} => C \ used M c w.1
  have hall : ∀ T : Finset {w // w ∈ N}, T.card ≤ (T.biUnion avail).card := by
    intro T
    by_contra hT
    let W := T.image Subtype.val
    let B := C \ T.biUnion avail
    have hW : W.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hsub (w : Fin 12) (hw : w ∈ W) : w ∈ N := by
      obtain ⟨r,_,rfl⟩ := mem_image.mp hw
      exact r.2
    have htC : T.biUnion avail ⊆ C := by
      intro i hi
      obtain ⟨w,_,hwi⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hwi).1
    have hB : B.card + (T.biUnion avail).card = C.card := by
      rw [card_sdiff_of_subset htC]
      have := card_le_card htC
      omega
    have hhits : ∀ w ∈ W, ∀ i ∈ B, i ∈ used M c w := by
      intro w hw i hi
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
      obtain ⟨hiC,hiT⟩ := mem_sdiff.mp hi
      by_contra hni
      exact hiT (mem_biUnion.mpr ⟨r,hr,mem_sdiff.mpr ⟨hiC,hni⟩⟩)
    have hB5 : B.card ≤ 5 := by
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
      exact (card_le_card (hhits w hw)).trans (card_image_le.trans (hcap w (hsub w hw)))
    have hW9 : W.card ≤ 9 := by
      have h := card_le_card (show W ⊆ low S from fun w hw => low_mem.mpr (mem_sdiff.mp (hsub w hw)).2)
      rwa [low_card hh] at h
    have hds := degree_mono (union_subset hM hX) v
    rw [inc_partition hMX] at hds
    apply early_hall (K := K) (P := P) (c := c) (W := W) (B := B) (D := D)
      (s := deg M v) (d := deg S v) hW9 hB5 ⟨hdeg8,hdeg⟩ hs
      (by have := card_le_card hsub; omega) (by omega) ht hDcard
    · exact fun b hb => Frame.size_le h b (CriticalCore.sub hc (mem_filter.mp hb).1)
    · exact fun a ha b hb he => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 he
    · exact htwo
    · exact hone
    · exact fun i _ => hPH W hsub i
    · intro w hw i hi
      obtain ⟨b,hb,hc⟩ := mem_image.mp (hhits w hw i hi)
      exact ⟨b,(mem_filter.mp hb).1,hc,(mem_filter.mp hb).2⟩
  obtain ⟨f,hfinj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hall
  let c' (b : Block) : Fin 12 := if he : ∃ w : {w // w ∈ N}, ({v,w.1} : Block) = b then f he.choose else c b
  have hOld (b : Block) (hb : b ∈ M) : c' b = c b := by
    apply dif_neg
    rintro ⟨w,rfl⟩
    exact hMno w w.2 hb
  have hNew (w : {w // w ∈ N}) : c' {v,w.1} = f w := by
    have he : ∃ z : {w // w ∈ N}, ({v,z.1} : Block) = {v,w.1} := ⟨w,rfl⟩
    have heq := end_eq (pair_mem_of_neighbor (mem_sdiff.mp he.choose.2).1).1 he.choose_spec
    dsimp only [c']
    rw [dif_pos he, Subtype.ext heq]
  have hr (b : Block) (hb : b ∈ cross S v) :
      ∃ w : {w // w ∈ N}, b = {v,w.1} := by
    obtain ⟨w,hw,hr⟩ := cross_repr hv hb
    exact ⟨⟨w,hw⟩,hr⟩
  have hmix (a : Block) (ha : a ∈ M) (w : {w // w ∈ N})
      (hi : (a ∩ ({v,w.1} : Block)).Nonempty) : c a ≠ f w := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxb with rfl | h
    · exact free_spec (mem_sdiff.mp (hf w)).1 ha hxa
    · obtain rfl := mem_singleton.mp h
      intro he
      exact (mem_sdiff.mp (hf w)).2 (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hxa⟩,he⟩)
  refine ⟨c',?_,hOld⟩
  intro a ha b hb hne hi
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · rw [hOld a ha,hOld b hb]
    exact hp a ha b hb hne hi
  · obtain ⟨w,rfl⟩ := hr b hb
    rw [hOld a ha,hNew w]
    exact hmix a ha w hi
  · obtain ⟨w,rfl⟩ := hr a ha
    rw [hNew w,hOld b hb]
    exact (hmix b hb w (by rwa [inter_comm])).symm
  · obtain ⟨w,rfl⟩ := hr a ha
    obtain ⟨z,rfl⟩ := hr b hb
    rw [hNew w,hNew z]
    exact fun h => hne (congrArg (fun w : {w // w ∈ N} => ({v,w.1} : Block)) (hfinj h))




private def collected (S : Space) (T : Block) : Space :=
  inner S ∪ T.biUnion (cross S)

private lemma collected_sub (S : Space) (T : Block) : collected S T ⊆ E2 S :=
  union_subset (filter_subset _ _) (biUnion_subset.mpr fun _ _ => cross_sub)

private lemma collected_disjoint {S : Space} {T : Block} {v : Fin 12}
    (hT : T ⊆ highPoints S) (hv : v ∈ highPoints S) (hvn : v ∉ T) :
    Disjoint (collected S T) (cross S v) := by
  rw [collected,disjoint_union_left]
  refine ⟨cross_inner_disjoint,?_⟩
  rw [disjoint_left]
  intro b hb hbx
  obtain ⟨w,hw,hbw⟩ := mem_biUnion.mp hb
  exact disjoint_left.mp (cross_disjoint (hT hw) hv (fun he => hvn (he ▸ hw))) hbw hbx

private lemma collected_insert {S : Space} {T : Block} {v : Fin 12} :
    collected S (insert v T) = collected S T ∪ cross S v := by
  simp [collected,biUnion_insert,union_assoc,union_comm,union_left_comm]

private lemma collected_repr {S : Space} {T : Block} {w : Fin 12} {b : Block}
    (hT : T ⊆ highPoints S) (hw : w ∈ low S) (hb : b ∈ collected S T) (hwb : w ∈ b) :
    ∃ x ∈ T, b = {x,w} := by
  rcases mem_union.mp hb with hb | hb
  · exact ((low_mem.mp hw) ((mem_filter.mp hb).2 hwb)).elim
  · obtain ⟨x,hx,hbx⟩ := mem_biUnion.mp hb
    obtain ⟨z,_,rfl⟩ := cross_repr (hT hx) hbx
    rcases mem_insert.mp hwb with eq | eq
    · exact ((low_mem.mp hw) (eq.symm ▸ hT hx)).elim
    · exact ⟨x,hx,congrArg (fun z => ({x,z} : Block)) (mem_singleton.mp eq).symm⟩

private lemma collected_deg {S : Space} {T : Block} {w : Fin 12}
    (hT : T ⊆ highPoints S) (hw : w ∈ low S) : deg (collected S T) w ≤ T.card := by
  let P := collected S T
  have hr (b : Block) (hb : b ∈ inc P w) := collected_repr hT hw (mem_filter.mp hb).1 (mem_filter.mp hb).2
  let f (b : Block) := if hb : b ∈ inc P w then (hr b hb).choose else w
  have hf (b : Block) (hb : b ∈ inc P w) : f b ∈ T ∧ b = {f b,w} := by
    simpa only [f,dif_pos hb] using (hr b hb).choose_spec
  apply card_le_card_of_injOn f (fun b hb => (hf b hb).1)
  intro a ha b hb he
  rw [(hf a (mem_coe.mp ha)).2,(hf b (mem_coe.mp hb)).2,he]

private lemma collected_hits {L S : Space} (hc : CriticalCore L S) {T W : Block} {c : Block → Fin 12}
    (hT : T ⊆ highPoints S) (hW : W ⊆ low S)
    (hp : IsProper (L3 S ∪ collected S T) c) (i : Fin 12) :
    hits (fiber (collected S T) c i) W ≤ T.card := by
  let P := collected S T
  let F := (fiber P c i).filter fun b => (b ∩ W).Nonempty
  have hr (b : Block) (hb : b ∈ F) : ∃ x ∈ T, x ∈ b := by
    obtain ⟨hbf,w,hw⟩ := mem_filter.mp hb
    obtain ⟨x,hx,rfl⟩ := collected_repr hT (hW (mem_inter.mp hw).2) (mem_filter.mp hbf).1 (mem_inter.mp hw).1
    exact ⟨x,hx,mem_insert_self _ _⟩
  let f (b : Block) := if hb : b ∈ F then (hr b hb).choose else 0
  have hf (b : Block) (hb : b ∈ F) : f b ∈ T ∧ f b ∈ b := by
    simpa only [f,dif_pos hb] using (hr b hb).choose_spec
  have hF : F.card ≤ T.card := by
    apply card_le_card_of_injOn f (fun b hb => (hf b hb).1)
    intro a ha b hb he
    by_contra hne
    obtain ⟨haP,hca⟩ := mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1
    obtain ⟨hbP,hcb⟩ := mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1
    exact hp a (mem_union_right _ haP) b (mem_union_right _ hbP) hne
      ⟨f a,mem_inter.mpr ⟨(hf a (mem_coe.mp ha)).2,he.symm ▸ (hf b (mem_coe.mp hb)).2⟩⟩
      (hca.trans hcb.symm)
  have hz : hits F W = hits (fiber P c i) W := by
    apply sum_filter_of_ne
    intro b _ hb
    exact card_pos.mp (Nat.pos_of_ne_zero hb)
  rw [← hz]
  apply le_trans _ hF
  have hcard (b : Block) (hb : b ∈ F) : (b ∩ W).card ≤ 1 := by
    have hbP := (mem_filter.mp (mem_filter.mp hb).1).1
    have hE := collected_sub S T hbP
    exact cover_pair_inter (disjoint_left.mpr fun _ hH hW' => (low_mem.mp (hW hW')) hH)
      (mem_filter.mp hE).2 (CriticalCore.vertex_cover hc b hE)
  unfold hits
  exact (sum_le_sum hcard).trans_eq (by simp)

private lemma collected_cap {S : Space}
    {T : Block} {v : Fin 12} (hT : T ⊆ highPoints S) (hv : v ∈ highPoints S) (hvn : v ∉ T)
    (ht : T.card ≤ 1) (hdeg : ∀ w ∈ lowSeven S, deg (L3 S) w = 4)
    (w : Fin 12) (hw : w ∈ neighbors S v \ highPoints S) :
    deg (L3 S ∪ collected S T) w ≤ 5 := by
  let K := L3 S
  let P := collected S T
  let M := K ∪ P
  have hK : K ⊆ S := filter_subset _ _
  have hP : P ⊆ E2 S := collected_sub S T
  have hM : M ⊆ S := union_subset hK (hP.trans (filter_subset _ _))
  have hwlow := low_mem.mpr (mem_sdiff.mp hw).2
  by_cases hwU : w ∈ lowSeven S
  · have hd : Disjoint K P := by
      apply disjoint_left.mpr
      intro b hb hb'
      have := (mem_filter.mp hb).2
      have := (mem_filter.mp (hP hb')).2
      omega
    change deg (K ∪ P) w ≤ 5
    rw [inc_partition hd]
    have he : deg K w = 4 := hdeg w hwU
    have hp : deg P w ≤ T.card := collected_deg hT hwlow
    omega
  · have hw6 : deg S w ≤ 6 := by
      have hn : deg S w ≠ 7 := fun he => hwU (mem_filter.mpr ⟨mem_univ _,he⟩)
      have ht : ¬ 8 ≤ deg S w := fun he =>
        (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
      omega
    let e : Block := {v,w}
    have heX : e ∈ cross S v := cross_edge hw
    have heS : e ∈ S := (mem_filter.mp (cross_sub heX)).1
    have heM : e ∉ M := by
      intro hm
      rcases mem_union.mp hm with hm | hm
      · have := (mem_filter.mp hm).2
        have := (mem_filter.mp (cross_sub heX)).2
        omega
      · exact disjoint_left.mp (collected_disjoint hT hv hvn) hm heX
    have hi : inc (insert e M) w = insert e (inc M w) := by
      rw [inc,filter_insert]
      simp [e,inc]
    have hd : deg (insert e M) w ≤ deg S w := degree_mono (insert_subset heS hM) w
    change (inc (insert e M) w).card ≤ deg S w at hd
    have hno : e ∉ inc M w := fun h => heM (mem_filter.mp h).1
    rw [hi,card_insert_of_notMem hno] at hd
    change deg M w ≤ 5
    change deg M w + 1 ≤ deg S w at hd
    omega

private lemma degree_pair_size {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {v x y : Fin 12} (hH3 : (highPoints S).card = 3) (hH : highPoints S = {v,x,y})
    (hvx : v ≠ x) (hvy : v ≠ y) (hne : x ≠ y)
    (hv : deg S v = 8) (hxy : deg S y ≤ deg S x) (hd : 9 ≤ deg S y) :
    (deg S y = 9 ∧ (L3 S).card - 12 ≤ 3) ∨
      (deg S y = 10 ∧ (L3 S).card - 12 ≤ 2) := by
  have hlow := CriticalCore.high_degree_sum_pairs hc
  rw [hH3,hH] at hlow
  have hvn : v ∉ ({x,y} : Block) := by
    simp [hvx,hvy]
  rw [sum_insert hvn,sum_insert (by simpa using hne),sum_singleton] at hlow
  have hvl := CriticalCore.two_degree_lower hc v
  have hxl := CriticalCore.two_degree_lower hc x
  have hyl := CriticalCore.two_degree_lower hc y
  have hdy := CriticalCore.degree_le hc y
  have hsize := CriticalCore.sub hc
  have hE : (E2 S).card ≤ (E2 L).card := card_le_card (filter_subset_filter _ hsize)
  have hK : (L3 S).card ≤ (L3 L).card := card_le_card (filter_subset_filter _ hsize)
  have ⟨hp,hp',_⟩ := counts h
  obtain ⟨q,hq,hq4⟩ := Frame.has_four h
  have hq1 : 1 ≤ (quads L).card := card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hq4⟩⟩
  change L.card + 2 * (L3 L).card + 3 * (quads L).card = 66 at hp'
  omega

private lemma fiber_eq_of_agree {K : Space} {c g : Block → Fin 12}
    (he : ∀ b ∈ K, g b = c b) (i : Fin 12) : fiber K g i = fiber K c i := by
  ext b
  simp only [fiber,mem_filter]
  exact ⟨fun ⟨hb,hbi⟩ => ⟨hb,(he b hb).symm.trans hbi⟩,
    fun ⟨hb,hbi⟩ => ⟨hb,(he b hb).trans hbi⟩⟩

private lemma collected_full {L S : Space} (h : Frame L) (hc : CriticalCore L S) :
    L3 S ∪ collected S (highPoints S) = S := by
  apply Subset.antisymm
  · exact union_subset (filter_subset _ _) ((collected_sub _ _).trans (filter_subset _ _))
  · intro b hb
    by_cases h3 : 3 ≤ b.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h3⟩)
    have hb2 : b ∈ E2 S := mem_filter.mpr ⟨hb,by have := Frame.size h b (CriticalCore.sub hc hb); omega⟩
    apply mem_union_right
    by_cases hbH : b ⊆ highPoints S
    · exact mem_union_left _ (mem_filter.mpr ⟨hb2,hbH⟩)
    · obtain ⟨v,hv,hvb⟩ := CriticalCore.vertex_cover hc b hb2
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_filter.mpr ⟨hb2,hvb⟩,hbH⟩⟩)

private theorem close {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (hmin : 12 ≤ (L3 S).card) (hmax : (L3 S).card ≤ 16)
    (v : Fin 12) (hv8 : deg S v = 8) (hU : 3 ≤ (lowSeven S).card)
    (hN : ∀ v : Fin 12, deg S v = 8 → neighbors S v \ highPoints S = lowSeven S)
    (hprofile : ∀ w ∈ lowSeven S, deg (L3 S) w = 4 ∧
      ∀ b ∈ inc (L3 S) w, b.card = 3 ∧ Disjoint b (highPoints S)) : False := by
  obtain ⟨c,D,hcK,hD,htwo,hone,hsolo⟩ := pack_large h hc hh hU hprofile hmin hmax
  let k := (L3 S).card - 12
  have hk : k ≤ 4 := by dsimp only [k]; omega
  have hv : v ∈ highPoints S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have h2 : ((highPoints S).erase v).card = 2 := by rw [card_erase_of_mem hv,hh]
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp h2
  have ha := mem_erase.mp (hpair.symm ▸ mem_insert_self a {b})
  have hb := mem_erase.mp (hpair.symm ▸ mem_insert_of_mem (mem_singleton_self b))
  have hHab : highPoints S = {v,a,b} := by rw [← hpair,insert_erase hv]
  obtain ⟨g₀,hg₀,hg₀c⟩ := color_inner h hc hh hcK
  have gstart : IsProper (L3 S ∪ collected S ∅) g₀ := by simpa [collected] using hg₀
  have add₈ {g : Block → Fin 12} {T : Block} {z : Fin 12} (hz : z ∈ highPoints S)
      (hzT : z ∉ T) (hT : T ⊆ highPoints S) (hz8 : deg S z = 8)
      (hg : IsProper (L3 S ∪ collected S T) g) (he : ∀ b ∈ L3 S, g b = c b) :
      ∃ g' : Block → Fin 12, IsProper (L3 S ∪ collected S (insert z T)) g' ∧
        ∀ b ∈ L3 S, g' b = c b := by
    have hsolo' (i : Fin 12) : ((fiber (L3 S) g i).filter
        fun b => (b ∩ (neighbors S z \ highPoints S)).Nonempty).card ≤ 1 := by
      rw [hN z hz8,fiber_eq_of_agree he]
      exact hsolo i
    obtain ⟨g',hg',he'⟩ := extend h hc hh hz (collected_sub S T)
      (collected_disjoint hT hz hzT) hg hsolo'
    refine ⟨g',?_,fun b hb => (he' b (mem_union_left _ hb)).trans (he b hb)⟩
    rwa [collected_insert, ← union_assoc]
  have addEarly {g : Block → Fin 12} {T : Block} {z : Fin 12} (hz : z ∈ highPoints S)
      (hzT : z ∉ T) (hT : T ⊆ highPoints S) (ht : T.card ≤ 1)
      (hphase : (T.card = 0 ∧ k ≤ 4) ∨ (T.card = 1 ∧
        ((deg S z = 9 ∧ k ≤ 3) ∨ (deg S z = 10 ∧ k ≤ 2))))
      (hg : IsProper (L3 S ∪ collected S T) g) (he : ∀ b ∈ L3 S, g b = c b) :
      ∃ g' : Block → Fin 12, IsProper (L3 S ∪ collected S (insert z T)) g' ∧
        ∀ b ∈ L3 S, g' b = c b := by
    have hcap := collected_cap hT hz hzT ht (fun w hw => (hprofile w hw).1)
    have hhit (W : Block) (hW : W ⊆ neighbors S z \ highPoints S) (i : Fin 12) :
        hits (fiber (collected S T) g i) W ≤ T.card :=
      collected_hits hc hT (fun w hw => low_mem.mpr (mem_sdiff.mp (hW hw)).2) hg i
    obtain ⟨g',hg',he'⟩ := extend_early h hc hh hz (collected_sub S T)
      (collected_disjoint hT hz hzT) hg (show D.card ≤ k from hD) hphase
      (fun i => by rw [fiber_eq_of_agree he]; exact htwo i)
      (fun i hi => by rw [fiber_eq_of_agree he]; exact hone i hi) hcap hhit
    refine ⟨g',?_,fun b hb => (he' b (mem_union_left _ hb)).trans (he b hb)⟩
    rwa [collected_insert, ← union_assoc]
  have ordered (x y : Fin 12) (hx : x ∈ highPoints S) (hy : y ∈ highPoints S)
      (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
      (hH : highPoints S = {v,x,y}) (hord : deg S y ≤ deg S x) : False := by
    obtain ⟨g₁,hg₁,he₁⟩ := addEarly (T := ∅) hx (notMem_empty x) (empty_subset _)
      (by simp) (Or.inl ⟨rfl,hk⟩) gstart hg₀c
    have hg₁' : IsProper (L3 S ∪ collected S {x}) g₁ := hg₁
    have hyx : y ∉ ({x} : Block) := fun he => hxy (mem_singleton.mp he).symm
    have hxsub : ({x} : Block) ⊆ highPoints S := singleton_subset_iff.mpr hx
    have hnext : ∃ g₂ : Block → Fin 12, IsProper (L3 S ∪ collected S {x,y}) g₂ ∧
        ∀ b ∈ L3 S, g₂ b = c b := by
      by_cases hy8 : deg S y = 8
      · simpa only [pair_comm y x] using add₈ hy hyx hxsub hy8 hg₁' he₁
      · have hy9 : 9 ≤ deg S y := by have := (mem_filter.mp hy).2; omega
        have hk' := degree_pair_size h hc hh hH hvx hvy hxy hv8 hord hy9
        simpa only [pair_comm y x] using addEarly hy hyx hxsub (by simp)
          (Or.inr ⟨card_singleton x,hk'⟩) hg₁' he₁
    obtain ⟨g₂,hg₂,he₂⟩ := hnext
    have hvn : v ∉ ({x,y} : Block) := by simp [hvx,hvy]
    have hxysub : ({x,y} : Block) ⊆ highPoints S := insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨g₃,hg₃,_⟩ := add₈ hv hvn hxysub hv8 hg₂ he₂
    rw [← hH,collected_full h hc] at hg₃
    exact CriticalCore.uncolorable hc ⟨g₃,hg₃⟩
  rcases le_total (deg S b) (deg S a) with hba | hab'
  · exact ordered a b ha.2 hb.2 ha.1.symm hb.1.symm hab hHab hba
  · have hHba : highPoints S = {v,b,a} := by rw [hHab,pair_comm a b]
    exact ordered b a hb.2 ha.2 hb.1.symm ha.1.symm hab.symm hHba hab'

end E19LowSeven

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro L S h hc _ hh _ hlo hhi _ _ hv hU hN hprofile
  obtain ⟨v,hv⟩ := hv
  exact E19LowSeven.close h hc hh (by omega) hhi v hv hU hN
    (fun w hw => ⟨(hprofile w hw).2.2.1,(hprofile w hw).2.2.2⟩)
