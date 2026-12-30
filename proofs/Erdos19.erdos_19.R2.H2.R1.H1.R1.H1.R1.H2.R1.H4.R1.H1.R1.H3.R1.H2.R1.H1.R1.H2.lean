import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! The full-volume degree-eight case with a three-point cover. -/

/-! Parity bounds for the color classes of a deleted tight pair. -/

open private Block Space Frame CriticalCore deg inc volume IsProper Colorable
  Frame.size Frame.linear Frame.cover Frame.size_le Frame.card_le
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable
  CriticalCore.volume_le counts Frame.has_four L3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private IsLinSpace IsLinSpace.mk unique_block_of_pair kempe_color_hits_partner_12
  sum_inc_card_sub_one_eq_11
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private used free card_used free_spec
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

namespace E19TightEightSix

open Finset
open scoped Classical

private def fiber (M : Space) (c : Block → Fin 12) (i : Fin 12) : Space :=
  M.filter fun b => c b = i

private def mass (M : Space) (c : Block → Fin 12) (i : Fin 12) : ℕ :=
  ∑ b ∈ fiber M c i, b.card

private def tripleCount (M : Space) : ℕ := (M.filter fun b => b.card = 3).card

private lemma hit_mass {L M : Space} (hL : IsLinSpace L) (hML : M ⊆ L)
    {c : Block → Fin 12} (hc : IsProper M c) {x y : Fin 12} (hxy : x ≠ y)
    (heL : ({x,y} : Block) ∈ L) (he : ({x,y} : Block) ∉ M)
    (hn : ¬ Colorable (insert ({x,y} : Block) M))
    (huy : used M c y ⊆ free M c x)
    (hux : used M c x ⊆ free M c y)
    {i : Fin 12} (hi : i ∈ used M c y) :
    deg M x + 1 ≤ mass M c i := by
  let V := (fiber M c i).biUnion id
  have hVC : V.card = mass M c i := by
    apply card_biUnion
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro z hza hzb
    obtain ⟨ha, hia⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hb, hib⟩ := mem_filter.mp (mem_coe.mp hb)
    exact hc a ha b hb hab ⟨z, mem_inter.mpr ⟨hza, hzb⟩⟩ (hia.trans hib.symm)
  have hyV : y ∈ V := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, rfl⟩, (mem_filter.mp hb).2⟩
  have hpick : ∀ j ∈ used M c x, ∃ z ∈ V.erase y, ∃ X ∈ M,
      c X = j ∧ x ∈ X ∧ z ∈ X.erase x := by
    intro j hj
    obtain ⟨_, X, hXM, hcX, hxX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
      kempe_color_hits_partner_12 hxy he hn hc
        (fun _ => free_spec (huy hi)) (fun _ => free_spec (hux hj))
    have hzy : z ≠ y := by
      intro heq
      have hXeq := unique_block_of_pair hL hxy (hML hXM) heL hxX
        (heq ▸ mem_of_mem_erase hzX) (mem_insert_self x {y})
        (mem_insert_of_mem (mem_singleton_self y))
      exact he (hXeq ▸ hXM)
    exact ⟨z, mem_erase.mpr ⟨hzy, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩⟩,
      X, hXM, hcX, hxX, hzX⟩
  choose z hzV hzX using hpick
  let f : Fin 12 → Fin 12 := fun j => if h : j ∈ used M c x then z j h else x
  have hs : ∀ j ∈ used M c x, f j ∈ V.erase y := by
    intro j hj
    simpa only [f, dif_pos hj] using hzV j hj
  have hinj : Set.InjOn f (used M c x : Set (Fin 12)) := by
    intro j hj k hk heq
    have hj' := mem_coe.mp hj
    have hk' := mem_coe.mp hk
    dsimp only [f] at heq
    rw [dif_pos hj', dif_pos hk'] at heq
    obtain ⟨X, hXM, hcX, hxX, hxz⟩ := hzX j hj'
    obtain ⟨Y, hYM, hcY, hxY, hyz⟩ := hzX k hk'
    have hXZ : X = Y := unique_block_of_pair hL (mem_erase.mp hxz).1.symm
      (hML hXM) (hML hYM) hxX (mem_of_mem_erase hxz) hxY
      (heq.symm ▸ mem_of_mem_erase hyz)
    exact hcX.symm.trans ((congrArg c hXZ).trans hcY)
  have hcard : (used M c x).card ≤ (V.erase y).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_subset_iff.mpr hs)
  rw [card_used hc, card_erase_of_mem hyV, hVC] at hcard
  have hpos : 0 < V.card := card_pos.mpr ⟨y, hyV⟩
  omega

private lemma mass_parity {L M : Space} (h : Frame L) (hML : M ⊆ L)
    (c : Block → Fin 12) (i : Fin 12) :
    mass M c i % 2 = tripleCount (fiber M c i) % 2 := by
  have hb (b : Block) (hb : b ∈ fiber M c i) :
      b.card % 2 = (if b.card = 3 then 1 else 0) % 2 := by
    have hbL := hML (mem_filter.mp hb).1
    have := Frame.size h b hbL
    have := Frame.size_le h b hbL
    interval_cases b.card <;> decide
  unfold mass tripleCount
  rw [card_filter]
  rw [Finset.sum_nat_mod _ 2 (fun b : Block => b.card),
    Finset.sum_nat_mod _ 2 (fun b : Block => if b.card = 3 then 1 else 0)]
  exact congrArg (· % 2) (sum_congr rfl hb)

private lemma sum_fiber_cards (P : Space) (c : Block → Fin 12) :
    (∑ i : Fin 12, (fiber P c i).card) = P.card := by
  have h := sum_fiberwise_of_maps_to (s := P) (t := (univ : Block)) (g := c)
    (f := fun _ => (1 : ℕ)) (fun _ _ => mem_univ _)
  simpa [fiber] using h

set_option maxHeartbeats 1000000 in
theorem tight_triple_bound {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hxy : x ≠ y) (he : ({x,y} : Block) ∈ S)
    (hx : deg S x = 8) (hy : deg S y = 6) :
    2 * (S.filter fun b => b.card = 3 ∧ (x ∈ b ∨ y ∈ b)).card ≤ tripleCount S + 1 := by
  let e : Block := {x,y}
  let M := S.erase e
  have heL : e ∈ L := CriticalCore.sub hc he
  have hML : M ⊆ L := (erase_subset _ _).trans (CriticalCore.sub hc)
  have heM : e ∉ M := notMem_erase _ _
  have hn : ¬ Colorable (insert e M) := by
    rw [show insert e M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc e he
  let A := used M c x
  let B := used M c y
  have hdeg (z : Fin 12) (hz : z ∈ e) : deg M z + 1 = deg S z := by
    have heq : inc M z = (inc S z).erase e := by
      ext b
      simp only [M, inc, mem_erase, mem_filter]
      tauto
    change (inc M z).card + 1 = (inc S z).card
    rw [heq]
    exact card_erase_add_one (mem_filter.mpr ⟨he, hz⟩)
  have hdx := hdeg x (mem_insert_self x {y})
  have hdy := hdeg y (mem_insert_of_mem (mem_singleton_self y))
  have hdx' : deg M x = 7 := by omega
  have hdy' : deg M y = 5 := by omega
  have hA : A.card = 7 := (card_used hp x).trans hdx'
  have hB : B.card = 5 := (card_used hp y).trans hdy'
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have hunion : A ∪ B = univ := by
    ext i
    simp only [mem_union, mem_univ, iff_true]
    by_contra! hi
    have hix : i ∈ free M c x := mem_sdiff.mpr ⟨mem_univ _, hi.1⟩
    have hiy : i ∈ free M c y := mem_sdiff.mpr ⟨mem_univ _, hi.2⟩
    exact (kempe_color_hits_partner_12 hxy heM hn hp
      (fun _ => free_spec hix) (fun _ => free_spec hiy)).1 rfl
  have hdis : Disjoint A B := by
    have h := card_union_add_card_inter A B
    rw [hunion, card_univ, Fintype.card_fin, hA, hB] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hAf : A ⊆ free M c y := fun _ hi =>
    mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdis hi⟩
  have hBf : B ⊆ free M c x := fun _ hi =>
    mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdis.symm hi⟩
  have heL' : ({y,x} : Block) ∈ L := by rwa [pair_comm y x]
  have heM' : ({y,x} : Block) ∉ M := by rwa [pair_comm y x]
  have hn' : ¬ Colorable (insert ({y,x} : Block) M) := by rwa [pair_comm y x]
  let base (i : Fin 12) : ℕ := if i ∈ A then 6 else 8
  have hbase (i : Fin 12) : base i ≤ mass M c i := by
    by_cases hi : i ∈ A
    · have hhit := hit_mass hL hML hp hxy.symm heL' heM' hn' hAf hBf hi
      simp only [base, if_pos hi]
      omega
    · have hiB : i ∈ B := (mem_union.mp (hunion.symm ▸ mem_univ i)).resolve_left hi
      have hhit := hit_mass hL hML hp hxy heL heM hn hBf hAf hiB
      simp only [base, if_neg hi]
      omega
  have hbSum : (∑ i : Fin 12, base i) = 82 := by
    rw [← hunion, sum_union hdis]
    have ha := sum_congr (s₁ := A) rfl (fun i hi => show base i = 6 from if_pos hi)
    have hb := sum_congr (s₁ := B) rfl (fun i hi => show base i = 8 from
      if_neg (disjoint_left.mp hdis.symm hi))
    rw [ha, hb, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hA, hB]
  let T := tripleCount S
  let I := S.filter fun b => b.card = 3 ∧ (x ∈ b ∨ y ∈ b)
  have he2 : e.card = 2 := card_pair hxy
  have ht (b : Block) (hb : b ∈ S) (h3 : b.card = 3) : b ∈ M :=
    mem_erase.mpr ⟨fun heq => by rw [heq, he2] at h3; omega, hb⟩
  have hIM : I ⊆ M := fun b hb => ht b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
  have hfT (i : Fin 12) : fiber (S.filter (fun b => b.card = 3)) c i =
      (fiber M c i).filter (fun b => b.card = 3) := by
    ext b
    simp only [fiber, mem_filter]
    exact ⟨fun ⟨⟨hb, h3⟩, hi⟩ => ⟨⟨ht b hb h3, hi⟩, h3⟩,
      fun ⟨⟨hb, hi⟩, h3⟩ => ⟨⟨mem_of_mem_erase hb, h3⟩, hi⟩⟩
  have hTSum : (∑ i : Fin 12, tripleCount (fiber M c i)) = T := by
    simpa only [hfT, tripleCount, T] using sum_fiber_cards (S.filter (fun b => b.card = 3)) c
  have hcardI (i : Fin 12) : (fiber I c i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨haI, hai⟩ := mem_filter.mp ha
    obtain ⟨hbI, hbi⟩ := mem_filter.mp hb
    have haM := hIM haI
    have hbM := hIM hbI
    have hcolor := hai.trans hbi.symm
    have hused {a : Block} {z : Fin 12} (ha : a ∈ M) (hz : z ∈ a) (hi : c a = i) :
        i ∈ used M c z := mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hz⟩, hi⟩
    rcases (mem_filter.mp haI).2.2 with hxa | hya <;>
      rcases (mem_filter.mp hbI).2.2 with hxb | hyb
    · by_contra hne
      exact hp a haM b hbM hne ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩ hcolor
    · exact (disjoint_left.mp hdis (hused haM hxa hai) (hused hbM hyb hbi)).elim
    · exact (disjoint_left.mp hdis (hused hbM hxb hbi) (hused haM hya hai)).elim
    · by_contra hne
      exact hp a haM b hbM hne ⟨y, mem_inter.mpr ⟨hya, hyb⟩⟩ hcolor
  have hpoint (i : Fin 12) : 2 * (fiber I c i).card + base i ≤
      tripleCount (fiber M c i) + mass M c i := by
    have hmono : (fiber I c i).card ≤ tripleCount (fiber M c i) := by
      apply card_le_card
      intro b hb
      obtain ⟨hbI, hbi⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hIM hbI, hbi⟩, (mem_filter.mp hbI).2.1⟩
    have hp := mass_parity h hML c i
    have hbaseEven : base i % 2 = 0 := by unfold base; split <;> decide
    have := hcardI i
    have := hbase i
    omega
  have hmassSum : (∑ i : Fin 12, mass M c i) + 2 = volume S := by
    have hm := sum_fiberwise_of_maps_to (s := M) (t := (univ : Block)) (g := c)
      (f := fun b => b.card) (fun _ _ => mem_univ _)
    rw [show (∑ i : Fin 12, mass M c i) = ∑ b ∈ M, b.card from hm]
    rw [add_comm, ← he2]
    exact add_sum_erase S (fun b => b.card) he
  have hs := sum_le_sum (s := (univ : Block)) (fun i _ => hpoint i)
  simp only [sum_add_distrib, ← mul_sum, sum_fiber_cards, hbSum, hTSum] at hs
  have hv := CriticalCore.volume_le hc
  change 2 * I.card ≤ T + 1
  omega


private lemma full_counts_of_volume {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hvol : 84 ≤ volume S) :
    S = L ∧ tripleCount L ≤ 13 ∧ (L.filter fun b => b.card = 4).card ≤ 3 := by
  let Q := L.filter fun b => b.card = 4
  obtain ⟨a, ha, ha4⟩ := Frame.has_four h
  have hQ : 1 ≤ Q.card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, ha4⟩⟩
  have ⟨_, hpairs, hv⟩ := counts h
  change L.card + 2 * (L3 L).card + 3 * Q.card = 66 at hpairs
  change 2 * volume L + Q.card = 3 * L.card + 66 at hv
  have hL := Frame.card_le h
  have hvolL : volume S ≤ volume L :=
    sum_le_sum_of_subset_of_nonneg (CriticalCore.sub hc) fun _ _ _ => Nat.zero_le _
  have heq : S = L := by
    by_contra hne
    obtain ⟨b, hbL, hbS⟩ := not_subset.mp
      (fun hLS : L ⊆ S => hne (Subset.antisymm (CriticalCore.sub hc) hLS))
    have hsub : insert b S ⊆ L := insert_subset hbL (CriticalCore.sub hc)
    have hmono : (∑ b ∈ insert b S, b.card) ≤ volume L :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    rw [sum_insert hbS] at hmono
    change b.card + volume S ≤ volume L at hmono
    have := Frame.size h b hbL
    omega
  have hpart : (L3 L).card = tripleCount L + Q.card := by
    let T := L.filter fun b => b.card = 3
    have hset : L3 L = T ∪ Q := by
      ext b
      simp only [L3, T, Q, mem_filter, mem_union]
      constructor
      · rintro ⟨hb, h3⟩
        have := Frame.size_le h b hb
        rcases (show b.card = 3 ∨ b.card = 4 by omega) with ht | hq
        · exact Or.inl ⟨hb, ht⟩
        · exact Or.inr ⟨hb, hq⟩
      · rintro (⟨hb, h3⟩ | ⟨hb, h4⟩) <;> exact ⟨hb, by omega⟩
    have hd : Disjoint T Q := disjoint_left.mpr fun b ht hq => by
      have := (mem_filter.mp ht).2
      have := (mem_filter.mp hq).2
      omega
    exact hset ▸ card_union_of_disjoint hd
  change S = L ∧ tripleCount L ≤ 13 ∧ Q.card ≤ 3
  exact ⟨heq, by omega, by omega⟩

private lemma quad_free_count {L : Space} (h : Frame L) (z : Fin 12)
    (hquad : ∀ b ∈ L, b.card = 4 → z ∉ b) :
    deg L z + ((inc L z).filter fun b => b.card = 3).card = 11 := by
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have hsum : (∑ b ∈ inc L z, (b.card - 1)) = 11 := sum_inc_card_sub_one_eq_11 hL z
  have heq (b : Block) (hb : b ∈ inc L z) :
      b.card - 1 = 1 + (if b.card = 3 then 1 else 0) := by
    obtain ⟨hbL, hzb⟩ := mem_filter.mp hb
    have := Frame.size h b hbL
    have := Frame.size_le h b hbL
    have hn : b.card ≠ 4 := fun heq => hquad b hbL heq hzb
    interval_cases b.card <;> first | decide | contradiction
  rw [sum_congr rfl heq, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter] at hsum
  exact hsum

theorem tight_edge_meets_quad {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hxy : x ≠ y) (he : ({x,y} : Block) ∈ S)
    (hx : deg S x = 8) (hy : deg S y = 6) :
    ∃ b ∈ L, b.card = 4 ∧ (x ∈ b ∨ y ∈ b) := by
  have hlin : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have hrule := E19H4H1Kempe.kempe_rule1_fin12 L S (Frame.size h) (Frame.linear h)
    (Frame.cover h) (CriticalCore.sub hc) (CriticalCore.uncolorable hc)
    (CriticalCore.erase_colorable hc) hxy he
  have hv : 84 ≤ volume S := by
    have hr := hrule.2.2.2.1
    change (13 - deg S x) * (13 - deg S y + 1) +
      (13 - deg S y) * (13 - deg S x + 1) +
      4 * (deg S x + deg S y - 14) ≤ volume S - 2 at hr
    rw [hx, hy] at hr
    omega
  have hparity := tight_triple_bound h hc hxy he hx hy
  obtain ⟨heq, htr, _⟩ := full_counts_of_volume h hc hv
  subst S
  by_contra! hn
  have hquadX (b : Block) (hb : b ∈ L) (h4 : b.card = 4) : x ∉ b :=
    (hn b hb h4).1
  have hquadY (b : Block) (hb : b ∈ L) (h4 : b.card = 4) : y ∉ b :=
    (hn b hb h4).2
  have hcx := quad_free_count h x hquadX
  have hcy := quad_free_count h y hquadY
  let X := (inc L x).filter fun b => b.card = 3
  let Y := (inc L y).filter fun b => b.card = 3
  have hdis : Disjoint X Y := disjoint_left.mpr fun b hb hb' => by
    obtain ⟨hbX, h3⟩ := mem_filter.mp (show b ∈ (inc L x).filter _ from hb)
    obtain ⟨hbL, hxb⟩ := mem_filter.mp hbX
    have hyb := (mem_filter.mp (mem_filter.mp hb').1).2
    have hbe := unique_block_of_pair hlin hxy hbL he hxb hyb
      (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y))
    rw [hbe, card_pair hxy] at h3
    omega
  have hunion : X ∪ Y = L.filter (fun b => b.card = 3 ∧ (x ∈ b ∨ y ∈ b)) := by
    ext b
    simp only [X, Y, inc, mem_union, mem_filter]
    tauto
  rw [← hunion, card_union_of_disjoint hdis] at hparity
  change deg L x + X.card = 11 at hcx
  change deg L y + Y.card = 11 at hcy
  omega

end E19TightEightSix


open private Block Space Frame CriticalCore deg inc volume IsProper Colorable
  Frame.size Frame.linear Frame.cover Frame.size_le CriticalCore.uncolorable
  CriticalCore.degree_le CriticalCore.vertex_cover highPoints E2 L3 neighbors
  g2_nbr_card_eq_deg
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
open private IsLinSpace IsLinSpace.mk unique_block_of_pair sum_inc_card_sub_one_eq_11
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
open private RecoloringObstruction pair_mem_of_neighbor
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
open Finset

namespace EightFull

private abbrev P := Fin 12

private def points : List P := List.finRange 12

private def edges : List (P × P) :=
  points.flatMap fun i => (points.filter fun j => i < j).map fun j => (i,j)

private def pairBlock (p : P × P) : Block := {p.1,p.2}

private def isHigh (i : P) : Bool := decide (i.val < 3)

private def innerIndex (i j : P) : Nat := i.val + j.val - 1

private structure Profile where
  quadHigh : Nat
  inner : Nat
  rows : List Nat
deriving DecidableEq

private def quadAt (p : Profile) (i : P) : Bool :=
  if isHigh i then p.quadHigh.testBit i.val
  else decide (p.rows[i.val-3]?.getD 8 < 8)

private def pairAt (p : Profile) (i j : P) : Bool :=
  if i == j then false else
  if isHigh i then
    if isHigh j then p.inner.testBit (innerIndex i j)
    else (p.rows[j.val-3]?.getD 8).testBit i.val
  else
    if isHigh j then (p.rows[i.val-3]?.getD 8).testBit j.val else false

private def qBlock (p : Profile) : Block := univ.filter fun i => quadAt p i = true

private def pEdges (p : Profile) : List (P × P) :=
  edges.filter fun ij => pairAt p ij.1 ij.2

private def nDeg (p : Profile) (i : P) : Nat :=
  (points.filter fun j => pairAt p i j).length

private def tDeg (p : Profile) (i : P) : Nat :=
  (11 + nDeg p i - (quadAt p i).toNat) / 2

private def pairOK (p : Profile) (i j : P) : Bool :=
  if pairAt p i j then
    !(quadAt p i && quadAt p j) &&
    decide (14 ≤ tDeg p i + tDeg p j) &&
    (!(tDeg p i == 8 && tDeg p j == 6) || quadAt p i || quadAt p j) &&
    decide ((points.filter fun k => pairAt p i k && pairAt p j k &&
      decide (tDeg p k < 26 - (tDeg p i + tDeg p j))).length ≤
        2 * (tDeg p i + tDeg p j - 14))
  else true

private def good (p : Profile) : Bool :=
  tDeg p 0 == 8 &&
  (pEdges p).length == 21 &&
  (points.filter (quadAt p)).length == 4 &&
  points.all (fun i =>
    let d := tDeg p i
    let q := (quadAt p i).toNat
    2*d + q == 11 + nDeg p i &&
    (if isHigh i then decide (8 ≤ d ∧ d ≤ 10) else decide (d < 8))) &&
  points.all (fun i => points.all (pairOK p i))

private def rowsFrom (allow : List Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | fuel+1, lo => (allow.filter fun n => lo ≤ n).flatMap fun n =>
      (rowsFrom allow fuel n).map (n :: ·)

private def numberInside (q : Nat) : Nat :=
  4 - ((List.range 3).filter fun i => q.testBit i).length

private def insideCodes (q : Nat) : List Nat :=
  [0,3,5,6].filter fun m => m &&& q == 0

private def outsideCodes : List Nat := [9,10,12,15]

private def profiles (q r : Nat) : List Profile :=
  ((rowsFrom (insideCodes q) (numberInside q) 0).flatMap fun xs =>
    (rowsFrom outsideCodes (9-numberInside q) 0).map fun ys => (⟨q,r,xs ++ ys⟩ : Profile)).filter good

private lemma in_rowsFrom {allow : List Nat} {xs : List Nat} (lo : Nat)
    (hs : xs.Pairwise (· ≤ ·)) (ha : ∀ x ∈ xs, x ∈ allow)
    (hl : ∀ x ∈ xs, lo ≤ x) : xs ∈ rowsFrom allow xs.length lo := by
  induction xs generalizing lo with
  | nil => simp [rowsFrom]
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hs
    simp only [List.length_cons, rowsFrom, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    exact ⟨x, ⟨ha _ (by simp), hl _ (by simp)⟩, List.mem_map.mpr
      ⟨xs, ih x hh.2 (fun y hy => ha y (by simp [hy])) hh.1, rfl⟩⟩

private lemma edge_mem {i j : P} : (i,j) ∈ edges ↔ i < j := by
  simp [edges, points]

private lemma pairAt_comm (p : Profile) (i j : P) : pairAt p i j = pairAt p j i := by
  by_cases h : i = j
  · rw [h]
  have h' : j ≠ i := Ne.symm h
  cases hi : isHigh i <;> cases hj : isHigh j <;> simp [pairAt,h,h',hi,hj,innerIndex,Nat.add_comm]

private lemma frame_degree {L : Space} (h : Frame L) (v : P) :
    2 * deg L v + deg (L.filter fun b => b.card = 4) v = 11 + deg (E2 L) v := by
  let Q := L.filter fun b => b.card = 4
  have hp (b : Block) (hb : b ∈ inc L v) :
      2 + (if b.card = 4 then 1 else 0) =
        (b.card - 1) + (if b.card = 2 then 1 else 0) := by
    have hlo := Frame.size h b (mem_filter.mp hb).1
    have hhi := Frame.size_le h b (mem_filter.mp hb).1
    interval_cases b.card <;> decide
  have hs := sum_congr rfl hp
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id] at hs
  have he : (inc L v).filter (fun b => b.card = 2) = inc (E2 L) v := by
    ext b
    simp only [inc, E2, mem_filter]
    tauto
  have hq : (inc L v).filter (fun b => b.card = 4) = inc Q v := by
    ext b
    simp only [inc, Q, mem_filter]
    tauto
  rw [he, hq, Nat.mul_comm] at hs
  have hr : (∑ b ∈ inc L v, (b.card - 1)) = 11 :=
    sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
  rw [hr] at hs
  exact hs

private structure Geometry (L : Space) : Prop where
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ i j : P, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b

private def fixed (p : Profile) : List Block :=
  qBlock p :: (pEdges p).map pairBlock

private def pairId (i j : P) : Nat :=
  12 * min i.val j.val + max i.val j.val

private lemma pairId_comm (i j : P) : pairId i j = pairId j i := by
  simp [pairId,min_comm,max_comm]

private lemma pairId_eq {i j k l : P} (h : pairId i j = pairId k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hj : max i.val j.val < 12 := max_lt_iff.mpr ⟨i.isLt,j.isLt⟩
  have hl : max k.val l.val < 12 := max_lt_iff.mpr ⟨k.isLt,l.isLt⟩
  unfold pairId at h
  have hm : min i.val j.val = min k.val l.val := by omega
  have hM : max i.val j.val = max k.val l.val := by omega
  rcases le_total i.val j.val with h₁ | h₁ <;> rcases le_total k.val l.val with h₂ | h₂
  · left
    simpa [min_eq_left h₁,min_eq_left h₂,max_eq_right h₁,max_eq_right h₂,Fin.ext_iff] using And.intro hm hM
  · right
    simpa [min_eq_left h₁,min_eq_right h₂,max_eq_right h₁,max_eq_left h₂,Fin.ext_iff] using And.intro hm hM
  · right
    simpa [min_eq_right h₁,min_eq_left h₂,max_eq_left h₁,max_eq_right h₂,Fin.ext_iff] using And.intro hM hm
  · left
    simpa [min_eq_right h₁,min_eq_right h₂,max_eq_left h₁,max_eq_left h₂,Fin.ext_iff] using And.intro hM hm

private def active (ps : Nat) (i j : P) : Bool := ps.testBit (pairId i j)

private def pendingPairs (p : Profile) : List (P × P) :=
  edges.filter fun ij =>
    !pairAt p ij.1 ij.2 && !(quadAt p ij.1 && quadAt p ij.2)

private def pending (p : Profile) : Nat :=
  (pendingPairs p).foldr (fun (i,j) acc => (2 ^ pairId i j) ||| acc) 0

private lemma fold_pairs_bit (ps : List (P × P)) (n : Nat) :
    (ps.foldr (fun (i,j) acc => (2 ^ pairId i j) ||| acc) 0).testBit n = true ↔
      ∃ ij ∈ ps, pairId ij.1 ij.2 = n := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨b,hb,he⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,he⟩
    · rintro ⟨b,rfl | hb,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨b,hb,he⟩

private lemma pending_active (p : Profile) {i j : P} (hne : i ≠ j) :
    active (pending p) i j = true ↔ pairAt p i j = false ∧
      ¬ (quadAt p i = true ∧ quadAt p j = true) := by
  rw [active,pending,fold_pairs_bit]
  constructor
  · rintro ⟨⟨k,l⟩,hm,he⟩
    obtain ⟨_,hp⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff] at hp
    have hh : ¬ (quadAt p k = true ∧ quadAt p l = true) := by
      rcases hp.2 with hf | hf <;> simp [hf]
    change pairId k l = pairId i j at he
    rcases pairId_eq he with ⟨hki,hlj⟩ | ⟨hkj,hli⟩
    · subst k
      subst l
      exact ⟨hp.1,hh⟩
    · subst k
      subst l
      exact ⟨(pairAt_comm p i j).trans hp.1,fun h => hh h.symm⟩
  · intro hh
    have hq : (quadAt p i && quadAt p j) = false := Bool.eq_false_iff.mpr
      (fun he => hh.2 (by simpa only [Bool.and_eq_true] using he))
    rcases lt_or_gt_of_ne hne with he | he
    · exact ⟨(i,j),List.mem_filter.mpr ⟨edge_mem.mpr he,by simp only
        [hh.1,hq,Bool.not_false,Bool.and_self]⟩,rfl⟩
    · exact ⟨(j,i),List.mem_filter.mpr ⟨edge_mem.mpr he,by simp only
        [pairAt_comm p j i,hh.1,Bool.and_comm (quadAt p j) (quadAt p i),hq,
          Bool.not_false,Bool.and_self]⟩,pairId_comm j i⟩

private def Fits (ps : Nat) (b : Block) : Prop :=
  ∀ i ∈ b, ∀ j ∈ b, i ≠ j → active ps i j = true

private def candidates (ps : Nat) (i j : P) : List P :=
  points.filter fun k => k != i && k != j && active ps i k && active ps j k

private def removePairs (ps : Nat) (i j k : P) : Nat :=
  let cut := (2 ^ pairId i j) ||| (2 ^ pairId i k) ||| (2 ^ pairId j k)
  ps ^^^ (ps &&& cut)

private lemma remains {ps : Nat} {i j k x y : P} (ha : active ps x y = true)
    (hno : ¬ (x ∈ ({i,j,k} : Block) ∧ y ∈ ({i,j,k} : Block))) :
    active (removePairs ps i j k) x y = true := by
  have hn (u v : P) (hu : u ∈ ({i,j,k} : Block)) (hv : v ∈ ({i,j,k} : Block)) :
      pairId u v ≠ pairId x y := by
    intro he
    rcases pairId_eq he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hno ⟨hu,hv⟩
    · exact hno ⟨hv,hu⟩
  have hi : i ∈ ({i,j,k} : Block) := by simp
  have hj : j ∈ ({i,j,k} : Block) := by simp
  have hk : k ∈ ({i,j,k} : Block) := by simp
  simp [active, removePairs, Nat.testBit_xor,
    show ps.testBit (pairId x y) = true from ha,hn i j hi hj,hn i k hi hk,hn j k hj hk]

private lemma active_before {ps : Nat} {i j k x y : P}
    (ha : active (removePairs ps i j k) x y = true) : active ps x y = true := by
  by_contra! hn
  have hn' : ps.testBit (pairId x y) = false := Bool.eq_false_iff.mpr hn
  simp [active, removePairs, Nat.testBit_xor,hn'] at ha

private lemma active_not_both {ps : Nat} {i j k x y : P} (hxy : x ≠ y)
    (ha : active (removePairs ps i j k) x y = true) :
    ¬ (x ∈ ({i,j,k} : Block) ∧ y ∈ ({i,j,k} : Block)) := by
  intro h
  have hkey : pairId x y = pairId i j ∨ pairId x y = pairId i k ∨ pairId x y = pairId j k := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with ⟨rfl | rfl | rfl,rfl | rfl | rfl⟩ <;>
      first | contradiction | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
       exact Or.inr (Or.inr rfl) | exact Or.inl (pairId_comm _ _) |
       exact Or.inr (Or.inl (pairId_comm _ _)) | exact Or.inr (Or.inr (pairId_comm _ _))
  have hb := active_before ha
  change ps.testBit (pairId x y) = true at hb
  simp only [active,removePairs,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_two_pow,hb,Bool.true_and] at ha
  rcases hkey with he | he | he <;> simp [he] at ha

private def Invariant (L : Space) (ps : Nat) (done : List Block) : Prop :=
  (∀ i j, i ≠ j → active ps i j = true → ∀ b ∈ done, ¬ (i ∈ b ∧ j ∈ b)) ∧
  (∀ b ∈ L, b ∈ done ∨ (b.card = 3 ∧ Fits ps b))

private def encode (A : Block) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private lemma encode_bit (A : Block) (j : Nat) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private def colorMask (a : Block × P) : Nat :=
  encode a.1 <<< (12 * a.2.val)

private lemma colorBit (a : Block × P) (x : P) (hx : x ∈ a.1) :
    (colorMask a).testBit (12*a.2.val+x.val) = true := by
  rw [colorMask,Nat.testBit_shiftLeft]
  have hge : 12 * a.2.val ≤ 12*a.2.val+x.val := Nat.le_add_right _ _
  simp only [hge,decide_true,Bool.true_and,Nat.add_sub_cancel_left]
  exact (encode_bit _ _).mpr ⟨x,hx,rfl⟩

private def paintSafe (acc : Nat) : List (Block × P) → Bool
  | [] => true
  | a::as => (acc &&& colorMask a == 0) && paintSafe (acc ||| colorMask a) as

private lemma painted {xs : List (Block × P)} {acc : Nat}
    (h : paintSafe acc xs = true) :
    (∀ a ∈ xs, acc &&& colorMask a = 0) ∧
      xs.Pairwise (fun a b => a.2 = b.2 → Disjoint a.1 b.1) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [paintSafe,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨ha,hp⟩ := ih h.2
    have noBit (b : Block × P) (hb : b ∈ as) (k : Nat) :
        ((acc.testBit k || (colorMask a).testBit k) && (colorMask b).testBit k) = false := by
      have he := congrArg (fun n => n.testBit k) (ha b hb)
      simpa only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] using he
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,hp⟩⟩
    · intro b hb
      rcases List.mem_cons.mp hb with hba | hb
      · exact hba.symm ▸ h.1
      · apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_and,Nat.zero_testBit]
        have hh := noBit b hb k
        cases hacc : acc.testBit k <;> cases hbit : (colorMask b).testBit k <;> simp_all
    · intro b hb hc
      rw [disjoint_left]
      intro x hx hy
      have hx' := colorBit a x hx
      have hy' := colorBit b x hy
      rw [← hc] at hy'
      have he := noBit b hb (12*a.2.val+x.val)
      simp [hx',hy'] at he

private def paintCheck (bs : List Block) (cs : List P) : Bool :=
  bs.length == cs.length && paintSafe 0 (bs.zip cs)

private lemma pickZip {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {x : α} (hx : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,by simp⟩
      · obtain ⟨c,hc⟩ := ih (by simpa using hlen) hx
        exact ⟨c,by simp [hc]⟩

private lemma painted_mem {xs : List (Block × P)}
    (h : xs.Pairwise (fun a b => a.2 = b.2 → Disjoint a.1 b.1))
    {a b : Block × P} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) (hc : a.2 = b.2) :
    Disjoint a.1 b.1 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hax | haTail
    · subst a
      rcases List.mem_cons.mp hb with hbx | hbTail
      · exact (hne hbx.symm).elim
      · exact hhead _ hbTail hc
    · rcases List.mem_cons.mp hb with hbx | hbTail
      · subst b
        exact (hhead _ haTail hc.symm).symm
      · exact ih htail haTail hbTail

private lemma paint_sound {L : Space} {bs : List Block} {cs : List P}
    (h : paintCheck bs cs = true) (hsub : ∀ b ∈ L, b ∈ bs) : Colorable L := by
  classical
  simp only [paintCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hp := (painted h.2).2
  have ex (b : Block) (hb : b ∈ L) := pickZip h.1 (hsub b hb)
  let c (b : Block) : P := if hb : b ∈ L then (ex b hb).choose else 0
  refine ⟨c,?_⟩
  intro a ha b hb hne hint he
  have hpa : (a,c a) ∈ bs.zip cs := by simpa [c,ha] using (ex a ha).choose_spec
  have hpb : (b,c b) ∈ bs.zip cs := by simpa [c,hb] using (ex b hb).choose_spec
  have hd : Disjoint a b := painted_mem hp hpa hpb (fun eq => hne (congrArg Prod.fst eq)) he
  obtain ⟨x,hx⟩ := hint
  exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2

private inductive Tree where
  | node (i j : P) (children : List Tree)
  | leaf (colors : List P)

private def verify : Nat → Nat → List Block → Tree → Bool
  | 0, _, _, _ => false
  | _+1, ps, done, .leaf colors => (ps == 0) && paintCheck done colors
  | fuel+1, ps, done, .node i j children =>
    let ks := candidates ps i j
    (i != j) && active ps i j && (ks.length == children.length) &&
      (ks.zip children).all fun (k,t) => verify fuel (removePairs ps i j k) ({i,j,k}::done) t

private lemma two_force {L : Space} (h : Geometry L)
    {a b e : Block} (ha : a ∈ L) (hb : b ∈ L)
    (he : e.card = 2) (hua : e ⊆ a) (hub : e ⊆ b) : a = b := by
  by_contra hn
  have hle := h.linear a ha b hb hn
  have hl := card_le_card (subset_inter hua hub)
  omega

private lemma triple_of_pair {b : Block} {i j : P} (hb : b.card = 3)
    (hi : i ∈ b) (hj : j ∈ b) (hn : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ b = {i,j,k} := by
  have hs : ({i,j} : Block) ⊆ b := insert_subset hi (singleton_subset_iff.mpr hj)
  have hd : (b \ ({i,j} : Block)).card = 1 := by
    rw [card_sdiff_of_subset hs, card_pair hn, hb]
  obtain ⟨k,hk⟩ := card_eq_one.mp hd
  have hkb : k ∈ b \ ({i,j} : Block) := hk.symm ▸ mem_singleton_self k
  obtain ⟨hkb,hkij⟩ := mem_sdiff.mp hkb
  have hki : k ≠ i := fun h => hkij (by simp [h])
  have hkj : k ≠ j := fun h => hkij (by simp [h])
  refine ⟨k,hki,hkj,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hkb))
  · rw [hb,card_insert_of_notMem (by simp [hn,Ne.symm hki]), card_pair (Ne.symm hkj)]

private lemma step_inv {L : Space} (h : Geometry L) {ps : Nat} {done : List Block}
    (hi : Invariant L ps done) {i j k : P} (hb : ({i,j,k} : Block) ∈ L) :
    Invariant L (removePairs ps i j k) ({i,j,k} :: done) := by
  refine ⟨?_,?_⟩
  · intro x y hxy ha b hbd
    rcases List.mem_cons.mp hbd with rfl | hbd
    · exact active_not_both hxy ha
    · exact hi.1 x y hxy (active_before ha) b hbd
  · intro a ha
    by_cases hab : a = ({i,j,k} : Block)
    · exact Or.inl (by simp [hab])
    rcases hi.2 a ha with hd | ⟨h3,hfit⟩
    · exact Or.inl (List.mem_cons_of_mem _ hd)
    refine Or.inr ⟨h3,?_⟩
    intro x hx y hy hxy
    apply remains (hfit x hx y hy hxy)
    intro hsub
    exact hab (two_force h ha hb (card_pair hxy)
      (insert_subset hx (singleton_subset_iff.mpr hy))
      (insert_subset hsub.1 (singleton_subset_iff.mpr hsub.2)))

private lemma verify_sound {L : Space} (h : Geometry L) {fuel ps : Nat} {done : List Block}
    {t : Tree} (hv : verify fuel ps done t = true) (hi : Invariant L ps done) :
    Colorable L := by
  induction fuel generalizing ps done t with
  | zero => simp [verify] at hv
  | succ fuel ih =>
    cases t with
    | leaf cs =>
      simp only [verify,Bool.and_eq_true,beq_iff_eq] at hv
      refine paint_sound hv.2 (fun b hb => ?_)
      rcases hi.2 b hb with hd | ⟨h3,hf⟩
      · exact hd
      · obtain ⟨i,hii⟩ := card_pos.mp (show 0 < b.card by omega)
        have h2 : 0 < (b.erase i).card := by rw [card_erase_of_mem hii,h3]; decide
        obtain ⟨j,hj⟩ := card_pos.mp h2
        have he := hf i hii j (mem_of_mem_erase hj) (Ne.symm (mem_erase.mp hj).1)
        simp [active,hv.1] at he
    | node i j ts =>
      simp only [verify,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true] at hv
      have hij : i ≠ j := hv.1.1.1
      obtain ⟨b,hb,hii,hjj⟩ := h.cover i j hij
      have hd : b ∉ done := fun hbd => hi.1 i j hij hv.1.1.2 b hbd ⟨hii,hjj⟩
      obtain ⟨hb3,hfit⟩ := (hi.2 b hb).resolve_left hd
      obtain ⟨k,hki,hkj,hbEq⟩ := triple_of_pair hb3 hii hjj hij
      have hkB : k ∈ b := by rw [hbEq]; simp
      have hk : k ∈ candidates ps i j := by
        simp [candidates,points,hki,hkj,hfit i hii k hkB hki.symm,hfit j hjj k hkB hkj.symm]
      obtain ⟨tt,htt⟩ := pickZip hv.1.2 hk
      exact ih (hv.2 _ htt) (step_inv h hi (hbEq ▸ hb))

private def bits (a b c : Bool) : Nat := a.toNat + 2*b.toNat + 4*c.toNat

private lemma bits_lt (a b c : Bool) : bits a b c < 8 := by
  cases a <;> cases b <;> cases c <;> decide

private lemma bits_spec (a b c q : Bool) (j : Nat) (hj : j < 3) :
    (bits a b c + (if q then 0 else 8)).testBit j =
      if j = 0 then a else if j = 1 then b else c := by
  interval_cases j <;> cases a <;> cases b <;> cases c <;> cases q <;> decide

private lemma bit_zero (a b c q : Bool) :
    (bits a b c + (if q then 0 else 8)).testBit 0 = a :=
  bits_spec a b c q 0 (by decide)

private lemma bit_one (a b c q : Bool) :
    (bits a b c + (if q then 0 else 8)).testBit 1 = b :=
  bits_spec a b c q 1 (by decide)

private lemma bit_two (a b c q : Bool) :
    (bits a b c + (if q then 0 else 8)).testBit 2 = c :=
  bits_spec a b c q 2 (by decide)

private lemma pure_zero (a b c : Bool) : (bits a b c).testBit 0 = a := by
  simpa using bit_zero a b c true

private lemma pure_one (a b c : Bool) : (bits a b c).testBit 1 = b := by
  simpa using bit_one a b c true

private lemma pure_two (a b c : Bool) : (bits a b c).testBit 2 = c := by
  simpa using bit_two a b c true

private lemma bits_quad (a b c q : Bool) :
    decide (bits a b c + (if q then 0 else 8) < 8) = q := by
  cases q <;> simp [bits_lt]

private lemma bits_count (a b c : Bool) :
    ((List.range 3).filter fun i => (bits a b c).testBit i).length =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

private lemma inside_mem (a b c x y z : Bool)
    (hp : (a.toNat + b.toNat + c.toNat) % 2 = 0)
    (ha : a = true → x = false) (hb : b = true → y = false) (hc : c = true → z = false) :
    bits a b c ∈ insideCodes (bits x y z) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
    first | decide | contradiction

private lemma outside_mem (a b c : Bool)
    (hp : (a.toNat + b.toNat + c.toNat) % 2 = 1) :
    bits a b c + 8 ∈ outsideCodes := by
  cases a <;> cases b <;> cases c <;> first | decide | contradiction

private lemma neigh_sym {L : Space} {i j : P} :
    i ∈ neighbors L j ↔ j ∈ neighbors L i := by
  simp only [neighbors,mem_filter,mem_univ,true_and]
  rw [pair_comm i j]
  exact and_congr ne_comm Iff.rfl

private lemma degree_of_neigh {L : Space} {i j : P} (h : j ∈ neighbors L i) :
    i ≠ j ∧ ({i,j} : Block) ∈ L :=
  ⟨(pair_mem_of_neighbor h).1.symm,(pair_mem_of_neighbor h).2⟩

private lemma not_both_quad {L : Space} (h : Frame L) {Q : Block}
    (hQ : Q ∈ L) (h4 : Q.card = 4) {i j : P} (hn : j ∈ neighbors L i)
    (hi : i ∈ Q) (hj : j ∈ Q) : False := by
  obtain ⟨hij,he⟩ := degree_of_neigh hn
  have heq := two_force ⟨Frame.linear h,Frame.cover h⟩ he hQ (card_pair hij)
    (subset_refl _) (insert_subset hi (singleton_subset_iff.mpr hj))
  have hc := congrArg Finset.card heq
  rw [card_pair hij,h4] at hc
  omega

private lemma sortedKey (f : P → Nat) (xs : List P) :
    ((xs.mergeSort fun a b => decide (f a ≤ f b)).map f).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  have h := List.pairwise_mergeSort
    (le := fun a b : P => decide (f a ≤ f b))
    (by intro a b c hab hbc; simp_all; omega)
    (by intro a b; simp; omega) xs
  exact h.imp (fun hh => of_decide_eq_true hh)

private lemma pointCount (f : P → Bool) :
    (points.filter f).length = (univ.filter fun i => f i = true).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter f (by decide : points.Nodup)),
    List.toFinset_filter]
  congr 1

private lemma transportCount (e : P ≃ P) (f : P → Bool) :
    (points.filter fun i => f (e i)).length = (univ.filter fun i => f i = true).card := by
  rw [pointCount]
  refine card_bij (fun i _ => e i) ?_ (fun i _ j _ he => e.injective he) ?_
  · simp
  · intro j hj
    refine ⟨e.symm j, ?_, by simp⟩
    simpa using hj

private lemma card_code {W : Block} {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsub : W ⊆ ({x,y,z} : Block)) :
    W.card = (decide (x ∈ W)).toNat + (decide (y ∈ W)).toNat + (decide (z ∈ W)).toNat := by
  have he : W = ({x,y,z} : Block).filter fun w => w ∈ W := by
    ext w
    exact ⟨fun hw => mem_filter.mpr ⟨hsub hw,hw⟩, fun hw => (mem_filter.mp hw).2⟩
  conv_lhs => rw [he]
  rw [card_filter]
  rw [sum_insert (by simp [hxy,hxz]), sum_insert (by simp [hyz]), sum_singleton]
  by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases hz : z ∈ W <;> simp [hx,hy,hz]

private def renamed (e : P ≃ P) (L : Space) : Space :=
  L.map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding

private lemma rename_mem (e : P ≃ P) (L : Space) (b : Block) :
    b ∈ renamed e L ↔ b.map e.toEmbedding ∈ L := by
  unfold renamed
  rw [mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    change a.map e.symm.toEmbedding = b at he
    rw [← he, map_map]
    simpa using ha
  · intro h
    refine ⟨b.map e.toEmbedding,h,?_⟩
    change (b.map e.toEmbedding).map e.symm.toEmbedding = b
    simp [map_map]

private lemma rename_geometry (e : P ≃ P) {L : Space} (h : Frame L) :
    Geometry (renamed e L) := by
  refine ⟨?_,?_⟩
  · intro a ha b hb hne
    have hl := Frame.linear h _ ((rename_mem e L a).mp ha) _
      ((rename_mem e L b).mp hb) (fun he => hne (map_injective _ he))
    rwa [← map_inter,card_map] at hl
  · intro i j hij
    obtain ⟨b,hb,hi,hj⟩ := Frame.cover h (e i) (e j) (fun he => hij (e.injective he))
    refine ⟨b.map e.symm.toEmbedding, (rename_mem e L _).mpr ?_,?_,?_⟩
    · simpa [map_map] using hb
    · simpa [mem_map_equiv] using hi
    · simpa [mem_map_equiv] using hj

private lemma rename_color (e : P ≃ P) {L : Space} (hc : Colorable (renamed e L)) :
    Colorable L := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨fun b => c (b.map e.symm.toEmbedding),?_⟩
  intro a ha b hb hn hi
  obtain ⟨z,hz⟩ := hi
  apply hc
  · exact (rename_mem e L _).mpr (by simpa [map_map] using ha)
  · exact (rename_mem e L _).mpr (by simpa [map_map] using hb)
  · exact fun he => hn (map_injective _ he)
  · exact ⟨e.symm z,mem_inter.mpr ⟨by simpa [mem_map_equiv] using (mem_inter.mp hz).1,
      by simpa [mem_map_equiv] using (mem_inter.mp hz).2⟩⟩


private def cert0 : Tree :=
  .node 0 1 [(.node 0 4 [(.node 0 5 [])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked0 : verify 14 (pending ⟨0,6,[0, 6, 6, 6, 10, 15, 15, 15, 15]⟩) (fixed ⟨0,6,[0, 6, 6, 6, 10, 15, 15, 15, 15]⟩) cert0 = true := by
  decide +kernel

private lemma solved0 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨0,6,[0, 6, 6, 6, 10, 15, 15, 15, 15]⟩) (fixed ⟨0,6,[0, 6, 6, 6, 10, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked0 hi

private def cert1 : Tree :=
  .node 0 2 [(.node 0 4 [(.node 0 5 [])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked1 : verify 14 (pending ⟨0,5,[0, 6, 6, 6, 12, 15, 15, 15, 15]⟩) (fixed ⟨0,5,[0, 6, 6, 6, 12, 15, 15, 15, 15]⟩) cert1 = true := by
  decide +kernel

private lemma solved1 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨0,5,[0, 6, 6, 6, 12, 15, 15, 15, 15]⟩) (fixed ⟨0,5,[0, 6, 6, 6, 12, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked1 hi

private def cert2 : Tree :=
  .node 0 1 [(.node 0 4 [(.node 0 5 [])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked2 : verify 14 (pending ⟨0,6,[3, 6, 6, 6, 10, 12, 15, 15, 15]⟩) (fixed ⟨0,6,[3, 6, 6, 6, 10, 12, 15, 15, 15]⟩) cert2 = true := by
  decide +kernel

private lemma solved2 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨0,6,[3, 6, 6, 6, 10, 12, 15, 15, 15]⟩) (fixed ⟨0,6,[3, 6, 6, 6, 10, 12, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked2 hi

private def cert3 : Tree :=
  .node 0 1 [(.node 0 4 [(.node 0 5 [])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked3 : verify 14 (pending ⟨0,0,[3, 6, 6, 6, 10, 15, 15, 15, 15]⟩) (fixed ⟨0,0,[3, 6, 6, 6, 10, 15, 15, 15, 15]⟩) cert3 = true := by
  decide +kernel

private lemma solved3 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨0,0,[3, 6, 6, 6, 10, 15, 15, 15, 15]⟩) (fixed ⟨0,0,[3, 6, 6, 6, 10, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked3 hi

private def cert4 : Tree :=
  .node 0 2 [(.node 0 4 [(.node 0 5 [])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked4 : verify 14 (pending ⟨0,5,[5, 6, 6, 6, 10, 12, 15, 15, 15]⟩) (fixed ⟨0,5,[5, 6, 6, 6, 10, 12, 15, 15, 15]⟩) cert4 = true := by
  decide +kernel

private lemma solved4 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨0,5,[5, 6, 6, 6, 10, 12, 15, 15, 15]⟩) (fixed ⟨0,5,[5, 6, 6, 6, 10, 12, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked4 hi

private def cert5 : Tree :=
  .node 0 2 [(.node 0 4 [(.node 0 5 [])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked5 : verify 14 (pending ⟨0,0,[5, 6, 6, 6, 12, 15, 15, 15, 15]⟩) (fixed ⟨0,0,[5, 6, 6, 6, 12, 15, 15, 15, 15]⟩) cert5 = true := by
  decide +kernel

private lemma solved5 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨0,0,[5, 6, 6, 6, 12, 15, 15, 15, 15]⟩) (fixed ⟨0,0,[5, 6, 6, 6, 12, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked5 hi

private def cert6 : Tree :=
  .node 1 2 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked6 : verify 14 (pending ⟨0,3,[6, 6, 6, 6, 10, 12, 15, 15, 15]⟩) (fixed ⟨0,3,[6, 6, 6, 6, 10, 12, 15, 15, 15]⟩) cert6 = true := by
  decide +kernel

private lemma solved6 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨0,3,[6, 6, 6, 6, 10, 12, 15, 15, 15]⟩) (fixed ⟨0,3,[6, 6, 6, 6, 10, 12, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked6 hi

private def cert7 : Tree :=
  .node 0 6 [(.node 1 3 [(.node 2 3 [(.node 3 8 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,1,0,4,5,4,2,3,4,1,2,3,0,5,4,1,6,2,7,0,7,3,10,8,9,1,6,3,9,5,6,2,7,8])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,1,0,4,4,5,2,3,4,1,2,3,0,5,4,1,6,2,7,0,7,3,10,8,9,1,6,3,9,5,6,2,7,8])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,5,1,0,4,5,4,2,3,4,1,2,3,0,5,4,6,1,2,7,0,7,3,10,8,9,1,6,3,9,5,2,6,7,8])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,5,1,0,4,4,5,2,3,4,1,2,3,0,5,4,6,1,2,7,0,7,3,10,8,9,1,6,3,9,5,2,6,7,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,1,5,0,4,5,4,2,4,3,1,2,3,0,5,4,7,6,1,2,0,9,7,10,6,1,8,3,3,9,5,2,7,6,8])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,1,5,0,4,4,5,2,4,3,1,2,3,0,5,4,7,6,1,2,0,9,7,10,6,1,8,3,3,9,5,2,7,6,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,1,5,0,4,5,4,2,4,3,1,2,3,0,5,4,7,6,2,1,0,9,7,10,6,1,3,8,3,9,5,2,7,8,6])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,1,5,0,4,4,5,2,4,3,1,2,3,0,5,4,7,6,2,1,0,9,7,10,6,1,3,8,3,9,5,2,7,8,6])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,1,5,0,4,5,4,2,3,4,1,2,3,0,5,4,1,6,2,7,0,9,6,10,7,8,3,1,3,9,5,6,2,7,8])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,1,0,4,4,5,2,3,4,1,2,3,0,5,4,1,6,2,7,0,9,6,10,7,8,3,1,3,9,5,6,2,7,8])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,1,5,0,4,5,4,2,4,3,1,2,3,0,5,4,7,1,6,2,0,9,7,10,6,8,1,3,3,9,5,2,6,7,8])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,1,5,0,4,4,5,2,4,3,1,2,3,0,5,4,7,1,6,2,0,9,7,10,6,8,1,3,3,9,5,2,6,7,8])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,5,1,0,4,5,4,2,3,4,1,2,3,0,5,4,6,2,1,7,0,7,3,10,8,1,9,6,3,9,5,2,7,6,8])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,5,1,0,4,4,5,2,3,4,1,2,3,0,5,4,6,2,1,7,0,7,3,10,8,1,9,6,3,9,5,2,7,6,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,1,5,0,4,5,4,2,4,3,1,2,3,0,5,4,6,2,7,1,0,9,6,10,7,3,1,8,3,9,5,2,7,8,6])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,5,1,0,4,4,5,2,4,3,1,2,3,0,5,4,6,2,7,1,0,9,6,10,7,3,1,8,3,9,5,2,7,8,6])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,1,5,0,4,5,4,2,3,4,1,2,3,0,5,4,7,1,6,2,0,9,7,10,3,8,1,6,3,9,5,6,2,7,8])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,1,5,0,4,4,5,2,3,4,1,2,3,0,5,4,7,1,6,2,0,9,7,10,3,8,1,6,3,9,5,6,2,7,8])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,1,5,0,4,5,4,2,4,3,1,2,3,0,5,4,6,1,2,7,0,9,6,10,7,8,3,1,3,9,5,2,6,7,8])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,5,1,0,4,4,5,2,4,3,1,2,3,0,5,4,6,1,2,7,0,9,6,10,7,8,3,1,3,9,5,2,6,7,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,1,5,0,4,5,4,2,4,3,1,2,3,0,5,4,6,2,1,7,0,9,6,10,7,3,8,1,3,9,5,2,7,6,8])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,5,1,0,4,4,5,2,4,3,1,2,3,0,5,4,6,2,1,7,0,9,6,10,7,3,8,1,3,9,5,2,7,6,8])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,5,1,0,4,5,4,2,3,4,1,2,3,0,5,4,6,2,1,7,0,7,3,10,8,1,6,9,3,9,5,2,7,8,6])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,5,1,0,4,4,5,2,3,4,1,2,3,0,5,4,6,2,1,7,0,7,3,10,8,1,6,9,3,9,5,2,7,8,6])])])])])])])])])])])])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked7 : verify 14 (pending ⟨1,7,[0, 6, 6, 10, 12, 15, 15, 15, 15]⟩) (fixed ⟨1,7,[0, 6, 6, 10, 12, 15, 15, 15, 15]⟩) cert7 = true := by
  decide +kernel

private lemma solved7 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨1,7,[0, 6, 6, 10, 12, 15, 15, 15, 15]⟩) (fixed ⟨1,7,[0, 6, 6, 10, 12, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked7 hi

private def cert8 : Tree :=
  .node 0 2 [(.node 1 2 [(.node 3 6 [(.node 3 8 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,3,0,4,2,7,3,0,2,1,3,6,0,5,4,7,2,9,5,4,1,6,7,8,9,7,8,6,4,5,1])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,6,0,5,4,7,2,9,5,4,1,6,7,8,9,7,8,6,4,1,5])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,6,0,5,8,7,2,7,5,1,4,8,6,9,8,9,4,7,1,5,6])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,5,6,7,2,7,5,1,4,8,9,6,6,9,4,7,1,5,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,5,0,9,2,7,5,1,4,8,9,6,8,9,6,5,4,1,7])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,6,3,0,2,1,3,8,5,7,0,9,2,7,5,1,8,4,9,6,8,9,6,4,5,1,7])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,5,0,6,2,7,5,1,4,8,6,9,8,9,6,5,4,7,1])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,6,3,0,2,1,3,8,5,7,0,6,2,7,5,1,8,4,6,9,8,9,6,4,5,7,1])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,7,0,5,4,6,2,9,5,4,1,6,7,8,9,6,8,7,4,5,1])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,6,3,0,2,1,3,8,0,7,4,5,2,9,5,4,1,6,7,8,9,5,6,7,1,8,4])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,6,5,0,2,7,5,1,4,8,9,6,8,9,6,5,1,4,7])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,7,4,0,6,5,2,9,5,4,6,1,7,8,9,5,6,1,7,8,4])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,6,0,8,5,7,2,7,5,1,4,6,8,9,8,9,4,7,5,1,6])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,6,5,7,2,7,5,1,4,8,9,6,6,9,4,7,5,1,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,0,5,6,2,7,5,1,4,6,8,9,8,9,6,5,7,4,1])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,6,7,0,8,5,2,7,5,1,8,4,6,9,8,9,4,6,7,5,1])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,6,0,7,4,5,2,9,5,4,1,6,7,8,8,6,9,7,5,1,4])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,7,0,4,6,5,2,9,5,4,1,6,7,8,9,5,6,7,1,8,4])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,6,0,5,2,7,5,1,4,8,6,9,8,9,6,5,1,7,4])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,6,2,3,0,2,1,3,7,4,0,5,6,2,9,5,4,6,1,7,8,8,6,1,9,7,4,5])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,0,6,5,2,7,5,1,4,6,8,9,8,9,6,5,7,1,4])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,6,7,0,5,8,2,7,5,1,8,4,9,6,8,9,4,6,7,1,5])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,6,0,8,7,5,2,7,5,1,4,6,8,9,8,9,4,7,5,6,1])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,6,7,5,2,7,5,1,4,8,6,9,6,9,4,7,5,8,1])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,3,0,4,2,7,3,0,2,1,3,0,6,5,4,7,2,9,5,1,4,6,7,8,9,7,6,8,4,5,1])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,0,6,5,4,7,2,9,5,1,4,6,7,8,9,7,6,8,4,1,5])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,8,5,6,7,2,7,5,4,1,8,9,6,6,9,7,4,1,5,8])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,6,5,8,7,2,7,5,4,1,8,6,9,8,9,7,4,1,5,6])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,5,0,9,2,7,5,4,1,8,9,6,8,9,5,6,4,1,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,6,5,0,9,2,7,5,1,8,4,9,6,8,9,4,5,6,1,7])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,5,0,6,2,7,5,4,1,8,6,9,8,9,5,6,4,7,1])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,6,5,0,7,2,7,5,1,8,4,6,9,8,9,4,5,6,7,1])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,0,6,5,4,7,2,9,5,1,4,6,7,8,9,6,7,8,4,5,1])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,6,3,0,2,1,3,0,7,4,5,6,2,9,5,1,4,6,7,8,9,5,7,6,1,8,4])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,6,5,0,2,7,5,4,1,8,9,6,8,9,5,6,1,4,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,7,4,0,6,5,2,9,5,4,6,1,7,8,9,5,6,1,7,8,4])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,8,6,5,7,2,7,5,4,1,8,9,6,6,9,7,4,5,1,8])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,6,8,5,7,2,7,5,4,1,6,8,9,8,9,7,4,5,1,6])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,0,5,6,2,7,5,4,1,6,8,9,8,9,5,6,7,4,1])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,6,0,7,5,2,7,5,1,8,4,6,9,8,9,6,4,7,5,1])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,0,6,7,4,5,2,9,5,1,4,6,7,8,8,6,7,9,5,1,4])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,7,4,6,5,2,9,5,1,4,6,7,8,9,5,7,6,1,8,4])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,6,0,5,2,7,5,4,1,8,6,9,8,9,5,6,1,7,4])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,6,2,3,0,2,1,3,7,4,0,5,6,2,9,5,4,6,1,7,8,8,6,1,9,7,4,5])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,0,6,5,2,7,5,4,1,6,8,9,8,9,5,6,7,1,4])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,6,0,5,7,2,7,5,1,8,4,9,6,8,9,6,4,7,1,5])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,8,6,7,5,2,7,5,4,1,8,6,9,6,9,7,4,5,8,1])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,6,8,7,5,2,7,5,4,1,6,8,9,8,9,7,4,5,6,1])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,7,0,4,5,6,2,9,5,1,4,6,7,8,6,4,8,7,1,9,5])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,7,0,4,5,6,2,9,5,1,4,6,7,8,8,4,5,7,9,6,1])])])])])])])]),
(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,5,6,7,8,2,7,5,4,1,8,9,6,6,9,7,8,4,1,5])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,5,6,8,7,2,7,5,4,1,8,6,9,6,9,7,8,4,5,1])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,7,0,8,2,7,5,4,1,8,9,6,8,9,6,4,5,1,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,6,0,9,2,7,5,1,4,8,9,6,8,9,4,6,5,1,7])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,7,8,0,2,7,5,4,1,8,6,9,8,9,6,4,5,7,1])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,6,0,7,2,7,5,1,4,8,6,9,8,9,4,6,5,7,1])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,6,5,0,7,2,9,5,1,4,6,7,8,9,6,7,8,1,5,4])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,6,3,0,2,1,3,0,7,4,5,6,2,9,5,1,4,6,7,8,9,5,7,6,1,8,4])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,6,5,8,2,7,5,4,1,8,9,6,8,9,5,6,1,4,7])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,7,0,4,6,5,2,9,5,4,1,6,7,8,9,5,6,7,1,8,4])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,6,5,8,2,7,5,4,1,8,9,6,8,9,7,6,4,1,5])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,8,5,6,2,7,5,4,6,1,8,9,6,9,7,8,4,1,5])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,6,7,5,2,7,5,1,4,8,6,9,8,9,6,7,4,5,1])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,5,6,2,7,5,4,6,1,8,9,8,9,5,7,6,4,1])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,0,6,5,8,7,2,9,5,1,4,6,7,8,9,6,7,8,1,4,5])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,7,4,6,5,2,9,5,1,4,6,7,8,9,5,7,6,1,8,4])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,6,8,5,2,7,5,4,1,8,6,9,8,9,5,6,1,7,4])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,6,2,3,0,2,1,3,8,0,7,4,5,2,9,5,4,1,6,7,8,9,5,6,7,1,8,4])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,6,5,7,2,7,5,1,4,8,9,6,8,9,6,7,4,1,5])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,6,5,2,7,5,4,6,1,8,9,8,9,5,7,6,1,4])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,6,8,5,2,7,5,4,1,8,6,9,8,9,7,6,4,5,1])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,8,6,5,2,7,5,4,6,1,8,9,6,9,7,8,4,5,1])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,5,0,7,4,6,2,9,5,1,4,6,7,8,6,4,8,7,1,9,5])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,9,0,7,4,5,2,9,5,1,4,6,7,8,6,4,8,7,5,1,9])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,5,6,7,8,2,7,5,4,1,8,9,6,6,9,7,8,1,4,5])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,5,7,6,8,2,7,5,4,1,6,8,9,6,9,7,8,5,4,1])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,0,7,8,2,7,5,4,1,8,9,6,8,9,6,4,1,5,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,7,6,0,2,7,5,1,4,8,9,6,8,9,4,6,1,5,7])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,0,6,7,2,7,5,1,4,6,8,9,8,9,4,6,7,5,1])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,8,7,0,2,7,5,4,1,6,8,9,8,9,6,4,7,5,1])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,0,6,5,4,7,2,9,5,1,4,6,7,8,9,7,6,8,4,1,5])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,8,6,0,5,7,2,9,5,1,4,6,7,8,9,7,6,8,5,1,4])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,4,5,8,2,7,5,4,1,8,9,6,9,10,5,8,1,6,7])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,6,0,7,4,5,2,9,5,4,1,6,7,8,8,6,9,7,5,1,4])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,5,6,8,2,7,5,4,1,8,9,6,8,9,7,6,1,4,5])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,5,7,6,8,2,7,5,4,6,1,8,9,6,9,7,8,5,4,1])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,7,6,5,2,7,5,1,4,6,8,9,8,9,6,7,5,4,1])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,0,6,7,8,2,7,5,4,6,1,8,9,8,9,6,7,4,5,1])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,6,7,5,0,2,9,5,1,4,6,7,8,9,6,7,8,4,1,5])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,6,7,4,5,2,9,5,1,4,6,7,8,8,6,7,9,5,1,4])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,7,2,3,0,2,1,3,6,0,5,4,7,2,9,5,4,1,6,7,8,9,7,8,6,4,1,5])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,6,5,2,7,5,4,1,6,8,9,8,9,5,6,7,1,4])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,5,6,7,2,7,5,1,4,8,9,6,8,9,6,7,1,4,5])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,6,5,2,7,5,4,6,1,8,9,8,9,5,7,6,1,4])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,8,6,5,2,7,5,4,1,6,8,9,8,9,7,6,5,4,1])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,8,6,5,2,7,5,4,6,1,8,9,8,9,7,5,6,4,1])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,7,5,6,2,9,5,1,4,6,7,8,9,8,5,7,1,6,4])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,5,0,7,6,4,2,9,5,1,4,6,7,8,6,4,8,7,5,1,9])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,5,6,8,7,2,7,5,4,1,8,6,9,6,9,7,8,1,5,4])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,5,7,6,8,2,7,5,4,1,6,8,9,6,9,7,8,5,1,4])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,6,0,7,2,7,5,1,4,8,6,9,8,9,4,6,1,7,5])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,0,8,7,2,7,5,4,1,8,6,9,8,9,6,4,1,7,5])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,0,6,7,2,7,5,1,4,6,8,9,8,9,4,6,7,1,5])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,8,0,7,2,7,5,4,1,6,8,9,8,9,6,4,7,1,5])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,0,6,5,4,7,2,9,5,1,4,6,7,8,9,7,6,8,4,5,1])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,0,8,7,2,9,5,1,4,6,7,8,9,7,6,8,5,4,1])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,7,0,5,4,6,2,9,5,4,1,6,7,8,9,6,8,7,4,5,1])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,4,8,5,2,7,5,4,1,8,6,9,9,10,5,8,1,7,6])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,5,8,6,2,7,5,4,1,8,6,9,8,9,7,6,1,5,4])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,5,7,6,8,2,7,5,4,6,1,8,9,6,9,7,8,5,1,4])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,7,5,6,2,7,5,1,4,6,8,9,8,9,6,7,5,1,4])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,0,6,7,8,2,7,5,4,6,1,8,9,8,9,6,7,4,1,5])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,6,5,4,7,2,9,5,1,4,6,7,8,9,6,7,8,4,5,1])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,6,7,0,5,2,9,5,1,4,6,7,8,9,6,7,8,4,5,1])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,7,2,3,0,2,1,3,6,0,5,4,7,2,9,5,4,1,6,7,8,9,7,8,6,4,5,1])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,4,5,2,7,5,4,1,6,8,9,9,10,5,8,7,1,6])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,5,7,6,2,7,5,1,4,8,6,9,8,9,6,7,1,5,4])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,5,6,2,7,5,4,6,1,8,9,8,9,5,7,6,4,1])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,8,5,6,2,7,5,4,1,6,8,9,8,9,7,6,5,1,4])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,8,5,6,2,7,5,4,6,1,8,9,8,9,7,5,6,1,4])])])])])])])])])])])])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked8 : verify 14 (pending ⟨1,1,[0, 6, 6, 10, 15, 15, 15, 15, 15]⟩) (fixed ⟨1,1,[0, 6, 6, 10, 15, 15, 15, 15, 15]⟩) cert8 = true := by
  decide +kernel

private lemma solved8 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨1,1,[0, 6, 6, 10, 15, 15, 15, 15, 15]⟩) (fixed ⟨1,1,[0, 6, 6, 10, 15, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked8 hi

private def cert9 : Tree :=
  .node 0 1 [(.node 1 2 [(.node 3 6 [(.node 3 8 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,3,0,4,2,7,3,0,2,1,3,7,0,4,5,6,9,7,1,6,5,8,4,2,9,5,4,1,6,7,8])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,7,0,4,6,5,9,8,1,6,5,4,7,2,9,5,4,1,6,7,8])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,6,0,5,8,7,8,9,4,7,1,5,6,2,7,5,1,4,8,6,9])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,5,6,7,6,9,4,7,1,5,8,2,7,5,1,4,8,9,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,5,0,9,8,9,6,5,4,1,7,2,7,5,1,4,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,6,3,0,2,1,3,8,5,7,0,9,8,9,6,4,5,1,7,2,7,5,1,8,4,9,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,5,0,6,8,9,6,5,4,7,1,2,7,5,1,4,8,6,9])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,6,3,0,2,1,3,8,5,7,0,6,8,9,6,4,5,7,1,2,7,5,1,8,4,6,9])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,8,0,7,4,6,9,6,1,7,5,8,4,2,9,5,4,1,6,7,8])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,6,3,0,2,1,3,6,0,7,4,5,9,8,1,7,4,5,6,2,9,5,4,1,6,7,8])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,6,5,0,8,9,6,5,1,4,7,2,7,5,1,4,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,7,4,0,6,5,9,5,6,1,7,8,4,2,9,5,4,6,1,7,8])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,6,0,8,5,7,8,9,4,7,5,1,6,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,6,5,7,6,9,4,7,5,1,8,2,7,5,1,4,8,9,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,0,5,6,8,9,6,5,7,4,1,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,6,0,7,5,6,9,4,5,7,8,1,2,7,5,1,8,4,6,9])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,6,0,7,4,5,8,6,1,7,5,9,4,2,9,5,4,1,6,7,8])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,7,0,4,6,5,9,5,6,7,1,8,4,2,9,5,4,1,6,7,8])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,6,0,5,8,9,6,5,1,7,4,2,7,5,1,4,8,6,9])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,6,2,3,0,2,1,3,6,7,0,4,5,9,8,1,4,7,5,6,2,9,5,4,6,1,7,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,7,0,6,5,8,9,6,5,7,1,4,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,6,0,5,7,6,9,4,5,7,1,8,2,7,5,1,8,4,9,6])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,6,0,8,7,5,8,9,4,7,5,6,1,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,6,7,5,6,9,4,7,5,8,1,2,7,5,1,4,8,6,9])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,3,0,4,2,7,3,0,2,1,3,0,7,4,5,6,9,7,6,1,5,8,4,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,0,7,4,6,5,9,8,6,1,5,4,7,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,8,5,6,7,6,9,7,4,1,5,8,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,6,5,8,7,8,9,7,4,1,5,6,2,7,5,4,1,8,6,9])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,5,0,9,8,9,5,6,4,1,7,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,6,5,0,9,8,9,4,5,6,1,7,2,7,5,1,8,4,9,6])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,5,0,6,8,9,5,6,4,7,1,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,6,5,0,7,8,9,4,5,6,7,1,2,7,5,1,8,4,6,9])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,0,8,7,4,6,9,6,7,1,5,8,4,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,6,3,0,2,1,3,0,6,7,4,5,9,8,7,1,4,5,6,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,6,5,0,8,9,5,6,1,4,7,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,7,4,0,6,5,9,5,6,1,7,8,4,2,9,5,4,6,1,7,8])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,8,6,5,7,6,9,7,4,5,1,8,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,6,8,5,7,8,9,7,4,5,1,6,2,7,5,4,1,6,8,9])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,0,5,6,8,9,5,6,7,4,1,2,7,5,4,1,6,8,9])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,6,0,7,5,8,9,6,4,7,5,1,2,7,5,1,8,4,6,9])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,3,0,4,2,6,3,0,2,1,3,0,6,7,4,5,8,6,7,1,5,9,4,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,7,4,6,5,9,5,7,6,1,8,4,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,6,0,5,8,9,5,6,1,7,4,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,6,2,3,0,2,1,3,6,7,0,4,5,9,8,1,4,7,5,6,2,9,5,4,6,1,7,8])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,8,0,6,5,8,9,5,6,7,1,4,2,7,5,4,1,6,8,9])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,6,0,5,7,8,9,6,4,7,1,5,2,7,5,1,8,4,9,6])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,8,6,7,5,6,9,7,4,5,8,1,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,6,8,7,5,8,9,7,4,5,6,1,2,7,5,4,1,6,8,9])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,4,5,7,8,4,5,7,1,9,6,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,7,0,4,5,6,8,4,5,7,9,6,1,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,6,5,9,6,9,7,5,4,1,8,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,6,5,8,6,9,7,5,4,8,1,2,7,5,4,1,8,6,9])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,7,0,8,8,9,6,4,5,1,7,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,6,0,9,8,9,4,6,5,1,7,2,7,5,1,4,8,9,6])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,7,8,0,8,9,6,4,5,7,1,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,6,0,7,8,9,4,6,5,7,1,2,7,5,1,4,8,6,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,6,5,0,7,9,6,7,8,1,5,4,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,6,3,0,2,1,3,0,6,7,4,5,9,8,7,1,4,5,6,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,6,5,8,8,9,5,6,1,4,7,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,7,0,4,6,5,9,5,6,7,1,8,4,2,9,5,4,1,6,7,8])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,6,5,8,8,9,7,6,4,1,5,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,8,6,5,7,8,9,7,5,4,1,6,2,7,5,4,6,1,8,9])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,6,7,5,8,9,6,7,4,5,1,2,7,5,1,4,8,6,9])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,5,6,8,9,5,7,6,4,1,2,7,5,4,6,1,8,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,0,6,5,8,7,9,6,7,8,1,4,5,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,7,4,6,5,9,5,7,6,1,8,4,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,6,8,5,8,9,5,6,1,7,4,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,6,2,3,0,2,1,3,6,0,7,4,5,9,8,1,7,4,5,6,2,9,5,4,1,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,6,5,7,8,9,6,7,4,1,5,2,7,5,1,4,8,9,6])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,6,5,8,9,5,7,6,1,4,2,7,5,4,6,1,8,9])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,6,8,5,8,9,7,6,4,5,1,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,8,6,7,5,8,9,7,5,4,6,1,2,7,5,4,6,1,8,9])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,7,4,5,8,4,5,7,1,9,6,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,7,0,5,4,6,6,4,5,7,8,1,9,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,5,6,9,6,9,7,5,1,4,8,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,5,6,8,6,9,7,5,8,4,1,2,7,5,4,1,6,8,9])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,0,7,8,8,9,6,4,1,5,7,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,7,6,0,8,9,4,6,1,5,7,2,7,5,1,4,8,9,6])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,0,6,7,8,9,4,6,7,5,1,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,8,7,0,8,9,6,4,7,5,1,2,7,5,4,1,6,8,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,0,7,4,6,5,9,8,6,1,5,4,7,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,8,6,0,5,7,9,7,6,8,5,1,4,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,5,6,8,8,9,5,6,4,1,7,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,6,0,7,4,5,8,6,1,7,5,9,4,2,9,5,4,1,6,7,8])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,5,6,8,8,9,7,6,1,4,5,2,7,5,4,1,8,9,6])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,5,6,8,6,9,7,5,8,4,1,2,7,5,4,6,1,8,9])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,7,6,5,8,9,6,7,5,4,1,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,0,6,7,8,8,9,6,7,4,5,1,2,7,5,4,6,1,8,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,6,7,5,0,9,6,7,8,4,1,5,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,6,7,4,5,8,6,7,1,5,9,4,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,7,2,3,0,2,1,3,7,0,4,6,5,9,8,1,6,5,4,7,2,9,5,4,1,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,6,5,8,9,5,6,7,1,4,2,7,5,4,1,6,8,9])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,5,6,7,8,9,6,7,1,4,5,2,7,5,1,4,8,9,6])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,6,5,8,9,5,7,6,1,4,2,7,5,4,6,1,8,9])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,8,6,5,8,9,7,6,5,4,1,2,7,5,4,1,6,8,9])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,8,6,5,8,9,7,5,6,4,1,2,7,5,4,6,1,8,9])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,8,0,7,5,6,9,8,5,7,1,6,4,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,7,0,5,6,4,6,4,5,7,8,1,9,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,6,5,8,6,9,7,5,1,8,4,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,5,6,8,6,9,7,5,8,1,4,2,7,5,4,1,6,8,9])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,6,0,7,8,9,4,6,1,7,5,2,7,5,1,4,8,6,9])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,0,8,7,8,9,6,4,1,7,5,2,7,5,4,1,8,6,9])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,0,3,4,5,7,3,0,2,1,3,8,5,0,6,7,8,9,4,6,7,1,5,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,8,0,7,8,9,6,4,7,1,5,2,7,5,4,1,6,8,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,2,7,3,0,2,1,3,0,7,4,5,6,9,7,6,1,5,8,4,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,6,0,8,7,9,7,6,8,5,4,1,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,6,2,3,0,2,1,3,8,0,7,4,6,9,6,1,7,5,8,4,2,9,5,4,1,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,5,8,6,8,9,5,6,4,7,1,2,7,5,4,1,8,6,9])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,5,8,6,8,9,7,6,1,5,4,2,7,5,4,1,8,6,9])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,5,6,8,6,9,7,5,8,1,4,2,7,5,4,6,1,8,9])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,7,5,6,8,9,6,7,5,1,4,2,7,5,1,4,6,8,9])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,7,3,0,2,1,3,5,0,6,7,8,8,9,6,7,4,1,5,2,7,5,4,6,1,8,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [5,2,3,1,0,0,3,4,2,6,3,0,2,1,3,0,8,7,4,6,9,6,7,1,5,8,4,2,9,5,1,4,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,8,6,7,0,5,9,6,7,8,4,5,1,2,9,5,1,4,6,7,8])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [5,3,2,1,0,0,3,4,7,2,3,0,2,1,3,7,0,4,5,6,9,7,1,6,5,8,4,2,9,5,4,1,6,7,8])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,5,6,8,9,5,6,7,4,1,2,7,5,4,1,6,8,9])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [2,3,5,1,0,0,3,4,6,4,3,0,2,1,3,8,0,5,7,6,8,9,6,7,1,5,4,2,7,5,1,4,8,6,9])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,3,1,0,3,0,4,5,6,3,0,2,1,3,7,0,8,5,6,8,9,5,7,6,4,1,2,7,5,4,6,1,8,9])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,3,5,1,0,0,3,4,4,6,3,0,2,1,3,0,7,8,5,6,8,9,7,6,5,1,4,2,7,5,4,1,6,8,9])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,3,5,1,0,3,0,4,4,6,3,0,2,1,3,0,7,8,5,6,8,9,7,5,6,1,4,2,7,5,4,6,1,8,9])])])])])])])])])])])])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked9 : verify 14 (pending ⟨1,2,[0, 6, 6, 12, 15, 15, 15, 15, 15]⟩) (fixed ⟨1,2,[0, 6, 6, 12, 15, 15, 15, 15, 15]⟩) cert9 = true := by
  decide +kernel

private lemma solved9 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨1,2,[0, 6, 6, 12, 15, 15, 15, 15, 15]⟩) (fixed ⟨1,2,[0, 6, 6, 12, 15, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked9 hi

private def cert10 : Tree :=
  .node 0 7 [(.node 1 6 [(.node 2 6 [(.node 3 6 [(.node 3 7 [(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 7 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,6,2,4,3,3,5,2,4,0,1,0,7,3,8,5,6,4,2,1,10,9,6,8,4,5,6,7,1,5,0,8,9])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,4,3,4,6,4,5,3,2,0,1,0,7,4,8,5,6,2,3,1,9,10,6,8,2,5,6,1,7,5,0,8,9])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 7 [(.node 4 8 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,4,3,4,6,4,5,3,2,0,1,0,7,4,8,5,2,6,3,1,9,10,6,8,5,2,6,1,7,5,0,8,9])])])])])])]),
(.node 4 8 [(.node 4 7 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,6,2,4,3,3,5,2,4,0,1,0,7,3,8,5,4,6,2,1,10,9,6,8,5,4,6,7,1,5,0,8,9])])])])])])])])])]),
(.node 3 7 [(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 7 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,5,2,4,6,3,5,2,4,0,1,0,7,3,9,4,6,8,2,1,9,8,6,3,5,4,6,7,1,5,0,8,9])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,6,3,4,5,4,5,3,2,0,1,0,7,4,9,2,6,8,3,1,8,9,6,4,5,2,6,1,7,5,0,8,9])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 7 [(.node 4 8 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,4,3,4,6,4,5,3,2,0,1,0,7,4,5,2,6,8,3,1,9,10,6,8,5,2,6,1,7,5,0,8,9])])])])])])]),
(.node 4 8 [(.node 4 7 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,6,2,4,3,3,5,2,4,0,1,0,7,3,5,4,6,8,2,1,10,9,6,8,5,4,6,7,1,5,0,8,9])])])])])])])])])]),
(.node 3 7 [(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 7 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,7,2,4,6,3,5,2,4,0,1,0,7,3,8,4,5,6,2,1,9,8,6,3,4,5,6,7,1,5,0,8,9])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,6,3,4,7,4,5,3,2,0,1,0,7,4,8,2,5,6,3,1,8,9,6,4,2,5,6,1,7,5,0,8,9])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 7 [(.node 4 8 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,4,3,4,6,4,5,3,2,0,1,0,7,4,5,2,6,8,3,1,9,10,6,8,2,5,6,1,7,5,0,8,9])])])])])])]),
(.node 4 8 [(.node 4 7 [(.node 5 6 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,2,3,6,2,4,3,3,5,2,4,0,1,0,7,3,5,4,6,8,2,1,10,9,6,8,4,5,6,7,1,5,0,8,9])])])])])])])])])])])])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked10 : verify 14 (pending ⟨1,7,[6, 6, 6, 9, 10, 12, 15, 15, 15]⟩) (fixed ⟨1,7,[6, 6, 6, 9, 10, 12, 15, 15, 15]⟩) cert10 = true := by
  decide +kernel

private lemma solved10 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨1,7,[6, 6, 6, 9, 10, 12, 15, 15, 15]⟩) (fixed ⟨1,7,[6, 6, 6, 9, 10, 12, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked10 hi

private def cert11 : Tree :=
  .node 0 2 [(.node 1 2 [(.node 3 6 [(.node 3 8 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,8,6,7,3,7,9,8,3,4,5,6,1,9,4,6,5,7,3,8])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,8,6,3,7,7,9,8,3,4,5,1,6,9,4,6,5,7,8,3])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,6,8,7,3,7,9,8,3,5,4,6,1,9,4,6,7,5,3,8])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,6,8,3,7,7,9,8,3,5,4,1,6,9,4,6,7,5,8,3])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,8,3,7,7,8,9,3,4,5,1,6,9,6,5,7,4,8,3])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,5,3,2,0,1,0,2,5,8,6,3,7,7,8,9,3,5,4,1,6,9,6,5,4,7,8,3])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,8,7,3,7,8,9,3,4,5,6,1,9,6,5,7,4,3,8])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,5,3,2,0,1,0,2,5,8,6,7,3,7,8,9,3,5,4,6,1,9,6,5,4,7,3,8])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,2,5,4,3,5,2,0,1,0,2,5,3,6,7,8,7,8,9,3,1,4,6,5,9,6,5,8,7,3,4])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,8,3,6,7,7,9,8,3,4,1,5,6,9,4,6,5,8,7,3])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,3,8,7,7,8,9,3,4,1,5,6,9,6,5,7,8,4,3])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,5,3,2,0,1,0,2,5,8,3,6,7,7,8,9,3,5,1,4,6,9,6,5,4,8,7,3])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,6,7,8,3,7,9,8,3,5,6,4,1,9,4,6,7,3,5,8])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,6,3,8,7,7,9,8,3,5,1,4,6,9,4,6,7,8,5,3])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,7,8,3,7,8,9,3,4,6,5,1,9,6,5,7,3,4,8])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,3,4,2,0,1,0,2,4,3,6,7,8,7,9,8,3,1,5,6,4,9,4,6,8,7,3,5])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,2,5,4,3,5,2,0,1,0,2,5,3,6,8,7,7,8,9,3,1,4,5,6,9,6,5,8,7,4,3])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,3,5,2,0,1,0,2,5,3,8,6,7,7,8,9,3,1,5,4,6,9,6,5,8,4,7,3])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,3,7,8,7,8,9,3,4,1,6,5,9,6,5,7,8,3,4])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,3,4,2,0,1,0,2,4,3,8,6,7,7,9,8,3,1,4,5,6,9,4,6,8,5,7,3])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,7,3,8,7,8,9,3,4,6,1,5,9,6,5,7,3,8,4])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,3,4,2,0,1,0,2,4,3,6,8,7,7,9,8,3,1,5,4,6,9,4,6,8,7,5,3])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,6,7,3,8,7,9,8,3,5,6,1,4,9,4,6,7,3,8,5])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,6,3,7,8,7,9,8,3,5,1,6,4,9,4,6,7,8,3,5])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,4,6,7,8,7,8,9,3,1,4,6,5,9,6,5,8,7,3,4])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,4,6,8,7,7,8,9,3,1,4,5,6,9,6,5,8,7,4,3])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,6,0,1,2,4,3,5,0,6,7,9,5,10,3,1,6,7,8,4,6,7,9,8,3,5])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,0,2,5,4,3,1,0,5,6,0,1,2,4,3,5,0,6,7,9,5,10,3,1,6,7,8,4,6,7,9,8,5,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,5,0,2,3,0,4,5,3,5,1,0,1,2,5,8,0,7,6,4,4,9,10,3,6,1,7,8,6,3,8,10,9,4,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,4,6,8,7,7,9,8,3,1,4,5,6,9,5,6,8,7,4,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,5,0,2,3,0,4,5,3,5,1,0,1,2,5,8,0,7,6,4,4,9,10,3,6,1,7,8,6,3,8,10,9,4,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,4,6,7,8,7,9,8,3,1,4,6,5,9,5,6,8,7,3,4])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,8,6,7,3,9,7,8,3,4,5,6,1,4,9,6,5,7,3,8])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,4,8,6,7,7,8,9,3,1,5,4,6,9,6,5,8,4,7,3])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,0,4,6,7,4,9,10,3,6,1,7,8,6,5,7,8,9,3,4])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,4,8,6,7,7,9,8,3,1,5,4,6,9,5,6,8,4,7,3])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,6,0,1,2,4,3,5,6,0,7,9,5,10,3,1,7,6,8,4,6,7,9,3,8,5])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,6,0,1,2,4,3,5,6,0,7,9,5,10,3,1,7,6,8,4,6,7,9,5,8,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,5,0,2,3,0,4,5,3,5,1,0,1,2,5,8,0,6,4,7,4,9,10,3,6,1,7,8,6,3,8,10,7,9,4])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,8,6,7,5,9,7,8,3,4,5,6,1,4,9,6,5,7,3,8])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,8,6,3,7,9,7,8,3,4,5,1,6,4,9,6,5,7,8,3])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,8,3,6,7,9,7,8,3,4,1,5,6,4,9,6,5,8,7,3])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,0,4,6,7,4,9,10,3,6,1,7,8,6,5,7,8,9,4,3])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,8,5,6,7,9,7,8,3,4,1,5,6,4,9,6,5,8,7,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,3,0,4,6,7,4,9,10,3,6,1,7,8,6,8,9,10,7,4,3])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,8,6,5,7,9,7,8,3,4,5,1,6,4,9,6,5,7,8,3])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,6,0,1,2,4,3,5,6,7,0,9,5,10,3,1,7,8,6,4,6,7,9,3,5,8])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,6,0,1,2,4,3,5,6,7,0,9,5,10,3,1,7,8,6,4,6,7,9,5,3,8])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,6,4,8,7,7,8,9,3,4,1,5,6,9,6,5,7,8,4,3])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,6,4,7,8,7,8,9,3,4,1,6,5,9,6,5,7,8,3,4])])])])])])])]),
(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,6,0,1,2,4,3,0,5,6,7,9,5,10,3,6,1,7,8,4,6,7,8,9,3,5])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,0,2,5,4,3,1,0,5,6,0,1,2,4,3,0,5,6,7,9,5,10,3,6,1,7,8,4,6,7,8,9,5,3])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,7,3,0,6,4,4,9,10,3,1,6,7,8,6,3,8,10,9,4,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,4,8,7,7,9,8,3,4,1,5,6,9,5,6,7,8,4,3])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,7,3,0,6,4,4,9,10,3,1,6,7,8,6,3,8,10,9,4,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,4,7,8,7,9,8,3,4,1,6,5,9,5,6,7,8,3,4])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,8,7,3,9,7,8,3,5,4,6,1,4,9,6,7,5,3,8])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,8,4,6,7,7,8,9,3,5,1,4,6,9,6,5,4,8,7,3])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,4,0,6,7,4,9,10,3,1,6,7,8,6,5,7,9,8,3,4])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,8,4,6,7,7,9,8,3,5,1,4,6,9,5,6,4,8,7,3])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,4,0,1,2,4,7,3,6,0,5,9,5,10,3,1,7,6,8,3,6,8,10,5,9,7])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,4,0,1,2,4,3,5,6,0,7,9,5,10,3,1,7,6,8,7,6,8,10,5,9,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,8,7,5,9,7,8,3,5,4,6,1,4,9,6,7,5,3,8])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,3,4,0,6,7,4,9,10,3,1,6,7,8,6,7,8,10,9,3,4])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,8,3,7,9,7,8,3,5,4,1,6,4,9,6,7,5,8,3])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,3,8,6,7,9,7,8,3,1,4,5,6,4,9,6,8,5,7,3])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,4,0,6,7,4,9,10,3,1,6,7,8,6,5,7,9,8,4,3])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,5,8,6,7,9,7,8,3,1,4,5,6,4,9,6,8,5,7,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,8,5,7,9,7,8,3,5,4,1,6,4,9,6,7,5,8,3])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,3,4,0,6,7,4,9,10,3,1,6,7,8,6,7,8,10,9,4,3])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,4,0,1,2,4,7,3,6,5,0,9,5,10,3,1,7,8,6,3,6,8,10,5,7,9])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,4,0,1,2,4,3,5,6,7,0,9,5,10,3,1,7,8,6,7,6,8,10,5,3,9])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,6,8,4,7,7,8,9,3,4,5,1,6,9,6,5,7,4,8,3])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,6,7,4,8,7,8,9,3,4,6,1,5,9,6,5,7,3,8,4])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,0,2,3,3,4,1,0,5,4,0,1,2,4,8,0,7,6,5,9,5,10,3,6,1,7,8,3,6,8,10,9,5,7])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,4,0,1,2,4,3,0,5,6,7,9,5,10,3,6,1,7,8,8,6,9,10,7,5,3])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,7,3,6,0,4,4,9,10,3,1,7,6,8,6,3,8,10,4,9,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,8,4,7,7,9,8,3,4,5,1,6,9,5,6,7,4,8,3])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,7,4,8,7,9,8,3,4,6,1,5,9,5,6,7,3,8,4])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,7,3,6,0,4,4,9,10,3,1,7,6,8,6,3,8,10,4,9,7])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,8,6,4,7,7,8,9,3,5,4,1,6,9,6,5,4,7,8,3])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,7,8,3,9,7,8,3,5,6,4,1,4,9,6,7,3,5,8])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,4,6,0,7,4,9,10,3,1,7,6,8,6,5,7,9,3,8,4])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,8,6,4,7,7,9,8,3,5,4,1,6,9,5,6,4,7,8,3])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,4,0,1,2,4,7,3,0,6,5,9,5,10,3,1,6,7,8,3,6,8,10,9,5,7])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,4,0,1,2,4,3,5,0,6,7,9,5,10,3,1,6,7,8,7,6,8,10,9,5,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,7,8,5,9,7,8,3,5,6,4,1,4,9,6,7,3,5,8])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,3,4,6,0,7,4,9,10,3,1,7,6,8,6,7,8,10,3,9,4])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,3,8,7,9,7,8,3,5,1,4,6,4,9,6,7,8,5,3])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,3,6,8,7,9,7,8,3,1,5,4,6,4,9,6,8,7,5,3])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,5,6,8,7,9,7,8,3,1,5,4,6,4,9,6,8,7,5,3])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,4,6,0,7,4,9,10,3,1,7,6,8,6,5,7,9,4,8,3])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,5,8,7,9,7,8,3,5,1,4,6,4,9,6,7,8,5,3])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,3,4,6,0,7,4,9,10,3,1,7,6,8,6,7,8,10,4,9,3])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,0,2,5,3,4,1,0,5,4,0,1,2,4,7,3,6,5,0,9,5,10,3,1,7,8,6,3,6,8,10,5,7,9])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,4,0,1,2,4,3,5,6,7,0,9,5,10,3,1,7,8,6,7,6,8,10,3,5,9])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,6,8,7,4,7,8,9,3,4,5,6,1,9,6,5,7,4,3,8])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,6,7,8,4,7,8,9,3,4,6,5,1,9,6,5,7,3,4,8])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,4,0,2,3,3,4,1,0,5,4,0,1,2,4,8,0,7,6,5,9,5,10,3,6,1,7,8,3,6,8,10,9,5,7])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,4,0,2,3,4,3,1,0,5,4,0,1,2,4,8,0,6,5,7,9,5,10,3,6,1,7,8,3,6,8,10,7,9,5])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,8,7,4,7,9,8,3,4,5,6,1,9,5,6,7,4,3,8])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,7,3,6,4,0,4,9,10,3,1,7,8,6,6,3,8,10,4,7,9])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,7,8,4,7,9,8,3,4,6,5,1,9,5,6,7,3,4,8])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,7,3,6,4,0,4,9,10,3,1,7,8,6,6,3,8,10,4,7,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,8,6,7,4,7,8,9,3,5,4,6,1,9,6,5,4,7,3,8])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,7,3,8,9,7,8,3,5,6,1,4,4,9,6,7,3,8,5])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,8,6,7,4,7,9,8,3,5,4,6,1,9,5,6,4,7,3,8])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,4,6,7,0,4,9,10,3,1,7,8,6,6,5,7,9,3,4,8])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,4,0,2,5,3,4,1,0,5,4,0,1,2,4,7,3,0,6,5,9,5,10,3,1,6,7,8,3,6,8,10,9,5,7])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,4,0,1,2,4,3,5,0,6,7,9,5,10,3,1,6,7,8,7,6,8,10,9,3,5])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,7,5,8,9,7,8,3,5,6,1,4,4,9,6,7,3,8,5])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,3,4,6,7,0,4,9,10,3,1,7,8,6,6,7,8,10,3,4,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,3,6,7,8,9,7,8,3,1,5,6,4,4,9,6,8,7,3,5])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,3,7,8,9,7,8,3,5,1,6,4,4,9,6,7,8,3,5])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,5,6,7,8,9,7,8,3,1,5,6,4,4,9,6,8,7,3,5])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,5,0,2,4,0,4,6,3,5,1,0,1,2,5,3,4,6,7,0,4,9,10,3,1,7,8,6,6,5,7,9,4,3,8])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,5,7,8,9,7,8,3,5,1,6,4,4,9,6,7,8,3,5])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,5,0,2,4,0,4,5,3,5,1,0,1,2,5,3,4,6,7,0,4,9,10,3,1,7,8,6,6,7,8,10,4,3,9])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,4,0,2,5,3,4,1,0,5,4,0,1,2,4,7,3,6,0,5,9,5,10,3,1,7,6,8,3,6,8,10,5,9,7])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,4,0,2,5,4,3,1,0,5,4,0,1,2,4,3,5,6,0,7,9,5,10,3,1,7,6,8,7,6,8,10,3,9,5])])])])])])])])])])])])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked11 : verify 14 (pending ⟨1,1,[6, 6, 6, 9, 10, 15, 15, 15, 15]⟩) (fixed ⟨1,1,[6, 6, 6, 9, 10, 15, 15, 15, 15]⟩) cert11 = true := by
  decide +kernel

private lemma solved11 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨1,1,[6, 6, 6, 9, 10, 15, 15, 15, 15]⟩) (fixed ⟨1,1,[6, 6, 6, 9, 10, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked11 hi

private def cert12 : Tree :=
  .node 0 1 [(.node 1 2 [(.node 3 6 [(.node 3 8 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,8,6,7,3,9,4,6,5,7,3,8,7,9,8,3,4,5,6,1])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,8,6,3,7,9,4,6,5,7,8,3,7,9,8,3,4,5,1,6])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,6,8,7,3,9,4,6,7,5,3,8,7,9,8,3,5,4,6,1])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,6,8,3,7,9,4,6,7,5,8,3,7,9,8,3,5,4,1,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,8,3,7,9,6,5,7,4,8,3,7,8,9,3,4,5,1,6])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,5,3,2,0,1,0,2,5,8,6,3,7,9,6,5,4,7,8,3,7,8,9,3,5,4,1,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,8,7,3,9,6,5,7,4,3,8,7,8,9,3,4,5,6,1])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,5,3,2,0,1,0,2,5,8,6,7,3,9,6,5,4,7,3,8,7,8,9,3,5,4,6,1])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,2,5,4,3,5,2,0,1,0,2,5,3,6,7,8,9,6,5,8,7,3,4,7,8,9,3,1,4,6,5])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,8,3,6,7,9,4,6,5,8,7,3,7,9,8,3,4,1,5,6])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,3,8,7,9,6,5,7,8,4,3,7,8,9,3,4,1,5,6])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,5,3,2,0,1,0,2,5,8,3,6,7,9,6,5,4,8,7,3,7,8,9,3,5,1,4,6])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,6,7,8,3,9,4,6,7,3,5,8,7,9,8,3,5,6,4,1])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,6,3,8,7,9,4,6,7,8,5,3,7,9,8,3,5,1,4,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,7,8,3,9,6,5,7,3,4,8,7,8,9,3,4,6,5,1])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,3,4,2,0,1,0,2,4,3,6,7,8,9,4,6,8,7,3,5,7,9,8,3,1,5,6,4])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,2,5,4,3,5,2,0,1,0,2,5,3,6,8,7,9,6,5,8,7,4,3,7,8,9,3,1,4,5,6])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,2,4,3,5,2,0,1,0,2,5,3,8,6,7,9,6,5,8,4,7,3,7,8,9,3,1,5,4,6])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,3,7,8,9,6,5,7,8,3,4,7,8,9,3,4,1,6,5])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,3,4,2,0,1,0,2,4,3,8,6,7,9,4,6,8,5,7,3,7,9,8,3,1,4,5,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,2,5,4,5,3,2,0,1,0,2,5,6,7,3,8,9,6,5,7,3,8,4,7,8,9,3,4,6,1,5])])])])])])]),
(.node 4 7 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,5,2,6,3,4,2,0,1,0,2,4,3,6,8,7,9,4,6,8,7,5,3,7,9,8,3,1,5,4,6])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,2,5,6,4,3,2,0,1,0,2,4,6,7,3,8,9,4,6,7,3,8,5,7,9,8,3,5,6,1,4])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,5,2,6,4,3,2,0,1,0,2,4,6,3,7,8,9,4,6,7,8,3,5,7,9,8,3,5,1,6,4])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,4,6,7,8,9,6,5,8,7,3,4,7,8,9,3,1,4,6,5])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,4,6,8,7,9,6,5,8,7,4,3,7,8,9,3,1,4,5,6])])])])])])])]),
(.node 4 10 [(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,0,6,2,3,4,0,5,5,3,1,0,1,2,5,7,0,8,4,6,4,8,9,5,7,6,3,6,3,7,10,9,4,8,1])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,0,6,2,3,0,4,5,5,3,1,0,1,2,5,7,0,8,6,4,4,8,9,5,7,3,6,6,3,7,10,9,4,1,8])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,5,8,7,0,6,4,7,8,5,6,2,3,3,5,6,8,9,2,7,1])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,4,6,8,7,9,5,6,8,7,4,3,7,9,8,3,1,4,5,6])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,5,8,7,6,0,4,7,8,5,6,3,2,3,5,6,8,9,2,1,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,4,6,7,8,9,5,6,8,7,3,4,7,9,8,3,1,4,6,5])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 11 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,8,6,7,3,4,9,6,5,7,3,8,9,7,8,3,4,5,6,1])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,4,8,6,7,9,6,5,8,4,7,3,7,8,9,3,1,5,4,6])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,5,8,0,7,6,4,7,8,5,2,6,3,3,5,6,8,9,7,2,1])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,4,8,6,7,9,5,6,8,4,7,3,7,9,8,3,1,5,4,6])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,0,6,2,3,4,0,5,5,3,1,0,1,2,5,7,0,4,8,6,4,8,9,5,6,7,3,6,3,7,10,9,8,4,1])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,0,6,2,3,0,4,5,5,3,1,0,1,2,5,7,0,6,8,4,4,8,9,5,3,7,6,6,3,7,10,9,1,4,8])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,5,8,6,7,0,4,7,8,5,3,6,2,3,5,6,8,9,1,2,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,8,6,7,5,4,9,6,5,7,3,8,9,7,8,3,4,5,6,1])])])])])])])])])]),
(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 10 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,8,6,3,7,4,9,6,5,7,8,3,9,7,8,3,4,5,1,6])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,8,3,6,7,4,9,6,5,8,7,3,9,7,8,3,4,1,5,6])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,5,8,0,6,7,4,7,8,5,2,3,6,3,5,6,8,9,7,1,2])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,8,5,6,7,4,9,6,5,8,7,3,9,7,8,3,4,1,5,6])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,5,8,6,0,7,4,7,8,5,3,2,6,3,5,6,8,9,1,7,2])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,8,6,5,7,4,9,6,5,7,8,3,9,7,8,3,4,5,1,6])])])])])])])]),
(.node 4 9 [(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,0,6,2,3,4,0,5,5,3,1,0,1,2,5,7,0,4,6,8,4,8,9,5,6,3,7,6,3,7,10,9,8,1,4])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,0,6,2,3,0,4,5,5,3,1,0,1,2,5,7,0,6,4,8,4,8,9,5,3,6,7,6,3,7,10,9,1,8,4])])])])])])])])])])]),
(.node 3 7 [(.node 3 10 [(.node 4 6 [(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,6,4,8,7,9,6,5,7,8,4,3,7,8,9,3,4,1,5,6])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,6,4,7,8,9,6,5,7,8,3,4,7,8,9,3,4,1,6,5])])])])])])])]),
(.node 4 10 [(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,0,5,2,3,4,0,6,5,3,1,0,1,2,7,5,4,0,9,6,4,8,9,5,7,6,3,6,5,4,10,9,3,8,1])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,0,5,2,3,0,4,6,5,3,1,0,1,2,7,5,4,0,6,9,4,8,9,5,7,3,6,6,5,4,10,9,3,1,8])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,7,5,0,6,4,7,8,5,6,2,3,3,5,6,8,9,2,7,1])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,4,8,7,9,5,6,7,8,4,3,7,9,8,3,4,1,5,6])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,7,5,6,0,4,7,8,5,6,3,2,3,5,6,8,9,2,1,7])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,4,7,8,9,5,6,7,8,3,4,7,9,8,3,4,1,6,5])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,8,7,3,4,9,6,7,5,3,8,9,7,8,3,5,4,6,1])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,8,4,6,7,9,6,5,4,8,7,3,7,8,9,3,5,1,4,6])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,9,0,8,5,6,4,7,8,2,5,6,3,3,5,6,8,7,2,9,1])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,8,4,6,7,9,5,6,4,8,7,3,7,9,8,3,5,1,4,6])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,0,6,2,3,4,0,5,5,3,1,0,1,2,5,7,4,0,8,6,4,8,9,6,5,7,3,6,3,7,10,9,8,4,1])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,0,6,2,3,0,4,5,5,3,1,0,1,2,5,7,6,0,8,4,4,8,9,3,5,7,6,6,3,7,10,1,8,4,9])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,8,7,5,4,9,6,7,5,3,8,9,7,8,3,5,4,6,1])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,9,6,8,5,0,4,7,8,3,5,6,2,3,5,6,8,1,2,9,7])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,8,3,7,4,9,6,7,5,8,3,9,7,8,3,5,4,1,6])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 10 [(.node 5 10 [(.node 5 9 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,3,8,6,7,4,9,6,8,5,7,3,9,7,8,3,1,4,5,6])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,9,0,8,6,5,4,7,8,2,5,3,6,3,5,6,8,7,2,1,9])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 10 [(.node 5 10 [(.node 5 8 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,5,8,6,7,4,9,6,8,5,7,3,9,7,8,3,1,4,5,6])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,8,5,7,4,9,6,7,5,8,3,9,7,8,3,5,4,1,6])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,9,6,8,0,5,4,7,8,3,5,2,6,3,5,6,8,1,2,7,9])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [2,0,6,2,3,4,0,5,5,3,1,0,1,2,5,7,4,0,6,8,4,8,9,6,5,3,7,6,3,7,10,9,8,1,4])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,0,6,2,3,0,4,5,5,3,1,0,1,2,5,7,6,0,4,8,4,8,9,3,5,6,7,6,3,7,10,1,8,9,4])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,6,8,4,7,9,6,5,7,4,8,3,7,8,9,3,4,5,1,6])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,6,7,4,8,9,6,5,7,3,8,4,7,8,9,3,4,6,1,5])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,0,5,2,3,4,0,6,5,3,1,0,1,2,7,5,4,9,0,6,4,8,9,5,6,7,3,6,5,4,10,9,8,3,1])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,0,5,2,3,0,4,6,5,3,1,0,1,2,7,5,4,6,0,9,4,8,9,5,3,7,6,6,5,4,10,9,1,3,8])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,7,0,5,6,4,7,8,5,2,6,3,3,5,6,8,9,7,2,1])])])])])])]),
(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,8,4,7,9,5,6,7,4,8,3,7,9,8,3,4,5,1,6])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,7,4,8,9,5,6,7,3,8,4,7,9,8,3,4,6,1,5])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,7,6,5,0,4,7,8,5,3,6,2,3,5,6,8,9,1,2,7])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,8,6,4,7,9,6,5,4,7,8,3,7,8,9,3,5,4,1,6])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,7,8,3,4,9,6,7,3,5,8,9,7,8,3,5,6,4,1])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,0,7,5,6,4,7,8,2,5,6,3,3,5,6,8,7,2,9,1])])])])])])]),
(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,8,6,4,7,9,5,6,4,7,8,3,7,9,8,3,5,4,1,6])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,0,5,2,3,4,0,6,5,3,1,0,1,2,7,5,4,9,0,6,4,8,9,6,5,7,3,6,5,4,10,9,8,3,1])])])])])])]),
(.node 4 7 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,0,5,2,3,0,4,6,5,3,1,0,1,2,7,5,6,4,0,8,4,8,9,3,5,7,6,6,5,4,10,1,8,3,9])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,7,8,5,4,9,6,7,3,5,8,9,7,8,3,5,6,4,1])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,6,7,5,0,4,7,8,3,5,6,2,3,5,6,8,1,2,9,7])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,3,8,7,4,9,6,7,8,5,3,9,7,8,3,5,1,4,6])])])])])])]),
(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,3,6,8,7,4,9,6,8,7,5,3,9,7,8,3,1,5,4,6])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,5,6,8,7,4,9,6,8,7,5,3,9,7,8,3,1,5,4,6])])])])])])]),
(.node 4 9 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,9,0,6,8,5,4,7,8,2,3,5,6,3,5,6,8,7,1,2,9])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,5,8,7,4,9,6,7,8,5,3,9,7,8,3,5,1,4,6])])])])])])]),
(.node 4 8 [(.node 6 11 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,9,6,0,8,5,4,7,8,3,2,5,6,3,5,6,8,1,7,2,9])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,0,6,2,3,4,0,5,5,3,1,0,1,2,5,7,4,6,0,8,4,8,9,6,3,5,7,6,3,7,10,9,1,8,4])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,0,6,2,3,0,4,5,5,3,1,0,1,2,5,7,6,4,0,8,4,8,9,3,6,5,7,6,3,7,10,1,8,9,4])])])])])])])])])])]),
(.node 3 7 [(.node 3 9 [(.node 4 6 [(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 9 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,6,8,7,4,9,6,5,7,4,3,8,7,8,9,3,4,5,6,1])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 7 [(.node 7 10 [(.leaf [0,4,2,1,6,3,5,2,2,5,3,0,1,0,2,5,6,7,8,4,9,6,5,7,3,4,8,7,8,9,3,4,6,5,1])])])])])])])]),
(.node 4 9 [(.node 4 10 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 9 [(.leaf [2,0,5,2,3,4,0,6,5,3,1,0,1,2,7,5,4,9,6,0,4,8,9,5,6,3,7,6,5,4,10,9,8,1,3])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 8 10 [(.leaf [2,0,5,2,3,0,4,6,5,3,1,0,1,2,7,5,4,6,9,0,4,8,9,5,3,6,7,6,5,4,10,9,1,8,3])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,8,7,4,9,5,6,7,4,3,8,7,9,8,3,4,5,6,1])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,7,0,6,5,4,7,8,5,2,3,6,3,5,6,8,9,7,1,2])])])])])])])]),
(.node 4 7 [(.node 4 8 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,6,7,8,4,9,5,6,7,3,4,8,7,9,8,3,4,6,5,1])])])])])])]),
(.node 4 8 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,7,6,0,5,4,7,8,5,3,2,6,3,5,6,8,9,1,7,2])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 7 [(.node 7 8 [(.leaf [0,4,2,1,6,5,3,2,2,5,3,0,1,0,2,5,8,6,7,4,9,6,5,4,7,3,8,7,8,9,3,5,4,6,1])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,7,3,8,4,9,6,7,3,8,5,9,7,8,3,5,6,1,4])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,5,3,1,2,2,4,6,2,5,3,0,1,0,2,5,8,6,7,4,9,5,6,4,7,3,8,7,9,8,3,5,4,6,1])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 10 [(.node 8 9 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,0,7,6,5,4,7,8,2,5,3,6,3,5,6,8,7,2,1,9])])])])])])])]),
(.node 4 8 [(.node 4 10 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 9 [(.leaf [2,0,5,2,3,4,0,6,5,3,1,0,1,2,7,5,4,9,6,0,4,8,9,6,5,3,7,6,5,4,10,9,8,1,3])])])])])])]),
(.node 4 7 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,0,5,2,3,0,4,6,5,3,1,0,1,2,7,5,6,4,8,0,4,8,9,3,5,6,7,6,5,4,10,1,8,9,3])])])])])])])]),
(.node 4 7 [(.node 4 9 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 10 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,7,5,8,4,9,6,7,3,8,5,9,7,8,3,5,6,1,4])])])])])])]),
(.node 4 8 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,6,7,0,5,4,7,8,3,5,2,6,3,5,6,8,1,2,7,9])])])])])])])])])]),
(.node 3 8 [(.node 4 6 [(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 9 [(.node 5 9 [(.node 5 10 [(.node 7 8 [(.leaf [0,2,4,1,5,3,4,2,2,5,6,0,1,0,2,4,3,6,7,8,4,9,6,8,7,3,5,9,7,8,3,1,5,6,4])])])])])])]),
(.node 4 9 [(.node 6 9 [(.node 6 8 [(.node 5 8 [(.node 5 10 [(.node 7 9 [(.leaf [0,2,4,1,5,4,3,2,2,5,6,0,1,0,2,4,6,3,7,8,4,9,6,7,8,3,5,9,7,8,3,5,1,6,4])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 9 [(.node 5 9 [(.node 5 8 [(.node 7 8 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,5,6,7,8,4,9,6,8,7,3,5,9,7,8,3,1,5,6,4])])])])])])]),
(.node 4 9 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,0,6,7,5,4,7,8,2,3,5,6,3,5,6,8,7,1,2,9])])])])])])])]),
(.node 4 7 [(.node 4 10 [(.node 6 7 [(.node 6 8 [(.node 5 8 [(.node 5 9 [(.node 7 9 [(.leaf [0,4,3,1,2,2,4,3,2,5,6,0,1,0,2,4,6,5,7,8,4,9,6,7,8,3,5,9,7,8,3,5,1,6,4])])])])])])]),
(.node 4 8 [(.node 6 10 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [1,0,4,2,3,4,3,6,5,0,7,0,1,2,4,8,6,0,7,5,4,7,8,3,2,5,6,3,5,6,8,1,7,2,9])])])])])])])]),
(.node 4 8 [(.node 4 9 [(.node 6 8 [(.node 6 7 [(.node 5 7 [(.node 5 9 [(.node 8 10 [(.leaf [2,0,5,2,3,4,0,6,5,3,1,0,1,2,7,5,4,6,9,0,4,8,9,6,3,5,7,6,5,4,10,9,1,8,3])])])])])])]),
(.node 4 7 [(.node 6 9 [(.node 6 7 [(.node 5 7 [(.node 5 8 [(.node 9 10 [(.leaf [2,0,5,2,3,0,4,6,5,3,1,0,1,2,7,5,6,4,8,0,4,8,9,3,6,5,7,6,5,4,10,1,8,9,3])])])])])])])])])])])])])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked12 : verify 14 (pending ⟨1,2,[6, 6, 6, 9, 12, 15, 15, 15, 15]⟩) (fixed ⟨1,2,[6, 6, 6, 9, 12, 15, 15, 15, 15]⟩) cert12 = true := by
  decide +kernel

private lemma solved12 {L : Space} (h : Geometry L) (hi : Invariant L (pending ⟨1,2,[6, 6, 6, 9, 12, 15, 15, 15, 15]⟩) (fixed ⟨1,2,[6, 6, 6, 9, 12, 15, 15, 15, 15]⟩)) :
    Colorable L := verify_sound h checked12 hi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_0 : profiles 0 0 = [⟨0,0,[3, 6, 6, 6, 10, 15, 15, 15, 15]⟩,⟨0,0,[5, 6, 6, 6, 12, 15, 15, 15, 15]⟩] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_1 : profiles 0 1 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_2 : profiles 0 2 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_3 : profiles 0 3 = [⟨0,3,[6, 6, 6, 6, 10, 12, 15, 15, 15]⟩] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_4 : profiles 0 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_5 : profiles 0 5 = [⟨0,5,[0, 6, 6, 6, 12, 15, 15, 15, 15]⟩,⟨0,5,[5, 6, 6, 6, 10, 12, 15, 15, 15]⟩] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_6 : profiles 0 6 = [⟨0,6,[0, 6, 6, 6, 10, 15, 15, 15, 15]⟩,⟨0,6,[3, 6, 6, 6, 10, 12, 15, 15, 15]⟩] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers0_7 : profiles 0 7 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_0 : profiles 1 0 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_1 : profiles 1 1 = [⟨1,1,[0, 6, 6, 10, 15, 15, 15, 15, 15]⟩,⟨1,1,[6, 6, 6, 9, 10, 15, 15, 15, 15]⟩] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_2 : profiles 1 2 = [⟨1,2,[0, 6, 6, 12, 15, 15, 15, 15, 15]⟩,⟨1,2,[6, 6, 6, 9, 12, 15, 15, 15, 15]⟩] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_3 : profiles 1 3 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_4 : profiles 1 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_5 : profiles 1 5 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_6 : profiles 1 6 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers1_7 : profiles 1 7 = [⟨1,7,[0, 6, 6, 10, 12, 15, 15, 15, 15]⟩,⟨1,7,[6, 6, 6, 9, 10, 12, 15, 15, 15]⟩] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_0 : profiles 2 0 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_1 : profiles 2 1 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_2 : profiles 2 2 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_3 : profiles 2 3 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_4 : profiles 2 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_5 : profiles 2 5 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_6 : profiles 2 6 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers2_7 : profiles 2 7 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_0 : profiles 3 0 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_1 : profiles 3 1 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_2 : profiles 3 2 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_3 : profiles 3 3 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_4 : profiles 3 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_5 : profiles 3 5 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_6 : profiles 3 6 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers3_7 : profiles 3 7 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_0 : profiles 4 0 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_1 : profiles 4 1 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_2 : profiles 4 2 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_3 : profiles 4 3 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_4 : profiles 4 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_5 : profiles 4 5 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_6 : profiles 4 6 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers4_7 : profiles 4 7 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_0 : profiles 5 0 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_1 : profiles 5 1 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_2 : profiles 5 2 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_3 : profiles 5 3 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_4 : profiles 5 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_5 : profiles 5 5 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_6 : profiles 5 6 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers5_7 : profiles 5 7 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_0 : profiles 6 0 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_1 : profiles 6 1 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_2 : profiles 6 2 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_3 : profiles 6 3 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_4 : profiles 6 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_5 : profiles 6 5 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_6 : profiles 6 6 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers6_7 : profiles 6 7 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_0 : profiles 7 0 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_1 : profiles 7 1 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_2 : profiles 7 2 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_3 : profiles 7 3 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_4 : profiles 7 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_5 : profiles 7 5 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_6 : profiles 7 6 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private lemma covers7_7 : profiles 7 7 = [] := by decide +kernel

private lemma closeProfile {p : Profile} {L : Space} (h : Geometry L)
    (hq : p.quadHigh < 8) (hr : p.inner < 8)
    (hp : p ∈ profiles p.quadHigh p.inner)
    (hi : Invariant L (pending p) (fixed p)) : Colorable L := by
  obtain ⟨q,r,rs⟩ := p
  change q < 8 at hq
  change r < 8 at hr
  change (⟨q,r,rs⟩ : Profile) ∈ profiles q r at hp
  interval_cases q <;> interval_cases r <;>
    simp only [covers0_0,covers0_1,covers0_2,covers0_3,covers0_4,covers0_5,covers0_6,covers0_7,covers1_0,covers1_1,covers1_2,covers1_3,covers1_4,covers1_5,covers1_6,covers1_7,covers2_0,covers2_1,covers2_2,covers2_3,covers2_4,covers2_5,covers2_6,covers2_7,covers3_0,covers3_1,covers3_2,covers3_3,covers3_4,covers3_5,covers3_6,covers3_7,covers4_0,covers4_1,covers4_2,covers4_3,covers4_4,covers4_5,covers4_6,covers4_7,covers5_0,covers5_1,covers5_2,covers5_3,covers5_4,covers5_5,covers5_6,covers5_7,covers6_0,covers6_1,covers6_2,covers6_3,covers6_4,covers6_5,covers6_6,covers6_7,covers7_0,covers7_1,covers7_2,covers7_3,covers7_4,covers7_5,covers7_6,covers7_7,
      List.mem_cons, List.not_mem_nil, or_false] at hp
  · rcases hp with hp | hp
    · cases hp; exact solved3 h hi
    · cases hp; exact solved5 h hi
  · cases hp; exact solved6 h hi
  · rcases hp with hp | hp
    · cases hp; exact solved1 h hi
    · cases hp; exact solved4 h hi
  · rcases hp with hp | hp
    · cases hp; exact solved0 h hi
    · cases hp; exact solved2 h hi
  · rcases hp with hp | hp
    · cases hp; exact solved8 h hi
    · cases hp; exact solved11 h hi
  · rcases hp with hp | hp
    · cases hp; exact solved9 h hi
    · cases hp; exact solved12 h hi
  · rcases hp with hp | hp
    · cases hp; exact solved7 h hi
    · cases hp; exact solved10 h hi

private lemma initialInvariant {L : Space} (h : Geometry L) (p : Profile)
    (hsize : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 4)
    (hquad : ∀ b ∈ L, b.card = 4 → b = qBlock p)
    (hpair : ∀ b ∈ L, b.card = 2 → b ∈ (pEdges p).map pairBlock)
    (hfix : ∀ b ∈ fixed p, b ∈ L) :
    Invariant L (pending p) (fixed p) := by
  have pairFix (i j : P) (hne : i ≠ j) :
      pairAt p i j = true ↔ ({i,j} : Block) ∈ (pEdges p).map pairBlock := by
    constructor
    · intro ht
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨edge_mem.mpr hl,ht⟩,rfl⟩
      · exact List.mem_map.mpr ⟨(j,i),List.mem_filter.mpr
          ⟨edge_mem.mpr hl,(pairAt_comm p j i).trans ht⟩,pair_comm j i⟩
    · rintro hd
      obtain ⟨⟨x,y⟩,hxy,he⟩ := List.mem_map.mp hd
      obtain ⟨hxy,hAt⟩ := List.mem_filter.mp hxy
      have hxi : x = i ∨ x = j := by
        have hx : x ∈ ({x,y} : Block) := by simp
        change ({x,y} : Block) = {i,j} at he
        simpa [he] using hx
      have hyi : y = i ∨ y = j := by
        have hy : y ∈ ({x,y} : Block) := by simp
        change ({x,y} : Block) = {i,j} at he
        simpa [he] using hy
      have hne' := ne_of_lt (edge_mem.mp hxy)
      rcases hxi with hxi | hxi <;> rcases hyi with hyi | hyi <;> subst x <;> subst y
      · exact (hne' rfl).elim
      · exact hAt
      · exact (pairAt_comm p i j).trans hAt
      · exact (hne' rfl).elim
  refine ⟨?_,?_⟩
  · intro i j hij ha b hb hs
    obtain ⟨hf,hq⟩ := (pending_active p hij).mp ha
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hq ⟨(mem_filter.mp hs.1).2,(mem_filter.mp hs.2).2⟩
    · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hb
      have hne := ne_of_lt (edge_mem.mp (List.mem_filter.mp hxy).1)
      have he := eq_of_subset_of_card_le
        (insert_subset hs.1 (singleton_subset_iff.mpr hs.2))
        (by rw [card_pair hij]; exact (card_pair hne).le)
      have hT := (pairFix i j hij).mpr (he.symm ▸ List.mem_map.mpr ⟨(x,y),hxy,rfl⟩)
      simp [hf] at hT
  · intro b hb
    have hs := hsize b hb
    rcases (show b.card = 2 ∨ b.card = 3 ∨ b.card = 4 by omega) with h2 | h3 | h4
    · exact Or.inl (List.mem_cons_of_mem _ (hpair b hb h2))
    · by_cases hm : b ∈ fixed p
      · exact Or.inl hm
      refine Or.inr ⟨h3,?_⟩
      intro i hi j hj hij
      have hup := insert_subset hi (singleton_subset_iff.mpr hj)
      apply (pending_active p hij).mpr
      constructor
      · cases hp : pairAt p i j with
        | false => rfl
        | true =>
          have hpf := (pairFix i j hij).mp hp
          have hdone := List.mem_cons_of_mem (qBlock p) hpf
          exact (hm ((two_force h hb (hfix _ hdone) (card_pair hij) hup (subset_refl _)).symm ▸ hdone)).elim
      · intro hIn
        have hdone : qBlock p ∈ fixed p := List.mem_cons_self
        have hii : i ∈ qBlock p := mem_filter.mpr ⟨mem_univ _,hIn.1⟩
        have hjj : j ∈ qBlock p := mem_filter.mpr ⟨mem_univ _,hIn.2⟩
        have hsub := insert_subset hii (singleton_subset_iff.mpr hjj)
        exact hm ((two_force h hb (hfix _ hdone) (card_pair hij) hup hsub).symm ▸ hdone)
    · exact Or.inl (by simp [fixed,hquad b hb h4])

set_option maxHeartbeats 3000000 in
private lemma certify {L : Space} (h : Frame L) (hc : CriticalCore L L)
    (hh : (highPoints L).card = 3) (hobs : RecoloringObstruction L)
    (v : P) (hv : deg L v = 8) (hq : ((L.filter fun b => b.card = 4)).card = 1)
    (he21 : (E2 L).card = 21) : False := by
  classical
  let H := highPoints L
  have hvH : v ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have h2 : (H.erase v).card = 2 := by rw [card_erase_of_mem hvH,hh]
  obtain ⟨y,z,hyz,hyzSet⟩ := card_eq_two.mp h2
  have hyE : y ∈ H.erase v := hyzSet.symm ▸ mem_insert_self _ _
  have hzE : z ∈ H.erase v := hyzSet.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hvy : v ≠ y := Ne.symm (mem_erase.mp hyE).1
  have hvz : v ≠ z := Ne.symm (mem_erase.mp hzE).1
  have hyH : y ∈ H := mem_of_mem_erase hyE
  have hzH : z ∈ H := mem_of_mem_erase hzE
  have hH : H = {v,y,z} := by rw [← hyzSet,insert_erase hvH]
  obtain ⟨Q,hQ⟩ := card_eq_one.mp hq
  have hQQ : Q ∈ L.filter (fun b => b.card = 4) := hQ.symm ▸ mem_singleton_self Q
  have hQL : Q ∈ L := (mem_filter.mp hQQ).1
  have hQ4 : Q.card = 4 := (mem_filter.mp hQQ).2
  let a (w : P) : Bool := decide (w ∈ neighbors L v)
  let b (w : P) : Bool := decide (w ∈ neighbors L y)
  let c (w : P) : Bool := decide (w ∈ neighbors L z)
  let av : Bool := decide (v ∈ Q)
  let ay : Bool := decide (y ∈ Q)
  let az : Bool := decide (z ∈ Q)
  let code (w : P) := bits (a w) (b w) (c w) + (if decide (w ∈ Q) then 0 else 8)
  let ins := (Q \ H).toList.mergeSort fun i j => decide (code i ≤ code j)
  let outs := ((univ : Block) \ (Q ∪ H)).toList.mergeSort fun i j => decide (code i ≤ code j)
  have hInPerm : ins.Perm (Q \ H).toList := List.mergeSort_perm _ _
  have hOutPerm : outs.Perm ((univ : Block) \ (Q ∪ H)).toList := List.mergeSort_perm _ _
  have hIn (w : P) : w ∈ ins ↔ w ∈ Q ∧ w ∉ H := by
    rw [hInPerm.mem_iff,mem_toList,mem_sdiff]
  have hOut (w : P) : w ∈ outs ↔ w ∉ Q ∧ w ∉ H := by
    rw [hOutPerm.mem_iff,mem_toList,mem_sdiff]
    simp
  let tailPts := ins ++ outs
  let order : List P := [v,y,z] ++ tailPts
  have hinLen : ins.length = 4 - (Q ∩ H).card := by
    rw [hInPerm.length_eq,length_toList,card_sdiff,hQ4]
    simp [inter_comm]
  have houtLen : outs.length = 12 - (Q ∪ H).card := by
    rw [hOutPerm.length_eq,length_toList,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hpart := card_union_add_card_inter Q H
  have hinLe : (Q ∩ H).card ≤ 4 := (card_le_card inter_subset_left).trans_eq hQ4
  have houtLe : (Q ∪ H).card ≤ 12 := (card_le_univ _).trans_eq (Fintype.card_fin 12)
  have htail : tailPts.length = 9 := by
    rw [List.length_append]
    change H.card = 3 at hh
    omega
  have hlen : order.length = 12 := by simp [order,htail]
  have hnTail : tailPts.Nodup := List.nodup_append.mpr
    ⟨hInPerm.nodup_iff.mpr (nodup_toList _),hOutPerm.nodup_iff.mpr (nodup_toList _),
      fun i hi j hj he => (hOut j |>.mp hj).1 (he ▸ (hIn i |>.mp hi).1)⟩
  have hnOrder : order.Nodup := List.nodup_append.mpr
    ⟨by simp [hvy,hvz,hyz], hnTail, by
      intro i hi j hj he
      have hiH : i ∈ H := by simpa [hH] using hi
      rcases List.mem_append.mp hj with hj | hj
      · exact (hIn j |>.mp hj).2 (he ▸ hiH)
      · exact (hOut j |>.mp hj).2 (he ▸ hiH)⟩
  let label (i : P) : P := order[i.val]'(by rw [hlen]; exact i.isLt)
  have hli : Function.Injective label := by
    intro i j hij
    exact Fin.ext (hnOrder.getElem_inj_iff.mp hij)
  let e : P ≃ P := Equiv.ofBijective label ⟨hli,Finite.surjective_of_injective hli⟩
  have he0 : e 0 = v := rfl
  have he1 : e 1 = y := rfl
  have he2 : e 2 = z := rfl
  have high_index (i : P) (hi : isHigh i = true) : i = 0 ∨ i = 1 ∨ i = 2 := by
    have hr : i.val < 3 := of_decide_eq_true hi
    have he : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    exact he.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  have high_iff (i : P) : isHigh i = true ↔ e i ∈ H := by
    constructor
    · intro hi
      rcases high_index i hi with rfl | rfl | rfl
      · exact he0 ▸ hvH
      · exact he1 ▸ hyH
      · exact he2 ▸ hzH
    · intro hi
      rw [hH] at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with hi | hi | hi
      · simp [e.injective (hi.trans he0.symm),isHigh]
      · simp [e.injective (hi.trans he1.symm),isHigh]
      · simp [e.injective (hi.trans he2.symm),isHigh]
  let qcode := bits av ay az
  let rcode := bits (decide (y ∈ neighbors L v)) (decide (z ∈ neighbors L v))
    (decide (z ∈ neighbors L y))
  let p : Profile := ⟨qcode,rcode,tailPts.map code⟩
  have row_spec (i : P) (hi : isHigh i = false) :
      p.rows[i.val-3]?.getD 8 = code (e i) := by
    have hin : 3 ≤ i.val := by
      by_contra! hn
      have : isHigh i = true := decide_eq_true hn
      simp [hi] at this
    have hget := List.getElem?_append_right (l₁ := [v,y,z]) (l₂ := tailPts) (i := i.val) (by simpa using hin)
    have hget0 : order[i.val]? = some (e i) := List.getElem?_eq_getElem _
    have hget1 : tailPts[i.val-3]? = some (e i) := hget.symm.trans hget0
    change ((tailPts.map code)[i.val-3]?).getD 8 = _
    simp [List.getElem?_map,hget1]
  have quad_spec (i : P) : quadAt p i = decide (e i ∈ Q) := by
    cases hi : isHigh i with
    | false =>
      simp only [quadAt,hi,Bool.false_eq_true,if_false,row_spec i hi]
      exact bits_quad _ _ _ _
    | true =>
      rcases high_index i hi with rfl | rfl | rfl
      · change (bits av ay az).testBit 0 = _
        simpa only [he0] using pure_zero av ay az
      · change (bits av ay az).testBit 1 = _
        simpa only [he1] using pure_one av ay az
      · change (bits av ay az).testBit 2 = _
        simpa only [he2] using pure_two av ay az
  have neighbor_sub (w : P) (hw : w ∉ H) : neighbors L w ⊆ H := by
    intro v' hv'
    obtain ⟨hne,he⟩ := degree_of_neigh hv'
    obtain ⟨u,hu,hue⟩ := CriticalCore.vertex_cover hc _
      (mem_filter.mpr ⟨he,card_pair hne⟩)
    rcases (show u = w ∨ u = v' by simpa using hue) with eq | eq
    · exact (hw (eq ▸ hu)).elim
    · exact eq ▸ hu
  have pair_sym (i j : P) : decide (e i ∈ neighbors L (e j)) =
      decide (e j ∈ neighbors L (e i)) := by
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (neigh_sym (i := e i) (j := e j)))
  have mixed (i j : P) (hi : isHigh i = true) (hj : isHigh j = false) :
      pairAt p i j = decide (e j ∈ neighbors L (e i)) := by
    have hij : i ≠ j := by rintro rfl; simp_all
    simp only [pairAt,beq_iff_eq,hij,if_false,hi,hj,if_true,Bool.false_eq_true,row_spec j hj]
    rcases high_index i hi with rfl | rfl | rfl
    · exact (bit_zero _ _ _ _).trans (by simp only [a,he0])
    · exact (bit_one _ _ _ _).trans (by simp only [b,he1])
    · exact (bit_two _ _ _ _).trans (by simp only [c,he2])
  have inner01 : pairAt p 0 1 = decide (e 1 ∈ neighbors L (e 0)) := by
    change rcode.testBit 0 = _
    rw [he0,he1]
    exact pure_zero _ _ _
  have inner02 : pairAt p 0 2 = decide (e 2 ∈ neighbors L (e 0)) := by
    change rcode.testBit 1 = _
    rw [he0,he2]
    exact pure_one _ _ _
  have inner12 : pairAt p 1 2 = decide (e 2 ∈ neighbors L (e 1)) := by
    change rcode.testBit 2 = _
    rw [he1,he2]
    exact pure_two _ _ _
  have pair_spec (i j : P) : pairAt p i j = decide (e j ∈ neighbors L (e i)) := by
    by_cases he : i = j
    · subst j
      simp [pairAt,neighbors]
    cases hi : isHigh i <;> cases hj : isHigh j
    · have hn : e j ∉ neighbors L (e i) := by
        intro hn
        have hiH : e i ∉ H := fun h => by have := (high_iff i).mpr h; simp [hi] at this
        have hjH : e j ∉ H := fun h => by have := (high_iff j).mpr h; simp [hj] at this
        exact hjH (neighbor_sub _ hiH hn)
      simp [pairAt,he,hi,hj,hn]
    · exact (pairAt_comm p i j).trans ((mixed j i hj hi).trans (pair_sym i j))
    · exact mixed i j hi hj
    · rcases high_index i hi with rfl | rfl | rfl <;> rcases high_index j hj with rfl | rfl | rfl
      all_goals first | exact (he rfl).elim | exact inner01 | exact inner02 | exact inner12 |
        rw [pairAt_comm, pair_sym _ _]; first | exact inner01 | exact inner02 | exact inner12
  have nbrCount (i : P) : nDeg p i = deg (E2 L) (e i) := by
    rw [nDeg]
    simp_rw [pair_spec]
    rw [transportCount e (fun j => decide (j ∈ neighbors L (e i)))]
    simpa only [decide_eq_true_eq,neighbors,mem_filter,mem_univ,true_and] using
      (g2_nbr_card_eq_deg (S' := L) (e i))
  have degQ (w : P) : deg ((L.filter fun b => b.card = 4)) w = (decide (w ∈ Q)).toNat := by
    rw [hQ]
    by_cases hw : w ∈ Q <;> simp [deg,inc,filter_singleton,hw]
  have degree_spec (i : P) : tDeg p i = deg L (e i) := by
    have he := frame_degree h (e i)
    change 2 * deg L (e i) + deg ((L.filter fun b => b.card = 4)) (e i) = _ at he
    rw [degQ] at he
    rw [tDeg,nbrCount,quad_spec]
    omega
  have hP4 : (points.filter (quadAt p)).length = 4 := by
    rw [show quadAt p = fun i => decide (e i ∈ Q) from funext quad_spec,
      transportCount e (fun i => decide (i ∈ Q))]
    simpa using hQ4
  have qMap : (qBlock p).map e.toEmbedding = Q := by
    ext w
    simp [qBlock,mem_map_equiv,quad_spec]
  have renamed_pairs (d : Block) :
      d ∈ (pEdges p).map pairBlock ↔ d.map e.toEmbedding ∈ E2 L := by
    constructor
    · intro hd
      obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp hd
      obtain ⟨hij,hp⟩ := List.mem_filter.mp hp
      have hne : i ≠ j := ne_of_lt (edge_mem.mp hij)
      have hd := (mem_filter.mp (show e j ∈ neighbors L (e i) from
        of_decide_eq_true ((pair_spec i j).symm.trans hp))).2.2
      simpa [pairBlock,map_insert] using hd
    · intro hd
      have hcard := (mem_filter.mp hd).2
      rw [card_map] at hcard
      obtain ⟨i,j,hij,hdEq⟩ := card_eq_two.mp hcard
      subst d
      have hb : ({e i,e j} : Block) ∈ E2 L := by simpa [map_insert] using hd
      have hh' : e j ∈ neighbors L (e i) :=
        mem_filter.mpr ⟨mem_univ _,fun he => hij (e.injective he).symm,hb⟩
      have hbit : pairAt p i j = true := (pair_spec i j).trans (decide_eq_true hh')
      rcases lt_or_gt_of_ne hij with hl | hl
      · exact List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨edge_mem.mpr hl,hbit⟩,rfl⟩
      · exact List.mem_map.mpr ⟨(j,i),List.mem_filter.mpr ⟨edge_mem.mpr hl,
          (pairAt_comm p j i).trans hbit⟩,pair_comm j i⟩
  have pCount : (pEdges p).length = 21 := by
    have hs : (pEdges p).Sublist edges := List.filter_sublist
    have hn : ((pEdges p).map pairBlock).Nodup :=
      (hs.map pairBlock).nodup (by decide : (edges.map pairBlock).Nodup)
    rw [← List.length_map (f := pairBlock) (as := pEdges p),
      ← List.toFinset_card_of_nodup hn,← he21]
    refine card_bij (fun b _ => b.map e.toEmbedding) ?_ (fun _ _ _ _ he => map_injective _ he) ?_
    · intro d hd
      exact (renamed_pairs d).mp (List.mem_toFinset.mp hd)
    · intro d hd
      have hmap : (d.map e.symm.toEmbedding).map e.toEmbedding = d := by simp [map_map]
      exact ⟨d.map e.symm.toEmbedding,List.mem_toFinset.mpr
        ((renamed_pairs _).mpr (hmap.symm ▸ hd)),hmap⟩
  have hgood : good p = true := by
    simp only [good,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨⟨⟨⟨by rw [degree_spec,he0,hv],pCount⟩,hP4⟩,?_⟩,?_⟩
    · intro i _
      simp only [degree_spec,nbrCount,quad_spec]
      refine ⟨?_,?_⟩
      · have ht := frame_degree h (e i)
        change 2 * deg L (e i) + deg ((L.filter fun b => b.card = 4)) (e i) = _ at ht
        simpa [degQ] using ht
      · by_cases hi : isHigh i = true
        · simp only [hi,if_true,decide_eq_true_eq]
          exact ⟨(mem_filter.mp ((high_iff i).mp hi)).2,CriticalCore.degree_le hc _⟩
        · have hN : e i ∉ H := fun hh => hi ((high_iff i).mpr hh)
          simp only [hi,Bool.false_eq_true,if_false,decide_eq_true_eq]
          by_contra! hn
          exact hN (mem_filter.mpr ⟨mem_univ _,hn⟩)
    · intro i _ j _
      by_cases hp : pairAt p i j = true
      · have hn : e j ∈ neighbors L (e i) := of_decide_eq_true ((pair_spec i j).symm.trans hp)
        obtain ⟨hne,he⟩ := degree_of_neigh hn
        have hr := E19H4H1Kempe.kempe_rule1_fin12 L L (Frame.size h) (Frame.linear h)
          (Frame.cover h) (subset_refl _) (CriticalCore.uncolorable hc)
          (CriticalCore.erase_colorable hc) hne he
        have hcommon := hobs.2 (e i) (e j) hne he
        simp only [pairOK,hp,if_true,degree_spec,quad_spec,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨⟨⟨?_,hr.1⟩,?_⟩,?_⟩
        · by_cases hi : e i ∈ Q <;> by_cases hj : e j ∈ Q <;> simp [hi,hj]
          exact not_both_quad h hQL hQ4 hn hi hj
        · by_cases hi : deg L (e i) = 8 <;> by_cases hj : deg L (e j) = 6 <;> simp [hi,hj]
          obtain ⟨R,hR,hR4,hPt⟩ := E19TightEightSix.tight_edge_meets_quad h hc hne he hi hj
          have hrQ : R ∈ (L.filter fun b => b.card = 4) := mem_filter.mpr ⟨hR,hR4⟩
          rw [hQ,mem_singleton] at hrQ
          exact hrQ ▸ hPt
        · simp only [pair_spec]
          rw [transportCount e (fun k => decide (k ∈ neighbors L (e i)) &&
            decide (k ∈ neighbors L (e j)) && decide (deg L k < 26 - (deg L (e i) + deg L (e j))))]
          convert hcommon using 1
          congr 1
          ext k
          simp
      · simp [pairOK,hp]
  have allowed (w : P) (hw : w ∉ H) :
      (w ∈ Q → code w ∈ insideCodes qcode) ∧
      (w ∉ Q → code w ∈ outsideCodes) := by
    have hd := frame_degree h w
    change 2 * deg L w + deg ((L.filter fun b => b.card = 4)) w = _ at hd
    have hN : (neighbors L w).card = deg (E2 L) w := g2_nbr_card_eq_deg w
    rw [degQ,← hN] at hd
    have hcard := card_code hvy hvz hyz (hH ▸ neighbor_sub w hw)
    have hcard' : (neighbors L w).card = (a w).toNat + (b w).toNat + (c w).toNat := by
      simpa only [a,b,c,neigh_sym (i := v) (j := w),neigh_sym (i := y) (j := w),
        neigh_sym (i := z) (j := w)] using hcard
    rw [hcard'] at hd
    constructor
    · intro hwq
      have hdp : ((a w).toNat + (b w).toNat + (c w).toNat) % 2 = 0 := by
        simp [hwq] at hd
        omega
      simp only [code,hwq,decide_true,if_true,add_zero,qcode]
      apply inside_mem _ _ _ _ _ _ hdp
      · intro ha
        exact decide_eq_false (fun hqv => not_both_quad h hQL hQ4 (of_decide_eq_true ha) hqv hwq)
      · intro hb
        exact decide_eq_false (fun hqy => not_both_quad h hQL hQ4 (of_decide_eq_true hb) hqy hwq)
      · intro hc'
        exact decide_eq_false (fun hqz => not_both_quad h hQL hQ4 (of_decide_eq_true hc') hqz hwq)
    · intro hwq
      have hdp : ((a w).toNat + (b w).toNat + (c w).toNat) % 2 = 1 := by
        simp [hwq] at hd
        omega
      simpa [code,hwq] using outside_mem _ _ _ hdp
  have hnum : numberInside qcode = ins.length := by
    rw [numberInside,hinLen]
    have hC := card_code hvy hvz hyz (show Q ∩ H ⊆ {v,y,z} from hH ▸ inter_subset_right)
    simp only [mem_inter,hvH,hyH,hzH,and_true] at hC
    rw [hC]
    exact congrArg (4 - ·) (bits_count av ay az)
  have hnumout : 9 - numberInside qcode = outs.length := by
    rw [hnum]
    have ht : ins.length + outs.length = 9 := by simpa only [tailPts,List.length_append] using htail
    omega
  have hp : p ∈ profiles p.quadHigh p.inner := by
    apply List.mem_filter.mpr
    refine ⟨?_,hgood⟩
    change p ∈ (rowsFrom (insideCodes qcode) (numberInside qcode) 0).flatMap _
    refine List.mem_flatMap.mpr ⟨ins.map code,?_,?_⟩
    · rw [hnum,← List.length_map (f := code) (as := ins)]
      exact in_rowsFrom 0 (sortedKey code _) (by
        intro n hn
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
        exact (allowed i ((hIn i).mp hi).2).1 ((hIn i).mp hi).1) (by simp)
    · refine List.mem_map.mpr ⟨outs.map code,?_,?_⟩
      · rw [hnumout,← List.length_map (f := code) (as := outs)]
        exact in_rowsFrom 0 (sortedKey code _) (by
          intro n hn
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
          exact (allowed i ((hOut i).mp hi).2).2 ((hOut i).mp hi).1) (by simp)
      · simp [p,tailPts]
  have hg := rename_geometry e h
  have hinv : Invariant (renamed e L) (pending p) (fixed p) := by
    refine initialInvariant hg p ?_ ?_ ?_ ?_
    · intro d hd
      have hdL := (rename_mem e L d).mp hd
      simpa using And.intro (Frame.size h _ hdL) (Frame.size_le h _ hdL)
    · intro d hd h4
      have hdQ : d.map e.toEmbedding ∈ (L.filter fun b => b.card = 4) := mem_filter.mpr
        ⟨(rename_mem e L d).mp hd,by simpa⟩
      rw [hQ,mem_singleton] at hdQ
      exact map_injective _ (hdQ.trans qMap.symm)
    · intro d hd h2
      exact (renamed_pairs d).mpr (mem_filter.mpr ⟨(rename_mem e L d).mp hd,by simpa⟩)
    · intro d hd
      apply (rename_mem e L d).mpr
      rcases List.mem_cons.mp hd with rfl | hd
      · exact qMap.symm ▸ hQL
      · exact (mem_filter.mp ((renamed_pairs d).mp hd)).1
  exact CriticalCore.uncolorable hc
    (rename_color e (closeProfile hg (bits_lt _ _ _) (bits_lt _ _ _) hp hinv))

end EightFull

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro L S h hc _ hh hobs hex hSL _ _ hq _ he21
  subst S
  obtain ⟨v,hv⟩ := hex
  exact EightFull.certify h hc hh hobs v hv hq he21
