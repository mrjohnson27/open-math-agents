import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! Pairing disjoint large blocks and completing the three two-point stars. -/

open private Block Space Frame CriticalCore E2 L3 highPoints inc deg volume
  IsProper Colorable Frame.size Frame.linear Frame.size_le Frame.cover Frame.support_full Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.vertex_cover CriticalCore.high_degree_sum_pairs
  counts space_card_eq_E2_add_L3 deg_eq_E2_add_L3 deg_E2_add_two_L3_le_11
  sum_pairs_in_subset g2_nbr_card_eq_deg neighbors pairwiseDisjoint_inc_erase sum_inc_card_sub_one_le_11
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
open private used used_inj free free_spec pair_mem_of_neighbor
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
open private fiber hits pairs hit_count hit_le_of_incidence singleton_hall
  cross cross_repr cross_edge cross_sub end_eq inc_pair_repr two_small inc_partition
  cover_pair_inter degree_mono two_fiber support_two_le inner inner_small
  insert_pair_color cross_disjoint cross_inner_disjoint
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

namespace E19HigherThreeStars

private lemma count_hits (P : Space) (W : Block) :
    hits P W = ∑ w ∈ W, deg P w := by
  symm
  calc
    _ = ∑ w ∈ W, ∑ b ∈ P, (if w ∈ b then 1 else 0) :=
      sum_congr rfl fun _ _ => card_filter _ _
    _ = ∑ b ∈ P, ∑ w ∈ W, (if w ∈ b then 1 else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      rw [← card_filter]
      congr 1
      ext w
      simp [and_comm]

private lemma restricted_fiber {P : Space} {c : Block → Fin 12}
    {J : Block} (i : Fin 12) (hp : IsProper P c)
    (hJ : ∀ b ∈ fiber P c i, ∃ u ∈ J, u ∈ b) : (fiber P c i).card ≤ J.card := by
  let f (b : Block) := if hb : b ∈ fiber P c i then (hJ b hb).choose else 0
  have hf (b : Block) (hb : b ∈ fiber P c i) : f b ∈ J ∧ f b ∈ b := by
    simp only [f, dif_pos hb]
    exact (hJ b hb).choose_spec
  apply card_le_card_of_injOn f (fun b hb => (hf b hb).1)
  intro b hb a ha h
  obtain ⟨hbP,hbi⟩ := mem_filter.mp (mem_coe.mp hb)
  obtain ⟨haP,hai⟩ := mem_filter.mp (mem_coe.mp ha)
  by_contra hne
  exact hp b hbP a haP hne ⟨_, mem_inter.mpr
    ⟨(hf b (mem_coe.mp hb)).2, h.symm ▸ (hf a (mem_coe.mp ha)).2⟩⟩ (hbi.trans hai.symm)

private lemma fiber_bounds {K : Space} {c : Block → Fin 12} {i : Fin 12}
    {W : Block} (hsize : ∀ b ∈ K, b.card ≤ 4) (h2 : (fiber K c i).card ≤ 2) :
    ∃ x y : ℕ, x ≤ 4 ∧ y ≤ 4 ∧
      ((fiber K c i).card ≤ 1 → y = 0) ∧
      hits (fiber K c i) W = x+y ∧ pairs (fiber K c i) W = x*(x-1)+y*(y-1) := by
  let F := fiber K c i
  have hi (b : Block) (hb : b ∈ F) : (b ∩ W).card ≤ 4 :=
    (card_le_card inter_subset_left).trans (hsize b (mem_filter.mp hb).1)
  by_cases hn : F.Nonempty
  · obtain ⟨b,hb⟩ := hn
    have hc := card_erase_add_one hb
    by_cases hm : (F.erase b).Nonempty
    · obtain ⟨a,ha⟩ := hm
      have he : F.erase b = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by
        rw [card_singleton]
        change F.card ≤ 2 at h2
        omega)).symm
      refine ⟨(b ∩ W).card,(a ∩ W).card,hi b hb,hi a (mem_of_mem_erase ha),?_,?_,?_⟩
      · intro h
        change F.card ≤ 1 at h
        rw [he,card_singleton] at hc
        omega
      · rw [hits, ← sum_erase_add F _ hb, he, sum_singleton, add_comm]
      · rw [pairs, ← sum_erase_add F _ hb, he, sum_singleton, add_comm]
    · have he : F.erase b = ∅ := not_nonempty_iff_eq_empty.mp hm
      refine ⟨(b ∩ W).card,0,hi b hb,by decide,fun _ => rfl,?_,?_⟩
      · rw [hits, ← sum_erase_add F _ hb, he, sum_empty, zero_add, add_zero]
      · rw [pairs, ← sum_erase_add F _ hb, he, sum_empty]
        simp
  · have he : F = ∅ := not_nonempty_iff_eq_empty.mp hn
    change fiber K c i = ∅ at he
    exact ⟨0,0,by decide,by decide,fun _ => rfl,by simp [hits,he],by simp [pairs,he]⟩

/-
A color on two large blocks already uses a center, so it can occur on at
most one colored pair in the Hall witness. If every witness point has two
colored pairs, the centered large blocks miss the witness entirely.
-/
set_option maxHeartbeats 2000000 in
private lemma repeat_hall {K P : Space} {c : Block → Fin 12} {W B : Block} {s d : ℕ}
    (hd9 : 9 ≤ d) (hd10 : d ≤ 10) (ha : W.card ≤ 9) (hb : B.card ≤ 6)
    (hsd : s + W.card ≤ d) (hlim : s ≤ 2 + (11-d))
    (hbad : 12 < W.card + B.card + s)
    (hsize : ∀ b ∈ K, b.card ≤ 4)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (h2 : ∀ i ∈ B, (fiber K c i).card ≤ 2)
    (hr : (B.filter fun i => 1 < (fiber K c i).card).card ≤ 2)
    (hr' : 4 ≤ s → (B.filter fun i => 1 < (fiber K c i).card).card ≤ 1)
    (hP : ∀ w ∈ W, deg P w ≤ 2)
    (hPcolor : ∀ i ∈ B, ∀ b ∈ fiber P c i, (b ∩ W).card ≤ 1)
    (hPtwo : ∀ i ∈ B, (fiber P c i).card ≤ if 1 < (fiber K c i).card then 1 else 2)
    (hfull : (∀ w ∈ W, deg P w = 2) →
      ∀ i ∈ B, ((fiber K c i).filter fun b => (b ∩ W).Nonempty).card ≤ 1)
    (hcolor : ∀ w ∈ W, ∀ i ∈ B, ∃ b ∈ K ∪ P, c b = i ∧ w ∈ b) : False := by
  have hs : s ≤ 4 := by omega
  by_cases hall : ∀ w ∈ W, deg P w = 2
  · exact singleton_hall hd10 ha hb (by omega) hsd hlim hbad hsize hlin
      (hfull hall) hP hPcolor (fun i hi => (hPtwo i hi).trans (by split <;> decide)) hcolor
  push Not at hall
  obtain ⟨w,hw,hwne⟩ := hall
  let N := K.filter fun b => c b ∈ B
  let H := hits N W
  let Q := pairs N W
  let R := B.filter fun i => 1 < (fiber K c i).card
  have hr0 : R.card ≤ 2 := hr
  have hr1 : 4 ≤ s → R.card ≤ 1 := hr'
  have hcover : W.card * B.card + 1 ≤ H + 2 * W.card := by
    have h := hit_count W B hcolor
    let P' := P.filter fun b => c b ∈ B
    have hu : ((K ∪ P).filter fun b => c b ∈ B) = N ∪ P' := by
      ext b
      simp only [N,P',mem_filter,mem_union]
      tauto
    rw [hu] at h
    have hle : hits (N ∪ P') W ≤ hits N W + hits P' W := by
      have ht := sum_union_inter (s₁ := N) (s₂ := P') (f := fun b => (b ∩ W).card)
      exact Nat.le.intro (by simpa [hits] using ht)
    have hmono (x : Fin 12) : deg P' x ≤ deg P x :=
      degree_mono (filter_subset _ _) x
    have h1 : deg P' w ≤ 1 := by have := hP w hw; have := hmono w; omega
    have hrest : (∑ x ∈ W.erase w, deg P' x) ≤ 2 * (W.card-1) := by
      have h' := sum_le_sum (s := W.erase w) (fun x hx => (hmono x).trans (hP x (mem_of_mem_erase hx)))
      simpa only [sum_const,smul_eq_mul,card_erase_of_mem hw,Nat.mul_comm (W.card - 1) 2] using h'
    have ht := sum_erase_add W (deg P') hw
    have hpos := card_pos.mpr ⟨w,hw⟩
    change hits (N ∪ P') W ≤ H + hits P' W at hle
    rw [count_hits P' W] at hle
    omega
  have hpair : Q ≤ W.card * (W.card - 1) :=
    sum_pairs_in_subset (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) W
  have hH : (∑ i ∈ B, hits (fiber K c i) W) = H := sum_fiberwise_eq_sum_filter _ _ _ _
  have hQ : (∑ i ∈ B, pairs (fiber K c i) W) = Q := sum_fiberwise_eq_sum_filter _ _ _ _
  have hlocal (i : Fin 12) (hi : i ∈ B) :
      W.card ≤ hits (fiber K c i) W + (if i ∈ R then 1 else 2) := by
    have hsub : W ⊆ (fiber K c i).biUnion (fun b => b ∩ W) ∪
        (fiber P c i).biUnion (fun b => b ∩ W) := by
      intro w hw
      obtain ⟨b, hb, hc, hwb⟩ := hcolor w hw i hi
      rcases mem_union.mp hb with hk | hp
      · exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hk,hc⟩, mem_inter.mpr ⟨hwb,hw⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hp,hc⟩, mem_inter.mpr ⟨hwb,hw⟩⟩)
    have hk : ((fiber K c i).biUnion fun b => b ∩ W).card ≤ hits (fiber K c i) W := card_biUnion_le
    have hp : ((fiber P c i).biUnion fun b => b ∩ W).card ≤ if i ∈ R then 1 else 2 := by
      apply card_biUnion_le.trans
      exact (sum_le_sum (hPcolor i hi)).trans (by simpa [R,hi] using hPtwo i hi)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hbig : W.card ≤ 6 := by
    have hb3 : 3 ≤ B.card := by omega
    have hRsub : R ⊆ B := filter_subset _ _
    obtain ⟨i,hi,hir⟩ := not_subset.mp (show ¬ B ⊆ R from fun e => by
      have := card_le_card e
      omega)
    obtain ⟨x,y,hx,hy,hy0,hxy,_⟩ := fiber_bounds hsize (h2 i hi) (W := W)
    have hh := hlocal i hi
    have hn : (fiber K c i).card ≤ 1 := by simpa [R,hi] using hir
    rw [hxy,hy0 hn,if_neg hir] at hh
    omega
  have hr_sum : (∑ i ∈ B, (if i ∈ R then (1 : ℕ) else 0)) = R.card := by
    classical
    rw [← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr (show R ⊆ B from filter_subset _ _),
      sum_const,smul_eq_mul,mul_one]
  have hcost : 2 * H ≤ Q + 2*B.card + 2*R.card := by
    rw [← hH, ← hQ, mul_sum, ← hr_sum, mul_sum]
    have he : 2 * B.card = ∑ _i ∈ B, (2 : ℕ) := by simp [Nat.mul_comm]
    rw [he, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨x,y,hx,hy,hy0,hxy,hpq⟩ := fiber_bounds hsize (h2 i hi) (W := W)
    rw [hxy,hpq]
    by_cases hh : i ∈ R
    · rw [if_pos hh]
      interval_cases x <;> interval_cases y <;> decide
    · have hn : (fiber K c i).card ≤ 1 := by simpa [R,hi] using hh
      rw [if_neg hh,hy0 hn]
      interval_cases x <;> decide
  have hlarge (a n z : ℕ) (he : W.card = a)
      (hsingle : ∀ x ≤ 4, a ≤ x + 2 → n ≤ x*(x-1))
      (hdouble : ∀ x ≤ 4, ∀ y ≤ 4, a ≤ x+y+1 → n ≤ x*(x-1)+y*(y-1)+z) :
      n * B.card ≤ Q + z * R.card := by
    rw [← hQ, ← hr_sum, mul_sum]
    have he' : n * B.card = ∑ _i ∈ B, n := by simp [Nat.mul_comm]
    rw [he', ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨x,y,hx,hy,hy0,hxy,hpq⟩ := fiber_bounds hsize (h2 i hi) (W := W)
    have hh := hlocal i hi
    rw [hxy,he] at hh
    rw [hpq]
    by_cases hr : i ∈ R
    · rw [if_pos hr] at hh ⊢
      simpa using hdouble x hx y hy hh
    · have hn : (fiber K c i).card ≤ 1 := by simpa [R,hi] using hr
      rw [if_neg hr,hy0 hn] at hh ⊢
      simpa using hsingle x hx (by omega)
  have hfive (h : W.card = 5) : 6*B.card ≤ Q + 2*R.card := by
    have hs : ∀ x : Fin 5, 5 ≤ x.val + 2 → 6 ≤ x.val * (x.val - 1) := by decide
    have hd : ∀ x y : Fin 5, 5 ≤ x.val+y.val+1 →
        6 ≤ x.val*(x.val-1)+y.val*(y.val-1)+2 := by decide
    exact hlarge 5 6 2 h (fun x hx => hs ⟨x,by omega⟩)
      (fun x hx y hy => hd ⟨x,by omega⟩ ⟨y,by omega⟩)
  have hsix (h : W.card = 6) : 12*B.card ≤ Q + 4*R.card := by
    have hs : ∀ x : Fin 5, 6 ≤ x.val + 2 → 12 ≤ x.val * (x.val - 1) := by decide
    have hd : ∀ x y : Fin 5, 6 ≤ x.val+y.val+1 →
        12 ≤ x.val*(x.val-1)+y.val*(y.val-1)+4 := by decide
    exact hlarge 6 12 4 h (fun x hx => hs ⟨x,by omega⟩)
      (fun x hx y hy => hd ⟨x,by omega⟩ ⟨y,by omega⟩)
  revert hpair hcover hfive hsix hbig hsd hbad
  generalize W.card = a
  intro hpair hcover hfive hsix hbig hsd hbad
  interval_cases a <;> simp_all (config := { maxDischargeDepth := 0 }) only
    [Nat.reduceSub,Nat.reduceMul,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,true_implies] <;>
    (by_cases h : 4 ≤ s <;> first | (have hr2 := hr1 h; omega) | omega)


private lemma low_pair_bound {P : Space} {H J : Block} {w : Fin 12}
    (hw : w ∉ H) (hP : ∀ b ∈ P, b.card = 2)
    (hC : ∀ b ∈ P, ∃ u ∈ H, u ∈ b)
    (hJ : ∀ u ∈ H, ({w,u} : Block) ∈ P → u ∈ J) :
    deg P w ≤ J.card := by
  have hre (b : Block) (hb : b ∈ inc P w) : ∃ u ∈ J, b = {w,u} := by
    obtain ⟨u, _, he⟩ := inc_pair_repr (fun b hb => mem_filter.mpr ⟨hb,hP b hb⟩) hb
    obtain ⟨a, ha, hab⟩ := hC b (mem_filter.mp hb).1
    rw [he,mem_insert,mem_singleton] at hab
    rcases hab with h | h
    · exact (hw (h ▸ ha)).elim
    · exact ⟨u, hJ u (h ▸ ha) (he ▸ (mem_filter.mp hb).1), he⟩
  let f (b : Block) := if hb : b ∈ inc P w then (hre b hb).choose else w
  have hf (b : Block) (hb : b ∈ inc P w) : f b ∈ J ∧ b = {w,f b} := by
    simp only [f,dif_pos hb]
    exact (hre b hb).choose_spec
  exact card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
    intro a ha b hb he
    exact (hf a (mem_coe.mp ha)).2.trans
      ((congrArg (fun u : Fin 12 => ({w,u} : Block)) he).trans
        (hf b (mem_coe.mp hb)).2.symm))

private lemma all_centers_adjacent {L S P : Space} (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (hP : P ⊆ E2 S) {v w : Fin 12}
    (hv : v ∈ highPoints S) (hw : w ∈ neighbors S v \ highPoints S)
    (hn : ({v,w} : Block) ∉ P) (hd : deg P w = 2) :
    ∀ u ∈ highPoints S, ({u,w} : Block) ∈ E2 S := by
  intro u hu
  by_cases he : u = v
  · subst u
    exact (mem_filter.mp (mem_sdiff.mp hw).1).2.2
  by_contra hm
  have hcard : (((highPoints S).erase v).erase u).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨he,hu⟩),card_erase_of_mem hv,hh]
  have hle := low_pair_bound (J := ((highPoints S).erase v).erase u) (mem_sdiff.mp hw).2
    (fun b hb => (mem_filter.mp (hP hb)).2) (fun b hb => CriticalCore.vertex_cover hc b (hP hb))
    (fun x hx hxp => mem_erase.mpr ⟨fun h => hm (by simpa only [h,pair_comm w u] using hP hxp),
      mem_erase.mpr ⟨fun h => hn (by simpa only [h,pair_comm w v] using hxp),hx⟩⟩)
  omega

private def repeats (K : Space) (c : Block → Fin 12) (C : Block) :=
  C.filter fun i => 1 < (fiber K c i).card

private lemma full_hall_single {L S P : Space} {c : Block → Fin 12}
    (h : Frame L) (hc : CriticalCore L S) (hh : (highPoints S).card = 3)
    {v : Fin 12} (hv : v ∈ highPoints S)
    (hP : P ⊆ E2 S) {W : Block} (hW : W ⊆ neighbors S v \ highPoints S)
    (hn : ∀ w ∈ W, ({v,w} : Block) ∉ P) (hd : ∀ w ∈ W, deg P w = 2)
    {i : Fin 12} (h2 : (fiber (L3 S) c i).card ≤ 2)
    (hcenter : 1 < (fiber (L3 S) c i).card →
       ∃ b ∈ fiber (L3 S) c i, (b ∩ highPoints S).Nonempty) :
    ((fiber (L3 S) c i).filter fun b => (b ∩ W).Nonempty).card ≤ 1 := by
  by_cases hsingle : (fiber (L3 S) c i).card ≤ 1
  · exact (card_le_card (filter_subset _ _)).trans hsingle
  obtain ⟨b,hb,u,hu⟩ := hcenter (by omega)
  have hsub : ((fiber (L3 S) c i).filter fun a => (a ∩ W).Nonempty) ⊆ (fiber (L3 S) c i).erase b := by
    intro a ha
    obtain ⟨hai,w,hw⟩ := mem_filter.mp ha
    refine mem_erase.mpr ⟨?_,hai⟩
    rintro rfl
    have hwW := (mem_inter.mp hw).2
    have huw : u ≠ w := fun e => (mem_sdiff.mp (hW hwW)).2 (e ▸ (mem_inter.mp hu).2)
    have he := all_centers_adjacent hc hh hP hv (hW hwW) (hn w hwW) (hd w hwW) u (mem_inter.mp hu).2
    have hcar := (mem_filter.mp he).2
    have hneq : a ≠ ({u,w} : Block) := by
      intro e
      have h3 := (mem_filter.mp (mem_filter.mp hai).1).2
      rw [e,hcar] at h3
      omega
    have hlin := Frame.linear h a (CriticalCore.sub hc (mem_filter.mp (mem_filter.mp hai).1).1)
      _ (CriticalCore.sub hc (mem_filter.mp he).1) hneq
    have hcard := card_le_card (show ({u,w} : Block) ⊆ a ∩ {u,w} from
      fun x hx => mem_inter.mpr ⟨insert_subset (mem_inter.mp hu).1
        (singleton_subset_iff.mpr (mem_inter.mp hw).1) hx,hx⟩)
    omega
  apply (card_le_card hsub).trans
  rw [card_erase_of_mem hb]
  omega
set_option maxHeartbeats 3000000 in
private lemma extend {L S P : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {v : Fin 12} (hv : v ∈ highPoints S)
    (hP : P ⊆ E2 S) (hdis : Disjoint P (cross S v))
    {c : Block → Fin 12} (hp : IsProper (L3 S ∪ P) c)
    (hd9 : 9 ≤ deg S v)
    (h2 : ∀ i, (fiber (L3 S) c i).card ≤ 2)
    (hcenter : ∀ i, 1 < (fiber (L3 S) c i).card →
      ∃ b ∈ fiber (L3 S) c i, (b ∩ highPoints S).Nonempty)
    (hr : (repeats (L3 S) c (free (L3 S ∪ P) c v)).card ≤ 2)
    (hr' : 4 ≤ deg (L3 S ∪ P) v →
      (repeats (L3 S) c (free (L3 S ∪ P) c v)).card ≤ 1) :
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
  have hD (w : Fin 12) (hw : w ∈ N) : deg M w ≤ 6 := by
    have hw7 : deg S w ≤ 7 := by
      by_contra hge
      exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hwX : 0 < deg (cross S v) w :=
      card_pos.mpr ⟨_, mem_filter.mpr ⟨cross_edge hw,mem_insert_of_mem (mem_singleton_self w)⟩⟩
    have ht := degree_mono (union_subset hM hX) w
    rw [inc_partition hMX] at ht
    omega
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
  have hs : deg M v ≤ 2 + (11 - deg S v) := by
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
    have hB6 : B.card ≤ 6 := by
      have hWp : 0 < W.card := by omega
      obtain ⟨w,hw⟩ := card_pos.mp hWp
      exact (card_le_card (hhits w hw)).trans
        (card_image_le.trans (hD w (hsub w hw)))
    have hWa := card_le_card hsub
    have hWN := hWa.trans hpairScard.le
    have hW9 : W.card ≤ 9 :=
      hWa.trans ((card_le_card (sdiff_subset : N ⊆ neighbors S v)).trans
        ((show (neighbors S v).card = deg (E2 S) v from g2_nbr_card_eq_deg v).le.trans
          (support_two_le h hc v)))
    have hds := degree_mono (union_subset hM hX) v
    rw [inc_partition hMX] at hds
    have hRsub : B.filter (fun i => 1 < (fiber K c i).card) ⊆ repeats K c C :=
      filter_subset_filter _ sdiff_subset
    apply repeat_hall (K := K) (P := P) (c := c) (W := W) (B := B)
      (s := deg M v) (d := deg S v) hd9 hdeg hW9 hB6 (by omega) hs (by omega)
    · exact fun b hb => Frame.size_le h b (CriticalCore.sub hc (mem_filter.mp hb).1)
    · exact fun a ha b hb he => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 he
    · exact fun i _ => h2 i
    · exact (card_le_card hRsub).trans hr
    · exact fun h => (card_le_card hRsub).trans (hr' h)
    · intro w hw
      have hwN := hsub w hw
      exact two_small hh hv (mem_sdiff.mp hwN).2 (fun b hb => (mem_filter.mp (hP hb)).2)
        (fun b hb => CriticalCore.vertex_cover hc b (hP hb)) (hPno w hwN)
    · intro i hi b hb
      have hbP := (mem_filter.mp hb).1
      have hd : Disjoint (highPoints S) W :=
        disjoint_left.mpr fun w hw hwW => (mem_sdiff.mp (hsub w hwW)).2 hw
      exact cover_pair_inter hd (mem_filter.mp (hP hbP)).2 (CriticalCore.vertex_cover hc b (hP hbP))
    · intro i hi
      have hprop : IsProper P c := fun a ha b hb => hp a (mem_union_right _ ha) b (mem_union_right _ hb)
      have hvfree : ∀ b ∈ P, c b = i → v ∉ b :=
        fun b hb he hvb => free_spec (mem_sdiff.mp hi).1 (mem_union_right _ hb) hvb he
      split
      next hd =>
        obtain ⟨b,hb,u,hu⟩ := hcenter i hd
        obtain ⟨hub,huH⟩ := mem_inter.mp hu
        have huv : u ≠ v := fun he => free_spec (mem_sdiff.mp hi).1
          (mem_union_left _ (mem_filter.mp hb).1) (he ▸ hub) (mem_filter.mp hb).2
        let J := ((highPoints S).erase v).erase u
        have hJ : J.card = 1 := by
          rw [show J = _ from rfl, card_erase_of_mem (mem_erase.mpr ⟨huv,huH⟩),card_erase_of_mem hv,hh]
        have hcard := restricted_fiber (J := J) i hprop (by
          intro e he
          obtain ⟨heP,hei⟩ := mem_filter.mp he
          obtain ⟨x,hx,hxe⟩ := CriticalCore.vertex_cover hc e (hP heP)
          have hxv : x ≠ v := fun eq => hvfree e heP hei (eq ▸ hxe)
          have hxu : x ≠ u := by
            intro eq
            have hne : b ≠ e := by
              have h3 := (mem_filter.mp (mem_filter.mp hb).1).2
              have h2' := (mem_filter.mp (hP heP)).2
              exact fun heq => by rw [heq,h2'] at h3; omega
            exact hp b (mem_union_left _ (mem_filter.mp hb).1) e (mem_union_right _ heP)
              hne ⟨u,mem_inter.mpr ⟨hub,eq ▸ hxe⟩⟩ ((mem_filter.mp hb).2.trans hei.symm)
          exact ⟨x,mem_erase.mpr ⟨hxu,mem_erase.mpr ⟨hxv,hx⟩⟩,hxe⟩)
        exact hcard.trans_eq hJ
      next => exact two_fiber hc hh hP hprop v hv i hvfree
    · intro hd i _
      exact full_hall_single h hc hh hv hP hsub (fun w hw => hPno w (hsub w hw)) hd (h2 i) (hcenter i)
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



private def centered (K : Space) (H : Block) : Space :=
  K.filter fun b => (b ∩ H).Nonempty

private def centerTriples (K : Space) (H : Block) : Space :=
  (centered K H).filter fun b => b.card = 3

private lemma split_space {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card) :
    Disjoint (L3 S) (E2 S) ∧ L3 S ∪ E2 S = S := by
  constructor
  · refine disjoint_left.mpr fun b hb hc => ?_
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hc).2
    omega
  · ext b
    simp only [L3,E2,mem_union,mem_filter]
    constructor
    · tauto
    · intro hb
      have := h2 b hb
      rcases (show b.card = 2 ∨ 3 ≤ b.card by omega) with h | h
      · exact Or.inr ⟨hb,h⟩
      · exact Or.inl ⟨hb,h⟩

private lemma weight_bound {L S : Space} (h : Frame L) (hc : CriticalCore L S) (v : Fin 12) :
    deg S v + ∑ b ∈ inc S v, (b.card - 2) ≤ 11 := by
  have hlin (a : Block) (ha : a ∈ S) (b : Block) (hb : b ∈ S) (hne : a ≠ b) :=
    Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) hne
  have he : (∑ b ∈ inc S v, (1 + (b.card - 2))) = ∑ b ∈ inc S v, (b.card - 1) :=
    sum_congr rfl fun b hb => by have := Frame.size h b (CriticalCore.sub hc (mem_filter.mp hb).1); omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at he
  exact he.le.trans (sum_inc_card_sub_one_le_11 hlin v)

private lemma large_degree {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {v : Fin 12} (hv : 9 ≤ deg S v) :
    deg (L3 S) v ≤ 2 ∧ (deg (L3 S) v = 2 → ∀ b ∈ inc (L3 S) v, b.card = 3) := by
  have hb := weight_bound h hc v
  let A := inc (L3 S) v
  let T := inc S v
  have hAT : A ⊆ T := filter_subset_filter _ (filter_subset _ _)
  have hle : (∑ b ∈ A, (b.card-2)) ≤ ∑ b ∈ T, (b.card-2) :=
    sum_le_sum_of_subset hAT
  have hu : A.card ≤ ∑ b ∈ A, (b.card-2) := by
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_le_sum (s := A) (fun b hb => show 1 ≤ b.card-2 by have := (mem_filter.mp (mem_filter.mp hb).1).2; omega))
  change deg S v + ∑ b ∈ T, (b.card-2) ≤ 11 at hb
  have hd : A.card ≤ 2 := by omega
  refine ⟨hd,?_⟩
  intro h2 b hb'
  change A.card = 2 at h2
  have hs := sum_erase_add A (fun b => b.card-2) hb'
  have hrest : 1 ≤ ∑ e ∈ A.erase b, (e.card-2) := by
    calc
      1 = ∑ _e ∈ A.erase b, 1 := by rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hb',h2]
      _ ≤ _ := sum_le_sum fun e he => by
        have := (mem_filter.mp (mem_filter.mp (mem_of_mem_erase he)).1).2
        omega
  have := (mem_filter.mp (mem_filter.mp hb').1).2
  omega

private lemma centered_upper {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v) :
    (centered (L3 S) (highPoints S)).card ≤ 6 := by
  let K := L3 S
  let H := highPoints S
  have hi : (centered K H).card ≤ hits K H := by
    calc
      _ = ∑ b ∈ K, (if (b ∩ H).Nonempty then 1 else 0) := card_filter _ _
      _ ≤ _ := sum_le_sum fun b _ => by
        split
        · exact card_pos.mpr ‹(b ∩ H).Nonempty›
        · exact Nat.zero_le _
  have hle : hits K H ≤ 2 * H.card := hit_le_of_incidence fun v hv => (large_degree h hc (h9 v hv)).1
  exact hi.trans (by simpa [H,hh] using hle)

/-
Count the incidences at the three centers. Each block meeting the centers
contributes one incidence plus a charge to pairs inside the center set.
-/
private lemma center_triple_budget {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v)
    (hm : 13 ≤ (L3 S).card) :
    (L3 S).card - 12 ≤ (centerTriples (L3 S) (highPoints S)).card := by
  let K := L3 S
  let H := highPoints S
  let E := E2 S
  let D := centerTriples K H
  let q := (L.filter fun b => b.card = 4).card
  have hs (b : Block) (hb : b ∈ S) : 2 ≤ b.card := Frame.size h b (CriticalCore.sub hc hb)
  have hlin (a : Block) (ha : a ∈ S) (b : Block) (hb : b ∈ S) (hne : a ≠ b) :=
    Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) hne
  have hmass : 27 ≤ hits S H := by
    rw [count_hits]
    calc
      27 = ∑ _v ∈ H, 9 := by simp [H,hh]
      _ ≤ _ := sum_le_sum h9
  have hp := sum_pairs_in_subset hlin H
  change _ ≤ H.card * (H.card-1) at hp
  have hh' : H.card = 3 := hh
  rw [hh'] at hp
  have hpt (b : Block) (hb : b ∈ S) : 2 * (b ∩ H).card ≤
      (b ∩ H).card * ((b ∩ H).card - 1) + 2 * (if (b ∩ H).Nonempty then 1 else 0) := by
    have hn := (card_le_card (show b ∩ H ⊆ H from inter_subset_right)).trans_eq hh'
    split
    · have hp := card_pos.mpr ‹(b ∩ H).Nonempty›
      interval_cases ht : (b ∩ H).card <;> decide
    · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ‹¬ (b ∩ H).Nonempty›)
      simp [hz]
  have hsum := sum_le_sum hpt
  simp only [sum_add_distrib,← mul_sum,← card_filter] at hsum
  change 2 * hits S H ≤ pairs S H + 2 * (centered S H).card at hsum
  have hce : centered E H = E := filter_eq_self.mpr fun b hb => by
    obtain ⟨v,hv,hvb⟩ := CriticalCore.vertex_cover hc b hb
    exact ⟨v,mem_inter.mpr ⟨hvb,hv⟩⟩
  obtain ⟨hd,he⟩ := split_space hs
  have heq : centered S H = centered K H ∪ E := by
    rw [← he]
    change (K ∪ E).filter _ = centered K H ∪ E
    rw [filter_union,show E.filter (fun b => (b ∩ H).Nonempty) = E from hce]
    rfl
  have hcd : Disjoint (centered K H) E := hd.mono_left (filter_subset _ _)
  rw [heq,card_union_of_disjoint hcd] at hsum
  have hrest : (centered K H \ D).card ≤ q := by
    apply card_le_card
    intro b hb
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
    have hb' := (mem_filter.mp hb).1
    have hbS := (mem_filter.mp hb').1
    have h3 := (mem_filter.mp hb').2
    have h4 := Frame.size_le h b (CriticalCore.sub hc hbS)
    have hn3 : b.card ≠ 3 := fun h3 => hn (mem_filter.mpr ⟨hb,h3⟩)
    exact mem_filter.mpr ⟨CriticalCore.sub hc hbS,by omega⟩
  have hcard : (centered K H \ D).card = (centered K H).card - D.card :=
    card_sdiff_of_subset (filter_subset _ _)
  rw [hcard] at hrest
  have hdle := card_le_card (filter_subset _ _ : D ⊆ centered K H)
  have hE : E.card ≤ (E2 L).card := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have hK : K.card ≤ (L3 L).card := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  obtain ⟨hct,hpairs,_⟩ := counts h
  change L.card + 2 * (L3 L).card + 3*q = 66 at hpairs
  have h35 := Frame.card_le h
  obtain ⟨b,hb,hb4⟩ := Frame.has_four h
  have hq : 1 ≤ q := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hb4⟩⟩
  change pairs S H ≤ 3*(3-1) at hp
  change 13 ≤ K.card at hm
  change K.card - 12 ≤ D.card
  omega

private lemma inner_complete {L S : Space} (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (he : (E2 S).card = 18)
    (h7 : ∀ v ∈ highPoints S, deg (E2 S) v = 7) :
    inner S = (highPoints S).powersetCard 2 := by
  let H := highPoints S
  let E := E2 S
  let I := inner S
  have hsub : I ⊆ H.powersetCard 2 := fun b hb =>
    mem_powersetCard.mpr ⟨(mem_filter.mp hb).2,(mem_filter.mp (mem_filter.mp hb).1).2⟩
  have hi (b : Block) (hb : b ∈ E) : (b ∩ H).card = 1 + if b ⊆ H then 1 else 0 := by
    have h2 := (mem_filter.mp hb).2
    obtain ⟨v,hv,hvb⟩ := CriticalCore.vertex_cover hc b hb
    have hp : 0 < (b ∩ H).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨hvb,hv⟩⟩
    change b.card = 2 at h2
    have hlt := (card_le_card (show b ∩ H ⊆ b from inter_subset_left)).trans_eq h2
    by_cases h : b ⊆ H
    · rw [if_pos h,inter_eq_left.mpr h,h2]
    · rw [if_neg h]
      by_contra hne
      have eq : b ∩ H = b := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact h (inter_eq_left.mp eq)
  have hm : hits E H = E.card + I.card := by
    rw [hits,sum_congr rfl hi,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter]
    rfl
  have hs : hits E H = 21 := by
    rw [count_hits,sum_congr rfl h7,sum_const,smul_eq_mul,show H.card = 3 from hh]
  have hc3 : (H.powersetCard 2).card = 3 := by rw [card_powersetCard,show H.card = 3 from hh]; decide
  change E.card = 18 at he
  change I = H.powersetCard 2
  exact eq_of_subset_of_card_le hsub (by omega)

private lemma opposite_inner {S : Space} (hh : (highPoints S).card = 3)
    {u v : Fin 12} (hu : u ∈ highPoints S) (hv : v ∈ highPoints S) (hne : u ≠ v)
    (hdv : 2 ≤ deg (inner S) v)
    {b : Block} (hb : u ∈ b) (hb' : (b ∩ highPoints S).card = 1) :
    highPoints S \ b ∈ inner S := by
  let H := highPoints S
  let I := inner S
  have hV : (H \ b).card = 2 := by
    have he := card_sdiff (s := b) (t := H)
    rw [show (b ∩ H).card = 1 from hb', show H.card = 3 from hh] at he
    omega
  have hv' : v ∈ H \ b := by
    refine mem_sdiff.mpr ⟨hv,?_⟩
    intro hvb
    have hp : ({u,v} : Block) ⊆ b ∩ H := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hb,hu⟩
      · obtain rfl := mem_singleton.mp hx
        exact mem_inter.mpr ⟨hvb,hv⟩
    have h := card_le_card hp
    rw [card_pair hne,hb'] at h
    omega
  have hsub : inc I v ⊆ (H.powersetCard 2).filter (fun b => v ∈ b) := fun a ha =>
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2,
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2⟩,(mem_filter.mp ha).2⟩
  have hcard : ((H.powersetCard 2).filter fun b => v ∈ b).card ≤ 2 := by
    let T := (H.powersetCard 2).filter fun b => v ∈ b
    have hre (b : Block) (hb : b ∈ T) : ∃ w ∈ H.erase v, b = {v,w} := by
      obtain ⟨hb, hvb⟩ := mem_filter.mp hb
      obtain ⟨ha,ha2⟩ := mem_powersetCard.mp hb
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ha2
      rcases mem_insert.mp hvb with rfl | hx
      · exact ⟨y, mem_erase.mpr ⟨hxy.symm,ha (mem_insert_of_mem (mem_singleton_self y))⟩, rfl⟩
      · obtain rfl := mem_singleton.mp hx
        exact ⟨x,mem_erase.mpr ⟨hxy,ha (mem_insert_self x {v})⟩,pair_comm _ _⟩
    let f (b : Block) := if hb : b ∈ T then (hre b hb).choose else v
    have hf (b : Block) (hb : b ∈ T) : f b ∈ H.erase v ∧ b = {v,f b} := by
      simp only [f,dif_pos hb]
      exact (hre b hb).choose_spec
    have h := card_le_card_of_injOn f (fun b hb => (hf b hb).1) (by
      intro a ha b hb he
      exact (hf a (mem_coe.mp ha)).2.trans
        ((congrArg (fun u : Fin 12 => ({v,u} : Block)) he).trans (hf b (mem_coe.mp hb)).2.symm))
    rwa [card_erase_of_mem hv,show H.card = 3 from hh] at h
  have heq := eq_of_subset_of_card_le hsub (hcard.trans hdv)
  exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,hV⟩,hv'⟩)).1

private lemma high_single_of_internal {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {v : Fin 12} (hv : v ∈ highPoints S)
    (hd : 2 ≤ deg (inner S) v) {b : Block} (hb : b ∈ inc (L3 S) v) :
    b ∩ highPoints S = {v} := by
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hb).2,hv⟩))
  by_contra ht
  have hlt : 1 < (b ∩ highPoints S).card := by rw [card_singleton] at ht; omega
  have hvb := (mem_filter.mp hb).2
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((b ∩ highPoints S).erase v).card by
    rw [card_erase_of_mem (mem_inter.mpr ⟨hvb,hv⟩)]; omega)
  obtain ⟨hwv,hw⟩ := mem_erase.mp hw
  let J := (highPoints S).erase v
  have hJ : J.card = 2 := by rw [show J = _ from rfl,card_erase_of_mem hv,hh]
  have hP (a : Block) (ha : a ∈ inc (inner S) v) : ∃ x ∈ J, a = {v,x} := by
    obtain ⟨x,hx,he⟩ := inc_pair_repr
      (fun a ha => mem_filter.mpr ⟨ha,(mem_filter.mp (mem_filter.mp ha).1).2⟩) ha
    have hxH := (mem_filter.mp (mem_filter.mp ha).1).2
      (show x ∈ a from he.symm ▸ mem_insert_of_mem (mem_singleton_self x))
    exact ⟨x,mem_erase.mpr ⟨hx,hxH⟩,he⟩
  let f (a : Block) := if ha : a ∈ inc (inner S) v then (hP a ha).choose else v
  have hf (a : Block) (ha : a ∈ inc (inner S) v) : f a ∈ J ∧ a = {v,f a} := by
    simp only [f,dif_pos ha]
    exact (hP a ha).choose_spec
  have hset : (inc (inner S) v).image f = J := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun a ha => (hf a ha).1
    · rw [card_image_of_injOn (by
        intro a ha a' ha' he
        exact (hf a (mem_coe.mp ha)).2.trans
          ((congrArg (fun x : Fin 12 => ({v,x} : Block)) he).trans (hf a' (mem_coe.mp ha')).2.symm)),hJ]
      exact hd
  have hwJ : w ∈ J := mem_erase.mpr ⟨hwv,(mem_inter.mp hw).2⟩
  have hwf : w ∈ (inc (inner S) v).image f := hset.symm ▸ hwJ
  obtain ⟨a,ha,hfa⟩ := mem_image.mp hwf
  have hae : a = {v,w} := (hf a ha).2.trans (congrArg (fun x : Fin 12 => ({v,x} : Block)) hfa)
  have haS := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have ha2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
  have hbS := (mem_filter.mp (mem_filter.mp hb).1).1
  have hb3 := (mem_filter.mp (mem_filter.mp hb).1).2
  have hne : b ≠ a := fun he => by rw [he,ha2] at hb3; omega
  have hlin := Frame.linear h b (CriticalCore.sub hc hbS) a (CriticalCore.sub hc haS) hne
  have hlow : ({v,w} : Block) ⊆ b ∩ a := fun x hx =>
    mem_inter.mpr ⟨insert_subset hvb (singleton_subset_iff.mpr (mem_inter.mp hw).1) hx,hae.symm ▸ hx⟩
  have hcard := card_le_card hlow
  rw [card_pair hwv.symm] at hcard
  omega

private lemma internal_at_full {S : Space} (hh : (highPoints S).card = 3)
    (he : inner S = (highPoints S).powersetCard 2) {v : Fin 12} (hv : v ∈ highPoints S) :
    2 ≤ deg (inner S) v := by
  have hcard : ((highPoints S).erase v).card = 2 := by rw [card_erase_of_mem hv,hh]
  rw [← hcard]
  exact card_le_card_of_injOn (fun w => ({v,w} : Block)) (by
    intro w hw
    obtain ⟨hwv,hw⟩ := mem_erase.mp hw
    refine mem_filter.mpr ⟨?_,mem_insert_self _ _⟩
    rw [he]
    exact mem_powersetCard.mpr ⟨insert_subset hv (singleton_subset_iff.mpr hw),card_pair hwv.symm⟩)
    (fun w hw z _ he => end_eq (mem_erase.mp (mem_coe.mp hw)).1 he)

private lemma live_card {D J : Space} {v : Fin 12} {b : Block}
    (hb : b ∈ D) (hn : v ∈ b ∨ b ∈ J) :
    ((D.filter fun b => v ∉ b ∧ b ∉ J)).card ≤ D.card - 1 := by
  rw [← card_erase_of_mem hb]
  apply card_le_card
  intro a ha
  obtain ⟨haD,hav,haj⟩ := mem_filter.mp ha
  exact mem_erase.mpr ⟨fun he => hn.elim (fun h => hav (he.symm ▸ h)) (fun h => haj (he.symm ▸ h)),haD⟩

/-
Select the large triples that will share a color with another block. A
color used on the opposite inner pair is unavailable at all three centers.
-/
set_option maxHeartbeats 1200000 in
private lemma choose_repeats {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v)
    (h13 : 13 ≤ (L3 S).card) (h15 : (L3 S).card ≤ 15)
    (hfull : (L3 S).card = 15 → (E2 S).card = 18 ∧
      ∀ v ∈ highPoints S, deg (E2 S) v = 7 ∧ deg (L3 S) v = 2) :
    ∃ D ⊆ centerTriples (L3 S) (highPoints S), D.card = (L3 S).card - 12 ∧
      ∃ J ⊆ D, Set.InjOn (fun b : Block => highPoints S \ b) (J : Set Block) ∧
        (∀ b ∈ J, highPoints S \ b ∈ inner S) ∧
        ∀ v ∈ highPoints S,
          ((D.filter fun b => v ∉ b ∧ b ∉ J)).card ≤ 2 ∧
          (4 ≤ deg (L3 S) v + deg (inner S) v → ((D.filter fun b => v ∉ b ∧ b ∉ J)).card ≤ 1) := by
  let H := highPoints S
  let K := L3 S
  let I := inner S
  let T := centerTriples K H
  have hmin : K.card - 12 ≤ T.card := center_triple_budget h hc hh h9 h13
  have hhi (v : Fin 12) (hv : v ∈ H) (hd : 4 ≤ deg K v + deg I v) :
      deg K v = 2 ∧ 2 ≤ deg I v := by
    have hk : deg K v ≤ 2 := (large_degree h hc (h9 v hv)).1
    have hi : deg I v ≤ 2 := inner_small hh hv
    exact ⟨by omega,by omega⟩
  have hpick (v : Fin 12) (hv : v ∈ H) (hv2 : deg K v = 2) :
      ∃ b ∈ T, b ∈ inc K v := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (inc K v).card by change deg K v > 0; omega)
    have hb3 := (large_degree h hc (h9 v hv)).2 hv2 b hb
    obtain ⟨hbK,hvb⟩ := mem_filter.mp hb
    exact ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hbK,v,mem_inter.mpr ⟨hvb,hv⟩⟩,hb3⟩,hb⟩
  rcases (show K.card = 13 ∨ K.card = 14 ∨ K.card = 15 by
    change 13 ≤ K.card at h13
    change K.card ≤ 15 at h15
    omega) with hM | hM | hM
  · obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq hmin
    have hd : D.card = 1 := by rw [hDc,hM]
    refine ⟨D,hD,hDc,∅,empty_subset _,by simp,by simp,?_⟩
    intro v _
    have hs := card_le_card (filter_subset (fun b : Block => v ∉ b ∧ b ∉ (∅ : Space)) D)
    exact ⟨by omega,fun _ => by omega⟩
  · by_cases hex : ∃ v ∈ H, 4 ≤ deg K v + deg I v
    · obtain ⟨v,hv,hdv⟩ := hex
      obtain ⟨b,hb,hbv⟩ := hpick v hv (hhi v hv hdv).1
      have ht : 2 ≤ T.card := by omega
      have ht' : 0 < (T.erase b).card := by rw [card_erase_of_mem hb]; omega
      obtain ⟨a,ha⟩ := card_pos.mp ht'
      have hne := (mem_erase.mp ha).1
      let D : Space := {a,b}
      have hDc : D.card = 2 := card_pair hne
      have hbD : b ∈ D := mem_insert_of_mem (mem_singleton_self b)
      have hD : D ⊆ T := insert_subset (mem_of_mem_erase ha) (singleton_subset_iff.mpr hb)
      have hsingle := high_single_of_internal h hc hh hv (hhi v hv hdv).2 hbv
      let J := if H \ b ∈ I then ({b} : Space) else ∅
      have hJ : J ⊆ D := by
        dsimp only [J]
        split
        · exact singleton_subset_iff.mpr hbD
        · exact empty_subset _
      have hJi : Set.InjOn (fun b : Block => H \ b) (J : Set Block) := by
        by_cases hj : H \ b ∈ I <;> simp [J,hj,Set.injOn_singleton]
      have hJp (a : Block) (ha : a ∈ J) : H \ a ∈ I := by
        by_cases hj : H \ b ∈ I
        · have eq : a = b := by simpa [J,hj] using ha
          exact eq.symm ▸ hj
        · simp [J,hj] at ha
      refine ⟨D,hD,by rw [hDc,hM],J,hJ,hJi,hJp,?_⟩
      intro u hu
      have hle := card_le_card (filter_subset (fun b : Block => u ∉ b ∧ b ∉ J) D)
      refine ⟨hle.trans_eq hDc,?_⟩
      intro hd
      have hkill : u ∈ b ∨ b ∈ J := by
        by_cases eq : u = v
        · exact Or.inl (eq.symm ▸ (mem_filter.mp hbv).2)
        · have hj := opposite_inner hh hv hu (Ne.symm eq) (hhi u hu hd).2
            (mem_filter.mp hbv).2 (by rw [hsingle,card_singleton])
          exact Or.inr (by change H \ b ∈ I at hj; simp [J,hj])
      exact (live_card hbD hkill).trans_eq (by rw [hDc])
    · obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq hmin
      have hd : D.card = 2 := by rw [hDc,hM]
      refine ⟨D,hD,hDc,∅,empty_subset _,by simp,by simp,?_⟩
      intro v hv
      exact ⟨(card_le_card (filter_subset _ _)).trans_eq hd,fun ht => (hex ⟨v,hv,ht⟩).elim⟩
  · obtain ⟨hE,hprof⟩ := hfull hM
    have hI := inner_complete hc hh hE (fun v hv => (hprof v hv).1)
    let f (v : Fin 12) : Block := if hv : v ∈ H then (hpick v hv (hprof v hv).2).choose else ∅
    have hf (v : Fin 12) (hv : v ∈ H) : f v ∈ T ∧ f v ∈ inc K v := by
      simp only [f,dif_pos hv]
      exact (hpick v hv (hprof v hv).2).choose_spec
    have hs (v : Fin 12) (hv : v ∈ H) : f v ∩ H = {v} :=
      high_single_of_internal h hc hh hv (internal_at_full hh hI hv) (hf v hv).2
    let D := H.image f
    have hDc : D.card = 3 := by
      rw [show D = H.image f from rfl,card_image_of_injOn,show H.card = 3 from hh]
      intro u hu v hv he
      rw [← singleton_inj, ← hs u (mem_coe.mp hu), ← hs v (mem_coe.mp hv), he]
    have hD : D ⊆ T := image_subset_iff.mpr fun v hv => (hf v hv).1
    have he (v : Fin 12) (hv : v ∈ H) : H \ f v = H.erase v := by
      ext x
      simp only [mem_sdiff, mem_erase]
      have hxs : x ∈ f v ∧ x ∈ H ↔ x = v := by
        rw [← mem_inter,hs v hv,mem_singleton]
      tauto
    refine ⟨D,hD,by rw [hDc,hM],D,subset_refl _,?_,?_,?_⟩
    · intro a ha b hb hab
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_coe.mp ha)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_coe.mp hb)
      change H \ f u = H \ f v at hab
      rw [he u hu,he v hv] at hab
      by_cases hu' : u = v
      · rw [hu']
      · exact ((notMem_erase u H) (hab.symm ▸ mem_erase.mpr ⟨hu',hu⟩)).elim
    · intro b hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      rw [he v hv,hI]
      exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hv,show H.card = 3 from hh]⟩
    · intro v _
      have he : D.filter (fun b => v ∉ b ∧ b ∉ D) = ∅ :=
        filter_eq_empty_iff.mpr fun b hb hh => hh.2 hb
      simp [he]


private def lowBlocks (K : Space) (H : Block) : Space := K \ centered K H

private lemma lowBlock_disjoint {K : Space} {H b : Block} (hb : b ∈ lowBlocks K H) :
    Disjoint b H := by
  obtain ⟨hk, hn⟩ := mem_sdiff.mp hb
  exact disjoint_left.mpr fun v hv hh => hn (mem_filter.mpr ⟨hk,v,mem_inter.mpr ⟨hv,hh⟩⟩)

/-
Each centered triple meets at most six low blocks. Hall gives distinct
disjoint mates for the selected triples.
-/
private lemma low_mates {L S D : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v)
    (hD : D ⊆ centerTriples (L3 S) (highPoints S)) (hd : D.card = (L3 S).card - 12) :
    ∃ f : (↑D : Type) → Block, Function.Injective f ∧
      ∀ a, f a ∈ lowBlocks (L3 S) (highPoints S) ∧ Disjoint a.1 (f a) := by
  let K := L3 S
  let H := highPoints S
  let V : Block := univ \ H
  let P := lowBlocks K H
  let M (a : ↑D) := P.filter (Disjoint a.1)
  have hPc : P.card = K.card - (centered K H).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have hc6 : (centered K H).card ≤ 6 := centered_upper h hc hh h9
  have hVc : V.card = 9 := by
    rw [show V = _ from rfl,card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,show H.card = 3 from hh]
  have hPV (b : Block) (hb : b ∈ P) : b ⊆ V :=
    fun w hw => mem_sdiff.mpr ⟨mem_univ _,fun hh => disjoint_left.mp (lowBlock_disjoint hb) hw hh⟩
  have hPK : P ⊆ K := sdiff_subset
  have hlin (a : Block) (ha : a ∈ K) (b : Block) (hb : b ∈ K) (hne : a ≠ b) :=
    Frame.linear h a (CriticalCore.sub hc (mem_filter.mp ha).1)
      b (CriticalCore.sub hc (mem_filter.mp hb).1) hne
  have hm (a : ↑D) : D.card ≤ (M a).card := by
    obtain ⟨ha,ha3⟩ := mem_filter.mp (hD a.2)
    obtain ⟨haK,haH⟩ := mem_filter.mp ha
    let A := a.1 ∩ V
    have hAc : A.card ≤ 2 := by
      obtain ⟨v,hv⟩ := haH
      have hsub : A ⊆ a.1.erase v := fun x hx =>
        mem_erase.mpr ⟨fun he => (mem_sdiff.mp (mem_inter.mp hx).2).2 (he.symm ▸ (mem_inter.mp hv).2),
          (mem_inter.mp hx).1⟩
      have hz := card_le_card hsub
      rw [card_erase_of_mem (mem_inter.mp hv).1,ha3] at hz
      exact hz
    have hpoint (w : Fin 12) (hw : w ∈ A) : 2 * deg P w ≤ V.card - A.card := by
      have hdisj := pairwiseDisjoint_inc_erase
        (fun x hx y hy hxy => hlin x (hPK hx) y (hPK hy) hxy) w
      have hsub : (inc P w).biUnion (fun b => b.erase w) ⊆ V \ A := by
        intro z hz
        obtain ⟨b,hb,hzb⟩ := mem_biUnion.mp hz
        obtain ⟨hbP,hwb⟩ := mem_filter.mp hb
        obtain ⟨hzw,hzb⟩ := mem_erase.mp hzb
        refine mem_sdiff.mpr ⟨hPV b hbP hzb,?_⟩
        intro hzA
        have hne : a.1 ≠ b := fun he => (mem_sdiff.mp hbP).2 (he ▸ ha)
        have lin := hlin _ haK b (hPK hbP) hne
        have hp : ({z,w} : Block) ⊆ a.1 ∩ b := insert_subset
          (mem_inter.mpr ⟨(mem_inter.mp hzA).1,hzb⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw).1,hwb⟩))
        have hp := card_le_card hp
        rw [card_pair hzw] at hp
        omega
      have ht := card_le_card hsub
      rw [card_biUnion hdisj,card_sdiff_of_subset (show A ⊆ V from inter_subset_right)] at ht
      apply le_trans _ ht
      calc
        2 * deg P w = ∑ _b ∈ inc P w, 2 := by simp [deg,Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun b hb => by
          have hb' := mem_filter.mp hb
          rw [card_erase_of_mem hb'.2]
          have h3 := (mem_filter.mp (hPK hb'.1)).2
          omega
    have hhit : (P \ M a).card ≤ hits P A := by
      calc
        _ = ∑ b ∈ P, (if ¬ Disjoint a.1 b then 1 else 0) := by
          rw [← card_filter]
          congr 1
          ext b
          simp only [M,mem_sdiff,mem_filter]
          tauto
        _ ≤ _ := sum_le_sum fun b hb => by
          split
          · obtain ⟨x,hxa,hxb⟩ : ∃ x ∈ a.1, x ∈ b := by
              have hn := ‹¬ Disjoint a.1 b›
              rw [disjoint_left] at hn
              push Not at hn
              exact hn
            exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hxb,mem_inter.mpr ⟨hxa,hPV b hb hxb⟩⟩⟩
          · exact Nat.zero_le _
    have hhit6 : hits P A ≤ 6 := by
      rw [count_hits]
      by_cases he : A.card = 2
      · calc
          _ ≤ ∑ _w ∈ A, 3 := sum_le_sum fun w hw => by have := hpoint w hw; omega
          _ = 6 := by simp [he]
      · have ha1 : A.card ≤ 1 := by omega
        calc
          _ ≤ ∑ _w ∈ A, 4 := sum_le_sum fun w hw => by have := hpoint w hw; omega
          _ ≤ 6 := by rw [sum_const,smul_eq_mul]; omega
    have hle := card_le_card (filter_subset (Disjoint a.1) P)
    rw [card_sdiff_of_subset (show M a ⊆ P from filter_subset _ _)] at hhit
    change (M a).card ≤ P.card at hle
    change D.card = K.card - 12 at hd
    omega
  have hall (A : Finset (↑D)) : A.card ≤ (A.biUnion M).card := by
    by_cases hA : A.Nonempty
    · obtain ⟨a,ha⟩ := hA
      have hDA : A.card ≤ D.card := by simpa using card_le_univ A
      exact hDA.trans ((hm a).trans (card_le_card (subset_biUnion_of_mem M ha)))
    · rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
      exact Nat.zero_le _
  obtain ⟨f,hf,hmf⟩ := (all_card_le_biUnion_card_iff_exists_injective M).mp hall
  exact ⟨f,hf,fun a => mem_filter.mp (hmf a)⟩

/-
The color of a mate is the color of its selected triple. The remaining
large blocks get distinct colors.
-/
set_option maxHeartbeats 1600000 in
private lemma paint_repeats {L S D J : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v)
    (hD : D ⊆ centerTriples (L3 S) (highPoints S)) (hDc : D.card = (L3 S).card - 12)
    (hJ : J ⊆ D) (hJi : Set.InjOn (fun b : Block => highPoints S \ b) (J : Set Block))
    (hJp : ∀ b ∈ J, highPoints S \ b ∈ inner S) :
    ∃ c : Block → Fin 12, IsProper (L3 S ∪ J.image (fun b => highPoints S \ b)) c ∧
      (∀ i, (fiber (L3 S) c i).card ≤ 2) ∧
      (∀ i, 1 < (fiber (L3 S) c i).card → ∃ b ∈ D, c b = i) ∧
      (∀ b ∈ J, c (highPoints S \ b) = c b) := by
  obtain ⟨f,hfi,hf⟩ := low_mates h hc hh h9 hD hDc
  let K := L3 S
  let H := highPoints S
  let M := (univ : Finset (↑D)).image f
  let K₀ := K \ M
  let I₀ := J.image (fun b => H \ b)
  have hMK : M ⊆ K := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact (mem_sdiff.mp (hf a).1).1
  have hcent (b : Block) (hb : b ∈ D) : b ∈ centered K H := (mem_filter.mp (hD hb)).1
  have hDK (b : Block) (hb : b ∈ D) : b ∈ K := (mem_filter.mp (hcent b hb)).1
  have hDM (b : Block) (hb : b ∈ D) : b ∉ M := by
    intro hm
    obtain ⟨a,_,ha⟩ := mem_image.mp hm
    exact (mem_sdiff.mp (hf a).1).2 (ha.symm ▸ hcent b hb)
  have hK₀ : K₀.card ≤ 12 := by
    rw [show K₀ = _ from rfl,card_sdiff_of_subset hMK]
    have hm : M.card = D.card := by simp [M,card_image_of_injective _ hfi]
    change D.card = K.card - 12 at hDc
    omega
  have hsize : Fintype.card (↑K₀ : Type) ≤ Fintype.card (Fin 12) := by simpa using hK₀
  let emb := Classical.choice (Function.Embedding.nonempty_of_card_le hsize)
  let lab (b : Block) : Fin 12 := if hb : b ∈ K₀ then emb ⟨b,hb⟩ else 0
  have hlab : Set.InjOn lab (K₀ : Set Block) := by
    intro a ha b hb he
    have h' := emb.injective (by simpa only [lab,dif_pos (mem_coe.mp ha),dif_pos (mem_coe.mp hb)] using he)
    exact congrArg Subtype.val h'
  have hm (b : Block) (hb : b ∈ M) : ∃ a : ↑D, f a = b := by
    obtain ⟨a,_,ha⟩ := mem_image.mp hb
    exact ⟨a,ha⟩
  let r (b : Block) : Block := if hb : b ∈ M then (hm b hb).choose.1 else b
  have hrM (b : Block) (hb : b ∈ M) : ∃ ha : r b ∈ D, f ⟨r b,ha⟩ = b := by
    simp only [r,dif_pos hb]
    exact ⟨(hm b hb).choose.2,(hm b hb).choose_spec⟩
  have hr0 (b : Block) (hb : b ∉ M) : r b = b := dif_neg hb
  have hrK (b : Block) (hb : b ∈ K) : r b ∈ K₀ := by
    by_cases hm : b ∈ M
    · obtain ⟨hr,_⟩ := hrM b hm
      exact mem_sdiff.mpr ⟨hDK (r b) hr,hDM (r b) hr⟩
    · rw [hr0 b hm]
      exact mem_sdiff.mpr ⟨hb,hm⟩
  have hi (b : Block) (hb : b ∈ I₀) : ∃ a ∈ J, H \ a = b := mem_image.mp hb
  have hiI (b : Block) (hb : b ∈ I₀) : b ∈ inner S := by
    obtain ⟨a,ha,rfl⟩ := hi b hb
    exact hJp a ha
  have hKI (b : Block) (hb : b ∈ K) : b ∉ I₀ := by
    intro hbi
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp (mem_filter.mp (hiI b hbi)).1).2
    omega
  let c (b : Block) : Fin 12 := if hb : b ∈ I₀ then lab (hi b hb).choose else lab (r b)
  have hcK (b : Block) (hb : b ∈ K) : c b = lab (r b) := dif_neg (hKI b hb)
  have hcD (b : Block) (hb : b ∈ D) : c b = lab b := by
    rw [hcK b (hDK b hb),hr0 b (hDM b hb)]
  have hcJ (b : Block) (hb : b ∈ J) : c (H \ b) = lab b := by
    have hh : H \ b ∈ I₀ := mem_image.mpr ⟨b,hb,rfl⟩
    have hs := (hi _ hh).choose_spec
    have he := hJi (mem_coe.mpr hs.1) (mem_coe.mpr hb) hs.2
    rw [show c (H \ b) = lab (hi _ hh).choose from dif_pos hh,he]
  have hmem (b : Block) (hb : b ∈ K) : b = r b ∨ ∃ ha : r b ∈ D, b = f ⟨r b,ha⟩ := by
    by_cases h : b ∈ M
    · obtain ⟨hr,he⟩ := hrM b h
      exact Or.inr ⟨hr,he.symm⟩
    · exact Or.inl (hr0 b h).symm
  have hrr (a b : Block) (ha : a ∈ K) (hb : b ∈ K) (he : c a = c b) : r a = r b := by
    rw [hcK a ha,hcK b hb] at he
    exact hlab (mem_coe.mpr (hrK a ha)) (mem_coe.mpr (hrK b hb)) he
  have hdisr (a b : Block) (ha : a ∈ K) (hb : b ∈ K) (hd : a ≠ b) (he : r a = r b) :
      Disjoint a b := by
    rcases hmem a ha with hA | ⟨haD,hA⟩ <;> rcases hmem b hb with hB | ⟨hbD,hB⟩
    · exact (hd (hA.trans (he.trans hB.symm))).elim
    · exact (congrArg₂ Disjoint (hA.trans he) hB).mpr (hf ⟨r b,hbD⟩).2
    · exact (congrArg₂ Disjoint hA (hB.trans he.symm)).mpr (hf ⟨r a,haD⟩).2.symm
    · exact (hd (hA.trans ((congrArg f (Subtype.ext he)).trans hB.symm))).elim
  have hmix (a b : Block) (ha : a ∈ K) (hb : b ∈ J) (he : c a = c (H \ b)) :
      Disjoint a (H \ b) := by
    rw [hcK a ha,hcJ b hb] at he
    have hr : r a = b := hlab (mem_coe.mpr (hrK a ha))
      (mem_coe.mpr (mem_sdiff.mpr ⟨hDK b (hJ hb),hDM b (hJ hb)⟩)) he
    rcases hmem a ha with hx | ⟨hxD,hx⟩
    · rw [hx,hr]
      exact disjoint_sdiff
    · rw [hx]
      exact (lowBlock_disjoint (hf ⟨r a,hxD⟩).1).mono_right sdiff_subset
  refine ⟨c,?_,?_,?_,fun b hb => (hcJ b hb).trans (hcD b (hJ hb)).symm⟩
  · intro a ha b hb hn hit he
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (hdisr a b ha hb hn (hrr a b ha hb he)))
    · obtain ⟨x,hx,rfl⟩ := hi b hb
      exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (hmix a x ha hx he))
    · obtain ⟨x,hx,rfl⟩ := hi a ha
      exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp (hmix b x hb hx he.symm).symm)
    · obtain ⟨x,hx,rfl⟩ := hi a ha
      obtain ⟨y,hy,rfl⟩ := hi b hb
      rw [hcJ x hx,hcJ y hy] at he
      have hz (z : Block) (hz : z ∈ J) : z ∈ (K₀ : Set Block) :=
        mem_coe.mpr (mem_sdiff.mpr ⟨hDK z (hJ hz), hDM z (hJ hz)⟩)
      exact hn (congrArg (fun b : Block => H \ b) (hlab (hz x hx) (hz y hy) he))
  · intro i
    let F := fiber K c i
    by_cases hn : F.Nonempty
    · obtain ⟨b,hb⟩ := hn
      have hb' := mem_filter.mp hb
      have hG (a : Block) (ha : a ∈ F) : r a = r b := by
        obtain ⟨ha,hai⟩ := mem_filter.mp ha
        exact hrr a b ha hb'.1 (hai.trans hb'.2.symm)
      by_cases hr : r b ∈ D
      · refine (card_le_card (show F ⊆ ({r b,f ⟨r b,hr⟩} : Space) from ?_)).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
        intro a ha
        obtain h | ⟨hD',h⟩ := hmem a (mem_filter.mp ha).1
        · exact mem_insert.mpr (Or.inl (h.trans (hG a ha)))
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (h.trans (congrArg f (Subtype.ext (hG a ha))))))
      · have hsub : F ⊆ {r b} := by
          intro a ha
          obtain h | ⟨hD',_⟩ := hmem a (mem_filter.mp ha).1
          · exact mem_singleton.mpr (h.trans (hG a ha))
          · exact (hr (hG a ha ▸ hD')).elim
        exact (card_le_card hsub).trans (by simp)
    · rw [show fiber (L3 S) c i = F from rfl,not_nonempty_iff_eq_empty.mp hn]
      simp
  · intro i hi'
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hi'
    obtain ⟨haK,hai⟩ := mem_filter.mp ha
    obtain ⟨hbK,hbi⟩ := mem_filter.mp hb
    have he := hrr a b haK hbK (hai.trans hbi.symm)
    have hd : r a ∈ D := by
      rcases hmem a haK with ha' | ⟨ha',_⟩
      · rcases hmem b hbK with hb' | ⟨hb',_⟩
        · exact (hab (ha'.trans (he.trans hb'.symm))).elim
        · exact he.symm ▸ hb'
      · exact ha'
    exact ⟨r a,hd,(hcD (r a) hd).trans ((hcK a haK).symm.trans hai)⟩
private lemma color_inner {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) {c : Block → Fin 12} {I₀ : Space}
    (hI₀ : I₀ ⊆ inner S) (hp : IsProper (L3 S ∪ I₀) c) :
    ∃ c' : Block → Fin 12, IsProper (L3 S ∪ inner S) c' ∧ ∀ b ∈ L3 S ∪ I₀, c' b = c b := by
  let K := L3 S
  have hl (v : Fin 12) (hv : v ∈ highPoints S) : deg K v ≤ 3 := by
    have hd8 := (mem_filter.mp hv).2
    have hsize : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (CriticalCore.sub hc hb)
    have hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
      fun a ha b hb he => Frame.linear h a (CriticalCore.sub hc ha) b (CriticalCore.sub hc hb) he
    have h1 := deg_eq_E2_add_L3 hsize v
    have h2 := deg_E2_add_two_L3_le_11 hsize hlin v
    change deg (L3 S) v ≤ 3
    omega
  have build (P : Space) (hP : P ⊆ inner S) :
      ∃ c' : Block → Fin 12, IsProper (K ∪ (P ∪ I₀)) c' ∧ ∀ b ∈ K ∪ I₀, c' b = c b := by
    induction P using Finset.induction_on with
    | empty => exact ⟨c,by simpa using hp,fun _ _ => rfl⟩
    | insert b P hb ih =>
      have hbI := hP (mem_insert_self _ _)
      have hP' := (subset_insert _ _).trans hP
      obtain ⟨c₁,hp₁,he₁⟩ := ih hP'
      by_cases hbi : b ∈ I₀
      · have heq : insert b P ∪ I₀ = P ∪ I₀ := by
          rw [insert_union,insert_eq_of_mem (mem_union_right _ hbi)]
        rw [heq]
        exact ⟨c₁,hp₁,he₁⟩
      have hPtot : P ∪ I₀ ⊆ inner S := union_subset hP' hI₀
      obtain ⟨v,w,hvw,rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hbI).1).2
      have hv := (mem_filter.mp hbI).2 (mem_insert_self _ _)
      have hw := (mem_filter.mp hbI).2 (mem_insert_of_mem (mem_singleton_self w))
      have hd : Disjoint K (P ∪ I₀) := by
        rw [disjoint_left]
        intro b h1 h2
        have h3 := (mem_filter.mp h1).2
        have h2' := (mem_filter.mp (mem_filter.mp (hPtot h2)).1).2
        omega
      have hno : ({v,w} : Block) ∉ K ∪ (P ∪ I₀) := by
        intro hm
        rcases mem_union.mp hm with hm | hm
        · have h3 := (mem_filter.mp hm).2
          have h2 := card_pair hvw
          omega
        · exact (mem_union.mp hm).elim hb hbi
      have hv5 : deg (K ∪ (P ∪ I₀)) v ≤ 5 := by
        rw [inc_partition hd]
        exact (Nat.add_le_add (hl v hv) ((degree_mono hPtot v).trans (inner_small hh hv)))
      have hw5 : deg (K ∪ (P ∪ I₀)) w ≤ 5 := by
        rw [inc_partition hd]
        exact (Nat.add_le_add (hl w hw) ((degree_mono hPtot w).trans (inner_small hh hw)))
      obtain ⟨c₂,hp₂,he₂⟩ := insert_pair_color hno hp₁ (by omega)
      refine ⟨c₂,?_,fun a ha => (he₂ a (mem_union.mpr ((mem_union.mp ha).imp id (mem_union_right P)))).trans (he₁ a ha)⟩
      have heq : K ∪ (insert ({v,w} : Block) P ∪ I₀) = insert ({v,w} : Block) (K ∪ (P ∪ I₀)) := by
        ext a
        simp only [mem_union,mem_insert]
        tauto
      exact heq.symm ▸ hp₂
  obtain ⟨c',hp',he'⟩ := build (inner S) (subset_refl _)
  rw [union_eq_left.mpr hI₀] at hp'
  exact ⟨c',hp',he'⟩


private lemma fiber_eq_of_eqOn {K : Space} {c g : Block → Fin 12} (h : ∀ b ∈ K, g b = c b) (i : Fin 12) :
    fiber K g i = fiber K c i := by
  ext b
  simp only [fiber,mem_filter]
  exact and_congr_right fun hb => by rw [h b hb]

set_option maxHeartbeats 2000000 in
private lemma color_stars {L S D J : Space} (h : Frame L) (hc : CriticalCore L S)
    (hh : (highPoints S).card = 3) (h9 : ∀ v ∈ highPoints S, 9 ≤ deg S v)
    (hD : D ⊆ centerTriples (L3 S) (highPoints S))
    (hJp : ∀ b ∈ J, highPoints S \ b ∈ inner S)
    (hLive : ∀ v ∈ highPoints S,
      ((D.filter fun b => v ∉ b ∧ b ∉ J)).card ≤ 2 ∧
      (4 ≤ deg (L3 S) v + deg (inner S) v → ((D.filter fun b => v ∉ b ∧ b ∉ J)).card ≤ 1))
    {c : Block → Fin 12} (hp : IsProper (L3 S ∪ inner S) c)
    (hTwo : ∀ i, (fiber (L3 S) c i).card ≤ 2)
    (hRep : ∀ i, 1 < (fiber (L3 S) c i).card → ∃ b ∈ D, c b = i)
    (hJc : ∀ b ∈ J, c (highPoints S \ b) = c b) : Colorable S := by
  let K := L3 S
  let H := highPoints S
  let I := inner S
  let collected (T : Block) := I ∪ T.biUnion (cross S)
  have hDK (b : Block) (hb : b ∈ D) : b ∈ K := (mem_filter.mp (mem_filter.mp (hD hb)).1).1
  have hcenter (b : Block) (hb : b ∈ D) : (b ∩ H).Nonempty :=
    (mem_filter.mp (mem_filter.mp (hD hb)).1).2
  have hgabs (T : Block) (hT : T ⊆ H) :
      ∃ g : Block → Fin 12, IsProper (K ∪ collected T) g ∧ ∀ b ∈ K ∪ I, g b = c b := by
    induction T using Finset.induction_on with
    | empty => exact ⟨c,by simpa [collected] using hp,fun _ _ => rfl⟩
    | insert v T hv ih =>
      have hTsub : T ⊆ H := (subset_insert _ _).trans hT
      have hvH := hT (mem_insert_self _ _)
      obtain ⟨g,hg,heg⟩ := ih hTsub
      let P := collected T
      let M := K ∪ P
      have hP : P ⊆ E2 S :=
        union_subset (filter_subset _ _) (biUnion_subset.mpr fun _ _ => cross_sub)
      have hd : Disjoint P (cross S v) := by
        rw [disjoint_union_left]
        refine ⟨cross_inner_disjoint, ?_⟩
        rw [disjoint_left]
        intro b hb hbx
        obtain ⟨w,hw,hbw⟩ := mem_biUnion.mp hb
        exact disjoint_left.mp (cross_disjoint (hTsub hw) hvH (fun he => hv (he ▸ hw))) hbw hbx
      have hPdeg : deg P v = deg I v := by
        change (inc P v).card = (inc I v).card
        congr 1
        ext b
        simp only [inc, mem_filter]
        constructor
        · rintro ⟨hb,hvb⟩
          rcases mem_union.mp hb with hb | hb
          · exact ⟨hb,hvb⟩
          · obtain ⟨u,hu,hbu⟩ := mem_biUnion.mp hb
            obtain ⟨w,hw,rfl⟩ := cross_repr (hTsub hu) hbu
            rcases mem_insert.mp hvb with h | he
            · exact (hv (h.symm ▸ hu)).elim
            · exact ((mem_sdiff.mp hw).2 ((mem_singleton.mp he) ▸ hvH)).elim
        · rintro ⟨hb,hbv⟩
          exact ⟨mem_union_left _ hb,hbv⟩
      have hKI : Disjoint K P := by
        rw [disjoint_left]
        intro a ha ha'
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp (hP ha')).2
        omega
      have hMdeg : deg M v = deg K v + deg I v := by
        rw [show M = K ∪ P from rfl,inc_partition hKI,hPdeg]
      have hFM : ∀ i, fiber K g i = fiber K c i :=
        fiber_eq_of_eqOn (fun b hb => heg b (mem_union_left _ hb))
      have hRepSub : repeats K g (free M g v) ⊆ (D.filter fun b => v ∉ b ∧ b ∉ J).image c := by
        intro i hi
        obtain ⟨hiC,hiR⟩ := mem_filter.mp hi
        rw [hFM] at hiR
        obtain ⟨b,hb,hbi⟩ := hRep i hiR
        have hbK := hDK b hb
        have hbg : g b = i := (heg b (mem_union_left _ hbK)).trans hbi
        have hnv : v ∉ b := fun hv => free_spec hiC (mem_union_left _ hbK) hv hbg
        have hnJ : b ∉ J := by
          intro hbJ
          have heI := hJp b hbJ
          have hvE : v ∈ H \ b := mem_sdiff.mpr ⟨hvH,hnv⟩
          have he := (heg (H \ b) (mem_union_right _ heI)).trans ((hJc b hbJ).trans hbi)
          exact free_spec hiC (mem_union_right _ (mem_union_left _ heI)) hvE he
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hnv,hnJ⟩,hbi⟩
      have hRC := (card_le_card hRepSub).trans card_image_le
      obtain ⟨g',hg',heg'⟩ := extend h hc hh hvH hP hd hg (h9 v hvH)
        (fun i => by rw [hFM]; exact hTwo i)
        (fun i hi => by
          rw [hFM] at hi
          obtain ⟨b,hb,hbc⟩ := hRep i hi
          exact ⟨b,mem_filter.mpr ⟨hDK b hb,(heg b (mem_union_left _ (hDK b hb))).trans hbc⟩,hcenter b hb⟩)
        (hRC.trans (hLive v hvH).1)
        (fun hs => hRC.trans ((hLive v hvH).2 (hMdeg ▸ hs)))
      refine ⟨g',?_,fun b hb => (heg' b ?_).trans (heg b hb)⟩
      · simpa [collected,P,biUnion_insert,union_assoc,union_comm,union_left_comm] using hg'
      · exact mem_union.mpr ((mem_union.mp hb).imp id (mem_union_left _))
  obtain ⟨g,hg,_⟩ := hgabs H (subset_refl _)
  have hS : K ∪ collected H = S := by
    apply Subset.antisymm
    · exact union_subset (filter_subset _ _) (union_subset
        ((filter_subset _ _).trans (filter_subset _ _))
        (biUnion_subset.mpr fun _ _ => cross_sub.trans (filter_subset _ _)))
    · intro b hb
      by_cases h3 : 3 ≤ b.card
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,h3⟩)
      have hb2 : b ∈ E2 S := mem_filter.mpr ⟨hb,by have := Frame.size h b (CriticalCore.sub hc hb); omega⟩
      apply mem_union_right
      by_cases hbH : b ⊆ H
      · exact mem_union_left _ (mem_filter.mpr ⟨hb2,hbH⟩)
      · obtain ⟨v,hv,hvb⟩ := CriticalCore.vertex_cover hc b hb2
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_filter.mpr ⟨hb2,hvb⟩,hbH⟩⟩)
  exact ⟨g,hS ▸ hg⟩

end E19HigherThreeStars

open E19HigherThreeStars in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro L S h hc _ hh _ h13 h15 _ h9 hfull
  have hprof (he : (L3 S).card = 15) := (hfull he).2.2
  obtain ⟨D,hD,hDc,J,hJ,hJi,hJp,hLive⟩ := choose_repeats h hc hh h9 h13 h15
    (fun he => ⟨(hprof he).1,fun v hv => ((hprof he).2 v hv).2⟩)
  obtain ⟨c,hp,hTwo,hRep,hJc⟩ := paint_repeats h hc hh h9 hD hDc hJ hJi hJp
  have hI₀ : J.image (fun b => highPoints S \ b) ⊆ inner S := image_subset_iff.mpr hJp
  obtain ⟨g,hg,heg⟩ := color_inner h hc hh hI₀ hp
  have hFM : ∀ i, fiber (L3 S) g i = fiber (L3 S) c i :=
    fiber_eq_of_eqOn (fun b hb => heg b (mem_union_left _ hb))
  have hDK (b : Block) (hb : b ∈ D) : b ∈ L3 S := (mem_filter.mp (mem_filter.mp (hD hb)).1).1
  exact CriticalCore.uncolorable hc (color_stars h hc hh h9 hD hJp hLive hg
    (fun i => by rw [hFM]; exact hTwo i)
    (fun i hi => by
      rw [hFM] at hi
      obtain ⟨b,hb,he⟩ := hRep i hi
      exact ⟨b,hb,(heg b (mem_union_left _ (hDK b hb))).trans he⟩)
    (fun b hb => by rw [heg _ (mem_union_right _ (mem_image.mpr ⟨b,hb,rfl⟩)),
      heg b (mem_union_left _ (hDK b (hJ hb))),hJc b hb]))
