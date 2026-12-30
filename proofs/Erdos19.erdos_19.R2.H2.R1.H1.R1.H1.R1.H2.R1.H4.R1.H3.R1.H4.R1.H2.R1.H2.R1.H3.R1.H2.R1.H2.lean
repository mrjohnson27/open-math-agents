import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Seven-color certificates for Branch 2144 with one outside triple. -/

namespace E19OutsideGroupProof

open private Point Shape Shape.bound Shape.lo Shape.hi Shape.full Shape.nodup Shape.size
  Maximal PaintCertificate Packed nextBlocks nextBlocks_mem maximal_prefix
  required missing masksUnion coverPairs pairs7 pool pop pop_eq count12 digit
  sameRows badRows clearBit readMask readMask_lt readMask_bit rowOrder
  read_as_move move_size refineRows groupMask orderFromGroups ordered_digits
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
open private outsideCount
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
open private group
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

private theorem count12_readMask {ord : List Point} (ho : ord.Perm rowOrder) {m : Nat} (hm : m < 4096) :
    count12 (readMask m ord) = count12 m := by
  rw [read_as_move ho, move_size _ hm]

private def groupOrder (g : Nat) : List Point :=
  rowOrder.filter fun i => g.testBit i.val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem groupOrder_len_fin :
    (List.range 4096).all (fun g => (groupOrder g).length == pop g) = true := by decide +kernel

private theorem groupOrder_length {g : Nat} (hg : g < 4096) :
    (groupOrder g).length = pop g :=
  beq_iff_eq.mp (List.all_eq_true.mp groupOrder_len_fin g (List.mem_range.mpr hg))

private theorem groupOrder_zero : groupOrder 0 = [] := by decide

private theorem readMask_append (m : Nat) (xs ys : List Point) :
    readMask m (xs ++ ys) = (readMask m ys <<< xs.length) ||| readMask m xs := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj : j < xs.length
  · have hj' : j < (xs ++ ys).length := by simp; omega
    rw [readMask_bit hj', readMask_bit hj, List.getElem_append_left hj]
    have hge : ¬ xs.length ≤ j := by omega
    simp [hge]
  · have hge : xs.length ≤ j := by omega
    have hlow : (readMask m xs).testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readMask_lt m xs)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [hlow, Bool.or_false]
    by_cases hy : j < xs.length + ys.length
    · have hj' : j < (xs ++ ys).length := by simp; omega
      have hsub : j - xs.length < ys.length := by omega
      rw [readMask_bit hj', List.getElem_append_right hge, readMask_bit hsub]
      simp [hge]
    · have hhigh : (readMask m (xs ++ ys)).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readMask_lt m (xs ++ ys))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by simp; omega)))
      have hhigh2 : (readMask m ys).testBit (j - xs.length) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readMask_lt m ys)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [hhigh, hhigh2]
      simp [hge]

private theorem testBit_and_eq_zero {g x : Nat} (h : g &&& x = 0) {j : Nat}
    (hg : g.testBit j = true) : x.testBit j = false := by
  have hb := congrArg (fun n => n.testBit j) h
  rw [Nat.testBit_and, hg, Bool.true_and, Nat.zero_testBit] at hb
  exact hb

private theorem testBit_and_eq_self {g x : Nat} (h : g &&& x = g) {j : Nat}
    (hg : g.testBit j = true) : x.testBit j = true := by
  have hb := congrArg (fun n => n.testBit j) h
  rw [Nat.testBit_and, hg, Bool.true_and] at hb
  exact hb

private theorem readMask_groupOrder_zero {g x : Nat} (h : g &&& x = 0) :
    readMask x (groupOrder g) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < (groupOrder g).length
  · rw [readMask_bit hj]
    have hm : (groupOrder g)[j] ∈ groupOrder g := List.getElem_mem hj
    have hgt : g.testBit ((groupOrder g)[j]).val = true := (List.mem_filter.mp hm).2
    exact testBit_and_eq_zero h hgt
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readMask_lt x (groupOrder g))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

private theorem readMask_groupOrder_all {g x : Nat} (hg : g < 4096) (h : g &&& x = g) :
    readMask x (groupOrder g) = (1 <<< pop g) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hlen : (groupOrder g).length = pop g := groupOrder_length hg
  rw [show (1 <<< pop g) - 1 = 2 ^ (pop g) - 1 by simp [Nat.shiftLeft_eq],
    Nat.testBit_two_pow_sub_one]
  by_cases hj : j < pop g
  · have hj' : j < (groupOrder g).length := hlen.symm ▸ hj
    rw [readMask_bit hj']
    have hm : (groupOrder g)[j] ∈ groupOrder g := List.getElem_mem hj'
    have hgt : g.testBit ((groupOrder g)[j]).val = true := (List.mem_filter.mp hm).2
    simp [hj, testBit_and_eq_self h hgt]
  · simp only [decide_eq_false (show ¬ j < pop g from hj)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (readMask_lt x (groupOrder g))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

private theorem sub_and_lt {g c : Nat} (hg : g < 4096) : g &&& c < 4096 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hg

private theorem xor_and_lt {g c : Nat} (hg : g < 4096) : g ^^^ (g &&& c) < 4096 := by
  have hle : (g ^^^ (g &&& c)) ||| g = g := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
    cases g.testBit j <;> cases c.testBit j <;> rfl
  have h1 : g ^^^ (g &&& c) ≤ (g ^^^ (g &&& c)) ||| g := Nat.left_le_or
  rw [hle] at h1
  omega

private theorem pop_split {g c : Nat} (hg : g < 4096) :
    pop (g &&& c) + pop (g ^^^ (g &&& c)) = pop g := by
  have hperm : ((groupOrder (g &&& c)) ++ (groupOrder (g ^^^ (g &&& c)))).Perm (groupOrder g) := by
    have hnd1 : (groupOrder (g &&& c)).Nodup := (List.nodup_finRange 12).filter _
    have hnd2 : (groupOrder (g ^^^ (g &&& c))).Nodup := (List.nodup_finRange 12).filter _
    have hndg : (groupOrder g).Nodup := (List.nodup_finRange 12).filter _
    have hdisj : ∀ i ∈ groupOrder (g &&& c), i ∉ groupOrder (g ^^^ (g &&& c)) := by
      intro i hi1 hi2
      have h1 := (List.mem_filter.mp hi1).2
      have h2 := (List.mem_filter.mp hi2).2
      rw [Nat.testBit_and] at h1
      rw [Nat.testBit_xor, Nat.testBit_and] at h2
      cases hg' : g.testBit i.val <;> cases hc' : c.testBit i.val <;> simp_all
    have hnd : ((groupOrder (g &&& c)) ++ (groupOrder (g ^^^ (g &&& c)))).Nodup :=
      List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb he => hdisj a ha (he ▸ hb)⟩
    apply (List.perm_ext_iff_of_nodup hnd hndg).mpr
    intro i
    simp only [List.mem_append, groupOrder, List.mem_filter, rowOrder, List.mem_finRange, true_and,
      Nat.testBit_and, Nat.testBit_xor]
    cases g.testBit i.val <;> cases c.testBit i.val <;> simp
  have hlen := hperm.length_eq
  rw [List.length_append, groupOrder_length (sub_and_lt hg),
    groupOrder_length (xor_and_lt hg), groupOrder_length hg] at hlen
  exact hlen

private theorem orderFromGroups_append (xs ys : List Nat) :
    orderFromGroups (xs ++ ys) = orderFromGroups ys ++ orderFromGroups xs := by
  simp [orderFromGroups, List.reverse_append, List.flatMap_append]

private theorem orderFromGroups_singleton (g : Nat) :
    orderFromGroups [g] = groupOrder g := by
  simp [orderFromGroups, groupOrder]

private theorem orderFromGroups_nil : orderFromGroups [] = [] := rfl

private theorem orderFromGroups_refine_single (g c : Nat) :
    orderFromGroups (refineRows [g] c) = groupOrder (g ^^^ (g &&& c)) ++ groupOrder (g &&& c) := by
  unfold refineRows
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  by_cases hy : g &&& c = 0 <;> by_cases hn : g ^^^ (g &&& c) = 0
  · have hg0 : g = 0 := by rw [hy, Nat.xor_zero] at hn; exact hn
    simp [hg0, orderFromGroups_nil, groupOrder_zero]
  · have hgne : g ≠ 0 := by intro h0; subst h0; simp at hn
    simp [hy, hgne, orderFromGroups_singleton, groupOrder_zero]
  · simp [hy, hn, orderFromGroups_singleton, groupOrder_zero]
  · simp only [beq_iff_eq, hy, hn, ↓reduceIte, List.cons_append, List.nil_append]
    rw [show [g &&& c, g ^^^ (g &&& c)] = [g &&& c] ++ [g ^^^ (g &&& c)] from rfl,
      orderFromGroups_append, orderFromGroups_singleton, orderFromGroups_singleton]

private theorem orderFromGroups_refine_length {gs : List Nat} (hg : ∀ g ∈ gs, g < 4096) (c : Nat) :
    (orderFromGroups (refineRows gs c)).length = (orderFromGroups gs).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hlt : g < 4096 := hg g (by simp)
    have hr : refineRows (g :: gs) c = refineRows [g] c ++ refineRows gs c := by simp [refineRows]
    rw [hr, orderFromGroups_append, List.length_append, ih (fun x hx => hg x (by simp [hx])),
      orderFromGroups_refine_single, List.length_append,
      groupOrder_length (xor_and_lt hlt), groupOrder_length (sub_and_lt hlt),
      show orderFromGroups (g :: gs) = orderFromGroups gs ++ groupOrder g by
        simpa [orderFromGroups_singleton] using orderFromGroups_append [g] gs,
      List.length_append, groupOrder_length hlt]
    have hs := pop_split (c := c) hlt
    omega

private def ConstOn (gs : List Nat) (x : Nat) : Prop :=
  ∀ g ∈ gs, g &&& x = 0 ∨ g &&& x = g

private theorem and_zero_piece1 {g c x : Nat} (h0 : g &&& x = 0) : (g &&& c) &&& x = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  have hb := congrArg (fun n => n.testBit j) h0
  rw [Nat.testBit_and, Nat.zero_testBit] at hb
  rw [Nat.testBit_and, Nat.testBit_and, Nat.zero_testBit]
  cases hg' : g.testBit j <;> cases hc' : c.testBit j <;> cases hx' : x.testBit j <;> simp_all

private theorem and_zero_piece2 {g c x : Nat} (h0 : g &&& x = 0) : (g ^^^ (g &&& c)) &&& x = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  have hb := congrArg (fun n => n.testBit j) h0
  rw [Nat.testBit_and, Nat.zero_testBit] at hb
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
  cases hg' : g.testBit j <;> cases hc' : c.testBit j <;> cases hx' : x.testBit j <;> simp_all

private theorem and_self_piece1 {g c x : Nat} (hall : g &&& x = g) :
    (g &&& c) &&& x = g &&& c := by
  apply Nat.eq_of_testBit_eq; intro j
  have hb := congrArg (fun n => n.testBit j) hall
  rw [Nat.testBit_and] at hb
  rw [Nat.testBit_and, Nat.testBit_and]
  cases hg' : g.testBit j <;> cases hc' : c.testBit j <;> cases hx' : x.testBit j <;> simp_all

private theorem and_self_piece2 {g c x : Nat} (hall : g &&& x = g) :
    (g ^^^ (g &&& c)) &&& x = g ^^^ (g &&& c) := by
  apply Nat.eq_of_testBit_eq; intro j
  have hb := congrArg (fun n => n.testBit j) hall
  rw [Nat.testBit_and] at hb
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
  cases hg' : g.testBit j <;> cases hc' : c.testBit j <;> cases hx' : x.testBit j <;> simp_all

private theorem constOn_refine_preserve {gs : List Nat} {x : Nat} (hc : ConstOn gs x) (c : Nat) :
    ConstOn (refineRows gs c) x := by
  intro g' hg'
  unfold refineRows at hg'
  obtain ⟨g, hgm, hge⟩ := List.mem_flatMap.mp hg'
  have hpiece : g' = g &&& c ∨ g' = g ^^^ (g &&& c) := by
    simp only [List.mem_append] at hge
    rcases hge with h1 | h2
    · split at h1 <;> simp_all
    · split at h2 <;> simp_all
  rcases hc g hgm with h0 | hall
  · left; rcases hpiece with rfl | rfl
    · exact and_zero_piece1 h0
    · exact and_zero_piece2 h0
  · right; rcases hpiece with rfl | rfl
    · exact and_self_piece1 hall
    · exact and_self_piece2 hall

private theorem constOn_refine_self (gs : List Nat) (c : Nat) :
    ConstOn (refineRows gs c) c := by
  intro g' hg'
  unfold refineRows at hg'
  obtain ⟨g, _, hge⟩ := List.mem_flatMap.mp hg'
  simp only [List.mem_append] at hge
  rcases hge with h1 | h2
  · split at h1
    · simp at h1
    · simp only [List.mem_singleton] at h1; subst h1
      right; apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_and]; cases g.testBit j <;> cases c.testBit j <;> rfl
  · split at h2
    · simp at h2
    · simp only [List.mem_singleton] at h2; subst h2
      left; apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
      cases g.testBit j <;> cases c.testBit j <;> rfl

private theorem readMask_refine_const {gs : List Nat} {x : Nat}
    (hg : ∀ g ∈ gs, g < 4096) (hx : ConstOn gs x) (c : Nat) :
    readMask x (orderFromGroups (refineRows gs c)) = readMask x (orderFromGroups gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hlt : g < 4096 := hg g (by simp)
    have hgt : ∀ y ∈ gs, y < 4096 := fun y hy => hg y (by simp [hy])
    have hxt : ConstOn gs x := fun y hy => hx y (by simp [hy])
    have hr : refineRows (g :: gs) c = refineRows [g] c ++ refineRows gs c := by simp [refineRows]
    have ho : orderFromGroups (g :: gs) = orderFromGroups gs ++ groupOrder g := by
      simpa [orderFromGroups_singleton] using orderFromGroups_append [g] gs
    rw [hr, orderFromGroups_append, ho, readMask_append, readMask_append,
      ih hgt hxt, orderFromGroups_refine_length hgt c, orderFromGroups_refine_single, readMask_append]
    congr 1; congr 1
    rcases hx g (by simp) with h0 | hall
    · rw [readMask_groupOrder_zero (and_zero_piece1 h0),
        readMask_groupOrder_zero (and_zero_piece2 h0),
        readMask_groupOrder_zero h0]
      simp
    · rw [readMask_groupOrder_all (sub_and_lt hlt) (and_self_piece1 hall),
        readMask_groupOrder_all (xor_and_lt hlt) (and_self_piece2 hall),
        readMask_groupOrder_all hlt hall,
        groupOrder_length (xor_and_lt hlt)]
      have hs := pop_split (c := c) hlt
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
      rw [show (2 ^ pop (g &&& c) - 1) * 2 ^ pop (g ^^^ (g &&& c)) =
          (2 ^ pop (g &&& c) - 1) <<< pop (g ^^^ (g &&& c)) by simp [Nat.shiftLeft_eq],
        Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hj1 : j < pop (g ^^^ (g &&& c))
      · have hj2 : j < pop g := by omega
        have hnge : ¬ pop (g ^^^ (g &&& c)) ≤ j := by omega
        simp [hj1, hj2, hnge]
      · have hge : pop (g ^^^ (g &&& c)) ≤ j := by omega
        by_cases hj2 : j < pop g
        · have hj3 : j - pop (g ^^^ (g &&& c)) < pop (g &&& c) := by omega
          simp [hj1, hj2, hge, hj3]
        · have hj3 : ¬ j - pop (g ^^^ (g &&& c)) < pop (g &&& c) := by omega
          simp [hj1, hj2, hge, hj3]

private theorem foldl_groupMask_shift (c : Nat) (gs : List Nat) (acc : Nat)
    (hg : ∀ g ∈ gs, g < 4096) :
    gs.foldl (fun a g =>
      let n := pop g
      let k := pop (g &&& c)
      (a <<< n) ||| (((1 <<< k) - 1) <<< (n - k))) acc =
    (acc <<< (orderFromGroups gs).length) ||| groupMask c gs := by
  induction gs generalizing acc with
  | nil =>
    simp [groupMask, orderFromGroups_nil]
  | cons g gs ih =>
    have hlt : g < 4096 := hg g (by simp)
    have hgt : ∀ y ∈ gs, y < 4096 := fun y hy => hg y (by simp [hy])
    simp only [groupMask, List.foldl_cons]
    rw [ih _ hgt, ih _ hgt]
    have ho : (orderFromGroups (g :: gs)).length = (orderFromGroups gs).length + pop g := by
      rw [show orderFromGroups (g :: gs) = orderFromGroups gs ++ groupOrder g by
        simpa [orderFromGroups_singleton] using orderFromGroups_append [g] gs,
        List.length_append, groupOrder_length hlt]
    rw [ho, Nat.shiftLeft_or_distrib, Nat.shiftLeft_add, Nat.or_assoc,
      ← Nat.shiftLeft_add, Nat.add_comm (pop g), Nat.shiftLeft_add]
    simp [Nat.zero_shiftLeft, Nat.zero_or]

private theorem readMask_refine_self {gs : List Nat} (hg : ∀ g ∈ gs, g < 4096) (c : Nat) :
    readMask c (orderFromGroups (refineRows gs c)) = groupMask c gs := by
  induction gs with
  | nil => simp [refineRows, orderFromGroups, groupMask, readMask]
  | cons g gs ih =>
    have hlt : g < 4096 := hg g (by simp)
    have hgt : ∀ y ∈ gs, y < 4096 := fun y hy => hg y (by simp [hy])
    have hr : refineRows (g :: gs) c = refineRows [g] c ++ refineRows gs c := by simp [refineRows]
    rw [hr, orderFromGroups_append, readMask_append, ih hgt,
      orderFromGroups_refine_length hgt c, orderFromGroups_refine_single, readMask_append]
    have h0 : (g ^^^ (g &&& c)) &&& c = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
      cases g.testBit j <;> cases c.testBit j <;> rfl
    have h1 : (g &&& c) &&& c = g &&& c := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_and]
      cases g.testBit j <;> cases c.testBit j <;> rfl
    rw [readMask_groupOrder_zero h0, readMask_groupOrder_all (sub_and_lt hlt) h1,
      groupOrder_length (xor_and_lt hlt), Nat.or_zero]
    have hs := pop_split (c := c) hlt
    have hdiff : pop (g ^^^ (g &&& c)) = pop g - pop (g &&& c) := by omega
    rw [hdiff]
    unfold groupMask
    rw [List.foldl_cons]
    have hfold := foldl_groupMask_shift c gs
      ((0 <<< pop g) ||| (((1 <<< pop (g &&& c)) - 1) <<< (pop g - pop (g &&& c)))) hgt
    rw [hfold]
    simp [groupMask, Nat.zero_shiftLeft, Nat.zero_or]

private def Partition (gs : List Nat) : Prop :=
  (∀ g ∈ gs, g < 4096) ∧
  gs.Pairwise (fun a b => a &&& b = 0) ∧
  masksUnion gs = 4095

private theorem masksUnion_bit (xs : List Nat) (j : Nat) :
    (masksUnion xs).testBit j = true ↔ ∃ a ∈ xs, a.testBit j = true := by
  induction xs with
  | nil => simp [masksUnion]
  | cons a as ih =>
    change (a ||| masksUnion as).testBit j = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b, hb, h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, hb, h⟩

private theorem partition_init : Partition [3968, 127] := by
  refine ⟨?_, ?_, by decide⟩
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> decide
  · simp

private theorem pairwise_refine {gs : List Nat} (hpw : gs.Pairwise (fun a b => a &&& b = 0))
    (c : Nat) : (refineRows gs c).Pairwise (fun a b => a &&& b = 0) := by
  induction gs with
  | nil => simp [refineRows]
  | cons g gs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hr : refineRows (g :: gs) c = refineRows [g] c ++ refineRows gs c := by simp [refineRows]
    rw [hr, List.pairwise_append]
    refine ⟨?_, ih htail, ?_⟩
    · unfold refineRows; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split <;> split <;> simp
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
      cases g.testBit j <;> cases c.testBit j <;> rfl
    · intro a ha b hb
      obtain ⟨g1, hg1, ha1⟩ := List.mem_flatMap.mp ha
      obtain ⟨g2, hg2, hb2⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_singleton] at hg1; subst g1
      have hdis := hhead g2 hg2
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit, Nat.testBit_and]
      have hdj := congrArg (fun n => n.testBit j) hdis
      rw [Nat.testBit_and, Nat.zero_testBit] at hdj
      have ha_sub : a.testBit j = true → g.testBit j = true := by
        simp only [List.mem_append] at ha1
        rcases ha1 with h1 | h2
        · split at h1
          · simp at h1
          · simp only [List.mem_singleton] at h1; subst h1
            rw [Nat.testBit_and]; intro h; exact (Bool.and_eq_true_iff.mp h).1
        · split at h2
          · simp at h2
          · simp only [List.mem_singleton] at h2; subst h2
            rw [Nat.testBit_xor, Nat.testBit_and]
            cases g.testBit j <;> cases c.testBit j <;> simp
      have hb_sub : b.testBit j = true → g2.testBit j = true := by
        simp only [List.mem_append] at hb2
        rcases hb2 with h1 | h2
        · split at h1
          · simp at h1
          · simp only [List.mem_singleton] at h1; subst h1
            rw [Nat.testBit_and]; intro h; exact (Bool.and_eq_true_iff.mp h).1
        · split at h2
          · simp at h2
          · simp only [List.mem_singleton] at h2; subst h2
            rw [Nat.testBit_xor, Nat.testBit_and]
            cases g2.testBit j <;> cases c.testBit j <;> simp
      cases ha' : a.testBit j
      · simp
      · cases hb' : b.testBit j
        · simp
        · rw [ha_sub ha', hb_sub hb'] at hdj; contradiction

private theorem partition_refine {gs : List Nat} (hp : Partition gs) (c : Nat) :
    Partition (refineRows gs c) := by
  obtain ⟨hbnd, hpw, hunion⟩ := hp
  refine ⟨?_, pairwise_refine hpw c, ?_⟩
  · intro g' hg'
    obtain ⟨g, hgm, hge⟩ := List.mem_flatMap.mp hg'
    have hlt := hbnd g hgm
    simp only [List.mem_append] at hge
    rcases hge with h1 | h2
    · split at h1 <;> simp_all [sub_and_lt hlt]
    · split at h2 <;> simp_all [xor_and_lt hlt]
  · apply Nat.eq_of_testBit_eq; intro j
    rw [← hunion]
    apply Bool.eq_iff_iff.mpr
    rw [masksUnion_bit, masksUnion_bit]
    constructor
    · rintro ⟨a, ha, haj⟩
      obtain ⟨g, hgm, hge⟩ := List.mem_flatMap.mp ha
      refine ⟨g, hgm, ?_⟩
      simp only [List.mem_append] at hge
      rcases hge with h1 | h2
      · split at h1
        · simp at h1
        · simp only [List.mem_singleton] at h1; subst h1
          rw [Nat.testBit_and] at haj; exact (Bool.and_eq_true_iff.mp haj).1
      · split at h2
        · simp at h2
        · simp only [List.mem_singleton] at h2; subst h2
          rw [Nat.testBit_xor, Nat.testBit_and] at haj
          cases hg' : g.testBit j <;> cases hc' : c.testBit j <;> simp_all
    · rintro ⟨g, hgm, hgj⟩
      by_cases hcj : c.testBit j = true
      · have hne : g &&& c ≠ 0 := by
          intro hz
          have hb := congrArg (fun n => n.testBit j) hz
          rw [Nat.testBit_and, hgj, hcj, Nat.zero_testBit] at hb
          contradiction
        refine ⟨g &&& c, List.mem_flatMap.mpr ⟨g, hgm, List.mem_append_left _ ?_⟩, ?_⟩
        · simp [hne]
        · rw [Nat.testBit_and, hgj, hcj]; rfl
      · have hcf : c.testBit j = false := Bool.eq_false_iff.mpr hcj
        have hne : g ^^^ (g &&& c) ≠ 0 := by
          intro hz
          have hb := congrArg (fun n => n.testBit j) hz
          rw [Nat.testBit_xor, Nat.testBit_and, hgj, hcf, Nat.zero_testBit] at hb
          contradiction
        refine ⟨g ^^^ (g &&& c), List.mem_flatMap.mpr ⟨g, hgm, List.mem_append_right _ ?_⟩, ?_⟩
        · simp [hne]
        · rw [Nat.testBit_xor, Nat.testBit_and, hgj, hcf]; rfl

private theorem orderFromGroups_perm {gs : List Nat} (hp : Partition gs) :
    (orderFromGroups gs).Perm rowOrder := by
  obtain ⟨_, hpw, hunion⟩ := hp
  have hrev : gs.reverse.Pairwise (fun a b => a &&& b = 0) :=
    List.pairwise_reverse.mpr (hpw.imp fun h => (Nat.and_comm _ _).trans h)
  have hnd : (orderFromGroups gs).Nodup := by
    unfold orderFromGroups
    have : ∀ (ls : List Nat), ls.Pairwise (fun a b => a &&& b = 0) →
        (ls.flatMap fun g => rowOrder.filter fun i => g.testBit i.val).Nodup := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons g ls ih =>
        obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hls
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨(List.nodup_finRange 12).filter _, ih ht, ?_⟩
        intro a ha b hb he
        subst b
        have hg1 := (List.mem_filter.mp ha).2
        obtain ⟨g2, hg2m, hmem2⟩ := List.mem_flatMap.mp hb
        have hg2 := (List.mem_filter.mp hmem2).2
        have hd := congrArg (fun n => n.testBit a.val) (hh g2 hg2m)
        rw [Nat.testBit_and, hg1, hg2, Nat.zero_testBit] at hd
        contradiction
    exact this gs.reverse hrev
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 12)).mpr
  intro i
  simp only [orderFromGroups, List.mem_flatMap, List.mem_reverse, List.mem_filter,
    rowOrder, List.mem_finRange, true_and, iff_true]
  have hb : (masksUnion gs).testBit i.val = true := by
    rw [hunion, show (4095 : Nat) = 2 ^ 12 - 1 by decide, Nat.testBit_two_pow_sub_one]
    simp [i.isLt]
  exact (masksUnion_bit gs i.val).mp hb

private def guidedTape : List Nat → List Nat → List Nat → Nat → Option Nat
  | [], _, _, _ => none
  | b :: tail, rem, g, w =>
    let idx := w &&& 15
    match rem[idx]? with
    | none => none
    | some c =>
      let v := groupMask c g
      if b < v then some (w >>> 4)
      else if v == b then guidedTape tail (rem.eraseIdx idx) (refineRows g c) (w >>> 4)
      else none

private theorem perm_eraseIdx_cons {α : Type} {xs : List α} {idx : Nat} {c : α}
    (h : xs[idx]? = some c) : (c :: xs.eraseIdx idx).Perm xs := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons a as ih =>
    cases idx with
    | zero =>
      simp at h; subst h; simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.eraseIdx_cons_succ]
      exact (List.Perm.swap a c _).trans ((ih h).cons a)

private theorem lex_append_left {α : Type} {r : α → α → Prop} (xs : List α) {ys zs : List α}
    (h : List.Lex r ys zs) : List.Lex r (xs ++ ys) (xs ++ zs) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .cons ih

private theorem guidedTape_aux {bs pre ref rem rev gs : List Nat} {w w' : Nat}
    (hbs : bs = pre ++ ref)
    (hperm : (rev.reverse ++ rem).Perm bs)
    (hlen : rev.length = pre.length)
    (hpart : Partition gs)
    (hinv : ∀ i (hi : i < pre.length),
      let x := rev.reverse[i]'(by simpa [hlen] using hi)
      ConstOn gs x ∧ readMask x (orderFromGroups gs) = pre[i] ∧ count12 x = count12 pre[i])
    (hrem : ∀ a ∈ rem, a < 4096 ∧ count12 a = 3)
    (href : ∀ a ∈ ref, a < 4096 ∧ count12 a = 3)
    (hg : guidedTape ref rem gs w = some w') :
    ¬ Maximal bs := by
  induction ref generalizing pre rem rev gs w with
  | nil => simp [guidedTape] at hg
  | cons b tail ih =>
    unfold guidedTape at hg
    cases hget : rem[w &&& 15]? with
    | none => simp [hget] at hg
    | some c =>
      simp only [hget] at hg
      have hcmem : c ∈ rem := List.mem_of_getElem? hget
      have hcbnd : c < 4096 := (hrem c hcmem).1
      have hc3 : count12 c = 3 := (hrem c hcmem).2
      have hb3 : count12 b = 3 := (href b (by simp)).2
      have hpart' : Partition (refineRows gs c) := partition_refine hpart c
      have hread_c : readMask c (orderFromGroups (refineRows gs c)) = groupMask c gs :=
        readMask_refine_self hpart.1 c
      have hconst_c : ConstOn (refineRows gs c) c := constOn_refine_self gs c
      have hperm' : ((c :: rev).reverse ++ rem.eraseIdx (w &&& 15)).Perm bs := by
        have h1 : (c :: rem.eraseIdx (w &&& 15)).Perm rem := perm_eraseIdx_cons hget
        have h2 : (rev.reverse ++ (c :: rem.eraseIdx (w &&& 15))).Perm (rev.reverse ++ rem) :=
          h1.append_left rev.reverse
        have h3 : (c :: rev).reverse ++ rem.eraseIdx (w &&& 15) =
            rev.reverse ++ (c :: rem.eraseIdx (w &&& 15)) := by simp
        rw [h3]
        exact h2.trans hperm
      by_cases hlt : b < groupMask c gs
      · intro hmax
        let alt := (c :: rev).reverse ++ rem.eraseIdx (w &&& 15)
        let ord := orderFromGroups (refineRows gs c)
        have hord : ord.Perm rowOrder := orderFromGroups_perm hpart'
        apply hmax alt hperm' ord hord
        have hpref_eq : rev.reverse.map (fun a => readMask a ord) = pre := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2
            simp only [List.getElem_map]
            have hi := hinv i hi2
            rw [readMask_refine_const hpart.1 hi.1 c, hi.2.1]
        have halt_eq : alt.map (fun a => readMask a ord) =
            pre ++ readMask c ord :: (rem.eraseIdx (w &&& 15)).map (fun a => readMask a ord) := by
          simp [alt, hpref_eq]
        rw [halt_eq, hbs, List.map_append, List.map_append, List.map_cons, List.map_cons]
        apply lex_append_left
        apply List.Lex.rel
        unfold digit
        rw [count12_readMask hord hcbnd, hc3, hb3, hread_c]
        omega
      · simp only [hlt, if_false] at hg
        by_cases heq : (groupMask c gs == b) = true
        · simp only [heq, if_true] at hg
          have hveq : groupMask c gs = b := beq_iff_eq.mp heq
          refine ih (pre := pre ++ [b]) (rem := rem.eraseIdx (w &&& 15))
            (rev := c :: rev) (gs := refineRows gs c) (w := w >>> 4)
            (by simpa [List.append_assoc] using hbs) hperm' (by simp [hlen]) hpart' ?_ ?_ ?_ hg
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlti : i < pre.length
            · have hi0 := hinv i hlti
              have hget1 : ((c :: rev).reverse)[i]'(by simp [hlen]; omega) =
                  rev.reverse[i]'(by simpa [hlen] using hlti) := by
                simp only [List.reverse_cons]
                rw [List.getElem_append_left (by simp [hlen]; omega)]
              have hget2 : (pre ++ [b])[i]'(by simp; omega) = pre[i]'hlti :=
                List.getElem_append_left hlti
              simp only [hget1, hget2]
              exact ⟨constOn_refine_preserve hi0.1 c,
                (readMask_refine_const hpart.1 hi0.1 c).trans hi0.2.1, hi0.2.2⟩
            · have hieq : i = pre.length := by omega
              subst hieq
              have hget1 : ((c :: rev).reverse)[pre.length]'(by simp [hlen]) = c := by
                simp only [List.reverse_cons]
                rw [List.getElem_append_right (by simp [hlen])]
                simp [hlen]
              have hget2 : (pre ++ [b])[pre.length]'(by simp) = b := by simp
              simp only [hget1, hget2]
              exact ⟨hconst_c, hread_c.trans hveq, hc3.trans hb3.symm⟩
          · intro a ha
            exact hrem a (List.mem_of_mem_eraseIdx ha)
          · intro a ha
            exact href a (List.mem_cons_of_mem b ha)
        · simp [heq] at hg

private theorem guidedTape_sound {tail : List Nat} {w w' : Nat}
    (ht : ∀ a ∈ tail, a < 4096 ∧ count12 a = 3)
    (hg : guidedTape tail tail [3968, 127] w = some w') :
    ¬ Maximal (3968 :: tail) := by
  refine guidedTape_aux (bs := 3968 :: tail) (pre := [3968]) (ref := tail)
    (rem := tail) (rev := [3968]) (gs := [3968, 127]) rfl (List.Perm.refl _) rfl partition_init ?_ ht ht hg
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  refine ⟨?_, ?_, rfl⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    change g &&& 3968 = 0 ∨ g &&& 3968 = g
    rcases hg with rfl | rfl
    · right; decide
    · left; decide
  · change readMask 3968 (orderFromGroups [3968, 127]) = 3968
    decide

private abbrev Entry := Nat × Fin 7
private def shifted (a : Entry) : Nat := a.1 <<< (12 * a.2.val)

private def packedCheck : List Entry → Nat → Bool
  | [], _ => true
  | a :: as, u =>
    let x := shifted a
    u &&& x == 0 && packedCheck as (u ||| x)

private theorem packedCheck_sound {rs : List Entry} {u : Nat}
    (h : packedCheck rs u = true) :
    (∀ a ∈ rs, u &&& shifted a = 0) ∧
      rs.Pairwise (fun a b => shifted a &&& shifted b = 0) := by
  induction rs generalizing u with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hp⟩ := ih ht
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact beq_iff_eq.mp ha
      · exact (Nat.or_eq_zero_iff.mp ((Nat.and_or_distrib_right ..).symm.trans (hc b hb))).1
    · intro b hb
      exact (Nat.or_eq_zero_iff.mp ((Nat.and_or_distrib_right ..).symm.trans (hc b hb))).2

private theorem disjoint_entries {xs : List Entry}
    (h : xs.Pairwise (fun a b => shifted a &&& shifted b = 0)) {a b : Entry}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) : shifted a &&& shifted b = 0 := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hc, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      rcases List.mem_cons.mp hb with eq | hb
      · exact (hab eq.symm).elim
      · exact hc _ hb
    · rcases List.mem_cons.mp hb with eq | hb
      · subst b
        exact (Nat.and_comm _ _).trans (hc _ ha)
      · exact ih hs ha hb

private theorem packed_of_check {as : List Entry} (h : packedCheck as 0 = true) :
    Packed [as.map Prod.fst] := by
  classical
  have he (a : Nat) (ha : a ∈ as.map Prod.fst) : ∃ b : Fin 7, (a,b) ∈ as := by
    obtain ⟨⟨x,b⟩,hm,rfl⟩ := List.mem_map.mp ha
    exact ⟨b, hm⟩
  let c := fun a : Nat => if ha : a ∈ as.map Prod.fst then (he a ha).choose else 0
  have hc (a : Nat) (ha : a ∈ as.map Prod.fst) : (a,c a) ∈ as := by
    simpa only [c, dif_pos ha] using (he a ha).choose_spec
  refine ⟨c, ?_⟩
  intro a ha b hb hne hmeet heq
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at ha hb
  have hd := disjoint_entries (packedCheck_sound h).2 (hc a ha) (hc b hb)
    (fun e => hne (congrArg Prod.fst e))
  unfold shifted at hd
  simp only [heq] at hd
  rw [← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq_zero_iff] at hd
  exact hmeet hd

private theorem coverPair_mem (p i j : Nat) (hij : i < j) (hj : j < 7) :
    (p ||| (1 <<< i), p ||| (1 <<< j)) ∈ coverPairs p := by
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
  have hb : ((List.range 7).drop (i+1))[j-(i+1)]? = some j := by
    rw [List.getElem?_drop]
    have he : (i+1)+(j-(i+1)) = j := by omega
    rw [he]
    simp [hj]
  exact List.mem_of_getElem? hb

private def checkCross : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | p :: ps, w, u =>
    let i := w &&& 7
    let j := (w >>> 3) &&& 7
    let c1 := (w >>> 6) &&& 7
    let c2 := (w >>> 9) &&& 7
    let x1 := (p ||| (1 <<< i)) <<< (12 * c1)
    let x2 := (p ||| (1 <<< j)) <<< (12 * c2)
    i < j && j < 7 && c1 < 7 && c2 < 7 &&
      u &&& x1 == 0 && (u ||| x1) &&& x2 == 0 &&
      checkCross ps (w >>> 12) (u ||| x1 ||| x2)

private def packedSkip (b : Nat) : List Nat → Nat → List Nat → Nat → Bool
  | [], w, ps, u => checkCross ps w u
  | p :: qs, w, ps, u =>
    if p &&& b == p then packedSkip b qs w ps u
    else
      let c := w &&& 7
      let x := p <<< (12 * c)
      c < 7 && u &&& x == 0 && packedSkip b qs (w >>> 3) ps (u ||| x)

private def packedBlocks : List Nat → Nat → List Nat → List Nat → Nat → Nat → Bool
  | [], b, openP, ps, w, u =>
    let c := w &&& 7
    let x := b <<< (12 * c)
    c < 7 && u &&& x == 0 && packedSkip b openP (w >>> 3) ps (u ||| x)
  | a :: as, b, openP, ps, w, u =>
    let c := w &&& 7
    let x := a <<< (12 * c)
    c < 7 && u &&& x == 0 && packedBlocks as b openP ps (w >>> 3) (u ||| x)

private theorem checkCross_sound {ps : List Nat} {w u : Nat} (h : checkCross ps w u = true) :
    ∃ es : List Entry, packedCheck es u = true ∧
      ∀ p ∈ ps, ∃ ab ∈ coverPairs p, ab.1 ∈ es.map Prod.fst ∧ ab.2 ∈ es.map Prod.fst := by
  induction ps generalizing w u with
  | nil => exact ⟨[], rfl, fun _ hp => by simp at hp⟩
  | cons p ps ih =>
    unfold checkCross at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hij, hj⟩, hc1⟩, hc2⟩, hu1⟩, hu2⟩, hrest⟩ := h
    obtain ⟨es, hck, hcov⟩ := ih hrest
    let e1 : Entry := (p ||| (1 <<< (w &&& 7)), ⟨(w >>> 6) &&& 7, hc1⟩)
    let e2 : Entry := (p ||| (1 <<< ((w >>> 3) &&& 7)), ⟨(w >>> 9) &&& 7, hc2⟩)
    refine ⟨e1 :: e2 :: es, ?_, ?_⟩
    · simp only [packedCheck, shifted, e1, e2, hu1, hu2, beq_self_eq_true, Bool.true_and, hck]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨(e1.1, e2.1), coverPair_mem q _ _ hij hj, by simp [e1], by simp [e2]⟩
      · obtain ⟨ab, hab, h1, h2⟩ := hcov q hq
        exact ⟨ab, hab, by simp [h1], by simp [h2]⟩

private theorem packedSkip_sound {b : Nat} {qs ps : List Nat} {w u : Nat}
    (h : packedSkip b qs w ps u = true) :
    ∃ es : List Entry, packedCheck es u = true ∧
      (∀ q ∈ qs, q &&& b ≠ q → q ∈ es.map Prod.fst) ∧
      ∀ p ∈ ps, ∃ ab ∈ coverPairs p, ab.1 ∈ es.map Prod.fst ∧ ab.2 ∈ es.map Prod.fst := by
  induction qs generalizing w u with
  | nil =>
    obtain ⟨es, hck, hcov⟩ := checkCross_sound h
    exact ⟨es, hck, fun _ hq => by simp at hq, hcov⟩
  | cons q qs ih =>
    unfold packedSkip at h
    by_cases hqb : (q &&& b == q) = true
    · simp only [hqb, if_true] at h
      obtain ⟨es, hck, hmem, hcov⟩ := ih h
      refine ⟨es, hck, fun x hx hne => ?_, hcov⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hne (beq_iff_eq.mp hqb)).elim
      · exact hmem x hx hne
    · have hqbf : (q &&& b == q) = false := Bool.eq_false_iff.mpr hqb
      simp only [hqbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hc, hu⟩, hrest⟩ := h
      obtain ⟨es, hck, hmem, hcov⟩ := ih hrest
      let e : Entry := (q, ⟨w &&& 7, hc⟩)
      refine ⟨e :: es, ?_, ?_, ?_⟩
      · simp only [packedCheck, shifted, e, hu, beq_self_eq_true, Bool.true_and, hck]
      · intro x hx hne
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [e]
        · exact List.mem_cons_of_mem _ (hmem x hx hne)
      · intro p hp
        obtain ⟨ab, hab, h1, h2⟩ := hcov p hp
        exact ⟨ab, hab, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem packedBlocks_aux {as openP ps : List Nat} {b w u : Nat}
    (h : packedBlocks as b openP ps w u = true) :
    ∃ es : List Entry, packedCheck es u = true ∧
      (∀ x ∈ as, x ∈ es.map Prod.fst) ∧
      b ∈ es.map Prod.fst ∧
      (∀ q ∈ openP, q &&& b ≠ q → q ∈ es.map Prod.fst) ∧
      ∀ p ∈ ps, ∃ ab ∈ coverPairs p, ab.1 ∈ es.map Prod.fst ∧ ab.2 ∈ es.map Prod.fst := by
  induction as generalizing w u with
  | nil =>
    unfold packedBlocks at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hc, hu⟩, hrest⟩ := h
    obtain ⟨es, hck, hmem, hcov⟩ := packedSkip_sound hrest
    let e : Entry := (b, ⟨w &&& 7, hc⟩)
    refine ⟨e :: es, ?_, fun _ hx => by simp at hx, by simp [e], ?_, ?_⟩
    · simp only [packedCheck, shifted, e, hu, beq_self_eq_true, Bool.true_and, hck]
    · intro q hq hne; exact List.mem_cons_of_mem _ (hmem q hq hne)
    · intro p hp; obtain ⟨ab, hab, h1, h2⟩ := hcov p hp
      exact ⟨ab, hab, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  | cons a as ih =>
    unfold packedBlocks at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hc, hu⟩, hrest⟩ := h
    obtain ⟨es, hck, hmemA, hmemB, hmemO, hcov⟩ := ih hrest
    let e : Entry := (a, ⟨w &&& 7, hc⟩)
    refine ⟨e :: es, ?_, ?_, List.mem_cons_of_mem _ hmemB, ?_, ?_⟩
    · simp only [packedCheck, shifted, e, hu, beq_self_eq_true, Bool.true_and, hck]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [e]
      · exact List.mem_cons_of_mem _ (hmemA x hx)
    · intro q hq hne; exact List.mem_cons_of_mem _ (hmemO q hq hne)
    · intro p hp; obtain ⟨ab, hab, h1, h2⟩ := hcov p hp
      exact ⟨ab, hab, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem fixed3_disjoint (a2 : Nat) :
    (3968 &&& (2144 <<< 12) = 0) ∧
    ((3968 ||| (2144 <<< 12)) &&& (a2 <<< 24) = 0) := by
  constructor
  · decide
  · apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hj : 24 ≤ j
    · have h0 : (3968 ||| (2144 <<< 12)).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3968 ||| (2144 <<< 12) < 2 ^ 24)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hj))
      rw [h0]; rfl
    · simp [hj]

private theorem missing_append_outside (ps : List Nat) {b : Nat} (hb : b < 128) :
    missing (ps ++ [b]) = missing ps := by
  have hu : masksUnion (ps ++ [b]) = masksUnion ps ||| b := by
    induction ps with
    | nil => simp [masksUnion]
    | cons a as ih =>
      simp only [masksUnion, List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih, Nat.or_assoc]
  simp only [missing, hu]
  apply List.filter_congr
  intro p hp
  have hfin : (List.range 128).all (fun x =>
      ([128,256,512,1024,2048] : List Nat).all fun y => y &&& x == 0) = true := by
    decide +kernel
  have hz : p &&& b = 0 := beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hfin _ (List.mem_range.mpr hb)) _ hp)
  simp [Nat.and_or_distrib_left, hz]

private theorem packedBlocks_sound {a2 : Nat} {tail3 : List Nat} {b w : Nat}
    (hb : b < 128)
    (h : packedBlocks tail3 b
      (pairs7.filter (fun q => (2144 :: a2 :: tail3).all (fun a => q &&& a != q)))
      (missing (2144 :: a2 :: tail3)) w (3968 ||| (2144 <<< 12) ||| (a2 <<< 24)) = true) :
    PaintCertificate ((3968 :: 2144 :: a2 :: tail3) ++ [b]).tail := by
  obtain ⟨es, hck, hA, hB, hO, hcov⟩ := packedBlocks_aux h
  obtain ⟨hd1, hd2⟩ := fixed3_disjoint a2
  let ws : List Entry := (3968, ⟨0, by decide⟩) :: (2144, ⟨1, by decide⟩) :: (a2, ⟨2, by decide⟩) :: es
  have hws : packedCheck ws 0 = true := by
    change (0 &&& (3968 <<< 0) == 0 &&
      ((0 ||| (3968 <<< 0)) &&& (2144 <<< 12) == 0 &&
        (((0 ||| (3968 <<< 0)) ||| (2144 <<< 12)) &&& (a2 <<< 24) == 0 &&
          packedCheck es (((0 ||| (3968 <<< 0)) ||| (2144 <<< 12)) ||| (a2 <<< 24))))) = true
    simp only [Nat.shiftLeft_zero, Nat.zero_and, Nat.zero_or, hd1, hd2, beq_self_eq_true,
      Bool.true_and, hck]
  refine ⟨[ws.map Prod.fst], packed_of_check hws, ?_, ?_⟩
  · intro x hx
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.tail_cons] at hx ⊢
    simp only [required, List.mem_append, List.mem_cons, List.mem_filter, List.all_eq_true,
      bne_iff_ne] at hx
    rcases hx with (rfl | rfl | rfl | hx | (rfl | hx)) | ⟨hp7, hall⟩
    · simp [ws]
    · simp [ws]
    · simp [ws]
    · simp [ws, hA x hx]
    · simp [ws, hB]
    · simp at hx
    · have hopen : x ∈ pairs7.filter (fun q => (2144 :: a2 :: tail3).all (fun a => q &&& a != q)) := by
        apply List.mem_filter.mpr
        refine ⟨hp7, List.all_eq_true.mpr fun a ha => bne_iff_ne.mpr (hall a ?_)⟩
        simp only [List.mem_cons] at ha ⊢
        rcases ha with rfl | rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ha))
      have hnb : x &&& b ≠ x := hall b (by simp)
      simp [ws, hO x hopen hnb]
  · intro p hp
    simp only [List.cons_append, List.tail_cons] at hp
    have hmeq : (2144 :: a2 :: (tail3 ++ [b])) = (2144 :: a2 :: tail3) ++ [b] := rfl
    rw [hmeq, missing_append_outside _ hb] at hp
    obtain ⟨ab, hab, h1, h2⟩ := hcov p hp
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ⟨ab, hab, by simp [ws, h1], by simp [ws, h2]⟩

private def trip : List Nat := pool.filter fun b => pop b == 3

private def trim (cand : List Nat) (a : Nat) : List Nat :=
  cand.filter (fun b => b < a && clearBit (a &&& b) == 0)

private def candidates (pre : List Nat) : List Nat := pre.foldl trim trip

private def quickNext (eq : Nat) (cand : List Nat) : List Nat :=
  cand.filter fun b => badRows eq b == 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem trip_lt_3968 : trip.all (fun b => b < 3968) = true := by decide +kernel

private theorem mem_candidates {b : Nat} {pre : List Nat}
    (hb : b ∈ trip) (h : ∀ a ∈ pre, b < a ∧ clearBit (a &&& b) = 0) :
    b ∈ candidates pre := by
  unfold candidates
  suffices ∀ cand : List Nat, b ∈ cand → b ∈ pre.foldl trim cand from this trip hb
  induction pre with
  | nil => simp
  | cons a as ih =>
    intro cand hbc
    have ha := h a (by simp)
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ (List.mem_filter.mpr
      ⟨hbc, Bool.and_eq_true_iff.mpr ⟨decide_eq_true ha.1, beq_iff_eq.mpr ha.2⟩⟩)

private theorem candidates_append (pre : List Nat) (b : Nat) :
    candidates (pre ++ [b]) = trim (candidates pre) b := by
  simp [candidates, List.foldl_append]

private theorem tail_triples {pre post : List Nat}
    (hs : Shape (pre ++ post)) (hm : Maximal (pre ++ post))
    (hp : pre.head? = some 3968) (h2 : pre[1]? = some 2144) :
    ∀ a ∈ (pre ++ post).tail, a < 4096 ∧ count12 a = 3 := by
  obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hp
  cases u with
  | nil => simp at h2
  | cons a1 u' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
    subst a1
    have ho := ordered_digits (Shape.bound hs) hm
    have hnd := Shape.nodup hs
    intro a ha
    have ham : a ∈ 3968 :: (2144 :: u' ++ post) := List.mem_cons_of_mem _ ha
    have hab : a < 4096 := Shape.bound hs a ham
    have hne : a ≠ 3968 := fun he => (List.nodup_cons.mp hnd).1 (he ▸ ha)
    have hsz := (or_assoc.mpr (Shape.size hs a ham)).resolve_right hne
    refine ⟨hab, ?_⟩
    rcases hsz with h3 | h4
    · exact h3
    · exfalso
      have ho2 := (List.pairwise_cons.mp ho).2
      have h2144 : count12 2144 = 3 := (pop_eq (by decide : 2144 < 4096)).symm.trans (by decide)
      simp only [List.cons_append, List.tail_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · omega
      · have hle := (List.pairwise_cons.mp ho2).1 a ha'
        unfold digit at hle
        rw [h2144, h4] at hle
        omega

private theorem quick_mem {pre post : List Nat} {b : Nat}
    (hs : Shape (pre ++ b :: post)) (hm : Maximal (pre ++ b :: post))
    (hp : pre.head? = some 3968) (h2 : pre[1]? = some 2144) :
    b ∈ quickNext (sameRows pre) (candidates pre) := by
  have hbn := nextBlocks_mem hs hm hp
  have hpl : 2 ≤ pre.length := by
    cases pre with
    | nil => simp at hp
    | cons _ xs => cases xs with | nil => simp at h2 | cons _ _ => simp
  have hlen : pre.length ≠ 1 := by omega
  obtain ⟨hpool, hcond⟩ := List.mem_filter.mp hbn
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, hlen, or_false] at hcond
  obtain ⟨⟨⟨hpop, _⟩, hbad⟩, hdis⟩ := hcond
  have hbtrip : b ∈ trip := List.mem_filter.mpr ⟨hpool, beq_iff_eq.mpr hpop⟩
  have hlt3968 : b < 3968 := decide_eq_true_eq.mp (List.all_eq_true.mp trip_lt_3968 b hbtrip)
  have htr := tail_triples hs hm hp h2
  have ho := List.pairwise_append.mp (ordered_digits (Shape.bound hs) hm)
  have hnd := List.nodup_append.mp (Shape.nodup hs)
  apply List.mem_filter.mpr
  refine ⟨mem_candidates hbtrip ?_, beq_iff_eq.mpr hbad⟩
  intro a ha
  refine ⟨?_, hdis a ha⟩
  obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hp
  rcases List.mem_cons.mp ha with rfl | hau
  · exact hlt3968
  · have ha3 : count12 a = 3 := (htr a (by simp [hau])).2
    have hb3 : count12 b = 3 := (htr b (by simp)).2
    have hle : digit b ≤ digit a := ho.2.2 a (List.mem_cons_of_mem _ hau) b (by simp)
    have hne : a ≠ b := hnd.2.2 a (List.mem_cons_of_mem _ hau) b (by simp)
    unfold digit at hle
    omega

private theorem outside_tail_nil {pre tail : List Nat} {b : Nat}
    (hs : Shape (pre ++ b :: tail)) (hm : Maximal (pre ++ b :: tail))
    (hb : b < 128) (hn : outsideCount (b :: tail) = 1) (hp : pre.head? = some 3968)
    (hpl : 2 ≤ pre.length) : tail = [] := by
  cases tail with
  | nil => rfl
  | cons a as =>
    exfalso
    have hbmem := nextBlocks_mem hs hm hp
    have hamem := nextBlocks_mem (pre := pre ++ [b]) (b := a) (post := as)
      (by simpa using hs) (by simpa using hm) (by
        obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hp; rfl)
    have hlen : pre.length ≠ 1 := by omega
    have hlen' : (pre ++ [b]).length ≠ 1 := by simp only [List.length_append, List.length_singleton]; omega
    have hlast : (pre ++ [b]).getLastD 3968 = b := by simp
    have hb3 := (List.mem_filter.mp hbmem).2
    have ha3 := (List.mem_filter.mp hamem).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      hlen, or_false] at hb3
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      hlen', or_false, hlast, hb3.1.1.1] at ha3
    have ha : a < 128 := by
      rcases ha3.1.1.2 with hlt | hlt <;> omega
    simp [outsideCount, hb, ha] at hn

set_option maxRecDepth 16384 in
private theorem row_append (pre : List Nat) (a : Nat) :
    sameRows (pre ++ [a]) = sameRows pre &&& (2047 ^^^ (a ^^^ (a >>> 1))) := by
  induction pre with
  | nil => rfl
  | cons b bs ih =>
    change sameRows (bs ++ [a]) &&& (2047 ^^^ (b ^^^ (b >>> 1))) = _
    rw [ih]
    change (sameRows bs &&& _) &&& _ = (sameRows bs &&& _) &&& _
    rw [Nat.and_assoc, Nat.and_comm (2047 ^^^ (a ^^^ (a >>> 1))), ← Nat.and_assoc]

private theorem union_append_single (pre : List Nat) (b : Nat) :
    masksUnion (pre ++ [b]) = masksUnion pre ||| b := by
  induction pre with
  | nil => simp [masksUnion]
  | cons a as ih =>
    simp only [masksUnion, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Nat.or_assoc]

private theorem openP_append (xs : List Nat) (b : Nat) :
    pairs7.filter (fun q => (xs ++ [b]).all (fun a => q &&& a != q)) =
    (pairs7.filter (fun q => xs.all (fun a => q &&& a != q))).filter (fun q => q &&& b != q) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro q _
  simp [Bool.and_comm]

private theorem missing_append_step (xs : List Nat) (b : Nat) :
    missing (xs ++ [b]) = (missing xs).filter (fun q => q &&& b == 0) := by
  unfold missing
  rw [union_append_single, List.filter_filter]
  apply List.filter_congr
  intro q _
  rw [Nat.and_or_distrib_left]
  cases h1 : (q &&& masksUnion xs == 0) <;> cases h2 : (q &&& b == 0) <;> simp_all

private structure State where
  pc : Nat
  pr : List Nat
  cc : Nat
  cr : List Nat

private def popBit (st : State) : Option (Bool × Nat × List Nat) :=
  if st.pc > 1 then some (st.pc &&& 1 == 1, st.pc >>> 1, st.pr)
  else match st.pr with
    | [] => none
    | w :: ws => some (w &&& 1 == 1, w >>> 1, ws)

private def popWord (bits : Nat) (st : State) : Option (Nat × Nat × List Nat) :=
  if st.cc > 1 then some (st.cc &&& ((1 <<< bits) - 1), st.cc >>> bits, st.cr)
  else match st.cr with
    | [] => none
    | w :: ws => some (w &&& ((1 <<< bits) - 1), w >>> bits, ws)

private def visitList (f : Nat → State → Option State) : List Nat → State → Option State
  | [], st => some st
  | b :: bs, st => (f b st).bind (visitList f bs)

private theorem visitList_mem {f : Nat → State → Option State} {xs : List Nat} {st st' : State}
    (h : visitList f xs st = some st') {b : Nat} (hb : b ∈ xs) :
    ∃ s1 s2, f b s1 = some s2 := by
  induction xs generalizing st with
  | nil => simp at hb
  | cons c cs ih =>
    cases he : f c st with
    | none => simp [visitList, he] at h
    | some v =>
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨st, v, he⟩
      · exact ih (by simpa [visitList, he] using h) hb

private def checkTree : Nat → List Nat → List Nat → Nat → Nat → Nat → List Nat → List Nat → Nat → State → Option State
  | 0, _, _, _, _, _, _, _, _, st => some st
  | n + 1, pre, cand, eq, cov, len, openP, ps, u0, st =>
    let bits := 51 + 12 * ps.length
    let tail3 := pre.drop 3
    visitList (fun b st =>
      if b < 128 then
        if len < 8 || (cov ||| b != 4095) then some st
        else match popWord bits st with
          | none => none
          | some (w, cc', cr') =>
            if packedBlocks tail3 b openP ps w u0 then some { st with cc := cc', cr := cr' }
            else none
      else if n == 0 then some st
      else match popBit st with
        | none => none
        | some (isPrune, pc', pr') =>
          let p := pre ++ [b]
          if isPrune then
            match guidedTape p.tail p.tail [3968, 127] pc' with
            | none => none
            | some pc'' => some { st with pc := pc'', pr := pr' }
          else
            let eq' := eq &&& (2047 ^^^ (b ^^^ (b >>> 1)))
            let openP' := openP.filter (fun q => q &&& b != q)
            let ps' := ps.filter (fun q => q &&& b == 0)
            checkTree n p (trim cand b) eq' (cov ||| b) (len + 1) openP' ps' u0 { st with pc := pc', pr := pr' })
      (quickNext eq cand) st

private theorem checkTree_sound {n : Nat} {a2 : Nat} {tail3 tail : List Nat} {st st' : State}
    (h : checkTree n (3968 :: 2144 :: a2 :: tail3)
      (candidates (3968 :: 2144 :: a2 :: tail3))
      (sameRows (3968 :: 2144 :: a2 :: tail3))
      (masksUnion (3968 :: 2144 :: a2 :: tail3))
      (3968 :: 2144 :: a2 :: tail3).length
      (pairs7.filter (fun q => (2144 :: a2 :: tail3).all (fun a => q &&& a != q)))
      (missing (2144 :: a2 :: tail3))
      (3968 ||| (2144 <<< 12) ||| (a2 <<< 24)) st = some st')
    (hs : Shape ((3968 :: 2144 :: a2 :: tail3) ++ tail))
    (hm : Maximal ((3968 :: 2144 :: a2 :: tail3) ++ tail))
    (ht : tail.length ≤ n) (hc : outsideCount tail = 1) :
    PaintCertificate ((3968 :: 2144 :: a2 :: tail3) ++ tail).tail := by
  induction n generalizing tail3 tail st st' with
  | zero =>
    have he : tail = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he, outsideCount] at hc
  | succ n ih =>
    cases tail with
    | nil => simp [outsideCount] at hc
    | cons b bs =>
      let pre := 3968 :: 2144 :: a2 :: tail3
      have hbm : b ∈ quickNext (sameRows pre) (candidates pre) :=
        quick_mem hs hm rfl rfl
      obtain ⟨s1, s2, hy⟩ := visitList_mem h hbm
      dsimp only at hy
      have hs' : Shape ((pre ++ [b]) ++ bs) := by simpa [pre] using hs
      have hm' : Maximal ((pre ++ [b]) ++ bs) := by simpa [pre] using hm
      have hpreb : pre ++ [b] = 3968 :: 2144 :: a2 :: (tail3 ++ [b]) := rfl
      rw [show pre ++ b :: bs = (pre ++ [b]) ++ bs by simp]
      by_cases hb : b < 128
      · have hbs : bs = [] := outside_tail_nil hs hm hb hc rfl (by simp)
        subst hbs
        simp only [List.append_nil] at hs' ⊢
        have hlo : decide (pre.length < 8) = false := by
          apply decide_eq_false
          have := Shape.lo hs'
          simp only [List.length_append, List.length_singleton] at this
          omega
        have hfull : masksUnion pre ||| b = 4095 := union_append_single pre b ▸ Shape.full hs'
        have hf : (masksUnion pre ||| b != 4095) = false := by
          rw [hfull]; rfl
        have hguard : (decide ((3968 :: 2144 :: a2 :: tail3).length < 8) ||
            masksUnion (3968 :: 2144 :: a2 :: tail3) ||| b != 4095) = false := by
          change (decide (pre.length < 8) || (masksUnion pre ||| b != 4095)) = false
          rw [hlo, hf]; rfl
        simp only [hb, ↓reduceIte, hguard, Bool.false_eq_true] at hy
        cases hp : popWord (51 + 12 * (missing (2144 :: a2 :: tail3)).length) s1 with
        | none => simp [hp] at hy
        | some res =>
          rcases res with ⟨w, cc', cr'⟩
          simp only [hp] at hy
          split at hy
          · exact packedBlocks_sound hb (by assumption)
          · simp at hy
      · have hne : bs ≠ [] := by intro he; simp [he, outsideCount, hb] at hc
        have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
        simp only [List.length_cons] at ht
        have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
        simp only [hb, ↓reduceIte, hn0, Bool.false_eq_true] at hy
        cases hp : popBit s1 with
        | none => simp [hp] at hy
        | some res =>
          rcases res with ⟨isPrune, pc', pr'⟩
          simp only [hp] at hy
          cases isPrune with
          | true =>
            simp only [↓reduceIte] at hy
            cases hgt : guidedTape (2144 :: a2 :: (tail3 ++ [b])) (2144 :: a2 :: (tail3 ++ [b])) [3968, 127] pc' with
            | none => simp [hgt] at hy
            | some pc'' =>
              have hmaxb : Maximal (pre ++ [b]) := maximal_prefix (pre ++ [b]) bs hm'
              have htr := tail_triples hs' hm' rfl rfl
              have htrb : ∀ x ∈ 2144 :: a2 :: (tail3 ++ [b]), x < 4096 ∧ count12 x = 3 := by
                intro x hx
                apply htr x
                have : ((pre ++ [b]) ++ bs).tail = (2144 :: a2 :: (tail3 ++ [b])) ++ bs := rfl
                rw [this]
                exact List.mem_append_left _ hx
              exact (guidedTape_sound htrb hgt hmaxb).elim
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hy
            have hrec := hy
            rw [← candidates_append, ← row_append, ← union_append_single,
              show pre.length + 1 = (pre ++ [b]).length by simp,
              hpreb] at hrec
            have hop : (pairs7.filter (fun q => (2144 :: a2 :: tail3).all (fun a => q &&& a != q))).filter
                (fun q => q &&& b != q) =
                pairs7.filter (fun q => (2144 :: a2 :: (tail3 ++ [b])).all (fun a => q &&& a != q)) :=
              (openP_append (2144 :: a2 :: tail3) b).symm
            have hmp : (missing (2144 :: a2 :: tail3)).filter (fun q => q &&& b == 0) =
                missing (2144 :: a2 :: (tail3 ++ [b])) :=
              (missing_append_step (2144 :: a2 :: tail3) b).symm
            rw [hop, hmp] at hrec
            have hcb : outsideCount bs = 1 := by simpa [outsideCount, hb] using hc
            rw [hpreb] at hs' hm' ⊢
            exact ih hrec hs' hm' (by omega) hcb

private def runRoot (pre : List Nat) (pr cr : List Nat) : Bool :=
  let eq := sameRows pre
  let cov := masksUnion pre
  let openP := pairs7.filter (fun q => pre.tail.all (fun a => q &&& a != q))
  let ps := missing pre.tail
  let u0 := 3968 ||| (2144 <<< 12) ||| ((pre[2]?.getD 0) <<< 24)
  (checkTree (11 - pre.length) pre (candidates pre) eq cov pre.length openP ps u0 ⟨0, pr, 0, cr⟩).isSome

private def Safe (tg : Nat) (pre : List Nat) : Prop :=
  ∀ tail : List Nat,
    Shape (pre ++ tail) → Maximal (pre ++ tail) →
    outsideCount tail = 1 →
    (pre.length ≤ 5 → group ((pre ++ tail).drop 2) = tg) →
    PaintCertificate (pre ++ tail).tail

private theorem runRoot_sound (tg : Nat) {a2 : Nat} {tail3 : List Nat} {pr cr : List Nat}
    (h : runRoot (3968 :: 2144 :: a2 :: tail3) pr cr = true) :
    Safe tg (3968 :: 2144 :: a2 :: tail3) := by
  intro tail hs hm hc _
  have h' : (checkTree (11 - (3968 :: 2144 :: a2 :: tail3).length)
      (3968 :: 2144 :: a2 :: tail3) (candidates (3968 :: 2144 :: a2 :: tail3))
      (sameRows (3968 :: 2144 :: a2 :: tail3)) (masksUnion (3968 :: 2144 :: a2 :: tail3))
      (3968 :: 2144 :: a2 :: tail3).length
      (pairs7.filter (fun q => (2144 :: a2 :: tail3).all (fun a => q &&& a != q)))
      (missing (2144 :: a2 :: tail3)) (3968 ||| (2144 <<< 12) ||| (a2 <<< 24))
      ⟨0, pr, 0, cr⟩).isSome = true := h
  cases hck : checkTree (11 - (3968 :: 2144 :: a2 :: tail3).length)
      (3968 :: 2144 :: a2 :: tail3) (candidates (3968 :: 2144 :: a2 :: tail3))
      (sameRows (3968 :: 2144 :: a2 :: tail3)) (masksUnion (3968 :: 2144 :: a2 :: tail3))
      (3968 :: 2144 :: a2 :: tail3).length
      (pairs7.filter (fun q => (2144 :: a2 :: tail3).all (fun a => q &&& a != q)))
      (missing (2144 :: a2 :: tail3)) (3968 ||| (2144 <<< 12) ||| (a2 <<< 24))
      ⟨0, pr, 0, cr⟩ with
  | none => rw [hck] at h'; simp at h'
  | some st' =>
    have ht : tail.length ≤ 11 - (3968 :: 2144 :: a2 :: tail3).length := by
      have := Shape.hi hs
      simp only [List.length_append] at this
      omega
    exact checkTree_sound hck hs hm ht hc

private def checkSplit (accMask : Nat → Bool) (pre want : List Nat) (pr : List Nat) : Bool :=
  let len := pre.length
  let rec go : List Nat → Nat → List Nat → Bool
    | [], _, _ => true
    | b :: bs, pc, pr =>
      if b < 128 || (len == 5 && !accMask b) || want.contains b then go bs pc pr
      else
        let p := pre ++ [b]
        if pc > 1 then
          match guidedTape p.tail p.tail [3968, 127] pc with
          | none => false
          | some pc' => go bs pc' pr
        else match pr with
          | [] => false
          | w :: ws =>
            match guidedTape p.tail p.tail [3968, 127] w with
            | none => false
            | some pc' => go bs pc' ws
  go (quickNext (sameRows pre) (candidates pre)) 0 pr

private theorem checkSplit_go_mem {accMask : Nat → Bool} {pre want bs : List Nat} {pc : Nat} {pr : List Nat}
    (h : checkSplit.go accMask pre want pre.length bs pc pr = true) {b : Nat} (hb : b ∈ bs)
    (hb128 : ¬ b < 128) (hmask : pre.length = 5 → accMask b = true) (hnot : b ∉ want) :
    ∃ w w', guidedTape (pre ++ [b]).tail (pre ++ [b]).tail [3968, 127] w = some w' := by
  induction bs generalizing pc pr with
  | nil => simp at hb
  | cons c cs ih =>
    unfold checkSplit.go at h
    rcases List.mem_cons.mp hb with rfl | hb
    · have hcond : (b < 128 || (pre.length == 5 && !accMask b) || want.contains b) = false := by
        have h1 : decide (b < 128) = false := decide_eq_false hb128
        have h2 : (pre.length == 5 && !accMask b) = false := by
          by_cases h5 : pre.length = 5
          · simp [h5, hmask h5]
          · simp [h5]
        have h3 : want.contains b = false := by
          cases hc' : want.contains b
          · rfl
          · exact (hnot (List.contains_iff_mem.mp hc')).elim
        rw [h1, h2, h3]; rfl
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases hgt : guidedTape (pre ++ [b]).tail (pre ++ [b]).tail [3968, 127] pc with
        | none => simp [hgt] at h
        | some pc' => exact ⟨pc, pc', hgt⟩
      · cases pr with
        | nil => simp at h
        | cons w ws =>
          simp only at h
          cases hgt : guidedTape (pre ++ [b]).tail (pre ++ [b]).tail [3968, 127] w with
          | none => simp [hgt] at h
          | some pc' => exact ⟨w, pc', hgt⟩
    · split at h
      · exact ih h hb
      · split at h
        · cases hgt : guidedTape (pre ++ [c]).tail (pre ++ [c]).tail [3968, 127] pc with
          | none => simp [hgt] at h
          | some pc' => simp only [hgt] at h; exact ih h hb
        · cases pr with
          | nil => simp at h
          | cons w ws =>
            simp only at h
            cases hgt : guidedTape (pre ++ [c]).tail (pre ++ [c]).tail [3968, 127] w with
            | none => simp [hgt] at h
            | some pc' => simp only [hgt] at h; exact ih h hb

private theorem step_sound {tg : Nat} {accMask : Nat → Bool}
    (hmg : ∀ xs, group xs = tg → accMask (xs[3]?.getD 0) = true)
    {pre want pr : List Nat}
    (hp : pre.head? = some 3968) (h2 : pre[1]? = some 2144) (hlen : pre.length ≤ 7)
    (hc : checkSplit accMask pre want pr = true)
    (hsafe : ∀ b ∈ want, Safe tg (pre ++ [b])) :
    Safe tg pre := by
  intro tail hs hm hout hgrp
  cases tail with
  | nil => simp [outsideCount] at hout
  | cons b bs =>
    have hpl : 2 ≤ pre.length := by
      cases pre with
      | nil => simp at hp
      | cons _ xs => cases xs with | nil => simp at h2 | cons _ _ => simp
    have hb128 : ¬ b < 128 := by
      intro hlt
      have hbs : bs = [] := outside_tail_nil hs hm hlt hout hp hpl
      subst hbs
      have hlo := Shape.lo hs
      simp only [List.length_append, List.length_cons, List.length_nil] at hlo
      omega
    have hmask : pre.length = 5 → accMask b = true := by
      intro h5
      have hx := hmg _ (hgrp (by omega))
      rw [List.getElem?_drop] at hx
      have he : (pre ++ b :: bs)[2 + 3]? = some b := by
        rw [show 2 + 3 = pre.length by omega]
        simp
      simpa [he] using hx
    have hbm : b ∈ quickNext (sameRows pre) (candidates pre) := quick_mem hs hm hp h2
    by_cases hbw : b ∈ want
    · rw [show pre ++ b :: bs = (pre ++ [b]) ++ bs by simp]
      apply hsafe b hbw bs (by simpa using hs) (by simpa using hm)
      · simpa [outsideCount, hb128] using hout
      · intro h5'; simpa using hgrp (by simp at h5'; omega)
    · obtain ⟨w, w', hgt⟩ := checkSplit_go_mem hc hbm hb128 hmask hbw
      have hs' : Shape ((pre ++ [b]) ++ bs) := by simpa using hs
      have hm' : Maximal ((pre ++ [b]) ++ bs) := by simpa using hm
      have hmaxb : Maximal (pre ++ [b]) := maximal_prefix (pre ++ [b]) bs hm'
      have htr := tail_triples hs' hm' (by obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hp; rfl)
        (by
          obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hp
          cases u with | nil => simp at h2 | cons x xs => simpa using h2)
      have htrb : ∀ x ∈ (pre ++ [b]).tail, x < 4096 ∧ count12 x = 3 := by
        intro x hx
        apply htr x
        obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hp
        simp only [List.cons_append, List.tail_cons] at hx ⊢
        exact List.mem_append_left _ hx
      obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hp
      exact (guidedTape_sound htrb hgt hmaxb).elim

private theorem safe_nil {tg : Nat} {pre : List Nat} : ∀ b ∈ ([] : List Nat), Safe tg (pre ++ [b]) := by
  intro _ h; simp at h

private theorem safe_cons {tg : Nat} {pre : List Nat} {b : Nat} {bs : List Nat}
    (hb : Safe tg (pre ++ [b])) (hbs : ∀ x ∈ bs, Safe tg (pre ++ [x])) :
    ∀ x ∈ b :: bs, Safe tg (pre ++ [x]) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb
  · exact hbs x hx


private def acceptedMask (b : Nat) : Bool := ([290, 548, 584] : List Nat).contains b

private theorem mask_of_group (xs : List Nat) (h : group xs = 1) :
    acceptedMask (xs[3]?.getD 0) = true := by
  dsimp only [group] at h
  split at h
  · contradiction
  · split at h
    · assumption
    · split at h <;> contradiction

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf0 : Safe 1 [3968,2144,2072,2054,1104,584] :=
  runRoot_sound 1 (pr := [0x133010998084cc04233010998084cc0426602133010800040026600133000998004cc002660011a008cd004668023340119a0084d004268001340008cc0426602133010998084cc04266021330109a0004d00022201091008488042440212201091008488042460012300084400222001110008880044400222001,0x44000024400122000910004000100080008004d00463301199808ccc046340119a008c6602133010998084cc0426602100008004cc0026600133000840000246023230119180848c0024600100002001000100080008004d00466802319808ccc0466602319808ccc046660231a008cd004668023340118cc04266021,0x4000400268023340118cc04666023330118cc04666023330118d004668023340119a008c6602133010998084cc042660210800004400002200001100000880000488042440212201091008488042001000800400060020003110001888000cd004668023198084cc04266021330109980846600133000998004200001,0x10404002200001100000880000440000220000110000088000048c04606602319808c6802334011808804620000110000088000044000022000011000008800004400002440232201191008c000100080008004d00463301199808ccc046100000880000440000220000110000091808c8c046000040020002001,0x42000011000008800004400002200001100000880000440000220000110000088000044000022000011000008004002002001]) (cr := [0x8d45c5464451bd48a807618a37a8a880ec3146f0a6a02b8628de16a04570c51b7a8a083628a37b50a9a5c1146f515020cce28d8c2aa6970451bc21a15701aa362e8252ca1546f0b0895306a8de628b0c08d51bce0a2980aaa379dc21b0a1546ee144c6142a8dcd402c18ad51bd45860650aa37660152cc1546c6a4541c32a8dba2c33028551bcc1b00561aa37a8b080e23546f514c01386a8dea342032a551bba0a408caaa37a82a01599546ee1610214ea8ddc0ac03a6551b,0xea3520565451b1ad500acc2a3785a8814c7146e8d7021d50a8d8d0585578151bcc1b601614a37a8b610222d46f514d8038528dea358402a351bb06a44a506a377580894a0d46ee8291594228ddd6102988351b1a61612e84a37352280ec2946f582901d8528dcc29a0570a51bd41b008cd4a37a83601598946c636c02c2d28ddc0dc03a6251b16610e2e84a37a91500e53146f515101d8628d8b8dc0274c51bb851087518a3770b481195146f0b442294e28dda0686b28451b,0xdd05a408d151bb85b081132a3760d4872a0546eeb010e540a8dbc2d188ca151bba0a44ad02a37ad840b1a0546c698585162a8deb08a8074c51bd45b080d18a37741690195146ee16884350a8ddc2d84029c51bb06a43a508a37758087620546ee82911942a8deb6102b28451b1a61614e82a363522a0ec3146f516c01c44a8dea358032a151bba0b408ca2a362e37015a8546ee16c0214ca8dd175c032a151b1a614a2e88a3798b600ac2546c3b710254628dea0d80274c51b,0x8b740a930351b1ac0153616a376c08d18c0d46f5214b4421a8deb4812b10a51b16c1a96604a3635c052e98946e3a06a458528de16106d62251b9701a90634a3741b660e10946dd806a698128d8b88bab06251bb710b17608a362e211b5c1146edc42b8b8228dd580d4831c51ba42ba87088a37a8b6101c2946f51ac2033128dea0d500ae151bb85b0810b4a3760d487290946eeb010e52128ddc0d58076151bba0a44ac84a37ad840b190946f306d802a628dea29b004cc51b,0x8b95059b0291bcadc0aa60723795b8854c0e46f1b560a981c8de355c1530391bbaa8042c52a37ad500843a546f5aa014870a8d8aa0171b1951ba11b660c88a376c08dc1c0546dd500b8d80a8deaa0058b2951bb40588ae42a362dd02a5c0546eeb085ab80a8d8ba00b131d51bd6046bc60aa37a90a56211546f5a8095884a8d876057584151bd6a0210e52a373540621ca546c6a0296b30a8d8a80d2d85951ba15b307082a37a852d0e10546f5404d5c20a8dea80a2b86151b,0xe12d2a830351b9852352226a37842a8d591146c31752ac2228d862d39580c51bc01b4aae08a3630b715583146c036e2ac0e28de06ea1384451b1853852e28a3634b4874a1146edc0e5532248d818da8aac491bd90aa9a589237a8216b4c0a46c2a71b834248ddca821570191b0b0aa9a589236f5081a2c2a46f61550438548ddca822b30291b77142e360523781a85ac42a46edd852998148db14a17510a91ba3214d6215237b0aa9a5c0a46c6a853418d48dda30a5911291b,0x862eb0aa4451b145d08ad18a3770d6c29c0546c03acc152e28dda0a83394151bc25a53060aa3798a6c02c4546c5a56823a0a8d862eb1584151b8c6b821612a372837041ca546c612d0ab30a8d812dc1531951b626b82a602a3730a45a1c4546c6c5512b2228d8c2d853a4451ba0686d6118a37a836041d3146ee16c2b380a8d81acc14a5951bc2d9827082a37703056455146c52a618ba228d8a31b0ab0351b144b885616a3630a6c0ac2d46c606cc1531a8dda0a83584351b,0xda54c0564451bc3415425856362dd02a5405c6f2b6021c40d8ded6a853801b1bc25ca82e02a379aa04b442546c3b02b9420d8deaa0a0876151bb71581aa08e37958082f212c6ea82919d80a8d8aa0d4c74151b170aa1ac2323718d710853146c506e81474a8d806dd02b1951b941586ae02a36c53740ac0546e8c6842b90a8de10aa34ac151b0c5d615602a3630a6c0ab3146ee1ad8516228d807598285d51b941586ac88a3781b660991146f09694e880a8dcc2906d0d451b,
0xeb50d1570131b968580ae226379516016264c6edc0289ca098deb5080571131bd60c808ea263630aa5aca0646c5c9616304c8d8b5621562191b16a980aca323746c88a146646f0b9515a20c8d8b5622561191b155c44ad032375e82a08530c6c3b02b952218ddca0a0875431bbb5a814f0863746aa0d5110c6edc560ea80c8de56022bc8191bb90a46750863746560cc850c6e85ac05d4218d8615d61501b1bbac21022c4e376c05612909c6f2b6020b4258dd12e46910271b,0xd0a5b8188331b0ec0ae56026372d0b022b50c6f2a04a688d18ddb8ac19a8491bcac0452f052376e01429c14c6ed8110a3c298deb05408ad431bcd5025a818637ad404283b0c6f5a868556218de54094d09c31bb71583360523795808a5a1a46edc02853a218ddd0221478531bd6a10115a8637ad404284acc6f5a868558198dcb42c08b1331bb715832a0b23795808a720e46edc02854a198ddb02214d4331bd6a1011626637ac1902254cc6c5b02c9d8098deb5011072931b,0xc0b5b8154431bb602b07282a3795b0114b0a46dd500b8aa218dd12e46b20451bb4a980558323628d4d51310c6eea214287118dea2654111a31bb602b0760463795b0115a10c6edd0221e8118dda56a03d0231bba8c54b1846374095606c4cc6f2b6022c4198d8d5506a12331b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf1 : Safe 1 [3968,2144,2072,2054,1104,548] :=
  runRoot_sound 1 (pr := [0x4420052301191808c80006400032000190808484042400012000090000480002400012000088804a420052201191008c80006400032000190808484042400012000090000480002400012000091008c220051000188000c4000622021110108800044000220001100008800044000222021110108880844404222021,0x400404222005]) (cr := [0x335828303a8a6e4a0aa2e80b4dea2cb0884269b16c332840ad37a08551a505a6c5ba431d0114dd9283a3042a9b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf2 : Safe 1 [3968,2144,2072,1104,1064,584,560] :=
  runRoot_sound 1 (pr := [0x444040402220202011101010088808080422020201110101008880808042200000111000000888000004440000022200000111000000888000004000002200800001100400000008a000000045000002200800000114004040402000808080400404040200202020100080918040020202010010101008ccd6668889,0x108000004400000220000011000000880000044000002200000110000008004040200200030010100800004401000022008000001140000008a22020201]) (cr := [0xdda085a05ad630752a3a235ac6268084e96b58c5da18982d6b18981a1465ad63120c83a4b5ac6303107616b58eed018d02d6b18981a8385ad630c5d9030b5ac61cbb29416b58c682c40b2d6b18735c8c05ad63d81b0b4235ac61dd143416b58c1c2141d8d6b18384a8331ad630443684e35ac74088874c6b58e82344198d6b18621b4231ad63181419b235ac7768096846b58c4c0845d8d6b183850a331ad63148c14a635ac62114278c6b58c30705a98d6b1d646d0a11ad63,0x34605c0caab58d80602f4556b1cd8170b0aad6399580ea1b5ac672101d636b58d80750a18d6b1bb4850e11ad63a183826655ac6cdc147442b58e841910b956b1dc5850b12ad635081340422eb5ac6a902ed0c4586b58d3204846c852d6b1a840860a13c5ad634c80f032214b5ac6ea17680c2d06b58d1201d4c51d0d6b18bb43110dad63120c88a5b5ac6218284ce6b58c68320696d6b183a98a315ad6317691160b5ac624202b8d6b58c4300599ad6b1878188531ad63,0x11722ec2c45ac6e0c0c05d4b58d8c2180d696b1d1a0301ad2d6360e12074a5ac74605c0e94b58e6c0b85d096b183ab8e1a12d638320602eb5ac63050c06b6b58c1c8481d2d6b18da990ba1ad631a97143435ac62ea4050b8b58c1cc50a3316b1b00ea14662d6310b14278c5ac7430704e98b58e901e10b516b19083a21ce2d635487652143835ac6b10ccb828e82b58d622e85850b156b1b101c1435ad63a230426755ac73640c2c3ab58e8d0180b556b1bba405e0aad63,0x62215990319a1eb1b4464d5223384d63cc8d5c6428685ac6e90abd4870a1358f20539290eeb1aa444f3226d638e8c5a8465ac79d08bb085358d5205d290142d6b1aa403a31428cad6350810c6284f15ac66914881e10b4b58ea205c8b961616b1bb290a1c1ad63665c147415ac7742c2858ab58c1d280a52d6b1b101c1466ad6310c60278d5ac7446084e9cb58e910310b596b1dc1430ba1ad63]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf3 : Safe 1 [3968,2144,2072,1104,1064,584,548] :=
  runRoot_sound 1 (pr := [0x402000000b33402000123804000001666804000247008000002ccd66680048c040200091808040048c0402400024711180914002460201223010088000002ccd666b33401100012381200012380240002470004cc008e04800048e00000000006668000ccd66680012301008009180804001230100999accd1112889,0x2400024704800048e400024704800048e2400024704800048e40002470120001239000091c00133002380998011c4cc008e11000000888000004800048e220000011100000088800000444000002100000081000091c010000004001000123800400048e40002470010001238002000247040000010800091c04000247,0x1020001239000091c800048e08000002400000120000009000000599a0200024710001238800048e40002470800048e1000091c800048e0400000220000011000091c800048e0800000240000010400024720001239000091c0400000120000009000000424400471220023808800091c220002470800091c24000247,0x220002471000091c800048e1000091c800048e1000091c800048e110000009000091c800048e220000011100000084000002200000110000008800000420001239000091c800048e04000001200000090000004800000210001238800091c1000091c800048e4000247040000012000000900000048000002ccd,0x2200000110000008800000440000021000091c800048e40002471000000480000024000001200000090000004800000240000010800091c400048e0400048e20002471000091c800048e100000088000004400000220000011000091c800048e200000090000004800000240000010800091c0400048e2000247,0x11000000880000044000002200000110000008800000440000022000001100000081000000880000044000002200000110000008800000440000022000001100000088000004400000220000010000091c000048e0400048e20002471000123888000004800048e40002470800000440000022000001]) (cr := [0x1548c033506658ac6a118685a2e8b158ea206d1978d162b180f205d32c563d994332258ac6466108cdb158c078a063b62b1e01941996c563d84699a0d8ac786851743b158c6d1bc68362b18cb0c2166c56319679c20d8ac603d70889b158f60ea660362b18d9d50b06c563198a2328d8ac6308d3069b158c611a629362b180f540b86c5630b3ba160d8ac604cd8351b158f005870d562b191830e52ac56300e61ca558ac780643362b158c3068ce1562b1878110d6ac563,0x1144c7142b8ac60aa266457158c63854c1ae2b187a908435c5631b010b46b8ac6288766457158f010a05dae2b1918542335c563031a818eb8ac7803506657158c0c6a0e1ae2b18c4510b55c563b808417538ac60b12ea0a7158e818d0634e2b1e0282ec29c563c183683138ac770c6e7027158c60696254e2b19031b9c09c563c3502c6538ac7881458ca7158c5380ba14e2b18c4517329c563c01a2b8538ac60c14666a7158d42300e140bb62b1aa41198a8466c563,0x863554425c563206a9e80b8ac6289ae6417158e8c4211d2e2b1e18d56305c5631b0aab04b8ac7b41556417158f682a60d2e2b18d05a5845c563b8085074b8ac786d0aac17158e818d4232e2b18ca8b9c05c563c0143394b8ac6288756467158ee00a05d8e2b1e1b154b11c563a01a81ce38ac74035078c7158f006a6708e2b18a0eb9911c5631b52ac60b8ac632d758c17158f21aeb082e2b1d03540b85c563031ab380b8ac604d6e2c17158c5da1458ae2b18bb428b15c563,0x1a881443ae6438ac740c6a05c7158c15459982e2b1d031a8331c563c0140e7638ac640c6a7847158f0da15486e2b18a88b9c05c563b8035070b8ac780281d2b7158f010d4f02e2b18a21d7305c563c368a960b8ac782a053197158f0c80a5c2e2b186b018ca5c56319600b94b8ac633a2c2117158e87884252e2b18a88b9c05c563c3204570b8ac61ac08d297158c6405ce12e2b18cb021ca5c56319d06c08b8ac62ed152c17158c1172ba02e2b1e0c554185c563,0x1cf0aa98198ac63214332b3158e8c288ca662b18cb0c2174c56319679c2298ac603d7088d3158f60ea660a62b18d9d50b14c563198a232a98ac77019886a3158ee03510b462b1d033a3428c5631857488d18ac770ceb3023158f501e18d462b1e033b8c08c56317602c2d18ac78614585a3158c6c28b19462b18d580cca8c56319e021ad18ac61e1462ea3158d422e02140bae2b1a8461b42a961c563548a0635031b8ac6a917006a0cc7158d522818d41c2e2b1a241031a9e81c563,0xdda845c0cc563186b616198ac7460d38293158f0d5a728262b1ecc555c04c5631730a07498ac7b50d3b013158c6b9e8e8262b18b9602970c563c0ead3a218ac632c28acc3158c5585c58862b18cd600d70c5631867696218ac636ad38453158c6d5a708a62b18173ce214c5630d61a02e98ac605cd33053158c0b9e8c8a62b18bb56a10cc563c0ead4a198ac630ceab033158ee5b0360662b1dc33a8c0cc563185ce1a198ac743c1086b3158f07aab08662b18c851ac2cc563,0x188819ac043598ac6a9180cea2e03158e220619db0b062b18cb0a2c2cc5631561662198ac770cea6443158f019d458862b1e07569c14c5631531a3a098ac63358085d3158f019d460662b18c33b610cc563c0ea9ca198ac782a03b0b3158c6540665662b1e190119acc563c7509d8198ac781a047533158c5cb0163262b18a98d1d04c563b867538098ac6335809593158f019d4e0262b18c33b6304c563176a9c2198ac630d53b033158eec2a660662b1dc3550b0cc563,0x1c18aa83198ac618d5510b3158c81aa7a0662b18a26b990cc5630f08991698ac7b08d33453158f0ceacc8a62b1e0f559c14c563c3468ba298ac633d746453158c5c34a43462b18a2e6cc08c563c187683118ac618d2d0ca3158c60e9625462b1e0c4b4168c563206add8118ac78060bb2a3158ee020c5d462b18ce814c68c563d4062b3118ac606ac570a3158f50188cd462b1e1830cca8c563888172c058598ac689181d5a7283158e2206585163262b1aa45c33a9980c563,
0x81a540bacc5631b50e02998ac7431a26293158c51734e0262b1ec98ace10c563c189502e98ac74262bd013158c61abac8862b1d0c64c8b0c563186aa96218ac618d550cc3158f062aa0b862b1dd984cd10c5631467732218ac6187968293158c0b9a760262b1862e4c584c5630c5ca0ac98ac7b3a13b013158c0b9e8e8262b1d0f0888acc563145cd18198ac78615a0633158c6173421662b18632c0cacc5631834459598ac633d440533158c5da2a58662b1822e5740cc563,0x8a2e69910c5630c69550598ac7b262c6463158c81ab4e8862b1d098b9910c563c187551098ac7b262c7813158f0625543262b1d03469d04c563a131738098ac630d5d8c13158c5172660662b18a065598cc563c350838598ac770d117433158c8172760662b18c35b190cc563b807103598ac62819aa633158e81a3429662b1819ab08acc563b868d1a198ac640d5ab033158e8cc5850662b18c357610cc563a308991598ac7807550633158c0d2aa19662b1e0255416cc563,0x3b3aac0c13158c65851612e2b18ca8d0d05c563a102c66658ac740cca2c4b158c2786858362b184f0d0b06c563a043902dd8ac60aa2ccc33158e810e419762b1d00a119cec563a0439321d8ac603881ccdb158f66508c8b62b18d88a2c29c5631a91a1a138ac740858ccab158c3a068694e2b182e0a33a8c563a191a16158ac6a11431a26453158d52051734cc062b1a6460c3aa830c5635080c69550c98ac6a118312aa0b3158d12081ab4ec062b1c440c3576320c563,0x1183a0b94a8ac77005886b5158c17a81296a2b1e00ba2c2d4563a0118d8da8ac783a083635158c6a580656a2b1dd98c6c0d456323318d81a8ac7802c386d5158c8c18729aa2b180730e5354563c03219b2a8ac61834670d5158c3c0886baa2b1c440ca91a1a1c5638880d503434b8ac711142646858b158c6588161ae2b1d0842332ec563a068d160d8ac7426342c1b158c61a55482e2b18634aa825c563b931a320d8ac776702641b158e84c68c8362b1ed5a70504c563,0xe0e8221ad4563c302c332a8ac788628b0b5158c5645c606a2b1e203a298d456319817185a8ac783a0885d5158f0c0b0e52a2b190e8b8c0d45631762058ca8ac62b22e7015158f101d15c2a2b18d4b01ca5456319817384a8ac783a089595158f005d0e52a2b190e8d5c0545631762052e28ac788628acc5158c6c451598a2b18d48c6b1145630e818d6628ac783a0835c5158e86462e88a2b18da8161654563c18a2c64a8ac61e1458595158f00e8a5c2a2b1877010d654563,0x8cb5d6305c563c86bac20b8ac740d502e17158c0c6ace02e2b18135b8b05c563c038502ed8ac64662a119b158f00cd419962b1e1a168ba2c5631b465e3458ac603c8174cb158f6650cc8962b186b4ccd06c56319c081acd8ac61e610361b158f611a668362b1862644566c5630c4cc8a8d8ac61e113229b158f611a668362b1e19d59906c563c1eab380d8ac7868d1741b158c67ae8c8362b18bb102c2d4563c431458ca8ac636228b195158f101d14b8a2b181a962b854563,0x8c2505aacc563c04b416998ac77010a05d7158f0da154b0e2b1d031a818dc563b803506638ac740c6a0e17158c818d4f40e2b18a21d7321c563c1e35580b8ac62a22e7017158f060d5442e2b1ec88b1e05c563c01d5380b8ac6303ad8c17158e87884252e2b18a88b9c05c563c3204570b8ac61ac08d297158c6405ce12e2b18cb021ca5c56319d06c08b8ac77010a0e97158f0da15582e2b1d031a8465c56319517380b8ac7802867297158c510eac8ce2b18da956305c563,0x8b9602c2cc563042746acc8ac632c28b193158f040b15c362b1e0d0221aec563a057917018ac608af3c689158c109d1a9722b18a98b8c0cc56319ac042e98ac740af23033158c115e788b22b1d206698a645630731ab40c8ac770cca7419158f501941d322b1d03329d06456318567560c8ac632d40b0b3158f04c5163262b1e083a2970c5630d5c043598ac6068edc583158c2745c58862b184e8b8b10c563a308983598ac7b0953a433158f0428a5c662b1e1a554b0cc563,
0x944022c79e34456315322e2c48ac632605c599158c84e8d4b122b1e21501ca5c563c15203b0b8ac788418a5cb158c05a915c2e2b1e0d5021acc563a05cd17018ac628b9b8703158e86344c8a62b18a2e69980c563c187550618ac618d2aa193158f0625541662b1903569d80c563186aec6418ac60ecc2a233158f6cd5220662b18bb4088acc5633b31509598ac676aae1033158c1ce8b02662b1d18169c14c563c352d39418ac630ceaa193158c5c58503a62b18d6678ba0c563,0x1c18303a654ac7a0c61743a958ce19b868952b1e044718a6a563c1e863a0d4ac7a60cc741a958c4c231a9352b1ccce0ec06a563d062e3a0d4ac73306e701a958f011c60d352b1e0238c526a563983b9c20d4ac786723341a958c6ce6858352b1ec1c70d06a5630708d83654ac60e11b14ca958c605c629952b188c621d32a563136659a254ac61e06314ca958c3c183a9952b189b165d12a563888172c40b0b8ac7111884c51633158ca231083a29722b1c4460d504435c563,0x3810e414d6958c610b829ad2b1c01e06c35a563386721a2b4ac784d43a0c6958c0ce99488d2b181a972831a5630358750634ac784c0b06c6958e8c216298d2b1d0c1c0d91a5630739852234ac65103170405da958e223418180d752b1c4408f0301aea563a88c0b12074d4ac7911830640e9a958e223418b85d152b19441c338e1a2a563d060602ed4ac62310178da958f02c4819b52b182c405e96a563d062e162d4ac7a0c20359a958c478406b352b1e05881d32a563,0xe14483525a563a08706b0b4ac621ce0d416958c4770260ad2b1819dd2831a563033b2520b4ac7b119ca446958f0a211a98d2b1d18170531a56311d1a980b4ac786a1ca0c6958c0d4b9488d2b1ed4392905a563a30846a634ac74119c14c6958c67261482d2b1877034c11a563026ce506b4ac606664a456958c6333948ad2b18064c2975a5631a1620a6b4ac6318c406d6958c60e6341ad2b1898874c15a563c088e116b4ac78811c14d6958f4199868ad2b1883423535a563,0x88ee06911a563033a64a0b4ac7440661596958f09817052d2b1d0c198585a563159930a0b4ac60674ca446958f63439488d2b1818d70531a563a30860a5b4ac60e730a446958c4770a602d2b1d9802c4a5a5631a523580b4ac7a07411616958c4d4b0252d2b1d9b31ac05a563843c3580b4ac623b81b016958ee0c48452d2b1ed4470d05a563d8312034b4ac74611c1496958ee7a60682d2b18ae4c0d05a563a308c8b0b4ac7462238296958c0cec3282d2b1ed4466505a563,0x3808e314d2958e60ee708a52b1e19c8cd14a5631b39a16294ac7b071c3452958f022ea43912b1805eb4b122563a310d8a644ac74318874c8958f021da19912b1e043c43b225630ee10d6214ac61e388ac48958e22309a87282d2b1b44019d32521a563c88d8d0e4a434ac6d11851211a96958f2200c6b9052d2b1e4451842e0a5a563c8800d730a634ac75100e7261486958da20477034c0d2b1ec6872505a56300d930acb4ac781a1c8296958c035cc2c2d2b1839c98505a563,0xe1a38cd06a563d8574b80c4ac626d40a5c2958f40c5159852b188f0a2970a56311d19d2214ac623b8035c2958c3c631a8312b187a894b10a5631350352e14ac620746acc2958c4780b0ba52b188f014e70a5630e8d0d6214ac61e12c2c52958f0d43941712b181a97290e2563da87252194ac746108d4b8958e8233829712b18ce4c290ca5630ee06981c4ac7460602eb8958c03aca58712b1d18180d6e2563a08d03a5c4ac635123a432958c6a258c8652b1e0238c1b4a563,0x94407a896160a56311e1458c94ac623a2e2c42958c3b84868652b18ce478504a5630f512c2194ac7a0628b0b2958c4745c60652b1e803a298ca5631366043594ac61dc242c52958c62e3c28312b1e8280e52ca56311e02c2e94ac626a033632958f4030875652b1877086b10a5630f51616214ac626d40b192958c4745ce0252b1e803a2b84a56311dc04ac94ac61dc24ac12958e0746ae0252b187a896304a563a1e11914c4ac635d26ac12958f0c1c60d312b1e0c5941662563,
0x110e706a194ac623b81303a958e8c6081d652b1818d92b0ca563a26060ad94ac626a2e7032958e8220cec652b189a835c0ca563c088e31694ac783d0c7452958f4c198e8a52b1898463534a563999c1d8294ac7a0c5c7452958e660dce0a52b1e17086870a5630317656214ac60674ca1c2958e8c260e9852b1d043c1d90a563c290e07614ac633330ac42958ca204da8161652b1c446818a2c64a56388811e1458594ac6511a00e8a5c2958ca20477010d652b1944077090d60a563,0x89a91ab06256311d03564c4ac7a07411598958e50c8ce8312b18af112b062563b831231494ac774c1c7412958e862615c252b1d19890564a56319c9856094ac7a615d7012958c4bb014b312b1887302b36256313614564c4ac6256317418958f40c106bb12b18af094b062563136a052cc4ac7a0628ac98958c478514b312b188e8ce906256311dc01acc4ac61e318d442958c3d44a58312b1d1888e0aca563033b0ca194ac7b51199432958f0a241a9652b1d0438358ca563,0x34670115c2958c6760358852b188c1c2bb0a56388812ec40a5c4ac7111a10c51598958e2204d88a2b312b1c4409a918d62256388811d031acc4ac7111a074106b8958ca20439c635052b1d440af1129622563136228a5c4ac626a463438958c4740c69712b188738c614a56315e22521c4ac7a10c514b8958c4ac8c68712b1d80318d2e2563d03a082ec4ac6262e31852958f42280e9712b1897101d2e2563d03a01acc4ac621d18d432958c5788a58912b18976205662563,0xe81822574a56319d1256094ac62bc258c12958c4da8163252b188e8b9c04a563d007457094ac623b809592958c3b84958252b1c0e8d5c04a5630f512c6094ac631780d632958c4a45ce0652b1d8182358ca56311e0469594ac74613074b2958c57019a8652b188c8b740ca563c408e31694ac7333847452958f41998e8a52b1e7a031d14a5630f08c6a694ac7302ee8c52958ce19c728a52b1d11e218b0a5630252f50e14ac7847717442958f074881d852b1d0c6c2b30a563,0x38521c22c6958c6760258952b18a5cc4511a56388812ec40b194ac751025645ce02958ca234203a2b852b1e4409a960394a563a8813302e7094ac7111a074112b2958f220676032b052b1944421d1ab80a563a8815e2258c14ac625645cc42958c4d4b01d852b1899817330a56319d80ca194ac708746ac42958c5788960652b1e84062b94a5631352039594ac7a07409592958c6760958252b1ca18d1d04a56315e22c6214ac625d80b192958c4ac5ce0252b189ab01ca4a563,0x887302c35a56312b17180b4ac7a060885da958c6744858352b1e818a2c25a56311d17180b4ac7a00e8a616958c4d9810d2d2b1877090b06a56318b8f0a214ac60674c9432958e880cc2b652b1e1302e0aca563a18330b194ac62b3261432958c0c6c9486d2b18948b9c0ca563a3112065d4ac741101d636958c63448c8752b1e83030176a56311880bc6d4ac7816240cda958c16202f4b52b1e83170b16a5630317652234ac74613114c6958f0843b418d2b18073b8191a563,0x1888d03a0885d4ac791033b01858a958da205664785052b1895917111a56313302e2634ac633b01843a958c5664780a52b1e84302c35a563d080c532b4ac7a0740859a958c6760858352b18acc78510a56312b22e80b4ac7a101d1616958c4cc0ba12d2b1e940644a5a56319d80c60d4ac708745d016958f60c48c5252b180ecd4384a563c231650c94ac7a8d1c7412958c4766a18252b1e84314531a56312b229c234ac62660538c6958f40e820b952b18ccc8c614a563,0x10f4160c5d4ac79e301d43a958e6c19788952b1e818301cea563d1e80ea1d4ac62162c18ba958c16203ac752b1e831b0e0ea563d06101acd4ac623c20359a958f02c40e9952b1e0c181d32a563d0630ba1d4ac670cdc344a958f0a44d48712b1818bb29622563a302e314c4ac7461310e98958f0843b43312b1e0c436866256300e7706644ac78521c21d8958c676026b112b18cccc45622563888d08628b0b4ac751025645c606958ca234203a298d2b1d44099817185a563,
0xd1b0903a5a56318d123a434ac631a258c86958c08cd9702d2b18948b9c05a563a3112066b4ac7411017a56958c5c448e82d2b1d18c103a5a563031b2560b4ac744c0c1596958c4d45ce02d2b1d04419d85a56313506b80b4ac7460602ec6958c03aca588d2b1d18180d71a563a08d03a634ac635123a416958c6a258c82d2b18c5c10176a563d0606035d4ac623c0c06ba958f02c481d352b1e0c1903a6a563d062e17454ac670ce3868a958c4c0d80e752b189840752ea563,0xe144846a5a563031ae414b4ac74610b8296958c035cc298d2b1839c98521a56311dc0d3034ac6067643416958f6a238682d2b1818d70531a563a1e060a634ac60e730a446958c4770a602d2b1819dd2831a563033b2520b4ac7b119ca446958f0a211a98d2b1d18170531a56311d1a980b4ac786a1ca0c6958c0d4b9488d2b1ed4392905a563a30846a634ac74119c14c6958c67261482d2b1877034c11a563a318202eb4ac606364a586958e898180d6d2b1d188903a5a563,0xe81d00d66256310e8c6a194ac633d452c18958c4bb0161652b18843a356625631361458c94ac7a0058ae1a958f40c110d752b18ce890d60a56315e12c2c14ac6210e8d4b8958c4ac5c60652b1899e02174a56319d1216294ac626d40b0b2958f40c5163252b188f0a2c2ca563d007452e14ac623b8086b2958c3b8486b052b187a896160a56311d205ce14ac623a2e2c42958c3b84868652b1839c7850625630f512c2194ac784d439416958c0ce99290d2b1ec6872521a563,0xe81d021aca56319d821ac14ac62bc458588958c4bb102c652b1895917380a563d080e8ae14ac626a580e52958c4cc0b9c252b1e81d044aca56319d80cac14ac708746ae02958c5788963052b1dc1891914a56318eb25cc14ac7b062460d2958f0625943252b1e118b282ca563d468e33414ac7a615d2e02958c4bb1029712b1e843145662563136228acc4ac626a463588958c4740c6b312b1e81d041ae256310e718d414ac62bc44a588958f42280e9712b1897101d2e2563,0x2328017633558e2204bb102c2d2b1c4468431458ca563888136228b194ac6511a101d14b8958ea4041a962b852b1c44681d04435a563c8819d80c3584ac75102bc44b0b0958c4d88a2c2d2b18959171622563106a58acc4ac626605c598958c676030d0d2b1839c8f0a0a56315e2258434ac7a10c51616958c4ac8b8c0d2b1e84074531a56313302e30b4ac7a074110ba958c676030b152b18acc8f0a0a563d08a0394b4ac7a0a407616958f420314b952b1883522b85a563,0xc19c00b54d563c1ad23a09aac73611a7413558e60a1ce82eab1c1846c544d563990c7380baac7819939417558c69861112eab18d30c0a85d563982da1a0baac701c047517558c6580c6c2eab1e0848c525d563d3029ca0baac6360531617558f098a8e82eab18c2178445d563d842f050baac78842414b7558e6c2346866ab1e0507052e5563190860a5baac7061191533558ce43386872ab182f04252e5563c14101ad9aac703c103633558c398206c66ab1c1a005d4cd563,0x27419b8455558c4c1d8c12aab1cd98d0b0555639b075320caac79cc2b8415558e6ce0c582aab1e5a463504d563da3cc180aaac63422e10b5558e1d10ce866ab1c181a832e55631a0c2165aaac7808682e35558ce860ce86aab1a6402f3084a65563c88c13820359aac699103cc206c3558d32038f040d86ab1c4441967a160d563b08833801751aac65107219b8689558f04e080ba6ab1871e08194d563390cdc22caac60bcc210d9558e079840ca6ab1c1967a10cd563,0x183035070baac78322086a7558c1d0505a8eab182f088435d5639b1423a0baac78182a0cc7558c3830851aeab1e0c882155d5633a1433a23aac6314360e17558f11054198eab18981a8465d563c0441ca4baac736283b017558f03050e22eab183a0a1a85d5639b181d40baac7840508e97558f082a1192eab18c0c42565d563806a8170baac7803047517558de828c542eab1a84439c433a0d563d481a31842caaac749073860ce85558c68c8c21aaab1c198283365563,
0x8d99084a65563c0a62074caac70660a0e1b558e618b50b16ab1e0d9021aa5563390cdc344aac7a081a60d3558f03334e506ab18983b1844d5639b0753301aac730cea8583558f403360d46ab1e6b08e1a0d563c0ccd3829aac7366843433558e619d50866ab1e8066c154d5639b3431819aac78211c60d3558f04238c526ab1e0b3919a0d563c262d4741aac7808eb0623558e6716058a6ab1ed1e60c08d563c1c21086baac78882a1197558c6c444252eab1e060a8385d563,0x1a30310ae16ac622a2e6442d58ee00c0ea85ab18330b5a0635630e1d4440d6ac743c10c6c2d58c0d0aa58b1ab1d18543170b5630f028ca256ac7461462d42d58c3835850a5ab18c65c8b163563034a5162c6ac606a0c29d8d58c45462e0a5ab18c60a9836356300d18e6ac6ac61cc2c2852d58c3a66050b1ab1a6460e321086d563548c4462a119aac6a91818c541c3558d522618baa162ab1d6460d91043555639b3284645aac634610859b558ce70c19d0aab1e22308466d563,0x22b8708852d58d122e101423a5ab1a8401a52a9623563448a303109596ac6691601aa05c2d58d3203d0146515ab1d245c01823a8b5632c80e616c2816ac74606211d2d58c4545c5885ab187a028c16b5630e616c2116ac61d32e0428d58c0d2954871ab188a8b8c0cb563b00d503196ac61e80a344ad58ee00c11aa5ab1878eb0206b563034aa960c6ac74605095c2d58e8d8205ca5ab187a046506b563b80223aa16ac61cc2c2852d58ee10141d85ab181a52ab063563,0x89951740cb563b8cc83a216ac7703050d42d58c570ea1085ab1818ab2b10b563a260508e96ac7703007152d58c63a8ad085ab1dc0a103b0b5630315656216ac760c0a15c2d58c4c85ce0a5ab1dc08a1c50b56318e16b4216ac62b3a88842d58ee10141d85ab181a52ab10b563a303604e16ac622c2e7052d58ee0310ea85ab18330b5a10b5630e1d444296ac625da14c52d58c0866a98a5ab1898435614b5631acc1c4296ac606c606a52d58c6ae1022a5ab1886615a14b563,0x2333ac0852d58c078c560a5ab18888b9c14b563b3621070d6ac61e80a3458d58ee00c11a35ab1878eb0214b56303386a8296ac6358446852d58c4b9101ca5ab18c21518b4b56302e2246a96ac62e2046a52d58ca228c50d8385ab1984010cd5560b563548a2606a1196ac651026545ce02d58d622cd8a0ec05ab19a45c0c14388b56330810cc2d6816ac75902b8751102d58e8981a8385ab1899517310b563b36283a216ac621985ac22d58c570ea2045ab1810cd550cb563,0x235708222ad58c672830a15ab18ae198142b5634c803386ab016ac751025445ce02d58d522e060a8331ab1d6450e0c2146b5634c815e80a3446ac75917064410aad58e320674eb0205ab1895117310b563a1c1842556ac62bd014458d58c674eb0045ab1819c2ac14b563b8181066c6ac62bd023418d58ee0c810a95ab1819c35510b56312a22bc216ac7719907418d58ee060a1a31ab18ce9d4210b5630339558096ac62542e7012d58c578146891ab1d830a2344b563,0xd1b0884a4b563b9cc103616ac62bc0a3288d58ec18511945ab18ce0b6140b56303156521c6ac62642c781ad58c570646885ab1d830a214cb56315997040c6ac77080a11d2d58c0d2954b11ab1d181884acb563b00d502e16ac61e80a328ad58ee00c11d45ab18730b6140b563a303108e96ac622a2e2c42d58c3d01460b9ab18730b6108b5630e99702146ac625da1458ad58c0866a8b15ab18984351c2b56310aa266456ac6263854c1ad58c662990235ab181b184352b563,0x8ae19702135630219aaa436ac625445ce02d58ee060a8331ab1d1a0421a5b56315e80a3446ac77064410aad58c674eb0205ab1818ab29623563a3621094c6ac7702840e98d58ec18141c35ab18af408ca0b563b832043546ac6339458502d58e8c50d8385ab1810cd5560b563a2606a1196ac626545ce02d58ecd8a0ec05ab1dc0c14388b56310cc2d6816ac62b8751102d58c0c5595885ab1d19030570b563a31183aa16ac631d456842d58ee060423a5ab1818ab29623563,
0x66230cc4a432a2b1a84031d4e8c0c5634480ee29d1842ac606a4474b5158c39704682e2b1831a74614c5630f3a2c2222ac7460ec6095158c0ce5219aa2b18728c8d05c5630f312c22a2ac61d2b51046558d322e0e108435ab1984010cd552c35634c8a362221296ac6a917030541c2d58d522c181a8385ab1a640af4051943563ac8b8322086a6ac799033941b0a0d58e8d8888435ab1885516660b563b0606a0cc6ac746810859ad58c57a028c15ab18ce506c213563,0x1308c0c172a438ac6610018f554b1158d4230303aa8662b198460607910ec563308c0b1ad21a8ac6067652195158c68ea74404ab187714c8a2456300cd533438ac606a447517158f032841d2e2b1e065c8ba1c5630e6a11ac18ac741c40cea7158c3ce8b0a10ab1e1a50852cc563034ad3a418ac7460ec6113158e870640d662b18730a8e60c56300bd750d18ac61e625850a558c031d5a8662b1819ca422ec563c347552198ac61cc2a2c63158c02f5d42662b1878ab83065563,0x1c290ec0d42ac62b5858588558f0ba508170ab18174ad322156302cc1a74c2ac6054e60e93158c0ba0699b0ab1818e7588a956315ac252c42ac62bc551183158d1200a63cac0cab1e440153988a5c563448c2981a0ec2ac6a90339854588558e1200c73ae850ab1a840ce95a860c56302a73106b8ac6339854438558c674ad40662b1818ca9d0e1563c2981075c2ac6339822c58558f0a43b028cab1814c79511956302a730a4b8ac78531e5846558c0c73ac2b0ab18ce958314c563,0x2318d3a089558f0a417604e2b1aa46174a1085956354802e95a7082ac6991469834252558d1228330683b0ab1a24614c0d072956354819cc2a3182ac70900639d7444558ea2056b096160ab1d1a615085956302a7310cd8ac74398540c6558c6730a8c0cab18ad612c21956315e2a91038ac605d2b4e02558c0a9cc452e2b1e14c0d076156319cc2a2c42ac60639d7428558c578aa43122b1818ca9d819563a34c1094b2ac7419820ec6558f0a6041cacab18ce608c629563,0xac4617089910d563588c1ca108696ac6b10318ea7440558d62047714c8a22b1a24018ca53b035634c8a34c421296ac6a118432841d2d58d520032e0b331ab1a24614c21072b56350811cd423582ac74918520bb035158dd2057a90e1422b1d1a621086b56300cb82ce16ac6239a84686558c631a74406ab18af521c21456303194a7446ac784328419ad58f0a61083b1ab188e6a11629563]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf4 : Safe 1 [3968,2144,2072,1104,1064,584,518] :=
  runRoot_sound 1 (pr := [0x868020108800000444000002220000011100000088800000444000002220000013401008000000008a000000045000000022800000000022800000011400000008a00004000406001000101800800080c004000406002000203001000101800400048e000000022800000114000ccd6668000ccd66688c0402,0x48000406066020133010084000002200020300000022820001019000080c020000009000000599accd11808040440004061100010180000008a000000450000002289000080c48000406200000451000002281200010184000008a04800040603301009980804cc04021200010189000080c00000008a000000045,0x120000009000000599a0400040620002030000010180000080c80004062000020308000406400020302000001100000088000406400020320001019110000c8880006444000322201009110080488804024000001200000090000004440201220100810001018000001140000008a400020310000022824000203,0x9000080c80004062200000111000000840000022000001100000088000004400020320001019000080c04000001200000090000004800000210001018800080c20001019000080c8000406040000012000000900000048000002ccd000800080c400020320001019000080c004000406002000203080000024000001,0x88000004400000220000010000080c0000406000020300001018400040620002032000101840004062000001100000088000004400000220002031000101810001018800080c40004064000203200010184400040640002032000101844000406400020320001018800040640002031200010189000080c22000001,0x8400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0xea1c00ca9a363c1ca0152b46c6e503188568d8f08e806c4d1b189b588b15a363126011aeb46c63380232d68d8c398046cad1b1e0298ca15a96313508b12b46c633d2234568d8c6d0442bad1b18cf008d95a3630e6011b2b46c79e821c8568d8c478206cad1b1e058a8531a963170a7142352c629c0a62c6a58c6029ad18d4b18c0525ab1a963c40a5d42352c7853486846a58f380046b951b1e12814a71a363d4301196346c783a052a468d8f07408558d1b1e0f0062b1a363,0x8c0595a25a963180b0b54b52c788163a816a58c622a8e82d4b1dc3488d0da363d4401195b46c784a052a368d8f09408556d1b1e130062ada363c25081b1b46c7707a454168d8f09281532d1b1e0e500ab1a36372817440b46c62cd4262168d8ee0f44688d1b1e12014a75a363c1c02952b46c7838042ad68d8ee706310ad1b1e11840d95a363c3691162b46c784a0529c68d8f0d0045d8d1b18d2805ab1a3631a600b56346c783a1036468d8ee0f48684d1b1e12500a75a363,0x37062988468d8dea043508d1b1a645c1e911a1a363d08c24a0529b46c6991a870046568d8f323072814a8d1b1e6460e502155a363ac8c1cc018ab46c69918474206c68d8f092814b4d1b1e0e502989a363c1ca0435346c78398032a68d8dca05c604d1b1dc1e91115a363d4380236346c7839802ac68d8dca05c508d1b1e11d08195a363d4380294b46c783940aa168d8f07281152d1b1e0e6022a5a36372817440b46c78474216168d8c5c2cc502d4b18a70898a5a963,0xd118a7211a3631428e983346c7707a434268d8c52339484d4b1dc0870529a963a30860a534ec645730a426a58c5c23a604d1b189b232915a763042ce522b52c63308c06d6a58c60a1829ad3b1e118a6215a3631828e982b46c633ca434568d8c4c88829ad3b18c4270535a963182860a6b4ec60e59c3456a58ee2028298d3b18a42ce911a963b81098a6352c62b1a908c6a58c1c1e14d8d4b1b171a0a11a963ce84018e546c78474029ca8d8f51830658d1b18af500a91a363,0x8ae6a0285a363b8462c40b46c6e6a04a8168d8c5c147602d1b18b8290d05a763d430a034b52c62b1ac0896a58f06211552d4b1b1ac22a05a963c2642830b4ec770ca434169d8ee0138292d4b1e029702a5a963c0384554b52c635708a816a58e888622c2d3b1dc1e52505a36317051ca0b46c7708c188568d8f0b1c1502d1b18b828cc15a363b83ca1a2346c6290b4a4469d8c5631811ad4b1b174a0a05a9631704e982346c783cac34468d8c50b39482d4b1d042d0531a763,0x2301a16ac29d8ee014668853b1e800ccab0a763034419b614ec784a032b468d8f580045d8d1b1ea050ca91a3631a8c216a346c7a8a0429c68d8de1803158d1b1b445c1e521a1a363a8814859ca4352c7511702138296a58dd2056353022d4b1dc45c2314c41a36378862e32828352c75102e0a3a6068d8c52167282d4b18ac6a6029a963b8462981346c6c5c650426a58ee0f2908ad1b1ea18460a5a963b8462942346c6c5c650816a58c5c147488d1b18a74404a5a763,0xa240a468ab80a7631701b27094ec62c034ad129d8ee0148e8253b1dc2051d04a763184883b494ec6291a2ac429d8c5c14868653b1ea4601e88a763d46103a514ec77082334229d8c610172d453b1eb00a1988a763182919a294ec6301b266529d8c01a44e9a53b1880695954a763c02919a294ec608d1570529d8f1c245a8a53b1e202c1d94a763c02903a694ec788d2674529d8e6c842e8a53b1e81019994a763170519a214ec62cc1306c29d8f50140e9853b1eb00a1950a763,0x1c058e541946c74462e88328d8c6163560651b1e83271d14a3637868e2a2946c6f011c15528d8ce0b3d28a54b1bc117a514a963d4809876152c79814b0ac2a58f580561a851b1ea058c270a363d40b1b42146c7a00d8aac28d8c0d1a0ed851b18b33013b0a36315ea0352146c6351988d428d8f5143113851b1bc30622b0a363d4316342146c6f501ca8428d8f2205c148cd053b1aa40b80d9330a763588140d227494ec73102c034aca29d8ea206194858a53b1e445c02919a0a763,
0xea20a1a8ca3631a898469946c7a894089b28d8f502c8d0651b1ea20b1a0ca363184883b5946c62e1aa8c328d8f51180a5651b18b3501a8ca363d44a04c9946c7845408eb28d8f08f0115651b1e10052baca3639a80e541946c78474216328d8c59a301d451b18ae6a0388a363b8462c41946c6e6a04ac228d8c5c35718451b18b34013aca36315ca0671146c7a881895a28d8f50238e8451b1b940d2b08a363170af461146c63099852b28d8f082b154651b18c3462c4ca363,0x2c6a511446a58c58f008b951b1e0d502991a363c1aa0436346c78358032c68d8f060286d8d1b1bd4050d11a3635081668c04e946c6e902b9a80d428d8e5406a26623451b1ea46a250c44ca363d48d40b1c68146c7711a88c58d028d8de21cd4072a051b1aa40b86ad460a36315cd4071146c7a894311a28d8f502c718451b1ea2316308a36373501ca1146c62cd180ab28d8c6a26622651b1dc028e50ca363d4462c41946c6e6a0388528d8c5c356a0651b1eb04013aca363,0xdc0291906a763b840a320d4ec630910669a9d8f08a815c253b1e115023a4a763c22c039494ec78401476929d8e6a028e8253b18b23c016aa363c1c54032b46c7a88c42c2a8d8dcd408684d1b18b260116ea363c1ca0531346c78394086a68d8ee023858551b1b940d0d09a363d708e221d46c786a1846b88d8e00abc68711b1c01e40dae2363c23c022ed46c784418665a8d8e60b1858b53b18d4285912a763d405086654ec7ae0a12c4a9d8ee014658951b1e20641db0a763,0x1c058c155c46c7a015835388d8f0163350711b1c018c6aae2363ce8a0231c46c784740a5388d8c599808bb11b18af50195223631a8cc42d446c7a8a1885388d8de183062b11b1a840b23c022ea363c88c1c540a6346c7911838a810d68d8f222e01470b151b1ac46a230a162a36358873501434346c7700a3843a8d8f5118508751b1b9a80a115a363c1c540b0b46c7838a812968d8ee014718351b1ea230a306a363735014a0b46c6350a4641a9d8c5035c99313b1e83200ba62763,0xbc20621aaa363982c617454ec6f045e868aa58c48f018b551b18d306198aa363cf3821c1546c6f098045ca8d8c6330099953b1e8206314ea363072cf421d52c77101462989d8c5c142cd113b1e148ad0662963d4050874c4ec7ac0290ca89d8c603425ab13b1ea058cb422363d006c1aac46c646ae90d08a58ee204629513b18b842cd0a2763c290e865452c7a810874a89d8f10210f5513b1ea0465d0a236322ba43c1452c7a00a835b88d8c51a3a50711b18986688ae2363,0xe10562951a3631868c531346c780b1c35068d8c616354c0d1b18a3472909a363c20ac531346c780b1c34268d8e88c5c604d1b18c26614a5a363c20ac550b46c630d18b1168d8f01639502d1b1d118ba205a3631858d580b46c7a894051968d8c51a39502d1b1dc2060d51a363c2318d42346c630d5a34468d8ee03442b8d1b18a3394a11a363c0570156346c7700e035468d8f015c3508d1b18c2b54c11a363704c0235d46c78478046ba8d8c433009d353b1e110619b2a363,0xdc2314c41a363735021ac246c62e1ab85848d8f3a2014c691b1e1250294da3631668022eb46c62b940c5c48d8f510310d691b1ea0470ba12363170af42c246c79d100a5c48d8c582318d691b1ea0470d0d23637281a162a46c62e15e84348d8c59a009d2d1b18ae5033852363d440c4aca46c7a811c74148d8dca06958291b18b857a3052363ce88058ca46c784940a9968d8f510306b891b1b940c6b112363170af162246c7a894046368d8c51a394a0d1b18c2661195a363,0xea2316141a36373501c28546c62e1ab50868d8c59a3013a51b18ae6a0350a3631a89988d146c7a894311328d8f502c71a051b1ea2316340a36373501ca8146c62e1ab51828d8c5c148cd053b18b80d9330a763140d227494ec62c034aca29d8c6194858a53b1dc02919a0a763148d157014ec770ca466829d8f0b2809c253b18d2e01330a763d44a017114ec7845408cd29d8c69880e2a53b18b310ab10a763ce894031a46c7848e8053a8d8c59a300ba91b18ae6a01712363,
0x23415d30268d8ecc33c684d1b1e83060ca9a363980acd81346c7a088035d68d8f008b129ad4b1cc0260d95a363c220c1b2b46c78185cd456958d5233a250118d1b1e846123a0529a3635081668c045d46c6e902b9a80ca88d8e5406a26621691b1ea46a250c429a363d48d40b1c2d046c6a902e1ab50b08d8f091d029691b18ae6a03312363d44a1885a46c7a816385848d8f5118b0b091b1b9a80e1a12363ce894045c46c62cd1808d68d8c6a266214d1b1dc028e1a1a363,0xd18c3a315a563840d5982b4ac6299a90c46958f420562c2d2b1e8320c4a5a363b30c5ca0b4ac7081abb016958e1018d652d2b1dd0440565a36313055d80b46c74630e7446958c53351182d2b1d98040d71a3631304e982b46c7600b02f468d8e8c668e82d2b1c20666c15a563b84401ae346c62059d30568d8e8d1006e8d1b1d061d9d11a563806acd80b4ac60cd488c56958c6a02863ad1b18d02acc15a36312ec8112b46c6308ab22568d8c5331118ad2b1d98600d69a363,0x2251a1ac16958f40c520b952b18ba3625052363d08145c634ac62518d2c46958c4c29c198d2b1e81834172a56311cc0d62a46c71818b129a958e601c21d352b1c383c63a2a563988cc085d4ac7983300cca958f3821d98352b1d845d04401ada363cc813055d30346c75916601306c68d8f322e11060d8d1b1b24518c3a3a1a5632c8840d59b034ac6710299a91186958c4c157488d1b1dc220c195a363840d59a234ac6299a91036958ee82200bad1b1d9804c195a363,0x1cc8d030e92254ac7a103471506b08d8de223171741812b1e9480e885a563d056296214ac7a50c53032958c68e2a0b151b18b8c6e82225638c5c5d1014ac78571501c28d8f08e2a03a51b18d1c54560a363ce2c358c146c626a2e2606958c4ac6a442d2b1c62e34181a563d08160b8b4ac6251a1a586958f420521d8d2b1e80584665a563d0314c05d4ac6338a8318a8d8c5d1b225091b18986a6911a563130b8e0634ac6338a8303a8d8c5d1b220a91b1e840b0635a563,0x178c074742aac60bcc21295658f04e080d6a9b1c0f3081b153630e3c10362a6c70659e85854d8e0ce005d4a9b19c866e1a15963c138202eaa6c61c78206554d8ce433708aacb1e0d691d0553639b08d3a0aa6c73050e74155d8e0c2362a2a9b1cc8639c055763c0cc9ca0aaec634c3088955d8c69860542abb1cc16d0d05576380e023a8aaec632c0636155d8dc220cd69990a9b1c6407364e62153638c88c659e842a6c719118cb3d0854d8dd204d45c59812b1ba40998b8b10a563,0x3a1004d43c6a29d8dc2067a874a111b1818ca9d10a763033c152e446c6239822c5a8d8c0ba878a853b1818caac0ca7631a4a054594ec6069462a329d8c09a8c6a653b189a514a0ca7630338a981d46c625c0529b88d8c6700a54751b18ce04660ea36313316109d46c63382c283a8d8e2216990719a29b1b4464d68233453638c899e642868aac6d10b358870d1658f20d3931169b1ad044f322d3638f0c5a845aac69e08bd08b658f31016252aab1c630843a55563,0x10339422ec46c6338531443558c03ac2c2953b1818ca9d0627631aca0344c4ec62678221d88d8c09a866a393b18ce314a16236300ca53c2c4ec620b9a70528d8c6730443b11b1870a63510d56303585888d4ec61c78528588d8c0c652a8713b18945cd40ca36319c284a19aac601d61113a9d8c67ac050751b1819caac0ca3631a4a054d946c62674521388d8c6728a50711b1a24018ca9d80a763d081a4a03a894ec7a900694665429d8d4204cf0548711b1a8408e608d62a363,0x119c390223aac6335a8a4468d8c422e4e8853b18845c98b0a76319c41182ba6c633546a4468d8c61734e0254b1873508d11a3630e1ca8223aac61ab86a4468d8c622e6a0654b18c45cd0aca96319c3a0213aac631166a2329d8c68a814b711b188d5029ce236319ca11813a6c6265452c388d8d1200c6529d113b1aa40945cd380a363548133d4221c46c6f10338531283558f12003ac2c4553b1e640ce3a29422363128b9a62146c6338531053558c671d148511b1818ca53162763,
0x1105cd330546c601d5a631aa58c6730548711b1873508d62236303585d1114ec61cb83a5088d8c0c652ac0d3b18945cd181a36303155c14b52c63117340d6a58c670a80d0eab1807586889a76319eb0528346c60672aa6068d8c692814a6d1b1897202971a36319ca052a346c63394231854d8c4ce8b084d1b18ce516141a363548188b9a70152c6a10311734c52a58f520671508c0e9b1ea40ce1ca021d56388819ad4584346c6338a844474d8c670e5002eab18c45cd310a963,0x1d4819c542318a6c789001d6174449d8f320671d161411b18945cd3222363188b9a62952c6338a846074d8c670a70116ab18ce3a2c21236303194a7444ec6062ab8c1aa58c0cf40a9711b18ce2a1162536319c29c141aac601d6174289d8c0c6529d113b18945cd380a363133d4221c46c6338531283558c03ac2c4553b18ce3a29422363031953b014ec63494075129d8c0d28cca853b1899e0a90e236319c4118c5a6c604d43c6a29d8c67a874a111b1806529ea22763,0xb8404e69402d5363d081a38a8458a6c6f102e70a7050558e62211734e022ab1ca409a8a5a8435631a38a8443a6c62e70a700a558e11734e006ab1ea40ceca408ca5635480ab9a805c46c731108b9a8290d58eb2058f3229812b18d488e885a5631350ab06346c62e70a8282d58e117350115ab18cc8b1d22256319d9480cc4ac708b9a1602d58c5ce320d112b1a24018ca53b02763548128b9a66046c7910062ab8c52a58d420622e698354b1aa4099ea1421a363,0x59200d4ca53c22b1c640ce115c40d563]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf5 : Safe 1 [3968,2144,2072,1104,1064,584,324] :=
  runRoot_sound 1 (pr := [0x20010012388c004060cc04026602013301009980804cc040201100000488000024400001220000091000004d004020440000122000009100000488000026802010000008a0009180080c0009180091c003301009980804cc04026602013301009980804004400045022000009a008040002aaacd00402555aaac240201,0x84400002220000111000008880000444000022200001110000091808040000000450000002288c00406460020308000011446002030cc0402660201330100844000012200000910000048800002440000122000009a00804001001018002002030010010180080080c00400406002002031180080c4040040620200203,0x10440040611001018000008a00000450900080c4800406ccd080001141200101b3342201009100804880402440201]) (cr := [0x8cc8a22a6356364517440c6ac7702028e98d58f022856171ab1dc0509c263563c08a2b50c6ac635c046698d58c622871531ab1dd00213a63563c0b14286c6ac784068a998d58c5d4671031ab1eb884e506356313520354c6ac7a822b8818d58ee00851d31ab1dc050a3263563a30a142cc6ac62e2027298d58c6a408d531ab1e00d0e2a63563d46a046546ac7710288ca8d58c6a7012951ab18a70ae10a3563b811438546ac741c286628d58c620670d51ab19c28ae10a3563,0xe021a0aae356310db8141c6ac7a860a2358d58f02c4429b1ab18b8198a1635631a0a5846c6ac63006568d8d58c600c2d5b1ab1e2018ea163563c0ca4342c6ac7a8d405198d58ee2050a331ab18d08a2e463563b8114270c6ac783228a548d58c6370119b1ab183b0a1c363563b8814285c6ac62e2147418d58c6870099b1ab1d0c0d0a36356313114354c6ac6e82342858d58ee0c80a531ab18b8851d063563d4304294c6ac783228aa18d58c6605d1131ab18ce8222a63563,0x8a44396a23563c2894868c6ac629c0c4c58d58f0621b4231ab1e181a43523563c7086d6846ac77014c6508d58d886dc0a11ab1d070883363563c088684ec6ac77060a0758d58f0621a11b1ab1e38435a16356319884156c6ac7843486858d58e8cc444531ab18a44cb506356314e11314c6ac78312d0898d58f0c290d431ab1e384b5a063563b80b1940c6ac6c4b702818d58ee02144571ab18c44aa82e3563d4031035c6ac78086d08b8d58c606e05471ab1e029842ae3563,0xe02990a0eb56311e05510d6ac60ed22ac1ad58c11345a835ab18cf00b186b5630f4110a4d6ac780b23281ad58c61628c835ab189b531306b563136a6260d6ac620b8e501ad58c4d42ce035ab18c0c4c586b56310539660d6ac631c02ae1ad58c67a454835ab18d840a526b5630e6011b0d6ac6403a6684ad58c4232ac435ab18ce101436b56318e9622c56ac624236429ad58c630509c35ab18781910a6b5639863616856ac60ec628e8ad58e8cc4288b1ab1dc40950663563,0xea1e9290535631acc04a4a6ac62e8233414d58c573006c29ab1b83098d05356317032322a6ac62e980acc4d58f0da1858a9ab18d0e02535356316519c20a6ac74182878c4d58c514c8f029ab189a601566b563136a622c56ac634380529ad58c633009c35ab187a1110a6b563c053232856ac630a628c8ad58c1d440a335ab183a055c06b563065c0270d6ac60e115621ad58f014c8c855ab18cf101586b5631a10a3a0d6ac633808529ad58c39810ac35ab18d0051d26b563,0x8bb588b063563186b2940c6ac770d626418d58eec2c2d031ab1dda88ca063563186aab20c6ac7a8d281194d58ee0f430d09ab18d61c04a5356314cc2b8426ac7703050e14d58e8330a1989ab18c6019c353563330a2b8426ac62e14c8c84d58ee0f486829ab18b2600d653563d4380194a6ac62b9803614d58f4c0172829ab18b85319113563b8420474a6ac7a8c64ac14d58ee1050e129ab1d130a198535631a019c34a6ac730a2b8414d58c6845ac429ab1dc0c023a53563,0x8c60b1a06b563c1c04550d6ac7838088a9ad58ee701d1035ab1e808b1a06b563c23050b0d6ac7a88022f1ad58ee1ac45831ab1eb06c9906b563d20d8b40d6ac744183871ad58c58322c435ab18ba6015663563c368622c56ac634228b918d58e830509e31ab1ec21b2b40b563a053a32846ac628a628f02d58c684517151ab18b3050b14b563d843656116ac740a746428d58e8708c8531ab18b08d5a063563c3404274c6ac61ca08ca98d58c69810d531ab18cc8aa8863563,0x8a6609c22b563a1c031a8c6ac78e10d8d0ad58ccc284f111ab18b85313223563d41d626216ac62e940c998d58ecc318d0a5ab1e98045d063563148c53c256ac7708404e98d58f518c89835ab18d064c1a63563c2518334c6ac730a13841ad58c68454c435ab1dc0c01474b563d43d22a416ac634828b912d58f070514a85ab1e381b2b423563b803232856ac62e0628c8ad58f50748a865ab18ba050d0cb563b8032340d6ac660c14d432d58c5c0c51835ab1ea1c014c6b563,
0xe840b1a14b5631a32151296ac7706244452d58c52268b505ab1ea1891034b563c189650896ac78ec24ad02d58ee02c8ca05ab18b858a320b56314ec221596ac7431310a52d58f102c8d0a5ab1b164c4214b5631489956216ac77084051d2d58f518c8ab05ab1dc20a1384b563c211456a16ac784a308cd2d58f08450e2a5ab18d08aab10b563c211457116ac78402972a2d58f084611d45ab1e108a1ca8b56398514b8116ac7a8d280998d58ee0f431505ab18d21145473563,0xdc05323213563330a157016ac7707a1888ad58c533055911ab1dc0c14266356315c03528c6ac77014c8d02d58ccc2855911ab18b8531460b563b83d223416ac784940a532d58f50e008ca5ab1e0e502950b563c708656856ac77014c6508d58c5c2951911ab1dc1c20294b5631742147416ac7a87010a52d58f0708a2a85ab18ce017444b563c1ca088a96ac7838451152d58dc228ba205ab18d1915510b563a0e8027a96ac783840aa52d58ee708d10a5ab1e0e1022b4b563,0x398170a8b8558f300531570ab18b856214e1563d00ac155c2ac630a2c29b8558f40c505570ab1bc28b0a0e15631830a1b5c2ac7446023ab8558c58c058d70ab18ba80f22e156317502629c2ac623a01cab8558c4628c5570ab1aa46a34a028cb5634c8b83d0c4686ac7990348451722d58d522e060a1385ab1e6460e11452a3563c48c7086cad06ac7a917014c8ca0d58d5205c298a321ab18d21145c5356314cc157016ac78384514c4d58c6700b8c29ab1e384365613563,0xe0c2b08761563d4094329c2ac7a81636508558f062322ab0ab1b1a5741421563170519a1c2ac7ac01066b8558f50140e970ab1eb00a194e1563180d0b55c2ac7700a33438558f400665570ab181a20cdae1563b886028ec2ac784628a538558f520309cb0ab1e605c2b461563170ac46542ac7a01582d58558f40c50cab0ab1eb00613a61563cc016354c2ac6351988d18558f50058d330ab1e818a1aa61563d4316340c2ac6306147698558ee2180a570ab1ea40614ae1563,0xd106a33299563c0580bb132ac640ba47426558f09458c84cab1ea3202b859563145d2260b2ac780b03aa16558ee1050e22cab1e128ae2059563045d13a232ac7700a02ec6558c60aca588cab1d03581a319563b80b032a32ac780d632846558c60ad2e08cab1e0c39111695637869622c52ac788ce44e8a558c31a58c234ab1e0c6908aa95639b20e17452ac6f0d2a2e0a558e8982d8870ab18d428d9a215631730e206c2ac62b1ac6118558c5633a0a90ab1ea189a82a1563,0xea18710361563158d6308c2ac7a862c2328558f0615843b0ab1ea05919419563188b157032ac77061c8454558c6a1470d0cab1ea18720351563158d640ca2ac62b1a505c4558f0624a0ba8ab1dc23119a11563634b282c22ac6351632e04558c6a2c87068ab1ea18701b11563158d606622ac7708233434558d8d6115888ab18c4595c0d1563d464052e32ac628ba44586558f4106099acab1d106a33459563b841446532ac640ba47506558c117451d0cab18c35929099563,0x383202a658d58f02b061cb0ab1ea190a1625563788a153046ac61ea428458d58f0740509b1ab1dcce0a1163563c0ac28d5c2ac7a86428439558dea08508b1ab1a645c18722229563c881a851c6682ac6991a861c881a558dd20563591844ab1d646a189a5051563c88c1856421d2ac7a91a81638ca0558d5206a2c68b80ab1ea18722149563158d1d0a12ac7a86269422558f0624543a4ab1ea058e3409563784a2c6812ac6c6963a102558c6a2c68b10ab18d42919a19563,0xe0e114531356319c02e30a6ac7a881910b5558ee02330b0aab1b8451718135630ec22e2226ac633805c4c4d58ee0233086aab1b845171113563cc4228a626ac6199453844d58f0700a7189ab1ea20641715563728229c226ac634a42a606d58e881858c2eab1d1190b181d5631823652236ac634a153016d58c688514c2dab1d01691905d5637a62143456ac6f4c428c8b558f185853316ab1e6111458635630f52153046ac633b8108c8d58f074054c31ab1ea106442e5563,
0x1588c1c202a656ac6b11a88c850b1558d621cc450a981ab1e62220586b563c1c540a616ac7a888310b3558ee01470b06ab1ea230a160d5637350143416ac61d1748882d58c662e91025ab1e0c58a830b563c185642296ac783122a0d2d58f501471906ab1dc230a320d563634b150416ac7831622252d58e8624446a5ab1d2028e318d563d44611621aac6c6b222052d58f015c54384ab1e0238a8749563bb39150c12ac634762a182558f3108a2c29ab18761171813563,0x1c0c428ae16ac78881d14c4d58c61632a981ab18b3117181356302662e30a6ac644745c604d58ee1030a1a5ab18c22a2c2cb5631466652846ac7840e8a542d58c611d14c45ab1e031b194235631856553046ac60e8b01a17558f1118a1466ab1e06314270d563c440e885aaac6f045cd0d1558e83960342e2b1dc431428cc563c2d2187118ac78534309c3158c57a8219522b18b856442d4563d450c88538ac7a019905ab158d6203d290a981ab1ac460e501530b563,0xea33322ac1563c28ae44192ac7a815c8434558f0aa674b80ab1d074c0685a5631889a8b194ac7a88430e52958ee060a1385ab18ae50462e2563d440c886b4ac77011985d0958c622b961612b18c44d4585a5631742343434ac7703050998d58c5118d0d2d2b1dc04661a1a563708a352c44ac63115cb086958f03a5029712b18c44d45662563d4421874c4ac62e8422e88d58c5118c5d312b1ea20641ae2563728231ac44ac63115ca588958f0d1502c65ab18222d46b0b563,0x45d190a162ab1ea206142cd5631842c685d4ac7a88c8b0b0958dcc450e9812b1ea44403b0b563c2ca407116ac78532809c2d58c573501950ab18b84ac42d1563d44a188532ac6f016386a0558c5c356a160ab1dc187222295631a851c6682ac7a861c881a558c563591844ab1ea189a5051563c1856421d2ac7a81638ca0558c6a2c68b80ab1dc028e3229563]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf6 : Safe 1 [3968,2144,2072,1104,1064,584,304] :=
  runRoot_sound 1 (pr := [0x84004062200031101008800004440402220201]) (cr := [0x15a640c66876c7935888cd12d8e67990a1a15b1acd621c344b63]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf7 : Safe 1 [3968,2144,2072,1104,1064,584,292] :=
  runRoot_sound 1 (pr := [0x844000024002032001018880000444000021000008800004400002200101900080c6002033001018c00406180080cc00406440000122000008800002400001200000840040600200203080040640020320010180080080c00400406300101980080c08800002180080cc0040608000024000012000009000005556,0x4100101880080c440040640020320010184400406400203]) (cr := [0x81756a0319563032ae11632ac605d5c0546558c57a88508cab189762a961c5630315652c38ac63518ca507158c608d9582e2b18ce0a8cc195631a8c697038ac63382d8506558c0ce55602cab18d60b1a05956319c151c232ac605c258d16558c5c058d42cab189762ab05c56303156560b8ac63518ca817158c4b85cd02e2b18d4635c05c56317606b40b8ac62e3286817158c4d8aa58ae2b1819194b15c56318632942b8ac61c1519866558c618d2e0ae2b18706b0a159563,0x1c481a8ae47902ac68900195e4f08558ea200ad1d888e2b1aa40ce61518c15638481a9ac3c222ac75102b584b0b0558c0c6569c14ab189b50e142956302b47621c8ac6339854588558c6a6b0f050ab18c6bce8421563031953b032ac6349407516558c0d28cca8cab18c582a88ec56319cc118c52ac604d43c6a6558c56b0b0b10ab18976ad421956303195a9432ac63515c9906558c4da886a0cab180657961195631a9ac61132ac62bd448506558c435cc2a0cab1819ab29119563,0x111cb823416ac62b465c088d58c56b116111ab18845cd3a21563188a9d11c2ac6315588c58558c5728c8c05ab18ad612c20b56318d69d1042ac621153c1d8558c5728c8885ab183ab4f016156318589d1192ac61e353a089158c6b1a74404ab18c551058d956318a82e7032ac63158515c6558c6302b18acab188e6051a2b56318aa258c32ac631a158c46558c62a0b988cab18c46570b1956315cc0a2256ac629995c046558d5204bb569c20ab1a24018cad3941563,0x115ea438508ac625dab4e10558c0c6569ca0ab18d45723c8156300caf27842ac60568ec447158c6730a8c60ab18d4d61e11156315ac258582ac6065738e83158c032969ea22b18c6561314c56319886aa232ac623b087854558c4bb42a961ab1810cd552c356313086aa706ac6263855582d58c662992845ab18ae60519435631ab8452226ac633941b0a0d58d620622c4e88cab1a840c4569e16156358811e353a088ac6b1031b1a7440558c622e69c10ab18c45cd3161563,0x206d646452958c0dab8f0a52b18ae1c9c04556318d8d3a202ac6063294ec0d58c4a2e69980ab1818aae314c563188b9a60d8ac6316295057158c473508d60ab1807585d113563]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf8 : Safe 1 [3968,2144,2072,1104,1064,584,262] :=
  runRoot_sound 1 (pr := [0x420000110000088000044000022000011000008800004400002200001]) (cr := [0x206ae529c0558c0d4cad3062b185709588533631ab9484588ac62e70a7050558e11734e022ab189a8a5a843563]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf9 : Safe 1 [3968,2144,2072,1104,1060,584,546,324] :=
  runRoot_sound 1 (pr := [0x100000000000008801100444008802220044011100220088801100444008802aa891100220080000000000000110011400088008a000088008a000440045000044004533340002200228001100114000110011400088008a06668000ccd6668000ccd666b3348845]) (cr := [0x8135b8b05a523c2d2042eb4a460db808cd6948c5a70119ad2918b48c5c15a523c2d04172b4a462d840ccd6948c5a062e1ad2918a3530b15a523c01b442eb4a46461688cd6948c03ad119ad291e029a0b95a523021b8566b4a462e0442ed6948f500d10bad291d206a2335a523a01d4466b4a474023172d6948f502905cad291d021a3335a523a0518b86b4a4740d497056948f0a40b0bad291837016335a52314e02c66b4a47850452e56948c5840b99ad2918b8105cb5a523,0xe144d4865a523184ba960b4a47850f50616948c612ea192d291e025d4b05a5231857a520b4a46289752196948f0b36a582d291e02ed4325a523d603a962b4a476c1b56416948e89ae3582d291ea01b4171a523a40d686634a47403ad0cc6948f5c683988d291d02d07331a523146a696234a47a81688596948f1b85119ad291d035a2325a523a01b466634a4740ba97016948c51758582d291d035a2165a523a06b4464b4a4606af58416948e81ad05c2d291812eb9905a523,0x1688d40a682e34a479114086d1996948da2281a9a5c0d291b440a3536161a523a01d6885b4a474e1462ec6948e810da316d291ddad18b11a523a06a696234a47481ad10b6948e9c28c656d291ea053418da523bb5a3181b4a4740d4d3036948c51a9b086d291d230a2335a523a3114466b4a47a81682e16948e810d199ad291d035a5c05a523146b6160b4a47a806d1196948c5a45ce02d291ea0534385a523d84a7560b4a4776b467016948e81a9ae02d2918a3536305a523,0x11852e886b4a463077110d6948c6159868ad2918d7176115a52306e0ec06b4a460635d80d6948c607422bad2918cee38d15a523181ae982b4a460d626a456948c0c5d948ad2918da8ae035a523c0d15c06b4a462919d8456948f022cc0bad291d18877035a523a3035982b4a462e0f110d6948eec03129ad291ea4062535a523d410c586b4a4629c26a456948f50431a9ad291dc0162c35a523a0b13522b4a47111a806d10b6948da229035a232d291c44500eb4465a523,0xdc2e0252da52314dc04a5b4a47a8a18d496948e8b881616d291d1589a905a523a0636521b4a477614314c6948f52286298d291ea290c435a52314dc352234a4743a46b016948e80f1b488d291dc1d03531a523a06ac6a634a47a8a18b096948c5d45c602d2918bab00ca5a523a03d6520b4a4785d5d8416948f0a2bb012d2918a2e76105a523a30b888cb4a474615d2216948c61ab8682d2918b8676035a5231762ec22b4a4608ced8456948c506e063ad2918cc1b4195a523,0x1888a0d626a434a46d114078d9486948e83466252d2918a6e13505a52314d818d4b4a4741ac4d416948ee1717602d291dc01b8465a523d4306d10b4a47aba751016948e80f1b282d291ea450252da523a350c194b4a47a87403616948f51430652d291d01e32915a523a35c5d80b4a462d06e1196948e8d433442d291d181aec05a52317077084b4a462e1599416948eec281296d291d1a860ca5a523c2ba0530b4a4770a18b096948e8746a602d291d01eb2905a523,0x1a01b4665c4a4740ba97032948c517585865291b185a2174a523c28d442e94a46c61688cd2948c615d660a52918635b0b14a523033ae52294a477602a0cd89c8f5205419b13918d416ca162b231a864646c56474615b3052948e8635858a5291da066cc14a523cc502c2e94a4636a0585d2948f0b80b19a52918b980ccb4a523c286298e94a47850c332d2948e222ec286252d291c446a450c4a5a523c88d45218b0b4a46d1029b84d486948e22350686352d291e445c282c585a523,0x8bab019b0a52315dc043594a476819d6442948f3168163252918768d0b14a5231756039494a47a814d68189c8c5235558313918b450e1cca52317501d8594a4786a0332b2948c5d40c6565291da03ace062523148aa96344e4798a0585d2948c6d40b0ba5291e1700ccaca523c286298e94a47b02eb3858948c62f2a58b1591e62d02174a5231b5a042e94a47a8a18b0b2948c5d45c60652918bab00caca523148d696144e47a816885b2948f1b8511975291d035a232ca523,
0x3481ad0cb8948e8075a1971291eb8d0730e2523a05a0e65c4a4628d4d2c38948d8c21c2ba5291b184383b4a523c043b0ae94a46c0d7070d2948c3a43d60a5291862537314a52300cadea294a477601874d8948f52030e9b1291ea0861c36a52314e0f522c4a474321eb052948e838314bb1291c44662d02c2ca5238881b5a058594a4711185b80b192948f2205d580cca5291e4461686298ca523a88b40ceb3014a46610291aaa5889c8f0b70161652918768b310ca523,0x1688a1d21eb014a4711141b8314b8948ca20522e6cd11291d068cc3a6252314dc1ea0c4a4743a43d442948e837062b31291dd850c336252314dc1e80d4a4741ac3d052948c522e6e831291874583564a5231adc058c94a4743a1eb012948ee143163252918a4579d062523a350c3c6c4a4741a1878d8948e8ac3d6025291d17062c64a5230cdce9c2c4a477614314b8948f522862971291ea290c42ea52314dc3521c4a4743a46b032948c522e66871291ea01b416e2523,0x1184ba96194a47850f50632948c612ea1965291e025d4b0ca5231857a52194a46f006885da948d8075119b5291bc01a0b96a523181b5982b4a4618d6c2c52948c0c6b948ad2918da8ae035a5231a88d94295646352320cd6ac8e8c0d660ad291d14605c35a523a18d616294a476819b3052948c3a20c6ba52918d7014c74a523c0562b3294a4743806acd2948ee018363a5291ec030ccb4a523888bb0a1874c4a47111a91430e98948f223514861c35291b440a6e0f5222523,0xe1680e98ca523a2e01d8594a462dc042eb2948f615d660a52918a6e7350ca5230e8b06ac94a4635b80b192948e8743d6025291dc2862c64a523148af3a214a461d14635c2948e8d40c5d85291d0e81ab30a52315d0317614a47680eb3842948c522aa5899391d6281a564a52316e0358c94a4746a06ae12948e8a18d6325291d035a5c05a523144ba960b4a461d16039d2948e8d4306565291e15d0298ca523b850c58594a4743a353032948c5225b9845391e144d486ca523,0x1c88c05ac56614a4791143b00d592948f222e14306c65291d445a0675980a5232881489752c34a4746b00c6b2948e87601a965291d0e87a910a52315dc043594a476819d6442948f016b15c25291d0e87ac04a523b850c18e94a476819d7012948c5225d486d291d1a80ccaca523c05a2b3194a4770a03b0b2948ee14036365291da06acc0ca523148ba3a194a461d160c5d2948f016b14c65291e16862c2ca523a1d0f18294a477014d7016948c5225d582d291e02c14e74a523,0x11489ad6114e47a806d11b2948c5a45ce065291ea053438ca523d84a756194a4776b467032948e81a9ae0652918a353630ca5237803688e94a46c034672d2948de029a1ca52918c0d75c14a5231ab0f58294a460635b9452948f3a01a23a5291e14170274ab23c2b14a1294e474606b7052948f0a1b811a5591ea04a5a14a72316ec0686b4a474101eb1d2948c5c431a9ad291e14162c35a523a330f58294a46352c072d2948f2203a2c18d65291b440d6e0298ca523,0xe16862c25a523a1d0f180d4a477014d7032948c5225d5865291d1a8c3435a5231750c6a4b4a4785058b0d6948e8b83d6065291ec2b35c14a52318cb9ea194a462dd7018c6948c53707a0a5291d1ab0ee10a523148b9ba214a4798b40b192948c3b46858352918bab01ca4a523d40a6b4214e46291aaac429c8c3b70163252918b70d2905a523c2d6057094a4740ced7012948c513555825391dd850c42ea523a0d0358d94a47a87411632948c5d4b02565291d1ab1ac0ca523,0x229c1cd452948e87081a9ad291d05873514a523a0e0c4ae94a478521866d8948da205bae0342d29194450680f58ca523888171a18d4b4a4791185a0b1616948ca228d587ac05291e846a04a6b40a7233081489aaac14e4741a03d5c2948f0b416298d291d1ab0f510a523d4094d6114e4741a03d1d2948c5c68631ad291d1ab0f414a523d4094d4194e462913554329c8c6a2b15c25291ea2861ca4a523d4096b4094e46291739432948c3a2c18b35291e02d62985a523,
0x8768b3105a52317560334c4a462bb808696948f502bac8312918d60c2e64a5230ee1a56094a4635c189592948f5d58a5831291d068cc4aca52314dc26a194a4629b031ab2948e83589a865291d00eb442da523a70a3175c4a474086d18b6948eed68c5871291d03534b0e2523601d6886b4a46c03462ed8948c606bac8b1291835873514a5230c636c22b4a461d1314456ac8c3a22381ad591d181ad9162523c18ca106b56474318d8456948f500d6c8b1291d04661cb4a523,0x1888a0dc189594a47911a806bac88948c5370730a5291d06b0e614a523a0dc188e94a47a806bac18948eb16018d2d291ea28619a62523c1d801d4b4a47a806d6438948c6370730a5291d0ec20635a523a0d61cc294a4770159ac18948e8d6018d2d291d0ec03525a523a1d0f520c4a462bb808696948f500bac8b1291d1610352da523a2b0e6a094a4745c189592948f614bac8b1291d068cc3b0a52314dc1ea214a4741ac3d442948e837062b85291e16e02c25a523,0x1a0674b80d4a47a806885ba948e903511975291d00ea232ea523a0118b95d4a47a81482e3a948e810d19975291d028c5c2ea523a06a4b81d4a478815b064a94af102b621952958c0d6c432a52b605c446654a56c11660cca94ac31a966095295e01b07432a52b0c5c4c6254a562dd80d19a948c337016335291ea0861d86a523a31606acd4a4743840d59a948e838312975291e14861996a523888a0d1987294a46d1029b839a82948f22287610352d291c44506b0e6a0a523,0xd14665c06a523d4094b40d4e4798a22219aac8c6a2365035591ea18a8186a723c28b9380d4e462b0f0329a948e8c252d035391ea046ca06ab230e83940cd564785072819aac8f0a2e4c135391d025c9906a723143d0334d4a4740cec641a948ee11dcc835291e740a2166a523bb01442cd4a4785172109a9c8f0a18c6335291d1856cc06a523a18d6160d4a47a815b301a948eb03510b35291e1456e026a523145cdc20d4a4630ce1099aac8e863544435391dc33b1906a523,0xec2b39d06a523181aeb80d4a461dc34ac1a948f606b72835291bc04a0e66a523db0b418cd4a47b0af3a41a948c619e760352918625b8b06a5230366e520d4a46c5830359a948d813605d35291e01dc2b26a523023b9d20d4a460676c641a948c095b3a8352918da8adc06a523c0d15b80d4a463510b650aac8c6a2323235591e148b9306a723a3035b3054a47850dc211aac8e8631b0b15291da062d982a5231b51110cd56463511b281aac8f0ac564435291d0c4b8b06a523,0xd035a0b85a523025d7320b4a4604d6e2c16948de00da2175291b206b4466a523601d688cd4a46f014d05ca948c606bacc152918631b6162a52303175ca454a46c03ad10ba948d8068c5d952918c0d75912a52306b0e6a0d4a4618c6d843a948f0a0ea2335291814e72866a523c2e0e870d4a479d384ac1a948c3075b1835291818bae506a52363098174d4a4780968399a948f0a1d05c352918a33acc06a5230c4b4e60d4a4603959d41a948f1023cc535291ed4e62c06a523,0xddad18b11a523a06a696234a4785a5eb016948f5a709582d291e1417a885a523ba91a560b4a478086eac16948c614bd282d291e16cd4b05a523144ba960b4a47a81682e16948f612ea582d291eba8a5c05a523146b6160b4a47a806d05c6948e9035a198d291d00eb4331a523d71a0e6234a4740b41ccc6948c51a9a588d291ea05a2165a523c6e14466b4a4740d688c96948e806d1998d291d02ea5c05a523145d6160b4a4740d688596948e81ad1192d29181abd6105a523,0x8a44b73052723a350c4c6b4a4741b8098d6948f51431a92d2918b60631a5a523a2b13520b4a463197634349c8ee0e81a98d291d03563531a523d450c584b4a462ea2e3016948c5d580652d2918a46b4b1127230edc042cd4a47a8a189496948e8a3310d2d291d140c6c65a523a35601b0b4a46289ad2c149c8f500da216d291d206b4465a523a01d688cb4a47a814d05c6948e810da332d291d03534b81a523146a6c2c34a474035d18c6948e9c28c5d8d291e02974631a523,
0x8bb53740ca5231750a52194e478505d4232ac8e8133d48652918c316a50cab23c2eb5c2194a47ae16b8432948f0b40a5c65291dc35b190ca523d7514b8194a4630d6c2c32948eec286252d291ea450c4a5a523d45218b0b4a4629b84d486948f50686352d291dc282c585a523a0d626a434a4629135a5849c8e8ce806e2d291d1a860ca5a523d43a01b0b4a47a8a183296948c62318e869591e15d00dc5a523a350c194b4a4785740a616948ee1431612d291d0e8d4c05a523,0xda0675980a523148d552c44e4746340d1d2948c3d46a60652918a6b034aca523d402eb40c5646291aaa4389c8c3a681a3a52918ba8d4c0ca52314d0c69594a47a814d68189c8c523555831391e62816174a5231b502c2e94a4785c0332b2948c5b8085d65291ec0bace16252318bca962c56461db80b0b2948c3b70163252918d60c2e2ca523c2d6052e14a4635c1894b2948e819da5c052918a26aa960a723a2e2069594a461dc343432948c3b8813565291d033b4b10a523,0xd17072e05a523a2e0c1ae14a47b0a5d644a948eec2861d31291ea450c3a62523d4521870d4a4629b83d488948e87487ac05291d06e0c52e2523148b9b3444a4740d70d598948eb17019d312918aee033a62523148b99a1c4a4759140d598948e837019d31291d0e8d4b06252315dc0174c4a462915e7418948e8d430f1b1291d06861e362523a290f58194a4745c18a598948c3373a70b1291e62d02c2ca5231b5a058594a4785b80b192948c5d580cca5291e1686298ca523,0x8b8d0c6a5a523c2d058b0b4a4746ac3d602948f502535a053918a44d5560a723170b86b0b4a462eb80d296948ee00bae0a52918c46ae50ca5230e8b063594a4635b80a632948f016b15985291d0ec03564a523b850c1b194a476819d6602948c5225d4b0d291d0750358ca523a1d0ce8294a462eb8032b2948f500bae0352918646ba50ca523b85c0394b4a4629b807296948e8d581ab25291d17101d85a523a2e0c4a594a47b0a5d660a948c632e78d0d291d17101d31a523,0x1c88d452187614a47111463581ab2948f222876103565291c44506e0c4a5a523a88b40c5d6604a466102913554b09c8e834661ca52918a6e0e6a0a523a1d840d4b4a4741ac39a82948e837062565291da062eb2225230cdb80b0b4a4740a43d632948e8c6b0352d291d0e90f580a523c2d218b194a476818bae02948c5226aa90d3918b85831aca5231adc053194a4635158a5c2948f51430cca5291d1ae00d8ca523b40c6b3034a46291738686948c5bae0342d291d0680f58ca523,0x5a205bae03465291b44066dc058ca523]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf10 : Safe 1 [3968,2144,2072,1104,1060,584,546,321] :=
  runRoot_sound 1 (pr := [0x20000110040000880200004401080011004400088020000000110040000088020000088020040000022000001000002200800000880200000440100000220080000011004400000120000008000088020000440100040000012000000b3340008000002400000166680000880200080000024000001666b33599a,0x200004401]) (cr := [0xdc1d9a90627131adc2884c4e27b5b4330189c4c6635a6031389dcf514c062713175a1980c4e27a814d0e189c4f502ca19313898a2e941662713d75a1c20c4e2605ba52c189c4c5a34ac8313898b4d19c0627131ab06832c4e2631a2c0cd89c4c5d8d021b13898a352e0362713035a6322c4e26291ac64589c4c5c282e1b13898a750e1162713c1d20532c4e2788a20acd89c4c6c45161b1389eb48ccc162713c0d103a6c4e274606074d89c4c6a052e1b13899d48cec162713,0x8cf0a6c062713b83a40b0c4e276ec4570189c4ed0f022531389d0ee044a62713a3502b84c4e274ea46b0389c4edc0505c31389dbb500c662713da8b2b20c4e2768c2074989c4ee775060313898cf0b4c06271306da3380c4e2770a40ae189c4e838516171389dc2881d262713a2e10334c4e274603386989c4c6a312e0b1389dd483ac0e2713b41d4070c4e27a87a9b0189c4ed1a822331389dc050ec262713dad34380c4e262ec2970189c4f6b4d0e031389e15d141862713,0x22d1a564429c4c5a68ce085389a645c1d205322713508b88a20acc4e2699146c4516189c4d522eb48ccc11389a845c0d103a62713508b4606074c4e26b1146a052e189c4d5205d8525c11389a2453a919d822713a36228a644e2775a4664489c4ed181819b1389d1a814b3227131761496244e274ea4674489c4ee22882971389dd6919c062713b81a2066c4e2746a0530b89c4c5d8526071389d3a919c162713b88a056644e2746c40b0d89c4ee0680e991389da3021d322713,0x8b45d3110a7131a8b4384c4e27ab174c4429c4c6b4d0e031389cd4034394a713c2b12c0694e262d1a684529c4c6a290e1b1389eac693114a713b40d1e2294e274538394429c4e6a0521ca5389eb40b0330a713168ba62214e278514b10d89c4c5b818c585389d1a50e910a713b85044ad94a4770a1894b2948f5c2bb0865291dd661590ca523b76a017194a4780c6d7032948c5a6e0e065291ea0534390a713d40b286614e2628ba505c29c4f5d6870885389816e94b10a713,0x8d45a442e271316e0641594e272817406b29c4f502997065389c169a340ca713c2b16c0614e262d17684429c4f0b818c585389eac5d3110a713b40b9e2214e2735029a2329c4c6a2d22171389e170320aca713b40ba62194e274587094329c4e6a05a1c253898d4596604a713c2e1231494e27ae16478129c4f502caf025389c16d19c04a713828ba83194e278516580b29c4f0a34845653898a2e901aca713145d283194e262d388b0389c4e5a0621ca53898d40b2b30a713,0x36e01886b2948ed18312965291dc0098baca523b8034565c4a4635c09703a948e9b862e871291e15d14190a713b83b352214e2635b8510c29c4f6b68660853898cc6b4c10a713b9ea298214e262eb4330429c4d1226a0534385389a646158b2c04a7134c8168ba68414e26b10351690e189c4d1230b81918a5389a646ac5d2620a713508b40ba3c414e2689105a68ce029c4c5a2e9a0253898d45a43322713d58ba4c094e276817478129c4e0b4d19885389eb40b202ca713,0xea1890e06a713b70119c0d4e2636b0874189c4e6a0515c25389dd40823a4a713a28b23c094e276816478129c4c5c2c634253898b4e2250e2713c28c2c66c4e2635204acca9c4c6b8533031389d140ce5262713b4614bc0c4e262d67094189c4e6a01a1c35389e15896026a713168d3420d4e263514870ca9c4f563498835389da068f106a713a29c1ca0c4e2785185acc89c4f5a40819953898b48d3112a713d68043a644e274563434429c4e8c6874891389da30a216ca523,0x14c8a2b14c3844e26a1168c292f089c4d4235c0525e11389ac40da9843a227131ae14c2344e274503170d89c4e8ac5308d1389da30a4b1a2713d701496344e2636a610c589c4f5a4090175389d140c5d322713b46149c1c4e27ae02938389c4c6d4c22871389dd4300ca627131ae161c0c4e274562c38189c4ed1852f031389eb80a5e062713bae02c05c4e27ad00194b89c4e8ac533031389eb80a5e062713a0d384a1c4e27352050e1a9c4c5b8487035389e17091e06a713,
0x19461a98194e27ac03530329c4eea1882525389c140d6c64a7139461ab8094e27750c032c29c4c6b8587085389d158b0e10a713b4614bc214e27ae02978429c4eea0681d85389d146b8470a7131681a17614e276e1a970429c4f50352e085389d14610bb0a7138281a98e94e27851852e529c4e0ac6a60a5389dc4502b322713a362058654e277034074c89c4ed1810e9913898cf0a6c10a713588c28c2cacc4e26991852c4b01a9c4d3206b8530e11389b48d140c5ca62713,0x1b83a40b0c4e276ec4570189c4ed0f022531389d0ee044a62713a3502b84c4e274ea46b0389c4edc0505c31389dbb500c662713da8b2b20c4e2768c2074989c4ee775060313898cf0b4c06271306da3380c4e2770a40ae189c4e838516171389dc2881d262713a2e10334c4e274603386989c4c6a312e0b1389dd483ac0e27134c8ba86203294e26b1105035a6329c4d6230a30b4b85389a644158d6980a7135489461a97014e26a91ac0352e029c4eea1880d85389dd701418ca713,0xe1452c432a71316e06314c4e2633970a4189c4ee0e902991389dc45105662713a36228b0c4e2775a4666089c4ee06881d31389da30303a62713a3502970c4e262ec292e089c4e9d48cec11389e075128662713d4eb4380c4e27a9d44ac189c4f53a8ae0313898c70b2b06271314eb4380c4e277114414b89c4eeb48ce031389dc0d103362713a3502985c4e262ec2930389c4e9d48ce0b1389ea1eb4c062713b46a018cc4e26057ad30189c4f57a8a60313898cf0a6c062713,0xda05d310ca713a2c384a194e270563506529c4e0a34a0ba5389e158d4894a713b70d232294e262e1a306529c4c6b690e031389e14612d662713d6902c0cc4e274523580b89c4f5a0421d31389dd41160662713a291ac6444e27ad0302e989c4e8c650e911389d14610ba6271316e131a0c4e262d8062e989c4e8ac4c6831389eb60183362713bae02034c4e2745c3414989c4c5b01631b1389d158d0d062713a25c0ba0c4e27ad0210f189c4f5a05819313898b45d31062713,0xeb80a4e0e2713a35303a0c4e2775c0580b89c4f5a0032971389d158a66062713d7014bc0c4e2741a7094389c4e0a06a5c35389d140d0ba62713828d2b20d4e27a81a4641a9c4ed0340cc353898b4e2250e27139a814d0e14e278562cb0129c4c5a2e9a1053898d45a43862713c2e0646294e27ab17498829c4ed02e8f105389c169a3380a713a28c640e94e27451a0ccd89c4edc31918a5389da0633314a71382d3466214e2735029a2329c4c6a2d22171389e170320aca713,0xeb00d4981a713c25a687014e27750c406529c4e0a06b4c65389e14616970a71382b1ad3014e2728c352e029c4f5806a5c05389e14612c66a7131a902cacc4e270503536329c4f0b05ac425389cd40a0b86a7139461a97014e2634b4d0e029c4e8a30d9d31389cd40d4466a7139461ab80d4e278518595989c4f0a58960353898d70a61c22713a2818b94c4e274562987089c4ed18525e11389eb80a4bc227131b53087444e27ad20480ba9c4f5a0422971389da30a4e0e2713,0x2b1185184b2b29c4d3230a58b2c05389ac44140d4d31a713588c2c1696214e26b118518534b89c4d3220ac6a6981389ac44170b4170a7135489461a92e04e26a91ac03525c09c4d6230969a1981389eb4816405a7131ac16910b4e2775c0520c69c4e6a0514c2d389ca30d4981a713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf11 : Safe 1 [3968,2144,2072,1104,1060,584,546,304] :=
  runRoot_sound 1 (pr := [0x1000000022004401110022008880110044400880222004401110022008400000220000011000000800400000120000009000000400100000048000002400000100040000012000000900000040010000004800000240000016668002000000900000048000002ccd000400000120000009000000599a]) (cr := [0xdc2881d44c713170b2b4098e277537088171c4f0b42a1c26389dc2c5a905c713186aab8098e2776a1570131c4c0b6519a26389dd44d4a05c713c350a830b8e262ea1510971c4c05aea602e389d5a8d6105c71316e14188b8e2630b3528171c4c6a0d40cae3898c4588336c71303531322d8e2628d6264531c4c61902e1b63898c2e25c16c713170b0b4298e262ea8384531c4f054505ca6389838542c35c713c10b438698e262e11066d31c4f0228ae2a63898d4405ab4c713,0xd070a8531c713b821686618e27461416ac31c4c6a3146076389dc08a2b50c713ba9a0e4238e2741c10b0d71c4ee1420e986389d170419b0c7131b0a8d80b8e2770a0175431c4c5c2d2d086389dc151418cc713b821688598e2745c2206b31c4e8c2831566389dc08a2c4cc713170b294198e277534188671c4f0b42a442e389816c5a905c713d750a884b8e2780d6988171c4f5d452222e3898b44c6a05c713b82a287098e27a8d4ab0171c4c5545ce0263898d4629c06c713,0x22d13568131c4c0d6845ca63898a7508474c713035b132298e2605d6260d31c4c6b46650a638981ad81954c71314e10b42d8e2635a8330531c4ee02a05ca6389dda840c74c713b808833698e274611074d31c4ee020acaa6389e18405ab4c713288b82a282e18e2699141c2a16171c4e222e085a1c26389a84517088334c7135481a8c517058e2709170228ae231c4cc205c2ca5a06389d170883a4c713a30a0b9518e263518a2c4b1c4c5c2ca5846389dd4d07409c713,0xda308852cc713dad4298198e276e020a5331c4c6b44a5066389836ea220cc713c2d0a91198e2605b16a4331c4f5d42a2166389e035a620cc713d751488998e262d131a8331c4eea2841c26389dbb508464c71317215cc098e2635c2274131c4eea0419a263898d6895a04c713b9db844098e262e79634531c4c5382a23a63898d4455e14c713c2894b4298e2630b29cc531c4c6ba52d0a6389ea0554384c7131750a88c98e2606d5570131c4c6c2aae0263898d68a1c44c713,0x23108572d31c4d522dc0540b86389aa45bb50818cc713508da8b156418e26a1168c220e931c4d4206b8445d06389d845b8082b28c713d081ad1296818e276ed4205c31c4ed184419a63898b90b9910c7131ae1116298e2635a252c231c4c1b750e046389ed458ab04c7131721738098e2635c2234331c4edc0415a26389836ea1a10c713b80b414e18e27b515564431c4ed1820e986389e145a5a10c713b7002b2a18e2635a2968431c4edc0540c66389ed458a90cc713,0x8a70b2a05c713dad34440b8e2785742a2131c4f6b550e0263898cc6aac04c71302eb286898e2773a26a8131c4c5d550e026389ea052a885c713d755438098e2605ba2ac131c4c6b48a222e38987859aa04c71316954680b8e263560d42531c4c0d8a0e5a6389815ea5414c713158d4a8298e262e15070d31c4c6acd022a63898a70b0a15c713171a838298e2783a4216531c4eec50ae0a6389d0f0284b4c7130ee0509698e263508570d31c4f0645162a638983a880ab5c713,0x8a70b2909c713a753468138e276ec50b0331c4ed0f028586389d1a842c2cc713b83228aa18e274ea68c8471c4ed0f042526389d0ee084a4c713b832058a98e2629c2d28471c4edc0540c2e389ed458a905c713b46110a4b8e27b5a8530171c4edc0414a2e3898d6894a05c71306dd4440b8e2770a4216331c4ed18142566389d170284acc713a28c2c4598e2770228b1331c4c5c2ca502e389d34d1a219c713b41d4210b8e277016888971c4edc8e1282e389da3504445c713,0x203d5530531c4c642d2e0a6389e0c5a4454c713190b4b8298e263163210db1c4c6a85063a6389815ea8c14c713158d518298e2605c2971531c4c5c852e0a638982f042c36c713c151418e98e2743c1032d31c4c3b82065a6389d1a805c54c71319500b9698e269917074842c31c4d622dd8a15c06389a645a1e05094c7134c8a1dc0a1298e26b1146a10ae131c4e322e0c8a2c463899840a70b2941c713848a753468838e276ec50ac431c4e877028586389d1a842b30c713,
0x815eaac04c713d5ea158098e2768d4031331c4f6aa8a6066389e150a0c74c71302bca98298e2783c1032d31c4c5c852e0a6389e158a4454c71317214b8298e27a8d5530331c4c0baaa6066389eba854c0cc713190b8d8198e2768c0531331c4c5c2dc5066389ea1eaac04c713b82a288c98e262e42d70131c4ed1a80e226389ed5515c04c713d43ca98298e27a840531d31c4f5782a60a6389d19005cb4c713d4300d8a98e274640172d31c4f0782065a6389e085a0c74c713,0x231a2c40d71c4c0d8a0e5a638981ad31314c7130362839698e2606b4c0d531c4c6b4a0e0a6389e22888535c713bb142b8298e2781a220cdb1c4c6a10a61ae389d18882955c7133a943382d8e26991a87aaa6031c4f222e0a8a0c66389a64015eaa980c7134c8d5ea153018e279102e42d2e031c4e522d1a805c46389e446d5514b80c713b82a282e18e27abd42a4431c4c5c85a5886389ed5514b10c713d43d552218e26057aaa4431c4c5c85a6066389da3500b50c713,0xd3a94340ec713da8b156098e262e42e70131c4f0a344682e389db8082b44c71306d54680b8e2741a2218bb1c4ee14441936389dd7219906c713170b2940b8e2770a202d1b1c4eea503a076389e1aea5505c713c2d0a884b8e262e446b0171c4c5d852a02e389ec2d32845c713dad2a880b8e2770762d4131c4f6b550e026389dcf50ac04c71302eb286898e262eaa870131c4f502c5412e389ebaaa0c05c713d46b1520b8e262d1a2a4171c4f0b44a0a2e3898b76a0a05c713,0x235a0c2c551c4c53aa0e0a63898d48985354713a754338298e27460620cdb1c4c6a30a59aa389e02980bb547133a9a3382a8e26a117114442971c4d622dd8a15c06389a845c0d11066c713588a3508530b8e26a902ec2946071c4ec22d1888294e389a2453a943382c713b762856218e2746a10a4c71c4c5d852888e389d3a943312c713b88a10a638e27703420ccb1c4c5d854602e389da3102951c713b7628580b8e2768d8142971c4e8d421612e389da3110545c713,0xe14594b0547131ad12960a8e27b5b4170151c4e8b8441d26389d18505ca54713c06b2960a8e26350652c551c4eea683a06a389dc05c68654713b80b4384a8e2635a45cc151c4f0a2e3582a3898d6832b054713dad34380a8e262e166a0951c4f6b45c582a3898ac59a9054713a18b3520a8e2773a26a4151c4c5d6e0582a389e1a88a864c713d755438098e2636162ac131c4c642cd58263898b72a1c04c713148d620e98e263119072d31c4c5235898a63898c4641cb4c713,0x38142d0e1b1c4e8c0c41d36389e0c8a298ac7130751016ad8e2799146a44c2951c4d522d3aa19c06389a845a3031066c713d08a351852ca8e2663185171a5851c4f4206b4194b0a389c2453a9a33814713b4ea866218e2746a30a4b51c4f0a2e3486a389d3a9a33114713a35230a628e2768c0a0ccb1c4f0a2ea582a3898d6834b114713a0d18578a8e2743a44c2951c4e8d461592a3898d683290d4713a7534681a8e277016505951c4ee02ca192a3898d68b99054713,0x8d6885a06c7131ad41980d8e263506a0e1b1c4c53a8421763898155d9c06c713146b1320d8e262ea0b881b1c4c506ece0363898b8585a06c71317541c20d8e2785742061b1c4f60ec588363898d6e08426c713dad41980d8e26331aa301b1c4c0bac0ca36389eae898a06c71317541980d8e27a814a0e1b1c4f502c419363898a2e88166c713d7541c20d8e2605ba22c1b1c4c6b480e236389878598a06c71316943380d8e2783a4214cb1c4f114442b363898d88a8586c713,0x8b72a210cc713d460853298e2786110a5d31c4f51a2a58a63898d8455914c713d408296a98e261e13528531c4c6ac1a81963898c68b1066c71317634210d8e2635a11621b1c4c0d69899163898a46b1322c713170a8170d8e2630b712e0b1c4c538585a163898a7541c22c71318d1506658e2635428319b1c4c0af5460363898ac6a8c06c71302e14b88d8e2629c29684b1c4c0d6845c363898a7508466c713da8b1320d8e2605d62609b1c4c6b466503638981ad81946c713,
0xe14d0a88cc713dad5418198e26311aab0331c4c0baca0a66389dc689aa0cc71314dd444198e2785a1506331c4ee162d48663898c3554c0cc713bb50a98198e2635a2831331c4eea26a5066389ea052a870c713d40b150c98e2628ba2a0b31c4c0b7454b063898b468ab20c7131ad2287118e261e166a5031c4c5d4854386389ebaaa0b10c7131b03556218e261e166a4231c4c5b9505886389ea052a88cc713d755442198e2606c6ab0331c4c6b48a22663898a869a90cc713,0xe14535a10c713b81a03aa18e2635a0d68431c4f0a50a1ca6389e15034474c713d4ad438298e262e40d70531c4c0b81ae2a63898b9035c14c713d4ea1c4298e2785a0aa2331c4f51a9560663898b88d620cc713c06a6c4198e27aea4511331c4c5a0cd5066389dd4dc220cc713c2ba150618e2770762d4831c4c6b70544263898cc6aa980c713b9ea153018e2605d650ca31c4ee744d4a06389dc0d8b50cc713dad5418198e2771d42b0331c4c0baca0a663898baaa0c0cc713,0x8d6894b40c71300ed556218e262e42978431c4c6b8446866389da40c2b50c71306dd434218e277054505c31c4e838542c2e389dc10b4384c713a2e1106698e263518a2e0b1c4ee04515c463898b8594b40c713ba9c107618e274614172a31c4c6a31458963898b8594b08c713ba9a0e8138e27683a841c31c4f50f52ac06389da350508cc713b80b438898e2629545ce031c4c5d8529c06389da3504388c71314e1656818e2773a6e11031c4f507555886389dc0534270c713,0xd1a842985c71317614a3038e277064514a91c4e9d4d19a12389dc45085664713a36210b0d8e27703420e991c4ed18141d323898cf0a8d80c713b832053158e2629c2d2d091c4ee0e908586389dbb142b80c713b43c0a1298e2743b8142531c4e8d4215c26389dc1914588c71314e1652838e274ea68d1071c4ed1b041d86389d0e9182b0c713b832058a98e2629c2d28471c4edc0540b86389dbb50818cc713da8b156418e2768c220e931c4c6b8445d06389db8082b28c713,0x5322e0e908532389a845c45110acc7134c8a3622a1618e2711170285a1c31c4d422d181883a6389aa40bb0a517047138c8b83228a628e2661029c2ca5a11c4e8d88a8532389dbb142b224713b460620cd8e2746a10a5991c4c5d8528b123898a70b29614713a753467028e277114442971c4edd8a15c06389dc0a168664713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf12 : Safe 1 [3968,2144,2072,1104,1060,584,546,289] :=
  runRoot_sound 1 (pr := [0x2000044010000220084000880220004401000800000440000022000001100000088000004000008802000002200800001100400000880208000002400000120000009000000480000020000220080001100400800000240000012000000900000048000002ccd00100000048000002400000120000009000000599a,0x100002200800004401]) (cr := [0xd1acc0344c71317282d2198e27459a868131c4f0d6c55826389d184b4264c713a06b156098e2745d00ad131c4f0b44ad0263898d65c1a04c713c2e9552198e2785c22a0b31c4e81ac46866389e1459484cc71316e1294198e2744b81a8331c4f0d6c298a63898a3695314c7131709aa2298e262eb0168531c4c5c26a58a63898b9415914c7131743834298e2786b4aac431c4e8d6841986389d17508170c71316a1732218e2746b802d431c4c5c85ac8863898d4ea1a10c713,0x22bc2d28431c4e8d6865086389a2461ad85560c713548a35b020c98e26a9145d2840b31c4ea205aa0b9906389944502ad2960c713348a359802d18e279102e505ac831c4e9206b0ea1a06389d174a1064c71316a82e6098e262e505ac131c4c6b0ea1846389d1ad8102cc71316a82e2198e2740ab4a4331c4e8d6600a663898d61d420cc713c055686618e278614d09c31c4e8156a5886389e03522b50c713c3216b2218e2786b6154331c4c5aa0af026389d02ad2b04c713,0xeb62c1d04c713d6bc22a098e27459a80d131c4c5c6895066389d135a1a04c713c2c7952298e2740da508d31c4e8c44ad0a6389d16601954c713a311035698e2744d4328531c4f0b3555826389eb858ab04c713d6e113a098e2745940cd131c4c5d44ad026389d12d19a04c713c2c7aa2298e27ae0ec44531c4c5128d91a63898ba50ca14c713144c2b2a98e262e34468531c4c5980655a6389e15eaa910c713143d552218e274517608c31c4f5ab066886389d17501950c713,0x22dd4029c31c4eec15a5886389ea1d00d50c713175c0b4218e26991858f554831c4d3235c1d8a906389c645160bb044c713888d6c5833418e26991ad78446831c4e5228b3501946389e240b8d12b40c713988a26b432818e2786a2ca0a31c4c5d28ac846389d188b2b08c713171a256118e2744d6864231c4f5c1d8a826389eb62c1d04c713a2cd406898e2744d6868131c4f5c1d54886389e02eb4230c713d6bc11a218e2780ba865431c4c5c68ad086389e163d5504c713,0x1a068686a98e2635b8128391c4e8d2a14866389e1aab4b06471316ea014cc8e27ae0ad64191c4f0ae814a32389d0f0a6a0647131ada4340c8e26991ae0ec46831c4f5205d6c00a66389c445da056960c7134c8d6bd023418e275902dce0a4231c4f3206aec06a063898c255690cc713bb40ad2198e2630968c5331c4f5c1d8a8263898bad80264c71316cd430898e2635760a8131c4f5c1d468863898a2e14a70c713d6bc11a218e262dcc521431c4c6ae8350863898c2ab4b10c713,0xd031b064cc713a31a8322c8e2780aee40d91c4f016a2c1b2389d0323682e4713a06360a998e263574128591c4e8c6a14872389e02dc852e4713146b152198e274046ea0b91c4e81ac06a663898d6826a0e4713a3541d20c8e27a8ca8a1991c4c51ac28b163898a2e3150cc713146b4868c8e2740d4c55831c4e81a1a2b463898bae04b424713a34a83a418e27a8b06419b1c4f5185219523898bae04b0a471318cab060d8e2630ba858b91c4c51aa34172389d0353150cc713,0xd18ca8322c713145d622c18e2780b6644331c4e811dc8d063898a35c53064713a06708a558e263576035031c4e8b9e855063898a29ba260c713145b8c4198e2628ba50d131c4c51b1a1a86389ea2e06068c7131b5b016818e262cd4d0d031c4f5c0ab5886389e02e06a70c713c0522e6a18e2785741a8431c4f015dc85323898a33b1520c713146ba2a098e2628ba90d191c4e8191b5832389d031b0668c7131aba09a848e274635074891c4c518d8a8663898a2ea422e4713,0x299170cec08531c4d320519d851a2389aa40a2dc6221c713b88145d290d18e26891403a98ab11c4d52051ae31306389ac4602dca960c713cc8a0670d14a8e27a9036b6025a11c4d6228c6541d223898a33b0a22c713145d2908b8e27403a98a871c4f016e5482e389d033868a8c713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf13 : Safe 1 [3968,2144,2072,1104,1060,584,546,276] :=
  runRoot_sound 1 (pr := [0x201100220080900110040100000088000004400000220000011000000880000040100000048000002400000120000009000000480000020040000012000000900000048000002400000120000008004008802000801100400400880210000004800000240000012000000900000048000002]) (cr := [0x1888d7056c6418e279114642d2e031c4f2236aa8acc06389c64615d10528c713c88c321697018e27ae0ad8c131c4e8c85a6066389ed5515c04c713c2ba20a898e262eb6108331c4f5085063a6389eb82b1914c713a3214b8298e27b040332d31c4f50c4a0aa6389e190a5c14c713c3556c6098e2785540b1931c4e8c85ae0263898b7510344c713c3216b8098e262eb6068131c4f0d55858a6389e15014c74c71317200b9698e27b542b30531c4f0ac414aa6389eb9005cb4c713,0x1a1dc158098e2740d0c0d5a5c4c6ba88502e389cb46085859713d68d14c0b2e2768c20ca165c4c6a2cb302cb89e16896205971382dd4440b2e27a8b0280e75c4f514143466b89d1702ac0cc713a04360c9d2e2636a0c28571c4e8856128acb898a3581439d713d4508584b8e2740c2995171c4c6b703102e389e16957405c713983a15109ae2628561c0d71c4c077458426b89d031b0352971317606142b8e27452b094465c4e2230d55b0b06389e4461550298cc713,0x3a8c2c0c951c4e0d81a98b0b898bae0630547131ad2a86342e27a8a3281c35c4c51ac219aa389cbb10b3161713c0d195621ae262ec0c2c551c4e0a55198b0b89aa46a3581405d713588d45081b0b8e26a91a8d4141c35c4d32287702ac06389e2450343606a97139481adc0c2838e268914585612865c4f51420698e389d1ae1150597131adc0c2138e274585610565c4f5142061ae389ea350508cd713a1dc0a8298e2740d0d813a5c4e8b0ac288cb89ea3508384d713,0x1508985c22a19ae27311a8c2c21951c4d1220d81aab10b89a84606e11560d713948175c0c2c28e2689105a5519885c4f51858416a389c1b03550e1713c0dc22a19ae2705a5518385c4e617054386b89c1b02ab161713c0dc15621ae262eb842c151c4f01ad8316a389e06e11314d713175c0c21a8e2705a5518385c4e514642b30b89c1b0aab061713c2d19074c2e2785a258c145c4e0b5519830b89cd710ab161713c2e115609ae262dc0c38351c4e0a55198b0b898c2e11570d713,0xdd710ac0cc713a00a66a998e2635c0ca8331c4c5a5616066389cc1d0a830d713181b158c1ae2780ba2b0135c4ed78846513389806e8ab10d713a06360ad42e262ec0c2d0b1c4c606c56066b898a15c442ec713b76216a1c2e2601ba2a2335c4e818d82a70b898d4a9850e1713981a15119ae2628ca1a0bb1c4c037458466b89d031b035617131ae06141d8e27452b094385c4e6142a0c66b898c2c5610cd713b7108ca1cce2605d1522335c4e81ac07270b898d8186a0ec713,0x81ae8ab109713185d250d12e2785a258d025c4c61605352eb898a2e8a160d713d450503a3ae278606aa6071c4e8b8146c0e389d026b01c9971316e061c838e278606aa4471c4e8b845a82cb898b7030e09c713169588a238e2628d60519d5c4c51ac2a306b898a2e0568cc713146b606898e2746c0d4e031c4e8181b2b463898bae06340c7131ad2a87018e2628d628c1d5c4c51705a336389c1b029d10d713a060656a98e2743c0ca8531c4c61605297ab898a2e2a50cc713,0x8a3585421d713146b6108b8e27a8d4140c75c4e8d81a8c0e389d0ee05182c713a0686c1532e2705a551a065c4c60ec54c06b898a2e0b18cc713d46a102e1ae2745c0a8e885c4e877046c06389d0343056a9713175c216818e27a8d6050175c4f514206c2e389ea3505070d713a1dc0ab018e2740d0d81aa5c4c6b7030a0e389d161584a19713146a14b8b8e2746b82b0171c4e80e6832a4b898d7510a05c713805d550e12e2630ba2b0325c4e81ac52b04b89d1b0a8b80c713,0x552351ac0a066b89aa40a358542c5713548145c0ac638e26a91a8d4140b95c4d5228d81a8b82389a6450ee051b04713c48a0686c15a2e272902eb8185a11c4c51708b464b898a35b08654713a3606a2c48e2746b844e825c4c5d7030b0a389c169546621713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf14 : Safe 1 [3968,2144,2072,1104,1060,584,546,274] :=
  runRoot_sound 1 (pr := [0x42000001100000088000004400000220000011000000880000041001100420000009000000480000024000001200000090000004800000204004401080000024000001200000090000004800000240000012000000800400880200080110048008802200000090000004800000240000012000000900000048000002,0x804008802220044010800880224004401]) (cr := [0x340c758d1b1c4c6ae831036389dda942505c7134c8985a150632e2699030b62b0865c4d3230174508acb89a645bb108ca1c7134c8035d11a232e2799140d6406a65c4f3206b4186a0e3898c2d8ac059713b76211a238e2606ba222565c4e81ac80aacb898b4ac4511c713185aac2232e2780b9422c65c4f600aa70ae38981ae468919713a06b062a32e2635a21a8171c4e51a840cacb898c2d8a9119713b76214a0b8e2740dacad131c4c6b419502e3898b4ac2505c713,0x2a9028b5630171c4d123006e8a0acb89a24018dd15119713c48a063641532e2799035741850b1c4d122834ac250e3898a2eb8c29c713941a321632e274434654465c4c6ae830856389d06958415c713145ab10638e260637442565c4e818d902acb89d06958511c713c01b941632e2606372a2465c4e818d82a8cb898d5d10a06c713985a1510b2e2780ba282965c4c0d745442cb89d0359054597131ad06141d8e27412b094571c4e518d084acb898a2d5a025c713,0x1b88145d6108b8e269916860e5a831c4d1200a6e8a88cb89e245031b20c99713588a352a07418e2628bac20a71c4ed0c1cb0a6389e10d195119713a352a06298e2630a6ab0465c4f60c1570a6389814dca8919713a06360ca32e2780b5420d71c4c0a6e884acb89d031b20599713a352a0a198e2630b62b0165c4ed00e5a866389816e8a8859713a06b20c8b2e27462a074531c4c614d8a88cb898a2eb0225c713b43072a318e2740c7595171c4c6d4a8282e389a244c29a15119713,0x814dd16119713a063641532e2635741850b1c4e834ac250e389e01dca0b09713029b961232e2740c6c15465c4c6ae885036389cc2d0a8709713185b158c12e2780ba28c525c4edd884650e389816e8ab109713a06b20cd12e2635a0c35071c4e518d08394b898c29b15621713c05ba2a0c2e2628bac0d131c4edcf10a506389d031d6568c7131aba0ca818e262d65612831c4c519d50894b898a35ca0329713b83054c298e2740c74ad531c4c5c708d0a6389a240c29b15819713,0x14c8c03ba28452e269916e78846511c4d1200a6e8ab10b89e245031b20cd1713cc81aba0c3508e27a894642985c4c51758432a389ca0d190761713b73c423058e274434659885c4c6ae830d0a3898da950862c713185362b032e2628bac21171c4edcf108d12389814dd15119713a063641932e2636a5422871c4c614d56310b89e02dcac061713c03b9422c2e27b060aa70b1c4c0a6e55890b89d031b066a17131aba21a818e2730ae854425c4c516ac602e389e01dd14149713,0x299130ae854185c4d120614d8ac60b89a64602dd15809713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf15 : Safe 1 [3968,2144,2072,1104,1060,584,546,273] :=
  runRoot_sound 1 (pr := [0x81100220084008802200440110000008800000440000022000001100000088000004400000220000010400440120022009000000480000024000001200000090000004800000240000012000000840088022004401]) (cr := [0x1985a1030bae2774b710a065c4e81303654cb898d2d2a8819713185762b012e26289705a325c4e0d7029d10b89d026163a897131abb04a812e2630d6c0a175c4e5170a222cb89cc2d08384d713a04c299532e2636b6031065c4f09695740cb89a240c35b1460d713448144b82d19ae26a1106b814e885c4e622813032b54b89e64615d065421713d44a320e1ae2706b814c585c4f0ae832850b898c35b140cd713835c0aa1c2e2740981953a5c4e813031ab4b89e14e1620e1713,0xac40c35b028cd7134c81467615282e26a90289702b465c4d520516c59c04b89ac44c2d08170d713548ba5b884e02e2731140981b2b45c4f5206d6c06340b89ac40d2d2a8701713141b845998e2730b42a1985c4c506e50386b89dd2dc426217131b5b018c22e2634b4aa1885c4c519d85414b898a2d8b3061713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf16 : Safe 1 [3968,2144,2072,1104,1060,584,546,262] :=
  runRoot_sound 1 (pr := [0x400008802100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0xa640c2bb15301713548144b82c632e26a91a8ba840b85c4d32250ee08194b89a64615e0543447134c8a23b823602e2799140ce182955c4f3206aec10d40b898c2bb15221713d45d420632e278578152831c4e88ee08c14b89d033860a8d713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf17 : Safe 1 [3968,2144,2072,1104,1060,584,546,261] :=
  runRoot_sound 1 (pr := [0x42000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0xa640a33b0a845713548145b162c18e26a91a8ba82818dc4d62251a842985b89aa45d2dc423037134c8a23b81460ae2799140ce1b0545c4d623096954380b89cc2d0a9063713d41a140e1ae2774b710888dc4e83ae11306b89e12d2a8621713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf18 : Safe 1 [3968,2144,2072,1104,1060,584,532] :=
  runRoot_sound 1 (pr := [0x400202448b001012245800809122c00202448b0010122458201224588000002ccd000402448b1000000599a00080489162000000b33599a2323228000066440308809122c440489162202448b01005501834014483423228000001100114000ccd6668000440045000224444800112222400088008a199accd22114889,0x9009122c20000009000000480000024000001111100c002448b0008809122c440489162202448b08809122c440489162202448b012012245809009122c0cc88066644030809122c4400000222000001340144888000004440000022200000134232284000002001009122c4000001000402448b10000004460289,0x2001012245800809122c402448b20122459009122c40000012000000900000048000002400000101009122c8048916402448b1000000480000024000001200000090000004202448b10122458044048916101224582402448b2012245840000022000001100000082012245880000024000001200000080402448b,0x880000044000002001224584048916202448b20122458400000220000011000000880000044000002200000110000008800000440000022000001101224580048916002448b02402448b09009122c202448b10122458809122c440000022200000120122459009122c200000110000008800000440000022000001,0x880000044000002200000110000008800000440000022000001]) (cr := [0x11610354eb464746202ae568c8c6c408d5ad1918b3005ab5a32330816e802a5b4646a102dd0055968c8d1206b880ab8d191b240d7102569a323648016374ac346462e815cc168c8c5cc68684d191d035a2169a323a06b44653464606af584268c8e81ad05c4d191812eb9909a323026b7161346463096a05d68c8c612d419ad19180b5a0b95a323026b416ab464616374ac568c8c5d0054bad1918ba00ab35a323a8663436b464636202ae568c8c6c4095aad191dd0819ab5a323,0xd035a5a11a323146aa9623464785d4d8c268c8f0b601594d1918b7102c69a32316c173213464746a40ae268c8c618d9584d1918da9aa315a3231b4b5662b464604d6ac4568c8c6a404ecad191ed05a5a15a323026aa962b46462dc728c568c8c612d419ad1918d28a8175a3231a901572b4647b036c68568c8c6c6a958ad19187462a076a323d4095066b46474086e09d68c8e81302d5ad191d181a9895a323b8636342b4647409a968568c8f500851ead191e1600ab35a323,0xd026a5a15a3231862a562b464785d4d50368c8c5b06ad02d191d1a90158da323a04d6b40b464630c6a8c568c8f0bad5182d1918b601aa65a323a3501570b464770d6c68168c8e812dcd02d1918c3552b05a323a34b5621b46474616a80b68c8c5c2d4446d191db88d2a0da323b6618d41b464744b9634368c8f0ba9a988d1918aee01531a3231ae2054e346462ea13a4468c8ee18dad08d1918c31aab11a323c1dd952234647a816a0cc68c8e81ad40b8d191eb70d5911a323,0x358c0295d28c8c5700d53a5191d1980ab94a323a360256a94647460c4a9d28c8c5d002d5ad191a24617535461a323508c2d802acb46478902d840d5368c8d1228d480ab8d191c245c31b6341a323308a04d69683464689030c6a95868c8c5b081ab4d1918b60d4b09a323b8636c6134647409ad2c268c8f0b600a96d1918b60d4a0da323a35202b1b464770c6d88368c8e8135a506d1918c31aa50da323d4095066b46474086e09d68c8e8c0d4c4ad191dc31b1a15a323,0x8d5c03274a323a35605711464745633b0228c8c51a5a584d191d6281a568a32316e0358d1464746a06ae228c8e8a18d6345191d035a5c09a323144ba9613464628d6a81b28c8c0b9dd10651918c35a838ca323186b606994646059b568328c8c05ae95865191b184a8176a32319c1502ed46463656e2c568c8f012d05aad191ecc5b1a14a3231967a3a2946461d1aa81d28c8c51ab710a5191d182ac895a323c28ae30a94647707ac68528c8e81a52d0ad1918a1e8c2b4a323,0xe145b184ca323146b604d9464780b33a8328c8c51aa8e865191d62e01474a323d450c2b194647a8a1895328c8e81a5ad02d191d158d2a0ca32314695560b4647457b294328c8e80ee54465191d035d284ca323b5e1a5419464633801ab3a8c8f07729a865191d62e01570a323a2e0c35614647a8a1875428c8e8b8315385191d158cea10a323146ad3a21464758c2a05ca8c8e8cc540b95191ea05a0b51a323a027462e5464740d6968468c8c51aaa588d191d62e02568a323,0x203d502ed88c8ee8ea0f0a51918af101576232315c0ae629464632c1895d28c8eecc28e8a51918ab300bb62323a330a3a29464689158b8052b28c8f1205ae01aa65191a2451ab01570a323648a35c04ad1464709145c1895328c8cc2281a5a5a0d1919840a34aa961a32316b806ad1464745c1895a28c8e81a5a584d191d158d1d08a323c2d40531b464785b00a5368c8ee0f5b1065191d034b4a0da323635166419464628d2aa4368c8c51ad71065191e145a988ca323,0x11b101571d464636204ad3a8c8ee840cd575191a840b5c0ae60a323588bae6147414646b1145cc28e828c8eec85ae0651918c16b606ca323bae0a3a1946478052e74328c8e8b828e865191d156034a5a3230eac04d4b4647ae5452c388c8e8ac2ce831191dd2d5880da323b8daa601b4647407ad41c28c8f5cea19885191d01574670a323a05a866e14647404edcc428c8c6b06173451918770d2b08a3231ae0c4ad14647aeac52c288c8c5d02b98651918b9858d0e2323,
0x8cb3021aea3231601a94dd46462e8c02aba8c8d838695075191877401566a32315c1ab40d4647854c0ae1a8c8f0b1815a35191dd9872a06a32317460354d464741634a83a8c8f31010ab95195dc1061d32a323a302c3565464746019a9ca8c8ee00b0ea95191d18162a72a323c040ab2e5465741633a84a8c8eb03112b55191e15c02b2aa32315e2058d546462b82e642a8c8e8cc815c55191dd988e90aa323a0b13541d46462e802a5ba8c8c5d0055975191d4331a1aea323,0x8b740152da32316e802acb464635c4055c68c8c6b8812b4d19180b1ba561a3231740ae60b46462e63434268c8e81a5419ad191dc81ba315a32318635072b464630c6c0d568c8c0d0dcd0ad19180b1d2b15a32363096a05d46478072d419a8c8c6c9db8b15191e023b416aa323c16adc34546461dd0054ba8c8f0ae00ab351918ae10354ea323c2a6052e54647858c0a5aa8c8e8c0b12a751918ba300b56a323c2b802a5d46462b835283a8c8f0a9814c75191e1630294ea323,0x876e02c6523231ac185c5a464785ac0a5c48c8c6b8312969191d033b4b812323144d552c34647581ad10b48c8c3b8598869191ea03b418d2323b8676c21a4647aeac530348c8c619db0869191876e02c65232316e1a521a464785ac0ae148c8e819dae0291918a26aab05a323a34b5e21a46474616b80b48c8c5c2d64469191db88d2b0d2323b6618d61a464744b9e34348c8c3b7014b89191ea2861d312323a28cc336246474501ea5c48c8e8a3314b891918a2e6cd112323,0xdd2d78809a323b8dae60134647581ad40b88c8f501da8331191d01eb502e2323d407682d446474055d18b88c8e819da5a111918a33aa9622323d4076a05c46462d63528388c8f501da0a71191ec13ba90e2323bb5b8141c464740ced28388c8c519d54871191d606b50662323af0b8354c4647a80ed0d188c8eed6e0d031191d033b5a06232314675560c4647857b2a4388c8c50ee54171191e035d484e2323d531ab22c46476bc31a8388c8e8772c6871191876e02c2d2323,0x9840a347552c232316b8352c2464775cc386848c8e8a58d1d09191e142b5c05a323146a6b88346478514d4c468c8f0a29b184d1918a353604da3236059b1a83464628d4a8e868c8eb1700a5651918b5c0354ca323a35602ae1464746b8095a28c8e8b8312a65191d034b4b41a3231469552c346462e0ed42328c8c3c35b0265191dc1eb620ca323c039754194646c6a2cc8328c8c60f552865191d19cb5621a323a3216b80b46462e42d64468c8c5d05b884d191d0e5cb1a1a323,0x1d457a94234647adc298c468c4c6c2ca588d189ea04a2971a313d4510566346277615d84268c8c5b05cc88d189ea0680bb1a313a2c17322346262dc252c468c4f0b4510b8d189d185a2331a313d457ac2234627a8bb52c468c4f5b853188d1898d85b0b11a31302ca740eb462605ba68c568c4f070580bb5189d106819b5a313c2dd2162b462785ba42c568c4c5b06318ad1898ba681915a3133080edd0054b4646a1185ae00ab28c8ca230b5302971191984616c6052d2323,0xea20a2c65a31316e1ab80b4627a8158aa168c8f502e15c2d189d18583385a313a2e1ac60b46262ea258c168c4f0b455032d191dd85aa305a3231ad15070b464606aee0a168cac616509c2d195dd8552b05a3230253740eb462605d2e8c568c4f0ba5858ad189e174b0b15a313160d4c62b46263512c2c568c4f510514b8d189ea0582b31a313bb0aea2234647acb8564468c4ee1aba508d191d17059911a323175129623462785a2c05c68c4e8a1dc218d189ea2bca911a323,0x380b7328568c8f0b582a0ad191d19d81115a323288d4414585b4626d11a8160b1968c4e322ec2baa10d1919446a05c2971a313288d40b852e34626d11451a0acc68c4ca205d44b0b0d189dd8575405a32316e1a96234627451a0ae168c4e8d069582d1898ba89610da313d40b0585b46262dc3530368c4f503410d6d189ea06821ada313a28d0531b462746834a4368c4c5160d616d189dd85aa10da323940c3195b46272818632b68c4e8828d0d6d1898b70d4c0da313,
0x8b5ea0231a323d70ae522346262dd4644468c8f5d58a888d191d19cc2911a31319ca35223462798b4505c88c4ee0c5a218d189ea18b41722313a06a342e3462743b4684468c4c5785b888d189e740c29762313d6810565c462635940a5b88c4c3b05cc8b1189e17500b8ea31319e165223462785b0505b88c4f0a2ca1971189ea257a90e2313d6cc2b21c462770d652c388c4e8b05cc8711898b7094b0e231398515832b46263072e88568caee0e0a0bb1189ea0581175a323,0xeb431052e23130ed82e21c4627ad01c06b88c4f5020b8b71189da1c1710e2313d6880585b462785628a5c88c4c5ba00656d189ca00ba1ada313d4514cc1b462633944a4668c4f3a04a2b311898b5c15e062313c2e74070d4627a810579988c4ed0e0af031189d17072505a313ce81052ec462785620a5d88c4f0b9805cb5189da20b990e2313c3512521b462705c28a6368c4f0b601616d189e16600cada313d6c10e61d46262d02e86368c4f083585875189e1acae911a313,0x3a8160acb88c4eec2ba8871191eb2e1590e2313b86ae941c464745c1664388c8c5d44a5871189e62ca01762313b8362846c46478074c41d88cac51ab283b1191e62dd0b162313a2e0e322c46274518645d88c8e8ceb088b119194467409452e2313a88d68620acc46279103572814b88c4da203b60b99111899446173a0172a313a88d4082e65c462751168705cc888c4da206728d290d1898d5ca056623130ed82e60c4627a8105cd988c4ed0e0b98311898ce51a505a313,0x168874582e64446279114681d74888c4f0ac582b311898765173062313d40ae074c462628b05cd988c4dd160b9831189d1a075d062313ce88052ec462785620a5d88c4f0b8405d71189ea05819ae231374417322c46274682ba4388c4f3a20a0bb1189e740b03362313c2b1602ec46261d94664588c4c5160ccbb1189ba2c199162313a340ed21c46279d028a5c88c4c6a2c15971189e1458296e23130ed1732244627a81a066b88c4e8c1d74891189ea20a296e2313,0x34583394328c4f3a05163851898b70d5c0ca313c2ea057194627681a076328c4e8a3372885189ea20a2c6ca31316e1ab8194627a8158aa328c8f502e15c65189d1858338ca313a2e1ac61946262ea258c328c4f316c103a5189e02571074a32bc05ae46294627a870509d28c8f0764098a5195d0f415314a323c18c8472946565119d10514b88c4da233a0582b31189e446158b052e23136880eca2e644462651185c1c05d88c4f223502b819b1189e440a2c1732e2313,0xe17302b94a3131a8d04759462768c2076328c4ed1068e865189d160ce50ca31382e143b1946278598072b28c4f0b2816365189eb60b330ca313174a0475946262d0358e328c4c694651865195e74414570a3131aba2bc21462785c1c0ec28c4f5d60af085189ea1c15e10a313a2c19ba21462798b4581c28c4eb02e11d85189ea18b4470a313a1db84621462743c2d8c428c4c578595885189e74094570a31316b833a21462785ce80e528c4ed020ceb85189da1c19d10a313,0x2c5d3404568c4ca233a20a2c651899440b5e1ab80a313288c2e740ae146265103519c11d28c4ca22d020d1d651899445a30703b0a313288b4383474146265114583372828c4c5af0d5885189da041a374a313b460e07294627687068c528c4e8b066e0a51898b5e1ac0ca313d680e095946263519c12b28c4ed020d2b65189da307058ca313b43834a1946262dd0072b28c4c3ba01a565189cbb0d610da313d4094435b462768c3584368c4e8b0672865189e74402c74a313,0xd033b6031a313a03b063634627a862d05c88c4f0b43a0b91189d17583111a31362d1ae2234627ad0c414c68c4c3b60b888d189eb40701b1a313d4082e2e3462768705c4468c4f5a041296d1898b70d4c0da313168d0435b4627a81a086b68c4ed03406c6d189ea0582c2da31316e1a981b4627a81a086b68c4f503410d6d189d1468298da313a341a521b462618b74d0568c4eb10680dad189e02d72115a313b85ce422b462785a1c84568c4f0b64188ad189b17513115a313,
0xe170621b1a313d40ac4363462628a34a5c68c4f502b14c8d189ba30d2911a31316bc3580b4627ad01c12968c4c6a338252d189da041a565a313b460e0b0b46276870694168c4f5a0410d6d1898d46821ada313d40b0435b4627a8160a6368c4f5104d486d189ea04b582e2313a04d6b21c4627a882d05b88c4f5728d4871189d12dc0b0e2313a3416961c462740b702e388c4f3a058298d1898d5d0a911a323d70ae5223462785a1ca4468c4c5160b8b8d189e15ea8111a323,0x34518566468c4c5d458588d189862ca740ea313a0672c0cd4627a870540ba8c8f502b81175191e02d72162a313d4382829d464745c1c8c8a8c4f076405315195d0f414a62a323a18ac68654626d119d02c16168c4ca205af0d4c0d1899446b4070435a3132881a8ce086b4627911a815c10d68c4f2205160d296d189e446a0570531a313688746834a4346262d786a4468c4f502b8252d1898a2c1a565a313d40ae0b0b4626e8d0694168c4f3a051618d189eb40621b1a313,0xd1466e5062313a36b5c21c46262dc03b0b88c4e81ad66071189d035ba10e2313bae14c61c462740374ac388c4f51051616d189ea0582c65a313bb0aea8434647a8170a5c68c4f502e14b8d189d14682b31a31317512c2c346277615d50168c8c5b86a588d189d14682b85a313a341a560b46262dc1ea4468c4c51631a98d1898b60d4b11a313940cc6363462728198c6c68c4e882e05d8d189d170d4b11a313d40a2c663462770d6e84468c4ee1ad8588d189dc35b0b11a313,0xea28ce10ea313a340e522b46279d020a5d88c4f0ac414bb1189e740c3386a313b4417321c46274581cd4168c4e0ac518c751898d5c0342ea31382ba0199d4627ad821cc3a8c4f5b8631875189e0c690d0d232bce814585c4627ad02095968c4f0a2c1616d189e17502971a313d40ac585c4627681a02ec68c4e8c1d72911189e7408252ea3130ed16621c4626350e0873a8c4c5d5810d71189ea038298ea313ce81458cc46262dc3570168c4f0ba815c2d189da0681d85a313,0x8af0aa911a323ce8828a5c46279d02c15988c4f0ac5829711898765173222313c2e0e02ec4627a815c0cd88c4c5160b9971189ba2c173222313a340eba44462798b4580b88c4e819db0331189ea18b602e2313d4316831c462785a1d10b88c4f0b43ae1111898d6872b222313ce8128a5c4627ad0c415988c4c6ae502971189876c173222313c2e7402e54627a8105ccb88c4ed0e0b9911189d1a076521a3130e8d0685d46278562885ca8c4c3ba006675189cba8ce10ea313,0x8b7401caca3130ee8069594627ae81d98328c4dd10513565189ea287660ca313a2c19ca1946261d128d2b28c4e0af01ac65189e17302972a3131a8d042eb4627a8818b0ba8c4f502c1598d189d1a0ae521a313ce8104d5946279d0209ab28c4c5ce81a565189da188358ca31374416621d462705c2874c68c4f0b600ec2d189e16601995a313c2ca0531b46274606d89868c8c5d28063ad1898d28ca161a32bc18b2c40b465746b5828468c8c57281a52d1898b4077485a313,0x8b5e1a9622313d44158b19462628b0695b28c4f502b82b85189ba341a560a313a340eb94146279d02c16168c4c5af0d4c0d189eb4070435a3131a8ce086b4627a815c10d68c4c5160d296d189ea0570531a313746834a434627ad10076168c4f0ac5161711898b7401995a3130ee80632b4627a8828b0b68c4f50250e1ad189d160ce1a1a313ce8828b1946262d786ae028c4f0b9d02b851898d4670474a313b40834759462768c1c0ec28c4ed0e0d1d05189d160cdca0a313,0x202d758c58cc4f0575858b1989e0aeb0b1633131a834352c662780a6c0d58cc4c2d45858b1989d4069432ab323086a6c6146656301ad2e24cc8f016831c499958a34b4b093323c029816ad6647501a88caacc8c214d518d19958c05a8bd1332bc06a8c622665630d542c44ccae8c0895a55991944674414585a313688ce8160b1946279118562c16168c4ca230b9d029711899440d467042ea313c88d44158b0b4627911a815c15988c4f2228d03ae521189e158b058ca313,
0x1448086a6a8c46656691681aa05c4cc8ce20603554b899959846034a8d6133233081469552c266470914640895aacc8c21a9aa071995e034a8d0d3323c0542991a665746408953acc8ea034a8175991da06a818d3323180d5531a665780d2a2c54cc8f016a074699958a34aa90d332382ac3074c6627055860e98cc4c55a8b9831989ea85d03a6331302ea2c68c66262ad458c18cc4c21ad51831995e170503a63313c2e0a074c66262ea286a18cc4f0a2d81a31989eb50b03473323,0x1c010a5c9d6647855451198cc4c2b06b1829995e170684a633131750ec40c662785a1d1118cc4c5d43b10319898b0654346b3233881758252c2662659180aee0644cc4ca228c2d18b51991eca0b540cb32bc0696981a662780b703234cc4f0c8514a719918a257ac05331317512870a66262e9740c14cc4c50abb82319918b2eb0305331318cba062a6626253ac0c54cc4f642baa0859958ba094b153313a30ac1962662786158a528cc8f0042b9ab1991a84540695066b323,0x843595460b32bc2d1950e1662785a32a1c2cc4c5d44a1a85989e14596068b313172a2c0d1664785c2282b2cc4f0b84505659898ba89428cb313174ba04196627851658132cc4c597581065989e1602ac0eb313016b358c5662782ba5858acc4f0574b0b15989e0299606ab313d4095505a6647501ad1194cc8c2173aa111995dc05741513323a04bb14c266463095ca504ccae81abc0c49991d406b442d33230ac1a962266577015a0654cc8d012ec58a99918425d290d332b,0x1803b9610d662740d628c1acc4c0d744c435989dc1882554b313a3615c4198627468a07852cc4e60ee084a5989e035a226cc313a06a62625662630705d152cc4c6b7071066189d16641d10b313288d42828b0b6626a11501a5a832cc8ca22e0a5771819899446a10b852e33132c818295ca506657755160686cc8e8570d4c0d989d185a316a3323a85c0294b664610d4d5188ccaee0a5b8c0d989ea10a29d1b313a141419ab66263052ca506ccae80b5c0c4d991e16c0ac0cb313,0x22872ea118cc4e8b160e831989d01dd1032b313d450a02dd862740d4c4c4acc4e60f0a0ab1989e1a54191633132c8943a32161662671180d6b11330c4d12281a98a315989a6400e8d1632b3132c8d43828b11662669035b8371030c4ce228b3281d05989e035ac468c313c1dc22c0d662635b8370230c4e8b32818a5989e035ac270c313a06a6281d662603a34466acc4f50e0a2a85989d1665050cb313a06a54625662603a32c64acc4f50e882a859898d750e20cc313,0x340d629582cc4c0d74518a598981ae8ab10b313143975111662746c2b85070c4e60ee08195989e02d115663313b8282d05c662780570b0b70c4e81a98ab11989cc1e1418ab3131adc1c2838626339561488cc4d32350e888435989ac46a284e02ec313448a06a628c5662699143a34508acc4d3228746881959899644c1e1682a33134c819caae0446627a8a13819b0c4e87468a035989d1ae11306b31319caae00c662740d628c1acc4e87445303598981ae89886b313,0x8a2e1168cb313c02b98b19862706b8441d2cc4e8d7089d059898d6e0dc21431319caa5181662780b445616cc4f00ae62972189d035314a1b313a1d1a2845662743a3440cacc4e60f0b41519898ce5528233313c05a158cc662780a32b0b8cc4e81a952b11989d0e8ca5223313a1d190a6466262874e82a8cc4c6ba870a0e189cc2d050b1b313c06b58899862740d4c5286cc4c0b468b18d989ea1c14588b3131adc1b8818627869551086cc4e616842b859898c2e8ac0cb313,0x51200b746ac0c989a24016e8d3829313648d4382ba22262669185d4470a0cc4e5158c8570989d0ee114a19313a1dc22163262743b1682864c4f0ba88e109989d15c506629313985ac2163262780b6356064c4e616e6ac0c989816e8d415931302d6b5823262770625622a4c4f0ba88e205989d15c506a19313448985a0a15c6626b1180b445632cc4d62301468ac2d989a245035314ac33134c8a1d1a2948662699143a344298cc4cb2260f0b41899899a40d6e0dc284313,
0x1388d4612b0634626b1185b1aa1c04c4d6230b5c56060989ac4519caa0741313448cc5b02b03262689030af456064c4d123016c6ab80989a244c2dcd5701313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf19 : Safe 1 [3968,2144,2072,1104,1060,584,530,324] :=
  runRoot_sound 1 (pr := [0x200000000cc880666440301a00a240154061a00a24000d0880600000001180a2488008a0002200228001100114000110011400088008a000088008a6668000440045000220022800022002280011001140ccd666888008a8845]) (cr := [0x8bae02c29a3231751598134647abc2d30268c8e80759584d191e0f00a1b5a323c1eb5422b46478616888d68c8f3c2d460ad191e785b8a15a323148ca316b464783c0286d68c8f03ad518ad191e185a2235a323cf0b5182b46479ea2c28568c8c03aa958ad1918748ca076a323c291940ed4647a81a888d68c8ee0042d5ad191d0c6a8c15a323a08d6342b4646e8199c85a8c8f50c050ead1918d880ac76232bc2e02c46b464783c0232d68c8c53808d5ad1918d700cab5a323,0x14c8d5e16a3034647191abd4585068c8dc42e035aca0d191a24500eaa561a323c2dc05853464635a2c2c268c8f5785a888d191eaf516109a323b80d6b2134647857ad50168c8c6b458d02d191eaf0b5405a323b80d6b40b4647403aa98368c8f0af5508ad191e17016235a323c1e01196b4647abc2c28568c8c6780c55ad191d00e53315a323c2eb5460b4647a8d6a8c168c8f5c2d4e02d191eba8b1a05a323d7515e40b464740d54ac168c8f0af5b084d191ea1eb6109a323,0x1a35cec213464770b9d84268c8f51431614d1918ba8b8c09a323a30ae98134646360eca4268c8c5d93b08ad191e1b276115a323142cf4a2b46462e42634568c8c6a98065ad1918a13d3115a323c1e40436b464606c9886d68c8c0cabb01ad191819598875a323182ae982b46463562528568c8c0c9d948ad191e62a02176a3231b54042ed4647a819888d68c8c5c85c60ad1918b9300cb5a323a3312942b4646991857ad50868c8d32350f5aa10d191c64616e02c45a323,0x34661ca8528c8f0a83065ad191c4451ae4ec21a323888b85c9d8434647291a8a3311168c8da205d50b8c0d191e445182ae981a323988a3562528346471103609d94868c8f51466214d191ea2810d69a323a3055d223464746ac4a4268c8e8d727602d191e145b0265a323a3055d80b464746ac4a8168c8c6c157282d191d1ae5610da32317540585b4647460ad30368c8c6c159486d191d1b276115a323b864ec22b4647405ad30368c8e8ac4d502d191d016b290da323,0xd1ab12a0ca3231b055ca19464798b40b1a28c8c3b4685855191d18575c08a323d40ae981346463615b94228c8f0b50163651918b50b9c0ca323b86aea819464746a1895328c8f00b5ae0651918c356a50ca32362e4288e946460559ca1d28c8c30f5aa0a5191b1a862554a3231ab0e54294646017aa98568c8f3a02a23a5191e14570274a323a187aa829464785c2b81528c8ee02a0e3a5191ea02acc15a323cc54058e946463562c68528c8c56f00a5a5191e14b02356a323,0xdc2d0214da323a350e54194647a80ad30368c8c6c1572865191d1ae55c0ca323a3056b819464746b408d328c8ee015ae0651918d82b630ca323cc54058e94647405adcc328c8f0b5811a35191d15873214a323d42aee80b464740d5a94168c8f316a02b851918d6b15a10a323c29ac06a5464746ac3a8428c8c6c156e8851918bb275c14a3231ab16342946462ea1885568c8c6a058d3a5191e01574c15a323182aec22b464798b5011d28c8c6b588d0a5191d0c3d6c08a323,0x3430b5c4568c8e8616b08ad1918ac6508b5a323d4055b22c464785580b0d68c8c3a85988ad1918ad6031b5a32315ac0436b464743c14a4568c8f0a830cdb1191c44662d4058ca3239881ad62c6814646991430f5aa028c8e1230a6b02355191cc451ab0e540a323c88d4055d3034647110360ab72828c8c6b58b1845191d0c3d6a10a323a3561ca114647a80aba4468c8c6b58b102d191e14d6044ea323a3561c4294647a80abb0168c8c6c156e0a5191d182b5c0ca323,0xe16ac0531a3230ed42e2234647abca8a4468c8e87a85488d191879502c35a3230f50a522b46461d58086d68c8c3c2a80dad191e015759162323c2d58086b46461da84c4568c8e8616b48cd191d0ee12909a323c2dc0585346461da2cc4268c8e8635b884d1918aee021a9a323d40aeb214464635c1854b88c8c5a85c5871191dc357510e2323c02d6961c4646c642d10d68c8d8c2a80dad1918616b7115a3230c2d6c22b46461ea14a4568c8c3c16ba0ad191d602131b5a323,
0x11906298e5465711185ab016168c8e2203b50b310d191c4450c2d6e21a32388815d58086b4646b1143b8294868c8f223501575911191876a16605a32315d58094b464743b8294168c8f501575831191e142b582e2323a3056b21c4647a80ad05b88c8f0b42ac871191ea02b590e23230ed42cc0b4647430b5b8168c8e8770508ad191ea02ae90e2323a3056b05c4647460ad64388c8f0c15d4871191dc02b4b0e2323a02d6e21b46462d58086b68c8e8b829486d191ea1575e062323,0xd1b00a566a32317061394d464785604ad1a8c8e8c1895335191e0830f4a6a323cc54052e5464636a80a5ca8c8f50330d1951918d58a5a12a323c296056a546462ec1829ca8c8e8cc3a509519187a00a972a32bc340152e546561e0c4a8ca8cac3198a72951958d0314a72a32b7a07a942546561d38095aa8c8c5bb010b55191e60662c2aa32317315981546462b78032aa8c8f0ac566055191b1b00a972a32bd808152e54656c6102acca8cadec2645895195e0c614c52a32b,0xd015c5c0ea3237861502e54657b0c2205ca8cac60ab62195195bd9606312a32b0c6b194254657b0158654a8caf00ab06395195e02605a72a32bcc540585d464636a80b0ba8c8f50330e2351918ade01196a323c29604ad5464785418a63a8c8f0a830ccb51918daa02c66a3231ab16340d464770a188d1a8c8f0a8316335191d158d1a06a323c2a0c394d464798a80b19a8c8c6ac58d0351918ade014a6a323a3560468d46474661ca81a8c8f0a830657519187700a566a323,0xea02acc0ea3230e8d540cd4647461aa819a8c8e81ab4e035191e14571846a323a0676340d464740ba0699a8c8f50ab7a035191e630a8172a32bc368102e546578055b10ca8caf0118c5395195e18561952a32bc02ac18e54657b6703284a8caf00ab66095195e740a216aa323bb01442d54647581a88caa8c8f0a18c6355191d1856cc0aa323a18d616154647a815b302a8c8f501510b75191e1b46a10ea32bb82af085d46474043172ba8c8ee1ab460751918b857084ea323,0x8d5872a06a323036ad460d464785cab843a8c8d8a30d11751918c15acc0ea323c0eb63c1d464630d6c283a8c8c0cab86875191b17214466a323c280e54cd4646187ad501a8c8d8d8511a351918d5872a06a32303675460d46479d01510ba8c8eec02a2175191e145cd086a323c28ae109d4647430f5460a8c8f0b8561955191d043d6342a323a30a2169d4647a80ab660a8c8e018658b95195e142ac42ea323a3055981d46478522c613a8c8f5015063751918b83842aea323,0xdc3575111a323c02d69623464785d5d50168c8c5d429582d1918bb516045a323bae0f540b464628b9a94168c8e8d95d08ad191e19016335a323bb217162b464741c04ad568c8c6c80a5ead1918c16b0b15a32363056885d464785a3050ba8c8d8a331a235191861eb5182a3236350c4a554646087ad8d0a8c8c02f552b15191e198b442aa323c280e1ad54646187ad444a8c8c10f5b18551918d587290aa323c2d1828cd464605c1ca99a8c8f0b4311a35191861eb6206a323,0xea0574c0d23231b0adca0a464798a0585d48c8c6d40b0ba9191d035acc0d2323c286298ea4647a8aebd0148c8e815e8e829191e62d0297123231b5a052e2464785b80acc48c8c3b45c58891918aee00bb123231a8aeb22246462eceb84548c8c5d9d708a91918a33ce51523230357610ea464780aeb30548c8c615d8c8a9191e16a02c2da323c2eaea843464635418d6168c8ee1aba8c0d191d1a862529a323c02d69703464630d5a86868c8c6a831a98d1918d50d4b11a323,0x8bae02c2d2323d7616981a4647403acac348c8c3b5013335191e16a02666a323a03d6b80a464745626a8168c8e81ab8e8291918cf3b61152323175c042ea46462859e94568c8c3b84a58a91918d8085d7523230c6ae622a464798b40b0b48c8c6d6816169191e16e02c652323a30aeb302464785a18a6348c8f502bacc091918d457632123231b5a058ca46461da34ac148c8f0b4316329191ea0575c0523231a8aec60a464798b40b1948c8c3b46858a9191d18575c052323,
0x8d58b0b0aa3231b50c42d546463502c2daa8c8f00abac8951918bb275c06a3231ab16340d46461ec1d811a8c8c6a058d335191e01574c0ea3231827ac60d464786cab843a8c8c5b8071175191e06812b4ea32306e02355d464776429703a8c8c528681d75191e62d4042ea3231b5a8085d4647a8a3311168c8c6b5885a15191d0c3d69812323a356252834646360ab86868c8f3175b086919187ae02c2d2323a08d6b81a464785a2b30348c8e80758e8691918daeb610d2323,0xe14d6056a2323175c1829c464746ac3a5088c8c6a1575911191dc2e5590e232316dc0345c464770b4065388c8c5d7005371191d1a874a0e23231a856b21c464746b9564388c8c5b700d171191e14d02b4e2323d4ea2b41c4647402aeac388c8f315014bb11918daa029762323c2d60568c46462dc18c9988c8e8ac3d5031191d03569d0623231764eb84546462eb8050ba8c8c6ac6162351918ba86232aa3230750ec09d46478055d660a8c8c60abb19151918c2bd5c0aa323,0xd1a872a0ca323780d754194646360ab94328c8e8d72ae10d1918baa01d85a323a3056b30346478534095a68c8f53a8b1a0d191dc02b4b81a323a01574ac34647a8c2d81168c8f5da8b102d191ea05daa05a3231b055ca0b464798a80b0ba8c8c6d5016175191d016b7161a323c2d604ad1464785418a63a8c8f50abaf405191d0356a3a0a323a03d6e213464785418a5ca8c8e8ac39a845191ea1575e10a323cc5a80a5c464636b5014b88c8f514661a311918d6b14b422323,0xea28cc38523231ad62c2c24647430f5a8888c8f0b5062971191d1ab0e5212323d4055d644464636b5016328c8c6b58b1a05191e14d604a9a323c2d418b19464746ac395028c8f501575c051918d42aec60a323b85cab8434647a8a8076168c8e8c15acc0d191dc2d02329a323c2d40531b4647a80ad66068c8c6a15b190d191e62d4058ca3231ad62c6814647430f5aa028c8f0a6b02355191d1ab0e540a323d4055d3034646360ab72828c8e8c15ae065191e170b604ca323,0x1888cc5a80b0b464711036b5016168c8e523514661c45191a6450c3d6a302323848c29ac095a464791185a8314c68c8f223501575981191c440d42aec642323]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf20 : Safe 1 [3968,2144,2072,1104,1060,584,530,322] :=
  runRoot_sound 1 (pr := [0x10000000066440333220180d0051200aa030d0051200800000400080000020002000000800080000020002000000b3340024644cf001232267800919133c001232267800919133c1119133c400000166680008000002ccd66688c88060024644cf000919133c000919133c88c899e00123226784000001666b33599a]) (cr := [0xdc68d5c0e2313b88aee81c462785a2b06388c4c0d65c0bb1189dd85acc0e23131ad1418dc4626350e831d88c4eec2ba6071189e15d1418e2313d43b3521c462785a1d10b88c4eeba8c6071189ed6874c0e231319dc2981c4627b5a1d30388c4ee02ea0b71189d0f4ce91623131459a865c4627761352c388c4ee166a5871189eb44d4b0e2313c2ba1832c462745c2605d88c4f0b43621b1189816b18c762313034ad912d46274563031d88c4c5d43063b11898af318c162313,0x228ba384568c4c5173901ad189e02d85075a323a0695912b462785cc150568c8da230ae8ac191189d445d409702e2313c88c2d0eb10c4627911b5a1d66088c4e2206ae8a0c71189e446a057418e2313c88dad0dd304462775025c1988c4eebab1a0311898d5d141722313d40ae88cc462633b58d0188c4f0ae8ac431189d145634662313dad0eb80c46263574511988c4c6aeb13031189ed686ec062313ba815831c462635a2b10b88c4ee22d7a071189da34d4b0e2313,0xe02da5071a323b4660aa2346462d78434468c4f3168a0b91189ea30b41722313b80768863462740d4631c68c4e8768c608d1898d6874c11a313ce8c052ec462635c20a5d88c4eea031298d1898d60a7415a313a2e601b2346262dc1c34468c4f0968a0b71189812d7a90e2313a30b2865c4627acb852c388c4f6b44a58711898d6894b0e2313c2ba283234627a8766a4468c4f0b43a218d189dd7518c11a313dad0e9823462633b8530468c4f6b43a608d189cc2ba0195a313,0x8b6617111a313a2e8c032b462768704c4568c4c5ba0708ad1898d70b0566231316cc2e80b462768704d4168c4eeb8010d6d1898d6502c2da31316e801b1b462768c3334388c4c5ba08686d189e7601456623131aca2e80b462745d1816168c4ed0e09a82d1898b740e505a31396e00531b462785940b0b68c4e8ba006c6d189eb30b4c0da3130eca06acc462735030d19a8c4e8b3006c6d189da20d4b0e231316e121a1b462786ae5a4468c4c51747488d1898a2e72831a313,0x386a2c05d88c4e81adc2171189e143a0c762313a18b716244626331a52c588c4f0b4580b71189816bd290e2313a30b6065c4627461682e388c4f5b852e0711898d8594b0e2313cc5a202ec4627a8c2c05d88c4eb185819b1189d03318c762313a03b862ec46274615831d88c4e8760c58b1189d0e0b8b162313888cec028a5c462791035c2c14b88c4da428a338252d189b440b6617181a313c88a2e8c03634626d1168704c6868c4f2205ba070d0d189d14670435a313,0x20571e22d88c4e2233168b0171189c446a30b602e2313888ac616c0cc46271114077518b88c4f2230b43a0c71189e4450e0b7162231388815e1652c4462798b4581988c4eb02e0e531189d630b43862313a35b8380c46274662d70188c4c578595831189e174ce90e2313d40b5885c462740d682e388c4f5d46a6071189ed68a5c0e2313d70ae981c462798b4505c88c4f5185a0b91189dc03b442e2313a06a318dc462743b4630388c4c6b43a6071189e628b01762313,0xeb400556e2323b43831a1c46262dd0334388c4f3a080abb1191d146619b22313ba80c3a6446274501e35c88c4ed18306b911898d58d4b122313d41a02adc464605d5d44388c8ed1830a9711918d60d4b0e2313da8b2961c462629a32ac388c8dd18508bb1191ea18819b62313146703a6c4627a801955d88c8f50c414bb1189d1a060d762313a1c0f1a2c46260695b22d88c4f3148a83b11918c2bb19162313145ce306c462780b5941d88c8c615d80bb11898174ac8762313,0xda1878d12231316e819a1c46279d06809d88c8f5a006ab31191dd43101762313b4381ea0c46261dd84ac188c4f0d4caf071189e02d9582e2313b86b2961c46276e30674388c4eed4466871189e745015662323ba810335c462775020a5b88c4ed1830ab31191da2078d0e23130ed13560c46279822d41d88c8c60ecac8b11898a33958362313c05aca0ec46463076505d88c4c0d2ba43b118980e5788b623130f612962c46279d06815a88c8eea1880d71189d1467052e2313,
0x3409ab22568c4ee185053ad191d1b590b15a313c2680a62b4657468298c568c4e1233a0d01571191b445d43103362313690a28ce074c4627311ad0032ab88c8ea22ea1882971189e445a340c1ae2313688b4381e34446275101dd84a5888c4f3a058297118987ac1a90e2313dab94521c462770742a4388c8f3b8594871189dd43103a62313d68019ad44647750c415988c4ed1a062b31189da1c0f5062313ba860336446274519874c88c4eea1814b91189da3400d6e2313,0xd02ea3171a313c287418e546274416e2c468c4c5c2ca588d189876503570a3139a81868e946262d818d6328c4ed106a588d1898b607350ca313ae8034ae146262dc06b1c28c4e8b80d5c85189da031a570a313b40833b1946261d1b4ac428c4f0a2d50365191816eaa30ca3231a5150719465604aee0a328caf016509c651958b4652b0ca323c2d158323462606b2e05ca8c4eec2d6608d1898d68a0c71a3131a87418e546277615d30468c4f3145503a51918c2d8e115a313,0x8b33034aca313b441a560b46262eac0ba328c4e8a207a5651898b6019d8ca3139a803395946276880695b28c4f5100735651898b60d1d0ca313828746b1946262d818d6328c4e6a031a565189ca30d6305a313173a04d5946262d62694328c4e6c05584651958da0a868ca32b1b4170519465770d6e50328c8f60250b4651958d6e5ac0ca323ce8a02ae146477502066c68c4eea0414b8d189da3061570a323b440f1a2346261da26ac428c4f314580b95189e1a8b0172a313,0x225a34ac328c4f0ae8ac485189d14563470a313dad0eb82146263574511c28c4c6aeb13085189ed686ec10a313cc4b440e9462780b5c41d28c8e81a56c4a5189dc3314274a323c23d026294657467854c528c8e922ba201a565189d240b740358ca313a48a2cc06ae14627491458c0d5c28c4f122d1031a565189e245a18833b0a313c480ed134ac1462745980d6328c4ed1031a3a5189da20d290da313b4310672946261da2694328c4eba041a565189d1630358ca313,0xca30d630ca313173a04d4b46262d62694168c4f3a0d01395191eb400d570a323ba86202e5462768703d4428c4c3bb095885189e62d16070a313ac0b83961462758c2d0e428c4e8d6e0e085189d198b5c10a31315e16562146279d80515c28c4c5b18af085189d1746058ca313b43826a1946262dd0394328c4c3b85163851898b60d5c0ca313c2ba05721462768c2076328c4c6ac6b1885189eb00a256ca3131651ab81946262e940ae328c4c582e15c65189d805c1caca313,0x1a8816c63570146279118572815c28c4ea22ea1882175189b445a1c0e6a0a313c88d43a202e546275101dd84b1828c4c5b18d5885189e15ca058ca313b4381cc294627a8744063a8c4c3bb0960651898b631ac0ca313ba86208cd462768cc3981a8c4f50e881c351898b7401d8ca3131ac14531b462728c3530368c4ed1b006c6d1898b740e50ca31396e003b19462745d0076328c4c6b8411d65189db8081d8ca313bb511ca194627050e8d6168c4c5b031ac2d189cd40634a5a313,0xea30b6070a313a03b83961462770a1d0e428c4f0b43a2385189d15dc1c10a313c2d0eb821462635c2c15c28c4c5b18af085189da1c1350ca3131ae104ae946262d83570328c4c5c2b13385189ea1882b94a31302eaea81946462ca3530368c4c59a814c6d189d0708358da313ba812e0e1462775d58d0428c4c6ae8a0b91189ea0574470a31319dac6821462630aec70528c4c616ac23a5191ca33141762313a33d646294627067702c588c4e8ce0a58b1189c446760144aca313,0x1688b4381cd414627911a874415c28c4c5b18d5885189eb00ac570a313b4381cc294627a874416328c4eeb800e5651898d60a2b8ca313d601458d946262c03572b28c4f58050e5651898b631ac0ca313ba86208e9462768cc398528c4f50e881ca5189e1660298da313ba5c2e81946276e02036368c4eba041a52d189d16303585a31316660694b462768834ac328c4c5d581742d189dd43103b0a313d68016ae14647750c415c28c4ed1a062b85189da1c0f510a313,
0x1a1d83162546274382e2c4a8c4e018d41c751958a2bca10ea323186b1405d46574098332ba8c4e80f5c4475189d11eb8c0ea313a2615981d46278522a81ba8c8c0bab50875191d1b0a832ea323a20c0b95d4627468282e3a8c4f0bac858751898968c5c0ea313c2ba1832546277502605ca8c4f0b4362195189dd7318c12a313dad0d982546263574031ca8c4f502b063951898af318c12a313c881ae16095946275102d8c6ae028c4ea22ea1882565189e446b00ac58ca313,0xe6291540ea323185763845462758d85419a8c8f016b85075191d034ad912a313b8662829d4647467ac858a8c4f08f405315195d19e14a62a32318535c41d464780b2b80ba8c4f00654c475195dc31b1a0ea323a26d7181d462746a83303a8c8d8d682a075191e628aa066a32314573460d46274095e621a8c4c616e81335191e16e93306a31302ed0274d46474662b501a8c8f316880b95189ea30b0172a313ac6160665462740cc631ca8c4e80ee18b95189d18560c72a313,0xdd409702e2313c2d0eb10c4627b5a1d66088c4c6ae8a0c71189ea057418e2313dad0dd3044626c5166a0b88c4ddd70a6071189eac59a90e2313b9ea3521c462633ba830388c4ee634d4871189dd40970662313baeac680c46274562519988c4f502ba23311898ced634062313c35b9d21c462785a2b10b88c4f6b4566071189eb85d590e2313d40b418dc4627b5a1d30388c4f0ae8ac431189d145634662313dad0eb80c46263574511988c4c6aeb13031189ed686ec062313,0xe15dd2911a313143ba5223462746a2e10c68c4f5746a608d189d185acc11a313158ba98234627ac02894b68c4c0babaa10d191ea0582c65a313174a052e346262cd40a5c68c4e838419d8d1898968d2961a313c28aea06346462ea152c468c8e6b43b888d1898d6874a11a3231ad0d52234647b0b5d50168c8c5944d582d189da3063585a313a3510570b462606b6e84468c4f5028b198d189ed68b0b11a313da8b61623462741c0676468c4c5d858588d189e15d158322313,0x8d6874c11a3130ee14585c462635830b8b88c4eea030e531189e15d029722313b460c435c462768c2066c68c4c6ac6b0b111898d60c2e66231316c1ab80b462768c1895988c4ed1840ec2d1898770a2c66231316c1ab80b462785740ae188c4ed1840ec2d1898d58d63062313ae8034acc46262dc06b1988c4e8b80d5c31189da031a5662313b40833b0b46261d1b4ac188c4c5d5eb888d1898a2bd5111a323c30b2a06346562ea1334468c8edcf0c688d1898d9888d11a32b,0xeba8d4c0e2313dad14b81c4627ae15d30388c4f3b00a29711898d70b052e2313a28ce094b46262d985c6068c4e8ba300d8d189da1c131a1a31316e81c34346275d800c6b88c4eba301a971189877400e8ea313b46199a1c46262d78434468c4e0a3618c75189dd408352e2313c2e801d1d46262e3add0348c8c3b281ab31189cd40c3466a31316c0c6b0b4627688352c388c4c5b039a82d189e15cba911a3131439752234627700ed10c68c4f0168c638d189d0ed18c11a313,0xdda88cd0e2313ce8a02acc46477502066b88c4eea0414b71189da30615662323b440f1a1c46261da26ac188c4f3168b0171189ea30b602e2313ac616c0cc46274077518b88c4f0b43a0c71189d0e0b7162231315e1652c4462758c2d80b88c4f3b7414871189eae51a90e2313a1dd0521c46274382dc4388c4c578594871189e62d160662313ac0b8394c462758c2d0e188c4e8d6e0e031189d198b5c06231315e16560c462785d33a4388c4f502d62171189d035a0b8e2313,0x8b740358ca313a2cc06ae14627458c0d5c28c4ed1031a565189da18833b0a3130ed134ac1462745980d6328c4ed1031a3a5189ca307a911a313b4310672946261da2694328c4f3a0d01571191dd43103362313a28ce074c4627ad0032ab88c8eea1882971189da340c1ae2313b4381e34446261dd84a5888c4c614dad071191e02cb582e2313b8636b41c46460632d41b88caed0466a8711918b740cd0e2313c3532bc1c462780b6560b88c4ee1aca5871189db8c19d0e2313,
0x8d6501d85a31316e803363462635828acc68c4f580514c6d189da36019b1a31316e81c34346279d80512b28c4c5b18d5c05189e15ca0570a313ba862085d4627687039a828c4f50e880b95189877612c60a31316e803b1946271d180d2b28c4e5183d2865189ba34026aca31316e81ca1946272dc0074c68c4f0b280ec2d189d174019b1a313c2cc052e3462735345ce068c4edc0405d8d189eb30ae981a313a2cc06b0b462774b85d0168c4f5c041742d189d744034aca313,0x62233b00a252d189e440d70b04a5a313690a28ce072946279118572814b88c4ea22ea188252d189e446b00ac531a313c88d43a20a5c46275101dd84b0b08c4e8a3381c35189876512e21a313c2b940a634627ac02b14b88c4ed0e073115189ea1d10531a3130eec25843462635c2c12b28c4c5b18d5c05189dd43104aca313d60158b194627687039a828c4f50e882b85189dd7001c35a313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf21 : Safe 1 [3968,2144,2072,1104,1060,584,530,321] :=
  runRoot_sound 1 (pr := [0x100000000664403332201800802a80cd0051200aa03080000044000002000800000240000011180a240010000004800000200040000012000000b33400080000024000001666b334088c880644644030080000024000001666b33400080000024000001666b33599a]) (cr := [0xb1ae141762313035d282ec4626c5c250cd88c4f0a18a63b1189e0e88297623131ae0c18ec46261dd418c588c4c6ad8a60b1189e14d0c58e2313d41d5d81c462745b8310b88c4f0b40a63711898a45cec0e231317562981c46262eac530388c4f0ae8a0c71189dc1d9a90e23131adc2885c4627b5b4330388c4c6635a6071189dcf514c0e2313175a1981c462770c2d05b88c4c6babd48711898b859432e2313bb5c2961c4627761652c388c4ee1aba6071189dda8c630e2313,0x8bae00c6e2313175a1981c4626c5d70a1988c4f0b43063b11898a45cdc162313c2ba202ec46262bba88c188c4c5d5b060b1189e14d0c58e2313a2e118a5c46276ec2334388c4f616ca5871189dc7515c0e231317562981c4626c5a3615988c4f0b46a23311898a3575c062313c2d1052dc46262dc18d1988c4c5bb0b18311898b5e15c0623137461a82ec462768c3405d88c4dd035819b1189ea0560c762313d431602ec4627431ac2c588c4e82360e3b1189d1980ccb62313,0x370d5d30468c4eed463188d189a843175c282e231350802eba505c4626a10c5b84a1988c4d6230b4314c71189a240a45cdd822313508c2ba20a5c4626a902eb8306388c4d620577506311189ac40bab62982231362dc2505c462785a18a5c88c4c522e6e8911898aee101ae231315dd4181c46262ead8a4488c4c0bae94331189e16862c662313c2ba20acc46262eb8311988c4c5775058911898bab62c06231302eba82e4462745b8310b88c4c5c3566071189e15d029722313,0xda06b0331a313dad82962346276e1ac2c468c4c632e1588d189da30b0171a31302eae522346274615e10c68c4eeb30a588d189dbb500b91a313c06acd823462634ba82c468c4ed830a0b8d189812eae911a313a361606634627acd452c468c4edc358588d1898875c2b11a313c29a04ad3464606b5d84268c8f0b43a214d191dd2e14b11a313c350c195346462ea1d30268c8c536e0e04d191dc30b4171a3131aeaf522346262e1650cc68c4eed70a588d189dd8594b11a313,0x1508ba59852c3462789181b0215c68cad32289a86298d189e240c6c0ac61a32b44818cba88c3462784b0214b68caee9661486d189e06c0858da32b18d81581b46563197510368c4c0a6e9606d189dd2cc2b05a313a26a18b0b462631b02ac468cac632ea188d189814dd6311a313c25805653465781b00ae268cae89a814c6d1898c6c16309a32bd4096c0cb462605ba58c168c4c512ea1c2d189ec0554385a32ba04b8474b462634ba88c168c4ed184a0b8d189814dd2b11a313,0x1a2ea30863462775d0174468c4e8b8306b91189ea056ce122313a2e80ba2346261dc0585d88c4f0a3094b951898d70ae60e2313d68101adc462745c2b38388c4c6d5c06871189da30a216e2313d85aec21c462768c1894b88c4ee970a5871189dbb500b8e231318e16c61c462629b708c388c4f0ae8a0c8d189dc1d9a911a3131adc288634627b5b4330468c4c6635a608d189dcf514c11a313175a198234626a1184b60a0b68c4d1200a6e9630d189e84612c08565a32b,0x8d70ae60e2313a2e159c1c462768c2c38388c4f580567071189e76016866231316e0e0acc462745c2b78188c4ddc0573031189d12bc1d062313c3535ca1c4626289aba0b88c4e807574471189db8e11d0e2313b66c0ba1c462636ae034388c4f3a05b03311898d7092866a313828bab80b4627a815d98188c4f5c2b730311898b5e81d062313ce822d0e44627750440ec68c4e8a069a98d189eb4060d722313b411a3a234626357682c488c4ee0f080d8d189d15e101b1a313,0x381c2c19d88c4c5d18629b11898a2318d76231315ea01cec46260e158b1d88c4c6ad8a60b11898b1b18d162313448ce822d81c4626b118518494ba8c4d1206b856e611189ac46b40701ae2313508a2e15b384462699168c2b87088c4d42358056ce11189ac40dab701a223131ae15b8344627ad01c05d88c4e8b856c8d1189da30ae11a2313d6015b234462636adc04588c4e6b8082b35189eb40705662313b4615cc0c4627ac02b78188c4c6d5b82831189dd600c1ae2313,
0x8dad8d9162313185b1b22c462628d1d60d88c4c5163c43b11898a1e14e7623131469590ec462606d6161d88c4c3dac058b1189dd808c1ae2313ba811835c462745d1814b88c4e8a20c6b71189d1ab14c0e2313a2c631a1c46277078406b88c4e8af080d71189d1751842e2313bae80ba1c462745c1835c88c4f502b67091189d17405d0e2313b461602dc462605d5ca4388c4e8c2bc2171189dd6614b0e2313b76a0171c462780d59b0388c4c697505871189ba30b01762313,0xda30ac4662313a356c580c4626e81abd0188c4e8b1b1a8311898c2d8e90e2313b8615885c462745c2866388c4e838516371189d1ab14c0e2313636a2981c46275d18581988c4e8a231ab31189d15ea06662313a356c580c4627a812b38388c4e8b1b1a831189e1ad8e90e2313a2e818a5c462746b402e388c4f53a8ae071189dbb405d0e2313c3562981c462758c2c19988c4ee14682b31189d17500e6e2313a30ac58cc4627456c6b0188c4dd173ba031189d11b18d162313,0x3409708eb28c4c697511865189b168d8570a313c2d1a88e1462628d5d70428c4f0b4414b8d1898b7063470a31316ec2c62146262d78570428c4d522ba30b0171189a245c0e160ce2313508a2e8c314c4626a1145118c6b88c4d4228af500e71189a245070ac58e2313588a356c53044626990e81abc6088c4d4228b1b18d11189d174618362313a288c62ec462741c2b15c88c4e8d5b14891189ba06af1122313a2c6c622c46277038581e88c4e8a231ab31189d15ea017a2313,0x8b96a1c0ca323ce812d0e146277501c0ec28c4eea0580b8d189da0671d10a313b40983ae146262d8f074428c4eb18583385189dc28d0570a313a2ea01ce3462746158b1c28c4e8ad8d6085189ba2e77410a313a23631a2546279d02581d28c4c6b8594385189c146adc14a313b40983ae1462634af0b0328c4f3a05b03851898d7092874a313828bab8194627a815d98428c4f5c2b73085189e15d19c08a323d4096c0d9462605ba58c328c4c512ea1c65189ec055438ca32b,0xd240b93d4380a323828d5d6214627281abb8428c4ed02681ba51898b06ad8b0a3131727a862146477501c12b28c4c6b8390565189da067250ca313b409a0ad946276819c16328c4c5c9ea2065191d1708e0aca313828d6b81946278582d62328c4e5035ba0651898b06ac4aca313160d5895946273501d16328c4e0a3576065189e160ae88ca3131607a895946262c1ab12b28c4e8c9e0e0a5191cb850e88ca31316e818b1946262e9450e328c4e502eae065189d17081d8ca313,0x345c4482b68c4e0a06b616d189c170d4c0da31316614895b46277580306c68c4c6b857308d189d170ace11a313b46161c234627ac02b38468c4c0d6cb086d189e16a1442da323835c0195b462744d40a6368c4c5d50a606d1918175d41722313a2dc1886346262e1ab30468c4f0ae814b911898bae00c71a313175a1982346268919d025b0328c4d1206b8592865189a244146aeb80a313448c2c15d6214626891281abba028c4d122d02681d65189a240b06ad894a313,0xca30d6c05a313d6002b94b4626ec035d0168c4e0b86ae02d189e16616885a3131660e894b4626ec035d0168c4f017570171189cb760cd0e2313d45d6161c46276823474388c4c0a75ac471189d1708e0a5a313828d6b80b46278582d62168c4e5035ba02d1898b06ac4a5a313160d5894b46274518466c68c4e8a04ce98d189dd43141722313b41136a23462768c0175c88c4c616c7488d189dc30ac431a313a2e143323462741c28b1c68c4e8d58a608d189b1b514c11a313,0x2eed4630388c4c0bae94331189e16862c662313c2ba20acc46262bb840e988c4c5773160311898aeec2b062313d41d5d81c462745b8310b88c4c5c3566071189ea0eb5c0e2313175c018dc46262eb4330388c4d422eb008c1ad189ac44140d5d85a31354882e1ab303462689185845ac468c4d3225186b4c0d189ac40b3074895a3134c87601ae30346270503574c68c4e0b86ac88d189ca30d6911a3131660e91634626ec035c4468c4eeb008c52d1898d6016b85a313,
0xc170ae831a313dad546223464735b83a4468c4c6b704588d1918c55d4311a323035b1d80b462774ba0ac168c4e89a862c2d1898c6c0ab11a32b18cba86234626063668c268caf09601594d195e06c02b89a32bc21a05713465631b058c268cad8bae141711898175d282e231362dc250cc462785a18a6388c4c522e6ec11189e15d1052e2313175c1831c46262bba831888c4c5d5b14c11189b170b282e2313776b8521c4627abc2ca4388c4e8635948711898cf5a0c0e2313,0xbb80ae6062313a25783a0c46279d02d81988c4c6b8494335189c145d5c05a313d40aecc0c4627ae15b98188c4f0ae8ce029191e741168712323ba8220763462745034d4c68c4f5a0306b89191da08d1d11a31316bd81a234627857aca4468c4c50f59488d189d17518431a313d751598234627abd4530468c4e8d856608d189e1ad0cc11a313c25b0505b462605374b1868c4f096042b2d195dd2cc2961a313c0d810ae3465744d4314c68c4c63605630d1958c65d4461a313,0xeb7610d0e2313a25c0ba1c46279d025819a8c4c6b8594331189c146adc06a313b40983acc462634af0b0168c4f0d6c7488d1898c2d8e911a313a2e8c0a6346274510635c68c4e8d58a608d189e1ab14c11a313ce822d81c46278518494ba8c4c6b856e611189eb40701ae2313a2e15b384462768c2b87088c4f58056ce11189e1736298123239ae020acd4627ad01c15988c4ed18573031189eb00ade062313c2e6c580a46479d805a1988c4c5b8382b31189d170ade062313,0xeaf4a290e2313a1eb0521c462783d05a4388c4c3d2ea0871189d746160662313a288c6acc4627457a819988c4e8d5b16031189ea04ace0e2313a2c6c6a0c462786b63a4388c4e8ba062971189d1ad00b8e2313d4ea2b81c46276ed0174388c4f0d58a6071189877012c2ea313c28c2ca5c46270503576168c4e0a05d4c6d189c170d5981a313b7010635c462634b5d06068c4ebb00c0d71189c170d442ea3138291ab81d46262cc291ab88c4f0b36b4871189e146b282e2313,0xda3080bae23131ab9682c446274518466b88c4e8a04ce971189dd431416a2323b41136a1c462768c0175a88c8f0d4d8e8711898a2dd182e2313d45d6161c46276823474388c4c5a660e871189e740968662313ba80e074c46277502c05b88c4ed0338e831189da04c1d66231316c783a0c46275d18580b88c4ee070b0671189d174618a62313a288c635c4627457a807388c4e838562c71189d1ab629822313740d5e3044627458d8c6888c4e8ba518171189d7ae8290e2313,0xd140d1ca5a31382e1a334346278518485d68c4e5045d5c0d189db80d31a1a313835d4170346272d184a3168c4f61455602d191db80d3505a3131a5ae880b46279d025b0328c4c6b8592865189c146aeb80a313c2c15d6214627281abba028c4ed02681d651898b06ad894a3131727a87014647051abac428c4e503577085189da04d0374a313160d5b16146262e4f50c428c8f3a0896871189dd430e0362313ae81ac0cc4627ad02306b88c4eea18b0171189da18d61622313,0xda308216ea3137601abc44462706b9d05888c4e6b80b0565189e160ac58ca3131ac02bae1462728c3576028c4ed18410d6d189bb00d5e80a313835ce830346277580460d68c4e0a06aec2d189c170d5981a313c2c22d623462728c35a6068c4c5983a44ad189bb00d7181a313cec025a1946278582ba2328c4e0b86adc05189e16615d10a313b701207594626ec0357a028c4e897381d05189c170d5c0ca313c2cc2d11946262cc1d12b28c4dd806ba065189cd4115d11a313,0x51233a0896c0d189ac46146164a5a3135888281ab76146271230502bd4c68c4d5220b86ad981189a24616115d6223134c89461aba604626b1168c2085d68c4d321d806af181189ac441ae7417023138281ab74c46270502bd4b88c4e0b86ad911189ca30d5d222313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf22 : Safe 1 [3968,2144,2072,1104,1060,584,530,304] :=
  runRoot_sound 1 (pr := [0x400003401448001a00a24000199100ccc880610000008800000440000020010000004800000240000010020044239002211c801108e400000120000009000000400801108e4008847200442390000004800000240000010802200c8c0512008803]) (cr := [0xea0eaac0dc31314dd4441b86278522d11370c4f6aa87602e189b150d4435c3137721a982b8627a839570570c4f5085063ae189bd40a0c55c31377217182b8627a8d53b0170c4c51aaae02e189ea3555c05c3131751444cb86278516871170c4eea36ad02e189ea0ea9c15c313746a1086b8627a83aa70570c4e8235d10ae189d070ce215c313141bb382b862601cae61570caf0382625ae189d1704c435c313c0e08396b86260ea2889d70c4f022d0e2ae189dcb078c15c313,0x3a862c61530c4e8636615a6189e0f0898b4c313c284c58e9862783a2215d30c4c3b8441da6189877262c14c313c1d118aa986261dd98a8530c4d12350754ec0e189aa4516e09885c313548170d533038626891a83aaae070c4e12053a8a226e189c246148b4389c313c88daaa1d303862745b8260c70c4c5c354c88e1898a7514469c31314eb838138627b5543a4470c4f50754e88e189ea0eaab11c31314ea284e3862629d7068470c4f0a45a1a8e1898b86a9c05c313,0xe1684c570c31315dc2215986262bb9314430c4c577662846189e15e098b0c313c2ba10ae186262bb820ec30c4c577315086189e15d0c550c313c2d0988e986278574441d30c4c5772620a6189e15d11854c31315dd984298627b0b62a4370c4ee3a85606e189814d9854dc3131754c5819862785c2262b30c4f0b4442b661898b70883acc31316e4c5819862785a2315330c4c5bb315066189ea1eb1314c313d40a988e98627a862c41d30c4e8635898a6189d0c64c4b4c313,0x23675830550c4eea1c788aa1898d5d60c1543131a8d5d05a86263516831b50c4c6a2e7486a189e16b1710d4313dad0e521a862635ae830350c4c5c2cd416a189ed68b8b0d4313158b3521a862743166a4350c4ee744d486a1898badc0b0d4313170b1505b862776a8530370c4eec2c5486e189eba87a90d4313bb5a3161a8626a11857844c530c4d6230b4262c66189a84615d110acc31350815dc220e98626b102bb9316030c4dc230ae88c546189b840aeecc540c313,0xe1751582d4313158d55223862629d4511b50c4c53ae0e06a189ed686e9114313a2e1588ca86262b1ac54170c4c5d9d6202a189ed6871d05431317575880a86263516560b50c4c6a2cac86a189d1859a90d4313dad11d21a862635b5830350c4c51ac5486e1898ba8744654313173b8380a862775c23a4350c4c57750e02a189ea350c3354313b460198ea862741d4311d50c4e8d98660aa189e0ea10155c32ba3061996a862786a1d60d50c4e8c2b063aa18983a8744754313,0x22e15aa0c70c4eed50a588e189dd856a911c313d750f5213862776b462c270c4c6bab5a82e189ddaa17305c313b86ad52238627a815d05470c4eed68c508e1898d755a911c313170aa86638627761552c470c4ee1aaa588e189ea05a0b51c313d751a94238627a2185d43ac150c4e6228b8560c6a189a840ac6b1521c31384814ea1d11a86273102eceb06050c4f4236b438e90a189cc40babac1814313a2e1582e2862629d43a1c50c4c5d9d6088a1898babac1114313,0xdce89aa05c31315dd4440b862785a150e170c4ee162d582e1898c3555c05c313bb50ab80b862635a2871170c4eea26ad02e189ea18a8195c313b83b1622b8627701aa10d70c4f6010665ae189e0c6a8c15c313b461032ab8626c6a1831550cae8c10665ae189e0e854195c3131988b036b862635c1510d70c4f3b82065ae18981aca1955c313ce897142b862770c2aa0b70c4c6bab5a90e1898b858a865c313bb0b152c3862770d5aa6070c4f502ca0b4e189eba87a941c313,0xeba86ac05c31316bc2c40b8627a815d11170c4f5a1cd502e1898b5e16205c313a1dc1032b862781c1a12d70c4e8b83421ae189e14214c75c3131ab42982b862783a20a5570c4ebb84c50ae189835e16215c313c2ba15063862770762d4870c4c6b705442e1898cc6aa981c313b9ea15303862605d650ca70c4ee744d4a0e189dc1d8b505c313dad54380b862773d42b0170c4c0baca1a2e1898baaa1c05c313c2ba1510b8627b5aa870170c4c66355602e189817594345c313,
0xd18562266c313a1a1a88cd86261ada88c1b0c4f06c6a2236189d7708f206c3130ddd4440d86274577040c70c4f50756ac0e189d16e0d085c313c2d08531b86262917356070c4c5d9d0620e189e15d10529c313b9dc25283862629af0b1070c4f50f55488e189d17074231c313b760d1a23862783a3528470c4f0ae814a8e189ed6874a11c313d41c1512b8627aec1ab0570c4f0383425ae189ea0874455c313c0e0f056b86262bd4188570c4f502b5442e189ea356ac05c313,0xea0ea9c0ec313746a1085d8627a83aa703b0c4e8235d1076189d070ce20ec313141bb381d862601cae613b0cadd18558336189ea3569c06c313d46ad380d862740d62cc1b0c4e81960e3361898a2e79c06c313c30ad888d8657406b0729b0c4d8d705417618981ae8a82ec313a2e0d310d862783a2214bb0c4c1d43a2276189e0e88c52ac313aee11e285862786a1d60ab0c4e8c2b0635618983a87446ac3131b3ac18158627750e3c42b0c4c1af316056189d0ee09886c313,0xdc750ab81c313029b30ad38627b5a23a5070c4edc345702e189e1458ae05c31302eb18a8b862629b98a8470c4d8ba858566189e168ca88cc313146ad5701862785a3216330c4c5d43a2266189816b98568c313bae11d283862628d5aac430c4c5d43a23461898b72c2b10c313bae11d21386262d6b0ac430c4dd1b508176189ea0ead382c313740d620cd8627a8153063b0c4f507569c16189d0c6b1162c313a08c8671d862628dab660b0c4d8d5060c56195d19841996c313,0xe15d110acc31314ea1d09c86262ead316030c4f0ae88c5461898a6bcc5424313c29c1312b862745b8262170c4c5c354cc0e189e14e08395c31314ea2889b86278522d0e270c4ee77074a12189b175c150cc313a2e1588998626291734e0b0c4f0ae8881761898bb3ac440c313a2ec1b111862773b8475030c4c535e622161898b86a9c0cc31362ec10959862629b98883b0c4f0a6862276189dcee0ea10c313c29a13163862745c2561170c4edd844cd0e189ec2d8a961c313,0xa843175c1505c31350802eba2a0b8626a9145b834c430c4d120522e69d82189a84615d110a5c31384814ea1d1138626e118574462950c4dc22e7708e942189d16e0d3064313c2d098a5c8626291734e890c4c53a87446a1898bab4c5224313b9dc23a42862629af316050c4c0bae8a866189e1684c58cc313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf23 : Safe 1 [3968,2144,2072,1104,1060,584,530,296] :=
  runRoot_sound 1 (pr := [0x10000d00512006802890001000000880000044000002200000100100000048000002400000120000008004000001200000090000004800000200100000048000002400000120000008888806444403]) (cr := [0xdc0610bb5332302ab5460e66463096a0e14ccaf602aa1c29995e025423c5332bd40b6068c6627461540e94cc8c0a55a9899991ec15143323313c81a056a46657a8340ad48cc4e8b5005a999918196d2912b313a14170665662741430ae4acc4c6506a5895989d060c2b52b3131961296256626052ad8c2ccc8c5ca815991989dd6e08b123313035a296a4662635b842858cc4c0a55518b9991ec10a23363313daa16162c6626354297858cc4e6140a5ab19898d70d0a163313,0x3b0a18a548cc4c5c0295aa5991b24014ab54633323c88d82a288cc6626a9175b828588cc4da23615010bb1989b440d5514bc23313708985a052d466265a035b858508cc4f60a8a2171989dd6e0a10e33131aaa29634662635b858428cc4c0a55aa079991ec2a021ae33131aea2941c662730b40a538cc4eeb7051831989ec2a023a633131aaa2bc0c662730b40ad18cc4c6b70b10319898d045ab15332bd8895662a6657b4010c654ccaf4022c58a99958d0454b15332b,0xcc2d0c5463313c2d01468e66471021dc158ccac638441cb59898d4276115332314ad6062a664605a9eb014cc8e202bb82319958d8588386b313940af508c66262abac0c14cc8f61557508599185750ab10b323a86a18aa1664768d031542cc4c5d4055a8599181756a510b313d7550562166262ed42a242cc4c6d43560859898bb512850b3131b5d284216627b0aabb022cc8c58a8a5899989812d0ee50b3131750256916647b0a9d5052cc8c5884a58b9989e16860ab23313,0x1ba5b8162266262e54314a8cc8c58a8a58d1989816c0f195331312ea1d222662635a352128cc8f0883c29b19898b10d4b163313a2e0e8322662625a362c44cc4c4b83948a99898d465485633238c8d8555d50166471102c544a58ccc4d3220d70681b1989e64616c0c15633138c8985a18a5466273102ea0295a2cc8c58a894879989e16c0c1aa3313175014a996647b0aad5032cc8e0d7040d71989e16c00aae3313985a0529c66262c544ac1ccc4e0d7068531989e16c0c2a63313,0x8b151a90e331312d83621a662635a02b918cc8f08a8c2971989d1741418d331312ea11c1c662625d44a434cc4c58a8d5831989d1740e885331312d83660a662625d439414cc4f0b4615a31991e40474435332bc808e832a6657a811d3054cc4ee02310da9989eba510b153313a30aee10a66262e1650e14cc4e8c2bd05299898b2dd03053313c8095d062665635b052c44cc4c6b6074889989eba5a0b113313a30aec06266262aa352c48cc4c6d05a58899898b70729113313,0x1c251a868c662625c1ca81acc4f0a30ae235991ea0556065332302ad5460d664630ad61294cc8e81720e5299918d68b03463313c05d6068a664770b4205c4cc8f616b54889991d430b43313323cadc2962266463515d2844cc8e838515a899918a6ea131133231aa0252e5662605cd4a44acc4f041e161959898a83b8c12b3131a87290a56627aa0c5334acc4f22308a878531989b440b151a9623313ac8a2e81d0626626e1025b06c584cc4e3204ba872909989e640d68ca90a3323,0xe150b6065332302abac60a66462e9420e1acc4f502ca1a31989e015d0346b323165d0340d6627a8c2a05cacc4c0b6358895989e18568432b313c3040b9656627b01a82d4acc4c5b03c5095989e03205cb2b313c25a1505c662605c9d508acc8e8c85a2331989d17074152331312d1b1684662746a1e0628cc4c4b8394a15989817275406b3231621a981d662625a362838cc4f0946a0a719898b8052b46b323c25a150cc66262c435701acc4e8b83a14319898968d9a063313,0xe026b4b0a33131750e5214662634ab50438cc4ee085b03319898aa8d5c063313b76a1070c66263682d6818cc4ee02b82a319898ba872a063313ba5b8340c662784aa8a0b8cc4c0b9576109991ea15105663313162a29784662605b0645cacc4c69687485198989750e942331314d1a50d2664605cad8434cc8ed0b01a971989816c18a8eb3131a5a2909c662625d452838cc4ee050b03a9991d190744353323b720f182a6646341152c54ccaee083065a9991d04682b553323,
0x8b2eb0308b313c85a80a5c664605caba888cc8c5cb082b31989856a1a9623323a86a18a546647b0b4405a8cc4e8b9060d519918a68ca86a332302e56a21c6647b050054b8ccaea1a814a71991da340294e3313a2e401a9c66462e1aea118cc8c0aaea9831991e40594346332b1aca2868c66262e5450d18cc8c59750d031989dc10b602e331302ead4a4466274615d8118cc4edda840b919898da0b4b423313b80ae035466262ea1ca508cc4e8c2bb01519898aa89710e3313,0xe12c1a868b31312ea1ca81662785a30ae22cc8e8ba0a1465989d12d0868cb31312ea16819662784b441932cc4c4ba8950659898b88dac0ab3230a85ae8c5664629d02a1cacc4f2044b03559958c5098572b3130a85ac2c56647810b581aacc8f2044b02759958a709428eb3130a85ac21d6646299ac083acc4c5c35d60459918155d5460b323174a150e166279016581a2ccac642cc2b859898d6516068b313c02bac0d166462e942a232cc4c642cc2c65989e015d604cb323,0x1688a2543505c6626e1025b06c5a0cc4dc230960d4169989c6409750e5283313172c20b0b66262c546a588cc4e8ba074189989896c1b161331312ea1ca42662629a329426cc8c0b95754059918b151a981b313a25435063662625b06c506cc4f0960d414d9898ba80a568b32302e56a84366462c540d616cc4e8ba0a0a8d989d12d081d1b31312ea11d03662784b440726cc4c4ba894a0d989d12ac2c0cb313162a35701662745d03a142cc4e8950d4385989896c1b340b313,0x1888a2558580b662719005cabaa10cc8ea205cb082c65989d6451740e82a3313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf24 : Safe 1 [3968,2144,2072,1104,1060,584,530,290] :=
  runRoot_sound 1 (pr := [0x100340144802000001100000088000004400000220000010020000009000000480000024000001200000080080000024000001200000090000004800000200200000090000004800000240000012000000800800000240000012000000900000048000002ccd00100000048000002400000120000009000000599a,0x8000680289]) (cr := [0x8af0b2a063313a35b0340c662785794a458cc4c6a80ba1b1989eaf054c16331317201996c662745c206558cc4e8784055b1989e17552b063313146aa560c6627aea157018cc4e842dce031989d168833463313170b2b40c6626357aa8458cc4c50f5508b19898a28da236331317511942c66263541831d94c4c51858cab19898af0b0a16331317011956c6627857aaa448cc4c50f554891989d145d82323313d6ac19a24662745d406548cc4c5785a5091989d1ad0ca123313,0x14c8143d54a446627191451768118cc4d32357a854c11989e445190b59823313948a2ea2065466271902bc2ca508cc4e8a2ed01519898b50d59123313d5ea1522466274642d6448cc4c578594851989d1ad8190a3313143d54a0c66262d4357018cc4f57a856031989d190b5c063313a2ea2068c662746b606818cc4c50f2948b1989dc10a34363313c1e08196c66274642b3058cc4c5184acab19898af094a163313c2bd54a0c66262d4357018cc4e8c85ae031989d175103463313,0xdc18c0ab63313c35353a1c464628daa60b88c8edc704e871191d181aea0e2323a01d5d09c46462d2b074388c8e8c1619d31989dd40883a63313b80b2b40c662775020ad18cc4ee1840d531989dc0615aa633130c6c162eca62630362ac58cc4c61ac541b19898c3560a76531300dd1316c6626306253958cc4c6744a50b19898ceea0a163313a306b03746627450d406e8cc4e8a35881d1989d182ac8ba3313a28d616346627406ac22e8cc4e80f2a45d1989a64615eaa5223313,0x3111460d618d8cc4d122ea08883b1989a645d46110a63313988bb01432ac66279917062ca508cc4e922ea0882b51989d645c1e1015633138c8b831852ac66277518440d8cc4eec050cd51989dc18b290a3313b83c20354662770630a6a8cc4eea0888571989dd80a1aa63313b8316540c6627750441538cc4ee0c615531989dd41083b23313ba8c10a6466277062d2848cc4eea0815a91989dc1e00ab23313a306b0d4c6627760282ab8cc4eea0883271989dc1e102a63313,0xe02e6a88cc313035d1511966277082c0d52cc4c6b44b1065989d11ac1d06c313d7009c15986262e16b0a330c4ee02d8d066189dc04a1a8ce31316e0e889986262ec1c0ab30c4eba3042b86189dd40883b0b313b40d13a21662775020ad42cc4ee1840d585989dc0615ab0b313b860a0761662745c140ec2cc4e8a1e15386189ba3357410d313a35103aa166262e15d28470c4e616841ca59898c2d8a314b313a05cd5119862770828ad42cc4c6b43950661898b5ac250cc313,0x3708c51942cc4c5ba871066189d1ab4250cc313448985a150e1662689030b62b182cc4d123017355886189a24016e8a314b313448035d13a2166270917082c15a2cc4f1206b44b1a05989d628c858cc313c25190761662784a32ac42cc4c6b44b18459898b5ad0314c313185b15819662605ba282b2cc4c0d744c4a5989dc20b054cb31316b5a0a19862630b558c42cc4f0172ac466189816e518b0b313035c9d12166274097075330c4c6b458d066189cc2d0a88cb313,0x819dca890b313b84a0629b86263534588370c4f5d004c5661898b80b5a8cc313ba016b41986262e82eac330c4c581678566189eb0615aacc313985a15119662780b9aa2170c4c0d7454465989dc20b064cb3131ad0ec40b8627446b074530c4eba30a8386189d1464c872c313ba8620ca16627707840ac2cc4ee0c605595989dc1e0a0b0b313a30b035616627a815a38470c4e8ce882a859898ba86ea10c313a35b03421662730ae84252cc4f017511366189d02dcd08cc313,0x34578282c2cc4e8c2c0d585989dc0574270c313d40ad3c21862745d440d42cc4e8d6c0d0859898c2bb1414b313145d604d98627708c51542cc4c6d5a82866189a644c2ba1510b313b88c05d5889986268918037354470c4d3200cee8a885989c645c23160c8b313d4816ea1b8818626a1144ad60e830c4f017562346189ea1d1908cc313a23a32a2166262dd4370230c4e895ac18a6189e02eac270c313033ba21296627708c58162cc4e895ac2866189e00dca88dc313,
0x18c8b8462c1516626b1036ad382830c4c517570346189e11d190b0b313c23a32a21662636ad380530c4c615d56085989815dca0b0b31302bb95121662770940cd330c4f016a703a6189815dd1094b313b8462c0a9662776ad094170c4ee045b106e1898a368a88cd313806b3029ba62744b7028370c4c616c56065989816e8a0acb31302dd1511966277082c1532cc4c6cd3828a6189dd43110b0b313a28c9d0e18627686345442cc4eea1882a85989dc18c2ab0b313,0x1185354625662780b7280cacc4e8193a44ae189e026a194ec3131abc21423a62700d72063d4c4e0d44a117a989e02dc888ec313806b0169ea62706ba5283d4c4e89682d07a189cc2d08386b313185b1460d662628ced0a170c4ee10515a319898d6872a05c31316b584a0b862786b5aa4470c4c616b5488e189d18574231c313a30a314e3862745cc0a5470c4c6b43a508e1898b9dc0a11c3134c8185762b01662771028bab81330c4d3200aee8a0a5989a64015dd1510b313,0xdc3081aa63313b80c2b54c66277078280d8cc4e8af0501b1989d145da0463313b80ae829c8627a815a67090c4e8ba8819519898ba86e9424313a28bb405466274616066a8cc4ee02ba0b52189e0f0aa90e43131ad0dd214862746b606428cc4ee0f050531989d18580aae3313d40ad1c1c862745d440d18cc4c5d4375032189d1ad81a063313985742065662630a6c518acc4f016e8a0359898a3554c0dc313a05b9a22386277084515a8cc4c5ba870a0e1898dab501a1c313,0xcc2d0a870b313185b158c1662780b9aac430c4c0b74518a5989816e8ab10b313b84160ad1662635a258d02cc4eb14642c66189e128c83b0b313a25196621662635a258c22cc4c5ad6818a6189d7461502e4313ba82220ec6627751844298cc4e8a3274872189da08d13a23313ba8220ad46627707840558cc4ee0c614ab1989d746cb10e4313ae8c10a5c862768c2e28390c4eba3014a72189d00ab98ae4313ae8c10acc8627750220e98cc4ed0344e831989dd4082b463313,0x8c29aac623313c05b9580c662780372ac470c4c0a6e518b1989814dcab123313b84a066538626353458d070c4e615d0a885989e02eac44cc313c01b9aa238626053745846cc4ee108b064d9898b750dc40c313a256b0741862758b850a330c4c0a6e5848d989ea260c54cc3131a9a1c41d862700d5560c74c4e0174ac22e989d02ad5911c313b8116c683862630aa52c474c4e01acc0b4e989c1ae8e941d313b8512c40bc62628da2a2174c4e8a0e7284d191c1ad60a11d313,0xa644c2ba15063313448185362b18662699180b745602cc4d123006e6ab12189a24014dd1462b313448029ba2ac466270917084582b4cc4f5205ba86e142189ea25190a63313145d5c05a8627a874640c70c4f08e8c81b1989d10d19662331316ea1b842862636ad3808b0c4c614d8ac0d9898a354e90e4313029ba282b6626053745446cc4ee108b054d9898dab4e0a0c313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf25 : Safe 1 [3968,2144,2072,1104,1060,584,530,289] :=
  runRoot_sound 1 (pr := [0x10000d0051200680289080000044000002200000110000008800000440000020080000024000001200000090000004800000240000010020000009000000480000024000001200000090000004008000002400000120000009000000480000024000001002000000900000048000002400000120000009000000599a]) (cr := [0xd184b422e3313a3542981c662740d283538cc4c6b60a5071989e1ad8d5063313c28aa88cc662746ad0b018cc4c5ba0742319898bac0ea063313c3568580c662786b62a438cc4e8c25a1171989d1740294e3313d7216981c662635aa83038cc4f0d66548719898c2c6a9163313a3542981c662745980a538cc4c5d05a50719898d2ea0a0e33131b5b1a22c662630b634458cc4c5a26790b19898bac18a16331317068896c66262e11dc458cc4c5d60650b19898ba3c0a163313,0x370c1c0ac2cc4e811ab8585989d184686b0b313a2e810d61662745686b042cc4e8d181aa859898d6074a12b313a23a314256626a1186b635488cc4d420616c6a911989e845184ae8463313b08a3094629c6626b1146ad0a608cc4ec228ba302951989e840bac0e94233135881ad6a830466274612ba0a8cc4e8c2518b51989d1ab42912331317581d214662635ad50448cc4c616c6a831989ea28544663313a3568580c66262dd18a118cc4c6b5aa20319898c2d8a90e3313,0xa240d2b58580b313b8615d111662785b10a4370c4c6b60728459898d2b58510b313145b1a831662785b10ac170c4e8125632a59898d2b58414b313146b15819662770c2d0a32cc4e8950d6065989dc20a1d4cc3131ad82541966279896041e34c4e81a3a84a5989e16c40b15c313a04998ca9662635b038852cc4f095a1a0a5989cb850a88cb31317096851966272e02d1132cc4c5c34815659898b65c220cb313bb011a1616627751a35842cc4ed198b9085989d144cee10b313,0x1c30b69623862706bad28478c4c5d02c352e189eb85102a5c313d7402868b8627ad1440b170c4f58060d52e1898ba0cb0a5c313d4513054b8627ad0250d170c4f5144a162e1898b36a1a05c313196bad223464780baaa0c68c8f0a0d5588d191ddae08d11a323c05b4b0a3464785daaa4470c4ee185a118e189dd80a0b51c313d76169423862785b4168470c4d123312c08666989a240a2d8d4c0b313848d460ed0a16626b1185b10a5870c4f122812563545989e240d6c0e540b313,0x1a029a911d662784a8330574c4ee1050ea2e1898d7512a063313ba868036466277508314c8cc4ed0f0a5091989dd43141523313b81c18564662618baaa4470c4eb185a118e189d1750ca11c313af0141aa386261db8528470c4d32201adc818e989d644170d3045d3134c8c05b32223a627a1100d6c05a78c4cb420d7594a0f189cc4512ea0b41c31382e1a6053a62780b66c6274c4e0d759484f189d12ea0b09c313806b6029bc62744ba828370c4e0c2e5818e989d1a8c8d11c313,0x1bb011a14c662740b30a998cc4e8d5a16031989d19ca0546331317581d40c662743970a818cc4d32031ad8a10e989a64462dc1085d313c88a0651d2256626b1184b5066074c4e620612d1594e189ba40d5ea214233138c5b82063a626287a0a62acc4f096a0c88e9898d5ea210a33130c6b6280ba62784b5070174c4c612d15a2e189d0328e886b313c25a8181ba62630968a5370c4c6af511031989c146aa82e3313835191a1c66270616d2c398c4e8d6e8507198986358a115d313,0xd1468a90e3313b46cc52846627750c580a8cc4e8194ac8b1989dc1c029563313a28ca035c6627451a540b8cc4ed1b0a5071989d1419ae0e3313b81c2855c6627760234298cc4eea1080d71989da3414a0e3313ba816029c6627405ac22b8cc4ee100a5571989dd808d0363313ba811a06c66274612ba118cc4e8c2518a71989d1ab429823313a2e8c0a5466262eb03a508cc4e8b1d18a11989d184ae82a3313a309462d4662745ce8c428cc4c6b6074851989d163a310a3313,0xd026958a8b31316eb03881662744b9a0e830c4c617415465989d13542c0cb313cc4d40a9986262dd608832cc4e01aab418d989c02eb2845b313a05535223662700d6c05a78c4e8d6e90a0d989d12ea0b41c313a282b4a13664706b682846cc4f312c081769898a2dd1421b313a0599aa21662785b10a5870c4e8126a294d9898b6e12141b3131a56b0b01662630d03a62acc4f0b62170661898b6e12109b3131a56b0a216627760d400d8cc4eea1a101b1989d14695a063313,
0x2b1028d62a606cc4d522816ccd111989ac4615d8852c4313d08a04d1d14a6627a902dd6070a0cc4d6220bab42981989862dc22c5c313945a1605c662630ba074c4cc4f0aec4290e1898b7581c21331382ead0a44662628bac6a02cc4c51ac54871989e15d88560c313a04d1d151662705d5a1602cc4c518d8ac0d9898a25c1585b313a05b32223662744d50a606cc4c612d1594e1898b7582141b313cc4b60419a62728b851132cc4e816ccd085989e15d88162c313,0x2a119896c08174c4d52051758d421989ac40a25c1ab0b313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf26 : Safe 1 [3968,2144,2072,1104,1060,584,530,276] :=
  runRoot_sound 1 (pr := [0x20001a00a241000000880000044000002200000110000008800000440000020100000048000002400000120000009000000480000024000001004000001200000090000004800000240000012000000900000040460289]) (cr := [0xd1ab4c414c313d4095ac0b86274672861530c4e872e610a6189d032b418dc313a2eb0141b862746d0528370c4eea0580a6e189877512a0cc313c35b13a19862746b420e330c4ee025ad066189d1ac1834cc313d7215d819862745d6068330c4eb085b03c6189d015d856cc313a2ecc541986276899ad4170c4e8d2862a661898ab0b2b0cc313a25cc5419862636b634c530c4c6a2a623a61898b98d5074c313036aa30e986262e19d8c530c4c5d606d0a61898d6bd1a14c313,0x385b602c350c4e8d03a0baa189d1ad6310d4313c3415521b86263581ba4550c4e896b1886a1898bac60335431317562322a862635b0305d50c4c6b4098baa1898d6c0d915431317302336a86271115e085b0330c4f422816662a66189c44501abb0acc313588a35698b018626a11a812b47070c4dc228ce50c546189e840bac0dd40c313708a1cb98a81862740b3315a30c4e8d5a62886189ea04ad119c31317581ba1186274397314230c4e8166613a6189d01abb074c313,0x2357a0681b0c4f4228c257582a189d845184ac62d4313d08b8095d05a862761145ceb18850c4d42307a0aa90e189e840d6c0dd214313b08a2c758c4286274612b19950c4ee0257432a189d173ac6054313c1e82aa0b8627458eb18150c4e8c25ac16a189dc04b416d4313dad12b21a8627b012d64350c4c6b607486a189d034ac6654313a2e758c0a862773b3054170c4c6b606e82a189d0e5ac6054313a3096b05a862785b36a4350c4ee025a586a189ebb0ae90d4313,0xd18568570c313a354c52238626e8b9ab8430c4c55857488e189d12d63109c3131b5b1a645862630b634c8b0c4c5a2679a161898bac0f142c31316b43621d862629d43423b0c4c0daa858761898b44cf322c31317581b28586261ed54058b0c4c616c4c8761898745cb40ec3131a915311d862629d4211bb0c4c5c13225761898b44d990ec3131ad81941d862635cea8c1b0c4c519d518361898d7508666c3131750d08cd862628da0699b0c4c5d9d998361898b7071a06c313,0xd1ab4c580c313d4095a38386274672862a30c4c5d606ea06189d0e5cc540c3130f5a151198627b5a9d10330c4d8da85606618987ad1284cc3130eea25419862786b6274870c4e8c25ac22e189d1ad08171c313d4ea1570386277012d2d070c4e8ba06294e189eb90ae981c3131b5a1510b8627aed42b0170c4f502e5602e1898dac0e845c3131ad4e880b862758c2a83330c4ee14650566189d015d81adc313a30ad0b198626e8b9aba030c4e8b306294e1898ab0b2961c313,0x14c8740d5ac60862761145d1862950c4f4205d606e942189d184aeb054313a30958c5a862768c2b40b90c4e8d5a62912189ba06ad622431317581ba428627458eb18850c4eec10b6066189d144cc54cc313a0357605d862768c2b42330c4e8d5a62c06189ba06ad680c313a2e8c31518627468f315030c4c616c4e90e189d184b5845c313a06568663862768c2a06370c4e8da0aca0e189dd40b0329c3131ad81d28386275e085b0330c4e816662a66189d01abb0acc313,0xc44578216c05c313888bb042d80b8627a114612bac230c4e22280d5d81ae189aa45a30ad031c313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf27 : Safe 1 [3968,2144,2072,1104,1060,584,530,273] :=
  runRoot_sound 1 (pr := [0x40020000011000000880000044000002200000110000008800000440000020200000090000004800000240000012000000900000048000002400000101180a2404000001200000090000004800000240000012000000900000048000002]) (cr := [0xb245620c2b54c313b40ce2629862768130ada30c4ee0256c546189d620c2ba8c313ba80e215986277519c54330c4ed0338a866189da04c2a6cc313ba8620a99862758830aab30c4eea0341d86189dd466ab10c313b40cd3a2186276818569c30c4eea1815a86189d014b98acc313ae8d020e986277519c4c530c4ed0260d3a6189dd4310354c313b868185598627588306ad30c4c5d46ac266191ea80b434cc323b8096b41986262eb060d330c4c5b9062a661918b65c1a0cc313,0x35d1b458170c4e8a32a1e2e189da3097205c313b46c3340b86275d1a015170c4eea0eab06e189da3618a0dc313a28d2e21b8627703a00ab70c4f01754c16a191ea2ea8b0d4323b41193a1a86478506aac350c8eed704686a191dd4689e05c313ba8d53c0b862768132d4170c4ed183b902e189d144cee05c313a0297314b86268915d1a042b30c4d122ea03883a6189a245d4671560c313448b40ce2741862749168130ad330c4e922ea1882b46189d245c3071854c313,0x3421b515170c8ee1469502e189d146d1d05c313a0689d14b86275d1a042b30c4eea03883a6189dd4671560c313b40ce2741862768130ad330c4eea1882b46189dc3071854c313ac41856a986276819c4c530c4ed02615b46189dc04ad8a8c313ac418575186269915d1b458870c4d322ba340852e189a245d41d53c1c313cc8b4612e283862729168d8665070c4eb22ba340294e189e24500a97315c313ba8d00653862768c25c4270c4ed1b0cc84e189dc08958a9c313,0xda18d6260c313b43d03a818627450de9a830c4ee0e042ba6189d746d1621c313ae8d0214b8627750754f070c4ed184b8a0e189da3619941c313ae8d00a538627402a5cc570c4eba3095066189d1468990ec313ba83ab583862768d98650b0c4e8a3671916189d01ad6314c313b838102ed86275d190073b0c4ed1b065076189d7468014ec313a035ab1618627460540f570c4e8c04b5a2e189d08616969c323b8112d6838627451b474870c4e81968c8ae189d0344e915c313,0x2a915d184a8170c4d6228a18d1336189aa45740d620cc313588a28d13a4386268917507569e10c4d522d0c6b1162189cc45a3661d284313a88a28d9c748862759158da060ab0c4d622e0e042976189d740d6205c313a28d03a5a86276863588870c4ed1b30e90a189d630958354313b83803a6a8627450c689d30c4e8a344e866189d1431a2acc313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf28 : Safe 1 [3968,2144,2072,1104,1060,584,530,268] :=
  runRoot_sound 1 (pr := [0x40080000044000002200000110000008800000440000022000001100000088000004080000024000001200000090000004800000240000012000000900000048000002]) (cr := [0x1a3513052b26272e02ba1464c4c5d33a108c989a24562c190b1931344882dc221ab262689185b1417064c4d1218b708ae0c989e240d6b12c61131344882d6b0ac4262705b8442e64c4f0b62828cc989b16e11519931382d6b0a1c2627a8d050e344c4e0b704358c989e16a82e11931362dc15c23262635b058c344c4eb160c84ac989e16c50615931362dc22c2b262635ac4b0344c4e0b5ac18b09898b84b588d1313b8096c61a262745c250e344c4c5c34705689898b657840d1313,0xe02ccab119313d44a10763262744b8216364c4d89705ac0c989dc20b03a993131ad82c683262798b60423a4c4f01666a88c989ea250d0b19313c2d8a02c56626c4b835a0a4c4e8125cc5459898d6b12c41931382d6b0705262740b32623a4c4eb12843474989d12a6340e9313625c1681d262770903193a4c4c6b58b108c989cb8509d11931317096b0a326262e942a1c64c4ee025b1a0c989d170943519313d7011c15326262e1a381564c4c5d28584ac989da068a5199313,0x5123316c084ac989a240c2d7158c1313448c0599aac42626891a894341d84c4d12289706858c989a24312e0d6b01313708a049ab14a662789035ac4b1a04c4eb160c858c989816e11435b313c2d8a0a43662745b845886cc4c6b5896308989c16b585621313185ae2b032627a894341ca4c4e897068474989e16c50560b313625c1ad0526274093562a2cc4e0b5ac2c0c9898a3589d819313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf29 : Safe 1 [3968,2144,2072,1104,1060,584,530,266] :=
  runRoot_sound 1 (pr := [0x2010000008800000440000022000001100000088000004400000220000011000000880000041000000480000024000001200000090000004800000240000012000000900000048000002]) (cr := [0x196e1826216627ad0860ec2cc4e5b868ab05989db80d3340b31396e0260d166272e1846152cc4c5832958a5989cb4601ad0b31396e19562166276e0366842cc4e5b80c1a85989cb860c2b0b313a48c042b6162665759170a34b102cc4d32051b58a885989c24514159ca13323988835b58284662770a34b022cc4c614597445989c1adac10a3313c042b0b32665770a358842cc4c51b554485989d1414e5193323c042b612a665606354c254ccae8a0ace0a9991cb80cc2a63313,0x722201aab5831989b88402eb2b08b313a88a055356446626a1100d7440bacc4f122e044b6341989e440c2ab29623313d08806b6605a66266a146b7470a0cc4e0d4595829989d02d9b3313313b8112d8c2662630a2ca5c4cc4e8d6e8e109989d12eb01613313806ba206b662770225b106cc4c61559488d989c035b3029b313a25d602836627051aa7418cc4e0d464cd11989e185421763313b8112c685662630aad2c48cc4f0c2d94b11989d1adce1423313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf30 : Safe 1 [3968,2144,2072,1104,1060,584,530,265] :=
  runRoot_sound 1 (pr := [0x102000001100000088000004400000220000011000000880000044000002200000110000008800000420000009000000480000024000001200000090000004800000240000012000000900000048000002]) (cr := [0x116eb03702262744b9a818a4c4e5170ac2709898c25a1ab0b313c2bb140c1a626c4d706a0a4c4e8134ad854989d12e6a0a19313c01b32a2366263096854c6cc4f096aa0c0d989b135c15819313b84b00c53662635360b106cc4eb22b1741428c989a645626a10b19313588a26a98b032626990c4d7056064c4e32331351054c989e240d4d81c41d313ac5d05113262744d5314464c4d89ae0a88c9898d4d81c09d313ac4d4212b262744d5310564c4d89ae0a0ac989e626a20559313,0xa846625b02a19313988945c2b1132626891803666a88cc4d620612d0d531989ac4615d8a02c53134c8626b835602627a11409a56c544c4f5205bac0dc40989ac4512e6a0741313945c2b11a2627a8760c8464c4f0aec5010e989b175c2221d313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf31 : Safe 1 [3968,2144,2072,1104,1060,584,530,262] :=
  runRoot_sound 1 (pr := [0x4100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x14c80c5d62b08662699118d7042c2cc4d123006ccab11989ac40c25a15663313588025b82a636626990c4d7054c0cc4ec22e12c03329989e240d4d82c6833138c6b8214c662758ba0a0c4cc4c096e0a971989e12d543223313626b82a44662635360b184cc4c31758ac059898c25a1570b313025b82b19662784b550e02cc4d89ae0ac05989dc2580668b313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf32 : Safe 1 [3968,2144,2072,1104,1060,584,530,261] :=
  runRoot_sound 1 (pr := [0x42000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0xa640c2bae2b01313588146b13a438626b10309686ab84c4d620096e0d58c989ac4615d8a0ac13134c8626b835602627a11409a3ac544c4d6220bab4c580989ca2d09e0e131302bb8452b26278576282864c4d8bae1150c989c175698a21313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf33 : Safe 1 [3968,2144,2072,1104,1060,584,530,259] :=
  runRoot_sound 1 (pr := [0x440000022000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x15880c5b845616626a9128b4278170c4d52350ec19031989ac4015dc2286b313588c2bb141486626a10c5d708a90cc4f5205bac0dc21189ac44175698a44313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf34 : Safe 1 [3968,2144,2072,1104,1060,584,518,324] :=
  runRoot_sound 1 (pr := [0x200000000000aa47005501802a80c015406001551200111de000000022002280004400450002200228001100114000088008a2222488008a440045220022910011488008a8845]) (cr := [0xec2c75a14a323dab16342946461957598529c8ee16b01c451918aee803a8a323a3580dc13464768ac670228c8c52353284d3918d4562b88a32315d8067514647a812d68328c8c522e72845391e16a02b8ca323b8696a619464785b00ad328c8e81a5ad065191d1a8b1a0ca323142d6c619464785ac04e528c8c30f5aa0a5191e16c00e55a3231ac18d42b46460672a34568c8ee15809ca51918af401ab4a323d680c46a9464746831a8568c8f0ae00d5a5191da18d1a14a323,0x358d0046d68c8c57a008dad191e0d400eb5a323a1e0a1a2b4647b04182ed88c8f50c2358b1191aa45c2d60270a32370815dd006a94647291ad14311a28c8dc228d60c6a0d191e846a058eb40a323948b456346814646890291a952869c8c577401d45191d1ac18d09a323d40b1d611464768ac68c228c8f5a2809c651918a2e81aaca323d68a046994647a816568328c8ed1468d0651918a46aa505a723d45602b1946462dd006ab28c8ee17012a65191d17072a0ca323,0xd0e858d11a323d4056b20c4e477642d70129c8c60b5b0325391dd7051d04a723c02973a094e4745c1474129c8eb17400d4d1918aee801a9a323a1dc21a134647a8ac1ac288c8eb16018d4d1918aec031a9a323c1d801d534647a806d64289c8e8ba008d6d1918d74011ada323a02d6961c464745216a4389c8d8ba008dad1918634b5115a3230c2c6c22b56461d81634568c8c3a34a88ad191d0c695115a323a1858c22b5647851510dd88c8f5011ac8b1391e143443b62323,0x1588a1dc143434647911a808dac889c8d623515846b11191d0ea801d5a323a1dc1422b4647a808dac189c8f5158468711918aee802a5a323a1dc14a0b4647700abac188c8f5158458b1191d1aa019ae2323d4540335c4647a8a802eb88c8f5011ac8b1391ea2846b0e232316e80235b4647855003ab68c8e8b828686d191ec15359162723dab0a962c464758ba00a968c8f07540352d191d0ee08d11a323d4561560c464758b8046c68c8c577008d8d191e0ea00eb1a323,0x1d4316340d464776020559a8c8c6ae0153351918d4462b46a323a368054cd46474381ea81a8c8ed0c62d095191ea100e526a723a3021c54d4e47a8042761a9c8f50088ea35391d18112a66a72377400e54d4e477602035aa8c8ee0f006355191dc2b00b8aa32315e801755464743831ac2a8c8f50c1ae055191819618c72a32bc1e0118e5465781403b0ca9caf040876195395ec0306b52a32bc102298e54e56a1158ba008d68c8d4205774011ad191e4460ea801d5a323,0xe1453014ea723a0694b41d4646283a02aba9c8f601506395195ec156cc12a32bc085588654e563055b304a8caf602b05a951958c1565c12a32bc0540b8e546577602046ba8c8c6ae014a75191dc2b01172a32315e8032ad4647ad01885aa8c8e8da006a75191e15c00b56a323d6860239d464770ac0463a8c8f5a0310a751918a3460aaea323c2c14e41d4647857002aba8c8ed0c685075191dc2b01386a32315e80354d4647ad0188d1a8c8f0b02af035191e15c01aa6a323,0x8a16b0166a72314651834d4e4770c5e681aac8c619c21575191dd8042166ab23c2855884d4e47460ab301a9c8f0a458c235391ea02a0c66a72317070854d4e47a80ab301a9c8f0a15701353918a352e206a723c28a5310d4e478514c611a9c8c51a9813353918c33842a6a723a068cb40d5646283a30a9a9c8f034570155391d601c232aab23a311730554e474606b302a9c8e863185855591ea01acc0aa723068d5405d4e4628b8a303a9c8e8216c1975591dc34a8b0ea323,0xe16b01172a3230c3d6a3054646c6b0035aa8c8c618db0a15391819c28d62ab23c288c33554646187ad444a8c8c618db085539187606750aa323c0d0ab80d4e4635163650a8c8e8c46a9835391d0c3d5182a32316e1190d546474618d850a9c8f0a2885a75191da0685942a7230287a16ad464635163281a9c8f03454c435391e14589e06a723c0d16308d4e47850ac381a9c8f502c65035391814685aaea323a30d110cd5647461aa609a9c8e81a54c835391e144a5846a723,
0xd144c31a9a3231aac06363464740d2d2c268c8e8a469484d391e17535405a723c28a6a10b4e478514d81169c8e8161d502d391d148d2a05a723186a54a0b4e4748b8054c69c8e8ba009d2d191e16c00b55a323a291a94234e46285ad2c468c8e91405a98d391d17008bb1a3231ae011763464785a052d468c8e81ad2d08d1918a15b8b11a323146b5404b4e477216e84169c8c61ad4442d3918c35b0845a72302cd8d40b4e4602d7434169c8f614408d75191815cc314ea323,0xda0635c052723188d5c22a4e4635158ae148c8c576019d29191ea04b5a05a323148b9ca0a4e4780b0539d48c8f514066c691918b700ccad2323c2c00e75a4647b0a6b30549c8c3375870a93918b858356523231adc058ca464746b80b1948c8c522e66889391e145ae0252723bb0b5c20a4e474616b22149c8c61ad80b29391e025ce9052723186ae1a0a4e4748b8052969c8e8ba008bad191e16a02971a3231ae8022eb464785b00a5a68c8e81a5a5a0d1918a16b6161a323,0xda28c5c0d2323148d63a0a4e4770a2039d48c8f515806c691918b7400bad2323a2e10d61a4647b562970548c8c3366a70a9391dd8500d7123231ad6014e546462bb802ec48c8e8741d58891918a4631d152723c2856c04b4e4628d4d88169c8f0a29ac429391dd7086a05a723a2913540b4e4628d4c74149c8c5c2c18d691918d6e0298d23231a8ac52e246462bb00c5d48c8e8d7006c69191da06359812723148b9c3424e462e160c5d48c8c6a2b14c69191ea2860cad2323,0xb02cd8d40a723146a547414e4628d4d70229c8c51a9b0345391dd7070d08a7236059b1a114e4745c1c34229c8f0a29a8465391e1453604ca723bae0a52194e4740d0ea8329c8e8b82948653918a352a50ca723bb215c2294e47460ab22529c8e8c35842a53918c16b0174a72360694e4294e463059c34529c8eec2880d691918d6b8014ea323b85ac02e246462bba005d48c8e87603ab09191da2b18b812323148d4c7424e4746b8032b48c8f5a2805c69191ea2880ead2323,0xdd85011ae23231ad60529c46462bb8065588c8f016b14b51191d1ae00d4e2323b40c6b2844e462918a8e8a9c8eec2808bb1191e02d6294e2323d450c155c464628a2e29b88c8f5029ad0313918646ab116272315dc0354c464780b58ad188c8e8d4635071191ea0575a062323148c54a1d4e4770a0239d88c8c5b8065571191dc2818d4e2323c2b00e55c4647b0a6b28589c8c3372a70b1391e142b5c04a723146a6b8814e478514d4c429c8f0a29b18453918a353604ca723,0xea2b011b1a32316e8032ab464770b8086a68c8f0ae0072ad191ec2c35942a7230cabac3854e462dd0066a68c8f0ae00754d191d17070d09a323d8586b2154e47b562c2c2a8c8eec28815651918d6b8054ca323d68a182d4464746ba015328c8e87607aa05191da2b18b422323148d4a7444e4770a206ab28c8f5a2805a711918a2e81aaca323b4518b41c4646291aa74189c8ee1440b3a5191dc2e00d4e2323c2b806559464745c19a8388c8f6ac52d0b11918655d4e162723,0xdd851022ea323b85ac04634647ad14310a68c8c517460aad191e16c14e41a323b40d0d6814e4768ac685068c8c52352a315391dc2d60270a32315dd006a94647ad14311a28c8e8d60c6a0d191ea058eb40a323b456346814646291a952869c8ee1440caad191eb4501171a323145d032ab4647ad14085a68c8c517405aad191da0695940a723148d547414e462e15066568c8eec2810aad191dc2880ad5a323d4046b80d4e4770a1c28568c8c5235518a5391dc28811cea323,0x5422ec28811ad191e840d6b80529a323548b85ac045c4646e102bba00caa8c8e5235a2862169191b8451ae801a9a323b08b40d0d6504e46890291a951d09c8c6b5c029691918aee803352323a35d0035a464743b033a848c8ed03435909391da2b1a1612323]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf35 : Safe 1 [3968,2144,2072,1104,1060,584,518,322] :=
  runRoot_sound 1 (pr := [0x800000000002a91c01540600aa03005501800400000200040000010001000000488890002000000b334000400000166680008000002ccd666801119a0004000001666b33599a]) (cr := [0x81b5acc062713746ba980c4e262ea2885989c4c6c2ba60313898b9e00cae2313d4520585c4e276e01832b88c4f502916171389d3b6a440e271306d1a981c4e2786b752c388c4f0a2d06371189eb85d4b0e2313d5d1a981c46262e16970388c4f6b452e071189e230a332e2b13c3114665c562781c28ccb8ac4f0c0d19971589e16eb8b0e2313bb0b7161c462781a2b10d89c4f0b48621b138981ad6cc16231302dc7306c4e2786b4970589c4c5785318b11898af3074162313,0xea1d00c762313a1d18c62c46262ba362c588c4c5cc0a63b1189db800ccae2313d40a2b84c4e2628d41af388c4e8c282e5711898af0a7316231317601995c462768c0332b88c4c5c08ae1d1389ea2806c6e2313a3500c75c46262d1b1ac388c4c51b516331189ea1d02c662313d43a058cc462743d408e988c4e8746b18311898ae8dab062313c35b9d20c4e2785a2b10989c4f6b4566031389eb85d59062713d40b418cc4e27b5a1d30189c4f0a2d62131389ea35ce9062713,0x34eda910469c4c1b46a608d3898a3386115ab13c0586c06b4e2628c6310d6ac4e5185221ad389d1a905415a723a0e78422b562711028da8a6388c4f22350e814c71189c445b80619962313c88d40a4570c4e27111a874036388c4e22287a8063b1189c440ae8d8d622313d43a052e44627a8148acc89c4e87a806571189d0e8c6c0e231315d1b1a1c462628da8a5c88c4edc030cd91189ea1d00d722313a1ea01764462743a31ac488c4edc030e531189ea0522c2e2713,0xdb0019d662313b60633a0c46278570634468c4eea180658d189eb4300d7223131ab80172d46276863194468c4c6ae835891189dd4300bb2231316bc01ae44627ad0182ec88c4ed0062eb91189da18c5d1223131abc0ba24462635c2831ca8c4f5a2006b711898d70a0b8ea313d680c1b2346278563434468c4edc0405d71189da310352e2713166c0175c462768108d4b89c4c4d71158711898d6c14b0e2313173c019634627a8a40b0c69c4edc030658d189ea0522c31a713,0x1688c2b8343434627ad0e005d88c4f5a2060cad189db0018b762313b6063162c46278570684568c4eeb0300d71189eb600c1ae2313b60031adc46276c0c634388c4c6b83a1c35189eb440c585a313b60033acc46276c0c674188c4f0ae0d282d189e16300c76a313d6c00175c4627ad10036368c4ed8062e871189e12d14c0da313ba810195b4627ad10032b68c4c5b3006c6d189da20c650da313b4018cb1b46278583434368c4e6b80a2335189eb43805662313,0x1d40a0b95c462635c2174388c4ed18085d711898b481ac2e271317602175c4627a81452e388c4e8c282e5711898b7094b0e2313c28b588614e27a8d73a4429c4c0dad66085389ba35d4c10a7131751442e14e263615d30429c4c615d858b1189dc01ac4362713c05ae162c462630b590e588c4e8cc52e0b1189d17605c162313c1ca0a62c4656c5d8870588c4e2226b80a0c75189e446b43801ae2313c881ae0e82e54627911ad10306c68c4e222d800c5d71189c445b0318ba22313,0xd1600ceae231316c019d5c46278514539b88c4c594039d711898b05073ae2313c28ce981c4627750c08e988c4f0ac5163311898d4562b862313d40ac394c462628a3571988c4dd186ae0311898d5e11d062313d68021cec46263560531d88c4c6a1835cb1189ea0305cb62313b4060b9ac46261ec21ac588c4eea1805d911898b5e00d722313d680c176446276803175c88c4ed0c62e8911898d5e05d122313ba802175c46278514531b88c4c5b8085d711898ba805cae2313,0x1c88d40ac172c4627911a86282e588c4e2206af085d11189e158a29722313d40ac1764462628a2e2dc88c4f50c505d91189ba28b8b1223131abc2162c4627750c086b88c4f5a0310d71189e740a298e2313d40ac195c462628a2e31b88c4f50c506571189ba28b8c0e2313d680c474c46279d028ae188c4c5186ae331189ea18a1ca623137451ab80c46263578434388c4f0ac0a63b1189eb4010bae2313d6802971c4627a814172b88c4f50c02e5b1189e16874c0e2313,
0x1b6002bce14627ac0c578428c4f0ae0c68711898d70a2c70a313c2c1458d9462768d8095c28c4f0ac666891189db80823aca313b44206a5c4e27ac0282e3a8c4ec1462e075189896e10b0ea313146d458e14627a8740b1c28c4f50e816385189d0f5023b0a313a1d1ac62146262ba36ac428c4c615d8e0a5189e02b96074a313d44608ce95627467058c528c4f0b820e3a5191e15d43314a323888ba86042ec462791185628a6388c4e2235a0310bb1189b446740a29722313,0x8b0519c74a313760c3382946278570674188c4f0b18163a5189eb6000b8ea313d6014395946276c031703a8c4f096866075189dd4081caca3139a8a058d94627a89408eb28c4e5146b18651898a30d638ca313c2c199a1c4627750c072c28c4f5a1812b85189dd4302c70a313d431847614627686358c428c4c6ae895885189dd43023b0a313c2b1458e1462635158ae428c4f502b0e5851898a28d5c70a3137461ab82146263578474428c4e6b80a23a5189eb4380570a313,0x3a874031ca8c4e8746318951898ae8d8b12a313c04b5c629462780b2b62528c4f015ca13a5191e11d81314a32bc2bb026294646067508e528cae2226b80a2c65189e4461631458ca313c881ac158ae14626d1168da012b28c4f2205828d5c65189b443b061ab80a313688c2b8333444627858c515c28c4ed1b4023a51898b051ab70a313760c3562146278570664588c4eeb03025651898d60ac58ca313d6015895946262c146b1b28c4dd830d60651898d60ac394a313,0xe15c19d10a3131ab8057294627750c031ca8c4ed0c631895189ea18a23b0a3131aba216254627ad0188ec28c4f3a0515c851898a30d5c70a313d431439614626e8a3570428c4c6af08688d1898d7074394a313d68818b194627ac00579c28c4ed818af085189e15c1a50ca3131ae145719462635740ae428c4ed1b00ec65189e158ce510a313d481455194e47a8828ae328c4f580515c65189d830a1caca313b051ab819462625b84ac328c4edc030e585189ea0522c31a713,0x1688760a357014626d118570672828c4c6ae502c651898b061ab70a313b70c187294626ec146ac428c4f0ae0ce0a5189eb600c4aca313cec028b1946262c186b1b28c4f5818a2565189bb051ac0ca313d6c0047594627ad10076328c4f5b0015c65189eb00c1caca313b601ab819462784b43b0328c4f5a200e565189e160a2b8ca313c289458d9462728c358c328c4f502511d651898a28d638ca313c2c19ca1946279d8050e528c4c5830ce3a5189bb0519c14a313,0x1b60031ae346276c0c634468c4eeb0010d6d1898b60c21ada313946a0195b4627ac02832b68c4edc0410d6d1898b86a298da313d6014531b462760c2832b68c4ec146a606d1898a36a29722313b700c33644627a874035c88c4e87a805d91189d0e8c6b122313184aec22b46278096b84568c4c612d644ad189e12d0cc15a313a25d8182b462784ae830568c4d8976220ad189e440d7074570a313c881ab940ae14626d119d80515c28c4ea205830d5c65189c445b860c3b0a313,0xeb00a0cada313d6060196b46276c03530368c4eea040cd71189eb44019ae2313c289452dc4627a89402eb88c4e5145c5871189ea04a0bae231314517171c46277581812968c4c6b0562c2d189eb00ac4a5a313160a358cb4626ec186b0168c4ebb8010d8d1898d6060d95a313d600c196b46262c031b1d68c4ed803066ad189dd43021b1a313d680c436346279d028a6468c4f502b0658d1898a28b8c71a313d431419634626e8a2e30468c4eeb0300d8d189eb600c1b1a313,0x225d41703a8c4c5d7109875191e068ac432a713c2d2188654e2606b5b304a8c4c0b71cc195389e1ad25c12a71315e14c62546262bcc1d04a8c4e222eb03021ad189c446b600c435a313688cec028a634627911ac02b06568c4f2205828b8c6d189e446b0314195a313688760a2e3034627ac02b06c68c4c5828b8b8d189eb03141b1a313760a2e2234627ad80312968c4f3b00a2c2d1898b061ac65a313d6062894b4626ec146b0168c4f5b0010d6d189eb600298da313,
0xe12c0d106a72ba34a1c20d4e2785ae0441a9c8c614d71035391e02cae026a713a0695910d4e2770c6c681a9c8e89b5c6035389d1aa0cc06a723635a0a80d4e4780b63109a9c4f50e080b35589d02cccc06a713ac59b180d4e2785b00859a9c4e0b7070835389e1650e106a71302ec1c30d4e2628ae6303a8c4f016584375189e023b0a0ea32b183d5111d465785629503a8c8e89a82e07518981ad88b0ea32303435405d4e578422c08ba9caf0b4142175391e171b0a0ea723,0xea1d00d8e2313a1ea018ec46262ba3635888c4ed0f018bb1189da06233362713a1ea0195c462743a31b0388c4c5746c68711898c2576162a313c0586b80d4e278096b858a8c4f016c318353898c25ac872a313a338298c5462744bb02e0a8c4f0aec05315191b12ec4382a3131467210cd56278096c641a9c4f016c8c135389cc35a5c06a713a25c3180d4e2784b73301a9c4c0966645353898c2d8ca06a723145c1e44d4e474086e621a9c4e61752e035389e160b3106a713,0xd830a0bb1a313b051a9623462625b86a4468c4edc0418d8d189cb80c31b1a3139701453a34627708282ec68c4e8c05c5c8d189db80823a5a313b44206a634e27ac0282e568c4ec1462e0ad189896e10b15a313b70021763462728146b0969c4c5d00a5cad1898b8514bd1a313b80a0c763462625c262c568c4ed18085d8d1898b481ac31a7131760217634627a81452e468c4e8c282e58d1898b7094b11a313146d4531c4627a8740a6388c4edc030ccb1189ea0522b862713,0x8d70a2b85a3131aba0570c462768d8076168c4f0ac672831189d1700ccae2313d6801995c4627851452e388c4f514031d711898b85063ae2313c28b6161c462635c28b1988c4f0b051632d189da36025662313c2b169c234627750042ec68c4f0a28a638d1898b7010bb1a31317500b9634627a814172c68c4c6b452e08d189db8082175a313940346b0b4e262e1a8a5c68c4f510514b8d189eb00a2971a313b0614172b462625b84a5868c4e500d1a98d3898ba603195a313,0xe12d14e0e2313a28701d5c4627350c0333a8c4f0b0505c75189ca28c630ea31314518c71d462784a352c388c4eea180658d1898b6300e76231316b801d2b46276863194468c4c6ae83708d189e74400bd2a313c2b1418e546262d1183ac68c4c51462e395189ba28c5c12a313c2d0e9823462635c28a6388c4f0b0514c6d1898d70a2971a3131aba052e4462768d8032b88c4ed1b005d8d189e158ce1a22313aec00635c46262d818c6b88c4f51a807571189eb0060eae2313,0x8b5e021762313b440c17ac4627680262dd88c4dd10507571189da1898b162313c1d1a521c4627ad0188e988c4f3a0515c311898a30d5c662313d4314394c4626e8a3570188c4c6af086871189e15814c762313d6802175c4627ad0052e388c4f50282e571189ea1805cb62313c2d0e981c462735c05063a8c4f5a1c00d711898d7074172a313d6881836346276c0062eb88c4ed818c5d11189e15c1a1a1a313a2c601cec4627ad8002eb88c4e8ae0074ad189db00c5d0e2313,0xeb43021ae23131ab8052e54627750c036388c4f50c6063b1189ea18a0c7623131aba21ac446275dc0086b88c4c5b8314e71189ea3300eae2313b46131a1c4627ae0183ab88c4c6ae015c35189dd4300c762313b4318c62c4627a86288e988c4c6ae8858b1189dd400ccae23131ac02971d462775001b1b88c4f510031d75189ea05063ae23131ad10d61c4627750c085d88c4f0ac514c71189eb40621762313ce81452e44627a81582e588c4f50c505cb11898d5e10ba22313,0xe144a298da313d44a018eb4627a812831d68c4f0b0670d0d1898b6601995a313943a01d6346276881e30568c4ed0e0066ad189da0078c95a31383615d223462735c0516328c4f0b18a2c651898d60ac570a313b46d0095946262c146ae328c4dd830d5c05189e15c199a22313c2c6058e94627ad8002e3a8c4f58050e565189db00c5c0ea313c25a1981d46277502072b28c4e6a2816365189ea25023aca3139451ac619462628c358e328c4f0b0666871189dd43019962313,
0xdd6060435a313d6c01886b46279d80514c68c4f580560cad1898b051718da313d6062832b4626ec145c6068c4c6b83a2b851898d5ca0570a313cec028ae146262c186ae328c4edc3061d85189bb051ab80a313c2b8339414627858c0a63a8c4f5b0010bad189eb44019b1a313d6c0052e34627ac0282e568c4f580605cad189e12d0e981a31316e10336346272dc00a7468c4f51840758d189eb8400eb1a3131460f1b2346277502066568c4f5a200ccad189e160a2971a313,0x311135c0514c68c4f2230b18a298d189e440d707452e2313c881ab940a5c4626d119d80514b88c4da22d1b400cad189c445b860c1762313688c2b8338684627858c514b88c4c6ae50298d189da368018ea313160a2e2dc46276e18305ca8c4dd828b8b11189e15c19c22a313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf36 : Safe 1 [3968,2144,2072,1104,1060,584,518,321] :=
  runRoot_sound 1 (pr := [0x200000000000aa47005501802a80c0154061000000880000040010000004800000200040000012000000800100000048000002ccd00020000009000000599a00040000012000000b33599a00040000012000000b33599a00040000012000000b33599a]) (cr := [0x8ceb1ac062313d4502b8cc4627a83abb0189c4e8b70621313898b86acc062713d41d6b80c4e262eb8031989c4c5d6866031389b170b44262713d7505d80c4e27a8d4bb0189c4f0b71ae0313898d8522c662713175a1c20c4e2781b4610b89c4eeb41da071389d14d1842e2713a0d07095c4e262ea4530389c4f50f5a6071189da3500c6e231302bd6981c4627abd4530388c4c678536071189837502c2e2713c05c4195c4e2629d40b0b89c4e817116171389ea2e26c0e2713,0x1588b80b4171c46276e1ab64488c4c5c356c891189d186acb122313b80b416e446276e03505c88c4edc0660d71189db80b81722313a30d5981c46277016831b88c4edc0661d311898b86adc062313b701708cc46277016871988c4edc3566071189db80c0bae2313170d5981c46276e0282f388c4e8c352e071189ea03c0cae2313b407b095c4626287ad30388c4f503522371189d01ea740e2313a06c4475c46277517011988c4eeb58da031189d15d184662313,0x1b80d4c6234627681360ec68c4c5135a588d189ea04c0bb1a313b40d417234627409a9cc468c4e81a039d8d189d07510531a713dad109c234e274434614c69c4e8b442318d3898969a0e11a713b6018176346262c1ad2c468c4c5985a1e8d189db86b8b11a313b00d4e62346260dd40b0c69c4f01710658d3898a7502c31a713a05c458634e27a8b89b0469c4d522dc06a0c71189aa45b86ad9822313508b701982ec4626a902e1ab66088c4d522dc05c0c71189aa45186acb822313,0xdb80d418da313b601a831b4627701a52c468c4ee02d05c8d18981ad42b85a32302d98570b462634b48a2169c4c4b661982d189e16816385a313160d6980b4e2781b450e16948e0b70a212d389e12d14185a71312dc0194b4e2625ba830169c4c0d61d182d295ea04b4425a713144d6830b4e27b006d0e1694ae81a510d2d389d02dc2185a713b701a074b46262e1a58c168c4ed186a1c2d189dc051a385a313b7018176346262e1ac2c468c4edc358588d189da30a43d1a313,0x36817170468c4c6b80a63b11898b60ace0e2313c28c2972b46274562538468c4ee22812971389da310252e2713b81a0585c4e2746c08acb8ac4c6ba831871189ea1eb4c11a313b46a018e34626057ad30468c4f57a8a608d1898cf0a6c11a313508b701a02eb4626a902e1a585868c4d522dc06a0b8d189aa45b8696161a313548b601a82e34626a91701a531868c4d622e02d0638d1898b869610da313b70d2c21b4627701a530368c4ee02d0646d189db80d01ada313,0xdd70120ada313d6c01835c46262c02e32b68c4ed805c606d189e14616b85a313a2b12cc0b46276c02b78188c4c5b0567071189eb6000bae2313168199b1c4627ac0287ab88c4ed8052f071189dd4080cada3131ae16911b46274512c38368c4ed03531871189eb84a660da3131ae02d8cc46262d82b78188c4c58056f531189dd4300cb1a313a281a1ae346274562c38468c4ed0c53308d1898a30a5eb1a313c2e1690e446262d15b38488c4f5a0305d91189eb8565e122313,0x117078895c462785c2d21c88c4c5a2b67091189eb4060bb22313d70acbc2446276817170388c4ed026c1d711898a26b4b0e2313d4098175c4627681a82e388c4e813539871189d034073ae231362e1688614e27aea0bb0429c4f51a976085389e16e35c10a7131b0a458e14e262eb4384429c4d6206b80b4c71189a840b60ad9c22313588c28c2d2e346269914562587068c4d123580561eb1189a845b00acbc2231316c15b23446274562584668c4f580561dd1189db00acb1a2313,0x8b46acc0e2313d6810175c4627ad0282e388c4c50352e571189da06a5c0e2313d4018b95c4627450f422b88c4f0a1e845711898d46b486e2313144b8875c462628d290eb88c4c513521d711898a34c43ae2313c2e12d0cc46262d1ab70188c4c6a0575c311898a06adca62313d40a2b8cc4627a80c572988c4f0b84a43b11898b466cc162313d680c172c46262819972d88c4c5031ae3b1189da0665c162313c2e1290ec46262d1ab30388c4f0b8464571189ea0505c762313,
0x22eb8031c29c4c5d6866085389a8461709690e2313548168d5b3044626a11ad02305d88c4d5235a0560b91189ac40a06acb962313c91140b8d71c4626a91681ab2e088c4d5235018c5cb11898b46ad9122313140d59764462628171adc88c4ed03565891189ea0318bb22313ba80f415c4627ad02306b88c4f5a0560c711898a06accae2313140b8d8dc4627681ab30388c4f501836571189eb408c3a62313d6815870c46262817171d88c4ed0356e031189ea0319ca62313,0xdd430c4a62313a280f4acc4627850c531d88c4ed0c6b1831189ea181a3a62313c2e1290e546262d19b304a8c4f5a0305c951898a0665cb2a313140c6b8e5462768199704a8c4e8a18c6571189d14078d722313a2b1a96244627a86089ab88c4eea1806571189d140d0d6e2313a2b161c1c46276862998388c4c51852f571189db80c0bae2313170d6161c46276e1ac2c388c4ed18521e71189dc06a630e2313d41d5d8214e2745b8310c29c4c5c3566085389ea0eb5c10a713,0x1548b431a98c44626b11a860531d88c4d62050c6a63b1189d1407a1762313a2b1ac21c46276863530388c4f50c0a65711898a18d4cae2313ba86183644627850c5a5c88c4ed0c6a5891189ea1814bb223131431a97644627456358c188c4f0a18b6331189ea18163a623131431ac74c46274501c39d88c4e8ac6858b1189e14314c762313b4318c62c4626286318ed88c4eea0306571189d146b0b0e2313c281698dc4627681a98c388c4f500531d711898a06a63ae2313,0x1144d48763462628d310ec68c4e8b838458d1898d7074895a313a28d2962346262e1290ec68c4f502911cad189dd4080cada3131ae16911b46274512c38368c4ed0353188d189eb84a660da3130358746194a57a812d10b29c4c5135a0c65389ec01b438ca52ba069443594e2740b7086329c4f501e0658d189da03d84b1a313143d698234627a81a911c68c4e80f53a08d189d036223b1a3134c8ba861832c4626b114501e86b88c4d5228ac6b0b11189ac461431698e2313,0x8a05d4b91a3131ae0ed10b4627451a58c168c4f0a04b632d189ea04163a5a313140d2c74b4627a81458e168c4c6b83a44ad189d14690b15a313c281298eb4627681a18c568c4c503431dad1898a06a6395a313ba80e094b46278502531d68c4ed034b182d189ea041a3a5a313140b8c72b46277501832c68c4e8a358588d189e140b4c71a313b40d4c6234627a80298ec68c4c503531d8d189d143d08b1a313c287a11634626351ad21c68c4c512e21d8d1898a34a43b1a313,0x384b4506329c4c4b7006565389896ea0c0ca713b70d5982346276e0302ec68c4c5c356608d189db80a0bd1a313a30d4b82346269917501c06568c4d3206b83b488d189aa4514696161a313588c2812d31b4626a91681a531868c4d6235020a63ad189ac40a0694c75a313c91140ba98e34627451a584368c4ed034a606d189ea0414cada313140d2995b46262817532368c4eea0380d8d189eb40998b1a313c2812d2e34627681a52c468c4f5020a5d8d1898a0694bb1a313,0x8a06863aea313140d4c71d46262d83570168c4c6b00b5c2d1898b00d5ca5a313d6002b94b46262d83330568c4f5a04074ad189eb6000b95a31316018b96b46276c03170568c4c5a356608d189eb4080bb1a313d681417234626281a972c68c4ed0352e08d189ea00c5cb1a31316c1a981b46262d8062ec68c4c5a04c6c6d189eb00074ada31316c159c234627ad8002ec68c4c5a0666c8d189eb00a1eb1a313b6014bc2346262c1ad30329c4f0368a1c65291c16e1442ca713,0x34314633388c4d5205b06acc0d189a846b6010175a3135881681333634626a91ad80505c68c4d6205806a5cad189aa45b00d4b81a313548d6003172b46262d83564468c4c5a04cccad1898b00d4bb1a313b601a96234627ac0062ec68c4f5b0080d6d189eb601418da3131601a995b46276c03530368c4f5800c656d189eb60103a5a313168133b0b4627ad8050e168c4ed806ae02d189eb0019ca5a3131ae0e911d4627451a42c3a8c4f0a04a6375189da068630ea313,
0x8b809b1b1a313b461291a34627701a52c468c4ee02d05c8d189db80d03a5a313170d2c60b462768c350e168c4ee028d1c2d189db80c0bb1a313170d6162346276e1ac2c468c4ed18521e8d189dc06a6311a313b409b07634626289ad2c468c4f502605d8d189da06a0b91a313a04d4e623462740d01cec68c4edc06a0c71189db86ad9822313b701982ec46262e1ab66088c4edc05c0c71189d186acb822313b80b4171c462781af0159894ad8d702297129582ee06c0e252b,0xdb00ace0e2313c28c2d70b46274562598168c4ed8056f031189d140cccae2313a2c15919c4627451ae2c388c4ed03531871189eb06a730e23131ae02d8cc46262d82b78188c4c58056f531189e158b08d1a313168bb182346262d0342ec68c4f562e3a08d189da05c5c11a313b701a02eb46262e1a585868c4edc06a0b8d189db8696161a313b601a82e34627701a531868c4ee02d0638d1898a459a505a713940d48a634e27601a9a4469c4ec028a5e8d189db80d01b1a313,0xeb00a0b8ea313d431488e5462635825383a8c4c5b00c5d711898d4094e8ea313d6000bd5c462745c1c22b88c4c6b83a4475189d14694b0e231317094875c4627a81488e3a8c4e8a18c658d189e14074e72a313c2b0e9c254627a86089ac68c4f0b84a43951898b46acc11a313c2e1191634627a814171ca8c4c5c19a258d1898d701698e231316c15b384462785185a5c68c4e8ac4b0e0d189eb00ac3d62313b6015978446275d80606b88c4f5b0060d71189eb00ac6ae2313,0x8a06a63ae2313c2e12d21c46262d1ab66088c4f5a0460bb1189eb40ac1722313140d5972c462628171ae388c4ed03565c11189ea0318b9623130e897521c4627ab12e38388c4c562cc4671189ba04b8e0e2313158d3115c4627ad0230e988c4f5a0561c311898a05c5c762313b40d5b80c4627a80c672988c4c5a3566071189eb4080bae2313d6814171c4626281a972b88c4ed0352e071189ea00c5cae23131ae02531d46262d83566068c4f0a3074b95189d158d29622313,0x8d6016b8ca3131601ab9594627ac00572b28c4eea0382565189e14094c6ea313b40d2c6194627a81068eb28c4c502e31c75189dd430c1962313a280f435c46274563585888c4f0a18b4c71189da18d4c622313d430298ec46262863531d88c4eeb80705711898b700e9ce2313b46199a1c46276e02035b88c4edc0666871189d158d63062313c2862d8cc4627a86058e988c4c50c6b1d31189dd4060cae2313a28d6161c46278502d31b88c4ed03531871189ea00a63ae2313,0xeb6014171a3131601a972b46276c0352e068c4f5800c5cad1898b70119b1a31316e0253a3462768c3434468c4edc068688d189db8060d91a313ba80e032b462635c1da4468c4e8a34b0b0d189e1409698da313b40d298c34627a810531d68c4c5034a63ad1898a05d4c71a3138287ad2234627280f538468c4c5833a458d189eb03d4e11a313160ae91a3462635c04b6328c4c5b06adc051898d6015d70a3131601ab7294627ac028ae328c4c50c5c63951898b60d5c0ca313,0x1548a2b1a58584626a91ad80560b88c4d6205806acb95189e488b00b8d71a313548b601ab2e046279222862ea6388c4c5b06ad911189d158d2c21a3131601ab2ec46262c02e35b88c4ed806acb111898a18ba991a313bae01c82b4627ad80460d68c4f5b00ac18d1898b00d5995a313160171b1b46276c03566068c4f580306cad189e1460ed70a313a2b1a58c14627ad80561c28c4c5805c5c75189db00d5b80a313d431458e146262d83566068c4f5b0080bad1898b40999b1a313,0x2b1035c04b4c68c4d5205b06ad981189ac461460ed2e2313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf37 : Safe 1 [3968,2144,2072,1104,1060,584,518,304] :=
  runRoot_sound 1 (pr := [0x10000000002000001100000088000004002000000900000048000002004423802200c011006008803]) (cr := [0x8af314e154313c3506b06a8e260ad4511d31c4c5b950606e1898b58d8d0d4313c2e62d0ca86262bcc5b0150c4c57856252a1898aeb1b50543131a8d6b04a8e263517564151c4f5035a0b2a389e168d59054713daea1d20a8e27aa1ae74131c4c5c29a232a3898aadc1c04c71317505dc0a8e277142eb8331c4e8d853416a389e0ee14c0d43131adc1d21a8627b01ad05b50c4c5635d486a1898af0b4c0d43131ad1a961a862632a3606b70c4c6570c0d6e189dd81b710d4713,0x1b86a5580b8e278514d11171c4eea31d502e3898d755a905c713170aa884b8e277615530171c4ee1aaa602e389ea05a0c45c713d751a940b8e262e15510971c4eea0ad602e389d0b5d4c05c713a16ba980b8e262ea2831171c4eaa36a602e389c445053c2e0ccb13d10c2ea0d60a8e271100d5a8a2331c4d6205772a0c0e189c640aeb1b1a1431306ad450e18e262bb9504470c4c0b703a96a3898aee54405c31315d63622a8627414c519e32c4f0ba8ac12a3898a50d4474c713,0xec3014b55c313d9514b82b8627a87aab0170c4ee0a8a232e1898b90b5c05c313b46a0388b8627b554570170c4f0782065ae189e085a0c75c31301eaa982b86263216970570c4f062d222ae1898c85a5c15c31306ea10b0b8e2632a3605d70c4c53a842c2e3898cae18175c313b863553038e2746b8035a70c4eec0db8a0e3898ca8d81b1c313195c3036386277606dc4271c4c1ba84298e3898a7508531c713b863552238e2746b8035470c4c6ab5d582e189dd852ac05c713,0x8b86a8c05c713c2d14c40b8e2785340b1171c4f6aa8a602e389e150b4425c713d7505580b8e27a8d4ab0171c4c5568d082e389ea0522c45c71319616980b8e27a87aaa6070c4ee0a8a0c6e189815eaa981c313d5ea1530386262e42d2e070c4ed1a805c4e189ed5514b81c313d43d552238626057aaa4470c4c5785a508e189da3500b51c31302bd5580b8627abd42b0170c4f0d68a1a2e1898cf0baa05c313c36aa962b862786c102ed70c4f6b82a60ae1898c86a5c15c313,0x8baaa210cc713d40a688998e262ea0ea8331c4f5436748a63898196acc14c713742da98298e2632c3584531c4dd180a62a63898cb0b9914c713b8842d10b8e276ec2b46070c4ee0507442e589d190a6885c7131ae3418838e2768c2b22270c4c1aa8d4c0e389db86a8c05c713d48d5580b8e278542d10971c4f61452222e3898b9506c05c713d46a5580b8e278542d10971c4f5d485602e389ddaa34405c713d4036888b8e27aab81b0171c4f50755602e389d16e08425c713,0xea0ea9d10c713d41d556218e2629d4509c31c4f0b43a5086389e148b4350c713d4e1558198e27ae1aaa4331c4c6b5506066389ed40b414cc713b8d1b54198e2786d53a4531c4deb82a60a6389e1b0419b4c713c150298e98e27b0a0565531c4f6543a60a6389e150b5884c713d75053b018e27a8d4a76031c4f0b7155c063898c853858cc713d40a687118e2632c2ba6031c4f5d414e8863898c8538570c713195cc1a218e2632c2ba4431c4c0b7156066389e16e2ac0cc713,0xe1a83582ac7131ae0d16258626350a90dcb0c4c5ac6c684e189e15e61094c313c2a62d119862785685a2330c4c5798b62061898af0ac454c313c2b62d11186262b54676030c4eeb704e066189eb86aab0cc3131aaa2b8198627b0a2b11330c4c5ca876066189ea33aac0cc313c2a1688d986263262eb0330c4ee573a2066189ea06ac44cc313d55c1d8198627a83aa76031c4e8b704c4263898b86a9980c713d41d557018e2629d4511331c4f0a45a1c46389ed550e980c713,0x81adcd3224313a2ba3221c862635b8346070c4c6b42a446e189e068a686a4713035b9a701862605b8156171c4c0ce8cac661898d6842b8cc31360dd451118e262b546660b0c4c0d704ccae18981adc9981c31362e1551098e2745d4221e70c4c6b7045c0e189e06d0e888c71315ac19d05862606b7264470c4e8ba84468e1898d6b08c0f4313c0da1d0a18e2606b82a63b0c4c0d7354b16189b1852a886c713a2d19111b862635c1a2e0b0c4f0229a1c563898aa8ccd81c313,
0x55228bae0818e189ac401ae0d332c313548035b9a6608626990c5c2954431c4d5228ae8c888e189aa40d6e0d1704313848c0d14d0e28e26d102b54666c10c4c0d70699b2189b170a550647131adc1a2c4862635a1521b90c4c56a8ccd12189d175c102e4313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf38 : Safe 1 [3968,2144,2072,1104,1060,584,518,296] :=
  runRoot_sound 1 (pr := [0x1010000004800000240000012000000800400000120000009000000480000020010000004800000240000012000000800089100622244019112200c8891006000448803000224401840000012000000900000048000002ccd0444880322244019112200c00089100600044880308000002400000120000009000000599a,0x20000000100000088000004400000220000010]) (cr := [0x18c8a3036c08c6e26b1006b82a5cacc4d5228b7040b91989aa40d7408c62b3132c8a0e1611546e271102ab84a588cc4e8c0db0151b898d7408c0eb3131a854191d66262ab84a438cc4c0d745087598981ae0a98eb313a2dc1031c662635d022c4acc4c6a1507475989d070b08563713b85110a616e274513206c2dc4e838542991b898dad21a123313b80941aa16e262ab852c48cc4ee14212985b89d170421b0b713a0e085664762636a11ac48cc4ee02886a85b898ba8b0a10b713,0x36c1820ec2cc4ee17041d85989dd0022b50bb1306ea294246e26a9006b728588cc4d3220d7042c25b89ac401ae0a1763313508a35a102f46626a9035b823188cc4e1220a68c2c45b89c44095613162b313035b9421c662746b420738cc4c6b7045891989c14d18550b713b60c103616e2744c2d08c2dc4ed18505685b89dd00a0d50b7131aaa296246627b0b558442dc4ed18212985b89dc05a0a90b713d40b4c4216e2768c04a542dc4c6b4585085b89aa401ae8a162b313,0xea1515306332303594568c66260dd28a818dc4c583556025b89e12d08186b71312dd0140d6e2784b44051adc4f0b85a2225b9181ac2b306352bd8035070d6a5780ab0661ad4af0b05a2225b89d181a83a63523035b94621662605d2aa098dc4c0ba855e85989814eb4450b71312aa21635662606ba28c52cc4c0d0d541b1b8981ae0ab90b3131a842c729662741c2c1542dc4c557085895989ec2ab2b10b313170b32621662626d686842cc4ed184a1a859898a7582a10b713,0x1035d1522c662606b02a758cc4e8d7040c959898d7408b1633131a854172c66278182d2158dc4c09752a885b89eb06a5510b71312d3a84216e2784b41a142dc4ee22842195b89dc0d0853237131aea11624662771028854adc4d5200d6e8a305989a640174355063713588026b82ae16626a9035a10d1c2cc4cb230a60b4445b89c440955c2162b31302d846a546e2635a10d232cc4c4aae1087598981add140cb313026b82b19662635a10ce42cc4f0a60b4285b8981aaa2bc63313,0x15881ad0a82e4662659185305a428dc4c6b74088719898d685418e3313c0dd0214c6e2706b884298dc4c1bac15031b898370b82863713c0d94508c6e2784b828292dc4f096854425b89896e084a4b71312dd284096e2784b44a112dc4c0d615a831a95ec04b5026352bc2615110e6a578086a0f18d4af016a21c31a95e160b48463713035ba2a0c662604b70465ccc4c6b4219c31989e14c168463713035b95224662746b420748cc4c6b7045891989c14d185463713,0x1c2e16908c6e46309ad4212d4ae813541d25a99e02ad4384b52ba309561496a4605b08d4c4dc4c4b72a1831989896cc31153313835c10a4c6e2781a3282c2dc4c537056085b898974171153313a3036c0626e260dd02b052dc4c5b95218919898b661a9113313a2606d0626e2769c255842dc4f4170358899898d6e829113313b462108656e2746a0e14c4dc4f4035a58899898d691611137134c8035ba2a44662699005d6054e8cc4d32289ae08195989aa40d6e811623313,0x1130a8338c6a57851691118dc4c41aaa0e31a95812eaab063313d6615560c662606b4d1118dc4ecd41d5031b89dc28425263713d70aac20c6e27a8d553018dc4c6d42b0831b89dc0510d46371316e16140c6e2699106b884298dc4d322836608585b89a640a6e81580b71358812dca90c466279a025b30d484cc4c53740a885b89896e5480e3313c2e94510a662625d28ac14cc4c4b8581d29989896cc35053313160d5520c6e2745c258094dc4c6ba8a0c29b89896e941053713,0xd130b42263713b70d7140c6e27740283518dc4c4b70a5031b898d458a8263713d7095520c6e27465ae3418dc4c5b9518831b898d6c14846371316e82940c6e27711421298dc4ed18842531b89dc0d085863713a36050acc762635d423188cc4edc0510b519898375161423713b88a1086c6e274438214b8ec4c4ba8a5071989db80a214e3313c25c1074c6627855450e18cc4c4ba8ad031989e12d14346331312dc3540c662606a568c18d4af602d41931a958c0da8386352b,
0xdcae943063313b80360a8c6e262ea44a818dc4c51aaa6031b89ea35529063713c2d0a830c6e2740d553018dc4f0b44a0a31b89dd7086a063713b88a2214c6e2744c0da118dc4e8870a8531b89dbb0951623313136b4868466276e02505a8cc4c6aac14b119898b8688d063713c25c1034c6e2745c250898dc4c4b7505031b89e12d141463713c2e14888d6e4606b0a8c1cd4af6025a1929a958c21b4385352bc05b8330a6a57701291518dc4e8c0d81d29a91812eaa9063713,0x81adca10e3313a35a1039c66262eb022c4ccc4e0a68c2a85b89e575153063323ab016868c664635d428c18cc4ee20582a31b89d230b02a6371302d4a9c0c6e4775c14a418dc4f202d22231b958d5056106372bb80b08a8c6e27461510e98d48c0d7450b15989d181b60463713035c152e5662745b8205c8cc4c6ba046315989d070b08aa3713155c252c4662786a4580a8dc4c6ba0460759898d42a0c8eb31316cc352146627a8d2aac18cc4ee00d42c31b898ba515a063313,0xe160b4888b713a303540e96a463086d4232d4af010d42665a95e02d4448cb52ba303541596a4606b745182cc4c0ba1aa831b898135c1570b3131ad0868e1662785305a222dc4c4aae10b15989d474153063b33c0dc10d4c6e260dba86818f44f6145a0a31b89d372185463723b82c6a60c76475006e1518dc8c556e08831b91dc01b85463713a3035074c6a4606b728588cc4e0d7042c25b8981ae0a1763313a35a102f4662635b823188cc4e0a68c2c45b89895613162b313,0xd1adc1031b313a25b82063662635ba04588cc4c6b42a0b91989e14c1690a3713c25d020e9662785528a1c2cc4f0955143859898974a2b40b31312e1606a9662784b28a1a2cc4c4aae12b059898b06aa980b713035b950616e2745c258112dc4f096854185b898d7514150b713c25a250516e2785c2d2222dc8e037058585b89ec28888b0b71306d8305616e2635ba90842dc4e6145a4285b8981ac2b460b52bd8096a0c96a563086d41c2d4af600d54385a95e021a8478b52b,0x55200d6e8a161989a6441ae210b0b713548a35b8205c6626b1006ba050bacc4d522896e08171989aa40d6e8118c33132c8c2982d2226e271102557094b0cc4e0d7108531b8981ae81435b3131add02303662635a150646cc4c4aae1290d98981add1421b313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf39 : Safe 1 [3968,2144,2072,1104,1060,584,518,290] :=
  runRoot_sound 1 (pr := [0x12000000800800000240000012000000900000048000002001234567911a2b3c0048d159e4468acf088d159e200000090000004800000240000012000000800800000240000012000000900000048000002ccd0009191b3c88c8d9e11191b3c0048c8d9e44646cf100000048000002400000120000009000000599a,0x10000002000001100000088000004400000220000010020000009000000480000024000001]) (cr := [0x2355847442cc4c615d8a0a59898c25c1474b313c0562e8998627856853858cc4d32060ec54c15989aa40a2e0b18e3313548d46a102e56626b1006b822e58cc4d322877046c11989ca40c2d1316a3313c881aaa297046627a8d420e1acc4e8770560319898c2d1334633131aaa2981c662628b93233b0c4f01aaa5876189e1a845e0ec313c2d083d5e8627706211558cc4f0c852e0b19898c1d88c16b313185c118ec6626307423a5acc4c6168c5a919898d5605d123313,0x1588026b82729662799030ae5a222cc4e2230ad0b4e119898a25c1670b313026b82761662785685a468cc4c615d8a8859898135c14acb31318572d0a1662770cc51518cc4f0ad0b7031989d025c98acc313026b93159862780944cd334c4f0950670761898c2d8ac0cb313025c16959662630b2d1132cc4f0a85a70719898c2baac10b313c05b940e166260577282c2cc4c515ec22859898d5a12b10d313183b15829662628b82d1c2cc4c0d704e5859898c2d74350c313,0x22877052e2cc4f015ca22a5989e15a1a50cc313548186b142c56626a9170d4205cacc4d3228166508d5989aa45128c8b82b313548c25c117056626e9180a2b3a270c4f2230a85b0b0e1898c358a306b313a2519380d662780a2bd1170c4f0a85a588e1898c3550b12b313a05ca11a5662785a107acccc4f0d422f095989ea2060d55c3131b216162b862630d622c4acc4c612845e95989d02cc88d2b313c0514e89b86262d58434370c4d320615d8ac05989aa40a25c168cb313,0x1688c2b43394186272877042c2cc4e88ee0a885989e15a19c14c313d45d421196627447705052cc4f015cb4285989e025aab0cc313a05b93119862604b7262b30c4e812ec1a66189e12a0ec0cd313d45a10d19662728b8212b2cc4e897056065989e02cb444cb313c2a19ca19862740cc575430c4f0ad0ce886189e01dca0b0b313035b93161662630ac3d1434c4c6ad087095989ea3508394b313a1dc15821662780b740d42cc4c6aa8a708e1898c35a1394b313,0x1c04b5521b862604d7222b70c4c096e4456e189d025d814dc313185b1521c662770d42063acc4f0b6043571989d12e08c0eb313c0596829c662630aec5418cc4c0aec0b5319898c2b96846331318575522466260577222c8cc4c0cee445919898a2bd88523313183b1522c662770742066acc4f0760435b1989d0ee08c12b313185ae90a3862630aec4458cc4c519d08cd5989e02b941563313548d45d420e16626991287704252cc4d32288ee0ac05989e64602b96888b313,0x1185b9111d8627409702d3d0c4f0950a70729898c2d88c0eb313185a11d1d662628b8232bccc4ee10522a719898b5418d0e3313185751825662780b7221cacc4c50ee445999898a2bc445333131ab40dc23a62628d622c58cc4c6170463959898c2d08b9ab313b83148aa386274541e34470c4d320615d8a911989a645c33a1032b313448c2bb021ac662699144770460acc4f323015cb4151989d11d19112b313a23b82225662770ce8421acc4e88ee0a035989e02b968463313,0x8c1d8a982b313145c1631c6627a8d4205cacc4c0d7045cb1989d0ee08d823313185ae90d48626355842e88cc4e617054395989c1ae083b2b313a35c1162566261d545c4390c4f51a841c35989d0ee0ac063313c05ba068c6626355843438cc4e817264572189e02d54b0e4313035c8b15c862605b9162b90c4e817605a72189e15074c0e5313185762305662730b70423acc4c61ad08b959898a1dc11973313c05629d1386278568686870c4e812e4457a189e025a8b0ec313,0xd025c98acc313026b931598627809442d3b4c4f0950660769898c2d8ac0cb313025c16959662630b2d1132cc4f0a86668721898c2baa9823313c05b9421c6627807728458cc4c0aee460b198981adc8b1633131457b111466263568435894c4c517550871989815dc88ba3313035b9115c662628b9c21398c4f00ee5053198981adc98a633131856198aca626356842c594c4c616aa6071989e02e508ae331302dc8c15c662606b9182b8cc4c5176222719898d5086b0e5313,
0xe02b96888b313c2b43394186274097264570c4f012d54b0e189d02dc9911c313026b9162b862604b722c570c4e812ec0b4e189e12a0e981d313a06b53223862605d7222c70c4c096e445ce189d0358c151e313185b153036627a8b420746cc4e517040cad989c16e08695b313a25c11b03662780b2d0626cc4f0a8670d0e189ca2e081b1b31382dc10d63662744b823446cc4e0a85b888d9898c2bb1580b313144b82d19662604d704e52cc4c615cb4445989e15a199a24313,0xa640c2bb15303313548144b82c636626a91a8ba840b8cc4d32250ee08195989a244175c1072b3134c8a23b82360662799180ae5a0c4cc4da230ad0ce1a21898a25c162e3313943b8206c662705d7041d8cc4e88ee08d11989e15a19c22c313185762a446627a8ba840c6cc4e0bae084ad989d11dc1182b313c0572d0546627a8ba841c2cc4e50ee084a5989d11dc1580b313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf40 : Safe 1 [3968,2144,2072,1104,1060,584,518,289] :=
  runRoot_sound 1 (pr := [0x40000100000088000004400000220000011000000880000040100000048000002400000120000009000000480000020040000012000000900000048000002400000120000008010000004800000240000012000000900000048000002ccd002000000900000048000002400000120000009000000599a]) (cr := [0xe16b4441a3313b838290ac662780b634c194c4f0b422e3d2989e16b574063313d46158a8c662785543b018cc4e817046571989e02d88b0e5313c2d44681c6627707011558cc4f0aa8a6071989e02c08e765313c058d162ca6278508871d94c4f0ad11a0b1989dc20a454e3313c151a981c662780b6059994c4e81706a531989e16841c665313c2d68680c6627707051518cc4c66ae160319898a1dc8c12b313c057910e5862783a81984acc4c51a322ab19898ad6074163313,0x385a819838cc4c51703a2719898d5506e0e331318575a80ca62780b5e41994c4f0aeab30319898a2bc344633131ab545c0c66263075a30594c4f015e443b2989e0ea066163313143c0e8ac662633541b858cc4d423016c08e72989ac4502e0d1963313508c05b1a2c4a626b1185a110e394c4d5230b5a23411989b845c1c148aa3313c88c2aa1d304662740b8346c8cc4f0b4221b92989e16b446123313c2aa1d224662780b6045e94c4f016c68872989e1684446e5313,0x1185611d2ba62785881cc570c4f0a1031cae989dc18a4551c313c151a9623862699030aeb46094c4d423016bc8872989a840a35cd1163313548c2ba819846626e9028af03a28cc4da206ad506e11989862dc11ce53130c5b8239ca6278575030394c4c6ad5068d19898c2bad1125313c2ba81c24662628af03948cc4c51ae68531989e15d4260633131857418ac6626356a83858cc4e81ae445719898a35c88ae3313c056c18aca62785ca9b838cc4c616b460729898a2e688ba3313,0xe16840c8dd313c22a3521b862630b5c44474c4c616b08cce989e16c40b19c313c2d081723a627708c521570c4c616b0b42e9898a2e813a5c313c2d88660b862785a108e174c4f511d02a2e189e1151ab05c313a04b9161d862740b32223acc4f09511a075989d03380d55c313a22c3162b862630b5c50174c4f0b62b982e189e16846399d313b86128a8b862635560ac170c4c616b4608e9898a2e08bb1c313c2d40e6238627a88c035570c4c6aa83588e1898c2b88c15d313,0x3809622c574c4c6166444ae989e12a21e15c313a04c316ab86278454538570c4e81ae8852e189e12d41e05c313c04b416ab862784aa838570c4e81ae4458e1898a35c88b1c313c04b016aba62636aad38470c4e8174445ce189e02d88b11d313c2d443c23862740b862d470c4f0aa8a708e189a640c2d71181d3134c8185ac23a3a626b1028ba045d70c4d5230b620730e189ac4616840c71d3138c8b84629153862711184546a5870c4c517408d6e189e16c40e0dc313,0x1c05b1a60ca62785a1171e94c4f0b5aba031989e628b834643131aa781a1c862740b8232b8cc4f016c45872989e16a2340e3313a05c3169c8627855453038cc4d32281ae888ae189a846025b1161d3134c8185b32223a626a9184b510f070c4e522812e18b4e189c44612aa29c1c313805b823a3a62700b7047474c4f096a2188e989e12aa2919c313c04b6221ba62784b5118370c4e812e18a6e189e025b1305d313185b3210ba62784b5578170c4e812e19a2e189e12aa2e05c313,0x8c2bad1825313c05af221c86262877045d90c4f0aea073121898a2bc0e8a33131ab541ac4862628bab44390c4f0baa070721898a2ecc84e4313143b8274c862785750cc190c4c615d062b19898d5aa0b164313185ad181ca62628b822eb90c4f0b50398721898a2e0744e33131aaa0d61c862740d7046b90c4e817068cb1989e02d8d1625313c2d08871ca62785ad11a08cc4ee146643521898d53c0ba24313ac598215cc62743b9034390c4e877222872189e0d51a90e4313,0xd035b1111b313c35a88c23662740d740546cc4c616b88c0e9898a35c11b1b313145d022eb862785b1039870c4f0b420638e989ea2898189b313c2a834343662728ac642c78c4e89720688d989d12e44511b313832c2d223662630aeb8a034c4c612bc1466989e15d8ae60c313c25ad0d01662730ac6a222cc4f0ad418d11989d025c14acb313c25a868196627809682d3b0c4f0955060759898c2d7140cd313c2d8ae619862785a118e3d4c4e6146a2265989e15418d0e3313,
0x1508c04b63458a62689198b60c8394c4d5230aec40e62189aa4612d688d03313748d456260626626d11856a0d0d0cc4eb1ae810ae1898a1dd0235c313c2bb1038386278574206474c4f0ad41a1159898c2bae2225313c04b63443a62785762058d0c4f096b44419989ea2b1302a3313c04b634c1a62780760c9c34c4f0aec43306189e12d6ae80b313d456261116627856a0d282cc4e812e08cad989e025b1161d313a05b32223662784b511a06cc4e812e18b4e189e12aa2981b313,0x5320615d71182989a244c2d78211d313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf41 : Safe 1 [3968,2144,2072,1104,1060,584,518,276] :=
  runRoot_sound 1 (pr := [0x80002000001100000088000004400000220000011000000880000040200000090000004800000240000012000000900000048000002008000002400000120000009000000480000024000001200000080200000090000004800000240000012000000900000048000002]) (cr := [0xe02d0a98dc313a2dc1181b862605b8232b70c4f0b552206e189d02cd814dc313c05b1560b862780b42ae170c4c0b704e52e189e16ab9c05c313a059b068b862785543b0170c4f0162a58ae189e02854b95c313a2e08b82b862605c1172d70c4e813605aae189e0a874c15c313a05c1394b862780b422e570c4e8b704e02e189e16aa1c05c313c05a216ab86278554330570c4c51726468e9898a35443d1d313035c8b163a62605b9162c78c4f016505aae1898b9678c15c313,0x205c1a72d30c4f0ad5ce0a6189ea250c54cc313c1519d819862780b434e530c4f0b420e3a6189e16b4f414c313146744a8b8626354f094170c4f50e842386989e0eaa2310d313a1dc14621a62628cc435570c4c6a98a60ae189ac4502e09995c313508c05b152c38626b1180b42a5c70c4d5228b7045c0e189ac4016e08b95c313b08a059b02d3862791185543a6070c4e81704cd8e189d16e08b11c31302dc11763862785aa90c470c4f0aa87488e189e02d8a90dc313,0x21e58434570c4d423016c6ab06189ac4602d0d570c313588c2d0857198626b1005b834e530c4f2470b5ab9c06189ba46628ba068c3138881aa784343862785a10adc30c4c0b7069d86189e16b57310c3131aa78422b862780b6354330c4f01686ac66189e16842c6cc31302dc1a959862785ad5d0330c4f3145d0266189e02d8ab0cc313c05a15719862605b8272b30c4f0b55ce066189d02cd834cc313c2aa1d819862780b1aac530c4f014355ca6189e14215c74c313,0x1888c1aa34a43862743b0644570c4e8772808ae189d0ecc1115c313a1dca102b862743b9414170c4e87660a82e189d0ee53505c313c1aa34a0b862728a3263394c4e0d7045872989816e08bae6313a3558861ca6261e536a4570c4e8b064686e189d17280d0dc313a2cc11a1b862745ca114370c4f05469486e189d62cc10a5c313a1d832a0b862743b94d4170c4e87728282e1898796a2505c3130c5c143a3a62603b8232c74c4f07550608e989d0ee08c11d313,0x1c0579421ca627a874206394c4c0770463b2989d0ee08c6253131858e90d586261e584358b0c4c51ab508729898a35688ce5313035cd115ca62786aa038394c4e8d58470729898c2c7484ec313d43a108cca62783aa88c194c4e8770518329898a3310d4ec3131aa62981d862630ad530394c4f5142063729898170463ae5313a2e08c61ca627a8818353b0c4c650337076189a24562cc1615c313508a1d8323438626b1143b9406870c4d422876608d0e189ac450ee508a1c313,0xdc20ac8a9c313c1519d303862745c1a2c4b0c4e8a1621b96189817068bb2c313c2b548625862782a33a4470c4f51ac08566189d02e0d394c313c05a1a2e5862745b834e030c4e8b42c1c66189e16b54380c313b8519c0d18626354f08e830c4e81704e566189e02d08b8ec313a2dc13819862785aa870330c4ee14681a66189e1950ec0cc313b85810ce9862770a1a0e530c4e8b834e0a6189e142a1c74c313c2b54382986277082b15330c4c6570760661898c1d6a9825313,0xd1685888dc31302dc1a32b862785ad522070c4ee1467084e189e02d8d560c313c05a1aae1862785a10ae330c4c0b7069ca6189e16b57380c313cc51740d18626354f086870c4e81704ccae189e02d8a961c313c05a152e3862745b822e070c4c0b7045cae189d02cd8169c313c2aa1d303862740b6264670c4ee168444ce189d16e08c19c31302d991173862785a9910670c4c51a5642ae189dc2c081cec313c058d52c5862780a1aa5cb0c4e8b8345c16189817068b96c313,0x542351ac081ae189ac4502e0d332c313508c05b1aa588626b1180b4354b90c4d5228b7068b82189ac4016e0d172c313948b8519c21a8627110354f085d10c4e8170699b2189d16e0d1624313a2d0b10dc862605b8345d90c4f0b5aa43121898d53c2162c313d46b0205d862780b6354870c4f01686a98e189d16e0d181c313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf42 : Safe 1 [3968,2144,2072,1104,1060,584,518,274] :=
  runRoot_sound 1 (pr := [0x100040000022000001100000088000004400000220000011000000880000040400000120000009000000480000024000001200000090000004800000201000000480000024000001200000090000004800000240000012000000804000001200000090000004800000240000012000000900000048000002]) (cr := [0x8a2e0a1adc31302dc1195b862785aa830370c4e8b704606e1898d5510d0dc313185ad52238627a8b4205c70c4c0b7045d8e189e16aa0b11c313a2dc11623862628af621470c4c517051d2e189ea2d08465c313c2d54460b862745b828c170c4c6168662ae1898d5510b15c313a05c9919d862740d502f3b0c4c0b722c57a18981ae458aec313c057418ab862785561ac670c4c616b5602e1898c2d0ac65c31302dc1474b862785aae8c170c4c515ec222e1898d5512b05c313,0x2356a8843b0c4f515d08386189e15d54310c313a2bb82621862630ae8654b0c4c51ae4c566189d035a83ccc313035b93159862780add11530c4f0ad5858d61898a2e0a3acc313d45a108d9862785aa88c330c4e8b70518661898c2d0cc4ec3131aaa2161d862630ae8519b0c4f0aea998361898c2ba1c46c3131ab54460d862699030b5aa6070c4d620517050bae189aa46a2d0818dc31358802dc118eb8626a9145b8231870c4eb20515ec444e189e440d5510d61c313,0x10c5d423ab862785d5418170c4e8bab0b02e189ea2e62045c313a06b5039b862605d7222b70c4c0d6e4456e189e02eb014dc313145ad4233862628b5a23670c4c0b73445ce189e16a80e19c313a2d611c33862628b9c21670c4c51756a02e1898a2ead0c5c31302eb9a14b862785d54b8170c4f51707022e189ac40a1dc1474c313548d457421198626b118575511830c4d5228aee0a306189bc40c2ba198ac313c881ab5442c586262877052b30c4f0aeaa2066189d15dc140cc313,0x116ac1e22b862630aeb56030c4f016bca0661898c2ba158cc31302bb828e9862785755d1830c4c515bd84461898d5aa2560c313a06b93159862628baa0f330c4c0bae4c5661898c2b74454c313c2b565631862630b5ab0330c4c616856366189816e0a3acc313c2d574619862628af611330c4c6aa895866189aa40a2ead421c313508145d5a2338626a1005d7344570c4d5230baa80e0e189a845175611c1c313950145d9c21386278574642bd0c4e8cea80876189d19dc110ec313,0x8a2b7b10a4313143b828e98627a8ae842330c4f0aeaa2306189d15dc1460c3131857433158626356a8858b0c4e81ae4c8ae1898a35c9915c313a06b502f3862605d722c570c4c0d6e458ae189e02b7418ac313c2b561ac6862740d6a07470c4c0bae4458e18981adc88b1c313c056e82a5862630b5aa6070c4c517050bae189ea2d0818dc31302dc118eb862745b8231870c4c515ec444e1898d5510d61c313ac519419d862605b8232bd0c4e8d5606076189b1ae08c0ec313,0x299030aeb54c10c4d523016bca10e189ac40a1dc142ec313548d457420638626b1005770463b0c4d5228aee08c62189d640a2b7b1114313c881ab544358862758d7050570c4c50ee0a1ae189815dc1195c313c2baa830386274577046070c4c6ad510d0e1898c2bad5224313d4574205c86260577045d90c4f0aeaa0b12189d15dc11624313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf43 : Safe 1 [3968,2144,2072,1104,1060,584,518,273] :=
  runRoot_sound 1 (pr := [0x100200000110000008800000440000022000001100000088000004400000220000010200000090000004800000240000012000000900000048000002400000120000008080000024000001200000090000004800000240000012000000900000048000002]) (cr := [0x299030b5c56064c4d620616c0ac6c989ac4016e814759313c91c2d8ae8c32626b1185a10b1c64c4dd226146ac44c989b446154199a1c31302dd0295b262785b15d0364c4f0b421646c989e15419915c313185ae2a23262630b6055c64c4c0b7409d8c989e16c573119313c2d085723262730a3561464c4c616c0a3ac989e16c533159313c2d08472b262740d0575170c4f0aa0ce82e189dc250838e9313a25c1381d262784aa8703a4c4e81a066aae189e15414b15c313,0x1c2a833343862744ac654464c4e89727a88c989d12e4c51193131a2b83a232626b11409704e564c4d623012d08b8e989aa4512dc13819313588c25aa870326273118096885a74c4f22309550cc0e989d025c13b19313a25b82623262784b550c464c4f09550c88e989e025a118dd313a25b8281b262784b5510364c4f012d10a6e989e025a1385d313c25a9e80ba627809688d174c4f09550e02e989e02508b95d313a25c1382b262784aa870564c4f012885aae989e1150cc15d313,0xe15d085919313c2b506645862630aeb8a884c4c615d81570989815dd02761313c2bb15cc4262784b5aa2064c4e6158d58509898c2bb028e9313c2bb14cc5262784b5a7a034c4e819c15d46189e15a833a0c313a04b8272b26278096845c74c4e896e09c0c989e12d543819313c04b442d3a62784aa866074c4e01ad08e8e989d1ad816119313c35a98c23262770d6061464c4c616b8ac0c9898c2d8158d931302dd028eb262785b15d1864c4f0b421638c989cc28d58899313,0x299030aeb8ac04c4d520512bc168c989ac40c2bb02b1931358802bba051d262792385762ba304c4d623096b54380989ba44c2b1ab111313688c2b506668862758d7408564c4c0aee814ac989e15d8ae819313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf44 : Safe 1 [3968,2144,2072,1104,1060,584,518,268] :=
  runRoot_sound 1 (pr := [0x2010000008800000440000022000001100000088000004400000220000011000000880000041000000480000024000001200000090000004800000240000012000000900000048000002]) (cr := [0x1c05728315662785505858acc4e81ac4c88e989d035881d1d313a35811c23a62606ba222c74c4f0d532308e989e02b94152b3134c894578206c662699144ac64688cc4d622897260d11989a64512bc11a23313588a25c991446626d11065857488cc4e8958c88b1989d12e4c1163313a2578222c662744b932058cc4e515e08531989d12e4c5063313a25782a0c662744b93d418cc4e0cb0ae831989c02e099ce5313a25c1161ca62604b822eb94c4f095521872989c1960e9163313,0x1688c2a833868662628ba050d6cc4c0b7408cad989e16c54181b313a2dd02303662745a160646cc4f0aa0ce1159898c2d715223313b86ac20656627a8b6040b8cc4c0b7408bb1989e16c541623313a2dd022c4662745a1605c8cc4f5144cc151989dc35610b0b313145d028e96627a8b604232cc4f0b62a2305989d16e81460b313a2d0b08e16627a8a266222cc4f0aa0ce505989e0258a961d313a05993223a62780942a5c74c4e897045c0e989812e08b95d313,0x299030b5c54c0cc4d322e1ab081b1989ac40a2e8142eb313548d45b020636626b1005ba0463acc4d5228b7408c61989ba46a28998313313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf45 : Safe 1 [3968,2144,2072,1104,1060,584,518,266] :=
  runRoot_sound 1 (pr := [0x102000001100000088000004400000220000011000000880000044000002200000110000008800000420000009000000480000024000001200000090000004800000240000012000000900000048000002]) (cr := [0x1c25543a4466278096c5486cc4f012d0a98d989d12dc1181b313025b8232b662784b552206cc4e812cd814d989e025b1560b313a05b3262166278096855c2cc4c096e09ca5989e12d57380b313a04b360d1662784aa87602cc4d52281ad89911989a645035b103a33134c8a35b02384662699006b744458cc4d5230d6a64611989ba85035d182a3313a26b82225662784b4642cccc4e89aa64095989d035b13063313a06b6218c662606b744298cc4f0d6a77031989dc35118463313,0xac45025c1332b313508c04b62a586626a9140b664c88cc4d623012d0a971989aa4512dc11703313588025b822e5662761140966c0b4cc4f22309550e981989d025c13363313946b8262c662744b704588cc4c096e08bb1989e12d548623313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf46 : Safe 1 [3968,2144,2072,1104,1060,584,518,265] :=
  runRoot_sound 1 (pr := [0x4100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x2a118096c6ab04c4d62300ec19570989aa46a2bb02119313588c2bb151182626a91457740a304c4f247096b57380989ba46a2b133111313688c2b5067282626287740a564c4f0aec5440c989d15dd02819313a2ba161232627856a0ce0a4c4f012d8d50c989ea2bb020e1313c2bb150c426274577409884c4f096b5740c989ea2b1330a1313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf47 : Safe 1 [3968,2144,2072,1104,1060,584,518,261] :=
  runRoot_sound 1 (pr := [0x42000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x14c818575c5488626a118096c6a90cc4d523515d8102e189ac4015dd022ec313588c2bb150588626a914577408b10c4d623096b54881989ba46a2b13305431302bba046b862785762a0870c4e8aee8110e189d15d0b031c313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf48 : Safe 1 [3968,2144,2072,1104,1060,584,518,259] :=
  runRoot_sound 1 (pr := [0x440000022000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x289158d740a0acc4d62050ee81435989ac4015dd0232b313588c2bb150606626a914577408c0cc4d5228ae858191989b44615a833845313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf49 : Safe 1 [3968,2144,2072,1104,1060,584,515] :=
  runRoot_sound 1 (pr := [0x401540600aa0308800000555122200000111000000888000004440000020088ef110000008400000200040000012222400080000020002000000b334000400000166680008000002ccd666801119a0004000001666b33599a00000895406002a91c01540600aa031551200088ef088008a4400452200229100115108a,0x12000000b334004000001200000090000004800000240000016668000020000011000000880000040040000012000000900000048000002224401888910064448803000224401880000024000001200000080000225501820000011000000802211c01100600880300000000112a80c895406002a91c01548e00aa03,0x9000000480000020000022000001110000008880000044400000222000001080000044000002200000110000008800000400800000240000012000000900000048000002002000000900000048000002400000120000008008000002400000120000009000000480000020020000009000000480000024000001,0x2400000120000009000000480000024000001200000090000004020000009000000480000024000001200000090000004800000240000010080000024000001200000090000004800000240000012000000900000040010000008800000440000022000001100000080400000120000009000000480000024000001,0x44000002200000110000008400000120000009000000480000024000001200000090000004800000240000012000000900000040200000110000008800000440000022000001100000088000004004400000222000001110000008400000220000011000000880000044000002200000110000008800000404000001,0x840000022000001100000088000004400000220000011000000880000044000002200000110000008800000440000020440000021000000880000044000002200000110000008800000440000022000001]) (cr := [0xd19852b06a323a160c4acd464746614741a8c8c651819d35191dd9851d06a323c2b840acd4a4758106ac9a948e87887a835291dc042c566a523a0c61ea0d4a46e8c46ac1a948c6788163352918ae0d4b06a523a302c4acd4a477661c341a948c5d1805d35291d058d1d06a523c0b980ad5464629705cc2a8c8c53a061d55191d07312b0aa323a0e623a15464748cc4742a8c8f005c0e9952958cc0c6b32a52b1b02c3a654a561e219b04a94ac1583163951958c5874c12a52b,0x8d70625652323a04d6960b4a462d44587069c8eeb885290d391d14e0a521a723d7096a20b4e4770d2d44169c8f5d60a582d291d1a8b0b05a5231740ae60b46462e6343416948c0ba06753529187710cea2a52306c619d454a4635646161a948c6ac8b0b15291e15c20566a523a1e219d454a474158312ba8c8e831867515291e1442c336a523d4322c2c54a46356458c1a948e878872835291e1442c566a523c2962c60d4a478510b0e9a948f5058b18352918ba0613a6a323,0xd14b1a3a0a523d7216b8194647705ad8c328c8f5d60a5865291e1a852b0ca32318d830b9a464619b8695848c8c5360633a9191d06b1a5612323a0dc1895a4647a810bac8a948c3370d2869191d06b1a50d232314dcc095a4647a810bac1a948c5370d28691918a6c0c6ad2323a0d63462a4647a8129ac16948c5b0319d29191d158d2b052323a2e0c4aca4647b085d6454b48e834661d89191d0680f5712323a0d635622464748a3315c48c8c6b06173291918770d2b052323,0xea058eb20a523d4562c6414a4743b833852948c5d5c00d65291ea033ab06a523b856316294a4745cc33a82948e8b1867505291ed5916162a523d451987094a4635ac58582948c5d73019a52918bae0c42ca523a3561ca414a47a814bac88948c6b58b08652918a6e604aca5231ad02c2d94a47a814bac18948c6b58b08652918a6bc06aca523c2d62c2194a47a8159ac18948c5af018d652918b5e021aca523a2e0e52194a47b0a5d6458948c5ae0d4b05291dd730e1a0a523,0x1d4dc2b81c462631166ac388c4c622cd5871189e1489462e2713d69a3181c4e262dc2518b89c4f5ba8c6071389dc0d9710e2713c0ba220ec4656017b072d88c4f0303ac4b5189d058c1cb6231306ea188ec462631ad070588cae6206b5916161291b8450ee219d42523308a0d8c33a84a47311a8ac8b0b0948c6b5c029652918aee80334a523a35d003594a4743b033a82948f502c3590d291ea2b16160a523c2d700a594a4785ae01592948e877072905291dc288c1aca523,0xd17062c662313a331ab80c46262d06634389c4ddd853a831389ba05d44262713d5d38580c4e27abb88b0189c4e8748d6031389bb86335062713628b3504c4e26eeb8530189c4f562cd4831389dcf51a906271319dd4180c4e27731a6a4189c4e8744b8331189ddad6340623131750e88cc46262d758d0188c4c5a1c77031189ea687350e2313c0d1a88dc4627a915cd4388c4f535ea20711898c6bc2c0e231314d0e6a1c462781a26a1b88c4f53750e071189ea689ab0e2313,0x3110e814636189c4f221d02983531389c440ae918d822713888a46158b1c462711143a4636089c4f220574198d11389ba0518d32271315d231a244e2748c2b15c88c4e8748c6891389ba01a35322713740a46a644e2748c28b1b88c4e8746360313898ae838d122713740a3186c4e26e814c18d89c4c5748c60b1389d0e918c16271315d06622c4e26e8060d4d89c4dd02c1a9313898ae8c6c062713a460c58ec46262ba2634189c4c5a0c1a9713898ae8b9c062313,0x8d5ca056623130ed83560c462768106ad988c4f50e0d58311898d6c0eb062313ce8220a6c4e261d306ac588c4c6ae1029b1389d14e1ab0e231318d83561c46262ea4414b89c4c5360d5871189ea283052e2713b7623521c4e2771d31a0389c4c6b6034871389ea6873511a313c0d1a88e34627a915cd4468c4f535ea208d1898c6bc2c11a31314d0e6a234627702e0a1d88c4f5045813ad191ea0c0e895a313d410e056b46478521c0ad68c8e8c5d810ad191e443a01b06a62713,
0xda081748da31318db0561c4626352e0d03a8c4f0aec201b1389c14ba340ea313941ac681d4627a9158d03a8c4c636c0e871189e740305362713c2bb00a4c4e2745304b8368c4f52209706d189e14d1250da313c2cac0b0b462745cc6ac188c4ed130d5831189eb1e1ab06231318d81d62c46261dd4880d89c4c3a6519895189e14c63312a313d41b066254626e9160cc4a8c4f0a687288d189877510526271316962bc2446278574814c89c4c5218af5911898c6d0eb122313,0x346834ac328c4c5d44b0865389d0e897070a313bb5ac682146262ea1d11c28c4c5aeb1a0851898b438ee10a313d4382a0e94647a815c09d28c8e8b83918a5189d14650374a323a0e81b82d46274675c08528c8f2203ba910531389b44074d835622313c88c2bb0814c4e2711145398d5888c4ea2053a01ab71189d446a43835622313c8818db03ac446261d360d4388c4e8a731a8711898a740356e2313d48706a1c46279d00d14c89c4c3bb502991389ea0c1740da313,0x8b00d4caca713174a019594e262d03532329c4f062e95831189e158b0570a3130eca2e6214627a815c0ec28c4c5160b9b85189ba2c17310a3131aba2562146278574095c28c4c5ac6ae085189ea0562c70a3131431ab9614627a815872c28c4c6b43958851898d5ca0570a3130ed835621462768106adc28c4f50e0d58851898d6c0eb10a313c28b058d946261da34ac428c4f502b16385189ea0382b94a313c30b2c61946262e34094b89c4c594695865189d14682b8ca313,0x16880eca34ac14627911a882b16328c4f2205160d2b65189e446a0570570a313688746834ac146279118682bb1828c4c3b28d2865189ea05704aca313145834ad94627a815c16328c4dd1a0d2865189e158a2c70a313d441458d946272ec3570328c4f50250e565189da30d5c0ca313c3416c61946261d9468c528c4c5160d1ba5189ea0570394a31374683462946278682bb0328c4f0ac4163a5189ea2062c74a313d40b057194627a8826ac328c4f0344728751898ae6034aca313,0xe7403603627130e994662c462785318cc588c4f506c198b1189ba45833162313c29a1ca1c46261dc6814c89c4c3a68d5891189d14e1ab0e2313d481588e546278522cac388c4f500d829713898ba118c0ea713940a3185d4e2770a46303a9c4c6b2834871389bbb0a7510a713740ba88614e27aba70b0429c4f577116085389d0e91ac10a713770c66a214e27a82e881d88c4f5045613b11918a0c783b62313a0dc1c62c46278521b0ad88c8e8c5d610b1191e446158b058ca313,0xda0e1ab122313748c356244627852c5ac488c4c3a65198b1189d14c633162313b41d0662c4626e91a0cc588c4f0a58b2871189e740305362713a2983561c46262e3a011da8c4c5060d5d71189e14d11d0e2313a2c63560c4627a812b119a8c4ed1a0d5831189bbb41ab062313c2b16560c46279d02c14989c4c3a60d58b11898b8d0c472a3131488356ec462631ac4ac588c4f0ac582b311898765173062313d40ae074c462628b05cd988c4dd160b98311898d5d12b062313,0x2359540c328cac6d43528651918b4183531a71315d173821462745c18b1c28c4e8cc6ae0851898b4198d11a713d440eb1294627807606a528cae8383918b5189d18550374a323a2e81b82946274675c08528c8f2233a01b0531389b44074ca35622313a88a298c6ac44626d102e3a5023a8c4da22d0741ab11189b443a46835622313c88c2962cac446261d328d4388c4e8a631a8711898b8e94072a313b41d06a1c4626e91a0d4388c4f3a01a2991389ea0d8046ea313,0xe1688e50ca313a2c6356214627a812b11d28c4ed1a0d5885189bbb41ab10a313c2b165621462745980d6129c4f502b163851898b80d2b74a313d43105729462631a1cac4a8c4c595819d851898b409ab70a3131666067614627abc26ac428c4f062e95885189e1656058ca313a2e635621462768986ac428c4f58f0d5885189e118bab10a313c2dc05719462745c34ac328c4f5103163a5189ea2882b8ca313c28b2c61946278415d42328caf016c21465395e00d9428ca72b,
0x1a88a2c634ac14627911a812b16328c4da22d1a0d2b05189e446a1d10570a313688776834ac146279118562cb1828c4e8b18d2865189ea05704aca313b46834a194627a874416328c4ddda0d2865189e160a2b8ca313d409458d9462728c3570328c4f50250e5651898a28d5c8ca313c2b16c62146278582b16328c4e0ae8ba065189ca2b1740ca313d40958959462628ac5d2328c4f0ac596065189e16501d8ca313a2c1a56194627a81608eb28c4f502c15c651898a20d2baca313,0x8a1e30594a7130eca34a0b4627a815c12968c4c5160d2b2d189ea0570585a313746834a0b46261d360d4468c4e8a731a88d1898a7403571a313d48706a2346261d34694468c4e8a70d286d189ea40ac5722313d43220b294e262e846a4389c4e5028d4971389dc283058ca713b8523521c4e26e814634c89c4c5748c6891389d230ac5722313a1d231a244e27702c282d68c8f5043505ad191d06e0e415a313a311540eb46474622b82568c4e8c5d500ad191e446160ac570a313,0x1c90143d4c1614e26d10e91a0d2868c4f506c02b71189da0e1a511a313143d48b214e26e918694468c4c3a651a0ad189d14c63415a313b41d0682b4626287a982529c4dd2341a0ad189d14c1a50da313171d00aec4627a862c16129c4c5060d2d6d189d1631a505a313d40ae094b462768d0694168c4f50e882c2d189bbb41a505a3130e9946a23462745318d4468c4c5c74a03b1189da0e83511a313748d06a2346261d30694568c4c5c6862b911898a441a575a313,0x1d4414530b4e277082832969c4ee146a602d389896e12905a713171a04a634e262ca34ac168c4e8a3415c2d189d1a0d2b05a31317512c20b4e26e806c1a989c4dd028c6c31389ba05306a6271315d231b044e2748c2b16388c4e8748c6c113898ae8331a22713d4170541d4647a822b813a8c8f506075895189e00bb0352a32ba0dc1c8c546274622a81ba8c8e8a740dc15189d18bae042a3236880e9946943462751145318d2868c4da205c74a0571189b445a0e834a1a313,0xea0d10395a313c2915d81c462785b80ae168c4e8b869582d189ea2062c66a313d4510570b4627851658c168c4c3b0d031b1389874e1ab12a313a29c356234627a902b11d88c4f0a459588d189e14582c65a3130ed1a560c4627a8158b1988c4f501c15c35189e18596305a313d40360b0b4e262e846a6069c4f51418252d389ca051a985a713b85060a634e2770a46a6069c4c6b283610d3898ba11a505a713b74234a0b4e2770a0c16169c4ee060d282d389ea01a2c31a713,0xe16560585a313a2e63560c462768986ac188c4f58f0d58311898c6c0eb1623130eea20a4c4e262d385d0468c4f3a01829b1389ea0b17411a31314bc2dc2346263572815988c4c3b60d5831189da041ab662313d4383560c462635b03ac188c4c3b8d02c31389874d1a56223131ab84094d4e274538695868c4f520562c71189ea0d10571a313c291658c346261d34694388c4e8a58d2871189ea0c0c572a313b7006070b56262d386b0388c4c3ba9031b1389c14e1ac0ea313,0xba341a560a313c3415d8c146262d706b0328c4e5d98d6065189ea04ac4aca313b4663581946278682bb0328c4f0ac4163a5189ea05823aca313b461017195627688342c32ac4f0344728751898775220a627130e9b06ac446278576102989c4e8a731ab111898a740356e2313d48706ac4462631b6075888c4f3a01a2195389c740a4632a713941a3381d4627a9146703a8c4c636c15871189e740305362713c2bb00a4c4e2745386ac388c4f5220d5871189d10e1750e2313,0xda341ab06231377683560c46278562cac188c4f3a0582c253898b4b1ab822313c2ba4094c4e262e34316388c4c5218d5cb1189ea1d10530a71318da1cac446261d344d4388c4c53a0633951898a701356e2313b700e031956262d2c6b0388c4f0ae9021b13898a431acae2313d43a203294e2631b4394388c4c6b0315c35189da3060c662b13b4318b80c5627a815872988c4c6343958b1189e158b058ca3130eca34ac14627a882b16328c4c5160d2b65189ea0570570a313,
0x8b8e80572a313143c60d0d4e2629c03d6468c4f0b0562b85189d1631a560a313d40958b19462768d0695828c4f50e882b85189bbb41a560a313c2b1658c146279d00d82989c4c3a651ab11189d14c635622313171d2811d4627683a0d5888c4dd2341ab11189e14b165622313ce80688654e27a836011ba8c4f5068af071189ea4515e0e2313c2982d61c46279d00c14d89c4e8a60d5871189da440c676231314183575c46278534474388c4e8b18d5831189ea05703a62313,0x8a1ea60b0a713748d0694346279d00d16189c4c3bb502531389ea0d8058da313941c357034626287a914c89c4ed230d5c0d189e14b16c622313169706b03462785761021a9c4e0a5d1ac0d189ca0e63581a313143d4c0654e2769198d6068c4f0a58b2c0d1898776a0432a713d41a2cc234626287a9064a9c4f5228b308d189e14b16c11a313ce8060b0d4e278576012929c4e8a60d2b0d1898b8e8058ea313d43160a614e262830695d68c4f0a688e50d189c14d0f511a313,0x3b5a687017144f0d445432e189ebaaa1c05c3131b0b1560b862632166ac170c4c5b950e02e189dda942981c713bb5281b038e2775c703587144c6546c0d2e3898cae181a5c713bb036e2238a2756ba830171c4eea551a02e389e446740360b0a7136880e994695846279118576102529c4ea228a631a561189b440b8e940b1a313688b41d069584627920287a982989c4da21d2341a561189e44614b1658c23130e9946943462745318d2868c4c5c74a0571189da0e834a1a313,0x8ba88ab0cc31317511d2198a2636a98b0330c4e8d489852e289da7543381c313b460620cb962746a30a597144f0a2e34b0e2898d6832961c513a753467038a2769d50cc470c4e87461498e289e0c6a6911c513a753466238a2771b86ac17144c560d9a82e289ea05d4325c513b9d226a0b8a262e36e0c17144f5d445582e189eaae15c05c3131b0b1560b8627adc252c17144c536e0e02e289dc05c6865c513b80b4384b8a2635a45cc17144f0a2e3582e2898d6832b05c513,0x8af154112c713c3515830b8a260d116a1bb0c4c5c6aa0c0e389e1750eb04c513a2e1583198a262b1ac54831c4c53a8744662898bb3ac180c513dad0e3a418a262eaeb0603144e8b8560b862898a6b130acc5131759a82198a262ecf50433144f6b58b88662898a43b350cc5131ad7a82198a2771a33d433144c5cedc08662898a358a90cc713a06b152198e262ada830331c4eeb84748662898aedc0c0cc513d73aa870186262aaeb1a030c4c5772a1c06189eba889d0cc313,0x1508068cb0ae566268902d856a202dc4f0d48b0171a8983740ac0eb31306858591d66262dd04a432d44e8a3342585989d18510bb0b5131ae0518256e262ea1d8442d44ee368c5891a89ac4506e09d11c313988c2e0eb0618a26a100da22d4370c4d620578d54182389d06b190ae4313635c0a14c8e260db8355890c4c1b42d43721898bab069624513c0d1a262b8626c6b8442931c4c0bad60c2e289836e11561c3131756252c18a262bc55060b1c4c0bad6098e28983ae11615c313,0x8b86aa1063713a2dc1404c6e260dd450e18d44c1bae81831a89e16894847372318436a10a6e578086a1314dcaf0156a1c29995d184ab0a5332302dc46a646a2629b950c48cc4c4b66188a5a89c170aa8263713035c143616e2635b823042dc4c4ba0b88a5a89c181aa83637131ae8118296e260dcac0c58cc4c5b30d4885a89d190368323713b7612a2216e2635c690c48d44c6aac14885b89eb30aa910b713b821683216e26355453042dc4c6aa8b0885b89bc461a8b08663513,0x106ea1d80c6a263522a811adc8c612b58529991842e94385332ba04b9074a664628d5d8114cc8c5d5581829991eb30a55063713170aa884c6e276e446b018dc4ecd417a831a898d69544063713d70ad580c66262aa34ac18cc4c5d43a6031a898ba8761063513169d6060c6a26a1105c0d5418dc4d6200d740a1a5b89aa40d6e81180b71358814dcac0c466279a025b30d482d44c6b7408885b898a6e5600e3313c2a9451096e2625d28ac12d44c4b8581d25a89896cc3504b513,
0xd230ae0a63513a40da074c6a2775c1a9418cc4c6a8356031995e01572846332b155d4840c6e4786a2c2198d44c1a32c2b959898b615a880b713b740d620c762776942a418dc4c5af4a0831a89dd7070d063513165d4860c6a2768c434218ec4edd8a10b11d89d1b0350a63713b76284a446e262eb814608dc4c1ba876111a89dc4da26623513b8034435c6a276ec509418dc4f403534871a89dc4da260e351317223580c6e2745c43a218d44e8b8511931a89897506b063513,0x8a6e81581b31314d0b0b2366260dd28b086d44c5c358a105b89d16e11404b713c2d0a50616e260dd44a1c2d44c6b6294105b898d6a82908b72306d9a50c16a2745c2c2232d44c1ba894465a898374ba00cb5131ad9610196a277296e8182cc4c6565503059958da552860b31302dc22b096e2605d6c2198d44f03466a0b19898a6e0d582331306e81d8456a2635a54a088dc4c0bad84171a898c6e0d61633131ad2a500c6e2771a961418dc8f2ba835031b918d75054063713,0x1c2d190759862781433943b0c4c6b5581866189c170886acb313a2e116a196627821acac18cc4c6ad5818a61898a2e11670b313b85098ae1862606b844ec2cc4c6aa8958859898d6b54310c313145194ae1662780aa87342cc4f074642585989e0e8cac10b3131aa0e5621a62781aa8704acc4c51708ab85989dc285056cc3131aa835621662635ad610330c4de230b84b0865a89ac4506e0a0ae331350814d19615c6626b1025b8a9410dc4c0b710ac31b89d06cc10b1b313,0x1035c2274c66278642cac18cc4c5772c28319898c0dc22763313d41a108dd8626283720e4acc4f0a50b18b1989e06dc9e163313548145c22d196626b1170a1382b30c4d4220d70883a5989a8451ae113a0b313c88c321658c16626b1035ad581830c4ee142703a6189c1ae110acb313a35c22629662635ad580330c4c51705a385989c1ae083b0b313a35c13a2166278642d8c42cc4e8172623a6189d1ae1150cb313c32165819662781955103acc4e81464e566189d168ca30cc313,0x14c814bb961446627a834261cb0c4c506e50475989814dc22ae331314bb9602c66262837059c8cc4c0a6e09d91989e14a16b123313d41a108f58627a83421a3acc4f0a50b28719898b8dcb50e3313b81a3215e8626283560f3b0c4f0868c9876189e14a12b16331314bab0a34662628b940e1acc4c0b7089d31989e150b2b06331314dcb0a1c66262834651cacc4c506a81e95989806d193d2b3131b142562c6626297961458cc4c51708b331989ea284c466c313,0x1a05193b19862630aac0f330c4f094655866189e128c83acc313c2a11ca19a62631aac0c3b0c4c517281ca5989816e113b0b313c2a165621662631ad50c4b0c4c514651d85989e168c83b0b313c2d195621662631434ac4acc4f0b550e085989c170883c6b313c2e113c0d6627821acac42cc4c6ad5818361898a2e113b0b313d45083b21662784435ac42cc4c635a83076189aa40a0dc22ce3313588d41a1311d8626b102837281cacc4d6200a6e113b1989e44614a165623313,0x1a05c988cd862781b844c5acc4f0c857602e189d07558511c313a01b908dd8627403468b4acc4ee06841c95989e14a15c15c3131a9d54c2b8626b1028b8451d2cc4d623514281d85989a84416e11074b313508c0dc2278566279118542cb182cc4d620635ab0316189ea2850394b31382dc22159662781b844c6acc4c635ab00761898a2e0a3b0b31382dc10761662781b82784acc4f0a85b18859898a2e114acb313d450a0b19662781b84583acc4f0a8596065989e1655440cb313,0x1c88c2942bb038626a11443aac2870c4e806e4c396189dc0d0a08eb313c29b8441d6627443aac0570c4e8068ca695989e14dc1312b313c2942d81b8627403464e3b0c4e806ac1e76189810d193cec313c2941d82b86274439614570c4e81468a635989dc2850386b313c2dc2260d66278542bb0170c4e89aac282e189dc0d08672c313b81a1073566278528574470c4e83b55a88e189d00d503d2b313d41a321666627853464c4acc4c6c50760ae189d10d58519c313,
0x1c2995501c66263035583370c4f0868ca86e189e10d190adc31318daac01b8627a8a140e1acc4e8d468a035989d06e1160eb31318d6ac02b8627a834261cb0c4c506e504d5989d18d1a212b31318dad50238627803550f48cc4f0a68c8591989e05d195123313c29aa86246627a8a13819b0c4e87468a035989d1ae11306b3131ad6ac00b8627a834281bb0c4f506841c959898c6d6a015c313588a01b9311d8626991403468a6acc4d622e06850395989a84614dc2262b313,0x1a35c2274166278642cb182cc4c6b5ab0306189d02e4c474c313a35c22a1966278642cb032cc4f032aa2075989d028c9cacc313c0d19561c862785a320eb30c4f0284728769898d6ab030cc313141b8455c66277034282b70c4c506e113b1989ea0d083b2331318d506ac4662631b5a83070c4d62350684e076189ac46a0d0a072b3134c8a31a345056626a1141d70898acc4d620636b5600e189d18d19412b313a0eb8262566274037261eb0c4f506850475989d075c220eb313,0x8c6d5430e4313145ca070d662605b844e98cc4f0a85958319898c6b543164313141a3295c6627803550e68cc4c5068ca3b1989e14d190763313c0ba32b04662631a8395894c4f0a6aa1c119898a0d528ce3313c29a3215c6627853465438cc4e8c6a818b1989e00d544ce3313141a3295c6627817465058cc4c635072872989e14d5440e331314519474c662785a320e98cc4f0346560719898c5072b165313c2d54380c662628b845a32cc4ee14270566189c1ae11074b313,0xd00d193b1c313181aac0f386278434655870c4f0868c83ae189e14a11ca1d31318daac0c386274035317470c4f0368ca88e189e06d190b1c313171a9c02b862628b8451d2cc4f514281d85989c16e11074b313a0dc22d4366278542cb182cc4c635ab03161898a0dc22ce3313b81a1315c86262837281cacc4c0a6e113b1989e14a16562331318dad50c486262837051cacc4e0c68c9895989e14a16b0e4313a01a3275c8626303550f390c4f0868c9876189e14a11d0e5313,0x2b117034270570c4d620506e11475989ac46a0d0a0763313508829b8441d6626a1141d7089d0cc4f2230a50b2c61989ac40c6d6ac0c4313b81a1381d8627a834281cacc4e0a6e110ad989d075c2262b31318dad58038626283705a38cc4c506e0a3b1989c14dc10763313a0eb82744662785285b188cc4e806e4c4761898a0dc2295b313d41a14163662741d708a86cc4f0a50b2c0d989e14caa881b313141b82963662741d705446cc4f0a50b608d989d00d19395c313,0xc16e1150d931300dc22b1ba62741b1680374c4c5d2a700ac989d02e09cb1931382dc15623262601b82ae474c4e83568188e989e0550e511d31300dc2272ba62781b14cc574c4f02a88e0ae989d06658315c31382e11562b262605c22ae174c4e8b168182e989e0a88e505d313c254c5c0b862740b844ec64c4e0b70898ac989d06c58311d313c0aa23a23a626359550c464c4ee1464c58c989d168c83d19313c2d19076326274652b94664c4f0d541588c989aa40a0dc22d1b313,0x1ac5c1a82c2627a8a13a2384c4c0b706ac70989d16b58382131360dc1ab04a6263554395884c4e8cea81d10989dc284f0761313a35c1a0ec262746ad40c584c4e8d70698b09898d6b5280e1313b850988ec262745ad610384c4d83706a0b29898d550e50e1313c33aa881c262605c1ab1d84c4e8ad60e0b0989b1706ac0653131950e562c262633aa518384c4d622817089cac989a84416e11561931358800dc22ae3a626a9141b1681874c4f22302a88e50e989ac40ba54e0a19313,0x1c2d4c5819862601b8351db0c4f035a7a0b61898c550e316c31314bcb082b8626b11a8b0274464c4d5228b6358380989aa4506b8b40c5313588174ad3828262758ba050564c4c0b740ac6c989d16c58381931360dd02b03a62785a10ae464c4f0ca0b630c989d02e11395931382dc22ac3262601b8455c74c4e8362d030e989e05511ca1d313174a9c143262746b8450564c4e8d70884ac989d1ac4e01593131ad89d0232627458d60e0a4c4e8ae2d0306989e12b4c5c0c313,
0x1d41ad09ab862781b5a98570c4c63550e0ae1898b8bcb415c313588145c1a8e98626b1001b83563b0c4d522835ac1c16189a64316e0d580c313c8818aa1cac58626b11467540e830c4c03706ab96189d06b58312c31362dc1aa218627467540c530c4c517051d66189806e0ac6ec313a0d58381d8626c5b82b0330c4c62a8958761898a2e0d4acc313a0d6b081d8626c5b8350530c4c62a872876189e15d5440cc313d45193159862785a320eb30c4e8b4641e661898b93b2b18c313,0x1c2d6a0a0b86279834283570c4c036b196ae189e06dca615c31318dad402b8626b1170342623b0c4d620506e0d4ae189aa4506d6b081c3134c8629b83505862791031aa872870c4d6230a5d5440e189dc0d09872c313a0dad60238626c5370684b0c4f0a5d5408e1898a0dc14adc313a0dab081b8626c5370503b0c4c63551286e189ea0d193af4313a29a1a9b3862781aab94670c4f0a5aa20ae1898a2e0d4a5c313a0d6b082b8626c5b83501b0c4c62a8728ae189e15d54405c313,0x1a0d6b07058626c5b8356030c4c62a872b16189d19d503a0c313141ac651d8627a8342623b0c4c036e0d476189e06d69e82c31318d5438c5862631b5a818b0c4d422e0684f076189a84518dc1a0ec313588a31ad40c58626a1146370698b0c4d620636b5280e189d18dc106ec313a31aa061d8627463704c3b0c4f50684c3d6189d18d6a00ec313a31b8341d86278535a80570c4f0a68c856e189e06d190adc313c29aa0a1b862746b83419b0c4e8d5a81836189d1ae0d306c313,0xb14dc1aa24313a317540c586275837050570c4c506e0a3ae189806dc158dc313a0dab07038626c537056070c4c635512b0e189dc0d0988ec313141b8352b862741b5ac2070c4d8a6e0d4161898c6aa1ca1c313c29755103862758370433b0c4f0a6a62076189b14dc140ec3131714c4a2b8627703464c570c4f5068c98ae189e14d19075c313c0da320eb862781aab958d0c4f0a6a62c0e189e14d190b1c313c0da3216386278535314470c4c51706a3a6189806e0d58ec313,0x341b160e074c4d8b740ac0c989e168543919313c2a62d8c4262728b844c564c4f51429438c989c06e11561d31302dc22ae3262745b1681864c4f0aa88e50c9898ba54e0a19313b8509e12b262746b8450564c4e8d70884ac989d1ac4e0159313c2d898a232626991583706a0b0c4d62350684e88e189ac40a0dc1a8ec31358800db835638626a9141b5ac1c10c4d3218a6e0d582189e440c6aa1cac4313588a317540e88627a834274390c4c036e0d572189d06d6b0624313,0x20537055c8cc4e8a6ad0311989e14aa1ca23313a01b064e566277034281cacc4c0a6e11395989e14d8a662b313c29544705662785362818acc4d422e0684f095989a64518dc2282b3134c8a31b844256626b1146362700acc4d6206c6c4e811989d18dc1412b313a31b82125662746353804acc4e60684c6b1989814d832d63313c29b93c2c6627853626058cc4d623514352870989aa4506c6b0705313548a2d7168182626b102e95a70504c4c51740a3ac989806e8158dd313,0x5620506e81475989ac4006dd02b1b313548a0db160e06626990c53740ac0cc4d6228c6842b91989e44614a62d8c431300dba055c662741b62c188cc4d8a6e81511989d18d085723313588a01b844e56626a1128370898acc4d623506852871989a84406dc22ac3313588029b8455c6626a9145362d030cc4f2230a5511ca1989ac40b8ca9c143313d41a14a23662701b708a86cc4c0a6e1158d989d14d8b401b3131719538056627403704e58cc4e506e098b1989c06dc15623313,0xa64560dd0282b313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf50 : Safe 1 [3968,2144,2072,1104,1060,584,324] :=
  runRoot_sound 1 (pr := [0x400200450001002280080114333420200450ccd3334002211c0110060088030000801140001002280008011599accd333599accd333599accd044008a220045110022888011444008a6645]) (cr := [0xd1b4011acd523a36602ac9aa462e8184cd3548f0b1806b46a91d0b06252cd5231b16066a9aa4636ae01595548f035c02b2aa91d6062c1955523ac0c0d70aaa47463981595548e87a102b2aa91d19906b815523a1c20eac2aa47a8641ae05548e8cb01a52ea91837401565d5231910c6b0baa4629580d597548e818b0ac2ea91e16022969d5231740416abaa46f0c0846b954af10c40ab32a95b18881566552bc0b102accaa56360584e1954af601906b52a95e0816298e552b,0x8d7101570b5231ae204ad16a4602c6e9582d48f615061ca6a91e22a0c394d52300d598ce9aa46c6b0106b5548c0ce1a8d62a9181740cea555231ab211ac4aa460d8c33a85548c6d5c01566a91e06b802acd5231ab230b11aa47463980ab3548f0ae102b46a918b710c4655523c28858a53aa4605d0b0cab548f315102c66a918d5916340d523a0dcc04e1aa462b7810a53548f0a9877406a91d1a960468d523a3161ca81aa4635c580d53548f50c8b1a06a918771014acd523,0xea290c386a52314dc1ea444a4743a43d602948e8370629712918a45cd9a22523a35580d296a460dba00ab2d48c535603565a91e16c0452d3523142d4d8586a462d445c588d48eeb885a911a91d14e08d623523c2eb2a2c16a47ae12d4582d48f0b5014b85a91dc34b5160b523c2d8052d16a4740d2d2d02d48c61a554b05a91e16a02c2cb52306dc02acc6a4635418d612d48c6b8308ca5a91d1a862528b523a06a696846a46285758582d48c5ba00a965a918b7401564b523,0xea290c3b0a523a31ac0d594a4743b081ab2948e83706252d291da062eb3025231489aaa586a4619b701616948e81487ac65291d18d606a5a523a1d21eb014a4785a431632948ed03175c052918c4676c21a52316eb80d0b4a4741a03d632948c5c686352d291e1682c585a523a3561eb014a47a8129ad02d48c5226aab05a91dc2e01ca5a52314dc0394b4a4746ac0d592948e8b880ec2d291d1706252ca523d852eb3054a4631973c686948eec2861d31291ea450c3a62523,0x8d6b22c2c2523a356423588a4741b186750948ed1591a161291e745102359523c2d700a532a4746b580998548f0b5c02b44a91eb450c4651523b851183532a47681a3aca0548c5234aa961a91d075602b19523a35611b032a4785d6006a6548c5d5c00aaca91ea022eb80d523b856117052a46310f55286548ee15e014a5a918a6ac0394b523a35cc05592a4635a5812b4548c62e5cb1a1a91d17308d621523a2c619d422a47b56458585548c5bae03465291866dc058ca523]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf51 : Safe 1 [3968,2144,2072,1104,1060,584,322,304] :=
  runRoot_sound 1 (pr := [0x200033225699912b4cc895a0013342283422569a1a1146600ad33005699802b4cc015a686845199a004ccd002666801333400999a004ccd00206844ad3434229a002b4d0d002200000aaad556aab]) (cr := [0xd04560e8ec513035acb3058a274614b621b144f074307436289e1ad2cb82c51315e1498c58a262bc583a0b144f034562176289e1690c42ec513035ad980d8a2605b8e60bb144f0d692e0762898af0a6306c51315e60e80d8a26c6a2e219b144e8cc50633628981ab99906c513a30ad884d8a27431888e9b144f0d6b2e0362898ae8c6306c513628d710cd8a2785b9b301b144c0b73ce036289d181ac42ec513a03c4394d8a2785d59701b144c5c2c398362898a3621c66c513,0xed6874c05c51302bb3520b8a274615d1097144f57750602e2898cf0a6c05c513c2d0e910b8a2770d5d3017144f0a2ba212e289ea2b9a905c513d6bd4420b8a27456358417144f5b833602e289e148b4171c513c0d128ccb8a278514d0637144e8c45a1c2e289d1b0b4385c513170a697038a262e14d2e07144f0b48a316e289836894665c513c29128ccb8a2629a251997144c5b84a332e289ea0d97161c513b81b2e2c38a278574860cb144f03456c436289e1690d886c513,0xdc3535c0cc5131691ac6198a278514d11b3144f5b88b1866289dd4e7440cc513d6e05d8198a278574560c3144eea04b8166289e16875884c513dad0eb3018a26357450633144f502ba0c66289ed686e980c513146d58d4b8a27a91431617144f514862c2e2898a291a98dc513d41a18b0b8a262ea0b1617144c5358d610e289d3b3d4881c51306d19d3038a262e7803297144ed00b1a98e289db8060ca5c513b46046a638a2633b81b017144c1d83a60ae289e15d14885c513,0xd17062c2cc513170ae97018a262ea4074c7144c5ac635886289d18863474c513a2e18d6218a262e15d2c43144dd185235662898a36a458cc513d43a08b198a26e8146b193144c5cc8d5c06289ea1d0458cc513a0ea18d198a2743a46b183144c5cc535c06289ea08a2e70c513173046ae18a27a8340b9c3144e83a81a366289d068af40cc51317505d8198a27853456233144f6b41ae066289ea6e15c0cc513d70a756198a2635a0d7033144c638576066289e1683588cc513,0xea0ba0531c513143a29d0b8a27a822b1617144f502962c2e2898b9918ca1c513173340b198a2741ac53a07144c5cc534c0e2898a0ba2e31c513b43046a638a27a9028b9c3144e8d453302e2898b98b4c05c513d431433618a27a8058761b144f50460ec2e289ea0562b84c513173a01b198a2748c18d2b3144c5cc1a5c16289ea08c1d31c51317318d8198a262e74035c3144ee18306b86289ba2e031acc513d40b853198a2628ae0d593144c5d480ec2e289ea28c0d8cc513,0x3911a8a430ec3144f220506b83566289e446a052c570c513a88d43220d4b8a2791170a0b14c7144f2205cc534b82289ea290c3a64513740a31b0b8a27a814b1599144c5cc8c6b12289dc282c52e4513a1d231b038a262e629a589144c51b522972289ba0518d85c513141ae0d4b8a262e6463607144f50c883566289dc282c58cc513a35231b038a2628da8a633144f51480ec2e289ea08a2b85c513d40a4570b8a27a87403633144ee14114c6e2898b98b4b80c513,0x6221d185231ae289c440a36a4531c513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf52 : Safe 1 [3968,2144,2072,1104,1060,584,322,296] :=
  runRoot_sound 1 (pr := [0x100000006600ad33005699802b4cc015a6600ad199a004ccd002666801333400999a004ccd00201a002b4d0d002200000aaad556aab]) (cr := [0x81ad68186b523c2d12064d6a2605b302e1ad44e894621c35a898d6880b86b51312e98160d6a278512a219ad48c0da545835a91e145c8326b523c20ad030d6a5780b084e1ad4af082b21435a958c0d81386b52b1ac84260d6a578522a819ad48c0bab50835a91d1b0a8326b523a20c0b94d6a27468282e1ad44f0bac85835a898968c5c06b51302ca740cd6a2605ba68c1ad44e8c4581995a89d106819a6b513c2dd2160d6a2785ba42c1ad44c5b0631835a898ba681906b513,0xe1683417235131ad0698c46a2635a0d8588d44f0b48a3171a898368946663513c29128ccc6a2629a251998d44c5b84a3331a89ea0d971623513b81b2e2c46a2785225443ad48c0d6c28b15a91d1b115066b523c20b084cd6a578522e419ad48f0b4190335a89e04584272b52bc2e35c2856a4635b01318ad44c636421315a9581ad88b06b52303435405d6a578422c08bad4af0b4181995a89e171b0a0eb5231ad80c60d6a262eb884c1ad48f096884335a89c16880bc6b513,0x81ad741853523c2d12864c6a2605b702e18d44c4bae05831a89eba886b063513c289690ca6a4606d2d2c14d48f0a2ea1929a91e10574185352bc05a4270c6a562dd606414d48c5b8394829a91eb00a29663513b600c634c6a262ea20ac98d44c5945c5831a89ea0182b3635131ad12960c6a27a8128a598d44f514415931a898b0d03332b51316c17320c6a262ec202e98d44e8b05cc831a898b7094b063513c0da2885c6a2741c2d1198d44e8c45a2331a89d108b46663513,0x8b48d5c063513b86a6c60c6a2785a0d0e18d44c5b81ae031a89dd4e94306351316e06560c6a2785a2c2198d44eec2d85831a89ea2bd290635131ad14870c6a2774a352c18d44eec2c35831a89da36806a63513d48a20acc6a262ea441598d44c5360d5911a89ea0d105663513d45060acc6a276ec46a588d44ec070d4b11a898d6c069623513b7010174c6a2768c40d4b8d44c59b005d31a89da042352e3513b0618ba0c6a2635b052c18d44f0968a4331a89ed6894b063513,0xea40c252e35131651a98196a262cd40a632d44e8d8406c65a89e06d16066351314d1ac60c6a27b5a0d8c18d44f522ed5831a898d683630635131ad06560c6a278516c2198d44c0b5dc6031a89eb43ca9063523c2e78d40c6a462d0f54418d48c6c2c35831a89ea20a2c2cb513d40b058c96a262e3409598d44f502e14b85a89ea05c2970b513a28d056616a262ea258582d44c5c6812971a898b70d4b10b513a303067296a27468342c52d44c5d44b0865a89e169160663513,0x8ba118ba23513144a29ccc6a262cd4815c2d44e9160a7311a898d65069623513148945c5c6a2768840d4b8d44ed80117465a89dc28a5e0635131aca2960c6a2781b454198d48ee385a9831a91dd65c0b063513d48b3560c6a26359702c18d44e9d8555831a91e141b5066352302d3aa60c6a4776b506418d48f0a73d5031a918d6541906352b16e0d520c6a47ac02894b2d44f520612b31a89ea0582c64b513d40304acd6a262cd40a5c2d44e838419d85a898d6036162b513,0xd228b3310b51312d2358196a2784b458432d44f6b44b0b05a8981ad75030b523c2d12c0c96a2634b4521c2d44f0a2ca0b85a89eba890d60b51318da2a1196a47451611a32d44c6968a4465a89838594388b52b1acb08c196a278512d4432d48c0da5a8b05a91e145d5064b523c20aea0616a578415d2142d4af006ca1385a958da0a8d60b5231a1a2a1196a5780b610a32d4af006ca1465a958d658420cb52b1b4151a196a47a910514b8d44f520582b31a89ea01b05663513,0xdc291a981b5131aca0d8436a27a902c1616d44c5948d4c0da898b86a4531b513940a3530b6a276c00b1ac2d44ee14182b85a89d8291a981b513148b06b0b6a2728068d616d44c5c3514b85a89ea28225663513d601452e16a2770a08a5c8d44c6b28b0b05a89ea441458cb5131652357016a27a902b1542d48f510522b85a89ca051ac64b513d60148ae16a2748c2c19c2d44ee148d6305a898d6506c60b513d481455196a462e840d632d44f520517465a89d801a34acb513,
0x9446a4414585b513688d48160b196a27911a806c1632d44da205c3522971a89e446a28304acb513a88b60058d4c6a2791170a0c14b8d44f2206b2836161a89ea01b0585b5131652352c46a27a8a0c1296d44e5028d4c2da89dc2830531b513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf53 : Safe 1 [3968,2144,2072,1104,1060,584,322,289] :=
  runRoot_sound 1 (pr := [0x200000005556802aab400aaad00001548e00aa47005501802a80c015406005555802aaac00aaab2aaacd001e26800f11000005556aab]) (cr := [0xea68735063513c0d1a88cc6a27a915cd418d44f535ea2031a898c6bc2c06351314d0e6a0c6a27a8ba0701ad44c519c36115a898a2e2e406b513d44148d0d6a2628c63a21ad44e51852c435a898a0c78436b513a352c15056a4741cee108ad44e616864435a898a34acc06b5131468e884d6a27a881d061ad44c511e10d35a89c143c21a6b513a2bd8420d6a2730a2b061ad44c60e5d1035a95dc0174432b513d40b022cd6a4780b73281ad48f0b582a035a91d19d81106b523,0xe12d06865c513d85b0d60b8a2774c29ac17144f09451992e289d045a3385c513b8e9a860b8a2629b84ac17144ed1b01a98e2898a7502b31c51317510564b8a262ca352c17144f500c159ae2898d6894b05c513d409452cb8a27a8a20ac97144c5c681598e2898b60b9905c51317610174b8a2635388ac47144c5b84a582e2898a36ac6a63513d48a18b0c6a27a8a431618d44c5148d4c71a89ea0d0c5863513175058b0c6a2629ac6b088d44e9d9ea4411a898368ce9823513,0x8760b9906c513c2ea0170baa2633c2ca418d44ed1b40352e289ea4510565c513175220acb8a2629b06ac87144f506882b2e289ea2830565c513b762352c38a2771d31a187144c6b6034b0e289ea44af505c513d4d98560b8a27a9b03d417144f022ea1c2e2898c6cd4305c51314d81ea0b8a2604b4bd417144f594e1582e289eb052f505c51302d3a870b8a26353350c17144edc0405d2e289ea01a2b31c513166c0174b8a27a8a08acc7144ee3b1a188e2898d6c14b05c513,0xc168ce910b5139a8608d19aa26357068433544e0b9902666a89cbab1a10cd513d45634219aa2635a43b018d44e6a2814c65a89e15882974c513d681017598a27688317433144e8b8486865a89e146ac4a63513d69018b0c6a27750431298d44e8a40d6171a89dd410c5863513d6806074b8a27452c6b088d44e8c43b2911a89e74400d66c5131aea018ccaa2775020ac97144f0b5814c31a89d170d5905c513a3076520c6a279d030a59b144f5a041592e2898d6502965c513,0xc1451a98cb513c2ba40acc8a2728cc6a602d44c696874c05a89d146cc6a635139a80358cd6a2728cc6b01ad44e5a4063435a89dd401a5663513d68058a5c8a27686469418d44ee343da831a89e74500d664513ba80c194c6a2635818a61ad44ed0c6b0831a898b30b4c0cb513ce8128a598a27ad0c41593144c6ae502966289876c17320c513c2e7402e1aa27a8105ccb3144ed0e0b9906289c168ce980b513a2b060ce98a262d7062c53144ed020c5ba6289da1c18b14c513,0xeb9c06b18c51383614d2236a27851a56298d44f0a5d80435a89d1462e0a635131ae8453846a2745708a708d44ed18b14e11a89eb81629c235131b58433446a27ad22010bad44f5a2102971a89da3114e0e3513d70229c1c6a2746b033418d44eeb8402971a89dd403052e3513a2b829c0c6a27ae0c53818d44e837086871a89e7442066655130ee84078caa27858c66419544f5160cc832a89bbac19906551316e221a1c6a27851a3129ad44c6a4562c31a89d146704a4b513,0xca31634a0b513b48cc69416a2784b433602d44f5a3402565a89eb4304531c513946234a196a27691869432d44c696916065a89dd70804a5b513c2ca40b0b6a27851ab14c2d44c5a3461d26289c15d1a980b513d606353016a2784b41a606d44e8b3402e2da89c1751ac05b513d60c3580b6a279d16006b3144c6ba500c66a89e16560564c513c2cac0a616a2745cc6ac83144ed130d5906289eb1e1ab20c51383614d3036a262d8431a52d44f0b58358c6289ea2c06b18c513,0x1a889462c6a606a27511ac058d4c0d44f223096866981a89d1462e086b513828a46a5c6a262d1a1619b144e0ae91a911a89ca31635223513d602c6a446a2784b433488d44eea18304a5a89c1452358cb513c28d4b1616a2705748d602d44e518b1ac05a89eb0163580b513d69100b0b6a26359481616d44eeb802298da89cd40a4585b5139462353036a27ac046a606d44f096874c05a89cd48a18b0b5139680469596a27ad0e02252d44c5a342c52e289d174634a0b513,
0x3911851a56252d44da230a5d80585a89b4851462e094b513c88828a46a636a27911851a96298d44e2405a342c3a6289b44415d235303513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf54 : Safe 1 [3968,2144,2072,1104,1060,584,322,276] :=
  runRoot_sound 1 (pr := [0x100019912b4cc895a6644ad03422568006844ad0099a1141a112b4880000244000013434228800002aab]) (cr := [0xe02d721629513b85ce42c52a27466292e0b144f0b6419914a89e0ec04a62d52362e9a06452a2780b6310ba544ee00d62176289d034acc0e9513ac697181d2a2746629701b144e0b7070874a89e0e505306c52b02ec1c31d2a2798b44219b144c50f584336289e02d71906c513d431202cdaa27838314c1b14ae8dab66036289e0f421306c52bcc41510cd8a56287ac2c1b144f501d81936289ea03a4386c513a3074b80d8a2740b88719b144f094368836295d0ee21c06c513,0x8ba89616195131690c6a638a262dc352c46544e8a3415c2ca89d1a0d2b05951316e0f52232a2628b18d4c6544c5b06a588ca898ba0631b195131740c63632a27769402ec6544e8b86a588ca89ea051633195131690256738a262ec042ec6544c5d8085d8ca89d1461599195131751616232a27a8828a5c6544f502c1598ca898b8d02335c5131651732232a27a81a02ec6544e8b05cc88ca898ba894b1195130c594e81d2a2618b74d18a544eb188b0336289e02c6342e9513,0x8cf0ae5221513ce8104a5d2a261da2cc438544c6a1c10e74a898bab021ae1513d4070531d2a279d028b198544c5b86ae02ca89e17502b859513b40d03b0b2a2635c1b9418544c6b8074c74a89e1600ec2e9513c2e01995c2a262dc0686b8544c5d4031d70a89d00dd2b0e15130eec062e52a2635160acc6544f0a2c14b8ca898d68a5e1195131751033632a2635a256446544f51051616ca89ea0582c659513171a04acb8a27a8170a5c6544f502e14b8ca89d14682b319513,0x8d5ca052e15130ed82e6442a2785ce805ca544f5020b9970a89da1c17322151319ca34a432a261d1a0d0ba544f0ac510b94a89877400cce951397519c21d2a27a8a33843a544c67709488ca89e740829761513c2b1052ec2a279d030ce1a544ed105cc870a89d16073505951382b14631d2a2635700d0ba544e0ae806674a89cb70c630e9513d6e18c61d2a262e82d2c38544f3a0516170a89eb40825659513c28b0585b2a2785d40a5c6544f502b16170a89da0680bb19513,0x8b44a1e2e1513c2b1442e52a279d0303ab8544ed10518b70a898a28af1ce1513d4515e21c2a26359456438544f3a2014bb0a89e158829761513c2e10175c2a27a816066b8544dd105cc8b0a89e1a88e90e151382e14331d2a2785b0070ba544f0b2806374a898aee031ae151316018c75d2a262d0318e3a544f0835a5870a89e740a252e15130eea04acc2a278574094b8544f0ae814c70a89ea0562c2e1513d40ac386c2a2635a1cac88544f3a04a2970a89eb43105661513,0xea2062c2e9513d40b056632a2786a239486544f3a0413564a89e740826ac9513173a069592a2768620d632544dd10598874a89c170a1d319513c2d803b0b2a27859806656544f0b2814c6ca898ae6034359513174a018eb2a27841ad8586544c57301a52ca89eb3077405951315ca0694b2a262d01dd216544c5785d488ca89e7441452e1513ce8160acc2a278562c14b8544c3b28b9910a89e170701761513d40ae066c2a2628b05ccb8544dd160b9910a898ce519d221513,0xea05704359513145834a5b2a27a815c14c6544dd1a0d290ca89eb4401d859513c2b14585c2a262dd006656544c3ba018caca89ea20a2c2d9513d4094386b2a2633943948c544f3a20a2c64a898b5e1ab809513c2e740ae12a263519c11d2544ed020d1d64a89da30703b09513b438347412a2745c1c7282544c5ba00e564a898774034ac9513d740ecc192a26e88289ab2544f5143b3064a89d1706e51095130e89469592a2705780d632544f0b9814b94a898d46821759513,0x25119d1051616544da233a0582c64a89e446158b05859513288c2e740a5c2a265103519c10ba544f223510562c2ca89e446a0570566151368819ca339482a278562c1632544c5af0d4b10a89ea20ac58c9513145834ad92a27a815c15c2544dd1a0d2b04a898ce519ca09513ce8160b0b2a262d786a606544f5a03821aca898d46704359513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf55 : Safe 1 [3968,2144,2072,1104,1060,584,322,273] :=
  runRoot_sound 1 (pr := [0x100112aab449555a00225656800000aa47005523802a80c01540600aa03112aaac89555655559a113c409555644000013422788800002aab]) (cr := [0xea1d0458e1513740a358cc2a262e646ae08544f50e822c70a89d0750c68e1513a1d2358c42a262e629ae08544ddd853a870a89ba05d442e1513d5d38581c2a27abb88b038544e8748d6070a89bb863350e1513cc522541d2a4618bac318a544f015ca5074a91e620b0266952bc01ae66252a2728cc1a23a544f0ae8c5314a91e1702838e9523c23a604c52a5798a25419a548c316c7a034a89e02b998869513985160ccd2a2705c2ccc1a544e8c2a0e334a91b1ac81306952b,0x8ba118b15c513940a31663aa2760a462c47544c6b08788ae289db802c6a5c51317423560b8a276e846ac17144ed18862e2e289dc0c1ab05c513b7010474b2a27a8068acc7144f580505c2ea89d828c5c05d5131aca2960b8a262e128a597144f5204159ae289ea0582b25c51317418ba0b8a262cc40ae56544c6b01a58ae289ea20a2965c513d40b0564b8a262e3408cc7544c5945cc82e289ea0680ba5c513a2c17320b8a262ea252c17144dd18523570a898a36a458e1513,0xc170a6b819513aec008d5c2a2705c06b0ba544e0a58d6074a89db802c5664513828d88d1d2a2745c0694b8544e8b88d2870a89d1282f50e1513ce8804acd2a2635d40b198544f0ac4af034a89da306256615131a616b80b2a279d028a599144c6a2c1592e289e14582965c5130ed17320c8a27a81a06697144f0c29ae08ca89ea441452dc513d48160acb8a27a806c1597144c5d08c5d0e2898a2514e65c513166a40ae32a2748b053987144c6b2834b0e289da210c635c513,0xcd70144669513ba8058a638a2768d057818544f5818af030a898dab81d061513cec140acc2a277500b18d7144e8b98af030a89bb8415e061513a25c1ba0c2a279d1601598544c6ba502334a89e16b15e061513d4582bc0c2a27ae7057818544c5ba06e830a89e74414166c513ce816064d8a278562c059b144c3b28cc8362898a2c19966c51374583320d8a2786a19b046544c3b8422574a89e146a458e1513ba821874c8a2705146ae16544e0b88d5c0ca89ea40ac42e5513,0x8a2c1732cc51374582e6418a2786629ae08544e8ac1833a62898b5e18b14c513b430607a98a276ed062c53144ed0e0c58a628987b50650e15130e8948ce98a261d9466453144c3ba901ea6289dbb419914c5137468332298a2786629b038544f3a2014ba6289e15882974c513c2e1017598a27a816066b3144dd105cc8a6289d17071d061513ce836015c2a27851a5223a544e8a317052e2898d7382bc21513a2e6457842a2768d08af08544f581915e10a898dab80ba21513,0xda340c4ac9513d458257812a27ae704af02544e0b8575c04a89c16b1ab109513b468188e92a2728b86ac42544c58c0d5d84a89c170aeb109513ce834095c2a274519911d8544e8a3381d26289d7401ac661513ba8608b1c2a27ac02b0633544ed0c8d6310a898d5d065621513ce8a04acc2a27750187298544f0a330e530a89da30625661513b4319ca0c2a262dc1c7418544f3a20a2966289e740b0564c513c2b160a598a261d945cc83144f0b8380ba6289ea0570334c513,0xca351ab809513760c357012a2705cc5ae02544e6a0ba058ca89d143834a5951382e6469432a27851a16256544ed0631a50ca89db86234a1951382e629b032a272d1a81316544ed1a0d282ca89db861a505951382e62d80b2a279d82812b2544eea0181d2e289c1731ab809513c2cd40ae12a27ac1430633544dd830d5c04a89d12e0e3a0951382e6358192a27859a81632544edc2062b84a89bb061ac0c9513ce8b009592a2635d281632544f0b5895e04a89e165605709513,0x3911851a522c6544da428a31703a6289e444143a35709513a8882e646ae02a265118586b02b8544f2405831ac18ea89b444a35235701513688760c46ae02a2791105cc535c0544e8a3170336289c143a3566151382e646ac42a262c18d60b9544e51a91ab10a89bb0623562151382e629ac42a27758182256544e0a1d1ac2ca89c173235819513c2c3581632a262c18d6233544e51a91ac0ca89bb062358195139ae028b192a274518b0e99144c6b0562b84a898b063418dd513,
0x9446741b00959513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf56 : Safe 1 [3968,2144,2072,1104,1060,584,322,268] :=
  runRoot_sound 1 (pr := [0x2000051595a000235678864aa03001548e00aa47005501802a80c1100000488000024400001220000091000004400001]) (cr := [0xd17062c661513a331ab80c2a262d1a63438544f3144b0874a898a33b21629513185ae40cd2a27a810d819ad44c615cc1994a89ea20748729513c2d1894c56a47441660cba544e8d2826315a89d11d983229513185b1981d2a2700b76703a544f502981995a89dc34a5c0e9513a3414c60d6a2705d83843a544e8d2831835a89e16bc210e9513985a1910d6a27a822b0a1ad48f502581935a898a34c0b86b513d451202cd6a2746c294c1ad48e8c2c05c35a89d12cc0b06b513,0x8d6550305952b1b50d4a0b2a4606d1d842654af082bb014ca95e02d84389952bc20ae91132a57803650e2654ac6b2c2184ca95e144b5065952303696a60b2a4780b604e1654af082ba142ca958d6581305952b1b415560b2a478516a8196548c0b5dc608ca898d28a8385952b1a614872b2a2780b284e1654ac6c2c3588ca89ba2e031ae1513d40b8531c2a2628ae0d598544c5d480ec31a89ea28c0d8e1513a2e0c585c2a262e15d2e08544c5a0c1a971a898ae8b9c061513,0x8bab021ae151317070531d2a2705c30c63a544f0a2b16170a89e1456298e1513c2d14cc1c2a262e15886b8544f0a2bb0870a89e7440256695131aea058cc2a2785625781a544ed18312b30a898b7091d0595130ee021ae52a2745c042ec6544f0ac095994a898b7005cb195131750333632a26291757046544f0a25a886ca9181b4b51619523c28baa0cb2a478415d40c654af082ba428ca95e00d94271952b1b4151ac32a478415d421654ac0d6cc142ca958b85943859513,0x8a28ce18e9513c251ab21c2a2705d803a3a544f0a2c15970a89d160631959513a2e1ab21c2a27acc356438544e8985d4870a89876600d7615139a81868cd2a27858c0a656544c5806acbb0a898b5899d0615130eca01ce52a27857402f4a544f0b1819994a89eb7039c12951376e0738252a27460e9b046544f3a2010d74a898d750298e1513ba8104acb2a2785b80acc6544ed18306570a89ea2882b3195131661656432a2745980c6b8544c6b1812974a8987409a98e9513,0xe16b025661513c2d601ae42a262eac02e58544c5998199b0a89e0c6b4b82151316560674c2a262d026ad98544c599819d30a89eaf09ab061513c18ba560c2a261dd4085d8544f0b58119b0a89e16b00b96151316818b8ec2a262bd40c6b8544c56062e5b0a89e0c6b4c0e1513ce8b0035c2a2635d28063a544f0b2b02b30a89e165605319513a2e6356442a2768986ac88544f58f0d5910a89e118bab221513ae8101d5c2a278512870ba544f0b050cc74a89ca28ce10e9513,0xda20ce50c9513b4019cb192a262dd047432544e6a050ec64a89c168d5c0c9513c2ca057192a262cd4072b2544c5806ae564a89d130aec0c9513ce8a0435c2a2635d00a63a544e8b301ab84a89e16300d729513d40ac585c2a27a8620acca544c6d4395910a89d173021ae1513c2c601b1d2a27a80e086ba544ed184d4870a89ea188298e95139a860531d2a262d818d632544c6b8306570a89ca18ba10e9513d40ac435c2a2636a1ca438544c3ba810d70a89d15e021761513,0xcd4600eb19513d451662232a2768740c646544c514598e8ca89e158b611195139a81433632a27851609596544f0b280e98ca89e16500d719513d40b0466b2a27a8160acc6544f0b447290ca89c17501d31951382d0f52232a27851303ac6544e502e18d8ca898bb4031b195131460f53232a279d16012b2544c6ba502c64a89e16b12bc09513c2cac0ae12a2768d0312b2544f516095e04a89eb9c12bc0951316e81c7412a277502072b2544c6ba00e564a89da340256c9513,0xea1d105709513d63c26ac12a278462e9582544e8b9c021aca89e165604a59513a2e626a432a278595806c6544f502b821aca89da26135219513d43a20a632a27ac784d486544eea040ccaca89e144a2b859513c2c1456632a2635d002e56544f50251616ca89ea04a1c359513c231656462a27350e814c6544f0a2562c2ca89e160ac531951382ba2e8432a2635d030656544e5158ba10ca89ea04ac435951314562e8632a278462e9486544e8a1d1318ca898d650198e9513,
0x1288ce8b0086b2a2651035d2814c6544e2230b2b02564a89e446160ac5661513288c2cac035c2a27911a812b1616544f22350e882b30a89c446118ba5641513c2c158ae12a2745cc4d582544f502562c64a89da26135609513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf57 : Safe 1 [3968,2144,2072,1104,1060,584,322,265] :=
  runRoot_sound 1 (pr := [0x800a2b2b400028acad0003255019192a80c002a91c01548e00aa030055018aaab2200000922aaac880000208aaab220000091000004400001]) (cr := [0x8ba8963059513d41740a646a26287453a18d44f504562c31a89ea052c58635131732319446a262e6681638544e8358a7411a898b98a69823513740a3185caa276860c18d8d44c5cc8c60b1a89d0e918c0e551317306622c6a2798969103a544f016971074a91e00dae4629513c059596252a2798c2c099a54aee05c14274a91e05d90262952bc2bb014c52a460674a11ca54af012d71834a89e02cad8869513c057284cd2a47847604c1a54af0aec09834a91819d42386952b,0xca051ac659513d60148ae32a2748c2c19c6544ee148d630ca898d6506c6195131752156232a4735b81b846544f0b454198ca918d690ea119523d052156232a5635a435446548c5d08d588ca89ea40ac5899523940a356632a27ac0291666544ee10521d8ca89dc291ab119513170d4570b2a27a8828ae16544f580515c2ca89d830a1ca59513b051ab80b2a2625b84ac16544f51051632ca898b70d5c059513d40ac550b2a47a8148ae46544e8c2c19c2ca89d170d63059513,0x8b611ab8195131ae148ae32a27ad00c1296d44c5a30d5c2ca89ea0d10331d5130f5a0d8c42a261dc469438544c5b0323570a898b431a52e1513b70060b0b6a2735140a616d44f0a2b16131a89e16e02985b51382d17420b6a27a8c188698d44f0a29b1870a89874ec0672951316e233a232a262dc0674c6544c5ac89a88ca89e740a2c66151316e1ab80b2a2785d40ae16544ed0340ec2ca898cf0b63061513d48828b1b2a262ca46ae06544f520562a8ca91ea20a45719513,0x8b46858a63513ba80c674c2a2769020ceb8544ed21c19d10a898dac21ca195131ae0e870d2a27ad02114b8d44ed800ceb30a89db0319d061513a3581ca0b2a27350e8061ad44f0a2562135a89e160ac186b51382ba3420d6a2728ac6841ad44c5158d0c35a898dac06b0e1513cec028acc2a262d8c67418544f5a01631b1a898b0619d66151316bc24a0b2a279d0251598544c5ae0ce830a89e173a03869513b40833acc2a27687067418544e8b839282ca89e7481458e1513,0xdb807058c95139a860530d6a2635818a61ad44c6b8306531a89ca18ba106b513d40ac434c6a262dc239432544f3a20a2c64a898b5e1ab809513c2e740ae12a263519c11d2544ed020d1d64a89da30703b09513b438347412a261dd44b182544c5af0d5884a89da041a3749513b460e07292a27687068c52544c3ba896064a89cd4501d8c9513d681047592a26351a08eb2544ed1840ec64a89da20d1d0c9513a2e11ca192a279d801a2b8544c5b1919d10a898d70748729513,0xdbb318c14b51383614ba232a279d220a2b8544c5b9919d10a898b44633a615131ae05c0ec2a2768d88ce88544ed21c19d10a8987aca0d621513aee02878c2a2768d867418544edc18ce830a8987aca2b061513828668d0d6a2705746841ad44e0b8d02635a89ca331a106b513b7663420d6a2785829ac38544f3b00a2564a898b631ab809513d6805894c6a262d81e15c2544c5830d5c64a89ea1d10170d51316bc239412a262d8c6b032544c5b03c2c64a898b061ac6c9513,0x8a1ea41725513760a357012a261eb28b182544e6a4501d8ca89eb48104759513168d189496a272d006ae16544f5b0022b8ca89ea18b0170d513b602357032a2784b417606544c5b8421d8ca89d1740f51195139a9030d632a262874c0e1d544ed2307a88ca89cd43a0530b513c28958b096a278582b14c2d44e0ae8ba105a898d740c194b51394562e8416a27a812b10d2d44c5158ba185a89e160a6c61951316c218d296a27057863052d44ed118c60a5a89da210c4d4b513,0x35102d8c8d5c0544f2206b83a4570a89c480b4685894b5136888e8146ae12a26d119d80522b8544ea225c011ab8ca89e480a1ea602e5513688760a46ae02a279101eb283630544c5b191ab10a898b4685886b5138e8146acc2a272e008d5b8544c50f53018ea89bb052356215130f5941b032a262d8c8d606544c6b83a458ca89c740a35859513cec0291632a272e008d636544c50f530386a89bb052358195131ae0e8ae12a262d1a11296d44f3b00a2b84a898b061ab8c9513,
0x9446748828b19513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf58 : Safe 1 [3968,2144,2072,1104,1060,584,322,261] :=
  runRoot_sound 1 (pr := [0x8000046acf106846f1000002a91c01540600aa030055019555644000012200000912abbc880000200aaef220000091000004400001]) (cr := [0x8b28d4c05b513b460c6b0b2a27701a0ae16544f502c1612da898b70d4c05b513d40d0434b6a27a81a08696d44e8a3414c2da89d1a0d2905b513146d48a5c8a26e81463618d44c506b83531a898b9918d823513d43220d5c2a2770a0b1638544e8d48c6c11a89ba0518d2e451315d231a1c8a2746c4319d8544e8748c68722898c2ba63829513144c5e11d2a2780969718a544f00e983394a89ea2b0640e9513c25a193056a260566681da544f095d04c15a89d1599a0629513,0xe1590ee129513d60058cec2a27ad0209496d44c5b86a602da898b46821a5b513d40d0434b6a27681a03616d44f520582c2da898b291a981b513170d48a636a2728146a616d44ed8016358ca89dc28305719513b052353036a262ca46a446d44e5028d498da89dc302c6959513b052352236a276e0208696d44c5c3514c2da89eb00a2985b513b0614194b6a2760a353016d44f52058298da898ba118d11b513940a3186b6a27ac00b1a56544ec148c60ada89ea4082c35b513,0xdb0162bc21513c28d58b0b2a2745704b816544ed818af030a89d173801a63513c2cac0a4c6a2745cc6a418d44ed130d4831a89eb1e1a90635131ae160acc2a262d8c57818544c5818af530a898d70304ae951316c2357032a278518b0eca544e8ac8d2b10a89eb002c58e9513d43220ae52a2635844b83a544c5b0163570a898d4112e8e9513d43220d2b2a2745d008696d44eea041292da89d1709a905b513d4510434b6a27a8a20a616d44e8a198358ca89e1410ee729513,0xe740b0584b51316bc353016a27ad01c10d2d44c6a33821a5a89ea0570434b513145834a596a27a815c14c2d44dd1a0d2905a898b5e1a910b513173a40d616a276810685d2d44ed18380ca5a89da1c1a114b5130eca342296a2745cc81a52d44c3ba9034a5a89dbb41a114b513d40ae03296a26e8d068452d44f5a0410d65a898d46821acb513d40b043596a2768c203632d44ed10686865a898d70a60ae151316c6457842a27851a962c6544e8ae112e0ca89eb0062bd61513,0x8b70a43ce1513160c688dd2a2768c467438544edc08ce870a89d15c1ab061513c28760acc2a27ac143119a544c50e0d5d30a89d740306a63513a2c63520c6a2745c581718d44f502b80d31a89da341a906351377683520c6a2635c2c12b2544c5b18d5c04a898d60ac5709513d60158b192a262c0c6ae52544c50f182b94a898b631ac0c95131ac158b192a262c0c6b2b2544f50e881ca4a89d173021a63513c2c601b0d6a27a80e0869ad44ed184d4831a89ea1882986b513,0x8a1ea43929513b70234a232a27851ab0ec2544e8ae0d2b04a89eb600c5709513160c58b1d2a27a862c15c2544ed818d5c04a89d17380434b513c2cac09496a2745cc4d482d44f0b2b00d85a89ea0570434b513b44c26a416a27a874414c2d44f58f09a905a89c16b18d10b513166ac03616a2728b863442d44c594b02e85a898b1818db0b513ba860c0ec2a27451087ab8544e8ae11ab10a89e143a60ae1513160c6b11d2a2768660d588544c50cc1abb0a89dd70803ae1513,0x1a88d6c00b15c2a279202c18d62c6544f220580b1ab94a89e480a1ea60ae1513a88b602c6ae02a262d8c8d588544e8ae11a50ca898b06358ae15131602c6aec2a26287a982c6544ed80b1ab10a89dd70803959513d6c0088eb2a27ad80115c6544c5831a2c6ca898b011ab959513143d48ae42a276c046ae06544c5b191ac0ca89eb60058959513168644d632a27ad80162c6544c580b1acaca898a1ea60729513b602c6b032a262dc1912c6544c5b852268ca89da311a5119513,0x1c881ae14c12b2a275102d8c8d5c0544f2230a352c3b0a89d44515c234ac1513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf59 : Safe 1 [3968,2144,2072,1104,1060,584,322,193] :=
  runRoot_sound 1 (pr := [0x11100000888000044400002220000111000008880000444000022200001]) (cr := [0x1d45d03701aa2618bac30b1544eb1b115066a91c630b8870d513c01b5c858aa27a8621a833548e8163d0b06a89dc352e42c5513c2ba31298aa470674e0631544f0aec04a62a91b1753888c5513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf60 : Safe 1 [3968,2144,2072,1104,1060,584,322,176] :=
  runRoot_sound 1 (pr := [0x4008847004423802200c011006008803]) (cr := [0x2e8c2918d7144c51b52298e289ea290c3b0c513141ae0d598a27a814b15c3144f50c88352e289dc282c531c51317314d2e08a26e806c1a97144dd028c6c2e289ba05306a5c51315d231b038a2748c2b1633144e8748c6c0e2898ae8331a1c513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf61 : Safe 1 [3968,2144,2072,1104,1060,584,322,168] :=
  runRoot_sound 1 (pr := [0x2199a666999a]) (cr := [0xdb8082174b513d403458cc6a262e1a8a5c2d44f510514b85a89eb00a2970b513b061417296a2625b84a582d44f5220a2971a89ea40b05663513d40360acc6a262e8462e88d44c5128a7331a898b3520570b513a45829cc46a2635941a588d44f580512965a89ea40c25663513d40b058c96a27a8060959ad44c59a814b85a89d070833b0b5131ac06c2c56a27a8828b0b2d44f502c16325a898b8d025663513d40b852e16a27a8170a5c2d44e8a3415985a898ba896160b513,0x75220a2c2da89ea40b058cb513d40360b196a262e1a914b8d44f514182565a89db002c6a63513b85060a5c6a2635941b0b0d44e500d63531a898b291a9623513940a58d4c6a2728146a598d44e83a882b85a89d8291a962351312d21ea446a276e00b1a52d44c5d08d2b05a89db802c6b0b513b74234ac16a276c00b1ac2d44ee14182b85a89dc0c1a560b513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf62 : Safe 1 [3968,2144,2072,1104,1060,584,322,162] :=
  runRoot_sound 1 (pr := [0x8666999a]) (cr := [0xdb80303b0b513829628d616a262d844ce82d44c6b8522b85a898b462c6a5c513168c357096a2768d810ec2d44e0cc53ac05a89e744021acd5131aea053198a27750209592d44f0b7015985a89da3060cacc513d451056616a262cc2cac82d44c5b85c3331a898d48b05663513a283a0d4c6a262dd04ce82d44c5a4099d85a89db80c44acc5131b580c7416a279d028b0b3144f5a0412b25a89e14582c2cb513c2ea052e16a27a8158b0b3144ed03405d85a898ba0b2b20b513,0x8d70944acb513d690209596a27750430e53144eea0882565a89eb4030474b513d48158b0b8a27a83441598d44c5c60b2b21a89d14330694b51316c2357016a27850ce1742d44e0b88d5c05a89db802c4acc513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf63 : Safe 1 [3968,2144,2072,1104,1060,584,322,161] :=
  runRoot_sound 1 (pr := [0x8666999a]) (cr := [0xdd40306a5c513c28d58a616a262d1a30e93144e0ae8d4c05a89eb031a980b513a23c29b016a279d16006b3144c6ba500c66a89e16560564c513c2cac0a616a2745cc6ac83144ed130d5906289eb1e1ab20c513c2d0e4a416a27851a3129ad44c6a4562c31a89d146704a4b513828a353196a27ad00b1a98d44e5198d4c05a898d2d0e980b513ce8128a598a27ad0c41593144c6ae502966289876c17320c513c2e7402e1aa27a8105ccb3144ed0e0b9906289c168ce980b513,0x70a34ac4a5a89e14bb00b0b513a28c5c1296a2705148d4c6d44f0a352c531a898b4685874c51382ba46a606a2728c58d4c0d44f580b1a981a89e12d0cd303513ba86203296a275d1881a97144f5a1c00ca5a89eb40843a5c513b438319416a276860632c2d44f096874c05a89cd43141b0b513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf64 : Safe 1 [3968,2144,2072,1104,1060,584,322,148] :=
  runRoot_sound 1 (pr := [0x8]) (cr := [0xe740b058c9513c2b160b0b2a2785ce814b8544c6a3382174a89ea20ac5859513d40ae0acc2a26339467290544e0af103570a898b5e1a9621513b44058d1d2a276810685ba544ed18380b94a89da1c1a16295130eea258432a272d0c11ac6544c5ae0d610ca89cb402c69595139a8058d2b2a272ecc6b086544f5025621aca89da331ac21951382d05eb032a273514074c6544f0ac416174a89eb408217595131a8d042eb2a27a81608cd6544ed18405d8ca89d1708e1a19513,0xe744145859513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf65 : Safe 1 [3968,2144,2072,1104,1060,584,322,146] :=
  runRoot_sound 1 (pr := [0x8]) (cr := [0x1cec02894b2a2635c2c1296544e8a3381ca4a89e15d204acc513ba862094b2a27ac02b14c6544f50e882970a89877612c2c1513ae8220d2b2a262d8c6a606544f0b330298ca898b062c68cd51316603531b2a276e01c06c6544e0a0ba358ca898b631a9819513d6805894b8a263582b14c6544e5198d4c0ca89da360c1b1951316162eb032a279d14086b3144eea030cca62898d6062b30d513c28cc17298a2768c1832b3144f502b0e1a62898b708e1a19513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf66 : Safe 1 [3968,2144,2072,1104,1060,584,322,145] :=
  runRoot_sound 1 (pr := [0x8]) (cr := [0xc143a3570951382e646ae02a278586b02b8544c5831ac18ea89ca35235701513760c46ae02a2705cc535c0544eea0881caca89eb44203a5c513c28d0872b2a262c18d0637544ed060ce50ca89db8119ca19513c2660d7052a27350450ec6544eea0181d2e289c14d1ab819513c2c340ae32a276e10306b3144c5840d5caca89d10e15d819513ae8840d598a275d00c19d3144e8b18d5906289e74110674c513d40ae06698a2768d06ac83144ddda0d5906289e168325619513,0x39d06c0256544f0a34a458ca89d1462e074c513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf67 : Safe 1 [3968,2144,2072,1104,1060,584,322,140] :=
  runRoot_sound 1 (pr := [0x2]) (cr := [0x39d16010d6544c6ba50298ca89e165604ac9513c2c158acc2a278595806b8544f502562c2ca89ea1d105661513c23174ac82a27458701ac6544e0b58c6b10a89da340c18e9513945c31ac42a276864419ca544c58c0c6bb0a89c170ae9621513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf68 : Safe 1 [3968,2144,2072,1104,1060,584,322,138] :=
  runRoot_sound 1 (pr := [0x2]) (cr := [0x73b05021aca89e165203b0b513c28d5874c2a262d1a311d2544f5b0062b30a89eb050c5319513d43160a5c2a2706b83a5c0544e8a730358ca89c17318d819513c2cd403632a276e10306b8544c50f183386a89bb0618d819513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf69 : Safe 1 [3968,2144,2072,1104,1060,584,322,137] :=
  runRoot_sound 1 (pr := [0x2]) (cr := [0xe748828b1951316c646ae02a2635c1d22b8544c5a342c4a5a89c740a35709513cec02915c2a272e008d5c6544c50f530172a89bb052357015130f5941b182a27ad1a00e56544f5a1822531a89c74620695951394621e9432a26287a905c9544ed2307a50ca898d9c22c629513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf70 : Safe 1 [3968,2144,2072,1104,1060,584,322,134] :=
  runRoot_sound 1 (pr := []) (cr := [0x19ae028a632a26359480ec2d44c6b83a2970a89cd40a4570b513cec028a5c2a262c18d14c6d44c50f52297228987aca2c2c1513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf71 : Safe 1 [3968,2144,2072,1104,1060,584,322,133] :=
  runRoot_sound 1 (pr := []) (cr := [0x8d70a6095951316c646ae02a27851a961d8544e8ae11a560a89eb60058ae1513160c6b1632a262c058d5ca544c50f530570a89db01635701513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf72 : Safe 1 [3968,2144,2072,1104,1060,584,322,131] :=
  runRoot_sound 1 (pr := []) (cr := [0xd1462e070d513169786a588a262d1a16233544e8a7313560a898b06358a5c513b41984d582a26287a98298d44dd2341a560a8987aca0d843513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf73 : Safe 1 [3968,2144,2072,1104,1060,584,304] :=
  runRoot_sound 1 (pr := [0x10000666999a0ccd33341000008800004000aaab035577802aaf10800002400001001991c00cc06006603]) (cr := [0xd1a9130a5a913b4ea86703322768c0c4197644e8d4614b2d489e145c6961a9131ad0652c352274ea68ce06a44ed3aa1988cc89d0e8c2931a913c18d4d22352274ea68cc46a44ee370d582d4898ac1b3505a913d40ba864b522773a44d416a44c5c6dc182d489eba88ab059913d55c2b80b322636162ac16644f5b84a582d4898a6dc1c05a913bb5285303722776a503606e44eeb8e06b0d4898ca8d81a5b913195c3034b72277606dc446a44ead750602dc89dd4aa3405b913,0x8b8d54181b913c2ea1d609522745c2b0632a44c56358a905c898a750e88ca9131767583015227b5a1c7482a44c5d5d60c05489d170ac170a91314d62615952262eb350432a44c5d9ea0865489ed6b1710ca913148766a19522635af50432a44ee3467a8654898b9db810ca913146b15219722740d62a432e44c55b506065c89dd708e90ca91315db818195227ae7550e02644c555d63404c898aee543809913d75113a1932262ea22ac32644c5d44748654898daa62c0c9913,0x1b86ad53017227a816505a2e44f5d43d4a05c898ab51a82cb913170ad5109722742d66a582e44e85acd4b05c898ba874188b913588a0dc13a23322731185c1d60c2a44d4201b445a86cc89ac40af1aa8303913a0d63215c3226c6b814298e44c1b706ab10c8983685a86e191317560d2c4522781a344c56644d8d7088525c898175ac185a91306dc22ac332262eac4a582a44c578aa0c15c898175ac131a913075c22c2b32262bc55044ae44f0d4560c2d48983445a86e9913,0xda3504388b91314e165681722773a6e1102e44f502954385c89ea058a864b913145d15059722605ba2a582e44c5a3455905c898d6914388b9130f0b35281722635d484296e44c1ba868585c898a750d0b0b913b8635aa60722785a4414b4e44eed4a14b11c89dda940d623913bae381ac272260dd421598e44c6546c0ba5c898a75085663913195c302e9722770c6aa588e44e8d7006b45c89dd81b71423913b86155059722635d5ad482e44c5c2c54325c89dd858a960b913,0x8a70b29683913a0bc2a14c72276ec50ae02e44ee050b4331c89d0e8c29463913c18d4d28472277064514a8e44e9d4d19a11c898d5835510b913b722357017226057a95602e44f57a82ac05c898b8554384b9131ab345111722773a44d502e44c566ea2205c89dc1514170b913d46b152c172277042d0e12e44f5d4455905c898b8594b40b913b8114571172262e1652d02e44ed07508385c89ea1ea5580b913b46a0a1197227701687112e44c52a8b9c05c898bb0a5380b913,0xd16e098319913d46b13a43322628d62a586644f0b444296cc89dd9d0a9819913c2d118a53322775c23a506644d8ab51a82cc89e150aeb10991302ab9d66032262bd4842c6644ee02b8c1a8c89eb9d54162191315575838432262bb950588644f0a85ac18cc89eba889d219913036b13343322785ba2a586644c5d445590cc89dc058c1a9991317511d2833227707484298e44ee22888565c89d1b1150b0b913b8142d0e1722768c0c41d2e44c5d8528b81c89dc19145313913,0x81ab315645913a3539aae0322741c0d7444e44f0d4560c29c898b4e5858199131696b0ac43226c5d705416644c0bae8a82cc89d16e0d3109913148b9a7603227857444296644c53a87444cc89e15d118a51913b9dc23a503226c53845856644e8b8560a70c89b17611035991314d63212b32262eb350506644c0bb39414cc898bb3541819913c29ac2a233227b5ad50606644f53856ac0cc89eb86ad52199131ad6a830332278522ba226644ee3467aa0cc898a5dd44419913,0x1c2d615219922785c1d60c2a44c574e54181c898ba9698a44913c0dac2159922745ac140e7244c0d6b2ab22489e16b05078c913635a72a60722635ac145e1244f034534389c898a73169684913c2bac2a44322741ac642c6644c0d6b8ab20c89e0eb195109913a33a22a0b32262bac658c0644f034574388c898a7312968591300daf2ac4322605573a418e44e8ce888874c89836b195819913c0d15d0d432262ea531602e44f0b582a911c89e06b110acd913]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf74 : Safe 1 [3968,2144,2072,1104,1060,584,296] :=
  runRoot_sound 1 (pr := [0x208000024000012000008046aaad008d595a0000d5556aaab1a11bc44000012000009000004800002000233018446603223301911980c0008cc0600046603191980cc8cc06200466030c8cc0664660304000012000009000004800002aab044660322330180011980c64660332330184000012000009000005556,0x20000ccd33341000008800004400002001555606aaef]) (cr := [0x8b4e5a881971316e2b50c42e2606b0ab0875c4e8c0db022e389e06c08585d713a35856b032e263584233075c4e83858454e3898ba5161419713b8216885c2e277042d11985c4e8a33421b0b89d070a856647131ae0518c4ae277006895a85c4c5d43b0a10b89dc10b442e1713a30a2155c2e2741c2a14b91c4f01a9a5072389dc01a254e1713b8da3141c8e263514aa1991c4c0ba955832389eb852ab064713145d4344c8e2635a450d191c4eea0bd50323898b4ea1a064713,0x1b76a102e42e2635c1a32885c4ed18312950b898d68761421713d85ad580c2e262e42ccc185c4f4035a5070b89da3062546171314dd6041c2e27b0b4205d85c4c096b588b0b89ec06a83361713d8040c76c2e27b0a1831585c4c4b43c50b0b89e182063b6171300eaac0ec2e2781ad513585c4c0d5ab01b0b898343d62161713c087468ac2e26350ec28585c4d4230b610a82e389a6401ac2d58457134c8c0d81a161ae2689146b0b5ac05c4d9228388b056a389e1a8b08654713,0x81ad8d580971302aba1a0b8e2744d4342c25c4c5360cab10b89e148b2c0997131ad2a50c18e2606b62b0865c4f0b604262cb89d16c081d19713a26a10a632e2635b0233065c4e0c45d444cb89837416141d713ba042d05c2e276c18340d85c4e8c8594330b89d130a0b561713b761622c42e277402b06a85c4c6aa894b10b898369d43424713b60c1035c2e2744c2d08b85c4ed18505670b89dd00a0d4e17131aaa2960c8e2768c2a10b85c4f616b56110b89da30684a61713,0x3a8d4aac191c4eed5521832389ea0522b464713d551a960c8e2604baaa5885c4f598554b10b89eb06aa9621713b821682e42e263554531885c4edc0510b50b898d55161621713025d5521c2e27ac1aaa4385c4c4ba8a5070b89db80a214e1713025d5560c2e27acc2aac185c4f0985a1a30b8989b51aa061713508c25b02a0b2e2699006b6356105c4d4230960ca864b89a24506c190ae17134c8a26a1a14c2e2689029b0656305c4d9230a4596068b8996403740ec285713,0x8da040ba65713b8403528cae2772c21ac195c4ee21094332b89d190368664713b8142d0cc8e276ec2545885c4c6b8d21a12389db809416a17131aab052c42e262e1aa2c191c4f037041d32389d16e08326471306dd4340c8e2781b450d191c4f0b4421a3739181ac2a307272bd8096864a4e563086d0e149caf016e0cc29395ea01b43464713a3036074a4e47a83aaac191c4f0a85a1932389db86a8b064713da814168c8e26355452c191c4f0a85a1932389eba82ab064713,0x81adca10e1713a35a1039c2e262eb022c4c5c4f0a45b0266389e575153061723ab016868c2e4635d428c185c4e83b081a32b89d210d03c65713035d142c52e270606aa19b1c4c0d7054b94b89d16e0817217131ae8118c52e278106d81ab1c4c557094b10b89e1a91602ac7131ae81181d2e26350a8323a5c4c5b30d4850b89ea34aab061713c2aa2870c2e2632946ac185c4ee574a1830b89ea05d03461713d551a560c2e26309952c195c4e8cb694832b89dc101a9865713,0xec04b5064a72b18436a0e14e57b006aa1c29caf010d423c5395ea01b6068c713a303540e94e4606b7451825c4c0b710ab323898135c157097131ad0868e12e2705385a1a31c4c4aae10b14b898446b5306472bc0dc1074c8e260dba868191c4f6145a0a32389e36a14346672302aa6a60cce479006d0d191cac656a0c832395ea01b43464713a3035074c4e4606b7285885c4e0b855432638981ae0a1761713a35a102f42e2635b8231885c4f0a45b03463898956131629713,0x8d6e8118197131ad0a83232e262557094865c4c0d6e8a10cb89d1adc10319713a25b820632e2635ba045885c4c6b42a0b90b89e14836c09c713c25d020e92e2785528a1c25c4f095514384b898974a2b40971312e1606a92e2784b28a1a25c4c4aae12b04b898b86aa160c713c0dc140e98e2745b8281931c4f0370503a6389837514350c713c0d16c0d18e2785a2521a39c8f037050566389e06e0a0acc71306ea285198e260dd7408331c4f0345b026638981ac2b460a72b,
0x3a01a9a5889c4c6b4876111389dc4da26622713b8034435c4e2769d5098385c4f403534871389dc4da260e2713160a5ea0c4e262c1750c989c4ee370d5831389d9a82f506271312d37060c4e27ae15ab0185c4f557095830b898da86ac06171316e0ec20c4e262d3740c189c4d5200d6e8a160b89a8441703550cc713548a35b8205c2e26b1006ba050ba5c4d522896e08170b89aa40d6e8118c1713648c2906d81a8e271102557094b05c4e0b81aa82e38981ae814359713,0x8175b08662713c0d19a82c2e2629b8356085c4c6b6076105389897154862c71302eb6105c4e2631b8358585c4c4b8aa40763898a7512b062713da8b8d80c4e2635d41ac189c4c6b7032831389d3b5b03062713bae0d4a0c2e263541ab0185caf00ab94230b958daa943061713c351610cc4e260d19615ca5c4c5d4aa43123898a356a9064713a06ad520c8e262d7a504189c4eeb83868313898b2dc43062713b4621a10cae277006885d89c4e8d4178531389da75426621713,0x1d46ad53018e262ea1d31031c4ee00d12b463898ba876140c713788c2e12c2194e26b1141b8282b85c4d420534658570b89ac409752a90c4713835c4214b8e2741b3042c65c4c53740ac0cb898a685859197131ad8458434e262c1ab54831c4e8b8476025389d170b0870a71306ea250e14e2635d2c21829c4f0b85748463918d6cb0860a713a2e1611194e260dd44a2329c4c1ba5d00653898d6cb080ca713b94b740c12e2632b2a81825cac6d2a94304b89c1ae0d0a4c713,0xdc2e04429c713b89b44c838e2746b4842331c4c52a8ba306389e12e05074c713a2e21d0a18e2745c288d131c4c4ba835a06389e12d06868c71306ea1d8818e260d832a1a35c8f5025548653918169cac60a723d40b950c94e463095ac0d29c8e812e419a53918d4d16068c713146aec0514e4634a2954331c4c09752ab06389eb30a5560c713170aa88c98e276e446b1831c4c696914346389d9a82f540c7131ad2a88c18e277042d10b31c4ee085a2326389eb856ac20c713,0xe01572828c72bc2d842a0b8e2606b0b56115c4f036068586b89d1ac2d6b01713a0e22c15a8e2786a2c21951c4c5a72d440cb898b715a8621713a2dc142198e2628d5aa6031c4f51ab52906389e1686a830c713bb4a152c18e2785a1ca0a31c4eeb8386a06389dc2d21085c713b8842d1198e2768c4342531c4ee06868586389d1b0350acc713175c0a3188e2770b8110b51c4c1ba876142389dc4216885c713b762843438e274438542971c4edd8a12b06389e806a6941c713,0x8ba5548819713c25b02a0b2e2606b6356105c4f0960ca864b89d06c190ae1713a26a1a14c2e2629b0656305c4f0a4596068b8983740ec285713029b32b032e260557434171c4e89a868194b898a6c195621713c291658132e2635a54a1831c4ee210b6066389dc6a58560c723caea0d4c18e4756029a1a31c8c6ba82a306389dc40ae0a8c713a4615c0a98e27481b40d531c4e8d85b8846391816a6a9c0c723bae0d4a418e279015d22231cac6a8356106395dc05708a8c713,0xe16c21098b713c29b021616e2745b0840e8dc4f0bac28d81b898d6c211983713c2982d2226e260dd28b0a0dc4e896e0a10cb898a45d14ac1713035b9aa0c2e2745b8450325c4f09686a830b8983751286a1713c25a1ca0a2e260dca8b0345c8f03708a0acb89d170b08519713c0dc2282b2e260dd44a1465c4c1ba5d020cb89e068b2c0997131ad9610832e27a810d56065c4c0d518a560b95ea04ad5109713a8037581a2e477012b84545c4ee52dc440cb898cacb0841972b,0xe1709610ca713c2d8150616e2635a62b010dc4c6b6152821b8981ad855843713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf75 : Safe 1 [3968,2144,2072,1104,1060,584,290] :=
  runRoot_sound 1 (pr := [0x555564400001220000091000004400001200000900000480000240000102356568000156788220000091000004400001200000900000480000240000100002acef000d55de2aaac88000022000009000004800002400001200000aaac0d08d5a0342356800559de342356810000048000024000012000009000005556,0x1000000880000444000022200001110000088800004200001100000880000440000220000108d595a046acad001555606aaab220000081aaaacd08de220000090000048000024000012000008000559e20006aaef]) (cr := [0x8b90b290e1713a29584a1c2e27a8d6041995c4c51ac28b12b898a2e3150e1713c0508e70d8e2740d4c55885c4e81a1a2b50b898b9416b221713a34a83a442e2730742221b5c4c617450334b89d0358ab061713185d2868c2e278642174195c4c6b160e830b898c2c0b52e5713145d1160cae2740a62d4385c4e813507270b898ca0d59161713c2541e20cae27a874207191c4c50ee548323898a2e8b0265713c0545c065ae2628c2d65191c4c5686c6832389d17205d064713,0xcc2d083869713185d150cc2e2606ba262985c4c616ca1a30b89d15099d061713176583a0c2e2630b0294bd5c4c517152866389e141c8c0ec713a00a66a998e2632c0c74531c4c5a5616066389cc1d0a830d713181b158c1ae2780ba2b0135c4c0374518a6b89806e8ab10d713a06360ad42e262e42cac885c4c606c56066b89e02a8682e571300dd14159ae2601ba2a2335c4e818d82a70b898d4a9850e1713981a15119ae2628ab180b95c4c037458466b89d031b03561713,0xd0358a5609713035d146292e2606ba2ac425c4c617494344b89e190b4b80c713a06b14a192e2606ba282b25c4c0d7454464b898c2e9284c971382d5468192e2630b029a975c4c517450b06b89ea28281d1d713c283953038e2745c0a36071c4e813580e4cb898ca0d2b22971382e110d4b2e2745c22d4165c4c658495834b898b4ac4511c713146b028ceae2628d6151835c4c51702b466389dc2841d84c713c1d0723058e2740c0d95a31c4c6ab031d063898d6954380c713,0x8a2e1168c9713b8508174c8e2706b8441d25c4e8d7089d04b898b9416560971382d2a8cc42e2628d6150875c4ee14205c36389ea3505031d713c1d072b018e2743b81460b1c4e81a1b054cb89c169546819713183b15301ae2628b82c6331c4f51a840b86b8981ae08b94c713a1dc11b018e2740d0c15aa5c4c5ca095914b89ea3581405d713b85081b0b8e27a8d4141c35c4e87702ac06389d0343606a971317282ca432e274585612865c4e616842b84b898c2e8ac0c9713,0x228bac29885c4c516e31070b89e02d8ab061713a06a556242e27a8b8181a85c4c6d5405d10b898dac283a2171398574210d2e2630374419b1c4e81aaac430b89dc35103461713a35423a0c2e2636b1074185c4c61ac099b2b898a2d8560e1713a052b511c2e2770c2c0d185c4c5ab08e830b898da141d161713548d46b02819ae26a9028d6150b15c4d52051702b18e389aa46a350502e57134c8c1d072a608e2699143b8146c11c4f12281a1b0568b89e440b94165641713,0x816e888acc713a06d6568c2e263640c74585c4c5a5612870b898c2d814675713146b0a8c52e2628b815a385c4ee1420ec30b89e0e8391825713a0606cad42e26355818e885c4c6b4aa1c10b898c2e11566c7139850a86652e2601b844e9b1c4c6ab0318b0b898d69543131713185b0285eae2770a10b0b85c4e818532a70b898d560650e1713c2d2ae81c2e2730742a21a5c4c517450334b8981ae898a69713d4316028cae278642d70185c4c6b550e030b898c35b02665713,0x8175d10ac9713181ba4099ae2634b5510325c4c51ac0a62eb898a35854a1971398508170dae2784a0e46075c4e8106b2b44b898b56123a097131652b0b032e2628b941a175c4c03708b52e3898b561231497131652b0a232e2728c6841c35c4c614d8ab06389e02dd1504c713145ab380c2e26053744c531c4e818eb2b50b898daa063a2171316b2b09442e2630a6c54331c4f016a94170b89814dd10acc713a063aca9c2e2636a5414385c4e51a840c66b898c2d8a90cc713,0x8daa80c6297131a5a550c42e2628cec2a0a5c4c516c59830b89cc2d08185d713c23a0e501ae2740981b2a65c4c69695440cb898c2bb15809713144b82d192e2604d704e525c4e8130b1d44b898daa823a09713186b6050bae2780b62b0165c4e616841c26b89d02614ca997131b55019432e2784b4aba065c4e8130b2a2cb898daa825059713985742a212e263037454331c4e81aa95884b898175d13149713d45620c518e2784c85ae025c4c696aa1c04b89d0355288c9713,
0x22c585ac885c4e8d2a0e910b898c2d2a3129713805b93c252e2700a72634a5c4ee10815ab0b898b94159161713806a1170dae2700d62641b5c4e01744c136b89e02aac8865713185d086ac2e278443564585c4c6b160c8b0b89ac40c35b028cd7134c81467615282e26a90289702b465c4d520516c59c04b89ac44c2d08170d7134c8c23a0e460ae2731140981b2b45c4f2206d54063a0b89ac40d2d2a8701713141b845998e2730b42a1985c4c506e50386b89814dc2274c713,0xcc2d0a88c9713c05d141592e2606ba2a2325c4e6185a2264b898b90b290e1713a255858192e2730a42a1ca5c4c614c56314b89cc2888566971382e11066d2e2785c22ac8a5c4ee18506b50b898a88bab82171382e11074d2e2785c22ac1a5c4c558595830b89d1aa81d06171398521511d2e2780ba2983a5c4e8b8458874b89dc30a0b56171315117581c2e2746aa0a4385c4e616908394b898c2d314629713185a22acc2e2628b844cd85c4f51420e990b898c2eb086a1713,0xca35210729713185a62ac42e27a8a10ccca5c4c0b70899b0b89cc28b2868971316ac247412e2744d5676025c4c51a951894b89c1a8c991297139851686a12e262d58474425c4e606841c36b89e02a8c886d713c2519180dae2630ba40d525c4f0a84ac8b0b89d132cec149713985a150e12e2630b62b1825c4f0174518a4b89816e8a3149713035d13a212e2630b6581a25c4c5c8595910b898c2d8ac0c971302dd141592e2606ba262525c4c616cb0264b89d12ac1c149713,0xe165543221713185a558c42e2730b4215985c4c5170519b0b89c16e083361713c2dc156442e2630bac21a85c4f0a85b1910b89cc2d215119713985a220cd2e2628b8450d65c4f51428298cb89e16e11322971398622d1132e262c58594865c4f0b2aa210cb89cc0d08570d713806b15641ae2700ba2ac135c4f094654c06b89806e8b310d713185d210d52e27854258c8a5c4e806c53066b89d02a8708cd71380d195819ae2601ba2c2335c4c617484274b89e162a19129713,0x380b622c195c4c61ad05394b898a1dc0a971713985a1070d2e2630d6035a85c4c5ad113510b89e131a83829713448985a42a1c2e2689030b4c56305c4d422616888564b89ac40a2e11466971350882dc220cd2e26a1185b8455905c4cd20617590868b89c440b16165641713145c228e92e27a8a140ec25c4e0b70883a4b89e16e115609713162c2cac12e27859550e025c4c61698ac0cb89cc2d110a59713d450a06652e2705b8440d65c4f0b708a90cb898c2eb21099713,0xd11d585809713c05aa105cae2784b4650325c4e5198a2a84b89d11d584149713985a151192e2728a3212b25c4e894656064b89e02d3444e17131621758192e2744ab0b0325c4e60e90a894b89e02c50b06d713d46a0a0e52e2743b8156085c4f50e0a2c44b89c0d0d75809713a19ab0b042e2730a102ccb5c4e8d7029894b898ad6175109713831aa86252e2730742061b5c4f00ec50836b8980ee88886d713a03d20aa92e2703436b0525c4e8656160b0b89cc2ba42129713,0xca28585859713a25c0ab032e2780b29a2265c4e0c853ac0cb89d10d585819713945c0a1632e2728a1614c65c4e89702a88cb89c190a75119713a21ab0a232e2728ce9084a5c4f016c51826b89cc2d083869713b86a440d42e262d6889a885c4e03b559c14b898a2ec3346171316b586a0c2e2728d48423a5c4e51421a174b89ea0d1054e171316a226a1c2e2731d50d03a5c4e615d0a884b89e02d50b065713943a321292e2784b464e025c4f5058a2c50b898b1a175809713,0xc19a14ea21713a233561442e2780b6284175c4f51750508cb89ca35085859713a23b815052e27a82e0a2a85c4e88cd58414b89ea2ea10709713943b821292e274477056025c4f505c02c54b89c19a175809713985742061ae2780aec50835c4e80ee8a026b89d03550b10d71302bba2221ae2780ae1a22a5c4e0cd03ac14b89d119585829713a01d62819ae2740d5422335c4c03ae88466b89e02b868529713c262a881d2e2730b4854465c4f51682868cb89ca2e050959713,
0x343b8150195c4e80f1b02b0b89e1695440e1713c03b14a0d2e2603ba2829a5c4c077454434b89ea30a2b46171315d58880cae2628ce98a885c4f016c45836389e02ba62a21713c05a556242e27708c8a2a85c4e8d6141d10b89a644c2ba42a21713588c05b142c1ae26a91a8ba828385c4d32250ee05094b89ac44a350857097134c8a23b815602e26591a82e0a2c45c4f2220cd0a7580b89a645119ab0b01713985a102ccae272877028585c4e51a842b30b89d11dc0aa21713,0x8b295840cd713185762b012e2780b552c191c4c0aee8a0a4b89815dd15109713a047ac1512e2746a540e885c4f016aa4172389818dd108cd713a047ac0a92e2741a5614391c4c616c56064b89816e8a0ac9713035d11119ae27409ac15325c4e8c540e8b0b898a1d394a21713c058a960d8e277074140cd5c4f0741cac10b89d0ee051825713a03c6c1542e2785a550e085c4e51420599ab89d068d14075713a0d1a210eae2706a560c435c4f0162a4176389dc1d050875713,0x815dd1414971300eba2621ae27a8b8411a25c4f096aa1c04b898a35314a19713b86a0a063ae2728a1606175c4f0941cac0cb89d12e05181d713a04c6c1532e2706a5616065c4c51729842eb89d068d1405d713a0d1a210bae2706a5614465c4c519d31414b89e02d8ab04c713943a1030eae2784741ca0a5c4e8188b2346b89eb3528380d713c05aa310d2e260577442985c4f517081a30b898b5e585061713146a6281d2e2728a1030bd5c4f0941ca074b89d0303264cd713,0x34632a0e911c4d320519d314a0b89ac4602d8a960c7134c8b8674140cae2699128742c0c35c4d32308e839580b89a64511dc0a3057138c8a0478d82a2e26b1184b4aa1c05c4f512840b32b89ea0d0a070d713a31a34501ae2741d7089835c4f096954310b898c2bb1520c713b86742061ae278576043531c4e88ee08c06b89d023c60aa9713c05b1520b8e2770ce828435c4e50e858426b89d11dc0a80d713a0478d8152e2784b4aa2065c4f015d8a504b89e02d52b109713,0xcc2e1150cd7139850a90ccae2701b8441d35c4f03708ab06b898a5616560c71382d2a8cc42e27a8d6050175c4ee14206c2e389ea3505070d713a1dc0ab018e2740d0d81aa5c4c5ca0b290cb89d161584a19713983a15221ae2628ba284335c4f00ec52906b8981ae88b14d71301dd15221ae27a862ca0a31c4f0c85a5c06389ea2eb020cc7131467614688e2628b7188871c4f016c46b06389d00ea62ac4713146b8c4c18e2780b72a5831c4e819c3452a3898b8a82d644713,0x8b8a165644713185362b032e2780b5434171c4c0a6e8a0acb89814dd15119713a063641932e2746a540e831c4e614d0a88cb898a2d58c05c713c01ba282b2e260637454465c4e818d9054cb898b8a16521c713a0d2b09438e2730b42a0c65c4c616c5610cb89e02e8a115971302dd1422b2e2606ba234465c4e81ac80d4cb898b90b2b20c713d46b02819ae2628d6150b15c4c51702b18e389ea350502e5713c1d072a608e2743b8146c11c4e81a1b0568b898b94165641713,0xd02606cad17131b55018e82e2634b4aa1c05c4c61ad8a306b898a25c168cd713025b82731ae274098195aa5c4e8d5031d10b89cc0da1070d713181ba2a198e2780b5464435c4c0aee888a6389ea2e10328c713a0d4267418e2771b907a831c4c51ac0a62eb898a35854a19713945081d0bae2784a0e46075c4e81053354cb898d16063a297131652b0b032e2730ae854185c4c614d8ac60b89e02dd15809713c03ba28452e2605374518a5c4c0a6e8ab10b89d031b20cd1713,0x8075d15621713d4562098a2e2784c85a5c05c4e80758a50cb89d03550d11971302eba222b2e2601d7454465c4c606e9284cb898d2d548819713185b029a96e2628d4c52b05c4f5168281d1b89ca2e05032b713c25072a606e2744b8146c0dc4e81a1b0529b898b94165641713d451a28296e27a8a141ac2dc4e0370886a5b89d06e116a0b71318ac24ac1ae2706a561488dc4c61ad81466b898a33b0a941713144b815a32e2628b62ce025c4e616840b86b89e11d072305713,
0xd03386c151713c25a550e02e2630aec54c05c4c512e0b18cb89ea2ea102e1713943b820652e2705d7041ca5c4e88ee08d80b89d033860a55713171504ac8ae27a8bac0a02dc4f016c54c05b89ea2ea0a0e1713943b814252e2728d4215c25c4e88ee05580b89d03386c0557131715059486e2784b4aa0c0dc4e5175084c5b89ca35c1094b713a26b82b016e2740ce180ab9c4c5c5412915b89cc2ba15221713181ba2b032e2700d6c55905c4e016e8ab04b898175d11629713,0x4506e1168cb89cc2d0a90cc713141b8451d2e27a834281d85c4e0a6e11074b89d075c227417131715059582e2784b4aa1911c4c519d85422b898a2d8b160c713d45d4140c6e2728d4214c2dc4f08e839580b89d11dc0a305713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf76 : Safe 1 [3968,2144,2072,1104,1060,584,276] :=
  runRoot_sound 1 (pr := [0x80020000110000088000044000022000010555580555de20000090000048000024000012000008002aaad00155559555620000090000048000024000012000009000004800002]) (cr := [0xe02d1216ab313a2ac233446627459962e88cc4eb17042564c89e02d0998e9913a35c15819322785a98303a644f016885a95989c1550f112b313cc58150e9322770b9a7852644e8b835a0a4c89e15a634149913c041a96ac662742c233458cc4c69550c8b1989e6350a10e1b1314579421c3627a8d5a2e086c4c0d7358870d8980ebca91a1b1398512e0d5662775423868ccc4f31a8503b0d89ea3568c0e1b1301d7911ac362730a250d1acc4eea8472839989d172625063313,0x816e099959913c05a252d46627455838688cc4eb1ac08174c89e02d8d5219913c05a1aa63322605b834656644f0b5ab8c0cc89e02d12568b313a2ac23941662705d550e02cc4e81ac4c874c89d035c818e991302d99115e322606a98333a644f016895a85989d1560e510b313cc581521d322780b1aac8a644f014355994c89d1706b182991302e0d332d322780a24a5aacc4e858470d15989e62d8150c9913ac5c1a129322780b434cca644e8d706ac04c89e16b4c1829913,0x22b5859418cc4f074a830b1989a84662d8152199134c8ac5c1a0653226a1180b635590644d62301686ab30c89a6451ae0d1b0191358802dc1a665322671180b4494b4cc4ca228ab08e1a1989d62e0d0361913a35c1a344322605b834cd8644f0b5a74110c89d15611c22b31382eaa82c4662780b635582644f01686ab84c89d1ae0d182991302dc1a729322785ad3a202644f01689294d989c17554181b313ac5c1032b322780b62ac86644f01685598cc89d1ae08d819913,0xd62e050963313a1dc0a944662743a54148ce44e877028591989d0e95a0a233130ead45844662758b844252cc4e07708b505989d0ee110b0b313a1d8b4141662783506b08acc4c3b62d4405989d0ee11414b313a1dc22129662743b168052cc4c3b62d4085989d14e50521b913a298b4143662784b950606cc4f3160ca825c89cc284c52ccb13c1d832069722743b941482e44f0760ca905c898ad61652233130ed2b5104662730a1305d32c4e8772808a5c89e0ec19114b913,0x11aaa1cac88626283634f0a644f514260c74c89ea0d0d0729913a0dc1a11d322746ad3060a644e837069c14c89e63036509c3131ad6a5043862758370503a644f016270874d89ea0d0d0b19913a356983053226c6b83460a644ee143cc4461898ad616560c313a33aa0a43862798b02a0ba644c61634e914c898c286ab32991302e0d531d3226c5c1ac60a644ee00d62c4e1898ab0b2961c313588ac5c142297226b1143a728290e44d122874c5a0a1989a24076c2b5103313,0x8c2bd15819313c05b1aae0262730b7355c04c4c0b746ac0c989816e8d3829313d4382ba222627865447290cc4f016c6ab10989cc2dcd562131302dd1aa1c262605ba34c584c4e8762d0314989ea1c15d0a1313a2b8a0d43262728b814e88cc4f5158884a5989d02bd14343313d4506282b66277010d62c4cc4e8a5a63510c89d14e4e82239131a6a9d101662798b605416644c616c69d20c89d62e0d0d09913185a1aacc322605b8354c6644d8d706a980c89dc28798314313,0xd62e0a114b913a352d3148922743a62d050cc4e8ce5503a09898c2d993b03313ac5d0280d662780b6155c0cc4e616e2ab81989e16c195843313c2d9827086627a862970550c4c66a50e523189e62d815819313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf77 : Safe 1 [3968,2144,2072,1104,1060,584,274] :=
  runRoot_sound 1 (pr := [0x4400002200001100000880000440000220000110000080555580aabbc88000022000009000004800002400001200000900000480000240000100155568015555aaaac8800002200000900000480000240000120000090000048000024000010005555a040000120000090000048000024000012000009000004800002,0x4002200001110000088800004200001]) (cr := [0xcc350c550b31316ac1ca21662730d4260c74c4e81664c88e989dc358a161d313025995233a62606ba2c4474c4c615cb0155989cd5097162b313946ac2065662630b5c5488cc4c61688a971989816e111763313c2d8ae2c4662628af4c0a8cc4c5ab08cd11989d1a558d623313146ad4225662628d7205cacc4c0b5e4459998981aa80bd2b313b866052ac6626365052c58cc4e61a84c476989dc3588b0e531302599119da62630ae50558cc4f0aa6a58b19898d62a0b163313,0xd1ae111a1b31316ac238456627859550606cc4c616b8ac059898c2d114acb31302dc228e9662785b141582cc4e8d7088b159898c2bb2c08b313c2caa82c4662630b5ab088cc4e517040bb19898c2d0a52e331302dc142ec662746b823588cc4c615db01519898b560e1a23313985ac2a21662728b8441d2cc4c61688a175989e16c50162b313a35c22ac1662728d856222cc4c5ab08e505989e16554460b313945c10761662630b4285cacc4f0b5405895989d1ae0ab10b313,0x344b835602cc4f0165744459898b1317580b313a23ab0b01662728b8342c2cc4f095aa0895989d12e0d510b31316262ea216627447561442cc4e518d61095989e02d8990e5313184b43465662706b5ac60acc4f51740c1519898b4a626a2331382e755306662699130b585418cc4d320616b8ac21989a844a2e1102eb313588185a2294b6626b1005b8450bacc4d4228d7088d61989e640c2bb2c05331368816ac23868662728b8440d6cc4c0b708a1ad989e16c50521b313,0xcc2d0982e5313941b8342c662784b5aa088cc4e886e0d5119898b0a62ea23313a21756144662780b6270334c4f510d0d095989e12d6a880b313a21b83505662728c7062a8cc4e885d58415989ca0dc1095b313d44342163662784b550606cc4e886e0ac0d989ca31c0589b3131614c6b05662730a684c474c4e806cc988e989dc31b1461d313029ba2623a62780a63a22acc4e6a5077415989d10b58582b313985ac2a21662728b834252cc4f512868585989e12b54182b313,0x230b5c5602cc4f512868386989d12e0d08cd313a358a0cc1a62744b834e034c4f5103b2845989c16b58580b31382dc22159c62746b1418334c4d8d708b066989c16b58510b31318535c544662628d62643b0c4f517571111989814dce216331302eb1521c662630a5d9428cc4f5ba340d11989a244c29ac2a23313588c05b13843a62689128370684acc4d123510d0d0b1989ac4612d6a8303313448a21b83560662709128c7062c4cc4f120585317581989a24510bab0b03313,0x1848d4421d9426626b1184d5a60c14c4f51284c172989c14dc2215e313a33b14043a6274677088874c4f09ab4c1129898a31b13a1c313d443420e3a6274437042374c4e89aa60c0e989d10dc1381d313d4421ca15662628d6274330c4f510d0d08e989d19d8a060d313a21b83503a62770858b02acc4e897350505989d626a108cd313a26a98819a626c4d7050334c4f3134142a5989ea2eb1421b313029ba282b6626053745446cc4c614d9304d989e1354c181d313,0x1c0599aac42627a894341d84c4e89706858c989b12e0d6b01313a049ab14a66261d544d2b04c4f31468a0ac989c16e110d59313c2d8a0b832626c5b8457064c4c3aa89a50c989c16b585621313cc536042b862630aeb8a910c4c516e71306189e02d89d21c31318574454b8626053666b070c4c0bac54b0e1898a2b7a60543130ee584a5886263572aa0b10c4d120614d71581989ac40a3589d21c313448d4434341ca6268914437068474c4d6228cec50162989a24510dc1a705313,0x8a3589d819313c01b335446626309686a98cc4f0aec50162989b135c1ab01313a04d2b62a26261dcb096304c4e8973503a0989c635c10959313ac4d42163262744d5316064c4d89ae0ac0c989e626a20a9931316e503943262730a684c58cc4c516e89c05989c035d1322b313d45d62858662605374518acc4c0a6e8ab119898c29b260d3313d6642ba60662628bac5062cc4c0bae8a0a59898175d1510b313d45c23811662705d531602cc4f316c084ac9898c2d7158c1313,
0x862dc22b0b313945a13c0b862728770881acc4c0aee11435989e15d8a0a4331362eb8454866261dcb09610cc4e0bab4c5221898c2bae2b01313146b13a438626309686ab84c4c096e0d58c989e15d8a0ac1313626b835602627409a3ac544c4e0bab4c580989862eb158433138c6b8216166272837041cacc4c612d0ab31989812dc1531b313626b82a606627709601994cc4c5b940e1a1989e625b02a19313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf78 : Safe 1 [3968,2144,2072,1104,1060,584,268] :=
  runRoot_sound 1 (pr := [0x4040000220000110000088000044000022000011000009555620000090000048000024000012000009000004800002]) (cr := [0x102dc22a5c2e2728d856444cc4f0aa88e521989c00dd13c29713d450a10e52e27a8344503a5c4e83708a314b89d06e110729713a358a10c52e2770d056428cc4f0b6262911989ac44a2e09834c713448c2d3141706626b1144a7274111c4d1220b4b58562189e62839416331382dc421ac662785a541708cc4d8d710b511989d1294e823471382ac2d2c3862730ac654131c4f314294185d89e12b19520c713c256320698e2744b93a0831c4e88b0acd0e189c16958561c313,0xea2c08434b713c2d3141486e2746a629410dc4c5d2b4e0a09898a35853b03313185b02ae1662630b305598cc4f5129083b1989d12cc10a5b313a259827486627709056454cc4f0898b2b23189cc2d615221713c05ae29482e2740b8452b25c4f01688a52cb89c1ae1152c1713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf79 : Safe 1 [3968,2144,2072,1104,1060,584,266] :=
  runRoot_sound 1 (pr := [0x10220000108000044000022000011000008800004400002200001100000880000440000220000115556200000900000480000240000120000090000048000024000012000009000004800002]) (cr := [0x384aeaa0c0cc4d123006d8d562189ac450356a1a23313548b86b63458862689001b746a870c4d120036e8d316189ac4519d8a10c5313648d417057428626b103676284314c4f50e85088e989d05dc2281d313a0bb84423a6274676284074c4c6cec5080e989e00db1561c313b86b622c3862601b7454370c4c036e898ae18981ad54b11c313d41703a1586278036c6a870c4e81ab50895989dc35b1a21c31300dba342b862606b5aa4470c4f006cae84e189ddab881a1c313,0x815dc22a63313c2bb15808662706ab074b10c4c3d6c52821989e025b1aac1313c05ad4ac42627809686ab84c4e896e0d680989812dc1a729313c2bb158182627a82c58e054c4c3d6c52860989d035d1322b313c01b62ae0662740b745182cc4ee1ad88b81989c1adc1530331300dba27056627a8ad813150c4e0d5614b81989cc0dac2163313c04b63548662740b746a02cc4f016b52911989e025a1aa6331300daf4584662606b5aa608cc4e812ccf029989c1aac1d303313,0x1ac1b84425662718d708852cc4eb16853031989c19dc22a43313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf80 : Safe 1 [3968,2144,2072,1104,1060,584,262] :=
  runRoot_sound 1 (pr := [0x8200001100000880000440000220000110000088000044000022000011000008800004400002200001]) (cr := [0x358d740a0acc4c50ee81435989815dd0232b313c25a550c88e274577408c0cc4f09694e82238987aa94584331318575c54886278096c6a90cc4f515d8102e189815dd022ec313c25a550e02e274577408b10c4f09694e880b89dc2182b215713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf81 : Safe 1 [3968,2144,2072,1104,1060,584,259] :=
  runRoot_sound 1 (pr := [0x440000220000110000088000044000022000011000008800004400002200001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf82 : Safe 1 [3968,2144,2072,1104,1030,584,517] :=
  runRoot_sound 1 (pr := [0x2aa895600ab00420000014544a2115108a88450002000000b33599a4422a2805140200001100400008802000044012b22455229548aac8955228000088021588a2b22400000880256228000088025500aa805540200002200ab225548aaa4555229548aac0156009108a88894422a2115108a88894422a28051402,0x10ac45159122b114220044015500aa80554021000000880000044000002000440003000220001800110000c888000644400032220001810000004800000240000012200510028801000110042aa2456448aa452a9155912aa451591202b11456448ac4515402aa0155008aa015500aa804aa895544ab115588a22004401,0x4aa455644aa914000044010ac4508000004400000220000011000000880000040000088020000044012232366844646cd223236691191b34800000240000012000000900000048000002454480001100400800000240000012000000900000048000002ccd2291400044010aa89159122a914aa455644aa91456448,0x1564488801100444008802100000088000004400000220000011000000880000040100000048000002400000120000009000000480000020040000012000000900000048000002400000120000008010000004800000240000012000000900000048000002ccd22914000022008000110040000880256448aa45,0x11000000880000044000002200000100080110048008802200000090000004800000240000012000000900000048000002400000120000009108a0aa89159122a914200000110000008800000440000022000001100000088000004400000288454544a211400044010aa89159122a914aa455644aa91422004401,0x100022008001100420044010801100440000022000001100000088000004400000220000011000000880000044000002200000110011004800880240000012000000900000048000002400000120000009000000480000024000001200000091512020044012b224200000110000008800000440000022000001,0x11000000880000044000002200000110000008800000440000022000001100000088000004400000220000011000000880000040004401]) (cr := [0x8a2e8c2a6270bd450158cc4e17a8ac2b0189c2c6a2c6a831385d785c022e2b0bc29ac054c4e477514307289c2f515060cb1385ea2808d8e270bb50631b044e1628dab46889c2c5d7060d51385ea281716a270bd70619c145617ab82008baac2ee82b01195385eb280c42aa70b128d182ad4e1770b04c50a9c2f5818b0a15385d1760c152a70bb306153054e17abc05850a9c2f570400b55585dd056018aa70bc250298d54e172e0c1b02a9c2ee818a60553858b8314c8aa70b,0xcd431ac05270ba2eb8050b4e17ad804a8169c2f082d76029385d0c5821792b0bba0a0232b4e1760b002b569c2f0d43074a9385eb0094a15a70bc20aec22a4e17ab8281194ac2f4a2862529385cb4317405270bd6c02142b4e178416ba4449c2f582c0116d585dc2d60232270bd68a188544e1628ba305589c2f0b60a7211385e16b80156270bb456342844e1780aabb0889c2f514460d51385ea281616a270bc2d7003544e17a8ac584289c2f582c0132d5858d458c546270b,0xe9450c156270bb85a262844e1775cc435089c2f416b00ab1385eb5812942270bc20ceaa444e178416b15189c2f51a895031385e14312aa6270bd05ac054c4e17ad604a8189c2f0833aa831385eac58022e2b0bd60a184654e1746b4307289c2c417460ab5385dc2808d8e270bb70621a844e1785a8306589c2f515854c113858d44ad1a2270bd5c14085a561634a2b14c49c2f4a2860ca9385cb4317181270ba2eb802a34e17ad804a5069c2f082d761093858d28ac585270b,0x1748b85b04c504e17321ad818b0a09c2e5228bae0c151385ac4598561530270b988d6bc058504e16a91851a56a109c2c4a2e8c1a9385dc2d82621270bd6c0c58424e1745d7060c49c2ee82b12909385eb5e02c21270bd5c1600995617aca2860a89c2c4a2e8c2a5385dc2d82143270bd2c0c5c814e1766158460a9c2f5af014a11385e14695a22270bd6514029c4e16251740ab29c2f4b00b9065385d98508c0ea70bd6cc2941c4e17851a544389c2c578542171585e105ac52a270b,0x1b7060d8234a176b0c63448942c5ae0a0bd1285d16074199a50bb6060ea234a176bc043446942f5b00a0b71285eb600c1ae250bd6002975c4a176c0c63438942ed58080d713858aa6c01ae270b166b4861c4a174dc01ac38948edc18a0e8d285db83181b1a50b173b418234a174d0c6a446948c60aba60ad191dc1660895a32bc15620d6b464604d5912d6942e8519c20ad195d0f038495a32b508d5c16008b5616a917416b01189c2e52359450c429385e880945d182aa70b,0xdb3060d11a50bb5c0c622c4a176b9808456942eeb031442d285eae002ba6250bb660c182b4a176b818d418942ed7301282d285eb5c001ae250bb6600d81b4a176b8063438942ed180a646d285d166c01ada50bbac02831b4a176c1063436942f58008756d285db3010d0da50bd6b8050cc4a17ab8002ed8942ed9831602d285dae063506250bb5cc01a234a177581806c6942ed818c688d285da3006b72250bb5e0296244a17ad60505c8942c5af600d91285eac005eb2250b,0x1aa0c283634e1774142a4469c2e8c2854c8d3858ac6d452e250bb7063066c4a162e0ee06b8942ee0dd00cb1285dc1d0cd82250ba3502e2dc4a1758da806b8942eb1a8c6871285d1a81716e250b1468e56454a1740d2c6c8a942c612b94875285c1aba0962a523c2c7602c54a1605c6a81ba8c8f0b1ca0b15285e12bac882a50bc28ad83254a17291ad700a0b8942dd22eb031418d285cc46ae002976250bb88b660c1b034a171916b818c688942de22d73010d0d285eae0029ae250b,0xdb0611d05a50bb5c021c2b4a17ad80510b6942f5b00621ad285eb600c531a50bd6015832b4a17ac004a5d6942f580660cad285db03131a1a50bd601583634a172e006a6c6942f580660d8d285db0610b15a50bbac0043ab4a1775800c656942edc0405ead285eb8080bb5a50bd6012962b4a17ad8051196942f5b0060cad285eb00ac4a5a50bd6002176b4a176c0c4d416942edd04011ad3858b30d4531a50bd54028a634e177410505d6942ea828d4c0d385d1850a991a70b,
0xdb3018d0e250bb5c031a1c4a17a8146323a942eeb0300d8d285db0318d11a50bd40a0e6e54a176bc063446942eea1c00d8d2858b708c1b1a50bd430299634a176e0c1b046942f50c0c658d2858b5c1462e250ba2c0e8c634a176e8050738942ed83085d0d285db83a01d1a50bb5c0263434a174581d1a16942ed830c60ad285db83a0685a50bb5c026a0b4a177510066b8942f5a200cd71285ea2500bae250bd4414175c4a17ad02c2c38942c5ae0a3331285dba014666250b,0xdae018c0ea50bb4601991d4a17758180cd8942eeb0300d71285eb0318176250bb60631ac44a1768c0435b8942f5818a0bb1285daf012962250bbac0c02ec4a176c0c62c58942ed18085bb1285eb03143a6250bb5e02560c4a17ad60510b8942c5af6021b1285dd5814172250bb701a831c4a162b1862e58942ed63085d11285eac414176250bb586263444a17ad700a0b8942eeb031418d285eae002976250bb660c1b034a176b818c688942ed73010d0d285eb5c001ae250b,0xdb18c21a1a50bb58da80e14a176b8189a82942ed7300e505285eb5c00435a50bd6b800a634a17ab8050656942ed98066c0d285eae018195a50bb5c0353034a1768c03a646942e8b36019ad285dd6014331a50bd6c14085b4a17a892805d6942ed82078d0d285db80b8171a50b160c342eb4a176cc038686942f5ae014465285eb5c01832a50bb661851194a17ab80085da942ed8c611d05285dae0626a0a50bb5cc033444a17ad700063a942f5700a2565285db300ec0ca50b,0x74206ae9c850e189b88621dcb060cb13d41581c158e47aa608382b1c8ee0c1aa84e191dc2b5410b470b06dc1aa118e462bb950427342e5235ae01442d285ba45d6062866250bac8d6b80314c4a16e916cc30a0c6942e623570012975285cc45b18c2174250b948b58da805c4a171916b81898d0942de22d7300e1a1285db30c282e250bd5c004a6b4a176c630858a942ed636a018d285dae062622a50bb5cc038454a1775818a1c2942f5ae00c585285eae002574a50b,0xbb80c85254723b8035561a86463315d3855142f074a14336291874a1ab06c523170b706ca8a1743b810e95148c0d6b0a9ca38581adcd521470ba33a3221a961635b8346051c2c6b42a446a385b06d0750947231adc1a2228e1635a1521c51c2c0d6e5486a385d175088cd470b1adc1181a8e16c1b46a1151c8f0a551432e291ed42043a5c52314aa3560b8a47a84287297142eea1021d2e291a1ae56e21c70b570cadc438e175618d54871c8d5c31aa90e391a8405ae60a22c723,0xdc055418cc713a1d390b018e27b0ae8a0a31c8f614a601aa391bc29540a54723546d41b028e16aea1836051c2c2a33a4d0a3918b81d452d471357500d81a8e161519d34151c8c0775c8336189877541c06c31316e1856ca862743bb00e950c4ed183a813a38981ad79106c713b80a818cd8e2743a70b0151c4f615d00a36391dac6050ad432377023214a8e477060d55850c8ee15aa0c0a3858ac6af1a1450b15822ea5a8a4770ad510151c2c5635788aa285ea30298ad4323,0xe54076a04c7231a815a3718e27981ab46032c4f502a06c663898d46ad1a0c713c1d2a8a198a4746ad0d433142c3a551ab06291877214394c50b17216e0d98a1743b9021d3148eac08b426639185adc140cc70b5750158198e177204561332c8c0775ca86618981abb90acc3130eeb820e986261dd550e030c4c5b8642b66189d0eec1074c313a1dd4219986261d2b5103314cd50eea1066191d0eec10acc313b460eac098e2606b5e54831c4e8cf508166589dc03a5094c713,0x3ac080cec2d42ed8160e885a858d6055d10b50b16c0a8ce16a17a8ca80ec2d42c6b0572845a85b846c2b08a62c32370802e7514e88647a11b0ae908570c4cd206a6b19182389bc407752a8704313c48a43a721608e26e103315534b1148c6a6b1911238987752a8624313a43a721448e260636a6a831c8f65402d0a63918575ca880c70ba46ad51018e26f2a01b4231c8f6742b5306191d1ab4290cc5231ab5452c18a47ad60236031c4de54500d46391dcc0d502ccb13,
0xeb02158b0b50b9704067616a176c0b0cc42d42eeb0214465a85cc2aa2c0cb50bd605458196a1635c14b032d42c5b02a3465a85eb02144acb50bb60426a196a16358159432d42eea1081d66285dd428056cc50bd427409598a17a8543b033142f508076566285d14299d0cc50bb90b9d4218e1772143a1431c2ed0466a886389dc2a11d10b50bb90a1a1618e177509812c29c2ee16868485385d1740ea10a70ba2e1604e14e17685867042d42eb1b0b0285385eb6042870b50b,0x22d8131a98d42f5810a1d31a858b60ce505350b185b1520b8e277602d40971c4ed0355082e389e16c0a905c713a28394a0b8e262d8151998d42f519501d31a858d60ae505350b948b4318d5038626f11686b0708b142dd22d806a5311989bc45b02c2162b50bd6042b14c6a172e080ce98d42ed81619831a85cb80cd0a63313d6008574c66276c0264c1acc4e5235b0214465a85ba46b6043070b50bcc8d6042b1296a16e912e080ce52d42dd22d81619c05a85c640d6055ca0b50b,0xdb02c3380b50b1ac0ab9416a17aa044a1331cae8d6a0a066385d18d4c40ccb13d6822c0994e47ad80442b2cc4c5b00cab85989cb80cd094b313d6008572966276c0264e82cc4c6b04aab05989ea214288cb52bb85414a196647683901632d48f514a10565a91dd4079084c713ba80ea0618e27ae16354831c4f0b582ac06389ea055418cc713c2e7423018e2785ad580831c4c5a356a1063898b605462e350b16c098c6c6a176863152870c4ed80629d11989e085aec21470b,0x368c04adc2942f2a1d81086b85d158d6310a50ba33b408e14a1746b4350429c2ed4308e885a85dd500c550c70b16b8150f18a176c4307442d42f56a8170662858d5e12b10a50b948d6c08510b6a17191ad810621ad42eb235b020c531a85ca45a18c6a8c4313708b43503c688a16e916c03529c0cc4e322d813131a1a85c44608555d84470bb4318d5038627686a0788b142ed806a5311989db0262622b50bd6c0851196a17ad810c1c2d42f5810ac4a5a85cb8203394b50b,0x1c2e1518216e2785a42b042dc4f0d6b468863898a34a5510b713ba882a0616e27a89550442dc4f0b0466846b89e840b5c0a8ccc50b708b740851998a173116c4308e82d42dc2356a80ee06285ba40d5e12c60a50bb740850f18a176c4308c52d42f56a80e8c6285eb10a2c0cb50bd421459196a1635784b032942f570203566285eb100ec0cd50bd4201d919aa16359847432942e8b0283565a85eb02a04acb50bd5501dc198a17458267432942e8cc516385285dd0316b10a50b,0x1948ba882a8096e27891b500b52831c4e52351b0a8185b89cc86a2552820b713308c2c11a341ae27b500b50531c4f51b0a8425b89ea2552804b713c2b0b0859aa47ab0b00633548ed58094865a91e15836c0ca523970a2b0594a47ac00ab0335c4ee16840c65391dc2d7010ca523d43a211594a4628d295052dc4f6a016a886389ea2550114b713c2c11aa09ae2628d2a9412dc4f6a0352826389ec28a8684b713d455282216e278581a94135c4c616952885b89dd40aa030b713,0x1d620c3a318a176e0d50262d42ed6a0130a5a858ba502b8ca50b8b50358194e1773805b032942ee02d624652858b6615c0ca50ba2c0a8d196a176e0b01632d42ed5009a865a85e16095d0ca50b172a056e18a176bc407442948c6d2835085b89ea1012b70d50bd60680d616a17ab404ac43542f0b03ae8852858b584c6b0c50bd5061dc218a17a868512c2d42c5ac672885285d1606a898b50bd620c5c198a176b500d442d42c6af0ae0a5285c240a34a54a0b713,0x1b48ca0a194e472e14862b2948f5ae008566189eae00d0d4c313b60ca07416627ab80357030c4f562ab84059898d6615460b313d60aa8819662770a501632d48ed380d2865291ea1d220aca523d6c02a1096e27ad80640c2dc4f09682ac05b89ca3554180b713b601723016e262d8265482dc4c5ae05417a285d1606a833350b8ad0c63054e1795b00a508dc2f0505ae115385e6451606a8d0b50bb08d620c3b818a171916e0d50342d42f322d6a013505a85c640d5e15d80a50b,
0xc4460a0b5d84270bb60631505662715a18b8889c2ed700c5316189e56c02521370ba2c0d51a16a17ac4187703142edc1aa0685a85dad4026a0b50b1abc2bb014a177581842c2cc4f58188ae05989eb0554380b313d606221a966276b114c282cc4c5ae0cab061898a34a54a0b713ba882a8096e27b500b52831c4f51b0a8185b89ea2552820b713c2c11a341ae262d702a333142edd0214666285db10c23a0b50bd5aa03b818a1635784b182942f6828aa065385eb100ec0cd50b,0x1a35b034442e2742b8505385c8eeb030a910b89eac2a29621523bb20c10d436477216805385c8e8d6c08870b89dd600a90e1713d58429c1c2a47764180d186c8eed0075030b89eba0ad5221713d660eaa442e2744d7214885c4ed0f282910b89eb00ad52217131ac15aa442e27ae82b54185c4c0d6a94330b89da33505061713c25cc2a0c2e263582b54185c4f4205ae05462e285e6451606a8c6350b8c8b60631528662791115a18b8c09c2dc22d700c53a2189cc8656c02528370b,0xe12d60aa21713d6015505c2e2728d5aa0885c4ed806ad110b89eb00684b49713bac01d4212e26358066a525c4f580554464b89ca356a8809713b601ab5012e26ec032c2525c4c5b06ad404b89dd600d03297131ac03286b2e2784b5856025c4e51aaa0c0cb89eb00b91819713d60084a6b2e263582c54865c4f5a130252ca91e02a76c219523d6854085b2a4785c85b086548f0aad80b0ca91da16a01719523c2a39c1432a4786aa97286548e81aa62a30b91dc85a182a1723,0xd098b910e1d23648d43850a232a56f117315052864c8de43581d5440c989e245c294c0b19523648b4e4069432a46c91a874a1056548ee62a0a0ac991eb03aa8119313b8529812b2a4769c80d056548f54c1a028cd91dcc5415119323daa76a02326476ecc054464c4c51316168cd89ca45d600f2109713348bac01d40c2e26710358066a1a5c4f123096b05580b899c46b00aa8319713388946ad50602e266916c03568c05c4e623580342534b899a40b60d5a841713,0xca40d660ea8c131395e03342c26276cc02c2b84c4ed81e50314989eae015aa21313d58755c04262635700aac64c4f570042cac989eb03aa8819313d6601d5032627a80ea16464c4c6b307540c989e1a0a14359713b902258832e576c13206865c4c2c2e5488cb918b854c5919313c3416a8432e2742628d5384c8e84c51ab50991db8312a621313ba0742ac42627700ad05b8548f2b5814a10b91d098d9aa21323a131a8a9c264772044a8385caf2b5674070991d446cc20e1b23,0x6d898c2314a85eae054562150bd5ab807442a1635702a2c6542f5702144aca85eb1501d81950bd66083b032a17a84287646542c6b3051d0ca859844ab022d099723d48a34b505032e16f21ac5407606542ce228d0d4c40cd899c45a468a0a19713348d6a0458132e474696a08465c2f58a80e88ca85d1a1a98119b13b48d1402b2e27611ad70088564c4eb22eae00d0b0989d644af019a129313ac8b6601616326273116c0f281d04c4f3235700ad580989e646ac3aae101313,0x1948b60631aa06626e116c0d40f11542e6432b6062c21385ba45ae01a94c43138c8b5c098988aa1732195ae012909c2e5235ae04288ca85ba45d5c0850e150b748b660b0a232a16e912bc1019ca542e622d898c23a0a85bc46ae054570150b788d5ab807602a16e90357829630542ed982c2870a85caf040676150b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf83 : Safe 1 [3968,2144,2072,1104,1030,584,324] :=
  runRoot_sound 1 (pr := [0x554025555aaaad588aac452aaad5802ac012a915548aaa4555229999915548aac015600866453322999140055229548a5522999991d548a56558562295556aaab330056aaaad588a2b2ad5402aa0155008cc0006acab5500aa805540200030055aa914cccc8aaa455522aa915548aac0156009556aab19914d0026801,0x9108a44228666999a06669148a0ccd229142200510028801110000c88000688014400a200422915148accd666800c019a8a0145009108a22000014422a2115108a22000014422a2805140233228acab2aaac6802f156559548aaa452a915548a2b2ac6866470562282b1145655aa8055402aa01198000ccc0006aa01,0x200221148845]) (cr := [0xd0ec07542350bb85621a846a1780cab8688d42f036a02b2e291dc2a80175c50bd41a80acb8a4786aa005d7142f514835a0e291d171a4341c52317052d2c38a1746ba006a7142e8b7400e4e285ea2906b09c523dac00d6138a17417501a98d48f0d5060cb1a85dc0d406a63523b8541832c6a1743a45c508d48e8b9d06211a858c1a3a982352bd5c08035d8a17a8ae0053b142f581a00d95a85dc2c0c152b50bb8380d8856a174280635bb142ecc1886a15a85d6e018d42c50b,0xdb8306b42450bb856296848a16350ab3589142f570500d6a285ea2d8014dc50bd607403626a1770b430548d42e8b00c6b6a285d76018d61450bc20d5c3426a17ac0e81614d42ee16861431a85d1601ab65450baec03560a8a17841ab9414d42f062c063aaa85eb0500d8d350bd4580175a8a176c031ac35142f0a25a6069a85eae0a0565450bd45b004cb8a1745806ad95142ebb00d582a285e106acd11350bd60a8035b8a162dae0053d142f50ea00d91a85d16c0c153350b,0xd98560d42350bbab803a818a17841956688d42e89aa02565a85d9601aa0cb50bb30a0d41c6a1785801cab8d42f0832a6871a85e0c550474d50bb8582c4196a1770a018a3ad42edd0031075a85e14294c0eb50b15e15035c8a17a8b580539142c58ee00ab1a85dc1d06c42350bc2b00bcac8a175d6063509142c6782a5d122858b1dc02a6350bb83a0c42c6a1785601cab9142ebac0d50322858cf054d0e450bd58a8035c8a1743b830559142c682a60b96a85dc2806b4e450b,0xd75c03540c50bc20cab9416a1744d500656d42c598540d8da85dc2d80151b50bb2c031a836a17661443506d42f0b00872ada85e106561a1b50b16615032b6a17ad801a846d42eea28c508da85dd7414a11b50bc28ca52236a1783154063b542f582a00d8da858b2e80155b50bb8580d8836a1770a053146d42edd00a620da85e14296981b50bd457003538a1770b01b026d42ee140a644da85dae018d09c50bd5c1501598a17a8b5c0133142ee0ec16205a85d17402e4cc50b,0x3111ab82a00d7142f523516b8014e285b446b03a8036350bd48b85b030546a16f11707603620d42f2228aa018d6e285cc45985621a8350bcc8aeb8063508a171118419570d0d42f516b8016a285dc2d81831350bb83b01b026a1785700a5d5142ecc2b10d09a85d75c031a1450bd5c15005d8a17ac0ea00cad42ee0ec06a11a85d1540316ec50bb30ac42856a175d700c50b142f0832ae115a85eb03a80b0b50bb85b030a16a1770760310ad42e8aa01ab66285d98562540b50b,0xe7450c18a550bd4541831caa17a8a022e39542ed418c5c12a858a36ad162550bc2561d4252a1784a2c6d0a542f58408c354a95dd008584e952ba3512069d2a177072c0d0a542ee804ada14a85e158ac452950b146ad07252a1784ac5622a542f09456e054a85e128ac46a950bb84b0341d2a17a5025683a542f01aa0e474a85dd0560272950bb858186a52a1773160062ad42f50dc02a94a85d63410d42b50b1940358dd2a1745d830d4a542ecc1872a14a85d6e013542950b,0xd16c0c689950ba35821a136a1770b831626542ec1589a84ca85eb450138e150b145d0355c2a17ad1408d38542f0b440d570a85ea28b1a0e150bc0556c61c2a1770b601116d42e8d609502da85dc2b1aa11950bc0695aa232a17a0b5015c6542c6b6602a8ca85e82d80569950bc2d500ae32a1785aa011d6542f0b405638ca85daa01ac61950b17052cac32a1635b301626542c6b7402c4ca85c16e803a9950b1ad0357132a176e804ac26542ee06b01531a91dc2a0c396150b,0x8d28ac571150bb85a186a42a1798b6015c4542c6b00d6368a85dd450c3d1150b76c0358c22a17841ab7284542c694562c68a858d601ab71150bba8a18d1a2a16ed806ac44542f08356e0a8a85eb0501d8d150bd4580475a2a17a8b00ae34542f0d6011d68a85db00d630d150bc2895d81a2a1798b600e54542c6b00d1ba8a85bb601a315150bc20d5ba222a1770b5809c8542e8b606328ca85dc2d80189b50ba35821a836a1770b831546542ec1589aa0ca85e032adca2150b,
0xe82d60356150baeb026a842a1633c158688d42f582861394a85dcc50c1ca550bb8541831caa1770a022e39542edc1885a12a85e16a0c396150bb856157042a163512b4589542ee82d60388a85dc2d81851950bac6b01a846a1785500b9b8542ecc2b12a0ca85d75c03542150bc20cab9432a17aca280e34542f076c01474a85eb6011a0e950bba0a2b81a2a1775d056838542f062cb3068a858b1dc03b1150bac5a0cc226a17850c58ac6542f5ac0cd094a858d2874e11350b,0xdc2d80351950bd651408d32a17ad1601136542eeb00d1a0ca85d175c0351950bb30a1ca832a16358068d56542f0832ae50ca85eb05602b1950b165d006ab2a17ac1601726542f515402b8ca85dc2c08c61d50bc355008eb2a1770a02b1c6542edd007620ca85e14395581950bb98b601116a1770b5c0142d42eb1ac12a05a858d5c03454b50bb30ac3a842a17ad700b102d42f0832add10a858b9d60456150bb98b403146a1770b580548d42eb1a886a11a858d5818c56350b,0x345d8305a9542d522e82d60270a85ea45c2d8186a150b748b98b600626a17991a875c02a8542de22b1ac10d41a85e440d540358d950b948a2eb830d42a173116615872a0542f322bae013540a85c44610655b94150bb85b030e22a17a875c02c4542eb1ac10d09a85e15c02575150ba2eb830e22a17661587284542ebae013508a85dd05ac051950bb98b600546a1758d60850ad42c6aa01ab70a85d175c1851950bb30ac38852a175d700990a542f0832adc14a85eb28a0271950b,0xeb8075940d5237851086a9aa47a87610d03548f07452a066a91e0e856304d523c2866c681aa4783a0d8c23548eec19b1a06a91ca06acb40d523d40aa0659aa47750b3cc83548f0c1c21aa6a91d1ab50320d523c2962b80aaa462e82b6605542f0748b182aa91e128ad981550b1a515911aaa1730a292d07548e615e05c0aa85e94094b41d50bb85788702aa17aba2008c7542f515c0214ea85dd056022e550bb85818654aa177316005c5542f50dc02952a85d1ae80189d50b,0xdaa01a962350b170d2aa446a179d15014c7142f0d5061996285e14d602acc523b854186658a179d14306c5142f515060d8e285ea2a0c172c50b146d5a3588a16352c3aa03548c5d04ad942a85e0e90ac60d523c25163650aa17709466435542c6944ac84ea85d83072968550bb851210d3aa17a8b1c05a1542ee804acb42a85e158ac18a550bd44ad9110aa162b2355183548f581868186a95e17076340d523d58c2c051aa4736a1d2d03548e6143a5a06a91cc1dc1940d523,0x8a2e80b55c50bc2d1016ab8a1780aad8587142f5a2c01465a858b6b8064cc50bb85b007116a1746ba01533142e8b60ce205a85dc2b18d42350bc0695a3446a1781b501632d48ee15402175a85e82d4052e350bc3550085d6a17a0b6014b4d42f0b5402971a85e16a8018eb50b17052ca586a1746ba010d4d42e8b74021c9a858d6e80531350b82dd002ea6a1785a05c5c4d42edd0094b09a85d075c0286b523b06b804656a1770b6018a8d42f0b5400bb1a85e1680a972350b,0xdc2d804cca50b16c0358d94a16f5806b182942f08356cd11285eb4580231b50b16d700c538a1770b5808b9142e8b6063151a85dc2d80171350ba35d003538a1770b8306a8d42f01956e1a22858b6b8062d450ba2d818c626a1746ba006b5142e8d6085d09a85dc2e0c1b1350bb056263426a1770b5809c3142e8b6063285a85dc2d801c9c50ba358118c56a1770b831542d42ec1589aa05a85e032adca0c50bb851032ab8a17ad14045c7142c51740caae285eb4502169c50b,0xdc2d0c32a450bcc5b00a5c4a1770b600666942eea2860bd1285e106adc34250bc18b60a5c4a1634a2b14c6942ee16c00e712858b601716e250bba8a183a34a16ed805c588942f08356e1152858d28ac570a50bb85a186a18a1798b6015c2942c6b00d6365285dd450c3d0a50b76c0358c14a17841ab7282942f062c14c75285eb05019b1a50bd458042eb4a17a8b00a5c6942f0b60063ad285e1ac00c75a50bc2895d3034a178316c1632942f516c02265a858d5d80570a50b,
0xe0ed80151d50bd6c021683aa17741452e06942f0a20c5aae285e0c5961c1a50bb98a2031d4a17ac15806c6942c597400bad285dc2c06c61a50bb850298e34a176e8053186942f0a1cb4c0d285eae8a018e250b1a5ac029caa162c77005d8942ee0e836311285e14314c56350bd6b031684aa1634a1d2f08942f562c00d71285d0ee0c196250bd60a182e54a1770a01ae38942edc1835c11285dc2b14b82250b1a8959ac44a178316c14c6942f516c0214da858d28ac52e250b,0xd75813540c50b19e0ac3438a17ab16008d7142e877062156285eb050c22e550bb98a183728a1770a8306c7142f0d5060b96285e16a0c172c50b1a895a3588a17ac14309c3542ee62860e56285dc2a0c18ec50bb8501171d8a176e0c42d0b142f0b5061ca6285dc2b0ab80c50b1a895a2c58a17aba2c00c6942f516b8014e285dd05ac02e250bb85b030546a17707603620d42e8aa018d6e285d985621a8350baeb8063508a178419570d0d42e872e00cad285eb28a0171a50b,0xeb28a0169c50bd68b0029b8a17a51440d56542ecb007aa0ca85d9850cd41c50b1ac0316ab8a17841956687142f062a82c74a85eb05801c9d50bd455002e3aa1785aa011d6542ee1605630ca85dc2808c71d50bb74019883aa17850e54607542f57450118e285ea2d60429c50b173ac08558a177316805c5142ee16b00b52285d1adc0189c50bd05ac02d58a1633c1585d1142c5ceb022a6285dcc5a0189c50bb85ac02a38a1758d443507142c6ac0c62ae285e82d60354c50b,0xdd450ce42350bbae81d2846a178316c5488d42f062a8298ea85eb0560236350b165d006556a17ac16014e4d42f515402971a85e16a8018eb50bc3550031d6a17850e554c0d42f515c021a9a85ea2b80531350bc2d70032a6a1770b033604d42f0d5c00ca9a85dc280e991350bb5c0353026a17aba2c0146542f516b8044ca85dcc5b0071150bd46ae00d42a1746b740226542eb1ac11d40a858b740158d950bb30ac33508a1775700ce20542f0832ad9a2285d1a580355950b,0xd63582168550b16a805c5b8a1745d7060a8d42ecc2b0e142a85d75c02628550bc20cab708aa177416b0138542ee16c0c350a85dcc5b0031350bd43ae01542a1758d6086a0d42c6aa01ac6ca85d175c186a150bb30ac39502a175d7009aa0542f0832adca0a85d1a58032ab50bd6514045c6a1770b600ca8d42f594502169a85eb4580429b50bd28a202d56a1745d7005a8d42f0832ae1a1a85dcf0a0232b50bc18b60a546a179d1600558d42f5b0066a11a85e62d10156350b,0xea2d70085a50bb85b030cc4a17a875c0298942e8d6e8018d285d63582174250bc2b804a5d4a1745d7060b8942ecc2b0e1a1285d75c02634250bd5d16008b8a177416b0118d42ee62d8016a285d1add0029c50b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf84 : Safe 1 [3968,2144,2072,1104,1030,584,321] :=
  runRoot_sound 1 (pr := [0x14400a20042000010acab0aa451456569548aacab5522802b11456559a11bbcac4515956aa015500aa804660003330001aa805540220000090000046845001548a55229548a55228cc015aaaab330056aaaacacab1a11bc4ac4515956aa015500aa8046600035655aa8055402aa011000004800002aab5558d0026801,0x4044229108a33340ccd229144400a2004440003]) (cr := [0x8b708e1a1350b96e01832a6a17ad02e05c4d42ed046a6311a89db808cca1350b96e01894a6a17ad02e0e14d42edc0472829a85cb7014465350b16e11ca0a6a17682358c18d44edc0280bae285dc2a80175c50bb85a802e38a17700a1159714af6a2c26b0e2898d6e20b81c51306d3707038a2770ab006c7142e8d902298e2958d6e20b11c5131ad3486238a2741d901618d4aed19102b31a91dc0d403a63523b4640874c6a47b0b4ba608d44c6ba826311a898a69a34623513,0xeb40843c6b51316cc1e2256a17a822e3188d44f5184a0ba5a89db00c5982b513d680b070d6a162d983c21ad42f5800a6565a89db804e506350b9681a8d096a262d1a39482d44f5a0460ca5a89cd40cc194b513d409588696a27a810570d2d44ed025ce105a89da0615c30b513d681089596a273503112b2d44f5020b0d65a89da068650cb513b40c2c3196a27858453438d44c5b828cd11a85e16115d063513a2908eac46a462e22560d8d44c5846343b1a89cb701418d350b,0xe16096b04b513a289ae6416a278580dac42d44ed034a6305a898b8495834b513160c6b1296a27a816911c2d44e0a31b5885a89ea0436c0cb5131709889596a262c18d62c2d44f502d22465a898b4813686b51316e0a39416a162d986644ad42ed04696305a89ca0823476b513b701839616a162dc149432d42c5b30c4475a85da08d250cb513b70034b196a1635c21a198d44f0a01cf531a898b84ac1a6351317091834d6a262e1b30698d44e5a40c3435a898b704e1a2350b,0xca0822e95b513b601a96446a276e0302e4ad42f5b0084565a89eb6010874b513d6c0290e16a27ac02521d2d44f580115ca5a89db00d4b80b513d600467296a27ad2046252d44f5a042c585a898b6619d10b50bd481058e96a27690347282d44edc060658da858b70521a1b50bd690207296a262d026ce92d44c5b30d488da85ea08b2c21b513b481339416a276e03032c6d42f5b008352da89eb6004685b51397018894b6a276c031d016d44f5800d652da89e1609690cb513,0x37010d11d6544f0a2d2238ca89d10db846195131709ad10b2a262e1a5a216544ee026a1d2ca89ea05d43859513a26b6060b2a27ab0291638544f560562c30a898ac636b821513d5819912c2a27a814ba238544eb02e76110a89d60615c3615138c89690351a16a279902dc1470d0d42dc235b0084335a89b840b4098e74b5134c816cc33a446a1669168234a630d44e122504117475a89ba45b00d4b303513588b7018172c6a162dc14708ad42c5a04c7335a89da08d2981b513,0xeae0d710e1513d46b6621c2a2635705a198544eea0662b30a89dac0ce5061513d44b0322b2a2785825a436544f0b04b582ca89d144d73219513c2c06d6232a27681a53186544c5c24ac1aca898b06358959513d40b488e32a2745135cc16544f502c7602ca89ea0415ca59513160c6b1632a27a81457216544f0b04b432ca89e160ae8859513b40d2c60b2a262e12306d6544f502d11c2ca8981ad86c619513d4412d0cb2a27a810da1c6544f5101b438ca898b86968319513,0xeac0a44729513d458e86442a2785705a0b8544f0ac594870a89ea20159ae1513d4594321c2a2785705a198544e8b83af030a89da20c1d661513b46783a0c2a2745c2622c6544e8b847418ca898b86b81b195131706689632a2785705a438544f5a206c630a89e16036b819513bae05cb842a276b0333288544f578576110a89ea25943219513aee00895c2a279d105a0b8544f510560d70a89ea20cc1ae1513d4576021c2a2785605b0b8544e8ac6b8870a89dd703660e1513,0xeb00a5bc21513b441a07592a27ab02d11c2544ed1a381d04a898d5c1688c951316c130ad92a27ac0297838544ed60612c64a89da266250c9513c2b82ca192a278581dae02544e8ae07a884a898b608f0ac9513d6015d7012a27688260eb2544ed18661d84a89ea2b943221513c2b12d21c2a2785625ac18544f0ac1b5890a89d744d4e621513158d5912c2a27680660eb8544ddc25d5910a898ac3c68961513c2b829a1c2a27ad1046316544e8b8395910a89da20383ae1513,
0xeac0b48919513d458e50c12a277580380d6544eea207602ca89dd44058b19513b600f58432a276883422b6544edc03b818ca89bb80c35319513d458e50432a2785704b416544f0b039690ca89e15c06d119513c280e5a632a27ab020b0d6544c5c03961aca89eac0a2c319513143d691232a27ad1046316544f0b058e90ca89e15c14d11951316c13505b2a27ac029ae06544ed186a198ca89dac0d44319513b44ce88432a2785704b432544c6ae0ae884a898b60998ac9513,0x34886dc230d44edd00846a5a89db30188b0b513b740311616a27740253582d44ee80182ba5a89d02e38570b513d5814b1618a262ac296ce1148ed383c6b82289d630a5d304513a43a68ce08a2661185704b486544ec235a208d8c4a89e84616072d6415132c8c2b82b3442a276102d8267416544f12358052eb80a899c45a20d08759513948b461ab0cc2a26711ab02d2238544e643516394320a89e16072d60951316c133a192a27ac0297588544ed10684374a89da30d58709513,0x8d6055d22350bc2b0a5a438a162c03565d8942c5805c6b71285db00d5962250b1431753234a1785183b5c2942f0ac296b06285eb6015870a50b16017171d4a176c0356e02942f50c5163852858b60d5981a50bd6c0202eb4a162d02666c6942f5b00a0b8d2858b8054b95c50bb601a97034a162863531ca942c6b8096c652858d6055d80b50b1ac02bae14a162e0156e53142f580515c652858a18b8c72a50b1511719586a47ac02c22b2d44edc443a561a89d980b0d2c3513,0xeac082c359513d439688432a276b0343286544ed6061618ca898d5c0ab30550bc2c614a58aa17690e61591144f522c74322289e15c14d0cc513d688231896a2745c1cac83144ed101c1d66289eac0a4470d513d458e86418a27750c38313144c5b84ae105a89e16314d10b513d60141719aa2768730ac83144ed0c1c2585a898d7012d31a50b1ac0aba606a1785183b4b8942f0ac296962285eb601582e250b1700ab2e58a162c02e35c6942ed806acb812858a18ba98e250b,0x8b30b8d0e1513d6614bac42a27ab02d2246544f50f5a4310a898d5c0abb0150b1ac0157632a162e802adca542f522577322289da468e0741513bac0190e98a279d801c1d3144eea042c566289db00c5ba0c513b601856598a27ac018acd3144f512ba1906289dd430e41895131ab12bb082a27858c3b488544f0b189690ca89d158730a61513b461a510b2a27ac02d05c6544e51aba0b80a89eb00b1d641513770168ccc2a27ad6042256544e6ac0c44aca89eb40708b19513,0x375580720ad42f5aa011835a85eb5402b06350b1740156656a17aa805a0c6d42e523574181a89dba00ab30350b15062ea5c8a17a91639410d44f0b1852d60a85eb600ab11950b948d5d0e02a276e802adc0542f521cb7421a89e15c12d219513d688236312a278581cb590544f0ae0acd10a898b6099d059513d6014bae02a276883421d6544ed186ac330a89eac0b488e1513d458e50c82a2785819b588544f0b052c570a89eb00a5d621513]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf85 : Safe 1 [3968,2144,2072,1104,1030,584,304] :=
  runRoot_sound 1 (pr := [0x800400060020003110001888000c40400064200030210001a29144400a2004200001100000888000ccc026601]) (cr := [0x8d6e0d170290b60da0ea1a52462b54666c0a42c0d70699b1485b170a5505a9231adc1a2c4521635a1521b8a42c56a8d8d0d48581adcd380a90b02e74aa0b5246067465632a42c6b4215c65485e06ba2868a92315aa33305521606b826656a42c0d6e4cc0d485b1ae08564a923a2ea110f3521635b822e06a42d8368d43454918ad60ce82a90bcaaa35c58721795570b8b0e42f1b560a961c91e355c152c3923435cadc447216ae195b888e42ee216ba909c91ea42d75213923,0x1b816154c1b246052eac991a48ee15d2102e4898d4d6323039130e9a5519892274874e42c0e44c262ea5163491e42e62831a90bda8ac10e15227aa6302e50a42c3a5518d61491d175c1031a90b035c1a665521606b734cc0a42d8d7028565491d15d19111a90b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf86 : Safe 1 [3968,2144,2072,1104,1030,584,296] :=
  runRoot_sound 1 (pr := [0x4044229108a33340ccd229142000011000008800004446603223301911980c0008cc060004660300023301aaaad5556555595956acab2b114aaab5555aaaad5556ac4510000048000024000012000008cc026601]) (cr := [0x1988135a558182e278914886e54311c4e3206942d6c213858c6d98221c713135a558032e274886e54071c4f6a458052a389e546d0035470b570d452c28e16aeb00a5851c2c2b04d690b3858b88d453147135750296228e1615825a4659c2f6a40b6029391d50606e11172b58514d0e22e477095521851c2c5984ba9093858b88175312723b84aa860a8e162cc25c4549c2c0d6e8a90a385817581539470ba26b82062ae1635ba045851c2c6b42a0b8a385d18e161095723,0x1035d0286b4e1635ba046069c2c6b42a0c8d3858955c2521a70bc25d020e94e1785528a1c29c2f0955143853858974a2b40a70b12e1606a94e1784b28a1a29c2c4aae12b053858b868a960c713c0da150e18e2785a22a1931c4f6144443a6389e16888174c713b851110e98e2745a3421a39c8c0d6e8a305385816e215662723026b82ae14e1635a10d1c29c2e0a70b43453918955c2162a70b8c802cd715282e27191859b02a0a5c4f323612d05510b899a40c6d9822c4713,0xd4151ab80c70bb858420e98e277010d41d31c4f6a2c20465389e42e9402e270bd562042e84e4626aac14b09c2c0d6c2a306b89ea2095064d713d4086a0e1ae277015111c35c4e886ea2305389ea8036868c723b8086c0e94e2770b6011929c4c6b6102b31389dc2dc0170a713586a21ac14e463510da5889c4c4bac14b0538981add142c270b82e06aa194e4746b7040b89c2c0d740a175385d12dc102e270b1add023184e178520db0349c8c4aae12961385c17035505a723,0xea04355119713d8086a82b2e277010d42565c4ee02aa448cb89d10dca8819713b8086a82b2e262e8252ab05c4f614585070b89dc342a0741713b85a3181a2e4606aa9a9831c8f2a01b4346391ec0435074c7131aab506418e478435615831c4f5401b4346391dc0435074c713ca8a809592e46151a9aa305c8ed806a8170b89db80d502e1713140d2aa5c2e27a01a546b05c4c5834aa960b89ca321452d1723da852d4c18e1770b4841c31c4e8ca1143463958bae21380c713,0x102e3515286e476e042aa02dc8f6128a5111b8989adc4230371310da55c206e274886e54311c4c2d4236c21b91d5ae5058c170bc25528a1a2e1634aa515305c2d5aa01ac60b85846ad458c1723035b0ab182e27a882554325c4f5021aa870b89ea203550e1713d8086a81d2e277010d423a5c4f5401b6068b91dc043540e9713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf87 : Safe 1 [3968,2144,2072,1104,1030,584,292] :=
  runRoot_sound 1 (pr := [0x55556555595956acab2200000ab1144000012000009000004800002400001055558d08d5655229200bc5548a55228acab0aaab5555aaaaccc8d5aac451000004800002400001200000900000401548a0802ef55229548aaaab55228aaab5555aaaacacab1991bc5588a2000009000004800002400001200000aaac6845,0x1001108a44229108a44228666999a08800004440000222000011100000a2914200001100000880000440000220000115956055229548a2a914aaab5555aaaad55565555aaaad5556aaab56228800002400001200000900000480000215956555589005e2acab2a915548a5522aa914aaab]) (cr := [0xda18d5462150ba86a23a842e1742156ce085c2e816ad1850b85dd85810ae150ba358186ac2a177078542b8542e8ba075a10a85d170b034e150b742c357042a1745d037428542e8d98b1a10a858c2bae282950b1ac0ab5052e1770aa072845c2f581315e10a858d70b0b8117131a55707022e16358254c1a5c4f5c0273434b898d70b1c051713c23b0560a362630aec5606542c6b056ac08b85da08d538199131ae10a7052e2634aa8ae06542e81a82a570b89d12d0560e1713,0xc035c0a959713a86b04a832e1605cad50465c2e81ac054acb89d1ad60a8199131ac12aac12e2635c044e525c4c5c068a3a4b89db8041cb097131ae1627012e278476055826c4c6b8089d84b898b80d13b09713b70083b212e2635c2c4c425c4f0b04aa864b89e160ad5109713b40d2a8c12e262e11611d25c4f502aa2384b89d1469538097130edd02ac13227681a550325c4c5c22c2564b89ea055448c97130edd02a19322742146aa385c2e8a33aa070a85d0851ab8a170b,0x383b04ac146c4c5b0558b10b89eb4808396171316819674c2e262e02a85d85c4ed2064e510b898b70aa3221713a33a11b03322699030aeb8ac0542f3206b02ad580b859840d7111a0e9913308b411a34e83226f1150d608ea05c2da21d8161ab80a85ba40d70b0a7017137481a55704e02e16358156a885c2ed0468d314c89d435823a1170b760586ac42a1634aae09885c2c615d71510a858d7111a159913b411a3543322750d608d0a5c2dd8161ac0ca858d70b0a621713,0x8d48aab821713bb3a11ac432262d1a295825c4f5a0441ca4b89eb40a833217131409568e92e276813272825c4c5a2559c04b89e0ec0a5609b13950bb2a192e47aa14095325c8ed02652864b89dc2854c0e1713150d54a192e4628ab4a1325c8c5a468ab10b898b601933617131681a2ccc2e276c010c5e85c4c5b84b1908b89e11d80d611b1316e191a2332262d63214c6644c6a45ae088b89dd9d06b111913168d1560c2e262d0327a985c4ed0107ae30b898b44b9c051713,0x8b80954749713b481327442e276e0102ec85c4c5b84aa304b89eaa8cac219723950a30c8b2e47aa235b3065c8ed204ca50cb89dd050a98197131560ac3432e462e19584265c8f5a03501aca91ca30b5845952314656c05b2a47680f28686644ed18540b8ca91eb40ae0299523d407610ab2a462d234518a5c4c5b00c9994b898b80954749713b700839612e262dc254e025c4f08ec0ab04d898d48aa56217131a8154acc2e2635c022e585c4f518554b10b89ea40aac621713,0x232a2973045c8c5b9622308b918d409538697131660a874c2e262dc23b0145c4c696c15828b89d025ad4c1170ba2b12a9832a176c02e4e06542c65416a614b91e15a16c62150ba481691a29582e26c91ad20441ca5c4dc205a04cb3a4b89ba46b6015066171399017012a85d2e26c91690264e505c4dd205b84aa320b89e84611d811ac1b131691a29432e262d026599a5c4c5c04aa1acb89da40993829713b700817252e278476046866c4f5a40883b0b89eb60150709713,0xca2bc1095950bd68500b1b2a1728586b186542e8b9c1620ca85d170ac451950b970640b132a562ed287106542c3176213b0c8981aab530e190bb88ac3a842a4628b9909d8644c5bac21310b89eb408d0b097139ae01a1292e272e01611d25c4edc046a504b898b708d58097131a5b02ac12e27ad02342525c4e6a06684a4b89ea0442c749713b40d1a9412e2768190b1c25c4c6a2c6ac04b89876e815609913c04b634c52a1745634a988542f50d41660ca85dd42623a1190b,0x2a118096c6ab0542d5228ac695460a85aa46b6015a0e150b888943586b182a16a916c03569c0542ce22e22b0e540a91a640ca8a5a98172335016e5885182e4745634aa06542e50d61ac0ca85db00d5a62150bb88ac39422a462dcb10a065c8f012d8d50ca85eb6015a11950b943586ac42a176c0356a06542ee22b0e214a918ca8a5a831723d551a55032e162d1a54c46542f55409444cb85db8055381990bb88a1ca832a462ac2156065cae523202c4cb95eb85610b1950b,
0xc170cd520c71394615aa418e27ac010acd31c4f58056a9063898d1d81520bb13969586419ae4770a8284335c8e886e0a8663898b4ac140cd723168d1a9412e27a812b42525c4f502215ca4b89da04b93809713b40c857212e2746b0352825c4f0b62a2064b89da068540cd713b46214c19ae27a8c8111335c8f0b13141762858d5a94032b50b9435463056a16ec0a8c58b142f0ad41a10ea85e1621452dc50b1ab540a646a17a8223560a5c4ed205c9c10b89e15a19c22550b,0xdb00d5a60c50bab0ac39415217856a8ca02e42c5b868a106b898b4099664d7139701aa0698e27690264e035c4edc0205c86b89e11d811a0bb13a289aacc12e27a816356025c4f502215ca4b898b0635314c713d40a857212e262db3051825c4c6b02ad506385da08d1a60d913a86b047414e16ec0b0d583142c6953a2b062858b60d530cc50bc25d426198a174435614331c4f5a7210266b91e1741540cb50bb42835419721746a541432d48f508530565a91cd40ad0a4c713,0x22d1a354831c4c6a0468cc6b898b8454874c713d40a818e1ae2635163a6029c4e8b60d19053898b6054629c70bc2c428a636a17450d518a8e42c6ad502972285da08d518c4713b481727088e27821ab70d0a42f0ad0ce1a2285e446162628a5c50bc881ab52814c6a17991a822c6ac05c4e22250d517181a85ba45a40972701713688760545c588a16d11856a0ce11542f50458d510b89ca1aa2e22350bb4812e4c42e26ec0a8b887142e8ac695405a85ca1ac3580b50b,0x8a2ac65099723d6c0850538e17ad09c00d7142eea1a14151c85eb4281836350bb435063286a176c098c5d1142f0432ae1a1c85e15a83434350b1691a2ac18e262d8064cd31c4c5a068b326389db0043178c71316e12c6414e27847603582ac4f0b052a866389e160ad504c713c28b1aa418e262e11560d31c4c5832343a6389e14436b80a71316d9846414e278598540b31c4f0b05c8326389e148b9560c7131660a90e98e2635825ac829c4c59ac14b053898d4095684d713,0xca30a58559523d68c2210b2e263582b52e05c4e0a46aab80b89e161155621713d4112ab182e27ac02b54c05c4c6b04aab20b898b358152c17139695865432e47aa06812a65c8ee15050d0cb91d18d61581991316e2c4a132a462d2b052865c8e5a06a8684b898b468d4a41713d6811a0652e273503340ca5c4f502568434b89da04b938417131a8b1aa602e2745b0651905c4e542e3950cb91ea85044a99723c2d8a88432e27681a152865c4ed1885350cb898a86a54a19723,0x8b06353129713c2886aae02e262db3051905c4e0a31aab10b89ea043558197131708b112b2e262c18d4c585c4f502aa448cb898d6c214a1971318575c5602a16358156ac05c2c6b888d074c89da08d1a741913a86b047502e16ec0b0d5c0542c6b8585380b898d2ab8270170b16c1aa7032a172a045a3265c8e8d6a09c0cc85d18d4c5819913d6822c0d32a47ad39082a65c8f5c14b5c0ca85cb80a50ad9523c2e82a8c32a17a8543aa06642e8d4a82b0ca91cb80a58a99523,0xbb02a2e30350bc10cab708b2178096c6ab0542e8ac695460a85eb6015a0e150b943586b182a176c03569c0542ee22b0e540a918ca8a5a98172316e5885182e462d23452b05c4f5a4088394b898b40996749713d6c02a0cc2e262e02550ba5c4ed204c9ca0b898b70954641713c23b023583627ad20441d85c4c6b8088bb0b89ea40950761713b481a27442e27690160ec85c4c6a458ab10b89e160955219713c2c12aac12e274513559905c4f0b01aab10b89da069518c1713,0xe162628a5c50b1ab52814c6a1768234a8c0dc4e50d517181a85da40972701713760545c588a17856a0ce11542f5b021442d385dd4342866290bcec08514c6a1768234a8b11c4e50d517162285da40972644713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf88 : Safe 1 [3968,2144,2072,1104,1030,584,289] :=
  runRoot_sound 1 (pr := [0x20221148845080000440000220000110000088000042b2ac2a9145522ab2ad548a2000009000004800002400001200000900000480000200555580cd08a40000120000090000048000024000012000009000005556]) (cr := [0xda1c433a09913b430b09612e263582ca586544f0aec12b04a898d600d18e9b13b43886a193226ec010d3326c4c6b03b2864a89c1a8768859513c2c0ea223362746b103586644c0b4ad608cb89e1ab969819513a20d282eb2a2746d1030565c4c0b721642cb89c173169119513a34b580cc2a2746958c0b8544ee150a1970a91dd6062b221513d585414c436477095821d8544e896b19910a89d1a5606661513bac02b21c2a27ab08158386c8ee12b01d30a89d12d61e061513,0x3591750c38862644f5205b84ad420b89b24616314aa21713388d601502e33627711687321590644d922d0c1584b0b899a40b60d5c2c1513cc8a1eb039482a262dc256a025c4f580540b70d89da1cc85609913b430561252e2743d607282544c6b007542cd898d600ea319b13d6015031b3627687321486644dd805431ccd898b60d5c219513c2c6294252e27ac02a0e326c4ed0e641d04c89da18c84b0971316c1ab8c12a2743d60708a544c5b84aa10cb89e163155109713,0xcb90148a99723945c811532e4785705283a644ed10641d64c89eac0a84709b13b468d074132278582c7582544c59ab81914a89d13542c0c9713b44c84a192e272e40515325c8e517202a64b91e15c1550c9913a2e0ea6443227688160eb2644f515aa1910c89e160ae560951319db04ac12a262e7601a32544ed610ca864c91dd581610e1513d43b009592a262cb58d032544f0ac52a870c89e158ad5061913b402b075c322743ad61488644eea2666b10a898d6b22b821513,0x1d48a2e0e54c832270916880ac1d6644ce23560544470d89cc86a2c6a8641913308c2c1633582a27a102cd5c1590544e8b8395304c89da202b06e9913d581511233627a8b1aa182644c59ab82b04a89dd440ca159913ba881d40b32276880ac2b6644f5103429acc89ea2c6a8219913c2c1633432a27ae62c0216544c5cecc018ca89ecc2a25219523b98a058632a2775700b086544f50ec204aca898b2d784219513d70a2210b2e262e625a0c6544e89aa22c0cb89da26544219713,0x1b468d10c5322633b611286544c6ae055a80d85dd2b043b01513ab5700750321634d53a1c0542c51ad5140cb85eb02a2a81970ba26a50b032e2768d0a12865c4e5c80a454cb91ea2d408699923ba861c43132262dc256a105c4f0b18a5510b89eb00a81719b13b43990ac832276860ac2585c4c5b06ae160a89d0f581ca4151396b18112b2a2783b6210866c4eaac11aa0cc91dcc523581951316e0e1b032a27ac01d2256544e1230ae0a550cc89d846b4411a189713,0x75ae04282d485dd6068506270bb606a0c684e1754b0318a15c2ed702631a1485d4eb80628590bc14195708ae1745cc29530642ead6062540b85dcec204ac151315dcb11182a47857052a86644f5a208d0c4b89d17072a641913b440560eb3227ab02a22386c4f516354320c89e160b19ac1513166ae0ac82a2785819a9886c4edc0444374c89eac0a88919b13]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf89 : Safe 1 [3968,2144,2072,1104,1030,584,276] :=
  runRoot_sound 1 (pr := [0x1000301669108a0688454422840000220000110000088000044000022000011000008800004cc8a2b2ac4602ad0301558199914800002400001200000900000480000240000120000090000046645]) (cr := [0x2f1183b62a210cc4f122aac11a541991e245b8070a943313648b58c429a866268902ac1d2a50cc8d920562ac6509991eb426088ab323c1db1510166279074e8284cc8edc0385415989dac6214c2b313d58c8111566472ac2b390acc8f54c504455991e0ed8a8223313aab04688566476e01c2a88cc4ee6290a6159898ab074a82b32395615e5416647aa62812a2cc8f5a1302545991d5581a540b323b700e294166276b1829a82cc4c5583aa5059918ac55a508b323,0x1a064c5a8b86477216860b50c8e819316b2a191d1ad81a644313a15c282d386477581855910c4f561514a62191dd90608754323a334c6548864740c98a8bb0c8eb58502b46191d1aa603a8c323a33b02ac1862775802ac870c4f5610a560e191dd90603a8c323a334c2d418647768284c530c4e8d03b502e189d1a315035c313ba8c1a06b86277414642970c4e89ab09d221898d60ad52c43131a5ac2ac886268912ac2b3950cc8d92354c5044a9991e246b42608953323,0xe163153a21313a2c622d4326274561c43584c4ed186884ac989eb00b156433131ac162a5866278576052b04c4f3b00a858c989e760110d59313d600ea12b26272875616064c4f5803aac0c989bb005859593131ac0ea943262706a1da842cc4f0b03aa911989e16095521b313a28d2a05c662744581b130ccac64b0b4871991e1ab955303313a20d2a05d6627060f540d8cc4e8d90b6205991d1b44c182b3130b6628362664605b931642cc4e0b98aa911989d1734c640c323,0x2356256ac04c4e8ac3990b0989da30d2a119313d6015505b862728d5aa0b10c4f58058d560989bb80aa8ce1313a1eb03528262775803c842cc4eeb00750319898d6019a86b313d600e94256627ac02aa0c6cc4e51ab54181989db00d5a303313d600d094d66262d8356a10cc4f0b1875510989e16312aa19313a2b0e642c2627ac02aa1c64c4e51ab54380989db00d1a7413137701550f426262d8356a304c4e87ac0d4229898d589558c1313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf90 : Safe 1 [3968,2144,2072,1104,1030,584,273] :=
  runRoot_sound 1 (pr := [0x80800004400002200001100000880000440000220000100c055aacab100000480000240000120000090000048000024000012000009000004800002]) (cr := [0x3a1128c853434cc8f5236a04a5461989bc46b02a1d50330b788a26a531606626f1168d0a6250cc4dc225c80a58a9991ea46a2d40c0d3323946429a136647b50252a06cc4f58150ea11985d135298a23313b468531056627a8b503026cc8c51ad51311985eb8510a0e3313da81294c46627ac0a87604cc2e89a94c415989da34298a233139720296156647ae1444232cc4e5190b4345991cd40d5460b313a26a98b01662768d131282cc4e5c80ac545991ea2d42068b323,0x1d6884568466276c0468d50cc4ea63582342985dd2b042705313b5c0b0ce0461756ae019a10c2c6af0b0a62189d1850e1563313ba56085606626150eea848cc2e8d2d60a81989e15c12aa193131ab82b54426272dc356b404c4e5c05cd3809898b30ab5119313d5815511c2627a87aaa1c04c4f0b058d560989872dd02ac131396e1ab58426272b0356b084c4c59855a870989eac0aa8919313d43d550c426261cb740a864c4dd2051ad51381985ea46b8510a11b313,0x8c1575c54430b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf91 : Safe 1 [3968,2144,2072,1104,1030,584,268] :=
  runRoot_sound 1 (pr := [0x10220000108000044000022000011000008800004400002200001100000880000440000220000113235595556200000900000480000240000120000090000048000024000012000009000004800002]) (cr := [0x22d8265416cc4f58052ab81989dc2d41066332397202b22a6647a8b507014cc8f1230b0335562189e246160a5a15c313c48d6014b55886265902cc2ac6870c4f12359852d5621899c46ac0aa9123313388d43d55218862789033b610a50cc4e5b932320e991eb4264089d323b58584283a647469590a870c4ed63008c8e989dd5e011a1c3131754c8503a6462dc214c474c4f51282a86e189eb00a5561c313a15c0d0e346474695322870c4ed1326440e989ea2845c09d323,0x8b6099aa19313d6014b55886276883284374c4ed186ad070989eac0aa9123313d458d4a1826262cd5c0ab04c4eeb0071035989dd440ea80b313ba880b42c66276c01eaa10cc4ed106508ad989db80772063313770190d4c6627a8b1a9410cc4f0b058d1a1989cb464c0c8b323d724e8b086647aa6290254cc8f5d5322cc1991ecc2a14a43323a35ae0508662743d421618cc4eeae00ac219898b957842133231754c85286647ae1444c42cc4c5cc4b5031989ea8506c0d3323,0xe16072aac1313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf92 : Safe 1 [3968,2144,2072,1104,1030,584,265] :=
  runRoot_sound 1 (pr := [0x420000110000088000044000022000011000008800004400002200001]) (cr := [0x1a0696a6a06617ad500ad08cc2ed81ac3461185d5ac0c688330bb740156a066177222b0e214c8ed79101ca11918c9d14b506323]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf93 : Safe 1 [3968,2144,2072,1104,1030,584,261] :=
  runRoot_sound 1 (pr := [0x8400002200001100000880000440000220000110000088000044000022000011000008800004400002200001]) (cr := [0x6d8087aa80b89db03503c4550baa581878856176c206ad111c4ed70262622a85d4eb804c42b0b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf94 : Safe 1 [3968,2144,2072,1104,1030,548] :=
  runRoot_sound 1 (pr := [0x130000980004c00026000130000a2a25151260003452288000240001200009000048000240001111a2c88d1200200032234490000c800064000332345991a24646893000198000cc00066468930000980004c0002600013000098000515126000330001888d1240001200009000048000240001200008400064645,0x980004c000260001300009800051512159123000198000cc000620000011000000980004c00026000130000980004c0002888910000c80006400031591255448c0006600033000188000004c00026000130000980004c0002600014444a2224c000688890ac892aa24600033000198000d5512aa8940001aaa2460001,0x122344911a24800024000120000900004800024000108000004400000220000013000198000cc000620000011000000980004c00026000130000980004c0002080000044000002600033000198000c4000002200000130000980004c0002600013000098000408000004c0006600033000188000004400000260001,0x100040002446cd10000c8000640003230001918000cc00066000310000480002400012000090000480002446ab110000911aac800066845080004400022000110000880004400024468932344991a2cc8d12600033000198000cc8d126468930000980004c000260001300009800044468b2234490000c8000640003,0x90000c8000620000110000090000480002400012000090000480002446ad022000311000190000c800064000310000088000048000240001200009000048000240001223558400062000310001822367888d9a2000190000c80006200001200009000048000240001200009000044800062400032000190000c0020001,0x8800004400002400032000190000c400002200001200009000048000240001200009000041000008800004400002400032000190000c400002200001200009000048000240001200009000040800004400002400032000190000c400002200001200009000048000240001200009000040020003088000c40000240003,0x4400002200001]) (cr := [0x22c9563406a32e0d74aac0d945d12c150d1b28bd44a42ac191a606965a426e22c0ba57a0511658b2c588a1b88bc259a54c5651785b25c9888b2c0d2b94855c4581a59590aa8cb1a6b110c551962c95a340ca32d5220b44d5111b45ac461689022ec68b50882d9064686d173113097521a11a2de230b03161a9c45ba851858b421370b688aeccb02e89117a90348aac5811d2f0b44813a6345c16c832a0b68b1ac7a1085711785818b2a2e22e8c2c5a045b858d22ab300c74b,0x3851a2ac390a2c6d25a420dc45c1a51a909b88b02e8ab814c5962cba22286e22d423096695561945aa8616c9728c22cbd08944d4855885a79900695cb484e22f3200d2cae909465dc40d358a90c28cbcc8164ad6340519744ba0a8468b2e51352150e169e12e82889a2cb1a6b1520351973682a16068b2e0b44990ad945ca26a4262c2d3c2416e1136517341721606ca2c592b58815465c168910d5a2cba359329434597ad8014687234c0b33ba05194581a596909a8cb,0x2a1184ae0b9314a2ee228d2cd434e145aa40d6395118388b748834ac6a42711799006962ac85632d620699d8a862145e640b22ad1a068cbc25d10aa3a59786965a1b50a2c6b1ca8819c45e0e6885a9c34b1a6762a038517748855a870b2f0b4481aae145d1a59a84dc28bcec128283b117838289aa70a2ee82b8b50e1458b22ad102e8cbc2d1204eb851705b20ca86ca2c6b1cc4215c45e16062caa328b034b15213b1962c8aa3407a32e0d747540e945e12c62ad1d28b,0x3311841ad11a74a2f123512c21560c69bc40da4b5908388b748834a35642711799005d157a050b2d62059744c8a1c45d12cc2a11b28bc20d688daa517a89610a86634c6d25ac809c45e124428a9b34b165d13205711706ba3aa88ca2e0d7415571945e106b444dd28bd44b084c531a63692a670ae22f0b03b0455945eb04a8462b28b835d1ab05651744b3041caca2f09640a8759458ba58556318d31b495908571160595ed028ca2c0ba2ba04e165a84612cd1d4c528b,0x75b0085a14c69e76094521388b9a0af214465173688542870b2d6230b4481475945a84416c83274328b548c2d1255186517991ad80428d0e34dd206b1ccc842c45d6401656f681428bcc8034b15a4271979902c8aac680e32e8974c1095945eb6010a22b8d31ac733202b11785b22022acb2f5b1042315985e16890295b28bc2d1255036517ad8042a82e34f3b0414a0ec45d120a3689b28b164556205719699106ba3aac0ca2d522896615071945a84612c82aa1b28b,0x1164ad1d408996a9144ae615085a2d622082dc856cc45e64696014b4458d35881ac72aa408d17a9146ce214445c2d620695d8a102b45ac857a215034470bd48a25d10a84659731184175a2368a2f3235b0085a22c69ac40d6395520388bd48c25d10a226596b1034aec5080ea2d6426d10a8581965ac4616890352b28b548c2d1256a0651731184175a226ca2f3235b0085aa0c69bc4676094528388b948c2415dc226516b113415e42c0ca2f32059156b102c65e105d688d328b,0xd1845ac21d88bd6c00b52831a78482dc214da2ebb3416141e45cd05c8530368b164ad6300a99784b34aab05a2f0b64b9460a65ea21a42ac48d3034ae5a428d16069657485132c69ac548622658b256b1a044cba359028456d1706ba554c0da2e8960a81d1b45d17616109c88bd44a4295831a606965a604da2c0ba57a10a265dd66159c8388b02dd25443991604b26a887562f096695162b45e16c9722c44cb034ae5302ad16069656605532ebb3414b426458d3588c0c54cb,0xdd0571634388b16455a380b19784b3475306a2f095c17260d45d1a59a869988b1ac72a2308d1706958d4851a2c0d2c5590a5658d33b150c188b16455a340d19706a22a888eb2f0b4481175c45c16c83234368b984ba90d0711785818b0d51a2c0d2c54c09d65d76658174488b164551d40719746b23088ae22e0d7475181d45e12c62a3a3a8bc28d152c391163592a3060da2e0d28d4c09b45e144559c148cbbacd053906d1634b623430e22e0d7481035b45c16893206b68b,
0xea258429432d31ac9553006d1784910a294dd2eeb34159c13458d2d8a1a0368ba25d1840d8d1706ba3aa911a2e0d741552e345c102d6521ea8bc20d688537517a89610a314b4f512c8c842b45e16076085568bbacd05650cd17ac12a10b15a2e0774c2a31d45e12e885463acbc34b2d05b511730973a430a22f073442d29ca5d7669852c288b1a576234071177488558d0e32e8d748c235c45e16890346b88ba34b35053711730973a420e22f070513529c45d76698528388b,0xd76698584268b9a0af21488d17368854290e32e897442a11965e105d688da28bd6c021688b1a6358e55480e22f0974428899658d2bb14203a8b9b442a160659785a240d4aca2f0b4495a81945e105d6889b28bd6c0216a831a79d82514a0e22f090577089945cd05790b0328b16455ac40b19785a240a1ada2f0b4495421b45c1065ae21d88bd6c0215282da7309758420da2e89051b429b45d76658434388b164556300ad9744b30a818da2e09b51290d545e106b442daa8b,0x1820d4698b551784175a2169a2f5b0085a82969cc25cec20268b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf95 : Safe 1 [3968,2144,2072,1104,580,290] :=
  runRoot_sound 1 (pr := [0x44000240011151222a248a89016680b3402cd01669151202cd016680111240001200009800c80002400013000800a22d151223001891800d15128a8900222480002400013001900004800026001045448051168a8945448cc00602cd11800d15128a89446692000c40001200009800c8000240001300084800624003,0x8008800602ab015588800602ab015588800602ab0155801156008ab11000091800c8c00610000880004800620001]) (cr := [0xd826731a83353d0506b560662730d4ca1a0634f5704a058c9498b1e940b19293d4384475032a7ac128c1aa4b4e5a260c4ac949d826b286812d3b4413372825277090532b05a4c4d7495840969ccc5a25059893983b44a0b3127a882594b05a4ed103b064c989dc250e0a99313ba611c75026a77082552b04b4c5d630e1a0c49eae094031d293d603051616d276cc20a1c28b4f58250c332949da24634a43293b04d610d0a5a7a0a0d75c08c4e5060d6c21b498b8cb2b0428d3,0xeb04a188e9293d6094312b252774c2c30d0da4ec135948611698d0cac58c1a93986a6505851a7ac060a1d31a4ed98414266169ca3462e84329396898314b852774c2c30b15a4ec13594841969e82835aac43131a1958b08752728a5cc1d0624f580c01d86b49eb0580570b293d60940acc65262eb3005d8ca4f58250252d949dd30b21ac16939061ad2e06527a0b05a6305a4edcc4c0435949db3082850b2d3d6094314c65262c700ba1aca4f58250c435949dd30b0cac1693,0xe828d5950331398694ca1065a62cd4c02c2da4f581c20572949eac49408e9293174a0695b252766a0471a04d4ecc2198d41ba9e828d5a8c13139869650d025a76e82101caca4c59ac0c584b49eb04228ae3293166805d196527ac128223aca4ee98586561949d826731a81753d05129760652798a74a1a10c4f5626a220c989cb80b286a12d3c20b5c9582527a89ab10264c4e5174943409698d669446812d31a514c51835a730b64a1a04b4f58250c570949ca2c6358c1293,0xeb03b28281713af40358502e275c828b0e05a4ee103954a09698bac8c3941293b04ba20e825a773104b6025a4f476cd0520b49e1448ed841693d2e15cb082d27608ed83105a4c6b2c62520b49ed05ae58416931a5958b082d275892cc2905a4c58f423581949eb03845163293165700d6165262ece11458ca4e5108a358d949d9a81198c2353b3085cc684ea730d2994308b4c58f4235621498b3530314c693165700d598527288451ab70a4ecd408cc419a9d9842e6285753,0xea289188e9293d45904ad025a7a8b2062564a4f590512b40969d97010c343693b308662286d2626744c8b0654f511c16560949eb0182874b893b6610509931a728d18ba105a4e5a260c52cc49dd708cc344693ac4c662288d2720c3574b0624c686562c22b49eac1b05684313d9d1253602d2783825d6025a4ec10d63580b49e905159b01693d64aceb002d2634959d2805a4c573086d80b49e825a19b016938e894e1602d277072d11064c4edc208c14cd89dc25a1c099313,0xdd30b0c3426d3b04d6521845a63432b16306a4f314e941614898b199468c1a93945318d602d262e3250c466a4c532863470d49dd60159842713b308ccc40ad263436562c05a4f4129d2861169eb2910074b893d60a6015971262e3250216ea4e51281716cc49dd6015c281713b308e62282d27a0a356a105c4f415c16960c49e8253286862d3163d08d5831276cc0c1422e34c595c03564c49ca21146ad9893bac02b3102e277410d94a0f34f4146aca80b89e8253a50832d3,0x1d63060161ad276c1a101d8ca4ed634206b1949ca60c1e943293b2e00b8e885277410ca7215b4c4d7035462169e80db286842d315c3a01a56527a872085a14d4e5d440c1ae149cba0a296842d3b1e021850aea77412ca420cb4f4146ad16218988f59452c42939438701a5652728730c650ca4f5125c0195949cb44c1831d293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf96 : Safe 1 [3968,2144,2072,1104,548,290] :=
  runRoot_sound 1 (pr := [0x100100084400300080048800620019000c800606ab045581aacc00660031000480024001200090004800206891100081a2480064003]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf97 : Safe 1 [3968,2144,2072,1092,1042,548] :=
  runRoot_sound 1 (pr := [0x28cd522900280120000a1150028014559198051566ab4228c02601100009914c02601000022aa2548a6460354498080d48aa8932200a80540260001522a805402444a11488c0688920101a11511244401400a00480002845400a0044464722222a11488c0688920101a11488802889400a00480002845400a00420203,0x110000090080d08a200001100000a00500240001422a005002845088091c40008a845110101880000480406845100000880000500280120000a11500280123422800008a20203322884552289148a10002290080d08a200001400a00480002845400a00508a46601455a114211548a2452289108a20101a11548aacd,0x800011400008a645080011508a200001]) (cr := [0x11358c5660a99584958acc053a85b26019b1a650b26a01b194daba4028a63699580b1cb0b053a98970b610ca716b00b2c6414dad2812bb0829b584b28ae1053686c24d0d0ca7561609650594dab060eca0b29c42e12c75911329dc258282e2653b04d450cc4ca9581abc4489952d1062cd11369dc25803362654a0cd40a5c4da744a28c5c8995609710cd11368a23070d435819716446b440997052e254813594b58085b5a9165c0475c08b296230b642d40296d264076cd014252da,0xea2422ba234ca960d8566069956c830b8c0d32b5123a28662650ae4d43c444ca97400da1989b426b1d1591132b092b22b222750b26a4035c4da960ba8788899574803a2971329dd051288ca6561646357014ca1358e8ae029954497111d0536b510530474a6d6b051a09594ca760b308e8299574803a2c6532a5d0562870a650b64783b014ca97400da2169b4f4d60363053ab5126603b0a650b26183b194caa24d5816329952e980a198d32a5d00b4385a654ba01687094da,0xb946d600ab2cad1dd644087594f4d6206c0cba9c175150919654629d60503aca7441859616995a892866831369d13616421a6568eeb20a434ca76038592869942c985ac87132ab80e160b1a653d04b601594cac1d960b182995a316c163053298d6c8c414a65316cb308c14cac2d90462b29941db2cc038532a5d05a1870a654ba0a01b0b4da744d859182995a3bac80b1532b5106164aca650b2616b1194caa20b839ab29952e82d0198d32a513615885a654a21c2bb034ca,0xb946162a232ca]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf98 : Safe 1 [3968,2144,2072,1092,1027,548] :=
  runRoot_sound 1 (pr := [0x4c8a845422a9140000045100000a91459a2cd0800004400002200001400a00508a845400a00508a2ab155800008a845422a91459a2cd291459a2cd0b3459a5229b3519a400a11508a8014229aad1563009914c024401]) (cr := [0xb8311744252da706b40464a5b5a8919a282d389d10598584a6d3a26870b014dad1dd0536029b42c9ab20565389d80cb8580a6d5701170b214dad448e8a1929c42b9350f10538a5d0036865a7109ac7456414e2c24ac8ac8a9c42c9a900d6d38a582ea1e20a715d200e8a594e283515cb1829943392d0f4053284d6562b80a655d008ebb014cac2c8c594329958592d8f00532ae1047650ca650760b63c214ca9688332c889d4ee06c19d1132ac12e643222755621973a044ca,0x5ca30b151096d3946d600a92dad1dd64408a5b4f4d6206c06b69c1751509096d4629d605052da728dac011a5b4e518588894b684d63545219715984742a432e2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split0 : Safe 1 [3968,2144,2072,2054,1104] :=
  step_sound mask_of_group (want := [584,548]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf0 (safe_cons leaf1 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split1 : Safe 1 [3968,2144,2072,2054,1089] :=
  step_sound mask_of_group (want := []) (pr := [0x11000]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split2 : Safe 1 [3968,2144,2072,2054] :=
  step_sound mask_of_group (want := [1104,1089]) (pr := [0x10010000100010010]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split0 (safe_cons split1 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split3 : Safe 1 [3968,2144,2072,1104,1064,584] :=
  step_sound mask_of_group (want := [560,548,518,324,304,292,262]) (pr := [0x1000101000101000101]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf2 (safe_cons leaf3 (safe_cons leaf4 (safe_cons leaf5 (safe_cons leaf6 (safe_cons leaf7 (safe_cons leaf8 safe_nil)))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split4 : Safe 1 [3968,2144,2072,1104,1064] :=
  step_sound mask_of_group (want := [584]) (pr := [0x100100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split3 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split5 : Safe 1 [3968,2144,2072,1104,1060,584,546] :=
  step_sound mask_of_group (want := [324,321,304,289,276,274,273,262,261]) (pr := [0x1000220000022000002200000220000022000002200444444444]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf9 (safe_cons leaf10 (safe_cons leaf11 (safe_cons leaf12 (safe_cons leaf13 (safe_cons leaf14 (safe_cons leaf15 (safe_cons leaf16 (safe_cons leaf17 safe_nil)))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split6 : Safe 1 [3968,2144,2072,1104,1060,584,530] :=
  step_sound mask_of_group (want := [324,322,321,304,296,290,289,276,273,268,266,265,262,261,259]) (pr := [0x1444]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf19 (safe_cons leaf20 (safe_cons leaf21 (safe_cons leaf22 (safe_cons leaf23 (safe_cons leaf24 (safe_cons leaf25 (safe_cons leaf26 (safe_cons leaf27 (safe_cons leaf28 (safe_cons leaf29 (safe_cons leaf30 (safe_cons leaf31 (safe_cons leaf32 (safe_cons leaf33 safe_nil)))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split7 : Safe 1 [3968,2144,2072,1104,1060,584,518] :=
  step_sound mask_of_group (want := [324,322,321,304,296,290,289,276,274,273,268,266,265,261,259]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf34 (safe_cons leaf35 (safe_cons leaf36 (safe_cons leaf37 (safe_cons leaf38 (safe_cons leaf39 (safe_cons leaf40 (safe_cons leaf41 (safe_cons leaf42 (safe_cons leaf43 (safe_cons leaf44 (safe_cons leaf45 (safe_cons leaf46 (safe_cons leaf47 (safe_cons leaf48 safe_nil)))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split8 : Safe 1 [3968,2144,2072,1104,1060,584,322] :=
  step_sound mask_of_group (want := [304,296,289,276,273,268,265,261,193,176,168,162,161,148,146,145,140,138,137,134,133,131]) (pr := [0x1100000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf51 (safe_cons leaf52 (safe_cons leaf53 (safe_cons leaf54 (safe_cons leaf55 (safe_cons leaf56 (safe_cons leaf57 (safe_cons leaf58 (safe_cons leaf59 (safe_cons leaf60 (safe_cons leaf61 (safe_cons leaf62 (safe_cons leaf63 (safe_cons leaf64 (safe_cons leaf65 (safe_cons leaf66 (safe_cons leaf67 (safe_cons leaf68 (safe_cons leaf69 (safe_cons leaf70 (safe_cons leaf71 (safe_cons leaf72 safe_nil))))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split9 : Safe 1 [3968,2144,2072,1104,1060,584] :=
  step_sound mask_of_group (want := [546,532,530,518,515,324,322,304,296,290,276,274,268,266,262,259]) (pr := [0x12200]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split5 (safe_cons leaf18 (safe_cons split6 (safe_cons split7 (safe_cons leaf49 (safe_cons leaf50 (safe_cons split8 (safe_cons leaf73 (safe_cons leaf74 (safe_cons leaf75 (safe_cons leaf76 (safe_cons leaf77 (safe_cons leaf78 (safe_cons leaf79 (safe_cons leaf80 (safe_cons leaf81 safe_nil))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split10 : Safe 1 [3968,2144,2072,1104,1060] :=
  step_sound mask_of_group (want := [584]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split9 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split11 : Safe 1 [3968,2144,2072,1104,1030,584] :=
  step_sound mask_of_group (want := [517,324,321,304,296,292,289,276,273,268,265,261]) (pr := [0x122002200220022002200]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf82 (safe_cons leaf83 (safe_cons leaf84 (safe_cons leaf85 (safe_cons leaf86 (safe_cons leaf87 (safe_cons leaf88 (safe_cons leaf89 (safe_cons leaf90 (safe_cons leaf91 (safe_cons leaf92 (safe_cons leaf93 safe_nil))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split12 : Safe 1 [3968,2144,2072,1104,1030] :=
  step_sound mask_of_group (want := [584,548]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split11 (safe_cons leaf94 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split13 : Safe 1 [3968,2144,2072,1104,584] :=
  step_sound mask_of_group (want := []) (pr := [0x11100]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split14 : Safe 1 [3968,2144,2072,1104,580] :=
  step_sound mask_of_group (want := [290]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf95 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split15 : Safe 1 [3968,2144,2072,1104,552] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split16 : Safe 1 [3968,2144,2072,1104,548] :=
  step_sound mask_of_group (want := [290]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf96 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split17 : Safe 1 [3968,2144,2072,1104,518] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split18 : Safe 1 [3968,2144,2072,1104] :=
  step_sound mask_of_group (want := [1064,1060,1030,584,580,552,548,518]) (pr := [0x10001000100010001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split4 (safe_cons split10 (safe_cons split12 (safe_cons split13 (safe_cons split14 (safe_cons split15 (safe_cons split16 (safe_cons split17 safe_nil))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split19 : Safe 1 [3968,2144,2072,1092,1042] :=
  step_sound mask_of_group (want := [548]) (pr := [0x1200]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf97 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split20 : Safe 1 [3968,2144,2072,1092,1027] :=
  step_sound mask_of_group (want := [548]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf98 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split21 : Safe 1 [3968,2144,2072,1092,578] :=
  step_sound mask_of_group (want := []) (pr := [0x100100033]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split22 : Safe 1 [3968,2144,2072,1092,548] :=
  step_sound mask_of_group (want := []) (pr := [0x11100]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split23 : Safe 1 [3968,2144,2072,1092,546] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split24 : Safe 1 [3968,2144,2072,1092,532] :=
  step_sound mask_of_group (want := []) (pr := [0x11000]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split25 : Safe 1 [3968,2144,2072,1092,530] :=
  step_sound mask_of_group (want := []) (pr := [0x11000]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split26 : Safe 1 [3968,2144,2072,1092,518] :=
  step_sound mask_of_group (want := []) (pr := [0x11000]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split27 : Safe 1 [3968,2144,2072,1092,515] :=
  step_sound mask_of_group (want := []) (pr := [0x11000]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split28 : Safe 1 [3968,2144,2072,1092] :=
  step_sound mask_of_group (want := [1042,1027,578,548,546,532,530,518,515]) (pr := [0x1100100022100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split19 (safe_cons split20 (safe_cons split21 (safe_cons split22 (safe_cons split23 (safe_cons split24 (safe_cons split25 (safe_cons split26 (safe_cons split27 safe_nil)))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split29 : Safe 1 [3968,2144,2072,1030,517] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split30 : Safe 1 [3968,2144,2072,1030] :=
  step_sound mask_of_group (want := [517]) (pr := [0x1100100100100100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split29 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split31 : Safe 1 [3968,2144,2072] :=
  step_sound mask_of_group (want := [2054,1104,1092,1030]) (pr := [0x1001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split2 (safe_cons split18 (safe_cons split28 (safe_cons split30 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split32 : Safe 1 [3968,2144,1104,584,324] :=
  step_sound mask_of_group (want := []) (pr := [0x133]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split33 : Safe 1 [3968,2144,1104,584,304] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split34 : Safe 1 [3968,2144,1104,584,292] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split35 : Safe 1 [3968,2144,1104,584,262] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split36 : Safe 1 [3968,2144,1104,584] :=
  step_sound mask_of_group (want := [324,304,292,262]) (pr := [0x1001000010001001022222222]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split32 (safe_cons split33 (safe_cons split34 (safe_cons split35 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split37 : Safe 1 [3968,2144,1104,560,268] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split38 : Safe 1 [3968,2144,1104,560] :=
  step_sound mask_of_group (want := [268]) (pr := [0x111111010022]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split37 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split39 : Safe 1 [3968,2144,1104,552,280] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split40 : Safe 1 [3968,2144,1104,552,276] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split41 : Safe 1 [3968,2144,1104,552,262] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split42 : Safe 1 [3968,2144,1104,552] :=
  step_sound mask_of_group (want := [280,276,262]) (pr := [0x100101101001001002222]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split39 (safe_cons split40 (safe_cons split41 safe_nil)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split43 : Safe 1 [3968,2144,1104,524,266] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split44 : Safe 1 [3968,2144,1104,524,259] :=
  step_sound mask_of_group (want := []) (pr := []) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split45 : Safe 1 [3968,2144,1104,524] :=
  step_sound mask_of_group (want := [266,259]) (pr := [0x110010010010010010010022]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split43 (safe_cons split44 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split46 : Safe 1 [3968,2144,1104] :=
  step_sound mask_of_group (want := [584,560,552,524]) (pr := [0x10011111]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split36 (safe_cons split38 (safe_cons split42 (safe_cons split45 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split47 : Safe 1 [3968,2144,1048,518] :=
  step_sound mask_of_group (want := []) (pr := [0x1222121202020]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split48 : Safe 1 [3968,2144,1048] :=
  step_sound mask_of_group (want := [518]) (pr := [0x111101011]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split47 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split49 : Safe 1 [3968,2144] :=
  step_sound mask_of_group (want := [2072,1104,1048]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split31 (safe_cons split46 (safe_cons split48 safe_nil)))

end E19OutsideGroupProof

open E19OutsideGroupProof

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro tail hs hm hc
  exact split49 tail hs hm hc.1 (fun _ => hc.2)
