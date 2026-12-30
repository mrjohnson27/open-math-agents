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


private def acceptedMask (b : Nat) : Bool :=
  !([266, 276, 304, 324, 1060] : List Nat).contains b &&
  !([290, 548, 584] : List Nat).contains b &&
  !([518, 524, 545, 546, 552, 560, 577, 580, 1057] : List Nat).contains b

private theorem mask_of_group (xs : List Nat) (h : group xs = 3) :
    acceptedMask (xs[3]?.getD 0) = true := by
  dsimp only [group] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i h0 h1 h2
        have hb0 : ([266, 276, 304, 324, 1060] : List Nat).contains (xs[3]?.getD 0) = false :=
          Bool.eq_false_iff.mpr h0
        have hb1 : ([290, 548, 584] : List Nat).contains (xs[3]?.getD 0) = false :=
          Bool.eq_false_iff.mpr h1
        have hb2 : ([518, 524, 545, 546, 552, 560, 577, 580, 1057] : List Nat).contains (xs[3]?.getD 0) = false :=
          Bool.eq_false_iff.mpr h2
        unfold acceptedMask
        rw [hb0, hb1, hb2]; rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf0 : Safe 3 [3968,2144,2072,2054,1104,1064,1029] :=
  runRoot_sound 3 (pr := [0x1000001001800000800c00000400600000266900000006670000020030000100180000800c00004cd200008000800c00000133480000099a4000004cd20000026690000004cd2000000099a40008008004004004002002002001001000001800800000c0040000060020020010010010008008008004000000cce0,0x88800000c440040022200200111001000880000004400000022000000111001000888008004440040022200200100000199c08000800c00400000021000100180900080040000003338000000667000000333800000199c0000000cce000000199c000000667000000333824002001000000800c000004006000002003,0x8400040062000200310001001820002003080000004400000022000000110000000880000004400040062000200308000800c1000100188000800c400040060000026690000004cd210000000880000004400000022000000108000800c400040060000026690200020031000100188000800c4400000622000003,0x8008004002100000040000066700000333800800400210000004000800400210000004080080042000000110000000880000004400000022000000110000000880000004400000022000000110000000880000004400000022000000100000800c00004006000020030000100180000800c0000400600002669,0x8008008004088008004440040024002001100000008800000048000002220020011100100088800800444004002220020010800800400000cce0010008004400000109000800c2400000309000800480040021000000800000199c000000333800000199c000000cce080040020000006671000000400000667,0x220000001200100088000000440000002400000111001001800000cce000006670000033381200133488000199c200006671000000088000000480040022000000110000000900000042400200309000000c008000199c20000001200100088000000440000002400000109000800c240000030004004002002002001,0x8800000044000000220000001100000008800000044000000220000001200100088000000440000002400000100000199c1000000088000000440000002200000011000000088000000440000002400200110000000880000004800000208800800c4400400620000001100000008800000044000000220000001,0x9000800c48000006400000312001000900080048004002100000088000004002002669200100180080099a44000003001001334880040024002001100000048000002100100180800999c4000006080040061000000c4002001200100088000002400000120010019000000c2002001100100084000000220000001,
0x1200000089000800c800400624000003200000180020020010010010009000800c2000001888008004800400240020011000000090000004800000222002001200100188800800480000061001000880080040020006671000800c004000cce002000667200000184002001200100090000004800000224002003,0x44000000240020012001000880000004800000240000010800800c04004cce1100000188800000c8004006220000032000001880000004400000024002001200100088000000480000024000001110000019000800c20000030880019a4044000cd240020030800000620000001200100090008004400000024000001,0x10000333880000004400000024002003100000008800000048000006200000011000000090008004800400220000001200000090000004100000009000800c40000002200000012000001880000004400000024002001200100088000000480000024000001044004006400200310000000880000004800000620000001,0x22000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001100000080004002000200100010008000000c0000006000000300010008000800400040020002001]) (cr := [0xac40a062a3b1531b508a06853a22a6373114622c68454c6e2205171d188a98d9d02a44a05c5311531b3a1a8894222e622a637720a1004d2a74154c6ce814234a0141d8a98dcc86a46a0531a11531b3a0b08d280686a2a636b216102cd114e8d4c6f522c2058621833aa8dea45844a3287163551bb88d48166443066aa37a91a902460ad546f522518109c5a98dca46b0530b0b551b28810e563216b637110210b460ad6c6e120438881a5ad8d9440850cc88b5b1b,0x2a1100d0a74554c6e6220c458d0aa98dc44082e3a315531b508026853a2aa636a9025c0a62554c6f52350218d0aa98de8401742f055531ba88c4212306ab636a9106c0a62554c6ea2260a1c58aad8dca441862e055531b50802694ba12a636a91a50290e254c6d4234a0421d4a98daa44a05c5c09531b548980383952a63711004d4c74254c6ea234a0115c4a98dc446940223a9531ba88986043952a6375112822e70254c6d5230da94e08a98dac40a062ab91531b,0x6223580181d4a98de445c0431d09531bc88101c23b52a637511ac008ae254c6d640c23610ca982ad8dead1c443a815c05551b390b0813510d60aaa37720a1004d294e854c6f5456204a062ab8a98de88ac40940c5475531b3a0508940d0a742a637aa331128c458d054c6d5222204a2e3a30a98da844a0685315531b98894622c612a636a1004d2a74154c6d4234a0141d8a98da844a0629d11531bb08d280686a2a636a100694a74454c6d620403155caa98dac408062a3b5531b,0x3611b0300acc5546f52350294e08a98dc44058537311531b308d8432a21ab6371119098182b54c6ee231134a086aa8d98409489a90d551bb08026853a2aa637a1004d0a62d54c6f52340294e0aa98dd4401362e895531b308c2199322ab6371108423460d56c6ca210846644aad8dd84016685d09531bd08dac008752a637a91ac02970254c6d64308088ed4a98d9846c21a99115b1bc880ac046762a637a102cc4274454c6e6431a058c88aa8dc446a3631d09531b,0x3a91ac0294c454c6e6431940b182aa8d964614e830a5551bcc8166846a0aaa3771136203b015546cd230a750c42aa8dd24694818385551bd48d6015380aa636b218408476954c6f5236b0005c2aa8d9846c24a99055b1bb08d8480564aaa37611849806695546e6434a058c82aa8d9a4616500b85551b308d8432a60ab6373218ca056445546e2202d463588a98d9846c21899155b1bd48d6005382aa6373218c02c6455546e2202d41b18ca98d9846c0ca99115b1b,0x51230866c98aad8dea46a0431a15531b5883300a322ab636891842420e556c6cd42b20599623112a8dcc8dc4654422c61531bb91990c62a058c1aa37a10343284c236c6e6431940b1846a8daa44a05c530a531b98894622c612a637a90353608c23546e522604611d46a8dcc443700a308db1b950b80d0c612a636b1160c42ac294c6e5404c0e11d4a98dac81846c21953215b1bb90b08d84300acaaa36b21a91ac0294e054c6ee466431940b190aa8ddc444405a8c6c61531b,0x8c72919155b1b1085a306ab636318408d556c6c4286644aad8ddc40c14315b1bd60042762a637ac008ad454c6f40310d58a98ddc0851d11531b1810a3b62a637911700a18c554c6d622e108518aa98dac40c21883b5531b5881601a274aa6373102c034ad154c6f222e0148e82a98dac45c2051d05531b588184883b4aa6371102c0b6ac154c6e22351b23286a98dd440d4644395531bb88d4422342aa6372a030860cab54c6e2206a16318aa98da246108310d55b1b,0x8b00d13a5531b1601a568aa637700a474154c6ee1028e82a98d8c2441da5531b1605b560aa637855666419546f0b9015932a8de15400ba6551bc3280334caa37821846699546f2a058c832a8dea1400bc6551bd46c8ca1aa637ac1010ea54c6ee1088e84a98d8c2181da9531bd60148712a637a8d8c74254c6f580181d4a98ddc0431d09531b101c23b52a637ac008ae254c6f0d918e8aa98d8806313b5531b100c656aaa6378050c74554c6f08428e8aa98d88163ab15531b,
0x1288011ba3222b637491660084e156c6e922e4219982ad8dea40c6c11915551ba4898117380aaa3651002c6c84356c6e22305303056a98dc4405319850d531b990c6cd2821aaa37a91b102460d5546eb234181c84aa98dca46d0530b15551b95018e82322aaa37711a021570554c6e22351b231d0a98dac40b00c6275531b98816018cad2a637911700a18e854c6d622e10851d0a98dac40c21883b5531b88816058eac2a637700a18c554c6ee108518aa98d8c21883b5531b,0x20298c74554c6c0571cc4aa98d8d4c11915551b8700a322ab63604d4c74254c6f4a0115c4a98de940223a9531b986043952a6372822e70254c6f22048c1aad8dcc40213955b1bca0c6162ab63602c6c64456c6f050d0198ad8d81a980bb1551b1a9b03222aa363421066c56c6c610ac2d8a98d9a4680ea0385551b8c8d05c4614aaa3799105d481315546cd2203866252aa8d9c84d480ec05551b28801636460ab637111b28298c156c6ee226a08ae02aa8d9c4437009c055b1b,0xcd4114b11551b86e01460ab637a03a80e15546f41711852aa8dc175204c5551b80e19894aaa3735203b015546c4b8609c2a98de8a8023a5531b8b0c0394aa637350297015546f01220ed2a98d80b1b23055b1bd9414c60ab637350457015546e1b804e02ad8d80b1b19115b1bd9406162ab636353446445546e1a02ce02ad8d808dd19115b1bb3004270ab6377210ccc156c6c63608c8aaa8dcc08b9c05551b01636421ab637a03a80635546e5c088e84a98dc370119095b1b,0x88062a3b5531b806853a2aa6370622c68554c6c4171d18aa98d813429d15531b12e05312aa637a810c68554c6c0ba1782aa98da844a0685315531b88894223462aa636a1004d2a74154c6d4234a0141d8a98da844a0629d11531bb08d280686a2a637491843114f0b6c6ec20686218336a8dd44458287162db1ba88426443065b63651002c6c8c856c6cd2340750198aa8dc446ca0a61615b1bd481a9b04642aa37711350452e05546e6221b805190ad8d8d4d82305551b,0x38ca056445546c2d463588a98dec21899155b1bd6005382aa6378c02c6455546c2d41b18ca98dec219510d5b1bc84c0c15aa637889a50435546c4a44d486aa8d9846c21953055b1b990c6502b222aa3711016a31ac454c6d42009a529d0a98dac40940c5571531b58812818a8eaa636a11281a14e854c6e6225188b1a0a98dc440945c7461531b940d0a62aa63728c458c254c6c09a54e82a98de940283b1531b940c53a22a637a500d0d454c6c0d294e88a98d88062ab95531b,0x5e64e43514d6202a28d9c85840ba886b05451b390d48a35a0b80a8a37732711a83687015146e640d23614ab2322a8ddc44a46161c840cd51bb90848d8428881daa367211902cd9110d1546d646e2358110ab8298ddc8cc8631502c64551b7a8348c2c2a805caa371902cd91108b546ee2358110ab1298dcc8631502c60d51b308d8432a642b637611b08601595546f523580529c0a98dcc8632816321551b8880b518d8c2a637ac0294c454c6f1940b182aa8dec21953055b1b,0x6c2052340e9aa28d9a40a40d9995451b2c8c40d6982a8a3661029133a455146e12011a9705aa28d9c4023074cb5451b948bb0b4b81286377102ea01ae250c6f422ea042e84a18dcc40ba9b1809431b988b85223a128637a11403a260d52c6f5228c2941caa18de840c2c298b5431b98817156302a863789181a0bb055146d5475205b802b46a18dbcc1646a40d6c05451b799390d6901d80a8a377111102ea31b0350c6d646622e14a1286a18dac81845d81b13054b1b,0x33102e2054cc52c6e622e18a6288a18dc440ba8c6b11431bc48c0da0b82a8a3731170a5074450c6eb22dc404318a58d9646a40b4e11451bd08b814f0a2286375102ea0dcc450c6cc42e1696708a28dcc45c2a11d05431bd081a8b03a4a8a3669170b406615146cb235035a602a28dc240b8536305451bc48c2d05d80a8a3671185b583015146e6205c40aa16a58dea46b460508d431bb88b862a881a86366102d226a435146f12303683606a28d9c4606da0c0d451b,
0x2f3189181b417605146d646622e14a11d0a18d9646a40d6911451bb88b8629d022863789181b417445146e622e14a118aa18dea40b700568d431b2c8d481ad80a8a36721ad203b015146e2205d463606a18dcc45c294250d431bd4816e01670a8637891a902d7015146e6205d558c02a18dc440ba8d6305431bc48c0da1d80a8a366117616264152c6f42361681592a28de846d44b5905451b988c35ae020a8a36611b0b2d2c15146e5230b857082a28d9c46a2d05c05451b,0x1d08c01b650538a37111809518c5a8c6ee22ea088d09518dc486aa9b0611a31bc88c2540d82b46373215102ea320e1a8c6e646e22ea208d03518de8d6440b15d1806a31bb888881750b460d4636f3191184b50b0168c6e623443006e541ae28dbad6246215b8405c51bd18c88a06a8876646372a1a1170b41c8468c6de64e230355060ae28ddc44645b88190854b1b551d4816e00ace28636f30591a9035a605146da6ae22e18a7440a18ddc44440ba8c6c61431b,0x3a1180aaca097146e223016a3189518dd845c2119a12a31bc88c05548725463791185a81b0468c6ce230aad0602e28d9c45021c21a9d51ba48a04336a13aa3731188d6c0427146ce228108c6c4ea8de4451ac06509a31b388c0db418138a37111b0aa9b0270c6d52361452844e18dcc46a2912a09c31b948b8518c093863729145a3188270c6d6235d4a1604e18de84600d56035c51b888c04b5162546376237418e684a8c6e62310b5808ae28d9c4606aa0c15c51b,0x35102ea320e1a8c6ee22ea208d03518de440b15d1806a31b8881750b460d463791184b50b0168c6cc2361559482e28de846d4056825c51b988daab6020b8a3731182d6c0417146cc236154a583628de246a1036c05c51bb08c2a98520b8a373118035514c7146ee22ea210d09518d9c46216b4405c51bc88034aa9735463791184b5030568c6cc46e151a708e28de84600d56831c51bc48c42b7080b8a37911809510e5a8c6f422e1683908d18d9c4606aa0c15c51b,0x54235b0009d8518dd846b6002b50a31b890cb0d23a11a636b116e01474428c6d6205d6a8c08518da64612d0ae10a31b798d08c01aaca0b8a367411118096a318a8c6e646e22ea2111a1518dbad4c46216b6021c51b3a0c88c04aa90e54636f3191184b5036068c6de64e230355a0c0e28ddc45d442230aa31b988c42d6c00b8a3791184b5034468c6ce230355a088e28dc446025a8c0ea31b988b70444a1a8636721ad440b017146f223012aa447518d9c4606ab4405c51b,0x31102d0b6ac428c6d3230ba85608518da846b60803a8a31b588b70823a114636b102eb2560228c6d5235b00a1c4518da64612ea2c08a31ba48d690307118a371116c03474228c6e6205d558c04618dd446b6002b88a31bc88a3581ca114636a9170b4262230c6e2228156b184618de846a0595a08c31b988b4616341186376117602315230c6e5228b467104618dc446b60083b0a31b948d6c0286a14637a115502c68630c6ec46e835cd08518dac40bac55810a31b,0x2b102cd6a80328c6e2205b02da86518da845024d5314a31bb08a049a86a9463791006aa462d28c6d6200d2a8c5a518dac409ad51814a31ba88a045b0729463699184d42b0528c6ec235b0401aa518dac45b8409d10a31b588166b530214637511ad8100e528c6d32309750a0a518ddc40b7012b50a31bd08aa81734218636b102eb1560428c6d4205b865588518de84642d0ea10c31b5881681a276146373102d034ad428c6f12360148e826a8dd845a20d5a10a31b,0x66235148b184a18de84616885d09431b988c2d34461286379216c0b1cc4a8c6d622ea085189518dc485cb1ce012a31bc88c2540ba2c4637a22b102d80689d28c6f5466205b00d2b4518dea86845540b3340c31b991588b708147414637a34b102cd6a8c028c6ec222205b02dab0518dbcc264612ea1580a31bd08aa81666118636b116e1028c528c6f4685975d184518da64612ea1510a31b58816c03455946373102d80695328c6f422aa059906618dac46b050ac0ca31b,
0x6645622ea210a31518dbad4c46216b5c00c51b7984c8c25d415444637733311a82ad1183146f422aa059982a18dac45d440a306a31bc9a16e92e60ac63699184ba854188c6f4236a14b582628dcc46d55ae004c51b988b9502c6098a37a11a84257413146e62350ad1182628dac45d442230aa31b988c42d6c0198a3699184ba834288c6cc228354c087628dc445b00c630aa31b988c46b5c0118a3791146b01702a8c6e623506d1184628de846a0586b09431b,0xed6915c09431bb71ce0a1286374518b94250c6f006d8c1aa28dd025c5316231ba04b886ac46376c0b174688c6eea0d8d0d118d8aa9d1816231b508a04b8d41c463761140971a1388c6f242d8163a87118dac46b010ac0ea31bc881553ac01c463731180368acc5146ec23012839ab118dd845b0119a16231b308c5502bc0caa37a1184b4168588c6f423006d9416a28da845025c6b0a231b588b70223a1446379102aa7460588c6d32309683705118d9d04445b0058c62a31b,0xe00da2b31451bc04a0c6ad46376e04274488c6c554eac09118de12d05616231bc01b6b0628a378094d0d588c6ed816ce83118d8a8eb1816231bb8505e425463780b656095146e8171a989118dd02e34352231bb42c73a2446376823568488c6f0b415709118de00db282d451ba04b8d61446376e04474288c6c554e8c0b118de12d06e0a231bbb0a6b81446374094dcc288c6ed988ce85118d8b4eb180a231ba3505ca144637b0b4d70250c6f5a0115c4a18de02d36309431b,0x1508a04b8d4c4463761140971a1a88c6f242d81639d1118dac45b810a3a2231bc881553ac604463699184b4157088c6ed816398b118ddb810a316231bb9639c02c463784b4154688c6e812e3507118dd025c684e231bb6058ea1c4637ac042b03a8c6c554eb007118deb60013a6231bd6c00568c4637961a474154c6edc028e83118d8bad51806231bc25a15c0c4637b0b656415146f51680f12a28de144b4b05451bdad82b20a8a37b5b5c0415146f5c039482a28dea01aec05451b,0x1948b8518b812863729145a3171050c6e6230b4d11a0a18dea0586b09431bb4622c612863745a3170250c6f0b4d1184a18dec2aa6b11431bbb046d622863768c4568450c6ee1462c28a18de170a5a11431bc2d3434228637b0aad70150c6eec15b182a18dea0535a11431bb8505c0b2863745a0bc8450c6f0b688d02a18dec1021cb5431b140c5572a86362818a8ed50c6f0161ad0aa18dd188b1a15431b145c7462a863602b8b82d50c6f00550e5aa18de84600db2b05451b,0xe22d78405451bb44c1830a563746b8b3445146f50682f08a28dd021c21ad551ba04336a1aaa3788d6c0435146e8108c6c6aa8dd1ac0650d231bc0db4181a8a36691703680e15146e222d8063286918d9c86b480ec05451b308b81b0314a8a36711a83683035146cc22e10c01d2aa8d9c46235ac405451b348b8422b10aaa3791146b0174448c6ce23506d0e02a28dc446c2aa6b81431b548b85a0a62286371117608db1850c6f423502c35a0a18dcc45a3116341431b,0x9c46a0da0b81451bb6018c62a463788d6b8015146e8d602e0a918dea0da0b11451bb81b4070a8a376c03194348c6f5a407602a28ddc0d818a5451bd41b4181a8a37ad2060e15146ed8068e82918d8baab1805431bd6c00570a463746b0394148c6e81308cd2aa8dec2d02b25451bda896b20a8a3786b5c0415146f6165a582a28de170ae105451bd45a0b80a8a37708600e95546f11ad6202a28ddc2115885551ba3580ba224637a83687015146ee1088c52aa8ddb00d1d05231b,0xdb8411d05231b17592b00a4637ad8050e148c6f09751602918de00d56831c51bc42b7080b8a37809510e5a8c6ee1703a88918de06aa0c15c51b508d6c10074a4636b116e10474148c6d6205d64ac02918daa46b6014385231b4c8c25d4580a4637a1180355a0c7146f12310adc202e28da845035c43b1231b4c8b85c0ea22463671181aa83057146ce22810e119aaa8dd2450219b3a1551b888b6018c742463731188d6b8085146ce228108ccd8aa8de4451ac05ca1231b,
0x662305ad7010628d9846c2a96960c51bc48d4206bb018a36711a85682e03146f6a14b582628ded55ae004c51bc16b5c0098a37a840d7443146f50ad0588628de84600d56505c51b508a04b31ac24636b116e1088e848c6e62310b5b010e28daa45025c0e71231b4c8c25d41b02463671181aad0607146edc21118a918de216b6005c51bc25d41a22463781aad0447146e812cc686918deb0522c0d231bd6a20580b8a37409703a348c6f0355a202e28deb60803a5231b,0xcc46216b5c00c51b4c8c25d415444636711a82ad0589146d6205b00d13a518dcc40b601a568a31bd08aa81666818636b116e1028e828c6d62059ad5180518dc440b605b560a31b4c8c25d42b0146375502ccc230c6edc20518a518d8b2eba308a31bc25d42a2146362d8068ab28c6c5b00d2a6518dd540b320cc31bd60a1581946362cd6a80328c6c5b02da86518d9846c2ab2b20c51bb08d45c80ac98a36611850a5a583146f4236a14b590628dcc46d55ae020c51b,0x4e406b4c3408d28ddc45181a2c29c51b308a283ae2138a37a902e3742027146f522d188b084e28dac80ba952809c31bd08c2036c06b4a36a118212d2c550c6cd46cd412e0d528dac80b9532809c31b508d60a43c2a8636f31a11803559583146ee21422812cc6a6118d9d0584502598d0d231b3a0888b600b18e84637322b116e10851d08c6dd6a62310b5ae02228dea8544502558e0e231b7984c8c25d415604637732711a82ad05c1146e222d802c631518dac45b8421462a31b,0x3321a91b214531070c6ea694235829a1e0a18ddc459a820b12a51b990d4aa04a0b8a37a91b214530270c6d4235829a18ca18da846084b4d0d431b588cac04581aa637710354758017146d4235829a306a18dd446b1500386a31bb88b3500b80d4a36b1015bac60150c6f5236428b102e18da846b05a1e05431b988c20368a634a3771166a08701a946f5205c8dc408e28dea46c8514a11c31b588176a6b0228637a118406da0c6946f5205cae8402e28de84688506a11d31b,0x7242ab02c70ae18dac4656021511d31b990b8aa0580b8a3732195a0d10270c6d42308852a88e98de4855605b505c31bc4814abac00b8a37a9035a62c0468c6cc228a0eb984628de84516621509c31bb881a9d5c0118a36b202ea53802b0c6ea228885c44ad18dc445110b8c15a31bc90aac0b1a338636a237580ab8468c6d6405ca9b004e18dcc8656822215c31b798d08c2036ca0b4a36740a118212d35850c6ce46e22cd4105c1528db2d6a40b91ba101c51b,0x6ab02c58ba18ddd602b316231b172c7462a863795a088c2b0c6f5d6009d3118deb95103a6231bb951a3a0c46377581674188c6c6aad8c02a18de56811a06c31bc2036c05d4a378212d2c2b0c6eeb01ce85118d8b9531815431bd60a43815463630d2974250c6eeba02e84a18de1a521d09431b1ad36301286362c37560250c6ce82a228885c688d18ddc44445110b8d81a31bd18c90aac0b1d438637732b119580856074c6d96ae206a8eae00628ddcccc8656834441c31b,0x6e228c0d15c2a28d9845141d7321451bd08a2cc427428637a902e3738405146f522d188ae10a28dac80ba94e501431bc2c34560a8a37a9a058c15146f5108ae82a28dea45a2305451bba884074a8a362e3732045146ed188ac88a28d8ba94e811431bb70853c0a96378694274150c6c53758c02a28ddb81ce505451b175ae100a8a37a118406d8c1a946ea228885c439518dc445110b8c62a31bc90aac0b17468636a237580ace888c6d6405ca9b180a18dcc8656822342c31b,0x392155816ce830c6f12052aeb180628de84688505d42531bc880ad31ea04463755816cc530c6f2a80708a668de88505d0a531bd4831062c5a37a118406d9416946d4230425a6b0a18dcc45970223a1231bd481723742038a37a91b214531070c6d6435829a1c0918dd97022315231bd4aa04a0b8a37b214530270c6f5829a188918de101b4531a51bb2e043a2246362e46e2047146f6428a508e18d8bb431815231bc2036d0634a362e5742017146f44283508e98d85699a811a31b,
0xcc8656834461431ba88a22171a2346371114442e36068c6f242ab02c750e18dac4656021581d31bb881aa3ab8018a3732195a0d11070c6eab02c70ae18de56021511d31bb8aa0580b8a3795a0d10270c6d5405970c138518dc446b1500474a31b890b951a4741463771166a052e02946d6406aaab180618dea46c8515c40c31b990cad144681863772a348c528c6ecd40a588528d8575d6308c31bd90a2b811863795a288c230c6f423080db583128da846110a5562531b,0x4e82222ab0058c6298dac8dc45d60442ac431b799990d4852c7402a37321a91b2160a5c08c6ee64e234a0ab416228ddcccc865650688c231b798d08c2036cac14a367415114442e34388c6ee222228885c6c6118de8c648556058e74431b391b88b350452e04a36cb5a902e46e7081146e6435236428a5c4218ddcccc8656834468431bc90aac0b1cc5863771166a08a588946e642e2a81630628dea46c8514b81431b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf1 : Safe 3 [3968,2144,2072,2054,1104,1064,584,560] :=
  runRoot_sound 3 (pr := [0x440000002200000011000000088000000440000002200000011000000088000000440000002001010008008080040040000600200003001010008008080040000440011000100184040000610101000880000004400040062020000310101000800002200080001100040000880020000002200080001100040444001,0x10800000044000000220000001]) (cr := [0x31113640c2c55ac6ca2043958e82b58de440b1101d316b1ba4814c203ca2d6371113640c7415ac6ca20428662c2b58d94408728cd156b1bc88122198a4ad637090085b31615ac6e92053008f22b58de445c1185d116b1ba4810ace8d0ad63651021cac3435ac6f2204888c296b58dc440842d052d6b1ba880621b031ad636510214311635ac6ec201c226295358dc2452294e60a6b1ba48a40283d14d637a114085074a9ac6f422e10a2e85358d9a4522e70a0a6b1b,0x10621b031ad636214311635ac6c432e6684b58d8908cc5296b1b108d18a52d6360c1b30625ac6e98468e84b58d8846645896b1b230898a54d637708533429ac6c6c0a60c5358dec294c42a6b1b1b428ba14d63630a5c0529ac6c1c2c4298b58dd8152ce116b1b108b90a62d6374050874c5ac6e90210f28b58dcd9025d116b1b075014a62d6374220394c5ac6c43404e98b58d8c880cd916b1b149023ca2d637752342845ac6f2204888cc1ab58dd440310d98856b1b,0x128810a199162d6362444660d5ac6c1886cc42b58dcd9030b156b1b10e56322ad636210b460d5ac6c530811acb58d8850cc8956b1b10e563a0ad6362c44074c5ac6c53080f28b58dcd9031d056b1b10a198b0ad63621ca33455ac6c48866292b58d8216cc5856b1b14c023c8ad637704617445ac6c42b3a342b58d83958cd116b1b1a9118462d636085a314c5ac6c1c440ea8b58ded4185a116b1b050cc8b22d63621cac3435ac6c4888c296b58d8842d052d6b1b,0x1390c88caa10c668d636621910ae888ccd1ac6d64312353110a3a358d9c868409a2218356b1ba48d4188a744d637a91a83104199ac6ec22519438b0b58dea40b32218316b1b5088ae10b342d637a11280a10e95ac6f123531111d0b58dea0c45d116b1b946c8070ad637151a12c65ac6f59102e82b58dea6221d116b1b8ae109a1ad6362e88114b5ac6ca2043958cd0b58de440911198a56b1b8881085a314ad6375100c43660c5ac6e920530811e4b58dc444d9030ba16b1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf2 : Safe 3 [3968,2144,2072,2054,1104,1064,584,548] :=
  runRoot_sound 3 (pr := [0x220000001100000008800000044000000200020000001100000008800000044000000220000001000040000002200000011000000088000000400004000000220000001100000008000040000002200000010000020000001000000000000000004004006001001001800800800c00400400600200200300100100180,0x44000000220000001100000008020000001100000008800000044000000220000001100000008800000044000000220000001002000000110000000880000004400000022000000110000000880000004400000020010000000880000004400000022000000110000000880000004400000020004000000220000001,0x8200000011000000088000000440000002200000011000000088000000440000002200000011000000088000000440000002040000002200000011000000088000000440000002200000011000000088000000440000002200000011000000080800000044000000220000001100000008800000044000000220000001,0x220000001100000008800000044000000220000001100000008800000044000000220000001100000008800000044000000220000001]) (cr := [0x35118842314d8ac6d4226c0a668b158de440c818c5362b1ba8898238ba2c5637611060591558ac6f220640b22cb158da24018caec08ab1b588026a1d8515636891819407a22ac6d1206a608c54558da2408750ec08ab1b848021b1ea11563791034a03b0a2ac6f12303460d48558da240d48518b0ab1bc4810d19d811563709181a057a22ac6d12303aa7288558de4460a80ec30ab1bc8819501996156371118640466c2ac6d1231d427608558dc24606811d50ab1b,0x6e411200c654ec0558ddc86840d2501d44ab1bd50c48c0ca306a15637320890353028c52ac6ee8212043a88ea0558ddd0424680d023a8ab1bb90848c0ea056a156368900632a7442ac6d1230a6041d8558de240a6519a10ab1b848d01a046a956368900632ab032ac6f42069281516558dea401a518a8cab1b948c2ea018995637a10269452832ac6d1200c62760a558de840d200ea34ab1bd48034199529563709021c23a852ac6f4200983c6aa558de8409a074a14ab1b,0x2510062a47452ac6f5206a218d0a558dea401742c454ab1bd4817085852956371110843074d8ac6d4226c214e8a558dd444c1439d14ab1bb08830858aa956379103210b1652ac6ca2360558e88558daa40945c5c08ab1b508da094ba115636b102e8589422ac6ca23606c8e84558de44696839c08ab1b888da0a63a1156375112822bd022ac6f2234c29ae04558d984607589d10ab1b548145c538215636a1170d0a7442ac6ea2304467608558de440c2c39d10ab1b,0x3611661807512ac6ea2050b4ac42558d944019591d04ab1b2881aa823149563671026103aa92ac6cc2341600ea2558d9a461ac01a84ab1b288d81563a215636a102514a7842ac6ea230b91ce08558dd440d4635c10ab1bb08d7606b421563669001d627052ac6d42041a14e8a558da8461a529d10ab1b38807081d561563661001b867542ac6f4236829ad08558d9446c0ab250cab1b548128b8a8195636b102e8509432ac6f5200bac2226558de4451908458cab1b,0x54231d604e88558dac4038211db0ab1b990288d815647415636720a90251714e02ac6ee21422cc3429d0558d9c8dc46a2115c40ab1b390d4802eb0b1115636721611aec21ad02ac6d5204a2e2988558ddc46a2115c08ab1bb08d7610d6115636511b02ac8c52ac6ce200a6609d8558d9a40c6041eb0ab1b348c29b006a15636a11661a15432ac6ee235108b106558de846d050454cab1bb08d7610d4195636a90251727012ac6d422cc344e82558dd844c30cea04ab1b,0x3911b2b00ae12ac6ea236284d286558dc440c56a0394ab1b54818c0869595637110315a88c52ac6d42042264e8a558da840844c98b4ab1bc8818a823a29563752031133a252ac6ea2204310ceb158dd440c86398362b1ba8819085912e5637511b14267442ac6f22302ac01d8558de440c5581d10ab1b588c0c023b515637111b1a347422ac6f223036081d4558de440c6c11d08ab1b588c08423b61563791181b00ae22ac6d42011664e88558da8463ac083b0ab1b,0x39118156082b2ac6f22062ac1286558dac46060425acab1bc88c0ab00b195636a90341aa6418ac6d52341a84193158da244206a9d062b1ba8894217320c5637911a642d2c18ac6d123094841c3958de440cac11d04ab1b588c20423b49563791182b00ae12ac6ea236284d18a558dac4606041db0ab1bc88c0ab007295637511b14347442ac6f22302a881d8558de440c5511d10ab1bc88c0aa057215637511b21347412ac6f22065608e82558dac40d0211da4ab1b,0x552061714217158dac45d8a80d0e2b1b8881853a1a1c563689031c539458ac6d520518a660b158da840c464c5362b1b54818629886c563689040c53b058ac6e2206073868b158da8411844c5362b1b508d84299a2c5636a90360530658ac6d423610a629b158da8461a145d162b1b9481862e02ac5637321511b14268e82ac6e64322302ac103a558dcc86440c55823a0ab1b991588c0c08476956377219118156015c2ac6f22062ac118a558dac46060423b4ab1b,
0x299176a421318ac6cd20ec13c253158d98403ac0e8462b1b548145c9980c5636b10281956618ac6d5230d420e13158da845c3445d062b1b448205c9d80c563711030d6c6418ac6cc2303ac4e83158daa40a2e29c062b1b508b86853a0c563751182233b018ac6f2206161ce83158da2460754e5062b1bc88c1501d84c563791032a033298ac6e2230c808cd3158da2463a84ec062b1b848c0d023a8c563689181d4a9438ac6d52051714607158daa461852818e2b1b,0x23039c3458ac6c8c22629b158dec214cd162b1b1b029832c5637b085314d8ac6f0d0a2e8b158d8c31701562b1bc40b18a54563628b8b3028ac6f10290ec5158d8c2e2c42a2b1bd40843354563640b8bb028ac6f00417655158de2280e52a2b1bc2901d8545637a80456628ac6f0148ae15158dea01119aa2b1b1862199545636a11ae10a6458ac6f220156019d3158da8463ac09d062b1b888b91ce022c56366900ed426218ac6d5236d484e03158da640bb10a0a62b1b,0xe16005d462b1bc0ea53a24563628b8a7018ac6ee1a14e83158dd088af4062b1b186a6b224563781d539418ac6c514a6709158de08115c362b1bb8628ba24563740a533848ac6c518dcc89158de02c4c5262b1b02e29d80c563780a507618ac6f0d4a8e83158d81a94ec062b1bc28223a8c563781d4a9438ac6c51714607158de1852818e2b1b185c5085c5637762a03438ac6c614e8687158d8c714e5162b1b14629982c56363119314d8ac6c618a621b158d90314ec162b1b,0x1888186a6c644563628b8a6448ac6f04291599158d902e29d122b1ba11173224563786d4a7018ac6c503155c3158d8a062a3a62b1ba06853a0c56374622c6818ac6c5171d183158d83b5098862b1bdb521380c56362ec428298ac6eed484263158d9d82784a62b1b07581d08c563628b933018ac6c5032acc3158de1a841c262b1bb8688ba0c563640b93b018ac6c61ad8c83158de1a94e5062b1bc35083a4c5637b58106698ac6c5c428c53158ded604e9062b1b,0x3111760633444ac6ca204d4066c2958dd245c2199d052b1bc881ac11d20a56371100ea2c6464ac6ca23606c8686958de446d4430d0d2b1b888c2606035a56379114610c14b4ac6e2204c660686958de4409a914c0d2b1ba88c40918a6a5637911308733454ac6ea220c0e60ca958de440c218c5352b1ba8898438ba2a5637910308591654ac6d12303a94e51158daa40a2e299822b1ba88d42045664563791182148ae18ac6d422e1a145d1158da24102e29d822b1b,0x1108c1d3625636511b03646454ac6ea234a0115c2958dc446d0530b152b1bc8818d82322a5637511a022e7014ac6ca2043a8cc42958de4469a919c052b1b88812e23414a563791026a46b014ac6ca201c331652958de4409a90ec052b1b288035919a0a5637111b0a207494ac6f1230a460d43158d9440d60858a52b1bc881ac11d20a5637911858056614ac6ca23606c8e82958de446d4431d052b1b888da0a63a0a56375112822bd014ac6e22063a8ac88958d944006e8cd112b1b,0xdd818cd112b1b135019b0a5637708667414ac6c6b047482958d83a8b19192b1bd81b21a1a5637b510c3434ac6f098180d6958dd1843052d2b1b131981a1a563626a453034ac6c0c64668a958d8c668e9152b1b021d18a6a5636019a306d4ac6c6304748a958d898874c152b1bc40918a6a5637308733454ac6e0c0e60ca958d8c218c5352b1b98438ba2a5636308591654ac6c0c6c6688958dd1310c5312b1bc21a03a62563781b0066c4ac6e8c662e88958d8c6c0e9112b1b,0xe9a919c052b1b12e23414a563626a46b014ac6c1c331652958d89a90ec052b1bd2d19980a5637a50056614ac6f4028ae12958de940119a52b1b98601994a563628d296214ac6c0d646682958dec2881d252b1bc2918350c5636358216294ac6c6b047482958de160159852b1bd81b23a0a5637b510c7414ac6f68298e82958dca08af4052b1b18ea2b2225637b03633444ac6f6a0c6688958de80115c352b1bda030ba2a563631a23a444ac6c5385cc88958d806e8cd112b1b,
0xaa409862c4352b1b54814e81c22a56375118842314d8ac6d4226c21668a958daa441b02c1952b1bc88190858a6c563751130509745cac6ca23606c8cd0958de446d44319a12b1ba88d280456625637911a0148ae14ac6e223682985d0958de440c6c11d212b1b88818ea2c6425637b510c6454ac6f40291598958d8c6c11d052b1bd01173222563631d458c14ac6f606c8c8a958de94022b852b1bda0a6162a563631b046454ac6f4045ce02958d8875198852b1b,0x2a11a50206694ac6d122102e7602958dac44c002eca52b1b448034a5d80a5636a11849407494ac6d12309480f42958da240d61118a52b1b508125c1d20a5636b1184023a694ac6d1200c657602958da8409452ce112b1b4c8c34a01d0a5636a11b41097454ac6d12043a87602958da2400652f5112b1b448105c5d80a5636a118194074c4ac6d12361298e82958daa403ac0e1152b1b5081a1781a2256368900630bb054ac6d5206831660a958da840988cc5352b1b,0x1128a59c225637869403a14ac6f68212e8a958d88750ec052b1b00ca5ea22563620b8bb014ac6f03280e98958dec2531d052b1b07581c22a5636342f03444ac6c0c653606958d8945c4c0d2b1bc2680835a56374698114b4ac6c5d0c0686958d818c2ec152b1b1a0c5982a56362623314d4ac6c4c31621a958d8a740e1152b1bc42118a6c56373610b3454ac6e0d8160ca958d8c842c5362b1b98284ba2e5636a90251733014ac6d12342050ec2958daa40805d9c252b1b,0x8a7581c052b1b1742e022a5636063297444ac6f0865019a958ded04a4b152b1b14eb0322256362e85c1414ac6c43b50c42958de9b521c052b1b12ec4414a563626d48b014ac6e1d83c252958d8945ccc052b1bd08143b0a5636201767094ac6f4a040cd2958dc205cec052b1b98005d94a56360694bb014ac6f09280e92958de12901e852b1b1ac22314a563624b83a414ac6f080474d2958d818ca5d112b1b128b8b80a5637b41297414ac6c5d0b0688958d818caec052b1b,0x1a88982871a1d5637611a0073151aac6e223040e62c3558da844d844cd06ab1b54883609830d563791032123149aac6ea2260a62e83558dd84418464546ab1bc881908c8b0d563689184c53941aac6e22045840e93558dd240988c1a86ab1b448c21ca3a0d563709106204751aac6ea202d00ccc3558da24018ca5d812b1b548128b8b3025636a11843280e94ac6d520032e1998958da846d04a4ba12b1b54814eb038425636b102e85c0684ac6c4a2e2c88958d8065c33852b1b,0x382123149aac6e610a7a83558d8d814c586ab1b1b42b380d56363085e111aac6f610bc143558de2109052eab1b9b0851a1d563706c0a063aac6c64218297558dc1842454eab1b190848b1d563781853946aac6c6846111d558d885081d3aab1b1a1181535563701204756aac6f01082d4d558dd844184219caab1b9501b086305556366a03610b222aac6d5201d844c19558daa441b029886ab1b50883685660d56372910618b811aac6ca2210860ec3558d9a86101c1a86ab1b,0xc1842c856ab1b842183b0d5637840706a1aac6e60a1c687558de801cc546ab1bc10398b0d563736113341aac6e0d8260c3558d8c848c526ab1b98298ba0d563706119151aac6c642322c3558de1314e506ab1b116103a4d5636262306a1aac6f08728e83558dc18811d46ab1b0b403330d56370843074caac6e6c214e83558dcc1439d06ab1b830858a8d56363210b161aac6f10846299558dcd814cd12ab1b190318a65563730471744aac6e0c0b22a9558d8c8164592ab1b,0x1348c3400b50d5636510062a4741aac6f5206a218d03558dea401742c446ab1bd4817085850d563791030503b09aac6f120610c7503558d9c408064cd86ab1bc48c0431d40d56365103099d301aac6ca200533a443558dd446210918a6ab1b5089b08533455636a9106c0a60caac6f22064218c53558dd444c1438ba2ab1bb0883085915556379103210b22caac6e6c214c8b558d8c8431836ab1b19085912d56378842460daac6e0d814c43558dcc1438b16ab1b,
0x402b46689558d8c218ea06ab1b00ad18a65563634c31881aac6c0d0ba223558d8da074a06ab1b03185581d56363110ca83aac6c6a464217558d81b43022eab1b00e86889d563626845283aac6d42009a14e83558daa4097029886ab1bd48d4086340d5637a1005d0bc11aac6cd2043b04c43558dea401a119a86ab1bcc817423440d563671001d03b11aac6f4204d087503558da2401a14ec06ab1b548d8408384d5637891842306a1aac6d5205d027083558dc24680811d46ab1b,0x8ba118a12ab1b00e85d0a5563621d82621aac6c0d08cd43558d8ba11a206ab1b00e81d88d563626843a81aac6f4b826603558de84041d86ab1bd0608384d5637a8123281aac6f42008ea3558dea3005a86ab1b03429d80d5637b0810709aac6f08460d43558d8ba04e106ab1bd01023a8d5637868016a1aac6c0c614e0b558d8c4431a16ab1b00e8588ad56362e843284aac6c0c627603558d8d200ea26ab1b03419950d563621c23a81aac6c0983c6a3558d89a074a06ab1b,0x144803195580b5636a102514a3846ac6f2228c818298d58de24007534451ab1bd08134a2940b5636510015743446ac6d12041715602d58da2461a0284a5ab1ba481a1d4440b563789006b0d1116ac6cc206d60a502d58da24018c29d82ab1bc48188863a855636a9035232621aac6e5400da18c23558de640ba118c42ab1bc4800e85d1155637a1026843a50aac6c62218e85558d81b43182aab1b174231815563626843a42aac6c0c614e89558d8d48c9832ab1b,0x44d8c050ad58de13504155ab1b174a4142356360632ab016ac6c4a294708d58dd19030531ab1b00ea688a35636269452816ac6c02ae8688d58d882e2ac05ab1bc3405094b5636343a88816ac6c0d61a222d58d8dac14a05ab1b548128b9180b5637511a5080661aac6ec2341840d13558dcc44a308ca06ab1ba48d8810388d563749188c206a1aac6d1200d295602d58dc440d1611826ab1b888196a0330d5636a90340868696ac6e1204b888c23558dc440cb511906ab1b,0x1d08134a452835636251714446ac6e8d30281ad58d89b194109ab1b134a452135636063295446ac6f09a02852d58d89b194205ab1bc26a0d08b563621da84216ac6c0d291942d58d83a0c22a5ab1b00eb0588b563626948a816ac6c4a2e4602d58de94201986ab1bd0610344d563728c23281aac6f62040e23558de23081a86ab1b034a5580b563634584609aac6c65a80cc3558d8d021a1a5ab1b12e22308d563632d44641aac6c0c652a0ad58d8945c5405ab1b,0x1c0d02bc8c56360ac2e644aac6d12041714e88558d9640d2e18c08ab1b98883116321556371100ad458c1cac6cc200d284ee3158da6451a1085c62b1b8c81b522540c563671036118aa98ac6f4230d4862a3158de840d290ea062b1b508106899a0d5636b1020195661aac6d62040328cd3558da8440344cd06ab1b888105da320d563751002d29621aac6d1200c652ac0d58daa40945c5181ab1b548c2ec0a0635636a11469814296ac6e6204d8ca0a0d58de84613506829ab1b,0xe06902b5a2b1b136a131095636265868292ac6c6970d102558d8d06622a4ab1b03581d889563636b03a812ac6c41727602558de80541d84ab1bd06aa3a09563700d53b012ac6f41408ea2558de184a1a84ab1b015d19a0c563784a107498ac6c69822c53158d8d488ea062b1bc2902bc8c5637a52056b18ac6c02ae8e83158d882e29c14ab1bb06853a3156370622b284aac6f03480f2b158d82b5159132b1b00ca9ea0c563620a53384aac6ec18ace88558d83a88ea062b1b,0x96403b512a062b1b38800ea1d88c56366100ed43a818ac6ca2360ac6683158de4460a8819a62b1b2881aa10b14c563791032a23a418ac6cc2341402ea3158d9a461a805a862b1b28800aba3344563689020b8a7602ac6d423032841d3158da2458342b3a0ab1b2c81a5c31881563709181a40af28ac6e22015a8b191958d882e29d10ab1b1a5c3181156370622c642aac6c15a8b183958d8055d19162b1bc0ca1066c563760d0acc52ac6c6970c508558dc188b1a06ab1b,
0x1c34a30509563625d828292ac6c5d28d102558d80750ec462b1b134a1d4095636251533818ac6ec0320e93158dd98645d062b1b940c99a0c5636251ae6418ac6f50282d43158d81a54ec04ab1bc251835095636358146292ac6c4d447502558de82811d44ab1bc3502b50956360632a7442ac6c4a294f03158dd98629d062b1bd01a03aa15636295856468ac6d1200c654e88558da84598628b162b1bc4814ca334215637091a03408d52ac6cc204da80d53158d96408760b0a62b1b,0xa240845c9c06ab1b448d08d53a0c563731128c2b2818ac6e2204c35ac83158dc24623501a86ab1b448034a53a0c5636890358426298ac6d623081074d3158dc24682901d462b1bc48c2520358c56368900632a7602ac6d4204a294ce1158de24606518350ab1b508b30c51744563709021d447502ac6e123406811d4558dd440a56173222b1b128a532345637819460e22ac6c43a88e84558d8a56173062b1b031953a2156376618a2c58ac6c5328cd08558de80d02354ab1b,0x2890063294e0aac6d5204a2e29c0558da845986853a0ab1b98894622b2845637091a03480ea8ac6e22062b51591158d8945c5310ab1b94622b2145636315a8ac18ac6c0c652989558dd98685314ab1b94622b40c5637a03480d58ac6c4bb10853158dc1b00eaa62b1b00eb0388d56362e9486818ac6c4a2e4e02558dd98689d04ab1b94615940c5636261ad6418ac6c50b4ac42558d81a529c06ab1b1aa823149563626103aa92ac6f41480ea3158de1ac01a84ab1b,0x1348c358016a1563784a460e22ac6c5d604e02558d8d0605ca8ab1bc3580171156360694a7442ac6f61284198558de161083b0ab1b1758132215636341816ac2ac6f414811aa558dec250842cab1bc25230519563625c4282b2ac6c5d605086558d8d06062acab1bd05204a99563786b002a32ac6e8884629c558de0848c1b8ab1bb8290ba3156363213086e2ac6ec00b82ac558de08474198ab1bc48c25230711563709026a447422ac6ce204c202ed4558d9a461ac00b88ab1b,0x6102e4e88558dca30b1908ab1bd40b01711563625032ae12ac6c4a0651d2558dca0689d04ab1b9461634095636251768c12ac6c4a0654c6558de8350842cab1bb30d11a19563708172b032ac6e51858506558d8986b610cab1bd46a015195636891a102a0e52ac6d422cc34458a558da244206a9c14ab1b58898040b9695637091a11408d52ac6d1200d294ec0558daa46c2508384ab1bc48c252306a1563689025c428c52ac6d5205d604e10558dc246829023a8ab1b,0x65188b184558d9a40876a1310ab1bcc8c34a460a1563699025d885052ac6f3205d291a20558d9a403a0cc454ab1b38800eb03b115637a10269487502ac6f0d291844558d8ba523408ab1b0741989515636269487422ac6c03a609d8558de174210b0ab1b174c42a2156360e8330ac2ac6c03ac0ea8558daa40945c9980ab1b5881281956615636a91a0d420e12ac6d422cc3445d0558da244205c9d80ab1b888130d6c6415637291a8d402d42ac6c4a2e4c88558de83508330ab1b,0x1b9044803194a7605636720a90251714cc0ac6ee4152360650838558dea862460652306a2b1bb88508b30d0a2e856366a19902e948c620ac6ee821234069023a958dcc84440c56a2c642b1b548128b8a644563789181948c1c4ac6f3205d2918c0958dcc44a31163212b1b88818ad458c15636890063294e88ac6d52360650833158da84598685162ab1bcc8174a46284563731128c458d02ac6e12340690235558d8ba52310a2b1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf3 : Safe 3 [3968,2144,2072,2054,1104,1064,584,545] :=
  runRoot_sound 3 (pr := [0x4400000022000000110000000880000004400000022000000110000000804000000220000001100000008800000044000000200100000008800000044000000220000001100000008800000040002000000110000000880000004400000020002000000110000000844000030010000000800000118080042002003,0x21000000088000000440000002200000011000000088000000440000002200000011000000088000000440000002200000010400000022000000110000000880000004400000022000000110000000804000000220000001]) (cr := [0x29902cd88a214ac6d3205c348682958da246a4601e852b1bd08d42103a4c5636b11708233414ac6f420213066d3158daa46b00a19852b1b4c8c26d4c22a56369902e1a19414ac6d622e1087282958dac419700e9112b1b448188b0b82a563699184daca414ac6d3205c318688958da24506601d852b1b44832815cc0a56368903114d7044ac6cb230a74870a958de646151184362b1b508c21803a6a5636a91818306654ac6d620cc04748a958da24610901d952b1b,0x3842233454ac6f40290cca958de220d84352b1bc70866a2a563788c087654ac6f0c210e9a958de806219952b1b188166a6256362e1a13444ac6c58062cd8958d8a0685d312b1bc08d853625637868703444ac6c52351a18958dd1b1025312b1bc21a03a62563629d406644ac6ee0446688958d9b808e9112b1b4c8170d0c22a5636a90299a80e14ac6d622e1088c8a958dac4197011d052b1b2c8c0ed40b0a5636991869481a14ac6cb201d80d652958da6469881a5052b1b,0xe12901e852b1b120c1d34a56372e023a414ac6f09480ec2958de136a61152b1b170d0ca0a5637708439414ac6ccb807488958d8c4585c152b1bc26d6520a56362e18c3444ac6e83300ec2958d9940ae6052b1b188a6b822563786d4ca444ac6c51a1868c958de06501d312b1ba2119ca0a563630b0d7014ac6f0a74870a958de151184362b1bc21803a6a5637818306654ac6ccc04748a958de10901d952b1bc46120c6a5637a214c385cac6f0d810cca958ded8431d152b1b,0x14c8170d0c3425636a11843280e94ac6d52053350198958dac45c21119a12b1b58832e023a42563689031161ae04ac6c5c34308a958d8a66a03852b1bb8422322a563665c047414ac6f09b53282958de10ca03352b1bb84223a0a563665c046454ac6c622c3588958de076a05852b1bc34a40d0a56360ec06b294ac6f4c40d282958d8b36228852b1b170d21a0a5637a91807a14ac6f50840e93158ddc208cd052b1b084c19b4c5637ac0286614ac6c69a99a82958de12501d252b1b,0xabb12c5122b1bc8ec2506c5637b44293858ac6f6850cc1b158de5b085d162b1b536258a2c5636b1c21d458ac6d61842e9b158d96401a2b8d062b1b988d84543a4c5636b21b05606698ac6e623088074d3158dac8e560ce9062b1b4c8ab0c20a4c5637591b5426a418ac6d1202c052ee3158dac42c060e9a62b1b4c8c8ec2506c5637191b44293858ac6e5236850cc1b158da2465b085d162b1b588536258a2c5636890b1c21d458ac6d62161842e9b158da646136a65212b1b,0x23210c14aaec6e0c2122a55d8d8c842458abb1b4c85888360655636a10b41010f1aac6d521680621c3558de844c108452eab1ba48d0a07681d563699015c342688ac6d6436055819b158d9c462acc5d022b1bc84da9a0c5637b58102e98ac6f5811ce83158de08421da62b1bd8156035c56378ab31a038ac6c0d15c683158dec22a1d262b1bd82b0334c563784403a698ac6f2b067483158d8570d0d062b1b5b585d00c5636062ae3448ac6c2a34268d158dec0aa1d322b1b,0x359184436109aac6e9234286ce03558daa46500c1986ab1ba48d0a1ab80d5636890b1c219a8aac6f422608421d3558dd2468503b382ab1b5888360655637310810e5aac6d680621c3558dcc108452eab1bd0a07681d56378488ad41aec6f08b00e93558de0b101d86ab1b426203b0d563632d00661aac6d6384328d558de85039c1aab1b5841b084d56373218e941aac6e60810ec3558dac0621d86ab1bc10843b0d56378842414aaec6e6c2146855d8dc1b02818abb1b,0x118aa0333556361110d706aac6c4288ae0d558de646810a41d2ab1bc48d3214e6255637711a0445644aac6f5234c852589558dea468320418eab1b448cb610ca1d5637711a0445303aac6d523280520c7558de2462108458eab1b4c80b0d21a0d5637491a10807a1aac6f42340840e93558ddc46810acc06ab1b548ca014330d563789188420761aac6cb236850b063558dc646d10a6606ab1b58858421ca0d5636a9194c29621aac6f3230c8422c3558dc646d02029c6ab1b,
0xe81081d26ab1bd0215980d563794028661aac6f10840ec3558d819698c06ab1b1a2c2304d563632d40661aac6c6810d0d29d8d853115886ab1b11622b80d5637a1c85c0caac6f68853303558de8110cc16ab1bca614b10d563786421161aac6f0390c219558dec5032e12ab1bcb6063a25563794030661aac6f10810ec9558de19098426ab1bd10bb420d5637a640e621aac6d08467283558de405c0e86ab1bc10843b0d563604c8ca46aac6c6888161d558d8d0a1183aab1b,0x54232a200cd3158ddc46a10acc062b1b548ca814330c5637a9030561621aac6eb2303909843558dc646d10a61c2ab1bd48d06408665563689196c218e8aac6ee234088acc1558daa46500a4332ab1bc48c421087655637b4429846aac6f2d84318b558de81115912ab1bc4210872d563781c84c0caac6f41903843558de81115c06ab1bca014870d5637a0c81063aac6f2d843287558de81114c0eab1bca014831d563788421163aac6c2c348683558de84201e86ab1b,0x2151a4341cac6f4a100f42558daa20ce504ab1bca8143d095637a84207612ac6c0cae8683158de42501d262b1b420c1d34c563790a407618ac6f05480e63158d818aba5062b1b0a8d0ca0e5637a84439852ac6c2c2c2e0a558d8c5521c162b1b031566a0c56361518c344cac6c2c29ae08558d8c5515c062b1b4c80a8d0c22e5636890a88467052ac6d44062ae1583158d9640574c30a62b1b2c843603594c563699015d88a218ac6eb205cb11603158da64054690d072b1b,0x708807652558de5600e106ab1b0b4a4310d5637855607a12ac6d12321353303558dac42c200e9a62b1b9888ae01d20c563689016948621aac6f12308a90e63558d964018aba1a22b1b4c80a8d0c346563659015d300652ac6d1215108ce50558da24058586b80ab1bc4818aa457045636151a1845cac6d5108ce0a558d8c5522b122b1b03157422c563615d3006c2ac6d5108ce88558d858586b10ab1bd06540b09563706430b292ac6c2bb51842558d8b96a3404ab1b,0x3909480e52ac6f21250296558dec152068cab1b4241853595637958058432ac6f212902c6558de1558018cab1ba34420a715637b054406e2ac6c58a5088c5d8da164c2918ab1bb10060ab17637a84250662ac6f12340a901d8558d9c4611005db0ab1b3888ae00ba21563789034548ac42ac6d3202b868650558dac862ac01c22ab1bc481a1548705563606855d052ac6f58110e03558de2ac01912ab1b0b11616255636b4a40981aac6c59962203558d81a2ba504ab1b,0x564315601591158da240588b0d622b1bd6044562156378ab00ac18ac6d32321a52068558da642d31034a0ab1bac8166588b015636153a602c2ac6c5390c2e8558dad3103510ab1bc85d481a15636590068ae8682ac6d423212501d2558dc246c15203d0ab1b508424183a695636b21958057082ac6d123212901d8558dea4615580330ab1bd82a407315636848307692ac6f2b00ae02558de15580384ab1b0345742295637909280cd2ac6d09060cda558de56015910ab1b,0x272099015c3430d0ac6ce41322a1a6201b158ddc8ac862ac02b842b1b590c481a1548ae0563659006855d08aac6cb202a74c01b158ddc46b0222b80ab1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf4 : Safe 3 [3968,2144,2072,2054,1104,1064,584,517] :=
  runRoot_sound 3 (pr := [0x4400000022000000108000800c400040060200020031000100188000800c0000040060000020030000010018100000008800000044000000222010009100800488040020400040062000200300200000011000000088000800c40004006046020010100010018008000000420002003023010008000008c04002,0x840004006200020031000000088000000440000002200000011000000088000000440004006200020031000100188000800c1000100188000800c4000400608000800c200000011000000088000000440000002200000011000100188000800c200020030400040062000200310001001804000000220000001,0x110000000880000004400000022000000110000000880000004400000022000000110000000880000004400000022000000110000000800004006000020030000100180000800c000040060000200308000800c4000400620002003]) (cr := [0x2b117081474146c6d62061220ed28d8da240a468ab054b1b888d46c8c62a3637611ac1010d546c6d622e1084e888d8dac4098109db11b1ba88d6040872a3637111a8d9474146c6e523580181aa8d8de445c0231d111b1b588181883b623636a91ac00a0e546c6e22351b232868d8dd440d46443951b1bb88d4422342a36372a030860cab46c6e2206a16318a8d8d964614c011d54b1b448c299b262a9637a91a810c68546c6d620e802ac8aa58d9a4614cc8b154b1b,0x46308c1aaa58d8850cc8956b1bd46c8ba223637ac0110ec46c6f580521a88d8ddc0285d111b1b13038356236360685076c46c6f03a80a98a58deb00213b11b1bd600456a236360e58066c52c6ee0428e888d8d8c0851db11b1bc88b8050c62a3636b11708428c546c6d620610c41da8d8dac40b00c62ad1b1b98816018ca9a3637911700a194346c6d622e10852868d8dac40c21885ad1b1b88816058ea1a3636a902e0364e146c6e620580695a28d8de445c0291d051b1b,0xea3651d051b1bd600606aa36377008c74446c6c60620ed88d8deb00283951b1bc36463a2236362818c4ec46c6c503195a88d8dd03531a111b1ba310ab82236362858eac446c6f51b232868d8deb04043a91b1bb84223a1236363086076a46c6f580521c48d8dea3631d091b1bd6006075236377010c74246c6c40708ed48d8deb0022b891b1b136463a2a36362608c62d46c6c403195aa8d8de01431d151b1bc210a3a2a36362658ba2546c6c63100ceaa58d8c42d98354b1b,0x188816058eac23637700a18c546c6ee108518a8d8d8c21883b51b1b16018c55a36362c03195346c6ee01432868d8ddc210a50d1b1b184310b5a36362c0b1d4346c6c5c06c9c28d8d8b00d2b451b1bb80523a0a36377081474146c6c61220ed28d8d8a468ab054b1bc2ab3320c563785c80ac98ac6f0aa005d3158de194019a62b1bc10c2334c56379502c6418ac6f50a005e3158dea36463151b1bd608086aa36377084274446c6c4c084ed88d8deb02043951b1b,0x3291b58298c14ac6e6226a084e888d8dac86360099154b1b848d81a63a225637511a2008ae546c6e9236a219582958dca40c6e119112b1b9889810a3a2a3636691b0a6c8434ac6e223053030568d8dc4405319850d1b1b990c6cd2821a563759181c2640d52c6eb234181c84a8d8dca46d0530b152b1b95018e82322a56373113021474546c6e22351b231d08d8dac40b00c62751b1b98816018cad23637911700a18e846c6d622e10851d08d8dac40c21883b51b1b,0x1d8536421a5637a2a010e546c6e6a088e848d8de360159094b1b014c63a2a363602b8e62546c6c6a608c8a958de300559154b1b026a63a123637a5008ae246c6f4a0111d48d8dcc3021ca91b1b94117381236373102660d4ac6e2c0119ca8d8de501d33151b1b03434ba2256360686878c4ac6c0d4c05d8958d8d4d819112b1b1a103336256363085616c46c6cd23407501c2958dc64682e230a52b1bcc882ea4098a563669101c331294ac6ce426a407602958d9a46c29b23052b1b,0x19889a82147423636b218d802ac852c6c6a6c1182958dcd410a3151b1bc6c01560a9637a03a80e14ac6f41711852958dc175204c52b1b80e19894a563735203b014ac6f454015c28d8de8a8023a51b1b8b0c0394a36373501474146c6e01320ed28d8dec29b23052b1bdac14c60a56373504274446c6f1b004c8aa58dec21b1d052b1bda90656225636353446444ac6f1a02ac88a58dec0d31d112b1bd1004572a3637b510cac14ac6c63708c88958dcc0851d151b1b,0x18b018872a363710da1cc546c6d4200534ae828d8da8468a8043b11b1bd089a808ba2236373110058476946c6d42005a52e888d8daa46880a43951b1b508d1010876a3637a11300a174546c6f246218dce0a8d8da8400a685d151b1b548115c0b12a3636a9014d8870546c6d6231133a08aa58dd84013445d151b1bd0802688b16a3636891a11a1ac55ac6f52340152e0a8d8dac409b1744151b1b348d853646425637511a2a0115c46c6e5236b0530b0958dea40d4d823212b1b,
0xc580384ad1b1bc22044b5a3636029a52c546c6c4540c5d88d8dc58021eb11b1bc22043b623636029a574146c6f454021d88d8dcd4045d111b1b802c23b4a363602d2974446c6f440521ca8d8de880843b51b1b98050ba2a363710c6e70546c6c0534a6868d8de8a8c0b951b1b8a8c7382a363700588d2b46c6c05342e8a8d8de8a8043951b1b9a810ba1236378404476a46c6c09a52e848d8de940a43891b1bd281087523637281a174246c6e600e0e548d8d8534c5e151b1b,0x4c206862d991558dd840d0c43066ab1b508886d0acc5363749184288634aac6d6220d815658dad04043ca9b1b5a0188715363784300672aac6f08468c15558de108cc88aab1b076113055963706c0a622a6c6e0da159854d8dc1862e04a9b1b508014d297423636a91a2a0521c46c6d4234540843a8d8de844d4050ba11b1b5488b007072a3636b21844088ed46c6e6a02858a8d8dc580383b11b1bc2204476a3637a2a0522346c6f454084568d8dcd4050d0d1b1b,0x3a500a0ec46c6e50314e888d8de940343511b1b034a53a2236362018aae546c6c403151da8d8dc03429d151b1b83116342a363620b8e8c546c6c09a52a868d8de942043951b1bd4422342a3637a50210d546c6c09a14e8a8d8d8970298951b1bd4086342a363605d0bc1546c6d4225034298a8d8dc444a111a3151b1b50802694a62a3637111a50810ec46c6e6225188ad088d8dca46945043511b1b508026953a0a3636a11a500a0ec46c6d42250314e888d8dd846940343511b1b,0x206a664c152c6f1940ac88958d85a8c6b111b1b035313c0a96362cd843414ac6f18058c8a958d85a8363191b1b03533221a96379098182b46c6f1134a086958d89489a90d2b1b34803533260a96373218ca056444ac6e2202d4635888d8da840134a53a11b1b58812818aae23636b102503151d46c6d422503429d08d8dcc44a31163411b1b888128b8e8c23637281a14c546c6e5188b1848d8d8134a53151b1bd28408762363728c4568446c6f4a2821a88d8d8134a9d051b1b,0x1591b88d60442ae036377233218c540b190ac6dea0d230b0aa017158dc640b3644422ab1bb88d60442ac436373218c540b182ac6cd23614ab210d58dd846c2188066ab1bb88d6044570236373218c5408c8aac6e923610a2039558deb0222b111b1bc62a0460d5637b0a559016ac6f58110e0a8d8de31501912ab1bd842a870d563669006a664c852c6ec23610c02b2958dc640b36221a12b1b990c6502c642563711016a31b1846c6c59b1108a958de328163052b1b,0x1990348d852ac8c85637711291858721032ac6ee42123610a2207558d9c84640b36444342b1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf5 : Safe 3 [3968,2144,2072,2054,1104,1064,584,324] :=
  runRoot_sound 3 (pr := [0x2012001001822010009100800488040024402001220100084800400624002003023010008440000022200000111000000888000004440000022200000111000000918080040000000002002003000800800c004004006002002003001001001800800800c00000480040060000000000033301099980842402001,0x408800800c2200200309000800c480040060480040060480040061200100189000800c024002003]) (cr := [0xe10c01d2aab1bc0c183315563666023a42aac6f08480ec5558d82340ac3aab1b044d15235563628c42666aac6c0d0c4c1d558dd0218ca1aab1b0442ab83556378811314d52c6f118a728aa58de20141d954b1bc04283a6a963670c5474552c6f1133c50aa58d8c408b532ab1b18885d42556378423214caac6c60217919558de9b025a12ab1bd408594255637842e8284aac6f03805619558de1480e232ab1bc21013a65563781182664aac6f52368c89558dea70ce112ab1b,0x8c3489826ab1b14680b58d5637a8123281aac6c6222ae03558d8d318b506ab1bc24013a4d563634c02661aac6f5d042d03558deb30ce106ab1bc21083b0d5637853a4581aac6f0b0ec819558de9b031a06ab1b33009d2255637842427a5aac6f0ba65083558de1300ac26ab1bc0cd9310d5637ae834281aac6f500c6509558de10841d86ab1bc0e315c255637803b210caac6f03364e89558ded8185a12ab1bc06319425563781210764aac6f0a748705558de13102c2aab1b,0x351042d30a446ac6e2205c16a602d58d964614e911c2ab1b4c8c26202b0d5636a11843004e9aac6d52303060999558dca469b030b42ab1bd48d408632855636891842420ecaac6f080ec819558de060d9086ab1bd360616155637a810c642aac6ccc028e83558de14e9111aab1bc2180266d5637a810c681aac6ccc028c8b558de10908396ab1bc21802a5d563781830463aac6f4d818507558dea0430a0eab1b3300a521d563784242163aac6c68364603558d8d4609986ab1b,0x2304753056ac6c6394868ad58d8d1102535ab1b1085a0a6b56360c4360656ac6c428622cad58ddc4050531ab1b170509a235637a8c1106c6ac6c60142f19558d8981c0ab1ab1b0342315635637a9080b0c6ac6f0b481118d58dea3200cb1ab1ba32201b2356360e0318ac6ac6f52053108d58de440b8290d05ab1ba881a8c8330d563751030ca4609aac6ee2351046503558dcc405808cda54b1b8881a85a320d5636511703943446ac6f2205c118688d58de44518230531ab1b,0xe0808e9a54b1b9a805c40d563634541621aac6ee0729282d58d8b8286505ab1bb3630142b5636459a0a816ac6c5c11c60ad58ddc0e50d11ab1b170461a2356374608c14c6ac6c85a61488d58d8b82d4c05ab1bc0e561a2356362858c3446ac6f0c1180d8d58ddd0ea2205ab1b1429a980b5637703a43426ac6c6a218684d58dea30301a9ab1ba30860a53563644d30a426ac6c5c0ea604d58d89b232915ab1b182861a2b56362608c06d6ac6c60a1829ad58dcd8ca0a15ab1b,0x1888d4608c06b5637911460a18296ac6e622cd8ca0a0d58dd4410a698521ab1b88817047530356362e0a18456ac6e8c14301ad58dd9b194109ab1b214d30a0b5637703948456ac6f51823052d58dd9b194205ab1b214d3022b56362e08ea446ac6c53a21852d58dd1a220585ab1b07418454b5637a52058816ac6c59911442d58d8b8290d05ab1b1a8c8330d563630ca4609aac6f51046503558d85808cda54b1b1a85a320d563770ca43416ac6f0b100e13558de11501986ab1b,0x221ca3d452ac6c6880729a558d8216cc594ab1b18c023aa956378e4217458ac6c42b3c2ca558ddc404c5322b1b170459a245637a808874c8ac6f58010ca9558d8c0625ab22b1bb80459a2456360628336c8ac6c62107299558de1680e230ab1ba0e013b215637a82057142ac6c62808cd9558d8c700e2b0ab1b348174c0350d563659029d00d11aac6cb231da89503158d96453a61a206ab1b388da80ec40c563659029d82c21aac6ca22e07290d0d58de440b82861a1ab1b,0xdc0e51d062b1b170463a0c5637703007542ac6e9c318d0d158d9940cea10ab1b148c5382c563741ca3d442ac6c508c7a83158dd06019d50ab1bb8633340c563740c63284aac6c518aae03158ddc0e50d0e2b1b170461a1c5637419807622ac6ccc067284558d8a4635c0a2b1bb81d19a145636350633428ac6e8d0066c4558deb8185d0a2b1bd40319a1456363506c642cac6c4d94748a558d8c118cd162b1b182318a6c5636318057152ac6f008c668b158d8c1674c14ab1b,
0xa240a462ab822b1b17046322c5637419804e52ac6e9c319985158ddc02319162b1b3301738115637703946458ac6f506015a8558ddc0231d062b1b3281ab42156362918aac48ac6e8d100ec2558dea3402c44ab1bd36a2540956362e9408b12ac6f4a03b102558d8b320e884ab1b170519a0c5636281a27498ac6c5c04aca3158d8c32858a62b1bb80519a0c5636291957018ac6ee1946683158dd13009d84ab1bd4402b889563784404669aac6c69807152558d8d2855884ab1b,0x113646322d56363050c7452ac6c61290cab158de1084e514ab1b18239982d563631ca47452ac6c68880e9b158d8c6101d562b1b982c63a295636214331652ac6c53828c19558d8b8285d10ab1b17010b2a55636301a16ac2ac6f40087558558d81a10f2b0ab1bd48403865563785a4068c8ac6f51880629558d8c55019b22b1bb8109ca2156367502b8842ac6ca22e0728cd1158de440b82319a22b1b448a0cc027615637491a8300ae22ac6e9229c3199a1158de445c02319a22b1b,0x8a4689c06ab1bb86523a095637a89407112ac6f08a80cd3158de1004e9a62b1b9a815c4095636345456212ac6ee0728e88558d8b8231d10ab1bb81803a8c56376608c7462ac6cca067503158d8a4629c12ab1bc0e563a2156362858c7442ac6c5d300623558ddc1631d10ab1ba2109ea21563628d0a701aac6ee0729286558d8b828650cab1bb8421ca11563665c03a428ac6c52342e05558ddc0e91d08ab1b1a8863a115637ae10c7422ac6cca057304558d8d463590a2b1b,0x3a01832ac2ac6ca22e07291d0558de440b82863a0ab1bac8d468403155637111660b18e82ac6d622e1084e50558d9c419a815c40ab1b448148d0a70556362e0a18c52ac6ecc16318a558ddc2109c14ab1b33502b8115637703948c52ac6f51a100a9558ddc2109d10ab1b33502b4215636291a14c4aac6f51a10223558de9b522206ab1b07401d54c5637a5203881aac6c59910c43558d8b8291d04ab1b1601a328d563620cac6292ac6ee1027282558d8c204e5a4ab1b,0xea3081d28ab1b18690b1515637701233422ac6f5800acc4558d8c148cd14ab1b180d93329563600d2274d2ac6c4034acaa558de0148cd14ab1b0468ab8295636b611334532c6d10320eca658da03441d34cb1b58688ba2996378210175532c6d11808eaa658d8b828cd10ab1bd600833615637a80a074c2ac6f58050ca8558d8c0685ab0ab1bb80519a215637a00332ac2ac6c611066d8558deb05cca10ab1bd480139615637a814278c2ac6c5c288ca8558de80505ab0ab1b,0x3464407642ac6f51881628558d8c55021b1ab1b072c0436356360e01e8ac2ac6f5203b108558de440b82919a0ab1b5481701b26615636b10281a44e92ac6e62058069594558dd440c3290b14ab1bc88b805233415636890291a2ae02ac6c5c06c9c2558d8b00d2b44ab1bb80523a095637708147412ac6c61220ed2558d8a468ab10ab1b170521a195637a91807a22ac6f51840e94558ddc208cd08ab1b084c19b519637ac0286622ac6c5c246684558deb00819a8ab1b,0xd1a22058cab1b0741845595637a52058832ac6c59911446558d8a74198a8ab1ba34203b11563766c44d422ac6e8d0812e4558de84076214ab1b16621d11156360ec8462d2ac6c68880eca558d89b112854ab1bc02861a2b5637842143456ac6c4c88744a558d83b201d94ab1b1a2203b295636318409556ac6e60b1868ad58d89910c594ab1bd600883635637a80a114c6ac6f580520a8d58d8c0684ab1ab1bb80509a235637a00462ac6ac6c0d0a06d8d58dea3201cb0ab1b,0xdc2050d05ab1b184881b4b5636291a2b016ac6f0b280a12d58d8d2e01185ab1bd44a0188b5637845408696ac6c69881152d58de100529a5ab1b9a814c40b56362cc42a216ac6f51a1022a558de9b522214ab1b07401d5615637a52038852ac6c59910c4a558dd1a201d84ab1bd468058895637a6d44a812ac6c5d281162558de94076204ab1b16641d10956362e9864292ac6c5d301622558dedac12a04ab1b1a52055a15636341988a92ac6c5cb07442558d8a74c30a8ab1b,
0x38158072c2ac6f02028ed8558d9d4051d10ab1b2c814e9864295637911468880ec2ac6eb2351a102c4558dc6469b522540ab1bcc8174a408b156366900e8331152ac6ce434a407620558dd440b3221d10ab1ba344407295637a6d489422ac6c5d290264558d83a0cc4a8ab1bd2901d8115637a8d100ec2ac6f51a102a8558d8ba5202d0ab1b0741985615637a5203a842ac6e83940c68558d8b80d9185ab1b140d22a4b56362c034a516ac6c61948452d58ddc0290d05ab1b,0x8c1431916ab1bb82c6162556378050c645aac6e8842ce03558d8d428610eab1bc0c540729563770844642aac6ccd408e84558d8d443190aab1bc0ca057115637ae10c2c2aac6f50218c85558d9d00b9c08ab1b18286322d56363050c60daac6f00a18c8b558de10851916ab1b1a220386d56360c4366252ac6e60b1858b558d8d4285912ab1bd405086655637ae0a12c4aac6f50142c89558de046585b0ab1b0143833655637a844070caac6f02a815c8558de055023b0ab1b,0xac419a80a3a0ab1bd4050c60d5637708428c1aac6ccd40518a558deba223306ab1bb36444c0d56374e8b0d01aac6c1d805ad3158de9880b406ab1b1a852320d5636281ae4c98ac6f419005d3158ddc0291906ab1bb840a320d563630910669aac6f08a815c2558de115023a4ab1bc22c039495637840147692ac6e6a028e82558d8d4286306ab1bd7050c60d563770842701aac6ccd404e88558d8d4231912ab1bc0c4057295637ae08c2c4aac6f50118c89558d998051d14ab1b,0x1a0685e40c563630383aa98ac6ee2046295158d8b842cd0a2b1bd600433545637a810874a8ac6f10210f55158ddc042cd0a2b1b021c19b5456360e0a3a0d8ac6c60a1668b158de802219b62b1bc02843a6c5637a01486558ac6f00a1668b158dcd8ba0a162b1bd48403b0c563785a407118ac6f0a6809c3158dd191019b22b1bd462053145636315408cd8ac6c1cb00e1b158de440d4286322ab1bc88c0c540ae15637911ae0a1858aac6f22350143191558dac45c210a322ab1b,0x899074886ab1b18e523345563634440729aac6c42168c53558d8310d9832ab1b18c20475556373058c2e8aac6c42866459558ddc40518a62b1b17050b3445637ac0110cd8ac6f501421d3158deb00a432a2b1b180d096ac5637700a16688ac6f4008ccab158d81a1419b62b1bc0e098a6c56362c18b2858ac6c5c31611b158deb00219562b1b100c4b56c56376018b2858ac6f0c5e050b158ddc028c5262b1b14685d40c56362e18a6298ac6f50210f23158d803439aa62b1b,0xe0218cd152b1b185373222563626c8c748aac6c60a18cd1558d898231836ab1b18286314d5636309488caaac6f00a18cd1558d8c11ce982ab1b0429a3a0d563608576621aac6f01a18c85558dcd0e7410aab1b07642314d563634440761aac6c4d889423558de01430d0eab1bc210a1a1d563626443a21aac6c6315ce03558d8c1431d06ab1b130a6308d563784213941aac6c42ae6343558d89b28e906ab1b1a201ca4d563634403361aac6c6300ae23558de0118cd12ab1b,0xd108ce5052b1b14686b80a5637703a46684ac6c6a218cd0958de14c02b852b1bc0ca056625637ae10c2e84ac6f50218cd0958d8d46363212b1bb81d2322a563785300acc4ac6f50218e82958d9d00b99112b1b1a8c6c60a563629d066294ac6f5d08ce82958dd9b1135052b1ba74c34a0a5637a101e9414ac6c59887442958ddc0e91d052b1b1a8863a0a5637ae10c7414ac6cca057302958d8d46359112b1bc0eb19a225636308633454ac6f0300ae1a958ddc3185d112b1b,0x8ba602988ab1bb86866681563740d4c6508ac6c51a155c0558d8a16319162b1bb86866611563740d4c6428ac6e8842ce0a558d8bb2118a62b1b17622508c5637b6a44a818ac6eec8882e3158d8d8462aa62b1b17221d10c5637703948686ac6c5c1430d0d58de10ca03a52b1ba344403635637708446684ac6ccb808e90958d8a4686b812b1bb81ca1a2356362e08c3446ac6e83300ec2958d9940ae6052b1b148c6b822563781cac3446ac6c50b18688d58de06501d312b1b,
0x8b310ab10ab1bb81ca474156362e0a18e82ac6f51a100c5558dd982c63a0ab1bb84213941563666a057102ac6c523429c1558ddc0e519a22b1b1704633445637419804ec2ac6f506015c4558dd386333422b1bb8046334456362918aae08ac6ee0728f0a558dea0c02b50ab1bb80463a0c5636650356842ac6c5c315583158d8ba601a86ab1b14e80688d56378ed44a818ac6e9d30d103558ded40762062b1b14ec1610d563781cac6688ac6c50b18cd1158de065013a62b1b,0x99a814b812b1bb81ca46455637853280998ac6f51a10295158ddc02863a0ab1bb84214741563666a052d08ac6c52342ab1158d8a74c3214ab1ba344407615637a8d081622ac6f4da912a0558d8ba520458ab1b0741988a95637a5203b102ac6c59910e88558d8b82919a0ab1b1701b26615636281a44e92ac6c58069594558d8c3290b14ab1bb805233415636291a2ae02ac6ee1948cd0558de16501384ab1b1a5c026615637a89402e22ac6f08a8119a558d8d3101c54ab1b,0x9445c0e523342b1bc8817050c6685636a918532809c2ac6f2228d11019b158dd646a34205312b1b888b3058c2e85637911700a18cd0ac6d12052342ab8158d8b8286322ab1ba344406655637660b1858aac6ee0143191558ddc210a322ab1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf6 : Safe 3 [3968,2144,2072,2054,1104,1064,584,321] :=
  runRoot_sound 3 (pr := [0x104004006400200304800400640020031000800c09000800c80040060880400244020012201000840000022002003040020032001001808c00006400000120000009a2008c08004006400200301180800480000024000001200100182402001]) (cr := [0x1d08d0bc2d563626c58305aac6c0c627603558d88422f512ab1b034458c6d5637a118d784aac6f4011660b558d8c028ec26ab1b102c5d80d5636300b3329aac6f0da1ae03558de0142e506ab1b1a1784a0d563606315303aac6c42163607558d8134441aeab1b034588a5d563626c68303aac6c0c656605558d88462ec0aab1b02685835556360698b14aaac6f40296605558dd24018c4ec06ab1b59003441ca4d563672006883361aac6d4236826ac83558de240c620e506ab1b,0x38194074a8ac6f61298e84558d83ac0e10aab1b1a1781a14563669006315660aac6e92042162ec1558de84013445836ab1b51003458b14d5636891a11a1af0aac6f52340152cc1558dac409b174182ab1b10858ba255636068b160daac6f40152c89558d89b174112ab1b02688ba0d563604d11629aac6f4234358d558de802a5c06ab1b1362e880d563621d90621aac6c0d110ec3558de84686e0eab1b076504a0d56378899e941aac6c0c62ae03558d8842c5d12ab1b,0xec84a6314ab1b176501a2156361685e1418ac6c0ba20e52558d88b6830a4ab1bb36506a0956362e8b09412ac6e2d83c252558d818c55d062b1b12858ba215637b21297442ac6ee3160e83158d85a160d1a2b1b031899a2c56362508bd442ac6f64218e8a558ddc6219d062b1b17640ca215636063153438ac6c4a163606558de0b4044acab1b0b4381a1c56360532b3828ac6c4a317604558de14c01e2a2b1bb8cc0ba145637a810b9422ac6c03297a85158d882e2ec08ab1b,0x229d607014ac6c5d0b808a958d818ca5d112b1b128b8b80a5637b41297414ac6c5d0b0688958d818caec052b1b128a59c225637869403a14ac6f68212e8a958d88750ec052b1b8b610b3455637300a10e9aac6f431605d1558d984018c559a22b1ba4812858bb015636a11823280e98ac6d123642531d0558d9845c62c0ba22b1b2c81765019415636a101685e0688ac6c4a162e88558ddc62c0b162b1b17650182956361685e0458ac6c0c62ac8b158de08ca03362b1b,0xdd0c583a0ab1bc62a2b9815636063156688ac6c4a162ec0558de08ca03a62b1bd9094c7415637718b02e88ac6c5d940650558d85a1781a22b1b12858ba215637718b02c58ac6c5d94060a558d85a178414ab1b12e0a9303563785d102296ac6e10ae8290d58d818c54d11ab1b12858d80b563782d011296ac6c2d0e0688d58d818ca5d812b1b128b8b3025637843280e94ac6c032e1998958ded04a4ba12b1b14eb0384256362e85c0684ac6c4a2e2c88958d8065c33852b1b,0x1d4812e0a96605637a91853150198ac6cc22e862c0ba158d9640a76501942b1b591c62a2e708563606a62cc88ac6f054ca033158deca094962ab1b14eca0344563615d0b8282ac6f18a8b991158d8174443b0ab1bd2ec88941563615d311282ac6e6c887ac0558d897054b80ab1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf7 : Safe 3 [3968,2144,2072,2054,1104,1064,584,304] :=
  runRoot_sound 3 (pr := [0x10800800c400400622000031100001888080044404002200000110000008880800444040022202001]) (cr := [0x15088b610a668b6378903188841d96c6cc23431608ba2d8de246062204755b1bc2188a785b63634310419b6c6e2c1438b16d8da13221832db1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf8 : Safe 3 [3968,2144,2072,2054,1104,1064,584,292] :=
  runRoot_sound 3 (pr := [0x840000022000001100000088000004400200320010019000800c04000001200000090000004800000210010018800800c20010019000800c80040060400000120000009000000480000024002003000800800c400200320010019000800c0040040060020020030800000240000012000000900000048004006,0x410010018800800c40040064002003200100184400400640020032001001844004006400200320010018800400640020031200100189000800c2200000120010019000800c4400000222000001]) (cr := [0x22e9482838ac6c0c614e0b558d8c4431a16ab1b00e8588ad56362e8432858ac6d1200c654ec0558da840945299c22b1bc48c0ca306a15636a116618a2e88ac6e12043a88ea0558dc24680d023a8ab1ba8814ac2e64456360632a7442ac6ecc31458b158d8a6519a10ab1bd01a046a956360632ab032ac6c4a294707158dd1903052e2b1b00ea6889c5636269452832ac6c0c62760a558d8d200ea34ab1b034199529563621c23a852ac6c0983c6aa558d89a074a14ab1b,0x144803194a7055636a90251714e02ac6d422cc3429d0558dcc44a31159422b1b848d01a407545637110315a8ac88ac6c4a2e2988558dca311590a2b1b18ad4560c5636063294c4aac6ecc34298a558dca3115a062b1bd01a406ac56360632a7418ac6c4a294f08558dd98629d10ab1bd01a03a8c5636315856458ac6c02ae8e88558d882e29c14ab1bb06853a3156370622b2858ac6f03480f29558d82b51591a2b1b03194a81d5636251715032ac6c4d8c0507558de1350414eab1b,0x100e85d115563626843a50aac6d5204a2e2991158da246065210732b1bc8818ab047415637511a0445cc88ac6e22062b51630558d8c5582314ab1bd0222e60c5636251714c18ac6e5088af03158d8c56a2b10ab1b128a53234563781d420e98ac6c62a88e88558d8a5617310ab1b105c53a0c563632b047412ac6f0445cc89158d82b516318ab1b128b8a21c563786d4140b8ac6c4d8aa087158d89952290e2b1b108993a2956362113262d2ac6c62a08e8a558d8c44ce894ab1b,0xca31159422b1bd01a407545636315a8ac88ac6c0c654ec0558d8945299c22b1bc0ca306a156376618a2e88ac6c43a88ea0558de80d023a8ab1b14ac2e6445636015746688ac6c41714ec0558de065083a62b1bb06856741563634b863102ac6f034815e5158d82b5163232b1b03194ab035636251714606ac6f0bb02818d58dd1a6050a5ab1b136328283563784d41a0a6ac6c4d2914a0d58d818c29d82ab1b188863a85563635232621aac6c0da18c23558d8ba118c42ab1b,0x51200c6529d8158daa40945c53302b1b548d819420e1563789181948c1a8ac6d422cc3428ba158de640ba5231882b1b848d01a408ea5637110315a8b190ac6c4a2e2991158de065230712b1b174a46302563728c458c84ac6c62b51630558d818ca53a22b1bd819420cc5637661a1458aac6c5d2918a1158dca3116340ab1bd01a408d55636063294e0aac6c4a2e29c0558dd986853a0ab1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf9 : Safe 3 [3968,2144,2072,2054,1104,1064,584,289] :=
  runRoot_sound 3 (pr := [0x10800800c400400640020030800800c4000002200000110000008800000440040062002003]) (cr := [0x1d4812e0a94607637091b02a901e8ac6d643156015c2158dea4614ab00662b1b035316444763790865019aac6f581115c0558de2ac02b222b1bc843480e5563625c152a02ec6f15600e11558de14ab03d0ab1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf10 : Safe 3 [3968,2144,2072,2054,1104,1064,584,261] :=
  runRoot_sound 3 (pr := [0x42000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x4d200d4c5932258dea46d418820ccb1b348ca832805a963699015d3108d12c6ee2358110ab80d8dac862ac015644b1b848d1034811ab63615d31088b2c6f58110ab10d8de2ac01560cb1b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf11 : Safe 3 [3968,2144,2072,2054,1104,1064,580,546] :=
  runRoot_sound 3 (pr := [0x2646021301000880000004c8804260000100012301080000220108000110084000022010820000001323010980800440000002644021300000800011008400080800488c042402001000022010800011008400002201081918084c0400264402130000080000880421918084c040022220109000004888042444021,0x2002020010002201080080800400404002002020010202020011010100088000000440000002200000013230109808004400000026440213000008808080044040400200012301080009180842020200104000000220000001]) (cr := [0x116918d81a5237ad1810634a46ed1842296948dea31a0c0d291b18dd4881a52374902d233b014a46f5205b80ccc2948de846b4081d25291bc48c0da2b80a5237a116e0233414a46e6205d6c6402948dd645b8803531291bc4816905ea225237a11ad00874c4a46f422e368cc88948de845b802cd11291b988171b1902a5237490352f51014a46f4200d6c7412948dd240b462ec05291b3481b5a1910a523789185a0d7014a46f122e0297602948d9c40d73a4405291b,0xd06d1a10d291bb70109a1a52362ea6c2034a46c6a758086948d8b48cec05291b16e03330a5237ad0207494a46f0368ae02948ddb808cd05291b175b1900a52376e20614c4a46c5a462e88948dd06d19911291b17535902252363539d1014a46edc401a98948d8b482f511291bd68043a62523771b466444a46edc016688948d8b8d8c815291b1a97a880a523606b63a094a46c5a317602948d8dad0c885291bc2d06b80a52377014bb014a46c6b9d2202948d8b881652d291b,0x1d40b5a22152363515d2842a46f0daba888548dd246d403428ca91bc48c2d0558195237891a814d5032a46e1236169b106548dd846166a110ca91bd081a889d2295236591760103652a46cb236022075a548d9646c0646c14a91b3081a88e9429523729146c1c4452a46e322dc40c252948dd240b48c5d81291bd4816e00e6625237a11ad0210e94a46e5228368d190948de845b80859a1291b98817536320252373103539ca084a46c5b8038c6948deb408452d291b,0x31916e0321292a46e9205a314ec0548dd245b80283b0a91bc48c2d0557015236591a81ad2a02a46e1205c29b1a0548de2461682ea80a91bb70050b19523785a0ab032a46f5035aa02548d8b853620ca91bc2dac280952362d193b012a46edc020ec2548de16855c04a91bd40b5a80952362e16c6812a46f0b43aa02548dd1ad09830a91bd6e053a21523745c0a7442a46c5c29ad08548dd168cd110a91bc2dd5a221523770a2b08c2a46c6a2a7488548ded6855910a91b,0x46a55c206548ddd854e504a91bdad09d8095237adc147412a46f6a2d6a02548dec2db1a04a91bd46aea80952362e20274caa46c5a414f0b148ddc6d0991a291bb814c1c2c52362ea0d6468a46ee1696b03148d8d4a74610a91bd08d68050a5c5237a1171b42c438a46cb235205ab03148d9846b4075606291ba8817506e21c5237490352ae1032a46cc22ec2a6683148de846d684e906291b308d6e08ba0c5237a11b516b4418a46cc23616d2d03148de886a3575106291b,0x271035393a202a46c5a46298b148dd06d19306291bb8629822c523781b41684aa46c6a727408548d8b8815336291bb86298a0c52362ea31ac18a46f03682e05548ddc2941d06291ba0da3221c5237ad203501aa46c5d463487148d8d4e5440ca91bac8b71010d4c52378902d20a7a88a46f4235a0141d3148de845c6d0b322291b2c8d4816958452375102ea0dcc88a46cc42e1696561148deb402852e291bb8da1621c5237a902d5818a46f5a03aa02548d8ba83710e291b,0x6e22322dc40c84a548dac85240b48c53b0291b551d4816e00accc5236b21a11ad02141d2a46d6425228368ca32148dbcc1646a40d6950291bb8888817518d8c85236f3189181b417540a46e322dc40c853148dc240b48c53a2291b948a0da32644523731170c530688a46e2205d463591148de24606d05a82a91b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf12 : Safe 3 [3968,2144,2072,2054,1104,1064,580,545] :=
  runRoot_sound 3 (pr := [0x1300000844000030010000000880000004c040022000000110000000980000422000018004000000260200110000000880000004c000020000c0400220000001100000009800004020100080060200110000000980000403010008003010008c00002024401098080044000010018080043000008006020010c00002,0x220000001100000008800000044000000260200110000000880000004c000020080000004400000022000000110000000880000004c040022000000110000000980000400800000044000000220000001100000009808004400000022000000130000080040000002200000011000000098080044000000220000001,0x110000000880000004c04002200000011000000098000041000000088000000440000002200000011000000088000000440000002200000013010008800000044000000260000102000000110000000880000004400000022000000110000000880000004c040022000000110000000980000404000000220000001,0x8800000044000000220000001100000008800000044000000220000001]) (cr := [0x3091708440aa2ec6f222e105a2145a8de445034b4888b51bc88c459852146a37511689803622d46ca428d7132851a8d944506e0650a351b888d8556c2117237911a8540b0a2e46f2228c85a6045c8dca40b7510848b91bc88c3216981172373102eb610822e46f223006c421b5a8de4450b214434b91bc88c05a8b064aa3791188570a448d46e2228d50330a5a8de44600d54432b51bc88c15168851723791180a8c60d9546f220656e30085a8d9a851ae26216351b,0x251141ab09418d46f1236a6895031a8de445c2850526351b990d4594140c6a3751036a11b018d46f422e168c5031a8d9445b8650d06351ba48d44403d09aa37491660338813546e9205d10cc426a8de245c20b2a04b51b448c2da1e80952379118036ad0d8d46f2230a22b4185a8de44621583116351ba88034a8b10eaa3652146b919418d46cc468d562a885c8de44602c54426b51bd08c2c1684616a3749180a887319546f1428b71d1031a8d944515606506351b,0x72205526640a6a8de4451aa10d10b51b798c88c01b1510d6a3772191142c85a212e46e643223016a31832a8db8d644621598522351bc90a48c01a88734aa36f3052146b913288d46de64a22835606511a8de84616416828b51b890c05a8c674aa37911885661418d46ca428d72260b1a8d944506ac0c16351bc88c01b150656a37911885660458d46e923006a21e92a8d94851ae44d12351b288a0d581a246a3791180b5180b9546f2235880d2825a8dd24600d444ce551b,0x31102e0ae6443546f1228b10d2825a8de440b7090d08b51b888d84a203516a3791170a2414a2d46f223512606845a8dd446c2514188b51bc88a25a318116a36a902d1723022e46d523614540c45c8daa40d45c8428b91b548dad501c11723729170a340522e46e5228b4685045c8de440b7050d10b51b8881740133a1aa375102e19460c3546ec46e83665086a8de440b54cc810d51bd08d6c1714216a375102e8106743546f2205c15cc186a8ddc45d408ca10d51b,0x3a11ad08414b2a46e622dc108686548de840aacb880ca91b448d81b65c195237111809546453546f22301548c1a6a8dcc40d2c2c214d51bc88154999029aa37911808a86653546f2228950c60a5a8de440b7052504b51bb88ba8819421aa379102d523c013546e2205d42cc886a8de4451ac42504b51bc8816e0a1a216a375102e19460c3546f2205ab170086a8dd440ba859910d51bd08b85a314216a371102d0b43442d46ea205c320cca6a8dd845c20cca10d51b,0x7223040da21a9c8dc24602a31e06d51ba48b8119c40caa378914540e9418d46ce432205b8290d05a8dcc85440ba8c8330d51b990a88170ca4609aa37323711751046503546f46b2205aa4cc806a8ddc44440ba85a320d51bd50c88a25a863016a379102dc148452d46e2405c32a1986a8ddc45d4411908d51bd1a16e933211aa3791144b50c442d46ea205d4641c26a8ddc45d4411a04d51bc8816a933009aa371102ea168c13546f2228d6212825a8daa80b705818ca91b,0x1c0550b065aa37750632869546c646e300b1a8de44500d53032b51b888c04a8c60daa37711750446819546e243554d83031a8de4451aa06506351b888c04a8c21daa3791180aa180bb546e622dc088686948dd440a8ed6006351b288d6857180c6a37511a8a807099546f22350a80cc32a8d9c40bad2c405291b388ba805c40caa37111501aca414e46ea23006a1a1b1a8de64614037435291bb88ba821c40caa3791032a758018d46f2228d5032831a8de44602ab4426351b,0xe14037435291bba8219424aa37722019468d46e8d5032831a8de00d54436351bc1516884a723780a8c60cb546c656e30031a8dd1ae26212b51bc0556884c6a378206d10d4e46f01518f036a8ddc08cca12551ba2a074a0c6a37ad200b0a8d46f5a0812951a8deb4600caa351bb46201b146a37710319428d46e8c4594851a8dea4502529391bd452058527237a8d403624e46c5d4806549c8dd230c6c09391ba28c61a1272378035510d8d46f0541a21a9c8de02545912d51b,
0x1c88a3540c3446a3782a0da0c4e46f0150319d6a8ddd411190a551ba55da0a0c6a3746a818458d46f006ab4191a8de02546306d51bba822340caa37722063448d46e8d5032831a8de0254610ed51bc0550c05daa376e0443434a46c5476b0031a8deb60b8a06351b17408338caa362e0ae6099546eea0465032a8d8aa4cc806d51ba35421a0c6a37ad0ae3018d46f51500e132a8dea1501986551b175a5880a52377500b8819546ea03594829c8de00d43436351b,0x391180b15109ad46f4230b01a1195a8dc24602d45e06551bd19b8639942caa3651145501981ad46ea22dc4082951a8de440ba884d0a351b888d68c083546a3791168c2114a8d46f2205b0dc4051a8dd440d4cd410a351b888c0d54405572379118540d10aae46ca228390a4455c8de44519034c0ab91b388076b08415723731035a61082ae46f223006ab4431a8de4460a836885391b888c04a8c645aa3791180aa18c1b546ee22ea088ca12a8de445c8818ca2351b,0xdc288452a351bc44b852146a3746a41982ad46f036894149c8dd068c44a9391ba0ea0d112723746a31b024e46c5d49a2049c8d8a6e94109391bc8816e0a1a0c6a371102e8026719546ea205c328c132a8dd88dd06cca06551bc8816a99900caa365116e1943418d46e2205d320c132a8de446a22a1987551b388172a5880d52374a366a0b881d546d1230b487a03548dd44500dc8432b51bc88a1642884d723711180b9160d9546e22310ad188d1a8dc4451aa06606b51b,0x8b7050d06351b17401338caa362e1946099546ee83665032a8d8b54cc806551bb70ca1a0c6a362e9906099546f51150cc3aa8d8b952c406a91bb3505c40eaa3785a43d01aa46e806c421d5a8dd184468313b1bba0c59434aa3788528c458d46e83563a889c8de00d88436b51ba1642884d723780b5160c9546f10ae14891a8dd1aa06606b51bc058a884d6a378580d08cad46f016a2f032a8ddc31cca12551ba2a80cc0d6a377086e3428d46ed13102951a8ddc211452a351b,0x72228c85a6029c8dc245c08b0545391bd08a2d07142272373102eb610814e46f223006c54435a8de4450b206886b91b888c04b51644aa3791180b542c19546ec46e831cca12a8de446214b8522351b888a354419856a3785901a0aad46f016a059d2a8ddd063990a551bc42970a0c6a3746a88306ad46f006c54195a8de025a8b06551bba0c7340caa378852e0458d46e8d5107095a8de025a890e551bc05aa105caa3629c8e103aa46f5a88ba029c8dd1aa22606b51b,0x39114640da444e46d6236b4aa0889c8dc445150c6115391b58814dca500a723669031b704214e46d522eb710a029c8d9440395d4405391b30818db0508a72366100db350814e46d5205a2e46029c8daa46c28a8185391b5481a8b9084a7236a91b5aa03814e46e522e14680a29c8dca45168d0a05391b308a31c2214a7237a1170a210a94e46d5236b4a07089c8d9845c0894545391b948a2d18942272366100db310854e46e222ec1010d29c8de445190b4425391b,0xd086b2905391b16e52820a7237463844294e46ee14421529c8ded6940e11391bb81128a8a723745a312844e46c1b66210a9c8ddd82021a5391ba3216884a72374642d3014e46ee04582a29c8dd16838a11391b175b0840a723745b828094e46c517156029c8d8d6e08885391b156d4880a723635b052114e46eeb8195029c8d8b66a4205391b1b546c22a72362e440b0d4e46c6a50171a9c8d81b42a835391b1a8c6522a723635d0d2854e46c1b35210a9c8da845bb085115391b,0x130806d9a9082723770a2106a4e46e8c81b4889c8ded6950119391ba2d18c21272360db352024e46f615536029c8dec28a5085391bd4522540a723770a318114e46e8b4631029c8deba942c05391b18db8210a723775b885014e46c1caea2029c8d8c6d82845391b06d9a840a72362d1723014e46f614540c29c8d8d45c8425391bdad501c0a723770a340514e46e8b4685029c8dea352a505391b1adc1504a723775d02a414e46f556c18829c8d8d6c06845391b,
0x391184b30a414d46ca22e10522c29a8de4451a0b2905351bb08a34c2a20a7236611708600a94ec6f222e12822529a8de44622583115351b288b84228b0a6a3791146b019414d46cc468d4e2a889c8dd44502e94425351bc48a0586614a6a3651140b353014d46cd228146c5429e8de2451603a505351b288a2cc0ca0a6a36a11711444294e46d422dd8428d09c8dc445c0a168c5391bc88a3206d3027236a91b5a540704e46ec22d18424549c8dca45168c6141391b,0x6e105a2129a8dd034b4885351bc459852226a37689803614d46e8d7132889a8dd06e06511351ba05d2884a6a3740b0cc294d46e8166a6029a8dd028d8a853d1ba2c074a0a6a37459819414d46ca22e10dd08a9a8dc445c2116035351bc88c44b702226a36511708452254d46f2228d6032829a8d944506cc0d11351b288d81b0094a6a3791170b081614d46f2235840d2829a8dd440da522885351b288a0d984a0a6a36511ad12e3014d46e222e10582929a8de446c04b01a5351b,0xe22598115351bb8422912a6a3746b019414d46e836606889a8dec0d804a5351bb85840b0a6a37ac2069414d46c6d2914429a8dd06cc2505351b16e121a0a6a37b09440694d46ee14482929a8dea24c0d05351bd84a2830a6a3744b463014d46f5a25c6029a8ddc20b0525351bd8096034a6a3784b30a414d46ee10522c29a8dd1a0b2905351ba34c2a20a7237708600a94ec6ee12822529a8de22583115351bb84228b0a6a3746b019414d46e8d4e2a889c8ddc21102a53b1b,0xd16e3a210b51ba2ac0ca216a37a118580da0a8d46ec22e108cc852a8de24516207414b51b288a2a9818296a3709180b519833546e9205c8dc206548de24602aa468cd51ba881aa3a880c6a365117086e8684d46f222e101b4429a8dc445c21160a5351bc88b8510c14a6a37911889661484d46ca22e108a4589a8de44512d07181351b288a0d9819426a377080da0c4d46ee144301a9a8de22598505351ba25a0e2226a3741b303054d46ee10dd08a9a8ddc2116035351b,0xe02d46306551bb8423340caa3780aa90e19546e8b103a885a8dd154c0d10b51bc05a8cc19aa362e46e1032a46f015523466a8dd154c2504b51b1685a1a0c6a362e190661b546ee10665032a8d8b82b9906551ba2c434a096a37a8cac3418d46c6b5094131a8deb2d23206351b1aaa0d10c6a3746429b018d46c5d61a1031a8de02c43434b51b03446a06c7637708432869546c0d552c432a8dd16207510b51ba2ad8aa21723780b1510d2d46f0b05a1131a8de02a21e94d51b,0xe21583116351b034a8b10daa3746b919418d46e8d562a885c8de44600d8a832b51bc88c42b3022c6a37911809510e1b546e1430375350d1a8dc4451aac0d10b51bc88c05a8c05caa36511ad4059818d46f223012a20c76a8d944506ac2506351bc88c058ad1096a37a118580da118d46e123016a31e06a8dd845c2119942551bc48c055487a1aa3789145881d282d46ca228aa606505a8de1603682a351bb84233214aa3745881d052d46e8aa6060a5a8de02c56830b51b,0x1288a0d5819446a3785905a0a2d46f016a319d2a8de21598506351ba35c8982c6a3741ab03058d46f006c54195a8de21598116351bc04a8870daa3746b913448d46e835606891a8de02d4602e551bd62034a096a3780951063b546e835612831a8d8b7050d06351b170ca304caa362d58b8019546c5d42cc832a8ddc2d18a06351bb70ca1a0c6a37a8880661b546ecc0171036a8d8ba205886d51bb841654096a3785b43d012a46f006d5a1b1a8de14456830b51b,0x8ba859906551ba35884a096a376e1949412d46c5cad6202548dd9a80e204d51b174543109aa3750435b012e46f0b657302568dc246b4e41506391bb88da882940c6a379102c5732019546e222e1aa00d31a8dca85c2c18a06351b848b70c8aa0c7236b1015d530419646e62305ad08831c8dc240aae21846591bc88c2c42e20c6a36b102ed6b0418a46f223006c54435a8de4450b216884b91bc88c05a8c60caa37911885661488d46f223012a21996a8d94851ae44ca2351b,
0x38917080d9422d46ce206b752c08548dd44600d88686b51bc88c2888da0c6a37711751086509546f22310a583115a8de4401a554b10d51bc88a358819416a3662346a8e2a88e46f0a2036951a8ddd442190a551bc42960c0d6a3746b103052d46e8d51c50b1c8de00d88632b51bba884340caa378852c1852d46f012a05cc6a8dd1ac40d10b51ba35471a1472376e0883438a46f588813035a8d81a55488cd51ba35472a0c72362dc149412d46eea2065032a8d8b548f004d51b,0x1448c2d343d015237a88a80e13546c5cad2c08548dd9a805c08d51ba821aca09723785a687842a46edc32908a5a8dea2c40330d51b0aeaa3231b23766a016843546f515101e86a8dd410d6114b91bc2d343831523636aa8a0b2a46f0a81b606548d8d55b010ca91baae025219523770da53432a46c6b758086548de14215e34a91bc2a06b82952362e54b1052a46c21ac60da548dd1a0c5894ab1ba821a52297237491a88880e63546ce206aad2c08548d9c459a805c08d51b,0x45c32a1986a8ddd4411908d51b16e933211aa3744b50c442d46c5d4641c26a8ddd4411a04d51b16a933009aa362ea168c13546e8d6212825a8d8b705818ca91bd68420a5952376e0843432a46c5565c406548dec0db2e0ca91ba481711107a1aa37711751016843546f22058ae2c086a8dd440ba850b10d51bc48c0d9454216a365116e1948682d46ea23516201c26a8de446a22a0330d51b388172b4b101523671166a017103546ca205d1505886a8dc445410d6520b91b,0x710a598035a8dd1ac40c14b51ba0d53022c6a371118096a3087546f223016a8602ea8dcc45b82221a1a91bc88d622069416a379118095520c7546ca228354c2505a8de02d40c39d51bb7044422b5237ac440d052d46e8354c20a5a8de025a8c05d51bb70444a0b5237ac440d442d46f012aa442ea8dd06a98510b51bc8816e0a43416a375102ea320cc3546ea205c3291826a8ddc45d4411940d51bc8816a933201aa371102ea168c83546f222896a18c05a8d8b7052114b51b,0x6e43222859036885c8d9d04446025a8c64551b990c88c05aa18c1aa37323711751088ca1546dc6b22310a598521a8d9d0644602554866551bd50c88a25a81c606a36f3251141aa60650d46f4230b2036829a8dc44602d40c67551bb88ba8844642aa379118852cc282d46f222896a07111a8d944506a98182b51bc88c01b15a0c6a371118096a3183546ee22ea2111a06a8de446214b3022b51bc88c04aa90e1aa3791146b103282d46ca228354c0d11a8ddd4422308d51b,0xbcc644600d8ad10b51b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf13 : Safe 3 [3968,2144,2072,2054,1104,1064,580,530] :=
  runRoot_sound 3 (pr := [0x4202000031010000184000000260200110000000880000004c00002040400006202000030040400006202000030c040022000000110000000980000408080000c40200100404000060c0400220000001300000820200003230100091808004c04002000c0400230000080880000248802130100088000022200003,0x108000000440000002200000011000000088000000440000002200000011000000098080044000000220000001300000800400006002000030010000180080000c00400006040400006202000031010000188080000c4000000220000001301000880000004400000026000011010000188080000c40400006020200003,0x200200003]) (cr := [0x2a9140b8c40bb146f52281a980a7628d9a851ae30a0ec51bc88d7142c21caa3791032b742038546ca235a1666032a8da245a3009d86151ba48d6802b88c2a37911a84046699546f122eb4671030a8de246a0575405191b888c01aabc66aa379918502e50d4646f52281a9ce23628d9a851ae31a06c51bc88195ccc02c2a366a146b8b881b146f223015562132a8de446085ac435191bc48a0538388d8a370a145c66681b146f222dc8670832a8de2851717a206c51b,0x1c1516885a323740b8c60ab146c656e30070a8dd1ae2620ec51bbb0b5c2142a378516b80a8546c6a2d64450a8deb70d0d0a151bb66199a142a3770b9c3428546f616d70848c8dea280ec29191bdad1598123237b516c6424646f6b4566048c8de18574c09191bc01a9886caa3782a2b10d4646e81714c19628dd03521952c51ba35c4b4258a37ae2838459546c655e300b0a8de44500d59832c51bd48a06a6068d8a379116cc867418546f22354068e830a8d9a851ae2ca12c51b,0xd0353014ec51ba35c6141d8a37ae2858439546c656e84070a8dd0328c8a6c51bc0552b04d8a3740d60651b146e8d742d03628d81aa8c8a6c51bb850f140d8a37ad0b33019546ed1804ec30a8deb4015c46151bd4202334caa3775a338818546f502baa028c8de00d59c36c51bc2817286a323740d4e711b146e8d718d03628d8cadcc812151ba35c5c40d8a3780aab1099546f042d621a8c8dd029c1c46c51ba2e33340d8a37a942b8469546e8b8bd103628de00d5442e551b,0x4a22dc326683228dac46a35099a6451b84816cc2b08c2a37111acc806699546e122e9a875030a8dc48dd42ce906451b288d4205cc0d8a37911803556219546f2230545ac428c8daa4502e31306c51bd48a06a606558a366a146b8c2d0b146f2235c50ae112a8d9a851ae2cc42c51bc1516b062323740a8cccdd146e8d718585628deb8a15c06551bd501a322c2a3746b8b302b146f006aac192a8dd03530346c51bd7142b224aa3632b746018546e8d716509628dd02e3102ec51b,0x1a06b8b88d8a3746b917419146f10ab188b228dea0a0e606c51bc01b1085daa3742c8510ba646e816e2c15228de215c290e451ba3540cc1d2a37708430aa86c6ed13062950a8dd034ac88a951bb71c23a1232376e00b3429146f115e1485228dea082e60ac51bd41d5ca1232362ed43b0a4646e8d8566048c8dd00eb1d09191bb8ea1d812323635ae91024646f1236a687503228de446b4041d26451bb8816e02b28c8a37891b1a2d6819146f222dc026683228dac40baaac806451b,0xdb8045916451bc42af0a0c8a37a8281706b146f006c4c196a8dd035a4346451bb7008ba0c8a378855e0459146f50502f09628dd02dc502e451ba06b4829c8a3746b913439146edc022687228deb5077405191bd4140cc1d8a37b5343a819146f5a020e93228d8b7015946451bd8d16b40c8a376e0133419146c5d556403228ddb864cd06451bd46a1334c8a362d9856118546f59900cd32a8ddd350ea06151bba859d20c8a37a840b981b146e806e4e1d628dd184558311b1b,0x1c88c3215d2223236b1035a9d2044646f2228c85ae028c8dc446d42b610d191bc88daaa2981a3237091a83409534646e6205d6b81028c8de446150ac435191bc88a3215982a3237111b50ac6454646f2236080665a8c8dc246148b1855191bc88c320e982a323791180362621b546f2228590ac434c8daa4502dc5306451bd48a06b486548a3652146b912e89146f222dc022cd1228de44621578522451b288d4140b9858a378590560aa546e8172399b228dd1ae44b16451b,0x1175ae040a32378542b10d4646e8c85660a8c8ded42b1915191bd8201996a32378522c6154646f0c83a60a8c8dea354e505191bbae09d80a323740d547414646eed4276028c8d8d6872845191ba30ae540a3237b0aad8434646f50a816168c8dd190b4c0d191b16ea2109a32378642d3034646c5d6c21068c8d8daaae115191b17201d86a32362e40332d4646f6a85660a8c8d8d4872855191b14e0e056a32379118542d60c4646f2228c85ac888c8de446d5515911191b,
0x7122e82ace028d8dc445b308f105551ba4816c1ab10a2a370a17095c58146c6e2236155ae108c8de446a1501d85191bc88a3216b3023237111b50ad8c84646f2236aa8acc08c8dc246a0d023a9191bc88c3215d3023237a854074c4646e8c85ac888c8ded5515911191bc3215d22232362eb5c2024646f6155ae028c8ded42b6305191bdaaa2b80a3237b0b408d14646f0c8576028c8de16d11a05191ba3216b80a3237b50ad8434646f6aa8a6068c8dea0d0254d191b,0x75100acc2aa8ddd0559c051b1bb6611e20aaa362d8356214546ee12b8b028d8ddc21102ad1b1bb8416885a2a3740d2d2234546f11661486a28dda2600d8d151ba35c4ca1a8a3741b819435146e22281368c528a8dc445b00d1d05151bc88c45af02228a37511689830654546ca428d716688a28dd44518dc1911451bc88b85803b0a2a370916e3829434646e222d80686868a8de446b007a505151ba88b44c18b0a2a36511a83819435146ca235a266602aa8de446a2015985551b,0x30917084461546c6f222e105ac428a8de445034b5911151b848b71c1474232371116c0346684546ea22d13060d88a8d94851ae2cca1451bb8416b0622a3770b006654546edc70518a8c8ddb00d1915151bc458f0a0a8a3746b8b3055146f50702e0aa28ddc21118a91b1bb601a3a0a2a3788b1e0455146ed13060ca8a8dd1ae2cd11451bd41c0ba228a3770b007614546edc7052868c8ddb00d0d0d151bd600f4a0a2a37689831614546f50703286a28deb44ccc05551b,0x252146b916689146ca23505605d1228ddb005a314951bc42b1e00d8a3746b916459146f5056058b228de44600d8a885d51bc88a1642d10b3236a9140b718c15146f22310acc290e28da24500dc4395451b290a35c899438a3651141ab03287146f0b20b414ca8dd02e46337451bc42b30a0b8a3746b913057146e8356060ae28de00d8a831d51bc42b3022b8a37403710ec5146e8d722688e28dd06ac0d11c51ba05b8c05a8a37ac4069416546e806e2256a28dd06ac2505c51b,0xbcc644600d8ab10d51bb90c88a1642d6213237320a9140b718983146e64352281ad3032a28dcc814851ae46174451b398888b600b46682a36f508914037141cb146de60a428d722cca228de44600d8ab06551bd48a06b4c0d18a371116c0168e82546f22310ac7811628da24500dc5076451b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf14 : Safe 3 [3968,2144,2072,2054,1104,1064,580,529] :=
  runRoot_sound 3 (pr := [0x10010000000880000004c0400220000001100000009800004000200000013010008800000044000000260000108804002000c040022000000110000000980000422010008402001000c04002200000013000008118080048c04002602001000602001180000411000004880000248802130100088000022402003,0x4c04002200000011000000098000040100000008800000044000000220000001100000009808004400000022000000130000080100000008800000044000000220000001301000880000004400000026000011100000c88000060040000002200000011000000098080044000000220000001300000888000064400003,0x11000000098000041000000088000000440000002200000011000000088000000440000002200000013010008800000044000000260000102000000110000000880000004400000022000000110000000880000004c040022000000110000000980000404000000220000001100000008800000044000000220000001,0x880000004400000022000000110000000880000004400000022000000110000000880000004c0400220000001]) (cr := [0xed6835c09191ba01973a12323629b731024646ee38576048c8de00da143a551bc2846b06c8a3740d417158546e89502f0b0a8ddd41ae21a151b151cce02c8a3711180350cccb546e52281a839a94a8dac45b8109d06451bc881553ab00c8a3711146a81784a546ee2281a836270a8de44512a0750e151b588b70214a1c2a375102a3b38019546ca235a15ce030a8d9a46b4501c46151bc88d42a0334c8a3671035b531014646ce22ea0571030a8d9445406aec05191b,0xeb42b9c06151bd68a0388c2a37a85406699146c6b6a62028c8ddd40ae206151ba80d5d80a32378035670cb546f0a15ac13228dd03539c52951ba35c634252a3632b732019146e8d7171094a8de02d19426551bc0236b06c8a3740a0c794a546e8a81ce890a8dda084f512151ba2a05e8252a3780368d0a9546e81b1b415228ddb810e50a151bb9100ca1cca3746a819438546f5a400e152a8deb4101d2a451bc2916b2148a37710199429946e8c457485228dea0d99d09191b,0x299180368ca19546f2230a11b583228ddc4503506b8a151bc88a2540e7442a36b116e0427288546f222e4406651328de4451aa05ca2151bc2806d6548a3744a81cc58546edc084e0b0a8dd2aecc506451ba3540b82c2a3780368c8c9546e81a835a90a8ddb8109d12151bb91019c24aa3746a817448546e81a836270a8dd12a0750e151bb70214a1c2a362a3b38019546f5b05cd030a8d8b70a1c46151bd6014354c2a376e0139418546c5d6a70030a8dd1aa0e506151b,0x114dce881232379102dc147418546ee205b808ca32a8ddc40b80d1aa6151bb11ba0d5940cca36b102eb132019546ca22dc328e830a8d9a40bae81846151b88816654334cca366102c953181a546e146eb0675030a8d9446a140e606951bc88c01b53866aa3791185115609b146ee2281ae2e294a8d98851adc5a13151b888c42ac6234aa36511a8283984a546d32301650a13aa8de44602235837451bb08a0580bca52a3751145c81704a546f466e18d650b328d9440a55cc412951b,0x8b254c606951bbac19d40c2a37a8503981a546f006d4e19aa8de14455826c51ba06b8b8a52a3746b917448546f10ab18892a8dea0a0e612951bc0594284eaa378088d60db146e81682f290a8dd17205d12151bb86359424ca3629573104a546f006ca215aa8dd034c682ac51bba0c5942cca3788528c439546f03552b07668dd021c1aaa1b1ba04b8b1542a3744b817428546f112b18852a8dea0c0e60a951bd41d63a1232362d1a17424646eec2c2e848c8d8ba9ac409191b,0x1b88a06b017152a3711144b902e88546ec46e831aca1328de446214ac622551b288d415039852a3785101acab146e8972058b0a8ddd063590a651bc42958c0caa37a82a0706a546f006ca119aa8dd03580b52951bba0c6b40cca378852b1858546f50540f094a8dd03580c4e951ba25c81a1c2a376c18ad438546f5a887a02ac8dea0a8260e951b16e0a3a0c2a362dc046519546c5c068d530a8ddd06aca06651b17589900caa376e1947418546c5d740c230a8d8b32a19a6651b,0x8ba95440d191b1a9b0509a323741c25a834646c63aaa2068c8d8b8e89d15191b1a886b42a323635303a154646c5c21615a8c8d8a7274415191bc88daaa0d622323671029d556044646ca22e2b0ae888c8d9c40c754e811191b508bb0b0aa1a3236b1035a551034646cc230a44b4268c8d984606cc2a0d191b308d41d53a223236a11adc0a7444646d422ec294e888c8d9840d4d0e851191bd08a3505d422323661029b730844646d323006ca143aa8de44614446b06c51b,0x8d695440d191bc2912d09a323781b30a834646c5a344e828c8ddd8589d05191b17555880a323606ba56114646e8d4475028c8dea3589d05191ba06953a0a32362abab1014646c6b6074228c8dd184aea05191b16cb9840a3237a83aa7444646f5b814e888c8ddd8529d11191b1a9a1d0a2323746a0ba844646c536e61088c8de070898b5191b146853a2a32362e10a62d4646c1d55620a8c8d8c6c0e855191b07581856a32360d99d0854646f50758a868c8d8b468550d191b,
0x9446a0cc250d151b308b81803562363791170a0872c4546ea228b81ae088a8d9445c08ac591151bc88a2d05e8222a3651029b731044546cc23507589d08c8da840b46853a1191b508bb0b0a742323671029d556204646cc206a6c0e848c8d984507095d41191b30814d97308232362d1a14c54646c53aaac088c8dd07095d09191b14d9730123237a83ac4c54646eec2c298a8c8dd07041cb5191bb8112b0aa323741c256854646e8226615a8c8ddd858550d191b,0x370c6c7444546e81a98c588a8ddda831d11151bc458c6222aa3770d4b12c4546e8d7172888a8dea0e0e511151bb81803562363770a0872c4546e8b81ae088a8ddc08ac591151ba2d05e8222a3629b731044546ee10c01568d8ddc25044ad151bc44b0621aaa37708451634546e8d6032868a8de06da560d4d1b288b8437462a2a365100d9b3a044546ca22e108ac4a8a8de4451ac05d11151b288d41943c222a3751144b81b034546ea2358407302aa8d9445c21c1e95151b,0x1288b8422b1622a3791146b017284546ca2350660e508a8ddc25043b1151ba25c0d6222a37889631815546e8d602e0a8a8dea0cc1c15151bb843007523637889631854546ee108ac4a8a8dd1ac05d11151bd41983a222a3744b81b034546f58407302aa8ddc21c1e95151bd41984a1a2a362dc247414546e8970ae028a8d8b64af005151bd6c003d0a2a3746b039414546f5a25ce028a8dd130b5c05151bc258c620aaa362e9456214546e8d057482a28dea260e505151b,0x391146b109416546ca22dc329282ca8da840b25cc105551b588b2e01d20a8a365102e8a8621a546cc22a184b502cc8de28e16cae605151bc88c01b56863aa3699140d35a095146f22310ac1888ea8dac45035c5cb1151b290a35c8ca232a370a381aa95857346d32301651a12aa8de44602236835c51b508b4421ea222a36a9140b817a44546f2228b503a08ca8dc28e155a5605cd1b308b843006aa3637911709410e54546ea22897035c08a8de4462258c621551b,0x1c0d56ac0b9a362dc149416546edc2072828a8d8bac8c805551bd6c02bd0a2a3746b109416546edc329282ca8d8b25cc105551bb2e01d20a8a362e8a8621a546ea184b502cc8de16cae605151bc01b56863aa3740d35a095146f10ac1888ea8dd035c5cb1151ba35c8ca232a3781aa95857346f01651a12aa8de02236835c51bb4421ea222a3740b817a44546e8b503a08ca8de155a5605cd1bc8816e0a4a0b2a36b116e1039414546d6205d646402aa8daa46b6015e85151b,0x4a230110b59d628dc44517206316151b508b44213c2c2a37911458817858546ca2052b4cc0b0a8da64600d94685551b4c8a0698da0a8a36b116e1087284546f22310a58310ea8daa45025c0bd1151bc88a358819432a370a381aad2b07346f0a203694e28ddb8421c15151bc42960c0baa3746b103056546f0355a50ce68de00d94631551bb70843a222a378852c1856546e812e05cc8a8dd1ac40d11951bc0d569c139a376e1089434546f58881302ea8dd025c0e8d151b,0xda2109d1a151ba05c0a7342a3745a817068546ee2b60e0b0a8dd02d0664e151ba2e40d81c2a3768842d438546e81702b470a8d8a55b840e151b1685a3a0c2a362d1a07113546c51958c530a8dda204f506151b168d13809aa3745a83d018546f51958e830a8d8d6515846151ba3216b80c2a362cb730818546c6aa874430a8dd190aec06151b155b9880c2a3780b5670c3546f0115ac13628dd02e35c53151ba2e463a262a3740b8a72cc546e8b9172898a8d8a55cc416151b,0x751100cd3628dd940cea04c51b17442b10d2a377082ba813146f50b072830a8da64018d97233551bc48c01b4c6b4aa36511885631858546f223012a35cd4a8dc28606ea5a1a551b288d41543c252a3699180b28ca13546f2230111b583628dca4502d063ca151ba88a2e40d7042a36a11688427a88546d522817029e90a8de44516a05e82151b28814ab731042a3780885aceb146e8b9035890a8dda2109e16151ba2d40bc242a362956e6048546f016519186a8dd02d0635a151b,
0x1c88c42b18c44aa36b1140d714e58546ca428d722e510a8d9446a0ac1ca2151bc2882d6518a3746b918c58546f10ac63032a8dd1ae45c16151bd4158382c2a378036accc9546e81ae35a90a8de2158c616151ba06b8a7642a3746b917448546f50560e890a8dd035c6c4e151ba35c8ca1c2a37ac4039813546e81ae2a570a8dea0ac250e151bd55c13a0c3237b2a2a7818646f5a100ea30c8d8bad4e006151bd55143c8c323750b43c818646edc328e830a8ddb8401d44c51b,0x3ad1280d42546c5d2d4f084a8dd9a815a10951bb705807292a3750c256852646f50a60e884a8deb44a044c951bd445403598a362c9720433546ecb805486628d8ba2a288c951bd42984a192a37421a27452646e8086ae2a4c8d8b264c114d51b11655c02936378202571526c6ea184750a4c8dd240ba6203a8c51b3881a6b2b0112a3671166a057022546f122e101ae84628d9440d15d5810951bc88c01b5670caa3791185115ac13146ee2281ae35c50a8d94851ae463a2151b,0x45a4689886a8dd1ac41d10951b16c034299aa362c19582b2546edc2052864a8d8b35a880cc51b1691a2819aa37491ad2200d43546d622dc204e884a8dac40baca9810951b4481691a2621aa3789181b286843546ca22dc3291d04a8d9a46b44a0388951bc88d445406698a36a102c9726083546ce22cd40ae204a8d9440ba2a2b10951b308a8612ba813236511a85307282546f511501d2628d8b25c9804d51bb3502b8112a3750c257422646f50a60e0a4a8ddb8652314951b,0x3511ac4407303546d522812e0568ca8d9446a0a984a1951ba25c81a232a376e1085056546f58880e0c6a8dea0a98415951ba06b01aa32a376e1085446546f58880f086a8dd025c0a99951bd41530a232a379102dc148e82546e6205b00d1946a8dc440b0656314951b588b708139412a36b102cd6a6403146d1205a4689c06a8de4451ac41ca0951b16e0a46292a362c1950ec2546edc204e0a4a8d8b2eb9908c51ba358838292a362d8068d13546edc204e884a8d8b35a9804c51b,0x26a2a914097029e8546ce432228d6205ca0a8ddcc9446a0a98394151b990c2880daca8a3751144b903588546d622dc2109c14a8de446214b18c0d51bc88a358817052a36511a82a60e0a546d323006ca3232a8ddc4503580d6a151b588b708427442a365118852c630a546d522812e05398a8de4451ac40ba2151b288d415307442a376e1084c58546f10a58c0d4a8dd1ac40b16151bd4153062c2a3771140d603626546ea22897206c0ca8dac45b84214a1951b,0x5e65323006ca3286a8dcc8644614446d60c51b391b88a06b01ae22a3672151144b9035c0546ce45622dc2109ca0a8db8d6446214b18c4551b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf15 : Safe 3 [3968,2144,2072,2054,1104,1064,580,522] :=
  runRoot_sound 3 (pr := [0x8200000013010008800000044000000260000111008004880400201010100188080800c060200110000000880000004c0000222010008201000810101001806020011000000098000044040400646000032300001918080048c04002602001000602001180000411000004880000244000012440109808004400001,0x8800000044000000220000001100000008800000044000000260200110000000880000004c000020010100180080800c004040060020200300101001820202003101010018404040062020200310000000880000004c04002200000011000000098000048c04006202020031010100181010100188080800c20202003,0x10010100184000000220000001]) (cr := [0x1d6c1432b42a362c0a962e8546f2c3466888d8ddd458ca1a151b17551902c2a36a11ad8004e98546ec235b0015a30a8dc48658691d051b1b588b700a3a0c2a36b102eb546018546f2228d5072830a8da246b48014ae151b508d68142c5c2a37a902dc288538546f423580505570a8dc48658690d0d1b1b588b700a1a1c2a36b102eb542038546d123006d4e0b0a8da846028a9e36151bb88a061632ac2a37a1184a296858546f4606975650b0a8de44519070d16151b,0xd546ccd11191bb850caa223237ad1738818546f5a004e530a8d8b4519c46151bd40a2354c2a3790d23d4146c6e8a83d2830a8deb60b8a0e151bd690039542a37ad02878a8546edc0466850a8d8bad8c80a151ba35421a1c2a37ad8333428546e812dcc850a8d8d45b982a151ba2518ba142a376c1b33428546e8d4386850a8ded68acc09191bd6802b3123237a814570a4646f016d8c848c8dec35acc09191ba28ce1a123237ad82b2868546f5b020cdd0a8deb4201d3a151b,0xeb48013b2151b16e14468c2a37961a474146c6edc028e830a8d8bad51806151ba3541ca0c2a37ad20052b8546f5a050b170a8d8b70a214e151bd6014155c2a37961a434346c6edc0286870a8d8bad5080e151ba04d5322c2a3740c3274d8546e81858cab0a8dd110c5d16151b03291916d2a374641c3458546f5b05cd030a8d8b70a1c46151bd6014354c2a376e0139418546c5d6a70030a8dd1aa0e506151b16ed91a22323780b6a60c4646f0a352d088c8de02da5851191b,0x22eb2b2028546c5b8466850a8deb4801e89191bd68c03a542a3744b817428546edc0466850a8d8b65cc80a151b168b99812323780b456624646e8d4676048c8de02d95909191ba40b9d812323635b4b1024646f4235b05cca10a8da246b4801396151b508d6814278c2a37a902dc288ca8546f423580505ab0a8dc486586919a11b1bc88a3541c3442a37ad82e6428546f5a05099d0a8deb00a0baa151bcb0d2322a36376e0146458546c5bae8c850a8dd1aa0e116151b,0x8bac55806151bd6c01035c2a37ad01414b8546f5b00a0a70a8d8b80d0aae151baa816141e32376c1963438546c5d62a4070a8d8b7051d06151b16e0232ac2a362e0346a98546ee835650d0a8d8bac4c816151b16e099a242a37ad01074c8546c5b80aca90a8d8b80c5ab2151baa815942632362dcab2048546c5a1666890a8deb40419b2151bd681432a42a36281a96ac8546ea02c75038c8ddc35cca12151b16e0a1a1c2a362d80666a8546c5a068e950a8ddd06cca16151b,0xca45168cca11191b508d6e099a22323789146a33a844646d422ec2a2e888c8de846a05aca11191bb08b460c8aa23237a1185a1d2844646f2205b828cd10a8dc446b6008336151bc88d680a074c2a37291ad8050ca8546ee205c0685ab0a8de845540b1943191bb11ba0d732842a36b102eb156408546c5b828c8b0a8deb4050336151bd48c207542a375502c642c646ee835cc850a8d8bacd590a151bd6c01074c2a37ad8050d18546eaa058d038c8ddd06b9a06151b,0x228b93b014646f0b42ac428c8dea3551d05191ba06a9d80a32378516c6114646eeb8395028c8d8b45c8c0d191bd8515031a32363517210b4646f6b5407068c8ddc28d014d191ba2d1a141a32363512b2854646c6d4260ca8c8d81b44e835191bb4099942a32363511ea454646c6ba3a50a8c8daa40b86a9911191bc88c2aa286623236891481aa7444646d6205d552c088c8de446150ace11191b548168b9380a3236a11761627414646d5236b5307088c8dd845a308c545191b,0x1548b85a13062323789146a267504646d422ec2c45d08c8de846a0595941191bb08b46119152323729145a338504646c5a2e4c888c8ddc2881d29191bd40b2b2123237b5a9c0464646e8b4670848c8ddc2d09885191ba055ac60a3237a81656814646ed1858d028c8ddd808c545191ba2d19c40a32362d1727014646eec2c4e828c8ded6a60e11191bb46118a8a323745a332844646f5b8266888c8dd1a8cea11191bbb0a8ba223237a816b2844646ed18322a88c8de16874a11191b,
0xeb4015e85151ba2c0f4a0a2a362dc243434546f612880d68a8ddc289052d151bd44981a1a2a37b09450634546e8968c6068a8dd246b4808399191bc88b70123a0a2a379102d92e6014546ea235b0015c28a8de4451ac0e505151bc8816e123a0a2a3751144b857014546f2205b2578028a8dd446b6001e85151bc88a3581ca0a2a371102d1a33444546e9235a060d428c8de245160d1d05151b888b40d19a222a37491ad0057a14546f1228b03d2828a8daa40b45c9981191b,0x39102dc246684546e9235a40c1a88c8dc446b46103a5151ba88a25c297022a379116e0246684546ea235b0015988a8de44512d0f181151b16e153222323780b42acc4646f036855888c8ddb80a9911191bd45ac8c222a3746b432844646f5a40c1c48c8ddb8091d05151b16c97300a2a37ad800ae14546e8d6072828a8d8b7091d05151ba25c2b80a2a362d92bc014546f5b000f428a8dd1ac0e505151b168d19a222a37ad0306a14646e8b068e828a8dda068cd11151b,0x391146b107282546eaa0599844c8ddb840a314951b165d746112a3746b107052546f2205b8290d0ca8da246b48c03d1151b508d68c2074a2a36b116e1046684546d6205d64ac808a8daa46b6014331151bc88a25a863032a362dc148456546f5a30819a8a8ddb8411915151b16e9332152a3744b50c446546f5a4601cc8a8ddb8411d05151b17592b00a2a37ad8050e14546e8d621282ca8d8b7052505951bb7081ca0a2a362eb232054546f5b00af428a8dd1ac42505951b,0x4e432205b82919a0a8dca8aa40b701b266151bd1a5881681a44e92a37aa33102d8069594546ce42a205c3290b14a8dea86845540b3328191bb884481691a2ae02a37aa191144b5078c0546d5205b80d9384a8dcc40b601a568951bd08aa81666813236b116e1028e82546d62059ad51804a8da240b48d1562151b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf16 : Safe 3 [3968,2144,2072,2054,1104,1064,580,521] :=
  runRoot_sound 3 (pr := [0x246020032301001800100000009808004400000022000000130000088804002220100080060200110000000880000004c0000222010008880400220100080060200110000000980000423000019180000c8c0400246020013010008003010008c00002220000091000004880000244000012440109808004400001,0x88000000440000002200000013010008800000044000000260000123010019180800c0100000008800000044000000220000001301000880000004400000026000011100000c00800000044000000220000001301000880000004400000026000011100000c00400000022000000130100088000000440000002600001,0x220000001100000008800000044000000260200110000000880000004c0000204000000220000001100000008800000044000000220000001100000009808004400000022000000130000080400000022000000110000000880000004400000022000000130100088000000440000002600001004000000220000001,0x880000004400000022000000110000000880000004400000022000000110000000880000004c0400220000001100000009800004100000008800000044000000220000001]) (cr := [0x1d42d6c20c6a37682169418d46e812e34851a8dd02e0752a351bb70221a146a362a3b58038546f5a300e550a8dda3101d8a151bc2916c2146a37ae3458428d46c53b3b0050a8dea3501d89191b175203952323780b4d8424e46f6b48a6049c8d83ae74409191ba04b8a22c6a3740b8154e8d46e81a830ab1a8dd12a04e16351bd7154422c6a376c056344cd46c646bd00b0a8da845025c6a06351bb88a06a0d88c6a379116cc88d418d46d622dc0852831a8de440aa9d6006351b,0xeb8aa2912351bb70214a0c6a362a3b3a048546f5a400a531a8deb40a1626351b16e14428c6a37ac0282a98d46f2c3486829d8ddb8050d06351b175aa100c6a37a8b405098d46c5d7008c31a8deb4500c46351bd42a0434c6a3775a468818d46c6b6a80829c8ddb8052906351ba06a0d88c6a3744a81d418d46edc0852831a8d8a8ece016151ba05c620656a3740d4c054ad46e8d7185095a8deb8a16116351b195ba100c6a3740b8d5018d46e8141ba231a8dd15038d12351b,0xe845540b0a07391bc91b60cb1a0c6a36b102eb152018d46e2205d3214131a8dac46a35811a6351b84816cc4508c6a37111acca80698d46e222e99514831a8da840b2558106b51b891bac0b520c6a36511a8501981ad46d422812e35111a8da84502e072a6351bb88a06a0d8546a3791144a81c688d46f2235c5516111a8dac45b810a1a2351ba88151d9d8042a3740b81c8d8d46e8950388b1a8deb8aa2c06351bb7021422c6a374aa069418d46e812e35031a8dd03506c46351b,0x1d4140cc256a3740b31501ad46e816e20a91a8dd17204d12351bb76441a246a3768c563448d46f02ad18891a8dd0259890ab51ba05b818566a376c18e3428d46f5a88ba068c8dd1aa2260e951bb81b039952a3740b0e622a546e897026851a8ddb8084d0a351bd690ee8123237a8301982ad46f016834c49c8dd1a8c5c09591bc05b0d212723748171b024e46c6b4d22049c8d8d6974409191b888d6c01034c6a37911ad0141498d46e5235b00a0a31a8ddc40b80d0aa6351b,0xdb8050d06351bb60c56a0c6a37ad443b064646f505407095a8deb60081a6351bd680a0a4c6a37ad8050518d46c5c0685531a8dd540b0a07391bb60cb1a0c6a362eb152018d46c5d3214131a8dea35811a6351b16cc4508c6a37acca80698d46ee99514831a8d8b2558106b51bbac0b520c6a37a8501981ad46e812d07231a8dd12e40d06351bb60c56a0c6a37ad443d054646f505413035a8dd02dc5032351ba06b482a46a3746b913448d46edc0226891a8deb5077405191b,0x836674215191bc88a3206d6223236a1171d605414e46ce201daa74088c8dac40d694e811191b508bb0b0aa0a72365100e5731054646e622ec01aea88c8d984036ccc215191b508a04b314456a36a9140b702a1cd46f52281ad84151a8dc44512e409a2351bc88b700a13446a379236c18ac688d46ce475a8877408c8d9446a0a80cc2b51ba05b814666a3744b902458d46edc02848b1a8ddb062b116351bd6a21dc223237a82a0306ad46e812cc5035a8dd035b0846351b,0xd031aa505391bbb581520a72362eaac0414e46f0a25a4229c8de16606a05391bbb0b0aa0a72360e5731054646eec01aea88c8d836ccc215191ba3216b80a3237760ad8414e46f6aa8a6029c8ddc40ac551191b06dce8422323785a0aa214e46f51a952829c8dddac0a905391b169d6040a72378514d8114e46c5b33a1028c8d8c6dc108d191bbadc4281a32360e5751034646c636c14268c8d836cd420d191b18d42b12a32362e44072d4646f5021a50a9c8d8c6c0e855191b,0x331170d486ac4646ca23506612829a8d9445c42143b1191bc88a3206d70232371117608db084e46f423502c34a09c8d9440395ce881191b308b8812b15232366100db33a104646e8c81b5888c8dea0586909391b072b9d02232360db33a024646f015534429c8ddd8236c05391bd40b0d40a7237a8a458814e46f5a2822229c8de169a2205391bc0556830a7237855451094e46eec2c46829c8dea0594a05391bd4516140a7237a91409514e46f0b8554129c8de184aa905391b,
0x344b81b014d46f5840730a8a8ddc3521ab1191bd41984a0a6a3770b007614546edc7052829c8ddb00d0d05351bd600f4a0a2a37709431a14546f507032889a8ddc2d01e85151ba2e054a0a7237a812d8414d46ee17063428a8d8c6ea4411351bd81b0095a2a3770b081634546f5840d2868a8d8da52288d151ba0d984a1a2a3651140366ac44546e222d80632829a8dd440b0ece811151b288b81b031622a375114632e0444d46ea22897036029a8dd446b080e615151b,0x1a88a25c0d3026a371116c0318684d46f22358407a508a8dd445c25218d1151b288d419819426a3770b080e54546e897034889a8ddb00c6115351bd6101e82a2a37a83303054d46ee06c01e88a8ddb00c6505351bd6101ea222a377036062c4546f506606889a8ded4814285391bd68c20a4a6a3744b853014d46edc0486829a8d8b64b8805351bda9004d4a6a378512d1094d46f0b05a0c29a8dd130b4c05351bb66a2620a6a37ae02c4414e46f6a2006529a8dea2606505351b,0x3b05481a14ec6c592ea0829a8dd97012905351bd44a40b0a6a3784a70b014d46edc2112829a8deb1102615951ba04b81d0a6a3746a8e5446646e816e30189a8deb101a505951ba01b889626a3741ab09446546e816636029a8dda211a505351ba05c0e3226a37455309416546d522816e30189a8de446b101a505951b448a01b889626a3651141ab09446546d122816636029a8da245a211a505351b548a05c0e3226a36511455309416546ca22e06d01e88a8de445c2c203b1151b,0x340b8a12c2d46c62b5220b1a8de24516207414b51b288b745868292a3689168842d052d46e22302aca3031a8da84502598d21351b548a05b81d0a6a36b116e1088684d46f22358881a50ca8daa45025c0e31351b288a0d5309432a3740b7038c4d46edc21108a9a8deb1103415951ba0d53082b2a37409663414d46edc2112829a8deb1103511951ba04b81d0a6a3741aa61446546f6a4503429a8de17612505351bb70821a0a6a362ab352014e46f6a4082529a8dea24a0525351b,0xda210b414b51b18aba90246a3740b31a842d46e817434285a8dea0296910b51bb44216a216a3740b815a18d46ee2b6060b1a8d8b40d9187351b168d058896a36288ae8292d46ea02cd5025c8dda205a504b51b168d158096a378582d4098d46c6b28a4231a8dd190b4c06351bbb2a2520c6a362cb950418d46f0a2e44431a8d8b8e54406351ba0580dca16a3745881d442d46ed1085a885a8dd02e05686351b14ab7080c6a3740b8d1142d46e8b7199085a8dea02b6110b51b,0x6d1300ac25a8deb4402c44b51bd4440434d6a3774d44a812d46eca02b3025a8d8ba50a884b51bd42c0ca0c6a3740d71b118d46e8d7232831a8deb100e614951ba06b8a94c6a37a82b09418d46f52281ad30231a8de446b0046c06b51bc88d6201ea212a36a1140d714298d46ca23505507095a8da24502cc6a80b51ba48a05d0d1116a3789145881d282d46f2235014b6105a8da245a210b4a0b51b548a05c0ac646a36510315752208d46e8b103a0a5a8dea0296c04b51b,0x22c972041ad46ecb8054831a8d8ba2a2884b51bd42984a096a36a9140b718818d46f52281ad30151a8d94851ae461a2351b888b600b43416a37911ac403d282546d122806e284b1a8d9446a0ac0ca2351ba05c8cc6c6a3746b918458d46ed802d08a5a8deb100f414951bd4158182c6a3740d698118d46ed802d2825a8deb100f510951ba01b8a1646a37a82b03448d46f5a0282931a8d8b7012946351b1701a154c6a375502e2818e46c5ba2a4031a8d8b48cac06351b,0x6122e9a912845a8d9c40d3594808b51b388aae011a217236711a85682842e46ee2281ac06c45a8dd44512e40d80b51b588b708429416a37511ac440730a546d522812e05685a8d9446a0a984a0b51ba25c81a216a376e1085052d46f58880e0d4a8dea0a98414b51ba06b01aa16a376e1085442d46f58880f094a8dd025c0a98b51bd41530a216a362d806851ad46c5832b0525a8ddb840a504b51b166b5100c6a362d234501ad46f5a2502225a8dea22a01a6351b,
0x2a102c972a082d46d622cb8052905a8da240b6621510b51b288d429819416a362e9700a12d46f511502525a8ddd32a2504b51b164b950096a3765c029412d46f50a6060a5a8dea2ca0230b51bd689402a16a3774ca88452d46c5d2e54885a8dd9700a114b51bd44a421296a37a85303442d46e8c20aa1a5a8dd1a0d5114b51ba10c54a297237404358552e46c5916b88a5a8d8b2654114b51b11654c029763782a0d1152f46d122d131014a5a8dd240ba6204a8b51b,0xac45b840a1a0b51b588166b542016a368902d2345602d46c5a06b9185a8d8b06541b0b51baa816621172376e1028452d46c5975d0845a8d8b701b284b51b16c034a896a375502cc812e46edc2052825a8d8b35aa004b51b1691a2a216a36891ad2200ac2d46e9235a4402a85a8de245440b3214b91b588b70811a216a36b102eb2a2042d46d1205a468a885a8daa46a2ca0284b51b548174b804616a36691ad1280622d46f2235115021a5a8dc445d32a2520b51b,0x1d51548a04b8158c6a37732511a82a60650d46d522816e07231a8dd44512e40d22351b888b600b18456a36b116e108508ad46f22358880f414a8d9446a0a98182b51b508a04b31a816a37611409663422d46e222d802c6505a8dac45b84214a0b51bc88d62203d442a36a91409702b42d46ca235054c0d11a8ddb0058c14b51bb708428296a37ac4407858546f5054c08b1a8daa40b701b230b51b5881681a45496a373102d80694a2d46ea205c32908a5a8de845540b3140b91b,0x3710a11409663510d46f469522816e07285a8d9d0584502598d05351b390a88a25c81a606a367411116c01630d0d46e645622dc210a1a1a8db2d6446b1101e94151b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf17 : Safe 3 [3968,2144,2072,2054,1104,1064,580,515] :=
  runRoot_sound 3 (pr := [0x4c0000222010009100800488040024402001000c040022000000110000000980000488040024402001220100091008004402001000c04002200000013000009180800c8c0400646000032300001918080048c0400260200100060200118000044400001220000091000004880000244000012440109808004400001,0x22000000110000000880000004c04002200000011000000098000044400003220000180100000008800000044000000260200110000000880000004c0000244000032200001800800000044000000260200110000000880000004c00002460200323010019180000c8c00006001000000098080044000000220000001,0x880000004400000022000000110000000880000004c04002200000011000000098000040200000011000000088000000440000002200000011000000098080044000000220000001300000804000000220000001100000008800000044000000260200110000000880000004c00002460200323010018020000001,0x11000000088000000440000002200000011000000088000000440000002200000011000000098080044000000220000001300000820000001100000008800000044000000220000001100000008800000044000000260200110000000880000004c0000204000000220000001]) (cr := [0x1b410b380caa374540bc44b146e8501b817158dd02e0732ac51bb70223214aa374abb41438546e89503887628ded48b5c0a151bd41a057142a378522d8c28546f5c68ae050a8dd3767050a151ba3115ca142a3771c2d7024646e8225b9848c8ddc6c19d09191b14dd63012323771c2b9424646e8501ac1d158dd02e0533ac51ba254096358a37ae2a87058546eea0a8c8d2a8de2b570616151bc88b6644660caa36b11750428c19546e2429576700b0a8de44512a05e06c51b,0xdb810a10e551ba55034a1c2a376e8364419546edc0609932a8ddb0200bc6551b0b5d3320d52376e0146419546c5bae8c83168dd12a0f106c51bd42a0570c2a37a85408e98546edca8ce030a8d8d6d51805191bba80a3a0c2a37501ab9414646e8401b999158dd12a07306c51bb7021380caa374abb31448546e89502f03628dd0a0b98262b1ba05466666aa3746a8c2c4d546f5c50ae0b0a8dd2b670516151ba35459826aa374206e60c8ac6e8a81c589628dea16b5c06151b,0x38852e1438546e83540607aa8ddc203582ac51bb8510b054aa3744b812c2b146edc042c852a8de2257850a151bd4180b815ca36311a57424646ee3740e848c8ddc7581d09191b14eb6301232360db356024646f4228501b983158daa4502e07266c51bc88a2540e2c58a37911ae2a8ae08546d622dc0851912a8dc4852aece0a2151bc88a2540bc458a37ae2a8ac48546edc0851832a8dd2aece016151ba2540bc0d8a3740b81c8bb146e89503887628deb8aa2c0e151b,0xda46103c6551baa816320e52376c1966419546c5ba5cc83168dea35813a6151bd6654074c2a3774ca87418546c592acc034a8ddd6059d06151bd4280b80dca3742101acccac6e89720583628ddb0629e06551bc42958c2c2a37a82a0701b946e8520ac13958dd02e47332551ba35c89624aa376e0116449546f10abc2890a8dea0a05c12e51ba1406b066563745c812c4b146edd910c892a8dda3159912551bc0aac6a242a3742901a0bcac6e816e0595a28ddb063990a551b,0x3a8a44a434a46e8b463086948d8a6e5280d191b18ac0396a32362913262d4646ee3a04e8a8c8d8a560e0b5191b14e4e502a3237a1142901ac1cac6d522816e0533a28dd44512e40962c51bc88b700a1644aa379236c18acc89546f22310a578510a8d9446a0a80b82e51bb700a160caa376c18acc19546f10a5780b0a8dea0a80b12e51ba05b8145e8a3744b90243b146edc0284872a8ddb062b10e551b16239e80aba37a82a0303b946c5d428c832a8deb4050326551b,0xdc758150d191b076b5c00a523629b938054646c6a2cac82948dec2882b25291bd40b2b20a5237a8a2c6414a46f0b447482948ddd7409d05191bbb5813a0a32362abac6014646e843572828c8d8b7272805191bb8510874a5237a8a43a444a46e8b462c88948d8a6e4e811191ba0616b84a523746c2d6414a46ee3a84e888c8dd1682f111291b14d4f502232376e10a7815646eed604e828c8d8b4eb1805291bbae05ca0a52362d99d2014a46ee14420d6948dd1b03690d291b,0x346b8b3045546f50702e08aa8dd02e398a5451ba2e05460ab237a812d7014546e8b417888a28d8a6e66811451bb8406d05a8a3770a2180b5546f112cc2868a8dd12d0710d451ba0d98181aaa371116c0318c15546ea22913674088a8de44512d05e05451ba88a319706222a37a1170a210cd4a46cc428d81b590948da845c75813a1191b988d4521ca42523729145a317084a46d620537272808c8dea0586b05291bd4522c60a523785a217414a46f0b4d1182948dd1b036b05291b,0xd12d05e05451bd41981622aa3770b080e15546e89703486a28ddb00c610d551bd6101e80aaa37a83303035546c6b05ac82a28dec2d02b25451bda516960a8a37ac02d6415146ee1732282a28de12d0e905451bd44a0570a2a3744c2d2c15146ed9a88f028a8de12c78505151ba3415ca0a2a37a89817015546ee12e01d2a28dd12e06b05451bc44b18c2a2a3744b417815146f50660e02aa8ddc20b5825451bb8580330aaa3746b368415546ed8068c82aa8de22c78511151b,
0x22c9756014546ecd408e828a8dd410d6505991bc25383a0a8a3742101b8c6ac6edc210e02aa8de214b0615951ba25a81c0b8a3746a8e2847646e8520b812d58dd02e46333551bc42b30a232a3746b913047546e83560608ea8dd0a037031ab1bb4423380aaa3745a81c447146e8aa60602ea8de445c2036b05451bc88b8510c60aaa3751144b81a585146e222d8063190aa8de4462258f0a1151bc88a25a0bc428a36511a83302e05546ed8063182aa8de2258f015151b,0x1b44213c21aa3745a817819146c52adcc03228dd0a0b98262b1ba2e466621aa37a80ad7042546e8b917a086a8d8a55c5816451bd08a1480dc0b5636a9140b703995146d622dc211190aa8de446214b30a1951bc88a25a81c438a3651141aa60607546edc211182aa8de214b3015951ba25a81c0b8a3741aa60447546e816e0716a28ddb842210d551bd6220680baa3741aa61017546c5d429082ea8deb4610325551bb7082320aaa362dd26641ab46e896a1882e28dea22a0386951b,0x2511a82a82c4b946f4228501b983158dd44517206962451bc88d4052d7012a3689168842ce03546f2228b502f11228d9440a55ccd02451bd4052d6212a3768842cc43546e8b502f03228ddc56c0b16451ba2e40d21c8a37a80a5b032546ed1085a066a8d8c55d480e451b17052320daa37a8c802e99146ea02ccc83548dda2059c04d51ba2d41e20c8a374642d2c19146eeca88e830a8d8b2e55806151ba32159a0c8a362ab99a019146f0501b99b158dd17206b06451b,0x1c42b1e02c2a3746b916449546f505605892a8dd02e4662e551ba35c8c21caa376c0168433546f58807a026a8dea0ac0c0e551b19516b20c5237b2140ac98a46f0bb5a583148de540b5906291bd45af020c523790b43a418a46f511015c34a8dea22023a6951bba6423a0d2a3766014741a546f21057602558dea1605c06551ba1082e661563746b918c19546f10ac630b0a8dd1ae45c06551bd4158380caa37911ac011ac1b146f22310ac780b0a8d948612e4591ac51b,0x2511a82a60e03546edc2109886a8de214b181a951ba25a816318a37a82a60c43546e89720686628ddb842140cd51bd6220380eaa37a82a61033546c5d4291826a8deb06403a4c51bb70813809aa362dd25641cb46e896a0f02628dea22a03a6151b164b9300d2a3766a027418546ea086ae830c8dea14c1c04d51bd08a1482e609563712140b919999546ca428d7230b12a8dc445b005a320d51bc88c42b1e1442a3652146b916609546ca23505605c12a8ddb005a304d51b,0x311174ca88e82546d420592e55804a8dac459a80a3a0951b888a821ab9413236511a85302e03546ee995118a4a8d8ba5cab10951bb350146292a37504357052646f50a605886a8dea22a058c951bd445409592a3774ca89432546c592e54064a8dd9700a50c951bd42981819aa37468354c52546e8c84a1aa4c8d8b22d5e14951b164cab0292a3622dac68526c6ea086728a4c8dea4508406e662b1ba88a25c81ac18a36b116e1084e03546f22310a58c614a8de44512d40bc0c51b,0x6d802c602ea8ddb8421405d51bd62203c21aa37a82a60447546f2205d4291906a8daa40b40d7264c51ba88d60c802e98a37a115502ccc82a46d622dc2051906a8de4d0b7497320ad1bc88a25a83c418a375502ccc12a46edc2051826a8d8b7497304ad1ba25a83c098a362d035c8b3146f583200d6628dd540b310ca91bb70814219aa362dd25c432b46f122a205998a548dac45d4408b10d51bc5a155d716119a3791146b106443546f223511502b84a8de446a22a0474951b,0x3aa1a1142901b982ac6f469522816e0726628d9c8544512e40d2c451b3a0888b600b18c8aa37322b116e1085191546dc6b22310a58f0a0a8dea8644512d40bc4451bb99288d415302e0aa371116c0163183546d622dc210a306a8de446214b1e02951bc88a25a817818a36511a82a60589546d522816e0722e28dd44512e40d21c51b888b600b1843aa36b116e1085087546f22358880f406a8d9446a0a98181d51b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf18 : Safe 3 [3968,2144,2072,2054,1104,1064,580,322] :=
  runRoot_sound 3 (pr := [0x1220100188c04006460200300080000488000064400003220000188c04006460200323000019180000c002000012201000910080048804002440200122010008804002460200323010019180000c8c00006460200123010009808004400001110000088800004440000222000011100000888000048cc042402001,0x100100000800200001]) (cr := [0xe081b5886a91ba05c6a7018a3740a0dce23146e8a81c5d1228dea16b5c20c51ba2a05e9418a3780355a217146f0541b442d48dd025c6b21451ba05c0e74a8a376e0446685146ee440c650e28dd1aa061a1c51bd48a0394a5237a8a407614a46f5a011598948dea0522b85291bc05a6c6425237b5a456604a46e8a3170d0948de00d55886c51bc1506b10d5237409714c8b146e817029d3a28dd0350632ac51ba254097858a37ae2a8708b146eea0d8ca1a28d8c8d78c02c51b,0xe00d56b06451ba04b8d4c18a3740d41b1a3146f5c551591228ddb810a3a0c51bb9101e3448a3746a817283146e812e3510e28dd02e072a5c51ba06a0d8538a3744a81c687146f5c551610e28ddb810a1a1c51b151d9d8018a37ad0ae6603146f516809c2628d8bae01330c51bd68a017118a37a85408cd3146eeb48ce20628dd406ae520a91bc01b4650d8a378500dca1aa46e81a835c4628dd12a073a0c51bb702139418a3772203328d146e8d502e50628de02ab5884c51b,0x1c88c01aad6218a3791182a0dac42a46d422812e3532228da84502e07274c51bb88a06a0d8ca8a3791144a81c5d1146f2235c5515c2228de4451aa05c34451b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf19 : Safe 3 [3968,2144,2072,2054,1104,1064,580,321] :=
  runRoot_sound 3 (pr := [0x208804006220100188c0400646020031100000c880000644000031100000c880000644000031180800c8c04006460000323000018880400244020012201000910080048804002220100091008004880400244020012201000880400220000012000008900800c480400624000031200001890080044804002402001]) (cr := [0xd02cc5380d51ba05b886548a3745c812e89146edd910cd1228ddc31b9942451bc0aac6a448a3780362a217546e85903442ec8dd02598b21551ba05b8170aca377418e650b146f10a5c290e28dd1aa20cc1d51bb843733428a37689886295146ee108ac52a28ddc28858a5451ba25c097428a376e0216685146f112bc290a28dea0c05cc1551bc0da23a0a523741a316254a46f01683598948dd1a8c5d81291bc05b0d6425237481717604a46c6b4d2c40948d8a6e72821291b,0xd540b1940e91bba0d732818a362eb156403146edc328cd0628d8ba642b04c51bd46b026698a362d988ac23146f5995019a628ddd32a1d20c51b164ab3041aa37758167483146f50a02e606a8dd00d98287551ba3088d60c5637409682f23146e897205d0628ddd0635943451bc42958c458a37a82a07303546f006c4c436a8dd0b215884d91ba05b8a60c8a3740d690ca9146e8d7225d1228ddb80459a2451bc42af0a448a37a82817309546f0162ac426a8de16035846551b,0x1288d41501730aa3785901ac15546e816e0533328dd12e40962c51bb700a16458a377418dcc85146f10a57850628dea0a80b83551bc01b1560caa37409662983546e81ad8434628ddb8050ba0c51bba0c6e6818a378852bc08b146f505405e12a8dd02598a21d51ba05b8150bca3740d6c20a7146e897204d0e28ddb80509a1c51bb60c563438a37ad443ba02a46f50540660ea8d8b70519a0c51bd6c0106698a37ad0140e93146f5b00a194628d8b80d0b54c51b,0xe44600d8ab10d51bc88a1640d621b236a11409662991546d522816e0538728dea45035b0865451b888a25c812e88a379116e0142cd1146ec46e831b994228de446214af0a4451b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf20 : Safe 3 [3968,2144,2072,2054,1104,1064,580,292] :=
  runRoot_sound 3 (pr := [0x800202001001010008008080048c0400646020031100000c880000644000031100000c88000064400003088080044404002402001100000088000004800002220200111010008880800444040022202001]) (cr := [0xec2aa6b80a91bb85a0a62152377608db182a46f502c35a0548dda3116340a91bb8518b811523745a317102a46f0b4d11a0548dd18e11314a91bb851086a95237761614e82a46f6b4a60e1148ddc08958a8a91ba2d18b28452360db33210aa46eec100e1a548dd190b5884a91ba3216b3015237760ad8c82a46f6aa8acc0548ddc08ae0a8a91ba2d05e284523745b827012a46c51714ec0548de1682ab10a91bd46a54741523776b027482a46f0a29b184548ddd702e540a91b,0x5422e228898a548da845bb085334291b888b8142d63152379114640dacc0a46e222ec11b632148de846a0586b28291bb08b4610b22a523729145a3170a0a46ee144219a948dd19036b22291bd40b0d6425237b5a53808ca46e8b462e10948d836cce901291b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf21 : Safe 3 [3968,2144,2072,2054,1104,1064,580,290] :=
  runRoot_sound 3 (pr := [0x80080800400202001001010008008080048c0400646020031100000c880000644000031100000c88000064400003088080044000002402001100000088000004800002220200111010008880800444040022202001]) (cr := [0xe44512d05e30251bb843746454a37708458c1a946ed80631d0528de2258f022a51bb8422b2254a3746b017282946f506605d1128ddc2180354ab1bb84a087294a3744b81ae02946f112c6311528ddc21158b0a51ba3580b9414a37a83307282946ee1088c2a558ddc20b5884a51ba0696b2214a376e3828e82a46ed8068cd0528dda260c1b0a51ba35c599444a3740ba56212946e81618f0a528dd02cd5980a51ba2e0547415237a812d7082946e814678a8568dd1602f4a0a51b,0x25117086e8cd0946f222e101b588528dc445c2116314a51bc88b8510c6294a3751144b81a5c0946e222d806319a128d9445c2115916251b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf22 : Safe 3 [3968,2144,2072,2054,1104,1064,580,289] :=
  runRoot_sound 3 (pr := [0x1044020031100800c460200323010018880000644000032200001888000064400003220000184000002200000120100088000004400000240000112010018900800c48000062400003]) (cr := [0xdb86521a0b51bd449407494a362e9700cc2946c592eac10528dd97011d20a51bd44a407614a37504359482e46f094e0ec0528de00d94686a51bc2888da0c6a376e1087282946f10a583115a8dd025c0bd0a51ba358819416a3746a8e2a88e46f006c54435a8dd0b216884b91ba05b8c60c4a37885661488d46e806e21cb128dd1ae44ca2351ba0d5819446a3780b15a212d46f0b01b4231a8dd02cc6b80a51bb442339414a3740b81ccc8946e8b103a505a8dd154c0ca0b51b,0x1c88a25a81c606a3651141aa60650d46f0b2036829a8dd02dc0e66251bb708446454a378852cc282d46e896a07111a8dd06a98182b51bc01b15a0c6a37409663582946edc2111d0528de214b3022b51ba04b81ce14a3746b103282d46e8354c0d11a8dd02598d21a51ba05b81d0b4a376e1088686946f58881a505a8dd025c0e31a51ba0d5309416a362dc148682d46f5a4601e8528deb46103a4a51bb708233414a362eb256402946f5b00a198528dd12d43180b51b,0x391180362b442d46f222859036885c8da84502598d64251b548a05b81ce14a36b116e1088cd0946f22310a598521a8daa45025c0e66251b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf23 : Safe 3 [3968,2144,2072,2054,1104,1064,580,276] :=
  runRoot_sound 3 (pr := [0x20880000c4400006220000311000018880000c4000002200000110000009008004400000220000012000008880000c44000062200003]) (cr := [0x72230162b5884a8de84616036b08c51b448a0598d4e02a3749140ba1a1c4546f1228b103a3a0a8de446a0296b84151b548a05c0accc8a37891458817a50546f0b01b582a28dd16207462951bd4052d7012a3768842ce0a546e8b102f414a8d8a55ccd02451bc058ad60c2a3740b31a988546e817434350a8dea0296b22151bb442167442a3740b8159c3146e8b102f510a8ddc56c0b82c51b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf24 : Safe 3 [3968,2144,2072,2054,1104,1064,580,274] :=
  runRoot_sound 3 (pr := [0x2002000030880000c440000622000031100001880000044000002200000110000009008004400000220000012000008880000c44000062200003]) (cr := [0x391180362ac43546f2228590b5884c8daa4502dc6260c51bd48a06b4c0ca8a3652146b9185d1146e222d802d19a0a8da24500dc5072c51b290a35c8b3288a3780362ac19546e81ad3034628ddb005a3a0951bc42b1e0458a374037141d9146e8d722cd1228dea0ac0ba2451b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf25 : Safe 3 [3968,2144,2072,2054,1104,1064,580,273] :=
  runRoot_sound 3 (pr := [0x1024020031201001880000044000002200000110000008800000480400220000011000000900000448040062402003]) (cr := [0x391185111b583146ee2281ac06b88a8dd44512e40d70151b588b708427282a379118852c6311546d522812e053d0a8de4451ac40b94151b288d415307282a3785101b595146e897206b10a8ddb8421382951bc42963181aa3746b102e0a546f5054c1c14a8de00d94646551ba06b01ad42a376e1084e88546f10a58c614a8dd025c0a73151ba358817442a37a82a60e88546e81ac06c4ca8dd12e40d81951bb708429432a37ac4407303546e812e0568ca8dea0a984a1951b,0xa64600d94650d51b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf26 : Safe 3 [3968,2144,2072,2054,1104,1064,580,268] :=
  runRoot_sound 3 (pr := [0x822020031101001880000044000002200000110000008800000440000024020011000000880000048000022202003]) (cr := [0x1288b70ca46682a36a91a8b2809c2546d5205d2e01330a8d9a46b44a0171151bc88d445408cd2a3711174ca88e90546d1205b310ab10a8dc445410d5ca4191b174b804e12a37a88a811d2546ee99511d04a8d8b25cab00951bb350297022a37504357282646f50a605c14a8ddb8652322951bd459404cc2a37ad12805a8546ee99511914a8d8ba5cab22151bb350296842a37a894841ca546ea086ae114c8dea14c0ba2151b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf27 : Safe 3 [3968,2144,2072,2054,1104,1064,580,266] :=
  runRoot_sound 3 (pr := [0x80080800c22020031000000880000044000002200000110000008800000440000024020011000000880000048000022202003]) (cr := [0x39102dc148cd0546d5205b80d9330a8dac40b40d2274951b98816c034aca2a375102e194858a546f422aa0599940c8da240b48d1570151bc88a25a83c602a362dc06c9c2546c5b00d2b44a8dd540b3340991bb708147412a362cd6a8c02546c5a468ab10a8dd1ac41ca0951b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf28 : Safe 3 [3968,2144,2072,2054,1104,1064,580,265] :=
  runRoot_sound 3 (pr := [0x41000000880000044000002200000110000008800000440000022000001201000880000044000002400001]) (cr := [0x5422812cc6a21a8daa4502dc0e50b51bb08a04b31a0a6a3751144b9034c0d46e222d802c61a1a8dac45b8421434351bc88d62203d282a36a91409702b18d46ca235054c0ca1a8dd02dc0e46351ba25c81a446a376c016308ad46edc210a115a8deb1101e82951bd415303056a37409663502d46e812cc6845a8ddb0058ca0b51bb708429416a37ac4407a88546e812e05685a8dea0a981a2351b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf29 : Safe 3 [3968,2144,2072,2054,1104,1064,580,261] :=
  runRoot_sound 3 (pr := [0x420000011000000880000044000002200000110000008800000440000022000001201000880000044000002400001]) (cr := [0x7223006c56b0628da84502598d4c151bb08a04b31a1a2a371116c01631d0546d622dc210a3a0a8de446214b1e04551b548a04b8159c2a3791146b102e50546ca235054c0ba228ddb0058c62951bb708428c52a378852c7803546e8d6205c14a8dea0a98162c51b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf30 : Safe 3 [3968,2144,2072,2054,1104,1064,580,259] :=
  runRoot_sound 3 (pr := [0x4400000220000011000000880000044000002200000110000008800000440000022000001201000880000044000002400001]) (cr := [0x1d08c2c80dac14a36a9140b703933146ea2289720696228dc445b0058c64551b588b708428c8aa379118852c7850546f222896a05e2228d9446a0a98170551b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf31 : Safe 3 [3968,2144,2072,2054,1104,1064,577] :=
  runRoot_sound 3 (pr := [0x4800002100800c40000024000031000000900800480400240000120000084040061100001900800c80000620000012010009008004800002400001201001840000600101000900800cc040062000019008004804002400001200000900800c8000061010008808004400002200001101001880000c404002202001,0x21000000900800c8040062000001200001900000c40000024020012010009008004800002400001]) (cr := [0x3758115a82e46f4b510ec18a8de941541813b1bcaca082847637a9145c223583146e222852e40ba0c8d9c46842d58b0151b588ca6a087602a378406aa1952c6e8425a0b58c8dd8a8c6b83151bd085ab1052a37b50540e88546f29a821c14a8dcc8519080d88bb1b590c20aa82e15637311a10b58290d46f123528421ea148de101aac053b1bc103652c4563762a31ce03546f4216b0115a8dd835441813b1bd4a108784563745c223418d46f4216a2c05a8deb10a5e80ab1b,0xe846101aac60ab1b948a309562983237a91421ad8434646f422cb8050ba0a8de48d8a8c6e70151b988d085ab808aa36711a505505c0ac6ce432b2820b4258dd9700a162951bb1518dcc42a37a10b57003546f4a0aa0b1158de565041614b1bb88a20ab02a17637a914696a04c0d46f422cb80509a1a8d9c8e96a21dd0151b390caca0831076374612ac502e46e8435b0845c8dd9700a1a0b51b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf32 : Safe 3 [3968,2144,2072,2054,1104,1064,517] :=
  runRoot_sound 3 (pr := [0x24000012000009000004800002400001200000900000480000240000120000090000048000024000012000008400002200001100000880000440000220000110000088000044000022000011000008800004400002200001]) (cr := [0x7522eb0054a6218ddc45d60442ac431b590d4852a7403237a917096a0591146ce234a0ab416228d9c865650682c291b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf33 : Safe 3 [3968,2144,2072,2054,1104,1029,584,515] :=
  runRoot_sound 3 (pr := [0x1100000008800000044000000220000001220084880210001100040010000000880000004400000028800144000a200040000440010000220008000110004000008800200002200084000000220000001000022000800011000445010a28085140028a001000110004000440109100428802144010a2800514002,0x880000004400000022000000110000000a2008d100460080000004400000022000000110000000880000004400000022000000110000000a2008d100460000220008000110004000088002040000002200000011000000088000000440000002200000011000000080001100040000880020000880020020000001,0x1000220008001100040008800210022000880110004400000022000000110000000880000004400000022000000110000000880000004400000022000000145011a2808c10022000820000001100000008800000044000000220000001]) (cr := [0x348b82d434646cdd005a868c8dd06ac0571191bc2d21d22252376e0433444a46ee144c60a942de940223b5285bd4586062a50b7740252c54a16e8b81c1ca942dea252e015285b18d500aea3237a8302ac54646c1d0055da8c8de18a803b5191bb8101572a32374e802ac54646d623506c0a868c8dcc85d6021c15285bc88c31aa015a3236b11703405634646d6229ba00a868c8de440c6d50075191b588d41b0262a3237321758087444a16d622e06809ca8c8dac4537401315191b,0xd12eac805291b18daa00ea3237a83604c54646eeb010e88942ddc0d01395191ba6e80262a323631b5015c4646f506855888c8ddd710cd11291bc31a8076232374dc02ac44646f0b5402b28c8debac0ab05191bb6021ea2250b785aa00e94646f0b4055c28c8dea0d82b09191bbac044a1a50b770340ae24646e9ba015848c8d8c6d80569191bba821ca2250b7863600ea4646e9b00d5848c8de16884571285bc2d22c62250b7b5d48ac44a16f5148b188942dd06a805cd191b,0x5643521574088c8dea45c2d50065191b588c15b2860a3236b21a852d0c14646d52285b4a1828c8dac40ab0b4385191bc8818daa015a3236b11a83605584646e642eb010e50942de44618d50075191b588b81a02ae23236b114dd005584646f506c0a868c8ddd6021c15285bc31aa015a3237703405634646e9ba00a868c8dd1ad80465285bd3502160a52b6c6b701a14a16ee8289582942de144133a5285bd45500aca323728a46ac14a46f5c21b582948dea280ab85191b,0x194e42e62a323782c756054646f5214ac0a8c8ddc0da8071191ba16358a223237a90ad0c44646e8d4d41888c8dea42ae811191bb85aa00ca323782b650c14646f50a5a1828c8dd0b694305191b15616870a323782a6c1434646ed214c2868c8de0b1d680d191bd4852d01a323741b7401a4646e8c6c62848c8dd18e94309191b1a9168712323631b9501c4646c2375a1888c8dd216b4311191bd48b81b500e23236b1142c6b1444646d6435215a1888c8dea451a9a8311191b,0x157504322c523681b701598a46d5d406683148dd43520566291b545c1560c3237951702198a46d50750e83148daba821d06291b4291ad0cc523790b43a418a46d51ad6083148d8d72a1066191b1aab5060c323686a731418a46f21691487148daba820d0e291b18dd420d4323748d550c28646ee18520b5148d8375ac10a291bd48c29d5401a3236b1142c6c6284646d6435214b4308c8dea451a9aa061191b58819522d0e23236b21a90a57404646f6a08528a8c8dcc81bb315191b,0x3a85458c18626e8ba11582948dd170a0b85291b1715a80e43137a82a87448626d8a55d4090c4ddc4216871191ba0d5706243137463504c48656f0aac14330c4deb9516306189ba0e94262232b785a10ae14646f5055118b0c4de14d0858d191bd81b00ad43137462a8ac44646e623505516070c4de44518a9450d191b588b81a10b1a3237320062a515ca626e22360550f088cadcc4618ab5812989b94818dca841c323731190b487488a46e6215d410cd1148de42d21d06291b,0x3ac0551446626f29a8218314ade12956811989bd4e540a233137463550c48626f2a29c288d42dea5502b12189bd6654460d313796a082c48a56f216815c28c8ddc4518d54311191bd08ca8a70a2350b7a11a90aea046626e623599511834c4de24642c38306295b588c85a0570a3237a11463540838656e623505516310c4de44518a94561191b588b81a10ae23237a82a8b038626e8c54a2868c8ddc0d0858d191bab0a202cc52b7961440e98a16f2a28b183142dea1580566189b,0x331196a088588a56f4228c54a2b10c4dac4642d01570991bd66545819313796a088438a56e8c54a2870c4ddc0a1508e991ba85b00ccc50b796a042c18a56da16e0343942dd58512b06285bc2e5450cc3137855731418626f0aa515830c4ded5512b06189bb705050e13137b4aa8ac42626f2d41118314adeb02a2b10989bb85a820e1323746aac0c42626f214e6288548dd13642b10989b988d602a88c5313731194d410588a56ee22e14a14388c8dac85c54a0461195b,
0x662329a8223054adc64312957502189b990d4a940ac43137ac0550c58626f29a8220654adeb085450e189bd4e540a1c3137a917036a0838646ee228c6ab0310c4de846545398a2285bd48a353504c43237321a95409588626e8c6ab0070c4de54539816285ba3535041c323771a809438626c599502b30c4dd132b8306189ba35a8260c32376a802cc1a646c5872a03b0c4ded4141316191bcaea43a0c5237a95408c58626f423095582864c4dcc46b32a2c60989b,0x1590d48b81b540833237733311ac0551630626e96a62329a8221614adac86a451a9aa04c191b591b88b8528541c3237322b21715280a30656f523507294070c4dcc46b01543a2189b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf34 : Safe 3 [3968,2144,2072,2054,1104,1029,584,324] :=
  runRoot_sound 3 (pr := [0x8440119140468a02322008d1004644011a2008d100460110042440109100424401091004222000510002880011100000d10002880014400081140428a02145000a2800444010801a20085100428802144010a2800514002330108000660210002180846602133010998084d000268001]) (cr := [0xd168c4272285bc2d22b42450b7a8a456848a16c6a2e2989142de06d8022ea91bc0db0029d523728a46a838a16ed840c507548d8b843510ea91bd41cad6215236f51411542a46c5d702138548dd0750ea10a91bb7021d421523630aa9ac42a46c3c40b11b948de70514856285bb8513142c50b7a50086ad8a16ee10dcd0b142de8282c2b6285bd44a5842c50b79836008daa46ee82901ab142ddc2c20276285bb0621d42c50b774043a858a16ee8088d0b542deb0815a16285b,0xdba00f204a91b8305ad60952363522a0ccaa46ee82d01a3142ddc2d80266285bb06a1d40c50b775c43a842a46f5b00ad03142d87a8a5510a91bcc5b0044d5237a8d480d58a16f0d61013b142de9a915a16285bb6021d43450b770a44684aa16c682c298a54cde60db002aa91bb06a4541c50b775808a838a16ee8290d09542deb6101a16285b1a616161152b7352280caaa46c636c00b5548dcd4119c0aa85ba6c033215523634c214c52a56ee1723589142ddc2d20352285b,0x1d48b85b0809c50b731160d487508a16e642eb010ea1142dcc45d0522342a85b990d6c20568450b6a1034c2c2982a56ee16c2035142dd83521d0a285bbac043a1450b7741488c2aa16f5b081585142ddd05a404e285bb06a4342c50b7ad808a832a46ecc290a07542deb6102a0e285b1a616141952b7ac2280d18a56e8d6c0133142deb6015a04a91bba0a2340d50b7851046a9ca16c6985898254adea2e52b04a91bd45b00689523746ba00992a46f51607502548de16815a84a91b,0x11a8b8a82350b7a91a5a832a46f5204b426548dea0436a0ca91ba40b7051952376c3b2a032a46c5c21aa86548de14d40531a91b7a8a082a5523741a46a846a46f5408d608d42d8c2aa6911a91bd6501112b50b7aca042156a16c4a01d15ad42dea2c30215a85bb300a982b50b745c0e0a56a16c61a1815ad42dea2980235a91bba0a408ab50b760c43885aa16f5808a50ad48dbc28c4297285bb3021582b50b7ac2058856a16d323306d8023548dca45d05a406a285b,0xdd05a0445a85bb06a1c40d50b775c43284aa46e8bae0142d42deb6016205a85b1a614a22352b73035014d6a46f51a902a8d42deba90ac11a85bd6022942b5236f0a310a5aa16ec1485a0ad42d8d0585505a99bd45360053523760d48883aa16f5b01050ad48dd98522c09a85bbac205419523634c2c2426a56e614d0294d48dcb4117409a85bb81b8031352b74d806a426a46c59843884d4adeb4504291a85bb85a408a350b745a468846a16ed0343508d42dea2916211a85b,0x1588b30a42b0350b7321ad840b106a16d42069858510d4add83521c0aa85bd6c0452135236f0b46222ca16ecc290a88d42deb6102c09a85bd6514050b50b7ac2281116a56f5b00a502d48dd175c0285a85bb30a1580b50b785104ca96a16c69858882d4adea2d80225a91bd45b0028b5237a8b02a416a46f5c21b502d48ddc280a985a91bb6601520b52378510d5416a46ee82d2028d42dd83521a12a85bd6c04540b5237661485056a16f5b081508d42d8d30b0a05a95b,0x1b8508b1a550b746a0e0d4aa16ee011a239542de18141cb2a85ba31b0342550b7a80a9704aa16f0a0a0e59542de60d802a6a91bd453004cd52377414811aaa16ee1610227542dd8310e542a85bba021ca8550b6f0a31194aa16ee80895a1542deb0816342a85bd60c8070d52b798360151aa46e61487503548de1080eaa6a91b78584054d523781a03aa1aa46f58407503548daa46a29b0045a91b948ba0b4811350b731160d48710aa16ce435b0114a0d48dc643c2d18853285b,0xdc2898c42a85b1280746ad50b7a8b0c0d0aa16ecc02a5c1542dd17038352a85bd44a5c08550b79c145421aa16f3828b023542dea3096206a85bd4590340d50b766015701aa16e8b860d43542dea2570206a85bd45ca320d52379d025409aa46f3a04a423548ddc04d4a06a91b82838354d5237ae10d681aa46f0a2a0cc3548de13564206a91bb81a13065523634a058d1aa16f5804a133542d8940d1aa6a85bb06b0340d50b7a5015701aa16f00a8ce43542de628b1026a91b,
0xda0686a0e285bd4522c41c50b6351715038a16c3d6e390b142dea3520356285bc2d4408ec50b785a427058a16ee1484e0b142de02d85316285bc0db0054b5237a83600a96a46f036c0294d48dea28c4551a85b945234a8350b76c206a506a46c5c21aa90d48dea28c4589a85b945234a1350b76c206a426a46f522a01d3148de14d40566291b7a8a083545237a8a810738a46e8348d5a1148dea811ab82285b18554d2c4523798345881aa46f3828a509542de70514c0aa85b,0x8d0586b05299b9a914074a523730a681594a46c636c0296948dcd411ab81285bb81b8066252b74d806ac84a46c598438b094adcc29a052d291b9a823581a50b7703700634a56e9b00d486948d8b308710d295b9a914066a523631b6005d4a46e6a08ce0a942dd36019915291b16610e60a52b770b91ae08a16f5a282139142ddc2d2046a285bc2d108a9c50b745a468d08a16ed03435a1142dea2916342285b1a8b8a8c450b7ad1410a38a16ee1690227142dd1691a20e285b,0x8d0585560a99bcc1b6014a5237a8a6c0194a46ec1a912a0d42ddd6022541a85bba0a4568450b775840a506a46c698584b094adeb28a0385285bd6c00b40d5237741456818a16f0a20cd53142d8d30b0b05295bd45ca520b5237a8b600c94a46e5148d502d48dea2815985291bb7400e40b52378510dac14a46c6a454298d48dd83512a05a85bbae20d4235237758052816a46f0835258894ade62d80525291b981a80a6b5237aea457044a16ed808d508d42ddc2919a16285b,0xca291ab40a91bd7086d6815237a8a02acc2a46edd006720548de14435560a91bcc1b6008d52377416901a8a16ee16c2027142dd83521d42285bbac043a8450b7741488d0aa16f5b0815a1142d8d30b0a60a95b1a915074c52377416811a2a16ee16c0226542dd8350e540a85bbae219a84523745d700d42a16f5b00b1a0542d8d30a5162295bcc5b00549523730350159aa46f51a902b5142de16a2058e285bd7521570450b76c043d508a16de14622a9542ddc2912b42285b,0x1990d6c2058d050b6a1034c2c28b0a56ee16c2046942dd83521ca1285bbac04394250b6f0b462344a16ee82912b0942deb6102c61285bd4536008b5237741690226a16ec1a90e21542deb6022941a91b785a310a650b7661485606a16f5b081620d42d8d30b0a21a95bd651404e150b7ac22811a2a56e8d6c0226542deb6014b40a91b635b80ca150b774144ad02a16f0a2099aa542d8d30b1160a95bd45ca56415237a8b600992a46f516c00b4548dea2a8052ca91b,0x14c8cc1b600a95236a91a8a6c0132a46e522e82d2046942dea45c2d84089a85b988b06a4395050b73217580872a0a16e321e168c465142dcc45d0522568285b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf35 : Safe 3 [3968,2144,2072,2054,1104,1029,584,322] :=
  runRoot_sound 3 (pr := [0x422008c8a023450119100468802322008d1004688023008802122008488021220084880211100028800144000888000068800144000a2000408a02145010a2800514002100000080010000004660210002000000a180846602133010998084d000268001]) (cr := [0xdb01c2c0ca89b94d04681d51376e808702aa16ed3a00c89544deb5100332a91bd442282e551376e0427442a46f5340ac89144ddd70803aa285bd6c00871550b62c18d11aaa16ed0707608544ddb0119c0aa85bd61028a5c5137aa8011a3aa16ec228c607544dd36012e0ca89b7a83ad4215237b2169ac42a46ee045c238544ddc0d0ec10a89bd6821d821513628d0cac52a26f512e858a544de12ea0c14a89b82e37382951360494e62d2a26c0d298c5a544d816e39894a89b,0xeb540088ea85bb603838295137aca08503aa16edd010a07542dda740210ea89bd6a80070d50b7aa828119aa16e5340ce03544ddba009c06a85bd4501390d50b628d25ac12a26eea20a1c2544dda24c0564a89bd60a2b8095137a88047a92a26edd008c83544deb6100336289b1aa82870d50b76cc0115c2a26ed8087708544ddbb111d10a89bb4e0232255137ad8050c98a26c6b0621d3144ddb0614166289bb71c1d82151376c183a418a26f5828ac83144deb610282e289b,0x22e80d1632a26ee801a256544dd8451ac0ca89ba01a359195137aa04514c6a46f642d3488d48dd40d17111a91ba6823582351379886d0252a26eb1a5204a544de10dac414a89b8362189695136c69691052a26f0868625a544de1690c494a89b948d6c2050cc5137511ad50021caa16f22355050447542d9c45b01c1d80a89bc4894d04670551377116e8084e0aa16ee22d3a01191544deaa0a0872a85bb60383a21513729a08cc4aa26edd010989542dda7402306a89b,0xeb2821415a85bb7404282b50b769d008456a26c6aa0a2c2d42ddb010f406a89bb76221a2351376a1b01616a16ed3809488d44deb6018384a89b1ac18894b51376e383304aa26ed8307282544deb00941a5a89bd60a2c20b51362d9862226a16ed80e1087544deb2822c09a85bb66044a1350b769d00a446a26eea210199544dda460e112a89ba343452235137a9a058446a26f5b002254d42deb6004589a85bb41c1c2255137ac03112a6a16ed808d604d42deb081458ca89b,0x2c4bb4041aa26d5405b30c428d42dd446b54008b1a85b988b603838455136b21aca085606a16e222d430c458d42ddc45ba021581a85bb88b4e804a4351376c070701aa26f59410a88d42dda8618895a85bb74042a2350b769d009416a26c5b30c142d42deb5400585a85bd6501580b50b76ac301616a16edd005602d42dda300ac85a85bc2a128a4b5237ad1280616a26f5828a602d44ddb80b8185a89bd4402634b51376e804a416a26f5aa0044ad42ddb01c1c06a89b,0xd026b9306a85b982d6960d523744d70301aa26c0d2a8c53542de10db9c06a89b016b8b10d523785150721aa16c51a4ac83544de62c16026a89bb84d2960d513746905c41aa26f0b2c0c83544dd1a4a1906a89b62cb3020d513780d59121aa26c6129ae03544ddc2636306a89ba14dae80d50b746950701aa16e0d820e53542db1a5a0c06a89bc2d08390d50b63096e701aa26f012dcc83544ddc25c6306a89bc25a3420d513784b58301aa26e0d430653544de12d81906a89b,0xdd70803b1285bd6c00872a50b62c18d11d4a16ed0707603144ddb0119c15285bd61028b0b5137ac20514c6a26ed5002358d42dd586046b1a85bb08a3530351374d804d486a26eac30234ad42dd8451a911a89ba6c026a0b5137aa2280e98a46f5408a2b3148dec85a6962291bb8117031c513750386ac88a46e9a08d5c1144d8a3432b22a89bcc584580d513798971b08aa26f0a741611544de14e90322a89b00ca3466d5137468650c8aa26d8b0d9811544d817528392a85b,0xdb8e06c11a89bb60c2520b51376c1853016a26f5a8801d3148ddd44203a6289bd44228a5c5137691839488a26e8d0d1591144dea6816322289bba884066c5137691838458a26e8d0d1487144dea681610e289b18586d60c513606969a198a26edc084e83148ddc6eb9806289bbae10072a50b7ad80111d4a16f5b0022b8942d8b063458d285bb41c1ca445137ac0310e54a16ed808d5c0942deb60044ad285bd6c008b1a50b7683838458a26f58062256942ddb011ac0d285b,
0xeb6014384a89bd6c03066151363583111d2a26ed830a216544ddb8e0cd82289bb60c1ca415137ac0250cd2a26f5828b190544deb6102885a89bbac20116351376c0709486a26e53411ac0d44ddba022b81285bb4e8056445137758401616a26e5340d602d44ddba015c05285bd4502b90a50b628d25a416a26f3a250293144deb0505c06a89bd4403334c51376e8056418a26f5b080298d44ddb011ac05a89bb7620ba22523769c067418a26f5b00a212d44deb6018185a89b,0xdd61003b0a89bd6a800ae150b7aa8281632a16e5340d5c0544ddab0c03b0a85bb7401570150b7a8a02ae42a16c51a4b590544de744a04a4a89bba88282e151376893006b2a26f5828a5c0544dbb80d4630a89bd4402666951376e804ac82a26f5b081433144deb5400872a85bd5414111d50b76c0707602a26e534119c1544ddba021382a85bb4e8046455137ad8400e98a26c6aa0a2b8542ddb30041ae289bb6021eb0151376ec442e88a26ed43601d8542dda7012b22289b,0x65235b081438544dd245d6100876289ba88d6a80115c50b7911aa82822c6a16e622d80e0e52144de244a6823570289b888b50c310ec50b77116e80855c0a16ee22d3a012b2144deaa0a08ae285bb60383941513729a08d588a26ed430c439542ddba021562285bb4e804ac151362d9862146a16f5aa00458d42ddb01c1c22a89bd65042b0350b76a18622c6a16edd010ac0d42dda7402521a89b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf36 : Safe 3 [3968,2144,2072,2054,1104,1029,584,321] :=
  runRoot_sound 3 (pr := [0x14401191004688023440118044010910042440109100424401088800144000a20004440000344000a200051000210000008800000423340118010000004800000208cd004600400000120000008006680230230000190000004800000288023000cd00460460000320000009000000510046340109a0084d000268001,0x211004645011a2808c88023]) (cr := [0xe0a8a1986a91bcea0211ac50b635401ae58a16c5c02363b142de0ad8f114a91bd4235e82c50b76a0087358a16eea808457142d8b7008bb2285ba15b06219523768468d038a16f54011657142ddd50058b2285bd6a00876450b76a03115c8a16ed06e0e05142dda80c5d12285bba810b15450b7ad0210ea8a16f5a0521c5142d8a05c6c6a285ba2d9832115236e8171b028a16f500b1655142ddb80460ae285bd4608c15c50b7aa0291638a16ee0153607142dd401c2cae285b,0x1588150171b1c50b6a9142b660c82a46f522d08dc1c1142da643a80b8d82285b588d50058b2c50b62a02e35c8a16e856cc182548dda11b8312285b750171a2450b7aa00b16c8a16f5a808457142deb501488e285ba15b3021952376846e1038a16ed406a607142dea802c4b6285bd6a02074c50b79d4051618a16c5c02ba33142dea1562c06285b7700ad80c50b7aa018b298a16c51aa8c83548d8c1582b26a91bd42b3160d523706ab0059aa46f05631483548db0ae82906a91b,0x1d42ae820c52375d58082c2a16c6aa015ca542d8ba00ac74a85b816b7382950b7ac0abd052a16f50150e4a542ddd54020aca85bc14b4382950b76c0a8d032a16f50150e4a542ddd54018b0a85bb54028ce150b76c1707022a16f5500af08542dea0515c88a85bbac02315150b635805ae22a16c5806b634542de12da1c08a85b7601ae81150b76e80282b2a16f550022c7542ddd0046c0ea85ba0238591d50b6a11754042c58a16d4235a80843b142daa46b5014872285b,0x2a11755008c52a16d6206aa016b8542dac40aa01ad8ca85b588c14b6870150b7a916c0ae0e02a16d321d500d740542dac86a02a2b90a85b154035ae150b78296d0c42a16ed815c188542dbaa01ae10a85bd4054572150b635500b632a16f052da206542ddb02b840ca85bd54025c1950b7a80a8b232a16ee0b5a583148d818daa866291bb70503a0c50b76e2027418a46f6b54ac03142d8a35a9906291b9aa1ad609523606b50c598a46f056b1483148db0adc2906291b,0xe0a8a1994a91b146b54219523736142a0b2a46f056c1486548de0b6b410ca91bd42968219523628d6c6422a46c60ad1598548d81ad83168a91ba15b832215237a895d0422a46f5c2c2e84548d8c2d82b28a91b9a8c6d611523605ba0c5a2a46f0b631484548db16e82908a91bc2d1433115237b0b54a432a46f5404b416548de0ad98d0ca91b1ad505219523615d6e0432a46e852dc086548ded4545d10a91b635a80a615237aa18dac42a46f0b5600b8548d856ea1910a91b,0xec2852864a91bc15b18a095236c2bac1412a46f0568a1c2548dea14ae804a91bd72160059523735431b432a46f056ca086548dd0add010ca91bb90a053195237ae52d2032a46c51ad5182548ddd50d2b04a91b035ca50c952376a1a67412a46c0575ac42548dda14cc504a91b146b53221523735435ac12a46c0d6a18b8548de0ad62910a91b615b852215237a855d0442a46c51aa8c8a548d8c1582b34a91bd42b31629523706ab005d2a46f0563148a548db0ae82914a91b,0x3ad5000ec2a16c5d00ba34542deb0562c08a85b77402d81150b7a81687222a16f5b0081d4542de76014588a85b1601ae8d150b6ec035b022a16f58031654542d8135aa88ca85bc14b4511950b634b5012b2a16c296ea206542d8b50d448ca85b031b5562152376a1b52c42a46c2d6e1608542ddc15a1c10a85b348146b546415236b103056c1592a46d1226a8636b0548dea401ad5062ca91b588c15b18a415236990c2b741482a46d6230568a198548dac86a14ae820a91b,0xbd600ad10a85bc14b5d02150b7a80ad0e42a16f5aa01056542deb540288ca85bd6056881950b76e802b032a16ed58006c6548dea02b448ca85b16a80672950b62e802d1d2a16edc14ce82548ddaa001cd4a85bb4058392950b7705ad2c42a46c0c6d5438548ddb8281d10a85bb71013a215237b5aa56042a16f5a8081d8542de75014590a85b1700ae8e150b7a8558b042a16ddc02b608542dea8062cb0a85b16e80276150b7ac0a8b032a16f55001656542dea02a2c8ca85b,
0x22c031b1d4a16f036c788a948ddb0021cd5285bb7401182b50b76cc0222c6a16f5500a458d42ddd0054d81a85baa0070b2b50b74054e1646a16ee802a688d42dd500385b1a85ba02a70b2350b6ea1862358a16ed580c43b142dec85b8962291bab018d11c50b615d4d0e08a16e90aea191148da846b5402074a85b4c8cea80516150b7a902e802ba32a16d643581562c0542de643ba00ad80a85b588d54018b2950b6b21a80ad0e42a16f61285438542deb02ac510a85b,0xea8022cb1a85bbaa80162c50b7ad50021d8a16ed500c457142ddb01b8381285bb5403174450b768188ae44a16f5aa00457142ddb01b840d285bb54031a1c50b768188b234a16ebb300458942d8ba006c75285bd6035e82a50b7a80687254a16eeb00858a942deb6010875285bd6c0290e250b62c02e3634a16e836cc190948dbb00b8d81285bd60058b2a50b7ad80422b4a16f5b00a446942dd06d9810d291bb601a981a50b7ac00b12d4a16ebb808458942d8d6006b95285b,0xeb5014872285b150171b1c50b742b660c82a46ed08dc1c1142dba80b8d82285bd50058b2c50b7755008456a16c5ba008bb142dd08db0621a91bb60468d0350b7aa8011656a16f501522c8d42d8b74013a6285bd6054580b50b7aa800b296a16f50151642d42d8a35aa105a91b9b0a1504b523782b60a416a46f05b5a082d48dea14b4105a91bbaa80414b50b782968701aa16ed8151a02d42dea0222c95a85bbaa02116350b7ad18222c6a16e856c1882d48dda1622c11a85b,0x8ba00ae8ca85bd60558b0150b6ee802b602a16f550062ca542dea02b4390a85b146b5464152363056c1592a46e6a8636b0548d81ad5062ca91bc15b18a415236c2b741482a46f0568a198548dea14ae820a91baeac0422c50b63550035caa16c5d0046c7542de08db1e22a91bd6046bd0550b76a8010e6aa16f5011a1c9542ddd5402314a85b1aa805ae150b62a806b632a16f052da1c0542ddb02b8380a85b754035d0150b7a80a8ae42a16eea80858b142deb5010876285b,0x1508baa8042c550b6a11ad500843aa16d5235aa01487142dac40aa0171b1a85b548a11b660c85237a916c08dc1c0a16d321d500b8d8142dac46aa0058b2a85bb88b40588ae450b62a805c6b8a16e846d9830548ddb0237062285b75402e34450b7aa80162d8a16ed01622b9142deb5402115a85bd6a80522350b74236cc086a46ed811b840d42ddaa01a981a85bd5400b12d50b7680b11646a16f5aa0103a542de754028b0a85b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf37 : Safe 3 [3968,2144,2072,2054,1104,1029,584,304] :=
  runRoot_sound 3 (pr := [0x80040000600200003001000018880000c440000622000031010000188080000c84000064200003110042420000344010910042440109080000d10042220005100028800108000004400000220000011100001998004cc00266001]) (cr := [0x854e37061491bb95042ac490b6f03550295246f614aa032a48d854d38541c91bb9504570290b61616e2585246edc40a982a48dbc2915505491ba3106a19a9237a836b0605226c2c2d34b0a48d8b811752d489bd41b5880a913616169a435246f0350b582a48db14a17505491bd8554d2c2923635429a235216c1bad60a0a48dda30a5909491bda8428a5a9237b0aa9a435246c1bad6102a48ddd4039845491bb81caaa439237711955487246eac31aa90e48dab8635521c91b,0x1348b703954c892370900636a2ab1246e223642aa696248d9646a085ad30489b8480a9c6e0d09236b2172a0855c1216e2202c2aa696248dea085ad22489b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf38 : Safe 3 [3968,2144,2072,2054,1104,1029,584,296] :=
  runRoot_sound 3 (pr := [0x108802322808d1404644011a2008c8802344011a2008c0220084880212200848802122008420000011000000880000044000002446600322330019119800c0008cc006000466003000233001820000009000000480000024000001198004cc00266001]) (cr := [0x1a26a4094a71362c205d4c4e26e818a1a4a9c2d8d2836911389b035b0ab0270b7853604294e46f0bac28d09c8d8a6cc1521391b12d2ae10270b785305a424e46f035514431c4dec2a204a6389b1aaa4580c71360d42e1298e26ee15102531c4d81ad85511385bc2eb0aa0a723625a551064e16f0a60b4229c8da6405ae84222b91b4c80a5a56a0470b79914852ad402e46f521618855c8deaa10310ab91bba014aa1470b740a561628e16c53740a845c8d8a6858588b91b,0xcc0d540a5391bd81aa006a7237a90b0c684e46f550818d09c8d857086d21391bca0a2d10a70b614b56101ae16d512d83029c2de0a5a2846385b035aa220d7237aa025409ae46c58adc0831c4dd0a558106b91bd8582908d72362e21514c4e46f5500c6829c8d857096905391b985540a4a7237b0aa00694e46f50b0c6829c8d854436919391b97103214a72376cc0142c4e16ee8052ac09c2dd02958591385b1a506d842713784350a21ae26c695116035c4d8b88b8485389b,0xe50516a10b85bc14b42a2170b6b0b85a142e16c296ad4405c2daa25ba040b85bc14b44a1170b606b545482e46f5404aa825c8de54096908b91b1ae42d06171362c56cc082e26e852ad4105c8dec2c16908b91b0353545417237b21442852e46c2d7158505c8dea142b0a0b91b990a29a117237b4155aa02e16e8d2a14185c4d8d2aa2980b89b17217032171373216814a2e46f2a04b5025c8ded4296a20b91bda8428a617137605850652e26ec0a8d4c05c4d8d4296520b89b,0x18c802cd5152870b7191b09422a0ae16d323612d05511c2da6405ae84234391b4c80a5a56a2070b79914852ad410e46e320694236c21c4d85ae84222b91b0a5a56a0470b74852ad402e46f086aa2885c4dd1a544510b89b1a5548b01713621a85c252e26c5c88b8485c4dd13544094b89b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf39 : Safe 3 [3968,2144,2072,2054,1104,1029,584,292] :=
  runRoot_sound 3 (pr := [0x422008c8a023450119100468802322008d1004688023008802100344010a20084200000110000008800000440000022000001330108010000004800000240000012000000900000046602100200000090000004800000240000012000000a1808466021]) (cr := [0xea298304ca91bd6c08070d50b6161ac099b216ed8308d03542deb6080346a85b145ba26095237ae0a80e12a56f50ac0332644dea1515c04c89bd8502b5095237ad1280d12a46c31758a83142d8c25a1386a85b025b828cd50b7682867443226c614d0ea8548d863585516285bcc5b0ac0d523606b304598a56ed2b07608744de1694c412a85bcc1b00aa9523618bac2858a16ed0561606644de12d2840ea85b985235099523618ba95448a16c036e2839548de02916b50a91b,0x1b4141e80d9136c4d70501aa16f014cb422d48d8c0d81535a91bb85b0ac0b5237695843447a26f0b660882d48de16957411a85bc0186d0ab523630a6c08d6a46ed0561087644de12d2b415a85bc0530d0ab5237803695446a46f03750888d48d8c29c2951a91b4c80c5d6154450b6a9170d6c2982a46d62003acc11714ad9c45a0ac1d80c89b588c25a5310550b659198a6c02a2a46c036e8133548dda0ac1d10c89bc0da1070d523770d6c2832a46ed0560e0a644de12d2ac0f285b,0x1c01b4aa1c523781ba84438a46c614e14a7148dac40c29b02a5a91b548b86b614435237311682b0708b226d523036cc110d48de48e12d2ae81a85bc48c0530da135237682b0701b226d8a6e8103548dd18d08585a91b16c03294b50b62d8065616a16ed806aa02d42ddb0612a05a85b16c136a0b50b7ad1a04096a46f51290842d4adea1514c05c89ba2e84540b523745c282a16a46f5c210222d4addc35b0a05a91bb4158380d913784b4ab066a16f514c1822d48d8c25a1585a85b,0xe16cc1320a91bc2d29d10450b73020da1aaa46c518d8550d48d8c29b02a5a91bb41584a43913784b4aa206a16e6148d484d48deb60403a6285bb60c2b40c50b7ae2040d18a56c516e8882d48d8ba2c0326295bd42a0b80d913785a10a616a46c61a506a2d48d8a31b1505a91bb4143580b913730a681516a46c506c2b0ad48d8c0d81535a91bb4ac0d823d13785a551046a16e6046a42ad48d862ea5582285bc01b4aac4523601b715438a46f03750991148d8c29c296a291b,0x85455b40cc85bb601aa70150b76c184ad02a16c5b04dab0542d8a2dd1320a91bd68d020c95237a894841c2a56f50a902c6644dea1514b80c89ba2e845681523745c282d42a46f5a2500b4548d862eb0aa2285bb86b614c1523601d6608b8a56ed0560ec0644de12d29882a85bcc5360151523618bac5602a16c612d0ab8542d812dc158ca85bb4141eb019136c4d705602a16e6148b434548d8c2d853a2285b181b02acd523770b615982a46c0d660a1654adda560cd82689b,0x14c80c5d6156050b6b1030a6c0ab2a46d522e1ad8516148dac4007598285a95b988b415839489136a9181b660990a46d62309694e88142dc244c2906d0d291b00dba05595237682b07283226d8a6e8150548dd18d08570a91b18536054b523770d6c2886a46ed0560e11644de06d98221a91bc25a55d0350b780a61b426a46c5b00ca3a542d8b6019570a85b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf40 : Safe 3 [3968,2144,2072,2054,1104,1029,584,290] :=
  runRoot_sound 3 (pr := [0x211004645011a2808c88023440119100468802344011802000001100000088000004400000220000011000000802000000900000048000002400000120000009000000466021004000001200000090000004800000240000012000000a1808466021]) (cr := [0x194816e8298c151362e801a9caa16e2b411589942dea01a8392a85b8ad04581e50b7a806a123aa16c5ba0a606544de560a0466a85b8ad02b80e50b7a8c057212a26f5d2801d2544d8a35b1304a91bb50580ac9923775804641aa26f3a8502a2648d8ba102b36289b17402a8cd50b756a73a042a46f502a0e43542de1a0a6b10a89b17402d64c51362e00d51caa16e2a08ae0b942d8b70a6310a89b174205a5c513715a08705ca16ed0315a47542d8b7414b10a89b,0x1d7420510b513715a05d016a16ee840b602d44ddc05a0c85a89bd74a0034b5137ae8284096a56e89a90a02d4addd6012905a89bd44b0034b513715a08b066a16f500d424ad42d8b7414c05a89bb483a0a235136ee801505aa16ed0321642d42de1a0a6911a89b16e00a96350b715045d056a16ddc052a09542d8b70a6111a89b16e80156350b715a08d056a16f5029424ad42d8b7414911a89b988174205acc5136b202e801aa3aa16f2222b4115c1942dac86a01a8392a85b,0x116e8015ab50b715a08ce0aa16f502942c8d42d8b7414962289b16e80274c50b715a06701aa16f502a1642d42d8ab41ab06285b146b6220b5237aa1280c98a56eeb00ac83144d8c16a0d45c91ba3434506351376ec51a046a46f500a164ad42d8da504d11a89b16e022a4b5237ad18142c6a16f2a082e0954cd8b7086b06289b98816e80152b50b791115a08ba06a16f321dd00a541542ddc45a0628591a85b94816e829843513715a08b846a16ddd00a509542dda0628591a85b,0xe560a058ca85b8ad02e70150b774205ae02a26ee02d05c8544deba500174a89b146b626415237ae8284192a56c0b951616644dd13521380a95bbac0256415137ad42805a3246c5d0816b3144d8ba006a8ea85b8ad04570650b7a806a0e4aa16c5ba0a630544dd1a1a2b06289b17402ab1950b7690740e88a26ddd002ac1542dea0542b90a85bc3414d2c451371dc064292a46c5b802a3b142d8b803558e285b8a822e70550b6ee0295608a16c5b8530b1144d8b71022a5a91b,0xc64477103214a91b98816e80151d50b6b202e801aac6a16f2222b411738142de643ba014ab0285bb88b40c50ae450b72902dd0530b0a26c5d003557142dc56822e62285b77402954450b76818a15c8a16c5ba0054ad42dc56822e81a85b77402950550b76818a1646a16c5ba0a610d44deba102870a89b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf41 : Safe 3 [3968,2144,2072,2054,1104,1029,584,289] :=
  runRoot_sound 3 (pr := [0x9000000480000024000001200000090000004800000200cd0046099a009480000024000001200000090000004800000240000012000000800668023200000090000004800000240000012000000900000048000002880230133401280cd004640000012000000900000048000002400000120000009000000510046,0x211004645011a2808c880234401191004688023440118400000220000011000000880000044000002200000110000008066802304000001]) (cr := [0x10c2bac421b0b76c050b842e26edd9154031c8de56c01a10d85b182d606a1b0b69919aa04b412a46d1235505043854ad9c45b8ac0d82389bc48cac044681b33689154148ce02a56d1205506a63054addb8ac0d12389bcac044611b33754148cc42a56f5505044654addb8ac0c16389bcac044419b33754148d032a56c5506a60654adeaa0a0384a95bcac023409b33774084741aa16f550081e254adeb6042830b89bb7158580c7137958086843666e8991c2885c4d8d6054d10b89b,0x1146b544097237ac0a87013626f216815425c8ddaa601d04a91b182d28a89723628d6a4442e46f58102f086c4ddaa019d04a91b182d01aa97236990185758a03616e922d80a1ac05c4ddc45bb228d02391bcc8772a06b0150b7711ad43414a2e46ed80a1a885c4ddb8228616385b772a06a2150b76c050d052e26edd91440b1c8dbb9503414a85bd6a1a0a8972376ec91a018e46daa2d2303148deaa5003a6285b146b5220c7237ac0847813626ed500ce82548d8c1680d46b91b,0x1ba5084a1950b76842e1232a16f55281056542de56c01a04d91bba5083a2150b7a8428b212e26f552811d254cdda42c1d10c89b6a8b7042190b62dc42ac43226f550501c254ade56005a14d91bba0423a2950b7aa8040f12a56cd2051ad51105c8da846a84b0064a95b388d60541701b136a9150b460cc2a46ee22d5301590548d9c40c16941a8b91bd60541621b13750b460e12a46ed5301582548dea84b002ca95bd60541819b13750b460632a46ed5301486548dea85840aca91b,0x1182d28351723628d4d5102e46ed80ac2c05c4de56c04340d91b160c88b297137695a81a02e26eea3152b0644d8615d6280d85bb60286b0171376908e0e89226ddca81ac0542deb50d0528b91bcd5025a095237aa82821c2a56edc5606c11c4de56020b42d91baa0a4670152b62a8353182a56d1235508a03854ad9c8656c00b40d91b988ba508474150b7a916842e0e42a16d4235528103a542de56c00b08d91bba508462950b76842e0e42a16f5508a04654ade56c00a0cd91b,0x2990185758541616e922eb08408b1c4dcc45b01584a4389b390cad8082d0b23771144b91a440e26ee22d2a602b2148dd8461a0aa12c589bb602b0941713795b010585646e897234811c4dda54c0560a91b0c635517191376c056108ae26f2b6020a0ec8db18d428d4c89b62d446121b1375e06a8053226f5508a03854ade56c00b40d91bba508474150b76842e0e42a16f5528103a542d8a35aa220b91bd509600c952b7ac0a82e03626ea168c198548ddaa602b20a91b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf42 : Safe 3 [3968,2144,2072,2054,1104,1029,584,276] :=
  runRoot_sound 3 (pr := [0x422008c8a0234501191004688023080000044000002200000110000008800000440000022000001100000099808ccc04666023]) (cr := [0x8b5019474c85b16a032ae190b7951601532646f2b00a5a06c8ddb8055380c85bba0414741b0b62d426d583216c6154b590644ddd42803a4c89bba84282e19137685850633226f0aae6290644de172a2b20c89bc2ab59101913786a8d9583226f5b0214330c4deba054d62189bb6058505c31376e2b07603226f2b0115a06c8deb02a2b22189b1ac0a9ac4313740d6a4c18646ee42834350c8ddc2d4102e191bb7141eb019137684740e88626e85ae09910c8dd7901602a195b,0xa6466a812d40991b448d6a02141d3236891ad4342ab0646f1232a04a684cc8d9c45b8ac19b0489b390cac0452d0b2378916e01429d0646e122e8110a3c0cadd246b50808ad191bca8129a1a32376e2b06689226f2b0114b0ac8ddb8050a62991bba04428c632b7ad4042856646f5a868550cc8ddb8ac1982c89bcac045283b2376e0142a86646ee8110a60ccadeb50808a9991b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf43 : Safe 3 [3968,2144,2072,2054,1104,1029,584,274] :=
  runRoot_sound 3 (pr := [0x8440119140468a023080000044000002200000110000008800000440000022000001100000088000004cc04666023]) (cr := [0xdb822a062c85b634aa8a443136f5540d488626ee0a54288cc2ddb0141e82989bb484741439136c69551602626d8aa8c2c84c4deb50300a9991b154c28ad190b756230a133246ed21681d0644deca816b40c85b6a8b7108192362dc429583226c51ad4990648dea85a0168c91bb44500d593137ac0852f03226e8d6a0990648ddaa00b3a0991bd6a100ad13236185758a88616ee505a0350c2dd585b004e185bb60283b84313756a8e7403246f2b6015a10c2ddd90b006a185b,0x532030aeb1580c2dd445c14a850e185bc488352a8a2331374916c0507ac0626f122d211d03a244de6431a554530189bcc87aaa06a603137491ad40c02b4646e0d4aa2870c4ddb0141ea2189b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf44 : Safe 3 [3968,2144,2072,2054,1104,1029,584,273] :=
  runRoot_sound 3 (pr := [0x21100461000000880000044000002200000110000008800000440000022000001100000088000004d004668023]) (cr := [0x1390cad808ad03237a916e8110f40626cd22d2b501e80c4d9a45d462a58c189bd44ca821c31376c0560e88626f2b6022b08c8dd12e46b02189bb4ad4078431378682a8456626ed80ac1c14c4de56c04541991b1a82ad423323635a811646626f0d0550d0cc4deb5408070d85bca9160099b23795b00ad02646ee94209d0642dea10a2b90989bd6a8200d1b0b628d6a8982646f542d80344c8dda22980ac989bd60545701313790b40ad42646ed53009d04c8deb5094068991b,0x1348146a6a89832366917510a1438626f5235132a088cc4d9c45b01583b0189b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf45 : Safe 3 [3968,2144,2072,2054,1104,1029,584,268] :=
  runRoot_sound 3 (pr := [0x81000000880000044000002200000110000008800000440000022000001100000088000004400000266023]) (cr := [0x3a11ae82a0832656cd23542d80168c8d9845a2298035989b388d605452e03137a9146b540990646ce228570a0b50c8ddc45aa601564191b348d6a12805a3237688a600ba626f581514b10c4dd1ad50260991ba15c282e232376a9805582646f5d054102ccadea85b0029991bd60545303313746b540886646e8570a0a8cc8ddaa601521991bd7210811332b79d404541a646f354094854c8dcb8059522991b635c850653136c58acc08a626dd0a2d4114c8dd0b085462995b,0x9a40a35aa264191b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf46 : Safe 3 [3968,2144,2072,2054,1104,1029,584,266] :=
  runRoot_sound 3 (pr := [0x4100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x158816a80651d30b6b102d500cab8616f1232a458054cc8d9c8656c02968191bd48b740154e030b731174a1051d0616ce42e015a0b90c4dd440b54136ac185bca916015a323795b00a584646edd0055310c2ddd2841462985bb805682e431362d500ca56616c5aa01958cc2de56c02941991bb7401550330b774a105286616ee015a0c8cc4d8b54136a1985b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf47 : Safe 3 [3968,2144,2072,2054,1104,1029,584,265] :=
  runRoot_sound 3 (pr := [0x42000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x9646621aa8a2189bac8ac695114431373116c0560e11626ce432b6022941c8de6431a5548b0189b2c8621a85c253137590c5c88b848626e322b13544094c4ddb0158380d89bcad808a427236c69552288626d886a170b0c4db17222e12189b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf48 : Safe 3 [3968,2144,2072,2054,1104,1029,584,259] :=
  runRoot_sound 3 (pr := [0x440000022000001100000088000004400000220000011000000880000044000002200000110000008800000440000022000001]) (cr := [0x532205adc0aa242dcc45b0158394189b390cad808a585236990ea805c551216ee2289723590244ddc45a54c02ac191b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf49 : Safe 3 [3968,2144,2072,2054,1104,1029,580] :=
  runRoot_sound 3 (pr := [0x4c8800a20000001300001880000004c88042600001000011008400011008488800a00644005300001880000004c880426000012200051000220000180001100840000220108000022010991001460000332201098000040000440211140428a02145000a2800444402120000099008444021220109100848c00246001,0x1322002880000004c00006200000013220109800004000440210100000008800000044000000264400510000000980000c40000002644021300000a2008d1004600002201080000440210800000044000000264400510000000980000c40000002644021300000a2008d10046880230000110084000022010820000001,0x144000a20004400003003220028c0000664402130000088c8800a2300001a28085140428a0014500088880424000011100840008804210000000880000004400000022000000110000000880000004c8800a20000001300001880000004c88042600001000011008420000001100000008800000044000000220000001,0x9910084c0000288023004000000220000001322002880000004c0000620000001322010980000510046880230020000001322002880000004c0000620000001322010980000424644005000c8800a20000001300001880000004c8804260000144010910042222002801910014c0000620000001322010980000488001,0x2644021300000810000000880000004400000022000000110000000991001440000002600003100000009910084c00002880230100000008800000044000000220000001322002880000004c00006200000013220109800005140468a02300800000044000000220000001322002880000004c0000620000001,0xa280044000012330109980848cc0426602133010998084d0002680010800004880422000000110000000880000004400000022000000110000000880000004c8800a20000001300001880000004c8804260000104000000220000001100000008800000044000000220000001322002880000004c0000620000001,0x99a008c00246802533401284468025180000c8000002600001001a008c480000668021340109a0004d000208802322808d1404644011a2008c8802344011a2008c08c00006344002a20084d1000a8802122008491000a88021244002a2008444000a20005100022000018008a0232300001a28085140428a001,0x11000000900000400666001200000090000004c0000233000998004cc0021000018440119140468a02322008d1004644011a2008d100460460000311004244010910042488005440109220015100422200051000288001100000c40000024000010cd004633401280c00006400000130000080048d004a002468025,
0x111004645011a2808c880234401191004688023440118268a0251180000c688021440109a20085100421000000900000c400000220000012000009980848cc00a6602123300299808411004645011a2808c8802344011910046880234401181180000c44010910042440109220015100424880054401088000062000001,0x480000024000001300000a2008c24000030440119140468a02322008d1004644011a2008d1004604600003080000044000002400003100000088000004800002233300280ccc042400000130000190000004ccc00a60000119808408ccc00a46000031998084800000260000320000009998014c0000286021198084,0x244011a2008c8802344011a2008c20000011000000880000048000062000001100000090000043340118cd004a46000032000000900000048000002600003200000090000004c000020cd004619a0094800000240000012000000980000c80000024000001300000833401286680232000000900000048000002600003,0x880000044000002400001340119a008c11004645011a2808c2000001100000088000004400000220000012000018800000440000024000013301199808c11000018880000c44000062200003110000188000004400000220000011000000900000c4000002200000120000099808ccc046660230440119140468a023,0x880000044000002400001020000011000000880000044000002200000110000008800000440000024000031000000880000048000020200000110000008800000440000022000001100000088000004800006200000110000009000004cc04608802308000004400000220000011000000880000044000002400003,0x4400000220000011000000880000044000002200000110000008800000440000022000001200001880000044000002400001040000022000001100000088000004400000220000011000000880000044000002400003]) (cr := [0x1da896141ca8b70612e2c59516f696961092a2d896629816545bd4484641ca8b7911858358c19516f3235830b1032a2dac4603589886545b988d34b5840ca8b6b1025d626019516d3236744b1032a2de446160d6306545bcc8d60c2c40ca8b6b118096a6219516d6226d744c032a2dac40bae89806545bac8ce890640ca8b71113512a2c69516ee206b0031ad2a2ddc80b00a627a545bb111a0073574a8b71100646e6269516e622eb31610d2a2da6407062b0ba545b,0x812cc50ae545bd2c14e41ca8b62cb314039516e6a2223072a2dc17094b1a545b97082e40ca8b604b326299516f4d2d61032a2d8b2cc9806545bd9d12c40ca8b7858358c19516f5830b1032a2de025a9886545b9b5d1300ca8b62eba26019516f3a2419032a2decc5b0a12545b1a500d6a4a8b62d19181c9516c6a294c492a2d8171898b2545bd35a58424a8b63510a62c9516f6744b0852a2de025a588a545b02598b154a8b7851296229516c59662c052a2de144858aa545b,0x4414e544ae22dec2c94d09c45bd28845c1388b7acc406859116c5b82a58d222ddc2c18a0e445bd28045d1388b7b0b21a857116e5a40b908e22d8b70a730a445bc2ca0d42388b625046aa57116e3224a291a84e22dcc46a2e3580a445b950b8583161488b759166008d627116d3236744b0a12a2dc44417094e62545b8c897082e284a8b6b11809694c49516d6200966298b2a2dcc469a5a5842545b58816598a604a8b75919d1211909516e0b84a7072a2de025a508e545b,0xd98023589c45b17513109c88b7751085439116c59a9a807222d8b7054e0e445bb85468c1c88b62ea260d19116e4a28d502e22deb3515a06445b16e0ae60c88b770b066819116f61653508e22ded40a6851c45bbac390a2388b784a6e0847116f6a252a88e22de16c06a11c45bd4438542388b7b0b25a817116f5a3401a3222deb3015a06445b1b50ad60c88b7a8d056819116ecc00d542e22d8d04c42b5c45b1a0a60aab88b720a46a857116c68298a8ae22d8835310b5c45b,0x14c8d98b25a0a88b7311641a8a817116e6434b661502e22dcc84d6c01a06c45b548d8416c60a88b7a91741688817116ee22e9801542e22dc4409a0c88b5c45b5881a086b16a88b6b1004a756255116d62358210e8aa22da640ce0a6515445b3981a014c56b88b6b103414d6255116d3236164a6a0e22dca80ba89886a445b8c8928a46a8388b7711acc40ad09116e2205b82a731222dca85c2c18b42445bac8b30046aa388b725148d427116f5171ac05222ddc2c18b0a445b,0x1d65108a1a88b625971a035116f6105a606a22de105a688d445bd2d80540b88b734a28a817116ee9a50d03622dec20b4b11445bd05d2840b88b7b3164b415116ec8351502e22de96cc2a05c45b9ad80340d88b7b082d8c15116ee82d1102e22ddd3002a85c45b13419116b88b63410d62d5116c59880ecaa22dcd0522a15c45b1ac18c62a88b6340298ad7116c5831ac4aa22dcc8696c02a05c45b9889a514540b88b772174d28681b116d5236105a588a22dea4682e94205c45b,0x3ac108543b116c6b063107622d8b063508ec45b1741886a588b62c1a909cb116c088eac4b622dcd0515a06c45b17414a62588b6340296acb116c4d0641d3622d8d60b0346c45b160d604cd88b63412a629b116c5980ad43622d8d60d1306c45b1a016354d88b62c1aa621b116d323662c94d0a22dcc45906a4541c45b990d2d808a8388b731134a291507116e6426b6101a1622daa46c20b4c61445bd48d05d2828388b771174c011547116f01643456a22d8165c688d445b,0x3aca005633116c6b28a1a8622ded28a0270c45bdad41dc2188b79d16e0843116c5d28a988622de705a2a10c45bd98b2d42188b76e1a00d43116f51650138622deb4409d10c45bbb4013a2188b7b0a254c43116f3174b508622de744a3210c45b8881341910ed88b7a903582981ab116f54058353027622dac40d0435316c45bb881662056a588b731134148ad0b116d5206b063131622d9cc0d00a6356c45b588160c6a62588b635829813b116c6821a857622d8129d508ec45b,
0x75234174a1a0622deb05d004cc45b174d4551988b7aca205433116c4b2ea806622dec20b4a0e445b4c8d98b25a8188b7a916e1a401a3116f5235164a026622dcc80da8a2b50c45bb8816cc056a188b732135b00ad03116d5236105b130622dea45d05a2340c45bb88ba6003aa188b7a8b2501a3116c6d4515c4622d8b6602b88c45b9ad80561188b7741688c23116ee9800ec4622ddb869004cc45b1b514551988b62d980aa33116c4d35a806622dec20b620cc45b,0x373331134a2915a1116ce666426b6102b4222d9cc2a46c20b4c4c445b990d48d05d282d088b772371174c010ea9116f522dc348404e22dcc80da8a4551c45bb8816cc40aa388b6b11aca210a87116d6204b2e3500e22daa46c20b4c41c45b588d6500856388b776141a227116e8d303444e22dcd28a4509c45b9ad840a1388b7aca010a57116f523582e8034622dea46a2c9404cc45bb90174d456a188b731134a28ad03116ee42e9a515a0622daa46c20b4a62445b,0x1d45850a2468b78096a3448d16ee12d20291a2ddb8050d12345bd60a7542468b62eb0aa048d16e897142891a2daa4614596206345bd48c28b2c08c68b73112e1ad0818d16f522e940b1031a2dac46a2c08586345b988b8616850c68b7a916e9808118d16e6226d65a1031a2ddc44b4694206345b358bae9a040c68b673035a250a18d16d623516442831a2d9cc2646cc5929a8445bb88d48b70d2101a88b6731a91a8b252027116ce666406d4522b5222d9cd5c40b662056a445b,0xc17094e16345bc04b4a12c68b604b3142d8d16f4b05390b1a2d8b2cc5016345b9a8888c2c68b7ac1702148d16e6d65a1031a2dcb4694206345bbac02142c68b635a250a18d16f516442831a2de105a8d12345bba0b480a468b770a0a1648d16ed18c42891a2dd94058d12345bd28a7542468b760b8a1448d16f0a2cb0851a2de025a688a345b02598d15468b785129a228d16c596634051a2dea2c8450a345bc20969a1468b7b406d0848d16eeb00a5091a2de1419858a345b,0x2a91851658508d16f523582e10851a2dcc44daca6842345bb88968c6508468b7a9175804a508d16d623516028591a2dcc40d68c6852345b588d4590a14468b736b29a028d16e5a3194051a2ddd601290a345b18594d11468b635a31a228d16f5164280b1a2de14596206345bd60b8408c68b72d18d0848d16eeb0095031a2dea2c08586345b1ad1a850c68b78516c2848d16f0a2d84291a2dcdad34212345bd750a1a2468b7a8a0a1648d16c5ba154091a2dea2c28512345b,0x1166a6a02468b62dc153848d16ee151a3091a2deb6006056345bb600b4a0c68b62ea62a048d16f5b00284b1a2dd12ea8406345ba0598d42468b770b488148d16f50253508e22dea290ac12345bb85c4212468b745c6a1048d16f0a3507451a2deb0522c0a345b17586501468b7b5801a228d16f0969a2051a2de146c688a345bb6018ca1468b62ca758028d16f5a3102651a2de129d440a345bd48ba816181468b771175108b028d16ee23598816051a2dac4512e31016345b,0x35118414ea244d16d6205b00c62b1a2dcc40b6018caa345b888b600b194468b6b11ac1485608d16d62059a9aa011a2dc440b6058ea2345b588a25c6a10468b76c0163058d16f58290a891a2d8b2e3740a345ba25c6a02468b62d8068a98d16c5b00d2a31a2deb0056c06345bd60a1580c68b62cd6a8018d16c5b02da831a2dc02cc6a12b45b80598d0a568b6058b1a24ad16f0a0c42c95a2d8d29aa012b45b80558e12568b705c6a104ad16c5d44c4291a2ddd4421512345b,0x1d0416d80a68b728a211ac4d16e8a2622c89a2d8b61d2811345b94518ea2268b728a6e1044d16f4b4115091a2d8b3535012345bd4512942468b744148d644d16ed82682829a2de96016c05345b1a4bac00a68b62e944b014d16ec12dc2029a2dd105a6611345bb01d98822a8b7a5029b044d16ee82918489a2dd829b8411345bc28b21a2268b76c0661444d16c690dd4089a2d8bac06511345b1ac07512268b79100586ea244d16f2204b29d4089a2dd440ba506511345b,
0xac46905a2c05345b588d66b2500a68b6b10269ad8014d16d5236105b2029a2dac46825b4405345b548a30b6182268b6b1170a0c1644d16d622d10e82889a2dac4694522c11345b508b30b0816268b6b1170b0c1444d16ea230a2c86c09a2de445b019a0a1345bc88974029b0268b79102594eb004d16ea205d2832c09a2dd44582537081345b92837502268b72e8053444d16e0a29d4489a2dd82537011345bc28b2580a68b7661341414d16f4b00b6029a2d8965d6005345b,0x194503196268b72d108d444d16f0a2994489a2d8ba536011345b9451a9c2268b728b8d1044d16f016434589a2d8165c6891345bd65108a2268b625971a044d16f6105a6089a2de105a6891345bd20b4580a68b7acd64a014d16c4d35b0029a2dec20b6405345bd04b6880a68b7441663444d16ee14182c89a2dda3190511345bd28a4582268b7741710244d16ec171a2089a2daa4614596405345b588b36804a0a68b6b11a5828b014d16d62059a5b0029a2daa46a2892c05345b,0x20587442d8d16f4a290a0b1a2d8d28c6a16345b128c6216c68b7741688118d16ee14442c31a2dda3488506345bba80a4a0c68b7741704218d16ec17542031a2daa4614596181345b588d20b48b0268b6b116c1318284d16d6234b0522c09a2dac40965c6c01345b548d8416990268b6b11a0969a204d16f482d22889a2dc945c6811345bd2c148a2268b705171a244d16f412d34089a2de14596405345bb36804a0a68b7a5828b014d16c59a5b0029a2dea2892c05345b,0x3291741691028d16d622e14188591a2dac45a31910a2345b948b281a988468b6b11a51485608d16d522e82e21091a2dac4582e35082345bb8506212c68b768c644058d16eca06a6051a2de94521512345bb05c6a02468b744166a818d16e8c2d30291a2dda11d0512345bb281ac40c68b7a5142b018d16e8c2a30591a2dd104c6a16345bba0a440ac68b740a660a58d16c4156305b1a2de801a84b6345bba0c4212c68b760c6a1058d16c6944342b1a2d8d4531096345b,0x1b88968d2508168b66b175d341102d16d6204d35aa005a2daa46c20b6280b45b588d4592214168b7a59b58022d16f682cb0045a2ddd74d0408b45b9ad80581168b7a096d4042d16c5d2813285a2dcb4694210b45bba5014a2168b7700a0d642d16c5d6052885a2dca2884652b45b96883542168b7451161642d16c5b8c54091a2dca28c5612b45b945d5082168b76e1a40142d16c6d4515485a2d8b6602a90b45b134d6a02168b7b082d8842d16f59400ac85a2da84510598d42345b,0x22e96a8018d16e5142da831a2dea45b869080a345b9901b5148aa468b77102d9881548d16d623594421511a2dac40965c6a02345b548d8416988468b6b11aca010ac8d16eec2834451a2dd1a60688a345b9a5148a1468b735b081428d16f5940214b1a2deb05d0046345b174d4550c68b7aca205418d16c4b2ea8031a2dec20b4a12345bd451290a468b7ad1085448d16f5d610a891a2d8ba535012345bd4512942468b7a8b0d5848d16f522dd3012045a2dd844b4483540b45b,0x6a22c816b8405a2dea45d2816440b45b588d6510294168b6b102cd2d5002d16d523514495405a2de94596008b45bba502c81168b734a28b022d16ee9a516045a2dac44a2818c56345b98894503195468b76112d108d508d16f2428a22c4591a2dac4614531512345b588174a6a80468b711128a163a88d16d6225171a8411a2dcb442350a345ba288b112c68b63514c1628d16c5d29ba051a2dca2e35012345b94503454c68b728a069518d16f0a22b4431a2de1458a886345b,0x3851418d4b116f0a153039622dc029c1ab2c45b14654b12588b62ea66684b116c5d4a8c09622d9d02a4614596188345bb88d48d60b8430268b67336112d1211aa0d16cd69622d821d10a1a2dccc6a45d6012988345b999588d6510852868b7a34b1025971aa00d16ce615236105a6281a2d9ccac46a2c86214345b988d2cd8d80268b7721b414cb004d16f522eb0094c09a2dcc44d28a4581345b9909ad840b0268b6b11a0969a808d16d5230a2cb2205a2dea4614596408b45b,
0xeb48403a6451bd6034050b8ab7a832810a7156ee12900a8e2addb011ac41c45bb290342838ab706b41c507146ee12900c4e2addb011ac09c45bb290342138ab706b41c427146f080d5583628de104b4a62c45ba2614e8c588b784155303b116e0161c1ab622d816e2a312c45b0f4b7188588b62cb8e8d0b116c4b715181622de104b5306c45bc2c1ac60d88b784155819b116c0daa8c43622d8966d5a06c45b165da340d88b625d54601b116f080aac1d628de14546312c45b,0xd9a811a06c45ba2603354c88b730d28a817116f560d0218a2adeb05a0325451b968c2b20a8a3775c447445116ecb80ac82a28dcb80c6a11c45bd98b2d80a88b76e1042817156c5b808ec2a22dd9a814a05c51bba022c40b8ab7aca400e95146f582902b2a28d8b8ca042d455bb7023474288b746b010ec5116ec340d190a2adcc3115d21451bd98b4d50488b7b3a29aa09116c5d462235222deb42044ae445bb8521474488b79eb48b109116eea0851d1222de628a6c42445b,0xd9a822b42445bba520278488b730d282d0b116f662cb540622ddb8680468c45b17594089988b76e1038503156c5b80b1a8622dd784a0150c55bba501c2818ab7740457103156f594201d2628deb01a0266c51bd60c40ad488b7a8d481539116f5b8895a1222dcb410f442c45bb8444076588b766045cd09116e61282f21622deb29080a5c51bd60a680ca8a376e1088507156e5d411620e22dd9a822342c45bb352052838a3730d283507116f0825b582a22dcba816205c45b,0xeb0534045c51bb70d0811388b76e1087103156f594110a0e2add174408b1c45bb2e04294388b774a407103156f0825b530622deb2900568c51b946940a9988b72ea03b103116e8ba201d8622dd9a816340c45ba260266a988b730d287503116f560d014322adeb05a0264c51bd651402d18a372d1a80533146e5a305590628dd83620354c51bbae21474488b766a052d03146e61a82ea1222deb2908066c51bb70d080d488b7a8b290139116ed80919a122adcba821c42c45b,0x22616162ab116c4b0eac05622dd821c1d0ac45bd84b0aa1d88b780951ac4b116f012835a9622d81aa858b2c45b1a537342588b635855604b116e898a0e89622dd446b2908074c51b548d60a680998a37a916e1a10235116f5205d652044e22ddc45b8421c28455b990975043b1088b791145d1021d9116ee22cd411634222d9c85d2901c28455bd0898694175088b62eb290235116edc210e10a2adcba821d81445ba2e8810e588b766a08b185116ee9480e10a2adcc34a0ba1445b,0x205970aa33116c5c2d1946622da646cc4b0aa2c45b888c20951ac588b73118412835ab116f223082a8687622dea4502538352c45bc88106aa162d88b7a322694dcd0b116d6204ba15581622dac45826283a2c45bd9896142d88b7841282d5b116f082a843b622de02529896c45b134a53c2d88b625d0a605b116f3829190b622decc4b0d0ac45bc2095162d88b74094e622b116c4d29af05622d89743580ac45bb04c43a1588b7b3129544b116f08253585622de1058686ac45b,0xdc30b428cc45bc2c1ac62988b7ac1858853116f01ac4c4a622de9a5ac214c45b12eb1302988b78416aac43116f6828a1a8622deb4614270c45bd44b4342188b79d025a843116f4d6ba108622de14596308c45bc2d10551988b630b28aa33116c6b850d4a622de104b6b08c45bd84a284e188b7b4158a843116f3b00b508622de145a1e88c45bb86b5662188b7b3a041543116f5a0282b8622ddd4051d10c45bcf5ba842188b78096aac43116e81ad81a8622ddd40b1a10c45b,0x38096a3589116ee12d2035222ddd40b0b42445b02ca70aa388b7850661547116f09a962a1222ddd40b0b0a445b02ca70b1388b7850661627116f09a96285222daa4614596260c45bd48c28b2c0d188b7a91b4a288133116e6225c35a1a0622dea45d2816340c45bb981859686a188b731035c2d0d43116f69451034622dcb86b4308c45bba502c61188b630b2d0e23116c6b85a1c4622de1459620cc45bc28b2c09988b72e1ad0833116ee940b106622dea2c0858cc45b,
0xe16822a91c45b1ad10350d88b770d20a817116f6744a551222de104b4d61445bb84b4809c88b77418b1509116f3b00a6a1222de141983b1445bb86858a8488b78412d3435116f680da107222ddd6014a0e445bc28330b1a88b7a8b0a1439116f6744a50b222de105b0875445b03587312a88b625b0e6055116e0a21cc5aa22d8cf5b8aa2445bb86b51cc488b7b3a0182a9116f5a023057222dddad38342445bba80a174488b79eb4ea109116ee15119d1222ded44b0aa1c45b,0xdc348c540c45bd98b6154488b78416a3589116ee82d2035222dd02e460ae445bb8505076488b768c620e89116eca06a5a1222de9ad2e842445bb05c5074488b7b3a258685116f0a2cb0b0a22dd026a4551c45bc2d108aa388b630b291547116c6b4621a9622ddc3484541c45bc28b2c60a88b785a20aa17116c61651542e22ddc30a1a86c45bd9d161a2288b70616a3447116e6d690d09622d8c2d22a91c45b16e86b02288b770d08a847116f6744b282a22dd026a2a85c45b,0xea2c1604cc45b968c6868488b775804ad03116c6165a1a8622d8d68d4350c45bd9d16154488b70616a3589116e6a2d2035222dca2ea404e445b9b5a6868488b79eb611509116c6169a1a9222d8b742ab02445bb86858a8488b7b3a25850b116e0b84a731622dcb8417142c45bc04b4a62588b604b314c5b116f4d2d2c21622d8b2cc5302c45bce8908c8588b7b3a258a83116f582e0435222dea2c1484e445b9b596868188b72d1a50d03116eeb0085a1622d8d6894350c45b,0x2991b3a258551116d5230a2cb0a6222dea46b05c210d445bd48d4582c21388b731136b29a1a1116ee225a319434222dea45d6012968445bb9818594d0d488b731035a31a1a9116ee22e1a42c54222dea2c1610d445b9b594d0c288b72d18ca185116eeb0094b0a22d8c2ca6871445b1ad18d0e288b770d216285116f0a2cb0a0e22deb05c2109c45b9b594d08388b72d18ca107116eeb0094a0e22dea2c050b1c45b1ad18d0a388b7a8b214287116f0a2cb130622deb05c2068c45b,0xd186860b1345bb7633502268b745866a044d16f0b6036089a2dd1a198511345b928a46a2268b7a8b8d6045116ee160c588a22dd98023591345b166d2d80a68b7309758014d16c6b34b6029a2dd12cb8405345bd4094d82268b768846b044d16e8ba108495a2dd161c8412b45bb7487502268b728b0ea044d16c697532889a2de12d1a891345bd6014d82268b728a758044d16f513102589a2dd129b8411345bd40b0d82268b728a469444d16c50299a589a2d8a291a591345b,0x116610ea2268b7a0a70a84ad16eec2c3588a22d8b29b9811445b1b506d62288b785d017445116c4a0dcc48aa2d8d44c4296345b128d4856468b63514c12a8d16f502c36211a2dca291a542345b1a8a6294468b628d4c5058d16c514e52891a2de6c0d2cb8d81345bac8bac87580268b79912894eb004d16cb606b3436c09a2dd64512c37081345b1a5971a2268b77500ea244d16c5829d4489a2dd12c37011345b1359ad80a68b7759358014d16e512eb0029a2d89acd6c05345b,0xc1a5c0d81345b82ca70b0268b780965b014d16e696ea2029a2d8935d2805345bda0b6580a68b784ba8b014d16f5a3432889a2deb40860b1345bbae330a2268b7468661444d16e51a834489a2dc1ae06c11345b82d38582268b7b0b25b014d16c6ba694029a2d8d6096c05345b944c2d80a68b705970b014d16f51643ac09a2de02587581345b96014eb0268b728a6e8108d16c59843ac09a2dc1a507581345ba2537088468b780961d444d16eca043a889a2d8b31ca812b45b,0xe16c06c42345ba34330a8468b7b0b253508d16c5d44c435222dc94523542345bd6620568488b62dc153989116ee160c5a1222dd98023552345bd8592d50168b764185b022d16c59b4b6205a2de825ba040b45b1ac12ab0168b6359a5b102d16e8965c2205a2ddc28c6a12345ba05d0d50468b770b08a228d16f502536211a2dda211ac42345bb8584212c68b745d0842c8d16e8b0e42511a2dec2c94d81345bc04b29b0268b734b4ea204d16c49a9d2809a2d8b30b0d81345b,
0x12d81acd0db1068b759144b0dc220d16c6965c6c09a2ddd643ac01345b944a7580268b6359a1b604d16e8961b8409a2de02594d42345bc04b29a1468b634b2e3508d16f5c01b8291a2d8b0537052345b16616154468b744b0dc108d16f012cb5405a2de90516c08b45b1359ad88168b7251469502d16c49ae52805a2ded05b1580b45b1359ad88168b7ad1a18a88d16f5a04310b1a2deb408650a345ba30d0c0ac68b76ec66a108d16e8b0cd4211a2dca3505512345b,0x3351489507116c6b463230a22d8d40a6455c45b168c6c62288b625a06ae15116e6a289502e22d8ba8a6311445b1a814c56388b626a321297116ec168ce02a22d8d68d2305445b1a816454b88b62d1ac6215116c4d4621caa22d89a8a4571445b1a886d81a88b73500dae05116c5d419630a22d8d44c5c15445b16837462288b6991b0b253540d16d323012ca6a81a2dc64690514d81345bcd81a5971b1068b719125148d2a0d16f3225129ba041a2da640b30b0ab0345b,0xecc594d42445b1751310d488b770b418139116f416915a1222dcd4522b42445bd80b4c4c488b758b818a89116eec010ea9222d89a8c8394c45b1ad1608d188b62d1ac1133116ec168d1a0622ddd40523a0c45b1ad1a28c188b63502c7153116c5a355188622d898644396c45b12818d4e588b63514c11ab116c51a98227622d8801ba356c45bb8050c74588b730a458d0b116c6a318a31622d8c0531c56c45b14635462588b626a322257116c4b40c6b8a22dd82d23381445b,0xd82d23461445bba80a18c588b735148b185116c6a05c5caa22d8d4521cb1445b12d031aa388b635a298227116ec1691a20e22ddd4050ca1c45bd6884294388b635a318a07116c5a31aa08e22d89681aa70c45b1751888d488b62d1a91139116eea0291d0622dcd4516340c45b17514a8c488b6350297159116ecc3235c1622dd98046b12c45ba30c658c588b77018cb10b116ec148d1a1622dc02e84356c45bc0435462d88b77018c518b116ee1418e21622ddc11c23a2c45b,0x20586e6258916c4b2dcc03122d8ba506b12245bd45903a0c48b7b5161ac48916f0a253439122d8b29b9812245bd4514bc2448b7a8b017448916ee80e0e8b122ded4590d0e245bc04a7511c48b63494ea038916c4d30a687122dea2c80d0e245b1a507511c48b711026a3221cb116d6204b40c6a7222dea40d68a608d445bd50168d4c11388b729160b48d1a1116f222ea02863a222dcc44d4522c68445b5481ad18c51888b6730350298e2b116d6205a31aa31222d8d40a658d445b,0x346161b046916ec0766209522de940a6c11a45bb30a4416348b770a741446916f0a2c8688d22ddb0198511a45b1a437502348b62eb019446916c6b01d448d22dd446d4590d62245bc88c20b29a1c48b79100586dcc48916f2204b29b981122dd440ba506562245bc88d4590174448b75114414dcc48916f5a24203b122ddba023316245bd2c20662c48b7a8b202c58916e882919cb122d8161ba88e245b12ca7501c48b62e9419438916f0829d447122de10596866245b,0x11ad3ac02348b7b0829b046916e6a26b602d22dcc2cc2c05a45ba88c28b21b0348b79116c0668286916f2225d00a6c0d22de4409653ac01a45ba88174a0cb0348b75116094dc206916e4a0dd408d22dcba014d11a45b828a7512348b76094dc046916e51442358d22dd144c4591a45b16c3a502348b728a31d446916e514dc208d22de96822a11c45b166a6a02388b7a8a252847116e88291ac8d22ddb04d0505a45bd2c02d80b48b6349758016916c5d289602d22dd825b8405a45b,0xd825b8380a45ba30b8d62448b746161b188916ec1711447122dd80ecc582245bd2814d70448b774148c1c8916ee1690c29222dd829b8382245bda8b21b0348b74612c3606916ed9011a50d22d8d253a501a45b174c21b0348b7a09683606916e6161c2c0d22dd184b2c05a45bb64034a0b48b634974a016916f61059602d22de825a2c05a45b97518ca2348b72ea0182c6916eec408e88a22dcba8c6891a45bd45a0c42388b7a8a607445116f6a2c9602d22ddd25ba005a45b,
0xe104b6560a45bc20b2d81948b7641b31602916f4b00b5c0522d8965ba300a45bd8512b94148b7a09687602916e5d4631d1122dcba806316245b968076b0448b785129ac48916eec4051d1222dcc2837562245bd45a0b88488b728a6e0e08916f662c86a12a2dd985a404e445bd2d043a8488b735a40ad09116f5144a531222dea2ca0b42445ba20a4676448b7b5164ae02916f0a24b606522ddb04d03a0a45bd2c02d70148b62696e8c02916c5d289630522dcd44d5d80a45b,0x3641a8a842d16f4b6615085a2dcd6c01a10d45bd8416c62148b7741688842d16ee98015485a2dd446d4590d70245b888c2096995848b7911841653606916ea22c80ecc58122de444ba014d70245bc8812ca6e8c048b75102e9419630916f223412d05d8122dd44582537070245bd04a29a1c48b72506dc188916e5d00a6b1122dc14537072245bd04b4174448b76094dc188916f0a2c86c0d22ddb019a0a1a45b974029b0348b62594eb006916c5d2832c0d22dd82537081a45b,0x333a05a218916f3174b1032a2dea2c81d06245b4c8d98b25b0148b6a112d120ce82916d6225a3481d0522dcc84d6c02340d45b548d8416c8c148b7a91741689102d16ee22e1a482a05a2ded0582c08b45b9b4d4581168b774940ac23116ee82d12045a2ddc2594408b45bd20b4581948b7acd64a032916c4d35b006522dec20b640ca45bd04b6881948b72ea329442d16e5a20ce88522ddda011d10a45b99d02d12148b798ba58843516e51750e08522decc592d10a45b,0x2b11ad1088e88916d6230a299589122dac45da1023a2245b4c899d00da2448b7a91a8b603108d16d623516181d1122deb4422316245bba806511468b7a894d8028d16f516c06051a2dea2c30316245bd4502195c48b7ad1089438916f0a299447122d8ba53600e245bd8510d81c48b7a8b0c1438916f662ca689122deb4421d12245baf5870a2448b7768407448916f5144a589122dea2d80a12345bd4586e42468b72ea329418d16f5a208e83122ddda011d06245b,0x368c640e88916eea2116211a2ddd05c4072245bb85b080a468b760b8d0e08916d5230a2cb230522dd445902d8580b45b9889a5144a8168b6b102cd2d8c02916e223614456505a2dea46a2cb0440b45bd64a0581168b734a289422d16f5825b0045a2dea2cb0408b45bc28b2c81948b766d009432916f4b051606522d8b34b600ca45bd4512581948b7a5b00a842d16e694515085a2ddd34a1a10d45bd8416962448b7a0ba50842d16e2225d4646511a2da844ba880876245b,0x8b34b6300a45bd8511594168b7a8b2c1102d16e5d4646511a2dcba880876245b96884674448b78514cac48916eed0811d1122dcce806d12245bd45b0188468b728b8d0e08916f662c94d1122dd906a4542345bd2d808a8468b734a291508d16e6b6101a12a2dec20b4c62245bd05d2828468b774c011548d16f662c96c0522dcb44833a0a45b968d2074148b735b008d03516f6105b230522ddd05a2440b45bb86920a8168b7461723448d16e882cc6b1122ddc28303b2245b,0x370b610c45116ec171a831222da646cc5929b0245b548c28b2c31848b6a112d12119d0916d622d831903a122dcc44d28a44a8345b9909ad8408d0a8b6a91b082d3230916f5234174a0c41a2ddc45c34860a8345bda0b08b0268b7ac9411604d16e694522509a2dcd44a6c01345bd05d2830268b770961a204d16f0a2cb0c0d22de905a4581a45bb6098c14348b7a58291606916c4b2e3600d22dec20b4c81a45bd04b4d10348b7851659182916ec816c2c05a2dcd28a2540b45b,0x6517541c10a2decc592d42145bb70d200d428b7a8b250138516c6d4515a90a2d8b6602b52145b9ad80568428b7b082d8988516ee82d11a10a2ddd3001d52145ba88a30b91ac488b6a11441663531116e522e82d2206a22de48502e46415c45b588b850620ec88b6b1168c6441d1116e522ca06a634222dcc44d4522568445b548ba0b8841c88b7a9170b610c29116d622c171a838222dd02e4640ec45bb850620e588b768c64418b116eca06a630a22dcd4522561445b,
0xeb281640d145bd68904ac228b7ac1668184516eeba682308a2dcd6c02c61145bba0b4470228b770d246284516edd301204ca2dcb4483541945b968d2508328b775d341106516c4d35aa00ca2dec20b6281945bd4592214328b62e94099a8516f5940b0270a2dcb4694342145bba501474428b7700a0cec8516c5d6052b10a2de705a2c42145b97519474428b706a359588516e6a06b2a10a2dcb441ab42145bba888076428b7768028e88516e6146aab10a2de62e96c42145b,0x3aca010ac7116f582e8034622dea2c9404cc45b174d456a188b734a28ad03116ee9a515a0622dec20b4a62445bd05d2868188b7b31653509116f5144a435222dea2ca404e445bd6884274488b75eb0e4289116eed0809d1222dea2894a62445bd45b0168488b79d10d1909116d323662c96a80a2dea45ba60240d145bd48d6502c81328b76112d120d5a0516ee225a3494340a2d9ac5d74d0468145b9909ad8058d028b6a91b082d8a30516f522e82d11c40a2ddc45c34918a8145b,0x385162ac43116c5d2d5180622dca285b560c45bd45b0388188b6991b3164a6a1116f522dc348406a22dea46a2c94809c45b9901b5148ad488b77102d98815a9116e622694522b4222dcc84d6c20568445b548d8416989888b7a91a0ba505a1116ee22e98021d5222dea2c9480d445b1b5148ae288b62d98815c5116e694522b0a22dcd44a6b01445bd05d282c288b774c010ec5116edc348404e22d8da8a4551c45b16cc40aa388b7aca210a87116c4b2e3500e22dec20b4c41c45b,0x319135031b2a1116ec225a211ab4222dea85144d486a445b588c28a62ac488b6b117684051d1116d42261463556222dea46a2d80b88445b588945c6a0e088b735101a2b5116e5a211ab0a22de74414d11445bba8063a2288b7a894d7005116f516c05c0a22dca2e35062445b9450318ab88b728a0632a7116e5a211aa0e22dd144588b1c45bc28a62a2388b62e94d5007116e5142c750e22dca2e35081c45b97501462988b706a2e9583116e5a20c2a6622de14456b10c45b,0x7412d35011a2daa461459644c145bd48c28b2c81a28b7a91b4a289026516ea22c816cc580a2dea45d2816468145b9889a51458d028b6b102cd2d5180516e223614455ca0a2dea46a2cb0388145bda514481a28b766b007284516ee940b2308a2dcd28a2c61145bd6096b80228b7a8b2c0e04516f0a2cb220ca2de14596409945bb205ae10328b774a059106516f59440a50ca2d8b34b5401945bd4512550328b71112ea3231d1116e2225d404631622dc4441a8c6cac445b,0x75235160b0c0d22ddc46b44844ac245bb90ba086d62048b7a9175804a630916e622694522c6122dcc84d44a6b80245bd48d05d282e048b771170d218c50916d5230a2cb0c41a2dea46b05c2181345bb08968908d5068b6b116c10e8850d16f522eb0094c41a2dac46b2884294345b58812cb8d50068b6a91b082d3140d16d6235164310a1a2de966c6c01345bda0a6580268b775804a604d16e694522c09a2dcd6c20581345b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf50 : Safe 3 [3968,2144,2072,2054,1104,1029,578] :=
  runRoot_sound 3 (pr := [0x4c8800a180000c444005000220108c8800a0c000063220028c000062000000130000098000048800144000a200044000030000220109910014180000c6440050000220108c00006600001300000991001408a023300001a28085140428a00145000880000240000111008408804244021220109100848c00246001,0x8400000026000031000000099100144000000220000001300001880000004c0000260000145011a2808c00004402132200286000031000000099100144000000220000001300001880000004c00002600001440118800006000044021322002830000199100144000000220000001300001880000004c00002600001,0x4880211100028800144000880000640000120000091a0094334011860000303000019800004c00002034011900000cd004268021340009a000420000110000080011008488800a20044021322002880000004400000026000031000000099100144000000220000001300001880000004c00002600001440118644005,0x13450119a2808c8c000066000031a2008510042488005440109100426880214401091004220000188000004800002400001199800c180000c666001199800480000026000013000008cc0026600133000840000611004645011a2808c880234401188000061180000cc00006244002a2008491000a8802122008488021,0x11a280948c000066000031a2008510042688021440108400000240000310000009000004800002660210ccc00a180000c666021333010980000c80000026000013000008cc04204ccc00a46000033000018ccc042400000133301090000004c00002600001430108cc04208802322808d1404644011a2008c400003,0x1300000980000419a008c460000330000190000004cd004a66802330000190000004c000026000010900000c80000608802322808d1404644011a2008c4000033450128d1404a60000308000004400000240000310000009000004800002466005330109198014cc04208802322808d1404644011a2008c400003,0x222000031100001900000c4000002200000110000008800000480000620000012000009000004cc04666023080000c22008c8a0234501191004688023100000c400000220000011000000900000c4000002400001200000911a00940048d004a66802319a0094c00006668025200000099a008cc000064000001,0x900000c400000220000011000000880000048000062000001200000900000404000002200000120000188000004400000220000011000000900000c400000240000120000099808c1100461000000900000c4000002200000110000008800000480000620000012000009000004d004668023044000062200003,
0x8800000440000022000001100000088000004800006200000110000008800000440000024000031000000900000480000208000004400000220000011000000900000c40000022000001100000088000004800006200000120000090000040800000440000022000001]) (cr := [0x1dac94d00c693636161a218d26c6b2534031a4d89ad85806549ba368292246937a8a631448526ed1b062c30a4ddc2534112349bb84818b4c29363592aa018d16c5c2990570a4dea299050e149bb46c40b1c293770a601638526ee12102d70a4d8d643680a345bd4532015c293786a0ca448d26e8d4d80891a4dd14c1858e149ba24230b5c293634b8aa048d16f3230760b0132a4d9a4616c16106349b388d45801b0c6937a917096c0418d26ee22ed4014c31a4dcc45c2e02986349b,0x4694cd408ca4de985a2891949ba30a65823293706b48b046526e5228ba08ca4de346c2c11949bcc8826b48a2329365912c228d446526f322500dd448ca4de646941ba811949b2c8d58a6402c2937a9146d058488d26ce23514c8c510a4dcc45a36218b2149bd48b84a6c044693671170a6062c8526ce42e1210c5b0a4dac80d6435502345bd58a60164293746b04a418d26f514c62890a4ddc25b0106349bb85218b2429377084316c8526e8da0b0831a4de14436886349b,0x2b203592ca014d16cb23080db2c0ca4dd6451a0a6581949bcc8826b48b0329365912c228d606526f320590dd600ca4de640b21b3501949b826b48a2329372c228d446526e500dd448ca4de941ba811949bd45304163293728d4882c6526e8d611288ca4dd14898591949b161b350232937468299446526f58441a88ca4d8b21ba811949b1ac37502329374682cb016526e09ad1602ca4d8b25d6005949b164b3500b29378406d9446526eca441a88ca4d89699a811949b,0x5540592e18889a2dcc4596038421d49b590b6680894268b771176844108ad26f3203b21ba014a4dac80d6436501345bb7612004b8937aca203418d26ee164d4831a4dcd6c02906349bd65060a0c6937b4b61a018d26e6d6022831a4d8da586806349b17494d00b893760d2d1014d16f5d2c94029a2d8d2d96005345b1ac96500a68b7a916ec240097126ce23594406831a4dea8dc2c9a906349b9909ad80520c693771160d2d1014d16d6435d2c94029a2dac80d2d96005345b,0x3711369411602d26ce406d2c36005a4d9c80ba4a6b00c49bd2c068a216937b0b41a242d26e6d2822885a4dcc0dc2890b49b835a08721a93785b059012d26f4b0516025a4dcda5a2c04b49b1a5d2c0096937511468859602d16ee22c1a5a8405a2dac86ba591500b45bcc88c6968b012936b2034b655002d16d6406b258a805a2dd1b412c04b49bd04ba8809693730968b012d26c692eb0025a4dd1a216510b45ba2616a12168b7b4b654042d16c696ca8085a2d8d2d95010b45b,0x228d25a433126f51289416624de1a894b10c49ba35b0322189374692e0433126e8c25c0c6624ddc42a80b25c310a345bb88d48a3682c3086937aa33116580e0e11526ee45642d9a0214a1a2dccc6a45c2536084349bb91b88bb4220b0869378b59901d90dd600526ce656406b21b1501a2dd646ae0b00a4c49b348c2d82c8416936711aca208682d26f522e12d82105a4dea8dc2c9a520b49b9909ad804a416937a9146d058602d26ce234b01a2c05a4d9c86d2d86c00b49b,0x8b06b6304c49bc2d82c609893628b358193126c61657442624d8d85b5884c49b1acd6b00989362e12d6443126f09a8a588624dda349b504c49bd44b43221893798968a443126e8166ac42624d8b0694d0cc49bb76804059893628b350633126ee12c2286624ddc069418cc49b170b2b2218937abd4018c3126c516614b8624de62ca2910c49b1aeb4b02189362e16c6443126edd808c18624dd1a894b10c49ba281a1ae18937a8b286443126f316c1488624dea2c64510c49b,0x346a6c0c89126e8b0cd410e24dd07097031c49b16635560488b746a6c0c19126f5188c2c2e24d8a4598585c49bd48998a0c89366902c1ad8c83126eb2356251282624d9a4616c16160c49bcc8946b44c418937711a89650c83126f522e12d8190624dd64563497020c49bac8ac612e0618937b0944a193126e51aea182624ddc25b0304c49b1b0b687098936351650e13126f0760b01a624de16c1610cc49bd45801b1989377096c0433126eed4014c6624ddc2e0298cc49b,
0xeac530036449bd4598134489377598a0e89116ee0a1a19122ad8d61aab02445b1aca59a0489362e14d8c89126c5c29b183224dd1a832962449bd41d44a448937a8a650c89126f314d8291224ddc298c8a2449b1a435560588b7ab064029b126e8d419487224dea0c8c506c49bcc536022c893770303161b126c690d5407622d8b8536306449ba3506560c89362ea2c2199126eea0cce83224dea298c506449b1ad85d00c893628d0cb487126f51291282e24de1a832962449b,0x8d8586b10c49b1ac94d601893626b617403126c5c253591224dd1ac06962449bd4232ea448b37a894d0c89126c5068d599224de62534522449ba01b3562189363592aac03116c58353610e24ddb84c4405c49bd44a606458937a83600cc5156ee1298450e24ddc08d2831c49b1ac86d60288b728174cc15116c51acac42a22dd02e95885445bb84103b4a88b63590d6055116c5834a682e24ddb84c2025c49b1459a830b8937709611417126ee034a0c2e24d8ac686d22449b,0xeac532014c49ba3682c2438937a8a646283126ed1b10c58624ddc2536021c49bb8530316189377090862d3126c6b21aa80e22dca05d3260c45ba3682c2c1893728ba60683126c51ac5588622de7611ad22449ba06b296218937708220ed3116c6b215581622d8b06b6320c49bd58944a09893746b04a583126e51ad1310624dea2594320c49bb84b60641893758d25c083126eb184b818624d8b06a6c60c49ba3682c2c189362e9458433126c6161ae88624ded64a6b00c49b,0x3742054242d56ec22e42085aadc161ba810b49b94e975021693635334b442d26f5025d4485a4de14d82c10b49b829bac0216937b114412c2d26e912dc2085a4d9a40b06a6c64449bac8d589489418937a9146d0584b1126f323510ea252224ddc46a2532864449bb91141b06acc8937a917094d8191126eb22b1a19702224dd64560e12e06449b5901ac86aac088b7758409433126e518cb430624dcd4eb2860c49bb84a6c0c1893776148a1c3126c6a459438624dcd48b18a0c49b,0x1826a46b0268b705c728288d16e5101bac09a2d8d4c9a902349b106b0ea2268b785129d444d16e0a6ea2031a4dd82833511345b1743ac00c69379b034a74b602d26e322094dd6005a4dd6858759ac00b49b2d81a1bacb0169379916112dc202d26c694e96885a4d8829ba890b49ba0ea3512169376112dc042d26c6974b6025a4dc12dd6004b49bb359ac00969362cdacb012d26e094dd4085a4dd8759a810b49b1a1baca2169378182ea242d26f094d16085a4dd8681ac10b49b,0x8974d0d00b49b12ed2ca416937b414d9602d26f094196c05a4dc129ba880b49b165874a016937b41453602d26c5929ba005a4de9a0b6a80b45ba34165841693704d68a602d26c692dd0805a4dcd4415580b45b164b352016937a682d3604d16e8c2586c09a2dc1a53a881345b164a74a0268b7b09683604d16c590dba009a2d8a2cc62a2345b105c6d40c6a3785868b088d26c686c58811aad8d6035512345b161b9580468b620d61d604d16f51343ac09a2de10587581345b,0x1cd81ac3ac948693719104a6eb010d26f320690d8b101aade64694112ca4349bcc8164366a40693634a74b602d26e094dd6005a4dd8759ac00b49b1a1bacb0169376112dc202d26f080db2c05a4dd1a0a6580b49b826b48b0169372c228d602d26c590dd6005a4d8b21b3500b49ba3096550168b74682ca602d26e5506bac05a2dc135b8880b49b12d95680168b7b4145a602d26c592dc6005a4ded05b2c20b49bd3502d809693784a25a602d26c6974b6105a4dc165b3020b49b,0x3911841699438916ea228829b989122dc445c2c398a2245bc88d7590174448b79114086dcc48916f5944043b122ddd4423316245bb8587302c48b7aeb202c58916ec03119db122dd1a0a650e245bc20a7511c48b764a08d438916f010dd447122dd1a0a6b12245bc20b4d0e448b770b331418916f5d640e83122dd021b9896245bb36161a1c48b74418ea238916ee161c287122debac80d0e245b1ad33501c48b7591aca408252d26cb23594810435a4dc6441a886ca4349b,
0x3511a094ea206916f223412d22c0d22dd44696023581a45ba88164c66a0348b7a094ea046916f412d2288d22de96023511a45bd2037502348b7a012db016916f0905b602d22de825d6c05a45bd2c03580b48b626b26a016916e8d053288d22de1053a891a45bb25046a2348b78086ea246916e8d059602d22de825d4405a45bd04b4580b48b62c9a6a016916f4025a688d22dd82538511a45b96c046a2348b780b0ea246916ea22cd8586b1122dd4451a0a6562245b,0x1b8587314448b7aeb202e88916e810db989122dd9b0b2b80a45ba341658c148b78416cb032916f412ea1c0522de825a2b80a45b9a882bb0148b62c9a6ac02916ecd8586c0d22dd1b4b0d81a45bb04c70b0348b73094ea206916f4d2d06c0d22d8d21b7401a45ba3696580b48b7309751016916f4d2d1602d22d8d6cba005a45b128c6d6444a362614dac18946c6941b607122dcc0da2b22251b17598b94448b62ca6bd008916e2234025a6c0d22dd4451a0a6581a45b,0xe825a4562245b984a73a0448b7a69682e88916ec80db831122de804b4d81a45ba3414cb0348b7a094ea206916f412d22c0d22de96023581a45b164c66a0348b7b012c9582916f0905b630522de10596c0ca45bd04bad70148b730973a202916f4d2d0ec0522d89ac9ab00a45b170d0c74448b785a2181d8916f0b4432b1122dc1463650e245b94533074448b6351318c58916c5a0cd589122dcd4035d82245bb36161ac448b7468299588916f082d3287122dd10537312245b,0x234545b033116f4d6d5180622dd635821a0c49b0ecbac20189361eb055443116c3badd080624d8d42b0d81c45b176b0810b89376cc088e85116c3d0d9880a2ad87ac06d11445b0ec37580288b6350a9b047116c5dac0212e24d878d98811455b18586d10b893751166c2c35c0916ea2360258656122dd4451a0a658c245bc88c20b4cb0348b7511a094ea1c0916f223412d22b8122dd444c2539d10245bc88d34b4176048b75102c98cd580916f412d2287122de8253a862245b,0xdc1434460c55b9a9a058c1893630b8d0e53126c6a680e58624d8bb584066449bb6604294388b77050d1087156c3b0dd600624d8771b7400c49ba1e12d50188b62eb058433126ed98051d0622deb541a3a0c45b1acb29601893636b056443126c6b2d6600624d8d42a6b82445b176b00709893620d4db033126ee0a5119062ad874dd6102449b18586ba218936350ac3589116c68a83687222ddd6021ca0c49b1a136a6048b362e561ce89116c554eb981222d8946a6b80c49b,0x4e23512c84505a4ddc46b2602c20b49bc48d6c00c9416937ae820b012d26f512cb0025a4dcd6502504b49bd6c02c80969376ec2400c2d26e594614885a4ddd0500d90b49bba4c0522169362c1ad9012d26f4b0516025a4de82cb4404b49b12d9a5009693765130b012d26ea206a1586b8222dea40bb584070c49bc881a2a0db0388b6b216cc0851d1116f222e0a1a23222ade640761bac20449bcc80f580d54488b79901dc6dd081126c614ca2c6624dd948a3460c49b,0x22c1a9b202d26f4b01a2c05a4deb2c044a0b49b944b8d101693625d619402d26f4c25a0c05a4d8ba4a6c00b49b13094db01693760d2d0e02916f5d2c9580522d8d2d96300a45b8f5105b0148b63592cac02916f5228d84b230522dac85b34023a0a45bb88984d691016936720359643402d26f5234c25a0c05a4dac80d3592b00a45bd65804a096937309ad1012d26c4bac94025a4de984b4404b49b17496c00969370902c1a53282d26f522dda012025a4dcc44b28c2c20b49b,0x1988984a6d80869379901e90d9880956f4226831a2521a4dac80d6436560245bd74060b016937b43051602d26e6129b6005a4dcd4ca04a0b49bd6c045901693774225a202d26c592e1888d22dd96038422b49bb6680894348b63598cd08ad26c3d21b30052ad8d6436501a45ba3612c8c148b76cd008e82916e6135a4405a4d8d6590d00b49bd30968301693634d64ac02916c5834a6505a4ddbb402404b49b9651858416937a89642282d26f593016105a4deb60064a0b49b,
0x70b60b2304a4d8a2cd640c949b9a5143b012937a0b2d6202526c3966ba004a4dd944c2b80949b84813094dae02937511468859630516f2230885b2c0ca2ddc45834b5070145b590d74b22ac028b799118d2d14c0526d640696caa300a2de6447a882ab0145b5901ac962ac028b7a612d1438516ec1a5a8310a2dec2d15072145b8c6968a44293730b4541c8516e3d4415510a2de960b5062145b948d64a40a216936aa02c970c438916e622cb01c2521a4dac85b3404474245b,0x271134a0d0ec0526ce42eb2021ca0a4ddc44a25c6b10149b39012eb0c7402937a91a612d05c0526ce404d6c31d00a4dcb859410e149b9a50687442937b502915c8526e512e35810a4dcd40a4572149bd309682c4293706b410ec8526e8da0b0c0ca4de96034581949bda5b0d8032937369411606526c6d2c3600ca4d8ba4a6b02149ba3682c8c129362e9459032526eeb200e504a4dcc26b5880949b12eb23a012937a612d0e02526c4d6c8e804a4d8b06b6460949b,0x3311658307290526f522e12d82320a4ddc46a2595c04149bb88d64c03b082937a91ad8058e10526f612896064a4ddc2695880949bb84b608c12937a89657002526e6b2816304a4deb6016380949bd5c16014c293785b059086526f594410d0ca4ddc25b0421949bb85934a43293735b009486526f562512830a4dc17216962151b982c2d05c2a379ca05a0c8526f512d70110a4d8d4594332149bd6c02b84429366902c1a9b230526f5228da0b0c60a4dea40ba516181949b,0x75228da0b2160a4dea40ba516421949b590b668028e828b7921a052eb5c0516ee226135ac880a4d9c80d65919a0149bd48d3096866029367202e92c4580556e5c2ca0170a4ded40a2972149bd02975ac428b7309ad6408526e6a0514b90a4de984b4322149b9701422e42ab746c259106516e8da0b210ca4ddb34014a1945bd02975b0328b736940a606526c496cca80ca2d8ba4b1101955b348160d6c8c82937591ab82c02c2526cd230b60b2160a4dea46b2894085949b,0x3a91758409606526ee22e10d95880a4ddc86b0d104ac149bd48b84a6c11829373113094dae00526e6426a6502c60a4dea46b6022c70149b9909a91646282936aa02c970c428d16f5228da0b0c21a4dcc4596038384549b590b6680852868b7a917094d8210d26ee22ed0882c21a4de64076437580149b5901ac86c54068b7b0a64b002d26f4c6cd6005a4ddc2536080b49bbb4220b016937353281602d26ee844b580624dea451b09644c145b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf51 : Safe 3 [3968,2144,2072,2054,1104,1029,577] :=
  runRoot_sound 3 (pr := [0x8646023180000cc0000620000001323012991808cc000066000013000009800004c8c046600003300001800048c04a0002460253230118c000066000031918094c8c0466000033000009800004c00002000246025220084446025223011900000c8000024000012000008400006200003230109180848c00246001,0x1300001980000c4460250c8c046300001980000c646025323011980000cc00002600001300000a20084460000344010888c04640000320000090000048000020012301280091809488c04620246025191808cc0000660000310000000880000004c8c04a6460233000019800004c00002600001450118800006400003,0x110000000980000cc0000620000001323012880000004c8c0466000033000009800004c000022230118646023300001980000c4000000264602510000000991808cc00006600001300000980000514046200001900000c3230118c00006600003323012880000004c8c0466000033000009800004c00002646023,0x9a200851004268802144010880000640000120000090000046660033330018c000066000031998004ccc0026660013000009800004c0000233000998004cc002100001880000440000220000110000000991808c40000002600003300001880000004c8c04a20000001323011980000cc000026000013000008646023,0x9800004c00002330108900000ccc04208802322808d14046200001900000c68a025300001980000c688021440109a20085100421000000900000c80000240000120000099808404cc00a66021120000199808411004645011a2808c4000032000019a2808cd140466000033000018d1004288021344010a2008488021,0x900000406680233340119180000cc0000660000333401290000004cd00466000033000009800004c000020134012900000c80000608802322808d14046200001900000cd1404a028a025300001980000c20000011000000900000c8000024000012000008ccc00a180000cc000063330109998084ccc042600001,0x4800006200000110000008800000440000024000032000009000004800002660230440000622000031100001900000c8000062000001100000088000004400000240000320000090000048000026802334011840000620000308802322808d14046200001900000c400000220000011000000900000c800002400001,0x24000031000000880000044000002200000120000190000048000024000010400000220000011000000900000c800006200000110000008800000440000024000032000009000004800002040000022000001200001900000c40000022000001100000088000004800006400001200000900000404000002400003,
0x220000011000000880000044000002400003]) (cr := [0x3a85611439116f50ac3a87222d8d623680e445bd70a88a1c88b6351ac4447116f50ac3a88e22dea1584511c45bd68588a2388b7ad421d447116d5205c1585c1622da8441aa1087ac45b50882a131a1d88b69901d426344b116ee205b319580a22dac46b50223a2445b17056162588b786a2521c5116c6b29ac08a22deb5021d12445b17056181d88b706a84373b116c5b31ac08a22deb503350e445bac8158d61a2288b7a9186a2521c5116d6406b29ac08a22dc6467a823511445b,0xe4d5c40b62c6560445b3995889aa148ae088b6a902e0aca589116d5228d5086b1222dea461a88a90e445bc91baa10e74488b6b11a85616289116d6406b153581222dac46b50843a2445bc2d42521c88b775421d439116f50ac3a87222d8d62a680e445bd6a108a1c88b6a902e0aca607116d6230b5080bb222dac46a15843a2445b5881aa10ca2b88b77102d8b1ac09116f2465a863740e22dcc15a4511c45bd42d4d02388b7ad0b1a047116e6c2a2288e22de170b110e445b,0x1d8096581a28b785a24b034516f4b00d6068a2de825bac0d145b134d6c01a28b74682d2c45116e8c2d4439222dea2c8c511145b12cc6b022a8b746d2d9034516f412da2068a2d8bae9600d145b548d8096581a28b6a9185a24b034516d5234b00d6068a2de48e825bac0d145b588134d6c01a28b6730a902e0aca5c1116ce856230b5080c7622d9d02a4616a1298c445bb9850882a12e34388b6732b11a856181d1116ce813203a84b8d1222dbccac40d5085ca2c45b,0x2b21aca141286516d62340a5b440ca2dac80d6456501945b590166aa580328b7a0950a2c6516f40a5b408ca2dcc2d42891945b946a8512328b746c258846516f59428288ca2de110b6891945b1a5aa502328b62cd54a046516f0a22b448ca2dea1590511945b1ac8ad02328b634d15a046516d522e025b1c08a2da6460e892ca1145b548c20ba581a28b69911d806b604516d623412d74408a2dac409a6ae501145bd340150e528b71e802b44a516f412d74088a2de102ac5d2945b,0x7522cd600ac0ca2de48e814b7581945b5901ac8ad80328b6b2034d15b006516f4b02b408ca2dd9ac01511945bd0296ea2328b735015a246516f4102b458ca2daa451a216962445bd48a3416a21c88b6b2030b11ac49516d62350ac8c510a2dac809ac56b02145b59013588d604a8b7a89744058516f5d620f0b0a2dea1591816145bb8488316c28b7acb100c58516e8950d0872a2d8c2c4688e545bd42b26a1c28b626b15a038516c4d6234072a2dea451b096281945b,0x332101c2d8d16c5c11b84b1a2dc0a5a7016345bd6046e02c68b730b10c2d8d16c6a11b84b1a2ddc46a451b09628c145b3a04c8c1d424b2828b6b21a918682c5606516de656434b02ac580a2dac866447ac015b0145b799588d0296ba2028b7732b2035915b180516ee4564069a2b6300a2dea46984a150e145b590d2c0ab14428b79911eb005688516d62340a5ae810a2dac84d4056872145b590d040ad0ec28b7a9146c258a06516d5230b5092c0ca2dac85b30520a1945b,0x11a550dc0468b62a829d448d16c59519a811a2d8a3590d81345b9a6a29b0268b786b291604d16c5929b3009a2dcc2c38581345b16437580268b7a616c3604d16f612d86c09a2dcd7086d81345b826d48b0268b704b4ea204d16e6b29c2c09a2d89a1bac01345bcc8c3595114468b699102969d408d16f3235811ba811a2dd644c2c470a2345bcc817046ea2468b786b2a2058d16e5500385b1a2dca30a7096345b98588e02c68b705a88c258d16f05a52c0b2a2deb0237016345b,0xcd35151a2345b9aac21b4468b7869622288d16c442d3a891a2d896a87502345bb84a8e14468b62c88dd408d16e69a8aac05a2de110b6580b45b9ac015b0168b70296ea202d16c5915b3005a2d89aa9ac00b45b146b11b0468b628ba23058d16f50ac060b1a2dd1ac408b2345ba1587414468b62c54e9408d16e6151c2c11a2d8c16b2962445ba221a994468b782b216289516c6b153581222d8d2847512345bc2c46d63488b63052ca688d16eeba088d11a2de0a5870a2345b,
0x346d2d8606916e616522c0d22de825a6881a45b9b5948b0348b62eba1b006916e8da5b202d22de825b4405a45b175d2c00b48b62612d2e88916ee025a5c1122dd105b8c0e245b984b8874448b7ad1088e88916e81717289122da640c15961b0345b8c89a6a2a36068b69913558436c0d16f3230d6544581a2da6440a5a7510345bcc816454d98068b759130b11c2c0d16f3205911bac01a2de1a5a8862445bc14b4ba0488b728c29c2c8d16f442d22b1222de53036862445b,0xec04b2981a45ba251a1b0348b7a0969a206916ec136a440d22de825a7581a45bd20b48b0348b6349719406916ee025b1c0522de0e892ca0a45bc20ba581948b71d806b602916f412d7440522d89a6ae500a45b170b2970448b785a2031d8916f0b44a631122dc144b8d0e245bd4586074448b61d12e3448916c6a21728b122dcd4522b82245b170b252c448b744a343588916e8c2d4607222de105a6b12245bd4590b14448b786151ac49116c4b31b581122d8d4596181a45b,0x2354262247516c5ba19408d22deb5022511c45b18586d12348b626b29a046916c49a83458d22d89ac36811a45ba3612c22348b77580c1446916c5d2c3408d22d8dac06891a45b1aca6502348b6a903516585c0916d522e025b0b8122daa45128d0d8c245b548c20ba990348b6b11a0969a1c0916d522612ea438122dac46825a5d10245b588d20b48ae048b6b10259717280916ec1ad4407222de825a6862245b986b510c488b7a09697408916e5a2622b1122dcdb0a6862245b,0x182a131a1ca8b61d4263449516c5b319581122deb50223a2445b170ba42c448b74682d3038916c6161b589122d89aca6b02245bc3414d62448b626b0dac08916c5c2e90c0d22dd1b096181a45bd6510894348b6359299406916e6c2c22c0d22deb2e844a1a45bd48a3612c30348b6b217580c8286916f5226135a440d22dac809aca6c01a45bb88d3094d10348b6b2034b0db006916e6941b408d22dcc26b4811a45b83514d12348b7a6129a046916e61691448d22dc1aa108d1d45b,0x3a9146c258630916f5228d05a640d22dea4596037070245bd48984d690e048b6b2026b29b180916ee234c253438122dac80d2c36c60245bb3096901c48b734a0da188916e6135a431122dc1a8a6872245bd3094d0c448b730b48a1c8916e8d84b0c0d22ddd60320a1a45b984d6910348b626b29b006916f4c253440d22d8d2c36c01a45ba3612c8c148b78682cb032916f4b0562c0522dc7ac02d80a45b1ac96c60148b634d2d8c02916c5c1585c12a2dc1aa1087a545b,0x1a3612c50168b7aca141282d16f40a5b4405a2d8d6456500b45b166aa580168b62e0aca608d16f0b5080bb222dea15843a2445b1aa10ca2c68b62d8b1ac09116e5a8637411a2d8b85d2222345b1a2a29a2468b7b4b519408d16f50ac84511a2d8d6454d02345b1b4a11a2468b634b519408d16f5228d84b1405a2dac86b28504a0b45b588d0296d10168b6b20359159402d16d64059aa96005a2de825428b0b45bd0296d02168b730b50a242d16e51aa14485a2dea40b85d2170245b,0x375424398b116f51620589622dea1590b02c45bd6c0b160588b764c2a218b116f51720589622dea40b85d2230345bd48a3612c46068b6b113056522c0d16d6435942844a1a2dac46814b4d10345b5901ac8a994068b77113616222c0d16d64059aa86c01a2dcc15948a2345bda808da2468b7a052d3408d16f5b02c6811a2dcd85888a2345b990c0da2468b746c258888d16ee0a584511a2deb28508a2345bc22169a2468b634b543408d16eec2544511a2d8b3550d02345b,0x3705752189116f50b52e81222deb42c5d02445b9aa148ac488b785a840657116f0b5094c0e22dea15860a1c45b16a13522388b6354219857116c5b943280e22deb50844a1c45bc2d4208e988b783a84b283116e0a84d706622d87509ad10c45b1aa11ca2988b6358ad8c03116f5205c2e9116222daa4512a1a1ac445bd48a3416a30388b6b118442d3589116d640616236b1222dac46a1590b14445b5901358a9ac088b77118682a3589116d6404d6236b0222ddd30a1182c45b,
0x56406b22b6300a2dac80d3456c60145bd30942a1c28b7a58156288516e3d600ad10a2de814b5d02145b9a80ad0e428b7a0815a1d8516e8d84b140ca2de16a12581945bb660a414328b766b005606516f40a5bac0ca2d8d6456c01945b1a68ad80328b6a902e0aca5c1116d6230b5080c7622daa4616a1298c445b50882a12e34388b6b11a856181d1116d3203a84b8d1222dac40d5085ca2c45bb8816c58cac088b6b113542915c1116e61ad4407222dcc15a6862445b,0xac841a854d0e445bb88d30951a1888b6b2106a11b439116f5228d84b1181a2daa4512a1a1b0345b588d02969a2068b6b21758119050d16f5226135a8881a2de48e814b4eb0345b5901358a9b0068b7711a612a3440d16d640696236c01a2de814b4d02345b9a508da0468b7309ad4408d16f40a5a7511a2dc1a854d12345bd30951a0468b706a11b448d16f5228d84b1460a2da6460ea12594145bd48c34162b0328b6b21a581562c0516f3223d600ad80a2dac46814b5d10145b,0xea45984b5101c45b588d02969a1888b6b2134a11b431116f5226135a886222dac46814b4ba0445b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf52 : Safe 3 [3968,2144,2072,2054,1104,1029,552] :=
  runRoot_sound 3 (pr := [0x2400003245011922808cc000066000031220085100424880214401088000024000012000009000004800002660212330109980848cc0426602108000044000022000011000008800004888006444003222001900000c800006400003222000911000488800240000120000090000048000024000011100048800244001,0x880000c4000060800000c4000006400003200001900000c40000022000001200000900000480000240000120000091a008c8d004640000320000180800000c800006400003200001922808c9140466000033000018400000240000120000090000048000024000012330109980848cc042660210440118800006400003,0x8800000440000022000001200001900000c8000062000001100000088000004800002400001200000900000480000200000018000000c0000006200003]) (cr := [0x751602a0b132dd166050b2265ba2c3ac0844cb7a8b01b028996f5101b621132dda21c2542265bd709295444cb7b58252a88996e8d21d421132d8c25a650a265b1a5971a844cb604b4ea148996f0161d429132ddd08a1086275bb3034214c4e37859489508996ee108a0c513addd0504152275bb44384a844cb76507031089d6ce4332209aaa452234ddd0964516153420569bc5acc8aa0b0e8404eb672199120d6a06911a6ee64b22d06293022b4dd2d664552832604275b,0x39b034b353620996eb228b21d604132de640c2c86d81265bad81acb31b104cb719120b4e1620996f322580dd444132d8d2cd4d81265ba2c8758024cb6359663604996ee961b840932dcb01b7081265bd84b615444cb735c21aa88996c6966a6a1132dd9403a852265b9a500da144cb720b4e1508996e580dd421132dec25b1580a65bc20b62b014cb634b35b102996e8b26b020532d8a3496c08a65b174d2d8814cb7a41751102996c51742ac1132dea2e05512265b,0x1cc8134a563004eb626a74b6029a6ec22cd600534d898dd6580a69b901b6e1014d3761d2dc2029a6f614c96c0534de9a806d80a69b1643758014d363584596029a6e406db840534d8b2993500a69b9a6a2ab014cb7358055602996c592e8680534d8ba512980a69b906b453014d363497530029a6ee80d1283134dd18192d22269b164a71a044d3634a44b4889a6c5c669691134dda0c98522269ba0e828c644d36991a616c2ac0996d323612d8558132da644d7086ab0265b,0xa646084b29b0265bac8834a8ea204cb79902c529d280996d3205530b0d8132de646c25541b0265b4c888594e1604cb79902c50dba00996e0d2a3a81132dc15507512265bd84aa83444cb710b29c288996e5081ba89132de084b29a2265b130a8ea244cb625561d408996c5530b0d1132dd425870a2265b16286dc044cb659175808901a9a6eb22eb01120a534de646b08164a4269bcc8164a743404d3659034a44b2909a6cb605c669652134dc64480db7084269b,0x399104d5522911a6cb228b0a9a102b4de64550587420275bcc8906b503488d365916831498115a6f322a941930213adc6469a0aa9b0265b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf53 : Safe 3 [3968,2144,2072,2054,1104,1029,548] :=
  runRoot_sound 3 (pr := [0x130000199a0094c000026000013000009800004c0000260000109a009480000640000304401188000064000032000019a2809451404a600003300001880000240000120000090000048000024000012330109980848cc04266021080000440000220000110000088000044000024402112200291008440000644021,0x48000024000012000009000004800002400001044000062200003200001900000c800006200000110000009000004800002400001200000900000480000266023080000c400006200003088023100000c80000640000310000009000004800002400001200000900000480000266802533401199a008cc00006600003,0x4400000220000011000000900000c8000064000031000000880000048000024000012000009000004800002400001040000022000001200001900000c800006200000110000009000004800002400001200000900000480000204000002400003200001900000c40000022000001]) (cr := [0x89a8a708d445bd459488c288b62dd352e05116f5a2182b0a22d8b3535e81445b130a6854b8a37a8b291107116c6a0ca1c462adeb4430541c45b1752038a18ab77012d4e03116ee1a510a062adeb6016340c45bb5e8003118ab7763287103156ee94405a062ad89455ab20c51b128ab56098a3628b8852b9116f516911a1222d8d44a1988c55b144d432a18ab7ad060ad09116ee00ca142e2addc04b4a81c45bb409813138ab745981a147116c5c6598a0e2add1a822551c45b,0x65d0534211a2dd1b4b6280b45bd4592c08168b7b51641022d16f5d6582205a2dcba0b4440b45b170b2950468b746a302ac8d16e517181a12a2d8b462ae12345bc2d021ad488b7751063108d16eea21d2a11a2daa451b4b6280b45bb88d4592c08168b7a91b51641022d16f5235d6582205a2dcc84ba0b4440b45b288128a56ac88a375102514ad583146d6205166214ae22dea46a2ca4468445b3881283b074a8a36eb02dd352e21116ee235a2182b4222dac40b3529980455b,0x7542ea20c5c4222dac46b4428474445ba2883151d88b728b8ca185116c5a20c539622d8b4630571445bba883170288b7ad10a118b116d5206a2cb0a81a2daa451b4b6150345b588b84b0a12868b7711a8b21b020d16f5236a2c80c09a2dea46b4482988345bd51ba0b0dd1068b73212e829a220d16e682d22c09a2dea2c86c01345bd6890530268b776961a204d16f590534409a2dd1b4b6142345bb84b0a14468b7aca0142c8d16f6b2810851a2ddd0586e42345b,0xea46c2ca2409945bd08d2502cad028b7711a8b257020516ec236928118a8a2dea46bacb0388145bb90d6416b11028b7b0b289034516ecd40b2308a2dea2c95c01145bd7596070228b7a5a24a184516f402556c0ca2de120aad81945bd2502ca8328b7a4a28b106516edd301204ca2deb20b6041945b548170b294e088b6b1146a3029d9116e2220b42c656222daa45144c6a81c45b988945c650d088b69901d12e2a89116ee205a3182b5222dd84416818ead445b,0x7542eb00c640d22ddc46b848458c245bd5816e9a531848b7711a8b21ae00916f5235a2414b8122ddc46b44860ac245b990d2d10ca1848b7111a012aa6c0d16e222890646d81a2dcc45825c6c08345bd5816e9a531068b7311a4a291620d16f522dda006409a2dac46b4485094345bb88ba606581068b770d21b004d16c5ba694c09a2de928a4581345bd6890c14268b7a5a219404d16d522e025b1380a2dc446120aad8c145b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf54 : Safe 3 [3968,2144,2072,2054,1104,1029,546] :=
  runRoot_sound 3 (pr := [0x22000030400003200001900000c800006400001200000900000480000240000120000090000048d004a400003200001900000c2000011000008800004400002200001100000880000488800a444005200001900000c8000064000032220109000004800002400001200000900000480000240000111008408804244021,0x1200001900000c4000002400001200000900000480000240000120000090000041000000900000c80000640000320000188000004800002400001200000900000480000240000120000082200003200001900000c800006400003100000090000048000024000012000009000004800002400001080000c400006200003,0x1100000088000004800006400003]) (cr := [0x9c80ba4a5180355b9a9828b016937ac22cb002d26f5829a2405a4deb0532880b49bba1d2d10169377010db202d26edd0190505a4d8da436c00b49b1768459016937a406da202d26c6b2992805a4dd1b096280b45bd749518016ab634b62b002d16c5ca612c05a2dd906b4180b49b165d298016936b2331025ba0054ad16e96b222c5ac3a101aad9cc6a46b6102c84349b591390166b0a8406ab672129025ba0a610d26e646e22ca0e91822a4dac89c80ba4a5320455b,0xe83536080b49bd29940b016937a50749402d26f586890505a4dd844a05d22cc145bc88a1612c8432ab791162d668580556f522cd6015380a2d9c80b358a160155bb08b0682c67029379911c1ad14c0526ce406b25b0b00a4dcd351402e149b9a5a052c4293766b00a988516e6c2814b90a4dc706b4522149bd2ca10ac428b771025b881152d46ee204d6600ab1a2d9c859a036830349b590d2912aa086a3661026b089690d26f522ca3182c21a4ddc45906a6830349b,0x3a9170c658206526e6425c4592860a4dea468353608c149bb90d611657002937a91ac14d11c0526ee234a0e92860a4ddc86b0d120ac149b98812dd002a568b791162d61d080d56f5235b0816421a4d9c80b3585420355b94812dd053086937711650748c11526ce405d25299022addd0896c00b49b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf55 : Safe 3 [3968,2144,2072,2054,1104,1029,545] :=
  runRoot_sound 3 (pr := [0x480000640000120000090000048000024000012000009000004800002100000c800006400003200001900000c80000240000120000090000048000024000012000009000004200003100001880000c40000620000310000088000044000022000011000008800004400002200001100001880000c400006200003,0x22000001200001900000c800006400003]) (cr := [0xcc459602b094169b390d15b010585636711a0b0ab4811a6ce4345458690138dea45906b5024469bc91d221695708cb6b23a5310aae05c6d6230b5090155c2dcc459602b084569b390d15b0105076378a370b0a98d0e26ce4059aa85101cadcc46122145313a5bc91ba21615a88cb67202e91528811d6ecb0158406b4de8ad808213b1bb85854c457137a2a2c3484f46ee8858561632de94c42aa0e71b]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf56 : Safe 3 [3968,2144,2072,2054,1104,1029,515] :=
  runRoot_sound 3 (pr := [0x8800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf57 : Safe 3 [3968,2144,2072,2054,1104,517] :=
  runRoot_sound 3 (pr := [0x90000480002400012000090000480002400012000090000480002400012000090000480002400010800044000220001100008800044000220001100008800044000220001100008800044000220001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf58 : Safe 3 [3968,2144,2072,2054,1089,529] :=
  runRoot_sound 3 (pr := [0x91001484006600330019800cc00640001300098004c0026001300098004c002600108800c8006400310000900048002400120009000480024003]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf59 : Safe 3 [3968,2144,2072,1104,1060,578,560] :=
  runRoot_sound 3 (pr := [0x2000000228000001144000008a000000022991914c8c8a220246011101230088809180508c8a84645191804c8c026000130000800000114042322a119148460142300a0000500002000000011400000008a000000011508c8a8464521180508c0280001400008c8c8a64645323009918044000120000a225112889,0x44000002646013230088000004c000260001100002280048c02000000228000001144000008a1101230084000002646453232288000004c8c02646011000000980004c00020000000450000000228400000142322a11914800000284601423009000000500002800010000008a44645223228009180488c0244601,0x80091804000008a0000045000123008400008a2000001100000088000004c8c8a64645]) (cr := [0x1a88b850e50c9912791170a1c60d3224da22b025c19a64499445c2870874c893288a2e0e17419126511451310eb3224ee1438c526449d604b83a4c893a2e0e16299127451310dd3224e819998566449d0358f50cc893b85c18359912740729c2b3224ee1ac66866449d1abc290cc893ac5c290e1912770a250cb3224ee14460d66449d605c19b0c893b85108759912745c217433224c5c4680d6e449ea08b052dc89316e10915b91262d1a13437224c5a262296e449dd4cc450dc893,0x1a33a2962191274e0317447224ee1a300d66449d0347690cc893a04d5d0599127408ee22b3224e816660d66449d38419d05c893a06c19d59912770c2306b3224ee03462966449dc05c0bacc893b861282d9912746a252c33224f316502b26449ea2b10564c893d6c783a09912758b840e93224e8b988e826449bb74d5804c89317183035b91262ea0c14b7224c5ba02456e4498b7030d0dc89316c188a5b91274eb31a037224ca22b170948664499445c2bd2960c893,0x22d3846457224c5b818cd0e4498b60788a5c893bac2f114391274eb1e3407224e222b1a0b4866449e445033b290cc893888a068ed641912791158c2ca193224e222811dcc8a6449b44562e10874c893c88a33a252c191265114e1062e87224ee15880ba6449dc18b282cc893ac4170359912746744a433224f1a20d582e449d03476b04c893ac4146749912758b8422b3224e8ce895826449d38418d0dc893a067690e1912740d1d6453224eb185a1986449d62e043b0c893,0xd60ca350cc893b8506314b91274039da589224eb18594326449d025d4b05c893ac19adcc1912745cc42e83224e97aea5812449d60c1b0acc893a04af106b912758306c2b3224e8b9886866449d2f5d480e4893b811a306b91277022c6297224e806e8cd0e449dc06318a5c893a05981acb91277034406b7224e8ac685d06449d06cc0d61c893b80c6306b91277011838d7224e8ac6858a6449d17160e15c89317183306b9127a82c58297224c5d418c52e4498ba8388adc893,0x6122b0650750e449c445c0c628acc893a88ac5c44a199127111403ab1a97224ca22807396962449e445630a650cc893888a04af52c1912651170333b4b1224f2228b9884ba2449944505d981ac4893288a5e9752c0912758b889417224ee06878566449dc18a6505c893ac613034b912745cc4258b224e82ecc0d0e449b234b8560c893ac69481599127403abd433224e817386b06449d03531b14c893a04af5609912770d0bb583224e82ecc2b06449d2f4bab00c893,0x1a01ba474171262d0748e82e24c68ee06c0cc498745d21629893b31b9d101712705a33660a624c6b858c531c49d00dd19a238931683a334471261d1743588624e8ac685d10c49c168ccd819893b00b99b033126d102d0748c8ae24ca226aeea4310c499445158d21629893688b31b9d204712651105a336688624ca22c02e6cd10c498b41d2306b8931a3b81a1c312766373a018e24e0b466c8b0c498b41d1912b89383314e60cb127456342c4a624e0b4666870c49d805ccd0e1893,0x4a20685dc0d81c49b440746b0c2c5893688b33373a20312791105d432cc1624ca2297a59ab00c49ea30318ce9893a01d638c53126342ee060ae24c3a358610ec49d1a1798829893a5e966a033126d1035c2c8c52e24da235045918a5c49944500dd233438936881683a466871265101d17486b0624ca228ac690ba0c499444168cd9b01893288b00b9b36031262d0748c8ae24e6aeea4310c49d158d21629893b31b9d204712705a336688624ec02e6cd10c49ea3032314b893,0x1688d4660c8c53127111a8a0c6356624ca2280758e3a0c49e440b7031c741893]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf60 : Safe 3 [3968,2144,2072,1104,1060,578,552] :=
  runRoot_sound 3 (pr := [0x2220246011101230088809180444048c0232300991804c0002600010021180508c028000140000911512008460142300a00005000020021180508c0280001400008008460142300a0000500002ccd000088008a000440045088a45000220022908c028460140000a0000599a323009918044000120000a225112889,0x12000000a00005000020044048c02024024601004000002646013230088000004c00026000100400000142300a1180480000028000140000801000000508c02846012000000a000050000200101230080020246010010123008400000142300a118048000002800014000080024601223009118040000022024601,0x210123008809180401012300888091804201230089009180420000011000000991804c8c022000001300009800041009180420000009000000508c02846012000000a00005000020402460108000002400000142300a11804800000280001400008004048c0200080918048048c0220000009000000508c0284601,0x800048c02100000088000004400000220000011000000880000044000002646013230088000004c000260001000918040048c020024601022024601080918044048c022000001100000088000004c8c02646011000000980004c000208048c02402460120000009000000480000028460142300900000050000280001,0x800918042000001100000088000004400000220000011000000880000044000002646013230088000004c000260001]) (cr := [0xd105a3384c693834b856098d273502ca1931a4f60250f526349cd46b2b04c693d43a20ac9912635d187413224c594519c263498735d5804c8939a81682e18d278570505d3224e5c35a5886349dc1e80d74c89316582b2318d262c14666531a4c39752c0c6449cc0594174c693980b286698d2705d652c631a4f514406b66449e1a0b5910c693a05a333218d2606b63a433224f0ae894166449ed687290cc89302d9702d99127ae15c3433224c6ae5c08664498d2bc680cc893,0x3051ac2c531a4c4cebc40a6449db806c1b0c893ba80d836191274519b14c3224edd98c6886449dc18a2970c8931758296218d2743cc63443224c0d2d74866449eb83b290cc893c28ae505991260596e21b3224e8d43868664498d5cb880cc8932889a81650598d26d113502ca1931a4da235026b4166449b444145a3330c6932889a8d652c18d26511a874406b3224da20596615906349b445105a3330c6932880e6ba96019127a8135a193224e0a2d19c263498b2cc2b04c693,0x8b3582b04c693d04b466098d27ae80505d3224e6145a1986349c1708cd0cca93b846052e99127857452c43224f4128c58a6349cc2c16864c693dac9466098d278562cac13224e8d1d02b264498d1ea2b04c8939459466098d2730b0505d31a4e6144a19a6349e15894b14c893a34601ae991262cd452c431a4f4168c5886349cc28b4170c693d841a82e99127851652c33224ee10514b664498b2c14b18c69302c7ab2299127ae0ec6453224f0a2b8c1a6449816578874c893,0x2289ad2c431a4f5025a1986349ca06843b4c693a261732218d2744b7064431a4e8b84c296e449da08d052dc893a340ed05991274519ca433224e8c1e229764498d1db810cc89388898582d0598d27111ae805a0b3224f222614594326349d4441a8a3170c693c88c2b1652c19127111708c514b3224f22059ac14b06349e446825a3160c6939851650598d2706a28c6331a4f0ac5948664498b358290cc693b04b852198d27ae805a193224e0d4519c26349dc2314564c893,0xca28981acc6939451887618d2746d4664431a4e892e0c8a6349ea2d80178c693945a206718d27a8b0306e31a4f5140accc6349da2694b18c693a36a232318d274614566631a4f5105a4386349ea20b4330c6939450f03618d272817066c31a4f510621d86349d1357a910c693a25b832218d27a882ca1931a4c5126b5826349ea06a3384c6939451a07498d2745d28cc131a4f5104a43a63498a24d4b14c693145cf03618d2628ba60e931a4e8d85cc886349ea0594870c693,0x375c0414b7224ee04680d6e449d1a11682dc893a291a521b912746a3114b7224c686dc086e4498b4cd480dc893288d441652198d2651028935a5831a4da235104b4326349e444a288f034c6936889409706698d2651128a3421d31a4da228da899906349b445125b8320c69394511e1498d272812e0e931a4e8da899826349d125b8304c6931449ad2198d27a8825a0b31a4e5025c0d66349ca28d08acc693a36a262198d274496e04331a4c5126a58a6349ea2094334c693,0xd1a694b18c693a34a297318d27641462c531a4f5160a4386349ca30781b0c693d441686618d26289702ec31a4e514621d86349d1b4b8b10c693a2eb816218d27a8b20a1931a4c519d94326449ca20a33a4c693945c207498d2745d2878131a4c49aeac026349ea2c14870c693945b017b18d27a882d0cc31a4c516621d86349d1a6b8b10c69396c06e6318d27a890521d31a4ed10505e863498a34781b0c6939461087698d2744b362c531a4e8d6e05886349d828d4b10c693,0x3511a8b20a4331a4f222516880bc6349c444a340f034c693c88d4482d0c98d2751028dae05c31a4da225170843a6349b4851a697160c693888a2cd702c18d2791164146a5831a4e51a0785263498a36b8384c693945c211598d27469a5cc131a4e8b35c1826349d9051ab04c693945a017a18d2728d0606b31a4f5120a19a6349ca2e043b0c693a34d316298d27459702c631a4ec806a58a6349ca2ca0178c693d4591d2318d27689050ce31a4c51252c5c6349da3494b18c693,
0xea2094326c69394513034b8d27a88211a971a4e8d6035886349d125c1906c69314692d6098d27a8ae01593224f513081d26349d166a3304c6931263ab00d8d2628d252c531a4c512cd412e349ea2034332c693d44d2960d8d2746941ac431a4c5d6e2c0863498a34b4b10c6931453350638d27a82250ccb1a4e51b4a5836349d13407505c693a26a466298d262e9a960431a4edc408296e449d188981adc893b84228a5b912745c233433224c685dc08764498b61d480dc893,0x1c88a34b01ac18d27111459a919831a4da206b36a5806349ca2833035c693d4480d05d8d274696034331a4e8b3523066349d834c0d0cc69314692d2198d27a8844a0bb1a4f513194876349d16680d0cc693a26948c198d26359b520331a4e51a601d26349ea25803a4c693d459007498d2746960ac131a4e8d0615c263498d66d5804c693144a750638d2728d0606971a4f5120a1936349ca2c181a5c693a26d4d6218d2744d702c1b1a4c4bb52c0863498a3694b06c693,0x1d448450cd8d2728070761b1a4f512635836349ea24043a6c693a2680ba0d8d2744070761b1a4c43aeac032349ea2414866c6939403a86658d2628d1e06991a4e518421d36349d12c2731ac693a35b8160c8d2705d81ac431a4eeb808c52e449db88118a5c893b8119c06b912768220d4b7224e8d087682e449d148ce521c893a350f114b9126342edc087224c5a5cd480e449b440a3496960c693c88144a66a0b8d26d11a8844a19b1a4f223512034336349b446a2632962c693,0xea28a462e4693d44d2d2198d274598134391a4c49aea4066349ea0ca0566469394118570d8d27a89410e991a4f516021d32349d1a506b064693b8538560c8d27a8825219b1a4c5126a58363498a2e781a64693145cc8d4c8d274583174431a4f5045948723498a34a69624693d4032d0cc8d262896919991a4f5044b4332349ca3696960c693a25831ac18d274196919891a4c4d4ea5812349ea019682e4693144b48c5c8d2744b0634331a4e832d23072349c1acc0d0cc693,0xea08d4670c693d44c210e98d27453a519831a4c498dd58063498a219ab14c693d45608ae1912728b810ec31a4e8a75198863498931d5814c693d4422d0e18d2628ae1a1e3224c5075cc586349ea26043b0c693a21b466218d2625c7560431a4f5160343863498a34a6b10c6931443731618d2728a310ec31a4e8b8d19886349ea2c0690e469314690d2c58d2728c25a1931a4c512523336349ea20368664693d44d2d2c18d274694135891a4c49aea58063498a348690ec693,0xca340f034c693d4482d0c98d2628dae05c31a4e5170843a6349d136a4d624693a2cd702c18d2625c752c091a4e507098566349ea30a468cc693945c211598d2744da92c591a4e8ba5230663498971d480e4693d441652198d2628935a5831a4f5104b4326349ca288f034c6939409706698d2728a3421d31a4e8d6026b12349d125b8320c6939451a61598d27a81a91a331a4e8d6026872349d174a460cc693d45901a198d2628d2535831a4c519d328664498a24b4664c693,0xea2632d21c693a2cd013438d2745c6523071a4c49a9d480e3498a3496960c6939460650cd8d27a8844a19b1a4f512034336349ea2632962c693a34b01ac18d27453a919891a4c49aea5806349ea2c8450cc693146a756218d2728d3021d31a4f512c043a6349da2418564c693d459010e98d274696035831a4e8d01c2b8634989353ab00c693d41900d598d2728d480ec31a4f506403566349d1642350cc693a0c1467298d262e36e60431a4f516414866349ea20368664693,0x76835858b0b498983d4196169398078532c2d27300f086d85a4ea2351640690e349b440a3494d2c4693c88946065a198d279102892d23331a4da23510896866349e446a2406d0cc693288d411a919c8d26d11a898cb4b11a4f2228d2c04d62349944514e948cc4693688126a752c08d2728c0cb4171a4c5125a462e349ea2406d05c693d411a91a38d274696026871a4e8a74a460e349c235981a1c693146929a438d27a8a2523171a4f51089682e349ea30348d1c693,
0x39112ea1cd4885a4ca23682eb0b10b499446d05d61621693c881350f50642d2791135a1ea0c85a4da204ba8b1910b49ed05d610e1693da0bac21c2d2746a1e06585a4e8d7580870b4989751610e169382e98162c2d272ea26a4385a4f582e86870b49eb05d0d0e16931351a831c2d2735a3506385a4e6b46b0870b49e12d141721693d60af52242d27741ad2c485a4ec145cc890b49ed45d4b121693d28bab2242d2770b4664485a4e6a04a0bb0b49cc03981b61693,0xd186a199616931ad83521c2d2706b7064485a4e0945d4330b49eb04bab061693d6097560c2d27a0d2dcc185a4f5106ac8b0b49cd689ab061693834b8322c2d270414dc1d85a4e0d4cb98b0b49c1a997316169312cc2b22c2d262617066585a4c6b03d48b0b49c12d070761693c2418336c2d27ac10dcc585a4c4d460ccb0b498d6c0f116169398598322c2d2784a0ea1c85a4f5970ac890b49eb01bab12169312dc2b2242d2635a1ea4485a4e8d6e0c890b499444d451052e1693,0x225a3530465a4c5d48d608cb49d135101b19693b00360d632d2745da034465a4e12209453a870b49b440b2c1ab221693648d6086eac42d26c91ac10dd5885a4da204da515910b49b4409a8d43321693c881ad81ea442d26d1106b2e0c885a4c5960d5830b4989b4a2b0616931351a870c2d2635b03d4185a4e0d65c1830b498b2c1a90e1693d6086ea1c2d27ac10dd4385a4c4da514870b4989a8d418e169383597021c2d27ac10eac585a4f5821d58b0b49e175159121693,0xc1a5b811196939ad066a232d2635c0cc2c65a4c6ba6a408cb4989751611196939ad0751232d2706b3034465a4c4b60d602cb49c1b416c059693134bac00b2d2625d44b0165a4e0d2dc202cb49eb20bac0596939459b580b2d2770a3530465a4e6b44d602cb498d6c1ac059693835b818232d274583434465a4e81a606c8cb498b30b6111969316e2356242d27ac80dd4465a4f0906a458cb4989a5d4811969312ea252232d2634948d4465a4c4c2ea448cb49d1311a0b19693,0x3ae1aca4385a4c4b70b0870b49d130b01ae1693a2eb0621c2d277402d81985a4c4b46b1830b49eb86b2b0616931a5c2560c2d2744d440e985a4e8d6c19830b49812ed29161693105da562c2d27843b58c585a4c4b858c8b0b49894694b16169312e12b22c2d27891ac80dd6065a4ca204b60d4c0cb4994441b4169819693288134bac2032d2651025d44b0865a4f1206b611ac0cb4994441a5b8181969312d8352232d2706d05a4465a4e0c2ea0c8cb498d6c235119693,0xeb058f5221693c351466642d27a6174a5885a4ec128b9910b49897512962169312eb056442d2770968cc885a4c0965d4170b49eb059a90e1693d60b31a1c2d276082e64585a4c5928b8870b49dd20ba90e1693b06c2b22c2d2604d66a4585a4c41acd58b0b49e82e94b161693834d4322c2d2626a252c585a4c4d60ac8b0b49dd00b602e1693ba016c0cc2d2760c1e80d85a4f5c3594b10b49c1a87ac221693a26a202ec2d2744c2c0cd85a4ee805b0170b498b28d610e1693,0x89a5d6060969312ea258c12d2706b2615825a4f4a25d6064b49e944bac0c9693a26a358192d2730a34ac425a4e5946d6064b49dc2e12b1096931059758192d27ac82eb1825a4f5825d6304b49eb04bac609693d0696ccc12d2735a26b1825a4c5928b3304b498a2c3350e1693144d66ac42d27a89aca5885a4f513594b10b49d160d0d62169316616c2c42d262cd458c885a4e8b0686870b49d1acd4306169317416521c2d262e944ac185a4ee820b4170b49dd04168661693,0x168812eb058c82d27ac163d6025a4c4b6097304b498bb5825609693b04a2ccc12d2625d44b0865a4c4bac16304b49c1a5985609693ba012d80b2d262cb06b0865a4f4c2e9610cb49e985d2c219693176b04a432d2706b3580865a4c4bac1610cb49c1a598521969302597580b2d27ac166b0865a4f4a25d4c0cb49e944ba981969398696e8432d262c94598865a4e6b44d610cb49dd0096c0c969312d8358c12d27a6174b1825a4f4c2e96304b49d1b5125609693,
0x5a22514680bb0b49b445160d0ba21693a8816c1ac2c42d279112815ea6085a4c51a39a830b49ca28d01ae1693a2c1a1a1c2d272815eb0185a4c51a4d4870b49dd6098d0e1693b46181b1c2d2746a31b0385a4c5b0686870b49ca05d4c0e1693d858282e42d2628b1ea4485a4e8c35a5890b498ba0b4b1216931aca296242d2651174025b0165a4da22e804b6064b49e446b058f5841693288d30ba58582d26511a6174b0b05a4da205dac12b20b49944097512c2c1693,0x1c889459702c42d262e906a4385a4f5860ba870b498974a290e169316182ea1c2d2728b2e04385a4c5d20d5830b49c106af506169312e94560c2d2728b2e0c185a4f5860d58b0b49c106ba90e1693c35a296242d262c306ac585a4e516e05890b49c128ba8661693d6417560c2d2705166ac185a4f0905b9830b498b20bab061693c2032e0ec2d27841302ed85a4e0835788b0b498b0c1731616939b598162c2d27511a8b04a0b85a4ea2051a39a910b49d446d60d29621693,0x1d2cb852232d2635970a4465a4e4045da88cb49e835d41119693d28374a232d27a6a2d84465a4e6a35a448cb49ca0eb709196931b5d290232d27a5970b0165a4e8834b602cb498d65c2c059693126b3500b2d27ac12eb0165a4e0a2cd602cb49c130bac059693900bb580b2d27ac065d4465a4f0826a458cb49d106969119693b01136a232d2634d7520465a4e1220948ba870b49d440ba41a9621693c48d6182eac42d27111041abd4885a4f2204ba514b10b49e240b0c175621693,0x1b85d056212d2620b2eb0325a4f5825d6304b49eb20bac609693828b358c12d278482d99825a4c5905d6304b49ea05966609693ba0b0505c2d2620d63d4885a4ee820b4330b49e185a31721693a20d2d2c42d2625d84a5885a4c6b2514b10b49dda5a31621693106b3521c2d2604b2ea0b85a4e882cb8870b49dda898d0e1693b05131a1c2d27441852e585a4d923580cbac0cb49b446965c29819693688a20d2d8432d26d1035970a6065a4d9224045dac0cb49b4409359a9019693,0xd13096c219693166b04a432d2625d84b0865a4c6b251610cb49d825985219693106b1eb012d2765d3095825a4e8834b610cb498b358256096931ac9458c12d2624d66a4065a4c41acd610cb49812cbac05969382c1753032d274416598865a4e0968b8c0cb49cda0ba98196939441753032d2770944b0325a4c4d60ba304b49d13096c609693a20d2d8c12d26359308e825a4c4bb096304b4989359ab00969382c1758192d27051a6b0325a4e8d28d6064b49cda0bac0c9693,0x722261053ac0cb49b444b81c23a21693d2c14ea232d26353a6a0385a4e6d053a88cb49cc20a751196939a8384a1c2d27a5065d4465a4f41743a88cb49c1a9d050e1693b8510ea232d272e07094385a4e883435894b49e148a33d216931619856252d2624c6e604a5a4ea22e1289602cb49d4408358f5841693c88b8412d8192d2791144c25b0b05a4da228834b6160b49e440b358252c1693a8812ec258582d2791035928b0b05a4ee104b602cb49d974c25219693,0x1171d28b032d272d10e16065a4f4c2d86c0cb49e104bac05969382ca70b032d27441a536065a4e09a9d440cb49ca20b8d819693125c6e8032d27a616cb1825a4f696896304b49d10696c6096931319a50c52d262c330b18a5a4f418592b04b49892eba3009693c20b61a1c2d277090519985a4f6068a3390b49d10694d621693c29128cf42d262c330b5885a4c4971b9810b499446941975819693c88d2c14eb032d27511a0ba1d6065a4da220b8e81d10b49e444da0a75819693,0x5a220a31b2962349e4451a5821ac1693c88174b04a582d27911a0c2c86b05a4e6a451052e349c181d20a5d693828c6ca438d2784b3086865a4e0d4e8450e349da209a1a19693126b352032d27111a096836065a4da234c2d86c60b49e446d2d10d8c1693888d04a2c1992d2751145d0e16305a4da228834a6c60b49944098cba50c1693288161985b182d26510263a512b05a4da204971ba300b49ed2d10d819693c2583580b2d2765d08d6065a4c4c65d280cb498b0cc2d819693,
0x2d11352289052da4da236b21829c1b49b446161b0414b693288c2c960a706d26d110518d9290da4da230966061a1b49b4441a99a1143693688b441318686d26d1024d4cd480da4f6b2182919b49e164b05233693c259818456d2706a66840ada4ed104c6115b49d83433022b6936889a91441598d279113514882b31a4da220c0e90566b49e4451a4060acd693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf61 : Safe 3 [3968,2144,2072,1104,1060,578,545,321] :=
  runRoot_sound 3 (pr := [0x10000002aa2c155160554588ac8b01159160aa470552382a80c154060aa03180004c0002088890444480040000a0000408889220022a2224d140268a01]) (cr := [0xea057a884c693144af51098d2740ce6a2931a4ed830645863498b848cd14c693d601983618d26288f0a6531a4edc20645863498b84acd10c693b70118a618d27680f0a6431a4ee11e14886349da04381b1c693d40370a638d276813134471a4ed00ea468e349da06c6831c693a2e130a638d276823414c71a4e8d03b4186349d14672910c693a30788a658d263476e04431a4e5c01744853a9ea08b0531c6939700e8861ad262e06538471a4c5a262298e349d14c18d11c693,0x1a88b848f0a418d2784a2b94131a4c096bd4426349cd4d9a805c693129d3500b8d262e121b4171a4e0d753282e349812d3a885c693a3037510b8d263606ea2171a4c5c24a6866349db841052cc693d60a183618d2768830a6331a4ee1261486634981aca6505c693d40961a0b8d2705a3434171a4e502cd412e3498a0d9a8c5c6931b0a7510b8d276e12022b31a4edc2062986349eb05101acc693160b853198d27708f0a4431a4f6164ae8263498d4495d04c693,0x1034b5d20c8d27ae0eca4191a4f0a2b941323498165b88664693a350e1a0c8d263572e20191a4c0d6c74832349e15d128264693dad0e520c8d2605b2e05991a4f5c2b868323498d5cb810646931a578d00c8d272ea0160c95a4f5058b05323498b28318c6569316504439cad272e043a2195a4c5d0174e12349eb4060ca62713a2b304344cd2768cc832889c4ca22dc240c8a63499440b84959a0c693a88b708231498d27911ac14380d31a4f220582bc2986349d445a2078530c693,0x8b73c68064693bae02314c8d276e20462991a4ee046701b2349da088352e4693a3421da0c8d274523394891a4e8d43c45323498d0bb702246931697352048d27ae0e994191a4c0b29d4332349ed60a5d06469302ba7510c8d2784a5e14191a4c5a5cd4032349db881052e4693a3113035c8d277084514b91a4e8b84668323498d0bb8116469316c3a901c8d2606a6c74191a4f5c1d86832349eba88cd064693c30b3504c8d262e14ea2191a4c6accc28323498d617a8064693,0x81aba65064693160a750cc8d27a80ec34191a4c5c0bd44323498b5c3850646931a98f500c8d27ac1a8a0b91a4f5021b4172349eb060c1a64693b06781a0c8d263437520391a4ed0342c1b2349ea01958a64693d4085da0c8d276810e34391a4ed03464d12349ea04399164693b408f1a0c8d262cace34091a4ed021c0d72349ea01b852e4693b40989a1c8d276807523391a4ed03634172349816cce9064693d8581d04c8d27b5a1ea4191a4f0b45c0b32349dc04acd064693,0xdb84058a64693d45641d448d2624ceea4031a4c5c34ae8323498d05ba8664693d458c6a0c8d2625a5ea0191a4f614cae8323498b01ba8664693c2d819a0c8d277531e14191a4c43abd40323498b06ba82e4693160d652198d276c00e14b91a4f51483a872349eb06a1d064693160d4ba448d262c18bb4191a4edc20c0d72349eb06058364693b43c41d448d2760c5e06891a4c4c5dd4812349ed6c0f5064693b858350cc8d274521ea2191a4c5a63b8032349ea2c635064693,0xd148da885c693129d3500b8d27b0b1ca6831a4c6a2195d06349ed6c80ba0c693d4092ea098d262cc29d4431a4c510d7a886349d0218f514c693164a5ea018d263510cb4331a4f6b64068663498ba0ba88cc693a043351598d262c94ea0331a4f616196866349ed6c80d0cc6931661751198d2740c66a2b31a4c5929d4066349ec2c94d0cc6931a8929a198d27a814ea2331a4c5129d4466349d0319a8acc693170d2ba0c8d262c19d94831a4c582676826349db04181acc693,0xca04af504c69318191ea298d26360e9d4431a4c43a57a806349ca01d650cc69382dc0ca198d2630326a2b31a4c6c25d44663498874ba80cc693d609a8a0b8d27a8121b4171a4f58260c1a6349db06118a4c693b606303618d276099e06831a4c498dd480e349e1357650746931a517510b8d263612ea2171a4c498dd402e3498b84ba505c693160d633418d27ac101c0d71a4ed8303052e349db00381b1c693d45841d438d276087606871a4f0945d282e3498d2d1a885c693,
0x1688d457083a88d271116098bc0d11a4e220498bba902349ed29a1ca0c693025366a198d2784a4572831a4c094d7a886349d14e0f510c693129ce6a018d27a115c1a831a4c5c2386d06349d128c750cc693c259a97418d2604ae9d4431a4e8c19ba886349e1442f510c6931262eea018d262c19d34891a4c58262e836349eb04c0835c693b60c2114b8d27a8ae03a831a4ec131c0d0e34989317a902c6930358e99418d262c06cd4331a4e5034acd06349e16c119a0c693,0x3111ac1350e831a4da205833a6522349c440b04c5da0c693288b7090606b8d27111ac1302c1b1a4f222d830858a6349b445b03070364693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf62 : Safe 3 [3968,2144,2072,1104,1060,578,545,304] :=
  runRoot_sound 3 (pr := [0x10000002aa2c1551605545800400000260001300008111516088a8b40000a00004088470442382200c1100608803]) (cr := [0xeb8176c054713b40b9980a8e27a8b83a0951c4f016d0632a3898da0ae9054713b83a2c20a8e2776943a4151c4f50457602a389ea2ba0c054713d40a5d10a8e262c17095931a4e0d5e16026349ea05704a4c693b80ae0b098d274573094131a4e8c4662ca6349d108d6074c693a310e09698d27052c5d0531a4f0343960a63498c6872894c6930439ac1698d263005db8d51c4c6a0d10baa3898c4176c1547131a077106a8e27b405da4551c4e8c2b260aa389e159a0c154713,0x1d48b461593028e26f2170acd06051c4c5d41a232a3898b70781314713b8334580a8e2768c2b24451c4ee159a088a3898b802ee35471317105d82a8e2770845c4351c4f5d01748aa389da30acc054713b8574180a8e262ea0dc1951c4c5d056682a3898ba0770254713b833452228e262e82b22951c4ee159a202a3898b8036e2d471317106d81a8e262e82e20b51c4f5d01b486a389da30acc054713b8534181a8e262e05db0151c4c5c1dc418a389dc0d1610d4713,0x1d40a5850d8e2730146b09b1a4c460dc2536349c185644a6c693830acd80d8d2605670b21b1a4e5043d44363498998b4186c6931288f0a4d8d2625184359b1a4c681da6036349ea0460d86c693c2076940d8e2743984341b1a4e602ba0c36349cc0574426c693c052e850d8e2620b84a59b1a4c5c2384536349862cc3186c693c0570530d8d262b984a41b1a4f4205c0176e2a389dc40ba83442d4713c4817105db028e276102e81dc4151c4de22e0cd1610a389e846ba02ed214713,0x8941c21aec6939810ed10d8d263405da60b1a4c663506236389ea018c1b2c693830ac9b058d2785668310b1c4c600bb71563898d41a216ac7131882ed8158e26340ee20ab1c4f680bb4856389c18564d12c693c2b3418158e262660da21b1a4e600aa23363a9ea18320a6c693c1834454d8e278405da81b1c4e82e612836349cc40b442ec6931a8320a5d8d278622414bb1a4c4c0cc6876349818194a8ec753830acd80d8d2785741881b1c4e604574436349e808ac586c693,0xd1661290cc693c26a18b0d8d27852c4941b1a4e8c4662996349d108d602ec693a01d1c3458d278580b161b1a4e0a58ba116349e06872c22c6931852e52258d2630675224b1a4e898616176349e1489282ec693a01d21a1d8d2785058b0cb1a4e0ac5d0836349d18396106c69318670d10d8d2735018a61b1a4f0ac494136349e14162a86c713a20d602cd8d2780b1d301b1a4f0a1cb08363498d4394186c693033d4890d8d272820bd44b1a4e62057443634989418f0a6c693,0xd16610d0cc693a2d801d198d2745c2036331a4e614574186349cb80ae884c693d40a5d0a18e262c17094b31a4f016c74c06349c1abc2c20c693158b30c618d277015c14c31a4e8ae612906349ea052e888c713940b81ae18d2744af034431a4e502e60d86349dc052c598c693a2e781a218d2744771d4431a4f0b42a0b86389dd852d510c713a356852218e2743a34a4431a4e8b9a14886389cc28b418cc693d40ba83198d2740d6434331a4f502c10d66349dc058298cc693,0xcc2d0688cc693c25a0d1198d2744a46b0331a4ec148d6066349c168c6c0cc69312d1889598d2730ae8a0c31a4c695d141863498b288f0a4c693bb5a843818e262e81da6031a4e8ae610d06349eb408c1b0c693a2bc203618d276873086831a4eec0d6a886389e02da0a70c713b83a294218e27a822ba8431c4ed11e06886349e171ad510c713bb5a81c218e263622ba8431c4e8ae606886349dd8d0ea10c713b43981a218d2730b4506331a4f0968a0c663498b84b0e0cc693,0xd14cc21a1c6931683303638d276017336031a4c5c0cb08ce3498b44c0c35c693a2998422b8d262d06606571a4ec02e66886349cc2ba0d10c693c25343a218d2780b4175431c4e0d68b8426349d11d23580c693b01ac6b018d2705d4336031a4c4ba8644a63498b433a890c693c253451198d2780b41aa331c4ec068d6066349e16506c0cc6931aca089598d262d07512331a4e614d14466349e02d06a8cc713a21a358198d2785941b0331a4c6b28225663498b41d448cc693,
0xea283444cc713169c238298d262d82b3a031a4c5cc6a2226389d159981a2469316b1a11618d2770acd11031c4f5a40825663498ba02ec14c693c2c281c1d8e262e60c1a531a4ed06612866349cb4107511c69394506614b8d272e045a2171a4c5d01b4c0e349eb4040ca5c713d680703638d2760c2b36031a4ee14d0620e389cb8116831c693968181a638d2760c2b30531a4ee14d0508e389cb802d510c753d4116414b8d272e01da2131a4c5c0cb0e0e3498b44c0ca5c693,0x1688a2b3308688d27911ad00c60d91a4f222c18564d82349bc85c2b341884713165063c0d8d262ca0e10bb1a4c5d01769123498b98d41854713a2b3308458d27ad00c60cb1a4ec18564d12349dc2b34181471397102ba0c8d262ca0e12b31a4e5c0876832349eb40629464713a2b3309418d2760c2b260b1a4ee159a0a12389cb8816885c69316506614b8d272e043a21b1a4c5d0174c16349e161429c1c713d680603638d2760c2b36031a4ee15d06206389cb70058b0c693,0x34912d0417a891a4e2225c40ae886349e440b2831e14c69388816507086b8d271112e043b4431a4f2205d0176982349bc40b98d4188c713]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf63 : Safe 3 [3968,2144,2072,1104,1060,578,545,296] :=
  runRoot_sound 3 (pr := [0x4000000aa8b055458155160800000440000026000130000888a8b00800000288a8b40000a000040020000009000000500002800010008000002400000140000a00004111006020000009000000500002800016668111006040000012000000a0000500002ccd011100608000002400000140000a0000599a]) (cr := [0xeba89290cc693a261691198d262e9a504331a4ee02514c663498af416114c693166b8c0198d2604baba4431a4f096874186349dd3076910c693c251702e18d262e73504431a4edd8386886349dcf0b2910c6931ab98d0218d2606b5ca4431a4ee0c5a2186349ed4572910c693a28c2c2e18d27700e8a6431a4c57a8b08863498b9dc6010c6930358e52298d2628d1eb0531a4c5d33948a63498ba0ba114c6931a50e91298d262b835c4531a4c6b18b08a6349899ea6014c693,0x168815e9458418d265102ccee30031a4f5d4392826349d144c2c64c6931739a50098d277011d16131a4c57a516026349d11da3404c693b8312d0618d2746128c5c31a4f0d6e74886349d19dd4110c69315e9452218d262ccee20431a4ee144a2166349eba872910c693a261691198d262e7a504431a4ed02606c66349eb84b610cc693166b8c0198d276e02382931a4ed02612b26349d130ae884c6931357a88098d276813316131a4c599dd0026349db80901acc693,0x230b5ca0c31a4c096dc4386349dda870d10c693b850e1a218d262d72e20431a4c0d6b948863498c2d72910c693b807688618d274614631c31a4c5785a60863498af514c10c693a1dc298218d260695ca4531a4f5c1c948a63498c2b96034c6931741718298d2606b9d22531a4c6c1c845a63498d2b14c14c69315cd290298d265116e02380d31a4da22e0c4b4426349e446ba872520c693a88a289858598d2651144c2ba4431a4ea205ce694106349e445c0474530c693,0xc440babb8c00c693c2515d0618d2784a28c5c31a4e8985748863498b1e16910c6931a5ac52218d2760768c4431a4f5c1d92826349d1a0a3464c6931a5ac58098d262eaee20431a4f5c1d94886349dc2074434c693a261698198d277402832b31a4c696ea60663498badc600cc693b86a1d1098d2768830b1931a4e898576026349dd00ac4a4c6931757740098d2770c2d06331a4f5c2c94866349d106b4c0cc693a20b819598d2634ac530531a4c09ad748863498c2bb2910c693,0x38517580c31a4c0bab34486349da3066510c69316b3ac0218d26057a994431a4c50f532886349dd702e510c693c2d1a88618d262e67510431a4c63a8760863498c7562c10c6931ab3350218d2606a6394531a4c614c760a63498c34660b4c69302e9ac0698d262e066a2531a4c0ba3344a63498174660b4c6931633ac0298d2751170d43a0c31a4da235c1d92906349e445c2076884c693a88a341463198d2791144c2ba6031a4f222e80560ca6349e440d2d62980c693,0xd023384b4c693185363a218d2785166a0c31a4edcf11a886349d17338510c693b46119a218d262d8cea0431a4f5c1d92826349eba88e504c69312e7a88098d2768c2316131a4f4185760263498b63d6004c693b702241598d27aea2194331a4ed0441ac663498973d4404c693b46118b098d27a0c2bb0131a4c5b1eb0026349db808e0a4c693d70b1ca098d27680e0d6131a4c4b9ea2026349da04cc584c693d00b9d8098d2606a6b94431a4f5c1d32886349eba866510c693,0x344c2d22171a4c4d752202e349da04c0d85c693b30d6520b8d262cd7180171a4c615ca60a63498c34708b4c6931a56291298d262e11c22d31a4c6a23344a63498d44660b4c693163c6c0298d265116e04470531a4da235c1d86506349e446ba88cca0c693688d45120d498d265116821c1ac31a4ea204b99d4406349e445a308c8b0c693c88d06159b018d279102d8ceb0031a4f69682e886349e12d1a830c693d63a70a218d2625ccea0431a4c68750e886349e830acd10c693,0xdd00344a5c69316c7740098d277080d10d71a4ee108829ae349d13034c15c6931a5948c198d277400832d71a4ed184328663498b65c600cc693b8112886b8d277082c14971a4e880dba02e3498b2ea440cc693b8037094b8d276813194331a4eea088252e349dd708e504c693135788a218d2768c2316131a4ed184728263498d4ec6811c693a2cc2034b8d277082d10971a4e8985a602e349dd00a0ca5c693b051a1a0b8d262dd7180171a4ee144a212e349d184d01a5c693,
0x235846b0531a4c6959144a634981599a894c6931a52c58298d2629734a0531a4ea22e0689442e349e445c2036885c693888b8422c14b8d2791144c0da6071a4ca2043aea440e349e445d0034195c693c88b461199418d279102d8ee30031a4ee101b418e349d13036911c69310eba90238d277400d06c71a4ed184660a6349d80dc0d11c693b81a250638d277084580d71a4e898cc282e349da308cd10c69316c7710218d2744385a2171a4e8981b602e3498875d4405c693,0x8a19930b4c6931697260298d27ae0c482931a4edcf4c2826349d11dd4404c6931a5a458198d262d326a0331a4f5c2992866349eb80320acc693b76330a198d274437510331a4c598d160663498c2ba6510c693025a750e18d276c78e14431a4e8accc2886349dc282e510c6931697350218d27ae0ec94131a4edc04c2b263498d2d62c04c69316b9350098d2630b4b94431a4c514ea2386349ed452e510c693a19ba88218d262bc68b0431a4e82ee160863498a3332514c693,0x22e33394531a4c5066a23a63498b8c620b4c69317112e1298d2631b18a2531a4c6363160a63498318d44b4c693688d7074c9418d271116e00cc2b31a4da235c18320a6349b445b9e330a0c693688a233751018d2791034b4b16031a4f2205a5c9a8063498a253a870c693d63a750218d274466ea0431a4c696962886349d80bb8510c693d7074ca218d27ae0c182c31a4e88cea20a63498d2d3ac0cc6931697350218d260594cc1d31a4f0d5d320a6349815d33094c693,0xdb8e9850cc693a0e930a198d27a8225a2331a4c5c6c16066349d225c2c0cc693d450e41498d276ece614131a4e88f4c2826349ea0476884c6931758c58098d2774383b4431a4f0868d4386349eb0d78510c6931297b50218d26363a874431a4c4c75628863498363184b4c693da915ca218d262837511c31a4f6a6872886349ea0876890c693171ac58218d2748770b0431a4f5d43928263498a2c98564c693a33930a098d262eb18a2131a4c57a516026349d11dc2c04c693,0x22e99ca41b1a4c5d05d08363498d2874886c69315c1ae20d8d26358c5841b1a4c4cf530036349e446b8d0e4a0c693c88141b261598d27911a834390531a4e222dc7398506349d445073930a0c693c88d4111da218d279102e36316031a4f222911dc2c063498a0d9a870c693d71ac5c218d27462eea0431a4c5c6c62886349d223b8510c693d71a1ca218d27a834382c31a4e839cc2886349ea088e894c693d4112d8198d27488f0b0531a4f5c6892866349ea0d120acc693,0x8ae9d4406469315e22d80c8d2741af0b0191a4edc0480d66349dc04d01acc693a261691198d2625da910331a4ee02514c66349d98672914c6931a5b8c0198d260694b948b1a4c5199929163498c2972c06c69317422e3058d262e858829b1a4c0d4e748963498a33d4c06c6931b02e422d8d2631b18b08b1a4c68cea601634981ac70d06c6931468e1a0d8d262e8c4149b1a4c0a73d44363498a1c3a886c69317462830d8d262e8c5841b1a4c0d63948363498a347ac06c693,0x8babb8810c693031b5ca0c8d262837581991a4e8d4332832349e02d6688646931ab3ac00c8d2770c2d06331a4eea0410d66349d105d4c0cc693ba0bb18198d27700e434531a4edc04701a6349dc1896884c693a3099c0698d2745130b0b31a4e89857488634989abd4880c693b808e8a618d27661ab94831a4c599dc6006349dd442e614c693b409818e98d2626af520431a4ed02660ca6349d9462e614c693a35781a218d2606b4b94191a4c0b4ea2332349eb85665064693,0xdd708650cc693135788a0c8d2770a2116331a4ee144328663498d4ec680e4693b702241598d2775c2194331a4e8a44c2c6634989a9c450e4693b85108b198d2770a2194331a4c6a6634072349db80860acc693ba81089598d274506616331a4c4cce228b2349da04c458cc693b4098ca198d2770d43a0c31a4e8b98901a6349dc2076884c693a341463198d2744c2ba6031a4ee80560ca6349dc28721a0c69316e7718018d2745c43c2c31a4ed18606b86349d808ae614c693,
0x8b61b8c01c693b70228c638d2768c3034c71a4e899c230a6349da308cd10c69316c3710238d2770c0da0c71a4ee044b442e349db80720a4c693a203ad3038d274417036171a4c594ea440e349d101b8195c693b409999418d2744075a4471a4e882e0698e3498b29d4811c693a203703638d276813330531a4edc088e0a6349dd4111894c693bae1199418d2768c2612931a4e8ac19858634989ab388a24693b461191618d2768c2332831a4c6a5cc6812349dd41104acc693,0xdc0d12885c693b8405d10d8d276e04382991a4e8981b4c0e3498875d4881c693ba006832b8d2768c2332831a4c5b1dc6006349dc3505d10c693b44070b198d274438574431a4e8981aec06349da3078584c69310eaf51018d277400d62531a4c5b19ba006349dd081458cc693a2606d8198d2621d7510331a4ee801a25663498b4eba00cc693b86a0d0638d277080da2171a4edc089052e349d13036981c693b60181b0b8d2621bae22071a4ee801c0cae349da308cca0c693,0x6a22e1a82e832349b445c0b12d10c693c88b8405da218d275114680d18c71a4ea22dc08720a6349e44513035d304693a88b460f03618d2651021d5ea4411a4f222e801ac196349e445a308c9944693c8816c66e3008d277080bb4191a4e8d01a3172349d13035d224693b460f034c8d2621d5ea4091a4ee801ac1b2349da308c982c693b01af03448d27702c4b4191a4e8d01a3466349dd410f0a64693b460f034c8d2745664c2831a4ed18464d123498b63371024693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf64 : Safe 3 [3968,2144,2072,1104,1060,578,545,290] :=
  runRoot_sound 3 (pr := [0x4000002000001100000088000004c0002600010444582222c00800000240000012000000a000050000204445888a470100000048000002400000140000a0000599a]) (cr := [0xda20d0564c693b00d5d8098d276883394131a4e819e82c26349ec25b610cc693b841843598d27601ad30331a4ee10594866349d1a0b01acc693a05d283198d27b095d84531a4ee105b0166349d806b4c0cc693b807652218d27460ec06c31a4f612d74886349e16316830c693dac0ed2218d260596e05c31a4ee103b48863498d1ea2910c693a03b703218d27b095d84531a4c4a33d28a6349897676114c69312e1352298d2625634c4531a4c5d18948a63498b9e86814c693,0x3601ad22171a4f5035a442e3498a26b4885c693b4418434b8d277082d80971a4ec035a602e349d806b2905c693a20d6034b8d26511b096bb0831a4da22e118b6026349d445830cc434c693a88b051a50598d26511601aba6031a4f222e103b2906349e4451a076034c693c88a03ba50618d2760c3312931a4ec14694326349dc2076504c693a340ec1498d2740774a2131a4f402d74186349e975a3110c693b00d5d2218d27ae635a4431a4c5b9dc4086349ec25aec04c693,0xd808d6505c693a211ac14b8d276884610d71a4ed026308ae349da2313114c693a342c0b0d8d277084580d71a4ed0268682e349dc202252ec693b060e52298d2740870d6331a4ec170c21ae349da04c6505c693b84058a658d27708c4c4531a4ec183b08a6349d82e02635c693b40861a338d2770818949b1a4ed104d4866349d830b290cc693a34201b1d8d2768d0312931a4ee16070526349d8291a505c693b4419ca098d274583316131a4f612db082e349e970b6105c693,0x34681d80d31a4e80ee94186349ed687a5064693c2d1ac0cc8d27a821db0191a4f0a4574432349ddabc25064693b44608d618d2760a3405d31a4ed0317a886349dc2076114c693a03ba03298d2768d0086b31a4ee10610d66349d806b4c0cc693b841652198d274682c06b31a4e8174a0c66349b44582e184a5c693688b8422d80b8d26d116813186871a4f222e10162536349d445a2313520c693c88b060eca418d279114685806cb1a4ec183a2c26349dba3d0504c693,0xd160c458cc693d84aed8418d27a5c1db0831a4f402d76026349e805b310cc693b00d5d2218d27a819da4431a4c5d03b48863498b9db3100c693d2d05ea218d27a0a3521c31a4c5d4b1a8863498d6bb8810c69302d85ea218d278583521c31a4edd087a8863498d610f510c693163b710218d27b096d84331a4f4b85b0866349d806b488cc693d40d691198d26289ad22331a4ed1a0621a6349dc2316c04c693b061988698d2760a34a0b31a4ec03574c06349dc2076520c693,0xdc08765224693a342c03658d2760c3516171a4ec1a89a82e349dc08765064693a310ec14c8d2768d0862531a4ee1610e0a6349dc2e0c8b0c693b44c341498d2760ac8d2831a4ed13066506349d1660c8b0c693a206741698d2770b0882b31a4ee17022c66349dc250650cc693a34a08b198d274407416b31a4ed1a102566349dc2e0458cc693b05234a198d277094194331a4e8d2822c66349d101d05acc693b468089598d2770b0182b31a4ec148d2866349da20c650cc693,0xd00dd0d11c693b85d0310d8d2760a4680bb1a4ed03466506349dc25058a64693b842c4c458d2770303b08b1a4e806bd2886349da019a50cc693b84a08a5c8d2760c46843b1a4e806e94466349dc2e804a5c693b8423086b8d27681a186871a4ee12862526349da2113521c693b8182ca438d274694806c71a4e818e8688e349da0686115c693b4422622b8d274694816171a4e806e9442e349d82e184a5c693b8422d80b8d276819986891a4ee10162536349da2313520c693,0x351160c46621b1a4ea22c148d282e349d445a068cc344693c88b84a0b1298d27511688589a911a4f222e06076522349e4451a52c0364693c88a01af43448d2760c4662531a4ec148d2866349d8310e8b0c693b742f41418d2770303b2831a4e8c60760a6349d043ba510c693b4630310d8d276884098bb1a4ed03466116349da2162622c693a34a581618d27402ee94431a4ee10d1602e349d83118435c693b40d1c3418d277094112971a4ee06072916349d025381b1c693,
0x6a22e1740c4a6349b445c2162d80c693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf65 : Safe 3 [3968,2144,2072,1104,1060,578,545,276] :=
  runRoot_sound 3 (pr := [0x200001000000880000044000002200000130000980004010000004800000240000012000000a0000500002004000001200000090000004800000280001400008010000004800000240000012000000a0000500002]) (cr := [0x895e82912969312cd710232d27b4b44a4465a4f59858688cb498dadd01119693b05c21a232d2706b4506465a4c4d663408cb49ec2596c059693d2e12d80b2d2624d7510165a4e5130b602cb4989a5ba0059693d85b252232d2785c2d22465a4c6d66a088cb49ca30b4c119693174a252232d27b0965a4465a4ee930b488cb498d1dd41121693d06a252232d262c7a8a4485a4e882dc0c8cb49ec2cb29119693a361683232d2774028a6465a4ecc0510d8cb49d82e161119693,0x37417506385a4c5d60d4870b49ea23b0e161693c2c8302ec2d2704c1e06d85a4c599dc08b0b498b9d83116169382873036c2d27a88e9d4485a4f0b06a0b90b49db331a9121693173a352242d2770af0a4485a4ca23612cb610cb49e446d6416c219693288d2e12d3032d27110359b4a0865a4f222e120b290cb49e4409ad82c219693288134b718032d27b5905b0165a4c6b369402cb49cc2d12c059693135b0580b2d2760970b0165a4ec034b488cb49c02ea31919693,0x164894074cd442d275116cd18d4885a4e220599dd4110b49b440b9d835221693c88945730a442d2785906a1985a4ed9a31a830b498b33ba8061693173b06a0c2d2728ae614185a4f502cc0bb0b49ca03a66161693943b3022c2d277062606d85a4e515cc08b0b49ca03a75121693b6683521c2d262ccf504585a4c5cec148d0b49ca2bc29121693d44766a0c2d27280ecd4185a4c59aea0870b49ca351290e169394598521c2d27a8961d4385a4e50299a870b49cbac1a90e1693,0x1944af0a0c2d2624d5ea0185a4e5128ce830b49c1467a8861693d64a1ea0c2d2624d7520385a4e5128d4870b49cda50f5061693828da911c2d2728af034485a4c49aea4070b49ca28ce91216939b505ea242d27ac94178585a4f0928c43b0b49c160788b61693126af102c2d272894664585a4e6b282f0b0b49c14678896169393005e16c2d272503035d85a4e511e068b0b49c940cc1b61693823c40d6c2d27a0cf034585a4d923511d87510b49d4461641a82e1693,0x360af094185a4c582e74430b498973d60061693025d6521c2d277402d10b85a4ec170b0870b49d106a298e1693b00d4435c2d27891ac9417a885a4ca230928d4870b499444a25781a21693288126af52042d265112894674885a4f1226d282f510b4994441467a91216939281702ec2d272895e04585a4ee103c0db0b49cda505e161693b06af022c2d27ac941d4385a4e512e06870b498d65d480e1693984c2d21c2d2736941d4385a4e0c2ea4470b49e1251a8661693,0xdda41690e169316517031c2d27b0965a4385a4f6b20b4870b498d66d410e1693b8482d21c2d2634730a4585a4e882dc0c70b498166b290e1693c2c82d05c2d274416e06385a4c692ea0870b4989a51a90e1693166b0521c2d27b0b2b94885a4ee818b4430b49d130ce0361693a2518585c2d2760770b0885a4ee803a2990b49d980744361693b03b858442d27a812b80d85a4f502e10bb0b49da33c21161693a06d5832c2d2770af084585a4f616572830b49e805d60661693,0xd806969119693970b463232d26257a0a44a5a4c4b35c408cb498166b2c219693c2c82d80b2d27301a5a6065a4e51661290cb498d25d28219693134a34a432d2625d28b0865a4e5d60d282cb498d25d2805969317583580b2d2625d28b0165a4f612cae910b49e125a1d061693ba4c1da442d2784945c0b85a4e88c5b8190b498d1cba8221693133946a442d262c7ac14885a4e881db8190b49e125a282e1693dac16521c2d278682e06b85a4c696622870b49dc2e10d0e1693,0x895e94522169312ccee2042d2784968b0165a4f6b059610cb49cc05b29819693b069858432d2634b3422865a4ee17090d0cb49cdad12c219693134b718032d27b096576025a4f402cd6064b49d80695d809693944af0b012d2624d5ea2025a4e5128cec04b498966774009693980b658192d2728970b0325a4c6b2ea2064b49cc2616c0c9693134b740192d27b0965b0865a4ee930b610cb49d8069698196931a3ba50442d27a0d4494865a4c4af416114b498966b8c019693,
0x4a23612caec20b49c446125a1d809693888ba4c1db082d271118494598165a4ca22c034ae980b49b44581cb858416936881a3974a082d26d1026728d2905a4da204af4a2c20b499440966771801693ba4c1db012d2785906b0325a4ed9a31a504b498d1cba5009693173b06b012d26257a516025a4ec11dc2c04b49e805b1d061693d00b28c5c2d27601a574885a4ec0e5a3110b49ca18b46321693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf66 : Safe 3 [3968,2144,2072,1104,1060,578,545,274] :=
  runRoot_sound 3 (pr := [0x4000200000110000008800000440000022000001300009800040200000090000004800000240000012000000a000050000200800000240000012000000900000048000002800014000080200000090000004800000240000012000000a0000500002]) (cr := [0x1688966ba91032d26d102c985a6065a4da204b3514c0cb49d120d69119693d2cda90232d2634943a44a5a4e5c03b4890b498985b2c059693b04b8580b2d26259a8b0165a4f59859488cb49dd2e10d119693b2ed08a232d262cb8434465a4e0a35a448cb4981a5b2c059693ba4c2d80b2d272cd7510165a4c5930b602cb49ea34b29119693b80d691232d27281ad22465a4c59708688cb4981a5b29119693130b652232d274416e22465a4c6b6066890b498bac60d121693,0x182ca302ec2d276e86078585a4e515cc08b0b498d6181e16169396873022c2d2785826a1985a4e515cc2830b498b23b70061693b74306a1c2d2728af034485a4c6b0c1a870b498b23b8816169302d866a1c2d2705a44d4385a4e6b489a870b498b25b880e169302d91ea0c2d276e903d4185a4e516606870b498d640f506169302d863c2c2d278582621d85a4e0a1cc45b0b498d6181e16169316477102c2d26d100696cb0865a4da204c2d9610cb49b445d26169819693,0x32514605d85a4e4173c08b0b49cb4111e1616939688f022c2d27a5a0cd4385a4f0a36a4470b49cb411350e16931ad97101c2d2706a2ea1985a4f0a33d4430b498d6c77006169396821ea242d2635aee20485a4f4b447a830b49e146d488e169396811ea0c2d27a5a0c78585a4e0d45c43b0b49e146788961693968223c2c2d2636b1e20585a4e9200b618f510b49d4461609a90e1693c48b74303d442d26d1128ae606885a4f1206b0c0f510b49e440b23b71021693,0x1130aeca442d27a016574185a4c092db8870b49d103b711216931ad9033442d262eb2306885a4c4b5cb8810b49d9b0b290e1693d8416505c2d274416e22385a4c6b6406870b49dd0510d0e169316e97101c2d2605d64a4385a4f402d94170b49dd3510d0e1693175901a1c2d2625b2e20385a4c0d2d94870b498985b290e1693a20b7111c2d262cb8434385a4c597406870b49d24696831ea2169388883517521c2d275118519ea4485a4f1225a088f510b49e440d6c771021693,0x81a57658096938351758192d274498576025a4f4b33d4404b498d25a1d8096931ad8ee8012d27b4968b0325a4f4b36a2064b498d25a2c0c96931ad9740192d2605d64b0865a4f402d9602cb49c1741698196939ae82d3032d2626968a6065a4c592cb880cb4989a5a2c059693164b7400b2d260696cb0865a4c4c2d9610cb49d120d69819693d2cda91032d2634943a60a5a4e5c03b4c10b49d120d69119693966ba90232d2634943a44a5a4c4b351488cb4981a5765221693,0x2d102615d96105a4f223402caec04b49c440125b66219693c88a24c2ba602d27511a599ea4405a4f220692d0e980b49e4409a5ac5301693888126765c402d278494574185a4f0928a3170b49d12615d221693d2ccf52042d263496874885a4c4d2d62910b49d903b46221693130aecb012d2785826b0325a4ec11dc2c04b4989a5ac580969316476e8012d2766c2cb0865a4f61059602cb49ed25a29819693d2cda91032d2634968a6065a4e6a20b4c0cb498b34971019693,0xb4401a5765841693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf67 : Safe 3 [3968,2144,2072,1104,1060,578,545,273] :=
  runRoot_sound 3 (pr := [0x80040000022000001100000088000004400000220000013000098000404000001200000090000004800000240000012000000a00005000020100000048000002400000120000009000000480000028000140000804000001200000090000004800000240000012000000a0000500002]) (cr := [0x16881263751032d26d1160981b6065a4da22c806a6c0cb49eb25385119693d2ca750232d2624c6ea0465a4ec1303688cb49d900d4d1196931a0b61a232d27a5b0e14465a4f0a29d448cb49c031ba89196939681a1a232d263416cb0165a4f4b2ea202cb49cc25c2c0596931a4d4580b2d2766985b0165a4f612d8688cb49ea053a8919693d65870a232d2740c66a2c65a4e51703288cb49ec25b2c059693d64b8580b2d2624d7510165a4ec130b602cb4989a6a2c059693,0x1d64370a232d2624c6ea0465a4ec10e1688cb498931d4511969382d0751232d27a5a6614465a4e018dd448cb49d94610d11969312d8750232d27b4968b0165a4c6ba6a202cb49cc2ca2c05969397082d80b2d2625b3580165a4f6129b288cb49ea01ba8919693a063351632d2728a7094465a4c5929d408cb49ec25b2c059693d64b8580b2d2624d7510165a4ec130b602cb4989a6a2c059693688d84b61b032d26d103416c36065a4da235929c2c0cb49b4469653a8819693,0x23414d94465a4f0a0dd448cb49c02e3a891969396e384a232d2625b0ea0465a4f594cc288cb49d0263a8b19693b44d01a232d262c94ea0465a4f692d1602cb498d74d4405969398594580b2d272e105b0165a4c4b66b002cb498d05b2c059693d2cba880b2d2730970b0165a4c69351602cb49d9a616c059693288d84a6cb032d27911b496836065a4ca23590dc2c0cb499440931ba8819693288b04385b032d2651024c7516065a4f2204b61d600cb49ed25a0d119693,0x36518474425a4c4b63d4084b49ec25b1d8096931a0b63b012d27ac95e16025a4f4b2bd4404b49892e7a8809693905a33b012d272c02e76025a4f592bc2884b49e9657a8109693125cf50212d2720b4674425a4e5805ce884b499440d05365819693c88da4b41b032d26511a586ea2065a4ea206ba1d440cb4994409a1b85819693288b26385b032d2791025b0eb0065a4f692d0688cb49e961ba81196931ae8750232d262686e14465a4ec98e1688cb49c1683a8919693,0xd946119a2169312d8cea042d263414d96065a4f692d06c0cb49e963ba8809693125cf51012d2720ba876025a4e5830aec04b49896c7ac009693d84aec3442d27a8125d4185a4f501d3a890b49eb2b870a21693a04ccea2c2d27689a066885a4c592b3a810b49eb2b985061693a04cf514c2d27689a074185a4c592bd4030b49ec25765809693da4b43b012d27ac8ee16025a4c4973d4404b49c82ea1d809693960c2bb012d2625b1eb0025a4f4b5cc2884b49c02e7a8909693,0x2d11b095d86c05a4ca206829b1d80b49e446d25a0bb01693688d00b66b012d26d11ac8e9c2c05a4da234b1d3a880b49d44092e675101693c88905d433602d279112c18566c05a4f2204b633ac00b49ed25a0ba21693c24b46a0c2d27ac8e9c2885a4f4b1d3a810b49892e675021693905d433442d272c18566885a4e0b433a890b498d05363a21693d00b66a0c2d27a5ae1c2885a4f0a1d3a890b49c02e675121693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf68 : Safe 3 [3968,2144,2072,1104,1060,578,545,268] :=
  runRoot_sound 3 (pr := [0x4008000004400000220000011000000880000044000002200000130000980004080000024000001200000090000004800000240000012000000a0000500002]) (cr := [0x19add30a0c6d2770bb41418da4c597112831b49b4461609ad80b693688d2d9b51016d26d112e160d282da4da206865d2805b49b440b8d83580b693688129d28b016d27a5b36a042da4f5045d4485b49dc0cba810b693129d28a216d2725da8b842da4e506e12885b49e80d98510b693981c2d8216d2705385a242da4f0b04d6885b49e168da890b693970b06a216d277422ea242da4c5c6c1a885b498d6ea20d0b693985a358216d27a836e1042da4e6a70b4485b49cb80d6c10b693,0xca21ba880b69312cc68b016d272e80506c65a4edd040252cb498ba5804359693d04b81b016d26259752202da4e41b0b4c05b49cb3606982b693034b4cb016d27a01653602da4e8906a6c05b49e804bac04b6939663751016d262594ea202da4e41b0a6c05b49cc01d6510b693ba5c44a216d2765c741442da4c4a7682885b498b2e22510b693b7402032b2d27289a812965a4f512c021acb49ca251a521969312c3a91056d2720d81a60ada4e5806b4c05b49dc04d65063693,0x25116e80460ca5a4ca225d00ac1b0b49d445ba0818949693c88d44b1810d2d2711128958d2905a4da234b0ed4881b49b4409653a9103693688906c29a606d26d112c031b4c0da4f0b0476c04b49e96c7a8809693b608c69412d2624cee94025a4f512076c04b49e94095d809693130b4cb016d27469a1b602da4f5929d4405b49d821b8580b693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf69 : Safe 3 [3968,2144,2072,1104,1060,578,545,266] :=
  runRoot_sound 3 (pr := [0x201000000880000044000002200000110000008800000440000022000001300009800041000000480000024000001200000090000004800000240000012000000a0000500002]) (cr := [0x1900d69b016d27849453602da4e402dd6025b4989353a880b693d04b41b016d2621d2dd002da4f5988b2885b49d13506510b693129da0a216d2774d419442da4c4d4e94085b499444d661ad80b693288d64d751016d2651170d2ea202da4f2204d2d22c05b49e440b21b7400b693d64d750216d2770d2ea042da4c4d2d22885b49ca01ba890b693d66a2cc216d2730d741442da4e0c2d34485b498969d2810b6939acc35a216d27a81aea242da4ee985d4485b498b21b7010b693,0x3911a8834621a5a4f222d1340c4a4b49b445a23834341693288121bae2206d27911a096834c0da4f222583036981b49c440931b35203693dac305b016d2785844b602da4f4b4cd4405b498931ba500b693d44305b016d2625c6c1602da4ec225c2c05b49e165d1d809693d647751012d27288eea2025a4f4d2d0ec04b498b21b7400b693d64008b0d6d272e98010d65a4edd008252cb498935d08a0b693d04b453016d276414686865a4c498cd4815b49ec21b2d80b693,0x62225d30a0585b49e446b20068b0b693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf70 : Safe 3 [3968,2144,2072,1104,1060,578,545,265] :=
  runRoot_sound 3 (pr := [0x10200000110000008800000440000022000001100000088000004400000220000013000098000420000009000000480000024000001200000090000004800000240000012000000a0000500002]) (cr := [0x180d19ea242d27a006cd4385a4e4035acd10b49c805af5061693101d1ea2c2d27003abd4485a4c436677010b49c806b5d809693c24a2bb012d27a598ea2065a4c4875d440cb49e825a1d80969310d9ae8032d265113006d96065a4f223692d22c0cb49d4469663a88196932881a99751032d279103496916065a4ca2043a5ba00cb49ed25a45119693d2cc750232d263532ea0465a4c692d2288cb49c070ba891969398036ca232d2620d4ea3465a4e6a45d448cb498874b70119693,0x2d100695d32c05a4ca23400d9ac0cb49c444806b59b01693c88c24a2b3602d271112016bd6025a4ea234b317a880b49944090eaf5101693c88d04b433602d2651021b33ba005a4f090d1a870b49e125159a21693024b5ea0c2d27a598bd4085a4c48757a810b49e825a19a21693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf71 : Safe 3 [3968,2144,2072,1104,1060,578,545,262] :=
  runRoot_sound 3 (pr := [0x41000000880000044000002200000110000008800000440000022000001100000088000004c000260001]) (cr := [0x62235908a04a5b49e446b20a40b0b693888974c0110d6d279116e8042252da4ea234b31d4881b49944090eba9103693c88d04b43a602d271116414630d0da4e220498b9a902b49ed6116580b693a34225b016d276c060d282da4c694cd2805b498bb1b0580b693d28225b016d27311661602da4ecd8586c05b49d1b4b0d80b693b04c70b016d273094ea202da4f4d2d06c05b498d21b7400b693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf72 : Safe 3 [3968,2144,2072,1104,1060,578,545,261] :=
  runRoot_sound 3 (pr := [0x420000011000000880000044000002200000110000008800000440000022000001100000088000004c000260001]) (cr := [0x5a204c2ba6580b49d446160875819693a88c2cba17602d26d11ac8e9d4405a4da22c119b8580b49b444a23375101693c88d34b417602d279102c85dba005a4f4a203a870b49eb23a75021693b0466e1442d27288cdd4085a4f4d2d05d10b49ca01775121693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf73 : Safe 3 [3968,2144,2072,1104,1060,578,545,259] :=
  runRoot_sound 3 (pr := [0x4400000220000011000000880000044000002200000110000008800000440000022000001100000088000004c000260001]) (cr := [0xc445d21c1db01693a88c2c306b032d279118584476c05a4ea234b4c7a880b49d445b018c69416938881262ee9402d27911a886076c05a4f2204b8d8c580b49e445844770b01693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf74 : Safe 3 [3968,2144,2072,1104,1060,578,524] :=
  runRoot_sound 3 (pr := [0x800000011410000005000028000102211c1108e0880304401800000045000000228800001140000001140000008a0000004504000008a2000004501000002283564586aa0301548e0aa470550182a80c600013000080000011511512445448020000500002220000910000488000244000122000088000240001,0x101000000480000028000140000b334000468803088d10068880300023440180011a200c20000009000000500002800016668d10060000001140000008a20000045000000045000000228000001141000002288000011404000008a0d59161aa80c20000013000098000400000008a000000045000000008a000000045,0x4800000280001400008020000228800000240000012000000a000050000200800008a200000090000004800000280001400008400008a0000880001144400008a2ac8b012000022809000011420000011000000980004c00020020000009000000500002800010008000002400000140000a0000468a8b088803,0x220000011000000980004c0002020000229000011480000024000001200000090000005000028000100800008a40000452000000900000048000002400000140000a000042000045100002280011000022888000114200004504800008a400004508000004400000220000013000098000402000022880000024000001,0x11000000980004c0002200004501200002284000002200000110000008800000440000022000001100000088000004c000260001111116400000120000009000000480000024000001200000090000004800000280001400008000004500000228000011400880001144400008a10000228800011440000022000001,0x11000000880000044000002200000110000008800000440000022000001100000088000004400000220000013000098000400000450000022820000451000000880000044000002200000110000008800000440000022000001]) (cr := [0xeb00cc1b0c693d601682e18d27a882d2c431a4ee133668a6449d82dc0b10c693b709011598d27ac10606b31a4ed83082966349db00c0d8cc693b04d81a198d276e10322c31a4c5c2660d86349db009852cc693160d417298d27a882d2c431a4ee16666866449da308c8b0c693146d183618d27a812d0cc31a4c51ae05c86349ea20b4170c693a2ccd9a31912744b702c431a4e81b067586349dc308c1b0c693b80d18a618d27701702ec31a4ee184a0b86349d1a894b10c693,0x1888d6082d0598d27911a8905a5831a4f242e1666cd06449c445825b8160c693970c231498d262c1750e131a4f5820b4326349ea2416b04c693b8599ba099127609750c131a4e5c3300d66449ea058e90cc893940d5d0599127280ee22b3224f502c60d66449dc2cccd0cc893a0577111991276e12062931a4ed80615c26349db0610564c693946a256098d2760d30ac131a4ed83064586349eb00b4330c693160d682e18d2728da1ac531a4ee15e66886449db840c8b0c693,0x1a3580962b912746d310c570a4f51059432e1498a34a6b05c893d40d4670b852728a340e970a4e8ba51982e149ea2094875c2931449a962b852628b9e06c70a4c5174c1d2e149d1a826b11c893b811a306c8d277022c62991a4e806e8cd12349dc06318a64693a05981acc8d277034406b91a4e8ac685d12149d06cc0d624693b80c6306c8d2740b3034b91a4e8ac6858b2149d06cc0d0e4693688b709032298d26d112e18460d31a4f2235804b4326349d440b06b8170c693,0x8b847682e429317077035c8527a8a193439224ee128258b2349db84218a64693d4090ba0d8d27281a1629b1a4ed03615932349d83406b06c693d58a0d0cc91262c1acac170a4ed800cec2e149ea2086b06c693d4416521b852628935a5870a4f5104b432e149ca288f035c29394097066b852728a3421d70a4e8d6026b0e449d125b8321c29394511e14b85272812e0e970a4e8ba0258ae449d125b8305c29314495e22b852768823c0d70a4ed03621cae149ea258ce15c293,0xeb04b8e15c293b44631a1c8527709712c591a4ec133c08ae1498b84ba505c693160d633438527ac101c0d71a4ed8303052e349db00381b1c693d45841d438d276087606871a4c582dc708e149cb86041b1c693b60c08a638d27a8b01d4171a4ec14e0688e349db84808a5c693d6083034b8d276c18414971a4ed80606c2e349d826c0d05c693d5883521c85262c1aca5870a4c5c24b432e149db00330a5c693b60183a638527a8821358b1a4ec1a026b163498ac4d690e4293,0x1c88d44a213588d2711028975c1970a4f222c1ac04d62349c445823b70644293d6010da0b8d262c19dc1c30a4f512884d0e3498a25d706cc293b06b013438d27608edc1830a4edc24218a6349ea04b0ba0c693940ba16298d272816615931a4f502584566349ca0d98560c693b06b01ac18d2740d8e15c31a4edc240c8ae149eb0416865c293d6012d0c98d262c1750cc70a4f5828843ae149ea2504d624693b84b89ac48d27609750c870a4c58358c1ae1498b0578195c293,0x116b985819852741b3314431a4f03ac0c4a63498d4591d0cc2931a5c2c619852629d440eb3224c622c62666549e0459438cca931702ed81a86262d13030bb1a4ee058ba06a189eb8176c0d4313b40b9981a86262ea4510b51c4f50282e56a189e181b4c0d4713170945719852768c20ae330a4e8b83c256614989761630cc293a2e0c5d19852745c20ae330a4ca235620b290e1499440b067652c4293a88d60a1ca198527911ac021b4331a4ea205833b83321499446b050e10ec293,0x1a2e0f094b852625d858c170a4e8b831742e149d17082b85c29380d0f0a63952705a1e14c70a4c5b303588e1498a2c78d11c293c2e10172b852785a2415970a4f0d41a1c2e5498b6616305c29318532c60b95262d130ae170a4c5a2611d2e149e14554465c31312e0a870b86a628ba52c17224c61aca582e4498da0a0b85ca9314594670b85279102e15cae030a4e220695e16306149e4460458e88cca9368880dd98b018d26d1181d6062c31a4da2283a88c5863498b8572b10c293,
0xea08a8585c713d4615070b86262ea4511171c4f0a2c85e0e1498b84a2b31c293b461056638527a822a14c71c4f51854198e1898b6605d11c293c303694238e2770a20c6570a4e5c0842c2e3a9eb40303a5c893d4112054b8ea62dd8588171c4c5c601542e3a9cb8514385c293166a2870b85262d98394170a4f0a2c8f02e1498b7401d85c293b46103b0b852785a2406b70a4f034482b2e549e16894465c293c283a0acb912630a6531872a4c5ba006b8e149e14883571c293,0xd158d0ba2429382d199b0385276017336070a4e806e8c8b2349e158c6c0cc8930e8ba1a1c85274563434390a4ec02e660ae149cb802d511c353d4116414b8d272e01da2170a4c5c0cb0e0e3498b44c0ca5c693a299843438d262d06606c71a4ec02e66c0e149ea08b0531c6931750ec06385262d05e94470a4e8a708688e349eb417a511c293b80acd80b91272e02d22171a4c5a44d052e349ea0574425c893940b8194b8d27a81591297224ee02b3602e449cb8514171c293,0x346a042ec2e24ee02885d85c49b440d70b2314c693688d411646298d26511403748cd11a4da205a0e919a23499440745d21ac4293288a2b1a42e8852651105a3366c10a4ca22c02e6cd821498b41d2322c6939abba90c4852745634858b0a4ecc6e74812349c168cd9a24293b00b9b3448527a8c0c8c531a4e806e91d063498b41d23a0c6931a3b81b0385261d174858b0a4ecc6e74406349c168cd982c2931ae16314c8d274037466891a4c5a0e8cd123498745d0d624293,0x344170ae42ca4f1204165d6065949b246b04bac60b293c48d641758c16526c9105166b182ca4f1230905b3305949e240b20bac60b293c48d40b2ccc16527ac12eb032ca4e0a2cd6065949c130bac0cb293900bb58196527a5174ac42ca4e6b44d5885949c145d6310b293a351a5621652625a34ac42ca4e6140d5c859498d4d0297238931a9a05664712635a40acc8e24c5d41a5891c49dc0526b123893ba01442e1752620cf58442ea4e8d8505c85d49e18594b10b893,0x892e1ac0cb293900d758196527a882ca1c2ca4e0b70b1885949c186b2b10b293a259466216527281ad0e42ca4c69a8958859498d2d02570b293da0bac6216527441758c42ca4f614615c85949ea28c23d0b293b841688e16527708340ec2ca4ec02ea1c859498d2d98310b29316616c621652744170ae42ca4f4144b4385949e98586b10ba93b00b467216526269750c42ca4c4b709588594989b4a2b10b293b841688e1652770c0c0ec2e24e8bb0b1885949d105c23b0b293,0x3aea45cc42e24e8c6ea1885c49ec0436b10b893b410f086571276501e14c8ca4e8bb0358919498d7112b10b893ba6a017256526511a0a25b032ca4ca20416e96305949944416cc2c60b293288830d658c1652651026974a182ca4ca205930b630594994409b4a2560b2939ad835819652626974a032ca4c5930b60659498bb4a2c0cb293105ba5819652725d751032ca4e0c3596065949c135d440cb2931769456216527a512eb032ca4e0a2cd60659498d6dd0310b293,0xca059710e3293905a1e06c6527a08302ed8ca4e0a2c788b1949c16c0f1163293830b8172c652728a1ea0c8ca4e0b7035891949c14578d123293176a35224652746ba90c48ca4e6035a5891949e944af50632939ad83560c652705163d418ca4e8d2ea18319498bb4a2b063293d288f522c65270511e3458ca4e0b43d48919498bb514b1232931058ee22c65272015dc0d8ca4f412ba70b1949c1607a9163293c26b8862c6527858302ed8ca4c51a97a885c49d1762f510b893,0x344c2e0e42ca4f082c7a885949e805d4390b2938359a8621652625b03d442ca4c53a515885c49d83078590b293ba5ba0621652706a1eb042ca4ec18313585949d830a23b0b293288d2895ea44652711120a2bd418ca4ca226b60c6b1194994441458f1a23293c8882d81ea446526511469752188ca4ca205da514b11949cd6c18d0e329382d81ea0c6527469752038ca4c5da514871949e944ba90e329390517505c6527051663438ca4e0b60d4871949cc00c6b963293,
0xc16cd600cb293136b0581965278412eb032ca4e0b60d6065949c16eb0310b293164c358196527281a6b032ca4f08257a885949e145d4390b29312e945621652625a350e42ca4c59307a885949ca28730b0b2939ad9a8621652744c2c0ec2ca4e8966a1885949cba87a890b293d00bac621652744d30ac42ca4e0b66a188594989660f510b293136b05621652765c1e9442ca4e0b43d6085949e14574690b293d2dc20761652634b858c42ca4e0d75218919498b2877410b293,0x1b80360acc712631d443588e24ee18506b91949d105c0d723293b8116885c71274694510b8ca4e887032871d49d17030d0e3893a20b8172c652770c451198e24f616995831c49eb88b2b063893b80a2664c712631d44ac18e24c5d41b1831c49dc20b44663293d70a6560c712745d858c18ca4e882e11d31949d105c2b863293c88c2095eb016526d1144d309582ca4da204ba516305949b44416cd6060b293a88164c1eb016526d1026d60b182ca4e89a6128659498974a2c0cb293,0x8d4d8052e38931a9b00acc7127a51441598ca4c6b6102b31c498d6814e663893134b8d0c465262eb01a588e24c4da506b11949eb8082b363893ba010566c652635b00b8b8e24f0b6919831c498bac14b063893b8094d60c712630b652198e24e8bb3d4831c49dc04b43263893d7507560c712746ba82c18e24eed8535831c498bac14b063893b841282cc75262095ea418ea4f6946a5831d498928d4b063a931a582960c75277082d0638ca4ee045a2331c49d1a5144663293,0xea20b2870b29382dc2c6216527061acac42ca4c6966a1885949ca06b4390b293980d6c621652620b2eb032ca4f5825d6305949eb20bac60b293828b358c165278482d9982ca4c5905d6305949ea0596660b293d60975819652705166b032ca4e0985d6065949c805dac0cb2938251750e16527ac82eac42ca4e0a2cd5885949e120b7310b2931641756216527a8164a438ca4c418dd2b11949ea26bac623293b86961ac4652634b858c88ca4c5985a6311949d130b83323293,0xd104b8d0e3293a24a3521c6527601856658ca4c5928b8871949ea20b290e3293d441650cc652728a1cc0d8ca4e0c3586b11949d130b03363293940d690e46527aca34ac88ca4f510594171949cd6cd410e3293830d61a1c652744c2c06b8ca4e8974a0871949e805d610e3293d0512d819652620b74b182ca4e0b6616305949c186b2c60b293134ba50c165262c985b182ca4c4da512b05949e944bac0cb293828b35819652635b740c42ca4c4970d6065949c806bac0cb293,0xc16cc0d81b29312e9458c165278496cc182ca4c5930b4c0d94989b4a2560b293105ba58436527a0a2cb016ca4e6b64d410d949c186b2981b29312e945843652744974a086ca4c4da51290d949e944ba981b29382517580b65278412eb086ca4e0a2cc6c0d949c16c1ac21b293164a2e843652728165d086ca4f0960b4171949e12ca28663293c2095ea44652744968cc88ca4e0c3594b119498974a2b223293d00b4666465262c985a588ca4e0945d4171949e104ba90e3293,0x3b0965b032ca4e892e160659498b2616c0cb293d44b358096d2706b857012e24e59a8d6025b49d820bac04b693134a358096d27b096d8c42ca4f4b85b1885949d106b5890b293025bab1216527851756242ca4f612cb58859498946b2b10b293b00b73121652635b017442e24c5d610e885c49944682896c21b293288105ba58586526d11a0a2cb032ca4f22308257ac219499444186b298c329368812e9458c865265102c985a630ca4da204da512b21949e104af580b293,0x1165226a216d260496eb012da4f5905d6025b4989351ac04b6931641758096d2606865d442da4ec02635885d49dba407510b69302ddab061712625a44d442da4ca23612cb63059499440946b2c60b293288d64da8701652651160835ae02ca4f222614535c05c49e4409a522b80ba93d64da8621652760835ac42ca4e614535885c4989a522b10ba93128d65819652726b751032ca4ecd35160659498966a2c0cb293160b358096d276082eb012da4c6928d6025b49d9a0bac04b693,
0x1b008756217527a00756242ea4c5b0c1a885b49c44012537580b693888900b4eb016d27521069a9d602da4e2226a04c1d25c49e444a2507580b693c8816422eb016d27069a9d442da4e402ea1985e49ea3506b10b89316422ea216d2720169d442da4e6a04c2965c49ca2c07510b693900b758096d27ac946b012da4e5128d6025b49c830bac04b693d44a758216d272814eb042da4f500dd4485b49cc04b9830ba93160a751216d272806ea242da4c0929ba885b498126d5830ba93,0x1c8812ca46b016d2791025868d602da4f090e15885d49e82037510b6931b5345621712625868d442da4c5829d6085b49ca053ac10b693c283751216d270514ea242da4e0a0dd4485b49ca0533510b69382d306a1971262cb08d442da4e502cd6025b49c16c19d04b893d041758096d2625946b012da4e5985d6025b498b0533510b693a24383a217527a0a0cd442da4ecb819a885b498b059ac04b693d2ca358096d273082eb012da4c4b28d6025b49894437510b693,0x1160b358416d27ac82ea602da4f4b28d4c05b498dad15980b8931641753016d2625946a602da4c6b7402b31c498d69805663893b84128acc652770b080e98e24f5120b99119498d4c16b22389316cd056446526351652c18e24ee024a5831d49dba418d0636931ad80ba0c7127768217418ea4ee134a5831d49d804d59063a93b8096b04c7127601732218ea4ec1842e831d498bac05d063893a88160a66b016d275112814cd602da4e2220b4c19d05c49e44682037580b693,0x8d6c18d063693d44b353016d2728166b082da4e502cd6025b49d820b7180b69312ca353016d276082e3602da4e6946b8c05b498d41b60ccb893835c0d819712765d063442da4f5045a3465c4989ac18d10b693d84b2d8c16526251acb182ca4f5936a1c05949d820d6b80b29398514d701712626948ae02ea4f694595885949c145330b0b693b06063a2175270514dc242da4f616595885949dba681d10b293b84063a2175273014ea242da4eed018e885d498125bac20b693,0xd440b66825643293dac82d8c16527449689982ca4f414596305949e83512560b2931a1a258c17527a6a2cb182ca4e6a08b052dc49dd04160a5b293c25b05c436527a88259486ca4f41a89290d9498b6682521b293160b353016d272016ea602da4f5928d4c05b49d820b8d80b693944a31b016d2720a2dc602da4ecd05c6c05b49c1ae160a5b893b60c2414b652785b088296e24e0b641710d949d83512521b2931a982ca43712605d75c216e24e6b709a82dc498da8b4685b893,0x3469a5b012da4f592ea2025b49ca25d4404b693966c2d8096d273016d8442da4c097594185b498b7630510b693945c0ca216d26283aea242da4f612d94885b49d1a696910b69302cd2d0616d2606d6e2242da4c582dc4485b49ca2e10d10b693d84b658096d27ac970b012da4c49aea2025b49d82616c04b693134d458096d2711106b8582b2e24e2226a08b0565c49c445d04160acb293c88c2d8440e97127911a88259590ca4f22341a892b21949e440d4c165643893,0x3a0165b012da4e6b3516025b49e825c2c04b69312cba88096d2720d85b012da4f502586885b498d46b4890b693165d08a216d27301a9a242da4e5d7032885b498d05b2c04b693d2cba88096d2730970b012da4c693516025b49d9a616c04b693688d84b653016d26d11469a5b082da4da200b34b6025b49b44482d1a980b693688126b8d1016d26d11609853602da4da2259b0b4c05b49c94616830b693905a352216d272896e0442da4ec130a6885b49e9a50e910ba93,0x335ba61418da4ee17682831b498b2e225063693d84b63b0165263416c7602ca4f592bc2c05949e9657a880b293125cf5101652720b467602ca4e5805cec05949b440d05b2980b693688d00b2d3016d26d11359a8a602da4da225828c6c05b49b440965d4880b693688906c2d3016d26d11669853602da4f090574885d49cb0518d10b693134b710216d27a0943a442ea4ec9b0a6885b498d05b2910b693d00b2d2216d2620b2e22c2da4e0c2dc4485b49cbae10d10b693,
0xca21ba880b69312cc68b016d272e80506c6ca4edd040252d9498ba580435b293d04b81b016d26259752202da4e41b0b4c05b49cb3606982b693034b4cb016d27a01653602da4e8906a6c05b49e804bac04b6939663751016d262594ea202da4e41b0a6c05b49cc01d6510b693ba5c44a216d2765c741442da4c4a7682885b498b2e22510b693b7402032b6527289a81296ca4f512c021ad949ca251a521b29312c3a91056d2720d81a60ada4e5806b4c05b49dc04d65063693,0x39896c20670a4f3805d602e149da2081c3ab293d44141d3565276c020c66aca4ee12e85836349e62584615c29396663522b85265116e80460caca4ca225d00ac1b1949d445ba081894b293c88d44b1810d652711128958d290ca4da234b0ed4881b49b4409653a9103693688906c29a606d26d112c031b4c0da4f0b0476c05949e96c7a880b293b608c6941652624cee9402ca4f512076c05949e94095d80b293130b4cb016d27469a1b602da4f5929d4405b49d821b8580b693,0x3609752206ca4f5804b290d949ea2082c66b293d44a0466b85276898039caca4f580415995949dc25d0d60c693d05a1ca446527ac02b94870a4edd00819b1949ea20945663293d44b0066c652728946ac88ca4f512c00bb1949dc25c6560c69316c7311438527a0b44708aca4e222513501c35949c444a250f422b293288d441703a565275116c02618caca4f242e12e30b163499446625b08c1c293688ce0175843852728943d01aca4ed804c3435949dc25c610ec693,0x3a08c5d282ca4f51058c435949da2382622b293174d4306565276c118988aca4ec1ac06314b49c7a6a3181d293288b740206656527911a88251632ca4f223512c01c359499446a258018eb293c88d60128acc65279217097186b11a4f22341688e521949e446b00965643293d44b00729652728946b182ca4f5804a2b85949dc25c61a1c693b04ba90c46527a0b447282ca4f5804b2b05949ea2094585b293944c2e8436527a89600656ca4f5804a298d949dc25c6162c693,0x722351288c474949c444a2662e8c1293c88d6016312b2526d112c170ba304a4f222c1ac061a1b499445823ba90c4293888d0462e9582527911ac023b2b04a4ca22dd0380435949e446a20b1894b293c88d44a2310d6527511688e09a90ca4ca205d350c1b1949d445b04626a43293c88b06b019582d265102d91cc450ca4e2234118ba521949ea2511894b293b44704d4165276c1189a82ca4ec1ac0650cb498b6473102b293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf75 : Safe 3 [3968,2144,2072,1104,1060,578,521,321] :=
  runRoot_sound 3 (pr := [0x1022b22c15645800055916004564586aa0323550180552382a91c154060aa03180004c000200000888900022002280000222240004400450002200228001100114100002800012222488000248889220000822224880002440001]) (cr := [0x1c88a058f076185279102672eac030a4f50258e866149ca05d18acc293d40960ad98527689b0ac330a4ee12515866149d036c2b8cc293d408eca19852785b0474330a4c6064d456e1498d83ba88cc29310e97501b8527a8063ac4b0a4f50246c5a6149dc23a2b10c293134bab019852728d300eb30a4f512c01d66149ea2c803acc293a34b05619852746830ae330a4c672eac086149d02e72b10c293b83a20761852758b300ec30a4e8cee15886149d22cc2911c693,0x1a2cd03a0b85274583076170a4c49aeac02e149ea24a2865c293145dab10b8527a89060e970a4f512021dae149d12c1ab05c293a20d8570b852626a7560470a4eb1a520572149d00eaf50e4293a05ce1ac4852740d4c6c590a4e812bd5832149dc342ed624293a0bb30ac485274bd2eac090a4eb045c2c72149d625c08ae4293ac6130a5c85274176614390a4e919cc18b21499446a0191d62c293c88d409636298527911a816461d30a4da225166c1d06149e445c2394560c293,0xd83406b0ec293d8586ca0b8d262c12ea0971a4ee00dd442e3498b2c3a805c693d589450cc85262c11ea19b0a4f5023b5832149dc1d1ab0642931359ab00b8527a8b2114370a4c51a9d588e149ca34c0875c293d44b010eb85276890615970a4f5164043ae149d1a580d61c293a34070ae3852624d4eac070a4e5045c1cae149ca0eb1e15c293b4483066b85276898c78570a4e8d2c058ae149d1a038395c29319ca7501c852728d300e970a4f512c01d2e149ea2c803a5c293,0xcba978511c293170675123852606b1d94170a4c580dd438e149c16e11d05c2931818f5163852621d5ea0470a4c0d658e82e1498b059a865c293940d63a0b85263091ea2970a4f012bd442e14989a57a805c293d58b08a1c85262c063d43b0a4f500c76b121498b84ccb1642939408f560d8527708e835890a4c4d29d580e149ca063a88ec293d4031da1c85262b136a0b90a4eb166068721498b0bba80e4293b7084315c8527a8121743b0a4e50342c576149da06c2b2e4293,0x88e6bab00c293958170b1985272876614330a4ec0f512866149d620d858cc2938c6b30a1985276e10462b30a4f5024b5866149ea04843aec293b8498ba1d85274097562330a4c472eac0c614981ac74ca1c293160366a1b8527281a566870a4f0b608cd0e149ca04af505c29318191ea2b8526360e9d4470a4c43a57a80e149ea0476505c293c2d823a0b8526282eea3470a4c6c1dd442e14988757a811c293d85363a2385277006574470a4f0b446688e149ca057a831c293,0xea3570d10c69382d646a218d2746c2534431a4eeba1c2886349d1863a890c693d58b20a1985262c06bd4390a4e50358d8a6149cb868ed60c293b468707448527708e0358b0a4c58e5d5806149cac51858cc293970d1da19852768d0e14390a4ee163068721498b1cba80cc293b709031598527ac1440eb30a4f502422b76149ca0cc2b0ec293b06a256198527ab12514330a4c582c7a866149ea048ed60c29397099dac185262892eac330a4ec0f512b06149d023bab10c293,0xea0590875c293b8593174385274032eac470a4c58cdd5812149ca0694b15c29394095e06b85276e064d8570a4ee1a5870ae149d00ccf095c29316337501c85276e1210c570a4f502585d0e149ca05d0b15c293940b30acb8527a812c22b70a4e506cc2b0e149d83580d61c293a06c70ae38527b0b0bb2831a4c5823ba826349dc0177510c693da886c7418d262886bd4431a4e8c263a8863498b1d87500c693da886ca198d262886ea2331a4e8c0ed44663498b253a80cc693,0x1288a018eeac485279102c665d5810a4e5608b858e149cac4b8115c293958c2614b8527282ecc2870a4ee11ca0d0e149d634070b1c2938c8d66143852728199d4470a4f500c8ed0e149ca04af505c293970d0bb43852768d21c2870a4ee16380d0e149d00c77511c29316332ea038527a8064758b0a4f50258d8a6149ea0591874c2939459b07418527708e515830a4e8163c1d861498b199ab02c293b7030462b8527a8064b5870a4f5025858ae149ca04bab05c293,
0x1a88d58b2114385265102c06c7a870a4ca23500c8ed62149e446a04b1962c29388894095eac185271112e1a176b10a4da22d1a4383a2149e445c23941ac4293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf76 : Safe 3 [3968,2144,2072,1104,1060,578,521,304] :=
  runRoot_sound 3 (pr := [0x100156458000559160006aa032355018200000130000980004002000000a00005000020442382211c1100608803]) (cr := [0xe14ba2c054713a291306cd9127859416c152c4ed60cc1836449e02dac46543131b415d60a8627857ab10150c4e8af41442e149da23cc406c293160b98ac9912743b331413224f0aec14426349d15ccc504c89317506e0da86262e82b34350c4c5d03b816a189dc19a2c0d431317415915a862770acd10350c4f51450616a389ea261682d4713d4114195a8e262d6211a3b0a4ed10e06076349d86ec2b0cc893a0dc1e159912621bb0ac33224e837062e664499a34c2b0cc893,0x1a0594670b8527a8d64ac170a4f51ac9582e1498bac14385c29317494660b85271102c22e62b3224f2205c4572b06449d440b4b98580c693688a0bb33141912791181aec14431a4f222915ccc5064498b08b9874c893169730a218d27417666053224e915ccc0a64498d48b250cc69380db708198d277102ca2331a4f1166a20663498d48b230cca931697858218d27a902c62b3224e9166628664498b8572b04c89316b9858098d2741b331433224f02ec144a6349ea2b144254713,0xcc1e0a885c353a0594630b8d27409aaac170c4f0b60a0c2e3498b04a31a5c693d28a0d05b912785a283997224f0a689432e449e16832865c893135381ac3912630b4ca587224c6b4c02b8e149da31a0e61c893b0dd8560b912741b83c297224c43761582e449d06e0c5c5c89334698560b912705a302cc72a4ec068781ae44989a9c0b15c893106a5e22b9127688702c472a4f0a68a198e449dc28903a5c293185a696239127a8a202e172a4ed1303182e549ea0592865c293,0xeb408c585c293b44784a0b852730a2ba2170a4e502e1632e149e02d8ec05c293a1d98520b91272817312970a4e8b9e1602e149ca31a2831c693d6ea819838e27a8c4542171c4f5a019052e3498b4cc0ca1c69316b108d6385276887032871a4f5baa0708e389ea3115031c713169981a238d276887034471a4e5c28a0c2e349ea30a8425c713940d1034b8ea62d98584171a4c5c2514c2e349ca31a2885c693d6ea84c0b8e262d33094171a4c5a7402c2e349da21c2505c693,0xb166d440cc29398516b119852740d6474330a4c5ce8a2386149ea058c1acc893a2ccc521991272dc0162c70a4f5141a226e1898b4e11c15c29316c159d0385262e63511170c4e8accc0d0e4498b58d08b1c293b856688838627ad0c412970a4c5b057a02e149d159c0d11c89316b1a0b0b852770ae888170c4f51817058e1498b70660b1c293168ace82385262d0f510c70a4f0a5a1302e5898b85644b1c29398574510b852770a303597224c5d03b602e149d15cc0d05c893,0xe128a686cc893128370759912745c0cac33224f3160aa866189dc28cc1acc8931740ed701852634ae8a0b3224e8ae660d06449d15e82870c293b44798941852774af510330a4eb17090566149c174d420cc353d4392841986a730b4562330a4c5c258f0661498d2d1416cc893c2cb81619912745d050e330a4f3a0592866149ca05cc58cc293c05b1d70185262e760a2330a4e876662906449e15d82830c693a2e798b0185271dd7510330a4e0776a2066149d0f58288cc293,0xd2f59ab024293a01d6462b85262ccf030531a4c3a3590866549d2f59a80e4293d4606462b8527403748e870a4c5a0e91d0e1498d1dc0d80c6930e8ba42c1952766373a2070a4e0b466cc065498b41d2315c2931a3b81a218d2766373a0470a4e0b466c886549e728a0d0cc8939456309498d262d2e612831a4f0958a6866449d148983acc89382ea1970195276b0660e83224e8d48905663498948b84acc693c2ca0b81995262d07312332a4e0d6821c665498b9942e10c713,0x16880e8d618589526d116666e74410a4f2220ba86598254994452f4b35604293d4506319d85262dc0c718b0a4c685dc0d12349d999b9d02429382ea19644952748ce4c18b0a4f51818c676149d00eb1c62c2931a17703058d261d1ac30872a4e8d0bcc416149d2f4b3501c293a01d6474385262dc0c8e870a4c3a3590b06549d1a1cc581c29382ea1b301952748ce60e890a4f5198318b2149d00eb23a1c29316e0647438526342f0360b1a4c3a3590b06549c1750d980ca93,
0xb446a3306462c293888d450631ab8526511403ac71d10a4f2205b818e3a21499440d0bb81b04693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf77 : Safe 3 [3968,2144,2072,1104,1060,578,521,296] :=
  runRoot_sound 3 (pr := [0x8201554580ab22c008ac8b00080000044000002600013000080445458800000288a8b40000a000040020000009000000500002800010008000002400000140000a000046880323440180008d10062234401a2200c0008d100600046880308000002400000140000a0000599a]) (cr := [0x1288d30ba58c1652651146d449582ca4ca204d2eb0305949944097512c60b293288835930ac1652625b06b032ca4e0da0b606594989a5d600cb29312ea2581965270696e1032ca4f4a25d6065949e944bac0cb293a26a35819652730a34ac42ca4e5946d6065949dc2e12b10b293ba012d0e16527b0168ce42ca4f616c3589194989a5d4310b29312dc25621652746b28cc42ca4ee805a2385949dd3513310b293b81168664712746a0cac48ca4e89a811d85949d1ad13310b293,0x1a20c65625652626b350c42ca4c5d2515885949d385a33123293a3416c62165278512cac42ca4e0ba8b1885949ed40b4390b293d46d03a21652770ba58c42ca4f4168a1c85949d1a512b10b293174d286216527b5a24ac42ca4f0bb50e085949ec25b2b10b293c25165621652626b350c42ca4c5d2c15885949d235a33123293dac16562165276602d0e42ca4e89a895885949dd00a0bb0b893b05c0d621712651174025b032ca4ca204b60d63059499446985d2c60b293,0x1688c20b658c1652791144d289582ca4ea204ba6b0305949e446d6416c60b2936881acd35601652784a2cb032ca4e0bac160659498974d600cb293dac82d819652728d2e1032ca4f612d96065949e105b2c0cb293825d4581965272c146b032ca4c6b34d4065949ec25b6310b293970a2076165278416d8c42ca4c4ba8a1c8594989aeb0310b2939b5a35621652625d356042ca4e51b081d85949e144b2b10b293d45820761652745d047442ca4e8a260ec85949ed60b6310b293,0x183037072c6527a03060ed8ca4e4168c19b1949c83539e16329383507072c65270e12e0c58ca4c4ba0d5831949c835cf5063293835a0d62465273096e0c18ca4c4b60d5831949e944af5063293d2895ea0c652706d05ac18ca4e0c2ea1c31949c1a5b83063293d411707256527ac22c784aca4f5128c1995949d1a0383b2b293b84a706256527688302ccae24ed10878195c49d10dc0b12b893a34a0c625652760a702c4ae24da23612d96305949e446128b2c60b293,0x351025d08d588ca4ca234a44af511949d44682c1a8663293888906a73d44652791106b603588ca4ea220d41d4391949e444c2c37062329312e846a1c6527a0b06a0b8ca4e0d6c06871949c1a83a88e329398586e01c6527a5225d438ca4e41a9da871949c1ad82b0632938351a870c652730b2e0c18ca4e50767a891949ca30d43323293828c5ea24652631b70ac48ca4ee228d5891949cc29b83123293981b1dc2c65276082e0cd8ca4e606c770b1949c1ac06b163293,0xcb011ab1632939ac05dc2c652728c750c58ca4e0a0d7a891949c145d43323293c2dc0d6246527aea46ac48ca4e6c0d7a891949e965383163293905a3066c65272c148cc58ca4e6d01af0b1949c170383963293d2cb8560c65270582bd418ca4c6b2e15831949cda0af5063293d06ba860c6527a5a70ac48ca4e0b7035891949ca291ab1232939a0d5ea0c652706a750c58ca4f586ea1885c49eb0d0f510b893c21b85621712634370ac42e24c63707a885c49d235a3310b893,0x225c6e6018e24ee805a23319498b28b33063293d70d6560c652746a1ea418e24e89a811d31949d1ad133063293688d2ca70ac465279110580d7a88ca4da220b05d4331949b44412dc0d623293688960a46ac465279113680d7a88ca4da2251a9d4311949e9653850e329382c17505c652704b703438ca4e58291a871949ca353a80e329382c06ea1c652704b70ac18ca4e5828d5831949cda03750e3293946ba860c65270580bd458ca4e0b06a19b1949ea20c43b63293,0xdd00968663293d80b4670c6527a6174ac18ca4c4d2ea18319498b3416b063293a3594660c652770941a0b8e24ee10507331c49d1a1a28663893ba006d0cc7127443683988e24e8d2832b11949dd80341723a93b05341cc471277082838b8e24e8d0d14171c49d129a0e0e3893c25c0ca1c652760a683838e24f0945a0b31c49e12d143263893d650f520c712744b466418e24c6970ac831c498b30b4b063893a2622d0cc712770828cc98e24e886d19831c498b0e16b063893,
0xed05d6310b29312d1a8721652770a358c42ca4e514615c85949c174c2b10b293b84a0ca1c6527b022d19c8ca4f612d86b11949e128b0d623293d84a28ccc652626b0ea188ca4c5d2c06b11949d235946623293d84b6560c652784a2cac18ca4c4d66a18319498ba582b063293d0594660c652604d4cd458ca4f612c358b1949e10586b1632930259a866c6526268750c58ca4c4d60358b1949dc25128663293b0414674c652744c25ac18ca4c49b0b5831949ea2ca33063293,0xd13096c60b293a20d2d8c16526359308e82ca4c4bb09630594989359ab00b293d2cb858196527441a5b032ca4c6b2e1606594989359a80cb293d458250e16527b5834ac42ca4e514681d85949d160d1d10b29316c1ac621652774025b032ca4c4b60d6305949e985d2c60b293d30ba58c1652746d449582ca4c4d2eb0305949897512c60b293835930ac1652625b06b032ca4e0da0b606594989a5d600cb29312ea2581965270696e1032ca4e6a2882b85949ed05d6310b293,0xe144a65623293b44130acc6527a8b0181d8ca4e8d6032b11949d181985723293174a0d8c46527851299438ca4e0a2cd41719498ba0a60ae329317533501c65262e941b038ca4ee82c22871949ec0d146723293b84828ccc65274418cb588ca4c4d61d43119498ba4a0d623293a70b28cc4652774c0cac58ca4c4d66a18319498ba4a2b063293d60b4660c652604d8cd458ca4e89a60e8b1949e10586b1632931343a862c652621d44ac58ca4ee1289606594989ac17460b293,0xc1ad80d81b29313587580365262e9283606ca4e6161b840d949e96538581b293d84b61b0365260592eb016ca4e883196c0d949c12dc0d81b293960a46b03652624d4cd406ca4f612d96305949e128b2c60b293a20c658c56527469609582ca4c4d66b03059498ba4a2c60b293126b35601652770941b038ca4f612d36311949d13036c623293b601a0acc652784169b188ca4c4d453439194989a9d60623293ba018c0ec652625c66ac08ca4f516112871949ca36060763293,0xd445c2506581b293a8812e846b186526d11b096c3630ca4f223094586c61949c446c25160ccb293688a20c65b1865279114696032b0ca4ea204d61d6061949e440ba4a0d8c3293688126a66ac0652625d08d606ca4f094586c0d949e1289ac05b293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf78 : Safe 3 [3968,2144,2072,1104,1060,578,521,290] :=
  runRoot_sound 3 (pr := [0x2002ac8b0000ab22c0400000220000011000000980004c0002004000001200000090000005000028000100100000048000002400000140000a00004004000001200000090000005000028000166684452380800000240000012000000a0000500002]) (cr := [0x8d2d12c04b693974b708096d27ac9751032ca4ec035960659498ba5c2c0cb293126b3501965260496eb012da4e4035d6025b4989351ac04b6939441758096d2728b858442da4f512cd6065949ca04bac0cb293126a3581965262cc2eb032ca4f511d9a885949ed40a3190b6931a5a252216d2760b28c442da4c0d1dd2885949dba682910b6931b4a252216d277094406c2da4e8a2c18c85b49ed681053236931ac82e2216d2760c6814c8da4c6b20b4885b49e12817190b693,0x1b84d658096d27449b0b012da4e51a0b6025b4989a5ba004b693d84b2d8096d2744970b012da4c5930b6025b49ec2536c10b693c2c1660616d2634a29a242da4c6b4d98085b49ec29b2510b693ba01468616d2634b41b042da4c5c6dcc085c49ec2532d10b6931289750616d276006ea242da4c6b6406885b498b2c3a810b693288d44766b0165275116e9341482da4ca22c03596305949e44583512520b693c881a5a258416d2651024d66ac02ca4c6960d6025b49ca3416c04b693,0x1164c2d8096d260496eb012da4f5905d6025b4989351ac04b6931641758096d27b0b64a442da4f616815985c498bae15910b893d409652216d2635ba014c8da4ed13402985b49dc2c205323693d4482e2216d2635305a448da4ca23612996c05b49d4468059ac04b693288a24370b016d27910349683602da4f2204b29ba005b49e1251a830b693a24370a216d26349683442da4e0a29d4485b49e8059a830b69382d330a216d262594dc042da4c692d16025b498965ba004b693,0x1b3680da216d27a014ea242da4c5865d4085b499446c2596c20b693c8802cd2d8096d27911b5905b082da4e2224168ba105b49e4409aca2c20b693c88d4412ca416d27b5905b012da4e0b6616025b4989aca2c04b693d051658096d2725185a0c2da4e4168b8885b4989aca2910b6939350306617527b4b44a442da4e6a280cc85d49e828b6110b69302e96c2216d2728d40b0c2da4f616814c85b49c16e16110b693174a252216d2728a461642da4f612cb6025b49d125c2c04b693,0x1a88c24a70b016d2791024d691602da4f22058659a805b49eb253a810b693c24a70a216d2624d691442da4e6a6ed4085b49ca0567510b893806b4d1216d26253758042da4ecda0b6025b49e125c2c04b693134b458096d2626966a012da4f51a902c85b49c16983510b693175844a216d262e14ea242da4e8929c2885b49894d9a810b693d64ba88096d2636b28b012da4c592cd4025b4989691ac10b693b0066e821752728c45b042da4c532e94085b4989843a8b0b693,0x1135c2514c6d2635860b888da4ed13180531b49dc2c840a63693d44305c446d2635320b488da4f032817191b49dc04b2b063293b74706a0c652635b203418da4e812dcc43194989b4c05363693b44d00a4c6d277090814d8da4f5120b8831b49897416906369302d8e6a0c6526261356298ca4f4b589a831949896b135063293164bab00c6526068e5d418ca4f602d18c31b49d806b2b0632931ac82d20c6d2776b28c418da4ea235929d4405b49c4459b406d80b693,0x8bac06510b693024aeeb016527ac9750e02ca4f5918bac059498daca2b80b29316462eb0165262c966ac02ca4f592ea20659498daca2c0cb293164b3501965260496eb032ca4f5905d606594989351ac0cb2931641758196527a88ecd602ca4edd2682905b49d806b2c60b293b06a24a416d2634b44b082da4c49acd5805949eb25d4310b293174b8562165262c785d442ca4e0b86a1c85949ea23bac10b293dac16c621652636b458442da4e6168a0c85b49ca2e16110b693,0xd9b416c20b693d00b658096d2784970a602da4c4d2d14c05b49ca3416980b69312cd2e2016d2720075d442da4e897606885b49894e83510b693134b710216d2706b858298da4ed83090525b49e16c220a6369382d905c416d2760d449482da4c6a60b2911b49cbb6165063693b46c34a0c6d27763058298da4c6a60b2831b49ec2532d80b693d00b358096d274486e1602da4c692d06c05b49896537400b693b06a0ca216d272d0707442e24f51ac32885b49ca311ac10b693,
0xd444d6e02414b693a889a8220b8c6d275116c1889052da4f2230b64220a5b49d444169905c43693c88b063449486d2791035320b290da4f223422c82e21b498d2983580b693dac305b016d2705a661602da4e518c16c05b498d0da2580b69394e96e1016d273504414ccda4ed83112035b49c169905233693b063448456d27a1164148cda4ee02596305949eb23a3580b293d04b45701652634968a602da4c4b2cb9805949dc26b2c20b693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf79 : Safe 3 [3968,2144,2072,1104,1060,578,521,289] :=
  runRoot_sound 3 (pr := [0x4005591600200000110000008800000440000026000130000802000000900000048000002400000140000a00004028a8b004000001200000090000004800000280001400008010000004800000240000012000000a0000500002ccd11148e02000000900000048000002400000140000a0000599a]) (cr := [0x89357a810b293944a33a2165270519ea242ca4e602d96065949ca25c2c0cb2931acba8819652730985b032ca4c4d2dd0065949ec2596c0cb293d2e12d819652624d751032ca4e5130b606594989a5ba00cb29302cd658196527301a5b032ca4e59aea20659498935d440cb2939460ed8216527b09657442ca4c4a25d43859498b057a890b2931a58f0a216527689067442ca4c5973d4085949ec2cae510b293d00bac0e1652760af09442ca4c582e744859498973d6010b293,0x205d64b032ca4e0ba0b6065949cd7416c0cb29316cd7401965260696cb032ca4ee930b6065949cb35d440cb293164c2d81965260695d9442ca4e8d04d4385949d1067a890b2931ad903a21652636b1ea042ca4c0d5d92885949812dd4470b293d2e7a8821652634b43b042ca4ec15e160859499446c2595d80b293288d00b358196526511601a57602ca4ca22512bc2c0594994409357a880b293288944a33b0165265102599dd002ca4f0928d4385949e9717a8123293,0x1d45819a246527b0a6b9448ca4f0b4332891949ca0bc2c163293946ced80c6527b0b639418ca4c6b6070531949ca2bc2c06329316e730a0c652728c1db018ca4da200d2bb2c05949c4441a8bac0cb293c88a24c2bb016527511a599ea202ca4f220692d0ec05949e440d6c77400b2930259750e16527449857442ca4f4b33d40859498d25a1d10b2931b50f51216527a006ea1c8ca4c4073d4591949886e770123293da4b458196527a59b51032ca4c692d160659498d6cba00cb293,0x1c8802d8e614c65265112835e1608ca4ca205a7398511949e444a350cd82329382e159a24652705a1ea0c8ca4e5c291a8919498d4d7a8123293941a33a246527700657058ca4e502b981b19498c0c730b63293c01ae612c652635a6082b8ca4f0b4472831949ca0dc2c0e3293169d30a1c6527a8b039418ca4f614d92871949816e860ae3293c2d10ca1c652605b2614b8ca4c5a74c2871949ca3506c0e329302e32ba2465276811ea0c8ca4eea311a8919498b73385123293,0x1828775121652625b1dc042ca4f4ba896065949e12516c0cb29312cda88196527a0968b032ca4c4b65d0065949e80596c0cb2939acd458196527a0970b032ca4c4b2ea2065949c83616c0cb2931017b516465262cae61442ca4f51640e88594988757a8123293c2d81ca216527a0af09442ca4f602d7448594989abd6010b293d40764a2165278563512c2ca4c4aeea2085949e82d0ec10b293d057858216526511b0a6c7288ca4ca206b4c0e0b1949e4461688cca23293,0x1b00d2bb0165272895e1602ca4c49abd4405949ca2519d80b29312ccee801652784946a1c2ca4e512bc288594989357a810b293944a33a2165270519ea242ca4f612cb6065949e97096c0cb293126ba8819652728985b032ca4c4d2dd0065949b44680572d80b293c88c24a2bb016526d11a08ee1602ca4da204b1dd4405949e446825a1d80b293c8812d8ee8016527849457442ca4f411dc28859498963ba810b293d04b43a21652706a1ea242ca4f402b96885949e1439a8b0b293,0xd803975063293141d5ea2465262cae1c288ca4f51640cd119498a65cf5023293141d7511c65262cae61418ca4f51640e8319498a759a80e3293034b4ca1c65276012ea0b8ca4c4074d45719498b2c3850e3293b46c21a1c65260695d9602ca4e0d45d6065949d12615d80b293d2ccf51016526349687602ca4c6b63ba005949c1a8ba870b293c28cf5121652635b1dc042ca4c0d2d96065949dd2616c0cb293966ba881965262c985b032ca4f612caec05949e8059ac0cb293,0xe9663a881b293121d751036527a09687602ca4c4366ba00d949ec21b2d81b293900d69b036527849453606ca4e402dd602d94989353a881b293d04b41b03652621d2dd006ca4e4035a688d949c805ba831b293806a75123652621d2dc046ca4c0d2d32c0d949e80594d81b293a241a9b036527a012eb016ca4e598dd440d94989653a881b293906c29b036527448353446ca4f0905d418d949cb31ba811b29312ca75023652720d853446ca4c0d2ba651194989419750e3293,
0x1688034ae99606526511a006cd606ca4e2224035acd81949e446125159b03293888900b5eb016527511a598bd440ca4ca2048757a881949e446825a19b0329328810d99dd00652784868d438ca4f0928acd119498125af5063293d2cc5ea046526243abd408ca4f412d0cd11949c068cf5123293d00366a1c6527201ad6688ca4e402d7a831949880e8f5163293801d5ea24652621b33b808ca4e4035aec05949e12515d80b293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf80 : Safe 3 [3968,2144,2072,1104,1060,578,521,276] :=
  runRoot_sound 3 (pr := [0x2002ac8b00800000440000022000001100000088000004c00026000100800000240000012000000900000048000002800014000080200000090000004800000240000012000000a0000500002]) (cr := [0xca2615d119293945d706232527a016cb0364a4f682d9606c949892ea2c0d9293b20a3581b2526259a6a0364a4e5d858e88c949ed05b631192939a8a0332335262dd9d0446624ec1707288c9498974d58119293d85b23a23252785b040ec64a4e0d7081d8c9498b7411d119293168983b23252728c2bb0464a4c5706a2b90949ea23a057212931a5798a2425276890674464a4e8980cec8c949ec2cb1d119293da8965623252625d4464466a4ee80560c8cd49d82e621119a93,0x21eba8b0464a4c58edd008c94980eea2cd192938c6b70823252760d3414364a4f41a0b606c9498d25d600d9293166a2581b252783906a2c64a4f08c5d448c9498d1cba811929311dd44a2325261cc2ea2464a4c4768d608c949d81db841192931a3a46a233127607a882c64a4eb1768288c9499446c2596b819293288d4092cac32526511b416cb1864a4ca20497515c0c9499440935ce8819293288944c2bb032526510259a6ac064a4c49751588c9498935ce8119293,0x1b6019b164252760cf312884a4c5728d4870c49ed447650e1293b84b60c1c252634b58a438624e874583470949812eb1d0e1293ba01688dc252760b9884386a4c4d70b1870949d106ac18e1a9328811db06b032526511607a682864a4ca2340f416c0c9499440d1cbac01929328811dd44b03252651118d2dc2064a4c476c1a88c949e81cba8119293d03d05a2325273062ea2464a4e31a5b808c949ca1d985119293c2bc2c163252625766a0464a4f58c5d608c949c635985119293,0xe83416c6192931a4bac0c325262cd44b1864a4e59ae7408c949891ea35119293126b9d02325262c785d4464a4c6764a0570949ec2b02bd21293d4476015c2527a5020af384a4c6963cc510949da2419ba21293c256057a42527ab82cd4384a4ee975c0870b498d2cd410e169317494521c2d274416e06385a4c0b3595870949e1609686e1293ba6b7061c2526349750c384a4c59a895870949dce016c0e1293b6019895c2527740c5a2384a4ed19e62910c498b66623a21293,0xd806765819293da0b5cb03252620b66b0364a4c497562c0c949d903a3581929311cd66a0325273016cae064a4f4744bac0c949d834cc4219a93d05b058432d2634b3580865a4c5d251610cb49d825b8421969399d02ca1c25272819d95884a4e601e905749498b66823a192931a579c14425276890672864a4c472cd5818949ed6076c0e1293b9c1ad81c2527ac0f5a2384a4eb830d28709498cf5d600e129302cd657032527301a5ae064a4f0b04b606c949ca2c985619293,0x128899d02c9432526511b4ae4a1e04a4ca225033965609499446b03a24159293288d449650f025265102d9a311d04a4ca206963ce0a09499445a2419b94129328811cd66ac02527b4ae4a18c4a4f5125943189498b668c46292931a58f38052527689066e0a4a4ec19c98314949eb23ba8819293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf81 : Safe 3 [3968,2144,2072,1104,1060,578,521,274] :=
  runRoot_sound 3 (pr := [0x800ab22c10000008800000440000022000001100000088000004c0002600010100000048000002400000120000009000000480000028000140000804000001200000090000004800000240000012000000a0000500002]) (cr := [0x112bb350232526d100696cae064a4f223094592b0c949e440135b2c0d9293a8897592e0c3252791036b60b1864a4ea2059709630c949e16096c0d9293b069a0a1b252636b60b0364a4f69459606c949c175828719293905d70623252636b60ac464a4f09459588c949d9a8021719a93b06d016233527a0b442c466a4c5970b188c949ec25b5c119293b85c03b23252705d4511c64a4e89a815c8c949ca2e14391929315eb00ae4252760c2c15c64a4f4a20b988c9498b2e12b119293,0x11ad903a1c25274096e22385a4f670082bb0949d830b056e1293d2882e61c25262cac4d4185a4ea23592bd440c949c445120ced819293a88105d3581b252791024d6b16064a4f22058e59a80c949eb257a8119293825c350e3252624d6b14464a4e6a1ed408c949dd06aec119293106bac0e3252700d6ba2464a4c4aeeb008c949d120d6c0d9293126b4581b25262c966a0364a4e0dab1058c949c1a89857192931758c4a2325262e15ea2464a4e89067688c949882e9a8719293,0x8d25a1d819293164d352032d2605d64ae064a4e0ba0b5c0c949d120d6c619293126b45703252735d0576064a4c592cd580c949c168d350598931a6b06a0b31262d9abc0464a4e6628b2870949e128b25619293a2694415b2527a896519864a4c6d2c12b0c9498b2e12c619293d5e82ca1c252734185c43a624eb120da864c498af416c0e129319ca2515c2527b3a00b9c84a4ec183b0570949e94382e621293165784ac425261d940b9c84a4e8d0594870b49d105b888e1693,0x311133160b2864a4ea23676494660949e44612b164ac1293888a268e882b2527111a88eca3304a4f2206d1d82560949d440b2bc258c1293c888e8b25198252723d6dc2064a4f0b1896c0c949d8339a0a192931b5760b032527b4ac596064a4e3c25b840c949ecec928631293a268e881d2527a88eca18c4a4c6d1d82314949c745928631293da4b4570325274682cb0865a4ec12dc0c0cb49e825a29819693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf82 : Safe 3 [3968,2144,2072,1104,1060,578,521,273] :=
  runRoot_sound 3 (pr := [0x208055516040000022000001100000088000004400000220000011000000980004c0002040000012000000900000048000002400000120000009000000500002800010a2a2c080000024000001200000090000004800000240000012000000a0000500002]) (cr := [0x1174b7400b2d27b4165b0165a4f4b2ea202cb49892dd440596939351ad80b2d27511a8d5c32885a4ea2251991ac10b49b440bb580c161693688975c661442d26d102eb8cc2885a4ea2251702ec10b49ca332351216939a8a45c242d2635d4ea0485a4e6158a6890b49ca33234161693b7618112c2d272e148d0585a4e8c311a5b0b498bb5820a61693975d30a0c2d262eba614185a4e517036070b49ea3572506169394663580c2d2728d4382985a4c5d5cc2830b49ca2e0ec061693,0x1da4a2bb012d2625b1dd0025a4f612b96c04b49d123b85809693da0b2bb012d27a595ea2025a4c496bd4404b49c9a8d5d809693a24770a212d27a595ea0425a4c496bd4084b49c9a8d5d109693288da0a65b032d26511a586ea2065a4ca20494dd440cb49e446d2514d819693c88174a6e8032d27a586ea0465a4c494dd408cb49ed2514d1196939b0a751232d27b414cb4465a4f0a0dd448cb49c029ba8919693174a6e0232d27741acb0165a4c49aea202cb49ed2516c059693,0x25114485dc2c05a4ca23682995d80b499446961af510169328812535ea202d2791130b18a6c05a4f2204ae537400b49e125635061693a242ee1442d27a586bd4085a4c494d7a810b49cc2c629a2169382b14ea242d27a015cd4185a4e0b4b98510b49ed0532ba21693c2835ea242d2700a6bd4485a4c4ae537010b49ed0532d819693d2c3751032d2624a6ea2065a4e616316c04b49895cb74009693b84d5cb012d274499e16025a4ee8358ec04b4989357a8809693,0x4a23612972d80b49d446805735809693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf83 : Safe 3 [3968,2144,2072,1104,1060,578,521,268] :=
  runRoot_sound 3 (pr := [0x21155161000000880000044000002200000110000008800000440000022000001300009800051151610000004800000240000012000000900000048000002400000144545a0000500002]) (cr := [0x1b60826a432d2760d609582ca4c5b24c450cb49e82c16c60b293b44cc086c2d27a882b12985a4f5128621b0b49da231a5221693944b803ac2d27709719588ca4c5b1cc4510b49e82c06c62b293c48164a431ac2d26511288f0c6885a4ca22582b18d10b49e44582b80cc2b29328816c8e62052d26d1120d852e88ca4c592903570b49cb0518d0e1693b05704c0d65262d926203a5a4e41b0ae831949ca23206ba1693b44621c252d27708f1984aca4c5b1cc4094b49c83605d163293,0x1288b740e010d2d27911a882c62525a4f22351288c434b49d445a23826a41693288174d4306c2d275116c1189a905a4f222c1ac065619499440b64731141693c88d05829b186527a894462525a4ed11c13504b49db04626a09693b06b0194365262d91cc40a5a4f4160a6c0d949ea20b18869693b44704c452d262e9a860ca5a4ed82313114b49d83580c62b293d6c7863433127a882c12965a4f5128821acb498ba6a01b19693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf84 : Safe 3 [3968,2144,2072,1104,1060,578,521,266] :=
  runRoot_sound 3 (pr := [0x1020000011000000880000044000002200000110000008800000440000022000001300009800048051116402888b444459000000480000024000001200000090000004800000240000012000000a0000500002]) (cr := [0x3911a09682ec0ca4f22058cd9ab021498b20d58a61693164146acc652770b26318aca4c5b0b98816349e825a0ba232938c8d26143a527ac840a2c6ca4c59061742d949eb2500895b293b859319436527ad808c686e24c58cd9a80e149eb2500570b2931641a8b0b2d27ac94011d2ca4ee164d1d059498d638c8c0ca93d04b43b0165262c666ac0b0a4f2205930a43959499444a26a1e82b293288b742061a56526d2170d2c330aca4da233b0618d0cc49e440b19b3501c293,0x25116e84401caca4ca23590814571949d480b20d58b09693c88164146ae16527111ac940223aca4f242e164c63a19499440b61731144693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf85 : Safe 3 [3968,2144,2072,1104,1060,578,521,262] :=
  runRoot_sound 3 (pr := [0x41000000880000044000002200000110000008800000440000022000001100000088000004c000260001]) (cr := [0x1288d6420315ca5275202c83522c2da4da23572810474949c440b28c34759293c88b847289582527110258f4c4306a4f22047aca2c60949e440b199356052931641a914c6d262ca30d1ba4a4ee11ca250c9498963d31019a9311eb28b032527191acc2870a4f59280c58c949eae502095929316518695b252770b1c12864a4f5b0318d0cc498b1993501d293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf86 : Safe 3 [3968,2144,2072,1104,1060,578,521,261] :=
  runRoot_sound 3 (pr := [0x420000011000000880000044000002200000110000008800000440000022000001100000088000004c000260001]) (cr := [0x6a205933235819499446b2101d163293c88164158d6165279102e9817458ca4ca225840a358d949e445c2c701943293888d6c0c8c6871279102c6659a80ca4c5933235119498b20ac6a63293961028d5c652770b1c060aca4f5b0323115c49cb4172602b293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf87 : Safe 3 [3968,2144,2072,1104,1060,578,521,259] :=
  runRoot_sound 3 (pr := [0x4400000220000011000000880000044000002200000110000008800000440000022000001100000088000004c000260001]) (cr := [0x1a88164cc8d5885275202c8352c531a4f2205905635661499444b08146adc293c88b8472832865265102d86398815a4f22047aca0d819499444646b26143293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf88 : Safe 3 [3968,2144,2072,1104,1060,578,321] :=
  runRoot_sound 3 (pr := [0x20010000800001140040002000200010000022800001140040002199a100002280002000100008000599a66680442382211c1100608803044018800024000111000088800044400022200011100008880004440002220001]) (cr := [0xd1a504d623893126ba96017127a822ca438e24c51a534b11c49ea01968663893144b48ccc7127a8225a198e24e51b4b4b05c49d12c18d60b893a0cb48cc4712626a752c08e24eb0650750e449dc0c628acc893ac5c44a199127403ab1a97224e807396962449d630a650cc893a04af52c1912770333b4b1224e8b9884ba2449d05d981ac4893a5e9752c0912758b889417224ee06878566449dc18a6505c893ac613034b912745cc4258b224e82ecc0d0e449b234b8560c893,0x8a24b48ccb893d44225a197127a8901b432e24f5046a4671c49ea2632d2c3893a34b013587127453a52330e24c49a9d4b01c49ca2831e06b893941a350e17127283447852e24c506ed4385c49d164c0962b893a219750c1712708d2e1582e24c51a4b4b05c49ca35205663893d442250cd7127a8901a19ae24f513194b15c49d16680ba0b893a29d48cc4712624d752c02e24f516034871c498a3486962b89394612d0c9712628929199ae24f5101b4331c49ea2696960b893,0xca0686d60b893b60c307617127a8b032687224eb16604d0e4498b0cbab00b893d58b08a1991262c063d433624f500c76b064498b84ccb14c8939408f5609b127708e83583224c4d29d5805c49db8410174b893160d652c171262e125a192e24c58319832ec49db00c1d30b893d44109ac3b12760d013587624f562c068664498b0636560b893160d4ca1971262c1660e92e24ed031ce885c49ea2310d60d8930e63756019127a8b203486e24c51a4a6961c49ca3032d0cb893,0xcb70633a0c893d5882ca4331262c19d94b0624f582872864c49eb0086d0cb893160cee0cc3127ac143843a624f512884d61c498a25d70659893b06b013587127608edc190624ed83031835c49dac0d88b19893d44a2634331276883622c6624ec15c04e15c49d636988a19893160ce6d4171262c18d94b0e24f5621168664498b04b8ba0b893b60c440e97127ab101b433224ed808073b1c49ea23109ac5893b84741358912729128b990e24c582337505c49ca05383b0b893,0xcac6065a0b893160363c2b3127ac0c53282e24c580d7a870c49ea23a2134389314192ea1b3127708e504d0e24eb10cba860c49c646970ac1893d58b20a433127a8121ae82e24f502c8eb20c49eb031650c98931607ae05c3127ac118b416624f511d04d62449dc2c989743893b0476e058312624676ac81624e560e130acc49dac6188b19893958b8422b312728b988686624ee1a584e15c49d62e988a19893]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf89 : Safe 3 [3968,2144,2072,1104,1060,578,304] :=
  runRoot_sound 3 (pr := [0x8000008a0000045100002280000008a000004500000228100002288000114199a100002283334ccd333410000090000480002000000450000002288000011400000008a0000004500000022855559aaaac155566aaab02acab15655840000130000980004066470332381980c0cc0606603]) (cr := [0xea2082b25a953173300b0b52a770860ac16a54c5c3481d2cc498b6615c059893c3036962352262e128ae16624ed18415c2cc49d06e0f0b19893b0dd858c3312741b83c256624c43761630cc49d06e0c5d19893a0dc20ae3312668d30b186624e0b460698dc498a6cc0d11b893a0dc18ba33127688703446e24c63468358cc49d06e184b19893a0dc059a3312741b80ae46624cd1b0b188cc498a2e6a885991314594670b31262eb050616e24c5d44a1c2cc498b34a33059893,0xeba02e915a913b84159a0b522770ae83016a44c5c0574c2d4898b70af405a913d4314894b522628c2b3296a44ee1056682d489dc2ba2105a913170cea80b3227280e8d296624ee058ba02d489ca05730a59893b40d1d80b3127a8d41a0b6a44f514505c2d489ea2616865a913d4114172b52278680da586a44c5c44a2b8cc49da0e105719893b463417035227a8a282cc6a44f504505d8d489e19836911a913b81a20d2b3127688702c47624f504415c2d4a9ea19120a5a953,0xd22b998a218931b116462b31263522c8e86624c686e1630cc49ea40b20759893d4816312b31277102c62c6624e91666250cc498d0bc2c0e989314ed4616331277102c6256624e9166620acc498b8572b8098931a57858c1312781163a23a624e037662c0cc49e075818b19893a0ea2316331262e00bb716a44c5d41a216d4898b882ed81a9131740ee20b522770668b086a44f5d017690d489da30ac981a913b8566830352262e00bb8d6a44c5c41760ad489dc1916115a913,0x3a501aa0c2e54f0a2e54325c898d06aa960b913184d552c17227a811d0542e54f502ca0b85c49ea059282cb893d40b250c9712628b9aa0c2e44f51ac94b05c49ea3592960b8931758282e171262ea250cc2e24e2205c45ceb10c49c440b08b98959893c8817115cae031271103435e1630624f22303458e88cc49c444075798b01893c88c0d760a1c312711031bab1438624f222915ccc4a0c498b08b98ae189317115cac431262d2e61606624e82eccc510c49e06bb05119893,0xd06e0f094b89310dd858c1712741b831742e24e837082b85c499a34c2c60b89380da1e14c712705a303598e24e0a6878531c498a6cc0d623893141b1e344712785a4415c2e24ed10e06b11c49e94514170b893c351202e97127853451198e24ee14480ba5c498a3590d60b893d45101ae17127a8a2031d2e24f4a2834465c49e94506870b893c2d05d0a1722705a30b192e24c536616305c498c2d32c60b893d45108ae1712629a3419c2e24ed10e16305c49e160aa82cb913,0x8b34c2b40b953173300aa172a770860ad02e54e5c28a0b85c498b3514170b893d461507097227281a20cd2e54f0a2c85e05c498b84a2b30b893b46105661712728c68a1c2e24c598d14385c498b28870acb893d6ea8398172262d3307282e24f0b0535c05c498b4e803b0b893ba80607617127683308e82e24f4a283418dc49ea45120acb8931ad18d05c712785344a232e24f0b4194465c498c2d3298c3893c45118d4c712741b841598e24e837078585c49d86ec2c60b893,0xdc20acd80b893a05788b2171272e02ba442e24c598574885c49cb8076884b893170cea8417227280e8d0d2e24e0a5e16205ca9ca05cc894b893b40d1d841712728c68a0b8e24f5060a8565c898b2887035b893d4622a0e17227ad00c81d2e24f0b0534b81c498b88945663893b41c20acc7127a82c54298e44f5baa05e11c89ea3115066391316998174471278660da508e44e8ac183585c49da21c0ba2389397064216172a7acc50ae02e54c5a74103a5c49ea1912054b953,0xd158d21629893b31b9d204712705a336688624ec02e6cd10c49cb4105ea2389397102ba2171262ca0c7852e24c5941c21adc49cb810ed10b89317405da6071262e6350622e44e8accc21a1c49eb40318363893b06159360712770acd0620e44f5058b0531c49ea282e0a6389317521d80c71262dc0b8688e24e8ace10d11c49cb702f1a23893b84159b01712770ae83102e44e5c18b4885c49eb30ae980b893d686240697127a882ba212e24e50c5c0ca5c49ea20ac894b893,
0x8d0bb81b038930e8d61858b1276666e7440624e0ba865982c49d2f4b356018931ae82c6297127a8a0c8c52e24e8075919a1c498b703233438930e8d64358312745cc485d0624e0ba86cd80c49d830ad9b01893a01d646457126358f03606624c3a3590d0cc49d173121a19893b0615b30531274bd66a407224c6b85918a5c49ea08b2314b893a01ba466871262d0748cd0e24c3a2e90d60c49d158d2174189382d19b36031276017366c0624c5a0e91915c49cd5dd48621893,0x8d88b1c6298931711631ab31262dc0c7191624e6a5dd4862449d17310c2c5893b33373a40912705d432cd1224ec185659a2449b234b30ac1893d4660c8c53127a8a0c6356624e80758e3a0c498b7031c741893]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf90 : Safe 3 [3968,2144,2072,1104,1060,578,296] :=
  runRoot_sound 3 (pr := [0x4400001200000980004c0002aab03333018ccc0666660310cc066866030d0cc068660310cc0668660306866033555582000009000004c00026000155580020004500100022999980c66660319980c0040008a002000453434239a1980d0cc06202000451a1a11cd0cc0686603080000240000130000980005556,0x1300009800040355568356568044000450d5556aaab22b11c02acab0156558d1588e2000009000004c00026000100d555a01ab2b4002acab0156558d1588e3455569aaaad5556456238800002400001300009800040ccc066666030019980c86603343301886603343301868660335555821980cd0cc064600045,0x80000440008a2200045110002283334240004506668480008a1000008800004800024000100014567880440004522000228aaab3555588c0008a2aaacd555623000228800002400001]) (cr := [0xeb20bac609693d609758c12d27ac12eb1825a4f41a5b3304b49cd689ac609693164a2ccc12d263596014b85a4c6b2c02b30b498d69805664693165829cc42d262634415995a4c5d0e34312349896e129621693b761097448d2634145ccc85a4ee805a2170b49dd00b44661693b060f086c2d277022d11991a4e8d4186b12349d135021761693a2614466c2d2770a0d11991a4c616995832349ed4532b064693b40c2564c8d2629c2d8c191a4ee02915c323498b8eb18064693,0x226a2c2c585a4c5835858b0b498d28b0b161693288ba012d80b2d26d1174025b0325a4f223582c7ac20b499446985d2c2c1693288d30ba58582d26d102ed6095905a4ca204ba896160b49b44097582c641693d60b1eb012d2625b04b9825a4c5dac12b04b49d82516660969312ea258432d2625d60b1825a4e0d2cc2b04b49dd0096c0c969312d8358c12d27a6174b1825a4f4c2e96304b49d1b5125609693134bac0c12d2625d44b1825a4e0d64c2b04b49882cbac0c9693,0xdd00b41664693ba016864c8d27a515ea4191a4c4b45cc8323498b30b4b064693166a2b20c8d2745d4664191a4ee828a2170b4988357ac221693ba01688cc2d2760c2d05c85a4f0d0594b10b49d1a5021761693b841442ec2d2620d5eb0185a4c5d06b1830b498975163061693b8414474c2d2740b44ce185a4f0a2580bb0b498c25731161693d7016066c2d27ae9062c585a4f518505cb0b49eb3500b961693d2e83162c2d263414585d85a4c511eb08b0b498d28163361693,0xd82898d0e1693a20c2972c2d2770a2580b85a4eca03d01b0b49dc04b60661693b061682e42d27a8b34a5885a4c4d8594b10b49dc04b01761693b8096c05c2d27a5ba0a4385a4f0b06b0870b4989b0b290e1693b8096035c2d2744ba0a4385a4c6b0582970b498d4ca056646931acb00acc2d262c34539891a4f4a0182b32b4989ad129621693b84149ac48d2780d4539c85a4f5c20159b2349eb0082b361693ba004566c8d262e9452c191a4ee10535832349e028a73864693,0xc12d1718196939b41753032d272882ea6065a4ee12896064b4989ac174609693a2612d8c12d27441a5b1825a4c6b2611d04b49897612c609693126b356012d2620b2eb0325a4f5825d6304b49eb20bac609693828b358c12d278482d99825a4c5905d6304b49ea05966609693ba0b0505c2d2620d63d4885a4ee820b4330b49e185a31721693a20d2d2c42d2625d84a5885a4c6b2514b10b49dda5a31621693106b3521c2d2604b2ea0b85a4e882cb8870b49dda898d0e1693,0x36c03116385a4ec18e12870b49d445c2512c059693a88106b1eb082d2791170825b0325a4f2228984b6160b49b44510696c2c1693c88166b04a582d2751025d84b0b05a4f2206b2516160b49dc2096c059693b2e984a432d2744c25b0865a4c59ac1290cb49897612c2196931ac9458432d276096614865a4c41ac7ac04b49d974c25609693a20d2d8432d262cd6095825a4c6b2516304b4989359a9019693106b358432d2604b2eb0165a4e0b05d4c0cb49d105966219693,0x898e82b161693b8412d60c2d2740968ce185a4f6828343b0b498825c6b161693da010876c2d27ac030acd85a4f418181db0b49e83086b161693c0638572c2d2604d61d4585a4c612c358b0b49ed2886b1616931a582e62c2d26268750c585a4c4370958b0b49886cc331616931663ab02c2d2770941a2385a4eeb00303b0b49d1a0c60761693b44184acc2d2745c70b1885a4ee805223b0b49dd00a45721693b05384ac42d277580182b85a4ed10612970b49d129c250e1693,0x8945c60ae169316e3a501c2d2770b01a2385a4eea20303b0b49ed45865621693b44184acc2d2760c29a1c85a4c5d0e94310b498a6616c621693b84148ae42d2625c6e8c085a4f6a2c32870b4981659a82e169317433501c2d2629985b0385a4c5d2834470b49d829c250e1693d04b41a1c2d27a616c35885a4f696886b10b49e825146661693b01168ce42d262632ea1885a4c4a6e12b10b49898e945621693a04a68ce42d27a616cac185a4f696895830b498b34d43061693,
0xc1353a8819693944171b032d2624b8dd0065a4f4c2d96304b49ed2d12c609693a20d2d8c12d2626334a18a5a4c586616314b49e830b25609693125d746012d27a0968b0325a4ee9b0b6304b49d174c2c609693830b658c12d2706b340e825a4e6d7096304b49dc28d23a09693126b746012d2774141b0385a4f4c2d36310b49d980c44761693b601a0acc2d27441a9b1885a4ee105303b0b49dc20a65621693a053a0ae42d27a6169b0385a4c096e94170b49d106a6c0e1693,0x37402835c85a4f5c2595830b49dc30b43861693ba014474c2d2774028ae185a4ec17095830b49c446825a0d819693688d30b61b182d27911b4b4436305a4e2234128b0664b49d4451743858c1693688a20d29b182d265102632e94305a4ca20586616c60b49944098e944ac1693688125c6e8c02d27b4b4436065a4f0960d602cb49d974235819693131974a032d262c330b6065a4c5c74a2c0cb49cb44385819693d30b61b032d278412eb0165a4e0b29c2c0cb49d10694d819693,0x8ba6943061693dad12560c2d2785da870185a4f6b04a58b0b49ed4494b161693d2802972c2d262e8210ed85a4ee10031db0b49dc2006b9616931611a0accad2625d4815991a4f4a0d02b32349e94504566469313198d0c4ad262e960a5885a4f418586b10b49d02518d721693106b7520c8d27a0a2d0c991a4f4d68a583234989ad14b064693d4616960c8d262eb7160191a4f5c2594b10b49dc30b41721693dac1652c42d276602d05c85a4e89a886b10b49dd00a0c761693,0xc17514c6216931aca21ac42d263594421d85a4f4c2db0870b49dd30b4c0e1693a2cc21a1c2d26351ad22385a4c6d74a4070b49d1a0b63061693c2896560c2d2705d458c185a4f6a05a1c30b49ea3681d061693ba88202ec2d27b5164a5885a4ee174b0b10b49d830b48721693a34a21ac42d2625b84a5885a4ee10506b90b49ed459290e1693a34a21a1c2d263593520385a4c4b7094870b498d651488e1693a34981a1c2d2770ba58c185a4f4168a1c30b49d1a512b061693,0xeb84b29621693946c202ec2d278512ca5885a4f516080bb0b49d17410ba2169316cc2c2c42d272ec2d2e085a4f4c2d96304b49ed2d12c609693da512d8c12d262cd34a1825a4c696516304b49dc20965609693126b746012d27ae82cac425a4f6b0595884b49e1adc231096939851687212d2766b8474425a4c4ba6ac084b49eb84b2b109693d851687212d2786b30ac425a4c6b6095884b49cbb0b5c109693d30b6c2c42d2634d4085d85a4e8d05b0b10b49dd30b4c621693,0xcc28b298196939469703032d27a616cb0865a4f612d9610cb49e144965219693825d453032d2704d7522065a4e6b30b4c0cb498ba5971019693d84b658c12d2784a2cb1825a4f082d96304b49d134a2560969312e9ac0c12d27b5905b1825a4c6b34d5804b49eba0b29621693d84b6c2c42d272e14405d85a4e6b8586b10b4989751487216939a8a01ae42d2766b842e885a4f612db0870b49cd70b0d0e1693105d6911c2d2744da114385a4ee97086870b4989ae8680e1693,0x234b60ac185a4c6d46a1c30b49da0c0f0865693b441818ccad2765043c2991a4e8b8e06b123498ba5225621693ba01482e4ad2760a7031895a4f4a0d7a832349e828d43264693b2e23560c8d262e370ac191a4ee06e15832349b446985b2c2c1693c88da5a258582d26d11b096cb0b05a4f223094596160b49b4461449652c1693c88a269443582d27911b4b4494b05a4f222e104b0d60b49ed2d12c219693c251658432d2705d60a6065a4c69659880cb49ed2d125219693,0xe1611ac621693831ba50c42d277006581d85a4e8c6dc2310b49e969d050e1693c2c23581c2d2706374a0385a4ee00cb0570b49d18db840e1693d2d3a062c2d27a514bd0585a4f4a29784b0b49ea253a31616931711a076c2d27419740c585a4c412d2f510b49e8203a8761693d2c14bd442d2620b4ea1c85a4e098dd4310b498d2d305621693c043750e42d2620969d4385a4f4b053a870b49d1a1d43161693b05066a1c2d2760330ac585a4c412d7a830b49e820d43a61693,
0x8b0d1a8721693106b0ea1c2d2785129d4385a4e8d0ea18b0b49d8283350e1693a2118572c2d2745930ac185a4f0a257a830b49c174d4306169317494560c2d2634a350e185a4c41ac7ac04b498ba41ac609693820d5eb012d2625d28b1825a4c6b2516304b49ca2cb846096931748356212d27041abd4425a4c4ba515884b49ca2cb831096931468e6a212d2630b5dc2425a4f5d2881d84b49ca057ac109693b2805e82c2d27a5a7415885a4eca317a510b49d8310f0b21693,0xe10585ea216931a5948ac42d2625c46a1c85a4e506cb8310b49ea268750e1693c20b0ea1c2d2744d08d4385a4ee808d58b0b49dc21b83161693d44d1eb012d274593095825a4f082c7ac04b498d2ca2c60969382e9ac0c12d262e928b1825a4e6165c2304b498a342e6a2169397005cc2c2d274587095885a4e5141730b0b49dc04360761693a31b350c42d272806bd6085a4c41ac2f510b4988343a8761693a2c870ac42d27851297a885a4e0b8cd4310b498d64345621693,0x3b10350e585a4f11ae118b0b49d44083585eb01693a88174846b182d27511a89a17ac05a4ea228b21c2560b49d44610585eb01693c881a5948b182d2751105c66b0305a4f2206b21a2c60b49e444a0d9708c1693174846b032d274590e12865a4c696522c0cb49c1719ac0196931ac868b032d2728365c2065a4c41ac3ac0cb49ea26875819693c20b0eb032d2704d48d6065a4e0b8eb0310b49ca20375819693941ba88c42d262e908d5885a4f51342f510b49c1283a87a1693,0xeb0d1350e1693c21166a1c2d27443350c585a4c4a6c1a870b49d8089750e1693a4698562c2d2784223c2d85a4f0a4615cb0b49e1088f5161693c21118d6c2d27b10340ed85a4f11a6158b0b49d80e0f0961693129a34ac42d2760383c2c85a4ee86dd0310b49c18d0f5821693b01c189ac2d276038511d85a4e91ae12b10b49894d1a50e1693ba1b7401c2d2634370b0385a4ec070a2570b49d235c250e1693c2915e12c2d27842308ed85a4f086e118b0b49e108ac4d61693,0xd235d05621693161a3581c2d2625370b0385a4e8330b0570b49d235d050e1693d29ba062c2d27a5343d0585a4f0c70b18b0b49d188cf0961693a46ba062c2d2765c1e94185a4e0b43d6030b49e145746861693d2dc2074c2d27ac163d6025a4c5960d6304b4989b4a2c6096938359ac0c12d2635b03d6025a4c4bac16304b49c1acb84609693d61a23d442d27a0226a1d85a4f08458f510b49e808ba8721693831b350c42d26253607a885a4c5334a2b10b4983a51a8721693,0xc2359850e1693c2095eb012d2744d3095825a4c4ba516304b49c16cd60609693164c1eb012d2626d60b1825a4f58458f510b49e80c1a8761693a21d30ac42d2705366a1885a4c4c650f510b49886eb05621693066a350e42d27ac22cd4385a4e8c66a18b0b49898ca350e1693b011a6a1c2d274e130ac585a4e89a615830b49c16cd4306169312cc1ea0c2d2626d60ac185a4ec0707a0b0b498b0d1ac621693b29c1e9442d2705343d6085a4ecc70706b0b49d066160761693,0xc14d835819693829bac0c42d262e360d6065a4e50469ac0cb49c235b84621693161b06ac42d27842257a885a4f0a45d4390b49894e945621693129a350e42d262e3607a885a4e11acb8310b49e1089750e1693a21946a1c2d2760230ae585a4c5c6c1a870b49d226b83161693971a1cd442d272834398585a4e6a6cd4310b49d10e160761693a21b350c42d272e343d4485a4f4045d6310b49c2359856216939a9b3501c2d274438582b85a4e886e94070b49e808bac0e1693,0x370c2835c31a4e882e06b86349dc250688cc693d7094cac18d274683181d31a4ed10612b26349d171c2c60c693ba01488e98d277402915c31a4ec14e12b06349e446b08b1eb01693688161b06b182d27911842257ac05a4da228874c2560b49b44094e9458c1693688829b358182d279102e3607ac05a4da20437582c60b49b4442359708c1693161b06b032d27443a612865a4c4a74a2c0cb49c14d9ac01969310dd60b032d2708d65c2065a4f58459ac0cb49e108975819693,
0xd825a3160c693b84a0d0638d2774205a2331a4e8d0630176349d1a1a288cc693ba006d1198d274694186b11a4eec01a0d72349dd00a41ae4693ba102d10b8d276883032971a4e8d0d1442e349d129c0ca1c693c25c0c3438d276c03106c71a4ec18e0650e349dd052288cc69312e2358c18d27b582995831a4ec17034386349d12ea2660c693835a0d8c18d274686811d31a4e91ad13306349dc20b418cc693144d652c18d274694511931a4ec183c29863498d2e16320c693,0xdd0084566c69316698d0c18d262e960a5831a4ee104a6b06349e02514e70c693d04b452198d2774d85a5831a4f4b057a906349e82d12864c693b35d702c18d2704d6e05831a4eed30a6b063498ba582960c693a04b702e18d27a0a25a4331a4c416e94b06349e828b2864c693c20b1ea418d2766d6e0c831a4f092dc1906349896e10d60c6931369456418d2770944a0b31a4c412d7a906349dc2096864c693c351462e18d2744c25a5831a4c49b0b4b063498d2d82960c693,0xea2c1282e16931468e6a442d27b5834a5885a4e514680bb0b49d160d0ba2169316c1ac2c42d272815ea6085a4ee804b602cb49dd0096c0c9693d60b1eb082d27a6174b0b05a4f4c2e96160b498bb582564169312ea258582d2625d60b1905a4c4d2d2052e3498d4cb00acc6931aca601598d262c360a7311a4f4a0d10566349e945060acc693da5b053988d262632e34311a4c5d2c06962349898e941ac4693c04a4539c8d27ae104159b1a4f580182b36349dd3010566c693,0x89719ab021693d4580ca1c2d27ae12995885a4e0b4e15c10b498bac220761693a2e328cc42d2635b0195885a4e503535c10b49dc2512c059693106b1eb082d2770825b0325a4e8984b6160b49d10696c2c1693166b04a582d2625d84b0b05a4c6b2516160b49eb01975819693d2cb853032d27441a5b0865a4c6b2e14c0cb49c808bb5819693126b352032d2704a45d4385a4c5d20d4b10b49eb0c175621693820d5ea442d2625d28a5885a4c5860bab10b49ca2cb81621693,0xcd6c18d81969382c236b032d262697434065a4c5930b4c0cb498bb4a29819693d04b41b032d27a616c36305a4f696886c60b49e825160cc9693a2e870b182d27441a536305a4c4c65d2860b498b0cc2d8c1693131d289582d2624b8dd1805a4f4a0cbac0cb49e960a75819693d05d0eb032d2705c740e885a4e6d053ac0cb49cc20a758196939703847442d27a884594385a4f5d0532b10b49c14dc2c621693dac14cac42d2744c6615885a4e518534390b49cc28a6c621693,0xc8353b5819693a34a46b032d273114695885a4e6d01bac0cb49dc0dd05621693d04b458432d2774d85b0b05a4f51347ac20b49e82d12c0c9693830b653182d2634b28b0b05a4e6d7094c60b498ba58252c1693d6112eb032d270597036065a4e0c2d94c0cb498a66a35819693a34ba91032d2730835a6065a4c49adc600cb49e82896c219693105ba58582d27a0a2cb0325a4f08257ac20b49c186b298c169312e9458c82d262c985a6305a4c4da512b20b49eb21175819693,0xcd48a2414b693dac860a706d278586c1052da4f0b25829c1b49c146364a43693c259818686d2706a668450da4ed104c61a1b4989353352036939a91441598d273514882b31a4e0c0e90566b49d1a4060acd693828c6ca588d274696086b05a4c5d2c12960b49e830b21ac1693b84a0cb032d2625d08d6305a4f612d86c60b49e128b0d8c1693d84a2c1992d274418cb6305a4e8d2c06560b4989ac3ac0c1693174941b182d2624d4cd5805a4f4a44bac0cb49c160375819693,0xcd4522414b693941a20a746d27859611052da4e5128829c5b49d1a580c3436931319743406d262e9603290da4c4c74a21a1b49c235930343693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf91 : Safe 3 [3968,2144,2072,1104,1060,578,290] :=
  runRoot_sound 3 (pr := [0x980004c0002002aaad01565682200022880008a6aaab555580155566000451000004800002400001300009800040d595a015556802000229a2b2acd1595646000453000228800002400001200000980004c00020000aaab45555a1000114d555600aaab2aaacc0008a20000090000048000026000130000aaac200045,0x2000110002288800114440008a100022812000229000114200001100000880000480002400010d595a06acad02200022880008aaaab355558d55568ac471000004800002400001]) (cr := [0xd820d6b109693164c2d6212d2626948ac4a5a4f6129b6310b49e97036c621693d00b4d81c2d27a016ccc185a4e883535890b498d28a6b121693c28d4d6242d262e36ccc085a4f612db1830b49ed60b63061693a20d6b10c2d2604b7562185a4f0a2eac430b49ec2532d621693128c6cac42d27a016534385a4ec034b9830b49d8053731216931ad9017442d262eb210e885a4c5d4cb9810b49ec2596b061693128d6560c2d260592e62985a4c4b708e830b498b6681d061693,0xcc2c16b8096931a4b457012d2736b05ae025a4c4b2cb9804b49ec2532d819693d00b3580b2d274486e16065a4c692d06c0cb4989653740196931a4b4580b2d262596e80165a4ee13596304b49e830b2c0c9693d64da87012d27a6968ae025a4e51a0b5c04b4989a5a2b80969313592e6012d27ac9b510325a4f4d2d16064b4989a5a2c0c96931759740192d27b0965b1825a4c4a3596304b49eb26d43809693b041ad7012d2730a29ae085a4c4d2915c14b49c9add43109693,0x3a8905cc885a4c6a60b59123498b6682b221693288d84a65b182d265102518d96305a4f223402ca6c0cb49d445806966609693a88d64c750e02d279116098535c05a4f220692d06b80b49e4409a5a45701693c88135325cc02d278494534385a4e8930a3330b49eb263a8621693b04c29ac42d263496835885a4c4d2d22b10b49d901b46621693128c6cb032d27281aeb0165a4f5931d440cb49d82614d819693134b48b032d262ea65d0065a4c6a2c96304b49e160b2c0c9693,0x8966a2b809693da51656212d27461ad62425a4c4b708e884b49c146b58909693d859656212d276e9a074425a4eeb308e884b49ca06b5890969316cc23a212d260496eb1825a4c582cd6304b49eb20bab809693d2ca357012d272882dce025a4c5905d5c04b4989651ab809693160b358192d27a5946b0325a4e6105d6064b4989651ac0c9693024b758192d27ac82eb0325a4c49a8d6064b498b20bac0c96931add00acc8d2635a6015991a4ee104a2b30b49dc2c203a64693,0xcd6c9a8219693d4412ca432d27a8d44b0865a4c5b341290cb49e970b61621693935030acc2d27b4b44ac885a4edc3005d90b49cd4502b321693d0516c6442d272d180acc85a4f612cb610cb49816696c059693dac82d8432d2720b45d0865a4c4d651610cb49ea2096521969302e96c2c42d2746b0415985a4f616815990b49ea20b2b2216931aca256442d2728a460ec85a4c5b3095910b49ec2596c609693128d658c12d2726b750e025a4ecd3515c04b498b2616b809693,0x205b8eac485a4ec026a6b10b49dba380ea2169302cd3560c2d2625ac89a885a4c5865d5810b4981a19750e1693b0094ea1c2d276e901d4385a4ee120ce8b0b4989691350e1693288d84b2d8582d26510251acb0b05a4e222e820b0564b49e446d6416c641693c88d4412cac82d27911a0d4495905a4f2235104b2b20b49d440b66825641693dac82d8c12d274496899825a4f414596304b49e835125609693d051658c12d27a6a2cb1825a4c4a359610cb498d4496c059693,0xc805a75819693834d4eb032d27350260e985a4e51283ac0cb498b21175819693834d4ea232d2634806acca5a4e51283a88cb498b21175119693024acdd442d260498eac585a4c0935d5830b498b2b226a21693129b356042d2768cc4d4185a4c6d66ac030b4981253750e1693a34983a2c2d262ca44d4385a4c092bbac04b49eb25d43809693d6462eb012d2636b28ae025a4c5918bac04b498b259ab009693d64ba88192d2636b28b0325a4c592cd4064b4981a172ea21693,0x1888024d758c12d279113096835c05a4f220591917580b49e4409a5335601693d64a750c42d27068f53a885a4e4035d4330b49cc25a0d621693164645d442d2705346a1c85a4f5929d440cb49d804d4d819693024d7580b2d273096836065a4c4d299a80cb49dc04b2c609693d64746b012d27a0968ae025a4e4198bac04b4989a59ab009693d44aceb042d2746d29b1885a4f5019ba890b49ea06d630616931a0b4d6242d27280cdd4485a4c586e95810b498125375819693,
0x11359ab00c2d262c14cd4385a4e890e0e8b0b49e8283350e1693b2e066a1c2d262c15cd6025a4f592ea1c04b49e963a358096931b59457012d26258e8d6025a4c592cd5804b49eb25d440c96931b59458192d262c966a0325a4c4a2337510b4989843ab161693b3680dac42d27a014eac485a4c5b1983510b498b0cbab02169312886ea1c2d276010dd4385a4ec00dcc4b0b498b618350e1693888024acdd602d27511ac94ea1c05a4e222c026a6c60b49d4841a3d4eb01693,0xd9b406d819693c24a70b032d2624d6916065a4c58659a80cb49d9b416c609693c24b857012d27a08c5d6025a4c4d2d15c04b49cb33175809693134b356012d262c14cd6065a4e50299ac0cb49c169833a21693d0406eb032d2625948d6065a4c4b0d1ac0cb49e121c2b129693d0406ea232d2625948d4465a4c4b0d1a88cb498b05666a21693170a756242d274494e0e885a4f415833510b49d973066a21693129b356042d274497074185a4f41589a830b49d973135061693,0x3b0860159b1a4ee104a2b26349dc24203a6c693d4482e6418d2625d05ac831a4c5b3415906349d440b05666b01693a88d64a750e02d2711166d01b6305a4ea230929c2b80b49e44682306eb01693c88126b48ae02d27910258cd1ac05a4f22058659ab00b49eb253a8621693c24a70ac42d27a08c1ba885a4c49ad22b10b498963346a216939a9bb50c42d262c159d6085a4e502b3ac10b49e143375121693806b4d6242d27050cdd4485a4c4a6eb1810b49eb253a8819693,0x8daca2b30169316462ea602d26258e8d4c05a4c4d70945663498971128acc6931ac30514b8d27a8c40b9991a4ee10194566349dc2c84074c693d44305cc88d2635320b5911a4c5b0e82b223498a60a2e6646931a8b252c18d278582ca4331a4ee02594b06349dba3831a0c6931ad9017418d27769442e831a4e812dc5886349dc26b2960c693d061652198d2766d05ac831a4f402d95826349d805b9910c693b06a217418d262eb202e831a4e812dcc88634989b4c0566c693,0xeb263a8701693b04c29ae02d263496835c05a4c4d2d22b80b4989a992e601693da506cac42d2784a2994385a4f0a3539890b49d835063a21693828d4d6242d272d0708e885a4f6161b2b10b49e160a6c0e1693b743a07442d27709418e885a4e602d35890b49dda5063a216931653a3a042d27a8961d6065a4c582c3ac0cb49c1a9c2b821693b0414eb032d276080dd6065a4ec8353ac0cb498125775841693160ae6b082d262616cd6025a4f5918ba980b49e963a35301693,0xe805b2c609693d34b452e02d2626968acc05a4e51a0b4b80b4989a5a297016939403a6b032d27ac9b522065a4f4d2d14c0cb498d4ca35819693134b453032d262eb2e30065a4e0d70b0566349cd41160acc693ba082c1592d2785b0881d31a4f5104b2b20b49e8351256416931a982cac88d262d9a095905a4e5d30bac05b49ec2d163c0c69394112eb016d2730305d602da4e60459ac05b49894ca3580b693d84a65b182d262518d96305a4f402ca6c0cb49d806966609693,0xe129b05c43693d442259486d27a0c689290da4c5b0e82521b49ca44b05c436931a8b258582d278582cb0865a4ee02596160b49eb23a3530169398582d2e02d27a0968a5c05a4c692d14b80b49cdac1697016939adc048296d27350441718da4ed831120a5b49e16c84414b69382d320b886d2760c689290da4c6a6416521b49e845905c43693940ba6b016d27ac9a8d602da4ee1a51ac05b498d25a2980b69312cb718016d27709acb0b05a4f41859610cb49d9b416c641693,0x1b84328b032d276e86681d05a4f6b0c16c60b49d121b44cc1693d0522cb182d27a0c6892b05a4c686d12c60b49e9a91658c1693b0cd661582d2705c60b052da4f598c82e21b49dd0422c14b693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf92 : Safe 3 [3968,2144,2072,1104,1060,578,289] :=
  runRoot_sound 3 (pr := [0x440008a200001100000880000440000240001200008356568d1595a110001144000452000229000004800002400001200000980004c0002002aaad02200022880008a400045200000900000480000240000130000980004005555a356568100011480008a40000120000090000048000026000130000840008a200045,0x4002200045110002288800114200045]) (cr := [0xe1608ed22169302ecee0642d276c118d4885a4c6d2bb8110b49ea240ed221693d84b653032d26059a5b0165a4f0b04b610cb49c82d1ac2196931359350432d27a8905b0865a4c4bb40650cb49ec25b1d8096931a0b63b012d27ac95e16025a4f4b2bd4404b498933ba8809693b04c1db012d276403576025a4c682d96064b49e965d440c9693984b858192d26349a8b0325a4ecd30b6064b49ec25b2c0c9693d64b858192d2624d7510325a4ec130b6064b4989a6a2c0c9693,0x391185823b6105a4e222416b1ac20b49d445b04634a41693a881ac8e6a082d27911a8903b6105a4f2234a04aec20b49e1608ed809693d2d8f51012d276c118d2825a4c6963d2804b49ea240ed809693d2812bb012d263416c74885a4e4c28ae830b49c82d635221693b308ee0742d273615dc0c85a4f4a04ae910b498d05b29819693834a2d80b2d2746825b0865a4ed820d290cb49ea249852196931749858432d27a5025b0865a4f612d8e910b49c1a515d061693,0x11ad8ee2042d27b096ca6065a4e8d34b610cb49816696c059693905a353032d2624d71a2065a4ec130a6c0cb49cb36169819693928c2d0632d2720b46a4465a4c49ae3408cb49d82614d119693966c2d2232d27b095d96025a4f692d0ec04b49eb23b858096931267751012d27608f0b6025a4c499ea2c04b49896c7ac009693da4b458192d2635d3510325a4e616516064b49cb8416c0c969312d9ac0192d26511b096c74c05a4ca20682d8e980b49c4441a515d809693,0x1688b047853602d27911a696874c05a4f2206b63ba100b49ed25a1d221693928c2ba0c2d2720ae8d4885a4e511db8110b49d823c29a21693d34b43a442d2735a1dc0c85a4f0b2e8ec04b49eb23ba88096939447751012d27a696876025a4c6b63ba004b49ed25a29819693a369658432d2606965b0165a4f412dc0c0cb49cc2ca0d819693d34b453032d2635b2e84065a4f612bb2910b49e165d1d22169302cd2ba0c2d2606cedc4485a4c581db8890b49ca2bc21a21693,0x1d04b453032d272e10536065a4c4b65c600cb498d05b29819693d00b2d3032d27359a8a6065a4e5828c6c0cb498965d48819693906c2d3032d276698536065a4c682bb2c04b49ed25a1d809693d2c7751012d2635d1ea2025a4c4d1dc2c04b49d933c2d80969312d8f58012d27b4968b0325a4c6ba6a2064b49cc2ca2c0c969397082d8192d2625b3580325a4da23612bb2980b49e446d25a1d301693a88c2cba3b082d27910059a576025a4da22415d1a980b49b444a23b70301693,0x16889607463602d26d10268edc4405a4f223412d0e980b49b445933c29b01693c8812d8ee3002d27b496874885a4f0928ae910b49cb03a31a2169313476e2042d27a096874885a4ec99e14d10b49c1687711216931a0aeca442d27a015cb4885a4c415cb88b0b49c183b7112169396e7843442d2625b1dc4085a4f402b96c04b49e12515d809693d04770b012d26258eea2025a4f412d0ec04b49896c774009693da4b453032d27a5d44a6065a4f0928b4c0cb4989a5b88819693,0x197402b06c2d276e82062525a4f512c60434b49ca25634a41693d2c3b52206d262594ea440da4e41b0a6981b49cb00c6d303693c2c135b016d27a5b36a202da4e5c2c1a505b498d0cba500b693171b06b016d26253a51602da4f612bb0d80b498d05363b01693da4b417602d27a016cd6025a4f591d38580b49e963a75101693125ccea202d2720ba866c05a4e5830acd80b49896c6758016936881a0aeca602d27911b496874c05a4da23402b96980b49e44612515d301693,0xe801b35819693900d6b3602d278494566c05a4e402d7ac04b49e9662f5101693121d5ea202d27a096866c05a4c436677400b49cc01b65819693da4b48b032d27a598ea2065a4c6a65d440cb498d25a4581969310e96e8032d272e98502c2da4f590034585b49ea20d18869693b44d031292d27688e0d0d05a4c486eb8881b49e825a0d303693960c0da606d2624c6cd480da4e6b30d6c05b49eb26ba880b693b869751016d26269691602da4c590dba005b49dba0118329693,
0x37487076c05a4f0b0c1ac0cb49e16111db01693d2d31ea202d276c0631a505a4c498bba500b49ea2181db0169312e3631602d276111dc2c05a4c4c2ba6580b49e160875819693c2cba17602d27ac8e9d4405a4ec119b8580b49ca23375101693d34b417602d262c85dba005a4f5908a04a5b49eb20a40b0b693974c0110d6d276e8042252da4f4b31d4881b49890eba9103693d04b43a602d276414630d0da4c498b9a902b4981a574cb01693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf93 : Safe 3 [3968,2144,2072,1104,1060,578,268] :=
  runRoot_sound 3 (pr := [0x4000004500000228800011408000044000022000011000008800004400002200001100000900004800020000004500000022aaaacaaab10000048000024000012000009000004800002400001200000980004c0002]) (cr := [0x328943d08aca4f5105c0e95949db0098632b293b84b8c2c58d279896c23070a4f3805d610e149d240ae4380d2b293288b448c6318a5265112c1a860d70a4ca22d82618c62949e44582b80c385693288b04775218852651120b8574b10a4ca2049b5629621498ae4380d6329394478634385272c158c6870a4ec15c06606b498b6473101d293905c2ba438527a89481358ca4ed120c630e9498b2e80171d293b8478c384ad276097521870a4ec130acd0e149cd00d6961c293,0x751288c474949ca2662e8c1293d6016312b25272c170ba304a4ec1ac061a1b49d823ba90c4293d0462e9582527ac023b2b04a4edd0380435949ea20b1894b293d44a2310d6527688e09a90ca4c5d350c1b1949db04626a43293b06b019582d262d91cc450ca4f4118ba521949dba010332b293d44128b196527a89600e1aca4f512c00c75949eb00945663293b84b8c3588d27a0b447290ca4f5804b2b21949ca26a0386b293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf94 : Safe 3 [3968,2144,2072,1104,1060,578,266] :=
  runRoot_sound 3 (pr := [0x10240004508000044000022000011000008800004400002200001100000880000480002400011555620000090000048000024000012000009000004800002400001200000980004c0002]) (cr := [0x309128873034aca4e222513318ca1949b446a25d0032b293c88966143063a526d2170d2c30e15a4da223135d4881949e440d2b8458c1a9328896e0e0ce8312728998c60aca4e59850c172949dc34b0c2356938c4d75204652634ae116066a4eb80d9850cc49eae1005d2b293b5cc003a565272cc2806374a4ee1a590e06b49d626d08a0b893ba0a0b94331272dc20ce86624e510e606b1949ca26631a23293d44ba006c652770d2c33035a4f3b0618d11949cb70706a19893,0xc626ba90c4293906b83a58852634ae11610ea4e323598560c49eb25018ae1293944746b182527ac940623a4a4f59440c4ac949dc2c98c3436938c4d75220652634ae116306a4c48ce9ab00d49eb20043b0d693d64a00acc6527ac80515c2ca4c5d30a0bb1949cb30a0531b293b859342e82d2720d70a5c0ca4f4828b4b80b49dba60c086b293d64a0314c65262c83562c2ca4c590317195949eb2501886b293b859318e82d262d85cc450e24e41ae0e9819498b19b35601893,0xeb2006874c6931641ab1598527288f0ba10ca4e59850c52e149dc2c98c2c5693]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf95 : Safe 3 [3968,2144,2072,1104,1060,578,265] :=
  runRoot_sound 3 (pr := [0x1040008a2000011000008800004400002200001100000880000440000220000110000090000480002200045]) (cr := [0x1164cc8d5885262c8352c531a4c590563566149cb08146adc293b8472832865262d86398815a4c47aca0d81949c646b26143293164cc8d606527ac8407458ca4c5905635859498ba605d163293961028d63652770b1c0650ca4f5b03231a1c498b19966a03293]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf96 : Safe 3 [3968,2144,2072,1104,1060,578,259] :=
  runRoot_sound 3 (pr := [0x88000044000022000011000008800004400002200001100000880000440000220000110000088000048000240001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf97 : Safe 3 [3968,2144,2072,1104,1060,522] :=
  runRoot_sound 3 (pr := [0x8800044000220001100008800044000220000011000000980004c00026000130000980004c00026000130000980004c000260001300008004008a180004c00026000130000980004c00026000130000980004c00026000130000a2224400012000090000480002400012000090000480002400012000090000480002,0x1200009000048000240001200009000048000240001200009000048000240001044008a2000012000090000480002400012000090000480002400012000090000480002400010004000220000900004800024000120000900004800024000120000900004800024000111000084000220001100008800044000220001,0x88000044000022000012000090000480002400012000090000480002400012000090000480002400010400002200001]) (cr := [0xa24580bb84503a5350812c7310b066a6f1198966b080994d6204d9d8a101d29e440d2b508b033535888f4c2a06870a6891a006d8d50e14d622c0356a112b29aa45986b634438534c81ac7190b086a6f119d82614a1194f123400d95d09c29ac459b5710343853588134d5aa4070a7a50e85047a94c6b1c6421a1a9e760985214653b36ae204570a71e9854087614f400db150dc29d986b6221b853d6c03154366279d820a50d194f400d9684dc2989a6aa901b853,0x8963988583353d4432d8404da623d6c5280c94c695a845819a9c666150d43853b1897040d8ca72016e0ab3194e41adc1522329eb6018a645713984bac21845a720d5614b1194f482a16962169cb66081705653928d706818ca7660e85018e94c6b1c642234a9dc219752c28d3906ab07488ca7a095d5411194e3330a8681d29e801b62b03653b00b665816ca7a012d0a98d94f5b00c51a1b89dc219a96858d3b00966c0a6ca720d5614c0d94c59354cd01c29ac46943a14223a53,0x6c62d0a611929c833b84543253]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf98 : Safe 3 [3968,2144,2072,1104,1060,515] :=
  runRoot_sound 3 (pr := [0x8800044000220001100008800044000220001100008800044000220001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf99 : Safe 3 [3968,2144,2072,1104,1030,517] :=
  runRoot_sound 3 (pr := [0x90000480002400012000090000480002400012000090000480002400012000090000480002400010800044000220001100008800044000220001100008800044000220001100008800044000220001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf100 : Safe 3 [3968,2144,2072,1104,584,292] :=
  runRoot_sound 3 (pr := [0x2015580aac0155844000222000111000088800044400021000088000440002200010000080400004028a89016680b3402cd22225111288894444a22244000120000900004800020001008454481151202cd01669111288894444915124466a2a2488894444a222511128889100004800024000120000900005112,0x10000402000201]) (cr := [0xd184aeb08c2a3a0357606b854768c2b40c70a8dd0356b182151d174618a542a3a3095b05585479d804a8174a8c515dd1421951d160d5a10b2a316c585c6065478522b4ac0cc8ed194119a11718ca84f42c53231a954495845c634b5aa0c0ca8e042ea298d171c142b3505a2e3c1516528385c78216c87068b8f097554c0d171d12ea0b41c2a3cec02aa0b854628aee4e110a8e8b06698a6151e148693b05323b431728588547ac02b4ce10a8c6543d61611918d4a114ac52e3,0x8c2ad01b132e3a06aa406a65c746aab0604cc8f3a04aac0c951862dd158c12a3828d5aae025477602c50564a8ed0338a3a0951d12e0d3b012a3a10d628e825c62d58451d04b8e0a356ab10951da067146292a3832b7068425c744b834e884a8c5ab08a3149718b935a8621323b903a009d85c742184b5170b8e843476a06171d14689d21c2a3a10a34aca85c76863588b10a8ea1ac0a962171d0868eaa442e3b81c840ea85c740b354c850b8ebc10b602e151dd8216c05c2a3,0x8ca84f5843323835cd5060654628aee4e110a8e8b06a9885951e148ad3b02323bac02a0cc65476863550b10a8dd806ab1819518ca8ad43842e316e50386865479d804aa864a8c5b131ab80951d158d628c12a3d6c01e41c2547a86a0b3304a8f5805793809518ca84f58c132316bb84710254744b9a81d04a8e042ea1531971c02eb2b08b2a3c1516585065c74216c10e4cb8ee044b6341951842eb01ca32e3c10b6287065c784b6674a0ca8e812ad4189971d43096c40b2e3,0xbb00d5ac418a30ee584b082d4706b9aa0b0628ebd54581a0b91d1ac6a07412a3d42b058d025c74352a63504c8eba11186863518b4a825cc32a396840e1997147452b09ab0ca8f5045d1461951da40ae2cc62a3c2640da5871478570aa3109c8e8b06ad3061518762a25c432a3c2915a4e88647686358a10ca8ed1940a521971bb00d5ac442a31a954452865c706b9aa0b10a8c515dd13809518b626357012a3bac02b41c2547686358a304a8ed1940a560971bb00d5ad012a3,0x10c537456065462d898d4c0ca8f5b0079031951da08ce29432a3b464c38684647ac02bc8c0ca8c65427ac21991e1726a8303323af5516068664746b1280d0cb8f66acaa1019b1e194aa83032e31ac5480e971473508522b2e28f5043b9462151ca0ac357032a3b481ab5988547690b0d5c0ca8f0ad519420b91d160d5a6098a30ec544b882d470522bc9d0628ed0c6b1420b51da1ac14a41723]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf101 : Safe 3 [3968,2144,2072,1104,584,262] :=
  runRoot_sound 3 (pr := [0x84000220001100008800044000220001100008800044000220001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf102 : Safe 3 [3968,2144,2072,1104,580,530] :=
  runRoot_sound 3 (pr := [0x514ce1000233a299c0d19a8a6700000119c12010019100288014400a2005100230019919cc00268670000023380000119c000008ceac6700000119d58ce02ef211a558ce2000046756338acab56779a3bd58ce5655ab2ac5500aa8055402aa01550090006846740008cd5668670055802acd00268011119c8002667,0x558ceacab563395556aaab5555aaaad58ce200000a000c80000284674000840400600010018000200300010018000800c404006646945338800800c00ccc028a6703466a299c080400633008800004c8ce6001330099804cc026601330088006000046700002338000119d14ce1000233800008ce8a67016680b346469,0x400008ce2004674533844040060000233880800cc8d28a6712010018800119d14ce068cd4533840000260031000009919cc002000046708008ceacab2aaac4020034234ab19d5556aaab563395956acab3477ab19c4000014001900000508ce800100080800c000008ce4004670010100180080800c8040068469,0x514ce4020031201001a299c2000011000009800c40000264673000800091a4200233900800d5956201001a11a558ceaaab5555ab19c400001200000a000c800002846740008004040060020046720023380080800c8040064020034234ab19d5956ac6710000048000028003200000a119d000234559a19c0000467,0x800800c0008ce000467001001800800c0040060020032234820046745338404006202003101001991a44000022000011000009800c400002646730009a19c4040062020033433800048d20002469100233a299c202003110100184040066469]) (cr := [0x8ae50f1a11913b5881e14a32276e1052334644ed818c6b08c898b85d416d1913b3501b2853227741690d06644edc20a7068c898b85d43651913b3501ba0a32275c1691834644c5660ca874c898ae8ce942191317409b14d32276b18521a8644ed102c6b0cc89d980d5941991315e8320cd32262ba33a818644ed630a1a30c89da205ab059913d4582a21b32262ca33a506644f5105c832cc89db841486999131741990ab3227a881505d6644eea056ca10c89d835a43419913,0x1ac817582e0533227a916e103a5a0644d6205c355416cc89ea459a815b281913390ba07690d032276e8406856644ed9807422cc898b2e01d299913b7681334332276cc003536644edc3340d0cc89d9a8159419913ba07963433227ab160a832644c5728cea04c89daf0828689913b60c350993227a8b056132644edc2075a04c89ea05c856c9913ba07686813227ab160a434644c5728ccd08c89dac4198a51913d4580b15a32262e1ad05b4644ee81d21a14c89eac58290d1913,0x1b46198a9990a7a8823b502e14ed78094346429ea40b434cc913af01a568190a764daa058ae14edd804c1ae429da30d5845c853b461ab28390a7a8185a5a7214ed102c6b05c89d98050ba1d853d458294437227683066852e44c59462e941c898b28d4868b913d4414e41972276e101a434e44f59858e941c29ea303486a3953b301a52d070a760c6d21a0e44e89a542961c29aa46ac582a219913ac815ca33a5032269916b1066852644dd22d78414868c89ba45b061a9099913,0xdc03b41d1a853b04b9074170a7ab9409432a14f516074266429da340eb40c853b4681d09990a72e12d0d02e14ecd4065a06c89dc04b4350b853b04b9074170a7ab8045433614f5108ae82d489ea2096961a8539460e839c50a76c0313586a44ee98426b0d4a9d026c1d50b853b04c8674170a7ab0458a87214ed8405b0a5c89da30ceb08c853b4619835390a7a8823b4a0e14ed7809416a429da20cc9a83913b411710d392275e034a5a1214ec9b542961c29eae81620cc853,0xeb0416829b853d43823a50b0a76ec0305d8a14c5c60b432d489cb46701742853b807282d4b0a7708e514b0a14edce0101ad429ca1d1a0a5a853943c3434350a76ec002ec6a14e5a3405d0d429d80680bb5a85315d844d4350a76e8406c52a44f50e076846429ea2c0e909c853d4381da5090a76e803a0a7214ed818c4d61489cb84b41683853b350192d0b2277012d05a8e14ec12e419a1c29eac182d05a913d6081d099b0a76e1032686a44f581da0a0e429dd600c941c953,0xcb83968681853b3502b2d03227700e5a1a8614ee11ca8162c29db9c02206b85317582675070a7a8704b4a0e14c59a116869c29eb0116509b853d40c152f470a76e103a5a0644f5825a0b41c29d8f0161a83853ba095d05070a7ab160a506644f50ec14a0cc898b1d199a81913d60a1d0d132276e1a06434644ed808ce84cc89ea2c06b099913b60233ad032262eb01a1a6644f502e2856cc89dd033686819131a52f56103227ab808b286a14edd080e865489eb0515c08b853,0xda368d4344653a3612a8588ca770885a217194c6b285290e329d070962a1c653d40b1ca428ca746c255087194e8dad10b0a3298d40b2a8cc65316cc2c6818ca745c238a83194f5a04d03463298bae82340c6531685358c18ca6285b58c43194c0ba2d611632989467ac42c653c0c0f58858ca740d1dd08b194c5d10b0b163298d4277422c65314cc2c6858ca7ab940b106614f51608e84cc29ea2c119681953d65203c1a322768d047426614edd80683b0c29ca34168699853,0x8d64a2c2c2653d4591eb014ca62dd06a588994c59ac12b05329d90516660a6531351658434ca635928b182994e0d2cc2b05329dc2582c0ca65316e8358c14ca7a5d84b182994f4bb096305329dd40d23a0a653126bac6014ca626a2cb182994e0d64c1d053298928bac0ca653d609758c14ca7ac82eb182994f5905d63053298b2516660a6539a8b358c14ca7a0d2d9982994ee1621442e329dc2ccea844653b8442d1198ca741a268ab1194e81b4b6162329ea06aec284653,
0xe930a14ac165312e1ac5086ca626b740a30594f09a594141b29ec2c96a843653835a24a116ca784b4494a0d94e813590529b29ed6096c28365312ed64a506ca634a2c5290d94c6b34b6141b29eb2816405a653d8592bb084ca768834b032994f4b2cc2961329c1ad1a42c2653a26b20a584ca7a4c2894b0994c4b86b216132989add042c2653a34960a584ca770960b016994f51647ac21329dc2416c0ca653d2ec258584ca7a5d84b0b0994c59ac1296132989a8b2c2c2653,0x22cc1dd604594c49acd4308b29a240161ba2ac4653c88c2ca841598ca791105d5080bb194d9230b0d103aa329d686b36a25284653c88166a843588ca6c9128055d5c1194f22059aa129623298161ba5614653835a840cd8ca606b5085eb194e500ab9c163298b35429624653986b66a428ca7859441595194e0ba880baa329eb36129614653166a21ac28ca72806eae05194c59a894b0a329ec2c95d5016531659858506ca76e804b014d94f096c94141b298ba6944283653,0x8b34b15019653da596a0c42ca784ba31428594f0bb0a8390b298974ac542165312e11d5442ca705d4541c8594f6164b540cb29c1ad125419653d05c258132ca625d28b106594c4b84aac0cb29ec2caea821653d408eca842ca605d1db028594eed2d50310b298ba076852165382e0eaa242ca62e96a8188594f6164aec08b29ed2cb44611653ba5b848c22ca766b668184594c4b8476c08b298b34b28611653d4591eb022ca7acb351184594ec18596308b298b7682c611653,0x225d28b182994ec9acc2b05329ea2c8f580a65316582e8c14ca760c2cb182994c59ac12b053298d28b2c21a653126b350c14ca604b2eb182994f4144d6065329d80596660a6539409758c14ca62dd05d182994e5025d5c05329ca34bac60a6534c8d8592baa02ca6b11b4b2d4230594d522e96e12260b29d64682e0e5811653548b35b328182ca799025d2b1620594d3204b8475580b29ac40b34b150c1653da596a1032ca774b709106594ecd6cca00cb298974ac5811653,0xc1ad12508b653835a24a506ca706b288294d94f414596141b29e940b2528365313612a9486ca7a0b44b0a0d94f6164aec21329eb2816405a653b441a58194ca625d60a630994ee96e12161329d8358252c26531a51ac8c84ca62dd7410b0994c59a594861329ea2c8f5842653b84b0580b4ca7609a8b032994ec18596161329e976a2c2c2653166b043584ca634a2cb190994c4ba516161329dc2582c0ca6531658347414ca7a5da8b182994eca0691d053298d28b2c60a653,0x3748288d0a594ed10696308b29d825d03a11653888998b44a0b88a7111307689417114f2235104b2961a29e245a20760c99853c48b84a1c15330a789174c238ea0694d122e104aa560b29e440bac61c344453b9894415a30a76873082b4614f5104b0b15a29d90610d633453b8412cac22ca62eb188687114ec13419d08b29ec2c95d501653166942b182ca774b709130594edd0096029b29e82d82c283653d6cb068506ca634a358a10d94ecd74881a1b29ec2c96a843653,0x1d48b3501c8d034a672174828b1a0594d522d10695460b29ac45825d10741653d6082315a34a7a8703b284614ee12d62068c29cb84b28611653b3501c8c234a774828b184594ec12e88314b29cac5130b194539709650832ca766a039106694ee9051620cb29da20d2a819653b04ba21432ca7331689438514ed104b330ca29ec2d6204e1853bac11cd4168a7641869506594ed104aa60cb29d826883a29653b9896881a30a7ac1041536694f50e076214c29cb46903a11653,0x19709650d02ca766a0391a0694ee90516340b29da20d2a8c1653b04ba20686ca7331689417114f0aed1102e429da209662c3453b440ec19330a77094382a6614ee98471d40d29da20954cc16531758c386888a77312d1016a14ed0e61602d429ea1c0ec08d853d6082035374a7a8703b0a1614e5a3480ba1329dd20a21685653b441a58c84ca62eb2310d0d14ec12e819a1329aa45cc4b44419853988d6082315334a7991a8703b2a0614f522e12d6204cc299c84b84b28681653,
0xea1c11d842a53b7601c05ca8a72ea0480b7514e5a3390162a29dd231442c2a531a6b2b1084ca7708e58290d14f58e81640ca29eb0416029d653b7601c06c68a72ea0480d6d14e5a33901a1a29dd23144283a53b4419cb1828a634d656220594ee11cb0560a29eae502c819453d6082c1532ca7a87047620694edd80703b0a29cba8120759453968ce40e828a7748c511a0694ed10672c60a29dc239602c5453b9896888330a7ac10462a6694f50e076540c29dc25ac4099853,0x75828ae405329eb0416035a653]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf103 : Safe 3 [3968,2144,2072,1104,580,522] :=
  runRoot_sound 3 (pr := [0x48800244ab0055802acd00268010000199c0000cce6669453380000cce8a67453384000cce02cd453380000cce8a674533b33420006670d19a8a67666999a00000199c666888014400a20051002880144008c0068a674533a1334899a00cd0066a2805140230009999cccce666733339999cccce666734009a0044001,0x82246031123018009180c0048c0600246034533a299c48d000600666010d19a8a67666999a0ccc02666866011000008800004c0026601330099804cc026601330088006114ce4433914ce8a670059a8a670059a4533a299d99a068cd4533b334ccd033344400a2005100288014400a2004600310000098004d0ce6867,0x2aaab555595956ac672abbc66a0140019000004800002800105633954ce223001911800d58ceac675555aaaacacab3477ab19d5956200000a000c800002400001400080048c0063353380091800c0048c006446003223001ab19d58ceacab2aaad5556ac675555aaaac40000140019000004800002800155580024603,0x14000aaac08a672219c8a674533802cd4533802cd2299d14ce0268003068cd4533b334ccd040000260031000008800004c00233533ab19c0066a675633ab19cacab0177ab19c02ef2b19d58ceaaab555595556aaab5633aaaad5556200000a000c800002400001400080003353399a99d58ceac672b2ad58ce158ceac67,0x558ce0177ab19cacab0177958ceac675555aaaac400001200000a000c80000240000140008d156686700123001844600300123001911800c88c006ac675633aaaad555620000090000050006400001200000a00055560d14ce00246003223001911800c88c006ac675633ab2ac400001200000a000c800002400001,0x28a670059a8a670059a100000880000440000260031000008800004c00268673433891800c00246003111800c88c006446003223001900000480000240000140019000004800002800102299c88672299d14ce00b3514ce00b348a67453389a000c1000008800004c0062000011000009800468a675633800d14ceac67,0x156338800002400001200000900000480000280032000009000005000201559a19c114ce4433914ce8a670059a8a6708000044000022000011000009800c4000022000013000899aaaccd4ceac67019a99d58ceac672aaad5556ac671000004800002400001200000a000c80000240000140008055608a672219c8a67,0x220000110000088000044000022000011000008800004c00620000110000098004ccce08a672219c20000110000088000044000022000011000009800c40000220000130009a19cd0ce08a67080a1a514ce8a6708000044000022000011000008800004c006200001100000980044d155668a67563380d14ceac67,
0x440000220000110000088000044000022000011000008800004c006200001100000980040800004ccce20000110000088000044000022000011000008800004c006200001333498004040000220000110000088000044000022000011000008800004c00620000110000098004d0ce10133488099a4ccce202669,0x8800004400002200001100000880000440000220000110000088000044000022000013001880000440000260010400002200001]) (cr := [0xc6760d4a35853d8596a84171a7a8b407113234f580514a85c698bb0a2168c8d3166a052a171a7469403542e34f518570a06469eb28a0231b85316ed4045c70a7ad8030a1ae14ed830a1465c29dba01418d3853d6015831570a77408510bae14e0d6878c41c29819caac2c5853a308b5843b0a705073aa31614f0a22ae306c29d1a562328585383512b2f0b0a78496865a1614f082d5190ec29e10555c21d853036ad4644b0a62696905a1634c5d6385842c298b15733205853,0xd8350dca0a853d5c00531d50a7a8a309532e14c57301a3a54298b8560bd32853d440c435d50a7439807543614f510370d15429eae8a0231c853b4178052b90a728d18099b614ed130a2345c29db880c4754853d68a1885390a7419700ea8e14eed506e1a2429db8860295c8539468c046bb0a76e0330a97214c5c18b0aae4298b88ac4a9c853bb06282ab90a7660c28687614f574501466429da33142ccc853d44a23a8170a76ec030ea3214edc3062a66429d98515c40b853,0xec1d96c20a8d3d44b4088971a7ac6050543634ed930c6a05c69db351a140b8d3ba5c21a8171a634d688502e34f57280298d429ea2ca0429b853d451188cd50a7a8b2811a2e14c5d8560bd1429ea2c0c435a853a2e94065470a7a8b0370d0a14f5144623a5429ea2c12b40b853d4581895950a7ac144ad02e14e8ba501a85c29d10613354b853d4581b94150a7ab9401632a14f516502265c29ea2c11942b8531761587a150a72ea0312b2a14f58288ca15c29d13011e54b853,0xeae5140519853d458e811330a7a8b188ca1614f59480c3ca4298bb05587a1853b4680475330a728d2862a6614ed98311d40c29d8f0a2b881853a23c0479530a730d286ea0614f60ecb5420c69ea25a038898d3d63028a5431a62eba010b4634f51650214cc698ba1a056a18d3a359402d431a634d6870a0634f5728a018d429ea2c74029c853945d180cd50a768d18a1a3214ed1a305d42429da3400ba9c853b660c175090a765c188cd0a14e898319956429cc34a1d283853,0xd1a0b5850b853b708102ec70a62cc15a588e14c5d02b4331c29ea0c16b0a3853b44189a8471a76602c3502e34f5160b110dc298b70d622c3853d6882340d70a768834a832e14f5104a4355c29db841290d3853d4412b21570a7a8822a0bae14ee805c4b41c89dc20b486a3853b069690d070a76e702021ae14e517460235c29da3462888b853d458c4a5070a7aca4062c4e14c5c43b8651c29da34021a9b853b660c435070a746b2860a8e14ec78516141c29d1306262ab853,0x8a35d416e2853b281a174151a7ab104a887614c57468e942429eb0116214b8d31740a3629b0a7ac0282ea8e14f56209886ac29da08d296848d3b3016135071a74682d2c28e14c57468e90a4298ba051b075853d6014176270a768234a585234ecc0584d09c69d1a0b4b113853b7402142971a62ed042852e34f510436a05c69ea30ac544c8d3b710250d191a76602c3502e34e8305b8285c69eac412a0cd85315d1a3a8190a7ac0287542e14edc0894346469da08d2b40c8d3,0xd620b43d0a853d5d10544390a62b94478d0a14f582116865469dac411e14a85316563505c50a76e104a466a14edc2094b41c29ea04ca82dd853b2e0212e851a77412d21a0e14f58211682d4698b2b1a870a853d6882928391a7a8132a1b3614ecb8084d0d469d706b4841c853d5d10541990a62b9447a82a14ed818c2b85429db011a0aca8d3b7082568170a7281a215b3614ecc2ca1a05c29eac41150cd85316515b38450a7ac045a198a34c5d04b4665429eaf0a4d622913,0xd8c0ba1a818d3ac41750d430a62ea256c85214c5d04d6868c298b30b88ad4853d5e12934291a6289aea0b5214ec605d0d08c69d620ba8711853d58b0584350a62b9468cd0a14f582916065469dac41a314a85316563505c50a7ab10421eaa14c5c34b416d429d7841682e2853ba07290d0b0a7ab160a438a14c5728ccd11429dac4198a62853d4580b15c50a62e1ad05b8a14ee81d21a12c29eac41650ca85317512b28470a7ac042a199634c598522e714298a26b416e2853,
0x8bb11686a18d3b7081cad030a7281ac42b6614ebc20b4350c29dd03968681853d58b0544390a62b94674a1214ed620cd0a6429daf08290d4853b60c3521390a62eb05c0a7214edc2074b424298b86aa82dc853b1e02c35031a7740ed21a1214ed7841484e4298bac1704cc853b7081d28390a62e1aaa1b3214ecb8050d0cc69dd03b4841c853d5882c54330a62ea256ca1214f580856866469eac6159154853174135a1330a62cc2e22a7214f5784a4d424698a26ba829c853,0xd7841702a3853ba07290d0b0a76e700850a634c5cf410a14c69ea2c1296818d3b7082315131a7aca40b034634ed1a08684cc698b8819dca18d3d6086d0d031a763c0586a0634e8d6034350c69dc05c58aa18d3b7401c44570a7ac1458832634c5946b1845c298b28ce82a3853d65026a0a70a7ac015843ae14f580454175c29cb40d616818d3b9e16135091a770c2aa0b8e14ec1a574141c29eac582c41985315ca3475030a76c0c662a8614ed78412868c298b291740998d3,0x8b42d6160c713c2d0ec2818e262b9468e90a14ed620d1a06c298b2b19d062853b70826a4350a62bd04c43aa14edc20729614298b8695505b853b1e02c26851a75e105a438a14ee81cb4861429eb0522c40b8d3165633a1430a76bc209484e14c57a098855c29db840e5283853170d2aa1b30a765c0284d0e34ebc20b4851c29dd0396908385315ca34a5070a7ac148a833234ed620d10a5c29daf08210d5853b70826213b0a76e10385a1614e50354456e429d8f0161a818d3,0xea0596660a6531609758c14ca78482d9982994c6a059518e3298a459a2ac465313515d40c8ca630166aa33194c63651606a3298d75221684713170b1ab088ca62816658b9194c4dac011ae329817582a85c6531a8b5420b8e2635d4885851c4f61285290e3298d7581521c653b85a244198ca62d1a39503194e8d5615c06329d02d9b460c65314d7350818e2770aa6d183194e8b44d9a06329ea08b150cc713170d62ac18e2741a3455831c4f504594346389ea0572940c713,0xe984a252c26531358e6a404ca62dc358630994c4d66a2161329e82516c21a65312e1658584ca780963d610994f414596065329c1ae1298c26531a59458584ca62cc25a630994c5d2c12961329e0258f580a65396e8358c14ca634b28b182994f412d983053298b3096981a653174b04ac14ca7a0945b032994c4b8596305329c1aca3460a653835c258c14ca624d74ac02994c5984b63053298d2cc23a0a6531251758194ca7ac82eb182994f5825d6305329c1689ac60a653,0xea04bac0516d39441753022da72882ea6045b4e5805b8c08b69ea04b662116d3125a353022da7809657540594ed9a608ca1b29db8412c213653a0cb261506ca634b151630594ee82514c41b29ca2c77108465316e1ac4606ca784d2870a1594c5d04b2941b29e02596a843653d4412ca116ca7ad1049414d94f096514c41b2989acd6c283653166162b086ca784b2894a0d94f5160b210d3298b70d642c2653c04b2bb084ca768834b032994f6b2c12961329d065906ac2653,0x3301752e045c4c4d66a2308b29ec2596c61165312e1658c22ca7acd351184594ec184b6308b29cc05a6b81171312eb058c22ca6991b0b25aa105b4f3220d6892844b69e6441ad1252816d38c883594414a2da7991a0a2cb0a05b4f3234a0592940b69a6409b0954a416d3cc8d05a258502da766144b0225b4f414596204b69eb0096c4096d317412ab012da7a0b44b1025b4f6164b6108b69dc04d6c0516d382cc2d3022da626c2594845b4c496e14c08b69ea2c9ac2116d3,0x89acd42819653d05b056842ca76cc20a1a8594f414586a10b69e94422b421753980ba94c42e2626b350988594c594692a04b69ec2516c0896d3d051658812da7ad92c19025b4c69458ac04b69d82e114a096d3d859549432ca784b2d1106594e89ad1204cb2989759284196531660a5b032ca605935aa025b4f092e16204b69e16416c0896d3b00d2d8812da625b26a1025b4ec034aac04b69e83096c4096d302d9748c22ca62ca2e9184594f6965a2308b298b34b60611653,
0x3b0b2536045b4f6944a6c08b69c828b8d8116d302597580a2da624b4ea2045b4f402d86c08b69810d9758116d3836b0eb022da720a29d6045b4f4a0612a30b69cb00a758116d316112eb022da604365d4445b4c09a6a1988ba98b08b351116d3688d859549582ca6a902ca2e9130594de23416c15c40b29ba45a3412c611653cc8d05161b102da6f1166128ae20594d522602ea5380b89aa409acd428c16531651748832ca7a0b60ae04594f414586c08b69d984a2b811653,0xa646805b0ab016d3a3480db022da62e826b0145b4e5c04a6c08b6989ac3ac0116d3da5129a842da730a2d41985c4f4b4086850b69cb8094d4216d3c3506a0ec2e27a016c2a885b4f6164a6a10b69ec28b50661713d01a2ca142da63590d41885d4f5024a5510b69ec2c96a8096d3835a24a812da7a0b84b0225b4c4ba516204b6989709558096d302cd2d5012da7a51a5aa025b4f414596044b698966a2c4096d31a4bac0812da62c1a556025b4c4b3516044b698d25d600896d3,0x346905b0829b4f414596105369e940b2520a6d3d05a258414da6251acaa025b4f4b541ac04b698d72a2b8097131a4d546012ea625d6056025b4c4a46b2c08b69c14c1ad8116d3d619751022da63192e94045b4c437582c08b698b08b358116d3941166b022da705360ce845c4f4044bac08b69898ca358116d310db06b022da6991b0b2535405b4d3236944a6a80b69e6441ad064a816d3ac81ac12e8112da6591a034596045b4f3225c04a6c40b69d6409ac3ac0816d3,0x3ac12ea6029b4f4b60d61053698d7515c20a7131609753014da625b06b0829b4cb4251a6a0531329ba46a24a308ca653788d449442e84ca7991a8821b2909b4dd205d34a2321329bc45984a2c6426534c8d0d9465602da7469a51182994f414532c053698ba694460a653d28b058c14ca7a0b4196029b4f51251842d329ea24a21a1a653174d288434ca766128b086994f4b7086c05369e12cb4380a653d05161b014da62e92d8c02994f416886c05369d1a416c04a6d3,0xe82c1499826d302cd2d8c14ca6251acb182994f4a34b5c053298b25b3060a653160d2d7014ca625d60b182994e6b8510565389cd40360aca713c2c3440e94e277402582b2994f5104b2961329e980b252c26531ac06cac84e262e96094b0994f6b04b6305329d12ca2660a653d051658c14ca7a602c9582994c6941963053a9e82eb2c60a653d84b2d8c14ca625c2cb182994f59a6a2305329d83096c60a653980b4d7014e2625d60b182994c0965d61053698b059ac20a6d3,0xe828b2c2816d3d28164a502da626c2552905b4f416896140b69e1298286a1753d0112ea842da625330ad085d4c4b84aa910b69ca0e15562171302cd2d5182ca6251acaa30594f4a34b5380b29e828b2c2116d3d2d506b082da6259a8a6205b4c5834aab80b2989758158c1653128d655032ca7a5b06d604594c4b3514c08b698d26aa101975312eb02b032ca768326023a994e5165c0171329ca3498066a6539708351194ca728d28b0b0994eca26119a13298d609499426d3,0xd82e1119416d3b7411010d6ca62ed22021ad94f512518445b29ea24a21a83653d4192812a6ca62e9a510a0d94ecc2516141b29d801d2a3056d302c9ad4602da785905aa025b4e0b06b5420b69e1641698116d3b00d2d3102da625aa0d6105b4ec034a8d80b69e8309698816d3d859549582ca62ca2e9130594f416c15c40b29da3412c611653d05161b102da766128ae20594e602ea5380b8989acd428c1653d8592d5082da706b4494225b4e0d6892940b69c1aca20a516d3,0xd836114219753d9d02c15a30a7859a880b45c4f082d90b14a69e1a082b311ad31a5164ac22ca760d848c845d4e5165c0231b29ea24a308ca653d449442e84ca728831b2909b4c5d34a2321329d984a2c642653b0680d508cda7b4a2a92b0594e8d34a2340b29cbb01640d1653b0518cb102da62e9a511a0594e5a2c1a340b298b28ba28c16531749a85182ca62ca3494a05b4f6944b5180b69c1a61652816d3d84b44a422da7a0a2ca6205b4f4a0594c40b69e805b153016d3,
0x3708e09582554f572880474a29ea2c9404e1653d43903a8434a72e828710a594ee82581a14b29da20d1ca19453b04b01d4329a6511ab8059416544d5230b351102cb899446105b252c14d3348d44d4405331a7911ac02b8296544cd20697410b40d69a240d28b14ac1653548b06c228c82ea7859a888325c4f513510168c69eb00ae0ac9513945d282c22e2634ba085846b4ec1b08a304ba9e105b252194d3d2e16598328a7651069506594c697410a0cd698d28b14a19653,0x3a8b1c0256514f516415a10b29eb20a2b421653ae096118568a626744c585294f51640e50ca29d446ae5100b19453d48d459281132ca6f11a87208ea0694ca405d44cc3b0a29e444ba88189594533909741457102ca67217412ca1a0594ea22d1068dca0a29e445c2380cac1553d44d058832ca76e104b106594f59051620cb2989ac3350194d315e83550330a7a8b20d106594e5c2c01d8ca29dbb0803b1945397510095b28a72d8067286514ee82462a0cd29da20d1ca19453,0xea2c8188e9453d64144ac22ca765c04308ad34eb82594819a29ea2c81b829453d4512312b28a7a8b209506594f590512a0cb29d97010ca0b4d3ba0965283cca626744c887294ec10d1ac05a69e90514d80b4d3d64a7580169a63494e9402d34c573096c05a29e825a0d80b4d395882eb0129a72d1331282534f4d00b4c05a698b25ba100b4d3166a2584169a6269687602534f0a24b6105a69e970b2c20b4d3b04b60c4169a6359609482d34f682d96105a698d2ca2c20b4d3,0x328ba505845c4c697410b08d698d2ca2c611653d5ca20063a8a7a8b2500a7194f516380435a29ea2c94068c653d459056508ca7ac828aca1194ee82584342b29899d131702a53d4590386868a7b3a0582b2a14f0b3510165389e105b2160d4d3c3410566155a634a2c9582994ec1b0919053a9e446a289188e9453b88d45904ad02ca7911a8b206256514de43590512b40b29e44597010c3434d3688ae096523068a6a9026744c8b1294f22351640dca0a29ea2c825611653,0xcba0a2b881653ba09650d02ca7688346e50514ee11c06560aa9817592b8414d3c2c12d70129a730d05acc0534f0a24b610ca69cac41753014d3d3402d2e029a62cd44b0b0534c4d2d0e980a69e9011758194d3b309a034329a7a6805a606534c692eb080ca698b3512c2194d312c346b0329a7ab8059416544f0b351102cb89e105b252c14d3d44d4405331a7ac02b8296544c697410b40d698d28b14ac1653b06c228c82ea72e02c9434594f513510668c29ea20ae0ad1853,0xea2890466b453d459008e968a76ec2005d8d14f5164021ada29d9701217414d312cc262e868a7a8b2070d0d14edce080435a29ea2891886b453d459281116ca7a8b2094a0d94c5d84ac1d1a29eb20a25283653b2e0218e829a76611cc6a0e94c4ce899181d29db8480332b453d4590070d68a728b281a32d14f512500c75a29ea241452e3453b9e14c35091a7a0a2c5290d94f51606e1a2229eae5100b19453d459281132ca7a87208ea0694c5d44cc3b0a29cba8818959453,0xe1667440c9513a34b20ac129a745d0415c2534e6a2c12b04a69d83662460955313512d8832ca784165ae06514e5976ae00ca298d64d28419653da0b6570328a7a0b28b106594f5164a042d329ea2c9408ca653d45904ac84ca76ec20a0b8994f51640c42ea29eb20a25642653b2e021858a9a77412ca430994f51640dc22a29ea289188e9453d45904ad02ca7a8b206256514f590512b40b29d97010c3434d3ba09652106ca626744c8b1294f51640dca0a29cb85803363453,0x234d6510a05b4f692d14c0ca69cbb59290194d3164d6c20329a7ac1759086534c4b0dc2c0ca69e0e5c2c059513c2cce880b2a278416a90b06b4e8d2c82b20a69d1741056614d39a8b04ac829a634a1d92b0514ec1b312320aa9d1a67040e9453a25d202c529a74670419ca514eca3410b14a69d82e624629453348c1cb8580b2a26a918599d1016544ca23082d52160d69ac451a59056414d3588a2e820acc29a6b11351609590534d1206943b2560a29aa45836624641553,
0xdb260c1a83853b2e11886868a77416386e0d14c4af0d2981a29db848c032b453d4591810d68a728b350232d14e516616161a29ea2402c2eb453ba694585868a760b3422a0d94f4143b2521a29e62ca19c84853d5ca2502328a7a8b23a026614f50e4a1d40c29ea04943a99853d64a1875030a766a230e50514ee81cb0340d29da20ca3941653b04b302e829a7b0764b610534f5828b2044b69d135a242816d3b64d063502da73516510a05b4ecdac10d40b69eb05d642c14d3,0xea2c8e805a853b46918a1950a768d2305d0a14ed1a400bad429db260c1742853b2e1188c8a8a7740e58430a94e61a4a1d21329ca2e9180e9453d45918ad030a768d2005a7614ed93060b42c29d9708c4741453ba072c21074a62578694b1114e61a4a1d40b29ca31940aa3653d658200cd68a7ab820a222e94e5d2816141b29d9a8823283a53ba0b211506ca62698585d0d14e61a4a2941b29db3411806b453945d2300d68a768d231422e14ed1a460d41c29da34801a9b853,0x38912e01d9286894cd22d8309602d1699c441a6b282c22d3c48ba0a2382b44a671128d64a0b08b4cd206975821611699c45d04a2c2c22d3c481a58e8b1844a76c184b0328b4e0d3594305169ca3592860a2d31a5d608c145a774128b1828b4c5d23a0571129da268282e22d3130d452e445a77096062b8894c59a814b91169dd04a296222d31a58e8ac444a7689988839494e8d30b0571129d11d8c6a22253ba0a1c15c44a7687a21989494c697510b11169d12e610725253,0xe96b83588325312c746b1064a7740e55ac0c94c4dac0ec41929ece0a80a5c313b84af008b86277416880b50b4ed1341414e1698986a296a42d3ba0a8314b86262cd40a5a90b4ee82514b421698d28762ac4253b06cc44c886a743970a847094ed133110ae129dc25a202d42d3b60c2c05385a77414382a7094c697510b421698d607558c4253ba0c2a0cc85a77096880a70b4e8d2c4290e169dd8076851c253b03ba0a8384a634ba885070b4c6b03aac0e129dd0615031c2d3,0xdc25b040532d3a34b2214865a7a5c1d9620c94ecac41a5419298d2eb042832d3d7496a80865a634a1d8a50c94ec1b3114219a989a896b883253c20b2d4e064a746960b184c94e8d3416341929e12ca2c09b2539a812d71064a7b416c55c0c94f41650ec41929eae00aca19313c20b5495825a77096c10344b4ed8309604c969c1a6b286812d3946b250d025a634bac11a04b4ee825163409698d287628c525302cae656064a74411dcac0c94f0b20bac09929c163175883253,0x1c48b30225b1065a77112d1a4a0a0cb4f5206ba582141969ac40b26b542032d3548d60bac50865a68902ca660a50cb4e5d7012045969e16c96040b2d3968d2508165a635d2c1102cb4c5935aa005969eb05d6280b2d3175d2005465a626a28a548cb4ec808d6a119698d63029523353164d6a20465a7ac1758888cb4c694d62a11989e166744419313b60c2580b45a7069aca0b08b4f5802ae0ac989ca359282c22d31a5d6085845a774128b0b08b4ec1b3114609a9e105aa4a432d3,0x1c23b44a5085a7aca0894350b4f5970ba142169ccc51652842d3d1d02ca5085a7ac17550b10b4e0d48af052169ec1d92d5012d3a26b448d025a72eb8090344b4f5940b204c969cbac82e6812d3968d250d025a635d2c11a04b4c5935aa300969eb05d628c12d319ca2a14b8627a896501a30b4c5d748016a169ea2c94029c2d3b769022e885a77406862a70c4f510514b52169d9a6a296842d3b4419d4c8862634d650ca10b4f5225d7012029969dc4616c9602832d3,0xeb05d63503253b709180a564a76893072a0c94c5d34a04a9929ea245408eb25397694295864a62e91502b8c94ee9a516340969d82cd18a83253b440a672864a770910b1e04b4f5828b2305169d135a246422d3d6502c80b45a76c9a078d08b4ecc0896c61169cd459588422d31ae96085845a73516570108b4c69aca1c21169cbae0240532d3b64d03c50a5a766044b620cb4e6a2cac4409698d74b042832d3ba694585065a7ac1758a10cb4c69aca1c409698b1e166a842d3,
0xd9a88c5702253ba072ca1844a7709631a30894f513462c41929daf0825813253d9d96095064a76e1039620c94f5918a2c41929e77486c08335313550cd4065a62bb86b140c94ee1a462c41929ca359406a3253166a260e264a62ea25c1a8c94e5d44a044d929cba501ca83253b3510571064a77416462a0c94ed10651ca1929dc258847412d3d83b2a92864a784765a220c94e51ac19c09929cbac173883253d45824a1364a72d9831620c94c57a4b604192989758ea803253,0xda3480435a653b64c188684ca763c0586508b4ec784a2c21329d9858e6342653945d230152ca7a8b2312a0594f5948818aa329da3480429d653b64c18850aca765c028650cb4ec784a2c40b29d9858e628565312bc34a888ca7acb04011ad94f5164404a5b29eb29100b136531761150746ca7ac94086a0d94ec780b2540969d970814343653b30b263506ca62698588d0d94f51647408d129ea1c94474225317512e61c44a7aca2015c6894e5d44a188d129cba3145702253,0xea2c8c4ac2253b4690085b54a728d250c56894ed93062161529d9700a18456d3b1e128b1844a7740e59480994e61a4a1ba1129ca35940662653d5c1051614ca62ea25c0b8994e51a4a052d329cba501d842653b1e02c86845a766a20b190994ee82c8c8a1329cc34943a42653d6582009d2ca7aca4402b5194e51a4a054cb29cba501d881653b2e01486865a766a20b1a0594ee82c8c842b2989a61622c56539869287502ca768d231442994f5164625213298b888ee1a2653]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf104 : Safe 3 [3968,2144,2072,1104,580,515] :=
  runRoot_sound 3 (pr := [0x266601199804ccc0233008800004c002660133009980440030000333999a514ce00003338000199d14ce02cd0166914ce02cd016680000cce8a6734668d19a680032299cd19a6666934669a000c343349a000cd00064400a20051002880144008c006666730009999cccce666733339999cccce666734009a0044001,0x20055599a805000640000133534a000468ab2300188a67114ce02cd01668059a45339a3340159a68cd340018400002600310000098004cd4ce66a6756338cd556ac675655958ce02ef5655805de5633ab2acd1deaaef002aaccd40280032000009a29a500022300188a67114ce02cd01668059a45339a334ccc0268cd,0x98004d0ce02ab015588a67114ce02cd016684000022000011000009800c4000026001015584533914ce2299c059a02cd2299c059a02cd00b34059a45339a334440000268cd34001840000220000130018800004400002600134339a2acd14ce68a6756338d1556ac675655958ce02ef00bbd59565633ab2acd1de8a003,0x44000022000011000008800004c0062000013334980042299c2000011000008800004400002200001100000880000440000260031000008800004c0026867114ce10000088000044000022000011000009800c400002600108a672299c453380b34059a10000088000044000022000011000009800c400002200001,0x9999c4000022000011000008800004400002200001]) (cr := [0x8a70614765853b9894106c51a761a3051d0e14c6a66a1461c29db83c2851c8531717428e890a62c3a86139614f506b0ac62429ea0aa1895c853946342b0871a7458b10198e54ee80d0ac21c698b8eac28c485317174294390a62c3a86147614c5c580a6ae429ca31a1580b8d3b8454116171a7740685488e34f581114585c698b762153038d317458110d71a7a894050d2e34f519114531c69eb352119438d3b8454106c71a7740685610e34ecd410a1a1c698b8eac28c4853,0xea23428a618d3d60742b0831a62c428d616634ebc2214630c69d790a358418d31a56a8b0831a62e8561447614c5d0ba23a1429eb015430e5853d44358b1850a7ac06811d6a14f5819a2c214698a750c4762853b9c068b0851a761d4311d0a14c5876ac461429eb02a1870d853d44ac58c150a7ac1408eb2a14f580d1610d469dd31a2c21a8d3b350c474150a62c3ab118ca14c5d0e1458d4298ba1a14743853d6034315c50a7a88585631614f580d0c4754298b8ca1895a853,0x8d6515420c6d3b84342b088da629b1c5a81194c5d0ba14a1c29eb015431638539702c05a570a7ac0550c4ae14f580d014adc29cb83342b018d314ea1852c70a7731150458634ee701a1522469d8750c29438531742b0a2b90a62e85d09d1214ed10bc13a2429eb015430ec853d603404eb90a62e3150c57214ed819a16224698a750c2764853b9c068508b1a761d4309d1214c5876ac262429eb18428b098d3163d42a6031a7ac0d0a298634c5d9a14530c69c1abb508418d3,0x89ac5458416d382d520d582ca705a6642c05b4c4b63ca500b29cca8834ac1653836b2a1182ca768834b1025b4c5ba60a980b69c1ad1a44416d3d2ec84b082da744d6442905b4c59aa82520b69cc359540416d3135ba05082da74692c42905b4c4b541a980b69d12c310d416d3d059829582ca626d2c54805b4e6a29120a5369ed0d9053826d3c2cb088294da784b6414e09b4e0368d2521369e98094c3426d3846b342284da744d4430d09b4c4d619a9013698d65214a446d3,0x89754063616d3d700ad8442da625d50a6085b4c4a3595404b69e96a8358096d398052eb012da63497294025b4c4bac0ac04b698b28ba42116d317413580a2da760d6094845b4e6a2c12908b6989acd442116d3d60888161ada62e916021a5b4e036a1a522369e98052c3416d3ba0842b08ada728b3544405b4e8d2207422b6989ad9152016d316e1ac8882da7a8814b2825b4f59a50ac20b69c1ae4253016d3a0cb221a82da634b1516105b4e5c2c0a520b69ca159ac0416d3,0x22cd2c5580594e0a31960a5369eb26305c426d3ba010d8294da784b4c17109b4f510436521369e980a64a426d3174b089484da72886c17109b4d5205945d2220b69aa40ba09ac4096d3588946942b082da7911a8814b2905b4f2235c02b2c20b69ac44d45814a416d3c881668a88682da72e106a1185b4e5c200b1b0b69eb805652216d3ba0942a442da62ca2e91025b4f6965a8404b69d9ae5058096d316eb328012da626b5416025b4f616a02990b69d835404a616d3,0xd1a612c4416d39850aca602da7a0b6054c05b4f4a0296980b69eb858153016d3985c2c4602da63696454805b4e5165c0230b69cb841a85096d3970802d0d2da7a8814b2905b4f4c02b2520b69d944c14641753b0180d530cda7749ad44405b4f4b4cca500b69896b994a01653136962ac02ca768834b1025b4c59a50a980b69dd2dc244416d3d2eca8b082da760d6052905b4c59aa821a0b698b75d028416d3166962a402da7359ad40c05b4f4bacaa300b298b26b54601653,0xcb84016959653d6094312b28a774c2c3282d34f5b0118d11a698b8cb1501c653d63875101c9a706b053602d34f4a04a6c05a69c626ba88094d398680db0169a61cb35d002534ec0c696106a69ed28b2c20b4d3d2816584169a634b609482d34e6166b0105a698d2d82c20b4d311cb35201c9a744835b082d34f4b661ac05a298966a2980b4d312e943b0168a62c966a402d34f58250c394a29ea2462c611a53984a7114469a6353351185194c5c659580a329cbb61644416d3,
0x234aec1610534c47359a900a69d1a6944419653830d6215c2ca7469631056514e8d34a20aca29e1a3110ae1a531acb1895828a760d858a30594ee12588560b298ba198511d4531743288e84ca7ac0650c39514f510c62c615298a660c4762a5399894e22889a635326a230994c5c64b2b01329e446b04a18ae1453588d448c2b1834a7911ac128623a514f2205c650c4ae229e445d30b0c3434d32888c4d7522029a6a90353350a31194d6205c658ab02329eb04a18b19453,0xcb60c2e8414d3b9c02986889a76312ea440534f407416c61a29eb04a18ae1453d448c2b1834a7ac128623a514c5c650c4ae229dd30b0c3434d38c4d7522029a6353350a31194c5c658ab02329895e14cb014d3c1cb06b0129a7ac7a1d440534e0d5c14d80a69e943129b014d382c14eb0329a71e129d440534c47aca4580a69872e86e8014d3b83928b0129a62c7a0d4c0534ec0f0b2c20a69ed2b1658414d3d2862cb0829a744d058316534c695d82520a69ccc59ac0414d3,0xea218c2b03a53171928623a8a6299830a39694ee700b0c22a69c784a752044d31a99350a06ca730c6c8850d94e5d44c03b1a29eb01940ae3453d6032811d68a62e3250256d14c53300a3b1d29dce01643414d399897522029a730c60aec0d14c5c648ab02b298ba1942943653d6032862c68a72e0600b4ad94f580ca1895a298a660c2963a53b9c02c32829a7abb0118d1134c5c64b1501b29ca1e940a614d3d4472816129a728ce0ba10534f511ca0194a69ea23828a614d3,0xe975815703253b0696a0e064a7a5014b5c0c94c6b25aa301929cc2d423b032531a5b22ac064a7a89951287094e8d2a820ad929d1a5910ac3253d600ab82b84a745d0442b8c94c6b2a82561929cd45814ac3253b06cc4518a4a7449ad40c0cb4f4bacaa6019298b26b542032d3166962a4065a74699d1107094ee9ab88562129dc284f511c253a34ae215884a7660157447094eed2b883a2129d183b10ae42531aca9895884a744d9d0839094ee11d885621298ba19428c5653,0xc1b3a8406c2d383576214885a7ac0c2b2910b4e0b509852e1698d2ba84a442d30f542614c85a634aea16110b4f0970b2221969ed285658432d3835b2214865a7a50159610cb4f4a2c0a5219698d2d504a432d3984baa80865a62cb740a10cb4c5d258a901969db1898508c2d3133b6054885a7b4ac2b2910b4c4d5d01532169e9430aca442d3d2876054885a625b840a970b4e3c35950221698b2bba04442d3c2574054c85a766990b5c0c94e8d2216c61929e16442d81b253,0xc1abb221412d3d2861596025a7ac0e50ac04b4c4a359540c9698d2b8a8b012d38f0d6550025a62caee81404b4e615d95080969e8c5a80b0c2d3d63da888885a7b4ac2b6110b4f415d40436169e943a14a442d312d40694b85a730aea02990b4f4635aa022169cc2ba850642d311eb62a4085a7b4765a8404b4f58f6a2440969ed2b0acb012d3c2572d42025a7660ec0a504b4c4a359540c96989ab8a8b012d395e82856025a62e8e58a804b4f072d42506169e163a8406c2d3,0xd8c29a91052d3d01d10b18aca728ae6a0230b4f511ca1522169ea238a806c2d397672846885a72e9850a910b4ee70054ca0c69dce0942a442d38f0d2e460a5a7ac11502b8c94f5822a04759298b8c54095b853d60842b08ada774c1590d05b4ee9a10ac22b69e834b511016d398688576064a62e2e45581614e51a5c0284b69ea24a158416d3d448a80652da7a8900561a5b4f512214530b69dd3054c3446d3ba6942b082da76052ea4405b4c5866a1461e298b9c942b012d3,0x3a88e50ac04b4f511c01594969ea238851612d3974c2856025a773802a611634ee704a1580969d8c29752042d3161d350a06ca72b1a202994b4e5cc440586969daf08803a52d3d4471014ca5a72e98056114b4ee700561a0c69dce08158452d3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf105 : Safe 3 [3968,2144,2072,1104,580,322] :=
  runRoot_sound 3 (pr := [0x4004002000200108800602ab0155800400244003015580aac000100088c00646003000800411800c8c006330099804cc026601330099804400333559100048800264ab2255802ac0156680134008800222001110008880044400244890044802248c024601]) (cr := [0xdd31a2c2c3513b350c47482a276098325d1544f5801745853898b2e22e302713d44a0e1194e27a894885d09c4f5a102c42ec89da21c14645713a2cb880cc4e2766068b1909c4f436879580b89db84058529713166a42b182e262cc706142ec4f580174550b898b350158c9713d6101d1622e2768870d2a05c4e8d2960550b89d981614343b13d5d1404633227682f00a56644e51a301334d89da26144689713b710188ea3227ad14310a6644e832e01d50b898b32a21ac1713,0xd784a40aa3313b1e045850ae2774a4072a0cc4f581914571189ea25619942313166c4311d4627ac140a5c68c4e5c290c58d189db01c1c342713b8674106c4e2774c6876109c4ecd4314b81189d8231ae2c231395e2281616a27ac11d00a66c4f5829a0385a898b2bd402e1513d6884565072262c540c6b6644eeb0115941c89d8dd031881b13d04b433902e27ab82902c6544f580b14585a89eb05a18709513165d430cc2a27a8958b190544f582811d2ca89db01c21ac3513,0x758c140586b89eac4a408ab313d5832812a66262bd31022acc4edc210e541989ea2901caa3313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf106 : Safe 3 [3968,2144,2072,1104,580,296] :=
  runRoot_sound 3 (pr := [0x4222018888062200180aac05562200180aac4440122200911004888024440111100488802444011100440002400122009100488024401]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf107 : Safe 3 [3968,2144,2072,1104,580,292] :=
  runRoot_sound 3 (pr := [0x1008800602ab015588800602ab0022ac008ab2300191800c2000120018800048002454488a89016680b3402cd00222480002600320000980041151201445a2a2515123300180b3515123300180b348a8945449a000d119a00444900004c00640001200009800424003]) (cr := [0xd135a246112d3b35ca0b1825a625d64ac204b4c598296b8096989ad5058c12d3d85954a5885a7b0b5014b90b4ec1aa02566169e80da057142d312ea80c5d85a63595094b10b4f5022b2b2216989754298c42d302cd2d51825a6251acaa304b4f4a34b5380969e828b2c6112d3d2d836b1025a6259a8ae204b4c5834aab8096989758158c12d3021b7495845a62ca2e90b08b4e89add2321169cb841a88ca2d3b06b04a5845a73516094b08b4c5846b23a116989acd442c22d3,0xcb858256422d31668a886865a7b4a2a92b04b4e8d34a2340969ec2cb040d12d3d050acb1825a6359ac11a04b4e5a2c1a340969e8055658c12d3d2ed4451825a62cc1594b10b4f694552b22169d985404acc2d3d2d1408ca85a7a515010bb0b4e6a2a02972169e80556c6442d3b35a8685885a7b0b2a9290cb4f694552521969ea24a3088b2d383596831065a7a83250254cb4c6b3582141969cb858252832d3d00aacb0865a7b0b2a92b04b4c5945d2260969ed2cb508c12d3,0x8da4b296014d39469a814c29a7a8928c232534f512510ba0a69ea2086ca434d3174d288c829a766128b190534f436519581969d126b417014d3b053068e829a625ae4c680534c693594b00a69d1a40ed8094d3d2db308c829a746903b610534f414572c20a69dda4b606414d3d6cb068c829a7a0b439610534e616c82b20a69cd66b507012d3d2eb2a8c025a62c9ad51804b4c59a58ab009698b28ba44432d3d4494611945a7a892885d08b4f5102965219698d66b046422d3,0x335c26b5405b4e8d2cc2540b69d9850658116d3d0514cb102da7ac021b6205b4f4a2c1a540b698ba086ab016d3d05a0cb102da7a0d28a5c08b4ec14c1a3a1169896b931a022d31a4d652c045a735c289052d34e6a01829d1a69e161b0414b4d3b6018c82969a70594c14e0d34eca06321a1a698d6032ca434d3d05320a7069a7a5b847610534e8d308ec20a69e828b1d3014d3b84b042e829a7a502c74c0534c59b4b0b00a69e82d11d3014d3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf108 : Safe 3 [3968,2144,2072,1104,580,274] :=
  runRoot_sound 3 (pr := [0x800800c1100188800c4400622003100008800044000220001100009000c4000220001200088800c05120289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf109 : Safe 3 [3968,2144,2072,1104,580,268] :=
  runRoot_sound 3 (pr := [0x8028ab080004400022000110000880004800620001200089a22405112400012000090000480002400013001900004c002]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf110 : Safe 3 [3968,2144,2072,1104,580,262] :=
  runRoot_sound 3 (pr := [0x1040002200011000088000440002200011000088000440002200012001880004400024001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf111 : Safe 3 [3968,2144,2072,1104,580,259] :=
  runRoot_sound 3 (pr := [0x8800044000220001100008800044000220001100009000c400024001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf112 : Safe 3 [3968,2144,2072,1104,552,262] :=
  runRoot_sound 3 (pr := [0x88406420320019000c8402420120009000480024001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf113 : Safe 3 [3968,2144,2072,1104,548,522] :=
  runRoot_sound 3 (pr := [0x8800004d0ce600330019800c4000020867300098004c0026001300098004666933338800004ccce600330019800c4000026667300098004c002600130009800400200313349000c8006400308a670a1a4c006600330018219cc0026001300098004c002600134339a19cc00660030199c8002400120009000480024001,0x800800c6867]) (cr := [0xea219690c28d302d91605ab0b744d448585516ebb32c0962c89e720b90a43853835d256a82ca706ae55660594f510cb4841c69e165626111653034b4cac22a375d99604d0e44ee910ab560c2dc1689aa2216d3c2d12045d31a705b20c8d05b4f312d443c0c89d126b842116d3a3691035ab0b75d99605d0644ee9105a962c2d81ac71d445853835d25688aca603b26a133614e0d5caa9c2329cc21bb16858d3a24d703022da605322bb04e16f082d92909a2ddd221562c585b,0x60b7468182b29e105c2bb1a253b04d31488add7a8865b0809b4e0d60d10a992dd7665818457139b4152a2064b703a66a108e94c0764d42a5c29c1ab955846653]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf114 : Safe 3 [3968,2144,2072,1104,548,515] :=
  runRoot_sound 3 (pr := [0x4ccce20000133349999cc006600330019999cccce6001300098004c002600130008686945338400002600330019800c10ce0867300098004c0026001300098004d0ce34339a99c600330018219cc0026001300098004c00220019000c0cce400120009000480024001]) (cr := [0x60d5ca81a2169c105a33559313b04d29488af37a09695480dc4f0b08b106ac2dd766581843953d4c42a1606cc604a66a139594e0d5ca8182969d82694a54179bd04372c58ae27858621455196f0b08b10a9c2dea62150ac46630259a84ec64a706b2a06c05b4f09550ec0e129dc24a5294339bd04a55218762785910a2c4c96e0da88ab0a12dd9626362c5313]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf115 : Safe 3 [3968,2144,2072,1104,548,268] :=
  runRoot_sound 3 (pr := [0x10440064003200188000480024001200090004800222003]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf116 : Safe 3 [3968,2144,2072,1104,548,262] :=
  runRoot_sound 3 (pr := [0x104000220001100009000c80064003100008800048002400120009000480024001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf117 : Safe 3 [3968,2144,2072,1104,548,259] :=
  runRoot_sound 3 (pr := [0x880004400022000120019000c40002400120009000480024001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf118 : Safe 3 [3968,2144,2072,1104,518,261] :=
  runRoot_sound 3 (pr := [0x11000480024001200090004800240012000900048002400120009000480024001]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf119 : Safe 3 [3968,2144,2072,1092,1027,530] :=
  runRoot_sound 3 (pr := [0x4c8a645422a11440000240001100000900004800024000120000a005002845422a0050028450000114400028454228008000548a20000900004800024000120000a005002845422a0050028451558aac2000110000880004400026013009914c8a6013009914512289]) (cr := [0x22e70d418b23285ccda831a4650b99b5a1848ca173c6a0e891942e3507857232abc42ba8624650b9e35015c8ca]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf120 : Safe 3 [3968,2144,2072,1092,578,321] :=
  runRoot_sound 3 (pr := [0x80008040040020010008000804cc062ab1558004002000201330099804cc0230098049126892448224112601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf121 : Safe 3 [3968,2144,2072,1092,578,292] :=
  runRoot_sound 3 (pr := [0x20cc062ab1558cc062ab1558cc062ab15591566601455915666014558c02200013009100488024401]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf122 : Safe 3 [3968,2144,2072,1092,578,289] :=
  runRoot_sound 3 (pr := [0x1000100866031558aac00020133018aac55610000880004c02200013009100488024401]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf123 : Safe 3 [3968,2144,2072,1092,578,273] :=
  runRoot_sound 3 (pr := [0x10001008660308000440002200011000088000440002200013009804400026013009100c512289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf124 : Safe 3 [3968,2144,2072,1092,578,262] :=
  runRoot_sound 3 (pr := [0x80008042000110000880004400022000110000980440002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf125 : Safe 3 [3968,2144,2072,1092,578,261] :=
  runRoot_sound 3 (pr := [0x8400022000110000880004400022000110000980440002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf126 : Safe 3 [3968,2144,2072,1092,548,274] :=
  runRoot_sound 3 (pr := [0x20cc063301840002440322019080484026013009000480026013009100c512289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf127 : Safe 3 [3968,2144,2072,1092,548,262] :=
  runRoot_sound 3 (pr := [0x8200011000088000484024201300900048002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf128 : Safe 3 [3968,2144,2072,1092,548,259] :=
  runRoot_sound 3 (pr := [0x8800044000220001210098048002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf129 : Safe 3 [3968,2144,2072,1092,546,273] :=
  runRoot_sound 3 (pr := [0x8000804220188000440002440322019080480026013009000480026013009100c512289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf130 : Safe 3 [3968,2144,2072,1092,546,262] :=
  runRoot_sound 3 (pr := [0x8000804200011000088000484024001300900048002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf131 : Safe 3 [3968,2144,2072,1092,546,261] :=
  runRoot_sound 3 (pr := [0x840002200011000088000484024001300900048002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf132 : Safe 3 [3968,2144,2072,1092,532,262] :=
  runRoot_sound 3 (pr := [0x108406420321019080c84064001200090004c02601200090004c02601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf133 : Safe 3 [3968,2144,2072,1092,532,259] :=
  runRoot_sound 3 (pr := [0x88000484064203210190004800260130090004c02601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf134 : Safe 3 [3968,2144,2072,1092,530,262] :=
  runRoot_sound 3 (pr := [0x100010188406420320009080c80024001200090004c02601200090004c02601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf135 : Safe 3 [3968,2144,2072,1092,530,261] :=
  runRoot_sound 3 (pr := [0x10800048406420320009080c80024001200090004c02601200090004c02601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf136 : Safe 3 [3968,2144,2072,1092,518,261] :=
  runRoot_sound 3 (pr := [0x88002400120009000480024001300900048002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf137 : Safe 3 [3968,2144,2072,1092,518,259] :=
  runRoot_sound 3 (pr := [0x8800048002400120009000480024001300900048002601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf138 : Safe 3 [3968,2144,2072,1030,517,259] :=
  runRoot_sound 3 (pr := [0x9804c026013009804c02601]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf139 : Safe 3 [3968,2144,1104,584,324,194] :=
  runRoot_sound 3 (pr := [0x5128944a25128944a251289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf140 : Safe 3 [3968,2144,1104,584,324,176] :=
  runRoot_sound 3 (pr := [0x144a251289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf141 : Safe 3 [3968,2144,1104,584,324,162] :=
  runRoot_sound 3 (pr := [0x5128944a251289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf142 : Safe 3 [3968,2144,1104,584,324,131] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf143 : Safe 3 [3968,2144,1104,584,304,168] :=
  runRoot_sound 3 (pr := [0x51289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf144 : Safe 3 [3968,2144,1104,584,304,164] :=
  runRoot_sound 3 (pr := [0x144a251289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf145 : Safe 3 [3968,2144,1104,584,304,140] :=
  runRoot_sound 3 (pr := [0x289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf146 : Safe 3 [3968,2144,1104,584,304,134] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf147 : Safe 3 [3968,2144,1104,584,292,162] :=
  runRoot_sound 3 (pr := [0x5128944a251289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf148 : Safe 3 [3968,2144,1104,584,292,148] :=
  runRoot_sound 3 (pr := [0x51289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf149 : Safe 3 [3968,2144,1104,584,292,146] :=
  runRoot_sound 3 (pr := [0xa251289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf150 : Safe 3 [3968,2144,1104,584,292,134] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf151 : Safe 3 [3968,2144,1104,584,292,131] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf152 : Safe 3 [3968,2144,1104,584,262,133] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf153 : Safe 3 [3968,2144,1104,560,268,138] :=
  runRoot_sound 3 (pr := [0x289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf154 : Safe 3 [3968,2144,1104,560,268,131] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf155 : Safe 3 [3968,2144,1104,552,280,134] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf156 : Safe 3 [3968,2144,1104,552,276,140] :=
  runRoot_sound 3 (pr := [0x289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf157 : Safe 3 [3968,2144,1104,552,276,138] :=
  runRoot_sound 3 (pr := [0x289]) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf158 : Safe 3 [3968,2144,1104,552,276,131] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem leaf159 : Safe 3 [3968,2144,1104,552,262,133] :=
  runRoot_sound 3 (pr := []) (cr := []) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split0 : Safe 3 [3968,2144,2072,2054,1104,1064,584] :=
  step_sound mask_of_group (want := [560,548,545,517,324,321,304,292,289,261]) (pr := [0x1000100100010010001001000100100010010001001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf1 (safe_cons leaf2 (safe_cons leaf3 (safe_cons leaf4 (safe_cons leaf5 (safe_cons leaf6 (safe_cons leaf7 (safe_cons leaf8 (safe_cons leaf9 (safe_cons leaf10 safe_nil))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split1 : Safe 3 [3968,2144,2072,2054,1104,1064,580] :=
  step_sound mask_of_group (want := [546,545,530,529,522,521,515,322,321,292,290,289,276,274,273,268,266,265,261,259]) (pr := [0x1101000100000101000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf11 (safe_cons leaf12 (safe_cons leaf13 (safe_cons leaf14 (safe_cons leaf15 (safe_cons leaf16 (safe_cons leaf17 (safe_cons leaf18 (safe_cons leaf19 (safe_cons leaf20 (safe_cons leaf21 (safe_cons leaf22 (safe_cons leaf23 (safe_cons leaf24 (safe_cons leaf25 (safe_cons leaf26 (safe_cons leaf27 (safe_cons leaf28 (safe_cons leaf29 (safe_cons leaf30 safe_nil))))))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split2 : Safe 3 [3968,2144,2072,2054,1104,1064] :=
  step_sound mask_of_group (want := [1029,584,580,577,517]) (pr := [0x1001000001000000001000001001000001000001000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf0 (safe_cons split0 (safe_cons split1 (safe_cons leaf31 (safe_cons leaf32 safe_nil)))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split3 : Safe 3 [3968,2144,2072,2054,1104,1029,584] :=
  step_sound mask_of_group (want := [515,324,322,321,304,296,292,290,289,276,274,273,268,266,265,259]) (pr := [0x122000220002200022000220002200022000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf33 (safe_cons leaf34 (safe_cons leaf35 (safe_cons leaf36 (safe_cons leaf37 (safe_cons leaf38 (safe_cons leaf39 (safe_cons leaf40 (safe_cons leaf41 (safe_cons leaf42 (safe_cons leaf43 (safe_cons leaf44 (safe_cons leaf45 (safe_cons leaf46 (safe_cons leaf47 (safe_cons leaf48 safe_nil))))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split4 : Safe 3 [3968,2144,2072,2054,1104,1029] :=
  step_sound mask_of_group (want := [584,580,578,577,552,548,546,545,515]) (pr := [0x1000001000001000001000001000001000001000001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split3 (safe_cons leaf49 (safe_cons leaf50 (safe_cons leaf51 (safe_cons leaf52 (safe_cons leaf53 (safe_cons leaf54 (safe_cons leaf55 (safe_cons leaf56 safe_nil)))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split5 : Safe 3 [3968,2144,2072,2054,1104] :=
  step_sound mask_of_group (want := [1064,1029,517]) (pr := [0x10000100001000010000100001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split2 (safe_cons split4 (safe_cons leaf57 safe_nil)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split6 : Safe 3 [3968,2144,2072,2054,1089] :=
  step_sound mask_of_group (want := [529]) (pr := [0x1000101001100010011000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf58 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split7 : Safe 3 [3968,2144,2072,2054] :=
  step_sound mask_of_group (want := [1104,1089]) (pr := [0x10010000100010010]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split5 (safe_cons split6 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split8 : Safe 3 [3968,2144,2072,1104,1064] :=
  step_sound mask_of_group (want := []) (pr := [0x100001222]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split9 : Safe 3 [3968,2144,2072,1104,1060,578,545] :=
  step_sound mask_of_group (want := [321,304,296,290,276,274,273,268,266,265,262,261,259]) (pr := [0x12000020000444444]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf61 (safe_cons leaf62 (safe_cons leaf63 (safe_cons leaf64 (safe_cons leaf65 (safe_cons leaf66 (safe_cons leaf67 (safe_cons leaf68 (safe_cons leaf69 (safe_cons leaf70 (safe_cons leaf71 (safe_cons leaf72 (safe_cons leaf73 safe_nil)))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split10 : Safe 3 [3968,2144,2072,1104,1060,578,521] :=
  step_sound mask_of_group (want := [321,304,296,290,289,276,274,273,268,266,262,261,259]) (pr := [0x12000020000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf75 (safe_cons leaf76 (safe_cons leaf77 (safe_cons leaf78 (safe_cons leaf79 (safe_cons leaf80 (safe_cons leaf81 (safe_cons leaf82 (safe_cons leaf83 (safe_cons leaf84 (safe_cons leaf85 (safe_cons leaf86 (safe_cons leaf87 safe_nil)))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split11 : Safe 3 [3968,2144,2072,1104,1060,578] :=
  step_sound mask_of_group (want := [560,552,545,524,521,321,304,296,290,289,268,266,265,259]) (pr := [0x10000220000220000220000220000221000010000000022000022000022]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf59 (safe_cons leaf60 (safe_cons split9 (safe_cons leaf74 (safe_cons split10 (safe_cons leaf88 (safe_cons leaf89 (safe_cons leaf90 (safe_cons leaf91 (safe_cons leaf92 (safe_cons leaf93 (safe_cons leaf94 (safe_cons leaf95 (safe_cons leaf96 safe_nil))))))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split12 : Safe 3 [3968,2144,2072,1104,1060] :=
  step_sound mask_of_group (want := [578,522,515]) (pr := [0x10002200022222222]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split11 (safe_cons leaf97 (safe_cons leaf98 safe_nil)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split13 : Safe 3 [3968,2144,2072,1104,1030] :=
  step_sound mask_of_group (want := [517]) (pr := [0x1000010000100001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf99 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split14 : Safe 3 [3968,2144,2072,1104,584] :=
  step_sound mask_of_group (want := [292,262]) (pr := [0x100100001001100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf100 (safe_cons leaf101 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split15 : Safe 3 [3968,2144,2072,1104,580] :=
  step_sound mask_of_group (want := [530,522,515,322,296,292,274,268,262,259]) (pr := [0x11000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf102 (safe_cons leaf103 (safe_cons leaf104 (safe_cons leaf105 (safe_cons leaf106 (safe_cons leaf107 (safe_cons leaf108 (safe_cons leaf109 (safe_cons leaf110 (safe_cons leaf111 safe_nil))))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split16 : Safe 3 [3968,2144,2072,1104,552] :=
  step_sound mask_of_group (want := [262]) (pr := [0x11101110010001100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf112 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split17 : Safe 3 [3968,2144,2072,1104,548] :=
  step_sound mask_of_group (want := [522,515,268,262,259]) (pr := [0x110011000100010001001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf113 (safe_cons leaf114 (safe_cons leaf115 (safe_cons leaf116 (safe_cons leaf117 safe_nil)))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split18 : Safe 3 [3968,2144,2072,1104,518] :=
  step_sound mask_of_group (want := [261]) (pr := [0x110001000100010001000100010001000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf118 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split19 : Safe 3 [3968,2144,2072,1104] :=
  step_sound mask_of_group (want := [1064,1060,1030,584,580,552,548,518]) (pr := [0x10001000100010001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split8 (safe_cons split12 (safe_cons split13 (safe_cons split14 (safe_cons split15 (safe_cons split16 (safe_cons split17 (safe_cons split18 safe_nil))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split20 : Safe 3 [3968,2144,2072,1092,1042] :=
  step_sound mask_of_group (want := []) (pr := [0x10010100022001010010100101222222200222]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split21 : Safe 3 [3968,2144,2072,1092,1027] :=
  step_sound mask_of_group (want := [530]) (pr := [0x100022222200]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf119 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split22 : Safe 3 [3968,2144,2072,1092,578] :=
  step_sound mask_of_group (want := [321,292,289,273,262,261]) (pr := [0x100100001002002331100233]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf120 (safe_cons leaf121 (safe_cons leaf122 (safe_cons leaf123 (safe_cons leaf124 (safe_cons leaf125 safe_nil))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split23 : Safe 3 [3968,2144,2072,1092,548] :=
  step_sound mask_of_group (want := [274,262,259]) (pr := [0x1100020011001100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf126 (safe_cons leaf127 (safe_cons leaf128 safe_nil)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split24 : Safe 3 [3968,2144,2072,1092,546] :=
  step_sound mask_of_group (want := [273,262,261]) (pr := [0x100100001001100100010001000200110011001100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf129 (safe_cons leaf130 (safe_cons leaf131 safe_nil)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split25 : Safe 3 [3968,2144,2072,1092,532] :=
  step_sound mask_of_group (want := [262,259]) (pr := [0x111011101100020010002002001101133]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf132 (safe_cons leaf133 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split26 : Safe 3 [3968,2144,2072,1092,530] :=
  step_sound mask_of_group (want := [262,261]) (pr := [0x10010111011000110110001000200100010002002001101133]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf134 (safe_cons leaf135 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split27 : Safe 3 [3968,2144,2072,1092,518] :=
  step_sound mask_of_group (want := [261,259]) (pr := [0x1100010001000100010001000200]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf136 (safe_cons leaf137 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split28 : Safe 3 [3968,2144,2072,1092,515] :=
  step_sound mask_of_group (want := []) (pr := [0x11000100010001000200]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split29 : Safe 3 [3968,2144,2072,1092] :=
  step_sound mask_of_group (want := [1042,1027,578,548,546,532,530,518,515]) (pr := [0x1100100022100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split20 (safe_cons split21 (safe_cons split22 (safe_cons split23 (safe_cons split24 (safe_cons split25 (safe_cons split26 (safe_cons split27 (safe_cons split28 safe_nil)))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split30 : Safe 3 [3968,2144,2072,1030,517] :=
  step_sound mask_of_group (want := [259]) (pr := [0x1200200200200200]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf138 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split31 : Safe 3 [3968,2144,2072,1030] :=
  step_sound mask_of_group (want := [517]) (pr := [0x1100100100100100]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split30 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split32 : Safe 3 [3968,2144,2072] :=
  step_sound mask_of_group (want := [2054,1104,1092,1030]) (pr := [0x1001]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split7 (safe_cons split19 (safe_cons split29 (safe_cons split31 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split33 : Safe 3 [3968,2144,1104,584,324] :=
  step_sound mask_of_group (want := [194,176,162,131]) (pr := [0x1001000001000010000010010000001001000001033333333]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf139 (safe_cons leaf140 (safe_cons leaf141 (safe_cons leaf142 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split34 : Safe 3 [3968,2144,1104,584,304] :=
  step_sound mask_of_group (want := [168,164,140,134]) (pr := [0x1000010000110003333]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf143 (safe_cons leaf144 (safe_cons leaf145 (safe_cons leaf146 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split35 : Safe 3 [3968,2144,1104,584,292] :=
  step_sound mask_of_group (want := [162,148,146,134,131]) (pr := [0x1000100001010011000100010001000333333]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf147 (safe_cons leaf148 (safe_cons leaf149 (safe_cons leaf150 (safe_cons leaf151 safe_nil)))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split36 : Safe 3 [3968,2144,1104,584,262] :=
  step_sound mask_of_group (want := [133]) (pr := [0x110001000100010001000100010001000100010001000]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf152 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split37 : Safe 3 [3968,2144,1104,584] :=
  step_sound mask_of_group (want := [324,304,292,262]) (pr := [0x1001000010001001022222222]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split33 (safe_cons split34 (safe_cons split35 (safe_cons split36 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split38 : Safe 3 [3968,2144,1104,560,268] :=
  step_sound mask_of_group (want := [138,131]) (pr := [0x121121121021020020033]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf153 (safe_cons leaf154 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split39 : Safe 3 [3968,2144,1104,560] :=
  step_sound mask_of_group (want := [268]) (pr := [0x111111010022]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split38 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split40 : Safe 3 [3968,2144,1104,552,280] :=
  step_sound mask_of_group (want := [134]) (pr := [0x122222121020020020033]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf155 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split41 : Safe 3 [3968,2144,1104,552,276] :=
  step_sound mask_of_group (want := [140,138,131]) (pr := [0x10010122122121021020020020020033]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf156 (safe_cons leaf157 (safe_cons leaf158 safe_nil)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split42 : Safe 3 [3968,2144,1104,552,262] :=
  step_sound mask_of_group (want := [133]) (pr := [0x110001000100010001000210210200200200200]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons leaf159 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split43 : Safe 3 [3968,2144,1104,552] :=
  step_sound mask_of_group (want := [280,276,262]) (pr := [0x100101101001001002222]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split40 (safe_cons split41 (safe_cons split42 safe_nil)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split44 : Safe 3 [3968,2144,1104,524,266] :=
  step_sound mask_of_group (want := []) (pr := [0x122222222222220020020020020020020020020020020020020033]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split45 : Safe 3 [3968,2144,1104,524,259] :=
  step_sound mask_of_group (want := []) (pr := [0x1232200200200200200200200]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split46 : Safe 3 [3968,2144,1104,524] :=
  step_sound mask_of_group (want := [266,259]) (pr := [0x110010010010010010010022]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split44 (safe_cons split45 safe_nil))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split47 : Safe 3 [3968,2144,1104] :=
  step_sound mask_of_group (want := [584,560,552,524]) (pr := [0x10011111]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split37 (safe_cons split39 (safe_cons split43 (safe_cons split46 safe_nil))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split48 : Safe 3 [3968,2144,1048,518] :=
  step_sound mask_of_group (want := []) (pr := [0x1222121202020]) rfl rfl (by decide) (by decide +kernel)
  safe_nil

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split49 : Safe 3 [3968,2144,1048] :=
  step_sound mask_of_group (want := [518]) (pr := [0x111101011]) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split48 safe_nil)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem split50 : Safe 3 [3968,2144] :=
  step_sound mask_of_group (want := [2072,1104,1048]) (pr := []) rfl rfl (by decide) (by decide +kernel)
  (safe_cons split32 (safe_cons split47 (safe_cons split49 safe_nil)))

end E19OutsideGroupProof

open E19OutsideGroupProof

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro tail hs hm hc
  exact split50 tail hs hm hc.1 (fun _ => hc.2)
