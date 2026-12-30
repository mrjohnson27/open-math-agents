import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1

namespace E19Leaf_H3_H4_R1_H1

open Finset E19H21Shared_H3
open scoped Classical

def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

def count12 (mask : Nat) : Nat := mask.bitIndices.length

theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode12_lt_of_dom {A : Finset (Fin 12)} (hdom : ∀ x ∈ A, x.val < 10) :
    encode12 A < 1024 := by
  change encode12 A < 2 ^ 10
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode12_dom {mask : Nat} (hlt : mask < 1024) :
    ∀ x ∈ decode12 mask, x.val < 10 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ x.val)))
  rw [this] at ht; contradiction

theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

def clearBit (x : Nat) : Nat := x &&& (x - 1)

theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

def eligible12 (F : Finset (Finset (Fin 12))) (A : Finset (Fin 12)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12

def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)

def allPairs12 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,6,10,18,34,66,130,258,514,1026,2050,12,20,36,68,132,260,516,1028,2052,24,40,72,136,264,520,1032,2056,48,80,144,272,528,1040,2064,96,160,288,544,1056,2080,192,320,576,1088,2112,384,640,1152,2176,768,1280,2304,1536,2560,3072]

theorem mem_allPairs12 (i j : Fin 12) (hij : i < j) :
    2 ^ i.val ||| 2 ^ j.val ∈ allPairs12 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

def cand3 : List Nat := [7,11,19,35,67,131,259,515,13,21,37,69,133,261,517,25,41,73,137,265,521,49,81,145,273,529,97,161,289,545,193,321,577,385,641,769,14,22,38,70,134,262,518,26,42,74,138,266,522,50,82,146,274,530,98,162,290,546,194,322,578,386,642,770,28,44,76,140,268,524,52,84,148,276,532,100,164,292,548,196,324,580,388,644,772,56,88,152,280,536,104,168,296,552,200,328,584,392,648,776,112,176,304,560,208,336,592,400,656,784,224,352,608,416,672,800,448,704,832,896]
def cand4 : List Nat := [15,23,39,71,135,263,519,27,43,75,139,267,523,51,83,147,275,531,99,163,291,547,195,323,579,387,643,771,29,45,77,141,269,525,53,85,149,277,533,101,165,293,549,197,325,581,389,645,773,57,89,153,281,537,105,169,297,553,201,329,585,393,649,777,113,177,305,561,209,337,593,401,657,785,225,353,609,417,673,801,449,705,833,897,30,46,78,142,270,526,54,86,150,278,534,102,166,294,550,198,326,582,390,646,774,58,90,154,282,538,106,170,298,554,202,330,586,394,650,778,114,178,306,562,210,338,594,402,658,786,226,354,610,418,674,802,450,706,834,898,60,92,156,284,540,108,172,300,556,204,332,588,396,652,780,116,180,308,564,212,340,596,404,660,788,228,356,612,420,676,804,452,708,836,900,120,184,312,568,216,344,600,408,664,792,232,360,616,424,680,808,456,712,840,904,240,368,624,432,688,816,464,720,848,912,480,736,864,928,960]
def cand5 : List Nat := [31,47,79,143,271,527,55,87,151,279,535,103,167,295,551,199,327,583,391,647,775,59,91,155,283,539,107,171,299,555,203,331,587,395,651,779,115,179,307,563,211,339,595,403,659,787,227,355,611,419,675,803,451,707,835,899,61,93,157,285,541,109,173,301,557,205,333,589,397,653,781,117,181,309,565,213,341,597,405,661,789,229,357,613,421,677,805,453,709,837,901,121,185,313,569,217,345,601,409,665,793,233,361,617,425,681,809,457,713,841,905,241,369,625,433,689,817,465,721,849,913,481,737,865,929,961,62,94,158,286,542,110,174,302,558,206,334,590,398,654,782,118,182,310,566,214,342,598,406,662,790,230,358,614,422,678,806,454,710,838,902,122,186,314,570,218,346,602,410,666,794,234,362,618,426,682,810,458,714,842,906,242,370,626,434,690,818,466,722,850,914,482,738,866,930,962,124,188,316,572,220,348,604,412,668,796,236,364,620,428,684,812,460,716,844,908,244,372,628,436,692,820,468,724,852,916,484,740,868,932,964,248,376,632,440,696,824,472,728,856,920,488,744,872,936,968,496,752,880,944,976,992]

def candOfSz : Nat → List Nat
  | 3 => cand3
  | 4 => cand4
  | 5 => cand5
  | _ => []

set_option maxHeartbeats 8000000 in
theorem mem_candOfSz (x s : Nat) (hlt : x < 1024) (hs : s = 3 ∨ s = 4 ∨ s = 5) (hc : count12 x = s) :
    x ∈ candOfSz s := by
  rcases hs with rfl | rfl | rfl
  · have hall : (List.range 1024).all (fun y => !(count12 y == 3) || cand3.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm
  · have hall : (List.range 1024).all (fun y => !(count12 y == 4) || cand4.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm
  · have hall : (List.range 1024).all (fun y => !(count12 y == 5) || cand5.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode12 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0)

theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 1024) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 10, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 12)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 12 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 10 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 1024) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4)
      (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) x =
      permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl]
  constructor
  · intro h; rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv12 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
          (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) = 1023) :
    ∃ e : Fin 12 ≃ Fin 12,
      (∀ i : Fin 12, i.val < 10 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 12, i.val < 10 → (e i).val < 10) := by
  have hlt_m : ∀ k < 10, posM w k < 10 := by
    intro k hk; by_contra hge
    have hbit : (1023 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 10 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
          (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 10 → Fin 10 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (1023 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with (((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let g : Fin 12 → Fin 12 := fun i =>
    if hi : i.val < 10 then ⟨(f ⟨i.val, hi⟩).val, by have := (f ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10
    · simp only [g, dif_pos ha, dif_pos hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := hinj (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := 10)) this)
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = b.val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨a.val, ha⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      have hv : a.val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨b.val, hb⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_neg hb] at hab; exact hab
  refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, ?_, ?_⟩
  · intro i hi; change (g i).val = posM w i.val; simp [g, hi, f]
  · intro i hi; change (g i).val < 10; simp [g, hi, f]; exact hlt_m i.val hi

theorem encode12_map_dom (A : Finset (Fin 12)) (e : Fin 12 ≃ Fin 12) (pos : Nat → Nat)
    (hdom : ∀ x ∈ A, x.val < 10) (he : ∀ x : Fin 12, x.val < 10 → (e x).val = pos x.val) :
    encode12 (A.map e.toEmbedding) = permuteM pos (encode12 A) := by
  rw [permuteM, decode12_encode12]
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    have ha10 : a.val < 10 := hdom a (mem_insert_self _ _)
    have hA10 : ∀ x ∈ A, x.val < 10 := fun x hx => hdom x (mem_insert_of_mem hx)
    rw [Finset.map_insert, Equiv.coe_toEmbedding, show encode12 (insert (e a) (A.map e.toEmbedding)) =
        2 ^ (e a).val ||| encode12 (A.map e.toEmbedding) from fold_insert (by simpa using ha),
      fold_insert ha, he a ha10, ih hA10]

def checkColorGo12 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo12 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 1  => (c1  &&& x) == 0 && checkColorGo12 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 2  => (c2  &&& x) == 0 && checkColorGo12 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 3  => (c3  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11
      | 4  => (c4  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11
      | 5  => (c5  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11
      | 6  => (c6  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11
      | 7  => (c7  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11
      | 8  => (c8  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11
      | 9  => (c9  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11
      | 10 => (c10 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11
      | _  => (c11 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x)

def checkColor12 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo12 (blocks ++ allPairs12.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0

def getAcc12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) (k : Fin 12) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else c11

theorem getAcc12_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨0, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨0, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨1, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨1, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨2, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨2, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨3, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨3, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨4, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨4, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 k =
      if k = ⟨5, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨5, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 k =
      if k = ⟨6, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨6, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 k =
      if k = ⟨7, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨7, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 k =
      if k = ⟨8, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨8, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 k =
      if k = ⟨9, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨9, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 k =
      if k = ⟨10, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨10, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) k =
      if k = ⟨11, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨11, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

def colorOf12 (code i : Nat) : Fin 12 :=
  ⟨min 11 ((code >>> (4 * i)) &&& 15), by omega⟩

theorem colorOf12_succ (code i : Nat) :
    colorOf12 code (i + 1) = colorOf12 (code >>> 4) i := by
  apply Fin.ext; simp only [colorOf12]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

theorem checkColorGo12_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat}
    {d : Fin 12}
    (hhead : (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf12 next i = d then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d ||| x
        else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 next i = colorOf12 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
        (if i = 0 then d else colorOf12 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf12 next (i - 1)) = (if j = 0 then d else colorOf12 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

theorem checkColorGo12_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat)
    (h : checkColorGo12 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 code i = colorOf12 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf12 code i =
        if i = 0 then ⟨min 11 (code &&& 15), by omega⟩ else colorOf12 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf12]
      | succ k => simp [colorOf12_succ]
    simp only [hcol_eq]
    simp only [checkColorGo12] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd11 : 11 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → 11 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          by_contra hlt; have : n < 11 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨11, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd11
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd11]; exact h1 i hi

theorem coloring_of_checkColor12 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hchk : checkColor12 blocks col = true) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 blocks) A → eligible12 (stateOf12 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs12.filter (quickFits blocks)
  have hspec := (checkColorGo12_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible12 (stateOf12 blocks) A → encode12 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf12, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode12_decode12 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair12_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs12 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode12_decode12 (hlt u hu), ← encode12_inter, count12_encode12]
      rw [Finset.inter_comm]
      exact hfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 12) → Fin 12 := fun A => colorOf12 col (ms.idxOf (encode12 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode12 A ∈ ms := hmem A hA
  have hmB : encode12 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode12 A)
  let j := ms.idxOf (encode12 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode12 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode12 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h; apply hne; apply encode12_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode12 A &&& encode12 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter12_nonzero_iff A B).mpr hmeet hdisj

structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat

def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (count12 b)) 5

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 5)
    (hall : ∀ x ∈ blocks, k ≤ count12 x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ count12 y) → k ≤ l.foldl (fun acc b => min acc (count12 b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (count12 a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 5 hk hall

def exOfSz : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 9
  | _ => 0

def exOf (b : Nat) : Nat := exOfSz (count12 b)

def sumEx (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => acc + exOf b) 0

def unionMask (blocks : List Nat) : Nat :=
  blocks.foldl (· ||| ·) 0

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

theorem nodup_of_isStrictlySorted (l : List Nat) (h : isStrictlySorted l = true) : l.Nodup := by
  have hlt : ∀ (l : List Nat), isStrictlySorted l = true → l.Pairwise (· < ·) := by
    intro xs
    induction xs with
    | nil => intro _; exact List.Pairwise.nil
    | cons a rest ih =>
      cases rest with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b tl =>
        intro h1
        simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h1
        have hp := ih h1.2
        refine List.Pairwise.cons ?_ hp
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact h1.1
        · exact lt_trans h1.1 ((List.pairwise_cons.mp hp).1 y hytl)
  exact (hlt l h).imp (fun hab => ne_of_lt hab)

def degIn (blocks : List Nat) (v : Nat) : Nat :=
  blocks.foldl (fun acc b => if b.testBit v then acc + 1 else acc) 0

def degFits (blocks : List Nat) (b cap : Nat) : Bool :=
  if 10 ≤ cap then true
  else
    (!b.testBit 0 || decide (degIn blocks 0 < cap)) &&
    (!b.testBit 1 || decide (degIn blocks 1 < cap)) &&
    (!b.testBit 2 || decide (degIn blocks 2 < cap)) &&
    (!b.testBit 3 || decide (degIn blocks 3 < cap)) &&
    (!b.testBit 4 || decide (degIn blocks 4 < cap)) &&
    (!b.testBit 5 || decide (degIn blocks 5 < cap)) &&
    (!b.testBit 6 || decide (degIn blocks 6 < cap)) &&
    (!b.testBit 7 || decide (degIn blocks 7 < cap)) &&
    (!b.testBit 8 || decide (degIn blocks 8 < cap)) &&
    (!b.testBit 9 || decide (degIn blocks 9 < cap))

def rowCands (allowSz : List Nat) (degCap : Nat) (blocks : List Nat) : List Nat :=
  let ms := minBlockSize blocks
  let ex := sumEx blocks
  allowSz.flatMap fun s =>
    if s ≤ ms && ex + exOfSz s ≤ 30 then
      (candOfSz s).filter (fun b => quickFits blocks b && degFits blocks b degCap)
    else []

def checkOneExt (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 40
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
            (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) == 1023 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

def checkExts (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt rowsCount tree blocks b code && checkExts rowsCount tree blocks bs cs
  | _, _ => false

theorem checkExts_mem (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts rowsCount tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt rowsCount tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

def checkRow (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 1024) &&
  isStrictlySorted r.blocks &&
  (if unionMask r.blocks == 1023 && 4 ≤ r.blocks.length then checkColor12 r.blocks r.col else true) &&
  checkExts rowsCount tree r.blocks (rowCands allowSz degCap r.blocks) r.exts

def checkIdx (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow allowSz degCap rowsCount tree r

def checkRange (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx allowSz degCap rowsCount tree start && checkRange allowSz degCap rowsCount tree (start + 1) n

theorem checkRange_mem {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row} {start len idx : Nat}
    (h : checkRange allowSz degCap rowsCount tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx allowSz degCap rowsCount tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem checkRange_add {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange allowSz degCap rowsCount tree s a = true)
    (hb : checkRange allowSz degCap rowsCount tree s2 b = true) :
    checkRange allowSz degCap rowsCount tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

theorem sumEx_eq_sum_finset (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hsz : ∀ x ∈ blocks, count12 x = 3 ∨ count12 x = 4 ∨ count12 x = 5) :
    sumEx blocks = ∑ B ∈ stateOf12 blocks, (B.card.choose 2 - 1) := by
  have hfold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc b => acc + exOf b) init = init + (l.map exOf).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [sumEx, hfold, Nat.zero_add]
  have hcard_eq : ∀ x ∈ blocks, exOf x = (decode12 x).card.choose 2 - 1 := by
    intro x hx
    have hcx : (decode12 x).card = count12 x := by
      rw [← count12_encode12, encode12_decode12 (hlt x hx)]
    rw [hcx, exOf]
    rcases hsz x hx with h | h | h <;> rw [h] <;> decide
  have hinj : ∀ a ∈ blocks.toFinset, ∀ b ∈ blocks.toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_toFinset.mp ha)
    have hb' := hlt b (List.mem_toFinset.mp hb)
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  rw [stateOf12, Finset.sum_image hinj]
  have hsum : (blocks.map exOf).sum = ∑ x ∈ blocks.toFinset, exOf x := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro x hx
  exact hcard_eq x (List.mem_toFinset.mp hx)

theorem degIn_eq_card_filter (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096) (v : Fin 12) :
    degIn blocks v.val = ((stateOf12 blocks).filter fun B => v ∈ B).card := by
  have hfold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc b => if b.testBit v.val then acc + 1 else acc) init =
        init + (l.filter fun b => b.testBit v.val).length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init; simp only [List.foldl_cons, List.filter_cons]
      cases h : a.testBit v.val <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ih] <;> omega
  rw [degIn, hfold, Nat.zero_add]
  have hfilt_nd : (blocks.filter fun b => b.testBit v.val).Nodup := hnd.filter _
  have hinj : ∀ a ∈ (blocks.filter fun b => b.testBit v.val).toFinset,
      ∀ b ∈ (blocks.filter fun b => b.testBit v.val).toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hb' := hlt b (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  have hset : (stateOf12 blocks).filter (fun B => v ∈ B) =
      ((blocks.filter fun b => b.testBit v.val).toFinset).image decode12 := by
    ext B
    simp only [stateOf12, Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩
      exact ⟨x, ⟨hx, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hbit⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩⟩
  rw [hset, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hfilt_nd]

theorem unionMask_eq_1023_of_card_10 (blocks : List Nat)
    (hlt : ∀ x ∈ blocks, x < 1024)
    (hcard : ((stateOf12 blocks).biUnion id).card = 10) :
    unionMask blocks = 1023 := by
  have hfold : ∀ (l : List Nat) (init j : Nat),
      (l.foldl (· ||| ·) init).testBit j = true ↔ init.testBit j = true ∨ ∃ x ∈ l, x.testBit j = true := by
    intro l
    induction l with
    | nil => intro init j; simp
    | cons a tl ih =>
      intro init j
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨x, hx, hxbit⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, h⟩
        · exact Or.inr ⟨x, Or.inr hx, hxbit⟩
      · rintro (h | ⟨x, rfl | hx, hxbit⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hxbit)
        · exact Or.inr ⟨x, hx, hxbit⟩
  have hsub : (stateOf12 blocks).biUnion id ⊆ Finset.univ.filter (fun i : Fin 12 => i.val < 10) := by
    intro v hv
    obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decode12_dom (hlt x (List.mem_toFinset.mp hx)) v hvB⟩
  have hpref_card : (Finset.univ.filter (fun i : Fin 12 => i.val < 10)).card = 10 := by decide
  have heq_set : (stateOf12 blocks).biUnion id = Finset.univ.filter (fun i : Fin 12 => i.val < 10) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hpref_card, hcard])
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [unionMask, hfold, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or]
  by_cases hj : j < 10
  · have h1023 : (1023 : Nat).testBit j = true := by interval_cases j <;> rfl
    rw [h1023]; simp only [iff_true]
    have hmem : (⟨j, by omega⟩ : Fin 12) ∈ (stateOf12 blocks).biUnion id := by
      rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨x, List.mem_toFinset.mp hx, (Finset.mem_filter.mp hvB).2⟩
  · have h1023 : (1023 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow ((by decide : 1023 < 2 ^ 10).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ j)))
    rw [h1023]; simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
    intro x hx
    have hlt_x : x < 2 ^ j := (hlt x hx).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ j))
    rw [Nat.testBit_lt_two_pow hlt_x]; decide

theorem length_eq_card_stateOf12 (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096) :
    blocks.length = (stateOf12 blocks).card := by
  have hinj : ∀ a ∈ blocks.toFinset, ∀ b ∈ blocks.toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_toFinset.mp ha)
    have hb' := hlt b (List.mem_toFinset.mp hb)
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  rw [stateOf12, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]

theorem get?_some_of_lt {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx; unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

theorem row_colored {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (hw10 : ((stateOf12 row.blocks).biUnion id).card = 10)
    (hm4 : 4 ≤ (stateOf12 row.blocks).card) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 row.blocks) A → eligible12 (stateOf12 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hlt1024 : ∀ x ∈ row.blocks, x < 1024 := h.1.1.1
  have hlt4096 : ∀ x ∈ row.blocks, x < 4096 := fun x hx => lt_trans (hlt1024 x hx) (by decide : 1024 < 4096)
  have hnd : row.blocks.Nodup := nodup_of_isStrictlySorted row.blocks h.1.1.2
  have hu : unionMask row.blocks = 1023 := unionMask_eq_1023_of_card_10 row.blocks hlt1024 hw10
  have hlen : 4 ≤ row.blocks.length := by rw [length_eq_card_stateOf12 row.blocks hnd hlt4096]; exact hm4
  have hcol_chk : checkColor12 row.blocks row.col = true := by
    have hcond := h.1.2
    rw [if_pos (by simp [hu, hlen])] at hcond
    exact hcond
  exact coloring_of_checkColor12 row.blocks row.col hlt4096 hcol_chk

theorem step_of_checked {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 12)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 5)
    (hBallow : B.card ∈ allowSz)
    (hBdom : ∀ x ∈ B, x.val < 10)
    (hBmin : ∀ U ∈ stateOf12 row.blocks, B.card ≤ U.card)
    (hU35 : ∀ U ∈ stateOf12 row.blocks, 3 ≤ U.card ∧ U.card ≤ 5)
    (hBfit : ∀ U ∈ stateOf12 row.blocks, (B ∩ U).card ≤ 1)
    (hBex : (∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1)) + (B.card.choose 2 - 1) ≤ 30)
    (hBdeg : 10 ≤ degCap ∨ ∀ v ∈ B, ((stateOf12 row.blocks).filter fun U => v ∈ U).card < degCap) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 10 → (e x).val < 10) ∧
      stateOf12 dst.blocks = (insert B (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 1024 := hrow.1.1.1
  have hblks_lt4 : ∀ x ∈ row.blocks, x < 4096 := fun x hx => lt_trans (hblks_lt x hx) (by decide : 1024 < 4096)
  have hnd : row.blocks.Nodup := nodup_of_isStrictlySorted row.blocks hrow.1.1.2
  have hbm_lt : encode12 B < 1024 := encode12_lt_of_dom hBdom
  have hBsz345 : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
  have hb_in_cand : encode12 B ∈ candOfSz B.card :=
    mem_candOfSz (encode12 B) B.card hbm_lt hBsz345 (count12_encode12 B)
  have hb_le_min : B.card ≤ minBlockSize row.blocks := by
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt := hblks_lt4 u hu
    have hmemU : decode12 u ∈ stateOf12 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode12 u) hmemU
    rw [← count12_encode12 (decode12 u), encode12_decode12 hu_lt] at hc
    exact hc
  have hu_sz345 : ∀ x ∈ row.blocks, count12 x = 3 ∨ count12 x = 4 ∨ count12 x = 5 := by
    intro x hx
    have hmemU : decode12 x ∈ stateOf12 row.blocks :=
      Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩
    have ⟨h3, h5⟩ := hU35 (decode12 x) hmemU
    have hcx : (decode12 x).card = count12 x := by rw [← count12_encode12, encode12_decode12 (hblks_lt4 x hx)]
    omega
  have hex_eq : sumEx row.blocks = ∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1) :=
    sumEx_eq_sum_finset row.blocks hnd hblks_lt4 hu_sz345
  have hexB_eq : exOfSz B.card = B.card.choose 2 - 1 := by
    rcases hBsz345 with h | h | h <;> rw [h] <;> decide
  have hex_le30 : sumEx row.blocks + exOfSz B.card ≤ 30 := by rw [hex_eq, hexB_eq]; exact hBex
  have hb_qfits : quickFits row.blocks (encode12 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := hblks_lt4 u hu
    rw [clearBit_zero_iff, ← encode12_decode12 hu_lt, ← encode12_inter, count12_encode12, Finset.inter_comm]
    exact hBfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_dfits : degFits row.blocks (encode12 B) degCap = true := by
    unfold degFits
    rcases hBdeg with hcap10 | hdeg_lt
    · rw [if_pos hcap10]
    · split_ifs
      · rfl
      · have hbit_ok : ∀ (v : Nat) (hv : v < 10),
            (!(encode12 B).testBit v || decide (degIn row.blocks v < degCap)) = true := by
          intro v hv
          by_cases htv : (encode12 B).testBit v = true
          · simp only [htv, Bool.not_true, Bool.false_or, decide_eq_true_eq]
            have hvB : (⟨v, by omega⟩ : Fin 12) ∈ B := (testBit_encode12 B ⟨v, by omega⟩).mp htv
            have hdeq := degIn_eq_card_filter row.blocks hnd hblks_lt4 ⟨v, by omega⟩
            rw [hdeq]; exact hdeg_lt ⟨v, by omega⟩ hvB
          · have htf : (encode12 B).testBit v = false := Bool.eq_false_iff.mpr htv
            simp [htf]
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbit_ok 0 (by decide), hbit_ok 1 (by decide)⟩, hbit_ok 2 (by decide)⟩,
          hbit_ok 3 (by decide)⟩, hbit_ok 4 (by decide)⟩, hbit_ok 5 (by decide)⟩,
          hbit_ok 6 (by decide)⟩, hbit_ok 7 (by decide)⟩, hbit_ok 8 (by decide)⟩, hbit_ok 9 (by decide)⟩
  have hb_rc : encode12 B ∈ rowCands allowSz degCap row.blocks := by
    unfold rowCands
    rw [List.mem_flatMap]
    refine ⟨B.card, hBallow, ?_⟩
    rw [if_pos (by simp [hb_le_min, hex_le30])]
    exact List.mem_filter.mpr ⟨hb_in_cand, by simp [hb_qfits, hb_dfits]⟩
  obtain ⟨code, hcode⟩ := checkExts_mem rowsCount tree row.blocks (rowCands allowSz degCap row.blocks) row.exts hrow.2 (encode12 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 40) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv12 code hmask_eq
        have hdst_row := hall (code >>> 40) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 1024 := hdst_row.1.1.1
        refine ⟨code >>> 40, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf12, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode12 B) hbm_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 4096))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode12 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 1024 < 4096)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 4096))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · rw [hAB]
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 4096)),
              permuteMBits_eq code (encode12 B) hbm_lt,
              encode12_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 4096)),
              permuteMBits_eq code u hu_lt,
              encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 1024 < 4096))]
      · contradiction
  · contradiction

theorem reaches_descending_from_seed {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    (J : Finset (Finset (Fin 12))) (J0 : Finset (Finset (Fin 12)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf12 seedBlocks = J0)
    (hJ0_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J, B.card ≤ 5)
    (hallow : ∀ B ∈ J \ J0, B.card ∈ allowSz)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 10)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1)
    (hsumEx : ∑ B ∈ J, (B.card.choose 2 - 1) ≤ 30)
    (hdeg : 10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 10 → (g x).val < 10) ∧
      stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 12))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J, B.card ≤ 5) →
      (∀ B ∈ J \ J0, B.card ∈ allowSz) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 10) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      (∑ B ∈ J, (B.card.choose 2 - 1) ≤ 30) →
      (10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 12 ≃ Fin 12),
        (∀ x : Fin 12, x.val < 10 → (g x).val < 10) ∧
        stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hJ0_ge hlarge hmax hallow hdom hlin hsumEx hdeg
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]; ext X; simp
  | succ k ih =>
    intro J hk hsub hge hlarge hmax hallow hdom hlin hsumEx hdeg
    have hne_sd : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hBsd, hBmin_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne_sd
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hBsd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hBsd).2
    let J' := J.erase B
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    have hJ0_sub' : J0 ⊆ J' := fun U hU => Finset.mem_erase.mpr ⟨fun h => hBJ0 (h ▸ hU), hsub hU⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext X; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by
      rw [hsd_eq, Finset.card_erase_of_mem hBsd, hk]; omega
    have hsumEx' : ∑ U ∈ J', (U.card.choose 2 - 1) ≤ 30 :=
      (Finset.sum_le_sum_of_subset hJ'_sub).trans hsumEx
    have hdeg' : 10 ≤ degCap ∨ ∀ v : Fin 12, (J'.filter fun U => v ∈ U).card ≤ degCap := by
      rcases hdeg with h10 | hd
      · exact Or.inl h10
      · exact Or.inr fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hJ'_sub)).trans (hd v)
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ := ih J' hk' hJ0_sub'
      (fun X hX U hU => hge X (Finset.mem_sdiff.mpr ⟨hJ'_sub (Finset.mem_sdiff.mp hX).1, (Finset.mem_sdiff.mp hX).2⟩) U hU)
      (fun X hX => hlarge X (hJ'_sub hX))
      (fun X hX => hmax X (hJ'_sub hX))
      (fun X hX => hallow X (Finset.mem_sdiff.mpr ⟨hJ'_sub (Finset.mem_sdiff.mp hX).1, (Finset.mem_sdiff.mp hX).2⟩))
      (fun X hX => hdom X (hJ'_sub hX))
      (fun X hX Y hY hne => hlin X (hJ'_sub hX) Y (hJ'_sub hY) hne)
      hsumEx' hdeg'
    let Bg := B.map g.toEmbedding
    have hBg_card : Bg.card = B.card := Finset.card_map _
    have hBg3 : 3 ≤ Bg.card := by rw [hBg_card]; exact hlarge B hBJ
    have hBgmax : Bg.card ≤ 5 := by rw [hBg_card]; exact hmax B hBJ
    have hBgallow : Bg.card ∈ allowSz := by rw [hBg_card]; exact hallow B hBsd
    have hBgdom : ∀ x ∈ Bg, x.val < 10 := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact hg_dom a (hdom B hBJ a ha)
    have hBgmin : ∀ U ∈ stateOf12 row.blocks, Bg.card ≤ U.card := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      rw [hBg_card, Finset.card_map]
      by_cases hAJ0 : A ∈ J0
      · exact hge B hBsd A hAJ0
      · exact hBmin_sd A (Finset.mem_sdiff.mpr ⟨hJ'_sub hAJ', hAJ0⟩)
    have hU35 : ∀ U ∈ stateOf12 row.blocks, 3 ≤ U.card ∧ U.card ≤ 5 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      rw [Finset.card_map]; exact ⟨hlarge A (hJ'_sub hAJ'), hmax A (hJ'_sub hAJ')⟩
    have hBgfit : ∀ U ∈ stateOf12 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      have hneBA : B ≠ A := fun heq => (Finset.mem_erase.mp hAJ').1 heq.symm
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B hBJ A (hJ'_sub hAJ') hneBA
    have hBex : (∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1)) + (Bg.card.choose 2 - 1) ≤ 30 := by
      rw [hstate, Finset.sum_image (fun A _ C _ h => Finset.map_injective g.toEmbedding h)]
      have hcongr : ∑ A ∈ J', ((A.map g.toEmbedding).card.choose 2 - 1) = ∑ A ∈ J', (A.card.choose 2 - 1) := by
        apply Finset.sum_congr rfl; intro A _; rw [Finset.card_map]
      rw [hcongr, hBg_card]
      have hadd := Finset.add_sum_erase J (fun A => A.card.choose 2 - 1) hBJ
      change (∑ A ∈ J.erase B, (A.card.choose 2 - 1)) + (B.card.choose 2 - 1) ≤ 30
      omega
    have hBdeg : 10 ≤ degCap ∨ ∀ v ∈ Bg, ((stateOf12 row.blocks).filter fun U => v ∈ U).card < degCap := by
      rcases hdeg with h10 | hd
      · exact Or.inl h10
      · right; intro v hv
        obtain ⟨a, haB, rfl⟩ := Finset.mem_map.mp hv
        have heq_f : (stateOf12 row.blocks).filter (fun U => g a ∈ U) =
            (J'.filter fun A => a ∈ A).image (Finset.map g.toEmbedding) := by
          ext U; rw [hstate]
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨A, hAJ', rfl⟩, hga⟩
            refine ⟨A, ⟨hAJ', ?_⟩, rfl⟩
            obtain ⟨b, hbA, hgb⟩ := Finset.mem_map.mp hga
            exact (g.injective hgb) ▸ hbA
          · rintro ⟨A, ⟨hAJ', haA⟩, rfl⟩
            exact ⟨⟨A, hAJ', rfl⟩, Finset.mem_map.mpr ⟨a, haA, rfl⟩⟩
        simp only [Equiv.coe_toEmbedding]
        rw [heq_f, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding)]
        have hlt_card : (J'.filter fun A => a ∈ A).card < (J.filter fun A => a ∈ A).card := by
          have hmem : B ∈ J.filter (fun A => a ∈ A) := Finset.mem_filter.mpr ⟨hBJ, haB⟩
          have hsub_er : J'.filter (fun A => a ∈ A) = (J.filter fun A => a ∈ A).erase B := by
            ext A; simp only [J', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hsub_er, Finset.card_erase_of_mem hmem]
          have hpos : 0 < (J.filter fun A => a ∈ A).card := Finset.card_pos.mpr ⟨B, hmem⟩
          omega
        exact lt_of_lt_of_le hlt_card (hd a)
    obtain ⟨dest, hdest, dst, hdst, e, he_dom, hdst_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBgmax hBgallow hBgdom hBgmin hU35 hBgfit hBex hBdeg
    refine ⟨dest, hdest, dst, hdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdst_state, hstate]
    ext X
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨Y, rfl | ⟨A, hAJ', rfl⟩, rfl⟩
      · refine ⟨B, hBJ, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
      · refine ⟨A, hJ'_sub hAJ', ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
    · rintro ⟨A, hAJ, rfl⟩
      by_cases hAB : A = B
      · subst hAB; refine ⟨Bg, Or.inl rfl, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩
      · refine ⟨A.map g.toEmbedding, Or.inr ⟨A, Finset.mem_erase.mpr ⟨hAB, hAJ⟩, rfl⟩, ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩

theorem pullback_coloring_12 (L : Finset (Finset (Fin 12))) (e : Fin 12 ≃ Fin 12)
    (hc : ∃ c : ↑(L.image (Finset.map e.toEmbedding)) → Fin 12,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun A => c ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩, fun A B hne hmeet => ?_⟩
  refine hc ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩
    ⟨B.1.map e.toEmbedding, Finset.mem_image_of_mem _ B.2⟩
    (fun h => hne (Subtype.ext (Finset.map_injective e.toEmbedding (Subtype.mk.inj h)))) ?_
  rw [← Finset.map_inter]; exact hmeet.map


theorem map_triple_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c : Fin 12) (ia ib ic mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic)
    (h10 : ia < 10 ∧ ib < 10 ∧ ic < 10) :
    ({a, b, c} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl ha.symm)
    · exact Or.inl (Or.inr hb.symm)
    · exact Or.inr hc.symm
  · rintro ((h | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr rfl), Fin.ext (hc.trans h)⟩

theorem map_quad_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c d : Fin 12) (ia ib ic id mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic) (hd : (e d).val = id)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic ||| 2 ^ id) :
    ({a, b, c, d} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ha.symm))
    · exact Or.inl (Or.inl (Or.inr hb.symm))
    · exact Or.inl (Or.inr hc.symm)
    · exact Or.inr hd.symm
  · rintro (((h | h) | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), Fin.ext (hc.trans h)⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), Fin.ext (hd.trans h)⟩

theorem map_pent_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c d f : Fin 12) (ia ib ic id i_f mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic) (hd : (e d).val = id) (hf : (e f).val = i_f)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic ||| 2 ^ id ||| 2 ^ i_f) :
    ({a, b, c, d, f} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ha.symm)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hb.symm)))
    · exact Or.inl (Or.inl (Or.inr hc.symm))
    · exact Or.inl (Or.inr hd.symm)
    · exact Or.inr hf.symm
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), Fin.ext (hc.trans h)⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Fin.ext (hd.trans h)⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr rfl))), Fin.ext (hf.trans h)⟩


/-- Finish coloring `L` once `L'` (`L` mapped by `e`) contains seed `J0 = stateOf12 seedBlocks`
and all hypotheses of `reaches_descending_from_seed` hold. -/
theorem close_of_seed {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hLcard : 36 ≤ L.card)
    (hm4 : 4 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (e : Fin 12 ≃ Fin 12)
    (he_dom : ∀ x ∈ (L.filter fun b => 3 ≤ b.card).biUnion id, (e x).val < 10)
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hseed_sub : stateOf12 seedBlocks ⊆ (L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card)
    (hseed_ge : ∀ B ∈ ((L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card) \ stateOf12 seedBlocks,
      ∀ U ∈ stateOf12 seedBlocks, B.card ≤ U.card)
    (hallow : ∀ B ∈ ((L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card) \ stateOf12 seedBlocks,
      B.card ∈ allowSz)
    (hdeg : 10 ≤ degCap ∨ ∀ v : Fin 12, ((L.filter fun b => 3 ≤ b.card).filter fun U => v ∈ U).card ≤ degCap) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine pullback_coloring_12 L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter fun b => 3 ≤ b.card
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by subst h; rfl)
    rw [← Finset.map_inter, Finset.card_map]; exact hlin a₀ ha₀ b₀ hb₀ hne₀
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hsize a₀ ha₀
  have hL'_le5 : ∀ a ∈ L', a.card ≤ 5 := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hle5 a₀ ha₀
  have hJ_eq : J = (L.filter fun b => 3 ≤ b.card).image (Finset.map e.toEmbedding) := by
    ext B; simp only [J, L', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, haL, rfl⟩, h3⟩; exact ⟨a, ⟨haL, by simpa using h3⟩, rfl⟩
    · rintro ⟨a, ⟨haL, h3⟩, rfl⟩; exact ⟨⟨a, haL, rfl⟩, by simpa using h3⟩
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_max : ∀ b ∈ J, b.card ≤ 5 := fun b hb => hL'_le5 b (Finset.mem_filter.mp hb).1
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 10 := by
    intro b hb x hx; rw [hJ_eq] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    exact he_dom x₀ (Finset.mem_biUnion.mpr ⟨b₀, hb₀, hx₀⟩)
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL'_lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_ex : ∑ b ∈ J, (b.card.choose 2 - 1) ≤ 30 := by
    rw [hJ_eq, Finset.sum_image (fun a _ b _ h => Finset.map_injective e.toEmbedding h)]
    have hcongr : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), ((a.map e.toEmbedding).card.choose 2 - 1) =
        ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) :=
      Finset.sum_congr rfl (fun a _ => by rw [Finset.card_map])
    rw [hcongr]; exact sum_ex_le_30 L hsize hlin hcov hLcard
  have hJ_deg : 10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap := by
    rcases hdeg with h10 | hd
    · exact Or.inl h10
    · right; intro v
      have heq_f : J.filter (fun U => v ∈ U) =
          ((L.filter fun b => 3 ≤ b.card).filter fun a => e.symm v ∈ a).image (Finset.map e.toEmbedding) := by
        ext U; rw [hJ_eq]; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hv⟩
          obtain ⟨x, hxa, hxe⟩ := Finset.mem_map.mp hv
          have hx : x = e.symm v := by rw [← hxe]; simp
          exact ⟨a, ⟨ha, hx ▸ hxa⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, Finset.mem_map.mpr ⟨e.symm v, hxa, by simp⟩⟩
      rw [heq_f, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact hd (e.symm v)
  obtain ⟨idx, hidx, row, hget, g, _, hstate⟩ :=
    reaches_descending_from_seed hinit_lt hinit_get hall J (stateOf12 seedBlocks)
      hseed_sub rfl hseed_ge hJ_large hJ_max hallow hJ_dom hJ_lin hJ_ex hJ_deg
  have hrow_card : 4 ≤ (stateOf12 row.blocks).card := by
    rw [hstate, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding),
      hJ_eq, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
    exact hm4
  have hrow_w10 : ((stateOf12 row.blocks).biUnion id).card = 10 := by
    have hbi_map : ∀ (S : Finset (Finset (Fin 12))) (φ : Fin 12 ≃ Fin 12),
        (S.image (Finset.map φ.toEmbedding)).biUnion id = (S.biUnion id).map φ.toEmbedding := by
      intro S φ; ext y; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_map, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨x, ⟨A, hA, hxA⟩, rfl⟩
      · rintro ⟨x, ⟨A, hA, hxA⟩, rfl⟩
        exact ⟨A.map φ.toEmbedding, ⟨A, hA, rfl⟩, Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩
    rw [hstate, hbi_map, Finset.card_map, hJ_eq, hbi_map, Finset.card_map]
    exact hw10
  obtain ⟨c, hc⟩ := row_colored hall hidx hget hrow_w10 hrow_card
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible12 (stateOf12 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hL'_size A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin A.val A.property V hVL' hAV
  have hB_elig : eligible12 (stateOf12 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hL'_size B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin B.val B.property V hVL' hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map



private def rowsCount : Nat := 1091

private def subTree_0 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,97,385],0,[0x19876352410,0x19873652410,0x19638752410,0x19368752410,0x25987642310,0x19876325410,0x19873625410,0x19638725410,0x19368725410,0x25987624310,0x19635287410,0x19365287410,0x25984276310,0x19632587410,0x19362587410,0x25982476310,0x25429876310,0x25249876310,0x19876352140,0x19873652140,0x19638752140,0x19368752140,0x25987642130,0x19876325140,0x19873625140,0x19638725140,0x19368725140,0x25987624130,0x19635287140,0x19365287140,0x25984276130,0x19632587140,0x19362587140,0x25982476130,0x25429876130,0x25249876130,0x19635241870,0x19365241870,0x25984231760,0x19632541870,0x19362541870,0x25982431760,0x25429831760,0x25249831760,0x19635214870,0x19365214870,0x25984213760,0x19632514870,0x19362514870,0x25982413760,0x25429813760,0x25249813760,0x25423198760,0x25243198760,0x25421398760,0x25241398760]⟩) (.leaf ⟨[25,42,76,97,131,148,261,274,548,578,896],0x13a2914a76890278015657342736554652441303012,[]⟩)) (.leaf ⟨[22,42,67,76,133,176,265,529,800],0x21ab1a307049863078951982544572667534765430213210,[0x3599628735401,0x2ac5938627401,0x35e6928731450,0x3739682714530,0x3139752864130,0x38c7942836150]⟩)) (.node (.leaf ⟨[21,26,38,41,76,176,193,259,578],0x20b1a3a38469891625584738576174256475365102004321,[0x2729867453120,0x2798976453021,0x2739874653210,0x2729867541320,0x2798976540321,0x2739874562310,0x27e9783614520,0x2859876524310,0x27e9783165420,0x2859876253410,0x2869876543210]⟩) (.leaf ⟨[25,35,44,74,133,146,276,321,518,608],0x1aa375298217392698365846514756547654201033012,[0x3d29648750231,0x3f36948570213,0x3fc6497580231,0x3ee9748365120,0x4029867543210]⟩))) (.node (.node (.leaf ⟨[13,26,49,98,131,321,388,518],0x13b20a192b859a47684760379632453861567546524130210,[0x19c9874635210,0x1359847362510,0x1bf9487362510,0x1be6987352401,0x1689643872510,0x1ca5983762401,0x1595749862301,0x1d06458973210,0x13f9843627510,0x1ab7983526401,0x1b66849725301,0x1bc7469835210,0x1ce5948267301,0x1d17465398210,0x1d36542798310]⟩) (.leaf ⟨[26,41,52,67,76,145,162,261,448,518],0x311a9298a825273697465856417456354650024331102,[0x3b78947651302,0x3d39876543210,0x3b58974605312,0x3cc9876534210,0x3bf8974065312,0x3cd9867345210]⟩)) (.node (.leaf ⟨[19,38,41,74,152,193,261,532,800],0x3a2910a37108249578546354767865067451265013423120,[0x2d29538472610,0x2f27948623501,0x28f9875214630,0x2f29683714520]⟩) (.leaf ⟨[14,49,67,84,133,168,265,274,546,704],0x3b428b179aba963287573654872545646540131231200,[0x3c09487356120,0x4198495736201,0x4126987512403,0x3cf9483157620]⟩)))) (.node (.node (.node (.node (.leaf ⟨[21,26,38,41,67,76,385,642],0x25440a35a31989182708a63245092761876467576301524310,[0x1049874653210,0x1049874562310,0x1059876435210,0xff9867325410,0x1069786543210,0x1067986453201,0x1079863725410,0x1089785642310,0x1087985643201,0x1099876543210,0x1079863274510,0x1089785463210,0x1087985462301,0x1099876452310,0x10a9874653210]⟩) (.leaf ⟨[67,88,100,133,138,176,262,273,296,521,532,546],0x3a61202489b74535b450960498b71929536aa1b180,[0x4419210867543,0x4412910685734,0x4412190734685,0x4412109856473]⟩)) (.leaf ⟨[11,21,44,50,70,152,352,385,577],0x433a9a28917596418056247658752076145653210332140,[0x2f88957624301,0x2fc8594367201,0x2f88957642031,0x2fc8594376021,0x2fd9786450231,0x2fd9786405321,0x3a79867143520]⟩)) (.node (.leaf ⟨[19,28,37,42,70,193,265,642,784],0xa43905872981340867173658174575642065625213032104,[0x2999648753021,0x27c6984750312,0x2939875426310,0x2d49867325410,0x2e59785463210,0x2e97984365201,0x2ed9758362410]⟩) (.leaf ⟨[28,37,42,73,82,145,224,259,388,518],0x1022b1ba98974938758364746516523754654300213210,[0x4159847561230,0x4119876543210,0x3bc9687205431,0x3b68976105432,0x41a9875634210,0x3e59876354210,0x41b9873654210]⟩))) (.node (.node (.leaf ⟨[11,22,37,104,145,321,386,524],0x2103bab360497a18749a345679510682538726546540122013,[0x1595987364201,0x1d36893574210,0x1bd9832765140,0x14c9467821530,0x1e09478316520,0x22d6987423150,0x23b7984623150,0x1ff7469825310,0x2387958362140,0x23c7596281340,0x2329854672310]⟩) (.leaf ⟨[11,21,38,88,168,196,274,289,577,642],0x12210a388a73985987507456476535616524343012210,[0x3d49487651032,0x3de4965871032,0x3d04387659021,0x3f16389452710,0x3b25987324610]⟩)) (.node (.leaf ⟨[28,37,42,70,81,137,259,642,784],0x1329a134a97594867182657854237654564654021030321,[0x32e9548763021,0x3279583760421,0x3446983750421,0x2a89867324510,0x3469863275410,0x2e59683275410,0x3517984365210,0x2e99658273410,0x37e9652874310]⟩) (.leaf ⟨[26,41,52,70,81,133,162,259,328,524,896],0x2312ab3a85946728976458347576565401431210302,[0x4299783261540]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,25,50,67,133,289,580],0x40221aa0935a8419876983560836752437654765416541023210,[0x759538764210,0x5c7946853201,0x808697543201,0x7a9587624130,0x519784361520,0x869867351420,0x907896352410,0x598954761320,0x8b9583761420,0xa79758641320,0xaf7945862130,0xb98795642310,0x998953726410,0x639783625410,0xab9768524310,0xb77965834210,0xb28796524310,0xa89853267410,0xbf8976354210,0xc09653874210,0xc19874653210]⟩) (.leaf ⟨[19,37,70,138,176,193,265,276,524,546,832],0x1b3ab37549a46398657265487456465402321210103,[0x42e8674930251,0x4317863490512]⟩)) (.leaf ⟨[11,37,76,82,145,162,276,296,577],0x10b2a1b0879365a950482684715376476345625430231210,[0x2767983645102,0x37c9784562310,0x3838943756120,0x27b7893620451,0x3708943571620,0x34f8975216430,0x35b9740826531,0x39d9876542310]⟩)) (.node (.leaf ⟨[13,19,38,56,74,84,161,321,386],0,[0x28c9876543210,0x2719783654210,0x2719876352410,0x28c9785642310,0x2909876523410,0x2909785624310,0x26e9873265410,0x2959786253410,0x2959872654310]⟩) (.leaf ⟨[19,37,56,74,84,134,137,290,321,524],0x10332a2b97ba8589642987634755647456542011013032,[0x40b9856723410,0x4088956721034,0x40c9786543210,0x4069873165420,0x3af7983164052,0x3bd8967450213,0x3bd8964752031,0x40d9876543210]⟩))) (.node (.node (.leaf ⟨[14,37,50,67,152,196,265,529],0x2041b3b1989a24a95631587683754376547682565410023021,[0x1b09648752301,0x1c87948625301,0x19a7698532410,0x19b9687524031,0x1ba7698543120,0x1009875360421,0x19f6987241530,0x1a76973851420,0x1b89684713520,0x2049785264310,0x1717985246310,0x2119857462310,0x2168957326410,0x20f6798423510,0x2199875643210,0x21a9857641320]⟩) (.leaf ⟨[11,28,38,81,104,133,146,289,578,772],0x23b291871a46a94538761846524756537651004332201,[0x3e29748651230,0x3c78956740213,0x3b67986205413,0x3e38957264301,0x3e49872645310]⟩)) (.node (.leaf ⟨[28,37,42,70,81,131,265,530,896],0x13214ba27869a8731396547852487659564654023103021,[0x3249863750421,0x2826983741502,0x3248967305412,0x2829687314520,0x2d79874365210,0x3469785463210,0x3467984536201]⟩) (.leaf ⟨[25,38,74,84,131,168,261,304,577,896],0x4a19b2a57421869326781536754876356450342311200,[0x3d16793805421,0x3d16973850241]⟩)))) (.node (.node (.node (.leaf ⟨[14,21,41,50,67,196,385,776],0x32b35b4a1941a067529876094365487538562176510234210,[0x1199835764210,0x12a9587264130,0x13c8976354021,0x1069874631520,0x1399857621340,0x1779684725130,0x1788974635210,0x1799846735120,0x17a9683275410,0x17b8974365210,0x17c9847365210]⟩) (.leaf ⟨[14,50,67,84,152,161,261,521,800],0x2b1ab283a14879365916784258675437654654032103021,[0x35c9528673401,0x3504928563701,0x3056938752140,0x2f38974250631,0x2ad9683750241,0x3a49732856140,0x3997932851640]⟩)) (.node (.leaf ⟨[21,26,44,70,97,131,265,400,546],0xa11a2398287054376923655760484561765654043213210,[0x2ff8967453102,0x3008697453021,0x2ca9853761420,0x2817984562310,0x2e68967451320,0x2b17984625301,0x3019876453210,0x3029786453210]⟩) (.leaf ⟨[13,42,52,70,81,131,152,289,704,770],0x3a12a3891729845587686154476357526454200130132,[0x3ed9837564021,0x4109782651430]⟩))) (.node (.node (.leaf ⟨[22,42,49,67,133,200,268,769],0x322b4198ba43198756a816729375876547654365401021320,[0x1a49536874201,0x1ba8925764301,0x10f9874365021,0x1aa6789254031,0x1b46752984031,0x25f6987521430,0x2119684715230,0x2128974625310,0x1f89637825140,0x2348947635120,0x25a9672184530,0x25b8963274510,0x25c9627184350,0x2688937265410]⟩) (.leaf ⟨[14,19,37,56,84,137,194,290,577,896],0xba3942967218758352658361176457546451203004312,[0x3d29873640512]⟩)) (.node (.leaf ⟨[26,38,41,69,131,148,273,328,608],0x12a105a9795283613986528746734574650465432031021,[0x3599387642510,0x2e69876541032,0x37f9587642130,0x3559857641320,0x35f9528176430,0x3879758624310]⟩) (.leaf ⟨[19,37,56,74,84,134,193,265,290,648,772],0xb2214a73976a3651983528417576565401430342021,[0x42d9348725610,0x42f9783265410]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[19,28,37,42,70,137,321],0,[0x4a9876453210,0x4b9876453210,0x4c9786453210,0x4a9876543120,0x4b9876543120,0x4c9786543120,0x3f9874651320,0x419786541320,0x4d9785426310,0x479867321540,0x4e9687325410,0x4f8976543210,0x509875634120,0x519875643120,0x529876542130,0x539876542130,0x549786543120,0x509875364210,0x519875463210,0x529876452310,0x539876452310,0x549786453210,0x559874653210,0x569876543210]⟩) (.leaf ⟨[19,28,37,74,112,134,193,265,290,648,772],0x132b3a6a49592858973468457275646542010113302,[0x4289467823510]⟩)) (.leaf ⟨[38,41,74,81,133,152,259,532,800],0x32b12b741a8759364a96558628753476514654013302012,[0x36f7928654301,0x2969678542130,0x3509483576120,0x2f59832174650,0x3889631752840,0x38d8934721560]⟩)) (.node (.leaf ⟨[22,25,44,69,74,161,304,386,515],0x80b29aa23971081496564723085641765735654213043210,[0x2998947653120,0x2a58697534021,0x29c8947651320,0x2a28697530412,0x2799863705421,0x28a7985614320,0x2ab7968514320,0x2a87985164320,0x2ac8974653210,0x2ad9786542310]⟩) (.leaf ⟨[22,25,42,76,97,131,261,400,704,800],0x2aa253396417973568645218765756146450143020312,[0x3dc9382765410,0x3dc9837265140]⟩))) (.node (.node (.leaf ⟨[22,37,42,67,140,208,265,529],0x20b1a29083b398a94760586287154367547164565430122310,[0x1bf9748653201,0x1636948735201,0x1947698543210,0x1a69683754021,0x1116983745021,0x1cf7698543120,0x1a87984651320,0x1b79687215430,0x16c9785264310,0x1eb7985246310,0x1f19758462130,0x1f87958346120,0x1f57698453210,0x1ff8975634210,0x2009857643120]⟩) (.leaf ⟨[7,25,44,50,74,84,161,321,386,644],0x430ba95129849875083147754260631766252013532104,[0x3d59786542310,0x3c59785624310,0x3b48972065341,0x3d79876254310]⟩)) (.node (.leaf ⟨[21,38,73,82,138,161,259,268,560],0x2011b94a27a9853964158268375437654745654303010221,[0x31f9843765210,0x2ff9783654201,0x2ff9738564210,0x32a9438726501,0x32a9483276510,0x2c69643872510,0x3309876543210,0x3319684753201,0x3319648573210]⟩) (.leaf ⟨[7,41,74,84,145,162,268,304,577,896],0x433b2aa26559841879426576543876546540121130302,[0x3df5963428701,0x4206987235140,0x41c5893620471]⟩)))) (.node (.node (.node (.leaf ⟨[13,26,38,67,84,145,168,289],0,[0x1299748362510,0x1319867542310,0x1399876543210,0x12c9847632150,0x1348957632140,0x13d9876534120,0x1279784651320,0x1378975640321,0x1469867351420,0xfe9867213450,0x10f9876514320,0x1479876154320,0x1489876534210,0x1499876534210,0x14a9876534210,0x14b9867351420]⟩) (.leaf ⟨[11,28,50,70,133,168,289,336,577],0x2033a29017196a8955784845624675071645653401323210,[0x2ea9528376401,0x2ba8947563201,0x37f8394627501,0x3448976154032,0x35e8594736021,0x3719687430521,0x3aa9867512430,0x3a19876453210]⟩)) (.node (.leaf ⟨[13,26,38,67,84,145,289,552,896],0x32ba21a09178647558730954628165370465465031243210,[0x2929873641520,0x2e09783650421,0x2f79874156230]⟩) (.leaf ⟨[21,26,38,76,97,137,259,448,560,642],0x23128ba31759769835684561476527656541040320321,[0x41e7698543021,0x3f39586270431,0x3ec8547960312]⟩))) (.node (.node (.leaf ⟨[19,28,38,74,97,133,392,769],0x210b19b23a96508476a9853418375576407652465430121320,[0x1b48937654201,0x1bf9582674031,0x1c07983564021,0x2488976451320,0x1589857316240,0x1e89687315240,0x1e97986435120,0x24a9852716340,0x2509682714530,0x2517983625410,0x2526839725140,0x22e8947365120,0x2538942675310]⟩) (.leaf ⟨[21,26,38,73,161,194,259,268,608,656],0xb22194a8a961473854683165576326547650343120021,[0x3b89578326410,0x3b89573824601]⟩)) (.node (.leaf ⟨[13,35,52,70,88,138,273,641,770],0xb31132a8a054794270609858276547651564653042312310,[0x3428439765120,0x2e79487360512,0x2a15978360421,0x36d8965473210,0x3868695347201,0x3857984365201,0x2f28439276510,0x35e8543972601]⟩) (.leaf ⟨[25,35,44,69,74,146,276,385,518,672,832],0x4a2339586a273176459126585164576510340202413,[0x42a8975316204]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[25,42,52,70,131,261,577],0x20110aba239487a8970559864283756137654765436543210120,[0x7a9487625301,0x7c4985726301,0x445394876210,0x7a9847652031,0x7c4895762031,0x445934867120,0x918953762410,0xb68593761240,0xe69548762310,0xe78964752310,0xec8694752130,0xb68953716420,0x918593726140,0xe69458726130,0xec8964725310,0xe78694725130,0xd58953276410,0xd58593267140,0xed9768354210,0xee8976254310,0xee8796245130,0x6d9543876210,0xef9873654210]⟩) (.leaf ⟨[22,25,42,69,140,161,194,259,292,336,560,584],0x133b8ba7692a95583845476765654024121023310,[0x4429647385210]⟩)) (.leaf ⟨[14,69,82,137,164,273,296,515,560],0x351a27ba0509834207186946534726585416765431032210,[0x32f9438672510,0x36f3289574160,0x2ad4893751620,0x39f9521874360,0x38c5931867420,0x2fe3591846720,0x3a23219574680]⟩)) (.node (.leaf ⟨[21,26,35,44,70,176,193,265,770],0x2033bb496a1841a276894539871575623675465102004321,[0x2729768453021,0x29f9867345021,0x2739874561320,0x2859867341520,0x2c39785614320,0x2d39876415320,0x2c59786154320,0x2d49876145320]⟩) (.leaf ⟨[21,38,73,82,138,161,259,268,560,704],0x211a9327895a841572693854467537566454303010221,[0x4109437826510,0x4109482375610]⟩))) (.node (.node (.leaf ⟨[14,19,37,88,193,290,388,521],0x1b2a0329b176a947553876098541875347625465431302210,[0x1415983762410,0x1b35739684210,0x1125976823140,0x1be5973862140,0x18f9658371240,0x2269857216430,0x20a6897432510,0x1847946831250,0x2177598642310,0x2297984361520,0x22f6749385120,0x2309584761320]⟩) (.leaf ⟨[14,25,37,84,104,146,193,259,546,772],0x13002a4982a61837559760981537526754654230143120,[0x3de9756841320,0x3e38976540321,0x3c28697105324,0x3ea9875264310]⟩)) (.node (.leaf ⟨[13,52,70,81,138,161,259,280,546],0x204b13ab279a841836519757852437654564659102033021,[0x2729438765021,0x3428937465021,0x3529387654021,0x27e9874261530,0x34e9784652310,0x3689758623410,0x3409583167420,0x3699642873510,0x36a9856374210,0x36b9786534210,0x3079768452310]⟩) (.leaf ⟨[28,41,50,74,81,100,131,261,392,518,656],0x9aa9721120688340758165234647576531420543210,[0x42a9786453120,0x42b9873645210]⟩)))) (.node (.node (.node (.leaf ⟨[14,21,41,50,131,321,580,896],0x34aa9255431026989231670184765683458765076501214302,[0x1099847365120,0x1419487265130,0x1509875621340,0x1269748631520,0x1559587621430,0x15f5987621340,0x1749853671240,0x1809852617430,0x1849852167430]⟩) (.leaf ⟨[19,37,56,74,84,134,193,265,290,524],0x211a99830a98283760574617454653566250434231210,[0x3c19876524310,0x3c29875642031,0x3c29786540213,0x3ae9874265130,0x3b59876453201,0x3b59784652310,0x3c39876543210]⟩)) (.node (.leaf ⟨[13,19,38,74,148,161,280,321,608],0xba1952479069183402876743652847530765165031232140,[0x2cf9548763210,0x2eb9837564201,0x2eb9385762401,0x2b69586743120,0x2b69857641320,0x3159867524310]⟩) (.leaf ⟨[7,52,74,97,140,145,265,274,546,704],0x321a9a849362176598484751476256537651403200231,[0x3c79482765031,0x3f27389645201,0x4177968501432,0x41b9538147620]⟩))) (.node (.node (.leaf ⟨[25,42,84,97,131,261,518,896],0x5a244112798a9602981754830675376547654365432103012,[0x1619486725310,0x1619482567310,0x1619847652130,0x1619845276130,0x17c9852671430,0x17c9581762340,0x2645892761340,0x17c9857126430,0x17c9586217340,0x2645987216430]⟩) (.leaf ⟨[11,28,70,81,133,168,274,289,546,704],0x34aa019258477930176528365576206541650243132140,[0x3d08496735201,0x3c59672841530,0x3fe7398542601]⟩)) (.node (.leaf ⟨[14,21,35,82,100,152,265,641,800],0x23a19b87a712093685462048656175370645465023143102,[0x3018539742610,0x2eb9538762140,0x3577984650321,0x38e9865713420]⟩) (.leaf ⟨[7,25,42,84,140,193,274,289,548,578,896],0xba32932971476817657846147556265310204403321,[0x42f9583761420,0x42f9857316240]⟩)))))))

private def subTree_1 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,385],0,[0x39875364210,0x49857364210,0x49587364210,0x57986453210,0x49853762410,0x49583762410,0x57984652310,0x69847653210,0x69487653210,0x39875634120,0x49857634120,0x49587634120,0x57986543120,0x49853672140,0x49583672140,0x57984562130,0x69847563120,0x69487563120,0x39876531420,0x49856731420,0x49586731420,0x57985641320,0x49856371240,0x49586371240,0x57985461230,0x69845761320,0x69485761320,0x79876425310,0x89867425310,0x89687425310,0x97986543210,0x89864723510,0x89684723510,0x97985642310,0xa9857643210,0xa9587643210,0x89864273150,0x89684273150,0x97985462130,0xa9857463120,0xa9587463120,0xa9854761320,0xa9584761320]⟩) (.leaf ⟨[26,38,49,69,131,140,265,322,532,608,896],0x12a32b3a68965985426475357475646504312130120,[0x4358954617023]⟩)) (.leaf ⟨[14,49,67,84,146,168,261,521,800],0x2b133a08a47057269157596244816587653654432123100,[0x35e6938752041,0x2e69587621340,0x2ac8493761250,0x38a9754826310,0x3928953724610]⟩)) (.node (.leaf ⟨[22,25,44,69,74,131,289,400,546],0x1402a9a48092179356627545836085641375765130243210,[0x2768967453021,0x27c8697453120,0x2748967451302,0x27b8697450321,0x26e9875316420,0x2857985624301,0x2809863274510,0x2879876452310,0x2889786452310]⟩) (.leaf ⟨[28,37,42,70,81,131,265,416,530,704],0x238a032986a9801657351764476257516451443023210,[0x4028796543021]⟩))) (.node (.node (.leaf ⟨[13,22,42,81,131,289,578,896],0x2b1ab27834a19769738158376524398765456465401230021,[0x1a09874365210,0x1409847365210,0x1aa4987365201,0x1408943756201,0x1aa9483756210,0x1369847632510,0x1c09487632510,0x1c04986723501,0x1c38943762501,0x1cb9483572610,0x1c39847326510,0x1cb4985327601,0x1d28942356710]⟩) (.leaf ⟨[26,44,49,70,73,148,162,259,517,832],0x10a30a2682915371698275845604756537654124330021,[0x3d29867451203,0x3d28967541023]⟩)) (.node (.leaf ⟨[11,38,69,88,140,161,273,530,800],0x3a241278a14705966854951627365087365465021343210,[0x2929842765310,0x2eb9582736401,0x2e88529476310,0x30f9623851470,0x3138943761250]⟩) (.leaf ⟨[25,42,76,112,131,148,261,322,518,545],0x15a291a370906502764826873547453656514043123210,[0x3cc9456870123,0x3cc5948760231,0x3cc4597680312,0x41f4598736021,0x41f9457386210,0x41f5943876102,0x3fa6549873210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[21,26,38,41,76,193,259,642],0x142b03948a3968b71202a87645096537814567536502124310,[0x10b9748563021,0x10c8697543021,0x10b9748650321,0x10c8697450321,0x10d9876435210,0x1009867325410,0x1069687325410,0x10e7986524310,0x10f9785642310,0x1108975642310,0x1119758623410,0x1129876543210,0x10f9785463210,0x1108975463210,0x1119758264310,0x1129876452310,0x1139874653210]⟩) (.leaf ⟨[7,25,42,52,76,146,193,289,322,388,608,648,784],0xb2ab934a8453957835766541650134120221043,[]⟩)) (.leaf ⟨[7,25,42,52,76,146,321,641,800],0x231a39a48970547610875086254756176452653021332140,[0x2f97985642301,0x2f99758624031,0x2f99758630421,0x2f97985603241,0x3a69876154320]⟩)) (.node (.leaf ⟨[22,37,42,67,76,145,265,642,784],0x3a92a972385014086748657165287531564654120341320,[0x29d9637854120,0x29e9875326410,0x2e09864275301,0x2c19685372410,0x2e37984365201,0x2ec9738265410,0x2f29752864310]⟩) (.leaf ⟨[28,38,41,74,81,133,224,259,530,772],0x1321a298ba87397698354746515726544654200313210,[0x4109856471230,0x4168976540321,0x3bd8697305421,0x41a9876524310]⟩))) (.node (.node (.leaf ⟨[14,19,41,98,133,321,532,896],0x1241b33b972a876a96254986a501875407653465403211302,[0x1be9486275130,0x1509784631520,0x15c7958621340,0x1ec9587621340,0x1e19853671420,0x2005893671420,0x20a8957216430,0x1819587216430,0x2279852617430]⟩) (.leaf ⟨[14,25,35,52,69,104,146,385,704,770],0x1a34a54297321679850180736076527646542013534021,[0x3d89873406521]⟩)) (.node (.leaf ⟨[7,41,52,76,82,138,145,290,577],0x12302a4b98ba359873439878756474652564654011021023,[0x3369857643102,0x3368956734120,0x3659876543210,0x31e9876510423,0x31e8975601432,0x34d8974562301,0x34d9875426310,0x3229873265410,0x33d8967235410,0x33d9862753401,0x3799876532410]⟩) (.leaf ⟨[7,41,52,76,82,138,193,273,290,388,536],0x10ba299382a713961548574587456365210434203201,[0x4259875463210,0x42d9857463102,0x42d9584736120]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,25,50,97,131,261,580],0x2390484021b7391a798a80675935762486534716546541230210,[0x729483675210,0x7e7498653201,0x419847635120,0x7a9847365120,0x559857362410,0x879687251430,0x917986251430,0x9b9853761420,0x8f9584761320,0x609548761320,0xa18957642310,0xb08597641230,0x689863517420,0xaa9683517420,0x9c9768524310,0xa38967524310,0xb88697514230,0xad9768245310,0xbf8967245310,0xc28697254130,0xc39653784210,0xc49876543210]⟩) (.leaf ⟨[26,44,49,73,131,148,261,322,546,580,896],0x231aa29168974248165657433776554654032010312,[0x4377641298350]⟩)) (.leaf ⟨[14,35,69,88,145,164,265,530,800],0x1a422198a93579463875576428651473654654023301210,[0x2d79842765310,0x2879682743510,0x3638429675310,0x2759587623140,0x3826928741530,0x3179541863270,0x39d8952736140]⟩)) (.node (.leaf ⟨[13,19,42,52,70,88,161,321,642],0x12ba9435a93885760218073842657631764645012524130,[0x2719876345120,0x28d9876534210,0x28c9876531420,0x28d9785641320,0x2909876513420,0x2939876523410,0x26e8973046512,0x29e9876254310]⟩) (.leaf ⟨[28,42,49,70,73,133,146,259,548,776],0xa2132b783a87649652983548745647456540121310032,[0x4099785623401,0x40c7985614023,0x40e8976254130,0x3be9785164230,0x3bf9768254310,0x3f39865743201,0x40f8976543021]⟩))) (.node (.node (.leaf ⟨[14,21,35,82,193,292,392,521],0x211b9ba89753a947258376183654367547265465402010321,[0x1945936872410,0x1b15489673201,0x1b95983764120,0x1a95739682140,0x10e9786531240,0x1a39874361520,0x17d9857316420,0x2056897435210,0x2107946832510,0x2127598643120,0x21b7984365210,0x21c6749381250,0x21d9584763210]⟩) (.leaf ⟨[14,19,41,88,133,162,276,321,548,578],0x3ab24a178295137698165746525746534650210433021,[0x3da9648751230,0x3d76948571302,0x3e57596840231,0x3e67948625103,0x3e78967354012]⟩)) (.node (.leaf ⟨[35,44,69,82,137,148,266,273,518],0x1025b3a4966a802937415891670645387275465421033120,[0x3499687523410,0x33c7894653102,0x33c7986435012,0x2d99854367120,0x2d99583476210,0x2d89786543102,0x2f69568473120,0x34a9867543021,0x3039687543210,0x2f69654837210,0x3039865734120,0x34a9685734201,0x34b9568734210]⟩) (.leaf ⟨[11,44,50,70,133,152,273,352,577,896],0x20113a09a2783469855467145760872463655402313120,[0x3fd6958713042]⟩)))) (.node (.node (.node (.leaf ⟨[7,25,42,76,97,146,276,385],0,[0x12c9685743210,0x13e9875642310,0x13e9568724310,0x12c9867543120,0x13e9786542130,0x13e9657824130,0x1159658731420,0x1159567831240,0x1159876513420,0x1159785613240,0x1709867532410,0x1779687543210,0x1779756834210,0x1709685732140]⟩) (.leaf ⟨[14,50,69,88,148,161,259,521,800],0x213a1287a95049365806741654675287653654432032110,[0x2f79843756201,0x2ac4892763501,0x2ec4829576301,0x30b9628751430,0x39b9732856140,0x3a17943852160]⟩)) (.node (.leaf ⟨[22,25,37,76,162,193,259,522,784],0x312092a98b173a4076983528064547615654765432012310,[0x2989538764120,0x3036948753012,0x2d57589361402,0x2d89538761402,0x2b09876425310,0x3049785364210,0x3057985463201]⟩) (.leaf ⟨[21,42,82,97,131,140,262,304,521,704],0x32ba89358142476596418653471657656520413213200,[0x41a5967384120,0x3fc9683572401]⟩))) (.node (.node (.leaf ⟨[22,42,49,76,131,321,388,521],0x3b518b241a67a907142870659365487257654365413200321,[0x1aa5983672401,0x1bc5267893401,0x2486978254130,0x1109847630521,0x1a89487620531,0x24e9732816540,0x2656893721540,0x2586839725410,0x2697589614320,0x2169832176540,0x2006893271540,0x1856948273510,0x2396498172530,0x2536731892540]⟩) (.leaf ⟨[11,21,38,56,140,193,274,324,545,578],0x14a3892678a2165739716783254755646542010304321,[0x3cf6798542103,0x3cf7968425310,0x3cf9678254031,0x3fa8973654210]⟩)) (.node (.leaf ⟨[22,42,49,67,76,133,265,656,800],0x21a03a089127459166825357647465387065465431203021,[0x3309648753210,0x3609682714530,0x3609862175430,0x30f9874652130]⟩) (.leaf ⟨[35,44,69,82,134,137,266,273,532,608,896],0x3ba22a5476934589367862547565416510203401312,[0x4319856427130]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[21,26,38,41,67,140,769],0x51b38b2a90924371620863418759457680765273564650113402,[0x419768453201,0x417968453201,0x4c9786453021,0x4c7986453021,0x4c9786540321,0x4c7986540321,0x489876325410,0x579867324150,0x4f9687215430,0x4f6987215430,0x589876542310,0x599786523410,0x597986523410,0x5a9768531240,0x5a7968531240,0x589876453210,0x599786254310,0x597986254310,0x5a9768352140,0x5a7968352140,0x5b9876543210,0x5b8976543210]⟩) (.leaf ⟨[28,37,42,73,82,145,224,259,388,518,776],0x23b2a199a8484767965358465237546514300213210,[0x4279687213540,0x4317896413502]⟩)) (.leaf ⟨[14,25,82,100,131,168,261,304,577],0x14b292ba89a37a985836837543765476245654001132120,[0x3758973254601,0x33b8495736210,0x2729857614032,0x32e7893615042,0x35d8945763120,0x33d9481750362,0x37b8497631250,0x2be8945713620,0x3769261758430,0x3979876543210]⟩)) (.node (.leaf ⟨[14,21,73,82,131,164,280,289,546],0x321a9a98491560287730568471547652563654102324310,[0x2959683754120,0x2968973465201,0x2ab9578643120,0x2a49847652310,0x2a18947625301,0x2a99764832510,0x2ae9876345210,0x2ac9685723410,0x2af9768543210]⟩) (.leaf ⟨[11,44,49,69,88,134,274,385,546,704],0x2130a849a1790625387686215576407536450432142130,[0x3cc6987415023,0x4037469385201,0x3f28597432610,0x3e49683154720]⟩))) (.node (.node (.leaf ⟨[26,35,44,69,134,208,265,529],0x20b109ba725938a34706386591654871547654265423130210,[0x1c49684752301,0x1bd6983745201,0x1197698542310,0x19c9587623041,0x1aa7698542130,0x1937983651240,0x1a87958640321,0x1109687312540,0x16e9785261340,0x1f47985146230,0x1e89758463210,0x1f97958346210,0x1ec7698451320,0x2019875632410,0x2029857643210]⟩) (.leaf ⟨[7,25,42,52,76,146,161,321,578,772],0x4ba2390185943867017456865427160566230215332104,[0x3d69867450321,0x3d68967540312]⟩)) (.node (.leaf ⟨[13,22,74,97,145,162,280,292,515],0x1022b14a9759863a37984158652437654745654303102021,[0x3239843576021,0x2747983465201,0x2747938456210,0x26d6987352401,0x32e7938642501,0x26d6978325410,0x32e7983624510,0x3329865743210,0x2d08932465710,0x3339786543201,0x3339768534210]⟩) (.leaf ⟨[11,22,76,98,133,176,273,296,577,896],0x2312ba517639876549475248165876536544003122301,[0x4217984165032,0x4045478921360]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,38,67,76,137,289,560],0x201134b8a97a38094766574139825507628765346520142103,[0x12a9876543210,0x1328976534201,0x13a8796435201,0x12d9876543120,0x1358976543021,0x13e8796435021,0x1108796541320,0x1079874615320,0x1379784615320,0x14c9876514320,0x1479874165230,0x14d9874653120,0x14e8975643210,0x14f8795436210,0x1509876534210]⟩) (.leaf ⟨[7,42,52,73,82,140,273,641,800],0x21a21985a97093647485457606854187652365041332210,[0x3709658734201,0x2ee9682735041,0x2b97982654031,0x3436987510432,0x3a99875163420,0x39f9761853420]⟩)) (.node (.leaf ⟨[22,25,37,42,67,140,336,385,608],0x1322490a8a94537667452951634870580651765031224103,[0x2879847652310,0x2ae9387624510,0x2ed9587634120,0x2f09587631420,0x2719867215430,0x2f89857614230]⟩) (.leaf ⟨[13,22,42,81,100,152,289,386,515,704],0x2b1a3a392749568475278465376455646540120113302,[0x4147498365021,0x3e49783460521,0x3e17389540612,0x40f6987205431,0x41d5379824601]⟩))) (.node (.node (.leaf ⟨[7,42,52,76,146,193,265,529],0x2013a21398a984583746906574563467058765165241022103,[0x13f9672853401,0x1177962845301,0x1ce6789523401,0x1179726854031,0x13f6927835041,0x1ce7698532041,0x1c97936851420,0x1c99763815240,0x24c9785462130,0x2548975346120,0x2549857364210,0x24c7958426310,0x2559876543210,0x22f9865742130,0x22f8956724310]⟩) (.leaf ⟨[22,37,42,67,76,145,265,386,592,672],0x2ab38423967a452914618765873157656541002341302,[0x3c99485763201,0x3f39478236510,0x3c59573284601]⟩)) (.node (.leaf ⟨[42,49,67,84,134,152,261,521,770],0x10250a368248719573468a16792568504375465431023021,[0x3444798365210,0x2a27493861520,0x3869843257610,0x30e8493267510,0x2f04893276510,0x3848439275601,0x3575849263701,0x2fd8543967201,0x3714832976501]⟩) (.leaf ⟨[25,35,44,69,74,146,276,385,518,704,800],0xba42a92389427783658176557436565410230141302,[0x42b7985426103]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[25,42,84,97,131,261,518],0x2190a643a9b028784710a8352691875637654763546540213120,[0x779486725310,0x779482567310,0x779847652130,0x779845276130,0x689852671430,0x689581762340,0xdb7892651340,0xba9658471320,0xd97958462310,0xec7598461230,0x689857126430,0x689586217340,0xdb7986215430,0xba9564817230,0xec7954816320,0xd97594826130,0xba9657184320,0xd97956284310,0xec7596184230,0xba9561748230,0xec7951648320,0xd97592648130,0xf09876543210]⟩) (.leaf ⟨[25,42,52,67,76,146,161,261,392,518,592,800],0x1b3ab374976a83975564845754625203104221103,[]⟩)) (.leaf ⟨[7,74,81,140,161,265,304,530,548],0x12ab21340809847a36956706546853287651465430321120,[0x2ed9328754610,0x2ed9382574160,0x30f9421873650,0x3a05921876430,0x3a15293617840,0x3a15239167480]⟩)) (.node (.leaf ⟨[13,22,42,81,100,131,152,289,578],0x12a0238019a8469485397805367147562765654014332210,[0x2c39867543120,0x2c38965734102,0x2d59874365210,0x2709782651430,0x2a39876542310,0x2707986215403,0x2a38975624301,0x2d68976254301,0x2d69872645310,0x2d79876543210]⟩) (.leaf ⟨[26,38,49,67,76,133,265,386,592,672],0x132b8ba49363865965482754576427456542010312103,[0x40a9586734021,0x4019457683201,0x4139483276510]⟩))) (.node (.node (.leaf ⟨[7,26,44,81,161,322,388,521],0xb1331028a8095a968394876275634027656741546524201103,[0x1405987362410,0x1b65839672410,0x1405978632140,0x1b65893762140,0x1939854761320,0x22a9587216430,0x1e16987321540,0x2257948621350,0x22e7596823410,0x2257984261530,0x22e7569283140,0x2318954763210]⟩) (.leaf ⟨[14,25,37,82,104,148,193,259,546,772],0xa21a29833476517698154856247356754654301002231,[0x3ed9765841320,0x3ee8976540321,0x3bd8697215403,0x3e59875264310]⟩)) (.node (.leaf ⟨[13,42,49,67,84,134,280,641,770],0x2b3ab2819376a1764598517365487452564654102302301,[0x2f39687354012,0x32d4978365120,0x29f8953760421,0x34c5983760421,0x36c8954276310,0x36d9784253601,0x36e5983276410,0x36f8549273610,0x3088743965201]⟩) (.leaf ⟨[21,26,35,44,112,134,193,265,322,648,772],0x234bba7a48917658963438557376565410021224310,[0x4279437826510,0x4259468273510]⟩)))) (.node (.node (.node (.leaf ⟨[28,37,42,70,81,137,146,259],0,[0x1889638754210,0x1899857643210,0x18a9876543210,0x1889673842510,0x1899865732410,0x18a9857632410,0x1889687325410,0x1899876524310,0x18a9865724310,0x18b9874365210,0x1299876543210,0x18c9876543210,0x1299857632410,0x18c9857632410,0x18d9876543210,0x1299865724310,0x18c9865724310,0x18d9865724310,0x18d9857632410]⟩) (.leaf ⟨[21,26,35,44,70,112,137,321,386,644],0x2038a4591496a082398214617503767654561032524130,[0x3b09872561430,0x3b89876543210,0x3c49785436201,0x3c59876345210]⟩)) (.node (.leaf ⟨[13,22,35,74,145,164,296,336,577],0x1a2933598a4781259846738655276367541465010422301,[0x2ea9738654201,0x2d18937654201,0x3078593742601,0x2be9786453120,0x3007894620531,0x3128947561320,0x2a28976215430,0x3169876453210]⟩) (.leaf ⟨[7,28,41,82,164,200,273,290,577,642],0x23a189273a41956581648475476256537654003132201,[0x3cf9581647032,0x3f15379468102,0x4226495832710,0x4125986317420]⟩))) (.node (.node (.leaf ⟨[7,25,42,84,97,385,642,772],0x3b41241a93853687a85764927635875147654265421020013,[0x1627258936410,0x1627253689410,0x1627529863140,0x1627526398140,0x20e9832671540,0x20e9381762450,0x2665892761340,0x20e9837126540,0x20e9386217450,0x2665987216430]⟩) (.leaf ⟨[7,28,41,82,138,164,273,324,546,577],0x423ba19180704857669452587431763650265023321104,[0x3ea7695841320,0x3ea7968514302,0x3fe9876543021]⟩)) (.node (.leaf ⟨[19,28,38,74,133,176,265,352,577],0x20aa13592798613837652854064076576541645102433210,[0x2f49538764201,0x2f98947635201,0x2af8394762501,0x3058495762031,0x3098796240531,0x32f8957630241,0x3089586702431,0x38e9876543210]⟩) (.leaf ⟨[7,25,42,76,146,161,276,322,548,577,896],0x3ab9a18472376986257254647556465321001433102,[0x4298975436210]⟩)))))))

private def subTree_2 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,38,193,769],0x20446b3911ba971b5828a10736a08b27353978564982765465430021,[0x59863725410,0x59836725410,0x56398725410,0x53698725410,0x67362985410,0x63762985410,0x67326985410,0x63726985410,0x59863752140,0x59836752140,0x56398752140,0x53698752140,0x67362958140,0x63762958140,0x67326958140,0x63726958140,0xb9876542310,0x99863721540,0x99836721540,0x96398721540,0x93698721540,0xc9875362410,0xc9857362410,0xc7598362410,0xc5798362410,0xa7362981540,0xa3762981540,0xa7326981540,0xa3726981540,0xc9875326140,0xc9857326140,0xc7598326140,0xc5798326140,0xa7362918450,0xa3762918450,0xa7326918450,0xa3726918450,0xd9584176320,0xd5984176320,0xd9548176320,0xd5948176320]⟩) (.leaf ⟨[25,35,44,69,82,138,276,385,518,672,832],0xba23399858273172655176475146564514304202013,[]⟩)) (.leaf ⟨[26,38,67,76,133,176,265,529,800],0x123ba186ba4759368951287455762476543654031203210,[0x3779628734501,0x3725928637401,0x3429578613042,0x3346928731450,0x2ad9682713540,0x3149752861340,0x3907951846320]⟩)) (.node (.leaf ⟨[28,37,42,70,73,145,274,416,515],0x132a9348b12874976a84539765182546765653001243210,[0x2778967543120,0x2758697543102,0x2758967541320,0x2778697541302,0x26e9876105432,0x27f6987305421,0x2827985623410,0x2837985264310,0x2888975642310,0x2888795643201]⟩) (.leaf ⟨[28,37,42,70,81,137,259,416,530,704],0x23128a15a739769836584561476527656540140323210,[0x4018697534102,0x3f39583671420,0x3fd8697542301]⟩))) (.node (.node (.leaf ⟨[7,42,52,73,82,140,145,289],0,[0x1969847536210,0x1c18957634210,0x1b29876235410,0x1969874563120,0x1c18975643120,0x1b29867253140,0x1889876521430,0x1898976510432,0x1ac9867351240,0x1ac9876315420,0x18b9876154320,0x19d9876135420,0x19d9867153240,0x1d49876543210,0x1d59876543210,0x1d69876325410,0x1d69867352140]⟩) (.leaf ⟨[28,41,50,74,81,131,164,261,518,832],0xba1392482175974638571742658754656530123043210,[0x3c39857461320,0x3c07958461203,0x3c09758416230,0x3c38957416302]⟩)) (.node (.leaf ⟨[19,38,41,69,74,152,276,641,800],0x24a3918128707a464675359643856087165652031234120,[0x2bb9758623401,0x2766987542130,0x28d9783106542,0x30d7982614530,0x2ee8952174630,0x3189865731420]⟩) (.leaf ⟨[21,42,70,88,137,164,274,289,515,704],0xb41b9a283a79375296547826873545646540123131200,[0x3c39478651032,0x4104965781023,0x3d15389467210,0x3d15398642701,0x3b36987315420]⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,28,37,70,162,193,265,522],0x14b02a3018b923a59765486701836547834567526501421023,[0x10b9835674021,0x10b8936574012,0x1148796543021,0xfe9875462310,0x1079875436210,0x1159687435210,0x1166987435201,0x1169684735210,0x1156984735201,0x1179846735210,0x1178947635201,0x1189876543210,0x1119863475210,0x1118964375201,0x1198976453201,0x1199874653210,0x11a9846573210]⟩) (.leaf ⟨[25,42,52,67,76,133,146,262,289,448,592,672,776],0x569a4b65b37817a9538712074329a0156a1b480,[]⟩)) (.leaf ⟨[14,25,50,100,131,168,261,336,577],0x2b1a8b250a4791368941736523876567045465132430201,[0x30b8495726301,0x2959857614032,0x29d8794615032,0x3578957462031,0x30c8496731250,0x2fd8957403621,0x3a88495136270,0x39c9876543210]⟩)) (.node (.leaf ⟨[7,25,42,52,76,82,161,321,896],0x412953aa3946957020861087455163787326764012524130,[0x27d9872165430]⟩) (.leaf ⟨[26,35,44,81,133,194,265,276,518,608],0x1a2394958a17946382465386155747656520314203210,[0x4116947581302,0x3be9857406213,0x41a6945718203,0x3e69658374120,0x41c9768543120]⟩))) (.node (.node (.leaf ⟨[26,44,49,67,133,324,386,521],0x1b510a28ba569378418947032865437657625465433210201,[0x1144965873210,0x1135978362410,0x1135987632140,0x18f9632870541,0x1ef9824716530,0x17c6983712450,0x20e6948712530,0x21d7589621430,0x1ef9842176350,0x20e6984172350,0x17c6938172540,0x21d7598261340,0x23d6721985430]⟩) (.leaf ⟨[25,42,52,67,76,133,146,262,289,448],0,[0x3bc9846753102,0x3bc9486573120,0x3bc9864735012,0x3bc9468537210,0x3bc9684375021,0x3bc9648357201]⟩)) (.node (.leaf ⟨[11,44,49,69,82,134,280,385,546],0x10224aab9ba8379376489357854237654568654101201203,[0x3217986425013,0x34e9687453120,0x2c59853760421,0x3657893451602,0x2b88957462301,0x3529867324501,0x3239854276310,0x33d9783145620,0x3589875346201,0x37a9786523410]⟩) (.leaf ⟨[26,44,49,67,84,137,162,262,328,517,656],0x4a139218a2763957198657286575364501424330201,[0x4258974125630,0x42e9876534201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,67,145,289,448],0,[0x809827635410,0x809287364510,0x529784265130,0x859748265130,0x939786354210,0xa49873645210,0xb39836745210,0xba9387645210,0x529874621530,0x859478621530,0x939876532410,0xa49783462510,0xba9837462510,0xb39386472510,0x5d9874216530,0xbc9876325410,0xc09653827410,0xc39365728410,0xc09563284710,0xc39635274810]⟩) (.leaf ⟨[25,42,84,97,131,140,261,274,548,578,896],0xba13422973516798264871456436575654302010123,[0x4349472861530,0x4349748216350]⟩)) (.leaf ⟨[14,49,67,84,137,162,261,536,800],0x1b2ab18459317a263875936457652487654654023300211,[0x2749587624310,0x35d6938752041,0x2a38973250641,0x2889682741350,0x3669628714350,0x3959632785410,0x3988952743610]⟩)) (.node (.leaf ⟨[22,25,35,44,69,112,138,385,770],0x20a49543a783110278986278356031756764654102524310,[0x27a9847563120,0x2959786450321,0x29e8976450321,0x28f9867413520,0x2919867143520,0x2c19876534210]⟩) (.leaf ⟨[19,37,56,74,84,140,162,193,262,521],0x10223a3b89ba7889672983644757455646541001213032,[0x4069827615304,0x4068926713540,0x40e8976541032,0x4069861274305,0x4068962173450,0x40e8967451302,0x40e9864753120,0x40e9846573210]⟩))) (.node (.node (.leaf ⟨[11,38,49,76,146,193,261,536],0x1b20b33a612987439876a46598452875437615465402021103,[0x12e9683754210,0x1b58962743501,0x1cc8769524310,0x1b88936754120,0x1378947250631,0x1359687251340,0x1179627851430,0x1c89762815430,0x1df9784265130,0x2138974253610,0x1db9738256410,0x1e68947235610,0x2159867534210,0x21e9875641230,0x21b9857623410]⟩) (.leaf ⟨[13,26,49,104,131,148,262,321,548,578],0xb23a65198247a91618356875427354656541002433201,[0x3c59547861320,0x3cf7948650213,0x3e56495780312,0x3bb5498706132,0x3e89648257130,0x3e97549836210]⟩)) (.node (.leaf ⟨[19,28,38,69,138,161,265,578,772],0x3bba2189128793756a92365478541874564654102033201,[0x3219875460321,0x33c5879460213,0x2d38975436201,0x3459678534120,0x34c6987435012,0x34d9865734201,0x2e77695834012,0x2f39658743120,0x34e6958734102,0x3068594376120,0x34f9654873210]⟩) (.leaf ⟨[14,19,52,98,133,168,265,336,577,896],0x21001a39a2683759847465145760872463655432011203,[0x3ec5478912360]⟩)))) (.node (.node (.node (.leaf ⟨[13,19,38,74,97,148,280,641],0x23319b28ab8279a1767945264735485638764516500141032,[0x1169658734201,0x11b9785642301,0x13d9783654021,0x12d7983654021,0x1629867534021,0x1349867451230,0x1357986351420,0x1688976315240,0x16b7982615430,0x1719867435120,0x1789876543210,0x17d9865743210,0x17e9875642310]⟩) (.leaf ⟨[25,38,67,104,133,176,266,532,769],0x125ba306945072a84798261743816587653465342123100,[0x3575839647210,0x3578593674120,0x2fd5829631470,0x2fd8592613740,0x3929641572830,0x3926914527380]⟩)) (.node (.leaf ⟨[14,19,37,73,148,162,280,578,769],0x23b91a97a84391827854163476547635625765100422031,[0x2b17694853120,0x2ff4897361520,0x3066957830412,0x2de9876415302,0x2df6879415302,0x3078593472610,0x3089675832401]⟩) (.leaf ⟨[21,44,70,73,131,176,266,289,530,704],0x123185b49a5a974287184625473686357650420313210,[0x3dc9437685021,0x41c8495763021,0x4119483726510]⟩))) (.node (.node (.leaf ⟨[26,44,49,70,131,321,388,521],0x2bb205183a67194765a376409852487157654365433102201,[0x1639386275401,0x1136987352401,0x1675276983401,0x2455978632140,0x1a59642870531,0x1f19742836510,0x21a6984723510,0x1866948723510,0x21d6498712530,0x2429731286540,0x2646893271540,0x2666839271540,0x2676498271350,0x2447632985410]⟩) (.leaf ⟨[7,25,42,52,140,193,274,324,545,578],0x1a295a387489146772456347658725616533010203214,[0x3ce6798541203,0x3ce7968415320,0x3ce9678154032,0x3fb9876543210]⟩)) (.node (.leaf ⟨[22,42,49,67,76,133,265,672,784],0x244ba281a89759363865936548735476524657100123210,[0x3399648753210,0x3269687254130,0x3269867521430,0x2aa9863715240,0x2aa9683172540,0x3109874652130]⟩) (.leaf ⟨[11,21,38,56,76,146,193,289,322,644,776],0x132ba479a8327658965278357465446502310114032,[0x42e8962705413,0x4319682174530]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,21,35,73,82,164,385],0,[0x429837456210,0x439875643210,0x4a9682754130,0x4c8973654021,0x5c9857364120,0x479876431520,0x509856721340,0x529685731420,0x598975643210,0x5d9658372140,0x5e8976453120,0x5f9847563120,0x609875643210,0x619876425130,0x628976435210,0x639847536120,0x649875634210,0x659874256310,0x668974365210,0x679857364120,0x689843765210,0x699873654210]⟩) (.leaf ⟨[21,42,70,97,137,146,280,292,448,515,524],0x2b129a389a484753965268357475646513034121200,[0x4296798413052,0x4346985723401,0x4346958274310]⟩)) (.leaf ⟨[14,19,69,98,137,176,276,552,769],0x14b25b682a847a933856936548792576354654021011320,[0x37a9528736401,0x3544928563701,0x3334829753061,0x29f9874610532,0x3518593761240,0x2bd5892617430,0x3989642837150,0x3996941582730]⟩)) (.node (.leaf ⟨[21,26,38,41,76,193,259,642,784],0x124baa249380091876756428075348615675365302124310,[0x29b9648753012,0x2989648750321,0x29e9786314520,0x2739847326510,0x2aa9785463210,0x2ad7985462310,0x2ae9738264510]⟩) (.leaf ⟨[11,37,56,76,81,134,274,385,546,704],0x213048ba91770265897458261376506534650431224310,[0x3cd7986514023,0x4048369574102,0x3f07698340521,0x3e89683145720]⟩))) (.node (.node (.leaf ⟨[22,25,35,69,138,224,268,769],0x412b13983a67b276a92461598a53870547650465431022103,[0x19e9584763201,0x1a96794853201,0x1947698453021,0x1aa7648952031,0x1cf7689450321,0x1197684950231,0x1d89687514230,0x1f67698514320,0x14f9685723140,0x1ed7695824130,0x1e39658721430,0x1fb7659832410]⟩) (.leaf ⟨[13,22,35,56,100,138,145,321,578,896],0x14aa325897928713861007264705466455630124335021,[]⟩)) (.node (.leaf ⟨[21,26,38,73,161,194,259,524,784],0x1221ba96397853876a83549745186542745654033120021,[0x32b7694853012,0x29b9538764102,0x32b7698450321,0x29b9537861420,0x3269874326510,0x2d29782364510,0x3347984562310]⟩) (.leaf ⟨[11,38,76,82,133,176,273,296,577,896],0xa5132a517692843977463568154872654654302100231,[0x3fd5963827041,0x3e94573910862]⟩)))) (.node (.node (.node (.leaf ⟨[22,25,35,44,74,133,321,400],0,[0x1329857634210,0x13b9586723410,0x1019875643120,0x1119578624130,0x1359857641230,0x13f9587641320,0x1209876314520,0x1389867514230,0x14c9875613420,0x1489875461320,0x14d9876542310,0x1519867543120,0x1529687543120,0x1539865742310]⟩) (.leaf ⟨[11,21,38,76,146,296,321,560,641],0x31ab93210a09848759264742650674587651653402133210,[0x37e4985736201,0x37f4589237601,0x37e9458763021,0x37f5498273061,0x3ab9876154320]⟩)) (.node (.leaf ⟨[22,25,37,42,140,193,259,336,608],0x123ba9948039825667453581270574670615465013234102,[0x2889847652310,0x2db9587634120,0x2dd9587631420,0x28c9857214360,0x2f99857613240,0x2f49548172630,0x2fa9768543120]⟩) (.leaf ⟨[14,19,56,97,133,162,276,322,521,580],0x2bb2943871a6a95374625386548745646543101102032,[0x3b68953671420,0x4189648752301,0x3cb9852617304,0x4187958624130,0x41f7896354201,0x4209863745201]⟩))) (.node (.node (.leaf ⟨[13,26,35,70,145,164,328,769],0x21b21b983a87a375689365498452576417653465401022103,[0x1c49528764301,0x1c57938654201,0x1689576824031,0x1c37958624031,0x1af6978350421,0x1b67928651430,0x24a9876425310,0x2099678214530,0x20a7968325410,0x2567694832510,0x2578965374210,0x2589854763120]⟩) (.leaf ⟨[21,42,82,97,131,140,262,265,560,704],0x3a215a399488274796518753476155646520143213200,[0x3d79437826501,0x3d79437285610]⟩)) (.node (.leaf ⟨[19,28,37,74,162,193,262,521,784],0x13ba2978819392847785263476547635564651022410013,[0x3416794853021,0x34a6948753021,0x3417698450312,0x34a9647850312,0x2de9874326510,0x37e9784365201,0x37e7983462510]⟩) (.leaf ⟨[22,35,56,81,100,133,138,265,322,524,896],0x3a29a11286831659875264557375646542013043021,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,112,385,642],0x203b12a41b7825a9479863587569213987654765436541003120,[0x789487265310,0x789482763510,0x8b9847625130,0x9a9587624130,0xd26987524130,0x9b9842675130,0x9c9582674130,0xdd7982564130,0xef6549873210,0x8b9846721530,0x9a9586721430,0xd26985721430,0x9b9846271530,0x9c9586271430,0xdd7985261430,0xef6548972310,0xf19876425310,0xf29875236410,0xf29872534610]⟩) (.leaf ⟨[22,41,74,81,100,131,152,261,290,524,672,784],0x3bb3a165a64394895285475765654201104221033,[0x4429471568320]⟩)) (.leaf ⟨[7,73,84,138,161,273,290,524,560],0x2315b80a64a3705946197802567861367245465041323210,[0x2fd4982765301,0x2f89328675140,0x3879214576830,0x3a15941863270,0x3a25492617380,0x38e5219476830]⟩)) (.node (.leaf ⟨[14,25,37,67,84,146,296,385,546],0x3209241a901876a945583608475275613675465103243210,[0x2768947635201,0x2a49687453120,0x28c9863741520,0x2d37984651302,0x2d88739452610,0x2a59687523410,0x2d99864257310,0x2da9875634201,0x2db9786543210]⟩) (.leaf ⟨[13,22,42,81,161,194,280,352,388,515],0x1022b13a9598a379854184652674357564653043120021,[0x3bb9845376201,0x3bb9843567210,0x4129862543710,0x3bb9827653401,0x4129874325610,0x3bb9826735410]⟩))) (.node (.node (.leaf ⟨[21,26,38,67,161,328,388,521],0x122b6b393a8459076a1736549851875247645065431021320,[0x1956928574310,0x1676497852301,0x1b15893764120,0x14e9874316520,0x1f19578216430,0x1de6978325410,0x1eb9843716520,0x15d6894713520,0x2237948615320,0x22e6597812430,0x2236983274510,0x2308579364210,0x2326942873510]⟩) (.leaf ⟨[13,26,49,104,134,193,259,324,532,546],0x2312991873a7a96448561846355727656541040230321,[0x3d79546870321,0x3e36958740312,0x3ee6598740213,0x3d39547826130,0x3eb9547286310,0x3ec7548936021]⟩)) (.node (.leaf ⟨[19,28,38,74,97,137,176,261,770],0x12244b979a836a936785928375437654568654011201203,[0x3259874653120,0x32b9874653120,0x3459867534120,0x31e9687251430,0x3218976140532,0x3369783516420,0x3658975314620,0x3699875362410,0x36c9876342510]⟩) (.leaf ⟨[19,44,69,74,148,161,280,290,448,518,521],0x213a9a4889512769863573547556165243041322100,[0x4259872106543,0x4296987523410,0x42a6974812053,0x42a6974185320]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,38,73,161,194,259,524],0x201109ba26397853876a862354974508654174565433012210,[0x18e9583764201,0x10b9638574201,0x18e9587362410,0x10b9635872410,0x18c9874326510,0x12a9678325410,0x18f6978435210,0x12a9673824501,0x18f6974832501,0x1909837625410,0x1918957624310,0x1929876543210,0x12f9862374510,0x1938973562410,0x1949876453210,0x1949874652301,0x1959847653210]⟩) (.leaf ⟨[22,25,35,44,112,138,193,261,322,644],0x103ab99a42486971382465581263757564652301004231,[0x3b79873562401,0x3b19876542310,0x3bc9537826410,0x3c69786425310,0x3c19548276310,0x3c79786345201]⟩)) (.node (.leaf ⟨[13,38,49,74,131,148,280,321,608],0x321a4a19094663752985587247516387650465023431120,[0x27c9876524301,0x30a9385672410,0x2bc9587642130,0x2719847260531,0x3129857641320,0x2ea9428167350,0x3179857642130]⟩) (.leaf ⟨[22,37,42,76,81,137,259,400,608,642],0x2a12983a1853976983574561476525646541043023210,[0x4049478653120,0x41a7985630421,0x3ec8459671302]⟩))) (.node (.node (.leaf ⟨[11,21,44,82,97,385,642,772],0x3b5ab11284729674a85361937256476358765465412030021,[0x1b49386275410,0x1b49832657140,0x1ed9836712540,0x1ed9387621450,0x2575986721430,0x1ee9832761540,0x20d9382671450,0x2584982761530,0x20d9836217540,0x1ee9387216450,0x2584897216350]⟩) (.leaf ⟨[7,28,74,97,145,164,265,274,546,704],0x2a19023a74951860376586450576137526450343412120,[0x3d79582764130,0x3fb8497653120]⟩)) (.node (.leaf ⟨[13,22,42,67,100,152,273,641,800],0x5a213ba42968031790756845716835207465465012343210,[0x3029648723501,0x2ef9658723041,0x2f59683750421,0x2f87983650421,0x32f7984605231,0x38d9765814230]⟩) (.leaf ⟨[7,25,42,84,140,193,274,292,545,578,896],0x3bb4a31a69275297647845287546565320101413302,[0x4329573860124,0x4329847216053]⟩)))))))

private def subTree_3 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,67,385],0,[0xe9867543210,0xe9687543210,0xf9874365210,0x109867254130,0x109687254130,0x117986354210,0x129875634210,0x129785634210,0x137986534210,0x149867534210,0x149687534210,0xf9874632510,0x109867521430,0x109687521430,0x117986532410,0x129875362410,0x129785362410,0x137986352410,0x149867352410,0x149687352410,0x129875426310,0x129785426310,0x137986425310,0x149867425310,0x149687425310,0x129875243610,0x129785243610,0x137986243510,0x149867243510,0x149687243510,0x159876543210,0x159786543210]⟩) (.leaf ⟨[35,44,69,82,137,148,266,273,518,704,800],0xba32138290817698127405645667556354241023130,[0x4365876923104]⟩)) (.leaf ⟨[13,19,38,74,148,193,280,289,608],0x1032baa4973a589642865987345763476542654210011032,[0x3379548763210,0x3639835764201,0x3639387562401,0x32a9582764130,0x3649587643120,0x32a9857261430,0x3649856741320,0x3939876542130]⟩)) (.node (.leaf ⟨[28,37,42,70,73,131,273,530,896],0x421aa921807840756984535376175642675365312043210,[0x27d9875426310,0x2819867305421,0x2819863704521,0x2849875463210,0x2869785463210,0x2867984563201]⟩) (.leaf ⟨[35,44,74,81,133,146,265,276,518,608],0x26aa915108306795238326047654851757654303421210,[0x3f66897531402,0x3f46947581302,0x3e39648375120,0x3ff9753846210,0x4039768543210]⟩))) (.node (.node (.leaf ⟨[19,28,38,74,97,133,265,560],0x1420432b81ba987a9735896283654375647615465702010213,[0x1979876543210,0x1ae8976435201,0x1c28796432501,0x18c9784653120,0x19d7983456021,0x1a38796534120,0x1899876251430,0x1b78976541320,0x1c18973516420,0x1348793514620,0x1169876514230,0x1a49876154230,0x1d79784652310,0x1d88975346210,0x1d98795342610,0x1da9876534120]⟩) (.leaf ⟨[13,22,42,49,88,131,164,321,578,772],0x4a39a89105240183770652154763866742652015334210,[0x3c59867450321,0x3c47958461302,0x3c49758416320,0x3c58967405312]⟩)) (.node (.leaf ⟨[38,41,69,74,131,152,273,532,800],0x3b5a2154a26189475793683274736518765654012034012,[0x29b9687542130,0x30a9528637140,0x2e79873215460,0x2949842175630,0x3109632751840,0x3148943761520]⟩) (.leaf ⟨[44,49,69,74,131,148,265,274,546,704],0x23a189251a73946548168473557626547654030012321,[0x4249578643210,0x4176987420513,0x3cc9483165720,0x3ce9438157620]⟩)))) (.node (.node (.node (.leaf ⟨[14,21,41,50,67,196,385,770],0x32b3ab481941a086569723094871654865327576510234210,[0xfb9487365120,0x10c7986354012,0x1089875632410,0x10f9857632410,0x1019587632410,0x1126798532401,0x1169563782410,0x11b8974653210,0x11c9845763210,0x1159563728410,0x11b7984526301,0x11d9845736210,0x1179583267410,0x11e8974356210,0x11f9847356210]⟩) (.leaf ⟨[14,37,50,67,84,152,265,641,800],0x2bbaa471250891678971734653865267045465312043201,[0x30a9538672401,0x3049648752031,0x29e9785160432,0x3567984650231,0x2fb8962157430,0x39c9864752130]⟩)) (.node (.leaf ⟨[19,28,37,42,70,176,193,265,832],0x302ab94378a5192678453698151574627635465102004321,[0x2c69857264310,0x2e09867245301,0x2c69857624130,0x2e09867425031,0x2869867321540]⟩) (.leaf ⟨[28,41,50,67,133,138,273,324,518,608],0x1321952873a6a96198542746358754656540240031321,[0x4178597642310,0x3b69854706321,0x3cc7958614302,0x41b9768354210,0x41c9856743210]⟩))) (.node (.node (.leaf ⟨[22,35,69,104,137,273,386,524],0x1b52a439ba2072187689604598b1376547635465401323102,[0x1d06982574310,0x13a9836275140,0x1119387265140,0x1539738416520,0x21c7896324150,0x1df9723816540,0x22f7893624150,0x2017649815320,0x23c7836192540,0x21f9378265410,0x23d7832691450,0x23a9581674230]⟩) (.leaf ⟨[11,22,44,69,88,145,162,289,322,644],0x203a199b41a26748539761586328756544651023043021,[0x3c19738651420,0x3e29875643201,0x3c28967215340,0x3c69875634210,0x3ca9873265401]⟩)) (.node (.leaf ⟨[19,28,38,74,97,133,265,642,784],0x2b3a428b9576a1763987258735473654564654102101203,[0x3279684753021,0x32e6983754012,0x3249857460321,0x33e6987350412,0x2d48957426301,0x3658954726310,0x35a9758364210,0x3809753862410]⟩) (.leaf ⟨[19,37,56,74,84,134,193,265,290,524,896],0xba41391276276159827683574556465301324230401,[0x4269874265130]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,67,145,289,704],0x12bb01a239a45987676385083576243876514076546540213120,[0x759428637510,0x819687452310,0x549874365120,0x879847365120,0x947986354210,0x9a9483756120,0xac9538746120,0xbb9687534210,0x539874621530,0x889687531420,0x927956813420,0x649583471620,0xad9538471620,0xb49687352410,0x849874316520,0xbd8976325410,0x9d9583716420,0xc49687524310]⟩) (.leaf ⟨[21,42,67,146,164,200,280,289,324,518,521],0x4b3a8b375a439156296547887456465412120201033,[0x42d9782106543,0x42f6789105432,0x4346781903524,0x4346871095342,0x4407456892310]⟩)) (.leaf ⟨[11,38,76,81,146,161,261,536,800],0x1321ba8439780a469275856134865067254765043231210,[0x2cd9483675210,0x2f96982743501,0x3057938654021,0x36e9628751430,0x39e9742865310,0x39f8954723610]⟩)) (.node (.leaf ⟨[21,26,38,41,67,76,176,385,704],0x342a13958a47098269573168042716308756546021513420,[0x28e9876543210,0x2949876453120,0x2949876541320,0x2959872603541,0x2c19876413520,0x2959872065341,0x2c19876145320]⟩) (.leaf ⟨[25,42,52,67,76,133,146,289,448,518],0x122b3ba99388974538674475627455646540011312230,[0x4098946751203,0x40f9876543120,0x4098964715023,0x40f9867534210,0x3b68974365012,0x3b68947356102]⟩))) (.node (.node (.leaf ⟨[21,26,38,67,161,324,392,521],0x403b282b91a48a913798563248765367547165465421003201,[0x1955938762410,0x1cd6497853201,0x1cd6938574120,0x1b79874361520,0x1449874326510,0x1e89587216430,0x1dc6987325410,0x2049843716520,0x1786893715420,0x1fd6948713520,0x2176597813420,0x1f76984275310,0x21d8597364210,0x21f8952764310]⟩) (.leaf ⟨[13,26,38,81,104,131,148,289,578,772],0x23123198ba46894598671547627536754650134002231,[0x3e29857640321,0x3c68956741302,0x3b57986205413,0x3e68957264301,0x3e89872654310]⟩)) (.node (.leaf ⟨[13,26,38,84,97,145,296,386,515],0x31279ba2198374875945618346572654564654010320321,[0x32c7948635210,0x34c7698453102,0x2d99875630421,0x34d7896451320,0x29b7839452601,0x3216987215430,0x2b28679523401,0x34a7849263510,0x3508976534210,0x3519786453210]⟩) (.leaf ⟨[25,38,74,84,131,176,261,296,577,896],0x12b44b9a67a8953985837557634765346540312211200,[0x4139378615402,0x3c95963817402,0x4139738651042,0x3c95693871042]⟩)))) (.node (.node (.node (.leaf ⟨[11,37,50,70,140,193,273,536],0x243319a0289a10598436756364752876540876516502412103,[0x12e9726854310,0x13f8936754201,0x1669786534210,0x11d9876543120,0x1079875261430,0x13e9678251430,0x13f9762851340,0x1699784256310,0x16c8974365210,0x17a9847365120,0x17f8957364120,0x1809876524310,0x1799875643210,0x1819857641230]⟩) (.leaf ⟨[14,81,98,148,161,259,296,517,536],0x25a390049818457b01a52691264763583654765324131200,[0x3563948756210,0x3569384576120,0x3ab8932541670,0x2fe9421378650,0x2fe4912738560,0x3914192675830,0x3911429765380]⟩)) (.node (.leaf ⟨[13,52,74,81,134,161,259,280,546],0x31a2935048a1807946508268571372654675465041233210,[0x2959483765021,0x3038973465021,0x3069378654021,0x2b29847562310,0x3099748526310,0x2f69483165720,0x2f49642873510,0x30a9856374210,0x2fc9786532410,0x3049768453210]⟩) (.leaf ⟨[22,42,49,67,76,133,336,386,521,672],0x14b383b9a64a953287672654875245696542310012103,[0x4109675348102,0x41e9764853201,0x3bd8947632510]⟩))) (.node (.node (.leaf ⟨[22,35,69,104,138,273,388,521],0x1b02b1a35029879a7428946515860763543765465420313102,[0x1119482765301,0x1415982673401,0x1ab6279854301,0x1645986274130,0x24c9748326510,0x21e6897324510,0x2429754816320,0x2106893714520,0x2617649825310,0x2446947382510,0x21f6497183520,0x2537953681420,0x2327391865240]⟩) (.leaf ⟨[14,19,41,52,69,152,322,385,546,704],0x3aa949882218577325614765576136544651023004312,[0x3db8497365102,0x3fa9378542610,0x3fb8679423510]⟩)) (.node (.leaf ⟨[7,28,42,82,100,137,273,416,577],0x302a19ba8297618390456847507563267541465102343210,[0x3118974652301,0x2b58794625301,0x3128974652031,0x30d8794625031,0x2809681730542,0x3568795641320,0x2a87895206431,0x32f8975614320]⟩) (.leaf ⟨[13,19,42,88,97,148,194,292,385,518,776],0x2113a4732879a658956158247576565340021340321,[0x42e6897014235,0x4366749185203]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,21,41,50,67,196,769],0x3122bb034a9480a9725617380948672548653875167650134120,[0x439876534201,0x438976534201,0x4b8697254130,0x4b6897254130,0x489874631520,0x589876532410,0x538697531420,0x536897531420,0x5e9784561320,0x5e7984561320,0x6a9876543210,0x6a8976543210,0x629784526310,0x627984526310,0x6b9876534210,0x6b8976534210,0x669783256410,0x667983256410,0x6c9876345210,0x6c8976345210]⟩) (.leaf ⟨[11,28,38,81,104,133,194,274,289,648,772],0xb21ba363a8549759864387456474565431020221103,[0x43d9857314620,0x4358697015432]⟩)) (.leaf ⟨[11,37,70,88,145,162,276,296,577],0x1023b92a174956a481837598455764376524654301302021,[0x2777983625410,0x37b9685473210,0x2c39837651042,0x2747893641052,0x3808943657120,0x2bc8943561720,0x3747985213460,0x3769741826530,0x3989876542310]⟩)) (.node (.leaf ⟨[28,37,42,70,73,145,259,642,784],0x2a59a481286093047541768561378425675365310243210,[0x29d9537864021,0x29d9538760421,0x2a69785426310,0x2869863275410,0x28e9683275410,0x2a77985264310,0x2af9658273410,0x2af9652874310]⟩) (.leaf ⟨[13,22,35,74,145,164,280,352,577,896],0x2bbaa1137927490658465378125675403653401422130,[0x3e96893072541,0x3e75749218360]⟩))) (.node (.node (.leaf ⟨[21,26,38,67,137,289,448,524],0x2b129a36ba351876895712498450376547605465410321230,[0x1be6948752301,0x1ab7498653201,0x1609874361520,0x14d9784316520,0x1d79748216530,0x1e56897435210,0x1e76985713420,0x1f06958721430,0x1fc7598613420,0x1ff7895364210,0x2017958364120]⟩) (.leaf ⟨[7,25,42,52,76,82,161,321,642,772],0x4210aa9558749387082641754631066723653012325104,[0x3d49876540321,0x3c49785604321,0x3b07981065432]⟩)) (.node (.leaf ⟨[13,50,70,81,138,161,276,296,515],0x122103a98a4870837559649853167452756465343122100,[0x3296987354210,0x2997938645201,0x3296978532410,0x2997983462501,0x2997938526410,0x2997983254610,0x3329872536410,0x3308932647510,0x3349786534210,0x3349768352410]⟩) (.leaf ⟨[7,25,42,76,146,193,276,289,608,896],0x144b2aa95836928455872437654765836593210011032,[0x3ed9372865410,0x3ed9738265140]⟩)))) (.node (.node (.node (.leaf ⟨[22,25,35,44,74,133,321,656],0x203192a488a979083567845251670357616745346510224130,[0x12a9857643201,0x13c9786542310,0x1018975642031,0x1129786542130,0x12d9857640231,0x1409786541320,0x1219876214530,0x1309687215340,0x1499875461320,0x14e8976451320,0x1519867452130,0x1549876542130]⟩) (.leaf ⟨[25,38,69,74,131,168,276,560,769],0x5b1aa905289043287913684264376567145765342123100,[0x2ab4897531062,0x35e4829357061,0x2fb9832704651,0x3ab9583076241,0x3899631874520,0x38a6913582740]⟩)) (.node (.leaf ⟨[21,26,38,73,131,140,289,336,608],0x142a4120979a538659814037656735285604765032431120,[0x2ec9387625410,0x2f29587624130,0x2af9586721430,0x2959847216530,0x2e39856712430,0x2fa9857642310]⟩) (.leaf ⟨[26,44,49,73,131,148,261,322,546,580],0x122b9a3879168a4155476279354386754654031020321,[0x3dd9648750231,0x41b7958640231,0x3eb7495680321,0x41f8697504321,0x4159862175340,0x3e49748156320,0x4219876543210]⟩))) (.node (.node (.leaf ⟨[13,19,38,84,168,193,266,769],0x320b192a74a90a936578136414865067548765365242102103,[0x1cf6793854201,0x1ca7639582401,0x16b9548673021,0x1ce8926574031,0x11b6598730421,0x1ce6782951430,0x24b9687534210,0x2598796534210,0x2209647812530,0x2389856743120,0x25a9675482310,0x25b9865473120]⟩) (.leaf ⟨[11,21,38,56,76,146,193,289,578,772],0x3a29a1948471286553761985324757656541203004321,[0x3c79867541230,0x3d98965741203,0x3cb9783605421,0x3ce8976245301]⟩)) (.node (.leaf ⟨[19,37,56,74,84,134,265,641,770],0x3a2019085a14765872389065743648635264176542120103,[0x33f5879643210,0x2df7348925610,0x3869874536210,0x3869785432601,0x37d7984326510,0x37f8439275610,0x37f8342976501]⟩) (.leaf ⟨[26,41,52,67,76,145,162,261,448,518,776],0x32ba219a98837529864574647556365410024331102,[0x42e7985603142,0x4357985063214]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,56,70,161,321,642],0x4120bab34a697908348137657961503875264276546540211203,[0x439385726410,0x7d9384276510,0x5e8937652140,0x649485762130,0xd35978642130,0xad9485267130,0xe67968245130,0xbc9534867120,0xe46453978120,0x8d9832671540,0xd45963872410,0xa49427561830,0xf39785642310,0xa69832617540,0xdf6983715420,0xba9428516730,0xf49876523410,0xec7953286410,0xf59847253610]⟩) (.leaf ⟨[19,52,70,88,97,137,162,261,266,524,656,800],0x3a29486b5732a2975865715536645412100310432,[0x4429542763810]⟩)) (.leaf ⟨[25,38,74,84,131,176,261,296,577],0x3b872067949b50457251261a622653ba941384918aab8700,[0x32a9487615302,0x2757983615402,0x3828495673210,0x32a9847651032,0x2757893651042,0x3828945637120,0x2bf8945631720,0x2bf8495613270,0x33a9531864720,0x3a39876543210]⟩)) (.node (.leaf ⟨[21,26,35,44,70,137,321,642,784],0xb31a39470842198067875632076572651654465201334210,[0x2779648753021,0x2776984750312,0x28d9785416320,0x28d7958413602,0x2d59843726510,0x2dc8956472310,0x2dd7985364201,0x2dd9758362410]⟩) (.leaf ⟨[14,21,73,98,152,164,274,289,515,704],0x1b428267ba39378946558264376547456540301132120,[0x40f9483576021,0x3c87398456201,0x3b95976180432,0x4145396842710,0x3ba6987235401]⟩))) (.node (.node (.leaf ⟨[22,25,37,67,162,328,385,524],0x3bb202189a57a974318675428365576407615465423102103,[0x1d17286954310,0x13b9842765130,0x1519874216530,0x1db9478216530,0x1f06978415230,0x1699843716520,0x22d6793814250,0x22b7948615230,0x22f7496813250,0x2187984365120,0x2319578264130,0x2329632784510]⟩) (.leaf ⟨[7,25,42,76,146,161,276,321,548,578],0x423a97861a14934729865847655721656530120033214,[0x3de9658740321,0x3de6958470312,0x3de6594870132,0x3ae9875436210,0x3ef9876543210]⟩)) (.node (.leaf ⟨[22,42,49,69,140,194,259,521,784],0x2b31ba681974a2571698527365487354564654012320301,[0x2737598364120,0x3416798354120,0x27f9875632410,0x3429583762401,0x3638693247501,0x36a7893246510,0x3669758264301,0x36f7958362410]⟩) (.leaf ⟨[19,44,69,74,148,162,280,289,448,518,521],0x123b9a48ba789659853473547556465343021122100,[0x4289782106543,0x4266897523410,0x42b6983721054,0x42b6893275410]⟩)))) (.node (.node (.node (.leaf ⟨[19,28,37,70,137,162,266,321],0,[0x1889548763210,0x18e9847653201,0x18e9486753210,0x1889875462310,0x18e9768452301,0x18e9674852310,0x1279875436210,0x1969687425310,0x1979867543201,0x1969746823510,0x1979685743210,0x1279548732610,0x1979758642301,0x1979576842310,0x1909765483210,0x1989576483210,0x1989645782310,0x1909547682310]⟩) (.leaf ⟨[28,37,42,70,73,145,224,259,530,772],0x4a2931875861a27696435172568457546353100242310,[0x3b19865471230,0x3b98975640321,0x3be8697425301,0x3c28694725310]⟩)) (.node (.leaf ⟨[13,22,49,74,131,164,296,336,577],0x129a4a19234759867536637542863587561465010432201,[0x2758976254301,0x30b8594723610,0x2bf9687423150,0x2719857610432,0x2ff7894601532,0x2b68947561320,0x2ed8945617230,0x3189876453210]⟩) (.leaf ⟨[13,42,52,70,81,152,289,386,515,704],0x2a328a381714765591698543476526547654310020321,[0x4015496387021,0x4169483670521,0x3e76389471502,0x4218697315420]⟩))) (.node (.node (.leaf ⟨[7,25,42,84,161,321,644,770],0x2a144983867b1734a73526938765826547651465401200213,[0x11b8937625410,0x1af7532689410,0x11b8396752140,0x1af7356298140,0x2229832761450,0x2685791862430,0x2367319682540,0x2229387216540,0x2685978126340,0x2367136928450,0x26a5762189340]⟩) (.leaf ⟨[21,26,44,73,112,134,161,259,578,772],0xb23ba1742a76936189352184654757656450120343201,[0x3f39748651230,0x3f48947650321,0x3d99748615320,0x3f88957604312,0x3ff9862745310]⟩)) (.node (.leaf ⟨[37,42,70,81,137,148,259,280,608],0x32a3921871b46ba54597398658752476154654010032321,[0x34a9785624301,0x35c9836574210,0x3039876542130,0x3669486735120,0x2a99348172650,0x2f49321867450,0x38f9576823410]⟩) (.leaf ⟨[28,37,42,70,81,137,146,259,352,644,776],0x3b1a298b287a3269843584567575646501420313102,[0x4359876425310]⟩)))))))

private def subTree_4 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,67,145,289],0,[0x169768543210,0x179867543210,0x179687452310,0x109784365210,0x189867354120,0x198796354210,0x129864735120,0x1a9583674210,0x1b9876543210,0x1c9768534120,0x1d9867534210,0x1e9687453210,0x109874632510,0x189687531420,0x198976532410,0x1a9853762410,0x129684371520,0x1b9786452310,0x1c9678351420,0x1e9867542310,0x1d9687352410,0x189874326510,0x1f9876325410,0x1c9584726310,0x209876524310,0x219687524310,0x1c9854273610,0x209786253410,0x219867253410,0x229876543210,0x239876543210,0x239786452310,0x249768543210]⟩) (.leaf ⟨[21,38,67,76,137,176,266,289,530,644,832],0xb2932164a7a95238768463557476565403112401302,[0x4375968470123]⟩)) (.leaf ⟨[13,26,35,70,145,164,296,336,577],0x144b7a2835a729a69835836543756476254658021011302,[0x3699728653401,0x3388937654201,0x3668593742601,0x32d7984625130,0x3679785463120,0x33d9852760431,0x37a8947561320,0x34e8976214530,0x3949876453210]⟩)) (.node (.leaf ⟨[19,28,37,42,70,73,385,642,772],0x5b1a3449378a28570287451691260856763634012524130,[0x2899876543210,0x28a8967345201,0x28a8697435021,0x2836987435102,0x28a9863745210,0x2839684735120,0x28a6894735012,0x2839864375210,0x28a9683475120,0x28a6984375102]⟩) (.leaf ⟨[13,52,70,81,131,168,266,289,530,704],0x3a120a185979371286587504746534656524143203201,[0x3d69427685031,0x4037396845021,0x3ea9438615720]⟩))) (.node (.node (.leaf ⟨[21,26,38,76,97,131,265,656],0x122134893a98659873a465293754765418765465400212013,[0x18d9784653210,0x19e8973645201,0x1ad9687543210,0x1979658743021,0x1c39785642130,0x18c9857361420,0x19f8976451230,0x1b29687315420,0x13d9683712450,0x1db9867453210,0x1dc9876543210,0x1dd9864751230,0x1de9875641230]⟩) (.leaf ⟨[21,26,38,41,76,131,176,321,578,896],0x4b01aa2594912060847337561257468657363125004321,[]⟩)) (.node (.leaf ⟨[38,41,74,81,131,152,261,532,800],0x3b1ab10359a4086475826329714862507645765203421301,[0x29d9587624310,0x2f79832765140,0x2c19832165740,0x2fa9631752840,0x2fe8934751620]⟩) (.leaf ⟨[28,37,73,82,134,168,273,290,515,704],0x5b1292a0398a162981658407473656357654243310102,[0x3cd9583746021,0x3d05397648210,0x4227398542610,0x3bb6987305421]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,49,193,322,388,515],0x3a194735a2821068797650384176524876556465322014310,[0xfc9874365021,0x1044987365210,0x1144873965021,0x1029874632510,0x1109857623410,0x1109587632401,0x1096987532410,0x1195893672401,0x11d5948672310,0x11c5498672301,0x1195983627410,0x11c5948627310,0x11d5498627301,0x11a7983256410,0x11f7948256310,0x11f7498265301]⟩) (.leaf ⟨[11,22,69,88,140,161,290,560,769],0x21ab98095a18063479842752160376567435465302143210,[0x2c19843765201,0x2fc4892537601,0x2af4829376501,0x3a89738614520,0x38d9614783250,0x38e6931852470]⟩)) (.node (.leaf ⟨[19,28,37,42,70,137,304,448,577],0x40ba239a7392815757436168758156473652654210004321,[0x2c98976453210,0x2e38796345201,0x2c98976543120,0x2e38796435021,0x2a78796521430,0x2e38967512340,0x2e38967152430]⟩) (.leaf ⟨[28,42,49,73,133,146,259,324,518,608],0x3a218b956127a73448176946528357656540240313210,[0x3c09648750321,0x3cd6948750312,0x41a5496780132,0x4127498615302,0x3e89758346210,0x3fd9658734210]⟩))) (.node (.node (.leaf ⟨[14,25,50,97,131,261,580,896],0x2bb1528a39a37481968759856421376547635465401210230,[0x1929483675210,0x1129847635120,0x1ad9846375120,0x1559748361520,0x1e29578361420,0x2025987261430,0x20c9853761240,0x1fa9483761250,0x1839852617430,0x2299582617340]⟩) (.leaf ⟨[7,25,42,52,76,161,194,274,321,388],0,[0x3c19736584120,0x3c19376854102,0x3c19584736102,0x3c19637548210,0x3c19854376120,0x3c19458367210]⟩)) (.node (.leaf ⟨[26,37,70,81,131,140,265,304,546],0x211a94937a4861936538758752472654564654023020311,[0x3297986524103,0x34f9678453210,0x26f9874361520,0x33e8974652310,0x3528947623510,0x2799853267410,0x3699763852410,0x3638964753210,0x3779786325410,0x3809768532410]⟩) (.leaf ⟨[14,19,37,56,73,84,162,322,385,648,772],0x3a42a98174156729816373524667556402130504321,[0x42b9872164305]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,81,161,259,704],0x132201b94ab95a98386573073856249876154076546540321120,[0x869874265130,0x569478365210,0x957968254130,0x699583746120,0x9c9438756120,0xa59587634210,0x869847621530,0x569487632510,0x957986521430,0x9c9483571620,0x699538471620,0xa59578362410,0x889487326510,0xbe8976215430,0xab9438617520,0xc19487625310,0xab9483165720,0xc19478263510]⟩) (.leaf ⟨[41,50,76,81,131,148,261,266,548,578,896],0x532ab13976a26549825856344776564740113021230,[0x43f5986710234,0x4337941068352,0x4337490186532]⟩)) (.leaf ⟨[35,44,69,82,137,148,266,273,608],0x329a0a19429561375471664805587385624765421033120,[0x2d89786543102,0x3839856734210,0x3839587643120,0x34b9876521430,0x2e49348172560,0x2e49431827650,0x39e9876543210]⟩)) (.node (.leaf ⟨[21,26,38,41,67,76,176,385,832],0x42193a593a46075289346786101287607563564021513420,[0x2849867325410,0x2929867253140,0x2929867521340]⟩) (.leaf ⟨[28,42,49,70,73,133,146,259,548,832],0x2312ab983a68973598764476525647456540131012203,[0x40a9857642310,0x40d8957641032,0x40e8954176230,0x3c09867345201]⟩))) (.node (.node (.leaf ⟨[11,22,37,98,145,321,392,524],0x2b43ab29a1878a69319376598524376547615465401200123,[0x1b66839754201,0x1ce5397684201,0x1c49843765120,0x1389867321540,0x1169874621530,0x1dd9487216530,0x1e76987435120,0x2197984635210,0x21c7469813250,0x2147958364120,0x2187596184320,0x21f9854672310]⟩) (.leaf ⟨[14,19,41,88,133,162,292,321,532,578],0x3aa962108147937658260871457256534652401433210,[0x3d69648571230,0x3d96948750312,0x3ea5796840231,0x3e39748625130,0x3e99867354012]⟩)) (.node (.leaf ⟨[14,41,52,67,88,133,273,386,546],0x1b3a9b13a92879846182757356427654564654021003321,[0x2979683754120,0x3457985463021,0x34a8479365120,0x34c8957461320,0x3528697451320,0x3539867524310,0x33d9865174320,0x2d99783154620,0x3549876452310,0x3559786532410]⟩) (.leaf ⟨[21,38,82,104,131,140,265,304,577,896],0x3a53a2217696547925147648165876456530412310320,[0x3f76954782301,0x3f89382645071,0x41e4573810692]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,49,67,196,385,776],0x32935491a84a9176578620381765457606745326501204213,[0x1198935764201,0x12d9587264130,0x1408976354021,0x1089874621530,0x13d9857621430,0x16a9572816340,0x16d8974635210,0x1759846735120,0x1729683175420,0x1828974265310,0x1839847265310]⟩) (.leaf ⟨[38,56,67,76,133,146,265,529,800],0x415a1208398472865a36094758761576523654320432110,[0x3035987631402,0x3039578613042,0x3056928730451,0x3059682703541,0x3a69853176420,0x31a9721865340,0x31a7912856430]⟩)) (.node (.leaf ⟨[13,38,49,67,84,138,280,641,770],0x3b12b4a9a038518470602769462587531765654021341320,[0x2b29547863012,0x29e9874360521,0x3004879360521,0x2a45873960421,0x2f58954276310,0x2fb9784356201,0x2f85984267310,0x30b8549273610,0x30c9753862410]⟩) (.leaf ⟨[11,21,56,70,97,140,274,385,546,704],0x1b328a39a649762875474653875425646542301110032,[0x40d9687345120,0x41e9386745120,0x4139582761430,0x3f17489531602]⟩))) (.node (.node (.leaf ⟨[14,25,82,100,131,261,545,896],0x1a52b123987a4768906259870451376547654365432100132,[0x1619486375201,0x1129846725031,0x1a94897625130,0x20f6749281350,0x1f56479381250,0x2439854761320,0x24d9584761230,0x2605984761320,0x23b8957216430,0x21c8597216340]⟩) (.leaf ⟨[21,26,38,67,76,137,176,289,448,770],0x3b05aa9292384167863501865257061754654120340321,[0x3e49827654130,0x3cc9867241530,0x3ce9872614530,0x3ea9872165430]⟩)) (.node (.leaf ⟨[7,42,52,76,82,137,273,416,577],0x3a09b21a4028784365186695404871527653765103243210,[0x30e8974652301,0x2b68794625301,0x2b68974652031,0x30e8794625031,0x2827985610342,0x3578795641320,0x3578975614230]⟩) (.leaf ⟨[21,35,56,74,100,137,146,321,388,518,776],0x13a15a8297694651382658247565376540204331021,[0x4328972604513,0x4338927065314,0x4367612895430]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,21,41,50,131,321,580],0x523324109ab9408a975a108639487265476538a6127651034120,[0x448697534210,0x409847365120,0x4c9687254130,0x5c9538764120,0x519875621430,0x499857632410,0x549687521430,0x5a6987521340,0x5f9854671320,0x609768452310,0x6a7968452310,0x6d8796542130,0x639854617320,0x649768425310,0x6b7968425310,0x6e8796524130,0x689874256310,0x699768245310,0x6c7968254310,0x6f8796245130,0x709876543210]⟩) (.leaf ⟨[26,35,44,69,134,145,265,322,532,608,896],0xb2934b3a6a975186548763456474565401321210230,[0x43e9754682310,0x4339587426310]⟩)) (.leaf ⟨[11,21,70,97,146,168,268,560,769],0x4b215378128763a6a945985438761576254654310200321,[0x3529387264510,0x37c5839726041,0x2d39873610542,0x35a3892571460,0x2b98492716350,0x3979652874130,0x3996952418730]⟩)) (.node (.leaf ⟨[22,25,35,69,138,268,385,548,578],0x1022a84313768a9570587461290654845653765430122130,[0x27f7985460213,0x28f7985436102,0x2b09768534120,0x2b19678534120,0x2b19765834210,0x2b09675834210,0x2b26957834201,0x2b26598734021,0x2ab8953476201,0x2ab8594376021]⟩) (.leaf ⟨[14,21,41,82,131,164,280,352,577,896],0xba5331247726495631845696275871656540312420013,[0x3e16954287301,0x3e69832570641,0x4046893105472]⟩))) (.node (.node (.leaf ⟨[21,26,38,67,140,289,448,521],0xa11a732923849567584376194650872547604565430211320,[0x1c06948752301,0x1957498653210,0x1b95984763021,0x1bb5489672130,0x19f9785361420,0x14e9785326410,0x1e39758316240,0x1da6897425310,0x16d6985713420,0x1f26958721340,0x1f77598613420,0x1fd7895264310,0x2027958462130]⟩) (.leaf ⟨[22,25,35,44,69,74,176,385,704,770],0x13aa945285926418750660137047627365642013435021,[0x3b89783605421,0x3d79782064531]⟩)) (.node (.leaf ⟨[22,37,42,73,145,194,259,524,784],0x13b12a975983a2741686259856437654745654022031301,[0x32c9583764120,0x2969538764120,0x29c9537862401,0x3279874326510,0x2ce9683274501,0x32f6985372401,0x3319638247501,0x3337958264301]⟩) (.leaf ⟨[13,19,42,70,148,161,280,352,577,896],0x2b1a49386578a27549365484563764526543120010132,[0x4015964287130,0x3ee9832570461,0x4044759203861]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,35,44,70,193,265,656],0x123304b29a4985a07637965265831087158765446512024103,[0x12b9756843210,0x1339786543210,0x12e9857643120,0x1369786543120,0x1028974651230,0x1219875316420,0x1089687312540,0x1469683715420,0x14a9785463120,0x14f8974356120,0x1529867451230,0x1549786451320,0x1559875643210]⟩) (.leaf ⟨[7,26,76,98,148,161,273,296,577],0xb0aa31402815672899780584366175472645365402133210,[0x2e49428537601,0x2bb8934657201,0x3838394562701,0x2a57984165032,0x37c8695743021,0x3ac9865740321,0x3819875126430,0x35b9421378560,0x39b9876435210]⟩)) (.node (.leaf ⟨[21,26,38,41,76,131,321,656,800],0xb2331a989840527667453048751576270651465012331420,[0x2887984652301,0x2d19748563021,0x2ce9758640321,0x28d9876214350,0x2f59865174230]⟩) (.leaf ⟨[14,21,56,67,100,137,289,386,530,704],0x23148b29b53a76a965478693875245646540130112230,[0x4208396745021,0x3da9472680531,0x41d7359840621,0x3e39583617420]⟩))) (.node (.node (.leaf ⟨[7,26,44,98,145,321,388,521],0x3442ab192a8719673a8736593654871547625465400120213,[0x11e6729853410,0x1cc5397862410,0x1159874625031,0x1405769823041,0x1b65792683041,0x1c79835761420,0x25c9587416320,0x24d6987431520,0x22b6984732510,0x2296478912350,0x25d7958462130,0x25e7596482130,0x23a8735964210]⟩) (.leaf ⟨[7,25,42,52,76,146,193,289,578,772],0x1332ab488a42986598673547637526754650210114023,[0x3c69867540321,0x3da8965740312,0x3ca9782605431,0x3cf8976145302]⟩)) (.node (.leaf ⟨[7,42,52,73,82,140,145,289,448],0,[0x33d9826753410,0x3699875423610,0x33d9862735140,0x3699857432160,0x2c29876521430,0x3239876521430,0x35f9856471230,0x35f9865417320,0x3409872145630,0x3409827154360]⟩) (.leaf ⟨[14,19,37,56,73,84,162,322,385,644,776],0x32a59a1985847102307661258376547641023435210,[0x42a8972065314]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,56,70,162,321,641],0x1240214baa9b25a8969768358357613876524763546540310012,[0x439485726301,0x783958726401,0x814263987510,0x8a8947653120,0x6b9485762130,0x9e4968752130,0xe09584367120,0xed5948376210,0xbd9534867120,0xc45463978120,0x8e9843672510,0xb55973862410,0xd49437561820,0xf36483972510,0xb69843726510,0xb85973816420,0xec9438715620,0xf57685914320,0xee5943287610,0xf68937254610]⟩) (.leaf ⟨[22,49,67,88,100,137,162,261,266,524,656,800],0x12ab3a72976583983645572756465043211041320,[0x4419872436510]⟩)) (.leaf ⟨[14,19,73,100,133,176,280,546,769],0x1a214279b9386a378465984157654237654654023031210,[0x2aa8943576201,0x2db8493762501,0x3648429735601,0x34c4879615032,0x33b5839741620,0x2c05892714630,0x39d9632841570,0x3a46941587230]⟩)) (.node (.leaf ⟨[7,28,41,82,100,138,145,290,577],0x233a191a84976a893728658475317645564652004221103,[0x2c59857643102,0x2c58956734120,0x2de9876543210,0x26f9782560413,0x2a09876542301,0x26f7985206431,0x2a08975624310,0x2d98976253410,0x2d99872635401,0x2dc9876532410]⟩) (.leaf ⟨[21,42,70,73,140,176,274,289,515,704],0x1a398b27a852376964384615472657546150342132100,[0x4115976284031,0x3e15396874201,0x4115976820413,0x3e15396782410]⟩))) (.node (.node (.leaf ⟨[14,21,50,73,131,289,580,896],0x3b13b22a8791865a927545876401875347654065401213302,[0x1949482765310,0x13c9847356120,0x1549857621430,0x1dc9587621430,0x1f25986731240,0x1de9748361520,0x22c5987461230,0x20b8952716430,0x2289582716340,0x2109852167430]⟩) (.leaf ⟨[7,28,41,82,138,196,273,292,546,577],0x4ab292184a71397498765843657526351650103302214,[0x3b59683750142,0x3e37698451320,0x3b59867305124,0x3e37964815302,0x3f09876543021]⟩)) (.node (.leaf ⟨[14,35,52,69,145,194,265,536,770],0x1a21b4984287a9763138567365487542564654320013021,[0x32e9437865120,0x34f6937854021,0x2859875361420,0x3459847361520,0x3689684725310,0x3649584376210,0x3677984365210,0x3709548276310,0x3717958236410]⟩) (.leaf ⟨[26,41,52,76,81,98,131,261,392,518,656],0x10a925a9208718346058175264546337631402543210,[0x42c9876453210,0x42a8975634201]⟩)))) (.node (.node (.node (.leaf ⟨[21,38,73,82,138,161,259,524],0x2011034b895a982a6740986512837543765474565422303110,[0x1899843765210,0xfb9683754201,0xfb9638574210,0x1899876432510,0xfb9675832401,0xfb9657382410,0x12b9876325410,0x1918976435210,0x1989836725410,0x1998947635210,0x19a9875643201,0x1989872364510,0x1998963472510,0x19a9857463210,0x12b9832764510,0x1918943762510,0x19a9864752301,0x19a9846572310]⟩) (.leaf ⟨[26,38,41,69,131,140,273,322,532,608],0x422a7a185197984283645371655637566453001432012,[0x3bb8597643210,0x3b49857426130,0x3b59854736201,0x3c69647285310,0x3c89876543210]⟩)) (.node (.leaf ⟨[22,42,49,67,133,208,265,524,800],0x2b15a308719204817a562946538346507465765301423021,[0x2d09528637410,0x2ec7958643201,0x27a9876254130,0x2ec9684753120]⟩) (.leaf ⟨[21,42,73,112,134,161,259,324,524,530],0x2b3294a78b952a8379356716548745646541010130322,[0x3b58957610432,0x3ca8596710324,0x3cd9547681230,0x3cf9546728310,0x4237698345210,0x4237952864130,0x4207549863102]⟩))) (.node (.node (.leaf ⟨[11,21,44,82,161,321,642,772],0x2b1a3944870b1876a63570976251482657365465401322310,[0x1ba9386275410,0x1ba9832657140,0x16d8937621540,0x16d8396712450,0x2595986721430,0x1f79832761540,0x25d4782961530,0x2197328691450,0x1f79387216450,0x25d4879216350,0x2197236819540,0x26b3982176540]⟩) (.leaf ⟨[14,41,50,67,84,133,200,273,416,770],0x2b3ab28a9354862914613765871457656450124301302,[0x3f49876245130,0x3d39875621430,0x3ff9824617530,0x3f89872154630]⟩)) (.node (.leaf ⟨[11,37,70,88,145,162,268,304,577],0x3b23912785176ba54a96984538714576254654010032321,[0x29c7983425610,0x3678694573201,0x3437893624051,0x35a8943675120,0x3527985260341,0x2bb8943761520,0x35b9851763420,0x3909876542310]⟩) (.leaf ⟨[28,37,42,73,82,131,224,273,388,518,776],0x2a19a27516738169736584575263546504324103201,[0x42e7986413502,0x4389647825310]⟩)))))))

private def subTree_5 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,21,35,73,146,769],0x41b2102a9b9238a048769637057386524387465187654654011320,[0x178593762410,0x175893762410,0x139875463120,0x259857346210,0x1b8597364120,0x1b5897364120,0x269865743120,0x208594763120,0x205894763120,0x279648735120,0x276948735120,0x119876431520,0x199586721430,0x195986721430,0x269867452310,0x1d8597461320,0x1d5897461320,0x289658742310,0x286958742310,0x299875326410,0x2a8579326410,0x2a5879326410,0x2b9685714320,0x2b6985714320,0x2c9876543210,0x2d8695472310,0x2d6895472310,0x2e9758426310,0x2e7958426310,0x2f9765843210,0x2f7965843210]⟩) (.leaf ⟨[7,56,73,84,98,138,145,164,268,274,289],0,[0x43a9654873210,0x43b9876453210,0x43b9687345210,0x43b9768534210]⟩)) (.leaf ⟨[13,19,38,88,97,138,276,641,800],0x144b9235a387a9628745835643765476852657201110032,[0x36c9782645301,0x3317982563401,0x3799863754120,0x3587982536041,0x34d9857216430,0x3949865731420]⟩)) (.node (.leaf ⟨[13,22,42,49,67,88,100,385,642],0xa24695380713410925823064168795872764537016524310,[0x2899874365210,0x2899874632510,0x2899874523610,0x2899874256310,0x28b9872654310]⟩) (.leaf ⟨[22,44,69,74,137,176,273,290,515,704],0x2a130398587a270975385164746526154654342102130,[0x3ff9438756021,0x3df5396874102,0x3f45976820431,0x3f75396782401]⟩))) (.node (.node (.leaf ⟨[22,35,44,74,81,133,265,400],0,[0x1a69856734210,0x1c49586742310,0x1299682754130,0x19e9875643120,0x1bd9578624130,0x19c9785621430,0x1bf9857641230,0x1a49876514230,0x1d49873265410,0x1489683271540,0x1d79876543210,0x1db9867543120,0x1dd9687543120,0x1df9865734210,0x1e09685732410]⟩) (.leaf ⟨[13,22,42,49,88,164,193,259,578,772],0x4a29a1879345271618653742658756543653102004321,[0x3c79768450321,0x3cf8967540312,0x3c69768415230,0x3ce8967504321,0x3b79783156420]⟩)) (.node (.leaf ⟨[14,19,73,84,133,162,296,560,769],0x25aa19507608414378926746350825637465165310243201,[0x2db9582763401,0x2dd5982736401,0x28a9847610532,0x3054829571630,0x3089528617430,0x31c9632875140,0x3186931857240]⟩) (.leaf ⟨[11,21,38,76,112,152,289,386,578,641],0x122a0a391467985583784761476503646524513203210,[0x41c4378596201,0x3e65986170432,0x3fb4538972610,0x4215349627810]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,49,131,321,578,896],0x3ab3a14981865075280769417653874652365426520134210,[0x1039874365210,0x10a9847365210,0x1139487365210,0x1134987356201,0x1189843765210,0x1039874632510,0x10a9847632510,0x1139487632510,0x1134987532601,0x1189843672510,0x1189843527610,0x1189843256710]⟩) (.leaf ⟨[28,37,42,70,73,145,274,642,769],0x35b921462a108409876a9453816537824567065301243210,[0x3099548736021,0x3099547830621,0x2a69876504321,0x3096879305421,0x3096873904521,0x3a68963475201,0x3a68694375210,0x3a76894375210,0x3a88549327610,0x3a88543926710]⟩)) (.node (.leaf ⟨[21,26,38,41,76,131,304,577,896],0x4ab382a9832187698745145763762576351654120003421,[0x2869786453201,0x2e09876512430,0x2e09876154230]⟩) (.leaf ⟨[13,26,38,81,104,148,161,259,578,772],0x13322b98ba75497694652785438745646540210113302,[0x4139768451320,0x4188967450312,0x4099687215430,0x3bf7986105423,0x41b9872564310]⟩))) (.node (.node (.leaf ⟨[7,25,42,52,76,146,193,769],0xb02293a94a1839458675037683751486051746565210221043,[0x1469863752401,0x1468963752401,0x1469836725041,0x1468936725041,0x1469836740521,0x1468936740521,0x1469863704251,0x1468963704251,0x23e9876542130,0x23e8976542130,0x23e9867524310,0x23e8967524310]⟩) (.leaf ⟨[7,26,41,52,76,145,194,290,321,644],0x12ab93a48939387628765746355726544650012114203,[0x3bc9735860421,0x3e29786452310,0x3be8962705341,0x3c79876524301,0x3cb9873265401]⟩)) (.node (.leaf ⟨[22,42,49,67,76,137,261,642,784],0x1aa12394938794765138657265487542564654203102031,[0x3249857364120,0x3006987354102,0x34d8943726510,0x2e08954372610,0x36c9784365210,0x3647983264501,0x3599738264510,0x30e9653874210]⟩) (.leaf ⟨[11,21,44,50,70,88,161,321,386,644,776],0x2aa4531967817629831672447536565401230504321,[0x42a9781264530]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,44,50,70,193,769],0x15b29b233a84a97806619782843675027456736154650104132,[0x5c9853746201,0x5c8953746201,0x5c9853764021,0x5c8953764021,0x579875642310,0xc59867532410,0xc68697532410,0xc66897532410,0x8c9784652130,0x8c7984652130,0xc79874653120,0xc78974653120,0x8c9784625310,0x8c7984625310,0xc79874635210,0xc78974635210,0xc89784365210,0xc87984365210,0xc99876354210,0xc98976354210]⟩) (.leaf ⟨[7,25,44,84,98,138,161,274,321,388,560,584],0x4ab98327286a74935862516753645120311404302,[]⟩)) (.leaf ⟨[38,41,74,81,131,148,261,536,800],0x312a1398b9704a275956384164862567054765423021301,[0x2999578624310,0x3847982653140,0x36b9628751340,0x2e59843176520,0x31b9514768320,0x39f8932745610]⟩)) (.node (.leaf ⟨[21,26,38,41,67,76,176,448,769],0x2a1835437a49087269543076181876236057456201513420,[0x28e8976453201,0x2948976452031,0x2948976540231,0x29e7982603541,0x29e7982065341]⟩) (.leaf ⟨[28,37,42,70,81,137,146,224,259,772],0x10223ab984a87397698354876425647456541002313120,[0x4079872651430,0x40e8972651430,0x4079876215403,0x40e8976215403]⟩))) (.node (.node (.leaf ⟨[14,21,35,82,137,321,548,896],0x3bb72aa853124875928769376154863547165465410200312,[0x1c59842765130,0x1458976431520,0x1de9586721430,0x1e95987631240,0x1da9874361520,0x1f59587261340,0x21a5984761320,0x2058957216430,0x17e8596217430,0x21e9852167430]⟩) (.leaf ⟨[13,26,49,104,131,148,262,321,546,580],0x4b318b2702a6a97198350842657356751651042433210,[0x3d59548761320,0x3ce7948650213,0x3ea6495780312,0x3ba5498706312,0x3e49658247310,0x3e77549836210]⟩)) (.node (.leaf ⟨[21,26,44,70,112,137,289,386,515],0x20a934591a19278036358727456018654675465201343210,[0x3007849653120,0x3037489653120,0x2f69785640321,0x2f37985640321,0x29d7489651320,0x2a47859613420,0x3067698513420,0x3097869243510,0x3569876534210,0x3579786435210]⟩) (.leaf ⟨[14,25,50,100,133,168,259,336,577,896],0x12a1532a7893465847456147652987653650432210103,[0x3ea9832576401,0x41d6894705231]⟩)))) (.node (.node (.node (.leaf ⟨[7,41,50,74,81,140,276,385],0,[0x1179856742310,0x1179587624310,0x1209873265041,0x16b9786524130,0x16b9875642130,0xfc9876521430,0x1639576841230,0x1639758614230,0x1489851264730,0x1489582146730,0x15a9876532410,0x17a9867542310,0x1729687514320,0x1729865741320,0x17a9685724310]⟩) (.leaf ⟨[42,52,67,76,133,146,265,529,800],0x10aa02591538743276496084165983567524765423302110,[0x29c9587643012,0x29c5978634102,0x3786928731540,0x3789682713450,0x3a99832176540,0x31c9721864530,0x31c7912846350]⟩)) (.node (.leaf ⟨[22,42,49,73,140,194,259,517,784],0x31a25a60298514087678219376587345465654421310320,[0x2819875364210,0x27a7598364120,0x2e69573864021,0x2eb8693245701,0x30a7893245610,0x3079758263401,0x30b7958364210]⟩) (.leaf ⟨[7,41,52,76,82,138,145,290,577,772],0x28671634235900ba74a70b50342b819474a65b88b6a910,[0x4099786510324,0x4097985601342,0x40e8971065432,0x4188976145320,0x4189871654302]⟩))) (.node (.node (.leaf ⟨[11,21,44,82,134,289,577,896],0x345526a9137a98401078268417365086452736576502114230,[0x1cf4897265310,0x1cf8492756130,0x2419857642310,0x1789587621340,0x1785986712430,0x2518954762310,0x2238592761430,0x2519857426130,0x2235897216340,0x2649854376210]⟩) (.leaf ⟨[21,26,38,67,76,137,176,289,704,770],0xba03192823754768936575601082561754654120340321,[0x3e09728645130,0x3cd8976250431,0x3c69783605421]⟩)) (.node (.leaf ⟨[13,22,42,88,100,131,273,545,896],0x3a1924a2671536895470817567823567540465012343210,[0x2f79785642301,0x2f77985463201,0x2819867215430]⟩) (.leaf ⟨[13,26,52,81,98,161,200,259,388,518,776],0x211ab49a98285365874173462536547654300213021,[0x4376739804152]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,67,385,704],0x3125a3a495401826729407667983154867235807657650123410,[0x459687543210,0x499874265130,0x559847265130,0x569687254130,0x5b7986354210,0x679583746120,0x709687534210,0x499874621530,0x559847621530,0x569687521430,0x5b7986532410,0x679583471620,0x709687352410,0x679583617420,0x709687425310,0x679583164720,0x709687243510]⟩) (.leaf ⟨[37,42,70,81,131,176,200,265,276,524,530],0x122b8a46793768a3547938557265446504310132120,[0x4309870165432,0x4308971056423,0x4376798435102,0x4377694853120,0x43f8956723410]⟩)) (.leaf ⟨[19,38,41,74,148,193,261,536,800],0x4b2a1938a27453763875491658751476254658103023201,[0x2ce9438567210,0x3707948623501,0x3787984653120,0x3839638751240,0x2d38974205631,0x2bb9683715420]⟩)) (.node (.leaf ⟨[11,21,44,88,97,134,274,385,546],0x4a289a15198049347827655726074356365651031223104,[0x29a9685734021,0x2b07986453012,0x2988379456012,0x2b39758642310,0x2b49587631402,0x2709768315420,0x2a48759624301,0x2b59876543210,0x2b69786523410]⟩) (.leaf ⟨[7,25,42,76,97,146,276,385,672,832],0x4aa521397984836055270676351172656451032424310,[]⟩))) (.node (.node (.leaf ⟨[19,28,42,69,134,289,448,521],0x1209b1b293a753876a96315408654874507654265430231120,[0x1c55984763201,0x11a5498672310,0x1a05897362140,0x1ab6498752130,0x1d99785216340,0x1e49857426310,0x1506798421530,0x16f6985713240,0x1e96958724130,0x1ee7598612340,0x1fe7895261430,0x2007958462310]⟩) (.leaf ⟨[22,25,35,44,74,112,193,261,386,644],0x23a95941a963280681743780156525644761230534120,[0x3b89786542310,0x3d69786524310,0x3d79786354210,0x3d89783645210]⟩)) (.node (.leaf ⟨[37,42,70,81,137,146,259,524,784],0x23b241831a687a975649818642537654745654011203032,[0x32d9538764201,0x32d9583762410,0x3289843276510,0x2cd9583276410,0x32f6984275310,0x2cd9538274601,0x32f6948273501,0x2c99532847610,0x3347923864510]⟩) (.leaf ⟨[7,41,50,76,81,138,276,385,704,800],0x13a23b4a6286559849475287654765436540213001132,[0x3c69372856410,0x3c69738265140,0x4199876521430]⟩)))) (.node (.node (.node (.leaf ⟨[22,35,44,69,74,137,273,656],0x302a039a451982648730896575613174562876546512043210,[0x12f9746852310,0x1419785643210,0x12f9748652130,0x1419786543120,0x1139786541320,0x10d9875316420,0x1239863271540,0x1439785463210,0x1448975463210,0x1539867453120,0x1559786453120,0x1539864753210,0x1559784653210]⟩) (.leaf ⟨[7,42,52,76,146,193,265,529,800],0xa23310298108759769845846504756176452653012433210,[0x2f09684752301,0x2bc6984735201,0x2bc9648753021,0x2f06948725031,0x3846948731520,0x3849684713250]⟩)) (.node (.leaf ⟨[21,26,38,67,76,161,265,656,800],0x3a52a476928183798456716352573617465465100243021,[0x2d09678543210,0x2d29468572130,0x29e9874216530,0x2949683712540,0x2fa9784652130]⟩) (.leaf ⟨[22,37,56,67,76,137,273,386,546,704],0x12a48812375a276397659835476156547654030201132,[0x41e8396547012,0x4219687532410,0x3ee9583167420]⟩))) (.node (.node (.leaf ⟨[26,35,44,70,148,193,265,529],0x2011b9ba37a942938056376545874180657654265423013210,[0x1c89627853401,0x1bf6937825401,0x11d7698532401,0x25f8796543120,0x1b86983740521,0x1a86938720541,0x1478974306521,0x1109678203541,0x1c99673804521,0x2509785362410,0x2547984256310,0x25a9857361420,0x25c8957316420,0x2569876531420,0x2609875632410,0x2618957613420]⟩) (.leaf ⟨[28,37,42,70,81,131,224,265,530,772],0xa2132a783167593685462984154757656450124302013,[0x3c27983650412,0x3f48976542301,0x3c29786305421,0x3f49875624310]⟩)) (.node (.leaf ⟨[7,42,52,73,82,140,145,289,704],0x2031b2ba8983819454987547613765476542654103002231,[0x32a9827653401,0x36c9876523410,0x32a9872635041,0x36c9867532140,0x31f9876510432,0x2ca8965710432,0x3609867541230,0x3609876514320]⟩) (.leaf ⟨[11,21,44,50,70,88,193,289,386,644,776],0xb132548a980067513027681357662574640132534210,[0x42c9871264530]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,38,56,194,321,641],0x501429a43ba48350671938769087153876524276546b42102103,[0x5c9385726401,0x5c3958726401,0x455342987610,0x8c9874653120,0x8c8947653120,0xc79487652130,0xc74978652130,0xbe5943876210,0xbe9534876210,0xf06453987210,0x6e5943872610,0x6e9534872610,0xf16453982710,0xc25943826710,0xc29534826710,0xf78675923410,0xe25943287610,0xe29534287610,0xf89876254310]⟩) (.leaf ⟨[25,44,50,69,74,134,161,259,336,532,648,800],0x3b12ba7a376895983546475765654012432021130,[]⟩)) (.leaf ⟨[7,74,81,140,161,265,304,532,546],0x5b1a9b23829674a35986842657653437654654012310012,[0x34c8937526410,0x2db9328574610,0x34c8973256140,0x2db9382754160,0x3109421873650,0x3a35921876430,0x3a45192647830,0x3a45129467380]⟩)) (.node (.leaf ⟨[19,28,37,70,73,138,304,385,546],0x433a1592a19879463178452876585643765625002142103,[0x2748947653012,0x2a18697435021,0x2a29687531420,0x2909863714520,0x2d47984615302,0x2df8967524310,0x2d69863275410,0x2da8964752310,0x2dd9786534210]⟩) (.leaf ⟨[7,25,42,76,148,161,194,274,292,321],0,[0x4059548763210,0x40b9836574210,0x40b9487653210,0x4059784536210,0x40b9678435210,0x40b9563847210,0x40b9754386210,0x40b9345768210]⟩))) (.node (.node (.leaf ⟨[7,26,44,81,161,324,386,521],0x10243b94aab928a76559827328564376547653465731001102,[0x1ae9874265301,0x1365978362410,0x11e5893762410,0x1ae9847625031,0x1365987632140,0x11e5839672140,0x1999854761320,0x2339587216430,0x1e26987321540,0x2216948732510,0x2346597823410,0x2216984372150,0x2346579283140,0x2358954763210]⟩) (.leaf ⟨[11,21,44,88,97,134,274,385,546,704],0x1a2908833a154762965078521074564656530143224310,[0x3e09673845120,0x3df8379456012,0x3f09587632410,0x3b59847216530]⟩)) (.node (.leaf ⟨[11,44,70,81,146,161,261,280,546],0x502a318194948737b626a352976538654175465402021013,[0x33c8796534021,0x3428947365201,0x2c59843751620,0x2b88794560321,0x2df7839451602,0x3409684175320,0x35f9742836510,0x3618945267310,0x36e9786543210,0x3709768532410]⟩) (.leaf ⟨[22,35,56,73,100,133,194,266,273,524,656],0x13218a279a738946158264547535676502404301321,[0x42d9857146320,0x42e9786351240,0x42f9784652310]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,81,161,194,259,772],0x21123a98b987a764558367193756248654374565403120021,[0x18a9874365210,0x18d9847632510,0x1289587632410,0x1929876532410,0x1979483762501,0x19a9873652401,0x12d9437682501,0x1949836572401,0x1979487326510,0x19a9876325410,0x12d9436728510,0x1949835627410,0x12e9463287510,0x1959853276410]⟩) (.leaf ⟨[26,38,41,81,131,140,261,322,532,608],0xb332721984a7a45689453982655737656540110432120,[0x3b37498652130,0x3b09857416230,0x3bd9587316420,0x3c39548736210,0x3c49547386210,0x3c99658743210]⟩)) (.node (.leaf ⟨[14,35,69,82,137,164,273,536,800],0x1345aa018678059312976826450873575642465201433201,[0x2d19428675310,0x2ed7928653401,0x2839874261530,0x3029682741530,0x3179842576130,0x3188943765210]⟩) (.leaf ⟨[41,50,76,81,131,148,261,266,548,578],0x423b8b1742a7693654a93578524875646590112031320,[0x4157896510432,0x4237945681320,0x4237496518230,0x3b78951067342,0x3b78590176432,0x3e89548167230,0x3e89451876320,0x4249876543210]⟩))) (.node (.node (.leaf ⟨[11,21,44,97,194,385,530,772],0x5b124a6a43891740395706281756486257365465402312310,[0x11c9376285410,0x16f8973621540,0x1f69836721540,0x1e76389712450,0x1759372681450,0x25b4982761530,0x25e4728961530,0x2219836217540,0x1fc7398216450,0x22b7263819540,0x2693826197540]⟩) (.leaf ⟨[14,19,52,73,98,133,152,289,704,770],0xb23b2a7a9441769365218365874157656450124330012,[0x3f39783465021,0x3d38976240531,0x3d99782405631]⟩)) (.node (.leaf ⟨[21,26,38,73,161,208,259,524,800],0x23b21a934987a8634765915648745276541654100023321,[0x3506895742301,0x30a7869453201,0x3589584763021,0x2ae8569473021,0x3599658741320]⟩) (.leaf ⟨[19,44,69,98,138,161,208,262,280,521,532],0x12a195a803906857498173564247626554234312100,[0x4386978542310,0x4379875623014,0x4378957620341]⟩)))))))

private def subTree_6 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,35,69,137,273,530],0x50314242a92a930b06817a67539187654387564287654694103120,[0xe9853764210,0x179482765310,0x179428763510,0x198796435120,0x1f9856734120,0x149857463120,0x1e9487365120,0x274987365210,0x219547863120,0x285947863120,0x305498736210,0x198769431520,0x1f9865731420,0x149875461320,0x1e9478361520,0x274978362510,0x219574861320,0x285974861320,0x305489732610,0x2b8794326510,0x2b8749325610,0x319864725310,0x329865473210,0x339584376210,0x345984376210,0x339548372610,0x345948372610,0x355498327610,0x369654873210,0x376954873210,0x386495827310,0x386459823710]⟩) (.leaf ⟨[19,44,69,88,98,138,148,161,262,265,560],0x123b9a387ba36489598456747674565402112021033,[0x43b9832674150,0x43c9864537210,0x43d9876541302,0x43d9867543120]⟩)) (.leaf ⟨[7,41,50,76,81,138,276,385,608],0x2033191b2ba6798764985847515764376542654102330021,[0x2c39682745301,0x36e9587624310,0x2c39867254031,0x36e9856742130,0x2d57986510432,0x36b9586731240,0x36b9857613420]⟩)) (.node (.leaf ⟨[21,26,38,41,67,76,176,385,770],0x321a49a54938008951854366072312876764576012524310,[0x28a9867345120,0x28a9867431520,0x28c9785603421,0x28d8976504321,0x28c9785064321,0x28d8976053421,0x28e9876543210]⟩) (.leaf ⟨[14,19,56,97,133,194,276,290,521,580],0x3b128a147ba3297698154846254756357652040031321,[0x3f58793561402,0x3f89658742301,0x3ee6947825130,0x3ff7945286310,0x4048963745120]⟩))) (.node (.node (.leaf ⟨[22,35,44,74,81,133,265,656],0xb02213a094a986938740376518754846517654265410323210,[0x1909647853210,0x1c59785643210,0x18d9682754130,0x1608973645021,0x1be9786543120,0x1ac9687215340,0x1d59873265410,0x14b9785462310,0x1d98973456210,0x1699867354120,0x1de9786453120,0x1e09863754210,0x1e19875643210]⟩) (.leaf ⟨[21,26,38,41,76,176,193,259,578,896],0x4a29a1984128758765353716742656543653102004321,[0x3d29783614520,0x3d29783165420]⟩)) (.node (.leaf ⟨[14,19,73,84,133,168,290,560,769],0x23bb0a174930768a11965746530852667425465123034201,[0x28e9853764201,0x2ef4892736501,0x3043829574601,0x2a49487610532,0x30c9528716430,0x31a9642873150,0x3166931854270]⟩) (.leaf ⟨[11,28,37,82,104,134,176,321,641,770],0x21001a399a855938682484671457603747655430221130,[0x41a8971654032,0x3e59817560432]⟩)))) (.node (.node (.node (.leaf ⟨[7,25,42,52,76,82,97,385],0,[0x1059875432610,0x1059785432610,0x1059874532160,0x1059784532160,0x1059875461320,0x1059785461320,0x1059874516320,0x1059784516320,0x1059876154320,0x1059786154320,0x1059871645320,0x1059781645320]⟩) (.leaf ⟨[7,25,42,84,97,140,176,194,769],0x1221ab9548a9947839875746186542736a4654021330021,[0x3259873416502,0x3258973416502,0x3259876143052,0x3258976143052,0x3259871650342,0x3258971650342]⟩)) (.node (.leaf ⟨[19,28,38,74,97,133,176,265,770],0x32b391a71a946a982281658473547653765654014202103,[0x2ca9784653120,0x2d59874653120,0x27f9876240531,0x2f39867541320,0x2c89783514620,0x2de8975316420,0x2f49875364210,0x2f59876345210]⟩) (.leaf ⟨[21,26,38,76,97,137,176,259,578,896],0x1b322aa38649577836494752876455646540211301302,[0x40a9786250431,0x3c08976150432,0x40d9782516430]⟩))) (.node (.node (.leaf ⟨[7,25,42,52,76,146,321,641],0x23324ba91984a498565807376513476508176565210221043,[0x14c8975642301,0x1598967523401,0x14c9857624031,0x1599876532041,0x14c9857630421,0x1599876540231,0x14c8975603241,0x1598967504321,0x23f9876543210,0x2408976542130,0x2409867524310,0x2419876543210]⟩) (.leaf ⟨[13,22,67,88,100,138,161,273,290,896],0xb02a394293768a97182538751176456544651203004132,[0x3d29875362401,0x3d29785326410]⟩)) (.node (.leaf ⟨[19,37,70,137,148,266,321,524,546],0x3bb192a65128793714a9235678654874564654010203321,[0x2786879450123,0x2788765940231,0x2787684590312,0x2e18975436210,0x3529587346201,0x3525894736012,0x3745698743102,0x3528953476120,0x3749567483210,0x3746954873021,0x3816549873210]⟩) (.leaf ⟨[14,19,37,56,84,137,194,290,321,644,776],0x123ba479a8237658965278357465446503210114032,[0x42d9648713502,0x4349873265401]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,41,84,98,133,769],0x4322110890a98759673a84650937465287534761546540221130,[0x789847563201,0x788947563201,0x7a9786354021,0x7a7986354021,0x589857631240,0x8a9786521430,0x8a7986521430,0xca9864753210,0xcb9783562410,0xcb7983562410,0xaf9867543210,0xaf8967543210,0xcc9867325410,0xcd9786325410,0xcd7986325410,0xce9856734120,0xce8956734120,0xcf9867354210,0xcf8967354210,0xd09873645210,0xd08973645210]⟩) (.leaf ⟨[7,56,73,82,100,138,145,268,289,532,546,896],0x34ab2a19756825984736573652465012311443200,[]⟩)) (.leaf ⟨[11,21,38,88,161,194,268,304,577],0xb05291a02853714969836718454675037645625403132210,[0x29b7983415602,0x3859687543210,0x3628935674120,0x3427896240351,0x2f28943761520,0x37f8943516720,0x39f9876543210]⟩)) (.node (.leaf ⟨[21,26,38,41,67,76,385,656,800],0x4529a35a9810684287365034682164710756763012541320,[0x2899876215430,0x2c19784612530,0x2c19874165230]⟩) (.leaf ⟨[28,37,42,70,81,137,146,259,608,772],0x2a32b1784976a36598354876425647456541002313120,[0x4089683751420,0x4089687315402,0x3dc9867354201,0x3dc9863745210]⟩))) (.node (.node (.leaf ⟨[14,35,52,73,145,194,261,536],0x40a1022189a974573860387593654865417265465413302210,[0xfb9578624310,0x1ba9876543210,0x1a78974652031,0x1c77948625130,0x1319847261530,0x1019687351240,0x1c49627851430,0x1c89683715240,0x2079784365120,0x2138975342610,0x1729748256130,0x2208957324610,0x20f9876532140,0x2219875641320,0x2229857643210]⟩) (.leaf ⟨[25,42,52,76,82,97,131,261,644,770],0xba92815402178964033156747256548067363012543210,[0x3d89875461320,0x3d89874516320,0x3d89876154320,0x3d89871645320]⟩)) (.node (.leaf ⟨[14,37,73,82,131,148,273,296,546],0x124b9a182935768a4179352875437654568654031032021,[0x2cb9583764120,0x32c8973645201,0x3068579463120,0x33c9876532410,0x34c8947562310,0x33d9843276510,0x2f49763825410,0x3588964735210,0x3599786352410,0x35a9768543210]⟩) (.leaf ⟨[13,22,42,49,88,164,194,321,641,770],0x14024ba889798105028757356137652566543210443210,[0x3ff8961745032,0x3ff9816470532,0x3ff9816507432,0x3ff8961054732]⟩)))) (.node (.node (.node (.leaf ⟨[11,38,49,69,82,140,280,641],0x1032a9394b5807a74316527694625485738016576521041023,[0x1179856743201,0x11e9875634210,0xfb7986524031,0x1649876543120,0x1219873260541,0x1687986251340,0x1157982651430,0x1498952167430,0x1579783246510,0x1517983256410,0x1739867453120,0x17b9876534210,0x17f9864753210,0x1829875624310]⟩) (.leaf ⟨[25,38,67,76,133,146,296,560,769],0x124b21483a817a965985483755769276534654032030211,[0x3064897531602,0x3068479513062,0x3084829730561,0x3088492703651,0x3a69854076321,0x3949621875340,0x3946912857430]⟩)) (.node (.leaf ⟨[19,37,42,70,137,276,321,536,642],0x2419a2b90a09153846738562846575643075165303122104,[0x2919785316420,0x2917958314602,0x2f17834925610,0x3019843276510,0x3045984273601,0x3049548276310,0x30c7698235410]⟩) (.leaf ⟨[21,56,70,73,131,164,266,289,530,704],0x231494b8a279a75396547863875245646540130121320,[0x4166975842013,0x4207354968102,0x3d39483715620,0x3e69438617520]⟩))) (.node (.node (.leaf ⟨[19,41,52,69,134,200,266,769],0x210a13b95ba470986259824618375576047653465432012310,[0x1399873265401,0x1196789254301,0x1ca6752983401,0x1c66895471230,0x11d6798521430,0x2139682714530,0x2148973625140,0x2549638725410,0x25d8947635210,0x1f49682173540,0x2188973264150,0x25c9647382510,0x2689857463120]⟩) (.leaf ⟨[26,38,41,69,140,145,276,322,515,608],0x913a01287a95831628635745605726544654324031201,[0x3fc7496581203,0x3e59768354021,0x3fd9876543021]⟩)) (.node (.leaf ⟨[13,26,35,70,145,224,276,296,577],0x20ba313a2749657818754945628645371654654302100231,[0x35f9758623401,0x2d28923746510,0x3548597642301,0x2a17895264031,0x37e8943756120,0x3668935461720,0x2b27986214530,0x3899876542310]⟩) (.leaf ⟨[13,26,35,81,104,148,194,292,385,518,776],0xa1138272a8739659846157346574565203421043021,[0x4316987104235,0x4378937265014]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,81,161,194,259],0,[0x719874365210,0x4a9578364210,0x729867354210,0x4a9562847310,0x729852746310,0x739438765210,0x749837654210,0x759876543210,0x719847632510,0x4a9587632410,0x729876532410,0x739483672510,0x749873562410,0x4a9526483710,0x729825473610,0x759867452310,0x739475328610,0x749864327510,0x4a9534728610,0x729834627510,0x759853726410,0x4a9543276810,0x729843265710,0x759835274610,0x759842637510,0x759824365710]⟩) (.leaf ⟨[25,35,44,69,82,138,224,276,385,518,776],0x123b2a8a46793768935458275467546540120313120,[0x4356897314025,0x4376758914302]⟩)) (.leaf ⟨[14,25,82,100,131,176,261,296,577],0x3bb19127853762a6a945982548754376145654032031210,[0x3688974235601,0x3338495763210,0x33e7983615042,0x3788954736120,0x2799851740632,0x3678946731520,0x37c8596712340,0x35b9631847520,0x39a9876543210]⟩)) (.node (.leaf ⟨[11,22,44,88,97,133,273,386,546],0x12319ba8a97825376983547456147653265654042010213,[0x2979685734021,0x2b17986453021,0x29b8379456021,0x2b78749652310,0x2b89587631420,0x26f9867215430,0x2a19758624310,0x2b99876543210,0x2ba9786523410]⟩) (.leaf ⟨[13,19,38,74,148,161,280,352,577,896],0x3aa492197856537612856467235714654651020343021,[0x4026894270531,0x3e95749128360]⟩))) (.node (.node (.leaf ⟨[7,25,42,76,146,193,276,289],0,[0x1969685743210,0x1ae9865742310,0x1ae9578624310,0x1969867543120,0x1ae9687542130,0x1ae9756824130,0x1969658721430,0x1ae9856731420,0x1ae9587631240,0x1969876512430,0x1ae9678513420,0x1ae9765813240,0x2039876541320,0x2039867532410,0x2039685732140,0x2039658714320]⟩) (.leaf ⟨[37,42,70,73,131,148,268,273,530,608],0x4a13924873951a2659864712658755646530120304231,[0x3b97946581203,0x3d99657384021,0x3da9652784130,0x3db9876543021]⟩)) (.node (.leaf ⟨[7,25,44,84,98,138,193,274,289],0,[0x3359857643210,0x3369874653210,0x3369786435210,0x31d9783652410,0x3209873652410,0x32a9786352401,0x31d9876325410,0x3209786325410,0x32a9873625401,0x32a9875263410,0x32a9782536410,0x3379875432610]⟩) (.leaf ⟨[13,42,49,70,131,148,280,352,577,896],0x231ba23a6598448759765484563764526540123130012,[0x4146958724301,0x4147984265130,0x3ce9832760541]⟩)))) (.node (.node (.node (.leaf ⟨[19,28,37,42,70,137,321,896],0x31254baa834219860974136509875407658563276502114320,[0x1039874651320,0x1429785426310,0x1249867321540,0x1439687213540,0x1458976541320,0x14b9863715240,0x1509875634120,0x14b9863175420,0x1509875364210]⟩) (.leaf ⟨[14,37,50,84,152,193,259,521,800],0x1b21ba38a24793568975386545764276541654023013210,[0x3774893576201,0x3594839572601,0x3669638754021,0x3626938752041,0x2e78975260341,0x36f9684751230]⟩)) (.node (.leaf ⟨[7,25,42,52,76,82,161,448,769],0xb42a33491987605301628905875876127346654102524130,[0x2c18976423501,0x2c18976432051,0x2c18976450231,0x2c18976405321,0x2a68972064531]⟩) (.leaf ⟨[13,26,52,70,104,145,289,386,515,704],0x4a238a931712765814695263876547656450310242301,[0x4035389746210,0x4046389752410,0x3eb9683705412,0x3db6359817420]⟩))) (.node (.node (.leaf ⟨[21,26,38,67,161,200,268,769],0x21421b963a87b9086a8753419365874527650465431021320,[0x1c89538674201,0x1cd8927564301,0x1ba6793854021,0x1bc8937564021,0x25f9687451230,0x1589874326510,0x1e39687415230,0x1fb6798425310,0x24b9684715320,0x2596983725410,0x2549658713240,0x25d9857614320,0x2169674185230,0x2178974265310]⟩) (.leaf ⟨[21,26,41,76,98,131,176,321,388,518],0xa29102a78436198773165586406523754654324101320,[0x3ca8937650214,0x3f49874653210,0x3b58973615402,0x3e69857634210,0x3e89876354210,0x3f58943765210]⟩)) (.node (.leaf ⟨[19,28,42,70,97,133,176,265,832],0x102239ba83a6a98747365587148465176542654100320321,[0x3379837564210,0x3798957346210,0x31f9786254130,0x3248976145032,0x3259862571430,0x3469867321540]⟩) (.leaf ⟨[14,21,35,56,82,100,137,321,386,644,776],0xa3925a1476390612865085247361576412403534210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,21,41,112,193,259,642],0x41b0a9235b973a06189138778264053287654876546540212301,[0x5f9837265140,0x699487265130,0xde6987254130,0xac9482765130,0xe77952864130,0x939437865120,0xda6459873210,0x5f9837621540,0x699487621530,0xde6987521430,0xac9482671530,0xe77952681430,0x939437681520,0xda6459782310,0xb39425718630,0xf59487615320,0xb39425176830,0xf59487163520,0xf79342867510]⟩) (.leaf ⟨[35,44,69,82,134,152,224,265,276,522,529,800],0x2412ba75416795394635581876762350040142321,[]⟩)) (.leaf ⟨[14,49,67,84,152,162,261,521,800],0x1ab4a183295179365827726458675437654654032203011,[0x2769587624301,0x32c5987623401,0x3786938742051,0x3458973250641,0x2888593741260,0x3979753826140,0x3a37954821630]⟩)) (.node (.leaf ⟨[19,28,37,42,70,137,321,642,784],0x322a894a481965837587621376547635715654100224103,[0x2759648753021,0x2756984750312,0x2939876325410,0x2938967324501,0x2de8956723410,0x2d79865274310,0x2db7985364201,0x2db9758362410]⟩) (.leaf ⟨[7,41,52,76,82,138,145,290,321,644],0x12b39ab73a86893549876476535647456540122102103,[0x4079786510432,0x4088956710234,0x4139874562301,0x4139875426310,0x4069853276410,0x40c9873265410]⟩))) (.node (.node (.leaf ⟨[28,37,42,67,146,196,265,529],0x12b021ba393978538716a86549465287457654365403021021,[0xfb9687543102,0x18e5987634102,0x1cb7698532410,0x11c7698532140,0x1997983651420,0x1b87958620431,0x19d8974206531,0x1029687213540,0x1c79672813540,0x1739785261340,0x2137985146320,0x2119758361420,0x2338957326410,0x20c7698431520,0x2369875632140,0x2378957614320]⟩) (.leaf ⟨[11,21,56,76,97,134,274,385,546,704],0x13a20849a8194750276587261736505636540134224310,[0x3c39678345120,0x3e98369745021,0x3ef9578632410]⟩)) (.node (.leaf ⟨[19,37,42,73,84,134,280,641,770],0x1329b188a974a2863598254347647635651765401202013,[0x3295978643120,0x2d48957316420,0x2b75798314602,0x3608954276310,0x36d9785342601,0x36b5983276410,0x3628539274601,0x3719763825410]⟩) (.leaf ⟨[22,42,49,73,100,133,194,259,280,524,656],0x23b289a7a9635876237581546575464510410312032,[0x4309857246301,0x4318796350241,0x4329785643210]⟩)))) (.node (.node (.node (.leaf ⟨[28,37,42,70,81,131,265,530],0x20310ab1294a987a9763038564746518752456465413023210,[0x18e9876543120,0x18e8975634102,0x19b8796543021,0x1899863751420,0xfe7984651302,0x19c8976542301,0x1898967315402,0xfe9786415320,0x19c9875624310,0x1319874365210,0x19d9785463210,0x19d7984536201,0x1609876453210,0x19e8976435201,0x19f8796543210,0x19e9874653210,0x1608974635201,0x19f7895634201,0x1a09876543210]⟩) (.leaf ⟨[25,37,42,70,131,140,276,321,530,608],0x14a172a80927896138654576307354656523042431201,[0x3ba8597643021,0x3b48967325104,0x3bf9854736120,0x3c79647385120,0x3c99876543021]⟩)) (.node (.leaf ⟨[14,35,73,84,133,168,273,530,800],0xb1903a705968418137426306854276528765654231430201,[0x2849843765210,0x3019682745310,0x2eb8429673510,0x3159824673150,0x3168943762150]⟩) (.leaf ⟨[21,42,70,73,146,164,280,289,448,515],0x1044b32a8a9b9356827547825376545676541021133200,[0x3b29786542130,0x4239275468130,0x4239725641803,0x3c19782106543,0x4129678105432,0x3bb9571804623,0x3bb9751086432]⟩))) (.node (.node (.leaf ⟨[14,19,52,97,194,265,641,772],0x2bb2a171a4359864986527837561437657654365413002012,[0x1b18397265401,0x11d3976258401,0x1e99874621530,0x1fb9846731520,0x24d3689721450,0x2379846371520,0x2602689371450,0x22c2763891540,0x2129382617540,0x1853862719540,0x2346238917540,0x2397316289540]⟩) (.leaf ⟨[21,26,44,73,112,161,194,259,388,518],0xa11482a65927983032765870547516354654320143210,[0x3f68927561430,0x3fc9847653210,0x3f58925617430,0x3ea9876534210,0x3eb9867354120,0x3ff9863754210]⟩)) (.node (.leaf ⟨[14,19,37,88,162,193,265,532,800],0x3a291278b857a3694365816545764176254654100302213,[0x2d19583762410,0x3126984735201,0x3479583742160,0x3588439675120,0x35d7958641320,0x2bc9638714520]⟩) (.leaf ⟨[37,50,74,81,131,140,224,262,280,521,532],0x23910a2985a17397674065248387616554324132010,[0x4367689514203,0x4366785912430,0x4398759643210]⟩)))))))

private def subTree_7 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,84,97,385],0,[0x1a9875624310,0x1a9785624310,0x297985624310,0x1a9872456310,0x1a9782456310,0x297982456310,0x329876352410,0x329786352410,0x1a9876542130,0x1a9786542130,0x297986542130,0x1a9874265130,0x1a9784265130,0x297984265130,0x329873625140,0x329783625140,0x1a9872431560,0x1a9782431560,0x297982431560,0x329876341520,0x329786341520,0x1a9874213650,0x1a9784213650,0x297984213650,0x329873614250,0x329783614250,0x329874163520,0x329784163520,0x329871436250,0x329781436250]⟩) (.leaf ⟨[28,37,50,74,81,131,168,196,262,265,784],0x12b3ab973a868935498456747674565401212320103,[0x43b9685273140,0x43d9875463210]⟩)) (.leaf ⟨[13,38,49,74,131,152,276,321,608],0xb022a9a48193639758175583647652417654654103032201,[0x33e9876523401,0x36a9385674210,0x2729842765130,0x37a9857643120,0x2c39487261350,0x3709586741230,0x3699438167250,0x3959768532140]⟩)) (.node (.leaf ⟨[11,21,38,56,76,146,161,321,578],0x32a093a14858790726671531587086543746426015224103,[0x28c9867345021,0x28c8967435012,0x28f9876543210,0x2909867340521,0x2908967430512,0x2919876542310,0x28a8976524301,0x28a9876254310,0x2929876435210]⟩) (.leaf ⟨[13,56,70,81,131,164,266,289,530,704],0x312a9a257815982937684735176456544654230010312,[0x3d29487625130,0x4047354896021,0x3e59438615720]⟩))) (.node (.node (.leaf ⟨[26,35,44,70,81,133,265,656],0x203a024985a916948730386581754176547654265413023210,[0x1989746853210,0x1b99785642310,0x18a9685724130,0x1c09786543120,0x18c9862751430,0x19f7983650421,0x10f9687312540,0x1499863275140,0x1d69785462310,0x1d88973456210,0x16a9867451320,0x1dc9786451320,0x1df9863754210,0x1e29874653210]⟩) (.leaf ⟨[28,37,42,70,73,131,273,416,530,704],0x1a214a752894618346539572487657656530230143021,[0x3d08796543021,0x3d18795640321,0x3b09874326510]⟩)) (.node (.leaf ⟨[14,19,73,84,133,176,290,552,769],0x3bba2197a95189478263734651825667453465012034210,[0x2949843756201,0x2e94892763501,0x3073829574601,0x2a18497610532,0x30b8439571620,0x3149641837250,0x3136931845270]⟩) (.leaf ⟨[22,35,44,74,81,133,265,400,672,832],0xba2352917357689341476548165672547654010323210,[0x3fd9685721430]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,38,41,67,76,176,385],0,[0xff9867325410,0x1069876543210,0x1079867234150,0x1089876453120,0x1079867321450,0x1089876541320,0x1209785603421,0x1218976503421,0x1229876314520,0x1209785064321,0x1218976054321,0x1229876135420,0x1239876543210,0x1249876543210]⟩) (.leaf ⟨[14,25,35,82,100,133,200,304,769],0x31132a9079285684a576945734865187065625421303102,[0x35f9847652301,0x3608954762301,0x3418976415032,0x2b18976150432,0x3868965703421,0x3869875064231]⟩)) (.node (.leaf ⟨[14,25,52,69,104,146,161,259,578],0x203109ba8459839172854703826547651765645130242310,[0x2cb9867534120,0x2d68967534021,0x2b09875643210,0x29a9867531420,0x2d98967540321,0x2e79874652310,0x27e9782605431,0x2f39876524310,0x2a89876253410,0x2f69872563410,0x2f79876543210]⟩) (.leaf ⟨[28,37,42,70,81,131,265,448,530,672],0xb2243a38b57a621976498754376545686541001231302,[0x4198796543021,0x3cd6983741502,0x3cd9687314520]⟩))) (.node (.node (.leaf ⟨[13,22,35,74,100,145,392,769],0x520793a9a16378352198460714865027566734546510242013,[0x1656739852401,0x1666829754130,0x1229876430521,0x1186759821430,0x1596895270431,0x1ef9678315240,0x1f07986435120,0x2429685724310,0x2437984635210,0x23d8957364210,0x2449854671320]⟩) (.leaf ⟨[13,22,42,81,100,131,152,289,322,644],0x213a91274986a47598361836525746547650124330021,[0x3be9872651403,0x3da9876543201,0x3be9876215430,0x3da9875634210]⟩)) (.node (.leaf ⟨[21,42,70,73,146,164,280,289,515],0x311b92a86b9471a37698254726587534564654020033211,[0x26c7896542130,0x3748697345210,0x3748967432501,0x2709784106532,0x3296789105432,0x27c7893624501,0x27c7983265410,0x3769876543210,0x36a8974365201,0x36a8794632510,0x3829768325410]⟩) (.leaf ⟨[11,21,44,50,88,134,193,289,322,648,772],0x1ba3ba4294928563876274587565346520013114302,[0x4309537816402,0x4339873264510]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,28,38,82,133,289,577],0x4190185a297238a3476903765867405138564276546540211023,[0x439538476201,0x7d4935876201,0x805496387201,0x7c9583476021,0x7e6598374021,0x899785362410,0x5a9857462130,0x8e5897361420,0xcd8954761320,0xd18693752410,0xd29758462130,0xd36947852130,0xd48796452310,0xcb9867435120,0xd57986425310,0xd69768534120,0xd77965834210,0xd87895624310,0xae9854376210,0xb06947385120,0xd99863475210,0xda9875364210]⟩) (.leaf ⟨[28,37,42,70,81,137,146,259,352,388,560,584],0x13b289b73a5a93586845476765654021430212103,[]⟩)) (.leaf ⟨[11,38,49,76,152,193,261,530,800],0x2311b0a87b0749346a925842654865067513765043231120,[0x2e88493576210,0x3618539427610,0x35e7958634120,0x37f9683714250]⟩)) (.node (.leaf ⟨[11,21,38,56,76,146,193,289,322],0,[0x2c29543876210,0x2c39875643201,0x2c39785463210,0x2c49786542310,0x2c59876542301,0x2c59786452310,0x27e9873625401,0x2729786325401,0x27e9783265410,0x2729876235410,0x2c69875436210]⟩) (.leaf ⟨[28,38,41,74,81,133,146,259,608,772],0xa2234b781a76396598354876425647456541001323120,[0x40a9648750312,0x40f8957640312,0x4099687305421,0x3da9748365210,0x3dd9863745201]⟩))) (.node (.node (.leaf ⟨[14,19,41,84,162,193,261,776],0x1200bb2943a87a975198365083654576147652465413032210,[0x12a9473865210,0x1cf9863754210,0x1619867354120,0x1ca9837564120,0x1399847631520,0x2069678325410,0x2159867345210,0x17a9547816230,0x2239846735210,0x2249573286140,0x2259864375210]⟩) (.leaf ⟨[13,22,42,49,88,164,321,386,515,704],0x2bba44991127865317684652785346753653012004321,[0x3db7489356012,0x3db7498630521,0x3db7498503621,0x3db7489065312]⟩)) (.node (.leaf ⟨[13,22,74,97,152,162,273,292,515],0x211b9ba32a9576938784158275437654564654003102321,[0x2d69853674012,0x2767893465210,0x3527859643102,0x26d7986351402,0x34e7598642310,0x33c6798315420,0x33e7983624510,0x35b9786543210,0x30a8974632501,0x35c8794365210,0x35d9678534210]⟩) (.leaf ⟨[13,22,42,49,88,164,321,386,578,641],0xa4438918261a570290657815337625566542301443210,[0x4005639487021,0x4006593840721,0x4006593704821,0x4005639078421]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,67,145,196,289,776],0x321590a961283a873590487684165756206734546501420213,[0x12f9538764210,0x1418936754201,0x1189875364120,0x1229864721530,0x14b9874326510,0x1749876325410,0x1539572816340,0x15d8964735120,0x1809874265310,0x1849847265310]⟩) (.leaf ⟨[14,67,84,133,162,273,296,536,545],0x15b3a7a90602485207981684366714573625465321042310,[0x3573289564701,0x3572398654071,0x3a79853761420,0x3169512678430,0x3165921768340,0x38e2493715680,0x38e4239175860]⟩)) (.node (.leaf ⟨[37,42,70,81,131,148,265,536,770],0x3a28b2135ba4089084751963746108625675465103402321,[0x2f39843761520,0x3099578324610,0x2c19852467310,0x3029483276510,0x3055893274610,0x2ef9538276410,0x3086938275410,0x2f99532867410,0x2fd6932847510]⟩) (.leaf ⟨[11,21,38,76,152,224,274,321,545,642],0x4bb279163a5a932896573654872455646543101201032,[0x41b9627845013,0x4144398756120,0x4189587160432,0x3f26478932501,0x41f6973814520]⟩))) (.node (.node (.leaf ⟨[26,37,67,134,168,273,324,521],0x211b0b3988a40a28763976549852576147654365433212100,[0x13b9387265401,0x1be5968273401,0x11a6297854310,0x1cb5697824130,0x1739782416530,0x2016879421530,0x2509743826510,0x1817693825410,0x2616948732510,0x2186872195340,0x2317396285140,0x25e6843795210,0x2699436875210]⟩) (.leaf ⟨[14,25,37,84,104,162,193,259,530,772],0x13a192472a86397558461856234757656450231043201,[0x3dc9756481320,0x3e68976450321,0x3be8697105324,0x3fc9846725310]⟩)) (.node (.leaf ⟨[14,19,37,88,98,148,265,641,800],0x4b2a12839867b36a8735916548754176254654130002213,[0x3639538764210,0x3609684752031,0x3557983645021,0x2b19857260341,0x38a9865712340]⟩) (.leaf ⟨[19,28,38,69,74,176,265,386,545,644,832],0x14aa9933012807821760726556475664550321442130,[]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,81,131,289,578],0x12b029b0187a34a9576973560836751438762545646540132210,[0x769874365210,0x4c9857364210,0x776987354201,0x4c8953746201,0x779683745210,0x789768543210,0x787965834201,0x798796543210,0x4b9857632410,0x7a9687532410,0x7a6985723401,0x7b8943762501,0x7c9783652410,0x5c9768452310,0x7d7965842301,0x7e8796452310,0x7b9847326510,0x7c7986325401,0x7d9768524310,0x5c7964825301,0x7e7894625301,0x7f8942356710,0x808976253401,0x809872635410,0x819876543210]⟩) (.leaf ⟨[28,49,69,82,131,168,266,292,448,518,521],0x12b18ab39378a617952664538527546504403210231,[0x4326948703521,0x4336598704123,0x43f7895264130]⟩)) (.leaf ⟨[14,19,73,98,133,176,276,552,769],0x3b1321785a876b26a954984538741576254654012033210,[0x2e39538746201,0x3664928573601,0x32f5892673140,0x3738539741260,0x3855892614730,0x3909624837150,0x39b6941582730]⟩)) (.node (.leaf ⟨[11,44,70,81,133,146,280,289,546],0x3ab145218a3867953429768426548635175765020401213,[0x26d8976534012,0x2b29587463120,0x2909843760521,0x2b47983651420,0x2b87938651402,0x2809854276310,0x2a99732846510,0x2ae8954367201,0x2bb9786542310,0x2bc9768532410]⟩) (.leaf ⟨[7,41,50,74,81,140,276,385,704,800],0x5b14a223891477a863965148365872656540132004321,[0x3c49873265140,0x3d19876521430]⟩))) (.node (.node (.leaf ⟨[11,21,44,82,97,134,280,641],0x12302ab48ab9359a8728976576534584623765465401110032,[0x1b29786354201,0x1978976354201,0x1af9865724301,0x1b29783645021,0x1978973645021,0x1af9867542031,0x1c19864751320,0x1c27982651430,0x1c19867415230,0x1c27986215340,0x2049867453120,0x2059876542130,0x2049864735210,0x2059875624310]⟩) (.leaf ⟨[13,22,56,74,97,145,162,259,324,644],0x231295a7a186897398165746523756544650401323021,[0x3bc9638751402,0x3da9784652301,0x3b69873625410,0x3dc9876524310,0x3dd9876254301]⟩)) (.node (.leaf ⟨[19,28,38,74,97,133,265,386,560],0x1024b3298ba9869673586428375437654745654102101203,[0x31f9584763120,0x32b7983564021,0x32c9478653120,0x31e9857360421,0x32d9748652301,0x3369854726310,0x2c59584723610,0x3389875463210,0x3319785462310]⟩) (.leaf ⟨[14,25,82,100,131,168,261,304,577,896],0x1b3ab45276938a9532875476254876456540321120103,[0x4248973254601,0x3c79738604152,0x4145693817042,0x4189382650471]⟩)))) (.node (.node (.node (.leaf ⟨[7,25,42,52,76,82,161,769],0x4122aa94307398985727196065842306578371656401514032,[0x1229876324501,0x1228976324501,0x1229876342051,0x1228976342051,0x1229876350241,0x1228976350241,0x1229876305421,0x1228976305421,0x10d9786053421,0x10d7986053421,0x1569876543210,0x1568976543210]⟩) (.leaf ⟨[11,21,38,76,146,193,296,560,769],0x231bb29641875a76a935386548745176542654012300321,[0x30e9584673201,0x3805984736201,0x3809548763021,0x30e5948637021,0x3716948731520,0x3719684713250]⟩)) (.node (.leaf ⟨[21,26,38,41,67,140,208,352,769],0x20b1a3487b97a32698425806457156367150465301221430,[0x2a99876542301,0x2aa8957643201,0x2e78971456032,0x2b08971540632,0x2738974106532,0x2fb9876054321]⟩) (.leaf ⟨[13,42,52,70,88,145,289,386,515,704],0x2b10a63913740876a82597532864157506450342142310,[0x4025379486210,0x3e96389471502,0x4007489325610]⟩))) (.node (.node (.leaf ⟨[19,28,42,69,161,200,262,769],0x210014ba93a98a987298361548375576807652465423031120,[0x11c7693854201,0x1d19837564201,0x1cb7698354021,0x1d18926754031,0x2479873216450,0x1e49678325410,0x2556789325410,0x15e9673825140,0x2576783925140,0x1f99648715230,0x25e9857614230,0x22a9684275310,0x2629874265310]⟩) (.leaf ⟨[13,22,42,81,100,131,152,289,578,896],0x1aa223394754869157287315487657656540234110032,[0x3c39782651430,0x3c37986215403]⟩)) (.node (.leaf ⟨[22,35,44,74,81,133,265,400,608],0x322394b8a1769a675973186548715476542654010323210,[0x3588974653210,0x3638794652310,0x2ca9682754130,0x3729786543120,0x3417895620431,0x3509875461320]⟩) (.leaf ⟨[11,28,38,49,82,104,133,321,386,648,772],0xa3995812047137600862547354676162502413534210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,21,41,112,194,259,641],0x40ab941352893a27089632770184653187654876546542101302,[0x794968725310,0x794968273510,0xa08937265140,0x6c9587264130,0xa35978264130,0xd69483765120,0xee4952876130,0x949437865120,0xbb5469873120,0xa08937621540,0x6c9587621430,0xa35978621430,0xd69483671520,0xee4952781630,0x949437681520,0xbb5469781320,0xdf9436827510,0xf45379826410,0xdf9436285710,0xf45379284610,0xf85432987610]⟩) (.leaf ⟨[22,49,73,98,138,164,208,259,268,517,536,800],0xa2249b371a7689385574752465635014314123020,[]⟩)) (.leaf ⟨[26,38,73,84,133,168,259,529,800],0x124b2a93a98759868426553763765476543654031101220,[0x3469842765301,0x2885892736401,0x36a4829753601,0x32d9587641032,0x2775987631042,0x33b9628715430,0x3989751862340,0x3187942813560]⟩)) (.node (.leaf ⟨[11,21,38,56,76,146,193,289,578],0x50b1a23948473a8716923652187683645765645102004213,[0x2c39857634021,0x2c78965743102,0x2d39876543210,0x2c59867530421,0x2c88956731402,0x2d49876542310,0x27e9873604521,0x29f9876524301,0x2798967235401,0x2e09876534201]⟩) (.leaf ⟨[13,50,67,84,104,134,161,266,273,896],0x10b3aa3983644695298682754576427456542011001233,[0x4079487365210,0x40d9874365210,0x4079847632510,0x40d9784632510]⟩))) (.node (.node (.leaf ⟨[22,25,35,69,164,200,266,769],0x2100b3a275896b9843a1756429365875147645065432102103,[0x19a6792853401,0x1bc9847653201,0x1a25796841230,0x11d7698351420,0x1579874316250,0x14f9687315420,0x1ed6798415320,0x1d99683714520,0x2156793814520,0x1f89657813420,0x2349857614230,0x2209682374510,0x2388973265140]⟩) (.leaf ⟨[7,25,42,76,146,161,276,322,548,577],0x2a538b176348a92798365875434657546271001422103,[0x3dc9567840213,0x3dc5967480231,0x3ed5694870132,0x3af8975436210,0x3f19876543210]⟩)) (.node (.leaf ⟨[21,26,44,70,97,137,304,386,515],0x40b327a321a9878916984537156427654564654310020321,[0x32d7948653021,0x34e8697534012,0x3409784650321,0x3277984651320,0x2b27689530421,0x33d9863705421,0x2a07984615320,0x2a17958613420,0x3538967153420,0x3728974653210,0x3739786435210]⟩) (.leaf ⟨[35,52,70,81,104,133,138,265,274,524,656],0x1ba389273a526896452874547556465302103114032,[0x42d9738165402,0x4339786453210,0x4309732865410,0x4349784653210]⟩)))) (.node (.node (.node (.leaf ⟨[22,25,37,76,162,193,259,522],0x20b109ba38a912935763876254874507165456465423013210,[0x10b9538674120,0x1a17938564021,0x1a27598643012,0x19b9578362410,0x1a19537862410,0x1479875426310,0x1329678425310,0x1a36978425301,0x1a49684735210,0x1a56985742310,0x1a69748625310,0x1a78957624301,0x1619876543210,0x1639864375210,0x1a88975463210,0x1a99867453201,0x1aa9874653210,0x1ab9847653210]⟩) (.leaf ⟨[26,35,44,81,134,137,261,322,532,608],0x3a1272198497a45698653875417355626540130342210,[0x3b28497653120,0x3b48957306241,0x3c29587406213,0x3c09547826310,0x3c59648375201,0x3c89658743210]⟩)) (.node (.leaf ⟨[7,25,42,84,140,161,274,321,608],0x5429a1a19069483470356076522486538765165032231140,[0x29a9842765310,0x2ef9857642310,0x29a9487256130,0x2ef9586724130,0x2b59586731420,0x2b59857613240,0x3199768543210]⟩) (.leaf ⟨[25,38,69,82,140,161,259,304,522,704],0x4bb28a173a49356793528654872545646570113232100,[0x4116975834012,0x4208496573201,0x3be9874361520,0x3b99583762410]⟩))) (.node (.node (.leaf ⟨[11,21,97,162,324,385,524,530],0x1b418b27a3648a07295076986513437657625465432301210,[0x1f06978312540,0x1f06793821450,0x1f06839712540,0x1f06387921450,0x1769276381450,0x1769632781450,0x1769367218540,0x1769723618540,0x2673276189450,0x2673721698540]⟩) (.leaf ⟨[14,25,52,69,104,146,161,259,578,896],0x2b00a133987a1269875085326476157656454130242310,[0x3d29782605431]⟩)) (.node (.leaf ⟨[14,19,84,97,137,162,261,536,800],0x2b3ab27619875a358246914658751476354654100032312,[0x2cd9482657301,0x3116982734501,0x3516948752031,0x3489683741250,0x37a9628715430,0x38f9523786140,0x3908954723610]⟩) (.leaf ⟨[35,44,69,82,137,148,266,273,518,608,896],0x1a31a25376296598238461547565476504342130201,[0x4395876923104]⟩)))))))

private def subTree_8 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,84,161,321],0,[0x129837624510,0x129386715420,0x2a7895624310,0x1c9832657410,0x2b8792645310,0x229538274610,0x2d9876352410,0x339785642310,0x129837651240,0x129386742150,0x2a7986542130,0x1c9386275140,0x2b8976254130,0x229352847160,0x339876524130,0x2d9783625140,0x1c9832641570,0x2b8792631450,0x229538261740,0x2d9876341520,0x339785631420,0x1c9386214750,0x2b8976213540,0x229352816470,0x339876513240,0x2d9783614250,0x319872165430,0x369786153420,0x369871635240,0x399876543210]⟩) (.leaf ⟨[28,41,50,69,74,134,145,259,292,592,648],0x321b8a37ba658974398556447674565410232021103,[0x43c9863254170,0x4279865743210]⟩)) (.leaf ⟨[7,41,50,76,81,138,148,352,769],0x1223a1984a7689359487584613765476542654012330021,[0x32b8971463502,0x32b8974136052,0x2c79784310652,0x3268976510432,0x36d9876034521,0x36d9870643251]⟩)) (.node (.leaf ⟨[22,25,35,44,69,74,176,385,770],0x42093a598a34119650385760782651763624764102524310,[0x2839867345120,0x28a8967340521,0x2719783605421,0x28d7985604312,0x2909785063421,0x2938976053421,0x2949876543210]⟩) (.leaf ⟨[11,21,38,76,152,224,274,385,545,578],0x132b8a27ba39468164579452485166753652040130321,[0x3ff5927486031,0x4013498756102,0x3f89478160532,0x3f96479832501]⟩))) (.node (.node (.leaf ⟨[19,28,38,74,97,133,265,896],0x211332ba79858967498762194650875407635465402131230,[0x18d9583762140,0x1a09874653120,0x18d9857361240,0x1a09786451320,0x14a9867325140,0x1d69687215340,0x1da9876534120,0x1d69862713540,0x14a9683721540,0x1da9785631420]⟩) (.leaf ⟨[28,37,42,70,73,145,259,416,530,704],0x4a298a112594673876573516872455646530130243210,[0x3c88697543102,0x3c98697541302,0x3b49874316520,0x3d39683725410]⟩)) (.node (.leaf ⟨[25,42,52,67,76,133,146,262,289],0,[0x31d9648752130,0x31e9867543102,0x31e9687453120,0x31d9684725310,0x31e9876534012,0x31e9678435210,0x31d9854376210,0x31e9786354021,0x31e9768345201,0x2c29876543210,0x31f9876543102,0x31f9786453120,0x31f9768435210]⟩) (.leaf ⟨[22,35,44,74,81,133,265,400,704,800],0xba34a3297417698758265457264763546540121030321,[0x3da9372845160,0x41c9685721430]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,38,41,67,76,176,769],0xb149330a22a849725805867367214017688635745601513402,[0x1069876453201,0x1068976453201,0x1089876452031,0x1088976452031,0x1089876540231,0x1088976540231,0x1219785602431,0x1217985602431,0x1219785064231,0x1217985064231,0x1259876543210,0x1258976543210]⟩) (.leaf ⟨[28,37,42,70,81,137,274,642,769],0x231931a2a590750876489543746514826567065401323210,[0x3689658743021,0x2a89684730521,0x3536983750412,0x2a89867403512,0x3536897305421,0x3a99874365201,0x3a99783456210,0x3aa7984365210,0x3ab8649372510,0x3ab8463927501]⟩)) (.node (.leaf ⟨[21,26,38,67,76,137,176,289,448],0,[0x2d69827634510,0x2e49876543210,0x2d99827643150,0x2ea9875463120,0x2809867231540,0x2a99865741230,0x2799862713540,0x2f49857413620,0x2f69872165340]⟩) (.leaf ⟨[28,38,49,69,74,137,259,416,530,704],0x23328ba497a1759465278654875435646541001230321,[0x4148697534102,0x3cc7986350412,0x41c8695742301,0x40f9683715420]⟩))) (.node (.node (.leaf ⟨[22,35,44,69,74,152,273,641],0x125309ba452187948730834650976486156735276502143210,[0x1639756824301,0x1649785634201,0x1639758624031,0x1649786534021,0x2459786541320,0x10d9875406321,0x1a57986305241,0x1a57983605421,0x23f8963275410,0x23e9784365210,0x2407984365210,0x2429867425130,0x2439876534120,0x2429864725310,0x2439875634210]⟩) (.leaf ⟨[7,28,41,82,100,138,145,290,321,644],0x4aa298179386197428645743653755616520133220014,[0x3c29872650431,0x3d99876542301,0x3c29876205413,0x3d99875624310]⟩)) (.node (.leaf ⟨[41,52,69,74,134,145,259,280,546],0x211b3ba94a9862937647851827537654564654002313021,[0x33c7986451032,0x3749478356120,0x3749837462510,0x3759785624310,0x2809843176520,0x2799483175620,0x2d69438157620,0x2ea9632874510,0x35c9865374210,0x3669786452310,0x3839768524310]⟩) (.leaf ⟨[26,38,41,69,131,140,273,322,532,608,896],0x136aa12959276843655872137575646504231420310,[0x42c9847526130,0x42e9735816204]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,25,50,100,131,261,577],0x25ba141029ba3839807083765937642587654761546540231210,[0x779483675201,0x795397864210,0x419857634021,0x775897624031,0x7e5936874120,0xc89857362410,0xcb9587361240,0xd56987251430,0xa09854761320,0x908593761240,0x6a9548761320,0xa16947851320,0xb96497851230,0xdb8953726410,0xdc8593726140,0xdd9658724310,0xde7958624310,0xdf7598614230,0xe09768354210,0xe18976245310,0xe28796254130,0xe39563784120,0xe49875643210]⟩) (.leaf ⟨[7,25,44,84,98,138,193,274,289,388,560,584],0x842296b573a05b470604816ba7563a183718965ab0,[]⟩)) (.leaf ⟨[11,38,69,88,146,161,273,524,800],0x1223ba84517809467965857123865067354465041323210,[0x2d19582736401,0x2f86982754301,0x3509528467130,0x2f09628741530,0x3879523716840,0x39d8943762510]⟩)) (.node (.leaf ⟨[21,26,35,44,70,137,321,386,560],0x219a4a39348712756896456735158732756465012004321,[0x2737948653012,0x2969487563102,0x2737984650321,0x2969478561320,0x2c79865724310,0x2c89856273410,0x2c99876543210]⟩) (.leaf ⟨[28,37,42,70,81,137,146,259,608,896],0x2a32b14986a3759836456742876547456540112303021,[0x40a9783651420,0x40a9786315402]⟩))) (.node (.node (.leaf ⟨[11,44,49,70,146,193,261,536],0x30b10aba352498a92743913682605487656714576542120013,[0x12d9687254301,0x14c6978243501,0x1ce9876534210,0x1a88936754120,0x13f9683751240,0x1b59628751430,0x1bf9763815420,0x1e09784265130,0x2208974253610,0x2249748265310,0x2268957423610,0x2279876541230,0x2239875643210,0x2289857623410]⟩) (.leaf ⟨[26,41,52,76,81,133,162,259,578,772],0x2a00391785a72495603861587254167456534123043210,[0x3e09857461230,0x3e48967540321,0x3dd9758416320,0x3e88967405321,0x3b79782065431,0x3eb9861754320]⟩)) (.node (.leaf ⟨[21,44,70,73,146,161,266,304,515],0x20a132a19859470903685717465238564675465140233210,[0x2f69638547012,0x29c7938654021,0x34f8597643012,0x33c6897520431,0x34b7948652310,0x2a57984625310,0x3537984265310,0x35b9752864301,0x3598954763210,0x3059786543201,0x35e9768325410]⟩) (.leaf ⟨[21,38,56,73,138,196,274,289,578,641],0x5b1a0217a363965048165974586723746253243401210,[0x3d89687540132,0x3d86954871032,0x4003456879021,0x4004387560921]⟩)))) (.node (.node (.node (.leaf ⟨[38,41,69,74,131,148,273,536],0xb0931a285493207a4691587637286463751076565412034102,[0x11f9875643210,0x10b9786542130,0x1679857634120,0x1639726851430,0x1479873216450,0x1239843176520,0x1529783265410,0x15b8973465210,0x16a9728356140,0x16e8947365120,0x17c9876543210,0x1779732856140,0x17d8943765210,0x1839875642310,0x1849857624130]⟩) (.leaf ⟨[25,38,69,82,131,168,268,560,769],0x1442a1989a7145376296538658753476254654300203211,[0x3524879531602,0x2a09837615042,0x3785829374061,0x2bd4892730561,0x3678429603751,0x3ac9583067241,0x3989631874250,0x3976941528730]⟩)) (.node (.leaf ⟨[19,28,37,73,112,134,266,385,546],0x32a591a4918378926281657463553746675465001242103,[0x2cb9685743021,0x2e77986534012,0x2ff8479653012,0x26f9758360421,0x3008749652301,0x2b78967415320,0x2b89678524310,0x30d9876534210,0x30e9786532410]⟩) (.leaf ⟨[25,42,84,97,131,140,261,274,548,578],0x3b1a8b2752961a3469824584635476157654102030321,[0x3b79682751430,0x41f7498651230,0x3b79867215340,0x41f7946815320,0x41b9648175230,0x41b9461857320,0x4229876543210]⟩))) (.node (.node (.leaf ⟨[11,28,49,98,133,262,577,896],0x241342ab988a9735186709815624765403765465403211230,[0x13c9847625301,0x1194987625310,0x1ca4985267130,0x17b9857261340,0x2519587361420,0x1795987261430,0x2158952761340,0x2559584762310,0x2258952716340,0x2659584726310]⟩) (.leaf ⟨[21,26,38,67,76,161,304,386,521,704],0x3901a2a982358464763506751257607156451340240321,[0x3e78796543120]⟩)) (.node (.leaf ⟨[19,28,38,74,137,176,261,352,577],0x40bb3a1a92386a2897365761458175429654654210030321,[0x3699538764201,0x2b98947632501,0x37e8394765201,0x3409852763041,0x3518957623041,0x3538976240531,0x3348495761230,0x3679587604231,0x38a9876543210]⟩) (.leaf ⟨[25,37,50,74,84,131,168,321,388,518,776],0xa12a923548685761792456338517546504134002321,[0x4348927605314,0x42f7982164503,0x4379820765341]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[19,28,38,74,97,133,265],0,[0x739758643210,0x7b9876543210,0x7b9785642310,0x719784653120,0x769874653120,0x7a9786543120,0x719876451320,0x769786451320,0x7a9875641320,0x509867425130,0x829786324510,0x839876543210,0x829873625410,0x509684721530,0x839785642310,0x5d9876542130,0x849876543120,0x849785641320,0x859876453210,0x869876453210,0x879786452310,0x859784652310,0x879874653210,0x869784652310,0x889876543210]⟩) (.leaf ⟨[13,26,35,84,104,145,164,321,386,518,776],0x789189122b50640550b42a24b360674573ab97681190,[0x4309687203541,0x43e8976213054,0x43f8943675120]⟩)) (.leaf ⟨[11,21,70,97,152,162,268,560,769],0x3221a3781b875ba68954984255761476543654013203021,[0x2e19587614320,0x3715839724061,0x3803892751460,0x2ba8492715360,0x39a9652874130,0x39b6952148730]⟩)) (.node (.leaf ⟨[19,28,37,70,162,193,265,522,784],0x52a10b198a90482476682157465343765375065312302104,[0x29d9647853021,0x29d6948753012,0x2819875460321,0x2919875426310,0x2af9783465210,0x2af7984365201]⟩) (.leaf ⟨[13,38,49,74,131,148,280,352,577,896],0x41b31a247a28539769653478265876516540312420031,[0x3c96958724301,0x3c59837160452,0x4017893061542]⟩))) (.node (.node (.leaf ⟨[7,41,50,76,81,138,276,385],0,[0x1279582746310,0x1c29875642310,0x1b59578624310,0x1279857264130,0x1c29786524130,0x1b59756842130,0x19b9876521430,0x1b09576841230,0x1b09758614320,0x1d49854271630,0x1d49582417360,0x2069876543210,0x1ea9867532410,0x2079687514320,0x2079865741230,0x1ea9685723140]⟩) (.leaf ⟨[37,42,70,81,131,140,265,274,532,608],0x12ba92108395798358461637055727564654301432120,[0x3c28956327104,0x3d69657284301,0x3de9643785210,0x3df9876543210]⟩)) (.node (.leaf ⟨[21,42,70,97,137,146,259,268,560],0xb011a34297a9841385683655672427654745654202030311,[0x31e9847365201,0x32e9748653201,0x31e9874632510,0x32e9784562310,0x2729583726401,0x2729538274610,0x3379635782410,0x3399865743210,0x3389684573210,0x3389648752301]⟩) (.leaf ⟨[7,41,74,84,145,162,280,292,577,896],0x123b2a4976b482a375984576543876546540312310102,[0x3c85963824710,0x3e29837561042,0x3c87893640152,0x4204758106392]⟩)))) (.node (.node (.node (.leaf ⟨[22,25,37,42,67,140,208,769],0x3122b64970a84593807a546290516487358165376501224130,[0x10f9857642301,0x10f8957642301,0x1399875634021,0x1398975634021,0x13d9875640321,0x13d8975640321,0x1309876305421,0x1308976305421,0x1579876542310,0x1578976542310,0x1589867541230,0x1588967541230]⟩) (.leaf ⟨[11,22,76,97,133,162,280,560,769],0x2bb251841a387a368965984257651437654654013032021,[0x30d9582763401,0x35a5982376401,0x34f9478265031,0x3675928671430,0x3a99835706241,0x3969621785340,0x38c6912587430]⟩)) (.node (.leaf ⟨[19,28,37,42,70,137,208,352,769],0x301ba8594928293676435507164856017652645201334120,[0x2ea9847562301,0x2ee8957642301,0x2e49857642031,0x2e58957642031,0x2a88971650342,0x2858976105432,0x2fb8967052431]⟩) (.leaf ⟨[26,38,49,67,76,133,336,386,521,672],0x1b238ba49363875975482654746525646542010312103,[0x3f36987524130,0x4047946583210,0x4169786351402]⟩))) (.node (.node (.leaf ⟨[19,28,38,74,161,321,388,521],0x2b0ab39180a425916783527647845036751765465420133210,[0x1cd5938672401,0x11f6395872401,0x2485793862140,0x1c99486270531,0x1e39874326510,0x24c9578216430,0x2516987413520,0x1f89842716530,0x15f6894721530,0x25b7958612430,0x2587596812430,0x22c6893472510,0x2637496285310,0x2306941872530]⟩) (.leaf ⟨[37,42,70,81,137,148,268,274,515,608],0x1a219a208397698358471736055726544654304312120,[0x3f67895623410,0x3ea9658374012,0x3ea9563847021,0x3f79786543021]⟩)) (.node (.leaf ⟨[14,19,41,84,98,133,280,416,577],0x40b3272381a87a9598463816545716476254654310002213,[0x3388973564210,0x37a8794632501,0x3277984265031,0x3518795634120,0x3239872650431,0x3548975641320,0x2a07894205631,0x2b98974615230]⟩) (.leaf ⟨[22,42,49,67,88,100,133,265,386,648,772],0x3015aa91037694820827156528376547642301542310,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[21,41,70,112,138,259,641],0x1244015a9a903603984965717286533875264876546543202110,[0x7e3957826401,0x444958273610,0x929487652130,0xbd4958671230,0xae8937265140,0xcf9487256130,0xd94987256130,0x959437865210,0xe84358976210,0xb79487521630,0xbf4958621730,0xd79483672510,0xe14952781630,0x705439781620,0xb89438725610,0xf55369827410,0x6f9438275610,0xf25369284710,0xd89432876510,0xf65462987310]⟩) (.leaf ⟨[19,44,69,88,134,161,265,290,400,522,532,608],0x235b7a269a2489185745653375465140041313022,[]⟩)) (.leaf ⟨[11,21,82,97,134,168,268,560,769],0x123a250984a1073969854745620675487615653403122310,[0x3069387264510,0x2f94892637150,0x3554892531760,0x37d9648713250,0x3a49653874120,0x3916951328740]⟩)) (.node (.leaf ⟨[14,19,41,52,69,152,322,385,546],0x31a348299a8419835256715476378256675465012004231,[0x2857968543021,0x2968497365021,0x2d37986450312,0x2e18679432510,0x2d47986405312,0x2e28679423510,0x2799876145320,0x2e39876543210]⟩) (.leaf ⟨[22,42,49,67,76,133,265,386,592,672],0x134b83a9674a963285682754576247456542013012103,[0x40a9468375201,0x4149475863201,0x4099847632510,0x3c79583274601]⟩))) (.node (.node (.leaf ⟨[19,28,42,69,161,322,388,521],0x30bb27298a8131a98794237658165457647654365431002201,[0x10c5896743201,0x11f5938672410,0x1c05978362140,0x1919842761350,0x1d89873216540,0x1f99587216430,0x1556987321540,0x1e69843716250,0x17b6893712540,0x20d6948712350,0x2126597812340,0x2226984271530,0x2397598361420,0x23a6941873250]⟩) (.leaf ⟨[7,28,41,82,138,193,273,292,546,580],0x32538ba72497a13698645845632757696541041012203,[0x3bf9683750241,0x3e67698451023,0x3b69867305421,0x3ee7964815302,0x3f29785634012]⟩)) (.node (.leaf ⟨[21,44,73,82,134,161,266,304,515],0x10bb2394182a976a98178528375437654564654201303021,[0x3409683754012,0x2777983654021,0x3747589643012,0x27e9857610432,0x26d6897510432,0x3447948561320,0x2a27948526310,0x3757984256310,0x3769752864310,0x3778954763210,0x30b9786532401,0x3789768354210]⟩) (.leaf ⟨[21,26,35,44,70,112,137,321,386,644,776],0x1a43a99264318768436275128567556420103534201,[]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,67,161,196,273,770],0x302241b97ba8591764a9361578635248759356465410023021,[0x18e9487365120,0x1a28975364021,0x1309875632410,0x1ac9857632410,0x1ad7598623401,0x1ae9583762410,0x1af8974562301,0x1b09548672310,0x1b18946573210,0x1b29874326510,0x1b37698325410,0x1627584926310,0x1b49845736210,0x1b59583276410,0x1b68964375210]⟩) (.leaf ⟨[26,44,49,67,84,137,162,261,518,776],0x213a18a020987630765986515724657536454204331210,[0x3ca9768514230,0x3cb7968514302,0x3b59786154230,0x3b67986154203,0x3cc9876543210,0x3cd8967453201]⟩)) (.node (.leaf ⟨[13,19,38,74,97,148,280,641,800],0x2357a988a96134718476928354673571625654100224031,[0x2b99658734201,0x2ee9783654021,0x2cd6982475130,0x2a08957261340,0x3117982615430,0x31a9865743210]⟩) (.leaf ⟨[28,37,70,73,146,168,273,290,515,704],0x21349a379a15983827541856476526547654320012013,[0x41b9438657012,0x3c85396748021,0x4247498562310,0x3cb9874106532,0x3ba6978105423]⟩))) (.node (.node (.leaf ⟨[14,19,41,52,194,321,641,772],0x2bb71a4394518670a81257937506482657653465403123201,[0x1648397265401,0x1643879265401,0x1f29874621530,0x1f28947621530,0x2437398621450,0x2433789621450,0x21a3762891540,0x21a7326891540,0x1863762819540,0x1867326819540,0x21d2761389540,0x21d7216389540]⟩) (.leaf ⟨[14,19,52,69,88,137,289,386,546,704],0x31aa037491729655826182750076456534650421342301,[0x3fd7489356102,0x3ec9368741520,0x3fe7598306421]⟩)) (.node (.leaf ⟨[11,22,76,98,145,168,261,304,577],0x4ab291938a1472873765935648416576254654013023201,[0x2a99248736501,0x3708934762501,0x35a8394756201,0x3537894165032,0x3338954762031,0x34e7985610432,0x2bd8594760231,0x35b9650782341,0x3919786543210]⟩) (.leaf ⟨[13,19,42,88,100,148,193,289,386,518,776],0x2ab3a18327689569845274557446565301214301302,[0x4357986213054,0x4397849365120]⟩)))))))

private def subTree_9 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,176,769],0x52a40b1923249816857a73619368725890756408736546b4100321,[0x139873265410,0x1b7498265310,0x1b4798265310,0x2c9874652310,0x238593762410,0x235893762410,0x349758436210,0x347958436210,0x139873625140,0x1b7498625130,0x1b4798625130,0x2c9874562130,0x238593672140,0x235893672140,0x349758346120,0x347958346120,0x1e8597621430,0x1e5897621430,0x1e8597261340,0x1e5897261340,0x379768541320,0x377968541320,0x338692714530,0x336892714530,0x338692174350,0x336892174350,0x3a9876543210,0x3a8976543210]⟩) (.leaf ⟨[28,42,49,70,73,131,164,261,274,592,648],0x32138ab7ba658975398456447674565410202321103,[0x43d9785246130,0x43e9678435120,0x4309864753120]⟩)) (.leaf ⟨[13,26,49,70,131,164,296,336,577],0x21ba91982a3794755836826543756476451654013032201,[0x32e8976254301,0x36f8594723610,0x32c7984615032,0x3719786532140,0x2799842760531,0x3648947561320,0x36b8945716320,0x3969876453210]⟩)) (.node (.leaf ⟨[21,26,38,41,67,76,385,642,784],0x47aa38591603021578594762037618462674365201524310,[0x2899874326510,0x27a9847326510,0x28f9863725410,0x2929865273410,0x2949785463210,0x2947985462301]⟩) (.leaf ⟨[26,44,49,73,131,196,261,322,532,546],0x12a1893075a7695408536174625382754653440213210,[0x3d89546870321,0x3ff7968540231,0x3ff7698450321,0x3ff9547816230,0x3ff9457186320,0x4009874653210]⟩))) (.node (.node (.leaf ⟨[7,26,44,84,98,137,273,545],0x12b3a8b034091786327a746594563487058265176501242103,[0x1159876542301,0x1688976352401,0x16b7896245301,0x1689876532041,0x1158976452031,0x16b8796425031,0x1479785640231,0x1477985460321,0x18f8796541320,0xfe9867103542,0x1a58976513240,0x1a59876153420,0x1e39785634120,0x1e37985364210,0x1e47895346210,0x1e59876541320]⟩) (.leaf ⟨[19,28,37,42,70,73,112,385,642,772],0xa853498103940928321475627105767654360126524130,[]⟩)) (.node (.leaf ⟨[28,41,50,69,74,134,145,259,548],0x2130b231989a876a96514875287634564745654010203321,[0x31e9857642301,0x3208957641023,0x3219876543201,0x31e9875624310,0x3208975614032,0x3219867534210,0x3228964275130,0x26f9876354201,0x26f9867345210,0x2ca9865743210,0x3238976543021,0x3249876543201,0x3249867534210]⟩) (.leaf ⟨[13,22,35,74,145,224,280,292,577,896],0x2a31a3927758196545476368524871654654302100231,[0x3e76983072541,0x3ec4758029361]⟩)))) (.node (.node (.node (.leaf ⟨[22,25,35,44,69,74,385,656],0x5a3294317248a568208456369017217659837676410534120,[0x1099785642310,0x1099786542130,0x10a9786541320,0x1059875316420,0x1229786315240,0x1229783615420,0x1239875461320,0x1249785461320,0x1257985461320,0x1269786453120,0x1269784653210]⟩) (.leaf ⟨[11,21,38,76,112,146,168,321,641],0x3011032a9b495a9747628528744856087651653421303210,[0x3408971645302,0x36d8967534210,0x3409817654032,0x36d9876543120,0x2979876501342,0x2978967510432,0x3868967451230,0x3869876415320,0x3a98967154320]⟩)) (.node (.leaf ⟨[21,26,38,67,76,137,176,289,704],0x132209ba8937748559462857106815307645465031241230,[0x2cb9827634501,0x2e59876543210,0x29a9827634051,0x2ee9876543120,0x2808967230451,0x2aa9876541320,0x2729872603541,0x2f59867513420]⟩) (.leaf ⟨[35,56,69,74,134,145,265,276,524,530],0xa22189a17390458536477366404821655764503232110,[0x3f68956723410,0x3f68795631240,0x3f66897541302,0x3f68679514320,0x3f67859613204,0x3f66589710432,0x3f68567942130,0x3f65876924103,0x3f67596821034,0x3f65769812043]⟩))) (.node (.node (.leaf ⟨[19,28,37,42,70,193,392,769],0x3143b9a2a98a4816098472358675720651765365420142310,[0x1678935674201,0x1678935764021,0x2458974651320,0x1569875426310,0x23e9867215430,0x2409687215430,0x2416897325410,0x1f19683715240,0x1f27984635120,0x2448957614230,0x1f19683175420,0x1f27984365210,0x2448957164320]⟩) (.leaf ⟨[21,26,35,44,70,137,321,386,560,704],0xa39a74924325678145618265576136547651023004132,[0x3db9487563210,0x3db9478562301]⟩)) (.node (.leaf ⟨[21,44,73,82,138,161,262,304,515],0xb0aa83952181904208612673746543765765645142303210,[0x2809853764021,0x27b7983654120,0x3437938564120,0x26d7986520431,0x3818697541320,0x34f7938625410,0x3687983254610,0x35b9843762510,0x2ec8954762310,0x36f9786534201,0x3849768354210]⟩) (.leaf ⟨[26,35,44,69,134,137,273,322,532,608,896],0xba2932485a476937657165287456465301231410320,[0x42a9857426130,0x4359735826401]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,44,82,97,134,769],0x51241b0923ba98a96372847659376541875a2763546a40110032,[0x7b9785264301,0x7b7985264301,0x7b9782546031,0x7b7982546031,0xc59857642310,0x979785621430,0x977985621430,0xcc9874652310,0x999782651430,0x997982651430,0xd29867453120,0xd28967453120,0xcc9876425130,0x999786215340,0x997986215340,0xd29864735210,0xd28964735210,0xdd9876354120,0xdd8976354120,0xdd9873645210,0xdd8973645210]⟩) (.leaf ⟨[7,56,73,82,100,138,145,276,289,524,546,896],0x30bb7a5248106211965139838647a125a85497ab00,[]⟩)) (.leaf ⟨[38,41,69,82,131,152,273,524,800],0x12b391743b8725a64a95328657615487654654032031012,[0x2989578632401,0x36a9628573140,0x3629682731450,0x2aa9842157630,0x2fa9532816740,0x3908923764510]⟩)) (.node (.leaf ⟨[28,37,42,70,81,137,146,259,352],0,[0x2c29638754210,0x2ca9876543210,0x2c79784365210,0x26f9873652410,0x2cb9785462310,0x26f9876325401,0x2cb9784526301,0x2979876254310,0x2979872645301,0x2cc9876543210]⟩) (.leaf ⟨[21,42,67,76,134,161,265,274,536,548],0x311a9a286897412376984356455727564654203030211,[0x3af7986413052,0x3ca9865732401,0x3ca9685374210,0x4109564782310,0x4117965482031,0x4117695840213,0x4128769543210]⟩))) (.node (.node (.leaf ⟨[35,44,69,82,137,148,266,273],0,[0x1a19876543210,0x1c89657823410,0x1c89568732140,0x1a19657821340,0x1c89785641320,0x1c89876514230,0x1489814356270,0x1489183465720,0x2249876543210,0x1489348172560,0x1f39758632140,0x1f39687541320,0x1489431827650,0x1f39865714230,0x1f39576823410,0x2249657821340]⟩) (.leaf ⟨[21,26,38,41,67,140,208,352,385,770],0x3a00a94179252864856081735276541656534213004321,[0x3e39872546130,0x3e69872541630,0x3b99874216530,0x3eb9826175430]⟩)) (.node (.leaf ⟨[22,37,42,81,140,194,259,521,784],0x2b31b36812879a5416a9527865487354564654012023301,[0x2969683754021,0x34a6983754120,0x3039583762401,0x2f39857326401,0x3588693247501,0x35c7893246510,0x3549658274301,0x3566958372401]⟩) (.leaf ⟨[14,21,41,82,100,152,162,321,641,770],0x21321385a769587a95418465248365677650412003321,[0x41b9817564032,0x41b8971650432,0x3dd9876015423,0x3dd8967104523]⟩)))) (.node (.node (.node (.leaf ⟨[22,25,37,42,67,196,385,776],0x233aa19598482703696487157562486531706564512034102,[0x11a9837564210,0x1249874316520,0x14a9857216430,0x14d9687215430,0x15c7986235410,0x1699572816430,0x16f8974625310,0x1769846715230,0x1709683175420,0x17e8974265310,0x1819846175320]⟩) (.leaf ⟨[14,67,84,145,162,261,296,536,545],0x144192a73b9874a81926583657625437654654302001321,[0x2a29387625401,0x3733289574601,0x35d3928647150,0x3aa9842761530,0x3189512678430,0x3134921738650,0x39a2391865470,0x38a4239175860]⟩)) (.node (.leaf ⟨[13,26,38,67,148,161,273,328,608],0x132291ba9058394707465638514576280654765043211320,[0x2cc9538726410,0x3019847635210,0x2e89386742501,0x30e9586743120,0x2ba9857641320,0x30f9867524310]⟩) (.leaf ⟨[26,38,41,67,84,133,200,273,416,770],0x10293ab94a363985287547465875425646541200312103,[0x3bc9487652130,0x40f9874652130,0x4119876215430,0x41b9824715630,0x4189872165430]⟩))) (.node (.node (.leaf ⟨[7,25,42,84,161,321,642,772],0x1230bba5309469875a86324941637726058716546540211203,[0x1597395826410,0x1597938562140,0x1fe9832671540,0x2535791862340,0x2017319682540,0x1fe9386217450,0x2535978126430,0x2017136928450,0x2625762198430]⟩) (.leaf ⟨[14,21,41,67,100,152,274,385,546,704],0x1a394b3287a2169726574653817656544650320141032,[0x3e18497365012,0x3da9583760421,0x3fd8479630521]⟩)) (.node (.leaf ⟨[13,22,42,81,100,152,259,641,800],0x3829b134a987a2614765974528364576541654120003321,[0x3469865723401,0x3507893645201,0x3649658743021,0x36c9683750421,0x2ba7982640351,0x3899765813240]⟩) (.leaf ⟨[19,28,38,69,74,176,265,388,545,642,832],0xba92411578360291465806264537576332401542130,[]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[21,26,38,67,137,268,545],0x23b1a8b029a19085863794157628375407654765346540212103,[0x7a9658742301,0x727968543210,0x777698543201,0x7b9865743021,0x427985643120,0x7f7859642130,0x768975361420,0x777985641320,0x517986325410,0x838967315420,0x898697425130,0x5e9865723410,0x8a9685734210,0x8b7986524310,0x8c9658731240,0x8d7968513420,0x8e7698524130,0x8f8976254310,0x909786453210,0x919768452130,0x929756841320,0x938976543210,0x948796543210,0x958769542130]⟩) (.leaf ⟨[25,35,44,69,82,138,276,385,518,704,800],0x42b3a43b69a35197547865487656465810320121203,[0x4349574860231,0x4349758406321]⟩)) (.leaf ⟨[14,35,69,82,152,164,265,529,800],0x4b2152781a876a923865936548715476543654320010312,[0x36b9638752401,0x3836928735401,0x33e9587624130,0x2859873260541,0x3485892741630,0x3979854762310,0x39a8953726410]⟩)) (.node (.leaf ⟨[22,35,44,69,145,194,265,522,784],0x1b32a02983087a9047598627461587451653465120432310,[0x2999637854120,0x29c6937854102,0x2789875632410,0x28a9875426310,0x2b59684375210,0x2b96984375201,0x2bb9748265310,0x2bc7938265401]⟩) (.leaf ⟨[7,25,42,76,97,146,276,385,704,800],0xa24a51396947837507650218365276516541032424310,[0x3de9382765410,0x3de9837265140]⟩))) (.node (.node (.leaf ⟨[11,44,49,69,82,134,280,641],0x1a20412b8ba937938764893558641375647645265902102103,[0x1469786254301,0x1977986254301,0x1b69875634210,0x18e7985624031,0x1b19876543120,0x1378952761430,0x1ae7982651430,0x1d58952476130,0x2089784213650,0x2068972465130,0x2099867453120,0x20a9876541230,0x1eb9863745210,0x20b9875624310]⟩) (.leaf ⟨[38,41,74,81,131,140,261,274,532,608],0x12aa900218385793658462607355717564654312430210,[0x3bb8497652301,0x3ca9857426310,0x3d49548376210,0x3e09543786210,0x3e19658743210]⟩)) (.node (.leaf ⟨[13,50,70,81,138,161,280,292,515],0x1257bab98690134520808436ab73347a587043591971b6a0,[0x3209847615032,0x26c6987534120,0x2757938465201,0x3209874160532,0x26c6978351420,0x2757983642501,0x2757938524610,0x2757983256410,0x33a9854763210,0x3398932647510,0x33b9786534210,0x33b9768352410]⟩) (.leaf ⟨[21,42,82,100,131,140,265,304,577,896],0x42243bba7693858974765425836176546540113122300,[0x3d99378654102,0x3e15963874102,0x4205479820631]⟩)))) (.node (.node (.node (.leaf ⟨[14,21,41,50,67,196,280,641],0x3120a3298a8475096739156074835467528761565402124130,[0x1119857634201,0x1127698532401,0x1229687254031,0x1286987254130,0x1599786543120,0x13a7984651320,0x13e7984615320,0x1579786432510,0x15a8974356210,0x15b9867534210,0x15c9786523410,0x15d9875643210]⟩) (.leaf ⟨[11,21,38,76,146,296,385,560,577],0x1233a8a01920759464865745620674587651653402133210,[0x3119485673201,0x3835489237601,0x3114958637021,0x3834598273061,0x37c6948731520,0x37c9684713250,0x3ac9876154320]⟩)) (.node (.leaf ⟨[14,19,41,52,69,152,322,642,769],0x2a32184a987964805516708456347156752635031223140,[0x2ab9657834012,0x2e64783961520,0x2f16894715302,0x2fb9876543201,0x2fc5894376210,0x2fd9768432510]⟩) (.leaf ⟨[22,25,69,98,140,161,259,304,522,704],0x125182a7396a378436598415756246754654003132021,[0x3fc7965384012,0x41e8596743102,0x4169583762410]⟩))) (.node (.node (.leaf ⟨[22,35,69,138,164,273,328,521],0x1302b1a296ba85594729870418365076547654365420331102,[0x1a95792863401,0x1ab5297863410,0x1676297854130,0x1a59768431520,0x15b9782416350,0x1fc6879425310,0x24e9854716320,0x1846793814520,0x2607948635210,0x2386974185230,0x23a7398265410,0x2627954682310,0x2639437862510]⟩) (.leaf ⟨[13,19,56,84,98,138,161,321,388,518],0x5a138a172946326798145842654757656530204313021,[0x3bf8973651402,0x3e39857643210,0x3cb8927605314,0x3f89875634120,0x3e49876354210,0x3f68943675210]⟩)) (.node (.leaf ⟨[19,38,41,74,84,133,280,416,577],0x214a3b291967a3853876494658745176524657010323201,[0x3318973564210,0x3648794632501,0x3247984652031,0x3738795634120,0x3558974651320,0x34d7986205431,0x2ba8974615230]⟩) (.leaf ⟨[11,28,38,81,104,133,146,289,322,648,772],0x4a392171876a2659356174587456365210244330021,[0x42e9876213540]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,84,161,321,896],0x132a64ab4a373940208576091756876325498716546540211230,[0x609837524610,0x609385716420,0xe57895624310,0xa79832567410,0xe88792645310,0x609837561240,0x609385742160,0xe57986542130,0xa79385276140,0xe88976254130,0xa79832541670,0xe88792631450,0xa79385214760,0xe88976213540,0xf09872165430]⟩) (.leaf ⟨[35,44,69,82,134,152,265,276,416,522,529,608],0x122a3917a95683785641456376562045410302321,[]⟩)) (.leaf ⟨[14,69,82,131,168,273,292,521,560],0x1b527b1489a537a91286836453765476245654300123021,[0x3333298746510,0x2a59837625041,0x2ad4829573061,0x3519482761350,0x31c9451876320,0x3965931864720,0x3894291837560,0x3a53219574680]⟩)) (.node (.leaf ⟨[13,26,38,67,84,145,168,289,770],0x32291a94a18709845856305476273156675465013243210,[0x29a9758463120,0x2a09867543120,0x2c39784560321,0x2d38975640321,0x2789867214530,0x2b09875164320,0x2e49876534210,0x2e59876534210]⟩) (.leaf ⟨[21,38,73,82,138,161,259,268,608,656],0x321b94a8b375a96984586743576347456541023202110,[0x4089843765210,0x4089876432510,0x3b19587326410,0x3b19532874610]⟩))) (.node (.node (.leaf ⟨[14,21,35,82,193,296,388,521],0x2bb30a1812788a53659476098542376547615465432103210,[0x19a5937864210,0x1645489672301,0x1329874365021,0x1125679382041,0x1c55973864120,0x1a39856721340,0x17f9857416320,0x20b6897432510,0x21e7946835120,0x2347598642130,0x2286984372510,0x23b6749381250,0x2399584763210]⟩) (.leaf ⟨[11,22,44,88,97,133,273,386,546,704],0x23b283aa9791671846584752576146534651043020321,[0x3dd9682745130,0x3e18379456102,0x3f29678541302,0x3b69847216530]⟩)) (.node (.leaf ⟨[22,42,49,67,76,133,265,642,784],0x183a21949387a7564193658275474652564654201302031,[0x3279687354120,0x32d6987354012,0x3219857631420,0x29f8954726310,0x3798954376210,0x2f59784362510,0x37a7983265401,0x3779738265410,0x30d9653874210]⟩) (.leaf ⟨[25,35,44,69,74,146,224,276,385,518,776],0x1aa2937216784567945358147536565230410243210,[0x42e6897324015,0x4316983724105]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,81,161,322,388,515],0x10ab31a0329879257684756078465123765456465422013310,[0x19b9874365021,0x10c5978364120,0x10c5793846102,0x1b79857632410,0x1b79586723401,0x1335987632410,0x1b89853762410,0x1b96893752401,0x1646849572310,0x1ba5497862301,0x1b89587326401,0x1b96987325410,0x1ba5948726310,0x1646485927301,0x1bb7892356410,0x1bc6479285301,0x1bc6742958310]⟩) (.leaf ⟨[21,26,35,44,73,176,194,324,385,518],0x13ba9842a985861372465217563756544650321004231,[0x3b78937650412,0x3b99874563210,0x3ca8972615304,0x3ce9867534210,0x3cb8973165204,0x3cf9867354120]⟩)) (.node (.leaf ⟨[11,38,69,82,140,161,273,536,800],0x1392a1975a8402478956386157563067452465021343210,[0x2ce9528476310,0x2f07928653401,0x28a9873261540,0x2ef9682751430,0x31b9842675130,0x31c8943765120]⟩) (.leaf ⟨[19,37,56,74,84,134,137,290,577,896],0x1b3a83a28629754983744756746525646542011013032,[0x40a9876541023,0x40a8975640132,0x40e9843276510]⟩))) (.node (.node (.leaf ⟨[13,22,42,49,193,322,642,769],0xb4134b9a289158072a0576891753438762545665423013210,[0x2459874365210,0x2458947365210,0x2457498365210,0x2454789365210,0x2453652987410,0x2456325987410,0x2459874632510,0x2458947632510,0x2457498632510,0x2454789632510,0x2453652894710,0x2456325894710,0x2453652749810,0x2456325749810,0x2453652478910,0x2456325478910]⟩) (.leaf ⟨[11,22,44,69,88,161,273,386,546,704],0xb13a083481729659827052716076456534650423142310,[0x3f77489365201,0x3f99587632401,0x3ff9683175420]⟩)) (.node (.leaf ⟨[11,38,76,82,145,168,261,304,577],0x2013baba9214769385a97586428751476354654210030321,[0x35f9238746501,0x2bc8934762501,0x3808394756201,0x3447894625031,0x35d8954672031,0x2a27984610532,0x2be8594670231,0x3329671852430,0x3929786543210]⟩) (.leaf ⟨[7,25,42,84,140,146,289,322,548,577,896],0x2a92a98351476317657854147556365214003432201,[0x4389652378104]⟩)))))))

private def subTree_10 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,19,69,137,289,560],0x41b023b12426a98a37579861908746538765248765034654013021,[0x209783265410,0x209738264510,0x159853764210,0x239482765310,0x2e5982746310,0x239428763510,0x2e5928743610,0x355298437610,0x149837625140,0x1d9387625140,0x219837264150,0x249538762140,0x2f6948752130,0x386298457130,0x149873621540,0x1d9378621540,0x219873261450,0x249583761240,0x2f6984751230,0x386289451730,0x329832716540,0x2d9382716540,0x2d9328715640,0x369832175460,0x399642873150,0x3a7954862130,0x3b7294138650,0x3b7249136850]⟩) (.leaf ⟨[28,41,50,70,81,133,138,259,292,584,896],0x321bb38a76a98539875456447674565401232120103,[0x43d9864175203]⟩)) (.leaf ⟨[11,38,49,69,88,140,274,641,800],0x2342b181a876a9359465387648745176542659103203201,[0x2e08952764301,0x3637982536401,0x2ff6987524031,0x3608953174260,0x38c9865731240]⟩)) (.node (.leaf ⟨[19,28,37,42,70,73,385,642,784],0x45a39a760312950438814761347628765065726210542103,[0x28b9875426310,0x2919867325410,0x2919863724510,0x2849863275410,0x28e9785463210,0x28e7984563201]⟩) (.leaf ⟨[21,38,41,82,140,193,259,400,522,608],0x235283171a7a916986574652875344656540140203321,[0x3b89462758031,0x4048579643012,0x3fc9573861420]⟩))) (.node (.node (.leaf ⟨[13,26,35,84,104,134,273,641],0x20ba124a819367538763875494652875417643565410002213,[0x1ac9685724301,0x1a48974653201,0x1927659834210,0x1b29687534021,0x1168976453021,0x1d27568924130,0x1ae9658740321,0x1af9687531420,0x19d9867504321,0x1a37986402531,0x1e69768543210,0x1e79876531420,0x1e89865724130,0x1e99875612340]⟩) (.leaf ⟨[14,19,41,52,88,133,162,321,578,772],0x15a439208a940837180726746512653766541205334210,[0x3d49867451320,0x3d58957460312,0x3d59768405231,0x3c57958406213]⟩)) (.node (.leaf ⟨[28,37,42,70,81,137,146,259,772],0x1223b1984a876a936513875487642564745654012303021,[0x31e9684750321,0x3219875642310,0x31e9687405312,0x3219876524301,0x3259876543210,0x2c79784365210,0x3269876543210,0x2cb9758463201,0x3279867543201,0x2cb9754836210,0x3279865734210]⟩) (.leaf ⟨[19,28,38,74,137,176,261,352,577,896],0xba2319a27387652749156474165876534654310020231,[0x3e59832764051,0x4218976240531]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,35,44,70,137,321,386],0,[0xfb9847653201,0x10b9487653210,0xfb9874652310,0x10b9478652301,0x1209785436210,0x1209758432601,0x1279687325410,0x1289876543210,0x1299743826510,0x12a9875643210,0x12a9857642301,0x12b9576843210,0x12c9846273510,0x12d9875463210,0x12d9857462301,0x12e9587463210,0x12f9745862310]⟩) (.leaf ⟨[19,38,41,74,84,133,152,352,769],0x21321a98b986a3659837454768745176542654010323201,[0x3699847562301,0x36c8957642301,0x2cb9785461032,0x3278976541032,0x3458976105432,0x36d8967054321,0x3a99870634521]⟩)) (.node (.leaf ⟨[21,26,38,67,76,137,176,289,832],0xb2193a098327548679345657101865207465465021341320,[0x2cc9748326510,0x2d79867524310,0x2cf9837562140,0x2dc8957642130,0x2829876251340]⟩) (.leaf ⟨[38,41,74,81,131,148,268,274,517,608],0x1a219a348927689353876746155746524650340201321,[0x3f65896741230,0x4166947581230,0x3f89648375201,0x3eb9753846201,0x41d9758634201]⟩))) (.node (.node (.leaf ⟨[14,35,52,69,88,137,146,769],0x312214ba9a0836947805096758462875417635465402312310,[0x1ac9863752401,0x1ac8963752401,0x1ac9837654021,0x1ac8937654021,0x1ac9876350241,0x1ac8976350241,0x2469864275310,0x2479875462130,0x2478975462130,0x2479847563210,0x2478947563210,0x2479854761320,0x2478954761320]⟩) (.leaf ⟨[28,37,42,70,81,137,146,259,352,644],0x12b193a7a935238668425547614758567650431202013,[0x3bd9874651320,0x3f39876543210,0x3bd9876415302,0x3f39875634201]⟩)) (.node (.leaf ⟨[22,44,49,69,137,194,259,522,784],0x123ab198a57093074689312864547625765645431203210,[0x2749537864021,0x3435937864012,0x2789864731520,0x27b9573862410,0x36b9784365210,0x3787985364210,0x3839748265310,0x3847958362410]⟩) (.leaf ⟨[26,35,52,81,104,133,194,262,265,524,656],0x831a9a2829173176598257346575664542030143021,[0x42d9758246310,0x4319687451230,0x4349875642310]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,44,82,134,289,577],0x321a20b0a31b877a923897546948765168542473650654110032,[0x7f6987354210,0x805694837210,0x7f9683745120,0x806598473120,0xc69857642310,0x629587621340,0x625986712430,0xcd8964752310,0xa88692751430,0xce9768452130,0xd37956843120,0xc08796451230,0xcd9867425130,0xa86897215340,0xd39758634210,0xce7964825310,0xc07894615320,0xdb9874365210,0xde8967354120,0xde9863745210,0xe59876543210]⟩) (.leaf ⟨[25,42,52,76,82,97,131,261,392,518,656,800],0x5a21a312876941795652485876364301402543201,[]⟩)) (.leaf ⟨[25,38,74,84,131,168,261,304,577],0xb403a2a19009747216158628569375487653645341322100,[0x27c7893615402,0x3848594736210,0x27c7983651042,0x3848954763120,0x3718594721360,0x3718954712630,0x3329531864720,0x3a09876543210]⟩)) (.node (.leaf ⟨[21,26,38,67,76,137,289,386,560],0x210a923a9018679465784528375057631654465301243210,[0x2749847653201,0x2989487653210,0x2999487652310,0x28c9864723501,0x2c39583726401,0x29a9863275410,0x2cd9875643210,0x2ce9786543210]⟩) (.leaf ⟨[19,28,38,73,112,138,161,261,322,644],0x103b2a3b62a95498598734876425647456542010113302,[0x4079687351420,0x3bd8967250431,0x4109875642310,0x40b9738526410,0x4139786534210,0x3ed9786345210]⟩))) (.node (.node (.leaf ⟨[38,41,74,81,131,148,261,536],0x13b201a384ba09692785489735861765240765465423021301,[0x10b9567824301,0x1cd9876543210,0x1c98962745130,0x1b09627851430,0x1bf9678215340,0x1499843176520,0x1dd9783265410,0x1ef8972354610,0x1539728356140,0x1f48937245610,0x2259876543210,0x17a9712856430,0x2268932745610,0x2299875632410,0x2109857624130]⟩) (.leaf ⟨[22,25,44,69,74,131,176,289,704,770],0xb3a14b612724769a14589635684523757652003143120,[0x3dc9728546031,0x3de9837640521,0x3b19782615430]⟩)) (.node (.leaf ⟨[28,38,41,69,145,194,259,522,784],0x124ba1832a5793786139657825487654564654031023021,[0x2999537864021,0x34b6947853021,0x33e9584760321,0x34a9538760421,0x2a89875426310,0x2db9684275310,0x3516985274301,0x35a9648275310,0x35d6958273401]⟩) (.leaf ⟨[13,22,42,81,100,152,289,386,578,641],0x210a329109766a95468505476185642783764501332210,[0x4226594387021,0x3e89781560423,0x4215439760812,0x3e87985106432,0x4214537906821]⟩)))) (.node (.node (.node (.leaf ⟨[14,21,41,50,67,196,392,769],0x32a35a4b1a418970529863094765476538512676801234210,[0x11d8945763201,0x1329587263041,0x1336897254130,0x1069875630421,0x13c6798521430,0x1615762890341,0x17d9684725310,0x17e7984635210,0x1859857643120,0x17f9683274510,0x1827984365210,0x1869857461320]⟩) (.leaf ⟨[25,38,67,104,133,176,268,530,769],0x241b3297b38265a76a94598658754376543654310011022,[0x34d9837651402,0x35d8429657301,0x34d8973615042,0x35d4892675031,0x2be4829630571,0x2be8492603751,0x3a39642571380,0x3a36924517830]⟩)) (.node (.leaf ⟨[21,26,38,73,140,161,259,336,608],0x1322915a90836a8795813047656745270645465043231120,[0x2979842763510,0x3029847653210,0x30d9586734120,0x2cb9487251630,0x2e99586721430,0x2b99857612340,0x3109768542310]⟩) (.leaf ⟨[21,41,50,70,140,193,259,400,522,608],0xb4ab32a79248925185673654376545646581201310302,[0x3b19467358120,0x4209576843120,0x3c28973641520,0x4119563871420]⟩))) (.node (.node (.leaf ⟨[11,21,44,82,161,321,644,770],0x235ba18ba6419840385076927651487257635465410322310,[0x15d8937621450,0x15d8396712540,0x2525896721430,0x1fd9832671450,0x2444692871530,0x1ff7328691450,0x1fd9386217540,0x2444968217350,0x1ff7236819540,0x2633982176540]⟩) (.leaf ⟨[22,37,42,67,76,137,208,273,416,770],0x2a429435387a952816418765371567656540130241302,[0x3e89824765130,0x3cd9875621430,0x3fc9847216530,0x3cf9872164530]⟩)) (.node (.leaf ⟨[19,37,42,70,137,148,280,321,608],0x30b4a8a92124796355836481751756472654654102033021,[0x2c69428763510,0x3589837564201,0x3618294573610,0x3009876542130,0x3079486735120,0x35f9438172650,0x38b9867524310]⟩) (.leaf ⟨[13,26,52,81,104,161,194,259,388,518,776],0x211aa38927589067460565238147356435420143210,[0x4367648935120]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,44,82,97,134,385],0,[0x739867354210,0x7b8976354201,0x789845736210,0x739863745120,0x7b8973645021,0x789847563120,0x4e9857642310,0x969857642310,0x978976543210,0x829854762310,0x989874652310,0x998974563210,0x8b9847563120,0x9a9857463120,0x829857426130,0x989876425130,0x998975436120,0x8b9845736210,0x9a9854736210,0x9b9847365120,0x9c9857364120,0x9b9843756210,0x9c9853746210]⟩) (.leaf ⟨[28,42,49,69,82,137,224,259,388,518,776],0x2112ba9953774868974163458236547654300221310,[0x4377658924130]⟩)) (.leaf ⟨[14,50,73,84,133,168,259,529,800],0x4b1221785a876a913865936548724576543654310030221,[0x2869853764201,0x3025892736401,0x30a4829763501,0x3009587610432,0x30b9638705421,0x3949742863150,0x3167942853160]⟩)) (.node (.leaf ⟨[37,50,70,81,131,140,265,522,784],0x342ba5981816529834601740475620765653765012303421,[0x2829874362510,0x2929854376210,0x2ac9683257410,0x2ac6982357401,0x2b69638275410,0x2ba6938275401,0x2ba9632875410,0x2b66932875401]⟩) (.leaf ⟨[13,19,42,84,134,161,280,352,577,896],0xb2ab931478a4396052175678531670254651304242310,[0x3df6954287130,0x3e39832570461,0x4036794203851]⟩))) (.node (.node (.leaf ⟨[13,26,38,67,145,196,289,776],0x30b2ab178a4239863759876182654175647635465410021203,[0x1989538674210,0x1b98936754201,0x1979578624130,0x1c38965734021,0x1309874361520,0x1b29857261430,0x1d69874326510,0x20c9876235410,0x2079673815420,0x20b8964725310,0x1ed9864375120,0x20d9846375120]⟩) (.leaf ⟨[11,22,56,76,97,145,162,261,322,644],0x1aa129478935728053760386514752656540433212410,[0x3c19647851302,0x3d99784653210,0x3b59873625410,0x3de9785634210,0x3e09875264310]⟩)) (.node (.leaf ⟨[22,42,49,69,137,194,259,524,784],0x13b12a98a97492657158628635437654745654022310301,[0x3249847365210,0x2737698354021,0x2769537864120,0x3219874632510,0x2779573862401,0x3389683247501,0x33b7984365210,0x2d19638245701,0x3337948362510]⟩) (.leaf ⟨[14,25,82,100,131,176,261,296,577,896],0x4214b32b763a7a9859835476542876956540123120301,[0x4228974235601,0x4196974805231,0x3cf9832650741]⟩)))) (.node (.node (.node (.leaf ⟨[13,26,35,52,70,200,273,641],0x32a103a2979849578305167364572081568746546502124103,[0x13b9658732401,0x13c7698524301,0x13f9758624031,0x1407698524031,0x1089687230541,0x1386987250431,0x1598697521430,0x1107985604231,0x1589786435210,0x15e7985364210,0x15b9768215430,0x15c8697415320,0x15f9875643210]⟩) (.leaf ⟨[13,26,70,112,148,161,259,296,577],0xb21a929803167a379854843654715676045652423130210,[0x34b8793264501,0x3788945736201,0x34f7983154062,0x2bd8495763120,0x2d99841650372,0x37c9847630251,0x3ac8497613520,0x35b9320478561,0x3a49786352410]⟩)) (.node (.leaf ⟨[19,37,42,70,73,148,280,385,608],0xb139020a9518728468743564853576072651465031224310,[0x2ae8934576201,0x2ae8395472601,0x27a7986541032,0x2fc9586743120,0x2fc9857641320]⟩) (.leaf ⟨[14,37,67,84,145,168,265,274,546,704],0x3b425a17ba39364297578654872955646540101231203,[0x3dd9437856120,0x4148397645012,0x4178976513420,0x4189483167520]⟩))) (.node (.node (.leaf ⟨[14,19,84,98,133,265,545,896],0x1341a22b987ba638942659875041765903765465402311302,[0x1659487265130,0x1e59786531420,0x15c8647931250,0x1fa5679821340,0x1747649281530,0x24f9854761230,0x2615894761320,0x22d8956217340,0x22f8597216430]⟩) (.leaf ⟨[21,26,35,44,70,137,336,386,577,672],0x1a03485a92683717934508165276504656522410334021,[0x3e99785643120,0x3e77958462301]⟩)) (.node (.leaf ⟨[13,26,38,84,97,131,273,552,896],0x2bba32a9378915718764836545762476541654103020321,[0x3289784635210,0x3467983465201,0x3798972561430,0x2dc8792531460,0x3249867215430]⟩) (.leaf ⟨[14,21,41,82,100,131,152,290,321,644,776],0xa39b3278a6524761926578357465446510234110032,[0x4318976205314]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,176,448,769],0x410b32ba3a4a2957793628764305018756498716546542011302,[0x6a9873265410,0xa19387256410,0xa53798256410,0xb43692874510,0xf63829547610,0x6a9873625140,0xa19387526140,0xa53798526140,0xb43692784150,0xf63829457160,0xb99385721640,0xbb3897621540,0xb99385271460,0xbb3897261450,0xf83524981760,0xe43461527980,0xe43461257890]⟩) (.leaf ⟨[7,25,42,76,112,148,161,194,274,292,321,392],0,[]⟩)) (.leaf ⟨[7,73,82,140,161,273,296,532,546],0x1b4a32987a1984527941683653765476254654021030321,[0x3549328475610,0x2a49873265140,0x2e99382754160,0x2fa9214573680,0x3995931867240,0x3a55491638720,0x3925219376480]⟩)) (.node (.leaf ⟨[14,21,41,67,100,146,280,385,546],0x230a191a8092679853874505476173625654465103243210,[0x29b8947365201,0x2a19687543120,0x2c79853761420,0x28f7984561302,0x2e68749632510,0x2e77985614302,0x2e89876354201,0x2e99786543210]⟩) (.leaf ⟨[13,22,42,81,161,194,304,328,388,515],0x1023ba4a9b98a745587393654865437456543210012210,[0x40b9862175043,0x3b39748156230,0x3b39752864130,0x40b9826710543,0x3b39784512630,0x3b39725681430,0x3b39716428530,0x3b39761245830]⟩))) (.node (.node (.leaf ⟨[22,37,73,98,131,273,392,524],0x1b219ba352876a95419864028365376547605465420323101,[0x1bc7269854310,0x1329832675140,0x1a69382765140,0x1a49786321540,0x1529847216530,0x1fc7986435120,0x16a9843716520,0x2367984635120,0x23b7639814250,0x2147946185320,0x2359487265130,0x2387821693540,0x23a9462781530]⟩) (.leaf ⟨[11,22,56,76,97,133,273,386,546,704],0x23328ba59614768175498452476156537651040320321,[0x3c09687245130,0x3e78369745012,0x3f18479632510]⟩)) (.node (.leaf ⟨[14,35,52,73,145,194,261,536,770],0x1b21b2789a64a9356138757365487542564654023310021,[0x34e5794863021,0x3746839754021,0x2a39847361520,0x2857598460321,0x33e8437961520,0x3759683725410,0x37a9584376210,0x37b6984372510,0x3129548367210,0x37c7958236410]⟩) (.leaf ⟨[26,49,67,76,133,162,276,296,448,518,521],0x13a19328ba789619826574527565346504420013231,[0x42c6984715230,0x4326957824310,0x4336974382501]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,38,76,97,137,259,642],0x1322014b90a986a38759876324746508754156465403213210,[0x18e9648753021,0x1a29687543120,0x18a9587361420,0x19c8976450321,0x1149568742310,0x19d9867325410,0x1399687425310,0x1a38976534210,0x1479865732410,0x1ac9785643210,0x1b78975643210,0x13a9658723410,0x1ad9867543210,0x1bd9758264310,0x1be9876453210,0x1bf9854762310,0x1c09874653210]⟩) (.leaf ⟨[28,37,42,70,73,131,224,273,530,772],0x24aa913809062812775436081575466743653015241302,[0x3b89865470321,0x3b88964570312]⟩)) (.node (.leaf ⟨[11,37,50,76,134,145,280,321,608],0x412a91920a4753767835368549574087651625031432210,[0x2bb9587632410,0x27b9876524130,0x3049486752130,0x28c9837260541,0x3119857641230,0x2e49528147630,0x31b9867542310]⟩) (.leaf ⟨[11,37,56,70,81,140,274,385,546,704],0xa31283b9a629764487574653875425646542103110032,[0x40f7986415023,0x4209386574210,0x3e29472850631,0x3f27698340521,0x40f9583247610]⟩))) (.node (.node (.leaf ⟨[13,22,49,74,193,290,642,769],0x312b50a29067a1954890673748136528746536746534012210,[0x2489873465210,0x25f9648257310,0x2484689257310,0x25f8473965210,0x2483752986410,0x25f5237698410,0x2488946732510,0x2487398524610,0x25f4896732510,0x25f6925483710,0x25f2569374810,0x2486425893710,0x25f7384529610,0x25f3752846910,0x2485237649810,0x2482564378910]⟩) (.leaf ⟨[22,25,35,44,74,133,321,400,704,800],0x43945a283176a98456275317265856147650123004213,[0x3d69783215640]⟩)) (.node (.leaf ⟨[21,26,38,67,137,224,289,524,784],0x2a19b853a27893634765817545762476154654032103021,[0x2d09438276510,0x3726948752301,0x2ae9684573120,0x3619658473021,0x30a9684751320]⟩) (.leaf ⟨[19,37,70,112,137,148,266,321,524,546,896],0x3b912a12865371a9238476548567576540102034321,[]⟩)))))))

private def subTree_11 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,52,193,769],0x4027bb1942a43536278a0598719852638706548736514654101032,[0x259876524310,0x259867524310,0x257698524310,0x256798524310,0x359786542310,0x357986542310,0x359768542310,0x357968542310,0x259876542130,0x259867542130,0x257698542130,0x256798542130,0x359786524130,0x357986524130,0x359768524130,0x357968524130,0x359786531420,0x357986531420,0x359768531420,0x357968531420,0x359786513240,0x357986513240,0x359768513240,0x357968513240,0x3c9786154320,0x3c7986154320,0x3c9768154320,0x3c7968154320]⟩) (.leaf ⟨[7,41,50,74,84,140,145,292,321,386,536],0x102b3aab93a858973498556447674565430122102103,[0x43b9854376210,0x4289875463120,0x4289857436102,0x4289845736210]⟩)) (.leaf ⟨[19,38,41,69,88,138,276,641,800],0x2aa31294168739659835454768754176452654102303201,[0x2f59782645301,0x3387982563401,0x32c6987542130,0x2d38957214630,0x36c8953174620,0x3969865731420]⟩)) (.node (.leaf ⟨[37,42,67,76,134,145,265,274,532],0x320ba9198402387847165986271605573654465102324130,[0x26d9846753210,0x27e9875436201,0x28c9854376210,0x2959685473201,0x2969875643102,0x2979548376210,0x2989867543210,0x2999687543201,0x29a9543876210,0x29b9865743120,0x29c9685743201,0x29d9658734210]⟩) (.leaf ⟨[26,52,70,73,133,168,273,290,515,704],0xb11a8327936a951247654863872457656544320012031,[0x3d29587641023,0x3b85964870132,0x3fd5396748102,0x3e94375862901]⟩))) (.node (.node (.leaf ⟨[13,22,42,67,161,196,273,536],0x10bb212a93397853876a865494651875427635465420012013,[0x1909738654210,0x1a68947653201,0x1ad7598623401,0x1979687354120,0x1686987354021,0x1627596824130,0x1ae9684751320,0x1b59748651320,0x19d9874316520,0x1ea9874365210,0x1eb8975463210,0x1ec9876532410,0x1ed9875634210,0x1ee9857634120]⟩) (.leaf ⟨[7,25,42,52,76,82,97,385,642,772],0x6a3954a801235974031467726351760872450216542103,[]⟩)) (.node (.leaf ⟨[13,22,42,81,100,152,161,194,259],0,[0x31d9827564130,0x3228927564130,0x3259874365210,0x31d9872651430,0x3228972651430,0x3259847632510,0x31d9854217630,0x3228954217630,0x3259835724610,0x3259853276410,0x3259862457310,0x3259826543710]⟩) (.leaf ⟨[7,41,50,76,81,138,276,385,672,832],0xa2312a186937559844576176354876526454102330021,[0x4029876521430]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,35,44,70,137,321,642],0x21b0a29433947a198607834562806755376167546501224310,[0xfb9847563021,0x10c9876453210,0xfb8974560312,0x10c8967452301,0x1219876435210,0x1218967432501,0x1309786543210,0x1307968542301,0x1319865724310,0x1328975634201,0x1329857632410,0x1339876543210,0x1348956273410,0x1358975463201,0x1359857462310,0x1369876453210]⟩) (.leaf ⟨[11,21,38,82,104,140,304,385,577],0x102ba3901256773945486695424875087615365420313210,[0x36e8954763201,0x36b8594327601,0x2d69781546032,0x3859786435021,0x2a37984610532,0x37d9786431520,0x3858975614320,0x3aa8975163420]⟩)) (.node (.leaf ⟨[19,28,38,74,97,133,176,265,832],0x1a29320184a7583639852754600674587615645024313210,[0x2c69738465210,0x2e08957346210,0x2819876240531,0x2f79867531240]⟩) (.leaf ⟨[41,50,76,81,131,148,261,266,518,608],0x2b13a9a920108693750836846157526754654021432310,[0x3f67985610234,0x4176947851023,0x4176498715203,0x3e49458367210,0x3e49543876120,0x3f79657834210]⟩))) (.node (.node (.leaf ⟨[22,37,42,67,88,140,273,641],0x21b012839ba386984750a98425076376547654165403212310,[0x1b09758634201,0x1b19786524301,0x10f9682735041,0x1a47982654031,0x1d09786534021,0x2489785631420,0x1479867205341,0x1b77986305421,0x2498963275410,0x24a9784326510,0x24b7983265410,0x24c9867354120,0x24d9876534210,0x24e9864715230,0x24f9875614320]⟩) (.leaf ⟨[22,25,42,76,97,131,176,261,322,644],0x211a99353486a97282365586414756547650034212301,[0x3bc9547860312,0x3f39784652310,0x3bf9873625410,0x3dc9785634210,0x3dd9785364210]⟩)) (.node (.leaf ⟨[28,38,49,69,137,194,259,522,784],0x124ba1937a8993756139562865487524564654031203201,[0x2759537864021,0x3445947863012,0x2829875461320,0x3417589360421,0x27c9573860421,0x2ed9684275310,0x35d7984365210,0x3809648275310,0x3826948372510]⟩) (.leaf ⟨[19,38,56,84,97,137,194,261,266,524,656],0x2bba931712869371658284547576565341300243021,[0x4309758043621,0x42e8697452031,0x4339875643210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,28,49,98,133,262,577],0x20b19a4098b437a37268137569816a0537654765246542011023,[0x4c9847625301,0x426987524310,0x804935687210,0x7c6987245130,0x669857261430,0xcd9687351420,0x636987251430,0xa28952671430,0xd19584762310,0xc79658742130,0xa46958741230,0xd46598741320,0xaa8952716340,0xdc9784625310,0xcf9758624130,0xb37958614230,0xdf8697524310,0xe69768354210,0xc38974156320,0xe38794265310,0xe79753486210,0xe89876543210]⟩) (.leaf ⟨[25,42,52,76,82,97,131,261,416,518,656,776],0x5b4a3912876b34a53845984675763210012543210,[]⟩)) (.leaf ⟨[14,35,69,88,146,164,265,529,800],0x144221783a876b92a365986548751476354654023301012,[0x2878593742610,0x3476892743510,0x27c9587623140,0x3846938740521,0x39a9754861320,0x3a08954726310]⟩)) (.node (.leaf ⟨[21,26,70,97,137,162,259,268,560],0x1039a18295a9804743387655072627615654465242031310,[0x2759748653201,0x2759784652310,0x2ca9843726510,0x2719583726410,0x2719538724601,0x2cf9635872410,0x2d09865743210,0x2d19684753210,0x2d19648752301]⟩) (.leaf ⟨[28,37,42,70,81,137,224,259,530,772],0x3ab221874976a86393564875427455646541200313120,[0x4089782561340,0x3be7983650412,0x4088596417203,0x4119875624310]⟩))) (.node (.node (.leaf ⟨[21,26,38,73,161,196,259,776],0x21134a98b937a486098741528265376547650465402231130,[0x1659872654301,0x1ab9837564210,0x14b9875216430,0x14d9578326410,0x1f59867325410,0x15a9583716420,0x2279874615320,0x1ea9538716420,0x21e9847615320,0x1e09572186430,0x1fe9864375120]⟩) (.leaf ⟨[14,19,56,97,133,194,265,276,546,580],0x231a8a470927816539065786145736524651443320210,[0x3ea5946782301,0x3e55946728103,0x3eb9768254310,0x3ec9863745120]⟩)) (.node (.leaf ⟨[38,41,69,82,140,145,259,522,784],0x2113a2989a0755976343808451647625654765430102321,[0x3009583762410,0x2f79854276310,0x2da9583276401,0x3506893275401,0x3559638275410,0x3576948372510,0x2fc9732865410,0x35e7932865410]⟩) (.leaf ⟨[14,21,41,88,164,194,274,321,546,641],0x31aa032970278156985407461547265566530442133210,[0x3eb5941786032,0x4213659487012,0x3eb9514870632,0x4216395840712]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,49,67,196,392,769],0x32b3a189b741a987589026374615485606745326510204213,[0x11c8945763201,0x1359587264031,0x1366897254130,0x1089874630521,0x1406798521430,0x1626983570421,0x16e9684715320,0x16f7984635210,0x1858957634120,0x1739683174520,0x17b7984265310,0x1879857361420]⟩) (.leaf ⟨[14,81,98,148,161,259,280,517,552],0x523b821944a768b92a86593658753476354654011030122,[0x34e3798625401,0x3512938576401,0x34e7389265041,0x3519283756041,0x3ac9832541670,0x3149312748650,0x3143921478560,0x3972391675840,0x3973219765480]⟩)) (.node (.leaf ⟨[11,44,49,69,88,134,274,385,546],0x20ab58a41917085347669427062548365375165231032014,[0x2786987415023,0x3038479365201,0x2b47968352410,0x2b87698340512,0x3069768324501,0x2d69865174320,0x2d99685143720,0x3119876543210,0x3129786523410]⟩) (.leaf ⟨[21,44,70,73,131,152,274,289,546,704],0x3a148a262179356891545872476536547654203013012,[0x3c69527846031,0x41c7396458012,0x4229578632410,0x3ca9874316520]⟩))) (.node (.node (.leaf ⟨[14,19,52,73,194,289,641,772],0x4a12248b984a1670983751837605437657625465401332201,[0x1d03679258401,0x15f8946731520,0x24f7398621450,0x2563798621450,0x2028936471520,0x2613698271450,0x2007426981530,0x2179382617540,0x1873962817540,0x22e7238619540,0x2302761389540]⟩) (.leaf ⟨[22,37,42,67,76,145,336,386,521,672],0x143b08923a71a915865428760076357526450142340321,[0x3e98794653210]⟩)) (.node (.leaf ⟨[13,26,35,70,145,164,304,328,577],0x32a3921871a649759854846535746276154654021033201,[0x2f49728635401,0x3318937645201,0x3628593742601,0x32d8976425031,0x3088794563021,0x34c7986250431,0x36e8945761320,0x38c9876435210]⟩) (.leaf ⟨[26,35,52,73,145,168,196,261,322,518,776],0x122a5186a4789351986457337565246504310432201,[0x4369873615402,0x4378960175324]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,67,145,289,580],0x13402a2b195a68b9874a86325935761487453762546570103012,[0x759768543210,0x787956834201,0x7d7596483201,0x7b9867354120,0x7d9548736120,0x4f8974632510,0x849687532410,0x8a6985742310,0x978953762410,0x628693571420,0x9d9678452310,0x9e7965843210,0x9f7695482310,0x839874326510,0xa07986435210,0x8d9584726310,0xa18795634210,0xa29863275410,0xa38976354210,0xa49873645210,0xa59875634210]⟩) (.leaf ⟨[25,42,52,69,82,161,200,259,388,518,776],0x233a4895984b5762a76539681572564514200113032,[0x43f8927615430,0x4309482175630,0x4327981065432]⟩)) (.leaf ⟨[11,38,69,82,152,161,273,524,800],0x324921861a987b36a4659852487a5176534654102030321,[0x2ce9428536701,0x36e7928653401,0x35c9628573140,0x29f8973261540,0x2dd9682741530,0x3889532816740,0x3988943762510]⟩)) (.node (.leaf ⟨[14,19,37,73,98,148,280,641,770],0x341ab29a928691873785168374547635265654012040231,[0x2a09684753012,0x2744983765120,0x2a39867450321,0x2764897360521,0x2b46978415302,0x2b86794813502,0x2bd9768534201,0x2be9675832401]⟩) (.leaf ⟨[7,41,50,74,81,140,276,385,672,832],0x2135b9a8150826a9803076547635762816450431224310,[0x3d49873265140,0x3d09876521430]⟩))) (.node (.node (.leaf ⟨[22,37,42,67,137,196,273,536],0x1044b1a2832a78593761985648365376547652465920013021,[0x1989628754310,0x1c48937654201,0x1b37698523410,0x18e9678542130,0x1b49876534120,0x1b09783651420,0x1009874316520,0x19d9857216430,0x2039874356210,0x2048975364210,0x2079847265310,0x2098957364210,0x20c9876523410,0x20d9875634210,0x20e9857634210]⟩) (.leaf ⟨[37,42,70,81,131,140,265,276,530,608],0xa213721385a4784654962986153757656540102403231,[0x3be8956327104,0x3d79657384021,0x3dc9542876130,0x3e19876543021]⟩)) (.node (.leaf ⟨[25,35,44,69,82,138,276,385,518],0x1023ba2a949816a376159835474652874564654102303021,[0x27e9684750231,0x3217984651203,0x33c8597642031,0x27e9867405321,0x3217896415023,0x33c8956724301,0x33d9875463210,0x33d9784536120,0x2d57986543102,0x3009867543210,0x33e9687534021,0x33e9865743201,0x3009685734120]⟩) (.leaf ⟨[7,42,82,100,140,145,265,304,577,896],0x231a3ba187609859027450646715876526530442132310,[0x3e74753819062,0x3fa6548912730]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,38,41,67,140,448,769],0xb3113a28947209876854763169045785620765346520113420,[0x1137948563201,0x1417984563021,0x1417984650321,0x1259876325410,0x1569867324150,0x1449687215430,0x1456987325410,0x15d7985623410,0x15f7958631240,0x15d7985264310,0x15f7958362140]⟩) (.leaf ⟨[11,22,88,97,133,162,268,560,769],0x2311a509843807a929654746150856487265653403321210,[0x3129582763401,0x3555982436701,0x3845892734061,0x2be5829671430,0x3aa8539716240,0x39d9614783250,0x3916923158740]⟩)) (.node (.leaf ⟨[13,22,42,49,131,196,280,352,577],0x1032ba849639a28598407571264675370615654203131420,[0x2ad8597432601,0x2967984165032,0x2fd9687423150,0x2ef8947651320,0x2e98947615320,0x2fc8945176320,0x2fe9876543210]⟩) (.leaf ⟨[13,22,74,97,145,164,280,290,448,515],0x312b91a2b98a379841582564476357656450410032321,[0x3ba9853476021,0x41f9387654012,0x3ba9786251403,0x41f9726841530,0x4179867125430,0x4179573804621]⟩))) (.node (.node (.leaf ⟨[35,44,69,82,134,152,265,529],0x301ab3ba919280489253728767465407656754316542021310,[0x1a16978542301,0x1bc8975634210,0x1a19675824031,0x1bc9876543120,0x1a86982731450,0x1a89687213540,0x23f9854276310,0x17d9782165340,0x17d7981256430,0x24e9758362140,0x25a7948256130,0x23b9876542130,0x25a9742865310,0x24e7953826410,0x23b8975624310,0x2649857643210]⟩) (.leaf ⟨[14,25,37,67,84,168,274,385,546,704],0x1a394a823892767126584765576136544650320141032,[0x3c98497635012,0x3d49683740521,0x3f77389450621,0x3f89583167420]⟩)) (.node (.leaf ⟨[22,37,42,67,140,145,265,336,608],0x32239a1874a694655972186548754376154654010322310,[0x2cc9628754310,0x3479847563210,0x3619387625401,0x3809587634120,0x3449876521430,0x2ea9538172640,0x3879867543120]⟩) (.leaf ⟨[35,44,69,74,134,145,265,274,532,608,896],0xba31291387a26598648721546575364540120304231,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,41,81,138,148,352,769],0x2011a50987946b42336857a36750875236498761546543012210,[0xaf9876325410,0xb09384617520,0xda3867925410,0xc13596184720,0xc43491576820,0xaf9873652140,0xb09386471250,0xda3869752140,0xc43495167280,0xc13591648270,0x6d9385421760,0xef3968721540,0x703591472860,0x703594127680,0xeb3627194850,0xeb3621749580]⟩) (.leaf ⟨[7,56,73,82,100,138,148,161,268,273,290,704],0x56b02438a2a8418807975a6319a732059bb469b1a0,[]⟩)) (.leaf ⟨[38,41,67,88,138,148,261,529,800],0x3aa51287914065437294668514765283065765213043201,[0x34a9587624310,0x2d86987542130,0x3594892537160,0x2fb9853174620,0x3a49854761320,0x3a57953821640]⟩)) (.node (.leaf ⟨[13,22,74,97,131,152,273,292,546],0xba198319026478437582069216587365754645023421310,[0x2719843765120,0x2e67893465201,0x2e18947653120,0x2a29578642310,0x27c8974623510,0x2ea9764832510,0x2eb8964732510,0x2ec9786354210,0x2ed9768524310]⟩) (.leaf ⟨[21,42,70,73,152,164,274,289,515,704],0x124b8ba33975376a86549745865937456540312212100,[0x40d9487651032,0x3b15964781023,0x3c95396478201,0x3c95396742810,0x40c9874106532,0x3b26987315420]⟩))) (.node (.node (.leaf ⟨[14,21,50,97,131,265,580,896],0x3b122ab38751876a926459865401875347654065401312302,[0x19a9482675310,0x1339847356120,0x1b99487265130,0x1da9785621340,0x1549748631520,0x1fb5897621340,0x1dc9748361520,0x2375897261340,0x20f9853761240,0x1828952617430,0x21b9582617340]⟩) (.leaf ⟨[7,44,74,81,148,161,265,274,546,704],0x2a193438a859176726554761875243656541040203231,[0x3d59472865031,0x3f28497563120,0x3ba7986520413,0x3cc9583274610]⟩)) (.node (.leaf ⟨[37,50,74,81,131,140,262,521,784],0x23ab1a312975468476501970873670625654465023403121,[0x3445973864120,0x3449578361402,0x2dc9843276510,0x3729683257401,0x3726982354710,0x2f89648375201,0x3126938274510,0x3129632875401,0x2f86943872510]⟩) (.leaf ⟨[26,49,70,73,133,162,276,296,448,515,524],0x12219a389a564718965358237575646543430010221,[0x42a6873925041,0x42f6947835210,0x4346974382501]⟩)))) (.node (.node (.node (.leaf ⟨[19,28,38,74,97,133,265,642],0x2140b2b189a837a93767856412837543765456465901202103,[0x18a9784653120,0x18e8973564012,0x1a29867543210,0x1899857461320,0x19b8976452301,0x1378957436201,0x1b29786543210,0x1ae8976435201,0x1c18954726310,0x1469785642310,0x1c28974635201,0x1689658743210,0x1c39876543210,0x1a69856374210,0x1b99875463210,0x1c49854673210,0x1c59874562310]⟩) (.leaf ⟨[25,35,44,82,133,138,276,321,518,608],0x4aa292108197971638754836507455636523140432201,[0x3ba7598641023,0x3b49867405213,0x3cc6948725103,0x3ce9658374120,0x3d09867543210]⟩)) (.node (.leaf ⟨[19,38,41,69,74,148,280,641,800],0x2bb9a1312a8994873846583564765176325654100243201,[0x2bc9758623401,0x2746987542031,0x28d9874206531,0x2b57982615430,0x2e58952176430,0x31c9865734210]⟩) (.leaf ⟨[11,21,38,88,168,196,274,385,545,578],0x14b289363b72a65a92547895875435646540313201102,[0x3c69468751032,0x3c64986571023,0x4194378659021,0x3f03487560921,0x4235937814620,0x4239573184602]⟩))) (.node (.node (.leaf ⟨[26,38,41,67,76,133,273,386,532],0x43b20a199a1752984608743518762365756645231042310,[0x26c9846753120,0x26d9586742310,0x26e9876435210,0x26f9758426310,0x2709854736210,0x2719865473201,0x2729685473210,0x2737986543021,0x2749867543210,0x2759687543210,0x2769865743102,0x2779685743210]⟩) (.leaf ⟨[13,19,42,52,70,152,224,321,641,770],0x230431a8a9791875826186504076527456531420334201,[0x3eb9826745031,0x3fc8941760532,0x3ea8971605432]⟩)) (.node (.leaf ⟨[13,26,38,84,168,193,259,529,800],0x2b4ab1733987a2618965936548742576541654130200321,[0x3485894726301,0x35c4839752601,0x36e9648753021,0x2bb6948732051,0x37a9684750321,0x2dd6984720351,0x3339658712430]⟩) (.leaf ⟨[7,25,42,52,140,193,274,324,545,578,896],0x2aa3948912756317657854157365246514020304321,[]⟩)))))))

private def subTree_12 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,26,44,81,161,769],0x4ba012098321a457698a6527383265719753649807654654310012,[0x269873256410,0x278579264310,0x275879264310,0x2c9832647510,0x2e8693725410,0x2e6893725410,0x348629475310,0x346829475310,0x269837526140,0x278597624130,0x275897624130,0x2c9823467150,0x348692745130,0x346892745130,0x2e8639275140,0x2e6839275140,0x3d9876541320,0x3e9785631420,0x3e7985631420,0x3e9758361240,0x3e7958361240,0x309687215430,0x306987215430,0x389738516420,0x387938516420,0x389783156240,0x387983156240,0x3b9865437210,0x3b8965437210]⟩) (.leaf ⟨[19,37,56,74,84,162,193,262,265,524,656],0x123b8a37ba768965398447556474565403211220103,[0x43d9781065432,0x4278971025634,0x4358697451023,0x4358694750132]⟩)) (.leaf ⟨[22,42,49,67,137,208,261,524,800],0x142bba38a28759463865936548754376542657021103210,[0x3399738426510,0x3777958642301,0x2739876254130,0x32b9867254130,0x32b7589620341,0x36a9584671320]⟩)) (.node (.leaf ⟨[19,28,37,42,70,137,321,642,772],0x1422b3a40967a83705958164250761865735645013224130,[0x26d5984670213,0x28d9876435210,0x29e8967453201,0x29f9687435021,0x2856978435102,0x2a09865734210,0x2a16894735012,0x2a29658734120,0x2a39865374210,0x2a46984375102,0x2a59658374210]⟩) (.leaf ⟨[11,21,38,88,168,196,274,321,545,642],0x12210a383a88975987507456476535616524343012210,[0x3d69586741032,0x3d65968471023,0x4024387659021,0x3fe3478560921]⟩))) (.node (.node (.leaf ⟨[13,26,35,70,104,148,273,641],0x123309b480b176a28639a43569512487508764576502142103,[0x1609658724301,0x1617569824310,0x1469687534021,0x14c7986453021,0x1187569824130,0x13e9658720341,0x1629687531420,0x18f7986403521,0x1a58975604321,0x1ef9768514320,0x1f09876532410,0x1f19865734120,0x1f29875642310]⟩) (.leaf ⟨[13,19,38,56,74,84,161,321,386,644],0x34a95921a957184023076682145738674561023435210,[0x3d49876543201,0x3d59875634210,0x3b49872156430,0x3d69876354210]⟩)) (.node (.leaf ⟨[28,37,42,70,81,137,146,259,608],0x12213b8a99a848375398644675157642745654001323210,[0x31f9857643210,0x3238957643021,0x3269876543210,0x31e9783651420,0x3279876542310,0x31e9786315402,0x3279875624301,0x2979867253401,0x2979862735410,0x3289876543210]⟩) (.leaf ⟨[19,37,42,70,137,148,280,352,577,896],0xa13a12297537698354756464571872654654012033021,[0x4016958742031,0x41e6987213540]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,35,44,70,193,265,642],0x2130b4a498a939861203928745708655176367546502124310,[0x10b9847563120,0x10c9786543120,0xfc8974562301,0x1219875426310,0x1379867325410,0x1229687542310,0x1387986435201,0x1399785634210,0x13a8974635201,0x13b9856724310,0x13c9876543210,0x13d9785463210,0x13e8974365201,0x13f9857463210,0x1409876453210,0x1419874653210]⟩) (.leaf ⟨[11,28,38,82,133,176,289,328,577],0x133a05927816a8959284657437456047651265421033210,[0x2a99538276401,0x3558947536201,0x2f28394672501,0x36f8495672031,0x2b28796150432,0x3858957640231,0x3ab8694703521,0x3a29876354210]⟩)) (.node (.leaf ⟨[11,22,44,69,88,145,289,386,546],0x1403a1a49098758264982652675057643751635320132104,[0x2d88749365120,0x2e67489365021,0x2df8957631420,0x2f17598362410,0x2ab9678524310,0x2f69876154320,0x2f89876534210,0x2f99786543210]⟩) (.leaf ⟨[14,19,41,88,133,194,276,290,548,577],0x1b2394a87396a26598524746538745646542310011032,[0x4139648750312,0x3dc6945871320,0x3f87698450231,0x40c9867315204,0x3f87946825130,0x41e9867354102]⟩))) (.node (.node (.leaf ⟨[7,41,50,76,81,138,148,769],0x12214b893a986a96354983753764874527654165701220013,[0x1b29872653401,0x1b28972653401,0x1b29876235041,0x1b28976235041,0x18a9876510432,0x18a8976510432,0x2469874536210,0x2089876543210,0x2088976543210,0x24a9867523410,0x24a8967523410,0x24a9865732140,0x24a8965732140]⟩) (.leaf ⟨[28,37,42,70,81,137,146,259,352,896],0x2332a11a9698154987354762876546547650412303021,[0x3c09873652410,0x3c09876325401]⟩)) (.node (.leaf ⟨[19,37,42,70,137,276,386,536,577],0x2b327416ba87a9358698542736587534564654100122103,[0x3745937846120,0x3749573841602,0x2d47894306521,0x2d48749305612,0x2b48734925610,0x3478943276510,0x3549584367201,0x3545948362710,0x37b7698235410]⟩) (.leaf ⟨[26,44,49,67,84,137,162,261,448,518,776],0x1223a189a6593718576278547536564540014332021,[0x4337958614302,0x4328975164203]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,21,35,73,146,224,769],0x4011b2a598693a24859372693807543874651706546542011302,[0x7d9872653401,0x7d8972653401,0x9e9876354120,0x9e8976354120,0xb79873654120,0xb78973654120,0xd69837645210,0xd68937645210,0x589876421530,0x929876532410,0x928976532410,0x9f9875361420,0x9f8975361420,0xe09837652410,0xe08937652410,0xd39857316420,0xd38957316420,0xe69873615420,0xe68973615420]⟩) (.leaf ⟨[25,42,52,76,82,97,131,261,392,518,672,784],0x1ba290892106406831752645573364530412543210,[]⟩)) (.leaf ⟨[14,50,69,88,131,164,265,529,800],0x2b1241893a786b91a375984258756476354654013300221,[0x2889683742501,0x3486982734501,0x27b9587613042,0x3336938750421,0x36f9638704521,0x3969742861350,0x39d7951846230]⟩)) (.node (.leaf ⟨[7,25,44,84,98,138,161,274,321],0,[0x2c49638475210,0x2c89876453210,0x2c89784635210,0x2709873652410,0x29a9785642301,0x2709786325410,0x29a9876524301,0x29a9784256310,0x29a9872465310,0x2cf9875432610]⟩) (.leaf ⟨[25,37,42,70,131,148,268,321,530,608],0xb33292b874a6a95318654876427455646541201013023,[0x4099854670231,0x3d37958641203,0x3cb9687425031,0x4139657384021,0x4149876543021]⟩))) (.node (.node (.leaf ⟨[22,25,42,67,161,196,261,776],0x324a21979483a905618765248365576147650465412031203,[0x12b9438765210,0x1bb8927564310,0x1cb9876354120,0x14a9874316520,0x1d79687315420,0x1fa9876324510,0x1519573816240,0x1f69864725310,0x1db9537816240,0x2219846715320,0x1729572186430,0x2289863275410]⟩) (.leaf ⟨[21,26,38,41,76,193,259,400,608,642],0xa510984892314768346526750376157056523024143210,[0x3e79578643021,0x3e99578640312]⟩)) (.node (.leaf ⟨[21,26,44,70,97,131,176,265,770],0x3022b4a97a18361975943657861487542564654100320321,[0x32a9758643021,0x34d9857634021,0x3259853761420,0x3419874651320,0x2b19857631420,0x32a9783615420,0x34d8974615320,0x35f9865734210,0x3609876435210]⟩) (.leaf ⟨[14,21,41,88,164,194,274,385,546,577],0x21b0a3b02a979165785608471547652366350442133210,[0x3e49561847032,0x4246459378021,0x3e45916480732,0x4244695730821,0x41f5904817623,0x41f9540186723]⟩)))) (.node (.node (.node (.leaf ⟨[21,26,38,41,67,196,392,769],0x43315ba9284769820a9173658475286531706865420131420,[0x11f8947563201,0x10c6897542130,0x1647983651420,0x1259874136520,0x1589867215430,0x14e9687214530,0x1546897325410,0x1719683714520,0x1787984625310,0x1878957613420,0x16c9683175420,0x16d7984265310,0x1868957164320]⟩) (.leaf ⟨[19,44,69,74,134,137,276,289,536,546],0x3aa901298987402176476358357455616524132432100,[0x3ae9876524310,0x3af9867523410,0x3b09865721043,0x3b09865274310,0x3b19645782130,0x3b16945781203,0x3b28796543210,0x3b37869542310]⟩)) (.node (.leaf ⟨[13,22,35,74,145,164,280,352,577],0x312a41297596a3898045647527563187560465201433120,[0x2e49738645201,0x2ce8937645201,0x3048593742601,0x2bd9786543021,0x2a47895260431,0x3118947651320,0x2a58976215430,0x3139876543210]⟩) (.leaf ⟨[19,42,52,70,73,133,152,289,704,770],0xba23a1839742765983647465875425646541200310132,[0x40a9687452130,0x3f38965740132,0x4139782605431]⟩))) (.node (.node (.leaf ⟨[26,37,67,140,162,273,324,521],0x411405a982980a35769873418265476253765465433221100,[0x1a24976583102,0x11f6297853410,0x1aa5697823140,0x1a39863270541,0x1a79387260451,0x16e9782316540,0x2366879421530,0x25a9843716520,0x1836793812450,0x2606849721530,0x2146872195340,0x2357396285140,0x26a7954682130,0x26b9536872140]⟩) (.leaf ⟨[21,38,73,82,140,161,259,304,522,704],0x12a051a083965370983182765476257656454043232110,[0x3b89483657120,0x3fa9587643120]⟩)) (.node (.leaf ⟨[21,26,38,67,161,208,265,524,800],0x2ab258931987a3634765916548754276541654130023021,[0x3309738625410,0x3597958643201,0x3639584763021,0x3618469572130,0x3419875261430]⟩) (.leaf ⟨[21,38,67,76,137,176,274,289,522,644,832],0x2a19317a46837198657265457246565304143203201,[]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,19,52,73,161,194,261],0,[0x4a9478356210,0x7f8957246310,0x7d9854763210,0x779863754120,0x7c9837546120,0x509846731520,0x529587632140,0x8d9876543210,0x859587362140,0xa69876453210,0x859635871420,0x8f9845763210,0xa79875643210,0x989673825410,0xa29874635210,0x659548617320,0xa89847536210,0x9d9876534120,0xa99764258310,0xaa9863475210,0xab9867345120,0xac9853764210,0xad9835764210]⟩) (.leaf ⟨[28,37,42,67,137,146,273,324,518,704,800],0x2a32b97a35846476539546281576564501341230120,[0x4318795316024]⟩)) (.leaf ⟨[38,41,67,88,140,146,261,529,800],0x14412a38a28759364896558727651437654654023103012,[0x2969587642301,0x29b5987632401,0x3775892473160,0x36d9852174630,0x3999854761320,0x39c7953812640]⟩)) (.node (.leaf ⟨[14,35,52,69,137,194,273,536,770],0xba8310578103979042892672476587451635465210432310,[0x2759437865120,0x2a25947863021,0x2839875361420,0x2b17489360521,0x27c8473961520,0x2b69584367210,0x2be7984365210,0x2bc9548276310,0x2bf6948372510]⟩) (.leaf ⟨[11,37,50,76,134,145,280,352,577,896],0x102b4a09a1298645768365438560671257653401242310,[0x3c86958724031,0x3d59837150642,0x3df7893041562]⟩))) (.node (.node (.leaf ⟨[21,26,38,67,137,196,289,776],0x40223a1985b849a73186375247965385641765465410023201,[0x1909528764310,0x1c58926754301,0x1ac9874361520,0x1439874326510,0x1d69857316420,0x1ec9876325410,0x2039683715420,0x2058964725310,0x1ea9627815430,0x20a8946715320,0x1ee9864375210,0x20e9846375120]⟩) (.leaf ⟨[35,44,74,81,134,137,261,274,532,608],0x24a138a120906784767952086535746513653042431210,[0x3ba8497652301,0x3cb9857436210,0x3d59648375201,0x3dd9542876310,0x3df9658743201]⟩)) (.node (.leaf ⟨[28,37,42,73,82,131,273,388,518],0x123108a9a94829387507563454761285675465342013210,[0x3298947651302,0x33c9587641230,0x26f9867405321,0x2787986514302,0x33f9647825310,0x2d69875463210,0x3409786543210,0x3417986543201,0x2e69867543102,0x3429678543120,0x3439865743210,0x3449685734210]⟩) (.leaf ⟨[14,25,50,100,131,168,261,336,577,896],0x25a35294731866a431975248165876457650312410203,[0x3d79738615042,0x3db5693817042]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,67,145,196,289,770],0x132bb1979a25a980778430687643153276546564501423210,[0x1148795364201,0x1229865723410,0x1609587632410,0x1616798532401,0x13e9583672410,0x1628974653201,0x1639548762310,0x1648946753210,0x1469874326510,0x1657698325410,0x14c9563827410,0x1597954836210,0x1669784365210,0x1679847365210]⟩) (.leaf ⟨[13,50,70,88,148,161,259,296,577],0x211bab4379841a395598272563675487654654003203211,[0x29a9837651402,0x2997893461502,0x3848945637201,0x3748976154032,0x2c08495673120,0x3718945630271,0x3ad8497513620,0x3769351874260,0x3999786352410]⟩)) (.node (.leaf ⟨[21,26,38,41,67,140,336,672,769],0x351abba40942283797365849061276570651465201331420,[0x2ac9768542301,0x2eb7894563021,0x2e87895640321]⟩) (.leaf ⟨[25,37,50,70,140,193,259,400,522,608],0xb2243ab79a88972185673654376545646541001312302,[0x3f46987534012,0x4207684593012,0x3b99678351420,0x3f49563871420]⟩))) (.node (.node (.leaf ⟨[35,44,69,82,138,148,265,529],0x201104ab39ba98293875489615870437657652465423013120,[0x10b9687543102,0x10b6985734012,0x1d19875632410,0x1d18976523140,0x1b87982651430,0x1b89786215340,0x2498952167430,0x17f9782165430,0x17f7981256340,0x2429758361240,0x25c7948256130,0x21c9876542130,0x25c9742865310,0x2427953816420,0x21c8975624310,0x2659857643210]⟩) (.leaf ⟨[19,28,37,74,112,134,137,290,577,896],0x2a4119a38697643817552760863507456520433221140,[0x3c09782546013,0x3c07985240631]⟩)) (.node (.leaf ⟨[21,26,38,76,97,131,265,656,800],0x23ab128ba85739698345817545762476541654100323021,[0x3289682574310,0x3487983654201,0x3389548763021,0x3279857261430,0x2ee9683712450,0x3889784652130]⟩) (.leaf ⟨[14,25,52,82,97,133,162,259,328,648,772],0x3223ab71a8694768945258367575646501410323102,[0x4279538716402]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,194,321,641],0xb01429a439a41980672058768367154387652476356542103210,[0xf99786543210,0xc89874265130,0xc88947265130,0xc99687254130,0xc96978254130,0xe24953867120,0xe29435867120,0xf87698534120,0xc89874621530,0xc88947621530,0xc99687521430,0xc96978521430,0xe24953681720,0xe29435681720,0xf87698351420,0xe24953718620,0xe29435718620,0xf87698415320,0xe24953176820,0xe29435176820,0xf87698143520]⟩) (.leaf ⟨[11,21,50,76,97,152,164,194,262,385,552,592],0x37781a1824352b156b6293289b6a9a44a509187b0,[]⟩)) (.leaf ⟨[13,19,70,97,138,164,280,560,769],0x52112a0389a8043677965847154856207654635403122310,[0x2ab8397245610,0x37e3892741650,0x3869852706431,0x3a59652784310,0x3a26951487230]⟩)) (.node (.leaf ⟨[21,26,35,44,70,193,265,642,784],0x134ba8379280091657784632076557612654465203134210,[0x29c9648753021,0x27b6984751302,0x28d9875326410,0x2d39867325410,0x2ee9785463210,0x2ef7984365201,0x2f09758362410]⟩) (.leaf ⟨[22,49,69,74,131,152,265,292,524,546],0x12239ba68918743916584638457526754650341032021,[0x3bf9685713240,0x3cb6985702413,0x3f56589712043,0x4159875463210,0x3f49765841230,0x4167965841302,0x3fc7695483012,0x4178769541320]⟩))) (.node (.node (.leaf ⟨[22,42,49,67,133,265,448,524],0xb11a9297a4252680798506183564376547635465403210312,[0x1ca5948763201,0x1ca5498672301,0x1019874265130,0x19e9478265130,0x1019784621530,0x19e9748621530,0x2197985624310,0x22b7958624130,0x2367598614320,0x2197895263410,0x2367958163420,0x22b7598261430]⟩) (.leaf ⟨[7,52,74,81,140,161,265,274,546,704],0x231a8496385a176927574651875245636541043200231,[0x3c59472865031,0x3f07398645201,0x3bb7986502413,0x3cd9483256710]⟩)) (.node (.leaf ⟨[37,42,67,84,134,152,265,529,770],0x34ab02985a23719804658163147607625765654123034021,[0x33c4798651230,0x2a54793851620,0x3537498315620,0x2fb9854276310,0x2dd8493276510,0x30d4893267510,0x3738549273601,0x3784839275601,0x37c9432876501,0x37d5842937610]⟩) (.leaf ⟨[22,44,49,69,74,137,162,259,336,388,536],0x1022b9a389a368976238574557665446510431201032,[0x4279875463210,0x4309678345120,0x4309854763201]⟩)))) (.node (.node (.node (.leaf ⟨[21,41,50,70,140,193,259,522],0x41a013a0899824297850825716736543765456465402321310,[0xfb9587364021,0x19c6987354012,0x1c69586743120,0xfe9875631420,0xfc9587632410,0x19c9563781420,0x13b9784635210,0x1a77984635210,0x1b09846735210,0x1b88957643210,0x1b39876543201,0x1c49783265410,0x1c77985264310,0x1c89847365210,0x1c98957462310,0x1659876452301,0x1ca9854763210,0x1cb9845763210]⟩) (.leaf ⟨[26,38,41,81,131,140,276,322,517,608],0x14aa900287281571693654805363657526453142430201,[0x3bb7598641032,0x3b08967315240,0x3cd7958624130,0x3cf9658374201,0x3d19857643201]⟩)) (.node (.leaf ⟨[38,41,69,74,131,148,273,536,800],0x1aa42957318069245837658614765376025654321034201,[0x2989687542130,0x3049628741530,0x2b09873215460,0x28e9843176520,0x3199842576130,0x31a8943765210]⟩) (.leaf ⟨[7,28,41,82,164,200,290,321,529,642],0x12a404a12989865375608537517646347625432031120,[0x3ce5961847032,0x3f23478659021,0x4246395842710,0x41f9425708613,0x4174952368701]⟩))) (.node (.node (.leaf ⟨[25,35,44,69,74,146,276,385,518],0x23ba6a19198078274069843575126475365645031242310,[0x26d8956741302,0x26d8597641032,0x26e9875406321,0x2786897425013,0x2786984725103,0x2799874563210,0x2799785463120,0x27a7986543102,0x27b9867543210,0x27c9687543021,0x27c9865743201,0x27b9685743120]⟩) (.leaf ⟨[21,56,70,73,131,140,274,289,546,704],0x3abba02959041836842657261073656154651423403201,[0x3ec7354968021,0x4009578632410]⟩)) (.node (.leaf ⟨[14,19,84,97,152,162,261,521,800],0x3b2ab27819875a394256816455761476543654103032012,[0x2da8492657301,0x3585982764310,0x3736948752031,0x3028593741260,0x3919754816230,0x3927954812630]⟩) (.leaf ⟨[37,42,76,81,137,146,224,259,276,518,776],0xa1142a6589373276982557475163546504324031210,[0x4379867435201]⟩)))))))

private def subTree_13 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,50,69,137,273,545],0x4012a493b012a34b79185628770956433876524a98765654312001,[0x3c9853764210,0x3e9382756410,0x3e3982576410,0x3e9328754610,0x3e3928574610,0x3c5398427610,0x289837624150,0x283798416250,0x288937264150,0x287398146250,0x2f9328754160,0x2f3928574160,0x373298547160,0x289873621450,0x283789412650,0x288973261450,0x287389142650,0x2f9382751460,0x2f3982571460,0x373289541760,0x379832715460,0x2f2893417560,0x2f2839415760,0x378932175460,0x2f8293147560,0x2f8239145760,0x3a9321865470,0x3a3921685470,0x3a2193548670,0x3a2139546870]⟩) (.leaf ⟨[19,37,56,74,84,134,137,290,321,524,896],0x12b3ab3a85896349876447556474565403122120103,[0x43d9863275410,0x4297983164052]⟩)) (.leaf ⟨[14,35,69,82,145,164,265,536,800],0x144b52932a897a963865936548752476354657021101320,[0x3389428675310,0x3807928635401,0x32e9587624130,0x2859874261530,0x3469852761430,0x3959842567130,0x3968943756210]⟩)) (.node (.leaf ⟨[13,22,42,49,88,100,193,259,642],0x412ba4395039720817953068156468732764576021524310,[0x2959876345120,0x29e9786345120,0x2959876431520,0x29e9786431520,0x2959876513420,0x29e9786513420,0x2959876154320,0x29e9786154320,0x2a69782654310]⟩) (.leaf ⟨[11,28,37,81,104,134,274,385,546,704],0xa3954822a831761964578235547166754651002343201,[0x3dd9573846021,0x4018379645012,0x3f29587630412,0x3bf9847216530]⟩))) (.node (.node (.leaf ⟨[14,19,52,73,161,194,261,536],0x12b1338924a78a98769465183465765432765465400012231,[0x12d9678345210,0x16b6978234501,0x1af7596843210,0x1a36985742031,0x1a77958634120,0x19e9687351240,0x1a69647851320,0x1c29684715230,0x1179748615230,0x1f39874356120,0x1f48975432610,0x1f59876523140,0x1f69875642310,0x1f79857643210]⟩) (.leaf ⟨[11,21,44,50,70,88,161,321,642,772],0x4a32a50819679851002763712468743656540132524310,[0x3c59785641230,0x3d59875614320,0x3b47981056432]⟩)) (.node (.leaf ⟨[28,37,42,70,81,137,146,259,800],0x12219a38389748365a98644675157642745654031020213,[0x31f9638754102,0x3249857643201,0x31f9683751420,0x3249875642310,0x3259843276510,0x2cc9865724310,0x3289865724310]⟩) (.leaf ⟨[14,21,41,82,131,224,280,292,577,896],0x5b31a32479266a7431945678265871654650342120013,[0x3db6953287401,0x3ec6893105472]⟩)))) (.node (.node (.node (.leaf ⟨[7,25,42,52,76,82,161,321],0,[0x1209876532410,0x1219876523410,0x1219785632410,0x1209785632140,0x1219876532140,0x1219785623140,0x1209876541320,0x1219876541230,0x1219785641320,0x1209785614320,0x1219876514320,0x1219785614230,0xfd9872165430,0x10d9786154320,0x10d9871645320,0x1429876543210]⟩) (.leaf ⟨[14,37,50,67,88,148,265,641,800],0x3a14b1829873a2655872976548356476154654023010312,[0x36a9538674201,0x2aa9682753041,0x3547983654021,0x2b09857260341,0x36d8963157420,0x3a59864751230]⟩)) (.node (.leaf ⟨[21,26,35,44,70,137,321,400,608],0x321ba4049597923678345658011765280765465012334120,[0x2da9867542301,0x2eb8794653210,0x2da8976453120,0x2e88795463120,0x2ac9786541230]⟩) (.leaf ⟨[11,28,38,81,104,133,194,274,545,772],0x133ba2782a87496598542746538745646542010113302,[0x4139846751203,0x4138956470231,0x40e9867315420,0x4168946725310,0x3ee9856274301]⟩))) (.node (.node (.leaf ⟨[7,41,50,74,84,140,273,641],0x5b2301039a19879a3724495664753286458706516542102103,[0x1b59758642301,0x1b69786523401,0x13d9687235041,0x1167986254031,0x1d39876532140,0x19c7986510432,0x1d09876541320,0x2498965472310,0x2479786324510,0x24b8975462310,0x2269768153420,0x22d9876523410,0x2509864752130,0x2519875643210]⟩) (.leaf ⟨[21,26,35,44,70,137,321,386,592,672],0x34a38912a482565946317265687157564650120334102,[0x3df9486753210,0x3e19468572310,0x3e29687325410]⟩)) (.node (.leaf ⟨[38,41,74,81,131,148,261,536,770],0x2b12a374ba6859137643965785287514564654013012302,[0x3816873945210,0x34e9438761520,0x3539578326410,0x2ee9843276510,0x3489483276510,0x3565892463701,0x2e39548276310,0x3676839275401,0x3119532867410,0x3856932845710]⟩) (.leaf ⟨[28,41,50,74,81,131,164,261,448,518,776],0x1241a399a8296715876284575367536530024142301,[0x42f8947615302,0x4347985164302]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,112,137,321,642],0x13b409b280a8729673a825693764508713564761546540211032,[0x5c9487265310,0x598937625140,0x679487625130,0xce6978534120,0x8f9832675140,0xe37983564120,0x939528674130,0xe46549873210,0x9d9486721530,0xc76958731420,0xab9587261430,0xcf7958361420,0xd97953861420,0xda6549871320,0xc09427815630,0xe99876425310,0xc39428176530,0xea9785236410]⟩) (.leaf ⟨[7,28,41,82,138,164,193,273,290,324,560,584],0xab93832762a845495782573165654124010143302,[0x4419485736210]⟩)) (.leaf ⟨[19,38,41,74,84,152,261,641,800],0xa2211389a74039755637474654856087165652043213120,[0x3618429573601,0x2e66987542031,0x3868964153720,0x3a19865712430]⟩)) (.node (.leaf ⟨[19,28,38,69,74,137,289,386,560],0x311a4a29582379436875416987543765256765002140123,[0x2769847653120,0x29b9487653120,0x29c9487652310,0x2909864723501,0x2c59683725401,0x2cb9863275410,0x2cd9864752301,0x2d19785463210]⟩) (.leaf ⟨[26,35,44,73,134,145,261,322,532,608],0x133b92a87a26496598453876245647456540210133120,[0x40a9548761320,0x3d37948650132,0x4117496580213,0x40c9587436210,0x3e29548376201,0x4019658743210]⟩))) (.node (.node (.leaf ⟨[22,42,49,67,137,196,261,776],0x2311a59274895a486019074628365076547653465402310321,[0x12a9426875301,0x1cf8925764301,0x1aa9876354120,0x10f9874621530,0x1529573816240,0x1f79864735210,0x1dd9537816240,0x2229846735210,0x2079582176430,0x21b9873265410,0x1f39627185430,0x2299837265410]⟩) (.leaf ⟨[21,26,44,70,73,176,289,386,515,704],0xb23a643197a1467854395127847566752650310242301,[0x3df6495873021,0x3e16495871320,0x3b99483706521,0x3ec6398725410]⟩)) (.node (.leaf ⟨[21,26,38,73,140,161,259,578,784],0x2312a1983a7649765985437465187542564654013230021,[0x32b7593864102,0x3269578361420,0x3426987450312,0x32b9874326510,0x2e79864723510,0x3619783265401,0x3629754862310]⟩) (.leaf ⟨[21,38,56,73,138,196,274,385,545,578],0x2b324437ba8a976298354715687654566540101123032,[0x3e09467851032,0x3e04976581023,0x4224356879021,0x4223487560921,0x4236917805432,0x4239671085423]⟩)))) (.node (.node (.node (.leaf ⟨[14,19,37,56,193,322,388,521],0x21a38349ba419068798502672561467538765365431204210,[0x13a9847265301,0x1095987263410,0x1655736984210,0x13a9874625031,0x1095978623140,0x1655763894120,0x1816984732510,0x1837948631250,0x1877598642310,0x1837984361520,0x1816948372150,0x1877589462130]⟩) (.leaf ⟨[22,49,67,76,133,138,265,290,536,548],0x3aa171286840572906984537355726514654230431210,[0x3b49865712430,0x3b59685723410,0x3b69658723410,0x3b79865374201,0x3b89645872301,0x3b97965841032,0x3ba8796542310,0x3bb8769542310]⟩)) (.node (.leaf ⟨[14,19,37,73,98,148,280,641,800],0x3a29b1812867a3698452847054765076135654021343102,[0x2b59658734201,0x2e59783654021,0x2cd7983564021,0x2a38957261340,0x3127982615430,0x3149865743120]⟩) (.leaf ⟨[13,19,38,74,112,148,168,321,641,770],0x133a9275186a975286474265875144656530421303210,[0x4118971645032,0x3da9784610523,0x3dc8967510423]⟩))) (.node (.node (.leaf ⟨[26,44,49,67,133,200,262,769],0x201143b96ba27984256a98b158375576437654365430021012,[0x1ac9847265301,0x1cb6798254301,0x11c6725984301,0x1ac9874625031,0x1cb6789524031,0x11c6752894031,0x1f99673825410,0x25e8963724510,0x2339647825310,0x26a8936725410,0x2339674285130,0x26a8963275140,0x1f99637285140,0x25e8936274150]⟩) (.leaf ⟨[14,25,67,84,133,168,274,289,546,704],0x13ba49265923877185684753276156544650203134120,[0x3d18495736201,0x3c49673840521,0x3fd7389450612]⟩)) (.node (.leaf ⟨[14,21,35,82,164,193,265,536,800],0x3b2a52781987b36a7345916548465276541654120300213,[0x3319438675210,0x35a7948635201,0x3389583764120,0x30d6984735021,0x3459875261430,0x3709638715240]⟩) (.leaf ⟨[14,19,52,88,97,133,194,265,290,648,772],0x123b2a6a49593858972468457375646543011020132,[0x4289658714302]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,21,50,73,131,289,580],0x4012b3b0913a87a2736795460938745218654876546542021130,[0x729582764310,0x7e8697534210,0x4c9847356120,0x789538764120,0x539857632410,0x849587621430,0x8c6985721340,0x869857362410,0xae7986451230,0xa79648752310,0xaf7954861230,0xb08795642130,0x998964715320,0xa89784615320,0x679768425310,0x9f7956834210,0xb18796524130,0xaa9874256310,0xb28967345210,0xb39863754210,0xb49876543210]⟩) (.leaf ⟨[35,44,69,82,137,148,266,273,518,672,832],0xab324382a7596418629746586574565301241023130,[0x4365697810324]⟩)) (.leaf ⟨[14,69,82,131,164,273,296,521,560],0x1b4a92148b9735a819278364537654762b5654302103021,[0x32f3298654701,0x3563289564071,0x2b28739620541,0x2a79853761240,0x31a9531876420,0x3945931867420,0x38d3291845760,0x39c3129574680]⟩)) (.node (.leaf ⟨[13,35,52,70,138,193,273,536,770],0x423a21781387a9540698607465287615564653012432310,[0x2779437865120,0x2a55947863012,0x28a8975360421,0x2b07489360512,0x27b8473960521,0x2ba9584367210,0x2bd7984365201,0x2bb9538276410,0x2c07958362410]⟩) (.leaf ⟨[19,37,56,74,84,140,162,193,262,265],0,[0x4059758624310,0x4069857643210,0x4079876541032,0x4059785264130,0x4069875463120,0x4079867451302,0x4079864753120,0x4079846573210]⟩))) (.node (.node (.leaf ⟨[13,22,42,81,161,196,259,776],0x132b52a93a98b1876a4736598451872547653465401102203,[0x1a99873654201,0x1b39837564201,0x1289478365120,0x1d28957264130,0x1469857621430,0x1d79587326410,0x20f9876325410,0x1df9547816230,0x1fd9846735120,0x1f39583176420,0x2109874265310]⟩) (.leaf ⟨[38,41,74,81,133,146,259,276,524,608],0x1a210a378395692756823846055717564654343120210,[0x3d29548763201,0x3d69548367210,0x3d89643758201,0x3db9568734210]⟩)) (.node (.leaf ⟨[21,26,38,76,97,137,176,259,578],0x20b132a1793a854987983647465187542564654100320321,[0x32a9867543120,0x33d8976543021,0x32b9874653210,0x31e9786250431,0x26f8976150432,0x3419874652310,0x3209782516430,0x3459876425310,0x2b19875246310,0x3409872564310,0x3469876543210]⟩) (.leaf ⟨[7,41,76,82,145,162,280,292,577,896],0x12a34125679a818935547678654675423650421320301,[0x3c97983642510,0x3d06893724051,0x41e5748206931]⟩)))) (.node (.node (.node (.leaf ⟨[22,25,42,76,97,131,261,400],0,[0x1299583764210,0x1609875642310,0x13a9568724310,0x1299857364120,0x1609786542130,0x13a9657824130,0x1689658741320,0x1689567841230,0x1169876513420,0x1169785613240,0x1699867532410,0x16a9687542310,0x16a9865742130,0x1699685732140]⟩) (.leaf ⟨[11,22,76,97,133,176,280,546,769],0xb221ab541a7868373965984255716476534654300102321,[0x2e58942576301,0x2b58492763501,0x36b8429537601,0x3749487265031,0x37b5928761430,0x3ad7893614520,0x39a9641752380,0x3906931287540]⟩)) (.node (.leaf ⟨[14,21,35,73,82,164,280,641,800],0x31ab2a142957097658372047658546170635465021343102,[0x2af9758634201,0x2c19682753041,0x2c96982754130,0x2fe9865734210]⟩) (.leaf ⟨[14,21,73,100,152,162,274,289,515,704],0x241b73a6b25936a986578524873455646540103211320,[0x3e89438657012,0x3c97398456021,0x4165976180432,0x4195389742601,0x3bb6978215403]⟩))) (.node (.node (.leaf ⟨[21,26,35,73,100,134,392,769],0x322b5a919873b1467a8746529365875347615465401202301,[0x1a69582763401,0x1b97982654301,0x1a26985742031,0x1b17986251430,0x23e9857326410,0x2049687214530,0x2057986315420,0x24a9863715420,0x1eb9682713540,0x20b7983615420,0x2566749823510,0x2588946375210,0x2668953674210]⟩) (.leaf ⟨[11,28,37,70,81,168,274,385,546,704],0x314208a19a779645826085731076534656250341232140,[0x3c88497635012,0x3d59672841530,0x3f99687540321,0x3f49483267510]⟩)) (.node (.leaf ⟨[22,37,42,73,140,145,259,336,608],0x2332941875a69462a975186548754376154654010302312,[0x2979832764501,0x3489847653210,0x35a9587634120,0x3439876521340,0x3629487651320,0x3699528174630,0x3889768543120]⟩) (.leaf ⟨[26,41,52,70,81,133,162,259,328,648,772],0x2332ba7a98558762974538146575664510401213032,[0x4309438706521,0x4329783264501]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,81,161,194,769],0x201104b9aa9425a8937658309327564387615487656543021120,[0xca9863275140,0xd79867254130,0xd78967254130,0xd79851746230,0xd78951746230,0xed9825746130,0xed8925746130,0xca9836721540,0xd79876521430,0xd78976521430,0xed9852471630,0xed8952471630,0xd79815472630,0xd78915472630,0xed9876215430,0xed8976215430,0xd79824617530,0xd78924617530,0xd79842165730,0xd78942165730]⟩) (.leaf ⟨[21,42,76,82,97,131,152,164,262,265,560,832],0x122143053425606537a5873b86a949764a871ab90,[]⟩)) (.leaf ⟨[11,21,70,97,140,146,296,560,769],0x12ba43098ba6019378265795430845667125465301422310,[0x28f9873610542,0x2af3892471560,0x2af8392417650,0x39c9652874130,0x39c6952847310]⟩)) (.node (.leaf ⟨[19,28,38,69,74,137,176,289,770],0x23315a4812976a483891459876547653652765020140123,[0x2979758436120,0x2a39867534120,0x2788967240531,0x2c59784605321,0x2d48975604321,0x2e79874156320,0x2ea9875463210,0x2ee9876543210]⟩) (.leaf ⟨[19,28,37,73,98,138,176,324,385,518],0x1023b92a8a375495798364746528745646541021301302,[0x3bc9876150432,0x4098976250413,0x4169874653210,0x40c8972516304,0x4189867534120,0x3ee9875346210,0x4159832675410]⟩))) (.node (.node (.leaf ⟨[22,42,49,67,133,268,448,521],0x422b8317b9a1a9687a8156293564873547653465400121320,[0x19a5948763201,0x1cb5498672301,0x1019874365021,0x1a06978254130,0x1b35984763021,0x1029875631420,0x19f9758620341,0x20d7985624310,0x2217958624130,0x2377589632140,0x1757985263410,0x2227958163420,0x22c7598261430]⟩) (.leaf ⟨[11,21,38,76,152,224,274,289,578,641],0x132a9b26983a987146584752476156543650240130321,[0x3e49428756031,0x3c84398756102,0x3e34976180532,0x3f25389741602,0x3ba4958317620]⟩)) (.node (.leaf ⟨[14,49,73,82,131,164,261,280,546],0x325a0a39791840196528748465347165652765413213200,[0x33f9867415320,0x34a8973465210,0x3068947562310,0x2ab8947326501,0x2f69583246710,0x35f9763842510,0x3619876354201,0x3729685732410,0x37e9768543210]⟩) (.leaf ⟨[28,42,49,70,73,131,164,261,336,530,648],0x23129ab83a758947298354675667546501431210032,[0x4288974152306,0x4359876543021]⟩)))) (.node (.node (.node (.leaf ⟨[14,25,50,67,161,196,261,770],0x311a2ba8b824a397679835192763548765456465402013201,[0x1a27596834102,0x1c69574386210,0x13d9874362510,0x19e9587362410,0x1a97698352410,0x1389574862310,0x1af7584963210,0x1a49546872310,0x1ba9845763210,0x1c29583726410,0x1cc8794625310,0x1c89548726310,0x1cd9847635210,0x16b9563278410,0x1ce9854376210]⟩) (.leaf ⟨[25,42,52,76,82,97,131,261,518,896],0x452ba01901283840719865257466748657363012543210,[]⟩)) (.node (.leaf ⟨[13,19,42,84,134,161,280,352,577],0xb02a31519849798465803347652764570562165302231140,[0x2bd9687532410,0x29c8974265031,0x3089685723140,0x2d99832760451,0x2dd8947651320,0x3037894203651,0x30d8947615230,0x31a9876543210]⟩) (.leaf ⟨[7,41,52,76,82,152,290,385,577,642],0x12ba03129574586098348476576147626355423013210,[0x3f93475698021,0x4213456791820,0x4214357619802,0x3f58941076532]⟩))) (.node (.node (.leaf ⟨[25,42,52,76,82,97,131,261,518],0xa28094519390128437801635762574756876346012543210,[0x26e9875461320,0x26e8975641302,0x26e8796541032,0x26e9874516320,0x26e8976514302,0x26e8795614032,0x26e9876154320,0x26e8974156302,0x26e8794165032,0x26e9871645320,0x26e8971465302,0x26e8791456032,0x27d9876543210]⟩) (.leaf ⟨[11,21,38,56,76,208,289,386,578,641],0x14b3a0b429708761a25696125806537546352314043210,[0x3fd4378596201,0x3fe6489372510,0x4006359427810]⟩)) (.node (.leaf ⟨[14,35,73,82,145,164,261,536,800],0xa31231785b876ba42965984538751476254654013203210,[0x2c99438576210,0x37e7928634501,0x3566982753140,0x3729538671240,0x38f9724568310,0x38d8952734610]⟩) (.leaf ⟨[28,37,42,67,137,146,273,324,518,608,896],0x1a2139a859276836257456157446565304234120310,[]⟩)))))))

private def subTree_14 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,131,321,578],0x14b829a0535342a1078092687948716538746257656530124310,[0x3f9874365210,0x409867354210,0x419687354210,0x416987345201,0x429843765210,0x439768534210,0x437968543201,0x448796543210,0x3f9874632510,0x409867532410,0x419687532410,0x416987432501,0x429843672510,0x439768352410,0x437968452301,0x448796452310,0x429843527610,0x439768425310,0x437968325401,0x448796325410,0x429843256710,0x439768243510,0x437968234501,0x448796234510,0x459876543210]⟩) (.leaf ⟨[28,37,50,74,81,131,168,196,262,521,784],0x3213ab98ba678976398447574556465401212320103,[0x43d9871265034,0x43d8972160543]⟩)) (.leaf ⟨[14,49,69,82,131,164,265,536,800],0x1ba22198ba7148955376985343765476542654320030211,[0x2ff9587623140,0x2b19873251460,0x2869843761520,0x3079628714530,0x3939842765130,0x3948943756210]⟩)) (.node (.leaf ⟨[13,22,42,49,88,164,321,386,515],0x233b4ba9197492186518738456248653675765012004321,[0x29f7986534120,0x2967489356201,0x29f7968451302,0x2967498632510,0x29f7968315402,0x2967498523610,0x29f7986143520,0x2967489265301,0x2a79876543210]⟩) (.leaf ⟨[11,28,49,69,104,134,274,385,546,704],0x3a29485a2813765174698253746156754651003243201,[0x3c09578346021,0x4028469735201,0x3f18697431520]⟩))) (.node (.node (.leaf ⟨[7,28,42,82,161,196,265,529],0x13203a2498ab17ba7538965498435576427651a65402012013,[0x1179648752301,0x1b56948725301,0x1c36598732401,0x1359678352041,0x1c26978245031,0x11b6598732140,0x1b76985720431,0x1917958641230,0x19f9687402531,0x1a79658703241,0x1f89875462310,0x1f98975426310,0x1fa7689531420,0x1fb8975614320,0x1fc9857632140]⟩) (.leaf ⟨[21,26,38,41,67,76,176,385,704,770],0x3204a59847a85129685371604027631766543120503421,[0x3d69783604521,0x3d69783065421]⟩)) (.node (.leaf ⟨[26,35,44,70,81,133,265,386,532],0x103a212b94a8763976519853487642564745654203103021,[0x31e9854761320,0x27f7984652130,0x3299847653210,0x3209857436210,0x27e9687524310,0x2c39864375210,0x32a9685473210,0x32b7985634021,0x32c9867543102,0x32d9687543210,0x2ff9865734210,0x32e9685743210]⟩) (.leaf ⟨[19,28,38,74,133,176,265,352,577,896],0x1a09a82237791582164680507645347656533402411230,[0x4008794250631]⟩)))) (.node (.node (.node (.leaf ⟨[7,25,42,52,76,146,193,289],0,[0x1279876542310,0x1379876542310,0x1309867324510,0x1279867524130,0x1379867524130,0x1309876342150,0x1279867531420,0x1379867531420,0x1309876351240,0x1279876513240,0x1379876513240,0x1309867315420,0x1009876153240,0x1009867135420,0x1439876352140,0x1439867325410]⟩) (.leaf ⟨[14,25,50,100,133,168,259,336,577],0x21ba9198032756749364745264836587065651413320201,[0x2f69842576301,0x3738957462301,0x34a7894615032,0x35e8495736120,0x3088497631520,0x37d8957412360,0x3ab8496135720,0x3a59876543210]⟩)) (.node (.leaf ⟨[21,26,35,44,70,137,336,416,577],0x1493aa298542a3639865517607852167045465201334120,[0x2cd8976543210,0x2e98794635201,0x2cd8967452031,0x2ef8794635021,0x2ad8795641230,0x29f7986205431,0x2f88975613420]⟩) (.leaf ⟨[13,26,49,104,131,164,262,321,532,578],0xa31294b873a6296594625785438745646542103011302,[0x3c79548671320,0x4187948650213,0x3e66497850312,0x4159853716420,0x40f9548716230,0x41f7698245130,0x4047459836021]⟩))) (.node (.node (.leaf ⟨[13,22,35,74,145,196,296,769],0x3200a7916b1a3a293795374664850487258765416541022013,[0x1bd9548762301,0x1be7936854201,0x1625798264031,0x1d26798531420,0x1d37926851430,0x2479876524310,0x2276789324510,0x24e9675824310,0x24f7964835210,0x2528695372410,0x23c9857463210]⟩) (.leaf ⟨[21,26,38,67,76,161,265,386,560,704],0x2ab34a132794568964518762673157564650120341032,[0x3c89487653201,0x3d59583724601,0x3d99473286510]⟩)) (.node (.leaf ⟨[19,41,52,70,138,193,261,536,770],0x135a91742483a9265782165387647635654765042021013,[0x34f5837946102,0x3438473962501,0x2e28495726310,0x2b88437925601,0x3559584367210,0x37c7986325410,0x3839538276410,0x3856958432710]⟩) (.leaf ⟨[13,26,35,52,104,145,194,321,388,518,776],0x3ab1a27946192768516373528567546540321004321,[0x4337983604512,0x4338937165204]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,19,38,74,176,321,641],0x4012a3179b0a3a29868947593846513876542765046542102130,[0x809324875601,0x815382974610,0x5a9874635120,0xd29487635120,0xce4978625130,0x919843765120,0x955983764120,0xe79438756120,0xe86594873120,0x6b9584731620,0x9f4968721530,0xd09685371420,0xd75978361420,0xbf9534871620,0xc16583971420,0xb15973824610,0xe96483925710,0xe16983275410,0xeb8957246310]⟩) (.leaf ⟨[25,42,52,67,76,146,161,261,336,518,648,800],0xab922373a76892753546685475165102434110032,[]⟩)) (.leaf ⟨[14,19,69,98,137,164,280,560,769],0xba5032189940176283946706544837587265165412033201,[0x2e99538762401,0x3624928576301,0x3345893741620,0x36d9832706541,0x39f9634871250,0x3a16921587340]⟩)) (.node (.leaf ⟨[19,28,69,74,134,161,265,290,560],0x103954a2976a804893376157415648725506265213032104,[0x2779487653201,0x2779847652310,0x2909853726410,0x2909583724601,0x2c89348725610,0x2cc9432786510,0x2ce9854763210,0x2ce9584762301,0x2d29458672310]⟩) (.leaf ⟨[26,38,49,73,131,140,261,322,532,608],0x12a392b873a6496598245876435647456540310132120,[0x4099587361420,0x4128497653210,0x3b79854726310,0x40d9548736210,0x3c69548376210,0x4149658743210]⟩))) (.node (.node (.leaf ⟨[14,37,56,67,146,196,265,529],0x21b019a028ba64538760396598451875247635465403312210,[0x1019687253401,0x19e6987235401,0x1ca7698532410,0xfc9687523041,0x1b47698542130,0x1916983751420,0x1c97958630421,0x1c99684713520,0x2099785261340,0x2207985146320,0x2169758461320,0x22a8957426310,0x1747698421530,0x22b9875643210,0x22c9857643210]⟩) (.leaf ⟨[21,38,82,97,131,140,265,304,522,704],0x4a328597216a352986414765871457656530210314302,[0x3b89672458130,0x3ec9768543210]⟩)) (.node (.leaf ⟨[11,21,44,82,97,134,280,385,546],0x103b2a2493b8769a53a9754786a287534564654201110023,[0x32a9683745021,0x3267984365102,0x34c9678543021,0x3369864751320,0x2de7893451602,0x2b77849561302,0x3209867315420,0x34c9857624301,0x3639875346201,0x3649786523410]⟩) (.leaf ⟨[7,56,73,82,100,138,145,268,289,532,546],0x34a182a171975682598473657365246502300443211,[0x4259872651430,0x4258972615403,0x4258792165043,0x4269876543210]⟩)))) (.node (.node (.node (.leaf ⟨[7,26,44,49,193,322,388,521],0x3bb37a159a264908789146328635470657264516542102103,[0x13e9847265301,0x10a5987362410,0x1665937862410,0x13e9874625031,0x10a5978632140,0x1665973682140,0x1766984723510,0x17c7948621350,0x1867598632410,0x17c7984261530,0x1766948273150,0x1867589362140]⟩) (.leaf ⟨[22,42,49,67,88,100,133,265,386,524],0xb0a4512989138060724125763758367465642301542310,[0x3b49875642130,0x3b09785641230,0x3b09875462130,0x3b49785461230,0x3b48973562041,0x3b48793650241]⟩)) (.node (.leaf ⟨[14,21,41,82,131,164,280,352,577],0x10b2a75981387b23a5426945068316570645465203431102,[0x2998974265301,0x3058594723610,0x2be9687532041,0x2d69842760531,0x2db8947651230,0x3067986203451,0x2b58947615320,0x3149876543210]⟩) (.leaf ⟨[11,44,70,81,133,152,274,289,546,704],0xa22189463a71376897578354576416524651403032021,[0x3f47965814023,0x41c7496385102,0x3e29572841630,0x3f97398452610]⟩))) (.node (.node (.leaf ⟨[22,44,49,74,131,321,388,521],0x102431b4aab932a87648976519852437657658365430210012,[0x1b09387265401,0x1c05987263401,0x11f5276983401,0x25f5783692140,0x1b79847620531,0x1b89486720531,0x1e89743826510,0x2376984723510,0x25d6839725410,0x26b7486925310,0x2119731286540,0x2026893271540,0x2686948172530,0x2696497281350,0x1876742983510]⟩) (.leaf ⟨[19,28,38,69,74,137,176,289,704,770],0x322aa4759481469385218765756136754650130230241,[0x3dd9728546031,0x3cc8967240531,0x3c79782615430]⟩)) (.node (.leaf ⟨[14,19,84,97,133,162,265,536,800],0x2bb2a1873a7658359426984151765476534654130032012,[0x3319582764310,0x30e6982735401,0x3469843761250,0x3649628715430,0x38b9824657130,0x38c8943756120]⟩) (.leaf ⟨[13,19,42,84,97,152,194,292,385,518,776],0x23123b9ba8794658976258375467546541032110032,[0x4356897024135,0x4377638194520]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[13,26,38,81,131,289,580],0x40b50aa324329891876893165186705427654765346541210023,[0x749783564210,0x798697453210,0x4b9847635120,0x7b9587624130,0x439548376120,0x839785261430,0x549857362410,0x8e6987451230,0x668964751320,0xa29784651320,0x9a9768452310,0x9e7956842310,0xb58697452130,0x879857326410,0xb67986415230,0xac9768524310,0xb77956824310,0xb88796524130,0xa69854276310,0xb98957364210,0xba9873465210,0xbb9876354210]⟩) (.leaf ⟨[19,28,37,70,176,193,265,290,522,644,832],0x1b329372aa986587637465287565446542310100312,[0x4358694370512]⟩)) (.leaf ⟨[11,38,76,81,152,161,261,530,800],0x3ab2218919587a369845572648465176543654103032021,[0x2e08932754610,0x2da8493675210,0x2ae8429537601,0x30b7928654031,0x3879631852470,0x3898943721650]⟩)) (.node (.leaf ⟨[19,37,42,70,73,148,280,641,770],0xb192aa094108794853683752724637645065651320132104,[0x26c5987643210,0x2939874306521,0x2b36987325410,0x2b76893724510,0x2aa8952376410,0x2aa8592374601,0x2874983276510,0x2c09768235410,0x2bf9672834510]⟩) (.leaf ⟨[28,41,50,70,81,133,138,259,292,584],0x123ba2398ba7689752983545644767456540121013032,[0x4079758634210,0x4089867543210,0x4099786534210,0x4069865174230,0x4099867453102,0x3bc9864753210,0x40a9876543210]⟩))) (.node (.node (.leaf ⟨[13,22,35,81,164,200,266,769],0x3041b2a785287b9346a8136597524816547695365420100123,[0x19a7693852401,0x1ba7649583201,0x1c29584763021,0x1cc6982754130,0x1309876420531,0x1c35697821430,0x11b5679280431,0x1d89687425310,0x1f66798435210,0x2119658724310,0x2129857634120,0x2139684372510,0x2149875463120]⟩) (.leaf ⟨[22,25,35,44,74,112,133,321,642,772],0xa302994868410283713746815605727654561203534120,[0x3b89876451320,0x3d69876415320,0x3d79876145230]⟩)) (.node (.leaf ⟨[22,44,49,69,74,131,265,400,546],0x13329a124a8678476179539875427654564654001320231,[0x32c8967354021,0x33e8697453120,0x2787896530412,0x3438967452301,0x3457984526301,0x3239863275410,0x2809785164320,0x3479875463210,0x3489786453210]⟩) (.leaf ⟨[35,44,69,82,137,148,266,273,608,896],0x2b00b933a57a9258671186054726713656451434022130,[0x3f79876543210,0x3f79657821340]⟩)))) (.node (.node (.node (.leaf ⟨[14,21,35,73,100,146,280,641],0x21a03939858671a08279540684365712656754346501242130,[0x1399784653201,0x12a7983654201,0x1617659823401,0x1159658734021,0x11b9876543120,0x1318957361420,0x1327986451230,0x1158976415320,0x16b8974615320,0x16c9867534210,0x16d9876543120,0x16e9865743210,0x16f9875642130]⟩) (.leaf ⟨[11,22,88,97,133,176,268,546,769],0x1341a2892b9859a73976586428751476534654203103021,[0x3608923547601,0x2b68492763501,0x2ed8439576201,0x3825893764120,0x2bf5829761430,0x3a09642851370,0x3926923158740]⟩)) (.node (.leaf ⟨[11,21,38,76,82,168,304,385,577],0x20bba1a94105784369382486256754031765765230143210,[0x2f08954763201,0x2ed8594736201,0x2ed8954763021,0x2f08594736021,0x2837985610432,0x2fd8795641230,0x2fd8975614320]⟩) (.leaf ⟨[21,56,70,73,140,162,274,289,515,704],0xb51a902818033286437650765742656541654342032110,[0x3fc5967284031,0x3e74375869210,0x4217498532610]⟩))) (.node (.node (.leaf ⟨[21,26,35,70,164,328,385,521],0x531b3a2078a93028719b428767465186536704546521042310,[0x1bb6938754210,0x1ab5397862401,0x1d15397864120,0x2409875326410,0x1719478216530,0x17e6978315420,0x2509854716320,0x24f6794823510,0x2287849615320,0x1ff6497812530,0x25b6984375210,0x2328579164320,0x2679843675210]⟩) (.leaf ⟨[7,28,41,82,100,138,145,290,577,772],0x239ab1973846a98382765746354755646521004221103,[0x3bd9781560324,0x3bd7985106342,0x3f88975164320,0x3f89871546302]⟩)) (.node (.leaf ⟨[21,26,38,76,97,137,259,656,800],0x234a12839867b86a7345917548462576541654100320321,[0x3289853762410,0x3027893564201,0x3319548763021,0x36c9682715430,0x3879874652130]⟩) (.leaf ⟨[14,19,52,88,97,133,162,265,322,648,772],0x3112a474a8529768365198357265476502340310421,[0x4259658714302]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,21,41,82,162,321,641],0x20110bba44ba6a92837693259387504387615487656543201102,[0xfa9786534210,0xcb9874265130,0xd69587264130,0xd05968174230,0xd59843756120,0xd86983745120,0xee9638574120,0xf67695843120,0xcb8947621530,0xd09586712430,0xd65978621430,0xd58934571620,0xee6983751420,0xd89638471520,0xf66759481320,0xe09485217630,0xe04958126730,0xe19534618720,0xeb7693815420,0xe15943167820,0xeb6739184520]⟩) (.leaf ⟨[25,42,52,67,76,133,146,262,289,592,672,776],0x9566a3b50746419731b82147203852908b89a51270,[0x4429876543210]⟩)) (.leaf ⟨[11,21,44,50,70,152,193,352,769],0x3193a2944a8597618075845622765076415653201332140,[0x2f49845726301,0x2f58956724301,0x2f49845762031,0x2f58956742031,0x2f38971650342,0x2f38971605432,0x3a68967034521]⟩)) (.node (.leaf ⟨[11,21,44,70,97,146,280,385,546],0x43a165a9198042476927657820587543365651023132104,[0x2988947365102,0x2a48697543021,0x2c89864751320,0x2917984561302,0x2f19758631402,0x2b07984615302,0x2eb9875346201,0x2ef9786543210]⟩) (.leaf ⟨[26,38,49,73,131,140,276,322,517,608],0x2a3284957b36a86394725716548745646541301012023,[0x3ca9687450312,0x4177598643021,0x3b79864705312,0x40f7948625130,0x4189658347201,0x4199857643201]⟩))) (.node (.node (.leaf ⟨[26,44,49,67,133,262,448,521],0x12b10ab92a789465153870698524376547654365433210201,[0x1609847265301,0x1035987362410,0x1655948763201,0x1609874625031,0x1035978632140,0x1655984673021,0x1767985632410,0x20e7958621430,0x21a7598632410,0x20e7985261340,0x1767958362140,0x21a7589362140]⟩) (.leaf ⟨[11,21,38,76,152,224,274,289,577,642],0x13b294a7286398a174594652874157656532043103021,[0x3e89528746013,0x3c94398756120,0x3ee4976180532,0x3f06479832501,0x3bb4958317602]⟩)) (.node (.leaf ⟨[22,37,42,76,81,137,259,642,784],0x1332a182a80689074598515476247653654765421031320,[0x2ff9538764021,0x3419847326510,0x2f79865372410,0x3609784365210,0x3737984365210,0x2e89638274501,0x37f9752864310]⟩) (.leaf ⟨[26,44,49,67,84,137,162,261,328,518,656],0x32ba8217a9468375298457646575364501124330102,[0x4277984125306,0x4318976534201]⟩)))) (.node (.node (.node (.leaf ⟨[13,22,42,97,145,322,388,515],0x10bb31a092a377286589476098751423765456465422031310,[0x10c4987365210,0x1a24893765201,0x19f9874632510,0x1a59568723401,0x13c5987632410,0x1a89853672410,0x1416893572401,0x1b16849752310,0x1b45497682301,0x1c99587326401,0x1c56987325410,0x1cf5983627410,0x1d05468927301,0x1cd7948265310,0x1677496285301,0x1d16742859310]⟩) (.leaf ⟨[22,35,56,81,100,133,138,265,322,524],0xb0a328a914217618375574628456357564652013043021,[0x3bc9758613420,0x3c28967532140,0x3ca9786542310,0x3c19857164320,0x3be8967352041,0x3cb9786453210,0x3b79874563210,0x3d29876543210]⟩)) (.node (.leaf ⟨[13,19,38,74,97,152,276,641,800],0x54b132a8a914084670563928753864507265615032123140,[0x2ba9658734201,0x2dc9863754120,0x2da6892475130,0x30e7982614530,0x3169865731420]⟩) (.leaf ⟨[14,49,67,100,133,152,265,274,546,704],0x125a8a342979516683484652417653757650423123100,[0x41a6975428013,0x41d7495386201,0x3eb9438157620]⟩))) (.node (.node (.leaf ⟨[25,42,52,67,76,146,161,261,518],0x2130a2b198a9840706358547154762485675365014332210,[0x27e9867451320,0x27e8967541302,0x27f9876543021,0x2709875614320,0x26f7985614203,0x2788976534201,0x26f9785164230,0x2708975164302,0x2789876354210,0x2809876453210,0x2808976543201,0x2819876543021,0x2829867435210]⟩) (.leaf ⟨[13,22,42,49,131,196,280,352,577,896],0x1a3958a22376956048153647265760156454302121430,[0x3db7984265130]⟩)) (.node (.leaf ⟨[14,49,73,82,131,164,261,536,800],0x3a12b30849807286a175965437562487165645423123100,[0x3576982743150,0x2ac9528671340,0x2fc9628715340,0x38b9623875410,0x3898952743610]⟩) (.leaf ⟨[7,25,42,84,140,161,274,321,548,578,896],0xa9821821473980703560547647563156205134432210,[]⟩)))))))

private def subTree_15 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[19,28,37,42,70,73,385],0,[0x409875463210,0x409785463210,0x409875643120,0x409785643120,0x409876541320,0x409786541320,0x469875426310,0x479876541320,0x479786541320,0x487986541320,0x479875643120,0x479785643120,0x487985643120,0x499876542130,0x499786542130,0x479875463210,0x479785463210,0x487985463210,0x499876452310,0x499786452310,0x499874653210,0x499784653210]⟩) (.leaf ⟨[25,44,50,69,74,131,148,289,448,518,776],0x2bb3a153a6497659836487474556465410022321130,[0x43e6983724105,0x4317895063412,0x4327948365012]⟩)) (.leaf ⟨[22,42,49,69,137,208,259,524,800],0x3b122178ba675964a825936548745376541654013302120,[0x35c7896453201,0x36a7869452301,0x2d59867254130,0x3779648753120,0x2737589620431,0x35c9584671320]⟩)) (.node (.leaf ⟨[22,25,44,69,74,131,176,289,770],0x12032a9840a9859471584728536047651635765103243210,[0x2979748536021,0x2a38957634021,0x29a9748530621,0x2a08957630421,0x2729783615420,0x29f8975614320,0x2a89876153420,0x2a99865742310,0x2aa9876543210]⟩) (.leaf ⟨[22,25,42,76,97,131,261,400,672,832],0x3a11bba903496823652875107652764056452043214301,[]⟩))) (.node (.node (.leaf ⟨[14,41,50,67,145,196,261,536],0x20b109ba323968587460a17593654875247615465423102310,[0x12f9628745310,0x1bd8927634501,0x1a97698532410,0x1a56987254130,0x1119684751320,0x1bd9648751320,0x1639683715420,0x1ea9784265310,0x1e68975342610,0x1f39748265310,0x1ef8957423610,0x1fa9876432510,0x1fd9875643210,0x1fe9857643210]⟩) (.leaf ⟨[11,21,38,56,76,146,161,321,578,772],0x2ba4309615471038678250915726548763640125334210,[0x3d79867450231,0x3d78967540213]⟩)) (.node (.leaf ⟨[13,22,42,88,100,145,289,386,515],0x2103a9a98012878375984505764176523456645301243210,[0x2987839456201,0x2ff7489365201,0x2ff7849632501,0x2987389542601,0x27f6987215430,0x29d8479623510,0x29d8749265310,0x32f9876542310,0x32f9786453210]⟩) (.leaf ⟨[35,44,69,82,137,148,266,273,672,832],0x245bb343a6a2641975986548752763546580131022130,[0x41d9876543210,0x4039657821340]⟩)))) (.node (.node (.node (.leaf ⟨[19,28,37,42,70,137,304,577],0x402319a3829b871a7528946558673275647635165410004312,[0x1309768452301,0x1288976453210,0x1388796345201,0x1309768542031,0x1288976543120,0x1388796435021,0x1009786450321,0x10e8796521430,0x1379876504231,0x1388967512340,0x1379876054321,0x1388967152430,0x1449876543210,0x1459876541320]⟩) (.leaf ⟨[14,37,50,73,84,152,259,641,800],0x302a02b75a81419369175743654852687650654413032201,[0x2f79862753401,0x3727893465201,0x3079648753021,0x3869872145360,0x3a29864751230]⟩)) (.node (.leaf ⟨[13,22,35,74,100,145,280,416,577],0x132b9a2891673a689405547627853167045465201343120,[0x2ce8973654210,0x2db8794653201,0x2d18973546120,0x2dd8794653021,0x28a7895260431,0x2f98974651320,0x2f37985216340]⟩) (.leaf ⟨[21,42,73,112,131,140,262,289,530,580],0x23b18ab151a7692748942746353856754654002033211,[0x3bf9587620431,0x4175497680321,0x3ce9458726310,0x41f8957264301,0x41b9542786130,0x41e7549863201]⟩))) (.node (.node (.leaf ⟨[22,25,35,69,138,164,328,769],0x2400b3a18b9a7a826391826548375176547654065431022103,[0x1b36792853401,0x1146985742031,0x1d07968351420,0x1579875216340,0x1e69687215430,0x1e77968425310,0x2479864715320,0x1806793814520,0x24c9648713520,0x24d7948625310,0x23c8974365120,0x2539854762310]⟩) (.leaf ⟨[13,50,67,84,104,134,145,266,289,896],0xa1124a983713986275684750736505646520433224011,[0x3c39874365210,0x3c39784632510]⟩)) (.node (.leaf ⟨[22,35,44,73,145,194,261,522,784],0x2aa91380827634087598367146547651562654133420210,[0x3435984763102,0x3036938754102,0x34b9638752410,0x2a09874326510,0x3119684375210,0x2f96984372501,0x36e9748365210,0x3707938264501]⟩) (.leaf ⟨[13,26,35,52,104,145,196,321,386,518,776],0xba29934816125765816374537546565230142004321,[0x4347983604152,0x4348937165024]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,21,41,82,224,259,641],0x2011ba348b8925986a7356293507648674153706546542301102,[0x7e4978263510,0x6c9487365120,0xb25978264130,0xc99483756210,0xd85972846130,0xa39438765120,0xa56489753120,0x909847621530,0x5b9487631520,0x945987621430,0xd09483762510,0xe26982751430,0xb29438671520,0xb45489761320,0xdd9487316520,0xe34987216530,0xde9436817520,0xe55387926410,0xea5379284610,0xeb5482937610]⟩) (.leaf ⟨[21,42,67,88,100,134,161,265,274,524,656,800],0x2ba33279a42689583645475156765013414010322,[0x4419362754810]⟩)) (.leaf ⟨[11,38,88,97,140,146,261,529,800],0x3a521987b1740a832786946158546073265465013422310,[0x2ae8592437610,0x2e84892536701,0x2ec5892473160,0x39b9854761320,0x3a27953821640]⟩)) (.node (.leaf ⟨[21,42,70,73,146,161,259,268,560],0x32230b4981a870a95478658175257613654465141233200,[0x29d9837654201,0x29d9837562410,0x2959583726401,0x2959583274610,0x2c69652783410,0x2d09874562310,0x2c99584672310,0x2d29768543210]⟩) (.leaf ⟨[13,26,38,84,104,145,289,386,515,704],0x41238ba12739759654158263876547566450310243201,[0x3df7389546201,0x4017389462501,0x3d36987105432,0x3db5369827410]⟩))) (.node (.node (.leaf ⟨[14,19,41,69,148,162,328,769],0x21321b98ba7059874a8365093654874517654265401323210,[0x1ad5792683410,0x13a9586372041,0x1ad6978354021,0x1925796821340,0x1d08947560321,0x2089876325410,0x2269687341520,0x22d7968345210,0x2277693842150,0x1807693481520,0x22e9854763120]⟩) (.leaf ⟨[14,21,67,100,152,161,265,274,546,704],0x3a198b27a129808316527654740656534654243103021,[0x3d89537864120,0x3db8397465012]⟩)) (.node (.leaf ⟨[14,19,37,73,152,162,276,578,769],0x144b2a86a93792376789258375437654568654201101032,[0x34d8964753012,0x3526958734012,0x3459678450321,0x32c4987360521,0x3659876413502,0x2b85879306412,0x3668593476210,0x3679765832401]⟩) (.leaf ⟨[7,56,73,82,100,138,145,276,289,524,546],0x2a329b187a946298683574547556465301104331022,[0x4279782315460,0x4277982351406,0x4288792165043,0x4299876543210]⟩)))) (.node (.node (.node (.leaf ⟨[19,28,37,42,193,322,388,521],0x1025b9a354a394827089146757061538762764565340123120,[0x1046987543210,0x1675938672410,0x1675983762140,0x14f9874126530,0x14f9847216350,0x15e9587216430,0x1266987321540,0x1796984712530,0x1756948712350,0x1857589612340,0x1756984172530,0x1796948172350,0x1857598162430]⟩) (.leaf ⟨[26,41,52,70,81,133,162,259,328,524],0x12a192a37398694761586248354756547650430102321,[0x3bc9876524310,0x3bd9876534120,0x3be9785641230,0x3af9783261540,0x3bf9786452301,0x3b69874653210,0x3c09876543210]⟩)) (.node (.leaf ⟨[14,19,37,73,98,152,276,641,800],0x24b1a398b8120a3697562048758064571365654023143102,[0x2b69658734201,0x2d78953762140,0x2da7983564021,0x2b67982614530,0x3139865731420]⟩) (.leaf ⟨[14,52,73,82,133,168,273,290,515,704],0x12319ba65872986937474625874536514650340322110,[0x3d39583746012,0x41c5398746102,0x3b96975820431,0x41e4375982610]⟩))) (.node (.node (.leaf ⟨[14,49,82,100,131,261,521,896],0x12b1945a93723876a95637842651367548765465403211200,[0x1ad9487256301,0x1b34987265310,0x1ad9847526031,0x1b34897625130,0x1ec6749831520,0x20c6479821530,0x20c6749281350,0x1ec6479381250,0x2568954761320,0x2568594671230]⟩) (.leaf ⟨[11,21,44,70,97,152,274,385,546,704],0x3429081aa9158268574071365076536452650143232410,[0x3df8497365102,0x3d99582761430,0x3fe9578632410]⟩)) (.node (.leaf ⟨[22,25,37,74,131,224,268,304,577],0x21051aba9239793875316847520864567405468243031102,[0x29d7984236501,0x3568597634201,0x3048935764120,0x2ab7896240351,0x2af8943761520,0x3078935417620,0x38d9876524310]⟩) (.leaf ⟨[7,25,42,76,146,161,276,321,548,578,896],0x43ba922971846376158176556375264510230044321,[0x4269875436210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[22,42,49,67,133,265,524],0x40a213b87910942a957085618378356437654726546542013210,[0x749648753210,0x7c7968543201,0x7c7698452301,0x3f9875364120,0x769678254130,0x7c9584763120,0x3f9785631420,0x769768521430,0x7c9854671320,0x5f9876524310,0x9b9786523410,0xa07986524310,0xa69768514320,0xae7968524130,0xb67698521430,0x9b9876254310,0x5f9786253410,0xa07896253410,0xa69678153420,0xb67968254130,0xae7698251430,0xbc9876543210,0xbd8976543210,0xbd8796452310,0xbe8769542130]⟩) (.leaf ⟨[21,35,56,74,146,196,292,321,392,518,521],0x522389b71a6a9425853643874567546510401312032,[0x4326973815402,0x43f7389614520,0x4336892175340,0x43f6849173205]⟩)) (.leaf ⟨[7,73,82,138,161,273,292,524,560],0x3b4a9218718764b35a26941658753476254654102303021,[0x3854298657301,0x2a19738526140,0x2e39823675140,0x3889421765830,0x38a5921864730,0x39b5193628470,0x39c5149376280]⟩)) (.node (.leaf ⟨[37,42,70,73,131,148,273,536,770],0x1435a2584a26079073658914647108265375765102303421,[0x26d9487652130,0x2b29438751620,0x2a89874316520,0x2949852376410,0x2889483276510,0x2ad5893274601,0x2b59538267410,0x2bd6938275410,0x2b99532867410,0x2be6932875401]⟩) (.leaf ⟨[28,41,50,69,74,134,145,259,292,704],0x122b39a7836a894539854567424767456540101312230,[0x4079548761320,0x40a9687453012,0x4079584716302,0x40a9678435021]⟩))) (.node (.node (.leaf ⟨[13,22,35,81,168,196,266,769],0x1b41b3283a9792836a93b6578451267548765465402102103,[0x1946793854201,0x1b47649582301,0x1389578364021,0x1af5789264031,0x1c36598731420,0x1ce7693851420,0x1d99687423510,0x2157698423510,0x2169658724310,0x2179856734120,0x1f49684372510,0x2189875463120]⟩) (.leaf ⟨[14,19,41,52,88,133,194,290,577,772],0x9a13a9487242185685371547623856754652103004321,[0x3e29867541302,0x3da8956741320,0x3e29768405213,0x3d98956704231,0x3b98947256310]⟩)) (.node (.leaf ⟨[28,37,42,70,81,137,274,416,515],0x1ba239124a9878375385647465127465564654001323210,[0x32d8967543120,0x32e8697534102,0x2809784650312,0x3247984651320,0x3427698541302,0x3216897305412,0x3448967523410,0x2a37984265310,0x3488975643210,0x3028795634201]⟩) (.leaf ⟨[11,21,38,88,161,194,268,304,577,896],0x21b21b3a6a98593748456248651673457650413230021,[0x3e17983425610,0x41c6798140352]⟩)))) (.node (.node (.node (.leaf ⟨[14,37,50,67,137,196,273,536],0x30b213b0891a28a96430786584765527636745146510423210,[0x12b9628754310,0x13b8947652301,0x1657698532410,0x11c9876543120,0xff9874361520,0x1609678251430,0x13b9673851420,0x1709874365210,0x1718975364210,0x1729847365210,0x1738957364210,0x1749876532410,0x1759875643210,0x1769857641320]⟩) (.leaf ⟨[28,37,42,70,137,273,386,530,577],0x32139b182b769a7645a9543784518754256654010233210,[0x3753958764021,0x3534597836012,0x3759476850321,0x3535479830621,0x2a87895306421,0x2a88759304612,0x3688734905621,0x3aa8965274310,0x3ac8694375201,0x3ac6849372510,0x3ad5489327610]⟩)) (.node (.leaf ⟨[13,26,38,67,84,168,273,641,800],0x32aa19246587089150376746521853607465465012343210,[0x2ec9638742501,0x2f29658732041,0x2949682730541,0x2e36982750431,0x2fe9762815430]⟩) (.leaf ⟨[13,26,38,67,148,161,200,273,352,770],0xb011342979a35987825485761376542656454200311032,[0x3ee9862574130,0x4169864271530,0x41a9867215430,0x3e59852714630]⟩))) (.node (.node (.leaf ⟨[19,28,37,74,162,324,385,521],0x10ab41a0923879257689731545864037657625465432031120,[0x10c4987653102,0x1bc5387962410,0x1cd5829763140,0x1a79487261350,0x24b9875216430,0x16c9478216350,0x1826978312540,0x2549843716520,0x2436794821350,0x21b6849712530,0x2196497812350,0x2687985361420,0x21f7369185240,0x2698953762410]⟩) (.leaf ⟨[7,28,41,82,138,145,290,324,548,577],0x213499a81a97876458472457631657356250320321104,[0x3e56597481023,0x3e55694718032,0x3f59853276410,0x3f98976543021]⟩)) (.node (.leaf ⟨[14,41,50,69,131,148,273,328,608],0x211b9ba82a9453769835827543765476541654030132210,[0x3779387642510,0x2c79487263150,0x37e9586742130,0x3429786521430,0x3549847651320,0x2a99528136740,0x3889857634210]⟩) (.leaf ⟨[37,42,70,81,131,140,265,274,532,608,896],0x12baa13976283594268371567575646504312430201,[0x42e8956427013]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[28,37,42,70,73,131,273,530],0x20a104a4838129793785039654586714756276565312043210,[0xfb9875643120,0xfb8976543102,0xfc8796543021,0xfb9876541320,0xfb8975641302,0xfc8795640321,0xfd9875426310,0xfe9867325410,0xfe9863724510,0xff9875463210,0x1009785463210,0x1007984563201,0x1019876452310,0x1018976453201,0x1028796543210,0x1019874653210,0x1018974652301,0x1028795642310,0x1039876543210]⟩) (.leaf ⟨[35,69,82,104,138,145,164,262,280,521,532,800],0xa21b5376ba3549489548375765654041321202103,[0x4429812376504,0x4428921375640]⟩)) (.leaf ⟨[7,25,42,52,76,146,224,321,641],0xb03329184a98546880175275064176576452653210332140,[0x2f68971653402,0x2fb8967523410,0x2f69817635042,0x2fb9876532140,0x2f69817640532,0x2fb9876541230,0x2f68971604352,0x2fb8967514320,0x3a69876154320]⟩)) (.node (.leaf ⟨[19,28,69,74,134,161,265,304,546],0xb401a9952768304837318655471672645075265123032104,[0x2a59587634120,0x27b8947652301,0x2909854716320,0x2e28974615320,0x2f17938516420,0x2e49754863210,0x2e88954763210,0x2f09786532410,0x2f29768524310]⟩) (.leaf ⟨[19,44,69,88,134,161,265,290,522,532],0x23190ba96428708176985125747533656454142323100,[0x3f58679542310,0x3f57896451032,0x41a9657482310,0x41a5976841032,0x41a6795840123,0x41a7569483201]⟩))) (.node (.node (.leaf ⟨[22,42,49,67,133,324,392,521],0x130b21ab92a855967240876419365875047645365420310312,[0x1945928673401,0x1d15476983201,0x1c06987254130,0x1109874621530,0x15b9853716420,0x1ee6984725310,0x2256938714520,0x2398597624310,0x2099843176520,0x1797983265410,0x1fe6948173520,0x2307589263410,0x23c6721985340]⟩) (.leaf ⟨[11,21,38,88,168,196,274,289,578,641],0x231293b8ba78975984527456476535646531043201102,[0x3c49487651032,0x3ed4956871032,0x3d14378659021,0x3ef6389452710,0x3b35987324610]⟩)) (.node (.leaf ⟨[28,37,70,73,138,145,259,304,546],0x12957a394518072a1669048462548365375765431203201,[0x2cb9438756021,0x3438947653021,0x2ab8397456021,0x34f9487651320,0x3539875614320,0x3409843276510,0x2e49632874510,0x3509854762310,0x3629786453210,0x37f9768523410]⟩) (.leaf ⟨[22,37,56,73,98,131,196,266,273,524,656],0x23b289173a76a964248587556375464501104312302,[0x4309768135402,0x4359786352410,0x4329874652301]⟩)))) (.node (.node (.node (.leaf ⟨[19,28,37,74,162,193,262,521],0x301a035a941986942838275046287654763576565142210013,[0x19c6984753120,0x1a17948653210,0x19c9687451302,0x1a19746852301,0x1349874326510,0x14c9678435201,0x16b6987432510,0x16b9684735201,0x14c6974832510,0x1b59847635201,0x1b58946732510,0x1d29876543210,0x1bd9864375201,0x1bd8963472510,0x1cf9876453201,0x1cf8974652310,0x1bb9846573210]⟩) (.leaf ⟨[26,44,49,70,73,148,162,259,517,776],0xa2132a988947131765986527465746534650124330021,[0x3c29785614230,0x3bd7985623041,0x3bd9785263401,0x3c27985164320,0x3d39876453102,0x3d38976543012]⟩)) (.node (.leaf ⟨[11,21,50,76,134,161,296,336,577],0x1023a92018a9793855846847534765076541652301432210,[0x2c09786523410,0x2778976254031,0x30c9785632140,0x28c9847610532,0x2987893401562,0x30e8947561230,0x2f08945617320,0x31c9876453210]⟩) (.leaf ⟨[28,49,69,74,131,164,265,274,546,704],0x13a208175a69850298536572474613754654243301210,[0x4219587634120,0x41a9483265710]⟩))) (.node (.node (.leaf ⟨[21,26,38,41,76,131,176,321,578],0x12a093a34848770126928738576057641645365015224310,[0x2719867453021,0x2718967543012,0x27a9874653210,0x2719867540321,0x2718967450312,0x27a9874562310,0x2839876524310,0x2839876253410,0x2849876543210]⟩) (.leaf ⟨[26,38,41,69,131,148,273,322,524,608],0x122395a84a16397268735946154758567654301032012,[0x3bd8954670213,0x3d29658742310,0x3ed9647358210,0x4019876534210]⟩)) (.node (.leaf ⟨[14,35,69,82,148,168,265,529,800],0x23b011378ba074a919625706544856387256645413203201,[0x2fc9638752401,0x37f6928735401,0x3724892761530,0x3919853764120,0x38e7954826130]⟩) (.leaf ⟨[25,37,50,74,148,168,193,259,324,518,776],0x312a5286a4719653982457387565146504130432021,[0x4397862915430,0x4389683175420]⟩)))))))

private def rowsTree : BTree Row :=
  (.node (.node (.node (.node subTree_0 subTree_8) (.node subTree_4 subTree_12)) (.node (.node subTree_2 subTree_10) (.node subTree_6 subTree_14))) (.node (.node (.node subTree_1 subTree_9) (.node subTree_5 subTree_13)) (.node (.node subTree_3 subTree_11) (.node subTree_7 subTree_15))))

set_option maxHeartbeats 256000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx [3] 10 rowsCount rowsTree idx = true) := PLift.up (by
  have c0 : checkRange [3] 10 1091 rowsTree 0 16 = true := by decide +kernel
  have c1 : checkRange [3] 10 1091 rowsTree 16 16 = true := by decide +kernel
  have c2 : checkRange [3] 10 1091 rowsTree 32 16 = true := by decide +kernel
  have c3 : checkRange [3] 10 1091 rowsTree 48 16 = true := by decide +kernel
  have c4 : checkRange [3] 10 1091 rowsTree 64 16 = true := by decide +kernel
  have c5 : checkRange [3] 10 1091 rowsTree 80 16 = true := by decide +kernel
  have c6 : checkRange [3] 10 1091 rowsTree 96 16 = true := by decide +kernel
  have c7 : checkRange [3] 10 1091 rowsTree 112 16 = true := by decide +kernel
  have c8 : checkRange [3] 10 1091 rowsTree 128 16 = true := by decide +kernel
  have c9 : checkRange [3] 10 1091 rowsTree 144 16 = true := by decide +kernel
  have c10 : checkRange [3] 10 1091 rowsTree 160 16 = true := by decide +kernel
  have c11 : checkRange [3] 10 1091 rowsTree 176 16 = true := by decide +kernel
  have c12 : checkRange [3] 10 1091 rowsTree 192 16 = true := by decide +kernel
  have c13 : checkRange [3] 10 1091 rowsTree 208 16 = true := by decide +kernel
  have c14 : checkRange [3] 10 1091 rowsTree 224 16 = true := by decide +kernel
  have c15 : checkRange [3] 10 1091 rowsTree 240 16 = true := by decide +kernel
  have c16 : checkRange [3] 10 1091 rowsTree 256 16 = true := by decide +kernel
  have c17 : checkRange [3] 10 1091 rowsTree 272 16 = true := by decide +kernel
  have c18 : checkRange [3] 10 1091 rowsTree 288 16 = true := by decide +kernel
  have c19 : checkRange [3] 10 1091 rowsTree 304 16 = true := by decide +kernel
  have c20 : checkRange [3] 10 1091 rowsTree 320 16 = true := by decide +kernel
  have c21 : checkRange [3] 10 1091 rowsTree 336 16 = true := by decide +kernel
  have c22 : checkRange [3] 10 1091 rowsTree 352 16 = true := by decide +kernel
  have c23 : checkRange [3] 10 1091 rowsTree 368 16 = true := by decide +kernel
  have c24 : checkRange [3] 10 1091 rowsTree 384 16 = true := by decide +kernel
  have c25 : checkRange [3] 10 1091 rowsTree 400 16 = true := by decide +kernel
  have c26 : checkRange [3] 10 1091 rowsTree 416 16 = true := by decide +kernel
  have c27 : checkRange [3] 10 1091 rowsTree 432 16 = true := by decide +kernel
  have c28 : checkRange [3] 10 1091 rowsTree 448 16 = true := by decide +kernel
  have c29 : checkRange [3] 10 1091 rowsTree 464 16 = true := by decide +kernel
  have c30 : checkRange [3] 10 1091 rowsTree 480 16 = true := by decide +kernel
  have c31 : checkRange [3] 10 1091 rowsTree 496 16 = true := by decide +kernel
  have c32 : checkRange [3] 10 1091 rowsTree 512 16 = true := by decide +kernel
  have c33 : checkRange [3] 10 1091 rowsTree 528 16 = true := by decide +kernel
  have c34 : checkRange [3] 10 1091 rowsTree 544 16 = true := by decide +kernel
  have c35 : checkRange [3] 10 1091 rowsTree 560 16 = true := by decide +kernel
  have c36 : checkRange [3] 10 1091 rowsTree 576 16 = true := by decide +kernel
  have c37 : checkRange [3] 10 1091 rowsTree 592 16 = true := by decide +kernel
  have c38 : checkRange [3] 10 1091 rowsTree 608 16 = true := by decide +kernel
  have c39 : checkRange [3] 10 1091 rowsTree 624 16 = true := by decide +kernel
  have c40 : checkRange [3] 10 1091 rowsTree 640 16 = true := by decide +kernel
  have c41 : checkRange [3] 10 1091 rowsTree 656 16 = true := by decide +kernel
  have c42 : checkRange [3] 10 1091 rowsTree 672 16 = true := by decide +kernel
  have c43 : checkRange [3] 10 1091 rowsTree 688 16 = true := by decide +kernel
  have c44 : checkRange [3] 10 1091 rowsTree 704 16 = true := by decide +kernel
  have c45 : checkRange [3] 10 1091 rowsTree 720 16 = true := by decide +kernel
  have c46 : checkRange [3] 10 1091 rowsTree 736 16 = true := by decide +kernel
  have c47 : checkRange [3] 10 1091 rowsTree 752 16 = true := by decide +kernel
  have c48 : checkRange [3] 10 1091 rowsTree 768 16 = true := by decide +kernel
  have c49 : checkRange [3] 10 1091 rowsTree 784 16 = true := by decide +kernel
  have c50 : checkRange [3] 10 1091 rowsTree 800 16 = true := by decide +kernel
  have c51 : checkRange [3] 10 1091 rowsTree 816 16 = true := by decide +kernel
  have c52 : checkRange [3] 10 1091 rowsTree 832 16 = true := by decide +kernel
  have c53 : checkRange [3] 10 1091 rowsTree 848 16 = true := by decide +kernel
  have c54 : checkRange [3] 10 1091 rowsTree 864 16 = true := by decide +kernel
  have c55 : checkRange [3] 10 1091 rowsTree 880 16 = true := by decide +kernel
  have c56 : checkRange [3] 10 1091 rowsTree 896 16 = true := by decide +kernel
  have c57 : checkRange [3] 10 1091 rowsTree 912 16 = true := by decide +kernel
  have c58 : checkRange [3] 10 1091 rowsTree 928 16 = true := by decide +kernel
  have c59 : checkRange [3] 10 1091 rowsTree 944 16 = true := by decide +kernel
  have c60 : checkRange [3] 10 1091 rowsTree 960 16 = true := by decide +kernel
  have c61 : checkRange [3] 10 1091 rowsTree 976 16 = true := by decide +kernel
  have c62 : checkRange [3] 10 1091 rowsTree 992 16 = true := by decide +kernel
  have c63 : checkRange [3] 10 1091 rowsTree 1008 16 = true := by decide +kernel
  have c64 : checkRange [3] 10 1091 rowsTree 1024 16 = true := by decide +kernel
  have c65 : checkRange [3] 10 1091 rowsTree 1040 16 = true := by decide +kernel
  have c66 : checkRange [3] 10 1091 rowsTree 1056 16 = true := by decide +kernel
  have c67 : checkRange [3] 10 1091 rowsTree 1072 16 = true := by decide +kernel
  have c68 : checkRange [3] 10 1091 rowsTree 1088 3 = true := by decide +kernel
  have m0_0 := checkRange_add rfl rfl c0 c1
  have m0_1 := checkRange_add rfl rfl c2 c3
  have m0_2 := checkRange_add rfl rfl c4 c5
  have m0_3 := checkRange_add rfl rfl c6 c7
  have m0_4 := checkRange_add rfl rfl c8 c9
  have m0_5 := checkRange_add rfl rfl c10 c11
  have m0_6 := checkRange_add rfl rfl c12 c13
  have m0_7 := checkRange_add rfl rfl c14 c15
  have m0_8 := checkRange_add rfl rfl c16 c17
  have m0_9 := checkRange_add rfl rfl c18 c19
  have m0_10 := checkRange_add rfl rfl c20 c21
  have m0_11 := checkRange_add rfl rfl c22 c23
  have m0_12 := checkRange_add rfl rfl c24 c25
  have m0_13 := checkRange_add rfl rfl c26 c27
  have m0_14 := checkRange_add rfl rfl c28 c29
  have m0_15 := checkRange_add rfl rfl c30 c31
  have m0_16 := checkRange_add rfl rfl c32 c33
  have m0_17 := checkRange_add rfl rfl c34 c35
  have m0_18 := checkRange_add rfl rfl c36 c37
  have m0_19 := checkRange_add rfl rfl c38 c39
  have m0_20 := checkRange_add rfl rfl c40 c41
  have m0_21 := checkRange_add rfl rfl c42 c43
  have m0_22 := checkRange_add rfl rfl c44 c45
  have m0_23 := checkRange_add rfl rfl c46 c47
  have m0_24 := checkRange_add rfl rfl c48 c49
  have m0_25 := checkRange_add rfl rfl c50 c51
  have m0_26 := checkRange_add rfl rfl c52 c53
  have m0_27 := checkRange_add rfl rfl c54 c55
  have m0_28 := checkRange_add rfl rfl c56 c57
  have m0_29 := checkRange_add rfl rfl c58 c59
  have m0_30 := checkRange_add rfl rfl c60 c61
  have m0_31 := checkRange_add rfl rfl c62 c63
  have m0_32 := checkRange_add rfl rfl c64 c65
  have m0_33 := checkRange_add rfl rfl c66 c67
  have m1_0 := checkRange_add rfl rfl m0_0 m0_1
  have m1_1 := checkRange_add rfl rfl m0_2 m0_3
  have m1_2 := checkRange_add rfl rfl m0_4 m0_5
  have m1_3 := checkRange_add rfl rfl m0_6 m0_7
  have m1_4 := checkRange_add rfl rfl m0_8 m0_9
  have m1_5 := checkRange_add rfl rfl m0_10 m0_11
  have m1_6 := checkRange_add rfl rfl m0_12 m0_13
  have m1_7 := checkRange_add rfl rfl m0_14 m0_15
  have m1_8 := checkRange_add rfl rfl m0_16 m0_17
  have m1_9 := checkRange_add rfl rfl m0_18 m0_19
  have m1_10 := checkRange_add rfl rfl m0_20 m0_21
  have m1_11 := checkRange_add rfl rfl m0_22 m0_23
  have m1_12 := checkRange_add rfl rfl m0_24 m0_25
  have m1_13 := checkRange_add rfl rfl m0_26 m0_27
  have m1_14 := checkRange_add rfl rfl m0_28 m0_29
  have m1_15 := checkRange_add rfl rfl m0_30 m0_31
  have m1_16 := checkRange_add rfl rfl m0_32 m0_33
  have m2_0 := checkRange_add rfl rfl m1_0 m1_1
  have m2_1 := checkRange_add rfl rfl m1_2 m1_3
  have m2_2 := checkRange_add rfl rfl m1_4 m1_5
  have m2_3 := checkRange_add rfl rfl m1_6 m1_7
  have m2_4 := checkRange_add rfl rfl m1_8 m1_9
  have m2_5 := checkRange_add rfl rfl m1_10 m1_11
  have m2_6 := checkRange_add rfl rfl m1_12 m1_13
  have m2_7 := checkRange_add rfl rfl m1_14 m1_15
  have m2_8 := checkRange_add rfl rfl m1_16 c68
  have m3_0 := checkRange_add rfl rfl m2_0 m2_1
  have m3_1 := checkRange_add rfl rfl m2_2 m2_3
  have m3_2 := checkRange_add rfl rfl m2_4 m2_5
  have m3_3 := checkRange_add rfl rfl m2_6 m2_7
  have m4_0 := checkRange_add rfl rfl m3_0 m3_1
  have m4_1 := checkRange_add rfl rfl m3_2 m3_3
  have m5_0 := checkRange_add rfl rfl m4_0 m4_1
  have m6_0 := checkRange_add rfl rfl m5_0 m2_8
  intro idx hidx
  exact checkRange_mem m6_0 (Nat.zero_le _) hidx)

private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx [3] 10 rowsCount rowsTree idx = true :=
  all_rows_checked_wrap.down

private theorem init_row_0 : (rowsTree.get? 0).map Row.blocks = some [7,25,97,385] := by decide

private theorem solve : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_0 hdeg4
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  have hall3 : ∀ b ∈ L3, b.card = 3 := by
    intro b hb
    have hbL := (Finset.mem_filter.mp hb).1
    have hb3 := (Finset.mem_filter.mp hb).2
    have hb5 := hle5 b hbL
    have hne5 : b.card ≠ 5 := by
      intro h5
      have hpos : 0 < (L.filter fun x => x.card = 5).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, h5⟩⟩
      omega
    have hne4 : b.card ≠ 4 := by
      intro h4
      have hpos : 0 < (L.filter fun x => x.card = 4).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, h4⟩⟩
      omega
    omega
  obtain ⟨v, hv4⟩ := hdeg4
  let Bv := L.filter fun b => 3 ≤ b.card ∧ v ∈ b
  have hBv_disj : ∀ T1 ∈ Bv, ∀ T2 ∈ Bv, T1 ≠ T2 → Disjoint (T1.erase v) (T2.erase v) := by
    intro T1 h1 T2 h2 hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzv : z ≠ v := (Finset.mem_erase.mp hz1).1
    have hsub : ({v, z} : Finset (Fin 12)) ⊆ T1 ∩ T2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz1).2, (Finset.mem_erase.mp hz2).2⟩
    have := Finset.card_le_card hsub; rw [Finset.card_pair hzv.symm] at this
    have := hlin T1 (Finset.mem_filter.mp h1).1 T2 (Finset.mem_filter.mp h2).1 hne
    omega
  have hne_er : ∀ {X Y : Finset (Fin 12)}, X ∈ Bv → Y ∈ Bv → X ≠ Y → ∀ a ∈ X.erase v, ∀ b ∈ Y.erase v, a ≠ b :=
    fun hX hY hXY a ha b hb hab => Finset.disjoint_left.mp (hBv_disj _ hX _ hY hXY) ha (hab ▸ hb)
  obtain ⟨T1, T2, T3, T4, h12, h13, h14, h23, h24, h34, hBveq⟩ := card_eq_four hv4
  have hBveq' : Bv = {T1, T2, T3, T4} := hBveq
  have hT1Bv : T1 ∈ Bv := hBveq' ▸ by simp
  have hT2Bv : T2 ∈ Bv := hBveq' ▸ by simp
  have hT3Bv : T3 ∈ Bv := hBveq' ▸ by simp
  have hT4Bv : T4 ∈ Bv := hBveq' ▸ by simp
  have hT1L := (Finset.mem_filter.mp hT1Bv).1
  have hT2L := (Finset.mem_filter.mp hT2Bv).1
  have hT3L := (Finset.mem_filter.mp hT3Bv).1
  have hT4L := (Finset.mem_filter.mp hT4Bv).1
  have hT1L3 : T1 ∈ L3 := Finset.mem_filter.mpr ⟨hT1L, (Finset.mem_filter.mp hT1Bv).2.1⟩
  have hT2L3 : T2 ∈ L3 := Finset.mem_filter.mpr ⟨hT2L, (Finset.mem_filter.mp hT2Bv).2.1⟩
  have hT3L3 : T3 ∈ L3 := Finset.mem_filter.mpr ⟨hT3L, (Finset.mem_filter.mp hT3Bv).2.1⟩
  have hT4L3 : T4 ∈ L3 := Finset.mem_filter.mpr ⟨hT4L, (Finset.mem_filter.mp hT4Bv).2.1⟩
  have hT1c : T1.card = 3 := hall3 T1 hT1L3
  have hT2c : T2.card = 3 := hall3 T2 hT2L3
  have hT3c : T3.card = 3 := hall3 T3 hT3L3
  have hT4c : T4.card = 3 := hall3 T4 hT4L3
  have hvT1 : v ∈ T1 := (Finset.mem_filter.mp hT1Bv).2.2
  have hvT2 : v ∈ T2 := (Finset.mem_filter.mp hT2Bv).2.2
  have hvT3 : v ∈ T3 := (Finset.mem_filter.mp hT3Bv).2.2
  have hvT4 : v ∈ T4 := (Finset.mem_filter.mp hT4Bv).2.2
  obtain ⟨x1, y1, hxy1, hT1er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT1, hT1c])
  obtain ⟨x2, y2, hxy2, hT2er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT2, hT2c])
  obtain ⟨x3, y3, hxy3, hT3er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT3, hT3c])
  obtain ⟨x4, y4, hxy4, hT4er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT4, hT4c])
  have hT1eq : T1 = {v, x1, y1} := by rw [← Finset.insert_erase hvT1, hT1er]
  have hT2eq : T2 = {v, x2, y2} := by rw [← Finset.insert_erase hvT2, hT2er]
  have hT3eq : T3 = {v, x3, y3} := by rw [← Finset.insert_erase hvT3, hT3er]
  have hT4eq : T4 = {v, x4, y4} := by rw [← Finset.insert_erase hvT4, hT4er]
  have hx1_er : x1 ∈ T1.erase v := by rw [hT1er]; simp
  have hy1_er : y1 ∈ T1.erase v := by rw [hT1er]; simp
  have hx2_er : x2 ∈ T2.erase v := by rw [hT2er]; simp
  have hy2_er : y2 ∈ T2.erase v := by rw [hT2er]; simp
  have hx3_er : x3 ∈ T3.erase v := by rw [hT3er]; simp
  have hy3_er : y3 ∈ T3.erase v := by rw [hT3er]; simp
  have hx4_er : x4 ∈ T4.erase v := by rw [hT4er]; simp
  have hy4_er : y4 ∈ T4.erase v := by rw [hT4er]; simp
  have hnx1 : x1 ≠ v := (Finset.mem_erase.mp hx1_er).1
  have hny1 : y1 ≠ v := (Finset.mem_erase.mp hy1_er).1
  have hnx2 : x2 ≠ v := (Finset.mem_erase.mp hx2_er).1
  have hny2 : y2 ≠ v := (Finset.mem_erase.mp hy2_er).1
  have hnx3 : x3 ≠ v := (Finset.mem_erase.mp hx3_er).1
  have hny3 : y3 ≠ v := (Finset.mem_erase.mp hy3_er).1
  have hnx4 : x4 ≠ v := (Finset.mem_erase.mp hx4_er).1
  have hny4 : y4 ≠ v := (Finset.mem_erase.mp hy4_er).1
  have d12 := hne_er hT1Bv hT2Bv h12
  have d13 := hne_er hT1Bv hT3Bv h13
  have d14 := hne_er hT1Bv hT4Bv h14
  have d23 := hne_er hT2Bv hT3Bv h23
  have d24 := hne_er hT2Bv hT4Bv h24
  have d34 := hne_er hT3Bv hT4Bv h34
  have hnd : ([v, x1, y1, x2, y2, x3, y3, x4, y4] : List (Fin 12)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hnx1.symm, hny1.symm, hnx2.symm, hny2.symm, hnx3.symm, hny3.symm, hnx4.symm, hny4.symm⟩,
      ⟨hxy1, d12 _ hx1_er _ hx2_er, d12 _ hx1_er _ hy2_er, d13 _ hx1_er _ hx3_er, d13 _ hx1_er _ hy3_er, d14 _ hx1_er _ hx4_er, d14 _ hx1_er _ hy4_er⟩,
      ⟨d12 _ hy1_er _ hx2_er, d12 _ hy1_er _ hy2_er, d13 _ hy1_er _ hx3_er, d13 _ hy1_er _ hy3_er, d14 _ hy1_er _ hx4_er, d14 _ hy1_er _ hy4_er⟩,
      ⟨hxy2, d23 _ hx2_er _ hx3_er, d23 _ hx2_er _ hy3_er, d24 _ hx2_er _ hx4_er, d24 _ hx2_er _ hy4_er⟩,
      ⟨d23 _ hy2_er _ hx3_er, d23 _ hy2_er _ hy3_er, d24 _ hy2_er _ hx4_er, d24 _ hy2_er _ hy4_er⟩,
      ⟨hxy3, d34 _ hx3_er _ hx4_er, d34 _ hx3_er _ hy4_er⟩,
      ⟨d34 _ hy3_er _ hx4_er, d34 _ hy3_er _ hy4_er⟩,
      hxy4⟩
  have hxsW : ∀ x ∈ ([v, x1, y1, x2, y2, x3, y3, x4, y4] : List (Fin 12)), x ∈ W := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T2, hT2L3, hT2eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T2, hT2L3, hT2eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T3, hT3L3, hT3eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T3, hT3L3, hT3eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T4, hT4L3, hT4eq ▸ by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨T4, hT4L3, hT4eq ▸ by simp⟩
  obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 [v, x1, y1, x2, y2, x3, y3, x4, y4] hnd hxsW
  have hT1map : T1.map e.toEmbedding = decode12 7 := by
    rw [hT1eq]; exact map_triple_eq_decode12 e v x1 y1 0 1 2 7
      (he_idx 0 (by simp)) (he_idx 1 (by simp)) (he_idx 2 (by simp)) (by decide) (by decide)
  have hT2map : T2.map e.toEmbedding = decode12 25 := by
    rw [hT2eq]; exact map_triple_eq_decode12 e v x2 y2 0 3 4 25
      (he_idx 0 (by simp)) (he_idx 3 (by simp)) (he_idx 4 (by simp)) (by decide) (by decide)
  have hT3map : T3.map e.toEmbedding = decode12 97 := by
    rw [hT3eq]; exact map_triple_eq_decode12 e v x3 y3 0 5 6 97
      (he_idx 0 (by simp)) (he_idx 5 (by simp)) (he_idx 6 (by simp)) (by decide) (by decide)
  have hT4map : T4.map e.toEmbedding = decode12 385 := by
    rw [hT4eq]; exact map_triple_eq_decode12 e v x4 y4 0 7 8 385
      (he_idx 0 (by simp)) (he_idx 7 (by simp)) (he_idx 8 (by simp)) (by decide) (by decide)
  refine close_of_seed all_rows_checked L hsize hlin hcov hle5 hLcard hm4 hw10 e he_dom
    (by decide : 0 < rowsCount) init_row_0 ?_ ?_ ?_ (Or.inl (by decide))
  · intro X hX
    simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rw [← hT1map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT1L, by rw [Finset.card_map, hT1c]⟩
    · rw [← hT2map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT2L, by rw [Finset.card_map, hT2c]⟩
    · rw [← hT3map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT3L, by rw [Finset.card_map, hT3c]⟩
    · rw [← hT4map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT4L, by rw [Finset.card_map, hT4c]⟩
  · intro X hX U hU
    obtain ⟨hXJ, _⟩ := Finset.mem_sdiff.mp hX
    obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
    obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
    have hA3 : A.card = 3 := hall3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩)
    simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · rw [Finset.card_map, hA3, ← hT1map, Finset.card_map, hT1c]
    · rw [Finset.card_map, hA3, ← hT2map, Finset.card_map, hT2c]
    · rw [Finset.card_map, hA3, ← hT3map, Finset.card_map, hT3c]
    · rw [Finset.card_map, hA3, ← hT4map, Finset.card_map, hT4c]
  · intro X hX
    obtain ⟨hXJ, _⟩ := Finset.mem_sdiff.mp hX
    obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
    obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
    have hA3 : A.card = 3 := hall3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩)
    rw [Finset.card_map, hA3]; simp

end E19Leaf_H3_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := E19Leaf_H3_H4_R1_H1.solve
