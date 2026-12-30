import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1

namespace E19Leaf_H2_H4_R1_H2

open Finset E19H21Shared_H2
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



private def rowsCount : Nat := 589

private def subTree_0 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7],0,[0x19876543210,0x19876453210,0x19874653210,0x19847653210,0x19487653210,0x14987653210,0x19876435210,0x19874635210,0x19847635210,0x19487635210,0x14987635210,0x19874365210,0x19847365210,0x19487365210,0x14987365210,0x19843765210,0x19483765210,0x14983765210,0x19438765210,0x14938765210,0x14398765210,0x19876543201,0x19876453201,0x19874653201,0x19847653201,0x19487653201,0x14987653201,0x19876435201,0x19874635201,0x19847635201,0x19487635201,0x14987635201,0x19874365201,0x19847365201,0x19487365201,0x14987365201,0x19843765201,0x19483765201,0x14983765201,0x19438765201,0x14938765201,0x14398765201,0x19876543021,0x19876453021,0x19874653021,0x19847653021,0x19487653021,0x14987653021,0x19876435021,0x19874635021,0x19847635021,0x19487635021,0x14987635021,0x19874365021,0x19847365021,0x19487365021,0x14987365021,0x19843765021,0x19483765021,0x14983765021,0x19438765021,0x14938765021,0x14398765021,0x29876543210,0x29875643210,0x29857643210,0x29587643210,0x25987643210,0x29875463210,0x29857463210,0x29587463210,0x25987463210,0x29854763210,0x29584763210,0x25984763210,0x29548763210,0x25948763210,0x25498763210,0x29875436210,0x29857436210,0x29587436210,0x25987436210,0x29854736210,0x29584736210,0x25984736210,0x29548736210,0x25948736210,0x25498736210,0x29854376210,0x29584376210,0x25984376210,0x29548376210,0x25948376210,0x25498376210,0x29543876210,0x25943876210,0x25493876210,0x25439876210]⟩) (.leaf ⟨[11,21,70,97,146,168,268,560,832],0x1b425a38247a96357693754684258765476534021011302,[]⟩)) (.leaf ⟨[7,26,44,81,161,324,642],0x104329a382ab7597b69827548ba625b564367543765431001102,[0x1cd9854761320,0x1d07984650312,0x1d09748560132,0x1de9876542103,0x1ce9786215340,0x1ce7968125430,0x1ca9845716230,0x1dc9875624301,0x1ca8954176320,0x1dc8957264031]⟩)) (.node (.leaf ⟨[7,25,98,168,336,388],0,[0xff9287164530,0x1109875163420,0xff9821746530,0x1109781536420,0x1109518763240,0x1109157836240,0xff9286471503,0x1109876351402,0xff9824617503,0x1109783615402,0x1109516387204,0x1109153678204,0xff9642871053,0x1109638751042,0xff9468217053,0x1109367815042,0x1109635187024,0x1109361578024,0x1109561320874,0x1109135620784,0x1109653102874,0x1109316502784,0x1109132056748,0x1109310265748]⟩) (.leaf ⟨[14,19,52,98,133,265,584,896],0x2bb2133a7851867a574608954298415673547654001322310,[0x20f9864715023,0x21b9685713402]⟩))) (.node (.node (.node (.leaf ⟨[13,22,35,74,145,224],0,[0x999876354210,0x998976354210,0xaa9873654201,0xaa8973654201,0xaa9837645210,0xaa8937645210,0xb29876543210,0x879876432510,0xb59876532410,0xb58976532410,0xa59875362401,0xa58975362401,0xbb9837652410,0xbb8937652410,0xc29876542301,0xa59857326410,0xa58957326410,0xbb9873625401,0xbb8973625401,0xc29867524310,0xc69876254310,0xc79862473501,0xc79826437510]⟩) (.leaf ⟨[19,37,74,134,168,265,336,560,580],0xb2259ab381a649758425376986547654337654013101220,[0x2499587423610]⟩)) (.leaf ⟨[19,37,42,70,73,148,392,784],0x32b3a49218769b64508a53197648065674517652310243210,[0x1e99861075432,0x1eb9681274530,0x1ec8973265410,0x1f68957364102,0x1f68953764120]⟩)) (.node (.leaf ⟨[13,26,49,67,164,262,704],0xb2a401a298435386701987619576243865467450763540211230,[0x13a9875261430,0x15b9687450231,0x17a6978250341,0x1389584761302,0x16e9548760123,0x1768597642301,0x1639684725301,0x1979748615032,0x19a8597634210,0x1a09584276130,0x1a59687354120]⟩) (.leaf ⟨[11,21,38,88,193,296,642,772],0x4bb22191a8439687685371a53693564876547625410032201,[0x22b9857314620,0x2014789025136,0x22c8637912450,0x2293786192405]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,26,44,81,161],0,[0x3a9874265301,0x3e9678154302,0x3e6978154302,0x409842736510,0x479785624301,0x477985624301,0x589758364210,0x587958364210,0x5f9876543210,0x3a9847625031,0x3e9687514032,0x3e6987514032,0x409824376150,0x589785634120,0x587985634120,0x479758264031,0x477958264031,0x5f9867453120,0x699876541320,0x6a9876541320,0x6a8976541320,0x6a9867451230,0x6a8967451230,0x6b9876541320,0x559876215430,0x558976215430,0x5a9867514320,0x5a8967514320,0x619876514320,0x5a9876154230,0x5a8976154230,0x619867154230,0x6c9876435210,0x6c8976435210,0x6d9876534210,0x6d9867354120]⟩) (.leaf ⟨[13,22,67,104,145,162,280,548,832],0x3b4221985a7b36a94658564983546759376254011032120,[]⟩)) (.leaf ⟨[7,25,97,138,292,592,896],0x122b416a47b940a576383905676853249876154376583012210,[0x1688795236410,0x1b89387614502,0x1b83895067412,0x1db9381576402,0x1688973652140,0x1b83986750142,0x1db9837615042,0x1b89831476052,0x1db3985140762,0x1b88390541672,0x1b88934105762]⟩)) (.node (.leaf ⟨[13,26,35,81,100,134,776],0xb022a10a93197863857a73654946525874185634765041202103,[0x1569867435210,0x15a9786215430,0x15a7986215430,0x1629876534210,0x1628976534210,0x15d9875364012,0x15d8975364012,0x1639873564120,0x1638973564120]⟩) (.leaf ⟨[25,42,52,67,133,200,262,784],0x12ab2148ba949385615976857238654673547653401302201,[0x2169682174305,0x2208974360521,0x1ff9628175034,0x22b8947361250]⟩))) (.node (.node (.leaf ⟨[7,28,73,146,289,546],0x201142a0b995a328947ba986553876238765416750476534301102,[0xa98794265031,0xa97849256013,0xd59865743021,0xc89583764120,0xd85983764021,0xd89538746012,0xc85938746102,0xfa4398576021,0xf38957361402,0x10c9658741320,0x1136958741302,0x10d6498571320,0xf39875316420,0x1139685714320,0x10c6985714302,0x10d4689517302,0xf89843276510,0x1149765843210,0x1147956834201,0x1155496287310,0x1154569278301]⟩) (.leaf ⟨[13,35,70,81,138,148,296,560],0x13b4012a98b97a0a3659276841585634075647625402133210,[0x2079843765012,0x2088943756021,0x20d9876543120,0x20f9867543102]⟩)) (.node (.leaf ⟨[14,19,37,73,176,448,770],0x230b14baa41935878a9626984205087356476354176582013201,[0x1389873625140,0x1679478516032,0x1685879426031,0x19f5693784021,0x1b97938456021,0x1749486710532,0x1765897630421,0x1999487260531,0x19a5897261430,0x1bd5936870412,0x1c05892714630,0x1c37982165430]⟩) (.leaf ⟨[19,28,37,42,193,322,644,776],0x2b1ab94a34519807925376468258560761543765403213210,[0x1ef9874016532,0x1ef8947106352,0x1ef8497103625,0x1ef4879013265,0x22e2871906543,0x2369648705321,0x2366984075231,0x22e8217096453]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,25,98,388],0,[0x1f9645387210,0x1f9465387210,0x234985276310,0x1f9643587210,0x1f9463587210,0x234982576310,0x234529876130,0x234259876130,0x1f9648753201,0x1f9468753201,0x234987652301,0x1f9648735201,0x1f9468735201,0x234987625301,0x234527698103,0x234257698103,0x1f9876453021,0x1f9874653021,0x234769852031,0x1f9876435021,0x1f9874635021,0x234769825031,0x234765298013,0x234762598013,0x309857463210,0x309587463210,0x317986352410,0x309854763210,0x309584763210,0x317983652410,0x317639852140,0x317369852140,0x309857436210,0x309587436210,0x317986325410,0x309854736210,0x309584736210,0x317983625410,0x317639825140,0x317369825140,0x317635298104,0x317365298104,0x317632598104,0x317362598104]⟩) (.leaf ⟨[25,38,69,74,131,148,296,560,832],0x2b32b178a369a5419755864854636715476542031232100,[]⟩)) (.leaf ⟨[21,38,73,138,352,400,515],0x1043295389ab7a96287a656857422b74653b5643765432100110,[0x1c99286751043,0x1934987653210,0x1cf9821765043,0x19a4893576120,0x19a4839756102,0x1bc4378659021,0x1cf9876210543,0x19a4857931620,0x19a4875391602,0x1bc4365780921,0x1e14987326510,0x1bc4982716530,0x1bc4928176503,0x1e14932875610]⟩)) (.node (.leaf ⟨[21,26,38,41,67,196,392],0,[0x1239874326510,0x1299867105432,0x12d9687124530,0x12f8976435210,0x1339784625301,0x1358974635201,0x13b8957634201,0x13e9876543210,0x1339784265310,0x1358974365210,0x13b8957364210,0x13e9876453201,0x1409874653210]⟩) (.leaf ⟨[19,37,42,70,137,208,268,784],0x201a3b0a66a959437503961784558724856147654220133210,[0x1ed9685073124,0x1fa9875264301,0x1ed9658071342,0x1fa9857263410]⟩))) (.node (.node (.leaf ⟨[14,19,37,73,176,448],0,[0x8d9873265410,0xad9678145302,0xb08967245310,0xc48972653410,0xdd8927436510,0xe09876543210,0x8d9873625140,0xad9678415032,0xb08967425130,0xc48972563140,0xdd8927346150,0xe09876453120,0xbe9786521430,0xc08976521430,0xbe9786251340,0xc08976251340,0xe18927651430,0xe39874651320,0xe88972315640,0xea9867215430,0xe88972135460,0xea9867125340]⟩) (.leaf ⟨[21,26,38,73,168,196,259,784],0x2112ab98ba849537689354537638654674517654203210021,[0x1ff9784562310,0x2029875461023]⟩)) (.node (.leaf ⟨[11,22,56,69,161,322,644],0x12b143b2a8946a8055938709357617563426754876540312210,[0x1669842671530,0x1885973862140,0x1af9845672310,0x1b79874653201,0x1709853716240,0x1725974816032,0x1b09846725310,0x1b89874635102,0x1aa6953287140,0x1b99876354210]⟩) (.leaf ⟨[14,35,52,73,145,324,386,536],0x122393a869b79745624875846535b74b56437654301021102,[0x1fd9823067541,0x23e7894150362,0x2207849015632,0x23a8697253104,0x2408964730521]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,56,73,146,292],0,[0x589278416350,0x5d6978513420,0x589728146530,0x5d6798153240,0x669438657210,0x767938624510,0x767398264150,0x589287461305,0x5d6987531402,0x589782164503,0x5d6789135204,0x669483675201,0x767983642501,0x767389246105,0x589827641035,0x5d6897351042,0x589872614053,0x5d6879315024,0x669843765021,0x767893462051,0x767839426015,0x669438210657,0x767938510624,0x767398150264,0x669483201675,0x767983501642,0x767389105246,0x669843021765,0x767893051462,0x767839015426,0x809864753210,0x818965732410,0x818695372140,0x818659327104]⟩) (.leaf ⟨[7,25,97,138,196,274,292,552,592],0x2b4371286ba89153476a915683547652487654102003321,[0x2489876543210]⟩)) (.leaf ⟨[21,26,35,70,73,140,304,672],0x312513b940a983a46754612087548563967058769202142130,[0x1eb9864751230,0x1ec9785643210]⟩)) (.node (.leaf ⟨[13,19,42,84,161,262,704],0x12aa033919284596754876083547626845307645761540221130,[0x1349857620431,0x1319587621304,0x14b6987510432,0x1619584761023,0x1619648570321,0x1688597643201,0x15b9678325401,0x17b7968215430,0x16f9548716230,0x1798597624013,0x1829684375102,0x1849678354201]⟩) (.leaf ⟨[14,35,73,145,164,276,322,536],0x1bb203a485187a37602965985148564672547654333120210,[0x2287983462501,0x2359287354016,0x2317954821630,0x2297439812056]⟩))) (.node (.node (.leaf ⟨[11,22,37,88,224,769],0x4013a1238298758b66075b49b54628540763b76145376543201120,[0xb38697254301,0xb36897254301,0xdf8692743501,0xdf6892743501,0x1089867543201,0x1088967543201,0xc29857641032,0xaf8597641032,0xaf5897641032,0x1069782645031,0x1067982645031,0x10a9867345021,0x10a8967345021,0xd08697250431,0xd06897250431,0x1149875630421,0x1148975630421,0x1058697105342,0x1056897105342,0x11d9875603421,0x11d8975603421]⟩) (.leaf ⟨[13,22,42,81,161,194,280,548],0x201102a3893a98497594750586418562467457654333012210,[0x21c9876532410,0x21c8967354210]⟩)) (.node (.leaf ⟨[25,42,52,67,133,262,448],0,[0x1a99874653210,0x1d19847653210,0x1d19487563201,0x1d19874635120,0x1a99847635120,0x1d19478536021,0x1d19784365102,0x1d19748356012,0x1a99487365102]⟩) (.leaf ⟨[14,19,37,73,98,148,280,704,800],0x423a518286937a985014765856416735276504102343210,[]⟩))))))

private def subTree_1 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25],0,[0x39876543210,0x39867543210,0x39687543210,0x36987543210,0x39865743210,0x39685743210,0x36985743210,0x39658743210,0x36958743210,0x36598743210,0x49876542310,0x49875642310,0x49857642310,0x49587642310,0x45987642310,0x49876524310,0x49875624310,0x49857624310,0x49587624310,0x45987624310,0x59876543210,0x59867543210,0x59687543210,0x56987543210,0x59865743210,0x59685743210,0x56985743210,0x59658743210,0x56958743210,0x56598743210,0x49876542130,0x49875642130,0x49857642130,0x49587642130,0x45987642130,0x49876524130,0x49875624130,0x49857624130,0x49587624130,0x45987624130,0x59876543120,0x59867543120,0x59687543120,0x56987543120,0x59865743120,0x59685743120,0x56985743120,0x59658743120,0x56958743120,0x56598743120,0x59876521430,0x59867521430,0x59687521430,0x56987521430,0x59865721430,0x59685721430,0x56985721430,0x59658721430,0x56958721430,0x56598721430,0x59876512430,0x59867512430,0x59687512430,0x56987512430,0x59865712430,0x59685712430,0x56985712430,0x59658712430,0x56958712430,0x56598712430,0x69876543210,0x69786543210,0x67986543210,0x69768543210,0x67968543210,0x67698543210,0x69765843210,0x67965843210,0x67695843210,0x67659843210]⟩) (.leaf ⟨[11,21,70,104,146,161,280,548,832],0xba122189a96938847156845567437526437654310032021,[]⟩)) (.leaf ⟨[11,21,44,82,162,324,385],0,[0x1449847620531,0x1449486702351,0x1889876543210,0x14c9724680513,0x1d09784653021,0x18b9748563210,0x1ca9478653120,0x14c9276408153,0x1d09876435201,0x1ca9746835210,0x18b9475836120,0x1d79874365102,0x1d89468375120,0x1d89643857210]⟩)) (.node (.leaf ⟨[19,37,74,140,352,656],0x45132328298784b6987526ba9547a9643b674532a765432100110,[0x1049476581230,0x1044967851320,0x1008921763540,0x1083971845620,0x1089317485260,0x1212187349560,0x1049475682103,0x1044968753102,0x1008927165304,0x1083978146502,0x1089314782506,0x1212183745906,0x1009872615034,0x1089387416052,0x1083941872056,0x1212147386095,0x1009876210543,0x1089384710625,0x1083948170265,0x1212143780659]⟩) (.leaf ⟨[25,37,42,67,148,200,262,784],0x142b51934287ba3461a965935638754876a47625401023201,[0x1ed9683174502,0x1fa8974361520,0x2169638075124,0x2209857261340]⟩))) (.node (.node (.node (.leaf ⟨[14,21,35,73,146,352],0,[0x8d9857346012,0x9a7986354120,0xa19863754021,0xab7983654120,0xad9857634201,0xae8957634201,0xb39785463210,0x889876431520,0xb59685721430,0xb68976532410,0x9f9857360412,0xa77895361420,0xbe9857642301,0xbf8957642301,0xc39785462310,0xa98976325410,0xbc8973625410,0xc49786524310,0xc88967245310,0xc99872653410,0xca9876543210]⟩) (.leaf ⟨[7,41,81,138,164,274,324,560,584],0x3aa94215614858364279516637547625487654012003321,[0x24b9438765102]⟩)) (.leaf ⟨[11,21,44,50,193,322,388,536],0x105592a43ba990147628750736153684827654763540123210,[0x1f57895201634,0x1f57859210364,0x1f27589210346]⟩)) (.node (.leaf ⟨[11,28,50,69,161,262,704],0x1b2201ab93a45968705873683761549845067542763540321120,[0x1599875260341,0x13f9587461302,0x17b6978250431,0x13c9584761032,0x14f9548760231,0x1538597642013,0x1659684725013,0x1829748615203,0x1848597624103,0x1a19584276310,0x1a39687354201]⟩) (.leaf ⟨[11,21,38,88,168,321,642,772],0x12214b8ba90a3765398760856498543675147652403312210,[0x21b8497305261,0x21b4879035216,0x2238257903461,0x2232875093416]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,22,37,88,385],0,[0x469876354201,0x419748265301,0x419478265301,0x486987354201,0x4e9864732501,0x4e9684732501,0x4f7985632401,0x597839654201,0x597389654201,0x3b9748651032,0x3b9478651032,0x3f5987641032,0x5a9865734021,0x5a9685734021,0x617985634021,0x5b8739654120,0x5b8379654120,0x479758261430,0x479578261430,0x5f6987450321,0x609857641320,0x609587641320,0x6a9758316240,0x6a9578316240,0x6b7986504321,0x6e9856713420,0x6e9586713420,0x6f9876453210,0x6f9786453210,0x707986543210,0x719768453210,0x719678453210,0x729865732410,0x729685732410]⟩) (.leaf ⟨[14,19,37,137,196,304,322,536,608],0x2a329b18719586a54694652675438365476154300123021,[0x2442579601843]⟩)) (.leaf ⟨[7,41,81,138,276,704,800],0x231a52b6933178a5b469846518b76453b765243765430120021,[0x1769687315420,0x1b73865907412,0x18d6952384710,0x1da8361957402,0x1769863751240,0x1b73689570142,0x18d6593248170,0x1da8639175042,0x1de3675410892,0x1dc6371450892,0x1dc6734105982]⟩)) (.node (.leaf ⟨[21,26,35,73,100,134,392],0,[0x1299857216304,0x1449786325410,0x1458976435210,0x1559864705231,0x1589782615430,0x15a8974635210,0x15e8957634201,0x1629876543210,0x1608957364102,0x1639876453210,0x1648953674210,0x1659874653210]⟩) (.leaf ⟨[25,42,52,67,134,200,261,784],0x2100bb127a9465a94609751658238754836547654331302210,[0x1fe9683174520,0x2018974361502,0x2179638174025,0x21b8947261305]⟩))) (.node (.node (.leaf ⟨[13,22,56,67,161,770],0x412319082ba98309675584b7085b6412b756436754376543012210,[0xa29874265031,0xbc9678154032,0xbc6978154032,0xc29843765021,0xc38693745012,0xc36893745012,0xf59738654021,0xf57938654021,0xc79853761420,0x1029784650321,0x1027984650321,0xdd9768540321,0xdd7968540321,0x1119853716420,0xdc8694705312,0xdc6894705312,0x1139768504321,0x1137968504321,0x10d9783164520,0x10d7983164520,0x1159873654210,0x1158973654210]⟩) (.leaf ⟨[11,37,50,76,81,134,392,784],0x3122b5a9b0874a963058169834505764674517654201332210,[0x2059863275041,0x2089781265340,0x2098974265130,0x20b8957364102,0x20e9854763021]⟩)) (.node (.leaf ⟨[26,41,81,100,131,262,644],0x2045b34a919287b1963a08425937064386587654765141200321,[0x13b8932761540,0x1829681750432,0x1857981650432,0x1789538761402,0x1bd9568741302,0x13b8937216540,0x1829687105432,0x1857986105432,0x1789537816402,0x1bd9567814302,0x19d9537086412,0x1c48547396201,0x19d9530768412,0x1c48543769201]⟩) (.leaf ⟨[19,28,37,42,193,322,648,772],0x4b1a234b87a15086592873492658560761543765430213210,[0x1f09874016532,0x1f48947103652,0x1f48497106325,0x1f04789013265,0x2302871906543,0x2419648705321,0x2386984075231,0x23f9648075231]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[19,37,74,140],0,[0x1c9486751320,0x1c4986751320,0x209821763540,0x249682753410,0x246982753410,0x249628573140,0x246928573140,0x289876543210,0x1c9487653102,0x1c4987653102,0x209827165304,0x249687254301,0x246987254301,0x249625871304,0x246925871304,0x289875642301,0x209872615034,0x249678524031,0x246978524031,0x249652781034,0x246952781034,0x289857462031,0x209876210543,0x249675820413,0x246975820413,0x249657280143,0x246957280143,0x289854760213,0x2a9874306521,0x2a9847036251,0x2d9687215430,0x2d6987215430,0x2a9840732615,0x2d9682714503,0x2d6982714503,0x309857624310,0x308957624310,0x319876543210,0x2a9804372165,0x309875264130,0x308975264130,0x2d9628174053,0x2d6928174053,0x319867453120,0x2d9621870435,0x2d6921870435,0x319864751302,0x319846571032]⟩) (.leaf ⟨[14,19,37,73,176,194,276,552,832],0x2b12a138ba6375597495462764513856487654013203210,[]⟩)) (.leaf ⟨[13,22,42,81,161,194,772],0x1a21a9389823458b654b761b2764538b5436745765430120021,[0x1569846710532,0x1509875610432,0x1508975610432,0x1ce9872650413,0x1ce8972650413,0x1969826570413,0x1968926570413,0x1ce9876205431,0x1ce8976205431,0x1969825607431,0x1968925607431,0x1979853276410,0x1978953276410]⟩)) (.node (.leaf ⟨[21,26,38,41,67,196,776],0x31b2a02a9b953674180a82476594624637570653817650143210,[0x1249874326510,0x12a9867215430,0x12e8697124530,0x12e6897124530,0x1349784625301,0x1347984625301,0x13c9876524301,0x13c8976524301,0x1349784265310,0x1347984265310,0x13c9876254310,0x13c8976254310]⟩) (.leaf ⟨[19,38,41,69,140,208,266,784],0xa4001693852979384503868416525764765241765423103210,[0x1f79685074321,0x1f99875264130,0x1ee9658170324,0x1fb9857462031]⟩))) (.node (.node (.leaf ⟨[14,19,37,73,176,832],0x23b41b092a4363857972868a697050917654187652476534011203,[0x8e9873265410,0xaf9687254301,0xaf6987254301,0xc29862753401,0xde9867543210,0xde8967543210,0x8e9873625140,0xaf9687524031,0xaf6987524031,0xc29862573041,0xde9867453120,0xde8967453120,0xbf9786521430,0xbf7986521430,0xbf9786251340,0xbf7986251340,0xe29867541320,0xe28967541320]⟩) (.leaf ⟨[14,19,41,69,162,336,388,536],0x42ba313959762187495768465238654675437615402100321,[0x2007985341620,0x2037689432510,0x2049865743210]⟩)) (.node (.leaf ⟨[13,19,42,112,193,262,644],0x50220aba4a198697139836513876548465276504376541320210,[0x15c9847621530,0x13c9587630412,0x1746987520431,0x1899583670421,0x1a98972651430,0x17b9548670321,0x1805469782103,0x1ac9547826310,0x1b86579834201,0x1b29648275301,0x1ba8697354201,0x1bb9753864120]⟩) (.leaf ⟨[21,41,74,100,131,262,400,536],0x12b194b8a47629a4712956835638654673547654303200121,[0x23f9728654310,0x2409687245130,0x2409845762301,0x22f9482765103]⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,37,74,140,784],0x145332982981a41ba76986526ba7547a5643b674532a76943201001,[0x599486751320,0x594986751320,0x6d9821764530,0x688492735610,0x684892735610,0x748319746250,0x743819746250,0x599487653102,0x594987653102,0x6d9827165403,0x688497236501,0x684897236501,0x748317942605,0x743817942605,0x5f9872615034,0x769571863024,0x765971863024,0x5f9876210543,0x769578160342,0x765978160342,0x679874306521,0x709837106452,0x709831704625,0x7b9804372165,0x819783246510,0x817983246510,0x7e9528174063,0x7e5928174063,0x7e9521870436,0x7e5921870436]⟩) (.leaf ⟨[19,37,74,134,176,265,352,536,580],0x123a42198497b376825a465956418765476543031003221,[0x2496814379025]⟩)) (.leaf ⟨[21,26,38,41,67,140,336,896],0x3122bb4a9375a9730954620185648765806457653101224130,[0x1e99876452310,0x1ea9876543210]⟩)) (.node (.leaf ⟨[11,28,49,98,133,262,584],0x12b52440193a87b9872a57362836a59865467354765140031012,[0x1739865712340,0x1879785612403,0x1629658724031,0x1747958621340,0x1888697520413,0x1899768354210,0x18a8976251430,0x18b8796251403,0x18c9784653102,0x18d9876543021]⟩) (.leaf ⟨[37,42,67,84,137,274,388,536],0x14a23412539789a5674756368413985867542765400132021,[0x1ed9832076451,0x2079380167425,0x21d7981054623,0x2137938162540,0x2317298154603,0x2358930756241,0x2047390816425]⟩))) (.node (.node (.leaf ⟨[11,21,38,193,296,592],0x124438a0193a709ab69827582b6546b70543b765413765a3012210,[0xae8935726410,0xcf9587624301,0xe89582674301,0xe99638574201,0x1075924867310,0xea7598463201,0xa78973652041,0xae9847562031,0xc34897651032,0xd39482576031,0x1079638475021,0xfe6925847130,0x1157698435021,0xc38936712450,0x1155924861730,0xdc8946217350,0xe49528716340,0x11e7936158240,0x11f8964725130]⟩) (.leaf ⟨[22,25,35,69,164,200,266,784],0x410912a38a2950387639645587485642674517650423013210,[0x2169785463210,0x2189875463120]⟩)) (.node (.leaf ⟨[25,42,52,67,133,262,704],0x12319a3728a49856794b2568746155b743b5643765430021120,[0x1899584672301,0x1ce9548761320,0x1d29687453201,0x1ce9584716230,0x1899548627031,0x1d29678435021,0x19b9584176203,0x19b9548167023,0x1ae9687354102]⟩) (.leaf ⟨[19,38,41,69,74,148,280,416,704],0xa41092841275096638543576986502736576541031243210,[]⟩))))))

private def subTree_2 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,56],0,[0x59872651430,0x59827651430,0x59287651430,0x52987651430,0x59872615430,0x59827615430,0x59287615430,0x52987615430,0x59872165430,0x59827165430,0x59287165430,0x52987165430,0x69843765210,0x69483765210,0x64983765210,0x69438765210,0x64938765210,0x64398765210,0x59872651403,0x59827651403,0x59287651403,0x52987651403,0x59872615403,0x59827615403,0x59287615403,0x52987615403,0x59872165403,0x59827165403,0x59287165403,0x52987165403,0x69843765201,0x69483765201,0x64983765201,0x69438765201,0x64938765201,0x64398765201,0x59872651043,0x59827651043,0x59287651043,0x52987651043,0x59872615043,0x59827615043,0x59287615043,0x52987615043,0x59872165043,0x59827165043,0x59287165043,0x52987165043,0x69843765021,0x69483765021,0x64983765021,0x69438765021,0x64938765021,0x64398765021,0x69843210765,0x69483210765,0x64983210765,0x69438210765,0x64938210765,0x64398210765,0x69843201765,0x69483201765,0x64983201765,0x69438201765,0x64938201765,0x64398201765,0x69843021765,0x69483021765,0x64983021765,0x69438021765,0x64938021765,0x64398021765,0x79876543210,0x78976543210,0x78796543210,0x78769543210]⟩) (.leaf ⟨[21,42,70,73,146,161,268,560,832],0x12214b989a3a945587486451657a2735637654033122100,[]⟩)) (.leaf ⟨[11,22,44,97,145,322,644],0x2033129a81983487b554b7618b462536754b5643765431002021,[0x1459874610532,0x14e9587610423,0x1625968701243,0x14d9842670531,0x18a7984560231,0x1cf9638750421,0x1dc9786450213,0x1ce9687105432,0x1a06978105342,0x1bf7954806231,0x1c06749805312,0x1d89847165320,0x1e29785264310]⟩)) (.node (.leaf ⟨[7,25,42,52,76,82,97],0,[0x1229876543210]⟩) (.leaf ⟨[38,41,67,88,133,146,268,784],0x210b10b275a946958643a92837568415376547650432130210,[0x1e99834176520,0x2089681072453,0x2128973264510,0x1ee9628075143,0x1fb8937265410,0x2179710865432,0x2198923765410]⟩))) (.node (.node (.node (.leaf ⟨[13,22,35,74,145,800],0x41b21b2390a2388967a04865638754298764517654037654011230,[0x8e9875364012,0x8e9857346021,0xa39865743021,0xaf9784653102,0xaf7984653102,0xaf9748635120,0xaf7948635120,0x899876432510,0xb79687531420,0xb76987531420,0xa09847361520,0xc09758642310,0xc07958642310,0xa09874316502,0xc09785624301,0xc07985624301,0xc69876254310,0xcb9865743210,0xcb8965743210]⟩) (.leaf ⟨[19,37,74,134,176,265,336,552,580],0x45a2721841a639659425376681548765476354013003221,[0x24c4916378025]⟩)) (.leaf ⟨[14,21,41,50,131,324,584,896],0x23ba914ba96051879673208346548653712560746501234210,[0x1f69865714302,0x1f68965173402]⟩)) (.node (.leaf ⟨[14,25,35,69,146,224,772],0x1022b45a9ba73934850871689641523865467354765081022130,[0x14e9876351420,0x14e8976351420,0x1719873651420,0x1718973651420,0x17c9837651402,0x17c8937651402,0x16e9867325401,0x16e8967325401,0x19b9873625410,0x19b8973625410]⟩) (.leaf ⟨[21,26,38,73,161,322,644,776],0x1542a428a81009846952674383657615460753765403312210,[0x2099872106543,0x2189487205613,0x1f34978205163,0x2189842706531,0x1f34792801536,0x22a7219805364,0x22d4781096523]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,41,81,138,276],0,[0x3b9786325410,0x456795824310,0x419873264510,0x479478265301,0x497968352410,0x579582746310,0x596982753410,0x607496835210,0x3b9873652140,0x456978542130,0x419782346150,0x579857264130,0x596897235140,0x479742856031,0x497693825140,0x607948653120,0x567986521430,0x5a9482731560,0x5c8973651420,0x629578641230,0x5a9847213650,0x5c8796315240,0x629756814320,0x6c9854271630,0x6c9582417360,0x739876453210,0x6f9658371420,0x718957361420,0x749687524130,0x6f9563817240,0x749865742310,0x718593716240,0x759658743210]⟩) (.leaf ⟨[13,22,35,145,196,266,352,552,592],0x2b31b2a1073a694086594562476538076576541410323210,[0x2459768534120]⟩)) (.leaf ⟨[7,25,42,52,76,82,97,896],0x52413b9a09234a198076828635768571718643274506543210,[]⟩)) (.node (.leaf ⟨[21,26,35,73,100,134,776],0x421b210a95a93809487a73654293653875485640765140212310,[0x12b9867315402,0x1459786215430,0x1457986215430,0x1569862715430,0x1599782615430,0x1597982615430,0x15f9876524301,0x15f8976524301,0x1619876354210,0x1618976354210,0x1659873564120,0x1658973564120]⟩) (.leaf ⟨[21,35,73,100,134,266,400,536],0x2013b2ba91087459760a562985467451836547654331023210,[0x2219847356012,0x2299587462301,0x22c9862745130,0x22d7694821530]⟩))) (.node (.node (.leaf ⟨[13,52,67,138,273,546],0x3210a31098a947352b7695b60b8715438b64526754376543022110,[0xfd9853764021,0xc99483756120,0x1054983576021,0xdd9548763021,0x1135948673012,0xe16498537021,0xac9784621530,0xce5789610432,0xba8974160523,0xf29578260431,0xc49483761520,0xc54983670512,0xf74389760521,0x10b9843715620,0x10c4893517620,0x1163958417602,0xe58943175602,0x1138493157620,0x1169468137520,0x1129543872610,0xea5943782601,0x1144392658710,0x1178649752310]⟩) (.leaf ⟨[21,26,35,73,100,134,392,784],0x31134282a987a907698543856454762674507654120313210,[0x20d8957364201,0x2109854763210]⟩)) (.node (.leaf ⟨[14,21,41,112,131,322,896],0x420a35a9ba312978613870986245387065487654765411200321,[0x13e9847265031,0x1819487365021,0x1867986254130,0x1719843765012,0x1b48973654012,0x13e9847620531,0x1819487630521,0x1867986521430,0x1719843670512,0x1b48973560412]⟩) (.leaf ⟨[19,28,37,74,162,321,644,776],0xb421a291a8453786952763469513865876547653431002201,[0x1f89874306521,0x2009487205631,0x20d3879105246,0x2009842706513,0x20d3781902564,0x23f7539802164,0x2344781096532]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,98,388],0,[0x229827165430,0x229287165430,0x265987264310,0x229821765430,0x229281765430,0x265982764310,0x265729846130,0x265279846130,0x1d3987654102,0x219638715402,0x219368715402,0x255987624301,0x285729864301,0x285279864301,0x219876351042,0x219873651042,0x255769842031,0x285987246031,0x285982746031,0x2b9876420531,0x2b9874620531,0x2b9648702351,0x2b9468702351,0x2e5987621430,0x2d9846270513,0x2d9486270513,0x2f6985371402,0x2d9842670513,0x2d9482670513,0x2f6983571402,0x316739851240,0x316379851240,0x2d9628407153,0x2d9268407153,0x316987315420,0x2d9624807153,0x2d9264807153,0x316983715420,0x2f6539817042,0x2f6359817042,0x329847365210,0x329487365210,0x329843765210,0x329483765210]⟩) (.leaf ⟨[11,21,38,88,161,194,268,560,832],0x12a12a80394586537694751685407635487625403132210,[]⟩)) (.leaf ⟨[11,22,56,69,161,448,770],0x23423a8a9718b76914b75b596428b1564367543765830120021,[0x15d9837562140,0x1519486751032,0x1535897641023,0x1d19487256031,0x1d26987245031,0x1b45624789031,0x1dc5892761430,0x1b85627480931,0x1e26893715402,0x1e57938504621,0x1bd7842195630]⟩)) (.node (.leaf ⟨[11,21,38,82,97,140,776],0x3192ab27450398a5810982367847654657207465716530141302,[0x12b9876435210,0x1309786325410,0x1307986325410,0x13d9876534102,0x13d8976534102,0x13d9876354120,0x13d8976354120,0x1409873654210,0x1408973654210]⟩) (.leaf ⟨[19,28,37,70,137,266,608,896],0x13b5a022978b367a8236459075467405856417654110233210,[0x1ef9867513240,0x1f89687504321,0x1f89756803421,0x1ef9685713204]⟩))) (.node (.node (.leaf ⟨[11,21,38,88,161,832],0x421a210493b8ba9466935708367250783654987652476514031120,[0x939847625310,0xae9687514302,0xae6987514302,0xc79832564701,0xca9748265310,0xca7948265310,0x939847652130,0xae9687541032,0xae6987541032,0xc79832546071,0xca9748256130,0xca7948256130,0xc19687250431,0xc16987250431,0xe99837621540,0xe98937621540,0xc19687205341,0xc16987205341,0xe99837612450,0xe98937612450]⟩) (.leaf ⟨[13,38,49,67,138,324,400,536],0x20b4a35971482651837a869365437465816547652421003021,[0x1f79853176402,0x1fa7894165320,0x2027948150623,0x2048697254130,0x2048954762301]⟩)) (.node (.leaf ⟨[14,21,41,112,194,259,644],0x20150aa48ba92697139836513876543746585642765042310210,[0x1668937610254,0x13e9587621430,0x1675978620143,0x17c9583670412,0x1aa5962780134,0x17a9548670312,0x18d5469781230,0x1ad9547826301,0x1b76579834120,0x1b19648275310,0x1bc7598364210,0x1bd9653874102]⟩) (.leaf ⟨[25,42,52,69,131,262,584,896],0xa2133a29b747b52698476584655b743b56437654301210102,[0x2008962713450,0x21d8693704152,0x23e9862175430,0x2279682175034]⟩)))) (.node (.node (.node (.node (.leaf ⟨[35,69,138,276,536],0x4011342a98398a0a2b64768751907657b56348675432b76254320110,[0x607296841350,0x607928614530,0x759218765430,0x722918753640,0x722197835460,0x602769843105,0x609782615403,0x729281756304,0x752981764503,0x721279834506,0x609876251043,0x729827165034,0x752897146053,0x721728943056,0x728972160543,0x758279140635,0x727182940365,0x728791206453,0x727819204635,0x758721904365,0x7c9843076521,0x7c9480367251,0x7e3981076542,0x7e9318075624,0x7c4908362715,0x7e1098325476,0x7e9130857264,0x7e1903852746,0x7c4093826175,0x7c0439821657]⟩) (.leaf ⟨[11,21,38,152,193,296,322,560,580],0xb19a52985002641843678176307657634527645401332210,[0x2479648530721]⟩)) (.leaf ⟨[19,28,37,42,70,137,448,784],0xa3223648914509837857621907506745785614765310224130,[0x1ec7986452103,0x1ec7968451230]⟩)) (.node (.leaf ⟨[13,22,35,74,145,224,772],0x10229b5a86a93a83450871693761548465276504376541022130,[0x12a9876432510,0x1499876532410,0x1498976532410,0x16b9876351402,0x16b8976351402,0x1899837651420,0x1898937651420,0x16b9867315420,0x16b8967315420,0x1899873615402,0x1898973615402]⟩) (.leaf ⟨[37,42,73,84,131,274,388,536],0x2041b94a1b0837935764a95267403875862547165432031210,[0x1ee9832176450,0x2159481076352,0x20f7981042653,0x21e8739164520,0x22f8379064512,0x2347921864350,0x2237281903456]⟩))) (.node (.node (.leaf ⟨[7,26,44,145,321,608],0x3215a3a08b923197608467585b0466b74153b76254376543012210,[0xd69847265301,0xdb8496175302,0xc49832746501,0xca9427836501,0xe06938725401,0x10a4295786301,0xa99873615042,0xb09486715032,0xc45987614032,0xd19832756041,0xde9327856140,0x1126928745031,0x1154295687031,0x1139832740651,0x11b9537821640,0x11c7958630421,0x11e6397580241,0x10d9387205641,0x10e7396815420,0x11e9428157360,0x11f8426917530]⟩) (.leaf ⟨[11,21,50,76,161,322,388,536],0xb1038221aa3970986554760974516574865437265430132210,[0x21d7985401623,0x21e8697413520,0x21f9865730241]⟩)) (.node (.leaf ⟨[19,37,84,98,137,266,524],0x42b09ab19450178a842015387693654375682654765340123210,[0x1379876215430,0x13b9786015423,0x13b7986105243,0x1d39758623410,0x1d16958723140,0x1d47895614023,0x1d19658273410,0x1d37958263140,0x1d48795164203,0x1d59782564301,0x1d57982654031,0x1d68792564103,0x1c69876541320]⟩) (.leaf ⟨[13,22,74,81,131,164,296,560,832],0x14b2ab350907a94827664715386450736576251103243210,[]⟩))))))

private def subTree_3 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,97],0,[0x89876352410,0x89873652410,0x99857642310,0x99587642310,0x95987642310,0x89876325410,0x89873625410,0x99857624310,0x99587624310,0x95987624310,0x99854276310,0x99584276310,0x95984276310,0x99852476310,0x99582476310,0x95982476310,0xa9876543210,0xa8976543210,0xa8796543210,0x89876352140,0x89873652140,0x99857642130,0x99587642130,0x95987642130,0x89876325140,0x89873625140,0x99857624130,0x99587624130,0x95987624130,0x99854276130,0x99584276130,0x95984276130,0x99852476130,0x99582476130,0x95982476130,0xa9876543120,0xa8976543120,0xa8796543120,0x99854231760,0x99584231760,0x95984231760,0x99852431760,0x99582431760,0x95982431760,0xa9876521430,0xa8976521430,0xa8796521430,0x99854213760,0x99584213760,0x95984213760,0x99852413760,0x99582413760,0x95982413760,0xa9876512430,0xa8976512430,0xa8796512430,0xa9872165430,0xa8972165430,0xa8792165430,0xa9871265430,0xa8971265430,0xa8791265430,0xb9876543210]⟩) (.leaf ⟨[11,21,38,140,208,274,352,545,584],0x12458ba63a9914537628754845167642537654302010321,[0x2434926870153]⟩)) (.leaf ⟨[11,28,50,69,161,322,644],0x102243a383a8689b159847515b762436754b5643765931002201,[0x1459873260541,0x14f9687250431,0x1896978250341,0x1478942761350,0x1745973860241,0x1c99845761320,0x1de8694751230,0x1878942716350,0x1ad6983705142,0x1d79847615320,0x1e39785634210,0x1c86953187240,0x1dd9876254310]⟩)) (.node (.leaf ⟨[19,28,37,42,70,73,176],0,[0x1239876543210,0x1238976543210,0x1249876543210,0x1259876543210]⟩) (.leaf ⟨[21,38,41,67,138,324,400,536],0x5bb30a2891476a74302965187537654852647615431203210,[0x1ee9853076412,0x1f97894165320,0x2197948150623,0x2218697154230,0x2239864753210]⟩))) (.node (.node (.node (.leaf ⟨[13,22,42,81,131,352],0,[0x909847365102,0xac8976354102,0x909843756120,0xac8973645120,0x9b9638754210,0x9c8957643210,0xb49786543210,0x8a9847632510,0xb59586710432,0xb77985621430,0xa19843761520,0xbd8973651420,0xad9748651302,0xaf8957642301,0xc59786542301,0xa19847316502,0xbd8976315402,0xad9746815320,0xaf8956724310,0xc59785624310,0xc98967253401,0xc98962735410,0xcb9876543210]⟩) (.leaf ⟨[7,41,81,138,196,280,290,532,672,832],0x2a52a1495697836534761872576541473651043032210,[]⟩)) (.leaf ⟨[21,26,38,41,131,324,584,896],0x3416b509a8a490162983745724686735083751765220143210,[0x1ea9876105432,0x1e88749326510,0x1ec9687105432,0x1ec6987104523,0x1f39865704321,0x1f38965073421]⟩)) (.node (.leaf ⟨[14,19,37,73,176,322,644],0x42b10ab2301485398795376a9546123865487654760541203210,[0x13d9685730421,0x1505978621340,0x1629685370421,0x16d5978360241,0x17f9645870321,0x1806594871320,0x17e7984615230,0x1a69876534210,0x19c7984265130,0x1a78967354120]⟩) (.leaf ⟨[19,37,56,73,134,322,648,772],0x2b4a145b378928074a9126581668045376547658330122310,[0x2129842705631,0x2135890713642,0x21f7319826405,0x2208932074651,0x2214891073562,0x2047319286045]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,193,776],0x51a310289a9326098b7842b7659865412b76543b7654037654301102,[0x429874625310,0x429847625310,0x487598624301,0x485798624301,0x599562784301,0x595962784301,0x599526784301,0x595926784301,0x3c9874652130,0x3c9847652130,0x5d9583764120,0x5d5983764120,0x5d9538764120,0x5d5938764120,0x5e9876521430,0x489863721540,0x489836721540,0x5f9864371520,0x5f9846371520,0x6d9875426130,0x6d9857426130,0x707698435120,0x706798435120,0x749672815340,0x746972815340,0x749627815340,0x746927815340,0x769684275310,0x766984275310,0x769648275310,0x766948275310]⟩) (.leaf ⟨[19,37,74,134,137,276,352,552,592],0x1bb1794053a6237a9168265486506734576524240332110,[0x2445942670813]⟩)) (.leaf ⟨[19,28,37,42,70,73,176,448],0,[]⟩)) (.node (.leaf ⟨[11,21,44,82,97,134,896],0x1221ab38a97ba83659784093675418546067354765420112230,[0x12a9857631204,0x1469785621304,0x1467985621304,0x1569853671204,0x15b9874652310,0x15b8974652310,0x1569856317024,0x15b9876425130,0x15b8976425130]⟩) (.leaf ⟨[19,41,52,69,134,266,584,896],0x2a1459b187a28705981624836565704765343765430212310,[0x1f28963715042,0x2019682715430,0x20f8963075142,0x2198692173450]⟩))) (.node (.node (.leaf ⟨[13,22,42,49,193,322],0,[0x8f9874165032,0x909867154032,0x909687145023,0x957986154032,0xf27983654021,0xfb9768543021,0xfd8967534120,0xfd8697543102,0x8f9874610532,0x909867510432,0x909687410523,0x957986510432,0xf27983560421,0xfb9768450321,0xfd8967351420,0xfd8697451302,0xf27983406521,0xfb9768305421,0xfd8967415320,0xfd8697315402,0xf27983045621,0xfb9768034521,0xfd8967143520,0xfd8697134502,0x1189876543210]⟩) (.leaf ⟨[19,37,42,73,84,134,392,784],0x42032a945a9816837509364178505764816547654210323210,[0x2059864075231,0x2079782165340,0x20a8974256130,0x20c8957364201,0x2108953764120]⟩)) (.node (.leaf ⟨[14,19,37,73,224,400,770],0x23045b3a6b17a1939a5260986254867054378654176842103201,[0x13c9873625140,0x1794698735012,0x1839482675031,0x1846982574031,0x1bb5938674012,0x13c9876321540,0x1794697830512,0x1839486270531,0x1846985270431,0x1bb5936870412,0x1c15798216430,0x1c15792814630]⟩) (.leaf ⟨[19,28,37,74,162,321,648,772],0x4a12249b853a1846592874393657561867543765431002201,[0x1f89782106543,0x1f98497206351,0x21a3879105246,0x1f98942703615,0x21a3781902564,0x2387359802164,0x2374781096532]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,25,98,896],0x1392813497b298a3684ba055ab67807ba165423b674532a76542b0110,[0x239835176420,0x239385176420,0x233985176420,0x239831576420,0x239381576420,0x233981576420,0x239837651402,0x239387651402,0x233987651402,0x239837615402,0x239387615402,0x233987615402,0x2c9876453021,0x2c9874653021,0x2e9847652031,0x2e9487652031,0x2e4987652031,0x2c9876435021,0x2c9874635021,0x2e9847625031,0x2e9487625031,0x2e4987625031,0x2e9845276013,0x2e9485276013,0x2e4985276013,0x2e9842576013,0x2e9482576013,0x2e4982576013,0x319846150732,0x319486150732,0x314986150732,0x319841650732,0x319481650732,0x314981650732,0x319846105732,0x319486105732,0x314986105732,0x319841605732,0x319481605732,0x314981605732]⟩) (.leaf ⟨[13,22,35,138,196,273,352,552,592],0x23aa12950713694706554672467530854687615410323210,[0x2435183709462]⟩)) (.leaf ⟨[13,26,49,98,193,262,644],0x20110ab48a9245a9367586039357264685148675376543210210,[0x1608937260541,0x1659687150423,0x1997986150432,0x19b9582760413,0x1d17981650432,0x17e9547860321,0x1a66489750123,0x1829782506413,0x19e7982506431,0x1d89648705321,0x1e27598614203,0x1b29635078421,0x1e59786245301,0x1e78741695230]⟩)) (.node (.leaf ⟨[13,22,35,74,81,164,896],0xb3271a3569879542010a98784732654965308546271650141320,[0x1259876432510,0x12b9856710243,0x1319785632410,0x1317985632410,0x1369876352104,0x1368976352104,0x1369876325140,0x1368976325140,0x13f9874265310,0x13f8974265310]⟩) (.leaf ⟨[19,28,37,70,137,266,704,800],0x3bba218a25936784237655984065704176547654110233210,[0x1f09876514032,0x1f09867513240,0x1f09685713204,0x1f09658710432]⟩))) (.node (.node (.leaf ⟨[14,19,37,137,336,608],0x42b026a1499a753826938780174653785064187365476542013102,[0x968947265310,0xc39587246301,0xc99832764501,0xca9638752401,0xcb5938672410,0xe46497538201,0x969847625130,0xc35987426031,0xc98932674051,0xcb9538762140,0xca6938572041,0xe44697358021,0x949876321540,0xc55987620431,0xc59587260341,0xe67698541320,0xcf9837216540,0xea6928714530,0xea9628174350,0xeb9867543210]⟩) (.leaf ⟨[14,21,35,82,137,292,584,896],0x344ba2ba36219871987569365458734856247658112000321,[0x1f89867425130,0x1fb6897315204,0x2019865372401]⟩)) (.node (.leaf ⟨[21,41,74,112,131,262,644],0x2011045b99a832b5980a92768376456854176534376543211020,[0x15e8937621540,0x1a19587631420,0x1a47986521430,0x17b9536782401,0x1b46548973201,0x1419538726410,0x1b56549837021,0x18b9538276410,0x1bd8749365210,0x17e9532876401,0x1bb8643975201]⟩) (.leaf ⟨[7,41,81,138,164,276,322,536],0xb5a2481961b802a7043956537698254671547635403132210,[0x2419874563210,0x2429678235140,0x2429762853410,0x2379328765104]⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,28,37,42,70,73],0,[0x829875426310,0x839876543210,0x839786543210,0x837986543210,0x839875642310,0x839785642310,0x837985642310,0x849876543210,0x848976543210,0x848796543210,0x839875462130,0x839785462130,0x837985462130,0x849876453120,0x848976453120,0x848796453120,0x849874651320,0x848974651320,0x848794651320,0x859876543210]⟩) (.leaf ⟨[11,21,38,152,193,296,324,560,578],0x4ab28a17424398758769365853646735476254100132210,[0x2486502943871]⟩)) (.leaf ⟨[14,19,37,73,98,148,280,416],0,[0x1ed9876543201,0x1ee9786542310]⟩)) (.node (.leaf ⟨[14,19,41,69,176,322,644],0x42aa035290148896173578613876549845267534760541203210,[0x12f9874621530,0x15d9586730421,0x1716978520341,0x1489852670341,0x14b5983670241,0x18c9645780321,0x18d6594872310,0x1726983725140,0x18e8694735210,0x18a6983275140,0x18f9875364210]⟩) (.leaf ⟨[38,41,76,81,131,274,388,536],0x24420b191a786938754a94285606815765343765433120210,[0x2089832076451,0x2169481076253,0x1f67980142653,0x21f9738065412,0x2298379065412,0x2297921843650,0x2237390812564]⟩))) (.node (.node (.leaf ⟨[7,25,97,138,292,592],0x12403840193978a83b6b27595b6408276543b76514376543012210,[0xa48795236410,0xd09487526310,0xd04893157620,0xf49582476310,0x1146495378210,0xa48973652140,0xd04985731260,0xf49857624130,0xd09842675130,0x1146947853120,0xf45984231760,0xd08491362570,0x1144693521780,0xd08946213750,0x1149648712530,0x1144962135870,0x1149461287350,0x1209876543210]⟩) (.leaf ⟨[14,21,73,98,131,176,280,548],0x13ba015298ba04693729756841585643765240765423031210,[0x2159843752610,0x2168942576301,0x21d9876543210,0x2209867534210]⟩)) (.node (.leaf ⟨[21,42,82,97,134,265,524],0x142240b0190a83753986a9573468452756418675376543122100,[0x1649876205413,0x1649786024531,0x1987986105432,0x1b09865714302,0x1a26957823014,0x1d46598720341,0x1b09685173420,0x1d46958273014,0x1a26597280341,0x1d79782563410,0x1d88972654103,0x1d88792561430,0x1d97896541032]⟩) (.leaf ⟨[11,21,70,97,140,146,296,560,832],0x3425b6a80a05941293617645087968136576542102433210,[]⟩))))))

private def subTree_4 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,38],0,[0x89876354210,0x89867354210,0x89687354210,0x86987354210,0x99876543210,0x99786543210,0x97986543210,0x99768543210,0x97968543210,0x97698543210,0x89876534201,0x89867534201,0x89687534201,0x86987534201,0x99876453201,0x99786453201,0x97986453201,0x99768453201,0x97968453201,0x97698453201,0x89876543021,0x89867543021,0x89687543021,0x86987543021,0x99876435021,0x99786435021,0x97986435021,0x99768435021,0x97968435021,0x97698435021,0xc9876542310,0xd9876542310,0xd9867542310,0xd9687542310,0xd6987542310,0xd9876452301,0xd9867452301,0xd9687452301,0xd6987452301,0xe9876543210,0xe9786543210,0xe7986543210,0xe9768543210,0xe7968543210,0xe7698543210,0xd9876425031,0xd9867425031,0xd9687425031,0xd6987425031,0xe9876534120,0xe9786534120,0xe7986534120,0xe9768534120,0xe7968534120,0xe7698534120,0xe9876354102,0xe9786354102,0xe7986354102,0xe9768354102,0xe7968354102,0xe7698354102,0xf9876543210,0xf8976543210,0xf8796543210,0xf8769543210]⟩) (.leaf ⟨[14,19,37,137,194,304,324,536,608],0xb2ab721481a956537689452386546753476154302103021,[0x2439684275031]⟩)) (.leaf ⟨[19,37,74,112,134,265,896],0xa03322941b87948b5682738746151b76543b5643765431000221,[0x1469876543210,0x1cb9687543210,0x14e9487526130,0x18d7985416023,0x1ce9483675021,0x1d28972546103,0x14e9845721603,0x18d7894510632,0x1ce9846370512,0x1d28795241630]⟩)) (.node (.leaf ⟨[19,28,37,42,70,73,400],0,[0x1239875462130,0x1239785462130,0x1247985462130,0x1269876543210,0x1269786543210,0x1269875642310,0x1269785642310]⟩) (.leaf ⟨[22,25,35,69,138,292,584,896],0x1b3ab15287a37062937645985467452856417650420133210,[0x1ea8794316250,0x1ef9867305412,0x1f96897305421,0x2098964702531,0x20b8693705241,0x21b9863275410]⟩))) (.node (.node (.node (.leaf ⟨[14,21,41,67,146,800],0x52b41b2380a124a978309675938756418736546745276590013120,[0x919874365120,0xa29867354021,0x939863745102,0x9c9683754120,0x9c6983754120,0xb09758634012,0xb07958634012,0x8b9874631520,0xb69687520431,0xb66987520431,0xa39853762401,0xae9784651320,0xae7984651320,0xc19758640312,0xc17958640312,0xa29874316520,0xb09684725310,0xb06984725310,0xc79864273510,0xca9865734201,0xca8965734201]⟩) (.leaf ⟨[7,25,97,138,164,274,328,560,580,896],0x2552ba936814694534761672578615473651400332210,[]⟩)) (.leaf ⟨[11,21,38,88,97,140,274,416],0,[0x1f79876542130,0x1f79786524310]⟩)) (.node (.leaf ⟨[13,26,35,81,224,262,644],0x42a503b29a198834705817619764523865467054765431202130,[0x1389587360412,0x1516987250431,0x1639683750421,0x17d7982650431,0x1789548760312,0x1796498751302,0x1619687325401,0x1787986215430,0x19e9648715302,0x19f6598724301,0x1a67598364201,0x1a89783654210]⟩) (.leaf ⟨[19,37,74,140,276,296,577,642],0x4b140218ba74a957098163462753765865247365432320110,[0x2198793015462,0x1f68739214056,0x2223798206451,0x1f67812936504,0x2197810392645,0x2227302891546]⟩)))) (.node (.node (.node (.node (.leaf ⟨[14,35,69,145,280],0,[0x3e9873625401,0x566978524301,0x439842765310,0x4a9583764201,0x4c7983654201,0x5a9328745601,0x5d7928645310,0x628497652301,0x3e9876325041,0x566975824031,0x439847265130,0x4a9587364021,0x4c7986354021,0x5a9327845061,0x5d7926845130,0x628496752031,0x639875361420,0x6a9847261530,0x6e6987351420,0x6a9842761350,0x6e6983751240,0x777639821540,0x4a9873216540,0x627968315420,0x627963815240,0x509832167540,0x669684275310,0x688974365210,0x6f9518236740,0x748947356210,0x769687542310,0x6f9512836470,0x748943756120,0x769685742130,0x789658712430]⟩) (.leaf ⟨[19,37,74,134,208,265,352,532,552],0x123b8b4052a7a3769429165486508761576534430212310,[0x2437598163240]⟩)) (.leaf ⟨[19,28,37,42,70,73,176,832],0x21a49a52337460982583769671004658835677142601514320,[]⟩)) (.node (.leaf ⟨[14,19,37,73,148,296,578],0xa0221b10a9493853876683754945618546076452376541022103,[0x1577985623410,0x1667986534210,0x1668793651420,0x1677895642310,0x1669875362140,0x1678976453120,0x1679784561230,0x1689876543210]⟩) (.leaf ⟨[21,35,74,100,134,265,400,536],0x214b0a341a957928608925586465781765343765431223010,[0x2049847356012,0x22a9578426130,0x2238942765103,0x2247496821530]⟩))) (.node (.node (.leaf ⟨[13,22,42,49,193,770],0x91243b042ab980a819665798081367543857624765327654013210,[0x919876154032,0x919867154032,0x917698145023,0x916798145023,0xfc9786543021,0xfc7986543021,0xfc9768543021,0xfc7968543021,0x919876510432,0x919867510432,0x917698410523,0x916798410523,0xfc9786450321,0xfc7986450321,0xfc9768450321,0xfc7968450321,0xfc9786305421,0xfc7986305421,0xfc9768305421,0xfc7968305421,0xfc9786034521,0xfc7986034521,0xfc9768034521,0xfc7968034521]⟩) (.leaf ⟨[25,38,67,76,133,146,296,560],0x201b021b983a870a9455864937567451856347654231232100,[0x1f79843765120,0x1f78934756210,0x2109876543120,0x2108967534210]⟩)) (.node (.leaf ⟨[11,38,81,152,224,261,770],0x2100ab1485ba4a92738956938165857630467524765343202110,[0x16d9873652140,0x1425498763012,0x1a55498736021,0x1a35493687021,0x1a85438697012,0x1419478260531,0x1b54679281503,0x1779372851640,0x1a75672940831,0x19d9386127540,0x1c47985324610]⟩) (.leaf ⟨[21,26,38,73,161,322,648,772],0x3a23a2819b3587b694276538b5467543b5647654310012210,[0x20a9872106543,0x1fa8497206315,0x2003879105264,0x1fa8942703651,0x2003781902546,0x23b9648703251,0x2424781096523]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,49,194,770],0x53481293698235b087260a7491a765238b765149ba6543a7654321010,[0x275241987630,0x272541987630,0x275214987630,0x272514987630,0x279876524103,0x279876254103,0x279876521403,0x279876251403,0x2f9872615043,0x2f9827615043,0x2f7298615043,0x2f2798615043,0x2f9872165043,0x2f9827165043,0x2f7298165043,0x2f2798165043,0x2f6150987234,0x2f1650987234,0x2f6105987234,0x2f1605987234,0x2f9872610543,0x2f9827610543,0x2f7298610543,0x2f2798610543,0x2f9872160543,0x2f9827160543,0x2f7298160543,0x2f2798160543,0x2f6150982734,0x2f1650982734,0x2f6105982734,0x2f1605982734,0x2f6150729834,0x2f1650729834,0x2f6105729834,0x2f1605729834,0x2f6150279834,0x2f1650279834,0x2f6105279834,0x2f1605279834]⟩) (.leaf ⟨[14,19,37,73,148,224,304,322,392],0,[]⟩)) (.leaf ⟨[7,28,41,82,224,385,770],0x201159b4a924ba98806735538076387615467524765343201120,[0x1679368275140,0x1b75679284031,0x1729361857042,0x18e5792846103,0x1da5429786130,0x1d49362581740,0x1e56892740513,0x1b95418692730,0x1b09368125740,0x1e67986205413,0x1e54516829703]⟩)) (.node (.leaf ⟨[14,21,41,50,131,324,584],0x5320342159ab87a9802961274647354986510765876530143102,[0x13b9875624301,0x13c9768534201,0x13e7968523410,0x1418796521034,0x13b8975263401,0x13e9768254310,0x13c7968352401,0x1417896250134,0x1429876543210]⟩) (.leaf ⟨[7,56,73,98,145,164,266,276],0,[0x1fc9764853210,0x2259876154320,0x1ff9786351402,0x1ff9768315042]⟩))) (.node (.node (.leaf ⟨[19,37,73,134,266,524],0x41259a37b008931a0724b218b576936548a653b564376548012210,[0xe79876543210,0xec9867543210,0xed9678543210,0xed6978453120,0xed9765842310,0xec9685742310,0xed6794851320,0xe79658743201,0xed6849753102,0xed6487951302,0xed7965482130,0xed7694581230,0xec6985472130,0xed7549682103,0xe76958473021,0xed4687591032,0xed7456981203,0xed4756891023,0xe76594870321,0xec6549872103]⟩) (.leaf ⟨[7,26,41,81,100,148,162,200],0,[]⟩)) (.node (.leaf ⟨[11,44,81,146,224,261,518],0x201b0434914b839a28a967583756246857017654765833202110,[0x17a9576821430,0x17a5967821403,0x17d9582671340,0x18a5982760413,0x18a9528760431,0x17d5928671304,0x1425498761032,0x1b39587216340,0x1b35978216304,0x1ae5487926310,0x1b66598374021,0x1b95493876120,0x1b94539876102]⟩) (.leaf ⟨[14,35,73,100,145,276,386,536],0x40bba4138a0174692079265815642875376547653432103210,[0x2319837462501,0x2399387264105,0x2427954821630,0x2407593821046]⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,28,37,42,70,137],0,[0x839876215304,0x839867213540,0x869867325410,0x868967325410,0x879876543210,0x889876543102,0x888976543102,0x889867541320,0x888967541320,0x899876543210,0x879876453120,0x889876452103,0x888976452103,0x889867451230,0x888967451230,0x899876453120,0x8a9876543210,0x8a8976543210,0x8b9876543102,0x8b9867541320]⟩) (.leaf ⟨[19,37,74,134,208,265,304,524,608],0xb521974190a0503896125764384658736574652402332110,[0x2489465308721]⟩)) (.leaf ⟨[14,19,37,73,98,148,280,672],0x233a991456187a92754066483548563127568760501242130,[0x1ee9875643210,0x1ef9876543210]⟩)) (.node (.leaf ⟨[13,22,42,81,224,259,644],0x5240213b9ba98a98691376583752646845317654765420310021,[0x1479856710243,0x1329587631420,0x14a5986710243,0x1639583761420,0x18b6982750143,0x1759548760312,0x1766498751302,0x1639587316402,0x18b6987205134,0x1759547806321,0x1766497815320,0x18f7698354201,0x18f7693845210]⟩) (.leaf ⟨[19,37,84,104,134,265,522,896],0x344bb1128672a573a92146936568754763548765401220310,[0x1f59867215043,0x20d9687124350,0x2206987105432]⟩))) (.node (.node (.leaf ⟨[11,49,70,133,280,608],0x12a031509832b7a9739b46568b1458576403b76542376548022110,[0xaf9837625410,0xd03895416702,0xbf8935276401,0xf49487253601,0xde9527864301,0xe25934687201,0x1145397642801,0xa69876352140,0xd24985672031,0xf64986527031,0xf69587246130,0x1178794653120,0xb39837261540,0xfd9832761540,0x1085927681430,0x1058932617450,0x1094927318560,0x1129428135670,0x11d9641875230,0x1219857642310]⟩) (.leaf ⟨[14,19,41,69,164,336,386,536],0x210a195384a270973694658564168452376547654032013210,[0x21a7985341260,0x21e9678540321,0x2219865743210]⟩)) (.node (.leaf ⟨[11,21,38,56,193,322,644],0x23548417b941a9087a279609812563765485634765340123210,[0x1aa8974651230,0x1d39846752310,0x1da9876543210,0x1d38964725130,0x1aa9847615320,0x1da8967534120,0x1d48974256130,0x1d49847265310,0x1db9876354102]⟩) (.leaf ⟨[19,37,42,70,73,148,280,672,832],0xb1a920472188067394655376486506754176235031243210,[]⟩))))))

private def subTree_5 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,98],0,[0x99845276310,0x99485276310,0x94985276310,0x99842576310,0x99482576310,0x94982576310,0xa9658743210,0xa6958743210,0xa6598743210,0x99847652301,0x99487652301,0x94987652301,0x99847625301,0x99487625301,0x94987625301,0xa9654387201,0xa6954387201,0xa6594387201,0xd9876453021,0xd9874653021,0xe9857642130,0xe9587642130,0xe5987642130,0xd9876435021,0xd9874635021,0xe9857624130,0xe9587624130,0xe5987624130,0xe9854276103,0xe9584276103,0xe5984276103,0xe9852476103,0xe9582476103,0xe5982476103,0x109876543210,0x108976543210,0x108796543210,0x119876352410,0x119786352410,0x117986352410,0x119873652410,0x119783652410,0x117983652410,0x129876542310,0x128976542310,0x128796542310,0x119876325410,0x119786325410,0x117986325410,0x119873625410,0x119783625410,0x117983625410,0x129876524310,0x128976524310,0x128796524310,0x129874265301,0x128974265301,0x128794265301,0x129872465301,0x128972465301,0x128792465301,0x139876543210]⟩) (.leaf ⟨[7,41,50,76,81,138,148,352,896],0x1223914a86a935649858471357647654287654012330021,[]⟩)) (.leaf ⟨[14,25,52,67,161,324,642],0x122133488ab6a98b59847515b76243b56767543765430012201,[0x15a9873260451,0x1819687150342,0x19b6978150432,0x1488943760521,0x1515973860412,0x1ca9746850231,0x1dc7694851302,0x1738932617540,0x1d06983705421,0x1b19738506241,0x1e49876524130,0x1d46953078421,0x1e59876354120]⟩)) (.node (.leaf ⟨[19,28,37,42,70,73,896],0x8132445ba891617590a92386402987506737b562374160543210,[0x1229875426310,0x1259876543210,0x1259786543210,0x1257986543210,0x1259875642310,0x1259785642310,0x1257985642310,0x1259875462130,0x1259785462130,0x1257985462130]⟩) (.leaf ⟨[38,41,69,82,131,268,400,536],0x210419a47953865387243a6895068415765240765420331210,[0x1eb9842367510,0x1ed9582176043,0x1fb7981065432,0x2138947065321,0x2227498062153,0x2228931756402,0x2248390756124]⟩))) (.node (.node (.node (.leaf ⟨[11,37,70,140,273,530],0x6234571b4002938a18275ba2639018765895647896437654013102,[0xa89768541320,0xa87965841302,0x949875461032,0xa99578461230,0xb15978460213,0xb19574860231,0xa95974861203,0xcc6598742310,0xcd8795426310,0xce9867534120,0xce8965734102,0xcf9865473021,0xd09584376120,0xd05983476102,0xd19658473120,0xd26958473012,0xd36598437210,0xd29654873021,0xd16954873102,0xd35694837201,0xd47659843210]⟩) (.leaf ⟨[14,19,37,73,148,322,416,560,704,776],0x421a30a603579265192645674178364876055401233210,[]⟩)) (.leaf ⟨[13,19,42,84,97,134,280,672],0x20b3124a9a9387987158648365454763674517654210002231,[0x1f79875634120,0x1f89785632140]⟩)) (.node (.leaf ⟨[14,25,37,82,224,259,644],0x1342014baa289ba9809673583761549853467582760542301120,[0x13e9587360421,0x1775978260143,0x1409583761402,0x17e6982750134,0x1529548760321,0x1536498751320,0x1659587316420,0x19d6987205143,0x1859647815302,0x1866597824310,0x1a76589374120,0x1a88693754201]⟩) (.leaf ⟨[19,37,73,112,134,266,524,896],0x2a645119408a2580781264376535764967548765430123210,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[14,19,37,193,776],0x4033aa19629b8104b879820b568276546b75413b7625437654310210,[0x449874265301,0x449847265301,0x4b7598364201,0x4b5798364201,0x5c9583764201,0x5c5983764201,0x5c9538764201,0x5c5938764201,0x449874625031,0x449847625031,0x4b7598634021,0x4b5798634021,0x5c9583674021,0x5c5983674021,0x5c9538674021,0x5c5938674021,0x649876531420,0x6b9875631420,0x6b9857631420,0x6b9875361240,0x6b9857361240,0x529875216430,0x529857216430,0x677698425310,0x676798425310,0x759684725310,0x756984725310,0x759648725310,0x756948725310,0x759684275130,0x756984275130,0x759648275130,0x756948275130]⟩) (.leaf ⟨[13,50,70,81,138,161,276,296,704],0xb22b4a189375a8419756835485642375676154013322100,[]⟩)) (.leaf ⟨[19,28,37,42,70,73,176,896],0x41a2339a784265290584739061806587723568176401514320,[]⟩)) (.node (.leaf ⟨[11,22,37,81,168,194,268],0,[0x1589687423051,0x1669876543210,0x1699856734102,0x16a9856743201,0x16b9875643120,0x1699785461230,0x16c9875463210,0x16d9867451032,0x16e9874653210,0x16f9847561203]⟩) (.leaf ⟨[19,41,52,70,133,266,584,896],0x3a5419b283218675a82746936565714876547653401220301,[0x1f59864705132,0x2188692713405,0x2108963175042,0x2028692173405]⟩))) (.node (.node (.leaf ⟨[7,25,42,52,193,832],0x6152bb243a4502a7801a9879387068971654783652437654013120,[0x929873615402,0x939857614302,0x969687514302,0x966987514302,0xfe9837652410,0xfe8937652410,0x929873651042,0x939857641032,0x969687541032,0x966987541032,0xfe9837625140,0xfe8937625140,0xfe9837641520,0xfe8937641520,0xfe9837614250,0xfe8937614250,0x1189867154320,0x1188967154320]⟩) (.leaf ⟨[25,37,42,67,84,134,392,784],0x12009b2aa41765a96309754638538754856417652431023210,[0x1e99852176304,0x1f79782165430,0x1f87983256140,0x20e8957364201,0x20f8953764021]⟩)) (.node (.leaf ⟨[13,26,49,100,194,259,644],0x4011b4a95ba92687039038462387654376582654765142301210,[0x16a8937160254,0x1409687251430,0x1786987150243,0x1819582760413,0x1a45961780234,0x1839537860412,0x18e6489751320,0x1829583607421,0x1b37981506243,0x1859538706421,0x18f8597614320,0x1b39536078421,0x1c38697145230,0x1c48452796301]⟩) (.leaf ⟨[22,42,49,69,137,322,644,776],0x12412b85a93695741a3826498657563486753765430012021,[0x1fb8934706251,0x2035891726043,0x2357419806253,0x21d8932176450,0x2404890176532,0x2137329081654]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,67],0,[0x339874365210,0x349867254130,0x349687254130,0x346987254130,0x359876543210,0x359786543210,0x357986543210,0x369876543210,0x368976543210,0x368796543210,0x339874632510,0x349867521430,0x349687521430,0x346987521430,0x359876452310,0x359786452310,0x357986452310,0x369876452310,0x368976452310,0x368796452310,0x359876325410,0x359786325410,0x357986325410,0x369876325410,0x368976325410,0x368796325410,0x359876234510,0x359786234510,0x357986234510,0x369876234510,0x368976234510,0x368796234510,0x379876543210,0x378976543210,0x378796543210,0x389876543210]⟩) (.leaf ⟨[13,19,70,97,138,176,280,292,704],0x5b3142a8197b28a73568745936548516476254002133201,[]⟩)) (.leaf ⟨[11,21,38,112,193,392,770],0x2b00b5a46194a517396827832765795603418654376543120210,[0x15f9873652140,0x1804569781023,0x1a29472658031,0x1a36972548031,0x1d95639874120,0x1c04679820531,0x1a64689271503,0x1b55642970831,0x1bb7914825630,0x1e77825394610]⟩)) (.node (.leaf ⟨[21,26,38,41,131,324,584],0x53203a2159ba8178406a94672594764873580653761250143210,[0x12c9876105432,0x1269867215430,0x12f9687105243,0x12f6987102534,0x1379875604321,0x1389768524301,0x1387968523410,0x1417698502143,0x1378975063421,0x1389768254310,0x1387968253401,0x1417698052134,0x1439876543210]⟩) (.leaf ⟨[13,50,70,81,138,161,276,552],0x201102a3893a98049759475586418564267457654333122100,[0x1fe9852637410,0x1fe8925364710,0x2029876534210,0x2028967352410]⟩))) (.node (.node (.leaf ⟨[25,42,52,67,133,262],0,[0xbb9854761320,0xbb9584671302,0xcd9876543210,0xee9648751032,0xef9867543120,0xef9687453102,0xbb9845716230,0xee9684715302,0xef9876534210,0xbb9548617032,0xcd9867534120,0xef9678435012,0xee9864175320,0xbb9485176203,0xef9786354201,0xbb9458167023,0xef9768345021,0xcd9687354102,0xf09876543210,0xf19876543210,0xf19786453201,0xf19768435021]⟩) (.leaf ⟨[7,41,50,76,81,138,148,352],0,[0x2059876543210]⟩)) (.node (.leaf ⟨[7,25,42,84,97,386,644],0x410a13950a487839643972655287366850427654765412021103,[0x1648952761340,0x1659782561430,0x1657981652340,0x1b59786452310,0x1649857216430,0x1659786125430,0x1657985216340,0x1b57984625130,0x1b59785264310,0x1b57982546130]⟩) (.leaf ⟨[37,42,67,76,145,274,388,536],0x124a35bab1924938765a96485612875765343765400123021,[0x1ed9841076352,0x1f19481076325,0x1f57891052634,0x2318937065421,0x2427298154603,0x2398930765241,0x2407291853604]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,67,196],0,[0x839874632510,0x879867521430,0x889786532410,0x887986532410,0x8c9874653201,0x8c8974653201,0x8d9876543201,0x8d8976543201,0x8e9876543201,0x8c9874635210,0x8c8974635210,0x8d9876534210,0x8d8976534210,0x8e9876534210,0x8f9874365210,0x8f8974365210,0x909876354210,0x908976354210,0x919876354210,0x929873654210,0x939875643210]⟩) (.leaf ⟨[19,37,74,134,208,265,352,524,560],0x245b3b2981a7a5769283645986547654337654100131220,[0x2491375028694]⟩)) (.leaf ⟨[14,19,41,69,98,148,280,672],0x2a319b94a3186927754066483548365167528760502142130,[0x1ed9875643201,0x1f09875643210]⟩)) (.node (.leaf ⟨[21,26,35,70,137,224,268],0,[0x1449687504321,0x1479876524310,0x1339685713024,0x1489875634201,0x1339658710342,0x1489857632410,0x1499876543210,0x1909876453210,0x1919874653102,0x1919847651320]⟩) (.leaf ⟨[11,22,37,81,104,386,644,776],0x124ba12a40759863957860685283564376547651430213210,[0x20e8957206341,0x2109587214630,0x20f5987204361]⟩))) (.node (.node (.leaf ⟨[7,42,84,137,273,608],0x3210a3508b1973a2679846585b4606b75143b76245376543012210,[0xb09836725401,0xd14895617302,0xdb9832765401,0xfc9482756301,0xca9328764510,0xe36937582401,0x1095297648301,0xb09387652041,0xd14986571032,0xfc9847265031,0xdb9387256041,0xca9237846150,0x1095926784031,0xe36395728041,0xf85987610432,0x10c9382740561,0x10f7398561420,0x10c9837204651,0x10f7935816240,0x11c9538172640,0x11c9351827460,0x1209648753210]⟩) (.leaf ⟨[13,38,49,74,131,324,400,536],0x2b129b185a74a537603968365498425670547654110332210,[0x2079854176302,0x21c7985061423,0x2187948153620,0x21f8697254130,0x2218954761302]⟩)) (.node (.leaf ⟨[19,37,74,112,137,262,644],0x2035193a219b86a47b59827b8b461567543b5643765431000221,[0x14f9586732401,0x18c8975621430,0x1ce9587362410,0x1d18976251430,0x1d96548972310,0x1cf9548627310,0x1dc8596437210,0x18b9548167320,0x1c06478359021,0x1d89632875401,0x1dd9783546201]⟩) (.leaf ⟨[13,26,70,81,131,164,296,560,832],0x45ab32915189472a4663754796351835687265012043201,[]⟩))))))

private def subTree_6 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,224],0,[0xa9287165430,0xa2987165430,0xa9281765430,0xa2981765430,0xa9218765430,0xa2918765430,0xb6598743210,0xe9876351402,0xe9873651402,0xe9837651402,0xf9587642310,0xf5987642310,0xe9876315402,0xe9873615402,0xe9837615402,0xf9587624310,0xf5987624310,0x129487265301,0x124987265301,0x129482765301,0x124982765301,0x129428765301,0x124928765301,0x136598743210,0xe9876351042,0xe9873651042,0xe9837651042,0xf9587642130,0xf5987642130,0xe9876315042,0xe9873615042,0xe9837615042,0xf9587624130,0xf5987624130,0x129487265031,0x124987265031,0x129482765031,0x124982765031,0x129428765031,0x124928765031,0x136598743120,0x129487230651,0x124987230651,0x129482730651,0x124982730651,0x129428730651,0x124928730651,0x136598721430,0x129487203651,0x124987203651,0x129482703651,0x124982703651,0x129428703651,0x124928703651,0x136598712430,0x149876154320,0x149871654320,0x149817654320]⟩) (.leaf ⟨[7,26,41,81,100,162,276,584,896],0x2a13b2a4879186597143576683547654287654012303201,[]⟩)) (.leaf ⟨[25,42,52,67,133,324,642],0x1231a84b2a96a9875498b2355b7613b56467543765430021120,[0x1488923761540,0x18c5963871420,0x1ca9637851240,0x1df8967542310,0x1489832716450,0x1ca6973815420,0x18c9536817240,0x1df9876524130,0x1708932076541,0x1b06983075412,0x1b09638057142,0x1e69876354210]⟩)) (.node (.leaf ⟨[7,25,42,52,97,146,268],0,[0x1279876543210,0x1289867325410,0x1289687352140,0x1289678532104]⟩) (.leaf ⟨[21,26,35,100,134,265,584,896],0x3b4a14b27321768a925764936568534764158765401220301,[0x1ec9758216304,0x1f09678305421,0x1fa6987105432,0x20d9864705123,0x2188693702541]⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,73,112,386],0,[0x9f9876425031,0x9f9786425031,0xa07986524130,0xa19872564130,0xa19782564130,0xa27982564130,0xcf9876543210,0xcf9786543210,0x9f9874620531,0x9f9784620531,0xa07985621430,0xa19875261430,0xa19785261430,0xa27985261430,0xcf9875642310,0xcf9785642310,0xd59876425310,0xd59786425310,0xd69875236410,0xd69785236410,0xd69872534610,0xd69782534610]⟩) (.leaf ⟨[7,41,81,138,196,268,304,530,672,832],0x1ab2518a6295937845164826575634376544301302201,[]⟩)) (.leaf ⟨[19,28,37,74,112,134,265,896],0x402239ba19865a873854626954118745763543765410002231,[]⟩)) (.node (.leaf ⟨[7,25,42,82,161,196,772],0x1022b49833a98b8407a537169376546754280657765411022103,[0x1819872651403,0x1818972651403,0x1819827561430,0x1818927561430,0x1909876325410,0x1908976325410,0x1a09825716430,0x1a08925716430,0x1a09852176403,0x1a08952176403]⟩) (.leaf ⟨[21,41,88,100,131,262,522,896],0x4524a11a80792780891645537668254765433765430123210,[0x1f39867214350,0x1f69687024153,0x1f66987201453]⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,37,73,134,776],0x413613a4929b80a08b539827641827650b75634b7625437654801120,[0x3f9876352410,0x449873265410,0x4c9478265301,0x4c4978265301,0x5b9582764310,0x5b5982764310,0x3f9876532140,0x449873625140,0x4c9478625031,0x4c4978625031,0x5b9582674130,0x5b5982674130,0x4b9876321540,0x619846721530,0x619846271350,0x519873216540,0x659857426310,0x689587216430,0x685987216430,0x6d9843716520,0x718591723640,0x715891723640,0x729538726410,0x725938726410,0x6d9843176250,0x718591273460,0x715891273460,0x729538276140,0x725938276140,0x789621875430,0x786921875430]⟩) (.leaf ⟨[14,21,73,98,146,161,280,548,832],0x2412ab74ba593889a656852456734753637654013012120,[]⟩)) (.leaf ⟨[19,28,37,42,70,73,400,672],0x423ba492019386572875647016456803196573872601543120,[0x1e89876543210]⟩)) (.node (.leaf ⟨[14,21,41,82,131,292,584],0x43201ab018297353976a785649a6521874585640765340221103,[0x15a9867425310,0x1706897401352,0x16b9768534210,0x1717956823401,0x1728796521034,0x1739875462310,0x1748967451320,0x1759874653201,0x1769876543210]⟩) (.leaf ⟨[11,22,37,81,168,322,644,776],0x2a41528148793670a94065856238654675347615430213210,[0x2109487305621,0x2194978025163,0x2239367815402,0x22d6973182450]⟩))) (.node (.node (.leaf ⟨[7,25,42,84,224,385],0,[0x999836715402,0x9b9586724310,0xb48975614302,0x1019462857301,0x10b8971645302,0xf78927463501,0x1089867542310,0x999837651042,0x9b9587642130,0xb48976541032,0x1019468275031,0x10b8976154032,0xf78924736051,0x1089865724130,0x1019462830571,0x10b8971630452,0xf78927450631,0x1089867531420,0x1019468203751,0x10b8976103542,0xf78924705361,0x1089865713240,0x1199847163520,0x1199841736250]⟩) (.leaf ⟨[11,22,37,81,168,194,268,560],0x2ab0123079ba18937559466854286450753641765403213210,[0x2119876534210,0x2129867453210]⟩)) (.node (.leaf ⟨[14,21,41,194,336,416,515],0x4b0a313289b681470a5761974653682754327654765403021210,[0x19c9872165043,0x1434968375120,0x1844973865012,0x1864938675102,0x18f4397865021,0x19c9827610543,0x1434986731520,0x1864983761502,0x1844937680512,0x18f4379680521,0x1b64798216530,0x1c24836917502,0x1c24863195702]⟩) (.leaf ⟨[26,44,49,67,133,324,642,776],0x12412b8ba93a9574163827498653675756348765430012021,[0x1fb8924716530,0x21e3782905614,0x2397419805623,0x1fb9842176350,0x2394791085263,0x21e7328095164]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,35,74,145],0,[0x359875364102,0x359857346120,0x399687354210,0x396987354210,0x3a9865743021,0x3b9875643102,0x3b8975643102,0x3b9857634120,0x3b8957634120,0x3c9876543210,0x349876432510,0x3d9876531420,0x3d8976531420,0x3a9857362410,0x3b9786452301,0x3b7986452301,0x3e9857642310,0x3e8957642310,0x3f9876542301,0x3a9875326401,0x3b9768425310,0x3b7968425310,0x3e9875624301,0x3e8975624301,0x3f9867524310,0x409876543210,0x419876543201,0x418976543201,0x419867534210,0x418967534210,0x429876543210,0x439865743210,0x438965743210,0x449875643201,0x449857634210]⟩) (.leaf ⟨[19,37,70,73,138,176,276,296,704],0x21149436ab7ba3589419285687543765476528003213210,[]⟩)) (.leaf ⟨[25,42,82,161,196,261,518],0x20b5424a181983b8407a15736937a64865427065376543102210,[0x1b19681750432,0x1855982761304,0x1859528671340,0x1b16918570423,0x1e65498760321,0x1859678025431,0x1856987205413,0x19e9506718342,0x1d56915807324,0x1e54586907123,0x1d59651087342,0x19e5960178324,0x1e55468097132,0x1a84561879023,0x1a85416789032]⟩)) (.node (.leaf ⟨[13,22,42,49,67,388,704],0x5133a4b2298019287a6805394276514876570564876530114320,[0x1268974632510,0x1309857610432,0x1319687510432,0x1326987521430,0x13d9784561302,0x1429687543201,0x13d9784516320,0x1429687534210,0x1409784256310,0x1439687354210]⟩) (.leaf ⟨[25,35,44,70,146,200,261,784],0x12213ba9a598ba87148935537698654673547654203021201,[0x1f19683174052,0x21c9875460213,0x1fd9658073241,0x2269857260413]⟩))) (.node (.node (.leaf ⟨[25,35,69,134,266,532],0x3021a35198a980690b72324b7568b741567543b564376543120210,[0xbc9785461320,0xbd9758462301,0xce6798451320,0xef9854761320,0xf26984752130,0xf36748951023,0xbc7984516230,0xef8957416230,0xf29687425310,0xbd7954826031,0xce7694815230,0xf37649815203,0xf49854376210,0xf59685473210,0xf56984537120,0xe89658473201,0xf66948537021,0xf77698543210,0xf69645873201,0xe86954837021,0xf76795834120,0xf87659843102]⟩) (.leaf ⟨[19,37,42,70,88,137,148,800],0x122198baab89083653a984456754760674517654202313210,[0x2059856704321,0x2058956704321]⟩)) (.node (.leaf ⟨[11,21,44,82,97,386,644],0x412209b30b487a18749a35606973514386587654765420132210,[0x15c9856710432,0x15d9785601432,0x15d7986510342,0x1609851670432,0x1619782561430,0x1637982561340,0x1b57896451230,0x1608956107342,0x1639785216430,0x1617985216340,0x1b58794615320,0x1b67986254130,0x1b69782645310]⟩) (.leaf ⟨[37,42,70,73,145,274,388,536],0x2044b1ba910874a37625396498508165467357652423013210,[0x1ee9840176352,0x1ee9481076325,0x1f27891052634,0x22f7928153460,0x2377298154306,0x2377921854360,0x22f7291853406]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,67,388],0,[0x849875631420,0x889867510432,0x889687510432,0x896987521430,0x8d9876452301,0x8d9786452301,0x8e7986452301,0x949867543201,0x949687543201,0x8d9876425310,0x8d9786425310,0x8e7986425310,0x949867534210,0x949687534210,0x909876245310,0x909786245310,0x917986245310,0x959867354210,0x959687354210,0x969876543210,0x969786543210]⟩) (.leaf ⟨[7,41,81,138,164,274,324,536,608],0x1ba2854960308027a5169367672458416576345401332210,[0x24a9876543210]⟩)) (.leaf ⟨[22,25,35,69,112,138,268,896],0x3125b9aa093169823216878456048765763450746501242130,[]⟩)) (.node (.leaf ⟨[22,25,35,69,138,268,608],0x21b0a2b1985937a3769576412804653865467354765400122130,[0x1349867513402,0x1459687504231,0x1459865704321,0x1349685713042,0x1369658740213,0x14b8957623401,0x14b8596723041,0x1919768452301,0x1919674852031,0x1929876543102]⟩) (.leaf ⟨[22,25,35,69,104,386,644,776],0x14b200ab418793875a95632482668415376547605432103210,[0x20c9857206431,0x20b9587104632,0x20d5897203461,0x20c8952706341,0x20d8592703641,0x20b5981704362]⟩))) (.node (.node (.leaf ⟨[14,35,84,137,273,608],0x12453940313a78a2b789b6598165346b7254b76892376543002110,[0xc09837624501,0xf54896517302,0xdf8931674502,0x1038391647502,0xcb9428763510,0xe05927483601,0x1084297358601,0xfd8946175032,0x1028396157042,0x11b9428763150,0x11d5937682041,0x1196395728041,0xb19876310542,0xf75986710342,0xb49487261530,0x10b9382740561,0x1107398461520,0xd29837215640,0x1174928613750,0xe09328165740,0x11d9231845670,0x1218429561730]⟩) (.leaf ⟨[14,21,41,82,131,292,584,896],0x12b42b43a87a97109037658365468425765140765401332210,[0x20a9768325140,0x21c6897301254,0x2209865372410]⟩)) (.node (.leaf ⟨[21,38,73,112,138,259,644],0x23518a233a1b71947698b258b765467453b5643765430010221,[0x1819586731420,0x1b05976810243,0x1969586372401,0x1d45967180234,0x1b46457892301,0x1d09548627301,0x1de6487539120,0x18a9548167302,0x1dc6478359102,0x1d59632875410,0x1df9783546210]⟩) (.leaf ⟨[14,25,69,98,131,148,296,560,832],0x2415b1a20a07946396573854685138679207645302431210,[]⟩))))))

private def subTree_7 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,56,448],0,[0x109872651430,0x109827651430,0x109287651430,0x132987651430,0x109872615430,0x109827615430,0x109287615430,0x132987615430,0x109872165430,0x109827165430,0x109287165430,0x132987165430,0x132651987430,0x132615987430,0x132165987430,0x109872651403,0x109827651403,0x109287651403,0x132987651403,0x109872615403,0x109827615403,0x109287615403,0x132987615403,0x109872165403,0x109827165403,0x109287165403,0x132987165403,0x132651987403,0x132615987403,0x132165987403,0x109872651043,0x109827651043,0x109287651043,0x132987651043,0x109872615043,0x109827615043,0x109287615043,0x132987615043,0x109872165043,0x109827165043,0x109287165043,0x132987165043,0x132651987043,0x132615987043,0x132165987043,0x132651430987,0x132615430987,0x132165430987,0x132651403987,0x132615403987,0x132165403987,0x132651043987,0x132615043987,0x132165043987]⟩) (.leaf ⟨[11,37,50,76,81,134,280,416,704],0x213b9b21a6a935584693854657418765476524010332201,[]⟩)) (.leaf ⟨[21,38,73,112,131,266,896],0x21133a589b292476a986587b9546b75431b5643765430211002,[0x1499847653120,0x1cb8965742130,0x1629842657031,0x1a09483765021,0x1a57982546031,0x1719845721630,0x1b47984621530,0x1509845371602,0x1d98795261403]⟩)) (.node (.leaf ⟨[19,28,37,42,70,137,208],0,[0x1299876543102,0x1298976543102,0x1299867541320,0x1298967541320,0x12a9876543210,0x12b9875624103,0x12b9857621430]⟩) (.leaf ⟨[13,22,74,97,145,162,280,548],0x124021ab84ba79593889a15685245673475363765403102021,[0x2259835724610,0x1fe8943276510,0x2269876543201,0x2269867534210]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,88,161,322],0,[0x8d9847562031,0x9f9486751023,0xa67986541032,0xbb9853467021,0xcd8792654103,0xbe9548367021,0xc38967345120,0xd09785643201,0xa59486271503,0xb18976251430,0xd79685472301,0xd88967452310,0xd99785632401,0xb89587216403,0xba8976215430,0xda9876514320,0xdb9876524310,0xdc9785623401,0xce9873265401,0xd19786254301,0xdd9872643510,0xde9876354210]⟩) (.leaf ⟨[7,25,97,138,164,274,324,552,592,896],0x3a6201a096914620584734527678156573645401332210,[]⟩)) (.leaf ⟨[13,22,35,74,145,224,280,548],0x32b0a1b283579869718745a536494652816547654302100231,[0x1f99876543201,0x1f99867534210]⟩)) (.node (.leaf ⟨[13,19,42,84,161,194,772],0x10240b4a2ab938a7919638506387154396578564276541032210,[0x12b9847621530,0x16d9876510432,0x16d8976510432,0x1a19872650413,0x1a18972650413,0x1919837561420,0x1918937561420,0x14f9867215430,0x14f8967215430,0x16f9825617430,0x16f8925617430,0x1829853267401,0x1828953267401]⟩) (.leaf ⟨[7,41,74,100,145,274,388,536],0x8b4293a4a1608295801476537698254671547635401323210,[0x2369867543210,0x2379687532410,0x2379756823410,0x2369685743201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,26,44,193,769],0x52a30a189683294072b1958b7682b4650b76543b7654137654310102,[0x4f9864375201,0x4f9846375201,0x4f6498375201,0x4f4698375201,0x497362985401,0x493762985401,0x497326985401,0x493726985401,0x4f9864735021,0x4f9846735021,0x4f6498735021,0x4f4698735021,0x497362895041,0x493762895041,0x497326895041,0x493726895041,0x779584761320,0x775984761320,0x779548761320,0x775948761320,0x799876543210,0x799867543210,0x797698543210,0x796798543210,0x788473926510,0x784873926510,0x788437926510,0x784837926510,0x788473296150,0x784873296150,0x788437296150,0x784837296150]⟩) (.leaf ⟨[21,42,70,73,131,176,280,548,832],0x13b4a2979a4685329855176376548562476514023132100,[]⟩)) (.leaf ⟨[7,25,42,52,97,146,268,448],0,[]⟩)) (.node (.leaf ⟨[13,22,35,81,138,296,580],0x20b1a2b1a9307853876a93654984516754285634765401022103,[0x1599867423501,0x15e7986415230,0x1719768532401,0x16d7965834210,0x1777895624130,0x16a9875362410,0x1778967453201,0x1789874652310,0x1799876542301]⟩) (.leaf ⟨[11,22,37,104,145,322,644,776],0x12ab4421905803987a94065586285634376547615430231210,[0x2029587134602,0x1f64978305261,0x2246873915402,0x2249528073461]⟩))) (.node (.node (.leaf ⟨[7,25,42,84,224,769],0x5134a3028a98392b68179b56841752b57643b76542376543010021,[0xb29856714302,0x9c8596714302,0x9c5896714302,0x1038692745301,0x1036892745301,0x1099867542301,0x1098967542301,0xb29857641032,0x9c8597641032,0x9c5897641032,0x1038697254031,0x1036897254031,0x1099865724031,0x1098965724031,0x1038692730451,0x1036892730451,0x1099867530421,0x1098967530421,0x1038697203541,0x1036897203541,0x1099865703241,0x1098965703241]⟩) (.leaf ⟨[14,19,37,73,162,324,400,536],0x2104b3b195a82a946093658576138754765240765420133210,[0x2117894561230,0x2139687453201,0x2138965740321]⟩)) (.node (.leaf ⟨[19,37,73,112,134,266,524],0xb240a351a940187a572012876934653856487654765430123210,[0x1be9867524310,0x1bf8967524130,0x1bf8695721430,0x1bf9867254310,0x1be8967254130,0x1bf6895271340,0x1bf9682753410,0x1bf6982573140,0x1be8692751430,0x1c59876543210]⟩) (.leaf ⟨[19,37,74,140,276,386,552,577],0x12b50439a1752a67094863569413876876457632543120210,[0x20f7891234560,0x20f8729315046,0x20f8713926405,0x22c4719806325,0x20f7832190654,0x22c7481093562]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,386],0,[0x369875634120,0x3b9857634012,0x3b9587634012,0x3c6987534120,0x3e9854673021,0x3e9584673021,0x3f7984563120,0x459847653102,0x459487653102,0x369876531420,0x3b9856730412,0x3b9586730412,0x3c6985731420,0x3e9856470321,0x3e9586470321,0x3f7985461320,0x459846751302,0x459486751302,0x469876543210,0x479867435210,0x479687435210,0x487986543210,0x479864732510,0x479684732510,0x487985642310,0x499857643201,0x499587643201,0x4a9865473210,0x4a9685473210,0x4b7985463210,0x4c9857463210,0x4c9587463210,0x4c9854762310,0x4c9584762310]⟩) (.leaf ⟨[13,22,74,97,131,176,280,292,704],0x1029a1285307a39598664715473658560476542423031210,[]⟩)) (.leaf ⟨[13,22,97,168,336,386,515],0x2134aa291a83596795b61b852648b7654367543765430100221,[0x1af9287165043,0x1864967285031,0x1d39821765043,0x19f4692857031,0x19f4829675013,0x1864276958013,0x1e15987631420,0x18f4982571630,0x1e44369871502,0x1e44896317520,0x18f4528917603,0x1e34165078932,0x1e24610587932]⟩)) (.node (.leaf ⟨[7,25,42,84,97,140,274],0,[0x1449876542310,0x1459876541230,0x1459786523410,0x1449785624130,0x1459875632140,0x1459785614320,0x1469876532104]⟩) (.leaf ⟨[37,42,70,81,137,146,268,784],0x12214b9a5a783938754a96684158652475363765403102021,[0x2059821076543,0x1f19682073154,0x21c8973265410,0x1f19628071345,0x21c8937264501,0x1ff9710865423,0x2028923764510]⟩))) (.node (.node (.leaf ⟨[11,21,38,56,193,322],0,[0x8c9874651032,0x8d9867541032,0x8d9687451023,0x947986541032,0xec9873654210,0xf09543876210,0xf49876543210,0xf49786453201,0xcc9873652410,0xf99864752310,0xfa9876542310,0xfa9786452301,0xf29873624510,0xfb9876523410,0xfc9876523410,0xfd9786524301,0xf29783264501,0xfb9786253401,0xfd9876254310,0xfc9786253401,0xfe9873654210]⟩) (.leaf ⟨[7,26,41,81,100,162,276,584],0x23103a1029ba78587649870945667453856427651402313210,[0x2069876543210]⟩)) (.node (.leaf ⟨[7,25,97,138,164,274,324],0,[0x1949587463210,0x1ac9857463210,0x1af9874653210,0x19c9467853201,0x1af9786435210,0x1949854736210,0x1ac9584736210,0x19c9648735201,0x19c9465378021,0x19c9643587021,0x1be9438675102]⟩) (.leaf ⟨[37,42,70,81,137,274,388,536],0x201b421baa59635387649a4269513875487657653430120201,[0x1f79841076352,0x1f79480167325,0x2277981054623,0x2217938062451,0x2397298154306,0x2397921845360,0x2217390826415]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,67,448],0,[0x849874365210,0x8a9867254130,0x8a9687254130,0x8b7986354210,0x927983654210,0x968976543210,0x968796543210,0x849874632510,0x8a9867521430,0x8a9687521430,0x8b7986532410,0x927983562410,0x968976452310,0x968796452310,0x927983426510,0x968976325410,0x968796325410,0x927983245610,0x968976234510,0x968796234510]⟩) (.leaf ⟨[19,37,74,134,176,265,336,524,608],0x25b1a8a16030709698184526437656734576245402332110,[0x24b9678524310]⟩)) (.leaf ⟨[11,21,76,82,134,161,296,560],0x233b4b1851a980a9492768463567503761254876501243210,[0x1f19843765012,0x1f18943756102,0x1f29876543102,0x1f39867543210]⟩)) (.node (.leaf ⟨[19,28,37,74,134,265,608],0x432b1a10982b37a3769a14562097456840587654765340221130,[0x1359867514023,0x1359687512340,0x1359865713204,0x1359685710432,0x1469567842310,0x14a8957624103,0x14a8596721430,0x1909768453120,0x1909674851302,0x1939768543210]⟩) (.leaf ⟨[11,22,37,104,194,273,644,776],0x2412b599a6851873a97416836538654673547652401302021,[0x21c9857126403,0x21d4789205361,0x2315872906413,0x2359258073461]⟩))) (.node (.node (.leaf ⟨[13,50,70,138,273,545],0x103328a04b9ab035971685672b8165342b75643675476543212100,[0xbd9847615023,0xbd4798506132,0xbd8947165023,0xbd7498056132,0xe59548763012,0xe55948673012,0xe14398657120,0xbd9874610523,0xbd4789501632,0xbd8974160523,0xbd7489051632,0xe59584760312,0xe55984670312,0xe14389651720,0xe19843716502,0xe54895307621,0xe54859306721,0xe18943176502,0xe58495037621,0xe58459036721,0x1199765843201,0x1197965483201,0x1196597328410,0x1196579324810]⟩) (.leaf ⟨[14,19,37,73,162,336,388,536],0x2104b35a9a1820947693656754138754856247658021033210,[0x2187985341620,0x2229678453201,0x2228965731420]⟩)) (.node (.leaf ⟨[25,35,74,148,224,261,518],0x5140382a3731b6927aa92546b891658b54367453765480201210,[0x1759586271430,0x1525986271403,0x1d59527860341,0x1d85927860314,0x1d25498762310,0x1999568217340,0x1d05978106423,0x1b19572806341,0x1d76982715403,0x1a55479826031,0x1da5498376210,0x1df4593786201,0x1c35439768021]⟩) (.leaf ⟨[13,19,42,84,97,134,280,416,704],0x401329a39b75a81976428654854626754176354210003321,[]⟩))))))

private def subTree_8 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73],0,[0x159875364210,0x169867354210,0x169687354210,0x166987354210,0x169863752410,0x169683752410,0x166983752410,0x179876543210,0x178976543210,0x178796543210,0x159875634120,0x169867534120,0x169687534120,0x166987534120,0x169863572140,0x169683572140,0x166983572140,0x179876453120,0x178976453120,0x178796453120,0x159876531420,0x169865731420,0x169685731420,0x166985731420,0x169865371240,0x169685371240,0x166985371240,0x179874651320,0x178974651320,0x178794651320,0x189876425310,0x199876543210,0x199786543210,0x197986543210,0x199875642310,0x199785642310,0x197985642310,0x1a9876543210,0x1a8976543210,0x1a8796543210,0x199875462130,0x199785462130,0x197985462130,0x1a9876453120,0x1a8976453120,0x1a8796453120,0x1a9874651320,0x1a8974651320,0x1a8794651320,0x1b9876543210]⟩) (.leaf ⟨[13,42,49,67,84,134,280,416,704],0x120a213a0976395548648752953648765076541403213210,[]⟩)) (.leaf ⟨[11,21,38,152,224,321,770],0x501a423973a892b6894165b865241b7865367543765432010021,[0x14e9873652041,0x14a9487652130,0x1764689752013,0x1d24593678021,0x1ca9326758041,0x1df6839745012,0x1889486270531,0x1b74879261503,0x1da4572960831,0x1d09386217540,0x1e45789216403,0x1df5482916730]⟩)) (.node (.leaf ⟨[21,26,38,41,67,140,336],0,[0x1299876452310,0x12c9876543210,0x12d9867451230,0x12e8967451230,0x12f9786524310,0x1309875643210,0x1319876543210]⟩) (.leaf ⟨[11,21,44,82,162,324,385,536],0x201b32149ab836a47559461956723875876547654330120021,[0x2277985410236,0x2289687530241,0x2289865703421]⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,73,176,770],0xb024391b210a985a98689375258674138756246754376504103120,[0x8e9874625031,0xa48579426031,0xa45879426031,0xc29874563120,0xbf8594673021,0xbf5894673021,0xd09758346021,0xd07958346021,0xa68597630421,0xa65897630421,0xb98597261430,0xb95897261430,0xd29768541320,0xd27968541320,0xd89785623410,0xd87985623410,0xdf9785164320,0xdf7985164320,0xe09876543210,0xe08976543210]⟩) (.leaf ⟨[7,25,97,138,196,274,292,552,592,896],0x233a12b47a17956469157653487625487654102003321,[]⟩)) (.leaf ⟨[14,25,37,67,146,224,276,552],0x3221a4b985a73a37194656845295634875647615a00120231,[0x1fa9876542310,0x1fb9867534210]⟩)) (.node (.leaf ⟨[7,25,42,82,161,324,644],0x2a529b983186a40371837569376456754285640765141022103,[0x1649843760521,0x1837983651402,0x1839738561420,0x18e9876542310,0x1919786325401,0x1917968235410,0x1a29837615420,0x1a69785624301,0x1a28973165402,0x1a67958264310]⟩) (.leaf ⟨[13,35,74,100,145,274,388,536],0x3b427b141a98628157a476936546725856347653400123201,[0x2389867243510,0x2399687432510,0x2398965730421,0x2377594821603]⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,37,74,140,769],0x50331a4196a903905827186b723b2846527b6548b756437654320110,[0x457398654102,0x453798654102,0x619837265401,0x4c7398265410,0x4c3798265410,0x627328964501,0x623728964501,0x619873625041,0x4c7389625140,0x4c3789625140,0x627382694051,0x623782694051,0x6b9876320541,0x6e7496821530,0x6e4796821530,0x6e7469281350,0x6e4769281350,0x709874216530,0x709847126350,0x537398216540,0x533798216540,0x799853724610,0x727493815620,0x724793815620,0x767329816450,0x763729816450,0x799835274160,0x767392186540,0x763792186540,0x727439185260,0x724739185260,0x7a9632871540,0x7a6932871540]⟩) (.leaf ⟨[14,19,37,152,196,304,322,521,608],0x2b129ba47a3895518698452357646753476514130320021,[0x2468964572013]⟩)) (.leaf ⟨[19,28,37,42,70,137,304,704],0x3025b3a474a221967754366851319865967828764510004321,[]⟩)) (.node (.leaf ⟨[7,41,50,74,145,268,532],0x92ab23a019319085684378576637547465208564176540122103,[0x15c9876243510,0x15e9786251403,0x1667986134502,0x1669768143520,0x15e7968215430,0x1707698154032,0x17a9786542301,0x17a7968524310,0x17b8796542103,0x17b7869524130]⟩) (.leaf ⟨[21,41,50,67,134,328,648,772],0x4b126a8a17359870628147593686425750643765432012310,[0x1f59843715602,0x2045892706431,0x2227429816035,0x20e9843075612,0x2225891073642,0x2247419082635]⟩))) (.node (.node (.leaf ⟨[11,21,38,193,280,608],0x20445213893aba97681976598b2546b71543b768423765a3100021,[0x9a9873625401,0x9c9847625310,0xb34897516302,0xf59582764301,0x1049638754210,0x1074925687301,0x1127598643201,0x9a9873652041,0x9c9847652130,0xb34897561032,0xf59582746031,0x1049638745120,0x1074925678031,0x1127598634021,0x1029847261530,0x10a5924781630,0x1029847216350,0x10a5924718360,0x1199748165320,0x11a9865742310]⟩) (.leaf ⟨[14,19,37,73,148,296,578,896],0x13442a85a81039762987056752495164863547065402133210,[0x2067985623410,0x2126987435210,0x2128693741520,0x2129864372150]⟩)) (.node (.leaf ⟨[19,37,73,112,138,262,644],0x14bb086230a14829765a42179357063865487654763540213210,[0x16f9586732410,0x17f7985621430,0x1a09586371420,0x1a27985261430,0x1c66459873201,0x19c9538716402,0x1c08596437210,0x19d9548167302,0x1c17596348120,0x1b39632875401,0x1c39783546210]⟩) (.leaf ⟨[19,28,37,42,70,73,400,672,832],0x45a39b5123a0679746528740036578127676314012543210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,84,97],0,[0x3a9875624310,0x3a9785624310,0x3a7985624310,0x3a9872456310,0x3a9782456310,0x3a7982456310,0x469876352410,0x468976352410,0x468796352410,0x3a9876542130,0x3a9786542130,0x3a7986542130,0x3a9874265130,0x3a9784265130,0x3a7984265130,0x469873625140,0x468973625140,0x468793625140,0x3a9872431560,0x3a9782431560,0x3a7982431560,0x469876341520,0x468976341520,0x468796341520,0x3a9874213650,0x3a9784213650,0x3a7984213650,0x469873614250,0x468973614250,0x468793614250,0x469874163520,0x468974163520,0x468794163520,0x469871436250,0x468971436250,0x468791436250,0x4d9876453210]⟩) (.leaf ⟨[21,35,70,73,146,168,268,560,832],0x1b234198ba63975a4619275683548765476542021033210,[]⟩)) (.leaf ⟨[13,22,42,49,193,322,896],0x3b1ab4a94510687259806931765468735248653726542013210,[0x13f9872165043,0x1409847165032,0x1409487156023,0x1437986154032,0x1c67981654032,0x13f9872610543,0x1409847610532,0x1409487510623,0x1437986510432,0x1c67981560432,0x1c67981406532,0x1c67981045632]⟩)) (.node (.leaf ⟨[21,26,35,70,137,268,560],0x3b102a14292b9875a73695461a9452683548765a765340100132,[0x1479876524310,0x1489786534102,0x1489768531420,0x1499567841032,0x14a8976524310,0x14b8796524103,0x14b8769521430]⟩) (.leaf ⟨[21,42,70,73,131,176,280,548],0x20b109ba42a938093758564517638654675427615423132100,[0x1fd9842753610,0x1fd8942576301,0x2279876543210,0x22b8967325410]⟩))) (.node (.node (.leaf ⟨[7,28,41,82,162,321],0,[0x979874365021,0x999587264130,0xb17986254013,0x999852746103,0xb17892645031,0xff9674385210,0x1008967453201,0x1008694735210,0xee9873561402,0xef8792651430,0x1019867452310,0x1029876452301,0x1039785642310,0xee9785316420,0xef8976215403,0x1019684725301,0x1039876524301,0x1029784625310,0xed9873265410,0xf59783265410,0xf59872356401,0x1049873265410]⟩) (.leaf ⟨[19,37,42,73,84,134,280,416],0,[0x2079876534210,0x2089786521430]⟩)) (.node (.leaf ⟨[7,26,41,81,164,324,642],0x322145b31a97b8592a978646387259765485643761540013012,[0x1989853761420,0x1996983751420,0x1ad9748560231,0x1b77968542310,0x19b9786215340,0x1966978125430,0x1b09745806231,0x1b87695824310,0x1bf8964175320,0x1c08957264130]⟩) (.leaf ⟨[37,42,76,81,131,274,388,536],0x2044521b9ba173a38964694291653875876547653430120201,[0x1f79832076451,0x1fd9481076253,0x2107980142653,0x2289738065421,0x2408379064512,0x2357921846350,0x22c7291803654]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,22,42,49,67,896],0x61354b2a521301a9484a9780984617529837653078687625043210,[0x859874365210,0x8b9867154032,0x8b9687154032,0x8b6987154032,0x939875643210,0x939785643210,0x937985643210,0x859874632510,0x8b9867510432,0x8b9687510432,0x8b6987510432,0x939875462310,0x939785462310,0x937985462310,0x939875326410,0x939785326410,0x937985326410,0x939875234610,0x939785234610,0x937985234610]⟩) (.leaf ⟨[7,41,81,138,164,274,352,536,580],0x2a3945198486b25a4769563672548635473654100132210,[0x24b8629741503]⟩)) (.leaf ⟨[14,21,41,50,67,196,392,784],0x132b3ab490578a940129766483548765761250765301243210,[0x1f19784265301,0x1f48974365201,0x1f59857463201]⟩)) (.node (.leaf ⟨[21,26,38,73,161,194,268],0,[0x1559872106543,0x1399678213054,0x1708967435210,0x1399672810345,0x1708964732501,0x14c9657802143,0x1879857624310,0x1509875641032,0x1949872461350,0x1959873562410,0x1969876452031,0x1969874650213,0x1979847653210]⟩) (.leaf ⟨[11,22,37,104,196,273,642,776],0x14b14283a87a3706290765985485643675247651423301210,[0x2129857126043,0x2275798314620,0x22f3786915402,0x2349367182450]⟩))) (.node (.node (.leaf ⟨[28,35,70,137,273,608],0x143340a08b0a73691798165382b9652b7654b76524376543221100,[0xc19387641502,0xe84986571302,0xc19837614502,0xe84896517302,0xe29328754610,0xea4925386701,0xea4295368701,0xdc8936175042,0xdc8396157042,0x1189538742160,0x11e5926784031,0x11e5296748031,0xc59387241650,0xe59382740561,0xe65398720461,0xc59837214650,0xe59832704561,0xe65938702461,0xe39328165740,0x1199321865740,0x11a8429631750]⟩) (.leaf ⟨[13,42,49,67,134,324,400,536],0x2bb271385a47a953609166845237645850647615430123210,[0x2089853176402,0x20c7984162530,0x2197958041632,0x2227698240531,0x2229853764102]⟩)) (.node (.leaf ⟨[28,35,73,146,224,261,518],0x20b1a8b140a02469575836719375623576476354876541232100,[0x1839586271340,0x1ad5986170423,0x1b29527860341,0x1d66928751304,0x1a35497862031,0x1ad9568107432,0x1835968217304,0x1d69682715340,0x1b25972806314,0x1a34579826013,0x1db5498376210,0x1dd5493786120,0x1dd4539768102]⟩) (.leaf ⟨[7,25,42,84,97,140,274,672,832],0x4b133a8a959278196558641257646752476354210003321,[]⟩))))))

private def subTree_9 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,38,193],0,[0x169874625310,0x169847625310,0x179687534201,0x176987534201,0x1c9873654210,0x1c8973654210,0x1c9837654210,0x1c8937654210,0x1d9876543210,0x169874652130,0x169847652130,0x179687543021,0x176987543021,0x1c9873645120,0x1c8973645120,0x1c9837645120,0x1c8937645120,0x1d9876534120,0x1e9876542310,0x199863721540,0x199836721540,0x1f9687542310,0x1f6987542310,0x209875362410,0x209857362410,0x219687453210,0x216987453210,0x229864752310,0x228964752310,0x229846752310,0x228946752310,0x239876543210,0x209875326140,0x209857326140,0x219687435120,0x216987435120,0x229864725130,0x228964725130,0x229846725130,0x228946725130,0x239876534120,0x249874365210,0x248974365210,0x249847365210,0x248947365210,0x259876354210,0x269863754210,0x269836754210]⟩) (.leaf ⟨[7,41,50,76,81,138,276,672,832],0x2a1301a20979385547645670683548756176254401332210,[]⟩)) (.leaf ⟨[11,22,37,152,224,321,770],0x45132ab8398a82791a675b275648b1465367543769430210021,[0x16b9873652041,0x14b9487652031,0x1534689752013,0x1ae5493687120,0x1c89326578041,0x1dd6839745012,0x1749375281640,0x1de5789261430,0x1db5472691830,0x1ad9386127540,0x1e36879315402,0x1e65483926701]⟩)) (.node (.leaf ⟨[19,28,37,42,70,137,784],0x61351b243a824039a287957610a9852457680765476930114032,[0x12a9876453120,0x12f9786253104,0x12f7986253104,0x12f9768251340,0x12f7968251340,0x1329876543210,0x1328976543210]⟩) (.leaf ⟨[19,41,52,69,134,200,266,784],0x3b1429a84297b18356a83b637595164876547625402103201,[0x2159783164250,0x21a8973265140,0x2259738165204,0x2279857264130]⟩))) (.node (.node (.node (.leaf ⟨[13,19,70,138,289,560],0x124a2340195a902638795673798465138576240675487654013120,[0x949857634012,0xa79487625130,0xbd9857364021,0xc19548763120,0xc56948753102,0xd36398547120,0x949875630412,0xa79478621530,0xbd9875360421,0xc19584761320,0xc56984751302,0xd36389541720,0xd59864725301,0xd99583726410,0xd99538724610,0xe19865274301,0xe29654873201,0xe37965843201,0xe47695438210,0xe47659432810]⟩) (.leaf ⟨[7,41,81,138,164,280,322,532,704,800],0x4b54617a3ba4395695362865487654765342011032210,[]⟩)) (.leaf ⟨[21,26,35,70,137,224,268,784],0x32412a965978a387945261846585634671547653402100231,[]⟩)) (.node (.leaf ⟨[13,26,49,67,162,324,644],0xb0a4032596493512879641701387654386587564726541201320,[0x1309874361520,0x1909687251430,0x1916978250431,0x15e9843760512,0x1776983750421,0x1a49837650412,0x1a78695741320,0x13b9843607512,0x1527983615420,0x1859837526401,0x18f9786524310,0x17f8973156420,0x1a89876245310]⟩) (.leaf ⟨[7,41,74,145,196,274,292,536],0x10a328a837297567b24936584655b643b59437654321001102,[0x2337894360521,0x2387958231640,0x2387592831604,0x2337438906521]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,42,52,448],0,[0x379876154320,0x379867154320,0x379687154320,0x386987154320,0x657986543210,0x657968543210,0x657698543210,0x379876514302,0x379867514302,0x379687514302,0x386987514302,0x657986453201,0x657968453201,0x657698453201,0x379876541032,0x379867541032,0x379687541032,0x386987541032,0x657986435021,0x657968435021,0x657698435021,0x657986420531,0x657968420531,0x657698420531,0x657986402351,0x657968402351,0x657698402351,0x657986042315,0x657968042315,0x657698042315]⟩) (.leaf ⟨[19,37,74,134,152,265,352,560,580],0x12b4721894b7a369a258945685417653437658301030221,[0x2469578413620]⟩)) (.leaf ⟨[21,26,38,41,67,140,208,352],0,[0x1e99876543210]⟩)) (.node (.leaf ⟨[11,21,50,97,134,268,584],0x52bb2aa019913863807893456746523675408564176540122103,[0x1609874625310,0x16c9785614320,0x15f9658734102,0x1678967524301,0x1728697512340,0x17c9768354201,0x17d8967254310,0x17e8796251430,0x17f9874653120,0x1809876543021]⟩) (.leaf ⟨[19,41,74,100,133,262,400,536],0x2a420b9451983a35769462856018754761543765431320210,[0x22e8967241530,0x22f9687542310,0x22f9865742301,0x22e8692741503]⟩))) (.node (.node (.leaf ⟨[13,22,42,81,161,194],0,[0x9d9862175043,0xb89867354210,0xb88967354210,0xb89852746310,0xb88952746310,0xee9837654210,0xee8937654210,0x1119876543210,0x9d9826710543,0xb89876532410,0xb88976532410,0xee9873562410,0xee8973562410,0xb89825473610,0xb88925473610,0x1119867452310,0xee9864327510,0xee8964327510,0xb89834627510,0xb88934627510,0x1119853726410,0xb89843265710,0xb88943265710,0x1119835274610,0x1119842637510,0x1119824365710]⟩) (.leaf ⟨[11,21,76,97,134,176,274,296],0,[0x2149873651240,0x2159876542130,0x2169786351240,0x2179768504312]⟩)) (.node (.leaf ⟨[19,37,73,112,134,266,896],0xb24b31196782a95684127a38506987605467354765340123210,[0x1369876542130,0x1c59876543210,0x16d9487526013,0x1807985426031,0x1a19483675021,0x1a37982456130,0x16d9845720613,0x1807894520631,0x1a19846370521,0x1a37894251630]⟩) (.leaf ⟨[21,26,38,41,67,140,208,352,896],0x233994ba951868547368025476517654012765102334210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,176],0,[0x359874265310,0x3b9678245301,0x3b6978245301,0x409863752410,0x419784652310,0x417984652310,0x479867435210,0x478967435210,0x489876543210,0x359874625130,0x3b9678425031,0x3b6978425031,0x409863572140,0x419784562130,0x417984562130,0x479867345120,0x478967345120,0x489876453120,0x3e9786521430,0x3e7986521430,0x3e9786251340,0x3e7986251340,0x4a9867541320,0x4a8967541320,0x4b9876541320,0x4e9876514320,0x4e8976514320,0x4f9867415320,0x4e9876154230,0x4e8976154230,0x4f9867145230,0x509876543210,0x508976543210,0x519876543210,0x529867435210]⟩) (.leaf ⟨[11,21,70,104,146,161,268,560,832],0x123b2ab109063a7896564852087457651447653403231210,[]⟩)) (.leaf ⟨[14,37,73,146,224,273,770],0x1035a289b3981a2b395746b4176538b645726754765432001210,[0x14f9873615042,0x1a54579806123,0x1529382675041,0x18f6781594032,0x18b9318657042,0x1bd4819576023,0x14f9876310542,0x1a54578901623,0x1529386270541,0x18f6785190432,0x18b9316850742,0x1bd4815970623,0x1c34568109732,0x1c34561807932]⟩)) (.node (.leaf ⟨[11,21,38,82,161,200,268],0,[0x1449687435021,0x1478976435210,0x14c9758643210,0x14d9857643210,0x14e9876543102,0x14c9785463201,0x14d9875463201,0x14e9867453120,0x14f9874651203,0x14f9847561230]⟩) (.leaf ⟨[21,38,41,74,131,324,400,536],0x4bb30a2891576a74032965187637654852647615431230210,[0x1f19853076412,0x2127985061423,0x2007948153620,0x2288697154230,0x22c8946753210]⟩))) (.node (.node (.leaf ⟨[19,37,70,137,266,560],0x3410231a8994b87a9b25687318726452b76543b564376543010012,[0x989876543120,0xed6987453120,0x9a8947526130,0xa68497526013,0xf19548763210,0xf56938457120,0xf66398457012,0xb19784632501,0xef9875362410,0xf77894652301,0x1008953627410,0xd89483716502,0xfa9548723610,0x1038954167320,0x1058594267301,0x1068549263710,0x1079456872301,0x1087965438210,0x1097695438201,0x10a7549632810]⟩) (.leaf ⟨[19,37,42,73,84,134,280,672],0xb12203a190a986937539854856454760674517654201323210,[0x2089875634120,0x2099876524310]⟩)) (.node (.leaf ⟨[7,26,44,81,161,322,644],0x20110ab483a97a98355837629376546750485614765422201103,[0x1959854761320,0x19d7984650231,0x19d9748560321,0x1c19876542103,0x1a19786215430,0x1a17968125340,0x1a49635817420,0x1a79784625301,0x1a46953187240,0x1a77948265031]⟩) (.leaf ⟨[21,42,88,100,131,262,521,896],0x3a14b22987451687a57632935668154875647635402213100,[0x22b9867105432,0x2109687024135,0x2106987201453]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,76,146,289],0,[0x869678542310,0x979687542310,0x988976532104,0x979867452301,0x988796352140,0x999768543210,0x9a9867543102,0x9a9687453120,0x979876425031,0x988769325410,0x999786534120,0x9a9876534012,0x9a9678435210,0x999876354102,0x9a9786354021,0x9a9768345201,0x9b9876543210,0x9c9876543102,0x9c9786453120,0x9c9768435210]⟩) (.leaf ⟨[19,37,74,134,176,265,352,524,592],0x244a3b287596a1568297465856343675473654100131220,[0x24c9678254130]⟩)) (.leaf ⟨[19,37,42,70,73,148,280,416],0,[0x1f19876543201,0x1f19786542310]⟩)) (.node (.leaf ⟨[21,26,38,73,131,296,580],0x40221a1098ba3495876893725453763865467450765411032210,[0x1578974603251,0x13a9867314502,0x1666987405123,0x13a8963715420,0x1669684701532,0x14e9758623401,0x14e7956824310,0x1887895602143,0x1988974562310,0x1998976453201,0x1999874652310,0x19a9876543210]⟩) (.leaf ⟨[19,38,56,69,137,322,644,776],0x24bb1a4210879a650439176583608645672547654303312210,[0x2119832716540,0x2285980726431,0x21f7418903652,0x21c8934176250,0x21e4891276035,0x2297419083256]⟩))) (.node (.node (.leaf ⟨[7,26,44,112,193,769],0x103403a9b2983a417682b65985a066b71453b76524376543210210,[0xc79846175302,0xc98697154302,0xc96897154302,0xd39781635402,0xd37981635402,0xe49825764301,0xe48925764301,0xc79846715032,0xc98697514032,0xc96897514032,0xd39781365042,0xd37981365042,0xe49825674031,0xe48925674031,0xe19781430652,0xe17981430652,0x1199847650321,0x1198947650321,0x11e9842506731,0x11e8942506731,0x11e9842056371,0x11e8942056371]⟩) (.leaf ⟨[14,25,35,82,133,292,584,896],0x13b23a2ba81598709057646845386452751640765402133210,[0x2099867235410,0x20e6987412503,0x2199865374201]⟩)) (.node (.leaf ⟨[7,41,81,138,164,274,324],0,[0x1c79867543210,0x1d39874563210,0x1d39458763201,0x1d39785436210,0x1d39547836201,0x1c79864375120,0x1d39456387021,0x1d39543678021,0x1c79438675102]⟩) (.leaf ⟨[14,21,35,73,146,224,280,548,832],0xb3a132789b5a71965485462684532756476154203100321,[]⟩))))))

private def subTree_10 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,97,386],0,[0x179876352410,0x179873652410,0x1d5987642310,0x179876325410,0x179873625410,0x1d5987624310,0x1d5984276310,0x1d5982476310,0x1a9876352140,0x1a9873652140,0x219648752130,0x219468752130,0x235987642130,0x1a9876325140,0x1a9873625140,0x219648725130,0x219468725130,0x235987624130,0x219645287130,0x219465287130,0x235984276130,0x219642587130,0x219462587130,0x235982476130,0x275439876210,0x275349876210,0x249836251740,0x249386251740,0x267985241630,0x249832651740,0x249382651740,0x267982541630,0x287639852410,0x287369852410,0x249836215740,0x249386215740,0x267985214630,0x249832615740,0x249382615740,0x267982514630,0x287639825410,0x287369825410,0x287635298410,0x287365298410,0x287632598410,0x287362598410]⟩) (.leaf ⟨[7,41,50,76,81,138,276,704,800],0x231aa234979175548685461687547654237654012003321,[]⟩)) (.leaf ⟨[11,21,38,176,200,321,770],0x41132a98398a87b69b27582b654b5a461367543765430201201,[0x14b9385762140,0x18d4596783012,0x1d25493876120,0x1bf9326758041,0x1c36839457012,0x1519375821640,0x1dc4697820531,0x1729475280631,0x1b84879261503,0x1dd5481926730,0x1e55481396702]⟩)) (.node (.leaf ⟨[19,28,37,42,70,137,448],0,[0x1239876215304,0x1239867213540,0x1279867325410,0x1288976543210,0x1308975643102,0x1308957641320,0x1329876543210,0x1308975462103,0x1308957461230,0x1329876453120]⟩) (.leaf ⟨[11,37,50,76,145,322,388,536],0x412ba942a9381a93756841537643785867547265401032201,[0x2169825067431,0x2267985041623,0x20d7839214560,0x2287698234510,0x2298965730241]⟩))) (.node (.node (.node (.leaf ⟨[14,21,41,112,131,322],0,[0x909857264130,0xaa9687154032,0xac7986254031,0xaa9843765021,0xce8973654021,0xad9538764021,0xb38967543120,0xd29786543210,0x909857621430,0xaa9687510432,0xac7986520431,0xaa9843670521,0xce8973560421,0xad9538670421,0xb38967451320,0xd29786452310,0xda9648715320,0xdf8967514320,0xe59786524310,0xda9648173520,0xdf8967153420,0xe59786253410,0xe19872654310,0xe29876543210]⟩) (.leaf ⟨[7,41,81,138,164,274,324,536,608,896],0x6a29a1360920146583474527678156573645401332210,[]⟩)) (.leaf ⟨[13,22,35,74,145,292,448,536],0x304b282b35a7a9173184659576467952816547653421000231,[0x1fa7986541203,0x1fa7968514230]⟩)) (.node (.leaf ⟨[14,21,35,73,146,352,896],0x421a25b3a6893471597060983654807645267354765410122031,[0x13c9847256013,0x1537986354021,0x1659843765021,0x1847983654120,0x1319876431520,0x1919486710532,0x1928976531402,0x15f9847260513,0x1797895260431,0x1808976305421,0x1a38973615420]⟩) (.leaf ⟨[13,35,74,145,196,274,292,536],0x123a4a897298567b249365846535b74b56437658301201102,[0x23a8795362410,0x23b9768243510,0x2397594821603,0x2357649812530]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,42,84,224],0,[0x4a9786153420,0x4a7986153420,0x4a9781635240,0x4a7981635240,0x669876543210,0x668976543210,0x679876543210,0x409856714302,0x439785614302,0x437985614302,0x5a9781645203,0x5a7981645203,0x6f9876452301,0x6f8976452301,0x709876542301,0x409857641032,0x439786541032,0x437986541032,0x5a9786154023,0x5a7986154023,0x6f9874625031,0x6f8974625031,0x709875624031,0x5a9781620453,0x5a7981620453,0x6f9876430521,0x6f8976430521,0x709876530421,0x5a9786102543,0x5a7986102543,0x6f9874603251,0x6f8974603251,0x709875603241,0x799876052413,0x799870625143,0x7b9876543210]⟩) (.leaf ⟨[7,25,97,138,164,274,328,560,580],0x122194b875a6396a8549375675248561476543300312210,[0x2449876543210]⟩)) (.leaf ⟨[19,28,37,42,70,137,208,800],0x3122a9483a0985976654720871547650813657654301224130,[]⟩)) (.node (.leaf ⟨[22,25,37,67,162,200,268],0,[0x1299874316520,0x1339687305142,0x1488976425310,0x1589683704251,0x1668973625410,0x1699658703241,0x1739857624310,0x1719876543120,0x1699874165320,0x16a8973265410,0x17c9876453120,0x1819874652130,0x1829846753210]⟩) (.leaf ⟨[11,37,76,98,145,274,388,536],0x2b04a931409178a58279460185648365672547653430123210,[0x2308729514630,0x2319687234510,0x2318965730241,0x22f7593821604]⟩))) (.node (.node (.leaf ⟨[13,22,42,81,161,322],0,[0x9e9872165043,0xaa9587264013,0xba7986254031,0xaa9852746031,0xba7892645013,0x1019876543021,0x1028967543120,0x1028695734102,0xa19857610432,0xa19586701423,0xb97895610432,0xbb9842570631,0xef7892650413,0xda9758360412,0xdc8967451320,0x1059785641302,0xbb9485207613,0xef7986205431,0xda9573806421,0x1059876514320,0xdc8694715302,0xf39782345610,0x1139786253401,0x1139872635410,0x11b9876543210]⟩) (.leaf ⟨[11,21,82,97,134,168,268,560],0x43201ab0989b1742a6a9358375468405176547654202133210,[0x2169853764201,0x2178952437601,0x2188976325410,0x2199867543210]⟩)) (.node (.leaf ⟨[11,21,56,70,161,448,770],0x12043b4aab99a871025876896215387650467354763541022310,[0x13d9837652140,0x1779486751032,0x1795897641023,0x1a49478256031,0x1a56978245130,0x1c65634978021,0x1a74792861503,0x1a65729460831,0x1c25792816403,0x1a87928415630,0x1c46971385402]⟩) (.leaf ⟨[21,26,38,41,67,140,336,608,896],0x3425b0aa4719366834527805965418076571682102334210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,400],0,[0x379875364210,0x419867354201,0x419687354201,0x426987354210,0x419863752401,0x419683752401,0x426983752410,0x498957643201,0x498597643201,0x369874625130,0x3f6987524031,0x439853762140,0x439583762140,0x447984652130,0x4c8957643120,0x4c8597643120,0x369876421530,0x3f6985720431,0x439857361240,0x439587361240,0x447986451230,0x4c8956741320,0x4c8596741320,0x469873216540,0x4f6987415320,0x4f6984713520,0x509875462130,0x509785462130,0x517985462130,0x539867543210,0x539687543210,0x539865742310,0x539685742310]⟩) (.leaf ⟨[11,37,70,81,146,168,268,560,832],0xb2413b981a6a37529698745856146735476524013203201,[]⟩)) (.leaf ⟨[7,25,97,138,276,672,832],0x3a1529ba3698351b4766b47158765423b276543765432100021,[0x1539867324510,0x1539683715420,0x18e3678915402,0x1c06374089512,0x1539867351240,0x1539683742150,0x18e3769851042,0x1c06730498152,0x1c06374051892,0x1c06730415982]⟩)) (.node (.leaf ⟨[13,22,35,81,138,292,584],0x204b13ab925a9319847952876836543865467a52765411000312,[0x1459867425301,0x1487896415230,0x14e9768534201,0x1507956832410,0x1518796524130,0x14d9875364210,0x1518967452301,0x1529874653210,0x1539876543201]⟩) (.leaf ⟨[21,26,38,73,131,296,580,896],0x1b92218a34b5986a938754537638654674517654202130021,[0x2068974603251,0x1f49867304512,0x2116987305124,0x1f48963705421,0x2119683701542,0x22b9862374510]⟩))) (.node (.node (.leaf ⟨[13,22,56,97,131,322],0,[0xa19847265031,0xbb9687154032,0xbd7986254031,0xb59843765120,0xed7982564130,0xbe9435867102,0xd08967543120,0xf69783654210,0xaa9842571630,0xce7982461530,0x1019537862410,0x1038967541320,0x10b9786542310,0xb89843617520,0xf37982416530,0xda9537826401,0x1058967524310,0x10c9786524301,0xfb9534287610,0x1068967254310,0x10d9783265410,0xd39872465310,0x1079873654210]⟩) (.leaf ⟨[13,42,49,67,84,134,280,672],0x1b22013b90a986a37594755864285364674507654103213210,[0x2079875643120,0x20a9875642130]⟩)) (.node (.leaf ⟨[11,21,44,82,161,324,386],0,[0x1339837621540,0x1589486701235,0x1729876534120,0x1699724680513,0x1ad9784653021,0x17e9748563210,0x1b09487653021,0x1699386107254,0x18a9876435120,0x1bf9846735210,0x19d9475836102,0x1b19874365120,0x1b29468375120,0x1b39643857201]⟩) (.leaf ⟨[11,21,38,56,193,322,644,776],0x3214439ba4219876958761a92568534876547653401203021,[0x2426983712450,0x2319638712450,0x2405792083416,0x2399368172405]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,44,82,97,134],0,[0x879857631204,0x979785632410,0x977985632410,0x9d9864752310,0x9e9874652310,0x9e8974652310,0x9f9876543021,0x9f8976543021,0xa09876453120,0x9d9867425130,0x9e9876425130,0x9e8976425130,0x9f9875634201,0x9f8975634201,0xa09874635210,0xa19876354120,0xa18976354120,0xa29876354120,0xa19873645210,0xa18973645210,0xa29873645210,0xa39876543210]⟩) (.leaf ⟨[11,21,38,152,194,296,324,560,577],0x1a52339b8a348769465b5648b4536754376943200112210,[0x2497529310846]⟩)) (.leaf ⟨[19,38,41,69,74,148,280,672],0x319203ba901287547698453658347650827657654101243210,[0x1f19875643201,0x1f49876543201]⟩)) (.node (.leaf ⟨[19,28,41,98,133,262,584],0x2310ba1029ba3859847a57642393566845087654765140231210,[0x13a9867205341,0x15a9687105423,0x15e6987102543,0x14d9865704231,0x16c9685704213,0x13d9658724031,0x1517958612340,0x1727598602413,0x19b9768354120,0x19c8967251340,0x19d8796251403,0x19e9874653210,0x19f9876543120]⟩) (.leaf ⟨[22,25,35,69,168,328,642,772],0x25440a580a8119736382764593667245816547605413203210,[0x1ef9873214650,0x21a9587203461,0x20b4978206513,0x21a9852703641,0x20b4792806153,0x22e9658702431,0x2325982176430]⟩))) (.node (.node (.leaf ⟨[22,42,76,145,289,577],0x52134a809b1a7309576a2865498b0436b7153b7652476543021210,[0xdd8931746502,0xdd8391475602,0x11c9328547601,0x11d4926837501,0x11d4296385701,0xdd9837146052,0xdd3894175062,0x11d9428637051,0x11c3925847061,0x11d2493685071,0xdd9387410652,0xdd3984710562,0x11d9248360751,0x11d2943860571,0x11c3295480761,0xcc9872106543,0xd43985107642,0xd49381507462,0xe63295418760,0xd49831054762,0xe63925147860,0xe69321547680,0xeb3216549870]⟩) (.leaf ⟨[11,38,49,69,140,274,448,536],0x20bba2138a1790357659643865485640674527651410323210,[0x2117896145320,0x21c7968150342,0x20c7698214503]⟩)) (.node (.leaf ⟨[7,25,42,52,193,322,644],0x122b39a4b94a598678176525387266815476534376540013102,[0x1c88974651230,0x1d19635871420,0x1da9786452301,0x1d16953817240,0x1c89847615320,0x1da7968425031,0x1d47984056132,0x1d49748065312,0x1db7698254103]⟩) (.leaf ⟨[14,21,41,67,146,224,280,548,832],0xb3a12b873a5961576482465983546754276154200130321,[]⟩))))))

private def subTree_11 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,97,896],0x32461420a398b9731a765b40908b57618b2765348b1765423765430210,[0x1b9876352410,0x1b9873652410,0x259837652410,0x259387652410,0x253987652410,0x1b9876325410,0x1b9873625410,0x259837625410,0x259387625410,0x253987625410,0x259835276410,0x259385276410,0x253985276410,0x259832576410,0x259382576410,0x253982576410,0x1b9876352140,0x1b9873652140,0x259837652140,0x259387652140,0x253987652140,0x1b9876325140,0x1b9873625140,0x259837625140,0x259387625140,0x253987625140,0x259835276140,0x259385276140,0x253985276140,0x259832576140,0x259382576140,0x253982576140,0x259835241760,0x259385241760,0x253985241760,0x259832541760,0x259382541760,0x253982541760,0x259835214760,0x259385214760,0x253985214760,0x259832514760,0x259382514760,0x253982514760]⟩) (.leaf ⟨[14,21,35,73,146,196,296,560,832],0x2135ba1800a3965942668245765348769140765401233210,[]⟩)) (.leaf ⟨[13,26,52,97,194,259,644],0x132048a3b2ab3591769841568b762536754b5643765430210201,[0x14d8937160254,0x1639587260431,0x1526987150243,0x1909583761420,0x1ca5981670243,0x1999536870412,0x1b78497650321,0x1979583716420,0x1d87981506243,0x1b19537816402,0x1e48697514230,0x1d59536187420,0x1df8697154230,0x1bd8472695310]⟩)) (.node (.leaf ⟨[21,26,38,41,67,140,832],0x213b594237b8a197028a41765608934976508546376250114320,[0x1249876215430,0x1259867213054,0x1289687215430,0x1286987215430,0x12b9875624310,0x1319867541032,0x1318967541032,0x12b9875263410,0x1319867451023,0x1318967451023]⟩) (.leaf ⟨[11,44,50,69,145,322,388,536],0x205b32a491b839a167541766952438758765476a4331002201,[0x1fe9842176350,0x2207985140623,0x2107948201563,0x2217698230514,0x22a7925813640]⟩))) (.node (.node (.node (.leaf ⟨[14,21,41,67,176,770],0x502b4a19220a981a73698365836571439876456754276504103210,[0x919875264130,0xab9687254031,0xab6987254031,0xb29863754120,0xae8593764021,0xae5893764021,0xd19768543021,0xd17968543021,0x919875621430,0xab9687520431,0xab6987520431,0xb29863571420,0xae8593670421,0xae5893670421,0xd19768450321,0xd17968450321,0xdb8694725310,0xdb6894725310,0xdb8694273510,0xdb6894273510,0xe39874653210,0xe38974653210]⟩) (.leaf ⟨[7,41,81,138,164,274,324,536,704,800],0xba1921835a41527683679864547265763450412330021,[]⟩)) (.leaf ⟨[14,21,41,67,146,292,448,536],0x322b9ba7a5881637194655376498452675347615401020231,[0x1f97986541230,0x1fb7968510432]⟩)) (.node (.leaf ⟨[13,22,42,81,131,352,896],0x12042a3b4979b368a4751698345008762a576581376541002231,[0x13e9847365102,0x1868976354012,0x13e9843756120,0x1868973645021,0x1329847632510,0x1909486710532,0x1938957631420,0x1629843761520,0x1a58973651420,0x1629847316502,0x1a58976315402]⟩) (.leaf ⟨[19,37,73,138,176,262,524,832],0x1442238b3a7a9b62987568b35467453b56437658902110102,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,88,416],0,[0x469874165320,0x4b6987154320,0x509863721540,0x509683721540,0x527985621430,0x687968543210,0x687698543210,0x419857614302,0x419587614302,0x446987514302,0x6c9874652301,0x6c9784652301,0x6d7985642301,0x717968453201,0x717698453201,0x419857641032,0x419587641032,0x446987541032,0x6c9874625031,0x6c9784625031,0x6d7985624031,0x717968435021,0x717698435021,0x616987150423,0x728967540321,0x728697540321,0x616987105243,0x728967504231,0x728697504231,0x797986054213,0x7c9876542310,0x7c9786542310]⟩) (.leaf ⟨[21,42,67,76,146,161,280,548,832],0x4b32a179ba4298557634935668758536476254011322100,[]⟩)) (.leaf ⟨[13,22,35,74,81,152,164,800],0xb1a21a98335690947027866734546571804567326502142130,[0x1e99865710432,0x1e98965710432]⟩)) (.node (.leaf ⟨[22,25,35,69,138,292,584],0x12b428b0195a3809476a73564293653875485671765040122310,[0x12c8794316250,0x1349867305412,0x1476897315420,0x1598963704521,0x15c8693715240,0x16b9758624301,0x16d7956823401,0x1748796514230,0x16c9874365210,0x17d8976452301,0x1839874653210,0x1849876543210]⟩) (.leaf ⟨[14,50,84,104,131,261,521,896],0x24ba134ba25803867901768942518654675347605403211320,[]⟩))) (.node (.node (.leaf ⟨[13,22,42,81,161,770],0x8123190820a98345b76546b70b9456132b76453675476543012210,[0xa29875164032,0xab8579164023,0xab5879164023,0xc79875634021,0xdb9785634021,0xdb7985634021,0x1039758463021,0x1037958463021,0xa29857610432,0xab8597610423,0xab5897610423,0xc79857360421,0x1039785640321,0x1037985640321,0xdb9758360421,0xdb7958360421,0xcd9687105432,0xcd6987105432,0x10c9768504321,0x10c7968504321,0x10c9786053421,0x10c7986053421,0x11c9876543210,0x11c8976543210]⟩) (.leaf ⟨[13,22,49,67,164,200,266,784],0x32132b985a87b1760a9549845385642675047615402133210,[0x2159784563210,0x21a9875463120]⟩)) (.node (.leaf ⟨[14,19,37,73,400,672,832],0x5346aa9413035992687178406580725642817654765340212103,[0x1426983275410,0x1a78369157402,0x1a78631954702,0x1429683725140,0x1a73869517042,0x1a76831594072,0x1429867321540,0x1a73685910742,0x1a76385190472,0x1ab6543219870]⟩) (.leaf ⟨[19,28,37,42,70,137,336,416,704],0xb20a34948531964936552870087651765276514102334210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,19,37,73,896],0x72364b142a1950193836982078a427651973564ab876540865403210,[0x389875364210,0x449857364201,0x449587364201,0x445987364201,0x449853762401,0x449583762401,0x445983762401,0x389875634120,0x449857634021,0x449587634021,0x445987634021,0x449853672041,0x449583672041,0x445983672041,0x389876531420,0x449856730421,0x449586730421,0x445986730421,0x449856370241,0x449586370241,0x445986370241,0x4d9876524310,0x529867435210,0x529687435210,0x526987435210,0x529864732510,0x529684732510,0x526984732510,0x529864372150,0x529684372150,0x526984372150]⟩) (.leaf ⟨[7,25,76,98,146,161,276,552,832],0x211bb4803a6a27695049365487157635487625403321210,[]⟩)) (.leaf ⟨[13,22,42,81,161,322,896],0x2132196a9348b75548b7197456238b76543b564765430120021,[0x15b9872165043,0x17c9487165023,0x19f7986154032,0x17c9841756032,0x19f7891645023,0x1639847610532,0x1639486701523,0x19a7895610432,0x1899841570632,0x1d27891650423,0x1899485107623,0x1d27986105432,0x1d97891054623]⟩)) (.node (.leaf ⟨[11,21,38,76,146,289,448],0,[0x1279678542310,0x1449578621430,0x14a9876543102,0x1449758261403,0x14a9786453120,0x1529847653102,0x1529487563120,0x1449785216043,0x14a9768435210,0x1529874635012,0x1529478536210,0x1529784365021,0x1529748356201]⟩) (.leaf ⟨[25,37,50,67,134,200,268,784],0x14b14b23a2979a34618956638536754785642765802013201,[0x1fd9783165420,0x2008973265410,0x2159628175034,0x21d8947365201]⟩))) (.node (.node (.leaf ⟨[21,38,67,137,266,560],0x1033a1a9825098364b079756182b6542b76543b564376543201210,[0xb69874653021,0xe76987543021,0xbf9843765120,0xbf9483675102,0xcf6983547021,0xf19438765021,0xe86938547021,0xe86398457012,0xba9874632510,0xba9784362501,0xd45983762410,0xdb8953617420,0x1029583726401,0x10d9658724310,0x1029853276410,0xdb8593167402,0x10d9568274301,0xfe9654872310,0x10a7963548210,0x10a7693458201,0x10e8769543210]⟩) (.leaf ⟨[7,41,50,76,81,138,276,896],0x2132194a987a3876085645476098354674517654201332210,[0x2059874261530,0x2059782416350,0x2069876345210]⟩)) (.node (.leaf ⟨[13,19,42,84,161,322,644],0x20b134b029a87a17955938603867514856467543762541032210,[0x1348937621450,0x15f9586710432,0x16b6978510342,0x16c8924670351,0x1ac7984650231,0x17d9638571420,0x1b89786451320,0x16f9687205431,0x1897968215340,0x1be9846715320,0x1c19785614230,0x1b28974165230,0x1ba8967254310]⟩) (.leaf ⟨[11,21,38,56,196,321,642,776],0x244b1a9a39918067520876892568534765143765413203210,[0x22f5792803461,0x2379368712450,0x2373986172405,0x22f7529083416]⟩)))) (.node (.node (.node (.node (.leaf ⟨[14,19,41,69,148,290],0,[0x889875621340,0x8c9687530412,0x986987521340,0x9f9864752130,0x9f9685471320,0xa48975643210,0xa59678451302,0xa69867543120,0xa79687452301,0x9e9786325410,0xa88697325410,0xa59785634210,0xa78975634120,0xa99687534201,0xaa9876354120,0xab9786354210,0xac9867354210,0xad9876543120,0xae9876543120,0xaf9786453210,0xb09768543201]⟩) (.leaf ⟨[7,41,81,146,164,266,352,536,580],0x4214853b73a6a9798358b4567543b564376598100221210,[0x24c7529813604]⟩)) (.leaf ⟨[14,25,69,82,131,164,296,560],0x433192b85ba180a9482766473598645172657650302143210,[0x1ed9843765210,0x1ee8943756201,0x1f59876543201,0x1f69867543120]⟩)) (.node (.leaf ⟨[21,41,50,67,134,200,268],0,[0x14c9783625410,0x14d8973625410,0x1699638725014,0x1738947635201,0x1899876543120,0x1699781264530,0x16c8973264510,0x1949728564013,0x1989857264310,0x19b9876453210,0x1a09854762130,0x1a19845762031]⟩) (.leaf ⟨[19,41,69,134,276,328,546,648],0x5b1246a8b17593706a9124528686045756343765432031210,[0x20b8792316450,0x20e7829136504,0x1f29742815063,0x2215792806341,0x21b7812094653,0x2237418092635]⟩))) (.node (.node (.leaf ⟨[7,25,42,84,224,896],0x1032a32a9b3657b5087b486407598546137b65413b726543102210,[0xe29786153420,0xe27986153420,0xe29781635240,0xe27981635240,0xc69826715403,0xcb9785614302,0xcb7985614302,0x1079781356204,0x1077981356204,0xc69827651043,0xcb9786541032,0xcb7986541032,0x1079783165024,0x1077983165024,0x1079781320564,0x1077981320564,0x1079783102654,0x1077983102654]⟩) (.leaf ⟨[11,44,49,69,134,274,448,536],0x20a392138a8150487647659465265740865437165430123210,[0x20b7986241350,0x2127968150342,0x20e7698210543]⟩)) (.node (.leaf ⟨[11,21,44,50,193,322,388],0,[0x1339874601532,0x1339847610352,0x1399487610325,0x1419876543210,0x1aa9874653210,0x1c89847653120,0x1d49478653021,0x1c89874635210,0x1aa9847635120,0x1d49487635201,0x1d59874356210,0x1d59847365120,0x1d69487365102]⟩) (.leaf ⟨[22,25,37,74,131,224,268,560,832],0x139ab293a95763457661854287458564276514200103321,[]⟩))))))

private def subTree_12 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,52],0,[0x159876154320,0x159867154320,0x159687154320,0x156987154320,0x1e9876543210,0x1e9786543210,0x1e7986543210,0x1e9768543210,0x1e7968543210,0x1e7698543210,0x159876514302,0x159867514302,0x159687514302,0x156987514302,0x1e9876453201,0x1e9786453201,0x1e7986453201,0x1e9768453201,0x1e7968453201,0x1e7698453201,0x159876541032,0x159867541032,0x159687541032,0x156987541032,0x1e9876435021,0x1e9786435021,0x1e7986435021,0x1e9768435021,0x1e7968435021,0x1e7698435021,0x1e9876420531,0x1e9786420531,0x1e7986420531,0x1e9768420531,0x1e7968420531,0x1e7698420531,0x1e9876402351,0x1e9786402351,0x1e7986402351,0x1e9768402351,0x1e7968402351,0x1e7698402351,0x1e9876042315,0x1e9786042315,0x1e7986042315,0x1e9768042315,0x1e7968042315,0x1e7698042315,0x299876543210,0x298976543210,0x298796543210,0x298769543210]⟩) (.leaf ⟨[14,25,37,67,146,196,296,560,832],0x3a124398b12976a47598654854636725476541013203021,[]⟩)) (.leaf ⟨[13,26,52,98,193,259,644],0x20150ab48a9233a9169574066387245186587654765433210210,[0x16c8937160254,0x1659587260413,0x1836987150234,0x1919583760421,0x1c85961870243,0x17d9536870421,0x1b88497650321,0x1829582716403,0x1b27981506234,0x1d79537816420,0x1e37598614302,0x1d69536187420,0x1e68697254301,0x1bb8462795310]⟩)) (.node (.leaf ⟨[14,19,37,73,98,148,280],0,[0x1339876543210,0x1349876543210,0x1359786542310,0x1339785642310,0x1359875643210,0x1349785642310,0x1369876532140]⟩) (.leaf ⟨[13,42,81,100,131,262,400,536],0x422b9b471a38691573a968365468a25761543765401300221,[0x2288957461302,0x21e7598362104,0x22a9726854310,0x2299682754130]⟩))) (.node (.node (.node (.leaf ⟨[14,21,67,137,290,560],0x4122b3b0480a961a32768573917456239876458765476504013210,[0xab9784365012,0xbc9857364021,0x969853764120,0xaf9483765012,0xb35983746021,0xc09548763021,0xc46948753021,0xd35398647012,0x959874631520,0xba9578630412,0xac9874360512,0xb09583761402,0xb45983761420,0xd47498651302,0xd69853726410,0xdc9583726401,0xe59658724310,0xdd9843275610,0xde9654872310,0xe07954862310,0xe47493658201,0xe68759643210]⟩) (.leaf ⟨[7,41,81,138,164,280,324,530,704,800],0x3bba51649a57947683752865467534765342011032210,[]⟩)) (.leaf ⟨[11,21,70,97,140,176,274,296],0,[0x1fc9628570143,0x1fd9876543120,0x1fd9786534210,0x1fe9678510432]⟩)) (.node (.leaf ⟨[7,49,82,100,137,266,524],0x519084b42330a98ab81792376437658165476504276540212103,[0x1a99658723410,0x1aa8976524130,0x1aa8795624103,0x1aa9876254310,0x1a96958273140,0x1aa7895264013,0x1aa9782654301,0x1aa7982564031,0x1a96592873104,0x1ab9876540321]⟩) (.leaf ⟨[7,56,81,98,137,164,266,276],0,[0x23c9754863210,0x23d9876145320,0x23d9786415302,0x23d9768451032]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,42,84,896],0x51334918ab23a29b806047b509587628756437b26453b76154301120,[0x4d9876453210,0x519867352410,0x519687352410,0x516987352410,0x519863725140,0x519683725140,0x516983725140,0x429856714302,0x429586714302,0x425986714302,0x6d9863745102,0x6d9683745102,0x6d6983745102,0x429857641032,0x429587641032,0x425987641032,0x6d9867354012,0x6d9687354012,0x6d6987354012,0x6d9863710452,0x6d9683710452,0x6d6983710452,0x6d9867301542,0x6d9687301542,0x6d6987301542,0x7b9876543210,0x7b9786543210,0x7b7986543210]⟩) (.leaf ⟨[19,37,74,134,137,296,336,560,580],0x1ab195984a3792658412576386546753476254032032110,[0x2464916587023]⟩)) (.leaf ⟨[21,26,38,41,67,140,336,608],0x32402aa1398a45987958621076548653675407613501224130,[0x1ea9876543210]⟩)) (.node (.leaf ⟨[22,25,35,100,133,266,584],0x432b1a10982b739a407a97456283656853476145076540221310,[0x1309867215340,0x1359687205413,0x1486987105432,0x1609864705231,0x16a9685704312,0x15d9658724310,0x1677958614230,0x1777598612403,0x16e9768354210,0x1788967254130,0x17e8697152403,0x1859874653120,0x1869876543201]⟩) (.leaf ⟨[7,42,52,73,145,322,388,536],0x422a9b47a1b03980671576836598354675247615401332210,[0x2259854176320,0x21b7894150623,0x21b7849105263,0x2329687254103,0x22e9864753210]⟩))) (.node (.node (.leaf ⟨[7,42,52,73,145,448],0,[0x9f9873625410,0xbe9678415302,0xc18967425310,0xd18972563410,0xf58927653410,0x1129876452310,0x9f9837652140,0xbe9687451032,0xc18976452130,0xf58972635140,0xd18927536140,0x1129867425130,0xf09876521430,0xf18976521430,0xd38927641530,0x1159873561420,0xd38972614350,0x1159837516240,0x1138972163540,0x1138927136450,0x11c9876154320]⟩) (.leaf ⟨[11,21,70,97,152,162,268,560],0x13b201b3890a785a2759649841585604675437625403123210,[0x2159852674301,0x2178943257610,0x21a9876453210,0x21b9867532410]⟩)) (.node (.leaf ⟨[19,37,70,112,137,266,524],0xb240a3a194501989572012876437653865476534876540123210,[0x1c79876524310,0x1c88976524130,0x1c88795624103,0x1c89876254310,0x1c78976254130,0x1c87895264013,0x1c89782654301,0x1c87982564031,0x1c78792654103,0x1c56549870321]⟩) (.leaf ⟨[21,26,38,41,67,208,268,672,832],0xb23903487a81766945352870467150854617625103234210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[19,37,70,137,266],0,[0x3d9876543210,0x549867543210,0x3e9847635120,0x3e9486735102,0x457986534210,0x559548763210,0x569847653210,0x569486753201,0x3e9768431520,0x3e9674831502,0x457659832410,0x559875462310,0x569768452310,0x569674852301,0x579875436210,0x4e9847326510,0x589487326510,0x599876543210,0x589734825610,0x4e9483726501,0x599785643201,0x579548732610,0x599658742310,0x599567842301,0x5a9854376210,0x5a9583476201,0x5b9875463210,0x5a9438572610,0x5c9857463210,0x5d9587463210,0x5a9345872601,0x5d9745862310,0x5c9584763201,0x5b9548762310]⟩) (.leaf ⟨[21,26,38,73,161,194,268,560,832],0x12b123983a4976a42658574198654674576543033102201,[]⟩)) (.leaf ⟨[13,22,42,81,161,448,770],0xb10214297a456893657830935671439275640865876543012210,[0x1619873165042,0x17d9478065132,0x1845879164023,0x1ba6892745031,0x1dd7928564031,0x1619837610542,0x17d9487601532,0x1845897610423,0x1dd7982650431,0x1ba6829470531,0x1a99487106532,0x1ae6987105432,0x1bb6824709531,0x1bb6842075931]⟩)) (.node (.leaf ⟨[13,22,35,74,145,292,704],0x2064125b99a3a49727538616387254394651856487a541000321,[0x1289876432510,0x1469687531420,0x1495967810432,0x1459857361420,0x14b7986451302,0x14f9748651320,0x1539687453102,0x1459875316402,0x14b7968415320,0x14f9784615302,0x1539678435120]⟩) (.leaf ⟨[7,42,49,73,148,324,386,536],0x5b1a4b29a1808370643576296598354672547615403213210,[0x1ff9853176420,0x1f37893241560,0x21b7958014632,0x21f7689143520,0x22d9762835140]⟩))) (.node (.node (.leaf ⟨[21,41,67,134,266,560],0x10a5313942a098797b036875182b6542b76453b564376548201210,[0xb69874652130,0xec6987542130,0xab8974256130,0xcd9587364120,0xc19483765210,0xd15983647120,0xf87498653120,0xab8794521630,0xcd9857631420,0xc19843672510,0xd15893461720,0xf87948561320,0xfc9853726410,0x1039483725610,0x10c9548726310,0x1039843276510,0xfc9583274610,0x10c9458273610,0xe99654873201,0x1097943658210,0x1097493562810,0x10f8759643210]⟩) (.leaf ⟨[13,22,35,74,145,196,296,560],0x412203a1890a98936589745864235764674507654101233210,[0x20b9876543201,0x20b8967534210]⟩)) (.node (.leaf ⟨[11,22,44,81,161,322,644],0x142201b9a0b943a896a578308367514986567524763540312210,[0x1598947610352,0x13d9586701423,0x1715978610243,0x16a9842670531,0x18b7984650231,0x19c9638570421,0x1c09786541203,0x1a09786205431,0x1a16978105342,0x1a29635807421,0x1a68694715302,0x1b38974165230,0x1c28967354120]⟩) (.leaf ⟨[11,21,38,88,194,296,641,772],0x931a32b29734587654b762b8458b453675437654321001102,[0x23e9857314602,0x2204789125063,0x2408637912450,0x2356783192405]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,22,35,74,145,772],0xb162140ba0a932a239879874656387540846517526937a54011032,[0x899876531420,0x989567810432,0x985967810432,0xa09867542310,0xa69687451302,0xa66987451302,0xb19658741320,0xb16958741320,0xa09876524301,0xa69678415320,0xa66978415320,0xb19685714302,0xb16985714302,0xb29876543210,0xb39785463201,0xb37985463201,0xb39758436210,0xb37958436210,0xb49765843210,0xb47965843210]⟩) (.leaf ⟨[7,41,81,138,176,196,274,292,328],0,[]⟩)) (.leaf ⟨[14,21,41,50,67,200,388,784],0x231b3a4990578b41067a626984546735182650765302143210,[0x1ee9784263501,0x1ef8974362501,0x1f28957362410]⟩)) (.node (.leaf ⟨[21,41,50,67,134,268,584],0x51b413b029a4872a905692864183653875407654765a30212310,[0x1378963725410,0x14d9784615320,0x16f9768534021,0x1758967524310,0x18a8697512340,0x1608973165420,0x16a8792163540,0x1969768354120,0x1998967254310,0x19c8796152430,0x1a29874653120,0x1a39876543120]⟩) (.leaf ⟨[22,25,35,69,168,328,644,770],0x154403280a87a9715952764383628645675147605431203210,[0x1f09873214650,0x2119587204631,0x2114879106523,0x2119852704361,0x2114781906253,0x2309568702431,0x2335892176430]⟩))) (.node (.node (.leaf ⟨[7,25,42,84,416,704],0x40391232a9375b65098b4864570b75461318674532b76543102210,[0xd59872165430,0xe34987163520,0xe39481736250,0x11a6598743210,0xc88926715403,0xca9587613402,0xca5986704312,0x1159381756204,0x11f6489271503,0xc89827651043,0xca9587640132,0xca5986731042,0x1153987165024,0x11f4682917053,0x1159381720564,0x11f6489250713,0x1153987102654,0x11f4682905173]⟩) (.leaf ⟨[19,38,41,69,148,200,266,784],0x42062ba3591480397653964178558704856427654113023210,[0x2079684073521,0x2118974265130,0x2159658072413,0x21d9857264130]⟩)) (.node (.leaf ⟨[11,21,44,50,193,322,644],0x94a277138ab1560842954605318467386567254463570123210,[0x1349874601532,0x1348947610352,0x13c9687501432,0x13c6978510342,0x1a96953871240,0x1c79847651320,0x1db7968541230,0x1c78974615230,0x1a99635817420,0x1db9786514320,0x1d68974156230,0x1d69847165320,0x1e09876354210]⟩) (.leaf ⟨[7,25,97,138,164,208,274,296,324],0,[]⟩))))))

private def subTree_13 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,84],0,[0x189876543210,0x199867352410,0x199687352410,0x196987352410,0x199863725140,0x199683725140,0x196983725140,0x1f9876543210,0x1f8976543210,0x1f8796543210,0x169856714302,0x169586714302,0x165986714302,0x209875634201,0x209785634201,0x207985634201,0x219876542301,0x218976542301,0x218796542301,0x169857641032,0x169587641032,0x165987641032,0x209876543021,0x209786543021,0x207986543021,0x219875624031,0x218975624031,0x218795624031,0x209875620341,0x209785620341,0x207985620341,0x219876530421,0x218976530421,0x218796530421,0x209876502431,0x209786502431,0x207986502431,0x219875603241,0x218975603241,0x218795603241,0x2a9876543210,0x2a9786543210,0x2a7986543210,0x2b9876542310,0x2b8976542310,0x2b8796542310,0x2b9875624130,0x2b8975624130,0x2b8795624130,0x2c9876543210]⟩) (.leaf ⟨[11,37,70,81,140,146,296,560,832],0x324ba1451a7936529667845587148563476582012033201,[]⟩)) (.leaf ⟨[13,49,82,100,138,259,644],0x4051042ba98136b3a90a92846287543716586754376543212010,[0x1919587621430,0x1bf5978610243,0x17c9587261430,0x17f5967180243,0x1969581760423,0x1a25961780234,0x1b56459870321,0x19e9537826401,0x1b98695417320,0x1d89538176420,0x1dd8695147230,0x1b29531876402,0x1e58691547320]⟩)) (.node (.leaf ⟨[14,21,41,50,67,196,392],0,[0x1339874635201,0x1348974635201,0x1378957634021,0x1389876543210,0x1399784265310,0x13a8974365210,0x13b9857463210,0x13c9876452310,0x13d9874653120]⟩) (.leaf ⟨[14,25,50,100,131,261,584,896],0x3b1241b9732a987a845609365485692671457654002321310,[0x21d9865712403,0x2269685712043]⟩))) (.node (.node (.leaf ⟨[7,26,41,81,100,896],0x1a5921b428aa58396794809376503862754823765476514013210,[0xa39875264310,0xa39785264310,0xa37985264310,0xa39872546310,0xa39782546310,0xa37982546310,0xa39876452130,0xa39786452130,0xa37986452130,0xa39874625130,0xa39784625130,0xa37984625130,0xa39872341560,0xa39782341560,0xa37982341560,0xa39873214560,0xa39783214560,0xa37983214560]⟩) (.leaf ⟨[11,21,70,97,146,168,268,560],0x204b195b381a247a9638569375467815856247653410200321,[0x1fd9853764201,0x1ff8952437610,0x2009876543210,0x2019867523410]⟩)) (.node (.leaf ⟨[25,42,52,67,133,262,584],0x2011b4a028ba7453967069853195263875487654765343012210,[0x16c8962713540,0x1878693714502,0x1a19768534120,0x1ac8976521430,0x1ad8796521403,0x1878963174520,0x16c8692173504,0x1a19678354102,0x1ad8976251430,0x1ac8796251403,0x1a99874653210,0x1ae9876543210]⟩) (.leaf ⟨[13,50,70,81,138,161,280,548],0x103a299a28298b3487584755b643b564367457654310011022,[0x23d9843625710,0x23d8934267510,0x23e9876534210,0x23e8967352410]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,70,168,304],0,[0x4e9872165430,0x5c6879132540,0x509852764310,0x509582746130,0x537983654210,0x6c9218543760,0x747928651430,0x747298615340,0x479837614502,0x4c6897514302,0x626978153402,0x6f9318562704,0x758947652301,0x768497625301,0x479387641052,0x4c6987541032,0x626798135042,0x6f9138526074,0x768947652031,0x758497625031,0x579873610542,0x5b6879310542,0x6f9482760513,0x727984650312,0x788479320651,0x6f9842706153,0x727894605132,0x788749302561,0x7a9876054321,0x7d9847360521,0x7e9875643210,0x7e9785634120,0x7f9768321540]⟩) (.leaf ⟨[19,37,74,134,208,265,304,552,580],0xb32198a17090668458512467037657654347652402332110,[0x2440213576489]⟩)) (.leaf ⟨[19,28,37,42,70,137,336,416],0,[0x1eb9876543210]⟩)) (.node (.leaf ⟨[14,21,41,67,146,292,448],0,[0x12d9864723510,0x1339578620143,0x14b9876543210,0x1679874653210,0x1759847653201,0x1789487563021,0x1589875316420,0x17a9876435120,0x1779864735201,0x17f9487635012,0x1839784365120,0x1859847365210]⟩) (.leaf ⟨[14,35,52,73,145,322,388,536],0x1ba12324ba985938719865835646574276547654300312201,[0x2159823067541,0x2267894150632,0x2017849105362,0x2338697253104,0x22f8964730521]⟩))) (.node (.node (.leaf ⟨[7,26,52,73,161,832],0x12213ba9a8749b86948b05634750857642bb76514376543021120,[0xa09873264501,0xc09687145302,0xc06987145302,0xb29842763510,0x1049728563410,0x1047928563410,0xa39847652031,0xbf9687541032,0xbf6987541032,0xc29832476150,0xde9738256041,0xde7938256041,0xf19786240531,0xf17986240531,0x1079837651420,0x1078937651420,0x1119842613750,0x11b9867415230,0x11b8967415230]⟩) (.leaf ⟨[14,21,41,82,164,200,259,784],0x41122b98ba37a986038659375467245856417650403132210,[0x2179785462301,0x2199875460132]⟩)) (.node (.leaf ⟨[19,37,74,112,134,265,524],0x2033471ab2518b7a9416982658b35467543b5683765431000221,[0x1c99768524310,0x1ca8957624103,0x1ca8596721430,0x1ca9768254310,0x1bf7958264013,0x1c86598271340,0x1ca9672853401,0x1c86952873104,0x1bf7592860431,0x1cb9687543210]⟩) (.leaf ⟨[13,19,38,74,97,148,280,416,704],0x534a929a263188540614765986156705476235102343210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,38,193,770],0x51a31b98a0832a2670b942b67580b576412b76453675437654301102,[0x3f9874653021,0x3f9847653021,0x3f7498563012,0x3f4798563012,0x569483657021,0x564983657021,0x569438657021,0x564938657021,0x5e9876543210,0x4f9875632410,0x4f9857632410,0x5f7598632401,0x5f5798632401,0x5f9875362410,0x5f9857362410,0x4f7598362401,0x4f5798362401,0x607463982510,0x604763982510,0x607436982510,0x604736982510,0x619875436210,0x619857436210,0x617598346201,0x615798346201,0x629584726310,0x625984726310,0x629548726310,0x625948726310,0x628495276301,0x624895276301,0x628459276301,0x624859276301]⟩) (.leaf ⟨[14,21,73,98,131,176,280,548,832],0x13415298a463a7297568415956437652487654023031210,[]⟩)) (.leaf ⟨[14,21,41,82,224,385,770],0x2134a231a875976b8456195b87638b624536754765430102201,[0x1759368275041,0x1bc6897254031,0x18a9361857042,0x18f5892746013,0x1df4529876031,0x16e9837610542,0x17a9378610542,0x1865697810423,0x1aa9361580742,0x1b96892750413,0x1b94518690732,0x18c9356208741,0x1df7986105432,0x1dd4516809732]⟩)) (.node (.leaf ⟨[7,41,50,74,84,140,145],0,[0x1549867345210,0x1559876534201,0x1558976534201,0x1559867543210,0x1558967543210,0x1569876532410,0x1559856743021,0x1558956743021,0x1569865732104,0x1569856723140]⟩) (.leaf ⟨[14,41,50,69,145,322,388,536],0x21b2019a3a96a387509465675245874185647654333102210,[0x2179832067451,0x2017985041623,0x1f67948201563,0x2047698130524,0x2249724853160]⟩))) (.node (.node (.leaf ⟨[21,42,67,134,265,560],0x10339aa087942038256b2865757b1646b71543b564376543122100,[0xb79874653210,0xed4789651032,0xb98974356102,0xef9478365021,0xc09483765120,0xd25983647012,0xf76398754120,0xb98794531620,0xef9748630512,0xc09843671502,0xd25893460721,0xf76938571402,0xfd9854726301,0xdf9483725610,0x10b9548726310,0xdf9843276501,0xfd9584273610,0x10b9458273601,0x1049564782310,0x1087943658201,0x1087493562810,0x1108659743210]⟩) (.leaf ⟨[14,21,41,82,100,131,392,784],0x2132a581a9844967083659835454762674517654001332210,[0x20c9857463120,0x20d9854763102]⟩)) (.node (.leaf ⟨[11,28,49,98,193,262,644],0x12b392b15a8469407a537609856423376586754716540231210,[0x1379846270531,0x1619587260413,0x1757986150432,0x16e9582671403,0x18c7981560432,0x19c9547860312,0x1a77498650213,0x1979682517403,0x19e8972516430,0x1b39648705321,0x1c28697514302,0x19e9635078412,0x1b99786254301,0x1bb9571486302]⟩) (.leaf ⟨[19,38,56,73,133,322,648,772],0x54122a9b984a1983595276373668145867543765431002021,[0x1f98932714650,0x21e5970813642,0x2337409826351,0x2268932174650,0x22f4890172635,0x2217329186045]⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,28,37,70,137,266],0,[0x8c9876514032,0x8c9867513240,0x979687504321,0x989876543120,0x979756803421,0x8c9685713204,0x989785643102,0x8c9658710432,0x989658741320,0x989567841302,0xb59876543120,0xb59785643102,0xb69876543021,0xb59658741320,0xb69867542130,0xb79687543210,0xb59567841302,0xb79756842310,0xb69685742103,0xb69658740321]⟩) (.leaf ⟨[13,50,70,81,138,161,280,292,704],0x123a9a36987498584b55b743b5643674576543021122100,[]⟩)) (.leaf ⟨[14,21,35,73,100,146,392,784],0x132a3ba9508769512049378476528563764510764501242310,[0x1f38957364201,0x1f69854763210]⟩)) (.node (.leaf ⟨[19,41,52,70,133,266,584],0x23b418102aba39674085a9167493650875485643765920231210,[0x13b9864715032,0x16a9684715203,0x14f9768534210,0x1528967524130,0x18b8697512403,0x1648963275041,0x1959783165204,0x1819768354120,0x1838967254130,0x19d8697152403,0x1a49874653201,0x1a59876543210]⟩) (.leaf ⟨[19,41,69,134,276,392,546,584],0x4b129b58a187937608a124529668045376547654332031210,[0x20c7892136540,0x2128719306524,0x1f58723905164,0x2134729816305,0x2017831094652,0x2047490183562]⟩))) (.node (.node (.leaf ⟨[7,25,98,164,328,400],0,[0xd79287165430,0xe69854076321,0xf99821764530,0x10e9781563420,0x10e9718536240,0xe69054832761,0xd79608452317,0x10f9783651402,0x1179876514302,0xe69715368204,0x1179172384506,0x1179867541032,0xd79680425137,0x10f9738615042,0xe69751386024,0x1179127348056,0x1179372150846,0xe69315720684,0x1179327105486,0xe69351702864,0x10f9132075648,0x10e9310276548]⟩) (.leaf ⟨[19,38,41,74,133,324,400,536],0x1034ba5a9a9219083653864856062754276547651412033210,[0x2089854076321,0x20b7984162503,0x21a7948153620,0x21e7698253410,0x2238965742301]⟩)) (.node (.leaf ⟨[14,19,41,52,193,322,644],0x4021b39a4a948190675078266387514286576534376541203210,[0x1359874610532,0x13a8947610352,0x1389687510423,0x13e6978510243,0x1c87984560231,0x1d19536780421,0x1da8697541302,0x1aa7984506231,0x1d39537608421,0x1da7698405213,0x1d57984056231,0x1d59847156320,0x1e19876245310]⟩) (.leaf ⟨[13,19,70,97,138,176,276,296,704],0x14b285b72a4a9335768365498a656725476534001211302,[]⟩))))))

private def subTree_14 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,38,200],0,[0x199875264310,0x199857264310,0x1a9687354210,0x1a6987354210,0x229684752310,0x226984752310,0x229648752310,0x226948752310,0x237698543210,0x199875624301,0x199857624301,0x1a9687534201,0x1a6987534201,0x229684572301,0x226984572301,0x229648572301,0x226948572301,0x237698453201,0x179487651032,0x174987651032,0x249784653021,0x247984653021,0x249748653021,0x247948653021,0x257698543021,0x1e9876430521,0x219587620431,0x215987620431,0x219587260413,0x215987260413,0x279876540321,0x2a9876425031,0x2a9867425031,0x2b9687435021,0x2b6987435021,0x2d9875643210,0x2d8975643210,0x2d9857643210,0x2d8957643210,0x2e9876543210,0x2d9875463201,0x2d8975463201,0x2d9857463201,0x2d8957463201,0x2e9876453201,0x2f9874652310,0x2f9847652310]⟩) (.leaf ⟨[14,25,37,82,131,196,296,560,832],0x2112ba80935846398546725653748756174650403132210,[]⟩)) (.leaf ⟨[21,38,73,138,304,448,515],0x411b0249ba763870a9516926853783562486754376542320110,[0x1be9286751043,0x1924987653210,0x19f4963875120,0x19f4936785102,0x1b64398657021,0x19f4987631520,0x19f4978361502,0x1b64365980721,0x1ba4982716530,0x1e24938726510,0x1e24972385610,0x1ba4928176503]⟩)) (.node (.leaf ⟨[14,21,41,50,67,196,776],0xb23a10243598465a890361782947654856310756876250134102,[0x1359784625301,0x1357984625301,0x1389876534201,0x1388976534201,0x13a9784265301,0x13a7984265301,0x13e9876354201,0x13e8976354201]⟩) (.leaf ⟨[11,21,38,82,161,328,648,772],0x3b231a9b570a1486528760895498543671547654202133210,[0x1fb9587206413,0x1fb5978026431,0x2299528706431,0x2295982076413]⟩))) (.node (.node (.leaf ⟨[7,28,41,81,162,322],0,[0x8c9873265140,0xa59587264031,0xa97986254130,0xa59852746031,0xa97892645130,0xd79658743021,0xd89876543120,0xd89785634120,0xbb9872641530,0xbc7892641530,0xda9867452310,0xdb8967451320,0xdf9785642310,0xbb9786214530,0xbc7986214530,0xda9684725310,0xdf9876524310,0xdb8694715320,0xe79873265410,0xe89783265410,0xe89872356410,0xe99873265410]⟩) (.leaf ⟨[13,22,35,81,164,200,266,784],0x4032b1a975983a124795366875437564864517265410200321,[0x1fd9785463210,0x2009875463120]⟩)) (.node (.leaf ⟨[21,35,82,104,134,265,524],0x2340ba4021b1938a5b871976a393656845276054876541230210,[0x13b9867205413,0x1609687214530,0x1737986105432,0x18c9658724310,0x17f6957824013,0x1aa6598712340,0x1af9678254310,0x1b07958264013,0x1a46597281340,0x1b19872654301,0x1b28972654103,0x1b38792561430,0x1b49876543120]⟩) (.leaf ⟨[25,44,50,67,134,200,261,784],0x12239a37a98b48b652846567455b743b56437654301120102,[0x23d9783164520,0x23e8974361502,0x1fd9628174035,0x2268947361205]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,200,784],0x3145a9023ab6279b18085b76629b540654783b187453287654301210,[0x519875264310,0x519857264310,0x517598246130,0x515798246130,0x739685742310,0x736985742310,0x739658742310,0x736958742310,0x489874615302,0x489847615302,0x749584763201,0x745984763201,0x749548763201,0x745948763201,0x487498651032,0x484798651032,0x748495736021,0x744895736021,0x748459736021,0x744859736021,0x5e9876310542,0x707598260413,0x705798260413,0x709875206143,0x709857206143,0x7e9786354102,0x7e7986354102,0x7e9768354102,0x7e7968354102]⟩) (.leaf ⟨[7,25,97,138,164,274,324,552,592],0x21bba24180307a4609659356685248765176345401332210,[0x2479876543210]⟩)) (.leaf ⟨[19,28,37,42,70,137,336,672],0x312209a489a835936854626157007645763514876501224130,[]⟩)) (.node (.leaf ⟨[14,21,41,67,146,292,704],0x122b34193a8b5936a9745053876416845287654765080121230,[0x12e8964723510,0x1369687520431,0x1496957812403,0x15f9684571320,0x16f9748650312,0x1799687453120,0x1599875316420,0x17b8976415320,0x16d9684715302,0x1809687534102]⟩) (.leaf ⟨[25,42,52,67,133,262,584,896],0x1442b12a84538671952736a95638754876547653403120021,[0x21a8962713450,0x2268693704512,0x2268963074521,0x21a8692173405]⟩))) (.node (.node (.leaf ⟨[13,22,74,145,289,546],0x41a0325098a18b39276b8470585b61432b74653675476543012210,[0xbc7894265013,0xbc8749256031,0xd69865743021,0xdf9584763021,0xc95984763012,0xc99548736021,0xdf5948736012,0x1064398576021,0xa89867210543,0xac9578601432,0xac5987610423,0xce9748260531,0xdd9658741320,0x10b6958740312,0x10d4598670312,0xce7984206513,0x10b9685704321,0xdd6985714302,0x10d5489607321,0x1169876254310,0x11d9756834210,0x11d7965843201,0x11e6795382401,0x11e7659328410]⟩) (.leaf ⟨[11,38,49,69,146,200,268,784],0x2315ba9269047ba93051766384508754856427651402133210,[0x2079683274051,0x2119875364210,0x2169738165402,0x2188937265401]⟩)) (.node (.leaf ⟨[21,38,73,82,138,161,268],0,[0x14c9678215043,0x1878976435210,0x1cc9847623150,0x1cd8947635210,0x1ce9875642013,0x1cc9862471350,0x1cd8963472510,0x1ce9857462031,0x14c9621780543,0x1878943762510,0x1ce9864750213,0x1ce9846570231]⟩) (.leaf ⟨[14,19,41,69,98,148,280,416,704],0x530a129a8277396940514865485612675307645103243210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,52,193],0,[0x359876514302,0x359867514302,0x369687514302,0x366987514302,0x579876542310,0x578976542310,0x579867542310,0x578967542310,0x5e9876542310,0x359876541032,0x359867541032,0x369687541032,0x366987541032,0x579876524130,0x578976524130,0x579867524130,0x578967524130,0x5e9876524130,0x579876531420,0x578976531420,0x579867531420,0x578967531420,0x5e9876531420,0x579876513240,0x578976513240,0x579867513240,0x578967513240,0x5e9876513240,0x639876154320,0x638976154320,0x639867154320,0x638967154320,0x649876154320,0x659876543210,0x659867543210]⟩) (.leaf ⟨[13,22,35,168,196,266,336,529,608],0xb22145b389aa97186583654357646751476542103002321,[0x2442695708431]⟩)) (.leaf ⟨[22,37,73,138,224,273,770],0x5011a40b8b7a4a89039861493276582765342b65765343221010,[0x17b9387651042,0x1b44679851023,0x1789382657041,0x1bd6982457031,0x17e9318657042,0x1bb4819567023,0x16f9876310542,0x1a34578901623,0x17f9365280741,0x1a86854190732,0x1b66597208431,0x1c35492807631,0x1a84529807613]⟩)) (.node (.leaf ⟨[7,41,50,76,81,138,276],0,[0x1559874261530,0x1559782416350,0x1579876345210,0x1589876532410,0x1599876532410,0x15a9786514230,0x1589785623140,0x15a9875641320,0x1599785623140,0x15b9876543210]⟩) (.leaf ⟨[35,44,73,82,133,262,400,536],0xb20a184213a968895374982057676405637541765430231210,[0x1f19852176340,0x2079582076413,0x20e7981062543,0x2038749165230,0x21e9487065123,0x22d7921864530,0x2247291846503]⟩))) (.node (.node (.leaf ⟨[11,21,38,56,193,770],0x412baa034294305a27851968796715038572648765473654013102,[0x8e9876541032,0x8e9867541032,0x8e7698451023,0x8e6798451023,0xf49786435021,0xf47986435021,0xf49768435021,0xf47968435021,0xfa9786430521,0xfa7986430521,0xfa9768430521,0xfa7968430521,0xfd9786503421,0xfd7986503421,0xfd9768503421,0xfd7968503421,0xfd8697053412,0xfd6897053412,0xfd8679053412,0xfd6879053412]⟩) (.leaf ⟨[14,25,37,67,146,196,296,560],0x1bb12a39892705a4639752865485364674517654003123210,[0x20c9876543210,0x20e9867543210]⟩)) (.node (.leaf ⟨[14,19,37,112,137,322,896],0x5214312b9a80a98797365687504230876548b643765140231201,[0x1389847625031,0x15d9486527013,0x1767986415032,0x19b9843675021,0x1ae8792546103,0x16b9485721603,0x18d8976520431,0x1969487360512,0x19f8976251430,0x1b49873651402]⟩) (.leaf ⟨[11,21,38,88,168,322,641,772],0x3a13a2b297348b769b46528564b4653675437654321001102,[0x2268497205316,0x2264879025361,0x2397528903461,0x2395782093416]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,26,49,67,134,292],0,[0x8f9875361420,0x9e9867450231,0xa86897351240,0x8d9854761302,0x999684751320,0x9a8975642310,0xa59648750123,0xa68957642301,0xb19687543120,0xa19865724301,0xaa9785614320,0xab8975624310,0xb89768514032,0xb98957634210,0xba9687534120,0xbb9876354210,0xbc9876354210,0xbd9867354120,0xbe9876543210,0xbf9876543210,0xc09786543210,0xc19768543021]⟩) (.leaf ⟨[21,42,70,73,146,161,280,548,832],0x13329a8ba9348755b7438465b5643674576543021122100,[]⟩)) (.leaf ⟨[21,26,38,41,67,196,392,784],0x31945b92a58a9814068375824646735730681765220143210,[0x1ed9784265301,0x1f08974356210,0x1f58957364201]⟩)) (.node (.leaf ⟨[13,26,49,67,134,292,448],0,[0x1399875361420,0x1589758260134,0x17b9876453120,0x1519864753201,0x1749846753102,0x18c9478653012,0x17d9874635201,0x1999847635201,0x19e9487635120,0x1a29874365120,0x1a49847365021]⟩) (.leaf ⟨[7,41,74,145,164,274,324,536],0x34428b197ab602a7051946835698254671547659301332210,[0x2329875462310,0x2349687532410,0x2349756823410,0x2329548726310]⟩))) (.node (.node (.leaf ⟨[11,21,38,200,336,672],0x1a539362a938417752b6628b549854763b1674532b76543001210,[0xd89872165430,0xe09487156230,0x1093941782650,0x1129314852760,0x1216498725130,0xd88927615403,0xe04978516203,0x1123941582706,0x1099314872605,0x1214689275103,0xde9486751032,0xde4968571023,0x1142941386057,0x1149214836075,0x1206598427031,0xfa9876210543,0x10a3968710542,0x10a9386170524,0x11a4321870965]⟩) (.leaf ⟨[11,44,49,69,146,322,388,536],0x250b19a389b150a43768940756246825367541765430213210,[0x2179842176350,0x20d7984132650,0x20f7948210563,0x2137698231450,0x2249853724601]⟩)) (.node (.leaf ⟨[19,37,70,112,137,266,896],0x1342b4a6915702976b8241a38056907635487654765340123210,[0x1369876543021,0x1c56549870321,0x13d9846527031,0x13d9485627013,0x1427985416032,0x1ab9876530421,0x1c69876341520,0x1c69783641502]⟩) (.leaf ⟨[13,22,74,97,145,162,280,292,704],0x1022b14a7596a39948158572438654674576543303102021,[]⟩))))))

private def subTree_15 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,38,448],0,[0x1a9874165320,0x1a9847165320,0x1a9487165320,0x1b6987354210,0x266983754210,0x266938754210,0x266398754210,0x1a9874615302,0x1a9847615302,0x1a9487615302,0x1b6987534201,0x266983574201,0x266938574201,0x266398574201,0x1a9874651032,0x1a9847651032,0x1a9487651032,0x1b6987543021,0x266983547021,0x266938547021,0x266398547021,0x299876542310,0x2b9875621430,0x2b9857621430,0x2b9587621430,0x2c6987542310,0x2b9875261403,0x2b9857261403,0x2b9587261403,0x2c6987452301,0x2f7984652310,0x2f7948652310,0x2f7498652310,0x2b9875216043,0x2b9857216043,0x2b9587216043,0x2c6987425031,0x2f7984625130,0x2f7948625130,0x2f7498625130,0x2f7984265103,0x2f7948265103,0x2f7498265103]⟩) (.leaf ⟨[14,37,73,82,131,148,296,560,832],0xa21125980307854693864715463757856207654403231210,[]⟩)) (.leaf ⟨[21,38,73,138,336,416,515],0x3114029a5a96b280a5716936854685743276543876542320110,[0x1c79286751043,0x1924986751032,0x1ac9821765043,0x1844892756130,0x1844829576103,0x1ba4387659021,0x1ac9876210543,0x1844875921630,0x1844857291603,0x1ba4365870921,0x1e04987326510,0x1e34938726510,0x1e34972385610,0x1e04932875610]⟩)) (.node (.leaf ⟨[19,37,42,70,73,148,280],0,[0x1299873265410,0x1299782364510,0x12c7983265410,0x1399876543210,0x13a9876543201,0x13a9786542310,0x1399785642310,0x13a9875643210,0x13a9785642301,0x13f9876524310]⟩) (.leaf ⟨[22,25,37,67,200,290,644,776],0x1b544832a98b1857a23765493637645856247651920013201,[0x1ec9874316520,0x1fa9857306241,0x1f95798106243,0x20c9483705612,0x2185971804362,0x22a9657802431,0x21f5982076431]⟩))) (.node (.node (.leaf ⟨[7,25,44,82,161,770],0x421b31049ab928028769a367589642538756046754376514031102,[0x929857624130,0xa78597614032,0xa75897614032,0xc69846375120,0xd99785634021,0xd97985634021,0xc88649375120,0xc86849375120,0xc79876541320,0xdc9785630421,0xdc7985630421,0xc99758461320,0xc97958461320,0xbd9678214530,0xbd6978214530,0xe89738614520,0xe87938614520,0xe59786154320,0xe57986154320,0xea9876524310,0xea8976524310]⟩) (.leaf ⟨[11,44,49,69,146,200,262,784],0x30524b1984b279a8631a966743518754863547265410023021,[0x1f79684273051,0x1f98974361250,0x1fe9758162403,0x2019857260431]⟩)) (.node (.leaf ⟨[14,19,37,73,112,386,644],0x204109a3412875a8366937595764123856487654765401203210,[0x15e9856720431,0x15f9785630421,0x1627985621340,0x15e8956270341,0x1629785261430,0x15f7985360241,0x1ab6549873210,0x1b59876534210,0x1b58976354120,0x1b69873654210]⟩) (.leaf ⟨[7,42,52,73,145,324,386,536],0x103a296a829b3974526487584655b743b56437654321001102,[0x23d9854176320,0x22b7894150362,0x22b7849105632,0x2337698043215,0x23f7952831640]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,41,74,148,784],0x52341328b0a189a0574b897698460576b95231b75634b76254301210,[0x4f9862715430,0x529842765310,0x539582763410,0x535982763410,0x718319756240,0x713819756240,0x4f9867215403,0x529847265301,0x539587263401,0x535987263401,0x718317956204,0x713817956204,0x499487651032,0x494987651032,0x659874365021,0x719478265031,0x714978265031,0x719472865013,0x714972865013,0x789518760243,0x785918760243,0x799872103654,0x7b9864270531,0x7c9684270531,0x7c6984270531,0x7f9738265140,0x7f7938265140,0x7f9732865104,0x7f7932865104]⟩) (.leaf ⟨[19,37,74,134,168,265,336,532,608],0xb11b0a3573a629648159276674058465376245432302110,[0x2482586709143]⟩)) (.leaf ⟨[13,22,42,49,67,196,280,672],0xb23301a2968945983158707463546572074568176502124130,[0x1ec9876532410]⟩)) (.node (.leaf ⟨[14,25,35,69,146,292,704],0x124192b8ba359476a7365093856413875485672765040211320,[0x12f9875361420,0x1359857360412,0x14a6987351420,0x15d9684571230,0x16e9748651302,0x1769687453120,0x15a9875316420,0x17a7968325401,0x1819784625310,0x1869687534201]⟩) (.leaf ⟨[7,41,81,138,196,276,290,536],0x412491b87ba70a92043856936582654675147635403132210,[0x2309876453210,0x21f7948361502,0x21f7493816052,0x2349327865104]⟩))) (.node (.node (.leaf ⟨[11,21,38,104,208,385],0,[0xad9358726410,0xd28976514302,0xda9462583701,0xe58971463502,0xf79827645310,0x1099867453210,0xa59837651042,0xad9478562031,0xc58976451032,0xfb9452738061,0x10d8971436052,0xd49825736140,0x10a9867534120,0xbe9345802671,0xf68973610542,0xf89824731650,0x1149876451320,0xda9357108462,0x10c8976105342,0xe49825716340,0x1169826174530,0x11d9876154320,0x11e9841723560]⟩) (.leaf ⟨[11,44,50,69,145,200,262,784],0x4211bb297a0849376053a68942508654675417635403312210,[0x2089684273015,0x2129875460231,0x2179658072314,0x21b9857360421]⟩)) (.node (.leaf ⟨[25,44,50,67,133,262,584],0x1a30292a1897b369457148276584655b743b5643765430102021,[0x14d8962713540,0x1738693704512,0x1ce9768534120,0x1cf8967521340,0x1d08796512403,0x1cd8973164520,0x1989682175304,0x1a09678354012,0x1d08967251340,0x1ad8697152304,0x1d19874653120,0x1d29876543120]⟩) (.leaf ⟨[14,19,37,73,98,148,280,672,832],0x435aa282963179580684715186456723576504102343210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,25,42,84,385],0,[0x399856724310,0x399586724310,0x3c5986714302,0x589864735210,0x589684735210,0x5f7985634201,0x598739652410,0x598379652410,0x399857642130,0x399587642130,0x3c5987641032,0x589867453120,0x589687453120,0x5f7986543021,0x598736925140,0x598376925140,0x589864721350,0x589684721350,0x5f7985620341,0x598739641520,0x598379641520,0x589867412530,0x589687412530,0x5f7986502431,0x598736914250,0x598376914250,0x669876543210,0x669786543210,0x677986543210,0x689768542310,0x689678542310,0x689765824130,0x689675824130]⟩) (.leaf ⟨[14,19,37,152,194,304,324,521,608],0x231b8b2473aa56517689452986546753476514102003321,[0x2446502943718]⟩)) (.leaf ⟨[7,41,81,138,276,672,832],0x152244b5b01a7640a87383607539765249817654764833012210,[0x1799867324510,0x1b53685907412,0x1806953184720,0x1a68369174502,0x1799683742150,0x1b53869570142,0x1806591348270,0x1a68631947052,0x1c13765410982]⟩)) (.node (.leaf ⟨[14,19,41,84,98,133,392],0,[0x1559867325410,0x1589876345201,0x1598976345201,0x15c8956734120,0x15d9876543120,0x15e9857463210,0x15f9876452310,0x1609854763021,0x1619874653102]⟩) (.leaf ⟨[21,26,41,100,131,262,584,896],0x3b1a21b238a95479528463537668754764518765401230201,[0x1f49758316420,0x20a9678405231,0x20c6987102453,0x2009865704321,0x21a9684705123]⟩))) (.node (.node (.leaf ⟨[7,26,44,81,161,770],0x421933097a981b526b785b264b845261b764536754376543010012,[0xa09857614032,0x9a8597614023,0x9a5897614023,0xc69835476120,0x1008694735021,0x1006894735021,0xd88649375021,0xd86849375021,0x1119876541320,0x1028695730412,0x1026895730412,0x1059758460312,0x1057958460312,0xef9687104532,0xef6987104532,0xf69738615420,0xf67938615420,0x10b9786154320,0x10b7986154320,0x1129876524310,0x1128976524310]⟩) (.leaf ⟨[14,21,35,82,104,137,388,784],0x31134a9a92859487028655276485643674517654002313210,[0x20b9857461320,0x20f9854762310]⟩)) (.node (.leaf ⟨[11,28,49,69,162,322,644],0x1b4a3258b943a29066189709371654386587654762540211320,[0x1359873261540,0x16e9687250431,0x17c6978250341,0x1669852760431,0x1676983750241,0x1af9647850321,0x1b77695841230,0x1738942706351,0x1756983715240,0x1b19847615320,0x1bc9785624130,0x1bf6983157240,0x1c39876254310]⟩) (.leaf ⟨[21,38,56,73,131,322,648,772],0x342342b1a8759b7649826358b567534b56437654310012120,[0x1fa8932714650,0x2284871903562,0x23a8529716340,0x21c9842075631,0x2314791083526,0x2287329186405]⟩)))) (.node (.node (.node (.node (.leaf ⟨[14,25,35,69,146,772],0x4132902baba239609187a587629176354386547654087654011302,[0x8e9875461320,0x929867451302,0x9a9687450321,0x9a6987450321,0xa09864750321,0xa79684750231,0xa76984750231,0xa99658740312,0xa96958740312,0xa29876524310,0xac9678524301,0xac6978524301,0xba9685714320,0xba6985714320,0xc29876543210,0xc39785463210,0xc37985463210,0xc49768543201,0xc47968543201,0xc59765843210,0xc57965843210]⟩) (.leaf ⟨[7,41,81,138,164,274,328,560,580],0x2b4a8b196398a2568475376982546735476534100132210,[0x2482108674539]⟩)) (.leaf ⟨[7,41,50,74,81,140,276,896],0x328391a91285a947075866457046753184652765301243210,[0x1e99873254610,0x1e99782345610,0x1ea7983254610]⟩)) (.node (.leaf ⟨[13,26,49,67,134,292,704],0xb122034a99485396701875685761243865467450765430121230,[0x13a9875360421,0x15a9857460312,0x17a8976451320,0x14e9684750312,0x16b9548760213,0x18d9687543201,0x17c9784625310,0x1969748615302,0x19f9687534210]⟩) (.leaf ⟨[13,35,74,145,164,274,324,536],0x124a3b1a86597985217436537642985867543765400132201,[0x2338975362410,0x2359578423601,0x2358965730421,0x2347649812530]⟩))) (.node (.node (.leaf ⟨[19,37,74,140,304,704],0x10a403391a4b78960951766b895326b7548276543b765432220110,[0xe99487651320,0xe94965870321,0xea9381546720,0xea9318456270,0xeb6398217540,0xfe9487653102,0xfe4965872103,0xd99827165304,0xe43974186502,0xe49318742506,0x11f2184736905,0xd99872615034,0xe43947816052,0xe49381472056,0x11f2148376095,0xea3954810726,0xea3945180276,0xeb3621980547]⟩) (.leaf ⟨[13,35,81,100,134,266,400,536],0x2b429b131a876a50879368954268415765043765410323210,[0x2139857364102,0x21f8597462301,0x2239853764021,0x2248596730421]⟩)) (.node (.leaf ⟨[7,41,81,138,196,274,292],0,[0x1c99867543210,0x1cc9584763210,0x1cf9854673210,0x1cf9468573201,0x1cc9857436210,0x1cf9586437210,0x1cf9645837201,0x1c99684375120,0x1cf9647385021,0x1cf9463758021,0x1c99436875102]⟩) (.leaf ⟨[21,42,70,73,131,176,280,292,704],0x421a9247a36893595845176386546754276154023132100,[]⟩))))))

private def rowsTree : BTree Row :=
  (.node (.node (.node (.node subTree_0 subTree_8) (.node subTree_4 subTree_12)) (.node (.node subTree_2 subTree_10) (.node subTree_6 subTree_14))) (.node (.node (.node subTree_1 subTree_9) (.node subTree_5 subTree_13)) (.node (.node subTree_3 subTree_11) (.node subTree_7 subTree_15))))

set_option maxHeartbeats 256000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx [3] 3 rowsCount rowsTree idx = true) := PLift.up (by
  have c0 : checkRange [3] 3 589 rowsTree 0 16 = true := by decide +kernel
  have c1 : checkRange [3] 3 589 rowsTree 16 16 = true := by decide +kernel
  have c2 : checkRange [3] 3 589 rowsTree 32 16 = true := by decide +kernel
  have c3 : checkRange [3] 3 589 rowsTree 48 16 = true := by decide +kernel
  have c4 : checkRange [3] 3 589 rowsTree 64 16 = true := by decide +kernel
  have c5 : checkRange [3] 3 589 rowsTree 80 16 = true := by decide +kernel
  have c6 : checkRange [3] 3 589 rowsTree 96 16 = true := by decide +kernel
  have c7 : checkRange [3] 3 589 rowsTree 112 16 = true := by decide +kernel
  have c8 : checkRange [3] 3 589 rowsTree 128 16 = true := by decide +kernel
  have c9 : checkRange [3] 3 589 rowsTree 144 16 = true := by decide +kernel
  have c10 : checkRange [3] 3 589 rowsTree 160 16 = true := by decide +kernel
  have c11 : checkRange [3] 3 589 rowsTree 176 16 = true := by decide +kernel
  have c12 : checkRange [3] 3 589 rowsTree 192 16 = true := by decide +kernel
  have c13 : checkRange [3] 3 589 rowsTree 208 16 = true := by decide +kernel
  have c14 : checkRange [3] 3 589 rowsTree 224 16 = true := by decide +kernel
  have c15 : checkRange [3] 3 589 rowsTree 240 16 = true := by decide +kernel
  have c16 : checkRange [3] 3 589 rowsTree 256 16 = true := by decide +kernel
  have c17 : checkRange [3] 3 589 rowsTree 272 16 = true := by decide +kernel
  have c18 : checkRange [3] 3 589 rowsTree 288 16 = true := by decide +kernel
  have c19 : checkRange [3] 3 589 rowsTree 304 16 = true := by decide +kernel
  have c20 : checkRange [3] 3 589 rowsTree 320 16 = true := by decide +kernel
  have c21 : checkRange [3] 3 589 rowsTree 336 16 = true := by decide +kernel
  have c22 : checkRange [3] 3 589 rowsTree 352 16 = true := by decide +kernel
  have c23 : checkRange [3] 3 589 rowsTree 368 16 = true := by decide +kernel
  have c24 : checkRange [3] 3 589 rowsTree 384 16 = true := by decide +kernel
  have c25 : checkRange [3] 3 589 rowsTree 400 16 = true := by decide +kernel
  have c26 : checkRange [3] 3 589 rowsTree 416 16 = true := by decide +kernel
  have c27 : checkRange [3] 3 589 rowsTree 432 16 = true := by decide +kernel
  have c28 : checkRange [3] 3 589 rowsTree 448 16 = true := by decide +kernel
  have c29 : checkRange [3] 3 589 rowsTree 464 16 = true := by decide +kernel
  have c30 : checkRange [3] 3 589 rowsTree 480 16 = true := by decide +kernel
  have c31 : checkRange [3] 3 589 rowsTree 496 16 = true := by decide +kernel
  have c32 : checkRange [3] 3 589 rowsTree 512 16 = true := by decide +kernel
  have c33 : checkRange [3] 3 589 rowsTree 528 16 = true := by decide +kernel
  have c34 : checkRange [3] 3 589 rowsTree 544 16 = true := by decide +kernel
  have c35 : checkRange [3] 3 589 rowsTree 560 16 = true := by decide +kernel
  have c36 : checkRange [3] 3 589 rowsTree 576 13 = true := by decide +kernel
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
  have m1_0 := checkRange_add rfl rfl m0_0 m0_1
  have m1_1 := checkRange_add rfl rfl m0_2 m0_3
  have m1_2 := checkRange_add rfl rfl m0_4 m0_5
  have m1_3 := checkRange_add rfl rfl m0_6 m0_7
  have m1_4 := checkRange_add rfl rfl m0_8 m0_9
  have m1_5 := checkRange_add rfl rfl m0_10 m0_11
  have m1_6 := checkRange_add rfl rfl m0_12 m0_13
  have m1_7 := checkRange_add rfl rfl m0_14 m0_15
  have m1_8 := checkRange_add rfl rfl m0_16 m0_17
  have m2_0 := checkRange_add rfl rfl m1_0 m1_1
  have m2_1 := checkRange_add rfl rfl m1_2 m1_3
  have m2_2 := checkRange_add rfl rfl m1_4 m1_5
  have m2_3 := checkRange_add rfl rfl m1_6 m1_7
  have m2_4 := checkRange_add rfl rfl m1_8 c36
  have m3_0 := checkRange_add rfl rfl m2_0 m2_1
  have m3_1 := checkRange_add rfl rfl m2_2 m2_3
  have m4_0 := checkRange_add rfl rfl m3_0 m3_1
  have m5_0 := checkRange_add rfl rfl m4_0 m2_4
  intro idx hidx
  exact checkRange_mem m5_0 (Nat.zero_le _) hidx)

private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx [3] 3 rowsCount rowsTree idx = true :=
  all_rows_checked_wrap.down

private theorem init_row_0 : (rowsTree.get? 0).map Row.blocks = some [7] := by decide

private theorem solve : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_0 hdeg3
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
  obtain ⟨B, hBL3⟩ := Finset.card_pos.mp (by change 0 < (L.filter fun b => 3 ≤ b.card).card; omega : 0 < L3.card)
  have hBL : B ∈ L := (Finset.mem_filter.mp hBL3).1
  obtain ⟨a0, a1, a2, h01, h02, h12, hBeq⟩ := Finset.card_eq_three.mp (hall3 B hBL3)
  have haW : ∀ x ∈ ([a0, a1, a2] : List (Fin 12)), x ∈ W := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨B, hBL3, ?_⟩
    rw [hBeq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hnd : ([a0, a1, a2] : List (Fin 12)).Nodup := by simp [h01, h02, h12]
  obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 [a0, a1, a2] hnd haW
  have hBmap : B.map e.toEmbedding = decode12 7 := by
    rw [hBeq]
    exact map_triple_eq_decode12 e a0 a1 a2 0 1 2 7
      (he_idx 0 (by simp)) (he_idx 1 (by simp)) (he_idx 2 (by simp)) (by decide) (by decide)
  refine close_of_seed all_rows_checked L hsize hlin hcov hle5 hLcard hm4 hw10 e he_dom
    (by decide : 0 < rowsCount) init_row_0 ?_ ?_ ?_ (Or.inr ?_)
  · intro X hX
    simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_singleton,
      Finset.mem_singleton] at hX
    subst hX
    rw [← hBmap]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hall3 B hBL3]⟩
  · intro X hX U hU
    obtain ⟨hXJ, _⟩ := Finset.mem_sdiff.mp hX
    obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
    obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
    have hA3 : A.card = 3 := hall3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩)
    simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_singleton,
      Finset.mem_singleton] at hU
    subst hU
    rw [Finset.card_map, hA3, ← hBmap, Finset.card_map, hall3 B hBL3]
  · intro X hX
    obtain ⟨hXJ, _⟩ := Finset.mem_sdiff.mp hX
    obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
    obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
    have hA3 : A.card = 3 := hall3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩)
    rw [Finset.card_map, hA3]; simp
  · intro v
    have heq : (L.filter fun b => 3 ≤ b.card).filter (fun U => v ∈ U) = L.filter fun b => 3 ≤ b.card ∧ v ∈ b := by
      ext b; simp [and_assoc]
    rw [heq]; exact hdeg3 v

end E19Leaf_H2_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := E19Leaf_H2_H4_R1_H2.solve
