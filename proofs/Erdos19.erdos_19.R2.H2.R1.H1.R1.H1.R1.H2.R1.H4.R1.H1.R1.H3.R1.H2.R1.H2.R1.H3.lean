import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Finite geometric closure of the four-center, twenty-four-pair case. -/

open private Block Space Frame CriticalCore E2 L3 highPoints inc deg volume neighbors
  IsProper Colorable Frame.size Frame.linear Frame.size_le Frame.cover Frame.support_full
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.vertex_cover CriticalCore.high_degree_sum_pairs
  counts g2_nbr_card_eq_deg sum_card_le_of_sub
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
open private Obstruction Obstruction.frame Obstruction.core Obstruction.four Obstruction.eight_low
  quads eight_volume from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
open private frame_degree neigh_sym volume_sum from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

open private IsLinSpace IsLinSpace.mk sum_inc_card_sub_one_eq_11
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
open Finset
open scoped Classical

namespace E19TwentyFour

abbrev Point := Fin 12

private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

private def count12 (mask : Nat) : Nat := mask.bitIndices.length

private theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

private theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

private theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

private theorem encode12_lt (A : Finset (Fin 12)) : encode12 A < 4096 := by
  rw [show 4096 = 2^12 by decide]
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,_,rfl⟩ := (testBit_encode12_nat A j).mp h
  exact (not_lt_of_ge hj) i.isLt

private theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

private theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

private theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

private theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]


private def readMask (m : Nat) : List Point → Nat
  | [] => 0
  | i :: is => Nat.bit (m.testBit i.val) (readMask m is)

private theorem readMask_lt (m : Nat) (xs : List Point) :
    readMask m xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [readMask]
  | cons a l ih =>
    rw [List.length_cons, Nat.pow_succ]
    cases hb : m.testBit a.val <;> simp only [readMask, hb, Nat.bit, Bool.cond_false, Bool.cond_true] <;> omega

private theorem readMask_bit {m : Nat} {xs : List Point} {i : Nat} (hi : i < xs.length) :
    (readMask m xs).testBit i = m.testBit (xs[i]'hi).val := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => cases hb : m.testBit a.val <;> simp [readMask, hb, Nat.bit, Bool.cond_false, Bool.cond_true]
    | succ i =>
      have h := ih (i := i) (by simpa using hi)
      rw [readMask, Nat.testBit_add_one]
      cases hb : m.testBit a.val <;> simp only [hb, Nat.bit, Bool.toNat_false,
        Bool.toNat_true, List.getElem_cons_succ] <;>
        simpa [show (2 * readMask m l + 1) / 2 = readMask m l by omega,
          show (2 * readMask m l) / 2 = readMask m l by omega] using h

private def rowOrder : List Point := List.finRange 12

private noncomputable def rowEquiv {xs : List Point} (hx : xs.Perm rowOrder) : Point ≃ Point :=
  (finCongr (hx.length_eq.trans (by decide)).symm).trans
    (List.Nodup.getEquivOfForallMemList (l := xs)
      (hx.nodup_iff.mpr (by decide))
      (fun i => hx.mem_iff.mpr (by simp [rowOrder])))

private theorem decode_readMask (m : Nat) {xs : List Point} (hx : xs.Perm rowOrder) :
    decode12 (readMask m xs) = (decode12 m).map (rowEquiv hx).symm.toEmbedding := by
  ext i
  have hi : i.val < xs.length := by have h := hx.length_eq; change xs.length = 12 at h; omega
  simp only [decode12, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  rw [readMask_bit hi]
  change m.testBit (rowEquiv hx i).val = true ↔
    ∃ a, m.testBit a.val = true ∧ (rowEquiv hx).symm a = i
  constructor
  · intro h
    exact ⟨_, h, (rowEquiv hx).symm_apply_apply i⟩
  · rintro ⟨a, ha, he⟩
    rw [← he, Equiv.apply_symm_apply]
    exact ha

private def digit (a : Nat) : Nat := 4096 * count12 a + a

private def better (bs alt : List Nat) (ord : List Point) : Bool :=
  alt.isPerm bs && ord.isPerm rowOrder && (readMask 3840 ord == 3840) &&
    (bs.map digit).lex ((alt.map (fun a => readMask a ord)).map digit)

private def pop (m : Nat) : Nat := count12 m

private def refineRows (groups : List Nat) (c : Nat) : List Nat :=
  groups.flatMap fun g =>
    let yes := g &&& c
    let no := g ^^^ yes
    (if yes == 0 then [] else [yes]) ++ (if no == 0 then [] else [no])

private def groupMask (c : Nat) (groups : List Nat) : Nat :=
  groups.foldl (fun a g =>
    let n := pop g
    let k := pop (g &&& c)
    (a <<< n) ||| (((1 <<< k)-1) <<< (n-k))) 0

private def orderFromGroups (groups : List Nat) : List Point :=
  groups.reverse.flatMap fun g => rowOrder.filter fun i => g.testBit i.val

private def searchBetter (bs : List Nat) :
    List Nat → List Nat → List Nat → List Nat → Bool
  | [], _, _, _ => false
  | b :: tail, rem, rev, groups =>
    rem.any fun c =>
      if pop c != pop b then false
      else
        let v := groupMask c groups
        if b < v then
          better bs ((c :: rev).reverse ++ rem.erase c) (orderFromGroups (refineRows groups c))
        else v == b && searchBetter bs tail (rem.erase c) (c :: rev) (refineRows groups c)

private def smaller (bs : List Nat) : Bool :=
  searchBetter bs bs bs [] [3840, 255]

private theorem searchBetter_sound {bs ref rem rev : List Nat} {g : List Nat}
    (h : searchBetter bs ref rem rev g = true) :
    ∃ alt ord, better bs alt ord = true := by
  induction ref generalizing rem rev g with
  | nil => simp [searchBetter] at h
  | cons b tail ih =>
    simp only [searchBetter, List.any_eq_true] at h
    obtain ⟨c, _, h⟩ := h
    split at h
    · contradiction
    · split at h
      · exact ⟨_, _, h⟩
      · simp only [Bool.and_eq_true] at h
        exact ih h.2

private theorem lex_append {x y : List Nat} (hlen : x.length = y.length)
    (h : List.Lex (· < ·) x y) (a b : List Nat) :
    List.Lex (· < ·) (x ++ a) (y ++ b) := by
  induction h with
  | nil => simp at hlen
  | cons _ ih => exact .cons (ih (by simpa using hlen))
  | rel h => exact .rel h

private def Maximal (cs : List Nat) : Prop :=
  ∀ alt : List Nat, alt.Perm cs → ∀ ord : List Point, ord.Perm rowOrder → readMask 3840 ord = 3840 →
    ¬ List.Lex (· < ·) (cs.map digit) ((alt.map (fun a => readMask a ord)).map digit)

private theorem maximal_prefix (cs tail : List Nat) (h : Maximal (cs ++ tail)) :
    Maximal cs := by
  intro alt hp ord ho hm hl
  apply h (alt ++ tail) (hp.append_right tail) ord ho hm
  simp only [List.map_append]
  exact lex_append (by simpa using hp.length_eq.symm) hl _ _

private theorem smaller_false {cs : List Nat} (h : Maximal cs) : smaller cs = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨alt, ord, ho⟩ := searchBetter_sound hs
  simp only [better, Bool.and_eq_true, List.isPerm_iff, List.lex_eq_true_iff_lex,
    decide_eq_true_eq,beq_iff_eq] at ho
  exact h alt ho.1.1.1 ord ho.1.1.2 ho.1.2 ho.2

private def move (e : Point ≃ Point) (m : Nat) : Nat :=
  encode12 ((decode12 m).map e.toEmbedding)

private theorem decode_move (e : Point ≃ Point) (m : Nat) :
    decode12 (move e m) = (decode12 m).map e.toEmbedding :=
  decode12_encode12 _

private theorem move_bound (e : Point ≃ Point) (m : Nat) : move e m < 4096 :=
  encode12_lt _

private theorem move_size (e : Point ≃ Point) {m : Nat} (hm : m < 4096) :
    count12 (move e m) = count12 m := by
  have h := count12_encode12 (decode12 m)
  rw [encode12_decode12 hm] at h
  rw [move, count12_encode12, card_map, h]

private theorem move_comp (e f : Point ≃ Point) (m : Nat) :
    move f (move e m) = move (e.trans f) m := by
  unfold move
  rw [decode12_encode12, map_map]
  rfl

private theorem read_as_move {ord : List Point} (ho : ord.Perm rowOrder) (m : Nat) :
    readMask m ord = move (rowEquiv ho).symm m := by
  have hb := readMask_lt m ord
  rw [ho.length_eq] at hb
  change readMask m ord < 4096 at hb
  rw [← encode12_decode12 hb, decode_readMask m ho]
  rfl

private theorem exists_maximal_list (xs : List Nat) (hb : ∀ a ∈ xs, a < 4096) :
    ∃ cs : List Nat, ∃ p : List Nat, p.Perm xs ∧ ∃ e : Point ≃ Point,
      cs = p.map (move e) ∧ move e 3840 = 3840 ∧ Maximal cs := by
  let S : Finset (List Nat × Equiv.Perm Point) := xs.permutations.toFinset ×ˢ (univ.filter fun e => move e 3840 = 3840)
  let rank (z : List Nat × Equiv.Perm Point) := (z.1.map (move z.2)).map digit
  have hS : S.Nonempty := ⟨(xs, Equiv.refl Point),
    mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _)), mem_filter.mpr ⟨mem_univ _, by simp [move,encode12_decode12 (by decide : 3840 < 4096)]⟩⟩⟩
  obtain ⟨⟨p, e⟩, hp, hmax⟩ := Finset.exists_max_image S rank hS
  have hp' : p.Perm xs := List.mem_permutations.mp (List.mem_toFinset.mp (mem_product.mp hp).1)
  have hfix := (mem_filter.mp (mem_product.mp hp).2).2
  refine ⟨p.map (move e), p, hp', e, rfl, hfix, ?_⟩
  intro alt hperm ord hord hmark hlt
  let f := (rowEquiv hord).symm
  have he (a : Nat) (ha : a ∈ p) : move e.symm (move e a) = a := by
    rw [move_comp]
    have hh : e.trans e.symm = Equiv.refl Point := by ext x; simp
    rw [hh, move]
    simpa using encode12_decode12 (hb a (hp'.mem_iff.mp ha))
  let q := alt.map (move e.symm)
  have hpq : q.Perm p := by
    have hq := hperm.map (move e.symm)
    rw [List.map_map, show p.map (move e.symm ∘ move e) = p from
      (List.map_congr_left he).trans (List.map_id _)] at hq
    exact hq
  have hqS : (q, e.trans f) ∈ S :=
    mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (hpq.trans hp')), mem_filter.mpr ⟨mem_univ _, by rw [← move_comp,hfix,← read_as_move hord]; exact hmark⟩⟩
  have hqmax := hmax _ hqS
  change (q.map (move (e.trans f))).map digit ≤ (p.map (move e)).map digit at hqmax
  have hh (a : Nat) (ha : a ∈ alt) : move (e.trans f) (move e.symm a) = readMask a ord := by
    rw [move_comp, read_as_move]
    have heq : e.symm.trans (e.trans f) = f := by ext x; simp [f]
    rw [heq]
  dsimp only [q] at hqmax
  have hmaps : (alt.map (move e.symm)).map (move (e.trans f)) =
      alt.map (fun a => readMask a ord) := by
    rw [List.map_map]
    exact List.map_congr_left hh
  rw [hmaps] at hqmax
  exact (not_lt_of_ge hqmax) hlt

private theorem read_identity {a : Nat} (ha : a < 4096) :
    readMask a rowOrder = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hlen : rowOrder.length = 12 := by decide
  by_cases hj : j < 12
  · have hj' : j < rowOrder.length := hlen.symm ▸ hj
    rw [readMask_bit hj']
    simp [rowOrder]
  · have hpow : 2^12 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow)]
    apply Nat.testBit_lt_two_pow
    exact (by simpa only [hlen] using readMask_lt a rowOrder :
      readMask a rowOrder < 2^12).trans_le hpow

private theorem ordered_digits {cs : List Nat} (hb : ∀ a ∈ cs, a < 4096)
    (h : Maximal cs) : cs.Pairwise (fun a b => digit b ≤ digit a) := by
  have hs : ∀ alt : List Nat, alt.Perm cs →
      ¬ List.Lex (· < ·) (cs.map digit) (alt.map digit) := by
    intro alt hp hl
    apply h alt hp rowOrder (List.Perm.refl _) (by decide)
    have hid : alt.map (fun x => readMask x rowOrder) = alt :=
      (List.map_congr_left (fun c hc => read_identity (hb c (hp.mem_iff.mp hc)))).trans (List.map_id _)
    rwa [hid]
  clear h
  induction cs with
  | nil => simp
  | cons a as ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) ?_⟩
    · intro b hmem
      by_contra! hn
      let alt := b :: a :: as.erase b
      have hp : alt.Perm (a :: as) :=
        (List.Perm.swap a b (as.erase b)).trans ((List.cons_perm_iff_perm_erase.mpr
          ⟨hmem, List.Perm.refl _⟩).cons a)
      apply hs alt hp
      apply List.Lex.rel
      exact hn
    · intro alt hp hl
      exact hs (a :: alt) (hp.cons a) (.cons hl)


private def sameRows (p : List Nat) : Nat :=
  p.foldr (fun b eq => eq &&& (2047 ^^^ (b ^^^ (b >>> 1)))) 1919

private def badRows (eq c : Nat) : Nat := eq &&& c &&& (2047 ^^^ (c >>> 1))

private theorem sameRows_bit (p : List Nat) (j : Nat) :
    (sameRows p).testBit j = true ↔
      (j < 11 ∧ j ≠ 7) ∧ ∀ a ∈ p, a.testBit j = a.testBit (j+1) := by
  induction p with
  | nil =>
    change (1919 : Nat).testBit j = true ↔ _
    by_cases hj : j < 11
    · interval_cases j <;> decide
    · have hz := Nat.testBit_lt_two_pow
        (show 1919 < 2 ^ j from (by decide : 1919 < 2^11).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hz,hj]
  | cons a as ih =>
    change (sameRows as &&& (2047 ^^^ (a ^^^ (a >>> 1)))).testBit j = true ↔ _
    simp only [Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.add_comm 1 j, List.mem_cons]
    constructor
    · rintro ⟨⟨hj, ht⟩, he⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj.1] at he
      refine ⟨hj, fun b hb => ?_⟩
      rcases hb with rfl | hb
      · cases ha : b.testBit j <;> cases hb : b.testBit (j+1) <;> simp_all
      · exact ht _ hb
    · rintro ⟨hj, ht⟩
      refine ⟨⟨hj, fun b hb => ht b (Or.inr hb)⟩, ?_⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj.1, ht a (Or.inl rfl)]
      simp

private theorem rowEquiv_of_map (e : Point ≃ Point) :
    rowEquiv (Equiv.Perm.map_finRange_perm e : (rowOrder.map e).Perm rowOrder) = e := by
  apply Equiv.ext
  intro i
  change (((List.finRange 12).map e)[i.val]'(by simp [i.isLt])) = e i
  simp

private theorem encode_sum (A : Block) : encode12 A = ∑ i ∈ A, 2^i.val := by
  have he : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  rw [← Finset.sum_image (f := fun j : Nat => 2^j)
    (fun _ _ _ _ he => Fin.val_injective he), ← he]
  rw [List.sum_toFinset _ Nat.bitIndices_nodup]
  exact (Nat.sum_map_two_pow_bitIndices _).symm

private theorem move_swap_fixed (m : Nat) (hm : m < 4096) (i j : Point)
    (he : m.testBit i.val = m.testBit j.val) : move (Equiv.swap i j) m = m := by
  have hset : (decode12 m).map (Equiv.swap i j).toEmbedding = decode12 m := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    simp only [decode12, mem_filter, mem_univ, true_and]
    by_cases hi : v = i
    · subst v; simp [he]
    · by_cases hj : v = j
      · subst v; simp [hi, he]
      · simp [hi, hj]
  rw [move, hset, encode12_decode12 hm]

private theorem move_swap_increase (m : Nat) (hm : m < 4096) (i j : Point) (hij : i < j)
    (hi : m.testBit i.val = true) (hj : m.testBit j.val = false) :
    m < move (Equiv.swap i j) m := by
  let S := decode12 m
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  have hj' : j ∉ S := by simp [S, decode12, hj]
  have hS : insert i (S.erase i) = S := insert_erase hi'
  have hf : (S.erase i).map (Equiv.swap i j).toEmbedding = S.erase i := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    by_cases hvi : v = i
    · subst v; simp [hj']
    · by_cases hvj : v = j
      · subst v; simp [hvi, hj']
      · simp [hvi, hvj]
  have hswap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
    rw [← hS, Finset.map_insert, Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    rw [hS, hf]
  nth_rw 1 [← encode12_decode12 hm]
  change encode12 S < encode12 (S.map (Equiv.swap i j).toEmbedding)
  rw [hswap, encode_sum S, encode_sum (insert j (S.erase i)),
    Finset.sum_insert (fun hjS => hj' (mem_erase.mp hjS).2)]
  have hlhs : (∑ v ∈ S, 2^v.val) = 2^i.val + ∑ v ∈ S.erase i, 2^v.val := by
    have hsum := Finset.sum_insert (f := fun v : Point => 2^v.val) (Finset.notMem_erase i S)
    rwa [hS] at hsum
  rw [hlhs]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) hij) _

private theorem badRows_zero {p : List Nat} {c : Nat}
    (h : Maximal (p ++ [c])) (hp : ∀ a ∈ p ++ [c], a < 4096) :
    badRows (sameRows p) c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (0 : Nat).testBit j = false from Nat.zero_testBit _]
  apply Bool.eq_false_iff.mpr
  intro hbits
  rw [badRows, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.add_comm 1 j] at hbits
  have hparts := (Bool.and_eq_true _ _).mp hbits
  have hflip := hparts.2
  have hparts' := (Bool.and_eq_true _ _).mp hparts.1
  obtain ⟨hj, hpre⟩ := (sameRows_bit p j).mp hparts'.1
  have hc := hparts'.2
  rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj.1] at hflip
  have hc' : c.testBit (j+1) = false := by cases he : c.testBit (j+1) <;> simp_all
  let x : Point := ⟨j, by omega⟩
  let y : Point := ⟨j+1, by omega⟩
  let e := Equiv.swap x y
  let ord := rowOrder.map e
  have ho : ord.Perm rowOrder := Equiv.Perm.map_finRange_perm e
  have hr (a : Nat) : readMask a ord = move e a := by
    rw [read_as_move ho]
    have heq : rowEquiv ho = e := rowEquiv_of_map e
    change move (rowEquiv ho).symm a = move e a
    rw [heq]
    simp [e]
  have he : p.map (fun a => readMask a ord) = p :=
    (List.map_congr_left (fun a ha => (hr a).trans
      (move_swap_fixed a (hp _ (List.mem_append_left _ ha)) x y (hpre a ha)))).trans (List.map_id _)
  have hb : c < 4096 := hp c (by simp)
  have hlt : c < readMask c ord := by
    rw [hr]
    exact move_swap_increase c hb x y (by change j < j+1; omega) hc hc'
  have hsize : count12 (readMask c ord) = count12 c := (congrArg count12 (hr c)).trans (move_size e hb)
  have hmark : readMask 3840 ord = 3840 := by
    rw [hr]
    apply move_swap_fixed _ (by decide)
    change (3840 : Nat).testBit j = (3840 : Nat).testBit (j+1)
    have hne := hj.2
    have hh := hj.1
    interval_cases j <;> first | decide | contradiction
  apply h _ (List.Perm.refl _) ord ho hmark
  simp only [List.map_append, List.map_cons, List.map_nil, he]
  have hlt' : digit c < digit (readMask c ord) := by simp [digit, hsize, hlt]
  exact List.Lex.append_left _ (List.Lex.rel hlt') (p.map digit)



private def pts := List.range 12
private def highPts := [8, 9, 10, 11]
private def eid (i j : Nat) : Nat :=
  let k := max i j
  k * (k-1) / 2 + min i j

private def allEdges := pts.flatMap fun j => (List.range j).map fun i => (i,j)
private def lowEdges := (List.range 8).flatMap fun j => (List.range j).map fun i => (i,j)
private def edgeMask (i j : Nat) : Nat := 1 <<< eid i j

private def internalEdges (b : Nat) : List (Nat × Nat) :=
  b.bitIndices.flatMap fun j => (b.bitIndices.filter fun i => i < j && j < 12).map fun i => (i,j)

private def cut (bs : Nat) : Nat :=
  (internalEdges bs).foldl (fun a (i,j) => a ||| edgeMask i j) 0

private def cut3 (i j k : Nat) : Nat :=
  edgeMask i j ||| edgeMask i k ||| edgeMask j k

private def mask3 (i j k : Nat) : Nat := (1 <<< i) ||| (1 <<< j) ||| (1 <<< k)
private def allMask : Nat := (1 <<< 66)-1
private def fits (ps c : Nat) : Bool := (ps &&& c) == c
private def dropPairs (ps c : Nat) : Nat := ps ^^^ (ps &&& c)

private abbrev Weights := Nat

private def digitAt (w i : Nat) : Nat := w / 16^i % 16

private def packBits (b k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if b.testBit 0 then k else 0) + 16 * packBits (b >>> 1) k n

private def spread (b : Nat) : Nat :=
  let a := b % 4096
  let a := (a ||| (a <<< 24)) &&& 0x000000ff000000ff
  let a := (a ||| (a <<< 12)) &&& 0x000f000f000f000f
  let a := (a ||| (a <<< 6)) &&& 0x0303030303030303
  (a ||| (a <<< 3)) &&& 0x1111111111111111

private lemma packBits_scale (b k n : Nat) : packBits b k n = k * packBits b 1 n := by
  induction n generalizing b with
  | zero => simp [packBits]
  | succ n ih =>
    simp only [packBits,ih,Nat.mul_add,Nat.mul_left_comm k 16]
    cases b.testBit 0 <;> simp

private lemma packBits_mod (b k n : Nat) :
    packBits b k n = packBits (b % 2^n) k n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have he : ((b % 2^(n+1)) >>> 1) = ((b >>> 1) % 2^n) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
      simp only [show 1+i < n+1 ↔ i < n by omega]
    simp only [packBits,Nat.testBit_mod_two_pow,Nat.zero_lt_succ,decide_true,Bool.true_and,he]
    rw [← ih]

private def addWeight (w : Weights) (b k : Nat) : Weights := w + k * spread b

private lemma digitAt_div (w i : Nat) : digitAt w i = w / 16^i % 16 := rfl

private lemma digitAt_zero (w : Nat) : digitAt w 0 = w % 16 := by simp [digitAt_div]

private lemma digitAt_succ (w i : Nat) : digitAt w (i+1) = digitAt (w/16) i := by
  rw [digitAt_div,digitAt_div,Nat.div_div_eq_div_mul,Nat.pow_succ']

private lemma digitAt_add (x y i : Nat)
    (h : ∀ j ≤ i, digitAt x j + digitAt y j < 16) :
    digitAt (x+y) i = digitAt x i + digitAt y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simp only [digitAt_zero] at h0 ⊢
    rw [Nat.add_mod x y 16, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [digitAt_zero] at h0
    have hd : (x+y)/16 = x/16 + y/16 := by omega
    simp only [digitAt_succ,hd]
    apply ih
    intro j hj
    rw [← digitAt_succ,← digitAt_succ]
    exact h (j+1) (Nat.succ_le_succ hj)

private lemma digitAt_packBits (b k n i : Nat) (hi : i < n) (hk : k < 16) :
    digitAt (packBits b k n) i = if b.testBit i then k else 0 := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    have hh : (if b.testBit 0 then k else 0) < 16 := by split <;> omega
    cases i with
    | zero =>
      rw [packBits,digitAt_zero]
      omega
    | succ i =>
      have ht : ((if b.testBit 0 then k else 0) + 16*packBits (b >>> 1) k n)/16 =
          packBits (b >>> 1) k n := by omega
      rw [packBits,digitAt_succ,ht,ih (b >>> 1) i (by omega),
        Nat.testBit_shiftRight, Nat.add_comm]

private def highCheckMask : Nat := 0xcccc00000000

private def whighOK (w : Weights) : Bool := (w &&& highCheckMask) == 0

private lemma whigh_of_bounds (w : Weights)
    (h : ∀ i ∈ highPts, digitAt w i ≤ 3) : whighOK w = true := by
  have hb (i k : Nat) (hi : i ∈ highPts) (hk2 : 2 ≤ k) (hk4 : k < 4) :
      w.testBit (4*i+k) = false := by
    have hd : (digitAt w i).testBit k = w.testBit (4*i+k) := by
      rw [digitAt_div,show (16 : Nat)^i = 2^(4*i) from (Nat.pow_mul 2 4 i).symm,
        show (16 : Nat) = 2^4 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
      simp [hk4,Nat.add_comm k]
    rw [← hd]
    exact Nat.testBit_lt_two_pow
      ((show digitAt w i < 2^2 by have := h i hi; omega).trans_le
        (Nat.pow_le_pow_right (by decide) hk2))
  rw [whighOK,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases hm : highCheckMask.testBit j
  · simp
  · have hl : highCheckMask.bitIndices = [34,35,38,39,42,43,46,47] := by decide
    have hj := Nat.mem_bitIndices.mpr hm
    rw [hl] at hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hb 8 2 (by decide) (by decide) (by decide)
    · simpa using hb 8 3 (by decide) (by decide) (by decide)
    · simpa using hb 9 2 (by decide) (by decide) (by decide)
    · simpa using hb 9 3 (by decide) (by decide) (by decide)
    · simpa using hb 10 2 (by decide) (by decide) (by decide)
    · simpa using hb 10 3 (by decide) (by decide) (by decide)
    · simpa using hb 11 2 (by decide) (by decide) (by decide)
    · simpa using hb 11 3 (by decide) (by decide) (by decide)

private def tallTriples :=
  (List.range 4096).filter fun b => pop b == 3 && pop (b &&& 255) ≤ 1

private def tallPool : List (Nat × Nat) := [(769, 17661173956608), (770, 17730161868800), (772, 17868137693184), (776, 18144089341952), (784, 18695992639488), (800, 19799799234560), (832, 22007412424704), (896, 26422638804992), (1281, 9042383895265280), (1282, 9077568535789568), (1284, 9147937816838144), (1288, 9288676378935296), (1296, 9570153503129600), (1312, 10133107751518208), (1344, 11259016248295424), (1408, 13510833241849856), (1537, 18049651601047552), (1538, 18084904692613120), (1540, 18155410875744256), (1544, 18296423242006528), (1552, 18578447974531072), (1568, 19142497439580160), (1600, 20270596369678336), (1664, 22526794229874688), (1792, 27039189950267392), (2305, 9259400834142175232), (2306, 9295429631429574656), (2308, 9367487226004373504), (2312, 9511602415153971200), (2320, 9799832793453166592), (2336, 10376293550051557376), (2368, 11529215063248338944), (2432, 13835058089641902080), (2561, 18482772939447992320), (2562, 18518801805186433024), (2564, 18590859536663314432), (2568, 18734974999617077248), (2576, 19023205925524602880), (2592, 19599667777339654144), (2624, 20752591480969756672), (2688, 23058438888229961728), (2816, 27670133702750371840), (3073, 36929552128810156032), (3074, 36965616110201208832), (3076, 37037744072983314432), (3080, 37181999998547525632), (3088, 37470511849675948032), (3104, 38047535551932792832), (3136, 39201582956446482432), (3200, 41509677765473861632), (3328, 46125867383528620032), (3584, 55358246619638136832)]

private lemma count12_step (n : Nat) : count12 n = n % 2 + count12 (n / 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have he : n = 2 * (n / 2) := by omega
    conv_lhs => rw [he]
    simp [count12,h] <;> omega
  · have he : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [he]
    simp [count12,h] <;> omega

private def nibbleCounts : Nat := 4841987667533046032

private lemma count12_nibble (n : Nat) :
    count12 (n % 16) = digitAt nibbleCounts (n % 16) := by
  have ht : ∀ i : Fin 16, count12 i.val = digitAt nibbleCounts i.val := by decide
  exact ht ⟨n%16,Nat.mod_lt _ (by decide)⟩

private lemma nibble_cut (n : Nat) :
    count12 n = count12 (n % 16) + count12 (n / 16) := by
  have hd (i : Nat) :
      count12 i = i%2 + (i/2)%2 + (i/4)%2 + (i/8)%2 + count12 (i/16) := by
    calc
      count12 i = i%2 + count12 (i/2) := count12_step _
      _ = i%2 + ((i/2)%2 + count12 (i/4)) := by rw [count12_step (i/2),Nat.div_div_eq_div_mul]
      _ = i%2 + ((i/2)%2 + ((i/4)%2 + count12 (i/8))) := by rw [count12_step (i/4),Nat.div_div_eq_div_mul]
      _ = _ := by rw [count12_step (i/8),Nat.div_div_eq_div_mul,show 8*2=16 by decide]; omega
  rw [hd n,hd (n%16),show (n%16)/16 = 0 by omega]
  simp [count12]
  omega

private def nibbleCount (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => digitAt nibbleCounts (n%16) + nibbleCount (n/16) k

private lemma nibbleCount_eq {n k : Nat} (h : n < 16^k) : nibbleCount n k = count12 n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    simp [nibbleCount,count12]
  | succ k ih =>
    rw [nibbleCount,ih (by rw [Nat.pow_succ] at h; omega),← count12_nibble,← nibble_cut]

private def strongRowLogic (ps : Nat) (dlo : Nat → Nat) (i d : Nat) (small : Bool) : Nat :=
  (pts.filter fun j => j != i && ps.testBit (eid i j) &&
    (8 ≤ j || (14 ≤ d + dlo j && (!small || d != 8 || 7 ≤ dlo j)))).length


private def packPred (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (if f n then 2^n else 0) ||| packPred f n

private lemma packPred_bit (f : Nat → Bool) (n i : Nat) :
    (packPred f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [packPred]
  | succ n ih =>
    rw [packPred,Nat.testBit_or,ih]
    by_cases he : i = n
    · subst i
      cases hf : f n <;> simp [hf, Nat.testBit_two_pow]
    · have hh : i < n+1 ↔ i < n := by omega
      cases hf : f n <;> simp [hf, Nat.testBit_two_pow, he,Ne.symm he,hh]

private lemma packPred_lt (f : Nat → Bool) (n : Nat) : packPred f n < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  simp [packPred_bit,Nat.not_lt.mpr hj]

private def rowLowMask (ps i : Nat) : Nat := (ps / 2^(i*(i-1)/2)) % 256

private lemma rowLowMask_bit (ps i j : Nat) (hj : j < 8) (hi : 8 ≤ i) :
    (rowLowMask ps i).testBit j = ps.testBit (eid i j) := by
  rw [rowLowMask,show (256 : Nat) = 2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    eid,max_eq_left (by omega : j ≤ i),min_eq_right (by omega : j ≤ i),Nat.add_comm j]
  simp [hj]

private lemma mask8_count {m : Nat} (hm : m < 256) :
    count12 m = ((List.range 8).filter (fun j => m.testBit j)).length := by
  have he : m.bitIndices.toFinset = ((List.range 8).filter (fun j => m.testBit j)).toFinset := by
    ext j
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,Nat.mem_bitIndices]
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    by_contra! hj
    have hp : (2 : Nat)^8 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    have hn := Nat.testBit_lt_two_pow (hm.trans_le hp)
    exact Bool.noConfusion (h.symm.trans hn)
  have e := congrArg Finset.card he
  simpa only [count12,List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    List.toFinset_card_of_nodup (List.nodup_range.filter _)] using e

private def lowOK (dlo : Nat → Nat) (d : Nat) (small : Bool) (j : Nat) : Bool :=
  (14 ≤ d + dlo j && (!small || d != 8 || 7 ≤ dlo j))


private def rowLowCount (ps i : Nat) (f : Nat → Bool) : Nat :=
  nibbleCount (rowLowMask ps i &&& packPred f 8) 2

private lemma rowLowCount_eq (ps i : Nat) (f : Nat → Bool) (hi : 8 ≤ i) :
    rowLowCount ps i f = ((List.range 8).filter fun j => ps.testBit (eid i j) && f j).length := by
  have hm : rowLowMask ps i &&& packPred f 8 < 256 :=
    Nat.and_le_right.trans_lt (packPred_lt _ 8)
  rw [rowLowCount,nibbleCount_eq (k := 2) hm,mask8_count hm]
  congr 1
  apply List.filter_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  simp [rowLowMask_bit _ _ _ hj' hi,Nat.testBit_and,packPred_bit,hj']

private def badPoint (w j d : Nat) : Bool :=
  (11 - digitAt w j + d < 14 || (d == 8 && 11 - digitAt w j < 7))

private def rowDeg (ps i : Nat) : Nat :=
  if 8 ≤ i then
    (highPts.filter fun j => j != i && ps.testBit (eid i j)).length +
      rowLowCount ps i (fun _ => true)
  else (pts.filter fun j => j != i && ps.testBit (eid i j)).length

private lemma rowDeg_eq (ps i : Nat) :
    rowDeg ps i = (pts.filter fun j => j != i && ps.testBit (eid i j)).length := by
  by_cases hi : 8 ≤ i
  · have hpts : pts = List.range 8 ++ highPts := by decide
    have hlow (j : Nat) (hj : j ∈ List.range 8) :
        (ps.testBit (eid i j) && true) = (j != i && ps.testBit (eid i j)) := by
      have hj' := List.mem_range.mp hj
      have hne : (j != i) = true := bne_iff_ne.mpr (by omega)
      simp [hne]
    rw [rowDeg,if_pos hi,rowLowCount_eq _ _ _ hi,hpts,List.filter_append,List.length_append,
      List.filter_congr hlow,Nat.add_comm]
  · simp [rowDeg,hi]

private def bad (ps : Nat) (w : Weights) (i d : Nat) : Nat :=
  if 8 ≤ i then rowLowCount ps i (fun j => badPoint w j d)
  else ((List.range 8).filter fun j => ps.testBit (eid i j) && badPoint w j d).length

private lemma bad_eq (ps : Nat) (w : Weights) (i d : Nat) :
    bad ps w i d = ((List.range 8).filter fun j => ps.testBit (eid i j) && badPoint w j d).length := by
  by_cases hi : 8 ≤ i
  · rw [bad,if_pos hi,rowLowCount_eq _ _ _ hi]
  · simp [bad,hi]

private def canDegree (ps : Nat) (w : Weights) (i d : Nat) : Bool :=
  let b := bad ps w i d
  d+b ≤ 11-digitAt w i && 2*d+b ≤ 11+rowDeg ps i

private def okFull (ps : Nat) (w : Weights) : Bool :=
  (highPts.map (fun i => 11-digitAt w i)).sum ≤ 37 &&
  (List.range 8).all (fun j => 11-digitAt w j ≤ 7) &&
  highPts.all (fun i =>
    (List.range 8).all fun j => !ps.testBit (eid i j) ||
      (11-digitAt w i)+(11-digitAt w j) ≥ 14)

private def possible (q skipped ps : Nat) (w : Weights) : Bool :=
  (q == 3 && skipped == 0 && okFull ps w) ||
    (skipped ≤ (if q == 3 then 3 else 2) &&
      highPts.all (fun i => canDegree ps w i 8 || canDegree ps w i 9 || canDegree ps w i 10))

private def lowRow (ps i : Nat) : Nat :=
  ((List.range 8).filter fun j => j != i && ps.testBit (eid i j)).length

private def lowCeiling (ps : Nat) (w : Weights) (i : Nat) : Nat :=
  11 - digitAt w i - ((lowRow ps i + 1)/2)

private def strongRow (ps : Nat) (dlo : Nat → Nat) (i d : Nat) (small : Bool) : Nat :=
  if 8 ≤ i then
    (highPts.filter fun j => j != i && ps.testBit (eid i j)).length +
      nibbleCount (rowLowMask ps i &&& packPred (lowOK dlo d small) 8) 2
  else strongRowLogic ps dlo i d small

private lemma strongRow_eq (ps : Nat) (dlo : Nat → Nat) (i d : Nat) (small : Bool) :
    strongRow ps dlo i d small = strongRowLogic ps dlo i d small := by
  by_cases hi : 8 ≤ i
  · have hpts : pts = List.range 8 ++ highPts := by decide
    have hlo (j : Nat) (hj : j ∈ List.range 8) :
        (j != i && ps.testBit (eid i j) && (decide (8 ≤ j) || lowOK dlo d small j)) =
          (rowLowMask ps i &&& packPred (lowOK dlo d small) 8).testBit j := by
      have hj' := List.mem_range.mp hj
      have hne : j ≠ i := by omega
      have hn : (j != i) = true := bne_iff_ne.mpr hne
      simp [rowLowMask_bit _ _ _ hj' hi,Nat.testBit_and,packPred_bit,lowOK,hj',hn,
        Nat.not_le.mpr hj']
    have hhi (j : Nat) (hj : j ∈ highPts) :
        (j != i && ps.testBit (eid i j) && (decide (8 ≤ j) || lowOK dlo d small j)) =
          (j != i && ps.testBit (eid i j)) := by
      have hj' : 8 ≤ j := by simp [highPts] at hj; omega
      simp [hj',lowOK]
    have hm : rowLowMask ps i &&& packPred (lowOK dlo d small) 8 < 256 :=
      Nat.and_le_right.trans_lt (packPred_lt _ 8)
    rw [strongRow,if_pos hi,nibbleCount_eq (k := 2) hm,mask8_count hm,strongRowLogic,hpts,
      List.filter_append,List.length_append]
    change _ = ((List.range 8).filter (fun j =>
      j != i && ps.testBit (eid i j) && (decide (8 ≤ j) || lowOK dlo d small j))).length +
      (highPts.filter (fun j => j != i && ps.testBit (eid i j) &&
        (decide (8 ≤ j) || lowOK dlo d small j))).length
    rw [List.filter_congr hlo,List.filter_congr hhi,Nat.add_comm]
  · simp [strongRow,hi]

private def densePossible (ps : Nat) (w : Weights) (dlo : Nat → Nat) : Bool :=
  (List.range 8).all (fun i => 4 ≤ digitAt w i + rowDeg ps i / 2) &&
  highPts.all (fun i => 5 ≤ strongRow ps (fun j => min 7 (dlo j)) i (11-digitAt w i) false)

private def earlyPossible (q skipped ps : Nat) (w : Weights) : Bool :=
  let dlo := lowCeiling ps w
  (q == 3 && skipped == 0 && densePossible ps w dlo) ||
    (skipped ≤ (if q == 3 then 3 else 2) &&
      highPts.all (fun i => [8,9,10].any (fun d =>
        d ≤ 11-digitAt w i && 2*d ≤ 11+strongRow ps dlo i d true)))

private def finishPairs (ps : Nat) : List Nat :=
  (allEdges.filter fun (i,j) => 8 ≤ j && ps.testBit (eid i j)).map
    fun (i,j) => (1 <<< i) ||| (1 <<< j)

private def branchLow (ps i j : Nat) : List Nat :=
  pts.filter fun k => k != i && k != j && fits ps (cut3 i j k)

private def quadCandidates : List Nat := [3840, 3712, 3648, 3616, 3600, 3592, 3588, 3586, 3585, 3456, 3392, 3360, 3344, 3336, 3332, 3330, 3329, 3264, 3232, 3216, 3208, 3204, 3202, 3201, 3168, 3152, 3144, 3140, 3138, 3137, 3120, 3112, 3108, 3106, 3105, 3096, 3092, 3090, 3089, 3084, 3082, 3081, 3078, 3077, 3075, 2944, 2880, 2848, 2832, 2824, 2820, 2818, 2817, 2752, 2720, 2704, 2696, 2692, 2690, 2689, 2656, 2640, 2632, 2628, 2626, 2625, 2608, 2600, 2596, 2594, 2593, 2584, 2580, 2578, 2577, 2572, 2570, 2569, 2566, 2565, 2563, 2496, 2464, 2448, 2440, 2436, 2434, 2433, 2400, 2384, 2376, 2372, 2370, 2369, 2352, 2344, 2340, 2338, 2337, 2328, 2324, 2322, 2321, 2316, 2314, 2313, 2310, 2309, 2307, 2272, 2256, 2248, 2244, 2242, 2241, 2224, 2216, 2212, 2210, 2209, 2200, 2196, 2194, 2193, 2188, 2186, 2185, 2182, 2181, 2179, 2160, 2152, 2148, 2146, 2145, 2136, 2132, 2130, 2129, 2124, 2122, 2121, 2118, 2117, 2115, 2104, 2100, 2098, 2097, 2092, 2090, 2089, 2086, 2085, 2083, 2076, 2074, 2073, 2070, 2069, 2067, 2062, 2061, 2059, 2055, 1920, 1856, 1824, 1808, 1800, 1796, 1794, 1793, 1728, 1696, 1680, 1672, 1668, 1666, 1665, 1632, 1616, 1608, 1604, 1602, 1601, 1584, 1576, 1572, 1570, 1569, 1560, 1556, 1554, 1553, 1548, 1546, 1545, 1542, 1541, 1539, 1472, 1440, 1424, 1416, 1412, 1410, 1409, 1376, 1360, 1352, 1348, 1346, 1345, 1328, 1320, 1316, 1314, 1313, 1304, 1300, 1298, 1297, 1292, 1290, 1289, 1286, 1285, 1283, 1248, 1232, 1224, 1220, 1218, 1217, 1200, 1192, 1188, 1186, 1185, 1176, 1172, 1170, 1169, 1164, 1162, 1161, 1158, 1157, 1155, 1136, 1128, 1124, 1122, 1121, 1112, 1108, 1106, 1105, 1100, 1098, 1097, 1094, 1093, 1091, 1080, 1076, 1074, 1073, 1068, 1066, 1065, 1062, 1061, 1059, 1052, 1050, 1049, 1046, 1045, 1043, 1038, 1037, 1035, 1031, 960, 928, 912, 904, 900, 898, 897, 864, 848, 840, 836, 834, 833, 816, 808, 804, 802, 801, 792, 788, 786, 785, 780, 778, 777, 774, 773, 771, 736, 720, 712, 708, 706, 705, 688, 680, 676, 674, 673, 664, 660, 658, 657, 652, 650, 649, 646, 645, 643, 624, 616, 612, 610, 609, 600, 596, 594, 593, 588, 586, 585, 582, 581, 579, 568, 564, 562, 561, 556, 554, 553, 550, 549, 547, 540, 538, 537, 534, 533, 531, 526, 525, 523, 519, 480, 464, 456, 452, 450, 449, 432, 424, 420, 418, 417, 408, 404, 402, 401, 396, 394, 393, 390, 389, 387, 368, 360, 356, 354, 353, 344, 340, 338, 337, 332, 330, 329, 326, 325, 323, 312, 308, 306, 305, 300, 298, 297, 294, 293, 291, 284, 282, 281, 278, 277, 275, 270, 269, 267, 263, 240, 232, 228, 226, 225, 216, 212, 210, 209, 204, 202, 201, 198, 197, 195, 184, 180, 178, 177, 172, 170, 169, 166, 165, 163, 156, 154, 153, 150, 149, 147, 142, 141, 139, 135, 120, 116, 114, 113, 108, 106, 105, 102, 101, 99, 92, 90, 89, 86, 85, 83, 78, 77, 75, 71, 60, 58, 57, 54, 53, 51, 46, 45, 43, 39, 30, 29, 27, 23, 15]

private def quadStep (ws : Weights) (ps : Nat) (pre : List Nat) : List Nat :=
  quadCandidates.filter fun b =>
    (match pre.getLast? with | none => true | some a => b < a) &&
    badRows (sameRows pre) b == 0 && fits ps (cut b) &&
    whighOK (addWeight ws b 2) && !smaller (pre ++ [b])

private def roots (q : Nat) : List (List Nat × Nat × Weights) := go q [] allMask (0)
where go : Nat → List Nat → Nat → Weights → List (List Nat × Nat × Weights)
  | 0, pre, ps, w => [(pre,ps,w)]
  | n+1, pre, ps, w => (quadStep w ps pre).flatMap fun b =>
    go n (pre ++ [b]) (dropPairs ps (cut b)) (addWeight w b 2)

private def passNats {α : Type} (a b : Nat) (next : Nat → Nat → α) : α :=
  match a, b with
  | 0, 0 => next 0 0
  | 0, b+1 => next 0 (b+1)
  | a+1, 0 => next (a+1) 0
  | a+1, b+1 => next (a+1) (b+1)

private lemma passNats_eq {α : Type} (a b : Nat) (next : Nat → Nat → α) :
    passNats a b next = next a b := by
  cases a <;> cases b <;> rfl

private def finishT (q skipped : Nat) (final : Nat → Weights → List Nat → Bool) :
    Nat → List (Nat × Nat) → Nat → Weights → List Nat → Bool :=
  Nat.rec (motive := fun _ => List (Nat × Nat) → Nat → Weights → List Nat → Bool)
    (fun _ ps w bs => !possible q skipped ps w || final ps w bs)
    (fun _ recur pool ps w bs =>
      !earlyPossible q skipped ps w ||
      let eligible := pool.filter fun p => fits ps p.2 && whighOK (addWeight w p.1 1)
      eligible.all fun p =>
        passNats (dropPairs ps p.2) (addWeight w p.1 1) (fun nextPs nextW =>
          recur (eligible.filter (fun z => z.1 < p.1)) nextPs nextW (p.1 :: bs)))

private lemma finishT_zero {q skipped final pool ps w bs} :
    finishT q skipped final 0 pool ps w bs =
      (!possible q skipped ps w || final ps w bs) := rfl

private lemma finishT_succ {q skipped final t pool ps w bs} :
    finishT q skipped final (t+1) pool ps w bs =
      (!earlyPossible q skipped ps w ||
        let eligible := pool.filter fun p => fits ps p.2 && whighOK (addWeight w p.1 1)
        eligible.all fun p =>
          finishT q skipped final t (eligible.filter (fun z => z.1 < p.1))
            (dropPairs ps p.2) (addWeight w p.1 1) (p.1 :: bs)) := by
  simp only [finishT,passNats_eq]


private def lowCount (ps : Nat) : Nat := nibbleCount (ps % (2^28)) 7

private lemma lowCount_eq_slow (ps : Nat) : lowCount ps = (ps &&& (2^28-1)).bitIndices.length := by
  rw [lowCount, nibbleCount_eq (by
    have h : 16^7 = 2^28 := by decide
    rw [h]
    exact Nat.mod_lt _ (by decide)), Nat.and_two_pow_sub_one_eq_mod]
  rfl

private def lowTrianglePool : List (Nat × Nat) := [(7, 7), (11, 25), (13, 42), (14, 52), (19, 193), (21, 322), (22, 388), (25, 584), (26, 656), (28, 800), (35, 3073), (37, 5122), (38, 6148), (41, 9224), (42, 10256), (44, 12320), (49, 17472), (50, 18560), (52, 20736), (56, 25088), (67, 98305), (69, 163842), (70, 196612), (73, 294920), (74, 327696), (76, 393248), (81, 557120), (82, 589952), (84, 655616), (88, 786944), (97, 1082368), (98, 1116160), (100, 1183744), (104, 1318912), (112, 1589248), (131, 6291457), (133, 10485762), (134, 12582916), (137, 18874376), (138, 20971536), (140, 25165856), (145, 35651648), (146, 37748864), (148, 41943296), (152, 50332160), (161, 69207040), (162, 71305216), (164, 75501568), (168, 83894272), (176, 100679680), (193, 136347648), (194, 138477568), (196, 142737408), (200, 151257088), (208, 168296448), (224, 202375168)]

private def lowTriangleCount (ps : Nat) : Nat := lowTrianglePool.countP (fun p => fits ps p.2)


private def samePointRows (bs : List Nat) (i j : Nat) : Bool :=
  bs.all (fun b => b.testBit i == b.testBit j)

private def swapCandidate (used i j k v : Nat) : Bool :=
  decide (((8 ≤ k) ↔ (8 ≤ v)) ∧ v ≠ i ∧ v ≠ j) && !used.testBit v

private def canonicalNext (bs : List Nat) (used i j k : Nat) : Bool :=
  used.testBit k ||
    pts.all (fun v => !swapCandidate used i j k v || v ≤ k || !samePointRows bs k v)

private lemma point_rows {bs : List Nat} {i j : Nat} :
    samePointRows bs i j = true ↔ ∀ b ∈ bs, b.testBit i = b.testBit j := by
  simp only [samePointRows,List.all_eq_true,beq_iff_eq]

private def finishL (q : Nat) (final : Nat → Weights → List Nat → Bool) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → Weights → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Weights → List Nat → Bool)
    (fun t skipped _ ps w bs => finishT q skipped final t tallPool ps w bs)
    (fun (i,j) _ recur t skipped used ps w bs =>
      if !ps.testBit (eid i j) then
        recur t skipped used ps w bs
      else if lowCount ps + skipped > 3+3*t then true
      else if t ≤ 4 && !earlyPossible q skipped ps w then true
      else if t ≤ 5 && t+3 < lowCount ps+skipped &&
        t+3+2*lowTriangleCount ps < lowCount ps+skipped then true
      else
        (skipped == 3 || passNats (dropPairs ps (edgeMask i j))
          (addWeight w ((1 <<< i) ||| (1 <<< j)) 1) (fun nextPs nextW =>
            recur t (skipped+1) (used ||| ((1 <<< i) ||| (1 <<< j))) nextPs nextW bs)) &&
        (t == 0 || (branchLow ps i j).all fun k =>
          let b := mask3 i j k
          !canonicalNext bs used i j k || !whighOK (addWeight w b 1) ||
            passNats (dropPairs ps (cut3 i j k)) (addWeight w b 1) (fun nextPs nextW =>
              recur (t-1) skipped used nextPs nextW (b :: bs))))

private lemma finishL_nil {q final t skipped used ps w bs} :
    finishL q final [] t skipped used ps w bs = finishT q skipped final t tallPool ps w bs := rfl

private lemma finishL_cons {q final i j rest t skipped used ps w bs} :
    finishL q final ((i,j)::rest) t skipped used ps w bs =
      (if !ps.testBit (eid i j) then
        finishL q final rest t skipped used ps w bs
      else if lowCount ps + skipped > 3+3*t then true
      else if t ≤ 4 && !earlyPossible q skipped ps w then true
      else if t ≤ 5 && t+3 < lowCount ps+skipped &&
        t+3+2*lowTriangleCount ps < lowCount ps+skipped then true
      else
        (skipped == 3 || finishL q final rest t (skipped+1) (used ||| ((1 <<< i) ||| (1 <<< j))) (dropPairs ps (edgeMask i j))
          (addWeight w ((1 <<< i) ||| (1 <<< j)) 1) bs) &&
        (t == 0 || (branchLow ps i j).all fun k =>
          let b := mask3 i j k
          !canonicalNext bs used i j k || !whighOK (addWeight w b 1) ||
            finishL q final rest (t-1) skipped used (dropPairs ps (cut3 i j k))
              (addWeight w b 1) (b :: bs))) := by
  simp only [finishL,passNats_eq]

private def insertBy {α : Type} (r : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if r a b then a :: b :: bs else b :: insertBy r a bs

private def sortBy {α : Type} (r : α → α → Bool) (xs : List α) : List α :=
  xs.foldr (insertBy r) []

private lemma insertBy_perm {α : Type} (r : α → α → Bool) (a : α) (xs : List α) :
    (insertBy r a xs).Perm (a :: xs) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    unfold insertBy
    split
    · rfl
    · exact (ih.cons b).trans (List.Perm.swap a b bs)

private lemma sortBy_perm {α : Type} (r : α → α → Bool) (xs : List α) :
    (sortBy r xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    exact (insertBy_perm r a (sortBy r as)).trans (ih.cons a)

private def orderTable : List (List Nat × List (Nat × Nat)) := [
  ([3840, 240, 142], [(0, 3), (0, 1), (2, 4), (0, 4), (1, 5), (1, 4), (3, 5), (1, 6), (0, 7), (3, 4), (2, 5), (0, 2), (3, 6), (0, 6), (0, 5), (2, 6), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3840, 240, 15], [(0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (0, 7), (1, 7), (2, 7), (3, 7), (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3712, 480, 156], [(0, 7), (1, 7), (1, 6), (0, 5), (0, 6), (4, 5), (3, 6), (2, 6), (4, 6), (1, 4), (0, 2), (0, 4), (3, 5), (1, 3), (0, 1), (0, 3), (1, 2), (1, 5), (2, 5), (2, 3), (2, 4), (3, 4), (5, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3712, 480, 92], [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (0, 6), (1, 6), (4, 5), (3, 5), (0, 1), (0, 3), (1, 5), (0, 4), (1, 2), (0, 2), (2, 5), (0, 5), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (2, 6), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)]),
  ([3712, 480, 30], [(0, 7), (2, 7), (3, 7), (1, 7), (4, 6), (4, 7), (4, 5), (3, 5), (1, 6), (2, 6), (3, 6), (1, 5), (2, 5), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)]),
  ([3712, 368, 204], [(4, 7), (5, 7), (1, 7), (0, 7), (0, 4), (1, 4), (2, 4), (3, 4), (0, 6), (1, 6), (3, 5), (1, 3), (0, 5), (1, 5), (2, 5), (0, 2), (0, 3), (1, 2), (0, 1), (2, 3), (4, 5), (2, 6), (3, 6), (4, 6), (5, 6), (2, 7), (3, 7), (6, 7)]),
  ([3712, 368, 142], [(0, 7), (5, 7), (4, 7), (6, 7), (0, 4), (0, 6), (1, 5), (2, 4), (3, 5), (1, 6), (3, 6), (3, 4), (0, 5), (0, 1), (0, 2), (2, 6), (2, 5), (0, 3), (1, 4), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6), (1, 7), (2, 7), (3, 7)]),
  ([3712, 368, 78], [(6, 7), (0, 7), (4, 7), (5, 7), (2, 7), (1, 7), (3, 7), (0, 6), (3, 4), (2, 4), (0, 2), (1, 4), (2, 5), (1, 5), (0, 1), (0, 3), (3, 5), (0, 5), (0, 4), (1, 2), (1, 3), (2, 3), (4, 5), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]),
  ([3712, 368, 15], [(6, 7), (5, 7), (4, 7), (1, 7), (3, 7), (0, 7), (2, 7), (3, 5), (1, 4), (0, 4), (1, 6), (2, 6), (2, 4), (3, 6), (0, 5), (0, 6), (1, 5), (3, 4), (2, 5), (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6)]),
  ([3712, 240, 142], [(0, 7), (0, 3), (0, 4), (0, 1), (3, 4), (3, 6), (2, 4), (1, 6), (0, 2), (1, 4), (2, 5), (1, 5), (3, 5), (2, 6), (0, 5), (0, 6), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3712, 240, 78], [(0, 7), (2, 7), (1, 7), (3, 7), (0, 1), (0, 3), (2, 5), (1, 4), (3, 4), (3, 5), (0, 5), (0, 2), (1, 5), (2, 4), (0, 4), (0, 6), (1, 2), (1, 3), (2, 3), (4, 5), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3712, 240, 15], [(0, 7), (1, 7), (2, 7), (3, 7), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3712, 120, 71], [(6, 7), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (0, 5), (1, 5), (2, 5), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]),
  ([3264, 928, 156], [(5, 6), (1, 7), (0, 7), (0, 6), (1, 5), (1, 6), (2, 5), (0, 5), (0, 1), (2, 6), (0, 3), (4, 6), (1, 3), (1, 4), (1, 2), (4, 5), (3, 6), (3, 5), (0, 4), (0, 2), (2, 3), (2, 4), (3, 4), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 928, 120], [(3, 7), (4, 7), (2, 7), (2, 5), (0, 7), (1, 7), (0, 1), (2, 6), (1, 4), (0, 2), (0, 3), (1, 2), (1, 3), (0, 5), (0, 6), (2, 3), (2, 4), (1, 5), (1, 6), (0, 4), (3, 4), (3, 5), (4, 5), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)]),
  ([3264, 928, 92], [(5, 6), (1, 7), (0, 7), (4, 7), (3, 7), (2, 7), (0, 5), (0, 4), (1, 3), (0, 6), (0, 3), (0, 2), (1, 2), (1, 5), (4, 5), (2, 5), (3, 5), (0, 1), (1, 6), (1, 4), (2, 3), (2, 4), (3, 4), (2, 6), (3, 6), (4, 6), (5, 7), (6, 7)]),
  ([3264, 928, 30], [(1, 7), (2, 7), (3, 7), (4, 7), (3, 5), (3, 6), (1, 5), (4, 5), (1, 6), (2, 6), (2, 5), (4, 6), (0, 7), (5, 6), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4), (5, 7), (6, 7)]),
  ([3264, 816, 172], [(5, 6), (4, 7), (0, 5), (1, 5), (1, 7), (0, 7), (1, 4), (4, 6), (2, 4), (3, 4), (2, 6), (0, 2), (1, 2), (1, 3), (0, 1), (3, 6), (0, 6), (0, 3), (1, 6), (0, 4), (2, 3), (2, 5), (3, 5), (4, 5), (2, 7), (3, 7), (5, 7), (6, 7)]),
  ([3264, 816, 142], [(0, 7), (5, 7), (4, 7), (4, 6), (5, 6), (2, 5), (1, 5), (3, 5), (2, 6), (0, 5), (1, 4), (1, 6), (2, 4), (3, 6), (0, 1), (0, 4), (0, 3), (0, 2), (3, 4), (0, 6), (1, 2), (1, 3), (2, 3), (4, 5), (1, 7), (2, 7), (3, 7), (6, 7)]),
  ([3264, 816, 15], [(2, 4), (2, 5), (4, 6), (5, 7), (5, 6), (0, 5), (1, 5), (3, 6), (3, 5), (1, 6), (3, 4), (0, 6), (1, 4), (2, 6), (0, 7), (1, 7), (2, 7), (3, 7), (0, 4), (4, 7), (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5), (6, 7)]),
  ([3264, 688, 396], [(2, 6), (2, 4), (2, 5), (1, 7), (0, 7), (0, 2), (3, 4), (1, 2), (1, 4), (0, 3), (3, 5), (3, 6), (1, 3), (1, 6), (1, 5), (0, 6), (0, 5), (0, 4), (4, 6), (5, 6), (0, 1), (2, 3), (4, 5), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 360], [(4, 6), (3, 7), (2, 6), (2, 5), (1, 6), (0, 6), (0, 5), (1, 5), (1, 7), (2, 7), (0, 7), (2, 3), (0, 2), (1, 4), (0, 3), (3, 4), (2, 4), (1, 2), (0, 1), (0, 4), (1, 3), (3, 5), (4, 5), (3, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 332], [(4, 6), (0, 7), (1, 7), (2, 7), (3, 7), (5, 6), (0, 6), (3, 5), (1, 6), (3, 4), (2, 5), (2, 4), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (0, 5), (1, 5), (0, 1), (2, 3), (4, 5), (2, 6), (3, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 300], [(5, 6), (1, 7), (0, 7), (2, 7), (3, 7), (0, 5), (1, 5), (2, 6), (0, 2), (2, 4), (1, 2), (1, 3), (1, 6), (1, 4), (0, 1), (3, 4), (0, 4), (3, 6), (0, 6), (4, 6), (0, 3), (2, 3), (2, 5), (3, 5), (4, 5), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 270], [(0, 7), (2, 7), (1, 7), (3, 7), (3, 4), (1, 4), (4, 6), (2, 4), (3, 5), (1, 6), (3, 6), (2, 6), (2, 5), (0, 4), (5, 6), (0, 1), (0, 2), (0, 3), (1, 5), (0, 5), (0, 6), (1, 2), (1, 3), (2, 3), (4, 5), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 142], [(0, 6), (4, 6), (0, 4), (0, 5), (5, 6), (0, 7), (2, 6), (3, 6), (3, 4), (1, 5), (0, 2), (0, 1), (1, 4), (0, 3), (2, 4), (3, 5), (1, 6), (2, 5), (1, 2), (1, 3), (2, 3), (4, 5), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 108], [(4, 6), (1, 7), (0, 7), (2, 7), (3, 7), (1, 5), (0, 5), (1, 6), (0, 6), (1, 3), (0, 1), (1, 2), (1, 4), (2, 4), (0, 2), (3, 4), (0, 4), (0, 3), (2, 3), (2, 5), (3, 5), (4, 5), (2, 6), (3, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 78], [(0, 7), (3, 7), (1, 7), (2, 7), (5, 6), (1, 4), (3, 5), (3, 4), (1, 5), (2, 5), (4, 6), (0, 6), (2, 4), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (4, 5), (1, 6), (2, 6), (3, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 46], [(0, 4), (0, 7), (1, 7), (3, 7), (2, 7), (0, 5), (5, 6), (1, 4), (4, 6), (3, 4), (0, 6), (0, 1), (1, 6), (0, 3), (2, 4), (0, 2), (3, 6), (2, 6), (1, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5), (4, 5), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 15], [(0, 7), (1, 7), (2, 7), (3, 7), (2, 6), (1, 6), (0, 6), (0, 5), (3, 4), (0, 4), (1, 5), (3, 5), (2, 4), (2, 5), (1, 4), (3, 6), (4, 6), (5, 6), (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5), (4, 7), (5, 7), (6, 7)]),
  ([3264, 568, 294], [(0, 5), (5, 7), (5, 6), (0, 6), (1, 6), (2, 6), (4, 6), (3, 6), (0, 4), (2, 4), (2, 7), (4, 7), (0, 7), (1, 4), (2, 3), (0, 2), (1, 7), (1, 3), (3, 7), (0, 3), (0, 1), (1, 2), (3, 4), (1, 5), (2, 5), (3, 5), (4, 5), (6, 7)]),
  ([3264, 568, 263], [(4, 7), (4, 6), (2, 6), (1, 4), (0, 4), (2, 4), (2, 3), (1, 3), (2, 5), (3, 6), (3, 7), (0, 3), (2, 7), (1, 6), (1, 5), (0, 7), (1, 7), (0, 6), (5, 6), (0, 5), (5, 7), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7)]),
  ([3264, 568, 166], [(5, 6), (0, 7), (4, 7), (3, 7), (3, 6), (4, 6), (1, 3), (0, 5), (2, 6), (0, 3), (2, 3), (1, 4), (0, 6), (0, 1), (0, 2), (0, 4), (2, 4), (1, 6), (1, 2), (3, 4), (1, 5), (2, 5), (3, 5), (4, 5), (1, 7), (2, 7), (5, 7), (6, 7)]),
  ([3264, 568, 135], [(4, 7), (3, 7), (5, 7), (5, 6), (4, 6), (3, 6), (0, 4), (1, 4), (2, 4), (2, 3), (1, 5), (0, 5), (2, 5), (0, 3), (1, 3), (0, 6), (1, 6), (2, 6), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 7), (1, 7), (2, 7), (6, 7)]),
  ([3264, 568, 39], [(5, 7), (5, 6), (3, 7), (4, 7), (4, 6), (3, 6), (1, 7), (0, 4), (1, 4), (2, 3), (2, 7), (1, 6), (0, 3), (2, 6), (1, 3), (0, 7), (0, 6), (2, 4), (0, 1), (0, 2), (1, 2), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (6, 7)]),
  ([3264, 184, 135], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (2, 4), (0, 3), (2, 3), (5, 6), (1, 3), (0, 5), (0, 4), (1, 4), (1, 5), (2, 5), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 184, 102], [(0, 7), (1, 7), (0, 1), (0, 6), (0, 2), (2, 7), (1, 4), (0, 4), (1, 3), (0, 3), (3, 6), (2, 3), (0, 5), (2, 4), (4, 6), (1, 2), (3, 4), (1, 5), (2, 5), (3, 5), (4, 5), (1, 6), (2, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 184, 71], [(3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (0, 5), (1, 5), (2, 5), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 184, 39], [(3, 6), (4, 6), (0, 6), (1, 6), (2, 6), (0, 7), (0, 3), (0, 4), (1, 3), (1, 7), (5, 6), (2, 7), (2, 3), (2, 4), (1, 4), (0, 1), (0, 2), (1, 2), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 646], [(0, 7), (0, 4), (2, 4), (1, 4), (4, 6), (4, 5), (1, 6), (1, 3), (1, 5), (0, 1), (0, 6), (2, 6), (3, 6), (3, 5), (2, 3), (2, 5), (0, 2), (0, 3), (0, 5), (1, 2), (3, 4), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 596], [(4, 5), (2, 7), (3, 6), (0, 4), (1, 4), (0, 6), (1, 6), (0, 7), (1, 7), (0, 1), (0, 2), (0, 3), (0, 5), (2, 5), (3, 5), (1, 3), (2, 3), (1, 2), (1, 5), (2, 4), (3, 4), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 582], [(0, 6), (0, 7), (1, 7), (2, 7), (3, 6), (4, 6), (2, 4), (2, 3), (2, 5), (1, 4), (4, 5), (1, 3), (3, 5), (1, 5), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (3, 4), (1, 6), (2, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 519], [(0, 7), (1, 7), (2, 7), (0, 3), (1, 3), (0, 4), (0, 6), (0, 5), (1, 5), (2, 3), (2, 5), (2, 4), (3, 5), (1, 6), (2, 6), (1, 4), (4, 5), (3, 6), (4, 6), (0, 1), (0, 2), (1, 2), (3, 4), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 135], [(3, 6), (4, 5), (3, 5), (4, 6), (1, 5), (2, 5), (2, 3), (0, 5), (0, 4), (2, 4), (1, 4), (0, 3), (0, 6), (1, 3), (2, 6), (1, 6), (0, 1), (0, 2), (1, 2), (3, 4), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 86], [(0, 7), (3, 5), (0, 5), (0, 3), (2, 7), (2, 5), (0, 2), (1, 5), (0, 1), (1, 3), (2, 3), (0, 6), (0, 4), (3, 6), (4, 5), (1, 7), (1, 2), (1, 4), (2, 4), (3, 4), (1, 6), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 71], [(3, 6), (4, 6), (3, 5), (4, 5), (1, 7), (0, 7), (0, 5), (2, 7), (0, 4), (0, 3), (2, 3), (1, 4), (1, 5), (2, 5), (1, 3), (2, 4), (0, 1), (0, 2), (1, 2), (3, 4), (0, 6), (1, 6), (2, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1052, 147], [(2, 5), (3, 6), (3, 5), (2, 6), (4, 5), (4, 6), (1, 6), (1, 3), (0, 6), (1, 5), (0, 2), (0, 5), (0, 3), (1, 2), (2, 7), (3, 7), (0, 1), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (5, 6), (0, 7), (1, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 156, 83], [(4, 5), (3, 5), (2, 5), (0, 5), (1, 5), (1, 2), (0, 2), (0, 3), (1, 3), (2, 6), (3, 6), (1, 7), (0, 7), (0, 1), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 6), (1, 6), (4, 6), (5, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3712, 480, 156, 83], [(0, 7), (1, 7), (4, 5), (2, 6), (3, 6), (0, 2), (1, 2), (0, 3), (1, 3), (0, 5), (1, 5), (2, 5), (3, 5), (0, 1), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 6), (1, 6), (4, 6), (5, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3712, 480, 92, 51], [(4, 7), (0, 7), (1, 7), (2, 7), (3, 7), (2, 5), (3, 5), (0, 6), (1, 6), (0, 2), (1, 2), (0, 3), (1, 3), (0, 1), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (4, 5), (2, 6), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)]),
  ([3712, 368, 204, 163], [(4, 7), (2, 5), (3, 5), (0, 6), (1, 6), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 1), (2, 3), (0, 5), (1, 5), (4, 5), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (5, 7), (6, 7)]),
  ([3712, 368, 204, 43], [(5, 7), (4, 7), (1, 4), (2, 5), (0, 7), (3, 4), (0, 6), (1, 6), (0, 2), (1, 2), (0, 4), (1, 7), (2, 4), (0, 1), (0, 3), (1, 3), (2, 3), (0, 5), (1, 5), (3, 5), (4, 5), (2, 6), (3, 6), (4, 6), (5, 6), (2, 7), (3, 7), (6, 7)]),
  ([3264, 928, 156, 114], [(0, 7), (1, 7), (0, 6), (3, 5), (2, 6), (3, 6), (0, 4), (0, 5), (1, 3), (1, 2), (2, 5), (0, 1), (0, 2), (0, 3), (2, 3), (1, 4), (2, 4), (3, 4), (1, 5), (4, 5), (1, 6), (4, 6), (5, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 928, 156, 99], [(0, 7), (1, 7), (2, 5), (3, 5), (4, 5), (2, 6), (3, 6), (4, 6), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (0, 1), (2, 3), (2, 4), (3, 4), (0, 5), (1, 5), (0, 6), (1, 6), (5, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 928, 156, 83], [(0, 7), (1, 7), (4, 5), (5, 6), (2, 6), (3, 6), (0, 5), (1, 5), (0, 2), (1, 2), (0, 3), (1, 3), (2, 5), (3, 5), (0, 1), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 6), (1, 6), (4, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 928, 120, 71], [(0, 5), (1, 5), (2, 5), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)]),
  ([3264, 928, 120, 23], [(3, 7), (0, 7), (1, 7), (2, 7), (0, 5), (1, 5), (2, 5), (0, 6), (1, 6), (2, 6), (4, 7), (0, 3), (1, 3), (2, 3), (0, 1), (0, 2), (1, 2), (0, 4), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7)]),
  ([3264, 928, 92, 51], [(0, 7), (4, 7), (5, 6), (3, 5), (0, 6), (1, 6), (2, 5), (1, 7), (2, 7), (3, 7), (0, 2), (1, 2), (0, 3), (1, 3), (0, 1), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (4, 5), (2, 6), (3, 6), (4, 6), (5, 7), (6, 7)]),
  ([3264, 816, 172, 147], [(4, 6), (5, 6), (2, 6), (3, 4), (1, 2), (2, 4), (0, 2), (0, 5), (1, 5), (1, 3), (0, 6), (1, 6), (0, 3), (3, 6), (0, 1), (2, 3), (0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 816, 172, 90], [(5, 6), (2, 6), (0, 6), (0, 3), (4, 7), (2, 4), (0, 1), (0, 4), (0, 5), (1, 7), (0, 7), (1, 2), (1, 5), (0, 2), (1, 3), (2, 3), (1, 4), (3, 4), (2, 5), (3, 5), (4, 5), (1, 6), (3, 6), (4, 6), (2, 7), (3, 7), (5, 7), (6, 7)]),
  ([3264, 816, 172, 83], [(5, 6), (4, 7), (2, 4), (3, 4), (0, 5), (1, 5), (2, 6), (3, 6), (0, 7), (1, 7), (0, 2), (1, 2), (0, 3), (1, 3), (0, 1), (2, 3), (0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (4, 6), (2, 7), (3, 7), (5, 7), (6, 7)]),
  ([3264, 816, 172, 75], [(4, 7), (4, 6), (5, 6), (3, 4), (1, 5), (2, 6), (0, 4), (0, 5), (1, 7), (0, 7), (1, 4), (0, 2), (1, 2), (2, 4), (0, 1), (0, 3), (1, 3), (2, 3), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (3, 6), (2, 7), (3, 7), (5, 7), (6, 7)]),
  ([3264, 688, 396, 106], [(0, 7), (1, 7), (2, 5), (0, 5), (3, 4), (0, 3), (0, 2), (0, 4), (0, 6), (1, 2), (1, 4), (2, 4), (4, 6), (2, 6), (0, 1), (1, 3), (2, 3), (1, 5), (3, 5), (4, 5), (1, 6), (3, 6), (5, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 396, 99], [(0, 7), (1, 7), (2, 5), (3, 5), (2, 6), (3, 6), (4, 6), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 1), (2, 3), (0, 5), (1, 5), (4, 5), (0, 6), (1, 6), (5, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 396, 43], [(0, 7), (1, 7), (2, 5), (5, 6), (3, 4), (3, 6), (0, 6), (1, 6), (0, 2), (1, 2), (0, 4), (1, 4), (2, 4), (2, 6), (4, 6), (0, 1), (0, 3), (1, 3), (2, 3), (0, 5), (1, 5), (3, 5), (4, 5), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 360, 142], [(0, 5), (1, 5), (0, 7), (2, 5), (3, 4), (0, 3), (0, 6), (1, 4), (0, 1), (4, 6), (2, 6), (2, 4), (0, 2), (1, 6), (0, 4), (1, 2), (1, 3), (2, 3), (3, 5), (4, 5), (3, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 360, 135], [(3, 7), (4, 6), (3, 4), (2, 5), (0, 6), (1, 6), (2, 6), (0, 5), (0, 3), (1, 3), (2, 3), (0, 4), (1, 5), (2, 4), (1, 4), (0, 1), (0, 2), (1, 2), (3, 5), (4, 5), (3, 6), (5, 6), (0, 7), (1, 7), (2, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 360, 39], [(4, 6), (1, 6), (2, 6), (0, 6), (1, 7), (2, 7), (0, 7), (3, 7), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 1), (0, 2), (1, 2), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (3, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 360, 30], [(4, 6), (3, 7), (0, 7), (2, 7), (1, 7), (2, 6), (1, 5), (2, 5), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5), (3, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 360, 23], [(4, 6), (3, 7), (1, 7), (2, 6), (3, 4), (0, 5), (1, 5), (2, 5), (0, 7), (1, 6), (2, 7), (1, 3), (0, 3), (0, 6), (2, 3), (0, 1), (0, 2), (1, 2), (0, 4), (1, 4), (2, 4), (3, 5), (4, 5), (3, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 332, 139], [(2, 7), (3, 4), (3, 5), (4, 6), (5, 6), (0, 6), (1, 6), (2, 4), (2, 5), (0, 2), (1, 2), (0, 4), (1, 4), (0, 5), (1, 5), (0, 1), (0, 3), (1, 3), (2, 3), (4, 5), (2, 6), (3, 6), (0, 7), (1, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 332, 43], [(5, 6), (3, 7), (3, 4), (4, 6), (0, 6), (1, 6), (2, 5), (0, 7), (1, 7), (2, 7), (2, 4), (0, 2), (1, 2), (0, 4), (1, 4), (0, 1), (0, 3), (1, 3), (2, 3), (0, 5), (1, 5), (3, 5), (4, 5), (2, 6), (3, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 300, 139], [(2, 7), (5, 6), (0, 5), (1, 5), (3, 4), (3, 6), (2, 6), (0, 4), (1, 2), (0, 2), (1, 4), (2, 4), (0, 6), (1, 6), (4, 6), (0, 1), (0, 3), (1, 3), (2, 3), (2, 5), (3, 5), (4, 5), (0, 7), (1, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 300, 99], [(1, 7), (0, 7), (3, 7), (2, 7), (0, 3), (0, 4), (0, 2), (1, 2), (3, 6), (1, 3), (1, 4), (2, 6), (4, 6), (2, 4), (3, 4), (0, 1), (2, 3), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 300, 90], [(3, 7), (2, 7), (1, 7), (0, 7), (1, 5), (5, 6), (0, 1), (2, 4), (0, 4), (0, 6), (1, 2), (2, 6), (0, 3), (0, 5), (0, 2), (1, 3), (2, 3), (1, 4), (3, 4), (2, 5), (3, 5), (4, 5), (1, 6), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 300, 83], [(5, 6), (3, 7), (3, 6), (2, 7), (3, 4), (0, 5), (1, 5), (2, 4), (1, 7), (0, 7), (2, 6), (0, 2), (1, 2), (0, 3), (1, 3), (0, 1), (2, 3), (0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (4, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 300, 75], [(5, 6), (3, 7), (3, 4), (0, 5), (1, 5), (2, 6), (4, 6), (0, 7), (1, 7), (2, 7), (0, 4), (1, 4), (0, 2), (1, 2), (2, 4), (0, 1), (0, 3), (1, 3), (2, 3), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (3, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 300, 27], [(3, 7), (5, 6), (0, 5), (3, 6), (1, 5), (2, 7), (1, 7), (2, 4), (0, 7), (0, 6), (4, 6), (1, 6), (2, 6), (0, 2), (1, 2), (0, 1), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (3, 4), (2, 5), (3, 5), (4, 5), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 270, 105], [(3, 7), (1, 7), (2, 7), (3, 4), (1, 5), (2, 5), (1, 6), (2, 6), (4, 6), (0, 7), (1, 4), (2, 4), (0, 1), (0, 2), (0, 4), (1, 2), (0, 3), (1, 3), (2, 3), (0, 5), (3, 5), (4, 5), (0, 6), (3, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 142, 105], [(2, 5), (1, 5), (3, 4), (1, 6), (0, 7), (2, 6), (4, 6), (0, 1), (0, 2), (0, 4), (1, 4), (2, 4), (1, 2), (0, 3), (1, 3), (2, 3), (0, 5), (3, 5), (4, 5), (0, 6), (3, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 108, 83], [(1, 7), (2, 7), (0, 5), (1, 5), (0, 7), (0, 3), (3, 4), (3, 7), (2, 4), (1, 2), (0, 2), (1, 3), (0, 1), (2, 3), (0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 688, 108, 27], [(2, 7), (3, 7), (0, 7), (4, 6), (1, 2), (1, 7), (2, 4), (0, 5), (1, 5), (1, 6), (0, 2), (0, 6), (0, 1), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (3, 4), (2, 5), (3, 5), (4, 5), (2, 6), (3, 6), (5, 6), (4, 7), (5, 7), (6, 7)]),
  ([3264, 568, 294, 149], [(5, 7), (5, 6), (0, 5), (3, 7), (1, 7), (0, 3), (1, 3), (0, 1), (1, 4), (1, 6), (3, 6), (2, 6), (4, 6), (2, 3), (0, 6), (0, 2), (1, 2), (0, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5), (4, 5), (0, 7), (2, 7), (4, 7), (6, 7)]),
  ([3264, 568, 166, 85], [(3, 7), (3, 6), (0, 5), (1, 6), (0, 3), (0, 1), (1, 4), (5, 6), (0, 7), (4, 7), (2, 3), (1, 3), (0, 2), (1, 2), (0, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6), (2, 6), (4, 6), (1, 7), (2, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 646, 340], [(0, 7), (4, 5), (1, 4), (0, 4), (2, 3), (2, 5), (0, 2), (1, 5), (1, 6), (0, 6), (1, 3), (3, 6), (3, 5), (0, 1), (0, 3), (0, 5), (1, 2), (2, 4), (3, 4), (2, 6), (4, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 646, 337], [(0, 7), (3, 6), (2, 6), (1, 6), (2, 4), (4, 5), (1, 4), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (0, 5), (1, 5), (2, 5), (3, 5), (1, 2), (0, 4), (3, 4), (0, 6), (4, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 646, 85], [(2, 5), (2, 3), (1, 4), (4, 5), (1, 6), (3, 6), (1, 5), (0, 5), (1, 3), (3, 5), (0, 3), (0, 1), (0, 7), (0, 2), (1, 2), (0, 4), (2, 4), (3, 4), (0, 6), (2, 6), (4, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 596, 300], [(4, 5), (3, 6), (2, 7), (1, 4), (0, 2), (0, 7), (1, 3), (0, 4), (1, 2), (0, 5), (1, 5), (0, 6), (1, 6), (0, 3), (1, 7), (0, 1), (2, 3), (2, 4), (3, 4), (2, 5), (3, 5), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 596, 298], [(4, 5), (2, 5), (2, 3), (1, 4), (3, 6), (1, 6), (1, 7), (2, 7), (1, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 1), (0, 2), (1, 3), (2, 4), (3, 4), (1, 5), (3, 5), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 596, 291], [(4, 5), (0, 4), (1, 4), (2, 5), (3, 5), (0, 6), (1, 6), (0, 7), (1, 7), (3, 6), (2, 7), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 1), (2, 4), (3, 4), (0, 5), (1, 5), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 596, 135], [(4, 5), (0, 4), (1, 4), (2, 5), (2, 3), (1, 5), (3, 5), (0, 5), (0, 3), (0, 6), (1, 3), (1, 6), (3, 6), (0, 1), (0, 2), (1, 2), (2, 4), (3, 4), (2, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 596, 46], [(2, 7), (0, 2), (0, 7), (1, 7), (1, 4), (0, 1), (1, 6), (3, 6), (0, 3), (0, 4), (0, 6), (0, 5), (4, 5), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 596, 43], [(2, 7), (4, 5), (3, 6), (0, 4), (1, 4), (2, 5), (0, 6), (1, 6), (0, 7), (1, 7), (0, 2), (2, 3), (1, 2), (0, 1), (0, 3), (1, 3), (2, 4), (3, 4), (0, 5), (1, 5), (3, 5), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 582, 277], [(4, 6), (2, 7), (2, 3), (2, 5), (1, 4), (0, 5), (0, 6), (3, 6), (0, 7), (1, 7), (4, 5), (1, 3), (0, 1), (0, 3), (1, 5), (3, 5), (0, 2), (1, 2), (0, 4), (2, 4), (3, 4), (1, 6), (2, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 582, 53], [(4, 6), (1, 4), (2, 3), (2, 7), (3, 6), (1, 7), (1, 3), (3, 5), (0, 6), (0, 7), (1, 5), (0, 1), (0, 3), (0, 2), (1, 2), (0, 4), (2, 4), (3, 4), (0, 5), (2, 5), (4, 5), (1, 6), (2, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]),
  ([2272, 1176, 86, 45], [(1, 3), (1, 5), (0, 6), (0, 4), (3, 6), (4, 5), (2, 7), (0, 7), (1, 7), (0, 1), (0, 2), (1, 2), (0, 3), (2, 3), (1, 4), (2, 4), (3, 4), (0, 5), (2, 5), (3, 5), (1, 6), (2, 6), (4, 6), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)])
]

private def listedOrder (bs : List Nat) : List (Nat × Nat) :=
  match orderTable.find? (fun row => row.1 == bs) with
  | none => lowEdges
  | some row => row.2

private def rootOrder (bs : List Nat) (ps : Nat) : List (Nat × Nat) :=
  (listedOrder bs).filter (fun p => ps.testBit (eid p.1 p.2))

private def run (q : Nat) (final : Nat → Weights → List Nat → Bool) (r : List Nat × Nat × Weights) : Bool :=
  finishL q final (rootOrder r.1 r.2.1) (14-2*q) 0 0 r.2.1 r.2.2 r.1

private theorem pop_eq {a : Nat} (_ha : a < 4096) : pop a = count12 a := rfl

private def coded (a : Nat) := decode12 a

private lemma getBit {i : Nat} (hi : i < 12) (b : Nat) :
    b.testBit i = true ↔ (⟨i,hi⟩ : Point) ∈ coded b := by
  simp [coded, decode12]

private lemma code_card {b : Nat} (hb : b < 4096) : pop b = (coded b).card := by
  rw [pop_eq hb, ← count12_encode12 (coded b), show encode12 (coded b) = b from encode12_decode12 hb]

private def High : Block := coded 3840

private lemma high_mem (i : Point) : i ∈ High ↔ 8 ≤ i.val := by decide +revert

private lemma high_card : High.card = 4 := by decide

private lemma edge_mem {i j : Nat} : (i,j) ∈ allEdges ↔ i < j ∧ j < 12 := by
  simp only [allEdges, pts, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  aesop

private lemma low_edge_mem {i j : Nat} : (i,j) ∈ lowEdges ↔ i < j ∧ j < 8 := by
  simp only [lowEdges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  aesop

private lemma eid_comm (i j : Nat) : eid i j = eid j i := by
  simp [eid,min_comm,max_comm]

private lemma eid_sorted_range {i j : Nat} (h : i < j) (h' : j < 12) : eid i j < 66 := by
  interval_cases j <;> simp [eid, max_eq_right (Nat.le_of_lt h), min_eq_left (Nat.le_of_lt h)] <;> omega

private lemma eid_sorted_eq {i j a b : Nat}
    (hij : i < j) (hjb : j < 12) (hab : a < b) (hbb : b < 12)
    (he : eid i j = eid a b) : i = a ∧ j = b := by
  simp only [eid,max_eq_right (Nat.le_of_lt hij),min_eq_left (Nat.le_of_lt hij),
    max_eq_right (Nat.le_of_lt hab),min_eq_left (Nat.le_of_lt hab)] at he
  interval_cases j <;> interval_cases b <;> omega

private lemma eid_eq {i j a b : Nat}
    (hi : i < 12) (hj : j < 12) (ha : a < 12) (hb : b < 12)
    (hij : i ≠ j) (hab : a ≠ b)
    (he : eid i j = eid a b) : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  rcases lt_or_gt_of_ne hij with h | h <;> rcases lt_or_gt_of_ne hab with g | g
  · exact Or.inl (eid_sorted_eq h hj g hb he)
  · rw [eid_comm a b] at he
    exact Or.inr (eid_sorted_eq h hj g ha he)
  · rw [eid_comm i j] at he
    exact Or.inr (eid_sorted_eq h hi g hb he).symm
  · rw [eid_comm i j,eid_comm a b] at he
    exact Or.inl (eid_sorted_eq h hi g ha he).symm

private lemma internal_mem {bs i j : Nat} :
    (i,j) ∈ internalEdges bs ↔ i < j ∧ j < 12 ∧ bs.testBit i = true ∧ bs.testBit j = true := by
  simp only [internalEdges,List.mem_flatMap,List.mem_filter,List.mem_map,
    Nat.mem_bitIndices, Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq]
  aesop

private lemma cut_bit_gen {bs n : Nat} :
    (cut bs).testBit n = true ↔
      ∃ i j, i < j ∧ j < 12 ∧ bs.testBit i = true ∧ bs.testBit j = true ∧ eid i j = n := by
  have fold (ls : List (Nat × Nat)) (a : Nat) :
      (ls.foldl (fun a (i,j) => a ||| edgeMask i j) a).testBit n = true ↔
        a.testBit n = true ∨ ∃ p ∈ ls, eid p.1 p.2 = n := by
    induction ls generalizing a with
    | nil => simp
    | cons p ls ih =>
      rcases p with ⟨i,j⟩
      simp only [List.foldl_cons,ih,List.mem_cons]
      simp only [edgeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq]
      grind
  simp only [cut,fold,Nat.zero_testBit,Bool.false_eq_true,false_or,Prod.exists,internal_mem]
  tauto

private lemma cut_bit {b : Nat} {i j : Point} (hne : i ≠ j) :
    (cut b).testBit (eid i.val j.val) = true ↔ i ∈ coded b ∧ j ∈ coded b := by
  rw [cut_bit_gen,← getBit i.isLt,← getBit j.isLt]
  constructor
  · rintro ⟨a,d,had,hd,ha,hb,he⟩
    rcases eid_eq (had.trans hd) hd i.isLt j.isLt had.ne (Fin.val_injective.ne hne) he with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha,hb⟩
    · exact ⟨hb,ha⟩
  · rintro ⟨hi,hj⟩
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
    · exact ⟨i,j,h,j.isLt,hi,hj,rfl⟩
    · exact ⟨j,i,h,i.isLt,hj,hi,eid_comm _ _⟩

private lemma mask3_code {i j k : Point} :
    coded (mask3 i.val j.val k.val) = {i,j,k} := by
  ext x
  simp [coded,decode12,mask3,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,Fin.ext_iff,or_assoc]
  tauto

private lemma cut3_eq {i j k : Point} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cut3 i.val j.val k.val = cut (mask3 i.val j.val k.val) := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [cut3,edgeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq, cut_bit_gen]
  constructor
  · rintro ((rfl | rfl) | rfl)
    · exact cut_bit_gen.mp ((cut_bit hij).mpr (by rw [mask3_code]; simp))
    · exact cut_bit_gen.mp ((cut_bit hik).mpr (by rw [mask3_code]; simp))
    · exact cut_bit_gen.mp ((cut_bit hjk).mpr (by rw [mask3_code]; simp))
  · rintro ⟨u,v,huv,hv,hu,hw,he⟩
    have hu' := (getBit (huv.trans hv) _).mp hu
    have hw' := (getBit hv _).mp hw
    rw [mask3_code] at hu' hw'
    simp only [mem_insert,mem_singleton] at hu' hw'
    rcases hu' with h | h | h <;> rcases hw' with g | g | g
    all_goals
      have hh : u = _ := congrArg Fin.val h
      have gg : v = _ := congrArg Fin.val g
      rw [hh,gg] at he huv
      first | omega | grind [eid_comm]

private lemma mul_cut_lt (b : Nat) : cut b < 2^66 := by
  apply Nat.lt_pow_two_of_testBit
  intro n hn
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨i,j,hi,hj,_,_,rfl⟩ := cut_bit_gen.mp ht
  exact (not_lt_of_ge hn) (eid_sorted_range hi hj)

private lemma drop_bit (ps c n : Nat) :
    (dropPairs ps c).testBit n = true ↔ ps.testBit n = true ∧ c.testBit n = false := by
  simp only [dropPairs,Nat.testBit_xor,Nat.testBit_and]
  cases ps.testBit n <;> cases c.testBit n <;> decide

private lemma fit_iff {ps c : Nat} : fits ps c = true ↔
    ∀ n, c.testBit n = true → ps.testBit n = true := by
  rw [fits,beq_iff_eq]
  constructor
  · intro h n hn
    have he := congrArg (fun k : Nat => k.testBit n) h
    simpa only [Nat.testBit_and,hn,Bool.and_true] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    cases hc : c.testBit n
    · simp
    · simp [h n hc]

private lemma unique {L : Space} (h : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
    {x y : Point} (hn : x ≠ y) (hx : x ∈ a) (hy : y ∈ a) (hx' : x ∈ b) (hy' : y ∈ b) :
    a = b := by
  by_contra hne
  have hs : ({x,y} : Block) ⊆ a ∩ b :=
    insert_subset (mem_inter.mpr ⟨hx,hx'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy,hy'⟩))
  have := (card_le_card hs).trans (h a ha b hb hne)
  rw [card_pair hn] at this
  omega

private lemma empty_active {i j : Point} (h : i ≠ j) :
    allMask.testBit (eid i.val j.val) = true := by
  change (2^66-1).testBit _ = true
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with h' | h'
  · exact eid_sorted_range h' j.isLt
  · rw [eid_comm]
    exact eid_sorted_range h' i.isLt

private def Active (ps : Nat) (i j : Point) : Prop := ps.testBit (eid i.val j.val) = true

private def kindWeight (b : Block) := b.card - 2

private def pending (L : Space) (done : Space) (ps : Nat) : Prop :=
  ∀ i j : Point, i ≠ j → (Active ps i j ↔ ∃ b ∈ L \ done, i ∈ b ∧ j ∈ b)

private lemma initialPending {L : Space} (h : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) : pending L ∅ allMask := by
  intro i j hij
  simp [empty_active hij, Active,h i j hij]

private lemma cut_fits {L D : Space} (hp : pending L D ps) {b : Block} (hb : b ∈ L \ D) :
    fits ps (cut (encode12 b)) = true := by
  apply fit_iff.mpr
  intro n hn
  obtain ⟨i,j,hi,hj,hbi,hbj,rfl⟩ := cut_bit_gen.mp hn
  exact (hp ⟨i,hi.trans hj⟩ ⟨j,hj⟩ (fun he => hi.ne (congrArg Fin.val he))).mpr
    ⟨b,hb,(testBit_encode12 b _).mp hbi,(testBit_encode12 b _).mp hbj⟩

private lemma pending_step {L D : Space} (h : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (hp : pending L D ps)
    {b : Block} (hb : b ∈ L) :
    pending L (insert b D) (dropPairs ps (cut (encode12 b))) := by
  intro i j hij
  simp only [Active, drop_bit]
  rw [show ps.testBit (eid i.val j.val) = true ↔ _ from hp i j hij]
  have hcut := cut_bit (b := encode12 b) hij
  rw [coded,decode12_encode12] at hcut
  rw [← Bool.not_eq_true,hcut]
  constructor
  · rintro ⟨⟨a,ha,hi,hj⟩,hnot⟩
    refine ⟨a,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,?_⟩,hi,hj⟩
    simp only [mem_insert,not_or]
    exact ⟨fun he => hnot ⟨he ▸ hi,he ▸ hj⟩,(mem_sdiff.mp ha).2⟩
  · rintro ⟨a,ha,hi,hj⟩
    have hna := (mem_sdiff.mp ha).2
    simp only [mem_insert,not_or] at hna
    exact ⟨⟨a,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,hna.2⟩,hi,hj⟩,
      fun hh => hna.1 (unique h (mem_sdiff.mp ha).1 hb hij hi hj hh.1 hh.2)⟩

private def lowPairs (L : Space) : Space := (E2 L).filter (fun b => Disjoint b High)
private def triangles (L : Space) : Space := L.filter (fun b => b.card = 3)
private def massAt (L : Space) (i : Point) := ∑ b ∈ inc L i, kindWeight b

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk0 :
    (∀ b : Fin 4096, spread b.val = packBits b.val 1 12) ∧
    (    quadCandidates = (List.range 4096).reverse.filter (fun b => pop b == 4)) ∧
    (    orderTable.all (fun row => decide (row.2.Perm lowEdges)) = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk1 :
    (tallPool = tallTriples.map (fun b => (b,cut b))) ∧
    (lowTrianglePool =
    ((List.range 256).filter (fun m => pop m == 3)).map (fun m => (m,cut m))) := by
  exact ⟨by decide +kernel,
   by decide +kernel⟩

private theorem spread_small : ∀ b : Fin 4096, spread b.val = packBits b.val 1 12 := grpChk0.1
private theorem tallPool_eq : tallPool = tallTriples.map (fun b => (b,cut b)) := grpChk1.1
private theorem quadCandidates_eq :     quadCandidates = (List.range 4096).reverse.filter (fun b => pop b == 4) := grpChk0.2.1
private theorem lowTrianglePool_eq : lowTrianglePool =
    ((List.range 256).filter (fun m => pop m == 3)).map (fun m => (m,cut m)) := grpChk1.2
private theorem orderTable_valid :     orderTable.all (fun row => decide (row.2.Perm lowEdges)) = true := grpChk0.2.2
set_option maxHeartbeats 1500000 in
private lemma spread_eq (b : Nat) : spread b = packBits b 1 12 := by
  have hb : b % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have he : spread (b % 4096) = packBits (b % 4096) 1 12 :=
    spread_small ⟨b % 4096,hb⟩
  have hm : spread (b % 4096) = spread b := by simp only [spread,Nat.mod_mod]
  have hp : packBits (b % 4096) 1 12 = packBits b 1 12 := (packBits_mod b 1 12).symm
  exact hm.symm.trans (he.trans hp)

private lemma addWeight_eq (w : Weights) (b k : Nat) :
    addWeight w b k = w + packBits b k 12 := by
  rw [addWeight,spread_eq,← packBits_scale]

private lemma digitAt_addWeight (w : Weights) (b k : Nat) (hk : k < 16)
    (h : ∀ j < 12, digitAt w j + (if b.testBit j then k else 0) < 16)
    {i : Nat} (hi : i < 12) :
    digitAt (addWeight w b k) i = digitAt w i + if b.testBit i then k else 0 := by
  rw [addWeight_eq]
  rw [digitAt_add,digitAt_packBits b k 12 i hi hk]
  intro j hj
  rw [digitAt_packBits b k 12 j (hj.trans_lt hi) hk]
  exact h j (hj.trans_lt hi)

private lemma listedOrder_perm (bs : List Nat) : (listedOrder bs).Perm lowEdges := by
  unfold listedOrder
  split
  · exact List.Perm.refl _
  · rename_i row he
    exact of_decide_eq_true ((List.all_eq_true.mp orderTable_valid) row (List.mem_of_find?_eq_some he))

private structure Setup (L S : Space) (q : Nat) : Prop where
  size : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 4
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b
  sub : S ⊆ L
  high : ∀ i : Point, i ∈ High ↔ 8 ≤ deg S i
  degree : ∀ i : Point, deg S i ≤ 10
  frameDeg : ∀ i : Point, deg L i + massAt L i = 11
  lower : ∀ i : Point, 2 * deg S i ≤ 11 + deg (E2 S) i
  highSum : (∑ i ∈ High, deg S i) ≤ 37
  low : ∀ b ∈ lowPairs L, b ∉ S
  low3 : (lowPairs L).card ≤ 3
  low2 : (∀ i ∈ High, 9 ≤ deg S i) → (lowPairs L).card ≤ 2
  qCase : q = 3 ∨ q = 4
  low4 : q = 4 → (lowPairs L).card ≤ 2
  pair14 : ∀ i j : Point, i ≠ j → ({i,j} : Block) ∈ S → 14 ≤ deg S i + deg S j
  dense : (q = 3 ∧ S = L) ∨
    ∀ i j : Point, i ∈ High → j ∉ High → i ≠ j → ({i,j} : Block) ∈ S →
      deg S i = 8 → 7 ≤ deg S j
  quads_count : (quads L).card = q
  tris_count : (triangles L).card = 14 - 2*q
  uncolorable : ¬ Colorable S

private def morph (e : Point ≃ Point) (L : Space) : Space :=
  L.map (Finset.mapEmbedding e.toEmbedding).toEmbedding

private lemma morph_mem (e : Point ≃ Point) (L : Space) (b : Block) :
    b ∈ morph e L ↔ b.map e.symm.toEmbedding ∈ L := by
  unfold morph
  rw [mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    change a.map e.toEmbedding = b at he
    rw [← he, map_map]
    simpa using ha
  · intro h
    refine ⟨b.map e.symm.toEmbedding,h,?_⟩
    change (b.map e.symm.toEmbedding).map e.toEmbedding = b
    simp [map_map]

private lemma morph_map_mem (e : Point ≃ Point) (L : Space) (b : Block) :
    b.map e.toEmbedding ∈ morph e L ↔ b ∈ L := by
  rw [morph_mem]
  simp [map_map]

private lemma morph_cardFilter (e : Point ≃ Point) (L : Space) (f : Nat → Prop)
    [DecidablePred f] :
    (morph e L).filter (fun b => f b.card) = morph e (L.filter fun b => f b.card) := by
  ext b
  simp [morph_mem]

private lemma morph_inc (e : Point ≃ Point) (L : Space) (v : Point) :
    inc (morph e L) v = morph e (inc L (e.symm v)) := by
  ext b
  simp [inc,morph_mem,mem_map_equiv]

private lemma morph_deg (e : Point ≃ Point) (L : Space) (v : Point) :
    deg (morph e L) v = deg L (e.symm v) := by
  rw [deg,morph_inc,morph,card_map]
  rfl

private lemma morph_pair (e : Point ≃ Point) (a b : Point) :
    ({a,b} : Block).map e.toEmbedding = {e a,e b} := by simp

private lemma morph_getColor (e : Point ≃ Point) {L : Space} (hc : Colorable (morph e L)) :
    Colorable L := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨fun b => c (b.map e.toEmbedding),?_⟩
  intro a ha b hb hn hi
  obtain ⟨z,hz⟩ := hi
  apply hc
  · exact (morph_map_mem e L _).mpr ha
  · exact (morph_map_mem e L _).mpr hb
  · exact fun he => hn (map_injective _ he)
  · exact ⟨e z,mem_inter.mpr ⟨by simpa [mem_map_equiv] using (mem_inter.mp hz).1,
      by simpa [mem_map_equiv] using (mem_inter.mp hz).2⟩⟩

private lemma renameHigh (H : Block) (hH : H.card = 4) :
    ∃ e : Point ≃ Point, H.map e.toEmbedding = High := by
  obtain ⟨f⟩ := Fintype.card_eq.mp (show Fintype.card ↑H = Fintype.card ↑High by
    simp [hH,high_card])
  have hc : Fintype.card {x : Point // x ∉ H} = Fintype.card {x : Point // x ∉ High} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe,hH,high_card]
  obtain ⟨g⟩ := Fintype.card_eq.mp hc
  let e := (Equiv.sumCompl fun i : Point => i ∈ H).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl fun i : Point => i ∈ High))
  refine ⟨e,?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change e y ∈ High
    simp [e,Equiv.sumCompl_symm_apply_of_pos hy]
  · rw [card_map,hH,high_card]

private lemma weight_identity {L : Space} (h : Frame L) (i : Point) :
    deg L i + massAt L i = 11 := by
  have hs := sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h)
    (Frame.linear h) (Frame.cover h)) i
  have he : ∀ b ∈ inc L i, b.card - 1 = 1 + kindWeight b := by
    intro b hb
    have := Frame.size h b (mem_filter.mp hb).1
    unfold kindWeight
    omega
  change ∑ b ∈ inc L i, (b.card - 1) = 11 at hs
  rwa [sum_congr rfl he,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hs

private lemma morph_sub (e : Point ≃ Point) {S L : Space} (h : S ⊆ L) :
    morph e S ⊆ morph e L :=
  fun b hb => (morph_mem e L b).mpr (h ((morph_mem e S b).mp hb))

private lemma mass_morph (e : Point ≃ Point) (L : Space) (i : Point) :
    massAt (morph e L) i = massAt L (e.symm i) := by
  rw [massAt, morph_inc, morph, sum_map]
  exact sum_congr rfl (fun b _ => by simp [kindWeight])

private lemma eq_split_large {L : Space} (h : Frame L) :
    (L3 L).card = (quads L).card + (triangles L).card := by
  have he : L3 L = quads L ∪ triangles L := by
    ext b
    simp only [L3,quads,triangles,mem_filter,mem_union]
    constructor
    · rintro ⟨hb,h3⟩
      have := Frame.size_le h b hb
      by_cases h4 : b.card = 4
      · exact Or.inl ⟨hb,h4⟩
      · exact Or.inr ⟨hb,by omega⟩
    · rintro (⟨hb,h4⟩ | ⟨hb,h3⟩) <;> exact ⟨hb,by omega⟩
  rw [he,card_union_of_disjoint]
  exact disjoint_left.mpr (fun a ha hb => by
    have h4 : a.card = 4 := (mem_filter.mp ha).2
    have h3 : a.card = 3 := (mem_filter.mp hb).2
    omega)

private lemma makeSetup {L S : Space} {q : Nat} (ho : Obstruction L S)
    (he : (E2 L).card = 24) (hq : (quads L).card = q)
    (hq3 : 3 ≤ q) (hq4 : q ≤ 4) (ht : (L3 L).card + q = 14)
    (hsum : (∑ i ∈ highPoints S, deg S i) ≤ 37)
    (hfull : 84 ≤ volume S → S = L ∧ volume S = 84 ∧ q = 3)
    {e : Point ≃ Point} (hee : (highPoints S).map e.toEmbedding = High) :
    Setup (morph e L) (morph e S) q := by
  let L' := morph e L
  let S' := morph e S
  have hh := Obstruction.frame ho
  have hc := Obstruction.core ho
  have hH := Obstruction.four ho
  have hv := (counts hh).2.2
  have hs := (counts hh).1
  change 2 * volume L + (quads L).card = 3 * L.card + 66 at hv
  have hvL : volume L = 90 - 2*q := by omega
  have hH' (i : Point) : i ∈ High ↔ e.symm i ∈ highPoints S := by
    rw [← hee,mem_map_equiv]
  have hDS (i : Point) : deg S' i = deg S (e.symm i) := morph_deg e S i
  have hE2 (T : Space) : E2 (morph e T) = morph e (E2 T) :=
    morph_cardFilter e T (· = 2)
  have hps : E2 S' ⊆ E2 L' := filter_subset_filter _ (morph_sub e (CriticalCore.sub hc))
  have hlo (b : Block) (hb : b ∈ lowPairs L') : b ∉ S' := by
    intro hbS
    have hb2 : b.card = 2 := (mem_filter.mp (mem_filter.mp hb).1).2
    obtain ⟨a,ha,hb'⟩ := CriticalCore.vertex_cover hc (b.map e.symm.toEmbedding)
      (mem_filter.mpr ⟨(morph_mem e S b).mp hbS,by simpa using hb2⟩)
    exact disjoint_left.mp (mem_filter.mp hb).2
      (by simpa [mem_map_equiv] using hb')
      ((hH' _).mpr (by simpa))
  have hd : Disjoint (E2 S') (lowPairs L') := disjoint_left.mpr fun b hb hl =>
    hlo b hl (mem_filter.mp hb).1
  have hcb := card_le_card (union_subset hps (show lowPairs L' ⊆ E2 L' from filter_subset _ _))
  rw [card_union_of_disjoint hd] at hcb
  change (E2 S').card + (lowPairs L').card ≤ (E2 L').card at hcb
  rw [show E2 S' = _ from hE2 S,show E2 L' = _ from hE2 L,morph,morph,card_map,card_map,he] at hcb
  have hlow2 (h9 : ∀ i ∈ High, 9 ≤ deg S' i) : (lowPairs L').card ≤ 2 := by
    have hsum := sum_le_sum (s := highPoints S) (fun i hi =>
      show 7 ≤ deg (E2 S) i from by
        have h9i := h9 (e i) ((hH' _).mpr (by simpa))
        rw [hDS] at h9i
        simp only [Equiv.symm_apply_apply] at h9i
        have := CriticalCore.two_degree_lower hc i
        omega)
    simp only [sum_const,smul_eq_mul,hH] at hsum
    have hb := CriticalCore.high_degree_sum_pairs hc
    rw [hH] at hb
    omega
  have hVolLo : (lowPairs L').card ≤ 3 ∧ (q = 4 → (lowPairs L').card ≤ 2) := by
    by_cases hh9 : ∀ i ∈ High, 9 ≤ deg S' i
    · exact ⟨(hlow2 hh9).trans (by decide),fun _ => hlow2 hh9⟩
    · push Not at hh9
      obtain ⟨x,hx,h8⟩ := hh9
      have hh8 : 8 ≤ deg S (e.symm x) := (mem_filter.mp ((hH' _).mp hx)).2
      rw [hDS] at h8
      have hv77 := eight_volume hc hH (v := e.symm x) (by omega)
      let B := (lowPairs L').map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding
      have hhB (b : Block) (hb : b ∈ B) : b ∈ L ∧ b ∉ S ∧ b.card = 2 := by
        obtain ⟨a,ha,heq⟩ := mem_map.mp hb
        change a.map e.symm.toEmbedding = b at heq
        rw [← heq,card_map]
        exact ⟨(morph_mem e L a).mp (mem_filter.mp (mem_filter.mp ha).1).1,
          fun h => hlo a ha ((morph_mem e S a).mpr h),(mem_filter.mp (mem_filter.mp ha).1).2⟩
      have hdB : Disjoint S B := disjoint_left.mpr fun b hbs hb => (hhB b hb).2.1 hbs
      have hsB : S ∪ B ⊆ L := union_subset (CriticalCore.sub hc) (fun b hb => (hhB b hb).1)
      have hm := sum_card_le_of_sub hsB
      rw [sum_union hdB,sum_congr rfl (fun b hb => (hhB b hb).2.2),
        sum_const,smul_eq_mul,show B.card = (lowPairs L').card from card_map _] at hm
      change volume S + (lowPairs L').card * 2 ≤ volume L at hm
      exact ⟨by omega,by omega⟩
  refine ⟨?_,?_,?_,morph_sub e (CriticalCore.sub hc),?_,?_,?_,?_,?_,hlo,hVolLo.1,
    hlow2,by omega,hVolLo.2,?_,?_,?_,?_,?_⟩
  · intro b hb
    have ha := (morph_mem e L b).mp hb
    exact ⟨by simpa using Frame.size hh _ ha,by simpa using Frame.size_le hh _ ha⟩
  · intro a ha b hb hne
    have ha' := (morph_mem e L a).mp ha
    have hb' := (morph_mem e L b).mp hb
    have h := Frame.linear hh _ ha' _ hb' (fun h => hne (map_injective _ h))
    rwa [← map_inter,card_map] at h
  · intro i j hij
    obtain ⟨b,hb,hi,hj⟩ := Frame.cover hh (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    refine ⟨b.map e.toEmbedding,(morph_map_mem e L b).mpr hb,?_,?_⟩
    · simpa [mem_map_equiv] using hi
    · simpa [mem_map_equiv] using hj
  · intro i
    change i ∈ High ↔ 8 ≤ deg S' i
    simp only [hH', hDS,highPoints,mem_filter,mem_univ,true_and]
  · intro i
    rw [hDS]
    exact CriticalCore.degree_le hc _
  · intro i
    rw [morph_deg,mass_morph]
    exact weight_identity hh _
  · intro i
    rw [hDS,show E2 S' = _ from hE2 S,morph_deg]
    exact CriticalCore.two_degree_lower hc _
  · rw [← hee,sum_map]
    change (∑ x ∈ highPoints S, deg S' (e x)) ≤ 37
    simpa only [hDS,Equiv.symm_apply_apply] using hsum
  · intro i j hij hb
    have hbS := (morph_mem e S _).mp hb
    rw [morph_pair] at hbS
    change 14 ≤ deg S' i + deg S' j
    rw [hDS,hDS]
    exact (E19H4H1Kempe.kempe_rule1_fin12 L S (Frame.size hh)
      (Frame.linear hh) (Frame.cover hh) (CriticalCore.sub hc) (CriticalCore.uncolorable hc)
      (CriticalCore.erase_colorable hc) (e.symm.injective.ne hij) hbS).1
  · by_cases hv84 : 84 ≤ volume S
    · exact Or.inl ⟨(hfull hv84).2.2,congrArg (morph e) (hfull hv84).1⟩
    · apply Or.inr
      intro i j hi hj hij hb hd
      have hbS := (morph_mem e S _).mp hb
      rw [morph_pair] at hbS
      have hn : e.symm j ∈ neighbors S (e.symm i) \ highPoints S := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,e.symm.injective.ne hij.symm,
          mem_filter.mpr ⟨hbS,card_pair (e.symm.injective.ne hij)⟩⟩,
          fun h => hj ((hH' _).mpr h)⟩
      change deg S' i = 8 at hd
      change 7 ≤ deg S' j
      rw [hDS] at hd ⊢
      exact (Obstruction.eight_low ho (by omega) _ _ hd hn).ge
  · rw [show quads L' = morph e (quads L) from morph_cardFilter e L (· = 4),morph,card_map,hq]
  · rw [show triangles L' = morph e (triangles L) from morph_cardFilter e L (· = 3),morph,card_map]
    have h := eq_split_large hh
    omega
  · exact fun h => CriticalCore.uncolorable hc (morph_getColor e h)


private def KeepsHigh (e : Point ≃ Point) : Prop := ∀ i, e i ∈ High ↔ i ∈ High

private lemma KeepsHigh.symm {e : Point ≃ Point} (he : KeepsHigh e) : KeepsHigh e.symm := by
  intro i
  simpa using (he (e.symm i)).symm

private lemma morph_card (e : Point ≃ Point) (L : Space) : (morph e L).card = L.card :=
  card_map _

private lemma morph_sdiff (e : Point ≃ Point) (A B : Space) :
    morph e (A \ B) = morph e A \ morph e B := by
  ext b
  simp [morph_mem]

private lemma morph_quads (e : Point ≃ Point) (L : Space) : quads (morph e L) = morph e (quads L) :=
  morph_cardFilter e L (· = 4)

private lemma morph_triangles (e : Point ≃ Point) (L : Space) :
    triangles (morph e L) = morph e (triangles L) :=
  morph_cardFilter e L (· = 3)

private lemma morph_large (e : Point ≃ Point) (L : Space) : L3 (morph e L) = morph e (L3 L) :=
  morph_cardFilter e L (3 ≤ ·)

private lemma morph_pairs (e : Point ≃ Point) (L : Space) : E2 (morph e L) = morph e (E2 L) :=
  morph_cardFilter e L (· = 2)

private lemma morph_lowPairs {e : Point ≃ Point} (he : KeepsHigh e) (L : Space) :
    lowPairs (morph e L) = morph e (lowPairs L) := by
  ext b
  simp only [lowPairs,mem_filter,morph_pairs,morph_mem,mem_map_equiv]
  have hh : Disjoint b High ↔ Disjoint (b.map e.symm.toEmbedding) High := by
    simp only [disjoint_left,mem_map_equiv,Equiv.symm_symm]
    constructor
    · intro h i hi hHi
      exact h hi ((he i).mpr hHi)
    · intro h i hi hHi
      exact h (a := e.symm i) (by simpa using hi) ((KeepsHigh.symm he i).mpr hHi)
  rw [hh]

private lemma map_high {e : Point ≃ Point} (he : KeepsHigh e) :
    High.map e.toEmbedding = High := by
  ext i
  rw [mem_map_equiv, KeepsHigh.symm he]

private lemma setup_morph {L S : Space} {q : Nat} (h : Setup L S q)
    {e : Point ≃ Point} (he : KeepsHigh e) : Setup (morph e L) (morph e S) q := by
  have hl : lowPairs (morph e L) = morph e (lowPairs L) := morph_lowPairs he _
  refine ⟨?_,?_,?_,morph_sub e h.sub,?_,?_,?_,?_,?_,?_,?_,?_,h.qCase,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    simpa using h.size _ ((morph_mem _ _ _).mp hb)
  · intro a ha b hb hn
    have hh := h.linear _ ((morph_mem _ _ _).mp ha) _ ((morph_mem _ _ _).mp hb)
      (fun eq => hn (map_injective _ eq))
    rwa [← map_inter,card_map] at hh
  · intro i j hij
    obtain ⟨b,hb,hi,hj⟩ := h.cover (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    exact ⟨b.map e.toEmbedding,(morph_map_mem _ _ _).mpr hb,by simpa,by simpa⟩
  · intro i
    rw [morph_deg, ← h.high,KeepsHigh.symm he]
  · intro i
    rw [morph_deg]
    exact h.degree _
  · intro i
    rw [morph_deg,mass_morph]
    exact h.frameDeg _
  · intro i
    rw [morph_deg,morph_pairs,morph_deg]
    exact h.lower _
  · have hh := h.highSum
    rw [← map_high he,sum_map]
    change (∑ x ∈ High, deg (morph e S) (e x)) ≤ 37
    simpa only [morph_deg,Equiv.symm_apply_apply] using hh
  · intro b hb
    rw [hl,morph_mem] at hb
    rw [morph_mem]
    exact h.low _ hb
  · rw [hl,morph_card]
    exact h.low3
  · intro h9
    rw [hl,morph_card]
    apply h.low2
    intro i hi
    simpa only [morph_deg,Equiv.symm_apply_apply] using h9 (e i) ((he i).mpr hi)
  · intro hq
    rw [hl,morph_card]
    exact h.low4 hq
  · intro i j hij hb
    rw [morph_deg,morph_deg]
    apply h.pair14 _ _ (e.symm.injective.ne hij)
    have hh := (morph_mem _ _ _).mp hb
    rwa [morph_pair] at hh
  · rcases h.dense with ⟨hq,hSL⟩ | hsm
    · exact Or.inl ⟨hq,congrArg (morph e) hSL⟩
    · right
      intro i j hi hj hn hp h8
      rw [morph_deg] at h8 ⊢
      apply hsm _ _ ((KeepsHigh.symm he i).mpr hi)
        (fun hj' => hj ((KeepsHigh.symm he j).mp hj')) (e.symm.injective.ne hn) ?_ h8
      have hh := (morph_mem _ _ _).mp hp
      rwa [morph_pair] at hh
  · rw [morph_quads,morph_card]
    exact h.quads_count
  · rw [morph_triangles,morph_card]
    exact h.tris_count
  · exact fun hc => h.uncolorable (morph_getColor e hc)

private def marked (bs : List Nat) : Space := (bs.map coded).toFinset

private structure Partial (L : Space) (bs : List Nat) (P : Space) (ps : Nat) (w : Weights) : Prop where
  bounded : ∀ n ∈ bs, n < 4096
  large : marked bs ⊆ L3 L
  low : P ⊆ lowPairs L
  todo : pending L (marked bs ∪ P) ps
  wgt : ∀ i : Point, digitAt w i.val = massAt (marked bs) i + deg P i

private lemma marked_cons (b : Nat) (bs : List Nat) :
    marked (b :: bs) = insert (coded b) (marked bs) := by simp [marked]

private lemma marked_append (bs : List Nat) (b : Nat) :
    marked (bs ++ [b]) = insert (coded b) (marked bs) := by
  ext a
  simp [marked,or_comm]

private lemma mass_mono {A B : Space} (hs : A ⊆ B) (i : Point) :
    massAt A i ≤ massAt B i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) (fun _ _ _ => Nat.zero_le _)

private lemma no_low_inc {L P : Space} (hP : P ⊆ lowPairs L) {i : Point} (hi : i ∈ High) :
    deg P i = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hh := (mem_filter.mp hb)
  exact disjoint_left.mp (mem_filter.mp (hP hh.1)).2 hh.2 hi


private lemma morph_same_on {e : Point ≃ Point} {A : Space}
    (h : ∀ b ∈ A, b.map e.toEmbedding = b) : morph e A = A := by
  ext b
  rw [morph,mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have hab : a = b := (h a ha).symm.trans he
    exact hab ▸ ha
  · exact fun hb => ⟨b,hb,h b hb⟩

private lemma fixed_block {e : Point ≃ Point} {b : Block} (h : ∀ i ∈ b, e i = i) :
    b.map e.toEmbedding = b := by
  ext j
  simp only [mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    have hij : i = j := (h i hi).symm.trans he
    exact hij ▸ hi
  · exact fun hj => ⟨j,hj,h j hj⟩

private lemma swap_high {a b : Point} (ha : a ∈ High) (hb : b ∈ High) :
    KeepsHigh (Equiv.swap a b) := by
  intro j
  by_cases hja : j = a
  · subst j
    simp [ha,hb]
  by_cases hjb : j = b
  · subst j
    simp [ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne hja hjb]

private lemma swap_low {a b i : Point} (ha : a ∈ High) (hb : b ∈ High) (hi : i ∉ High) :
    Equiv.swap a b i = i :=
  Equiv.swap_apply_of_ne_of_ne (fun e => hi (e.symm ▸ ha)) (fun e => hi (e.symm ▸ hb))

private lemma swap_fixed_block {a b : Point} {c : Block} (h : a ∈ c ↔ b ∈ c) :
    c.map (Equiv.swap a b).toEmbedding = c := by
  ext j
  rw [mem_map_equiv,Equiv.symm_swap]
  by_cases hja : j = a
  · subst j
    rw [Equiv.swap_apply_left]
    exact h.symm
  by_cases hjb : j = b
  · subst j
    rw [Equiv.swap_apply_right]
    exact h
  rw [Equiv.swap_apply_of_ne_of_ne hja hjb]


private def skippedPts (P : Space) : Block := P.biUnion id

private def skippedMask (P : Space) : Nat := encode12 (skippedPts P)

private lemma skippedMask_empty : skippedMask ∅ = 0 := by
  simp [skippedMask,skippedPts,encode12]

private lemma skippedMask_insert (P : Space) (b : Block) :
    skippedMask (insert b P) = skippedMask P ||| encode12 b := by
  have hpt : skippedPts (insert b P) = skippedPts P ∪ b := by
    ext i
    simp [skippedPts,or_comm]
  rw [skippedMask,hpt]
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [skippedMask,Nat.testBit_or,Bool.or_eq_true,testBit_encode12_nat,mem_union]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi.elim (fun h => Or.inl ⟨i,h,rfl⟩) (fun h => Or.inr ⟨i,h,rfl⟩)
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨i,Or.inl hi,rfl⟩
    · exact ⟨i,Or.inr hi,rfl⟩

private lemma swap_keeps {a b : Point} (hh : b ∈ High ↔ a ∈ High) :
    KeepsHigh (Equiv.swap a b) := by
  intro j
  by_cases hja : j = a
  · subst j
    simpa only [Equiv.swap_apply_left] using hh
  by_cases hjb : j = b
  · subst j
    simpa only [Equiv.swap_apply_right] using hh.symm
  rw [Equiv.swap_apply_of_ne_of_ne hja hjb]

private lemma canonical_pivot (bs : List Nat) (P : Space) {i j k : Point}
    (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ k' : Point, ∃ e : Point ≃ Point,
      e k = k' ∧ KeepsHigh e ∧ e i = i ∧ e j = j ∧
      morph e (marked bs) = marked bs ∧ morph e P = P ∧
      canonicalNext bs (skippedMask P) i.val j.val k'.val = true := by
  classical
  by_cases ht : (skippedMask P).testBit k.val = true
  · refine ⟨k,Equiv.refl _,rfl,fun _ => Iff.rfl,rfl,rfl,?_ ,?_ ,?_⟩
    · apply morph_same_on
      intro b hb
      exact fixed_block (fun _ _ => rfl)
    · apply morph_same_on
      intro b hb
      exact fixed_block (fun _ _ => rfl)
    · simp [canonicalNext,ht]
  · let D := (univ : Finset Point).filter (fun v =>
      swapCandidate (skippedMask P) i.val j.val k.val v.val = true ∧
      samePointRows bs k.val v.val = true)
    have hon (a b : Point) :
        swapCandidate (skippedMask P) i.val j.val a.val b.val = true ↔
          (a ∈ High ↔ b ∈ High) ∧ (b ≠ i ∧ b ≠ j) ∧ b ∉ skippedPts P := by
      have hn : (!(skippedMask P).testBit b.val) = true ↔ b ∉ skippedPts P := by
        constructor
        · intro h hb
          have he := (testBit_encode12 (skippedPts P) b).mpr hb
          simp only [skippedMask,he,Bool.not_true,Bool.false_eq_true] at h
        · intro h
          have he : (skippedMask P).testBit b.val = false :=
            Bool.eq_false_iff.mpr (fun ht => h ((testBit_encode12 (skippedPts P) b).mp ht))
          simp [he]
      have hbi : b.val ≠ i.val ↔ b ≠ i :=
        not_congr ⟨Fin.ext,congrArg Fin.val⟩
      have hbj : b.val ≠ j.val ↔ b ≠ j :=
        not_congr ⟨Fin.ext,congrArg Fin.val⟩
      simp only [swapCandidate,Bool.and_eq_true,decide_eq_true_eq,hn,← high_mem,hbi,hbj,and_assoc]
    have hk0 : k ∉ skippedPts P := by
      rw [← testBit_encode12,← skippedMask]
      exact ht
    have hin : k ∈ D := mem_filter.mpr ⟨mem_univ _,(hon k k).mpr ⟨Iff.rfl,⟨hki,hkj⟩,hk0⟩,
      point_rows.mpr (by simp)⟩
    obtain ⟨k',hkk,hmax⟩ := exists_max_image D Fin.val ⟨k,hin⟩
    obtain ⟨hclass,⟨hki',hkj'⟩,hk'0⟩ := (hon k k').mp (mem_filter.mp hkk).2.1
    have hrows := (mem_filter.mp hkk).2.2
    refine ⟨k',Equiv.swap k k',Equiv.swap_apply_left _ _,swap_keeps hclass.symm,
      Equiv.swap_apply_of_ne_of_ne hki.symm hki'.symm,
      Equiv.swap_apply_of_ne_of_ne hkj.symm hkj'.symm,?_ ,?_ ,?_⟩
    · apply morph_same_on
      intro c hc
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      apply swap_fixed_block
      rw [← getBit k.isLt,← getBit k'.isLt,point_rows.mp hrows n hn]
    · apply morph_same_on
      intro c hc
      apply swap_fixed_block
      constructor
      · intro hk
        exact (hk0 (mem_biUnion.mpr ⟨c,hc,hk⟩)).elim
      · intro hk
        exact (hk'0 (mem_biUnion.mpr ⟨c,hc,hk⟩)).elim
    · apply Bool.or_eq_true_iff.mpr
      right
      apply List.all_eq_true.mpr
      intro v hv
      have hv' := List.mem_range.mp hv
      let a : Point := ⟨v,hv'⟩
      by_cases hd : swapCandidate (skippedMask P) i.val j.val k'.val v = true
      · by_cases hle : v ≤ k'.val
        · simp [hd,hle]
        · have hneq : samePointRows bs k'.val v ≠ true := by
            intro hrow
            obtain ⟨ha,hn,hout⟩ := (hon k' a).mp hd
            have hrows' : samePointRows bs k.val v = true := point_rows.mpr fun m hm =>
              (point_rows.mp hrows m hm).trans (point_rows.mp hrow m hm)
            have hv : a ∈ D := mem_filter.mpr ⟨mem_univ _,
              (hon k a).mpr ⟨hclass.trans ha,hn,hout⟩,hrows'⟩
            exact hle (hmax a hv)
          simp [hd,hle,Bool.eq_false_iff.mpr hneq]
      · simp [Bool.eq_false_iff.mpr hd]

private lemma pending_from_done {L D : Space} {ps : Nat} {x y : Point}
    (h : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (hd : D ⊆ L) (hp : pending L D ps) (hxy : x ≠ y) :
    Active ps x y ↔ ¬ ∃ b ∈ D, x ∈ b ∧ y ∈ b := by
  rw [hp x y hxy]
  constructor
  · rintro ⟨b,hb,hx,hy⟩ ⟨c,hc,hcx,hcy⟩
    have he := unique h (mem_sdiff.mp hb).1 (hd hc) hxy hx hy hcx hcy
    exact (mem_sdiff.mp hb).2 (he.symm ▸ hc)
  · intro hn
    obtain ⟨b,hb,hbx,hby⟩ := hc x y hxy
    exact ⟨b,mem_sdiff.mpr ⟨hb,fun hD => hn ⟨b,hD,hbx,hby⟩⟩,hbx,hby⟩

private lemma transport_partial {L S L' S' : Space} {q : Nat} (h : Setup L S q)
    (h' : Setup L' S' q)
    {bs : List Nat} {P : Space} {ps w : Nat} (p : Partial L bs P ps w)
    (hmark : marked bs ⊆ L3 L') (hP : P ⊆ lowPairs L') :
    Partial L' bs P ps w := by
  refine ⟨p.bounded,hmark,hP,?_ ,p.wgt⟩
  intro x y hxy
  have hsub : marked bs ∪ P ⊆ L :=
    union_subset (p.large.trans (filter_subset _ _))
      (p.low.trans ((filter_subset _ _).trans (filter_subset _ _)))
  rw [pending_from_done h.linear h.cover hsub p.todo hxy]
  constructor
  · intro hn
    obtain ⟨b,hb,hbx,hby⟩ := h'.cover x y hxy
    exact ⟨b,mem_sdiff.mpr ⟨hb,fun hD => hn ⟨b,hD,hbx,hby⟩⟩,hbx,hby⟩
  · rintro ⟨b,hb,hbx,hby⟩ ⟨c,hc,hcx,hcy⟩
    have hs : marked bs ∪ P ⊆ L' :=
      union_subset (hmark.trans (filter_subset _ _))
        (hP.trans ((filter_subset _ _).trans (filter_subset _ _)))
    have he := unique h'.linear (mem_sdiff.mp hb).1 (hs hc) hxy hbx hby hcx hcy
    exact (mem_sdiff.mp hb).2 (he.symm ▸ hc)

private lemma high_ok {L S : Space} {q : Nat} (h : Setup L S q)
    {A P : Space} (hA : A ⊆ L) (hP : P ⊆ lowPairs L) (w : Weights)
    (hw : ∀ i : Point, digitAt w i.val = massAt A i + deg P i) :
    whighOK w = true := by
  apply whigh_of_bounds
  intro j hj
  have hj' : 8 ≤ j ∧ j < 12 := by simp [highPts] at hj; omega
  let i : Point := ⟨j,hj'.2⟩
  have hi := (h.high i).mp ((high_mem i).mpr hj'.1)
  have hd := card_le_card (filter_subset_filter (fun b : Block => i ∈ b) h.sub)
  have hg := h.frameDeg i
  have hm := mass_mono hA i
  have hw' : digitAt w j = massAt A i := by rw [show digitAt w j = _ from hw i,no_low_inc hP ((high_mem i).mpr hj'.1),add_zero]
  change deg S i ≤ deg L i at hd
  omega

private lemma digit_budget {L S : Space} {q : Nat} (h : Setup L S q)
    {A P : Space} (hA : A ⊆ L) (hP : P ⊆ lowPairs L) (i : Point) :
    massAt A i + deg P i ≤ 11 := by
  have hP' : P ⊆ L := hP.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hD : deg P i ≤ deg L i := card_le_card (filter_subset_filter _ hP')
  have hm := mass_mono hA i
  have hf := h.frameDeg i
  omega

private lemma mass_insert {A : Space} {b : Block} (hb : b ∉ A) (i : Point) :
    massAt (insert b A) i = massAt A i + (if i ∈ b then kindWeight b else 0) := by
  unfold massAt inc
  rw [filter_insert]
  by_cases hi : i ∈ b
  · simp only [if_pos hi,sum_insert (fun hn => hb (mem_filter.mp hn).1)] <;> omega
  · simp [hi]

private lemma phase_large {L S : Space} {q : Nat} {bs : List Nat} {P : Space}
    {ps : Nat} {w : Weights} (p : Partial L bs P ps w) (h : Setup L S q) {b : Block}
    (hb : b ∈ L \ (marked bs ∪ P)) (h3 : 3 ≤ b.card) :
    Partial L (encode12 b :: bs) P (dropPairs ps (cut (encode12 b)))
      (addWeight w (encode12 b) (kindWeight b)) := by
  have hbl := (mem_sdiff.mp hb).1
  have hbn : b ∉ marked bs := fun hh => (mem_sdiff.mp hb).2 (mem_union_left _ hh)
  have hm : marked (encode12 b :: bs) = insert b (marked bs) := by
    simp [marked_cons,coded,decode12_encode12]
  have ha : insert b (marked bs) ⊆ L3 L := insert_subset (mem_filter.mpr ⟨hbl,h3⟩) p.large
  have hsz := (h.size b hbl).2
  have hk : kindWeight b < 16 := by unfold kindWeight; omega
  have hW (i : Point) : digitAt w i.val + (if (encode12 b).testBit i.val then kindWeight b else 0) =
      massAt (insert b (marked bs)) i + deg P i := by
    rw [p.wgt i,mass_insert hbn]
    by_cases hi : i ∈ b
    · rw [(testBit_encode12 b i).mpr hi,if_pos rfl,if_pos hi]
      omega
    · rw [show (encode12 b).testBit i.val = false from Bool.eq_false_iff.mpr
        (fun he => hi ((testBit_encode12 b i).mp he)),if_neg Bool.noConfusion,if_neg hi]
      omega
  refine ⟨?_,hm.symm ▸ ha,p.low,?_,?_⟩
  · intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact encode12_lt b
    · exact p.bounded n hn
  · rw [hm,insert_union]
    exact pending_step h.linear p.todo hbl
  · intro i
    rw [hm,digitAt_addWeight w _ _ hk (fun j hj => by
      rw [show digitAt w j + (if (encode12 b).testBit j then kindWeight b else 0) = _ from hW ⟨j,hj⟩]
      exact (digit_budget h (ha.trans (filter_subset _ _)) p.low ⟨j,hj⟩).trans_lt (by decide)) i.isLt]
    exact hW i

private lemma mass_large {L : Space} (hsize : ∀ b ∈ L, 2 ≤ b.card) {A : Space}
    (hA : A = L3 L) (i : Point) : massAt A i = massAt L i := by
  subst A
  apply sum_subset (filter_subset_filter _ (filter_subset _ _))
  intro b hb hn
  have hb' := hsize b (mem_filter.mp hb).1
  have h0 : b.card < 3 := by
    by_contra! h3
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hb).1,h3⟩,(mem_filter.mp hb).2⟩)
  change b.card - 2 = 0
  omega

private lemma mask_pair {i j : Point} (h : i ≠ j) :
    encode12 ({i,j} : Block) = (1 <<< i.val) ||| (1 <<< j.val) := by
  simpa only [Nat.shiftLeft_eq,one_mul] using encode12_pair i j h

private lemma cut_pair {i j : Point} (h : i ≠ j) :
    cut (encode12 ({i,j} : Block)) = edgeMask i.val j.val := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [cut_bit_gen,edgeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,ha,hb,h1,h2,rfl⟩
    have ha' := (testBit_encode12 ({i,j} : Block) ⟨a,ha.trans hb⟩).mp h1
    have hb' := (testBit_encode12 ({i,j} : Block) ⟨b,hb⟩).mp h2
    simp only [mem_insert,mem_singleton] at ha' hb'
    rcases ha' with h1|h1 <;> rcases hb' with h2|h2 <;>
      have eq1 := congrArg Fin.val h1 <;> have eq2 := congrArg Fin.val h2 <;>
      change a = _ at eq1 <;> change b = _ at eq2 <;>
      rw [eq1,eq2] at ha ⊢ <;> first | omega | simp [eid_comm]
  · rintro rfl
    exact cut_bit_gen.mp ((cut_bit h).mpr (by simp [coded,decode12_encode12]))

private lemma point_card (f : Nat → Bool) :
    (pts.filter f).length = (univ.filter fun i : Point => f i.val = true).card := by
  have hh : (pts.filter f).Nodup := (List.nodup_range).filter f
  rw [← List.toFinset_card_of_nodup hh]
  refine card_bij (fun j hj => (⟨j,List.mem_range.mp ((List.mem_filter.mp
      (List.mem_toFinset.mp hj)).1)⟩ : Point)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(List.mem_filter.mp (List.mem_toFinset.mp hj)).2⟩
  · intro a ha b hb h
    exact congrArg Fin.val h
  · intro i hi
    exact ⟨i.val,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩),rfl⟩

private lemma low_point_card (f : Nat → Bool) :
    ((List.range 8).filter f).length =
      (univ.filter fun i : Point => i ∉ High ∧ f i.val = true).card := by
  have h : (List.range 8).filter f = pts.filter (fun i => i < 8 && f i) := by
    have hr : List.range 8 = pts.filter (fun i => i < 8) := by decide
    nth_rw 1 [hr]
    rw [List.filter_filter]
    congr 1
    funext i
    cases f i <;> by_cases hi : i < 8 <;> simp [hi]
  rw [h, point_card]
  congr 1
  ext i
  simp [high_mem,Nat.not_le]

private lemma trimmed_bound {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) (hB : marked bs = L3 L) (j : Point) :
    deg S j ≤ 11 - digitAt w j.val := by
  rw [p.wgt j,mass_large (fun b hb => (h.size b hb).1) hB]
  have hP : P ⊆ L := p.low.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hd : Disjoint (inc S j) (inc P j) :=
    disjoint_left.mpr (fun b hb hp => h.low b (p.low (mem_filter.mp hp).1) (mem_filter.mp hb).1)
  have hh : inc S j ∪ inc P j ⊆ inc L j := union_subset (filter_subset_filter _ h.sub) (filter_subset_filter _ hP)
  have hc := card_le_card hh
  rw [card_union_of_disjoint hd] at hc
  change deg S j + deg P j ≤ deg L j at hc
  have := h.frameDeg j
  omega

private lemma canDegree_of_setup {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) (hB : marked bs = L3 L)
    (hsmall : ∀ i j : Point, i ∈ High → j ∉ High → i ≠ j →
      ({i,j} : Block) ∈ S → deg S i = 8 → 7 ≤ deg S j)
    {i : Point} (hi : i ∈ High) :
    canDegree ps w i.val (deg S i) = true := by
  have hweight : 11 - digitAt w i.val = deg L i := by
    rw [p.wgt i,mass_large (fun b hb => (h.size b hb).1) hB,no_low_inc p.low hi]
    have := h.frameDeg i
    omega
  have active (j : Point) (hj : i ≠ j) : Active ps i j ↔ ({i,j} : Block) ∈ E2 L := by
    rw [p.todo i j hj]
    constructor
    · rintro ⟨b,hb,hi',hj'⟩
      have hbL := (mem_sdiff.mp hb).1
      have hnb := (mem_sdiff.mp hb).2
      have hn3 : ¬ 3 ≤ b.card := fun hh =>
        hnb (mem_union_left _ (hB.symm ▸ mem_filter.mpr ⟨hbL,hh⟩))
      have hb2 : b.card = 2 := by have := (h.size b hbL).1; omega
      have hb' : ({i,j} : Block) = b :=
        eq_of_subset_of_card_le (insert_subset hi' (singleton_subset_iff.mpr hj')) (by rw [hb2,card_pair hj])
      exact mem_filter.mpr ⟨hb'.symm ▸ hbL,card_pair hj⟩
    · intro hb
      have hb2 := (mem_filter.mp hb).2
      refine ⟨_,mem_sdiff.mpr ⟨(mem_filter.mp hb).1,?_⟩,by simp,by simp⟩
      rw [mem_union,hB,not_or]
      refine ⟨fun hh => ?_,fun hp => ?_⟩
      · have h3 := (mem_filter.mp hh).2
        omega
      · exact disjoint_left.mp (mem_filter.mp (p.low hp)).2 (by simp) hi
  have hrow : rowDeg ps i.val = deg (E2 L) i := by
    rw [rowDeg_eq,point_card, ← g2_nbr_card_eq_deg i]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true,bne_iff_ne,ne_eq,neighbors]
    constructor
    · rintro ⟨hj,hact⟩
      have hne : j ≠ i := fun he => hj (congrArg Fin.val he)
      exact ⟨hne,(active j hne.symm).mp hact⟩
    · rintro ⟨hj,hpair⟩
      exact ⟨Fin.val_injective.ne hj,(active j (Ne.symm hj)).mpr hpair⟩
  let W := univ.filter fun j : Point =>
    j ∉ High ∧ i ≠ j ∧ ({i,j} : Block) ∈ E2 L ∧
      (11 - digitAt w j.val + deg S i < 14 ∨ (deg S i = 8 ∧ 11 - digitAt w j.val < 7))
  have hbad : bad ps w i.val (deg S i) = W.card := by
    rw [bad_eq,low_point_card]
    unfold badPoint
    congr 1
    ext j
    change j ∈ univ.filter _ ↔ j ∈ univ.filter _
    simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨hj,hA,hd⟩
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      exact ⟨hj,hne,(active j hne).mp hA,hd⟩
    · rintro ⟨hj,hne,hp,hd⟩
      exact ⟨hj,(active j hne).mpr hp,hd⟩
  let X := W.image fun j => ({i,j} : Block)
  have hX : X.card = W.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have hne := (mem_filter.mp (mem_coe.mp ha)).2.2.1
    change ({i,a} : Block) = {i,b} at he
    have hma : a ∈ ({i,b} : Block) := he ▸ mem_insert_of_mem (mem_singleton_self a)
    exact (mem_insert.mp hma).resolve_left hne.symm |> mem_singleton.mp
  have hXin : X ⊆ inc (E2 L) i := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2.2.2.1,by simp⟩
  have hXout : Disjoint X (inc S i) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨hlo,hne,_,hd⟩ := (mem_filter.mp hj).2
    have hdeg := trimmed_bound h p hB j
    rcases hd with hd | ⟨hd,hlt⟩
    · have := h.pair14 i j hne (mem_filter.mp hb).1
      omega
    · have := hsmall i j hi hlo hne (mem_filter.mp hb).1 hd
      omega
  have hTot := card_le_card (union_subset
    (show X ⊆ inc L i from fun a ha => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp (hXin ha)).1).1,(mem_filter.mp (hXin ha)).2⟩)
    (show inc S i ⊆ inc L i from filter_subset_filter _ h.sub))
  rw [card_union_of_disjoint hXout,hX] at hTot
  change W.card + deg S i ≤ deg L i at hTot
  have hTot2 := card_le_card (union_subset hXin
    (show inc (E2 S) i ⊆ inc (E2 L) i from filter_subset_filter _ (filter_subset_filter _ h.sub)))
  have hd2 : Disjoint X (inc (E2 S) i) :=
    hXout.mono_right (filter_subset_filter _ (filter_subset _ _))
  rw [card_union_of_disjoint hd2,hX] at hTot2
  change W.card + deg (E2 S) i ≤ deg (E2 L) i at hTot2
  have hg := h.lower i
  simp only [canDegree,hbad,hweight,hrow,Bool.and_eq_true,decide_eq_true_eq]
  omega

private lemma possible_actual {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) (hB : marked bs = L3 L) (hPl : P = lowPairs L) :
    possible q P.card ps w = true := by
  rcases h.dense with ⟨hq,hSL⟩ | hsmall
  · have hP0 : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact h.low a (p.low ha) (hSL.symm ▸ (mem_filter.mp (mem_filter.mp (p.low ha)).1).1)
    have hp0 : P.card = 0 := by simp [hP0]
    have hweight (j : Point) : 11 - digitAt w j.val = deg L j := by
      rw [p.wgt j,hP0,mass_large (fun b hb => (h.size b hb).1) hB]
      have := h.frameDeg j
      have h0 : deg (∅ : Space) j = 0 := by simp [deg,inc]
      omega
    simp only [possible,hq,hp0,beq_self_eq_true,Bool.true_and]
    apply Bool.or_eq_true_iff.mpr
    left
    simp only [okFull,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,?_⟩,?_⟩
    · have hh := h.highSum
      rw [hSL] at hh
      have hset : High = ({(8 : Point),9,10,11} : Block) := by decide
      rw [hset, sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at hh
      simpa only [highPts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        show 11-digitAt w 8 = deg L 8 from hweight 8, show 11-digitAt w 9 = deg L 9 from hweight 9,
        show 11-digitAt w 10 = deg L 10 from hweight 10,show 11-digitAt w 11 = deg L 11 from hweight 11,
        Nat.add_zero,Nat.add_assoc] using hh
    · apply List.all_eq_true.mpr
      intro j hj
      have hj' := List.mem_range.mp hj
      let v : Point := ⟨j,hj'.trans (by decide)⟩
      have hv : v ∉ High := by rw [high_mem]; exact Nat.not_le.mpr hj'
      have hn : ¬ 8 ≤ deg S v := fun he => hv ((h.high v).mpr he)
      rw [hSL] at hn
      exact decide_eq_true (show 11-digitAt w j ≤ 7 from by have := hweight v; change 11-digitAt w j = deg L v at this; omega)
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    have hi' : 8 ≤ i ∧ i < 12 := by simp [highPts] at hi; omega
    have hj' := List.mem_range.mp hj
    rw [hweight ⟨i,hi'.2⟩,hweight ⟨j,hj'.trans (by decide)⟩]
    by_cases hact : ps.testBit (eid i j) = true
    · have hne : (⟨i,hi'.2⟩ : Point) ≠ ⟨j,hj'.trans (by decide)⟩ := fun hh =>
        by
          have hEq : i = j := congrArg Fin.val hh
          omega
      obtain ⟨b,hb,bi,bj⟩ := (p.todo _ _ hne).mp hact
      have hbL := (mem_sdiff.mp hb).1
      have h3 : ¬ 3 ≤ b.card := fun hh =>
        (mem_sdiff.mp hb).2 (mem_union_left _ (hB.symm ▸ mem_filter.mpr ⟨hbL,hh⟩))
      have hb2 := (h.size b hbL).1
      have hp : ({(⟨i,hi'.2⟩ : Point),⟨j,hj'.trans (by decide)⟩} : Block) = b :=
        eq_of_subset_of_card_le (insert_subset bi (singleton_subset_iff.mpr bj))
          (by rw [card_pair hne]; omega)
      have hh := h.pair14 _ _ hne (hp.symm ▸ hSL.symm ▸ hbL)
      simpa [hact,hSL] using hh
    · simp [Bool.eq_false_iff.mpr hact]
  · simp only [possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    right
    refine ⟨?_,List.all_eq_true.mpr ?_⟩
    · rw [hPl]
      split
      · exact h.low3
      · rename_i hne
        rcases h.qCase with h3|h4
        · simp [h3] at hne
        · exact h.low4 h4
    · intro i hi
      have hic : 8 ≤ i ∧ i < 12 := by simp [highPts] at hi; omega
      let v : Point := ⟨i,hic.2⟩
      have hv := (high_mem v).mpr hic.1
      have hg : canDegree ps w i (deg S v) = true := canDegree_of_setup h p hB hsmall hv
      have h8 := (h.high _).mp hv
      have h10 := h.degree v
      have hv' : deg S v = 8 ∨ deg S v = 9 ∨ deg S v = 10 := by omega
      rcases hv' with he|he|he <;> simp [he] at hg <;> simp [hg]

private lemma weak_upper {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) (i : Point) : deg S i ≤ 11 - digitAt w i.val := by
  have hp : P ⊆ L := p.low.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hs : inc S i ∪ inc P i ⊆ inc L i :=
    union_subset (filter_subset_filter _ h.sub) (filter_subset_filter _ hp)
  have hd : Disjoint (inc S i) (inc P i) :=
    disjoint_left.mpr (fun b hb hp => h.low b (p.low (mem_filter.mp hp).1) (mem_filter.mp hb).1)
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  change deg S i + deg P i ≤ deg L i at hc
  have hw := mass_mono (p.large.trans (filter_subset _ _)) i
  rw [p.wgt i]
  have hh := h.frameDeg i
  omega


private lemma low_row_bound {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) (hq : quads L ⊆ marked bs)
    {i : Point} (hi : i ∉ High) : deg S i ≤ lowCeiling ps w i.val := by
  let A := marked bs
  let D := inc (L \ (A ∪ P)) i
  let R := lowPairs L \ P
  let F (b : Block) := (b \ High).erase i
  let N := univ.filter (fun j : Point => j ∉ High ∧ j ≠ i ∧ Active ps i j)
  have hN : lowRow ps i.val = N.card := by
    unfold lowRow
    rw [low_point_card]
    congr 1
    ext j
    change j ∈ univ.filter _ ↔ j ∈ univ.filter _
    simp [N,Active,Fin.ext_iff]
  have hsub : N ⊆ D.biUnion F := by
    intro j hj
    obtain ⟨hjH,hne,act⟩ := (mem_filter.mp hj).2
    obtain ⟨b,hb,hib,hjb⟩ := (p.todo i j hne.symm).mp act
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hib⟩,mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hjb,hjH⟩⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  have hp (b : Block) (hb : b ∈ D) :
      (F b).card ≤ 2*kindWeight b + 2*(if b ∈ inc R i then 1 else 0) := by
    obtain ⟨hb',hib⟩ := mem_filter.mp hb
    obtain ⟨hbL,hbn⟩ := mem_sdiff.mp hb'
    have h4 : b.card ≠ 4 := fun eq =>
      hbn (mem_union_left _ (hq (mem_filter.mpr ⟨hbL,eq⟩)))
    have hsz := h.size b hbL
    have hcap := card_le_card (show F b ⊆ b.erase i from fun j hj =>
      mem_erase.mpr ⟨(mem_erase.mp hj).1,(mem_sdiff.mp (mem_erase.mp hj).2).1⟩)
    rw [card_erase_of_mem hib] at hcap
    by_cases hb3 : b.card = 3
    · unfold kindWeight
      omega
    · have hb2 : b.card = 2 := by omega
      by_cases hz : (F b).Nonempty
      · obtain ⟨j,hj⟩ := hz
        have hne := (mem_erase.mp hj).1
        have hj' := mem_sdiff.mp (mem_erase.mp hj).2
        have he : ({i,j} : Block) = b := eq_of_subset_of_card_le
          (insert_subset hib (singleton_subset_iff.mpr hj'.1)) (by rw [card_pair hne.symm,hb2])
        have hlow : b ∈ lowPairs L := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hbL,hb2⟩,?_⟩
          rw [← he,disjoint_left]
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl
          · exact hi
          · exact hj'.2
        have hbR : b ∈ inc R i := mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hlow,fun hh => hbn (mem_union_right _ hh)⟩,hib⟩
        simp [hbR,kindWeight,hb2]
        omega
      · rw [not_nonempty_iff_eq_empty.mp hz,card_empty]
        exact Nat.zero_le _
  have hsum := (hle.trans (sum_le_sum hp))
  simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id] at hsum
  have hx : ((D.filter fun b => b ∈ inc R i)).card ≤ deg R i :=
    card_le_card (fun b hb => (mem_filter.mp hb).2)
  have ha : inc A i ⊆ inc L i := filter_subset_filter _ (p.large.trans (filter_subset _ _))
  have hd : Disjoint D (inc A i) := disjoint_left.mpr
    (fun b hb ha => (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_union_left _ (mem_filter.mp ha).1))
  have hDL : D ⊆ inc L i := filter_subset_filter _ (sdiff_subset)
  have hm := sum_le_sum_of_subset_of_nonneg (union_subset hDL ha)
    (f := kindWeight) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hd] at hm
  change (∑ b ∈ D, kindWeight b) + massAt A i ≤ massAt L i at hm
  have hl : lowPairs L ⊆ L := (filter_subset _ _).trans (filter_subset _ _)
  have hdisS : Disjoint (inc S i) (inc (lowPairs L) i) := disjoint_left.mpr
    (fun b hb he => h.low b (mem_filter.mp he).1 (mem_filter.mp hb).1)
  have hsub' : inc S i ∪ inc (lowPairs L) i ⊆ inc L i :=
    union_subset (filter_subset_filter _ h.sub) (filter_subset_filter _ hl)
  have hdS := card_le_card hsub'
  rw [card_union_of_disjoint hdisS] at hdS
  change deg S i + deg (lowPairs L) i ≤ deg L i at hdS
  have hpR : inc R i = inc (lowPairs L) i \ inc P i := by
    ext b
    simp only [inc,R,mem_filter,mem_sdiff]
    tauto
  have hr := card_sdiff_of_subset (filter_subset_filter (fun b : Block => i ∈ b) p.low)
  change (inc (lowPairs L) i \ inc P i).card = (inc (lowPairs L) i).card - (inc P i).card at hr
  rw [← hpR] at hr
  change deg R i = deg (lowPairs L) i - deg P i at hr
  have hP := card_le_card (filter_subset_filter (fun b : Block => i ∈ b) p.low)
  change deg P i ≤ deg (lowPairs L) i at hP
  have hrow : lowRow ps i.val ≤ 2 * (∑ b ∈ D, kindWeight b) + 2 * deg R i := by
    rw [hN]
    omega
  have hhalf : (lowRow ps i.val + 1)/2 ≤ (∑ b ∈ D, kindWeight b) + deg R i := by omega
  change (∑ b ∈ D, kindWeight b) + massAt (marked bs) i ≤ massAt L i at hm
  have hs := h.frameDeg i
  have hmain : deg S i + massAt (marked bs) i + deg P i + (lowRow ps i.val + 1)/2 ≤ 11 := by
    omega
  unfold lowCeiling
  rw [p.wgt i]
  omega

private lemma remaining_weight_bound {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) (hq : quads L ⊆ marked bs) (hp : P = ∅) (i : Point) :
    massAt L i ≤ digitAt w i.val + rowDeg ps i.val / 2 := by
  let A := marked bs
  let D := inc (L \ A) i
  let N := univ.filter (fun j : Point => j ≠ i ∧ Active ps i j)
  have he : rowDeg ps i.val = N.card := by
    rw [rowDeg_eq,point_card]
    congr 1
    ext j
    simp [N,Active,Fin.ext_iff]
  have hd : D.biUnion (fun b => b.erase i) ⊆ N := by
    intro j hj
    obtain ⟨b,hb,hn⟩ := mem_biUnion.mp hj
    obtain ⟨hb',hib⟩ := mem_filter.mp hb
    obtain ⟨hjn,hjb⟩ := mem_erase.mp hn
    refine mem_filter.mpr ⟨mem_univ _,hjn,(p.todo i j hjn.symm).mpr ⟨b,?_,hib,hjb⟩⟩
    simpa [hp] using hb'
  have hdis : (D : Set Block).PairwiseDisjoint (fun b => b.erase i) := by
    intro a ha b hb hn
    rw [Function.onFun,disjoint_left]
    intro j haj hbj
    have hia := (mem_filter.mp (mem_coe.mp ha)).2
    have hib := (mem_filter.mp (mem_coe.mp hb)).2
    have hla := (mem_sdiff.mp (mem_filter.mp (mem_coe.mp ha)).1).1
    have hlb := (mem_sdiff.mp (mem_filter.mp (mem_coe.mp hb)).1).1
    exact hn (unique h.linear hla hlb (mem_erase.mp haj).1.symm hia
      (mem_erase.mp haj).2 hib (mem_erase.mp hbj).2)
  have hcd := card_le_card hd
  rw [card_biUnion hdis,← he] at hcd
  have hDwt : 2*(∑ b ∈ D, kindWeight b) ≤ rowDeg ps i.val := by
    calc
      _ = ∑ b ∈ D, 2*kindWeight b := mul_sum ..
      _ ≤ ∑ b ∈ D, (b.erase i).card := sum_le_sum (fun b hb => by
        obtain ⟨hbL,hbn⟩ := mem_sdiff.mp (mem_filter.mp hb).1
        have hb4 : b.card ≠ 4 := fun he => hbn (hq (mem_filter.mpr ⟨hbL,he⟩))
        have hsz := h.size b hbL
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        unfold kindWeight
        omega)
      _ ≤ _ := hcd
  have hu : inc A i ∪ D = inc L i := by
    ext b
    have hs : b ∈ A → b ∈ L := fun hb => (mem_filter.mp (p.large hb)).1
    simp only [inc,D,mem_union,mem_filter,mem_sdiff]
    tauto
  have hdd : Disjoint (inc A i) D := by
    rw [disjoint_left]
    intro b hb hbd
    exact (mem_sdiff.mp (mem_filter.mp hbd).1).2 (mem_filter.mp hb).1
  have hM : massAt A i + (∑ b ∈ D, kindWeight b) = massAt L i := by
    unfold massAt
    rw [← hu,sum_union hdd]
  change massAt (marked bs) i + (∑ b ∈ D, kindWeight b) = massAt L i at hM
  rw [p.wgt i,hp,show deg (∅ : Space) i = 0 from by simp [deg,inc]]
  omega

private lemma strong_row_ge {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) {i : Point} (hi : i ∈ High)
    {d : Nat} (hd : deg S i ≤ d) (s : Bool) (dlo : Nat → Nat)
    (hlo : ∀ j : Point, j ∉ High → deg S j ≤ dlo j.val)
    (hsm : s = true → d = 8 →
      ∀ j : Point, j ∉ High → i ≠ j → ({i,j} : Block) ∈ S → 7 ≤ deg S j) :
    deg (E2 S) i ≤ strongRow ps dlo i.val d s := by
  rw [← g2_nbr_card_eq_deg i,strongRow_eq,strongRowLogic,point_card]
  apply card_le_card
  intro j hj
  obtain ⟨hn,he⟩ := (mem_filter.mp hj).2
  have heS := (mem_filter.mp he).1
  have hB : ({i,j} : Block) ∈ L \ (marked bs ∪ P) := by
    refine mem_sdiff.mpr ⟨h.sub heS,?_⟩
    rintro hp'
    rcases mem_union.mp hp' with hp' | hp'
    · have h3 := (mem_filter.mp (p.large hp')).2
      have h2 := (mem_filter.mp he).2
      omega
    · exact h.low _ (p.low hp') heS
  have ha := (p.todo i j hn.symm).mpr ⟨_,hB,by simp,by simp⟩
  simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,bne_iff_ne,ne_eq]
  refine ⟨⟨Fin.val_injective.ne hn,ha⟩,?_⟩
  by_cases hH : j ∈ High
  · exact Or.inl ((high_mem j).mp hH)
  · have huu := hlo j hH
    have htot := h.pair14 i j hn.symm heS
    right
    refine ⟨by omega,?_⟩
    by_cases hs : s = true
    · by_cases he : d = 8
      · exact Or.inr (by have := hsm hs he j hH hn.symm heS; omega)
      · exact Or.inl (Or.inr he)
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hs ▸ rfl))

private lemma early_actual {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights}
    (p : Partial L bs P ps w) (hq : quads L ⊆ marked bs) :
    earlyPossible q P.card ps w = true := by
  have hlo (j : Point) (hj : j ∉ High) := low_row_bound h p hq hj
  rcases h.dense with ⟨hq',hSL⟩ | hsmall
  · have hP0 : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact h.low a (p.low ha) (hSL.symm ▸ (mem_filter.mp (mem_filter.mp (p.low ha)).1).1)
    have hp0 : P.card = 0 := by simp [hP0]
    simp only [earlyPossible,hq',hp0,beq_self_eq_true,Bool.true_and,Bool.or_eq_true]
    left
    unfold densePossible
    refine (Bool.and_eq_true _ _).mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
    · intro i hi
      have hii := List.mem_range.mp hi
      let v : Point := ⟨i,hii.trans (by decide)⟩
      have hv : v ∉ High := fun he => (not_lt_of_ge ((high_mem v).mp he)) hii
      have hl : deg L v ≤ 7 := by
        by_contra! he
        exact hv ((h.high _).mpr (hSL.symm ▸ he))
      have hW := remaining_weight_bound h p hq hP0 v
      have hF := h.frameDeg v
      exact decide_eq_true (show 4 ≤ digitAt w v.val + rowDeg ps v.val/2 from by omega)
    · intro i hi
      have hic : 8 ≤ i ∧ i < 12 := by simp [highPts] at hi; omega
      let v : Point := ⟨i,hic.2⟩
      have hv := (high_mem v).mpr hic.1
      have hB := strong_row_ge h p hv (weak_upper h p v) false
        (fun j => min 7 (lowCeiling ps w j))
        (fun j hj => le_min (by
          by_contra! he
          exact hj ((h.high j).mpr he)) (hlo j hj))
        (fun hfalse => False.elim (Bool.noConfusion hfalse))
      have hh := h.lower v
      have hd := (h.high v).mp hv
      exact decide_eq_true (show 5 ≤ strongRow ps (fun j => min 7 (lowCeiling ps w j)) v.val
        (11-digitAt w v.val) false from by omega)
  · simp only [earlyPossible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    right
    refine ⟨?_,List.all_eq_true.mpr ?_⟩
    · have hb := card_le_card p.low
      rcases h.qCase with h3|h4
      · simpa [h3] using hb.trans h.low3
      · simpa [h4] using hb.trans (h.low4 h4)
    · intro i hi
      have hic : 8 ≤ i ∧ i < 12 := by simp [highPts] at hi; omega
      let v : Point := ⟨i,hic.2⟩
      have hv := (high_mem v).mpr hic.1
      have hd := (h.high v).mp hv
      have hu := h.degree v
      have le : deg S v ∈ ([8,9,10] : List Nat) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      apply List.any_eq_true.mpr
      refine ⟨deg S v,le, ?_⟩
      have hB := strong_row_ge h p hv (le_refl _) true (lowCeiling ps w) hlo
        (fun _ h8 j hj hn he => hsmall v j hv hj hn he h8)
      change deg (E2 S) v ≤ strongRow ps (lowCeiling ps w) i (deg S v) true at hB
      have hl := h.lower v
      have hvc := weak_upper h p v
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨hvc,by omega⟩

private def todoT (L : Space) (bs : List Nat) : Space := triangles L \ marked bs

private lemma todo_after {L : Space} {bs : List Nat} {b : Block} :
    todoT L (encode12 b :: bs) = (todoT L bs).erase b := by
  ext a
  simp [todoT,marked_cons,coded,decode12_encode12,and_left_comm,and_assoc,ne_comm]

private lemma no_large_left {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights} (p : Partial L bs P ps w)
    (hq : quads L ⊆ marked bs) (ht : (todoT L bs).card = 0) :
    marked bs = L3 L := by
  apply Subset.antisymm p.large
  intro b hb
  have hbL := (mem_filter.mp hb).1
  have := (h.size b hbL).2
  have hb3 := (mem_filter.mp hb).2
  by_cases hb4 : b.card = 4
  · exact hq (mem_filter.mpr ⟨hbL,hb4⟩)
  · by_contra hn
    have hmem : b ∈ todoT L bs := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hbL,by omega⟩,hn⟩
    rw [card_eq_zero.mp ht] at hmem
    exact notMem_empty _ hmem

private lemma lowPair_unvisited {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights} (p : Partial L bs P ps w)
    {b : Block} (hb : b ∈ lowPairs L) (hn : b ∉ P) :
    ∃ i j : Point, i.val < j.val ∧ j.val < 8 ∧ b = {i,j} ∧ Active ps i j := by
  have hb2 : b.card = 2 := (mem_filter.mp (mem_filter.mp hb).1).2
  obtain ⟨i,j,hij,hb'⟩ := card_eq_two.mp hb2
  have hi : i.val < 8 := by
    by_contra! hge
    exact disjoint_left.mp (mem_filter.mp hb).2 (hb'.symm ▸ mem_insert_self _ _)
      ((high_mem _).mpr hge)
  have hj : j.val < 8 := by
    by_contra! hge
    exact disjoint_left.mp (mem_filter.mp hb).2 (hb'.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      ((high_mem _).mpr hge)
  have hbout : b ∈ L \ (marked bs ∪ P) := by
    refine mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, ?_⟩
    simp only [mem_union,not_or]
    refine ⟨fun hh => ?_,hn⟩
    have hd := (mem_filter.mp (p.large hh)).2
    omega
  have hact := (p.todo i j hij).mpr
    ⟨b,hbout,hb'.symm ▸ mem_insert_self _ _,hb'.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hl | hl
  · exact ⟨i,j,hl,hj,hb',hact⟩
  · refine ⟨j,i,hl,hi,hb'.trans (pair_comm _ _),?_⟩
    simpa only [Active,eid_comm] using hact

private lemma deg_insert {P : Space} {b : Block} (hb : b ∉ P) (i : Point) :
    deg (insert b P) i = deg P i + (if i ∈ b then 1 else 0) := by
  unfold deg inc
  rw [filter_insert]
  by_cases hi : i ∈ b
  · simp only [if_pos hi,card_insert_of_notMem (fun hn => hb (mem_filter.mp hn).1)] <;> omega
  · simp [hi]

private lemma phase_low {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights} (p : Partial L bs P ps w)
    {b : Block} (hb : b ∈ lowPairs L) (hn : b ∉ P) :
    Partial L bs (insert b P) (dropPairs ps (cut (encode12 b))) (addWeight w (encode12 b) 1) := by
  have hp : insert b P ⊆ lowPairs L := insert_subset hb p.low
  have hW (i : Point) : digitAt w i.val + (if (encode12 b).testBit i.val then 1 else 0) =
      massAt (marked bs) i + deg (insert b P) i := by
    rw [p.wgt i,deg_insert hn]
    by_cases hi : i ∈ b
    · rw [(testBit_encode12 b i).mpr hi,if_pos rfl,if_pos hi]
      omega
    · rw [show (encode12 b).testBit i.val = false from Bool.eq_false_iff.mpr
        (fun he => hi ((testBit_encode12 b i).mp he)),if_neg Bool.noConfusion,if_neg hi]
      omega
  refine ⟨p.bounded,p.large,hp,?_,?_⟩
  · rw [union_insert]
    exact pending_step h.linear p.todo (mem_filter.mp (mem_filter.mp hb).1).1
  · intro i
    rw [digitAt_addWeight w _ _ (by decide) (fun j hj => by
      rw [show digitAt w j + (if (encode12 b).testBit j then 1 else 0) = _ from hW ⟨j,hj⟩]
      exact (digit_budget h (p.large.trans (filter_subset _ _)) hp ⟨j,hj⟩).trans_lt (by decide)) i.isLt]
    exact hW i

private lemma tall_mem {b : Block} (hb : b.card = 3) (hi : (b \ High).card ≤ 1) :
    encode12 b ∈ tallTriples := by
  simp only [tallTriples,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have hbl := encode12_lt b
  refine ⟨hbl,?_,?_⟩
  · rw [pop_eq hbl,count12_encode12,hb]
  · have he : b \ High = b ∩ coded 255 := by
      ext x
      simp only [mem_sdiff,mem_inter]
      have hx : x ∉ High ↔ x ∈ coded 255 := by decide +revert
      rw [hx]
    rw [← show encode12 (coded 255) = 255 from encode12_decode12 (by decide),
      ← encode12_inter,pop_eq (encode12_lt _),count12_encode12,← he]
    exact hi

private lemma tall_of_noLow {L S : Space} {q : Nat} (_h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights} (p : Partial L bs P ps w)
    (hN : ∀ i j : Point, i.val < j.val → j.val < 8 → ¬ Active ps i j) :
    ∀ b ∈ todoT L bs, encode12 b ∈ tallTriples := by
  intro b hb
  have h3 : b.card = 3 := (mem_filter.mp (mem_sdiff.mp hb).1).2
  apply tall_mem h3
  by_contra! hb2
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hb2
  have hi' : i.val < 8 := by simpa [high_mem,Nat.not_le] using (mem_sdiff.mp hi).2
  have hj' : j.val < 8 := by simpa [high_mem,Nat.not_le] using (mem_sdiff.mp hj).2
  have hn : b ∉ P := fun hp => by
    have h2 := (mem_filter.mp (mem_filter.mp (p.low hp)).1).2
    omega
  have hb' : b ∈ L \ (marked bs ∪ P) :=
    mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hb).1).1,
      fun hh => (mem_union.mp hh).elim (mem_sdiff.mp hb).2 hn⟩
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt|hlt
  · exact hN i j hlt hj' ((p.todo i j hij).mpr
      ⟨b,hb',(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩)
  · exact hN j i hlt hi' ((p.todo j i hij.symm).mpr
      ⟨b,hb',(mem_sdiff.mp hj).1,(mem_sdiff.mp hi).1⟩)

private def checked {L S : Space} (F : Nat → Weights → List Nat → Bool) : Prop :=
  ∀ bs P ps w, Partial L bs P ps w → marked bs = L3 L → F ps w bs = true → Colorable S

private lemma finishT_sound {L S : Space} {q : Nat} (h : Setup L S q)
    {F : Nat → Weights → List Nat → Bool} (hf : checked (L := L) (S := S) F)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights} (p : Partial L bs P ps w)
    (hq : quads L ⊆ marked bs) (hP : P = lowPairs L)
    {pool : List (Nat × Nat)}
    (hpool : ∀ b ∈ todoT L bs, (encode12 b,cut (encode12 b)) ∈ pool)
    (hr : finishT q P.card F (todoT L bs).card pool ps w bs = true) :
    Colorable S := by
  generalize hn : (todoT L bs).card = n at hr
  induction n generalizing bs ps w pool with
  | zero =>
    have hB := no_large_left h p hq hn
    have he := possible_actual h p hB hP
    exact hf bs P ps w p hB (by simpa only [finishT_zero, he,Bool.not_true,Bool.false_or] using hr)
  | succ n ih =>
    have hne : (todoT L bs).Nonempty := card_pos.mp (by omega)
    obtain ⟨b,hb,hm⟩ := exists_max_image (todoT L bs) encode12 hne
    have hbT := (mem_sdiff.mp hb).1
    have hbL := (mem_filter.mp hbT).1
    have hb3 : b.card = 3 := (mem_filter.mp hbT).2
    have hbP : b ∉ P := fun hp => by
      have h2 := (mem_filter.mp (mem_filter.mp (p.low hp)).1).2
      omega
    have hb' : b ∈ L \ (marked bs ∪ P) :=
      mem_sdiff.mpr ⟨hbL,fun hh => (mem_union.mp hh).elim (mem_sdiff.mp hb).2 hbP⟩
    have pn := phase_large p h hb' (by omega)
    have hkw : kindWeight b = 1 := by simp [kindWeight,hb3]
    rw [hkw] at pn
    have hw := high_ok h (pn.large.trans (filter_subset _ _)) pn.low _ pn.wgt
    have hfit := cut_fits p.todo hb'
    have he := early_actual h p hq
    simp only [finishT_succ,he,Bool.not_true,Bool.false_or] at hr
    have hrr := List.all_eq_true.mp hr (encode12 b,cut (encode12 b))
      (List.mem_filter.mpr ⟨hpool _ hb,by simp [hfit,hw]⟩)
    have hT : (todoT L (encode12 b :: bs)).card = n := by
      rw [todo_after,card_erase_of_mem hb,hn]
      omega
    exact ih pn (hq.trans (by rw [marked_cons,coded,decode12_encode12]; exact subset_insert _ _))
      (fun a ha => by
        rw [todo_after] at ha
        have ha0 := mem_of_mem_erase ha
        have haT := (mem_sdiff.mp ha0).1
        have haL := (mem_filter.mp haT).1
        have ha3 := (mem_filter.mp haT).2
        have haP : a ∉ P := fun hp => by
          have h2 := (mem_filter.mp (mem_filter.mp (p.low hp)).1).2
          omega
        have ha' : a ∈ L \ (marked bs ∪ P) :=
          mem_sdiff.mpr ⟨haL,fun hh => (mem_union.mp hh).elim (mem_sdiff.mp ha0).2 haP⟩
        have pa := phase_large p h ha' (by omega)
        have hka : kindWeight a = 1 := by simp [kindWeight,ha3]
        rw [hka] at pa
        have hwa := high_ok h (pa.large.trans (filter_subset _ _)) pa.low _ pa.wgt
        have hfa := cut_fits p.todo ha'
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpool a ha0,by simp [hfa,hwa]⟩,?_⟩
        exact decide_eq_true (lt_of_le_of_ne (hm a ha0)
          (encode12_injective.ne (mem_erase.mp ha).1))) hT hrr

private lemma low_capacity {L S : Space} {q : Nat} (h : Setup L S q)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights} (p : Partial L bs P ps w)
    (hq : quads L ⊆ marked bs) {ls : List (Nat × Nat)} (hn : ls.Nodup)
    (hls : ∀ pair ∈ ls, pair.1 < pair.2 ∧ pair.2 < 8) :
    ls.countP (fun (i,j) => ps.testBit (eid i j)) + P.card ≤ 3+3*(todoT L bs).card ∧
    ls.countP (fun (i,j) => ps.testBit (eid i j)) + P.card ≤
      (todoT L bs).card+3+2*lowTriangleCount ps := by
  let us := ls.filter fun (i,j) => ps.testBit (eid i j)
  let pack (b : Nat × Nat) : Block := {Fin.ofNat 12 b.1,Fin.ofNat 12 b.2}
  let cloud : Space := (todoT L bs).biUnion (fun b => (b \ High).powersetCard 2) ∪ (lowPairs L \ P)
  have hle : us.toFinset.card ≤ cloud.card := by
    apply card_le_card_of_injOn pack
    · rintro ⟨a,b⟩ hab
      obtain ⟨hi,hj⟩ := hls (a,b) (List.mem_filter.mp (List.mem_toFinset.mp hab)).1
      let i : Point := ⟨a,by omega⟩
      let j : Point := ⟨b,by omega⟩
      have hij : i ≠ j := fun he => hi.ne (congrArg Fin.val he)
      have hpack : pack (a,b) = {i,j} := by
        have ha : Fin.ofNat 12 a = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        have hb : Fin.ofNat 12 b = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        simp only [pack,ha,hb]
      have ha := (List.mem_filter.mp (List.mem_toFinset.mp hab)).2
      obtain ⟨u,hu,hui,huj⟩ := (p.todo i j hij).mp ha
      have huL := (mem_sdiff.mp hu).1
      have huN := (mem_sdiff.mp hu).2
      have hs := h.size u huL
      have hu4 : u.card ≠ 4 := fun he => huN (mem_union_left _ (hq (mem_filter.mpr ⟨huL,he⟩)))
      have Hsub : ({i,j} : Block) ⊆ u := insert_subset hui (singleton_subset_iff.mpr huj)
      have alo : i ∉ High := by rw [high_mem]; change ¬ 8 ≤ a; omega
      have blo : j ∉ High := by rw [high_mem]; change ¬ 8 ≤ b; omega
      have hLoSub : ({i,j} : Block) ⊆ u \ High :=
        insert_subset (mem_sdiff.mpr ⟨hui,alo⟩) (singleton_subset_iff.mpr
          (mem_sdiff.mpr ⟨huj,blo⟩))
      by_cases h3 : u.card = 3
      · exact mem_union_left _ (mem_biUnion.mpr ⟨u,
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨huL,h3⟩,fun hU => huN (mem_union_left _ hU)⟩,
          mem_powersetCard.mpr ⟨hpack.symm ▸ hLoSub,by rw [hpack,card_pair hij]⟩⟩)
      · have hu2 : u.card = 2 := by omega
        have he : pack (a,b) = u := by
          rw [hpack]
          exact eq_of_subset_of_card_le Hsub (by rw [card_pair hij,hu2])
        rw [he]
        apply mem_union_right
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨huL,hu2⟩,?_⟩,
          fun hp => huN (mem_union_right _ hp)⟩
        rw [← he,hpack,disjoint_left]
        intro x hx hH
        have hge := (high_mem x).mp hH
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · change 8 ≤ a at hge
          omega
        · change 8 ≤ b at hge
          omega
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      have ha := hls (a,b) (List.mem_filter.mp (List.mem_toFinset.mp (mem_coe.mp hab))).1
      have hb := hls (c,d) (List.mem_filter.mp (List.mem_toFinset.mp (mem_coe.mp hcd))).1
      have hv (v : Nat) (hv : v < 12) : (Fin.ofNat 12 v).val = v := Nat.mod_eq_of_lt hv
      have hx : Fin.ofNat 12 a ∈ pack (c,d) := he ▸ (by unfold pack; simp)
      have hy : Fin.ofNat 12 b ∈ pack (c,d) := he ▸ (by unfold pack; simp)
      simp only [pack,mem_insert,mem_singleton] at hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      all_goals
        have hs := congrArg Fin.val hx
        have ht := congrArg Fin.val hy
        rw [hv _ (by omega),hv _ (by omega)] at hs ht
        first | omega | exact Prod.ext hs ht
  have ht : ((todoT L bs).biUnion (fun b => (b \ High).powersetCard 2)).card ≤ (todoT L bs).card * 3 :=
    card_biUnion_le_card_mul _ _ _ (fun b hb => by
      rw [card_powersetCard]
      have hf := (card_le_card (sdiff_subset : b \ High ⊆ b))
      have h3 : b.card = 3 := (mem_filter.mp (mem_sdiff.mp hb).1).2
      exact (Nat.choose_le_choose 2 (hf.trans_eq h3)).trans (by decide))
  let T := todoT L bs
  let T0 := T.filter (fun b => Disjoint b High)
  have htri : T0.card ≤ lowTriangleCount ps := by
    let F := (lowTrianglePool.filter fun p => fits ps p.2).toFinset
    have him : T0.image (fun b => (encode12 b,cut (encode12 b))) ⊆ F := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨hbT,hdis⟩ := mem_filter.mp hb
      have hbL := (mem_filter.mp (mem_sdiff.mp hbT).1).1
      have hb3 : b.card = 3 := (mem_filter.mp (mem_sdiff.mp hbT).1).2
      have hbP : b ∉ P := fun he => by
        have h2 := (mem_filter.mp (mem_filter.mp (p.low he)).1).2
        omega
      have hbA : b ∉ marked bs := (mem_sdiff.mp hbT).2
      have hfit := cut_fits p.todo (b := b) (mem_sdiff.mpr
        ⟨hbL,fun hh => (mem_union.mp hh).elim hbA hbP⟩)
      have hb8 : encode12 b < 256 := by
        change encode12 b < 2^8
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨i,hi,rfl⟩ := (testBit_encode12_nat _ _).mp he
        exact disjoint_left.mp hdis hi ((high_mem _).mpr hj)
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      rw [lowTrianglePool_eq]
      refine ⟨List.mem_map.mpr ⟨encode12 b,?_,rfl⟩,hfit⟩
      simp only [List.mem_filter,List.mem_range,beq_iff_eq]
      exact ⟨hb8,by rw [pop_eq (encode12_lt b),count12_encode12,hb3]⟩
    have hcard := card_le_card him
    rw [card_image_of_injective _ (fun a b he => encode12_injective (congrArg Prod.fst he))] at hcard
    exact hcard.trans (by
      rw [lowTriangleCount,List.countP_eq_length_filter]
      exact List.toFinset_card_le _)
  have hcap2 : (T.biUnion (fun b => (b \ High).powersetCard 2)).card ≤ T.card + 2*T0.card := by
    apply card_biUnion_le.trans
    have ht (b : Block) (hb : b ∈ T) :
        ((b \ High).powersetCard 2).card ≤ 1+2*(if b ∈ T0 then 1 else 0) := by
      obtain ⟨hbL,hb3⟩ := mem_filter.mp (mem_sdiff.mp hb).1
      have hf := card_le_card (sdiff_subset : b \ High ⊆ b)
      have hc : b.card = 3 := hb3
      rw [card_powersetCard]
      by_cases hz : b ∈ T0
      · simp only [if_pos hz]
        exact (Nat.choose_le_choose 2 (hf.trans_eq hc)).trans (by decide)
      · simp only [if_neg hz]
        have hf' : (b \ High).card < b.card := by
          apply card_lt_card (ssubset_of_subset_of_ne sdiff_subset _)
          intro he
          apply hz
          apply mem_filter.mpr
          refine ⟨hb,disjoint_left.mpr ?_⟩
          intro i hi hHi
          exact (mem_sdiff.mp (he.symm ▸ hi)).2 hHi
        have h2 : (b \ High).card ≤ 2 := by omega
        exact (Nat.choose_le_choose 2 h2).trans (by decide)
    have le := sum_le_sum ht
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,sum_boole,Nat.cast_id] at le
    have hf : T.filter (fun b => b ∈ T0) = T0 := by
      ext b
      exact ⟨fun hb => (mem_filter.mp hb).2,
        fun hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,hb⟩⟩
    rw [hf] at le
    exact le
  have hPl : (lowPairs L \ P).card = (lowPairs L).card - P.card := card_sdiff_of_subset p.low
  have hc := card_union_le ((todoT L bs).biUnion (fun b => (b \ High).powersetCard 2)) (lowPairs L \ P)
  have hPl' := card_le_card p.low
  have hthree := h.low3
  rw [List.toFinset_card_of_nodup (hn.filter _)] at hle
  simp only [List.countP_eq_length_filter]
  change us.length + P.card ≤ 3+3*T.card ∧
    us.length + P.card ≤ T.card+3+2*lowTriangleCount ps
  change us.length ≤ cloud.card at hle
  change cloud.card ≤ (T.biUnion (fun b => (b \ High).powersetCard 2)).card + (lowPairs L \ P).card at hc
  change (T.biUnion (fun b => (b \ High).powersetCard 2)).card ≤ T.card*3 at ht
  exact ⟨by omega,by omega⟩

private lemma lowCount_eq (ps : Nat) :
    lowCount ps = lowEdges.countP (fun (i,j) => ps.testBit (eid i j)) := by
  let f (a : Nat × Nat) := eid a.1 a.2
  have hl : lowEdges.map f = List.range 28 := by
    change lowEdges.map (fun p : Nat × Nat => eid p.1 p.2) = List.range 28
    decide
  have hb : (ps &&& (2^28-1)).bitIndices.toFinset =
      ((List.range 28).filter ps.testBit).toFinset := by
    ext i
    simp only [List.mem_toFinset,Nat.mem_bitIndices,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq,
      List.mem_filter,List.mem_range]
    exact and_comm
  rw [lowCount_eq_slow]
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup,hb,
    List.toFinset_card_of_nodup (List.nodup_range.filter _),← hl,
    List.filter_map,List.length_map,List.countP_eq_length_filter] <;> rfl

private lemma finishL_sound {L S : Space} {q : Nat} (h : Setup L S q)
    {F : Nat → Weights → List Nat → Bool} (hf : ∀ {A B}, Setup A B q → checked (L := A) (S := B) F)
    {bs : List Nat} {P : Space} {ps : Nat} {w : Weights} (p : Partial L bs P ps w)
    (hq : quads L ⊆ marked bs) (ls : List (Nat × Nat))
    (hn : ls.Nodup)
    (hls : ∀ pair ∈ ls, pair.1 < pair.2 ∧ pair.2 < 8)
    (allLow : ∀ i j : Point, i.val < j.val → j.val < 8 → Active ps i j → (i.val,j.val) ∈ ls)
    (hr : finishL q F ls (todoT L bs).card P.card (skippedMask P) ps w bs = true) :
    Colorable S := by
  induction ls generalizing L S bs P ps w with
  | nil =>
    have hN (i j : Point) (hi : i.val < j.val) (hj : j.val < 8) (ha : Active ps i j) : False :=
      List.not_mem_nil (allLow i j hi hj ha)
    have hP : P = lowPairs L := by
      apply Subset.antisymm p.low
      intro b hb
      by_contra hn
      obtain ⟨i,j,hi,hj,_,ha⟩ := lowPair_unvisited h p hb hn
      exact hN i j hi hj ha
    have htall := tall_of_noLow h p hN
    simp only [finishL_nil, tallPool_eq] at hr
    apply finishT_sound h (hf h) p hq hP (pool := tallTriples.map fun b => (b,cut b))
    · intro b hb
      exact List.mem_map.mpr ⟨_,htall b hb,rfl⟩
    · exact hr
  | cons a ls ih =>
    rcases a with ⟨iv,jv⟩
    obtain ⟨hij,hj⟩ := hls (iv,jv) (by simp)
    change iv < jv at hij
    change jv < 8 at hj
    let i : Point := ⟨iv,by omega⟩
    let j : Point := ⟨jv,by omega⟩
    have hne : i ≠ j := fun he => hij.ne (congrArg Fin.val he)
    have hiH : i ∉ High := by rw [high_mem]; change ¬ 8 ≤ iv; omega
    have hjH : j ∉ High := by rw [high_mem]; change ¬ 8 ≤ jv; omega
    have hls' : ∀ pair ∈ ls, pair.1 < pair.2 ∧ pair.2 < 8 :=
      fun z hz => hls z (List.mem_cons_of_mem _ hz)
    have hEarly := early_actual h p hq
    have hcap : ¬ 3 + 3*(todoT L bs).card < lowCount ps + P.card := by
      rw [lowCount_eq]
      exact not_lt_of_ge (low_capacity h p hq (ls := lowEdges) (by decide)
        (fun ⟨i,j⟩ hm => low_edge_mem.mp hm)).1
    have hcap2 : ¬ (todoT L bs).card + 3 + 2*lowTriangleCount ps < lowCount ps + P.card := by
      rw [lowCount_eq]
      exact not_lt_of_ge (low_capacity h p hq (ls := lowEdges) (by decide)
        (fun ⟨i,j⟩ hm => low_edge_mem.mp hm)).2
    have hnd := (List.nodup_cons.mp hn).2
    by_cases ha : Active ps i j
    · change ps.testBit (eid iv jv) = true at ha
      obtain ⟨b,hb,bi,bj⟩ := (p.todo i j hne).mp ha
      have hbL := (mem_sdiff.mp hb).1
      have hbN := (mem_sdiff.mp hb).2
      have hbNQ : b.card ≠ 4 := fun he =>
        hbN (mem_union_left _ (hq (mem_filter.mpr ⟨hbL,he⟩)))
      have siz := h.size b hbL
      simp only [finishL_cons,hEarly,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,if_neg hcap, decide_eq_false hcap2,ha,Bool.not_true,Bool.false_eq_true,if_false,Bool.and_eq_true] at hr
      have nextLow {c : Block} (hci : i ∈ c) (hcj : j ∈ c) (x y : Point) (hxy : x.val < y.val) (hy : y.val < 8)
          (hm : Active (dropPairs ps (cut (encode12 c))) x y) : (x.val,y.val) ∈ ls := by
        obtain ⟨hs,ht⟩ := (drop_bit _ _ _).mp hm
        rcases List.mem_cons.mp (allLow x y hxy hy hs) with he|he
        · have hh := (cut_bit (b := encode12 c) hne).mpr (by simpa only [coded,decode12_encode12] using And.intro hci hcj)
          have hx : x = i := Fin.ext (congrArg Prod.fst he)
          have hy' : y = j := Fin.ext (congrArg Prod.snd he)
          rw [hx,hy',hh] at ht
          contradiction
        · exact he
      by_cases hb2 : b.card = 2
      · have eq : ({i,j} : Block) = b :=
          eq_of_subset_of_card_le (insert_subset bi (singleton_subset_iff.mpr bj)) (by rw [card_pair hne,hb2])
        have hp : b ∈ lowPairs L := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hbL,hb2⟩,?_⟩
          rw [← eq,disjoint_left]
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl
          · exact hiH
          · exact hjH
        have hbP : b ∉ P := fun hP => hbN (mem_union_right _ hP)
        have pn := phase_low h p hp hbP
        have hpc := card_le_card pn.low
        rw [card_insert_of_notMem hbP] at hpc
        have hP3 : P.card ≠ 3 := by have := h.low3; omega
        have hc : cut (encode12 b) = edgeMask iv jv := by rw [← eq,cut_pair hne]
        rw [← hc,← mask_pair hne,eq] at hr
        have hn := (Bool.or_eq_true_iff.mp hr.1).resolve_left (fun hh => hP3 (beq_iff_eq.mp hh))
        exact ih h pn hq hnd hls' (nextLow bi bj)
          (by rwa [card_insert_of_notMem hbP,skippedMask_insert])
      · have hb3 : b.card = 3 := by omega
        have hbT : b ∈ todoT L bs := mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨hbL,hb3⟩,fun h' => hbN (mem_union_left _ h')⟩
        have hnon : (todoT L bs).card ≠ 0 := Nat.ne_of_gt (card_pos.mpr ⟨_,hbT⟩)
        have hrest := (Bool.or_eq_true_iff.mp hr.2).resolve_left (fun he => hnon (beq_iff_eq.mp he))
        have hrem : (b \ ({i,j} : Block)).card = 1 := by
          rw [card_sdiff_of_subset (insert_subset bi (singleton_subset_iff.mpr bj)),hb3,card_pair hne]
        obtain ⟨k,hk⟩ := card_eq_one.mp hrem
        have hk' : k ∈ b \ ({i,j} : Block) := by rw [hk]; simp
        have hki : k ≠ i := fun he => (mem_sdiff.mp hk').2 (by simp [he])
        have hkj : k ≠ j := fun he => (mem_sdiff.mp hk').2 (by simp [he])
        obtain ⟨k',e,hek,he,hei,hej,hm,hmP,hcanon⟩ := canonical_pivot bs P hki hkj
        let L' := morph e L
        let S' := morph e S
        let c := b.map e.toEmbedding
        have h' : Setup L' S' q := setup_morph h he
        have p' : Partial L' bs P ps w := by
          apply transport_partial h h' p
          · change marked bs ⊆ L3 (morph e L)
            rw [morph_large,← hm]
            exact morph_sub e p.large
          · change P ⊆ lowPairs (morph e L)
            rw [morph_lowPairs he,← hmP]
            exact morph_sub e p.low
        have hq' : quads L' ⊆ marked bs := by
          change quads (morph e L) ⊆ marked bs
          rw [morph_quads,← hm]
          exact morph_sub e hq
        have hcard : (todoT L' bs).card = (todoT L bs).card := by
          rw [← morph_card e (todoT L bs)]
          unfold todoT
          change (triangles (morph e L) \ marked bs).card =
            (morph e (triangles L \ marked bs)).card
          rw [morph_sdiff,← morph_triangles,hm]
        have hcL : c ∈ L' := (morph_map_mem e _ _).mpr hbL
        have hcN : c ∉ marked bs ∪ P := by
          intro hc
          rcases mem_union.mp hc with hc | hc
          · rw [← hm] at hc
            exact hbN (mem_union_left _ ((morph_map_mem e _ _).mp hc))
          · rw [← hmP] at hc
            exact hbN (mem_union_right _ ((morph_map_mem e _ _).mp hc))
        have hc : c ∈ L' \ (marked bs ∪ P) := mem_sdiff.mpr ⟨hcL,hcN⟩
        have hc3 : c.card = 3 := by simp [c,hb3]
        have hci : i ∈ c := mem_map.mpr ⟨i,bi,hei⟩
        have hcj : j ∈ c := mem_map.mpr ⟨j,bj,hej⟩
        have hck : k' ∈ c := mem_map.mpr ⟨k,(mem_sdiff.mp hk').1,hek⟩
        have hki' : k' ≠ i := fun he => hki (e.injective (hek.trans (he.trans hei.symm)))
        have hkj' : k' ≠ j := fun he => hkj (e.injective (hek.trans (he.trans hej.symm)))
        have eq : coded (mask3 iv jv k'.val) = c := by
          rw [mask3_code (i := i) (j := j) (k := k')]
          exact eq_of_subset_of_card_le (insert_subset hci (insert_subset hcj
            (singleton_subset_iff.mpr hck))) (by
            rw [hc3,card_insert_of_notMem (by simp [hne,hki'.symm]),card_pair hkj'.symm])
        have hmask : mask3 iv jv k'.val = encode12 c := by
          rw [← eq,coded,encode12_decode12]
          rw [mask3,show (4096 : Nat) = 2^12 by decide]
          apply Nat.or_lt_two_pow
          · apply Nat.or_lt_two_pow <;> rw [Nat.shiftLeft_eq,one_mul] <;>
              apply Nat.pow_lt_pow_right (by decide) <;> omega
          · rw [Nat.shiftLeft_eq,one_mul]
            exact Nat.pow_lt_pow_right (by decide) k'.isLt
        have hcut : cut3 iv jv k'.val = cut (encode12 c) := by
          rw [← hmask]
          exact cut3_eq hne hki'.symm hkj'.symm
        have hfit := cut_fits p'.todo hc
        have hkbr : k'.val ∈ branchLow ps iv jv := by
          simp only [branchLow,List.mem_filter,pts,List.mem_range,Bool.and_eq_true,
            bne_iff_ne,ne_eq,k'.isLt,true_and,hcut,hfit,and_true]
          exact ⟨Fin.val_injective.ne hki',Fin.val_injective.ne hkj'⟩
        have pn := phase_large p' h' hc (by omega)
        have hkw : kindWeight c = 1 := by simp [kindWeight,hc3]
        rw [hkw] at pn
        have hw := high_ok h' (pn.large.trans (filter_subset _ _)) pn.low _ pn.wgt
        have hgoal := List.all_eq_true.mp hrest k'.val hkbr
        have hcanon' : canonicalNext bs (skippedMask P) iv jv k'.val = true := hcanon
        simp only [hcanon',hmask,hcut,hw,Bool.not_true,Bool.false_or] at hgoal
        have hcT : c ∈ todoT L' bs := mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨hcL,hc3⟩,fun hh => hcN (mem_union_left _ hh)⟩
        apply morph_getColor e
        apply ih h' pn (hq'.trans (by
          rw [marked_cons,coded,decode12_encode12]
          exact subset_insert _ _)) hnd hls' (nextLow hci hcj)
        rw [todo_after,card_erase_of_mem hcT,hcard]
        exact hgoal
    · have hfalse : ps.testBit (eid iv jv) = false := Bool.eq_false_iff.mpr ha
      simp only [finishL_cons,hEarly,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,if_neg hcap, decide_eq_false hcap2,hfalse,Bool.not_false,if_true] at hr
      apply ih h p hq hnd hls' ?_ hr
      intro x y hxy hy hx
      rcases List.mem_cons.mp (allLow x y hxy hy hx) with he|he
      · have hx' : x = i := Fin.ext (congrArg Prod.fst he)
        have hy' : y = j := Fin.ext (congrArg Prod.snd he)
        exact (ha (hx' ▸ hy' ▸ hx)).elim
      · exact he

private lemma emptyPartial {L S : Space} {q : Nat} (h : Setup L S q) :
    Partial L [] ∅ allMask (0) :=
  ⟨by simp,by simp [marked],empty_subset _,by simpa [marked] using initialPending h.cover,
    fun i => by simp [marked,massAt,deg,inc,digitAt]⟩

private lemma quads_mem_root {L S : Space} {q : Nat} (h : Setup L S q)
    {cs : List Nat} (hc : Maximal cs) (hn : cs.Nodup)
    (hm : ∀ b, b ∈ cs ↔ ∃ a ∈ quads L, encode12 a = b)
    (hlen : cs.length = q) :
    ∃ ps w, (cs,ps,w) ∈ roots q ∧ Partial L cs ∅ ps w ∧ quads L = marked cs := by
  have hb (b : Nat) (hb : b ∈ cs) : b < 4096 := by
    obtain ⟨a,ha,rfl⟩ := (hm b).mp hb
    exact encode12_lt a
  have hsize (b : Nat) (hb' : b ∈ cs) : count12 b = 4 := by
    obtain ⟨a,ha,rfl⟩ := (hm b).mp hb'
    rw [count12_encode12]
    exact (mem_filter.mp ha).2
  have hord : cs.Pairwise (fun a b => b < a) := by
    have ho := ordered_digits hb hc
    rw [List.pairwise_iff_getElem] at ho ⊢
    intro i j hi hj hij
    have hh := ho i j hi hj hij
    have hh1 := hsize _ (List.getElem_mem (l := cs) hi)
    have hh2 := hsize _ (List.getElem_mem (l := cs) hj)
    have hne : cs[j] ≠ cs[i] := by
      intro h
      have hf := List.nodup_iff_injective_get.mp hn
      have heq : j = i := congrArg Fin.val (hf h)
      omega
    simp only [digit,hh1,hh2,Nat.add_le_add_iff_left] at hh
    exact lt_of_le_of_ne hh hne
  have hh (p t : List Nat) (hs : cs = p ++ t) (ps : Nat) (w : Weights)
      (hp : Partial L p ∅ ps w) :
      ∃ ps' w', (cs,ps',w') ∈ roots.go t.length p ps w ∧ Partial L cs ∅ ps' w' := by
    induction t generalizing p ps w with
    | nil => exact ⟨ps,w,by simp [roots.go,hs],by simpa [hs] using hp⟩
    | cons b t ih =>
      have hmb : b ∈ cs := by rw [hs]; exact List.mem_append_right _ (by simp)
      obtain ⟨B,hB,rfl⟩ := (hm b).mp hmb
      have hbL := (mem_filter.mp hB).1
      have hb4 : B.card = 4 := (mem_filter.mp hB).2
      have hbN : encode12 B ∉ p := by
        intro ht'
        have h' : (p ++ encode12 B :: t).Nodup := hs ▸ hn
        exact (List.nodup_append.mp h').2.2 _ ht' _ (by simp) rfl
      have hbD : B ∈ L \ (marked p ∪ ∅) := by
        refine mem_sdiff.mpr ⟨hbL,?_⟩
        simp only [union_empty,marked,List.mem_toFinset,List.mem_map]
        rintro ⟨a,ha,he⟩
        have hb' := hb a (hs.symm ▸ List.mem_append_left _ ha)
        have hra : encode12 B = a := by rw [← he,coded,encode12_decode12 hb']
        exact hbN (hra.symm ▸ ha)
      have hs' : cs = (p ++ [encode12 B]) ++ t := by simpa [List.append_assoc] using hs
      have hmax : Maximal (p ++ [encode12 B]) := maximal_prefix _ _ (hs' ▸ hc)
      have hbnd : ∀ a ∈ p ++ [encode12 B], a < 4096 := fun a ha => hb a
        (hs'.symm ▸ List.mem_append_left _ ha)
      have hbP := phase_large hp h hbD (by omega)
      have hbW : kindWeight B = 2 := by simp [kindWeight,hb4]
      rw [hbW] at hbP
      have hbP' : Partial L (p ++ [encode12 B]) ∅ (dropPairs ps (cut (encode12 B)))
          (addWeight w (encode12 B) 2) := by
        have ht : marked (encode12 B :: p) = marked (p ++ [encode12 B]) :=
          (marked_cons _ _).trans (marked_append _ _).symm
        refine ⟨hbnd,?_,hbP.low,?_,?_⟩
        · rw [← ht]; exact hbP.large
        · rw [← ht]; exact hbP.todo
        · intro i
          rw [← ht]; exact hbP.wgt i
      clear hbP
      have hw := high_ok h (hbP'.large.trans (filter_subset _ _)) hbP'.low _ hbP'.wgt
      have hord' : p.Pairwise (fun a b => b < a) ∧ ∀ a ∈ p, ∀ b ∈ encode12 B :: t, b < a :=
        ⟨(List.pairwise_append.mp (hs ▸ hord)).1,(List.pairwise_append.mp (hs ▸ hord)).2.2⟩
      have hg : (match p.getLast? with | none => true | some a => decide (encode12 B < a)) = true := by
        split
        · rfl
        · rename_i a he
          exact decide_eq_true (hord'.2 a (List.mem_of_getLast? he) _ (by simp))
      have ht' : encode12 B ∈ quadStep w ps p := by
        simp only [quadStep,quadCandidates_eq,List.mem_filter,List.mem_reverse,List.mem_range,
          Bool.and_eq_true,beq_iff_eq]
        exact ⟨⟨encode12_lt _,(pop_eq (encode12_lt _)).trans (hsize _ hmb)⟩,
          ⟨⟨⟨⟨hg,badRows_zero hmax hbnd⟩,cut_fits hp.todo hbD⟩,hw⟩,
            by simp [smaller_false hmax]⟩⟩
      obtain ⟨ps',w',hr,hp'⟩ := ih _ hs' _ _ hbP'
      exact ⟨ps',w',List.mem_flatMap.mpr ⟨_,ht',hr⟩,hp'⟩
  obtain ⟨ps,w,hr,hp⟩ := hh [] cs (by simp) allMask _ (emptyPartial h)
  rw [hlen] at hr
  refine ⟨ps,w,hr,hp,?_⟩
  ext a
  constructor
  · intro ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨encode12 a,(hm _).mpr ⟨a,ha,rfl⟩,decode12_encode12 _⟩)
  · intro ha
    obtain ⟨b,hb,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨B,hB,rfl⟩ := (hm b).mp hb
    rw [coded,decode12_encode12] at he
    exact he ▸ hB

private lemma morph_comp (e f : Point ≃ Point) (L : Space) :
    morph f (morph e L) = morph (e.trans f) L := by
  ext b
  simp only [morph_mem,map_map]
  rfl

private lemma normalize {L S : Space} (ho : Obstruction L S) :
    ∃ e : Point ≃ Point, (highPoints S).map e.toEmbedding = High ∧
      ∃ cs : List Nat, Maximal cs ∧ cs.Nodup ∧ cs.length = (quads L).card ∧
        ∀ b, b ∈ cs ↔ ∃ a ∈ quads (morph e L), encode12 a = b := by
  obtain ⟨e₀,he₀⟩ := renameHigh (highPoints S) (Obstruction.four ho)
  let Q := quads (morph e₀ L)
  let xs := (Q.image encode12).sort (· ≤ ·)
  have hx (a : Nat) : a ∈ xs ↔ ∃ b ∈ Q, encode12 b = a := by simp [xs]
  have hb : ∀ a ∈ xs, a < 4096 := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := (hx a).mp ha
    exact encode12_lt b
  obtain ⟨cs,p,hp,e,rfl,he,hm⟩ := exists_maximal_list xs hb
  have hmark : High.map e.toEmbedding = High := by
    have hf := congrArg decode12 he
    rwa [decode_move] at hf
  refine ⟨e₀.trans e,?_,p.map (move e),hm,?_,?_,?_⟩
  · change (highPoints S).map (e₀.toEmbedding.trans e.toEmbedding) = High
    rw [← map_map,he₀]
    exact hmark
  · apply List.Nodup.map_on
    · intro a ha b hb' he'
      have f (c : Nat) (hc : c ∈ p) : move e.symm (move e c) = c := by
        rw [move_comp,Equiv.self_trans_symm,move]
        simpa using encode12_decode12 (hb _ (hp.mem_iff.mp hc))
      exact (f _ ha).symm.trans ((congrArg (move e.symm) he').trans (f _ hb'))
    · exact hp.nodup_iff.mpr (Finset.sort_nodup _ _)
  · rw [List.length_map,hp.length_eq,Finset.length_sort,card_image_of_injective _ encode12_injective]
    rw [show Q = morph e₀ (quads L) from morph_cardFilter e₀ L (· = 4),morph,card_map]
  · intro b
    have hQ : quads (morph (e₀.trans e) L) = morph e Q := by
      rw [← morph_comp]
      exact morph_cardFilter e _ (· = 4)
    rw [List.mem_map,hQ]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨B,hB,rfl⟩ := (hx a).mp (hp.mem_iff.mp ha)
      exact ⟨B.map e.toEmbedding,(morph_map_mem e Q B).mpr hB,
        by simp [move,decode12_encode12]⟩
    · rintro ⟨B,hB,rfl⟩
      obtain ⟨A,hA,rfl⟩ := mem_map.mp hB
      exact ⟨encode12 A,hp.mem_iff.mpr ((hx _).mpr ⟨A,hA,rfl⟩),
        by simp [move,decode12_encode12,morph]⟩

private def colorPairs : List Nat → Nat → List (Nat × Point)
  | [], _ => []
  | b::bs, n => (b, (Fin.ofNat 12 (n &&& 15))) :: colorPairs bs (n >>> 4)

private def paintMask (a : Nat × Point) : Nat := a.1 <<< (12 * a.2.val)

private def paintSafe (acc : Nat) : List (Nat × Point) → Bool
  | [] => true
  | a::as => (acc &&& paintMask a == 0) && paintSafe (acc ||| paintMask a) as

private lemma mask_conflict {a b : Nat × Point}
    (hone : paintMask a &&& paintMask b = 0) (hc : a.2 = b.2) :
    ¬ (coded a.1 ∩ coded b.1).Nonempty := by
  rintro ⟨x,hx⟩
  have hA := (getBit x.isLt _).mpr (mem_inter.mp hx).1
  have hB := (getBit x.isLt _).mpr (mem_inter.mp hx).2
  have hh := congrArg (fun n : Nat => n.testBit (12*a.2.val+x.val)) hone
  simp only [Nat.testBit_and,Nat.zero_testBit,paintMask,← hc,Nat.testBit_shiftLeft,
    Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left,hA,hB,Bool.and_self] at hh
  contradiction

private theorem painted {xs : List (Nat × Point)} {acc : Nat} (h : paintSafe acc xs = true) :
    (∀ a ∈ xs, acc &&& paintMask a = 0) ∧
      xs.Pairwise (fun a b => a.2 = b.2 → ¬ (coded a.1 ∩ coded b.1).Nonempty) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [paintSafe,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨ha,hp⟩ := ih h.2
    have hb (b : Nat × Point) (hb : b ∈ as) :
        acc &&& paintMask b = 0 ∧ paintMask a &&& paintMask b = 0 := by
      have hh := ha b hb
      rw [Nat.and_comm _ (paintMask b),Nat.and_or_distrib_left,Nat.or_eq_zero_iff] at hh
      simpa [Nat.and_comm] using hh
    refine ⟨?_,List.pairwise_cons.mpr ⟨fun b hb' => mask_conflict (hb b hb').2,hp⟩⟩
    intro b hmb
    rcases List.mem_cons.mp hmb with rfl|he
    · exact h.1
    · exact (hb b he).1

private lemma colorPairs_map (bs : List Nat) (cert : Nat) :
    (colorPairs bs cert).map Prod.fst = bs := by
  induction bs generalizing cert <;> simp [colorPairs, *]

set_option maxHeartbeats 2500000 in
private lemma paint_to (bs : List Nat) (cert : Nat) {S : Space}
    (hS : ∀ a ∈ S, encode12 a ∈ bs) (hc : paintSafe 0 (colorPairs bs cert) = true) :
    Colorable S := by
  classical
  let xs := colorPairs bs cert
  have hp := (painted hc).2
  have hcol (a : Block) (ha : a ∈ S) : ∃ i : Point, (encode12 a,i) ∈ xs := by
    have hm := hS a ha
    rw [← colorPairs_map bs cert,List.mem_map] at hm
    obtain ⟨⟨b,i⟩,hb,hba⟩ := hm
    exact ⟨i,hba ▸ hb⟩
  let c : Block → Point := fun a => if ha : a ∈ S then (hcol a ha).choose else 0
  refine ⟨c,?_⟩
  intro a ha b hb hab hmeet hsame
  have hca := (hcol a ha).choose_spec
  have hcb := (hcol b hb).choose_spec
  have hh : (hcol a ha).choose = (hcol b hb).choose := by simpa [c,ha,hb] using hsame
  have hex : (encode12 a,(hcol a ha).choose) ≠ (encode12 b,(hcol b hb).choose) :=
    fun he => hab (encode12_injective (congrArg Prod.fst he))
  have hnmt : ¬ (coded (encode12 a) ∩ coded (encode12 b)).Nonempty := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hca
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hcb
    have h' : i ≠ j := fun he => hex (hi.symm.trans ((congrArg xs.get he).trans hj))
    have hp' := List.pairwise_iff_get.mp hp
    rcases lt_or_gt_of_ne h' with hlt | hlt
    · have ht := hp' i j hlt
      change (xs.get i).2 = (xs.get j).2 →
        ¬ (coded (xs.get i).1 ∩ coded (xs.get j).1).Nonempty at ht
      rw [hi,hj] at ht
      exact ht hh
    · have ht := hp' j i hlt
      rw [inter_comm]
      change (xs.get j).2 = (xs.get i).2 →
        ¬ (coded (xs.get j).1 ∩ coded (xs.get i).1).Nonempty at ht
      rw [hi,hj] at ht
      exact ht hh.symm
  exact hnmt (by simpa only [coded,decode12_encode12] using hmeet)

private def codeKey (ls : List Nat) : Nat :=
  (sortBy (fun a b => decide (a ≤ b)) ls).foldl (fun a b => (a <<< 12) ||| b) 0

private inductive PaintTable where
  | empty
  | node (key cert : Nat) (left right : PaintTable)

private def PaintTable.lookup (n : Nat) : PaintTable → Option Nat
  | .empty => none
  | .node key cert left right =>
    if n < key then left.lookup n
    else if key < n then right.lookup n
    else some cert

private def loadPaint (table : PaintTable) (ps : Nat) (_ : Weights)
    (bs : List Nat) : Bool :=
  match table.lookup (codeKey bs) with
  | none => false
  | some p => paintSafe 0 (colorPairs (sortBy (fun a b => decide (a ≤ b)) (bs ++ finishPairs ps)) p)

private lemma loadPaint_sound {L S : Space} {q : Nat} (h : Setup L S q)
    (table : PaintTable) : checked (L := L) (S := S) (loadPaint table) := by
  intro bs P ps w p hB hp
  unfold loadPaint at hp
  split at hp
  · contradiction
  · apply paint_to _ _ ?_ hp
    intro b hb
    apply (sortBy_perm _ _).mem_iff.mpr
    have hbL := h.sub hb
    by_cases h3 : 3 ≤ b.card
    · apply List.mem_append_left
      have hmb : b ∈ marked bs := hB.symm ▸ mem_filter.mpr ⟨hbL,h3⟩
      obtain ⟨n,hn,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hmb)
      have hn' := p.bounded n hn
      have he' : n = encode12 b := by rw [← he,coded,encode12_decode12 hn']
      exact he' ▸ hn
    · apply List.mem_append_right
      have hb2 : b.card = 2 := by have := (h.size b hbL).1; omega
      have hnb : b ∉ P := fun hbp => h.low b (p.low hbp) hb
      have hb' : b ∈ L \ (marked bs ∪ P) := mem_sdiff.mpr
        ⟨hbL,fun hbD => (mem_union.mp hbD).elim
          (fun hh => h3 (mem_filter.mp (p.large hh)).2) hnb⟩
      have huv : ¬ Disjoint b High := fun hd =>
        h.low b (mem_filter.mpr ⟨mem_filter.mpr ⟨hbL,hb2⟩,hd⟩) hb
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hb2
      have hh : 8 ≤ i.val ∨ 8 ≤ j.val := by
        by_contra! hn
        apply huv
        rw [disjoint_left]
        intro x hx hv
        have hp := (high_mem x).mp hv
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      have hj := (p.todo i j hij).mpr ⟨_,hb',by simp,by simp⟩
      unfold finishPairs
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hi|hi
      · refine List.mem_map.mpr ⟨(i.val,j.val),List.mem_filter.mpr
          ⟨edge_mem.mpr ⟨hi,j.isLt⟩,?_⟩,(mask_pair hij).symm⟩
        exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega),hj⟩
      · refine List.mem_map.mpr ⟨(j.val,i.val),List.mem_filter.mpr
          ⟨edge_mem.mpr ⟨hi,i.isLt⟩,?_⟩,?_⟩
        · exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega),by simpa [Active,eid_comm] using hj⟩
        · rw [pair_comm,mask_pair hij.symm]

private def replay (pre : List Nat) : Nat × Weights :=
  pre.foldl (fun (ps,w) b => (dropPairs ps (cut b),addWeight w b 2))
    (allMask,0)

private def rootState (pre : List Nat) : List Nat × Nat × Weights := (pre,replay pre)

private lemma rootState_exact {q : Nat} {r : List Nat × Nat × Weights}
    (h : r ∈ roots q) : r = rootState r.1 := by
  have hRec (n : Nat) (pre : List Nat) (ps : Nat) (w : Weights)
      (hp : replay pre = (ps,w)) (hr : r ∈ roots.go n pre ps w) : r = rootState r.1 := by
    induction n generalizing pre ps w with
    | zero =>
      have hh : r = (pre,ps,w) := by simpa [roots.go] using hr
      subst r
      simp [rootState,hp]
    | succ n ih =>
      obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hr
      apply ih _ _ _ ?_ hb
      unfold replay at hp ⊢
      rw [List.foldl_append,hp]
      rfl
  exact hRec q [] allMask _ rfl h

private lemma run_of_checked {L S : Space} {q : Nat} (h : Setup L S q)
    (hcases : ∀ bs ∈ (roots q).map Prod.fst, ∃ table, run q (loadPaint table) (rootState bs) = true)
    {cs : List Nat} (hc : Maximal cs) (hn : cs.Nodup)
    (hm : ∀ b, b ∈ cs ↔ ∃ a ∈ quads L, encode12 a = b)
    (hlen : cs.length = q) : False := by
  obtain ⟨ps,w,hr,hp,hQ⟩ := quads_mem_root h hc hn hm hlen
  have hcase : cs ∈ (roots q).map Prod.fst := List.mem_map.mpr ⟨(cs,ps,w),hr,rfl⟩
  obtain ⟨table,ht⟩ := hcases cs hcase
  have hEq := rootState_exact hr
  rw [← show (cs,ps,w) = rootState cs from hEq] at ht
  have hg : (todoT L cs).card = 14-2*q := by
    unfold todoT
    have hd : Disjoint (triangles L) (marked cs) := by
      rw [← hQ,disjoint_left]
      intro b h3 h4
      have h3 : b.card = 3 := (mem_filter.mp h3).2
      have h4 : b.card = 4 := (mem_filter.mp h4).2
      omega
    rw [sdiff_eq_self_of_disjoint hd,h.tris_count]
  have hPerm := listedOrder_perm cs
  have hls (z : Nat × Nat) : z ∈ rootOrder cs ps ↔
      z ∈ lowEdges ∧ ps.testBit (eid z.1 z.2) = true := by
    simp only [rootOrder,List.mem_filter,hPerm.mem_iff]
  apply h.uncolorable
  apply finishL_sound h (fun h' => loadPaint_sound h' table) hp hQ.le (rootOrder cs ps)
  · exact (hPerm.nodup_iff.mpr (by decide)).filter _
  · intro ⟨i,j⟩ h
    exact low_edge_mem.mp ((hls _).mp h).1
  · intro i j hij hj hA
    exact (hls _).mpr ⟨low_edge_mem.mpr ⟨hij,hj⟩,hA⟩
  · simpa only [run,hg,card_empty,skippedMask_empty] using ht


private structure SearchState where
  edges : List (Nat × Nat)
  rem : Nat
  skipped : Nat
  used : Nat
  pairs : Nat
  weight : Weights
  blocks : List Nat
  deriving DecidableEq

private def SearchState.valid (q : Nat) (final : Nat → Weights → List Nat → Bool)
    (s : SearchState) : Bool :=
  finishL q final s.edges s.rem s.skipped s.used s.pairs s.weight s.blocks

private def SearchState.next (q : Nat) (s : SearchState) : Option (List SearchState) :=
  match s.edges with
  | [] => none
  | (i,j)::es =>
    if !s.pairs.testBit (eid i j) then some [⟨es,s.rem,s.skipped,s.used,s.pairs,s.weight,s.blocks⟩]
    else if lowCount s.pairs + s.skipped > 3+3*s.rem then some []
    else if s.rem ≤ 4 && !earlyPossible q s.skipped s.pairs s.weight then some []
    else if s.rem ≤ 5 && s.rem+3 < lowCount s.pairs+s.skipped &&
      s.rem+3+2*lowTriangleCount s.pairs < lowCount s.pairs+s.skipped then some []
    else some (
      (if s.skipped == 3 then [] else
        [⟨es,s.rem,s.skipped+1,s.used ||| ((1 <<< i) ||| (1 <<< j)),dropPairs s.pairs (edgeMask i j),
          addWeight s.weight ((1 <<< i) ||| (1 <<< j)) 1,s.blocks⟩]) ++
      (if s.rem == 0 then [] else
        ((branchLow s.pairs i j).filter fun k => canonicalNext s.blocks s.used i j k && whighOK
          (addWeight s.weight (mask3 i j k) 1)).map fun k =>
            ⟨es,s.rem-1,s.skipped,s.used,dropPairs s.pairs (cut3 i j k),
              addWeight s.weight (mask3 i j k) 1,mask3 i j k :: s.blocks⟩))

private lemma SearchState.next_valid (q : Nat) (f : Nat → Weights → List Nat → Bool)
    (s : SearchState) : s.valid q f = match s.next q with
    | none => s.valid q f
    | some xs => xs.all (SearchState.valid q f) := by
  rcases s with ⟨es,t,skipped,used,ps,w,bs⟩
  cases es with
  | nil => rfl
  | cons e es =>
    rcases e with ⟨i,j⟩
    simp only [SearchState.next, SearchState.valid, finishL_cons]
    split <;> rename_i hA
    · simp [SearchState.valid]
    split <;> rename_i hB
    · rfl
    split <;> rename_i hC
    · rfl
    split <;> rename_i hD
    · rfl
    simp only [List.all_append]
    congr 1
    · split <;> simp [SearchState.valid, *]
    · split <;> simp [SearchState.valid, List.all_map, List.all_filter, Bool.not_and, Bool.or_assoc, *]

private def SearchState.frontier (q : Nat) : Nat → SearchState → List SearchState
  | 0, s => [s]
  | n+1, s => match s.next q with
    | none => [s]
    | some xs => xs.flatMap (SearchState.frontier q n)

private lemma SearchState.frontier_valid (q : Nat) (f : Nat → Weights → List Nat → Bool)
    (n : Nat) (s : SearchState) :
    (s.frontier q n).all (SearchState.valid q f) = s.valid q f := by
  induction n generalizing s with
  | zero => simp [SearchState.frontier]
  | succ n ih =>
    rw [SearchState.frontier, SearchState.next_valid q f s]
    cases h : s.next q with
    | none => simp
    | some xs => simp [List.all_flatMap,ih]

private def startState (q : Nat) (r : List Nat × Nat × Weights) : SearchState :=
  ⟨rootOrder r.1 r.2.1,14-2*q,0,0,r.2.1,r.2.2,r.1⟩

set_option maxHeartbeats 1000000 in
private lemma run_eq_frontier (q : Nat) (f : Nat → Weights → List Nat → Bool)
    (n : Nat) (r : List Nat × Nat × Weights) :
    run q f r = ((startState q r).frontier q n).all (SearchState.valid q f) := by
  simp only [SearchState.frontier_valid, SearchState.valid, startState, run]

private lemma all_take_drop {α : Type} (f : α → Bool) (xs : List α) (n : Nat) :
    xs.all f = ((xs.take n).all f && (xs.drop n).all f) := by
  rw [← List.all_append,List.take_append_drop]


private def quadChildren (pre : List Nat) : List Nat :=
  quadStep (replay pre).2 (replay pre).1 pre

private def rootNames : Nat → List Nat → List (List Nat)
  | 0, pre => [pre]
  | n+1, pre => (quadChildren pre).flatMap fun b => rootNames n (pre ++ [b])

private lemma replay_step (pre : List Nat) (b : Nat) :
    replay (pre ++ [b]) =
      (dropPairs (replay pre).1 (cut b),addWeight (replay pre).2 b 2) := by
  unfold replay
  rw [List.foldl_append]
  rfl

private lemma rootNames_correct (q : Nat) (pre : List Nat) :
    (roots.go q pre (replay pre).1 (replay pre).2).map Prod.fst = rootNames q pre := by
  induction q generalizing pre with
  | zero => rfl
  | succ q ih =>
    simp only [roots.go, rootNames, List.map_flatMap,quadChildren]
    apply List.flatMap_congr
    intro b _
    simpa only [replay_step] using ih (pre ++ [b])

private lemma roots_names (q : Nat) : (roots q).map Prod.fst = rootNames q [] :=
  rootNames_correct q []


private def roots3 : List (List Nat) := [[3840, 240, 142], [3840, 240, 15], [3712, 480, 156], [3712, 480, 92], [3712, 480, 30], [3712, 368, 204], [3712, 368, 142], [3712, 368, 78], [3712, 368, 15], [3712, 240, 142], [3712, 240, 78], [3712, 240, 15], [3712, 120, 71], [3264, 928, 156], [3264, 928, 120], [3264, 928, 92], [3264, 928, 30], [3264, 816, 172], [3264, 816, 142], [3264, 816, 15], [3264, 688, 396], [3264, 688, 360], [3264, 688, 332], [3264, 688, 300], [3264, 688, 270], [3264, 688, 142], [3264, 688, 108], [3264, 688, 78], [3264, 688, 46], [3264, 688, 15], [3264, 568, 294], [3264, 568, 263], [3264, 568, 166], [3264, 568, 135], [3264, 568, 39], [3264, 184, 135], [3264, 184, 102], [3264, 184, 71], [3264, 184, 39], [2272, 1176, 646], [2272, 1176, 596], [2272, 1176, 582], [2272, 1176, 519], [2272, 1176, 135], [2272, 1176, 86], [2272, 1176, 71], [2272, 1052, 147], [2272, 156, 83]]

private def table3_0 : PaintTable :=
  .empty

private def table3_1 : PaintTable :=
  .empty

private def table3_2 : PaintTable :=
  .empty

private def table3_3 : PaintTable :=
  .empty

private def table3_4 : PaintTable :=
  .empty

private def table3_5 : PaintTable :=
  .empty

private def table3_6 : PaintTable :=
  .empty

private def table3_7 : PaintTable :=
  .empty

private def table3_8 : PaintTable :=
  .empty

private def table3_9 : PaintTable :=
  .empty

private def table3_10 : PaintTable :=
  .empty

private def table3_11 : PaintTable :=
  .empty

private def table3_12 : PaintTable :=
  .empty

private def table3_13 : PaintTable :=
  .node 50526570717285881516721594229797293248 219486246248901437783538940045294302351682
  (.node 49197667319263443771695091451284204736 193396131225055722517251911042192679063874
    (.node 49195071170679471631902017244398427328 198492801565759746947884130815341596201282
      (.node 49195071170679471631901999652208188608 220409150612680540312577285508722096034114
        (.node 49195071170679471631901999583492910272 219829187360764601325661658003244489855298
          (.node 49195071170679471631901999583488715968 198502106040487494263215991345538481213762
            (.node 49195071170679471631901999576810917056 225954238831757938586388980249054827204930
              .empty
              .empty)
            .empty)
          (.node 49195071170679471631901999645513616576 225954238831757938586317216864810550120770
            .empty
            .empty))
        (.node 49195071170679471631902017175678954688 220169851971125429456506530108098414334274
          (.node 49195071170679471631902017175674760384 193388654317579142223304707311092901302594
            (.node 49195071170679471631901999652212382912 213805508001142941792475962437580323246402
              .empty
              .empty)
            .empty)
          (.node 49195071170679471631902017244394233024 226103530561558861336045847305074880237890
            .empty
            .empty)))
      (.node 49197667319263443771695073859102354624 219824176794529505600031647923208075825474
        (.node 49197667319263443771695073852286176448 219486246553137581767552141389110629847362
          (.node 49195071170679471631902044596662770880 219250025874413217105278357653240100901186
            (.node 49195071170679471631902044596645997760 193627428614330899541130530524131524563266
              .empty
              .empty)
            .empty)
          (.node 49197667319263443771695073859098160320 198499613737994236977271229597676561715522
            .empty
            .empty))
        (.node 49197667319263443771695073927817632960 220405412158941524810042739551682753155394
          (.node 49197667319263443771695073920988875968 219486246553137581767478499161458393436482
            .empty
            .empty)
          (.node 49197667319263443771695073927821827264 213811738757354614484971743039806281830722
            .empty
            .empty))))
    (.node 50523974568701909376928520023024733376 225954238527521794602449421132890736120130
      (.node 49197667319263443771695119421893811392 204320137038444685823332979321385524613442
        (.node 49197667319263443771695091520007871680 198499032321971419640466380463411578491202
          (.node 49197667319263443771695091520003677376 226104776712804039268103865847786509652290
            (.node 49197667319263443771695091451288399040 220171098122399331465986710788786428793154
              .empty
              .empty)
            .empty)
          (.node 49197667319263443771695119421877038272 224255820965997463221570856234274035814722
            .empty
            .empty))
        (.node 50523974568701909376928519960999832768 220390535011498116736428803575294668788034
          (.node 50523974568701909376928519954322033856 225954238527521794602377657748646459035970
            .empty
            .empty)
          (.node 50523974568701909376928519961004027072 213805508001142939525740029549527367373122
            .empty
            .empty)))
      (.node 50523974568701909376928537621905349824 193388656142996006551955045466337463980354
        (.node 50523974568701909376928537553185877184 226103530865795005390820903664263516868930
          (.node 50523974568701909376928520029723499712 219829187360764602459029588559211437183298
            (.node 50523974568701909376928520029719305408 198502106344723638317991022371999346544962
              .empty
              .empty)
            .empty)
          (.node 50523974568701909376928537553190071488 198492801565759744681148219037891760968002
            .empty
            .empty))
        (.node 50523974568701909376928564974157114560 219250025874413217105277952329293770215746
          (.node 50523974568701909376928537621909544128 220169851971125436256714265440379468992834
            .empty
            .empty)
          (.node 50523974568701909376928564974173887680 193627428614330899541130125200185193877826
            .empty
            .empty)))))
  (.node 54514579619315738430901738313122606272 193396364878414320316723849066353167388994
    (.node 50526570717285881516721611897518988480 220171098122399338266194446121067483451714
      (.node 50526570717285881516721594305332944064 219824176794529506733399578479175023153474
        (.node 50526570717285881516721594298499992768 219486246248901437783612582272946538762562
          (.node 50526570717285881516721594236613471424 213811738757354612218235810151753325957442
            (.node 50526570717285881516721594236609277120 220384304255267004516632562980017300263234
              .empty
              .empty)
            .empty)
          (.node 50526570717285881516721594305328749760 198499614042230381032046260624137427046722
            .empty
            .empty))
        (.node 50526570717285881516721611828799515840 198499032321971417373730468685961743257922
          (.node 50526570717285881516721611828795321536 226104777017040183322878922206975146283330
            .empty
            .empty)
          (.node 50526570717285881516721611897514794176 193396133050472586845902249197437241741634
            .empty
            .empty)))
      (.node 54514579619315738430901720720940756160 219824098910075467008831470785730413023554
        (.node 54514579619315738430901720714057485504 219486869628760587812980473491151322829122
          (.node 50526570717285881516721639799404928192 224255820965997463221570923788260393308482
            (.node 50526570717285881516721639799388155072 204320137038444685823333046875371882107202
              .empty
              .empty)
            .empty)
          (.node 54514579619315738430901720720936561856 198499224315729828731317199910631518720322
            .empty
            .empty))
        (.node 54514579619315738430901720789656034496 220405490043394475368004182659185885008194
          (.node 54514579619315738430901720782760185024 219486869628760587812906696155381416284482
            .empty
            .empty)
          (.node 54514579619315738430901720789660228800 213811894526261240956390721487895220408642
            .empty
            .empty))))
    (.node 55843483017338176175928241160271301824 219486869324524443829040914374987231744322
      (.node 54514579619315738430901766558543011008 204319903385086341898390165896498047570242
        (.node 54514579619315738430901738381846273216 198499188090878046111888601503038950297922
          (.node 54514579619315738430901738381842078912 226104698828351233781241857356731384025410
            (.node 54514579619315738430901738313126800576 220170942353494445847751219997603255243074
              .empty
              .empty)
            .empty)
          (.node 54514579619315738430901766558526237888 224255743081543714772670068680268717445442
            .empty
            .empty))
        (.node 55843483017338176175928241098447678656 220384148486361321007350722215185617211714
          (.node 55843483017338176175928241091568602304 219486869324524443828967137039217325199682
            .empty
            .empty)
          (.node 55843483017338176175928241098451872960 213811894526261238689654788599842264535362
            .empty
            .empty)))
      (.node 55843483017338176175928258759353195712 193396366703831184645374187221597730066754
        (.node 55843483017338176175928258690633723072 226104699132587377836016913715920020656450
          (.node 55843483017338176175928241167171345600 219824098910075468142199401341697360351554
            (.node 55843483017338176175928241167167151296 198499224619965972786092230937092384051522
              .empty
              .empty)
            .empty)
          (.node 55843483017338176175928258690637917376 198499188090878043845152689725589115064642
            .empty
            .empty))
        (.node 55843483017338176175928286936037354688 204319903385086341898390233450484405064002
          (.node 55843483017338176175928258759357390016 220170942353494452647958955329884309901634
            .empty
            .empty)
          (.node 55843483017338176175928286936054127808 224255743081543714772670136234255074939202
            .empty
            .empty)))))

private def table3_14 : PaintTable :=
  .empty

private def table3_15 : PaintTable :=
  .empty

private def table3_16 : PaintTable :=
  .empty

private def table3_17 : PaintTable :=
  .node 14628328390934903353649171560451419328 109741516167628965755510710649533032052001
  (.node 9313039238170653007219097046641417408 109741672849243190232440400722581526951201
    (.node 9312714798845152373543107642592996544 100838497506694682573736659246021089703201
      (.node 9312714798845152373543090050411146432 111655761257004022927534701799932403397921
        (.node 9312714798845152373543090050406952128 109741671936534758068115235867079869740321
          .empty
          .empty)
        .empty)
      (.node 9312714798845152373543107642597190848 132072703158171776713617454311059191248161
        .empty
        .empty))
    (.node 9313039238170653007219114638827461824 100838496593986250409411490168414914491681
      (.node 9313039238170653007219097046645611712 111655761257004019527430829911663198876961
        .empty
        .empty)
      (.node 9313039238170653007219114638831656128 132072703158171773313513586644934770046241
        .empty
        .empty)))
  (.node 14628652830260403987325178556685884608 109741517080337397919835875505034689262881
    (.node 14628328390934903353649189152637463744 100838263853336030372609323744949568812321
      (.node 14628328390934903353649171560455613632 111655605488097686598311349999256947930401
        .empty
        .empty)
      (.node 14628328390934903353649189152641658048 132072547389265440384398425964866370286881
        .empty
        .empty))
    (.node 14628652830260403987325196148871929024 100838262940627598208284154667343393600801
      (.node 14628652830260403987325178556690078912 111655605488097683198207478110987743409441
        .empty
        .empty)
      (.node 14628652830260403987325196148876123328 132072547389265436984294558298741949084961
        .empty
        .empty)))

private def table3_18 : PaintTable :=
  .empty

private def table3_19 : PaintTable :=
  .empty

private def table3_20 : PaintTable :=
  .empty

private def table3_21 : PaintTable :=
  .empty

private def table3_22 : PaintTable :=
  .empty

private def table3_23 : PaintTable :=
  .empty

private def table3_24 : PaintTable :=
  .empty

private def table3_25 : PaintTable :=
  .node 27927098482172757236946365539019795648 198056889114995662396088095541563020816722
  (.node 25268642649059241074939527415841508544 204664407156528190190069148956053203071314
    (.node 25267344891679886172660606899629231296 204581849554080781482654283016612763414866
      (.node 25267344891679886172635534798656474304 177464503900219859199778742011129642627410
        (.node 25267344891679886172631031199033363648 177017893960549935081812010723859635646802
          (.node 25267344891679886172631031199029169344 198058094681140086594171439300462751527250
            .empty
            .empty)
          .empty)
        (.node 25267344891679886172635534798660668608 204239075006362821529354080292140942111058
          .empty
          .empty))
      (.node 25268642649059241074935023816214203584 177017893960550805508397809801223148417362
        (.node 25268642649059241074935023816210009280 198056908586108881901691634976929844834642
          (.node 25267344891679886172660606899897601216 192947253248110198292968004784022310105426
            .empty
            .empty)
          .empty)
        (.node 25268642649059241074939527415837314240 177464270246861225132534377274884258804050
          .empty
          .empty)))
    (.node 27925151846103724883494880212875840704 177464499032441681260589170015829062070610
      (.node 27925151846103724883490376613248535744 198058094681139995924735035757270065754450
        (.node 25268642649059241074965725416918174912 192947253248110198292968004784010230509906
          (.node 25268642649059241074965725416649804992 204581849554080781482654283016600683819346
            .empty
            .empty)
          .empty)
        (.node 27925151846103724883490376613252730048 177017893960549808144601018741791708688722
          .empty
          .empty))
      (.node 27925151846103724883519952313848597696 204582083207437964838918352789581213217106
        (.node 27925151846103724883494880212880035008 204239152890815735819543366904438008852818
          .empty
          .empty)
        (.node 27925151846103724883519952314116967616 192946863825846678607490310985446689354066
          .empty
          .empty))))
  (.node 33242063512330757207517563658499607744 204239152890815735819543366904438008852818
    (.node 27927098482172757236977630089647828160 192947253248110198292972328239652757844306
      (.node 27927098482172757236950869138651294912 204664407156528153922294560517177961886034
        (.node 27927098482172757236950869138647100608 177464270246861222714682738045625909391698
          (.node 27927098482172757236946365539023989952 177017893960550732972848430261489434374482
            .empty
            .empty)
          .empty)
        (.node 27927098482172757236977630089379458240 204581849554080781482658606472243211153746
          .empty
          .empty))
      (.node 33242063512330757207513060058872302784 177017893960548647575810946106052284002642
        (.node 33242063512330757207513060058868108480 198058406218951508014387343267496974365010
          .empty
          .empty)
        (.node 33242063512330757207517563658495413440 177464499032441642574962942347695471472978
          .empty
          .empty)))
    (.node 33242712391020434658669559967085833408 177464503900219947451363573879058137887058
      (.node 33242712391020434658665056367458528448 198056421808278412395483417696779173638482
        (.node 33242063512330757207543761659576274112 192946863825846678607438429517743407771986
          (.node 33242063512330757207543761659307904192 204582083207437964838866471321877931635026
            .empty
            .empty)
          .empty)
        (.node 33242712391020434658665056367462722752 177017893960548701977472558548387503550802
          .empty
          .empty))
      (.node 33242712391020434658696320917818191040 204582083207437964838866471321877176660306
        (.node 33242712391020434658669559967090027712 204664173503168649428467639295301778682194
          .empty
          .empty)
        (.node 33242712391020434658696320918086560960 192946863825846678607438429517742652797266
          .empty
          .empty))))

private def table3_26 : PaintTable :=
  .node 29254380476217009844950832101281799360 218896359645568315360494819162099518014290
  (.node 27925152559660261207536472038815345856 217852603623604594918590618402144210125650
    (.node 27925152559660261207520965689008557248 198795472902191679913556290394270607868754
      (.node 27922230704254897653021609811897359552 214107232484745671710565758530120767963474
        (.node 27922230704254897653021328336920652992 217870387528437572503151519971570314576210
          (.node 27922230704254897653021328336916458688 203671214228828753419730901018617602834770
            .empty
            .empty)
          (.node 27922230704254897653021609811893165248 219577005566008433668814559596520363196754
            .empty
            .empty))
        (.node 27922230704254897653034581856289430720 204245799013337584260950035495378953109842
          (.node 27922230704254897653034581856272657600 220928437820602434721080004045418210197842
            .empty
            .empty)
          (.node 27925152559660261207520965689004362944 198801091257367650713631608315536091644754
            .empty
            .empty)))
      (.node 27925152559660261207524906338682449088 217851279587920619038964633473066892264274
        (.node 27925152559660261207520983281194601664 209685171538853988111025418807927907812178
          (.node 27925152559660261207520983281190407360 209678122301057658358059835393247657853778
            .empty
            .empty)
          (.node 27925152559660261207524906338678254784 218896357824967964147685575938811398194002
            .empty
            .empty))
        (.node 27925152559660261207524923930868493504 213490076010330493691133448627719268205394
          (.node 27925152559660261207524923930864299200 218896357820151451031844481006847153931090
            .empty
            .empty)
          (.node 27925152559660261207536472038580522176 218893363835554516442968245175415488119634
            .empty
            .empty))))
    (.node 29251134181486150377998044395510832320 220928437820602434721079598721452501827922
      (.node 29251134181486150377984790876142054592 214107232484745670577197785752907314037074
        (.node 27925152559660261207608529632853273792 213490076011597204432667078013361797202770
          (.node 27925152559660261207608529632618450112 214106813747015684631134270700085996421970
            .empty
            .empty)
          (.node 29251134181486150377984790876137860288 219577006478716865833139737118395972387154
            .empty
            .empty))
        (.node 29251134181486150377985072351118761152 217870387528437580436727185859826369626450
          (.node 29251134181486150377985072351114566848 203671216358481761803156270200331083907410
            .empty
            .empty)
          (.node 29251134181486150377998044395494059200 204245799013337584260949630171413244739922
            .empty
            .empty)))
      (.node 29254380476217009844946609976635395264 209685142332184161119355920101315758523218
        (.node 29254380476217009844946592384449350848 198795472902191681046924237838736157836114
          (.node 29254380476217009844946592384445156544 198801091257367651846999555760001641612114
            .empty
            .empty)
          (.node 29254380476217009844946609976631200960 209678120475640796296145409015424744686418
            .empty
            .empty))
        (.node 29254380476217009844950814509099949248 217851279587920620172332564029033839592274
          (.node 29254380476217009844950814509095754944 218896359650384828476335888761316109976402
            .empty
            .empty)
          .empty))))
  (.node 33242064542799919977938138914831232192 217852915161416107008265624054480987423570
    (.node 33242064542799919977921524257366559936 204233329340001323485831027948081845044050
      (.node 29254380476217009845034719209276411072 214106842953685513889539681184127596626770
        (.node 29254380476217009844962661615238483136 218893393042224345701373250335490876638034
          (.node 29254380476217009844950832101285993664 213490076010330501624709139848722975556434
            .empty
            .empty)
          (.node 29254380476217009844962661615490079936 217852603623604613052477507297615367373650
            .empty
            .empty))
        (.node 33242064542799919977921506665180515520 193706435438587969235847438439702979609426
          (.node 29254380476217009845034719209528007872 213490076011597331369878137549424889693010
            .empty
            .empty)
          (.node 33242064542799919977921506665184709824 209365504944033433990918816294062455456594
            .empty
            .empty)))
      (.node 33242064542799919977925464907040451776 218896046282340047745513777085424832021330
        (.node 33242064542799919977925447314854407360 218896046287156524593578121850692697260882
          (.node 33242064542799919977921524257370754240 193372222623267122024742811713070109492050
            .empty
            .empty)
          (.node 33242064542799919977925447314858601664 217852915161431057509668701443321166496594
            .empty
            .empty))
        (.node 33242064542799919977938138914596408512 218893363835555677011772369042004389331794
          (.node 33242064542799919977925464907044646080 213490387548141135354202118788403802866514
            .empty
            .empty)
          .empty)))
    (.node 34571292459356678057778478215352835264 217852915161431058643036631999288113824594
      (.node 34571292459356678057774256090702236864 209365504944033435124286763738528005423954
        (.node 33242064542799919978010196508869160128 213490387549408716522342083665968352133970
          (.node 33242064542799919978010196508634336448 214106813747017135342169689722545254892370
            .empty
            .empty)
          (.node 34571292459356678057774256090698042560 219551363025771331296240848209739996398418
            .empty
            .empty))
        (.node 34571292459356678057774273682888281280 193372217755488811481502130522155544413010
          (.node 34571292459356678057774273682884086976 204233329035765173764216192145298819318610
            .empty
            .empty)
          (.node 34571292459356678057778478215348640960 218896048112573388922228434673197409043282
            .empty
            .empty)))
      (.node 34571292459356678057791451221582699712 217852915161416125142152512949952144671570
        (.node 34571292459356678057778495807538879680 213490387548141143287777810009407510217554
          (.node 34571292459356678057778495807534685376 218896048107756912074164115240677196104530
            .empty
            .empty)
          (.node 34571292459356678057791451221331102912 218893393042225506270177374202079777850194
            .empty
            .empty))
        (.node 34571292459356678057863508815620627648 213490387549408843459553143202031444624210
          (.node 34571292459356678057863508815369030848 214106842953686964600575100206586855097170
            .empty
            .empty)
          .empty))))

private def init3_26 : SearchState := ⟨[(4, 6), (1, 7), (0, 7), (2, 7), (3, 7), (1, 5), (0, 5), (1, 6), (0, 6), (1, 3), (0, 1), (1, 2), (1, 4), (2, 4), (0, 2), (3, 4), (0, 4), (0, 3)], 8, 0, 0, 29969191625472708575, 37521979482624, [3264, 688, 108]⟩

private def front3_26 := init3_26.frontier 3 4

private def eval3_26 := SearchState.valid 3 (loadPaint table3_26)

private def table3_27 : PaintTable :=
  .empty

private def table3_28 : PaintTable :=
  .empty

private def table3_29 : PaintTable :=
  .empty

private def table3_30 : PaintTable :=
  .empty

private def table3_31 : PaintTable :=
  .empty

private def table3_32 : PaintTable :=
  .node 25279352949926676388867165400061758656 138928279963050882512188461608834886292530
  (.node 17303984975217218930375622495832190144 138899545162217483796229319915562418263090
    (.node 14646177862298379009497684574832975040 131838587725511868955253394669656516809778
      (.node 14646177862298379009493462450182376640 106255865869922574819738514478144319345714
        (.node 14646177862298379009493462450178182336 138899535426660874043427448866886887101490
          .empty
          .empty)
        (.node 14646177862298379009497684574828780736 112129698828680624077035076880218605179954
          .empty
          .empty))
      (.node 14646177862298379009530347774745271488 133802770989059413696835519255368545031218
        (.node 14646177862298379009530347774493674688 110084458005788788491478915545104128365618
          .empty
          .empty)
        .empty))
    (.node 17303984975217218930379844620486982848 131838597461068569377491534153536415945778
      (.node 17303984975217218930379844620482788544 112129723167572150725775362286361029858354
        (.node 17303984975217218930375622495836384448 106255865869922592953625876251576853812274
          .empty
          .empty)
        .empty)
      (.node 17303984975217218930413070770319146176 133802775856837718573233178410981173449778
        (.node 17303984975217218930413070770067549376 110084458005788806625362967172814068732978
          .empty
          .empty)
        .empty)))
  (.node 27938457820147499959599107695622270144 138928289698607492264990400211505079669810
    (.node 25279352949926676388869135724902898880 132178615649683557771025569682421887292466
      (.node 25279352949926676388869135724898704576 106685180957945607452695268032757299958834
        (.node 25279352949926676388867165400065952960 111676623790349301152059242590590086698034
          .empty
          .empty)
        .empty)
      (.node 25279352949926676388906301974552534208 133816556518217991486207859004883752735794
        (.node 25279352949926676388906301974435122368 104983960955764211784238139614445223302194
          .empty
          .empty)
        .empty))
    (.node 27938457820147499959601078020463410368 132178630253018563069664678467636505629746
      (.node 27938457820147499959601078020459216064 106685205296837135234803576881608986481714
        (.node 27938457820147499959599107695626464448 111676623790349319285946671918017283380274
          .empty
          .empty)
        .empty)
      (.node 27938457820147499959638807220032912576 133816566253774601239007500771747258717234
        (.node 27938457820147499959638807219915500736 104983960955764248052010566325503353181234
          .empty
          .empty)
        .empty)))

private def table3_33 : PaintTable :=
  .empty

private def table3_34 : PaintTable :=
  .empty

private def table3_35 : PaintTable :=
  .empty

private def init3_35 : SearchState := ⟨[(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (2, 4), (0, 3), (2, 3), (5, 6), (1, 3), (0, 5), (0, 4), (1, 4), (1, 5), (2, 5)], 8, 0, 0, 29969203720070602232, 37385041748514, [3264, 184, 135]⟩

private def front3_35 := init3_35.frontier 3 5

private def eval3_35 := SearchState.valid 3 (loadPaint table3_35)

private def table3_36 : PaintTable :=
  .empty

private def init3_36 : SearchState := ⟨[(0, 7), (1, 7), (0, 1), (0, 6), (0, 2), (2, 7), (1, 4), (0, 4), (1, 3), (0, 3), (3, 6), (2, 3), (0, 5), (2, 4), (4, 6)], 8, 0, 0, 29969203720084030971, 37384540529184, [3264, 184, 102]⟩

private def front3_36 := init3_36.frontier 3 3

private def eval3_36 := SearchState.valid 3 (loadPaint table3_36)

private def table3_37 : PaintTable :=
  .empty

private def table3_38 : PaintTable :=
  .empty

private def table3_39 : PaintTable :=
  .empty

private def init3_39 : SearchState := ⟨[(0, 7), (0, 4), (2, 4), (1, 4), (4, 6), (4, 5), (1, 6), (1, 3), (1, 5), (0, 1), (0, 6), (2, 6), (3, 6), (3, 5), (2, 3), (2, 5), (0, 2), (0, 3), (0, 5)], 8, 0, 0, 65711168529357602299, 37522480701984, [2272, 1176, 646]⟩

private def front3_39 := init3_39.frontier 3 3

private def eval3_39 := SearchState.valid 3 (loadPaint table3_39)

private def table3_40 : PaintTable :=
  .empty

private def init3_40 : SearchState := ⟨[(4, 5), (2, 7), (3, 6), (0, 4), (1, 4), (0, 6), (1, 6), (0, 7), (1, 7), (0, 1), (0, 2), (0, 3), (0, 5), (2, 5), (3, 5), (1, 3), (2, 3), (1, 2), (1, 5)], 8, 0, 0, 65711171965343366399, 37521977516544, [2272, 1176, 596]⟩

private def front3_40 := init3_40.frontier 3 3

private def eval3_40 := SearchState.valid 3 (loadPaint table3_40)

private def table3_41 : PaintTable :=
  .empty

private def table3_42 : PaintTable :=
  .empty

private def table3_43 : PaintTable :=
  .node 55844456572999316896918689217998588128 829991661147876921868199423514155364144195
  (.node 54515228814879545779128458704224069856 367213886833340882898130666259522170938691
    (.node 54514579777772228909477694270760593632 410767762587092974396573937297569517425731
      (.node 54514579619373932338736947038293428448 389326337162485283430380473279136655226179
        (.node 54514579619373932311066832587855042784 715323319522304618797049035596573889803587
          (.node 54514579619315903936346109250096941280 384225322057475687125796100052562072331587
            (.node 54514579619315903881021639627664050400 542112714868599628533603532574121198118211
              (.node 54514579619315903871798267590809307360 378780804897853044280881094896266247169347
                (.node 54514579619315903871789262590577821920 547563546593877973357914238251522016175427
                  .empty
                  .empty)
                (.node 54514579619315903881012634627432564960 542112714971292619192028235099582291273027
                  .empty
                  .empty))
              (.node 54514579619315903899454875101514746080 455000423745823559103601653938422970082627
                (.node 54514579619315903899452623301701093600 367213886833340882898130666259522170938691
                  .empty
                  .empty)
                .empty))
            (.node 54514579619373932311053323779887958240 313102652766211815054314164228888294602051
              (.node 54514579619373932311053321778919737568 829991588458256202296293422177516004586819
                (.node 54514579619315903936348361049910593760 35776540676930113236837289425999430182211
                  .empty
                  .empty)
                (.node 54514579619373932311053321787509672160 660203661387275461624296232408236236485955
                  .empty
                  .empty))
              (.node 54514579619373932311066831280235186400 51775099216001271151801840419396033459523
                (.node 54514579619373932311066831271645251808 747643484183315518105884046821298470401347
                  .empty
                  .empty)
                .empty)))
          (.node 54514579619373932316823275685833967840 487336212063564403164922992651760537974083
            (.node 54514579619373932311130764584805275872 542119013226119377579814685161267550762307
              (.node 54514579619373932311125379381547600096 827616500544499503056811293374151786509635
                (.node 54514579619373932311066867772227131616 323658076373466085401738097406537026778435
                  .empty
                  .empty)
                (.node 54514579619373932311130729400433187040 19445640247315478898096103499102285739331
                  .empty
                  .empty))
              (.node 54514579619373932316823275677244033248 747311945583458864334372342920639711032643
                (.node 54514579619373932311138925366265059552 19105357980513598996874628937137375950147
                  .empty
                  .empty)
                .empty))
            (.node 54514579619373932316895336923467401440 291333885596348204759466411233075226752323
              (.node 54514579619373932316823314513801562336 323658076373484345017315402706675779515715
                (.node 54514579619373932316823279329429473504 715325714470530783703833212286703680632131
                  .empty
                  .empty)
                (.node 54514579619373932316888581522076567776 827618920134552025980921423668281139541315
                  .empty
                  .empty))
              (.node 54514579619373932316903532889299273952 716337256977825293692527751351680822687043
                (.node 54514579619373932316895372107839490272 19105333641622002080974656920343410652483
                  .empty
                  .empty)
                .empty))))
        (.node 54514579777772228897935496189944891616 400215050981471822819114462406467138901059
          (.node 54514579619373932372228810444670339296 308007413520425909910857294951638465787203
            (.node 54514579619373932338794090111556458720 802435023891483504578622719220997265831235
              (.node 54514579619373932338736947392749291744 306637311869693038442758529241564825269571
                (.node 54514579619373932338736947049151928544 398519864720651069830028040816212370797891
                  .empty
                  .empty)
                (.node 54514579619373932338794086811558316256 24894389854448435278079796574062867658051
                  .empty
                  .empty))
              (.node 54514579619373932338795532670812080352 19105357980513598998345760974976878392643
                (.node 54514579619373932338794125295928547552 574105555597528436719268462215338668340547
                  .empty
                  .empty)
                .empty))
            (.node 54514579619373932606286830545617885408 308345525567546988472679171984402028705091
              (.node 54514579619373932372230219127173728480 802428695779701420759945627467552060880195
                (.node 54514579619373932372228846936662284512 19105333966140628275042501303349168584003
                  .empty
                  .empty)
                (.node 54514579619373932372230254311545817312 748323825310718568145121371603338074797379
                  .empty
                  .empty))
              (.node 54514579777772228897935496181354957024 829991649891139588299747476071196990133315
                (.node 54514579619373932612043277287192316128 477129387061749487356205898717973080716611
                  .empty
                  .empty)
                .empty)))
          (.node 54514579777772228898012059446640986336 378441128185266049196710077625530893489219
            (.node 54514579777772228897940001852603058400 720765184130645089690600446596096662197315
              (.node 54514579777772228897939998681470699744 746962938637902516690425512322078271886403
                (.node 54514579777772228897935498251025877216 627864293461836633097383239050322434348099
                  .empty
                  .empty)
                (.node 54514579777772228897939998690060634336 51775191076301711738299832737366211056707
                  .empty
                  .empty))
              (.node 54514579777772228898007555845063805152 827613853671030323865999174337857687934019
                (.node 54514579777772228897940037036975147232 410767762587106282251998430090349940593731
                  .empty
                  .empty)
                .empty))
            (.node 54514579777772228909477657289142405344 747652206310314664452130878702705138750531
              (.node 54514579777772228898020536818730092768 721785449696661881516887930500268012098627
                (.node 54514579777772228898012094631013075168 24547300472001756843738764560911483032643
                  .empty
                  .empty)
                .empty)
              (.node 54514579777772228909477659086388504800 720770324501967226328140553659357704770627
                (.node 54514579777772228909477657297732339936 313111624401313338001590888801537326339139
                  .empty
                  .empty)
                .empty)))))
      (.node 54515228656423220725242265952665544928 24547300472001756843738764560911483032643
        (.node 54514579777772228962568378478017726688 748327475840211098315693275887019839476803
          (.node 54514579777772228927924402060586428640 311741630399581518796198396798807348106307
            (.node 54514579777772228909549751864798521568 24547300472001756842072063443961307485251
              (.node 54514579777772228909541274492709415136 24887582738808646229646473942977199756355
                (.node 54514579777772228909533954080284182752 827618989177142802628339112367143778276419
                  .empty
                  .empty)
                (.node 54514579777772228909541309677081503968 721781867011842839036036354165746398417987
                  .empty
                  .empty))
              (.node 54514579777772228927924401373391702240 393753834715689849508431959080562524705859
                (.node 54514579777772228927924401362583521504 803109447952528863760744118626385949381699
                  .empty
                  .empty)
                .empty))
            (.node 54514579777772228927983550151163685088 748323893155392055815435868974440232539203
              (.node 54514579777772228927980735401396619488 24547276133110304997092191564475339396163
                (.node 54514579777772228927980697054482106592 395119695822901293383431481388173180818499
                  .empty
                  .empty)
                (.node 54514579777772228927983514966791596256 807873305813686472439074517050407600018499
                  .empty
                  .empty))
              (.node 54514579777772228962568343293645637856 807876888498538065257405223938359010808899
                (.node 54514579777772228962568342192184199392 30338913466372709642117490354560746673219
                  .empty
                  .empty)
                .empty)))
          (.node 54515228656423220725170169728278825184 746962919166789299451557817110146739885123
            (.node 54515228656423220725165667228163082464 829991659626696201452653147232022161282115
              (.node 54514579777772229193159999810365901024 395455158236893554666379598845294648775747
                (.node 54514579777772228962571193227784792288 24547276133110304997371045482434102580291
                  .empty
                  .empty)
                (.node 54514579777772229204697657044151347424 395459052456988846882856618057193704412227
                  .empty
                  .empty))
              (.node 54515228656423220725165669572644800736 627864293461836633097383239050322434348099
                (.node 54515228656423220725165667236753017056 400215021774801993560709051922425287038019
                  .empty
                  .empty)
                .empty))
            (.node 54515228656423220725170208358627616992 410767762587106282251998425868225289933891
              (.node 54515228656423220725170173174255528160 720765184130645035288938563937783800419395
                (.node 54515228656423220725170169736868759776 51775181340745101985498029242685593769027
                  .empty
                  .empty)
                .empty)
              (.node 54515228656423220725242230768293456096 378441128185266031062822783406093272896579
                (.node 54515228656423220725237727166682728672 827613848803252018989598272590517379290179
                  .empty
                  .empty)
                .empty))))
        (.node 54515228656423220750600346604528543968 24547276133110304997092191564475339396163
          (.node 54515228656423220732159759795934513376 24887582738808700631308356601290061534275
            (.node 54515228656423220732097270014642538720 720770324501967244462027847878795325363267
              (.node 54515228656423220732097268492240783584 747652216045871276471668593974815458612291
                (.node 54515228656423220725251833765411498208 721785449696661881516887930500268012098627
                  .empty
                  .empty)
                (.node 54515228656423220732097268500830718176 313111643872426557507194495790898560914499
                  .empty
                  .empty))
              (.node 54515228656423220732153565008571762912 827619003780477717257541817609164704207939
                (.node 54515228656423220732097305199014627552 410767762587092974396573949963943469405251
                  .empty
                  .empty)
                .empty))
            (.node 54515228656423220750544012576523626720 393753834715689940177868430177750627669059
              (.node 54515228656423220732169362793052555488 24547300472001756842072063443961307485251
                (.node 54515228656423220732159794980306602208 721781867011842839036036354165746398417987
                  .empty
                  .empty)
                (.node 54515228656423220750544012565681899744 803109457688085472380177966232351715382339
                  .empty
                  .empty))
              (.node 54515228656423220750600307982769686752 395119700690679598259832383135513489462339
                (.node 54515228656423220750544012988840462560 311741630399581464394536514140494486328387
                  .empty
                  .empty)
                .empty)))
          (.node 54515228656423221020390171132018370784 395455158236893554666379598845295907066947
            (.node 54515228656423220789799640240327043296 807876888498538010855743341280046149030979
              (.node 54515228656423220750602035454388783328 748323893155392055815435868974440232539203
                (.node 54515228656423220750602000270016694496 807873305813686490572961811269845220611139
                  .empty
                  .empty)
                (.node 54515228656423220789799639138832058592 30338898863037795012914785112539820741699
                  .empty
                  .empty))
              (.node 54515228656423220789801364274559371488 24547276133110304997371045482434102580291
                (.node 54515228656423220789799675424699132128 748327475840211098315693275887019839476803
                  .empty
                  .empty)
                .empty))
            (.node 54515228814879545751474102993332283616 378780804897853044280881094896266247169347
              (.node 54515228814879545751465097993100798176 547563546593877973357914238251522016175427
                (.node 54515228656423221027317267972405381344 395459052456988846882856618057192446121027
                  .empty
                  .empty)
                .empty)
              (.node 54515228814879545760697475030187026656 542112714868599628533603532574121198118211
                (.node 54515228814879545760688470029955541216 542112714971292619192028235099582291273027
                  .empty
                  .empty)
                .empty))))))
    (.node 55843483017377027243051893151957592288 19105357980513526461325452059386909308227
      (.node 54515228814898888592242257517927799008 802435009288148535547758131320663478121795
        (.node 54515228814898888564587655585150867680 19105333641622074614870111756186531411267
          (.node 54515228814898888564515561627936458976 747643508522207040221152643780570311046467
            (.node 54515228814898888564502051997805545696 829991593326034506039326368036141461943619
              (.node 54515228814879545816021944652619917536 384225322057475687125796100052562072331587
                (.node 54515228814879545779130710504037722336 455000423745823559103601653938422970082627
                  .empty
                  .empty)
                (.node 54515228814879545816024196452433570016 35776540676930113236837289425999430182211
                  .empty
                  .empty))
              (.node 54515228814898888564502054136179165408 313102681972881644312719573921281774466371
                (.node 54515228814898888564502052006395480288 660203662908456178498067646538135529076035
                  .empty
                  .empty)
                .empty))
            (.node 54515228814898888564574109600433408224 827616485941164585027504720465986306716995
              (.node 54515228814898888564515562806740850912 715323304918969649766184447696240102094147
                (.node 54515228814898888564515561636526393568 51775123554892795533806348364449204680003
                  .empty
                  .empty)
                (.node 54515228814898888564515597991112939744 323658052034574561019733597114084784878915
                  .empty
                  .empty))
              (.node 54515228814898888564578931991176616160 542118998622784408548950097260933763052867
                (.node 54515228814898888564578896806804527328 19445615908423918248317006323525501334851
                  .empty
                  .empty)
                .empty)))
          (.node 54515228814898888572649382523424516320 19105333641622074616523833798093861565763
            (.node 54515228814898888572577324929386588384 323658052034592820635310893969974236296515
              (.node 54515228814898888572577285963980048608 487336221799121008384252972591581750113603
                (.node 54515228814898888572577285955390114016 747311950451237166944037332890550317102403
                  .empty
                  .empty)
                (.node 54515228814898888572577289745014499552 715325714470530711168284035672835988927811
                  .empty
                  .empty))
              (.node 54515228814898888572649347339052427488 291333885596348132223917234355324712924483
                (.node 54515228814898888572642591937628047584 827618895795660501598916914931579580593475
                  .empty
                  .empty)
                .empty))
            (.node 54515228814898888592185677268037736672 398519840381759509180248943640635586393411
              (.node 54515228814898888592185677257179236576 285880311993907297994146881257192033367363
                (.node 54515228814898888572658106117398767840 542112685114304723028027497010348348683587
                  .empty
                  .empty)
                .empty)
              (.node 54515228814898888592242254217929656544 24894370383335211239004366029842227934531
                (.node 54515228814898888592185677749074045152 306637311869693129112194999547104556234051
                  .empty
                  .empty)
                .empty))))
        (.node 55843483017338341644481395479025862880 455000399406932034721597132535347522069827
          (.node 54515228814898888859735560764503693536 390013445752982500116170236246685207508291
            (.node 54515228814898888627982857214808365280 19105363172810457533447911787391004718403
              (.node 54515228814898888592244263027136833760 19105363172810457533173372616974604973379
                (.node 54515228814898888592242292702299887840 574105540994193467688403874315004880631107
                  .empty
                  .empty)
                (.node 54515228814898888627982820860221819104 308007389181534385528852786214936906839363
                  .empty
                  .empty))
              (.node 54515228814898888627984827539645311200 574099227485713782177735429945791120160067
                (.node 54515228814898888627984792355273222368 802428695779701348224396450589801547052355
                  .empty
                  .empty)
                .empty))
            (.node 55843483017338341626039155004943681760 455000428938120325759686945652016906528067
              (.node 55843483017338341616815782968088938720 547563517387208180367283437316978595882307
                (.node 54515228814898888867797287702777342176 477129387061749414820656721840223101662531
                  .empty
                  .empty)
                (.node 55843483017338341616824787968320424160 378780834104522801003737311614059061208387
                  .empty
                  .empty))
              (.node 55843483017338341644479143679212210400 367213862494449449185562645508507349050691
                (.node 55843483017338341626048160005175167200 19448274384667571862397286720648931992899
                  .empty
                  .empty)
                .empty)))
          (.node 55843483017377027242979799134647191776 51775098911765131630498607615046669317443
            (.node 55843483017377027242966289573218978016 638413046836305900092670019106440336127299
              (.node 55843483017338341681374881427421710560 35776511470260211442882718952705714316611
                (.node 55843483017338341681372629627608058080 384225341528588834095850525942048189605187
                  .empty
                  .empty)
                (.node 55843483017377027242966289564629043424 829991586937075481951582643138427479930179
                  .empty
                  .empty))
              (.node 55843483017377027242979799126057257184 747643483574843230208840425832014966437187
                (.node 55843483017377027242966291634299963616 313102652766211815054314164228888294602051
                  .empty
                  .empty)
                .empty))
            (.node 55843483017377027243038347167256905952 827616502065680223330686575170195664418115
              (.node 55843483017377027242979835557919664352 323658052034574561019733588669835483559235
                (.node 55843483017377027242979800373547575520 715323319522304623330520858623667713619267
                  .empty
                  .empty)
                .empty)
              (.node 55843483017377027243043450964240574688 716343585089639875708765762624849542395203
                (.node 55843483017377027243043415779868485856 19445640247315483431567927053961659430211
                  .empty
                  .empty)
                .empty)))))
      (.node 55843483255022829156077938250331801824 720765164659531869051628883718020576334915
        (.node 55843483017377027270706811675363846368 748330129083641698304649895136184079758659
          (.node 55843483017377027249960979991881631968 19105357980513526462979178323418905851203
            (.node 55843483017377027249888922397843704032 323658052034592820635310895025505398961475
              (.node 55843483017377027249888883501173410016 487336210542383682891047711911247854187843
                (.node 55843483017377027249888883492583475424 747311944062278144273003552853729899197763
                  .empty
                  .empty)
                (.node 55843483017377027249888887213471615200 715325733941644005476172731053494617781571
                  .empty
                  .empty))
              (.node 55843483017377027249960944807509543136 291333909935239732541574787635921323832643
                (.node 55843483017377027249954189406118709472 827618921351496604466757560882545919276355
                  .empty
                  .empty)
                .empty))
            (.node 55843483017377027270649915247161297120 306637311869693038442758529241564825269571
              (.node 55843483017377027270649914824002734304 389326338683666003633420257832135823471939
                (.node 55843483017377027249969422179598649568 716337276448938476930356769902166816077123
                  .empty
                  .empty)
                (.node 55843483017377027270649914834844461280 398519864720651068696660083608083566179651
                  .empty
                  .empty))
              (.node 55843483017377027270706776490991757536 802435023891483509112094542775856686708035
                (.node 55843483017377027270706773191010388192 24894391375629155551955078370106698380611
                  .empty
                  .empty)
                .empty)))
          (.node 55843483017377027545108885171234457824 308346693835626141483885098279896855098691
            (.node 55843483017377027305296108417473104096 802428715250814642532285146234342998029635
              (.node 55843483017377027305294418328712480992 308007414433134346608654287584124178806083
                (.node 55843483017377027270708500525224085728 19105333641622074616341252238275366630723
                  .empty
                  .empty)
                (.node 55843483017377027305294454751984953568 19105333641622074616615787186567099987267
                  .empty
                  .empty))
              (.node 55843483017377027538199798331310418144 308345525567547061008228348862152479618371
                (.node 55843483017377027305296143601845192928 748323820442940299536495058294873007338819
                  .empty
                  .empty)
                .empty))
            (.node 55843483255022829156073434648754620640 627864214056203033667725573408118798308419
              (.node 55843483255022829156073432656376334560 400215052502652543092989743674745404019779
                (.node 55843483255022829156073432647786399968 829991650803848020393237147905778619798595
                  .empty
                  .empty)
                .empty)
              (.node 55843483255022829156077935156492077280 51775192597482432012175113477878894842947
                (.node 55843483255022829156077935147902142688 746962940159083236751794302388988083721283
                  .empty
                  .empty)
                .empty))))
        (.node 55843483255022829187214977789942401248 803109447952528863902415113112475305792579
          (.node 55843483255022829168768233725091219680 313111624705549477522894121605886690481219
            (.node 55843483255022829156150031028741818592 24547276133110232461734243157835987833923
              (.node 55843483255022829156145492242792548576 827613852454085746513530993012307759486019
                (.node 55843483255022829156077973434703890656 410767786925997806634002937771520321147971
                  .empty
                  .empty)
                (.node 55843483255022829156149995844369729760 378441103846374521414601701222684796408899
                  .empty
                  .empty))
              (.node 55843483255022829168768233716501285088 747652207223023096403949556051197412004931
                (.node 55843483255022829156158191810201602272 721785430225548716412946206169219639301187
                  .empty
                  .empty)
                .empty))
            (.node 55843483255022829168832132395045001440 24887582738808641696174650388117841794115
              (.node 55843483255022829168768270766838946016 410767786925984498778578446034271060644931
                (.node 55843483255022829168768235582466857184 720770324501967221794668730896146671621187
                  .empty
                  .empty)
                (.node 55843483255022829168824530576345762016 827618987655962082354463830571099916096579
                  .empty
                  .empty))
              (.node 55843483255022829168840328360876873952 24547300472001829377621240321711805584451
                (.node 55843483255022829168832167579417090272 547557295148322340907085276702164422513731
                  .empty
                  .empty)
                .empty)))
          (.node 55843483255022829220705997183655708896 30338912857900416999095554081283802944579
            (.node 55843483255022829187271311828755499232 24547300472001829379096700301176866886723
              (.node 55843483255022829187214978556664781024 311741630399581521062934309895651004011587
                (.node 55843483255022829187214977800750581984 393753834715689849508431959080562524705859
                  .empty
                  .empty)
                (.node 55843483255022829187271273550543685856 395119694301720573109556199592129318638659
                  .empty
                  .empty))
              (.node 55843483255022829187274408053499271392 574099319669278794230054436053594836849731
                (.node 55843483255022829187274372869127182560 807873305813686467905602693495548210598979
                  .empty
                  .empty)
                .empty))
            (.node 55843483255022829220709129694233008352 24547276457628858655797763821340821836867
              (.node 55843483255022829220706033469489236192 748327480707989385058206883414922527528003
                (.node 55843483255022829220705998285117147360 807876869027424844618433661060282924946499
                  .empty
                  .empty)
                .empty)
              (.node 55843483255022829463988233540229699808 395459052456988774347307441179443269227587
                (.node 55843483255022829451297936208094644448 477123073249046966773744109083677808415811
                  .empty
                  .empty)
                .empty)))))))
  (.node 58501939008946859014208019836757420256 367213862494449449185562645508507349050691
    (.node 55844456810664461650879024300567398624 24894370687571355293779422389050997224771
      (.node 55844456572999316961552943705139255520 807876888498538006322271517725186728154179
        (.node 55844456572999316902697687159219996896 410767786925984498778578458172879431291971
          (.node 55844456572999316896990749225220933856 827613847282071298715722990794473548567619
            (.node 55844456572999316896923191726704265440 51775182253453529616351374765452496491587
              (.node 55844456572999316896918691631183005920 660543943754276225458952000841879277032515
                (.node 55844456572999316896918689226588522720 400215021774801993560709051922425287038019
                  .empty
                  .empty)
                (.node 55844456572999316896923191718114330848 746962919471025443435497376226310830969923
                  .empty
                  .empty))
              (.node 55844456572999316896923230417182595296 410767786925997806634002934604926833153091
                (.node 55844456572999316896923195232810506464 720765184130645030755466740646807185937475
                  .empty
                  .empty)
                .empty))
            (.node 55844456572999316902697650521148852448 747652217567051996674708378527814626858051
              (.node 55844456572999316896995288011220523232 24547300472001829379287941438661949674563
                (.node 55844456572999316896995252826848434400 378441128185266026529350959851233852019779
                  .empty
                  .empty)
                (.node 55844456572999316897005137230223710432 547560877833141383387936853036686036194371
                  .empty
                  .empty))
              (.node 55844456572999316902697651974847908064 720770314766410631309122176717970154214467
                (.node 55844456572999316902697650529738787040 313111645393607277781069777059176826033219
                  .empty
                  .empty)
                .empty)))
          (.node 55844456572999316921144394949045831904 311741606060689938879164049515078091822147
            (.node 55844456572999316902769744753257924832 24547276133110232460067550485135113606211
              (.node 55844456572999316902759860349882648800 24887558399917175115935891975873667028035
                (.node 55844456572999316902753946968777132256 827619003172005425747887837224602611766339
                  .empty
                  .empty)
                (.node 55844456572999316902759895534254737632 721781857276286247417121844890503401722947
                  .empty
                  .empty))
              (.node 55844456572999316921144394605448468704 393753834715689944711340253204844451484739
                (.node 55844456572999316921144394594589968608 367556827756782530359337577035657084163139
                  .empty
                  .empty)
                .empty))
            (.node 55844456572999316921202100823964829920 807873296078129877420056140109020049462339
              (.node 55844456572999316921200728633453385952 24547276457628858655518901459132757333059
                (.node 55844456572999316921200689942975056096 395119699473735017507260334143819007153219
                  .empty
                  .empty)
                .empty)
              (.node 55844456572999316961552942603627497696 30338897341857074739039503316496005747779
                (.node 55844456572999316921202136008336918752 748323907758726916042976691558148296692803
                  .empty
                  .empty)
                .empty))))
        (.node 55844456810664461623215702073797585120 542118998622784408548950097260933763052867
          (.node 55844456810664461623139387168736774368 313102683494062364586594855717325620917571
            (.node 55844456572999317197917649932610750688 302904898295242880684346739825719718728771
              (.node 55844456572999316961554386264394877152 24547300472001829379375554219135661528131
                (.node 55844456572999316961552978889511344352 574102902354097836730311842966174443787331
                  .empty
                  .empty)
                (.node 55844456572999317192143193190573349088 395455158236893482130830421967545471882307
                  .empty
                  .empty))
              (.node 55844456810664461623139384901547690208 660203661387275458224192364742091682624835
                (.node 55844456810664461623139384892957755616 829991592109089929678555148113217028371779
                  .empty
                  .empty)
                .empty))
            (.node 55844456810664461623152930886248376544 323658052034574561019733596322436412880195
              (.node 55844456810664461623152894669084002528 51775124771837371752906573801284281840963
                (.node 55844456810664461623152894660494067936 747643509434915472456313310101241297122627
                  .empty
                  .empty)
                (.node 55844456810664461623152895701876287712 715323304918969650899552403584954953381187
                  .empty
                  .empty))
              (.node 55844456810664461623215666889425496288 19445615908423920515052918100955203908931
                (.node 55844456810664461623211442495585618144 827616486549636873137054833184403845297475
                  .empty
                  .empty)
                .empty)))
          (.node 55844456810664461633591960430887082208 291333885596348131090549278466609861637443
            (.node 55844456810664461633519902836849154272 715325714470530708901548123895406286353731
              (.node 55844456810664461633519898909802596576 747311949234292590795772604696759918146883
                (.node 55844456810664461623224988480286304480 19105333641622074614870111756186531411267
                  .empty
                  .empty)
                (.node 55844456810664461633519898918392531168 487336220886412576219927803513955442242883
                  .empty
                  .empty))
              (.node 55844456810664461633585205029445929184 827618895491424357544141858572370811303235
                (.node 55844456810664461633519938021221243104 323658052034592820635310895025505398961475
                  .empty
                  .empty)
                .empty))
            (.node 55844456810664461650823010152331446496 285880312298143441907250943130311446246723
              (.node 55844456810664461633601282021747890400 542112685114304723028027497010348348683587
                (.node 55844456810664461633591995615259171040 19105333641622074616523833798093861565763
                  .empty
                  .empty)
                .empty)
              (.node 55844456810664461650823010781648427232 306637311869693133645666823101963961382211
                (.node 55844456810664461650823010163173173472 398519840381759505780145075974491032532291
                  .empty
                  .empty)
                .empty)))))
      (.node 58501939008908173360316991129482512608 716343585089639875708765762624849542395203
        (.node 55844456810683804463992896782996674784 367213886833340882898130666259522170938691
          (.node 55844456810664461688928003443994433760 574099227485713782177735429945791120160067
            (.node 55844456810664461688925433952039700704 308007388573062097419302673496519368258883
              (.node 55844456810664461650879062784920856800 574105540994193467688403874315004880631107
                (.node 55844456810664461650879027600548767968 802435009288148536681126087209378329408835
                  .empty
                  .empty)
                (.node 55844456810664461650881596059711215840 19105363172810457533173372616974604973379
                  .empty
                  .empty))
              (.node 55844456810664461688927968259622344928 802428695779701345957660538812371844478275
                (.node 55844456810664461688925470169204074720 19105363172810457533447911787391004718403
                  .empty
                  .empty)
                .empty))
            (.node 55844456810683804436338541072104888544 378780804897853044280881094896266247169347
              (.node 55844456810664461928739900794611996896 477129387061749414820656721840223164577091
                (.node 55844456810664461918372893659639130336 390013445752982500116170236246685160322371
                  .empty
                  .empty)
                (.node 55844456810683804436329536071873403104 547563546593877973357914238251522016175427
                  .empty
                  .empty))
              (.node 55844456810683804445561913108959631584 542112714868599628533603532574121198118211
                (.node 55844456810683804445552908108728146144 542112714971292619192028235099582291273027
                  .empty
                  .empty)
                .empty)))
          (.node 58501939008908173360254465191172475104 747643498178178145971411086962750743655747
            (.node 58501939008908173360240955354933463264 829991567465962260179243124371636542780739
              (.node 55844456810683804500886382731392522464 384225322057475687125796100052562072331587
                (.node 55844456810683804463995148582810327264 455000423745823559103601653938422970082627
                  .empty
                  .empty)
                (.node 55844456810683804500888634531206174944 35776540676930113236837289425999430182211
                  .empty
                  .empty))
              (.node 58501939008908173360240957699415181536 313102681972881644312719574712930146465091
                (.node 58501939008908173360240955363523397856 638413046836305900092670019106440336127299
                  .empty
                  .empty)
                .empty))
            (.node 58501939008908173360254501348190537952 323658052034574561019733597114084784878915
              (.node 58501939008908173360254466163818449120 715323319522304641464408152843105334211907
                (.node 58501939008908173360254465199762409696 51775118382878351136102214604407903892803
                  .empty
                  .empty)
                .empty)
              (.node 58501939008908173360316955945110423776 19445640247315519699342515492836900615491
                (.node 58501939008908173360313012957561325792 827616511801236833083488378664876281705795
                  .empty
                  .empty)
                .empty))))
        (.node 58501939008908173387980316656233695456 802435023891483527245981836995294307300675
          (.node 58501939008908173371846170991178852576 291333909935239714407687493416483703240003
            (.node 58501939008908173371774113397140924640 715325733941643969208398142614619376596291
              (.node 58501939008908173371774109401408440544 747311924591164925900767901753083515909443
                (.node 58501939008908173360326558942228465888 19105357980513526461325452059386909308227
                  .empty
                  .empty)
                (.node 58501939008908173371774109409998375136 487336195939048768261845006669226928256323
                  .empty
                  .empty))
              (.node 58501939008908173371839415589754472672 827618916483718299590356659135205610632515
                (.node 58501939008908173371774148581513013472 323658052034592820635310890803380748301635
                  .empty
                  .empty)
                .empty))
            (.node 58501939008908173387924580625115334880 398519864720651014294998200949770704401731
              (.node 58501939008908173371855773988296894688 716337276448938476930356769902166816077123
                (.node 58501939008908173371846206175550941408 19105357980513526462979178323418905851203
                  .empty
                  .empty)
                (.node 58501939008908173387924580614307154144 389326343551444302842981380135901875680579
                  .empty
                  .empty))
              (.node 58501939008908173387980313356285872352 24894396243407460428355980117447007024451
                (.node 58501939008908173387924581312310061280 306637311869693129112195000338752928232771
                  .empty
                  .empty)
                .empty)))
          (.node 58501939008908173655474464121581291744 308345525567547061008228348862151221327171
            (.node 58501939008908173427179680660776372448 19105333641622074616615787186567099987267
              (.node 58501939008908173387983166590372849888 19105333641622074616341252238275366630723
                (.node 58501939008908173387980351840605784288 748330129083641698304649895136184079758659
                  .empty
                  .empty)
                (.node 58501939008908173427179644512348244192 308007404697577736855852484089443561518403
                  .empty
                  .empty))
              (.node 58501939008908173427182495410543438048 748323820442940299536495058294873007338819
                (.node 58501939008908173427182460226171349216 802428715250814606264510557795467756844355
                  .empty
                  .empty)
                .empty))
            (.node 58501939008946858986553664125865634016 378780834104522801003737311614059061208387
              (.node 58501939008946858986544659125634148576 547563517387208180367283437316978595882307
                (.node 58501939008908173666994111354903767264 308346693835626141483885098279898113389891
                  .empty
                  .empty)
                .empty)
              (.node 58501939008946858995777036162720377056 19448274384667571862397286720648931992899
                (.node 58501939008946858995768031162488891616 455000428938120325759686945652016906528067
                  .empty
                  .empty)
                .empty))))))
    (.node 58502263527500517421350897745414629600 24547276133110304995616727362885611705411
      (.node 58501939088175021528472075886605183200 24547305664298687913924311943174593467459
        (.node 58501939088175021499664798739826026720 547560858362028145748445951827887181026371
          (.node 58501939088175021499583979127573154016 746962945026861540494827248247613541078083
            (.node 58501939088175021499579476627457411296 829991675142739547041977568419909865591875
              (.node 58501939008946859051101505785153267936 384225341528588834095850525942048189605187
                (.node 58501939008946859014210271636571072736 455000399406932034721597132535347522069827
                  .empty
                  .empty)
                (.node 58501939008946859051103757584966920416 35776511470260211442882718952705714316611
                  .empty
                  .empty))
              (.node 58501939088175021499579478765831031008 660543943754276224325584044953164425745475
                (.node 58501939088175021499579476636047345888 400215052502652543092989743674745404019779
                  .empty
                  .empty)
                .empty))
            (.node 58501939088175021499651536359868958944 827613828115194222131526484275606231995459
              (.node 58501939088175021499583982367441758432 720765164659531796516079707104152884630595
                (.node 58501939088175021499583979136163088608 51775207200817342107905995165040415626307
                  .empty
                  .empty)
                (.node 58501939088175021499584017551813847264 410767762587106282251998429034818777928771
                  .empty
                  .empty))
              (.node 58501939088175021499656075145851775200 24547276133110304997283420035586454475843
                (.node 58501939088175021499656039961479686368 378441103846374448879052524344934298309699
                  .empty
                  .empty)
                .empty)))
          (.node 58501939088175021510032368687313361120 547557285412765676752621590549170943448131
            (.node 58501939088175021509969034687249684704 410767762587092974396573949963943469405251
              (.node 58501939088175021509968997782907357408 313111649044441001904898629814822652367939
                (.node 58501939088175021509968997774317422816 747652231561914619652586108899184103937091
                  .empty
                  .empty)
                (.node 58501939088175021509968999502877595872 720770314766410557640205044743153192555587
                  .empty
                  .empty))
              (.node 58501939088175021510032333502941272288 24887558399917099180282847431978677982275
                (.node 58501939088175021510025294496756500704 827618977920405469201558159410274744947779
                  .empty
                  .empty)
                .empty))
            (.node 58501939088175021528415741858600265952 393753834715689940177868429649985046336579
              (.node 58501939088175021528415741847758538976 367556803113654867660233288626365706294339
                (.node 58501939088175021510041092281287612640 24547276133110304995616727362885611705411
                  .empty
                  .empty)
                .empty)
              (.node 58501939088175021528472037470954424544 395119674830607349070480769047908678915139
                (.node 58501939088175021528415742477075519712 311741606060689978547042506939511840199747
                  .empty
                  .empty)
                .empty))))
        (.node 58502263527500517413199068028267993312 720765164659531793115975839438008330769475
          (.node 58501939088175021794803980325204601056 477123073249046894238194932205928081019971
            (.node 58501939088175021564212605214741571808 807876869027424772082884484182532426847299
              (.node 58501939088175021528474609161395542240 574099309933722130075590749900601357784131
                (.node 58501939088175021528474573977023453408 807873296078129803751139007342554731533379
                  .empty
                  .empty)
                (.node 58501939088175021564212604113246587104 30338888519008892617091045344582291182659
                  .empty
                  .empty))
              (.node 58501939088175021564215173673904019680 24547305664298687914203174305382689428547
                (.node 58501939088175021564212640399113660640 574102882882984599090820941757375588619331
                  .empty
                  .empty)
                .empty))
            (.node 58502263527500517413194564426640492768 660543945275456944599459326749208272196675
              (.node 58502263527500517413194562150861474016 829991675751211835364034172867461438788675
                (.node 58501939088175021805188997460640438496 302904898295242808148797562947970022790211
                  .empty
                  .empty)
                (.node 58502263527500517413194562159451408608 400215050981471822819114461878701557568579
                  .empty
                  .empty))
              (.node 58502263527500517413199064659567151328 51775206592345053998355882446622877045827
                (.node 58502263527500517413199064650977216736 746962943809916964417398017296867820328003
                  .empty
                  .empty)
                .empty)))
          (.node 58502263527500517421278803384456546528 313111650261385578123998855251657729528899
            (.node 58502263527500517413271160806678010080 24547276133110304997283420035586454475843
              (.node 58502263527500517413266622020678420704 827613827810958078076751427916397462705219
                (.node 58502263527500517413199103212640082144 410767762587106282251998430090349940593731
                  .empty
                  .empty)
                (.node 58502263527500517413271125622305921248 378441103846374447745684568456219447022659
                  .empty
                  .empty))
              (.node 58502263527500517421278803375866611936 747652232170386907903807216103690998928451
                (.node 58502263527500517413280447213166729440 547560858362028145748445951827887181026371
                  .empty
                  .empty)
                .empty))
            (.node 58502263527500517421335099960900290784 827618978833113901365883328487901052818499
              (.node 58502263527500517421278840151376701664 410767762587092974396573949436177888072771
                (.node 58502263527500517421278804967004612832 720770314766410558773573000631868043842627
                  .empty
                  .empty)
                .empty)
              (.node 58502263527500517421341611338925910240 547557285412765676752621590549170943448131
                (.node 58502263527500517421341576154553821408 24887558399917102580386715098123231843395
                  .empty
                  .empty)
                .empty)))))
      (.node 58502263606670651499651118604933437664 715325733941643964674926319323642762114371
        (.node 58502263606670651486965320464376367328 829991567770198404163182683487800633865539
          (.node 58502263527500517439783851813008091360 574099309933722130075590749900601357784131
            (.node 58502263527500517439781842935098214624 395119675134843493125255825407117448205379
              (.node 58502263527500517439725547460166228192 393753834715689944711340253204844451484739
                (.node 58502263527500517439725547449307728096 367556803417891011644172847742529797379139
                  .empty
                  .empty)
                (.node 58502263527500517439725547941202536672 311741606060689975146938639273367286338627
                  .empty
                  .empty))
              (.node 58502263527500517439783816628636002528 807873296078129804884506963231269582820419
                (.node 58502263527500517439781881488171145440 24547305664298687913924311943174593467459
                  .empty
                  .empty)
                .empty))
            (.node 58502263527500517477830259197291309280 24547305664298687914203174305382689428547
              (.node 58502263527500517477828253688082274528 807876869027424768682780616516387872986179
                (.node 58502263527500517477828252586570516704 30338887606300460452765876266955983311939
                  .empty
                  .empty)
                (.node 58502263527500517477828288872454363360 574102882882984599090820941757375588619331
                  .empty
                  .empty))
              (.node 58502263527500517716498802924767455456 302904898295242808148797562947969991332931
                (.node 58502263527500517708419065986030835936 477123073249046894238194932205928143934531
                  .empty
                  .empty)
                .empty)))
          (.node 58502263606670651487037378067004229856 827616510888528397519059341921105419973955
            (.node 58502263606670651486978830377908013280 51775119904059071409977495608803378345283
              (.node 58502263606670651486965322877560785120 313102683494062364586594855717325620917571
                (.node 58502263606670651486965320472966301920 638412967430672298396276441686806997513539
                  .empty
                  .empty)
                (.node 58502263606670651486978830369318078688 747643499699358866103615374272705233696067
                  .empty
                  .empty))
              (.node 58502263606670651486978866457633442016 323658076373466085401738105059137956099395
                (.node 58502263606670651486978831273261353184 715323304918969723435101579934939854419267
                  .empty
                  .empty)
                .empty))
            (.node 58502263606670651487050924051671369952 19105333641622002079320934878436064769347
              (.node 58502263606670651487041074832668182752 716343570486304979213450351602266237056323
                (.node 58502263606670651487041039648296093920 19445615908423993050602094978705654822211
                  .empty
                  .empty)
                .empty)
              (.node 58502263606670651499651114549071415520 487336196547521051837923295832785061688643
                (.node 58502263606670651499651114540481480928 747311924895401069813871963626202928788803
                  .empty
                  .empty)
                .empty))))
        (.node 58502263606670651555056685799849412832 19105357980513598998620295923268627477827
          (.node 58502263606670651514648945734558238944 398519840381759487646257780435639458608451
            (.node 58502263606670651499723211383343454432 19105357980513598998528355201169356764483
              (.node 58502263606670651499716420797530212576 827618914962537579316481377339161748452675
                (.node 58502263606670651499651153789305526496 323658076373484345017315399540082291520835
                  .empty
                  .empty)
                (.node 58502263606670651499723176198971365600 291333909935239709874215669861624266634563
                  .empty
                  .empty))
              (.node 58502263606670651514648945723750058208 285880336637034960622415672423438733030723
                (.node 58502263606670651499733060602346641632 542112704585417978801405692438584824444227
                  .empty
                  .empty)
                .empty))
            (.node 58502263606670651514704435543791454432 748330138819198253655789815972551835268419
              (.node 58502263606670651514704397059471542496 24894395026462879675783931125752524715331
                (.node 58502263606670651514648946490472437984 306637311869693133645666823101963961382211
                  .empty
                  .empty)
                (.node 58502263606670651514704400359419365600 802435009288148609216675264087128827508035
                  .empty
                  .empty))
              (.node 58502263606670651555056649720123984096 308007403176397016581977202293399699338563
                (.node 58502263606670651514707531768535226592 19105333966140628274767962132932784567619
                  .empty
                  .empty)
                .empty)))
          (.node 58502263606728679935605948863750379744 455000428938120325759686945652016906528067
            (.node 58502263606670651794871116562696280288 308346693835626068948335921402147662476611
              (.node 58502263606670651555059782024593184992 574099246956827037951113625374027595920707
                (.node 58502263606670651555059746840221096160 802428715250814601731038734240608320238915
                  .empty
                  .empty)
                (.node 58502263606670651782198829231024195808 390013445752982572651719413124435139376451
                  .empty
                  .empty))
              (.node 58502263606728679926391581827127122144 378780834104522801003737311614059061208387
                (.node 58502263606728679926382576826895636704 547563517387208180367283437316978595882307
                  .empty
                  .empty)
                .empty))
            (.node 58502263606728679954048189337832560864 455000399406932034721597132535347522069827
              (.node 58502263606728679954045937538018908384 367213862494449449185562645508507349050691
                (.node 58502263606728679935614953863981865184 19448274384667571862397286720648931992899
                  .empty
                  .empty)
                .empty)
              (.node 58502263606728679990941675286228408544 35776511470260211442882718952705714316611
                (.node 58502263606728679990939423486414756064 384225341528588834095850525942048189605187
                  .empty
                  .empty)
                .empty)))))))

private def init3_43 : SearchState := ⟨[(3, 6), (4, 5), (3, 5), (4, 6), (1, 5), (2, 5), (2, 3), (0, 5), (0, 4), (2, 4), (1, 4), (0, 3), (0, 6), (1, 3), (2, 6), (1, 6)], 8, 0, 0, 65711177737765387768, 37385041748514, [2272, 1176, 135]⟩

private def cached3_43 : List (Nat × Nat × Nat × Nat × Nat × List Nat) := [
  (7, 3, 120, 65711177737764445432, 37385077539618, [84]),
  (7, 3, 120, 65711172240206437880, 37453797016098, [592]),
  (7, 3, 120, 65711177737764572632, 37385077539618, [44]),
  (6, 2, 120, 65711177737764506968, 37385077539634, [82, 44]),
  (6, 2, 120, 65711177737764441304, 37385077539874, [84, 44]),
  (6, 2, 120, 65711172240206433752, 37453797016354, [592, 44]),
  (7, 3, 120, 65711174988985507320, 37453797016098, [552]),
  (6, 2, 120, 65711174988985375992, 37453797016354, [84, 552]),
  (6, 2, 120, 65711174967510670840, 37458091983394, [336, 552]),
  (6, 2, 120, 65711169491427368440, 37522516492834, [592, 552]),
  (7, 3, 120, 65711177737764572408, 37385077539618, [52]),
  (6, 2, 104, 65711177737764506744, 37385077539634, [82, 52]),
  (6, 2, 104, 65711172240206433528, 37453797016354, [592, 52]),
  (6, 2, 88, 65711177737764570344, 37385077539634, [42, 52]),
  (5, 1, 72, 65711177737764537512, 37385077539635, [81, 42, 52]),
  (5, 1, 72, 65711177737764504680, 37385077539650, [82, 42, 52]),
  (5, 1, 72, 65711172240206431464, 37453797016370, [592, 42, 52]),
  (6, 2, 88, 65711174988985502968, 37453797016354, [552, 52]),
  (5, 1, 72, 65711174988985437304, 37453797016370, [82, 552, 52]),
  (5, 1, 72, 65711174967510666488, 37458091983650, [336, 552, 52]),
  (5, 1, 72, 65711169491427364088, 37522516493090, [592, 552, 52]),
  (7, 3, 120, 65711174439229693432, 37453797016098, [560]),
  (6, 2, 104, 65711174439229562104, 37453797016354, [84, 560]),
  (6, 2, 104, 65711174417754856952, 37458091983394, [336, 560]),
  (6, 2, 88, 65711174439229689304, 37453797016354, [44, 560]),
  (5, 1, 72, 65711174439229623640, 37453797016370, [82, 44, 560]),
  (5, 1, 72, 65711174439229557976, 37453797016610, [84, 44, 560]),
  (5, 1, 72, 65711174417754852824, 37458091983650, [336, 44, 560]),
  (6, 2, 88, 65711174428492275192, 37458091983394, [296, 560]),
  (5, 1, 72, 65711174428492143864, 37458091983650, [84, 296, 560]),
  (5, 1, 72, 65711174407017438712, 37462386950690, [336, 296, 560]),
  (7, 3, 120, 65711177737764445656, 37385077539618, [76]),
  (6, 2, 56, 65711177737764379992, 37385077539634, [82, 76]),
  (6, 2, 56, 65711172240206306776, 37453797016354, [592, 76]),
  (6, 2, 112, 65711177737764443592, 37385077539634, [42, 76]),
  (5, 1, 48, 65711177737764410760, 37385077539635, [81, 42, 76]),
  (5, 1, 48, 65711177737764377928, 37385077539650, [82, 42, 76]),
  (5, 1, 48, 65711172240206304712, 37453797016370, [592, 42, 76]),
  (6, 2, 112, 65711174988985376216, 37453797016354, [552, 76]),
  (5, 1, 48, 65711174988985310552, 37453797016370, [82, 552, 76]),
  (5, 1, 48, 65711174967510539736, 37458091983650, [336, 552, 76]),
  (5, 1, 48, 65711169491427237336, 37522516493090, [592, 552, 76]),
  (6, 2, 120, 65711177737764443480, 37385077539634, [50, 76]),
  (5, 1, 40, 65711177737764410648, 37385077539635, [81, 50, 76]),
  (5, 1, 40, 65711172240206304600, 37453797016370, [592, 50, 76]),
  (5, 1, 80, 65711177737764442448, 37385077539635, [41, 50, 76]),
  (4, 0, 0, 65711177737764409616, 37385077539636, [81, 41, 50, 76]),
  (4, 0, 0, 65711172240206303568, 37453797016371, [592, 41, 50, 76]),
  (5, 1, 80, 65711174988985374040, 37453797016370, [552, 50, 76]),
  (4, 0, 0, 65711174988985341208, 37453797016371, [81, 552, 50, 76]),
  (4, 0, 0, 65711174967510537560, 37458091983666, [336, 552, 50, 76]),
  (4, 0, 0, 65711169491427235160, 37522516493106, [592, 552, 50, 76]),
  (6, 2, 120, 65711177737764441304, 37385077539874, [52, 76]),
  (5, 1, 40, 65711177737764375640, 37385077539890, [82, 52, 76]),
  (5, 1, 40, 65711172240206302424, 37453797016610, [592, 52, 76]),
  (5, 1, 80, 65711177737764439240, 37385077539890, [42, 52, 76]),
  (4, 0, 0, 65711177737764406408, 37385077539891, [81, 42, 52, 76]),
  (4, 0, 0, 65711177737764373576, 37385077539906, [82, 42, 52, 76]),
  (4, 0, 0, 65711172240206300360, 37453797016626, [592, 42, 52, 76]),
  (5, 1, 80, 65711174988985371864, 37453797016610, [552, 52, 76]),
  (4, 0, 0, 65711174988985306200, 37453797016626, [82, 552, 52, 76]),
  (4, 0, 0, 65711174967510535384, 37458091983906, [336, 552, 52, 76]),
  (4, 0, 0, 65711169491427232984, 37522516493346, [592, 552, 52, 76]),
  (6, 2, 120, 65711174439229562328, 37453797016354, [560, 76]),
  (5, 1, 40, 65711174439229496664, 37453797016370, [82, 560, 76]),
  (5, 1, 40, 65711174417754725848, 37458091983650, [336, 560, 76]),
  (5, 1, 80, 65711174439229560264, 37453797016370, [42, 560, 76]),
  (4, 0, 0, 65711174439229527432, 37453797016371, [81, 42, 560, 76]),
  (4, 0, 0, 65711174439229494600, 37453797016386, [82, 42, 560, 76]),
  (4, 0, 0, 65711174417754723784, 37458091983666, [336, 42, 560, 76]),
  (5, 1, 80, 65711174428492144088, 37458091983650, [296, 560, 76]),
  (4, 0, 0, 65711174428492078424, 37458091983666, [82, 296, 560, 76]),
  (4, 0, 0, 65711174407017307608, 37462386950946, [336, 296, 560, 76]),
  (7, 3, 120, 65711172789962251768, 37453797016098, [584]),
  (6, 2, 56, 65711172789962120440, 37453797016354, [84, 584]),
  (6, 2, 56, 65711172768487415288, 37458091983394, [336, 584]),
  (6, 2, 112, 65711172789962247640, 37453797016354, [44, 584]),
  (5, 1, 48, 65711172789962181976, 37453797016370, [82, 44, 584]),
  (5, 1, 48, 65711172789962116312, 37453797016610, [84, 44, 584]),
  (5, 1, 48, 65711172768487411160, 37458091983650, [336, 44, 584]),
  (6, 2, 112, 65711172779224833528, 37458091983394, [296, 584]),
  (5, 1, 48, 65711172779224702200, 37458091983650, [84, 296, 584]),
  (5, 1, 48, 65711172757749997048, 37462386950690, [336, 296, 584]),
  (6, 2, 120, 65711172789962247416, 37453797016354, [52, 584]),
  (5, 1, 40, 65711172789962181752, 37453797016370, [82, 52, 584]),
  (5, 1, 40, 65711172768487410936, 37458091983650, [336, 52, 584]),
  (5, 1, 80, 65711172789962245352, 37453797016370, [42, 52, 584]),
  (4, 0, 0, 65711172789962212520, 37453797016371, [81, 42, 52, 584]),
  (4, 0, 0, 65711172789962179688, 37453797016386, [82, 42, 52, 584]),
  (4, 0, 0, 65711172768487408872, 37458091983666, [336, 42, 52, 584]),
  (5, 1, 80, 65711172779224829176, 37458091983650, [296, 52, 584]),
  (4, 0, 0, 65711172779224763512, 37458091983666, [82, 296, 52, 584]),
  (4, 0, 0, 65711172757749992696, 37462386950946, [336, 296, 52, 584]),
  (6, 2, 120, 65711172777077349880, 37458091983394, [304, 584]),
  (5, 1, 40, 65711172777077218552, 37458091983650, [84, 304, 584]),
  (5, 1, 80, 65711172777077345752, 37458091983650, [44, 304, 584]),
  (4, 0, 0, 65711172777077280088, 37458091983666, [82, 44, 304, 584]),
  (4, 0, 0, 65711172777077214424, 37458091983906, [84, 44, 304, 584]),
  (6, 2, 120, 65711169491427368440, 37522516492834, [560, 584]),
  (5, 1, 40, 65711169491427237112, 37522516493090, [84, 560, 584]),
  (5, 1, 40, 65711169469952531960, 37526811460130, [336, 560, 584]),
  (5, 1, 80, 65711169491427364312, 37522516493090, [44, 560, 584]),
  (4, 0, 0, 65711169491427298648, 37522516493106, [82, 44, 560, 584]),
  (4, 0, 0, 65711169491427232984, 37522516493346, [84, 44, 560, 584]),
  (4, 0, 0, 65711169469952527832, 37526811460386, [336, 44, 560, 584]),
  (5, 1, 80, 65711169480689950200, 37526811460130, [296, 560, 584]),
  (4, 0, 0, 65711169480689818872, 37526811460386, [84, 296, 560, 584]),
  (4, 0, 0, 65711169459215113720, 37531106427426, [336, 296, 560, 584])
]

private def front3_43 : List SearchState :=
  cached3_43.map (fun (r, sk, u, ps, w, ts) => ⟨init3_43.edges.drop 4, r, sk, u, ps, w, ts ++ [2272, 1176, 135]⟩)

private def eval3_43 := SearchState.valid 3 (loadPaint table3_43)

private def table3_44 : PaintTable :=
  .node 55843483017415703424564609944767183072 50749115271310025942350459058352526918979
  (.node 49195071408615505628129959682500532448 704431050887718543668284466376641373078577
    (.node 17293597608301624405293415558049007840 786779963249025859334711832458592154616882
      (.node 14635790653839118957671770410017458400 29992126558500965276720126470143857722418
        (.node 14635790653839118913916491877415749856 736757853978607879193639291778046380803122
          (.node 14635790653839118913844429809112418528 746971668083048270741428804000707399451698
            (.node 14635790653839118913842459965311781088 286227324226674465109194613293481223062578
              .empty
              .empty)
            (.node 14635790653839118913844434283377821920 736757853978766335523427145288146871452722
              .empty
              .empty))
          (.node 14635790653839118957671770401427523808 786779943777912643229212093135375473902642
            (.node 14635790653839118949601319869297035488 727229948684557155255948197511387391788082
              .empty
              .empty)
            .empty))
        (.node 17293597608301624363771359499259578592 736757868582101247885893938752738094810162
          (.node 17293597608301624363769385043788138720 286227353433344298901071847332382480073778
            (.node 14635790653839119024586256284828403936 715663005691918915988718264677009359963186
              .empty
              .empty)
            (.node 17293597608301624363771354887588776160 746971663215269964731659946364652239520818
              .empty
              .empty))
          (.node 17293597608301624397222965025918519520 727229977891226982247617696217999541077042
            (.node 17293597608301624363843417093297506528 736757868581942791556106085242637604160562
              .empty
              .empty)
            .empty)))
      (.node 46537264454153000186296557690281363680 735397498369466311482987314175871864341553
        (.node 46537264454153000178203026692355229920 704773985205198818143615723728921008866353
          (.node 17293597608301624474513744313224628448 715663020295253832884656881696459988468786
            (.node 17293597608301624405293415566638942432 29992155765170792268389625176756007011378
              .empty
              .empty)
            (.node 46537264454153000178194303098380978400 444116966073108982824097634987049663923249
              .empty
              .empty))
          (.node 46537264454153000178275092060656703712 703750495889433240221641888153423445296177
            (.node 46537264454153000178203034466618775776 704431060623275117153311681432446749180977
              .empty
              .empty)
            .empty))
        (.node 46537264454153000316614970929366243552 736758617840555444553042591573756239742001
          (.node 46537264454153000222037124343432026336 405663558218058504275937319555866795770929
            (.node 46537264454153000222037124332573526240 792228313890029767845761108465103216641073
              .empty
              .empty)
            .empty)
          (.node 49195071408615505628129951770831587552 704773980337420512133846866092865848935473
            (.node 49195071408615505628121228176857336032 444116956337552375338031743269798749209649
              .empty
              .empty)
            .empty))))
    (.node 55843483017415703414083016035324758240 383885788032999179665907929838472471446851
      (.node 55843483017415693979832207155430185184 24892958123685622161634295322874604815683
        (.node 49195071408615505669658769500053510368 405663558218058558677599202214179657548849
          (.node 49195071408615505633918202846902847712 735397493501688008873322324205961258271793
            (.node 49195071408615505628202017276538460384 703750486153876666736614673097618069193777
              .empty
              .empty)
            (.node 49195071408615505669658769489195010272 792228313888762101151562997657429724169265
              .empty
              .empty))
          (.node 55843483017415693971761756623182285024 553011024702578593824145530484585501427011
            (.node 49195071408615505766542458957762468064 736758627576112090573618983507312098214961
              .empty
              .empty)
            .empty))
        (.node 55843483017415694118149010711046543584 547560858362043038516832013476289969521987
          (.node 55843483017415694118147040386209597664 29995728749475920324690917164581669700931
            (.node 55843483017415694007502321135690762464 45988968763652464477744031258519774037315
              .empty
              .empty)
            .empty)
          (.node 55843483017415703414083009568681068768 715668676207193227054014103206769959568707
            (.node 55843483017415694118155763980183849184 574103234681392483489869088390037853570371
              .empty
              .empty)
            .empty)))
      (.node 55843483017415703424492514896664692960 50748935248573825065430648796649760163139
        (.node 55843483017415703414161829030753519840 747990192653515306688272589608044796773699
          (.node 55843483017415703414089771436715591904 308007742282533674103934402441512658076995
            (.node 55843483017415703414089763318854682848 637055785086356289902622710631154735842627
              .empty
              .empty)
            (.node 55843483017415703414155073629362686176 367897584782954840943930860001572404004163
              .empty
              .empty))
          (.node 55843483017415703424492514888074758368 699327126255239625679514689656322233926979
            (.node 55843483017415703414188316403305597152 30338670445814515949999325438522615334211
              .empty
              .empty)
            .empty))
        (.node 55843483017415703424492552350729255136 56193633145833137967702680350642994873667
          (.node 55843483017415703424492517166357166304 699327145743792090963358121242133017068867
            (.node 55843483017415703424492517163853777120 24547461347469344067868661563671148954947
              .empty
              .empty)
            .empty)
          (.node 55843483017415703424538122572215105760 697970003960095691884276787346813013394755
            (.node 55843483017415703424538122569711716576 627874157314510823933779637669293892764995
              .empty
              .empty)
            .empty)))))
  (.node 58501939008985525723261885350928210144 699327126272678835189979925813896541308227
    (.node 55843483017415703560582886572821629152 19445615928676672980667072450860101600579
      (.node 55843483017415703452201483283338377440 479169932136753254760112001562643192284483
        (.node 55843483017415703452162631627654052064 285892299748195317478346083923408890037571
          (.node 55843483017415703452162631009178798304 753091764831007806226676881470620631762243
            (.node 55843483017415703452162630998236432608 747646921422989759046819767275561588819267
              .empty
              .empty)
            (.node 55843483017415703452162631625150662880 638082628312631288852111167219602443928899
              .empty
              .empty))
          (.node 55843483017415703452201483280834988256 455009385681170940628252776163502566081859
            (.node 55843483017415703452162666193550887136 18765051270893522734495608805975568614723
              .empty
              .empty)
            .empty))
        (.node 55843483017415703560573564981960820960 297120044186272410128063219701160654079299
          (.node 55843483017415703560573563330743601376 378780804648607105804977705268579190113603
            (.node 55843483017415703452234723787588815072 18087144972760805941215666389083461190979
              .empty
              .empty)
            .empty)
          (.node 55843483017415703560576133441123268832 30336244021846556501817808430551905011011
            (.node 55843483017415703560573600166332909792 45312419067182092873544811292363264820547
              .empty
              .empty)
            .empty)))
      (.node 58501939008985525717535002207298619616 367897618857402975078737172232954485867843
        (.node 58501939008985525717462944613260691680 383885817239669008924313340322514323309891
          (.node 55843483017415703747382628966941640928 19785898296865262105747114116463763588419
            (.node 55843483017415703719712515124120008928 30676526390035145617454274532790235235651
              .empty
              .empty)
            (.node 58501939008985525717462937871806204128 715668681074971533063782960842825119499587
              .empty
              .empty))
          (.node 58501939008985525717469700014685071584 308007742282533764773370873538700761040195
            (.node 58501939008985525717469691621979818208 637055799689691205665193371761890513061187
              .empty
              .empty)
            .empty))
        (.node 58501939008985525723261883347490146528 699327145726352847451854208423113171076419
          (.node 58501939008985525717569370606304012512 30338670445814515949999325438522599605571
            (.node 58501939008985525717541757608722999520 747990192653515342956047178046919975044419
              .empty
              .empty)
            .empty)
          (.node 58501939008985525723261885348458367200 24547441876356120028793231019450509231427
            (.node 58501939008985525723261883356080081120 50748959587465349447435156741702931383619
              .empty
              .empty)
            .empty))))
    (.node 58501939008985525863954617533708470496 378780828987498630186982214005280733332803
      (.node 58501939008985525750931999809755252960 638082613709296370822804594311436964136259
        (.node 58501939008985525723333978129338226912 50749100667975111313147753816331600987459
          (.node 58501939008985525723306365129287370976 627874142711175905904473064761128412972355
            (.node 58501939008985525723261920535300298976 56193618542498223338499991997120671581507
              .empty
              .empty)
            (.node 58501939008985525723306365131757213920 697969984488982436110898591918576537634115
              .empty
              .empty))
          (.node 58501939008985525750931999468627732704 753091764831007860628338762809519540208963
            (.node 58501939008985525750931999457651820768 747646916555211457570522733194365834036547
              .empty
              .empty)
            .empty))
        (.node 58501939008985525750969725840410642656 455009371077836021465578247366622235002179
          (.node 58501939008985525750932034652999821536 18765051270893468332833734591912008156483
            (.node 58501939008985525750931999812225095904 285892275409303738694679692528394485040451
              .empty
              .empty)
            .empty)
          (.node 58501939008985525751004092247037749472 18087144972760751539553783730770599413059
            (.node 58501939008985525750969725842880485600 479169917533418231327585531003996542797123
              .empty
              .empty)
            .empty)))
      (.node 58501939008985535159995930386427324640 553011024702578593824145530484585548612931
        (.node 58501939008985525863962815150791108832 19445615928676618579005189792547239822659
          (.node 58501939008985525863954654369331325152 45312419067182092873544807070238614160707
            (.node 58501939008985525863954619184959236320 297120044186272464529725102359473515857219
              .empty
              .empty)
            (.node 58501939008985525863956061744214857952 30336229418511641872615103188530979079491
              .empty
              .empty))
          (.node 58501939008985526046151997426390575328 19785898296865207704085231458151405126979
            (.node 58501939008985526018481883308691052768 30676511786700230988251569290770315937091
              .empty
              .empty)
            .empty))
        (.node 58501939008985535306381214149454637280 29995728749475920324690921386706320360771
          (.node 58501939008985535195736494898935802080 45988968763652518879405913916832635815235
            (.node 58501939008985535168066380918675224800 24892977594798841667237902312235839391043
              .empty
              .empty)
            .empty)
          (.node 58501939008985535306389937743428888800 574103234681392519757643676828913094755651
            (.node 58501939008985535306383184474291583200 547560877833156258022435620465651204097347
              .empty
              .empty)
            .empty)))))

private def init3_44 : SearchState := ⟨[(0, 7), (3, 5), (0, 5), (0, 3), (2, 7), (2, 5), (0, 2), (1, 5), (0, 1), (1, 3), (2, 3), (0, 6), (0, 4), (3, 6), (4, 5), (1, 7)], 8, 0, 0, 65711177737779346555, 37384538563104, [2272, 1176, 86]⟩

private def cached3_44 : List (Nat × Nat × Nat × Nat × Nat × List Nat) := [
  (8, 3, 169, 65711177737777240187, 37384809099810, []),
  (7, 2, 169, 65711177737777236089, 37384809100066, [37]),
  (7, 2, 169, 65711177737777223739, 37384809165346, [49]),
  (7, 2, 169, 65711175470034507899, 37453528576546, [545]),
  (7, 2, 169, 65710016653498308731, 38484320727586, [1057]),
  (7, 1, 129, 65711177737777240179, 37384808051234, [41]),
  (7, 2, 161, 65711177737777236059, 37384809100066, [44]),
  (6, 1, 129, 65711177737777234010, 37384809100082, [35, 44]),
  (6, 1, 129, 65711177737777219611, 37384809165602, [49, 44]),
  (6, 1, 129, 65711175470034503771, 37453528576802, [545, 44]),
  (6, 1, 129, 65710016653498304603, 38484320727842, [1057, 44]),
  (7, 2, 161, 65711174988998170747, 37453528576546, [552]),
  (6, 1, 129, 65711174988998166649, 37453528576802, [37, 552]),
  (6, 1, 129, 65711174988998154299, 37453528642082, [49, 552]),
  (6, 1, 129, 65711174980139800699, 37457823543842, [289, 552]),
  (6, 1, 129, 65710013904719239291, 38553040204322, [1057, 552]),
  (7, 2, 41, 65711177737768851577, 37384809100066, [133]),
  (6, 1, 40, 65711177737768849528, 37384809100082, [35, 133]),
  (6, 1, 40, 65711177737768835129, 37384809165602, [49, 133]),
  (6, 1, 40, 65711175470026119289, 37453528576802, [545, 133]),
  (6, 1, 40, 65710016653489920121, 38484320727842, [1057, 133]),
  (6, 0, 0, 65711177737768851569, 37384808051490, [41, 133]),
  (6, 1, 33, 65711177737768849513, 37384809100082, [42, 133]),
  (5, 0, 0, 65711177737768833065, 37384809165618, [49, 42, 133]),
  (5, 0, 0, 65711175470026117225, 37453528576818, [545, 42, 133]),
  (5, 0, 0, 65710016653489918057, 38484320727858, [1057, 42, 133]),
  (6, 1, 33, 65711177737768847449, 37384809100322, [44, 133]),
  (5, 0, 0, 65711177737768845400, 37384809100338, [35, 44, 133]),
  (5, 0, 0, 65711177737768831001, 37384809165858, [49, 44, 133]),
  (5, 0, 0, 65711175470026115161, 37453528577058, [545, 44, 133]),
  (5, 0, 0, 65710016653489915993, 38484320728098, [1057, 44, 133]),
  (6, 1, 33, 65711174988989782137, 37453528576802, [552, 133]),
  (5, 0, 0, 65711174988989780088, 37453528576818, [35, 552, 133]),
  (5, 0, 0, 65711174988989765689, 37453528642338, [49, 552, 133]),
  (5, 0, 0, 65711174980131412089, 37457823544098, [289, 552, 133]),
  (5, 0, 0, 65710013904710850681, 38553040204578, [1057, 552, 133]),
  (7, 2, 41, 65711168872964741243, 37453528576546, [641]),
  (6, 1, 40, 65711168872964737145, 37453528576802, [37, 641]),
  (6, 1, 40, 65711168872964724795, 37453528642082, [49, 641]),
  (6, 1, 40, 65711168864106371195, 37457823543842, [289, 641]),
  (6, 1, 40, 65710007788685809787, 38553040204322, [1057, 641]),
  (6, 0, 0, 65711168872964741235, 37453527527970, [41, 641]),
  (6, 1, 33, 65711168872964737115, 37453528576802, [44, 641]),
  (5, 0, 0, 65711168872964735066, 37453528576818, [35, 44, 641]),
  (5, 0, 0, 65711168872964720667, 37453528642338, [49, 44, 641]),
  (5, 0, 0, 65711168864106367067, 37457823544098, [289, 44, 641]),
  (5, 0, 0, 65710007788685805659, 38553040204578, [1057, 44, 641]),
  (6, 1, 33, 65711168862227323003, 37457823543842, [296, 641]),
  (5, 0, 0, 65711168862227318905, 37457823544098, [37, 296, 641]),
  (5, 0, 0, 65711168862227306555, 37457823609378, [49, 296, 641]),
  (5, 0, 0, 65710007777948391547, 38557335171618, [1057, 296, 641]),
  (6, 1, 33, 65711166124185671803, 37522248053282, [552, 641]),
  (5, 0, 0, 65711166124185667705, 37522248053538, [37, 552, 641]),
  (5, 0, 0, 65711166124185655355, 37522248118818, [49, 552, 641]),
  (5, 0, 0, 65711166115327301755, 37526543020578, [289, 552, 641]),
  (5, 0, 0, 65710005039906740347, 38621759681058, [1057, 552, 641])
]

private def front3_44 : List SearchState :=
  cached3_44.map (fun (r, sk, u, ps, w, ts) => ⟨init3_44.edges.drop 3, r, sk, u, ps, w, ts ++ [2272, 1176, 86]⟩)

private def eval3_44 := SearchState.valid 3 (loadPaint table3_44)

private def table3_45 : PaintTable :=
  .empty

private def table3_46 : PaintTable :=
  .node 50523974568702074859276164806979209440 29970733320640349367660864521133366465586
  (.node 49195071170679637151143130377863940320 911982027690814238817963221588917290554418
    (.node 49195071170679637114250770329307826400 824870071794404068597488496180320422351922
      (.node 49195071170679637114249644429468092640 487309641880078953302152969523699934843954
        .empty
        .empty)
      .empty)
    (.node 49195071170679637151144256277703674080 482205406384583833414179124680847717848114
      .empty
      .empty))
  (.node 50523974568702074896169650755375057120 911990333416120574873916157746006138573874
    (.node 50523974568702074859277290706818943200 476421318137420913772112782015789733532722
      .empty
      .empty)
    (.node 50523974568702074896170776655214790880 45283439829705735348064304361691642090546
      .empty
      .empty))

private def init3_46 : SearchState := ⟨[(2, 5), (3, 6), (3, 5), (2, 6), (4, 5), (4, 6), (1, 6), (1, 3), (0, 6), (1, 5), (0, 2), (0, 5), (0, 3), (1, 2), (2, 7), (3, 7)], 8, 0, 0, 65715540599929568286, 37384505008674, [2272, 1052, 147]⟩

private def front3_46 := init3_46.frontier 3 7

private def eval3_46 := SearchState.valid 3 (loadPaint table3_46)

private def table3_47 : PaintTable :=
  .node 50523975679482999040327727437180311776 22291736775163010916151992964831933239363
  (.node 49195072202251944722767096437728094432 41347329564882499476663635615425850642499
    (.node 49195072202251746453714845724601493728 3235706777182689517079152230263853027395
      (.node 49195072202251746360334963236617341152 17868007170516113489693313689201710207043
        (.node 49195072202251746315371024488885397728 24333626638162089890644189895501016076355
          (.node 49195072202251746315364269158566467808 6979075354839657835639406584758740848707
            (.node 49195072202251746315364265172769712352 50535173531444766100630222549804846813251
              (.node 49195072202251746315364264897958914272 22291736718118733905881669979943661080643
                (.node 49195072202251746315364264897958910176 1194432522705613072027727863176271892547
                  .empty
                  .empty)
                (.node 49195072202251746315364265172769708256 51853469795053191613464514118744242524227
                  .empty
                  .empty))
              (.node 49195072202251746315364269089846995168 51853518188887727286119113292045737922627
                (.node 49195072202251746315364269089779886304 50194890860283332680501002295637749928003
                  .empty
                  .empty)
                (.node 49195072202251746315364269158499358944 16506967343951671811130710782135961260099
                  .empty
                  .empty)))
            (.node 49195072202251746315369898657697794272 25013996012390131975776921944081722118211
              (.node 49195072202251746315369898588978555104 23992851003589139277155683309651154309187
                (.node 49195072202251746315369898588978317536 40900708994256898164362989939557911367747
                  .empty
                  .empty)
                (.node 49195072202251746315369898589381208288 2555224105733042287568183355311305920579
                  .empty
                  .empty))
              (.node 49195072202251746315369898658100680928 28587075379514281093994390682029037588547
                (.node 49195072202251746315369898657698027744 19569477837418411710089575369602302611523
                  .empty
                  .empty)
                (.node 49195072202251746315371024488885143776 18889079161368967902642080350488369434691
                  .empty
                  .empty))))
          (.node 49195072202251746360317230314141784288 23673836209186105246704686250184704856131
            (.node 49195072202251746315371024557940414688 16506801230620877517906697463832926883907
              (.node 49195072202251746315371024557604620512 18548381412594013878336592028184637214787
                (.node 49195072202251746315371024489220942048 23482839875730275037146115147632924037187
                  .empty
                  .empty)
                (.node 49195072202251746315371024557604870368 40921863959456198968747981563207212994627
                  .empty
                  .empty))
              (.node 49195072202251746360317226053534230752 7319098066358114018146524490323290492995
                (.node 49195072202251746360317226053534226656 1874582136475395723511222591501461884995
                  .empty
                  .empty)
                (.node 49195072202251746360317230314074675424 40921911089462985135682926161170969006147
                  .empty
                  .empty)))
            (.node 49195072202251746360334963167897864416 2555052725711109136303872361312020402243
              (.node 49195072202251746360333837269048240352 23992864640979320947394737566675013537859
                (.node 49195072202251746360333837267991275744 24567339384057890528244148284751870300227
                  .empty
                  .empty)
                (.node 49195072202251746360333837337767712992 51790248313276801837730690893584519139395
                  .empty
                  .empty))
              (.node 49195072202251746360334963168887974112 25014019951417791334438543624831141744707
                (.node 49195072202251746360334963167898118368 7999652415606367018189253675660580294723
                  .empty
                  .empty)
                .empty))))
        (.node 49195072202251746388003953378555267296 51832196998992280248178683196394895904835
          (.node 49195072202251746387987346424639002848 18888800174923085459690738219585579847747
            (.node 49195072202251746387987342163695900896 49513993845681639640843835665485911887939
              (.node 49195072202251746387987340789641910496 51832167792323942804233326084866420314179
                (.node 49195072202251746360334963237607446752 51555718753354210767151892825420993728579
                  .empty
                  .empty)
                (.node 49195072202251746387987340789641914592 2831543180374608945101491460271317192771
                  .empty
                  .empty))
              (.node 49195072202251746387987346424303208672 1534211143031336384040239406801840312387
                (.node 49195072202251746387987342163695904992 5617606116947974932561485506921055195203
                  .empty
                  .empty)
                (.node 49195072202251746387987346424303458528 16507138939074123827273459488602873466947
                  .empty
                  .empty)))
            (.node 49195072202251746387998323880011245792 51832167788803233323648850793531699630147
              (.node 49195072202251746387998323879021136096 8680109815172683468768795706900013453379
                (.node 49195072202251746387998319687133309152 24333143760813304978359648858124687839299
                  .empty
                  .empty)
                (.node 49195072202251746387998323879021390048 1194432103117924792223207662994044555331
                  .empty
                  .empty))
              (.node 49195072202251746387998323948730718432 51832219920493469037594993750053996269635
                (.node 49195072202251746387998323947740612832 50534840824595200527824169970581672890435
                  .empty
                  .empty)
                .empty)))
          (.node 49195072202251746453703867926286182624 6638528182051321799400523437745060843587
            (.node 49195072202251746388003953447929387232 46727932285013553222186755815128963747907
              (.node 49195072202251746388003953379209914592 8616307844698918615606747329025596788803
                (.node 49195072202251746388003953378555603168 39305742190168903578460808177463211397187
                  .empty
                  .empty)
                (.node 49195072202251746388003953447274744032 43665427210911610973584488605653160955971
                  .empty
                  .empty))
              (.node 49195072202251746453703866552299301088 38561278072212497877702608228064318066755
                (.node 49195072202251746453703866552232192224 19505426312374237070501748222494272262211
                  .empty
                  .empty)
                (.node 49195072202251746453703867926285945056 22291937635188571206190757739564244275267
                  .empty
                  .empty)))
            (.node 49195072202251746453714845449723586784 50194671140325409215980777532775397986371
              (.node 49195072202251746453703872186893486304 513453689884524386940617270577372205123
                (.node 49195072202251746453703867926688835808 24333151893426259018002151470203286982723
                  .empty
                  .empty)
                (.node 49195072202251746453703872186893502688 49173826311505703152193557004332124213315
                  .empty
                  .empty))
              (.node 49195072202251746453714845724601239776 6979231083185255082186998184468849758275
                (.node 49195072202251746453714845450780551392 41028314846339778081308178882910695329859
                  .empty
                  .empty)
                .empty)))))
      (.node 49195072202251760550486086538198550752 8680217211878394224291916963353114775619
        (.node 49195072202251760527433285945596057824 7999545058277033769130094454445267030083
          (.node 49195072202251760527415830512350533856 7318980973472190279409750297864694861891
            (.node 49195072202251746453720479210519431392 45026897520684603294183946607102733193283
              (.node 49195072202251746453714849710330890464 2555126141695913778194018318221777702979
                (.node 49195072202251746453714845725591349472 24609955505399547538632541737915208831043
                  .empty
                  .empty)
                (.node 49195072202251746453720479209865021664 40836923498388272518952226880948403310659
                  .empty
                  .empty))
              (.node 49195072202251746453721605109771946208 51874732174722700996055133304068985983043
                (.node 49195072202251746453721605109771864288 7935865049297732033807125736576081072195
                  .empty
                  .empty)
                (.node 49195072202251746453721605110426257632 19505426217303851596084311064353943195715
                  .empty
                  .empty)))
            (.node 49195072202251760527433285876876347616 22972218449527200737367028422275972141123
              (.node 49195072202251760527415834429360711904 18229367435826506613657908473072044806211
                (.node 49195072202251760527415830512350537952 1874499022963811102463555518172286357571
                  .empty
                  .empty)
                (.node 49195072202251760527415834429427820768 40900726442221107687175162902197016334403
                  .empty
                  .empty))
              (.node 49195072202251760527433285945595824352 2555125837459477224170806999088306917443
                (.node 49195072202251760527433285877983881440 51555786978309205565743679714281652293699
                  .empty
                  .empty)
                .empty)))
          (.node 49195072202251760550474260604151933152 49514101242387060112500336316523877568579
            (.node 49195072202251760527434411846543087840 18548434752802174457498780159429102866499
              (.node 49195072202251760527434411777823615200 51811481981835040641264375659482656739395
                (.node 49195072202251760527433285946703354080 21951469982202191402862673261139299733571
                  .empty
                  .empty)
                (.node 49195072202251760527434411845502900448 19144089085196707229258163538623472209987
                  .empty
                  .empty))
              (.node 49195072202251760550474258955287144672 51832279998496030825658796619811482832963
                (.node 49195072202251760550474258955287140576 2831626293886193566147933309383784009795
                  .empty
                  .empty)
                (.node 49195072202251760550474260604151929056 5617698948269389589072393408203743891523
                  .empty
                  .empty)))
            (.node 49195072202251760550486082552469133536 7999652415606079237475535597564581711939
              (.node 49195072202251760550474264521162107104 21951647169326014880323191881349231349827
                (.node 49195072202251760550474264521161869536 1194007099170364261437830368891867566147
                  .empty
                  .empty)
                (.node 49195072202251760550474264521564760288 24333317987346153921794218242558585278531
                  .empty
                  .empty))
              (.node 49195072202251760550486086470586607840 51832303092316981269142293908825000972355
                (.node 49195072202251760550486086469479074016 50194665968389298677912602676425220231235
                  .empty
                  .empty)
                .empty))))
        (.node 49195072202251760621967215563215505632 6638914700128400236612643399523209580611
          (.node 49195072202251760621955392240844544224 38561195053774708269050933479541572046915
            (.node 49195072202251760550492841869625010400 46728044568432809411448482803543595028547
              (.node 49195072202251760550486086539306080480 51832280072222779796482050483281625354307
                (.node 49195072202251760550486086538198784224 1534694769481175264250663404968194674755
                  .empty
                  .empty)
                (.node 49195072202251760550492841868920031456 43665510324422905311059457753430333329475
                  .empty
                  .empty))
              (.node 49195072202251760550492841937639839968 39646024498778223832023078722161986310211
                (.node 49195072202251760550492841937639508192 51832250791824729378949516961177913069635
                  .empty
                  .empty)
                (.node 49195072202251760550492841938344483040 8616429863675403952112608150167658500163
                  .empty
                  .empty)))
            (.node 49195072202251760621955393890111985888 18888717080426240499238261737263464452163
              (.node 49195072202251760621955393889776191712 16847385709020200006634153166918201118787
                (.node 49195072202251760621955392240911653088 24949895085733835703550831132194237845571
                  .empty
                  .empty)
                (.node 49195072202251760621955393889776441568 6978698303582521726566570676366757335107
                  .empty
                  .empty))
              (.node 49195072202251760621955397806786382048 513380367706137323096926608277624590403
                (.node 49195072202251760621955397806786365664 49173748026396026642385859186021097279555
                  .empty
                  .empty)
                .empty)))
          (.node 49195072202251760621972849255342442720 24949895180811040245657849551653234413635
            (.node 49195072202251760621967215839133833440 41028202602217400215550018071726708297795
              (.node 49195072202251760621967215564323035360 19165437539591046591111236044365928861763
                (.node 49195072202251760621967215563215739104 3235628492073303149467081059044186656835
                  .empty
                  .empty)
                (.node 49195072202251760621967215838093646048 50534841147768055339539888960010807414851
                  .empty
                  .empty))
              (.node 49195072202251760621972849254637701344 7935782030860213512602390240596947570755
                (.node 49195072202251760621967219755103586528 21951169483725254339711721454956330356803
                  .empty
                  .empty)
                (.node 49195072202251760621972849254637799648 51874786120866595993184893232889001414723
                  .empty
                  .empty)))
            (.node 49195072202251944722767088191390886112 2555141354056447913290905809377316442179
              (.node 49195072202251760621973975155249268960 44686615058689889085286988494696887095363
                (.node 49195072202251760621973975154544543968 40836840497697881318742689301718136000579
                  .empty
                  .empty)
                (.node 49195072202251944722767088191390882016 2789506118018894131301130997299379834947
                  .empty
                  .empty))
              (.node 49195072202251944722767096436671129824 1874592906434334307396012755724513972291
                (.node 49195072202251944722767092519660955872 22312701631602240264649009030963821416515
                  .empty
                  .empty)
                .empty))))))
    (.node 49195072202252039240436787628283824352 2555558404449730590687746343638381170755
      (.node 49195072202251944793113885634820348128 24333098571604708343484135716526305251395
        (.node 49195072202251944727379626949737978080 41347217320760121610903241234464098029635
          (.node 49195072202251944727378774209751161056 51215440356630773580331278061140985385027
            (.node 49195072202251944722785673785083205856 24503603250528504636323692547117342134339
              (.node 49195072202251944722767940930270402784 50875123840554455238387911322731238461507
                (.node 49195072202251944722767940930270169312 40901121055118255442573188147880896041027
                  .empty
                  .empty)
                (.node 49195072202251944722767940931377699040 18208393382105972346123887133415140560963
                  .empty
                  .empty))
              (.node 49195072202251944722785673853802682592 2555058240544196262092529996928721686595
                (.node 49195072202251944722785673785134033120 23653067062311930149331218404610676953155
                  .empty
                  .empty)
                (.node 49195072202251944722785673853803174112 57298286471317020020148816601713428467779
                  .empty
                  .empty)))
            (.node 49195072202251944727378782456088373472 23652911347914473293646417358488845029443
              (.node 49195072202251944727378782455098263776 40922393607590696237363648547628139024451
                (.node 49195072202251944727378774209751165152 51811232407101179729182667606248276496451
                  .empty
                  .empty)
                (.node 49195072202251944727378782455098517728 50875241086825830800930711672655187152963
                  .empty
                  .empty))
              (.node 49195072202251944727379626948697790688 1874509734611112231327075626621549482051
                (.node 49195072202251944727379622688090233056 16868237668976959644355655059729826254915
                  .empty
                  .empty)
                .empty)))
          (.node 49195072202251944793095304300678621408 40901094528182277970861741922695153520707
            (.node 49195072202251944727396233972323719392 23653116794780278320934891370185854423107
              (.node 49195072202251944727396233903654578400 51853817678942333618130789653055922245699
                (.node 49195072202251944727396233903603751136 2555136486277495336270753423977960706115
                  .empty
                  .empty)
                (.node 49195072202251944727396233972323227872 23653116794781168085615765740396234281027
                  .empty
                  .empty))
              (.node 49195072202251944793095299972408551648 51215488750539585655335290186801564815427
                (.node 49195072202251944793095299972341442784 51789964454853849716201880374441047822403
                  .empty
                  .empty)
                (.node 49195072202251944793095304300678367456 50875123840474938138180944831988977832003
                  .empty
                  .empty)))
            (.node 49195072202251944793096152711287834848 21972416356771212400000500429117001371715
              (.node 49195072202251944793096148450680277216 7319108532081778982695918109372753055811
                (.node 49195072202251944793095304301668477152 50875123631392435481010914851432668794947
                  .empty
                  .empty)
                (.node 49195072202251944793096148451787811040 7319108532081469502408463247173673488451
                  .empty
                  .empty))
              (.node 49195072202251944793112759734913763552 23653048619343444808999142288158879715395
                (.node 49195072202251944793112759734913505504 23653116794781168085615765740396266721347
                  .empty
                  .empty)
                .empty))))
        (.node 49195072202252039240424957364910172384 39305630227152886552417403851241929379907
          (.node 49195072202251944794249069955287357664 40922376473946246745651620181717624623171
            (.node 49195072202251944794248225805285214432 7318981645327317880658787953247753867331
              (.node 49195072202251944794248221476948285664 7999544716644822090642599676419273461827
                (.node 49195072202251944793113885634870921440 51555800532266180221328185513615013646403
                  .empty
                  .empty)
                (.node 49195072202251944794248221477015394528 8255134231238835487766536758454252605507
                  .empty
                  .empty))
              (.node 49195072202251944794248229722295388384 16527991203268767620327428120576289476675
                (.node 49195072202251944794248225806275320032 7318981645327008400371333091048674299971
                  .empty
                  .empty)
                (.node 49195072202251944794249069955287124192 50875241086746893989543297950617386094659
                  .empty
                  .empty)))
            (.node 49195072202251944794266807070707718368 19080321596332317846821039934831715291203
              (.node 49195072202251944794265681170800875744 24333123005571478440307803427352460136515
                (.node 49195072202251944794249069956394653920 50875235914811981953845339765399303229507
                  .empty
                  .empty)
                (.node 49195072202251944794265681170801133792 2555541525602754421706005886791984615491
                  .empty
                  .empty))
              (.node 49195072202252039240424957364909934816 24630870097387558583940550260376167649347
                (.node 49195072202251944794266807070758291680 23653162754800537558090845710671495106627
                  .empty
                  .empty)
                .empty)))
          (.node 49195072202252039240425804470302550240 1194012575657136622289667387024623145027
            (.node 49195072202252039240424961693582559456 19569259666828437407882135048124327202883
              (.node 49195072202252039240424960044315453664 22972265788744609468973122981821051637827
                (.node 49195072202252039240424957365312825568 51853615105484665604007937831986876518467
                  .empty
                  .empty)
                (.node 49195072202252039240424960045372418272 24630894078881804164030453880531305173059
                  .empty
                  .empty))
              (.node 49195072202252039240424961694237206752 24333392984724131090267714961853966782531
                (.node 49195072202252039240424961693582895328 6638792987918506737298693530704510259267
                  .empty
                  .empty)
                (.node 49195072202252039240425804469195016416 50194672689705514177539647069831238455363
                  .empty
                  .empty)))
            (.node 49195072202252039240436783642553915616 8680217231211352235862569377117476425795
              (.node 49195072202252039240425810104192108768 51555771401655386976614113261453730451523
                (.node 49195072202252039240425810104192010464 18888875117792512641510216945245308915779
                  .empty
                  .empty)
                (.node 49195072202252039240425810104896751840 3235867660821277544437645211840070946883
                  .empty
                  .empty))
              (.node 49195072202252039240436787628283566304 18888688211900733066177385857257038745667
                (.node 49195072202252039240436783642604742880 51215788240519915584997629824589275205699
                  .empty
                  .empty)
                .empty)))))
      (.node 49195072202252058129891737322870286560 45027148927490841057842545424702705766467
        (.node 49195072202252039241589705147160762592 40943849541171353391916147930137760960579
          (.node 49195072202252039241577883198189406432 43708024587429611943635339272645593337923
            (.node 49195072202252039241577878869516781792 40943758351457722389053818347484142964803
              (.node 49195072202252039240443543027724781792 51555720780723628249651439523204676259907
                (.node 49195072202252039240443543027724622048 40964579360210715605457813972925452259395
                  .empty
                  .empty)
                (.node 49195072202252039240443543027775113440 16847170531983887462334163563527901679683
                  .empty
                  .empty))
              (.node 49195072202252039241577878869919668448 50535173132115291939750244772879605502019
                (.node 49195072202252039241577878869517015264 57277199905648640178249028333254041735235
                  .empty
                  .empty)
                (.node 49195072202252039241577881549979261152 55639191939967795600434157941264951087171
                  .empty
                  .empty)))
            (.node 49195072202252039241578725973801863392 2874140556893515447811524941169295691843
              (.node 49195072202252039241577887115199580384 44048208304513190046036770966199944155203
                (.node 49195072202252039241577883198844049632 45027034792034038592619624863063064711235
                  .empty
                  .empty)
                (.node 49195072202252039241577887115853990112 45027102967550969320905168927243420897347
                  .empty
                  .empty))
              (.node 49195072202252039241578725974909393120 24503587734554888292981786941345972424771
                (.node 49195072202252039241578725973802096864 8318559777785348395127935129457324527683
                  .empty
                  .empty)
                .empty)))
          (.node 49195072202252058129890888843491027168 6638747555642818156169333977914654396483
            (.node 49195072202252039241596464463611992288 25013995613080148419119617963276013473859
              (.node 49195072202252039241589709064170936544 8276121535271703101795925915982861766723
                (.node 49195072202252039241589705147161254112 24610160952265352565926563340697057955907
                  .empty
                  .empty)
                (.node 49195072202252039241589709064171194592 24610092776754242651633692119475258134595
                  .empty
                  .empty))
              (.node 49195072202252039241596464463662483680 44920529749834664891449825812540862828611
                (.node 49195072202252039241596464463612152032 16507140643435810364557908827809583796291
                  .empty
                  .empty)
                (.node 49195072202252058129890888843490773216 1534543483147035474785697090911449976899
                  .empty
                  .empty)))
            (.node 49195072202252058129890891523886164192 24695005232875069939083271799374431457347
              (.node 49195072202252058129890891522896054496 2874067445145147359942428047935170482243
                (.node 49195072202252058129890888843826571488 21887766280788375989660678127129008148547
                  .empty
                  .empty)
                (.node 49195072202252058129890891522896308448 8318667135114681644184932095214799097923
                  .empty
                  .empty))
              (.node 49195072202252058129891737322165307616 43707951475680953496636906233636826976323
                (.node 49195072202252058129891735948816296160 55979405871503449485518177708474763382851
                  .empty
                  .empty)
                .empty))))
        (.node 49195072202252058131043818593780435168 24333392949230049681498441639489746047043
          (.node 49195072202252058129908348606398793952 45111947248154556253684690065154186219587
            (.node 49195072202252058129902714846307690720 24610111219797004394320728663922265100355
              (.node 49195072202252058129891741583477590240 45027053235082331029239800409365357334595
                (.node 49195072202252058129891741582772865248 44048315661842233090917081428099406565443
                  .empty
                  .empty)
                (.node 49195072202252058129902714846256863456 21951485498398636953279412159899601539139
                  .empty
                  .empty))
              (.node 49195072202252058129902719106914994400 24610206912211335400723233286530034831427
                (.node 49195072202252058129902719106864421088 16847218563265106375627485811891323867203
                  .empty
                  .empty)
                (.node 49195072202252058129908348606398634208 21951486837438453504123272141091656241219
                  .empty
                  .empty)))
            (.node 49195072202252058131043810348433414368 51853600940757168138487350773307437879363
              (.node 49195072202252058131043810348097620192 19186410850422220692618329970285322833987
                (.node 49195072202252058129908348606449125600 21951673136520499553973967168282838503491
                  .empty
                  .empty)
                (.node 49195072202252058131043810348097870048 39645805083279850523683559664816413020227
                  .empty
                  .empty))
              (.node 49195072202252058131043813028493007072 1534216657468688713713679643758561464387
                (.node 49195072202252058131043813027502901472 50534867226107756408199558545388094099523
                  .empty
                  .empty)
                .empty)))
          (.node 49195072202252058131055636350863710432 8680229157268199196329963609088208408643
            (.node 49195072202252058131044657453423139040 19186464190704657674133416137204799967299
              (.node 49195072202252058131043818594434828512 3235877433139464570516983601343739596867
                (.node 49195072202252058131043818593780517088 51555717455437215577128455444587866034243
                  .empty
                  .empty)
                (.node 49195072202252058131044657452382951648 17868030208871805979482971576487156715587
                  .empty
                  .empty))
              (.node 49195072202252058131044658826772486368 6979075373854513626919122511708299530307
                (.node 49195072202252058131044658826772154592 25013689707044737106008629900361173569603
                  .empty
                  .empty)
                (.node 49195072202252058131044658827477129440 18888875037930389456075079216903846170691
                  .empty
                  .empty)))
            (.node 49195072202252058131061270042286004448 40964565118156241321838546920188617560131
              (.node 49195072202252058131055640542751791328 24333098571841464375996154084013006458947
                (.node 49195072202252058131055636350864201952 56660257032894601987015800638837142720579
                  .empty
                  .empty)
                (.node 49195072202252058131055640542802364640 2555655720639431424675421626102265745475
                  .empty
                  .empty))
              (.node 49195072202252058131061270042336495840 57000335967727282585483796357634104299587
                (.node 49195072202252058131061270042286164192 38625206927543680302798317600690363568195
                  .empty
                  .empty)
                .empty)))))))
  (.node 50523975679483202168943838935730624736 41347329602912017483510517660326947786819
    (.node 50523975679482999178678308263839668448 3235706701123653503385388156954335121475
      (.node 50523975679482999084145504271248922848 7999652472650644028459576743012224536643
        (.node 50523975679482999040334487028106799328 40921864054529993985865186675459953397827
          (.node 50523975679482999040333361128199719136 25013995936331095966510376431969822183491
            (.node 50523975679482999040327731629001287904 16506967267892635797436946692333768937539
              (.node 50523975679482999040327727711991109856 50535173455385730086936458476495328907331
                (.node 50523975679482999040327727437180315872 1194432427631818054910522717938182656067
                  .empty
                  .empty)
                (.node 50523975679482999040327727711991113952 51853469718994155599770750045434724618307
                  .empty
                  .empty))
              (.node 50523975679482999040327731697720760544 50194890765209537663383797183385009524803
                (.node 50523975679482999040327731629068396768 6979075373854416839062847607209288929347
                  .empty
                  .empty)
                (.node 50523975679482999040327731697787869408 51853518188887727286119113292045737922627
                  .empty
                  .empty)))
            (.node 50523975679482999040333361196919429344 23992850927530103263461919219848961986627
              (.node 50523975679482999040333361128602609888 28587075341484763087147508637127941427267
                (.node 50523975679482999040333361128199956704 19569477742344616692972370257349562208323
                  .empty
                  .empty)
                (.node 50523975679482999040333361196919195872 40900708918197862155096444427446011433027
                  .empty
                  .empty))
              (.node 50523975679482999040334487028106545376 18548381526682567872313926696746171371587
                (.node 50523975679482999040333361197322082528 2555224067703524280721301310410209759299
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679482999084128052755013576928 23673836304259900263821891362437445259331
            (.node 50523975679482999040334487097161816288 23482839837700757030299233102731827875907
              (.node 50523975679482999040334487096826022112 18889079256442762888768755418909063123011
                (.node 50523975679482999040334487028442343648 16506801116532323497366051329129638400067
                  .empty
                  .empty)
                (.node 50523975679482999040334487096826271968 24333626562103053876950425805698823753795
                  .empty
                  .empty))
              (.node 50523975679482999084128048563125496032 1874582098445877716664340546600365723715
                (.node 50523975679482999084128048563125491936 7319098123402391028416847557674934734915
                  .empty
                  .empty)
                (.node 50523975679482999084128052754946468064 40921911013403949121989162071368776683587
                  .empty
                  .empty)))
            (.node 50523975679482999084145504202529196256 17868007284604667510233959823904998690883
              (.node 50523975679482999084144378371342080224 24567339307998854514550384194949677977667
                (.node 50523975679482999084144378303662794976 51790248408350596854847896005837259542595
                  .empty
                  .empty)
                (.node 50523975679482999084144378372382267616 23992864679008838954241619611576109699139
                  .empty
                  .empty))
              (.node 50523975679482999084145504271248672992 2555052820784904153421077473564760805443
                (.node 50523975679482999084145504203502528736 51555718829413246780845656915223186051139
                  .empty
                  .empty)
                .empty))))
        (.node 50523975679482999111814494413186599136 43665427267955887983854811673004805197891
          (.node 50523975679482999111798168865510795488 18888800136893567452843856174684483686467
            (.node 50523975679482999111798164673287166176 5617606135962733935984926529371603275843
              (.node 50523975679482999111798163299233175776 2831543237418885955371814527622961434691
                (.node 50523975679482999084145504272222001376 25014020046491586351555748737083882147907
                  .empty
                  .empty)
                (.node 50523975679482999111798163299233179872 51832167735279665793963003017514776072259
                  .empty
                  .empty))
              (.node 50523975679482999111798168865174997216 1534211257119890386872011230743959244867
                (.node 50523975679482999111798164673287170272 49513993826666880637420394643035363807299
                  .empty
                  .empty)
                (.node 50523975679482999111798168865175251168 16507139034147918844390664600855613870147
                  .empty
                  .empty)))
            (.node 50523975679482999111808864982371944672 8680109796157924465345354684449465372739
              (.node 50523975679482999111808864913652467936 50534840919668995544941375082834413293635
                (.node 50523975679482999111808860721764636896 7999545020246918412443672931699764826179
                  .empty
                  .empty)
                (.node 50523975679482999111808864914625800416 51832220015567264054712198862306736672835
                  .empty
                  .empty))
              (.node 50523975679482999111808864983345273056 51832167788803233323648850793531699630147
                (.node 50523975679482999111808864982372194528 1194432198191719809340412775246784958531
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679482999178667611940484290784 6638528220080839806247405482646157004867
            (.node 50523975679482999111814494482543941856 8616307844698918615606747329025596788803
              (.node 50523975679482999111814494481906075872 51832196941948003237908360129043251662915
                (.node 50523975679482999111814494413824469216 46727932285013553222186755815128963747907
                  .empty
                  .empty)
                (.node 50523975679482999111814494481906407648 39305742152139385571613926132562115235907
                  .empty
                  .empty))
              (.node 50523975679482999178667610566497409248 38561278129256774887972931295415962308675
                (.node 50523975679482999178667610566430300384 19505426217300442053384543110241531859011
                  .empty
                  .empty)
                (.node 50523975679482999178667611940484057312 22291937654203330214041417339705084743747
                  .empty
                  .empty)))
            (.node 50523975679482999178678307988961761504 50194671064266373202287013459465880080451
              (.node 50523975679482999178667616132372121824 513453708899283394791276870718212673603
                (.node 50523975679482999178667611940886943968 24333151874411500014578710447752738902083
                  .empty
                  .empty)
                (.node 50523975679482999178667616132372138208 49173826235446667142927011492220224278595
                  .empty
                  .empty))
              (.node 50523975679482999178678308263839418592 6979231140229532092457321268313168416835
                (.node 50523975679482999178678307990001948896 41028314884369296088155060944304465907779
                  .empty
                  .empty)
                .empty)))))
      (.node 50523975679483022719029593244491589856 51832280072222779796482050483281625354307
        (.node 50523975679483022695976792719484029152 22972218335438646716826382287572683657283
          (.node 50523975679483022695959055811278805216 1874499080008088112733878585523930599491
            (.node 50523975679482999178683941681021356256 45026897425610808281493960072540285177923
              (.node 50523975679482999178678312180849592544 2555125837459769723418961959013008412739
                (.node 50523975679482999178678308264812746976 24609955410325752521515336642155142844483
                  .empty
                  .empty)
                (.node 50523975679482999178683941680383723744 40836923574447308532645990970750595633219
                  .empty
                  .empty))
              (.node 50523975679482999178685067580290648288 51874732250781737009748897393871178305603
                (.node 50523975679482999178685067580290566368 7935865106342009044077448803927725314115
                  .empty
                  .empty)
                (.node 50523975679482999178685067580928182496 19505426312377646595492641865845514047555
                  .empty
                  .empty)))
            (.node 50523975679483022695976792650764552416 2555125742385682207053601886835566514243
              (.node 50523975679483022695959059797008455904 18229367340752711596540703360819304403011
                (.node 50523975679483022695959055811278809312 7318980935442672272562868252963598700611
                  .empty
                  .empty)
                (.node 50523975679483022695959059797075564768 40900726518280143700868926991999208656963
                  .empty
                  .empty))
              (.node 50523975679483022695976792651888863456 21951469887128396385745468148886559330371
                (.node 50523975679483022695976792650764789984 7999545020247515762283212409544170868803
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679483022719017485903080204512 5617698929254630585648952385753195810883
            (.node 50523975679483022695977918620448069856 51811481886761245624147170547229916336195
              (.node 50523975679483022695977918550671632608 19144089161255743242951927628425664532547
                (.node 50523975679483022695976792720608336096 51555786902250169552049915624479459971139
                  .empty
                  .empty)
                (.node 50523975679483022695977918551728597216 18548434714772656450651898114528006705219
                  .empty
                  .empty))
              (.node 50523975679483022719017484254215416032 2831626255856675559301051264482687848515
                (.node 50523975679483022719017484254215411936 51832280074555066839352560709613675155523
                  .empty
                  .empty)
                (.node 50523975679483022719017485903080200416 49514101261401819115923777338974425649219
                  .empty
                  .empty)))
            (.node 50523975679483022719029589326357342432 18888708966828335609624679492326921408579
              (.node 50523975679483022719017489888809851104 21951647074252219863205986769096490946627
                (.node 50523975679483022719017489888809617632 1194006985081810258606058544949748633667
                  .empty
                  .empty)
                (.node 50523975679483022719017489889212504288 24333318044390430932064541309910229520451
                  .empty
                  .empty))
              (.node 50523975679483022719029593243367516384 1534694674407380247133458292715454271555
                (.node 50523975679483022719029593243367278816 8680217230893153227715357985803662856259
                  .empty
                  .empty)
                .empty))))
        (.node 50523975679483022789357800832496863456 6638914662098882229765761338129439002691
          (.node 50523975679483022789345696035165972704 38561195015745190262204051434640475885635
            (.node 50523975679483022719036348642808572128 39646024555822500842293401789513630552131
              (.node 50523975679483022719029593313211062496 51832302997243186252025088796572260569155
                (.node 50523975679483022719029593312086755552 50194665873315503660795397564172479828035
                  .empty
                  .empty)
                (.node 50523975679483022719036348642808236256 51832250867883765392643281050980105392195
                  .empty
                  .empty))
              (.node 50523975679483022719036348711527712992 43665510286393387304212575708529237168195
                (.node 50523975679483022719036348643529992416 8616429863675403952112608150167658500163
                  .empty
                  .empty)
                (.node 50523975679483022719036348712249465056 46728044568432809411448482803543595028547
                  .empty
                  .empty)))
            (.node 50523975679483022789345697684433414368 18888717099440999502661702759714012532803
              (.node 50523975679483022789345697684097616096 16847385690005440998783493566777360650307
                (.node 50523975679483022789345696035233081568 24949895180807630720668036244446978248771
                  .empty
                  .empty)
                (.node 50523975679483022789345697684097870048 6978698265553003719719688631465661173827
                  .empty
                  .empty))
              (.node 50523975679483022789345701669827283168 513380348691378315246267008136784121923
                (.node 50523975679483022789345701669827266784 49173748102455062651652404698132997214275
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679483022789363434593360054496 24949895085737245246249518750161663561795
            (.node 50523975679483022789357801108431972576 41028202583202641212126577032783485800515
              (.node 50523975679483022789357800833621174496 19165437634664841608228441140125994848323
                (.node 50523975679483022789357800832497101024 3235628568132339163160845132353704562755
                  .empty
                  .empty)
                (.node 50523975679483022789357801107375007968 50534841223827091353233653033320325320771
                  .empty
                  .empty))
              (.node 50523975679483022789363434592638535904 7935781992830695505755508195695851409475
                (.node 50523975679483022789357805093104421088 21951169464710495336288280432505782276163
                  .empty
                  .empty)
                (.node 50523975679483022789363434592638634208 51874786044807559979491129143086809092163
                  .empty
                  .empty)))
            (.node 50523975679483202168943830689393420512 2789506022945099114183925885046637465667
              (.node 50523975679483022789364560493266880736 44686615153763684097976975029259335110723
                (.node 50523975679483022789364560492545378528 40836840421638845305048925211915943678019
                  .empty
                  .empty)
                (.node 50523975679483202168943830689393416416 2555141316026929906444023764476221263939
                  .empty
                  .empty))
              (.node 50523975679483202168943838934690437344 1874592811360539290278807643471774552131
                (.node 50523975679483202168943834948960786656 22312701669631758271495891075864918560835
                  .empty
                  .empty)
                .empty))))))
    (.node 50523975679483296686620566931967772896 16507140662450569367981349850260131876931
      (.node 50523975679483202239290909539063343328 19080321615347076850244480957282263371843
        (.node 50523975679483202173556932260254984416 41347217301745362607479800212013548965955
          (.node 50523975679483202173555516707753695456 51811232331042143715488903516446085156931
            (.node 50523975679483202168962697689326201056 2555058297588473272362853064280363962435
              (.node 50523975679483202168945246240770631904 50875123935628250255505116434983977881667
                (.node 50523975679483202168945246240770394336 40901121112162532452843511215232539299907
                  .empty
                  .empty)
                (.node 50523975679483202168945246241894705376 18208393477179767363241092245667879981123
                  .empty
                  .empty))
              (.node 50523975679483202168962697758045677792 24503603212498986629476810502216246956099
                (.node 50523975679483202168962697689326692576 51853769001159594276855313755763348017219
                  .empty
                  .empty)
                (.node 50523975679483202168962697758130051296 23653067119356207159601541471962320212035
                  .empty
                  .empty)))
            (.node 50523975679483202173555524954090903776 23652911252840678276529212246236105609283
              (.node 50523975679483202173555524953117575392 40922393569561178230516766502727043846211
                (.node 50523975679483202173555516707753699552 51215440280571737566637513971338794045507
                  .empty
                  .empty)
                (.node 50523975679483202173555524953117825248 50875240991752035783813506560402447732803
                  .empty
                  .empty))
              (.node 50523975679483202173556932259198019808 1874509829684907248444280738874288902211
                (.node 50523975679483202173556928067309938912 16868237630947441637508773014828729110595
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679483202239272046730951534816 7318981645327008400371333091048674299971
            (.node 50523975679483202173573257876650596576 57298330281321454485023390751665695035459
              (.node 50523975679483202173573257807847237856 23653116794780278320934891370185855406147
                (.node 50523975679483202173573257807846746336 23653116794781168085615765740396235264067
                  .empty
                  .empty)
                (.node 50523975679483202173573257876566223072 2555136448247977329423871379076867493955
                  .empty
                  .empty))
              (.node 50523975679483202239272042470411086048 8255134250253594491189977780904800686147
                (.node 50523975679483202239272042470343977184 7999544735659581094066040698869821542467
                  .empty
                  .empty)
                (.node 50523975679483202239272046729978202336 7318981645327317880658787953247753867331
                  .empty
                  .empty)))
            (.node 50523975679483202239273453831024290016 50875235914811981953845339765399303229507
              (.node 50523975679483202239273453829899978976 50875240991673098972426092838364645691459
                (.node 50523975679483202239272050715707853024 16527991298342562637444633232829029879875
                  .empty
                  .empty)
                (.node 50523975679483202239273453829900216544 40922376454931487742228179159267076542531
                  .empty
                  .empty))
              (.node 50523975679483202239289783639156754656 51555688248767386318724389987478023704643
                (.node 50523975679483202239289783639156500704 24333122910497683423190598315099719733315
                  .empty
                  .empty)
                .empty))))
        (.node 50523975679483296686601699862912706784 57277200000722435195366233445506782138435
          (.node 50523975679483202240426375335631132896 7319108532081469502408463247173673488451
            (.node 50523975679483202240424968234585049312 50875123935548733155298149944241718235203
              (.node 50523975679483202240424963974950820064 51789964359780054699084675262188307419203
                (.node 50523975679483202239290909539147466976 23653162849874332575208050822924235509827
                  .empty
                  .empty)
                (.node 50523975679483202240424963975017928928 51215488750539585655335290186801564815427
                  .empty
                  .empty))
              (.node 50523975679483202240424968235558377696 50875123631392435481010914851432668794947
                (.node 50523975679483202240424968234585299168 40901094547197036974285182945145701601347
                  .empty
                  .empty)
                (.node 50523975679483202240426375334506825952 7319108532081778982695918109372753055811
                  .empty
                  .empty)))
            (.node 50523975679483202240443830974950713568 24333098666678503360601340828779045654595
              (.node 50523975679483202240442705075043870944 23653116794781168085615765740396266721347
                (.node 50523975679483202240426379526394906848 21972416261697417382883295316864260968515
                  .empty
                  .empty)
                (.node 50523975679483202240442705075044124896 23653048524269649791881937175906139312195
                  .empty
                  .empty))
              (.node 50523975679483296686601699862912469216 40943758313428204386634154880273339191363
                (.node 50523975679483202240443830975034837216 2555556453535450796291766466122801680451
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679483296686603109848414955744 8318559739755830388281053084556228366403
            (.node 50523975679483296686601704123520264416 45027034696960243575502419750810324308035
              (.node 50523975679483296686601702474655475936 55639191977997313607281039986166047248451
                (.node 50523975679483296686601699863315359968 50535173227189086956867449885132345905219
                  .empty
                  .empty)
                (.node 50523975679483296686601704122882394336 43708024492355816926518134160392852934723
                  .empty
                  .empty))
              (.node 50523975679483296686601708109249677536 45027102967550969325332387504933713285187
                (.node 50523975679483296686601708108612045024 44048208266483672039189888921298847993923
                  .empty
                  .empty)
                (.node 50523975679483296686603109848414718176 2874140461819720430694319828916555288643
                  .empty
                  .empty)))
            (.node 50523975679483296686613811532526561504 8276121516256944098372484893532313686083
              (.node 50523975679483296686613807546796910816 40943849503141835385069265901729339215939
                (.node 50523975679483296686603109849539029216 24503587639481093275864581829093232021571
                  .empty
                  .empty)
                (.node 50523975679483296686613807546797402336 24610160952265352565926563357189732372547
                  .empty
                  .empty))
              (.node 50523975679483296686620566931967617248 25013995708153943436236823075528753877059
                (.node 50523975679483296686613811532526815456 24610092681680447634516487007222517731395
                  .empty
                  .empty)
                .empty)))))
      (.node 50523975679483315576069041326995810528 17868030284930841993176735666289349038147
        (.node 50523975679483296687766729051403757792 8680217231211352235862569426595499675715
          (.node 50523975679483296687754625627489573088 6638793006933265740722134553155058339907
            (.node 50523975679483296687754621367922202848 51853615219573219624548583966690165002307
              (.node 50523975679483296687754621367519316192 24630869983299004589963215591814633492547
                (.node 50523975679483296686620566932051658976 44920529654760869874332620700288122425411
                  .empty
                  .empty)
                (.node 50523975679483296687754621367519549664 39305630132079091535300198738989188976707
                  .empty
                  .empty))
              (.node 50523975679483296687754623979262318816 24630894116911322170877335925432401334339
                (.node 50523975679483296687754623978222131424 22972265712685573455279358892018859315267
                  .empty
                  .empty)
                (.node 50523975679483296687754625627489241312 19569259780916991428422781182827615686723
                  .empty
                  .empty)))
            (.node 50523975679483296687756036919299082464 18888875098777753638086775922794760835139
              (.node 50523975679483296687756031353021565152 50194672803794068198080293204534526939203
                (.node 50523975679483296687754625628127107296 24333392908665095076573950872051774459971
                  .empty
                  .empty)
                (.node 50523975679483296687756031354145872096 1194012499598100608595903297222430822467
                  .empty
                  .empty))
              (.node 50523975679483296687756036920020601056 3235867717865554563562405434572299964483
                (.node 50523975679483296687756036919299180768 51555771325596350962920349171651538128963
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679483315576067631341493561568 39645805178353645540800764777069153423427
            (.node 50523975679483296687773488367854987488 40964579417254992615728137040277096501315
              (.node 50523975679483296687766732968413931744 18888688116826938049060180745004298342467
                (.node 50523975679483296687766729051488131296 56660300842899036451890230972677068296259
                  .empty
                  .empty)
                (.node 50523975679483296687766732968414185696 2555641137666154486079635025973080035395
                  .empty
                  .empty))
              (.node 50523975679483296687773488367939029216 16847170512969128458910722541077353599043
                (.node 50523975679483296687773488367855143136 57000238307925331003215265436506398986307
                  .empty
                  .empty)
                (.node 50523975679483315576067631341493307616 19186410964510774686595664638846856990787
                  .empty
                  .empty)))
            (.node 50523975679483315576067639587192899808 24333392987259567688345323684390842208323
              (.node 50523975679483315576067633952195889376 50534867112019202387658912410684805615683
                (.node 50523975679483315576067631341829105888 51853600826668614117946704638604149395523
                  .empty
                  .empty)
                (.node 50523975679483315576067633953169221856 1534216733527724727407443733560753786947
                  .empty
                  .empty))
              (.node 50523975679483315576067639587830515936 3235877395109946554815664401062058659907
                (.node 50523975679483315576067639587192981728 51555717531496251590822219534390058356803
                  .empty
                  .empty)
                .empty))))
        (.node 50523975679483315577220555456802736352 2874067540218942377059633160187910885443
          (.node 50523975679483315576079743011191539936 2555577874216071409107875713558423605315
            (.node 50523975679483315576069042702106765536 18888875113989425469768843306706038493251
              (.node 50523975679483315576069042701385009376 25013689592956183085467983765657885085763
                (.node 50523975679483315576069041328052775136 19186464152675139667286534092303703806019
                  .empty
                  .empty)
                (.node 50523975679483315576069042701385345248 6979075354839754623495681489257751449667
                  .empty
                  .empty))
              (.node 50523975679483315576079738750500350176 51215739562737176243722297759901715402819
                (.node 50523975679483315576079738750499858656 8680229214312476206600286593976480567363
                  .empty
                  .empty)
                (.node 50523975679483315576079743011107416288 24333098666915259393113359196265746862147
                  .empty
                  .empty)))
            (.node 50523975679483315577220552846100154592 1534543445117517472366033623700646203459
              (.node 50523975679483315576085372510641785056 38625206965573198309645199645591459729475
                (.node 50523975679483315576085372510641629408 40964565080126723314991664875287521398851
                  .empty
                  .empty)
                (.node 50523975679483315576085372510725671136 51555823327318643711744313214123238297667
                  .empty
                  .empty))
              (.node 50523975679483315577220552846435948768 21887766242758857982813796082227911987267
                (.node 50523975679483315577220552846100404448 6638747574657577159592775000365202477123
                  .empty
                  .empty)
                .empty)))
          (.node 50523975679483315577232660255106705632 21951485460369118946432530131491179794499
            (.node 50523975679483315577221964205991856352 43707951570754748513754111345889567379523
              (.node 50523975679483315577220555457776064736 24695005327948864956200476911627171860547
                (.node 50523975679483315577220555456802986208 8318667192158958654455255162566443339843
                  .empty
                  .empty)
                (.node 50523975679483315577221962832659618016 55979405833473931478671295663573667221571
                  .empty
                  .empty))
              (.node 50523975679483315577221968397879937248 44048315718886510101187404495451050807363
                (.node 50523975679483315577221964206713608416 45027149022564636074959750536955446169667
                  .empty
                  .empty)
                (.node 50523975679483315577221968398601439456 45027053292126608035082904899026709188675
                  .empty
                  .empty)))
            (.node 50523975679483315577238293946528999648 25013995936331051477353927985729340772419
              (.node 50523975679483315577232664446994786528 16847218582279865379050926834341871947843
                (.node 50523975679483315577232660255191079136 24610111276841281404591051714781234925635
                  .empty
                  .empty)
                (.node 50523975679483315577232664447078910176 24610207007285130417840438398782775234627
                  .empty
                  .empty))
              (.node 50523975679483315577238293946613041376 21951673117505740550550526145832290422851
                (.node 50523975679483315577238293946529155296 45111947343228351270801895177406926622787
                  .empty
                  .empty)
                .empty)))))))

private def init3_47 : SearchState := ⟨[(4, 5), (3, 5), (2, 5), (0, 5), (1, 5), (1, 2), (0, 2), (0, 3), (1, 3), (2, 6), (3, 6), (1, 7), (0, 7)], 8, 0, 0, 65716525762328558622, 35185515307554, [2272, 156, 83]⟩

private def cached3_47 : List (Nat × Nat × Nat × Nat × Nat × List Nat) := [
  (5, 3, 57, 65716349221992792080, 36353750680629, [521, 1029, 38]),
  (5, 3, 57, 65392090667297406992, 53877217248309, [2057, 1029, 38]),
  (5, 3, 57, 65536065117884907536, 53877217248309, [1033, 2053, 38]),
  (5, 3, 61, 65715364059574304784, 36353750680629, [521, 1057, 38]),
  (5, 3, 61, 65391105504878919696, 53877217248309, [2057, 1057, 38]),
  (5, 3, 57, 65715364334452211728, 36353750680629, [517, 1057, 38]),
  (4, 2, 56, 65715364332036292624, 36358045647925, [265, 517, 1057, 38]),
  (4, 2, 56, 65391105161281536016, 53945936725045, [2057, 517, 1057, 38]),
  (5, 3, 57, 65535220692954775568, 53877217248309, [2053, 1057, 38]),
  (4, 2, 56, 65535220074479484944, 53945936725045, [521, 2053, 1057, 38]),
  (4, 3, 53, 65716314310082691072, 36358045648197, [265, 517, 1030, 42]),
  (4, 3, 53, 65715997653149810688, 37453262308677, [1033, 517, 1030, 42]),
  (4, 3, 53, 65392055139327934464, 53945936725317, [2057, 517, 1030, 42]),
  (4, 3, 53, 65536170052525883392, 53945936725317, [521, 2053, 1030, 42]),
  (4, 3, 53, 65535854011652374528, 54976728876357, [1033, 2053, 1030, 42]),
  (4, 3, 53, 65500176439879008256, 53945936725317, [521, 1029, 2054, 42]),
  (4, 3, 54, 65715364332036292608, 36358045648197, [265, 517, 1057, 42]),
  (4, 3, 54, 65391105161281536000, 53945936725317, [2057, 517, 1057, 42]),
  (4, 3, 54, 65535220074479484928, 53945936725317, [521, 2053, 1057, 42]),
  (4, 3, 53, 65715364263316815872, 36358045648197, [265, 518, 1057, 42]),
  (4, 3, 53, 65715363647257444352, 36422470157637, [521, 518, 1057, 42]),
  (4, 3, 53, 65391105092562059264, 53945936725317, [2057, 518, 1057, 42]),
  (4, 3, 61, 65715364264390557696, 36358045648197, [261, 518, 1057, 42]),
  (3, 2, 52, 65715363645915267072, 36426765124933, [521, 261, 518, 1057, 42]),
  (3, 2, 52, 65391105091219881984, 53950231692613, [2057, 261, 518, 1057, 42]),
  (4, 3, 53, 65715152953341771776, 37453262308677, [521, 1030, 1057, 42]),
  (4, 3, 53, 65390894398646386688, 54976728876357, [2057, 1030, 1057, 42]),
  (4, 3, 61, 65715153228219678720, 37453262308677, [517, 1030, 1057, 42]),
  (3, 2, 52, 65715153225803759616, 37457557275973, [265, 517, 1030, 1057, 42]),
  (3, 2, 52, 65390894055049003008, 55045448353093, [2057, 517, 1030, 1057, 42]),
  (4, 3, 53, 65499191277460520960, 53945936725317, [521, 2054, 1057, 42]),
  (6, 3, 63, 65716525762328526848, 35185518527556, [37, 42]),
  (5, 2, 54, 65716209102979727360, 36285030155332, [1033, 37, 42]),
  (5, 2, 54, 65392266589157851136, 52777704571972, [2057, 37, 42]),
  (5, 2, 57, 65716314656095993856, 36285030155332, [1030, 37, 42]),
  (4, 1, 48, 65716314037620703232, 36353749632068, [521, 1030, 37, 42]),
  (4, 1, 48, 65715997996747194368, 37384541783108, [1033, 1030, 37, 42]),
  (4, 1, 48, 65392055482925318144, 53877216199748, [2057, 1030, 37, 42]),
  (5, 2, 57, 65500352980214743040, 52777704571972, [2054, 37, 42]),
  (4, 1, 48, 65500036320865943552, 53877216199748, [1033, 2054, 37, 42]),
  (4, 3, 55, 65715258778920026112, 36358045648197, [265, 517, 1060, 42]),
  (4, 3, 55, 65714942121987145728, 37453262308677, [1033, 517, 1060, 42]),
  (4, 3, 55, 65390999608165269504, 53945936725317, [2057, 517, 1060, 42]),
  (4, 3, 55, 65535114521363218432, 53945936725317, [521, 2053, 1060, 42]),
  (4, 3, 55, 65534798480489709568, 54976728876357, [1033, 2053, 1060, 42]),
  (4, 3, 53, 65715258710200549376, 36358045648197, [265, 518, 1060, 42]),
  (4, 3, 53, 65715258094141177856, 36422470157637, [521, 518, 1060, 42]),
  (4, 3, 53, 65714942053267668992, 37453262308677, [1033, 518, 1060, 42]),
  (4, 3, 53, 65390999539445792768, 53945936725317, [2057, 518, 1060, 42]),
  (4, 3, 57, 65715258711274291200, 36358045648197, [261, 518, 1060, 42]),
  (3, 2, 49, 65715258092799000576, 36426765124933, [521, 261, 518, 1060, 42]),
  (3, 2, 49, 65714942051925491712, 37457557275973, [1033, 261, 518, 1060, 42]),
  (3, 2, 49, 65390999538103615488, 53950231692613, [2057, 261, 518, 1060, 42]),
  (4, 3, 53, 65499085724344254464, 53945936725317, [521, 2054, 1060, 42]),
  (4, 3, 53, 65498769683470745600, 54976728876357, [1033, 2054, 1060, 42]),
  (4, 3, 55, 65715256854774677504, 36358045648197, [265, 545, 1060, 42]),
  (4, 3, 55, 65714940197841797120, 37453262308677, [1033, 545, 1060, 42]),
  (4, 3, 55, 65390997684019920896, 53945936725317, [2057, 545, 1060, 42]),
  (4, 3, 63, 65715256855848419328, 36358045648197, [261, 545, 1060, 42]),
  (3, 2, 54, 65714940196499619840, 37457557275973, [1033, 261, 545, 1060, 42]),
  (3, 2, 54, 65390997682677743616, 53950231692613, [2057, 261, 545, 1060, 42]),
  (4, 3, 61, 65715256855579983872, 36358045648197, [262, 545, 1060, 42]),
  (3, 2, 53, 65715256853164064768, 36362340615493, [265, 262, 545, 1060, 42]),
  (3, 2, 53, 65714940196231184384, 37457557275973, [1033, 262, 545, 1060, 42]),
  (3, 2, 53, 65390997682409308160, 53950231692613, [2057, 262, 545, 1060, 42]),
  (4, 3, 61, 65715256444873736192, 36422470157637, [518, 545, 1060, 42]),
  (3, 2, 53, 65715256442457817088, 36426765124933, [265, 518, 545, 1060, 42]),
  (3, 2, 53, 65714939785524936704, 37521981785413, [1033, 518, 545, 1060, 42]),
  (3, 2, 53, 65390997271703060480, 54014656202053, [2057, 518, 545, 1060, 42]),
  (3, 2, 57, 65715256443531558912, 36426765124933, [261, 518, 545, 1060, 42]),
  (2, 1, 48, 65714939784182759424, 37526276752709, [1033, 261, 518, 545, 1060, 42]),
  (2, 1, 48, 65390997270360883200, 54018951169349, [2057, 261, 518, 545, 1060, 42]),
  (5, 3, 53, 65715117768969682960, 36353750680629, [521, 38, 1064]),
  (5, 3, 53, 65390859214274297872, 53877217248309, [2057, 38, 1064]),
  (5, 3, 57, 65715118043847589904, 36353750680629, [517, 38, 1064]),
  (4, 2, 49, 65715118041431670800, 36358045647925, [265, 517, 38, 1064]),
  (4, 2, 49, 65390858870676914192, 53945936725045, [2057, 517, 38, 1064]),
  (5, 3, 57, 65714942465584529424, 37384542831669, [1029, 38, 1064]),
  (4, 2, 49, 65714941847109238800, 37453262308405, [521, 1029, 38, 1064]),
  (4, 2, 49, 65390683292413853712, 54976728876085, [2057, 1029, 38, 1064]),
  (5, 3, 57, 65534974402350153744, 53877217248309, [2053, 38, 1064]),
  (4, 2, 49, 65534973783874863120, 53945936725045, [521, 2053, 38, 1064]),
  (5, 3, 61, 65715116119702241296, 36353750680629, [545, 38, 1064]),
  (4, 2, 53, 65715116117286322192, 36358045647925, [265, 545, 38, 1064]),
  (4, 2, 53, 65390856946531565584, 53945936725045, [2057, 545, 38, 1064]),
  (4, 2, 57, 65715116118360064016, 36358045647925, [261, 545, 38, 1064]),
  (3, 1, 48, 65390856945189388304, 53950231692341, [2057, 261, 545, 38, 1064]),
  (4, 2, 57, 65714940197841797136, 37453262308405, [1029, 545, 38, 1064]),
  (3, 1, 48, 65714940195425878032, 37457557275701, [265, 1029, 545, 38, 1064]),
  (3, 1, 48, 65390681024671121424, 55045448352821, [2057, 1029, 545, 38, 1064]),
  (5, 3, 45, 65714836293992972304, 36353750680629, [521, 38, 1072]),
  (5, 3, 45, 65714520253119463440, 37384542831669, [1033, 38, 1072]),
  (5, 3, 45, 65390577739297587216, 53877217248309, [2057, 38, 1072]),
  (5, 3, 41, 65714836568870879248, 36353750680629, [517, 38, 1072]),
  (4, 2, 41, 65714836566454960144, 36358045647925, [265, 517, 38, 1072]),
  (4, 2, 41, 65714519909522079760, 37453262308405, [1033, 517, 38, 1072]),
  (4, 2, 41, 65390577395700203536, 53945936725045, [2057, 517, 38, 1072]),
  (5, 3, 41, 65714660990607818768, 37384542831669, [1029, 38, 1072]),
  (4, 2, 41, 65714660372132528144, 37453262308405, [521, 1029, 38, 1072]),
  (4, 2, 41, 65390401817437143056, 54976728876085, [2057, 1029, 38, 1072]),
  (5, 3, 41, 65534692927373443088, 53877217248309, [2053, 38, 1072]),
  (4, 2, 41, 65534692308898152464, 53945936725045, [521, 2053, 38, 1072]),
  (4, 2, 41, 65534376268024643600, 54976728876085, [1033, 2053, 38, 1072]),
  (5, 3, 45, 65714834644725530640, 36353750680629, [545, 38, 1072]),
  (4, 2, 45, 65714834642309611536, 36358045647925, [265, 545, 38, 1072]),
  (4, 2, 45, 65714517985376731152, 37453262308405, [1033, 545, 38, 1072]),
  (4, 2, 45, 65390575471554854928, 53945936725045, [2057, 545, 38, 1072]),
  (4, 2, 41, 65714834643383353360, 36358045647925, [261, 545, 38, 1072]),
  (3, 1, 40, 65714517984034553872, 37457557275701, [1033, 261, 545, 38, 1072]),
  (3, 1, 40, 65390575470212677648, 53950231692341, [2057, 261, 545, 38, 1072]),
  (4, 2, 41, 65714658722865086480, 37453262308405, [1029, 545, 38, 1072]),
  (3, 1, 40, 65714658720449167376, 37457557275701, [265, 1029, 545, 38, 1072]),
  (3, 1, 40, 65390399549694410768, 55045448352821, [2057, 1029, 545, 38, 1072]),
  (4, 3, 39, 65714836566454960128, 36358045648197, [265, 517, 42, 1072]),
  (4, 3, 39, 65714519909522079744, 37453262308677, [1033, 517, 42, 1072]),
  (4, 3, 39, 65390577395700203520, 53945936725317, [2057, 517, 42, 1072]),
  (4, 3, 39, 65714660372132528128, 37453262308677, [521, 1029, 42, 1072]),
  (4, 3, 39, 65390401817437143040, 54976728876357, [2057, 1029, 42, 1072]),
  (4, 3, 39, 65534692308898152448, 53945936725317, [521, 2053, 42, 1072]),
  (4, 3, 39, 65534376268024643584, 54976728876357, [1033, 2053, 42, 1072]),
  (4, 3, 37, 65714836497735483392, 36358045648197, [265, 518, 42, 1072]),
  (4, 3, 37, 65714835881676111872, 36422470157637, [521, 518, 42, 1072]),
  (4, 3, 37, 65714519840802603008, 37453262308677, [1033, 518, 42, 1072]),
  (4, 3, 37, 65390577326980726784, 53945936725317, [2057, 518, 42, 1072]),
  (4, 3, 45, 65714836498809225216, 36358045648197, [261, 518, 42, 1072]),
  (3, 2, 37, 65714835880333934592, 36426765124933, [521, 261, 518, 42, 1072]),
  (3, 2, 37, 65714519839460425728, 37457557275973, [1033, 261, 518, 42, 1072]),
  (3, 2, 37, 65390577325638549504, 53950231692613, [2057, 261, 518, 42, 1072]),
  (4, 3, 45, 65714660578290958336, 37453262308677, [1029, 518, 42, 1072]),
  (3, 2, 37, 65714660575875039232, 37457557275973, [265, 1029, 518, 42, 1072]),
  (3, 2, 37, 65714659959815667712, 37521981785413, [521, 1029, 518, 42, 1072]),
  (3, 2, 37, 65390401405120282624, 55045448353093, [2057, 1029, 518, 42, 1072]),
  (4, 3, 37, 65714625187760439296, 37453262308677, [521, 1030, 42, 1072]),
  (4, 3, 37, 65714309146886930432, 38484054459717, [1033, 1030, 42, 1072]),
  (4, 3, 37, 65390366633065054208, 54976728876357, [2057, 1030, 42, 1072]),
  (4, 3, 45, 65714625462638346240, 37453262308677, [517, 1030, 42, 1072]),
  (3, 2, 37, 65714625460222427136, 37457557275973, [265, 517, 1030, 42, 1072]),
  (3, 2, 37, 65714308803289546752, 38552773936453, [1033, 517, 1030, 42, 1072]),
  (3, 2, 37, 65390366289467670528, 55045448353093, [2057, 517, 1030, 42, 1072]),
  (4, 3, 37, 65498663511879188480, 53945936725317, [521, 2054, 42, 1072]),
  (4, 3, 37, 65498347471005679616, 54976728876357, [1033, 2054, 42, 1072]),
  (4, 3, 39, 65714834642309611520, 36358045648197, [265, 545, 42, 1072]),
  (4, 3, 39, 65714517985376731136, 37453262308677, [1033, 545, 42, 1072]),
  (4, 3, 39, 65390575471554854912, 53945936725317, [2057, 545, 42, 1072]),
  (4, 3, 47, 65714834643383353344, 36358045648197, [261, 545, 42, 1072]),
  (3, 2, 38, 65714517984034553856, 37457557275973, [1033, 261, 545, 42, 1072]),
  (3, 2, 38, 65390575470212677632, 53950231692613, [2057, 261, 545, 42, 1072]),
  (4, 3, 47, 65714658722865086464, 37453262308677, [1029, 545, 42, 1072]),
  (3, 2, 38, 65714658720449167360, 37457557275973, [265, 1029, 545, 42, 1072]),
  (3, 2, 38, 65390399549694410752, 55045448353093, [2057, 1029, 545, 42, 1072]),
  (4, 3, 45, 65714834643114917888, 36358045648197, [262, 545, 42, 1072]),
  (3, 2, 37, 65714834640698998784, 36362340615493, [265, 262, 545, 42, 1072]),
  (3, 2, 37, 65714517983766118400, 37457557275973, [1033, 262, 545, 42, 1072]),
  (3, 2, 37, 65390575469944242176, 53950231692613, [2057, 262, 545, 42, 1072]),
  (3, 2, 45, 65714658721254473728, 37457557275973, [1029, 262, 545, 42, 1072]),
  (2, 1, 36, 65714658718838554624, 37461852243269, [265, 1029, 262, 545, 42, 1072]),
  (2, 1, 36, 65390399548083798016, 55049743320389, [2057, 1029, 262, 545, 42, 1072]),
  (4, 3, 45, 65714834232408670208, 36422470157637, [518, 545, 42, 1072]),
  (3, 2, 37, 65714834229992751104, 36426765124933, [265, 518, 545, 42, 1072]),
  (3, 2, 37, 65714517573059870720, 37521981785413, [1033, 518, 545, 42, 1072]),
  (3, 2, 37, 65390575059237994496, 54014656202053, [2057, 518, 545, 42, 1072]),
  (3, 2, 45, 65714834231066492928, 36426765124933, [261, 518, 545, 42, 1072]),
  (2, 1, 36, 65714517571717693440, 37526276752709, [1033, 261, 518, 545, 42, 1072]),
  (2, 1, 36, 65390575057895817216, 54018951169349, [2057, 261, 518, 545, 42, 1072]),
  (3, 2, 45, 65714658310548226048, 37521981785413, [1029, 518, 545, 42, 1072]),
  (2, 1, 36, 65714658308132306944, 37526276752709, [265, 1029, 518, 545, 42, 1072]),
  (2, 1, 36, 65390399137377550336, 55114167829829, [2057, 1029, 518, 545, 42, 1072]),
  (4, 3, 45, 65714623538492997632, 37453262308677, [1030, 545, 42, 1072]),
  (3, 2, 37, 65714623536077078528, 37457557275973, [265, 1030, 545, 42, 1072]),
  (3, 2, 37, 65714306879144198144, 38552773936453, [1033, 1030, 545, 42, 1072]),
  (3, 2, 37, 65390364365322321920, 55045448353093, [2057, 1030, 545, 42, 1072]),
  (3, 2, 45, 65714623537150820352, 37457557275973, [261, 1030, 545, 42, 1072]),
  (2, 1, 36, 65714306877802020864, 38557068903749, [1033, 261, 1030, 545, 42, 1072]),
  (2, 1, 36, 65390364363980144640, 55049743320389, [2057, 261, 1030, 545, 42, 1072]),
  (5, 2, 15, 65714836912468262912, 36285030155332, [37, 42, 1072]),
  (4, 1, 6, 65714836293992972288, 36353749632068, [521, 37, 42, 1072]),
  (4, 1, 6, 65714520253119463424, 37384541783108, [1033, 37, 42, 1072]),
  (4, 1, 6, 65390577739297587200, 53877216199748, [2057, 37, 42, 1072]),
  (4, 1, 9, 65714836500151402496, 36353749632068, [518, 37, 42, 1072]),
  (3, 0, 0, 65714836497735483392, 36358044599364, [265, 518, 37, 42, 1072]),
  (3, 0, 0, 65714835881676111872, 36422469108804, [521, 518, 37, 42, 1072]),
  (3, 0, 0, 65714519840802603008, 37453261259844, [1033, 518, 37, 42, 1072]),
  (3, 0, 0, 65390577326980726784, 53945935676484, [2057, 518, 37, 42, 1072]),
  (4, 1, 9, 65714625806235729920, 37384541783108, [1030, 37, 42, 1072]),
  (3, 0, 0, 65714625187760439296, 37453261259844, [521, 1030, 37, 42, 1072]),
  (3, 0, 0, 65714309146886930432, 38484053410884, [1033, 1030, 37, 42, 1072]),
  (3, 0, 0, 65390366633065054208, 54976727827524, [2057, 1030, 37, 42, 1072]),
  (4, 1, 9, 65498664130354479104, 53877216199748, [2054, 37, 42, 1072]),
  (3, 0, 0, 65498663511879188480, 53945935676484, [521, 2054, 37, 42, 1072]),
  (3, 0, 0, 65498347471005679616, 54976727827524, [1033, 2054, 37, 42, 1072]),
  (4, 3, 39, 65714834436151181312, 36358045648197, [265, 548, 42, 1072]),
  (4, 3, 39, 65714833820091809792, 36422470157637, [521, 548, 42, 1072]),
  (4, 3, 39, 65714517779218300928, 37453262308677, [1033, 548, 42, 1072]),
  (4, 3, 39, 65390575265396424704, 53945936725317, [2057, 548, 42, 1072]),
  (4, 3, 47, 65714834437224923136, 36358045648197, [261, 548, 42, 1072]),
  (3, 2, 39, 65714833818749632512, 36426765124933, [521, 261, 548, 42, 1072]),
  (3, 2, 39, 65714517777876123648, 37457557275973, [1033, 261, 548, 42, 1072]),
  (3, 2, 39, 65390575264054247424, 53950231692613, [2057, 261, 548, 42, 1072]),
  (4, 3, 47, 65714658516706656256, 37453262308677, [1029, 548, 42, 1072]),
  (3, 2, 39, 65714658514290737152, 37457557275973, [265, 1029, 548, 42, 1072]),
  (3, 2, 39, 65714657898231365632, 37521981785413, [521, 1029, 548, 42, 1072]),
  (3, 2, 39, 65390399343535980544, 55045448353093, [2057, 1029, 548, 42, 1072]),
  (4, 3, 45, 65714834436956487680, 36358045648197, [262, 548, 42, 1072]),
  (3, 2, 37, 65714834434540568576, 36362340615493, [265, 262, 548, 42, 1072]),
  (3, 2, 37, 65714833818481197056, 36426765124933, [521, 262, 548, 42, 1072]),
  (3, 2, 37, 65714517777607688192, 37457557275973, [1033, 262, 548, 42, 1072]),
  (3, 2, 37, 65390575263785811968, 53950231692613, [2057, 262, 548, 42, 1072]),
  (3, 2, 41, 65714658515096043520, 37457557275973, [1029, 262, 548, 42, 1072]),
  (2, 1, 33, 65714658512680124416, 37461852243269, [265, 1029, 262, 548, 42, 1072]),
  (2, 1, 33, 65714657896620752896, 37526276752709, [521, 1029, 262, 548, 42, 1072]),
  (2, 1, 33, 65390399341925367808, 55049743320389, [2057, 1029, 262, 548, 42, 1072]),
  (4, 3, 45, 65714623332334567424, 37453262308677, [1030, 548, 42, 1072]),
  (3, 2, 37, 65714623329918648320, 37457557275973, [265, 1030, 548, 42, 1072]),
  (3, 2, 37, 65714622713859276800, 37521981785413, [521, 1030, 548, 42, 1072]),
  (3, 2, 37, 65714306672985767936, 38552773936453, [1033, 1030, 548, 42, 1072]),
  (3, 2, 37, 65390364159163891712, 55045448353093, [2057, 1030, 548, 42, 1072]),
  (3, 2, 41, 65714623330992390144, 37457557275973, [261, 1030, 548, 42, 1072]),
  (2, 1, 33, 65714622712517099520, 37526276752709, [521, 261, 1030, 548, 42, 1072]),
  (2, 1, 33, 65714306671643590656, 38557068903749, [1033, 261, 1030, 548, 42, 1072]),
  (2, 1, 33, 65390364157821714432, 55049743320389, [2057, 261, 1030, 548, 42, 1072]),
  (4, 3, 15, 65714834429708730368, 36358045648197, [289, 548, 42, 1072]),
  (3, 2, 7, 65714833811233439744, 36426765124933, [521, 289, 548, 42, 1072]),
  (3, 2, 7, 65714517770359930880, 37457557275973, [1033, 289, 548, 42, 1072]),
  (3, 2, 7, 65390575256538054656, 53950231692613, [2057, 289, 548, 42, 1072]),
  (3, 2, 15, 65714658507848286208, 37457557275973, [1029, 289, 548, 42, 1072]),
  (2, 1, 6, 65714657889372995584, 37526276752709, [521, 1029, 289, 548, 42, 1072]),
  (2, 1, 6, 65390399334677610496, 55049743320389, [2057, 1029, 289, 548, 42, 1072]),
  (3, 2, 13, 65714834428098117632, 36362340615493, [262, 289, 548, 42, 1072]),
  (2, 1, 5, 65714833809622827008, 36431060092229, [521, 262, 289, 548, 42, 1072]),
  (2, 1, 5, 65714517768749318144, 37461852243269, [1033, 262, 289, 548, 42, 1072]),
  (2, 1, 5, 65390575254927441920, 53954526659909, [2057, 262, 289, 548, 42, 1072]),
  (2, 1, 9, 65714658506237673472, 37461852243269, [1029, 262, 289, 548, 42, 1072]),
  (1, 0, 0, 65714657887762382848, 37530571720005, [521, 1029, 262, 289, 548, 42, 1072]),
  (1, 0, 0, 65390399333066997760, 55054038287685, [2057, 1029, 262, 289, 548, 42, 1072]),
  (2, 1, 9, 65534690443003297792, 53954526659909, [2053, 262, 289, 548, 42, 1072]),
  (1, 0, 0, 65534689824528007168, 54023246136645, [521, 2053, 262, 289, 548, 42, 1072]),
  (1, 0, 0, 65534373783654498304, 55054038287685, [1033, 2053, 262, 289, 548, 42, 1072]),
  (3, 2, 13, 65714623323476197376, 37457557275973, [1030, 289, 548, 42, 1072]),
  (2, 1, 5, 65714622705000906752, 37526276752709, [521, 1030, 289, 548, 42, 1072]),
  (2, 1, 5, 65714306664127397888, 38557068903749, [1033, 1030, 289, 548, 42, 1072]),
  (2, 1, 5, 65390364150305521664, 55049743320389, [2057, 1030, 289, 548, 42, 1072]),
  (2, 1, 9, 65534479338381377536, 55049743320389, [2053, 1030, 289, 548, 42, 1072]),
  (1, 0, 0, 65534478719906086912, 55118462797125, [521, 2053, 1030, 289, 548, 42, 1072]),
  (1, 0, 0, 65534162679032578048, 56149254948165, [1033, 2053, 1030, 289, 548, 42, 1072]),
  (2, 1, 9, 65498485725734502400, 55049743320389, [1029, 2054, 289, 548, 42, 1072]),
  (1, 0, 0, 65498485107259211776, 55118462797125, [521, 1029, 2054, 289, 548, 42, 1072]),
  (5, 3, 45, 65714834163689193488, 36353750680629, [38, 552, 1072]),
  (4, 2, 37, 65714834161273274384, 36358045647925, [265, 38, 552, 1072]),
  (4, 2, 37, 65714517504340394000, 37453262308405, [1033, 38, 552, 1072]),
  (4, 2, 37, 65390574990518517776, 53945936725045, [2057, 38, 552, 1072]),
  (4, 2, 41, 65714834162347016208, 36358045647925, [261, 38, 552, 1072]),
  (3, 1, 33, 65714517502998216720, 37457557275701, [1033, 261, 38, 552, 1072]),
  (3, 1, 33, 65390574989176340496, 53950231692341, [2057, 261, 38, 552, 1072]),
  (4, 2, 41, 65714833820091809808, 36422470157365, [517, 38, 552, 1072]),
  (3, 1, 33, 65714833817675890704, 36426765124661, [265, 517, 38, 552, 1072]),
  (3, 1, 33, 65714517160743010320, 37521981785141, [1033, 517, 38, 552, 1072]),
  (3, 1, 33, 65390574646921134096, 54014656201781, [2057, 517, 38, 552, 1072]),
  (4, 2, 41, 65714658241828749328, 37453262308405, [1029, 38, 552, 1072]),
  (3, 1, 33, 65714658239412830224, 37457557275701, [265, 1029, 38, 552, 1072]),
  (3, 1, 33, 65390399068658073616, 55045448352821, [2057, 1029, 38, 552, 1072]),
  (4, 2, 13, 65714834154830823440, 36358045647925, [289, 38, 552, 1072]),
  (3, 1, 5, 65714517495482023952, 37457557275701, [1033, 289, 38, 552, 1072]),
  (3, 1, 5, 65390574981660147728, 53950231692341, [2057, 289, 38, 552, 1072]),
  (3, 1, 9, 65714833811233439760, 36426765124661, [517, 289, 38, 552, 1072]),
  (2, 0, 0, 65714517151884640272, 37526276752437, [1033, 517, 289, 38, 552, 1072]),
  (2, 0, 0, 65390574638062764048, 54018951169077, [2057, 517, 289, 38, 552, 1072]),
  (3, 1, 9, 65714658232970379280, 37457557275701, [1029, 289, 38, 552, 1072]),
  (2, 0, 0, 65390399059799703568, 55049743320117, [2057, 1029, 289, 38, 552, 1072]),
  (3, 1, 9, 65534690169736003600, 53950231692341, [2053, 289, 38, 552, 1072]),
  (2, 0, 0, 65534373510387204112, 55049743320117, [1033, 2053, 289, 38, 552, 1072])
]

private def front3_47 : List SearchState :=
  cached3_47.map (fun (r, sk, u, ps, w, ts) => ⟨init3_47.edges.drop 8, r, sk, u, ps, w, ts ++ [2272, 156, 83]⟩)

private def eval3_47 := SearchState.valid 3 (loadPaint table3_47)

private def roots4 : List (List Nat) := [[3712, 480, 156, 83], [3712, 480, 92, 51], [3712, 368, 204, 163], [3712, 368, 204, 43], [3264, 928, 156, 114], [3264, 928, 156, 99], [3264, 928, 156, 83], [3264, 928, 120, 71], [3264, 928, 120, 23], [3264, 928, 92, 51], [3264, 816, 172, 147], [3264, 816, 172, 90], [3264, 816, 172, 83], [3264, 816, 172, 75], [3264, 688, 396, 106], [3264, 688, 396, 99], [3264, 688, 396, 43], [3264, 688, 360, 142], [3264, 688, 360, 135], [3264, 688, 360, 39], [3264, 688, 360, 30], [3264, 688, 360, 23], [3264, 688, 332, 139], [3264, 688, 332, 43], [3264, 688, 300, 139], [3264, 688, 300, 99], [3264, 688, 300, 90], [3264, 688, 300, 83], [3264, 688, 300, 75], [3264, 688, 300, 27], [3264, 688, 270, 105], [3264, 688, 142, 105], [3264, 688, 108, 83], [3264, 688, 108, 27], [3264, 568, 294, 149], [3264, 568, 166, 85], [2272, 1176, 646, 340], [2272, 1176, 646, 337], [2272, 1176, 646, 85], [2272, 1176, 596, 300], [2272, 1176, 596, 298], [2272, 1176, 596, 291], [2272, 1176, 596, 135], [2272, 1176, 596, 46], [2272, 1176, 596, 43], [2272, 1176, 582, 277], [2272, 1176, 582, 53], [2272, 1176, 86, 45]]

private def table4_0 : PaintTable :=
  .empty

private def table4_1 : PaintTable :=
  .empty

private def table4_2 : PaintTable :=
  .empty

private def table4_3 : PaintTable :=
  .empty

private def table4_4 : PaintTable :=
  .empty

private def table4_5 : PaintTable :=
  .empty

private def table4_6 : PaintTable :=
  .empty

private def table4_7 : PaintTable :=
  .empty

private def table4_8 : PaintTable :=
  .empty

private def table4_9 : PaintTable :=
  .empty

private def table4_10 : PaintTable :=
  .empty

private def table4_11 : PaintTable :=
  .empty

private def table4_12 : PaintTable :=
  .empty

private def table4_13 : PaintTable :=
  .empty

private def table4_14 : PaintTable :=
  .empty

private def table4_15 : PaintTable :=
  .empty

private def table4_16 : PaintTable :=
  .empty

private def table4_17 : PaintTable :=
  .empty

private def table4_18 : PaintTable :=
  .empty

private def table4_19 : PaintTable :=
  .empty

private def table4_20 : PaintTable :=
  .empty

private def table4_21 : PaintTable :=
  .empty

private def table4_22 : PaintTable :=
  .empty

private def table4_23 : PaintTable :=
  .empty

private def table4_24 : PaintTable :=
  .empty

private def table4_25 : PaintTable :=
  .empty

private def table4_26 : PaintTable :=
  .empty

private def table4_27 : PaintTable :=
  .empty

private def table4_28 : PaintTable :=
  .empty

private def table4_29 : PaintTable :=
  .empty

private def table4_30 : PaintTable :=
  .empty

private def table4_31 : PaintTable :=
  .empty

private def table4_32 : PaintTable :=
  .empty

private def table4_33 : PaintTable :=
  .empty

private def table4_34 : PaintTable :=
  .empty

private def table4_35 : PaintTable :=
  .empty

private def table4_36 : PaintTable :=
  .empty

private def table4_37 : PaintTable :=
  .empty

private def table4_38 : PaintTable :=
  .empty

private def table4_39 : PaintTable :=
  .empty

private def table4_40 : PaintTable :=
  .empty

private def table4_41 : PaintTable :=
  .empty

private def table4_42 : PaintTable :=
  .empty

private def table4_43 : PaintTable :=
  .empty

private def table4_44 : PaintTable :=
  .empty

private def table4_45 : PaintTable :=
  .empty

private def table4_46 : PaintTable :=
  .empty

private def table4_47 : PaintTable :=
  .empty

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk2 :
    (quadChildren [] = [3840, 3712, 3264, 2272, 240]) ∧
    (quadChildren [3840, 240, 15] = []) ∧
    (quadChildren [3712, 480, 92] = [51]) ∧
    (quadChildren [3712, 368, 142] = []) ∧
    (quadChildren [3712, 240, 142] = []) ∧
    (quadChildren [3712, 120, 71] = []) ∧
    (quadChildren [3264, 928, 120] = [71, 23]) ∧
    (quadChildren [3264, 816, 172] = [147, 90, 83, 75]) ∧
    (quadChildren [3264, 688, 396] = [106, 99, 43]) ∧
    (quadChildren [3264, 688, 270] = [105]) ∧
    (quadChildren [3264, 688, 46] = []) ∧
    (quadChildren [3264, 568, 263] = []) ∧
    (quadChildren [3264, 184] = [135, 102, 71, 39]) ∧
    (quadChildren [3264, 184, 39] = []) ∧
    (quadChildren [2272, 1176, 646] = [340, 337, 85]) ∧
    (quadChildren [2272, 1176, 135] = []) ∧
    (quadChildren [2272, 1052, 147] = []) ∧
    (quadChildren [240] = [142, 15]) ∧
    (    run 3 (loadPaint table3_1) (rootState [3840, 240, 15]) = true) ∧
    (    run 3 (loadPaint table3_5) (rootState [3712, 368, 204]) = true) ∧
    (    run 3 (loadPaint table3_9) (rootState [3712, 240, 142]) = true) ∧
    (    run 3 (loadPaint table3_13) (rootState [3264, 928, 156]) = true) ∧
    (    run 3 (loadPaint table3_17) (rootState [3264, 816, 172]) = true) ∧
    (    run 3 (loadPaint table3_21) (rootState [3264, 688, 360]) = true) ∧
    (    run 3 (loadPaint table3_25) (rootState [3264, 688, 142]) = true) ∧
    (((front3_26.drop 8).take 4).all eval3_26 = true) ∧
    (((front3_26.drop 24).take 4).all eval3_26 = true) ∧
    ((front3_26.drop 40).all eval3_26 = true) ∧
    (    run 3 (loadPaint table3_30) (rootState [3264, 568, 294]) = true) ∧
    (    run 3 (loadPaint table3_34) (rootState [3264, 568, 39]) = true) ∧
    (((front3_35.drop 8).take 4).all eval3_35 = true) ∧
    (((front3_35.drop 24).take 4).all eval3_35 = true) ∧
    (((front3_35.drop 40).take 4).all eval3_35 = true) ∧
    (((front3_36.drop 4).take 4).all eval3_36 = true) ∧
    (((front3_36.drop 20).take 4).all eval3_36 = true) ∧
    (startState 3 (rootState [2272, 1176, 646]) = init3_39) ∧
    (((front3_39.drop 12).take 4).all eval3_39 = true) ∧
    (((front3_39.drop 28).take 4).all eval3_39 = true) ∧
    (((front3_40.drop 0).take 4).all eval3_40 = true) ∧
    (((front3_40.drop 16).take 4).all eval3_40 = true) ∧
    (((front3_40.drop 32).take 4).all eval3_40 = true) ∧
    (startState 3 (rootState [2272, 1176, 135]) = init3_43) ∧
    (((front3_43.drop 6).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 18).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 30).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 42).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 54).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 66).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 78).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 90).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 102).take 3).all eval3_43 = true) ∧
    (init3_44.frontier 3 3 = front3_44) ∧
    (((front3_44.drop 9).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 21).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 33).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 45).take 3).all eval3_44 = true) ∧
    ((front3_44.drop 57).all eval3_44 = true) ∧
    (((front3_46.drop 4).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 20).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 36).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 52).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 68).take 4).all eval3_46 = true) ∧
    (((front3_47.drop 0).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 28).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 56).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 84).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 112).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 140).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 168).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 196).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 224).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 252).take 7).all eval3_47 = true) ∧
    (    run 4 (loadPaint table4_0) (rootState [3712, 480, 156, 83]) = true) ∧
    (    run 4 (loadPaint table4_4) (rootState [3264, 928, 156, 114]) = true) ∧
    (    run 4 (loadPaint table4_8) (rootState [3264, 928, 120, 23]) = true) ∧
    (    run 4 (loadPaint table4_12) (rootState [3264, 816, 172, 83]) = true) ∧
    (    run 4 (loadPaint table4_16) (rootState [3264, 688, 396, 43]) = true) ∧
    (    run 4 (loadPaint table4_20) (rootState [3264, 688, 360, 30]) = true) ∧
    (    run 4 (loadPaint table4_24) (rootState [3264, 688, 300, 139]) = true) ∧
    (    run 4 (loadPaint table4_28) (rootState [3264, 688, 300, 75]) = true) ∧
    (    run 4 (loadPaint table4_32) (rootState [3264, 688, 108, 83]) = true) ∧
    (    run 4 (loadPaint table4_36) (rootState [2272, 1176, 646, 340]) = true) ∧
    (    run 4 (loadPaint table4_40) (rootState [2272, 1176, 596, 298]) = true) ∧
    (    run 4 (loadPaint table4_44) (rootState [2272, 1176, 596, 43]) = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk3 :
    (quadChildren [3840] = [240]) ∧
    (quadChildren [3712] = [480, 368, 240, 120]) ∧
    (quadChildren [3712, 480, 30] = []) ∧
    (quadChildren [3712, 368, 78] = []) ∧
    (quadChildren [3712, 240, 78] = []) ∧
    (quadChildren [3264] = [928, 816, 688, 568, 184, 60]) ∧
    (quadChildren [3264, 928, 92] = [51]) ∧
    (quadChildren [3264, 816, 142] = []) ∧
    (quadChildren [3264, 688, 360] = [142, 135, 39, 30, 23]) ∧
    (quadChildren [3264, 688, 142] = [105]) ∧
    (quadChildren [3264, 688, 15] = []) ∧
    (quadChildren [3264, 568, 166] = [85]) ∧
    (quadChildren [3264, 184, 135] = []) ∧
    (quadChildren [3264, 60] = []) ∧
    (quadChildren [2272, 1176, 596] = [300, 298, 291, 135, 46, 43]) ∧
    (quadChildren [2272, 1176, 86] = [45]) ∧
    (quadChildren [2272, 156] = [83]) ∧
    (quadChildren [240, 142] = []) ∧
    (    run 3 (loadPaint table3_2) (rootState [3712, 480, 156]) = true) ∧
    (    run 3 (loadPaint table3_6) (rootState [3712, 368, 142]) = true) ∧
    (    run 3 (loadPaint table3_10) (rootState [3712, 240, 78]) = true) ∧
    (    run 3 (loadPaint table3_14) (rootState [3264, 928, 120]) = true) ∧
    (    run 3 (loadPaint table3_18) (rootState [3264, 816, 142]) = true) ∧
    (    run 3 (loadPaint table3_22) (rootState [3264, 688, 332]) = true) ∧
    (startState 3 (rootState [3264, 688, 108]) = init3_26) ∧
    (((front3_26.drop 12).take 4).all eval3_26 = true) ∧
    (((front3_26.drop 28).take 4).all eval3_26 = true) ∧
    (    run 3 (loadPaint table3_27) (rootState [3264, 688, 78]) = true) ∧
    (    run 3 (loadPaint table3_31) (rootState [3264, 568, 263]) = true) ∧
    (startState 3 (rootState [3264, 184, 135]) = init3_35) ∧
    (((front3_35.drop 12).take 4).all eval3_35 = true) ∧
    (((front3_35.drop 28).take 4).all eval3_35 = true) ∧
    ((front3_35.drop 44).all eval3_35 = true) ∧
    (((front3_36.drop 8).take 4).all eval3_36 = true) ∧
    ((front3_36.drop 24).all eval3_36 = true) ∧
    (((front3_39.drop 0).take 4).all eval3_39 = true) ∧
    (((front3_39.drop 16).take 4).all eval3_39 = true) ∧
    (((front3_39.drop 32).take 4).all eval3_39 = true) ∧
    (((front3_40.drop 4).take 4).all eval3_40 = true) ∧
    (((front3_40.drop 20).take 4).all eval3_40 = true) ∧
    ((front3_40.drop 36).all eval3_40 = true) ∧
    (init3_43.frontier 3 4 = front3_43) ∧
    (((front3_43.drop 9).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 21).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 33).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 45).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 57).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 69).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 81).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 93).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 105).take 3).all eval3_43 = true) ∧
    (((front3_44.drop 0).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 12).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 24).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 36).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 48).take 3).all eval3_44 = true) ∧
    (    run 3 (loadPaint table3_45) (rootState [2272, 1176, 71]) = true) ∧
    (((front3_46.drop 8).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 24).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 40).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 56).take 4).all eval3_46 = true) ∧
    ((front3_46.drop 72).all eval3_46 = true) ∧
    (((front3_47.drop 7).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 35).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 63).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 91).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 119).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 147).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 175).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 203).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 231).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 259).take 7).all eval3_47 = true) ∧
    (    run 4 (loadPaint table4_1) (rootState [3712, 480, 92, 51]) = true) ∧
    (    run 4 (loadPaint table4_5) (rootState [3264, 928, 156, 99]) = true) ∧
    (    run 4 (loadPaint table4_9) (rootState [3264, 928, 92, 51]) = true) ∧
    (    run 4 (loadPaint table4_13) (rootState [3264, 816, 172, 75]) = true) ∧
    (    run 4 (loadPaint table4_17) (rootState [3264, 688, 360, 142]) = true) ∧
    (    run 4 (loadPaint table4_21) (rootState [3264, 688, 360, 23]) = true) ∧
    (    run 4 (loadPaint table4_25) (rootState [3264, 688, 300, 99]) = true) ∧
    (    run 4 (loadPaint table4_29) (rootState [3264, 688, 300, 27]) = true) ∧
    (    run 4 (loadPaint table4_33) (rootState [3264, 688, 108, 27]) = true) ∧
    (    run 4 (loadPaint table4_37) (rootState [2272, 1176, 646, 337]) = true) ∧
    (    run 4 (loadPaint table4_41) (rootState [2272, 1176, 596, 291]) = true) ∧
    (    run 4 (loadPaint table4_45) (rootState [2272, 1176, 582, 277]) = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk4 :
    (quadChildren [3840, 240] = [142, 15]) ∧
    (quadChildren [3712, 480] = [156, 92, 30]) ∧
    (quadChildren [3712, 368] = [204, 142, 78, 15]) ∧
    (quadChildren [3712, 368, 15] = []) ∧
    (quadChildren [3712, 240, 15] = []) ∧
    (quadChildren [3264, 928] = [156, 120, 92, 30]) ∧
    (quadChildren [3264, 928, 30] = []) ∧
    (quadChildren [3264, 816, 15] = []) ∧
    (quadChildren [3264, 688, 332] = [139, 43]) ∧
    (quadChildren [3264, 688, 108] = [83, 27]) ∧
    (quadChildren [3264, 568] = [294, 263, 166, 135, 39]) ∧
    (quadChildren [3264, 568, 135] = []) ∧
    (quadChildren [3264, 184, 102] = []) ∧
    (quadChildren [2272] = [1176, 1052, 156, 30]) ∧
    (quadChildren [2272, 1176, 582] = [277, 53]) ∧
    (quadChildren [2272, 1176, 71] = []) ∧
    (quadChildren [2272, 156, 83] = []) ∧
    (quadChildren [240, 15] = []) ∧
    (    run 3 (loadPaint table3_3) (rootState [3712, 480, 92]) = true) ∧
    (    run 3 (loadPaint table3_7) (rootState [3712, 368, 78]) = true) ∧
    (    run 3 (loadPaint table3_11) (rootState [3712, 240, 15]) = true) ∧
    (    run 3 (loadPaint table3_15) (rootState [3264, 928, 92]) = true) ∧
    (    run 3 (loadPaint table3_19) (rootState [3264, 816, 15]) = true) ∧
    (    run 3 (loadPaint table3_23) (rootState [3264, 688, 300]) = true) ∧
    (((front3_26.drop 0).take 4).all eval3_26 = true) ∧
    (((front3_26.drop 16).take 4).all eval3_26 = true) ∧
    (((front3_26.drop 32).take 4).all eval3_26 = true) ∧
    (    run 3 (loadPaint table3_28) (rootState [3264, 688, 46]) = true) ∧
    (    run 3 (loadPaint table3_32) (rootState [3264, 568, 166]) = true) ∧
    (((front3_35.drop 0).take 4).all eval3_35 = true) ∧
    (((front3_35.drop 16).take 4).all eval3_35 = true) ∧
    (((front3_35.drop 32).take 4).all eval3_35 = true) ∧
    (startState 3 (rootState [3264, 184, 102]) = init3_36) ∧
    (((front3_36.drop 12).take 4).all eval3_36 = true) ∧
    (    run 3 (loadPaint table3_37) (rootState [3264, 184, 71]) = true) ∧
    (((front3_39.drop 4).take 4).all eval3_39 = true) ∧
    (((front3_39.drop 20).take 4).all eval3_39 = true) ∧
    ((front3_39.drop 36).all eval3_39 = true) ∧
    (((front3_40.drop 8).take 4).all eval3_40 = true) ∧
    (((front3_40.drop 24).take 4).all eval3_40 = true) ∧
    (    run 3 (loadPaint table3_41) (rootState [2272, 1176, 582]) = true) ∧
    (((front3_43.drop 0).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 12).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 24).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 36).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 48).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 60).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 72).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 84).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 96).take 3).all eval3_43 = true) ∧
    ((front3_43.drop 108).all eval3_43 = true) ∧
    (((front3_44.drop 3).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 15).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 27).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 39).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 51).take 3).all eval3_44 = true) ∧
    (startState 3 (rootState [2272, 1052, 147]) = init3_46) ∧
    (((front3_46.drop 12).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 28).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 44).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 60).take 4).all eval3_46 = true) ∧
    (startState 3 (rootState [2272, 156, 83]) = init3_47) ∧
    (((front3_47.drop 14).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 42).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 70).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 98).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 126).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 154).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 182).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 210).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 238).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 266).take 7).all eval3_47 = true) ∧
    (    run 4 (loadPaint table4_2) (rootState [3712, 368, 204, 163]) = true) ∧
    (    run 4 (loadPaint table4_6) (rootState [3264, 928, 156, 83]) = true) ∧
    (    run 4 (loadPaint table4_10) (rootState [3264, 816, 172, 147]) = true) ∧
    (    run 4 (loadPaint table4_14) (rootState [3264, 688, 396, 106]) = true) ∧
    (    run 4 (loadPaint table4_18) (rootState [3264, 688, 360, 135]) = true) ∧
    (    run 4 (loadPaint table4_22) (rootState [3264, 688, 332, 139]) = true) ∧
    (    run 4 (loadPaint table4_26) (rootState [3264, 688, 300, 90]) = true) ∧
    (    run 4 (loadPaint table4_30) (rootState [3264, 688, 270, 105]) = true) ∧
    (    run 4 (loadPaint table4_34) (rootState [3264, 568, 294, 149]) = true) ∧
    (    run 4 (loadPaint table4_38) (rootState [2272, 1176, 646, 85]) = true) ∧
    (    run 4 (loadPaint table4_42) (rootState [2272, 1176, 596, 135]) = true) ∧
    (    run 4 (loadPaint table4_46) (rootState [2272, 1176, 582, 53]) = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk5 :
    (quadChildren [3840, 240, 142] = []) ∧
    (quadChildren [3712, 480, 156] = [83]) ∧
    (quadChildren [3712, 368, 204] = [163, 43]) ∧
    (quadChildren [3712, 240] = [142, 78, 15]) ∧
    (quadChildren [3712, 120] = [71]) ∧
    (quadChildren [3264, 928, 156] = [114, 99, 83]) ∧
    (quadChildren [3264, 816] = [172, 142, 15]) ∧
    (quadChildren [3264, 688] = [396, 360, 332, 300, 270, 142, 108, 78, 46, 15]) ∧
    (quadChildren [3264, 688, 300] = [139, 99, 90, 83, 75, 27]) ∧
    (quadChildren [3264, 688, 78] = []) ∧
    (quadChildren [3264, 568, 294] = [149]) ∧
    (quadChildren [3264, 568, 39] = []) ∧
    (quadChildren [3264, 184, 71] = []) ∧
    (quadChildren [2272, 1176] = [646, 596, 582, 519, 135, 86, 71]) ∧
    (quadChildren [2272, 1176, 519] = []) ∧
    (quadChildren [2272, 1052] = [147]) ∧
    (quadChildren [2272, 30] = []) ∧
    (    run 3 (loadPaint table3_0) (rootState [3840, 240, 142]) = true) ∧
    (    run 3 (loadPaint table3_4) (rootState [3712, 480, 30]) = true) ∧
    (    run 3 (loadPaint table3_8) (rootState [3712, 368, 15]) = true) ∧
    (    run 3 (loadPaint table3_12) (rootState [3712, 120, 71]) = true) ∧
    (    run 3 (loadPaint table3_16) (rootState [3264, 928, 30]) = true) ∧
    (    run 3 (loadPaint table3_20) (rootState [3264, 688, 396]) = true) ∧
    (    run 3 (loadPaint table3_24) (rootState [3264, 688, 270]) = true) ∧
    (((front3_26.drop 4).take 4).all eval3_26 = true) ∧
    (((front3_26.drop 20).take 4).all eval3_26 = true) ∧
    (((front3_26.drop 36).take 4).all eval3_26 = true) ∧
    (    run 3 (loadPaint table3_29) (rootState [3264, 688, 15]) = true) ∧
    (    run 3 (loadPaint table3_33) (rootState [3264, 568, 135]) = true) ∧
    (((front3_35.drop 4).take 4).all eval3_35 = true) ∧
    (((front3_35.drop 20).take 4).all eval3_35 = true) ∧
    (((front3_35.drop 36).take 4).all eval3_35 = true) ∧
    (((front3_36.drop 0).take 4).all eval3_36 = true) ∧
    (((front3_36.drop 16).take 4).all eval3_36 = true) ∧
    (    run 3 (loadPaint table3_38) (rootState [3264, 184, 39]) = true) ∧
    (((front3_39.drop 8).take 4).all eval3_39 = true) ∧
    (((front3_39.drop 24).take 4).all eval3_39 = true) ∧
    (startState 3 (rootState [2272, 1176, 596]) = init3_40) ∧
    (((front3_40.drop 12).take 4).all eval3_40 = true) ∧
    (((front3_40.drop 28).take 4).all eval3_40 = true) ∧
    (    run 3 (loadPaint table3_42) (rootState [2272, 1176, 519]) = true) ∧
    (((front3_43.drop 3).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 15).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 27).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 39).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 51).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 63).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 75).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 87).take 3).all eval3_43 = true) ∧
    (((front3_43.drop 99).take 3).all eval3_43 = true) ∧
    (startState 3 (rootState [2272, 1176, 86]) = init3_44) ∧
    (((front3_44.drop 6).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 18).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 30).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 42).take 3).all eval3_44 = true) ∧
    (((front3_44.drop 54).take 3).all eval3_44 = true) ∧
    (((front3_46.drop 0).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 16).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 32).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 48).take 4).all eval3_46 = true) ∧
    (((front3_46.drop 64).take 4).all eval3_46 = true) ∧
    (init3_47.frontier 3 8 = front3_47) ∧
    (((front3_47.drop 21).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 49).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 77).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 105).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 133).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 161).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 189).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 217).take 7).all eval3_47 = true) ∧
    (((front3_47.drop 245).take 7).all eval3_47 = true) ∧
    ((front3_47.drop 273).all eval3_47 = true) ∧
    (    run 4 (loadPaint table4_3) (rootState [3712, 368, 204, 43]) = true) ∧
    (    run 4 (loadPaint table4_7) (rootState [3264, 928, 120, 71]) = true) ∧
    (    run 4 (loadPaint table4_11) (rootState [3264, 816, 172, 90]) = true) ∧
    (    run 4 (loadPaint table4_15) (rootState [3264, 688, 396, 99]) = true) ∧
    (    run 4 (loadPaint table4_19) (rootState [3264, 688, 360, 39]) = true) ∧
    (    run 4 (loadPaint table4_23) (rootState [3264, 688, 332, 43]) = true) ∧
    (    run 4 (loadPaint table4_27) (rootState [3264, 688, 300, 83]) = true) ∧
    (    run 4 (loadPaint table4_31) (rootState [3264, 688, 142, 105]) = true) ∧
    (    run 4 (loadPaint table4_35) (rootState [3264, 568, 166, 85]) = true) ∧
    (    run 4 (loadPaint table4_39) (rootState [2272, 1176, 596, 300]) = true) ∧
    (    run 4 (loadPaint table4_43) (rootState [2272, 1176, 596, 46]) = true) ∧
    (    run 4 (loadPaint table4_47) (rootState [2272, 1176, 86, 45]) = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

private theorem nextQuad0 : quadChildren [] = [3840, 3712, 3264, 2272, 240] := grpChk2.1
private theorem nextQuad1 : quadChildren [3840] = [240] := grpChk3.1
private theorem nextQuad2 : quadChildren [3840, 240] = [142, 15] := grpChk4.1
private theorem nextQuad3 : quadChildren [3840, 240, 142] = [] := grpChk5.1
private theorem nextQuad4 : quadChildren [3840, 240, 15] = [] := grpChk2.2.1
private theorem nextQuad5 : quadChildren [3712] = [480, 368, 240, 120] := grpChk3.2.1
private theorem nextQuad6 : quadChildren [3712, 480] = [156, 92, 30] := grpChk4.2.1
private theorem nextQuad7 : quadChildren [3712, 480, 156] = [83] := grpChk5.2.1
private theorem nextQuad8 : quadChildren [3712, 480, 92] = [51] := grpChk2.2.2.1
private theorem nextQuad9 : quadChildren [3712, 480, 30] = [] := grpChk3.2.2.1
private theorem nextQuad10 : quadChildren [3712, 368] = [204, 142, 78, 15] := grpChk4.2.2.1
private theorem nextQuad11 : quadChildren [3712, 368, 204] = [163, 43] := grpChk5.2.2.1
private theorem nextQuad12 : quadChildren [3712, 368, 142] = [] := grpChk2.2.2.2.1
private theorem nextQuad13 : quadChildren [3712, 368, 78] = [] := grpChk3.2.2.2.1
private theorem nextQuad14 : quadChildren [3712, 368, 15] = [] := grpChk4.2.2.2.1
private theorem nextQuad15 : quadChildren [3712, 240] = [142, 78, 15] := grpChk5.2.2.2.1
private theorem nextQuad16 : quadChildren [3712, 240, 142] = [] := grpChk2.2.2.2.2.1
private theorem nextQuad17 : quadChildren [3712, 240, 78] = [] := grpChk3.2.2.2.2.1
private theorem nextQuad18 : quadChildren [3712, 240, 15] = [] := grpChk4.2.2.2.2.1
private theorem nextQuad19 : quadChildren [3712, 120] = [71] := grpChk5.2.2.2.2.1
private theorem nextQuad20 : quadChildren [3712, 120, 71] = [] := grpChk2.2.2.2.2.2.1
private theorem nextQuad21 : quadChildren [3264] = [928, 816, 688, 568, 184, 60] := grpChk3.2.2.2.2.2.1
private theorem nextQuad22 : quadChildren [3264, 928] = [156, 120, 92, 30] := grpChk4.2.2.2.2.2.1
private theorem nextQuad23 : quadChildren [3264, 928, 156] = [114, 99, 83] := grpChk5.2.2.2.2.2.1
private theorem nextQuad24 : quadChildren [3264, 928, 120] = [71, 23] := grpChk2.2.2.2.2.2.2.1
private theorem nextQuad25 : quadChildren [3264, 928, 92] = [51] := grpChk3.2.2.2.2.2.2.1
private theorem nextQuad26 : quadChildren [3264, 928, 30] = [] := grpChk4.2.2.2.2.2.2.1
private theorem nextQuad27 : quadChildren [3264, 816] = [172, 142, 15] := grpChk5.2.2.2.2.2.2.1
private theorem nextQuad28 : quadChildren [3264, 816, 172] = [147, 90, 83, 75] := grpChk2.2.2.2.2.2.2.2.1
private theorem nextQuad29 : quadChildren [3264, 816, 142] = [] := grpChk3.2.2.2.2.2.2.2.1
private theorem nextQuad30 : quadChildren [3264, 816, 15] = [] := grpChk4.2.2.2.2.2.2.2.1
private theorem nextQuad31 : quadChildren [3264, 688] = [396, 360, 332, 300, 270, 142, 108, 78, 46, 15] := grpChk5.2.2.2.2.2.2.2.1
private theorem nextQuad32 : quadChildren [3264, 688, 396] = [106, 99, 43] := grpChk2.2.2.2.2.2.2.2.2.1
private theorem nextQuad33 : quadChildren [3264, 688, 360] = [142, 135, 39, 30, 23] := grpChk3.2.2.2.2.2.2.2.2.1
private theorem nextQuad34 : quadChildren [3264, 688, 332] = [139, 43] := grpChk4.2.2.2.2.2.2.2.2.1
private theorem nextQuad35 : quadChildren [3264, 688, 300] = [139, 99, 90, 83, 75, 27] := grpChk5.2.2.2.2.2.2.2.2.1
private theorem nextQuad36 : quadChildren [3264, 688, 270] = [105] := grpChk2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad37 : quadChildren [3264, 688, 142] = [105] := grpChk3.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad38 : quadChildren [3264, 688, 108] = [83, 27] := grpChk4.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad39 : quadChildren [3264, 688, 78] = [] := grpChk5.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad40 : quadChildren [3264, 688, 46] = [] := grpChk2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad41 : quadChildren [3264, 688, 15] = [] := grpChk3.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad42 : quadChildren [3264, 568] = [294, 263, 166, 135, 39] := grpChk4.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad43 : quadChildren [3264, 568, 294] = [149] := grpChk5.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad44 : quadChildren [3264, 568, 263] = [] := grpChk2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad45 : quadChildren [3264, 568, 166] = [85] := grpChk3.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad46 : quadChildren [3264, 568, 135] = [] := grpChk4.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad47 : quadChildren [3264, 568, 39] = [] := grpChk5.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad48 : quadChildren [3264, 184] = [135, 102, 71, 39] := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad49 : quadChildren [3264, 184, 135] = [] := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad50 : quadChildren [3264, 184, 102] = [] := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad51 : quadChildren [3264, 184, 71] = [] := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad52 : quadChildren [3264, 184, 39] = [] := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad53 : quadChildren [3264, 60] = [] := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad54 : quadChildren [2272] = [1176, 1052, 156, 30] := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad55 : quadChildren [2272, 1176] = [646, 596, 582, 519, 135, 86, 71] := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad56 : quadChildren [2272, 1176, 646] = [340, 337, 85] := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad57 : quadChildren [2272, 1176, 596] = [300, 298, 291, 135, 46, 43] := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad58 : quadChildren [2272, 1176, 582] = [277, 53] := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad59 : quadChildren [2272, 1176, 519] = [] := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad60 : quadChildren [2272, 1176, 135] = [] := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad61 : quadChildren [2272, 1176, 86] = [45] := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad62 : quadChildren [2272, 1176, 71] = [] := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad63 : quadChildren [2272, 1052] = [147] := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad64 : quadChildren [2272, 1052, 147] = [] := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad65 : quadChildren [2272, 156] = [83] := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad66 : quadChildren [2272, 156, 83] = [] := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad67 : quadChildren [2272, 30] = [] := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad68 : quadChildren [240] = [142, 15] := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad69 : quadChildren [240, 142] = [] := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem nextQuad70 : quadChildren [240, 15] = [] := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_0 :     run 3 (loadPaint table3_0) (rootState [3840, 240, 142]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_1 :     run 3 (loadPaint table3_1) (rootState [3840, 240, 15]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_2 :     run 3 (loadPaint table3_2) (rootState [3712, 480, 156]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_3 :     run 3 (loadPaint table3_3) (rootState [3712, 480, 92]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_4 :     run 3 (loadPaint table3_4) (rootState [3712, 480, 30]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_5 :     run 3 (loadPaint table3_5) (rootState [3712, 368, 204]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_6 :     run 3 (loadPaint table3_6) (rootState [3712, 368, 142]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_7 :     run 3 (loadPaint table3_7) (rootState [3712, 368, 78]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_8 :     run 3 (loadPaint table3_8) (rootState [3712, 368, 15]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_9 :     run 3 (loadPaint table3_9) (rootState [3712, 240, 142]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_10 :     run 3 (loadPaint table3_10) (rootState [3712, 240, 78]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_11 :     run 3 (loadPaint table3_11) (rootState [3712, 240, 15]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_12 :     run 3 (loadPaint table3_12) (rootState [3712, 120, 71]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_13 :     run 3 (loadPaint table3_13) (rootState [3264, 928, 156]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_14 :     run 3 (loadPaint table3_14) (rootState [3264, 928, 120]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_15 :     run 3 (loadPaint table3_15) (rootState [3264, 928, 92]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_16 :     run 3 (loadPaint table3_16) (rootState [3264, 928, 30]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_17 :     run 3 (loadPaint table3_17) (rootState [3264, 816, 172]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_18 :     run 3 (loadPaint table3_18) (rootState [3264, 816, 142]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_19 :     run 3 (loadPaint table3_19) (rootState [3264, 816, 15]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_20 :     run 3 (loadPaint table3_20) (rootState [3264, 688, 396]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_21 :     run 3 (loadPaint table3_21) (rootState [3264, 688, 360]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_22 :     run 3 (loadPaint table3_22) (rootState [3264, 688, 332]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_23 :     run 3 (loadPaint table3_23) (rootState [3264, 688, 300]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_24 :     run 3 (loadPaint table3_24) (rootState [3264, 688, 270]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_25 :     run 3 (loadPaint table3_25) (rootState [3264, 688, 142]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_26_eq : startState 3 (rootState [3264, 688, 108]) = init3_26 := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_0 : ((front3_26.drop 0).take 4).all eval3_26 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_1 : ((front3_26.drop 4).take 4).all eval3_26 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_2 : ((front3_26.drop 8).take 4).all eval3_26 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_3 : ((front3_26.drop 12).take 4).all eval3_26 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_4 : ((front3_26.drop 16).take 4).all eval3_26 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_5 : ((front3_26.drop 20).take 4).all eval3_26 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_6 : ((front3_26.drop 24).take 4).all eval3_26 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_7 : ((front3_26.drop 28).take 4).all eval3_26 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_8 : ((front3_26.drop 32).take 4).all eval3_26 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_9 : ((front3_26.drop 36).take 4).all eval3_26 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_26_10 : (front3_26.drop 40).all eval3_26 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_27 :     run 3 (loadPaint table3_27) (rootState [3264, 688, 78]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_28 :     run 3 (loadPaint table3_28) (rootState [3264, 688, 46]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_29 :     run 3 (loadPaint table3_29) (rootState [3264, 688, 15]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_30 :     run 3 (loadPaint table3_30) (rootState [3264, 568, 294]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_31 :     run 3 (loadPaint table3_31) (rootState [3264, 568, 263]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_32 :     run 3 (loadPaint table3_32) (rootState [3264, 568, 166]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_33 :     run 3 (loadPaint table3_33) (rootState [3264, 568, 135]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_34 :     run 3 (loadPaint table3_34) (rootState [3264, 568, 39]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_35_eq : startState 3 (rootState [3264, 184, 135]) = init3_35 := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_0 : ((front3_35.drop 0).take 4).all eval3_35 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_1 : ((front3_35.drop 4).take 4).all eval3_35 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_2 : ((front3_35.drop 8).take 4).all eval3_35 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_3 : ((front3_35.drop 12).take 4).all eval3_35 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_4 : ((front3_35.drop 16).take 4).all eval3_35 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_5 : ((front3_35.drop 20).take 4).all eval3_35 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_6 : ((front3_35.drop 24).take 4).all eval3_35 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_7 : ((front3_35.drop 28).take 4).all eval3_35 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_8 : ((front3_35.drop 32).take 4).all eval3_35 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_9 : ((front3_35.drop 36).take 4).all eval3_35 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_10 : ((front3_35.drop 40).take 4).all eval3_35 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_35_11 : (front3_35.drop 44).all eval3_35 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_36_eq : startState 3 (rootState [3264, 184, 102]) = init3_36 := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_36_0 : ((front3_36.drop 0).take 4).all eval3_36 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_36_1 : ((front3_36.drop 4).take 4).all eval3_36 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_36_2 : ((front3_36.drop 8).take 4).all eval3_36 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_36_3 : ((front3_36.drop 12).take 4).all eval3_36 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_36_4 : ((front3_36.drop 16).take 4).all eval3_36 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_36_5 : ((front3_36.drop 20).take 4).all eval3_36 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_36_6 : (front3_36.drop 24).all eval3_36 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_37 :     run 3 (loadPaint table3_37) (rootState [3264, 184, 71]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_38 :     run 3 (loadPaint table3_38) (rootState [3264, 184, 39]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_39_eq : startState 3 (rootState [2272, 1176, 646]) = init3_39 := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_0 : ((front3_39.drop 0).take 4).all eval3_39 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_1 : ((front3_39.drop 4).take 4).all eval3_39 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_2 : ((front3_39.drop 8).take 4).all eval3_39 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_3 : ((front3_39.drop 12).take 4).all eval3_39 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_4 : ((front3_39.drop 16).take 4).all eval3_39 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_5 : ((front3_39.drop 20).take 4).all eval3_39 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_6 : ((front3_39.drop 24).take 4).all eval3_39 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_7 : ((front3_39.drop 28).take 4).all eval3_39 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_8 : ((front3_39.drop 32).take 4).all eval3_39 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_39_9 : (front3_39.drop 36).all eval3_39 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_40_eq : startState 3 (rootState [2272, 1176, 596]) = init3_40 := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_0 : ((front3_40.drop 0).take 4).all eval3_40 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_1 : ((front3_40.drop 4).take 4).all eval3_40 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_2 : ((front3_40.drop 8).take 4).all eval3_40 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_3 : ((front3_40.drop 12).take 4).all eval3_40 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_4 : ((front3_40.drop 16).take 4).all eval3_40 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_5 : ((front3_40.drop 20).take 4).all eval3_40 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_6 : ((front3_40.drop 24).take 4).all eval3_40 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_7 : ((front3_40.drop 28).take 4).all eval3_40 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_8 : ((front3_40.drop 32).take 4).all eval3_40 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_40_9 : (front3_40.drop 36).all eval3_40 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_41 :     run 3 (loadPaint table3_41) (rootState [2272, 1176, 582]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_42 :     run 3 (loadPaint table3_42) (rootState [2272, 1176, 519]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_43_eq : startState 3 (rootState [2272, 1176, 135]) = init3_43 := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem front3_43_eq : init3_43.frontier 3 4 = front3_43 := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_0 : ((front3_43.drop 0).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_1 : ((front3_43.drop 3).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_2 : ((front3_43.drop 6).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_3 : ((front3_43.drop 9).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_4 : ((front3_43.drop 12).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_5 : ((front3_43.drop 15).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_6 : ((front3_43.drop 18).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_7 : ((front3_43.drop 21).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_8 : ((front3_43.drop 24).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_9 : ((front3_43.drop 27).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_10 : ((front3_43.drop 30).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_11 : ((front3_43.drop 33).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_12 : ((front3_43.drop 36).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_13 : ((front3_43.drop 39).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_14 : ((front3_43.drop 42).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_15 : ((front3_43.drop 45).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_16 : ((front3_43.drop 48).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_17 : ((front3_43.drop 51).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_18 : ((front3_43.drop 54).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_19 : ((front3_43.drop 57).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_20 : ((front3_43.drop 60).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_21 : ((front3_43.drop 63).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_22 : ((front3_43.drop 66).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_23 : ((front3_43.drop 69).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_24 : ((front3_43.drop 72).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_25 : ((front3_43.drop 75).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_26 : ((front3_43.drop 78).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_27 : ((front3_43.drop 81).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_28 : ((front3_43.drop 84).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_29 : ((front3_43.drop 87).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_30 : ((front3_43.drop 90).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_31 : ((front3_43.drop 93).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_32 : ((front3_43.drop 96).take 3).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_33 : ((front3_43.drop 99).take 3).all eval3_43 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_34 : ((front3_43.drop 102).take 3).all eval3_43 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_35 : ((front3_43.drop 105).take 3).all eval3_43 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_43_36 : (front3_43.drop 108).all eval3_43 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_44_eq : startState 3 (rootState [2272, 1176, 86]) = init3_44 := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem front3_44_eq : init3_44.frontier 3 3 = front3_44 := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_0 : ((front3_44.drop 0).take 3).all eval3_44 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_1 : ((front3_44.drop 3).take 3).all eval3_44 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_2 : ((front3_44.drop 6).take 3).all eval3_44 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_3 : ((front3_44.drop 9).take 3).all eval3_44 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_4 : ((front3_44.drop 12).take 3).all eval3_44 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_5 : ((front3_44.drop 15).take 3).all eval3_44 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_6 : ((front3_44.drop 18).take 3).all eval3_44 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_7 : ((front3_44.drop 21).take 3).all eval3_44 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_8 : ((front3_44.drop 24).take 3).all eval3_44 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_9 : ((front3_44.drop 27).take 3).all eval3_44 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_10 : ((front3_44.drop 30).take 3).all eval3_44 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_11 : ((front3_44.drop 33).take 3).all eval3_44 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_12 : ((front3_44.drop 36).take 3).all eval3_44 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_13 : ((front3_44.drop 39).take 3).all eval3_44 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_14 : ((front3_44.drop 42).take 3).all eval3_44 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_15 : ((front3_44.drop 45).take 3).all eval3_44 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_16 : ((front3_44.drop 48).take 3).all eval3_44 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_17 : ((front3_44.drop 51).take 3).all eval3_44 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_18 : ((front3_44.drop 54).take 3).all eval3_44 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_44_19 : (front3_44.drop 57).all eval3_44 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan3_45 :     run 3 (loadPaint table3_45) (rootState [2272, 1176, 71]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_46_eq : startState 3 (rootState [2272, 1052, 147]) = init3_46 := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_0 : ((front3_46.drop 0).take 4).all eval3_46 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_1 : ((front3_46.drop 4).take 4).all eval3_46 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_2 : ((front3_46.drop 8).take 4).all eval3_46 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_3 : ((front3_46.drop 12).take 4).all eval3_46 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_4 : ((front3_46.drop 16).take 4).all eval3_46 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_5 : ((front3_46.drop 20).take 4).all eval3_46 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_6 : ((front3_46.drop 24).take 4).all eval3_46 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_7 : ((front3_46.drop 28).take 4).all eval3_46 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_8 : ((front3_46.drop 32).take 4).all eval3_46 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_9 : ((front3_46.drop 36).take 4).all eval3_46 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_10 : ((front3_46.drop 40).take 4).all eval3_46 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_11 : ((front3_46.drop 44).take 4).all eval3_46 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_12 : ((front3_46.drop 48).take 4).all eval3_46 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_13 : ((front3_46.drop 52).take 4).all eval3_46 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_14 : ((front3_46.drop 56).take 4).all eval3_46 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_15 : ((front3_46.drop 60).take 4).all eval3_46 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_16 : ((front3_46.drop 64).take 4).all eval3_46 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_17 : ((front3_46.drop 68).take 4).all eval3_46 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_46_18 : (front3_46.drop 72).all eval3_46 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem init3_47_eq : startState 3 (rootState [2272, 156, 83]) = init3_47 := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem front3_47_eq : init3_47.frontier 3 8 = front3_47 := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_0 : ((front3_47.drop 0).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_1 : ((front3_47.drop 7).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_2 : ((front3_47.drop 14).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_3 : ((front3_47.drop 21).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_4 : ((front3_47.drop 28).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_5 : ((front3_47.drop 35).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_6 : ((front3_47.drop 42).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_7 : ((front3_47.drop 49).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_8 : ((front3_47.drop 56).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_9 : ((front3_47.drop 63).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_10 : ((front3_47.drop 70).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_11 : ((front3_47.drop 77).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_12 : ((front3_47.drop 84).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_13 : ((front3_47.drop 91).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_14 : ((front3_47.drop 98).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_15 : ((front3_47.drop 105).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_16 : ((front3_47.drop 112).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_17 : ((front3_47.drop 119).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_18 : ((front3_47.drop 126).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_19 : ((front3_47.drop 133).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_20 : ((front3_47.drop 140).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_21 : ((front3_47.drop 147).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_22 : ((front3_47.drop 154).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_23 : ((front3_47.drop 161).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_24 : ((front3_47.drop 168).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_25 : ((front3_47.drop 175).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_26 : ((front3_47.drop 182).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_27 : ((front3_47.drop 189).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_28 : ((front3_47.drop 196).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_29 : ((front3_47.drop 203).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_30 : ((front3_47.drop 210).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_31 : ((front3_47.drop 217).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_32 : ((front3_47.drop 224).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_33 : ((front3_47.drop 231).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_34 : ((front3_47.drop 238).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_35 : ((front3_47.drop 245).take 7).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_36 : ((front3_47.drop 252).take 7).all eval3_47 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_37 : ((front3_47.drop 259).take 7).all eval3_47 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_38 : ((front3_47.drop 266).take 7).all eval3_47 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem seg3_47_39 : (front3_47.drop 273).all eval3_47 = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_0 :     run 4 (loadPaint table4_0) (rootState [3712, 480, 156, 83]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_1 :     run 4 (loadPaint table4_1) (rootState [3712, 480, 92, 51]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_2 :     run 4 (loadPaint table4_2) (rootState [3712, 368, 204, 163]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_3 :     run 4 (loadPaint table4_3) (rootState [3712, 368, 204, 43]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_4 :     run 4 (loadPaint table4_4) (rootState [3264, 928, 156, 114]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_5 :     run 4 (loadPaint table4_5) (rootState [3264, 928, 156, 99]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_6 :     run 4 (loadPaint table4_6) (rootState [3264, 928, 156, 83]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_7 :     run 4 (loadPaint table4_7) (rootState [3264, 928, 120, 71]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_8 :     run 4 (loadPaint table4_8) (rootState [3264, 928, 120, 23]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_9 :     run 4 (loadPaint table4_9) (rootState [3264, 928, 92, 51]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_10 :     run 4 (loadPaint table4_10) (rootState [3264, 816, 172, 147]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_11 :     run 4 (loadPaint table4_11) (rootState [3264, 816, 172, 90]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_12 :     run 4 (loadPaint table4_12) (rootState [3264, 816, 172, 83]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_13 :     run 4 (loadPaint table4_13) (rootState [3264, 816, 172, 75]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_14 :     run 4 (loadPaint table4_14) (rootState [3264, 688, 396, 106]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_15 :     run 4 (loadPaint table4_15) (rootState [3264, 688, 396, 99]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_16 :     run 4 (loadPaint table4_16) (rootState [3264, 688, 396, 43]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_17 :     run 4 (loadPaint table4_17) (rootState [3264, 688, 360, 142]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_18 :     run 4 (loadPaint table4_18) (rootState [3264, 688, 360, 135]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_19 :     run 4 (loadPaint table4_19) (rootState [3264, 688, 360, 39]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_20 :     run 4 (loadPaint table4_20) (rootState [3264, 688, 360, 30]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_21 :     run 4 (loadPaint table4_21) (rootState [3264, 688, 360, 23]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_22 :     run 4 (loadPaint table4_22) (rootState [3264, 688, 332, 139]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_23 :     run 4 (loadPaint table4_23) (rootState [3264, 688, 332, 43]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_24 :     run 4 (loadPaint table4_24) (rootState [3264, 688, 300, 139]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_25 :     run 4 (loadPaint table4_25) (rootState [3264, 688, 300, 99]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_26 :     run 4 (loadPaint table4_26) (rootState [3264, 688, 300, 90]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_27 :     run 4 (loadPaint table4_27) (rootState [3264, 688, 300, 83]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_28 :     run 4 (loadPaint table4_28) (rootState [3264, 688, 300, 75]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_29 :     run 4 (loadPaint table4_29) (rootState [3264, 688, 300, 27]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_30 :     run 4 (loadPaint table4_30) (rootState [3264, 688, 270, 105]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_31 :     run 4 (loadPaint table4_31) (rootState [3264, 688, 142, 105]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_32 :     run 4 (loadPaint table4_32) (rootState [3264, 688, 108, 83]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_33 :     run 4 (loadPaint table4_33) (rootState [3264, 688, 108, 27]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_34 :     run 4 (loadPaint table4_34) (rootState [3264, 568, 294, 149]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_35 :     run 4 (loadPaint table4_35) (rootState [3264, 568, 166, 85]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_36 :     run 4 (loadPaint table4_36) (rootState [2272, 1176, 646, 340]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_37 :     run 4 (loadPaint table4_37) (rootState [2272, 1176, 646, 337]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_38 :     run 4 (loadPaint table4_38) (rootState [2272, 1176, 646, 85]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_39 :     run 4 (loadPaint table4_39) (rootState [2272, 1176, 596, 300]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_40 :     run 4 (loadPaint table4_40) (rootState [2272, 1176, 596, 298]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_41 :     run 4 (loadPaint table4_41) (rootState [2272, 1176, 596, 291]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_42 :     run 4 (loadPaint table4_42) (rootState [2272, 1176, 596, 135]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_43 :     run 4 (loadPaint table4_43) (rootState [2272, 1176, 596, 46]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem scan4_44 :     run 4 (loadPaint table4_44) (rootState [2272, 1176, 596, 43]) = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem scan4_45 :     run 4 (loadPaint table4_45) (rootState [2272, 1176, 582, 277]) = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem scan4_46 :     run 4 (loadPaint table4_46) (rootState [2272, 1176, 582, 53]) = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem scan4_47 :     run 4 (loadPaint table4_47) (rootState [2272, 1176, 86, 45]) = true := grpChk5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma roots_exact3 : (roots 3).map Prod.fst = roots3 := by
  simp only [roots_names, roots3, rootNames, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.cons_append, List.append_nil, List.cons.injEq, and_true, List.nil_eq, List.append_assoc,
    nextQuad0, nextQuad1, nextQuad2, nextQuad3, nextQuad4, nextQuad5, nextQuad6, nextQuad7,
    nextQuad8, nextQuad9, nextQuad10, nextQuad11, nextQuad12, nextQuad13, nextQuad14, nextQuad15,
    nextQuad16, nextQuad17, nextQuad18, nextQuad19, nextQuad20, nextQuad21, nextQuad22, nextQuad23,
    nextQuad24, nextQuad25, nextQuad26, nextQuad27, nextQuad28, nextQuad29, nextQuad30, nextQuad31,
    nextQuad32, nextQuad33, nextQuad34, nextQuad35, nextQuad36, nextQuad37, nextQuad38, nextQuad39,
    nextQuad40, nextQuad41, nextQuad42, nextQuad43, nextQuad44, nextQuad45, nextQuad46, nextQuad47,
    nextQuad48, nextQuad49, nextQuad50, nextQuad51, nextQuad52, nextQuad53, nextQuad54, nextQuad55,
    nextQuad56, nextQuad57, nextQuad58, nextQuad59, nextQuad60, nextQuad61, nextQuad62, nextQuad63,
    nextQuad64, nextQuad65, nextQuad66, nextQuad67, nextQuad68, nextQuad69, nextQuad70]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_26 : run 3 (loadPaint table3_26) (rootState [3264, 688, 108]) = true := by
  rw [run_eq_frontier _ _ 4,init3_26_eq]
  change (front3_26.drop 0).all eval3_26 = true
  rw [all_take_drop _ _ 4,seg3_26_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_8,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_26_9,Bool.true_and,List.drop_drop]
  exact seg3_26_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_35 : run 3 (loadPaint table3_35) (rootState [3264, 184, 135]) = true := by
  rw [run_eq_frontier _ _ 5,init3_35_eq]
  change (front3_35.drop 0).all eval3_35 = true
  rw [all_take_drop _ _ 4,seg3_35_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_8,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_9,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_35_10,Bool.true_and,List.drop_drop]
  exact seg3_35_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_36 : run 3 (loadPaint table3_36) (rootState [3264, 184, 102]) = true := by
  rw [run_eq_frontier _ _ 3,init3_36_eq]
  change (front3_36.drop 0).all eval3_36 = true
  rw [all_take_drop _ _ 4,seg3_36_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_36_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_36_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_36_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_36_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_36_5,Bool.true_and,List.drop_drop]
  exact seg3_36_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_39 : run 3 (loadPaint table3_39) (rootState [2272, 1176, 646]) = true := by
  rw [run_eq_frontier _ _ 3,init3_39_eq]
  change (front3_39.drop 0).all eval3_39 = true
  rw [all_take_drop _ _ 4,seg3_39_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_39_8,Bool.true_and,List.drop_drop]
  exact seg3_39_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_40 : run 3 (loadPaint table3_40) (rootState [2272, 1176, 596]) = true := by
  rw [run_eq_frontier _ _ 3,init3_40_eq]
  change (front3_40.drop 0).all eval3_40 = true
  rw [all_take_drop _ _ 4,seg3_40_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_40_8,Bool.true_and,List.drop_drop]
  exact seg3_40_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_43 : run 3 (loadPaint table3_43) (rootState [2272, 1176, 135]) = true := by
  rw [run_eq_frontier _ _ 4,init3_43_eq,front3_43_eq]
  change (front3_43.drop 0).all eval3_43 = true
  rw [all_take_drop _ _ 3,seg3_43_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_8,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_9,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_10,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_11,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_12,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_13,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_14,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_15,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_16,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_17,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_18,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_19,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_20,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_21,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_22,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_23,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_24,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_25,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_26,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_27,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_28,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_29,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_30,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_31,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_32,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_33,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_34,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_43_35,Bool.true_and,List.drop_drop]
  exact seg3_43_36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_44 : run 3 (loadPaint table3_44) (rootState [2272, 1176, 86]) = true := by
  rw [run_eq_frontier _ _ 3,init3_44_eq,front3_44_eq]
  change (front3_44.drop 0).all eval3_44 = true
  rw [all_take_drop _ _ 3,seg3_44_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_8,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_9,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_10,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_11,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_12,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_13,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_14,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_15,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_16,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_17,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 3,seg3_44_18,Bool.true_and,List.drop_drop]
  exact seg3_44_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_46 : run 3 (loadPaint table3_46) (rootState [2272, 1052, 147]) = true := by
  rw [run_eq_frontier _ _ 7,init3_46_eq]
  change (front3_46.drop 0).all eval3_46 = true
  rw [all_take_drop _ _ 4,seg3_46_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_8,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_9,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_10,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_11,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_12,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_13,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_14,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_15,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_16,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 4,seg3_46_17,Bool.true_and,List.drop_drop]
  exact seg3_46_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma scan3_47 : run 3 (loadPaint table3_47) (rootState [2272, 156, 83]) = true := by
  rw [run_eq_frontier _ _ 8,init3_47_eq,front3_47_eq]
  change (front3_47.drop 0).all eval3_47 = true
  rw [all_take_drop _ _ 7,seg3_47_0,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_1,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_2,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_3,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_4,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_5,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_6,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_7,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_8,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_9,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_10,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_11,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_12,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_13,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_14,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_15,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_16,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_17,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_18,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_19,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_20,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_21,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_22,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_23,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_24,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_25,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_26,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_27,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_28,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_29,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_30,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_31,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_32,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_33,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_34,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_35,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_36,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_37,Bool.true_and,List.drop_drop]
  rw [all_take_drop _ _ 7,seg3_47_38,Bool.true_and,List.drop_drop]
  exact seg3_47_39

private lemma checked3 : ∀ bs ∈ (roots 3).map Prod.fst, ∃ table, run 3 (loadPaint table) (rootState bs) = true := by
  intro bs hb
  rw [roots_exact3] at hb
  simp only [roots3, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,scan3_0⟩
  · exact ⟨_,scan3_1⟩
  · exact ⟨_,scan3_2⟩
  · exact ⟨_,scan3_3⟩
  · exact ⟨_,scan3_4⟩
  · exact ⟨_,scan3_5⟩
  · exact ⟨_,scan3_6⟩
  · exact ⟨_,scan3_7⟩
  · exact ⟨_,scan3_8⟩
  · exact ⟨_,scan3_9⟩
  · exact ⟨_,scan3_10⟩
  · exact ⟨_,scan3_11⟩
  · exact ⟨_,scan3_12⟩
  · exact ⟨_,scan3_13⟩
  · exact ⟨_,scan3_14⟩
  · exact ⟨_,scan3_15⟩
  · exact ⟨_,scan3_16⟩
  · exact ⟨_,scan3_17⟩
  · exact ⟨_,scan3_18⟩
  · exact ⟨_,scan3_19⟩
  · exact ⟨_,scan3_20⟩
  · exact ⟨_,scan3_21⟩
  · exact ⟨_,scan3_22⟩
  · exact ⟨_,scan3_23⟩
  · exact ⟨_,scan3_24⟩
  · exact ⟨_,scan3_25⟩
  · exact ⟨_,scan3_26⟩
  · exact ⟨_,scan3_27⟩
  · exact ⟨_,scan3_28⟩
  · exact ⟨_,scan3_29⟩
  · exact ⟨_,scan3_30⟩
  · exact ⟨_,scan3_31⟩
  · exact ⟨_,scan3_32⟩
  · exact ⟨_,scan3_33⟩
  · exact ⟨_,scan3_34⟩
  · exact ⟨_,scan3_35⟩
  · exact ⟨_,scan3_36⟩
  · exact ⟨_,scan3_37⟩
  · exact ⟨_,scan3_38⟩
  · exact ⟨_,scan3_39⟩
  · exact ⟨_,scan3_40⟩
  · exact ⟨_,scan3_41⟩
  · exact ⟨_,scan3_42⟩
  · exact ⟨_,scan3_43⟩
  · exact ⟨_,scan3_44⟩
  · exact ⟨_,scan3_45⟩
  · exact ⟨_,scan3_46⟩
  · exact ⟨_,scan3_47⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma roots_exact4 : (roots 4).map Prod.fst = roots4 := by
  simp only [roots_names, roots4, rootNames, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.cons_append, List.append_nil, List.cons.injEq, and_true, List.nil_eq, List.append_assoc,
    nextQuad0, nextQuad1, nextQuad2, nextQuad3, nextQuad4, nextQuad5, nextQuad6, nextQuad7,
    nextQuad8, nextQuad9, nextQuad10, nextQuad11, nextQuad12, nextQuad13, nextQuad14, nextQuad15,
    nextQuad16, nextQuad17, nextQuad18, nextQuad19, nextQuad20, nextQuad21, nextQuad22, nextQuad23,
    nextQuad24, nextQuad25, nextQuad26, nextQuad27, nextQuad28, nextQuad29, nextQuad30, nextQuad31,
    nextQuad32, nextQuad33, nextQuad34, nextQuad35, nextQuad36, nextQuad37, nextQuad38, nextQuad39,
    nextQuad40, nextQuad41, nextQuad42, nextQuad43, nextQuad44, nextQuad45, nextQuad46, nextQuad47,
    nextQuad48, nextQuad49, nextQuad50, nextQuad51, nextQuad52, nextQuad53, nextQuad54, nextQuad55,
    nextQuad56, nextQuad57, nextQuad58, nextQuad59, nextQuad60, nextQuad61, nextQuad62, nextQuad63,
    nextQuad64, nextQuad65, nextQuad66, nextQuad67, nextQuad68, nextQuad69, nextQuad70]

private lemma checked4 : ∀ bs ∈ (roots 4).map Prod.fst, ∃ table, run 4 (loadPaint table) (rootState bs) = true := by
  intro bs hb
  rw [roots_exact4] at hb
  simp only [roots4, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,scan4_0⟩
  · exact ⟨_,scan4_1⟩
  · exact ⟨_,scan4_2⟩
  · exact ⟨_,scan4_3⟩
  · exact ⟨_,scan4_4⟩
  · exact ⟨_,scan4_5⟩
  · exact ⟨_,scan4_6⟩
  · exact ⟨_,scan4_7⟩
  · exact ⟨_,scan4_8⟩
  · exact ⟨_,scan4_9⟩
  · exact ⟨_,scan4_10⟩
  · exact ⟨_,scan4_11⟩
  · exact ⟨_,scan4_12⟩
  · exact ⟨_,scan4_13⟩
  · exact ⟨_,scan4_14⟩
  · exact ⟨_,scan4_15⟩
  · exact ⟨_,scan4_16⟩
  · exact ⟨_,scan4_17⟩
  · exact ⟨_,scan4_18⟩
  · exact ⟨_,scan4_19⟩
  · exact ⟨_,scan4_20⟩
  · exact ⟨_,scan4_21⟩
  · exact ⟨_,scan4_22⟩
  · exact ⟨_,scan4_23⟩
  · exact ⟨_,scan4_24⟩
  · exact ⟨_,scan4_25⟩
  · exact ⟨_,scan4_26⟩
  · exact ⟨_,scan4_27⟩
  · exact ⟨_,scan4_28⟩
  · exact ⟨_,scan4_29⟩
  · exact ⟨_,scan4_30⟩
  · exact ⟨_,scan4_31⟩
  · exact ⟨_,scan4_32⟩
  · exact ⟨_,scan4_33⟩
  · exact ⟨_,scan4_34⟩
  · exact ⟨_,scan4_35⟩
  · exact ⟨_,scan4_36⟩
  · exact ⟨_,scan4_37⟩
  · exact ⟨_,scan4_38⟩
  · exact ⟨_,scan4_39⟩
  · exact ⟨_,scan4_40⟩
  · exact ⟨_,scan4_41⟩
  · exact ⟨_,scan4_42⟩
  · exact ⟨_,scan4_43⟩
  · exact ⟨_,scan4_44⟩
  · exact ⟨_,scan4_45⟩
  · exact ⟨_,scan4_46⟩
  · exact ⟨_,scan4_47⟩

end E19TwentyFour

open E19TwentyFour in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro L S ho he hq3 hq4 hk hsum hfull
  obtain ⟨e,hE,cs,hmax,hn,hlen,hm⟩ := normalize ho
  rcases (show (quads L).card = 3 ∨ (quads L).card = 4 by omega) with hq | hq
  · have hh := makeSetup ho he hq (by decide) (by decide) (by omega) hsum
      (fun hv => by simpa [hq] using hfull hv) hE
    exact run_of_checked hh checked3 hmax hn hm (hlen.trans hq)
  · have hh := makeSetup ho he hq (by decide) (by decide) (by omega) hsum
      (fun hv => (by have := (hfull hv).2.2; omega)) hE
    exact run_of_checked hh checked4 hmax hn hm (hlen.trans hq)
