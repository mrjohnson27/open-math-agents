import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1

/-!
This size profile has a finite incidence-matrix verification.
We normalize by row and column permutations, enumerate linear extensions,
and check a coloring of the completed set of blocks at every surviving leaf.
-/

namespace E19PentadMatrix
open Finset

private abbrev Lane := Nat × List Nat
private abbrev Paint := List Lane

private def addLane (m : Nat) (a : Lane) : Lane := (m ||| a.1, m :: a.2)

private def put (m : Nat) : Nat → Paint → Option Paint
  | _, [] => none
  | 0, a :: l => if m &&& a.1 == 0 then some (addLane m a :: l) else none
  | c+1, a :: l => (put m c l).map (a :: ·)

private def choices (m : Nat) : Paint → List Paint
  | [] => []
  | a :: l =>
      (if m &&& a.1 == 0 then [addLane m a :: l] else []) ++
      (if a.1 == 0 then [] else (choices m l).map (a :: ·))

private def smallSearch : List Nat → Paint → Option Paint
  | [], p => some p
  | m :: ms, p => (choices m p).findSome? (smallSearch ms)

private def forced : List Nat → Nat → Paint → Option Paint
  | [], _, p => some p
  | m :: ms, w, p => (put m (w % 12) p).bind (forced ms (w / 12))

private def emptyPaint (k : Nat) : Paint := List.replicate k (0, [])

private def countBits (w : Nat) : Nat := w.bitIndices.length


private def freeRow (bs : List Nat) (i : Nat) : Nat :=
  bs.foldr (fun b a => if b.testBit i then a &&& (b ^^^ 4095) else a) 4095

private def freeRows (bs : List Nat) : List Nat := (List.range 12).map (freeRow bs)

private def cliques (fs : List Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => [0]
  | k+1, n, avail =>
      ((List.range n).filter fun i => avail.testBit i).flatMap fun i =>
        (cliques fs k i (avail &&& fs[i]?.getD 0)).map (fun w => w ||| 2^i)
private def fullMasks (bs : List Nat) : List Nat :=
  bs ++ cliques (freeRows bs) 2 12 4095

private def stableBit (b : Nat) (l : List (Fin 12)) : List (Fin 12) :=
  (l.filter fun v => !b.testBit v.val) ++ (l.filter fun v => b.testBit v.val)

private def rowPerm (bs : List Nat) : List (Fin 12) :=
  bs.foldr stableBit (List.finRange 12)

private def movedMask (p : List (Fin 12)) (b : Nat) : Nat :=
  p.foldr (fun x a => Nat.bit (b.testBit x.val) a) 0

private def rowImprove (bs : List Nat) (limit : Nat) : List Nat :=
  bs.map (movedMask (rowPerm (bs.take limit)))

private def swapAt (bs : List Nat) (i : Nat) : List Nat :=
  (bs.set i (bs[i+1]?.getD 0)).set (i+1) (bs[i]?.getD 0)

private def strictLex : List Nat → List Nat → Bool
  | b::bs, c::cs => if b == c then strictLex bs cs else b < c
  | _, _ => false

private def canon (bs ss : List Nat) : Bool :=
  (List.range (bs.length-1)).all fun i =>
    ss[i]? != ss[i+1]? || !strictLex bs (rowImprove (swapAt bs i) (i+2))

private def inspect (bs ss : List Nat) (i : Nat) : Option (List Nat) :=
  if i < bs.length-1 && ss[i]? == ss[i+1]? then some (rowImprove (swapAt bs i) (i+2))
  else none

private def compareNew (bs ss : List Nat) (seen : List Nat) : List (Nat × List Nat) :=
  ((bs.length-2) :: seen).filterMap (fun i => (inspect bs ss i).map (i, ·))

private def nextActive (bs : List Nat) (reports : List (Nat × List Nat)) : List Nat :=
  (reports.filter fun x => x.2 == bs).map Prod.fst

private def active : List Nat → List Nat → List Nat
  | b :: bs, sz :: ss =>
      let reports := compareNew (b :: bs).reverse (sz :: ss).reverse (active bs ss)
      nextActive (b :: bs).reverse reports
  | _, _ => []

private structure Node where
  rev : List Nat
  joins : Nat
  cover : Nat
  ceiling : Nat
  sizes : List Nat
  seen : List Nat
  deriving Repr, DecidableEq

private def start : Node := ⟨[], 2048, 0, 4096, [], []⟩

private def allowed (p : Node) (b : Nat) : Bool :=
  b < p.ceiling && (b &&& ((b >>> 1) ^^^ 4095) &&& (p.joins ^^^ 4095) == 0)

private def extend (p : Node) (b sz : Nat) (same : Bool) : Node :=
  ⟨b :: p.rev, p.joins ||| (b ^^^ (b >>> 1)), p.cover ||| b, if same then b else 4096, sz :: p.sizes,
    nextActive (b :: p.rev).reverse (compareNew (b :: p.rev).reverse (sz :: p.sizes).reverse p.seen)⟩

private def viable (sz : Nat) (p : Node) : Bool :=
  sz < 4 || (smallSearch p.rev.reverse (emptyPaint (sz - 3))).isNone

private def children (p : Node) (sz : Nat) (same : Bool) : List Node :=
  ((cliques (freeRows p.rev) sz 12 4095).filter (allowed p)).filterMap (fun b =>
    let q := extend p b sz same
    let reports := compareNew q.rev.reverse q.sizes.reverse p.seen
    if viable q.rev.length q && reports.all (fun t => !strictLex q.rev.reverse t.2) then some q else none)

private def advance (next : Option Nat) : List Nat → Node → List Node
  | [], p => [p]
  | sz :: szs, p => (children p sz ((szs.head?.or next) == some sz)).flatMap (advance next szs)



private def GoodLane (a : Lane) : Prop :=
  a.2.Pairwise (fun m n => m &&& n = 0) ∧ ∀ m ∈ a.2, m &&& a.1 = m

private def Good (p : Paint) : Prop := ∀ a ∈ p, GoodLane a

private def Supports (p : Paint) (m : Nat) : Prop := m ∈ p.flatMap Prod.snd

private inductive Inserted (m : Nat) : Paint → Paint → Prop
  | here {a : Lane} {p : Paint} : m &&& a.1 = 0 →
      Inserted m (a :: p) (addLane m a :: p)
  | there {a : Lane} {p q : Paint} : Inserted m p q →
      Inserted m (a :: p) (a :: q)

private theorem put_inserted {m c : Nat} {p q : Paint} (h : put m c p = some q) :
    Inserted m p q := by
  induction p generalizing c q with
  | nil => simp [put] at h
  | cons a p ih =>
    cases c with
    | zero =>
      by_cases hm : m &&& a.1 = 0
      · simp [put, hm] at h
        subst q
        exact .here hm
      · simp [put, hm] at h
    | succ c =>
      obtain ⟨p', hp', hq⟩ := Option.map_eq_some_iff.mp h
      subst q
      exact .there (ih hp')

private theorem choice_inserted {m : Nat} {p q : Paint} (h : q ∈ choices m p) :
    Inserted m p q := by
  induction p generalizing q with
  | nil => simp [choices] at h
  | cons a p ih =>
    unfold choices at h
    rcases List.mem_append.mp h with hl | hr
    · split at hl
      · rename_i he
        simp only [List.mem_singleton] at hl
        subst q
        exact .here (beq_iff_eq.mp he)
      · simp at hl
    · split at hr
      · simp at hr
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr
        exact .there (ih hp')

private theorem added_good {m : Nat} {a : Lane}
    (h : m &&& a.1 = 0) (ha : GoodLane a) : GoodLane (addLane m a) := by
  refine ⟨List.pairwise_cons.mpr ⟨?_, ha.1⟩, ?_⟩
  · intro n hn
    calc
      m &&& n = m &&& (n &&& a.1) := congrArg (m &&& ·) (ha.2 n hn).symm
      _ = n &&& (m &&& a.1) := by ac_rfl
      _ = 0 := by simp [h]
  · intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · change _ &&& (_ ||| _) = _
      rw [Nat.and_or_distrib_left, Nat.and_self, h, Nat.or_zero]
    · change n &&& (m ||| a.1) = n
      rw [Nat.and_or_distrib_left, ha.2 n hn]
      have hh : n &&& m = 0 := by
        calc
          n &&& m = (n &&& a.1) &&& m := congrArg (· &&& m) (ha.2 n hn).symm
          _ = n &&& (m &&& a.1) := by ac_rfl
          _ = 0 := by simp [h]
      simp [hh]

private theorem inserted_spec {m : Nat} {p q : Paint} (h : Inserted m p q) :
    (Good p → Good q) ∧ q.length = p.length ∧
      ∀ n, Supports q n ↔ n = m ∨ Supports p n := by
  induction h with
  | @here a p h =>
    refine ⟨?_, rfl, ?_⟩
    · intro hp x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact added_good h (hp _ (by simp))
      · exact hp x (by simp [hx])
    · intro n
      simp [Supports, addLane]
  | @there a p q h ih =>
    refine ⟨?_, by simp [ih.2.1], ?_⟩
    · intro hp x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp _ (by simp)
      · exact ih.1 (fun y hy => hp y (by simp [hy])) x hx
    · intro n
      simpa only [Supports, List.flatMap_cons, List.mem_append, or_left_comm] using
        or_congr (Iff.rfl : n ∈ a.2 ↔ n ∈ a.2) (ih.2.2 n)

private def PaintSpec (ms : List Nat) (p q : Paint) : Prop :=
  (Good p → Good q) ∧ q.length = p.length ∧
    ∀ n, Supports q n ↔ n ∈ ms ∨ Supports p n

private theorem paint_nil (p : Paint) : PaintSpec [] p p := by simp [PaintSpec]

private theorem paint_cons {m : Nat} {ms : List Nat} {p q r : Paint}
    (h : Inserted m p q) (hr : PaintSpec ms q r) : PaintSpec (m :: ms) p r := by
  have hs := inserted_spec h
  refine ⟨fun hp => hr.1 (hs.1 hp), hr.2.1.trans hs.2.1, ?_⟩
  intro n
  rw [hr.2.2, hs.2.2, List.mem_cons]
  tauto

private theorem forced_spec {ms : List Nat} {w : Nat} {p q : Paint} (h : forced ms w p = some q) :
    PaintSpec ms p q := by
  induction ms generalizing p q w with
  | nil => simp only [forced, Option.some.injEq] at h; subst q; exact paint_nil p
  | cons m ms ih =>
    obtain ⟨r, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    exact paint_cons (put_inserted hr) (ih ht)

private theorem search_spec {ms : List Nat} {p q : Paint} (h : smallSearch ms p = some q) :
    PaintSpec ms p q := by
  induction ms generalizing p q with
  | nil => simp only [smallSearch, Option.some.injEq] at h; subst q; exact paint_nil p
  | cons m ms ih =>
    obtain ⟨r, hr, ht⟩ := List.exists_of_findSome?_eq_some h
    exact paint_cons (choice_inserted hr) (ih ht)

private theorem empty_good (k : Nat) : Good (emptyPaint k) := by
  intro a ha
  have he := (List.mem_replicate.mp ha).2
  subst a
  simp [GoodLane]

private theorem paint_to_colors {ms : List Nat} {k : Nat} (hk : 0 < k) {q : Paint}
    (h : PaintSpec ms (emptyPaint k) q) :
    ∃ c : Nat → Fin k, ∀ a b, a ∈ ms → b ∈ ms →
      a ≠ b → a &&& b ≠ 0 → c a ≠ c b := by
  classical
  have hlen : q.length = k := by simpa [emptyPaint] using h.2.1
  have hex (m : Nat) (hm : m ∈ ms) : ∃ i : Fin k,
      m ∈ (q[i.val]'(hlen.symm ▸ i.isLt)).2 := by
    have hp := (h.2.2 m).mpr (Or.inl hm)
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨j, hlen ▸ hj⟩, hx⟩
  let c (m : Nat) : Fin k := if hm : m ∈ ms then (hex m hm).choose else ⟨0, hk⟩
  refine ⟨c, ?_⟩
  intro a b ha hb hab hm he
  have hva := (hex a ha).choose_spec
  have hvb := (hex b hb).choose_spec
  simp only [c, dif_pos ha, dif_pos hb] at he
  rw [← he] at hvb
  let i := (hex a ha).choose
  have hi : i.val < q.length := hlen.symm ▸ i.isLt
  have hg := (h.1 (empty_good k) _ (List.getElem_mem hi)).1
  let _ : Std.Symm (fun a b : Nat => a &&& b = 0) :=
    ⟨fun a b hab => by rwa [Nat.and_comm]⟩
  exact hm (hg.forall hva hvb hab)
private def encode (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

private theorem testBit_encode_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode (A : Finset (Fin 12)) (i : Fin 12) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem decode_encode (A : Finset (Fin 12)) : decode (encode A) = A := by
  ext i; simp [decode, testBit_encode]

private theorem encode_injective : Function.Injective encode := by
  intro A B eq; simpa only [decode_encode] using congrArg decode eq

private theorem encode_decode {mask : Nat} (lt : mask < 4096) : encode (decode mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

private theorem encode_inter (A B : Finset (Fin 12)) : encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode_nat, testBit_encode_nat, testBit_encode_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem countBits_encode (A : Finset (Fin 12)) : countBits (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [countBits, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode_eq_zero (A : Finset (Fin 12)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode_injective.eq_iff]

private theorem inter_nonzero_iff (A B : Finset (Fin 12)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter, ne_eq, encode_eq_zero, nonempty_iff_ne_empty]

private theorem encode_pair (i j : Fin 12) (hne : i ≠ j) : encode {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode, fold_insert, hne]

private theorem pair_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode_pair i j hn⟩
    · exact ⟨j, i, hi, (encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode_injective (e.trans (encode_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

private theorem encode_lt (A : Finset (Fin 12)) : encode A < 4096 := by
  change encode A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => decide
  | @insert x A hx ih =>
    rw [show encode (insert x A) = 2 ^ x.val ||| encode A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih


private abbrev Points := Fin 12
private abbrev Block := Finset Points
private abbrev Columns := Fin 8 → Block

private def rename (C : Columns) (p : Equiv.Perm Points × Equiv.Perm (Fin 8)) : Columns :=
  fun i => (C (p.2 i)).map p.1.toEmbedding

private def priority (C : Columns) : Lex (Fin 8 → ℕ) :=
  toLex fun i => 4096 * (C i).card + encode (C i)

private def Maximal (B : Columns) : Prop :=
  ∀ p : Equiv.Perm Points × Equiv.Perm (Fin 8), ¬ priority B < priority (rename B p)

private theorem rename_comp (C : Columns) (p q : Equiv.Perm Points × Equiv.Perm (Fin 8)) :
    rename (rename C p) q = rename C (p.1.trans q.1, q.2.trans p.2) := by
  funext i
  simp [rename, Finset.map_map]

private theorem finite_max {α β : Type} [Finite α] [Nonempty α] [LinearOrder β]
    (f : α → β) : ∃ p, ∀ q, f q ≤ f p := by
  classical
  letI := Fintype.ofFinite α
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image univ f Finset.univ_nonempty
  exact ⟨p, fun q => hp q (mem_univ _)⟩

set_option maxRecDepth 4096 in
private theorem normalizeColumns (C : Columns) :
    ∃ p : Equiv.Perm Points × Equiv.Perm (Fin 8),
      let B := rename C p
      (∀ i j, i < j → (B j).card ≤ (B i).card) ∧
      (∀ i j, i < j → (B j).card = (B i).card → encode (B j) ≤ encode (B i)) ∧
      (∀ i x y, x.val + 1 = y.val →
        (∀ j, j < i → (x ∈ B j ↔ y ∈ B j)) → x ∈ B i → y ∈ B i) ∧ Maximal B := by
  classical
  obtain ⟨p, hp⟩ := finite_max (fun p => priority (rename C p))
  let B := rename C p
  have hmax (p' : Equiv.Perm Points × Equiv.Perm (Fin 8)) :
      ¬ priority B < priority (rename C p') := by
    apply not_lt_of_ge
    exact hp p'
  have horder (i j : Fin 8) (hij : i < j) : ofLex (priority B) j ≤ ofLex (priority B) i := by
    by_contra! h
    let p' := (p.1, (Equiv.swap i j).trans p.2)
    apply hmax p'
    refine ⟨i, ?_, ?_⟩
    · intro l hl
      have hli : l ≠ i := ne_of_lt hl
      have hlj : l ≠ j := ne_of_lt (hl.trans hij)
      have hB : rename C p' l = B l := by simp [rename, p', B, Equiv.swap_apply_of_ne_of_ne hli hlj]
      change 4096 * (B l).card + encode (B l) = 4096 * (rename C p' l).card + encode (rename C p' l)
      rw [hB]
    · have hB : rename C p' i = B j := by simp [rename, p', B]
      change 4096 * (B i).card + encode (B i) < 4096 * (rename C p' i).card + encode (rename C p' i)
      rwa [hB]
  refine ⟨p, ?_, ?_, ?_, fun q => ?_⟩
  · intro i j hij
    have ho := horder i j hij
    change 4096 * (B j).card + encode (B j) ≤ 4096 * (B i).card + encode (B i) at ho
    have he := encode_lt (B i)
    change (B j).card ≤ (B i).card
    omega
  · intro i j hij hcard
    have ho := horder i j hij
    change 4096 * (B j).card + encode (B j) ≤ 4096 * (B i).card + encode (B i) at ho
    change (B j).card = (B i).card at hcard
    rw [hcard] at ho
    change encode (B j) ≤ encode (B i)
    omega
  · intro i x y hxy hprev hx
    by_contra hy
    have hne : x ≠ y := by intro h; subst y; omega
    let p' := (p.1.trans (Equiv.swap x y), p.2)
    have hMap (j : Fin 8) :
        rename C p' j = (B j).map (Equiv.swap x y).toEmbedding := by
      simp [rename, p', B, Finset.map_map]
    have hmem (j : Fin 8) (z : Points) :
        z ∈ rename C p' j ↔ Equiv.swap x y z ∈ B j := by
      rw [hMap, Finset.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨Equiv.swap x y z, hz, Equiv.swap_apply_self _ _ _⟩
    apply hmax p'
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      have he : rename C p' j = B j := by
        ext z
        rw [hmem]
        by_cases hzx : z = x
        · subst z
          rw [Equiv.swap_apply_left]
          exact (hprev j hj).symm
        by_cases hzy : z = y
        · subst z
          rw [Equiv.swap_apply_right]
          exact hprev j hj
        rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      change 4096 * (B j).card + encode (B j) = 4096 * (rename C p' j).card + encode (rename C p' j)
      rw [he]
    · have hcard : (rename C p' i).card = (B i).card := by rw [hMap, card_map]
      change 4096 * (B i).card + encode (B i) <
        4096 * (rename C p' i).card + encode (rename C p' i)
      rw [hcard]
      apply Nat.add_lt_add_left
      refine Nat.lt_of_testBit y.val ?_ ?_ ?_
      · exact Bool.eq_false_iff.mpr (fun h => hy (testBit_encode _ _ |>.mp h))
      · apply (testBit_encode _ _).mpr
        rw [hmem, Equiv.swap_apply_right]
        exact hx
      · intro j hj
        by_cases hlt : j < 12
        · let z : Points := ⟨j, hlt⟩
          have hzx : z ≠ x := by intro h; have he := congrArg Fin.val h; change j = x.val at he; omega
          have hzy : z ≠ y := by intro h; have he := congrArg Fin.val h; change j = y.val at he; omega
          change (encode (B i)).testBit z.val = (encode (rename C p' i)).testBit z.val
          apply Bool.eq_iff_iff.mpr
          rw [testBit_encode, testBit_encode, hmem, Equiv.swap_apply_of_ne_of_ne hzx hzy]
        · have hle : 4096 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 12 ≤ j)
          rw [Nat.testBit_eq_false_of_lt ((encode_lt _).trans_le hle),
            Nat.testBit_eq_false_of_lt ((encode_lt _).trans_le hle)]
  · change ¬ priority B < priority (rename (rename C p) q)
    rw [rename_comp]
    exact hmax _

private def joined (bs : List Nat) : Nat :=
  bs.foldr (fun b w => w ||| (b ^^^ (b >>> 1))) 2048

private def covered (bs : List Nat) : Nat := bs.foldr (fun b w => w ||| b) 0

private def nodeFor (rev : List Nat) (next : Option Nat) : Node :=
  ⟨rev, joined rev, covered rev,
    (match rev with
    | b :: _ => if next == some (countBits b) then b else 4096
    | [] => 4096), rev.map countBits, active rev (rev.map countBits)⟩

private theorem joined_bit11 (bs : List Nat) : (joined bs).testBit 11 = true := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    change ((joined bs) ||| (b ^^^ (b >>> 1))).testBit 11 = true
    rw [Nat.testBit_or, ih]
    rfl

private theorem joined_bit {bs : List Nat} {j : Nat} (hj : j < 11) :
    (joined bs).testBit j = false ↔ ∀ b ∈ bs, b.testBit j = b.testBit (j+1) := by
  induction bs with
  | nil =>
    change (2 ^ 11 : Nat).testBit j = false ↔ _
    rw [Nat.testBit_two_pow]
    simp [show 11 ≠ j by omega]
  | cons b bs ih =>
    change ((joined bs) ||| (b ^^^ (b >>> 1))).testBit j = false ↔ _
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_false_iff, ih]
    simp [Nat.add_comm, and_comm]

private structure Words (all : List Nat) : Prop where
  bound : ∀ b ∈ all, b < 4096
  size : ∀ b ∈ all, countBits b = 3 ∨ countBits b = 4 ∨ countBits b = 5
  linear : all.Pairwise fun a b => countBits (a &&& b) ≤ 1
  order : ∀ pre a b post, all = pre ++ a :: b :: post →
    countBits a = countBits b → b < a
  lexRows : ∀ pre b post, all = pre ++ b :: post → ∀ j < 11,
    (∀ a ∈ pre, a.testBit j = a.testBit (j+1)) →
    b.testBit j = true → b.testBit (j+1) = true
  canonical : ∀ pre post, all = pre ++ post → canon pre (pre.map countBits) = true
  noPrune : ∀ pre post, all = pre ++ post → 4 ≤ pre.length →
    smallSearch pre (emptyPaint (pre.length - 3)) = none

private theorem freeRow_bit {bs : List Nat} {i j : Nat} (hj : j < 12) :
    (freeRow bs i).testBit j = true ↔
      ∀ b ∈ bs, b.testBit i = true → b.testBit j = false := by
  have h : (4095 : Nat).testBit j = true := by interval_cases j <;> decide
  induction bs with
  | nil => simpa [freeRow] using h
  | cons b bs ih =>
    change (if b.testBit i then freeRow bs i &&& (b ^^^ 4095)
      else freeRow bs i).testBit j = true ↔ _
    cases hi : b.testBit i <;>
      simp [hi, Nat.testBit_and, Nat.testBit_xor, h, ih, and_comm]

private theorem cliques_complete {bs : List Nat} {A : Block} {k n w : Nat}
    (hcard : A.card = k)
    (hn : ∀ i ∈ A, i.val < n)
    (hw : ∀ i ∈ A, w.testBit i.val = true)
    (hfree : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (freeRow bs i.val).testBit j.val = true) :
    encode A ∈ cliques (freeRows bs) k n w := by
  induction k generalizing A n w with
  | zero =>
    have he : A = ∅ := Finset.card_eq_zero.mp hcard
    simp [he, encode, cliques]
  | succ k ih =>
    have hA : A.Nonempty := card_pos.mp (by omega)
    let a := A.max' hA
    have ha : a ∈ A := Finset.max'_mem _ _
    have hlt : a.val < n := hn a ha
    unfold cliques
    apply List.mem_flatMap.mpr
    refine ⟨a.val, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hw a ha⟩, ?_⟩
    apply List.mem_map.mpr
    refine ⟨encode (A.erase a), ?_, ?_⟩
    · have hr : (freeRows bs)[a.val]?.getD 0 = freeRow bs a.val := by
        simp [freeRows, show a.val < 12 from a.isLt]
      rw [hr]
      apply ih
      · rw [card_erase_of_mem ha, hcard]; omega
      · intro i hi
        exact lt_of_le_of_ne (Finset.le_max' _ _ (mem_of_mem_erase hi))
          (fun h => (mem_erase.mp hi).1 (Fin.ext h))
      · intro i hi
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨hw i (mem_of_mem_erase hi), hfree a ha i (mem_of_mem_erase hi) (mem_erase.mp hi).1.symm⟩
      · intro i hi j hj hne
        exact hfree i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hne
    · have he := Finset.insert_erase ha
      rw [← he, show encode (insert a (A.erase a)) = 2^a.val ||| encode (A.erase a) from
        fold_insert (notMem_erase _ _)]
      rw [Nat.or_comm, he]

private theorem clique_mask_mem {pre : List Nat} {b : Nat} (hb : b < 4096)
    (hl : ∀ a ∈ pre, countBits (a &&& b) ≤ 1) :
    b ∈ cliques (freeRows pre) (countBits b) 12 4095 := by
  let A := decode b
  have he : encode A = b := encode_decode hb
  rw [← he]
  apply cliques_complete (A := A)
  · exact (countBits_encode A).symm
  · intro i _; exact i.isLt
  · intro i _
    have hi := i.isLt
    generalize hv : i.val = j at *
    interval_cases j <;> decide
  · intro i hi j hj hne
    apply (freeRow_bit j.isLt).mpr
    intro a ha hai
    apply Bool.eq_false_iff.mpr
    intro haj
    have htwo : 2 ≤ countBits (a &&& b) := by
      have hs : ({i,j} : Block) ⊆ (decode a ∩ A) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hai⟩, hi⟩
        · obtain rfl := mem_singleton.mp hx
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, haj⟩, hj⟩
      have hp := card_le_card hs
      rw [card_pair hne] at hp
      have hsub : (decode a ∩ A).card ≤ countBits (a &&& b) := by
        have hh : ((decode a ∩ A).image Fin.val) ⊆ (a &&& b).bitIndices.toFinset := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          rw [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_and, Bool.and_eq_true]
          exact ⟨(mem_filter.mp (mem_inter.mp hu).1).2, (mem_filter.mp (mem_inter.mp hu).2).2⟩
        have hc := card_le_card hh
        simpa [countBits, card_image_of_injective _ Fin.val_injective, List.card_toFinset,
          List.dedup_eq_self.mpr Nat.bitIndices_nodup] using hc
      omega
    have := hl a ha
    omega

private theorem extend_nodeFor (pre : List Nat) (b : Nat) (next : Option Nat) :
    extend (nodeFor pre (some (countBits b))) b (countBits b) (next == some (countBits b)) =
      nodeFor (b :: pre) next := rfl

set_option maxRecDepth 4096 in
private theorem child_sound {all : List Nat} (h : Words all) {pre post : List Nat} {b : Nat}
    (he : all = pre ++ b :: post) :
    nodeFor (b :: pre.reverse) (post.head?.map countBits) ∈
      children (nodeFor pre.reverse (some (countBits b))) (countBits b)
        (post.head?.map countBits == some (countBits b)) := by
  let p := nodeFor pre.reverse (some (countBits b))
  have hb : b ∈ all := by simp [he]
  have hpre : ∀ a ∈ pre, countBits (a &&& b) ≤ 1 := by
    intro a ha
    have hl := h.linear
    rw [he, List.pairwise_append] at hl
    exact hl.2.2 a ha b (by simp)
  have hbound : b < p.ceiling := by
    unfold p nodeFor
    cases hh : pre.reverse with
    | nil => exact h.bound b hb
    | cons a as =>
      change b < (if some (countBits b) == some (countBits a) then a else 4096)
      split
      · rename_i hab
        have he' : pre = as.reverse ++ [a] := by
          simpa using congrArg List.reverse hh
        apply h.order as.reverse a b post
        · simp [he, he', List.append_assoc]
        · exact (Option.some.inj (beq_iff_eq.mp hab)).symm
      · exact h.bound b hb
  have hsorted : b &&& ((b >>> 1) ^^^ 4095) &&& (p.joins ^^^ 4095) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.zero_testBit]
    simp only [show p.joins = joined pre.reverse from rfl, Nat.add_comm 1 j]
    by_cases hj : j < 12
    · have hOn : (4095 : Nat).testBit j = true := by
        interval_cases j <;> decide
      rw [hOn]
      by_cases hj' : j = 11
      · subst j
        change (_ && ((joined pre.reverse).testBit 11 ^^ true)) = false
        simp [joined_bit11]
      · by_cases hd : (joined pre.reverse).testBit j = false
        · have hp := (joined_bit (by omega : j < 11)).mp hd
          have hi : b.testBit j = true → b.testBit (j+1) = true :=
            h.lexRows pre b post he j (by omega) (fun a ha => hp a (by simpa using ha))
          cases hbit : b.testBit j
          · simp
          · simp [hi hbit]
        · have ht : (joined pre.reverse).testBit j = true := Bool.eq_true_of_not_eq_false hd
          change (_ && ((joined pre.reverse).testBit j ^^ true)) = false
          simp [ht]
    · have hlarge : 4096 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 12 ≤ j)
      simp [Nat.testBit_eq_false_of_lt ((h.bound b hb).trans_le hlarge)]
  have ha : allowed p b = true := by
    unfold allowed
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hbound, hsorted⟩
  unfold children
  apply List.mem_filterMap.mpr
  refine ⟨b, List.mem_filter.mpr ⟨clique_mask_mem (h.bound b hb) (fun a ha => hpre a (by simpa [p, nodeFor] using ha)), ha⟩, ?_⟩
  rw [show extend p b (countBits b) (post.head?.map countBits == some (countBits b)) =
    nodeFor (b :: pre.reverse) (post.head?.map countBits) from extend_nodeFor _ _ _]
  have hl : (b :: pre.reverse).reverse = pre ++ [b] := by simp
  have hv : viable (nodeFor (b :: pre.reverse) (post.head?.map countBits)).rev.length
      (nodeFor (b :: pre.reverse) (post.head?.map countBits)) = true := by
    unfold viable
    change (decide ((b :: pre.reverse).length < 4) ||
      (smallSearch (b :: pre.reverse).reverse
        (emptyPaint ((b :: pre.reverse).length - 3))).isNone) = true
    rw [← List.length_reverse (as := b :: pre.reverse), hl]
    by_cases hs : (pre ++ [b]).length < 4
    · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hs))
    · have h' := h.noPrune (pre ++ [b]) post (by simpa [List.append_assoc] using he) (by omega)
      exact Bool.or_eq_true_iff.mpr (Or.inr (by rw [h']; rfl))
  have hc : canon (pre ++ [b]) ((pre ++ [b]).map countBits) = true :=
    h.canonical (pre ++ [b]) post (by simpa [List.append_assoc] using he)
  have ha' : (compareNew (pre ++ [b]) ((pre ++ [b]).map countBits) p.seen).all
      (fun t => !strictLex (pre ++ [b]) t.2) = true := by
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨i, hi, ht⟩ := List.mem_filterMap.mp ht
    unfold inspect at ht
    split at ht
    · rename_i hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
      have hh := List.all_eq_true.mp hc i (List.mem_range.mpr hc'.1)
      change (((pre ++ [b]).map countBits)[i]? != ((pre ++ [b]).map countBits)[i+1]? ||
        !strictLex (pre ++ [b]) (rowImprove (swapAt (pre ++ [b]) i) (i+2))) = true at hh
      have hh' : (((pre ++ [b]).map countBits)[i]? != ((pre ++ [b]).map countBits)[i+1]?) = false := by rw [hc'.2]; simp
      rw [hh', Bool.false_or] at hh
      have he : (i, rowImprove (swapAt (pre ++ [b]) i) (i+2)) = t := Option.some.inj ht
      rwa [← he]
    · simp at ht
  have he' : (nodeFor (b :: pre.reverse) (post.head?.map countBits)).sizes.reverse =
      (pre ++ [b]).map countBits := by
    change (((b :: pre.reverse).map countBits).reverse) = _
    rw [← List.map_reverse, hl]
  have hrev : (nodeFor (b :: pre.reverse) (post.head?.map countBits)).rev.reverse = pre ++ [b] := hl
  have hcert : ((compareNew (pre ++ [b]) ((pre ++ [b]).map countBits)
      (nodeFor pre.reverse (some (countBits b))).seen).all
      (fun t => !strictLex (pre ++ [b]) t.2)) = true := ha'
  simp only [hv, hrev, he', hcert, Bool.and_self, if_true]

private theorem segment {all : List Nat} (h : Words all) (pre seg post : List Nat)
    (he : all = pre ++ seg ++ post) :
    nodeFor (pre ++ seg).reverse (post.head?.map countBits) ∈
      advance (post.head?.map countBits) (seg.map countBits)
        (nodeFor pre.reverse ((seg ++ post).head?.map countBits)) := by
  induction seg generalizing pre with
  | nil => simp [advance]
  | cons b bs ih =>
    have hs : (bs ++ post).head?.map countBits = ((bs.map countBits).head?.or (post.head?.map countBits)) := by
      cases bs <;> simp
    simp only [List.map_cons, advance]
    apply List.mem_flatMap.mpr
    refine ⟨nodeFor (b :: pre.reverse) ((bs ++ post).head?.map countBits), ?_, ?_⟩
    · rw [← hs]
      exact child_sound h (by simpa using he)
    · simpa only [List.append_assoc, List.singleton_append, List.reverse_append,
        List.reverse_singleton] using ih (pre ++ [b]) (by simpa [List.append_assoc] using he)

private theorem covered_bit (bs : List Nat) (j : Nat) :
    (covered bs).testBit j = true ↔ ∃ b ∈ bs, b.testBit j = true := by
  induction bs with
  | nil => simp [covered]
  | cons b bs ih =>
    change ((covered bs) ||| b).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp [List.mem_cons, or_comm]

private theorem bounded_cover {bs : List Nat} (h : ∀ b ∈ bs, b < 4096)
    (hc : ∀ j < 12, ∃ b ∈ bs, b.testBit j = true) : covered bs = 4095 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 12
  · rw [(covered_bit bs j).mpr (hc j hj)]
    interval_cases j <;> decide
  · have hj' : 4096 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 12 ≤ j)
    rw [Nat.testBit_eq_false_of_lt ((by decide : 4095 < 4096).trans_le hj')]
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨b, hb, hb'⟩ := (covered_bit bs j).mp ht
    rw [Nat.testBit_eq_false_of_lt ((h b hb).trans_le hj')] at hb'
    contradiction

private def words (B : Columns) : List Nat := List.ofFn (fun i => encode (B i))

private theorem words_mem (B : Columns) (i : Fin 8) : encode (B i) ∈ words B :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem words_at {B : Columns} {i : Nat} (hi : i < (words B).length) :
    (words B)[i] = encode (B ⟨i, by simpa [words] using hi⟩) :=
  List.getElem_ofFn hi

private theorem prefix_at {B : Columns} {pre post : List Nat} (h : words B = pre ++ post)
    (i : Fin 8) (hi : i.val < pre.length) : encode (B i) = pre[i.val] := by
  have ht : i.val < (words B).length := by simpa [words] using i.isLt
  rw [← words_at (B := B) ht]
  have he : (words B)[i.val] = (pre ++ post)[i.val]'(by rw [← h]; exact ht) := by congr 1
  exact he.trans (List.getElem_append_left hi)

private theorem prefix_index {B : Columns} {pre post : List Nat} (h : words B = pre ++ post)
    {a : Nat} (ha : a ∈ pre) :
    ∃ i : Fin 8, i.val < pre.length ∧ encode (B i) = a := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hl := congrArg List.length h
  simp only [words, List.length_ofFn, List.length_append] at hl
  have hj' : j < 8 := by omega
  exact ⟨⟨j, hj'⟩, hj, prefix_at h ⟨j, hj'⟩ hj⟩

private theorem split_at_word {B : Columns} {pre post : List Nat} {b : Nat}
    (h : words B = pre ++ b :: post) :
    ∃ i : Fin 8, i.val = pre.length ∧ encode (B i) = b := by
  have hl := congrArg List.length h
  simp only [words, List.length_ofFn, List.length_append, List.length_cons] at hl
  have hi : pre.length < 8 := by omega
  have hi' : pre.length < (words B).length := by simpa [words] using hi
  refine ⟨⟨pre.length, hi⟩, rfl, ?_⟩
  rw [← words_at (B := B) hi']
  have hh : (words B)[pre.length] = (pre ++ b :: post)[pre.length]'(by rw [← h]; exact hi') := by
    congr 1
  rw [hh, List.getElem_append_right (by rfl)]
  simp


private theorem stableBit_perm (b : Nat) (l : List Points) :
    List.Perm (stableBit b l) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : b.testBit x.val = true
    · have he : stableBit b (x :: xs) =
          (xs.filter fun v => !b.testBit v.val) ++ x :: (xs.filter fun v => b.testBit v.val) := by
        simp [stableBit, hx]
      rw [he]
      exact List.perm_middle.trans (ih.cons x)
    · have hf : b.testBit x.val = false := Bool.eq_false_iff.mpr hx
      have he : stableBit b (x :: xs) = x :: stableBit b xs := by simp [stableBit, hf]
      rw [he]
      exact ih.cons x

private theorem rowPerm_perm (bs : List Nat) : List.Perm (rowPerm bs) (List.finRange 12) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact (stableBit_perm b (rowPerm bs)).trans ih

private theorem rowPerm_length (bs : List Nat) : (rowPerm bs).length = 12 := by
  rw [(rowPerm_perm bs).length_eq, List.length_finRange]

private theorem list_equiv (l : List Points) (hl : l.length = 12) (hn : l.Nodup) :
    ∃ e : Equiv.Perm Points, ∀ j : Points, e.symm j = l[j.val]'(hl.symm ▸ j.isLt) := by
  let f (j : Points) := l[j.val]'(hl.symm ▸ j.isLt)
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    change l[i.val]'(hl.symm ▸ i.isLt) = l[j.val]'(hl.symm ▸ j.isLt) at h
    exact (List.Nodup.getElem_inj_iff hn).mp h
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  exact ⟨e.symm, fun j => rfl⟩

private theorem rowPerm_equiv (bs : List Nat) :
    ∃ e : Equiv.Perm Points, ∀ j : Points, e.symm j = (rowPerm bs)[j.val]'(by
      rw [rowPerm_length]; exact j.isLt) :=
  list_equiv _ (rowPerm_length bs) ((rowPerm_perm bs).nodup_iff.mpr (List.nodup_finRange 12))

private theorem moved_bit (b : Nat) (l : List Points) (j : Nat) :
    (movedMask l b).testBit j = true ↔
      ∃ x, l[j]? = some x ∧ b.testBit x.val = true := by
  induction l generalizing j with
  | nil => simp [movedMask]
  | cons a l ih =>
    cases j with
    | zero =>
      change (Nat.bit (b.testBit a.val) (movedMask l b)).testBit 0 = true ↔ _
      simp [Nat.testBit_bit_zero]
    | succ j =>
      change (Nat.bit (b.testBit a.val) (movedMask l b)).testBit (j+1) = true ↔ _
      rw [Nat.testBit_bit_succ, ih]
      rfl

private theorem movedMask_eq {l : List Points} (e : Equiv.Perm Points)
    (hl : l.length = 12)
    (he : ∀ j : Points, e.symm j = l[j.val]'(hl.symm ▸ j.isLt)) (A : Block) :
    movedMask l (encode A) = encode (A.map e.toEmbedding) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [moved_bit, testBit_encode_nat]
  simp only [testBit_encode]
  constructor
  · rintro ⟨x, hx, hm⟩
    have hj := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hlt, hh⟩ := hj
    let v : Points := ⟨j, hl ▸ hlt⟩
    refine ⟨v, ?_, rfl⟩
    rw [Finset.mem_map_equiv, he]
    have hv' : l[v.val]'(hl.symm ▸ v.isLt) = x := hh
    rwa [hv']
  · rintro ⟨v, hv, rfl⟩
    refine ⟨e.symm v, ?_, Finset.mem_map_equiv.mp hv⟩
    rw [List.getElem?_eq_getElem (hl.symm ▸ v.isLt), ← he v]

private theorem strictLex_sound {a b : List Nat} (h : strictLex a b = true) :
    ∃ (k : Nat) (ha : k < a.length) (hb : k < b.length),
      a[k] < b[k] ∧ ∀ t, ∀ ht : t < k, a[t]'(ht.trans ha) = b[t]'(ht.trans hb) := by
  induction a generalizing b with
  | nil => simp [strictLex] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [strictLex] at h
    | cons y ys =>
      by_cases he : x = y
      · have he' : strictLex xs ys = true := by simpa [strictLex, he] using h
        obtain ⟨k, ha, hb, hlt, hpre⟩ := ih he'
        refine ⟨k+1, by simp; omega, by simp; omega, hlt, ?_⟩
        intro t ht
        cases t with
        | zero => exact he
        | succ t => exact hpre t (by omega)
      · refine ⟨0, by simp, by simp, ?_, fun t ht => by omega⟩
        simpa [strictLex, he] using h

private theorem prefix_card_eq {B : Columns} {pre post : List Nat} {i j : Nat}
    (h : words B = pre ++ post) (hi : i < pre.length) (hj : j < pre.length)
    (he : (pre.map countBits)[i]? = (pre.map countBits)[j]?) :
    ∀ (x y : Fin 8), x.val = i → y.val = j → (B x).card = (B y).card := by
  intro x y hx hy
  have hix : x.val < pre.length := hx ▸ hi
  have hiy : y.val < pre.length := hy ▸ hj
  have hc : countBits (pre[x.val]) = countBits (pre[y.val]) := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at he
    simpa only [hx, hy] using he
  rw [← prefix_at h x hix, ← prefix_at h y hiy, countBits_encode, countBits_encode] at hc
  exact hc

set_option maxRecDepth 4096 in
private theorem canon_prefix {B : Columns} (hmax : Maximal B)
    (pre post : List Nat) (h : words B = pre ++ post) :
    canon pre (pre.map countBits) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i+1 < pre.length := by
    have hi := List.mem_range.mp hi
    omega
  have hix : i < pre.length := by omega
  have hp : pre.length ≤ 8 := by
    have hl := congrArg List.length h
    simp [words] at hl
    omega
  change (((pre.map countBits)[i]? != (pre.map countBits)[i+1]?) ||
    !strictLex pre (rowImprove (swapAt pre i) (i+2))) = true
  by_cases hs : (pre.map countBits)[i]? = (pre.map countBits)[i+1]?
  · have hb : ((pre.map countBits)[i]? != (pre.map countBits)[i+1]?) = false := by simp [hs]
    rw [hb, Bool.false_or]
    by_contra hnot
    have hlt : strictLex pre (rowImprove (swapAt pre i) (i+2)) = true :=
      Bool.eq_true_of_not_eq_false (fun he => hnot (by rw [he]; rfl))
    obtain ⟨k, hk, hk', hcmp, hearlier⟩ := strictLex_sound hlt
    let x : Fin 8 := ⟨i, by omega⟩
    let y : Fin 8 := ⟨i+1, by omega⟩
    let s := Equiv.swap x y
    have hcardxy := prefix_card_eq h hix hi' hs x y rfl rfl
    have hcards (z : Fin 8) : (B (s z)).card = (B z).card := by
      by_cases hx : z = x
      · subst z
        simpa [s] using hcardxy.symm
      by_cases hy : z = y
      · subst z
        simpa [s] using hcardxy
      rw [show s z = z from Equiv.swap_apply_of_ne_of_ne hx hy]
    let bs := swapAt pre i
    obtain ⟨e, he⟩ := rowPerm_equiv (bs.take (i+2))
    let B' := rename B (e,s)
    have hsize (z : Fin 8) : (B' z).card = (B z).card := by
      simpa [B', rename] using hcards z
    have hindex (z : Fin 8) (hz : z.val < pre.length) :
        (rowImprove bs (i+2))[z.val]'(by simp [rowImprove, bs, swapAt]; exact hz) = encode (B' z) := by
      have hsz : bs.length = pre.length := by simp [bs, swapAt]
      have hzz : z.val < bs.length := hsz.symm ▸ hz
      have hsw' : bs[z.val]? = some (encode (B (s z))) := by
        dsimp only [bs, swapAt]
        rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hix]
        by_cases hy : z = y
        · subst z
          have ht : i+1 < (pre.set i ((some pre[i+1]).getD 0)).length := by simpa
          change ((pre.set i ((some pre[i+1]).getD 0)).set (i+1) ((some pre[i]).getD 0))[i+1]? = _
          rw [List.getElem?_set_self ht]
          simp only [s, Equiv.swap_apply_right, Option.getD_some, Option.some.injEq]
          exact (prefix_at h x hix).symm
        · rw [List.getElem?_set_ne (show i+1 ≠ z.val from fun h => hy (Fin.ext h.symm))]
          by_cases hx : z = x
          · subst z
            change (pre.set i ((some pre[i+1]).getD 0))[i]? = _
            rw [List.getElem?_set_self hix]
            simp only [s, Equiv.swap_apply_left, Option.getD_some, Option.some.injEq]
            exact (prefix_at h y hi').symm
          · rw [List.getElem?_set_ne (show i ≠ z.val from fun h => hx (Fin.ext h.symm)),
                List.getElem?_eq_getElem hz]
            rw [show s z = z from Equiv.swap_apply_of_ne_of_ne hx hy]
            exact congrArg some (prefix_at h z hz).symm
      have hsw : bs[z.val]'hzz = encode (B (s z)) :=
        Option.some.inj ((List.getElem?_eq_getElem hzz).symm.trans hsw')
      unfold rowImprove
      rw [List.getElem_map, hsw, movedMask_eq e (rowPerm_length (bs.take (i+2))) he]
      rfl
    apply hmax (e,s)
    let j : Fin 8 := ⟨k, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · intro t ht
      have ht' : t.val < k := ht
      have ht'' : t.val < pre.length := by omega
      change 4096 * (B t).card + encode (B t) = 4096 * (B' t).card + encode (B' t)
      rw [hsize, ← hindex t ht'', prefix_at h t ht'']
      exact congrArg (4096 * (B t).card + ·) (hearlier t.val ht')
    · change 4096 * (B j).card + encode (B j) < 4096 * (B' j).card + encode (B' j)
      have hj : j.val < pre.length := hk
      rw [hsize, ← hindex j hj, prefix_at h j hj]
      exact Nat.add_lt_add_left hcmp _
  · exact Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr hs))

private theorem no_prefix_paint {B : Columns}
    (hne : Function.Injective B)
    (hno : ¬ ∃ c : Fin 8 → Fin 5, ∀ i j, i ≠ j →
      (B i ∩ B j).Nonempty → c i ≠ c j)
    (pre post : List Nat) (he : words B = pre ++ post) (hn : 4 ≤ pre.length) :
    smallSearch pre (emptyPaint (pre.length - 3)) = none := by
  cases hs : smallSearch pre (emptyPaint (pre.length - 3)) with
  | none => rfl
  | some p =>
    exfalso
    have hlen := congrArg List.length he
    simp only [words, List.length_ofFn, List.length_append] at hlen
    have hp := search_spec hs
    obtain ⟨col, hc⟩ := paint_to_colors (by omega : 0 < pre.length - 3) hp
    let c (i : Fin 8) : Fin 5 := if i.val < pre.length then
        ⟨(col (encode (B i))).val, by have := (col (encode (B i))).isLt; omega⟩
      else ⟨i.val - 3, by have := i.isLt; omega⟩
    apply hno
    refine ⟨c, ?_⟩
    intro i j hij hmeet hec
    have hval := congrArg Fin.val hec
    have hi := i.isLt
    have hj := j.isLt
    have hci := (col (encode (B i))).isLt
    have hcj := (col (encode (B j))).isLt
    have c_in (a : Fin 8) (ha : a.val < pre.length) :
        (c a).val = (col (encode (B a))).val := by simp [c, ha]
    have c_out (a : Fin 8) (ha : ¬ a.val < pre.length) :
        (c a).val = a.val - 3 := by simp [c, ha]
    by_cases hui : i.val < pre.length <;> by_cases huj : j.val < pre.length
    · have hmem (k : Fin 8) (hk : k.val < pre.length) : encode (B k) ∈ pre := by
        rw [prefix_at he k hk]
        exact List.getElem_mem hk
      apply hc _ _ (hmem i hui) (hmem j huj) (encode_injective.ne (hne.ne hij))
        ((inter_nonzero_iff _ _).mpr hmeet)
      apply Fin.ext
      exact (c_in i hui).symm.trans (hval.trans (c_in j huj))
    · rw [c_in i hui, c_out j huj] at hval
      omega
    · rw [c_out i hui, c_in j huj] at hval
      omega
    · rw [c_out i hui, c_out j huj] at hval
      exact hij (Fin.ext (by omega))

private theorem words_valid {B : Columns}
    (hsize : ∀ i, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hlin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (horder : ∀ i j, i < j → (B j).card = (B i).card → encode (B j) ≤ encode (B i))
    (hrows : ∀ i (x y : Points), x.val + 1 = y.val →
      (∀ j, j < i → (x ∈ B j ↔ y ∈ B j)) → x ∈ B i → y ∈ B i)
    (hm : Maximal B)
    (hno : ¬ ∃ c : Fin 8 → Fin 5, ∀ i j, i ≠ j →
      (B i ∩ B j).Nonempty → c i ≠ c j) : Words (words B) := by
  have hne : Function.Injective B := by
    intro i j he
    by_contra hn
    have hl := hlin i j hn
    rw [he, inter_self] at hl
    have := (hsize j).1
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, canon_prefix hm, no_prefix_paint hne hno⟩
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact encode_lt _
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    rw [countBits_encode]
    have := hsize i
    omega
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rw [words_at hi, words_at hj, ← encode_inter, countBits_encode]
    exact hlin _ _ (ne_of_lt hij)
  · intro pre a b post he hab
    obtain ⟨i, hi, hai⟩ := split_at_word he
    have he' : words B = (pre ++ [a]) ++ b :: post := by simpa [List.append_assoc] using he
    obtain ⟨j, hj, hbj⟩ := split_at_word he'
    have hij : i < j := by
      change i.val < j.val
      simp [hi, hj]
    rw [← hai, ← hbj, countBits_encode, countBits_encode] at hab
    rw [← hai, ← hbj]
    exact lt_of_le_of_ne (horder i j hij hab.symm) (encode_injective.ne (hne.ne (ne_of_gt hij)))
  · intro pre b post he j hj hprev hb
    obtain ⟨i, hi, hbi⟩ := split_at_word he
    let x : Points := ⟨j, by omega⟩
    let y : Points := ⟨j+1, by omega⟩
    rw [← hbi] at hb ⊢
    apply (testBit_encode (B i) y).mpr
    apply hrows i x y rfl _ ((testBit_encode (B i) x).mp hb)
    intro k hk
    have hk' : k.val < pre.length := (show k.val < i.val from hk).trans_eq hi
    have hm : pre[k.val] ∈ pre := List.getElem_mem hk'
    have he' := hprev _ hm
    rw [← prefix_at he k hk'] at he'
    exact (testBit_encode _ x).symm.trans ((Bool.eq_iff_iff.mp he').trans (testBit_encode _ y))

private theorem take_profile {ws sz tl : List Nat} (he : ws.map countBits = sz ++ tl) :
    ∃ l r, ws = l ++ r ∧ l.map countBits = sz ∧ r.map countBits = tl := by
  induction sz generalizing ws with
  | nil => exact ⟨[], ws, rfl, rfl, he⟩
  | cons a as ih =>
    cases ws with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at he
      obtain ⟨l, r, hl, ha, hb⟩ := ih he.2
      exact ⟨b :: l, r, by simp [hl], by simp [he.1, ha], hb⟩


private def rawChildren (p : Node) (sz : Nat) (same : Bool) : List Node :=
  ((cliques (freeRows p.rev) sz 12 4095).filter (allowed p)).map (fun b => extend p b sz same)

private def rejects (p : Node) (c : Nat) : Bool :=
  if c == 15 then !viable p.rev.length p
  else match inspect p.rev.reverse p.sizes.reverse (c-1) with
    | some bs => strictLex p.rev.reverse bs
    | none => false

private def readAction : List Nat → Option (Nat × List Nat)
  | [] => none
  | w :: ws =>
    let rem := w / 16
    if rem == 0 then none
    else some (w % 16, if rem == 1 then ws else rem :: ws)

private def replay : List Nat → Node → List Nat → Option (List Nat)
  | [], p, ws =>
    if p.cover == 4095 then
      match ws with
      | [] => none
      | w :: rest =>
        if (forced (fullMasks p.rev.reverse) w (emptyPaint 12)).isSome then some rest else none
    else some ws
  | sz :: rest, p, ws =>
    (rawChildren p sz (rest.head? == some sz)).foldlM
      (fun stream q =>
        match readAction stream with
        | none => none
        | some (c, stream) =>
          if c == 0 then replay rest q stream
          else if rejects q c then some stream else none) ws

private theorem children_raw {p q : Node} {sz : Nat} {same : Bool}
    (h : q ∈ children p sz same) : q ∈ rawChildren p sz same := by
  obtain ⟨b, hb, hq⟩ := List.mem_filterMap.mp h
  dsimp only at hq
  split at hq
  · exact List.mem_map.mpr ⟨b, hb, Option.some.inj hq⟩
  · simp at hq

private theorem no_reject_actual {pre post : List Nat} (h : Words (pre ++ post)) (c : Nat) :
    rejects (nodeFor pre.reverse (post.head?.map countBits)) c = false := by
  let p := nodeFor pre.reverse (post.head?.map countBits)
  have hrev : p.rev.reverse = pre := List.reverse_reverse _
  have hsz : p.sizes.reverse = pre.map countBits := by simp [p, nodeFor, List.map_reverse]
  have hlen : p.rev.length = pre.length := List.length_reverse
  unfold rejects
  change (if c == 15 then !viable p.rev.length p else
    match inspect p.rev.reverse p.sizes.reverse (c-1) with
    | some bs => strictLex p.rev.reverse bs
    | none => false) = false
  rw [hlen, hrev, hsz]
  split
  · have hv : viable pre.length p = true := by
      change (decide (pre.length < 4) ||
        (smallSearch p.rev.reverse (emptyPaint (pre.length - 3))).isNone) = true
      rw [hrev]
      by_cases hl : pre.length < 4
      · simp [hl]
      · simp [h.noPrune pre post rfl (by omega)]
    rw [hv]
    rfl
  · unfold inspect
    by_cases hi : ((c-1 < pre.length-1) &&
        ((pre.map countBits)[c-1]? == (pre.map countBits)[c-1+1]?)) = true
    · simp only [if_pos hi]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
      have hc := List.all_eq_true.mp (h.canonical pre post rfl) _ (List.mem_range.mpr hi.1)
      change ((pre.map countBits)[c-1]? != (pre.map countBits)[c-1+1]? ||
        !strictLex pre (rowImprove (swapAt pre (c-1)) (c-1+2))) = true at hc
      have ht : ((pre.map countBits)[c-1]? != (pre.map countBits)[c-1+1]?) = false := by
        rw [hi.2]; simp
      rw [ht, Bool.false_or] at hc
      change strictLex pre (rowImprove (swapAt pre (c-1)) (c-1+2)) = false
      cases hlt : strictLex pre (rowImprove (swapAt pre (c-1)) (c-1+2)) with
      | false => rfl
      | true => simp [hlt] at hc
    · simp only [if_neg hi]

private def Solves (sz : List Nat) (p : Node) : Prop :=
  ∀ (pre tail : List Nat), tail.map countBits = sz →
    p = nodeFor pre.reverse (tail.head?.map countBits) →
    Words (pre ++ tail) →
    (∀ j < 12, ∃ b ∈ pre ++ tail, b.testBit j = true) →
    ∃ t, PaintSpec (fullMasks (pre ++ tail)) (emptyPaint 12) t

private theorem fold_pick {α β : Type} (f : β → α → Option β)
    {l : List α} {a : α} {s t : β}
    (hr : l.foldlM f s = some t) (ha : a ∈ l) :
    ∃ s' t', f s' a = some t' := by
  induction l generalizing s with
  | nil => simp at ha
  | cons u us ih =>
    obtain ⟨b, hb, hrest⟩ := Option.bind_eq_some_iff.mp hr
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨s,b,hb⟩
    · exact ih hrest ha

private theorem replay_sound {sz : List Nat} {p : Node} {w r : List Nat}
    (hs : replay sz p w = some r) : Solves sz p := by
  induction sz generalizing p w r with
  | nil =>
    intro pre tail ht hp hw hc
    have hn : tail = [] := by simpa using ht
    subst tail p
    have hcover : (nodeFor pre.reverse none).cover = 4095 := bounded_cover
      (fun b hb => hw.bound b (by simpa using hb)) (fun j hj => by simpa using hc j hj)
    unfold replay at hs
    change (if (nodeFor pre.reverse none).cover == 4095 then _ else some w) = some r at hs
    rw [hcover] at hs
    simp only [beq_self_eq_true, if_true] at hs
    cases w with
    | nil => simp at hs
    | cons word rest =>
      have hg : (forced (fullMasks pre) word (emptyPaint 12)).isSome = true := by
        by_contra hh
        simp [nodeFor, hh] at hs
      cases ht : forced (fullMasks pre) word (emptyPaint 12) with
      | none => simp [ht] at hg
      | some p => simpa using (show ∃ q, PaintSpec (fullMasks pre) (emptyPaint 12) q
          from ⟨p, forced_spec ht⟩)
  | cons a as ih =>
    intro pre tail he hp hw hc
    cases tail with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      subst p
      let q := nodeFor (b :: pre.reverse) (bs.head?.map countBits)
      have hq : q ∈ rawChildren (nodeFor pre.reverse (some (countBits b))) (countBits b)
          (bs.head?.map countBits == some (countBits b)) :=
        children_raw (child_sound hw rfl)
      unfold replay at hs
      rw [List.head?_map] at hs
      obtain ⟨s,t,ht⟩ := fold_pick _ hs hq
      cases ha : readAction s with
      | none => simp [ha] at ht
      | some ans =>
        obtain ⟨c, s⟩ := ans
        simp only [ha] at ht
        by_cases hec : c = 0
        · have hr : replay (bs.map countBits) q s = some t := by simpa [hec] using ht
          have hx := ih hr (pre ++ [b]) bs rfl (by simp [q])
          have hh : Words ((pre ++ [b]) ++ bs) := by simpa [List.append_assoc] using hw
          have hcov : ∀ j < 12, ∃ u ∈ (pre ++ [b]) ++ bs, u.testBit j = true :=
            fun j hj => by simpa [List.append_assoc] using hc j hj
          simpa [List.append_assoc] using hx hh hcov
        · have hno : rejects q c = false := by
            simpa [q] using (no_reject_actual
              (pre := pre ++ [b]) (post := bs) (by simpa [List.append_assoc] using hw) c)
          simp [hec, hno] at ht

private theorem replay_ok {sz : List Nat} {p : Node} {w : List Nat}
    (hs : (replay sz p w).isSome = true) : Solves sz p := by
  cases he : replay sz p w with
  | none => simp [he] at hs
  | some r => exact replay_sound he

private theorem conjunct_step {a : Nat} {as : List Nat} {p : Node}
    (h : ∀ q ∈ children p a (as.head? == some a), Solves as q) :
    Solves (a::as) p := by
  intro pre tail he hp hw hc
  cases tail with
  | nil => simp at he
  | cons b bs =>
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    subst p
    have hq := child_sound hw rfl
    rw [← List.head?_map] at hq
    have hs := h _ hq (pre ++ [b]) bs rfl (by simp)
    simpa only [List.append_assoc, List.singleton_append] using
      hs (by simpa [List.append_assoc] using hw) (fun j hj => by simpa [List.append_assoc] using hc j hj)

private theorem pass_replay_profile {ws sz : List Nat}
    (h : Words ws)
    (hc : ∀ j < 12, ∃ b ∈ ws, b.testBit j = true)
    (hs : ws.map countBits = sz ++ [3,3,3,3])
    (hp : ∀ q ∈ advance (some 3) sz start, Solves [3,3,3,3] q) :
    ∃ p, PaintSpec (fullMasks ws) (emptyPaint 12) p := by
  obtain ⟨l, r, he, hl, hr⟩ := take_profile hs
  have hnext : r.head?.map countBits = some 3 := by rw [← List.head?_map, hr]; rfl
  let a := nodeFor l.reverse (some 3)
  have ha : a ∈ advance (some 3) sz start := by
    have hx := segment h [] l r (by simpa using he)
    rwa [List.nil_append, hnext, hl] at hx
  have hh := hp a ha l r hr (by rw [hnext]) (he ▸ h) (he ▸ hc)
  simpa only [he] using hh
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_0 : Solves [3,3,3,3] ⟨[35,76,112,3968],2170,4095,35,[3,3,3,5],[2]⟩ := by
  apply replay_ok (w := [0x14])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_1 : Solves [3,3,3,3] ⟨[42,76,112,3968],2175,4094,42,[3,3,3,5],[2,1]⟩ := by
  apply replay_ok (w := [0x1320032])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_2 : Solves [3,3,3,3] ⟨[67,76,112,3968],2154,4095,67,[3,3,3,5],[2,1]⟩ := by
  apply replay_ok (w := [0x100302300,0x24ba7fd7c8c412540a7f8d8b4dff1d375a8aa90])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_3 : Solves [3,3,3,3] ⟨[19,28,2144,3968],3162,4095,19,[3,3,3,5],[2]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_4 : Solves [3,3,3,3] ⟨[7,88,2144,3968],3188,4095,7,[3,3,3,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_5 : Solves [3,3,3,3] ⟨[22,88,2144,3968],3197,4094,22,[3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_6 : Solves [3,3,3,3] ⟨[38,88,2144,3968],3189,4094,38,[3,3,3,5],[2]⟩ := by
  apply replay_ok (w := [0x1f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_7 : Solves [3,3,3,3] ⟨[52,88,2144,3968],3198,4092,52,[3,3,3,5],[2]⟩ := by
  apply replay_ok (w := [0x13300003])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_8 : Solves [3,3,3,3] ⟨[70,88,2144,3968],3189,4094,70,[3,3,3,5],[2]⟩ := by
  apply replay_ok (w := [0x10030f03003005f0300,0x28dab55ed607ee02b0bedfcdf5bc74a2fef808c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_9 : Solves [3,3,3,3] ⟨[7,1048,2144,3968],3668,4095,7,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_10 : Solves [3,3,3,3] ⟨[70,1048,2144,3968],3701,4094,70,[3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x14ff0f0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_11 : Solves [3,3,3,3] ⟨[84,1048,2144,3968],3710,4092,84,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x1f0ffff0f4fff0ff004f0fff0ff0fff0f02ffff0ffff0f22ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_12 : Solves [3,3,3,3] ⟨[518,1048,2144,3968],3925,4094,518,[3,3,3,5],[2,1]⟩ := by
  apply replay_ok (w := [0x1434223ffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_13 : Solves [3,3,3,3] ⟨[14,1104,2144,3968],3705,4094,14,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_14 : Solves [3,3,3,3] ⟨[44,1104,2144,3968],3706,4092,44,[3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x1f0ff000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_15 : Solves [3,3,3,3] ⟨[56,1104,2144,3968],3708,4088,56,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x1ff0200])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_16 : Solves [3,3,3,3] ⟨[76,1104,2144,3968],3706,4092,76,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x1ff04ff0fff020fff0f022000fff0fff0fffff0f0220])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_17 : Solves [3,3,3,3] ⟨[524,1104,2144,3968],3962,4092,524,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x1fffffff0fffffff0ffffff0ffffffffff0fff0ff0ffffff0fff0ffffff0f0220,0x1ffffffffffff0fffffffffffff0fffffffffffffffffff0545ffffffffff0fff,0x1ffffff6ffffffffff04ffffffffffffff0fffff044444224554555fff2fff5ff,0x104ffffffffff0fffffff,0x36a663a39008e72d5bf694684a475e2da400dec,0x1fffffffffffffff0fffffffffffffffff04fffffffffff0fffffffffffffffff,0x1ffffffffffffffff0ffffffffffffffffff0fffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_18 : Solves [3,3,3,3] ⟨[552,1104,2144,3968],3964,4088,552,[3,3,3,5],[2]⟩ := by
  apply replay_ok (w := [0x1ffffffff0fffff0fffff0ffffff0ffffff0ffffff0ffffff0ffff033fff0f030,0x155ffffffffffffffffff0fffffffffff0fffffffffffffff03555333ffffffff,0x1533fffffffffffff03ffffffff0ffffffffffffffffffffffffffffff0f55555,0x1334433f5])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_19 : Solves [3,3,3,3] ⟨[560,1104,2144,3968],3960,4080,560,[3,3,3,5],[2,1]⟩ := by
  apply replay_ok (w := [0x1553322ffffffffffffff0fff0ffffffffff0ff0332200ff0ffffff0f02200320,0x13432ffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_20 : Solves [3,3,3,3] ⟨[584,1104,2144,3968],3964,4088,584,[3,3,3,5],[2,1]⟩ := by
  apply replay_ok (w := [0x1fff0ffffffff0fff033fffff022230ff02300ffff0ff02200003ff00f0302230,0x122233ffffffffffffff0fffffffffffff0fff0ffffffff0fff033fffff022230,0x1fffffff0fffffff0ffffff0ffffffff03ffff0fff0fff0ff0f03300223555355,0x1fffffffffff0ffffffffffffffffff033fffffffffffffff0ffffffff0ffffff,0x1fff0fffffffffffffffff05553ffffffffffffffffffffff0ffffffffffff0ff,0x10ffffffffffffffffffffffffffff03fffffffffffff0fffffffffffffffffff,0x1fffffffffffffffffff0ffffffffffffffffffffff0fffffffffffffffffffff,0x13ffffffffffffffff0fffffffffffffffffffff0fffffffffffffffffff0ffff,0x1fffffffffffffff022fffffffffff0ffffffff0fffffff0ffffff0ffff022000,0x1ffffffffffffffffffffff0ffffffffffff0fffffffffffffffff05ffffffff0,0x123340ffffffffffffffff0fffffffffffffffffffff0fffffffffffffffffff0,0x1ffffffff033422230ffff0ff02233004ffff0ffff04222000403340ff0430222,0x1fffff0334fff0fff0fff044ff033340222334fff04ffffffff033422230fff04,0x1034ffffffffffffff04ffffffffffffff0334fffffffffffff0ffffffff04fff,0x1ff0ffffffffffffff04fffffff0fffffff0ffffff0ffffffff04ffff02222004,0x1054033344522222233340ffffffff,
    0x41133a4d64a87cf7cad6415c3bcc6215d79156c,0x10,0x41126c161979da83cf3601a5cc75328f44d556c,0x1054222,0x45870e53bd28b23ebdb2a928b369ff68d9ed56c,0x10045,0x1d9b1965e0561dcca18d78852689797aadd556c,0x105222333,0x45870d8e8bd91823590473814e920ecf8f5d56c,0x13323434223453452223340])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_21 : Solves [3,3,3,3] ⟨[7,2072,2144,3968],3156,4095,7,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_22 : Solves [3,3,3,3] ⟨[70,2072,2144,3968],3189,4094,70,[3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x144f0f0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_23 : Solves [3,3,3,3] ⟨[84,2072,2144,3968],3198,4092,84,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x100f00000f0fff044ff0f04004000ff0ff00ff0f0242200ffff0fff0f02220,0x2dddf463bcd272be98dabaa7326e09a2adab42c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_24 : Solves [3,3,3,3] ⟨[1030,2072,2144,3968],3669,4094,1030,[3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x10f0ff0ffff0f22fff0fffffff052f0ff0fffff02,0x2867b0d8135487ea637d71a78a9464687076bec,0x14442255ff2ffffffffffff0fffff00fff0f5fffff0f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_25 : Solves [3,3,3,3] ⟨[1092,2072,2144,3968],3702,4092,1092,[3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x1fff0ffff0fffffff0fffffff0f0f0fff0fffff05fff0ff0fffff0ff0f0ff0f00,0x10fff0f5ffffff0ff0ffffff0fff0fffff0ff,0x4020dbfdcaf37596876da3ae931d9f9008072ac,0x1fffff055555ff55fffff6ff6fffffffffff0fffffffffff05555fffffffff0ff,0x1fffffffffffffffff0fffffffffffffffffffffffffffffff0ffffffffffffff,0x1fffff05555555ff5f5f6fff6ffff6ffffffffffffffffffff0ffffffffffffff,0x1ffffffffffffffffffff0f5ffffffffffffffff0ffffffffffffffffffffffff,0x10ffffff,0x393613f1a8bdb79bc7bf2edd67a2fec8babc3ac,0x1ffff6fffffffffffffff0ffffffffffffffff0fffffffffffff05fffffffffff,0x1fffffffffffffffffff0ffffff6ffffffffffffffff0fffffffffff0fffffff6,0x155555ffffffffffffffffffffffffffff0ff6fff6ffffffffffffffffffff0ff,0x1ffffffffffff0fffffffffffffffffffffffffffff0ffffffffffffffffff0f5,0x1ff044ff0f000fff555444ffffffffffffffff0fffffffff0ffffffffffffffff,0x1ffffffffffffff0ffffff6fffffffff0fffffffff0ffffffffff0ffffffffff0,0x1ffffffffffffffffff0ffffffffffffff0fffffffffff0ffffffffffffffffff,
    0x1fffff04fffffffffffff0ffffffff04ffffffff0ff0ff04ff0ff04004445544f,0x166fffffffffffffffffffffffffff066fffffffffffffffff066ffffffffffff,0x14fff66fffffffffffffffff0fff666ffffffffffffffffffffffffffff04fff6,0x1ffffffffffff0fffffffffffffffffffffffffff0fff66fffffffffffffffff0,0x1fffffffffffff045fffffff054ffffffff045ff054ff05400ffffff666ffffff,0x1ffffff0fffff0444444455545456fffffffffffffffffff0ffffffffff045fff,0x1f0ffffffffffffffffffffffffffffffffff0f6fffffffffffffffffffffff0f,0x1fff0fffffffff0fff6ffffffffffffffffffff0ffffffffffffff0ffffffffff,0x10ffffff06fffff67ffffffffffffffff0ffffffffffffffffffff,0x3931a10d780a47deef0a315bc061829a86fc3ac,0x10fffffff,0x39a9f0b35702aafb17a3e2cb34404c3e36fc3ac,0x1ffff0fffffffffffffffffff0ffffffffffffffff0fffffffffffffffff0ffff,0x10ffffffffffffffffffffff,0x3f247056de306541471dcf4e60b4c8856c3c3ac,0x10ffffffffffffffff0fffffffff7,
    0x3fabe86b432648d2e7bd845da88aaad26c3c3ac,0x10fffffffffffff0ffffffffffffffff0ffff6fffff,0x230153cf04eb3d84f77c86616e99d06a6c3c3ac,0x10f,0x2ede508259cae2a0ff828230eb64d5856c3c3ac,0x1ffffffffff0fff6ffffff6ffffffffffffffffffff0fffffffffffffffffff0f,0x1ffffffffff0f6fff6ffff6ffffffffffffffffffff0fffffffffffffffffffff,0x1fffffffffffffffffffffffffffff0fffffffffffffffff0ffffffffffffffff,0x1fffffffffffffffffff0ff6fff6fffffff7fff7fffffffffffffffffffffff0f,0x1ffffffffffffffffffff0fffffffffffffffffffffffffffffffff0fffffffff,0x1ffffff7fffffffffffffffffff0fffffffffffffffffffff0ffffff6ff6fffff,0x10ffffffffffffffffffff0fff7f,0x34cdc3f9c58bcab24f9aa20b049edb21eebc3ac,0x1ffffffff0ffff6fffffffffffffffffffffffffffffffffff0ffffff7fffffff,0x1fffffff0fffff666fffffffffffffffffffffffffff0ffffffffffffffffffff,0x1ffffffffffffffffffffffff0fffffffffffffffff0fffffffffffffffffffff,
    0x1fffffff0ffff66ffffffff77ffffffffffffffffffffffffff0fffffffffffff,0x1fffffffff0ffffffffffffffffffffffffffffff0ff0fffffffffff0ffffffff,0x1ffffffffffff0fffffffffffffffffffffffffffffffff0fffffffffffffffff,0x10fffffffffffffffffffffffffff0ffffffff77ffffffffffffff,0x3351eb8be0b2d42e206b15112f893d7deabc3ac,0x1ffffffffffffffff0ffffffffffffffffffffffffffff0fffffff6fffffffff7,0x1ffff7ffffffffffffffffffff0ffffffffffffffffffffff0fff0ff0ffffffff,0x10ffffffffffffffffffff0ffffff7,0x34cdc3532215bf201f49ded1fe13af21eebc3ac,0x10ffffffffffffffffffff0ffffffffff7ffff,0x34ccbdd3cf8842a5a29658d64cca81f1eebc3ac,0x1fffffffffff0ffffffff77fffffffffffffffffffffffffff0fffffffffffff0,0x10ffffffffffffffff,0x33530577052e7eba6e2d2d2e1bacaed2febc3ac,0x10fffffffffffffffffffffffffff0ffff0ffff7,0x2ee026bb68944e24e22914d686745f52febc3ac,
    0x1fffffffffffffffffffff0ff0ffffff0fffffffffffffffffff0ff0ffffffff0,0x1ffffffffffffffffffffff0ffffffffffffffffffffffffffffff0ffffffffff,0x10ffffffffffffffffffffffffff0f5ffffffffffffffff0fff0ff0ff,0x3f23b45b8d46cf273516d07d67a2fec8babc3ac,0x1ffff04ffffff0fffffffff0ffffffffff0fff0ff0444ff0ff0400fffffffffff,0x1ff6fff4ffffffffffffffffffffff0f6ff4ffffffffffffff0f6ff6fffffffff,0x1ffffff0fffffffffffffff0444fffff6fff6fffffffffffffffffffffff04fff,0x1ffff0ffffff0ff0ff0ff0ff000ffffffffffffffffff0fff66ffffffffffffff,0x1f0ffffffffffffffff0fffffffffffffff0ffffffffffffffff0fffffffff0ff,0x1fffff0ffffffffffffffffffffffffffffff0fffffffffffffffffffffffffff,0x1fffffffffffffffffff0fffffffffffffffffff0ffffffffffffffffffffffff,0x1fffff06fffff7ffffffffffffffff0fffffffffffffffffffffffffffffffff0,0x1ffffffffffffffffffffffffff0ffffffffffffffffffffffffff0ffffffffff,0x100fffffffffffffffff0f,0x2ce278ca82b49813e39ca5827365522994101ac,0x10,
    0x334cdea479385ab5ae203ce472b7c09924d01ac,0x10,0x2ddcc537eaeb63ca1e0d8bcc2b62b171c8d01ac,0x100,0x3faca50bec93e3d7e65077591ea964d113901ac,0x10,0x2dddde634f524b2f87fc985072c0cfd113901ac,0x10,0x33511dd6e81996055c2d18061574863a90ec1ac,0x10,0x2de12a0742464eca4bed180615740f4b6cec1ac,0x100,0x3fa92132d5a1441e482212f2925ad94184ac1ac,0x1000,0x2de20b1c13ce3be3a8f4fdda44f8611a56581ac,0x100,
    0x3faca50be5aec1989c2cf7b6a24ae33b64841ac,0x100,0x335155f94cb0d3f02a33b24c925ad94184ac1ac,0x1ffffff0fffffffffffffffffffffffff0ffffffffffffffffffffffffffffff0,0x1ff0ffffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffff,0x1fff77ffffffffffffffffffffffffff0ffffffffffffffffffffffffffffffff,0x10ffffffffffffffffffffffffff0fffff,0x3f2e5304a25d17512878d786e1611ca010c65ac,0x10ffffffffffffffffffffffffff0ff0ffffff7,0x2edca300de9b60e5108837176f7892fd67c65ac,0x1fffffffffffffff0ffffffffffffffffffffffffffffff0fffffff6ffffffff0,0x1ffffffffffffffffffff0fff4ffffffffffffffffffffff0fff0ff0fffffffff,0x10ffffffffff,0x335060d53ba28a5c13ff024c925ad94209ccdac,0x14ffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_0 : Solves [3,3,3] ⟨[7,1104,2072,2144,3968],3708,4095,7,[3,3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_1 : Solves [3,3,3] ⟨[38,1104,2072,2144,3968],3709,4094,38,[3,3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x1f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_2 : Solves [3,3,3] ⟨[44,1104,2072,2144,3968],3710,4092,44,[3,3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x1f02220])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_3 : Solves [3,3,3] ⟨[70,1104,2072,2144,3968],3709,4094,70,[3,3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffff0ff0ffff0f0ff0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_4 : Solves [3,3,3] ⟨[76,1104,2072,2144,3968],3710,4092,76,[3,3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x1f0ffff0ff000000fffff0fffff0fff0f0f0000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_5 : Solves [3,3,3] ⟨[518,1104,2072,2144,3968],3965,4094,518,[3,3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x1fffffffffffffff0ffffff0fffffffff0ff0fff0fffffffff022ffff0f0ff022,0x1555255522226fff2fffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_6 : Solves [3,3,3] ⟨[548,1104,2072,2144,3968],3966,4092,548,[3,3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x10ffffffff0fffff0ffffffff0fffffffff0ffff0ffffff0fffff0ff0ff0f0000,0x1ffffffffffffff06fff6fffffffffffffffffffffffff06ff6ffffffffffffff,0x1f0fffffffffffffffffffff0f6ff6fffffffffffffffff0f6fff6fffffffffff,0x16fffffffffffffffffff0fffffffffffffff0fff6fff6fff6fffffffffffffff,0x15555fffff6fff66ffffffffffffffffff0ffffffffffffffffffffffff0ff6ff,0x10fffffffffffffffffff0fffffffffffffffffffff0ffffffffffffff05,0x34cdbf0dcbc2a5886b98c9b7066e636a6bc836c,0x1f0fffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffff0,0x1ffffff0fffffffffffffffffffff00ffffffffffffffffffffffffffffffffff,0x10ffffffffffffffffffff0fffffff7fff7fffffffffffff,0x3fae9dc54eebfa7e8a2fa9cf4d716ad3ee4836c,0x10ffffffffffffffffffff0ffffffffff7fff,0x34ceb90285e98b0ba16ebdec76e53ca1ee4836c,0x1f0ffffffffffffffffffffffffffffffffff0ffffffffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_7 : Solves [3,3,3] ⟨[552,1104,2072,2144,3968],3964,4088,552,[3,3,3,3,5],[3,1]⟩ := by
  apply replay_ok (w := [0x1245524226ff2fffffffffffffff0fffff0fffffff0fffff024220])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_8 : Solves [3,3,3] ⟨[580,1104,2072,2144,3968],3966,4092,580,[3,3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x1ffff0fffffff0fffff0ffffff0ffffffff0fffff0ffffff0ffff0ff0ff0f0000,0x16fffffffffffffffffffffffffff0666ffffffffffffffff0fffffff0fffffff,0x1fff0f666fffffffffffffffffff0f6666fffffffffffffffffffffffffff0666,0x1ffffffffffffff0fff6666ffff6fffffffffffffffff0fffffffffffffffffff,0x1fffff6666fffffffffffffffffffffffffff0ff666ffffffffffffffffffff0f,0x1ffff666ffffffffffff0ffffffffffffffffff0fff6666fffffffffffffffff0,0x1fffffffff0ffffff0ffffffffff0fffff0fffff0ffffff0ffff0ff0ff0f00000,0x1ffff0ffffffffffff0fffffffffffffffff0ffffffffff0fffffffffffff0fff,0x1fff0ffffffffffffffff066fffffffffffff0ffffffffffff0ffffffffffffff,0x1ffffffffff0ffffffffffffffffffffffffffff0ffffffffffffffffffffffff,0x1fffff05ffffffff0ffffff05ffffff0ffff0ffff05ff0ff0500500ffffffffff,0x1f05ffffffffffffff0fffffffffffff0fffffffffffff05fffffffffffff0fff,0x1ffffffffffff0fffffffffffffffff05fffffffffffffffff0ffffffffffffff,0x1ffffffffffffffff0ffffffffffffffffffff0ffffffffffffffffff05ffffff,0x100ffff,0x2e5710269de770e31bd953d0d9e67b1a778b76c,
    0x1065,0x2de3259ddf750bd21fddc61b90b6d77c078b76c,0x1065,0x2de3259d9e096455256825c1bf27e54b278b76c,0x1065,0x2ddddfd7fb781b55e474d8493c32ebc2278b76c,0x1056,0x2ed9b6335b15564568b6df151575cfce16fb76c,0x1056,0x2ee03aaaf672d64f7bdbc73b8b1b70a916fb76c,0x1ffffff0fffffffffffffffffff0ffffffffffffffff055555555556666565656,0x10ffffffffffffffffffff,0x3f258aae8a2bbb7c7376ab9e60b4c8856bc836c,0x10ffffffffffffffff0fffffffff7,0x3faea0a212fd710134aa3ccda88aaad26bc836c,0x10fffff,
    0x23032c8c695839c818c613d544ba262a6bc836c,0x1ff0ffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffff0,0x10fffffffffffffffffffffffffff0ffffffff77ffffffffffffffffffffffff,0x3faea0a212fd75039f4ccf0e60b4670fae4836c,0x10fffffffffffffffffffffffffff0fffffffff7,0x3fae4009214f54104efd4616607e3a8fae4836c,0x1fff7ffff7ffffffffffffffffffff0ffffffffffffffffffffff00fffffffff0,0x10ffffffffffffffffffff0fff,0x3fae9aa4042d08cef3467c51fe13af21ee4836c,0x10ffffffffffffffffffff0ffffffffff7ffff,0x459ce88dfb7c795a1f8d38964cca81f1ee4836c,0x1fffffffffff0ffffffff77fffffffffffffffffffffffffff0fffffffffffff0,0x10ffffffffffffffff,0x3faea0a1fa2b3a9674a7612e1bacaed2fe4836c,0x10fffffffffffffffffffffffffff0ffff0ffff7,0x3fae9dc4ce6a3280fea4d25686745f52fe4836c,
    0x1ffffffffffffffffffffffffff0fffffffffffffffffffffffff0f0ffffffff0,0x1ffffffffffffffffffffff0ffffffffffffffffffffffffffffffffff0ffffff,0x1ffffffffffffff0ffffffff77ffffffffffffffffffffffffff0ffffffffffff,0x10ffffffffffff,0x3fada83d06ee968d92c45686e1611ca010c1b6c,0x10ffffffffffffffffffffffffff0ff0ffffff7,0x3fae9dc4c9a61a02bcf66fd76f7892fd67c1b6c,0x1fffffffff0ffffffffffffffffffffff0ffffffffffffffffff0ff0ffffffff0,0x10fffffffffffffffffffffffffff0ffffffffffffff,0x34ceb902fda69caa4734e8fbfa3588b8aac1b6c,0x10ffffff0ffff0ff0ff0f00000ff00fffff0fffffffffffffffffff0ffffffff7,0x1ffffffffffffffffffffffff0ffffffffffffffff0ffffffffff0fffff0fffff,0x1ffffffffff0ffffffffffffffffffff0ffffffffffffffffffffffffffff0fff,0x10ffffffffff,0x34ceb902fda6b9a08ce3efb9acca81f1e67376c,0x1fffffffffffffffffffffffffffff0fffffff0ffffffffffffff0ffffffffff7,
    0x1ffffffffffff0ffffff0ffffffffffffffff0fffff7ffffffffffffffff0ffff,0x10fffffffffffffff,0x34ceb919310d9004a9d67f9644254a18befe76c,0x1ffffffffff0ffffffffffffffff0ffffff0fffffffffffffffffff0ffffffff7,0x1fffffffffffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_9 : Solves [3,3,3] ⟨[584,1104,2072,2144,3968],3964,4088,584,[3,3,3,3,5],[3]⟩ := by
  apply replay_ok (w := [0x1ffff0ffffff0ff044ff0f040ffffff0ff044ff0f040fff0f0f000004f0400040,0x10fffff0fffffff0ffff0ffff0fff0f0f0000046664666644ffffffffff0fffff,0x1fffffff0ffffffffff0ffffffffffffff0ffffffffffff0ffffff0ffffffffff,0x100ffffffffffffffffffffffffffff0ffffffffffffffff0666666ffffffffff,0x1ffffffffff044fffffffffff0fffff0fffffffff0ffff0ffffff04ff0ff0f044,0x1fffffff04fffffffffffffff06664fffffffffffffffff0fffffffffff0fffff,0x1fff0ffffffffff0ffffff0fffff0fffff0ff0f00004fffffffffffffffffffff,0x1fffffffffffffff0ffffffffffffffff06fffffff0ffffffffffff0fffffffff,0x1fffffff0fffffff0fffffff0ffffff0ffffffff044ffff0ff0ff0f04400fffff,0x1fffff0ffffffffffffffffff0ffffffffffff0fffffffffffffffff044ffffff,0x100ffffffffffffff04fffffff,0x2de22a17d28c700774611fbc99238e49e01c16c,0x106444,0x3fae9dc4cd7bcdb27721c8f3a81fd47b5e1c16c,0x1060,0x2eda13f0719d57e0f284916e9fd870935e1c16c,
    0x104440,0x2ee0297d0a977d63825a339501b537dcdf1c16c,0x10ffffffffffffffff064666644606,0x3faea0a212bdf4e22f6da068608aaad2638416c,0x10fffffffffffffffffffffffffff04,0x2ede2f533ca0c1ac0ba2b2cd56745f52f60416c,0x10ffffffffffffffffffffffffff0f0,0x391c7d8f3da6c4f92cc58e548939d24dd9b616c,0x14444ff0fffffffffffffffffff04ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_10 : Solves [3,3,3] ⟨[1030,1104,2072,2144,3968],3709,4094,1030,[3,3,3,3,5],[1]⟩ := by
  apply replay_ok (w := [0x1fffffffffffffff0ffffff0fffffffff0ff0fff0fffffffff022ffff0f0ff022,0x1ffffffffffffffffffffffff0ff6ff6ffffffffffffff022226fff2fffffffff,0x1fffffffffff0ffffffffffffffff02fff6ff2fffffffffffffff0fffff6fff6f,0x1fffffffff0fffffffffffffffffffff0fffffffffffffffff0ffff66ffffffff,0x1fffff0fffffffffffffffffffffffffffffffffff0ffffffffffffffffffffff,0x1ffffffff77ffffffffffffffffffffffffff0fffffffffffffffffffffffffff,0x10ffffffffffffffffffffffffff0,0x334f948f1c96cccdceb4cf4e60b46568cdffe6c,0x1fffffffffffffff0fffff0ffffff0fffffffffffffffffff0ffff6ffff6ffff7,0x1ffffffffffffff0fffffffff0ffffff0ff0ffff0f0ff0f000fffffffffffffff,0x1ffffff0ffffffffffffffffffffffffffff0ffffffffffffffff0fffffffffff,0x1fff0fffffffffffffffff0ffffffffffffffffffffffffffffff0fffffffffff,0x1fffffffffffffff0fffffffffffffffffff0ffffffffffffffffffffffffffff,0x10ffffffffffffffffffffffffff0fffff7ffffffffffffffff0ffff,0x2edca30ec18630b32aaa3e83207e38e8c8c766c,0x1ffffffffff0ffffffffffffffff0fffffffffffffffffffffffff0fffffffff0,
    0x1ffffffffffffffffffffffffffff0ffffffffffffffff0ffffffffffffffffff,0x100f,0x34cc97a8d6ad54c4e80d9b2e59f65e5a169666c,0x10,0x2ed9b4e68caf170120bfb5e46f7c45bec01666c,0x10,0x34c832d973b2e0352366c7e50297d5b2001666c,0x10,0x399d7e87f1371530025e56460fb218ba1fab76c,0x100,0x34cad5bc4b2791c5468eba28caa1f652001666c,0x10,0x230248fb2a4fd9ce6cca18bcf4d031f3474e66c,0x10,0x2301428688f9fb4d3bc702f1f4d032065de266c,0x100,
    0x34cd9e8173af0fe4e179c0180a1b44a339e266c,0x100,0x23012fc73ed6998cfed4db42532f8dad6ace66c,0x1000,0x34cc980cccf6640de25b832092bc5fcd6ace66c,0x100,0x3945d67e9db6e837ae7f3054ad44e589da0e66c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_11 : Solves [3,3,3] ⟨[1060,1104,2072,2144,3968],3710,4092,1060,[3,3,3,3,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffff0ffff0ffffffff0ffff0ffffffff0ffff0ffffff0fffff0ff0ff0f0000,0x1ffff066ff6fffffffffffffffffffffffff066f6ffffffffffffff0ffffffff0,0x1fffffffffffff0f66f6fffffffffffffffff0f66ff6fffffffffffffffffffff,0x1fffffffffff0fff66ff6fff6fffffff7fff7fffffffffffffffffff0ffffffff,0x10ffffffffffffffffffff0ffff,0x3fab08ddf0fcf51fafc399ac824fc704c9c836c,0x1fffffffffffffffffff0ffffffffffffffffffffffff0ff66f6fffffffff7fff,0x1ffffffffffffffffffff0fffffffffffffffff0fffff66ff66fffffffff77fff,0x10fff,0x34ca1af0fe3f9dcb93bf404dc8d6ff38aac1b6c,0x1ffffff0ffffffff0fffffff0fff0fffff0ff0ff0f00000ffff66f6fffffffff7,0x1fffffffffffffffff0fffffffffffffffffffffffffff0ffffffffffffffff0f,0x10ffffffffffffffffffff0ffffffffffffffffffff0fffffffffff,0x34ccbdd3cf76c1471f9acdc542e53ca1e67376c,0x10fffffffffffffffffffffff0fffffff0ffffffffffffff0ffffffffff7,0x34ccbdd3cf76b2f8eaa1b131a02db5ff652576c,
    0x1ffffffff0ffffffffffffffff0666fffffff0ffffffffffffffff0fffffffff7,0x1fffffffffffffff0ffffffffffffffffffffffffffff0fffffffffffffffffff,0x1ffffffffffffffffffffffffffffff0fffffffffffffffffffffffffff0fffff,0x1fffffffffffff0fffffff66ffffffff77ffffffffffffffffffffffffff0ffff,0x1fffff0fffffffff0ffff0ffffff0fffff0ff0ff0f00000ffffffffffffffffff,0x1fffffffffffffffffffffffff0fffffffffffffffffffffffffff0ffffffffff,0x1fffffffff0ffffffffffffffffffffffffffffff0ffffffffffffffffffff0ff,0x1ffffffffffffffffff0ffffffffffffffffffffffffffffffff0ffffffffffff,0x10ffffffffffffffffffffffffff0ffff7ffffffffffffffffff0fffff,0x3fab08ff5bae8151f6d6e6db8d81a016b94c76c,0x1ffffffffff0ffffffffffffffffffffffffff0fffffffffffffff06ffffffff7,0x1fffffffffffffff0fffffffffffffffffffffffffffff0ffffffffffffffffff,0x100ffffff,0x2ddf8db21c151779a535735b4454ef12e08b76c,0x10,0x2ddceaadf6e4b000d878133744c995b6608b76c,
    0x100,0x34c939b216d9f644f5f6037d3cc90657ba8b76c,0x100,0x34c939b21618da730e293eb2b0fd40dc3a8b76c,0x100,0x2302237ccebb94effd9e3749d105407c3a8b76c,0x100,0x34c939b21c44d8da9a499bff510e6369e6a776c,0x10000000000,0x2770c1d129deb249ed866160e42c0e031ca736c,0x1ffffff0fffffffffffffff0fffffffff0ffff0ffffff0fffff0ff0ff0f000000,0x1ffffffffffffff0ffffffffffffffffffffffffffff0ffffffffffffffffffff,0x1ffff0fffffffffffffffffffff0ffffffffffffffffffffffffffffff0ffffff,0x1fffffffffff0fffffffffffffffffffffff0ffffffffffffffffffffffffffff,0x10ffffffffffffffffffffffffff0ffff7fffffff,0x3fadabc364c6fffda67dd27be8da6016b94c76c,
    0x1ffffffffffff0fffffffffffffff00fffff00fffffffffffffffff0ffffffff7,0x1ffffffffffffffffffff0ffffffffffffffffffffffffffff0ffffffffffffff,0x100ffffffffffffffffffffffffffffff0,0x1c14128c1dda5147c0edecfcdbfc5b12e08b76c,0x10,0x2ddf8db21c11bd371019cb6219f829b6608b76c,0x100,0x34c939b216d9f644f6a55e747f14dc6e3a8b76c,0x100,0x34c939b21618da730e1aa1c912e628fc3a8b76c,0x100,0x34c939b21c44e239ff5627ffa32b407c3a8b76c,0x100,0x34c939b21c44d8daf4b4837d866e6369e6a776c,0x10000000000,0x34ca39195f6da21ecaba71a1a24f8db39ec776c,
    0x1ffffffffffffffffff0ffffffffffffffffffffffffffffffff0ffffffffff00,0x10fffffffffffffffffff0ff,0x34addfb539d059ceee8102333bdd15d4dfdb76c,0x10fffffffffffffffffff0,0x287859f503846e9a67c3a15a7ba11e4e2dc836c,0x1ffffffff0fffffffffffffffffffffffffffffffff0ffffffffffffffffffff0,0x1ff00fffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffff,0x10fff0fffffffffffffffffffffffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26_12 : Solves [3,3,3] ⟨[1064,1104,2072,2144,3968],3708,4088,1064,[3,3,3,3,5],[3,1]⟩ := by
  apply replay_ok (w := [0x100ffff0fff0f0f00000ffff0f0ff0f00024220,0x2ddeacd5040a6e728b15eea9e8a5e4eeea6e96c,0x10,0x2ede3f7cdcd39798577982f03a9197c5eede96c,0x10,0x2ddead08dd8525dac35b19b785c7e89860e296c,0x10,0x2ede3f696be3c180bdca79d02b0a8296c0e296c,0x10fff0,0x2ede3e939194b37d5d4fec5519d4b468dbf396c,0x10ff0ffffff0224220,0x2e553a751928ed6812a4282d2ba5286a208e56c,0x10ff0ff0f00000242266624422227fff2ffffffffffffffffffff0f0fffffff0f,0x1fffffffffff07f7fffffffffffff0f0fffffffff0fffff0fffff0ffffff0ffff,0x1fffffffffffffffff0f7ff7ffffffffffffffffffffffff07ff7ffffffffffff,0x1fffff0ff7f7ffffffffffffffff0fff7ff7ffffffffffffffffffffffff0f7f7,
    0x100fff7f7ffffffffffffffff0fffff7ff7fffffffffffffffffff,0x3fab08ddfff7d29ca4f360be8ce84461e01c16c,0x10,0x3faa2700faa7c7874b66b4b134351ee5601c16c,0x100,0x4694b4b0b2039753906b58c640d8c6fc3a1c16c,0x100,0x4694b4da5ae117a12683ec865a14423c3a1c16c,0x100,0x3fa946f40026ac3683ddb78dc06d697c3a1c16c,0x100,0x3fa946bc7454a5bda38a193bf2abd069e63816c,0x10770000000,0x3fa946f40026afbc8cfd605d2e99d069e63816c,0x100ffffffffffffffffffffffffff0000,0x34ccbdd3cf88429c19503d81e4666f16be8f16c,
    0x10fffffffffffff066fffffff7,0x2301fdfe6dc731d44f35f1616e99d06a638416c,0x10f,0x2edf202a95a14066cd311530eb64d585638416c,0x1ffff0f0ff0ffffffffffffffffffffffff00ff0ffffffffffffffffffffffff0,0x100ff0ff0ffffffffffffffffffff,0x2ede3f344a7b5aa42d50d8a76ce84461e01c16c,0x10,0x469595ad06efbd139006325314351ee5601c16c,0x100,0x34ccbd8b2de57c4477a5bd7f00d8c6fc3a1c16c,0x100,0x34ccbd8b2d245dd8c1697e771a14423c3a1c16c,0x100,0x34cc980cccf7b7d5966d9f93806d697c3a1c16c,0x100,
    0x34cc980cccf7bb5b9f8d4862ee99d069e63816c,0x10000000000,0x2d9f1e0d24d19340a193ce38ee7523ae977816c,0x1000000,0x34c938eca09c17dee8a1b6d929f041da75d156c,0x100,0x34c939b75f07c2d891672e6eb216c7d46dd156c,0x10,0x34c939b75f07c2d891673a56d9008221449156c,0x100,0x2edaba9935e718ef26d34b00441416e443b156c,0x10,0x4694b4bc095e1f24eb1e9e31c10a62b747d556c,0x100,0x34c939436b1e2d97e5e6a6bf1cdc90dbd9d156c,0x10,
    0x2edf1f5d76bf0b69273257ef8bfb093dd5ed56c,0x100,0x2ddeacc713b04b73120f8e14f12a15fc6dd156c,0x10,0x2ddeacc713b04b73120f99fc21c317e9449156c,0x10,0x2edaba9935aacfd85e42c5e0c58e33a7c6ad56c,0x10,0x34ccbd90761348d7faa1eaa4a4aee6329fd556c,0x1000,0x34c939d5ebd327d127f15c3dd17a39130b7e56c,0x10,0x34c939d5ebdb33a4496741e0dda29875b4fe56c,0x10,0x2edabafd3183ec60bf88cd52f8844f1434fe56c,0x10,
    0x34cad63c732f7619ebc696ce87a296f1eb7e56c,0x100,0x2edabba3d5089a7d555d89166a4aac0434fe56c,0x10,0x1d12c3cd739094cc65b1ce0dafafd8457c3656c,0x100777777777,0x1d12c452c356e0fed3f68e4b4bd4e4b64fce56c,0x10,0x34ccbdaf02e62a98f2ceb78ef74b87ef7b7e56c,0x10,0x3fab08e077ed2c7851ab16c7193bbce6657e56c,0x100,0x2edf207331ccb23eb8bbca223aebaf1e757e56c,0x10000,0x2edf207331c85e3eeca955695430455e757e56c,0x100,
    0x34ccbd1304e74fd97792a220013a82bc92ca56c,0x10777777700,0x34cad668e30335d92bf64cd088cfec18fdb656c,0x100,0x2edabba3d50a0d0bfc1d70a2288efbe1be6e56c,0x10,0x3fa946f3ec70fde8bf8d06f02a8ef450187e56c,0x100,0x34cad636e52e21c13f9936ff240d7a8f537e56c,0x10,0x2edf1f6892ac19a8feb2aa4a50bbfe6f137e56c,0x1000,0x2edf2046c1f5de21369aa91e7c1cb817137e56c,0x100,0x34ccbd293cd4eaff86c18dd0140875ccf2ca56c,0x10777770000,
    0x34c939fab871dc9a41a980310a0247aefbb656c,0x1000,0x1c16b594ca216f5069d39f029aecc7b0c14756c,0x10,0x3fa946f4050c2066c5b12b94c5721749014756c,0x100,0x2edf2046c1fdeb4c07dde26adce17ee7324756c,0x100,0x3fa946d5783a344d7977cab80a50fae7324756c,0x100,0x3fab08c1f00007a48f49a0df2f4fbdc7324756c,0x100,0x3fa946f3f15258d845a540a90070bcb4de6356c,0x10777000000,0x34c939fab87c11ebcd8973efd1c2bcb4de6356c,0x10000,
    0x3e3045b5ace92c12efefb9c66e2068fd49d256c,0x10000700000000,0x2ede3ed25962cbe68c74e8639bcb74e7c14756c,0x10,0x34c938f019589afe3b8a2825ccde80e0014756c,0x100,0x34c939ce4896a8d0c0551411599f9280324756c,0x100,0x3fab085b2d4b786e77faa082f8c56487324756c,0x10000,0x2edf207331d9204b470bf29f7278ce97324756c,0x10,0x3fab08e07cd81bbc481767501eebd584de6356c,0x10000000000,0x2edf207331d923d18174c4c0eb64d584de6356c,0x1000000,
    0x3faa27c60ea41966e821f3a0d17a39130b7e56c,0x10,0x3faa27c60ea419669fe4a950dda29875b4fe56c,0x10,0x2dddcb6722dc587e039e8ce308844f1434fe56c,0x10,0x459c29cf27420ba849537a1ea7a296f1eb7e56c,0x100,0x3fab08bc5466fae68010a5832a4aac0434fe56c,0x10,0x1c16b53496efe8127d6865d7c5cad8457c3656c,0x10,0x459c2a1a1872f3af8a2d1b75c5cad85892ca56c,0x100,0x459c29f06f9783648b86f14f12134ba61aca56c,0x100,
    0x3fab08bc546719c66955fea5ed52ace85fb656c,0x1000,0x3fa9466e896aa5fe9b906adc65bf7d985fb656c,0x1000,0x34c939b21c44f47164535a66688efbe1be6e56c,0x10,0x4694b4b6c69aa2515ba277cfca8ef450187e56c,0x100,0x34cc982e20c2a5bc0de7f3e2240d7a8f537e56c,0x10,0x34ccbcc3362fb7ed513dad3550bbfe6f137e56c,0x1000,0x34ccbd2737a34054057db9817c1cb817137e56c,0x100,0x34ccbd27284eb5ef37334f4a2c9e75ccf2ca56c,0x10000000000,
    0x2be68ebb3acdd2fc2b9f7a9b8ea718b5b97656c,0x100,0x1c16b56eef22f5c75dad7895daecc7b0c14756c,0x10,0x459c29f075c0978993626f0c45721749014756c,0x100,0x34ccbd2737a341ab6d0dc2dadce17ee7324756c,0x100,0x459c29cf2741ef19c215de14ca50fae7324756c,0x100,0x34ccbdac8734e0a92aaee6461f4fbdc7324756c,0x100,0x34ccbd8b288ab9aa39b9894a11c2bcb4de6356c,0x10000000000,0x34ccbd518697ccd20205d70d91c2bcb4de6356c,0x1000,
    0x2edf202a8baf6b633cc3de6720887567ccab56c,0x10ff0ffffff02242200000000000,0x401f2f4ea2814bc9c4d7d82d2ba5286a208e56c,0x10fffffffffffff024422227fff2ffffffffffffffffffff0f0fffffff0f,0x46977ccf4710c2725b0d4126f5973fcdc82056c,0x10fff7f,0x469754615de6ebaf76a66e7bf5973fcdc82056c,0x1000fffffff7ff0fffffffffffffffffffffff0,0x34cc04cf303fe51fdcec43a0d17a391315ef56c,0x10,0x34cc04cf303fe51f94aef950dda29875bf6f56c,0x10,0x230051f0f024c1ad8b183ce308844f143f6f56c,0x10,0x34cc2471d20f6971311de21ea7a296f1f5ef56c,0x100,
    0x2eddac5aa970d061bba825832a4aac043f6f56c,0x10,0x34cbcabf02edfd09f46999d7c5cad84586a756c,0x10,0x34cc2ab18152088d46751f75c5cad8589d3b56c,0x100,0x34cc11b296059054598b494f12134ba6253b56c,0x100,0x2edd9b2b67aaefcefcb13ea5ed52ace86a2756c,0x1000,0x230051f0e55efe4de5abaedc65bf7d986a2756c,0x100,0x34cbc99c105134da418a9ea9c5cad84586a756c,0x10,0x469743321264083b4a35bb9692134ba6253b56c,0x100,
    0x3838dbf6ef81b43a94b4385933fbc982ab9756c,0x100])
  decide +kernel

private def children_check_0_26 : List Node :=
  [⟨[7,1104,2072,2144,3968],3708,4095,7,[3,3,3,3,5],[1]⟩,
    ⟨[38,1104,2072,2144,3968],3709,4094,38,[3,3,3,3,5],[]⟩,
    ⟨[44,1104,2072,2144,3968],3710,4092,44,[3,3,3,3,5],[1]⟩,
    ⟨[70,1104,2072,2144,3968],3709,4094,70,[3,3,3,3,5],[]⟩,
    ⟨[76,1104,2072,2144,3968],3710,4092,76,[3,3,3,3,5],[]⟩,
    ⟨[518,1104,2072,2144,3968],3965,4094,518,[3,3,3,3,5],[1]⟩,
    ⟨[548,1104,2072,2144,3968],3966,4092,548,[3,3,3,3,5],[]⟩,
    ⟨[552,1104,2072,2144,3968],3964,4088,552,[3,3,3,3,5],[3,1]⟩,
    ⟨[580,1104,2072,2144,3968],3966,4092,580,[3,3,3,3,5],[]⟩,
    ⟨[584,1104,2072,2144,3968],3964,4088,584,[3,3,3,3,5],[3]⟩,
    ⟨[1030,1104,2072,2144,3968],3709,4094,1030,[3,3,3,3,5],[1]⟩,
    ⟨[1060,1104,2072,2144,3968],3710,4092,1060,[3,3,3,3,5],[]⟩,
    ⟨[1064,1104,2072,2144,3968],3708,4088,1064,[3,3,3,3,5],[3,1]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_0_26 : children ⟨[1104,2072,2144,3968],3708,4088,1104,[3,3,3,5],[1]⟩ 3 true = children_check_0_26 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_26 : Solves [3,3,3,3] ⟨[1104,2072,2144,3968],3708,4088,1104,[3,3,3,5],[1]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1104,2072,2144,3968],3708,4088,1104,[3,3,3,5],[1]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_0_26]
  intro q hq
  simp only [children_check_0_26, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_0_26_0
  · exact check_0_26_1
  · exact check_0_26_2
  · exact check_0_26_3
  · exact check_0_26_4
  · exact check_0_26_5
  · exact check_0_26_6
  · exact check_0_26_7
  · exact check_0_26_8
  · exact check_0_26_9
  · exact check_0_26_10
  · exact check_0_26_11
  · exact check_0_26_12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_0_27 : Solves [3,3,3,3] ⟨[2054,2072,2144,3968],3157,4094,2054,[3,3,3,5],[2,1]⟩ := by
  apply replay_ok (w := [0x10f0ff0ffff03223fff0f03322205250f02032,0x19047feeeeb0405b500639b6894396d4176496c,0x10f0,0x37d9f1a47f21b9f030a51bab156a4c51d4b796c,0x10030,0x1d0d73529c2dce62b4cbed2a7b52b39e606956c,0x10f03533,0x38890dbe0a02af2d7bad9f30675d0ed36f1b56c,0x100,0x375b8c56de7bbcd9e763bd5487d431fe9d9d56c,0x10,0x3b05dc345c49b8131ec685345da44efc5d4956c,0x10,0x1b113ddeb96b118877b1898ed708977c594156c,0x10ffff0f3fffffff0ff0fffff0ff03f002230,0x3a9b98680154963b3a900054406acfdca60b76c,
    0x10f3fffff0,0x3a1e000a0f3e64ba6b669117823f8592460b76c,0x1ffffffffffffffffffffff0f3fffffffffffffffff0fffffffffffffffffff03,0x10f3fffffffffffff0fffffffffff6fffff,0x3a9adc35e2a75dad533d16d91b3a3e63328836c,0x1ffffffffffffffffff0f3fffffffffffffffff05353fffffffffff0fffffffff,0x10fffffffff,0x1a9832ede6ea6ec3c92fab7e032610ea63d836c,0x10f3fffffffffffff0fffffffff,0x19a31e195bdc14cca35efe6493b54307529836c,0x1fff0fffff0ffffff0ff0fff0ff0fffffffff022ffff0f0ff0220353fffffffff,0x1fffff0ff6ff6ffffffffffffff022226fff2ffffffffffffffffffffffff0f0f,0x1ff0fffff66ff6ffffffffffffffffffffffffffffffff0ffffffffffffffffff,0x1f0ff66fffffffffffffffffff0ffffffffffffffff02fff6ff2fffffffffffff,0x1fffffffffffffffff0fffffffffffffffff0ffffffffffffffffffffffffffff,0x1fffffffffffffffffffff0fffffffffffffffffffffffffffffffff0ffffffff,
    0x1fffffffffffffff0ffffffff77ffffffffffffffffffffffffff0fffffffffff,0x10fffffffffff,0x1cdd2402241ac3f64ab0e2f8dd42804b725886c,0x1fffffffffffffff0ffff0fff0fffffffffffffffffffff0ffffff6ff6ffffff7,0x1fffffffffffffffffff0fffffffff0ffffff0ff055ff0f050fffffffffffffff,0x1ffffff0ffffffffffffffffffffffffffffff0fffffffffffffffff055ffffff,0x1fffffffffffffffffff05fffffffffffffffffffffffffffffff0fffffffffff,0x10ffffffffffffffffffffffffff0fffff7ffffffffffffffff0,0x1d055ebe1cb6eaf7b901df437db0d38ad2a186c,0x1ffffffffffffffffff0fff2ffffffffffffffffffffffff0555555fffffffff0,0x10ffffffffffffff,0x399ea7fa022338175d8df28a426ba940c9cd46c,0x1fffffffffffffff0ffffffffffffffffffffffffffffffff0ffffffffffff022,0x10fffffffffffffffffff0ffff,0x3249b710e23e4c3ef9323828ce241f4c568a06c,0x10fffffffffffffffffff0f,
    0x3897076041c2f63ca9fdf28a532f79b4d68a06c,0x1fffff0ffffffffffffffffffffffffffffffff0fffffffffffffffffffffff0f,0x10fffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff,0x10ff0ffffff0225220fff0fffffffffffffffffffffffffffffffff00f,0x33ce29dc37e2ad220c06fb6115d2313ef06f86c,0x10fffffffffffff025522227fff2ffffffffffffffffffff0f0fffffff0f,0x3aba8021802c8420090d4126f5972bd4d15186c,0x10fff7f,0x3aba57b39702ad5d24a66e7bf5972bd4d15186c,0x1000fffffff7ff0fffffffffffffffffffffff0,0x38415e6ab2ec765e154b32407c13960d31d086c,0x10,0x3841db654b6fcf6e1b387b13b81424c5ff9086c,0x10,0x384196a842d599ffa8ae7dae009fe8ed3f9086c,0x10,
    0x3abaa2c8b5818899c73029f231ae168325d086c,0x100,0x393f0972b7787759bce1f944059f071d3f9086c,0x10,0x393f0972b778a5c9acad7ea5dff47d3284ac86c,0x10,0x3abaa90861074487324aafaba116fc8098ec86c,0x100,0x3aba90097a36b838773d8ef7049317d689ec86c,0x100,0x393ef84375b2a65704713ea5ed5298ef735886c,0x1000,0x384196a83f0d434c0debaedc65bf699f735886c,0x100,0x1bf5ad2e520f049b22c67e585391617ee4ac86c,0x10,
    0x3aba803085340be8d35d8f63049317d689ec86c,0x100,0x1c48cbc205be86c0fe6798c8a7af79dff46886c,0x10fff2ffffffffffffffffffff000,0x1c920ea02bacc7dea31d66f6f0f3208906cc86c])
  decide +kernel

private def roots_0 : List Node :=
  [⟨[35,76,112,3968],2170,4095,35,[3,3,3,5],[2]⟩,
    ⟨[42,76,112,3968],2175,4094,42,[3,3,3,5],[2,1]⟩,
    ⟨[67,76,112,3968],2154,4095,67,[3,3,3,5],[2,1]⟩,
    ⟨[19,28,2144,3968],3162,4095,19,[3,3,3,5],[2]⟩,
    ⟨[7,88,2144,3968],3188,4095,7,[3,3,3,5],[]⟩,
    ⟨[22,88,2144,3968],3197,4094,22,[3,3,3,5],[]⟩,
    ⟨[38,88,2144,3968],3189,4094,38,[3,3,3,5],[2]⟩,
    ⟨[52,88,2144,3968],3198,4092,52,[3,3,3,5],[2]⟩,
    ⟨[70,88,2144,3968],3189,4094,70,[3,3,3,5],[2]⟩,
    ⟨[7,1048,2144,3968],3668,4095,7,[3,3,3,5],[1]⟩,
    ⟨[70,1048,2144,3968],3701,4094,70,[3,3,3,5],[]⟩,
    ⟨[84,1048,2144,3968],3710,4092,84,[3,3,3,5],[1]⟩,
    ⟨[518,1048,2144,3968],3925,4094,518,[3,3,3,5],[2,1]⟩,
    ⟨[14,1104,2144,3968],3705,4094,14,[3,3,3,5],[1]⟩,
    ⟨[44,1104,2144,3968],3706,4092,44,[3,3,3,5],[]⟩,
    ⟨[56,1104,2144,3968],3708,4088,56,[3,3,3,5],[1]⟩,
    ⟨[76,1104,2144,3968],3706,4092,76,[3,3,3,5],[1]⟩,
    ⟨[524,1104,2144,3968],3962,4092,524,[3,3,3,5],[1]⟩,
    ⟨[552,1104,2144,3968],3964,4088,552,[3,3,3,5],[2]⟩,
    ⟨[560,1104,2144,3968],3960,4080,560,[3,3,3,5],[2,1]⟩,
    ⟨[584,1104,2144,3968],3964,4088,584,[3,3,3,5],[2,1]⟩,
    ⟨[7,2072,2144,3968],3156,4095,7,[3,3,3,5],[1]⟩,
    ⟨[70,2072,2144,3968],3189,4094,70,[3,3,3,5],[]⟩,
    ⟨[84,2072,2144,3968],3198,4092,84,[3,3,3,5],[1]⟩,
    ⟨[1030,2072,2144,3968],3669,4094,1030,[3,3,3,5],[1]⟩,
    ⟨[1092,2072,2144,3968],3702,4092,1092,[3,3,3,5],[]⟩,
    ⟨[1104,2072,2144,3968],3708,4088,1104,[3,3,3,5],[1]⟩,
    ⟨[2054,2072,2144,3968],3157,4094,2054,[3,3,3,5],[2,1]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem roots_eq_0 : advance (some 3) [5,3,3,3] start = roots_0 := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked_0 : ∀ q ∈ advance (some 3) [5,3,3,3] start, Solves [3,3,3,3] q := by
  rw [roots_eq_0]
  intro q hq
  simp only [roots_0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_0_0
  · exact check_0_1
  · exact check_0_2
  · exact check_0_3
  · exact check_0_4
  · exact check_0_5
  · exact check_0_6
  · exact check_0_7
  · exact check_0_8
  · exact check_0_9
  · exact check_0_10
  · exact check_0_11
  · exact check_0_12
  · exact check_0_13
  · exact check_0_14
  · exact check_0_15
  · exact check_0_16
  · exact check_0_17
  · exact check_0_18
  · exact check_0_19
  · exact check_0_20
  · exact check_0_21
  · exact check_0_22
  · exact check_0_23
  · exact check_0_24
  · exact check_0_25
  · exact check_0_26
  · exact check_0_27

private abbrev Matrix := Points → Finset (Fin 8)

private def col (R : Matrix) (i : Fin 8) : Block := univ.filter (fun v => i ∈ R v)

private def blocks (R : Matrix) : Finset Block :=
  (univ.image (col R)) ∪
    ((univ : Finset Points).powersetCard 2).filter fun p =>
      ∀ v ∈ p, ∀ w ∈ p, v ≠ w → Disjoint (R v) (R w)

private theorem column_linear {R : Matrix}
    (h : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1) :
    ∀ i j, i ≠ j → (col R i ∩ col R j).card ≤ 1 := by
  intro i j hij
  by_contra! hh
  obtain ⟨v, w, hv, hw, hvw⟩ := one_lt_card_iff.mp hh
  have hv' := mem_inter.mp hv
  have hw' := mem_inter.mp hw
  have hsub : ({i,j} : Finset (Fin 8)) ⊆ R v ∩ R w := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨(mem_filter.mp hv'.1).2, (mem_filter.mp hw'.1).2⟩
    · obtain rfl := mem_singleton.mp hz
      exact mem_inter.mpr ⟨(mem_filter.mp hv'.2).2, (mem_filter.mp hw'.2).2⟩
  have hp := card_le_card hsub
  rw [card_pair hij] at hp
  have := h v w hvw
  omega

private theorem block_masks {R : Matrix} (p : Equiv.Perm Points × Equiv.Perm (Fin 8))
    (A : blocks R) :
    encode (A.val.map p.1.toEmbedding) ∈ fullMasks (words (rename (col R) p)) := by
  rcases mem_union.mp A.property with hcol | hpair
  · obtain ⟨i, _, hi⟩ := mem_image.mp hcol
    apply List.mem_append_left
    simpa [rename, hi] using words_mem (rename (col R) p) (p.2.symm i)
  · have hcard := (mem_powersetCard.mp (mem_filter.mp hpair).1).2
    obtain ⟨v, w, hvw, hw⟩ := card_eq_two.mp hcard
    have hd := (mem_filter.mp hpair).2
    rw [hw] at hd
    have hpw : Disjoint (R v) (R w) :=
      hd v (mem_insert_self _ _) w (mem_insert_of_mem (mem_singleton_self _)) hvw
    rw [hw, Finset.map_insert, Finset.map_singleton]
    apply List.mem_append_right
    apply cliques_complete
    · exact card_pair (p.1.injective.ne hvw)
    · intro i _; exact i.isLt
    · intro i _
      have hi := i.isLt
      generalize hv : i.val = j at *
      interval_cases j <;> decide
    · intro i hi j hj hij
      apply (freeRow_bit j.isLt).mpr
      intro b hb hbi
      apply Bool.eq_false_iff.mpr
      intro hbj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      have hki := (testBit_encode _ _).mp hbi
      have hkj := (testBit_encode _ _).mp hbj
      have hmem {z : Points} (hz : p.1 z ∈ rename (col R) p k) : p.2 k ∈ R z := by
        change p.1 z ∈ (col R (p.2 k)).map p.1.toEmbedding at hz
        have hz' : z ∈ col R (p.2 k) := by simpa only [Finset.mem_map_equiv,
          Equiv.symm_apply_apply] using hz
        exact (mem_filter.mp hz').2
      have hbad : p.2 k ∈ R v ∧ p.2 k ∈ R w := by
        simp only [mem_insert, mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact (hij rfl).elim
        · exact ⟨hmem hki, hmem hkj⟩
        · exact ⟨hmem hkj, hmem hki⟩
        · exact (hij rfl).elim
      exact Finset.disjoint_left.mp hpw hbad.1 hbad.2

private theorem solve (R : Matrix)
    (hcovered : ∀ v, (R v).Nonempty)
    (hsize : ∀ i, 3 ≤ (col R i).card ∧ (col R i).card ≤ 5)
    (hlinear : ∀ v w, v ≠ w → (R v ∩ R w).card ≤ 1)
    (hno : ¬ ∃ c : Fin 8 → Fin 5, ∀ i j, i ≠ j →
      (col R i ∩ col R j).Nonempty → c i ≠ c j)
    (hprofile : ∀ p : Equiv.Perm (Fin 8), Antitone ((fun i => (col R i).card) ∘ p) →
      List.ofFn ((fun i => (col R i).card) ∘ p) = [5,3,3,3,3,3,3,3]) :
    ∃ c : blocks R → Fin 12, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨p, hs, ho, hr, hmax⟩ := normalizeColumns (col R)
  let B := rename (col R) p
  have hsize' (i : Fin 8) : 3 ≤ (B i).card ∧ (B i).card ≤ 5 := by
    simpa [B, rename] using hsize (p.2 i)
  have hlinear' (i j : Fin 8) (hij : i ≠ j) : (B i ∩ B j).card ≤ 1 := by
    dsimp only [B, rename]
    rw [← Finset.map_inter, card_map]
    exact column_linear hlinear _ _ (p.2.injective.ne hij)
  have hno' : ¬ ∃ c : Fin 8 → Fin 5, ∀ i j, i ≠ j →
      (B i ∩ B j).Nonempty → c i ≠ c j := by
    rintro ⟨c, hc⟩
    apply hno
    refine ⟨c ∘ p.2.symm, fun i j hij hmeet => hc _ _ (p.2.symm.injective.ne hij) ?_⟩
    dsimp only [B, rename]
    rw [← Finset.map_inter, Finset.map_nonempty, p.2.apply_symm_apply, p.2.apply_symm_apply]
    exact hmeet
  have hw := words_valid hsize' hlinear' ho hr hmax hno'
  have hc : ∀ j < 12, ∃ b ∈ words B, b.testBit j = true := by
    intro j hj
    let v : Points := ⟨j,hj⟩
    obtain ⟨i, hi⟩ := hcovered (p.1.symm v)
    refine ⟨encode (B (p.2.symm i)), words_mem B _, (testBit_encode _ v).mpr ?_⟩
    simp [B, rename, col, hi, Finset.mem_map_equiv]
  have hprofile : (words B).map countBits = [5,3,3,3,3,3,3,3] := by
    rw [words, List.map_ofFn]
    change List.ofFn (fun i => countBits (encode (B i))) = _
    simp only [countBits_encode]
    have hsorted : Antitone ((fun i => (col R i).card) ∘ p.2) := by
      intro a b hab
      rcases lt_or_eq_of_le hab with hlt | rfl
      · simpa [B, rename] using hs a b hlt
      · rfl
    simpa [B, rename, Function.comp_def] using hprofile p.2 hsorted
  have hprod := pass_replay_profile hw hc hprofile checked_0
  obtain ⟨q, hq⟩ := hprod
  obtain ⟨c, hc⟩ := paint_to_colors (by decide : 0 < 12) hq
  refine ⟨fun A => c (encode (A.val.map p.1.toEmbedding)), fun A D hne hmeet => ?_⟩
  refine hc _ _ (block_masks p A) (block_masks p D) ?_ ?_
  · intro he
    exact hne (Subtype.ext (Finset.map_injective _ (encode_injective he)))
  · apply (inter_nonzero_iff _ _).mpr
    rw [← Finset.map_inter, Finset.map_nonempty]
    exact hmeet

end E19PentadMatrix

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro R h hs
  obtain ⟨hc, hz, hl, _, hn⟩ := h
  exact E19PentadMatrix.solve R hc hz hl hn hs
