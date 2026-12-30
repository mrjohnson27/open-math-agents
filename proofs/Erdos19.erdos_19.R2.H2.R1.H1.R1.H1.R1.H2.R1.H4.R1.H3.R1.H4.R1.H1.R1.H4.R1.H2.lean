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
private theorem check_1_0 : Solves [3,3,3,3] ⟨[37,70,120,3968],2167,4095,37,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_1 : Solves [3,3,3,3] ⟨[69,2054,120,3968],3175,4095,69,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_2 : Solves [3,3,3,3] ⟨[1029,2054,120,3968],3655,4095,1029,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x144354300])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_3 : Solves [3,3,3,3] ⟨[7,2116,120,3968],3174,4095,7,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_4 : Solves [3,3,3,3] ⟨[35,2116,120,3968],3190,4095,35,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x14])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_5 : Solves [3,3,3,3] ⟨[38,2116,120,3968],3191,4094,38,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10050])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_6 : Solves [3,3,3,3] ⟨[67,2116,120,3968],3174,4095,67,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_7 : Solves [3,3,3,3] ⟨[1027,2116,120,3968],3686,4095,1027,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1444400])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_8 : Solves [3,3,3,3] ⟨[1030,2116,120,3968],3687,4094,1030,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x14444454554ff6ff00005f55f5f000f0f0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_9 : Solves [3,3,3,3] ⟨[1058,2116,120,3968],3703,4094,1058,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1333443343f5f3f53fff6f6fffff03ffff0f55f5ff5ffff03000060030305f03f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_10 : Solves [3,3,3,3] ⟨[1060,2116,120,3968],3702,4092,1060,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1f0f000ff05533555653366500300ffff6ff6f0f03f0f00ff5f50000003000500,0x1f7f7ffffff0fffff0ffff5f5ffffff6f6fffff0ffffff0ffff6f6ff6fffff0ff,0x10ffff0fffff,0xa7220d658ca773198639b68bae85579bc310,0x10fffff0ffffff7fff,0x5af971d3e79161fd6aeeb86875098e9bc310,0x10ff,0x9462dcebbc59e731736f2f7c298d2ac7c310,0x100f0f034000fff6f600003400005fffffffffffff,0x78483e59423cf8129ddede6967c44b04c110,0x1034,0x400ab105d7f86e297f492b8673f458de8110,0x10ffff0ffffff6fffff0fff0ffff0f0663344666,0xa7221161f4e83b5b04f17cb7c4cab6a0cd10,0x10f,0x4f28df2a72d540253873bf0c16d5da90cd10,
    0x1034500034500ffffff,0x4e1a27d235d4c9ba8b6deb711f0f08758110,0x133434453456345])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_11 : Solves [3,3,3,3] ⟨[1090,2116,120,3968],3687,4094,1090,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1fffffffffffffff0ffff0ff0fff05535f6ffff03f03055ff5ff0f03f0305f030,0x1f0fff00ff0fffff6ffff0ffff0fff6ff6ffff0ff0f06f0ff03ffffffffffff05,0x1ffffffffffffff034fffffff043ff04300fff5fffffffffffffff0ffffff0fff,0x1333434ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_12 : Solves [3,3,3,3] ⟨[2051,2116,120,3968],3174,4095,2051,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fff7fffff0fffff0f6ffff6ffffffff0ff0f6fffff6f0fff0555556566500000,0x10ffff0f7fff,0x88a04ec0e461448d436a1b829189991bc310,0x10ffffffff0ffffffffff0f055ff55ffffffffff0ffff6fffffff7fffffff,0x4f526576468019623febc615a0ed8a94c310,0x10ffffffff0fff,0x4f4e3c84e6f41b91f10e43f22a9f7a94c310,0x10ffffffffffffffff0f5fffffffff0ffff,0x6a4d6b2ca837014b31d0ff959094ada3c310,0x10f000f6fff6ffffff7ff0f0000ffffff,0x40168ac23dcef61df46e962e63bd5f151410,0x100fffffff7ff,0x783b1a319f4e30949cb96f9e7ffc4eac1410,0x1fffffffff06fffffffffffff0ffff06666ffff0006fff6f0f0f00f5fffffffff,0x10fffff0fffff7ffff0ffff0f,0x4f5a2bb637cfeeab9e9f5db20b8cd6d4cd10,
    0x10f,0x86532c689ffb38bbc4a735bd228b77c0cd10,0x10fffffffffffff05fffff05f050ff6fffffffffffff0fff0fff6ffffffffffff,0x10ff07777000555fffffffffff,0x4145166bb99bb94d73398927d83fa23a8110,0x107fffff,0x439ca3a24f181183c9eff523d83fa23a8110,0x10f0ff,0x6dccb9712d641d3d989a13db993b8e1c8110,0x10f0ff7fffff,0x414ad35c1a6f57913aa3621c2c7f37da1110,0x100ff7fffff,0x414ad13a3d28cf98ab9ac13afea31dd2c110,0x10,0x852733db6f177254a447b2d90c201dd2c110,0x10,
    0x414ad13a3cff66a84c1da76d3f774bcac110,0x10,0x4145188819cbccd46c4997eddd9a0d62c110,0x10,0x43a30c47bf15c20e608829b15f144e458110,0x10,0x6a4d60bbb79a919037edea36517b53f58110,0x10,0x87920cd79df9293a90e3566ddd9a0d62c110,0x10,0x43a2e4e2a5061a9e5b79fb815f144e458110,0x10ffffffffff0fffffffffffff0fffffffffff0ffff0,0x50698603b6171dfe6d56c8cfe738231ccd10,0x10ff,0x4142da4c90af41d32f59123cb33d1608cd10,0x10fffffffff0fffffffffffff0ff0f0ff,
    0x439eeadeb278f6528e82137bb38704789910,0x1ffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_13 : Solves [3,3,3,3] ⟨[2082,2116,120,3968],3191,4094,2082,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x10fff055335356f6f6fffff030f03f030555f5ff5f00f0f03000060030305f030,0x100f00f03ff0,0x6a467393c856684d7408e0f8e98a70c1c310,0x10,0x5fb92bed1c1a34f169e1ba0545eea7adc310,0x10ffffffffffffffffff0f3ffffffffffff05f3ffffff6f3ffffffffffff0ff,0x42837150cc9a6204faee34c1330c50f7c310,0x1000f0f0f0f00ff03ff,0x5d7e0c36ec903204a2d5437ce171d6dd1410,0x17ffff0ffff0fff0ff6f6fff6ffff7fff7ffffff0ffffff0ff6fff6ff6fffff0f,0x10fffff0ff7fffff,0x6a60724f4181adcb9195831c4057510c1410,0x16fffffffff0ffffffffff0ff0f0ff0ff0ff033fff5f5ffffff6fffffff7fffff,0x1ffffffffffff0ffffffffffff0ffff05fffffffffffffffff0ffff0fff0ffff6,0x10ffffffffff0,0x97f8ffa5912cbb1436b6560d234db04c1410,
    0x10fff,0x96ebf20fbad7a580f4cd57cdc75413f01410,0x1fffffff0fffffffff0fff0ff0ff0fffffffffffffffffffffff0ffff0ff0ff0f,0x1fff7ffff0f0f0f00ffffff6ff0f0ffff6f6fff0f0f0f00006f06f000ffffffff,0x1ffffffffffffff0fffffffffffffffffffff0fffff00fff0666666ffffffff0f,0x10ffff0fffffff7f7fffff0ff0f0f0f,0x5d7a4c8195652c3933484a2edcfff1d4cd10,0x10ffff0fffffff7ff,0x5d8081c130e7cc965b5c74c2372f1ec0cd10,0x10ffff0fff0fffffffffffffffffffffffff0ffff0fff0fffffffffffffffff0f,0x10fffff0fff0fffffffffffffffff0ffff0fff0fffffffffff0ffffffffffffff,0x10fffffffff0fffffffffffff0ff0f0fffffffffffff0fffffffffffffff,0x97f6ea674a647a006be19a13b38704789910,0x1fffffffffffffffff0ffff0fff0ffffffffffffffffffffff0fffff00fff0fff,0x1007f07f000fffffffffffffff0ffffffffff0ff0fff0f0ffffff,0x799d3c3c95f7499be44988a6d7d2fb8ec110,
    0x10,0x799d3b6356aac112aae1457b452f5f958110,0x10f0,0x5eaca89c5d271d740494ddebcb1127838110,0x10f0fffff7f,0x5ea26aaa0261e3bba67b15f24755f4251110,0x100fffff7f,0x5ea8aae880c678650734f75389f6d6aec110,0x10,0x5ea8aaa015d3fb1cfdf562cc6769b4458110,0x10,0x96e63bb7629c8b1e53ef6ab74f238baec110,0x10,0x96e63c00595f1b9005aeb35858741e458110,0x10fff077777,0x5d80b36cbed5a614395122dfa2b5bbb38110,
    0x10,0x347c9084fcf12547ef4c71d04a1592738110,0x10ff,0x6cba2202c750909bbdaac466b027f6738110,0x10fffffff,0x6cb9c916e48125831af0b62eb027f6738110,0x10fff0ffffffffff0fff0fff0ffffffffff0fff0fff0ff,0x6cba21e1f56176f84a1cbaca8bfdd6738110,0x10ff,0x6cb80ccb2306490c31b47b84b8ea26738110,0x10ffff,0x509d15aa0723fbed2705af24b8ea26738110,0x10fff0ff,0x5d80b2ff0695a73f5dc7d5d49e366d4d1110,0x10ff,0x6cb80d1380cad9e447ccb56a73102d4d1110,
    0x10ffff,0x96e63a2226c2c7380abac28a73102d4d1110,0x10fff0ff,0x5d7dd492ef6da504a4487edfa2b5bbb38110,0x10,0x428d24d2b56c4d8586019dd04a1592738110,0x10ff,0x6cb7338029fd7aef8f7c762eb027f6738110,0x10040403404300fffffff,0x6b192b3b5d79c2832f3f17262cceac294110,0x10,0x77415f4d1720fbe6ad156251bd6269a98110,0x10f03ff043,0x6f13f0c9103a1af02590699fa7f5f6ad6510,0x10f04ff0346f3ffffffff,0x609f0108df44fe06fac26203cdc68c289910,
    0x1040,0x58866fc1fb6fc65211da1ec0dd69e9689910,0x10ff0ff00fff043343ffffffffffff,0x7d2356e80625ad28b3eb148a1c6f14bc6510,0x10fff0ffffffffffffffffffffffffff0ff,0x6b4883a0a478d289696806fff478bdd86510,0x10,0x6b49dd5ecb54ee5633eb71f247d8e7186510,0x10ff,0x771916305734ddb43e6d3b6558f717186510,0x1ffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_14 : Solves [3,3,3,3] ⟨[11,76,2160,3968],3182,4095,11,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_15 : Solves [3,3,3,3] ⟨[35,76,2160,3968],3194,4095,35,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x14])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_16 : Solves [3,3,3,3] ⟨[42,76,2160,3968],3199,4094,42,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x134000030])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_17 : Solves [3,3,3,3] ⟨[67,76,2160,3968],3178,4095,67,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1003050300,0x97e5d5374d78a22371ec17c35b824235808c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_18 : Solves [3,3,3,3] ⟨[11,1036,2160,3968],3662,4095,11,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_19 : Solves [3,3,3,3] ⟨[67,1036,2160,3968],3690,4095,67,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x14])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_20 : Solves [3,3,3,3] ⟨[74,1036,2160,3968],3695,4094,74,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100f00464004ff000ff00f55f00,0x865285144c84a34042443cdfbb95fd98069c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_21 : Solves [3,3,3,3] ⟨[515,1036,2160,3968],3914,4095,515,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1434f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_22 : Solves [3,3,3,3] ⟨[522,1036,2160,3968],3919,4094,522,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1443445534ff043ff043005435543ff043054ff54ffff03ff0fff00fff0fff030,0x13])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_23 : Solves [3,3,3,3] ⟨[1027,1036,2160,3968],3658,4095,1027,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x10f0305ff03f0,0x7bac06e090251e54ef9db10eb9d875f3721c,0x10f030553356665f05f0503ffff63ff0f0ff03ff00,0x866963b2613e70c7026f5f0891c88cc0f11c,0x1003,0x853d744b8bd93f6b39c97aabab0b4bc4011c,0x10,0x888f48371dd48e429e25555d50e05a71c11c,0x107777,0x97fcac47aa723cbefd1453c69310cc94811c,0x10fff0533,0x4f28eaf0f871cbc952bd834a5636233d111c,0x10,0x43a0aaf828256735b4d15f74e3d78cd9111c,0x10fffffff,0x6a660f1c3e44b4e82661d9f15a36233d111c,
    0x10fff0fff6fff6ffff0fff0ffffff0fffffff6fff0ffff0fff03fff,0x4f283c8950afe49e50c43d1256362394141c,0x10,0x43a0aaddd461c730aae94674e3d78d30141c,0x1ffffffffff0ffffffffff0fffff0ffffffffffffffffffffffffffff0fffffff,0x1f0fffffff0fffffffffffffffffffffff0ffff6fffffffff0fffffffffffff0f,0x10ffffffffffff0ffffffffffff0ffff05f5ffffffff,0x6a660f0fbc71c9af256e0e5441b75894141c,0x10fffffffffffff0ffffff,0x95a8eca42db6cf52ef998e148877ca54141c,0x1ffffffffffffff0ffffffffffffffffffffffffff0ffffffffffffffffff0fff,0x10fffffffffffff,0x60efb629096c1334238dda72e7ed38dc141c,0x10fffffffffffffff0f5ffffffffff06fffffffffffffffffff0ff,0x95a9c7bfae679d0049662533eba494dc141c,0x1fffffffffffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_24 : Solves [3,3,3,3] ⟨[7,1096,2160,3968],3692,4095,7,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_25 : Solves [3,3,3,3] ⟨[14,1096,2160,3968],3693,4094,14,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_26 : Solves [3,3,3,3] ⟨[38,1096,2160,3968],3709,4094,38,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x144f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_27 : Solves [3,3,3,3] ⟨[44,1096,2160,3968],3710,4092,44,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000400f0000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_28 : Solves [3,3,3,3] ⟨[70,1096,2160,3968],3693,4094,70,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100f00500f00005f055f0f00,0x5fa936c5b9902e24fd0f3ca3c49ccae08c2c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_29 : Solves [3,3,3,3] ⟨[518,1096,2160,3968],3949,4094,518,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1444444455455ff5fffff0ffffff0ff0ff0f6ff0ff0ff00fff05f0fffff00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_30 : Solves [3,3,3,3] ⟨[524,1096,2160,3968],3950,4092,524,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffff0ffffffff0555ff5ffff0ffff0fff00ff0ff0f0fff0ffff0fffff0ff000,0x15455ff054ff05400fffff0fffff04fff0fff04fffff0fff0fff0400555555f55,0x10fff0fff6fff6ffff0fff0ffffff0fffffff6fff0ffff0fff04444445455,0x4f28edebfcf8a2841a8c8512563623940dec,0x10,0x43a1580623914a2a1c055474e3d78d300dec,0x1ffffffffff0ffffffffff0fffff0ffffffffffffffffffffffffffff0fffffff,0x1f0fffffff0fffffffffffffffffffffff0ffff6fffffffff0fffffffffffff0f,0x1ffffffffffff0fffffffffffff0ffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_31 : Solves [3,3,3,3] ⟨[548,1096,2160,3968],3966,4092,548,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1fffff0f0ffff0ffff0f0ff0ff0ff0fff0ff0fff0fff0f0f033fff00ff03f0003,0x1ffff055555555ff5ffffffffff0fffffffff0ffffffffffffff03553353fffff,0x1fffffffffffff0f553353ffffffffffff03ffffffffff0ffffffffffffffffff,0x13333443343fff545333434ffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_32 : Solves [3,3,3,3] ⟨[552,1096,2160,3968],3964,4088,552,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1f0f00000553355555fffffff0ffffff03ff00f000fffff0ff00f000300000000,0x1f055335555fffff0fffff05333ff000500fffffffff0ffff0fffffff0fff033f,0x1f0fffffffff0ffff0fffffff0fff033ff0f00000ffffffff0ffffffffff0ffff,0x1fffff0ffffffff0ffffffff055335ffffffffffffff0fffffffff0ffffffffff,0x1400ff040034000ffffffffffffffffff0ffffffffffff0fffffffff0ffffffff,0x133434534fff0fffff0ff03344000fff03])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_33 : Solves [3,3,3,3] ⟨[580,1096,2160,3968],3950,4092,580,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1ff0ffffff0300ff0fff0fff0300ff0ff030030ffff05ff0f00f0000355300003,0x1fff0fffff0fffff0fffff0ffffff0ffffff0fffff0ffff0fffff000035535553,0x1ffff03ff0030fffffffff0fffffffff0fffffffffffff05555555fffffff0fff,0x1f03fff0fff0fff033ff000030fffffffff0fffffff05535fffffff03ff0ff0ff,0x10ffffffffffff0fffffffffff033ffffffffff0ffffffffff0fffffff0ffffff,0x153ff5fffffffffffffff053ffffffffffffff0ffffffffffffff0fffffffffff,0x1f0fffffffffffffffff0fffffffffffffffff0ffffffffffffffffffffff0355,0x1fffffff0fffffffffffffffff0ffffffffffffffff0fffffffffffffffffffff,0x10ffffffffffff0ff5ffffffffff,0xa75443a146ebb78ad47df3fe8b9af3fc1b6c,0x1ff0ff0fffffff0ffff0fff0fff0ff0f00000353fffffffffffffffffff05ffff,0x1ffffff0ffffffffffffff0fffffffff0ffffffffffff0ffffffffff0fffff0ff,0x10ffffffffff0ffffffffff0ffffffffffffffff055fff0ffff0ff0550000ffff,0x1fffff0fffffffffffffffff0ffffff0ffffffffff05ffffffff0ffffffffffff,0x1ff0fffffffffffffffff0ffffffffffffffff0ffffffffffff0fffffffffffff,0x1fff0f0ffffffffffffff0fffffffffffff0ffffffffffff0ffffffffffffffff,
    0x1ffff0ffffffffff0fffffffffffff0fffffffffffffffffff0ffffffffffffff,0x1ff0ff0ff03300304ffff0640f0400033400430ffffffffffffffffff00ffffff,0x10ffff0ffffff0ffffff033ffff00304ffff0ffffff04ffff0fffff04000334ff,0x1fff04fff0ff0ff040040034634fffffffff043fffffff043fff04fff03340043,0x10fffffffffff04fffffffffff0fffffffff0fffffffff04fffffff0fffffff04,0x1030453340543,0x6f15b2303f56c4047f20a01ab2140cb5156c,0x10,0x97e5ee66975f2d1bc4502510a9b05f3d556c,0x10533,0x5d6bd6068bc6b891c6d6cdaf17ec8c28956c,0x10,0xa7534755005a067bf8f76def0f4c6226d56c,0x13333434443534543])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_0 : Solves [3,3,3] ⟨[13,1030,1096,2160,3968],3695,4095,13,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_1 : Solves [3,3,3] ⟨[37,1030,1096,2160,3968],3711,4095,37,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_2 : Solves [3,3,3] ⟨[41,1030,1096,2160,3968],3709,4095,41,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x15f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_3 : Solves [3,3,3] ⟨[44,1030,1096,2160,3968],3711,4094,44,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff00ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_4 : Solves [3,3,3] ⟨[69,1030,1096,2160,3968],3695,4095,69,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0f00f6ff0f0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_5 : Solves [3,3,3] ⟨[517,1030,1096,2160,3968],3951,4095,517,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x155555f555ffffffffffffff0ffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_6 : Solves [3,3,3] ⟨[521,1030,1096,2160,3968],3949,4095,521,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1555ff5ffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_7 : Solves [3,3,3] ⟨[524,1030,1096,2160,3968],3951,4094,524,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffff06fff6ff6fffffff06ffffff6ffffff0fff00fff0ffff0fff0ffff0fff00,0x1ffffffffff0ffff0555555556566656ffff0fff05ff05ff0ff0506ff6fff6fff,0x10ffffffffffff0ff,0x86538bc30300f97bd44df30b7eeb389092ec,0x10fffffffffffff0ffffff,0x9464b07ab4f419d628a65455f3e510a892ec,0x1fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_8 : Solves [3,3,3] ⟨[545,1030,1096,2160,3968],3965,4095,545,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fff0f6fffffffffffffff0fffffffffff0fffffffffffffffffffffff0ffffff,0x1fffff0ffffffffffffffffffffffffffff0fffffffffff055555fff6ffffffff,0x10fffffffffffffffff,0x5d6b8b9a125d29c3ed6868173927d5fc0dec,0x155fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_9 : Solves [3,3,3] ⟨[548,1030,1096,2160,3968],3967,4094,548,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ff6ffffffff6ffffffffffff0f6ffffff6ff6ffffffffffff0fffffffffffff,0x1ffffffff0fffffffffff0fff6ffffff6ffffffffff0fffffffff0fffffffffff,0x1fffffffff0ffffff66fffffffffffffffffff05fff6ffffffffffffffffff0ff,0x105555f5f5f5fff6ffffffffffffff0fffffffffffffffffff0ffffffffffffff,0x10ffffffffffffffffffff0ffffffffffffffffffffffffff0ffffffff,0x97e5be972024dac3b735926e940d5a5c0dec,0x1fffffffffffff0ffffffffffffffffffffffffff0ffffffffffff0ffffffffff,0x10fffffffffffffff0ffffff0fffffffffffffffffffffff0fffff0ffffffffff,0x10fffffffffffffffffffffff0fffffffffffffffffffffffff,0x95c0ad26ca56a2b19f782f4e51e13f880dec,0x15ffffff0fffffffffffffffffffffffff0ff5ffffffffffffffff0fffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_10 : Solves [3,3,3] ⟨[552,1030,1096,2160,3968],3965,4094,552,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffff0ffff6ff6fffff0ffffff6ffffffffffffff0ffffff0fffff0ff00f00,0x1ffffffffffffffff0fffff6ffffffff0f66ffff6fffffffffff0fffffff0ffff,0x1ff6ffff0ffffffffff05666655ffffffff0fff0ffff0fff0ff0500fffffffff6,0x1fffff0ffffffffffffff0fffffffff0ffffffffffffffffff0fffffffffff0ff,0x1ffffff0ffffffffffffff055fffffffffffffffffffff0ffffffffffffffffff,0x10fffffffffffff0ffffffffffff0ffffffff0ffffffffffffffffff,0x6106f4ad4d98fc4c2a09ff5e82e8afa092ec,0x1ffffffffffffffffff0ffffffffffffffffffffffff0ffffffffffffffff0fff,0x1ffff0ffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_11 : Solves [3,3,3] ⟨[577,1030,1096,2160,3968],3949,4095,577,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f66ffffffff0ffffffff06fffffff066fffffffffffff0ffffff0ff0fffff00,0x10ffffffffff0ffffff66ffffffffffffffffffffff0fff6ffffffff0ffffffff,0x1fffffffffffff0fffffffffffffffff0ffffffffffff0fffffff05fff6ffffff,0x10fffffffffffff0fffff7,0x946501ebc120f84e35e0389a4a68f366faec,0x10f,0x6a66c0cea87ad5da2144454f4d5d16debaec,0x10,0x6a4fd3bd240831521ebf754f4d4046043aec,0x1fffffffffff0ffffffffffffffffffffffffffff0fffffffffffffffffff0fff,0x10ffffffffffffffffffffff0ffffffff7fffffffffff,0x947e00d1ab9f991c09c59ca93e7d8bf892ec,0x10ffffff,0x95c0e0fe9f6b50e3a1e1db1447f6bf8492ec,0x1fff0fffffffffffffffffff0fffff0ff00f0006fffffffffffffffffffff0fff,0x1ffffffffffffffffffff0ffffffffffff0fffffffffffffffffffff0ffffffff,
    0x1fff0fffffffffffffffffffffffffff0fffffffffffffff0ffffffffffff0fff,0x10ffffffffffffffffff,0x77fb3c6a6e12a15d06d6eccc34b5695c2aec,0x1ffffffffffffffffffff0ffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34_12 : Solves [3,3,3] ⟨[580,1030,1096,2160,3968],3951,4094,580,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffff066ffff6ffffffff0ffff00ffffff0ffffff0ffff0fffff0fffff000,0x1f0ffff0fff0ffff0fff000f666fff6fffffffff066ffff6ffffffff066f6ff6f,0x1ffffff0ffffffffffffff0ffffffffffff0666666fffff0ffff0fffff0fff0ff,0x1fffffffffff0fffffffffffffff0fffffffffffffffffffffff0f66fffffffff,0x1ffff0fffffffffff0ffffffffffff0ffffffffffffffffffffffff0ff66fffff,0x1ffffff0fffffffff0fffffffffffff0ffffff66ffffffffffffffff0ffffffff,0x1fff0ffffff0ffffff0ffff0fffff0fffff0000fffff66ffffffffffff0ffffff,0x1ffff0ffffffffffffffff0ffffffffffffff0ffffff0ffffff0ffff0fffff0ff,0x10fffffffffffff06ffffffffffffff0ffffffffffff,0x5e7e4c00ccac0f88a1e9a0ddcdfc47ee9aec,0x10fffffffffffff0,0x96bc8b74186377f779a6f6da614a4489baec,0x10ffffffffffffffffffffff0,0x96bc6ddd0d7aa1695835f8f35e2bbd010aec,0x10ffffffffffffffffffffff0fff,0x95a9f3d359e48ee2707a7fe80501cba50aec,
    0x10fffffffffffffffffffff0fff,0x77e23d74ac0c10a9ccd90a5290addbee9aec,0x1ff05ffffffffffffff0ffffff05ffff0fffff05ffffff05ffff0fffff05050ff,0x1050ffffffffffffff0ffffffffffffff,0x95c0d5dd09dd560ab2b7c4458bc22089faec,0x105,0x9494171cfc552c90a7d27bf4434451c1faec,0x10,0x6f1659097ab09e6b20f667edf7ec2ed5faec,0x105,0x7845dcaf1d666845c5f8fcad19ce39dbfaec,0x105,0x96bc8b738bf24dea0df8f93c71b00266faec,0x105,0x95aa203c9fccfe0c25da3728dd3722397aec,0x10,
    0x6c2abf4eb6f6e88b4837097fad0fd6c43aec,0x1fffff7fffffffffffff0ffffffffffffffff0ffffffffffffff0fffff0555555,0x10fffffffffffff0,0x8653b8215cb9bcb4fe4d95d7fedd28f892ec,0x10,0x86536308c51045ff608333d44708b49092ec,0x10f,0x7959611b0b2c9b9e57e82e6d0a36c83892ec,0x10f7ffffffffffff0ffffffffffffffffff0ffffffff0fff,0x5d834f802cf6d1db0dc0b4def35c9070c6ec,0x10ffffffffffff0fff,0x610758c19a4103bd465db5130de41d30c6ec,0x10f,0x5d6c10fd757eaa62513214f90e02d070c6ec,0x100ffff0fff0fff0ffff000fff,0x86538ba9bbfc7fe48408fcfe71bf7c23eaec,
    0x1007fffff7ffffff07fffff7ffffff07fffff7ffffff0fff,0x79587b8953935903e15ea86f9360ecf1faec,0x10,0x947d2a08bbe9aacfde1be76f47324171faec,0x10,0x6efeee27f755144541e375d032e81c15faec,0x10,0x793f8419bdc1212b2c5e51c810e6ecf1faec,0x10,0x79402e588053896301476f22bfc4a2757aec,0x10,0x67f73bf9db3f176fd3c2f2bcb1e6bdf57aec,0x10,0x333d8b0ec2e9ab12daec172e6de7ef5ebaec,0x10777777,0x96bc3da9d0242f8bb94412a1e9c4a2757aec,
    0x10ffffffffff0,0x659f298138c8d61a9482d0b21b45c2190aec,0x107ffffffff,0x95a915b59652066ba24a1efea345c2190aec,0x1ffff0fffff7ffffffff0fffffffffff0fff0ff7ffffffff0ffffffffffff0fff,0x10ffffffff0fffff7ffffffff0fffffff,0x6a4fd3bd23ecefe094d12dc58d55db5c2aec,0x107ffff,0x6a4f8243c239ce2abc5e838a8d55db5c2aec,0x100fff,0x96bd1bd2f6af5e552028b4c498312159faec,0x10,0x96a363c6eab2aa3e719f766d3c1c0601faec,0x10,0x94642b1d6d128b4abf9ec688df53b0d1faec,0x10,
    0x7cf5a51190668c6ebf60c451e6ee4b75faec,0x100,0x795882ff715860497364a9e9a63241d57aec,0x10,0x96bcf31713025f5926109adb4f5d17057aec,0x10,0x96bce7fb22062ef6719771578f5e486ebaec,0x100,0x96bc9a3e8049c3083d5628b6fe96f8f97aec,0x10000,0x5e7f61ad094dfd4d27433905cef04626faec,0x10,0x78463948e5463681549e302a625d17057aec,0x10,0x96bc9690a75b33d37ebc326a625e486ebaec,0x100,
    0x96bc09da35cd6cae8329a9d85196f8f97aec,0x1fffffffffffffffffffffffff0fffffffffffffffffffffff0fffffffffff000,0x10ffffff7fffffffffffffffffffff0fffffffffffffffffffffffffffff0f,0x95c0e0fe9f6b50d77546b73cd279ab8492ec,0x10fffffffffffffffffffff0f,0xa75338da01df732351d06548bd5d046c92ec,0x10ff,0x5d6b8445eeddc817c12b9c7079c4ab6c92ec,0x10ffffffffff0fffff,0x96bc3630b18a81552569aafea345c26c92ec,0x10ffffffff,0x7cf639291a7ce057ec3f59d85196ff2c92ec,0x1fffffffffffffffff0fffffffffffffffffffffffffff0fffffffffffffff066,0x1ffffffffffffffffffff0fffffff7ffffffffffffffffffffff0ffffffffffff,0x10ff,0x946487c685eb4ed5ae3afda02ecc8d5492ec,
    0x1ffff0fffff0fffff0ff0ff00f0f00006fffffffffffffffffffff0ff0ffff0ff,0x1ffffffffffffffffffff0ffffffffffffffffffff0fffffffffffffffffff0ff,0x1fffffffffffffffff0f7ffffffffffffffffffff0ffffffffffffffffffffff0,0x1ffffffff0ffffffffffffffffffffffff0ffffffffffffffffffffffff0fffff,0x1ffffffffffffffffffffff0ffffffffffffffffffffffffff0ffffffffffffff,0x1ffffff7fffffffffffffffffffff0ffffffffffffffffffffffffffff0ffffff,0x10fffffff0fffffffffffff0f,0x947dd3254ea9f6f6b7104ca3927cdd5c2aec,0x1ffffffffffffff0ffffffffffffffffffff0fffffffffffffffffff0fffff0ff,0x1fffffff])
  decide +kernel

private def children_check_1_34 : List Node :=
  [⟨[13,1030,1096,2160,3968],3695,4095,13,[3,3,3,4,5],[]⟩,
    ⟨[37,1030,1096,2160,3968],3711,4095,37,[3,3,3,4,5],[]⟩,
    ⟨[41,1030,1096,2160,3968],3709,4095,41,[3,3,3,4,5],[]⟩,
    ⟨[44,1030,1096,2160,3968],3711,4094,44,[3,3,3,4,5],[]⟩,
    ⟨[69,1030,1096,2160,3968],3695,4095,69,[3,3,3,4,5],[]⟩,
    ⟨[517,1030,1096,2160,3968],3951,4095,517,[3,3,3,4,5],[]⟩,
    ⟨[521,1030,1096,2160,3968],3949,4095,521,[3,3,3,4,5],[]⟩,
    ⟨[524,1030,1096,2160,3968],3951,4094,524,[3,3,3,4,5],[]⟩,
    ⟨[545,1030,1096,2160,3968],3965,4095,545,[3,3,3,4,5],[]⟩,
    ⟨[548,1030,1096,2160,3968],3967,4094,548,[3,3,3,4,5],[]⟩,
    ⟨[552,1030,1096,2160,3968],3965,4094,552,[3,3,3,4,5],[]⟩,
    ⟨[577,1030,1096,2160,3968],3949,4095,577,[3,3,3,4,5],[]⟩,
    ⟨[580,1030,1096,2160,3968],3951,4094,580,[3,3,3,4,5],[]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_1_34 : children ⟨[1030,1096,2160,3968],3693,4094,1030,[3,3,4,5],[]⟩ 3 true = children_check_1_34 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_34 : Solves [3,3,3,3] ⟨[1030,1096,2160,3968],3693,4094,1030,[3,3,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1030,1096,2160,3968],3693,4094,1030,[3,3,4,5],[]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_1_34]
  intro q hq
  simp only [children_check_1_34, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_1_34_0
  · exact check_1_34_1
  · exact check_1_34_2
  · exact check_1_34_3
  · exact check_1_34_4
  · exact check_1_34_5
  · exact check_1_34_6
  · exact check_1_34_7
  · exact check_1_34_8
  · exact check_1_34_9
  · exact check_1_34_10
  · exact check_1_34_11
  · exact check_1_34_12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_0 : Solves [3,3,3] ⟨[11,1060,1096,2160,3968],3710,4095,11,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_1 : Solves [3,3,3] ⟨[14,1060,1096,2160,3968],3711,4094,14,[3,3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_2 : Solves [3,3,3] ⟨[19,1060,1096,2160,3968],3710,4095,19,[3,3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_3 : Solves [3,3,3] ⟨[26,1060,1096,2160,3968],3711,4094,26,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_4 : Solves [3,3,3] ⟨[28,1060,1096,2160,3968],3710,4092,28,[3,3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1003])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_5 : Solves [3,3,3] ⟨[67,1060,1096,2160,3968],3710,4095,67,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0fff00ff0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_6 : Solves [3,3,3] ⟨[70,1060,1096,2160,3968],3711,4094,70,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000f000f0fff00ff0f0000ff00f0f000,0x5e7e7494f268d70066100c5968779fe9956c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_7 : Solves [3,3,3] ⟨[515,1060,1096,2160,3968],3966,4095,515,[3,3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x10fff0f0ffff030ff030,0x5e7f52deb9a492d67375aa6834c100d6666c,0x15533535553])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_8 : Solves [3,3,3] ⟨[522,1060,1096,2160,3968],3967,4094,522,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ff0ff0fff0ffffff0ff0ffff0fffff0ff0ff0f00f000,0x6a663b901792ad7fba92b9e8ce27f586666c,0x1ffffffff06ff6ffffffffffffffffff06ff6ffffffffffffffffff0fff0ffff0,0x1ffffffffffff055555555555f6ff6ff6fff6ffffffffffff06ff6fffffffffff,0x10fffffffffffffffffffffffffff0fffffffffffffffffffffffffff0ffffff,0x5eca7fb6288a7c2ce99588ba658e48d7fe6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_9 : Solves [3,3,3] ⟨[524,1060,1096,2160,3968],3966,4092,524,[3,3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x1fffffffff0fffffffffffff036f3ffffffffff0fff0fffffff0fff033ff03003,0x10fffffffffffffff0f3ffffffffff05533535f66f6ff6fff,0x95aa27c4f16e530f74e5d533eba494d7fe6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_10 : Solves [3,3,3] ⟨[530,1060,1096,2160,3968],3967,4094,530,[3,3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x10f0ff0fff0fffffff0333ff0ff030003,0x6a66c0ea159ec307bcc9bf3a487a2875b76c,0x1ff6fffffffffffffffffff0336ff3fffffffffffffffffff00fff0fff0ffff0f,0x1fffffffff0f6ff3ffffffffffffffffffff0f6ff6ffffffffffffffffffff0f6,0x1fffffffffffffff0fffffffffffffffffff0355533353fff6ff3ff63ffffffff,0x10ffffffffffffffffffffffffff0fffffffffffff,0x5ec9f30bd06f57cd56fc39ed7a628d50836c,0x10ffffffffffffffffffffffffffff0ff3ffffffffffffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_11 : Solves [3,3,3] ⟨[536,1060,1096,2160,3968],3966,4092,536,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffffffffffff06f6ffffffffff0fff0ffffff0fff0fffff0ff0ff0f0000,0x1fffffffffff0ffffffffff0f6ff6fffff6fffffffff0fffffffffffff06ff6ff,0x1ff0ffffffffffff0fff6ff66f6fffffffffffff0fffffffffffffffff0f6f6ff,0x10ffffffffffffff0fffffffffffffff0ffffffffff05555ff6f6ffffffffffff,0x60efbd95e768cc1496ab19434e24a5c0d46c,0x1fffffffffffffff0fffffffffffffffffffffffffff0fffffffffffffffffff0,0x10fffffffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_12 : Solves [3,3,3] ⟨[578,1060,1096,2160,3968],3967,4094,578,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f0ffffff0ff0ffffff0ff0ff0fffff0fffffff0fff0fff0fff0ff0ff0ff00000,0x10ffff0ff,0x3228aa29cba282d5583ec6315db4f99e086c,0x1ffffffffffff0666fffffffffffffffffffff0666fffffffffffffffffffff0f,0x1666ffffff6ffffffffffffff0f666fffffffffffffffffffff0666ffffffffff,0x1f666ffffffffffffffffffffff0f666fffffffffffffff0fffffffffffffff0f,0x1fffffffffffff0ffffffffffffffffff0fff6666ff6ffffffffffffffffff0ff,0x16666ffffffffffffffffffffff0fff666ffffffffffffffffffffff0fff666ff,0x1fffffffffff0ffffffffffffffffffffffff0fffffffffffffffffffffff0fff,0x1fffffffffffffff0ffff666fffffffffffffffff0ffffffffffffff0ffffffff,0x1ff0ffffffff0ffffffff0fffffff0fff0fff0fff0ff0ff0ff000000fffffffff,0x1f0ffffffffffff0ffffffffff0ffffffffff0ffffffffff0fffffffff0ffffff,0x1ffffffff0fffffffffffffffff0ffffffffffff0ffffffffffff0fffffffffff,0x1ffffffff0fffffffffffffffffffff0fffffffffffffffffffff066fffffffff,0x1f0fffffffffffffffffffffff0fffffffffffffffffffffff0ffffffffffffff,0x1fff0fffffff05fffffff0fff0fff05ff05ff005000ffffffffffffffffffffff,
    0x1ffffff0fffffffffffff05fffffffffff0ffffffffff05ffffffffff05ffffff,0x1555556fffffffffffffffff0fffffffffffffffff05fffffffffffff0fffffff,0x1ffffffffff0ffffffffffffffffffffffffff0fffffffffffffffffffff05555,0x10ffffffffffffffffffffff0ffffffff7ffffffffffff,0x9494ede333e31cee9adf0173b92348f0d46c,0x10ffffffff,0x789162738b7faa33292fb055b83348f0d46c,0x1fffffffffffffffffffffffffff0fffffffffffffffffffff0fffffffffffff0,0x10f7fffffffffffffffffffff0ffffffffffffffffffffffffffff0f,0x44e858715f2d7ba46ee99c0b31a70810d46c,0x10fffffffffffffffffffff0ffffff,0xa7541e6b2f3aa60fceba4bfc2ced9c10d46c,0x10fffffff,0x6cd9e41f8cf65ae50fdd5f1b3bfd9c10d46c,0x1ffffffffffffffffff0ffffffffffffffffffffffffffff0fffffffffffffff0,0x1ffffffffffffffffffffff0fffffff7ffffffffffffffffffffff0ffffffffff,
    0x10,0x5d6c9632332e412746f983389eea9790d46c,0x1ffffffffff0fffffffffffffffffffffffff0fffffffffffffffff00fffff0ff,0x1fffffffffffffffff0fffffffffffffffffffffffffffff0ffffffffffffffff,0x10fff7ffffffffffffffffffffff0ffffffffff,0xa753ea852259a3fc539d215b20e4c158a06c,0x10ffffffffffffffffffffff0ffff,0xa7541e78e64bbd1f2056a172ffeb0158a06c,0x10fffffff,0xa5177590455652b3c8986054fefb0158a06c,0x1ffffffffffffff0ffffffffffffffffffffffffffff0ffffffffffffffffff0f,0x1fffffffffffffffffff0fffffff7ffffffffffffffffffffff0fffffffffffff,0x10fff,0x95a9a26f54a8a845654c164a9c080108a06c,0x1ffffffffffffff0fffffff0fffff0fffff0ffff0ff0ff0ff000000f0fff0ffff,0x1ffffffffffffff0fffffffffffffffffffff0ffffffffffffffffffff0ffffff,
    0x1ffffffff0fffffffffffffffffffffff0ffffffffffffffffffffff0ffffffff,0x1ffffffffffffffffffff0fffffffffffffffffffffffff0fffffffffffffffff,0x1ff0fffffffffffffffffffffffffff0fffffffffffffffffffffffffff0fffff,0x1ffffff0fffffff7ffffffffffffffffffffff0ffffff7fffffffffffffffffff,0x100fffffffffffffff,0x6eff4e6fa901c22fdb7eff95058be160386c,0x1fffffffffff0ffffffffffffffffffffff0ffffffffffffffffffff00fffffff,0x10fffffffffffffffffffff0ffffffff7ffffffffff,0x60d75dfa6dd9b8331d0e6766c628c158a06c,0x10ffffff7fffffffffffffffffffffff0ffffffff,0xa753eaa1af10b73b9da142a9961bd158a06c,0x10fffffffffffffffffffffff0f,0xa7541e6a96b263fead884b7182ff0158a06c,0x10fffffff,0xa73d653078625f6b1dbf084a92ff0158a06c,0x1ff0ff0ff0ff000000ffffffffffffffffffffff0ffffffffffffffffffffff0f,
    0x1fffffffffffffff0fffffffffffffffffffff0ffffffff0fffffff0fff0fff0f,0x1ffffffffff0fffffffffffffffffffffff0ffffffffffffffffffffff0ffffff,0x10fffffffffffffffffffffffff0fffffffff0fffffffffffff0fffffffff7fff,0x1ffffffffffff0fffffffffffffffffffffffff0fffffffffffffffffffffffff,0x1fffffffffffffffffff0ffffffff7fffffffffffffffffffff0fffffffffffff,0x10ff,0x60f068034af18ccb7ffd8cea67acb625186c,0x1fffffffffffffffffffffff0fffffff7fffffffffffffffffffffff0ffffffff,0x10,0x6cd989fcce41730ae3d3ae77e1c82160386c,0x10ffffffffffffffffff0fffffffffffffffffffff0ffffffff,0x52f7c43de5f41ceafb148c578ab30105186c,0x1ffffffffffffffffffffff0fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_0 : Solves [3,3] ⟨[7,580,1060,1096,2160,3968],3966,4095,7,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_1 : Solves [3,3] ⟨[11,580,1060,1096,2160,3968],3966,4095,11,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_2 : Solves [3,3] ⟨[14,580,1060,1096,2160,3968],3967,4094,14,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_3 : Solves [3,3] ⟨[19,580,1060,1096,2160,3968],3966,4095,19,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_4 : Solves [3,3] ⟨[22,580,1060,1096,2160,3968],3967,4094,22,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_5 : Solves [3,3] ⟨[26,580,1060,1096,2160,3968],3967,4094,26,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_6 : Solves [3,3] ⟨[28,580,1060,1096,2160,3968],3966,4092,28,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_7 : Solves [3,3] ⟨[35,580,1060,1096,2160,3968],3966,4095,35,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ff0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_8 : Solves [3,3] ⟨[42,580,1060,1096,2160,3968],3967,4094,42,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0ff0f00f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_9 : Solves [3,3] ⟨[67,580,1060,1096,2160,3968],3966,4095,67,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffff00ff0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_10 : Solves [3,3] ⟨[259,580,1060,1096,2160,3968],4094,4095,259,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1666666666fffff00ff0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_11 : Solves [3,3] ⟨[262,580,1060,1096,2160,3968],4095,4094,262,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x166666666fffffffff0fffffff0fffffff0fffff0ffff0fffff0ff0ff00f0f000,0x16666])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_12 : Solves [3,3] ⟨[266,580,1060,1096,2160,3968],4095,4094,266,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffff0ffffffff0fffffff0ffffff0ffffff0fffff0fffff0ff0ff0f00f000,0x1ffffffffffffffffffff06666666666f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_13 : Solves [3,3] ⟨[268,580,1060,1096,2160,3968],4094,4092,268,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffffff0666666fffffffff0fffffffff0fff0fff0fffff0ff0ff0f0000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_14 : Solves [3,3] ⟨[274,580,1060,1096,2160,3968],4095,4094,274,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffff0ffffffff0fffffff0fffffff0fffff0ffff0fffff0ff0ff0ff00000,0x1fffffffffffff06666666ffffffffffff0fffffffff0fffffffff0ffffffff0f,0x1fffffffffffffffffffff0ffffffffffffffffffff0ffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_15 : Solves [3,3] ⟨[276,580,1060,1096,2160,3968],4094,4092,276,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffffff0ffffffff0ffffffff0fffffffff0fff0fff0ffff0ff0ff0f0000,0x1ffffffffffffffffffff0fffffffffff06666f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_16 : Solves [3,3] ⟨[280,580,1060,1096,2160,3968],4094,4092,280,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffffff0ffffffff0fffffffff0ffffffff0fff0fff0fffff0ff0ff0f0000,0x1fffffffffffffffffffff0fffffffffff0666fffffffff0ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_17 : Solves [3,3] ⟨[290,580,1060,1096,2160,3968],4095,4094,290,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0fffffffff0ffffffff0ffffffff0fffffff0fff0fff0fff0ff0ff0ff00000,0x1fffffffffff0ffffffffffff0ffffffffff0ffffffffff0fffffffff0fffffff,0x1fffffffffffffff0666fffffffffffffffff0ffffffffffff0ffffffffffff0f,0x1fffffffffff0ffffffffffffffffffffff0fffffffffffffffffffff0fffffff,0x1fffffffffffffffffffffff0fff0fffffffffffffffffff0ffffffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_18 : Solves [3,3] ⟨[296,580,1060,1096,2160,3968],4094,4092,296,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0ffffffff0ffffffffff0fffffffff0ffff0ffff0ffff0fff0fff0ff0f0000,0x1f0ffffffffffff06f0fffffffffffffff0fffffffff0fffffffff0ffffffffff,0x1ffffffffffffffff0fffffffffffffffffffffff0fffffffffffffffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_19 : Solves [3,3] ⟨[322,580,1060,1096,2160,3968],4095,4094,322,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffff0fffffffff0fffffff0fffffff0fffffff0fff0fff0fff0ff0ff0ff00000,0x1ffffffffffff0fffffffffff0ffffffffff0ffffffffff0ffffffffff0ffffff,0x1ff0fffffffffffffffff0fffffffffffff0fffffffffffff0fffffffffffff0f,0x100fffffffffffffffff0fffffffffffffff,0x97e6c9375eee30e20a9eb9fcf25378118d6c,0x10,0x97e643e84e0d36b888e87970d74307f98d6c,0x106,0x947d7b8fba7ba37a8fd13b192ac85f598d6c,0x10,0x5fa8b267c387cbd84543f9adda5afc198d6c,0x106,0x947e00eaf38c795b1e335300ae2b21a98d6c,0x106,0xa73c532aec2f11c70eb1d321622c44f18d6c,0x10,
    0x78908449a76a3dacdc35714b3f55cedc8d6c,0x10,0x97e6c937def52f685cf614405fb358198d6c,0x106,0x6a50002d948fa5174bce1979a51874f18d6c,0x10ffffffffffffffffffffff066666666,0x94951a6e7b2059261054cba7b92348700d6c,0x10fffffffffffffffffffff0,0xa7541e72432ffb83bcef4e3c2ced9b900d6c,0x10ffffffffffffffffffffff0,0x5d6c963961198be21f203d809eea97100d6c,0x10ffffffffffffffffffffff0,0xa7544ae9634387564d1d5692ffeb01019d6c,0x10ffffffffffffffffffffff0f,0x79bd2919b8a3f5731615ac0a9c0800b19d6c,0x100fffffffffffffffffffff0f,
    0x6cd9b7c5391123c03413f9b5058be15cbd6c,0x10fffffffffffffffffffffff0f,0xa7541e6fa8158b70311c0d5582ff01019d6c,0x10fffffffffffffffffffffff0fff,0x6cd961562f24b63a9f11f897e1c8215cbd6c,0x1fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_20 : Solves [3,3] ⟨[515,580,1060,1096,2160,3968],3966,4095,515,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffff0ffffffffffffffffffff0ffffffffffffffffffff0fffff00ff0f00,0x1ffffffffff0ffffffffffff0ffffffffffff0fffffffffffffffffffffff0fff,0x10fffffffffffffffffffff0fffffffffffffff0fffffffffffffffff,0x8653b8215cb9bcaff85d4f03c0923b03956c,0x1ffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_21 : Solves [3,3] ⟨[522,580,1060,1096,2160,3968],3967,4094,522,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffffff0fffffffffffffffffff0ffffff0fffff0fffff0ff0ff0f00f000,0x1ffffffffff0fffffffffffffffffffff0fffffffffffffffffffff0fffffffff,0x1fff0ffffffffffffffffffffffff0ffffffffffffffffffffff0f7ffffffffff,0x1fffffffffffffffffff0ffffffffffffffffffffffff0fffffffffffffffffff,0x1fffffffffffffffffffffffffff0ffffffffffffffffffffffffffff0fffffff,0x10fffffff0fffffffffffff0fffffff7fffffffffffffffffffff0f,0x947e00d1af5bcef8b202ff03ba6da827956c,0x1fffff0ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_22 : Solves [3,3] ⟨[530,580,1060,1096,2160,3968],3967,4094,530,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffff0ffffffffffffffffffff0fffffff0fffff0ffff0fffff0ff0ff0ff00000,0x1f0fffffffffffffffffffff0ffffffffffffffffffffff0fffffffffffffffff,0x1fffffffffffffffffff0ffffffffffffffffffffff0fffffffffffffffffffff,0x1fffff0fffffffffffffffffffffffff0fff7fffffffffffffffffffff0ffffff,0x1ffffffffffff0ffffffffffffffffffffffffffff0ffffffffffffffffffffff,0x1fffffffffffffffff0fffffff7ffffffffffffffffffffff0fffffffffffffff,0x10ffff0,0x6effcc596dab302914b3a18db00800db616c,0x1ffffffffffffffffffff0fff0ffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_23 : Solves [3,3] ⟨[536,580,1060,1096,2160,3968],3966,4092,536,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffff0fffffffffffffffffffff0fffffffffff0fff0fffff0ff0ff0f0000,0x1ffffff0fffffffffffffffffffffffff0ffffffffffffffff0ffffffffffffff,0x1ffff0fffffffffffffffffff0fffffffffffffffffffffffffff0fffffffffff,0x10ffffffffffffffffff,0x5ea453aca0b6bd8ce14706a93b651fef2d6c,0x1fffffffffff0fffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_24 : Solves [3,3] ⟨[546,580,1060,1096,2160,3968],3967,4094,546,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffffffffffffffff0ffffffff0fffffff0fff0fff0fff0ff0ff0ff00000,0x1fffffffffffffffff0ffffffff7fffffffffffff0ffffffffffffffffffffff0,0x1ffffffffff0fffffffffff0fffffffffff0fffffffffffffffffffffff0fffff,0x1ffffffffffffffffffffff0fffffffffffffffffffffffff0fffffffffffffff,0x1fff0ffffffff7fffffffffffffffffffff0fffffffffffffffffffffffff0fff,0x10ffffffffffffffffff,0x79bd846923ef08bd37abebfd950da108f16c,0x1fffffffffffffffffffffff0fffffff7fffffffffffffffffffffff0ffffffff,0x10,0x6effcc596dab302914b4000633c860db616c,0x10ffffffffffffffffffff0fffffffffffffffffffff0ffffffff,0xa75399103a48bdd7725781aa0fe9ff9b616c,0x1ffffffffffffffffffffff0f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13_25 : Solves [3,3] ⟨[552,580,1060,1096,2160,3968],3966,4092,552,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100000,0x60efb63c323de66adc1ee58b6a854bed156c,0x100,0x95a9422c9939f4daaab2a994ecfb4d71156c,0x10,0x6955de8c14c599e949c0b931c1068acd156c,0x100,0x44d094a420ba347c7f4f0b37a5a9fb42156c,0x10,0x5d6b8bad6b4202ed1a4db7493bdeb465156c,0x10,0x4052c64ff01055d35197387af41f0626d56c,0x100,0x6a4f2971c4f7b12c958ee8f5ad7d56aa156c,0x10,0x402128cd15e5539939fd8c92b1967465156c,
    0x10,0x6a4efd01e833cc8294f370d351795e26d56c,0x100,0x947d4f24eab78c78e4446169d25a4fdd156c,0x10,0x947d4f24e92c3a87499a25291885bf2ed56c,0x10,0x60efb642c79570b1a30f3fb9b71dff75956c,0x10,0x417eb9579f7ac7b9ce63ad8eca16d53d556c,0x100,0x9465270203386067bf8a6d90a7609fdd156c,0x10,0x69232f021c95991be93a00b23100cf2ed56c,0x10,0x5e7ef63d4f7dca828f316f998b27ef75956c,
    0x10,0x5b459c009e94dfdccfd25189fa94453d556c,0x100,0x5e7f4f1d0cbd625d0c430cfa7e6e70a7e56c,0x10,0x5e7ef63d552a075124e59df5f46a34f3e56c,0x10,0x5e7e70edc4988381841d848bf8e6c3c9e56c,0x10,0x5d9e603f405e45e4794169df5a794befe56c,0x10077777777,0x96bc87c1cd8e500c9ac23d73b34195fbe56c,0x10,0x78912e87f677c53bfa6df87a124bdfd7e56c,0x10,0x5d6bdd25268e480daae32072bad84bbfe56c,
    0x10,0x7764913c94e56af8b2ac4e76acee228fe56c,0x10,0xa5174913d7a2223c90c67bd5533b096fe56c,0x1000,0x5e7f4b690e6c7af6e753ac5678ace1bfe56c,0x10,0x5e7f4f1d07dcfffd48768e91bf3be1bfe56c,0x10,0x96bd0d115cc0955743eaad34f4a69393656c,0x10,0x78912e87f6002275198ac035a57bb2c3656c,0x10077777777777,0x42602d98b817c09dde8f50faa6e7c8cce56c,0x10,0x5eca5346f23ddaf8d7dd0b4dc31e46efe56c,
    0x10,0x60efb63c304a655d3bdc94087739c5aae56c,0x10,0xa5174913d79ced6feeccca6794cbb06fe56c,0x100,0x42aad8e2e7f9d1aa0d758001ff4f8a8fe56c,0x100,0x5e7ef289570988655f753f46d1e156aae56c,0x10,0x5e7ef63d515eec05b80f3c82187056aae56c,0x10,0x95a96e9597575b976ea31222d01f6273656c,0x10,0x6a81ca2bc973764423ed06c57eb03f2ca56c,0x100,0x5eca4bdef18bbe11ecc08f2a7ea0a556256c,
    0x10777777777,0x5eca7fca894e60a20a98763a658e41f3656c,0x100,0x6a4f82419294b3946c9a6b46f1a561b4e56c,0x10,0x5d6c10ed12feb65339b1cb4db440626fe56c,0x10,0x60ef64c1b66a6fc1b9cd24412244e9efe56c,0x1000,0x6a4f824ebad3e38360be72a52f0d4befe56c,0x10,0x95a9a26af2a0904c72784977413e4befe56c,0x10,0x5d9e58d748ccd1d17d648858fcb03f2ca56c,0x107777700,0x95aa27ba86907efce80a3833eba48df3656c,
    0x100,0x96bc02723ada55775c3157635a540554756c,0x10,0x6eff1a985f43c9b029e47dd831e3e76c756c,0x10,0x65d1a18d1997cee444a6c3cfd0994dbc756c,0x100,0xa2beb1450ed8a1677c35a688998d9c7c756c,0x10,0x5ec97517a918f3932973b0adffffaa68756c,0x100,0x8fcd82ff9b2fb0a5a1f7b5c1f92d2a3c756c,0x10,0x60ef89ab65acf85243107a88b4662a3c756c,0x10,0x60ef89cc57101e0a94cd0100ebd504fe356c,
    0x10,0x57c1ef6d2e485216e0974462e86612be356c,0x100,0x5eca4bdef85f77ec83ed06c57062847a356c,0x1000,0x5ec9752b6a008b73f11dcd74a563db33b56c,0x10777777,0x95a9498dfba85910a9b2f8dc7c6612be356c,0x10,0x5ec9f2ff3fd1d2661f9e022d7a62847a356c,0x1000,0x95a9498bc9defbed867f6d2d95799454756c,0x10,0x44d1a69bde016bc1be864e1544770f6c756c,0x100,0x5d6bb81d4568811ed03c3042fb1eaa3c756c,
    0x100,0x95a9a26b80757b096d6744382d8fba3c756c,0x10,0x95a9498df8e81687b425522585e4ba3c756c,0x10,0x95a9a26b826fc486f8e8bbc3885394fe356c,0x107770000,0x789162738a5bba67fc967cd2d05394fe356c,0x1000,0x9352419f13dee693b5b804b56f1aee4e056c,0x10,0x6efef58ed89ed6ae6597d9252a308236056c,0x100,0x5d6b8bad6a3234f874a7dc5a575ec656056c,0x100,0x5d6be493b586a72cec8a6831ef7ac256056c,
    0x10,0x60efea05350a15f690f9fe0467b5c256056c,0x10,0x60efea05350a15f690f9fe046f249d17c56c,0x107700000,0x60efbdaabd247439b06253434e249d17c56c,0x1000,0x95a96e9c735f2f9b82a61b22d3aa7194756c,0x10,0x96bc840dd059c4ac4ceaf60adeeeabac756c,0x10,0x65d231f8a316c311fcc2fc54158b60fc756c,0x100,0x60efb63c31f33112bbff2cb31c4f323c756c,0x10,0x57c21baef44f6e26c92e16ceea31707c756c,
    0x100,0x789135eff0eb6a92b0723b79bfb26e68756c,0x1000,0x6eff9fe7f0b464f95c40f8c7b348223c756c,0x10,0x96bc84146702af469e97d30bc836fcfe356c,0x10,0x65d25e6f14f5f9d378e77b42e2c80abe356c,0x100,0x6cd9e426ba665fa629cb2dc9a7efb47a356c,0x1000,0x73e19654d1394c05937875f145b76a50f56c,0x10000,0x6cd953c1c85b35291ee7123ea5b19e96756c,0x1077,0x79bd557b38f0ccd89cb44779bcc80abe356c,
    0x10,0x6cd9e426b95acdd808197260fcefb47a356c,0x100,0xa517759772b52045733e6655be0afb33b56c,0x10000,0x30e5c9e051f721a93c4d99a392052e4e056c,0x10,0x96bc87c1cc4f484d4b5bc25b5be67236056c,0x10,0x6a81d193c2373acc2a9fdb3530e65516056c,0x100,0x60efb61b47b7002768a41067adbafbc6056c,0x10,0x79bc772471f87d8afc352f7221cbc206056c,0x100,0x349ba0cf166356659c5bae32d6a3d556056c,
    0x1000,0xa73d5dcf19d20836e071185c7e1f57c6056c,0x10,0x96bc87c863f1e1346f4907c333a23287c56c,0x10,0x6a822a8dcefdf9d29c7c7ac69b334047c56c,0x100,0x349c7f2c73a201b506fc65b606fd9367c56c,0x1000,0x6cd9e3ff33cf16fb235660fcc9faface856c,0x10000,0x5eca7fca8bd87b8be831d90daafeface856c,0x100,0x6cd95775c54a65deccd2d52134682136c56c,0x10,0x789162738b7faa33292fb055b8334047c56c,
    0x10,0x6cd9e426b95b74c96a1f435b3bfd9367c56c,0x100,0xa517759771bb6c9822da4494fefaface856c,0x1000,0xa73d650f92b355ed2b09844a92feface856c,0x100,0x5d6c6269d45382e514aa4d167e6e70a7e56c,0x10,0x5d6bb0ab012b122c4c085c91f46a34f3e56c,0x10,0x60ef5d519808712b572182e7f8e6c3c9e56c,0x10,0x5d9e603fa5935b60c0cb2dab5a794befe56c,0x10,0x6a4f7376a407f1b6572b5fed893333eb656c,
    0x10,0x6eff9fe39410d990bbb1922f4f7d48c2256c,0x10,0x6a50079c2489e4c937aa46ed88b03f2ca56c,0x10,0x95a93e744c2b7a1f25b7a09c83d506f3656c,0x10,0x6a81d19b64bf7f5121531ad2d05396f3656c,0x10,0x5d6c10f1ddab080de8129d434e24a102256c,0x10,0x95aa2050fbd9686648516f39c436fef3656c,0x10,0x6effcc537ee1d0f45d65a255bfa23672256c,0x100,0x95a915b0c04d494a64f2c6635a540554756c,
    0x10,0x95a9974e07ca6e4fa4911e1831e3e76c756c,0x10,0x95aa27b7dd349fd36dbff7dfd0994dbc756c,0x100,0x947d82f2719f752fdb0a1a88998d9c7c756c,0x10,0x5d6b8ba9b4d39048c4da97adffffaa68756c,0x100,0xa73d2d9f431a3fdfdcde6ab1f92d2a3c756c,0x10,0x5d6bacfa49225225809c6a88b4662a3c756c,0x10,0xa73d2d9f434cd691022c729c83d504fe356c,0x10,0x5d6c964824f50e6043b945dc7c6612be356c,
    0x100,0x60efbd9f44abb938bd5fe66d7a62847a356c,0x1000,0x60ef913002ac027d1bb917a94163db33b56c,0x1000,0x60f06f5f1beb0e0bb805e56f58f1fa50f56c,0x100,0x95a9a26964152fb379a510983dea8b33b56c,0x10])
  decide +kernel

private def children_check_1_35_13 : List Node :=
  [⟨[7,580,1060,1096,2160,3968],3966,4095,7,[3,3,3,3,4,5],[]⟩,
    ⟨[11,580,1060,1096,2160,3968],3966,4095,11,[3,3,3,3,4,5],[]⟩,
    ⟨[14,580,1060,1096,2160,3968],3967,4094,14,[3,3,3,3,4,5],[]⟩,
    ⟨[19,580,1060,1096,2160,3968],3966,4095,19,[3,3,3,3,4,5],[]⟩,
    ⟨[22,580,1060,1096,2160,3968],3967,4094,22,[3,3,3,3,4,5],[]⟩,
    ⟨[26,580,1060,1096,2160,3968],3967,4094,26,[3,3,3,3,4,5],[]⟩,
    ⟨[28,580,1060,1096,2160,3968],3966,4092,28,[3,3,3,3,4,5],[]⟩,
    ⟨[35,580,1060,1096,2160,3968],3966,4095,35,[3,3,3,3,4,5],[]⟩,
    ⟨[42,580,1060,1096,2160,3968],3967,4094,42,[3,3,3,3,4,5],[]⟩,
    ⟨[67,580,1060,1096,2160,3968],3966,4095,67,[3,3,3,3,4,5],[]⟩,
    ⟨[259,580,1060,1096,2160,3968],4094,4095,259,[3,3,3,3,4,5],[]⟩,
    ⟨[262,580,1060,1096,2160,3968],4095,4094,262,[3,3,3,3,4,5],[]⟩,
    ⟨[266,580,1060,1096,2160,3968],4095,4094,266,[3,3,3,3,4,5],[]⟩,
    ⟨[268,580,1060,1096,2160,3968],4094,4092,268,[3,3,3,3,4,5],[]⟩,
    ⟨[274,580,1060,1096,2160,3968],4095,4094,274,[3,3,3,3,4,5],[]⟩,
    ⟨[276,580,1060,1096,2160,3968],4094,4092,276,[3,3,3,3,4,5],[]⟩,
    ⟨[280,580,1060,1096,2160,3968],4094,4092,280,[3,3,3,3,4,5],[]⟩,
    ⟨[290,580,1060,1096,2160,3968],4095,4094,290,[3,3,3,3,4,5],[]⟩,
    ⟨[296,580,1060,1096,2160,3968],4094,4092,296,[3,3,3,3,4,5],[]⟩,
    ⟨[322,580,1060,1096,2160,3968],4095,4094,322,[3,3,3,3,4,5],[]⟩,
    ⟨[515,580,1060,1096,2160,3968],3966,4095,515,[3,3,3,3,4,5],[]⟩,
    ⟨[522,580,1060,1096,2160,3968],3967,4094,522,[3,3,3,3,4,5],[]⟩,
    ⟨[530,580,1060,1096,2160,3968],3967,4094,530,[3,3,3,3,4,5],[]⟩,
    ⟨[536,580,1060,1096,2160,3968],3966,4092,536,[3,3,3,3,4,5],[]⟩,
    ⟨[546,580,1060,1096,2160,3968],3967,4094,546,[3,3,3,3,4,5],[]⟩,
    ⟨[552,580,1060,1096,2160,3968],3966,4092,552,[3,3,3,3,4,5],[]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_1_35_13 : children ⟨[580,1060,1096,2160,3968],3966,4092,580,[3,3,3,4,5],[]⟩ 3 true = children_check_1_35_13 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_13 : Solves [3,3,3] ⟨[580,1060,1096,2160,3968],3966,4092,580,[3,3,3,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[580,1060,1096,2160,3968],3966,4092,580,[3,3,3,4,5],[]⟩ 3 true, Solves [3,3] q
  rw [eq_children_check_1_35_13]
  intro q hq
  simp only [children_check_1_35_13, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_1_35_13_0
  · exact check_1_35_13_1
  · exact check_1_35_13_2
  · exact check_1_35_13_3
  · exact check_1_35_13_4
  · exact check_1_35_13_5
  · exact check_1_35_13_6
  · exact check_1_35_13_7
  · exact check_1_35_13_8
  · exact check_1_35_13_9
  · exact check_1_35_13_10
  · exact check_1_35_13_11
  · exact check_1_35_13_12
  · exact check_1_35_13_13
  · exact check_1_35_13_14
  · exact check_1_35_13_15
  · exact check_1_35_13_16
  · exact check_1_35_13_17
  · exact check_1_35_13_18
  · exact check_1_35_13_19
  · exact check_1_35_13_20
  · exact check_1_35_13_21
  · exact check_1_35_13_22
  · exact check_1_35_13_23
  · exact check_1_35_13_24
  · exact check_1_35_13_25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_14 : Solves [3,3,3] ⟨[1027,1060,1096,2160,3968],3710,4095,1027,[3,3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x100f0fff0030ff030,0x946275566799b2a89263ea9cd2b05efc666c,0x10ff,0x7845efcd404bb3bf22ff706834c100d6666c,0x1fffff06f3ffffffffff0f66f6ff6fffffffffffffffffffffff0ffffffffff03,0x1ffff033f6f6ffffffffffffffffffffffff0fffff03fff6ff3ffffffffffffff,0x1fffffffffffffffffffffffff0ffffffffffffffffffffffffffff0fffffffff,0x10fffffffff0f6ffffff6f7fffffffffffffffffffff0f,0x5fa8dadf1160a37ed4d4f6ccf9f87a97ca6c,0x10ffffffff,0x5fbfcbf0c89711a7c83c2a83af3c9347ca6c,0x1fff00ff0f000ffffffffffffffffffffffff0ffffffffffffffffffffff0ffff,0x1fffffff0fffffffffff0ffffffffffffffffffff0ffffffffffffffffffff0ff,0x1fffffffffffffffffffff0ffffffffffff0ffffffffffff0ffffffffffffffff,0x10fffffffffffffffffffff0fffffffffffffff0ffffff,0x9462bd36018cc3e79d4dff03c0923b0e066c,
    0x1f0fffffffffff0fffffffffffffffffffff0fffffffffffffffffff0ffffffff,0x100fffffffffffffffffffffff,0x5d6c05944bd8e467ad904d167e6e7159666c,0x10,0x5d6bacb52f1d0bfab26e5c91f46a35a5666c,0x10,0x60ef595bc5fa6af9bd8782e7f8e6c47b666c,0x10,0x5d9e036a1d18bce359b12dab5a794ca1666c,0x10,0x6a047ac4dfb5006b86c95fed8933349ce66c,0x10,0x6eff4e236d13ebfe8fc6922f4f7d4973a66c,0x10,0x6a4fa7aa094d6600459746ed88b03fde266c,0x10,
    0x95a948f2437bda52c34fa09c83d507a4e66c,0x10,0x6a817fdb3dc291bef5681ad2d05397a4e66c,0x10,0x5d6c0632113bd2abd9709d434e24a1b3a66c,0x10,0x95a9a5d4f6955fb15e366f39c436ffa4e66c,0x10,0x6eff51d7799dc83f734aa255bfa23723a66c,0x10,0x5d6c3ab28cbb78061c76169c83d507a4e66c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35_15 : Solves [3,3,3] ⟨[1042,1060,1096,2160,3968],3711,4094,1042,[3,3,3,4,5],[3,2]⟩ := by
  apply replay_ok (w := [0x10f0fff0f0f000043334430043,0x94948ae6073cb7e0d81c0230a332529e596c,0x10f0,0x5e7f1e27093f5a383faef4286dbcc098196c,0x10f0444040,0x95757dd0b79fe0f1d11f9b7a4cfd4e16396c,0x10f,0x7845fd1c20ef143d3fcd4388dbe28f7b396c,0x10f0,0x5e7f218c066ff1d07748caa238b12958196c,0x100,0x7846023a3209a86301f64c0bf66e3fa9e96c,0x10,0x7846023a320577b48ea6341c0c7a7d9ba96c,0x10,0x7845ffb5096e3bdf9b2ccf39ac62ddee296c,
    0x10ff0fff0440003340,0x5d6c42fad214249e052b99c9ddc594c4e56c,0x10f4f0ffff04,0x96bcb06ecced661c10fe1a9c3cdff184e56c,0x1fffffffffff064666644464fffffffffffffffffff0fffffffffffffffffff04,0x1fffff033fffffffffffffffffff00fffff0fffff0ffff0333f030304ffffffff,0x1fffffffffffffff0666333636ffffffffffffffffffffff0ffffffffffffffff,0x10ffff0ffff0fffff044400400333434ffff,0x333e145b48ffa9fa80781fe44f10227b7d6c,0x10ff4ffff0,0x5e7f17eccab768e7b0d98d2b21c6b7337d6c,0x1ffffffffffffffffff0fffffffffffffffffffff0fffffffffffffffffffff04,0x1fffff0fffffffffffffffffffffffffff0444ffffffffffffffffffffff04fff,0x10fffffffffffffffffffff,0x95a9d1fb3712c377a14dc64d0ac40a019d6c,0x1fffffffff04fffffffffffffffffffff064fffffffffffffffffffffffffff0f,
    0x10fffffffffffffffffffffff044ffffffffffff,0x866a7151541a4ad601d839fe29a11dd69d6c,0x10ffffffffffffffffffff0f,0xa73d0faae0cab155cf46b0d89d0adedcbd6c,0x1ffffffffffffffffffff0fffffff00ffff0ffff0fffff0ff0ff0ff0000004fff,0x1ffffffffffffffffff0ffffffffffffffffffffff0fffffffffffffffffffff0,0x1ffffffffffffff0ffffffffffffffffffffff0ffffffffffffffffffffff0fff,0x10fffffffffffffffffffffffff0fffffffffffffffffffffffff0fffffffffff,0x1fffffff0f0ffffffffffffffffffffffffff0fffffffffffffffffffffffffff,0x10ffff7ffffffffffffffffffffff0ffffffffffffffffffff,0x5d9e3f269931ba763d4729c5503a9ff2f96c,0x10ffffffffffffffffffffff0ff,0x784609bbebe859a8ee4dfef9e07be132f96c,0x1fffffffffffff0ffffffffffffffffffff0ffffffffffffffffffff0ff0fffff,0x1fffffff0fffffffffffffffffffffff0fffffffffffffffffffffff0ffffffff,0x10fffffffffff,
    0x95a9ca37fce8658c9870988dbf0e5105696c,0x100fffffffffffffffffffffffff0fffff,0x95a9ca87dde76b7ef0a4e9a5bae2a719596c,0x10,0x96bcc2f50781786c7c1bffe62daea28d596c,0x10,0x6a81b0483b092f3129a9f574ca1c7bdd596c,0x100,0x79bd03f6640b116e559ca0f6929e1a5d596c,0x10,0x6a81a1784218d102dcdd2d381814aaed596c,0x100,0x95a9ca87dda055125b423f72c518a81d596c,0x10,0x96bcc2f59c559a11bc1d91a5360ba81d596c,0x10,
    0x96bcc2f5a11fd24709810870897a82df196c,0x10,0x6a81b0457d6291b7d9c70430820b909f196c,0x100,0x6cd992a302649ef23e448da66ca804ff196c,0x1000,0x6cd992a3026545a758e1c62fc8d34b25d96c,0x1000,0xa517241257aea35c625f0f40c1264b25d96c,0x100,0x5eca232792eafc6eb6c1cee1241ddc08996c,0x100,0x7395bb82db0db80e864138c6f5049e00d96c,0x10,0x5ead28d68285756e3f9e5da8acb1670ad96c])
  decide +kernel

private def children_check_1_35 : List Node :=
  [⟨[11,1060,1096,2160,3968],3710,4095,11,[3,3,3,4,5],[]⟩,
    ⟨[14,1060,1096,2160,3968],3711,4094,14,[3,3,3,4,5],[2]⟩,
    ⟨[19,1060,1096,2160,3968],3710,4095,19,[3,3,3,4,5],[2]⟩,
    ⟨[26,1060,1096,2160,3968],3711,4094,26,[3,3,3,4,5],[]⟩,
    ⟨[28,1060,1096,2160,3968],3710,4092,28,[3,3,3,4,5],[2]⟩,
    ⟨[67,1060,1096,2160,3968],3710,4095,67,[3,3,3,4,5],[]⟩,
    ⟨[70,1060,1096,2160,3968],3711,4094,70,[3,3,3,4,5],[]⟩,
    ⟨[515,1060,1096,2160,3968],3966,4095,515,[3,3,3,4,5],[2]⟩,
    ⟨[522,1060,1096,2160,3968],3967,4094,522,[3,3,3,4,5],[]⟩,
    ⟨[524,1060,1096,2160,3968],3966,4092,524,[3,3,3,4,5],[2]⟩,
    ⟨[530,1060,1096,2160,3968],3967,4094,530,[3,3,3,4,5],[2]⟩,
    ⟨[536,1060,1096,2160,3968],3966,4092,536,[3,3,3,4,5],[]⟩,
    ⟨[578,1060,1096,2160,3968],3967,4094,578,[3,3,3,4,5],[]⟩,
    ⟨[580,1060,1096,2160,3968],3966,4092,580,[3,3,3,4,5],[]⟩,
    ⟨[1027,1060,1096,2160,3968],3710,4095,1027,[3,3,3,4,5],[2]⟩,
    ⟨[1042,1060,1096,2160,3968],3711,4094,1042,[3,3,3,4,5],[3,2]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_1_35 : children ⟨[1060,1096,2160,3968],3710,4092,1060,[3,3,4,5],[2]⟩ 3 true = children_check_1_35 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_35 : Solves [3,3,3,3] ⟨[1060,1096,2160,3968],3710,4092,1060,[3,3,4,5],[2]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1060,1096,2160,3968],3710,4092,1060,[3,3,4,5],[2]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_1_35]
  intro q hq
  simp only [children_check_1_35, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_1_35_0
  · exact check_1_35_1
  · exact check_1_35_2
  · exact check_1_35_3
  · exact check_1_35_4
  · exact check_1_35_5
  · exact check_1_35_6
  · exact check_1_35_7
  · exact check_1_35_8
  · exact check_1_35_9
  · exact check_1_35_10
  · exact check_1_35_11
  · exact check_1_35_12
  · exact check_1_35_13
  · exact check_1_35_14
  · exact check_1_35_15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_36 : Solves [3,3,3,3] ⟨[11,2060,2160,3968],3150,4095,11,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_37 : Solves [3,3,3,3] ⟨[67,2060,2160,3968],3178,4095,67,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x14])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_38 : Solves [3,3,3,3] ⟨[74,2060,2160,3968],3183,4094,74,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000046400404000540054f055f00,0x6c45bd2529bb054ea94dc9966aab26ad742c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_39 : Solves [3,3,3,3] ⟨[1027,2060,2160,3968],3658,4095,1027,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0505ff0ff0f0,0x5d213516b732e37c409e2d3e22002f076bec,0x1444])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_40 : Solves [3,3,3,3] ⟨[1034,2060,2160,3968],3663,4094,1034,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f6fffff0ff04ff0054ff54ffff0555555ffff0f0f0fff0f00fff0f055f0fff00,0x14ffff64ff0f0ff04ff004444455546fffffff046fffffff0ff04ff000545554f,0x1006666ffffff0ffffff0f0f00,0x5d01d1844bb564432efb2083eca75599faec,0x10,0x78f0dc8924e748737729c067303d98dd7aec,0x10,0x79a1bf51b36a0ed9f9e12ad3f43427157aec,0x10,0x6cbe4dfc1af1b4f774f65fadc38c9d017aec,0x10,0x887895bb907bcea2c6a24cb4c9cd8146faec,0x10,0x6c58693b39f2f34556352535d5e7ff243aec,0x10fffffffffff0ffffffffffff0fffff04,0x6cbe51fdf42a4b7628060eedc38ca33492ec,
    0x10fff7fffffffff0ffffffffffff0ffffff04ffffffffffffff0fffffff,0x6c5a4b66b0c650aa18d0e975d5e803385eec,0x10fffffffff0fffffffffffffffffffffffff0ff,0x88f621bf316a50ccf497195f934c53005eec,0x10fff,0x97cd7419058f2297141cb521089a79805eec,0x10fffffffffffffffff0fffffffffffff,0x97f71cdc336a1848d45da0b3c40167ec5eec,0x10ffffffffffffffff0ffffffffffffff0f,0x9818630d660c181dca5e94ef695967ec5eec,0x10ff,0x97fb487562d7f6b2782084e9996c4b785eec,0x1fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_41 : Solves [3,3,3,3] ⟨[1090,2060,2160,3968],3691,4094,1090,[3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000f00f00f0f055f00f05500,0x5e4ac52f7ba0687fa20c3f525a89e19072ac,0x1fffffffffff0ffffffffffffff0ffffff05555f55fff0ff0ff0f0ffff06ff0f0,0x1ffffff0fffff6fffffff0fffff0ffffff6ff6ffffff0fffffff05555555f5fff,0x10fffffffffff0ffffffffffff0fffff0555555fffffffffffff06ff6fffff,0x6cbe07b6c8c4c80dc4084eedc38ca337c3ac,0x1fffff0fffff6f6fffff0ffffff04ff0ff000044f5544554fffffffff0fffffff,0x1fffffff0fffffffff6fffffffff0ffffffff0fffffffff0fffffffff6fffffff,0x10ffffff04ff0004444554455664455ffffffff0fffff0fff0fff04500ffffff6,0x1ffffffffffffff0fff6fffffff0fffffffff04f66fffffffffffff046fffffff,0x10ff6fffffffffffffff0fffff666fffffffffffff0fffffffffffff0ffff,0x981c68a8f2b0772c5f04087c54a6d2ac65ac,0x1ffffffffffff0fffff0ffffffffffffff0ff6ffff6ffffff0ffffff044445fff,0x1ffffffffffffffffffffffffffff0ffffffffffff0ffffffffffff06ff6fffff,0x1ffffffffffff06fffff6f6ffffff7fffffffffffffffff0ffffffffffffff0ff,0x10fffffffffff0ffff7fffff7ffffffffffffff0,
    0x6db43d2ed20e80a5b307825fb7ffa123c3ac,0x10ffffffffffffffffffffffff0fffff7ffffffff,0x97e27a3d307767f8c0623ac6067791a3c3ac,0x10fffffffffffff0fffffffffffffffffffff0f6ff,0x7bdc78efe3980883240c21addd6bd1a3c3ac,0x10ff,0x97e007d8a7e375a0b0582c6ec298d1a3c3ac,0x10ffff0f66fffffffffffffffffff0fffff0ffff,0x5d363d333d655b192cfb0a607cb1e31bc3ac,0x10fffffff,0x6c863cd49778653127f4e938d23e34afc3ac,0x10fffffffffffff0fffffffffff0fffffffffffffffffffffff0,0x7bf9ac82d1cefb6b6eb46ddd2eeef987c3ac,0x1fffff0fffffffffffffffffffff0fff6fffff7fffffffffffff0ffffffffffff,0x10fffffffffffff,0x97fd2627f78f3d9f33c386570f70126fc3ac,
    0x10f,0x97fcf604ba7c3699d9c41479cd0ed26fc3ac,0x10ffffffffffff0ffffff7fffffffffff0fffffffff0fff,0x6d4c2b13f8e4168e22e5c3bafded0123c3ac,0x10fff,0x7b5bb720d9c66e42ece97a377e5a8f23c3ac,0x10f7fffffffffffff0fffffffffff,0x88c2637f538eacd1304ee29efaafe123c3ac,0x10fffffffffffff0fff,0x88f430327262e3733fd86be1ab9191a3c3ac,0x10ffff,0x977c0d0669c153e1be195f910d8851a3c3ac,0x10ffffff0,0x6c58955cc9d8f6923d5f1b371eca471bc3ac,0x10ffff,0x798700008d79d3b22d1e7c791d5f4f7bc3ac,
    0x10ffffffffffffffffff0fffffffffffffffffffffff0ffffffffffffff0f,0x977c5d0895a13f256be3a2d2006651a3c3ac,0x10f,0x97fd26242076b2ebed1b0c7fd17e91a3c3ac,0x10f0ffff0f04ff04000fff,0x5d6827544a7ed561a0ba51b9e536223601ac,0x1ffffff0ff6f6fffffffff04fff6ff6ffffffffffffffff04f6f4fffffffff0ff,0x1fff0fffff0ff0ff000044fff6f64f4fffffffffffffffffffffff0ffffffffff,0x1ffffffffffff0ffffffffffffffffffff0fffffffffffffffffffff0ffffffff,0x1ffffffffff0fffffffffffffff0fffffffffffffffffffffff0ffffffffffff0,0x1fffffffffffff0fffffffffff0fffffffffffffffffff06fffffffffffffffff,0x100ffffffff,0x5d6409c34f9ca330771da01d0a6a295901ac,0x10,0x5d3852721669b88fe7faee003a2670c901ac,0x10,
    0x7986fcf835f6bbcee7e5a3e0324b809101ac,0x10,0x6c73a9d55d24ba4910a844c20e82c60501ac,0x10,0x5db9724b73523621f42930db4612d48ac1ac,0x10,0x79571f26477ed0f90ecf97e323ca3da2c1ac,0x10,0x5ec6251e2b9e24c57ff9acc9d526c212c1ac,0x10,0x795b45eed7a67a0cac2bef09cd0ad33581ac,0x10,0x5e492a82ab50f74ec234669adc7767e841ac,0x10,0x889219f665ef3a471e776837137a3d5841ac,0x10,
    0x88905d4f761bf8cb1c5c2299be013f7b01ac,0x10,0x88dd16b715919d42735db514c09c3d5841ac,0x10,0x6c4126089b19da2fb2b5640bae46238bc26c,0x17ffffffffffffffffff0ffffffffffffffffff0ffffffffffffffffffffffff0,0x1ff0ffffffffffffffffffffffffffff0ffffffffffffffffffffffffff0fffff,0x10fffffffffffffff,0x7bdef138f3252c9e9f346d4a6f60402c65ac,0x10fffff7fffffffffffffffffffff0ffffffffff,0x88dd162bd3a30918b3734b54c09c416c65ac,0x10fffffffffffffffffffff0ff,0x88a70bae565e97c526ecc75fe95a42ac65ac,0x10fffffffffffffff0fffffffffffffffffffff0ffff6f6fffff,0x97fcf604ba7c3699d0d49c9629eb62ac65ac,0x10ffff,
    0x97fd2627f78f3d9f3d18d66cb584d2ac65ac,0x10fffffffffffffffffff0ffffffffffffffffffffffff0f,0x97fcf604ba7c3699d0d4ab17239742ac65ac,0x10f,0x97fd2627f78f3d9f3d123b8e097a42ac65ac,0x145fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_0 : Solves [3,3,3] ⟨[7,1096,2060,2160,3968],3694,4095,7,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_1 : Solves [3,3,3] ⟨[11,1096,2060,2160,3968],3694,4095,11,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_2 : Solves [3,3,3] ⟨[35,1096,2060,2160,3968],3710,4095,35,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x155])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_3 : Solves [3,3,3] ⟨[38,1096,2060,2160,3968],3711,4094,38,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x155f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_4 : Solves [3,3,3] ⟨[42,1096,2060,2160,3968],3711,4094,42,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000f05000000,0x88796c77a0bdb3f01c9c3f525b1a0b30796c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_5 : Solves [3,3,3] ⟨[67,1096,2060,2160,3968],3694,4095,67,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0ff0fff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_6 : Solves [3,3,3] ⟨[70,1096,2060,2160,3968],3695,4094,70,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff000006ff06fff06ff00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_7 : Solves [3,3,3] ⟨[515,1096,2060,2160,3968],3950,4095,515,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x15555555fff0ff0ff0ff0fff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_8 : Solves [3,3,3] ⟨[518,1096,2060,2160,3968],3951,4094,518,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x15556ff66ffffffffff06ff6ffffffffff0fff0ff0fff0f0ff06ff0ffff0fff00,0x1555555])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_9 : Solves [3,3,3] ⟨[522,1096,2060,2160,3968],3951,4094,522,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f6fff6fffffff06ff6fff6fffffff0fff0fff0ff0fff0fffff0fff0fff0fff00,0x1fff0555555556656665ffff05ffff0ff05ff0ff05ff0006ff66ff6fffffff06f,0x10fff7fffffffff0ffffffffffff0fff,0x6cd857819380562037476975d5e80337ca6c,0x10fffffffff0fffffffffffffffffffffffff0ff,0x8913980462bf64cc2ac4195f934c52ffca6c,0x10fff,0x983325ff3b74e62a4eff7521089a797fca6c,0x10fffffffffffffffff0fffffffffffff,0x979e90015fda97073c5020b3c40167ebca6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_10 : Solves [3,3,3] ⟨[546,1096,2060,2160,3968],3967,4094,546,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffff0fff0ffff0fff0ff0fff0ffffff0ff0ffff0fffff0ff0ff0f0f0000,0x1fff06ff6ff6ffffffffffffffff06ff6ff6fffffffffffffff06ff6ff6ffffff,0x1fffffff0f6ff6ff6ffffffffffff0fffffffffffff0f6ff6ff6fff6fffffffff,0x1fffffffffffffffff055ff66f6ff5ffffffffffffffff0ff6ff6ff5fffffffff,0x1fff7fffffffffffffff0fffffffffffffff0555555f5ff6ff66fffffffffff0f,0x10ffffffffffffff0ffff,0x7bb2d72c5d0873d5e5e90e998b11762c836c,0x10fffffffffffffffffffffffff0ffffffffffff,0x9833527c55f94530d0e5245481c4a10c836c,0x10f,0x981c3c5e6882331c0b7ecc93935ae10c836c,0x10fffffffffff0fffffff7ff7ffffffffffffff0ffffffffffff0,0x7c0ecf57ae98ca09ef6b4d925b9fe11c836c,0x10ffffffffffff0ffffffff7fffff,0x6dbacf47c02933d71915375ba1e9011c836c,0x10fff,
    0x98296d87479b2d58cd1272a3cb118f1c836c,0x10ffffffffffffffffffffffff0fffffffffffff,0x982d981113f9717abae932dfdeebd19c836c,0x10f,0x982b82d2c4a6ca866c413d790b28519c836c,0x10ffffffffffffffffffffff05f5ffffffffffffff0,0x88f6672d764b130033d6c66d7c65696c1b6c,0x10fffffffffffffff0fff,0x982d9817c03229026e51182bf807582c1b6c,0x10f5ffffffffffffffffffffffff0ffffffffffff,0x979503f2bd9577291d50b21900941aac1b6c,0x155])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_11 : Solves [3,3,3] ⟨[548,1096,2060,2160,3968],3966,4092,548,[3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10fffffff0ffffffffffff046f4f64fffffff0fff0fff0ff0ff0fff0440f04004,0x1ff4ff64ffffffffffffffff0ffffffffffffffffffff06ff6ff66fffffffffff,0x14444554454ff6])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_12 : Solves [3,3,3] ⟨[552,1096,2060,2160,3968],3966,4092,552,[3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [0x144f00f0000664466666ffff04f000ffff0fff0f00f0000fff0f0004400000000,0x1ffff0fffff0fffff0444ff000000666444666666ffffff0fffff0fffff0ffff0,0x100fffffff0fffffff0fffffff0f,0x6c77d4ace5479118c2ff4f583dbdb40ef56c,0x10,0x88f6672b438e02cff946f100dff8b5edf56c,0x106,0x7c0aa4b5db0ad6ed94bc64c2383653e6f56c,0x10444,0x6c77d4ac63fa4d2b5c9d72f471217d4df56c,0x106,0x7c3023149f15d1f46635d9affcb65ff6f56c,0x10fffffffff066644466666,0x89139804f89e4c7e9c53b78f934c52cb956c,0x10fff,0x983326124afa83780f0b95ad089a794b956c,
    0x1fffffffff0fffffff0ffffff0ffffff0fffff0ffff0ffff0444f0f0000ffffff,0x10ffffffffffff066644466ffffffffff0ffffffffff0,0x7c100dcf478e91884d6616e683a5d6a8416c,0x10fffffffffff0ffffff,0x7c302342b44593fb98620236e8223318416c,0x10ff,0x7bc406731b245316a62f13a976102c98416c,0x16446fffffffffff0ffffffffff0ffffffff0fff0ffffff0ff044f00000ffffff,0x10ffffff06,0x7c0a5372c9ce613a2842b44eab9032780d6c,0x10ffffffffffff0ffff,0x97d0089b4bd0e714092a6d91f6cccb340d6c,0x10504455000ffffff0ff,0x7bb3287ae51b1c659079d55f92cb5175956c,0x100,0x7c14b286f8c961a95b0bd15f4c7cb53a156c,
    0x1055,0x7c102f171864753bd44c49e6561bc0cad56c,0x10,0x7bac3e9971e7e392417a909c7b60bffd956c,0x10450,0x7c30233125219ef75bf6d324ded31d04e56c,0x100,0x7bf4f24537267a08bc5afc9bd449a0ece56c,0x104455,0x7bf0f42573ef4c6d4d114e4245072090e56c,0x10,0x7bac11fb76bc7fd7f5c3cd0bd17cff4fe56c,0x100,0x7c30234407acc73cde7c8766827276cfe56c,0x10444555,0x7bb0b31e3862653ead358c849cb52566e56c,
    0x10,0x7c2a1731da12a84940ae6386cacbc9c7e56c,0x100,0x98332618e04f128a197411cfa79a74ba256c,0x14444554455664455])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_13 : Solves [3,3,3] ⟨[578,1096,2060,2160,3968],3951,4094,578,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0666ffffffffffff0fffff0fff0fff0ffff0f6ffff0fffff0fffff0ffff000,0x1fffff0fffffffff0f666fff6fffffffff0666fffffffffffff0666ffffffffff,0x1ffffffff0ffffffffffffffff06ffff666ff6ffffffffffffffffff0f666ffff,0x166ffffffffffffff0f6ffffffffffff0ffffffffffffffffff066fff6666f6ff,0x1fff0fffff0fffff0ffff0ff0ff0f0f000006ffffffffffffffffffffff0ffff6,0x1f0ffffffffff0ffffffffff0ffffffffff0ffffffff0fffffff0fffffff0ffff,0x100ffffffffffff0fffffffff,0x7c14ab2d6872c909338c3afdbe1f193cb76c,0x10,0x7c302342f0bd0d3b3a81d9d02f58b958b76c,0x10666,0x7bb0b2fd44393bb6984aca6fbefe0558b76c,0x10,0x7bb2d70c4091dcdd1df0772e52926698b76c,0x100,0x7c103a32b09d8adec8f5285ef345e698b76c,
    0x10fffffffffffff0666,0x7c2fd1a40732638b26ceabc997af8bd4c76c,0x10ffffffffffffff0660ffffffffffffff00fffffffffffff0,0x7c30232fb92af4970a3b2021f285d6ef376c,0x10ffffffffffffff0fffff,0x7c2a176042f50a95b42459352dd975af376c,0x10fffffffffffffff0fffff0fffffffffffffff0fffff,0x7bc406731ceae3f2144c120528f0d7d4c76c,0x1f05ffff0000fff0ff0ffffffffffffffff0ffffff0fffffffffffffff0ffffff,0x1fffffffffffffff0ffffffffffffff05ffffff05fffff05ffff0ffffff05ffff,0x10ffffffffffffff0ffffffffffff05555556ffffffffffffffff0f,0x7c2fd1c4e2d198c963919ddd2dd9762c836c,0x10fffffffffffff0fffff7fffffffffffff0ffffffffff,0x88d8934d27d76a3bda61733e73c4210c836c,0x10fffff,0x981c3c441ef7c39cd16e241f95bae10c836c,
    0x10ffffffffffff0ffffff7fffffffffff0fffffffff0,0x6e20b3a285cfa149e097c3bafded011c836c,0x10fff,0x7c23d77e4f1fd49e6760ba377e5a8f1c836c,0x10f7fffffffffffff0fffffffffff,0x88f6672d716b438bdb8e329efaafe11c836c,0x10fffffffffffff0fff,0x891397ef6ceb08baa3e9cbe1ab91919c836c,0x10ffff,0x9811fe76f9eaa5fde53caf910d88519c836c,0x1fffffffffffffffffff0fffff7ffffffffffffffffff0ffffffffffffffffff0,0x10fffffffffffffffff0ffffffffffffffffffffffffffff0fffffff,0x7c2a174d8f14a959dce51d4a6f60402c1b6c,0x10fffff7fffffffffffffffffffff0ffffffffff,0x88c893b991dddda69cfccb54c09c416c1b6c,0x10fffffffffffffffffffff0ff,
    0x885c4a8733c4a780b2ce275fe95a42ac1b6c,0x10fffff,0x7b7909ac36aaa9e405f03dde66c642ac1b6c,0x10f,0x979503f952e55673fbaeba9b25f742ac1b6c,0x1ffffffffffffffff0fff7fffffffffffffffffffff0ffffffffffffffffff066,0x1fffffff0fffffffffffffffff0fffffffffffffffffffffffffff0ffffff7fff,0x10ffff0fffffffffffffffff0fffffff7ffffffffffffffffffffff00ff,0x7c1066a35f8cd1f641bc356207ab87cc1b6c,0x1fffff0fffff0ffff0ff0ff0f0f000006fffffffffffffffffffff0f00f0fffff,0x1fffffffffffff0fffff7ffffffffffffff0fffff7ffffffffffffff0fffffff0,0x10ffffffffffff0ffffff7fff7ffffffffffff0fffff7ff,0x7c30234450e2353b7650162f5ea0dfa7376c,0x1fffff0fffffff7fffffffffffffff0fffffff7fffffffffffffff0ffffff7fff,0x100ffffffff7fffffffffff,0x7c30234450c608a30332377dd58f193cb76c,
    0x10,0x7c14b273d605605bfdf563d8cac8b958b76c,0x10,0x7c0ecf37c506f80c1f7a72d3b59b5f58b76c,0x10,0x982d97f01d499a7ebc85050c390ee098b76c,0x100,0x7bb32883a4103c7a546818c3f43e0558b76c,0x10,0x97d1f13bfd4c8c34ace285739e926698b76c,0x100,0x9833260668ef6bb561dbfc986f45e698b76c,0x10,0x7bb3289e861cfc49e96578bf2b85cf1a776c,0x10,0x984eebe8466f3366e4beca32d8d96dda776c,
    0x100,0x98296633bb069680917c7183305a86ca776c,0x100,0x9814c574a9e8ee41396f9c6a2ff0d1f5376c,0x107777700,0x7c3023444ec39a393cebceeb9085cf1a776c,0x10,0x7c2fd1b8d17ae106486680cacbd96dda776c,0x10fffffffffffffffff00,0x7bbbb1757f1cba7c862cfcc590af8bd4c76c,0x10ffffffff,0x7c2fd1b95dec36b17a2d31e36eaf8bd4c76c,0x1ffffff00fffffff0f0fffffffffffffffff00ffffff7f0fffffffffffffffff0,0x10ffffffffffff,0x7c2a174cef23b9228fd86eb8d2f2402fe76c,0x10ffff7fff,
    0x7c2fd1b960d93aed4cd6e33e70f2402fe76c,0x10fff0ffffffffffffffffff0ff,0x984ca903c8ed739a695a997c708c402fe76c,0x10ffffffffffffff0ff0fffff,0x984d03198c0a83c5c5f694cacbd975af376c,0x10fffffffffffffff0fffff,0x9814c58eb0a208bf50b3863f0a561802576c,0x1ff0ff0ffffffffffffffff0fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_14 : Solves [3,3,3] ⟨[580,1096,2060,2160,3968],3950,4092,580,[3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10fff0fffff0fff0fff0fff0004664664ffff040ffff040fff0ff000000464004,0x1ffff0fffff04ff0ff0440040fffffffffffff0666666ffffff0ffff0ffff0fff,0x1fffffffffff064fffffffff0fffffffff0fffffffff0ffffffff044ffffff0ff,0x1ff0ff0f00000464ffffffffffffffffffff0ffffffffffffffffffff046664ff,0x100fffffffff0ffffffffff0ffffffffff0ffffffff0fff0fff0fffff0,0x983373e5c4a2e98bb8c316705ece8b3d596c,0x10,0x97d1f162c436de69610aea4b96c44959596c,0x1066,0x97cbb3f8cb6763d35d83f3f7fd0f0559596c,0x100,0x7bad1cc7b878973e0bc63a433fca8559596c,0x10fffffff060ffffffffff00fffffffffffff066,0x7c2a17610824a3af709846f262fad6efd96c,0x1f0f0fffffffffff0ffffff0fffffffffffffff0fffff0fffffffffffffff0fff,0x1ff0ffffffffffffff0ffffff0ffffff044ffff0ffffff0ffffff044ffff0040f,
    0x1040ffffffffffffffff04ffffffffffff,0x88e1665686da0f60506bcc476d137151c16c,0x10,0x6cd37b390fc566872cfe8dc78a923031c16c,0x10644,0x7b9a29c7a3195dcefd62d39b4fb5b73dc16c,0x10fffffffffffff0464664,0x8913980478404dade8cb1845ab919118416c,0x10fffffffffffffffffffff0,0x885c4a9c384d20c99d731ac3e95a427b616c,0x10fff0ffffffffffffffffff04ff,0x982fafdce1d22e059df39f8c708c4028f16c,0x14444fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_15 : Solves [3,3,3] ⟨[1027,1096,2060,2160,3968],3694,4095,1027,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f6666fffffff7fffffffff0fffffff06ff6ffffffffff0fff0ff0ff0ff0fff0,0x1fff0f0006ff6f6f6f7ffffffffff0fffffff06ffff6ff6ff6fffffffffffffff,0x10fffffffff0ffffff7fffffffffff0ffff0,0x888c368ba9537da3f26dfdc2bd2c8587e66c,0x1060fffff7ffffff0ffffffff7ffffffffffff0fffffff7fff,0x6d9d66481bce8538d0566ea7fd609db6666c,0x10,0x6dced7672a130c11ba45f8df8a231db6666c,0x10,0x7bc719abc523c661d8fc9018598df623a66c,0x10,0x7bacc6fe8fe93a57fc20ab4b0020efd7e66c,0x10ffffffffffffff06777766,0x7baccbee8873579a61595aed2f71d71c766c,0x10fffffffff,0x7baccbee88924cbc34777d884d71d71c766c,
    0x10fffffff0,0x97cb908992cb693d5c72c97ebd963ed6066c,0x10fffff,0x97cb908993282fc8be514aecbd963ed6066c,0x10fffffffffff066,0x6dba7d83b0bef102b3110944b58dfa0e066c,0x10ffffffffffff0ffffff,0x6de85bfb041e74396fd209e4f636081c766c,0x10ffffff0fffffff,0x981871ddf9bbbc9e58348380499032d6066c,0x10f,0x9816215f444a49923fffb86b6a80ec46066c,0x10ffffffffffffff0fffffffffffffffff0ffffffffffffff0fffffff0ff,0x7c12f5a2a4b25379398ede3df285d76ffe6c,0x10ffffff0f6fff6f7ffffffffffff0ffffffffff,0x5ec62b990447d43cb041f62df792b72ffe6c,
    0x10ffff,0x798d3c6a0684812a80b20626cf5c838ffe6c,0x10ffffffffffffff0fff,0x6e057e9798cca041a471492b9085d76ffe6c,0x1ffffffffffffffffff0fffffffffffff0ffffffffffff0ffff0fff00ffffffff,0x10ffffff0ffffff,0x979b7f9eb5ec4da46240f653d1afd0ce066c,0x10fffffff0fffffff,0x7bf9acaa549b09e9e95c601262fad777966c,0x10ffffffffffff0ffffff,0x6cbc6d2fc4bedd6d30b11985f587b1fc766c,0x1007fffffffffffffffffffff0ffffffffffff0fffff,0x7c1039f2508f7725f6e90feac5b56b96666c,0x10,0x7b7ca3708072bb48ecd95e15c30d7c57666c,0x10,
    0x7bde6c3f4b40d4c4b0a19726e5a9a496666c,0x10,0x7be4d4b642674761a02b6f5e3692b30ba66c,0x10,0x7bd8554099c030e100fb3fe2442fcd02666c,0x10,0x7c12a8104c23b56e7aadc59e1f3c791ce66c,0x10,0x983170c8a853b4cac2a7418a2bec6557a66c,0x10,0x434157ffe7ca294c43e04ab172622182666c,0x10,0x7bf9acd8fa8813f32e79b58e4143ac1ce66c,0x10,0x979b77440a1cde12b2e2fc0916dc1957a66c,0x10,
    0x7bf7c0533bbecaf2160f771b73a3ac1ce66c,0x10,0x7ba67e98018b49b814e07d12c3c2ff812a6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_16 : Solves [3,3,3] ⟨[1030,1096,2060,2160,3968],3695,4094,1030,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff06ff66ff6fffffff06ff6fff6ffffff0fff0f00fff0f0ff06ff0ffff0fff00,0x1ffffffff0ffffffffffff0ffffffffffff0ff0ff0ff0ff0ff006ff6fff6fffff,0x16ff6ffffffffffffffffffffff0fffffffffff0ffffffffffff06666666fff7f,0x16ffffffffffffffffffffffff0ffffffffffff06ffffffffffffffffffff06ff,0x1fffffffffffffffff0f7ffffff7fffffffffffff0fffffffffff06ffff6ff6ff,0x10ffffffffff0ffffff,0x97e262dd877a9aed4451b9aa315979bbca6c,0x1ffff0fff0f00f00006ffffffffffffffffffffff0ff6ff6ff6fff7ffffffffff,0x1fff7fffffffff0ffffff7ffffffffffff0ffffff7fffffffffff0fffff0ffff0,0x10fffffffff0ffffff7,0x6db026c359602987e0e3880f2ea4871a266c,0x1ffffffff0ffffffff7fffffffffffff0fffffff7ffffffffffff0f7fffff7fff,0x100fffffffff7ffffff,0x7bbf8714dc9310ac42518a86ce39a19e666c,0x1066,0x7ba688290035352c917fb8488ca0a142666c,
    0x10,0x97b273fedf530cfc32346dc977cea001666c,0x10,0x6de211acb0b8aaab72761ff9e4872142666c,0x10,0x97cb72ea2ddde24dfe32c3b0467d0001666c,0x10,0x7bb0f3d82e084562b0b06df63580d104e66c,0x10,0x97de40ea9c9792f895a89a3d2796dac7a66c,0x10,0x97de4153f2f769dd82785649cf993d9a266c,0x10ffffffffffffff0667777776660,0x97cb8fb76c708ca822a45919193fa4cc766c,0x10ffffffff,0x97cb8fb76cd6296ae04b8265c13fa4cc766c,
    0x1fffff06660ffffffffff0fffffffffffffff00fffffffff0fffffffffffffff0,0x10ffffff,0x7bb0e2e0a16390536822c2fa7480d6e4766c,0x10ffffffffffff0ffffff,0x97de4771bce546b5766bf3119596deb2066c,0x10ffffffffffff0ffffff,0x97de4bc3b951aa8e7b13f31198052bcc766c,0x1fff0ffffffff0ffff0ff0ffffffffffffff0fffffff0fffffffffffff0ffffff,0x10ffffffffffffff0fffffffffffff,0x98168c78d4668c8ca7b05e4f843f251ffe6c,0x10ffffffffffffff0ffffffffffffff066ffffffffff,0x98167e3943d1ce63cb7972e6ac3f251ffe6c,0x1f0ffffffffff0fffffffffffffff0fffffffffffffffff0fffffffff0fffffff,0x1f0fff0ffff0fff000ffffffff0fffffffffffffff0ffff6ffff7ffffffffffff,0x1fff7ffffffffff0fffffffffffff0fff7ffffffffff0ffffffffffff0fff0fff,0x10ffffffffff0ffffffffffffffffffffffffff0ffffffffffffffffffffffff0,
    0x97cb7d2c2ca628a21496312e108b8992066c,0x10ffff7fffffffffffff0ffffffffff0fff0fffffffffff0ffffffffffff0ffff,0x10fffffffffffff,0x6db44d2923fff33267fd9141ab91914c766c,0x100fffffffffffff0ffffffffffff0fffff,0x6d6b5d580af9c5ec637676f0e5b5d2c2666c,0x10,0x7b7ac1b42c8bdbb467b6ca428bc9bc71666c,0x10,0x7b7ac606237395f147f4b7af70892619666c,0x10,0x5f8df6d35498e101b084b9566f8b42c2666c,0x10,0x6e0140a439c8a10f6c264c9ee379dd74e66c,0x10,0x7bacbf8b1b4f8c9130b0201b290afc47a66c,
    0x10,0x7bacbf8b1b4f8c9130b0201b290d5f1a266c,0x10,0x7b7abae9383efa01ac65bddf90b0876ce66c,0x10000,0x7b7ac9b9b8977611610551009edc076ce66c,0x10ffffffffffffffffffff00,0x6d6f851ea4f072717243e7df90b08d4c766c,0x1007fffffffffffffffffffffff07f,0x6db228d3b3e28060f7a5b838ac07889e666c,0x10,0x7ba67fd00888d349d16bf22746661362666c,0x10,0x981253be8adb8532f0d238cbae71cc01666c,0x10,0x98167e3a86148366b27985b1df8ada59666c,
    0x100,0x7b7697368e5c71080b9dce1a5133dc22666c,0x10,0x9799927282ab3c1d339b77a966af4401666c,0x10,0x6db237a4413cf2e6a95b666fa9bb5c22666c,0x10,0x6d39678845b17079b5b21413ab17d504e66c,0x10,0x981689575129b418d309290424bb15a7a66c,0x10,0x97e06104354acf87107ad90424bd787a266c,0x100,0x97e061042a90604f76e5950425ec386ce66c,0x10000,0x97e061042a906322ce218992e2cfe16ce66c,
    0x1000,0x9812628b84a8b9af2a5bdda260cee16ce66c,0x100,0x6d6b4b9e26399c584f0ba93a8234678ae66c,0x10,0x8b3301f6b9a39795199c0bbee86a4094e66c,0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_17 : Solves [3,3,3] ⟨[1058,1096,2060,2160,3968],3711,4094,1058,[3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ff0ff0f0ff0ff0ffff0fffff0ff0ff0f0f0000,0x5e65f5e1f347e1d9eab28d996cc4e9c9b76c,0x1f6ff6fffffffffffffff066f6ff6fffffffffffffff0fff0ffff0fff0ff0fff0,0x1ffffffffffff0f66f6ff6fff6ffffffffffff066f6ff6ffffffffffffffff066,0x1ff0ff66f6ff6ffffffffffffffff0f66f6ff6fffffff7ff7ffffffffffffff0f,0x1fffffffffffffffffffffff0ffffffffffffffff0ff66f6ff66fffffffffffff,0x10fff7fffffffffffffff0fffff0ffff0ffff0ffff0fff0f0f00000fff66f66f6,0x10ffff7fffff7fffffffffff0fff7ffffffffffffffff0fff7fffffffffffffff,0x10ffffffffffff,0x6da3a25db5f4e7d9a0d0287970f3e0a7376c,0x1fffff0fffff7fffffffffffffffff0fffff7fffffffffffffffff0ffff7fffff,0x10fffffffffffffff0666666ffffff7ffffffffffff,0x6dbc9e27a51a3eb10010d969669022ef376c,0x10fffffffffffffff0fff,0x9816850541270c9162e5bbedd8efc1af376c,0x1ff7fffffffffffffffff0ffffffffffffffffff0fff0ffffffffffffffff0fff,
    0x1ffffffff0ffffffffffffffffffffff0ffffffffffffffffffff0ff66f66ffff,0x10fffffffff,0x981689573d93706a678dbb5f48ded02c1b6c,0x1ffffffffffffff0fff7fffffffffffffffffffff0ffffffffffffffffff0ffff,0x1fffffffffffffff0ffff66f6ffffffff7fffffffffffffffffff0ffffff7ffff,0x10fffff0fffff0fffff0ff0ff0f0f00000ffff0f0ffffffffffffffff0fffffff,0x1fffffffffffffff0fffff7ffffffffffffff0fffff7ffffffffffffff0ffffff,0x10ffffffffffff0ffffff7fff7ffffffffffff0fffff7,0x6dbca63900a28b80b9a1a1b9fbd8dfa7376c,0x1fffff0fffffff7fffffffffffffff0fffffff7fffffffffffffff0ffffff7fff,0x100ffffffff7fffffffffff,0x6de86454c8ffa6f616361395caa6993cb76c,0x10,0x7baccb4ff540d562a50f4abeffe03958b76c,0x10,0x7bacb7417ae4db8409025c50ccda5b58b76c,
    0x10,0x97cb7ff341c1c7a923138cf17cb82c98b76c,0x100,0x97e05f7df59c08498249e5732750a698b76c,0x10,0x7bf7bc585f9f87f4ae6481a92ac18558b76c,0x10,0x982f7d7a792923a3384630d1c12de698b76c,0x100,0x7bc9e27cbe93ea6c0a2775fae871cf1a776c,0x10,0x98168c721f1f461d4872a7ef36116dda776c,0x100,0x979fc407ae9c5491047856d8551186ca776c,0x100,0x97cb8ec32d77ebe9071eb5fc0d28d1f5376c,
    0x107777700,0x6dbc93b50ed0de309ef1db484d71cf1a776c,0x10,0x98168c7957535f8512464444a9116dda776c,0x10ffffffffffffffffff00,0x97e8b4710b198ad9bf178f6ecc984002576c,0x10fffffff7,0x98168c795876a9604d3af1b1ea984002576c,0x100ffffffffffffffffff0,0x97e8b5ee3b593a4eafdc2254b7ef1a92576c,0x10ffffffffffffff06660ffffffff,0x6e057a459c5f70f8171109884d71d6ef376c,0x10ffffffffffffff0fffff,0x9816850541270c908ca2e244a91175af376c,0x10fffffffffffffff0fffff0fffffffffffffff0fffff,0x97cb8c9551f2f0742d4ae244a428d7d4c76c,
    0x1ffffffffff0ffff0f0ffffffffffffffff0ffffff0fffffffffffffff0ffffff,0x10fffffffffffffffff0fffffff7ffffffffffffffffff0ffffffff,0x97e8b91f450ba90a6728bfc3ab7f8c284f6c,0x10ffffffffffffffffff0ffff66ffffffffff,0x981689573d943ead7150435727261c284f6c,0x10fffffffffffffffff0ffff,0x98167e3943d1d1379fab21158b7f8c284f6c,0x1ff0ffffffffffffffffffff0ffffff0fffff0fffff0ff0ff0f0f00000fffffff,0x1ff0fffffffffffffffffffff0fffffffffffffffffffff0fffffffffffffffff,0x1ffffffffffffffffffff0ffffffffffffffffffffff0ffffffffffffffffffff,0x1fffffffffff0fffff7ffffffffffffffffff0ffffffffffffffffffffffff0ff,0x1f0fffffffffffffffff0ffffffffffffffffffffffffffff0fffffffffffffff,0x1fff0fffffffffffffffffff06fffffff7fffffffffffffffffffff0ffffff7ff,0x1ff0ffffffffffffffffffffff0ffffffffffffffffffff0fffffffffffffffff,0x1fffffffffffffffffff0fffffffffffffffffffffff0fff0ffffffffffffffff,0x100ffffff,
    0x6de426a9374fdc76092eb15872fb153cb76c,0x10,0x5ff1ec059761e15275804958bedd6418b76c,0x10,0x6d8886c026fa7f20321957f5e06a9a38b76c,0x10,0x7b7ac1b478f3f7d13a302e4ba8448c78b76c,0x100,0x7b97e4525f131be00d126fa8b4ef70b8b76c,0x100,0x7c10bf89b476b70642633c9f0b3d7d78b76c,0x10,0x7c10bf8a517c8731c1c758e7b5db7d78b76c,0x10,0x5fab248a6579fb2240eba95f619b65fa776c,0x10,
    0x7c10bf89b5ee470fc74e1b8e3e9224ba776c,0x100,0x7b97ef6dbc1aa7dacd6e82a51a0cc6ca776c,0x100,0x7b7ef082fd161ea3c1a8578e386c6075376c,0x10000,0x7bc9ed43a10387f6d2649e0dfd36ce97f76c,0x100,0x7bc9ed43a0f16596d3daeda0444e1875376c,0x100,0x7bf7ba347e01a1dff5e4d94e3e9224ba776c,0x10,0x7bc9e6da6e031ac9ffe4d94e386c6075376c,0x1fffffffff0fffffffffffffffffff0ffffff0fffff0fffff0ff0ff0f0f000000,0x1ffffffff0fffffffffffffffffffff0fffffffffffffffffffff0fffffffffff,0x1fff0ffffffffffffffffffffff0ffffffffffffffffffffff0ffffffffffffff,
    0x1fffffffffffffffff0fffff7ffffffffffffffffff0ffffff7ffffffffffffff,0x1fff7fff0fffffffffffffffff0fffffffffff0ffffffffffffffff0fffffffff,0x100ffffffffffffffffffff0fffffff7fffffffffffffffffffff0fff,0x6da18df8a996afe75d4113c7e2a98875376c,0x1ffffffffffffff0ffffffffffffffffffff0fffffffffffffffffff00fffffff,0x100fffffffffffffffffffff0fffffffffffffffffffff0fffffff,0x6de85125c1b86436a4d9ee0897e11424b76c,0x10,0x6da17ee17f85f2440c9d40fa99503958b76c,0x10,0x7b7eec2fb345277e12b670705bae6838b76c,0x10,0x97e279f673947689ccec8d9514df5778b76c,0x100,0x9816731ed480b7a702f1eafad29d5178b76c,0x10,
    0x98167e3b64729a5ed8d2c99dafbd9638b76c,0x10,0x6db43e12940bc0a5de0b1fa636c4b038b76c,0x10,0x6dba88e95e8ea6c006fd6a1049acf9fa776c,0x10,0x97e26b26851d9f82d5854a5481c498ba776c,0x100,0x97cfabf60a357cb2254958dfdeebc94a776c,0x100,0x97cfabf5ff7b104de2f006547b9ed475376c,0x1000,0x97cfabf5ff7b104de2f005c1c20e3e97f76c,0x1000,0x97cfb70eabb4c469b136cdc9c8158875376c,0x100,
    0x5f904d881875c0ac858dd7630361569f996c,0x10fffffffffffffffffffffff0,0x82509b02b941a68f2e48443bfe237eee696c,0x100,0x6de85125c1b86436a4d9ef46b8089f24b76c,0x10,0x6d888b1160d2cff49938dd4486047d58b76c,0x10,0x7b7ac1b43f15ddfaac5c66a09e068b38b76c,0x10,0x97b28da987f089fa95a6714d195e1b78b76c,0x100,0x98167e3b64729be726cb1f7e8224bf38b76c,0x100,0x97e2764276a543fed508073642e5c178b76c,0x10,
    0x6db237a4413cf2ebaf4bd3e5485af038b76c,0x10,0x6dba8c9d5b7dd7c32f8d658e4143a9fa776c,0x10,0x97e0610426fce8baf0451d93935ad8ba776c,0x100,0x97b6b826b2636bfebc7ade790b28494a776c,0x100,0x97b6b826a7a8ff9a7a2189938d351475376c,0x10000,0x97b6b826a7a8ff9a7a21900f23973e97f76c,0x100,0x97b07c1c9108f90222982a75c2468875376c,0x100,0x7bc1287df3b3165b8e563580689ba6c5776c,0x10,
    0x517ff945fd757f2c2fa0ca431becca04376c,0x1fff0fffffff7fffffffffffffff0fffffffffffffffffffffff0ffffffffff00,0x10fffffffffff,0x97e8608909a8cabe46cfe244a911762c836c,0x10fffffffffffffffffffffffff0fffffffffff,0x7bc9be1e8fbbffa741b4d94e3e922d0c836c,0x10fffffffffffffffffffff0,0x88a717d66a9c39426510420a335e721c836c,0x10fff,0x3e59271c93e15141dea644152484e6b3766c,0x10f,0x7b8876e19cc71f20eafe4850c9d90c80836c,0x10ff0fff055000,0x88b0aea5973ad9b3bd1139ce97fd1382a76c,0x10f5f0,0x79949630c75290c3db92f64ae184eb52a76c,
    0x1fffffffffffffff05fffffffffffffffffff05fffffffffffffffffff0ffff05,0x10ffffffffffffffffffffff0555ffffff,0x88ab12cc37bd3e39785165a62879c942576c,0x10fffffffffffffff0ffffffffffffffffffffffffff0ff,0x9802e3a9d21447d6335ec68cb01f702fe76c,0x10ffffffffffffffffffffffffff05ffffffffff,0x6dcd71d204bea962482ac14184f1242fe76c,0x10f5ffffffffffffffffffffffff0,0x97fb45689d9ec63cac57e35411c9242fe76c,0x15])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_0 : Solves [3,3] ⟨[11,1060,1096,2060,2160,3968],3710,4095,11,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_1 : Solves [3,3] ⟨[19,1060,1096,2060,2160,3968],3710,4095,19,[3,3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_2 : Solves [3,3] ⟨[26,1060,1096,2060,2160,3968],3711,4094,26,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_3 : Solves [3,3] ⟨[67,1060,1096,2060,2160,3968],3710,4095,67,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fff0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_4 : Solves [3,3] ⟨[70,1060,1096,2060,2160,3968],3711,4094,70,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100fff0fff0f00f000,0x6de64af81f73d75574e87fadbb7aec7ba96c,0x10,0x7baccbd54c73f9a445a0834e2e25130e696c,0x10,0x7bf7c2b3a79c6662a424bd4d756da60a296c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_5 : Solves [3,3] ⟨[515,1060,1096,2060,2160,3968],3966,4095,515,[3,3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10ffff04f04,0x6de62d5fdb13c1c1a0a7ff745b126df5e56c,0x1664464664])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_6 : Solves [3,3] ⟨[522,1060,1096,2060,2160,3968],3967,4094,522,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ffff0ffff0ffff0fff0ff00000,0x8892041f770e5d7c772e068e89cd5d48e56c,0x1ffffffffffffffff07ff7ffffffffffffffff07ff7fffffffffffffff0fffff0,0x10ffffffffffffffff06666666666f7ff7ff7ffffffffffffff07ff7,0x982f8432801f947d6a4b94ef695967b7956c,0x10ff,0x981685054126fd64a6c384e9996c4b43956c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_7 : Solves [3,3] ⟨[530,1060,1096,2060,2160,3968],3967,4094,530,[3,3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10fff0ffff0444f0404,0x88922207c8f5f359fd23008ada5a003bb16c,0x1fffffffffff0f7ff7ffffffffffffffff0447ff4fffffffffffffff00fffff0f,0x10ffffffffffffffff0466644464ff7ff4fffffffffffffffff0f7ff7ffffff,0x97b28947b1e352bb713ad6595057af18416c,0x10ff,0x97c74ea15fd37a3a778e4422b8641f18416c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_8 : Solves [3,3] ⟨[536,1060,1096,2060,2160,3968],3966,4092,536,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffff07ff7fffffffffffffffff07f7ffffffff00fffff0ff0ffff0f0f0000,0x10fffff,0x97cb8fb76c9a2c8d6dd0280bf7be60a7d96c,0x1ffffff06666ff7f7ffffffffffff0ff7ff7ffffffffffffffffff0f7ff7fffff,0x10ff,0x98168957f8d52e086510d447b80e22efd96c,0x10f,0x982f8842a76d290826cdfa2644b7b85fd96c,0x10ff0fffffffffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_9 : Solves [3,3] ⟨[578,1060,1096,2060,2160,3968],3967,4094,578,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ffffff0fffff0fffff0ffff0ff0ff0f0f0000,0x88f603c9190b1cb55b1f4c21a9d6dc7bb16c,0x1fffffffffffffffffff07f7ffffffffffffffffff07f7fffffffffffffffff0f,0x1ffffffffffffff0f7f7ffffffffffffffffff0f7f7ffffffffffffffffff07f7,0x1ffff0fff7f7fffffffffffffffffff0ff7f7ffffffffffffffffff0ff7f7ffff,0x1ffffffffffffff0fffff7f7fffffffffffffffffff0fff7f7fffffffffffffff,0x100fffff7f7fffff,0x7bc19b6dd2102ba7665839bec5579f1dc16c,0x10,0x7bc19382bb80109f7950297259477d51c16c,0x10,0x7bc180ddd9edccfba90508b263567b31c16c,0x10,0x7b97d90c13ecb4bc64c5ce2d06958b71c16c,0x100,0x97e0603d868938847d19229353039f31c16c,
    0x100,0x7b919985eac9103c45af882db6fcf031c16c,0x10,0x97e060da6e8579bb27a675902703c171c16c,0x10,0x7bc19c2626cce630984888789643a9f3816c,0x10,0x7b97f01017aabfe015e2b31fda5ad8b3816c,0x100,0x7b97d9d92b89e5e1231eab4bd0664943816c,0x100,0x7b97f32ca8f61cccb054e52ae435146e416c,0x10000,0x7b97d940be56f74b7de5baa6dbe6886e416c,0x10770,0x7c10c3649f8e7575cfef1d964143a9f3816c,
    0x10,0x7b97ec62aefabe41af86749b935ad8b3816c,0x100,0x7b97f32ca95bed72248e749b8d35146e416c,0x10fffffffffffffffffffff000,0x97b2867c1dc6ff4cde1de08c79de4028f16c,0x10ffffffffffffffffff066ffffff7,0x981684b6fcaa6e72b02ba49b935ae088416c,0x10f,0x982f83f0afe1670bc725376c93e42088416c,0x10ffffffffffffffffff0,0x97e049e5dc0fd05ff9a3a2d200665118416c,0x10f,0x97cb8888090c3e5df6b90c7fd17e9118416c,0x10ffffffffffffffffff0,0x97b2899a975c8a98367d93b5b5f41a7b616c,
    0x10f,0x97cb888be024cbe49dec2686b67d5a7b616c,0x1fffffffffffffff0f0f0fffffffffffffffffff0f0f0fffffffffffffffffff0,0x10ffff,0x97b2899a975c87c4df41ab172397427b616c,0x10f,0x97cb888be024c91146b03b8e097a427b616c,0x100ff,0x7bf7b5830c99bd23dc955f9ec5579f1dc16c,0x10,0x7b93c4f1c8c98b98a495fd9259477d51c16c,0x10,0x7bf7ae17c3523f394ffb25d263567b31c16c,0x10,0x7b97ef6d381a79f6677f37ed06958b71c16c,0x100,
    0x7bc9e228601ca3de82d867e353039f31c16c,0x100,0x7b91b3676f3bf2533e7469edb6fcf031c16c,0x10,0x7bc9eca6f379262edf7879e02703c171c16c,0x10,0x7c29c22a36aa4b4fab2c0d964143a9f3816c,0x10,0x7bc9ed44e4fb77a0e1e3c59b935ad8b3816c,0x100,0x7b97ef6cf630ca5e5f83cf5200664943816c,0x100,0x7b97ef6e4b79476527c0319b8d35146e416c,0x10000,0x7b97ef6e4b794a387efc29c284e6886e416c,0x100,
    0x7b97ef6da6ccc8070c5c27834bde3e33c16c,0x100,0x430efc0d405fefc2fd477af6fde1c86e816c,0x10,0x518af7acc7296746362ee10161f4eecb016c,0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_10 : Solves [3,3] ⟨[580,1060,1096,2060,2160,3968],3966,4092,580,[3,3,3,3,4,5],[]⟩ := by
  apply replay_ok (w := [0x100000,0x6de41afc57959bc0e66407b8eef87e72156c,0x100,0x7b93af0d29ab0d928e902ad26ac9cd83156c,0x10,0x97b290cc1dddf0d481e60e2815587da5956c,0x100,0x6d9938ff9456d19ee4b66b1a890fb25d956c,0x10,0x7bacadf8771e03b688f1a03546045734556c,0x100,0x7bacadf87835e2e45a902ad16125e71b156c,0x10,0x6d99359a90c2c2dcdfcef57854fc06b5d56c,0x10,0x9816728d6de53b78500b16e7cb890919556c,
    0x100,0x97b2781c31cf6d42ecf169855292fd70556c,0x100,0x7b93c1e6ae79fa9bfd7a815412e51a5d956c,0x10,0x7b93c8f90e5a9e21511f4fae42b2d334556c,0x10,0x7c10c3919bd727093d0e72344715cac7156c,0x100,0x6db21cf10edd92c3528a02be47a7c5e4e56c,0x10,0x6db228fa041856d73b99b04c90a7aca5e56c,0x10,0x6db228fa04c5ba0b9a3dcaab2c36dea5e56c,0x10077777777,0x6de430ff99a6848a311dbb18fb15d3ece56c,
    0x10,0x6db2365fe356b4d51088295690062070e56c,0x10,0x97b290cc1cd53aee0bc178aa10b85b4fe56c,0x10,0x97b2918470931581b5198b7809b516a7e56c,0x100,0x6db23711a495f629ac3cda06258b4b70e56c,0x10,0x7bc9ed1b29f7ae6e3ea1020dc15d4b67e56c,0x100,0x7bacc0d1fcc660c45df1340f24068b70e56c,0x10,0x6de4188457ab93c4ad480bcbe5ba5053656c,0x10,0x98168c7958110fad1a96e30a7dc644f6256c,
    0x10077777777777,0x7b93c8f912fd6aff6994828e3fa4ca0de56c,0x10,0x7bf7a92f5efc84775b6427afef597446e56c,0x10,0x7bb0f260ed49d25e47b21fc968358c67e56c,0x100,0x97b29198317cb2f73810a98a20f03d4fe56c,0x10,0x7bacadf8771edb23fb135b779f4b7046e56c,0x10,0x97e064ff6d1b9a7aebb6a406ff15ff4fe56c,0x10,0x6d9938ff8fa53cee4e93f956cb3f3046e56c,0x10,0x7bc17eb382e8f0d30eedf33002a19dab656c,
    0x10,0x7bb0f260e9e6bebfd99d28de9c8f18c8a56c,0x100,0x7bc9f14c386ffd3093e538ae9c7e4d88e56c,0x10777777777,0x98167ee562a4048516f62929996c46b2256c,0x100,0x6db2297daf3f575cc23ee0a164e52870756c,0x10,0x7b93c456fe0d44cf2f2f031a1c4fa064756c,0x10,0x97cb8eca6b351e4c3b3b89c7f883fbf4756c,0x10,0x97e054b83a21510810e8d0e96a865db4756c,0x10,0x6db23711a4945f489a852248a47680b4756c,
    0x10,0x97e056923845b03fee5f1cb657434bb4756c,0x100,0x7bacbef7f99ece7b881ffd59911e80b4756c,0x10,0x7bf7c0753b72c9f7c2f2694594253276356c,0x10,0x97cb9090ac0fc721f4c321b065ae6936356c,0x100,0x7bb0f260e9e527dec7e53b08b86416c6356c,0x100,0x97cb8f05ac08259e595fbd67176cb613b56c,0x107777777,0x98168c79576662f103b2e61678ae6936356c,0x10,0x97c7661419eaa6a67da78a62b86416c6356c,
    0x100,0x7bb0f20320252910ce78ab6d74c17b4e056c,0x10,0x7bc9f14a96e4f81c5c90eb4cbd4958a6056c,0x10,0x97c7649cdb3a41e5cb7e6bbd8c8cf586056c,0x100,0x7b97eb2596f64a46941345bc4d76ca86056c,0x100,0x97b290cc196b5b983dcde06f38014a86056c,0x10,0x97e064c16a91ad77df25da6884860447c56c,0x107777000,0x97e064de7de986c56c63336116860447c56c,0x1000,0x7b97e4a4925a8968b5510803260a9787956c,
    0x10,0x7bc9f0301114b3cceb7f1bebe4c047ef956c,0x10,0x7b97ede7a5690bb21590ad4a45a0d69f956c,0x100,0x7bb0ecd2f3f3e0e5c6dc4c450129a69f956c,0x100,0x7bb0f203ac967bd7ce771badbdcf669f956c,0x10,0x7bc9ed1a1288170b47cdd045a5b7b061556c,0x107770000,0x982f8c1cfbbe30c031e9ba2644b7b061556c,0x1000,0x6db2297dae073f1670cb01a0d0d8cfa0756c,0x10,0x6db23711a3f82c76bc0b89f4cf0430d4756c,
    0x10,0x6db2365fe42dd97a2928055a38472fb4756c,0x10,0x97e064262cde71f0a5eb64e851dacef4756c,0x100,0x97b295bc19d7fddfd2a362e77ee79ab4756c,0x100,0x97e05692397dc808ab58991b2a8c95b4756c,0x10,0x6d993d028ca64108bf2cc03fc1782fb4756c,0x10,0x7bc194bd0f35031f899b0276b4b07976356c,0x10,0x7bb0f260e9e6bebfd99d2bc792c81836356c,0x100,0x97cb8d2bb002a1773446745c51f688c6356c,
    0x100,0x7bb0f260ed63d46661f0e0728ca253f0f56c,0x10000,0x7bb0f260e97d1fcea5de42d2085e3e13b56c,0x10777,0x981261fcc6689d8c0004ecf192c81836356c,0x10,0x97cb9090ab1208e1a58589dd86f688c6356c,0x10,0x97cb9090ab12525881993249b7245613b56c,0x10000,0x97e05692397dc81e97ef3edc9b089029256c,0x10,0x97e0565d901955b00f888d5a3de87d5d256c,0x10,0x51b42263aedf478a782ed384971ab83d256c,
    0x1000,0x97e605e10396c8daede3b6aa450df03d256c,0x10,0x97e0569234be588ecd97ee3aac2af03d256c,0x10,0x51cb18d31ae128bd69b758c679b5f9fee56c,0x107000000,0x982b52d07609ee3c682318ad37b5f9fee56c,0x100000,0x7b93c8f912127edc50a1001f5d42cfa0756c,0x10,0x7bacc7e461a5be558cf1cb52d2d370d4756c,0x10,0x7bf7a92f60b862b93b535478688b5fb4756c,0x10,0x9816728d6b8713eee7da99d7b6ac7ef4756c,
    0x100,0x97b295bc18de50dac4bfa6784d622ab4756c,0x100,0x7bacae4e0bcdf9ed00848b13e4a32fb4756c,0x10,0x982f8c3de069e33971c4d0e8e8f595b4756c,0x100,0x7c10bbfb8ccd082ee90b518966e47976356c,0x10,0x97cb9090ac0fc79f895819c130e41836356c,0x100,0x97cb8d2ba92ee797221a922cdc7e88c6356c,0x100,0x97cb72f0c3479d1f3f6fbf0c3abe53f0f56c,0x10000,0x97cb8ab3ab23694703b83c2e17c987f0f56c,
    0x1000,0x98167ee5617e29885ca6f8b37ea03ef6756c,0x10,0x98168c795766a99488a80fac93e41836356c,0x10,0x97cb9090a632a79f974da8bfd17e88c6356c,0x10,0x97cb9090ab1252588a84fec6b67d5613b56c,0x1000,0x97cb9090ab124f85334913ce097a3e13b56c,0x1000,0x7bf7a9ce8d67a95bc4e7afda47a7c5e4e56c,0x10,0x7b93c49b80487238fa3ae4bc90a7aca5e56c,0x10,0x7c10bb809d612022912ff81b2c36dea5e56c,
    0x10,0x7bf395d691f63a49eee039df4e7a6e5a256c,0x10,0x7bf7bba7bfd1f199d97f01e42898adc0e56c,0x10,0x7bf7c40a8f32cb7ef5cab3792a25346b656c,0x10,0x7c14ed6f1fee77fae6fb80a116860832256c,0x10,0x9816890f8e6673a69d0baa2644b7b640e56c,0x10,0x7c0c94c2090f6a5894ccbfe15ab07b6b656c,0x10,0x98125ed0ff54e790329344ad37b601d3a56c,0x10,0x7c10bf41e0ceb6711e37cd424ce47b6b656c,
    0x100,0x7b93ba24d22d22024d5701be3fa4ca0de56c,0x10,0x7bf7a927c755b7e5a87d594fef597446e56c,0x10,0x7bc9eca610c20c55b9a75db968358c67e56c,0x100,0x7bc9ec089f62992458be928a20f03d4fe56c,0x10,0x7bf7a9c9118decf093426fe79f4b7046e56c,0x10,0x7bc9ed44a294e66b2bc28e26ff15ff4fe56c,0x10,0x7c10bb351797bbc9b47e7a66cb3f3046e56c,0x10,0x7bf7a6b27cd13a7539302f4d26a19dab656c,
    0x10,0x7c14ed198517475a21e73e489c8f18c8a56c,0x100,0x7c14ed1c434de591669cfe489c7e4d88e56c,0x10,0x7bc9f0579976c764bde73e489dd846c3656c,0x10000,0x7bc9e8f2ec3715f755890064a47d9dc3656c,0x1000,0x7bc9e8ef151ed1e78a86fe7f78659dc3656c,0x1000,0x7b93b9d5d26e66af483c656164e52870756c,0x10,0x7bacc3dc7c41c488aa7b68ea1c4fa064756c,0x10,0x7bb0d820990be17bce4cc017f883fbf4756c,
    0x10,0x7b97e4514249c131064ad4496a865db4756c,0x10,0x7bacc077d5635fd040dccd58a47680b4756c,0x10,0x7bc9e228fc28c5fb2e64941657434bb4756c,0x100,0x7bc3a938b7ce738d1d8e6d59911e80b4756c,0x10,0x7c10b9adf00a9b678faa63792a253276356c,0x10,0x7bb0e38cadc41a179c2243d678ae6936356c,0x100,0x7bb0f16c4aebf212f1e740a2b86416c6356c,0x100,0x7bb0edbb9a9b71a8b218ffd66a6cb613b56c,
    0x1000,0x7bb0ea079dac40a589890064f59507f0f56c,0x1000,0x7bb0ea03c693fc95be86fe7fc97d07f0f56c,0x100,0x7bb0e21454100573a0133122b86416c6356c,0x100,0x98167e3a4cf9e646c2a9aa53260a9787956c,0x10,0x97cb81797cb6a3c17a76b17be4c047ef956c,0x10,0x7b97d898fcb5de0e0e6b2f4a45a0d69f956c,0x100,0x7bb0d783844ad33a9f723e450129a69f956c,0x100,0x97cb817a1654522b6db961fdbdcf669f956c,
    0x10,0x982f8843476000451896aa2644b7b061556c,0x100000000,0x438c59fe6fd9dee066e290dfded680d5156c,0x100,0x7b93c4f1c93bf9b8c1ec6560d0d8cfa0756c,0x10,0x7bf7b5830c274ca8f68d2254cf0430d4756c,0x10,0x7bf7ad7c8dacb491d32d646a38472fb4756c,0x10,0x7bc9e2775ee18f5e4f05724851dacef4756c,0x100,0x7b97ef6e51fc013192687b277ee79ab4756c,0x100,0x7bc9ed44f2f65887139a317b2a8c95b4756c,
    0x10,0x7bacbf87dd6c6682847e7d4fc1782fb4756c,0x10,0x7bc1926b65b535f606f7dfe15ab07976356c,0x10,0x7c14df3690964f8e49cb413192c81836356c,0x100,0x7bb0edbba555e0e042dfe79d86f688c6356c,0x100,0x7bb0ea04510d900ca0c741318ca253f0f56c,0x10000,0x7bb0edb84dfcc10fc9574553085e3e13b56c,0x100,0x7bb0edbb9a9bbb1f855c020a2fc987f0f56c,0x100,0x34ff991512d7bc478d37b4d64f664566356c,
    0x10,0x7b4cc62cd43f8c4420aaa83f983c2099b56c,0x1000,0x97b28daa24871729cf0af51a27089056b56c,0x10,0x97cb8c9573845bc28c3d2179dc99318ab56c,0x10,0x981676d02b23671e01393fde6fe1606ab56c,0x1000,0x97cb8c956f35c1e97eba6f9b8873306ab56c,0x10,0x97cb904632f7f76431b6bae3ef90306ab56c,0x10,0x97e064b4b9f9c5ee5a6b64b8fe807a2c756c,0x100000000,0x7c14e175bbee539d612205b8fe807a2c756c,
    0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_11 : Solves [3,3] ⟨[1027,1060,1096,2060,2160,3968],3710,4095,1027,[3,3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10ffff04f04,0x6d937e99d682bfe7225f0f745b126df5e56c,0x1fff044f7f7ffffffff04ff7ff4fffffffffffffff0f7ff7fffffffffffffff04,0x10ffffffffffffff,0x6dbcacaf2e688916f8510d964143b1f2056c,0x10ffffff7f,0x6ea7a50225ce46797ed8df383b00ebad056c,0x100,0x7bbd14a60d10decefcd3afda47a7c68bf56c,0x10,0x7b9a25b762f3a4e6574ce4bc90a7ad4cf56c,0x10,0x7bca3ac02605be3cc891f81b2c36df4cf56c,0x10,0x51d1c019d029c29db2c839df4e7a6f01356c,0x10,
    0x7be21c87d0d648a53fb501e42898ae67f56c,0x10,0x7bce7058c5c8cf3f46bab3792a253512756c,0x10,0x7be6ee433436d794e65380a1168608d9356c,0x10,0x97ecef01ff3bd42aeb4baa2644b7b6e7f56c,0x10,0x51b8c12eaa2d4808c0b4bfe15ab07c12756c,0x10,0x5163eaa0f9c4e801ee6144ad37b6027ab56c,0x10,0x7bce7058c5c915e2cbb7cd424ce47c12756c,0x10,0x6d8274a0608c97c0026fa1e42898ae67f56c,0x10,
    0x6de87c3791414f61798e72a52bb3bfacc16c,0x10,0x770ba1ed50aa18b6558b3117045fd83cc16c,0x10,0x7bdee94669e70295367280e15ab07c12756c,0x10,0x7bdee94669e70295367205b8fe80849d756c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18_12 : Solves [3,3] ⟨[1042,1060,1096,2060,2160,3968],3711,4094,1042,[3,3,3,3,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10fff0ffff0444f0404,0x889f5336d435ff541a2cc08ada5a003bb16c,0x1fffffffffff0f7ff7ffffffffffffffff0447ff4fffffffffffffff00fffff0f,0x144fff7ff7ffffffffffffffffff04ff7ff4fffffffffffffffff0f7ff7ffffff,0x10ffffffffffffffffff04,0x97f586dd86f90462a204a2d1f864ce4dd16c,0x10fffff7f,0x97fdb3aa7e9c8e038e578fd1f864ce4dd16c,0x1000f0ffff7f0ffffffffffffffffff0,0x6dcda0f8f6a58230626c656164e528edc16c,0x10,0x6dd5443208758e3227fb68ea1c4fa0e1c16c,0x10,0x97f4dc92223aab43262cc017f883fc71c16c,0x10,0x97fbce0c63b1b32cbe7ad4496a865e31c16c,
    0x10,0x6dd544325ec7c111f8e0cd58a4768131c16c,0x10,0x97fbce0d807b0d534e94941657434c31c16c,0x100,0x7be73ecb42496de6e54e6d59911e8131c16c,0x10,0x6dd3c3147c0c89710d8e63792a2532f3816c,0x10,0x980371472e37b3da434643d678ae69b3816c,0x100,0x9803eb7771b3e571fb7f40a2b8641743816c,0x100,0x9803eb7abe52960ae440ffd66a6cb691016c,0x1000,0x9803eb7abe52960ae4410064f595086e416c,
    0x1000,0x9803eb76e73a51fb193efe7fc97d086e416c,0x100,0x7bdbc8bb16d6ee8c014ede1f9af240ccc16c,0x10,0x97fd2caf03b0524999b33122b8641743816c,0x100,0x88d0b4003764c8b98bbc9b35d7756b91016c,0x100,0x7bbcba262597d56bc0fa74f2df56ad34416c,0x100])
  decide +kernel

private def children_check_1_42_18 : List Node :=
  [⟨[11,1060,1096,2060,2160,3968],3710,4095,11,[3,3,3,3,4,5],[]⟩,
    ⟨[19,1060,1096,2060,2160,3968],3710,4095,19,[3,3,3,3,4,5],[3]⟩,
    ⟨[26,1060,1096,2060,2160,3968],3711,4094,26,[3,3,3,3,4,5],[]⟩,
    ⟨[67,1060,1096,2060,2160,3968],3710,4095,67,[3,3,3,3,4,5],[]⟩,
    ⟨[70,1060,1096,2060,2160,3968],3711,4094,70,[3,3,3,3,4,5],[]⟩,
    ⟨[515,1060,1096,2060,2160,3968],3966,4095,515,[3,3,3,3,4,5],[3]⟩,
    ⟨[522,1060,1096,2060,2160,3968],3967,4094,522,[3,3,3,3,4,5],[]⟩,
    ⟨[530,1060,1096,2060,2160,3968],3967,4094,530,[3,3,3,3,4,5],[3]⟩,
    ⟨[536,1060,1096,2060,2160,3968],3966,4092,536,[3,3,3,3,4,5],[]⟩,
    ⟨[578,1060,1096,2060,2160,3968],3967,4094,578,[3,3,3,3,4,5],[]⟩,
    ⟨[580,1060,1096,2060,2160,3968],3966,4092,580,[3,3,3,3,4,5],[]⟩,
    ⟨[1027,1060,1096,2060,2160,3968],3710,4095,1027,[3,3,3,3,4,5],[3]⟩,
    ⟨[1042,1060,1096,2060,2160,3968],3711,4094,1042,[3,3,3,3,4,5],[3]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_1_42_18 : children ⟨[1060,1096,2060,2160,3968],3710,4092,1060,[3,3,3,4,5],[3]⟩ 3 true = children_check_1_42_18 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42_18 : Solves [3,3,3] ⟨[1060,1096,2060,2160,3968],3710,4092,1060,[3,3,3,4,5],[3]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1060,1096,2060,2160,3968],3710,4092,1060,[3,3,3,4,5],[3]⟩ 3 true, Solves [3,3] q
  rw [eq_children_check_1_42_18]
  intro q hq
  simp only [children_check_1_42_18, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_1_42_18_0
  · exact check_1_42_18_1
  · exact check_1_42_18_2
  · exact check_1_42_18_3
  · exact check_1_42_18_4
  · exact check_1_42_18_5
  · exact check_1_42_18_6
  · exact check_1_42_18_7
  · exact check_1_42_18_8
  · exact check_1_42_18_9
  · exact check_1_42_18_10
  · exact check_1_42_18_11
  · exact check_1_42_18_12

private def children_check_1_42 : List Node :=
  [⟨[7,1096,2060,2160,3968],3694,4095,7,[3,3,3,4,5],[]⟩,
    ⟨[11,1096,2060,2160,3968],3694,4095,11,[3,3,3,4,5],[]⟩,
    ⟨[35,1096,2060,2160,3968],3710,4095,35,[3,3,3,4,5],[]⟩,
    ⟨[38,1096,2060,2160,3968],3711,4094,38,[3,3,3,4,5],[]⟩,
    ⟨[42,1096,2060,2160,3968],3711,4094,42,[3,3,3,4,5],[]⟩,
    ⟨[67,1096,2060,2160,3968],3694,4095,67,[3,3,3,4,5],[]⟩,
    ⟨[70,1096,2060,2160,3968],3695,4094,70,[3,3,3,4,5],[]⟩,
    ⟨[515,1096,2060,2160,3968],3950,4095,515,[3,3,3,4,5],[]⟩,
    ⟨[518,1096,2060,2160,3968],3951,4094,518,[3,3,3,4,5],[]⟩,
    ⟨[522,1096,2060,2160,3968],3951,4094,522,[3,3,3,4,5],[]⟩,
    ⟨[546,1096,2060,2160,3968],3967,4094,546,[3,3,3,4,5],[]⟩,
    ⟨[548,1096,2060,2160,3968],3966,4092,548,[3,3,3,4,5],[3]⟩,
    ⟨[552,1096,2060,2160,3968],3966,4092,552,[3,3,3,4,5],[3]⟩,
    ⟨[578,1096,2060,2160,3968],3951,4094,578,[3,3,3,4,5],[]⟩,
    ⟨[580,1096,2060,2160,3968],3950,4092,580,[3,3,3,4,5],[3]⟩,
    ⟨[1027,1096,2060,2160,3968],3694,4095,1027,[3,3,3,4,5],[]⟩,
    ⟨[1030,1096,2060,2160,3968],3695,4094,1030,[3,3,3,4,5],[]⟩,
    ⟨[1058,1096,2060,2160,3968],3711,4094,1058,[3,3,3,4,5],[]⟩,
    ⟨[1060,1096,2060,2160,3968],3710,4092,1060,[3,3,3,4,5],[3]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_1_42 : children ⟨[1096,2060,2160,3968],3694,4092,1096,[3,3,4,5],[]⟩ 3 true = children_check_1_42 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_42 : Solves [3,3,3,3] ⟨[1096,2060,2160,3968],3694,4092,1096,[3,3,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1096,2060,2160,3968],3694,4092,1096,[3,3,4,5],[]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_1_42]
  intro q hq
  simp only [children_check_1_42, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_1_42_0
  · exact check_1_42_1
  · exact check_1_42_2
  · exact check_1_42_3
  · exact check_1_42_4
  · exact check_1_42_5
  · exact check_1_42_6
  · exact check_1_42_7
  · exact check_1_42_8
  · exact check_1_42_9
  · exact check_1_42_10
  · exact check_1_42_11
  · exact check_1_42_12
  · exact check_1_42_13
  · exact check_1_42_14
  · exact check_1_42_15
  · exact check_1_42_16
  · exact check_1_42_17
  · exact check_1_42_18

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_1_43 : Solves [3,3,3,3] ⟨[2051,2060,2160,3968],3146,4095,2051,[3,3,4,5],[2]⟩ := by
  apply replay_ok (w := [0x10030505036300,0x2fc280a9649c3426e31317c02566cc64d56c,0x10,0x380f589fbd66646b9c94dd1090aee08b956c,0x100ff0036300,0x53da82dcd1ef7c9e9b6a3ff7141c8f56666c,0x10f030553356665ffffff05f0503ffff63ff0,0x794f2769bc7bab1f57e181139b6b05af566c,0x1003,0x4e1834d9cfb9d1ee6b43c76157e684bb666c,0x10,0x771a13dd6d38e42b9658e0fa172d2f69266c,0x107777,0x4f2ad2396abf1e5437c074283b75a18be66c,0x10fff0533,0x4f5c35d3ae520448eff1463d68c2ce9e066c,
    0x10,0x78484abcba14c539e7c1d4ce9c6e38a6066c,0x10fffffff,0x51b03892f1daa820d6809a3d68c2ce9e066c,0x100600f06f0003fff,0x517e8631c12c2341847df7e5d59f20c6086c,0x10,0x97cd59d89cf143385913145bbf8f1c1e086c,0x10ff0fff00,0xa5dad7a96052740a0ea341830393698d086c,0x1fff6fff7fffffffff0ffffffffffff0ffffff06ff6fff6ffffffffffff0ffff0,0x10fff06ff6,0x974e8debfb289664ae9e463d68c2cec0d46c,0x10,0x97cd710e8a1d5ec55149d4ce9c6e38c8d46c,0x1ffffffffffffffffff06ffff7fffffffffffffffff0fffffffffffff0fffffff,
    0x10ff6ffffffffff0ff66f6fff6fff,0x6106cb6132adbe09bfe3e8c54c20a288a06c,0x10fffffffff0ffffff7fffffffffff0ffff05f0005ff6f5f65fffffff06ffffff,0xa72414d44fe065edaefe3af7a999293b886c,0x10560fffff7ffffff0ffffffff7ffffffffffff0fffffff7fff,0xa72223e5e7e1b242a40459feda677aa5086c,0x10,0xa3e94b44c3d5f8d1565ffc16d54a2c22c86c,0x10,0xa3e94b2a6e887ee5ceff3a4e6e348226c86c,0x10ffffffffffff0ffffffffff055566556775566,0x79b6dabb56509cca08a0dc9388f36f88a06c,0x10ffffffffffffff0fffffffffffff,0xa2bd3ea7d8be17611dbe005a7e8b2b88a06c,0x10fffffffffffffff0ff6ff6ff7ffffffffffff0ffffffffff,0x95bc82edc3668b3b85b9e411ac5b2b88a06c,
    0x10ff,0x9494910b844acef305b7dde8e72e2b88a06c,0x10ffffffffffffff0ffff,0xa73903791f11638708f56066a68b2b88a06c,0x1fffffff05ffffffffffffffffffffffff0fffffffffffff05ffff050ffffffff,0x10,0xa3bb78de483b891c5dd09efeb59b2b90386c,0x10ffffffffffff0ffffff,0xa2a21897b46815ae6499350f38912b35186c,0x10ffffffffffff0ffffffffffff0ffff0555fffff,0x87981e42e36ec8638456c6c2efdf73c0d46c,0x10fffffffffff0fff,0x79a7c82eab6bd806412db865554a3474d46c,0x10fffffffffffff0ffffffffffff,0x42914f10a94490f649d755b2b997e9e4d46c,0x10ff,
    0x275fe97839346bfed9c7f613cc3ff718d46c,0x1ffff0fffff7fffffffffffffff0ffff7fffffffffffffffff0fffffffffffff0,0x10fffffffffffffffff,0x425086177aab75312ba925512af9ca0da06c,0x10ffffffffffffff0fff,0x6f1c3ce988d9d984312db900bb772b88a06c,0x10ffffffffffff0fffffffffff,0x6f182453863a30ce083bb90b4d5baf88a06c,0x10ffffffffffff,0x6738ee7701479343071225a24006b620a06c,0x10f,0x6cba7db861d9c2c5a43f8d3cdfc1b788a06c,0x10fffffffffffffffffffffff0,0x403410f2c1015ca3f721d6be6518d709a06c,0x10f,0x64341f73fe5ac6eedb6f9d6786d75d64a06c,
    0x10ff6ffffffffff0f,0x6ee6205c38df2cdd6f1332854c20a288a06c,0x10ffff05f0506fffff,0x95b4836d249370db71d8f415a469ef7ef86c,0x1fff055f7f7ffffffff05ff7ff5fffffffffffffff0f7ff7fffffffffffffff05,0x10ffffffffffffff,0x692faec908d2a44f32e79e190e25eb35186c,0x10ffffff7f,0x509dc9c1b8eaa4fe5a6abb190e25eb35186c,0x100,0x5094f2618ad0da33644e8cad702062a5086c,0x10,0x50a32e35bc07f671b1fbfe3f7c058b90086c,0x10,0x5eb365a58eb3f76e0b7b4473c29ed490086c,0x10,
    0x6cc516cb8b24de1d21135df768de6c22c86c,0x10,0x6cbaac942a6b043ef52050eaa506541ec86c,0x10,0x6cc24fcdd989d8f2accff7cd2e259b55886c,0x10,0x6f182453863a30c9d89c91f7b8aa4778486c,0x10,0x6f1a35dd34c41b6f462d26b6ee8a759b086c,0x10,0x6cc24fcdd989d8f2a4019ba11efe2555886c,0x10,0x693f4e1cb4fadfee5b88e038cda9ebbdc86c,0x10,0x5eb17cd303d9a2a7722758166f2e2555886c,0x10,
    0x799d962c0e636a66cd87d4eaa506541ec86c,0x10,0x4860eb4328212fca17e76848aaf0802a886c,0x10,0x7d257f190cad2da7163aa5f87c24696b086c,0x10,0x4f6e5b97fd72167e90dd04bbbbe2ad35886c,0x10,0x5ff5f15a932ba022c2bed0a163b61420886c,0x10ff5fffffffffffffff0,0x864b1c60736b7559c4555fbb5822ab15186c])
  decide +kernel

private def roots_1 : List Node :=
  [⟨[37,70,120,3968],2167,4095,37,[3,3,4,5],[2]⟩,
    ⟨[69,2054,120,3968],3175,4095,69,[3,3,4,5],[]⟩,
    ⟨[1029,2054,120,3968],3655,4095,1029,[3,3,4,5],[2]⟩,
    ⟨[7,2116,120,3968],3174,4095,7,[3,3,4,5],[]⟩,
    ⟨[35,2116,120,3968],3190,4095,35,[3,3,4,5],[]⟩,
    ⟨[38,2116,120,3968],3191,4094,38,[3,3,4,5],[]⟩,
    ⟨[67,2116,120,3968],3174,4095,67,[3,3,4,5],[]⟩,
    ⟨[1027,2116,120,3968],3686,4095,1027,[3,3,4,5],[]⟩,
    ⟨[1030,2116,120,3968],3687,4094,1030,[3,3,4,5],[]⟩,
    ⟨[1058,2116,120,3968],3703,4094,1058,[3,3,4,5],[2]⟩,
    ⟨[1060,2116,120,3968],3702,4092,1060,[3,3,4,5],[2]⟩,
    ⟨[1090,2116,120,3968],3687,4094,1090,[3,3,4,5],[2]⟩,
    ⟨[2051,2116,120,3968],3174,4095,2051,[3,3,4,5],[]⟩,
    ⟨[2082,2116,120,3968],3191,4094,2082,[3,3,4,5],[2]⟩,
    ⟨[11,76,2160,3968],3182,4095,11,[3,3,4,5],[]⟩,
    ⟨[35,76,2160,3968],3194,4095,35,[3,3,4,5],[2]⟩,
    ⟨[42,76,2160,3968],3199,4094,42,[3,3,4,5],[2]⟩,
    ⟨[67,76,2160,3968],3178,4095,67,[3,3,4,5],[2]⟩,
    ⟨[11,1036,2160,3968],3662,4095,11,[3,3,4,5],[]⟩,
    ⟨[67,1036,2160,3968],3690,4095,67,[3,3,4,5],[]⟩,
    ⟨[74,1036,2160,3968],3695,4094,74,[3,3,4,5],[]⟩,
    ⟨[515,1036,2160,3968],3914,4095,515,[3,3,4,5],[2]⟩,
    ⟨[522,1036,2160,3968],3919,4094,522,[3,3,4,5],[2]⟩,
    ⟨[1027,1036,2160,3968],3658,4095,1027,[3,3,4,5],[2]⟩,
    ⟨[7,1096,2160,3968],3692,4095,7,[3,3,4,5],[]⟩,
    ⟨[14,1096,2160,3968],3693,4094,14,[3,3,4,5],[]⟩,
    ⟨[38,1096,2160,3968],3709,4094,38,[3,3,4,5],[]⟩,
    ⟨[44,1096,2160,3968],3710,4092,44,[3,3,4,5],[]⟩,
    ⟨[70,1096,2160,3968],3693,4094,70,[3,3,4,5],[]⟩,
    ⟨[518,1096,2160,3968],3949,4094,518,[3,3,4,5],[]⟩,
    ⟨[524,1096,2160,3968],3950,4092,524,[3,3,4,5],[]⟩,
    ⟨[548,1096,2160,3968],3966,4092,548,[3,3,4,5],[2]⟩,
    ⟨[552,1096,2160,3968],3964,4088,552,[3,3,4,5],[2]⟩,
    ⟨[580,1096,2160,3968],3950,4092,580,[3,3,4,5],[2]⟩,
    ⟨[1030,1096,2160,3968],3693,4094,1030,[3,3,4,5],[]⟩,
    ⟨[1060,1096,2160,3968],3710,4092,1060,[3,3,4,5],[2]⟩,
    ⟨[11,2060,2160,3968],3150,4095,11,[3,3,4,5],[]⟩,
    ⟨[67,2060,2160,3968],3178,4095,67,[3,3,4,5],[]⟩,
    ⟨[74,2060,2160,3968],3183,4094,74,[3,3,4,5],[]⟩,
    ⟨[1027,2060,2160,3968],3658,4095,1027,[3,3,4,5],[]⟩,
    ⟨[1034,2060,2160,3968],3663,4094,1034,[3,3,4,5],[]⟩,
    ⟨[1090,2060,2160,3968],3691,4094,1090,[3,3,4,5],[]⟩,
    ⟨[1096,2060,2160,3968],3694,4092,1096,[3,3,4,5],[]⟩,
    ⟨[2051,2060,2160,3968],3146,4095,2051,[3,3,4,5],[2]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem roots_eq_1 : advance (some 3) [5,4,3,3] start = roots_1 := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked_1 : ∀ q ∈ advance (some 3) [5,4,3,3] start, Solves [3,3,3,3] q := by
  rw [roots_eq_1]
  intro q hq
  simp only [roots_1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_1_0
  · exact check_1_1
  · exact check_1_2
  · exact check_1_3
  · exact check_1_4
  · exact check_1_5
  · exact check_1_6
  · exact check_1_7
  · exact check_1_8
  · exact check_1_9
  · exact check_1_10
  · exact check_1_11
  · exact check_1_12
  · exact check_1_13
  · exact check_1_14
  · exact check_1_15
  · exact check_1_16
  · exact check_1_17
  · exact check_1_18
  · exact check_1_19
  · exact check_1_20
  · exact check_1_21
  · exact check_1_22
  · exact check_1_23
  · exact check_1_24
  · exact check_1_25
  · exact check_1_26
  · exact check_1_27
  · exact check_1_28
  · exact check_1_29
  · exact check_1_30
  · exact check_1_31
  · exact check_1_32
  · exact check_1_33
  · exact check_1_34
  · exact check_1_35
  · exact check_1_36
  · exact check_1_37
  · exact check_1_38
  · exact check_1_39
  · exact check_1_40
  · exact check_1_41
  · exact check_1_42
  · exact check_1_43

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
      List.ofFn ((fun i => (col R i).card) ∘ p) = [5,4,3,3,3,3,3,3]) :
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
  have hprofile : (words B).map countBits = [5,4,3,3,3,3,3,3] := by
    rw [words, List.map_ofFn]
    change List.ofFn (fun i => countBits (encode (B i))) = _
    simp only [countBits_encode]
    have hsorted : Antitone ((fun i => (col R i).card) ∘ p.2) := by
      intro a b hab
      rcases lt_or_eq_of_le hab with hlt | rfl
      · simpa [B, rename] using hs a b hlt
      · rfl
    simpa [B, rename, Function.comp_def] using hprofile p.2 hsorted
  have hprod := pass_replay_profile hw hc hprofile checked_1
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro R h hs
  obtain ⟨hc, hz, hl, _, hn⟩ := h
  exact E19PentadMatrix.solve R hc hz hl hn hs
