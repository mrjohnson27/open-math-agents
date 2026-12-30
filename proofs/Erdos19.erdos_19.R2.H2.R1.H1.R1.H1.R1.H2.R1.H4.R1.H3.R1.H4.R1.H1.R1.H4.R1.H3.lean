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
private theorem check_2_0 : Solves [3,3,3,3] ⟨[2084,71,120,3968],3190,4095,2084,[3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1024226f2fff004454fffffff0450ff6fffffff0ff04ff6fffff00224552422f0,0x1f0fffffff0fffffff0fffff0fffff0fffff00ffffff0fffff0f6fffffff0ffff,0x100ffffff0fffff0fffff0fffffff,0xbc189cc1a6bc677e038fbf2f213828110,0x10,0xbc4ef49b36f139d0c7626fbba9f2c8110,0x10,0xbc4ef553de8d2f43be2cbf2f42fda4110,0x10,0xbc189c0665530f3b26a56fbd50d348110,0x10,0xbc189cd1418cb85d684fbf392c40a4110,0x10,0xb946b6b9df1b33031edcbf2f213828110,0x10fffffff0524220,0xbba324b42bb4329ef56c3a3cf27ba3110])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_1 : Solves [3,3,3,3] ⟨[1096,15,2160,3968],3692,4095,1096,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x16450fff045fff00ff6ff0ff04fff66fffffff004546450ffff6f0044554454f0,0x1f0ff6fffff7fffffff0fffffffffff0ffffff0446f6fff046ff4fffff0044545,0x1ff0fffffff0fffffffffff0fffff0fffff0ffffffff00ffffffffff0ffffffff,0x10fffff,0x143b4fa3faed29a6190443fee509c8a08c,0x100ffffffffff0fffff0ffffffff0fffff,0x13e66bd4b4e0e3446dc56e33e4ab98808c,0x10,0x983a2782ec711860874dfaf592f2c808c,0x10,0xdda8f6ced3f6151a8f34f77f26e9e408c,0x10,0x13e6726afeb6ec4cc3b0fb4ada1aef808c,0x10,0x13e67269ffd9a3c98bbfb364b005de408c,0x10,
    0xe2c0727cbdc605d2052b233e4ab98808c,0x10ffffffffffff05ffffffffffff04445450,0x140f22c2c6fcb161974e9377d6d122308c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_2 : Solves [3,3,3,3] ⟨[41,78,2160,3968],3197,4095,41,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_3 : Solves [3,3,3,3] ⟨[1033,78,2160,3968],3693,4095,1033,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x144445fff56fff600000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_4 : Solves [3,3,3,3] ⟨[1057,78,2160,3968],3705,4095,1057,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x144445546ffff000555ff56ffffff60f0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_5 : Solves [3,3,3,3] ⟨[1064,78,2160,3968],3709,4094,1064,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f040fff555444fff0000044055555ff00f555ffff0f0f5555fffff000f000000,0x1ffffff066ffff0f6fffff0f66ffffffff0000455544ffffffff0fffffffffff0,0x10ffffffff0fffff7ffffffff0ffffffffff0fffff055ff6fffff0fff66ff,0x11d16295df4c00e2b5731d5714c009988c,0x10fff,0xf93698aea889426cb78efc16482d5988c,0x10ffffffff0fffffffffff0fffff0ffffff0fffffffff000fff,0xdffc063f3d8a5bab35d1323c426fd308c,0x1f0ff0f66ffffff00f66fffffff0ff04f66ffffffff00400400ffffffff0fffff,0x10ffffffff066ffff04ffff00ff04ff00400fff66fffffff0ff04fff66fffffff,0x11fa1e945cf4b02333d9c831015b82108c,0x10ffffffff04f,0xdffc6f84842016c30da43f367e2cfa08c,0x10450ffff0450ff0450450f,0xb91ce5810eecc7eebf62d65119035408c,0x1045,
    0xbea9a3fe4121cbe9f5997e7f17455408c,0x1ffffffffffff0fff0ffffffffffff0ffffff6fffff0f0f000f04444445545546,0x1ffffff0ff0fffffffff0ffff6ffff7ffffffff0ffffffff0fffffffff0fff66f,0x10ffffffff0ffff7ffffffff0f,0xb916b8f6fd4c36ee7856de9b4e795c28c,0x10f0fffffff,0x13e9b0de68d6d9e1ec660a6962ef07c28c,0x10fffff,0xd7d8ce715f7f2a05fb186ba7690e1c28c,0x1fffff66ffffff7fffff0fffff0ff66fff0fff66fffff000ffffffffffff0ffff,0x10fffff0ffffff0fffffffff000,0x11d162b7e925e9e9615b22ef21f6ba108c,0x1ffffffff066ffffff0ffffffffff0fffff0ffffffff00fffffffff0666ffffff,0x100,0xfc348fa8f630940801ada5e717260c08c,0x10,
    0x79ab4c626adfafc38b9275c771ad4c08c,0x10,0x9ac927335d725db0bf9f3bba895f6808c,0x10,0x76ade45025e7ce60e9d65570f54f5408c,0x10,0x9aff308e10e65b63bf9778bdce576808c,0x10fff7ffffff0fffffffffff0fffff00,0x76ade47e673e28a8c8608770f5909648c,0x10ffffff0,0x76731ebb67d67d34e30f47ea913e9648c,0x10ffffff0fffffff0ffff0ffffffffff0fffffffff,0x9aff30e200da17df77a005bdceba9988c,0x1004000000440fffffff0ffffffffff0f,0x97c20b1af61ac2d436f91b2345aaecc8c,0x10f0fffffffff0ff66fffffffffff0fffff0f0444f6ff6fffff0ff04f6ff4ffff,
    0x10f0,0x7672ae5fa4019db6c8e49b2330d89648c,0x10fffffffff0f0000fffffffffff0ffff6fff7ffffffff0ffffffffffff0fffff,0x1fffff0ffffffffffff0ffffffffffff0fffffffff0ffffffffff0fffffffffff,0x10ffffffff0fff7fff,0xb91ae028e282bbe4079e397e51dafa08c,0x100fffffffffff0fffffffff0ffffffffff0fffffffff06fffff,0x11d16ee3eda5fa9011851c937005be808c,0x10,0x11d161b94e06bb437b18c243a35aad408c,0x10,0x11d16ee3edc7b14494e78b3356277cc08c,0x10,0xf936f3cd48830bf10b72b4c8924fcc08c,0x10,0x9ac9ab4ee4d4581bd894562624214c08c,
    0x10,0xcf8e164a611b6754465be315fff46808c,0x100,0x76adf69862fc82bfbec1058f5e055408c,0x100,0x8ce5e4818ae45fef4f39f2bc7ba46808c,0x10,0x94fffe37aae41950ec3a91356277cc08c,0x10f0f4f0,0x97c1b3a1d9fcb9db046fdb2417815988c,0x10fffffffffffffff0ff4fffff,0x8ce5e454af74def152a2adbc7c079988c,0x10ffffffffffff0f4f,0x9801db324b98ed125681b5bc7c079988c,0x10040,0x97c1fb3b259b60febac99b2345aaecc8c,
    0x10ffffffffffff0ff4ffff,0x950005a7722aa3c6efba913562fcecc8c,0x1f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_6 : Solves [3,3,3,3] ⟨[1089,78,2160,3968],3689,4095,1089,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fff0fffffffff0ff6fffff0ff0000005556500ffff6f0f000ff5fff600000000,0x1f0fffffff0ffff0f5ffffffffffff0ffffff0fffffffff0fff0ffffff0f6ff0f,0x10fffff,0xa35633f3f19b4bde764805bdcebad138c,0x10f0f5f0f,0x9839c3d8ed519d298bdd9b2417819138c,0x10fffffffffffffff0ff5fffff,0x8ce62e445aba90d2e7d3adbc7c07d138c,0x1000f0000000f,0x13e9d14f2547656f39352d70c96baecc8c,0x1000f0f6ffff00f6fffff0f0ff6ffffff,0x13e66c51efa71d88f88b70989e91c1988c,0x10f0,0xfc356b1b21e32cf2e284730af4111988c,0x1f0ffffffffffff0fffff0ffffff0ffffffffff0000ff6fffff0f0ffff6ffffff,0x10f00ff0ffffff0ffffffffff06ffffff,
    0x13e672e769264e3d6e1e9570d68915988c,0x10ffffffffff0fff7ffffffffff0fffffff,0x13e672e76c9db1dcd4b28c27d18bf1988c,0x100550ffffffffffff0fffffffff,0x13e65fb96feb97b608c7921d756a8d308c,0x100,0x13e660d158e451a49f1d507b0f3135408c,0x10,0xb98d35951f663429e4b486ffe95fd808c,0x1050,0x13e9c3fa8eb1af95ef526320c6784f808c,0x10ff05ffffffff,0x97f91899740c86b1f9b60d6722aae808c,0x10f0555ffffffff,0x983944c1469709b6a46dd4daca899308c,0x10f0ffffffffff,
    0xe2bf51699d3b518595d015c22740e108c,0x10,0x13e65d78fb4a24b891dc0a7827b52a108c,0x10f0ffffffffffff,0xd81a0ee46d03107a3dd788268f87e108c,0x10fffffffffffff,0xd7e3bddc18f10ae9d63b88eaf879e108c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_7 : Solves [3,3,3,3] ⟨[2057,78,2160,3968],3181,4095,2057,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100066fffff67ffffff70f00055ff56fff600000,0xdc8546682c710c97efcfa1dc4f2a1808c,0x1ffffff0ffff05ffffffffffff0f6ff66fffff0ff000005555555666557ffffff,0x10ffff0fffffffff0f666fff7f,0xbde7828a427cef7535622aedca4a1138c,0x10fff,0xbde6afe04686edb804c5f67a543c1138c,0x1ff0fffffffffff0ffffffffff0ffff0f55f5fff6ffff7ffffffff0ffffffff0f,0x10f7fffff,0x9d821ec7a6bcf3e612a99d2c98979138c,0x10,0xdf6e4834bfd184dc97a8c10cf31ed138c,0x10ffffff0ff,0xbe2e5924e90fd9eb757c1f0ab4379138c,0x10ffff,0xdf785cdd74838d2c004265f439aed138c,
    0x10050ff,0xfb25c3684d3cae89a2248d84f6108138c,0x10fffffffffff0ff5fff,0xfb43ca761bf672f51c7b5814e13b5138c,0x1566655ffffffffff0f050ffff66fffff00f06f66ff00fff66ffff0f000005fff,0x100fffffffff066fffffff0ffffffffff07ffff0fffffffff000,0xdfc11feaa058627d84a1c25258765408c,0x10,0xdce1e3ac7d04a94f9b68c11e5be59c08c,0x10,0x100a5834589539a84750f80c18dfd9408c,0x10,0xe0640f63bc1dd8481bbf54e0563be808c,0x10,0xdf3c395ffb3857b14052a00df46fe808c,0x10,
    0x11f57e351da5f6df0e8a09199f0f39408c,0x10fff7ffffffff0fffffffffffff0ffffff0ff0,0xdf3c39890987e868678f2b0df4d31988c,0x10ffffffff0,0xdcc0155378d4ce4e8acc24b597d31988c,0x10fffffffffff0fffffffffff0ffff0f05ffffffffffff0fffffffff,0xdfa9b3e5b1d89ca6a928541e5c6abcc8c,0x100ffff77fffff0fff77ffff000fff,0x1017dc31e5301d468019969b0ad20ac08c,0x10,0xdfae825ec51439797bbccd3d3a2c1c08c,0x10,0xdfae824f45bc54c3f1c06a6da5b2e808c,0x10777,0x10102652e06c9ae978b0bab3d3a2c1c08c,0x100,
    0xe0250190a0ab35ed8c93d52f6ec81c08c,0x10,0xe06064aab89ce111bba38b5fda4ee808c,0x10,0xbeda26139c7ec25c1c36410d48986c08c,0x1077,0x10178fcef9a0356f2afb21b5fda4ee808c,0x10,0xdf7cafa49ad247e1b130950278ce9808c,0x10fffff0,0x1010261f586e8bb97e542b4ef10cfe108c,0x10,0x100cc0e1c9bf607753996942fe043e108c,0x10ffff,0x101025bd120978cacba9c48ef10cfe108c,0x10fff0,
    0x100d61018e083fa23bc03d9dc5c803a08c,0x10,0x143aa5aa303ce0bbfc80b42f2d708fa08c,0x10ff,0x143740a179fdcf07de2be6ddc5c803a08c,0x10ffffffffff0fffffffffffff0fffff00f0f,0xdf426d90869a63aaa3f0c4e0569f1988c,0x10fffffffffffff0f,0xbe2a28e898c7f8e7afba8b2b3c8f1988c,0x10f000fff6fff7000000ff,0xdde8c5507ff1b3ff4293375cde7b3808c,0x100ffffff7,0x10116975d6158e05fa75f44d5079a4c08c,0x1000006666667766,0xdde8272d5cd4d2fabfc1122528fe2988c,0x10ffff0fffff7ffffff0ff,
    0xbf1ac250be6bf3167ccd605cea3b5988c,0x10ffffff0fffffffffff,0x10116974ced81af66c9cd4affe44b5988c,0x10000ffff,0xdcbda4c2247294397cbeb4f77cfc2648c,0x10ff0ffffffff0ff7ffff0f,0x10110626c08cf3ed8d01e26f5fcbb9648c,0x10ffff,0x1445e6560ead58099b9809f99f134d648c,0x10fff0ff,0x101b6bfc85917a7822b83d9dc5c82d648c,0x10,0x1446a5cd705270af98f0b42f2d70b9648c,0x100000ff,0xdd8527c1c17f7e45e381122528fe2988c,0x10ffff0fffff7ffffff0ff,
    0xbf1b5860b550fbbcf11d93799e3b5988c,0x1060ffffffffff,0xfba1cd36db9e292b346b35d68b17d988c,0x100006ffffffff,0xdda2e23a4c0018a6029d27293fe45008c,0x10f0,0xdda2d0ac751a00556d0262f3c0d73808c,0x100ff7fffff,0x9d82179a2be04ed2fba8a542e609d308c,0x10f0f7fff,0xdd679de6a599b17dd321ed645b12a108c,0x10,0x9d8224c39ccfb3cd1fd66b7ad002a108c,0x10f0fff7fffff,0x7c2e33304cf4c528945042d8c8807a08c,0x100ff7fff,
    0xe02536a85e1fc038e6d89205a7028008c,0x10,0xdfae8137844e9c785b9f47a0e73fac08c,0x10,0x1445c1a1baca87244aedb6408f22c8008c,0x10,0xdfaeaa9b1957e1e710ece48fd664a808c,0x10,0x101114cf6f638e5f6335c5430825ad408c,0x107,0x1010265349779ead64abb748fd664a808c,0x10,0x144259d9f8623d829d97c2430825ad408c,0x10ff0,0xdda2e5c16c1397cdaf26646252b1a108c,0x10ffffff,
    0xdfae81830bb0c7f954d5b4c066f6a108c,0x10f0fffff,0x11f81e48e6db1fef84621ed645b12a108c,0x10,0xe000f7af1140ac7045d66b7ad002a108c,0x10fffff,0xbe91e1fc7fb452d15abb748fd6c2a108c,0x1ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_8 : Solves [3,3,3,3] ⟨[73,1038,2160,3968],3693,4095,73,[3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x100])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_9 : Solves [3,3,3,3] ⟨[577,1038,2160,3968],3945,4095,577,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x144445450f00055555f0f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_10 : Solves [3,3,3,3] ⟨[584,1038,2160,3968],3949,4094,584,[3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1f0ff0022442255524422ff22ffffffff05555555ff0ff0fff0fff022f0f02ff0,0x1ffffffffffff0ffffffff0ffffffffffff05ffffff0ffffffffff0ffff0f0ff0,0x10ffffffffff0,0xd819a6799a4b788b2867e798b8b74991c,0x1fff0fffffffff0ffff0fff0ffffff0f0ff0fff0ff00006fffffffffffffff0ff,0x1fffffffffff0fffffff0fff04ff0ff0ff04ff00fffffffffffffff0fffffffff,0x1ff00f000024444454554ff0450fffffff04fffffff0ff04ff00fffffffffff04,0x16fffff0fff0ffff66ffffffffffff0f66ffffff0666f6fffff0ff66fffffffff,0x1f0ff0fff0ff0000fffffffffffffff0ffff66ffffffffff0ffffffffffff0ff6,0x1fffffffffffffff0ffffffff0ffffffffffffff066ffffffffff0fff0ffffff0,0x1ffffff0ffffffff0fffffffffffff06fffff0ffffffff0ff0ffff00f0ff0000f,0x100ffffffffff,0x13e9cfabab1ed34bee6843a26c4c2e011c,0x10,0x7ef8ae9daebf74a3fb95c6bff7322011c,0x10,
    0x162f727161e5f858b06ca704e4f0d1811c,0x10,0xa354fe0c24544d969e8db60202b2c811c,0x10,0x162f89932a39d18221f86b74a3d295811c,0x10,0x9838fa7fe0521e809eeee90d37095811c,0x10,0x9b013ebd000fe2df591be59bf8994411c,0x10,0x162f8891bdac7dbfcf8329c0cc96d5811c,0x10,0xf96db31fa8745f71556db49557994411c,0x10,0x9b0058c27a9154ee987397fd37095811c,0x10ffffffff0fffffffff0fffffffff0ffffff0,
    0xf96db31fa7af8a767d9d9c3357da8651c,0x10ffffff0ffffffffffffffff0ffffffffffffffff0fffffffffff0,0xdda764711f15a84d7de978e204e48651c,0x12ffffffffffffff06ff4ffffffffffff0222f0fff0fff02422005fffffffffff,0x1ffff0ffffffffffffffff0ff66fffffffff0fffffffff0fffffff024422ff6ff,0x10ff,0xfc34b47b9b34438bc396c89c71e48651c,0x1fffffffffffff0f6ffffffffff0ffffffffff0fffffffffffffff0ffffffffff,0x1ff0fff0fff0ff0ff00000fffffffffffffffffff0ffffffffffffffffff0ffff,0x1ffffffff0ffffffffff0fffffff0fffffff0fffffff0fffffff0fff0ffff0fff,0x10fffffffffffff0ffffffffffffff0ffffffffffff0ffffffffff0ff,0xd819b80a3e2b0a6ea9881409ef61ea11c,0x10fffff0fffffffffffffffff0fffffffffffffffff0ffffffffffffff0f,0xf119de99e7d508e038e14550c097d111c,0x100fffffffffffffffffff0fffffffffff,0x11fa45982eb21ac761610d6a854aaa011c,
    0x10,0xf9386cdffb978f32b4d921b9a1d8a011c,0x10,0x9acae63244ff33a8461c7f038a722011c,0x10,0x9a5378e046124ed8f7527d25a4e9a011c,0x10,0xfb4b5d984591030d74dd627609e9a011c,0x10,0x11d173b0f4159096a06b80cb42541d811c,0x10,0x11a504045502b6d030e4c0bc646f9d811c,0x10,0x95007130d6b60e97dd6e611e33e34411c,0x10,0xcf547ab550873f36eb983a00b32e5811c,
    0x10000,0x111fa979d7a56857fbe91b3bcf83a5811c,0x100,0x11d1710a3fadfc2fed30a052fc2474411c,0x100,0x11a5002d38475916257feacec2541d811c,0x10,0x11d183249cf0b0676ae1e3a7db32e5811c,0x10f0f044020,0x13e9b77da8b9e44a5ff778f5fb075ff11c,0x1ffffffffffffff04fffffffffffffffff0ffffffffffffff04fffffffffffff0,0x10fffffffffffffff0444fff,0x76e5df8fdafaae75e3dd39562ab3ea11c,0x10ffffffffffffffffffff0ffffffffffffffffffff0ff,0xf9375b4f86538501d80dabfd4d7bc311c,0x10ffffffffffffffffffffff05fffffffffffffffffff0244225222fff0524220])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_11 : Solves [3,3,3,3] ⟨[2057,1038,2160,3968],3661,4095,2057,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f0ff0fffffff6f0fff0555555556655660f0006ff6ff60f00005555665600000,0x1ff0ffff05fffffffffffffff0fffff0fffff0f6ffff66ffffff0fffff0ffff6f,0x10ffffffffff0ffffffffffffffff0f66ffffff,0xbe4b15009a347c873a325640e6a80141c,0x10fff,0x1204aa773d70e4ba1e442cea376ff0141c,0x10ffffffff0ffffffffffff0f05f5f56fffff0ffffffff0ff,0xfbfdf121d69ddf77b79b525451138141c,0x10ffffffffffffffff0ffffffffffffffffff0ffffff7fffffffff0fffff0ffff,0xbdf85e2bfd1eef6695d9bcd42ddc0141c,0x10ffff0ff,0x9dc6f64771286dc1adf3650e9e8d8141c,0x10ffffffffffff,0x9d83126051a12325a569e06c47708141c,0x10,0x9dc68cd31f530efc854948f362e0c141c,
    0x10fffffffffffffffffff0ff5fffffffffff066ff,0xfbe623bd8593f76eb7fe6e0af91d4141c,0x1ff6ffffffffff06ff66f6ff0ff0ff0ff66ff60ff0f0f0056fffffffffffff0ff,0x10560ffffff0ff0fff0ff05006fffff66,0xdcb157d44e2a3188f69cbfb241687011c,0x1007fffffffffffffff06fffff0fffffff0fff0f0f0055566556,0xbf0300384252ac66b507643c03faf011c,0x10,0xbec6ee99ccb2f1fd710884f45f913011c,0x10,0xbf07f0ef646dda6c2382661179a38411c,0x10,0x1441b7009bf701936b3063c6d79a38411c,0x10,0xbaaf67fa5e37a47203dc151ba98ed811c,0x10,
    0x9db3ab43bbc46c79f0d4cd67aae73011c,0x10,0x7c71d766e19c30284c265a6f475f8411c,0x10,0xbaa1d4059bd94387f3e77031d822d811c,0x10,0xdcfb627831b40d3a95e1c14d0822d811c,0x10,0x12049d3dd2e86184b21dd0e4ba98ed811c,0x10ffff0ffffffffff0ffffffff0,0xdcf2552a5aca6002d3d1364e08860991c,0x10ffffffffff0fffffffff0,0x100d622af3a0773f19024753b0f9d0991c,0x1ffffffffff0ffffffffffffffff0ffffffffffffffff0fffffff0000ffffffff,0x10fffffff0ffffffff,0x101417cd6cd8085ab15fe12bf9b438311c,
    0x10fffff0ffffff7fff,0xbf57573950a210361756581802643011c,0x10ffff,0xbf57571a05bc39d7251ee61802643011c,0x1ffffffffff0f77fffff0ff77fffffffff0f000fffffffffffff0fffffffffff0,0x100ffffff77fffffffffff0ff77ffffff0fff77,0x101a98cfdd0727d236baeae92c7d2f011c,0x10,0xdf81c1dedd84c993ed947d23d5913011c,0x10,0x1018c567c20ff936b4d88706202638411c,0x10,0x1437d6db32ff1a58cd3bcee9b82638411c,0x10,0x101b7fd2f32d5137f4172bbf21c8ed811c,0x10,
    0x101b9371c38741934b7ebfc1333a73011c,0x10,0x101bdbfd518af8a4a1bf71523a122d811c,0x1077,0x101c2a64f4fca8ddea689382202638411c,0x10,0x143825daf131ee92411e751f382638411c,0x10,0x101417cd6ad46bdfaa2a412321c8ed811c,0x100,0x101330323bac93b587cfabe92c7d2f011c,0x10,0x1017d1d2403528d1e0b7c8718cd9c4411c,0x10,0x14424e47efd8ed48c48dc13e18d9c4411c,0x10,
    0x1001935b0a02284d9b84ce59a1737d811c,0x10,0x14433b5e916918e891cee171ad2503011c,0x10,0x100199f059e4468dbc2c023db3fcbd811c,0x10,0xbed5546f56693b865ceb87ba98325c11c,0x107,0x1017cb3cecfca46430a6687da1737d811c,0x10,0x14424e5f562d3a2ecb3a150ead2503011c,0x10,0x1017d1ddf325e93456ca19ffb3fcbd811c,0x10,0x1018bec5b3cf3ba8dabcc104e98548811c,0x10fffffffffff0,
    0x100b877c21d134d23376b5be70180d111c,0x10,0x101b996cfb39fd5dbd9c27d2adc29d111c,0x10ffffff,0x100db07a5600c4333e48f32bb0180d111c,0x10ffffffffff0fffffff7ffffffffffff0ffffffffff06,0x101f47fa3f326b0df56971e83af9d0991c,0x10ffffffffffffffff0ffffffffff,0x9aecaac05b39063832319d2844ef0991c,0x10f,0x9aecac36dec09b29a43cb561d8860991c,0x10fffffffffffffffffffff0f,0xdd1d2c15603bb05212405a4adb5d0991c,0x10fffffff0fffffffffffff0,0xdffd3a7b552c7ac6b95866aca9430991c,0x10fff,
    0xbecbdd33b0c30ec81501ae94aa830991c,0x10f00066666667767767000000fffffffffffffff0ff,0x11f5928b19845f46b27dc080cdf78c811c,0x1007ffffffff7,0x9cc76b0f0c3be78a2db8fc6c3dc1c811c,0x10ff0ffffffffff7f0fff066666666777766,0xbb5e3c8e063c68a1b81a19af70334991c,0x10ffff0ffffffff7ffffff0ffffffffff,0x9cd5c0084d5a7065d62cc04fdccd4991c,0x10f06fffffffffffffff,0xdcb62ced399825a84a7c6f4cdc334991c,0x10ffffff0ffffffffff,0x1008c57e15e84e21cbdbdb56adccd4991c,0x10ff0ff0fffffff,0x11f59e7966c4650678d19d0b3f7338651c,0x10ff0f7ffffffff0ffff7ffff0ffffffffff,
    0x101121a22290cb9081664cffef75d8651c,0x10ffffff,0x11f9d4ac7dfb158fa32714fa73260c651c,0x10ff06ff,0x11f5904625a0384cc190713e6f7338651c,0x10fff0ffffffffff,0x101424ef4fa6998fd301cf2050984c651c,0x10,0x1010bff2258c7832f6671b7735dad8651c,0x10f0ffffff7f0ff0ffff,0x1200e78f9d381eed4fad653f936334991c,0x10ffff0ffffff,0x9d467f321728e287f6fc6c6db9cd4991c,0x10f06fff67ffffffff0ffffffffffffff,0x11f5904625a0b0d25ce392a74cd334991c,0x10ffff,
    0xfb4174e88c1c068362249884ab568991c,0x10ffff0f,0x100fdf04a704eec3c373c3848b9cd4991c,0x10f0f00ffffffffffff,0xf57fa184e665c5e459f8dd39bb1fc311c,0x10f0fffff7,0x9cc628633b4b49fae48372c21ecdc311c,0x10,0x9d0107a47d4db943110ee01edecdc311c,0x10fffff0ffffffffffffffffff0fffffff,0x1442bf2a0a012be32b7cdc76b29256a11c,0x10ffffffff0ffffff,0xdc7c4b54b49093f2d8d0bdcc76f99111c,0x100ffff,0x11f1c30cd983b8ce936963732978d0011c,0x10,
    0x1200106f3b4bd0ce8be913728ab007011c,0x10,0x9cc77e20b64c74a07a78628f1eae7011c,0x10,0x11f1e3f656993fd8fd2f471bab4019811c,0x10,0x9c9b0e457de21dabcbe190c94f389811c,0x10,0x7bf3642a1ac4b03d15da09bf9e7ac411c,0x10,0x1204e4f7dad255ef91160e74435019811c,0x10,0xdf7e803ae15fe48268d5cf3aef389811c,0x100,0xbde49ff3721fffc895a056cdd0840011c,0x10,
    0xbe91e22ae903aea056e4628f1eae7011c,0x10,0x9c912e517329cb6c1d8016ffdeae7011c,0x10,0xbe91e226068413ed9231cc7ee2709811c,0x10,0x10139aae78ab2f0d430a42122f566c411c,0x10,0xbde512b516ea2b3352286a1e6e449811c,0x10,0x1010ca5f9f5bd7a516b75c74b28e6c411c,0x10,0xbde512b516f93d048f369c2366449811c,0x10ffffffffffffff07,0x11f2282c07fcfe2ef0e392dce80289111c,0x10,
    0x10095fb8fe83f00cf5a8d90c94f969111c,0x1f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_12 : Solves [3,3,3,3] ⟨[35,1100,2160,3968],3706,4095,35,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x14])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_13 : Solves [3,3,3,3] ⟨[42,1100,2160,3968],3711,4094,42,[3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x10040020002])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_14 : Solves [3,3,3,3] ⟨[67,1100,2160,3968],3690,4095,67,[3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x100502000,0x16845d7921dff24bd428fc7ad1bc2d742c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_15 : Solves [3,3,3,3] ⟨[515,1100,2160,3968],3946,4095,515,[3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1005020f0,0x143b503c4ec31be455ff79eb546b336bec,0x14442])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_16 : Solves [3,3,3,3] ⟨[546,1100,2160,3968],3963,4094,546,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100f00006000f0f00f00f05f000,0x143b35e6bb009b07ba59b689106be072ac,0x1ffff0ffffff0ffffffff0555555555f5fffff0ffff0fffffff0555555f55fff0,0x10fff0ffff0ffffff055555555fffff0ffffff0ff,0xe2c0835c6410ca13870eb5c7a2337c3ac,0x1f0400044555544fffffff0fffff0ff0ff0ff0400f545544fffffff0fffffffff,0x1ff6ffff6ffffff0fffffff0444444545fffffffff0ffff04fffffff04ff0ff0f,0x1fffff0fffffffffffffff0ff6ff6ffffffff0ffffff0ff6ffffffffffffff0ff,0x1ff6ffffffff0fffffffff0fffffffff0fffff6f6fffffffffff0f6ffffffffff,0x10fffff0fff66ffffffffff0ffffff0fffffffffffffff0f,0x143b3673350254387be48157a4a31bc3ac,0x10fffffff,0x820044089d1fc11f72f30ffdbf4afc3ac,0x1fffff0fffff6fffffffffff0fffffff0ffffffffffff0ffffffffffffffff0ff,0x10fffffffffff0fffffffff,0xbc1d90cebff412b47b3eb4d56ba6fc3ac,
    0x10f,0xfbfd8945bbe58b0b810ea5ae21e6fc3ac,0x10fffffff0fffffffff0ffffffffff0ffffffffff0fff,0xe5fe00aee9ce6b40d52d03db8e123c3ac,0x10ffffffffff0fff,0xdd71d5cb04f4ff7147e2357d191a3c3ac,0x10ffffff0ff,0xe2bf4df28946c023a4f0f5d5ae71bc3ac,0x10ffff,0xe2f4cdf424aa2a85befd149c18f7bc3ac,0x10fffffffffff0ffffffffffffffff0fffffffffffffffff0fff,0xfbfdf296d3ae4ccfac1d012f711a3c3ac,0x10f,0xbc1df15b93e00a27a1268c683d1a3c3ac,0x1ff0ffffffffffffffff0fffffffffffffffff0f6ffffffffffff0fffffff0fff,0x10ffffffffffffffffff0fffffffffffffff,
    0x9afeb6a6d784403084454182d05fbc3ac,0x10fffffffffffffffffff0,0xdda67f7c302cadc94ca80e371126fc3ac,0x1fffffffff0fffffffffffffff0fffffffffffffff0fffffffff0fffffffffff0,0x10fffffffffffffffff0ffffffffffffffffff0ffffffff,0xfbfd3006c4b11c0c8917e4e2f75a3c3ac,0x10fffffffffffffffffff0,0xdd703709535ed0443eca9c6bddc63c3ac,0x10f040f0ff0400,0x143b4774d5c377223d521deb04676a01ac,0x1fffffff0fff0ffff0fffff0f0f0f00044fffff6ff6fffffffff04fff6f4ffff0,0x100ffffffffffffff0666,0x143b503c3e2a34813590ef23c0193901ac,0x10,0x143b28bc36828a62dacdcc261dc8c901ac,0x10,
    0x143d792f72dad5199814e651134e8ac1ac,0x10,0xdfdbd5aafe18af4d0f30042954ba2c1ac,0x10,0x1681014ff363dbfcf8c9b0dd367012c1ac,0x10,0x1681004e7887ae0774e574de95377b01ac,0x10,0x1681004e78eb585f85645e7ae3655841ac,0x10,0x143d50ae34cf80e5c53b3567ca685dc1ac,0x10,0x1680e6fa641974b277175aff8e4fe841ac,0x10fffffff0ffffffff0ffffffff0ffffff0fffffffffff0ffffffffffffffff0,0x1681004e78f177e00021d246e3696c65ac,0x10fffffffffff0ffffffffffffffff0ffff66fffffffff0ff,
    0x162c106dd489be765df540f78402ac65ac,0x10f,0xdde717f09b8d6067d40d6263e66ac65ac,0x10fff0ffffffff0fff0ffffff04fff,0x1680e6fa641d8f4589f716494e53fc65ac,0x10fffffffffffffffff0ffffffffff0fffffffffffffffff0ffffffff0ff,0x79749c16695e061b164df11441bfc65ac,0x14])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_0 : Solves [3,3,3] ⟨[19,552,1100,2160,3968],3966,4095,19,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_1 : Solves [3,3,3] ⟨[22,552,1100,2160,3968],3967,4094,22,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x12])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_2 : Solves [3,3,3] ⟨[35,552,1100,2160,3968],3966,4095,35,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_3 : Solves [3,3,3] ⟨[38,552,1100,2160,3968],3967,4094,38,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_4 : Solves [3,3,3] ⟨[67,552,1100,2160,3968],3966,4095,67,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x100f0020,0x140f14dd6e6e62e976ca279dda0e14556c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_5 : Solves [3,3,3] ⟨[259,552,1100,2160,3968],4094,4095,259,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x155525522f0ff020])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_6 : Solves [3,3,3] ⟨[274,552,1100,2160,3968],4095,4094,274,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffff0ffffffff0fffffff0ffffff0fffff0ffff0ffff0fff00f0ff0f0f000,0x10ffffffff0ffffffff0fffffffffff05555555f,0xfbfff87efdd5f9664f91c1dc8020c836c,0x10fffffff0fffffffffff0fffffffff0fffffffff0ff,0xfbfea22ca2720d5a36c3489b3af9c836c,0x1ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_7 : Solves [3,3,3] ⟨[276,552,1100,2160,3968],4094,4092,276,[3,3,4,4,5],[3,1]⟩ := by
  apply replay_ok (w := [0x1245552422ff0ff00fff0f02422])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_8 : Solves [3,3,3] ⟨[290,552,1100,2160,3968],4095,4094,290,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffff0ffffffff0fffffff0ffffff0fffff0fffff0ff0fff0ff0ff0f0f0000,0x1000fffff0ffff0fff0fff0fff0f0f00000ffffffffff0ffffffff0ffffffff0f,0x1fffffffff0fffffffffff0ffffff0fffffffffffff055555555ffff0ff05f050,0x10ff,0xfbfebc80726662774cbf57904210c836c,0x10fffffff0fffffffff0ffffffffff0ffffffffff0ff,0xdda907965dcaead3d4f8205b8e11c836c,0x10ffffffffff0fff,0xfbfebc81e1fb26d1597c85fd1919c836c,0x10fffffff0ffffffff0ffffffff0ffffff0fffffffffff0ff,0x1681004e913971575bdb219ee3696c1b6c,0x10fffffffff0ff,0x12090ef6d4b60f86ab2feebea15aac1b6c,0x1ffffffff0ffffffffff0ffffffff0fffffff0fffffffffffff0ffffffffffff0,0x1f0fffffff0fffffff0fffffff0fffff0ffff0fff0fff0fff0f0f00000fff00ff,0x10ffffffffffff0fffffffffff0fffffffffff0ffffffffff0ffffffff0ffffff,
    0x1fffffffffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_9 : Solves [3,3,3] ⟨[292,552,1100,2160,3968],4094,4092,292,[3,3,4,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10004ffff04ff0ff0f04040fffff0fff0fff0ff0000004f040f040f0400004004,0x144445fffffff04fffff0ffffff04ffff0ff0ff0440040fffff0f0f0f0f00])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_10 : Solves [3,3,3] ⟨[515,552,1100,2160,3968],3966,4095,515,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x10ffffffff0fffff0fffffff02ff6f2fffff0ffff6ff6ffffffffff022f0ff020,0x10ffffff0fff6fff6fffff0fffff,0x1681014ff1a5eb204a384589b5572ffe6c,0x10ffff,0xc1a28ee1fe1855c6344afdf31438ffe6c,0x1fffffff06fffffffff0ff0ff0ffff0ffff0fff0f000fffffffffffffff0fffff,0x100ffffffffffffff0fffffff,0x15ffb3ae9c12bf2b4f937316fec296666c,0x10,0xdd7150a67685e44c616c5f394af0ba66c,0x10,0x162c249ece4d70680877c80c0a3902666c,0x10,0xdd718550869f3e79f73327876c51ce66c,0x10,0xdd71d5c5d156beefa3b24992b1557a66c,
    0x10,0xdd718550d9d8ef170f237e9247c1ce66c,0x10,0x162c2a1efdf99a16b2b977c95b3557a66c,0x10ffffffff0ff2fffffffffffff0,0x162c2a1efe00548e4ce7cacddb396bca6c,0x10fffffffffffffffff0f2ffffffffffffffff0ffffffffffffffff0,0xdd73104e48086c3a3424c97db396bca6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_11 : Solves [3,3,3] ⟨[530,552,1100,2160,3968],3967,4094,530,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffff0ff66f6fffffffffff0ff66f6ffffffffff0ffff0fff00f00f0f0f000,0x1ffff0fff66f6fffffffff0ffffffffff0fff66f6ff6fffffffff0ff66f6fffff,0x10fff0ff0f0f0f0000fffff66f6ffffffff0ffffffffffff0fff666f66fffffff,0x1fffffffff066666fffffffff0ffffffff0fffffff0fffffff0fffff0ffff0fff,0x1f66ffffffff0fffffffffffff0ffffffffffffffff0fffffffffffffff0fffff,0x10ffffff0fffff0fffff0fff0fff0fff0ff0f0f0000fffffffffffffffff0ffff,0x1fffffffffff0ffffffffffffff0666fffffffff0ffffffff0ffffffff0ffffff,0x100fffffffffffffffff0fffffffffffffff0ffff,0x1654cc1d21dcf3929987c8cc5a688cb76c,0x10,0x9d55b71dfb667c534e8b9d1e852e8b76c,0x10,0x15ff9ed5ca10e919c79e7cba8b2d78b76c,0x10,0xfbfde85923e2dc084343f5dd2b278b76c,0x10,
    0xdffd15d8ad3831b4c14b49bc01138b76c,0x10,0xe58b8c22d66b9ba20555649702afa776c,0x10,0xfbff8db3812dfdcfcb8fcdd8ff9ba776c,0x100,0xa31fd7409fdc9e12d1a64993da4ca776c,0x100,0x1071a36eda57aae5ee5f25d3ce4697f76c,0x100,0x1071a36eda67121c252652084d0875376c,0x100,0xe5c649bdef41dd2e04d9f70eeae97f76c,0x100,0xdd71596abecd02c986ef90b5ff9ba776c,0x1fffffff0ffffffff0ffffff0ffffff0fffff0fffff0ffff0ff0ff0ff0f0f0000,
    0x1fffffffff0fffffffffffffff0fffffffffffff0660fffffffff0fffffffff0f,0x100ffffffffffffffff0fffffff,0xf9389806693256b7913899931fef4b76c,0x10,0xdd71d2228702acd0399c8ca2312e8b76c,0x10,0x15ff9eed340542f3433a8dcdf06d78b76c,0x10,0xdd7109b23cbfe33ead2880a9d0138b76c,0x10,0xdd71c2045fadd014b5b5296c81138b76c,0x10,0x162c240a8aac19609e4c2af6a6c2fa776c,0x10,0x15ffa69b668d0e2a44ab9986c7f9ba776c,0x100,
    0xdd7311c9e5f93781bf550bf33a74a776c,0x100,0xdd715ae6753988949dd9f9e064697f76c,0x100,0xdd71d5caeb9382db7411f12850875376c,0x100,0xdde7d04571b6e27182cbf90a2ae97f76c,0x100,0xdd73185dccc4b4148e666eaf6c2fa776c,0x10fffffffff0ffffffffff0ffffffff0ffffffffffff0,0xe5c649bdef7b41565e2be9bfeb2ac1b6c,0x10fffffffff0,0x162c0e3c0f3e18d7dc80de20f2b2ac1b6c,0x10fffffffffff0ffffffffffffffffff0ff6,0xc4a8b5d67e414ec28a00fc311882c1b6c,0x10fffffffffffffffff0ffffff,
    0xdd71596af62fa605f70572adeb2ac1b6c,0x10fffffffffffffffff0,0xfbfe419914dac638f926a52d2b2ac1b6c,0x1fffffffffffffff00fffffffff00fffffffff0ffffffffff0ffffffffffffff0,0x1fffffff0fffffffffffffffffff0ffffffffffffffffff0ffffffffffffffff0,0x1fffff0ffffffffffffffffff0ffffffffffffffffff0fffffff00fffffffffff,0x10ffffffffffff,0xdd71596af3f8f80304de90b60020c836c,0x10ffffffffffffffff0,0x1603046a186297a35202c83c771cdc836c,0x10ff,0xfbfebc7c8e24c112f3d0ee7c8020c836c,0x1ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17_12 : Solves [3,3,3] ⟨[532,552,1100,2160,3968],3966,4092,532,[3,3,4,4,5],[3,1]⟩ := by
  apply replay_ok (w := [0x10f02000000002422,0x11f2c9230f53a014735ee7d6050226a96c,0x10f020,0x11d175d706f66c17833434fcaea0b5e56c,0x10ff0f0f0000024226662422,0xfc33e9d99764c79c56be460b89a7bb16c,0x100fffffff0fffffff0ffffff0ffffff0ffffff0fffff0fff0fff0f,0xfbff8db3b8a9b637fec43d6d36a1dc16c,0x10,0x953b57c36cddadea7438063b1f6d1c16c,0x10,0x15ffb3ae9e1ae5bd4ccbb1cec1c331c16c,0x10,0xd7e3107d38432198bd8993a4cb971c16c,0x10,0xdd70b2a6a9e77389efeb0a426d831c16c,
    0x10,0xd7e52f406f2ca530ca2b9dd6a41f3816c,0x10,0x15ffa092c6680853f0b01bb276c0b3816c,0x10fffffffffff06666fffffffff00,0xf9375e3aef209b1c4ea9a8c26c888416c,0x10f,0xfbfd89448ae9f3354c05559b22c88416c,0x10fffffffffff0ff,0xfbfdf29bef68fac722ebb92f71118416c,0x10f,0xbc1df160c90504c6470b60683d118416c,0x10fffffffffff0ff,0x162c106de7e3675e61ced07784027b616c,0x10f,0xdde717efa454d3df0a07c663e667b616c,
    0x100ff,0xfbff8db26b7922549a5ebcfd26a1dc16c,0x10,0xd7e32094df8b61a26ecafaee0f6d1c16c,0x10,0xd7e4ab926761a92e5ff0c0a65c331c16c,0x10,0xf936f4e5f1d46680add8a8f8bb971c16c,0x10,0xfbfd64b17f0f75e1786f01fd6d831c16c,0x10,0x162c2bc4783e142c275311f6ca41f3816c,0x10,0xf9adedef830bb7e90424f8bd6c0b3816c,0x100,0xd85985e1bf1a52aa33662eaa70943816c,
    0x100,0xd859d4dc4b0fb1fcf0ccb59b0fc6e416c,0x100,0x953b47afdf7fd466986f359855e33c16c,0x100,0xd859d4dc4ade459d0e2c67d6e1e91016c,0x100,0xd85a0986c99415ff2e2335da6c0b3816c,0x1000000,0xb101ef97c2a47599a44ec70d5e053156c,0x100,0xdd7098503a3b11b6ee1363262f9c7156c,0x100,0xdd72a6fbc56debd6c5196f5f914c7156c,0x100,0xdd71d2da152251eb45e4cd8e130a5e56c,
    0x100,0x15ffb3ae9e1c2ec843f005744419ace56c,0x10,0x15ffb3ae9e17cf44672eaab20b4eb0e56c,0x10,0xfbfe4a62c3388b68788e4b30c88a7e56c,0x100,0xb955ad70ede906bc34a5c1ec9fb70e56c,0x10,0xb956e8b1f00da1801fec54179bb70e56c,0x100,0xb957bc172f074dbb1a6e2c7cefb8de56c,0x10,0xdd72a6fe643f96a4929870a2cda86e56c,0x10,0xb95826e54a7d2cabc5baa8bae9f4fe56c,
    0x10,0xbc1cb3e78124cecca01aad471c146e56c,0x10,0xbc1ec2930cb5d8552b15aa5a0f146e56c,0x10,0xbc1df160c8e01fd3a57de65b696b2256c,0x100,0xb102c2fd00c010fa2920bfda351f0756c,0x10,0xdd72a6fe644ef8c7c49c124460024756c,0x10,0xb956eae3b60338e6cebb3e02ad9b4756c,0x10,0x15ff9f623d22fc3bac5407b3e900b4756c,0x10,0xbc1de66554cfffec1ff299a9550b4756c,
    0x10,0xfbfeb3b7c15f3dd7d8add83f53936356c,0x10,0xbc1df15e3026cc35700283be957c6356c,0x100,0xfbfff87b6b29097c515ff9ae58629256c,0x10,0x98792b67d4780853bbcedde508edd256c,0x10,0xfbfe38d232caea61653a8ac19e03d256c,0x10,0xfc74d89f669597c6900ebbb1db83d256c,0x10,0x1208ee811873a0389e653f6913e83d256c,0x10,0xdde92deba5d8ec798b0d73326d1fee56c,
    0x1000,0xb1018700bbe5ac0c25be8478359a0756c,0x10,0xbc1da0e6bcba93896cf4061550994756c,0x10,0xdd7098516b665f8b0a9a6c5a08ab4756c,0x10,0xfbfe4a62c32e9d5d93f541e2102b4756c,0x100,0x162c029f5b39a8612ef015316a3bb4756c,0x10,0xfbfd8080102b14f1b114aea522436356c,0x10,0xbc1df160c9163fcb86aa1a003c8c6356c,0x10,0xdde717efa39c4bdf295fd69be6213b56c,
    0x10060,0xb957bc172f02ea2b3706c0bcc30a5e56c,0x10,0xb958488750707e8daa45c4fcc2f5a256c,0x10,0x15ff9f627d3ab35ca00d4073b43dc0e56c,0x10,0x15ffb3aec7a95321d3130dc8a4b86b656c,0x10,0xfc7614a0fa65f25c74a64f8b6d9d3a56c,0x10,0xb955d0895be7404b9fc0ebb72876b656c,0x10,0x157a5dec237eae39c1ea731e612432256c,0x100,0xb957bc189304156ae4ce3ccb2fb8de56c,
    0x10,0xdd72a6fd17232f9fcd340673cda86e56c,0x10,0xb956eae79cc96db15d7a35c2e9f4fe56c,0x10,0xbc1ec29077c9f8f65aa604bb1c146e56c,0x10,0xdd709852ce64087348ae6d7b8f146e56c,0x10,0xfbff8db0f466127fb69711c2621ab656c,0x10,0xfc0001427fe73d53048dd43b8d9c8a56c,0x100,0xb955c07318e2ff976125f41280e88e56c,0x10,0xfbfebc805699380423734e48207c3656c,
    0x1000,0xbc93fd6db87708b19772b451addc3656c,0x100,0xfbfebc7f09b26bd1d8b8a5f9752e6256c,0x1000,0xb957bc172f02ea5e3b7fc457351f0756c,0x10,0xdd72a6fd171f0c604077faf9a0024756c,0x10,0xb956eae3b5cb6b559b2fa6522d9b4756c,0x10,0xbc1d7dce4e8c387cbcce01e9d00b4756c,0x10,0xb956801833a685f5d290c709550b4756c,0x10,0xdd731051f8ef1815d6d3bee24b676356c,
    0x10,0xb9ccffba53b4aa45977339ff53936356c,0x100,0xbc95422e9534cd5f2e74edad957c6356c,0x100,0xbc93fd6db849da8c4d50a21b38613b56c,0x100,0xbc93fd6db87b24d36300c963247f0f56c,0x100,0x11dc89b626dfb0daa53a5c3a9e6213b56c,0x100,0xb9ce447b30173a1958732aca957c6356c,0x100,0xb9cd6852a6196d0c0a69f5ba48656b56c,0x10,0xbc954a3a4ac697f36fd9430d2904ab56c,
    0x10,0xbc9466060adbcc6f1d7e12488e06ab56c,0x10,0xbc954a3a4ac6962313d85d93d6c6ab56c,0x10,0x1208ec66ce71809beb3cc1a5449c6ab56c,0x10,0x120917316a902dccbf386d1097862c756c,0x1000000,0xb9cec8256deecb865ca93b4c7862c756c,0x10ff0ff0224220,0xd28c965bd947e4b7f9807e3fdb7977d6c,0x10fffffffff02442222ffff00fff0f,0xfc760d4def06ee9aa649a0fbd43719d6c,0x1000fffffffff0,0xf3a93e4403603854c0d848aa3c7a18d6c,
    0x10,0xb0c633735d8fb64b37b20142dd4b98d6c,0x10,0xf3a93e414e201ea65e6aac47745d98d6c,0x10,0xb956eae3b54fed141ffae5ff08a358d6c,0x100,0x114c1e0a9a0d90cc8b8013513316d98d6c,0x10,0x157a5dec237feaa58102217ee1209b4d6c,0x10,0xfc7676a2ede8f5aea2cca295361474d6c,0x100,0xf4211d67f7f2d110919bd64d2a0220d6c,0x10fffffffffffff024226f2fffffffffff000,0xdd71031fa269132f8897fc1bd43719d6c,
    0x10f,0xd2556cdd425e35eca8b358d64ae019d6c,0x10f,0xdd71d5c99e3db049fdd39d1bd43719d6c,0x100,0xd25559db4a716fade63555823c7a18d6c,0x10,0xb0c69cc4747fe2fb1cddd6f9dd4b98d6c,0x10,0x157a4eb7b782ff428cbaac5a4745d98d6c,0x10,0xb956eae3b5cb6b559b338bbef8a358d6c,0x100,0xd21a17d82fc45de4463cf524316d98d6c,0x10,0x162c17dccde9ea34b338bfb921209b4d6c,
    0x10,0xf41f05fbd395daf69c9f49010bf5b4d6c,0x100,0xb9ce447c7d590ce06ea191b5361474d6c,0x100,0x1208ee1321fbbc1ce6ced1be92a0220d6c,0x1000,0xbc93fd69d28841724014323d4a8220d6c,0x100,0x162c1d58eb5f058047568060d70f278d6c,0x10,0xfbfe5bf109a489fb1fe3e3c5361474d6c,0x10,0xf41eeb358abf30a750d74eac2a0220d6c,0x10f0200,0x11d183a5596dcac8b30288f4aea0b5e56c,
    0x10fffffffff02422,0xdd72ae49b7ba95572d4c5301a49f2056c,0x10fffff7f,0xd7e52f3ca6fc7fdde0c46969a49f2056c,0x100,0xb91c8c5f0101113297a6fcbcc314cf56c,0x10,0xb95848879a7733430a0ff4fcc3001356c,0x10,0xfbfe48e98bd9b824729ea73b43e67f56c,0x10,0x11d16fd9c410878f97080d88a4b912756c,0x10,0xfb4d6efbbea28d6c24c2678b6da7ab56c,0x10,0xb955d089afe1bf2c7ff8afb728812756c,
    0x107,0xfbfeb184cdba87d074faf96343e67f56c,0x10,0x15ffba44002b83d550309181a4b912756c,0x10,0xb9cec8258bfc82a6db7e3b4c7909d756c,0x10ff2ffffffffff0,0xf3aa7a417b34a9a884069c06128c3956c,0x10f2ffff,0xf3a86b98e3cb8f1ef1df5786128c3956c])
  decide +kernel

private def children_check_2_17 : List Node :=
  [⟨[19,552,1100,2160,3968],3966,4095,19,[3,3,4,4,5],[]⟩,
    ⟨[22,552,1100,2160,3968],3967,4094,22,[3,3,4,4,5],[1]⟩,
    ⟨[35,552,1100,2160,3968],3966,4095,35,[3,3,4,4,5],[]⟩,
    ⟨[38,552,1100,2160,3968],3967,4094,38,[3,3,4,4,5],[]⟩,
    ⟨[67,552,1100,2160,3968],3966,4095,67,[3,3,4,4,5],[1]⟩,
    ⟨[259,552,1100,2160,3968],4094,4095,259,[3,3,4,4,5],[1]⟩,
    ⟨[274,552,1100,2160,3968],4095,4094,274,[3,3,4,4,5],[]⟩,
    ⟨[276,552,1100,2160,3968],4094,4092,276,[3,3,4,4,5],[3,1]⟩,
    ⟨[290,552,1100,2160,3968],4095,4094,290,[3,3,4,4,5],[]⟩,
    ⟨[292,552,1100,2160,3968],4094,4092,292,[3,3,4,4,5],[3]⟩,
    ⟨[515,552,1100,2160,3968],3966,4095,515,[3,3,4,4,5],[1]⟩,
    ⟨[530,552,1100,2160,3968],3967,4094,530,[3,3,4,4,5],[]⟩,
    ⟨[532,552,1100,2160,3968],3966,4092,532,[3,3,4,4,5],[3,1]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_17 : children ⟨[552,1100,2160,3968],3966,4092,552,[3,4,4,5],[1]⟩ 3 true = children_check_2_17 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_17 : Solves [3,3,3,3] ⟨[552,1100,2160,3968],3966,4092,552,[3,4,4,5],[1]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[552,1100,2160,3968],3966,4092,552,[3,4,4,5],[1]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_2_17]
  intro q hq
  simp only [children_check_2_17, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_17_0
  · exact check_2_17_1
  · exact check_2_17_2
  · exact check_2_17_3
  · exact check_2_17_4
  · exact check_2_17_5
  · exact check_2_17_6
  · exact check_2_17_7
  · exact check_2_17_8
  · exact check_2_17_9
  · exact check_2_17_10
  · exact check_2_17_11
  · exact check_2_17_12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_0 : Solves [3,3,3] ⟨[35,578,1100,2160,3968],3963,4095,35,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x155])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_1 : Solves [3,3,3] ⟨[41,578,1100,2160,3968],3967,4095,41,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1525002])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_2 : Solves [3,3,3] ⟨[42,578,1100,2160,3968],3967,4094,42,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1000f020002,0x13e673776a7b5462ca39c1eb50ea30796c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_3 : Solves [3,3,3] ⟨[259,578,1100,2160,3968],4075,4095,259,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1555522ff0f0ffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_4 : Solves [3,3,3] ⟨[289,578,1100,2160,3968],4091,4095,289,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffff0ffffffff055555ffff0fffffff0ffffffff0fff0f0fff0ff0ff000,0x155fffffffffffff0ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_5 : Solves [3,3,3] ⟨[290,578,1100,2160,3968],4091,4094,290,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffff0ff0fffff055ff0500ffff0ffffffff0fffffff0fff0fffff0ff0ff000,0x10fff0ffffffff0fff0ffffff0fffffffffffff0fffffffff0fffffffffff055,0x1681014fb51d4bbafeb171bd4e53fc1b6c,0x15fffffff0ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_6 : Solves [3,3,3] ⟨[296,578,1100,2160,3968],4095,4094,296,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1fff0fffffffff0fffffffff02222ffffff0f0ffff0ff0f0ff0ffff022f0f0022,0x1f0550050fffffff0ffffffffffff0fffffff0ffffff0ffffffffff02ffffffff,0x10ffffffff0ff2fffffffffffff05555555ffff0ff0f,0x162c2a1f67ab5771c535e2e1db3964d46c,0x10fffffffff0fffffffff0ffffffff0ffffffffffff022fffffffffffff0,0x162f7a4a5cce3e6d487683ab271ab8a06c,0x10fffffffff0f,0xf3a93fbd71cc0c7da813269562fc8a06c,0x10fffffffff00fffffffff0ffffffffff0ffffffffffffff0fffffffffffffff0,0x10ff0ff0225220ffffffffffffff0,0xd28c2dbe29194dec17741e3fdb79af86c,0x10fffffffff02552222ffff00fff0f,0xdd71d5c60d206710779b40fbd4375186c,0x1000fffffffff0,0xf3a9a6ddb9f3d8fb3d37d2aa3c7a5086c,0x10,
    0xb101dc9375b9a29a79296542dd4bd086c,0x10,0xf3aa7a3ff9ce98d29b04de47745dd086c,0x10,0xfc76149ba9f5df325fc354ff08a39086c,0x100,0xf3a93c0a6c3b72c8d5612913316dd086c,0x10,0x114c275914870f1aa54b6b2ee1209ec86c,0x10,0xdd71d5cb1e0dcf8ac585d6953614ac86c,0x100,0xf42125710f7e48fcd28c624d2a025886c,0x10f2fffffffffff000,0xf420b129b514d425fa5d2b6171120386c,0x10ff2ffffffffff0,
    0xf3aa7a3dfbdc0f55c17cfc0612873886c,0x1f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_7 : Solves [3,3,3] ⟨[321,578,1100,2160,3968],4075,4095,321,[3,3,4,4,5],[3,1]⟩ := by
  apply replay_ok (w := [0x1ff022f0402206fff0ffffff0fffff0ff0ff0000422ffff040fff020002046402,0x1442fffffffff0ffffffff0422ffffff0fffff04ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_8 : Solves [3,3,3] ⟨[545,578,1100,2160,3968],3963,4095,545,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fff0fffff0ffffff0f6ff6fffffffffffffff06f6fff6ffff0f0f0f0ff0ff000,0x1fffff0ffffffff0ffffffffffff0f6f6ffffffff0f6f66fffffff0f6ff6fffff,0x1ffffffff066ffffffff0fff0fff0ffffff0ffffff0ff0ff0ff0000fff66f6fff,0x10fffffffff0ffffffffffffffff0fffffffffffffffff0fffffffff0ffffffff,0x10fffffffffffff0ffffffffffffffffff0fff66ffffffffffff0ffffffffffff,0xdd71031fbbd35fd6b7ae181bd43cc1b6c,0x10f,0xd2556cdd425e35eca8b358d64ae5c1b6c,0x1ffff0ffffffffff0ffff0ffff0fffffff0ffffffff0fff0fffff0ff0ff0000ff,0x10ffffff0ffffffffffffff0fff,0x142c5fe5813279ab31d8b2d9ffb54b376c,0x10ffffffffffff0ffffffffff0ffffffffff,0x165b887e97375dbf908ef9326c2a92576c,0x100ffffff,0xbe64ee76d7749de1e2788337f85f4b76c,0x10,
    0xbe6349207bf2f90809ec1e30baa34b76c,0x10,0xc1a26bc6b9b2cba9e600c61a76238b76c,0x10,0x1681014fde3b8fe64b29709760ba14b76c,0x10,0xbe636c3e91ea087858b0104160df6776c,0x10,0xe2f6734a63fb2c44e99a0e5e4904a776c,0x10,0xe2c022cbb38e2f923707605ba2a22776c,0x10,0x168466579fff6bf6eec415baa467e7f76c,0x10,0xe2c083599b90218a1b48bdd384c45376c,0x10,
    0xe5fca20b0627afd38aac45635b7e7f76c,0x10,0x1074fdf30c52267dace44bf600d3e7f76c,0x10,0x1680ded724fe0b85d152adf3f5b7e7f76c,0x10fffffffffffffffffffff0,0xdda6e8cdb696297762befe0f9d7d2576c,0x15])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18_9 : Solves [3,3,3] ⟨[552,578,1100,2160,3968],3967,4094,552,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x1000f00000f0f0000f0f0000222020022,0xd4e0d0cbd0e1fcb0f2805433f0e0e696c,0x10ff0fff022000,0x11fa17600e923f3af43f785b71ecb5e56c,0x10f0fff0ff0f0f00002222666626662222,0xdffd77270b166962e78db7f587efbb16c,0x1fffffffff0fffffffffffffff06666666ffffff0fffffff0ffff0fffff0ffff0,0x16fffffff0fffffff0ffffff0fffff0ffff0ffff0fff0ff0ff0f0f0000fffffff,0x122ffff00fff0ffff0ff0220220ffffffffffffffff0fffffffffffffff066666,0x10ffff0ff0ff0f0f00000222fffffffffffffff066662ffffffff0ffffffff022,0xd4e00fa868a9f1c2be7397383bbfbb16c,0x1ff0fffffffff0fffffff0fffffff0fffffff0fffffff0fffff0ffffff0fffff0,0x1f0ffffffffffffffff0fffffffffffffffff0ffffffffffffffff0666fffffff,0x10ffffffffffffff0fffffffffffffffff,0xdd72a6f967f7383bf67a9dd9f23cb616c,0x1fffff0fffffff0fffffff0ffffff0fffff0fffff0fffff0ff0ff0f0f00000fff,
    0x10fffffffffff0fffffffff0fffffffff0fffffff0ff,0x7975a1f9b291dde98608c8a35ca8b616c,0x1fffffffff0ffffffffffffffff0fffffffffffffffff0ffffffffffffffff066,0x1ffff0ffffff0ffff0ffff0ff0ff0f0f00000ffffffffffffffffff0fffffffff,0x1fffffffff0fffffffff0fffffffff0fffffff0fffffff0fffffff0fffffff0ff,0x10fffffffff0fffffffffffffff06ffffffffffff0fff,0xdd718550a6c70a8bc0aedd60375280d6c,0x100fffffffffffffffff0fffffffffffffffff0fffffffffffffffff0fffffff,0x73e80fe7256c77442cbce7a3561f98d6c,0x10,0x7975a1f82ecf7b49f9e47a0b552618d6c,0x10,0x1071a9f84ad442091ba29712f135318d6c,0x10,0x15ff9eed340542f3433a95c96472718d6c,0x100,
    0xdd7157f95363124da18b58b58d1318d6c,0x10,0xfbfe3eae38f6da23b3a8776506af34d6c,0x10,0xfbfe419baefd947e9356788f879b34d6c,0x100,0x79ec4e9f491237d8ea87877b606534d6c,0x100,0xdd71521f4544bebaa5c16224158420d6c,0x1000,0xdd71d5c99eacd82618c17beab20420d6c,0x100,0xdd715ae65a7232097df4517f6cc878d6c,0x10,0x15ff9ed5f564014f7ce5d822206af34d6c,0x10ffff0fffff0ffff022f0f00220,
    0xdffbeab1cdca78accd1416f31dc83496c,0x1fffff0fffffffffffff02fffffffffff0fffffffff0fffffffff02222ffffff0,0x10fffffffffffff0ffffffff,0xdd715ae65a620bd8c90a7ec46ce52f96c,0x10ffffffffffffffff022,0xbea99b85673965fc70de346d0d225696c,0x10ff2fffffffffffffff0f,0xdd703074549735b51629c35a03e52f96c,0x10fffffffffffffffffffff0fffffffffffffffffffff02f,0xfbfe419baea82907dd64ea1c6ce52f96c,0x10f0f0f00002,0xe2bede075efade2fcf1bf30fbc537b16c,0x10f0fff0,0xdffc067aeba876112994f53587efbb16c,0x1ffffffffffffff0fffffffffffffff0ffffffffffffffff0fffffffffffffff0,0x1f0ffffffffffffffffffff0ffffffffffffffffff0fffffffffffffffff0ffff,
    0x10fffff7ffffffffffffff0fffffffffffffffffff,0x8201bd7e9461badeb6a8d56fb1a8b616c,0x10fffffffffffff0ffffffffffffffffffff0,0xfc34bc83aa974effa1f041ddcd24b616c,0x10ffffff,0xfc74bfbf489a9c111477820115e4b616c,0x10ffffffffffffffffffff0,0xc4aa627c777fd4db7de4deaf6f678f16c,0x100225220ffff,0xc16ae985c367474e3aae2d78d395d956c,0x10,0xbea94bc96814b790964c4b255c4e5d56c,0x100,0xb9151dc1a8d45cd0403b88cb44e13156c,0x10,0xd4db06c379990f8c716167194e2c6d56c,
    0x10,0xfc34bc84f2f5eeae3dc04de3470cd956c,0x10,0xb9554ce1ee75120218bc52e7a8715556c,0x100,0xb91acd73c883967c84a1e4e53027a156c,0x10,0xb91acd73c883967b6fd930e2257cad56c,0x10,0xfbfd036a0b7c79180cefbef20a8a9556c,0x102200,0x1602f22c7369bf29ae106d02b3d8e9e56c,0x10,0x11d17793b12201cf352ee9d06ed774e56c,0x100255222277772552222,0x13e65707fcf5ede61fef55e6c9d0fc756c,
    0x10,0x766d6f44e7c68f0825e405f6a4770756c,0x10,0x13e64c9b9a29ed529ce96a75c948b0756c,0x10,0xfc3354a23cda12492a303bb2d4874756c,0x10,0xfbff8db1730caec1940bc8e577090756c,0x10,0x15ff9959787c07d275f69cfc257a74756c,0x10,0x1680ee33b904105f5fc9d43db08c72356c,0x10,0xfc336630e2ae223d5034f1a4d2b32356c,0x10,0xd51b35e3d576473db7a6b57fddd86356c,
    0x10,0xdda699d0acef3e8608b8cbf1ddd86356c,0x10,0xfbfd15b357b99b4b026037e31f89e356c,0x10,0x76e3d48dd93f469e9f57fd82c2763b56c,0x10,0xfbfd15b3740b7373c7ae63a7cbfc0f56c,0x10,0xfc753b137771239b863687621df63b56c,0x10777,0xf66f1a4c1f769a563a6b2b6bddd86356c,0x10,0xdd703709bb317b28275d03131f89e356c,0x10,0xf6703bf616a18e4251a351cdc3126756c,
    0x10,0xd25439a6a7eb469cdd52ad6e1df63b56c,0x100,0x11788767f8712e89f497e9affe2fec756c,0x10,0xb91b5062360c6be7b4add5c5d6ce0756c,0x10,0x11d15c2590ced88ff21b16352a48b0756c,0x10,0xdd702efde6d0151b79e6633b34e74756c,0x100,0xb95565c04fc23955e2fb58e5cc1f0756c,0x10,0xdffd41bfdb09d7554ab626b616a72356c,0x10,0xfbfd30087dc3af0f7f361da767932356c,
    0x100,0xfbfd15b37ea401ca1f927917dd386356c,0x100,0xfbfd0425491ca0a887d21a27f57c0f56c,0x1000,0x79753a184b4ed30410ccbdf23c763b56c,0x1077,0x15ff8dd428b247a09eb14338467932356c,0x10,0xdd703709bb35961f3016dc6bdd386356c,0x10,0x79749c18cdce221bf3d6311441763b56c,0x1000,0x76af0e543071e995a187b59cc881a056c,0x10,0xdd718552617d7f6093331d6d9250e056c,
    0x10,0x162c153ab71ea5c1354b96f52134de056c,0x10,0x76af1085cd171ed6059f695927c2e056c,0x100,0xbc1d37946d2d301b537c38b58d0de056c,0x10,0xdd71855223123e101e00194206a9fc56c,0x10,0xfbfe5bf008e22d2af598788f8795fc56c,0x100,0x77267b5f4fe3cb8293dd54e59073fc56c,0x100,0xdd71521e44144be48fc02224157ee856c,0x1000,0xfbfebc7e19b76bc750e5a8a2b1fee856c,
    0x1070,0x15ffa194187d99a4a8f4942e206a9fc56c,0x10,0x76aea73065ba4d6f09a436de9073fc56c,0x100,0xfbfe419a78dfb5b8ecdc8201157ee856c,0x1022522000,0xc16ad7f6c863744ea3da40ebe110b956c,0x10,0xb98b8bd0f1e97e501d1355527424b956c,0x10,0xd51dade1308a202c30a46407430cf956c,0x10,0x1680eb758262c05a16a31cbd146acd556c,0x102552222,0xdda68824afa78d9ea74963a8db81c156c,
    0x10,0xdd7049534346485eb3b35742ec81c156c,0x10,0xdd71753a9676a1517d2e9c1c6ca3ed56c,0x102522,0xdd704952bd0c6f7671d6333aec81c156c,0x10,0xfbfe419ab05b7df4e746ea1c6ca3ed56c])
  decide +kernel

private def children_check_2_18 : List Node :=
  [⟨[35,578,1100,2160,3968],3963,4095,35,[3,3,4,4,5],[]⟩,
    ⟨[41,578,1100,2160,3968],3967,4095,41,[3,3,4,4,5],[1]⟩,
    ⟨[42,578,1100,2160,3968],3967,4094,42,[3,3,4,4,5],[1]⟩,
    ⟨[259,578,1100,2160,3968],4075,4095,259,[3,3,4,4,5],[1]⟩,
    ⟨[289,578,1100,2160,3968],4091,4095,289,[3,3,4,4,5],[]⟩,
    ⟨[290,578,1100,2160,3968],4091,4094,290,[3,3,4,4,5],[]⟩,
    ⟨[296,578,1100,2160,3968],4095,4094,296,[3,3,4,4,5],[1]⟩,
    ⟨[321,578,1100,2160,3968],4075,4095,321,[3,3,4,4,5],[3,1]⟩,
    ⟨[545,578,1100,2160,3968],3963,4095,545,[3,3,4,4,5],[]⟩,
    ⟨[552,578,1100,2160,3968],3967,4094,552,[3,3,4,4,5],[1]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_18 : children ⟨[578,1100,2160,3968],3947,4094,578,[3,4,4,5],[1]⟩ 3 true = children_check_2_18 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_18 : Solves [3,3,3,3] ⟨[578,1100,2160,3968],3947,4094,578,[3,4,4,5],[1]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[578,1100,2160,3968],3947,4094,578,[3,4,4,5],[1]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_2_18]
  intro q hq
  simp only [children_check_2_18, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_18_0
  · exact check_2_18_1
  · exact check_2_18_2
  · exact check_2_18_3
  · exact check_2_18_4
  · exact check_2_18_5
  · exact check_2_18_6
  · exact check_2_18_7
  · exact check_2_18_8
  · exact check_2_18_9

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_19_0 : Solves [3,3,3] ⟨[42,2051,1100,2160,3968],3711,4095,42,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10050500f,0x120193dce92de6554550ba556375a372ac])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_19_1 : Solves [3,3,3] ⟨[522,2051,1100,2160,3968],3951,4095,522,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ffffffff05ff05555555ff6fffffff06fff6fffff0ffff,0xe0afc248b8a4185d53a847c0d9f13c3ac,0x1ffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_19_2 : Solves [3,3,3] ⟨[546,2051,1100,2160,3968],3963,4095,546,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x150f65f6f5ffff0f6fff6ff6ffffff0ffffff0f6fff6ff6ffffffff0f0ff0f0f0,0x1ffffffff0ffffff0555555656ffff0ff05ffff05f05055666655fffff0fff0f0,0x10fffffffffffffff0fff7ffffffffffff0ffffffff,0x7c731325c26893414d21f0522daa4cdac,0x10,0xbf5b0bf1477185d73785e2f39d734cdac,0x10ffffffff0fffff,0xbf15f4f1af2f06d69a00819dac734cdac,0x10ffffffffff,0x10203a98c62869601198328acb0034cdac,0x10f050ff,0x9cdee7a38d0c86311406664aaf20ef1ac,0x10055fffff7ff7ffffff05,0xb97ee3640839ae53a77cd10e5d75001ac,0x10,0x9dc2d17621274d6399c6babbe4b62c1ac,
    0x10,0x1017dbbee49faa1b55d27dbfcfbff6c1ac,0x10,0xb8e0e3f6116b4cd018afd2eebc4bdc1ac,0x10,0x10203a73de2b1918ed1498a488e27841ac,0x10777,0x100a02926f61616bed540e1e2fbff6c1ac,0x10,0x11dc9905c739a9a138d4725381bae081ac,0x10,0xbf5bde8934045998dca7d3a88e27841ac,0x10fffffff0,0x1020346b015b905aa265df4dc8949031ac,0x10ff,0x10203a73e284e068ad8ad109ca229031ac,
    0x10fffff,0xbc4ef8a2707b1179858ee7f08949031ac,0x10ffff05f,0x9dc21113e3f57b0ce5db68ecb149031ac,0x10f,0x9d1afb81619fc241e21774acca29031ac,0x10ffff,0x9dc6f78eeccc6349e29d158cca29031ac,0x15f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_19_3 : Solves [3,3,3] ⟨[552,2051,1100,2160,3968],3966,4095,552,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffff0ffffffff0fff6ff6ffffffff0fffffff0ff6ff6ffffffffff0f0ff0f00,0x1f0fffff0ffffff0ffffffffff0566655fffff0ff0f050ff6f5fffff0ff6f66f6,0x10fffffff0ff666ff6fffff,0xbc947f424db7d6a7f93ac30598562a1ac,0x10ff,0xbc5e906a825300765d7e0058e6e62a1ac,0x1ff0ffffff055556fffffffff0ff05ffff0ffff05f050fffffffffffffff0ffff,0x10fffffffffffffff0ffffffffffffffff0ffffffffffffffff,0x11dc4489dbd0ce114a4c1d47b3b3a4cdac,0x10ff,0xd855815d717db6be4ca1ad6d21734cdac,0x10ff7fffffffffffff0fffffffffffffffff0ffffffffffffffff0ffffffff0ff,0xbc4efa2b25cd036d30fc0d1fee27841ac,0x10f,0xbf513d796ef48ca5a56346077bae081ac,0x10ffffffffffffffff0,
    0xdde37e1b88e966c8f521accbd949031ac,0x10ffffffffffff0fffffffffffffffffffff0,0x1018286ac5d6190e15847f3a0a5862a1ac,0x10ffff,0x1020348e1399b6b2e3efc78a214462a1ac,0x10f050fffff,0xfb83671b58a8b20dd8ffad214180ef1ac,0x10fffffffff055fff7ff7ffffffff05,0x9b372de82e953628c5f99823d949031ac,0x10fffff7f,0xd850fab68608ebc59ca1accbd949031ac,0x100,0xfbeb148446a1787173d415bee375001ac,0x10,0xb16f1dd40ce7cd6da5d6062b76fe2c1ac,0x10,
    0x11fd010dd1532f522716fa4286203ac1ac,0x10,0xb173a2e52f4745e7d4f6c2388e27841ac,0x10,0xfb7fb30e96e67991ad71f1221c4bdc1ac,0x10,0xb9c41401844c78ab2bc04e515d69b01ac,0x107,0xdddef90a1a6d313e2c483f866203ac1ac,0x10,0xb9c4140131aedd219e64f8d08e27841ac,0x10,0x97fa835f98fdd5a741ec48837bae081ac,0x10ff5ffffffffff0,0xb16f1ba1d597f9ac0693673ca5862a1ac,0x10f5ffff,
    0xfc6bdd8e13e7fe8721f4533ca5862a1ac])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_19_4 : Solves [3,3,3] ⟨[578,2051,1100,2160,3968],3947,4095,578,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0f0f0066f666f6fff0fffff0f6ff6ffff0ffff0f6ff6fffffff0ff0f0ffff0,0x1060fff0ffffff0fffff0f,0xbe28f5b1b5a70edf1bed907fcbd6501ac,0x10fff066,0xbf15f2009663eac9a941e0e037162a1ac,0x10ffffffff066f,0xbf5136ee556cb786b23397350d6b781ac,0x10ffff0ffffff,0xbf15f6067fcf7e136207f71584562a1ac,0x10f,0xb8e0e0f848049c4b75b73468d2e62a1ac,0x1f66ffffffff0ffffffffff0ffffffffff0ffffff0fffffff0fffffffffff06ff,0x10ffffffffffff0ffffffffffffffff0f,0x11fd91a9df23c681b11d0f3a0a588c65ac,0x10ff6ffffffffff0fff,0xb1739f56f5c54108ae71073ca588c65ac,
    0x1ffffffff0fffffffffff0fffff0555fffffffffff0ffffff05ffff05ffff050f,0x10,0x9e0731b52197778eea449f350d734cdac,0x10fffffffffff0ffffffffffff,0x9dc6f78e5fc71bb161adc42dbdaa4cdac,0x10,0xbf258beaf2f5acc4414c0ec355b34cdac,0x1ffffff0f7f7ffffff0f7ff7fffffffffff0f7ff7ffffffffffff0fff0f0f00ff,0x100ff7ff7fffffffffff0f7f7,0x101b4a847d17889bf4382cab298b2501ac,0x10,0x101b3dd9ca797c299317a87c8d635001ac,0x10,0x9d1afb819a7cfa20ce7083b8512e2c1ac,0x10,0x101bdbd8cadc18980054a843f5aeb6c1ac,
    0x10,0x9d1afbb05d0ef72fba83a248c857841ac,0x10,0x9e0730daaa2eef359e2372eb0969b01ac,0x10,0xbf5b7f71c2ac5cb32707b1c342a7841ac,0x1077,0x9e0728cff7715a3b9e843f5c512e2c1ac,0x10,0x144aa9edbe149aede1b8d3f3cc857841ac,0x10,0x9b409d55444e4e4e66d227df42a7841ac,0x10fffffffffffff0,0x101ccf90efaf6660f6fa5dc238fc62a1ac,0x100fffff7f,0x12041863549d8abb2e66603fcb6f2501ac,
    0x10,0x101b4a838c15dad73c2e608ca00b5001ac,0x10,0x100db68ec9b779ed2adb1b08727b5001ac,0x10,0x9dc2d3a724416ffabcf7845ce92e2c1ac,0x10,0xe024e77968e7aaa6eb17dc945ed76c1ac,0x10,0x9dc2d3d68d46c5bda292a2ed6057841ac,0x10,0x9d1afb82183dc3e596822b8fa169b01ac,0x10,0x101be65d167102fb5f9120380b0b7841ac,0x10,0x143be718d00c0a1302145f104dfcbdc1ac,
    0x10,0x10203a8b3e712d0e9cf246ad03f87841ac,0x10,0xe060c3c988463701e3339c7a5ed76c1ac,0x10,0x9e0728cfc245650223d1235fa169b01ac,0x10,0x9dd1ac90c2d19f3890938e9cb0b7841ac,0x10,0x14475228c1a7c6fb7a292e25f5fee081ac,0x10,0x10203a8b46b549d1d1f04ad403f87841ac,0x10ff0fff0f0f00006,0x7848a8f37e1f4baea19293ac7640ef1ac,0x1fffffffffffff0fffffffffffffffff0fffffffffffffff0fffffffffffffff0,0x1fffff0fffffffffffffffff0ffff7ffffffffffff0fffffffffffffffff0ffff,
    0x10ffffffffff0fffffffffffffffffffff0ffffffffffff,0xbedac00d1220a94b481265520d69b01ac,0x10fffffffffffffffffff0fffff7ffff,0xdde37e1b88e9663a158a467c9cc62a1ac,0x10fffffffffffffff0,0x102034777bfef14b35486cbe70fc9031ac,0x10fff,0xbc5e32b83055c7dd76b2ceafdcc9031ac,0x10ff,0xbc5e32b8d6c92086861a45fd0fc9031ac,0x10ffffffff0fffffffffffffff0f,0xbf15f58742818f8a0d33128c1b29b01ac,0x10fffff,0xbf5bdefa360d193a9aa8799b7ef9b01ac,0x10660,0xb825b7362105228e2a93df8d1a66101ac,
    0x10,0xb833be023872eb0d5de367913dd6501ac,0x1066,0xbc8b739232c08e3814b84db9d0ee2c1ac,0x10,0xbc8f9a65f0ded8887390c955123f6c1ac,0x10666,0x1208721125aa3d43e0a9eeaaa9a17841ac,0x10,0xbc8f9abd97652b9fb4ebc80d18cbdc1ac,0x10,0xfc70659ceb005d80276e467c9c87841ac,0x10,0x1208720a507d35edf9a9fa50bdca9b01ac])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_19_5 : Solves [3,3,3] ⟨[1058,2051,1100,2160,3968],3707,4095,1058,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0f6f666ff6ff7ffffff7fffffff0ffffff0f6f666ff6ffffffff0f0ff0f0f0,0x10fffff0f7ffffffffffff0f000f666666ff,0x11fde768234a4bb0238cb735f9069f81ac,0x10ffffffffffff066666f7fffffff0f7ffffffff,0x1014af28092f8a25fe26b94dcb77b781ac,0x16f666fffffffffffffff0ff7fffffffffffff0ffffffffffffffff0ffffffff0,0x1ffff0f7fffffff0ff7ffffff0fffffffffffffff0fffffffffffffff0f0f00ff,0x100ffffffffffffff0666fffffffffff,0xbb27eb3640b960e9ddaadbf1bae6501ac,0x10,0xbf16320ec90a07955f05e2f39cee2c1ac,0x10,0xbea458d96f2449a2c8416af1d2c76c1ac,0x10,0x1442a84306d43714f5a01e2d41417841ac,0x10,
    0xbea465d57aa7368a86887446dcb7841ac,0x10,0xf8f709936c444f3b7832735a38cbdc1ac,0x10,0x101bdbe21c60371fb6a8eee18f2f7841ac,0x10,0xbea329af2563e2155401c3e96ca9b01ac,0x1ffffff0ff7ffffffffffff0ff7fffffffffff0fff0f0f0000ffffffffffffff0,0x1ff0ff7f7fffffffffff0ffff7fffffffffff0fff7ffffffffffff0fff7ffffff,0x10ff7f7ffffffffffff0ffff7fffffffffff0ffff7fffffffff,0xf62f0572c62950aab497ba2bdd69b01ac,0x10660ff,0xb31394259f38c19c4c576ee9a8b2501ac,0x10,0xbba5c166e62e8ad74059864eb275001ac,0x1066,
    0xd4db29de3052b439972834a6a0ee2c1ac,0x10,0x11fde58c309b5e60e477626a053ff6c1ac,0x10,0xdd3285bfd0086f662ec541831817841ac,0x10,0xf633ff0222c26f9bde44ee3c5929b01ac,0x106,0xbbe1f4ca57aa4d1e74fedee3cc57841ac,0x10,0xd4db206be0d146ba9bc285f63cee081ac,0x10fffffffffff0666666677,0xd4db178a083e72324a7770b274dbb81ac,0x10ffffff0ff,0x73ace381e1a83522e5e5c475a5a2781ac,0x10fffff,
    0xd51b3f49117ba06c177770b1a16b781ac,0x10fffffffffff0ff,0xd4ddf8dcfb2bad8aba77709218562a1ac,0x10fffffffffff0fff,0xbbe10ba2e9a9e1e9d62eaf7aa8cbdc1ac,0x10f,0x1014fda70ab7571aef777d6a81ca9b01ac,0x10fffffffff0f,0xd7a7cfcf0b919cc8c5364d9a48562a1ac,0x10f,0xb91ae9241e6d19655bb9cea3cc962a1ac,0x10ffff0ff7ffffffff0fff7ffffff0fffff0ff,0x143ea1e3d08089382cf7b97923718c65ac,0x10fffff,0x1200dc761857cece6beef2e18f338c65ac,0x10ffffffffffffff0f,
    0x1204de5611bb9739d53c446cf9198c65ac,0x10ffff0f6ffffff,0x1442b686878244fc3f37a8a6c6448c65ac,0x10fff,0x143f3dcfbe070aca2a09e8757aa28c65ac,0x10ffffffffffffff0ffffffffffffffff0,0xbbde29583d0d2c8767341c0d9198c65ac,0x10fff,0xdd31a0eb74733e84f6c1ae25da58c65ac,0x10ffffff0fffffff7ffffffff0fff0f0f00,0x11fa3f7cf13e82fcad8b6313f66ecf81ac,0x100fffff7ffff0fffffff7ff,0x1009ba9d8eaa1d7128a434483c616501ac,0x10,0x9d52305970e696e4f996194b89d6501ac,0x10,
    0x9d51bc0b7c8deb179765fffdabee2c1ac,0x10,0x1015174bcb1dfb90c6a65fc5b9160ec1ac,0x10,0xbea500fe2a46f9779e573c2e2317841ac,0x107777,0xbbdd6e3113b0195c2b247ebdabee2c1ac,0x10fffffffff0,0x1015224a8241ba2d226fe8e5a60562a1ac,0x10fffff0fffffff,0x143f532171a1c08da576deac96cc9031ac,0x10ff7f,0x11fd7778e3b4cc957d8be03e96cc9031ac,0x10ffffffffff0f,0xbeab01260c6943f7c4583c641cc9031ac,0x10ff,
    0xbe8f0f59b0cd355175055eddcb89031ac,0x10,0x1201795acf66787c9caed8bdf0b89031ac,0x10ffff,0x120179426834b463df872d6a81cc9031ac,0x10ffffff0f,0x143f532171a4529721a7a3d5b87162a1ac,0x10ffff,0x11fd91ce1ab6eb6e2bcd7de3b87162a1ac,0x10ffffffff0ff,0xbea46603f3434a9a2e213ebdac6b781ac,0x10ffff0ffffff,0x143f3dd51982c85e02a213e9e23562a1ac,0x10fff,0x14466a7e17bfce1f12fc5c11c9ee62a1ac,0x10fffffffff0,
    0xbbe2a7e8edd6bce8b0bd8b7a60562a1ac,0x100ffffff,0xbb2781e142977d01e496c1d7a21e501ac,0x10,0xbe2de6762b4a10541d1906150e75001ac,0x10,0x101fa0e1467e7dee31b2528acaf7e2c1ac,0x10,0x10111423b75c7f55304692962bf382c1ac,0x10,0x101be654e1797adae67a5288d26a7841ac,0x10,0xf8f871c9d10638de18c42789a8cbdc1ac,0x10,0xbea5a20325144e0729bbce60e457841ac,0x10,
    0x1014cd5574830b8c5f3ddb68fcb69b01ac,0x10,0xbf165de9f68dc2772dfd7b3cb157841ac,0x10,0xbea4dd567291067bdbdbce60e457841ac,0x100,0xd6f191b77eed6220a5ac7c24deae101ac,0x10,0xd7a83942c4317bff6763102c7956501ac,0x10,0xdc7f8d5c8ee783e2c6c1fe02b21e501ac,0x10,0xdf86b2cefa937912c0329c288af5001ac,0x10,0x9a8aae785e6a779014d73b3604f6101ac,0x10,
    0xf9aa312772a212a44f418bcf8aee6c1ac,0x10,0xf8fd598b95ed0aaedc564bceb77e2c1ac,0x10,0x79e89a9d56432ce457538bceb77e2c1ac,0x10,0x1018c8b3f252d648ba7a3de5110382c1ac,0x10,0x7936db7e832429a64f138baf2ea7841ac,0x10,0xf8fd598b16c6b52561474aabb0cbdc1ac,0x10,0xf937bdd97953350b150ea1d71c57841ac,0x10,0xdffe6e3cc368b7c4e7992e571c57841ac,0x10,
    0x1208c10fd0b6cc92112b9d65d0b69b01ac,0x10,0xd7a9de80761b07a770ab6502a569b01ac,0x10,0x1014d58f07b7b2906c2b1833d9157841ac,0x10,0x120500c650402fcf1e9dd4bcf8aee6c1ac,0x10,0x1014ca611c988893be9dd4baf2ea7841ac,0x10,0xfbc3e0f07f5d106d471aa1d71c57841ac,0x10f050,0xddd555b833a1d5376b06664aaf20ef1ac,0x10055fffff7ff7ffffff05,0xbf971677364ae6b2fb279d0e5d75001ac,0x10,
    0xbf5051c9ba653d8e89a24403e4b62c1ac,0x10,0x1204f5778f8373755147ae1e2fbff6c1ac,0x10,0xbf5bde94771af460c0f203cebc4bdc1ac,0x10,0xbe743a2031c7c60fb83393a88e27841ac,0x10777,0x1017dd151816de653d4dee1e2fbff6c1ac,0x10,0x11dbfa4ce3e7cb755cada65381bae081ac,0x10,0xbe6516e0940c08fa2d5393a88e27841ac,0x10fffffff0,0xbc4e7dac19b37982dc62e7f08949031ac,0x10ff,
    0xbe729d00b1f1926dea555fb0a229031ac,0x10,0xbb6bd08e9b30f6a76bb9c2fba229031ac,0x10ffff,0xbe6516e0940c086b4b80e7f08949031ac,0x10ffff05f,0x143bd3673186dc7b6019f9dccb149031ac,0x10f,0x142d02ddbfa63010c0dc0158cca29031ac,0x10ffff,0xbbdd4a65c578a69bea2fd58cca29031ac,0x10,0x101430c638c1dc0a3071a962ef229031ac])
  decide +kernel

private def children_check_2_19 : List Node :=
  [⟨[42,2051,1100,2160,3968],3711,4095,42,[3,3,4,4,5],[]⟩,
    ⟨[522,2051,1100,2160,3968],3951,4095,522,[3,3,4,4,5],[]⟩,
    ⟨[546,2051,1100,2160,3968],3963,4095,546,[3,3,4,4,5],[]⟩,
    ⟨[552,2051,1100,2160,3968],3966,4095,552,[3,3,4,4,5],[]⟩,
    ⟨[578,2051,1100,2160,3968],3947,4095,578,[3,3,4,4,5],[]⟩,
    ⟨[1058,2051,1100,2160,3968],3707,4095,1058,[3,3,4,4,5],[]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_19 : children ⟨[2051,1100,2160,3968],3690,4095,2051,[3,4,4,5],[]⟩ 3 true = children_check_2_19 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_19 : Solves [3,3,3,3] ⟨[2051,1100,2160,3968],3690,4095,2051,[3,4,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[2051,1100,2160,3968],3690,4095,2051,[3,4,4,5],[]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_2_19]
  intro q hq
  simp only [children_check_2_19, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_19_0
  · exact check_2_19_1
  · exact check_2_19_2
  · exact check_2_19_3
  · exact check_2_19_4
  · exact check_2_19_5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_0 : Solves [3,3,3] ⟨[7,2058,1100,2160,3968],3695,4095,7,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_1 : Solves [3,3,3] ⟨[35,2058,1100,2160,3968],3711,4095,35,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1555])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_2 : Solves [3,3,3] ⟨[37,2058,1100,2160,3968],3711,4095,37,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1550])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_3 : Solves [3,3,3] ⟨[38,2058,1100,2160,3968],3711,4094,38,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1500])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_4 : Solves [3,3,3] ⟨[41,2058,1100,2160,3968],3711,4095,41,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_5 : Solves [3,3,3] ⟨[67,2058,1100,2160,3968],3695,4095,67,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100000600660,0x1204fee68f438d877187a3769c322d556c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_6 : Solves [3,3,3] ⟨[515,2058,1100,2160,3968],3951,4095,515,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1555555555f0ff0ff0ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_7 : Solves [3,3,3] ⟨[517,2058,1100,2160,3968],3951,4095,517,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0f00f0ff0ff0ff0,0xdc44a6bc8dec6a29802a406f6e596666c,0x1555555556f6fffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_8 : Solves [3,3,3] ⟨[518,2058,1100,2160,3968],3951,4094,518,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x155555556666fffffff06f6f6fffff0f0f0ff0ff0ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_9 : Solves [3,3,3] ⟨[521,2058,1100,2160,3968],3951,4095,521,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f0f0f0f005555556f6ffffffff06666fffffff06f6f6fffff0f0f0ff0ff0ff00,0x1ffffffff0fffffffffffffffffff0fffffffffffffffff0fffffffff0fffffff,0x10ffffffffff0fffffffffff,0xc1ce89d45a7d850c64001d32a8fb7966c,0x10fffffff0ffffffffffff0fffff7ffff,0x104ca425fffa7ee585a6b8755c3dc2666c,0x10ffff,0x104765489bff8878e53b94255c3dc2666c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_10 : Solves [3,3,3] ⟨[545,2058,1100,2160,3968],3967,4095,545,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000f0fff00f00000,0xdc44a675086068f61c1a345edcbf5b76c,0x1ffffffff06f6ff6ffffffffff06f6ff6fffffffffff06f6ff6ffffffffff0ff0,0x1f0ffffffffff055555555f666ff5ffffffffff0ffffffffffffff06f6ff6ffff,0x10ffffffffff0ffffff7ffffffffff,0x1040a85992246d7b0c193d80493d9c836c,0x10ffffffffffffffffff0ffffffffff,0x10418198d4590844cdffa236dabd9c836c,0x10f,0xc083bab7a7344847e51f4d14bcd9c836c,0x1555])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_11 : Solves [3,3,3] ⟨[546,2058,1100,2160,3968],3967,4094,546,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000f0ff0f0fff00f00000,0x101c2a6200d910aae5d534233a1769b76c,0x106f6ff6f6fffffff0ffffff06f6ff6f6fffffffff06f6ff6f6f66ffffff0ff0f,0x1f0f05500f6f6ff6f6fffffffff0fffffffffffffff06f6ff6f6ffffff0ffffff,0x1ffff0fffffff0fffffffffff0555566666555fffff0fffff0fff0ffff0ffff0f,0x10ffffffffffffff0f6666ffff,0x124e990372ba02c5b98e756bbc6b5c1b6c,0x10fffffffffffff0fffffffffffffff0,0x124b19f6a9a46348bdb74b0fa9bfbc1b6c,0x1fffffffff0ffffff7ffffffffffff0ff7fffffffffffff0fffffffff05555fff,0x10f,0x104c134d461b89d12df8aea2796c78836c,0x10fffffff,0x103dd45c4862d175b94878881b23e8836c,0x10ffffffff0ff,0x10395ab1ec4ac8cc1e9266a2e46070836c,
    0x10fffffffff,0x103dd45c27720767e9635d002f0ae4836c,0x10ff,0x103dd42f41b0145dd23a0d2b768ae4836c,0x1fffff7ffffffffffffff0ff7ffffffffffffff0fffffffffffffffff0ffffff0,0x10ffffffffffff0ff,0x12615195c5040ebc511a76cef2221c836c,0x10ffff,0x143a5c03892c1b96dd4ce781d6d314836c,0x10fff,0x10312d52ed5da0da41c318da2a261c836c,0x10fffffffff0ff,0x125d89d8e470d29899a88559293e1c836c,0x10fffffffff,0x12531274e8634634a2a93f6853b41c836c,0x10ff,
    0x1032b1a508446d151b0b6628a3031c836c,0x1fff7fffffffffffff0fffffffffffffffff0ff7ffffffffffffff0fffffffff0,0x10fffffffffffffff0ff,0x1437d6d171679b4b96ba8091b9c2fc1b6c,0x10ffffffffff0fff,0x125187adcb838440ec44ad137697bc1b6c,0x10fffffff,0x124f5e8c7d0d7a636679698fc14afc1b6c,0x10ffffffff0fffffffffffffffffffff0f,0x1255142ec757fae80a09a926b5915c1b6c,0x10fffffffff,0x1251878ab4fb467bc286fdde3304cc1b6c,0x10ff,0x125ca38d2a87726b38203dc22964cc1b6c,0x155])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_12 : Solves [3,3,3] ⟨[548,2058,1100,2160,3968],3967,4094,548,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100000f0ff0fff00f00000,0x100d5a511bd38cd47bba5bbc3d555e086c,0x106f6ff66ffffffff0fffffff06f6ff66ff66fffffff06f6ff66fffffffff0ff0,0x1ffffff0f6f6ff66ffffffffff0fffffffffffffff06f6ff66fffffff0fffffff,0x1fffff055566666555fffff0fffff0fffff0ff0ff0ff0f05500ff6f66f66fffff,0x1fff0fffffffffffffff0fffffffffffffff0f6f66ffffffff0ffffff0fffffff,0x10ffffffffff,0x10353d907344bc92228cfc57cbccb8a06c,0x1ffff0fff6f6ffffffffff0fffffffff0fffffff0fffffff0ffffffffffff0fff,0x1fff0ffffffffffffff0fffffffff0555fff0ff0fffffffffff0fffffffffffff,0x10fffffffff0ffffff7ffffffff,0x103dd4749a391f5c8d98c88a1b6e78d46c,0x10ffffffff,0xe37660a78c065da7af607c9c493e8d46c,0x10fffffffffffffffffff0f,0x104181d361907203cde44fef6634e4d46c,
    0x10f,0x104ca4464d10b1ba7f0a8348bac4e4d46c,0x1ffff7ffffffffffffff0ffffffffffffffff0ffffffffffffffffff0fffffff0,0x10ffffffffffff0fff,0xe280543d49ff254f45373d14755a8d46c,0x10fffff,0x9e037206f09092d8fed389ba06b14d46c,0x10fff,0xe280543d5149aedb491f2914755a8d46c,0x10fffffffffffffffffff0f,0xc0b5ee9fc7d00d0f8cbfde32437a8d46c,0x10f,0xc2196d9894129da0e3849fe6db6a8d46c,0x1fff7fffffffffffff0fffffffffffffffff0fffffffffffffffff0fffffffff0,0x10ffffffffffffffff0ff,0xe020fb4a933f4684fe434c17228f8a06c,
    0x10ffffffffff0ff,0x103c56630f6a06c76f70ef78bad7b8a06c,0x10ffffffff,0x10400a5fff5a18d544bd2eb7c568f8a06c,0x10ffffffffffffffffff0f,0x103c567a7d4a7a89afa553bab444c8a06c,0x10f,0x104b266284372c04433a65da8064c8a06c,0x1fffffffffff0ffffff7fffffffffffff0ffffffffffffffffff0fffffffffff0,0x15f0f0ffffff0fffffffffffff0f0ffffffff0fffffffffff000fff7ffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_0 : Solves [3,3] ⟨[7,552,2058,1100,2160,3968],3967,4095,7,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_1 : Solves [3,3] ⟨[19,552,2058,1100,2160,3968],3967,4095,19,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_2 : Solves [3,3] ⟨[21,552,2058,1100,2160,3968],3967,4095,21,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_3 : Solves [3,3] ⟨[22,552,2058,1100,2160,3968],3967,4094,22,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_4 : Solves [3,3] ⟨[25,552,2058,1100,2160,3968],3967,4095,25,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_5 : Solves [3,3] ⟨[35,552,2058,1100,2160,3968],3967,4095,35,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_6 : Solves [3,3] ⟨[37,552,2058,1100,2160,3968],3967,4095,37,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_7 : Solves [3,3] ⟨[38,552,2058,1100,2160,3968],3967,4094,38,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_8 : Solves [3,3] ⟨[67,552,2058,1100,2160,3968],3967,4095,67,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000,0xdf0b439a845fb2b71690dc73a0df9296c,0x1ff0ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_9 : Solves [3,3] ⟨[259,552,2058,1100,2160,3968],4095,4095,259,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1666666666666ff0ff0f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_10 : Solves [3,3] ⟨[261,552,2058,1100,2160,3968],4095,4095,261,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x166666666666fff0fff0ff0ff0f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_11 : Solves [3,3] ⟨[262,552,2058,1100,2160,3968],4095,4094,262,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x16666666666ffff0fff0fff0ff0ff0000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_12 : Solves [3,3] ⟨[265,552,2058,1100,2160,3968],4095,4095,265,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ffffffffff0666666666fffff0fffff0ffff0ffff0ff0ff0ff00000,0xc1ce89dc6991ded60f151d32a8fad256c,0x10ffff,0x1047652a2b254df133cc63275c3fad256c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_13 : Solves [3,3] ⟨[273,552,2058,1100,2160,3968],4095,4095,273,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ffffffff066666666fffffff0fff0ffff0fff0fff00f0f000,0x104bc4929838cfa33d0c2127422718416c,0x1fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_14 : Solves [3,3] ⟨[274,552,2058,1100,2160,3968],4095,4094,274,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffff06666666ffffff0fffffff0fffff0ffff0ffff0ffff0ff0f0ff0f000,0x10f,0xc158e12633982cf3c41cded62fcb4416c,0x10fffffffffff0fffff,0x104bc492d6a40b6be2c8e1b2aff318416c,0x1fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_15 : Solves [3,3] ⟨[276,552,2058,1100,2160,3968],4095,4094,276,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f0666666ffffffff0ffffff0fffffff0fffff0fffff0fff0fff0ff0ff0f0f000,0x10fffffff,0x10400aa1442383a87bccdefdc819f80d6c,0x10fffffffffff0fffff,0xe24515e0fccfb74ae8ff2826709280d6c,0x1fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_16 : Solves [3,3] ⟨[280,552,2058,1100,2160,3968],4095,4094,280,[3,3,3,4,4,5],[4]⟩ := by
  apply replay_ok (w := [0x1005550,0x143a5c29cd27c82be25fe622ef8289956c,0x10,0x124e71c2e1c893852f3317974d77e8556c,0x100,0x9d024e068848ce3f2372d8ef91df6d56c,0x10,0xc075c1fed62d9ce6ce626427afd28556c,0x100,0xe235741d84b00b92e42f9f41b29ead56c,0x10,0xe236460c3e072e8dfe326df2d02bd956c,0x10550,0xbe24d289b6fc02ba3a34f24debbc9956c,0x10,0xe3766151de55cf6bb11d13b360dcb156c,
    0x10550,0x100cc9a9eb7359504bade9fb5c4c2de56c,0x10,0x103dd4321f42b9189d9bf5b9653f44e56c,0x10550,0xbe562f84d3ed97760fbc66992bdade56c,0x10,0x9fe685f384844cb925ee7e2319033e56c,0x10,0x101afb57f25502a23abac2165e2dade56c,0x10550,0xe32c4e45d9011b924abbe9fffccd0e56c,0x10,0xe2895e9a3ce6ecce21eb8bc94a6bfe56c,0x10,0xc1dcf0551f2ac7328544ce5aa6cd0e56c,
    0x100,0xdfc2c5d2f7d5713c15adbdf859ba3e56c,0x10555,0xdf0236994818d9ecb3b419724ccd0e56c,0x10,0xbdaebb74dce3169f5689fd26fa6bfe56c,0x10,0xc1357c2f4414d7c9290890be5eb27e56c,0x10,0x144615e472073399ce0d7637d36cd0e56c,0x10,0xc1ce89dc69e53ed78b40d40fa8d10e56c,0x155566666555])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_17 : Solves [3,3] ⟨[289,552,2058,1100,2160,3968],4095,4095,289,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100fffffff0fffffff0fffff0fffffff0ffff0fffff0ffff0ffff0fff0ff00000,0xbf11d10910ab2201e7da5554ede51c16c,0x10,0x143be731465c6ef900f2dc3465495dc16c,0x10,0x100c323ec6241f22fbc079eaebb99dc16c,0x10,0x10480323da7320e20048fb258dfd31c16c,0x10,0x10398f60529cf33f355b2645762a31c16c,0x10,0x10116aa44caf8e90cf276fd0b0565dc16c,0x10,0xbf5be0be34bb5b4ebf820656024df816c,0x10,0x1017ec3510f6b542c60a74e5bc3edf816c,
    0x10,0x104ca423ec2499eda348377c493543816c,0x10ffffffffff06666,0x1040a85a7268c0df06d29fc0493d18416c,0x10fffffffffff0ffff,0x124ecddf91c1c46ccef72d09d0bf48f16c,0x10fffffffffff0ffff,0xc12c7149cc0eb15d2f8ff96a80d8b616c,0x100ffff,0x101f4d8fc84b333998472de3bdde51c16c,0x10,0x143a5c328d51a9869cf0e925d5495dc16c,0x10,0xbe569adb953e220a413f2adebb99dc16c,0x10,0x1031cb595b92b9e7e165e0e48dfd31c16c,
    0x10,0x1033075f29b38901cdd63f115e2a31c16c,0x10,0x143a5c347488da081f7938a720565dc16c,0x10,0x1445782b4e49c68bc27666360024df816c,0x10,0xbf575a07086b6a832e922c03c3edf816c,0x10,0x1032b88b4e8401881448acbb493543816c,0x10,0x100568445049d6b45bade03b093543816c,0x10,0x1441cac1c5f9eea94607606582cfa1016c,0x10,0x125187be3a9d8f1afb965bcc9ebe7e416c,
    0x10,0x103227aabd091ba614f532628809a1016c,0x10,0xc12c714afde2073384c7785c78ce6816c,0x10,0x103d43a18a8cbd612aff72ba1d08a1016c,0x10,0x143b9ec3f4f999ffcbcbb30bb7f9a1016c,0x10,0x104856dd48b0ab8073cd401d593553c16c,0x10,0x1031d8acee43a66c2aedbd2c493543816c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_18 : Solves [3,3] ⟨[290,552,2058,1100,2160,3968],4095,4094,290,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100fffffff0fffffff0fffff0fffffff0fffff0ffff0ffff0ffff0fff0ff00000,0xe32c5364a56cbca8ad4a5e2197725c16c,0x10,0x124e71b12a5066b42aa14367c8375dc16c,0x10,0x103fbb8ff42b2ce812d41f8e0def9dc16c,0x100,0x103a207978d917d130b5c776ebb99dc16c,0x10,0x1047652b6a26c16066db7c1dc97b9dc16c,0x10,0x1048037cd5e1a89d5e67f10dafa21f816c,0x10,0x104c1386aee16e2071d68ed839641f816c,0x10fffffffff00,0x103dd47f8252c94032b85b1bb24b8b616c,
    0x10ffffffffff0666,0x10400a5b0b732a7880a7f022796bf4416c,0x10ffffffffffff0ffff,0x1040a85baa7dec9c4a693a4ef22198416c,0x10ffffffffff0ffff,0x103c497fcfa5fe4360113c9376978b616c,0x100fffff0fffffffffff0ffff,0xe32c5364a522d2ebc43e7dc187725c16c,0x10,0x124e71bd07c64bf74ccf54f038375dc16c,0x10,0x10400a5531650c251a1afa72b5ef9dc16c,0x100,0xc0e262438f0a69b0437a87aebb99dc16c,0x10,0x103ff0243172a8fc5547f561897b9dc16c,
    0x10,0x125d41b69e9104038f7a2d22afa21f816c,0x10,0x10400a5a075ef054ab4eac71b9641f816c,0x100,0x1247f6c625fa507905c9b5c9b219c3816c,0x10,0x10400a7970fb2353f7b3e0db2cf17e416c,0x1000,0x103d439ed9f390de9a4b479fb247a1016c,0x100,0x104ca4446ea98da7446bdd71b147a1016c,0x100,0x104ca4674c873b9edc2ad0c559641f816c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_19 : Solves [3,3] ⟨[292,552,2058,1100,2160,3968],4095,4094,292,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100fffffff0fffffff0fffff0fffffff0fffff0fffff0fff0fff0fff0ff00000,0xa0c58be60e6dd030f51d25a20e1698d6c,0x10,0x125c54b162df3e8c6575734674eea18d6c,0x10,0xe24025b643213cc76e6ff5f35b7a18d6c,0x100,0x103a20768bcbdca0f48a6640797ba18d6c,0x10,0x103c4974c1fe8fbc7dcb2555975ba18d6c,0x10,0xc1ce8bb08e5d3eb1796b576cb66234d6c,0x10,0xe2acc55c56269608e3d650f9744234d6c,0x10fffffffff00,0x103d43a18a9b820c86a9d3b19d0c619d6c,
    0x10fffffffff0660ffffffffff0,0x103dd4737afd0376de89908a1b6df80d6c,0x10ffffffffffff0ffff,0xe2b6a3226466dce7b4526114755280d6c,0x10ffffffffff0ffff,0x103c567c456683e1b2e5fc78bad7619d6c,0x100fffff0fffffffffff0ffff,0x9fd88cf84835ba749213b3800e1698d6c,0x10,0x10400a9c8d51e757bb98075a14eea18d6c,0x10,0xc11da173dc32429b5bdf39a35b7a18d6c,0x100,0x1038a2a765b4230f7621bc15a97ba18d6c,0x10,0x104c139269edfbd97abdbec9075ba18d6c,
    0x10,0x1047654dfa14389edb07b26b6b66234d6c,0x10,0xe2acc67538ae90e13f95e741744234d6c,0x100,0x104bc4a43eb8ba09f0d3acb6c74d534d6c,0x10,0x10400a9c65c24a89f0da355b0ad1820d6c,0x1000,0x1040a8ac75762ea77ed0e472dd06820d6c,0x100,0x104c13926f2195a41794a19a7047a4cd6c,0x100,0x103c49577fb276f7f715687a1b66234d6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_20 : Solves [3,3] ⟨[515,552,2058,1100,2160,3968],3967,4095,515,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffff0ffff7f7fffffffff0fffff7ffffffff0fffff7ffffffff0ff0ff0f000,0x100ffffff7ffffffff0fffffff7fffffffff0ffffff7ff,0x100fd7dfb5e35d8482180cadb4c354f56c,0x10,0x104765284354fe9829ffc7e7fbc6abf56c,0x10,0x100fd7dfb5e35de9fca982305f4cd4f56c,0x10,0x1032b85d6e5f68d61715e378573febf56c,0x10,0x9d1afaa63937b99c5c2bc8b0f5971356c,0x10,0x103c496d0b3622aa2ad82722aaaadbf56c,0x10,0x1014307e3f2ddba2895b50f5c84809756c,0x10,
    0x143a5478b527315ddf67d49471e9be756c,0x10,0x10389558a0f4aa368b00a50848ccfe756c,0x10,0x1047656f8234bea8dc45a7d8a81661356c,0x1077777,0x9c693945f6d2083ea0ec2cd8f5971356c,0x10,0x1048036f0824254312ce576f6aaadbf56c,0x10ffffffffff0,0x144663dd071ef25fd7387bfc602cde056c,0x10fffffff,0x10203a7c800259b3d290c96f402cde056c,0x10ffffff0,0x143be732358d8a8a7785cd08ddb95e056c,0x10fff,
    0x125312b166dca9f5e8b95a0d7faa1e056c,0x10fffff,0x144a5ad6996c088956b9e4ba5db95e056c,0x10ff,0x125312bd1d10896d0fb35be85faa1e056c,0x10fffffffff0,0x103dd45c0ecf739d471f288a1b6e4b956c,0x10fffffff,0x103c495585973050bcc09c7a1b6e4b956c,0x10fffffffffff0,0x144ab719593146feb4db0a2bf08a4b956c,0x10fffffff,0x101eaf81adb8d33575e137ebf08a4b956c,0x10fffffffffff0ff,0xa07aa79d51dde9ee8f5a8fc829e05256c,0x10ffffffff,
    0xa0b5e8c4077f182ccb20e4c829e05256c,0x1ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_21 : Solves [3,3] ⟨[517,552,2058,1100,2160,3968],3967,4095,517,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10fff7ff7ffffffffff0fffff7fffffffff0fffff7ffffffff0fff0ff0ff0f000,0x100fffffff7ffffffffff0ffffff7fffffffff0ffffff7fffffffff,0x100fde5dc70350cfcf7bad24ffbee4f56c,0x10,0xc158e124fba8ffc67ed74ec17f79af56c,0x10,0x100fde8e8ace4c972d97450b6cbe54f56c,0x10,0xc07aafc9d171d0f28b3eff97990daf56c,0x10,0x10173fcaf16638716d2597c7952e54f56c,0x10,0xbf5bde3dbc51449dec36a4e7101de756c,0x10,0xe2acc14935924c76a4202cf64d05bf56c,0x10,
    0x1010d1fb183186f95e687b57a26d89756c,0x10,0x101398f8cb9649507bf3833edc0f3e756c,0x10,0xc20a9da4f31debc27afb6f502f6fe756c,0x10,0xc0e25f740b67c196ed0fc2289fc61356c,0x1077777,0xbf5be0ccfb3a65a765f94e89101de756c,0x10,0xe36d528d3868adacdaacd2b64d05bf56c,0x10fffffffffff0,0x1010d1f26dccf8e87a4eec3afc46de056c,0x10fffffff,0xbe6a57dfa4a59e5f47ac995dc46de056c,0x10ffffffffff0,
    0x10400a5b1fe8ec009b3d91a2796c1e056c,0x10fffffff,0x104c136f5ece574b7dadb0c5596c1e056c,0x10fffffff0,0xbe1b5b1d3d09c2cba9b2396fc504b956c,0x10fff,0xc12c711ac129c1bff2d4f76274c4b956c,0x10fffff,0xdf82fc88e09d9b0ce9b3894ec504b956c,0x10ff,0xe2acc37ac4437ab5ff9a155274c4b956c,0x10fffffffffff0,0x101ff2078f6d936686c3ac76274c4b956c,0x10fffffff,0x101eb60c7f90eee47ddc8155274c4b956c,0x10fffffffffff0ff,
    0xa0b6b7e474f721d5f4853097c6005256c,0x10fffffff,0xa004fbd25a2daa3db0886a97c6005256c,0x1ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_22 : Solves [3,3] ⟨[518,552,2058,1100,2160,3968],3967,4094,518,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0fffff7ffffffffff0fffff7fffffffff0fffff7ffffffff0fff0ff0ff0000,0x100fffffff7ffffffffff0fffffff7ffffffffff0fffff7ffffff,0xc1d8696ec55bf1466fd04149c9e17f56c,0x10,0xe2b6a324672a895d2ce1fa42f8a36f56c,0x10,0xe1cd5a46209c52e1e44429b5fcd77f56c,0x10,0xc07aaeef5ad6679a1fc78fe4ca766f56c,0x10,0xc1dcf0541b8a5f607d195401e6d77f56c,0x10,0xe32c50094173bf1a2b7e721d6586a756c,0x10,0xc162bebc3b136c1e2e31f534e26fd356c,0x10,
    0xc2196c2225836029414e5e21089cfb56c,0x10,0xc162bebbbf021d98fcb08f6022162756c,0x107777700,0x104ca46a4e64b66e6e868b4ae6586a756c,0x10,0xc07aad796d3dfabcd510e934e26fd356c,0x10ffffffffff0,0x104c134f39782ae10de061c0493d42056c,0x10ffffff,0xc07ab1212b5b7a8275b212c493d42056c,0x10fffffffffff00ffffffff0fffffffffff00ffffffff0fffffffffff0,0xe2b6a32537c6511cf66e81147557b956c,0x10ffffff,0xe28054f748454b05a9c844247557b956c,0x1ff0ffffffff0fffffffffff0ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_23 : Solves [3,3] ⟨[529,552,2058,1100,2160,3968],3967,4095,529,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffff0fffff7ffffffff0fffff7fffffffff0fffff7ffffffff0fff00f0f000,0x100fffffff7ffffffffff0fffffff7ffffffffff0ffffff7fffff,0xe0a0f531463f6bcb42a85d3f082adc16c,0x10,0x10400a5834a705e31415c7e7e258f1c16c,0x10,0x100fde8e8ace4c972d97450ba3b49dc16c,0x10,0x100fe4fdd17b2ede7b2f823096431dc16c,0x10,0x10322786c7339b8812dfe3783dd231c16c,0x10,0x14416d5c30a46f5d3a5597c7cc249dc16c,0x10,0x10143067e1e3824321a991a9f1e79f816c,0x10,
    0x101398d8b61aa006e758b2d7fc0d1f816c,0x10,0x1040a857b1d9dbbf3366fae2421f43816c,0x10,0x1017ebed1002baaca639e5e2021f43816c,0x10,0x10385378e4f76e79369b3ecab0ce53c16c,0x10,0x1038a2816ad2fa918becfc251d87a1016c,0x1077777,0x101b997aa2afe804eb2f5b6fa1e79f816c,0x10,0x101e671773055f1a408fcd2b9c0d1f816c,0x10,0x1040a857999e02b284a6da93421f43816c,0x10ffffffffff0,
    0x143dc6670cec8bf04f32c29555678b616c,0x10fffffff,0x14417b7cdf203405d8372c3835678b616c,0x10ffffffffff0,0x10400a5b1fe8ec009b3d91a50cf75dd16c,0x10fffffff,0x103fbb7e7736bb5f6d29b0c7ecf75dd16c,0x10ffffffffff0,0x103c07a1bc2a8821bbc54f78bad78b616c,0x10fffffff,0x10400a9f60d0aa571611a157bad78b616c,0x10fffffffffff0,0x14417b9ff5e4184903f3ac78bad78b616c,0x10fffffff,0x1449329996b47c867ddc8157bad78b616c,0x10fffffffffff0ff,
    0xa0b6b7f40fc772b5594530c1d2248f16c,0x10fffffff,0xa000088bc8a5ec3db0086ac1d2248f16c,0x10ffffffff0ff,0xc162bce2ea9fc19181d0a93422718416c,0x1fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_24 : Solves [3,3] ⟨[530,552,2058,1100,2160,3968],3967,4094,530,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0f000,0xdf6ed4c7d7d9e9a6a843fac731dc7b16c,0x1ffff0fff7f7ffffffffff0fff7f7fffffffff0fff7f7fffffffff0ffff0ff0f0,0x100fffff7f7fffffffffff0ffff7f7ffffffffff0ffff7f7fffffff,0x104bb76a18dc3e6f0c55fe6280b5f1c16c,0x10,0xc11ccc86e9545bf4d140cadebb99dc16c,0x10,0x10393362d5d7ed17384de5fbd2485dc16c,0x10,0xc1357a40dab35e42248cc1d0ec65dc16c,0x100,0x103c4960402daf8084299b19870c5dc16c,0x10,0x124f5e9de38f18884ad73c1dc8cadf816c,0x10,
    0xc162c06eb7a601ca00312f2a2f4df816c,0x100,0x104bc44e813553a891acb92d6feb43816c,0x10,0x126057b2e8a77e962a734717e985a1016c,0x10777770,0x124f5e9c17ddcb3fe6b6e09008cadf816c,0x10,0x1040a89deafabc6d4011ea4842f4df816c,0x10fffffffffff00,0x1255e6e63fedbbd30587ec44fec45dd16c,0x10fffff7,0x1040a89238e45867e46dc99fdec45dd16c,0x100,0x103c84aafb8cdc28a833ef48d2e571c16c,0x10,
    0xe275a0cf52a18a8f6bcd705c36c0dc16c,0x10,0x1246bac652f7f194102f2eb9cf1a31c16c,0x10,0x10480327eaae935125898a6e57eecdc16c,0x10,0x125583f6f12d52a23a485ab98f21cdc16c,0x10,0x104181b1559a20acad042cebc2f74f816c,0x10,0xe2ae6a16f96b1afb7137e08ab0a4f816c,0x100,0x124709a2f577376cf2bb8ca2371f43816c,0x10,0x125cf28616c622300888bb2d5306e1016c,0x1000,
    0x1251d68f542e40a637ab6dd4a94fbe416c,0x10777,0x103c9848c88c14d3fc5317a1db0a4f816c,0x10,0x1247520d63bd4aebc79b1153771f43816c,0x10,0x103c984ab78a491887c11fa32306e1016c,0x10ffffffffffff00fffff0f0fffffffffff000,0x125145de62da144fdd311ccfe8858b616c,0x10f,0x125cf2861c9f8f6e6007d73b3986cb616c,0x10ffff,0x1040a89233b0feef7a08b80ac8858b616c,0x10,0x103c984ab78a8a65bd27c796b986cb616c,0x10fffffffff0ff0ffffff0f0ffffffffffff0f,
    0xc1d86b60f9c8cd2b008ca4842fcb4416c,0x10f,0x103c984bbc5a8abbde48fba1db1224416c,0x1fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13_25 : Solves [3,3] ⟨[532,552,2058,1100,2160,3968],3967,4094,532,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0f0f000,0xdf791e14b13fe5fc2eb5fa263df0b7d6c,0x1fffffff0ff7ff7ffffffffff0ff7ff7ffffffffff0ff7ff7ffffffff0fff0ff0,0x100ffff7ff7fffffffffff0fff7ff7ffffffffff0fff7ff7ffff,0xe2b6a5859736f4b58cf85d3fc86298d6c,0x10,0x103c56a341ab3e03d6e5ad25284aa18d6c,0x10,0x103c568024a3c0bf275a1595c5f7a18d6c,0x10,0xc0e25f61f287f7939a582199c6da18d6c,0x100,0x103ff027d52597d228c7354fda0fa18d6c,0x10,0x1040a87c98c072bd0e3b9192f812234d6c,0x10,
    0xc12c6f34c5753973d1e4cbbe9f8234d6c,0x100,0xc0ec419dbffc6ef1460a9da1701534d6c,0x10,0x1038a28340b34005549d83dddd85820d6c,0x10777770,0x1048034cfa6cc787b4ef5b58a812234d6c,0x10,0xc0f12f684c0ec9b6c266edd89f8234d6c,0x10fffffffffff00,0x103d438c1582e32ae246e396a80d619d6c,0x10ffff7f,0xc162be4f2734c28a7f31edd880d619d6c,0x1000fffff7f0fffffffffff0,0xe27674ffb1a14c25dc6d8b62396e98d6c,0x10,
    0x1047b44d3998d23e511822ef4b10118d6c,0x10,0xe2b1b34864a7111bc3cdc55ad40418d6c,0x10,0x1031cb827960decc0ae12d63a9e0118d6c,0x10,0x1040a87013db5198048d7fe53ee0118d6c,0x10,0x103ca59684b56c6d8e5ff150bedb934d6c,0x10,0xe2b6a2b7e045be3cc3087664ac8934d6c,0x100,0x103ca5a423baeccb98611abf162d534d6c,0x10,0x1040a87207355ba94b71019fdfc1c20d6c,0x1000,
    0x1031d88a00dd5f08c44515db59b8c20d6c,0x10770,0xe27674ff40193498eb0dc6dbedb934d6c,0x10,0xe27675d97b62af10fbc7b3ce62d534d6c,0x10,0xe2b6a2b7b4625bc93adcc04efc1c20d6c,0x10ffffffffffff000,0x104c13744405d3cd36b24f5a63db8f2d6c,0x10ff,0x1031d87e4a7114fd6af20ca1cac0cf2d6c,0x10fff,0x103c56a46b9e9e45664d5e8963db8f2d6c,0x10f,0x1040a8a0d059ca9079d978a1cac0cf2d6c,0x10ffffffff00f0ffff0ff0ffffffffffff0,
    0x104bb74c034500bef0b4f758a819f80d6c,0x10ff,0xe27673b84a9429129fefc6dbee3680d6c,0x1ff])
  decide +kernel

private def children_check_2_20_13 : List Node :=
  [⟨[7,552,2058,1100,2160,3968],3967,4095,7,[3,3,3,4,4,5],[]⟩,
    ⟨[19,552,2058,1100,2160,3968],3967,4095,19,[3,3,3,4,4,5],[]⟩,
    ⟨[21,552,2058,1100,2160,3968],3967,4095,21,[3,3,3,4,4,5],[]⟩,
    ⟨[22,552,2058,1100,2160,3968],3967,4094,22,[3,3,3,4,4,5],[]⟩,
    ⟨[25,552,2058,1100,2160,3968],3967,4095,25,[3,3,3,4,4,5],[]⟩,
    ⟨[35,552,2058,1100,2160,3968],3967,4095,35,[3,3,3,4,4,5],[]⟩,
    ⟨[37,552,2058,1100,2160,3968],3967,4095,37,[3,3,3,4,4,5],[]⟩,
    ⟨[38,552,2058,1100,2160,3968],3967,4094,38,[3,3,3,4,4,5],[]⟩,
    ⟨[67,552,2058,1100,2160,3968],3967,4095,67,[3,3,3,4,4,5],[]⟩,
    ⟨[259,552,2058,1100,2160,3968],4095,4095,259,[3,3,3,4,4,5],[]⟩,
    ⟨[261,552,2058,1100,2160,3968],4095,4095,261,[3,3,3,4,4,5],[]⟩,
    ⟨[262,552,2058,1100,2160,3968],4095,4094,262,[3,3,3,4,4,5],[]⟩,
    ⟨[265,552,2058,1100,2160,3968],4095,4095,265,[3,3,3,4,4,5],[]⟩,
    ⟨[273,552,2058,1100,2160,3968],4095,4095,273,[3,3,3,4,4,5],[]⟩,
    ⟨[274,552,2058,1100,2160,3968],4095,4094,274,[3,3,3,4,4,5],[]⟩,
    ⟨[276,552,2058,1100,2160,3968],4095,4094,276,[3,3,3,4,4,5],[]⟩,
    ⟨[280,552,2058,1100,2160,3968],4095,4094,280,[3,3,3,4,4,5],[4]⟩,
    ⟨[289,552,2058,1100,2160,3968],4095,4095,289,[3,3,3,4,4,5],[]⟩,
    ⟨[290,552,2058,1100,2160,3968],4095,4094,290,[3,3,3,4,4,5],[]⟩,
    ⟨[292,552,2058,1100,2160,3968],4095,4094,292,[3,3,3,4,4,5],[]⟩,
    ⟨[515,552,2058,1100,2160,3968],3967,4095,515,[3,3,3,4,4,5],[]⟩,
    ⟨[517,552,2058,1100,2160,3968],3967,4095,517,[3,3,3,4,4,5],[]⟩,
    ⟨[518,552,2058,1100,2160,3968],3967,4094,518,[3,3,3,4,4,5],[]⟩,
    ⟨[529,552,2058,1100,2160,3968],3967,4095,529,[3,3,3,4,4,5],[]⟩,
    ⟨[530,552,2058,1100,2160,3968],3967,4094,530,[3,3,3,4,4,5],[]⟩,
    ⟨[532,552,2058,1100,2160,3968],3967,4094,532,[3,3,3,4,4,5],[]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_20_13 : children ⟨[552,2058,1100,2160,3968],3967,4094,552,[3,3,4,4,5],[]⟩ 3 true = children_check_2_20_13 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_13 : Solves [3,3,3] ⟨[552,2058,1100,2160,3968],3967,4094,552,[3,3,4,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[552,2058,1100,2160,3968],3967,4094,552,[3,3,4,4,5],[]⟩ 3 true, Solves [3,3] q
  rw [eq_children_check_2_20_13]
  intro q hq
  simp only [children_check_2_20_13, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_20_13_0
  · exact check_2_20_13_1
  · exact check_2_20_13_2
  · exact check_2_20_13_3
  · exact check_2_20_13_4
  · exact check_2_20_13_5
  · exact check_2_20_13_6
  · exact check_2_20_13_7
  · exact check_2_20_13_8
  · exact check_2_20_13_9
  · exact check_2_20_13_10
  · exact check_2_20_13_11
  · exact check_2_20_13_12
  · exact check_2_20_13_13
  · exact check_2_20_13_14
  · exact check_2_20_13_15
  · exact check_2_20_13_16
  · exact check_2_20_13_17
  · exact check_2_20_13_18
  · exact check_2_20_13_19
  · exact check_2_20_13_20
  · exact check_2_20_13_21
  · exact check_2_20_13_22
  · exact check_2_20_13_23
  · exact check_2_20_13_24
  · exact check_2_20_13_25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_14 : Solves [3,3,3] ⟨[577,2058,1100,2160,3968],3951,4095,577,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffff066ffffff0ffff066fff66ffff066fffffffff0ff0f0ff0f0f066f0fff00,0x1fff0ffffffffffff06f6f66f66ffffff0ffffffffff0fffffffff066ffffff0f,0x1ff6fffffff0fffffffffffff06ffffffffffffffff0ff66ffffffffff06fffff,0x1ff0ffffff0ffffffff0fffff0fffff0fffff0fff0fff0fff0ff0000006ffff66,0x100ffffffff0ffffff,0xbf11d05e667c59bd9fbe9c100952d086c,0x10666,0x1438330ed01d71d6d379b5c0797ba5086c,0x10,0x100cd017cd3f43bda99c02373429a5086c,0x10,0x1040a84f64c749aaba6ee7edc61e45086c,0x10fffffffff0666,0x10112221e11825aeae11dcb377fd65186c,0x10ffffffffff0,0x104c136fe470c9921f0131fa214b65186c,
    0x10ffffffffff0,0x103d43938c76bc386d00d3b0204b92a86c,0x10fffffffffff06,0x10203a95867e2b6faa9749abf089fb886c,0x10fffffffffff0ffff,0x101ff207f65ca75044a72676274bfb886c,0x10fffffffffff0ffff,0xe2b6a65fb558c296319ccd147552b886c,0x10fffffffffff0ffff,0x14417b9c79975802e1f66878bad765186c,0x10ffffffffffff0fffff,0x125145e8c35b2ff8149c1d4fe88565186c,0x10f,0x125312b06b1a2c3edb7ce3bb3986a5186c,0x10ffffffffffff0fff,0x104c136fdf3e85220be89e5a63db92a86c,
    0x10ff,0x1031d89d003f472b8d862ea1cac0d2a86c,0x10fffffffffff0fffffffffffff0ffff05ff,0xe2b6a4d8963f617fbcd73d14755a8d46c,0x10ffffffffff0fffffffff,0xe0a9ff83e04df40c3bba4f132fdd4d46c,0x10fff,0xc1d86d63ce5cf348a0349fe6db6a8d46c,0x1fffffffff0ffff7fffffffffffffff0fff7fffffffffffffff0ffffffffffff0,0x10fffffffffffff0ffffffffffff,0x1253127db436a7c1a9717f07614bb8a06c,0x10fffffff,0x124f5e80c8f2c7d3a2d0314fcca4f8a06c,0x10ffffffffffff0f,0x124ae5086011a4571f9015e1b9bb58a06c,0x10fffffffff,
    0x124baa83db7c9be3b2313789f9b8c8a06c,0x10,0x14347efceb7ed8e9d76c5b89f9b8c8a06c,0x10f,0x124a6e84df5bd1ab61b4c22d8638c8a06c,0x10ff0fff0ff00000066,0xdc4577d711177e2590dd06b16797ef86c,0x1ffffffffffff0ffffffffffffffff0ffffffffffffffff0fffffffffffffff0f,0x1fff0ffffffffffffffffff0ffffffffffffffffff0ffffffffffffffff0fffff,0x1ff0ffffffffffffffffffffff0ffffffffffffffffffff0ffff7ffffffffffff,0x10fffffffffff,0x103227774a0864bf4f66de57e8345b086c,0x10fffff7ff,0x1040a86b35dbb668ebddc0546cdcb8486c,0x10fffffffffffffffff0,0x1033147b4f9bcf2882ed1e469a38d0386c,
    0x10ffff,0x103c07921c8253d392518cb1b8b8d0386c,0x10f,0x1033147668cd40a752f79e157a38d0386c,0x10ff0fff0ff0000006ffffffffffffffff0,0x11f63c046e0e302da1f55f9af4eccef86c,0x1ffffffff0ffff7fffffffffff0ffff7fffffffffff0ffff7fffffffffff0fff0,0x1f7ffffffffffff0ffffff7ffffffffffff0fffff7fffffffffff0fffff7fffff,0x100fffff,0x9dbdebd52deb52ac126f7f920952d086c,0x10,0x100fde6b6e79979347a3a144e74265086c,0x10,0x100fe4fdd17b2e79009e0b9a35b7a5086c,0x10,0xe271837da9af1ea39636543ace345086c,
    0x10,0x100fde8e8ace4c972d974415a97ba5086c,0x10,0x100fe4fdd17b2ede7b2f7deb3429a5086c,0x10,0xe28053713a865ac3a03233cc61e45086c,0x10,0x10203a76cd9e729932c95a1a408226c86c,0x10,0x10174e1c62112c5b5aec5e74174426c86c,0x10,0xe2805371667306be0052330474d56c86c,0x10,0x1017ec1cdcba7de80ebc4cb6c74d56c86c,0x10,0x1448e3bcf6723ecd2999855b0ad185886c,
    0x10,0x104ad772622b397e984106d7887f85886c,0x10,0x10400a92b24b6952b1891bdf63d7a8486c,0x107777,0x1445780548d39add02bd77ebf08226c86c,0x10,0x101eb617335aa7d6e362a155274426c86c,0x10,0xe2b6a4d89d89ecb86638042474d56c86c,0x10fffffffffffff0,0x143b4e8c3294cb84bb79a47317fd65186c,0x10fffff7,0x10112215cbdd606ebf25efadf7fd65186c,0x10fffffffffffff0,0x103c56a4642d833f6ca32c07614b65186c,
    0x10,0x100fdfa7724ee72c8e85163c637f65186c,0x10ffffff,0x10400aa153e0ba12b2ad10e6614b65186c,0x10fffffffffffff0,0x103c0796080e4b7a30334e30204b92a86c,0x10fffffff,0x10400a93acb46daf8a7fa00f204b92a86c,0x10fffffffffffffff0,0xa0b6bb9c745859f2d272a0216b650386c,0x10fffffff,0xa004fc2fa7d2a9a562129f216b650386c,0x10fffffffffff0ff,0xe28053b379c43b7d49f804247552b886c,0x10ffffffffffff0ffff,0x1048034326c05bc1e56ff80ac88565186c,
    0x10f,0x1251d6a9b0250c292acfa396b986a5186c,0x100ff,0x9dbdea359843078cc253351c2e8ed086c,0x10,0xdef854ed7754e4de8c2d411bfd415086c,0x10,0xe0a15daf339435e21b36dcf11f445086c,0x10,0x143be71ca46e7a5d98ec498a2b1115086c,0x10,0xdf0c7f3b7eb422ec737f18213a315086c,0x10,0xe1ce94f76ed50d375895fce340245086c,0x10,0x10203a8374ad29bae8f8fbc9c48b96c86c,
    0x10,0xdef8beff1468697997fa4f10d6996c86c,0x10,0xe1c9a447927a403659d7e06844d56c86c,0x10,0xdf029f439e307a801518206844d56c86c,0x10,0x1016ff26e99bb8da527f04f30262c5886c,0x10,0x103c0789f86888127c42e675e880c5886c,0x10,0xe2a7d33bc67dcbcb16131d7bdbb50886c,0x10,0x10056836731efe493112de1917f8c5886c,0x10,0x10313a91efc2d5174dafc6ae8c06c5886c,
    0x10,0x104c137dbe5899c8adaa9f9c0e08e8486c,0x10,0x9f16579a24c16aabebab6db3e2c2b086c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_0 : Solves [3,3] ⟨[7,578,2058,1100,2160,3968],3951,4095,7,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_1 : Solves [3,3] ⟨[35,578,2058,1100,2160,3968],3967,4095,35,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1666])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_2 : Solves [3,3] ⟨[37,578,2058,1100,2160,3968],3967,4095,37,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1660])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_3 : Solves [3,3] ⟨[38,578,2058,1100,2160,3968],3967,4094,38,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1600])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_4 : Solves [3,3] ⟨[41,578,2058,1100,2160,3968],3967,4095,41,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff00000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_5 : Solves [3,3] ⟨[259,578,2058,1100,2160,3968],4079,4095,259,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x166666666fff0ff0ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_6 : Solves [3,3] ⟨[261,578,2058,1100,2160,3968],4079,4095,261,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x16666666ff0fff0ff0ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_7 : Solves [3,3] ⟨[262,578,2058,1100,2160,3968],4079,4094,262,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1666666ff0ff0ff0ff0ff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_8 : Solves [3,3] ⟨[265,578,2058,1100,2160,3968],4079,4095,265,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10fffffff066666ff0ff0ff0ff0ff0ff00,0xa0c986600ae1b65ac20eb0b043db7f56c,0x1f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_9 : Solves [3,3] ⟨[289,578,2058,1100,2160,3968],4095,4095,289,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1666ffffffffffffff06666666ffff0ffffff0fff0ffff0ffff0fff0ff00000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_10 : Solves [3,3] ⟨[290,578,2058,1100,2160,3968],4095,4094,290,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100fffff0ffffff0fffff0ffff0fffff0ffff0fff0ff00000,0x103c2206abd5f4b66b6da6150a5455c16c,0x1066,0x103c4979b1fd4c423ac2763916da95c16c,0x10,0x124b06303806f3b2f53305ad84ceb1c16c,0x10ffffff06666,0x124e991ad7c434288f3135fbe7fb2b616c,0x10ffffffff0666ff,0x10386ddaea70f6541021e722e45fec416c,0x10fffffffff0ffffff,0x104bffd557b5f8e294112799293d98416c,0x10ffffffff0ffffff,0x103fd5f0d83c17a5265b55a6b5912b616c,0x166ffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_11 : Solves [3,3] ⟨[292,578,2058,1100,2160,3968],4095,4094,292,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x106fffffff0fffffff0fffff0ffffff0fffff0fffff0ffff0ffff0fff0ff00000,0x1fffffff0ffffffffffffffff0fffffffffffffff066fffffffffff0fffffffff,0x16fff0fffffffffffff0ffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_12 : Solves [3,3] ⟨[296,578,2058,1100,2160,3968],4095,4094,296,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f00000,0x9f8d3cb430b8e4b203fc834d57623496c,0x10fffffff0fffff0fffff0fffff0fff0fff0fff0,0xa08e422d8c8f6b63bff9a71443f2fd96c,0x100ffffffff0ffffffff0ffffff0,0x9fc8eb2c2482ba0abbaed149df84d596c,0x10666,0x9fc8e77d5abd32ad4f18847452f31596c,0x10,0x9fc9b9f88738562453144bdffdd31596c,0x10fffffffff06660,0x125ddd531810303feab7177a7936f5696c,0x10fffffffffff060ffffffffff00ffffffffff0,0xa07aa6ea345cca1538e8afc829d87d96c,0x10fffffffffff0ffff,0xa0b6b96323a48608e6242097c5f87d96c,
    0x10fffffffffff0ffff0fffffffffff0ffff,0xa0b6b9059d9e79a7cd0ab0c1d21f5696c,0x1ff0ff0ffffffffffff0fff0f0ffffffffffff0fffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_13 : Solves [3,3] ⟨[321,578,2058,1100,2160,3968],4079,4095,321,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0ffffffffffff0ffffffffff0fffff0fff0fff0fff0fffff0fff0fff0fff00,0x10ffffffffffff0ffffffffff0ffffffffffffff0ffffffffff,0x1035a6d723c14bf9d2e14261b9bb019d6c,0x10fffffffffffffffff0fffffff,0x1033148fde34d71328ea6ec69a38ccbd6c,0x10fffffffffffffff07f,0xa0b6b9c0e08a3c65a340a0216b64cbd6c,0x10fffff,0x9f1657f5ebe8a87d653f2db3e2e1cbd6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_14 : Solves [3,3] ⟨[517,578,2058,1100,2160,3968],3951,4095,517,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0fffffffffffffffffff0ffffffffff07ffffffff0fffffffff0fff0ff0ff0,0x10ffffff,0x10386dd8b9da4d22802666a2e46016056c,0x10fffffffffff0fffffffffffffffffffff0ffffffffff,0xa07aa6e2956abdb096673097c6005256c,0x10ffff0fffffffff,0xe05bd3499eb6800cfd093bd6a730b956c,0x10fffff,0xdf4c464b0d8fd83e50f01b26a730b956c,0x1fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_15 : Solves [3,3] ⟨[521,578,2058,1100,2160,3968],3951,4095,521,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ff0ffffffffffffffffffff0fffffffff0fffffffff0fff7fffff0ff0ff0ff00,0x10fff,0x143825e5ac10cb651b0c226828c6ba056c,0x10fff,0x125d8a136ab9e02033674559293dc2056c,0x10fffffffffffff0ffffffffffffffffffff0ffffffffff,0xa004fc0e04b3c34b8b7145d2d041d256c,0x1fffffffffffffff0ffffffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_16 : Solves [3,3] ⟨[545,578,2058,1100,2160,3968],3967,4095,545,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffff0ffffffffffffff0fffffffffffffff0fffffffffffffff0fff0ff00000,0x1fffffffffffffffff0fffff7fffffffffff0fffffffffffffff0ffffffffffff,0x10ffffffffff0ffff7ffffffffffffff0,0x1035a6db0bc8bb850d8ab6fe61961e416c,0x10fffffffffffff0fffffffffffffffffffff0fffff7ffff,0x9f8da96b59b2801e1850c76e93748f16c,0x10ffffffffffffff0fffffffff,0x14347f2ac0f8d03083f318daf9862b616c,0x10ffffff,0x14347f2c86d03474b902d781b9862b616c,0x166ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_17 : Solves [3,3] ⟨[548,578,2058,1100,2160,3968],3967,4094,548,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffffffffff0ffffffffffffffff0fffffffffffffff0ffff0fff0ff00000,0x1fffffff0ffff7fffffffffffff0ffffffffffffffff0fffffffffffffffff0ff,0x1ffffffffff0ffffffffffffffffffff0ffff7ff0ffffffffffff0ffffff7ffff,0x1ff0ffffffffffffffffffffffff00ffffffff0fffffffffffff0ffffffffff0f,0x10ffffffff0ffffffffffffff,0xc11ccd30ee08d1dde337079f6d1019d6c,0x16ffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15_18 : Solves [3,3] ⟨[552,578,2058,1100,2160,3968],3967,4094,552,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000000,0xbe5631a4c14e4271cddfded244d3d156c,0x10,0x10475ecda35155929f9f1c5da99427156c,0x100,0x143a5c337389b485d83656897548c9956c,0x10,0x124b0622b889e8ba6a856cf9100eb3156c,0x10,0xdf3884f4ce6066a7447146daa901c556c,0x100,0xbf07f1bcfc5023865375986801b36d56c,0x10,0x9f21dcbcc1ea67969ba487fc2ddb3156c,0x10,0xdf3d759c6700f212ed80ff8e7863c556c,
    0x100,0x103529e86ab849dc8db45c8435a7aad56c,0x10,0xc0be94e8f92b491ff9699fd324e3d956c,0x10,0x103529e86a245b84f400d045f5e279556c,0x100,0xe05bd4af1c5988e53adafeebbee36e56c,0x10,0xc1dcf2a4fae50284c562d68c49944e56c,0x10,0xdf3884f4b49b6071ee0fe683f7744e56c,0x10,0xdf4c458fecf9f60d1907e6fee1eb6e56c,0x10,0x103213eaed9b86841f94fc09dba804e56c,
    0x10077777777777,0xdf3885a0114135a97061254f370c6e56c,0x10,0xc1d37d598d915bee90599ef696a33e56c,0x10,0xe05bd4af2ef9e64d9e1d599c2df93e56c,0x10,0xdf3885a00ef169656e835b3632036e56c,0x10,0xc088af262265d64cf3f1b4afdf8f3e56c,0x10,0xe0ace31696fbff38b4657b3e589f7656c,0x1007777777777,0x1035c146dfcf65bae156b2af8e8d70e56c,0x10,0xc1d86d555aad9c22e98e1ff7149dfe56c,
    0x10,0x104ca44924a8d788c5d789ca1bc1f7e56c,0x10,0x103213eaed9b8bff1fb32a780c7f90e56c,0x10,0xc083be6ef66b05cfb4232a4fb52bfe56c,0x10,0x10417b3d2d2fd65e252e6ed4c5c3c3656c,0x10,0x9f2fd8afa11808cd85ac3ce31f916256c,0x100777777777,0xe0a0f418642db0d6e4110f367dfefe56c,0x10,0x1433432da6a6927bda6961ef8e8d70e56c,0x10,0xe065b4a6ca1bcfa7d9491bf7149dfe56c,
    0x10,0x1047b45dcf8f37586be370d46d38e7e56c,0x10,0xdf0235211e8beb2213a2a780c7f90e56c,0x10,0xdefd468c1da491b029fca64fb52bfe56c,0x10,0xe28961f70d05a02e05664b3f653e7e56c,0x10,0x1445c71e54eb73ed80195b14c5c3c3656c,0x10,0xbdae521fae3cdc004d6a28e31f916256c,0x10,0xc2227bc0db5d75183d3199d345be8a56c,0x1077777777,0x1047b45dcc49a075dc2dddba616333a56c,
    0x100,0xdfaa154260e91f5dfb6aaf367c67c756c,0x10,0xc1d37c02250cb96c8ae60e8ab2bb4756c,0x10,0x143a5c27c31964a20e1c0d7380c28c756c,0x10,0xdf3885a00e4ec27935382b00bc10c756c,0x10,0x103dd46adb25abedb65d08c9c23a74756c,0x10,0x143aab27892583fbd210ef67ab798e356c,0x10,0xe05bd4af1cd7f3b1d2cfde184eb0e356c,0x10,0xc2227bc0bfd0e28fc8ee59d25f186356c,
    0x10,0x1446161e14b8e8314a376e1ce5f186356c,0x107777777,0xc2183273ee3881c49b45e0e25f186356c,0x100,0x10357247238b3160285ba7e0dd78f4756c,0x10,0x103c496c1f428ba5385a316ed9908c756c,0x10,0x124a6eb88fab9e8c3fe836282609b4756c,0x10,0x1255351a4ee89da86005df4c5cfa4c756c,0x10,0x1040a8932e73244fddfff295efa64c756c,0x100,0x10484bb76ae58da31939daaac48ece356c,
    0x10,0x103508f22560d379d8fab4b42112ce356c,0x100,0x1047b47055d28fbee145551c416ac6356c,0x10,0x125ca3a974816c623b09e9f577b233b56c,0x10777777,0x10476562ee37d7744295d6e85112ce356c,0x10,0x125cf2a93836563f753f9cca116ac6356c,0x100,0xe2ab870efedaec3571210f3810126056c,0x10,0x10476562ec661915de42c35502a8ba056c,0x10,0xc20a9fd67b04dd05ca9c20c70bfee056c,
    0x10,0x10317c82b7beb0462d9f6508e0e9ba056c,0x10,0x9fceac2da7cac4a366bf2d911ebba056c,0x100,0x104045cea2481a8313f3c150b1a43bc56c,0x10,0x9fceac2dfc13903663679fa49823bc56c,0x100,0x10358c9c64f6104ca3c0ab1ab11dffc56c,0x10,0x103c5696c3cc2e74a8f733e8cd1e3e856c,0x10777770,0x104045d3824bc4ab0b913c6db1a43bc56c,0x10,0x103c56a2763b01ebda49d445311dffc56c,
    0x100,0x104181d27d0edf836fae6cf587fd93956c,0x10,0x9f57588e9d8fc3dc779d854f781c7956c,0x10,0x9f582b38d3826516734f355016b07956c,0x100,0x9f575ac095b744eebed14a1052f07956c,0x10,0x9f620b30c01de6ed70565aeffdd07956c,0x100,0x1252c1698bafb19eb6a20d7de09589556c,0x10,0x104050c0ba3c2d60d5d8123bea5789556c,0x100,0x104c13744921446b19618ffe2d7aa1556c,
    0x10,0x12593c410955591f00e3e2a56b1bec156c,0x10777700,0x103dd45568a5ff4d0eccc42e009589556c,0x10,0x104c134f2fcaab53f3bc350afa5789556c,0x1000,0xdf3885a046515a5ec0f45133cbcd4756c,0x10,0x1433432da350c8d3123b5a336b704c756c,0x10,0xdfaa154224468a54d60e44c95598c756c,0x10,0xc06ffa3b05ebf48e2d317194d1db4756c,0x10,0xdefd45253cd365eb80b38f703ee34756c,
    0x10,0x1032b8740736dc6b0a3fcebc212db4756c,0x10,0x144ab71a3ad1ac82929296c710bace356c,0x10,0xdf4c458fcf3d49a89d80efb5b6cce356c,0x10,0xc06fff59d5be3a5f74fc68a8bc4c6356c,0x10,0x142f8f3c6561392a620047e37bc4c6356c,0x10,0x1433432d9fd90c83df662bbcb20c33b56c,0x10,0x1035307fabc7bec3c3deabc99dfb10f56c,0x10,0x10313a9ff682605d022892480c1733b56c,
    0x10,0x125d94f5e67f39a0abb24e809934d6756c,0x10777,0xc083be6efdd245ea6c5a4d14bc4c6356c,0x10,0xc11da175049b59086295d05072c09356c,0x10,0x10400a9f6344a71a97f832a90c1733b56c,0x10,0x9f620b4007d6601486ec556e934d6756c,0x100,0x103ff6df7652ded214fb7b3e837638756c,0x10,0x124b05dc8478690b8ea5d0a9f00c4c756c,0x10,0x103ca55047ff4aeff9fdab1ec9398c756c,
    0x100,0x1031cb30861b7b91aa453625bec274756c,0x10,0x10366c70fd0d5e14d61d70f402478c756c,0x10,0x10484bda83788cdbd403929885300e356c,0x10,0x103c70ec0197c4e93fcdae21c6820e356c,0x100,0x1032b85e92902ac23fa5a37762fa46356c,0x10,0x125187b2b1309c22d22dcb1a8a1e10f56c,0x10000,0x103dd4324bf7db53f09b40589c3433b56c,0x1077,0x103c986be0d0746d809bd12b76820e356c,
    0x10,0x103213ece1811f089bfaee28a2fa46356c,0x10,0x1047651eaa2f2c9d04faa1c2296033b56c,0x10000,0xc1dcf237962eae8c40c09c62c2126056c,0x10,0x104ca42606ffc862545a2d62489f3a056c,0x10,0x9fceac2da7cac53248917a00d41ba056c,0x100,0x10358c9c60e09d9f8c44dc38cfd2ee056c,0x10,0x10353071ff0a74a5022386772799ba056c,0x10,0x1047b45dd041fe3777479bf20abc3bc56c,
    0x10,0xa009ebfcb7d9008be17aa4afcc23bc56c,0x100,0x1040a89ee6ab7cdb4c4a27a83dadffc56c,0x10,0x10353d621bfea2b711f71efa805e3e856c,0x10000,0x1035db9c213668db00f8ecdae2333e856c,0x1070,0x104ca45e968e20667e13ff48babc3bc56c,0x10,0xc2196fca062450b111c09fe6dadffc56c,0x10,0x104b268a7b006e8a4da155da805e3e856c,0x10000,0xbf07f101a95324c30bed2d3af6266056c,
    0x10,0x1433432da6c869f09b75f216ab607a056c,0x10,0xe05bd4aefd7721efd60d7600d41ba056c,0x10,0xc1d37c024a11c06cb561e7446d1ee056c,0x10,0xbde4a08bfce06b243af253202f0ee056c,0x10,0x1433432da6c86a5c83573f772799ba056c,0x10,0xdf4c458fce178f17b438cf76787ba056c,0x10,0x10357f7d6d213bfdd0685a92c43eee056c,0x10,0x101c2fef07af694b1988d82cc7703bc56c,
    0x10,0x101afa77b5b63ef6f007524afcc23bc56c,0x10,0x104bb76b147ce0e8011d384a6dadffc56c,0x10,0x101be761826c45632cefd4283dadffc56c,0x10,0x100a014d330f128d9fe7e37a805e3e856c,0x10,0x10366c386d83ff787ce6f25f15dd3e856c,0x10,0x10313a9ff65d6415d72c3598c37461456c,0x10,0x104c135127d5d9e07f96085a0bf404056c,0x10,0x14347f2ca2ea0edfd1d3f80502153e856c,
    0x10,0x1035307faa0ef6d2f91c942ac6323e856c,0x10,0x1036c860d899b98cf5a443e07a3461456c,0x10,0xc1d86d558291d53e23c4dfe6dadffc56c,0x10,0x1047657091c1c28b3c2ba14dd5dd3e856c,0x10,0x103189652fe9203e957ccc3dc37684056c,0x10,0x104059a119699e076fc512a80bf404056c,0x10,0x1035307fa466dd70373a662d86323e856c,0x10,0x10331463e3b4ab3103384e157a3684056c,
    0x100,0xdf3884c80a8a00c09ec9b54f370c6e56c,0x10,0xc1d37c0b5774b134ae6c26f696a33e56c,0x10,0xe0afc30cbfa106d06a1edd9c2df93e56c,0x10,0xdf3885834c4dd1f7d5d4eb3632036e56c,0x10,0xe1d7a1e7a53f7e435f2d90afdf8f3e56c,0x10,0x10203a8f41c7418965e07be67589f7656c,0x10,0xe32761dfa26f7cd26f4f6ab16eabfa56c,0x10,0x10102e9d7e18a7db6027c6ab181c28e56c,
    0x10,0x10102e5c225898b02a6646ab34ed03656c,0x10,0x10476558e6a5f1a2bdb3aae85114c3656c,0x10,0xe270b199a71119c71103fe7f98626256c,0x10,0x104ca4214f02a67bc506750afa5d68e56c,0x10,0x100a02949bf318fb5ff3baef8b6ec3656c,0x10,0x103c986d76fba94e017d8d2b768403656c,0x10,0xe1ff22a3518f02f1bfd45d91cc626256c,0x10,0x1008c6a155aaec46e52425d91cc626256c,
    0x100,0x101ea24f916353ba91679cf367c67c756c,0x10,0xc1d86cb3e14d8396ecb39a8ab2bb4756c,0x10,0x143343146f41b843663d4eb380c28c756c,0x10,0x100a028a3aebd2d157a4e6f00bc10c756c,0x10,0x1032b85951c9820e7772cc89c23a74756c,0x10,0x144a5ae643d729b99ade0084ab798e356c,0x10,0x10102e8615e02e8c4907c6ab34eb0e356c,0x10,0xc2183339ba108637f615a0e25f186356c,
    0x10,0x1449ca1007e301dbd3bd7e0e25f186356c,0x10,0xc1c99c75a703a7125ca2e3ca3b109356c,0x10,0x103c495471e69bc5e5803fe95d2033b56c,0x10,0x12600898336cde56ab46750d9b1fd6756c,0x10,0x143a0d1d2eb01b16928f56703f6033b56c,0x10,0x1251d6a84e71337775ed8d2cda1e10f56c,0x10,0x1035305958723db104dd45da806033b56c,0x10,0x14334322b8b23d41599425da806033b56c,
    0x100,0xe2ab88593f9bdd8b7b79cf3810126056c,0x10,0xe1ff21ed8657f8ed3ac9b5502a8ba056c,0x10,0xc0ac104f4c445b9c6a9a60c70bfee056c,0x10,0x125312a848b89b25140f4d08e0e9ba056c,0x10,0xe209d4cddc48ecb96f4e6d911ebba056c,0x100,0x104bffc115b92eead99e006db1a43bc56c,0x10,0xe209d4bf7eb4a842f6c5fe7f9823bc56c,0x100,0xe204e4d1e526861f56e4445311dffc56c,
    0x10,0x103c568cb8d724a60fab1fe95d1e3e856c,0x1000,0x10358c9257a85dadc02c42a90c153e856c,0x1000,0x10353d92990fb787634d650ec37461456c])
  decide +kernel

private def children_check_2_20_15 : List Node :=
  [⟨[7,578,2058,1100,2160,3968],3951,4095,7,[3,3,3,4,4,5],[]⟩,
    ⟨[35,578,2058,1100,2160,3968],3967,4095,35,[3,3,3,4,4,5],[]⟩,
    ⟨[37,578,2058,1100,2160,3968],3967,4095,37,[3,3,3,4,4,5],[]⟩,
    ⟨[38,578,2058,1100,2160,3968],3967,4094,38,[3,3,3,4,4,5],[]⟩,
    ⟨[41,578,2058,1100,2160,3968],3967,4095,41,[3,3,3,4,4,5],[]⟩,
    ⟨[259,578,2058,1100,2160,3968],4079,4095,259,[3,3,3,4,4,5],[]⟩,
    ⟨[261,578,2058,1100,2160,3968],4079,4095,261,[3,3,3,4,4,5],[]⟩,
    ⟨[262,578,2058,1100,2160,3968],4079,4094,262,[3,3,3,4,4,5],[]⟩,
    ⟨[265,578,2058,1100,2160,3968],4079,4095,265,[3,3,3,4,4,5],[]⟩,
    ⟨[289,578,2058,1100,2160,3968],4095,4095,289,[3,3,3,4,4,5],[]⟩,
    ⟨[290,578,2058,1100,2160,3968],4095,4094,290,[3,3,3,4,4,5],[]⟩,
    ⟨[292,578,2058,1100,2160,3968],4095,4094,292,[3,3,3,4,4,5],[]⟩,
    ⟨[296,578,2058,1100,2160,3968],4095,4094,296,[3,3,3,4,4,5],[]⟩,
    ⟨[321,578,2058,1100,2160,3968],4079,4095,321,[3,3,3,4,4,5],[]⟩,
    ⟨[517,578,2058,1100,2160,3968],3951,4095,517,[3,3,3,4,4,5],[]⟩,
    ⟨[521,578,2058,1100,2160,3968],3951,4095,521,[3,3,3,4,4,5],[]⟩,
    ⟨[545,578,2058,1100,2160,3968],3967,4095,545,[3,3,3,4,4,5],[]⟩,
    ⟨[548,578,2058,1100,2160,3968],3967,4094,548,[3,3,3,4,4,5],[]⟩,
    ⟨[552,578,2058,1100,2160,3968],3967,4094,552,[3,3,3,4,4,5],[]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_20_15 : children ⟨[578,2058,1100,2160,3968],3951,4094,578,[3,3,4,4,5],[]⟩ 3 true = children_check_2_20_15 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_15 : Solves [3,3,3] ⟨[578,2058,1100,2160,3968],3951,4094,578,[3,3,4,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[578,2058,1100,2160,3968],3951,4094,578,[3,3,4,4,5],[]⟩ 3 true, Solves [3,3] q
  rw [eq_children_check_2_20_15]
  intro q hq
  simp only [children_check_2_20_15, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_20_15_0
  · exact check_2_20_15_1
  · exact check_2_20_15_2
  · exact check_2_20_15_3
  · exact check_2_20_15_4
  · exact check_2_20_15_5
  · exact check_2_20_15_6
  · exact check_2_20_15_7
  · exact check_2_20_15_8
  · exact check_2_20_15_9
  · exact check_2_20_15_10
  · exact check_2_20_15_11
  · exact check_2_20_15_12
  · exact check_2_20_15_13
  · exact check_2_20_15_14
  · exact check_2_20_15_15
  · exact check_2_20_15_16
  · exact check_2_20_15_17
  · exact check_2_20_15_18

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_16 : Solves [3,3,3] ⟨[1027,2058,1100,2160,3968],3695,4095,1027,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffff0f7ffffff0f0f0066666667fffffff0f0f006666ff66ff0f0ff0ff0ff0,0x1006666667f,0xdc7c3936267a63ca3de62378ec7a5666c,0x10,0x1204fd1e33c5b1c8ff9d6b06729473a66c,0x10,0x11fcf897be91515ad9e0f8ec142fdce66c,0x10,0x1010cc8495ecad53173a0e49764190e66c,0x10,0xdfb8e3e0a5b6416919d11eed0ba73a66c,0x10,0xdfea3bbd9c1127883f76b248e18f9266c,0x10,0xdcf1e62d4312140b07fad2acbbbb3a66c,0x10,
    0x1010cc8495ecad53174cd5ff3925d6666c,0x10ffffffffffffff07ffffffffffff0fffff0,0x11fce67342dc4182de0abcec14360ffe6c,0x10ffffffffffff06f6ff6fff,0x100d677654014d0aae6c90484d364bfe6c,0x10ffffffffffffff07ffffff7fffffff0ffffff06ff,0x1010d368dd03f5c9f5f052497647c3fe6c,0x10fffff0f,0x104085f7ae45ed882e85d5015f8efbfe6c,0x1ffffff0ffffffffffffff0ffff06ffffffffffffffff0f6f6ff6fff7ffffffff,0x10fffffffffffff07fffffff,0xdfb95225172ac8d705355eed0be87ca6c,0x1fff7ffffffff0ff0ff0f00006fffffffffffffff06f6ff6ffffffffffffff0ff,0x107ffff7fffffffff07ffff7ffffffff0ff,0xdff96cb97e7ebe95251db20f3d6d6666c,0x10660ffffff7ffffffff0fffffff7fffffffff0ffffff7ffffffff0,
    0xbe1bbaebe51416afc4582305f4cdf666c,0x10,0x103214499cec5131fad8e378573ff6666c,0x10,0x9d1514795cc278fcf10bc8b0f597ba66c,0x10,0x103c5da22d93b21e1fda2722aaaae6666c,0x10,0x10143815ee5bca3e7fd650f5c84813e66c,0x10ffffffffff06677777666,0x1442b4ed2c81475c067e7bfc602ce8766c,0x10fffffff,0x10183ede2905fdf093dac96f402ce8766c,0x10ffffffffff0,0x103d491f2db0651b3f465a0d7faa28766c,0x10ffffffff,
    0x103d491f2fc807eadab05be85faa28766c,0x10fffffffff0,0x103d40b5b7a97f25bb02288a1b6e56066c,0x10fffffff,0x103c43413156ee88b8839c7a1b6e56066c,0x10ffffffff066,0xbe691e2a957277da6a9eecd8f5d66066c,0x10ffffffff0fffff,0x1038a2116d4f3d6f83522175916d09266c,0x10ffff,0xa004f32c3673acd6df08d2e3cab5a666c,0x10ffffffff0,0x101424f0639fefc78b44f76fa1efa8766c,0x10fffffffff0ffffff,0x10397a37a10f88e544cdc09008d2e8766c,0x10f,
    0x1255cbfb00f466c44dc53a08c2ff58766c,0x10ffffffff0ffff,0x1040944adcb57a7b4c14f758a81a56066c,0x10ff,0xe27541f6e8e38ff48defc6dbee3c6066c,0x10ff07ffffffff0fffff7fff0fff0ff,0xfbbf65b529a5eba017c275528e9cfca6c,0x10ffffff,0xdcf254800051b9836fced2acbbfc7ca6c,0x10fffffffffff0fff,0x10183932eb09c7b36203bd2bf08a7fca6c,0x10ff06fffffffff,0xdd9e5510e247e8578a230aa4682c7ca6c,0x10fffff,0xbea52ef22e1184c31c229fdf34dbfca6c,0x10fffffffffff07ffffffffffffffff0f,
    0x10138545d269eade3dbe37ebf08a7fca6c,0x10ffffff,0x10182fac2baa65fe353f07c9c493efca6c,0x100ffffff7ff0fff0ff0ff00,0x9d4641b8ac5c06d809105bbaeb7cf666c,0x10,0x100923cd7a4f364eaf16cc65501cee666c,0x10,0xe06d7cd29c3b5713ce071b3d06e73a66c,0x10fff0777777,0x1017f3d6aa7fcc0deffa4f4db927cb966c,0x10f7fff,0x1010d368dd03f5c9f60319ff3927cb966c,0x10fffff0,0x10141eef2e0bf7c1d8780ac2a5f8f8766c,0x10fffffffff,
    0x10181e14bec1d3f4902b321c65f8f8766c,0x10ffffff0fff,0x104442bbb43b4f5ef5954b4defad68766c,0x10ff,0x1255ede51fc180b5fa94031c216b20766c,0x10fffff0fffffffffff,0xe2b69a3fb1af19875966a192d3e96066c,0x10ffffff0fffffffffffff,0xa003690762181a48cd6f1ae7cad4f966c,0x10,0x117ba074b1454f092dafe8589cad4f966c,0x10fff,0xa03e9a356d3adaad5c8c8fc829e0f966c,0x10fffff,0xa0035a666295a081b5d8d2e3cad4f966c,0x10ffff0fff,
    0x10143fd9bd79a0645ccd8c2df14d96066c,0x10fffff,0x1010da5bcbd82ce299ae9c4f714d96066c,0x10ff0fff,0xe02fd64fdf9b5aa9aef08ba50725e066c,0x10fffff,0xdde7f19e03a8e198001b0a5162626066c,0x100,0x11f1e3f61b2d8c7465afc26d51e070666c,0x10,0x1013e281ab478cd67906fa7fa61bf6666c,0x10,0xbc4dbbf6564e9b26498d9aa55657ba66c,0x10,0x100d74b1282d2dd252595ff24936f9266c,0x10,
    0x11f236d4f37c68310c1c98bba272a4e66c,0x10,0x14379b2569d6b77bcc6374d94d8f14e66c,0x10,0x10111b84161c1f2c560396d1462a37a66c,0x10,0x9cc77de8e9d06ee0bc78d2e3cab5a666c,0x10,0x11fd9d67dff81264d6b9da9ceda137a66c,0x10fffff0,0x100cc37c1d8ed24e6b18ea1c65f8f8766c,0x10fffff07ffffffffff,0xe28460eae36dd7a0088006fad3e96066c,0x10fffffffff,0xdfbd86c7d2acade6186d6d1462e22066c,0x1007f,
    0x100fdf04a31827522a92186ebbeee8666c,0x10,0xc1dceb4ef9589b5fa9b39a8c499f6666c,0x10,0x1433492c8783cff0131708283f77f6666c,0x10,0x1009640a008261c24074e6efee1f68666c,0x10,0x1032b757d75c4ba87912cc89dba8b6666c,0x10,0xbdb8a2d09eee2d106f4cd4e3f223ba66c,0x10,0x10404b52c707e55712cb6c848d79f1266c,0x10,0x143b4890f6eb16cbc61e00848eab5a666c,0x10,
    0x143aaa9172c8c7e82e630084ab7c34e66c,0x10,0x12526d93203ed1d6fc091b36c49174e66c,0x10,0x103c9755f609967f299efc6db1a8d7a66c,0x10,0x12526d9437afa986adf2602e009c1a666c,0x10,0x10180d96ba710d9f42b0cba850bd74e66c,0x10,0x12528151d7cd01325a803fb58532b4e66c,0x10,0x1041384ef5dfb14a6dd96348bac0d7a66c,0x10,0x101befa7a0b9e106fa187bce7774d7a66c,0x10,
    0x1015196c65b15a6f9f72a94e3f223ba66c,0x10,0x1010c09d3d093b0c83ff3c84ab7c34e66c,0x10,0xe27ff5c8787d69f45ff3c6db1a8d7a66c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_17 : Solves [3,3,3] ⟨[1057,2058,1100,2160,3968],3711,4095,1057,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100000f0f00f00000,0x1200c2092e8544c1cf3a742338e3de086c,0x100,0xdd264036b62b959fa1532462663de086c,0x16f6ffffffffffffffffff0fffff06666f6fff66ffffff06666f6ffffffffff0f,0x16f6ffffffff0ffffffffffffff06666f6fffff7fffffffffffff0fffffff0666,0x1000ff6666f6fffffffffff0ff666666ffffffffffffffff0fffffffff0f6666f,0x1ffffffff0ff7fffffffffff0ff7ffffffffffff0ff7fffffffffff0fff0ff000,0x16ffff7ffffffffffff0ffff7ffffffffffff0fff7ffffffffffff0fff7ffffff,0x10fffffffffff06666,0x100d0b52311448a535f4295542d9fb886c,0x10ffffffffffff0ff,0xbea81a22100943d196d2aa12caafb886c,0x10fffffffffff0ff,0xc12edfef09958172e775fa31d962b886c,0x1ffff0ff6666fffff7fffffffffffff0fff7ffffffffffffff0fffffffffff0ff,
    0x10ffffffffff0fffffffffff,0x1252814d35d79319228fa902d594f8a06c,0x10ff,0x1044826e40922a2a3cbd235289bfb8a06c,0x1f0ff7ffffffffffff0ff7ffffffffffff0ff7fffffffffff0fff0ff000000fff,0x17ffffffffffff0ffff7ffffffffffff0fff7fffffffffff0fff7ffffffffffff,0x10fffffffffff0666fffffff7ffffffffffffff0fffff7fffffffffffff0ffff,0xdff830404763eeb1b370fb91f7867886c,0x10ffffff0ff,0xdd34f00a535d9bf7daa1b36adaa97886c,0x10ffffff,0xe037364dc87417d3e0b08b74118b7886c,0x10fffffffffff0ff,0x1014fa571ffea97fbe3d71429cf275186c,0x10ffffffffffff0ff,0x1044803b7c657aa7b136c4040ce375186c,
    0x10fffffffffff0fff,0xe28a2c06c40870d0552d90f8e7cb8486c,0x10f,0xe287b463675e1f57f25e3c954e320886c,0x1ffffffffff0ff7f7fffffffffff0ff7f7ffffffffff0ffff0fff0ff000000fff,0x1fff0ffff7f7fffffffffff0fff7f7ffffffffff0fff7f7ffffffffffff0ff7f7,0x100ffff7f7ffffffff,0xdfbeb95be41d589a0ff85d3fc862d086c,0x10,0x101118c3fc30424dc36e94e81c4665086c,0x10,0x1009e229ececd64e641a3e45bfe1a5086c,0x10,0x1036039218d7cfb5beba336eb61445086c,0x10,0xc1de1da333da2049c4a580160de45086c,
    0x10,0x1008b7440fa0565092f596d1d1eba5086c,0x10,0x1014d59f6539ec4c67db9192f81226c86c,0x10,0x1009e19e76232640948db1e201d426c86c,0x10,0x103d1b7163ee1934f4cd3b7c7edd56c86c,0x10,0x101522e38256aab285980eb3eedd56c86c,0x10,0x1009f3430a0603666161824b756185886c,0x10,0x1252cdfbfd6a9d28f4b4e942abef85886c,0x10,0x103666460a59c3b91fe5fd289ba7a8486c,
    0x107777,0x1018413ebcde6a63811f5b58a81226c86c,0x10,0x101522e3822eda288f66cc35a1d426c86c,0x10,0x103d8fc1258708dce4b0ee82fedd56c86c,0x10fffffffffffff0,0x10360441a3df5a72f902861d524b65186c,0x10ffffff7,0x1041302141675c049bfea540324b65186c,0x100,0xdfbdbe76ff9e142cf96d89fd6c02d086c,0x10,0x1014d51222d4358711ba2eb7ac37d5086c,0x10,0xdffd1d2cca0ff92534110cfcca115086c,
    0x10,0xe2c0d8f10503520d9d28a631c0345086c,0x10,0x10117694cfda19b0de18f1295d5145086c,0x10,0xdf45586a8e39431bcbab512b59015086c,0x10,0x1014ce2ae8c63c16902ffddbf7a796c86c,0x10,0xdffee59d185ca1aeac980f9f17896c86c,0x10,0xe2f5eca5eb0452f2dbf78f5d54d56c86c,0x10,0x1014feae54844ac50fb8982d454d56c86c,0x10,0x1009e2b7851fcfc40689e5f2c671c5886c,
    0x10,0x10411d57204c788e8f5b1491eb80c5886c,0x10,0x103de8a0db9822f113ad293401bce8486c,0x10,0x10365179abb1bf95fec33b27820bedc86c,0x10,0x10411f88e756e70817c92a7decbac5886c,0x1077,0xdff96cb94ba29c5e270e8f8f7a796c86c,0x10,0x10114ab16393a13cc9f967fc554d56c86c,0x10,0x101522e3812b3386d24a0fe41671c5886c,0x10,0x104143be13ff133ad3e6fea39b80c5886c,
    0x10,0x104192bdd39babc73324e65401c350886c,0x10ffffffffff066,0x1442b08be5ac784813c4f758a819fb886c,0x10f,0x1014c7d3112f63617bbf08f8f7af6b886c,0x10fffffff0ff,0x120180153e2ec2f9a4c573fa3f4ffb886c,0x10fff,0x10150f2a951413c166a90c35a1dbfb886c,0x10f,0xdffbfe7a505b3ac5f3a7fe221806b886c,0x10ffffffffff0ff,0x103d33aa77c831dc02cc4e82fee52b886c,0x10f,0xe32f8b016a2b3d09a7cb7fc55552b886c,
    0x10ffffffffff0ff,0x101511e8cbb24b061c690c38356765186c,0x10f,0x1014fd154df1cac849ba7fe41677a5186c,0x10fffffffffff0fff,0x10449cbc9790238eed2b24e45bf565186c,0x10,0x10407f708b3ad364ab8002d1b386a5186c,0x10,0x104482f9aa581955d2026ea39b86a5186c,0x10fffffffffff0fff,0xc1704bcc82687294ad94fe39bab92a86c,0x10f,0xe2c3c6cfc4a3e243b27702401c0d2a86c,0x1f0ffffffffffffff0ffffffff7ffffff0fffffffffffffff0fff0ff000000fff,0x10fffff,
    0xfbc4d16ecee40c078b9cbcbd4aa97886c,0x1f0fffffffffffffffff0fffffffffffffffff0fffffffffffffff0ffffffffff,0x1f0ffffff7ffffffffffffff0fffffffffffffffffffff0ffff7fffffffffffff,0x10ffffffffffff,0x14348d1e63d1ab7f7caf8fbec30bc0386c,0x10f,0x100a096e76e33b0b31ff592beac100386c,0x1ffffffff0fffffffffffffff0fffffffffffffff0ffffffffffffff06ffffff7,0x10ffffff,0x101525ae1890418e6a0cf1e1a309cb086c,0x100ffffffffffffffffff0ff,0xdcbbffc0dc15adbdaf7449fd6c02d086c,0x10,0x140f222e6650b711fd8dd0c99615d5086c,0x10,0xdd3646474e144830c8a551f03df15086c,
    0x10,0x9d50819dff0f16c9641ce0907c95d086c,0x10,0x11f2d7a0d3845a5a559718ad9f705d086c,0x10,0x11f9e010ccb8f2d015ba244c848796c86c,0x10,0xdd36001646e03ab0cab4ea5ae5896c86c,0x10,0x9dc7013bba14c9f32fbdddf36b46ec86c,0x10,0x11fa3f0e8f1266eb7670bddf36b46ec86c,0x10,0x11fa1789f5d28fd629c5cea7a351c5886c,0x10,0x1014af28ffae7c4fb763edbcde42c5886c,
    0x10,0xdfc2bb8ba5047167ea7702401bce8486c,0x10,0x10114654d39637bfd74d9e36fdbf0b086c,0x10,0x10112197857cfea2abbd2bb0333ac5886c,0x10,0x10151b41af698205789fdf97eabf0b086c,0x10,0x1014ceff24cca7745a45af85bc8d2dc86c,0x10,0x10182eccd3e49a2545a3cdbcde42c5886c,0x10,0x1009fceffc8b6febb2da8742fdc350886c,0x100,0xbba2f1d1cb9d5bfa2664cdb76c02d086c,
    0x10,0x11f63571fe67cbcf7065f386148065086c,0x10,0xbb6d0cb19a9fb2e623f025f1249a5086c,0x10,0x10111b02b89be84e24a7da70d875d1086c,0x10,0x11f2c3e1e102c6ab607aab6d9e3cd1086c,0x10,0x1014d59564edce3eebbaf7d53ee1d1086c,0x10,0x140b7b66af9e6843de9c2130c8f226c86c,0x10,0xbbe38c19ed8bc504c52fa7cb2c326c86c,0x10,0xdff913b8bf8d5aa7dd168b74110e2c86c,
    0x10,0x120199de0c87539075834cb74110e2c86c,0x10,0x11fdcc1356323205a2b0ca7f465085886c,0x10,0x143f2a9d34079f4d3bf100f4365085886c,0x10,0xbdf796669a112bb88e4dee21abba8486c,0x10,0x1014fe28da5007fcd8c86a0ea0bdcb086c,0x10,0x1014d6ae50dc7dbaa5b42787d63985886c,0x10,0x100db6021847080fe7508fdb619c5b086c,0x10,0xbe2f9491cfa54d69e92d5ac218bedc86c,
    0x10,0xe06f4fa23468a90473d08b74110e2c86c,0x10,0x1442a31f4571e5f80680b0f4365085886c,0x10,0x101165023b1692d634f0dee21abba8486c,0x1ffff0ffffffffffffff0fffffffffffffff0fffffffffffffff0fff0ff000000,0x1ffffffffffffffff0fffff7fffffffffff0fffffffffffffff0fffffffffffff,0x10ffffffffff0ffff7ffffffffffffff0f,0x12492c8ea57b43afcde9721bd7fb05186c,0x10fffffffffffff0ffffff7ffffffffffffff0ffffffffff,0x9f606aed56ceba240cb6784627650386c,0x10f,0x9f60dd08ec1fbc0df196702e79620386c,0x10ffffffffffffffff0ffffff7,0x116d206ac174051c3e50e47deab45b086c,
    0x10fffff,0x1014ddd92f4419ff80912771b8b6db086c,0x10,0x9c9fa2191ce28a5e4dd26143ab45b086c,0x1fffffffffffffff0ffffffffffffff0ffffffffffffffff0fffffffffffffff0,0x100f,0x10096a9f412ee25aab17c9713acf4d086c,0x10,0x10091509e98801e6953f5f88dfc4d1086c,0x10,0x10111b031ee85d31e4bce14fc41411086c,0x10,0x103d355492cce36e0367e59b994445086c,0x10,0xc1dceb5d9ada409cfe57b81467045086c,0x10,
    0x101424f066ef899b13f519d63db092c86c,0x10,0x1014d595d9dba3bafe639870777292c86c,0x10,0x1035cd5a4b6cf770fe2c4093e5bf56c86c,0x10,0x1009a6f6b2619147531c4093e5bf56c86c,0x10,0x1014c2e8ef551ddd0b3e1871db0e95886c,0x10,0x1259bb31e50b4cd66b9e1a92794e95886c,0x10,0x1035cd5854e390c719ef81836214b8486c,0x10,0x1259d58c969a0e7f99e11179d7f295886c,0x10,
    0x10449d4bfcda7948fd39c400a276db086c,0x10,0x9f6203fa30ab12183987b2462745b086c,0x10,0x1014c2ed67ae1fb25e34f4ea6a78fdc86c,0x10,0x10182915e21b4327f12df870777292c86c,0x10ffffffffffffff0,0x9f60fca5b55293dfc2f0e2ee7942b086c,0x10fff,0x1044a56c270c6618f97193876199b0886c,0x100,0x10091ba0a5dfd62bcd379cdd342abd086c,0x10,0x10091509e98801ef835c7448a0c0d1086c,0x10,
    0x100d6705360a558d7f9438cfbf6a11086c,0x10,0xc1a1ab962168d56a51d00e7526245086c,0x10,0x1437e3924d340aa70074d905e73145086c,0x10,0x103d355409d9746c4535b3f12a7f45086c,0x10,0x101438af42e6ef57e09e0cf8ea7092c86c,0x10,0x100d6707a544d0faddd7d66edbc292c86c,0x10,0xc1617bcb19aa04645e328be6eae56c86c,0x10,0x1014c2edbe37f6a2a6ed0cbe6eae56c86c,0x10,
    0x100d472f214d0991f26656703f5e95886c,0x10,0x1259c1c749bb632177a65683a2dd95886c,0x10,0x1035cd5854e39fd8eb203461a274b8486c,0x10,0x1259c1c752b16f90b8166985e0745b086c,0x10,0x124ecd54bf00a77500be4a58ac3295886c,0x10,0x10398e7fcf0bf90dd95e48aa2a36db086c,0x10,0x100d6eb378f2c0de4bca5e931e38fdc86c,0x10,0x100d1a49b44cc2eccd56366edbc292c86c,0x10,
    0x143790417b8e32504c5636703f5e95886c,0x10,0x1044a61cb1d772b5582ef461a274b8486c,0x15])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_0 : Solves [3,3] ⟨[7,1058,2058,1100,2160,3968],3711,4095,7,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_1 : Solves [3,3] ⟨[19,1058,2058,1100,2160,3968],3711,4095,19,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_2 : Solves [3,3] ⟨[21,1058,2058,1100,2160,3968],3711,4095,21,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_3 : Solves [3,3] ⟨[22,1058,2058,1100,2160,3968],3711,4094,22,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_4 : Solves [3,3] ⟨[25,1058,2058,1100,2160,3968],3711,4095,25,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_5 : Solves [3,3] ⟨[37,1058,2058,1100,2160,3968],3711,4095,37,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_6 : Solves [3,3] ⟨[41,1058,2058,1100,2160,3968],3711,4095,41,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_7 : Solves [3,3] ⟨[67,1058,2058,1100,2160,3968],3711,4095,67,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000,0xe030b7a1a665c1d9529a345eb64de596c,0x100,0x10184a0591b787e3ab8b03a61635b0c96c,0x100f,0x1200c220c01bf227de9b8ac738b506696c,0x10,0xe03045378dc5f61ee00270cd36b4be96c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_8 : Solves [3,3] ⟨[515,1058,2058,1100,2160,3968],3967,4095,515,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1666666666666ff0ff0f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_9 : Solves [3,3] ⟨[517,1058,2058,1100,2160,3968],3967,4095,517,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100ff0f000,0xdfb6e81afdf2fdf42f801a291e08ee56c,0x10f,0x11fcde982fed5ff39cca91b314894fe56c,0x1666666666667f7fffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_10 : Solves [3,3] ⟨[518,1058,2058,1100,2160,3968],3967,4094,518,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10fff0ff0ff0000,0x1010b012df3db2fa0ce2cb7abf6f7de56c,0x166666666667f7ffffffffffff07f7ffff7fffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_11 : Solves [3,3] ⟨[521,1058,2058,1100,2160,3968],3967,4095,521,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0ff00000,0x1010abac6b3d4c4bdab7c78faa806de56c,0x1fffffff06666666667f7ffffffffffff07f7fffffffffff07f7fffffffffff0f,0x10ff,0x1039b70be256cfa9dea1b529804db7f56c,0x10ff,0xe2489c5847b39adf7c005a7dc43dab56c,0x10f,0x10488665bbec68b5f48626029ef4bd756c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_12 : Solves [3,3] ⟨[529,1058,2058,1100,2160,3968],3967,4095,529,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100ff0f000,0xdfb6e81afdf2fdf42f801a293fac7b16c,0x10f,0x14121cdebb7f26c49cca91b317bd73b16c,0x166f7f7ffffffffffff07f7fffffffffff07f7fffffffffff07f7fffffffffff0,0x10fffffffffff0666666,0xc12f8e6b68fe866d8689806d4d9d8416c,0x10f,0xc0f4b7e1d943aac5b5381b8a38898416c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_13 : Solves [3,3] ⟨[530,1058,2058,1100,2160,3968],3967,4094,530,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10fff0ff0f0f000,0xdfb750c44a8a03fe35584b0f4edc3b16c,0x10fffff07f7fffffffffff07f7ffffff7fffff0,0x103d93963fb751e5a01bed5e0f8120416c,0x10fffffffffff06666666f7f7ffffffffffff0f7f7ffffffffffff07f7fffffff,0x10412491e71c1ff866d9d2780edb20416c,0x10f,0xc12f36cc5a615188d2b7d21ebc2ac416c,0x10ffffffffffff0,0x1039baca406a64bcfc11ad695e7318416c,0x10f,0x1252a834f4e9e980243bf5f95f6718416c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_14 : Solves [3,3] ⟨[532,1058,2058,1100,2160,3968],3967,4094,532,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10ff0ff0ff0f000,0x10183b86b6d45286a7ad80728e63b77d6c,0x17f7ffffffffffff07f7fffffffffffff07f7ffffffffffff07f7fffffffffff0,0x10fffffffffff0666666ff7f7fffffffffffff0f7f7ffffffffffff0f,0x1039ba67a1ac19c088c3d3f0a9ac640d6c,0x10f,0x1041247f7fa24416415071fdebd3f00d6c,0x10ffffffffffff0,0x103d6e577e83818b963a1bf58ca6280d6c,0x10f,0xc0f3ff869bf2cca4388be7a1897280d6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_15 : Solves [3,3] ⟨[536,1058,2058,1100,2160,3968],3967,4094,536,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0ffff0ff00000,0xe2be158b244ec06fb16e29275bf7b496c,0x10f,0x101814c219d307e397fd91967c47bb496c,0x1ffffffffffffff07f7fffffffffffff07f7ffffffffffff07f7ffffffffffff0,0x107f7,0x1039b6c318b055663aca0529804f2fd96c,0x1ff066666ff7f77ffffffffffff0ff7f7fffffffffffff0f7f7fffffffffffff0,0x10ffffffffff,0x124eff37c903c3124b5ecc01079d87d96c,0x10f,0x12567d1b4abc89dac37f353dd3a683d96c,0x10ffffffffffff0,0x1039b68e175a5d3d57dbf4f00d5f87d96c,0x10f,0x103d6a42d59ecc1ceaa2b2fde95983d96c,
    0x10f0fffffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_16 : Solves [3,3] ⟨[545,1058,2058,1100,2160,3968],3967,4095,545,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0ff00000,0xdfb6bc378b9583d34210d96583e37b16c,0x1f7fffffffffffff07f7ffffffffffff07f7ffffffffffff07f7fffffffffff0f,0x1fffffffff0ff7f7ffffffffffff0ff7f7ffffffffffff0f7f7fffffffffff0f7,0x10ffffffffffff06666fff7f7ffff,0xc16bb0425d8ab352901bd7098cd18416c,0x10f,0x103d6a6f268ebde2236c01d2317d18416c,0x10fffffffffff0,0xc16a90f07f1a8e2b4d7bb6165e841016c,0x10,0xc16a537fad0db445cbc47ef362c86816c,0x10f,0x1256634c7900ea8002d1a734e79939416c,0x10ffffffffffff0,0x103d6dcb0d3112604e41eb08529b9b616c,
    0x10f,0xc12f3f936fa5c9834007271bf062b616c,0x10fffffffffffff0,0x1039c43be8dac7e6a9e63f91f5f748f16c,0x10f,0x104131248262c6d6f0f79f8acb6318f16c,0x1f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_17 : Solves [3,3] ⟨[548,1058,2058,1100,2160,3968],3967,4094,548,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10f0ffff0ff00000,0xe2bebc516a65e7c4621ba346ab4ab7d6c,0x10f,0x10181b5769b5262218fd91f7cb93b77d6c,0x1fffffffffffff07f7fffffffffffff07f7fffffffffffff07f7ffffffffffff0,0x1ffff0ff7f7f7fffffffffff0ff7f7fffffffffffff0f7f7ffffffffffff0f7f7,0x10f7f7ffffffffffffff0fff7f7f0ffffffff,0xc16b40ff34c8d3e33986b6165ec019d6c,0x10ffffffffffff0666ff,0x104137c6c725002dbfd4258a1fc4640d6c,0x10f,0xc1e2ac244340c84d0a4928777a7f00d6c,0x10fffffffffffff0,0xc16afa876e1da7d03e1e4e2d2b6280d6c,0x10f,0x1041311df8ec3efeb1221ae6fce7280d6c,
    0x10ffffffffffff0,0x1039b9d9d13f1a37947b014df164719d6c,0x10f,0xc12f404eb164fba46844a78aee0019d6c,0x1f0f0f0ffffffffffff0f0f0fffffffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_18 : Solves [3,3] ⟨[552,1058,2058,1100,2160,3968],3967,4094,552,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000000,0xbe2a0ffe6d12b97debe67811a783d156c,0x10,0xe282a9d88b0e7e6b1987750fca827156c,0x100,0xbe2ae2a85b4a59d758200ba3e6436d56c,0x10,0xe2854205cb931af0807dafab9eab3156c,0x10,0xe02fa199f17a719979187b6801b3c556c,0x100,0xbe2a7952a8d62b2d643cda8d40ac9956c,0x10,0xe282d5bbfe626bc97dcffd2712ab3156c,0x10,0xdfb6e81ae486109196341d1662f1c556c,
    0x10,0xdfb7516fba1957fa818c5e04d1289956c,0x100,0xe02fb3d3a4a6b3222f431ccd99236e56c,0x10,0xc131d2a5f5a3c44f64dd80cf4d744e56c,0x10,0x100cf8cb52a91d3d658c367de5c744e56c,0x10,0xe02dd10e0ea18216a9bbed945eeb6e56c,0x10077777777777,0xdf7c11a107026d3f72735120e98c6e56c,0x10,0xc131d14f3272d72b415f09169f833e56c,0x10,0xbedbcebf03fd9851822e4190e9f93e56c,
    0x10,0x100cf81008c20e459430c065a36036e56c,0x10,0x101b5195cc9a96e42081578bd169f7656c,0x1007777777777,0xc0f3b184b7d6436fa4ba102220570e56c,0x10,0xc16a13ff1bedb980b94e36f8851dfe56c,0x10,0x103d6b8cdb15779c0c237b4bdec3f7e56c,0x10,0xc16d111d9acdb9a457ed8e39932bfe56c,0x10,0xe2c081d487a381b82763f8cb11f90e56c,0x10,0xe24a77401e84b627158d1d5a5a3c3656c,
    0x10,0xc1e0939d55433a2361083cf30d916256c,0x100777777777,0x1010d369c1dcd7f7dd6b732ff0cfefe56c,0x10,0x100cf8cb4f21baf3ac175f02220570e56c,0x10,0xbe630306926187cd82a722f8851dfe56c,0x10,0xc0f3ac8494480bb78989c806f88e7e56c,0x10,0xdf7e88f314d9e190e25cda39932bfe56c,0x10,0x143a91d4c7633c0ff2283b4cb11f90e56c,0x10,0x1442214e8eb19569aa686495a5a3c3656c,
    0x10,0xbe5922551d90a05b2ba064f30d916256c,0x10,0xc16a2fcae1cfadba244dbe0e33be8a56c,0x1077777777,0xe24787c8d1e8e9ef74b55a7dc4333a56c,0x100,0xbe64e56e8c4961cf3409ceff0b67c756c,0x10,0xc0f3b02d4df3bf7330d7a8cdb69b4756c,0x10,0xdf7c10f55f6c44db715031963910c756c,0x10,0x14377892737f28ab8d1e5225c1028c756c,0x10,0x1442af6af3e32b04303e00a843798e356c,
    0x10,0x100cf89d7791bc1ca850bdd678eb0e356c,0x10,0xc12ee6d7391471da9b451a0d4d186356c,0x10,0x143a8b3f804ea3849f7d531da4d186356c,0x107777777,0xc12eeffbeeff147b48b0806d4d186356c,0x100,0xc0f692d79dc258218e91f4af824f4756c,0x10,0x1039dc519011a067df58b34cf7348c756c,0x10,0x1039b60db2a35beb797da03dcc59b4756c,0x10,0x103d6b8cdbc77e328c1628f6e6564c756c,
    0x10,0xe249e2077c82c7a57c8b27c32ea4c756c,0x10,0x103d99b778fa57fcc609194bdacece356c,0x10,0x1039bd91f76adf75efae1bdfded2ce356c,0x100,0x1039b83f77f7faa1b443561d0e6ac6356c,0x10,0x124f1a9818516eeeca5bdf0d357233b56c,0x10777777,0x1041444b6ca828978f50be780ed2ce356c,0x10,0x1039b83f72c884abed8305695e6ac6356c,0x100,0xc131386e39aa1c45cd9db3009f126056c,
    0x10,0x1039dc518e554043e16766121dd0ba056c,0x10,0xc0f4c27a40653db902730c0bbffee056c,0x10,0xe24a7472053ac82641d934269bbba056c,0x10,0x1039dc518e553df59cba28067919ba056c,0x10,0x10414410e82a14ff752edad149a43bc56c,0x10,0xe248cf1e0dc25722bb7acb0a1023bc56c,0x100,0x103d72222afaf07c23868cce8c9dffc56c,0x10,0x1039dc518e7a3b55845c09d1f49e3e856c,
    0x10777770,0x1039e58dabfa0942a97cfff0a9a43bc56c,0x10,0x103d904e7ce01c627c9c3bf58c9dffc56c,0x100,0xc1e3789848e1f21f5da373210ed93956c,0x10,0x124f1b999b313110c0bae7f212a9c7956c,0x10,0x1039dd53100c95b2ee9450431f0f07956c,0x100,0x10414be23f09ad62f6f3861857ad07956c,0x10,0x125681ee1d395356c554664b256f07956c,0x10,0x10414c1cc2833bbc102d3616379589556c,
    0x10,0x1039b7788032f51dfc3d80d6dd5789556c,0x100,0xc16cf8fa20c184b9f429e3eec5aa1556c,0x10,0x124f06344f55ef412ee2832dee1bec156c,0x10777700,0x124f23d439449a25fdec2c01079589556c,0x10,0x1039dbadb31217362e1548f00d5789556c,0x1000,0xbe65e5058723d0cb409df3d5768d4756c,0x10,0x14377b50ad01abb4b48f0cf086984c756c,0x10,0xe02fb327ded0d293763662ab2fd8c756c,
    0x10,0xc0f3de41fbac199fad190659f6db4756c,0x10,0x1437a362d481539c0e67630caa3e34756c,0x10,0xdf7c11a101cbf2a739842836d444c756c,0x10,0x14466c2ef7adb74cd3518986ce7ace356c,0x10,0xe02dd0628aac6e8b440f627192cce356c,0x10,0xc0f4247aa88fc36947f5f78d8c4c6356c,0x10,0x14377be2f587d7d1682a48e448c4c6356c,0x10,0x14377be2f4eae5805681e0d46fcc33b56c,
    0x10,0x1039bed4c9c457b00a81f3595bbb10f56c,0x10,0x1041444b6e4eaf068dacc447529733b56c,0x10,0x10414c1cc239d006c8274843f5f4d6756c,0x10777,0xc16aa418874229ea5e6e97098c4c6356c,0x10,0xc16b40ff34c92cc8735b7ef362c09356c,0x10,0x103d904e7cbb87e197657b08529733b56c,0x10,0x1039ece9f408ed76c1a05f91f5f4d6756c,0x100,0xe2be79e0a9fa5b51d09f404018926056c,
    0x10,0x10414a776c84e1b20581e8d8f22f3a056c,0x10,0xe248cf1e2d10a86d927a60963b1ba056c,0x100,0x103d72222cf78c23a95b6c3fd2a2ee056c,0x10,0x10488ace4d649ccf3ab3ed6075d9ba056c,0x10,0x1039e56a9737d8317e74efe66fbc3bc56c,0x10,0xe24a74724296562d7fa64eb9dc23bc56c,0x100,0x103d99a20ce7988ba8708e2662adffc56c,0x10,0x1039bada90a08f748b60732df15e3e856c,
    0x10000,0x1041261f1a6caeb1984d261aad333e856c,0x1077,0x10414d9ef8375c862c57c18a1fbc3bc56c,0x10,0xc16d856bb47a68af962c4e2d2adffc56c,0x10,0x1039dc4bb38038f7d4e87d4df15e3e856c,0x1006600,0x10182c42f1c3c82e2fed9a4cd99236e56c,0x10,0xc130ecc22f82912127e934cf4d744e56c,0x10,0x143773a9149af3e8bbf3323de5c744e56c,0x10,0x10181a28be1e0e168004675945eeb6e56c,
    0x10,0xbf14aff64d233ec88a2409eee018a256c,0x10,0x1039d745e19b58263be9e40785793fa56c,0x10,0x1018346696793b9c678f940786aaa8e56c,0x10,0x14377b56be9d4f6345555407a37b83656c,0x10,0x12567d1d67fd6a08ea4b4c67dad0c3656c,0x10,0x1039d745d67b30aa345893f0a9a826256c,0x10,0x1039d746de0728b0f7458c01079b68e56c,0x10,0x1446625117c0416727c05e380e7cc3656c,
    0x10,0x1048a7561a4452720c7a658a1fc026256c,0x10,0x144296af397aa71174071055d47426256c,0x10,0xc0f4090d92895611c4b3f60056bf7a56c,0x100,0xdf7c0801ed6d8db074c4e120e98c6e56c,0x10,0xe24989ae1671ddc1abf925169f833e56c,0x10,0x10182d72a94439ecd84798590e9f93e56c,0x10,0x100cf83143f2f84c04d13165a36036e56c,0x10,0x101bf63e325b2b1c34e9523ad169f7656c,
    0x10,0x9f9fbfd2cc25ffab06598e2daeabfa56c,0x10,0x9cd3df6d601a2abd5c03ce2dc1c28e56c,0x10,0x100cfbcbe254ea944af154e2f8ed03656c,0x10,0x10413dbe0e945916c69bf2780ed4c3656c,0x10,0xe2bf258585b3b8b24606a51210626256c,0x10,0x9fa2104320b411fde40f4f00d5d68e56c,0x10,0x10181a3f5018136f0fa7027f492ec3656c,0x10,0xe247ff2e0e4a6b9b1a1414c8dc626256c,
    0x10,0x100cff606b6f7213b6dec54c8dc626256c,0x10,0xc0f3a45409d12b7fcf0e2a01b1ef7a56c,0x100,0x1039b70fcb9e5d967c8cd502220570e56c,0x10,0xc16a15fb66d70e8bb776e6f8851dfe56c,0x10,0x10411defb99b4500aa8eb04bdec3f7e56c,0x10,0xe248c834cf97be3066db8e39932bfe56c,0x10,0xe2be639a70d5dcf8561d68cb11f90e56c,0x10,0xe249a3ddadab2a6b3e4374325a3c3656c,
    0x10,0xc16a2789e5002d58e699806e0d916256c,0x10,0xe2c083d15657d712fd5e806e33be8a56c,0x10,0xe2bdfaa45c75e33192c6806d4d37b656c,0x10000,0x1039be2c1ddcc8247daa4d7098c6bb656c,0x100,0x10413ed4f1982e8ca59bf4e2d2b1ea256c,0x1000,0xbe65721045e31063c26c72ff0b67c756c,0x10,0xc130e4b65c18ddf134e934cdb69b4756c,0x10,0x101819b3b503af8b0c64675963910c756c,
    0x10,0x100cf83143f2f84c04d13165c1028c756c,0x10,0x10181abef135070b9a67f007a3798e356c,0x10,0x100cf60a39cb4d778c38ace2f8eb0e356c,0x10,0xc16c24857bae03d11519806d4d186356c,0x10,0x1442b72583dcd12a69e5e806d4d186356c,0x10,0xc07d9b0ad7da086ca4bd371027109356c,0x10,0x10414577b6390cccbce06a5284a033b56c,0x10,0x1032746a67b1671c4900f4f2ae1fd6756c,
    0x10,0x14300c448c80d962ead41ca8036033b56c,0x10,0x1039bc94187de5fb1161414df16033b56c,0x10,0x14377ad49fed5000a15ec54df16033b56c,0x10,0xc0f3b17ea99567fcd10e2a18bf009356c,0x10,0xe2bfeb287b70ebe348dd806d4d186356c,0x100,0xc1302410efcf99236b64d4af824f4756c,0x10,0x104145702dfe7eb40efd9a4cf7348c756c,0x10,0x1039b70fd502a6d09d73323dcc59b4756c,
    0x10,0x103d69f3ccb9630225fe64f6e6564c756c,0x10,0x1039bc88d17b479fb982967c32ea4c756c,0x10,0x103d7ec865fde5585b089067dacece356c,0x10,0x104124865924fcfa19ce52780ed2ce356c,0x100,0x1039b70af53c38b06bfc3d695e6ac6356c,0x10,0x1041468523c1d6bf729bf278c57233b56c,0x1000,0x1041259e13033c4e4ad702881bbb10f56c,0x100,0x1041259f0cb0c3f6abf0690d36df33b56c,
    0x100,0x104126ca41b76180d05ad2780ed2ce356c,0x100,0xc1315fbf943c1db0826c73009f126056c,0x10,0xe247f5b13bc69afd34c4e121dd0ba056c,0x10,0x1039bda585fd6354623870c0bbffee056c,0x10,0xe2be7585dafe973d254674269bbba056c,0x10,0xe247f5b13bc67618e9f10067919ba056c,0x10,0x1041259cf6e994b7d667eff0a9a43bc56c,0x10,0xe2be757cb00c7269ea32e5121023bc56c,
    0x100,0x103d71a0ff68fe8bd2317bf58c9dffc56c,0x10,0x10412f7a62908aeffb263652849e3e856c,0x1000,0x103d71a123d2a2a2738f0b0852953e856c,0x100,0x1039bda33ae5f03a09c4fb41957461456c,0x100,0x104125ecd9d42924659fd3f0a9a43bc56c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_19 : Solves [3,3] ⟨[577,1058,2058,1100,2160,3968],3967,4095,577,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffffffffff077fffffffffffff077ffffffffffffff0ffff0fff0ff00000,0x1fffffff0ff77ffffffffffffff0f77fffffffffffff0f77ffffffffffffff077,0x1ffffffffff0ffff77ffffffffffffff0fff77fffffffffffffff0ff77fffffff,0x100fffff77fffff,0xe025e53caa496360190179632cab98d6c,0x10,0x1442afb52ffea516246cb143fe80cd8d6c,0x10,0x100d100f9f6d7f94f2058a0963b20d8d6c,0x10,0xe2470d14f6de5772ee42ece43e2418d6c,0x10,0x100d112787de8b86c6cd90f2c171418d6c,0x10,0x101bbfa53e19ce7ceea763cda2880d8d6c,0x10,
    0x143e65f36762f8bb1391b39b04708f4d6c,0x10,0x101b21194a5eff4152e79a6b9dc28f4d6c,0x10,0x10414578d36e2205cb33f0ded2ae534d6c,0x10,0x101008a98ef23feb1b4ae4a662ae534d6c,0x10,0x1441e9aa67d44cc0322244adf15e920d6c,0x10,0x104130ae98e0d90e38f78d9e76dd920d6c,0x10,0x1039ceea8f1e321c001a92439574b4cd6c,0x10,0x12566f202678ed7c95611d874d34578d6c,0x10,
    0x10183ad66035ad0743e606046315920d6c,0x10,0x10487e802d118f569711f9e3b634b4cd6c,0x107,0x1442883551192051e7bb1c55d4708f4d6c,0x10,0x10182c92d885d27f0413654c8dc28f4d6c,0x10,0x104118651caa49ea751b04e2d2ae534d6c,0x10,0x143793327a60dc06e9984d4df15e920d6c,0x10,0x10413050f8720c1764a3a90d36dd920d6c,0x10,0x1039ceea8ad3366dde03b7419574b4cd6c,0x10ffffffffffffff06,
    0xc1e034a402e71908a91e4e2d2b6280d6c,0x10,0x1039ca2594f76f138f2d6f279be7280d6c,0x10ffffffffffffff0,0x12566d3927b831f49257490d36e3719d6c,0x10,0x10413f4d85f196b57cfec72afd4e019d6c,0x10ffffffffffffff0,0x1039cd98b268ff98fc7c97b09578ccbd6c,0x10,0xc0f5aa64c4ed0b829e6e716dc6f5cbd6c,0x10fffffffffffffff0,0x1259378a843bbac89c748c1ebd364cbd6c,0x10,0x124f01b94388d4edb9d67ec47f2e1cbd6c,0x10fffffffffffffff0f,
    0x104444f7c26be09cc8dda2d6b659ad0d6c,0x10,0x104899fb8631f82d4663be0f8a6f8a4d6c,0x10f,0x103d8ae41aa4ee1050c87f3b7194278d6c,0x100,0xe06a898e4fe21b41e5fb21632cab98d6c,0x10,0x143794901e6ef692f5cc4143fe80cd8d6c,0x10,0x101819b34cfb9676d98d9a0963b20d8d6c,0x10,0x1039dd76bcdb03614ead8ace43e2418d6c,0x10,0x143788018ac9016b99087cf2c171418d6c,0x10,
    0x10182d73a4aa0a468f6473cda2880d8d6c,0x10,0x14466485546d8e7f7075ac55d4708f4d6c,0x10,0x100d1ea3f7704e0a1c63254c8dc28f4d6c,0x10,0xc16b63891235a7988b604e2d2ae534d6c,0x10,0x1442b7b6d58ffd0fcb8df4e2d2ae534d6c,0x10,0x14377a8bb8ba94c50aad0d4df15e920d6c,0x10,0x1041259a9457c2215869690d36dd920d6c,0x10,0x1039bc93720a8f1ab50f77419574b4cd6c,0x10,
    0x124f0d84d2148346f468281ebd34578d6c,0x10,0x1442b7b6f6a6bae3ff752963f315920d6c,0x10,0x1039dd7ea7e87d3396690cc9b634b4cd6c,0x10,0xc0f5aa6611dbd1ea7f496de492f8a4d6c,0x10,0x104133a83b6388b76a8ae4e2d2ae534d6c,0x10,0x125678d0bcf005a7be28490d36dd920d6c,0x10,0x1039d65abd988dceda9e97b09576d78d6c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_20 : Solves [3,3] ⟨[578,1058,2058,1100,2160,3968],3967,4094,578,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1000000,0xdf7db4088add783afd2af2a99fe3d156c,0x10,0xc0f5fc47d8ffef69cdcb8de55cb49d56c,0x100,0xdf7dbccf5ae18d3a414ff63bdea36d56c,0x10,0xc0f3b1656470d60de3c1c2edfb2d5d56c,0x10,0xbedbbddcdf517e22cd586a2cb4cc8556c,0x100,0x143b576a880ad4f3dae206c80ec929156c,0x10,0x1437a36d958587ebc88e232b03f1aad56c,0x10,0xdf7e899ebb593836814de6e56753d956c,
    0x10,0x103d6ba2474d6b956adf6996e1b979556c,0x100,0xbedbca4c38cb03534b3c073223d17e56c,0x10,0xc16a11cd1f803ed4cadb176968a44e56c,0x10,0x14379bf9eb00a39fcadd3a3f6adb44e56c,0x10,0xbf172d375de7f71adf6b0d14d2c57e56c,0x10,0x1449f8f71e733b31a4667f09152ac4e56c,0x10077777777777,0xbe656dca8b4385e79b68b6ab823a7e56c,0x10,0xc1315b6ba0afdf7f09ea6cca36733e56c,
    0x10,0xe02faeb4b33f88d32fdab20c75e23e56c,0x10,0xbf520c789fdae9f7bf7e3f4785bb3e56c,0x10,0xe02cfe64062b1b9e9aea01be18cb7656c,0x1007777777777,0xc16cf8fac8bfd71793373644966b0e56c,0x10,0xe248d1ccfc15406bc65a5e220306fe56c,0x10,0x1039de46e03afdb044de199cb75d87e56c,0x10,0xc12ef153034b33b63064ee51e46bfe56c,0x10,0x10414d6474e79bb03fc340f61bd567e56c,
    0x10,0x10411909f1d9c9964af21bd38ec7c3656c,0x10,0xc0f3a727cba41bbf6f05851af87d6256c,0x100777777777,0x100d186853bdb81c1c71b7fc9c577be56c,0x10,0x143b576a84a51f73c31731644966b0e56c,0x10,0xdf7e899f0e0cb310ae52a6220306fe56c,0x10,0xe2c006a3743f5963bac2296e9ce27e56c,0x10,0xe02d67b8a1ae1441b1487a51e46bfe56c,0x10,0xe02cfdb8b02d776f0c91bd38ec7c3656c,
    0x10,0xbe27c3e3997e658b212c811af87d6256c,0x10,0xc16d111df0497b9a060c927f1eaa8a56c,0x1077777777,0xc1315ec5e5bfb2a85b864bf39b416656c,0x100,0xdf7df466b40ac340060c0bc9c3e08756c,0x10,0xc0f346d84fd1db8a0be34f67d1cb4756c,0x10,0xbe629a5d94f986d838719116be898756c,0x10,0x14428ab9e5af43b7aa562cc8fbbd34756c,0x10,0x1010333986d105618f24cf8155a11a356c,
    0x10,0x10176e3338e29aae116d2c0c9cc55a356c,0x10,0xc0f705ce1a72a7b7dfb32e7e38046356c,0x10,0x14376ec3182b618f7136770ae38046356c,0x107777777,0xc0f351d10f94159c064e5b8a38046356c,0x100,0xc0f691804fdb64eee60ed1e14f4f4756c,0x10,0xc13002497fb334cedb6c6f340f958756c,0x10,0x124f24011d5e774621e4b43f516db4756c,0x10,0xc169ae52a6e22f4acad2bc2d409d8756c,
    0x10,0x104119a4082a39e4cbbfe2c4670cb4756c,0x10,0x1039dd2fec5af8ca65abb82cd4025a356c,0x10,0xc16cf8fa97f56489ea93fd0cbba5a356c,0x100,0x103d99a208b07ff5e436921f6f5ec6356c,0x10,0xc131a79d0b9f17ee132efcaaf90c3b56c,0x10777777,0xc12ffc6f1f7fc6251070d21ebba5a356c,0x10,0x1041454ce6a1c6dd9730b9f95f5ec6356c,0x100,0xe249e1b9e39856662a77efcc2afb6056c,
    0x10,0xc131a79d24f8eb5767aac6ac87586056c,0x10,0x1039dc670359f5759afed0955de3ee056c,0x10,0xc16c8eab90623b0e94df93a721346056c,0x10,0x1039e5ba8febd30be66c971616cbee056c,0x10,0x103d905f11de9460889bb6ea5bcbc7c56c,0x10,0xc0f5a099e0d43e539becfe1b226c7c56c,0x100,0x1039e5ba8ff50c82ec547a16a88effc56c,0x10,0xc0f31d26432901978360d0312f9ce856c,
    0x10777770,0x10413e90939366babb8891fdebcbc7c56c,0x10,0xc0f5fc4768b8b98bafede7a188effc56c,0x100,0x1039e5ba90a37bb37dbdf718bc4c23956c,0x10,0x124f14dd482151635973dca6cbe2c3956c,0x10,0x1039d696be90c48c8856aff6076803956c,0x100,0x10413e909a7db7ed4994b331a0e603956c,0x10,0x10411ebee516b97b99d7a9efb7348f956c,0x10,0x10414529d1bf3dbbf8cd8d97b39e85556c,
    0x10,0x1039d696ba581faa030b082d695185556c,0x100,0x1039b78fe33f8e4c9df848f399fba1556c,0x10,0x124eebb80c9fb5b786804be9a8b8bc156c,0x10777700,0x1256836c727f0e477a94d53dd39e85556c,0x10,0x103d88ee4f33b6e71dc496fde95185556c,0x1000,0xbe65e5058723d0cb409ad107438d4756c,0x10,0x143b576a8682ea35e4ced241c24ad8756c,0x10,0xbedbcf6aeab5ede9b1c7c898dd018756c,
    0x10,0x103d67cb2eb6f2dd69611674aac0b4756c,0x10,0x143b29554ecdff3aa165860e2f5234756c,0x10,0x1013d634bcf9e53ff9e7cfeb831e5a356c,0x10,0xbe959a7acc35fdf8f6f08a99dd05a356c,0x10,0x103d6ba248325520d1921d47b174c6356c,0x10,0x10100eb26132c96e70e893784174c6356c,0x10,0x1013ef424751585ec8b83f2381a6c3b56c,0x10,0x10414c1cc0687ee6f0c029b4dd95a0f56c,
    0x10,0xc16a03e7d1206b32721c7b0bf01c3b56c,0x10,0x103d99a20734e1f2a72f4e3bcb60a6756c,0x10777,0x10411f9f3711709459d09dd23174c6356c,0x10,0x125682a76c56267b9ac82673ac08bbf56c,0x10,0xc1313c16599014809f1c271bf01c3b56c,0x10,0x10414529ce10534129eaaf8acb60a6756c,0x100,0xe2c0f69011609f331b44b42d717b6056c,0x10,0xc12ff9828adb08f918ce309b081c6056c,
    0x10,0xc16c8eabe83f9defc5bbaa83e8446056c,0x100,0x103d99b78122b0cdd9e307e60c42ee056c,0x10,0x10411909f1d6b4ef86c76fd3ae87ee056c,0x10,0x1048ad6ec92bc9b376a39083e79fc7c56c,0x10,0xc1e027d82be1467324450f5be06c7c56c,0x100,0x1039b110138102f9fbb2829afcdeffc56c,0x10,0xc12e542e6fa63902924afe81ed9ce856c,0x10000,0xc1e3789895405d695048270dbddce856c,
    0x1077,0xc1e028169dedadb69ebb687779fc7c56c,0x10,0x10411909ec45e66d56a40ae6fcdeffc56c,0x10,0xc1313c1659bccdbe9902678aed9ce856c,0x10000,0xc0f69009a3e2fbce42ba19c174151256c,0x10,0xc0f4e88402f5f0aa77649ee2f7461256c,0x10,0xc0f5f89fb5aa2c8b7b560b50125a1256c,0x100,0xc0f3923ee4f7b6a29a1672a416ebd256c,0x10,0xc0f343302eec293446ebc77d37ba1256c,
    0x10,0xc197c67fdb96da65369c795356422e56c,0x10,0xc196326c07b74266693811eeb1722e56c,0x100,0xc19624d3adcb43c2c0bf4d2a96bcee56c,0x10,0xc19606d6a1cafd5c64c9f74cbea29a56c,0x10000,0xc15c98201660010bf01d82c399e29a56c,0x1070,0xc0f3433010cdf5332f58b60056422e56c,0x10,0xc0f4df7e1060720c105d6a01b1722e56c,0x100,0xc0f4b3d8f97819a4084eea18bea29a56c,
    0x10000,0x101814bf31b89af733537ea1d518f6056c,0x10,0x143b576a84c6f08dce3e3e1be3c306056c,0x10,0xbedbcf6ab33a25adb3e65a194f446056c,0x10,0x1039e5ba863d0c10dc81614a1055ee056c,0x10,0x1437a36d975229bd179c60dfa4a0ee056c,0x10,0xbedc64a2c80585793edc7ddec2b46056c,0x10,0x1442bf645aa2f90834ec615e456fee056c,0x10,0xbe62fea328df83f3c2e0f2fab53c7c56c,
    0x10,0xbedb60f696a98f45a0f8a765d06c7c56c,0x10,0x1039e5ba90b394fec9c1befddbdeffc56c,0x10,0x1437a36d8d8b3b9e49f2c89b9bdeffc56c,0x10,0x143b1f755c09124c73169c28bdd9ce856c,0x10,0x10414a776ab72ff8a948ee1c3d47ce856c,0x10,0xc12ec64a854c26ce842bf94dc6af1456c,0x10,0x1252c77214b4dadf9b5368822f2bd4056c,0x10,0x1442bf64616d34057c00d0a8297fce856c,
    0x10,0xc1e011698831eefc9ee3a38d96af1456c,0x10,0x12591ee760ab78d4df42f987692f36c56c,0x10,0x1039e5ba864929365d3c67279bdeffc56c,0x10,0x10414b03db95ca660d887f2afd47ce856c,0x10,0xc0f65f0766edd67449cbb16dc6d14056c,0x10,0x124f14dd4329791f08e972c47f2bd4056c,0x10,0x1048abcc5de8edc833b1120f8a6f36c56c,0x10,0xc0f68dd7928dcf577a48ade492f36c56c,
    0x100,0x10183a9db10f4647961a9c6ab823a7e56c,0x10,0xe24989ae1671ddc0970488ca36733e56c,0x10,0xdf7e0be8a7bcfbf5655cf60c75e23e56c,0x10,0x101be87af20e37f4b32dbe34785bb3e56c,0x10,0x101bc193b34d4e40b6f8c44e718cb7656c,0x10,0xa08f2926aba1e0ce3c3f26c6d93a2656c,0x10,0x9d87928f4a72f7e1634966c6ff674e56c,0x10,0x1010ca5880cca74e629eae6c8cc74f656c,
    0x10,0x103d905630b536992139cd21ebbc4f656c,0x10,0xc0f5936da0f6f93713d6111a22ab2256c,0x10,0x9fdc7bedad4cf5e5c1bd2fde95764e56c,0x10,0x10183a91b9ee99d56587d8fabdd24f656c,0x10,0xc1308c6544bf1bad7ecea773e0ab2256c,0x10,0xc0f4edacc3060ca82c402a01b1ef7a56c,0x10,0x1010c67876e97c99c83f32b7dd0ab2256c,0x100,0x101be6d5079e8236d8d3eafc9c577be56c,
    0x10,0x1442b08a68344b60d00ca7644966b0e56c,0x10,0x100d1f1a89b80c5c54ca84e220306fe56c,0x10,0x103d8b5f1117d10bfdb19c56e9ce27e56c,0x10,0x1010ab93bdc145ca311d8ae51e46bfe56c,0x10,0x14463d08f8e06f3026709fc75ec7c3656c,0x10,0xbf14b9b6c7af02513e4a1b8af87d6256c,0x10,0xc16a276a8f05c54fa1ca1b8b1eaa8a56c,0x10,0x14376e2ca4812cb08a05d1b8a3823b656c,
    0x10,0x125683b63bc0a3f50dc2f5f95f60bb656c,0x10,0xc0f4c0bf09aed811e3ebe7a1892ea256c,0x10,0x124ef5506d8da4d72a19c0615a0180e56c,0x10,0x14464397592928f6083c01d23176bb656c,0x10,0x1039afdfeb55a693a072fae6fce2ea256c,0x10,0xc0f3367512026947bc2752bd973a3a56c,0x10,0x14378907e8118f08d0d02f279be2ea256c,0x100,0x101bef9c1ccbffdf84d3eafc9c3e08756c,
    0x10,0xc12ed60d656f6a67cff4db67d1cb4756c,0x10,0xbe6572482a5bfb9cc810d516be898756c,0x10,0x1018138d9b299e986a5c6f08fbbd34756c,0x10,0x1442a0a08a1ccacbe83a3e14e5a11a356c,0x10,0x1010c2882f715dee4394966c8cc55a356c,0x10,0xc16a276a8f05c54fa1ca1b8a38046356c,0x10,0x143773a32658ce53706a51b8a38046356c,0x10,0x1247b43ebe5bf78f44c6226aab11bbf56c,
    0x10,0xc0f61fdef3ced3c1d3d611312fbc3b56c,0x10,0x1032656b6518f1537f7bd2fff8bca6756c,0x10,0x143020874185c0ec21db6ddc42dbc3b56c,0x10,0xc130e4e75a49cebcefcea78aedbc3b56c,0x10,0xc0f4a774199a1f62cc402a18bf009356c,0x10,0x143b488daf65b56cbf4f32b94ddbc3b56c,0x100,0xe2c08425bda0039bc63eafcc2afb6056c,0x10,0x103d928bf61c43d8cc0a9c6ac87586056c,
    0x10,0xe24a6dfe83d016ae7b4b4955de3ee056c,0x10,0xc1315ff778b508e98810d3a721346056c,0x10,0xe335c7cdbe27ed617ea9b1616cbee056c,0x10,0x10412ef178adcad6243a3dfdebcbc7c56c,0x10,0xc0f579572a81f73569db511a226c7c56c,0x100,0x1039dd75bcd7e5b758158e7a188effc56c,0x10,0x1039de8b06d28787ede39d1312f9ce856c,0x1000,0x103d8adb8d376ba3c004c271beffce856c,
    0x1000,0x1039de8dca2b48eb74be39a7dc6af1456c,0x10,0x1039cb1d0b4d513a3703fe7a188effc56c,0x100,0x1039d6e1d5878fc8e2d4d718bc4c23956c,0x10,0x103d928bf7d50d0154bdb8a6cbe2c3956c,0x10,0xc13023feab9b53c7855c3f6076803956c,0x100,0xc1315ff778b508f68529731a0e603956c,0x10,0x10411f03c4850e9e41f7a9efb7348f956c,0x10,0x103d7ecba45795b29599313dd39e85556c,
    0x10,0x9fdc3f95c62e26ee66096fde95185556c,0x100,0x1039b709e6c0813b51ea506159fba1556c,0x10,0x103276902e9fc66d788c3efff8b8bc156c,0x1000,0x104132c8dc3f51c822efef8acb5cbc156c,0x1000,0x103d928ace05b7bc6194c2c47f29ded56c,0x10,0x103d85dcb683a278a0ebd2fde95185556c,0x100,0xbe64f77d735f58557361b107438d4756c,0x10,0x1442a4780715ec3b9d0a9c81c24ad8756c,
    0x10,0xbe6363a2feacc8b0869af098dd018756c,0x10,0x103d8b5f23c4a5c3be666f34aac0b4756c,0x10,0x1010cc84341f40613a56684e2f5234756c,0x10,0x1442a09cefb605d97265fcb3831e5a356c,0x10,0xbeda78790a47cadba0cc8fabdd05a356c,0x10,0x1048a14c2083dc29259361d23174c6356c,0x10,0x1446563efebe3aa16fce01d23174c6356c,0x10,0x143b2f4f88d3fb97fb39d8fb81a6c3b56c,
    0x10,0x1252afe3f227c59bc739d9039d95a0f56c,0x10,0xc12f3f76d3d28a945ca7271bf01c3b56c,0x10,0x12566d394f98a74545b29f8acb60a6756c,0x10,0xc1e1e3673fcf1c8c24fe070dbdfc3b56c,0x10,0xc0f5e2c9527458e25a6708f39a409356c,0x10,0x1442b835c05f0e82ebe3d781b981c3b56c,0x10,0x103d7fd4d43b7721eb007271bf01c3b56c,0x10,0x125678d2ae8daee75fb99f8acb60a6756c,
    0x100,0xe2c08425bda0194649c9742d717b6056c,0x10,0x1256710f7f7cd41bd335f309b081c6056c,0x10,0xc12f51524d05d5fd469aea83e8446056c,0x100,0xe284c995504188518a96be60c42ee056c,0x10,0xe2c0ed93da56fb82a6653d3ae87ee056c,0x10,0x104896eb58aa0e2420feda87779fc7c56c,0x10,0xc1e1a5f9dffa918ac25ae773e06c7c56c,0x100,0x10413eda4d38e946e986dae6fcdeffc56c,
    0x10,0x103d708483f48a4ead6d2678aed9ce856c,0x10000,0x10489ac2910482cc54083070dbddce856c,0x100,0x103d8adb8d27b89f8b544019d96af1456c,0x10,0x1039d24399d113cf5d81bae6fcdeffc56c,0x10,0x103d7f48620a66a0f73cea78aed9ce856c,0x1000,0xe2be757cc6f69013763e5941fb17eb56c,0x10,0x103d928bf61c43d8cc0a81e613838eb56c,0x10,0xc12f51524d05d69b4fe6110e534ceb56c,
    0x100,0xe284e3d3434f6c1a766629a89deeab56c,0x10,0xc1315ff778b508e988107e81bebceb56c,0x10,0x1041468788100a3239e49aa1cbd450756c,0x10,0x103d89c0f979f49a556ac061e18750756c,0x100,0xe24a0433a7b339a12fd3cb7ceabfc756c,0x10,0x103d6b0731b48511b9464863525a57356c,0x10000,0x10414688a248d6cb8db1ac329ede57356c,0x100,0x103d928ab95c8ba1187c9e5efd6b79f56c,
    0x10,0x103d8c896e9e39915094dc61e18750756c,0x10,0x1252c43aaa4de223cf94dc63525a57356c,0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18_21 : Solves [3,3] ⟨[1041,1058,2058,1100,2160,3968],3711,4095,1041,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10000,0xdf0e821f82441d38535621616414b7d6c,0x100ff0,0xdf1461e88944b1967c60d9786fc0b7d6c,0x10,0xdd8eb0da6a0adff97a68c58fdd1077d6c,0x10,0xdc900c0c41c0cd0ce9984b0e683377d6c,0x1f0f7f7ffffffffffff07f7fffffffffff07f7fffffffffff07f7fffffffffff0,0x10ffffffffff0ff7f7ff7fffffffff0ff7f7fffffffffff,0x9f3593dfb13adc297fbc80b8fb21cbd6c,0x10f7f7fffffffffff0fff7f7ff,0x14342a09430de08251d7afe1c731019d6c,0x100ffff7f7ffffffffffff0ff,0xbf97168005ddb2c3f364d4af6f1e98d6c,0x10,
    0xc21476ea0c835ea4bd032a382f9c18d6c,0x10,0x100418fc9ea717f8a38b01b627a28d8d6c,0x10,0xdf519542d09c4d40682967b85ec0d8d6c,0x10,0x1024449cffd280b08550a0da379b0f4d6c,0x10,0x1009f5f7964924b9cd4e527761d48f4d6c,0x10,0xc1ebbb0ad774a22e85c6ece96c9534d6c,0x10,0x14474570643fbbc4df7c9ece96c9534d6c,0x10,0x104b25fc39b8994df36bf278c570920d6c,0x10,
    0x1032b154dc8f11fd2da3317a514ed78d6c,0x10,0x1050b3f8a3247537573a47e6aa8c578d6c,0x10,0x100a58b61bc17a0277d7027fffca920d6c,0x10,0x10366551e08e3e7aefefebc3650cb4cd6c,0x1077,0x1446abe9554c110b28182cda379b0f4d6c,0x10,0x1009aeb82d7e8cdbe35ad27761d48f4d6c,0x10,0xe2b619510e493069d0f8ece96c9534d6c,0x10,0x124b146f80a52ce4185ad278c570920d6c,0x10,
    0x103221eaad9a52045f5af17a514ed78d6c,0x10fffffffffffff0,0x10100109266aeb6451e389723dee4cbd6c,0x10ff7,0x101c31d81f5adf9cdd3da6b741ba1cbd6c,0x10,0x101115f6ca1cc929302c0489a68e4cbd6c,0x10f,0x101c32a9d320a2298f7f89723dee4cbd6c,0x100,0xbf5b159540e4b3bc2b61b1e13c1e98d6c,0x10,0x104ca343e29e1ca9357280f781f9c18d6c,0x10,0xbf39c1a0180f5b40ea50eb5911a198d6c,0x10,
    0x10202de003bedf64f8b508b008fb418d6c,0x10,0x101b6bf9930360333ca5ef8414829b4d6c,0x10,0xbf0ef714b1564a9844cbd213ebc1b4d6c,0x10,0xc1ec1b98d9d7198a65ffe7c81c9534d6c,0x10,0x144e2211d26f974064cffe7c81c9534d6c,0x10,0x1260644286ba228b5d09cd22af8f220d6c,0x10,0xc214773039cb5488bdf70b9cfb9678d6c,0x10,0x125d199f7d6a8c4894c2a7df7ff8278d6c,0x10,
    0x101f54a4bc5ce4ed8f07d8fb81a5220d6c,0x10,0xc214773186ade9dbe1f523ee6e744cd6c,0x10,0xc21ffc8dcb21a19c5b5b030617b8a4d6c,0x10,0x10202de52bcca55714c8546be758278d6c,0x10,0x101b93f9ccdd5b979d2b7d213ebc1b4d6c,0x10,0x1442a25f8b53f32c86e2ee7c81c9534d6c,0x10,0x103d3d521b179717d10470b9cfb9678d6c,0x10,0x12527c6b50a55f0f44b9a7df7ff8278d6c,0x10,
    0x143b928f93a0b59c052b88fb81a5220d6c,0x10,0x103d3d73441201313a2b523ee6e744cd6c,0x10,0x125d98602ade5ee1ee44ce00a9edad0d6c])
  decide +kernel

private def children_check_2_20_18 : List Node :=
  [⟨[7,1058,2058,1100,2160,3968],3711,4095,7,[3,3,3,4,4,5],[]⟩,
    ⟨[19,1058,2058,1100,2160,3968],3711,4095,19,[3,3,3,4,4,5],[]⟩,
    ⟨[21,1058,2058,1100,2160,3968],3711,4095,21,[3,3,3,4,4,5],[]⟩,
    ⟨[22,1058,2058,1100,2160,3968],3711,4094,22,[3,3,3,4,4,5],[]⟩,
    ⟨[25,1058,2058,1100,2160,3968],3711,4095,25,[3,3,3,4,4,5],[]⟩,
    ⟨[37,1058,2058,1100,2160,3968],3711,4095,37,[3,3,3,4,4,5],[]⟩,
    ⟨[41,1058,2058,1100,2160,3968],3711,4095,41,[3,3,3,4,4,5],[]⟩,
    ⟨[67,1058,2058,1100,2160,3968],3711,4095,67,[3,3,3,4,4,5],[]⟩,
    ⟨[515,1058,2058,1100,2160,3968],3967,4095,515,[3,3,3,4,4,5],[]⟩,
    ⟨[517,1058,2058,1100,2160,3968],3967,4095,517,[3,3,3,4,4,5],[]⟩,
    ⟨[518,1058,2058,1100,2160,3968],3967,4094,518,[3,3,3,4,4,5],[]⟩,
    ⟨[521,1058,2058,1100,2160,3968],3967,4095,521,[3,3,3,4,4,5],[]⟩,
    ⟨[529,1058,2058,1100,2160,3968],3967,4095,529,[3,3,3,4,4,5],[]⟩,
    ⟨[530,1058,2058,1100,2160,3968],3967,4094,530,[3,3,3,4,4,5],[]⟩,
    ⟨[532,1058,2058,1100,2160,3968],3967,4094,532,[3,3,3,4,4,5],[]⟩,
    ⟨[536,1058,2058,1100,2160,3968],3967,4094,536,[3,3,3,4,4,5],[]⟩,
    ⟨[545,1058,2058,1100,2160,3968],3967,4095,545,[3,3,3,4,4,5],[]⟩,
    ⟨[548,1058,2058,1100,2160,3968],3967,4094,548,[3,3,3,4,4,5],[]⟩,
    ⟨[552,1058,2058,1100,2160,3968],3967,4094,552,[3,3,3,4,4,5],[]⟩,
    ⟨[577,1058,2058,1100,2160,3968],3967,4095,577,[3,3,3,4,4,5],[]⟩,
    ⟨[578,1058,2058,1100,2160,3968],3967,4094,578,[3,3,3,4,4,5],[]⟩,
    ⟨[1041,1058,2058,1100,2160,3968],3711,4095,1041,[3,3,3,4,4,5],[]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_20_18 : children ⟨[1058,2058,1100,2160,3968],3711,4094,1058,[3,3,4,4,5],[]⟩ 3 true = children_check_2_20_18 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_18 : Solves [3,3,3] ⟨[1058,2058,1100,2160,3968],3711,4094,1058,[3,3,4,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1058,2058,1100,2160,3968],3711,4094,1058,[3,3,4,4,5],[]⟩ 3 true, Solves [3,3] q
  rw [eq_children_check_2_20_18]
  intro q hq
  simp only [children_check_2_20_18, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_20_18_0
  · exact check_2_20_18_1
  · exact check_2_20_18_2
  · exact check_2_20_18_3
  · exact check_2_20_18_4
  · exact check_2_20_18_5
  · exact check_2_20_18_6
  · exact check_2_20_18_7
  · exact check_2_20_18_8
  · exact check_2_20_18_9
  · exact check_2_20_18_10
  · exact check_2_20_18_11
  · exact check_2_20_18_12
  · exact check_2_20_18_13
  · exact check_2_20_18_14
  · exact check_2_20_18_15
  · exact check_2_20_18_16
  · exact check_2_20_18_17
  · exact check_2_20_18_18
  · exact check_2_20_18_19
  · exact check_2_20_18_20
  · exact check_2_20_18_21

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20_19 : Solves [3,3,3] ⟨[2053,2058,1100,2160,3968],3695,4095,2053,[3,3,4,4,5],[3]⟩ := by
  apply replay_ok (w := [0x1000004640,0x143b2c7d7338b5fa0a2eee1003a40aa96c,0x10040,0x70a1f5e3d087de28e8d2e277464f4e96c,0x10,0x7efa2e037b87981da08e6229840a7a96c,0x10f040,0x1252727f191be47f96a264fdf4cba4e56c,0x100f0f00464646464,0xe2f4656c41fdea2d2c8bb90bd68e4e56c,0x100666666fffffffff0ffffffff0,0xe2f6612eb3c4649dbe3f44caf2f1af56c,0x10,0xbe62fa0de902305ceda7a9aa6c71af56c,0x10,0x168455d4f0c37542c54551d44a3fce756c,
    0x10,0xc1a27c77c9d6e5e7b7a96b8a118f2756c,0x10,0x1680d79af8dff5a11ffb836eb00f86756c,0x10,0xe5868b1be46316fca283d87ee69a9356c,0x10,0x1680d94525902507f644c78f7253cbf56c,0x10,0xe2f4bb907127930143a3f37fba9a9356c,0x10,0x13b9dba549fb97b0b3b453542237ebf56c,0x1000004,0x140f05babd5c072fca0bee7cca8efbb16c,0x100ff0,0xbba0f5ecb59c554e079dc840247afb16c,
    0x10,0x13e9b18e098021c94486596be7f3c7b16c,0x10,0xe2f442505ced9bbc24ba404350fafb16c,0x10ffffffffffffff0fffffffffffffff0ffffffffffffff0,0x13e64bf1f8063b231a1bc36eb0153c416c,0x1fffff06666fffffffffffffffffff066f7fffffffffffff0fffffffffffffff0,0x100000466ffffffffffffff0fffffffff,0xd5526b4672c95c16a2c4085dedab7496c,0x100ff0ff0,0xb915380843ea296b079db0efcf9b7496c,0x10,0x13e9b198c4866347733a321775b1f7496c,0x10,0x13e64c9aaf0e83edc9dab751615eb7496c,0x10fffff7ffffffffff0fffff7fffffffff0fffff7ffffffff0,
    0x1680d87d952e876b4d0b478f725543d96c,0x10660ffff7ff7ffffffffff0ffffff7fffffffff0ffffff7fffffffff0,0xb98e8e006d1c4a79484a0f4e97241596c,0x10,0xe58c60193ec5e47544a57fab6f1b5596c,0x10,0xfc3558ef8c2ca253ba12e24b1e241596c,0x10,0xdda8f75b0ec9813744de3eab46a37196c,0x10,0x15fbd8afd022d4f85ccd3c8161cac3196c,0x10,0xdda8dbbe041595dd9980fb8d1cac3196c,0x10fffffffffff06677777666,0xfc366073548f4015b6234c5c99775696c,0x10fffffff,
    0xfc3660735b463cd8251b316c99775696c,0x10ffffffffff0,0xdd702ed09c235fab7848a0c32dab5696c,0x10fffffff,0xfbffde18bd4dc9cf460f312b2dab5696c,0x10ffffffffff0,0xfbfea007ddf529233cf03d143bae2f96c,0x10,0xfbfe35f7bcb126a392bf7d143bae2f96c,0x10ffffffff,0xfbffff230d0e538c47d804243bae2f96c,0x10ffffffff066,0xe2c0090836c05926e67377e34720bd96c,0x10fffffffff0fffff,0x11d1745bccd95ffd6acc4f87e1d297d96c,0x10fffffffff0fffff,
    0xd28d11454e033246afc4f87d36835696c,0x10fffffffff0ffffff,0xfbfebbd61acc0d196bcafc9304d75696c,0x10f,0x11fa2bdd38656df71855633df78175696c,0x10ffffffffff0fff,0xb9ce4dc41a50f1d5e78aa57e36ee2f96c,0x10ff,0xd85b347abb91b1e1daa1b3ce29ae2f96c,0x10ff0ff0ff004fff,0x9fdd79f00a48a3ea26f64a3eb7fb7496c,0x10fffffffff0fffffffff0fffffffff0,0xc16c1aea6c8b519bcf58354223963d96c,0x10ffffffff0fffffffffffffffffff0,0x11fa473104dfa868b523de9eaf46b5696c,0x10ffffffffff0ffffffffff,
    0xdd71b86852968e8ad05b4eaa49ce2f96c,0x10fffffffffff0ffffffffff,0xd51e30c2780a511d63dea9f8e7d10896c,0x10ffffffffffff0fffffffff,0x76e5c6a19dd1d437a567a79461be2f96c,0x10ffffffffff07ffffffffffffffff0fffffffff0f,0xd4e193705d2dce7eabe4030249ce2f96c,0x1007fffffff,0x13b9efeae61acbcf3f9094a9c172d1596c,0x10,0x1654cc4173a51c386d1d00e0a875b5596c,0x10,0x9572c93453b69ef2429a60d35c5f5596c,0x10,0x140f1ba44602aaf6a04fcaedb03d01596c,0x10,
    0x11d176055eeaa28dad35afb4a95c75596c,0x10,0x1069eea8512a4439f2c2af83cd04f7196c,0x10,0x1624a8694b76742f59e3258d7a6583196c,0x10,0x162f75e009032b8006ed098d7a6583196c,0x10,0xfc3376c7bb82142f35d098d6bfd15d96c,0x10,0x15cf82b8b1ab43382b88e6bf826f95d96c,0x10,0xd51cdbfecac2d58c12140452d87f8996c,0x10,0xfbfd1ee8a9a439b30f8a42eb38a1b596c,0x10,
    0xf96f4936a48a83c36f8ee69ec4195d96c,0x10,0x11fa2bdad7ac67a45f700f7b05d5d5d96c,0x10,0x11d17602ff5eb1bb599de9fe6a17f8996c,0x10,0xfc35dd950b437b3c61139fe6a17f8996c,0x10,0xfc35372d4d41f506329a58d6bfd15d96c,0x10,0x9803a4fb880b8813b7a40452d87f8996c,0x10f040,0xfc5cec9ef6a1ab77f6f64fdf4cba4e56c,0x1004,0xf9e5c8c005e4e7ec54f968b18fcb0f56c,0x10,
    0xbc94e0e3d811045380805b7352f5eb56c,0x10777777,0xfc704841115d5a875ccda6162e181756c,0x10fff04,0xdde854bbcfb86a261e16c8181d666056c,0x10,0xdc826ea1df5091053711866ce0b8e056c,0x10fffffffff,0xdc7ffcd8266894dc1de3866ce0b8e056c,0x10fff04fff,0xdde854bbcfb8ba8524af52a0727c1256c,0x10,0xf8c07cbc0c4afd870dc19bd336ac9256c,0x10fff,0xddda5fedc8520231db7377e347289256c,0x10fffff,
    0xdd285c014e0d10dd9aa452a0727c1256c,0x10ff04fff,0xdde854bbcfb86a261ff2e08f736c1256c,0x10,0x1415c30eeb8e3e5226b3a2a02c88c9256c,0x10fffff,0x1415ed27ae09a6db66785ea02c88c9256c,0x10ff,0x11f99cb6d71d0eed56374783cd0d49256c,0x1000004,0xdf6851a2fb20be86ca8748c23a837496c,0x100ff0,0x1006846513184b5230b93d5d9993b7496c,0x10,0xdc372c5619bd457e268bec913abf7496c,0x10,
    0xdc54cc3d4eb099f4d9c2651125847496c,0x107f7fffffffffff07f7ffffffffffff07f7fffffffffff0,0xbdb347b6a2dfabd4c05ac09bcf963d96c,0x17ffffffffffff0ff7f77fffffffffff0f7f7fffffffffff0f7f7fffffffffff0,0x10ffffffffff0ffff7f7ffffffffffff0ff7f,0x103c3bb2b9f19c0ba91538a5269ce2f96c,0x100fffff7f7ff,0xbf97167fb36951137952fba41dad1596c,0x10,0xc0897866ccc2c4fa80bda3da4d5b5596c,0x10,0xbdea02b5b946dff7f3870c18105f5596c,0x10,0xdf10fc583aa2e63f71d6a23107d01596c,0x10,0x1449d12dcdb596aa8e06f4484304f7196c,
    0x10,0x1031d814851b84c726022451f06583196c,0x10,0x100568ba0be0fce33d339451f06583196c,0x10,0xe09295a70830f6ad4a9d451e1fd15d96c,0x10,0xc1ebbb0af0e2b34a04c9ecf402f95d96c,0x10,0xe321ff8469fd9728bac1bf58907f8996c,0x10,0xe3598b46b7530e63260c2f3298a1b596c,0x10,0xbf24c5635f8a080df7ca679aa0195d96c,0x10,0x104bc3fcb98e06bbaefca4e2cf17f8996c,
    0x1077,0x1018ca1105c37f695a12ac484304f7196c,0x10,0x1031d24d55cff448b244c451f06583196c,0x10,0xdf0bb95c142bf2e8944c451e1fd15d96c,0x10,0xc16234e8552cc359d0f8ecf402f95d96c,0x10,0xe209791232f502eb6e31bf58907f8996c,0x10fffffffffffff0,0x10023d59a7adc91c54a1e4e2cf1be2f96c,0x10ff7,0x1446ab98b56ea5392ae3fabb491ce2f96c,0x10f,0x143b92601e788a4d1b895b1e0c1be2f96c,
    0x10,0x1011166565c87de69b8ae4e2cf1be2f96c,0x100,0xbf5b1594ee70520bb14cb607b7ad1596c,0x10,0xe36d42bd3da541826136e94cc19b5596c,0x10,0xbf5bd6b0e83a339ec34b49622e9f5596c,0x10,0x165ff4ca3ec66f11e06a9b008efb35596c,0x10,0xbf590685c07e225d943d14f0643b7196c,0x10,0xc2226ba22df368a06ca31312da443196c,0x10,0xbe74422bcdb1ba9c6b8c1312da443196c,
    0x10,0xbd64b2c7ea0b3609d7141311f3bd5d96c,0x10,0xc1ec1b98d9d7198a65ffe7d2b2f95d96c,0x10,0xc11d97add2163e42d0ebe7a14f8f8996c,0x10,0xc118a7a24db35bb53d61fd9d5bb1b596c,0x10,0xbeeab0053c8485eccd00627950195d96c,0x10,0xc03f5fc6e1a19b3f7d2fae6f948f8996c,0x10,0xc04e38b8c063ed942f65bfbddcd3e196c,0x10,0xbf5b151719f81912e102f279848f8996c,
    0x10,0xbe69945f0316f091b8921312da443196c,0x10,0xbe69945f0316f091b8921311f3bd5d96c,0x10,0xc12c0b7c485984fbd03fe7a14f8f8996c,0x10,0xc12c0b6b7c6484050891fd9d5bb1b596c,0x10,0xbeda9455d0cd7e886e2f627950195d96c,0x10,0xc16264633bed4e0e681bae6f948f8996c,0x10,0xc1ddcad855957b37d906a409ccf60d96c,0x10fffffff0,0x7e844c312f9c93fa3163651bafee2f96c,
    0x10fff,0x14c09721ef9a9b0c990f8ece9336e2f96c,0x10,0x18708a7f22f137477c02ba9a4e36e2f96c,0x10,0x570e3cb9e978f6cfed815294f2437f96c])
  decide +kernel

private def children_check_2_20 : List Node :=
  [⟨[7,2058,1100,2160,3968],3695,4095,7,[3,3,4,4,5],[]⟩,
    ⟨[35,2058,1100,2160,3968],3711,4095,35,[3,3,4,4,5],[]⟩,
    ⟨[37,2058,1100,2160,3968],3711,4095,37,[3,3,4,4,5],[]⟩,
    ⟨[38,2058,1100,2160,3968],3711,4094,38,[3,3,4,4,5],[]⟩,
    ⟨[41,2058,1100,2160,3968],3711,4095,41,[3,3,4,4,5],[]⟩,
    ⟨[67,2058,1100,2160,3968],3695,4095,67,[3,3,4,4,5],[]⟩,
    ⟨[515,2058,1100,2160,3968],3951,4095,515,[3,3,4,4,5],[]⟩,
    ⟨[517,2058,1100,2160,3968],3951,4095,517,[3,3,4,4,5],[]⟩,
    ⟨[518,2058,1100,2160,3968],3951,4094,518,[3,3,4,4,5],[]⟩,
    ⟨[521,2058,1100,2160,3968],3951,4095,521,[3,3,4,4,5],[]⟩,
    ⟨[545,2058,1100,2160,3968],3967,4095,545,[3,3,4,4,5],[]⟩,
    ⟨[546,2058,1100,2160,3968],3967,4094,546,[3,3,4,4,5],[]⟩,
    ⟨[548,2058,1100,2160,3968],3967,4094,548,[3,3,4,4,5],[]⟩,
    ⟨[552,2058,1100,2160,3968],3967,4094,552,[3,3,4,4,5],[]⟩,
    ⟨[577,2058,1100,2160,3968],3951,4095,577,[3,3,4,4,5],[]⟩,
    ⟨[578,2058,1100,2160,3968],3951,4094,578,[3,3,4,4,5],[]⟩,
    ⟨[1027,2058,1100,2160,3968],3695,4095,1027,[3,3,4,4,5],[]⟩,
    ⟨[1057,2058,1100,2160,3968],3711,4095,1057,[3,3,4,4,5],[]⟩,
    ⟨[1058,2058,1100,2160,3968],3711,4094,1058,[3,3,4,4,5],[]⟩,
    ⟨[2053,2058,1100,2160,3968],3695,4095,2053,[3,3,4,4,5],[3]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_20 : children ⟨[2058,1100,2160,3968],3695,4094,2058,[3,4,4,5],[]⟩ 3 true = children_check_2_20 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_20 : Solves [3,3,3,3] ⟨[2058,1100,2160,3968],3695,4094,2058,[3,4,4,5],[]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[2058,1100,2160,3968],3695,4094,2058,[3,4,4,5],[]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_2_20]
  intro q hq
  simp only [children_check_2_20, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_20_0
  · exact check_2_20_1
  · exact check_2_20_2
  · exact check_2_20_3
  · exact check_2_20_4
  · exact check_2_20_5
  · exact check_2_20_6
  · exact check_2_20_7
  · exact check_2_20_8
  · exact check_2_20_9
  · exact check_2_20_10
  · exact check_2_20_11
  · exact check_2_20_12
  · exact check_2_20_13
  · exact check_2_20_14
  · exact check_2_20_15
  · exact check_2_20_16
  · exact check_2_20_17
  · exact check_2_20_18
  · exact check_2_20_19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_21 : Solves [3,3,3,3] ⟨[73,2062,2160,3968],3181,4095,73,[3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x100])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_22 : Solves [3,3,3,3] ⟨[1089,2062,2160,3968],3689,4095,1089,[3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1444454564500ffffff6f0f00055555ffffff60f0f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_0 : Solves [3,3,3] ⟨[37,1096,2062,2160,3968],3711,4095,37,[3,3,4,4,5],[1]⟩ := by
  apply replay_ok (w := [0x120])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_1 : Solves [3,3,3] ⟨[69,1096,2062,2160,3968],3695,4095,69,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10060])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_2 : Solves [3,3,3] ⟨[545,1096,2062,2160,3968],3965,4095,545,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x155555555666f5ffff06f6f6fffff066f6ff6ffffffff00f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_3 : Solves [3,3,3] ⟨[548,1096,2062,2160,3968],3967,4094,548,[3,3,4,4,5],[3,1]⟩ := by
  apply replay_ok (w := [0x1524422ff65f24f22ffffffffff066f44f64ffffffff0222f0f00f0f000024220,0x12442255])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_4 : Solves [3,3,3] ⟨[577,1096,2062,2160,3968],3949,4095,577,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f0ffffff06ffffff0ffffffffff0666666f0ffff066ffff0666fffffff0f0ff0,0x10ff6ffffffff0fffffffffffff0ff666f6ffffff,0x134011be5ed84e0da76a8d7041c17c1b6c,0x1060ffffff0f0ff0fff0ff00006ffff,0x11a1594de789536fafbe4c3ed0378cb76c,0x10fff06,0x112ad9babf9cf17f18e8a51765dc32576c,0x10ffffffff0,0x1330b131c252384697b912a079ce72576c,0x10ffffffff06,0x12bac863eefa7f7f5bad8e08af26e3376c,0x10ffff0fffff,0x1270b8acf876dd079d347108d46532576c,0x10fffffffff0fff,0x13d3a09e3062d6c02a7e6c79271332576c,0x10ff,
    0x133b70e4d1e1bdf4c90377647433a2576c,0x1ffffffffffff0ffff7ffffffffffff0ff7ffffffffffffff0ffffffffff05fff,0x10fffff7ffffffffffff0fffff,0x133415f4ea53b4806fc40db384db7c1b6c,0x10ffffffffff0f,0x14cf6fb0f3c8605215d7356479ce9c1b6c,0x10f,0x133f80f730caf84e24237fc823f40c1b6c,0x10ffffff,0x13337806055f2bbf5ce4569e99340c1b6c,0x10ffff7fffffffffffffff0,0x1398609adf8a3b60aa6ebc07169b7c1b6c,0x10f,0x133f80e49226caee91ade3a04e7a7c1b6c,0x10ffffffffff0,0x138cf5bfd5a65ef2f2e99a750af97c1b6c,
    0x10ffff,0x149745e6406284c37ea1828f73397c1b6c,0x10ffff,0x149794df2a8caaa06027c4cb43f97c1b6c,0x10,0x112638b358f981a8281774cb43f97c1b6c,0x10,0x1333c72208d121b93903115ebff97c1b6c,0x10,0x1333c6f9fb0e9e4a5773e1ba32897c1b6c,0x10ff6ffffffff0,0x133b21dcafc6ab595bb2d02661c17c1b6c,0x100fffffff7fffffffff0fff7ffff0fff7fffff0fffff7ffffffff0ff00006fff,0x1255408a274db775a4c317e154c7ccb76c,0x10,0x125279a1e8c7644a634ae08084378cb76c,
    0x10,0x12bac84c0ae1d075f71571614f1f0e776c,0x10,0x1289b770c4afa38b53ae15e769603a776c,0x10,0x1270b88c4c46961e6d1fb36a246147f76c,0x10,0x1485600a90964f72adb16e83070f47f76c,0x10777,0x12bac84c0ca8497e2371cb44af1f0e776c,0x10ffffff0,0x128a055e7449b3b1d09363d785dc32576c,0x10ff7,0x112ad99a114bfdeb97e0a4ea65dc32576c,0x10ffffffffff0,0x14d0008964a655f435356a6479ce72576c,
    0x10,0x112ad9a288d9fadb9c4c63d989ce72576c,0x10,0x134011e035cb9734039f73c823f3e2576c,0x10ffffff,0x133141ed7321be475a7175bf79ce72576c,0x10fffffffffff0,0x14cf6fb4dde8a1774bba0ad9f68e9fe76c,0x10fff,0x149eefcb96edf6b0f1f544752cf40fe76c,0x10ffff,0x14cf6fb4d427e31cb04d9555f68e9fe76c,0x10fffffffff0ff,0x14cf6fc40d711691fc1551cc071332576c,0x10ff,0x13341617e977e2bf8105d90d7433a2576c,
    0x1ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_5 : Solves [3,3,3] ⟨[580,1096,2062,2160,3968],3951,4094,580,[3,3,4,4,5],[3]⟩ := by
  apply replay_ok (w := [0x146646f0fff04ff0ff00400666666ff0f0f0f0f00466646664f040f0400004640,0x1ffffff046664fffffff064fffffff0fff0ffff04ffff0ffff0ff040400646666,0x10ffffffff,0x149f382b496931c2530670303cf1ac0d6c,0x10fffffffffffff0,0x138dcf20543e70d854674ae3e9afe19d6c,0x10f0ff0ff00000464,0x12824dfb047b1b30902eb2a085c583496c,0x10660fffffff0fffffff0fff0fffff0ffff0fff0f,0x13e57da7235f0732cc0b15c0fe553d596c,0x10,0x13e57da4365870976c49b3359f2bfd596c,0x10,0x1497251c6753c82def55eb018f553d596c,0x10ffffff066,0x13ed83cc626f336e4bc7d71357ee45696c,
    0x10ffffffff0660fffffffff000ffffffff0,0x14766f461cf03f482e9ac444a91c53d96c,0x10ffff,0x14766f2eac0c305f1e41b279a6acc7d96c,0x10fffffffff0,0x146ab54fd22a6ae99313c6e2dc4593d96c,0x10ffff,0x141d409077402978c14eaeded9d607d96c,0x10ffffffff0,0x149f2b15c2fa5e0213e62de30fee45696c,0x10ffff,0x14cb9afc5a261de4cc881b5f0047b5696c,0x1fffff0ffffff0ff04ff0ff04ff00f0f0ff0ffffffffff0f0ff0f00fffffffff0,0x10fffffffffffffff06ffffffffff04fffff,0x149f37eefb77ec0d83994a3473394b616c,0x10fffffffffff04ff,
    0x1494c0da7b8955df0de52f19f68e98f16c,0x10fff,0x14d0005ee3b630eb5287b4f52cf408f16c,0x1050450ff,0x124e5d6bb3475928c019f6cac6d39d956c,0x105045,0x124e77be10332632790797a61ef47ce56c,0x10450,0x1199f16133bdc70fdfce15704a7624756c,0x105045745,0x14193d613355166628631788596657956c,0x10,0x13ba31e2469c1fafd2562b7552b07f956c,0x105,0x13eccd7f293b4e81bd204ee374bc47956c,0x105,
    0x141d409077408c7490ab824709ce09556c,0x10,0x14cb9afc5a16f7e36bfaa0635041ac156c,0x1045005,0x11b028fce221469b0f762bb98c0bf4756c,0x1045,0x14d0005ee3bb53b7608860037cf196756c,0x14444454554])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_6 : Solves [3,3,3] ⟨[1057,1096,2062,2160,3968],3709,4095,1057,[3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1fffffffffffff0fffffff0666f66fff0666f6fffff06666ff6ffffffff00f000,0x10ff7fffff0ff7ffffff0fff7fffffffff0f000ff66666f6ffffffff7fffffff0,0x10fffffff,0x143e1c1f37d113453c905b89d57f22576c,0x10fffffffff06666fffff7ff,0x11d135380ca950082f57be1c1c9da3376c,0x17ffffffffffff0fffff7fffffffffff0ff7ffffffffffffff0ffffffffff0fff,0x10ffffffff0fffffffffffff0ff6666f6ffffff,0x143b4fb73dc85df1bc3ece13c7817c1b6c,0x10f,0x13e9ca43f22397ac094203faaa217c1b6c,0x10fffffffff0fffff,0x140f1b1c000c1388500c5b0905260c1b6c,0x10f,0x13e672fddadf7e76d7fd48b085af9c1b6c,0x100fffffff7fffffffff0fff7ffff0fff7fffff0fffff7ffffffff0ff0000ffff,
    0x1170ec7f2eb623eb8dfd226bbce28cb76c,0x10,0x11d13530f41a976091c4ce53a1078cb76c,0x10,0x11f28ea931fd5903af5618b302270e776c,0x10,0x12225c9b7fb78c1ad0cec8d0dbe03a776c,0x10,0x11d13893106730e2785fe2b5176947f76c,0x10,0x140b781838f35bcf69ee5458a2ff47f76c,0x10777,0x121eaf9181462bf35c411feaf2270e776c,0x10fffffffffff0,0x13e672e76f9403aa8b87a8d5414e72576c,0x10,
    0x146f2776392be5d8478328a19a73e2576c,0x10fffffff,0x13e9d7e496b51b5983671d38214e72576c,0x10ffffffff066,0x125683b0c9ba4fe3ea139beaf22ee3376c,0x10ffff0fffff,0x11d13538097b8de4bf939beb176d32576c,0x10fffffffff0fff,0x14378d7704621de1a35d21da630332576c,0x10f,0x140f2edc19bd81a6e06bc043c433a2576c,0x1ff7ffffff0fffffffffffffff0fffffff0ffffffff0fffffffffffff0000ffff,0x10ffffff0fffffffffffffffffff0,0x11f287c322803d2aced15b2137ee9fe76c,0x10ffffff0fffffffffffff06fff7f,0x11c6133879172225183fc88417ecaab76c,
    0x100ffffffffffffffff0f,0x1039cac95736baf859351740cdbe8cb76c,0x10,0xf96ee77b38703e503bc227cd987e8b76c,0x10,0x1039cac93ff9ee4e5e1726ecc0370e776c,0x10,0x107506c1319d9b56faad4fb1c79eca776c,0x10,0xf8f73563dccec6c866076ece57947f76c,0x10,0x11f6295919520ba00cf3a03e4c2807f76c,0x10,0x1228c52fa497f5391b82f88fce1daab76c,0x10,0x122249796459a8dd8c6a4b9c90ea87f76c,
    0x10,0x12559022e3405bcb5c66fb0e7faecd776c,0x10,0x11d124a4ef969b4ad2b3a03e4c2807f76c,0x17fffffffffff07fffffffffffff07fffffffffffff07ffffffffffff0ff00000,0x1ffffffffffff0ff7f7fffffffffff0ff7ff7ffffffffff0ff7fffffffffffff0,0x10fffffffff0fffff7ff,0x143b41de6aeabb4af5985a1494f952576c,0x10ffffffffff0fffff7ffff,0x146bc1b6035b7365bd72a86387ee9fe76c,0x10ffffffffffff0fffff77ff,0xa01912ee13eb99d40f0d277718caab76c,0x10fffff7,0x12567cd82056e2d305afeb15c18caab76c,0x1060,0x11c97dc15e24d9162c0fc2852fe634b76c,
    0x10,0x11cfffc7552081b2a6c6f0798676a8b76c,0x106,0x12261158719dca8798c1f01e84f7f6776c,0x10,0x1226115871a68645ab5e8be19cc03a776c,0x10,0x11d499b827f563a24a44a635ffcc27f76c,0x106,0x13dec3aaa4878124dc40d90e6f52e7f76c,0x10,0x143e1589e418e2c2fb116c3d1c641ab76c,0x106,0x1463f0a972ac3162c8ecc172bff567f76c,0x10,0x146f266c024656ff20614ec71ab21ab76c,
    0x10,0x11d4a04d7de9d1e3cf4e01632cbbd0376c,0x10ffffffffffff06666666,0x12297ce6ea1702530ea9139c76c5cb376c,0x10fffffffffffff0,0x11d4930e9b3b8f05f1f103b48cc80f376c,0x10fffffffffff0,0x11d4930e93492f393e6064ca7fd012576c,0x10fffffff0,0x138c9890b169ad77fca6034588d192576c,0x10fffff,0x143ea676c6731a77d6d39287de2ad2576c,0x100f,0x1173b48539b03f8f1c5fbd99283cb4b76c,0x10,0x11c97e3e6bc66817f778636e591374b76c,
    0x10,0x12527a1ee711f2a07bdc5608e8d774b76c,0x10,0x1229142f35c6cb6718a2e07d486af6776c,0x10,0x1225fe31ddd0767d61073c8d14bff6776c,0x10,0x11ba9a8ac54315503ec9b80dc4443a776c,0x10,0x11d486753064905f423dbc8d1f9427f76c,0x10,0x138c9287fc2cfb9932918528a9bda7f76c,0x10,0x140f2edc1999395715ea42304405a7f76c,0x10,0x13e5723ea7307841cb93d388f47567f76c,
    0x10,0x143b39c5b32c5b8d99d72aaaf47567f76c,0x10,0x13e672fddb2978d656d13f6f87ecaab76c,0x10,0x11d0347fac90700586cc07e44619ad776c,0x10,0x13e9ca4ac5de794049c06303b619ad776c,0x10,0x1259d94740fa9d5281c1c07d486af6776c,0x10fffffffffff0,0x143aa400d9d42b7e036ef388f47952576c,0x10ff,0x146b10d6dc693679f7806c23253952576c,0x10ff,0x13e9ceb881c61df5ce800388f47952576c,
    0x100,0x1173b48572e7e60cfa267b6ba743f4b76c,0x10,0x12225df4d85eb3ef3569ad022554f4b76c,0x10,0x117ba6bef8d86cdc12491928f206a8b76c,0x10,0x127b3c927e0f332856dfc1dfc81b74b76c,0x10,0x122927ef25b72082eba140e54bbdf6776c,0x10,0x12225df4f35e338723369cfd3403f6776c,0x10,0x118e3e6f954c4ee9cc88348a4bcc3a776c,0x10,0x12225df4d40395b53c6e8cfd3ed827f76c,
    0x10,0x1390ea8d858b56d434802d7c5826e7f76c,0x10,0x140f1b1c2a1799ffe02131436452e7f76c,0x10,0x143e02f571378f4d073c6cb43e9daab76c,0x10,0x1497456b6fe26d68269690844c8567f76c,0x10,0x13b63fc947f151a26d5d91bd588567f76c,0x10,0x12292e8c67769f51d0552d25bd49ad776c,0x10,0x14378e0b73a967e4b9f3b4112d49ad776c,0x10,0x1259d96a5d4f5349247300e54bbdf6776c,
    0x10,0x11f62ccd7ee5be7aab3ac4fd3ed827f76c,0x10,0x143b46712ce513e587d86d7c5826e7f76c,0x15])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_0 : Solves [3,3] ⟨[19,1060,1096,2062,2160,3968],3711,4095,19,[3,3,3,4,4,5],[3,1]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_1 : Solves [3,3] ⟨[67,1060,1096,2062,2160,3968],3711,4095,67,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_2 : Solves [3,3] ⟨[69,1060,1096,2062,2160,3968],3711,4095,69,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100f000,0x1014356310eda509ed204392289f72696c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_3 : Solves [3,3] ⟨[529,1060,1096,2062,2160,3968],3967,4095,529,[3,3,3,4,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10f0f044,0xf92835a6e1698d98a9f37b595d207b16c,0x16664446467ff7ffffffffff047ff4fffffffff0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_4 : Solves [3,3] ⟨[530,1060,1096,2062,2160,3968],3967,4094,530,[3,3,3,4,4,5],[3,1]⟩ := by
  apply replay_ok (w := [0x10ff0fff02422,0x1259d00e7672d94b5c16ed470540437d6c,0x122666244227ff4fffffffffff0222])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_5 : Solves [3,3] ⟨[577,1060,1096,2062,2160,3968],3967,4095,577,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x1ffffffff07f7fffffffffff07f7ffffffffffff07f7fffffffffff0ff0ff0000,0x1ffff0ff7f7ffffffffffff0ff7f7ffffffffffff0ff7f7ffffffffffff07f7ff,0x10fff7f7ffffffffffff0fff7f7fffffff,0x13e67ab0c3e09381098f6e124cf94b616c,0x100f,0x11a8298cfc11d29945d4873b3cfbedc16c,0x10,0x11a8298b08ac7b2062d97faed2f3edc16c,0x10,0x11d3fbf35e80839154769ad665d4a1c16c,0x10,0x11a8020a46dc49b557474b77373b6dc16c,0x10,0x12559788e072ae51ab33927af12def816c,0x10,0x120072ef5cd7dbcc9766bfda0a73ef816c,
    0x10,0x120063b2139b43a4e591348638ac33816c,0x10,0x12006a2b3218e87effa31692c54821016c,0x10,0x146bba4ccde2cacaface855a1ed6e1016c,0x10,0x141a43621d1a17ba4f8c98f437d2e1016c,0x10,0x13eddb3613068faad2737b278f9da3c16c,0x10,0x1259e9854e98cd3a668ebf222d91e1016c,0x10,0x13b9fd9d4c8358902aa90c7a3c8561016c,0x1077,0x1259e9854b219c9f005bfa60512def816c,
    0x10,0x11a82a16aa669d6a2d861061fa73ef816c,0x10,0x11a82a16aa669d6a2d861062054821016c,0x10,0x146bc09ce2e298d42e55260f9ed6e1016c,0x10,0x13e672af6d7dc888397b346e37d2e1016c,0x10ffffffffffff066,0x140b779051a40d032747c60f9edacb616c,0x10f,0x146bbbe26a3351f128b21886f41acb616c,0x10ffffffffffff0,0x13edd7a830ee6050f53b646e37d6cb616c,0x10f,0x141a4b537a7b1c478adc5c9d2616cb616c,
    0x10ffffffffffff0,0x13e932d5fd578c85bd88654eff9f98f16c,0x10f,0x13edd3ca3bb3ab06f52708bf29a508f16c,0x10ffffffffffff0,0x13b9f29226a5a2840910ae6fbc894b616c,0x10f,0x14644ddfd727d44f41c7f803b5394b616c,0x10,0x13e667389c6645d2c468be124cf94b616c,0x100f,0x12225df93be29d7f8909bf3b3cfbedc16c,0x10,0x11a822b03403c0a2e40a0daed2f3edc16c,0x10,0x11d4928c64097b29ac35795665d4a1c16c,
    0x10,0x11a82331f0209ffbf30ec377373b6dc16c,0x10,0x12225df74986e7c76bbefa60512def816c,0x10,0x128659a678d01bef2bbb6061fa73ef816c,0x10,0x11a81950078e2b8290d2bbf478ac33816c,0x10,0x11a82a5e61f4edd57404b062054821016c,0x10,0x140b5a7ab5912ad1d2e6e60f9ed6e1016c,0x10,0x13e6650fa7256b1fe500746e37d2e1016c,0x10,0x13edd3d09cf99e80f6e5c14eff9da3c16c,
    0x10,0x128659a69b31b26592a7d98f3d91e1016c,0x10,0x13ba031207b3a9a61a1dde6fbc8561016c,0x10,0x146ba18d7de4075b3a5644b24a7883c16c,0x10,0x140b73b1ca5374f635016cc13a89a6816c,0x10,0x146bb5ac78a883311b61160f9ed6e1016c,0x10,0x13edcea50be1c0b71ec8646e37d2e1016c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_6 : Solves [3,3] ⟨[578,1060,1096,2062,2160,3968],3967,4094,578,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x10fff0ff0ff0000,0x11d498a04da9a406a6ba375b8c9fb7496c,0x107f7fffffffffff07f7ffffffffffff07f7ffffffffffff07f7ffffffffffff0,0x1fffffff0ff7f7fffffffffffff0ff7f7fff0fffffffff0ff7f77ff7fffffffff,0x100f0fff7f7fff0fffffffff0fff7f7fffff,0x140b72e2de9a2ad7c46b68b3d8b6f5596c,0x10,0x13b627e32c0463fd38c138057b52f5596c,0x10,0x140f2f1a71a5d33c3dee2d85ada0a9596c,0x10,0x140b51fa430e28d7b88d422319d225596c,0x10,0x140b7b1c8980bc798b1a53845188e5596c,0x10,0x146459308ec6fbb0f2f5213bb57167196c,
    0x10,0x13ba035ffaef897b48347725689aa7196c,0x10,0x1467e5e14f925a7f9e1d88708a3f1b196c,0x10,0x140b4d075998f86e9049c60341d745d96c,0x10000,0x140f1b59942b8d6214bea09d483445d96c,0x10770,0x140b7513aac98ee70be9f57e457167196c,0x10,0x140b7513aac98ee888eed29c789aa7196c,0x10,0x140b7b1c957be9199eb6129c91d745d96c,0x10ffffffffffffff000,0x146b94feb79e8598bd7d5a9f6a7a25696c,
    0x10ffff7,0x146b94b8a2209f70d26588b24a7a25696c,0x10ffffffffffff06,0x140b6c9bdfe8ffbb6815129c78a27bd96c,0x10f,0x146bbb68d3f12a451a5b4269b9967bd96c,0x10ffffffffffff0,0x13dee25f7e3262ed5f72b5227a46efd96c,0x10f,0x13df034b250dbbeb1b6c5666e2f6efd96c,0x10fffffffffff0,0x140b6a46fe48ea5a9a65129c91dd25696c,0x10f,0x13e66c57ee4353c3d98b4269d2d125696c,0x100f0f0fff0fffffffff0,0x140f2e43f8c91344adf1876a92c8f5596c,
    0x10,0x140f07dcbdaafbdcc7ef21626b3df5596c,0x10,0x1467e7936de19f8175d8502319d225596c,0x10,0x140f1b9cebc2c0eaf6142b8b9be459596c,0x10,0x140f27aec49f31d1b11943ad7244e5596c,0x10,0x1467fb535e47c415cf2d3d0e262d67196c,0x10,0x13e65fbebfafd01bc40ac62c5956a7196c,0x10,0x13e66911c3fe39a105a37e08c34b1b196c,0x10,0x13e65fc55ef7f034ca28962c729345d96c,
    0x1000,0x146baf56c3b815733c775539bd3545d96c,0x1000,0x146b94ff90b0e75fc79ced83ab9545d96c,0x100,0x13e65c90afd35e20afbab22c5956a7196c,0x10ffffffffffff0,0x146bb1f6ca6743096bc8e856983a25696c,0x10f,0x146bb43a11b99ce9faee548dc33a25696c,0x10f,0x146bb290a49fd10125378d39bd3b25696c,0x100,0x13b647f83c4ea92f0051eab3d8b6f5596c,0x10,0x13b64fa66ecaa641685008057b52f5596c,
    0x10,0x140f27aebdb8f81e59e1fd85ada0a9596c,0x10,0x13b64fa673fdbd5d7bd8502319d225596c,0x10,0x13ba028a971fada4e40005845188e5596c,0x10,0x1490caf1aa21a706515c9d7e457167196c,0x10,0x13ba03a37906efd72e617a9c789aa7196c,0x10,0x13b64539a1f88ad3e3d0ed227a3f1b196c,0x10,0x13ba03aa2d67756703ad6a9c91d745d96c,0x10000,0x149832eff609f8e53f748c56983445d96c,
    0x100,0x146bbb6880d94440cdca48b24a7445d96c,0x100,0x13b9f3577c4135c36a65a29c789aa7196c,0x10,0x13b9f3577c4135c36a65a29c91d745d96c,0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_7 : Solves [3,3] ⟨[580,1060,1096,2062,2160,3968],3967,4094,580,[3,3,3,4,4,5],[]⟩ := by
  apply replay_ok (w := [0x100000,0x1222652709c94d2f12a046052c920d956c,0x10,0x11c9575b6fc0681679de10459538a4556c,0x100,0x11a09b7d28a554dd3fdc70aceaa61d956c,0x10,0x11a8318c37f528a4a70f1ff382d89d956c,0x100,0x11c98570958bace27ff202bcb23acd956c,0x10,0x11a09b7d1f18e8e6b23f94bcccdf64556c,0x10,0x1259c1c806d9cb2e8934dc5964c72b156c,0x100,0x11d0207683f8cea2d472ad39093bb9e56c,
    0x10,0x122254ec3e86dbd2f47b25b644a0a8e56c,0x10,0x127b3760e1c6dfea62d67adb7214bce56c,0x10077777777777,0x11d047f6638f0559860b01a02146b9e56c,0x10,0x11a82a187eb38e6280029f6a469484e56c,0x10,0x1255978805e62fe876abf4b4bcea8de56c,0x10,0x11a8240f9f67fa9c9847b46975b07ce56c,0x10,0x1252818b797f46d24c5b7838be768de56c,0x10,0x12225d72f4ad5b29e0f03ded064a02256c,
    0x1007777777777,0x122265270184c8791c2eb8fa2ebd2ce56c,0x10,0x11d4735233bf2b780dc8b14e02b5a4e56c,0x10,0x11c9857094a86a865bfeea6799f3ece56c,0x10,0x11c9857094a86a1082342335a793ece56c,0x10,0x124ecdcee82d48ed721085c9fb0a02256c,0x10,0x1222651c46d13c8179e485c81f4d72256c,0x100777777777,0x11d02154ee73df7100ec53b4bf04f0756c,0x10,0x11a8318c36b92b5c82b2c35b731534756c,
    0x10,0x12261923fb604cb3a897cb38c090f0756c,0x10,0x11d047f66fb6ef7d7e0e585b713602356c,0x10,0x12292695ed040e405f23f4d9957972356c,0x10,0x11c98565e1289b0c54fc2b2b907ce6356c,0x10077777777,0x13e649dc731161ee5a628cb90a22be056c,0x10,0x140b680f144e6e54782ba5f6446dc2056c,0x10,0x13dee4a0cb72d126804727b4b09a8e056c,0x10,0x13b9dcbf7388b70e0f551e42800a02056c,
    0x10,0x140f2e5188ea23072437e1b8b2268e056c,0x10,0x140b7b1d82ba254b05b29ad109428fc56c,0x10,0x13e67371cf0fe38cf096e6d9870f0fc56c,0x10,0x13dee3f8116c38db315582eb821283c56c,0x10,0x13e6715c5a507c424cc472b5d04bae856c,0x107777777,0x13e6733c2ad17e98a925ca1b770f0fc56c,0x10,0x13dee4876fcb2d3d044974c8e21283c56c,0x100,0x13df094cff1da14efb735da0222dbe056c,
    0x10,0x13c16b926aa50cb5b79fc215353346056c,0x10,0x13df0b79e407e584ef626fb459d48e056c,0x10,0x140b827bbbc560bbdb9cc765438ca6056c,0x10,0x13b64e9a22a4d0d04cf52bc6eaec8e056c,0x10,0x13e67373c269eda8dd2ee6d9870f0fc56c,0x10,0x13c16b5ad32fdf22ee746c1b43d50fc56c,0x10,0x146bc8a9cf4893a540f790f2383c27c56c,0x10,0x13c16a90f9c0d9a5868fbe53fd11ae856c,
    0x107777770,0x13e6733c2ad17e972c20ece6f70f0fc56c,0x10,0x13c172cb94252b8301ee61acd83c27c56c,0x100,0x13ba02461ecf2d71d4f2cbb9ccec57956c,0x10,0x13b9daca26053a9d169f0ec7a8e157956c,0x10,0x146b9a331881bde579f28038f37587956c,0x10,0x13b9f02f69d56dec61ebfc27b9d42f956c,0x10,0x140f276a4c7ced1636c1d04beda187956c,0x10,0x146bbb1da7e5a76714c6e499e660c9556c,
    0x10,0x146bc1b6de818016eb5619d3b98a09556c,0x10,0x13df12a0851b3d3f10845acd194af1556c,0x10,0x13c163aab897d2e4a4ef2cceeffdac156c,0x107777700,0x146bbb1da7f642937c0089c6e660c9556c,0x10,0x141a4361199e1501c9b162e5198a09556c,0x100,0x11d04f6a1d34c2ba1cffcea20c54b0756c,0x10,0x1228ff73aaa33c86ad480c7af449b0756c,0x10,0x11a82a3ba4c9484de6d2d338cd28e4756c,
    0x10,0x12261923fb6050fee0718fa0184ef0756c,0x10,0x125597881073ab150b78a10270e272356c,0x10,0x12006bce9356c91e0f32992ac13772356c,0x10,0x11d04f54a8ce32a27d52941fbc8fb6356c,0x10,0x120068d5d1297fe629ada8f58c0ba3b56c,0x10,0x146bbfc9138ec61c6c126aab337663b56c,0x10,0x13edd8314a3c3e542f94265bc21263b56c,0x10,0x13e6702e0541253e6a7a6a026eb296756c,
    0x107777,0x146b996e214e021414088c78337663b56c,0x10,0x13ede2a9c0d597bc809b3d7d821263b56c,0x10,0x141a436125c137e0ba784c5a6eb296756c,0x100,0x13df12b5fa0db03701788e99f063de056c,0x10,0x13e670cfe10b3d3881d12ffe33ce6e056c,0x10,0x140b789bc3cd3c4b167d949e0af5a2056c,0x10,0x140b68d609bf7ddb56a2c689092002056c,0x10,0x13df08d602f37858e791526f67048e056c,
    0x10,0x13df042038464da2e0e9f40bedc50fc56c,0x10,0x140f27ad44aacef670dcb35f21ed0fc56c,0x10,0x13e67371cf17df137905e88992b983c56c,0x10,0x13deddff743a9178761090d7bb29ae856c,0x10000,0x13df12b6042aa7e2a6918990f172ee856c,0x10777,0x13df01eec610477493b43b9341ed0fc56c,0x10,0x13df12a085add1160522f26862b983c56c,0x10,0x13df08d60c4469cb8defe7935b29ae856c,
    0x10000,0x141596e2a4634ada0e8e0a328b46f9256c,0x10,0x14158322b4ad8617664b00dbfd62f9256c,0x10,0x140b67ebf77b574ea22b3822788f6d256c,0x10,0x14158322b5417ab2b4e4840e2be229256c,0x10,0x140b82413793ea2ca58ff2690cb229256c,0x10,0x1415b137e4695eef34c939b96e716ae56c,0x10,0x1415b137e46f059dab3b168e919aaae56c,0x10,0x146e61fcb6df760c7674dcacf93f1ee56c,
    0x10,0x1419308a54062e5de5b59e6c6ad749a56c,0x10000,0x146e75822d8908193a3571cf794349a56c,0x10770,0x1490d1d2da5139f8ae785d12de716ae56c,0x10,0x140b82413794da8f6c265631119aaae56c,0x10,0x140b8241436df3fc3bb076312ad749a56c,0x10000,0x1225e4797868e4156602d34ccd70b0756c,0x10,0x11d46cbcebed80c81be4e350fa54b0756c,0x10,0x11a7fc26759a799e61aae4879101e4756c,
    0x10,0x11c950c61b526a63487577fd9f7ef0756c,0x10,0x12862c29c33e437aada5385d2030f4756c,0x10,0x1252537650ad880f26d980742a4272356c,0x10,0x1259bb7032d1b1099720175d6e9772356c,0x10,0x12862c29c72e2053d9a060e4870fb6356c,0x10,0x1259e68ca506d7196d3289e4396ba3b56c,0x10,0x146bbfd51928d35f1c7ecaa9741663b56c,0x10,0x13e676e67177f4c6eae9e477261263b56c,
    0x10,0x13edd191569a77d84e8f39ccd9a296756c,0x10,0x12862c29c51e1cbc0f38a63f82d163b56c,0x10,0x14642c057c4366e00c2a1b8e3534e3b56c,0x10,0x146e5d2dee6866b67f04ddce5a8929356c,0x107,0x146b92d8cfacf077ef38fc86f41663b56c,0x10,0x141a1c3238d33d579ee23c9d261263b56c,0x10,0x146b93a1b9c4a426ff394cbf29a296756c,0x10,0x13deddf60e6960c81b78fc03b534e3b56c,
    0x10,0x140b4d96c2a03cb520d18cc13a8929356c,0x100,0x140b793db48ab0861a4e81d8c6680b956c,0x10,0x146b996e1e7b68757be384fc85e40b956c,0x10,0x13b9fd7b3971cec5d5b0cf31fb1f3f956c,0x10,0x140b547c0a1f4ceddd10b0a61215fb956c,0x10,0x13ba0ad4a9a6fdd817d398791c902f956c,0x10,0x14680db5195fd379295ef63e16653d556c,0x10,0x146bc3037a79ea141246ac27c98e7d556c,
    0x10,0x13b9f66bbc36378a485eabca32eef1556c,0x10,0x13e6715c525e16e9b542bb0412cb1c156c,0x10000,0x14983a1cba0168cd92bbcbf703341c156c,0x1000,0x149805723cac9be3771d619bb3b41c156c,0x10,0x146bc2cdd81d25d828ed8269b98e7d556c,0x10,0x13df12a08722cbed762e6666e2eef1556c,0x10,0x13e67aafe0bb6d85c50b6669d2cb1c156c,0x1000,0x146bc0edfd1fe084393e788dc3341c156c,
    0x1000,0x1259c139b98d381edbedc4b9093bb9e56c,0x10,0x11a815ea85bf6295c289bbf644a0a8e56c,0x10,0x11a81726a077ac568b888c1b7214bce56c,0x10,0x11a82a5a083b278d2f99d1207fd642256c,0x10,0x1259e218c64f3f45d31f70e8ded524e56c,0x10,0x1259e8b4c8fb0202717b30e8e137f7656c,0x10,0x146453e8b5b801c3207e7a5329467a256c,0x10,0x146bc1f75018252062132ce6f712fa256c,
    0x10,0x13e66c51384c2f6192bea5c6e666a8e56c,0x10,0x1259e9333f07806af9bfdda290e467656c,0x10,0x140f27aea46cb7ebf0d3955dbdc8fa256c,0x10,0x1490ca70eb3557c421e67912de793fa56c,0x10,0x1259bb1e0fdbc1cebb7b7e0a1a4467656c,0x10,0x140f27b57827db4d8d56654b866b1ce56c,0x100,0x124eba1008fb6ab0dcbe027a2ebd2ce56c,0x10,0x1259c12e195b1074127afb0e02b5a4e56c,
    0x10,0x124ec62176c6fefd7f844ce799f3ece56c,0x10,0x122256464055db70bdbaf5b5a793ece56c,0x10,0x124ea5141df8964e50ca68cacb0a02256c,0x10,0x124ea542ee72c838890a0cc8ef4d72256c,0x10,0x124ebf9db5d29f7d6e03fcc8f07edb656c,0x10,0x140b52a4116f523f87f0a0c8e2166e256c,0x10,0x13b9fc52e3ef759eb880a1acd84012256c,0x10,0x13c15d3631041215104c20aa7950d0e56c,
    0x10,0x1259e21f82a22eafb9d5fb72ac91ab656c,0x10,0x140b73b1bd2e5b5a504a1e6862bd6e256c,0x10,0x146433158df232b28560464cc946f3a56c,0x10,0x1259ba9e931b577bf3b008785711ab656c,0x10,0x14645368e5086cced1726666e2f4d0e56c,0x100,0x11c956be91a1352ce0482eb4bf04f0756c,0x10,0x11a8169a2f24d47c00c88c1b731534756c,0x10,0x11d49307dfc5e09c621916b8c090f0756c,
    0x10,0x11d48927e8ce3b66d0cf70e8e13602356c,0x10,0x11d4829e4d0859d158644e1b857972356c,0x10,0x11c9700637dd232450460cc8f07ce6356c,0x10,0x13e672e66a6a4ea09e480a1b904da3b56c,0x10,0x13c15e43c7b9510b5936b1657d13a3b56c,0x10,0x13e65bc4885e6a77b62382e5400196756c,0x10,0x11d48675455ac1e784ec0eb7aa2ce3b56c,0x10,0x140b6e296a8f6a608a9d97935b2ba3b56c,
    0x10,0x140b70f39c617c0c11db56312add29356c,0x10,0x11d48bd569dbf805fe16687921ed96756c,0x10,0x13e66c57ee4353c3d98b4269d2cf06756c,0x100,0x13e6737e7f791d85a7ddc4b90a22be056c,0x10,0x13b9edb1a915bf9340f9bbf6446dc2056c,0x10,0x13df0b84bb191c62f2482eb4b09a8e056c,0x10,0x1467fb52f218134e0a914242800a02056c,0x10,0x140f1b9d078609f6226916b8b2268e056c,
    0x10,0x140b63c8d0ee3c5935d32a5329428fc56c,0x10,0x13e65be7a8028867d4644e1b770f0fc56c,0x10,0x13df03d61dce367a51b60cc8e21283c56c,0x10,0x13e65fc5741013dfbd000e1b904bae856c,0x1000,0x146baf54cfcd3694a70e207833746e856c,0x1000,0x146b95008a85b766ce1e1c86f4146e856c,0x100,0x13defae35c71e285123490c8e21283c56c,0x100,0x13def7c4c806db9b4a893ab9ccec57956c,
    0x10,0x13b9dc2383e20b2a9a9a6ec7a8e157956c,0x10,0x13dee4049d60a79fdcd1ff38f37587956c,0x10,0x13b9efe38a1f03127cc88c27b9d42f956c,0x10,0x13e66bd07d897400aebaa14beda187956c,0x10,0x13e65fbebfafd08f2e52d9c6e660c9556c,0x10,0x13e65fbeaa9140e72ad47ee5198a09556c,0x10,0x13df0b845056046de8360caa794af1556c,0x10,0x13e65fc55f16c3a7281efee53ffdac156c,
    0x1000,0x13e65fc55f16d2b8f95ea85a6eaeac156c,0x1000,0x13e645703487aa6c700f0cbf299eac156c,0x100,0x13e65c90b1454275a9f465c6e660c9556c,0x100,0x11c97690393ed66bacd1c5a20c54b0756c,0x10,0x1259d606d7bd05e7e8ddc4baf449b0756c,0x10,0x11a82192eddfcd79c6f9bbf8cd28e4756c,0x10,0x11d4999d2fa83f6d5ff1a960184ef0756c,0x10,0x124ec36367c7402f29f7b5a290e272356c,
    0x10,0x1259d8b97368c59f08504f7e013772356c,0x10,0x11d4991c734cf0518dd91b72ac8fb6356c,0x10,0x11d49307bf872ccf0227ff7e0c0ba3b56c,0x10,0x146ba18d5491a986de477c78337663b56c,0x10,0x13edce41f09877af3522557d821263b56c,0x10,0x146bab562b42eb3dc7632c5a6eb296756c,0x10,0x13df0aec8c079d85907d1ed6b174e3b56c,0x10,0x1490b9fba6acdc45ea0d3fa8394929356c,
    0x10,0x11a82a5fc3cca7234c26e17645b196756c,0x10,0x146ba21cdc3e66ee320e548dc33806756c,0x10,0x146bb2a80451fb1ba32adc78337663b56c,0x10,0x13edcb1fdf8976189938ec5a6eb296756c,0x100,0x13df03d6836a082ab8d1c599f063de056c,0x10,0x146baf504cb938083009a7fe33ce6e056c,0x10,0x13b9fbf529c3ce1f35389a9e0af5a2056c,0x10,0x13ba03a379c55dcdffc88c89092002056c,
    0x10,0x14947dd5a0d4c959c9dae86f67048e056c,0x10,0x140f17c5ef1dab24a71fd95dbdc50fc56c,0x10,0x140f17c5bcaca7ff97a9df9341ed0fc56c,0x10,0x13e66bd067b2e1c4a6dc966862b983c56c,0x10,0x140f2e49a44a3928df27af935b29ae856c,0x10000,0x1467fb59191f5533890f06d6b172ee856c,0x100,0x13e66bd71c377e0252cac003b532ee856c,0x100,0x146bac22b3ab707ee2209e6862b983c56c,
    0x10,0x140f18614bda7b35155a67935b29ae856c,0x1000,0x13df0b84b5f1d61e4f51c6bdde4866b56c,0x10,0x13e6737e7f791d85a7ddc283506466b56c,0x10,0x13ba03a35e077a2de79ae8a9388f9ab56c,0x10,0x13df0b84bb191c62f2482e2cdc9656b56c,0x10,0x140f2f5cf72c643ccf6c4b4b22a656b56c,0x10,0x14947eee9955bf48385a75f4f46598756c,0x10,0x13e6737eaf562ad7455f5313278ed8756c,
    0x10,0x13df0b845056046de818bccaa1af4c756c,0x10,0x13e6738563b6b0671aab431340cb77356c,0x10000,0x14947ef43f11db5a61bb089881b377356c,0x100,0x13e673854ebf4bf5e9527289783377356c,0x100,0x13e66332b2b258d8d3b2a1f4f46598756c,0x10,0x13edcb2c91145f2b70b77f1340cb77356c,0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_8 : Solves [3,3] ⟨[1041,1060,1096,2062,2160,3968],3711,4095,1041,[3,3,3,4,4,5],[3]⟩ := by
  apply replay_ok (w := [0x10f0f044,0x10242ae2bdd259b721ba37b595d207b16c,0x1ff7fffffffffff04ff7ff4fffffffffff07ff7ffffffffff047ff4fffffffff0,0x10ffffffffff0444ff7,0x123146989ce03c25a4989be5801a98f16c,0x10ff77,0x12265098f2fca11f2730e194346e98f16c,0x10f,0x12316c8fbed40e364dec5be5801a98f16c,0x10fffffffffff0,0x13c0e659922ea02b1615129c91dd78f16c,0x10,0x120192b1789c9b48550aeb4a62d178f16c,0x10fff7,0x140ed699d819526dd5bab22c729978f16c,0x10f,
    0x141da69a47b53e5b0f65a29c91dd78f16c,0x100,0x119557699da6537dfa482eb4bf056dc16c,0x10,0x11fa8f15e8cdb57e07c88c1b7315b1c16c,0x10,0x1209085bb470477d5ae916b8c0916dc16c,0x10,0x1201724ca7baf59ee41f70e8e1367f816c,0x10,0x1207ee602cf66adc72a44e1b8579ef816c,0x10,0x11b01c93096037b381360cc8f07d63816c,0x10,0x141e401884044de6a4a80a1b904e21016c,0x10,
    0x143eb282fcbc1b106746b1657d1421016c,0x10,0x14120e89d6769d77a7a382e5400213c16c,0x10,0x1208230a8b15ddecdbec0eb7aa2d61016c,0x10,0x13b8779748b11454f23d97935b2c21016c,0x10,0x13c1d471969e8ace2eeb56312adda6816c,0x10,0x122e02003d7401b2a246687921ee13c16c,0x10,0x141e401f57bf714860eb4269d2cf83c16c,0x10,0x1200aac4cf6aa36f31076ce8e1367f816c,0x10,
    0x11a41d514ba54480db3490c8f07d63816c,0x10,0x140ed6a68b15ed1d1b0c4a1b904e21016c,0x10,0x143b46750fd75cab0cf942e5400213c16c,0x10,0x122650a5a48798e2660c4ab7aa2d61016c,0x10,0x13e5cbae2750bf17cf5a67935b2c21016c,0x10,0x144a16757e266171f5b77f1340d3c9416c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7_9 : Solves [3,3] ⟨[1042,1060,1096,2062,2160,3968],3711,4094,1042,[3,3,3,4,4,5],[4,3,1]⟩ := by
  apply replay_ok (w := [0x10052422,0x120735f89fdcdf8a1caf032165a704556c,0x10,0x11f6bacb281078d435f747896cabe5956c,0x10,0x120715bd9dccc12425bceac6132b2b156c,0x10550244225222,0x11ee861a6678686653e166378949f0756c,0x10,0x11f61b98209d8f2c89be0f521da8f4756c,0x105,0x1204d7501379a6cc6f7c5817eae272356c,0x10,0x11f9d2ee59e03b10df063f4ff81976356c,0x10555,0x1204f203182b585d1bbdf414915123b56c,
    0x10,0x144ab70493cec3d3e0ee1d6a1378e3b56c,0x10,0x1446857205c17cabf6ff73730b4d29356c,0x105575,0x1442a4c59801218460a65d6a1378e3b56c,0x10,0x14425c5b294956deee6073730b4d29356c,0x1005,0x143a143943e9c98a0fd18f6ed541a9256c,0x10,0x142f3382585fb8705663d755b86e1d256c,0x10,0x14452881d119276ccdd47b5b7d3fe9256c,0x10,0x1447517ff43ca841568e51abe1725d256c,
    0x10,0x14452768d9a511323dee65b745a7e9256c,0x10,0x1443206e6998e256a4206ba0e246aae56c,0x10,0x1444fb85acf9d268a031fa7f4a906ae56c,0x10,0x144aaa6ba35600225ba34c32af62dee56c,0x10,0x1448e431b2ef672c72810a7f63cd09a56c,0x1000,0x144ec12eb70c475a862f79a58a5749a56c,0x1000,0x142d6d4954a62b46dd1db82bd3b749a56c,0x100,0x144258e691489026f10867a0e246aae56c,
    0x10,0x144258da3f1a98fcb1135032af62dee56c,0x10,0x1446aaa77b8bc29108c14a7f63cd09a56c,0x100,0x1446aaa398be776ef7b3b5a58a5749a56c,0x100])
  decide +kernel

private def children_check_2_23_7 : List Node :=
  [⟨[19,1060,1096,2062,2160,3968],3711,4095,19,[3,3,3,4,4,5],[3,1]⟩,
    ⟨[67,1060,1096,2062,2160,3968],3711,4095,67,[3,3,3,4,4,5],[]⟩,
    ⟨[69,1060,1096,2062,2160,3968],3711,4095,69,[3,3,3,4,4,5],[]⟩,
    ⟨[529,1060,1096,2062,2160,3968],3967,4095,529,[3,3,3,4,4,5],[3]⟩,
    ⟨[530,1060,1096,2062,2160,3968],3967,4094,530,[3,3,3,4,4,5],[3,1]⟩,
    ⟨[577,1060,1096,2062,2160,3968],3967,4095,577,[3,3,3,4,4,5],[]⟩,
    ⟨[578,1060,1096,2062,2160,3968],3967,4094,578,[3,3,3,4,4,5],[]⟩,
    ⟨[580,1060,1096,2062,2160,3968],3967,4094,580,[3,3,3,4,4,5],[]⟩,
    ⟨[1041,1060,1096,2062,2160,3968],3711,4095,1041,[3,3,3,4,4,5],[3]⟩,
    ⟨[1042,1060,1096,2062,2160,3968],3711,4094,1042,[3,3,3,4,4,5],[4,3,1]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_23_7 : children ⟨[1060,1096,2062,2160,3968],3711,4094,1060,[3,3,4,4,5],[3,1]⟩ 3 true = children_check_2_23_7 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23_7 : Solves [3,3,3] ⟨[1060,1096,2062,2160,3968],3711,4094,1060,[3,3,4,4,5],[3,1]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1060,1096,2062,2160,3968],3711,4094,1060,[3,3,4,4,5],[3,1]⟩ 3 true, Solves [3,3] q
  rw [eq_children_check_2_23_7]
  intro q hq
  simp only [children_check_2_23_7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_23_7_0
  · exact check_2_23_7_1
  · exact check_2_23_7_2
  · exact check_2_23_7_3
  · exact check_2_23_7_4
  · exact check_2_23_7_5
  · exact check_2_23_7_6
  · exact check_2_23_7_7
  · exact check_2_23_7_8
  · exact check_2_23_7_9

private def children_check_2_23 : List Node :=
  [⟨[37,1096,2062,2160,3968],3711,4095,37,[3,3,4,4,5],[1]⟩,
    ⟨[69,1096,2062,2160,3968],3695,4095,69,[3,3,4,4,5],[]⟩,
    ⟨[545,1096,2062,2160,3968],3965,4095,545,[3,3,4,4,5],[]⟩,
    ⟨[548,1096,2062,2160,3968],3967,4094,548,[3,3,4,4,5],[3,1]⟩,
    ⟨[577,1096,2062,2160,3968],3949,4095,577,[3,3,4,4,5],[]⟩,
    ⟨[580,1096,2062,2160,3968],3951,4094,580,[3,3,4,4,5],[3]⟩,
    ⟨[1057,1096,2062,2160,3968],3709,4095,1057,[3,3,4,4,5],[]⟩,
    ⟨[1060,1096,2062,2160,3968],3711,4094,1060,[3,3,4,4,5],[3,1]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_2_23 : children ⟨[1096,2062,2160,3968],3693,4094,1096,[3,4,4,5],[1]⟩ 3 true = children_check_2_23 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_2_23 : Solves [3,3,3,3] ⟨[1096,2062,2160,3968],3693,4094,1096,[3,4,4,5],[1]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1096,2062,2160,3968],3693,4094,1096,[3,4,4,5],[1]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_2_23]
  intro q hq
  simp only [children_check_2_23, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_23_0
  · exact check_2_23_1
  · exact check_2_23_2
  · exact check_2_23_3
  · exact check_2_23_4
  · exact check_2_23_5
  · exact check_2_23_6
  · exact check_2_23_7

private def roots_2 : List Node :=
  [⟨[2084,71,120,3968],3190,4095,2084,[3,4,4,5],[1]⟩,
    ⟨[1096,15,2160,3968],3692,4095,1096,[3,4,4,5],[]⟩,
    ⟨[41,78,2160,3968],3197,4095,41,[3,4,4,5],[]⟩,
    ⟨[1033,78,2160,3968],3693,4095,1033,[3,4,4,5],[]⟩,
    ⟨[1057,78,2160,3968],3705,4095,1057,[3,4,4,5],[]⟩,
    ⟨[1064,78,2160,3968],3709,4094,1064,[3,4,4,5],[]⟩,
    ⟨[1089,78,2160,3968],3689,4095,1089,[3,4,4,5],[]⟩,
    ⟨[2057,78,2160,3968],3181,4095,2057,[3,4,4,5],[]⟩,
    ⟨[73,1038,2160,3968],3693,4095,73,[3,4,4,5],[1]⟩,
    ⟨[577,1038,2160,3968],3945,4095,577,[3,4,4,5],[]⟩,
    ⟨[584,1038,2160,3968],3949,4094,584,[3,4,4,5],[1]⟩,
    ⟨[2057,1038,2160,3968],3661,4095,2057,[3,4,4,5],[]⟩,
    ⟨[35,1100,2160,3968],3706,4095,35,[3,4,4,5],[]⟩,
    ⟨[42,1100,2160,3968],3711,4094,42,[3,4,4,5],[1]⟩,
    ⟨[67,1100,2160,3968],3690,4095,67,[3,4,4,5],[1]⟩,
    ⟨[515,1100,2160,3968],3946,4095,515,[3,4,4,5],[1]⟩,
    ⟨[546,1100,2160,3968],3963,4094,546,[3,4,4,5],[]⟩,
    ⟨[552,1100,2160,3968],3966,4092,552,[3,4,4,5],[1]⟩,
    ⟨[578,1100,2160,3968],3947,4094,578,[3,4,4,5],[1]⟩,
    ⟨[2051,1100,2160,3968],3690,4095,2051,[3,4,4,5],[]⟩,
    ⟨[2058,1100,2160,3968],3695,4094,2058,[3,4,4,5],[]⟩,
    ⟨[73,2062,2160,3968],3181,4095,73,[3,4,4,5],[1]⟩,
    ⟨[1089,2062,2160,3968],3689,4095,1089,[3,4,4,5],[]⟩,
    ⟨[1096,2062,2160,3968],3693,4094,1096,[3,4,4,5],[1]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem roots_eq_2 : advance (some 3) [5,4,4,3] start = roots_2 := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked_2 : ∀ q ∈ advance (some 3) [5,4,4,3] start, Solves [3,3,3,3] q := by
  rw [roots_eq_2]
  intro q hq
  simp only [roots_2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_2_0
  · exact check_2_1
  · exact check_2_2
  · exact check_2_3
  · exact check_2_4
  · exact check_2_5
  · exact check_2_6
  · exact check_2_7
  · exact check_2_8
  · exact check_2_9
  · exact check_2_10
  · exact check_2_11
  · exact check_2_12
  · exact check_2_13
  · exact check_2_14
  · exact check_2_15
  · exact check_2_16
  · exact check_2_17
  · exact check_2_18
  · exact check_2_19
  · exact check_2_20
  · exact check_2_21
  · exact check_2_22
  · exact check_2_23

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
      List.ofFn ((fun i => (col R i).card) ∘ p) = [5,4,4,3,3,3,3,3]) :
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
  have hprofile : (words B).map countBits = [5,4,4,3,3,3,3,3] := by
    rw [words, List.map_ofFn]
    change List.ofFn (fun i => countBits (encode (B i))) = _
    simp only [countBits_encode]
    have hsorted : Antitone ((fun i => (col R i).card) ∘ p.2) := by
      intro a b hab
      rcases lt_or_eq_of_le hab with hlt | rfl
      · simpa [B, rename] using hs a b hlt
      · rfl
    simpa [B, rename, Function.comp_def] using hprofile p.2 hsorted
  have hprod := pass_replay_profile hw hc hprofile checked_2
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro R h hs
  obtain ⟨hc, hz, hl, _, hn⟩ := h
  exact E19PentadMatrix.solve R hc hz hl hn hs
