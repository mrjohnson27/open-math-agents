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
private theorem check_3_0 : Solves [3,3,3,3] ⟨[1027,2114,124,3968],3683,4095,1027,[3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x1444])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_1 : Solves [3,3,3,3] ⟨[1057,2114,124,3968],3699,4095,1057,[3,3,5,5],[2,0]⟩ := by
  apply replay_ok (w := [0x131143535301])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_2 : Solves [3,3,3,3] ⟨[1058,2114,124,3968],3699,4094,1058,[3,3,5,5],[2,0]⟩ := by
  apply replay_ok (w := [0x1311411151111000106fff16f010634660105ff15fff66f010535501])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_3 : Solves [3,3,3,3] ⟨[2081,2114,124,3968],3187,4095,2081,[3,3,5,5],[2]⟩ := by
  apply replay_ok (w := [0x100ff7ff7f000f66f6f0003535300,0xfa2c4b864f5747f2cc2c5b2df9711410,0x100fff70006660003f55fff6fff7fff,0xcdb6c60cb8304aa834dd510f8f0ecd10,0x10,0xf6c1a50bab0c4a542114039498f6cd10,0x10,0xf9ff503908f25857dfb37fd93a30cd10,0x10077000ffffffff000fffff000fffffffff000fffffffff,0x11bbd1f904dac35d6b0d9609813b78110,0x10,0xd1b96e60e64c7894ffcb6b004e278110,0x100ffff,0x11bbd230ef9df5f478c965a1a611e1110,0x10,0xd1b97315f173cbe16208df451c1e1110,
    0x1ffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_4 : Solves [3,3,3,3] ⟨[69,1030,2168,3968],3687,4095,69,[3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x10])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_5 : Solves [3,3,3,3] ⟨[517,1030,2168,3968],3911,4095,517,[3,3,5,5],[2]⟩ := by
  apply replay_ok (w := [0x144354300])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_6 : Solves [3,3,3,3] ⟨[7,1092,2168,3968],3686,4095,7,[3,3,5,5],[0]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_7 : Solves [3,3,3,3] ⟨[515,1092,2168,3968],3942,4095,515,[3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x1444400])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_8 : Solves [3,3,3,3] ⟨[518,1092,2168,3968],3943,4094,518,[3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x144444545540000555555f000f0f0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_9 : Solves [3,3,3,3] ⟨[546,1092,2168,3968],3959,4094,546,[3,3,5,5],[2,0]⟩ := by
  apply replay_ok (w := [0x1114343f111111534ffffffffff0553353fff03ffff0555555f5f0fff03111110,0x133311])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_10 : Solves [3,3,3,3] ⟨[548,1092,2168,3968],3958,4092,548,[3,3,5,5],[2,0]⟩ := by
  apply replay_ok (w := [0x1ffffff0fffff0ffff0fff01111110055335550300f0f03f0f005355500011110,0x10fffff055ffffffff0fffffffffff0fffff0fffff0fffff01111115ffffff0,0x1ac756482a9df35ac2aa355b3563c1b6c,0x13311441115111100fff0111100f0340000011111005ffffffffff0f])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_11 : Solves [3,3,3,3] ⟨[1027,1092,2168,3968],3686,4095,1027,[3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x16ffffffffff0ffff0fffff0f6ffff6f0ff0f6fffff6f0fff0555556566500000,0x10ffffffff0ffffffffff0f0555f55ff6fffffff05fff,0x17bf69bcd3ccf44a8eacfbc74d5d40dec,0x10ffffffff0fff,0x1afd5072b7a0f424357562cd6e5d40dec,0x10ffffffffffffffff0f5fffffffff0ffff,0x1a865eaac3556a660c1e3df0397340dec,0x1ff0ffff0ffffff056650ff0f0006ffffff6f6fffffff066ff6ff0f000056ffff,0x10ffffff0fffffff,0x1579af4d6522bbd10a943c3b364d492ec,0x10ffffff0fffff7ffffff0fffffff05ffffff,0x18062e1cb1a953d9231e1aedba8d492ec,0x10fffffffffffffffff0ffffffff,0x1806a0f5516350308e65fb61d8dd492ec,0x10ffff0ffffffffff06ffffff0ffff0666600066ff6f0f0f00ffffffffffff0ff,0x17000555ffff0ffffff05f05f050ff6ffffff0fff0f0ff0fff6ffffffffff0fff,
    0x10ff0777,0x1afdd41e68e5912f7a7f2ee3bb6210aec,0x107fffff,0x17c17869b9d5c435491e65a2bb6210aec,0x10f0ff,0x14fe49159e377f7d93d264c798e790aec,0x10f0ff7fffff,0x1ac853f8d58ffc5c4163cfd48d33e9aec,0x100ff7fffff,0x12a8d1830c9ba960160a4fb1c153bfaec,0x10,0x1afe8baac7247b970e28881bd27e9baec,0x10,0x156a7f67dce5d6a164f7ee9ae69997aec,0x10,0x1afd6aeb3a2769b0fa128b4ffa9b97aec,
    0x10,0x155b83a1b87c985a9666b73d9c83c3aec,0x10,0x1afdca9d43273d0f34d1d797dde0c7aec,0x10,0x17c1fc13f0f76f2d17d71985fa9b97aec,0x10,0x1afd5f2a391ccb731b3b4ee69c83c3aec,0x10ffffffffff0fffffffffffff0fffffffffff0ffff0,0x17c056bd9f89b8bba5b266df19e1092ec,0x10ff,0x1a86f3e1ea01ae2a8e7014305aa4c92ec,0x1ffff0ffffffffffffffff0ffffffffffffffff07fffffff0ffffffff0f0f006f,0x10ff,0x180634a5008ca029f15da836be1ae9aec,0x10fff0ffffffffffff0ffffffffffff0fffffff,
    0x1488e23c8aa0911d4e9cec39cf9cc2aec,0x10fffff,0x1ac85d6f6d9fd635d3ea5521cf9cc2aec,0x1fffffffffffff0fff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_0 : Solves [3,3,3] ⟨[7,1058,1092,2168,3968],3703,4095,7,[3,3,3,5,5],[2]⟩ := by
  apply replay_ok (w := [])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_1 : Solves [3,3,3] ⟨[21,1058,1092,2168,3968],3711,4095,21,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x150])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_2 : Solves [3,3,3] ⟨[22,1058,1092,2168,3968],3711,4094,22,[3,3,3,5,5],[2]⟩ := by
  apply replay_ok (w := [0x103])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_3 : Solves [3,3,3] ⟨[67,1058,1092,2168,3968],3703,4095,67,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x1000060])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_4 : Solves [3,3,3] ⟨[517,1058,1092,2168,3968],3959,4095,517,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x1555555556f6ffffff000f0f0])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_5 : Solves [3,3,3] ⟨[518,1058,1092,2168,3968],3959,4094,518,[3,3,3,5,5],[2]⟩ := by
  apply replay_ok (w := [0x15533535666f6fffff030f03f03])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_6 : Solves [3,3,3] ⟨[529,1058,1092,2168,3968],3967,4095,529,[3,3,3,5,5],[2]⟩ := by
  apply replay_ok (w := [0x100f00f03ff00030,0x1afea5cec413e65f3f2fa1b25eb37b76c,0x10,0x1afd69cfc9beac65faf0bb2a9b61fb76c,0x1ffff055335353f6633ffffffffffff06f3ffffffffffff06f6ffffffffffff03,0x10ffffffffffffffffff0f3ffffffff,0x1277dc36666c560e35cc00b9389cc836c,0x153])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_7 : Solves [3,3,3] ⟨[532,1058,1092,2168,3968],3967,4094,532,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x100000f0f0ff00000,0x1a8bc96fdca518a57e34eddab9043086c,0x1ff6fffffffff06f6fff6fffff0ffffff06f6fff6ff6fffff06f6fff6fffffff0,0x1fffffffffff0566666655ffff0fff0f0f0ff00500f6f6f6f6fffffffff0f6f6f,0x10fffffffffff0ffffffffffffff0f6f666fffff0,0x15f027479dd6716fe78dd0296cc98a06c,0x1fff05555ff0fffffffffff0ff6f6ffffffffff0fffff0fffff0ffffffffff0ff,0x10ffffff0fffff7ffffffff0ffff,0x1579a7be6a1d1acaed99f12d481d0d46c,0x10ffffffffffffffffff0ffffffffff,0x14c7f125c2ec243f39a504b8fa9d0d46c,0x10ffffffffffffffff0fff7fffffffffff0fffffffffffffff0ffffffff0,0x12e950f710e1ce99f2170923a7fb8a06c,0x10ffffffff0ffffffffffffffffff0f,0x15f1ccdf679fbad646202bedd2558a06c,0x10ffffffffffffffffff0ffffffffff,
    0x1579962df93f629207dedd7948818a06c,0x1ffffffff0ffffffff0f0ff7fffffffffffff0ffff7fffffffffff0fffffffff0,0x10ffffffff0ffffffffff0ff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_8 : Solves [3,3,3] ⟨[577,1058,1092,2168,3968],3959,4095,577,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x1fff0fffffffff066fffff0ffff066ffff6fff066fffffffff0f0f00f06f0ff00,0x1fff0fffffffffffffff0f66ffffffffff0ffffff0ffffffffff0f6f666f6ffff,0x100fffffffffffffffff0f66ffffffffff0fffffff0fff66ffffffff0ffffffff,0x1fffffffff06fffffff0ffffffff0ffffffff0ffffffff0ff0ff0ff0ff0ff0ff0,0x1ffffffffff0ffffffffffff0ffff05ffffffffffffffff0ffffffffffffffff0,0x10ffffffffff0ff,0x127430670a1121856f1f17bd01350d46c,0x10fff,0x1279187655b081dcf4d3d5f808478d46c,0x1ffffffffffffff0ffffffffffffffffffff0ff7fffffffffffff0ffffffffff0,0x10ffffffffff0fffff,0x1d936117154e820d67f0410575bd8a06c,0x10ffffffff,0x1ac70080d9d4b8d4a938d803aa748a06c,0x10ff,0x18056e967aeafa0d3a903e83df0d8a06c,
    0x1fffffff0ffffffffffffff0fffffffffffff0fffffffffffff0fff0ff0000006,0x1ffff0ffffffffffffffffff0ff7ffffffffffff0fffffffffffffff0ffffffff,0x10ffffffffff0fffffffffffffffffff0ffffffffffffff,0x15f09987067963e1d2a67eee517c8486c,0x10fffffffffffffff0fffff7fff,0x1579ff97b84ab9308d9e4d924c0e0386c,0x10fffff,0x157b5608965977219274a0a24c0e0386c,0x10f07f0ff000ffffffffffffff0,0x12e88ffe267c366d0eb40d367e496f86c,0x10fff0fffff7fff0fffffffff0,0x12ea3985a80553fb2294ebb8ea843886c,0x10ffffffffff0ffffffffffffffffff0ffffffffffffffffff0fffff,0x15f0997b55d4e3be06f764a308fb2a86c,0x1fffffffffffffff0fffffffffffffff0ffffffffffffff0fffffff])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_9 : Solves [3,3,3] ⟨[578,1058,1092,2168,3968],3959,4094,578,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x100666666f0ff0f0f0f006666666f0f0f0066666666f0f0f00f0f000006006600,0x10ff0ff00000066fffffffffffff06666666fffff0fff0fff0ffff0fff0ff0000,0x100fffff0ffff0ff0ffff,0x15039a79ed68e49885c8a0149d982c16c,0x106,0x1d93b8df5200838f26351cdb39135c16c,0x10,0x1d950f620925e08d2f6bab1a5f435c16c,0x10ffffff066,0x1d9433c1d409fae7bc22b860bebab616c,0x10fffff06666f,0x1d93b90dcf33426153a59f916184c416c,0x10fffffff0ffffff,0x1d93b91cfb0c0eb6a97f9280c862b616c,0x1ffff0ffffffff0fffff0fffff0fffff0ffff0fff0fff0fff0ff0000006ffffff,0x1f0ff0ff0ff000fff0ffffffffff0ffffffffffffff0fffffffffffff0666ffff,
    0x10fffffffff0fffffffff066ffffffff0ffffffff0ffffffff0ff0ff0f,0x1d950668210c4d76a8a7fe9ca945e416c,0x10fff,0x1805d80024f6e8630e578a2221aa3c16c,0x1ffffff0ffffffff0ffffffff0ff0ff0ff0ff0ff0ff000ffffffffffffffff0ff,0x10fffff0ff,0x1805d80024fa45874c8e5155e1c45696c,0x1fff0ff0ff0ff0ff000ffffff0fffffffff0ffffffffffffffff0fffffffff06f,0x1ffffffffff0fffffff0fffffff0fffffffff0fffffffff0fffffffff0fff0ff0,0x10ffffffffff0,0x1d9433f0a471b8fe3665d30575b819d6c,0x10fffffffffffffff0ffffff,0x157b3bc30720f0c33e95d1924c0dcbd6c,0x10fffff0ffffffffffffffff07fffffff0ffffffff0f0f00ffffffffffff0f,0x1d93b8ee9ba17e1d1c505b9161876056c,0x10fff0ffffffffffff0ffffffffffff0ffffffffffffffff0ffffffff,
    0x1ac929b021cbb031680b5b7cfbdb3956c,0x10fffff,0x127430780afcab0eba531cbafbdb3956c,0x1fffff0fffffffffffff0fffffffffffff0ffffffffffffff0fff0ff000000fff,0x10fffffffff0fffffffffffffff0fffff7fffffffff0ffffffffff,0x1d92f7c342f59ee3bae6ec03d985e416c,0x1fffffffffffffff0ffffffffffffffffffff0ffffffffffffffffff0fff7ffff,0x10ffffffffffff0ffff,0x1ac7ed90f7eeeca9110489eec0b2b616c,0x10ffffff,0x1ac7ed90faa63340fe9ec820c0b2b616c,0x1fffff0ffffffffffffff0fffffffffffff0fffffffffffff0fff0ff0000006ff,0x1ff0ffffffffffffffffff0ff7ffffffffffff0ffff7ffffffffff0ffffffffff,0x1ffffff0fffffffff0ffffffffff0fffffffffffffffffff0ffffffff0fffffff,0x10fffffff0fffffffffffffff,0x1d934f90cfede248a40da01c1ea019d6c,
    0x100ff07f000ffffff,0x1a8bc9ab7b92d440a61b261d779abb16c,0x10ff0fffffffff0fffff7fff0f,0x1a8d7332fd1bd7222711c1a206c88416c,0x10fffffffff0ffffffffffffffffff0ffffff,0x1d93d326279f0e642353f5aaa9a3dd16c,0x1fffff0fffffffffffffff0ffffffffffffff0ffffffffffffffffff0ffffffff,0x10077000ffffffffff,0x15af8db18a0e88f41a84b3ea8476ed56c,0x1007,0x150316d119bc5ac31472261dced4ed56c,0x10,0x150316a4d69265dd415b86c22d155956c,0x100,0x14c28e75bc812066bd0420ffe7f5fe56c,0x10,
    0x15033116bd061b6461eff0c7d7f44e56c,0x1007777777,0x1ac7097a67821aae38cb774a988efe56c,0x10,0x127709dd4b0f142f8e9b4c3679793e56c,0x10,0x15b19bfce0af3fd9b16f74154f097656c,0x100777777,0x15039a1da9b42a872da7730624d0ce56c,0x10,0x1277dc393802565077f49077b3e27e56c,0x10,0x1504d60c70c4e405b087621180a2b656c,0x10,0xceb1cd0c8b21f10be29875d3be92256c,0x10077777,
    0x1ac8aec01949b3231876cb108eb6a756c,0x10,0x1410c641c78f1ac68c06511ce28c8756c,0x10,0x15afe5785c8882c36c5e4c8649778756c,0x10,0x12790f6be9acc25ce3d7764c26cb4756c,0x10,0x127772e439ed754c03aa29b41f634756c,0x10,0x19a0d9189f0afe31869b3fc79678a356c,0x10,0x15af8db1863c3a67b9a389003a10a356c,0x10,0x127918378b3c66803454f906b80f6356c,0x10,
    0x15af84ea67cce18f5f8da95e0e343b56c,0x10777777,0x1277dc39374aa5ab6d5660b9380f6356c,0x10077,0x1277ee15766102b5cfb8aa9eff55d756c,0x10,0x178f3dfaed5990910b030234df348756c,0x10,0x157a7a746deb7f337e8e505188c68756c,0x100,0x14c787f2cbdbe4ec90a1176349778756c,0x10,0x178f58502ce1024ed5ebb0d4803fa356c,0x10,0x157a1a09a14bd08a87c66c7c52aba356c,0x100,
    0x1805bd98d5f3eb6f79de94db0d560f56c,0x1070,0x180565aee5e75de2d209f9bc7ac43b56c,0x10777,0x1805d7ee12c9cfae0d514b0192aba356c,0x10,0x1805bd98ce4e43c4974a1ad6f1383b56c,0x1007,0x12791869a52f676d9dacc9512f4db056c,0x10,0x18063858e1f145979f49230454c46056c,0x10,0xd250f6148aa694f06b77016ac226056c,0x100,0x180505440fca64b4face71f8fbe66056c,0x10,
    0x178faffa6446dbedccc916167a127c56c,0x10,0xd2520ef7303fe9d1b402c458d6e7c56c,0x100,0x157a7a746cf640900adfda3d4818e856c,0x1000,0x1579475fa412cde504543ace8660e856c,0x10770,0x14c7f147c4cb6f963add64b8fa127c56c,0x10,0x1579965f5c2b9bcd87325d794818e856c,0x1000,0x1ac91815176b9722f8c4993c482aa756c,0x10,0x1ac761413fecd8e7d2b344d604088756c,0x10,
    0x15aff70681ab7eeb6ee7326f2bb08756c,0x10,0x127773324a9790e195f93cfc1f634756c,0x10,0x1ac7d35d533b33591bf600397cb8a356c,0x10,0x15b19c5a7ce5ae1faa3c4fa88b50a356c,0x10,0x1807024ea10d108513b90a0e620f6356c,0x10,0x1e056aa10baba958e8268bd4566c3b56c,0x10,0x180638578db5eac8783882ba5e8e0f56c,0x10,0x157b55aaef13a2f97876bf5979803b56c,0x107,
    0x180713ed0ca3cba9161cd55be20f6356c,0x10,0x1805d7ee0dd6bb11f5d4dd2621c49356c,0x10,0x157a1a099c248f2ef5dbb4b979803b56c,0x100,0x1ac8558fdbcc4484368ea3fc73a4b056c,0x10,0x1ac7097a6bbc086ecaa1acdf80266056c,0x10,0x15af84ea73941c830a5b4b34d8fa6056c,0x10,0x1805c65fe81c6114b0f9a48b670ee056c,0x10,0x1ac91f72c0c21d035460a12257027c56c,0x10,
    0x15b11fe3066a70189f705144b96e7c56c,0x10,0x1277dc770ab818b32e8a7c2d87bcfc56c,0x10,0x15b067aad70ce76f9cb2253bba4ce856c,0x10,0x1805d7ee04bda19ff421fe32dea4e856c,0x10,0x157b55e57f02ba5f407942aa32c71456c,0x10,0x1e047e0497a65a71dda424f63a4ce856c,0x10,0x12791886415e57ae73c4a5f807bcfc56c,0x10,0x18056e991455b9b20b5ebe83dea4e856c,0x10,
    0x157b55e57f385bf08f90e0a24be94056c,0x100,0x1272f47ed3c657e1e02ebc108eb6a756c,0x10,0x1ac70091da339c38ab84a01ce28c8756c,0x10,0x15afe55d60cdc84ed24f718649778756c,0x10,0x1277cadf481ff99ae87c134c26cb4756c,0x10,0x1277731874ed050bb80906b41f634756c,0x10,0x1ac9299523407e25e8131bc2d678a356c,0x10,0x15af9f23499533512a03000c7a10a356c,0x10,
    0x1277dc67b4bb75c8c09740b9380f6356c,0x10,0x15b04eb0b5ccdc93c6fc000ece343b56c,0x10,0x1d93b8e4294e0c1f3ffc00199dfe0f56c,0x10,0x1805c64f2f6760dcee7af77ff92c3b56c,0x10,0x1d93008f6c92bd4923fbe2b454c49356c,0x10,0x18050528a30e007123fc74ab46803b56c,0x10,0x15b04ec1f55d313a1b5f08e19aa26756c,0x10,0x15b1adcbcfbde7b53c33060fba6c3b56c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12_10 : Solves [3,3,3] ⟨[1041,1058,1092,2168,3968],3711,4095,1041,[3,3,3,5,5],[3,2]⟩ := by
  apply replay_ok (w := [0x1004040340430,0x17c132d71530817de7c8ff4d3db8a296c,0x10,0x1afe8010376301e56aea1b364e3e7a96c,0x10f0303043,0x12a91914772afde7a62d25f6df8a4e56c,0x10f0400034663363636ffffffffffff03,0x12e95637938ac985d63fbbbd7a7b37d6c,0x1040,0x12a98b308a7a5f785ce2687f04f337d6c,0x1ffffffffffff0646644fffffffffffffff04fffffffffffff04ffffffffffff0,0x10f0ff00000043343,0x14fe7c6a3f1cd9ee0c56b387eb6b7496c,0x10,0x14fe7f47abeea0a9e13fbb3bbb6b7496c,0x1ffff0fffffffffffffff0fffffffffffff0fffffffffffff0ffffffffffffff0,
    0x10fffffffff0fffffffffffffff0fffff7fffff,0x18063ef61871224bc81453a9b6f85696c,0x10ffffffffffffffff0ffffffffffffffffff0ffffffff,0x1ac85e3a5562fee19250a816c0245696c,0x10f,0x1ac85ee5fc566e3b10b4965054c45696c,0x10ffffffffffffffffffff0fffffffffffffffffff0f,0x15b0e2fde352029226aa490ce50b2f96c,0x10ffffffffff0ffffffffffffff0fffffffffffff0f,0x1805d67b516b8214108fcf60cd8b2f96c,0x100fffffffffffffffff0ffffffffffffffff0fff,0x1ac8c857cd63f9e30ac096fb65122596c,0x10,0x1ac78c5e069a7b3a497817d28950d596c,0x10,0x15b0109523bdc318aa5d38a45fffd596c,
    0x10,0x1806515eae748c6485b9ca6997dd9596c,0x10,0x1278446b2349d9c0ffd6cdd235eb9596c,0x10,0x1a51d6a031ccc4577e1acfc6ae87f196c,0x10,0x15b0da72b404dc35bf5e9a479cf3f196c,0x10,0x18063fcc9d40b106c54e340bee49b196c,0x10,0x15b0da7245d29213ee519a4ad79e5d96c,0x10,0x1d943b36e63575149ae045c646065d96c,0x10,0x1806a1155e663c90de97e6b0b84c8996c,
    0x10,0x1d943b3238b1ba88eeb4908939aa5d96c,0x10,0x18063fcb6f2cfdb0eeb4478dc0cc8996c,0x10,0x15b0da7661b15f02202a26219a665d96c,0x10,0x15b0da7645f4b76746f52c8ceccc8996c,0x10,0x1d8ee200077373f56d259a4ad79e5d96c])
  decide +kernel

private def children_check_3_12 : List Node :=
  [⟨[7,1058,1092,2168,3968],3703,4095,7,[3,3,3,5,5],[2]⟩,
    ⟨[21,1058,1092,2168,3968],3711,4095,21,[3,3,3,5,5],[]⟩,
    ⟨[22,1058,1092,2168,3968],3711,4094,22,[3,3,3,5,5],[2]⟩,
    ⟨[67,1058,1092,2168,3968],3703,4095,67,[3,3,3,5,5],[]⟩,
    ⟨[517,1058,1092,2168,3968],3959,4095,517,[3,3,3,5,5],[]⟩,
    ⟨[518,1058,1092,2168,3968],3959,4094,518,[3,3,3,5,5],[2]⟩,
    ⟨[529,1058,1092,2168,3968],3967,4095,529,[3,3,3,5,5],[2]⟩,
    ⟨[532,1058,1092,2168,3968],3967,4094,532,[3,3,3,5,5],[]⟩,
    ⟨[577,1058,1092,2168,3968],3959,4095,577,[3,3,3,5,5],[]⟩,
    ⟨[578,1058,1092,2168,3968],3959,4094,578,[3,3,3,5,5],[]⟩,
    ⟨[1041,1058,1092,2168,3968],3711,4095,1041,[3,3,3,5,5],[3,2]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_3_12 : children ⟨[1058,1092,2168,3968],3703,4094,1058,[3,3,5,5],[2]⟩ 3 true = children_check_3_12 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_12 : Solves [3,3,3,3] ⟨[1058,1092,2168,3968],3703,4094,1058,[3,3,5,5],[2]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1058,1092,2168,3968],3703,4094,1058,[3,3,5,5],[2]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_3_12]
  intro q hq
  simp only [children_check_3_12, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_3_12_0
  · exact check_3_12_1
  · exact check_3_12_2
  · exact check_3_12_3
  · exact check_3_12_4
  · exact check_3_12_5
  · exact check_3_12_6
  · exact check_3_12_7
  · exact check_3_12_8
  · exact check_3_12_9
  · exact check_3_12_10

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_13 : Solves [3,3,3,3] ⟨[1029,2054,2168,3968],3655,4095,1029,[3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x144454500])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_14 : Solves [3,3,3,3] ⟨[1089,2054,2168,3968],3685,4095,1089,[3,3,5,5],[0]⟩ := by
  apply replay_ok (w := [0x14144115511160f010ffffff60f01055555ffff60f01])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_0 : Solves [3,3,3] ⟨[515,1092,2054,2168,3968],3943,4095,515,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x15555550])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_1 : Solves [3,3,3] ⟨[517,1092,2054,2168,3968],3943,4095,517,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x1555556f66f000])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_2 : Solves [3,3,3] ⟨[545,1092,2054,2168,3968],3959,4095,545,[3,3,3,5,5],[0]⟩ := by
  apply replay_ok (w := [0x1551111555f111f1f6ff0fffff06f6f6fffff06f6f6ffff0111])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_3 : Solves [3,3,3] ⟨[546,1092,2054,2168,3968],3959,4094,546,[3,3,3,5,5],[3,0]⟩ := by
  apply replay_ok (w := [0x1444111154641f1f1164fffffff06f6f66f0ff041111])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_4 : Solves [3,3,3] ⟨[548,1092,2054,2168,3968],3959,4094,548,[3,3,3,5,5],[3,0]⟩ := by
  apply replay_ok (w := [0x10fff0ff01111106611111166ff0fff0f01111066446660040066446666001111,0x10ffffff01111116fffff0fff,0x1b7100ba31de662bd86f443578b400d6c,0x10f,0x1b710123da02fee85fdbbf2d354400d6c,0x10ffffff0ffff,0x19a496375bbd40dece364c35657e19d6c,0x10f,0x1b7e951880bc837b26dd642d220e19d6c,0x1001111106ffff,0x186cbc9eee0b82a9c2e4ad516757ce56c,0x100,0x17cebd233f93e5067cdf3fd30820fe56c,0x1045,0x18aa0b16bc3470d57d78697a62a67e56c,0x10111101110,
    0x1b7e94b0789f30412c015068b0617c56c,0x14441111555111111611110])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_5 : Solves [3,3,3] ⟨[1027,1092,2054,2168,3968],3687,4095,1027,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x10fffff0ffffffff0ff06f6f6f6fffffffff0f06666600,0x1a47c41ed84979a6ff9e660b71e07ca6c,0x1ffffff7f7fffff07fffff7f7ffff07fff7ff0006ffffffff06f6f6fff7ffffff,0x1007,0x17ecfa7c5e08c09671fced895b62e666c,0x10,0x17b152dd091c4725fd83d3ec743d7e66c,0x10,0x17f627f98295087bd2334914870d8e66c,0x10,0x1afd354740a29483883c94141c613a66c,0x10,0x1abd06365d64e692ee613c330611be66c,0x10ffff066777766,0x1832a3c773535eda6cb405dc6d63c766c,0x10ffff,
    0x1832a3c76e2aa3cacfc872606d63c766c,0x10ffff0,0x1af98204463d329cca701c75f3dde066c,0x10fffff,0x19964963347a5d508d59532df3dde066c,0x10ffff066,0x18366c5b99bccec2216167f8423fc766c,0x10f,0x1828e072aac879ed3e2bec1374d3c766c,0x10fffff0fffff,0x1a7cd5e39d6909e199f32cde3875e066c,0x10f,0x1b34c08d75c582c2eb2f2bf05a2de066c,0x10f,0x19913e80879068749b942c2d7681e066c,0x10ffff0ffffff0f0fff,
    0x16d34ddb294c3d3fee21baa61968ffe6c,0x10ffff0f6fffff,0x181ee6259812a331d120f2d81968ffe6c,0x10ffff0ffffffffff0f7ff000ffff,0x1a796a2ea1a0758b37977ae27085e066c,0x10f0fffffff,0xca8b0806a3cb9aa89941f339a6f7966c,0x10ff,0x1ac70944072a79fca3e47768c160b966c,0x100fffffff0fffff,0x14888fa7b628b7d69e036008bde5ce66c,0x10,0x17c5e4861348f4109316fad1db8d7a66c,0x10,0x17b5d98d2291b96e03b0a18e1a502666c,0x10,
    0x140340168205b8ec4730e0afc0e5ce66c,0x1007ffffffff0,0x1740c92adad8a4f6face9f8f245b5666c,0x10,0x17f156d50a0d6b3cd3457e7c36502666c,0x10,0x16ca4989d314fcbb81c796b82f5dce66c,0x10,0x1af4bd5eadaa26e5f623c6ce62573a66c,0x10,0x1a86d9b066534ce71d3a247dc3816666c,0x10,0x1740947d3a24c95a92a74932022dce66c,0x10,0x19a00e73bbeed3836107a228c1873a66c,0x10,
    0x16dd0398ce2def28733c73f2622dce66c,0x10,0x182db68c22ec1d75023b96b82f5dce66c])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_6 : Solves [3,3,3] ⟨[1057,1092,2054,2168,3968],3703,4095,1057,[3,3,3,5,5],[]⟩ := by
  apply replay_ok (w := [0x10fffffff066666f666ff7fffffffff0fffff0666f6fffff0666f6ffff000f0f0,0x17ffff0f0f00006ffffffffffff0f66666fffffffffffffff06f7ff7fffffffff,0x1060fff7fff7ffffff0ff7fff7fffff0ff7fff7ffffff0ff7fff,0x17812cf13fa8ca91d87e8ec061bb8b76c,0x10,0x186e2f1a0fe3a3ffaaede8dd2a838b76c,0x10,0x17edcc97529bd2747c2fa6be6fa7a776c,0x10,0x1838487f6666e43c1f7cf626390ba776c,0x10fffffff0677777766,0x17c1c8e182c960d3bcabf49ee8a52576c,0x10fff7ff,0x17c20366025ec8902f194faae8a52576c,0x10fffffff0,0x1a885d3eb12045444b5ed5341aa82576c,
    0x10ffff7ff,0x1a88a37753b0d1d8214196001aa82576c,0x10ffff06666,0x17b28cae68c765b4860cf28eb024f376c,0x10fff,0x17c15d4a90ddd6713a765b911770f376c,0x10fffff0ff,0x17f816934e3df7da60149508531d2576c,0x10fff,0x17b7e84013ca3f4df54de21c9e212576c,0x10ffffff0ff,0x1b34c08f2d64ea7d6e0ecfaae8a52576c,0x10f,0x1a7e3dbc5cac042c0488bb7057c12576c,0x10f,0x1a7e11e146a92a0c6b03f889d3812576c,
    0x10fffffff0ffffff0ff,0x1af709faa2b3b23b1a6ab191b3bac1b6c,0x10ffffffff0fff7fffff,0x1af98399fff38b04ebfb9ee4ff6ac1b6c,0x10ffffffff0ffffffffffffff0f666fffff7ff,0x1b3ea142425775b0aef7cbe0ff6ac1b6c,0x10f,0x1b3eddefd6fbe1b26e71a6d8f11ac1b6c,0x10,0x1b3ea0869adb66c9f9ed7928255ac1b6c,0x107fffff7f7ffffffff07ffff7f7fffffff0fff7fffff0fff7ffff0f0f0f00fff,0x10,0x17edfee12bf71be2d283adc481d8cb76c,0x10,0x1746918ad2e36f7d7a06b07faf9e8b76c,0x10,
    0x174628333b35ebaedab688152f278b76c,0x10,0x186e5e76e559681411c828f1f9778b76c,0x10,0x18735739e3dbd4ef2e86d6902ce3a776c,0x10,0x17f850f7ac1e4b996589663b07ffa776c,0x10,0x17f816732bc4e19abd22814a61d27f76c,0x10,0x1abeaad0613a881f6628096a57827f76c,0x10,0x1b3a1a6cce07705137624f6c3b400376c,0x10,0x17f850f7ab2dde105300e578ca167f76c,0x10,
    0x1a889581d721c8a924ea480f73597f76c,0x10777,0x17c18f05f51bb5de1050d2606ce3a776c,0x10,0x17f850f7abbc9beedf5ab5dd21d27f76c,0x10,0x1abee554e1344928db36bb7057827f76c,0x10fffffff0,0x1b3a18456c85e3dd344989b8fc982576c,0x10ffff,0x1ab9db2053e86bce8948e2c4fc982576c,0x10ffff066,0x17c17d72b78fd3754d7902606d60f376c,0x10fffffff0fff,0x17c1c6c07c3fe2ed05121d7eb3952576c,0x10f,
    0x17c1faa6fbb72ac848483a0b8a552576c,0x10ffffffff07fff,0x1a8ce1d56925794909d21d889cd82576c,0x10f,0x1a8d0cf4d36f437ba1083a1573982576c,0x10,0x1b34c08ecbe9a8e95c84ba1573982576c,0x10ff,0x186e2c370188ad7679d057c687912576c,0x10ffff0ffffffff0ffffffff0f0f00,0x122543be6e064111f1cac8a9b8e82576c,0x10fffffff0ffffffffffffffff0fffffffff,0x17f85f09cac49a6cdf6a5eccde2afe76c,0x10ffffff0ffffffffffff0ffff7fff,0x174b852c964ca124d0d027ad2b1afe76c,0x10fffffff0ffffffffffffff06fff7f,
    0x18387b08c5b45c408adc334d3407ab76c,0x10fff,0x18387b08796a28ee0de4146baafbab76c,0x100ffffffffff0ff,0x14ba6545024ace20f911aa91f9778b76c,0x10,0x14bfb532c8b2ba7b3c98e2b964338b76c,0x10,0x1530e4e14846f9220c884e72691ba776c,0x10,0x14faf4fbfd6f30ae560de7b92a0fa776c,0x10,0x157148b1d5f9b9fef465f0d985bf7f76c,0x10,0x17c15d6232e1eb04c371b1848b197f76c,0x10,
    0x17c1c6b7bc1be6ade35ee889123bab76c,0x10,0x187351826df632c510f2f92825197f76c,0x10,0x17b7bade5d34107b5f969e69ca5dd776c,0x10,0x17c609e3c81b3e306d5831848b197f76c,0x10ffffff0ffffffffffffff0ffffffff0ffffffff0f0f00,0x1a76f0bcca9156a96346516de1e82576c,0x10fffffff0fffff7fff,0x1a796a3cedf333fcd5bd1c00fe02fe76c,0x10fffff0ffff7fff,0x1afc1a356f64caa377a947a2d0702576c,0x10ffffff0ffffff,0x1a793e598c9a35ec80ba89b2ed86fe76c,0x10ffffffff0fff7f,
    0x17c179e1b8151cff999b445d5167ab76c,0x10fff,0x17b2aa0a95a7009860a004295167ab76c,0x1007ffffffffffff0ffffffff0,0x1740c92b0d4d59a93fc1e7c7bc3f4b76c,0x10,0x17413281e34180878791d2ceaa9e8b76c,0x10,0x174a3fcfba2b15f2b7673d6c69d08b76c,0x10,0x18727ed4bb59a7c0793abb88890ba776c,0x10,0x17c19211f9f96a84018ae19beba8a776c,0x10,0x17b2c220d76563dcbcfc619bc57b7f76c,0x10,
    0x1af4bd63337fc92f1d9c4b5c85027f76c,0x10,0x1a8d0db4d098ad7594e032a957e7ab76c,0x10,0x18735a410f4828977b2749f7b7967f76c,0x10,0x1a8d0dafa13aeaafb32e65de00457f76c,0x10,0x1b3ecd25418063ac6ec20c1e00457f76c,0x10,0x1a7960137ffd1d0c7513e27eed67ab76c,0x10,0x17c19adb5abce7d2abe7550add89d776c,0x10,0x186df22f625e6273ff25e19bc57b7f76c,0x100,
    0x17857f9ead3b493190ff56b934208b76c,0x10,0x174b1277df040943b036147d91b38b76c,0x10,0x178ad8e9d6d1181bc0560932020ba776c,0x10,0x1873517f2662fd472a84ecab43a8a776c,0x10,0x17c15d6232e1eb04c371b17aa1d67f76c,0x10,0x1b3ea1397fe190709465f0ed58457f76c,0x10,0x1a79229846b8ffaf3aa386fa7227ab76c,0x10,0x1a51df779f9aa373716c133704457f76c,0x10,
    0x187351826c08a52634ca236efd89d776c,0x10,0x17c609e3c81b3e306d58317aa1d67f76c,0x15])
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15_7 : Solves [3,3,3] ⟨[1058,1092,2054,2168,3968],3703,4094,1058,[3,3,3,5,5],[3]⟩ := by
  apply replay_ok (w := [0x10f0404066666667f7ffff000040004004,0x1539f14a62b3d8aa1ce43f4c30595b16c,0x100ff0f0000464664464647f4fffffffff07f7fffffffff04,0x186dc5c63bb1179440ae1cf9fbbc9496c,0x10,0x183285f74f8b9296e2e9ddcfa75e4496c,0x1060f7f7f7f7fffffff07f7fff7ffffff07f7fff7ffffff07f7fff7fffff0,0x1a482aa4a3475c60540649d567d9d596c,0x10,0x1abea9f71d381be55689733b482ed596c,0x10,0x1abead2f84fc56ea653c931b0ee9d596c,0x10,0x1a8858dc5e52a6f1ca13c5de3f76f196c,0x10,0x1a885d3fe8e8b62a4d9eabf51d71f196c,
    0x10ffffffff0677777766,0x1a4d6139712e5daf38ca279e2c5d5696c,0x10f7f7ff,0x1a887b6c44cc7f41eed2855e2c5d5696c,0x10fffff066660ff7f7ff00fffffff0,0x1abeac299ee8614674585b817ff43d96c,0x10fff,0x1b3a4359d14711104b543d2db1983d96c,0x10f,0x1a4d1905caf09a530b795858556c3d96c,0x10ffffff0,0x1abedf9c05b2e49319e7fb954ab95696c,0x10fff,0x1a7e96ea14ee3174fb28977972d55696c,0x10f,0x1ab9df801d2be1a593aee342e6955696c,
    0x1ffff0ff77fffffffffff077ffffff077fffffff0f0f0f00440f0f0f0fffffff0,0x10fff,0x1abedf6a7b34f12a185ee4ded0e7b616c,0x10ffffffff0fff77ffff,0x1a8899d46ec6ff82294eeac867028f16c,0x100ff77fffffff0fff77fff,0x17c0296797d36244c86954b38b601c16c,0x10,0x17c0547d821ffc0b0cad3785a1b31c16c,0x10,0x17f6affe32eb5658aaefc347c20b3816c,0x10,0x1836df2168aebc91d6adb49513a83816c,0x10,0x1836a9b1274101fcfd37735bf1d61016c,0x10,
    0x1b3a2286d27b297e3649c183a8451016c,0x10,0x1a88991945ed53b6c9f46e2cb2273c16c,0x10,0x1832a481830a4079e866fb4b7bd61016c,0x107,0x178aec8d88d38fb69764f90a420b3816c,0x10,0x16d92226a71a833e3893c551f1d61016c,0x10,0x199b9888ac8bf8ed575ee270a8451016c,0x10fffffff06,0x1b355dbda0bc31620303becbd0e7b616c,0x10ffff,0x1a4d4ffa048a92536ca8e270a883b616c,0x10,
    0x1a888f0db5d6fa63b591cf27136fb616c,0x10ffffffff0f,0x1a8876e478aa009b3c06482867028f16c,0x10fff,0x1a888fc8f799bdd6220d86fa72468f16c,0x10,0x1a888f0db5d6fa65dbc7fd9132328f16c,0x100f,0x178ad8ee2c49c27aa2bad2b38b601c16c,0x10,0x17b725b644af39a48f365985a1b31c16c,0x10,0x178ad8ea45c749dde2ac490a420b3816c,0x10,0x178ae1bfa8ae7421303bde2e93a83816c,0x10,
    0x16d922576458aa1be9024551f1d61016c,0x10,0x199b9087f7bf3518a068e270a8451016c,0x10,0x199b7d888216097457df86fa72273c16c,0x10,0x1877cf709225de106bfead1e3bd61016c,0x10,0x1b6bb94a8962947e1365af890d756816c,0x10,0x1a4d3dd69198cc9861dde270a8451016c,0x100700,0x182dcfad494509a26affc34cff128956c,0x100,0x17b71da646566cf429a341d8d8dbe956c,0x100,
    0x17810cc31d6ac54030ba4b3c72903e56c,0x10,0x182d9ec278c58f030a4380407fc03e56c,0x1007777777,0x17810cc31d66a91e8515b07c51827e56c,0x10,0x182dcf0971e7a7bb9fb8729292fb2256c,0x100777777,0x17b7164f3552deed26750499d76f0756c,0x10,0x17b7165d83404a263f1d4e66dfeb4756c,0x10,0x183285f752fb796c0baa9cd2dfeb4756c,0x10,0x183285e9028ef70edc739d9463736356c,0x10,
    0x17b7165d80bea0a07d5c89c596f96356c,0x10,0x1869122306243f3752c45217f0cc3b56c,0x100777777777,0x1a4868860d0d9d2e4288a498f0c8e056c,0x10,0x1ab9f99bf0fd9707c0d4c2f0f6ea6056c,0x10,0x1a48675af5ca39c7c638b343ccb56056c,0x10,0x1abee823f0e60613ff08b8bb25c56056c,0x10,0x1aba014cbb09147674ce69183d4d7c56c,0x10,0x1ab9f837a21ef89d8f68fcf265937c56c,0x10,
    0x1ab9f53b0034325654175d86d27ce856c,0x1070,0x1ab9bb1417565caf91491948df09e856c,0x107777,0x1aba014cbb034f3e688b1cb6e5937c56c,0x10,0x1ab9bac605369dba93b48cb6d27ce856c,0x1007,0x1a486895a585e373abea3a64ac087956c,0x10,0x1a486a099198202e153bf13d6d92f956c,0x10,0x1a4d567f01c9df4109c22853b1033956c,0x10,0x1a483658bd3430407e799c8061643956c,0x10,
    0x1a4835588fbcbc91c2eceb7514ec5556c,0x10,0x1a4d63a99cec663c7564673ab94b5556c,0x10,0x1a4865a89e7eefc00ba644fb2634c156c,0x1000,0x1ab9bb1417565caf91491333ea4cc156c,0x107770,0x1a4d263806585602d38f985854ec5556c,0x10,0x1ab9bd170555c4cfec76e342e634c156c,0x1000,0x17b719f776a66bb5fb4abab237414756c,0x10,0x1780fedd41aec820b0aa9cd2dfeb4756c,0x10,
    0x1836db7e38b3567827fdf22c59036356c,0x10,0x1836db5f031397398888f90681496356c,0x10,0x1836a6d50b8dcc58effc3da73a8e3b56c,0x10,0x1ab9c0ee251a226f0c22ea92ff293b56c,0x10,0x1a7e9b7471f4df644fd81e94f60b6756c,0x1077,0x1ab9fe5fb6b27d69abffc0bfff293b56c,0x10,0x1a888ca9c828124a77492f60f60b6756c,0x100,0x1a7e7d480813e42999b60cab86961256c,0x10,
    0x1a7e7cb8fd24fb1493955719e33b1256c,0x10,0x1b79107f331a2c47cb5a056077032e56c,0x10,0x1ac75118db2fa14423ddc73f404e2e56c,0x10,0x1afda1c7b8b25a47a298cd41714f9a56c,0x1000,0x1afda466aeb4c6526a9f231d0d0f9a56c,0x107,0x1b6b7ca070450d6f99347af3b7032e56c,0x10,0x1b303ab1f5d6d15fb4c6ce5f714f9a56c,0x1000,0x17b719f77b4610833b03e5eebd414756c,0x10,
    0x17b74eb04816f6e5ab23766c25eb4756c,0x10,0x186e06e0231d0e1cfebd422a2e7b4756c,0x10,0x1832be3bca72dc28edce8662ad036356c,0x10,0x1877ddd27359aaed76898d3cd5496356c,0x10,0x1780fedd3401d560a5f9ac5e3a8e3b56c,0x10,0x1ab9fe5fab799ffcc296203a13293b56c,0x10,0x1a7ebe7f8bba26c9ce488c83720b6756c,0x10,0x1832be4a12f9fc81fcabd04b7bce3b56c,0x10,
    0x1b7458af11a13d9f6ebf4fb28d6d9356c,0x10,0x1a7ebe90c3a2a32a089ecf2713293b56c,0x10,0x1a8895737bc2407d95bdbd91320b6756c,0x10,0x1b307dfd9cd28b6a0f72af890d6d9356c,0x100,0x178ad9992f508bf0ed64987c51827e56c,0x10,0x1877cf213caa0df514fdb37d92fb2256c,0x10,0x182d93b90415c0800aa1f0bbd718b656c,0x10,0x1ab9efa0177db3df6262ccb6e5d22256c,0x10,
    0x1a4d50a1c7197019a1d1e342f9a94e56c,0x10,0x182dc57bafb1f5e68976bc740168b656c,0x10,0x1ab9bc63c875eb03f6dcc842c0cb7a56c,0x10,0x182dc57a0f91f06df641cadb1568b656c,0x100,0x17b748c8c2e63b1a3fab9499d76f0756c,0x10,0x17b749746a0b064800a7a166dfeb4756c,0x10,0x1832b90f901968737f039fd2dfeb4756c,0x10,0x1877cf71e12c4ba8e4d9dabca3736356c,0x10,
    0x17b753027514afd68d73f0bbd6f96356c,0x10,0x17b7474e599d4ea12816f0bbb0cc3b56c,0x10,0x1ab9efa019cc28bcffcc3e61e2aa3b56c,0x10,0x1a7eba0ad8bddeffaf37a666097b6756c,0x10,0x1a7eba0ad66e657e482def749f293b56c,0x10,0x1a4d4e7f9c9ebc2db816e95faa8b6756c,0x10,0x178ad8e5356df0f382d0909d3a8e3b56c,0x10,0x1b307972eafbc7f28acbce5f71ad9356c,0x10,
    0x178ad76e5eadf39297d54f82a58b6756c,0x1007,0x1a8898915b0c0aec8a624a64ac087956c,0x10,0x1a7eafd125fbcf02bc67a13d6d92f956c,0x10,0x1a4d4ffa01aaa5cae9249853b1033956c,0x10,0x1b3a23526844fdd49201ac8061643956c,0x10,0x1b3a234e818d2950658b985854ec5556c,0x10,0x1a4d4ff626817ac72d52a342f94b5556c,0x10,0x1ab9baf2763948aebe05e342e634c156c,0x1000,
    0x1a7e7c9a046132b38ca1e95faa4cc156c,0x100,0x1991a07d264177229257ef60f5ccc156c,0x100,0x19917d61cb9ad06e7a77fd9131ccc156c,0x10,0x1a4856eaab63f39db279e342e634c156c,0x100,0x182db7a3faef769c3ab3c5b237414756c,0x10,0x1780f9a368eb4898f8189fd2dfeb4756c,0x10,0x17c62193cf895f26ccc50d82d9036356c,0x10,0x182dd2a3414c52c07f31bc7401496356c,0x10,
    0x16d91978090392342e7edf9d3a8e3b56c,0x10,0x1991baca29cc29ca0746c0bfff293b56c,0x10,0x199b86374ecd792e5bae6f60f60b6756c,0x10,0x1b6bb94a896343d90aa807890d6d9356c,0x10,0x1877c532f972605ccab2910b5a0b6756c,0x10,0x1a7eaa0d6dbca1c9e1ff6f60f60b6756c,0x100,0x1a7eb202e760792d12799dac4698eb56c,0x10,0x1a7eb202e9b04d5a31742719e33deb56c,0x10,
    0x1abee9d5b21ec94d9ce0e593d9060756c,0x10,0x1a486a37d59fde808b4eee7dd4510756c,0x10,0x1a7eba0b989fa250409e349a85527356c,0x1000,0x1ab9bc6e2b0bd291e772c2ff61127356c,0x10,0x1b303c0a710c322b54182fbc11127356c,0x10,0x1a7ea6b7189e76bf10bf349a85527356c,0x10f04040,0x14e1eb67653e8f177c183f4c30595b16c,0x10ffffffff04f7f7f7ffffffff047f4fffffffff07f7fffffffff04,0x1aaa569454d70302d91d055e2c628f16c,0x10fffffffffff044fff7f7ff,
    0x17e2d5d9a966d320171de93cc1c68f16c,0x10f7,0x1806abb0a13c88c39916912e19a28f16c,0x10f,0x1800e90abb6163ef8026b0d0fac68f16c,0x10,0x1800e9096e7bb9922842e93cc1c68f16c,0x100,0x179512ddf8d9baf5e2ab9499d776dc16c,0x10,0x17958b8f5c3c8c598c67a166dff31c16c,0x10,0x17cc44b8ba2f42229ac39fd2dff31c16c,0x10,0x180bfb159e06d291e619dabca37b3816c,0x10,
    0x179459ca13d403c93d73f0bbd7013816c,0x10,0x178a4eaa194c428b4516f0bbb0d41016c,0x10,0x1a5c787f73f831fd958c3e61e2b21016c,0x10,0x1a5b56d1d267d570faf7a66609833c16c,0x10,0x1a5b56d1d0185bef93edef749f311016c,0x10,0x1accba90650e70d7f7d6e95faa933c16c,0x10,0x17e412943b1884c1e5d0909d3a961016c,0x10,0x1a357c41b7473f63168bce5f71b56816c,0x10,
    0x180b80e50a3a980714d54f82a5933c16c,0x10,0x178a667e814c2a9c30c2f0bbd7013816c,0x10,0x178a667e814c2a9c30c2f0bbb0d41016c,0x10,0x1acd48d638c8647369dfa66609833c16c,0x10,0x1a56c649e2f49979acc2e95faa933c16c,0x10,0x1800e9cb4c7d9b450884909d3a961016c,0x10,0x1a56c649e2f49979acbf349a85d79416c])
  decide +kernel

private def children_check_3_15 : List Node :=
  [⟨[515,1092,2054,2168,3968],3943,4095,515,[3,3,3,5,5],[]⟩,
    ⟨[517,1092,2054,2168,3968],3943,4095,517,[3,3,3,5,5],[]⟩,
    ⟨[545,1092,2054,2168,3968],3959,4095,545,[3,3,3,5,5],[0]⟩,
    ⟨[546,1092,2054,2168,3968],3959,4094,546,[3,3,3,5,5],[3,0]⟩,
    ⟨[548,1092,2054,2168,3968],3959,4094,548,[3,3,3,5,5],[3,0]⟩,
    ⟨[1027,1092,2054,2168,3968],3687,4095,1027,[3,3,3,5,5],[]⟩,
    ⟨[1057,1092,2054,2168,3968],3703,4095,1057,[3,3,3,5,5],[]⟩,
    ⟨[1058,1092,2054,2168,3968],3703,4094,1058,[3,3,3,5,5],[3]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem eq_children_check_3_15 : children ⟨[1092,2054,2168,3968],3687,4094,1092,[3,3,5,5],[0]⟩ 3 true = children_check_3_15 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_3_15 : Solves [3,3,3,3] ⟨[1092,2054,2168,3968],3687,4094,1092,[3,3,5,5],[0]⟩ := by
  apply conjunct_step
  change ∀ q ∈ children ⟨[1092,2054,2168,3968],3687,4094,1092,[3,3,5,5],[0]⟩ 3 true, Solves [3,3,3] q
  rw [eq_children_check_3_15]
  intro q hq
  simp only [children_check_3_15, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_3_15_0
  · exact check_3_15_1
  · exact check_3_15_2
  · exact check_3_15_3
  · exact check_3_15_4
  · exact check_3_15_5
  · exact check_3_15_6
  · exact check_3_15_7

private def roots_3 : List Node :=
  [⟨[1027,2114,124,3968],3683,4095,1027,[3,3,5,5],[]⟩,
    ⟨[1057,2114,124,3968],3699,4095,1057,[3,3,5,5],[2,0]⟩,
    ⟨[1058,2114,124,3968],3699,4094,1058,[3,3,5,5],[2,0]⟩,
    ⟨[2081,2114,124,3968],3187,4095,2081,[3,3,5,5],[2]⟩,
    ⟨[69,1030,2168,3968],3687,4095,69,[3,3,5,5],[]⟩,
    ⟨[517,1030,2168,3968],3911,4095,517,[3,3,5,5],[2]⟩,
    ⟨[7,1092,2168,3968],3686,4095,7,[3,3,5,5],[0]⟩,
    ⟨[515,1092,2168,3968],3942,4095,515,[3,3,5,5],[]⟩,
    ⟨[518,1092,2168,3968],3943,4094,518,[3,3,5,5],[]⟩,
    ⟨[546,1092,2168,3968],3959,4094,546,[3,3,5,5],[2,0]⟩,
    ⟨[548,1092,2168,3968],3958,4092,548,[3,3,5,5],[2,0]⟩,
    ⟨[1027,1092,2168,3968],3686,4095,1027,[3,3,5,5],[]⟩,
    ⟨[1058,1092,2168,3968],3703,4094,1058,[3,3,5,5],[2]⟩,
    ⟨[1029,2054,2168,3968],3655,4095,1029,[3,3,5,5],[]⟩,
    ⟨[1089,2054,2168,3968],3685,4095,1089,[3,3,5,5],[0]⟩,
    ⟨[1092,2054,2168,3968],3687,4094,1092,[3,3,5,5],[0]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem roots_eq_3 : advance (some 3) [5,5,3,3] start = roots_3 := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked_3 : ∀ q ∈ advance (some 3) [5,5,3,3] start, Solves [3,3,3,3] q := by
  rw [roots_eq_3]
  intro q hq
  simp only [roots_3, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_3_0
  · exact check_3_1
  · exact check_3_2
  · exact check_3_3
  · exact check_3_4
  · exact check_3_5
  · exact check_3_6
  · exact check_3_7
  · exact check_3_8
  · exact check_3_9
  · exact check_3_10
  · exact check_3_11
  · exact check_3_12
  · exact check_3_13
  · exact check_3_14
  · exact check_3_15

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
      List.ofFn ((fun i => (col R i).card) ∘ p) = [5,5,3,3,3,3,3,3]) :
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
  have hprofile : (words B).map countBits = [5,5,3,3,3,3,3,3] := by
    rw [words, List.map_ofFn]
    change List.ofFn (fun i => countBits (encode (B i))) = _
    simp only [countBits_encode]
    have hsorted : Antitone ((fun i => (col R i).card) ∘ p.2) := by
      intro a b hab
      rcases lt_or_eq_of_le hab with hlt | rfl
      · simpa [B, rename] using hs a b hlt
      · rfl
    simpa [B, rename, Function.comp_def] using hprofile p.2 hsorted
  have hprod := pass_replay_profile hw hc hprofile checked_3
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro R h hs
  obtain ⟨hc, hz, hl, _, hn⟩ := h
  exact E19PentadMatrix.solve R hc hz hl hn hs
