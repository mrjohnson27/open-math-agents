import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Seven-color certificates for the length-seven tails with two outside triples. -/

namespace OMA.Erdos19Branch2144LengthSeven

open private Shape Shape.bound Shape.nodup Shape.full Maximal PaintCertificate Packed
  nextBlocks nextBlocks_mem masksUnion required missing coverPairs pairs7
  pairwise_symmetric_mem pool pop pop_eq count12 digit smaller smaller_false maximal_prefix
  sameRows badRows clearBit ordered_digits
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

open private outsideCount
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-- Read the two cross-pairs for each uncovered pentad point. -/
private def extraPairs : List Nat → Nat → Option (List Nat)
  | [], _ => some []
  | p :: ps, code => do
    let (a,b) ← (coverPairs p)[code &&& 31]?
    let rest ← extraPairs ps (code >>> 5)
    return a :: b :: rest

private theorem extraPairs_sound {ps : List Nat} {code : Nat} {xs : List Nat}
    (h : extraPairs ps code = some xs) :
    ∀ p ∈ ps, ∃ ab ∈ coverPairs p, ab.1 ∈ xs ∧ ab.2 ∈ xs := by
  induction ps generalizing xs code with
  | nil => simp
  | cons p ps ih =>
    cases he : (coverPairs p)[code &&& 31]? with
    | none => simp [extraPairs, he] at h
    | some ab =>
      obtain ⟨a,b⟩ := ab
      cases hr : extraPairs ps (code >>> 5) with
      | none => simp [extraPairs, he, hr] at h
      | some res =>
        simp [extraPairs, he, hr] at h
        subst xs
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact ⟨(a,b), List.mem_of_getElem? he, by simp, by simp⟩
        · obtain ⟨ab,ha,hb,hc⟩ := ih hr q hm
          exact ⟨ab,ha,by simp [hb],by simp [hc]⟩

private def colorDigit (code : Nat) : Fin 7 :=
  ⟨(code &&& 7) % 7, Nat.mod_lt _ (by decide)⟩

private def assigned : List Nat → Nat → List (Nat × Fin 7)
  | [], _ => []
  | a :: as, code => (a, colorDigit code) :: assigned as (code >>> 3)

private theorem assigned_values (xs : List Nat) (code : Nat) :
    (assigned xs code).map Prod.fst = xs := by
  induction xs generalizing code with
  | nil => rfl
  | cons a as ih => simp [assigned, ih]

private def slot (a : Nat × Fin 7) : Nat :=
  a.1 <<< (12 * a.2.val)

/-- The seven occupancy masks have disjoint 12-bit fields. -/
private def validate : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | a :: as, code, used =>
    let s := a <<< (12 * ((code &&& 7) % 7))
    s &&& used == 0 && validate as (code >>> 3) (s ||| used)

private theorem validate_sound {xs : List Nat} {code used : Nat}
    (h : validate xs code used = true) :
    let ys := (assigned xs code).map slot
    (∀ a ∈ ys, a &&& used = 0) ∧ ys.Pairwise (fun a b => a &&& b = 0) := by
  induction xs generalizing code used with
  | nil => simp [assigned]
  | cons a as ih =>
    let s := slot (a, colorDigit code)
    change (s &&& used == 0 && validate as (code >>> 3) (s ||| used)) = true at h
    obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ht,hp⟩ := ih hr
    have hpair (b : Nat) (hb : b ∈ (assigned as (code >>> 3)).map slot) :
        b &&& s = 0 ∧ b &&& used = 0 := by
      simpa only [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] using ht b hb
    change (∀ b ∈ s :: (assigned as (code >>> 3)).map slot, b &&& used = 0) ∧ _
    refine ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, hp⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact beq_iff_eq.mp ha
      · exact (hpair b hb).2
    · rw [Nat.and_comm]
      exact (hpair b hb).1

private theorem packing_sound {xs : List Nat} {code : Nat} (h : validate xs code 0 = true) :
    Packed [xs] := by
  classical
  let ys := assigned xs code
  have hx (a : Nat) (ha : a ∈ xs) : ∃ c : Fin 7, (a,c) ∈ ys := by
    rw [← assigned_values xs code] at ha
    obtain ⟨⟨a',c⟩,hy,he⟩ := List.mem_map.mp ha
    cases he
    exact ⟨c,hy⟩
  let color (a : Nat) : Fin 7 := if ha : a ∈ xs then (hx a ha).choose else 0
  refine ⟨color, ?_⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  intro a ha b hb hn hm he
  have hA : (a,color a) ∈ ys := by simpa [color, ha] using (hx a ha).choose_spec
  have hB : (b,color b) ∈ ys := by simpa [color, hb] using (hx b hb).choose_spec
  have hne : slot (a,color a) ≠ slot (b,color b) := by
    intro heq
    apply hn
    have hc := congrArg (fun v : Nat => v >>> (12 * (color b).val)) heq
    simpa [slot, he] using hc
  have hd := pairwise_symmetric_mem (validate_sound h).2
    (List.mem_map_of_mem hA) (List.mem_map_of_mem hB) hne
  apply hm
  change (a <<< (12 * (color a).val)) &&& (b <<< (12 * (color b).val)) = 0 at hd
  rw [he, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq_zero_iff] at hd
  exact hd

private def codedPaint (req ps : List Nat) (code : Nat) : Bool :=
  match extraPairs ps code with
  | none => false
  | some extras => validate (req ++ extras) (code >>> 15) 0

private theorem codedPaint_sound {cs : List Nat} {code : Nat}
    (h : codedPaint (required cs) (missing cs) code = true) : PaintCertificate cs := by
  cases he : extraPairs (missing cs) code with
  | none => simp [codedPaint, he] at h
  | some extras =>
    have hgood := packing_sound (show validate (required cs ++ extras) (code >>> 15) 0 = true by
      simpa only [codedPaint, he] using h)
    refine ⟨[required cs ++ extras], hgood, ?_, ?_⟩
    · intro a ha
      simpa using List.mem_append_left extras ha
    · intro p hp
      obtain ⟨ab,hm,ha,hb⟩ := extraPairs_sound he p hp
      exact ⟨ab,hm,by simp [ha],by simp [hb]⟩

private def root : List Nat := [3968, 2144]

private def insideRoots : Nat → List Nat → List (List Nat)
  | 0, pre => [pre]
  | n+1, pre =>
    (nextBlocks pre).flatMap fun a =>
      let p := pre ++ [a]
      if 128 ≤ a && !smaller p then insideRoots n p else []

private theorem next_parts {pre : List Nat} {a : Nat} (h : a ∈ nextBlocks pre) :
    a ∈ pool ∧ (pop a = 3 ∨ pre.length = 1) ∧
      badRows (sameRows pre) a = 0 ∧ ∀ b ∈ pre, (clearBit (b &&& a) == 0) = true := by
  simp only [nextBlocks, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1,h.2.1.1.1,h.2.1.2,fun b hb => beq_iff_eq.mpr (h.2.2 b hb)⟩

private def outsidePool : List Nat := [
  112, 104, 100, 98, 97, 88, 84, 82, 81, 76, 74, 73, 70, 69, 67, 56, 52, 50,
  49, 44, 42, 41, 38, 37, 35, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem outsidePool_eq :
    outsidePool = pool.filter (fun a => a < 128 && pop a == 3) := by decide +kernel

private def outBase (pre : List Nat) : List Nat :=
  outsidePool.filter fun a => pre.all (fun b => clearBit (b &&& a) == 0)

private def suffixes (pre : List Nat) : List (Nat × Nat) :=
  let base := outBase pre
  let u := masksUnion pre
  let eq := sameRows pre
  base.flatMap fun a =>
    if badRows eq a == 0 then
      let eq' := eq &&& (2047 ^^^ (a ^^^ (a >>> 1)))
      base.filterMap fun b =>
        if b < a && badRows eq' b == 0 && clearBit (a &&& b) == 0 &&
            (u ||| a ||| b) == 4095 then some (a,b) else none
    else []

set_option maxRecDepth 16384 in
private theorem masksUnion_append (as bs : List Nat) :
    masksUnion (as ++ bs) = masksUnion as ||| masksUnion bs := by
  induction as with
  | nil => simp [masksUnion]
  | cons a as ih =>
    change a ||| masksUnion (as ++ bs) = (a ||| masksUnion as) ||| masksUnion bs
    rw [ih,Nat.or_assoc]

set_option maxRecDepth 16384 in
private theorem row_append (pre : List Nat) (a : Nat) :
    sameRows (pre ++ [a]) = sameRows pre &&& (2047 ^^^ (a ^^^ (a >>> 1))) := by
  induction pre with
  | nil => rfl
  | cons b bs ih =>
    change sameRows (bs ++ [a]) &&& (2047 ^^^ (b ^^^ (b >>> 1))) = _
    rw [ih]
    change (sameRows bs &&& _) &&& _ = (sameRows bs &&& _) &&& _
    ac_rfl

private theorem suffix_mem {pre : List Nat} {a b : Nat}
    (h : Shape (pre ++ [a,b])) (hm : Maximal (pre ++ [a,b]))
    (hp : pre.head? = some 3968) (hlen : 2 ≤ pre.length)
    (ha : a < 128) (hb : b < 128) (hab : b < a) :
    (a,b) ∈ suffixes pre := by
  have hp' : (pre ++ [a]).head? = some 3968 := by cases pre <;> simp_all
  have hn := next_parts (nextBlocks_mem h hm hp)
  have hn' := next_parts (nextBlocks_mem (pre := pre ++ [a]) (post := []) (b := b)
    (by simpa using h) (by simpa using hm) hp')
  have hlen' : (pre ++ [a]).length ≠ 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have ap : a ∈ outBase pre := by
    apply List.mem_filter.mpr
    refine ⟨?_, List.all_eq_true.mpr hn.2.2.2⟩
    rw [outsidePool_eq]
    exact List.mem_filter.mpr ⟨hn.1, by simp [ha, hn.2.1.resolve_right (by omega)]⟩
  have bp : b ∈ outBase pre := by
    apply List.mem_filter.mpr
    refine ⟨?_, List.all_eq_true.mpr fun c hc => hn'.2.2.2 c (List.mem_append_left _ hc)⟩
    rw [outsidePool_eq]
    exact List.mem_filter.mpr ⟨hn'.1, by simp [hb, hn'.2.1.resolve_right hlen']⟩
  have hr := hn'.2.2.1
  rw [row_append] at hr
  have hlin := hn'.2.2.2 a (by simp)
  have hfull : (masksUnion pre ||| a ||| b) = 4095 := by
    have hh := Shape.full h
    rw [masksUnion_append] at hh
    change masksUnion pre ||| (a ||| (b ||| 0)) = 4095 at hh
    simpa [Nat.or_assoc] using hh
  unfold suffixes
  apply List.mem_flatMap.mpr
  refine ⟨a,ap,?_⟩
  simp only [hn.2.2.1, beq_self_eq_true, if_true]
  exact List.mem_filterMap.mpr ⟨b,bp,by simp [hab,hr,hlin,hfull]⟩

private def outsidePairs : List Nat := [
  3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96]

set_option maxRecDepth 16384 in
private theorem outsidePairs_eq : outsidePairs = pairs7 := by decide +kernel

private def suffixPaint (pre : List Nat) (openPairs : List Nat) (ab : Nat × Nat) (code : Nat) : Bool :=
  let cs := pre ++ [ab.1, ab.2]
  let req := 3968 :: cs ++ openPairs.filter (fun p => p &&& ab.1 != p && p &&& ab.2 != p)
  codedPaint req (missing cs) code

private def allPaired {α : Type} (f : α → Nat → Bool) : List α → List Nat → Bool
  | [], [] => true
  | a :: as, c :: cs => f a c && allPaired f as cs
  | _, _ => false

private theorem paired_mem {α : Type} {f : α → Nat → Bool} {xs : List α} {codes : List Nat}
    (hc : allPaired f xs codes = true) : ∀ a ∈ xs, ∃ k, f a k = true := by
  induction xs generalizing codes with
  | nil => simp
  | cons x xs ih =>
    cases codes with
    | nil => simp [allPaired] at hc
    | cons k ks =>
      obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hc
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨k,hf⟩
      · exact ih hr a ha

private def checkRow (pre : List Nat) (codes : List Nat) : Bool :=
  let front := pre.tail
  let pairs := outsidePairs.filter (fun p => front.all (fun a => p &&& a != p))
  allPaired (suffixPaint front pairs) (suffixes pre) codes

private def Terminal (pre : List Nat) : Prop :=
  ∀ a b : Nat, (a,b) ∈ suffixes pre → PaintCertificate (pre ++ [a,b]).tail

private theorem checkRow_sound {pre : List Nat} {codes : List Nat}
    (hp : pre.head? = some 3968) (hc : checkRow pre codes = true) : Terminal pre := by
  intro a b hm
  obtain ⟨code,h⟩ := paired_mem hc (a,b) hm
  obtain ⟨front,rfl⟩ := List.head?_eq_some_iff.mp hp
  have hreq : required (front ++ [a,b]) =
      3968 :: (front ++ [a,b]) ++
        (outsidePairs.filter (fun p => front.all (fun c => p &&& c != p))).filter
          (fun p => p &&& a != p && p &&& b != p) := by
    simp [required, outsidePairs_eq, List.filter_filter, List.all_append, Bool.and_comm]
  apply codedPaint_sound (code := code)
  change codedPaint (required (front ++ [a,b])) (missing (front ++ [a,b])) code = true
  rw [hreq]
  exact h

private theorem tail_sorted {pre tail : List Nat} (h : Shape (pre ++ tail))
    (hm : Maximal (pre ++ tail)) (hp : pre.head? = some 3968)
    (hlen : 2 ≤ pre.length) : tail.Pairwise (fun a b => b < a) := by
  have ho := (List.pairwise_append.mp (ordered_digits (Shape.bound h) hm)).2.1
  have hN := (List.nodup_append.mp (Shape.nodup h)).2.1
  have triples (a : Nat) (ha : a ∈ tail) : count12 a = 3 := by
    obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp ha
    have hS : Shape ((pre ++ as) ++ a :: bs) := by simpa using h
    have hM : Maximal ((pre ++ as) ++ a :: bs) := by simpa using hm
    have hP : (pre ++ as).head? = some 3968 := by cases pre <;> simp_all
    have hL : (pre ++ as).length ≠ 1 := by simp; omega
    have h3 := (next_parts (nextBlocks_mem hS hM hP)).2.1.resolve_right hL
    exact (pop_eq (Shape.bound hS a (by simp))).symm.trans h3
  apply (ho.and hN).imp_of_mem
  intro a b ha hb hab
  obtain ⟨hle,hne⟩ := hab
  have he := triples a ha
  have hf := triples b hb
  unfold digit at hle
  omega

private theorem count_all_outside {xs : List Nat} (h : ∀ a ∈ xs, a < 128) :
    outsideCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have hr := ih (fun b hb => h b (by simp [hb]))
    simp only [outsideCount] at hr ⊢
    simp [ha, hr]

private theorem insideRoots_append (pre : List Nat) (m n : Nat) :
    insideRoots (m+n) pre = (insideRoots m pre).flatMap (insideRoots n) := by
  induction m generalizing pre with
  | zero => simp [insideRoots]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [insideRoots, List.flatMap_assoc]
    apply List.flatMap_congr
    intro a ha
    split <;> simp [ih]

private theorem merge_terminal {pre : List Nat} {m n : Nat}
    (h : ∀ p ∈ insideRoots m pre, ∀ q ∈ insideRoots n p, Terminal q) :
    ∀ q ∈ insideRoots (m+n) pre, Terminal q := by
  intro q hq
  rw [insideRoots_append] at hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  exact h p hp q hq

private theorem route {m : Nat} {pre tail : List Nat}
    (h : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) (hpre : 2 ≤ pre.length)
    (hn : tail.length = m + 2) (ho : tail.Pairwise (fun a b => b < a))
    (hc : outsideCount tail = 2)
    (hv : ∀ q ∈ insideRoots m pre, Terminal q) :
    PaintCertificate (pre ++ tail).tail := by
  induction m generalizing pre tail with
  | zero =>
    have hlen : tail.length = 2 := by simpa using hn
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hlen
    have hab : b < a := (List.pairwise_cons.mp ho).1 b (by simp)
    have ha : a < 128 := by
      by_contra hg
      by_cases hb : b < 128 <;> simp [outsideCount, hg, hb] at hc
    have hb : b < 128 := by omega
    exact hv pre (by simp [insideRoots]) a b (suffix_mem h hm hp hpre ha hb hab)
  | succ m ih =>
    cases tail with
    | nil => simp at hn
    | cons a as =>
      have hord := List.pairwise_cons.mp ho
      have hai : 128 ≤ a := by
        by_contra hnai
        have ha : a < 128 := by omega
        have hall := count_all_outside (xs := a :: as) (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact (hord.1 b hb).trans ha)
        omega
      have ht : outsideCount as = 2 := by
        simpa [outsideCount, List.countP_cons, Nat.not_lt_of_ge hai] using hc
      have hmax : Maximal ((pre ++ [a]) ++ as) := by simpa using hm
      have hvalid : ∀ q ∈ insideRoots m (pre ++ [a]), Terminal q := by
        intro q hq
        apply hv
        apply List.mem_flatMap.mpr
        refine ⟨a,nextBlocks_mem h hm hp,?_⟩
        simpa [hai, smaller_false (maximal_prefix _ _ hmax)] using hq
      rw [show pre ++ a :: as = (pre ++ [a]) ++ as by simp]
      apply ih (by simpa using h) hmax (by cases pre <;> simp_all)
      · simp; omega
      · simp only [List.length_cons] at hn
        omega
      · exact hord.2
      · exact ht
      · exact hvalid

private abbrev Checked (n : Nat) := {p : List Nat // ∀ q ∈ insideRoots n p, Terminal q}

private theorem checked_leaf {p : List Nat} (hp : Terminal p) :
    ∀ q ∈ insideRoots 0 p, Terminal q := by
  intro q hq
  have he : q = p := by simpa [insideRoots] using hq
  exact he.symm ▸ hp

private theorem checked_children {p : List Nat} {n : Nat} (ds : List (Checked n))
    (h : insideRoots 1 p = ds.map Subtype.val) :
    ∀ q ∈ insideRoots (1+n) p, Terminal q := by
  apply merge_terminal (m := 1) (n := n)
  rw [h]
  intro r hr
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
  exact d.property

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 3 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 4 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 3) [row567] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 2) [row564, row565] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 1) [row562] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 1) [row558, row559, row560] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 1) [row556] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 2) [row555, row557, row561] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 1) [row552, row553] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 2) [row551] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 1) [row549] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 1) [row543, row544, row545, row546, row547] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 1) [row538, row539, row540, row541] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 1 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 1) [row533, row534, row535, row536] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 2) [row532, row537, row542, row548] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 4 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 3) [row531, row550, row554, row563] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 1) [row529] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 2) [row528] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261, 131], checked_leaf (checkRow_sound (codes := [0xee1038444ca440000, 0x19db2c2034ca440000, 0x19d8258434ca440000, 0x1b4b2c0434ca440000, 0xdd820a604ca440000, 0x1b51258434ca440000, 0x15e8038604ca440000, 0x198a1ca604ca440000, 0xe8b208584ca440000, 0x15ece58404ca440000, 0x15e9638404ca440000, 0xed820ae04ca440000, 0xe512c2184ca440000, 0x19dae00604ca440000, 0x11d12c0434ca440000, 0x15d1058434ca440000, 0xf5ae08604ca440000, 0xed8058584ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 0) [row524] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 1) [row523, row525] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261, 131], checked_leaf (checkRow_sound (codes := [0x1ac60571844a440000, 0x1a86258d844a440000, 0xec7a58c044a440000, 0xeeb238c044a440000, 0x16096c0d844a440000, 0x17096c8d844a440000, 0x1a875d8e044a440000, 0x165d250d844a440000, 0xebd258c044a440000, 0x12896871844a440000, 0xe896381844a440000, 0xe5120ad844a440000, 0x12bce58c044a440000, 0x120d7571844a440000, 0x1447608d844a440000, 0x1469608d844a440000, 0x1ab95c8c044a440000, 0xf582071844a440000, 0x1a512c61844a440000, 0xe5b0311844a440000, 0xe512b81844a440000, 0x1ac98571844a440000, 0x12d60471844a440000, 0xf58048d844a440000, 0x1ac71d8c044a440000, 0x1631448d844a440000, 0x15ca0471844a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 0) [row521] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262, 133], checked_leaf (checkRow_sound (codes := [0xe8b227442ca440000, 0x1acb066842ca440000, 0xed1a56842ca440000, 0x1b5124a832ca440000, 0x128b250982ca440000, 0xf51640d02ca440000, 0x1aba245032ca440000, 0xec9947402ca440000, 0xe8b356a02ca440000, 0x198b056a02ca440000, 0xe0b2c0982ca440000, 0xe51640d02ca440000, 0x16cd029432ca440000, 0x1669650832ca440000, 0x1daa58032ca440000, 0x19d124a832ca440000, 0x1d1641132ca440000, 0xee162ae02ca440000, 0xeeb828e02ca440000, 0x19db628c02ca440000, 0xc5b02ae02ca440000, 0xc59429182ca440000, 0x19d15c0a02ca440000, 0xec9408982ca440000, 0xf59008d02ca440000, 0x1ab92b5002ca440000, 0xec1a46852ca440000, 0x15d120a832ca440000, 0x2b1644c42ca440000, 0xed8240d02ca440000, 0x133a156202ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 0) [row519] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 1) [row518, row520] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262, 131], checked_leaf (checkRow_sound (codes := [0xc4b628182ca440000, 0xc4b642184ca440000, 0x15cb733004ca440000, 0xed0c53204ca440000, 0x1ad90ca184ca440000, 0xf590cac04ca440000, 0x19d8a57002ca440000, 0x1caa58032ca440000, 0x1d90ca034ca440000, 0xee5657002ca440000, 0xe6b627002ca440000, 0x2d82521c4ca440000, 0x12b9350434ca440000, 0x163944c832ca440000, 0x15d913a202ca440000, 0x1758a4a182ca440000, 0x14692b2204ca440000, 0xc58a4a182ca440000, 0x19d8a4ac02ca440000, 0x1731634202ca440000, 0x174b0d8034ca440000, 0x145910a232ca440000, 0x118d621032ca440000, 0x1d962a032ca440000, 0x1d9151032ca440000, 0xc43746204ca440000, 0xc4b0d8184ca440000, 0x11d1606604ca440000, 0x19d90d7004ca440000, 0x11ea203034ca440000, 0x1d964a032ca440000, 0x1d9443034ca440000, 0xf4b60a604ca440000, 0x19bb605602ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262, 133], checked_leaf (checkRow_sound (codes := [0xe502a05c8ca440000, 0x1a50ad6448ca440000, 0x15cb732808ca440000, 0xed0c52a08ca440000, 0x1b500d09c8ca440000, 0xf4a2ba448ca440000, 0x123a150c88ca440000, 0x11d0803638ca440000, 0x19d162a438ca440000, 0x15dd0ba808ca440000, 0x1b51402a38ca440000, 0x12d1052988ca440000, 0x133a253438ca440000, 0x12ba2200b8ca440000, 0x15d013a448ca440000, 0x19d0aba448ca440000, 0x16602b2848ca440000, 0xe502d05c8ca440000, 0x23a2d6448ca440000, 0x16316b4448ca440000, 0x1a512aa438ca440000, 0x165014a438ca440000, 0x118d620438ca440000, 0x11d02a0638ca440000, 0x1ca2c3438ca440000, 0x11ea2c2838ca440000, 0x163a2a6608ca440000, 0x11ea158588ca440000, 0x1a3d626408ca440000, 0x103a2a6608ca440000, 0xc4a143588ca440000, 0xe03706848ca440000, 0xf5160a588ca440000, 0x15ca204c88ca440000, 0x11ea202838ca440000, 0xf502d6608ca440000, 0x163a028c88ca440000, 0x12ba206508ca440000, 0x11dd634408ca440000, 0x15c1634088ca440000, 0x11816b4448ca440000, 0xe01623438ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 0) [row514, row515] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 1) [row513, row516] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261, 131], checked_leaf (checkRow_sound (codes := [0x11d60c160652440000, 0xe532e818652440000, 0x128acca20652440000, 0xde36e820652440000, 0xe6accb00652440000, 0x1ab0f5820652440000, 0xc58c8960652440000, 0xc5b08b18652440000, 0x11bb8cb00652440000, 0xed8e5220652440000, 0x198769b20652440000, 0x1ab8e1b00652440000, 0x1c948b03652440000, 0xeb875104652440000, 0xc4948b18652440000, 0x19d601b20652440000, 0x19d8e1b00652440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 0) [row511] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262, 133], checked_leaf (checkRow_sound (codes := [0x118b2d303652440000, 0x1d966203652440000, 0x11e945303652440000, 0x164b66203652440000, 0xe695d300652440000, 0x16312d843652440000, 0xe096d318652440000, 0x11dac5320652440000, 0xe4d5d300652440000, 0x158963160652440000, 0x198975760652440000, 0x133ae4a40652440000, 0x158a23a60652440000, 0xc595d220652440000, 0x163ac0a60652440000, 0x1a3ae5840652440000, 0x11d0ed320652440000, 0x11d940760652440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 0) [row509] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273, 133], checked_leaf (checkRow_sound (codes := [0x1cd48b03652440000, 0x1c374a03652440000, 0xdda75804652440000, 0xe6959b00652440000, 0x10317580b652440000, 0x1a3a0cb03652440000, 0x131b34a03652440000, 0x1d875803652440000, 0x11eb01b03652440000, 0x11e875103652440000, 0xe5d59b00652440000, 0x106748b20652440000, 0x133959b00652440000, 0x15c118b08652440000, 0x12bcccb00652440000, 0x19d959b00652440000, 0x13314bb20652440000, 0xf5631b20652440000, 0x1a562bb08652440000, 0x10574ca20652440000, 0x103774a08652440000, 0x1a3ae1b00652440000, 0x1d675820652440000, 0x11dac1160652440000, 0x19c959b00652440000, 0x12b803b08652440000, 0x12870ba20652440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273, 134], checked_leaf (checkRow_sound (codes := [0x103b2d118252440000, 0xc69350d8252440000, 0x1359350d8252440000, 0xee8e4ac0252440000, 0xee8e40e8252440000, 0x1ab8e4ac0252440000, 0x128764a18252440000, 0xddb740e0252440000, 0xc59740d8252440000, 0x106b1d118252440000, 0xf5ae58c0252440000, 0x12e81d118252440000, 0xddd658c0252440000, 0xe5a258d8252440000, 0xe5b28718252440000, 0xf0b5d8e0252440000, 0x19db1d8c0252440000, 0x105ac5918252440000, 0xc5d44718252440000, 0x11d145918252440000, 0x105765818252440000, 0x105765818252440000, 0x1a3ae58c0252440000, 0xe5b00b18252440000, 0xe5d60d18252440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 0) [row506, row507] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 131], checked_leaf (checkRow_sound (codes := [0xc4b1d818252440000, 0xc4d1ca18252440000, 0x134b33a18252440000, 0x11e95c740252440000, 0x13395c628252440000, 0x12519d118252440000, 0x11e72cac0252440000, 0xc4b058d8252440000, 0xeeae58c0252440000, 0x12d1ac718252440000, 0x135133b18252440000, 0x1ab91d8c0252440000, 0xe50e8918252440000, 0xee91c740252440000, 0x1059ab818252440000, 0xc591ca18252440000, 0xf4b1cac0252440000, 0x15c12ca18252440000, 0x1656e5118252440000, 0x103b05718252440000, 0xc592b118252440000, 0x134145718252440000, 0x105703b18252440000, 0x19d91d8c0252440000, 0x18595c118252440000, 0x1a4a2d718252440000, 0x1a0b05718252440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 133], checked_leaf (checkRow_sound (codes := [0x1cb05843652440000, 0x1cd04a43652440000, 0x1a59a5203652440000, 0xe6ae5840652440000, 0x163944c43652440000, 0x14316580b652440000, 0xc5904a58652440000, 0xe6ae4a40652440000, 0xed1ab860652440000, 0x1a3b5ca40652440000, 0x16316b908652440000, 0x15e8eca40652440000, 0x1cba5203652440000, 0x1d945843652440000, 0x11ea25843652440000, 0x15d91d060652440000, 0xc4ac5860652440000, 0x143959160652440000, 0xf3145860652440000, 0xe6a2b860652440000, 0x19cae5840652440000, 0x103a19960652440000, 0x17661d860652440000, 0x103d45320652440000, 0x19cb5ca40652440000, 0x14395c108652440000, 0x19c765840652440000, 0x12b0e5808652440000, 0x1c959160652440000, 0x19ba2d860652440000, 0x12861d860652440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 134], checked_leaf (checkRow_sound (codes := [0xc4b2c058652440000, 0xc4d25058652440000, 0x16c126a58652440000, 0xee875700652440000, 0x19d92b840652440000, 0x118b23a08652440000, 0x1cb2c043652440000, 0x11eb1d840652440000, 0x2d9a805c652440000, 0x12b9a8303652440000, 0x1d82c644652440000, 0x118b2060d652440000, 0x175925058652440000, 0xc5925058652440000, 0x19d925640652440000, 0xc6b2b220652440000, 0x1a315d060652440000, 0x145905063652440000, 0x118b28843652440000, 0x1d928843652440000, 0x15c161b03652440000, 0x11ea2c318652440000, 0x1a3b2b300652440000, 0xc4a21b18652440000, 0x10562c660652440000, 0x1a5629ae0652440000, 0x1cd69803652440000, 0x19d944843652440000, 0x158b0480b652440000, 0x1a396b300652440000, 0xec12b108652440000, 0xe0161b03652440000, 0x2c768660652440000, 0x170720708652440000, 0xe0a21ae0652440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 137], checked_leaf (checkRow_sound (codes := [0xc595d118252440000, 0xdeb740e0252440000, 0xf47658c0252440000, 0x1a09ab118252440000, 0xdd825118252440000, 0xc4b45718252440000, 0x12eb058d8252440000, 0x120bab118252440000, 0x19c7658c0252440000, 0xdd12c118252440000, 0xe6764ac0252440000, 0xc59ac0d8252440000, 0x19c72cac0252440000, 0x144764a18252440000, 0x15c164a18252440000, 0x11ea2c718252440000, 0x19cae58c0252440000, 0xc582b918252440000, 0x176825718252440000, 0xc4d458d8252440000, 0x19c72d8c0252440000, 0x19eb2c118252440000, 0x19c7658c0252440000, 0x11b165818252440000, 0x2b968918252440000, 0x1a4a2d718252440000, 0xe8825718252440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 138], checked_leaf (checkRow_sound (codes := [0xc4af5118252440000, 0xc58ee118252440000, 0xe572ccc0252440000, 0xdd96ccc0252440000, 0xdd96e8c0252440000, 0xdc16e818252440000, 0xde9758c0252440000, 0x12e8e8b18252440000, 0x118958b18252440000, 0xe08e8b18252440000, 0xd896cb18252440000, 0x12c6e8b18252440000, 0xc582e8d8252440000, 0x105958b18252440000, 0x144760b18252440000, 0x15c160b18252440000, 0x15ca23b18252440000, 0x19b9758c0252440000, 0xc4a23b18252440000, 0x103a1cb18252440000, 0x19d82cb18252440000, 0xc4a358d8252440000, 0x1058e8b18252440000, 0x19d804b18252440000, 0x15b9758c0252440000, 0x11b175118252440000, 0x23760b18252440000, 0x19bb20b18252440000, 0x1a3d44b18252440000, 0x118a1cb18252440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 0) [row500, row501, row502, row503, row504] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 1) [row499, row505, row508, row510] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262, 131], checked_leaf (checkRow_sound (codes := [0x1058ad21885a440000, 0x13512d30345a440000, 0x12d92960345a440000, 0x1a0b1b30545a440000, 0x16889b844a5a440000, 0x1ac95b44085a440000, 0x2d8a4203a5a440000, 0x24b5a20385a440000, 0x12d93520345a440000, 0x1a0a2c70345a440000, 0x17497068385a440000, 0x144b1b22045a440000, 0x19d16046065a440000, 0x1ac91b440a5a440000, 0x12d01b32045a440000, 0x185b746e045a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262, 133], checked_leaf (checkRow_sound (codes := [0x12d0a035885a440000, 0x13512d28385a440000, 0x2d0296a385a440000, 0x1a0b1b28585a440000, 0x34a282d385a440000, 0x125a1505885a440000, 0x12d01a36085a440000, 0x12d19a36085a440000, 0x11d1322e885a440000, 0x1a0a2c68385a440000, 0x11da2b85085a440000, 0x11ea206a885a440000, 0x12ea22c4385a440000, 0x1a6a14a4385a440000, 0x160a1b28485a440000, 0xeca2045885a440000, 0x12d01b2a085a440000, 0xe5a0295885a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 0) [row495, row496] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 131], checked_leaf (checkRow_sound (codes := [0x105342b2065a440000, 0x11dd6284065a440000, 0x13595304385a440000, 0x118c2a22565a440000, 0x118bac08865a440000, 0xe62aeb0065a440000, 0x2588564385a440000, 0xe0d4046c65a440000, 0xe0b4540c65a440000, 0x126011a438da440000, 0xe5d6204465a440000, 0xe022cc8565a440000, 0xe0a2a06565a440000, 0x144ac466045a440000, 0x19cb1530065a440000, 0x1849530c885a440000, 0x1a3b6444065a440000, 0x1a3b6440865a440000, 0x24b510c88da440000, 0xe5014a6065a440000, 0x16302c46065a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 133], checked_leaf (checkRow_sound (codes := [0x105942b1825a440000, 0x1a0ae468525a440000, 0x12d92b08325a440000, 0x130b1d0d025a440000, 0x16c8f270025a440000, 0x128b2509825a440000, 0x164b44c8325a440000, 0x2594468325a440000, 0x25b0461325a440000, 0x164b290832da440000, 0x130b64a8325a440000, 0x1a0b2501325a440000, 0x1ac97210325a440000, 0x1449510c42da440000, 0x136162b0325a440000, 0x25b130c425a440000, 0xed9320c425a440000, 0x144ac46a025a440000, 0x1ac8ec68025a440000, 0xc496a11825a440000, 0x1ab0158e025a440000, 0x1ad91c0c225a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 134], checked_leaf (checkRow_sound (codes := [0x1350298a02da440000, 0x11d1318a82da440000, 0x15c105aa02da440000, 0x11da2c3102da440000, 0x11eb05aa02da440000, 0x19d8285602da440000, 0x12e919a802da440000, 0x144b590a02da440000, 0x105b296102da440000, 0x16599a3002da440000, 0x1351182a02da440000, 0x13502c8832da440000, 0x2cb210832da440000, 0x25b202132da440000, 0x1a59705032da440000, 0x1581153602da440000, 0x105a117202da440000, 0x1438153602da440000, 0x143c2c4602da440000, 0x12b0254602da440000, 0x12d0198a02da440000, 0x11dba0aa02da440000, 0x1758027602da440000, 0x1ad91c2802da440000, 0x1a5b1d0a02da440000, 0x33bacaa02da440000, 0x163b308422da440000, 0x143b048422da440000, 0x1a3145aa02da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 137], checked_leaf (checkRow_sound (codes := [0x105942318a5a440000, 0x11dd622c085a440000, 0x13014385385a440000, 0x1300eac2525a440000, 0x128b2568325a440000, 0xe6a8d8c031a440000, 0x16016065385a440000, 0x1a097550325a440000, 0x20b2c4c325a440000, 0x174d5030331a440000, 0x1a5ba204385a440000, 0x1a506e88385a440000, 0xe502aa6065a440000, 0x144ac42a065a440000, 0x19cb158c025a440000, 0x12ca026e025a440000, 0x1a3b644c025a440000, 0x1641584e025a440000, 0x1a50438c285a440000, 0xe5004a6265a440000, 0x16302c4e025a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 138], checked_leaf (checkRow_sound (codes := [0x13595030365a440000, 0x13014485365a440000, 0x1201ac40b65a440000, 0x128b2544365a440000, 0x1a4b503032da440000, 0x16014465465a440000, 0x203ac42c65a440000, 0x20a754c465a440000, 0x1449506442da440000, 0x25b1064465a440000, 0xe506c52865a440000, 0x16402c4c865a440000, 0x104b5070865a440000, 0x134202ae02da440000, 0x24b507082da440000, 0x1a4042ae065a440000, 0x1a504470265a440000, 0x16401c0caa5a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 0) [row489, row490, row491, row492, row493] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 131], checked_leaf (checkRow_sound (codes := [0x185a64a1845a440000, 0x25ac330445a440000, 0x16595460325a440000, 0x19da4570445a440000, 0x15c543d0425a440000, 0x17416550325a440000, 0x16592b20345a440000, 0x175ac330445a440000, 0x2d50570325a440000, 0x174a244c325a440000, 0x10566562045a440000, 0xc5b1522065a440000, 0x1ac664ac045a440000, 0x1668eb42025a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 134], checked_leaf (checkRow_sound (codes := [0x185a6509885a440000, 0x105ad90a085a440000, 0x19da6b0a085a440000, 0x160a6c61085a440000, 0x17416a84385a440000, 0x158aac60885a440000, 0x25b910c485a440000, 0x25ae908385a440000, 0x19dae908485a440000, 0x145a8306385a440000, 0x120ac161585a440000, 0x15ca1e44485a440000, 0x160b5080b85a440000, 0x1a54e306885a440000, 0x10556b06085a440000, 0x144adc21085a440000, 0x144b6221885a440000, 0x174a2264385a440000, 0x1a5a6c08385a440000, 0x1451590a385a440000, 0x2dad404385a440000, 0x2cb5881385a440000, 0x130a1182b85a440000, 0x106a5580385a440000, 0x26aa822385a440000, 0x34b5420385a440000, 0x130a81a2385a440000, 0x17694150385a440000, 0x10566b0a085a440000, 0x1ac66568085a440000, 0x144ae260885a440000, 0x25ad908485a440000, 0x25a1968485a440000, 0x160a1360c85a440000, 0x23b6221885a440000, 0x12eada06885a440000, 0x103a11a1c85a440000, 0x1ab9418c285a440000, 0x2b94188385a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 138], checked_leaf (checkRow_sound (codes := [0x185b2509825a440000, 0x25a1988465a440000, 0x19da2b88425a440000, 0x160b2c61025a440000, 0x17412a98325a440000, 0x19892274525a440000, 0x2572b08425a440000, 0x165aa084365a440000, 0x144ac461425a440000, 0x15ca1c58425a440000, 0x15896354425a440000, 0x1a5b2c08325a440000, 0x16595888325a440000, 0x144a1c81325a440000, 0x130a1482b25a440000, 0x2896350325a440000, 0x106b1580325a440000, 0x106aa830385a440000, 0x34aa0b0325a440000, 0x17694450325a440000, 0x10572b0a025a440000, 0x1a572c68025a440000, 0x1a514266065a440000, 0x105b186a025a440000, 0x12c01566065a440000, 0x23b10b1825a440000, 0x1a4ad0ae025a440000, 0x1ab9448c225a440000, 0x2b94488325a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 140], checked_leaf (checkRow_sound (codes := [0x18436c09885a440000, 0x18275d06085a440000, 0x19c223a8585a440000, 0x12836561085a440000, 0x15856c60885a440000, 0x15856c64485a440000, 0x1aa76b06085a440000, 0x2a823a4385a440000, 0x14575c21085a440000, 0x14596221885a440000, 0x30b2264385a440000, 0x146354a0385a440000, 0x3595520385a440000, 0x35623a4485a440000, 0x14576260885a440000, 0x185ae264485a440000, 0x2396a21885a440000, 0x1a58da06885a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 0) [row484, row485, row486, row487] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 1) [row483, row488, row494, row497] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261, 131], checked_leaf (checkRow_sound (codes := [0x105b088d845a440000, 0x1056684e031a440000, 0xe1d4c8c055a440000, 0xe5ce1440b1a440000, 0x12076911845a440000, 0xe69694c085a440000, 0x1a50e064851a440000, 0x1638f144095a440000, 0x1658452c351a440000, 0x165b0105851a440000, 0x163b043484da440000, 0x12d84565851a440000, 0x12d62105851a440000, 0x12c7452c851a440000, 0x16682904351a440000, 0x1650e104351a440000, 0x2cae180345a440000, 0x160ae504351a440000, 0x166a6604351a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 0) [row481] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262, 133], checked_leaf (checkRow_sound (codes := [0x1581652a065a440000, 0x158b052a065a440000, 0xe5d2c28065a440000, 0xeeb2428065a440000, 0xe89b50a065a440000, 0xf516405065a440000, 0x1abb00aa065a440000, 0x185b5422065a440000, 0x135d402a065a440000, 0x163d0035065a440000, 0x163b4046065a440000, 0x17396444065a440000, 0x185b742a065a440000, 0x1758282a065a440000, 0x12b94046065a440000, 0x185d2c2a065a440000, 0x1ad82c2a065a440000, 0x183d2ab6065a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 0) [row479] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 133], checked_leaf (checkRow_sound (codes := [0x13580ea9885a440000, 0x11d7a154085a440000, 0x12b429720a5a440000, 0x1287416a085a440000, 0x133a45aa065a440000, 0x12b0e885085a440000, 0x11d8f1500a5a440000, 0x12e0e068885a440000, 0x16584568385a440000, 0x165b0109885a440000, 0x1653050d085a440000, 0x165d0274885a440000, 0x1666a51488da440000, 0x12d8452988da440000, 0x12d62109885a440000, 0x12c74568885a440000, 0x12c6450888da440000, 0x1646290d085a440000, 0x164a46a8385a440000, 0x14436008b8da440000, 0x1647452888da440000, 0x24769a8385a440000, 0x174a6508385a440000, 0x1640e808b85a440000, 0x2c66ca888da440000, 0x1640e90c285a440000, 0x164a180ca85a440000, 0x1640ed0888da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 134], checked_leaf (checkRow_sound (codes := [0x15da266a025a440000, 0x12cce3a8025a440000, 0x1a016589825a440000, 0x1287438a025a440000, 0x1337688a025a440000, 0x11d15891025a440000, 0x2596308325a440000, 0x165b0089825a440000, 0x166b0071025a440000, 0x16550095825a440000, 0x2b9a44c525a440000, 0x1059610982da440000, 0x12d62089825a440000, 0x12ba202a02da440000, 0x1ab8e4a8025a440000, 0x12b9404e025a440000, 0x174100b1325a440000, 0x3592c54325a440000, 0x15c1606a025a440000, 0x15ca2089825a440000, 0x25d62d0325a440000, 0x15cb0401a25a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 137], checked_leaf (checkRow_sound (codes := [0x16584588365a440000, 0x16530511065a440000, 0x165d0294865a440000, 0x160b410a365a440000, 0x12d8458982da440000, 0x12c60c0a865a440000, 0x12c74588865a440000, 0x12cac10a065a440000, 0x16462911065a440000, 0x15ca44aa065a440000, 0x1647410a065a440000, 0x1640cc0a82da440000, 0x1647458882da440000, 0x164a190a02da440000, 0x15c16908465a440000, 0x1740e808c65a440000, 0x1640e910265a440000, 0x164a1810a65a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 0) [row475, row476, row477] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 131], checked_leaf (checkRow_sound (codes := [0x103a4572045a440000, 0xe6a6474045a440000, 0x1a573330045a440000, 0x120b488584da440000, 0x126b4a6408da440000, 0x126aa8858c5a440000, 0x16398a3408da440000, 0x1a31489084da440000, 0x12e72a70025a440000, 0x1257a911845a440000, 0x106b0271825a440000, 0x10574272025a440000, 0x133b6270025a440000, 0x1056ac0e025a440000, 0x11d084ae025a440000, 0x12ca2b31845a440000, 0x12d1083184da440000, 0x12c0602e84da440000, 0x12ca11708ada440000, 0x12ca7055885a440000, 0x164068b0345a440000, 0x166728b0325a440000, 0x2c74c04351a440000, 0x165ca0303a5a440000, 0x16096102b45a440000, 0x1742608e84da440000, 0x1748687084da440000, 0x160a640434da440000, 0x16414030b4da440000, 0x15cb0899845a440000, 0x14476064445a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 133], checked_leaf (checkRow_sound (codes := [0x103a456a085a440000, 0xe6a64680a5a440000, 0x1a573328085a440000, 0x120b488982da440000, 0x126b4a7002da440000, 0xe50e0a5085a440000, 0x16398a300ada440000, 0x1a0ad40c885a440000, 0x12e72a64085a440000, 0x1257a909885a440000, 0x106b0265885a440000, 0x10574266085a440000, 0x133b6264085a440000, 0x104ae90d085a440000, 0x103a650888da440000, 0x11d084a6065a440000, 0x12ca2b29885a440000, 0x12d1082988da440000, 0x12ca117488da440000, 0x12c6284c885a440000, 0x164068a8385a440000, 0x166728a4385a440000, 0x2c74c08331a440000, 0x166aa034385a440000, 0x160ad400b85a440000, 0x14494065385a440000, 0x1645a8ac88da440000, 0x144b004cb85a440000, 0x164a704c88da440000, 0x160a640832da440000, 0x144a5500b8da440000, 0x16414028b8da440000, 0x2d66440871a440000, 0x158b2440865a440000, 0x144ae064285a440000, 0x1447605418da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 134], checked_leaf (checkRow_sound (codes := [0x130a198a02da440000, 0x12eb198802da440000, 0x166b198802da440000, 0x1660258982da440000, 0x1630252a02da440000, 0x1631603102da440000, 0x1ab128aa02da440000, 0x1ab8055602da440000, 0x130b198a82da440000, 0x158985aa02da440000, 0x1a8959aa02da440000, 0x128a198a02da440000, 0x133b442a02da440000, 0x1631443102da440000, 0x1ae1157602da440000, 0x12d1018982da440000, 0x1351016a02da440000, 0x1ab9252802da440000, 0x10396a2202da440000, 0x1ad821aa02da440000, 0x1351698a02da440000, 0x133b28aa02da440000, 0x12b815d602da440000, 0x12d1017102da440000, 0x1a456b3002da440000, 0x12d4033602da440000, 0x2cb296a02da440000, 0x2c96a2202da440000, 0x1a5b432a02da440000, 0x128154b032da440000, 0x2c750a602da440000, 0x128750a602da440000, 0x2576c8422da440000, 0x128625aa02da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 137], checked_leaf (checkRow_sound (codes := [0x103a458a065a440000, 0x164c2e89825a440000, 0x1a573388025a440000, 0x1a3b456a025a440000, 0xe56a036035a440000, 0xe50e0b1025a440000, 0x16398ab002da440000, 0x1231690a02da440000, 0x12ca2b89825a440000, 0x12c0602a86da440000, 0x12ca119486da440000, 0x12ca084606da440000, 0x166160a8325a440000, 0x16672888325a440000, 0x10466d88335a440000, 0x165ca094325a440000, 0x160ad0a2325a440000, 0x14494071325a440000, 0x1745609486da440000, 0x164428ae025a440000, 0x1742608a86da440000, 0x164a705086da440000, 0x1748485286da440000, 0x118a6550875a440000, 0x144a50a0c6da440000, 0x14476068425a440000, 0x144ae070225a440000, 0x144b305416da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 138], checked_leaf (checkRow_sound (codes := [0x14561cca025a440000, 0xed8332a035a440000, 0xf6b606a025a440000, 0x166b232802da440000, 0xe0b606a025a440000, 0x16076071025a440000, 0xe0d6089825a440000, 0x1256054e025a440000, 0x135723c8025a440000, 0x13572889825a440000, 0x12e123a9825a440000, 0x135c19aa02da440000, 0x134b44a9825a440000, 0x12c0c475025a440000, 0x1439684e025a440000, 0x12c1506602da440000, 0x103b2b0a025a440000, 0x174104a9825a440000, 0x1a572c68025a440000, 0x12ca022e02da440000, 0x16414588325a440000, 0x2572888325a440000, 0x1609600ab25a440000, 0x144ad494325a440000, 0x1641417102da440000, 0x1705656442da440000, 0x140b222c42da440000, 0x198b2868425a440000, 0x16019494325a440000, 0x140b148432da440000, 0x15cb8276025a440000, 0x15892509825a440000, 0x160d1594325a440000, 0x15ca0411a25a440000, 0x15882c89825a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 140], checked_leaf (checkRow_sound (codes := [0x105a198a065a440000, 0x1669538402da440000, 0x125c688982da440000, 0x1669538402da440000, 0x1605286602da440000, 0x120a687102da440000, 0xe0b2850865a440000, 0x1261484e02da440000, 0x12e95384065a440000, 0x125d4889865a440000, 0x105a1386065a440000, 0x135b1384065a440000, 0x10556066065a440000, 0x104b4871065a440000, 0x103b285082da440000, 0x1341414e065a440000, 0x12e9458582da440000, 0x12e3038a865a440000, 0x12cb8270865a440000, 0x12e84272865a440000, 0x16694584365a440000, 0x2ca6028371a440000, 0x160aa010b65a440000, 0x160a8506365a440000, 0x1743046a82da440000, 0x164b827082da440000, 0x1748428e82da440000, 0x1603602838da440000, 0x144aa810b2da440000, 0x1640850632da440000, 0x2d7220c831a440000, 0x158b220c885a440000, 0x144a850cc2da440000, 0x144aa00cc65a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 145], checked_leaf (checkRow_sound (codes := [0x12e72a84065a440000, 0x106b0285865a440000, 0x10574286065a440000, 0x133b6284065a440000, 0x1056ac06065a440000, 0x104ae911065a440000, 0x133142a6065a440000, 0x1331682a065a440000, 0x12ca2989865a440000, 0x12d1088982da440000, 0x12c0606a82da440000, 0x12ca139482da440000, 0x12ca70518a5a440000, 0x12c62850865a440000, 0x12ca084e02da440000, 0x14494031365a440000, 0x144b0050b65a440000, 0x164428a6065a440000, 0x1742606a88da440000, 0x1748686888da440000, 0x1748484e88da440000, 0x24b4d8832da440000, 0x16414088b2da440000, 0x164a102232da440000, 0x15cb08898c5a440000, 0x2c76550865a440000, 0x14476028465a440000, 0x144ad400c65a440000, 0x144ae030265a440000, 0x14472102a65a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 146], checked_leaf (checkRow_sound (codes := [0x126b19a802da440000, 0x125d133402da440000, 0x120b442982da440000, 0x163a163602da440000, 0x16b0252a02da440000, 0x1261446502da440000, 0x166899b002da440000, 0x1a31448882da440000, 0x16b8054602da440000, 0x1741506602da440000, 0x15eb602a02da440000, 0x102a1d3202da440000, 0x145c1c2a02da440000, 0x14635caa02da440000, 0x103360aa02da440000, 0x1439608502da440000, 0x103d652a02da440000, 0x104a557602da440000, 0x146a232a02da440000, 0x10522b8a02da440000, 0x103d6c2a02da440000, 0x146aa33602da440000, 0x1439608882da440000, 0x103950a602da440000, 0x104a55ae02da440000, 0x174b046502da440000, 0x1a5543a602da440000, 0x1a456b0602da440000, 0x1ac3686a02da440000, 0x166b230882da440000, 0x1a4a6a0e02da440000, 0x1283288832da440000, 0x1ac8a83032da440000, 0x2c855b032da440000, 0x12872c0882da440000, 0x12876a0602da440000, 0x257652a02da440000, 0x130655d602da440000, 0x1057058422da440000, 0x16076080a2da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 0) [row466, row467, row468, row469, row470, row471, row472, row473] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 133], checked_leaf (checkRow_sound (codes := [0x105b0869831a440000, 0x10566866089a440000, 0xe1d4c680b1a440000, 0xe5ce134089a440000, 0xe696970029a440000, 0xe50e034889a440000, 0x1638f1300a9a440000, 0x1a0a5a8088da440000, 0x16584174389a440000, 0x1653050c889a440000, 0x163b01a8871a440000, 0x1666a50c895a440000, 0x12d84335889a440000, 0x12cac174889a440000, 0x12c6450c889a440000, 0x2d70c80869a440000, 0x1640ed0c889a440000, 0x144ae40c1a9a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 134], checked_leaf (checkRow_sound (codes := [0x174b01a9831a440000, 0x128ac18a02da440000, 0xe5b016b031a440000, 0x1647a1a802da440000, 0xe616c09831a440000, 0x1abb00ae029a440000, 0x2594b08331a440000, 0x14692c34329a440000, 0x16550035831a440000, 0x2b9a42c529a440000, 0x10595909831a440000, 0x12ba2029831a440000, 0x133ae528031a440000, 0x12b9402e029a440000, 0x3562590329a440000, 0x158c2591829a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 145], checked_leaf (checkRow_sound (codes := [0x12ec2195829a440000, 0x11d7a194029a440000, 0x12b429b202da440000, 0x1052e886069a440000, 0x12e645aa02da440000, 0x11d8f1b0029a440000, 0x12b0e094829a440000, 0x12c0ea0602da440000, 0x166843a8331a440000, 0x165d0394829a440000, 0x16550115831a440000, 0x1666a510875a440000, 0x160b410e329a440000, 0x12e841a9871a440000, 0x12ccc3b0829a440000, 0x12cb8c15829a440000, 0x12c64510869a440000, 0x12cac10e029a440000, 0x17484598329a440000, 0x14436010b69a440000, 0x1647410e029a440000, 0x164cc1b0869a440000, 0x16460d10869a440000, 0x164a1906069a440000, 0x15cba115829a440000, 0x2c66cb0869a440000, 0x15c12911829a440000, 0x1640ed10869a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 148], checked_leaf (checkRow_sound (codes := [0x10534386069a440000, 0xe6a63a8031a440000, 0x1a57318802da440000, 0xe6b4b30089a440000, 0x163989b0069a440000, 0x1a314888871a440000, 0x1a0ad41082da440000, 0xe61650c889a440000, 0x12e72b84029a440000, 0x106b0385829a440000, 0x10574386029a440000, 0x133b6384029a440000, 0x103a6510869a440000, 0x11d08566031a440000, 0x1331682e029a440000, 0x12ca1989835a440000, 0x12ca0b94869a440000, 0x12ca70b1829a440000, 0x12c62870829a440000, 0x12ca082e069a440000, 0x17456074871a440000, 0x144b0070b29a440000, 0x164a0876029a440000, 0x164a7070869a440000, 0x1748688886da440000, 0x1748488e869a440000, 0x2d6640c889a440000, 0x15cb08c9831a440000, 0x158b240c829a440000, 0x144760b0169a440000, 0x16462882969a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 0) [row461, row462, row463, row464] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 131], checked_leaf (checkRow_sound (codes := [0x1053427202da440000, 0x12626d7004da440000, 0x16e021a604da440000, 0x160a8c660ada440000, 0x1a0b62708cda440000, 0x125d88a888da440000, 0x12d0606604da440000, 0x12c0684c88da440000, 0x104b516088da440000, 0x13426d4c08da440000, 0x144a446604da440000, 0x14692c3484da440000, 0x14690c6684da440000, 0x14694c1084da440000, 0x1640a8ac88da440000, 0x144aa08c1ada440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 133], checked_leaf (checkRow_sound (codes := [0x1458456a02da440000, 0x164c6c6802da440000, 0x16e021aa02da440000, 0x17094c0d02da440000, 0x16600c6a02da440000, 0x16c98a7002da440000, 0x16e801aa02da440000, 0x12d0606a02da440000, 0x185b746a02da440000, 0x1758284e02da440000, 0x144a446a02da440000, 0x144b4c6a02da440000, 0x14690c6a82da440000, 0x135c11b602da440000, 0x135108ac22da440000, 0x12e1704e02da440000, 0x1a0b744e02da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 134], checked_leaf (checkRow_sound (codes := [0x1351698a02da440000, 0x1a5d119402da440000, 0x176025aa02da440000, 0x1b4a253102da440000, 0x1b0aa5ba02da440000, 0x1b58055602da440000, 0x174141aa02da440000, 0x1661452a02da440000, 0x1759223402da440000, 0x1758023602da440000, 0x1ac161aa02da440000, 0x135b30aa02da440000, 0x12ec15d602da440000, 0x1709a58422da440000, 0x1a0d45aa02da440000, 0x136165aa02da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 145], checked_leaf (checkRow_sound (codes := [0x126a623406da440000, 0x101b428606da440000, 0x1849690506da440000, 0x134b4a3006da440000, 0x1740258882da440000, 0x1343682a06da440000, 0x12d0602a06da440000, 0x104b531082da440000, 0x1aca645402da440000, 0x1443644086da440000, 0x12ca084e02da440000, 0x164a298886da440000, 0x1640685086da440000, 0x1641484606da440000, 0x3590c2a86da440000, 0x3592ca882da440000, 0x359959086da440000, 0x1641487022da440000, 0x16418070a2da440000, 0x164a0880a6da440000, 0x1640a8b086da440000, 0x1641685086da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 146], checked_leaf (checkRow_sound (codes := [0x164d632802da440000, 0x16e384aa02da440000, 0x1709606502da440000, 0x16c9933002da440000, 0x16c8355082da440000, 0x1a88685602da440000, 0x126a684e02da440000, 0x16e3a0aa02da440000, 0x144a2b2a02da440000, 0x105a607102da440000, 0x146328aa02da440000, 0x1350232a02da440000, 0x12c0454e02da440000, 0x144a232a02da440000, 0x1469232a82da440000, 0x1469608882da440000, 0x135c15a602da440000, 0x104a55ae02da440000, 0x1acb2c2802da440000, 0x12d1046882da440000, 0x1641426602da440000, 0x2c328aa02da440000, 0x25b632a02da440000, 0x24a55ae02da440000, 0x160a658c22da440000, 0x359256422da440000, 0x164a040ca2da440000, 0x130a2c2a02da440000, 0x1a0a45aa02da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 148], checked_leaf (checkRow_sound (codes := [0x106a138602da440000, 0x1b5a138602da440000, 0x1a814caa02da440000, 0x160b087102da440000, 0x1acb138402da440000, 0x1a8948aa02da440000, 0x1a0b605082da440000, 0x1250294e02da440000, 0x125c138682da440000, 0x1acd48aa02da440000, 0x105a138602da440000, 0x144b087102da440000, 0x1469485602da440000, 0x1a5153a602da440000, 0x134b414e02da440000, 0x10532b0a02da440000, 0x1ac3256802da440000, 0x144b226082da440000, 0x1341426602da440000, 0x105a2b8602da440000, 0x1359698802da440000, 0x105948aa02da440000, 0x104aa8b082da440000, 0x104aa9ae02da440000, 0x2e96a2202da440000, 0x1ad9426602da440000, 0x24b6a6602da440000, 0x2d888d602da440000, 0x25563a602da440000, 0x24aa9ae02da440000, 0x144b033022da440000, 0x2d90d8c22da440000, 0x1a51623602da440000, 0x130b0daa02da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 161], checked_leaf (checkRow_sound (codes := [0x1053438604da440000, 0x16632b8404da440000, 0x160b8b3604da440000, 0x120dabb084da440000, 0x120b8d1084da440000, 0x1a036c1084da440000, 0x1203752e04da440000, 0x12c0687084da440000, 0x104b4b1084da440000, 0x1aca643404da440000, 0x1443646084da440000, 0x12ca082e04da440000, 0x1641a87084da440000, 0x1641687084da440000, 0x144ba07414da440000, 0x164c068294da440000, 0x144b207414da440000, 0x164c288294da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 162], checked_leaf (checkRow_sound (codes := [0x169d84a604da440000, 0x170b21d484da440000, 0x1683a3a604da440000, 0x1688609484da440000, 0x1683209484da440000, 0x170d258c84da440000, 0x146b21d484da440000, 0x1453a3a604da440000, 0x1458609484da440000, 0x1453209484da440000, 0x146d258c84da440000, 0x160b207484da440000, 0x160b207484da440000, 0x2d9207414da440000, 0x1768048294da440000, 0x2d9207414da440000, 0x1768048294da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 0) [row452, row453, row454, row455, row456, row457, row458, row459] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 134], checked_leaf (checkRow_sound (codes := [0x14514b0a331a440000, 0x144529a1831a440000, 0x146a2161331a440000, 0x144b4a64391a440000, 0x14452d21831a440000, 0x144b42c0b91a440000, 0x143b4b0a031a440000, 0x14476109831a440000, 0x146861a98b1a440000, 0x14474d68891a440000, 0x146b2235831a440000, 0x144a5a60891a440000, 0x146c6e29891a440000, 0x14398b2a0b1a440000, 0x143af1a8891a440000, 0x143c628c8b1a440000, 0x160a72843b1a440000, 0x15895ca4231a440000, 0x16062d08b91a440000, 0x158a0c298b1a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 148], checked_leaf (checkRow_sound (codes := [0x14534b0a071a440000, 0x144b0909871a440000, 0x146329a9891a440000, 0x14694b08871a440000, 0x14690b2a871a440000, 0x144ae260831a440000, 0x146ae274891a440000, 0x1463432a071a440000, 0x145c432a071a440000, 0x14626baa071a440000, 0x146a8b36071a440000, 0x14394c08871a440000, 0x143b140c831a440000, 0x146b14ac871a440000, 0x1589402d431a440000, 0x158c6aac431a440000, 0x158b020cc31a440000, 0x14052d64331a440000, 0x158a0968491a440000, 0x1581aa2c431a440000, 0x158a0829c91a440000, 0x1580422ec91a440000, 0x160a6028371a440000, 0x16019194331a440000, 0x160a082a371a440000, 0x16005182b71a440000, 0x158b8a74431a440000, 0x15892a05831a440000, 0x158b220c831a440000, 0x160b94a4331a440000, 0x1607432a031a440000, 0x1588d400d31a440000, 0x160ac322231a440000, 0x158b2101a31a440000, 0x158a322e031a440000, 0x15882989831a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 164], checked_leaf (checkRow_sound (codes := [0x143b0909891a440000, 0x144a6568871a440000, 0x14494b08871a440000, 0x14690a358b1a440000, 0x14436260871a440000, 0x146ce274891a440000, 0x144a432a071a440000, 0x143b6168891a440000, 0x14668b360b1a440000, 0x14374c08891a440000, 0x1433540c891a440000, 0x146d14ac871a440000, 0x1409ab20a71a440000, 0x160a4cac271a440000, 0x160aa074871a440000, 0x160b1074871a440000, 0x160a0a36071a440000, 0x158ac4a8891a440000, 0x158c552e891a440000, 0x158c51b5891a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 0) [row448, row449, row450] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 1) [row447, row451, row460, row465, row474, row478, row480] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 265], checked_leaf (checkRow_sound (codes := [0x2b03a685206ca440000, 0x2941d605606ca440000, 0x3529ca5b006ca440001, 0x2bb3a685206ca440000, 0x2b35a6c5006ca440000, 0x657036a8206ca440000, 0x2ba566c5006ca440000, 0x2d71ba21606ca440000, 0x5563c549406ca440000, 0x45415758206ca440000, 0x2d85a6a8206ca440000, 0x5566c548286ca440000, 0x2b656748806ca440000, 0x2d29d42b206ca440000, 0x292ed42d606ca440000, 0x4541ca89606ca440000, 0x6533205b206ca440000, 0x3546c759606ca440001, 0x4534642b286ca440000, 0x45740b5d606ca440000, 0x64353a5d606ca440000, 0x29a466c0a86ca440000, 0x2da8865aa06ca440000, 0x65a0a6a9606ca440000, 0x2b660c58a06ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 273], checked_leaf (checkRow_sound (codes := [0x3559b1ad408ca440006, 0x2d41b1aa188ca440000, 0x55462d46288ca440000, 0x2d462daa208ca440000, 0x55442d47a88ca440000, 0x2d4466c6a88ca440000, 0x45598b5ac08ca440001, 0x65418a8d588ca440000, 0x2b463204e88ca440000, 0x2b433264e88ca440000, 0x6546322a188ca440000, 0x6543862ae88ca440000, 0x2d59d42ae08ca440000, 0x5561c841588ca440000, 0x2d7315a1608ca440000, 0x65748851588ca440000, 0x55462c662c8ca440000, 0x2b466456848ca440000, 0x55443b01638ca440000, 0x55468621438ca440000, 0x2b446456848ca440000, 0x55438621438ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 0) [row444, row445] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 273], checked_leaf (checkRow_sound (codes := [0x2b4385d42070a440000, 0x2cc1baa8206ca440000, 0x2d59d62a206ca440000, 0x555cc6394068a440000, 0x551ea6394068a440000, 0x2d18a62a206ca440000, 0x2b9d8658806ca440000, 0x2d29d6a10370a440000, 0x2d01b2a8286ca440000, 0x542b360b0368a440000, 0x453336bb0068a440000, 0x2d2e66a10370a440000, 0x2b7564588370a440000, 0x5519d63b0068a440001, 0x2b017a851870a440000, 0x652b3688e068a440000, 0x2b3566b50070a440000, 0x2b3506851870a440000, 0x6599b0316068a440000, 0x2da612a11874a440000, 0x2b1dd430a070a440000, 0x2dac76a10370a440000, 0x552e65cb0068a440000, 0x45a4a05b1868a440000, 0x542e658b2068a440000, 0x55a0a60b1868a440000, 0x2ba50e30a074a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274], checked_leaf (checkRow_sound (codes := [0x5503a4572068a440000, 0x64c19458e068a440000, 0x6599945ce068a440000, 0x655b86516068a440000, 0x655886511868a440000, 0x559d86394068a440000, 0x6518a650e068a440000, 0x55199a0ae868a440000, 0x551dc658c068a440000, 0x55018f581868a440000, 0x55283a615868a440000, 0x552ec6511868a440000, 0x55356658c068a440000, 0x5574064a1868a440000, 0x45599ad8c068a440001, 0x652ba6c10368a440000, 0x656112d10368a440000, 0x656032502b68a440000, 0x652e66890368a440000, 0x557466510368a440000, 0x5561c2095868a440000, 0x555e1ac0e068a440000, 0x6574828b1868a440000, 0x6501b03b1868a440000, 0x4533a6bb0068a440000, 0x4503a750e068a440000, 0x6566163b0368a440000, 0x652e6688c468a440000, 0x5583a60ac468a440000, 0x55a3a6510368a440000, 0x552e0c58e068a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276], checked_leaf (checkRow_sound (codes := [0x54c4b1d81828a440000, 0x54c4d1ca1828a440000, 0x3534b33a1828a440000, 0x451e95c74028a440000, 0x453395c62828a440000, 0x452519d11828a440000, 0x351e72cac028a440000, 0x54c4b058d828a440000, 0x54eeae58c028a440001, 0x652d1ac71828a440001, 0x4535133b1828a440001, 0x55ab91d8c028a440000, 0x64e50e891828a440000, 0x54ee91c74028a440000, 0x35059ab81828a440000, 0x54c591ca1828a440000, 0x54f4b1cac028a440000, 0x355c12ca1828a440000, 0x65656e511828a440000, 0x6503b0571828a440000, 0x64c592b11828a440000, 0x453414571828a440000, 0x6505703b1828a440000, 0x559d91d8c028a440000, 0x658595c11828a440000, 0x45a4a2d71828a440000, 0x55a0b0571828a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 289], checked_leaf (checkRow_sound (codes := [0x44252e8b0368a440000, 0x657197510368a440000, 0x5559cf0b0468a440000, 0x6506a6cb0368a440000, 0x359887582868a440000, 0x555e863b0068a440000, 0x4505668b1868a440000, 0x654195896068a440000, 0x5519d63b0068a440001, 0x555c060b1868a440000, 0x559ca63b0068a440000, 0x651d0650e068a440000, 0x54e513511868a440000, 0x451dcc516068a440000, 0x6433965b0368a440000, 0x64f0b25b1868a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 0) [row439, row440, row441, row442] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 274], checked_leaf (checkRow_sound (codes := [0x2305342b202da440000, 0x2b1dd628402da440000, 0x65359530432e2440000, 0x2918c2a2252da440000, 0x2918bac0882da440000, 0x45262ad7006ca440000, 0x54258856432e2440000, 0x28e0d4046c2da440000, 0x28e0b4540c2da440000, 0x6526011a436e2440000, 0x2ae5d620442da440000, 0x22e022cc852da440000, 0x28e0a2a0652da440000, 0x653102d7206ca440000, 0x559cb153002da440000, 0x65849530c82e2440000, 0x2ba3b644402da440000, 0x2ba3b644082da440000, 0x6424b510c86e2440000, 0x54e5014a602da440000, 0x2b6302c4602da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290], checked_leaf (checkRow_sound (codes := [0x35641483584e2440000, 0x44243447434ca440000, 0x4521ced7004ca440000, 0x5544a450cb4e2440000, 0x356c9817484e2440000, 0x15748ed0c84e2440000, 0x3560b083034ea440000, 0x6520c0ba434e2440000, 0x556c01834b4e2440000, 0x35749483434e2440000, 0x654494b00b4e2440000, 0x559cb053084da440000, 0x559cb0d3004da440000, 0x658494b0c84e2440000, 0x15288ed0c84e2440000, 0x142d8e40c14ea440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 0) [row436, row437] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 1) [row435, row438, row443] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 259], checked_leaf (checkRow_sound (codes := [0x2b03d6832068a440000, 0x28c49a835868a440000, 0x2b359a831868a440000, 0x2aee8e584068a440000, 0x2b5c7a530068a440000, 0x299c725a4068a440000, 0x2918766a0868a440000, 0x2cebd6522068a440000, 0x2cc496521868a440000, 0x2d8376522068a440000, 0x2af476c84068a440000, 0x2b630ec80868a440000, 0x2baeba085868a440000, 0x2ac5ba085868a440000, 0x2ac6ae886068a440000, 0x2af5aec84068a440000, 0x22c667582068a440000, 0x2aee62886068a440000, 0x2d1db0584368a440000, 0x2d1db0530368a440000, 0x2b581ac80b68a440000, 0x2ae5d4484368a440000, 0x2ba376c84068a440000, 0x2aec62c10868a440000, 0x2b9bd6c06068a440000, 0x2933aec14868a440000, 0x2ae0ae886068a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 261], checked_leaf (checkRow_sound (codes := [0x2703b28b1828a440000, 0x2af5d448d828a440000, 0x2b6c9858d828a440000, 0x2b1e76c8c028a440000, 0x2b5e7688e028a440000, 0x2b9d72c8c028a440000, 0x2928764a1828a440000, 0x2d35b288d828a440000, 0x2ce5b288d828a440000, 0x2ce5b2871828a440000, 0x2baeba08d828a440000, 0x2ac5ba08d828a440000, 0x2b06b2871828a440000, 0x2af5aec8c028a440000, 0x2b2e82871828a440000, 0x2bae1668d828a440000, 0x2af5b638c028a440000, 0x2b05d4471828a440000, 0x2ac5d448d828a440000, 0x2b2d18471828a440000, 0x2d05b1d81828a440000, 0x2d05b1d81828a440000, 0x2b1ebab0e028a440000, 0x2ae5a2c81828a440000, 0x28e5d6419828a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 265], checked_leaf (checkRow_sound (codes := [0x2ac4d6871828a440000, 0x2ac5d608d828a440000, 0x2b2dd608d828a440000, 0x2b5e7688e028a440000, 0x2b1e76c8c028a440000, 0x2ba3aec8c028a440000, 0x292b164a1828a440000, 0x2cebd650e028a440000, 0x2cc5b2c0d828a440000, 0x2d05b2b11828a440000, 0x2af476c8c028a440000, 0x2b9d16481828a440000, 0x2af4b5c8c028a440000, 0x2b9cb5c8c028a440000, 0x2ac4d448d828a440000, 0x2b03b4471828a440000, 0x293682d71828a440000, 0x2b3514471828a440000, 0x2cc5b2561828a440000, 0x2d8496b81828a440000, 0x2ae3b6011828a440000, 0x2a25d5c81828a440000, 0x2b5b82c81828a440000, 0x2ba376c8c028a440000, 0x2b5ba2411828a440000, 0x2ba4d6b11828a440000, 0x2b18b2871828a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 0) [row431, row432, row433] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 265], checked_leaf (checkRow_sound (codes := [0x54c4d4571828a440000, 0x64c5b058d828a440000, 0x151bd2d8c028a440001, 0x656096b11828a440000, 0x559c7658c028a440000, 0x54dd16411828a440000, 0x55a59350d828a440000, 0x44e68ec0e828a440000, 0x54c59ac0d828a440000, 0x44f48ecac028a440000, 0x54f4764ac028a440000, 0x44e3164a1828a440000, 0x54f4ae58c028a440000, 0x551dd4471828a440000, 0x559cae58c028a440000, 0x54c594391828a440000, 0x5544d4391828a440000, 0x453582d71828a440000, 0x55449ab81828a440000, 0x54eb900b1828a440000, 0x64c59458d828a440000, 0x559cae58c028a440000, 0x54ebb0091828a440000, 0x642c76581828a440000, 0x551ba2581828a440000, 0x55acd0571828a440000, 0x54ec10571828a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 268], checked_leaf (checkRow_sound (codes := [0x52c4a3571828a440000, 0x62c582e8d828a440000, 0x63646e8b1828a440000, 0x6360958b1828a440000, 0x5328760b1828a440000, 0x532b160b1828a440000, 0x531d72ccc028a440000, 0x52c58ee11828a440000, 0x42eb96e8c028a440000, 0x42eb96e8c028a440000, 0x42e316e11828a440000, 0x32de9758c028a440001, 0x63668e8b1828a440000, 0x62c4958b1828a440000, 0x63038e8b1828a440000, 0x62c396cb1828a440000, 0x32f3b358c028a440000, 0x5318a23b1828a440000, 0x52e5a23b1828a440000, 0x52e501cb1828a440000, 0x336662cb1828a440000, 0x62c4af581828a440000, 0x32eb9758c028a440000, 0x42e317581828a440000, 0x52c4760b1828a440000, 0x539eb20b1828a440000, 0x622c8e8b1828a440000, 0x539b804b1828a440000, 0x539cb44b1828a440000, 0x52ec0c4b1828a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289], checked_leaf (checkRow_sound (codes := [0x550570531868a440000, 0x6506ac532068a440000, 0x4523ced30068a440001, 0x359caed30068a440000, 0x65608dd10868a440000, 0x55a8b1b06068a440000, 0x552515b06068a440000, 0x45acb6620368a440000, 0x65a3b4630368a440000, 0x54e6b1d30068a440000, 0x542c0e580b68a440000, 0x44288ed84368a440000, 0x54f4d5d30068a440001, 0x6503ac532068a440000, 0x62c4a6316068a440000, 0x64e6a2d31868a440000, 0x62f4a0d76068a440000, 0x455e95c34068a440000, 0x35ab72ca4068a440000, 0x5543d4466068a440000, 0x44ec104a5868a440000, 0x354395d90868a440000, 0x54c496621868a440000, 0x64c495d80868a440000, 0x34f472d84068a440000, 0x552c6c0a6068a440000, 0x642b95d22068a440000, 0x352b62d06068a440000, 0x54e4a1d06068a440000, 0x54ec10531868a440000, 0x532b10876068a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 521], checked_leaf (checkRow_sound (codes := [0x754c4d4571828a440020, 0x764c5b058d828a440020, 0x17151bd2d8c028a440041, 0x6e56096b11828a440020, 0x7559c7658c028a440020, 0x1ad4dd16411828a440000, 0x755a59350d828a4400c0, 0x744e68ec0e828a440020, 0x754c59ac0d828a4400c0, 0x744f48ecac028a440020, 0x754f4764ac028a440020, 0x1744e3164a1828a440000, 0x754f4ae58c028a440020, 0x1ad51dd4471828a440000, 0x7559cae58c028a440020, 0x1ad4c594391828a440000, 0x1ad544d4391828a440000, 0x17453582d71828a440000, 0x755449ab81828a4400c0, 0x754eb900b1828a440020, 0x764c59458d828a440020, 0x7559cae58c028a440020, 0x1ad4ebb0091828a440000, 0x7642c76581828a440020, 0x7551ba2581828a440020, 0x755acd0571828a440020, 0x754ec10571828a440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 524], checked_leaf (checkRow_sound (codes := [0x1952c4a3571828a440000, 0x1562c582e8d828a440020, 0x1963646e8b1828a440020, 0x156360958b1828a440020, 0x195328760b1828a440000, 0x19532b160b1828a440000, 0x19531d72ccc028a440000, 0x1952c58ee11828a440000, 0x1942eb96e8c028a440000, 0x1942eb96e8c028a440000, 0x1542e316e11828a440000, 0x1932de9758c028a440021, 0xd63668e8b1828a440020, 0x1562c4958b1828a440020, 0x1563038e8b1828a440020, 0x1962c396cb1828a440020, 0x1932f3b358c028a440000, 0x195318a23b1828a440000, 0x1952e5a23b1828a440000, 0x1952e501cb1828a440000, 0x19336662cb1828a440000, 0x1562c4af581828a440020, 0x1932eb9758c028a440000, 0x1942e317581828a440000, 0x1952c4760b1828a440000, 0x19539eb20b1828a440000, 0x15622c8e8b1828a440020, 0x19539b804b1828a440000, 0x19539cb44b1828a440000, 0x1952ec0c4b1828a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 0) [row425, row426, row427, row428, row429] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 265], checked_leaf (checkRow_sound (codes := [0x2705942318aca440000, 0x2b1dd622c08ca440000, 0x6b301438538ca440000, 0x27300eac252ca440000, 0x2928b256832ca440000, 0x54e6a8d8c02e2440000, 0x6b601606538ca440000, 0x27a09755032ca440000, 0x2a20b2c4c32ca440000, 0x5574d503032e2440000, 0x2ba5ba20438ca440000, 0x23a506e8838ca440000, 0x28e502aa606ca440000, 0x6b44ac42a06ca440000, 0x559cb158c02ca440000, 0x552ca026e02ca440000, 0x2ba3b644c02ca440000, 0x2b641584e02ca440000, 0x53a50438c28ca440000, 0x3ce5004a626ca440000, 0x2b6302c4e02ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 266], checked_leaf (checkRow_sound (codes := [0x65359503036ca440000, 0x6b301448536ca440000, 0x29201ac40b6ca440000, 0x2928b254436ca440000, 0x65a4b503032da440000, 0x6b601446546ca440000, 0x22203ac42c6ca440000, 0x2220a754c46ca440000, 0x55449506442da440000, 0x5425b106446ca440000, 0x22e506c5286ca440000, 0x296402c4c86ca440000, 0x6504b507086ca440000, 0x5334202ae02da440000, 0x6424b507082da440000, 0x53a4042ae06ca440000, 0x53a50447026ca440000, 0x696401c0caaca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289], checked_leaf (checkRow_sound (codes := [0x276402d3184ca440000, 0x2b1dd642c04ca440000, 0x2374943b084da440000, 0x294418394b4ca440000, 0x296c820a584ca440000, 0x2b441686634ca440000, 0x272cc2d3034ca440000, 0x222c82d7034ca440000, 0x2b2c1406634ca440000, 0x2ae5d602c44ca440000, 0x22ec383b054ca440000, 0x272c141b084da440000, 0x232c0686e04ca440000, 0x2ba5ba08434ca440000, 0x29289858434ca440000, 0x2a2d90160c4da440000, 0x2ba880590b4ca440000, 0x2ba3b642c04ca440000, 0x2ba3b640c84ca440000, 0x2b641586604ca440000, 0x2328943b084da440000, 0x22e88689184ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290], checked_leaf (checkRow_sound (codes := [0x3560d453034ca440000, 0x65359583034ca440000, 0x356c981b034ca440000, 0x654495810b4ca440000, 0x3344c6012b4ca440000, 0x654416b0634ca440000, 0x42e63758c04ca440000, 0x542582b3034ca440000, 0x15acb207484da440000, 0x352c1687084ca440000, 0x352c1686604ca440000, 0x652600d3034da440000, 0x642cb4810b4da440000, 0x142c941b034da440000, 0x552c1410634da440000, 0x5574d413034e2440000, 0x5425b186444ca440000, 0x642d80d0cc4da440000, 0x342b903a444ca440000, 0x542d9180cc4ca440000, 0x559cb298c04ca440000, 0x65849587084ca440000, 0x55443607084da440000, 0x5574d588c84e2440000, 0x6424b487084da440000, 0x54e50252e04ca440000, 0x6224a5dae04ca440000, 0x142e958b014da440000, 0x15ab8048294da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 521], checked_leaf (checkRow_sound (codes := [0xf262d90a1442da440040, 0x1aa71d94a1062da440000, 0x1ac61db282142da440000, 0x17159c3558c02e2440020, 0x1ad405b227032ca440000, 0x176b2dd0b8802da440000, 0x174b85b0b8102da440000, 0x1727a898c5432e2440020, 0x172b85b244c32ca440000, 0x1ae5a6a153032e2440020, 0x1aa623b0ac042da440000, 0x15e4e51133442ea440020, 0x172b36b621032ca440000, 0x176b2d00b8a02da440000, 0x73ba5b638802ca440020, 0x1ad52ca026e02ca440000, 0x1747a394ca802da440020, 0x172b641584e02ca440000, 0x1ad6ed1033022e2440000, 0xf1b838687022e2440000, 0x7552b0158e02ca440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 522], checked_leaf (checkRow_sound (codes := [0x1ae75c1052a02da440020, 0x1ad928b206502da440000, 0x15e398360aa02da440020, 0x1aa3252284e02da440000, 0x1ae5a4b503032da440020, 0x176a30b208532da440000, 0x12e834b2808b2da440020, 0x1ad585b228432da440000, 0x1ad5601546602da440000, 0x19c583815a602da440000, 0x1ad544a148c82da440000, 0x1aa72b0254602da440000, 0x1ae3053606a02da440020, 0x1953a5202ae02da440000, 0x1ae8259286882da440020, 0x1ad5641426602da440000, 0x1ad9a51200ca2da440000, 0x1ad344a447022da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 0) [row418, row419, row420, row421, row422, row423] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 265], checked_leaf (checkRow_sound (codes := [0x3d26d688982ca440000, 0x6b35ce18802da440000, 0x2d2e8509582da440000, 0x1d343688982ea440000, 0x4b3579d0a02ca440000, 0x4b341591102da440000, 0x2b1d9b35002ca440000, 0x2ba515b4202ca440000, 0x3c25b2c0832ca440000, 0x3a34b448132ca440000, 0x3d86a2c0a32ca440000, 0x2a20b635032ca440000, 0x6ba5b018982da440000, 0x6b2ba018a02da440000, 0x6b35a048982ca440000, 0x3ba576c8802ca440000, 0x552cac04e02ca440000, 0x1a2d3058132da440000, 0x652d0a19432da440000, 0x2b4072b5042ca440000, 0x1a1dbb38842ca440001, 0x2b35b065032ca440000, 0x2b40ae45032ca440000, 0x4b1d1038852ca440000, 0x6a1cb6c8982ca440000, 0x692d0e07422ca440000, 0x6a1d12c81a2ca440000, 0x2b1d1055182ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 266], checked_leaf (checkRow_sound (codes := [0x6b651642836ca440000, 0x4b650283136ca440000, 0x6b6016408b6ca440000, 0x2b60a2a0636ca440000, 0x6b2d1642982da440000, 0x4b2c6018a86ca440000, 0x692c7458886ca440000, 0x552cac04606ca440000, 0x4b646283106ca440000, 0x1d5c12d2a06ca440001, 0x2b6462a0606ca440000, 0x4b640c18a82da440000, 0x69647458882da440000, 0x5564a184602da440000, 0x595c1452846ca440000, 0x59740c508c6ca440000, 0x59640e88426ca440000, 0x5964a1880a6ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 273], checked_leaf (checkRow_sound (codes := [0x4d5dc6c0a02da440000, 0x5d4486c0982da440000, 0x4b439690a02da440000, 0x1d03a6c0a02da440000, 0x6bab9618802da440000, 0x4b46b198102da440000, 0x6b2e6210a02da440000, 0x152c60a1602da440000, 0x5d2b0688a02da440000, 0x65438a9a202da440000, 0x6b2e6211102da440000, 0x5d631288882da440000, 0x2b03d294202da440000, 0x2ba57615002da440000, 0x2b2c6294202da440000, 0x6a2d9018132da440000, 0x2a34b615032da440000, 0x2b00b615032da440000, 0x4dac0e9aa02da440000, 0x5c25761aa02da440000, 0x1c2474d5602da440000, 0x592d0c1aa02da440000, 0x6b2d6048882da440000, 0x5564a184602da440000, 0x5c25761aa02da440000, 0x1da870d5602da440000, 0x6a2e72c8882da440000, 0x55a5d584602da440000, 0x6a2d0e480a2da440000, 0x59857608422da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289], checked_leaf (checkRow_sound (codes := [0x2d2cd691184ca440000, 0x2d037691204ca440000, 0x2d05d291184ca440000, 0x2b3396b3004ca440000, 0x2b1c16b1084ca440000, 0x2b2c0eb0604ca440000, 0x2d651203584ca440000, 0x2d651203584ca440000, 0x2b6019d10b4ca440000, 0x2d6662c9484da440000, 0x2b60a2b0634ca440000, 0x295c19c3454ca440000, 0x296422c1484da440000, 0x2b6462b0604ca440000, 0x2964b843434ca440000, 0x2b640c510b4ca440000, 0x2b64ac00634ca440000, 0x2b641853034ca440000, 0x2b7410510b4ca440000, 0x2b44a5880c4da440000, 0x2b5c1053184ca440000, 0x29640e8b084da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290], checked_leaf (checkRow_sound (codes := [0x352e9843584ca440000, 0x351d7a43404ca440000, 0x2d2ba853206ca440000, 0x6b287602a06ca440000, 0x432e668aa06ca440000, 0x351d8ee3004ca440000, 0x2b2c0ea1086ca440000, 0x2b2c0ea0606ca440000, 0x6b660ec2838ca440000, 0x2d650a03588ca440000, 0x65600e414b4ca440000, 0x2d66622948ada440000, 0x5560a1d0634ca440000, 0x652d1099584da440000, 0x452cb819584ca440000, 0x652ccc3b084ca440000, 0x452c640b084da440000, 0x552cac06604ca440000, 0x35741643834ca440000, 0x456422d1084da440000, 0x2b6462a0606ca440000, 0x6564cc1b084da440000, 0x5564601b084da440000, 0x5564a182604da440000, 0x6a1cb6c2988ca440000, 0x642c66d9084da440000, 0x555c1053184ca440000, 0x55640e89484da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292], checked_leaf (checkRow_sound (codes := [0x4b26b498806da440000, 0x5501aa50606da440000, 0x1b443642106da440000, 0x2b2cb8a3006da440000, 0x3b741608886ca440000, 0x1b2c3720606da440000, 0x6b2d0098a06da440000, 0x39ac929a806ca440000, 0x6504b531086ca440000, 0x55443621086da440000, 0x552ca026606ca440000, 0x3c359342a86ca440000, 0x3c3592ca886ca440000, 0x2c359a2b086da440000, 0x6964a298886da440000, 0x6bac0218886da440000, 0x55641422606da440000, 0x59641438426ca440000, 0x4b64a0110a6da440000, 0x596418380a6ca440000, 0x236402ab086da440000, 0x29641458886da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522], checked_leaf (checkRow_sound (codes := [0x176503aa52202da440020, 0x176b656240502da440000, 0x765438ad2202da440020, 0x72b2c62a2202da440020, 0x136b05b042982da440020, 0x176b2ba042a02da440000, 0x1ae30566c0a02da440020, 0x195363a405602da440000, 0x74b640291132da440020, 0x176b4416408b2da440020, 0x72b00b623032da440020, 0x176bac0c42a02da440000, 0x1ae9647458882da440020, 0x1ad564a184602da440000, 0x176a2d7240882da440000, 0xf53606650a02da440020, 0x1ad964a1880a2da440000, 0x1ad344ac89022da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 0) [row410, row411, row412, row413, row414, row415, row416] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 1) [row409, row417, row424, row430] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 2) [row408, row434, row446, row482, row498, row512, row517, row522, row526] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261, 131], checked_leaf (checkRow_sound (codes := [0xf036a0608d3440000, 0x11c4663406ab440000, 0xe598d500653440000, 0x195b250584cb440000, 0x12988555831b440000, 0x1117263404eb440000, 0xf036a060713440000, 0xe63655002d3440000, 0x1ac56505868b440000, 0x12216955885b440000, 0xec56684068b440000, 0xd59ac8404cb440000, 0xf036a0606a3440000, 0x1a5a8485868b440000, 0x1509608584cb440000, 0x11512c2184cb440000, 0x115161a5851b440000, 0x10456c21868b440000, 0x105855a5889b440000, 0x14452885868b440000, 0x154a048584cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 0) [row406] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 1) [row405] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262, 131], checked_leaf (checkRow_sound (codes := [0xe4ba98c0453440000, 0xecc6a8406a3440000, 0x1641418d8453440000, 0x1650640584d3440000, 0x2674d4c88ab440000, 0x160aa02d0a5b440000, 0xe0b418e0453440000, 0x1a1ae28c0393440000, 0x2c30ca184d3440000, 0x1746e2840a53440000, 0x12c0ea058853440000, 0x114d5a34085b440000, 0xe0b418604d3440000, 0x1a892c2d8453440000, 0x11d9303484d3440000, 0x12cd4c2c04d3440000, 0x24b15c4265b440000, 0x146b0031aa63440000, 0x144d10a6265b440000, 0x2c332218ad3440000, 0x12d0884c88e3440000, 0x1a8962858c53440000, 0x1859642d8453440000, 0x16092908869b440000, 0x144ba5843453440000, 0x104d4206b853440000, 0x1043708ab2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262, 133], checked_leaf (checkRow_sound (codes := [0x1291630508d3440000, 0xe4ba9880653440000, 0xecc6a8c02a3440000, 0x164141898653440000, 0x1650640982d3440000, 0x1a586a8c02d3440000, 0x12d98a7002d3440000, 0x1618c2108753440000, 0xe0b418a0653440000, 0x1a1ae2840793440000, 0x1a890ca982d3440000, 0x19c16a3a0653440000, 0x26a6d4c889b440000, 0x114d5a300a5b440000, 0xe0b418a02d3440000, 0x1a892c298653440000, 0x15d990a60653440000, 0x26a6a74851b440000, 0x198964202653440000, 0x1989611022d3440000, 0x18416885a653440000, 0x144144662653440000, 0x1a51488982d3440000, 0x19d810a60653440000, 0x185964298653440000, 0x160865298a9b440000, 0x14416a063653440000, 0x1441682a32d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 0) [row401, row402] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266, 133], checked_leaf (checkRow_sound (codes := [0x161620950653440000, 0xe4ba9880653440000, 0x12cc523408db440000, 0x1a415d098253440000, 0x12e82ab18253440000, 0x24cac2086d3440000, 0x12d99a700253440000, 0x160a222d085b440000, 0x114d4a300adb440000, 0xe0b416a0313440000, 0x15d990260753440000, 0x11d935280653440000, 0x258621484db440000, 0x24b15cc225b440000, 0x11cd2aac0253440000, 0x180b4ca1a323440000, 0x10518cac231b440000, 0x185b244c225b440000, 0x19894c202713440000, 0x1589a9642b13440000, 0x184adc022253440000, 0x1449588c2253440000, 0x1a5158898253440000, 0x1a40153084db440000, 0x144ba5883253440000, 0x1441686a3253440000, 0x105ae2b03253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266, 134], checked_leaf (checkRow_sound (codes := [0x129158310713440000, 0x12cc519404db440000, 0x1a4168298653440000, 0x1ad811998463440000, 0x26b2260845b440000, 0x12d993840653440000, 0x114d51b002db440000, 0xe0b412a0713440000, 0x15d9902e0353440000, 0x11d930a88653440000, 0x26a6aa888db440000, 0x12cd61680653440000, 0x24b153822db440000, 0x4b152222db440000, 0x1051a53022db440000, 0x185b228422db440000, 0x1309610c22d3440000, 0x19d829a42713440000, 0x104ad822a313440000, 0x1449446422d3440000, 0x10595805a313440000, 0x1ac105298653440000, 0x12d082708663440000, 0x1a8954398313440000, 0x1609315484db440000, 0x104b46503653440000, 0x144d6c443653440000, 0x106b264452d3440000, 0x105a254602d3440000, 0x105a204e52d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 0) [row398, row399] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268, 131], checked_leaf (checkRow_sound (codes := [0x1605302d0a5b440000, 0xe0b418e0453440000, 0x1617329402d3440000, 0x2c85ca18453440000, 0x1647843484d3440000, 0x17485a700a53440000, 0x16471614225b440000, 0x11d532ac0263440000, 0x18411562225b440000, 0x6d2ca1a263440000, 0x14412c4c225b440000, 0x2551d818253440000, 0x160872608ad3440000, 0x104d418c3453440000, 0x14452dd03253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268, 134], checked_leaf (checkRow_sound (codes := [0x1a054465085b440000, 0x161714a40cd3440000, 0x2c865098653440000, 0x2cb91620653440000, 0x174853940653440000, 0x2596260845b440000, 0x1548e1a80c5b440000, 0xe0a0caa0653440000, 0x1a8961698313440000, 0x1758832e0c53440000, 0x1a5429ac88d3440000, 0x26b53a8885b440000, 0x12cba1680653440000, 0x1a5a88ac285b440000, 0x18086cc1aa63440000, 0x1008ab22a31b440000, 0x18512b84231b440000, 0x185b1384231b440000, 0x105b1005a31b440000, 0x1288e10c2a53440000, 0x128908742653440000, 0x4a6c622653440000, 0x104b4421a653440000, 0x18580c8c2653440000, 0x2552c058653440000, 0x1604650c88d3440000, 0x1589952e0a53440000, 0x185a65698853440000, 0x16092955845b440000, 0x14452e843a53440000, 0x1040a88cba53440000, 0x104a34443653440000, 0x104b4440b653440000, 0x144b054632d3440000, 0x144b1842c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 0) [row395, row396] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 133], checked_leaf (checkRow_sound (codes := [0x1640683506d3440000, 0x1a43728c029b440000, 0x16505c298b13440000, 0x11e930288753440000, 0x1a58caa4089b440000, 0x12d80a05889b440000, 0x1a1b328406d3440000, 0x1a885ca98313440000, 0x11d930288753440000, 0x26a554c895b440000, 0x2994a8d0b1b440000, 0xee9016a0353440000, 0x11d90e280753440000, 0x2586314849b440000, 0x1759042886d3440000, 0x11dc6a2c0913440000, 0x6a64a1a363440000, 0x5d0c4ea31b440000, 0x5d0c55a31b440000, 0x24d610c22d3440000, 0x184ae10222d3440000, 0x1449883426d3440000, 0x10594030a6d3440000, 0x12d01a3086a3440000, 0x17098a958313440000, 0x160861498b5b440000, 0x14694cc83313440000, 0x145d11703313440000, 0x1851aa20b913440000, 0x105b221486d3440000, 0x146b229486d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 134], checked_leaf (checkRow_sound (codes := [0x1641417502d3440000, 0x1a43542c0c9b440000, 0x165061a98713440000, 0x2686260855b440000, 0x1a58d530029b440000, 0x12d81031829b440000, 0x160b0175029b440000, 0x1a1b14640cd3440000, 0x2c265098713440000, 0x1a47553002d3440000, 0x2586260855b440000, 0x12c1503182d3440000, 0xee9012a0753440000, 0x11d901c88753440000, 0x26a6ba8889b440000, 0x24b2e2c229b440000, 0x4b2b22229b440000, 0x185b2384229b440000, 0x105b2005a29b440000, 0x253a9ac28d3440000, 0x4ae52222d3440000, 0x1858ec8422d3440000, 0x10594405a2d3440000, 0x1609084c8a9b440000, 0x16086155855b440000, 0x14694188b713440000, 0x145d11843713440000, 0x144ae042c2d3440000, 0x184b255582d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 137], checked_leaf (checkRow_sound (codes := [0x1641483506d3440000, 0x1a43722c089b440000, 0x11e930688353440000, 0x2685440875b440000, 0x1a58cab0029b440000, 0x1ac81a14889b440000, 0x160b0835069b440000, 0x1a1b326408d3440000, 0x11d930688353440000, 0x1a474ab002d3440000, 0x2585440875b440000, 0x1acba28086d3440000, 0x11dc6a8c0313440000, 0x585c42a31b440000, 0x531c42a31b440000, 0x24d0d0c229b440000, 0x144b0834269b440000, 0x14486500a69b440000, 0x105b002ca89b440000, 0x24d610426d3440000, 0x1448683426d3440000, 0x14496100a6d3440000, 0x1058282ca8d3440000, 0x1607028c8353440000, 0x17098a358913440000, 0x118969098313440000, 0x106b2aac889b440000, 0x146b228c8ad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 140], checked_leaf (checkRow_sound (codes := [0x16098175029b440000, 0x161994a406d3440000, 0x2c2e5098313440000, 0x1a4a553006d3440000, 0x258a260835b440000, 0x1ac110b086d3440000, 0x2ead4a5031b440000, 0xee80b2a0953440000, 0x11d871680953440000, 0x24b08a886d3440000, 0x25918a8829b440000, 0x15d885c58313440000, 0x11d9956402a3440000, 0x632519a363440000, 0x53a262a31b440000, 0x59a260a31b440000, 0x596221a31b440000, 0x16498564229b440000, 0x18495806229b440000, 0x14494464229b440000, 0x1449280ca29b440000, 0x14490505a29b440000, 0x24b08a426d3440000, 0x184b080626d3440000, 0x144981ac22d3440000, 0x14490814a6d3440000, 0x1a08298886d3440000, 0x16090a55835b440000, 0x198948518313440000, 0x145474343913440000, 0x14558b943913440000, 0x145c8b843913440000, 0x5ca9843913440000, 0x105b10b086d3440000, 0x4b2854c6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 161], checked_leaf (checkRow_sound (codes := [0x2c32d2d08d3440000, 0x11e901688d53440000, 0x2685460855b440000, 0x2c8f2d4889b440000, 0x29972d4889b440000, 0x2c972cc889b440000, 0x2992d2d089b440000, 0x11d901688d53440000, 0x2c732d488d3440000, 0x2585460855b440000, 0x2ca72d488d3440000, 0x2cba2cc88d3440000, 0x2994cad051b440000, 0x11d909680d53440000, 0x11d901688d53440000, 0x25863088a9b440000, 0x1759016888d3440000, 0x15d850a58d13440000, 0x594c60a51b440000, 0x587460a51b440000, 0x585ca0a51b440000, 0x5334a0a51b440000, 0x591d20a89b440000, 0x58660ca89b440000, 0x592960a89b440000, 0x532614a89b440000, 0x58e520a8d3440000, 0x59a10ca8d3440000, 0x596160a8d3440000, 0x598c14a8d3440000, 0x106b2ac58ad3440000, 0x106b22cc8ad3440000, 0x106b2a8c8a9b440000, 0x185ae5c888d3440000, 0x146b22ac88d3440000, 0x5a6109d8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 0) [row389, row390, row391, row392, row393] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 262], checked_leaf (checkRow_sound (codes := [0x55256b1ac0313440006, 0x3aecc6a8404e3440001, 0x2d0eaa88d8853440000, 0x2b0e162118653440000, 0x3c2674d4c852b440001, 0x3960aa02d035b440000, 0x2ce8c81b202d3440000, 0x2ba1ae28c0c53440000, 0x2a2992a818653440000, 0x27746e2840353440000, 0x2b2c0ea058313440000, 0x2714d5a34031b440000, 0x62f0281b608d3440000, 0x64318a4ad8a53440000, 0x551eab03488d3440000, 0x452cc8c2c0753440000, 0x6624316742a5b440001, 0x274630095aa63440000, 0x6784310762a5b440000, 0x2a25362818653440000, 0x552868d8088d3440000, 0x2da094aa58d13440000, 0x2ba902a8d8853440000, 0x2958931088ad3440000, 0x2704baaa43313440000, 0x2704d4206b313440000, 0x29043708ab653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 266], checked_leaf (checkRow_sound (codes := [0x55252b1ac0713440006, 0x3aecc52840ae3440001, 0x650a15d118853440000, 0x2a24d5c3886ab440006, 0x3c267554c832b440001, 0x6760a2231035b440000, 0x2714d4a34071b440000, 0x64e0c81a608d3440000, 0x151d2b53008d3440000, 0x551eab09482d3440000, 0x3c24315602a5b440000, 0x291cd2aa402d3440000, 0x3581b44a1a863440000, 0x3b0522c4c285b440000, 0x574422442a65b440000, 0x452cc9c2c0353440000, 0x662431514265b440000, 0x6781b1502265b440000, 0x5705310b0265b440000, 0x2a2535a818853440000, 0x55286a58082d3440000, 0x2da0972a58313440000, 0x57a401528871b440000, 0x576093148875b440001, 0x2d44372943853440000, 0x29043706ab853440000, 0x2b03b2a0602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 268], checked_leaf (checkRow_sound (codes := [0x19605302d035b440000, 0x1cf0a81b202d3440000, 0x2761732940653440000, 0x2a2995a818853440000, 0x26246b5208713440000, 0x237485a700353440000, 0x476471614225b440000, 0x391d532ac0263440000, 0x3d8411562225b440000, 0x3406d2ca1a263440000, 0x3b051644c225b440000, 0x2a25b1a818253440000, 0x2b60c6a608713440000, 0x2d04a858c3253440000, 0x654452dd03253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 0) [row385, row386, row387] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 261], checked_leaf (checkRow_sound (codes := [0x5361620950653440000, 0x16e4ba9880653440006, 0x676cc529402e3440001, 0x69a415d098253440000, 0x2d2e82ab18253440000, 0x5d641582888d3440000, 0x2b2d99a700253440000, 0x4ba0a2a8d025b440000, 0x6754d4c280b1b440000, 0x66e0b416a0313440000, 0x355d990260753440000, 0x391d935280653440000, 0x4425c550c88d3440000, 0x3d6401570225b440000, 0x291cd2aac0253440000, 0x3580b64a1a263440000, 0x350518cac231b440000, 0x3b85b244c225b440000, 0x3b9894c202713440000, 0x67589a9642b13440000, 0x5784adc022253440000, 0x4b449588c2253440000, 0x4ba5158898253440000, 0x4ba502c2886d3440000, 0x3d44ba5883253440000, 0x2b441686a3253440000, 0x2d05ae2b03253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 262], checked_leaf (checkRow_sound (codes := [0x1b29158310713440000, 0x676cc543404e3440001, 0x69a4168298653440000, 0x6bad811998463440000, 0x3a26b2260845b440000, 0x2b2d993840653440000, 0x6754d61a8031b440000, 0x66e0b412a0713440000, 0x355d9902e0353440000, 0x571d930a88653440000, 0x55a5050ac88d3440000, 0x4b2cd61680653440000, 0x63a1015ac285b440000, 0x63819108eaa5b440000, 0x29051262c2a5b440000, 0x33853228c2a5b440000, 0x4b309610c22d3440000, 0x679d829a42713440000, 0x5704ad822a313440000, 0x59449446422d3440000, 0x590595805a313440000, 0x59ac105298653440000, 0x6b2d082708663440000, 0x2ba8954398313440000, 0x67609315484eb440001, 0x2304b46503653440000, 0x2944d6c443653440000, 0x2706b264452d3440000, 0x2705a254602d3440000, 0x2305a204e52d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289], checked_leaf (checkRow_sound (codes := [0x1b611283106d3440000, 0x16e4b8d680853440006, 0x5d641418886d3440000, 0x3a26b1460845b440000, 0x2b2d99a840653440000, 0x239982a158853440000, 0x4ba0a2c2d045b440000, 0x2954d49ac051b440000, 0x391d931680a53440000, 0x571d930688a53440000, 0x4425c551086d3440000, 0x155d856058913440000, 0x3d6402b30245b440000, 0x3344a2474245b440000, 0x3b8496c64245b440000, 0x6b05a0c0ca51b440000, 0x4b2cd59680853440000, 0x3a0591162a85b440000, 0x32053220ea85b440000, 0x4a24d4c2026d3440000, 0x4b4494420a6d3440000, 0x59449442426d3440000, 0x4b44801b0a6d3440000, 0x55606a40c8a53440000, 0x3d289ad298853440000, 0x2b589a2218853440000, 0x2b06b2a3a0653440000, 0x2306a656a0653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 0) [row381, row382, row383] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 1) [row380, row384, row388, row394, row397, row400, row403] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262, 133], checked_leaf (checkRow_sound (codes := [0x154064050adb440000, 0x181b5032069b440000, 0x12a95438065b440000, 0x1ad4623808db440000, 0x1664658404db440000, 0x1acaa284065b440000, 0x161a2440869b440000, 0x12c35438069b440000, 0x181b502e089b440000, 0x1a98a43404db440000, 0x190b2405065b440000, 0x1a506210869b440000, 0x12d50c3804db440000, 0x1742a43404db440000, 0x181b502e051b440000, 0x190b203102db440000, 0x1a50509084db440000, 0x16650d3004db440000, 0x18296420265b440000, 0x1829611022db440000, 0x15410c210adb440000, 0x16116280869b440000, 0x135aa284065b440000, 0x1ac22050869b440000, 0x1ac2029084db440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 0) [row378] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 1) [row377] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262, 131], checked_leaf (checkRow_sound (codes := [0xe4b31ac0453440000, 0xc59282e0453440000, 0x17590c6404d3440000, 0x24315218753440000, 0x298a4a182d3440000, 0x1ad8e42c0453440000, 0x12bd8c440713440000, 0x17090c6084d3440000, 0x1aca1b3a0453440000, 0x17591c2c0453440000, 0xc59282604d3440000, 0x18415d2e0453440000, 0x144b042d8453440000, 0x1a4b28658453440000, 0x1a0b286e0453440000, 0x1289610d8453440000, 0x12d8408584d3440000, 0x16070ca58553440000, 0x164215858753440000, 0x1651088584d3440000, 0x1751082e04d3440000, 0x166108ac84d3440000, 0x1753087604d3440000, 0x160564358653440000, 0x1650242d8453440000, 0x163a29708513440000, 0x16c418660a53440000, 0x1a8308ae04d3440000, 0x1ad3087a04d3440000, 0x16c1087084d3440000, 0x1a83290234d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262, 133], checked_leaf (checkRow_sound (codes := [0x1ab3286a0393440000, 0xc59282a0653440000, 0x17590c6802d3440000, 0x1853056a02d3440000, 0x144b0c0982d3440000, 0x128b0c0d02d3440000, 0x11d054148713440000, 0x1aca1b2a0c53440000, 0x17591c280653440000, 0xc59282a02d3440000, 0x18415d2a0653440000, 0x144b04298653440000, 0x128b20650653440000, 0x11d060a888d3440000, 0x11e52ca40653440000, 0x1031722e0853440000, 0x103151ce0313440000, 0x126d5a340653440000, 0x26a0a858713440000, 0x26a142588d3440000, 0x128961098653440000, 0x12d8408982d3440000, 0x17411c210653440000, 0x129b004c88d3440000, 0x1a5165458853440000, 0x1642158d8353440000, 0x1651088982d3440000, 0x15d2205488d3440000, 0x1605642d8a53440000, 0x165024298653440000, 0x15d202b08713440000, 0x128940c53853440000, 0x1a89404ccad3440000, 0x1299405488d3440000, 0x12d0604c88d3440000, 0x12d06200b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 0) [row373, row374] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 131], checked_leaf (checkRow_sound (codes := [0xf4c2d2e0453440000, 0x1ae91b840453440000, 0xc5928660453440000, 0x18ca1b960453440000, 0x1acd04358453440000, 0x19dd28660453440000, 0x12b932340653440000, 0x1309286c8453440000, 0x128b1d318453440000, 0x16072ca58453440000, 0x164a15858653440000, 0x165118858453440000, 0x1641182e8453440000, 0x163128ac8453440000, 0x174328b18453440000, 0x16054c358713440000, 0x16400c2e84d3440000, 0x16302c3484d3440000, 0x163a299084d3440000, 0x12ca15843653440000, 0x16c6288c8453440000, 0x1a9928943453440000, 0x12e928a43453440000, 0x12892860b453440000, 0x1689008cb453440000, 0x1ac928a58453440000, 0x1289182c5453440000, 0x1a8b18858453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 133], checked_leaf (checkRow_sound (codes := [0xf4c2d2a0653440000, 0x1ae91b880253440000, 0xc59286a0253440000, 0x17441b960253440000, 0x1acd04298a53440000, 0x198b20710253440000, 0x12b9322c0a53440000, 0x358621086d3440000, 0x13551cac0253440000, 0x1031aa2e0853440000, 0x143191ae0313440000, 0x166d1a2c0853440000, 0x26a14658853440000, 0x25a222d8853440000, 0x25614ae0253440000, 0x12dd18298853440000, 0x15c12c210653440000, 0x1290a58086d3440000, 0x164a158d8253440000, 0x165118898253440000, 0x16054c2d8b13440000, 0x16400c2a86d3440000, 0x1650143486d3440000, 0x12d8182d0853440000, 0x12ca158c3253440000, 0x1ac8988e8253440000, 0x1a9928883a53440000, 0x1ad910943253440000, 0x2dd2202b253440000, 0x12b3a0528653440000, 0x1687208c2253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 134], checked_leaf (checkRow_sound (codes := [0x1aca1d2a0653440000, 0x1ae91c280653440000, 0xc59282a0653440000, 0x1aca1c2a0653440000, 0x198b052a0653440000, 0x198b20850653440000, 0x130928688653440000, 0x1ac0604c8ad3440000, 0x135525640653440000, 0x103191b202d3440000, 0x103191a608d3440000, 0x166d11700653440000, 0x26a14318653440000, 0x25a142e0653440000, 0x26a148c8653440000, 0x120a1d458853440000, 0x12dd01898653440000, 0x15c121150653440000, 0x1290ac0c88d3440000, 0x160725298a53440000, 0x165104298653440000, 0x1751016a0653440000, 0x166105688653440000, 0x175303aa0653440000, 0x160561ad8313440000, 0x163a298888d3440000, 0x12d801710653440000, 0x12ca03888653440000, 0x12e883868653440000, 0x12892808b653440000, 0x12d12006b653440000, 0x2e2220ec653440000, 0x1aca200ca653440000, 0x12b160062653440000, 0x12ba200a5653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 137], checked_leaf (checkRow_sound (codes := [0x13551ca40653440000, 0x1031aa320653440000, 0x143191a60713440000, 0x166d1a300653440000, 0x25a22318653440000, 0x25a14660653440000, 0x25614a60653440000, 0x26a14708653440000, 0x17411c350653440000, 0x29d2d4c88d3440000, 0x1dd65458853440000, 0x16c62c2a0653440000, 0x1641182a8653440000, 0x163128a88653440000, 0x163820468653440000, 0x168b0c6a02d3440000, 0x16400c6a82d3440000, 0x16302ca882d3440000, 0x1638023282d3440000, 0x12d818310653440000, 0x12c6298a8653440000, 0x16c628888653440000, 0x1ac898868653440000, 0x16c8c0468653440000, 0x16890088b653440000, 0x12ed20468653440000, 0x2e1182ac653440000, 0x2e22262c653440000, 0x168720842653440000, 0x1aca2060a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 261], checked_leaf (checkRow_sound (codes := [0x38f4c2d2a0653440000, 0x5331b1ba80853440000, 0x32e99350a0653440000, 0x653441b368853440000, 0x23a1b02b98853440000, 0x5318360750853440000, 0x292b9322c0a53440000, 0x2623a650888d3440000, 0x2b3595a2c0853440000, 0x2b031aa2e0853440000, 0x3543191ae0313440000, 0x2ba5b1a2c0853440000, 0x5426a14658853440000, 0x2a25a222d8853440000, 0x3423a14360653440000, 0x1b2dd18298853440001, 0x3b5c12c210653440000, 0x272912d4088d3440000, 0x5764c31898a53440000, 0x5369118a98853440000, 0x656054c2d8b13440000, 0x177102c2a0ad3440000, 0x476302c288ad3440000, 0x6b2d8182d0853440000, 0x2d2ca118c3a53440000, 0x23298f0528653440000, 0x3329100aab853440000, 0x3b2e1002ab853440000, 0x322d3a202c653440000, 0x232b3a0528653440000, 0x39287202c2a53440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 0) [row367, row368, row369, row370, row371] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 131], checked_leaf (checkRow_sound (codes := [0xe5331ac0513440000, 0xc53282e0513440000, 0x17545c640b13440000, 0x25b1c218453440000, 0x25929618453440000, 0x1ad70c2c0513440000, 0x1989282c8513440000, 0x12bc6c440713440000, 0x1019ac0d8453440000, 0x16e858858513440000, 0x1748703284d3440000, 0x1748687084d3440000, 0x168868858513440000, 0x12d81d3084d3440000, 0x16b8704e0a53440000, 0x2c9404e3253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 134], checked_leaf (checkRow_sound (codes := [0x175463340713440000, 0x25b21098653440000, 0x1ad721680313440000, 0x198b202d0313440000, 0x12bc62cc0853440000, 0x35922608653440000, 0x166ad9a80313440000, 0x1758d1740313440000, 0xc59412a0713440000, 0x185821698313440000, 0x12882b298313440000, 0x128b032d0313440000, 0x1609856a02d3440000, 0x11d105508653440000, 0x102d71760653440000, 0x183151760313440000, 0x10308d760853440000, 0x125151ad8853440000, 0x1a50a5318653440000, 0x1600a52e0653440000, 0x1a0b0d4e0653440000, 0x135801898653440000, 0x1608e10d0a53440000, 0x12d802708653440000, 0x170b22358313440000, 0x16e844298713440000, 0x1748418a8cd3440000, 0x174843888ad3440000, 0x166302b08ad3440000, 0x16e121698313440000, 0x1662159488d3440000, 0x1a88456a0653440000, 0x1ad842760653440000, 0x12d102708653440000, 0x1a89480a3653440000, 0x12d11010b653440000, 0x2eb100cc653440000, 0x1a831014cad3440000, 0x16c1080e2653440000, 0x16c11808cad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 138], checked_leaf (checkRow_sound (codes := [0x16615d2a02d3440000, 0xee8d4340313440000, 0xc59432a0313440000, 0x12d816358313440000, 0x11e9832a8313440000, 0x198b03850313440000, 0x12b991ac0313440000, 0x198943888313440000, 0x359108c8653440000, 0x158d10858313440000, 0x102d71ae0653440000, 0x103151b20653440000, 0x18308da60713440000, 0x1a50a3318a53440000, 0x160054ae0653440000, 0x1200ac358653440000, 0x1a0aa1ae0653440000, 0x16070d560653440000, 0x32ae9818853440000, 0x1609a11502d3440000, 0x12852c0c8653440000, 0x158b22218313440000, 0x1749452a02d3440000, 0x1749818a82d3440000, 0x1749438882d3440000, 0x174d023282d3440000, 0x174061ca88d3440000, 0x1740e1a888d3440000, 0x174c118688d3440000, 0x1ac941a842d3440000, 0x1ad8852c42d3440000, 0x2d8e808c2d3440000, 0x2d91006c2d3440000, 0x16891006c2d3440000, 0x12880388d2d3440000, 0x12ed028682d3440000, 0x1288c18852d3440000, 0x1a83101ac2d3440000, 0x128b058422d3440000, 0x128b2810a2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 259], checked_leaf (checkRow_sound (codes := [0x56e5331ac0513440006, 0x3cc53282e0513440000, 0x457545c640b13440000, 0x1a25b1c218453440000, 0x1c25929618453440000, 0x6bad70c2c0513440000, 0x3d989282c8513440000, 0x2b2bc6c440713440000, 0x1d059610d8453440000, 0x6b6e858858513440000, 0x57748703284d3440000, 0x3b748687084d3440000, 0x3b68868858513440000, 0x3d2d81d3084d3440000, 0x236b8704e0a53440000, 0x522c840ae3453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 0) [row362, row363, row364, row365] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274, 133], checked_leaf (checkRow_sound (codes := [0x1ad7107a0253440000, 0x12cc9c740253440000, 0x164b10ad8253440000, 0x144b1c098253440000, 0x164b10758253440000, 0x16095c0d0253440000, 0x10cd5b880a53440000, 0x158903aa0253440000, 0x2cac38a0253440000, 0x25305898653440000, 0x1a531a940653440000, 0x2bb23110253440000, 0x174103898253440000, 0x12ece2840653440000, 0x1031958e0253440000, 0x1609aa958253440000, 0x16406a958653440000, 0x2ca14718253440000, 0x1701628d8253440000, 0x16081a8e8253440000, 0x164a2c298653440000, 0x12d818898253440000, 0x15c828850653440000, 0x164a1c298a53440000, 0x135d60518253440000, 0x170ba4298a53440000, 0x175024298653440000, 0x17501c2a0653440000, 0x16682c298a53440000, 0x163a02918253440000, 0x12d0e4050653440000, 0x12d164418253440000, 0x1ac0240ab253440000, 0x128a2c0a3253440000, 0x16ec0441c253440000, 0x16c10405aa53440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274, 134], checked_leaf (checkRow_sound (codes := [0x1ae923280653440000, 0x144b20298653440000, 0x19cb25280653440000, 0x128b20650653440000, 0x19d922340653440000, 0x1a8923088653440000, 0x1aeb1c280653440000, 0xf0b442a0653440000, 0x14415c2a0653440000, 0x170b5c2a0653440000, 0x198344aa0653440000, 0x15c16c850653440000, 0x1a53056a0653440000, 0x19c954340653440000, 0x175c14660653440000, 0x1adb14640653440000, 0x2dc15320653440000, 0x2ca14858653440000, 0x1b0154a60653440000, 0x2ea14660653440000, 0x168814708653440000, 0x12d804298653440000, 0x174804650653440000, 0x12d803888653440000, 0x19c96a840653440000, 0x16ea232a0653440000, 0x16c0232a0653440000, 0x19d960888653440000, 0x19d802a60653440000, 0x16c120650653440000, 0x16696a220653440000, 0x1acc83a60653440000, 0x176b282a0653440000, 0x1ad302760653440000, 0x16c103888653440000, 0x1ac22c883653440000, 0x1ab842d60653440000, 0x1688448c2653440000, 0x16b10480a653440000, 0x1b0845aa0653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 0) [row359, row360] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276, 131], checked_leaf (checkRow_sound (codes := [0xc4b10ae0253440000, 0x1357642c0453440000, 0x15cb10ae0253440000, 0x2c51ca18253440000, 0x19eb10ae0253440000, 0x12ed64058453440000, 0x128764418253440000, 0x163a2c2e0453440000, 0x2c95d818253440000, 0x128ae0858453440000, 0x19ea2c2e0453440000, 0x135d60518253440000, 0x16cd2c058453440000, 0x16cd2c418253440000, 0x144d2c418253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276, 134], checked_leaf (checkRow_sound (codes := [0xf4961a80653440000, 0x2c525058653440000, 0x1a5525640653440000, 0x1d925210653440000, 0x1cb6a220653440000, 0x198b2a060653440000, 0x185a5d8a0653440000, 0xc4885a60653440000, 0x16215ca60653440000, 0x185a15860653440000, 0x1dd61aa0653440000, 0x118b01b10653440000, 0x1a8951760653440000, 0x11d155320653440000, 0x1a88a9760653440000, 0x26855728653440000, 0x2e154360653440000, 0x250a1b18653440000, 0x230a5a60653440000, 0x2eaa1760653440000, 0x2c96c058653440000, 0x1a8b05660653440000, 0x1a586b880653440000, 0x1d92a808653440000, 0x1aa823a60653440000, 0x1a81698a0653440000, 0x1d9a9aa0653440000, 0x11d014b08653440000, 0x160968310653440000, 0x13456b300653440000, 0x1a0b2a108653440000, 0x1a5b05660653440000, 0x176942360653440000, 0x1add02a60653440000, 0x100b11b03653440000, 0x166a11ae0653440000, 0x143910b08653440000, 0x23829b02653440000, 0x103129aa0653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 0) [row356, row357] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 131], checked_leaf (checkRow_sound (codes := [0xe5331ac0513440000, 0x17585c640513440000, 0x21b15218713440000, 0x2991ca18293440000, 0x1ad90c2c04d3440000, 0x1309282c84d3440000, 0x12b86cc40693440000, 0x160874408ad3440000, 0x10cb9b940293440000, 0xee929060693440000, 0xcac58e0293440000, 0x2992b118293440000, 0x17431b940293440000, 0x2532b0e0293440000, 0x128303b18293440000, 0x10d818b18293440000, 0x1609290c84d3440000, 0x16086ca584d3440000, 0x160b0c358693440000, 0x16601c2c8553440000, 0x174224358553440000, 0x163a0b908a93440000, 0x1ac62ccc4293440000, 0x1ac198ae0293440000, 0x128300d2b293440000, 0x2d328623293440000, 0x2c328943293440000, 0x128318b03293440000, 0x2c3288c5293440000, 0x128b18760293440000, 0x2c728ac4293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 133], checked_leaf (checkRow_sound (codes := [0x1a9d286a02d3440000, 0x17585c680313440000, 0x181b056a02d3440000, 0x144a5c098313440000, 0x1a0b286a02d3440000, 0x11d064148693440000, 0x11c3ad8c0293440000, 0xee9290e0293440000, 0x24344ad8293440000, 0x133b0d2c0893440000, 0x35863108693440000, 0x118b052c8893440000, 0x11e94ca40693440000, 0x10318d8e0293440000, 0x126ace340693440000, 0x26a21658893440000, 0x26a1a848713440000, 0x1a0a222c88d3440000, 0x24a5d818293440000, 0x1610e4a08693440000, 0x1609290886d3440000, 0x16112ea58893440000, 0x160b0c2d8a93440000, 0x16601c288753440000, 0x17522c2a06d3440000, 0x15d205908693440000, 0x16c634348693440000, 0x1a88184ccb53440000, 0x1698285086d3440000, 0x128300c6b893440000, 0x12d06060b893440000, 0x2c328843a93440000, 0x1688e0708a93440000, 0x2c760ac1893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 134], checked_leaf (checkRow_sound (codes := [0x175863280713440000, 0x29925058693440000, 0x1ad9216802d3440000, 0x12b8662c0a93440000, 0x35862608713440000, 0x160863148693440000, 0xf4171ae0293440000, 0xc5901360693440000, 0x12c1698d8293440000, 0x1767052e0293440000, 0x1a0705ae0293440000, 0x1a5065708693440000, 0x11e9652c0293440000, 0x10314e660893440000, 0x126af1ac0293440000, 0x26a21318693440000, 0x25a0b858893440000, 0x26a218c8693440000, 0x1a0a0b708893440000, 0x24a6c218693440000, 0x129a02708713440000, 0x160865298ad3440000, 0x135135318293440000, 0x160b21ad8293440000, 0x163a0b948893440000, 0x15d2058c8893440000, 0x16c0c3360293440000, 0x1a880274c753440000, 0x129803b08693440000, 0x2d328063693440000, 0x12d06010b693440000, 0x2ea600cc693440000, 0x1ab22014c693440000, 0x2ca250cc693440000, 0x12b160161693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 137], checked_leaf (checkRow_sound (codes := [0x1ad3286a02d3440000, 0x1ae90c6802d3440000, 0x1743107602d3440000, 0x1acc6c098313440000, 0x1309286882d3440000, 0x12b86ccc0293440000, 0x3585c408713440000, 0x15894c418313440000, 0x135aca8c0313440000, 0x10318d860693440000, 0x1663628c02d3440000, 0x25a0b918293440000, 0x26a1a8c8313440000, 0x2562b2a0313440000, 0x1a0a0ab18313440000, 0x129a18508713440000, 0x160931a886d3440000, 0x199b00a58893440000, 0x160b0cad8293440000, 0x16601c688353440000, 0x174224a98353440000, 0x15d801918293440000, 0x2c0358cb293440000, 0x16c0c8760293440000, 0x1a881854c753440000, 0x2d840b1c293440000, 0x2e700acc293440000, 0x2c86060d693440000, 0x2bd08ac4293440000, 0x2c708ac4293440000, 0x2c760b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 138], checked_leaf (checkRow_sound (codes := [0x15cd652c0293440000, 0xee9282e0293440000, 0x1a41652d8293440000, 0x2e7282e0293440000, 0x173921ac0293440000, 0x2b9288c8293440000, 0x358608c8693440000, 0x158960858293440000, 0x1358e5640293440000, 0x14318d660893440000, 0x1669517002d3440000, 0x26a23318293440000, 0x25a232e0293440000, 0x25625660293440000, 0x26a238c8293440000, 0x1a0a2c858293440000, 0x258e5218293440000, 0x12912c0c8693440000, 0x1609652982d3440000, 0x11d12c218293440000, 0x160a61ad8893440000, 0x165021748693440000, 0x163a0c948693440000, 0x163801868693440000, 0x16c1446882d3440000, 0x1ac8c4668293440000, 0x12d805318293440000, 0x1ad904343293440000, 0x16c10314b293440000, 0x2dd2006b293440000, 0x16e82006b293440000, 0x1289016852d3440000, 0x1283a012b293440000, 0x1a8b042982d3440000, 0x1a8a6011d293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 140], checked_leaf (checkRow_sound (codes := [0x1752e3340893440000, 0x298e5058893440000, 0x1ad8616808d3440000, 0x12b3662c0893440000, 0x358e2608313440000, 0x1a8b220c88d3440000, 0xe1d758c0293440000, 0xee9482e0893440000, 0x29958858893440000, 0x1339698c0293440000, 0x2b9488c8893440000, 0x359188c8293440000, 0x1a8b03708893440000, 0x106af1760293440000, 0x18305da60893440000, 0x1a512b318293440000, 0x16012b2e0293440000, 0x1a0ae1ae0293440000, 0x1a0a6b4e0313440000, 0x26ae9818293440000, 0x1607250c8293440000, 0x160975318293440000, 0x11896c218293440000, 0x174121ac8693440000, 0x16622c948693440000, 0x174c0c868693440000, 0x12880686b293440000, 0x2d943063293440000, 0x12d10310b293440000, 0x16c10812b293440000, 0x1288c5843293440000, 0x2c9030cd293440000, 0x1a830514c693440000, 0x128b03b08693440000, 0x2cb280cc693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 145], checked_leaf (checkRow_sound (codes := [0x1ad32b0a02d3440000, 0x2c32b0a02d3440000, 0x2c35c098313440000, 0x1ad90c6802d3440000, 0x2632b0a02d3440000, 0x17410c0982d3440000, 0x15c064158293440000, 0x1ac0756a02d3440000, 0x16414cad8293440000, 0x164b03358293440000, 0x12bd0e8c0293440000, 0x158904ac8293440000, 0x158960318293440000, 0x12e86a7002d3440000, 0x16094cd58293440000, 0x164065758293440000, 0x168063b18293440000, 0x2ea0a8e02d3440000, 0x168823948293440000, 0x1608232e8293440000, 0x16085ca98353440000, 0x1609286882d3440000, 0x16086ca982d3440000, 0x16112eb18293440000, 0x11d10d818293440000, 0x12c214ac3353440000, 0x12d808b18293440000, 0x12d808b18293440000, 0x12e908b83293440000, 0x128b0094b293440000, 0x16e82022b293440000, 0x1289086852d3440000, 0x168d0074c293440000, 0x168c60a1c293440000, 0x1a8b088982d3440000, 0x144665118293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 146], checked_leaf (checkRow_sound (codes := [0x12cce3340293440000, 0x144ae0298313440000, 0x174360a98313440000, 0x12b9662c0293440000, 0x1609a21482d3440000, 0x158962058313440000, 0x1a4adc380293440000, 0x15d918360293440000, 0x2c61c360293440000, 0x2d358898313440000, 0x25318760293440000, 0x17411c358293440000, 0x19d075518313440000, 0x12e7542c0313440000, 0x1031ac660293440000, 0x160d54a58313440000, 0x2ca23858293440000, 0x2ca1c858293440000, 0x2ea23660293440000, 0x1608146682d3440000, 0x1688255082d3440000, 0x12d0c4298313440000, 0x1640c3948293440000, 0x174d42858313440000, 0x11da02858313440000, 0x170d21ad8293440000, 0x166821a98353440000, 0x163a1c948293440000, 0x163a04858293440000, 0x15d804858293440000, 0x1289652c3293440000, 0x16c162058313440000, 0x174162058313440000, 0x1b5343883313440000, 0x1708202ab313440000, 0x16884482b293440000, 0x1708202ab313440000, 0x1b4a0482b293440000, 0x1a8a23298313440000, 0x168645898313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 148], checked_leaf (checkRow_sound (codes := [0x135b216802d3440000, 0x2c8e5058293440000, 0x174d60298313440000, 0x2c76a2202d3440000, 0x128b220582d3440000, 0x198962058313440000, 0xc5a34660293440000, 0x26a146602d3440000, 0x165a1c858293440000, 0x1cb48ae0293440000, 0x170a146602d3440000, 0x158941518313440000, 0x13515c2e0293440000, 0x25d142e82d3440000, 0x2414b958293440000, 0x2c15c858293440000, 0x2595c358293440000, 0x2cb4c5182d3440000, 0x34a216a02d3440000, 0x1a5b216802d3440000, 0x2cb088982d3440000, 0x1d9608c8293440000, 0x19d960858293440000, 0x105d222c52d3440000, 0x1689620c82d3440000, 0x1a8ba2058313440000, 0x10094b943293440000, 0x174b20a43293440000, 0x16c02182b293440000, 0x144b5c843293440000, 0x1a81602b3313440000, 0x144b6080b293440000, 0x144163358293440000, 0x18414c958293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 161], checked_leaf (checkRow_sound (codes := [0x14eb2b0604d3440000, 0xcb2b0604d3440000, 0x2532b0604d3440000, 0x1a53646404d3440000, 0x3585c608513440000, 0x1283640584d3440000, 0x1a8b240c84d3440000, 0x10cd5d840693440000, 0xcac4a60693440000, 0x1a531d840693440000, 0x2532b060693440000, 0x358630c8893440000, 0x128305858693440000, 0x1a8b20708693440000, 0x11e94d2c0893440000, 0x126ac9b00693440000, 0x26a1c2c8513440000, 0x26a216c8893440000, 0x1a0a217084d3440000, 0x1a0a0b908693440000, 0x1610e40c8a93440000, 0x1609087484d3440000, 0x16086c298ad3440000, 0x17410e358893440000, 0x11d10d218893440000, 0x12c631948693440000, 0x12c198868693440000, 0x1a881874c553440000, 0x1698288c84d3440000, 0x1ac818b08693440000, 0x168918948693440000, 0x1688e0948693440000, 0x1a890085d693440000, 0x16c0e0a0c693440000, 0x2cba07014d3440000, 0x16c120a194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261], checked_leaf (checkRow_sound (codes := [0x4da9d286a02d3440000, 0x6b7585c680313440000, 0x4d81b056a02d3440000, 0x6b44a5c098313440000, 0x1da0b286a02d3440000, 0x351d064148693440000, 0x451c3ad8c0293440001, 0x64ee9290e0293440000, 0x6424344ad8293440000, 0x5533b0d2c0893440000, 0x5435863108693440000, 0x5518b052c8893440000, 0x351e94ca40693440000, 0x350318d8e0293440000, 0x4526ace340693440000, 0x5426a21658893440000, 0x2a26a1a848713440000, 0x2ba0a222c88d3440000, 0x6424a5d818293440000, 0x55290e5808693440000, 0x3558931148693440000, 0x156112ea58893440000, 0x6560b0c2d8a93440000, 0x6b7501c288713440000, 0x355dc0c360693440000, 0x355d205908693440000, 0x656c634348693440000, 0x29688304ccad3440000, 0x3429940b0c693440000, 0x3528300c6b893440000, 0x552d06060b893440000, 0x342c328843a93440000, 0x35688e0708a93440000, 0x342c760ac1893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265], checked_leaf (checkRow_sound (codes := [0x4dad3286a02d3440000, 0x6bae90c6802d3440000, 0x2d743107602d3440000, 0x3bacc6c098313440000, 0x4d309286882d3440000, 0x452b86ccc0293440000, 0x2a2b86c408713440000, 0x2b5894c418313440000, 0x2b35aca8c0313440000, 0x350318d860693440000, 0x2b663628c02d3440000, 0x5425a0b918293440000, 0x2a26a1a8c8313440000, 0x262562b2a0313440000, 0x27a0a0ab18313440000, 0x2b29a18508713440000, 0x4760931a88753440006, 0x1599b00a58893440000, 0x6560b0cad8293440000, 0x4b6601c688353440000, 0x1774224a98353440000, 0x555d801918293440000, 0x542c0358cb293440000, 0x656c0c8760293440000, 0x29a881854c753440000, 0x542d840b1c293440000, 0x542e700acc293440000, 0x542c86060d693440000, 0x542bd08ac4293440000, 0x542c708ac4293440000, 0x342c760b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268], checked_leaf (checkRow_sound (codes := [0x45752e3340893440000, 0x54298e5058893440000, 0x6bad8616808d3440000, 0x452b3662c0893440000, 0x2a358e2608313440000, 0x35ab120ac8893440000, 0x32e1d758c0293440001, 0x64ee9482e0893440000, 0x6429958858893440000, 0x15339698c0293440000, 0x642b9488c8893440000, 0x54359188c8293440000, 0x55a8b03708893440000, 0x1506af1760293440000, 0x458305da60893440000, 0x15a512b318293440000, 0x156012b2e0293440000, 0x15a0ae1ae0293440000, 0x23a0a6b4e0313440000, 0x1426ae9818293440000, 0x55607250c8293440000, 0x1560975318293440000, 0x151896c218293440000, 0x5574121ac8693440000, 0x356622c948693440000, 0x3574c0c868693440000, 0x352880686b293440000, 0x642d943063293440000, 0x552d10310b293440000, 0x336c10812b293440000, 0x55288c5843293440000, 0x542c9030cd293440000, 0x35a830514c693440000, 0x3528b03b08693440000, 0x342cb280cc693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 0) [row342, row343, row344, row345, row346, row347, row348, row349, row350, row351, row352, row353, row354] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 131], checked_leaf (checkRow_sound (codes := [0x141b417204d3440000, 0x135a646404d3440000, 0x35b0d2204d3440000, 0x161501d606d3440000, 0x16652c1486d3440000, 0x1a5a644086d3440000, 0x258cd2204d3440000, 0x1608c8a604d3440000, 0x1658297084d3440000, 0x1668e8b084d3440000, 0x16c8143486d3440000, 0x1ae9484606d3440000, 0x1a8868b084d3440000, 0x1a89589484d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 134], checked_leaf (checkRow_sound (codes := [0x174521ac02d3440000, 0x255690e02d3440000, 0x2d9216102d3440000, 0x1a5b222c02d3440000, 0x3596a2202d3440000, 0x1a89682a02d3440000, 0x1059918e82d3440000, 0x14482baa02d3440000, 0x175a118e02d3440000, 0x160b633102d3440000, 0x1a582baa02d3440000, 0x1a89435602d3440000, 0x1351517202d3440000, 0x1408ab3602d3440000, 0x2c1517602d3440000, 0x2c0ab3602d3440000, 0x2512b4602d3440000, 0x1a81634602d3440000, 0x258e90a02d3440000, 0x1a8b022e02d3440000, 0x1758c23602d3440000, 0x1651023182d3440000, 0x160161aa02d3440000, 0x1ad1a3aa02d3440000, 0x12d014b182d3440000, 0x1a6b022e82d3440000, 0x1709423602d3440000, 0x1289452a02d3440000, 0x1a512baa02d3440000, 0x168813d602d3440000, 0x1688238422d3440000, 0x2ca238422d3440000, 0x144b448982d3440000, 0x130b2baa02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 138], checked_leaf (checkRow_sound (codes := [0x1358698806d3440000, 0x1748a82e02d3440000, 0x263283106d3440000, 0x166814b886d3440000, 0x16180d5a06d3440000, 0x253285086d3440000, 0x1a5d285086d3440000, 0x12e1517202d3440000, 0x100aac6602d3440000, 0x2e0a5a602d3440000, 0x1a0311b286d3440000, 0x16030d5606d3440000, 0x1a014c5086d3440000, 0x258690a06d3440000, 0x1609456882d3440000, 0x1669458886d3440000, 0x1ad92a8086d3440000, 0x1601632a02d3440000, 0x16514c8886d3440000, 0x1ac0158c88d3440000, 0x1ae0a52e02d3440000, 0x16c0a58c82d3440000, 0x1282149486d3440000, 0x1a88149486d3440000, 0x1689046422d3440000, 0x1289280ca2d3440000, 0x128d280622d3440000, 0x1289422e02d3440000, 0x1283300a52d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 140], checked_leaf (checkRow_sound (codes := [0x135323a802d3440000, 0x2dd290a02d3440000, 0x26b216102d3440000, 0x12eb226402d3440000, 0x25b226082d3440000, 0x1a5a6a0e02d3440000, 0x100751b202d3440000, 0x1a83557202d3440000, 0x1605617602d3440000, 0x247690a02d3440000, 0x1a476a0602d3440000, 0x25b222182d3440000, 0x1a5ac23602d3440000, 0x1a53046a82d3440000, 0x120b027482d3440000, 0x120a42ae02d3440000, 0x130b017022d3440000, 0x160b023182d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 146], checked_leaf (checkRow_sound (codes := [0x135b232802d3440000, 0x1755282e02d3440000, 0x166b206502d3440000, 0x1a5b222c02d3440000, 0x1a5b220c82d3440000, 0x1a536a0e02d3440000, 0x14481d2a02d3440000, 0x35a2c2a02d3440000, 0x2d9188502d3440000, 0x31d604e02d3440000, 0x1a8a252a02d3440000, 0x1283435602d3440000, 0x1350ac6602d3440000, 0x2c1556602d3440000, 0x2c09da602d3440000, 0x2511d4602d3440000, 0x1681946602d3440000, 0x2cb5c5082d3440000, 0x25a232a02d3440000, 0x1acb232802d3440000, 0x16515c8882d3440000, 0x1650148582d3440000, 0x12d013a602d3440000, 0x1a1b046a82d3440000, 0x1a0b058882d3440000, 0x120b42a602d3440000, 0x16111daa02d3440000, 0x1281652a02d3440000, 0x120213d602d3440000, 0x128c1c8422d3440000, 0x2cd053022d3440000, 0x128a1c80a2d3440000, 0x105a222e02d3440000, 0x1443448982d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 148], checked_leaf (checkRow_sound (codes := [0x132b21ac02d3440000, 0x3296e0602d3440000, 0x2c9652102d3440000, 0x2cd6a2202d3440000, 0x174d6a0602d3440000, 0x12ed6a0602d3440000, 0x1287553202d3440000, 0x28d553202d3440000, 0x35d543602d3440000, 0x343750a02d3440000, 0x1a436a8c02d3440000, 0x2c96a8082d3440000, 0x128ac2a602d3440000, 0x166d6a2202d3440000, 0x1ae942a602d3440000, 0x125d6a0602d3440000, 0x1b49683022d3440000, 0x128d623602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 162], checked_leaf (checkRow_sound (codes := [0x1b43652c04d3440000, 0xe96e0604d3440000, 0x174960ac84d3440000, 0x253256084d3440000, 0x1a43650c84d3440000, 0x1a5d250c84d3440000, 0x1749482e04d3440000, 0x2ea652e04d3440000, 0x2cb088c84d3440000, 0x2c3189484d3440000, 0x2c961ac84d3440000, 0x2e9639484d3440000, 0x100b4c6604d3440000, 0x2c05da604d3440000, 0x250656604d3440000, 0x2514c8c84d3440000, 0x268656684d3440000, 0x2585d9484d3440000, 0x1a00652e04d3440000, 0x1a4a652c04d3440000, 0x1740658c84d3440000, 0x16500c8584d3440000, 0x1ad9608c84d3440000, 0x1ae0652e04d3440000, 0x16c10d8c84d3440000, 0x12821c9484d3440000, 0x168121ac84d3440000, 0x1a88239484d3440000, 0x105b20ac84d3440000, 0x105960a584d3440000, 0x174b20ac14d3440000, 0x16c0258194d3440000, 0x1749607414d3440000, 0x1449588294d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259], checked_leaf (checkRow_sound (codes := [0x1d41b417204d3440000, 0x3b35a646404d3440000, 0x340e52dc202d3440000, 0x34215356202d3440000, 0x35a152cac02d3440000, 0x6730a641484d3440000, 0x56258cd2204d3440000, 0x57608c8a604d3440000, 0x3c2c9616084d3440000, 0x17668e8b084d3440000, 0x576c8343484d3440000, 0x67ae948a604d3440000, 0x67a8868b084d3440000, 0x17a89589484d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266], checked_leaf (checkRow_sound (codes := [0x2b749542c02d3440000, 0x65748a82e02d3440000, 0x6624d283502d3440000, 0x55ac8a1ac02d3440000, 0x642c8a88c82d3440000, 0x3435950a602d3440000, 0x3536b50a602d3440000, 0x29409556602d3440000, 0x3500aac6602d3440000, 0x342e0a5a602d3440000, 0x282c1556602d3440000, 0x34250ac8c82d3440000, 0x35a80a5a602d3440000, 0x66269690a02d3440000, 0x3b28b046882d3440000, 0x67a5b252802d3440000, 0x2b2d1422e02d3440000, 0x3b601632a02d3440000, 0x62298a8ae02d3440000, 0x3329015ae02d3440000, 0x472c1a62a82d3440000, 0x656c0a58c82d3440000, 0x3570815a602d3440000, 0x3520a15a602d3440000, 0x3b689046422d3440000, 0x39289280ca2d3440000, 0x662cc2c8422d3440000, 0x2b289422e02d3440000, 0x23853a5aa02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 0) [row332, row333, row334, row335, row336, row337, row338, row339, row340] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 131], checked_leaf (checkRow_sound (codes := [0x1753282e04d3440000, 0x2c3282e04d3440000, 0x17494c2c04d3440000, 0x353152206d3440000, 0x134a5ca404d3440000, 0x1849282c84d3440000, 0x1ac94c4406d3440000, 0x105a644086d3440000, 0x1029a91086d3440000, 0x1a995d2204d3440000, 0x1608685086d3440000, 0x1658298c84d3440000, 0x16e858460ad3440000, 0x12e948b084d3440000, 0x12e948a604d3440000, 0x2c880b0d6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 134], checked_leaf (checkRow_sound (codes := [0x1749616802d3440000, 0x134a652806d3440000, 0x1859202d02d3440000, 0x1ac9622c02d3440000, 0x2c322a086d3440000, 0x105a620c88d3440000, 0x126a61a806d3440000, 0x1748652806d3440000, 0x2c9412a06d3440000, 0x1858292a06d3440000, 0x1859018506d3440000, 0x1849418886d3440000, 0x1283055086d3440000, 0x102d752e02d3440000, 0x1751918e02d3440000, 0x16e0ac2e02d3440000, 0x210a5a606d3440000, 0x2510d4606d3440000, 0x1a510d5086d3440000, 0x1608611506d3440000, 0x10896a1086d3440000, 0x1352028c88d3440000, 0x1a55252c02d3440000, 0x1a8b01aa02d3440000, 0x1608458886d3440000, 0x16e8423606d3440000, 0x2992a8086d3440000, 0x16514c8886d3440000, 0x1690158c88d3440000, 0x1443549486d3440000, 0x1019509486d3440000, 0x12890806a6d3440000, 0x16c10810a6d3440000, 0x1ad10508c6d3440000, 0x128b280a16d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 138], checked_leaf (checkRow_sound (codes := [0x1650f52a02d3440000, 0x1748e52802d3440000, 0x2ea842e02d3440000, 0x1349696802d3440000, 0x145a232a02d3440000, 0x1859038502d3440000, 0x1ac8a52c02d3440000, 0x1849438882d3440000, 0x160b434602d3440000, 0x144b108582d3440000, 0x146ad19602d3440000, 0x16e0d58602d3440000, 0x1290acae02d3440000, 0x21154ae02d3440000, 0x250a33602d3440000, 0x2d1958602d3440000, 0x2c1635082d3440000, 0x1a8b634602d3440000, 0x1288e91102d3440000, 0x128aea0602d3440000, 0x26aea2202d3440000, 0x12852c2182d3440000, 0x1b58e90a02d3440000, 0x1609428c82d3440000, 0x16e8c23602d3440000, 0x16c1023182d3440000, 0x18816c6a02d3440000, 0x1a80ac2e02d3440000, 0x298a8ae02d3440000, 0x21b15b182d3440000, 0x174b04a882d3440000, 0x171942ae02d3440000, 0x12e9422e02d3440000, 0x1750a98e02d3440000, 0x161c13d602d3440000, 0x16cd018c22d3440000, 0x16882380a2d3440000, 0x2ca238422d3440000, 0x1058a82e02d3440000, 0x10032baa02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 140], checked_leaf (checkRow_sound (codes := [0x172b2c6402d3440000, 0x1ad8e98802d3440000, 0x258e98102d3440000, 0x1a58ea8402d3440000, 0x2c8ea8082d3440000, 0x14486a1182d3440000, 0x1b1b158c02d3440000, 0x1b0ad19602d3440000, 0x1b03558e02d3440000, 0x1b05698e02d3440000, 0x129104ad02d3440000, 0x12a104ac82d3440000, 0x1ae322ac02d3440000, 0x142b252182d3440000, 0x1acae90a02d3440000, 0x1acaea0602d3440000, 0x1b4ac23602d3440000, 0x2cb223582d3440000, 0x17436a0e02d3440000, 0x144b22ac82d3440000, 0x1b4a42ae02d3440000, 0x144b21ac22d3440000, 0x1b4a852e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 146], checked_leaf (checkRow_sound (codes := [0x1ac8e52802d3440000, 0x1a58e52802d3440000, 0x106b202d02d3440000, 0x135b222c02d3440000, 0x105b220c82d3440000, 0x144b220582d3440000, 0x134aec2802d3440000, 0x146a232a02d3440000, 0x175b142c02d3440000, 0x181a23aa02d3440000, 0x253608d02d3440000, 0x29d284e02d3440000, 0x1a8a252a02d3440000, 0x1603445182d3440000, 0x136b142c02d3440000, 0x1350ac2e02d3440000, 0x251542e02d3440000, 0x1b0aa3a602d3440000, 0x1b0b634602d3440000, 0x1a8b542e02d3440000, 0x2cb635082d3440000, 0x12d1042d02d3440000, 0x1351028c82d3440000, 0x1a4aea8402d3440000, 0x12d8028582d3440000, 0x1a816c2a02d3440000, 0x1acb216802d3440000, 0x1651638882d3440000, 0x1ac013a602d3440000, 0x16c0148582d3440000, 0x175b022e02d3440000, 0x105b250882d3440000, 0x1b4342ae02d3440000, 0x1b50ac2e02d3440000, 0x1ac213d602d3440000, 0x16cc238422d3440000, 0x2cb042c22d3440000, 0x16882380a2d3440000, 0x105a222e02d3440000, 0x1b422baa02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 148], checked_leaf (checkRow_sound (codes := [0x176b216802d3440000, 0x1a29652c02d3440000, 0x105b202d02d3440000, 0x25aea2202d3440000, 0x1858ea0602d3440000, 0x184b220582d3440000, 0x1703558e02d3440000, 0x20a54ae02d3440000, 0x1a856c2e02d3440000, 0x1858c52a02d3440000, 0x1a436a8c02d3440000, 0x128b028c82d3440000, 0x1a0b028582d3440000, 0x174a42ae02d3440000, 0x104a6a0e02d3440000, 0x144b220c82d3440000, 0x24b052c22d3440000, 0x100aa52e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 162], checked_leaf (checkRow_sound (codes := [0x1ac8617404d3440000, 0x1353252c04d3440000, 0x1a58652c04d3440000, 0x128320ac84d3440000, 0x1053250c84d3440000, 0x1058650584d3440000, 0x134a61ac04d3440000, 0x1749482e04d3440000, 0x359482e04d3440000, 0x146a61ae04d3440000, 0x2c9488c84d3440000, 0x2c3608c84d3440000, 0x144821ac84d3440000, 0x144b018584d3440000, 0x1719652c04d3440000, 0x16e1612e04d3440000, 0x2112ba604d3440000, 0x2d1252c84d3440000, 0x2510b9484d3440000, 0x2dc652e04d3440000, 0x2d8639484d3440000, 0x108b2c0c84d3440000, 0x129104ac84d3440000, 0x1a4a6c2c04d3440000, 0x12886c2184d3440000, 0x160121ac84d3440000, 0x1a1b21ac04d3440000, 0x1740658c84d3440000, 0x299608c84d3440000, 0x16c00c8584d3440000, 0x12e1252c84d3440000, 0x1443639484d3440000, 0x101a252e04d3440000, 0x1019439484d3440000, 0x105b20ac84d3440000, 0x105960ac84d3440000, 0x105a20ae14d3440000, 0x1740238294d3440000, 0x105160ae14d3440000, 0x1441638294d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 164], checked_leaf (checkRow_sound (codes := [0x1ad8616808d3440000, 0xdaec2108d3440000, 0x2d9aa8c88d3440000, 0x29aea8088d3440000, 0x352f2b088d3440000, 0x35b32b088d3440000, 0x2e2d1a048d3440000, 0x28b142c88d3440000, 0x2db118c88d3440000, 0x1052c2b088d3440000, 0x174d428c88d3440000, 0x1489428c88d3440000, 0x1688423188d3440000, 0x2e8042ca8d3440000, 0x299442c28d3440000, 0x30b2a8c18d3440000, 0x3596a8c18d3440000, 0x2d9428c18d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 0) [row323, row324, row325, row326, row327, row328, row329, row330] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 133], checked_leaf (checkRow_sound (codes := [0x10e35b880b13440000, 0x12ccca340713440000, 0xc59416a0313440000, 0x22a442d8b13440000, 0x29942858713440000, 0x19d86a8c0313440000, 0x160943250713440000, 0x12b98a2c0b13440000, 0x35853108713440000, 0x1708c4288713440000, 0x175229884713440000, 0x165218898313440000, 0x15c228850713440000, 0x161a184c8913440000, 0x163a29688913440000, 0x15c5a8b08713440000, 0x161a158d8313440000, 0x165058898313440000, 0x163a29688913440000, 0x15c228508713440000, 0x16d0c8284713440000, 0x168948284713440000, 0x175858284713440000, 0x15894028c713440000, 0x1752e8284713440000, 0x14531500c713440000, 0x12d0582d0913440000, 0x12d61d288913440000, 0x1a8a184ccb13440000, 0x169628508713440000, 0x16e814348713440000, 0x12d0584c8913440000, 0x1a9948883b13440000, 0x1a894088bb13440000, 0x12d05060b913440000, 0x2cb48883313440000, 0x16c0404cb913440000, 0x1ab328508713440000, 0x1687088c2313440000, 0x2c7488c2313440000, 0x168d18508713440000, 0x2c7684c1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 134], checked_leaf (checkRow_sound (codes := [0x1ad0d9ca0313440000, 0x1758e1680313440000, 0xc59412a0713440000, 0x180ae96a0313440000, 0x144a21698313440000, 0x1a4b43298313440000, 0x128b032d0313440000, 0x1a0b436a0313440000, 0x11d045508713440000, 0x165204298713440000, 0x174a01750313440000, 0x161a02708713440000, 0x163a05298313440000, 0x166583b08713440000, 0x165044298713440000, 0x1750416a0713440000, 0x166045688713440000, 0x175243aa0713440000, 0x15d202b08713440000, 0x16d0c1684313440000, 0x168941684313440000, 0x158b4808c713440000, 0x15831014c713440000, 0x128a06313313440000, 0x16a0c3360313440000, 0x1a8a0274c713440000, 0x129a02b08713440000, 0x1a82456a0713440000, 0x1ad242760713440000, 0x12d042708713440000, 0x16c043888713440000, 0x1a83480a3713440000, 0x12d05010b713440000, 0x2ea500cc713440000, 0x1ab21014c713440000, 0x2cae8062313440000, 0x2cb2805a313440000, 0x2ca150cc713440000, 0x12b1680a1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 137], checked_leaf (checkRow_sound (codes := [0x14d631a84713440000, 0x15ca088d0313440000, 0x161a18508713440000, 0x15d235684313440000, 0x15ca40518313440000, 0x161a152d8913440000, 0x1640582a8713440000, 0x163068a88713440000, 0x163a29888713440000, 0x163808468713440000, 0x16d0c8684313440000, 0x168948684313440000, 0x175858684313440000, 0x15894068c313440000, 0x15dc88744313440000, 0x15d11101c313440000, 0x1690e88d0313440000, 0x16e614748313440000, 0x16a0c8760313440000, 0x1a8a1854c713440000, 0x2da4051c313440000, 0x168868898313440000, 0x16e814748313440000, 0x16bc684e0313440000, 0x12d058508713440000, 0x12d108558313440000, 0x2c6406a5313440000, 0x16c04050b713440000, 0x2e94088b313440000, 0x2c85060d713440000, 0x2cb48883313440000, 0x16b1008ca313440000, 0x2cae8222313440000, 0x2b9488c2313440000, 0x2c7484c4313440000, 0x2c768501713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 140], checked_leaf (checkRow_sound (codes := [0x131adca80313440000, 0x1ac7a1680313440000, 0xc5a0b2a0913440000, 0x2522c698313440000, 0x1a535c280713440000, 0x25a58898313440000, 0x16081d2d0313440000, 0x12bc51ac0913440000, 0x198a0b888913440000, 0x358988c8313440000, 0x2bdab508913440000, 0x1750c1898313440000, 0x1650c1710313440000, 0x1650c2708313440000, 0x162d43b08713440000, 0x15aa05318313440000, 0x16e2c4298913440000, 0x1743818a8713440000, 0x174343888713440000, 0x166342b08713440000, 0x174c42328713440000, 0x170a41a84713440000, 0x170201cac713440000, 0x170601a8c713440000, 0x1462a814c713440000, 0x170c8806c713440000, 0x168344298913440000, 0x16b382760313440000, 0x12d0c2708313440000, 0x12d042b18313440000, 0x1282058ab313440000, 0x128c018ab313440000, 0x1a8a430a3313440000, 0x12d08310b313440000, 0x16c08812b313440000, 0x2ca02663313440000, 0x16c00270b313440000, 0x1ac342948713440000, 0x128ac1883313440000, 0x2c8830cd313440000, 0x1a828514c713440000, 0x1688c18c2313440000, 0x16c0430e2313440000, 0x128ac2b08713440000, 0x2cae808c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 145], checked_leaf (checkRow_sound (codes := [0x1ab0756a0313440000, 0x12ccca740313440000, 0x16214cad8313440000, 0x144a0c698313440000, 0x1a522d898313440000, 0x164a83358313440000, 0x1609432d0313440000, 0x12b98aac0313440000, 0x1708c4688313440000, 0x158950318313440000, 0x17522c684313440000, 0x165218298913440000, 0x161a18710313440000, 0x173a2bc84313440000, 0x143c4089d313440000, 0x174558748913440000, 0x159d40518313440000, 0x161a142d8b13440000, 0x165058298913440000, 0x1640586a8313440000, 0x163a2b888313440000, 0x174268a98913440000, 0x15c2284c8913440000, 0x15d808518313440000, 0x12d058710313440000, 0x12d214ac3313440000, 0x1696284c8913440000, 0x12da08518313440000, 0x168868298913440000, 0x16e811748913440000, 0x16b0684c8913440000, 0x16e108458913440000, 0x1a9948a83913440000, 0x1a8940a8b913440000, 0x2cb48283913440000, 0x1ad11500b913440000, 0x1ac948a98313440000, 0x1ab3284c8913440000, 0x1288c8685313440000, 0x168cc068c313440000, 0x1a831500b913440000, 0x128708742313440000, 0x2c728742313440000, 0x2cb2821a313440000, 0x1a8ac8898313440000, 0x168d184c8913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 148], checked_leaf (checkRow_sound (codes := [0x174754640313440000, 0xecd486a0313440000, 0x35614660313440000, 0x2ca14658313440000, 0x1a5ad4640313440000, 0x2c558858313440000, 0x1d9488d0313440000, 0x252e84c8913440000, 0x12841d858313440000, 0x198941518313440000, 0x1602c4a98313440000, 0x1602c46a8313440000, 0x174345898313440000, 0x15c1428c8313440000, 0x15d042318913440000, 0x170741684313440000, 0x174ac3a44313440000, 0x174ac1684313440000, 0x15e541ac4313440000, 0x14574809c313440000, 0x1458a80cc313440000, 0x1588a805c313440000, 0x1687442d0313440000, 0x1aa7458c8913440000, 0x16b1428c8313440000, 0x12d042b18313440000, 0x1a9345898913440000, 0x16b382748913440000, 0x1ab342ac8913440000, 0x1ad242b18913440000, 0x1aca44a83313440000, 0x16828314b913440000, 0x2ea45283913440000, 0x2dca818b913440000, 0x16e2c28c8913440000, 0x1aca45898313440000, 0x1ab9428c8313440000, 0x16829810b913440000, 0x2cd44283313440000, 0x1a88a810b313440000, 0x2b9442c2313440000, 0x2cb4811a313440000, 0x2eac28c1913440000, 0x16c0c5099913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 161], checked_leaf (checkRow_sound (codes := [0x10e35ca80713440000, 0x12ccc9740513440000, 0x22a41ad8913440000, 0x29944658513440000, 0x19d86c2c0513440000, 0x12b989ac0513440000, 0x130941688713440000, 0x358530c8913440000, 0x1608c1748513440000, 0x1a8b10708713440000, 0x15d20ca84713440000, 0x161a18708513440000, 0x163a0b888b13440000, 0x165218888713440000, 0x174558948713440000, 0x15ca40858513440000, 0x161a2c2d8513440000, 0x165058748513440000, 0x163a0b948513440000, 0x174268898b13440000, 0x15c2288c8513440000, 0x15d808318513440000, 0x12d629888713440000, 0x16b068688913440000, 0x1a8a1874c513440000, 0x1696288c8513440000, 0x12da08318513440000, 0x16c621ac8513440000, 0x16bc682e0513440000, 0x12d058708513440000, 0x16b0688c8513440000, 0x12d108a58513440000, 0x12bd488c8513440000, 0x16c04070b513440000, 0x12ed48398513440000, 0x1ab3288c8513440000, 0x1a8ac8298913440000, 0x1688d8948513440000, 0x2cce8681b13440000, 0x16c0d8a0c513440000, 0x2c768701513440000, 0x16c118a19513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164], checked_leaf (checkRow_sound (codes := [0x135669880713440000, 0x16c458360713440000, 0xda14658913440000, 0x26358310713440000, 0x166154ac8713440000, 0x1610754e0713440000, 0x2c298948713440000, 0x1a5a118c8713440000, 0x1a5d43508713440000, 0x1682c4298913440000, 0x160345688713440000, 0x171345898913440000, 0x1591428c8913440000, 0x15d042318913440000, 0x144343284713440000, 0x144a43284713440000, 0x146a03a8c713440000, 0x145a5808c713440000, 0x1418a814c713440000, 0x1458860cc713440000, 0x16e3422e0713440000, 0x128342708713440000, 0x1683428c8713440000, 0x1a8242b18913440000, 0x1a80442ab913440000, 0x1a8a0b08b913440000, 0x16828314b913440000, 0x2da44283913440000, 0x1a8ca810b913440000, 0x168844642713440000, 0x1289480ca713440000, 0x2cc45302713440000, 0x2ca5810a713440000, 0x1a8ac4a88713440000, 0x168982948713440000, 0x2ca422c4713440000, 0x1ac08514c713440000, 0x2cb42701713440000, 0x16e0c5099913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 168], checked_leaf (checkRow_sound (codes := [0x1682f52a0713440000, 0x1742e5280713440000, 0x2ca0b2a0713440000, 0x134a69680713440000, 0x18514b2a0713440000, 0x18580b850713440000, 0x1ac4652c0713440000, 0x184a0b888713440000, 0x2e298708913440000, 0x1054298c8713440000, 0x144a81858713440000, 0x1650442d0713440000, 0x14a1458c8713440000, 0x1691828c8713440000, 0x166ac2948713440000, 0x165202858713440000, 0x1602c18a8713440000, 0x1603428c8713440000, 0x16e2c2360713440000, 0x1611428c8713440000, 0x16c042318713440000, 0x1442016ac713440000, 0x144a0168c713440000, 0x16e441744713440000, 0x145a4308c713440000, 0x1698a80cc713440000, 0x16888805c713440000, 0x12ea45888713440000, 0x1acc42868713440000, 0x12ea452a0713440000, 0x1a99428c8713440000, 0x2ea0528c713440000, 0x1a8c8106c713440000, 0x2ea45284713440000, 0x1a908314c713440000, 0x1688042ca713440000, 0x12884306a713440000, 0x2ca442c2713440000, 0x16c04310a713440000, 0x2c4058cd713440000, 0x1ad884ac8713440000, 0x2dc422c4713440000, 0x1ad02b08c713440000, 0x2cb428c1713440000, 0x128b430a1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 193], checked_leaf (checkRow_sound (codes := [0x252a1618b13440000, 0x22a5c218b13440000, 0x35ac98d0b13440000, 0x35a5a644b13440000, 0x2ba8c608b13440000, 0x2ab8c218b13440000, 0x357420ccb13440000, 0x347aa8c8b13440000, 0x2170b0a8b13440000, 0x2535c058b13440000, 0x2c2ee858b13440000, 0x2b86c688b13440000, 0x2b90b088b13440000, 0x3594c298b13440000, 0x1d31a808b13440000, 0x33b2a8c8b13440000, 0x2d2c16a0b13440000, 0x2c344658b13440000, 0x253ab858b13440000, 0x34b59688b13440000, 0x34b4c298b13440000, 0x2394b088b13440000, 0x1d3150c8b13440000, 0x33955708b13440000, 0x1003ae843b13440000, 0x106a31883b13440000, 0x140d4c283b13440000, 0x105b8a303b13440000, 0x101d4210bb13440000, 0x5c6a843b13440000, 0x14422e843b13440000, 0x1408a160bb13440000, 0x18594c283b13440000, 0x100b0a2c3b13440000, 0x14406a80bb13440000, 0x6b0a843b13440000, 0x1053a8843b13440000, 0x184b4c283b13440000, 0x1008a960bb13440000, 0x100b11643b13440000, 0x1050a980bb13440000, 0x6955243b13440000, 0x10574b888b13440000, 0x105b0a643b13440000, 0x14485b088b13440000, 0x10332a0c8b13440000, 0x1446ec288b13440000, 0x105b13243b13440000, 0x1448c1688b13440000, 0x10531500bb13440000, 0x14695c2c8b13440000, 0x106b296c8b13440000, 0x103a298c8b13440000, 0x105c2e258b13440000, 0x1858c8298b13440000, 0x1439508c8b13440000, 0x18580b298b13440000, 0x103b05688b13440000, 0x10515a8c8b13440000, 0x105059a98b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 0) [row312, row313, row314, row315, row316, row317, row318, row319, row320, row321] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 262], checked_leaf (checkRow_sound (codes := [0x2d8dd15620653440000, 0x2cee9152202d3440000, 0x34ee2acac0853440000, 0x2c0d915620653440000, 0x54298a4a18653440000, 0x55a1aa4ac0653440000, 0x2b742e44c0a53440000, 0x2b282ec418853440000, 0x658c42bd60653440000, 0x26ee32ab00653440000, 0x64c6910260ad3440000, 0x654c42b960653440000, 0x2b419028d8a53440000, 0x6599d10b60653440000, 0x6560310ae0653440000, 0x2d08b540d8853440000, 0x650d500b18653440000, 0x2b5eb004602d3440000, 0x2d64215858ad3440000, 0x6565108858753440000, 0x655e1083a0ad3440000, 0x2b5c108508ad3440000, 0x2373308560ad3440000, 0x65605643582d3440000, 0x65650242d8353440000, 0x6573811908ad3440000, 0x282cb804ec653440000, 0x65a8708a60ad3440000, 0x2b6e708460ad3440000, 0x2b6b108508ad3440000, 0x642d315023653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266], checked_leaf (checkRow_sound (codes := [0x450c5ad8c0653440001, 0x2b6632a8c0653440000, 0x64ee9150602d3440000, 0x2a0cd428e0653440000, 0x2ba1b2a8c0653440000, 0x6429915118653440000, 0x5574313940653440000, 0x64253150e0653440000, 0x454e558958853440001, 0x155e528a602d3440001, 0x2d64a158582d3440000, 0x655c128a602d3440000, 0x555c1303282d3440000, 0x2b5c1285082d3440000, 0x23733285602d3440000, 0x656054c3588d3440000, 0x655c00c3a88d3440000, 0x555c0143488d3440000, 0x6573811b088d3440000, 0x2b2cc168682d3440000, 0x652c428b082d3440000, 0x65ac7283442d3440000, 0x55ad710a442d3440000, 0x642d71500c2d3440000, 0x2b2e7285082d3440000, 0x2b2bd284602d3440000, 0x55287103052d3440000, 0x2b287284602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 268], checked_leaf (checkRow_sound (codes := [0x2dae715620253440000, 0x1cf1b152208d3440000, 0x34ee564ac0253440000, 0x542951ca18853440000, 0x2c29915618853440000, 0x55a151cac0a53440000, 0x2c25715620253440000, 0x2b7472c4c0253440000, 0x2d059540d8253440000, 0x6575858858953440000, 0x55748703286d3440000, 0x2b748685086d3440000, 0x65a8868a606d3440000, 0x2d2d8153086d3440000, 0x2b6e8684606d3440000, 0x2a2c9404e3253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274], checked_leaf (checkRow_sound (codes := [0x2d5eb152202d3440000, 0x55356a4a402d3440000, 0x2c24b152182d3440000, 0x45446ad0602d3440000, 0x2c2e7152202d3440000, 0x45a46aca402d3440000, 0x2ba3b644402d3440000, 0x2b18b644082d3440000, 0x551e5658402d3440001, 0x65757540602d3440000, 0x2a2dd028582d3440000, 0x2a357428602d3440000, 0x2bad7628402d3440000, 0x2398384b602d3440000, 0x22333ac0a02d3440000, 0x2b731428602d3440000, 0x2d58b150602d3440000, 0x655c428a602d3440000, 0x2d58b150602d3440000, 0x2b1ea205082d3440000, 0x6425504a582d3440000, 0x659e02d3202d3440000, 0x659d02d8602d3440000, 0x6433b54a602d3440000, 0x6573814b082d3440000, 0x2b2ea244432d3440000, 0x65a8728a602d3440000, 0x29267604682d3440000, 0x2b631605082d3440000, 0x656062d8602d3440000, 0x43633951602d3440000, 0x552b014a602d3440000, 0x2b73b604602d3440000, 0x2b439644082d3440000, 0x55b3a158602d3440000, 0x2b057444602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276], checked_leaf (checkRow_sound (codes := [0x2cc4b10ae0253440000, 0x34f452cac0253440000, 0x2d5cb10ae0253440000, 0x542c51ca18253440000, 0x2d9c910ae8253440000, 0x357452c158253440000, 0x2b28764418253440000, 0x2da3a14ae0253440000, 0x642c95d818253440000, 0x65ac8ed818253440000, 0x2d9da14ae0253440000, 0x2b35d60518253440000, 0x3586d4415c253440000, 0x2b6cd2c418253440000, 0x2b44d2c418253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290], checked_leaf (checkRow_sound (codes := [0x2d4eb15620653440000, 0x34ee364ac0453440000, 0x2c0cb15620653440000, 0x542991ca18453440000, 0x55a1b1cac0453440000, 0x2c25315620653440000, 0x2b7432c4c0653440000, 0x2b28364418653440000, 0x450cb9b940453440001, 0x64ee9290604d3440000, 0x2a0cd428e0653440000, 0x642992b118453440000, 0x557431b940453440000, 0x642532b0e0453440000, 0x5528303b18453440000, 0x650d818b18453440000, 0x55189a91084d3440000, 0x659d808a604d3440000, 0x6560b0c3584d3440000, 0x555c0243484d3440000, 0x157322c3604d3440000, 0x657380cb084d3440000, 0x2bac614cc4a53440000, 0x55ac198ae0453440000, 0x3528300d2b453440000, 0x642d328623453440000, 0x342c328943453440000, 0x5528318b03453440000, 0x342c3288c5453440000, 0x5528b18760453440000, 0x342c728ac4453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292], checked_leaf (checkRow_sound (codes := [0x55463819606d3440000, 0x45b446ca406d3440000, 0x340e52dc20653440000, 0x1561501d606d3440000, 0x156652c1486d3440000, 0x2ba5a644086d3440000, 0x642694d2206d3440000, 0x27608c8460753440000, 0x2d748119486d3440000, 0x19649a85486d3440000, 0x2d6c8143486d3440000, 0x2bae9484606d3440000, 0x2b688685086d3440000, 0x142c880b0d6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296], checked_leaf (checkRow_sound (codes := [0x2db1b152206d3440000, 0x1d8cb152206d3440000, 0x35ac50c2c0753440000, 0x2c353152206d3440000, 0x5535464a406d3440000, 0x2c2c9152086d3440000, 0x2bac94c4406d3440000, 0x2b05a644086d3440000, 0x2d059511086d3440000, 0x65a8b083606d3440000, 0x2b608685086d3440000, 0x2d748119486d3440000, 0x276e858460753440000, 0x2b2e9485086d3440000, 0x2b2e9484606d3440000, 0x142c880b0d6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322], checked_leaf (checkRow_sound (codes := [0x450ab9b940853440001, 0x2b718ea8c0853440000, 0x64ee8a90608d3440000, 0x2a0eac28e0853440000, 0x2a299428d8853440000, 0x2ba1b5a8c0853440000, 0x64298ab118853440000, 0x2b742ea8c0853440000, 0x64252ab0e0853440000, 0x5528283b18853440000, 0x2d5d2119448d3440000, 0x654aa18958853440000, 0x2b73a168c4853440000, 0x3562c28b18853440000, 0x2d61a158588d3440000, 0x6565058858953440000, 0x555c0703288d3440000, 0x2b5c0685088d3440000, 0x2d738119488d3440000, 0x23732685608d3440000, 0x656a0c82c4953440000, 0x65589483448d3440000, 0x555e8703448d3440000, 0x555888034c8d3440000, 0x15732a83448d3440000, 0x6573088a0c8d3440000, 0x2bad614cc4853440000, 0x55aa198ae0853440000, 0x65a8668a608d3440000, 0x2d2d6153088d3440000, 0x2b6e6684608d3440000, 0x2b6b0685088d3440000, 0x3528380b2b853440000, 0x3528280d2b853440000, 0x642d2a8623853440000, 0x342c2a8943853440000, 0x2a2c3404e3853440000, 0x2a2c38051d853440000, 0x5528298b03853440000, 0x342c2a88c5853440000, 0x2728758560853440000, 0x2a2cae84c4853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 0) [row302, row303, row304, row305, row306, row307, row308, row309, row310] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 259], checked_leaf (checkRow_sound (codes := [0x38f4c2d2e0453440000, 0x6bae91b840453440000, 0x66c5928660453440000, 0x638ca1b960453440000, 0x57acd04358453440000, 0x679dd28660453440000, 0x292b932340653440000, 0x69309286c8453440000, 0x1d28b1d318453440001, 0x1d6072ca58453440001, 0x2d64a15858653440000, 0x6b65118858453440000, 0x59641182e8453440000, 0x3963128ac8453440000, 0x3374328b18453440000, 0x656054c358713440000, 0x4b6400c2e84d3440000, 0x476302c3484d3440000, 0x6763a299084d3440000, 0x2d2ca15843653440000, 0x6b6c6288c8453440000, 0x33a9928943453440000, 0x392e928a43453440000, 0x692892860b453440000, 0x6b689008cb453440000, 0x39ac928a58453440000, 0x59289182c5453440000, 0x6ba8b18858453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 261], checked_leaf (checkRow_sound (codes := [0x38f4c2d2a0653440000, 0x6bae91b880253440000, 0x66c59286a0253440000, 0x657441b960253440000, 0x57acd04298a53440000, 0x5798b20710253440000, 0x292b9322c0a53440000, 0x54358621086d3440000, 0x553551cac0253440000, 0x2b031aa2e0853440000, 0x3543191ae0313440000, 0x2b66d1a2c0853440000, 0x5426a14658853440000, 0x2a25a222d8853440000, 0x3425614ae0253440000, 0x1b2dd18298853440001, 0x3b5c12c210653440000, 0x55290a58086d3440000, 0x2d64a158d8253440000, 0x6b65118898253440000, 0x656054c2d8b13440000, 0x4b6400c2a86d3440000, 0x45650143486d3440000, 0x6b2d8182d0853440000, 0x2d2ca158c3253440000, 0x65ac8988e8253440000, 0x33a9928883a53440000, 0x35ad910943253440000, 0x342dd2202b253440000, 0x232b3a0528653440000, 0x3b687208c2253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 262], checked_leaf (checkRow_sound (codes := [0x69aca1d2a0653440000, 0x6bae91c280653440000, 0x66c59282a0653440000, 0x6baca1c2a0653440000, 0x6798b052a0653440000, 0x5798b20850653440000, 0x6930928688653440000, 0x29ac0604c8ad3440000, 0x5535525640653440000, 0x2703191b202d3440000, 0x5503191a608d3440000, 0x2b66d11700653440000, 0x5426a14318653440000, 0x5425a142e0653440000, 0x5426a148c8653440000, 0x2920a1d458853440000, 0x1b2dd01898653440001, 0x575c121150653440000, 0x55290ac0c88d3440000, 0x1d60725298a53440001, 0x6b65104298653440000, 0x6b751016a0653440000, 0x5966105688653440000, 0x5375303aa0653440000, 0x6560561ad8313440000, 0x6763a298888d3440000, 0x6b2d801710653440000, 0x6b2ca03888653440000, 0x652e883868653440000, 0x692892808b653440000, 0x652d12006b653440000, 0x622e2220ec653440000, 0x59aca200ca653440000, 0x572b160062653440000, 0x232ba200a5653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265], checked_leaf (checkRow_sound (codes := [0x553551ca40653440000, 0x2b031aa320653440000, 0x3543191a60713440000, 0x2b66d1a300653440000, 0x2a25a22318653440000, 0x5425a14660653440000, 0x3425614a60653440000, 0x5426a14708653440000, 0x5d7411c350653440000, 0x2c29d2d4c88d3440000, 0x2c1dd65458853440000, 0x5d6c62c2a0653440000, 0x59641182a8653440000, 0x3963128a88653440000, 0x2963820468653440000, 0x6b68b0c6a02d3440000, 0x4b6400c6a82d3440000, 0x476302ca882d3440000, 0x45638023282d3440000, 0x6b2d818310653440000, 0x1d2c6298a8653440001, 0x6b6c628888653440000, 0x65ac898868653440000, 0x296c8c0468653440000, 0x6b6890088b653440000, 0x292ed20468653440000, 0x6a2e1182ac653440000, 0x622e22262c653440000, 0x3b68720842653440000, 0x59aca2060a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 268], checked_leaf (checkRow_sound (codes := [0x396615d2a0653440000, 0x26ee8d4340853440000, 0x66c59432a0853440000, 0x272d816358853440000, 0x571e9832a8853440000, 0x5798b03850853440000, 0x292b991ac0853440000, 0x6798943888853440000, 0x54359108c82d3440000, 0x5558d10858853440000, 0x2703b96a60653440000, 0x1703151b202d3440000, 0x458308da608d3440000, 0x45a40ab858a53440000, 0x27a0154a60653440000, 0x35600a5360653440000, 0x3560c9ea60653440000, 0x2720aec548653440000, 0x6422aec218853440000, 0x57609a1150653440000, 0x552852c0c82d3440000, 0x2b58b22218853440000, 0x67749452a0653440000, 0x57749818a8653440000, 0x3b74943888653440000, 0x2774d02328653440000, 0x1b711216a88d3440000, 0x5773121a888d3440000, 0x15732148688d3440000, 0x67ac941a84653440000, 0x55ad8852c4653440000, 0x662d8e808c653440000, 0x342d91006c653440000, 0x356891006c653440000, 0x3b2880388d653440000, 0x272ed02868653440000, 0x57288c1885653440000, 0x33a83101ac653440000, 0x5728b05842653440000, 0x6728b2810a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273], checked_leaf (checkRow_sound (codes := [0x59ac6356a0253440000, 0x292cd0a7402d3440000, 0x656440cad8353440000, 0x5736b05898253440000, 0x6564b103582d3440000, 0x59609602d02d3440000, 0x292b932ac0253440000, 0x5558962118253440000, 0x2b2ed1a700253440000, 0x2b031aa720253440000, 0x3560534d58253440000, 0x1564054758353440000, 0x2a2ca22718253440000, 0x1568054b182d3440000, 0x2a2ea1a8e0253440000, 0x55608146e8253440000, 0x1d60b1ca98253440001, 0x3b5c12c0d0253440000, 0x1d6072ca98253440001, 0x551d0a5818253440000, 0x5764c34a98253440000, 0x6b75118898253440000, 0x59641186a8253440000, 0x3966928a98253440000, 0x2b5d820518253440000, 0x6b2d818710253440000, 0x2d2ca14ac3253440000, 0x2b2d940518253440000, 0x392e928a83253440000, 0x392e928a83253440000, 0x356e82202b253440000, 0x39ac928a98253440000, 0x5928918685253440000, 0x3928720742253440000, 0x382cb2501a253440000, 0x6ba8b18898253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274], checked_leaf (checkRow_sound (codes := [0x3b2eb1c2802d3440001, 0x67589052a02d3440000, 0x6a2ca1c2a02d3440000, 0x6bad91c2802d3440000, 0x62253288982d3440000, 0x562bb208502d3440000, 0x62353606a02d3440000, 0x232b0685602d3440000, 0x2ba5b142c02d3440000, 0x552ea142e02d3440000, 0x2ba5b142c02d3440000, 0x442b815a602d3440000, 0x2a25a142e02d3440000, 0x542ca148582d3440000, 0x26256254602d3440000, 0x55a0a147082d3440000, 0x534eb056a02d3440001, 0x6ba5b042d02d3440000, 0x3b66b038882d3440001, 0x65a5a83a602d3440000, 0x462ea252a02d3440000, 0x57ad02c2a02d3440000, 0x662b9608882d3440000, 0x552ba02a602d3440000, 0x57351288502d3440000, 0x657456b2202d3440000, 0x272516a0602d3440000, 0x5760a2c2a02d3440000, 0x6363225aa02d3440000, 0x5323042d602d3440000, 0x6b6cd032a02d3440000, 0x6b6cd038882d3440000, 0x674476c8422d3440000, 0x572874480a2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276], checked_leaf (checkRow_sound (codes := [0x2b35b146402d3440000, 0x32c5b846a0253440000, 0x2a26a146602d3440000, 0x2b75a146602d3440000, 0x6565a848582d3440000, 0x3358b448d0253440000, 0x22359584e0253440000, 0x2358960518253440000, 0x19a89552e02d3440000, 0x331d0acae0253440000, 0x1a26b142e82d3440000, 0x42240ab958253440000, 0x222c154758253440000, 0x32340ac958253440000, 0x222caec518253440000, 0x522c8ec098253440000, 0x1b28b042982d3440000, 0x2b74d42858313440000, 0x1b9c142858313440000, 0x1a358216a02d3440000, 0x1b701616a02d3440000, 0x622cae0898253440000, 0x155c015858313440000, 0x1b689602d02d3440000, 0x1b05d222c52d3440000, 0x1528565058313440000, 0x3344b20a83253440000, 0x4300953943253440000, 0x336c01482b253440000, 0x2305962743253440000, 0x2b05d62058313440000, 0x1544b548432d3440000, 0x337096081a253440000, 0x234415c898253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289], checked_leaf (checkRow_sound (codes := [0x38f4c296a0a53440000, 0x6bae91c280653440000, 0x657441c360653440000, 0x57acd01a98853440000, 0x292b931ac0453440000, 0x6930928688653440000, 0x54358620c88d3440000, 0x5558962058853440000, 0x553551d640853440000, 0x2b031a9720453440000, 0x2b66d19700453440000, 0x2a25a21718453440000, 0x3425615660853440000, 0x5426a146c8853440000, 0x2920a1d858453440000, 0x55290a50c88d3440000, 0x1d6072c298a53440001, 0x551d0a5218853440000, 0x2d64a2c2d8453440000, 0x2965118748453440000, 0x3374328898a53440000, 0x2b5d820318453440000, 0x2d2ca2c2c3453440000, 0x6b6c628688853440000, 0x2329998728453440000, 0x2b2d940318453440000, 0x6b6890068b853440000, 0x232b3a08e8453440000, 0x39ac928298a53440000, 0x6ba8b18298853440000, 0x23a886301d453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290], checked_leaf (checkRow_sound (codes := [0x69741716a0653440000, 0x64ee9282e0453440000, 0x65ac0dc360453440000, 0x655eb03360453440000, 0x552bd318c0453440000, 0x6528903748453440000, 0x54358608c84d3440000, 0x5558960858453440000, 0x55358e5640453440000, 0x354318d660513440000, 0x2b66951700653440000, 0x5426a23318453440000, 0x5425a232e0453440000, 0x3425625660453440000, 0x5426a238c8453440000, 0x35a0a2c858453440000, 0x64258e5218453440000, 0x552912c0c84d3440000, 0x1d60965298653440001, 0x551d12c218453440000, 0x6560a61ad8513440000, 0x45650217484d3440000, 0x6563a0c9484d3440000, 0x45638018684d3440000, 0x6b6c144688653440000, 0x65ac8c4668453440000, 0x552d805318453440000, 0x35ad904343453440000, 0x656c10314b453440000, 0x342dd2006b453440000, 0x356e82006b453440000, 0x5928901685653440000, 0x33283a012b453440000, 0x6ba8b04298653440000, 0x33a8a6011d453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292], checked_leaf (checkRow_sound (codes := [0x57358698806d3440000, 0x65748a82e0653440000, 0x16263283106d3440000, 0x2366814b886d3440000, 0x236180d5a06d3440000, 0x26253285086d3440000, 0x27a5d285086d3440000, 0x2b2e151720653440000, 0x3500aac660653440000, 0x342e0a5a60653440000, 0x17a0311b286d3440000, 0x236030d5606d3440000, 0x27a014c5086d3440000, 0x56258690a06d3440000, 0x3960945688653440000, 0x17669458886d3440000, 0x27ad92a8086d3440000, 0x3b601632a0653440000, 0x676514c8886d3440000, 0x35ac0158c8713440000, 0x55ae0a52e0653440000, 0x656c0a58c8653440000, 0x55282149486d3440000, 0x55a88149486d3440000, 0x3b68904642653440000, 0x39289280ca653440000, 0x6728d28062653440000, 0x2b289422e0653440000, 0x23283300a5653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296], checked_leaf (checkRow_sound (codes := [0x67650f52a0653440000, 0x57748e5280653440000, 0x642ea842e0653440000, 0x3934969680653440000, 0x6745a232a0653440000, 0x5785903850653440000, 0x55ac8a52c0653440000, 0x6784943888653440000, 0x2760b43460653440000, 0x5544b10858653440000, 0x2746ad1960653440000, 0x276e0d5860653440000, 0x33290acae0653440000, 0x2221154ae0653440000, 0x54250a3360653440000, 0x262d195860653440000, 0x262c163508653440000, 0x27a8b63460653440000, 0x57288e9110653440000, 0x2728aea060653440000, 0x2626aea220653440000, 0x552852c218653440000, 0x57b58e90a0653440000, 0x2b609428c8653440000, 0x276e8c2360653440000, 0x2b6c102318653440000, 0x338816c6a0653440000, 0x55a80ac2e0653440000, 0x62298a8ae0653440000, 0x6221b15b18653440000, 0x6774b04a88653440000, 0x2371942ae0653440000, 0x2b2e9422e0653440000, 0x55750a98e0653440000, 0x5361c13d60653440000, 0x3b6cd018c2653440000, 0x576882380a653440000, 0x562ca23842653440000, 0x55058a82e0653440000, 0x230032baa0653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321], checked_leaf (checkRow_sound (codes := [0x6758749a84913440000, 0x3b5c1290d0853440000, 0x2b611620c88d3440000, 0x4758d5d284853440000, 0x2b5c162218853440000, 0x5d68743284853440000, 0x3b70829684853440000, 0x57588190ac853440000, 0x2b5882a0cc853440000, 0x275dc1a344853440000, 0x2b5d10221c853440000, 0x6560549ad8913440000, 0x4b640096a88d3440000, 0x4763029a888d3440000, 0x6763a298888d3440000, 0x45638022688d3440000, 0x67a812d053853440000, 0x2d68683360853440000, 0x2a28d620cb853440000, 0x45a80ad0cc8d3440000, 0x2a2d16221c853440000, 0x1ba82296a08d3440000, 0x556bc11ae0853440000, 0x656e814748853440000, 0x552d0428c88d3440000, 0x452d102a58853440000, 0x262e82214b853440000, 0x2a2c8420cd8d3440000, 0x562ca25283853440000, 0x562c6190a5853440000, 0x556c04280b8d3440000, 0x562cac5062853440000, 0x576b10460a853440000, 0x562b944642853440000, 0x2a2c62a2c4853440000, 0x262c7458818d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322], checked_leaf (checkRow_sound (codes := [0x38f61696a0853440000, 0x6bae8dc280853440000, 0x66c59432a0853440000, 0x65720dc360853440000, 0x57acc21a98853440000, 0x6399b43aa0853440000, 0x5798b03850853440000, 0x292b991ac0853440000, 0x6930943688853440000, 0x54358508c88d3440000, 0x5558950858853440000, 0x69450c529c853440000, 0x59700c5654853440000, 0x65744c4668853440000, 0x1b43c0429d853440001, 0x2b58a0231c853440000, 0x6b650c4298853440000, 0x59640c16a8853440000, 0x3963145688853440000, 0x3374345898853440000, 0x2b5d802318853440000, 0x6b6d0c3284853440000, 0x6b4580329c853440000, 0x6b458c3284853440000, 0x63452e809c853440000, 0x33433100ec853440000, 0x6b2d0c1710853440000, 0x6b6b144688853440000, 0x65ac4c4668853440000, 0x2b2da02318853440000, 0x33a9944a83853440000, 0x35ad884343853440000, 0x692894308b853440000, 0x342dd1006b853440000, 0x356e81006b853440000, 0x6b6880468b853440000, 0x232b3828e8853440000, 0x39ac945298853440000, 0x59288c1685853440000, 0x332839012b853440000, 0x3b68704642853440000, 0x59aca030ca853440000, 0x382cb2805a853440000, 0x6ba8ac4298853440000, 0x23a885809d853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 0) [row287, row288, row289, row290, row291, row292, row293, row294, row295, row296, row297, row298, row299, row300] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289], checked_leaf (checkRow_sound (codes := [0x4bad701ca0653440000, 0x2d64b052d8453440000, 0x2d64b03358453440000, 0x2b2bda42c0453440000, 0x2b5892c0c8453440000, 0x2b58964058453440000, 0x430cd5ca80653440001, 0x6a2cac42a0653440000, 0x2225304758453440000, 0x23a531c740453440000, 0x622632b0a0653440000, 0x6b74104298653440000, 0x235c068918453440000, 0x2b2ece42c0453440000, 0x27609aca58453440000, 0x236406cad8453440000, 0x2b70164658453440000, 0x542ea14660653440000, 0x2b6081c668453440000, 0x276881cb08453440000, 0x1d64a21698a53440001, 0x1d64a21a98653440001, 0x6b64a18888653440000, 0x2b35d60858453440000, 0x2b1db00858453440000, 0x652852c2c3a53440000, 0x2b2d164058453440000, 0x2b2d164058453440000, 0x272e82c383453440000, 0x2728a2414b453440000, 0x2bad80405c453440000, 0x4b2881c285653440000, 0x27a8a1c14c453440000, 0x2b6ec0405c453440000, 0x6ba8a24298653440000, 0x2344668918453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290], checked_leaf (checkRow_sound (codes := [0x452cce3340453440000, 0x6b44ae0298853440000, 0x3374360a98853440000, 0x452b9662c0453440000, 0x27609a2148653440000, 0x2b58962058853440000, 0x55a4adc380453440001, 0x655d918360453440000, 0x642c61c360453440000, 0x622d358898853440000, 0x6225318760453440000, 0x657411c358453440000, 0x239d075518853440000, 0x2b2e7542c0853440000, 0x35031ac660453440000, 0x2760d54a58853440000, 0x542ca23858453440000, 0x542ca1c858453440000, 0x542ea23660453440000, 0x2b60814668653440000, 0x2768825508653440000, 0x6b2d0c4298853440000, 0x65640c3948453440000, 0x2b74d42858853440000, 0x2b1da02858853440000, 0x5570d21ad8453440000, 0x4766821a98a53440000, 0x6563a1c948453440000, 0x5563a04858453440000, 0x555d804858453440000, 0x65289652c3453440000, 0x2b6c162058853440000, 0x2b74162058853440000, 0x63b5343883853440000, 0x3b708202ab853440000, 0x336884482b453440000, 0x3b708202ab853440000, 0x33b4a0482b453440000, 0x6ba8a23298853440000, 0x2368645898853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292], checked_leaf (checkRow_sound (codes := [0x3b35b23280653440000, 0x55755282e0653440000, 0x3b66b20650653440000, 0x2ba5b222c0653440000, 0x2ba5b220c8653440000, 0x23a536a0e0653440000, 0x674481d2a0653440000, 0x6635a2c2a0653440000, 0x562d918850653440000, 0x2231d604e0653440000, 0x67a8a252a0653440000, 0x2328343560653440000, 0x35350ac660653440000, 0x282c155660653440000, 0x442c09da60653440000, 0x262511d460653440000, 0x2b68194660653440000, 0x262cb5c508653440000, 0x3a25a232a0653440000, 0x3bacb23280653440000, 0x676515c888653440000, 0x5565014858653440000, 0x552d013a60653440000, 0x33a1b046a8653440000, 0x67a0b05888653440000, 0x2720b42a60653440000, 0x636111daa0653440000, 0x67281652a0653440000, 0x5320213d60653440000, 0x5728c1c842653440000, 0x562cd05302653440000, 0x5728a1c80a653440000, 0x2b05a222e0653440000, 0x2344344898653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296], checked_leaf (checkRow_sound (codes := [0x57ac8e5280653440000, 0x57a58e5280653440000, 0x3b06b202d0653440000, 0x2b35b222c0653440000, 0x2b05b220c8653440000, 0x2b44b22058653440000, 0x5734aec280653440001, 0x6746a232a0653440000, 0x2b75b142c0653440000, 0x6381a23aa0653440000, 0x32253608d0653440000, 0x2229d284e0653440000, 0x67a8a252a0653440000, 0x2360344518653440000, 0x2b36b142c0653440000, 0x35350ac2e0653440000, 0x2a251542e0653440000, 0x55b0aa3a60653440000, 0x27b0b63460653440000, 0x2ba8b542e0653440000, 0x262cb63508653440000, 0x3b2d1042d0653440000, 0x2b351028c8653440000, 0x27a4aea840653440000, 0x2b2d802858653440000, 0x67a816c2a0653440000, 0x3bacb21680653440000, 0x6765163888653440000, 0x55ac013a60653440000, 0x556c014858653440000, 0x2b75b022e0653440000, 0x6705b25088653440000, 0x23b4342ae0653440000, 0x55b50ac2e0653440000, 0x53ac213d60653440000, 0x576cc23842653440000, 0x3a2cb042c2653440000, 0x576882380a653440000, 0x2b05a222e0653440000, 0x23b422baa0653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321], checked_leaf (checkRow_sound (codes := [0x4bad6c1ca0853440000, 0x452cc9b340853440000, 0x2d64a852d8853440000, 0x6b44b18298853440000, 0x2d64a83358853440000, 0x3b36b60298853440000, 0x4b60958650853440000, 0x2b2bda22c0853440000, 0x2b5892a0c8853440000, 0x2b58962058853440000, 0x5d60348698913440000, 0x675872d284853440000, 0x3b581282d4853440000, 0x4d60ae8298853440000, 0x6b40b1b08c853440000, 0x2d740eaac8913440000, 0x2359162a18853440000, 0x6560509ad8953440000, 0x6b65009698913440000, 0x6b750196a0853440000, 0x1774229a98913440000, 0x6763a2b888853440000, 0x355c202ac8913440000, 0x555d802858853440000, 0x6b2d0e02d0853440000, 0x652852d2c3853440000, 0x2b690ea0c8913440000, 0x2b2d162058853440000, 0x17a982d283913440000, 0x17a882d08b913440000, 0x562ca0d283913440000, 0x27ad102a0b913440000, 0x5768809a98913440000, 0x656e811748913440000, 0x6b6c019688913440000, 0x556e102258913440000, 0x4b2881b285853440000, 0x6ba8a1b08c853440000, 0x27a8302a0b913440000, 0x47ac82d298853440000, 0x356c202a0b913440000, 0x4728703a42853440000, 0x462cb0505a853440000, 0x572874380a853440000, 0x6ba8a23298853440000, 0x27688c3a88913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 0) [row281, row282, row283, row284, row285] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 1) [row280, row286, row301, row311, row322, row331, row341, row355, row358, row361, row366, row372, row375] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262, 133], checked_leaf (checkRow_sound (codes := [0xd652ca40663440000, 0x173a0a2e08a3440000, 0x173a11660523440000, 0x116d5a340663440000, 0x34a0a8586a3440000, 0x34a142584e3440000, 0x1488a50586a3440000, 0x14a9408584e3440000, 0x195a408d02e3440000, 0x151b004c88e3440000, 0x195aa07488e3440000, 0x252a50d82a3440000, 0x1740883184e3440000, 0x16c2107084e3440000, 0x2d5022d8863440000, 0x17400a3186a3440000, 0x16c2038886a3440000, 0x115a082d08e3440000, 0x195a98948723440000, 0x111a807488e3440000, 0x16c0507484e3440000, 0x16c043a886a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 0) [row278] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 131], checked_leaf (checkRow_sound (codes := [0x16698b20263440000, 0x163532340663440000, 0x194aa8318663440000, 0x25bac098263440000, 0x17550a118a63440000, 0x14551a058a63440000, 0x10274aa18863440000, 0x195954218663440000, 0xa0a58958463440000, 0x1a85588d0263440000, 0x14455c098263440000, 0x1aa560b18263440000, 0x146b12158263440000, 0x14452d418263440000, 0x2d15a702263440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 134], checked_leaf (checkRow_sound (codes := [0x1735942c0863440000, 0x164c5660863440000, 0x34a142d8463440000, 0x175414358863440000, 0x15528858663440000, 0x144b418d0663440000, 0x1caa8460663440000, 0x144758508463440000, 0xee1552e0463440000, 0x16b0a96a0863440000, 0x2aa74a98863440000, 0x2c1542d8463440000, 0x2c0a9898663440000, 0x2d1298d0663440000, 0x2d8e9518463440000, 0xa0a44a98663440000, 0x1a8544650663440000, 0x1aa545858863440000, 0x16c083888663440000, 0x2e8118d8463440000, 0x160151718463440000, 0x144ae0458463440000, 0x16c01c4c8463440000, 0x115045710663440000, 0x155c42760663440000, 0x115403b08663440000, 0x146b10a58463440000, 0x174b422e0463440000, 0x146b14058463440000, 0x144b594e0463440000, 0x140b594c4463440000, 0x140d9440ba63440000, 0x2d829503463440000, 0x180b59518463440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 138], checked_leaf (checkRow_sound (codes := [0x1ab5158c0263440000, 0x19d5158c0263440000, 0x2b5150e0263440000, 0x2a715118263440000, 0x1ca950e0263440000, 0x102755118263440000, 0x15af56a0263440000, 0x15ac46a0263440000, 0x16c094ad8263440000, 0x155b03898263440000, 0x145414758263440000, 0x144b438d0263440000, 0x144b5a4e0263440000, 0x16b095720263440000, 0x16b0ac6a0263440000, 0x193b14740263440000, 0x2c0ab898263440000, 0x2a154758263440000, 0x2d12b8d0263440000, 0x2d8ea518263440000, 0xa0ac4a98263440000, 0x14352c0d0263440000, 0x17352a8c0263440000, 0xc4aaa818263440000, 0x1aa8158d8263440000, 0x168113950263440000, 0x16c0ea518263440000, 0x16b0154e0263440000, 0x1508e8710263440000, 0x1568ea700263440000, 0x11076a0e0263440000, 0x143a14ad0263440000, 0x144b5a4e0263440000, 0x144b50518263440000, 0x100b55702263440000, 0x1d1558c2263440000, 0x140b5a4c4263440000, 0x2d82a503263440000, 0x14055c518263440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 140], checked_leaf (checkRow_sound (codes := [0x2e1690e2663440000, 0x163174a42663440000, 0x1469682d0663440000, 0x146968310663440000, 0x14456b2a0663440000, 0x105553108663440000, 0x35a95320663440000, 0x102b18342663440000, 0x18595d310663440000, 0x1a8a95844663440000, 0x2aa052d4663440000, 0x2e09310c663440000, 0x2ad53a44663440000, 0x1429682d0663440000, 0x17456a220663440000, 0x144d2b050663440000, 0x145153222663440000, 0x10515310a663440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 146], checked_leaf (checkRow_sound (codes := [0x163591ac0863440000, 0x175450958863440000, 0x1454d0358863440000, 0x144ae82d0863440000, 0x14476a058863440000, 0x144693148863440000, 0x1a00ab642863440000, 0x142758a42863440000, 0x175ae0642863440000, 0x145a8305a863440000, 0x15ea60ac2863440000, 0x1447a805a863440000, 0x144098a5a863440000, 0x144a1360a863440000, 0x1426c5302863440000, 0x173360ac2863440000, 0x142ad8302863440000, 0x16a00b11a863440000, 0x175758302863440000, 0x17601d05a863440000, 0x17041831a863440000, 0x1454c881a863440000, 0x2e0918d8863440000, 0xa0169698863440000, 0x1a80d5650863440000, 0x1aa155858863440000, 0x144ac2458863440000, 0x16c01a4c8863440000, 0xc4b50458863440000, 0x1507682d0863440000, 0x1686940c8863440000, 0x168554058863440000, 0x146a90a58863440000, 0x14456a058863440000, 0x142b54058863440000, 0x155c68883863440000, 0x174a90a43863440000, 0x144b81a13863440000, 0x14515405a863440000, 0x14561310a863440000, 0x146090c6b863440000, 0x146b5040b863440000, 0x17202831a863440000, 0x14280da1a863440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259], checked_leaf (checkRow_sound (codes := [0x1c13aa8320663440000, 0x1bab52a300663440000, 0x1d94aa8318663440000, 0x4215bac0d8463440000, 0x539d50ab00663440000, 0x1b4352a060663440000, 0x230274aa18863440000, 0x1d95954218663440000, 0x42a0a58958463440000, 0x1ae8560850663440000, 0x4342b9c158463440000, 0x5373465500663440000, 0x1b43b12060663440000, 0x3342d2d818463440000, 0x421d14ab02663440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 0) [row271, row272, row273, row274, row275, row276] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 131], checked_leaf (checkRow_sound (codes := [0xe698b202a3440000, 0xee86a3006a3440000, 0x318a50d82a3440000, 0x13574a2c08a3440000, 0x3550a8086e3440000, 0x18545a608923440000, 0x170458298923440000, 0x1684584c8923440000, 0xec431ac88a3440000, 0x1ac5587488a3440000, 0x12b4353086a3440000, 0x1ab5609486a3440000, 0x1684605086e3440000, 0x1455285086e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 134], checked_leaf (checkRow_sound (codes := [0xe65652c02a3440000, 0xe4c56608a3440000, 0x133559b002a3440000, 0x315288586a3440000, 0x2d6888588a3440000, 0x2c2a04c8ae3440000, 0x141ca0508ae3440000, 0x16e0517204e3440000, 0x16e08b2a08e3440000, 0x2e0542d8523440000, 0x2e0a1298723440000, 0x18228d8e88e3440000, 0x18214b5088e3440000, 0x170441518723440000, 0x1a84457086a3440000, 0x1ac543b086a3440000, 0x169083b086a3440000, 0x1a8051718523440000, 0xec18d5086a3440000, 0x16901d4c88a3440000, 0x1ab544ac88a3440000, 0x1282857086a3440000, 0x128443b086a3440000, 0x12b1a94c88a3440000, 0x12822b4c88a3440000, 0x2d0a90cc6a3440000, 0x1d88814c6a3440000, 0x15d0841296a3440000, 0x1750850cc6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 146], checked_leaf (checkRow_sound (codes := [0x166cd17002a3440000, 0x1a54d53002e3440000, 0x144ad02e02a3440000, 0x199550e02a3440000, 0x1854d3108323440000, 0x1052951182e3440000, 0xe9b83aa02a3440000, 0x29b34a982a3440000, 0x29b038982a3440000, 0x2d6848582a3440000, 0x2db1c2982a3440000, 0x2d3625182e3440000, 0x16e09c2a02e3440000, 0x2e0942d8323440000, 0x150ab858323440000, 0x2d11a4602e3440000, 0x14509c298323440000, 0x14511a5082e3440000, 0x170091718323440000, 0x1ac1553182a3440000, 0xec1ab5082a3440000, 0x16e0144582e3440000, 0xec0254582a3440000, 0x16e4c33602a3440000, 0x1685028c82e3440000, 0x168282958323440000, 0x169d284e02a3440000, 0x1681143582a3440000, 0x1682255182a3440000, 0x14521a5442e3440000, 0x2d885c432a3440000, 0x14582b40c2a3440000, 0x1051533182a3440000, 0x1452145182e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 148], checked_leaf (checkRow_sound (codes := [0x15a991ac0323440000, 0x172950a58323440000, 0x1439503182a3440000, 0x356550e02a3440000, 0x103a551182a3440000, 0x143513148323440000, 0x1686953202e3440000, 0x28a942d8323440000, 0x2e95c3582a3440000, 0x852c4a98323440000, 0x1aab058582a3440000, 0x1a85058882e3440000, 0xe8542858323440000, 0x155bb22202e3440000, 0x14296c0582a3440000, 0x145b140582a3440000, 0x15ad282c2323440000, 0x140b133182a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 162], checked_leaf (checkRow_sound (codes := [0xee3518c08a3440000, 0x135a517006a3440000, 0x358540c84e3440000, 0x2c2d41484e3440000, 0x1852d3108523440000, 0x141d141484e3440000, 0x18d5446606a3440000, 0xd5438588a3440000, 0x1454617606a3440000, 0x14168d560723440000, 0x185411708723440000, 0x141685508723440000, 0x16e05c2a04e3440000, 0x2e10b298523440000, 0x1423617604e3440000, 0x14225d5608e3440000, 0x1821517088e3440000, 0x14205d5088e3440000, 0x1a81517086a3440000, 0x1ac1557086a3440000, 0xec06b5888a3440000, 0x16902c4c86a3440000, 0xe90295588a3440000, 0x1ab1558c88a3440000, 0x12b14c5886a3440000, 0x12822c4c86a3440000, 0x1281517086a3440000, 0x16820d5188a3440000, 0x145582948723440000, 0x105686b086a3440000, 0x2d5047416a3440000, 0x350b4119aa3440000, 0x2d884cc16a3440000, 0x1850b30ccaa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259], checked_leaf (checkRow_sound (codes := [0x2c0e698b202a3440000, 0x2aee86a3006a3440000, 0x2c318a50d82a3440000, 0x2b3574a2c08a3440000, 0x2a1db0a8086a3440000, 0x2b05a5a6088a3440000, 0x55a545d2188a3440000, 0x3b684704c88e3440000, 0x34ec431ac88a3440000, 0x15ac5587488a3440000, 0x452b4353086a3440000, 0x15ab5609486a3440000, 0x4b68470508723440000, 0x1b455a8508723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274], checked_leaf (checkRow_sound (codes := [0x2b66cd17002a3440000, 0x57a54d53002e3440000, 0x2b44ad02e02a3440000, 0x22199550e02a3440000, 0x6b854d3108323440000, 0x43052951182e3440000, 0x42e9b83aa02a3440000, 0x6229b34a982a3440000, 0x6229b038982a3440000, 0x542d6848582a3440000, 0x6a2db1c2982a3440000, 0x622d3625182e3440000, 0x576e09c2a02e3440000, 0x4a2e0942d8323440000, 0x44150ab858323440000, 0x562d11a4602e3440000, 0x4b4509c298323440000, 0x574511a5082e3440000, 0x6b70091718323440000, 0x27ac1553182a3440000, 0x26ec1ab5082a3440000, 0x596e0144582e3440000, 0x28ec0254582a3440000, 0x456e4c33602a3440000, 0x6b685028c82e3440000, 0x4368282958323440000, 0x2369d284e02a3440000, 0x27681143582a3440000, 0x23682255182a3440000, 0x534521a5442e3440000, 0x442d885c432a3440000, 0x274582b40c2a3440000, 0x2b051533182a3440000, 0x53452145182e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 0) [row263, row264, row265, row266, row267, row268, row269] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 134], checked_leaf (checkRow_sound (codes := [0x561552d8923440000, 0x1a9a11b18523440000, 0x1a9c85318723440000, 0x353852d0723440000, 0x15d3704c8523440000, 0x1d3a8458523440000, 0x88a68710723440000, 0x1ab042708523440000, 0x18d7952c0523440000, 0x1487550c8523440000, 0x2ba814c8923440000, 0x6b53443323440000, 0x16901540b923440000, 0x2ac2e4c8723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 164], checked_leaf (checkRow_sound (codes := [0x176350318523440000, 0xba50b18523440000, 0x1aba68688523440000, 0x1a97550c8523440000, 0x2d2d3108523440000, 0x29c55118523440000, 0xdad8302523440000, 0x1460d830a523440000, 0x14115831a523440000, 0x2d19510b523440000, 0x29b16ac8523440000, 0x2d3150c8523440000, 0x2ea55058523440000, 0x143a1030b523440000, 0x146a55c58523440000, 0x185615119523440000, 0x185a15119523440000, 0x5ad5708523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 168], checked_leaf (checkRow_sound (codes := [0x175c690d0723440000, 0x1aaa550c8723440000, 0x1aa3550c8723440000, 0x1aaa6a0c8723440000, 0x1aa36a0c8723440000, 0x176550ac8723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 0) [row259, row260, row261] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x1696156448a3440000, 0x16b8217484a3440000, 0x169814a586a3440000, 0x128a588584a3440000, 0x168a582e04a3440000, 0x158a608c84a3440000, 0x15ca217484a3440000, 0x1a9a609584a3440000, 0x16c61c3484a3440000, 0x145a608584a3440000, 0x163a1c3484a3440000, 0x1a9a587604a3440000, 0x160a587084a3440000, 0x15eb089484a3440000, 0x176b088584a3440000, 0x185ac88584a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 134], checked_leaf (checkRow_sound (codes := [0xf29652c02a3440000, 0x1750517206a3440000, 0x17508b2e08a3440000, 0x136ad1ac02a3440000, 0x350542d88a3440000, 0x350a13186a3440000, 0x2d08b8588a3440000, 0x350a18c86a3440000, 0x18508b7088a3440000, 0x16c2042986a3440000, 0x1ad8017102a3440000, 0x14d8027086a3440000, 0x16b8042982a3440000, 0x1ad503b086a3440000, 0x128a442986a3440000, 0x168a416a06a3440000, 0x170a446886a3440000, 0x1a1a438a86a3440000, 0xe9142b086a3440000, 0x16e0432846a3440000, 0x146a432846a3440000, 0xc1b810ac6a3440000, 0xf115014c6a3440000, 0x1858053132a3440000, 0x16c0c32a02a3440000, 0x18580270d6a3440000, 0x10d403b086a3440000, 0x185a452a06a3440000, 0x1a9a43aa06a3440000, 0x1283427086a3440000, 0x160a438886a3440000, 0x141b080a36a3440000, 0x12835010b6a3440000, 0x2d3500cc6a3440000, 0x1915414c6a3440000, 0x143b430622a3440000, 0x2cb6005a2a3440000, 0x158b6008c6a3440000, 0x1589600a96a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 146], checked_leaf (checkRow_sound (codes := [0x1767142c02a3440000, 0x17509c2e02a3440000, 0x1aa71ca402a3440000, 0x351142d82a3440000, 0x3508b3188a3440000, 0x2d0d42e02a3440000, 0x2d09c8582a3440000, 0x1d12b4602a3440000, 0x10509d3182a3440000, 0x18509c7082a3440000, 0x16c0c42982a3440000, 0x1ad0c46502a3440000, 0x16c0c38882a3440000, 0x1ad5058582a3440000, 0xed8028582a3440000, 0x2b1032ac2a3440000, 0x146ac32842a3440000, 0x1a9ac56842a3440000, 0x19da852c42a3440000, 0x145ac408c2a3440000, 0x1eb5005c2a3440000, 0xf0b5005c2a3440000, 0x145104a532a3440000, 0x16ccc32a02a3440000, 0x1ad5058582a3440000, 0x18580285d2a3440000, 0x145b042982a3440000, 0x1a9ac3aa02a3440000, 0x160ac38882a3440000, 0x160b428582a3440000, 0x145a042a32a3440000, 0x141b030a32a3440000, 0x2cb052832a3440000, 0x1283501632a3440000, 0x1aeac32a02a3440000, 0x1adac38882a3440000, 0x12e342b182a3440000, 0x2db042832a3440000, 0x2e35015c2a3440000, 0x143b580622a3440000, 0x2bb446422a3440000, 0x15c14310a2a3440000, 0x35b032842a3440000, 0x14336009c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 148], checked_leaf (checkRow_sound (codes := [0x1707552e02a3440000, 0x15d343582a3440000, 0x28b142d82a3440000, 0x28a547582a3440000, 0x3551d3182a3440000, 0x1052c4a982a3440000, 0x1452c56a02a3440000, 0x1ad304a982a3440000, 0xe8b028c82a3440000, 0xe8a423588a3440000, 0x1687042d02a3440000, 0x16a784ac88a3440000, 0x16b1028c82a3440000, 0x16c0429582a3440000, 0x1ad3852988a3440000, 0x171ac27488a3440000, 0x1ad2c3a888a3440000, 0x1aea42a588a3440000, 0x171ac2ac88a3440000, 0x1ad844a982a3440000, 0x170a0294b2a3440000, 0x1cb052c22a3440000, 0x1db02ac18a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0xf4a652c04a3440000, 0x17505c2e04a3440000, 0x135671ac04a3440000, 0x3510b3184a3440000, 0x2d05c8584a3440000, 0x350d42c88a3440000, 0x3510b8c84a3440000, 0x1851117086a3440000, 0x18505c7084a3440000, 0x6c0c58584a3440000, 0x14d0c27088a3440000, 0xe91058c84a3440000, 0x1851028cd6a3440000, 0xed2058584a3440000, 0x687056444a3440000, 0x29ac56444a3440000, 0x141a06a5c4a3440000, 0x19a1c06c4a3440000, 0xe91440cc4a3440000, 0x19d14314c4a3440000, 0x168304ac84a3440000, 0x1850c270d8a3440000, 0x14d1028c86a3440000, 0x1650443584a3440000, 0x141a06a634a3440000, 0x21b0306b4a3440000, 0x12834310b4a3440000, 0x29b058434a3440000, 0x1a0b6014b4a3440000, 0x141ac4a434a3440000, 0x2d3430cc4a3440000, 0x2ca453034a3440000, 0x141b4410b4a3440000, 0x184a453184a3440000, 0x144b428c86a3440000, 0x1db04ac14a3440000, 0x158b4308c8a3440000, 0x2bb427018a3440000, 0x128b440996a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 164], checked_leaf (checkRow_sound (codes := [0x1a8a517206a3440000, 0x185a542d88a3440000, 0x1415617606a3440000, 0x180b117086a3440000, 0x1452c42988a3440000, 0x1453046886a3440000, 0x18d304a98aa3440000, 0xc8b028c8aa3440000, 0xe8a423588a3440000, 0x18d2c3aa0aa3440000, 0x101ac2708aa3440000, 0x1453028c86a3440000, 0x145a428588a3440000, 0x145a446426a3440000, 0x29b053026a3440000, 0x1858c58886a3440000, 0x146b029486a3440000, 0x2db027016a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x15c71b188a3440000, 0x1853152d88a3440000, 0x5a517188a3440000, 0x185ad52c88a3440000, 0x287517088a3440000, 0x168641ad08a3440000, 0x2e0c270d8a3440000, 0x6b102ac88a3440000, 0x16e0423588a3440000, 0x2d3052988a3440000, 0xf53022e88a3440000, 0x141ac27088a3440000, 0xc5302ac88a3440000, 0x185a42a588a3440000, 0x1752c32a88a3440000, 0x1a9ac2ac88a3440000, 0x1752c3a888a3440000, 0x1b5a42a588a3440000, 0x1da417028a3440000, 0xc5a01aca8a3440000, 0x2d6423188a3440000, 0x35ac2ac88a3440000, 0x19da857018a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x1610c4298aa3440000, 0x1a90c4650aa3440000, 0x14c0c2708aa3440000, 0x1610c3888aa3440000, 0x1831028cdaa3440000, 0xec202858aa3440000, 0x1282c4298aa3440000, 0x1682c16a0aa3440000, 0x158304688aa3440000, 0x1a9304a98aa3440000, 0xe91028c8aa3440000, 0xec042358aa3440000, 0x158303284aa3440000, 0x1462c3284aa3440000, 0x1a92c5684aa3440000, 0x2b645284aa3440000, 0x18560568caa3440000, 0x14160c09caa3440000, 0xe90840ccaa3440000, 0x19d08314caa3440000, 0x1282c1710aa3440000, 0x158304688aa3440000, 0x1840c270daa3440000, 0x14b1028c8aa3440000, 0x164042358aa3440000, 0x145304298aa3440000, 0x1a92c3aa0aa3440000, 0x1282c2708aa3440000, 0x1602c3888aa3440000, 0x160a42858aa3440000, 0x18d845883aa3440000, 0x18580588baa3440000, 0x1418430a3aa3440000, 0x12828310baa3440000, 0x2c845283aa3440000, 0x1a0aa014baa3440000, 0x15e844a88aa3440000, 0x12820270baa3440000, 0x176844298aa3440000, 0x17100294baa3440000, 0x1458c4283aa3440000, 0x2d2830ccaa3440000, 0x2d844283aa3440000, 0x141a8410baa3440000, 0x143a44642aa3440000, 0x170b030caaa3440000, 0x2ba44642aa3440000, 0x15c04310aaa3440000, 0x185644298aa3440000, 0x144ac28c8aa3440000, 0x2e704681aa3440000, 0x158b0308caa3440000, 0x2bb02701aa3440000, 0x128ac4099aa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259], checked_leaf (checkRow_sound (codes := [0x2d696156448a3440000, 0x29ab816ac52a3440000, 0x2d69814a586a3440000, 0x6560a58a588a3440000, 0x44e8a703606a3440000, 0x28e8a605486a3440000, 0x2d9da11b086a3440000, 0x2399a605286a3440000, 0x2bac614cc52a3440000, 0x6583a608686a3440000, 0x2d2ba153086a3440000, 0x2933a604686a3440000, 0x2b58a605086a3440000, 0x2b41a304e32a3440000, 0x2a29b8051c2a3440000, 0x2743b185282a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274], checked_leaf (checkRow_sound (codes := [0x2b767142c02a3440000, 0x557509c2e02a3440000, 0x55aa71ca402a3440000, 0x2a351142d82a3440000, 0x543508b3188a3440000, 0x2a2d0d42e02a3440000, 0x542d09c8582a3440000, 0x261d12b4602a3440000, 0x450509d3182a3440000, 0x558509c7082a3440000, 0x6b6c0c42982a3440000, 0x4bad0c46502a3440000, 0x6b6c0c38882a3440000, 0x65ad5058582a3440000, 0x2aed8028582a3440000, 0x6a2b1032ac2a3440000, 0x4b46ac32842a3440000, 0x43a9ac56842a3440000, 0x459da852c42a3440000, 0x6745ac408c2a3440000, 0x441eb5005c2a3440000, 0x44f0b5005c2a3440000, 0x6745104a532a3440000, 0x1b6ccc32a02a3440001, 0x65ad5058582a3440000, 0x2b8580285d2a3440000, 0x3b45b042982a3440000, 0x43a9ac3aa02a3440000, 0x4b60ac38882a3440000, 0x2b60b428582a3440000, 0x3b45a042a32a3440000, 0x6341b030a32a3440000, 0x382cb052832a3440000, 0x33283501632a3440000, 0x4baeac32a02a3440000, 0x4badac38882a3440000, 0x232e342b182a3440000, 0x3a2db042832a3440000, 0x422e35015c2a3440000, 0x4743b580622a3440000, 0x3a2bb446422a3440000, 0x475c14310a2a3440000, 0x3a35b032842a3440000, 0x234336009c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 0) [row248, row249, row250, row251, row252, row253, row254, row255, row256, row257] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 1) [row247, row258, row262, row270, row277] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517, 259], checked_leaf (checkRow_sound (codes := [0x3cd0b2506068b440001, 0x3aec52634068b440006, 0x3ae598d500653440001, 0x4d95b250584cb440001, 0x3d61985518353440000, 0x4b167263404cb440006, 0x3cd0b250604cb440000, 0x3ae63655002d3440000, 0x4dac56505868b440000, 0x3d66161518a53440000, 0x3aec5a584068b440001, 0x3ad696c8404cb440000, 0x62f036a0606a3440000, 0x6ba5a8485868b440000, 0x6b509608584cb440000, 0x5d1512c2184cb440000, 0x3b15d6005850b440000, 0x4d0456c21868b440000, 0x3b3581505888b440000, 0x6b4452885868b440000, 0x6b54a048584cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 0) [row245] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 261], checked_leaf (checkRow_sound (codes := [0x3b9a82c05070b440000, 0x3cf5325220693440000, 0x392c4e1d404cb440006, 0x4c2ca65218693440000, 0x5773913440b0b440000, 0x2c2b915458b0b440001, 0x4713b21c80acb440006, 0x2cd0b2036068b440000, 0x5d6c860ad8293440000, 0x3d9ca0cb08693440000, 0x3aec5a52c050b440001, 0x3ad696c28070b440000, 0x6b60a0c8d8293440000, 0x6b68320858693440000, 0x59ad80c0c8693440000, 0x6bad8e02c2d0b440000, 0x3b9852c20270b440000, 0x5d84023a6a70b440000, 0x5d8442ca5a70b440000, 0x5c2552981868b440000, 0x3b5c22c408713440000, 0x3ba56ac8404cb440000, 0x5d8586c0d8293440000, 0x4b2d70205850b440000, 0x6746961943293440000, 0x6706a8182b2a3440000, 0x4b051a284368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 265], checked_leaf (checkRow_sound (codes := [0x3b9a82c0d030b440000, 0x3cf5325620293440000, 0x575c53154070b440006, 0x4c2ca65618293440000, 0x6a358e9408713440000, 0x577391354030b440000, 0x6a35aa32028cb440000, 0x2bab82c38270b440000, 0x6b808ab8222cb440000, 0x2606966a1a30b440000, 0x59051644c22cb440000, 0x4c2646c6182ab440000, 0x3b9c3600c8893440000, 0x6b06a0c8c3293440000, 0x274297494328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 0) [row242, row243] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 259], checked_leaf (checkRow_sound (codes := [0x56e4ba98c048b440006, 0x3aecc6a840713440001, 0x5d641418d848b440000, 0x3d2cc2d31848b440000, 0x6b9ca0a108713440000, 0x5960ca03506cb440000, 0x3ce0b418e048b440000, 0x1921d623406d3440000, 0x3a34b2c21848b440000, 0x27746e2840a8b440000, 0x2b2c0ea05888b440000, 0x2714d5a3408cb440000, 0x62f0281b606a3440000, 0x6ba892c2d848b440000, 0x692d9052886d3440000, 0x3c3472b30548b440000, 0x69ad9540426cb440000, 0x2906900a6a6cb440000, 0x6b84710a6274b440000, 0x3a34b6421848b440000, 0x6b5890a808753440000, 0x2ba8962858c8b440000, 0x6b859642d848b440000, 0x69289610886d3440000, 0x5744ba584348b440000, 0x2704d4206b88b440000, 0x3304b8594348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 261], checked_leaf (checkRow_sound (codes := [0x3b5c82831068b440000, 0x56e4ba988068b440006, 0x3aecc6a8c0313440001, 0x5d6414189868b440000, 0x33ae12d09888b440000, 0x29a495a34068b440000, 0x577489a840acb440000, 0x6b2d8820588cb440000, 0x3ce0b418a068b440000, 0x1921d622c0ad3440000, 0x3db0b2d29888b440000, 0x2b9c16a3a068b440000, 0x39ac0620c8ad3440000, 0x2714d5a300acb440000, 0x62f0281ae0aa3440000, 0x6ba892c29868b440000, 0x355d990a6068b440000, 0x57650606888d3440000, 0x3b9896420268b440000, 0x59a8b1c04268b440000, 0x4b8416885a68b440000, 0x6b4414466268b440000, 0x35350a839888b440000, 0x359d810a6068b440000, 0x6b8596429868b440000, 0x592d8042982d3440000, 0x2b4416a06368b440000, 0x23441b0aa3a8b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 265], checked_leaf (checkRow_sound (codes := [0x3b5c8282d088b440000, 0x56e4ba968088b440006, 0x3aecc6a2c0913440001, 0x5d6414169888b440000, 0x29a495a2c0a8b440000, 0x6b34a0a0c88d3440000, 0x577489a9402cb440000, 0x5960ca02d0acb440000, 0x3ce0b416a088b440000, 0x1921d62ac02d3440000, 0x2a2cae221888b440000, 0x27746e294028b440000, 0x3a34a6a8086d3440000, 0x3c2cda428568b440000, 0x69ad9540c22cb440000, 0x2780b2d21a90b440000, 0x27051a56428cb440000, 0x5785b227022cb440000, 0x3a358eb20288b440000, 0x59a8b1c0c228b440000, 0x3b84ac382228b440000, 0x59449446c228b440000, 0x6b9d1084c8913440000, 0x6b8596469828b440000, 0x5744ba588328b440000, 0x2b4416a0e328b440000, 0x2984ae5c8328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 266], checked_leaf (checkRow_sound (codes := [0x3b5c8018d0a8b440000, 0x172cc519406d3440001, 0x3d2ea2989888b440000, 0x29a4951ac068b440000, 0x6b34a108c82d3440000, 0x57748943406cb440000, 0x2714d51b006cb440000, 0x62f0281ae0aa3440000, 0x355d9902e0a8b440000, 0x692d9054c82d3440000, 0x57650605086d3440000, 0x3c34719885a8b440000, 0x67650143426cb440000, 0x6604b152226cb440000, 0x27051a53026cb440000, 0x5785b228426cb440000, 0x4b309610c268b440000, 0x6964a2c2c268b440000, 0x5704ad822a88b440000, 0x594494464268b440000, 0x590595805a88b440000, 0x3a34b6109888b440000, 0x6b589140c8353440000, 0x2ba895439888b440000, 0x672d8215486d3440000, 0x3304b85a8388b440000, 0x2304d7042b88b440000, 0x2706b2644568b440000, 0x2705a2546068b440000, 0x2305a204e568b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 268], checked_leaf (checkRow_sound (codes := [0x5960501cd0acb440000, 0x1921b11cc0ad3440000, 0x3a34961098a8b440000, 0x2a2cb1181868b440000, 0x277471434068b440000, 0x3a34b546082d3440000, 0x2714ad1d00acb440000, 0x62f040dae02a3440000, 0x6ba896169888b440000, 0x456588539868b440000, 0x692d8294c88d3440000, 0x57651035082d3440000, 0x353455910568b440000, 0x662dca33428cb440001, 0x278096981ab0b440000, 0x67008ab22a8cb440000, 0x278512b8428cb440000, 0x5785b138428cb440000, 0x5905b1005a8cb440000, 0x3a3595980268b440000, 0x5760ae030268b440000, 0x3984a19a2268b440000, 0x6604ae522268b440000, 0x390582c64268b440000, 0x343556911888b440000, 0x59608560c8753440000, 0x2a2d99322068b440000, 0x654552175888b440000, 0x63289615582d3440000, 0x5744d2c283a8b440000, 0x2b441502e3a8b440000, 0x3304c2ca83a8b440000, 0x3344c86a23a8b440000, 0x2b44b0546368b440000, 0x2344b1842c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289], checked_leaf (checkRow_sound (codes := [0x3b9c1602d088b440000, 0x6ba478d68088b440006, 0x1d643416988ab440001, 0x683474a608b13440000, 0x577489a3408cb440000, 0x2c2c8aa3588cb440001, 0x5c2e8a52d08cb440000, 0x3cf59016a0a8b440000, 0x27746e234088b440000, 0x3a34a6a6088d3440000, 0x2c2cae235888b440000, 0x2714d59b004cb440000, 0x6ba892969888b440000, 0x692d9052c84d3440000, 0x57650607084d3440000, 0x3c3472988568b440000, 0x2780b2981ab0b440000, 0x5785b226428cb440000, 0x6a05d22a5a8cb440000, 0x4b309590c288b440000, 0x3984ac1a2268b440000, 0x594494464268b440000, 0x6a0599d85a88b440000, 0x6b5890a0c8953440000, 0x2ba896239888b440000, 0x2d9896a2e0a8b440000, 0x574693528388b440000, 0x2b45d222c388b440000, 0x278518aa0b8a3440000, 0x2385b20a9888b440000, 0x2384b23a98a8b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290], checked_leaf (checkRow_sound (codes := [0x5964181ad068b440000, 0x1924391740753440001, 0x3d66161a9888b440000, 0x682ca6a608713440000, 0x57748d43404cb440000, 0x6b2d8103184cb440000, 0x5960d01ad04cb440000, 0x1921d11ac0ad3440000, 0x3a34b6109888b440000, 0x277471434068b440000, 0x382ca6a6088d3440000, 0x2b2c15031868b440000, 0x32e6a847a0a8b440000, 0x69359014c8ad3440000, 0x67a5063508ad3440000, 0x69ad9602c24cb440000, 0x6604b2b2224cb440000, 0x5785b238424cb440000, 0x5905b2005a4cb440000, 0x59a8b202c268b440000, 0x6604ae522268b440000, 0x67468e584268b440000, 0x590594405a68b440000, 0x69289484c88d3440000, 0x592d8014588d3440000, 0x33459858b388b440000, 0x3206b1583388b440000, 0x6385b255184cb440000, 0x2384b2555868b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 515], checked_leaf (checkRow_sound (codes := [0x755256b1ac088b4400e6, 0x73aecc6a840713440041, 0x12ada6aa82d888b440160, 0xd33621ae15888b440020, 0xf6b9ca0a108713440020, 0x176b58aa031070b440000, 0xeacf0a8532068b4400c0, 0xf1721daa3408d3440000, 0xf2834b32218a8b440000, 0x1727746e2840a8b440020, 0x172b2c0ea05888b440020, 0x72714d5a3408cb440040, 0xd62f0281b606a3440020, 0x764318a4ad82ab440040, 0xe672d930288ad3440001, 0x755ac6a420568b440040, 0x1a6765014642acb440020, 0x72b8570032a70b440040, 0x76b84710a6274b440040, 0xf34358ad21888b440020, 0x176b9d108508713440000, 0x15ad309aaa5888b4400c0, 0x172b2c02a2d888b440040, 0x1ae7a58296888d3440020, 0xf2704baaa4388b440020, 0xf2704d4206b88b440020, 0xd3304a86983a8b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521], checked_leaf (checkRow_sound (codes := [0x173b5c8282d088b440020, 0x756e4ba968088b4400e6, 0xf18f4c6aac0313440021, 0x175d6414169888b4400c0, 0x1729a495a2c0a8b440020, 0x136b34a0a0c88d3440020, 0xb577489a9402cb440020, 0x135960ca02d0acb440020, 0x1abce0b416a088b4400c0, 0xf1921d62ac02d3440040, 0x172a2cae221888b440000, 0x1727746e294028b440020, 0xf562ca654088d3440000, 0xebc2cda428568b4400c0, 0x1ae9ad9540c22cb440020, 0xf2780b2d81a30b440020, 0x1aa7051a56428cb440000, 0x1ad785b227022cb440000, 0x133a358eb20288b440000, 0x1ad9a8b1c0c228b440000, 0x173b84ac382228b440000, 0x1ad9449446c228b440000, 0x176bad1084c88d3440000, 0x176b8596469828b440040, 0xf5744ba588328b440020, 0x132b4416a0e328b440040, 0x12a984ae5c8328b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 522], checked_leaf (checkRow_sound (codes := [0x173b5c8018d0a8b440020, 0xf676cc54340713440021, 0x5bd2ea2989888b440160, 0x1729a4951ac068b440020, 0x136b34a108c82d3440020, 0x1ad9ad89338070b440000, 0xf6754d61a808cb440000, 0xd62f0281ae0aa3440020, 0x1ab55d9902e0a8b440000, 0x1ae92d9054c82d3440020, 0xee765060508ad3440000, 0x73c34719885a8b4400e0, 0x12e9a50142c2acb440020, 0xe6780d1522a70b440020, 0xea74616684270b440020, 0xe574616207270b440020, 0x174b309610c268b440000, 0x1ae964a2c2c268b440020, 0x1a5704ad822a88b440000, 0x1ad94494464268b440000, 0x1ad90595805a88b440000, 0xf3a34b6109888b440020, 0x176b589140c8353440000, 0x15aba895439888b4400c0, 0xee9768294c88d3440040, 0xe3304b85a8388b440020, 0xe2304d7042b88b440000, 0xe2706b2644568b440020, 0x1aa705a2546068b440000, 0xf2305a204e568b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 0) [row231, row232, row233, row234, row235, row236, row237, row238, row239, row240] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 261], checked_leaf (checkRow_sound (codes := [0x3916a20a506cb440000, 0x3c859282e04cb440001, 0x272a9543806cb440006, 0x1936a622c0ad3440001, 0x35155a40686cb440000, 0x3bacaa28406cb440000, 0x3ba19421086d3440000, 0x172c3543806d3440006, 0x3c859282a06cb440000, 0x19a99323406d3440000, 0x3b90b240506cb440000, 0x3ba50621086d3440000, 0x1936b0a2c0ad3440001, 0x19ac3323406d3440000, 0x6381b502e04e3440000, 0x3910b20a506cb440000, 0x39250688886d3440000, 0x35155342056cb440000, 0x3b829642026cb440000, 0x39029650426cb440000, 0x3916b003506cb440000, 0x3ba1b005086d3440000, 0x3b35aa28406cb440000, 0x3bac2205086d3440000, 0x392c2058886d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 289], checked_leaf (checkRow_sound (codes := [0x3bac0682e04d3440000, 0x3da99296204d3440000, 0x3d72b296204cb440000, 0x5626b0ca084d3440001, 0x3ba55642c04cb440000, 0x3b61a240c84d3440000, 0x3b2e94c2c04d3440001, 0x69289282c84d3440000, 0x1b4cd418e04d3440000, 0x1ba53298c04d3440000, 0x1764368c604d3440000, 0x5774360d084d3440000, 0x3ba1b008c84d3440000, 0x6ba58408c84d3440000, 0x3329d088e84d3440000, 0x67a6a2c00c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292], checked_leaf (checkRow_sound (codes := [0x39351052d04cb440000, 0x6595131ae04cb440000, 0x35a2b21ac04cb440000, 0x65541682e04cb440000, 0x35a2b2c2c04cb440000, 0x352aa282e04cb440000, 0x6785b052a04cb440000, 0x3bacb216804cb440000, 0x262e951a204cb440000, 0x2c34b142e84cb440000, 0x2ba89502e04cb440000, 0x2ba8b102e04cb440000, 0x3ba5b216804cb440000, 0x3335b846a04cb440000, 0x35b58852e04cb440000, 0x63b542cae04cb440000, 0x33a8885ae04cb440000, 0x55a55252c04cb440000, 0x656e5442e04cb440000, 0x35a4c85a604cb440000, 0x35b5885a604cb440000, 0x35b4a85a604cb440000, 0x3b84b210c24cb440000, 0x39459602c24cb440000, 0x67458258424cb440000, 0x67acb448424cb440000, 0x67a89452a04cb440000, 0x2ba5b142c04cb440000, 0x2634b552204cb440000, 0x6385560ae04cb440000, 0x23ac0354e04cb440000, 0x35b0aaca604cb440000, 0x35b0aa5a604cb440000, 0x2304b855604cb440000, 0x2330b355604cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 517], checked_leaf (checkRow_sound (codes := [0xf679512d0508cb440000, 0x173d10b418e04cb4400c1, 0x173b2a9ac2c04cb4400e6, 0xf1936a622c0ad3440021, 0xf47355a40684cb440001, 0xf6774aa2840acb440000, 0xf672982d4088d3440000, 0x13392abac2c04cb4400e6, 0xead709052e04cb4400c0, 0xf4d30aad2e04cb4400c0, 0xf4710d0c1502eb440000, 0xf47260551084eb440000, 0xf1936b0a2c0ad3440021, 0xf2aa8daa2e08cb440020, 0xee5709052e02d3440020, 0xe6710d20a50acb440000, 0xe6726068888ad3440000, 0xf47355342054cb440001, 0xf470298ca022eb440000, 0xe67029a5042acb440000, 0xf67951652108cb440000, 0xf672912aa088d3440000, 0xf6735aa2a408cb440000, 0xf4734210b084eb440000, 0xe6734205888ad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 0) [row226, row227, row228, row229] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 261], checked_leaf (checkRow_sound (codes := [0x3ce6041960693440000, 0x34d69752c088b440006, 0x6bae8ab22068b440000, 0x2c1496981868b440000, 0x6a2c8ab22068b440000, 0x29a292b34068b440000, 0x5773913840a8b440000, 0x6b2bb1005888b440000, 0x26e55b530068b440006, 0x2ce214196068b440000, 0x2da215e36068b440000, 0x5da58688d8293440000, 0x2d6215c36068b440000, 0x2b9c42d3a068b440000, 0x2b6442b06068b440000, 0x5d61125058693440000, 0x3d611ac858a93440000, 0x1b7422b220693440000, 0x3b5c22c808693440000, 0x1d7421da60693440000, 0x5d448650d8293440000, 0x3d46b21958293440000, 0x3d58c64b08693440000, 0x6b449488d8293440000, 0x6b65204858693440000, 0x592d700858293440000, 0x1bac22b060693440000, 0x1dac21ea60693440000, 0x6b6c21c808693440000, 0x1b6c4400636ab440000, 0x422cb804ec68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 265], checked_leaf (checkRow_sound (codes := [0x2ce2141ae088b440001, 0x34d69758c028b440006, 0x6bae8ab62028b440000, 0x2c1496961888b440000, 0x6a2c8ab21888b440000, 0x29a292b2c0a8b440000, 0x6a258ab62028b440000, 0x577391394028b440000, 0x6b6112e658893440006, 0x19742343a8693440000, 0x5d7421c948693440000, 0x1b01d608d8293440000, 0x1bac22b0e0293440000, 0x3d2c0e9b08693440001, 0x1d6c233760293440000, 0x6a2c9404e328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268], checked_leaf (checkRow_sound (codes := [0x2b62931ac068b440006, 0x3ce502c660293440000, 0x4b66ab10e068b440000, 0x2a22b610e068b440000, 0x59a4aa1ac068b440000, 0x2a2c56181868b440000, 0x27744e434068b440000, 0x2a2456b22068b440000, 0x5d60928658293440000, 0x3d60d64a58293440000, 0x1b741590e0293440000, 0x3b5c1640c8293440000, 0x1d74164358293440000, 0x3d46b0c358893440000, 0x59609090e8693440000, 0x3960b0b148693440000, 0x3d60a63b08693440000, 0x6b84b64658293440000, 0x632872c358293440000, 0x17aca21943293440000, 0x472cc2d843293440000, 0x4baca040cb293440000, 0x392cc2e843293440000, 0x59aca046c8293440000, 0x682c94560b293440000, 0x19ac945858293440000, 0x33288c18c5293440000, 0x43a88c5318293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 273], checked_leaf (checkRow_sound (codes := [0x3ce6a6c620293440000, 0x1b1d8758c0293440006, 0x2c1496c61828b440000, 0x2d5c885ae028b440001, 0x1d9d941ae0293440001, 0x2da2b01b182b3440000, 0x6b2bb1011828b440000, 0x2c25b2c61828b440000, 0x1d63161ae0293440001, 0x6b2d621118293440000, 0x2d9d0a5ae028b440001, 0x1da5214b182b3440000, 0x5d6e901958293440000, 0x5d6e91095828b440000, 0x5944d2c41828b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289], checked_leaf (checkRow_sound (codes := [0x3d602c4360693440001, 0x3b298f5840693440006, 0x2814b8ea2068b440000, 0x6a2694b220693440000, 0x596691334068b440000, 0x3ba5305108693440000, 0x3c23a65220693440000, 0x3b64629060693440000, 0x6a2cb0b808693440000, 0x3bac761840693440000, 0x3d6c1a1948693440000, 0x3d2cc31868693440000, 0x39ac22c148693440000, 0x39a8958948693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292], checked_leaf (checkRow_sound (codes := [0x34f4ba98c048b440006, 0x2b74d5962048b440000, 0x2c24b4c61848b440000, 0x6624559a2068b440000, 0x29a4959ac048b440000, 0x662455d22068b440000, 0x577489c34068b440000, 0x6b2d88031868b440000, 0x2ce0a0c76048b440000, 0x2925ce174048b440000, 0x2a257610e048b440000, 0x2a2cae181848b440000, 0x27746e434048b440000, 0x2a24aeb22048b440000, 0x2b2c0e831848b440000, 0x3d4690c358a93440000, 0x6b5890c0c8a93440000, 0x3d7090c358a93440000, 0x3d583a58c8893440000, 0x2b2c02971848b440000, 0x69289610c8693440000, 0x592d804258693440000, 0x272c03032b48b440000, 0x2c2ca052e348b440000, 0x262ca2434348b440000, 0x53ac614cc4a8b440000, 0x23ac1856e048b440000, 0x29288c584348b440000, 0x262c94464548b440000, 0x23288c3b6048b440000, 0x222c9456c448b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296], checked_leaf (checkRow_sound (codes := [0x3d7020d720693440000, 0x34a4b29cc068b440006, 0x330cd4cac0693440001, 0x1b4e1282e0693440000, 0x3b2e9498c0693440000, 0x6ba4a088c8693440000, 0x33299888e8693440000, 0x3ba19408c8693440000, 0x3bac1490e0693440000, 0x3b611640c8693440000, 0x5625c64a08693440001, 0x3ba5aa42c068b440000, 0x69059610c8693440000, 0x57aca44d08693440000, 0x172ca45c60693440000, 0x172cc35021693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524], checked_leaf (checkRow_sound (codes := [0x132b62931ac068b4400e6, 0x1abce502c6602934400c0, 0x174b66ab10e068b440000, 0x72a22b610e068b440040, 0xb59a4aa1ac068b440020, 0x172a2c56181868b440000, 0x1727744e434068b440020, 0xf2a2456b22068b440000, 0x175d609286582934400c0, 0x19bd60d64a58293440160, 0x171b741590e0293440020, 0x173b5c1640c8293440020, 0xf1d741643582934400c0, 0xf3d46b0c3588934400c0, 0x759609090e8693440020, 0x133960b0b148693440020, 0x1abd60a63b086934400c0, 0x176b84b64658293440040, 0x1a632872c358293440020, 0xf17aca21943293440020, 0xf472cc2d843293440020, 0x174baca040cb293440000, 0xeb92cc2e843293440020, 0x1ad9aca046c8293440000, 0x12e82c94560b293440000, 0x1a99ac945858293440000, 0x1a33288c18c5293440000, 0x1ac3a88c5318293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 0) [row217, row218, row219, row220, row221, row222, row223, row224] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 259], checked_leaf (checkRow_sound (codes := [0x4b2b92e2c048b440006, 0x3ce89052e048b440000, 0x6b758e42c048b440000, 0x5746901d5848b440000, 0x3a3596421848b440000, 0x3d60da435848b440000, 0x27746e4440a8b440000, 0x6b740e405848b440000, 0x69aca1b3a048b440000, 0x6b7591c2c048b440000, 0x63859286e048b440000, 0x698415d2e048b440000, 0x6b44b042d848b440000, 0x69a4b2865848b440000, 0x23707a0aa068b440000, 0x5d289610d848b440000, 0x3d60b3435848b440000, 0x5d60734a5848b440000, 0x5d6c62c2e048b440000, 0x6b6c1182e048b440000, 0x6b6511885848b440000, 0x6b6511866048b440000, 0x2773b18460a8b440000, 0x6bad7042e048b440000, 0x6b650242d848b440000, 0x63acb5c11848b440000, 0x2b4612c44368b440000, 0x3b28d2831848b440000, 0x3b7476464048b440000, 0x392e128a5848b440000, 0x3346984b0348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 261], checked_leaf (checkRow_sound (codes := [0x4dabb282a068b440000, 0x3ce89052a068b440000, 0x6b758e428068b440000, 0x5dab9282a068b440000, 0x4384aed0a068b440000, 0x3b98b2405068b440000, 0x355c15506068b440000, 0x6b64d5c28068b440001, 0x3aee92c28068b440000, 0x63859286a068b440000, 0x2b75c1a32068b440000, 0x6b44b0429868b440000, 0x5928b2065068b440000, 0x23741686a068b440000, 0x29a5b1aa4068b440000, 0x2b75c1a32068b440000, 0x454511566068b440000, 0x2badb1a30068b440000, 0x2a2ca2231868b440000, 0x442d81566068b440000, 0x5d2896109868b440000, 0x642c55d22068b440000, 0x6b7411c21068b440000, 0x2b35ac046068b440000, 0x359caa4a4068b440000, 0x4d6e7290a068b440000, 0x6b6c1182a068b440000, 0x2b9d82846068b440000, 0x6bad7042a068b440000, 0x6b6502429868b440000, 0x339d802b6068b440000, 0x6b6c81831068b440000, 0x2b74b1c44068b440000, 0x2b6ccc046068b440000, 0x2b00b2c44368b440000, 0x536414276068b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 265], checked_leaf (checkRow_sound (codes := [0x4b2b93568028b440006, 0x3ce89056a028b440000, 0x6b758e468028b440000, 0x5d43901aa068b440000, 0x3d60da4298a8b440000, 0x3d7312435068b440000, 0x27746e454028b440000, 0x262cadd42028b440000, 0x29a5b1aac028b440000, 0x2773a1a3a088b440000, 0x45451156e028b440000, 0x2badb1a2c088b440000, 0x2a2ca222d888b440000, 0x542ea1465888b440000, 0x442ca156e028b440000, 0x2c2e95161888b440000, 0x3b35b0031068b440000, 0x2b35ac04e028b440000, 0x5d6c62c6a028b440000, 0x6b6511889828b440000, 0x6b651186a028b440000, 0x6bad7046a028b440000, 0x6b6502469828b440000, 0x67a894095328b440000, 0x2b4612c4c328b440000, 0x4585a9cac428b440000, 0x39289282a868b440000, 0x3b7476468028b440000, 0x2b00b2c4c328b440000, 0x4505b2a70328b440000, 0x576870470228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266], checked_leaf (checkRow_sound (codes := [0x69aca19ca068b440000, 0x6b7592168068b440000, 0x6358905aa068b440000, 0x2b75c1172068b440000, 0x69a4b2829868b440000, 0x5928b202d068b440000, 0x63a0b286a068b440000, 0x23741684e068b440000, 0x29a5b152c068b440000, 0x2773a119a068b440000, 0x45451152e068b440000, 0x2badb118c068b440000, 0x442d8152e068b440000, 0x542ea1431868b440000, 0x442ca1566068b440000, 0x5568c1466068b440000, 0x642c56962068b440000, 0x6b741210d068b440000, 0x23a516a0e068b440000, 0x642c56b22068b440000, 0x6b6c1016a068b440000, 0x6b6510429868b440000, 0x6b651032a068b440000, 0x6b75d032a068b440000, 0x6b68b216a068b440000, 0x6233bacaa068b440001, 0x6b6c8018d068b440000, 0x6b658032a068b440000, 0x2b74b222c068b440000, 0x63a3a25aa068b440000, 0x5364142ae068b440000, 0x4505b2a84368b440000, 0x576870484268b440000, 0x562c74484268b440000, 0x5305162ae068b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268], checked_leaf (checkRow_sound (codes := [0x4534561ac068b440000, 0x462c7690a068b440000, 0x5766721a8068b440000, 0x562cd2521068b440000, 0x277472234068b440000, 0x262caea22068b440000, 0x57b3b2988068b440001, 0x2b75b118c068b440000, 0x3370c2caa068b440000, 0x3944a19aa068b440000, 0x65ada842e068b440000, 0x6728b4431068b440000, 0x23a8ac45a068b440000, 0x237418556068b440000, 0x27a395530068b440000, 0x270515532068b440000, 0x35460ac36068b440000, 0x27ad1543a068b440000, 0x35760a536068b440000, 0x35a00a5a6068b440000, 0x27a8aec46068b440000, 0x6763a01aa068b440000, 0x673096911068b440000, 0x272d60236068b440000, 0x27a476a30068b440000, 0x662c9690a068b440000, 0x472dbb10a068b440000, 0x3c2596b2a068b440000, 0x27ae94236068b440000, 0x6774161aa068b440000, 0x3374c15d6068b440000, 0x6760b01aa068b440000, 0x29a4b022e868b440000, 0x276414236068b440000, 0x63b5885ae068b440000, 0x3364015d6068b440000, 0x35b4a15a6068b440000, 0x35b5815a6068b440000, 0x677082584268b440000, 0x2330a1daa068b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273], checked_leaf (checkRow_sound (codes := [0x4dabb2b0a028b440000, 0x3d58903aa028b440000, 0x5c2b92b0a028b440000, 0x3a3596409828b440000, 0x6bad8e468028b440000, 0x3a2bb2461028b440000, 0x6b740e409828b440000, 0x69aca1bca028b440000, 0x6b7591c68028b440000, 0x698415d6a028b440000, 0x6b44b0469828b440000, 0x69a4b2869828b440000, 0x5928b206d028b440000, 0x2b46d1a8e828b440000, 0x2773a1a9a028b440000, 0x2badb1a8c028b440000, 0x2a2ca228d828b440000, 0x542ea146e028b440000, 0x542ea1471828b440000, 0x5568c146e028b440000, 0x5d2896069828b440000, 0x3d60b34a9828b440000, 0x6b7411c0d028b440000, 0x5d60734a9828b440000, 0x2da516551828b440000, 0x596c62e6a028b440000, 0x6b6c1186a028b440000, 0x6b7411889828b440000, 0x2773b1856028b440000, 0x2b63a2051828b440000, 0x39a894075428b440000, 0x2b2d94051828b440000, 0x3b28d2889828b440000, 0x392e128a9828b440000, 0x542ea22c1c28b440000, 0x382cb2501a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 274], checked_leaf (checkRow_sound (codes := [0x34f58a174088b440000, 0x3a3596109888b440000, 0x3d60da1a9888b440000, 0x3d5e121ad088b440000, 0x27746e234088b440000, 0x6b740e029888b440000, 0x2ba8ad178488b440000, 0x63a502b68488b440000, 0x23a8ad078488b440000, 0x6b60a0169c88b440000, 0x6b80a2b29c88b440000, 0x6a2ca032d488b440000, 0x23747854c488b440000, 0x29a5ad52c088b440000, 0x55041532e888b440000, 0x2badad18c088b440000, 0x2a2ca118d888b440000, 0x542ea132e088b440000, 0x542ea1331888b440000, 0x542581366888b440000, 0x5568c1366088b440000, 0x3d60ba1a9888b440000, 0x6b740e10d088b440000, 0x5d607a529888b440000, 0x2da516a31888b440000, 0x65285698d888b440000, 0x6b6502169888b440000, 0x63acb5889888b440000, 0x532ba02b1888b440000, 0x6bad0e02d088b440000, 0x2b461622c388b440000, 0x236e1a215888b440000, 0x57ad821c8388b440000, 0x3b7476328088b440000, 0x562ca2528388b440000, 0x3374b5098388b440000, 0x556ed0285888b440000, 0x576870384288b440000, 0x562c74384288b440000, 0x234476889888b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 276], checked_leaf (checkRow_sound (codes := [0x34f556970088b440000, 0x597562968488b440000, 0x597562968488b440000, 0x395e001ad488b440000, 0x3558aac2c488b440000, 0x297060235c88b440000, 0x29358d174088b440000, 0x635812ba8488b440000, 0x3d6c0d9a8488b440001, 0x2b45a1171888b440000, 0x6775b0328488b440000, 0x5960b032d088b440000, 0x2346b634c488b440000, 0x2ba6ad10c488b440000, 0x65650ab2c488b440000, 0x2d6b19174488b440000, 0x2b70a110dc88b440000, 0x556bc8334488b440000, 0x3544c852c488b440000, 0x556cc8364488b440000, 0x6b688c16a088b440000, 0x6b708c189888b440000, 0x396698529888b440000, 0x2823b2a21888b440000, 0x6542b21ad888b440000, 0x4b6816169888b440000, 0x63a58e8a9888b440000, 0x436301595888b440000, 0x6b6c0c18d088b440000, 0x2b758e22c088b440000, 0x2b756022e088b440000, 0x574582988388b440000, 0x2b40b622c388b440000, 0x4760a042ab88b440000, 0x337615494388b440000, 0x4544b5384388b440000, 0x4544b5085888b440000, 0x396c10605a88b440000, 0x234411da9888b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289], checked_leaf (checkRow_sound (codes := [0x556393174048b440006, 0x64e893176048b440006, 0x554390e76048b440006, 0x27746e434048b440000, 0x262cadd22048b440000, 0x23a0ae415848b440000, 0x69aca19ca068b440000, 0x6b7591968088b440000, 0x6984159aa068b440000, 0x6b44b0169888b440000, 0x23707a0ae048b440000, 0x23741686e048b440000, 0x29a5b1d2c048b440000, 0x2773a199a048b440000, 0x2badb198c048b440000, 0x2a2ca218d848b440000, 0x442ca1566068b440000, 0x5568c1466068b440000, 0x5d2894869888b440000, 0x2b35ac02e048b440000, 0x5d60734298a8b440000, 0x2da516531848b440000, 0x2d6c62176048b440000, 0x6b651182a068b440000, 0x2773b1836048b440000, 0x2b63a2031848b440000, 0x2b4612c2c348b440000, 0x2b46b9c2c448b440000, 0x2b2d94031848b440000, 0x2b747642c048b440000, 0x2b00b2c2c348b440000, 0x392e128298a8b440000, 0x234476891848b440000, 0x230516b91848b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290], checked_leaf (checkRow_sound (codes := [0x6b7592168068b440000, 0x3a34b6109888b440000, 0x3560b2635848b440000, 0x357472334048b440000, 0x262caea22068b440000, 0x6b7412029868b440000, 0x65740f176048b440000, 0x6345d446a068b440000, 0x65740f176048b440000, 0x652d90335848b440000, 0x237078456068b440000, 0x63a0babae048b440000, 0x29a58d52c0a8b440000, 0x454512b2e048b440000, 0x55ad8e98c048b440000, 0x542ea232e048b440000, 0x542ea2331848b440000, 0x442ca2b66048b440000, 0x5568c2366048b440000, 0x35609a1d5848b440000, 0x2b35a022e068b440000, 0x5d609a529868b440000, 0x553513531848b440000, 0x6bad8216a068b440000, 0x63acb6089868b440000, 0x436380595848b440000, 0x65688e334448b440000, 0x4585ae52c448b440000, 0x552d80531848b440000, 0x33ad9a888388b440000, 0x33409ac94348b440000, 0x4505b2b84348b440000, 0x542ea2605c48b440000, 0x23a870589888b440000, 0x230516c89868b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292], checked_leaf (checkRow_sound (codes := [0x5574521ac068b440000, 0x44255690e068b440000, 0x3a2d92161068b440000, 0x2ba5b222c068b440000, 0x263596a22068b440000, 0x67a89682a068b440000, 0x2b059918e868b440000, 0x634482baa068b440000, 0x2b75a118e068b440000, 0x6760b6331068b440000, 0x63a582baa068b440000, 0x23a894356068b440000, 0x2b3515172068b440000, 0x45408ab36068b440000, 0x282c15176068b440000, 0x442c0ab36068b440000, 0x262512b46068b440000, 0x27a816346068b440000, 0x56258e90a068b440000, 0x2ba8b022e068b440000, 0x27758c236068b440000, 0x2b6510231868b440000, 0x6760161aa068b440000, 0x53ad1a3aa068b440000, 0x532d014b1868b440000, 0x29a6b022e868b440000, 0x277094236068b440000, 0x67289452a068b440000, 0x63a512baa068b440000, 0x5368813d6068b440000, 0x576882384268b440000, 0x562ca2384268b440000, 0x2344b4489868b440000, 0x2330b2baa068b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296], checked_leaf (checkRow_sound (codes := [0x3bacb2168068b440000, 0x55ac521ac068b440000, 0x3b859202d068b440000, 0x2ba5b222c068b440000, 0x263596a22068b440000, 0x67a89682a068b440000, 0x656a129ce068b440000, 0x3ba5b2168068b440000, 0x3235b846a068b440000, 0x6575a842e068b440000, 0x3944b442d068b440000, 0x6385a84ae068b440000, 0x23a89854e068b440000, 0x3572b2c2c068b440000, 0x292e1552e068b440000, 0x35b0aac2e068b440000, 0x34260a5a6068b440000, 0x35b0aaca6068b440000, 0x35b0aa5a6068b440000, 0x3935801ad068b440000, 0x2b2ea022e068b440000, 0x2b66a022e068b440000, 0x35a55252c068b440000, 0x67a8b01aa068b440000, 0x2ba8b022e068b440000, 0x2c34b222e868b440000, 0x2bac1422e068b440000, 0x63b50a5ae068b440000, 0x33ac015ae068b440000, 0x35b5815a6068b440000, 0x35b4a15a6068b440000, 0x6774b6084268b440000, 0x662d82c84268b440000, 0x2384b85aa068b440000, 0x2380ba5aa068b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321], checked_leaf (checkRow_sound (codes := [0x4b2b97168088b440006, 0x3ce88296a088b440000, 0x6b758e168088b440000, 0x574680ea9888b440000, 0x3a3596109888b440000, 0x3d60da1a9888b440000, 0x3d5e121ad088b440000, 0x27746e234088b440000, 0x2a23a6a6088a3440000, 0x6b740e029888b440000, 0x5d6094869888b440000, 0x6758761a8488b440000, 0x6b741190d088b440000, 0x2b6115a0c88a3440000, 0x65585652c488b440000, 0x2b660eacc88a3440000, 0x5d6874168488b440000, 0x6b6881968488b440000, 0x6b4581829c88b440000, 0x6b4581b28488b440000, 0x2773a1a34488b440000, 0x2b43b0221c88b440000, 0x6560561ad888b440000, 0x6b6502169888b440000, 0x6763a296888a3440000, 0x355d202ac88a3440000, 0x6bad1182d088b440000, 0x65285652c388b440000, 0x2b2d15acc88a3440000, 0x2b290ea0c88a3440000, 0x17a98252838ab440000, 0x17a882508b8ab440000, 0x2b2d0420cb8a3440000, 0x562ca2528388b440000, 0x672d61d2888a3440000, 0x552d0426c88a3440000, 0x556c04260b8a3440000, 0x352e202a0b8a3440000, 0x576870464288b440000, 0x562c74464288b440000, 0x2728ac3a888a3440000, 0x262c7456818a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322], checked_leaf (checkRow_sound (codes := [0x69ad0d9ca088b440000, 0x6b758e168088b440000, 0x637082b6a088b440000, 0x6980ae96a088b440000, 0x6b44a2169888b440000, 0x69a4b4329888b440000, 0x5928b032d088b440000, 0x63a0b436a088b440000, 0x23351034e888b440000, 0x3966a01a9888b440000, 0x3974a0175088b440000, 0x2835aea2c488b440000, 0x6963a0529888b440000, 0x2b60c0231d88b440000, 0x6b6c0c16a088b440000, 0x6b650c429888b440000, 0x6b650c32a088b440000, 0x2773ac236088b440000, 0x2b63a0231888b440000, 0x6b6d0c168488b440000, 0x3b6894168488b440000, 0x63750e809c88b440000, 0x634311515c88b440000, 0x6728a0631388b440000, 0x656a0c336088b440000, 0x298576a2c488b440000, 0x2b2da0231888b440000, 0x3b28d4189888b440000, 0x2bad7422e088b440000, 0x2900b2a2c388b440000, 0x392e14529888b440000, 0x322dda80a388b440000, 0x3300b95b0388b440000, 0x5505b13a4388b440000, 0x542ea1605c88b440000, 0x662cae806288b440000, 0x382cb2805a88b440000, 0x23ac62809c88b440000, 0x234411da9888b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521], checked_leaf (checkRow_sound (codes := [0xf4b2b93568028b4400e6, 0x1abce89056a028b4400c0, 0x176b758e468028b440000, 0xf5d43901aa068b4400c0, 0x12bd60da4298a8b4400c0, 0x1abd7312435068b4400c0, 0x1727746e454028b440020, 0x17262cadd42028b440000, 0x1329a5b1aac028b440020, 0x1aa773a1a3a088b440000, 0x1ac5451156e028b440000, 0x132badb1a2c088b440020, 0x172a2ca222d888b440000, 0x1ad42ea1465888b440000, 0x1ac42ca156e028b440000, 0x12ac2e95161888b4400c0, 0xf3b35b0031068b440020, 0x132b35ac04e028b440020, 0x75d6c62c6a028b440100, 0x176b6511889828b440000, 0x176b651186a028b440000, 0xf6bad7046a028b440040, 0x176b6502469828b440000, 0xf67a894095328b440000, 0x132b4612c4c328b440020, 0x174585a9cac428b440040, 0xf39289282a868b440020, 0x173b7476468028b440020, 0x132b00b2c4c328b440000, 0x1ac505b2a70328b440000, 0x1ad76870470228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545], checked_leaf (checkRow_sound (codes := [0x163b5eb310a068b4400c0, 0x1abd457418a068b4400c0, 0xf3c2d90d0a068b4400c0, 0x1735746a434068b440020, 0x17342cad522068b440000, 0xebc2eb352a068b4400c0, 0x73b2eb1988068b440041, 0x73b3572988068b440040, 0xf6945119aa068b440020, 0x73944741aa068b440040, 0xee370b606a068b440020, 0xd6370d2a76068b440020, 0xf55a551d30068b440020, 0xb35050ed32068b440000, 0xf55a5519b0068b440020, 0xab5ad0ec3a068b440000, 0x1ac42ca1566068b440000, 0x1ac528a1566068b440000, 0x133d58b08aa068b4400c0, 0x13352ba8036068b440020, 0xf642c55d22068b440020, 0x1735a38ad30068b440020, 0xf5c2c7610a068b4400c0, 0x176b651182a068b440000, 0x176b75d182a068b440000, 0xb35ae82836068b440000, 0xf6b658182a068b440020, 0xf553589d30068b440020, 0xf3574a8036068b440020, 0x1739a47602a868b440040, 0xb35640e836068b440000, 0xf3b2d1282a068b440020, 0x193330ac2b6068b440000, 0x19530516276068b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 0) [row200, row201, row202, row203, row204, row205, row206, row207, row208, row209, row210, row211, row212, row213, row214, row215] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 261], checked_leaf (checkRow_sound (codes := [0x2b9595a84070b440000, 0x3b6bc0a2e0913440000, 0x5773a11660523440000, 0x2995b1a34070b440000, 0x4a34a0a858713440000, 0x322e22c358913440000, 0x5d488a5058713440000, 0x3b4ab80858523440000, 0x3b95b002d090b440000, 0x34d5a80a6070b440000, 0x6595aa0a5890b440000, 0x4c252a50d8313440000, 0x3371088958523440000, 0x4b6b81085850b440000, 0x6a2d5022d890b440000, 0x6b7400a318713440000, 0x596c203888713440000, 0x4b95a1885070b440000, 0x6595a98a6070b440000, 0x4515a80a5890b440000, 0x3b6c0d066050b440000, 0x696c043a88713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 265], checked_leaf (checkRow_sound (codes := [0x18eea42ae0313440001, 0x1799b9a940313440000, 0x65956a90e0323440000, 0x6a2d8428d8313440000, 0x6b5ea8a8c0323440000, 0x542aad1118323440000, 0x562cad30a030b440000, 0x68a8bac69830b440006, 0x6753a40950323440000, 0x3b73a806a030b440000, 0x6a2d5028d830b440000, 0x4b95a188d030b440000, 0x6b6a8284e030b440000, 0x6595a98ae030b440000, 0x694096a68330b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268], checked_leaf (checkRow_sound (codes := [0x636b215720313440000, 0x479dad4a40313440000, 0x459da33a60313440000, 0x339ca55700313440000, 0x3435b30858313440000, 0x1434b60358313440000, 0x682cb584c8313440000, 0x432bd41558313440000, 0x19acad1ac0313440000, 0x1a2b151720313440000, 0x422e14bae0313440000, 0x196c111ad8313440000, 0x336e10dd18313440000, 0x1585163358313440000, 0x334570d4e0313440000, 0x3d46955858313440000, 0x1b68ad10e0313440000, 0x4ba8ad40c8313440000, 0x1da8955318313440000, 0x1b581518c4313440000, 0x59680d505c313440000, 0x382b155644313440000, 0x1b6b01031c313440000, 0x4b7015065c313440000, 0x522b82141d313440000, 0x17ac151b03313440000, 0x576e114a43313440000, 0x4b688140cb313440000, 0x396e135443313440000, 0x69ac02b4c8313440000, 0x582d82340b313440000, 0x19ad825458313440000, 0x334560d4c4313440000, 0x4385629518313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273], checked_leaf (checkRow_sound (codes := [0x6a2d60a720313440000, 0x3b9ca8272830b440000, 0x682ab02ad830b440000, 0x199d3a2740313440000, 0x3414ab511830b440000, 0x34329550e030b440000, 0x1903a55098323440000, 0x1d48aa8718313440000, 0x34ae50095830b440000, 0x3b95b0071030b440000, 0x6b6a74051830b440000, 0x6595aa0b1830b440000, 0x3574a08760313440000, 0x4b74a8089830b440000, 0x6628aea88430b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276], checked_leaf (checkRow_sound (codes := [0x43a3a54ac0313440000, 0x4435ac6660313440000, 0x182e8152d8313440000, 0x399db15640313440000, 0x33a5a21b98313440000, 0x142c760a58313440000, 0x335cd41560313440000, 0x4744758508313440000, 0x18ee1552e0313440000, 0x436e0e9ce0313440000, 0x1bacad42c0313440000, 0x1a2c1542d8313440000, 0x322e161b18313440000, 0x142d12b858313440000, 0x422d8e9518313440000, 0x3b7015085c313440000, 0x19ab1552c4313440000, 0x596e0d3a44313440000, 0x38ee0150cc313440000, 0x4d46ad5644313440000, 0x1b60151718313440000, 0x476e0ee444313440000, 0x596c01c4c8313440000, 0x1ba8ad02e0313440000, 0x1da87552e0313440000, 0x6b687140c8313440000, 0x5768110a63313440000, 0x1b6c0102e3313440000, 0x462c155843313440000, 0x522c619425313440000, 0x17ad61e460313440000, 0x574561c40c313440000, 0x422d829503313440000, 0x32358294c4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289], checked_leaf (checkRow_sound (codes := [0x6a2d609720513440000, 0x4ba56ac2c050b440000, 0x6a2d8442d8513440000, 0x59a56a1ac050b440000, 0x562cad306050b440000, 0x594395405850b440000, 0x5d488a8658913440000, 0x34d5a802e0b0b440000, 0x6b5570029890b440000, 0x6595aa039890b440000, 0x6b558182a070b440000, 0x6595a983a070b440000, 0x4515a80318b0b440000, 0x622d614a1c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292], checked_leaf (checkRow_sound (codes := [0x45ab56c2c050b440000, 0x640e4c5660523440000, 0x59ab511ac090b440000, 0x35a9546858523440000, 0x458568585850b440000, 0x562d69846090b440000, 0x5944aa045870b440000, 0x3b6e051720713440000, 0x576e08b2a0723440000, 0x4a2e0542d8913440000, 0x342e161a58913440000, 0x262a12b46070b440000, 0x29420e545890b440000, 0x3570444358523440000, 0x44e85452e050b440000, 0x35ac54531850b440000, 0x34ec0842e850b440000, 0x6ba8051718913440000, 0x676c10b548713440000, 0x6769025508713440000, 0x45ab5452e050b440000, 0x352868332850b440000, 0x352854531850b440000, 0x676b0e1548913440000, 0x5768223508713440000, 0x442d6a806350b440000, 0x342d8a805c50b440000, 0x62350a515c50b440000, 0x638509d15c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296], checked_leaf (checkRow_sound (codes := [0x19752152e0713440001, 0x198da152e0713440000, 0x158dca82e0723440000, 0x1631ba8850723440000, 0x1621ba8460713440000, 0x67a1b44548713440000, 0x33483550e0713440000, 0x39489550c8713440000, 0x6bac2028c8713440000, 0x338d8558c0713440000, 0x682cb084c8713440000, 0x478538540c713440000, 0x6606b5444470b440000, 0x1605d56501723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304], checked_leaf (checkRow_sound (codes := [0x18561552d8923440000, 0x17a9a11b18913440000, 0x34ae58531890b440000, 0x181d3852d0923440000, 0x479d343548913440000, 0x181d3a8458913440000, 0x4348a50b18913440000, 0x6bab042708913440000, 0x198d7952c0913440000, 0x69487550c8913440000, 0x662bac1508913440000, 0x6806b5344390b440000, 0x396901540b923440000, 0x282a62e4c8923440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321], checked_leaf (checkRow_sound (codes := [0x5d48928658513440000, 0x3d48d2d858513440000, 0x1b691590e0513440000, 0x4ba915c0c8513440000, 0x3ce886d8c8513440001, 0x1da912d318513440000, 0x2d4855d644523440001, 0x43ab816ac550b440000, 0x1ba91582e0513440000, 0x3d2874d708513440001, 0x1da90ed2e0513440000, 0x6b690e40c8513440000, 0x53ac614cc550b440000, 0x6b4518266350b440000, 0x6a2dc0285c50b440000, 0x33458c28e850b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324], checked_leaf (checkRow_sound (codes := [0x2bacad42c050b440000, 0x2b9d15172050b440000, 0x557508b2e0523440000, 0x29ad8d1ac050b440000, 0x2a350542d8523440000, 0x35a8ca9858523440000, 0x4580aab85850b440000, 0x262b12b46050b440000, 0x29440e545850b440000, 0x3b6e80189850b440000, 0x3bad80171050b440000, 0x34ed4052e050b440000, 0x6b6b80429850b440000, 0x65ad50531850b440000, 0x6928ac16a850b440000, 0x4b68ac429850b440000, 0x4b70ac32a050b440000, 0x279cac232850b440000, 0x2b5d14231850b440000, 0x4b6e0c168450b440000, 0x4ba8a0169c50b440000, 0x421eb830ac50b440000, 0x435e15015c50b440000, 0x678580531350b440000, 0x6b6c0c32a050b440000, 0x65ad4c52e050b440000, 0x452d40531850b440000, 0x3946b01a9850b440000, 0x29a3b022e850b440000, 0x2b60b422e050b440000, 0x3b70b0429850b440000, 0x3226ba00ab50b440000, 0x3360d5016350b440000, 0x3570b5006350b440000, 0x45ad15005c50b440000, 0x4743b4306250b440000, 0x382cb6005a50b440000, 0x2343b6009c50b440000, 0x222cb5809c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517], checked_leaf (checkRow_sound (codes := [0x132b9595a84070b440020, 0xf29abc2d2e050b440000, 0x1ad773a11660523440000, 0x132995b1a34070b440020, 0x174a34a0a858713440000, 0x1a342cc2c358313440000, 0x135d488a50587134400c0, 0xf3b4ab80858523440020, 0x1338d5b00a5070b440020, 0x1334d5a80a6070b440020, 0xf6556aa0858b0b440020, 0x134c2d2ac0d83134400c0, 0xf3371088958523440020, 0x174b6b81085850b440000, 0x1768229452d850b440020, 0x176b7400a318713440000, 0x1ad96b804298313440000, 0x134b95a1885070b440020, 0x136595a98a6070b440020, 0xf2954b00458b0b440020, 0x173b6c0d066050b440000, 0x1ad76c0c32a0313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 0) [row187, row188, row189, row190, row191, row192, row193, row194, row195, row196, row197, row198] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 1) [row186, row199, row216, row225, row230, row241, row244] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 259], checked_leaf (checkRow_sound (codes := [0x16e4ba98c0453440006, 0x550aba4ac02d3440001, 0x6bad11c058453440000, 0x5d641583084d3440000, 0x6b656240c8453440000, 0x6badcc42e0453440000, 0x32e1caeac0853440000, 0x64e0c81a60713440000, 0x5534a9d2c0853440000, 0x64346ac108653440000, 0x1d01b583204d3440000, 0x2935762a40653440000, 0x2ba5762300653440000, 0x2a23b62808653440000, 0x23202eaa18853440000, 0x6504a9e2e8853440000, 0x6301b588e0453440000, 0x65a4aa8658853440000, 0x65a06ac360653440000, 0x59ac118a58453440000, 0x2960732608a53440000, 0x3d289ad858453440000, 0x6a2e9642c84d3440000, 0x2625931088ad3440000, 0x29a0742065653440000, 0x2920770888653440000, 0x236314282c653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 261], checked_leaf (checkRow_sound (codes := [0x5361620950653440000, 0x16e4ba9880653440006, 0x34f2d64ac0253440001, 0x69a415d098253440000, 0x2b2e95a2c0853440000, 0x5d641582888d3440000, 0x2b3595a700253440000, 0x6badcc42a0653440000, 0x4525c9b940253440000, 0x64e0c81ae0313440000, 0x542cad1118313440000, 0x35746a3940253440000, 0x55641506e0253440000, 0x1d01b582a08d3440000, 0x2935762ac0253440000, 0x2ba57622c0853440000, 0x2a25ae2218853440000, 0x2ba5b9a0e0253440000, 0x3b9894c202713440000, 0x67589a9642b13440000, 0x57a0ad8902253440000, 0x56250dca22253440000, 0x4ba5158898253440000, 0x6a2e9642886d3440000, 0x2820d5a225653440000, 0x296096c683253440000, 0x29631aa360653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 262], checked_leaf (checkRow_sound (codes := [0x1b29158310713440000, 0x550aba56408d3440001, 0x69a4168298653440000, 0x2b2e951700653440000, 0x69a4a28688653440000, 0x2b35953840653440000, 0x6520ab17282d3440000, 0x64e0a81360713440000, 0x65a41542e82d3440000, 0x65a4aa8708653440000, 0x53a4150ae02d3440000, 0x6506ab1760653440000, 0x6301b586a0853440000, 0x65a4aa8318653440000, 0x55609502e0653440000, 0x63a03557a0653440000, 0x4b309610c22d3440000, 0x679d829a42713440000, 0x57a0ad8842853440000, 0x39250c560a853440000, 0x536605811a853440000, 0x59ac105298653440000, 0x59a5105688653440000, 0x2ba8954398313440000, 0x279d831548713440000, 0x2720b70508653440000, 0x2760d6e460653440000, 0x296616c4c8653440000, 0x27631ac468653440000, 0x236006c4e8653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 265], checked_leaf (checkRow_sound (codes := [0x53616208d0a53440000, 0x16e4ba9680853440006, 0x34e2d4cac0313440001, 0x2b2e95a300653440000, 0x5d641588882d3440000, 0x6b65624088653440000, 0x2b3595a640853440000, 0x2b1d942058853440000, 0x1d01b588a02d3440000, 0x2301af2d60653440000, 0x2ba096a060653440000, 0x2d20aeab08653440000, 0x2b60d5ac60653440000, 0x6506a9e360653440000, 0x6301b588a0653440000, 0x5560950660653440000, 0x6560a9c360653440000, 0x53a0353d60653440000, 0x3d589ad2c2853440000, 0x67589a9742313440000, 0x6b6015c062653440000, 0x6b6015890a653440000, 0x4b2e158888653440000, 0x459d810a58853440000, 0x6a2e9646882d3440000, 0x299d805298313440000, 0x296616ac60653440000, 0x2b6016868c653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517], checked_leaf (checkRow_sound (codes := [0x173319165110653440020, 0x1716e4ba98806534400e6, 0x734e2c6cac0313440041, 0x72a2eb1a218853440020, 0x72b2e95a2c0853440020, 0xf5d641582888d34400c0, 0x13233195a700a53440020, 0x73b98a2c2a0653440020, 0x71565c9b940313440040, 0xee4e0c81ae0313440020, 0x1ad42cad1118313440000, 0xf1574aa39402d3440020, 0x1a9424d550e02d3440000, 0xe9d01b582a08d34400c0, 0x172331762ac0853440020, 0x72ba57622c0853440020, 0x172a25ae2218853440000, 0x17222635aa20653440000, 0x173b9894c202713440000, 0x667589a9642b13440020, 0x19c3202d8b42853440000, 0x173b63144222653440000, 0x176b75118298853440000, 0xf67a0b2d2888d3440020, 0x72820d5a225653440020, 0x1aa36036c683853440000, 0xf29631aa360653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 0) [row179, row180, row181, row182, row183] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 259], checked_leaf (checkRow_sound (codes := [0x1ba0b182e0453440000, 0x2ce0a858e0253440000, 0x2365c5a620a53440000, 0x1825d1a218a53440000, 0x3c2c95c2084d3440000, 0x237485a700a53440000, 0x1d01b583204d3440000, 0x2b2ed5a0e0253440000, 0x1c259610d8453440000, 0x236685a8c0a53440000, 0x2a2595a620253440000, 0x542551d818253440000, 0x55284658086d3440000, 0x2d20aa83086d3440000, 0x2da0a628686d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266], checked_leaf (checkRow_sound (codes := [0x1ba81616a0653440000, 0x4566565640653440000, 0x34e65a8660853440000, 0x142cab02e0653440000, 0x15744e1740853440000, 0x662cae08882d3440000, 0x542ca988c8853440000, 0x159caa8858853440000, 0x2b2ed50660653440000, 0x2366854740653440000, 0x1a259510e0653440000, 0x2a25953060653440000, 0x2a25b13108653440000, 0x550559ea60653440000, 0x6301ac4aa02d3440000, 0x65a5503858a53440000, 0x1560885360653440000, 0x556059ea60653440000, 0x6520aac748653440000, 0x1b289610c2653440000, 0x637094b742853440000, 0x1920b442c2653440000, 0x1ba50210e2653440000, 0x622510d622653440000, 0x54254ec058853440000, 0x552852c0c82d3440000, 0x15588a5218853440000, 0x662eae1a888d3440000, 0x239d829558853440000, 0x2960b91ae02d3440000, 0x2920b844c82d3440000, 0x2720b5c4452d3440000, 0x2720b584602d3440000, 0x2766156a602d3440000, 0x292514440b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515], checked_leaf (checkRow_sound (codes := [0x171ba0b182e0453440020, 0xd1ce6aa98206534400c0, 0x172326a5a740853440040, 0x172226a5aa18853440020, 0x1abc2c95c2084d34400c0, 0x1723a4a5a740853440020, 0x159d01b583204d34400c0, 0x172334a5aac0853440020, 0x129c259610d84534400c0, 0x1723a4a5aac0853440020, 0xf222386aa20653440020, 0x171a34b1c218453440020, 0x173ba0a646084d3440020, 0x11ad20a983488d34400c0, 0xf23a0a629a86534400c0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 0) [row175, row176, row177] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 259], checked_leaf (checkRow_sound (codes := [0x330ea647404d3440001, 0x2d8e162ae02d3440000, 0x4d64b442c84d3440001, 0x6b650640c84d3440000, 0x6b60b082e04d3440000, 0x2b26b4a2c08d3440000, 0x2b6632a0e02d3440000, 0x2da4aa82c88d3440000, 0x27a474aa408d3440000, 0x2b2c14a0588d3440000, 0x662e74c3604d3440000, 0x67757418604d3440000, 0x662e74c3604d3440000, 0x662c7611084d3440000, 0x6a2cb642c84d3440000, 0x2b2cd4a6408d3440000, 0x2ba4b4a2c08d3440000, 0x2b25d4a0c88d3440000, 0x232034aa188d3440000, 0x6301b418e04d3440000, 0x662c7282604d3440000, 0x1a253442e04d3440000, 0x6b689042c84d3440000, 0x6425c8c660ad3440000, 0x2226b32708ad3440000, 0x62263611184d3440000, 0x272674aa408d3440000, 0x27257a90888d3440000, 0x2b609422c88d3440000, 0x2b4494a0588d3440000, 0x156cca40c1ad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 261], checked_leaf (checkRow_sound (codes := [0x69640683506d3440000, 0x330ea64680ad3440001, 0x2a36a622206d3440000, 0x4d64b442886d3440001, 0x65665640c8ad3440000, 0x2b61a221086d3440000, 0x2d20b8a3286d3440000, 0x2b6632a0606d3440000, 0x4d64b442886d3440000, 0x2b6414a0606d3440000, 0x662e74c2a0ad3440000, 0x67757418a02d3440000, 0x642dc8c3606d3440000, 0x542d8541086d3440000, 0x6a2cb642886d3440000, 0x2b2cd4a7002d3440000, 0x2ba4b4a3006d3440000, 0x2ba5b8a0e02d3440000, 0x2b603628086d3440000, 0x5824d610c22d3440000, 0x57a0ac19022d3440000, 0x1b44a682c28d3440000, 0x6b44a202ca8d3440000, 0x6425c8c7602d3440000, 0x2226b327488d3440000, 0x54253941086d3440000, 0x272674ab002d3440000, 0x23663690a06d3440000, 0x2b609423086d3440000, 0x2b4496a1086d3440000, 0x2974b221416d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 262], checked_leaf (checkRow_sound (codes := [0x592e1052d02d3440000, 0x6b66b216802d3440001, 0x642a9696202d3440000, 0x67641682a02d3440000, 0x2bacb142c02d3440000, 0x2b2da102e02d3440000, 0x6b60b016a02d3440000, 0x5925d296802d3440000, 0x56257290a02d3440000, 0x577472c2802d3440000, 0x2b641502e02d3440000, 0x6b651202982d3440000, 0x6366744aa02d3440000, 0x63a5705aa02d3440000, 0x6236b15ae02d3440000, 0x67857442a02d3440000, 0x662c7282a02d3440000, 0x542cad0a602d3440000, 0x5528ad0a602d3440000, 0x59a8b202c22d3440000, 0x5728ac43022d3440000, 0x6760ae58422d3440000, 0x596c82005a2d3440000, 0x63a0b608982d3440000, 0x622d995ce02d3440000, 0x6370705aa02d3440000, 0x23660c55602d3440000, 0x23288c55602d3440000, 0x237012c5182d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265], checked_leaf (checkRow_sound (codes := [0x69641483506d3440000, 0x330ea64a806d3440001, 0x4d64b446882d3440001, 0x6b650640886d3440000, 0x65665641486d3440000, 0x296480a0686d3440000, 0x6b60b082a06d3440000, 0x2b26b4a7002d3440000, 0x2da4aa87082d3440000, 0x27a474ab002d3440000, 0x2b6414a0e02d3440000, 0x2bacba28086d3440000, 0x2301b8ad606d3440000, 0x2d20b4ab086d3440000, 0x2b60d4ac606d3440000, 0x6301b418a06d3440000, 0x1a253442a06d3440000, 0x5425a509086d3440000, 0x6b689042886d3440000, 0x5824d610426d3440000, 0x1b44a683026d3440000, 0x5974a0180a6d3440000, 0x6b44a2030a6d3440000, 0x6426a8c3606d3440000, 0x2226b329486d3440000, 0x222636e2a06d3440000, 0x156cca41416d3440000, 0x296cd221416d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266], checked_leaf (checkRow_sound (codes := [0x53291058d02d3440000, 0x5d6e12b2a02d3440000, 0x2a36b116202d3440000, 0x6b651206882d3440000, 0x23a9b147402d3440000, 0x2b2da102e02d3440000, 0x662e761aa02d3440000, 0x67757442a02d3440000, 0x562d7a52a02d3440000, 0x662c7608882d3440000, 0x5424ad0a602d3440000, 0x65a50d5a602d3440000, 0x6b759232802d3440000, 0x6b6e9216802d3440000, 0x562c7250882d3440000, 0x236c3907602d3440000, 0x6b6cd202982d3440000, 0x6301b446a02d3440000, 0x676c7052a02d3440000, 0x6b60b616a02d3440000, 0x63a8315ae02d3440000, 0x52343608c22d3440000, 0x57a0ac48422d3440000, 0x47448c4a422d3440000, 0x5974a040ca2d3440000, 0x696c10505a2d3440000, 0x6ba50232a02d3440000, 0x62263608982d3440000, 0x232d2054e02d3440000, 0x27267553002d3440000, 0x27257a85082d3440000, 0x23742e85602d3440000, 0x2720ae84602d3440000, 0x55448a83182d3440000, 0x236006c5182d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268], checked_leaf (checkRow_sound (codes := [0x1b609416a02d3440000, 0x2726a51b006d3440000, 0x2b669506602d3440000, 0x27a4a553006d3440000, 0x2624a552206d3440000, 0x27ac110b086d3440000, 0x662ea61aa06d3440000, 0x6775a0c2a06d3440000, 0x662ea61aa06d3440000, 0x662cb088886d3440000, 0x542d8a08c82d3440000, 0x542d8b49486d3440000, 0x2734a553006d3440000, 0x27a4a51b006d3440000, 0x2626a551086d3440000, 0x2626a550606d3440000, 0x27203551086d3440000, 0x1729b842a06d3440000, 0x162c9852a02d3440000, 0x1a25a216a02d3440000, 0x5425a848c82d3440000, 0x64252a59486d3440000, 0x5624b08a426d3440000, 0x57a0a0c8426d3440000, 0x1b44b417022d3440000, 0x5744a0c14a6d3440000, 0x6626a652a06d3440000, 0x26253285086d3440000, 0x22253a95606d3440000, 0x2726a553006d3440000, 0x2725d485086d3440000, 0x276600d4606d3440000, 0x2720b414606d3440000, 0x27449509486d3440000, 0x1744b304296d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273], checked_leaf (checkRow_sound (codes := [0x4bac0688d02d3440000, 0x2a36a626202d3440000, 0x5dae3446a02d3440000, 0x2b2da0a0e02d3440000, 0x2b2da0a0e02d3440000, 0x6b60b086a02d3440000, 0x562570d0a02d3440000, 0x1c2532b0a02d3440000, 0x6b6510c0982d3440000, 0x1b2d06a0e02d3440000, 0x6ba8d4c6a02d3440000, 0x662e74caa02d3440000, 0x6a2cb646882d3440000, 0x65a50d53602d3440000, 0x1c3532d6a02d3440000, 0x5c25b0d8982d3440000, 0x1da886aae02d3440000, 0x662c7282a02d3440000, 0x1a253446a02d3440000, 0x6b689046882d3440000, 0x5528ad03602d3440000, 0x57a6ae11022d3440000, 0x1bb58640c22d3440000, 0x6b44a2070a2d3440000, 0x6944b0521a2d3440000, 0x2b26b4a7002d3440000, 0x2b609427082d3440000, 0x2720ae82a02d3440000, 0x554488d1182d3440000, 0x1b0586a0e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274], checked_leaf (checkRow_sound (codes := [0x3c25b2c6502d3440001, 0x65aab296202d3440000, 0x6432b352202d3440000, 0x64329752202d3440000, 0x652e56e0602d3440000, 0x656656e0602d3440000, 0x47287452a02d3440000, 0x2d68d133602d3440000, 0x47667682a02d3440000, 0x57a57252802d3440000, 0x572d120a882d3440000, 0x272d0d0a602d3440000, 0x662576c2a02d3440000, 0x67657602a02d3440000, 0x6225328aa02d3440000, 0x642dcb43602d3440000, 0x6225c55d602d3440000, 0x2d45d133602d3440000, 0x57ac7252802d3440000, 0x47667682a02d3440000, 0x5728b250882d3440000, 0x2728ad50602d3440000, 0x672d7442a02d3440000, 0x622c305aa02d3440000, 0x67b0b6c2a02d3440000, 0x6235855d602d3440000, 0x46358e88422d3440000, 0x67650ec8422d3440000, 0x6760aec8422d3440000, 0x4c25b256422d3440000, 0x4760b2880a2d3440000, 0x2b2d9933002d3440000, 0x26259305482d3440000, 0x262cae84602d3440000, 0x2728ae84602d3440000, 0x337032eaa02d3440001, 0x65a8ab43602d3440000, 0x23250455602d3440000, 0x6585ab43602d3440000, 0x23288455602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289], checked_leaf (checkRow_sound (codes := [0x1b419402d48d3440000, 0x4d4520d6848d3440000, 0x2b409aa6448d3440000, 0x2341c6aac48d3440000, 0x2b41b020cc8d3440000, 0x234110a0ec8d3440000, 0x6b44a096848d3440000, 0x1d4520d6848d3440000, 0x634626d6848d3440000, 0x2b4094a2c48d3440000, 0x674086d08c8d3440000, 0x27408ca06c8d3440000, 0x662e749aa08d3440000, 0x662e749aa08d3440000, 0x662c7610888d3440000, 0x542d8540c88d3440000, 0x6a2cb616888d3440000, 0x542d8d69488d3440000, 0x677066d2848d3440000, 0x236838a7448d3440000, 0x2b6032a0588d3440000, 0x2b683220c88d3440000, 0x1a253416a08d3440000, 0x5425a508c88d3440000, 0x6b689016888d3440000, 0x64252d4b488d3440000, 0x6b701602ca8d3440000, 0x6760acd8428d3440000, 0x4b6010866a8d3440000, 0x4760b0d00a8d3440000, 0x4360c2d0998d3440000, 0x2b6016a0cc8d3440000, 0x2b708226688d3440000, 0x27688c4a888d3440000, 0x23681227488d3440000, 0x2368061a988d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517], checked_leaf (checkRow_sound (codes := [0xf69a53650d02d3440020, 0x73b2e3646802d3440041, 0xf6764c6d0a02d3440021, 0x11dd763606a02d3440160, 0xf2935a62ac02d3440020, 0x11e52e46dc202d3440020, 0x757a8666aa02d34400e0, 0x7476666d0a02d3440040, 0x1a9765730aa02d34400c0, 0xb17640ea1602d3440000, 0x7662566d8a02d3440040, 0x12e7757418a02d3440040, 0x13662670d8a82d3440020, 0x19d424ad11602d3440000, 0x5e42dc8e9602d3440040, 0xf4b64d4c6802d3440020, 0x17477466d0a02d3440020, 0x17262cacaa202d3440000, 0x172728acaa202d3440000, 0x1ac62d8e91022d3440000, 0x1ae7650cd9022d3440020, 0x174b449488c22d3440000, 0xecc25b0cac22d34400c0, 0x176ba500c6a02d3440000, 0x172b2d98a7002d3440000, 0x1aa62cae90a02d3440000, 0x13277570a9402d3440020, 0x1aa76c0c1aa02d3440000, 0x1995a8a869602d3440000, 0xb17058ea1602d3440000, 0x171528154ae02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521], checked_leaf (checkRow_sound (codes := [0x131929128ad02d3440020, 0x176b65d0c6802d3440021, 0x174d2d9056882d34400c1, 0xf676414d0a02d3440020, 0x172bacb0a8c02d3440020, 0x5e56646dc202d3440020, 0x1717a172d0a02d3440040, 0xf2b26b4a7002d3440040, 0x1aada4aa87082d34400c0, 0x1757ac70d8802d3440020, 0x172b6414a0e02d3440000, 0xb17a52eaa202d3440000, 0x131741766aa02d34400c0, 0x7476666d0a02d3440020, 0xb17662ea1602d3440000, 0x12e7767282a02d3440020, 0x13562c7058882d3440020, 0x19d42cad03602d3440000, 0x1995682869602d3440000, 0x1ad760ae03022d3440000, 0x176b701640ca2d3440000, 0x6e7688ccb022d3440020, 0x174b6c9888c22d3440000, 0x1727607029482d3440020, 0x172b64b8a7002d3440000, 0x1aa728ae90a02d3440000, 0x5e585a8e9602d3440020, 0xb1b680728e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524], checked_leaf (checkRow_sound (codes := [0xb65a09456602d3440000, 0xf2da8b156602d34400e0, 0xf2b669506602d3440040, 0xf23ad3147402d3440020, 0x172b2d1108c82d3440000, 0xb1b2d1502e02d3440000, 0xf622536c6a02d3440040, 0x1ae365a606a02d3440020, 0xf1a2cd216a82d3440040, 0x19e225868aa02d3440020, 0x1ad42d8a08c82d3440000, 0x1995a6a85a602d3440000, 0xf2d46b13a602d34400c0, 0x1323ad3147402d3440020, 0xf43743686a02d3440020, 0xead28b157082d34400c0, 0x172328a550e02d3440000, 0xee32da446a02d3440020, 0xe962c9852a02d3440020, 0xf1a25a216a02d3440020, 0x1ad425a848c82d3440000, 0x1995a8885a602d3440000, 0x1ac3a88458c22d3440000, 0x1ad3aca608c22d3440000, 0x171bb59210c22d3440000, 0xee360a6c8c22d3440020, 0x172ba8a146602d3440020, 0x1aa22cb484e02d3440000, 0x1aa328b484e02d3440000, 0x13552e5256402d3440020, 0xea768c254602d3440020, 0x1aa92c0254c82d3440000, 0x199520a85a602d3440000, 0xb1b059502e02d3440000, 0x19a32880d5602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529], checked_leaf (checkRow_sound (codes := [0x74bac0688d02d3440020, 0x72a36a626202d3440020, 0xcddae3446a02d3440160, 0x132b2da0a0e02d3440020, 0x72b2da0a0e02d3440020, 0x176b60b086a02d3440000, 0x7562570d0a02d3440040, 0xe9c2532b0a02d34400c0, 0x176b6510c0982d3440000, 0xb1b2d06a0e02d3440000, 0x76ba8d4c6a02d3440020, 0x7662e74caa02d3440020, 0xf6a2cb646882d3440040, 0x5e5a50d53602d3440020, 0x131c3532d6a02d34400c0, 0x75c25b0d8982d34400c0, 0x151da886aae02d34400c0, 0x1ae62c7282a02d3440020, 0xf1a253446a02d3440020, 0x176b689046882d3440000, 0x19d528ad03602d3440000, 0x1ad7a6ae11022d3440000, 0x171bb58640c22d3440000, 0x176b44a2070a2d3440000, 0x12e944b0521a2d3440000, 0x72b26b4a7002d3440020, 0x172b609427082d3440020, 0x1aa720ae82a02d3440000, 0x7554488d1182d3440020, 0xb1b0586a0e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 0) [row161, row162, row163, row164, row165, row166, row167, row168, row169, row170, row171, row172, row173] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 259], checked_leaf (checkRow_sound (codes := [0x57253a52c04d3440006, 0x3d709602c84d3440000, 0x178d95d0604d3440000, 0x3d053418e04d3440000, 0x577485ca404d3440000, 0x3d659442c84d3440000, 0x276e85a060ad3440000, 0x2b6086a1086d3440000, 0x1da9b418e04d3440000, 0x67a594d8404d3440000, 0x676686d0604d3440000, 0x676686d1084d3440000, 0x2b05a628086d3440000, 0x3d849610c84d3440000, 0x2bac94a8406d3440000, 0x2b45d0a0606d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 262], checked_leaf (checkRow_sound (codes := [0x57603203506d3440000, 0x5734a652806d3440001, 0x3532b21ac02d3440000, 0x2b350508c88d3440000, 0x35a2b2c2c02d3440000, 0x270c1551086d3440000, 0x6785b052a02d3440000, 0x57748652806d3440000, 0x17719903606d3440000, 0x276e8503606d3440000, 0x262c3158086d3440000, 0x57608688886d3440000, 0x3b749616802d3440000, 0x6705a0c2a06d3440000, 0x35b58852e02d3440000, 0x6765a218886d3440000, 0x35682858c88d3440000, 0x67a5b252802d3440000, 0x158d4343606d3440000, 0x5424a88a606d3440000, 0x44242a89486d3440000, 0x64298ac9486d3440000, 0x3b84b210c22d3440000, 0x5784b088426d3440000, 0x576c10110a6d3440000, 0x576090106a6d3440000, 0x2b05a540c88d3440000, 0x2bac9542c02d3440000, 0x2629914a086d3440000, 0x6784b088886d3440000, 0x27290255086d3440000, 0x27351295086d3440000, 0x27051294606d3440000, 0x15458a08296d3440000, 0x27750254216d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266], checked_leaf (checkRow_sound (codes := [0x3b2d1018d02d3440000, 0x5726aec2802d3440001, 0x2b36b118c02d3440000, 0x2b351108c82d3440000, 0x27a58d58402d3440000, 0x2b658103182d3440000, 0x678516c2a02d3440000, 0x57a58e52802d3440000, 0x67749432a02d3440000, 0x3434aa82e02d3440000, 0x3b75a216a02d3440000, 0x6765a238882d3440000, 0x55a8883a602d3440000, 0x55688848582d3440000, 0x338db2c6802d3440000, 0x2a24b510e02d3440000, 0x6625b2c0882d3440000, 0x23b1950ae02d3440000, 0x2badb102e02d3440000, 0x57a58e98802d3440000, 0x638c943aa02d3440000, 0x55b58833602d3440000, 0x55b54298e02d3440000, 0x5371883d602d3440000, 0x3b06b210c22d3440000, 0x3221b608c22d3440000, 0x3b44b018c22d3440000, 0x576882380a2d3440000, 0x576cc238422d3440000, 0x2b05b140c82d3440000, 0x2b35b142c02d3440000, 0x2b459142182d3440000, 0x67a81652a02d3440000, 0x22299a84e02d3440000, 0x236102c5182d3440000, 0x2b70b518e02d3440000, 0x2744b635082d3440000, 0x27b0b634602d3440000, 0x2b059502e02d3440000, 0x23b03635602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268], checked_leaf (checkRow_sound (codes := [0x17858c1aa02d3440000, 0x2b76b146402d3440000, 0x162cad1a202d3440000, 0x23a43558c02d3440000, 0x2b28b108c82d3440000, 0x1ba0b103182d3440000, 0x2375310ae02d3440000, 0x22243550e02d3440000, 0x22243550e02d3440000, 0x2a2cb140c82d3440000, 0x23aca50ae02d3440000, 0x1b05b210c22d3440000, 0x1904b01ac22d3440000, 0x27858d50602d3440000, 0x1625ad52202d3440000, 0x1b84b142182d3440000, 0x15705698e02d3440000, 0x15045682e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274], checked_leaf (checkRow_sound (codes := [0x57288e83102d3440000, 0x17758e98802d3440001, 0x35aa9ac2c02d3440000, 0x1774ae82a02d3440001, 0x272d0d50602d3440000, 0x2b651140582d3440000, 0x4705ac52a02d3440000, 0x57748e52802d3440000, 0x2634ad52202d3440000, 0x276e8d03602d3440000, 0x2b609508c82d3440000, 0x2b689108582d3440000, 0x338116c6a02d3440000, 0x6705a232a02d3440000, 0x322c2a8ae02d3440000, 0x6229528ae02d3440000, 0x55a842c2e02d3440000, 0x62252a5b182d3440000, 0x2371b10ae02d3440000, 0x22243550e02d3440000, 0x67669682a02d3440000, 0x67acb20a882d3440000, 0x23ac350ae02d3440000, 0x676c9432a02d3440000, 0x5424a83a602d3440000, 0x55ad42c2e02d3440000, 0x532e283d602d3440000, 0x5784b038422d3440000, 0x5744a238422d3440000, 0x3b6cd042c22d3440000, 0x576882380a2d3440000, 0x55ac5252c02d3440000, 0x6784b038882d3440000, 0x276502b4602d3440000, 0x55458a08582d3440000, 0x2770b634602d3440000, 0x2b451942e02d3440000, 0x27441635082d3440000, 0x55054252e02d3440000, 0x23043435602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276], checked_leaf (checkRow_sound (codes := [0x33053288d02d3440000, 0x23b5314ac02d3440000, 0x23b5314ac02d3440000, 0x3515120ac82d3440000, 0x1515120a582d3440000, 0x17acae82a02d3440000, 0x27758d58402d3440000, 0x17b4ad03602d3440000, 0x17b4ad03602d3440000, 0x27acad50602d3440000, 0x1c2cb14a582d3440000, 0x33ad86c6802d3440000, 0x23b4a50ae02d3440000, 0x23b4a50ae02d3440000, 0x23aca550e02d3440000, 0x2c2cb14ac82d3440000, 0x16258ec2022d3440000, 0x1c2cb252c22d3440000, 0x27a58d58402d3440000, 0x262c8d58082d3440000, 0x23448558182d3440000, 0x15b056c2e02d3440000, 0x15b056c2e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290], checked_leaf (checkRow_sound (codes := [0x3b60a418d08d3440000, 0x67690f52848d3440000, 0x2b683908c88d3440000, 0x2766ad09488d3440000, 0x354a1688c88d3440000, 0x2b650503188d3440000, 0x178dae82a08d3440000, 0x57742e52808d3440000, 0x276e2d03608d3440000, 0x2b603508c88d3440000, 0x2b603508c88d3440000, 0x2b688508588d3440000, 0x3b65c416848d3440000, 0x6625a432848d3440000, 0x356e4417448d3440000, 0x6745a0b08c8d3440000, 0x356c2a80cc8d3440000, 0x3b44a0168c8d3440000, 0x556c08105c8d3440000, 0x67a5a6c2808d3440000, 0x67663682a08d3440000, 0x28243550c88d3440000, 0x67663688888d3440000, 0x2c299558c88d3440000, 0x158d5833448d3440000, 0x6746a41a848d3440000, 0x557028314c8d3440000, 0x6746a01a8c8d3440000, 0x357608106c8d3440000, 0x5784a438428d3440000, 0x3b44a418c28d3440000, 0x576c00b10a8d3440000, 0x3b688018ca8d3440000, 0x576080b06a8d3440000, 0x55054298c88d3440000, 0x55ac4652c08d3440000, 0x6784a438888d3440000, 0x34298a88c88d3440000, 0x55458888588d3440000, 0x2b45c502e08d3440000, 0x2b44b508c88d3440000, 0x15444288e98d3440000, 0x15458838298d3440000, 0x35758a0ac18d3440000, 0x277502b4218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515], checked_leaf (checkRow_sound (codes := [0x1357253a52c04d34400e6, 0x133d289282c84d34400c0, 0x13178d95d0604d3440040, 0x1abd053418e04d34400c0, 0x7577485ca404d3440040, 0x1abd659442c84d34400c0, 0x7276e85a060ad3440020, 0x17576085d1084d3440020, 0x119da9b418e04d34400c0, 0xf67a594d8404d3440000, 0xf676686d0604d3440000, 0xf676686d1084d3440000, 0x17578485d8084d3440020, 0x1abd849610c84d34400c0, 0xf4734b888684d3440000, 0xf6746b0c0684d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518], checked_leaf (checkRow_sound (codes := [0x1339351052d02d3440020, 0x15e595131ae02d3440160, 0x1735a2b21ac02d3440020, 0xf65541682e02d3440020, 0x1735a2b2c2c02d3440020, 0x13352aa282e02d3440020, 0xf6785b052a02d3440000, 0x173bacb216802d3440040, 0xf262e951a202d3440000, 0xf2c34b142e82d34400c0, 0xf2ba89502e02d3440000, 0xf2ba8b102e02d3440020, 0x73ba5b216802d3440040, 0x6b335b846a02d3440040, 0x1ab5b58852e02d3440000, 0xd63b542cae02d3440020, 0x1933a8885ae02d3440000, 0xf55a55252c02d3440020, 0xee56e5442e02d3440020, 0x19b5a4c85a602d3440000, 0x19b5b5885a602d3440000, 0x19b5b4a85a602d3440000, 0x173b84b210c22d3440000, 0x1ab9459602c22d3440000, 0xee7458258422d3440000, 0xee7acb448422d3440000, 0xf67a89452a02d3440000, 0xf2ba5b142c02d3440020, 0xf2634b552202d3440000, 0xd6385560ae02d3440020, 0xea3ac0354e02d3440000, 0x19b5b0aaca602d3440000, 0x19b5b0aa5a602d3440000, 0x19a304b855602d3440020, 0x19a330b355602d3440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530], checked_leaf (checkRow_sound (codes := [0x757288e83102d3440020, 0x1717758e98802d3440041, 0x1735aa9ac2c02d3440000, 0x171774ae82a02d3440021, 0x13272d0d50602d3440020, 0x72b651140582d3440020, 0x74705ac52a02d3440020, 0x757748e52802d3440040, 0x172634ad52202d3440000, 0x7276e8d03602d3440020, 0xf2b609508c82d3440020, 0x172b689108582d3440000, 0x17338116c6a02d3440020, 0x1ae705a232a02d3440020, 0x19322c2a8ae02d3440000, 0xd6229528ae02d3440020, 0xf55a842c2e02d3440020, 0x1962252a5b182d3440020, 0xf2371b10ae02d3440020, 0xf22243550e02d3440000, 0xf67669682a02d3440000, 0xf67acb20a882d3440000, 0xf23ac350ae02d3440000, 0x6e76c9432a02d3440020, 0x19d424a83a602d3440000, 0x755ad42c2e02d3440020, 0x19532e283d602d3440000, 0x1ad784b038422d3440000, 0x1ad744a238422d3440000, 0x173b6cd042c22d3440000, 0x1ad76882380a2d3440000, 0xf55ac5252c02d3440020, 0x1ae784b038882d3440020, 0x1aa76502b4602d3440000, 0x1ad5458a08582d3440000, 0x1aa770b634602d3440000, 0xf2b451942e02d3440000, 0x1aa7441635082d3440000, 0x755054252e02d3440020, 0x19a3043435602d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532], checked_leaf (checkRow_sound (codes := [0x1733053288d02d3440020, 0xf23b5314ac02d3440000, 0xf23b5314ac02d3440000, 0x173515120ac82d3440020, 0x131515120a582d3440020, 0x1317acae82a02d3440040, 0x727758d58402d3440040, 0xb17b4ad03602d3440000, 0xb17b4ad03602d3440000, 0x727acad50602d3440040, 0x191c2cb14a582d34400c0, 0x1333ad86c6802d3440020, 0xf23b4a50ae02d3440000, 0xf23b4a50ae02d3440000, 0xf23aca550e02d3440020, 0x15ac2cb14ac82d34400c0, 0x1716258ec2022d3440000, 0x159c2cb252c22d34400c0, 0x1727a58d58402d3440020, 0x17262c8d58082d3440000, 0x1723448558182d3440000, 0xf15b056c2e02d3440000, 0xf15b056c2e02d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 0) [row149, row150, row151, row152, row153, row154, row155, row156, row157, row158, row159] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 259], checked_leaf (checkRow_sound (codes := [0x5d603418d8513440000, 0x5d60758308513440000, 0x43a9a5b160513440000, 0x692ea5d058513440000, 0x3db3b58308513440000, 0x3baba64640513440000, 0x69a5a5d608513440000, 0x1db1b418d8513440000, 0x33a9a65118513440000, 0x692e74d0c8513440000, 0x4b45a5c608513440000, 0x3d83958308513440000, 0x2b66c5a640913440000, 0x2b05a5a608913440000, 0x2a2caca058913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266], checked_leaf (checkRow_sound (codes := [0x1b48ad8310913440000, 0x6b682e0298913440000, 0x234eb10958313440000, 0x6b6b120688313440000, 0x238cad3940313440000, 0x22cc155118313440000, 0x38c51696a0313440000, 0x456e6a8318313440000, 0x3bab959880313440000, 0x696c82b688313440000, 0x4570285708713440000, 0x3568685660313440000, 0x33a9a68898913440000, 0x2b45650318913440000, 0x692e768688313440000, 0x2b753508c8713440000, 0x4b45a63088713440000, 0x696c943298313440000, 0x5545684318313440000, 0x692ea1d288713440000, 0x65452ac708713440000, 0x69459412c2713440000, 0x582e8c1742313440000, 0x682e80d642713440000, 0x5928a0c60a713440000, 0x2763cd1b00313440000, 0x6783ac4888313440000, 0x296021d4c8913440000, 0x2945928458313440000, 0x282d9152c8713440000, 0x442d8ab8c8313440000, 0x342d0ac858313440000, 0x2a2cad0318313440000, 0x1540aac8c8713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268], checked_leaf (checkRow_sound (codes := [0x43ad2d8aa0313440000, 0x432d2e8c98313440000, 0x2b6ea50318713440000, 0x3bad323280713440000, 0x2b70750708313440000, 0x22e5c55118313440000, 0x33ad328898313440000, 0x2b85350858713440000, 0x472ba68c88713440000, 0x2b75ad08c8313440000, 0x2b45a53060713440000, 0x3b45318842713440000, 0x1a2d701702313440000, 0x2b66353300713440000, 0x2b758d3808313440000, 0x2b05a53060713440000, 0x282d8d52c8913440000, 0x1a2cad02e0313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290], checked_leaf (checkRow_sound (codes := [0x6b683018d0713440000, 0x2bb5211704713440000, 0x6b68320688713440000, 0x6572968708713440000, 0x294d110ac8713440000, 0x2b6d0502e0713440000, 0x47433452a0713440000, 0x562b069884713440000, 0x1773b28888713440000, 0x2b70350708713440000, 0x4b68a60298713440000, 0x1b683502e0713440000, 0x4773a41a84713440000, 0x4773a41a84713440000, 0x1743d4408c713440000, 0x55682840cc713440000, 0x4569585644713440000, 0x45686b014c713440000, 0x19a9169684713440000, 0x29a805074c713440000, 0x2bad310708713440000, 0x582d06829c713440000, 0x29a9010acc713440000, 0x6743161284713440000, 0x162bb05284713440000, 0x542d2a00cc713440000, 0x4a2da0168c713440000, 0x442968514c713440000, 0x69858292c2713440000, 0x1a2d301702713440000, 0x592d00c0ca713440000, 0x1b2dd41702713440000, 0x582ca2105a713440000, 0x2763c51b00713440000, 0x6783a0c888713440000, 0x29602254c8713440000, 0x2b05a11708713440000, 0x2705741460713440000, 0x2a2ca50318713440000, 0x282d910ac8713440000, 0x152e568701713440000, 0x162c770421713440000, 0x2bacb508c1713440000, 0x2928b44419713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296], checked_leaf (checkRow_sound (codes := [0x3b683018d0713440000, 0x3415c71ac4713440000, 0x2a351108cd713440000, 0x3455120ac8713440000, 0x2b65050318713440000, 0x462d2c52a0713440000, 0x27852d5304713440000, 0x27352d0328713440000, 0x2b41b108c8713440000, 0x2945310ac8713440000, 0x2944a50a58713440000, 0x2a05a518c4713440000, 0x67753202a8713440000, 0x29a9b10ac8713440000, 0x6775320a88713440000, 0x27b5a50a60713440000, 0x3a25a418c2713440000, 0x3b45a018ca713440000, 0x2825b152c8713440000, 0x2a289518c8713440000, 0x2a2ca502e0713440000, 0x282c950ac8713440000, 0x35a55688c1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515], checked_leaf (checkRow_sound (codes := [0x135d603418d85134400c0, 0xf5d607583085134400c0, 0xf43a9a5b160513440040, 0x13692ea5d058513440000, 0x163db3b583085134400c0, 0x73baba64640513440020, 0x1369a5a5d608513440000, 0x161db1b418d85134400c0, 0xf33a9a65118513440020, 0x13692e74d0c8513440000, 0xf4b45a5c608513440020, 0x1abd839583085134400c0, 0x135966c58668513440000, 0x134b85a5c608513440020, 0x74a2eacc058513440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 0) [row142, row143, row144, row145, row146, row147] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 259], checked_leaf (checkRow_sound (codes := [0x34ceb30ae0293440000, 0x550eae4ac0293440001, 0x650d930ad8293440000, 0x6508b1c158293440000, 0x5560730ae0293440000, 0x651d064148693440000, 0x4521ced8c0293440000, 0x64e0c0ca60693440000, 0x5421b04ad8293440000, 0x5534acd2c0893440000, 0x6434761108693440000, 0x55a4ac52c8893440000, 0x451cd4ca40693440000, 0x6501cc58e0293440000, 0x452674e340693440000, 0x6426328718293440000, 0x5423b05848693440000, 0x5520ac52c8893440000, 0x542531d818293440000, 0x5528665808693440000, 0x35189a90c8893440000, 0x356086ea58893440000, 0x654590c2d8a93440000, 0x5558904348693440000, 0x6558d4c360693440000, 0x6558b48908693440000, 0x456c634348693440000, 0x156c018ccca93440000, 0x542ca40b0c693440000, 0x352c008c6b893440000, 0x652c14160b893440000, 0x342cb08843a93440000, 0x1568918708a93440000, 0x142c8e8ac1893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 265], checked_leaf (checkRow_sound (codes := [0x154bb35620293440000, 0x34e6b0cac0293440001, 0x4421b35618293440000, 0x552e2e4ac0293440000, 0x4423b35608293440000, 0x6423a64a08693440000, 0x553570cac0293440000, 0x551d064a18293440000, 0x453574d8c0293440000, 0x6501cc5860693440000, 0x55a56658c0293440000, 0x5425ac8918293440000, 0x5423b058c8293440000, 0x55a5b832e0293440000, 0x1520343b18293440000, 0x5564058b08693440000, 0x3425931148693440000, 0x459d808a58893440000, 0x654590c758293440000, 0x5558904ac8293440000, 0x657090cd58293440000, 0x5558b21118293440000, 0x542c03570b293440000, 0x156c018d4c693440000, 0x356c0c8760293440000, 0x542ca08b1c293440000, 0x542e818acc293440000, 0x642c82160d693440000, 0x342b988ac4293440000, 0x142c8e8b01693440000, 0x142c858ac4293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266], checked_leaf (checkRow_sound (codes := [0x550dd25640693440001, 0x64252e5218893440000, 0x55a5861ac0693440000, 0x6423b25608293440000, 0x45a4ae3a40293440000, 0x55ac620ac8893440000, 0x32e1d75700293440000, 0x64e0c0d2e0893440000, 0x542cac8858893440000, 0x5534ae9700293440000, 0x64347608c8293440000, 0x542ca588c8893440000, 0x55acba0708693440000, 0x6506af1760293440000, 0x65816c5a60893440000, 0x65a4b43318293440000, 0x55609432e0293440000, 0x65a0761ae0293440000, 0x53a035eae0293440000, 0x5426ae9118293440000, 0x552872c0c8293440000, 0x3560975318293440000, 0x451896c218293440000, 0x6570921748693440000, 0x3560b8c948693440001, 0x6570d21868693440000, 0x352c00632b293440000, 0x652c14310b293440000, 0x642ca2b063293440000, 0x336c22012b293440000, 0x45288c5843293440000, 0x642c8230cd293440000, 0x65a880d14c693440000, 0x1528943b08693440000, 0x142c9680cc693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268], checked_leaf (checkRow_sound (codes := [0x4566765640293440000, 0x34e6d60660293440000, 0x65a0965658293440000, 0x142cd582e0293440000, 0x1574721740293440000, 0x6434b088c8693440000, 0x542cae08c8293440000, 0x159cb44858293440000, 0x4534ae5640293440000, 0x4541635660893440000, 0x15668e1740293440000, 0x6426943858293440000, 0x14259432e0293440000, 0x5425625660293440000, 0x5425ac48c8293440000, 0x15a0b44858293440000, 0x54258ec058293440000, 0x552832c0c8693440000, 0x15589752e0293440000, 0x151896c218293440000, 0x6545861758893440000, 0x4560a21ac8693440000, 0x65602ec948693440000, 0x45608c8868693440000, 0x55ac8c4668293440000, 0x352c1458c8293440000, 0x152c145318293440000, 0x35acb04a43293440000, 0x342cba006b293440000, 0x556c10314b293440000, 0x156c1a006b293440000, 0x15288c18c5293440000, 0x432887012b293440000, 0x15a8944358293440000, 0x43a894811d293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289], checked_leaf (checkRow_sound (codes := [0x55a9735220693440000, 0x54317a9820693440000, 0x3425335220693440000, 0x642585ca08693440000, 0x45a4a5ca40693440000, 0x556111c148693440000, 0x556611c148693440000, 0x5526a5d300693440000, 0x55a9c1d860693440000, 0x35a474d300693440000, 0x65a4b41708693440000, 0x5564141660693440000, 0x552c00d318693440000, 0x55acba0708693440000, 0x552cccd300693440000, 0x55a4a5d300693440000, 0x5525c1d308693440000, 0x55a5b83260693440000, 0x1520345318693440000, 0x5560360708693440000, 0x4425cce360693440000, 0x14243a9118693440000, 0x142595eb08693440000, 0x442435d808693440000, 0x14252eea60693440000, 0x35257a9108693440000, 0x352674d300693440000, 0x156635d220693440000, 0x556085d108693440000, 0x3520acd060693440000, 0x1528958b08693440000, 0x35688e0948693440000, 0x1568900959693440000, 0x15289a8621693440000, 0x15a882085d693440000, 0x142c96860c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290], checked_leaf (checkRow_sound (codes := [0x458e965640693440001, 0x6435329620693440000, 0x6425325608693440000, 0x6574960ac8693440000, 0x65a19650c8693440000, 0x65a59650c8693440000, 0x6566360660693440000, 0x542d3a5660693440000, 0x642c708948693440000, 0x542d8608c8693440000, 0x642cb21748693440000, 0x542d8f4948693440000, 0x6531b44660693440000, 0x6429705a60693440000, 0x5425225660693440000, 0x5425a448c8693440000, 0x6426325668693440000, 0x64252e5948693440000, 0x55a0225660693440000, 0x55a5325640693440000, 0x6425328858693440000, 0x542d3208c8693440000, 0x55a8b208c8693440000, 0x55a83a5660693440000, 0x652860c948693440000, 0x65688658c8693440000, 0x4568821748693440000, 0x55a88c4948693440000, 0x5505b20a58693440000, 0x4505b20ac8693440000, 0x1574b20741693440000, 0x1544ae0829693440000, 0x4574b20ac1693440000, 0x456c105819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296], checked_leaf (checkRow_sound (codes := [0x3535861ac0693440001, 0x3531b252c0693440000, 0x6528320ac8693440000, 0x35a4a652c0693440000, 0x3508b250c8693440000, 0x5528325058693440000, 0x35a5861740693440000, 0x654606c2e0693440000, 0x3434b482e0693440000, 0x15a1b21ac0693440000, 0x657410d8c8693440000, 0x342c3608c8693440000, 0x5560121ac8693440000, 0x5568821858693440000, 0x55a58652c0693440000, 0x65b51612e0693440000, 0x5424a43a60693440000, 0x442ca252c8693440000, 0x4424343948693440000, 0x642ea652e0693440000, 0x6429963948693440000, 0x550532c0c8693440000, 0x55a586c2c0693440000, 0x3529104ac8693440000, 0x4504a6c218693440000, 0x5544821ac8693440000, 0x6546a61ae0693440000, 0x642c8688c8693440000, 0x34299608c8693440000, 0x5545908858693440000, 0x35351252c8693440000, 0x554590b948693440000, 0x35050652e0693440000, 0x5505063948693440000, 0x1505b20ac8693440000, 0x3505960ac8693440000, 0x1505a20ae1693440000, 0x1545903829693440000, 0x3505160ae1693440000, 0x5570903829693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304], checked_leaf (checkRow_sound (codes := [0x65418e0358893440000, 0x154e7252c0893440000, 0x6558320748893440000, 0x158b9652c0893440000, 0x34c8b250c8893440000, 0x14c8b25058893440000, 0x55ac069718893440000, 0x6568761318893440000, 0x35a3a59b00893440000, 0x656c14b708893440000, 0x5568223708893440000, 0x3560159b08893440000, 0x3568629660893440000, 0x556c069d18893440000, 0x656ca0b318893440000, 0x554560c318893440000, 0x55ac0dd308893440000, 0x654535c708893440000, 0x3505a19b08893440000, 0x3545741660893440000, 0x35a336b300893440000, 0x45602c3948893440000, 0x55052eb108893440000, 0x350566b060893440000, 0x45ac661740893440000, 0x6543a0c8c8893440000, 0x654535c8c8893440000, 0x4545621748893440000, 0x4545941858893440000, 0x45708e52c8893440000, 0x442d94b8c8893440000, 0x341d161ac8893440000, 0x342d161858893440000, 0x542c668318893440000, 0x142c2e82e0893440000, 0x442d063358893440000, 0x442d82b8c8893440000, 0x1540363358893440000, 0x1540b638c8893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321], checked_leaf (checkRow_sound (codes := [0x154bba9620893440000, 0x550eae5640893440001, 0x4421ba9618893440000, 0x642531d218893440000, 0x55a58c9ac0893440000, 0x4423ba9608893440000, 0x6423a65608893440000, 0x45a4a5ba40893440000, 0x35191650c8893440000, 0x35a512d0c8893440000, 0x65458c9744893440000, 0x55606650c8893440000, 0x4558988ac8893440000, 0x1570a1b14c893440000, 0x355832eac8893440000, 0x4558b0d218893440000, 0x6545909758893440000, 0x5558901ac8893440000, 0x6570909d58893440000, 0x6558b488c8893440000, 0x657031cac8893440000, 0x5558b21058893440000, 0x4528781ac8893440000, 0x1528c2614b893440000, 0x456885e748893440000, 0x5528a650c8893440000, 0x4528b0d058893440000, 0x6568cc9760893440000, 0x65287418c8893440000, 0x6528a6b8c8893440000, 0x5568901ac8893440000, 0x4528b28258893440000, 0x452e11d2c8893440000, 0x556c0c180b893440000, 0x352b18d2e0893440000, 0x55ac14880b893440000, 0x156c01b14c893440000, 0x322b126ac1893440000, 0x156c023159893440000, 0x142c1ac6c1893440000, 0x1568063358893440000, 0x152816b8c8893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521], checked_leaf (checkRow_sound (codes := [0x13154bb356202934400c0, 0x1734e6b0cac0293440041, 0x74421b356182934400c0, 0x7552e2e4ac0293440020, 0x134423b356082934400c0, 0xf6423a64a08693440020, 0x13553570cac0293440020, 0x7551d064a18293440020, 0x13453574d8c0293440020, 0xee501cc5860693440020, 0x755a56658c0293440020, 0x1ad425ac8918293440000, 0xf5423b058c8293440020, 0x1ad5a5b832e0293440000, 0x131520343b18293440020, 0x175564058b08693440020, 0xe34259311486934400c0, 0x17459d808a58893440000, 0x7654590c758293440060, 0xf5558904ac8293440020, 0x5e57090cd58293440020, 0x1ad558b21118293440000, 0x17542c03570b2934400c0, 0x1a156c018d4c693440000, 0x17356c0c8760293440000, 0x7542ca08b1c293440020, 0x17542e818acc293440020, 0x16642c82160d693440020, 0x17342b988ac4293440000, 0xf142c8e8b01693440020, 0x17142c858ac4293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524], checked_leaf (checkRow_sound (codes := [0x134566765640293440040, 0x1ab4e6d60660293440040, 0x1365a0965658293440040, 0x1a942cd582e0293440000, 0x171574721740293440020, 0x1ae434b088c8693440020, 0x1ad42cae08c8293440000, 0x1a959cb44858293440000, 0x174534ae5640293440020, 0xec541635660893440020, 0x1315668e1740293440020, 0x12e426943858293440020, 0x1a94259432e0293440000, 0xf5425625660293440020, 0x1ad425ac48c8293440000, 0x1a95a0b44858293440000, 0x1754258ec058293440040, 0x17552832c0c8693440020, 0x1995589752e02934400c0, 0x13151896c218293440000, 0x76545861758893440060, 0x134560a21ac8693440020, 0x19e5602ec948693440020, 0x19c5608c8868693440000, 0x1355ac8c4668293440040, 0x13352c1458c8293440000, 0x13152c145318293440000, 0xf35acb04a43293440020, 0xe342cba006b293440020, 0x1a556c10314b293440000, 0xe156c1a006b293440000, 0x1315288c18c5293440000, 0x15432887012b293440000, 0x1315a8944358293440000, 0x1943a894811d293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545], checked_leaf (checkRow_sound (codes := [0x1355a97352206934400c0, 0x754317a98206934400c0, 0xf34253352206934400c0, 0x13642585ca08693440020, 0x1745a4a5ca40693440020, 0x13556111c148693440020, 0xf556611c148693440020, 0xf5526a5d300693440040, 0x755a9c1d860693440040, 0x1735a474d300693440020, 0x1ae5a4b41708693440020, 0x1ad564141660693440000, 0x17552c00d318693440020, 0x1ad5acba0708693440000, 0xf552cccd300693440020, 0x755a4a5d300693440020, 0xf5525c1d308693440020, 0x1ad5a5b83260693440000, 0x131520345318693440020, 0x1ad560360708693440000, 0xf4425cce3606934400c0, 0x1a94243a91186934400c0, 0xf142595eb086934400e0, 0x17442435d808693440000, 0x1994252eea606934400c0, 0x12b5257a91086934400c0, 0x13352674d300693440020, 0x17156635d220693440000, 0x17556085d108693440020, 0x173520acd060693440000, 0xf1528958b08693440020, 0x1735688e0948693440000, 0x171568900959693440020, 0x1a95289a8621693440000, 0x1715a882085d693440020, 0x1a942c96860c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552], checked_leaf (checkRow_sound (codes := [0x173535861ac0693440041, 0x73531b252c0693440020, 0xf6528320ac8693440020, 0x1735a4a652c0693440020, 0x173508b250c8693440020, 0x75528325058693440020, 0x735a5861740693440040, 0xee54606c2e0693440020, 0x1ab434b482e0693440000, 0xf15a1b21ac0693440020, 0xee57410d8c8693440020, 0x1ab42c3608c8693440000, 0xf5560121ac8693440020, 0x1ad568821858693440000, 0xf55a58652c0693440020, 0xee5b51612e0693440020, 0x19d424a43a60693440000, 0xf442ca252c8693440020, 0x19c424343948693440000, 0x7642ea652e0693440020, 0x15e429963948693440020, 0xf550532c0c8693440020, 0xf55a586c2c0693440020, 0x173529104ac8693440000, 0x174504a6c218693440000, 0xf5544821ac8693440020, 0x76546a61ae0693440020, 0xee42c8688c8693440020, 0x1ab4299608c8693440000, 0x1ad545908858693440000, 0x1735351252c8693440000, 0x19d54590b948693440000, 0x1735050652e0693440000, 0x19d505063948693440000, 0xf1505b20ac8693440020, 0x133505960ac8693440000, 0xf1505a20ae1693440020, 0x199545903829693440000, 0x73505160ae1693440020, 0x19d570903829693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560], checked_leaf (checkRow_sound (codes := [0x1365418e0358893440020, 0x17154e7252c0893440000, 0xf6558320748893440020, 0x13158b9652c0893440020, 0x1734c8b250c8893440020, 0x1314c8b25058893440020, 0x755ac069718893440040, 0x1ae568761318893440020, 0x735a3a59b00893440020, 0x1ae56c14b708893440020, 0x1ad568223708893440000, 0xf3560159b08893440020, 0x1ab568629660893440000, 0x19d56c069d18893440000, 0x6e56ca0b318893440020, 0x1ad54560c318893440000, 0xf55ac0dd308893440020, 0xee54535c708893440020, 0xf3505a19b08893440020, 0x1ab545741660893440000, 0x735a336b300893440020, 0x1745602c3948893440000, 0x1355052eb108893440020, 0x17350566b060893440000, 0x745ac661740893440020, 0x1ae543a0c8c8893440020, 0x1ae54535c8c8893440020, 0x134545621748893440020, 0x1ac545941858893440000, 0x1745708e52c8893440000, 0x1ac42d94b8c8893440000, 0x13341d161ac8893440000, 0x1ab42d161858893440000, 0x7542c668318893440020, 0x17142c2e82e0893440000, 0x7442d063358893440020, 0x1ac42d82b8c8893440000, 0x131540363358893440000, 0x1a9540b638c8893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 0) [row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, row137, row138, row139, row140] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 259], checked_leaf (checkRow_sound (codes := [0x2c0e698b20313440000, 0x2aee86a300713440000, 0x2c318a50d8313440000, 0x2b3574a2c0913440000, 0x2a1db0a808713440000, 0x2b05a5a608913440000, 0x2c25a5aa58913440000, 0x2b43a62808713440000, 0x2cc5aa9108713440000, 0x2cc6a62868713440000, 0x2d03aa8308713440000, 0x2d83a62868713440000, 0x2905a62a08713440000, 0x2358b02129713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 262], checked_leaf (checkRow_sound (codes := [0x44e65652c0313440000, 0x640e4c5660913440000, 0x3533559b00313440000, 0x6431528858713440000, 0x542d688858913440000, 0x542d2988c8913440000, 0x5541aa0708713440000, 0x3ac6a610c2913440000, 0x38c4b282c2313440000, 0x4b05c58302713440000, 0x19053432c2913440000, 0x392862960a913440000, 0x694090d60a713440000, 0x2c25a55318713440000, 0x26c5a55108713440000, 0x2d84a53328713440000, 0x2d81b53b08713440000, 0x2c2ba552c4913440000, 0x2344af0518313440000, 0x2386b5c4c5313440000, 0x2d06a53328713440000, 0x2d05355708713440000, 0x2b44a53108713440000, 0x2343b064e0313440000, 0x2384d634c5313440000, 0x2b40746463313440000, 0x2a2897045c313440000, 0x2380b6055c313440000, 0x23409634e8313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266], checked_leaf (checkRow_sound (codes := [0x29abb152c0313440000, 0x2babb118c0313440000, 0x2a2d711118313440000, 0x2a1db140c8313440000, 0x2badcd0660313440000, 0x2301755118313440000, 0x64354f1760313440000, 0x620d4c4760313440000, 0x65a5543318313440000, 0x5544a832e0313440000, 0x6583561ae0313440000, 0x5381a9eae0313440000, 0x3b4571c042313440000, 0x57456c4062313440000, 0x57856c4842313440000, 0x56286e5062313440000, 0x392862c60a313440000, 0x53702c411a313440000, 0x2c25ad5318313440000, 0x2b43b140c8313440000, 0x2d84b95318313440000, 0x2ac4b54218313440000, 0x28c6b952e0313440000, 0x2201af441c313440000, 0x22c1b7041c313440000, 0x2806ad1625313440000, 0x2705b83508313440000, 0x2944b63443313440000, 0x2944b60458313440000, 0x2958d51ae0313440000, 0x2970b634c8313440000, 0x2370374518313440000, 0x2b40ad421c313440000, 0x234035c518313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268], checked_leaf (checkRow_sound (codes := [0x2b76ad0660313440000, 0x23742d4740313440000, 0x1a2cad10e0313440000, 0x2a2cad3060313440000, 0x2a2d8d3108313440000, 0x2385855118313440000, 0x1b447610c2313440000, 0x3344360ac2313440000, 0x1ba80e10e2313440000, 0x2c252d5318b13440000, 0x2b453140c8713440000, 0x2d41b13948713440000, 0x2b45a53220713440000, 0x2d853952e0713440000, 0x2d05ad5708313440000, 0x2344a54158313440000, 0x2b28a1030b713440000, 0x2228b13b01713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274], checked_leaf (checkRow_sound (codes := [0x2ba5ad1700313440000, 0x27a5ad5300313440000, 0x2b44ad02e0313440000, 0x22199550e0313440000, 0x2b05ad3108313440000, 0x2badd10858313440000, 0x42e9b83aa0313440000, 0x642e534358313440000, 0x6229503958313440000, 0x542d684858313440000, 0x643455d318313440000, 0x53852a6b18313440000, 0x5984b03642313440000, 0x3944758a42313440000, 0x5944b0305a313440000, 0x53a83030e2313440000, 0x582891d05a313440000, 0x694092b60a313440000, 0x2c2bb152c4313440000, 0x2606b1181d313440000, 0x26c4b83508313440000, 0x274575c444313440000, 0x28c4b60458313440000, 0x2d83b952e0313440000, 0x2905b150c8313440000, 0x2b44b54058313440000, 0x2201b33423313440000, 0x2706b95318313440000, 0x220536051d313440000, 0x23a83734e0313440000, 0x2728d55318313440000, 0x275894340c313440000, 0x2b40b1321c313440000, 0x22283634c4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276], checked_leaf (checkRow_sound (codes := [0x2373853940313440000, 0x2b76950858313440000, 0x1b43950318313440000, 0x22356550e0313440000, 0x2303a55118313440000, 0x2b457140c8313440000, 0x334335d102313440000, 0x1b43958302313440000, 0x1b7011831a313440000, 0x2c2d2d5318913440000, 0x2d85395318913440000, 0x2cc5b158c8313440000, 0x22c5a55818313440000, 0x2d41ad4748913440000, 0x2b452d3108913440000, 0x2b45a54058913440000, 0x2970a1114b913440000, 0x2340ad4ac8913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290], checked_leaf (checkRow_sound (codes := [0x2b66a53300713440000, 0x2ba5a51700713440000, 0x2b2ea50708713440000, 0x2badc50660713440000, 0x2301a55118713440000, 0x2b41b140c8713440000, 0x658d544660713440000, 0x640d543858913440000, 0x5429425660713440000, 0x542d2848c8713440000, 0x5505429708713440000, 0x5581684b08713440000, 0x6a06a0c662713440000, 0x578560c842713440000, 0x474076034a713440000, 0x6b40a0c8ca713440000, 0x4a289610ca713440000, 0x634030d81a713440000, 0x2743a11b08713440000, 0x2206b1660d713440000, 0x2344b81518713440000, 0x274574c444713440000, 0x2785760548713440000, 0x2945a517a0713440000, 0x2703a0e508713440000, 0x278574e460713440000, 0x2b44a11708713440000, 0x2705741460713440000, 0x2328a10b19713440000, 0x2228d54ac1713440000, 0x2230b9560c713440000, 0x1628774501713440000, 0x2300b55708713440000, 0x23a8b4141c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296], checked_leaf (checkRow_sound (codes := [0x2baea502e0713440000, 0x2a25a510e0713440000, 0x2a2d8540c8713440000, 0x220dc550e0713440000, 0x67ac368888713440000, 0x2c0db14ac8713440000, 0x1a29b210c2713440000, 0x1b411610e2713440000, 0x3b461210ca713440000, 0x2a2d3140c8713440000, 0x182d1950cc713440000, 0x2c0db158c8713440000, 0x2a25a54218713440000, 0x2746a56a60713440000, 0x2b44a110cc713440000, 0x154216c0cc713440000, 0x2205b158c1713440000, 0x2385a150cc713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304], checked_leaf (checkRow_sound (codes := [0x2b76350318913440000, 0x220ba50b18913440000, 0x69aba68688913440000, 0x29a97550c8913440000, 0x2a2d2d3108913440000, 0x2229c55118913440000, 0x1a0dad8302913440000, 0x4b460d830a913440000, 0x1b4115831a913440000, 0x162d19510b913440000, 0x2829b16ac8913440000, 0x282d3150c8913440000, 0x282ea55058913440000, 0x2b43a1030b913440000, 0x2746a55c58913440000, 0x2385615119913440000, 0x2385a15119913440000, 0x2205ad5708913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322], checked_leaf (checkRow_sound (codes := [0x44e6a652c0513440000, 0x640e62c660513440000, 0x4533a71ac0513440000, 0x6431943858513440000, 0x542d644858513440000, 0x541d82c2c8513440000, 0x542d2c48c8513440000, 0x5505629708513440000, 0x5541b03708513440000, 0x55602c5318513440000, 0x45682c4748513440000, 0x14e81068cd513440000, 0x34e91058c8513440000, 0x14e9145858513440000, 0x55433052c4513440000, 0x442ba452c4513440000, 0x456804635c513440000, 0x64e8a440cc513440000, 0x64286cc06c513440000, 0x45a86e814c513440000, 0x15280c670d513440000, 0x3568304ac8513440000, 0x45682c3948513440000, 0x1568304358513440000, 0x3568046363513440000, 0x6528a0b10b513440000, 0x642c10b06b513440000, 0x342ca45303513440000, 0x35ac10514b513440000, 0x4545644a43513440000, 0x642d14b0cc513440000, 0x142d305303513440000, 0x654506c10b513440000, 0x15458c3948513440000, 0x1585305318513440000, 0x142d704741513440000, 0x15ad02c119513440000, 0x341d944ac1513440000, 0x157502b0cc513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324], checked_leaf (checkRow_sound (codes := [0x2806651ae8523440000, 0x2b85a542d8523440000, 0x2b85ad42c8523440000, 0x142955c358523440000, 0x4b452c4298523440000, 0x69852c5688523440000, 0x27b5642328523440000, 0x26c8ac2948523440000, 0x27a8ac2948523440000, 0x19758c3a88523440000, 0x2941ac2748523440000, 0x3945846298523440000, 0x2b45b828c8523440000, 0x1941ac1ac2523440000, 0x3a2da44642523440000, 0x2b45642318523440000, 0x2b45ac28c8523440000, 0x2835ac2ac1523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515], checked_leaf (checkRow_sound (codes := [0xeac0e698b203134400c0, 0x132b71d5a0e0313440000, 0x1a2c0daac0d83134400c0, 0x132b8d95a8c0313440020, 0xf2a2995a620313440020, 0x132b4172a818313440020, 0x72c29ae28e8313440100, 0xf2941ae2628313440020, 0x162d41a9d1183134400c0, 0xf2d81ae27283134400c0, 0x15ad41aa0ae03134400c0, 0x132d81b1a8e83134400c0, 0x132941b1a628313440020, 0x72c28ac295c3134400c0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518], checked_leaf (checkRow_sound (codes := [0x1345ab56c2c0313440020, 0x12c58d570660713440020, 0x135573521ac0313440020, 0x12e431528858713440020, 0x1ac585685858313440000, 0x12b42d6b0660313440020, 0xec544ab0858313440020, 0x133b85759102313440000, 0x1ad7456e0302313440000, 0x173b85718302313440000, 0x1ac7056c5302313440000, 0xee758d05062313440000, 0x12e928ce805a313440000, 0x172c26ad17283134400c0, 0xf2346ad3128313440020, 0xf2d84ad33283134400c0, 0xe2d86b553183134400c0, 0x172c33b118c53134400c0, 0x1aa344af0518313440020, 0x1a2386b5c4c5313440000, 0x132d83b142e83134400c0, 0x11ad85d552e03134400c0, 0xf2346b140e8313440020, 0x1aa343b064e0313440020, 0x1a2384d634c5313440000, 0x132b40746463313440000, 0xf2a2897045c313440000, 0xf2380b6055c313440020, 0x1a23409634e8313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530], checked_leaf (checkRow_sound (codes := [0x72ba5ad1700313440020, 0xf27a5ad5300313440020, 0x172b44ad02e0313440000, 0xf22199550e0313440020, 0xf2b05ad3108313440020, 0x172badd10858313440000, 0x11c2e9b83aa0313440020, 0x7662eb2c298313440020, 0x12e229b03898313440020, 0x1ad42d684858313440000, 0x76a2db1c298313440020, 0xd53852a6b18313440020, 0x1ad984b03642313440000, 0x133944758a42313440000, 0x1ad944b0305a313440000, 0x1ad3a83030e2313440000, 0x17582891d05a313440020, 0x1ae94092b60a313440020, 0x72c2bb152c43134400e0, 0x72606b1181d313440020, 0x1aa6c4b83508313440020, 0x1aa74575c444313440000, 0x1aa8c4b60458313440000, 0x62b45ad33a03134400c0, 0xf2905b150c8313440020, 0x132b44b54058313440000, 0x1aa201b33423313440020, 0x135785d2c298313440020, 0x13220536051d313440020, 0x12a3a83734e0313440000, 0x132728d55318313440000, 0x1aa75894340c313440000, 0x72b40b1321c313440020, 0x1aa2283634c4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532], checked_leaf (checkRow_sound (codes := [0xf2373853940313440020, 0xf2b76950858313440000, 0xb1b43950318313440000, 0x1722356550e0313440000, 0x132303a55118313440020, 0x172b457140c8313440000, 0x13334335d102313440000, 0xf1b43958302313440000, 0x171b7011831a313440000, 0x1322352d6b183134400c0, 0x15ad45d14a583134400c0, 0x19acc5b158c83134400c0, 0x1322c5a55818313440000, 0x111d46ad33603134400c0, 0x13354296c058313440020, 0xb1b45b14058313440000, 0xb17a8b15318313440000, 0xb1b40b13318313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546], checked_leaf (checkRow_sound (codes := [0xf2b66a53300713440020, 0x72ba5a51700713440020, 0xf2b2ea50708713440020, 0x172badc50660713440000, 0x132301a55118713440020, 0x172b41b140c8713440000, 0xee58d544660713440020, 0x1a662bb012a8713440020, 0xf1a29a216a0713440020, 0x1ad42d2848c8713440000, 0xf4b44a21688713440020, 0x19d581684b08713440000, 0x176a06a0c662713440000, 0x1ad78560c842713440000, 0x13474076034a713440020, 0x176b40a0c8ca713440000, 0x174a289610ca713440020, 0x12e34030d81a713440020, 0x132743a11b08713440020, 0x1a2206b1660d713440000, 0x1aa344b81518713440020, 0x1aa74574c444713440000, 0x1a2785760548713440000, 0x132733a55300713440020, 0x12a72bd48508713440020, 0x1aa371b484e0713440000, 0x172b44a11708713440020, 0x1aa705741460713440000, 0x132328a10b19713440020, 0x132228d54ac1713440000, 0x1743a8c2868c713440000, 0xa9628774501713440000, 0x132300b55708713440000, 0x1aa3a8b4141c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 0) [row110, row111, row112, row113, row114, row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 1) [row109, row126, row141, row148, row160, row174, row178, row184] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518, 261], checked_leaf (checkRow_sound (codes := [0x3c16b1ba50863440001, 0x5d817503286a3440000, 0x44ac6b4340663440006, 0x2b6559a300663440001, 0x2c35b1c350663440001, 0x1c2e8ed4c88a3440001, 0x4c318eab086a3440001, 0x17aa2b4340723440006, 0x1d817502e88a3440000, 0x2b567622c0863440000, 0x1c15c6c350723440000, 0x3c33a6d4c88a3440000, 0x2b5ab322c0863440001, 0x2aacd5a300663440000, 0x63817502e8523440000, 0x6215c61b508e3440000, 0x6633a6a748523440000, 0x2c35b1ba42863440001, 0x1c2a3aba428e3440000, 0x622a39d342723440000, 0x4c16b1c350663440001, 0x3c318ed4c88a3440001, 0x1c2e8eab086a3440001, 0x2c3236ab08723440000, 0x64323559488e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 0) [row107] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 259], checked_leaf (checkRow_sound (codes := [0x525d931ac04a3440006, 0x2c31910ae82a3440000, 0x3af5a646404a3440000, 0x2c0d9156182a3440000, 0x3c35a658584a3440000, 0x1c317296204a3440000, 0x1c1dd64ac84a3440000, 0x2c2e70c458aa3440000, 0x4c2b929cc84a3440006, 0x5c358cd8584a3440000, 0x3c1da64ac84a3440000, 0x3c1cb296084a3440000, 0x3c34b8ca584a3440000, 0x2c01b344eb2a3440000, 0x660586eb0b4a3440000, 0x4205af4d594a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 262], checked_leaf (checkRow_sound (codes := [0x3af5a632808a3440000, 0x3c25ba52982a3440000, 0x1a353216106a3440000, 0x1c1dd656888a3440000, 0x2a2e2e26088a3440000, 0x2c2e7223582a3440000, 0x526635d8806a3440001, 0x56f58e98802a3440000, 0x64318858686a3440000, 0x64258b33582a3440001, 0x622e30db106a3440000, 0x622998d6a06a3440001, 0x642e3157086a3440000, 0x2c36ad1ac42a3440000, 0x2a34a516046a3440000, 0x623428d7446a3440000, 0x6404cab35c2a3440000, 0x6406aa9acc6a3440000, 0x64068ab66c2a3440000, 0x4c358e1ad02a3440001, 0x2c0dce2ac88a3440000, 0x642a8e32282a3440000, 0x2c2d7a2ac88a3440000, 0x4c25ae52982a3440000, 0x4c35a656886a3440000, 0x3c34ba52982a3440000, 0x2631b62a086a3440000, 0x4231aa19a86a3440001, 0x3431b568c88a3440000, 0x4404b9386b2a3440000, 0x3401b95b0b8a3440000, 0x6a06b618ca6a3440000, 0x3a06b6685a2a3440000, 0x1403b569598a3440000, 0x2603d738a98a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 266], checked_leaf (checkRow_sound (codes := [0x326635d8806a3440001, 0x26f58519406a3440000, 0x64218856686a3440000, 0x56259b52982a3440000, 0x640d8a88586a3440000, 0x52353088d06a3440000, 0x621d9758886a3440000, 0x62319486a06a3440000, 0x542e3107086a3440000, 0x221e3315286a3440000, 0x2c36ad17442a3440000, 0x2a34ad16042a3440000, 0x5434a882c46a3440000, 0x2a04b5161c2a3440000, 0x5404a88a5c6a3440000, 0x2603b5520c6a3440000, 0x3403aa8acc2a3440000, 0x2a058e845c2a3440000, 0x4c2d8e56502a3440001, 0x2c0dd22ac86a3440000, 0x642a8e32282a3440000, 0x2c35d223582a3440000, 0x5c3586c2986a3440000, 0x3c1db256882a3440000, 0x3c35b252982a3440000, 0x2c2cd623582a3440000, 0x682596b2982a3440000, 0x662bae52a02a3440000, 0x6229ae08982a3440000, 0x6229d549582a3440000, 0x2a05b2260b2a3440000, 0x2201baa6232a3440000, 0x2606b2222b2a3440000, 0x54058ac20b6a3440000, 0x1401b90a636a3440000, 0x3a03b616222a3440000, 0x3a03b608ca2a3440000, 0x320536095a2a3440000, 0x2a05ae221c2a3440000, 0x44069508e96a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 268], checked_leaf (checkRow_sound (codes := [0x32f5323a802a3440000, 0x1c2dd21a982a3440000, 0x1a358e16102a3440000, 0x1c2eb23a886a3440000, 0x2a2e7226082a3440000, 0x1c35b223582a3440000, 0x14157b1ac42a3440000, 0x1a2cad16042a3440000, 0x220435561c2a3440000, 0x260575520c6a3440000, 0x1c2c7a1ad02a3440000, 0x2c2e722ac82a3440000, 0x2c2bd22ac8aa3440000, 0x2c2b9a2ac8aa3440000, 0x1c2d721a982a3440000, 0x3c2d323a886a3440000, 0x2629b22a086a3440000, 0x2c1cba2ac8aa3440000, 0x220436a6232a3440000, 0x280496a60b2a3440000, 0x1605d2222b2a3440000, 0x4603ae520aaa3440000, 0x2203ba2a19aa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290], checked_leaf (checkRow_sound (codes := [0x34f53233404a3440000, 0x3425c753184a3440000, 0x141db257884a3440000, 0x2a2e3226086a3440000, 0x2c2e8623586a3440000, 0x1c35322358aa3440000, 0x45a1adc3804a3440001, 0x642181d6684a3440000, 0x640d9588584a3440000, 0x22359947486a3440000, 0x62298587604a3440000, 0x542e3187084a3440000, 0x642e85c3584a3440000, 0x623530db184a3440000, 0x6435671ac44a3440000, 0x5434a582c44a3440000, 0x5404a58a5c4a3440000, 0x260575520c6a3440000, 0x3403b48acc4a3440000, 0x340396960c4a3440000, 0x3406948a5c4a3440000, 0x640d726ac84a3440000, 0x342cc652184a3440000, 0x342dd26ac84a3440000, 0x342d9a6ac84a3440000, 0x4433ba1ac84a3440000, 0x621eb26ac84a3440000, 0x6419b188684a3440000, 0x3431b608c84a3440000, 0x641dd639484a3440000, 0x54058ec20b4a3440000, 0x1401b98a634a3440000, 0x3405b21a0b4a3440000, 0x3401b28b0b4a3440000, 0x3205ba6a194a3440000, 0x4203b66a194a3440000, 0x1405b23a194a3440000, 0x1403b609594a3440000, 0x4405963a194a3440000, 0x44069588e94a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292], checked_leaf (checkRow_sound (codes := [0x3bad3232806a3440000, 0x3a2e8616106a3440000, 0x1c35d22ac86a3440000, 0x2a29b226086a3440000, 0x2c2d32a8c86a3440000, 0x2c35b22ac86a3440000, 0x2a26a516046a3440000, 0x2605ad520c6a3440000, 0x340456960c6a3440000, 0x2c35322ac86a3440000, 0x1c2eb2a8c86a3440000, 0x260db22a086a3440000, 0x2c25ba2ac86a3440000, 0x4605ae520a6a3440000, 0x3a05b2160a6a3440000, 0x1606ae2a0c6a3440000, 0x220596a8196a3440000, 0x2205d6a60c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322], checked_leaf (checkRow_sound (codes := [0x4271adca808a3440001, 0x26f56519408a3440000, 0x642141d6688a3440000, 0x260ed54a588a3440000, 0x6229a588988a3440000, 0x561dc588508a3440000, 0x22357947488a3440000, 0x6231a586a08a3440000, 0x542e2987088a3440000, 0x642e45c3588a3440000, 0x623528db188a3440000, 0x4c2d66c2d08a3440001, 0x2c0eaea7088a3440000, 0x2631aea8088a3440000, 0x2c33d6a8c88a3440000, 0x2c33d6a8c88a3440000, 0x5c3566c2988a3440000, 0x381d3ae6888a3440000, 0x1c35aeb8888a3440000, 0x2631aea8088a3440000, 0x2c1dd6a8c88a3440000, 0x6429d6b8588a3440001, 0x6835ae96888a3440000, 0x6635a698988a3440000, 0x661ca58a888a3440000, 0x3431aa8ac88a3440000, 0x341ccb5ac88a3440000, 0x2805a6a60b8a3440000, 0x280436a60b8a3440000, 0x260536a80b8a3440000, 0x2601b6a80b8a3440000, 0x54054ec20b8a3440000, 0x5404298b8b8a3440000, 0x340646c22b8a3440000, 0x3401aa8b0b8a3440000, 0x5603aec20a8a3440000, 0x3803b48aca8a3440000, 0x160536c21a8a3440000, 0x5603a58b0a8a3440000, 0x220576a8198a3440000, 0x2203b6a8198a3440000, 0x18067aa6298a3440000, 0x1803ba8a998a3440000, 0x28068ea6298a3440000, 0x28058e8a998a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515], checked_leaf (checkRow_sound (codes := [0x744ec311d406a34400e6, 0x15ac31910ae82a34400c0, 0x734f5464640aa3440040, 0x12ac0d9156182a34400c0, 0x1ab42558ea588a34400c0, 0x151c19b11a206a34400c0, 0x151c33ba45486a34400c0, 0x132c1eb0c4686a34400c0, 0x6142b916af02a3440166, 0x196425acea588a34400c0, 0x162c31b9c4e82a34400e0, 0x1a2629b16a182a34400c0, 0x19ac29ba45582a34400c0, 0x162c01b344eb2a3440160, 0xea604c6d58b8a3440160, 0x14ac05af455c2a3440160]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522], checked_leaf (checkRow_sound (codes := [0x17326635d8806a3440041, 0x726f58519406a3440040, 0x1a64218856686a3440020, 0x1a56259b52982a3440020, 0x12e40d8a88586a3440020, 0x1ad2353088d06a3440000, 0x19e21d9758886a3440020, 0xee2319486a06a3440020, 0x1ad42e3107086a3440000, 0x11a21e3315286a3440020, 0x14ac36ad17442a3440160, 0x172a34ad16042a3440000, 0x1ad434a882c46a3440000, 0x72a04b5161c2a3440020, 0x75404a88a5c6a3440020, 0x132603b5520c6a3440020, 0x133403aa8acc2a3440020, 0x72a058e845c2a3440020, 0x74c2d8e56502a3440101, 0x1aac0dd22ac86a3440160, 0x7642a8e32282a3440020, 0xcac35d223582a3440160, 0x135c3586c2986a34400c0, 0x133c1db256882a3440100, 0x73c35b252982a34400c0, 0x62c2cd623582a34400c0, 0x7682596b2982a3440060, 0x7662bae52a02a3440060, 0x12e229ae08982a3440020, 0x116229d549582a3440020, 0x132a05b2260b2a3440020, 0x172201baa6232a3440000, 0x72606b2222b2a3440020, 0x1354058ac20b6a3440020, 0x171401b90a636a3440000, 0x73a03b616222a3440020, 0x133a03b608ca2a3440020, 0x13320536095a2a3440020, 0x72a05ae221c2a3440020, 0x744069508e96a3440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546], checked_leaf (checkRow_sound (codes := [0x757733252806a3440040, 0xf1c31b216a86a34400c0, 0xd1c2ed227486a34400c0, 0x172a2e3226086a3440000, 0xf262e3329486a34400c0, 0x6262e7729486a34400e0, 0xf19753296806a3440041, 0x1a62cdb084e8523440020, 0x666239482a86a3440020, 0x13222ed557086a3440020, 0x12a62bd485086a3440020, 0x1aa62e7484606a3440000, 0xf2a2cd517086a3440040, 0x6262e7a55486a3440040, 0x5aa2dc517846a3440160, 0x9e42c748a446a3440000, 0xb6404d482ec6a3440000, 0x13260575520c6a3440020, 0x13260574854c6a3440020, 0xf2a0595160c6a3440020, 0xf260586854c6a3440020, 0x15ac0dd227486a3440160, 0x72a2e3222186a3440020, 0xcac2eb2a8c86a3440160, 0x5ac2d9a2ac86a3440160, 0x13662b9698886a3440060, 0xf422cd656886a3440040, 0xe662c868a886a3440020, 0x9e429728b086a3440000, 0xa342cd35ac86a3440001, 0xb6406a616256a3440000, 0xb44043a88cd6a3440000, 0xb6406b2160d6a3440000, 0x9e401728d0d6a3440000, 0x13220596a8196a3440020, 0x19a2057328296a3440000, 0xf220596a60c6a3440020, 0xb16057a08a96a3440000, 0x1322059a260d6a3440000, 0xb1605da8a8c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 0) [row96, row97, row98, row99, row100, row101, row102, row103, row104, row105] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 262], checked_leaf (checkRow_sound (codes := [0x38c2c59142963440000, 0x238b86c0c2b63440000, 0x69638a82c2363440000, 0x5415688858963440000, 0x34156a8660363440000, 0x662971d508563440000, 0x1a88ae10d0963440000, 0x6908ad3148563440000, 0x4716202948763440000, 0x198c7552c0563440000, 0x681c9484c8563440000, 0x5625698062363440000, 0x66210ac14a763440000, 0x160671d541563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292], checked_leaf (checkRow_sound (codes := [0x2b352d1700563440000, 0x2a2b851118563440000, 0x280d8d3068563440000, 0x2a29ad3108563440000, 0x4c252e3a88563440000, 0x2c0bb13b08563440000, 0x3a2b31c042563440000, 0x4206add10a563440000, 0x3a05b1910a563440000, 0x281c393148563440000, 0x29a42d3340563440000, 0x45084c3948563440000, 0x2a2bc53220563440000, 0x5403465063563440000, 0x1421544343563440000, 0x2220ad3b01563440000, 0x2203953b01563440000, 0x2a05953119563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 304], checked_leaf (checkRow_sound (codes := [0x279b861150b63440000, 0x3a9e863088b63440000, 0x6ba22d3108b63440000, 0x6b9a8620c8b63440000, 0x4aa62e3088b63440000, 0x179c4d0948b63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324], checked_leaf (checkRow_sound (codes := [0x2bae6542c0563440000, 0x16c8714368563440000, 0x2a28851718563440000, 0x2a28cd42c8563440000, 0x2ba8711708563440000, 0x66e1145310563440000, 0x2a650c2708563440000, 0x65a2ac3948563440000, 0x26e3202868563440000, 0x6b44644298563440000, 0x6b446432a0563440000, 0x19a4743a88563440000, 0x2b889428c8563440000, 0x16c88c2868563440000, 0x3a1c2032a5563440000, 0x2b4180270b563440000, 0x562c20588b563440000, 0x2b888028cd563440000, 0x6a288c42ca563440000, 0x1a299442c2563440000, 0x15744c3948563440000, 0x27ab8c2b08563440000, 0x2a1d942701563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518], checked_leaf (checkRow_sound (codes := [0x738c2c59142963440020, 0x17434bc550c4563440000, 0x1ae9638a82c2363440020, 0x1ad415688858963440000, 0x1ab4156a8660363440000, 0x12e62971d508563440020, 0x1719088d10e8563440020, 0x136908ad3148563440000, 0xb4716202948763440020, 0x13198c7552c0563440020, 0x1ae81c9484c8563440020, 0x1ad625698062363440000, 0xee8250ac05a363440020, 0x1a160671d541563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548], checked_leaf (checkRow_sound (codes := [0x74b352e1680563440020, 0x172a2b851118563440000, 0xf2a1dc53108563440000, 0xf2a2ba53060563440000, 0xf4c252e3a885634400c0, 0xf2b4bd13108563440000, 0x173a2b31c042563440000, 0x1719810e90e2563440000, 0xf3a05b1910a563440020, 0xf2a0c753060563440020, 0x172b2e2d3300563440000, 0xf2b8b953808563440000, 0x1728268d3a08563440000, 0x172b4381030b563440000, 0x172b8581110b563440000, 0xf15420e314c563440020, 0xf2203953b01563440000, 0xf2385c150cc563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560], checked_leaf (checkRow_sound (codes := [0xf2273860750d63440020, 0x133a9d863088d63440020, 0x176b622d3108d63440000, 0x176b9a8620c8d63440000, 0x174aa62e3088d63440000, 0xb179c4d0948d63440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 0) [row88, row89, row90, row91, row92, row93, row94] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 1) [row87, row95, row106] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 2) [row86, row108, row185, row246, row279, row376, row379, row404] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529, 261], checked_leaf (checkRow_sound (codes := [0x530528ea208d3440000, 0x5502c8ea2085b440000, 0x66dc54ea20313440000, 0x291d88ad402e3440006, 0x4b1aba98802e3440001, 0x2b335698408d3440000, 0x65335552202eb440000, 0x435828e16051b440000, 0x459aa8e1602e3440000, 0x1b5a90bc80a63440006, 0x26dc18e060b13440000, 0x6aee56428031b440000, 0x59a342521035b440000, 0x59339484084eb440000, 0x46de54ea20463440000, 0x1b5a90e880a5b440006, 0x15822ae220b1b440000, 0x68c6915218a53440000, 0x2b9c56c2c0853440000, 0x2b2b46c0088d3440000, 0x2b1d88eb002d3440006, 0x16de408ca0a63440000, 0x551a088d2035b440000, 0x2cec42c358313440000, 0x1d1c541b5085b440000, 0x535a20d0a0ce3440000, 0x6ac4b51818313440000, 0x1b2b44581085b440000, 0x4d1eb023282d3440000, 0x532828e12055b440000, 0x2cc558ca58953440000, 0x2d1c08db488d3440000, 0x4d5c581a50b1b440000, 0x4d63c55088ae3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529], checked_children (n := 0) [row84] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545, 273], checked_leaf (checkRow_sound (codes := [0x530528e820ad3440000, 0x54c288ea202e3440000, 0x66dab0ea202a3440000, 0x291d88e3406a3440006, 0x2d2ba819486a3440001, 0x4d33b102686a3440000, 0x2d5aa652206a3440001, 0x1b5a90ea8031b440006, 0x14c28aea202e3440000, 0x4d2bc6a148713440000, 0x530528e820a9b440000, 0x2d1da11948713440001, 0x4d1eb02268713440000, 0x4d63c551486a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545], checked_children (n := 0) [row82] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 1) [row81, row83] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517, 259], checked_leaf (checkRow_sound (codes := [0x66e0a6e12045b440000, 0x1b2c47334089b440006, 0x2b298b54c031b440001, 0x5da9420ae029b440000, 0x2d2988555831b440001, 0x5311b3334051b440006, 0x26e0a6e12029b440000, 0x2b22d694c085b440000, 0x555646e0e085b440000, 0x2d2216955885b440000, 0x1b15d6164051b440001, 0x1b3585564089b440000, 0x66e216832045b440000, 0x6b9594172045b440000, 0x6b6035072029b440000, 0x4c15a758e045b440006, 0x1d15161a5851b440001, 0x5341473a2089b440000, 0x1d05855a5889b440000, 0x6b81aa08e029b440000, 0x6b558018e045b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517], checked_children (n := 0) [row79] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 261], checked_leaf (checkRow_sound (codes := [0x1b622250508db440000, 0x46d636e82029b440000, 0x1b2c471b004db440006, 0x5414466a202db440000, 0x5374311500adb440000, 0x6b742848084db440000, 0x5311b31a808db440006, 0x26d0a70a6089b440000, 0x1d695203604db440000, 0x4d6510a9484db440000, 0x1b15d612808db440001, 0x1b358553004db440000, 0x6b959418a02db440000, 0x6b603508604db440000, 0x579ca0a10851b440000, 0x55728a12c0b1b440000, 0x59a0529a022db440000, 0x2b62da12c089b440000, 0x43205491428db440000, 0x5221474a204db440000, 0x59642b00c855b440000, 0x1b2e3544408db440000, 0x53414751204db440000, 0x4b2d8421084db440000, 0x65a2b510e035b440000, 0x27a222ca0889b440000, 0x596580a1484db440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 265], checked_leaf (checkRow_sound (codes := [0x1b622251102db440000, 0x46d636e22089b440000, 0x1b2c471500adb440006, 0x5414466a202db440000, 0x2da542194869b440001, 0x53743115408db440000, 0x1da58889422db440001, 0x157285434071b440000, 0x6b66aa120271b440000, 0x1b6685630069b440000, 0x538506444271b440000, 0x5221474a2069b440000, 0x2b6232810869b440000, 0x69a2b0108875b440000, 0x65a2b5106075b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545], checked_children (n := 0) [row76, row77] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 265], checked_leaf (checkRow_sound (codes := [0x5964073050a9b440000, 0x4b2c3ac28069b440006, 0x6b6694c28069b440001, 0x542233522069b440000, 0x2b2e94a30069b440000, 0x69a4a0d08869b440000, 0x2b74b0a64089b440000, 0x6badd0b0a029b440000, 0x2da1a9d06089b440000, 0x6b6e90c28069b440000, 0x275d98a060a9b440000, 0x6b7590c68029b440000, 0x2a2ca6260889b440000, 0x45342aca4069b440000, 0x63ad3418a069b440000, 0x15662a434069b440000, 0x556095026069b440000, 0x442685510869b440000, 0x1a2d86420269b440000, 0x579896104289b440000, 0x1b65c6420269b440000, 0x59358018ea29b440000, 0x4b2e14888869b440000, 0x6bac00c2a069b440000, 0x45652b0660a9b440000, 0x4525050b0869b440000, 0x4505b1530869b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 266], checked_leaf (checkRow_sound (codes := [0x69a4158a5029b440000, 0x4b2eb2328029b440001, 0x69a416829829b440000, 0x2b66b1170029b440000, 0x69a4a2868829b440000, 0x2b74b1384029b440000, 0x596899d2a029b440000, 0x66f59282a029b440000, 0x559e950a6029b440000, 0x652d88570829b440000, 0x556415066029b440000, 0x59459a96a029b440000, 0x63419286a029b440000, 0x652d8a831829b440000, 0x55609502e029b440000, 0x53b4350ae029b440000, 0x582696960229b440000, 0x63a522c70229b440000, 0x57609a034229b440000, 0x576b82010a29b440000, 0x43ac86870229b440000, 0x59ac10529829b440000, 0x59a510568829b440000, 0x2b64b9330029b440000, 0x5398335aa029b440001, 0x677096088829b440000, 0x557581484329b440000, 0x5574a148c829b440000, 0x27b316c46029b440000, 0x237006c4e029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548], checked_children (n := 0) [row73, row74] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552, 261], checked_leaf (checkRow_sound (codes := [0x471506d1102db440000, 0x67053a88a02db440000, 0x26ad2ae8202db440000, 0x16a6a64280adb440001, 0x57664658404db440000, 0x1771aa2840adb440000, 0x57a1424a084db440000, 0x26ad350d202db440000, 0x27053708604db440000, 0x17a98a43404db440000, 0x4710b0c1502db440000, 0x47250551084db440000, 0x16a6b0c280adb440001, 0x17ac2a43404db440000, 0x6710b418a02db440000, 0x5790b203102db440000, 0x57a50509084db440000, 0x576650d3004db440000, 0x470294ca022db440000, 0x57829611022db440000, 0x471514d8102db440000, 0x57a10a58084db440000, 0x1731aa2a408db440000, 0x472c210b084db440000, 0x57ac2029084db440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552], checked_children (n := 0) [row71] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 261], checked_leaf (checkRow_sound (codes := [0x2da8c6872029b440000, 0x451587474029b440006, 0x66f588dc2029b440000, 0x2c15a6c62029b440000, 0x6a2588d81829b440000, 0x2ba2b0d8c029b440000, 0x59a591174029b440000, 0x2b2ab4162029b440000, 0x5db546872029b440000, 0x1da0d5896029b440000, 0x2b3296970029b440000, 0x4d6844476029b440000, 0x6b30b1111829b440000, 0x2dad421ae029b440000, 0x1b7682a0e029b440000, 0x2c25a6c62029b440000, 0x6a25a8c81829b440000, 0x279d80da2029b440000, 0x6bad81162029b440000, 0x6bad91170029b440000, 0x2d4585c16029b440000, 0x2d02969b1829b440000, 0x1c3652d76029b440000, 0x694588876029b440000, 0x2962a0176029b440000, 0x575cd4046029b440000, 0x2b6580d0e029b440000, 0x4da58118e829b440000, 0x6b2ca1162029b440000, 0x1da642dae029b440000, 0x594612c44329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 265], checked_leaf (checkRow_sound (codes := [0x2da8c6832069b440000, 0x551196e84069b440006, 0x63718a9a2069b440000, 0x2c15a6c22069b440000, 0x6a2e8a922069b440000, 0x2b2ad2930069b440000, 0x6a2c8a960889b440000, 0x537431174089b440000, 0x2c35a5d82029b440000, 0x2d2dd88a6069b440000, 0x2c24b51a6069b440001, 0x694588836069b440000, 0x2b6580d06069b440000, 0x2d2c0a9b0869b440001, 0x5daca11a6069b440000, 0x592e94850869b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 268], checked_leaf (checkRow_sound (codes := [0x2922ba3a4029b440006, 0x2db0b4386029b440000, 0x4366a8b16029b440000, 0x1822ba115829b440000, 0x1b2cab170029b440000, 0x1a2d52962029b440000, 0x237450b94029b440000, 0x2a2c56380829b440000, 0x2da8ce886029b440000, 0x1a2c5a981829b440000, 0x1d74d4176029b440000, 0x4b350ab10829b440000, 0x1ba58ab30029b440000, 0x2a22b6405829b440000, 0x1758ba116029b440000, 0x2ba856306029b440000, 0x1a2c56b22029b440000, 0x297282ba6029b440000, 0x235e50536029b440000, 0x1d651a176029b440000, 0x2da852d66029b440000, 0x2d2856570829b440000, 0x692ca1584329b440000, 0x2825504a0b29b440000, 0x6966b02ac829b440000, 0x170396a06029b440000, 0x2344aa1ae029b440000, 0x53289422e029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 273], checked_leaf (checkRow_sound (codes := [0x1d62a5ca2029b440001, 0x151587394029b440006, 0x1814bb3a2029b440000, 0x2a15d6181829b440000, 0x6a2daa162029b440000, 0x2ba2b6170029b440000, 0x175e95016029b440000, 0x1821d73a2029b440000, 0x1a298b581829b440000, 0x275e82916029b440000, 0x6a2d8a962029b440000, 0x1ba531570029b440000, 0x2da682976029b440000, 0x1dae81576029b440000, 0x170394d42029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289], checked_leaf (checkRow_sound (codes := [0x5d62c6c22069b440000, 0x4591974a4069b440006, 0x2c16a6982069b440000, 0x6a2c8a980869b440000, 0x53ac31194069b440000, 0x2b2a30510869b440000, 0x2c26a6522069b440000, 0x6ba4a1106069b440000, 0x6a2ca8c80869b440000, 0x4ba4b5184069b440000, 0x2d6c0a194869b440001, 0x4d2cc1186869b440000, 0x596c21414869b440000, 0x282c880b0d69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292], checked_leaf (checkRow_sound (codes := [0x550cbab84049b440006, 0x234cd4ba2049b440000, 0x2c2d36322049b440000, 0x2824d49a1849b440000, 0x2b2e94970049b440000, 0x2824d4ba0849b440000, 0x2b3594b84049b440000, 0x2b2982b10849b440000, 0x2dae34386049b440000, 0x2bb1b2b84049b440000, 0x2a2992c05849b440000, 0x275d988a6049b440000, 0x2c3532d66049b440000, 0x2a2ca6380849b440000, 0x2c3432b86849b440000, 0x2a2992c05849b440000, 0x2c2532d66049b440000, 0x2c3532ba6049b440000, 0x2a2d32380849b440000, 0x296102ba6049b440000, 0x27183a506849b440000, 0x271d204b0849b440000, 0x2da832d66049b440000, 0x2d28a6570849b440000, 0x296890b14849b440000, 0x2905306a4349b440000, 0x2945860a0b49b440000, 0x292e1252c849b440000, 0x2703a2526049b440000, 0x2905b20ac849b440000, 0x2703a20b6149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296], checked_leaf (checkRow_sound (codes := [0x6711bac22069b440000, 0x26a433522869b440000, 0x677454d22069b440000, 0x160e52d22069b440000, 0x2716949b0069b440000, 0x662454d80869b440000, 0x57a588d84069b440000, 0x271182d10869b440000, 0x27ac06d06069b440000, 0x57610a414869b440000, 0x6625464a0869b440000, 0x57ac88ca4069b440000, 0x670595110869b440000, 0x472ca42d0869b440000, 0x172ca42c6069b440000, 0x1734a2a02169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577], checked_children (n := 0) [row63, row64, row65, row66, row67, row68, row69] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 265], checked_leaf (checkRow_sound (codes := [0x4dad31d0a029b440000, 0x1d4591036069b440000, 0x6bae90c28069b440000, 0x540a93506069b440000, 0x1ba536428069b440000, 0x461e94ca1029b440000, 0x279d90c54029b440000, 0x2a3586440869b440000, 0x553550ca4069b440000, 0x2b2ea0a32069b440000, 0x5575c1186069b440000, 0x2b66d0a30069b440000, 0x262dc0ab2029b440000, 0x5425a1426069b440000, 0x5426a1430869b440000, 0x2c2e35422069b440000, 0x6b7484085069b440000, 0x2b29b0050869b440000, 0x2db521532069b440000, 0x4b2d1482a069b440000, 0x296510854869b440000, 0x6b68b0c2a069b440000, 0x6b6c00c2a069b440000, 0x4b25a0831069b440000, 0x69a5808a8869b440000, 0x6566a88660a9b440000, 0x5776b0d0a029b440000, 0x23ad30856069b440000, 0x2b2d06050869b440000, 0x552ea4290869b440000, 0x536c06102269b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 266], checked_leaf (checkRow_sound (codes := [0x69aca1d2a029b440000, 0x6bae91c28029b440000, 0x66c59282a029b440000, 0x6baca1c2a029b440000, 0x6758b442a029b440000, 0x5798b2085029b440000, 0x693092868829b440000, 0x275c16846029b440000, 0x2ba5b1170029b440000, 0x2b2ea1172029b440000, 0x454511566029b440000, 0x55a5519b0029b440000, 0x5426a1431829b440000, 0x5425a142e029b440000, 0x5426a148c829b440000, 0x55a8a1466029b440000, 0x1b2dd0189829b440001, 0x571d12911029b440000, 0x6535a8566029b440000, 0x175cd452a029b440001, 0x6b6510429829b440000, 0x4b2d1416a029b440000, 0x596610568829b440000, 0x5375303aa029b440000, 0x6b68b232a029b440000, 0x639d225aa029b440000, 0x4b25a0171029b440000, 0x69a580568829b440000, 0x65a5a8566029b440000, 0x692892808b29b440000, 0x4500b2a84329b440000, 0x5366342ae029b440000, 0x59aca200ca29b440000, 0x562b94484229b440000, 0x2303065aa029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273], checked_leaf (checkRow_sound (codes := [0x1b4eb1e0a029b440000, 0x1b7531e0a029b440000, 0x1c2d91d0a029b440000, 0x1a2536409829b440000, 0x1ba536468029b440000, 0x1a2ca6461029b440000, 0x179d12d0a029b440000, 0x1b2eb0b88029b440001, 0x1b3532b88029b440000, 0x694510baa029b440000, 0x1944343aa029b440000, 0x6758b442a029b440000, 0x671e16531029b440000, 0x2ba5b0a70029b440000, 0x2b2ea0a72029b440000, 0x55a550bb0029b440000, 0x182e82a76029b440000, 0x5426a1431829b440000, 0x5425a142e029b440000, 0x55a8a142e029b440000, 0x1d48b18aa029b440000, 0x1b0eb0089829b440000, 0x1b29b0071029b440000, 0x175cd40aa029b440000, 0x15a18ad70029b440000, 0x2c2e35312029b440000, 0x6b7510889829b440000, 0x4b2d1486a029b440000, 0x575eb08aa029b440000, 0x179e82856029b440000, 0x6b2d80871029b440000, 0x1574a8076029b440000, 0x1b603606a029b440000, 0x1b2d1286a029b440000, 0x15b3842b6029b440000, 0x562b94430229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 274], checked_leaf (checkRow_sound (codes := [0x6bae92328029b440000, 0x6b44b2029829b440000, 0x579cb2528029b440000, 0x4b28b2065029b440000, 0x279d92234029b440000, 0x6ba892308829b440000, 0x4baeb1c28029b440001, 0x66f0b442a029b440000, 0x6b4415c2a029b440000, 0x6b70b5c2a029b440000, 0x6398344aa029b440000, 0x675c16c85029b440000, 0x63a53056a029b440000, 0x279c95434029b440000, 0x5575c1466029b440000, 0x2badb1464029b440000, 0x262dc1532029b440000, 0x542ca1485829b440000, 0x55b0154a6029b440000, 0x542ea1466029b440000, 0x556881470829b440000, 0x6b2d80429829b440000, 0x6b7480465029b440000, 0x6b2d80388829b440000, 0x279c96a84029b440000, 0x4b6ea232a029b440000, 0x6b6c0232a029b440000, 0x679d96088829b440000, 0x559d802a6029b440000, 0x6b6c12065029b440000, 0x276696a22029b440000, 0x55acc83a6029b440000, 0x5776b282a029b440000, 0x23ad30276029b440000, 0x6b6c10388829b440000, 0x63ac22c88329b440000, 0x53ab842d6029b440000, 0x53688448c229b440000, 0x576b10480a29b440000, 0x23b0845aa029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 276], checked_leaf (checkRow_sound (codes := [0x16f4961a8029b440000, 0x542c52505829b440000, 0x55a552564029b440000, 0x161d92521029b440000, 0x161cb6a22029b440000, 0x2798b2a06029b440000, 0x6385a5d8a029b440000, 0x64c4885a6029b440000, 0x656215ca6029b440000, 0x2785a1586029b440000, 0x621dd61aa029b440001, 0x5318b01b1029b440000, 0x63a895176029b440000, 0x171d15532029b440000, 0x43a88a976029b440000, 0x222685572829b440000, 0x162e15436029b440000, 0x52250a1b1829b440000, 0x14230a5a6029b440000, 0x522eaa176029b440000, 0x642c96c05829b440000, 0x65a8b0566029b440000, 0x53a586b88029b440000, 0x261d92a80829b440000, 0x65aa823a6029b440000, 0x17a81698a029b440000, 0x621d9a9aa029b440001, 0x551d014b0829b440000, 0x176096831029b440000, 0x153456b30029b440000, 0x27a0b2a10829b440000, 0x65a5b0566029b440000, 0x177694236029b440000, 0x27add02a6029b440000, 0x5300b11b0329b440000, 0x5366a11ae029b440000, 0x5543910b0829b440000, 0x4223829b0229b440000, 0x2303129aa029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289], checked_leaf (checkRow_sound (codes := [0x2d8dd2b06049b440000, 0x1d859052a069b440000, 0x540a93506069b440000, 0x279c364a4049b440000, 0x2a3586460849b440000, 0x6ba890c08869b440000, 0x69aca0d2a069b440000, 0x6bae90c28069b440000, 0x6baca0c2a069b440000, 0x2746344a6049b440000, 0x693092828869b440000, 0x271d060b0849b440000, 0x553550d64089b440000, 0x2b2ea0972049b440000, 0x2b66d0970049b440000, 0x262dc0d32049b440000, 0x5426a142c889b440000, 0x4560811b0869b440000, 0x2c2e36322049b440000, 0x2b29b0070849b440000, 0x6b2d84088869b440000, 0x279c94d84049b440000, 0x5dac3602a069b440000, 0x5966108688a9b440000, 0x5375308aa069b440000, 0x261d32580849b440000, 0x6965808a8869b440000, 0x6566a88a6069b440000, 0x27a116510849b440000, 0x23ad30876049b440000, 0x2b2d06070849b440000, 0x6b6c10888869b440000, 0x642ca22a0c69b440000, 0x272b16502149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296], checked_leaf (checkRow_sound (codes := [0x57ac86528069b440000, 0x4734a6528069b440000, 0x4634a6521069b440000, 0x27ac86234069b440000, 0x262c322a0869b440000, 0x578486508869b440000, 0x1726a61a8069b440001, 0x577486528069b440000, 0x67448292a069b440000, 0x6745a212a069b440000, 0x578590185069b440000, 0x678494188869b440000, 0x272830550869b440000, 0x270635636069b440000, 0x2735051b2069b440000, 0x452e0a9a6069b440000, 0x14210a5a6069b440000, 0x262510d46069b440000, 0x27a510d50869b440000, 0x4728a6c05069b440000, 0x270896a10869b440000, 0x262636a80869b440000, 0x27a4a6a84069b440000, 0x17a99690a069b440000, 0x576084588869b440000, 0x276e84236069b440000, 0x262992a80869b440000, 0x67acb0888869b440000, 0x556101494869b440000, 0x654435494869b440000, 0x450195094869b440000, 0x572890806a69b440000, 0x576c10810a69b440000, 0x27ad10508c69b440000, 0x2728b280a169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321], checked_leaf (checkRow_sound (codes := [0x6b643ab28089b440006, 0x1d859432a089b440000, 0x6bae90b28089b440000, 0x540a9ab06089b440000, 0x54298a505889b440000, 0x1ba536168089b440000, 0x1a2ca6161089b440000, 0x4574a8b34089b440000, 0x2a3586260889b440000, 0x6ba890b08889b440000, 0x1d48ac8aa089b440000, 0x1748d61a8489b440000, 0x575c10d05089b440000, 0x2b4116260c89b440000, 0x4758d4d28489b440000, 0x45460b3a0c89b440000, 0x5d6834328489b440000, 0x576880d28489b440000, 0x6a2d94968489b440000, 0x575880d08c89b440000, 0x537520ba8489b440000, 0x2745302a0c89b440000, 0x6b68b0b2a089b440000, 0x6b6c00b2a089b440000, 0x679d96108889b440000, 0x555c20294889b440000, 0x6bad10865089b440000, 0x4da894d68889b440001, 0x2dac16274889b440000, 0x27a916214889b440000, 0x1b4434168489b440000, 0x23ad20a74489b440000, 0x2a2d84260c89b440000, 0x1a2d82b28489b440000, 0x472d83528889b440000, 0x556c04294889b440000, 0x552ea428c889b440000, 0x450332a14889b440000, 0x576b10420a89b440000, 0x562b94424289b440000, 0x4528b02ac889b440000, 0x262b94588189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580], checked_children (n := 0) [row54, row55, row56, row57, row58, row59, row60, row61] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 261], checked_leaf (checkRow_sound (codes := [0x559550cac031b440000, 0x2b56a0a2e091b440000, 0x43b52152e051b440000, 0x2b56d0a2c091b440000, 0x4302a4d0c291b440000, 0x5834a1425851b440000, 0x2c2d2a870431b440000, 0x6b4a94085851b440000, 0x1b51b002d091b440000, 0x6b695004c891b440000, 0x1b71aa264091b440000, 0x5daa35160491b440000, 0x6b7408831851b440000, 0x4b6c21070851b440000, 0x4aaea0868431b440000, 0x4aa8d4868431b440000, 0x56f520288891b440000, 0x4b15a082d091b440000, 0x6595a88ae031b440000, 0x279116540891b440000, 0x596c05074851b440000, 0x6744d6a2a031b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 273], checked_leaf (checkRow_sound (codes := [0x6a2aa0a72031b440000, 0x6b65c8a70031b440000, 0x4d6640c74231b440000, 0x1b742b270031b440000, 0x6594aa831831b440000, 0x55429502e031b440000, 0x197406a8c231b440000, 0x1d8ab5310431b440000, 0x6bad50a81831b440000, 0x1b51b0071031b440000, 0x6b6854a70431b440000, 0x1b81aa270531b440000, 0x4b15a0871031b440000, 0x6b6950068891b440000, 0x1618a6a88431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276], checked_leaf (checkRow_sound (codes := [0x2360a7570231b440000, 0x63600a970231b440000, 0x634286074231b440000, 0x1551599b0091b440000, 0x63280a911a31b440000, 0x23ac1a98c231b440000, 0x53ac0110e231b440000, 0x597401460a31b440000, 0x437206674231b440000, 0x636a12970231b440000, 0x235685670031b440000, 0x434226074291b440000, 0x52150a1b1831b440000, 0x222d1298d031b440000, 0x622d52970231b440000, 0x42a8a4589831b440000, 0x536844571031b440000, 0x26f2b9584031b440000, 0x26d5142b0831b440000, 0x4b5518344431b440000, 0x459556b04431b440000, 0x46ee0ae44431b440000, 0x54d5014b0831b440000, 0x431504571031b440000, 0x63954457a031b440000, 0x2790b2a10831b440000, 0x1b6958171091b440000, 0x596e283a8891b440000, 0x2b42a5310891b440000, 0x4315191b0331b440000, 0x53ad0810e231b440000, 0x555a014a0c31b440000, 0x421a829b0231b440000, 0x522d8114c431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289], checked_leaf (checkRow_sound (codes := [0x6a2aa0972051b440000, 0x197528176051b440000, 0x6b7550960291b440000, 0x1b742b170051b440000, 0x582e8540c851b440000, 0x574635410851b440000, 0x2c3528530471b440000, 0x6b6950070851b440000, 0x6b5584088871b440000, 0x1b71aa230071b440000, 0x6995808688b1b440000, 0x6595a88660b1b440000, 0x279116510851b440000, 0x222846c28471b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292], checked_leaf (checkRow_sound (codes := [0x45a156564051b440000, 0x438dc296a051b440000, 0x15615b170051b440000, 0x643152885851b440000, 0x5544a812e051b440000, 0x44342a88c851b440000, 0x5541aa070851b440000, 0x16c536910251b440000, 0x534530870251b440000, 0x1b6e32160251b440000, 0x430534811a51b440000, 0x53a83080e251b440000, 0x597090860a51b440000, 0x2c25a5531851b440000, 0x26c5a5510851b440000, 0x1945a1318c51b440000, 0x2d81b53b0851b440000, 0x4b85a4328451b440000, 0x26c4b8850851b440000, 0x26c4b6144551b440000, 0x4569583a6051b440000, 0x452828570851b440000, 0x578546a10891b440000, 0x2a01b3046351b440000, 0x2a0536050b51b440000, 0x2970b614c851b440000, 0x275894840c51b440000, 0x22283614c451b440000, 0x1a28b704cc51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304], checked_leaf (checkRow_sound (codes := [0x6b4235830291b440000, 0x23a9a58b0291b440000, 0x15a9c8531891b440000, 0x182e3462d091b440000, 0x4595285ac891b440000, 0x4411aa874891b440000, 0x4aad04171091b440000, 0x6b5504270891b440000, 0x69aaa6a64091b440000, 0x4b4855310891b440000, 0x6415541b0891b440000, 0x4595215ac891b440000, 0x46f1b5054891b440000, 0x2832a354c891b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321], checked_leaf (checkRow_sound (codes := [0x2c2d34330451b440000, 0x2d4852d85851b440001, 0x16e913112851b440000, 0x46e90ad10851b440000, 0x2da846bb0851b440001, 0x1da90a332851b440000, 0x4d7047334451b440000, 0x46ee215c4451b440000, 0x2b6c06866051b440000, 0x2d2854d70851b440001, 0x4dac08c66851b440000, 0x6b690a310851b440000, 0x6a2c01530b51b440000, 0x6975842ac851b440000, 0x175d842c6851b440000, 0x2a2d404acc51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324], checked_leaf (checkRow_sound (codes := [0x55aa86564051b440000, 0x2b7505172051b440000, 0x4430aa966051b440000, 0x2b7685170051b440000, 0x262605436851b440000, 0x54350a131851b440000, 0x542d0a12e051b440000, 0x54350a18c851b440000, 0x454408d70851b440000, 0x6b6c20429851b440000, 0x4bad20465051b440000, 0x2b4d80270851b440000, 0x6b6c20388851b440000, 0x65ad503b0851b440000, 0x4b28a4429851b440000, 0x4b68a416a051b440000, 0x4b70a4468851b440000, 0x43a1a438a851b440000, 0x26e9142b0851b440000, 0x4b6e04328451b440000, 0x4b46a4328451b440000, 0x46c5b8808c51b440000, 0x44f115014c51b440000, 0x4b2d04171051b440000, 0x696c043a8851b440000, 0x6575443a6051b440000, 0x2788b2a10851b440000, 0x1b41b016a051b440000, 0x43a9a43aa051b440000, 0x2b2834270851b440000, 0x4b60a4388851b440000, 0x6341b080a351b440000, 0x452835010b51b440000, 0x442d3500cc51b440000, 0x641915414c51b440000, 0x43a83480e251b440000, 0x475c14810a51b440000, 0x2758b6008c51b440000, 0x27589600a951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584], checked_children (n := 0) [row45, row46, row47, row48, row49, row50, row51, row52] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 515], checked_leaf (checkRow_sound (codes := [0x1566e0a6e12045b440160, 0xf1b2c47334089b4400e6, 0x72b298b54c031b440041, 0x135da9420ae029b4400c0, 0x72d2988555831b4400e1, 0xf5311b3334051b4400e6, 0x1aa6e0a6e12029b4400c0, 0x72b22d694c085b440040, 0x17555646e0e085b4400c0, 0x72d2216955885b4400e0, 0xf1b15d6164051b440041, 0xf1b3585564089b440040, 0x1ae6e216832045b440020, 0xf6b9594172045b440040, 0x176b6035072029b440000, 0x74c15a758e045b440166, 0x171d15161a5851b440101, 0x175341473a2089b4400c0, 0x171d05855a5889b440100, 0x176b81aa08e029b440020, 0x176b558018e045b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545], checked_leaf (checkRow_sound (codes := [0x13596280e15065b440000, 0x546d636e82045b440160, 0xf1b2c471b0069b4400e6, 0x175414466a2065b4400c0, 0xb537431150075b440020, 0x176b7428480869b440000, 0xf5311b31a8071b4400e6, 0x1aa6d0a70a6051b4400c0, 0xf1d6952036069b4400e0, 0x1acd6510a94869b4400c0, 0xf1b15d6128071b440041, 0xf1b3585530069b440040, 0xf6b959418a065b440040, 0x176b6035086069b440000, 0x1ad79ca0a10889b440000, 0x755728a12c095b440020, 0x174ba856180265b440000, 0x172b62da12c051b440000, 0x17432054914271b440000, 0x175221474a2069b4400c0, 0x1359642b00c8a9b440000, 0xb1b2e35444071b440020, 0x17534147512069b4400c0, 0x174b2d84210869b440000, 0x1365a2b510e0a5b440020, 0x1727a222ca0851b440020, 0x13596580a14869b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546], checked_leaf (checkRow_sound (codes := [0x176ba58082e049b440000, 0x172da1a9d82045b4400c1, 0xb637194a62055b440020, 0x7683494a21855b440020, 0xb537430a70055b440020, 0xb6ba532a60851b440020, 0x175921b7464049b4400e6, 0x176b74a6464049b440000, 0x17555637072045b4400c0, 0x176b6832405849b440000, 0x174bad80c0c849b440000, 0xf69a982ba6049b440040, 0x1ae6e0a6886049b440020, 0x76556a0b32055b440020, 0x1ae5a2a0cac851b440020, 0x135532b0cac045b440020, 0x1ad75cd4186049b440000, 0x176b65d0c2c049b440000, 0x1ad82694425849b440000, 0x76826b0a21855b440020, 0x1369a4340ac849b440000, 0xb1b2e36264051b440020, 0x176b81b0466049b440020, 0x1ad79d84090849b440000, 0xb4b6694a8c045b440020, 0x176b6522260851b440000, 0x136825d002ab45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548], checked_leaf (checkRow_sound (codes := [0x13596407315045b440000, 0x17592533568045b4400e6, 0x756e6a64a8045b440041, 0x129d761446a045b4400c0, 0x176b6506409845b440020, 0x17657446d0e045b440020, 0x172b74b0a70045b440020, 0x132b2da0a62045b440020, 0x69db59286a045b4400e0, 0x176b6e90c68045b440000, 0x75da890ca9845b4400e0, 0x1aadad10aae045b4400c0, 0x51c36b2a76045b4400e0, 0x176b7590b88045b440000, 0x1ae6e0b418a045b440020, 0x76b60b4b8a045b440040, 0x5e41dd11b6045b440040, 0x1ad5641502e045b440000, 0x174ba8b0b80245b440000, 0x1ad970b210c245b440000, 0x135928b0d0c245b440000, 0x1ad97580181a45b440000, 0x134ba514889845b440040, 0x1715ad81076045b440000, 0x176bac00c6a045b440000, 0x1aa75ca052a045b440000, 0x17157511076045b440000, 0x1ad57581430345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552], checked_leaf (checkRow_sound (codes := [0x13471506d11065b440020, 0x1567053a88a065b440160, 0x1326ad2ae82065b4400c0, 0x1716a6a6428075b440041, 0x7576646584069b440020, 0xb1771aa284075b440020, 0x1757a1424a0869b440020, 0x726ad350d2065b4400e0, 0x1aa70537086069b4400c0, 0x1717a98a434069b440040, 0x174710b0c15065b440000, 0x17472505510869b440000, 0x1716a6b0c28075b440041, 0x1717ac2a434069b440040, 0x1ae710b418a065b440020, 0x1ad790b2031065b440000, 0x1ad7a505090869b440000, 0x7576650d30069b440020, 0x17470294ca0265b440000, 0x1ad78296110265b440000, 0x13471514d81065b440020, 0x1757a10a580869b440020, 0xb1731aa2a4071b440020, 0x17472c210b0869b440000, 0x1ad7ac20290869b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577], checked_leaf (checkRow_sound (codes := [0x112da8c6872045b440160, 0x17451587474045b4400e6, 0xae6f588dc2045b440020, 0x132c15a6c62045b4400c0, 0xb6a2588d81845b440020, 0x132ba2b0d8c045b440020, 0xb59a591174045b440020, 0x132b2ab4162045b440020, 0xb5db546872045b4400c0, 0x51da0d5896045b4400e0, 0x72b3296970045b440040, 0xb4d6844476045b4400c0, 0x176b30b1111845b440000, 0x1aadad421ae045b4400c0, 0x171b7682a0e045b440000, 0xb2c25a6c62045b4400c0, 0xb6a25a8c81845b440020, 0xb279d80da2045b440020, 0x176bad81162045b440000, 0x176bad91170045b440000, 0xb2d4585c16045b4400c0, 0x72d02969b1845b440100, 0x51c3652d76045b4400e0, 0xb694588876045b440020, 0x72962a0176045b440040, 0x1ad75cd4046045b440000, 0xb2b6580d0e045b440020, 0xb4da58118e845b4400c0, 0x176b2ca1162045b440000, 0x111da642dae045b4400c0, 0x1ad94612c44345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578], checked_leaf (checkRow_sound (codes := [0x171d8592866049b4400c1, 0xb5dae31562045b4400c0, 0x176b61d6464049b440021, 0x17541433562045b4400c0, 0x176414a64a1845b440020, 0x176bacb0c2c049b440000, 0xb579d90c54045b440020, 0x176b7422460849b440000, 0x1356e19ad84049b440041, 0x1716e6a6434049b440040, 0x1ae6e0a6886049b440020, 0xb476818a96045b440020, 0x176b6034386049b440000, 0x1ad75e12826049b440000, 0x1ad79ca0890849b440000, 0xb5c2535462045b4400c0, 0x17622186d81849b440020, 0x131b2d3402e049b440020, 0x17575c300b0849b440020, 0x1753ac30d70049b440020, 0x75d8535912049b4400c0, 0x176b6522085849b440000, 0x174b2d84070849b440000, 0x176b41b0466049b440020, 0x76b4586c66049b440060, 0x1ae79d84590849b440020, 0xb656686d0e045b440020, 0x176b7590c4c045b440000, 0x176b6c30070849b440000, 0x13596580874849b440000, 0x19536c44022355b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580], checked_leaf (checkRow_sound (codes := [0x74dad3056a045b4400e0, 0x1a9d859286a045b4400c0, 0x176bae90c68045b440000, 0x174d853056a045b4400c0, 0x176b44b0c09845b440000, 0x174b28b0c0d045b440000, 0x1715741550e045b440000, 0x74baea6388045b440041, 0x1726f590a94045b440040, 0x1ae6e89052a045b440020, 0xf6baca0b8a045b440040, 0x71984b43aa045b440040, 0x1ad798b2031045b440000, 0x1aa75c1682a045b440000, 0x172bac94a8c045b440020, 0x17294510aae045b440000, 0x1ad575c118e045b440000, 0x132bada628c045b440020, 0x17282d80aae045b440000, 0x1ad42ca1191845b440000, 0x132c2d31562045b4400c0, 0x136b2d84089845b440020, 0x176b748408d045b440000, 0x131535a80ae045b440020, 0x17279c94d50045b440020, 0xf5dac35c0a045b4400e0, 0x176b6510889845b440000, 0xb179d82856045b440000, 0x76b68b0c6a045b440060, 0x176b6c00c6a045b440000, 0x19d59d80236045b440000, 0x176b6c0640d045b440000, 0x172b74b0c4c045b440020, 0x1715acc8076045b440000, 0xb1b641684e045b440000, 0x1ac500b2a30345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584], checked_leaf (checkRow_sound (codes := [0x13559550cac085b440020, 0x172b56a0a2e091b440000, 0x1ac3b52152e089b440000, 0x172b56d0a2c091b440000, 0x174302a4d0c291b440000, 0x1ad834a1425889b440000, 0xb2c2d2a870485b4400c0, 0x136b4a94085889b440020, 0x171b51b002d091b440020, 0x176b695004c891b440000, 0xb1b71aa264091b440020, 0x75daa35160491b4400c0, 0x176b7408831889b440000, 0x174b6c21070889b440000, 0x134aaea0868485b440020, 0x134aa8d4868485b440020, 0x1ad6f520288891b440000, 0x74b15a082d091b440020, 0x136595a88ae085b440020, 0x17279116540891b440020, 0x13596c05074889b440000, 0xae744d6a2a085b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029], checked_children (n := 0) [row35, row36, row37, row38, row39, row40, row41, row42, row43] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 517], checked_leaf (checkRow_sound (codes := [0xb2ba58290e029b440020, 0x172d50a6872029b4400c1, 0xb5dae46562029b4400c0, 0xb5c2c46562029b4400c0, 0xb579d8a194029b440020, 0xb579d881a2029b440020, 0x72d95a6872029b4400e0, 0x191d50b2076029b4400c0, 0x72d95a6872029b4400e0, 0x111da2175ae029b4400c0, 0x726ec58db0029b440041, 0x1326d6969b0029b440040, 0xb67a840db2029b440020, 0xb676615196029b440020, 0x1aa75a82d06029b440000, 0x172baa9298c029b440020, 0x172942a21ae029b440000, 0x132baab4c8c029b440020, 0x17282ab01ae029b440000, 0xb5c2546c62029b4400c0, 0xb1ba4aa80e029b440020, 0xb571eaa1b0029b440020, 0x72d5584476029b440100, 0xb179ab0516029b440000, 0x176b6e8a18c029b440000, 0xb17ae8a816029b440020, 0xb1b6282d0e029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 521], checked_leaf (checkRow_sound (codes := [0xb2ba582906069b440020, 0x172d50a6832069b4400c1, 0xb5dae46522069b4400c0, 0xb5c2c46522069b4400c0, 0xb6a3456180869b440020, 0xb4da588186869b4400c0, 0x76b0554132069b440020, 0xb1b34a5530069b440020, 0x7662e548b2029b440020, 0x174b6435684069b440000, 0x1ad36686a06069b440000, 0xb5c2546c22069b4400c0, 0x176b2d2a010869b440000, 0xb696c50114869b440020, 0x176b6e8a184069b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524], checked_leaf (checkRow_sound (codes := [0xb2ba0b6066029b440020, 0x162d95d2b06029b4400c0, 0x1aad50b4386029b4400c0, 0x17279a964a4029b440020, 0x172a32b2460829b440000, 0x1326ead2d84029b440041, 0xb66f50ad86029b440020, 0xb57660b4a6029b440020, 0xae79d0a886029b440020, 0x1aa71aa2890829b440000, 0xb1b2ad4172029b440020, 0xb1ba58a970029b440020, 0xb582d8b566029b440020, 0x1ad62bb1410829b440000, 0x1a97a895506029b440000, 0xb1baad6170029b440000, 0xb1b02a2972029b440000, 0xb1baaa2972029b440000, 0x1aa3a0561ae029b440000, 0xb1c32b4b82029b4400c0, 0x176b2d50070829b440000, 0xb179a9ad30029b440000, 0x72ba2b2866029b440060, 0x17161cd5522029b440000, 0x176b6e8a464029b440000, 0x17296a82074829b440000, 0x19d30395036029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529], checked_leaf (checkRow_sound (codes := [0x6ad6683176029b4400c0, 0x10cd56a63a2029b440160, 0x75d7546b82029b4400c0, 0x71c2e56b82029b4400c0, 0x6975e886d6029b4400c0, 0xb16f45a9b0029b440021, 0x767b0429b2029b440020, 0x76b0554172029b440020, 0x176baeb1170029b440000, 0x7182d5a076029b440020, 0xb1ba585570029b440020, 0x1a97a894aa2029b440000, 0xb1c3156b82029b4400c0, 0x7261a9a9a2029b440020, 0xb179a335b0029b440000, 0x717ae8a816029b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532], checked_leaf (checkRow_sound (codes := [0xb23ac14876029b440020, 0x72daab4386029b4400e1, 0x72daab4386029b4400e1, 0xb179d52d30029b440020, 0xb471d42d10829b440020, 0xb2ba0b6066029b440020, 0x1aad90b4386029b4400c0, 0x172c1592b06029b4400c0, 0xb161a96d22029b440000, 0x17279a16506029b440020, 0x726d6b6584029b440040, 0xb4772c2ca6029b440020, 0x72790b4586029b440040, 0x9e39e11536029b440020, 0xb179caa434029b440020, 0xb162ab8532029b440020, 0x176b76a8466029b440000, 0x1ad3669502e029b440000, 0x1ad768d1410829b440000, 0xb171aa2d32029b440000, 0x1723a2b0d70029b440020, 0xb162ac2c36029b440000, 0x19a3ab42c36029b440000, 0x172c14b6306029b4400c0, 0xb471e8ad84029b440020, 0x17461cd5580829b440000, 0xb17329ad30029b440000, 0x1727a216510829b440020, 0x17176695522029b440000, 0xb57aeaa0a6029b440020, 0x19a30342536029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548], checked_leaf (checkRow_sound (codes := [0x1aa79d068c6089b440000, 0x13296a3a334089b4400e6, 0xb4c2a36322889b4400c0, 0xb661ab0ca0889b440020, 0x132c3554d66089b4400e1, 0x5461d58e86889b440160, 0xb2b81b4464489b440020, 0x1aad5536304489b4400c0, 0x1a275aa0e34489b440000, 0x16275a04614c89b440000, 0x17275a00894c89b440020, 0x1746f1ab504489b440000, 0xb57462a0a4489b440020, 0xae75d284a4489b440020, 0x1a275a06894889b440000, 0xb1b352a970089b440020, 0x174b61ab464089b440000, 0x1ad3663502e089b440000, 0xac763350d0889b440020, 0xb1a32a6960489b440000, 0x172b70d4864489b440000, 0x1aa743581a4489b440000, 0x1aa743581a0c89b440000, 0x176b2d08870889b440000, 0x17279a32d84089b440020, 0x17261a36580889b440000, 0x176b6e2a464089b440000, 0x17296a06074889b440000, 0xb476508894889b440020, 0x1aa74356890889b440000, 0x7274342892989b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552], checked_leaf (checkRow_sound (codes := [0xb27ac148a6069b440020, 0x546b1b7422069b440160, 0xb57aa33522069b4400c0, 0xb6622b0ca0869b440020, 0xb57ac50ca4069b440020, 0xb576142414869b440020, 0x13270a9aca4069b440041, 0xae7288a830869b440020, 0xb170ad41b2069b440020, 0x1317652b194069b440000, 0xa9764350c6069b440020, 0xac764350d0869b440020, 0x17271112d10869b440020, 0xb662286d80869b440020, 0xb57a550d84069b440020, 0x1aa76216c00c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560], checked_leaf (checkRow_sound (codes := [0xb16e91a032889b440000, 0x71d72b4b10489b4400c0, 0x1166ea14eb0889b440160, 0xb16e942632889b4400c0, 0xb46e942d10889b440020, 0x9c34ab8dc0489b440020, 0xac6f5286a4489b440020, 0x76772a6520489b440020, 0x1359698b564089b440000, 0xa175d310c6889b440020, 0x16475d310d4889b440000, 0xb6b62a0870889b440020, 0xb4bae54c64089b440020, 0xb4729540b0889b440020, 0x12a61ab28d0889b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577], checked_leaf (checkRow_sound (codes := [0x172d9532b22089b4400c1, 0xb5dae46b22089b4400c0, 0xb5c2c46b22089b4400c0, 0xb6a3456160889b440020, 0xb579d8a1a4089b440020, 0xb575c28414889b440020, 0x132c15a6b22089b4400c0, 0x72c2d8a166889b440101, 0xb661d54ca0889b440020, 0x7461eaa8a0c89b440020, 0xb6a0556160c89b440020, 0xb43862a974489b440020, 0xb66052aca0c89b440020, 0x1aa74352d10889b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580], checked_leaf (checkRow_sound (codes := [0x162d8dd2b06049b4400c0, 0x1aad4534386049b4400c0, 0x172c0d92b06049b4400c0, 0x17279c364a4049b440020, 0x172a3586460849b440000, 0x17275890c14849b440020, 0x1a26ccc2ea6049b440020, 0x1326ee32d84049b440040, 0x17278507532049b440020, 0x132746344a6049b440020, 0x1a2718330a6849b440020, 0x1aa71d060b0849b440000, 0x72b3594970049b440020, 0x172b2ea0972049b440000, 0x132b6686c64049b440020, 0x17262dc0d32049b440000, 0x1aa62ba2530849b440000, 0x1aa62bba526049b440000, 0x132c2d32b22049b4400c0, 0x172b29b0070849b440020, 0x13261e86ca0849b440020, 0x17279cb0ca4049b440020, 0x172db522b32049b4400c0, 0x72c2532d66049b440100, 0x7261d32ea6049b4400e0, 0x17261d32580849b440000, 0x13296680874849b440020, 0x172b74b0c64049b440020, 0x132761b0094849b440020, 0x132bad32866049b440040, 0x172b2d06070849b440000, 0x17276c10894849b440020, 0x1aa7aba20a0c49b440000, 0x1aa72b16502149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584], checked_leaf (checkRow_sound (codes := [0x76a2aa0972089b440020, 0xb197528176089b440020, 0x136b4852864291b440020, 0x171b742b170089b440000, 0x1ad82e8540c889b440000, 0x1ac78435510889b440000, 0x72cad22b30489b4400e0, 0x176b6950070889b440000, 0xb66eaa40b0889b440020, 0x766f5560b0889b440020, 0x13699580868895b440020, 0x136595a8866095b440020, 0x17279116510889b440020, 0x1aa75a16c00c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057], checked_children (n := 0) [row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 521], checked_leaf (checkRow_sound (codes := [0x135964073050a9b440000, 0x174b2c3ac28069b4400e6, 0x176b6694c28069b440021, 0x17542233522069b4400c0, 0x72b2e94a30069b440020, 0x1369a4a0d08869b440020, 0x172b74b0a64089b440020, 0x176badd0b0a029b440000, 0x1aada1a9d06089b4400c0, 0x176b6e90c28069b440000, 0x17275d98a060a9b440000, 0x176b7590c68029b440000, 0x172a2ca6260889b440000, 0x1745342aca4069b440020, 0x12e3ad3418a069b440020, 0x1315662a434069b440020, 0x1ad56095026069b440000, 0x1ac42685510869b440000, 0x171a2d86420269b440000, 0x1ad79896104289b440000, 0x171b65c6420269b440000, 0x759358018ea29b440020, 0x134b2e14888869b440020, 0x176bac00c2a069b440000, 0x1745652b0660a9b440000, 0x174525050b0869b440000, 0x1ac505b1530869b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 522], checked_leaf (checkRow_sound (codes := [0x1369a4158a5029b440000, 0x174b2eb2328029b440041, 0x1769a416829829b440020, 0x72b66b1170029b440020, 0x1369a4a2868829b440020, 0x172b74b1384029b440020, 0xf596899d2a029b440040, 0x1ae6f59282a029b440040, 0x19d59e950a6029b440000, 0x1ae52d88570829b440020, 0x1ad56415066029b440000, 0x759459a96a029b440020, 0x1ae3419286a029b440020, 0x6e52d8a831829b440020, 0x1ad5609502e029b440000, 0x1953b4350ae029b440000, 0x13582696960229b440000, 0x1ae3a522c70229b440020, 0x1a57609a034229b440000, 0x1ad76b82010a29b440000, 0x1ac3ac86870229b440000, 0x1359ac10529829b440040, 0x1359a510568829b440020, 0x172b64b9330029b440000, 0x19d398335aa029b440021, 0x1ae77096088829b440020, 0x1ad57581484329b440000, 0x1ad574a148c829b440000, 0x1aa7b316c46029b440000, 0x1aa37006c4e029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529], checked_leaf (checkRow_sound (codes := [0x74b35a0871029b440020, 0x171b2c37388029b4400e6, 0x69dae1438a029b4400c0, 0x72a2eb0a81829b440020, 0x72ba5b0a70029b440020, 0xb175cb8216029b440000, 0x171ba03606a029b440020, 0x129dae32b0a029b4400c0, 0x13182536509829b440040, 0xb1a2d86a62029b440000, 0xb175d1a216029b440000, 0x1316e83ad8a029b440040, 0xf1966343aa029b440040, 0x19955cc50b6029b440000, 0x1715742a474029b440020, 0x171974343aa029b440020, 0x6e964b6029829b440020, 0x1ad5609502e029b440000, 0x1a9528a550e029b440000, 0x171a2d86460229b440000, 0x1a9d65063b0229b4400c0, 0x1a9945860a1a29b440000, 0x1ad966b202c229b440000, 0xb182c33215829b440000, 0x172b2d98a70029b440000, 0xb1a2ca6a62029b440000, 0x51da8ba276029b4400c0, 0x1aa7b316c2a029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530], checked_leaf (checkRow_sound (codes := [0x17575c120a5029b440020, 0x65d6e12b2a029b440160, 0x176b6512029829b440020, 0x13279db14a4029b440020, 0x72a36b1322029b440020, 0x132b2da1306029b440020, 0xf4335358aa029b440040, 0x176b6e92328029b440000, 0x13522c32509829b440040, 0x17275d990a6029b440000, 0x176b7592328029b440000, 0x176b7592308829b440000, 0x1ae6e0b442a029b440020, 0x76b60b5c2a029b440040, 0x19e59d115a6029b440020, 0x1ae3653056a029b440020, 0x12e3ad3446a029b440020, 0x13522d3ac6a029b440020, 0x12e22536089829b440020, 0x19d423950a6029b440000, 0x1563a885576029b440020, 0x1ad79896084229b440000, 0x17436086074229b440000, 0x1ad97580405a29b440000, 0x1ad3858448c229b440000, 0x12e944b0560a29b440000, 0x176bac0232a029b440000, 0x1ae79896088829b440020, 0x1aa75ca0546029b440000, 0x75526aab30029b440020, 0x1755608ab10829b440020, 0x1aa32c3a850329b440020, 0x1aa77316c46029b440000, 0x1aa74382c50829b440000, 0x1aa3058684e029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532], checked_leaf (checkRow_sound (codes := [0x171b28b1831029b440020, 0x75556b2b84029b440041, 0x172b30b1085829b440020, 0x1723a585570029b440020, 0xb1b36b1330029b440000, 0x172b6511310829b440020, 0xf1ba5b182a029b440040, 0x72b35b1384029b440040, 0x7282cb1505829b440040, 0xb179e95036029b440000, 0xb1a24b5322029b440000, 0x72bad95306029b440040, 0xf533585d88029b440040, 0x5c4f4585a6029b440040, 0x755b541d86029b440040, 0x19535e881d6029b440000, 0x1953ae88176029b440000, 0x13179db2c28029b440020, 0x12e58554466029b440020, 0x131b75a1c2a029b440020, 0x12e365b0189829b440020, 0x1995b0885a6029b440000, 0x1a9434aa866029b440000, 0x1ad5688a070829b440000, 0x171a34b1c20229b440000, 0x1a9718b6030229b440000, 0x171b60b1830229b440000, 0x1ad34590181a29b440000, 0x1ad366b0170229b440000, 0x72a25b1405829b440040, 0x172bacb1384029b440020, 0x172a2d91380829b440000, 0x72ba815386029b440040, 0x1aa7589a846029b440020, 0x1aa71d02c50829b440000, 0xb1b74b5322029b440000, 0x172b2895306029b440020, 0x1aa360b6150329b440000, 0x19a3b316156029b440000, 0x1aa3701614e029b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577], checked_leaf (checkRow_sound (codes := [0x7550cbab84049b4400e6, 0x13234cd4ba2049b440020, 0x132c2d36322049b4400c0, 0x72824d49a1849b440020, 0x72b2e94970049b440020, 0x132824d4ba0849b440020, 0x132b3594b84049b440020, 0x172b2982b10849b440020, 0x12adae34386049b4400e0, 0x72bb1b2b84049b440040, 0x72a2992c05849b440040, 0x17275d988a6049b440000, 0x132c3532d66049b4400e0, 0x172a2ca6380849b440000, 0x72c3432b86849b4400e0, 0x72a2992c05849b440040, 0x72c2532d66049b440100, 0x72c3532ba6049b4400e0, 0x172a2d32380849b440000, 0x7296102ba6049b440040, 0x1a27183a506849b440020, 0x1aa71d204b0849b440000, 0x172da832d66049b4400c0, 0x1aad28a6570849b4400c0, 0x17296890b14849b440020, 0x12a905306a4349b440020, 0x1aa945860a0b49b440000, 0x1aa92e1252c849b440000, 0x1aa703a2526049b440000, 0x1aa905b20ac849b440000, 0x72703a20b6149b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578], checked_leaf (checkRow_sound (codes := [0x7454eb23a4049b440041, 0x17642532521849b440020, 0x1745a436564049b440020, 0x136434a6560849b440020, 0x1745a4a63a4049b440020, 0x13556112314849b440020, 0x1a65a0a5e36049b440020, 0x19e4e022ca6049b440020, 0x755b1a1d86049b440040, 0x5e41dd0da6049b440040, 0x1ae5a4b4170849b440020, 0x1ad56414166049b440000, 0x17453436564049b440020, 0x12e54534466049b440020, 0x13156632174049b440020, 0x12e42632885849b440020, 0x1ad5609412e049b440000, 0x1ac4268688c849b440000, 0x1ad56036070849b440000, 0x17542532c05849b440040, 0x135530a6b10849b440020, 0x1755ac32b84049b440020, 0x17442436b80849b440000, 0x76581b6b86049b440040, 0x15e55890894849b440020, 0x19e55832c94849b440020, 0x174565383a6049b440000, 0x17452504570849b440000, 0x17556086b10849b440020, 0x1ae52c14110b49b440020, 0x1ae42ca2906349b440020, 0x1ad574a218c849b440000, 0x19d503a0c94849b440000, 0x19952b80516149b440000, 0x1a942c9680cc49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580], checked_leaf (checkRow_sound (codes := [0x132971953a4089b440040, 0x72a0d95405889b440040, 0x172badc5066089b440000, 0x172ba995384089b440020, 0x172a2d31380889b440000, 0xf2ba5a5310889b440040, 0xf6985a5d2a089b440040, 0x1ae6c5a0c2a089b440020, 0x76b45a5c2a089b440040, 0x19d598a8ea6089b440020, 0x1ae5a554170889b440020, 0x1ad560a8166089b440000, 0x171a2d32160289b440000, 0x1ad22d20c62289b440000, 0x17520526c62289b440040, 0x1a990534421a89b440000, 0x1ad38520c8c289b440000, 0x176b4600c70a89b440000, 0x172a29b1405889b440040, 0x132c25a5570889b440100, 0x191a2db1398889b4400c0, 0x132a21b5380889b440000, 0x75835c6b2a089b440040, 0x1aa618b8c40c89b440020, 0x12a619b7040c89b440000, 0x72806a5322c89b440020, 0xb1941d5334489b440000, 0x172b40a5380c89b440020, 0x6a305a3150389b440020, 0x1aa946b6144389b440000, 0x1aa944b614c889b440000, 0x1aa74314c50889b440000, 0x1aa944b444c889b440000, 0xa9905b744c889b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584], checked_leaf (checkRow_sound (codes := [0x1745a156564089b440020, 0x12c38dc296a089b440020, 0x1a95615b170089b440020, 0x12e43152885889b440020, 0x1ad544a812e089b440000, 0x1ac4342a88c889b440000, 0x1ad541aa070889b440000, 0x1316c536910289b440000, 0x1ad34530870289b440000, 0x171b6e32160289b440000, 0x1ac30534811a89b440000, 0x1ad3a83080e289b440000, 0x1ad97090860a89b440000, 0x72c25a5531889b440100, 0x1326c5a5510889b440020, 0xa9945a1318c89b440000, 0x1a2d81b53b0889b4400c0, 0x134b85a4328489b440020, 0x1aa6c4b8850889b440020, 0x1a26c4b6144589b440000, 0x174569583a6089b440000, 0x17452828570889b440000, 0xb578546a10891b440020, 0x172a01b3046389b440020, 0x172a0536050b89b440040, 0x1aa970b614c889b440000, 0x1aa75894840c89b440000, 0x1aa2283614c489b440000, 0xb1a28b704cc89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033], checked_leaf (checkRow_sound (codes := [0x3376b2d06311029b442c00, 0x4ce9d8eb588a029b442d60, 0x4d316ecc6d88029b443041, 0x6acdd763588a029b442d60, 0x4ab1799d2ab0029b442c00, 0x3a72a36a6262029b442c20, 0x3ab1b31d6270029b442c00, 0x5cf1ba1b630a029b442040, 0x4ce9db1b588a029b441ce0, 0x4d316f1b2d88029b442040, 0x1d7261e94aa2029b441800, 0x3376b7590c68029b442c00, 0x3cb1a2436a62029b441c00, 0x5d31799b6588029b442020, 0x4c6e79eb418a029b440420, 0x3376b6e90b88029b442c00, 0x1d9d42395116029b440400, 0x4da94343550e029b440400, 0x3d71a3436380229b441c00, 0x4da971836510229b440c00, 0x3d7196832314229b441c00, 0x1dac743b01b0229b440400, 0x3c71ba51286a029b441c20, 0x3d3177102caa029b441c20, 0x3c6cd2898c6a829b442cc0, 0x3cb1b7436a62029b441c00, 0x1daa7731698a029b440400]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034], checked_leaf (checkRow_sound (codes := [0x3b369a4158a5029b442c00, 0x1d74b2eb2328029b443041, 0x4d769a416829829b442c20, 0x5c72b66b1170029b441820, 0x6b369a4a2868829b442c20, 0x3d72b74b1384029b441c20, 0x1cf596899d2a029b443040, 0x5dae6f59282a029b440840, 0x4d9d59e950a6029b440800, 0x3dae52d88570829b440820, 0x3dad56415066029b440800, 0x3c759459a96a029b443420, 0x5dae3419286a029b440420, 0x4c6e52d8a831829b441420, 0x1dad5609502e029b440400, 0x4d953b4350ae029b440400, 0x1d3582696960229b441800, 0x5dae3a522c70229b440820, 0x1da57609a034229b440400, 0x5dad76b82010a29b440400, 0x5dac3ac86870229b440400, 0x5d359ac10529829b441c40, 0x5d359a510568829b441c20, 0x3372b64b9330029b442c00, 0x5d9d398335aa029b440821, 0x5dae77096088829b440420, 0x4dad57581484329b440800, 0x4dad574a148c829b440400, 0x1daa7b316c46029b440400, 0x5daa37006c4e029b440400]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060], checked_children (n := 0) [row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 517], checked_leaf (checkRow_sound (codes := [0x136994a082d0b1b440000, 0x14dd9034172851b440160, 0x172b6239570031b4400e6, 0x174aaeb0c68031b440041, 0x72b56b0a2c091b440020, 0x13659554d0e031b440020, 0x172b51a2260891b440020, 0xf1b2a35e30051b4400e6, 0x161d903416a891b4400c0, 0x174bac2ac64051b440040, 0x174b5094c0d031b440000, 0x1359a50550c851b440000, 0x1368aeb0ba8031b440021, 0xf4b16b4b88031b440040, 0x1a6710b442a831b440020, 0x1ad750d6031031b440000, 0x1ad5621502e031b440000, 0x1363a946ba0451b440020, 0x1acd62a0d8c231b4400c0, 0x1ae5558152c431b440020, 0x171b519402d091b440020, 0x1369a10aa608b1b440000, 0xb1b718aa64091b440020, 0x174b6521070851b440000, 0x1ad77520290851b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577], checked_leaf (checkRow_sound (codes := [0x14dd9020b528b1b440160, 0x1729622b334091b4400e6, 0x174aaeb0b28091b440041, 0x76a2ab0961091b440020, 0x72b56b0970051b440020, 0x136994a08688b1b440020, 0x136595548660b1b440020, 0x172b51a2310851b440020, 0x74c15b0d65091b440101, 0x1369a10ab14851b440000, 0xb6a2c46b80851b440020, 0xb1b718ab30051b440020, 0xa674591114851b440020, 0xae34436a2e051b440020, 0x1ac74436a10851b440000, 0x1aa9445688c851b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580], checked_leaf (checkRow_sound (codes := [0x1ac561563c4051b440000, 0x13157152174051b440020, 0x131a2c36161051b440000, 0x1745a956866051b440040, 0x1745a82a870851b440000, 0x17554446b10851b440020, 0xf4b66a5c28051b440041, 0xf4ab5a5c28091b440040, 0x19e425a8132851b440020, 0x6e78542931091b440020, 0x1ad746b0185051b440000, 0x12e545a8170851b440020, 0x12e546b5166051b440020, 0x13158ad5914451b440020, 0x1aad6c05564451b4400c0, 0x1ae56c0a964451b440020, 0x1ad544a812c451b440000, 0x172b40b814cc51b440000, 0x174b4200d70a91b440020, 0x171b4ca0171051b440020, 0x13458856314851b440020, 0x136b6520388851b440020, 0x1a954c57330051b440000, 0x176b6844171091b440000, 0x13296884274851b440020, 0x174b6cc6328051b440000, 0x17277110294851b440000, 0xec774d4888851b440040, 0x19d569014d0851b440000, 0x115341b91ae051b440020, 0x19d541b10b0851b440000, 0x134b40b418ca51b440020, 0x19c54208db0891b440000, 0x75540b10acc51b440020, 0x1a1540915ac851b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584], checked_leaf (checkRow_sound (codes := [0x174c62a2c642b1b4400c1, 0x6ada0c69702b1b4400c0, 0x66766888342b1b440020, 0x1a982c3282d0b1b440000, 0x1a5434310ac8b1b440000, 0x1ad3a8311702b1b440000, 0x171a8ca01710b1b440020, 0x172a8ca02708b1b440020, 0x136aa5203888b1b440020, 0xb1b8c553300b1b440020, 0xa662c888548b1b440020, 0x1ad9743104c8b1b440000, 0x1a96052ac842b1b440000, 0x1ad2053114c4b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029], checked_leaf (checkRow_sound (codes := [0x5d34b95a088d031b441c20, 0x1d32c81b5072831b442cc1, 0x1d72b6239570031b4430e6, 0x1d74aaeb0c68031b443041, 0x1d62c1598a8e831b443160, 0x5d3659554d0e031b442c20, 0x5cf4c298ad70851b442ce1, 0x4cf1b2a35e30051b4430e6, 0x3da2d44318a6851b441cc0, 0x1d74bac2ac64051b442040, 0x1d74b5094c0d031b441c00, 0x5d359a50550c851b441c00, 0x1cf4aacd4b88031b443041, 0x1cf5994b0ba8031b442040, 0x3da6710b442a831b440820, 0x3da579096035031b440800, 0x3dad5621502e031b440800, 0x3d363a946ba0451b442c20, 0x1dacd62a0d8c231b4420c0, 0x1dae5558152c431b440c20, 0x3c74c1594d8d031b443501, 0x3d34ba90ac60851b441c20, 0x5ce1c29ca466851b443160, 0x3d74b6521070851b441c00, 0x3da57a520294851b440800]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row4 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064], checked_children (n := 0) [row5, row6, row7, row8, row9] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row3 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 1) [row4, row10, row22, row34, row44, row53, row62, row70, row72, row75, row78] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 2) [row3, row80] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 4 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 3) [row2, row85, row407, row527] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 5 := by
  refine ⟨[3968, 2144], checked_children (n := 4) [row1, row530, row566] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthSeven

open OMA.Erdos19Branch2144LengthSeven

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  exact route (m := 5) (pre := root) hs hm rfl (by decide) hp.2 hsorted hp.1 row0.property
