import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

/-!
The normalized disjoint-quad branch has 625 prefixes after the first five
triples. The kernel checks the prefix enumeration and a seven-color
certificate for each eligible completion.
-/

namespace E19DisjointQuad

open private roots nextBlocks smaller eligible Shape Shape.lo Shape.hi Shape.noQuad
  pool pop sameRows badRows clearBit
  Maximal maximal_prefix smaller_false nextBlocks_mem eligible_true count12
  required pairs7 missing coverPairs PaintCertificate packing_exists_function
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

private def completions : Nat → List Nat → List (List Nat)
  | 0, pre => if eligible pre then [pre] else []
  | n + 1, pre =>
    (if eligible pre then [pre] else []) ++
      (nextBlocks pre).flatMap fun b =>
        let p := pre ++ [b]
        if smaller p then [] else completions n p

private theorem mem_completions {pre tail : List Nat}
    (hs : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) {n : Nat} (hn : tail.length ≤ n) :
    pre ++ tail ∈ completions n pre := by
  induction tail generalizing n pre with
  | nil =>
    simp only [List.append_nil] at *
    have he := eligible_true hs
    cases n <;> simp [completions, he]
  | cons b tail ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hb := nextBlocks_mem hs hm hp
      have hmax : Maximal ((pre ++ [b]) ++ tail) := by simpa using hm
      have hlocal := maximal_prefix (pre ++ [b]) tail hmax
      rw [show pre ++ b :: tail = (pre ++ [b]) ++ tail by simp]
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨b, hb, ?_⟩
      simp only [smaller_false hlocal, Bool.false_eq_true, ↓reduceIte]
      exact ih (by simpa using hs) hmax (by cases pre <;> simp_all) (by simpa using hn)

private theorem exists_prefix {pre tail : List Nat}
    (hs : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) {m n : Nat}
    (hlo : m ≤ tail.length) (hhi : tail.length ≤ m + n) :
    ∃ r ∈ roots m pre, pre ++ tail ∈ completions n r := by
  induction m generalizing pre tail with
  | zero =>
    exact ⟨pre, by simp [roots], mem_completions hs hm hp (by simpa using hhi)⟩
  | succ m ih =>
    cases tail with
    | nil => simp at hlo
    | cons b tail =>
      have hb := nextBlocks_mem hs hm hp
      have hmax : Maximal ((pre ++ [b]) ++ tail) := by simpa using hm
      have hlocal := maximal_prefix (pre ++ [b]) tail hmax
      obtain ⟨r, hr, hrc⟩ := ih (pre := pre ++ [b]) (tail := tail)
        (by simpa using hs) hmax (by cases pre <;> simp_all)
        (by simpa using hlo) (by
          simp only [List.length_cons] at hhi
          omega)
      refine ⟨r, ?_, by simpa using hrc⟩
      apply List.mem_flatMap.mpr
      exact ⟨b, hb, by simpa [smaller_false hlocal] using hr⟩

private def blockColors : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | a :: as, code => (a, code &&& 7) :: blockColors as (code >>> 3)

private def extraColors : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: ps, code =>
    (p ||| (1 <<< (code &&& 7)), (code >>> 3) &&& 7) ::
    (p ||| (1 <<< ((code >>> 6) &&& 7)), (code >>> 9) &&& 7) ::
    extraColors ps (code >>> 12)

private def extraValid : List Nat → Nat → Bool
  | [], _ => true
  | _ :: ps, code =>
    (code &&& 7 < (code >>> 6) &&& 7) &&
    ((code >>> 6) &&& 7 < 7) &&
    extraValid ps (code >>> 12)

private def classes (assign : List (Nat × Nat)) : List (List Nat) :=
  (List.range 7).map fun color =>
    (assign.filter fun a => a.2 == color).map Prod.fst

private theorem classes_mem {assign : List (Nat × Nat)} {a k : Nat}
    (ha : (a, k) ∈ assign) (hk : k < 7) : a ∈ (classes assign).flatten := by
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
  exact List.mem_map.mpr ⟨(a, k), List.mem_filter.mpr ⟨ha, by simp⟩, rfl⟩

private theorem blockColors_mem {a : Nat} {req : List Nat}
    (ha : a ∈ req) (code : Nat) : ∃ k, (a, k) ∈ blockColors req code := by
  induction req generalizing code with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨code &&& 7, by simp [blockColors]⟩
    · obtain ⟨k, hk⟩ := ih ha (code >>> 3)
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

private theorem coverPairs_mem {a b : Nat} (p : Nat) (hab : a < b) (hb : b < 7) :
    (p ||| (1 <<< a), p ||| (1 <<< b)) ∈ coverPairs p := by
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (lt_trans hab hb), List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  rw [List.mem_iff_getElem]
  refine ⟨b - (a + 1), ?_, ?_⟩
  · simp only [List.length_drop, List.length_range]
    omega
  · rw [List.getElem_drop, List.getElem_range]
    omega

private theorem extraColors_mem {p : Nat} {labels : List Nat} (hp : p ∈ labels)
    {code : Nat} (hc : extraValid labels code = true) :
    ∃ ab ∈ coverPairs p, ∃ i j, (ab.1, i) ∈ extraColors labels code ∧
      (ab.2, j) ∈ extraColors labels code := by
  induction labels generalizing code with
  | nil => simp at hp
  | cons q qs ih =>
    have hv := Bool.and_eq_true_iff.mp hc
    rcases List.mem_cons.mp hp with rfl | hp
    · have hab := Bool.and_eq_true_iff.mp hv.1
      refine ⟨_, coverPairs_mem p (of_decide_eq_true hab.1) (of_decide_eq_true hab.2), (code >>> 3) &&& 7, (code >>> 9) &&& 7, ?_, ?_⟩
      · simp [extraColors]
      · simp [extraColors]
    · obtain ⟨ab, hab, i, j, hi, hj⟩ := ih hp hv.2
      exact ⟨ab, hab, i, j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)⟩

private def checkPalette : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (mask, color) :: rest, state =>
    (color < 7) && (mask &&& (state >>> (12 * color)) == 0) &&
      checkPalette rest (state ||| (mask <<< (12 * color)))

private theorem checkPalette_sound {assign : List (Nat × Nat)} {state : Nat}
    (h : checkPalette assign state = true) :
    (∀ a ∈ assign, a.2 < 7 ∧ a.1 &&& (state >>> (12 * a.2)) = 0) ∧
    assign.Pairwise (fun a b => a.2 = b.2 → a.1 &&& b.1 = 0) := by
  induction assign generalizing state with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨mask, color⟩ := a
    have hh := Bool.and_eq_true_iff.mp h
    have ha := Bool.and_eq_true_iff.mp hh.1
    have hr := ih hh.2
    have hr' (a : Nat × Nat) (hm : a ∈ rest) :
        a.2 < 7 ∧ a.1 &&& (state >>> (12 * a.2)) = 0 ∧
          a.1 &&& ((mask <<< (12 * color)) >>> (12 * a.2)) = 0 := by
      have hs := hr.1 a hm
      rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hs
      exact hs
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hr.2⟩⟩
    · intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨of_decide_eq_true ha.1, beq_iff_eq.mp ha.2⟩
      · exact ⟨(hr' a hm).1, (hr' a hm).2.1⟩
    · intro a hm he
      have hs := (hr' a hm).2.2
      change color = a.2 at he
      rw [← he, Nat.shiftLeft_shiftRight, Nat.and_comm] at hs
      exact hs

private def indexedPairs : List (Nat × Nat) := pairs7.zipIdx

/-- Store the 21 covered outside pairs for each of the 128 outside masks. -/
private def pairTable : Nat := 0xfffffffff03ff07dff800fc3defe1e03f0079f8000e3bbdf1dd038e075c7000e039cf01c0380071c00009b77bcdbb026d06d368009835acc1a02600693000083339c199020c0650600080318c01802000610000056ef7ab77015b05cad800542d6aa160150058a800042ab5a155010a0548500040294a014010005080000126738933004904c248001025288120040048200000223181110008044040000021080100000040000002ddef96ef00b703c5b8002c1ce960e00b003858000219ad90cd0086034430002018c900c0080030400000956b84ab002502c128000814a840a00200281000001129808900040240200000108800800000200000004ce78267001301c09800040c68206001001808000008a58045000201401000000848004000001000000004638023000100c00800000428002000000800000000218001000000400000000008000000000000000

private def footprint (a : Nat) : Nat :=
  (pairTable >>> (21 * (a &&& 127))) &&& 2097151

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem footprint_table : ((List.range 128).all fun a =>
    indexedPairs.all fun q => (footprint a).testBit q.2 == (q.1 &&& a == q.1)) = true := by
  decide +kernel

private theorem pairs_in_outside :
    (indexedPairs.all fun q => q.1 &&& 127 == q.1) = true := by decide +kernel

private theorem footprint_bit (a : Nat) {q : Nat × Nat} (hq : q ∈ indexedPairs) :
    (footprint a).testBit q.2 = (q.1 &&& a == q.1) := by
  have hn : a &&& 127 < 128 := Nat.and_lt_two_pow a (n := 7) (by decide)
  have hm := List.all_eq_true.mp footprint_table _ (List.mem_range.mpr hn)
  have h := beq_iff_eq.mp (List.all_eq_true.mp hm q hq)
  have hp := beq_iff_eq.mp (List.all_eq_true.mp pairs_in_outside q hq)
  have hmask : q.1 &&& (a &&& 127) = q.1 &&& a := by
    rw [Nat.and_comm a 127, ← Nat.and_assoc, hp]
  simpa only [footprint, Nat.and_assoc, Nat.and_self, hmask] using h

private def occupied (cs : List Nat) : Nat :=
  cs.foldr (fun a mask => footprint a ||| mask) 0

private theorem occupied_bit (cs : List Nat) {q : Nat × Nat} (hq : q ∈ indexedPairs) :
    (occupied cs).testBit q.2 = cs.any (fun a => q.1 &&& a == q.1) := by
  induction cs with
  | nil => simp [occupied]
  | cons a as ih =>
    simp only [occupied, List.foldr_cons, Nat.testBit_or, List.any_cons, footprint_bit _ hq]
    rw [← occupied, ih]

private theorem not_covered (cs : List Nat) (p : Nat) :
    (!(cs.any (fun a => p &&& a == p))) = cs.all (fun a => p &&& a != p) := by
  induction cs with
  | nil => rfl
  | cons a as ih => simp only [List.any_cons, List.all_cons, Bool.not_or, bne, ih]

private def requiredFast (cs : List Nat) : List Nat :=
  3968 :: cs ++ ((indexedPairs.filter fun q => !(occupied cs).testBit q.2).map Prod.fst)

private theorem requiredFast_eq (cs : List Nat) : requiredFast cs = required cs := by
  have hp : indexedPairs.map Prod.fst = pairs7 := List.zipIdx_map_fst ..
  unfold requiredFast required
  rw [← hp, List.filter_map]
  congr 2
  apply List.filter_congr
  intro q hq
  simp only [Function.comp_apply, occupied_bit cs hq, not_covered]

private def checkOne (all : List Nat) (cert : Nat) : Bool :=
  let req := requiredFast all.tail
  let labels := missing all.tail
  let code := cert >>> (3 * req.length)
  extraValid labels code &&
    checkPalette (blockColors req cert ++ extraColors labels code) 0

private theorem checkOne_sound {all : List Nat} {cert : Nat}
    (h : checkOne all cert = true) : PaintCertificate all.tail := by
  let req := requiredFast all.tail
  let labels := missing all.tail
  let code := cert >>> (3 * req.length)
  let assign := blockColors req cert ++ extraColors labels code
  let gs := classes assign
  have hf : (extraValid labels code && checkPalette assign 0) = true := h
  obtain ⟨hv, hd⟩ := Bool.and_eq_true_iff.mp hf
  have hp := checkPalette_sound hd
  have hmem {a k : Nat} (ha : (a, k) ∈ assign) : a ∈ gs.flatten :=
    classes_mem ha (hp.1 _ ha).1
  have hdisj (g : List Nat) (hg : g ∈ gs) : g.Pairwise fun a b => a &&& b = 0 := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
    apply List.pairwise_map.mpr
    apply List.pairwise_filter.mpr
    exact hp.2.imp fun hab ha hb => hab ((beq_iff_eq.mp ha).trans (beq_iff_eq.mp hb).symm)
  refine ⟨gs, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := packing_exists_function (xs := gs.flatten) (k := 7)
        ⟨gs, by simp [gs, classes], List.Perm.refl _, hdisj⟩ (by decide)
    exact ⟨c, hc⟩
  · intro a ha
    have ha' : a ∈ req := by simpa [req, requiredFast_eq] using ha
    obtain ⟨k, hh⟩ := blockColors_mem ha' cert
    exact hmem (List.mem_append_left _ hh)
  · intro p hp
    obtain ⟨ab, hab, i, j, hi, hj⟩ := extraColors_mem hp hv
    exact ⟨ab, hab, hmem (List.mem_append_right _ hi), hmem (List.mem_append_right _ hj)⟩

private def compatible (a b : Nat) : Bool :=
  clearBit (a &&& b) == 0

private def remaining (pre : List Nat) : List Nat :=
  pool.filter fun b => pre.all fun a => compatible a b

private def nextFrom (pre candidates : List Nat) : List Nat :=
  let a := pre.getLastD 3968
  let eq := sameRows pre
  candidates.filter fun b =>
    (pop b == 3 || pre.length == 1) &&
    (pop b < pop a || (pop b == pop a && b < a)) &&
    badRows eq b == 0

private theorem nextFrom_eq (pre : List Nat) :
    nextFrom pre (remaining pre) = nextBlocks pre := by
  simp only [nextFrom, remaining, nextBlocks, List.filter_filter, compatible]

private theorem remaining_extend (pre : List Nat) (b : Nat) :
    (remaining pre).filter (compatible b) = remaining (pre ++ [b]) := by
  simp only [remaining, List.filter_filter, List.all_append, List.all_cons,
    List.all_nil, Bool.true_and, Bool.and_comm]

private abbrev Inputs := List Nat × List Nat

private def checkHere (pre : List Nat) (input : Inputs) : Option Inputs :=
  if eligible pre then
    match input.2 with
    | [] => none
    | c :: cs => if checkOne pre c then some (input.1, cs) else none
  else some input

private theorem checkHere_sound {pre : List Nat} (he : eligible pre = true)
    {input output : Inputs} (h : checkHere pre input = some output) :
    PaintCertificate pre.tail := by
  obtain ⟨plan, certs⟩ := input
  cases certs with
  | nil => simp [checkHere, he] at h
  | cons c cs =>
    by_cases hc : checkOne pre c = true
    · exact checkOne_sound hc
    · simp [checkHere, he, hc] at h

private def checkChildren (pre : List Nat) (visit : Nat → Inputs → Option Inputs) :
    List Nat → Nat → Inputs → Option Inputs
  | [], _, input => some input
  | b :: bs, flags, input =>
    let next := if flags.testBit 0 || !smaller (pre ++ [b]) then visit b input else some input
    next.bind (checkChildren pre visit bs (flags >>> 1))

private theorem checkChildren_sound
    {pre : List Nat} {visit : Nat → Inputs → Option Inputs}
    {children : List Nat} {flags : Nat} {input output : Inputs}
    (h : checkChildren pre visit children flags input = some output)
    {b : Nat} (hb : b ∈ children) (hs : smaller (pre ++ [b]) = false) :
    ∃ start stop, visit b start = some stop := by
  induction children generalizing flags input with
  | nil => simp at hb
  | cons a children ih =>
    obtain ⟨next, hnext, hrest⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨input, next, by simpa [hs] using hnext⟩
    · exact ih hrest hb

private def replay : Nat → List Nat → List Nat → Inputs → Option Inputs
  | 0, pre, _, input => checkHere pre input
  | n + 1, pre, candidates, input =>
    (checkHere pre input).bind fun (flags, certs) =>
      match flags with
      | [] => none
      | flag :: rest =>
        checkChildren pre (fun b => replay n (pre ++ [b]) (candidates.filter (compatible b)))
          (nextFrom pre candidates) flag (rest, certs)

private theorem replay_sound {n : Nat} {pre all : List Nat}
    (hm : all ∈ completions n pre) {input output : Inputs}
    (h : replay n pre (remaining pre) input = some output) :
    PaintCertificate all.tail := by
  induction n generalizing pre input output with
  | zero =>
    by_cases hpre : eligible pre = true
    · have heq : all = pre := by simpa [completions, hpre] using hm
      subst all
      exact checkHere_sound hpre h
    · simp [completions, hpre] at hm
  | succ n ih =>
    obtain ⟨⟨flags, certs⟩, hhere, hchildren⟩ := Option.bind_eq_some_iff.mp h
    simp only [completions, List.mem_append] at hm
    rcases hm with hm | hm
    · by_cases hpre : eligible pre = true
      · have heq : all = pre := by simpa [hpre] using hm
        subst all
        exact checkHere_sound hpre hhere
      · simp [hpre] at hm
    · obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hm
      by_cases hsmall : smaller (pre ++ [b]) = true
      · simp [hsmall] at hm
      · have hm' : all ∈ completions n (pre ++ [b]) := by simpa [hsmall] using hm
        cases flags with
        | nil => simp at hchildren
        | cons flag flags =>
          have hfrom : b ∈ nextFrom pre (remaining pre) := by rwa [nextFrom_eq]
          have hfalse := Bool.eq_false_of_not_eq_true hsmall
          obtain ⟨start, stop, hchild⟩ := checkChildren_sound hchildren hfrom hfalse
          apply ih hm'
          simpa only [remaining_extend] using hchild

private def checkPrefix (pre flags certs : List Nat) : Bool :=
  (replay 3 pre (remaining pre) (flags, certs)).isSome

private theorem checkedPrefix_sound {pre all flags certs : List Nat}
    (hc : checkPrefix pre flags certs = true) (hm : all ∈ completions 3 pre) :
    PaintCertificate all.tail := by
  obtain ⟨output, h⟩ := Option.isSome_iff_exists.mp hc
  exact replay_sound hm h


private def fastRoots : Nat → List Nat → List Nat → List (List Nat)
  | 0, pre, _ => [pre]
  | m + 1, pre, candidates =>
    (nextFrom pre candidates).flatMap fun b =>
      let p := pre ++ [b]
      if smaller p then [] else fastRoots m p (candidates.filter (compatible b))

private theorem fastRoots_eq (n : Nat) (pre : List Nat) :
    fastRoots n pre (remaining pre) = roots n pre := by
  induction n generalizing pre with
  | zero => rfl
  | succ n ih =>
    simp only [fastRoots, roots, nextFrom_eq, remaining_extend, ih]

private structure Shard where
  blocks : List Nat
  covered : ∀ all ∈ completions 3 blocks, PaintCertificate all.tail

private def c000_f : List Nat := [48043, 2757, 44275, 4083, 64, 384, 0, 0, 524287, 7002, 8191, 2047, 2047, 1023, 192160, 32759, 32743, 4081, 4065, 4033, 960, 1920, 1792, 3, 0, 0, 0, 0, 65511, 1020, 1020, 1020, 23456, 2033, 2017, 1985, 960, 896, 768, 0, 0, 0, 0, 8161, 496, 1760, 1985, 448, 896, 256, 1, 0, 0, 7553, 64, 64, 896, 0, 0, 0, 640, 384, 0, 3840, 768, 1, 0, 0, 1, 0, 0, 0, 0]
private def c000_k : List Nat := [
    0x191d38270e94145b500, 0x5794783cad10a29b300, 0x578c7866ad80a29b840, 0x5789786713a0a899b00, 0x2783c8ca0a6ac640,
    0x17847a908c68d8c0, 0x1783d2c409655700, 0x630695660aa99940, 0x1785cd4a0a6ac2c0, 0x11e34e0cd81145b940,
    0x14e18d09c30145b500, 0x27917847ac21168d8c0, 0x5794783d6b10a459500, 0x5791783d2d80a45b500, 0x634394cc0a45b500,
    0x378696c0ca4c9500, 0x378da2e70a459500, 0x2785cea10a2d3b00, 0x178dac5d0a4cb500, 0x178bb0694a45b500,
    0x5e28e0e1a2168aac0, 0x14e18d11a4c12a42c0, 0x285e306952cc1a99940, 0x6346b1bc0a8cab00, 0x579178d8989a94cb880,
    0x1586ae0a0a714ac8, 0x5e34e11ca114cb940, 0x15e4de34e114ac129a940, 0x11d54e18d05c4a029b300, 0x5794783cad22149b300,
    0x178689ca0948bb00, 0x478676a10a6c9500, 0x378696260a255700, 0x6545cf210a6d1b00, 0x178b88694949bb00,
    0x5d4ce18d1114cbb00, 0x15610d0d680949bb00, 0x14e18d0e284149b300, 0x489e34272c38145b500, 0x48de343962c0a689700,
    0x53844f4a094e3440, 0x1783d6a10a29b300, 0x3784d6a0ca8898c0, 0x378696a60a859880, 0x3784c9ca094a3a40,
    0x178676a80a29b940, 0x1785c9d80c4ab300, 0x178b94654a664680, 0x11b58c13115145b940, 0x11b58d150d0949bb00,
    0x5e34e098a6151b540, 0x14e18d09c84145b500, 0x5793784cad8194898c0, 0x53828f4a094cb500, 0x648677110a6cd500,
    0x178696560a252700, 0x53839a3a0a252700, 0x378631ca0a652b00, 0x6505d160caad1b00, 0x654dcc6b0a6d2300,
    0x1782d2ca0b45b500, 0x9e30e0dca11509ac0, 0x9e18c115a194898c0, 0x14e18d11a7014898c0, 0x578b78652d8c1459500,
    0x5384474a0b4e3440, 0x3784d690ca88a8c0, 0x178675580a25b880, 0x4783d6b10a29a300, 0x47817ad10a68a700,
    0x630697560a29a940, 0x4385c9d80d4b3300, 0x558e746b0a6a2640, 0x9e34c135611459940, 0x9e3560a8b19459500,
    0x14e18d0d48c1459500, 0x285e346b168c1499b00, 0x378650ca0b52b440, 0x6545cf110a6cab00, 0x1784d6c60a25a940,
    0x2785cd510a6c9b00, 0x630697560a25a940, 0x3786854a0b4a3a40, 0x6346b1e80a6cab00, 0x17847ad80a662740,
    0x5e18d162819499b00, 0x5e18d15a621499b00, 0x538445e9414e3440, 0x4cad0c988a8c0, 0x4ced08b8898c0,
    0x2c5ca0a6d4a40, 0x695660d499940, 0x56a6a0a70c680, 0x10e0cca1151ba40, 0xce10ca114e3a40,
    0x18d08ba214e3440, 0x18d08c7014cb500, 0x3784cad21988a8c0, 0x4783d6a10a651700, 0x278631ca0a46b500,
    0x1783d2ca0a45b500, 0x3962c0a25b500, 0x69650ca4c9500, 0x696260a255700, 0x62e4a0a4eb440,
    0x5cf210a6d1b00, 0x58c694a4cb500, 0x3d2ca0a45b500, 0x8e0d9a2188aac0, 0x156150ae12a22c0,
    0x18b11d21188d8c0, 0x18d11a64188a8c0, 0x178652cac1252700, 0x278675d80a4898c0, 0x5381734a0a49b300,
    0x654d786b0a49b300, 0x4d6a0ca8898c0, 0x696a60a859880, 0x4c9ca094a3a40, 0x4d6c60a499940,
    0x5c9d80c4ab300, 0x474558a85b880, 0x960e3161252740, 0x18b0e5811255700, 0x14e0d0361712640,
    0x18d0d48c1252700, 0x2784ceba118898c0, 0x358597580a45b500, 0x39a3a0a252700, 0x1ced10a4cb500,
    0x5d160caad1b00, 0x5cc6b0a6d2300, 0x2d2ca0b45b500, 0x1560dd0a1889ac0, 0x18d11d6118898c0,
    0x18d11a7014898c0, 0x278672d881651700, 0x178d70694a49b300, 0x1734a0a49b300, 0x697560a499940,
    0x5d1d80a4ab300, 0x6946aca89a840, 0x14e0ec421651740, 0x18d0e5811651700, 0x18d0d48c1252700,
    0x3784c539414a3a40, 0x178299c14a2e3540, 0x695660d499940, 0x5c9ca0a6ec280, 0x29aba0a664540,
    0x4e11ca114e3a40, 0x8e10ca194a3a40, 0x18d05c50149b300, 0x6306956ac1499940, 0x6ae460aacab00,
    0x39ad60a85a940, 0x18c12aa19499940, 0x18c11da1129b940, 0x1785d13b014ab300, 0x3ba0a0a72c650,
    0x10e15d8114eb300, 0x10e1558194ab300, 0x14e15a16149b300, 0x17827a594145b500, 0x10e0ad10145b560,
    0x14e0a0b0155b588, 0x10d142d0149bb08, 0x5e30e09b941312ac0, 0x5584343611314ac0, 0x5584342419314ac0,
    0x9e29615ba21312ac0, 0x5e35606c15a3142c0, 0x5e18c111b432528c0, 0x14e18d1132e02528c0, 0x5794783d5d421451700,
    0x3786b5980a69a840, 0x4786aab10a689700, 0x4783d5d10a28a700, 0x6545cb310a699b00, 0x64cdc2e5094d3b00,
    0x178da3570a69a840, 0x9e356142b19459500, 0x14e18d0e3881451700, 0x489e5442ec4314d3840, 0x27868d4a0946b500,
    0x3782d5d10a689700, 0x478b431b0a29bb00, 0x17857aa10b4d1b00, 0x654d506aca70cc80, 0x2583b3580a35b500,
    0x9e35606a119453b00, 0x14e18d10b8814d3840, 0x5791783d2d88145b500, 0x178ca3564a6a4740, 0x378696c40b4c9500,
    0x278da3570a659880, 0x2783d2d80a29b300, 0x1785d2c60a699b00, 0x178db06aca70c680, 0xd630e14550145b560,
    0x10e05401da814d3d08, 0x634395438145b500, 0x6aea10b4c9500, 0x6523a0969aa40, 0x699aa0a699b00,
    0x562e5094d3b00, 0x10e062a19453b00, 0x1560c55094d3b00, 0x18d0e284145b500, 0x378696c4194c9500,
    0x178c61e94a2d2b00, 0x318bb0a2d2b00, 0x675510a2cb500, 0x6b9310a711740, 0x4a358ca712340,
    0x696c60a652700, 0x18d12a8194c9500, 0x18d11b8814c9500, 0x378696c4c1451700, 0x54cec32b0a4cbb00,
    0x3d5d10a28a700, 0x6aab80a699940, 0x5c2e5094d3b00, 0x5a3570a69a840, 0x18d12b811651700,
    0x18d0e3881451700, 0x37862a474169aa40, 0x1785d2c0ca4d1b00, 0x5d2c0ca4d1b00, 0x5ac5d0a4cb500,
    0x3d2d80a45b500, 0x10e063a1171aa40, 0x18d0a38c13122c0, 0x1785d2c4194d1b00, 0xb23a0a71ad48,
    0x4d6560a65a940, 0x18901d5014d3b08, 0x18c1654194d1b00, 0x178dac5ca14cb500, 0x58c5d0a2d3b00,
    0x4e1a85014d3b08, 0xce160b114cbb00, 0x1782d2d8c1652700, 0x18d118981712748, 0x96128b19a52700,
    0x9e28e0e334428aac0, 0x5e35615035c2a22c0, 0x5e18b11d84228d8c0, 0x14e18d11a8c828a8c0, 0x5791784ced7014528c0,
    0x278ca3394a659880, 0x2781d2d80a69b300, 0x6505d33a0a699b00, 0x178d946b0a69b300, 0x1562ce12c0c1452b18,
    0x65447626314518c0, 0x636a80a65b880, 0x689ca0a699b00, 0x563474c4d2300, 0x10e0d4a19451b00,
    0x18d11c4c14518c0, 0x47862ed7014528c0, 0x6306533a0a699b00, 0x5d320cd4d1b00, 0x5545d0a69b300,
    0x2d2d80a65b500, 0x10e0dca094d2b00, 0x18d10b8c14528c0, 0x6505d32a194d1b00, 0x97380a71ad48,
    0x3d6560a85a940, 0x18c1654194d1b00, 0x178d746ae14d2300, 0x5946b0a65b500, 0x4e12c0c14d2b08,
    0x14e1587614d2300, 0x178d946b19452700, 0x14e1250c1512748, 0x9e3560eb814289ac0, 0x5583344614289ac0,
    0xde18d11d8c22898c0, 0x14e18d1138d02898c0, 0x37897868acac1499940, 0x1786ae580a6cab00, 0x6306952cc1a99940,
    0x6ae580a6cab00, 0x178689d9414cb880, 0x6ae0a0a714ac8, 0x8e158b014eb2a0, 0xce1551014cbaa0,
    0xde24e1147432aa840, 0x9e28e10c7432aa840, 0x14e18d0547183122c0, 0x1786ae58c14cab00, 0x5da694a653b00,
    0x18d1ab7a14cab00, 0x5e18c12a543299940, 0x178d728d6145b500, 0x10e158b014eb508, 0x14e1a0b0151b548,
    0x15624e1158182a2ac8, 0x33812c4a102a4ac8, 0x15224e1351182a2ac8, 0x5e28e12d12b28a8c0, 0x378b584341702a51700]
private def c001_f : List Nat := [131071, 4681, 93877, 1873, 320, 0, 0, 2765, 65533, 8167, 4002, 448, 256, 1, 0, 1048573, 24020, 7002, 2047, 2047, 1023, 131071, 32759, 32743, 4081, 4065, 4033, 960, 1920, 1792, 3, 0, 0, 0, 0, 262127, 5848, 2046, 2046, 2046, 32759, 32743, 4081, 4065, 4033, 960, 1920, 1792, 3, 0, 0, 0, 0, 65511, 1020, 1020, 1020, 32743, 2033, 2017, 1985, 960, 896, 768, 0, 0, 0, 0, 65479, 1016, 1016, 1016, 2033, 2017, 1985, 960, 896, 768, 0, 0, 0, 0, 8161, 496, 2017, 1985, 448, 896, 256, 1, 0, 0, 8129, 480, 1985, 448, 384, 768, 1, 0, 0, 8065, 192, 192, 896, 768, 0, 0, 0, 1920, 384, 256, 0, 0, 3840, 768, 1, 0, 0, 3584, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c001_k : List Nat := [
    0x578978675494129b280, 0x485c383774a0a4c9500, 0x4792784ced10a4c94c0, 0x2789785d6560a519500, 0x4383774a0a4c9500,
    0x2784ced10a4c94c0, 0x278695aa0a2e42c0, 0x1785d6560a519500, 0x17868d5a0a4e42c0, 0x5e3560ed11129b300,
    0x5e18d16a81929c280, 0x14e18d11c50129b280, 0x5794784ced4214c94c0, 0x4791784ceaa0a2e44c0, 0x358458b14a2a4740,
    0x1785d6b10a652700, 0x1785d5580b89b840, 0x9e18c1254195494c0, 0x15614b10ba814644c0, 0x3789786b654c1519500,
    0x1786b6560a70a700, 0x5e18c16541945d500, 0x11e4de3560ed22229b300, 0x11d54e18d11c50829b280, 0x378a783cac94129b280,
    0x3789786764a0a4c94c0, 0x3789784d2d60a45c440, 0x578b783ca4a0a45ba40, 0x5789786763a0a519500, 0x1786764a0a4c94c0,
    0x4784ce910a4cd4c0, 0x2782d2d609312700, 0x3783ca4a0a45ba40, 0x478665ca0a4ec440, 0x1786763a0a519500,
    0x5386b9ca0a4cc4c0, 0x278459da0a2e44c0, 0x9d54e0f511129b300, 0x9e18d0e542129b340, 0x14e18d0d450129b300,
    0x5794784cea2214cd4c0, 0x191c384b9aa0a654640, 0x191e4c9c86b0a68bb00, 0x379178ba84d4a89b840, 0x3385baa80a663440,
    0x5383994a0945b500, 0x2386ced8094ca8c0, 0x1785d1a14a711700, 0x64cdc86b0a6ab300, 0x3783cad80c29b880,
    0x5e10913541954c4c0, 0x14e18d1194c14644c0, 0x378a782d29ac1312700, 0x585b38597580a68b880, 0x3783d5580a45b840,
    0x6346b6660a899880, 0x23869ad80b4ca8c0, 0x278b94694a29b880, 0x5e18d0a5621652640, 0x14e18d09c2c1312700,
    0x5789786762741519500, 0x5386ba3a0a70a700, 0x6543bacc0a89b840, 0x15618b19d421559500, 0x385a38699db014ca8c0,
    0x11628e19d8294ca8c0, 0xde49d54e0f1a2229b300, 0x275538634322229b300, 0xdd54e18d0d446029b300, 0x37897864ec9414c94c0,
    0x1784ced10a2d22c0, 0x37847aa10a2d52c0, 0x2782d5ca094cc4c0, 0x1783d63a0a312700, 0x1786715a0a70a700,
    0x5e34e09ca214c94c0, 0x5e34e11ca114c98c0, 0x5e18d15d4214c98c0, 0x14e18d0d47014c9500, 0x27897868ea94145b840,
    0x178672d80a689680, 0x27847ab10a29d280, 0x27868ed40a85b840, 0x6345cee80a29b880, 0x1586705a0a6a4688,
    0x5e34e0ed81145b840, 0x5e18d0e2a2145b440, 0x14e18d0a350145b840, 0x578a78695a9414c98c0, 0x64847a910aace4c0,
    0x1784ced10a2d22c0, 0x1784d2d60a852640, 0x35842b314a2a4740, 0x238466ea0a6a4640, 0x178599c14a2d28c0,
    0x5386ba3a0a712300, 0x278459da094e44c0, 0x15634911dc114e42c0, 0x9e18d111a194644c0, 0x14e18d1147014c94c0,
    0x578a7868ea94145b840, 0x1783d2b80aa89680, 0x1786564a0b2d22c0, 0x1783d2d40a85b840, 0x4786763a0a29c280,
    0x378650ba0a6a4a40, 0x1785d2d60a899880, 0x3786a9ca094ec4c0, 0x1586705a0a6a4688, 0x9e34e15d81145b840,
    0x9e18d15581945c440, 0x14e18d11390145b440, 0x3789785cacac1519500, 0x65457ae10a689700, 0x1785d5d80a2e22c0,
    0x6346b2e60a85a840, 0x278695ca0a2e22c0, 0x2785d2d60a85a840, 0x278650da0b4e4440, 0x5386af4a0a70a700,
    0x5584ceea0a6a4640, 0x5e18c154a1945d500, 0x5e18d153a2145b500, 0x17866ac941689680, 0x178672d80a652640,
    0x2783d2b80aa52640, 0x53818d6a0a4e42c0, 0x178399da0a8d2840, 0x4ced10a2d22c0, 0x672d80a652640,
    0x47aa10a2d52c0, 0x3d2a80a655640, 0x6853a0a4e4a40, 0x3d63a0a312700, 0x689da0a4e42c0,
    0x299da094e44c0, 0x14e0f5111689700, 0x1560ed111689700, 0x1161511592a4680, 0x18d0e2a096a4680,
    0x18d09c501689700, 0x178655c9412d22c0, 0x27847ad10a45b440, 0x3783c54a0a51ba40, 0x45867a5a0a51b440,
    0x6764a0a45b440, 0x4cea10a2d52c0, 0x4d2a60a855640, 0x4c53a0a4e4a40, 0x599a14a8d18c0,
    0x6715a0a51b300, 0x459da094e44c0, 0x14e11ca112e22c0, 0x18d16b4212e22c0, 0x18d1558193122c0,
    0x18d1147012d22c0, 0x1784ca5ac1852640, 0x2783ced80a689880, 0x53832a6a0a51b300, 0x1783ca5a0a51b300,
    0x47ab10a29d280, 0x68ed40a85b840, 0x652ba094e4440, 0x5cee80a29b880, 0x6ab4a0b4cc4c0,
    0x68c5a0a89b888, 0x14e0ad621852640, 0x18d11ca11654640, 0x18d11aa21652640, 0x18d113881654640,
    0x478479562129d280, 0x178439da0a4e44c0, 0x42b314a2a4740, 0x665ca0a4ec440, 0x95ea0a8d28c8,
    0x6b9ca0a4cc4c0, 0x659da0c4e4440, 0x15612b099364280, 0x10b11ea1135c280, 0x18d11c501689680,
    0x37866a5b01652640, 0x178651da0a4e42c0, 0x22de14a4e4340, 0x5d2d60a899880, 0x6a9ca094ec4c0,
    0x68c5a0a89b888, 0x14e155621852640, 0x18d09ca21652640, 0x18d11a901652640, 0x278650d7414e4440,
    0x178652ba0a2e44c0, 0x64eca0a711700, 0x5cd580a70d680, 0x64e6a0a715640, 0x4e1a3a114e4a40,
    0xce119a114e4a40, 0x18d10a7014cc4c0, 0x1785ceca81711700, 0x5d2ba0a4e42c0, 0x58eea0a89b840,
    0x18d15d811711700, 0x18d15aa21652700, 0x5386ab39414cc4c0, 0x5ce500a715708, 0x14e163a114e42c0,
    0x14e12ba114e42c0, 0x4d1027414e44c8, 0x3586533b414e4440, 0xd6113a294e4440, 0x156115a194e4440,
    0x18d1107414e44c8, 0x5e30e11a94129ba80, 0x538634481a29c340, 0x538634322229b300, 0x9e34e0e294129b880,
    0x5e18d14d50329c280, 0x5e18d14ba8429b300, 0x14e18d10b8a029b280, 0x278978672bb01452640, 0x2784d6c0c94528c0,
    0x278696560a299880, 0x1786963a0a699880, 0x5386ba580b4d22c0, 0x9e34e169621512640, 0x5e356128b19452640,
    0x15614c0ccac1452700, 0x478a783d2d701452640, 0x2784d650c94528c0, 0x478676980a29b880, 0x378694d80a69b280,
    0x47857a314a28c680, 0x6284d74a0a65b880, 0x1786b6580b4d22c0, 0x178a746b0aa9b840, 0x9e34e16c621452640,
    0x9e18c065a19452700, 0x14e18d0e48c1452640, 0x378a78686b9414d2840, 0x2784ced1094d22c0, 0x278672b809552640,
    0x2384374a0a65b880, 0x478a6c694a2d1940, 0x2783d63a09512700, 0x1786a9ca0a70ba80, 0x5582daba0a8e4440,
    0x9e24e12ca194d2840, 0x9e34e10ca194d2840, 0x14e18d0635014ca8c0, 0x385d584dabb014d2840, 0x6504cae20b5622c0,
    0x178c54694a65b840, 0x65045a940b5662c0, 0x558e546b0a65b840, 0x5581daba0a8e4280, 0x5584dad80a65b880,
    0x2586b60a0a71b310, 0x9c58d06e8194d2940, 0x5e35612d8194d2840, 0x5e3560eb1614d2840, 0x2784ced2214d22c0,
    0x4783d5a10a351700, 0x53842b4a0a69b840, 0x558ea86b0a69b840, 0x696a80a65b440, 0x694a0ca715300,
    0x696260a855640, 0x62a4a0a69ba40, 0x5d1314a719500, 0x58c558a70b500, 0x6d5580c69b840,
    0x1561690e15122c0, 0x1561183614d22c0, 0x18d11d2114e42c0, 0x18d1238414d22c0, 0x178672bb01452640,
    0x478676a80a4c98c0, 0x1384574a0a69b840, 0x1785d6580a69b280, 0x474a18a4e52c0, 0x676a80a45b840,
    0x6954a0969b840, 0x6963a0a699880, 0x6ba580b4d22c0, 0x454694a69b840, 0x14e169621512640,
    0x18d0e5611854640, 0x14e150ae1852640, 0x14c0ccac1452700, 0x37847a94214d52c0, 0x1784ced80a2d28c0,
    0x343394a299940, 0x5ce214a2cc4c0, 0x599414a65b500, 0x5d06aca712300, 0x45ad80a69b840,
    0x15614c0e15522c0, 0x18d11d2214d22c0, 0x18d1138814c98c0, 0x2783d2d701452640, 0x17868eca0a4ca8c0,
    0x57a314a28c680, 0x4d74a0a65b880, 0x6b6580b4d22c0, 0x2746b0aa9b840, 0x14e16c621452640,
    0x18d0e5621452640, 0x18d0e48c1452640, 0x278686a94169b840, 0x1786b6560a511700, 0x3d63a09512700,
    0x6aa3a0a8cca80, 0x2daba0a8e4440, 0x4e12ca1169b840, 0x14e10ca1169b840, 0x18d06270168b880,
    0x6303d66741452700, 0x51a6a0a71b310, 0x47ad80aa9b840, 0x18a165a19511700, 0x18d0ed621452700,
    0x1786b5cb014d22c0, 0x6b58a0a8e44c8, 0x14e15d8214d22c0, 0x14e1658194d2300, 0x4d023b014d28c8,
    0x5584daab0169b840, 0x1160ed811a9b840, 0x15612d81169b840, 0x1560aa16169b840, 0x15634c1a6ac2289700,
    0x5585304a1a289700, 0x538634360a2a4740, 0x5e34e1658c2289700, 0x5e18d155903289680, 0x9e34e1621592a4680,
    0x14e18d0e4518289680, 0x57947847ad42145b440, 0x1782d6b80a65a840, 0x650494b18a69d280, 0x47847ad10a29b280,
    0x1785d6b80a699880, 0x648d785d0d49b300, 0x178d746b0a29b880, 0x9e356060559519500, 0x14e18d11c88145b440,
    0x48dd38385694149b840, 0x47866ad80949b840, 0x45854f414a6c9880, 0x45856b414a25b880, 0x628595cc0d4d18c0,
    0x178689da0a6e4280, 0x258699da0a6e4440, 0x9c48e07415948b940, 0x14e18d0e150149b840, 0x479178d750d6149b840,
    0x258682d60a664650, 0x65049a940b5562c0, 0x278d746b0a25b880, 0x27859aba0a2e4280, 0x17859ac60a65d880,
    0x178d958d4a6e4280, 0x5628e0e8b0149b948, 0x5618d0c4a8151b508, 0x178672d50145b440, 0x278696b80a689680,
    0x278695ca0a28b880, 0x654d986aca6a4280, 0x4d4a10b4d52c0, 0x2d7280a65d840, 0x66a4a0949ba40,
    0x5d6b80a699880, 0x5685d0d49b300, 0x354694a89b840, 0x14e16a819453840, 0x18d0e540951b500,
    0x14e158b1145b840, 0x18d11c88145b440, 0x4784ce94214d52c0, 0x1784ceaa0a2e44c0, 0x57a314a2528c0,
    0x4ced10a2d22c0, 0x5d5310a65d500, 0x5ac5d0a6d2300, 0x5d5580b89b840, 0x10a1352195542c0,
    0x18d1238814c94c0, 0x3784d2c4c1455640, 0x178d746b0a49b300, 0x47ad10a29b280, 0x5d6b80a699880,
    0x5745d0a49b300, 0x5746b0a29b880, 0x18a125819455640, 0x18d09c701252700, 0x478665494149ba40,
    0x178599c14a4d18c0, 0x599c14a4d18c0, 0x6a9ca0a6cca80, 0x59aba0a4e4440, 0x8e18ca194ab840,
    0x18d0e270128b880, 0x178599c4294d18c0, 0x51a3a0a72a708, 0x57ad80a89b840, 0x1891035414e44c8,
    0x18a1638294d18c0, 0x178d750ba149b300, 0x68e8a0aae44c8, 0x8d1668194ab300, 0x8e15d16149b300,
    0x17857aab0189b840, 0x1160eca1129b940, 0x1560ea16149b840, 0x5e34e1199422e22c0, 0x5e3560a306c2d22c0,
    0x5e18d1558433122c0, 0x14e18d1147082d22c0, 0x478a783cebb01489880, 0x378696c60a652840, 0x47866ed80a2d2840,
    0x1785d6b80a6528c0, 0x1786b6580a6d22c0, 0x258e94694b49b840, 0x9e34e158b19489880, 0x14e18d0e3701489880,
    0x18d93868b39414ab840, 0x478b4c694a253940, 0x37815ad80a6d18c0, 0x2785ced80949b880, 0x2386af4a0a6cca80,
    0x1586505a0a6e44c8, 0x9e34e064a1948b880, 0x14e18d0cc70148b880, 0x2789786aecb0149b280, 0x2786b6580a6c94c0,
    0x37868aa80b45d840, 0x2784d63a0a2d4a40, 0x63468ee80a6d1940, 0x1586b28a0a6e44c8, 0x5e34e1658194a3280,
    0x9e04d023b0149b888, 0x27847a962149d280, 0x178b94694a49b840, 0x163394a499940, 0x66ed80a2d2840,
    0x5d6b80a6528c0, 0x6b6580a6d22c0, 0x394694a49b840, 0x18d11d2194a4280, 0x18d11c8c1489680,
    0x27868ed88145b840, 0x17868ed80a29b880, 0x64ed80a29b840, 0x39b3a0a6a1a80, 0x64ed80a89b300,
    0x6506aca6a4a40, 0x18d0e581145b840, 0x18d0a388145b840, 0x27868ea94129b840, 0x1786aed80a45b880,
    0x5ced80949b880, 0x4d63a0a4cca80, 0x6505a0a6e44c8, 0x14e0e4a1129b840, 0x18d0cc70148b880,
    0x1785ced50145b880, 0x6b2c60a74a8c0, 0x6b0560a6a4ac8, 0x18a16581945d880, 0x149143b0149b888,
    0x1786aecb0149b280, 0x6b28a0a6e44c8, 0x14e0ed81189b300, 0x4d023b0149b888, 0x178b8a8d2949b840,
    0x14e0e8b0149b888, 0x960ed16149b840, 0x9e34e0ad2c4312640, 0x5e18d11cac2254640, 0x5e34e16215c252640,
    0x14e18d11a918252640, 0x379178b8a8d2949b840, 0x278d546b0a65b840, 0x278c2e8d4a6e4280, 0x17859ad80a65b880,
    0x654caf0d4a6e4280, 0x5628d12e0c14a4748, 0x478695c741452840, 0x1785d6580a69b280, 0x6464a0a69ba40,
    0x6974a0a65b880, 0x5d6580b4d22c0, 0x3d46b0a29b880, 0x14e16b819452840, 0x18d11c8c1452640,
    0x478b298d2948b940, 0x1785cad80a65b880, 0x95ea0c4d28c8, 0x4ab0d4a6e4280, 0x55aba0a8e4440,
    0x14e15d8094d28c0, 0x18d0ca70148b940, 0x6240d5eb014d28c8, 0x513380a6ad708, 0x59ad80a69b840,
    0x14902bb014d28c8, 0x1786aecb014d22c0, 0x6ae8a0a8e44c8, 0x4e11a1414e44c8, 0x14c1439414d22e0,
    0x17859aab0169b840, 0x11616d81169b840, 0x9e356129613364280, 0x53863442132e4280, 0xde10b11ea4235c280,
    0x14e18d11c518289680, 0x5789785cecb0149b280, 0x278674ca0a6d4a40, 0x178696d80a6d18c0, 0x178d728d4a6e4440,
    0xd634e1650c14a4298, 0x47864cc94149ba40, 0x178656d80a6d18c0, 0x57ad80b499880, 0x4d53a0a8cca80,
    0x6505a0a6e44c8, 0x14e15d80949b880, 0xcd14bb0148b880, 0x17857ad701499880, 0x696d80a6ca8c0,
    0x6b06a0a6a4ac8, 0x18b15da21499880, 0x1785cecb0149b280, 0x5728d4a6e4440, 0x14e15d82149b280,
    0x178d4e8d6149b840, 0x14e15d10149b888, 0x1560d516149b840, 0xde34e1558c4252640, 0x538634281c252640,
    0x9e18d09cac4252640, 0x14e18d11a918252640, 0x47897868d594145b880, 0x1786b1da0a6a42c0, 0x1785735a0a6a4640,
    0x17855acac1511700, 0x5d2b80aaca8c0, 0x58f5a0a89b840, 0x1784d547414cca80, 0x677400a71d508,
    0x8e12ca194cca80, 0x10e12aa194cca80, 0x17855357414e4440, 0x96165a194e4440, 0x156115a194e4440,
    0x9e24e0e594229b840, 0xde34e0e194229b840, 0x14e18d0cc4e028b880, 0x1785d2b9414ca8c0, 0x5d2ed4a6e4440,
    0x5e1747294ca8c0, 0x17858f5b0149b840, 0x5e0eeb6149b840, 0x5e18a155943311700, 0x5e18d15aac4252700,
    0x1586b1d1414e44c8, 0x14e163a014e44c8, 0x56103a294e44c8, 0x5e34e15ab0429b280, 0x538134070229b948,
    0x5e34e0ecb0229b300, 0x9e04d02356029b888, 0x5e31615db0229b840, 0x178d583b6229b840, 0x5e3560e5b0229b840,
    0x5e3560d542c29b840, 0x178d585302943252700, 0x17553863426c4252700]
private def c002_f : List Nat := [16383, 262136, 2047, 1023, 32766, 32748, 16359, 8163, 4065, 4033, 960, 896, 768, 3, 1, 0, 0, 65518, 884, 1022, 510, 32744, 8167, 4067, 2017, 1985, 448, 896, 256, 1, 0, 0, 65484, 1012, 508, 8165, 4066, 2017, 1985, 448, 896, 256, 1, 0, 0, 32709, 1016, 504, 8162, 2017, 1985, 960, 384, 256, 1, 0, 0, 16323, 880, 496, 2017, 1985, 960, 384, 256, 1, 0, 0, 8129, 480, 4033, 448, 384, 768, 1, 0, 0, 8065, 448, 448, 384, 768, 1, 0, 0, 1920, 384, 256, 1, 0, 1792, 256, 1, 0, 1536, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c002_k : List Nat := [
    0x578c78672970149d440, 0x654455c18b4898c0, 0x378695ca094a3440, 0x4784d5910b48d4c0, 0x3783d5580a25b880,
    0x47823ad10a6ca700, 0x1786954a0a6e1680, 0x4383ab580b4ab300, 0x178a94694a6e2640, 0x11e1890e562149d440,
    0x15634c0cdc1151b840, 0x14e18d05c8c1499500, 0x5789786764741499500, 0x17859a214a6c9700, 0x378694ca0b4a3440,
    0x6545d7110a6ca700, 0x2786b6960a91a840, 0x278694ca0a6e2640, 0x4382c54a0b52bc40, 0x1786b2d80a6ca700,
    0x6284d46a0a6e4650, 0x5e18d165819499500, 0x5e18d15d621499500, 0x17847ad6214894c0, 0x634194cc0a6d2700,
    0x654432c18a6d2640, 0x458e94694a6d2640, 0x3374a0a652700, 0x656910a6ca700, 0x696560a252700,
    0x394bc0c49d440, 0x42b4a0a4e3a40, 0x59b414a2d2700, 0x5686b0a6ea300, 0x694694b49b440,
    0x15616c0e14894c0, 0x18d1154198898c0, 0x18d11c8c14894c0, 0x378694b9414a3440, 0x5381534a0a6d1700,
    0x178557510a6d1700, 0x4d2d0c948c4c0, 0x2d2d60c252700, 0x672b80949d440, 0x4c6aa0a6e4640,
    0x6766a0b499500, 0x6b94a0a6cc680, 0x4756a0a664680, 0xce10ca114e3a40, 0x18d0d1a2145b500,
    0x18d0e17014a3440, 0x3784d2d21948c4c0, 0x53819a2a0a6d1700, 0x3381b34a0a4cb500, 0x2783d2ca0a45b500,
    0x39a2a0a25b500, 0x694c60949d500, 0x3374a0a51b440, 0x5d7210a6d1700, 0x5d04d4a4cb500,
    0x397580d49b440, 0x8e170ae12a22c0, 0x18c12521948d4c0, 0x18d11c64148c4c0, 0x2782d2cac1252700,
    0x5383334a0a49b300, 0x654bb86b0a49b300, 0x3d4d80a49b840, 0x3d64a0949b440, 0x6b6a60a919880,
    0x3dad80a49b300, 0x394558a85b880, 0x18c0e5611255700, 0x14e098361652700, 0x18d09c8c1252700,
    0x478672970149d440, 0x338297580a4cb940, 0x2334a0a6ca700, 0x6954a0a6e1680, 0x353580a55b300,
    0x274674a91a840, 0x1890e562149d440, 0x14e0cca2149b440, 0x18d05c8c1499500, 0x3783c6c94149b440,
    0x55865ad10a6d1700, 0x6764a0b499500, 0x4cb5a0a6e4280, 0x44f5a0a6e4440, 0x18d14d6214a3440,
    0x4e0f4a1151ba40, 0x18d0ca90149b300, 0x1786764741499500, 0x6b2d80a6ca700, 0x3d46a0a91b850,
    0x18d165819499500, 0x18d15d621499500, 0x4383cb5b0149b300, 0x4ba8a0a6e4650, 0xce164a114eb300,
    0x14e0ea16149b300, 0x458bd28d2949b440, 0x18d1a0b0149b508, 0x10e0ed10149b460, 0x9e18d15d8c22542c0,
    0x55842c3a0a314ac0, 0x5584341a1a3142c0, 0x5d54c0b6a193128c0, 0x5585302a193128c0, 0x9e18c0a1b432528c0,
    0x14e18d0a39182522c0, 0x389e3419599814d2700, 0x2786acd1094d2700, 0x258599c14a2ca700, 0x6240b16a0a71b888,
    0x278d81e9494d2700, 0x9e34e0cca214d2640, 0x14e18d0633014d2700, 0x389e54432b8314d2640, 0x2384374a0a65b880,
    0x478655d1094ca700, 0x278694c60d452700, 0x4782d5d10a2d1700, 0x278599c1494d2700, 0x178d546b0a71b280,
    0x3782d2d80a65b500, 0x9e35615d1094d2700, 0x14e18d10c7014d2640, 0x385d58eb03d614d2640, 0x4581af580a74b880,
    0x478655d20c4ca700, 0x378da3530a69b840, 0x278ba2674a319880, 0x3781d2d80a69b300, 0x52451a6a0a71b888,
    0x178d945d0a69b300, 0x5634e11c1414d2708, 0x17863639414d2640, 0x6240aa6a0a71b888, 0x655d1094ca700,
    0x694d60c452700, 0x3953c0989d440, 0x63a4a0a69ba40, 0x599c1494d2700, 0x5545d0a69b300,
    0x2b9d80ad53840, 0x14e19d1094d2700, 0x11514e6114e4640, 0x18d10a7014e2640, 0x478655d2214ca700,
    0x4786aea10a2d1700, 0x64cea16b0a2cb500, 0x378696c40a65b500, 0x4c62a0a65b500, 0x4a8cc0969b500,
    0x4794a0968b500, 0x6b2a0ca711940, 0x462654a713340, 0x583570b552640, 0x18c12b2114cd700,
    0x18d1138414ca700, 0x278694cac1452700, 0x5381994a0a69b300, 0x178c83454a75b280, 0x6a8d80a69b840,
    0x163294a68b940, 0xb32a0a71b888, 0x5a358cc4d2300, 0x5a3550a65b880, 0x14e1452e1452700,
    0x18d0e18c1452700, 0x630395178189d440, 0x178d81e94a4ca700, 0x199ca0a4ca700, 0xad6a0a8e4688,
    0x58358cd4d2300, 0x3a2674a51a840, 0x14e08ca2169b440, 0x18d0e28c1299500, 0x53818f294168b500,
    0x178599c14a4d1700, 0x599c1494d2700, 0x5d45d0a4d3300, 0x2d2d80a65b500, 0x14e0d3a098a44c0,
    0x18d06350168b500, 0x178599c4294d1700, 0xba560a71a948, 0x51a6a0a71b850, 0x18a1638294d1700,
    0x178d946b194d2300, 0x5946b0a65b500, 0x4e15d1014d2708, 0x14e1487614d2700, 0x558eb03d614d2640,
    0x14e11c1414d2708, 0x5e35615581c2894c0, 0x538634281c2894c0, 0x5e18d1158832898c0, 0x14e18d11c5182894c0,
    0x389d3815339414d1700, 0x64c4d5610b28d4c0, 0x478a2c694a6ca940, 0x628695ea0a8e1680, 0x17838ad80b4a3380,
    0x178a744d4a71a840, 0x15634911dc114e4640, 0x14e18d0547014d1700, 0x2791785573a214d1700, 0x1785b9d10a2ca700,
    0x6346b6660a31a840, 0x278695ca0a2e2640, 0x2384c64a0b4abc40, 0x6306ae6a0a6cab00, 0x65457acc0a71a840,
    0x9e1491027414e4688, 0x1784d2aa1928c4c0, 0x538199ca0a4d1700, 0x178bac4d4a513840, 0x39b2a0a25b500,
    0x695460929d500, 0x63a4a0a4d3a40, 0x5b9d10a4d1700, 0x5d45d0a4d3300, 0x6b9d80a553840,
    0x18c12541928d4c0, 0x18d11c4c128c4c0, 0x2782d29ac1852700, 0x4383b7580a49b300, 0x3d5580a29b840,
    0x3d54a0951b840, 0x6b6660a519880, 0x69ad80a4e3280, 0x394694a49b840, 0x14e0a8ae1252700,
    0x18d09c2c1852700, 0x478672a70129d440, 0x33869ad80a4cb880, 0x2333a0a8ca700, 0x695ca0a4e1680,
    0x69ad80a4e3280, 0x2744d4a71a840, 0x14e0d4a2129b440, 0x18d05c501699500, 0x2783c6a94151b840,
    0x1786563a0a8d1700, 0x6762a0b899500, 0x66b5a0a71c280, 0x6574a0a75c440, 0x4e1b4a114eb840,
    0x18d0cc50151b280, 0x6306762d41699500, 0x6ba3a0a8ca700, 0x3d44c0ab1b850, 0x18d15d421699500,
    0x3386995b014e3280, 0x4d58a0a7644c8, 0x14e0d582155b280, 0x4d0c2b0151b888, 0x4586573b01553840,
    0x18d0ee81145b940, 0x5d54e0b3a212d2700, 0x53863426212d2700, 0x9e34e0a915c252700, 0x14e18d0ac2e02d2640,
    0x391d38199c5414d1700, 0x478a18b94a65a940, 0x538299ca0a2ca700, 0x1786b13a0a719880, 0x64cda2c58c4d3300,
    0x178aa2674a71a840, 0x11d4ce1855094d3b00, 0x14e18d0638814d1700, 0x5793783d2d88145b500, 0x278ca3174a664680,
    0x2789a2674a719880, 0x3783d2d80a29b300, 0x5506d33a0a699b00, 0x650db8674a71c280, 0x560cc105a814d3d08,
    0x538398c54145b500, 0x650dc3354a71c280, 0x3a8cc0a89b840, 0x363294a28b940, 0x6d5310a699b00,
    0x5c3454c4d3300, 0x3a3550aa5b880, 0xce1855094d3b00, 0x18d0ec21151b840, 0x18d0e188145b500,
    0x37869518c129d500, 0x654dc1ad0a4cd700, 0x299ca0a2ca700, 0x6ad4a0a8e1680, 0x5c2e50d4d3300,
    0x2a2674a71a840, 0x18a12981929d500, 0x18d0e230129b500, 0x53838f294128b500, 0x1785d1c14a4d1700,
    0x5d5e10a4d1700, 0x5d0694a4cb500, 0x3d2d80a45b500, 0x8e198b1928ab00, 0x18d0e350128b500,
    0x6545d5e4214d1700, 0xd6560a71a948, 0x6d6560a71a840, 0xc91855014d3b08, 0x18d16b4214d1700,
    0x64cdd45ca14d3300, 0x6d0694a2d3b00, 0xce168aa14d3300, 0x178ab06ae1752640, 0x18c144ac1752660,
    0xdd48e1a8a5c2a22c0, 0x558234505c2a22c0, 0x5e18c12544328d4c0, 0x14e18d11c4c828c4c0, 0x48dd38333294149b300,
    0x478943394a6d1940, 0x2783d62a0951b880, 0x3382b3580a2d3b00, 0xd604d16e81151b840, 0x14e18d0cc50149b300,
    0x585e4cd9868a94e3280, 0x3783d51a0c49b840, 0x3345974c0a2d3840, 0x6306b33a0a6d1b00, 0x278cb46aca6644c0,
    0x9e04d0c588151b888, 0x3783d51b0149b840, 0x178a83394a6ca940, 0x223394a6ca940, 0x4cd4a0a6e1a80,
    0x583394bc8a8c0, 0x2a33b0a6e2a40, 0x18912a81949d840, 0x18d0e230149b840, 0x478b2c652948b940,
    0x178655ca0a8d1700, 0x6b6560a519880, 0x5974c0a4cb880, 0x3b46b0a45b880, 0x8d12e81929a840,
    0x18d0cb88148b940, 0x1786b654c1519880, 0x6b5d80a8ca700, 0x682b80a762ac8, 0x18d16c419519880,
    0x1490c454151b888, 0x648d98672968a8c0, 0x3b44b8a51b840, 0x8e1608e968a8c0, 0x378bb46aa145b880,
    0x18d128d1145b940, 0x9e18c0e52c2255700, 0x53863450e12d2700, 0x9e34e0a8a5c252700, 0x14e18d09c318252700,
    0x579178ab03d294ca700, 0x43863ad60a70c4c0, 0x1785d63a0a7118c0, 0x278b946b0a653940, 0x11624e09c1414e2748,
    0x53823339414ca700, 0x1786563a0a7118c0, 0x695aa0c4e1680, 0x2b85d0a2d3b00, 0x3546b0a653940,
    0xce070b114cbb00, 0x14e11aa094e4680, 0x18d08c7014ca700, 0x178695a9414e1680, 0x5d5ca0a8ca700,
    0x682b80a762ac8, 0x18a12b8294e1680, 0x648d98672968a8c0, 0x3946b0a663540, 0x4e1131416a44c8,
    0x178a744ce951a840, 0x96128b1955a840, 0x14e0e214151b888, 0x11e1890e54c429d440, 0x558524282329d440,
    0xde34e0d194429b440, 0x14e18d05c518299500, 0x385d5865aba214d1700, 0x1786aeca0a70a8c0, 0x45867aca0a65a940,
    0x1560c90b0b014d3b08, 0x1786762941699500, 0x6b2ba0a8ca700, 0x3d44c0ab1b850, 0x18d165419899500,
    0x33458ae9814cb880, 0x6af0a0a714ac8, 0x8e1b51014cbaa0, 0x37835a5b0145b500, 0x18d190b0151b888,
    0xcd1761014eb460, 0x15608d10dd0329a840, 0x5582304a0b29ab00, 0x11e34e11a7412a44c0, 0x14e18d0cc6a028b500,
    0x1786b2bb014ca700, 0x6ba694a653b00, 0x5e1ac7294ca700, 0x6283d44d4151b850, 0x18a1a894151b850,
    0x5e18d165503299500, 0x17862c3aa5299500, 0x5e18d15d4c4299500, 0x278bb28d6145b500, 0xce1609414eb508,
    0x15624e12aa182a44c8, 0x53813444182a44c8, 0x5e28e16311d28a8c0, 0x9618c1a88e82d2660, 0x15853046022d5708,
    0x5634e0a38282d2708, 0x278d5812c3b04451ac0, 0x9e35604d11c451ac0, 0x278d581344a234518c0, 0x27553863423038522c0]
private def c003_f : List Nat := [16383, 524272, 1459, 511, 16380, 65492, 8179, 8163, 4065, 4033, 448, 896, 1792, 3, 0, 0, 0, 32756, 1022, 65488, 4083, 4067, 2017, 1985, 192, 896, 768, 0, 0, 0, 130964, 1012, 252, 4082, 4066, 2017, 1985, 192, 896, 768, 0, 0, 0, 16354, 1016, 8162, 2017, 1985, 448, 384, 768, 1, 0, 0, 16323, 880, 496, 2017, 1985, 448, 384, 768, 1, 0, 0, 8129, 992, 4033, 448, 384, 768, 1, 0, 0, 8065, 448, 448, 384, 768, 1, 0, 0, 896, 128, 256, 0, 1792, 768, 0, 0, 3584, 3, 0, 0, 3, 0, 0, 0, 0, 0]
private def c003_k : List Nat := [
    0x578c781c9db014e14c0, 0x1782d2b80ba894c0, 0x278672aa094e4640, 0x4782d5d80a2e2340, 0x1785d2a60a959880,
    0x1782774a0a72a640, 0x9e18d0a3a094e44c0, 0x14e18d0627014e14c0, 0x578a7864ec94145b500, 0x17857ad10a689700,
    0x2786529a0b4e4440, 0x178695ba0a2a42c0, 0x2786b2d60a85a840, 0x630595bc0a3622c0, 0x47868e9a0a89b840,
    0x1786ae5a0a70a700, 0x5586735a0a6a4640, 0x5e18d154a19519500, 0x17864e5b014c94c0, 0x17857aca0a712640,
    0x666ca0a712640, 0x4ceb10a3522c0, 0x672d80a652640, 0x47ad10a2d22c0, 0x2734a0929b500,
    0x3d64a0a652700, 0x58d0d4a4e42c0, 0x29aba094e4540, 0x14e15b421b094c0, 0x14e15d4218c94c0,
    0x18d1139014c94c0, 0x27867295414e4640, 0x3386794a0a2ec280, 0x17856a614a711700, 0x655ca0b3122c0,
    0x4ca5609952640, 0x359c14968c540, 0x62f414b29c540, 0x5cec40c751700, 0x5cd580a70d680,
    0x54f580a715640, 0xce0e1a114e4a40, 0x14e119a114e4640, 0x18d1117014cc4c0, 0x1782cd49412ea2c0,
    0x478672980aa9b440, 0x55867aca0a51b440, 0x672980a55b440, 0x4d2a0ca3542c0, 0x1734a0a29b500,
    0x58f214a8d18c0, 0x3d1da0a50b500, 0x45aba094e4540, 0x18d15c4212ea2c0, 0x14c11dc112e22c0,
    0x18d0a35012e22c0, 0x3784ca5ac1852640, 0x4783ced80a689880, 0x4386ab3a0a52b300, 0x3ced80a689880,
    0x68e940a95b840, 0x5cee80a29b880, 0x6b2aa0b4e42c0, 0x28e8b8a89b840, 0x18c11ca11655640,
    0x14e0ad621852640, 0x18d0a3901652640, 0x538351e941689500, 0x17843aba0a4e4540, 0x1734a0a2d2700,
    0x8eea0a8d28c8, 0x6ab4a0a4ec2c0, 0x65aba0c4e4440, 0x18d15581929c280, 0x11615b1518898c0,
    0x18d0d4701689500, 0x53814e694129b500, 0x178651da0a4e42c0, 0x5d2a60a959880, 0x651da0a4e42c0,
    0x2728d4a4e4640, 0x10e06615929c540, 0x14e0e1a1189b840, 0x18d05390129b500, 0x1785cec881751700,
    0x6b1da0a4e42c0, 0x58e8c0a95b850, 0x18d15ca11711700, 0x1786b1d5414e42c0, 0x5ce500a715708,
    0xce12ca114ec2c0, 0x14e12ba114e42c0, 0x55865357414e4440, 0x18d0a31414e44c8, 0x156115a194e4440,
    0x15611da114e4640, 0xde18d14ab0329c280, 0x458234580b29ca80, 0x4584342a0b29c540, 0x11628e19c94129ba80,
    0xde34e0d494129b500, 0x14e18d0e152029b280, 0x279178bb60d614d2640, 0x278439da0a70b880, 0x3784cad80b4622c0,
    0x278d746b0a25b880, 0x37845a980b4a52c0, 0x278bb45d0a2e1680, 0x6244b46a0a71b888, 0x178d8e8d4a6e4280,
    0x5530e1750c1512708, 0x5634e1650c1512708, 0x2783d4c9414d2640, 0x3786b5580a65b880, 0x4ced10b4522c0,
    0x672b809552640, 0x47a910d4d22c0, 0x2d2d80969b440, 0x3d63a0c452700, 0x68d5a0a6e4280,
    0x3574a0aad4640, 0x18c1661494d2700, 0x14e165609512700, 0x18d0e43014d2640, 0x2784ced6214522c0,
    0x2783d5a10a351700, 0x178db06b0a69b440, 0x695580a65b440, 0x674a10a753300, 0x696980a69b440,
    0x5d3414a699500, 0x5ac5d0a68b500, 0x5b06b0a69b440, 0x15616c0e14522c0, 0x18d1238c14522c0,
    0x278672bb01452640, 0x478676b80a4898c0, 0x178cac6b0a6ab280, 0x4d4c0ca4a52c0, 0x676980a49b840,
    0x6966a0a699880, 0x5946b0b4d22c0, 0x5746b0a49b840, 0x14e16c621452640, 0x18d0d4701252700,
    0x27847a9a214d22c0, 0x1783d2d80a2d2700, 0x394cc0a2d2700, 0x599414a65b500, 0x5746b0a6d2300,
    0x2b04d4b89b440, 0x15614d0e15122c0, 0x18d1138c14898c0, 0x3782d2d30169b440, 0x178d8c4d4a4ca8c0,
    0x4d62a0a65b880, 0x58c694a4e22c0, 0x3b45d0a4e2640, 0x14e16981169b840, 0x14c09cac1299500,
    0x2783d63941452700, 0x512ea0a71b310, 0x4b46a0a71b850, 0x178d8e8d614d22c0, 0x6ae0a0a8d4ac8,
    0x4e1341414d28c8, 0x4e12d0c15128c8, 0x178ab60d6169b440, 0x10e0ed101a9b460, 0x14e15510169b888,
    0x5e34e15d6843094c0, 0x5e34e15d8842c94c0, 0x14e18d0a47182894c0, 0x578c7869539414c9880, 0x4784ced10a6522c0,
    0x478695ca0a2d2840, 0x624095ea0a7128c8, 0x238699da0a70a8c0, 0x3586574a0d4d4640, 0x11e30e114a194c9a80,
    0x14e18d11c5014c9680, 0x47917856b5a214d1700, 0x17858f414a2ca8c0, 0x1785ced80a29b840, 0x628095ea0a7098d0,
    0x278696d60a31a840, 0x1786b1da0a6a42c0, 0x17858f5a0a71a840, 0x478655c9416522c0, 0x4586b73a0a513840,
    0x6764a0a29b440, 0x4d290ca5542c0, 0x672d80a29b440, 0x58f414a4d18c0, 0x5728b8a513300,
    0x5574a0b4d4640, 0x14c11dc116622c0, 0x18d1147016522c0, 0x3784ca5ac1454640, 0x17859aba0a50b880,
    0x3ced80a28b880, 0x68ed40a31b840, 0x5ced80a45b880, 0x57aca0a4cc680, 0x68c5a0a51b888,
    0x14e0ad621852640, 0x18d11a8c1454640, 0x62c651db0128e4c0, 0x1785774a0a4d4640, 0x672d80a2d2640,
    0x95ea0a7128c8, 0x4ae0d4a4d42c0, 0x5774a0a4d4640, 0x14b15e81128d8c0, 0x18d1147016894c0,
    0x47864e5b0129b440, 0x178676ca0a4cc680, 0x696d60a519880, 0x676ca0a4cc680, 0x2728b8a8e2640,
    0x14e15d81129b840, 0x14c053941699500, 0x178676ca818d1700, 0x5d2b80a74a8c0, 0x3968c0ab1b850,
    0x178676a9414cc680, 0x5ce500a71d508, 0x10e12aa194cca80, 0x14e15aa214cc680, 0x17856ae9414d4640,
    0xd6165a114e4640, 0xd6155a214d4640, 0xde34e0e194229b840, 0x5e30e1119432ab440, 0x14e18d0e14e028b880,
    0x379178bb60d6149b440, 0x278a943d4a664640, 0x27849a940b5152c0, 0x2789b45d0a6e1680, 0x4585dad60a719880,
    0x13859a8a0a6e4688, 0x5618d0e0a8151b508, 0x15630e0ed10149b460, 0x178672d30149b440, 0x178d945cca6a4280,
    0x4d4a10b4d52c0, 0x2d7180a69d840, 0x6963a0a699880, 0x5745c8c51b300, 0x6746b0a29b880,
    0x1560e8b0949b500, 0x14e16a819453840, 0x18d05c50145b500, 0x2784d294195542c0, 0x558eb06b0a6d2640,
    0x696980a6d2640, 0x599314a719500, 0x5945cca712300, 0x6b06b0b49b440, 0x156160ae14894c0,
    0x18d1238c14894c0, 0x478672d30149b440, 0x350e98654a4cc740, 0x5d7280a759880, 0x570654a51b300,
    0x2b45d0a6e2640, 0x18912581949d440, 0x14c05cac1499500, 0x17858f44294d18c0, 0x51a680a6ea708,
    0x3b46a0a91b850, 0x189128ac14a44c8, 0x178d728b9151b300, 0x4ce0a0aad4ac8, 0x14e165419513300,
    0x178bb60d6149b440, 0x18d0d0b0189b888, 0x14e0e0b0149b548, 0xde3560ac15c2522c0, 0x53863432142e22c0,
    0xdd58c12ea1a2622c0, 0x14e18d1147182522c0, 0x578c783cebb01489880, 0x4783d6980a6d2840, 0x3785d6b80a6528c0,
    0x178692d80a6d22c0, 0x11e18d11d819489880, 0x14e18d0a38c14898c0, 0x579178d8e0d2949b280, 0x278692d80a6c94c0,
    0x37868aa20b51d840, 0x1786b2ca0a6d18c0, 0x178bb28d4a6e4440, 0x5e34e1658194a3280, 0x4783cebb01489880,
    0x178bb46b0a6d2840, 0x3d6980a6d2840, 0x5d6b80a6528c0, 0x692d80a6d22c0, 0x3b46b0949b880,
    0x18d11d819489880, 0x18d0a38c14898c0, 0x27868ed28151b840, 0x178ab04d4a6ca8c0, 0x3d6a80a6e1a80,
    0x58c694c49b280, 0x2d0694a6e2a40, 0x18911da1151b840, 0x18d0638c1499880, 0x2785ced50145b880,
    0x6b2ca0a6ca8c0, 0xd0094a6e2ac8, 0x18d165819499880, 0x178d8e0d2949b280, 0x4d60a0a6d4ac8,
    0x14e1658194a3280, 0x178aae8d6149b840, 0x15611d15151b840, 0x14e0ed10149b888, 0x9e18c11cac2255640,
    0x5386343622254640, 0x9e34e0ad8c4252640, 0x14e18d0a38e0252640, 0x485d58e760d614d2640, 0x278994674a719880,
    0x55869aca0a65b880, 0x13859a8a0a71b888, 0x5618d118b014d28c8, 0xd630e16d1014d2660, 0x478672d3014d2640,
    0x178ab03d4a70a700, 0x2d7380a65a940, 0x6764a094d2740, 0x2745d0aae2640, 0x18d11d8094d28c0,
    0x14e1698194d2840, 0x14c05ca814d1700, 0x6240aeeb014d28c8, 0x513380a6ad708, 0x6946a0a71b850,
    0x189128ac15128c8, 0x17868e5b014d22c0, 0x5ce8a0a8e44c8, 0xce16d1014d22e0, 0x558e560d6169b440,
    0x18d110b0169b888, 0x10e16d10169b460, 0x11e18d113b03289880, 0x4386303a13289b00, 0x11e34e15d7022898c0,
    0x14e18d1147182894c0, 0x579178ab189a94ca8c0, 0x2783d2ca0a653940, 0x178b968d4a713840, 0x5e34e0a4a194ca940,
    0x178696d4c1519880, 0x696d60a70a8c0, 0x6b0560a6a4ac8, 0x18a12da19519880, 0x178d8d0d2989b280,
    0x4d58a0a8d4ac8, 0x8e0e8b016ab2a0, 0x178a768ba14e2640, 0x960ed1614e2640, 0x14a1a61414e4688,
    0xde1890a4b0329d440, 0x558524481329d840, 0x11e34e15d30229b840, 0x15614c053958299500, 0x6345d1d9814ca8c0,
    0x6b35d4a6e4440, 0x6283968d4151b850, 0x18a11d14151b850, 0x5e18c0ed9422d1700, 0x1584d5c1414d4ac8,
    0xce12ca014d4ac8, 0x10e12ba014d4ac8, 0x11628e15da2029b2a0, 0x5e34e162b032a3280, 0x5618d11a16029b888,
    0x158234312029ba88, 0x1584342a0329c548, 0x9630e15da2029b460, 0x5634e0eaa2029b888, 0x278d5852c47014558c0,
    0x2755386344303453840]
private def c004_f : List Nat := [8191, 262112, 435, 32760, 65488, 8164, 4064, 2017, 480, 1921, 384, 768, 1, 0, 0, 65512, 980, 65472, 8164, 4064, 2017, 480, 1921, 384, 768, 1, 0, 0, 130960, 500, 8160, 4064, 2017, 480, 1921, 384, 768, 1, 0, 0, 16320, 4064, 993, 224, 897, 384, 256, 0, 0, 8128, 993, 224, 897, 384, 256, 0, 0, 4033, 480, 480, 897, 384, 256, 1, 0, 960, 897, 128, 256, 0, 3841, 128, 128, 768, 0, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 0, 0]
private def c004_k : List Nat := [
    0x3789784c9db014e1540, 0x2786b0d80a2ea700, 0x3786a99a0c4ec440, 0x2786b1ca0a2ea300, 0x2783d2960a95a840,
    0x485d7b4d4a72a640, 0xde1491027414e4548, 0x654d988d592a44c0, 0x558e950d4a4e4640, 0x6855a0a4e4640,
    0x58c694a2d2300, 0x672d20a712640, 0x5c86b0a4c9700, 0x3d2940a715640, 0x6855a0a4e4640,
    0x6b3580a2d2700, 0x55a8a0c4e4458, 0x8e12d0c18898d0, 0x8e128ac18898d0, 0x14e1611592a44c0,
    0x5386b315414e4640, 0x1785d2aa0a2e4680, 0x6715a0c29b300, 0x68a5a098d2640, 0x419da0b2a42d0,
    0x65254098d5640, 0x668ca0a715640, 0x5ceca0c29b500, 0x676200a72d688, 0x14e161a114e4640,
    0x14e129a114e4640, 0xcd1023414e4458, 0x23867a8a2129b310, 0x33869a8a0a4e4458, 0x5786b0a45b500,
    0x58c4d4a4c9500, 0x4d2940a8d5640, 0x685da0a4e4440, 0x6ba440a2d5700, 0x69a8a0a4e4458,
    0x8e0e8b0129b310, 0x8d15d02129b310, 0x17868a53418d2640, 0x4a86ac92a4ac0, 0x3d29a0a89b840,
    0x651da094e4440, 0x6aed40a31b880, 0x28e8a8a99b840, 0x14e0ad2218d2640, 0x14e11a061752640,
    0x654cb90d592a42c0, 0x654cb98d4a4e4440, 0x6ae560a46c4c0, 0x405dc0a4e4468, 0x6b2d80a2d2700,
    0x65a8a0c4e4458, 0x8e12d0c12a42d0, 0x14e12a1592a42c0, 0x37865252818d5640, 0x42dea0a6a4340,
    0x5ceaa0a31b880, 0x2728cca95a840, 0x14e151a218d2640, 0x278650bb414e4440, 0x1786b15a0a2e4680,
    0x6ae5a0c29b500, 0x675400a72d688, 0x4e1a5a114e4640, 0x14e129a114e4640, 0x1786ae5b0129b500,
    0x5d2ed4a4e4640, 0x5e1ab92929b500, 0x33865351414e4458, 0xce115a014e4458, 0xce010a294e4458,
    0x15630e19db0129b500, 0x178d383b6129b500, 0x9e34e0ecb0129b500, 0x9e34e0e942c29b300, 0x385c58dd28d614d2640,
    0x378da85c4c4ca700, 0x378d546a8c4c9700, 0x2585c68a0a8e4650, 0x5240b860ca71d888, 0x5634e1658014d2708,
    0x5634e1651014d2708, 0x2786b4cb014d2640, 0x588538c4ca700, 0x672ba09512640, 0x5d06a8c4c9700,
    0x3d2d609512640, 0x6465a0a8d4640, 0x51a6a0c4d2708, 0x6b50a0a8e4688, 0x14e14d8214d2640,
    0x14e1658094d2700, 0xcd021b014d2858, 0x378da85c614ca700, 0x178db06a8a8d4640, 0x583454a65b500,
    0x58354ca709540, 0x696140a8d5640, 0x5ac5d0968b500, 0xc654a713948, 0x5986b0969b500,
    0xce1683014d2318, 0x14e160b094d2700, 0x278672ba41512640, 0x5a3550a4c9700, 0x676940a51b840,
    0x4b0694969b440, 0x517540a71b888, 0x5746a8a51b840, 0x14e16c2214d2640, 0x14e150a618d2640,
    0x378d546aa14c9700, 0x178d946b0a2d2700, 0x562e70a652b00, 0x5345d0a2d2700, 0x77560a712948,
    0x5946b0b89b440, 0xce14d1014d2318, 0x14e1505614c9700, 0x2783d2d2c1512640, 0x5645d0a29bb00,
    0xd72a0a71b888, 0x3b45cca51a840, 0x14e1698214d2640, 0x278ca60d2969b440, 0x1786b6580a4d1700,
    0x512ea0c4d2708, 0x5ca8a0a8e4688, 0x4e0ed101a9b460, 0x14e14d10169b460, 0x624512eb014d2708,
    0xb8610a8e5650, 0x149140a214d2708, 0x178d728d6189b440, 0x14e16580169b508, 0x14e16510169b508,
    0x15628e12ca182898d0, 0x53823448182898d0, 0x15628e12d1182898d0, 0x5e34e1641632894c0, 0x3789785ca5b014d1700,
    0x2786b6520a8ca700, 0x628512e80a2cd710, 0x278676d60a31a840, 0x3785c8da0c4d4640, 0x385dceed4a71a840,
    0x5e0cc02a9414d1b18, 0x278d748ba129b500, 0x672d40a85b500, 0x5a85d0a4c9700, 0x4d2c40a2d5640,
    0x5c6ca0a4d4640, 0x6b6540a8d1700, 0x68a8a0d4e4688, 0x14e16581928b500, 0xce15d16128b500,
    0x17868a59412d2640, 0x6b6580b6894c0, 0x3d2ca0a29b840, 0x6aaca094d4640, 0x6aed40a719880,
    0x6ae8a0a51b888, 0x14e1554212d4640, 0x14e1621612d2640, 0x2786aecb016894c0, 0x558cd60d4a4d4640,
    0x6ae560a454ac0, 0x4a60d4a4d4640, 0x512e80a4d5708, 0x6aa8a0c4e4688, 0x8e1191416a42d0,
    0x14c1439416894e0, 0x37865258812d5640, 0x6acca0a69ca40, 0x676d60a519880, 0x2ce8d4a71a840,
    0x14e1558212d2640, 0x3786a8d9414d4640, 0x1786b15a0a2e4680, 0x676ca0b899500, 0x656300a72d4c8,
    0x4e165a114e4640, 0x14e151a214d4640, 0x178676cac1899500, 0x612818aae4650, 0x5e19db61699500,
    0x1586b151414e4688, 0x14e162a014e4688, 0x56102a294e4688, 0x9e34e159b0429b440, 0x538234070129b950,
    0x5e34e161b032a3440, 0x5e08d02336029b850, 0x558e746aa145b500, 0x583454b4c9500, 0x2d7140a71d840,
    0x578094c29b310, 0x6b2c60a699b00, 0x6746a8a31b880, 0x10e154a1946b500, 0x14e158a5151b840,
    0x478d8c68a94c9500, 0x178db0694a2d2700, 0x583474a652700, 0x5d0694a2ca700, 0xb3560a712748,
    0x5b0694b29b500, 0x10e1585294c9500, 0x3784d2c2814d5640, 0x570694a29b300, 0x6b6a60a719880,
    0x2b45cca71a840, 0x23867a816129b310, 0x1786b6580a4d1700, 0x6b6580a4d1700, 0x68a8a0aae4688,
    0x8e0e8b0129b310, 0x1786b658814d1700, 0x5dadd0a8e2640, 0x5e1adaa14d1700, 0x178d728ba129b500,
    0x14e0e5101a9b508, 0x9e34e16584328b500, 0x5e30e15a06529b300, 0x278d945ce16894c0, 0x558e946b0a6d2840,
    0x676c60a852700, 0x692d80a2d2640, 0x6b6a80a8d1700, 0x3b46a8951b880, 0x14e160ae16894c0,
    0x2783d2c34149b840, 0x62ed80a89b300, 0x4d6a80a6e1a80, 0x2b0694a6e2a40, 0x27868e5b0129b440,
    0x178656580aad1700, 0x6aed40951b880, 0x6b28a0a4e4688, 0x14e0ed10129b460, 0x1786aed681519880,
    0x61060ca762ac8, 0x149143a8151b888, 0x178aae8d5151b840, 0x14e0ed08151b888, 0x9e34e1554442d4640,
    0x5e34e16214c2d2640, 0x379178cb28d614d2640, 0x558e946b0a65b880, 0x2585c68a0a71b850, 0x624514614a71b888,
    0x5634e1658014d2708, 0x478672d8c1452700, 0x632d80a69b300, 0xb34a0a69bb08, 0x2745ccab1a840,
    0x10e15461946d500, 0x3786865b014d2640, 0x1786aad60a719880, 0x510614c4d2708, 0x5ca8a0a8e4688,
    0x4e16d1014d2660, 0x624512dd014d2708, 0x514614a8e4650, 0x149144b014d2708, 0x178cb28d6169b440,
    0x14e16580169b508, 0x15628e129a182a42d0, 0x53823442182a42d0, 0x9e34e16315c2894c0, 0x47862e5b0149b300,
    0x178652ca0a6d1940, 0x676d40b519880, 0x4568d4a6e4440, 0x10e15b8094ad700, 0x178676d4c1519880,
    0x680610a762ac8, 0x178a768b9951a840, 0x14e15d40151b888, 0xde34e1553042d2640, 0x378978656cb014d1700,
    0x485d7b5b8a71a840, 0x178676cb01699500, 0x5128c0aae4650, 0x1586b151414e4688, 0x8e165a014e4688,
    0x14e12aa014e4688, 0x11624e15da2029b460, 0x11634e0e9a2029b460, 0x6285128c294e4650, 0x9e25e19db5c299500,
    0x5634e15cb0029b508, 0x5634e0eca2029b508, 0x558d3813429030528c8]
private def c005_f : List Nat := [3517632, 262128, 736, 104, 120, 15, 15, 15, 3, 7, 7, 3, 0, 0, 0, 0, 524160, 104, 15, 15, 15, 3, 7, 7, 3, 0, 0, 0, 0, 13985, 336, 15, 3, 1, 3, 0, 0, 16321, 480, 10, 3, 1, 7, 1, 1, 0, 0, 3968, 1, 3, 1, 0, 0, 2560, 3, 0, 7, 1, 0, 0, 0, 0, 0]
private def c005_k : List Nat := [
    0x666c9414d2640, 0xf51094d2700, 0xed1094d2700, 0x1511594a4640, 0x1195014e2640,
    0x4ceba214522c0, 0x1690e15122c0, 0x11d6114642c0, 0x11a8c14622c0, 0x672d3014d2640,
    0x169621512640, 0xe52118d4640, 0x1183614d2640, 0x11c8414d2640, 0x47ad6214522c0,
    0x4ceba0a3128c0, 0x16c0e14522c0, 0x11d6214522c0, 0x11a7014898c0, 0x3d295014d5640,
    0x58c674a4a42c0, 0x14c621552640, 0xe52214d2640, 0x9c8812d1700, 0x4c539414a3a40,
    0x57ad10a4d1700, 0x11ca116a3a40, 0x10ca194a3a40, 0x5c50149b300, 0x3d64741452700,
    0x165819452700, 0xeda214d1700, 0x5990d594a42c0, 0x12d0c15128c8, 0x128ac15128c8,
    0x1621594a42c0, 0x6528d2969b440, 0xad10169b460, 0xa0b0169b548, 0x84b0169b508,
    0x14e15b8843494c0, 0x63436143094c0, 0x634281c2894c0, 0x14e15d6843094c0, 0x15612c15a3094c0,
    0x14e0ac1632894c0, 0x18d1139182894c0, 0x4ca5ac1312640, 0xad621312640, 0x11aa212d2640,
    0x11a8c1312640, 0x47a5a1165c280, 0x47a5a0a4d4640, 0x12b099a64280, 0x11ca1165d280,
    0x11c5014c9680, 0x66a5b012d2640, 0x6af4a0a4cc680, 0x155621312640, 0x9ca212d2640,
    0x5a9014d1700, 0x4ccd5414e4640, 0x6715a0a2e4680, 0x11da114e4640, 0x119a114e4640,
    0x10b6814e4280, 0x5ceca818d1700, 0x15d8118d1700, 0x15aa214d1700, 0x6af29414cc680,
    0x162a194e4280, 0x12aa194e4280, 0x1035414e4688, 0x44ead414e4640, 0x11ca114ec640,
    0x11da114e4640, 0x1185414e4688, 0x10e11994229ba40, 0x634322229b840, 0x634342129b500,
    0x14e0e194229b840, 0x18d1552c42a3440, 0x18d0e234429b440, 0x18d11386029b440, 0x458bd28d2949b440,
    0x1943d4a719880, 0x5946a0a71b888, 0x18b128741512858, 0x1734741452700, 0x6ba2a0a6cc680,
    0x1587494a44c0, 0x14d8194d2840, 0x5c8c1452700, 0x95bd415128c8, 0x128ac15128c8,
    0x237415128c8, 0x4528d2969b440, 0xa0b0169b508, 0x15612b153309880, 0x234441c2c9a80,
    0x6344613309880, 0x18c11cac225d280, 0x18d11c4a02c9680, 0x178d4e8d6149b300, 0x670da0a6e4440,
    0x696b80a7518c0, 0x5728d4a6e4440, 0x14e0a50c14a4358, 0x22e694149b300, 0x1591514e4640,
    0x8b90149b300, 0x5d2aac1519880, 0x12d819559880, 0x165419519880, 0x64e5b0149b300,
    0x15ca1189b300, 0x2d28d5951a840, 0x1a515951a840, 0xe214151b888, 0xa515951a840,
    0x1890e4ac2315640, 0x52438222d5640, 0x14e151ac4312640, 0x634221c312640, 0x18d09ca442d2640,
    0x18d0539102d1700, 0x6b1dac14a42c0, 0x1ac6e94a42c0, 0x58e8d4151b850, 0x11d14151b850,
    0xc502155b850, 0x18d15cb022d1700, 0x6343b622d1700, 0x18d15d9022d1700, 0x18d153a842d1700,
    0x18d09c16029b508, 0x434311029bb08, 0x634411029b948, 0x14e0d416029b548, 0x5583304ac14558c0,
    0x15614c1194558c0, 0x55853046c14558c0, 0x55843419434542c0]
private def c006_f : List Nat := [384320, 65472, 7, 7, 7, 3, 3, 3, 0, 0, 0, 0, 8161, 496, 6, 7, 1, 3, 1, 1, 0, 0, 7553, 64, 0, 3, 0, 0, 0, 640, 1, 0, 3840, 3, 1, 0, 0, 1, 0, 0, 0, 0]
private def c006_k : List Nat := [
    0x674d4214d3300, 0x6954a0a2db500, 0x1294194d5300, 0x11b8814c9500, 0x69614c1515640,
    0x583294a4db300, 0x12c219515640, 0xe3881451700, 0x62a474169aa40, 0x5d3414a4d9500,
    0x63a1171aa40, 0x1238c12922c0, 0x5d146294d9500, 0x2ab014db508, 0x16aa214d9500,
    0x5ac5ca14d3300, 0x1685014db508, 0x160b114cbb00, 0x5b06ae1692640, 0x104741692708,
    0x160b19892640, 0x15616c21c2922c0, 0x15615035c2a22c0, 0x18d11d2c22a42c0, 0x18d1238c82922c0,
    0x1784ced7014528c0, 0x4a3394a659880, 0x1d2d80a69b300, 0x5d33a0a699b00, 0x5946b0a69b300,
    0xce12c0c1452b18, 0x47626314518c0, 0xd4a19451b00, 0x11c4c14518c0, 0x58f282944b500,
    0x599c14a691700, 0xdca094d2b00, 0x16350144b500, 0x59946294d9500, 0x1628294d9500,
    0x5746ae14d2300, 0x1551014db508, 0x1587614d2300, 0x3b04ce9512640, 0x11c141692708,
    0x15614d81c2922c0, 0x634181c2922c0, 0x18d11d2c42922c0, 0x18d1138d02898c0, 0x1783d63941491700,
    0x6ae680a6ea300, 0x3d63941292700, 0x58a8d614db280, 0x158b014eb2a0, 0x1551014db2a0,
    0x4e12c743292840, 0x14e10c743292840, 0x18d0647182922c0, 0x512eb014db310, 0x140a214db310,
    0x18a165b03291700, 0x5728d6151b440, 0x1658014db508, 0x1651014db508, 0x4e12ca182928c8,
    0x13448182928c8, 0x4e12d1182928c8, 0x14e1641632922c0, 0x53863438c28494c0]
private def c007_f : List Nat := [1048192, 37440, 7, 3, 0, 0, 8161, 496, 7, 7, 1, 3, 1, 1, 0, 0, 8129, 480, 7, 1, 1, 3, 1, 0, 0, 8065, 192, 0, 3, 3, 0, 0, 0, 1920, 1, 1, 0, 0, 3840, 3, 1, 0, 0, 3584, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c007_k : List Nat := [
    0x4d29a194942c0, 0x4ceaa0a2e44c0, 0x1252194952c0, 0x1238814c94c0, 0x5974a194918c0,
    0x1035414e44c8, 0x1658194918c0, 0x14e1199422e22c0, 0x18d1147082d22c0, 0x1785973b01493840,
    0x194694a6d9880, 0x5374a0a6dc280, 0x694680a75b888, 0x4d60d4a6dc280, 0x14e120ac1494748,
    0x695c741452840, 0x5d6580a69b280, 0x16b819452840, 0x11c8c1452640, 0x385e941493840,
    0x5cad80a65b880, 0x15e8094958c0, 0xe1701493840, 0xd5eb014d28c8, 0x2bb014d28c8,
    0x6aecb014d22c0, 0x11a1414e44c8, 0x1439414d22e0, 0x5973b01493840, 0x16d81169b840,
    0x156129613364280, 0x63442132e4280, 0x18c11ca422dd280, 0x18d11c518289680, 0x1785cecb0149b280,
    0x674ca0a6d4a40, 0x696d80a6d18c0, 0x5728d4a6e4440, 0x14e1650c14a4298, 0x64cc94149ba40,
    0x656d80a6d18c0, 0x15d80949b880, 0x14bb0148b880, 0x57ad701499880, 0x15da21499880,
    0x5cecb0149b280, 0x15d82149b280, 0x2ce8d614da840, 0x15d10149b888, 0x9d1614da840,
    0x14e1558c4252640, 0x634281c252640, 0x18d09cac4252640, 0x18d05a8e0291700, 0x17868d594145b880,
    0x6b1da0a6a42c0, 0x5735a0a6a4640, 0x55acac1511700, 0x6ad59414dc280, 0x12ca194cca80,
    0x15aa214dc280, 0x54ee9414dc440, 0x165a194e4440, 0x155a214dc440, 0x4e0e594229b840,
    0x14e0e194229b840, 0x18d10b8a029b280, 0x5d2b9414ca8c0, 0x1747294ca8c0, 0x3968d0155b850,
    0xc502155b850, 0x18c155943291700, 0x18d15aac4291700, 0x6b1d1414e44c8, 0x163a014e44c8,
    0x103a294e44c8, 0x14e15ab0429b280, 0x134070229b948, 0x14e162b032a3280, 0x4d02356029b888,
    0x11615db0229b840, 0x5583b6229b840, 0x116155b03293840, 0x1560d562c293840, 0x5386342303852640,
    0x53863426c4252700]
private def c008_f : List Nat := [191872, 8161, 496, 7, 6, 3, 1, 1, 1, 0, 0, 7553, 64, 3, 0, 0, 0, 0, 3968, 1, 3, 1, 0, 0, 512, 0, 1, 0, 0, 0, 0]
private def c008_k : List Nat := [
    0x178b94652949b840, 0x1a33b0a6e1a80, 0x2b46b0a65b840, 0x4a33a0a6e4a88, 0x6946b0a65b880,
    0x18b1435414a4a58, 0x1632729499940, 0x583294a65b880, 0x12c6094d28c0, 0x5c4c1499940,
    0x3cebb01452840, 0x11d819452840, 0x638c14528c0, 0x5d6a7014d18c0, 0x1047414d28c8,
    0x1457014d28c8, 0x5945ce14d22c0, 0x160ae14d22c0, 0x3b46aa129b880, 0x128b1169b840,
    0x156128b132c9880, 0x63441132c9880, 0x18d11d2832a4280, 0x18d11c898289680, 0x17868ed50145b880,
    0x4d6b80a6a1ac0, 0x39b27414e1a80, 0x12d8194e1a80, 0xe34294e1a80, 0x58868e98d22c0,
    0x18911db0229b840, 0x18d0e584229b840, 0x18d0638d0299880, 0x6b2cac14ca8c0, 0x1448c14cd8d0,
    0xd008e94e2ac8, 0x160ac14e2ac8, 0x280e14e2ac8, 0x18d165883299880, 0x524070229b948,
    0x18d165883299880, 0x149143aa029b888, 0x14e1658c22e22c0, 0x5386343644454640]
private def c009_f : List Nat := [32705, 2016, 1985, 1921, 384, 256, 1, 0, 8129, 480, 15, 1, 1, 3, 1, 0, 0, 8065, 448, 1, 1, 3, 1, 0, 0, 1920, 1, 1, 1, 0, 1792, 1, 1, 0, 1536, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c009_k : List Nat := [
    0x27899467294d9880, 0x1382b8580a722ac8, 0x2344d4a70a8c0, 0x2a34a0a722ac8, 0x6946b094db880,
    0x156128b094db880, 0x14e1691014db850, 0x558e360d614db280, 0x6246546a0a7244c8, 0x69aca094db880,
    0x55a8a0a7244c8, 0x18d108b014db850, 0x10e16d1014db2a0, 0x6246946b014db888, 0x518414a72a8c8,
    0x189128b014db888, 0x178cb28d614db280, 0x14e1658014db310, 0x15618b128760292858, 0x1584343103292b08,
    0x5634e165818292708, 0x1785d655014db280, 0x3a46b0a713c40, 0x5173a0a7244c8, 0x3946b0a653940,
    0x4e0a31414da948, 0x23339414ca700, 0x6563a0a7118c0, 0x10d8114db840, 0x16a8094db880,
    0x8c7014ca700, 0x69729414d9880, 0x1069414db888, 0x58c68e98922c0, 0x1131416a44c8,
    0x2744ce951a840, 0x128b1955a840, 0x16a1014db888, 0x18d11d8c12928c0, 0x4343819292b00,
    0x14e169703292840, 0x14c05ca98291700, 0x1785cad7014d9880, 0x50f440a72d8c8, 0x67aca0a65a940,
    0xc90b0b014d3b08, 0xaeeb016928c8, 0x128ac18928c8, 0x68a5b014db280, 0x16d1014db2a0,
    0x6560d614db440, 0x110b014db888, 0x16d1014db460, 0x18d10bb03292840, 0x6303a0b292b00,
    0x14e15d7012928c0, 0x18d0cc6a028b500, 0x5133d014ea708, 0x1447014ea708, 0x6946b014db850,
    0x128b014db850, 0x189128b182928c8, 0x52441182928c8, 0x1490281632928c8, 0x4b28d614db440,
    0x1658014db508, 0x4e12aa182a44c8, 0x13444182a44c8, 0x14e16315c2922c0, 0x18c0e8958292660,
    0x53046022d5708, 0x14e165818292708, 0x5584282ac3849a80, 0x15610d0d3849a80, 0x5386344622649880,
    0x53863442c2664280]
private def c010_f : List Nat := [32641, 960, 897, 128, 256, 0, 8065, 448, 1, 1, 3, 1, 0, 0, 1920, 0, 3, 0, 0, 768, 1, 0, 3584, 1, 1, 0, 1, 0, 1, 0, 0, 0]
private def c010_k : List Nat := [
    0x2783d0d9414d3840, 0x5244a16a0a71cc88, 0x3d2ca094d3940, 0x4d50a0a71ca88, 0x4e0ed1014d3a60,
    0x178696d7014d18c0, 0x6a0614a71ab08, 0x178b968d614d3840, 0x14e0e4a014d3948, 0xd634e0a4a1828a958,
    0x178656d7014d18c0, 0x672ca0a65a940, 0x674580a71ab08, 0x18b0a09414d18e8, 0x57ad501699880,
    0x12da19899880, 0x58d0d2951b280, 0xe8b014eb2a0, 0x3568d614d3840, 0xa0b014d3868,
    0xb0b014d3948, 0x18d119b0229b840, 0x6303a0a29bb00, 0x14e15d50129b880, 0x18d08b8e028a700,
    0x696d7014ca8c0, 0x9866294e2ac8, 0x128b014e2ac8, 0x200e94e2ac8, 0x18a12db03299880,
    0x18b15da84299880, 0x3968d614e3440, 0x15d80151b508, 0x4e0a46282d28c8, 0x9612d16329a840,
    0x528480329d888, 0x14e15d42029b888, 0x63430a029b888, 0x15609d15c29a840, 0x35852458c4455640,
    0x5386342843852640]
private def c011_f : List Nat := [32513, 896, 128, 256, 0, 896, 0, 1, 0, 1792, 3, 0, 0, 3584, 3, 0, 0, 3, 0, 0, 0, 0, 0]
private def c011_k : List Nat := [
    0x1786b1d9414ca8c0, 0x6160a0a713b08, 0x55867359414da840, 0x18d0e51014da948, 0xd618d0a5118291958,
    0x5d1d9814ca8c0, 0x3968d4151b850, 0x11d14151b850, 0x18c0ed9422d1700, 0x4d5c1414d4ac8,
    0x12ca014d4ac8, 0x12ba014d4ac8, 0x8e15da2029b2a0, 0x14e162b032a3280, 0x18d11a16029b888,
    0x234312029ba88, 0x234512029ba88, 0x10e15da2029b460, 0x10e0d5a2029b460, 0x5581342704652a40,
    0x538634430265a840]
private def c012_f : List Nat := [7936, 768, 0, 0, 1536, 0, 0, 1, 0, 0, 0]
private def c012_k : List Nat := [
    0x59b5ba14d3840, 0x5e17471d28a8c0, 0x18a11d16029b850, 0x18a0c514429b850, 0x1786343b5c451700]
private def c013_f : List Nat := [7680, 1536, 0, 0, 1, 0, 0, 0]
private def c013_k : List Nat := [
    0x14e15cb0029b508, 0x14e0eca2029b508, 0x53813429030528c8]
private def c014_f : List Nat := [15360, 3, 0, 0, 1, 0, 0, 0]
private def c014_k : List Nat := [
    0x15853038c0455708, 0x5386343818852748, 0x5386342823052708]
private def c015_f : List Nat := [7, 1, 0, 0, 0]
private def c015_k : List Nat := [
    0x5e35614c09384d4c0]
private def c016_f : List Nat := [3, 0, 0]
private def c016_k : List Nat := []
private def c017_f : List Nat := [0]
private def c017_k : List Nat := []
private def c018_f : List Nat := [0]
private def c018_k : List Nat := []
private def c019_f : List Nat := [0]
private def c019_k : List Nat := []
private def c020_f : List Nat := [0]
private def c020_k : List Nat := []
private def c021_f : List Nat := [1344, 3969, 448, 640, 384, 256, 1, 0, 768, 0, 0, 1, 0]
private def c021_k : List Nat := [
    0x3751382da89414e28c8, 0x278b948d4a72b440, 0x458602d60a7294e0, 0x15624e0aca014e28c8, 0x5582da99414e28c0,
    0x2daca094e28c0, 0x1560651514e42c0, 0x6242b44d414e28c8, 0x5dacd4a2e28c0, 0x1891689414e28c8,
    0x558e8e8d6129b880, 0x10e16b80129d710, 0x5618c1688e82996a0, 0x258434310129bb10, 0x9634e12322829c650,
    0x13851a88294e28c8, 0x9618d16c0e0299710, 0x5589584342620652b08]
private def c022_f : List Nat := [27520, 9344, 1, 1, 0, 640, 1, 1, 1792, 1, 1, 0, 3, 1, 0, 0, 0]
private def c022_k : List Nat := [
    0x2d6394129a700, 0xa5a1929a940, 0x18d08cb0329a300, 0x4341a1329c340, 0x18d0a42e029a640,
    0x51ab94151a708, 0x14594151a708, 0x149084d2829a708, 0x524096029a748, 0x3ba0ba14cb500,
    0x15d80151b508, 0x8c1458e82d22e0, 0x12846042d54c8, 0x4e12aa183144c8, 0x4584343a19454740,
    0x10e14c0d9455d00, 0x5386341703451940]
private def c023_f : List Nat := [7936, 1792, 0, 0, 0, 512, 0, 1, 0, 1, 0, 0]
private def c023_k : List Nat := [
    0x6ba5b314cb500, 0x4b14592829a708, 0x4d1458e029a708, 0x18d16c0e029a708, 0x6342244618852ac8,
    0x63452444230528c8]
private def c024_f : List Nat := [1024, 1, 0]
private def c024_k : List Nat := [
    0x5386342818852748]
private def c025_f : List Nat := [1, 1, 0]
private def c025_k : List Nat := [
    0xdd54e08b11384dc80]
private def c026_f : List Nat := [3, 1, 0, 0]
private def c026_k : List Nat := [
    0xde35610d05a709a80]
private def c027_f : List Nat := [0]
private def c027_k : List Nat := []
private def c028_f : List Nat := [0]
private def c028_k : List Nat := []
private def c029_f : List Nat := [3584, 0, 0, 0]
private def c029_k : List Nat := []
private def c030_f : List Nat := [3, 0, 0]
private def c030_k : List Nat := []
private def c031_f : List Nat := [0]
private def c031_k : List Nat := []
private def c032_f : List Nat := [3, 0, 0]
private def c032_k : List Nat := []
private def c033_f : List Nat := [0]
private def c033_k : List Nat := []
private def c034_f : List Nat := [11741, 32766, 131071, 32759, 32743, 4081, 4065, 4033, 1984, 1920, 768, 3, 0, 0, 0, 0, 91, 180, 16375, 1408, 48, 1, 5864, 255, 188, 1, 3, 1, 2, 0, 131063, 1382, 2046, 1022, 88, 124, 10, 10, 15, 7, 7, 3, 3, 0, 0, 0, 0, 96004, 352, 10, 1, 7, 1, 0, 0, 0, 80, 1, 1, 224, 1, 1, 0, 1, 0, 2, 0, 0]
private def c034_k : List Nat := [
    0x17866a4741291ac0, 0x558ea3170a54a700, 0x27869650ca45a300, 0x558ea3570a44a700, 0x2784d690ca51a940,
    0x671ca0a44aac0, 0x3874a0a4e2640, 0x674a10d4d9500, 0x696a60c44a700, 0x66a4a0a2d9a80,
    0x5d2a0cc45ab00, 0x58c694a4da300, 0x3d2ca0a4ca700, 0x18d1958192918c0, 0x10e0e3a11299b00,
    0x18d0a5819291700, 0x18d1158192918c0, 0x18d11a8c12918c0, 0x650476b43144a8c0, 0x2786b4b10a691700,
    0x278676b80a2918c0, 0x278d23570a695700, 0x436b18a693840, 0x6b4a10b4d9500, 0x6aea80a64b880,
    0x6723a0a291ac0, 0x68e2a0a653b00, 0x56355094dd500, 0x4a3474a693840, 0x10e11aa1944ab00,
    0x10d0f2609522ac0, 0x1150f461144c740, 0x18d11c68144c4c0, 0x650466d4314da840, 0x478656b10a653300,
    0x2386b23a0a64bc80, 0x17868a3a0a653b00, 0x676a1094d9500, 0x696260954a700, 0x689ca0a2d1b00,
    0x5d220c955ab00, 0x588674a723280, 0x3ab580a2d4740, 0x4e114a194e2a40, 0x1560c8aa14dd840,
    0x4d0ee8114cc740, 0x18d1198814dc440, 0x47867694214d9500, 0x178c63294a2dab00, 0x3c63a0a29d500,
    0x676a10a2d9500, 0x6b5310a662740, 0x5834aca6a1540, 0x696c60a68b500, 0x18c129419559500,
    0x18a12c219559500, 0x18d11c68145a300, 0x37869654c144a700, 0x558e616b0a4d9b00, 0x3d6a10a2d1700,
    0x6b5380a653940, 0x56355094dd500, 0x4a3474a693840, 0x14e082ae1a4a700, 0x18b12ca1164a700,
    0x18d0e468144a700, 0x3386ca4741291ac0, 0x6545d340ca45ab00, 0x5d140c955ab00, 0x5cc6b0a4da300,
    0x3d2d80a4ca700, 0x18d1158192942c0, 0x10e0a3a19291b00, 0x18d0e28c1293300, 0x6545d3441945ab00,
    0xb1ca0a6a3d48, 0x4d6c60a68b940, 0x18d16441945ab00, 0x18901ab014dab08, 0x18c162a1945ab00,
    0x654dcc6aa14da300, 0x58c6b0a2dab00, 0x14e158aa14da300, 0x4e0c55014dab08, 0x10e1589514d9b00,
    0x1782d2d8c168b500, 0x18d1189816a3548, 0x14e1a0b19a8b500, 0xde18c115a432918c0, 0x55843418132a1ac0,
    0x53863420632918c0, 0x5e35610d81a2a1ac0, 0x5e356098acc2958c0, 0x9e0cd115701294cc0, 0x14e18d11a7082918c0,
    0x1782ce47412a54c0, 0x5cd61094d9b00, 0x651ca0a2dab00, 0x6b1d80a4d9b00, 0x18d162819293b00,
    0x6545cf22214d9b00, 0x6545d9a10a64ab00, 0x2783d5510a2e2740, 0x1784d6c60a68c540, 0x691aa0a64ab00,
    0x57b210a2dab00, 0x6b4b10a6a1540, 0x6b5380b44b940, 0x68a3a09691b00, 0xb13a0a722d48,
    0x4d6c40b4cc740, 0x18c162219559b00, 0x18a019b014d9b10, 0x18c161419559b00, 0x17868d4741294ac0,
    0x6714a0a2d5700, 0x6b1e80a4d9b00, 0x18d12a819294740, 0x6346ae68814d9b00, 0x4daeaca70a940,
    0x18d1abca14d9b00, 0xde18d162843293b00, 0x1786345463293b00, 0x4ceba113118c0, 0x3d4d10a4ca700,
    0x33ad10a4ca700, 0x3d2ca0a4ca700, 0x11d2117118c0, 0xeb0a1311ac0, 0xa8ae12918c0,
    0x11da113118c0, 0x11a8c12918c0, 0x668c9414cd680, 0x6714a0a2e5680, 0xcca114e5640,
    0x114a094dd880, 0xd1a214cc680, 0xd43014ca700, 0x6952ac1313940, 0x12aa19293940,
    0x44eeb014da340, 0x15d8114dd300, 0x83d014da948, 0xce114741294ac0, 0x4342819293b00,
    0x18d062b03291700, 0x634141c2918c0, 0x18d0ca918291700, 0x4783d694214ca700, 0x6b5380a64b880,
    0x675a80954a8c0, 0x5cd110a753b00, 0x56355094dab00, 0x14e14551944a8c0, 0x18d0e468144a700,
    0x27833aaa214ca700, 0x6723a0948d4c0, 0x4474a0a6cc680, 0x2d6910a6d1700, 0x3433b0a253b00,
    0x5d140c955ab00, 0x550694a6d1700, 0x5b3580a6ca700, 0x4d13581948c4c0, 0x10e054a194cab00,
    0x18d0cc8c148b500, 0x654d986b1948b500, 0x4a3474a64b880, 0x1d2ca0a6d1700, 0x6961a0b499500,
    0x4a34aca253940, 0x3d2d80a2d1700, 0x5d3460a653b00, 0x58c6b0a6d1b00, 0x14e1288c14a3548,
    0x18b023b0148d518, 0x476b43144a8c0, 0x11aa1944ab00, 0xc474949c540, 0x11c68144c4c0,
    0x17ad621499500, 0x5cb310a653b00, 0xe2a094dab00, 0x10d81948b500, 0x5e8114dc340,
    0x5c8c1499500, 0x6961a19499500, 0x129a19499500, 0xe42c1499500, 0x69654c144a700,
    0x82ae1a4a700, 0xe468144a700, 0x6ca4741291ac0, 0x5d340ca45ab00, 0xa5819299500,
    0x123a11299b00, 0xe28c1293300, 0x5d3441945ab00, 0x16441945ab00, 0x1ab014dab08,
    0x162a1945ab00, 0x57068e9499500, 0x170b19499500, 0xc55014dab08, 0x1589514d9b00,
    0x5986b1948b500, 0x1288c14a3548, 0x160b1948b500, 0x18d11d6423118c0, 0x3341622311ac0,
    0x63430e22542c0, 0x1560dd214311ac0, 0x1560e87542542c0, 0x18b11d3423118c0, 0x18d11a7082918c0,
    0x17868d4741454ac0, 0x6714a094d5700, 0x6b1e80a699b00, 0x18d1028c1454b98, 0x68539414cca80,
    0xd4a094d5700, 0xd19014ca700, 0x6956ac1293940, 0x12aa19293940, 0x4cd5b014d9880,
    0x1561014d9aa0, 0x118b014ddc88, 0x1dd014d4748, 0xce10c74228cac0, 0x634181a28c740,
    0x10e0d4741295700, 0x18d0a1b0328b500, 0x18d0d431828b500, 0x6ae68814d9b00, 0x1ac899559b00,
    0x18c12aa43293940, 0x6304b53253940, 0x6728d614ca700, 0xe58014e2748, 0x4e114a18294ac8,
    0x1344118294ac8, 0x14e12a1632918c0, 0x5584343702262ac0, 0x558434422344aac0]
private def c035_f : List Nat := [262119, 2764, 8167, 4034, 320, 384, 1, 0, 4092, 4082, 8135, 2017, 1985, 448, 896, 256, 1, 0, 0, 2044, 8164, 8132, 240, 961, 897, 384, 256, 0, 0, 46944, 92, 6, 7, 1, 3, 0, 0, 0, 65476, 1016, 6, 6, 7, 3, 3, 3, 0, 0, 0, 0, 6016, 1, 1, 0, 0, 0, 5504, 1, 1, 1, 0, 8065, 448, 1, 3, 1, 1, 0, 0, 3968, 3, 1, 1, 0, 0, 3840, 1, 1, 0, 0, 1536, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c035_k : List Nat := [
    0x2786aab80a6518c0, 0x650d15c58a2d3b00, 0x6b5a80a2cb880, 0x319ab0b451b00, 0x519570b29ab00,
    0x519d50a654ac0, 0x15602b5094d3b00, 0x18d1234414cb880, 0x378676b50128a8c0, 0x3785d5910a4d3b00,
    0x6723a0a451ac0, 0x5cb31094d3b00, 0x5c2e70a2d3b00, 0x3a33b0a46b880, 0x156142b1928b500,
    0x18d11c68128a8c0, 0xb1aa0a8e3d48, 0x1090147414d3b08, 0x378d834a9929ab00, 0x3a2674a50b940,
    0x10e14589929ab00, 0xde34e141aa328a8c0, 0x538634029c28a700, 0x14e18d0e385028a700, 0x55839ac61128bb00,
    0x654d8358ca4d1d00, 0x19ac0ca4d1b00, 0x6ae910a4d1700, 0x6b5980a4cb880, 0x689ca0a2d3b00,
    0x58358ca4d1d00, 0x3a33b0a46b880, 0x10e0d4a1928ab00, 0x18d0e28c128b500, 0x25858758194cab00,
    0x654356118a7118c0, 0x538278d80a65a940, 0x63068b3a0a2d3b00, 0x2d5d1094d1700, 0x3431b0b453b00,
    0x5d2a0cc29ab00, 0x2704d4a719540, 0x58b580a653b00, 0x1560ab1094d3b00, 0x18d0547014d1700,
    0x3782d5d2214d1700, 0x178b83454a65ab00, 0x318ab0a65ab00, 0x6aea10a2e2740, 0x382654a719540,
    0x2b338094d3d40, 0x8c1067494d3b00, 0x18d0a38414d1700, 0x478b431761453b00, 0x178d632b0a699b00,
    0x6b9a80a2d3940, 0x54358cc4d1d00, 0x6a3550a653940, 0x14e181b1945a940, 0x10d0d1701453b00,
    0x2785d2a81929ab00, 0xb3380a4e3d48, 0x4d7380a4cb940, 0x18c16541929ab00, 0x654d506b194d1d00,
    0x570694a65ab00, 0x4c025ac14d3d08, 0x4e0ab1014d3b08, 0x178c4c68e9454ac0, 0xce084ac1454b98,
    0x9e18c161a8329ab00, 0x558134341c28ab00, 0x9e30e05a94328ab00, 0x14e18d0cc6a028a700, 0x178ca358c94d3940,
    0x1385c2c08a714ac8, 0x1a3588a719940, 0x6ae940b899500, 0x518d50a654ac0, 0x2a33b094eb840,
    0x51a540a714ac8, 0x5834ac94d3b00, 0x10e0607414cbb10, 0x1161447494d3940, 0x1785d0d8c14d3b00,
    0x52450b580a714cc8, 0x696c409699500, 0x5a2e7094cb880, 0x29ad80a659500, 0x5d2c6094d3b00,
    0x5a86b0a7118c0, 0x15612c6094d3b00, 0x9400dac14cbd10, 0x378696c281699500, 0x51a970a4cb940,
    0x563570a459940, 0x6aea20a8e2740, 0x58358ca4e1740, 0x278ca31959453940, 0x178d832b0a699b00,
    0x5a3550a6518c0, 0x517280a714ac8, 0x5c2e8c94d3b00, 0x116141b19453940, 0x27848ed8c1451cc0,
    0x1785d2c20a69ab00, 0x5d2b8094d3b00, 0x5b05d0a699500, 0xce12c0c1451b18, 0x2785d2b8414d3b00,
    0x170a8a71cd48, 0x1890257014d3b08, 0x178db05d194d1700, 0x4e12c0c14d3b08, 0x1562ce12c09828ab18,
    0x15618b023aa028ab18, 0x636b5014cb880, 0x6463a0a714ac0, 0xa3a094d3b00, 0x457114cbb00,
    0x10c6814cb880, 0x154219899500, 0x11c281699500, 0x343276128bb00, 0x685ca0a4d3b00,
    0x9ca112cbb00, 0xd270128bb00, 0x193b014d3b08, 0x56346a9899500, 0x15070169ab08,
    0x143951699b00, 0x1560c54e129ab00, 0x18d11c4c828a8c0, 0x3785cab2214d3b00, 0x6aea10a2e1740,
    0x6aab80a2cb940, 0x68a3a094e3a80, 0xad4a0a71cd48, 0x4cd4a0a65cb80, 0x1890157014d3b08,
    0x8b1752214d3b00, 0x696c419299500, 0x12a819299500, 0x11b881299500, 0x696c4c128a700,
    0x12b8112ca700, 0xe388128a700, 0x66a4741451ac0, 0x4cde14a29a940, 0x63a1150d8c0,
    0x11a8c14518c0, 0x5d2c41929ab00, 0x254c189ab08, 0x16541929ab00, 0x5a85ce14d1700,
    0x1a87014d3b08, 0x160b194d1b00, 0x58b58c1453b00, 0xec61145cb80, 0x168c14e3a88,
    0x10e0dc54129ab00, 0x15614856328b500, 0x14e058762299940, 0x18d1198d028a8c0, 0x15a2214e2740,
    0x4a355194e1540, 0x104ad14e1740, 0x58346a968a700, 0x18c12d283299500, 0x18d11b850299500,
    0x157014d3948, 0x5a356a1699500, 0x14589929ab00, 0x14e08155c34a700, 0x63406542e2640,
    0x18d0e385028a700, 0x1785d2c21949ab00, 0xb3280a6e3d48, 0x4d6540a6cb940, 0x149024ac14a2748,
    0x5d2a81929ab00, 0x16541929ab00, 0x5d06959499500, 0x2e8c14d3948, 0x12c0c149ab08,
    0x5b06b1948a700, 0xac0c1553b08, 0x14e158ae22518c0, 0x6305413259b00, 0x15612c41a259b00,
    0x18d0e2710251700, 0xb235414e3d48, 0x244c14e3d48, 0x6a14e3d48, 0x4d738814cb940,
    0x1ae6a14cb940, 0x18c16544329ab00, 0x6244a8329ab08, 0x18902551829ab08, 0x18c16544329ab00,
    0x570695945ab00, 0xec0c155ab08, 0x14e160b13299500, 0x134050329ab08, 0x4e12c09829ab08,
    0xce160b1a299b00, 0x14e1250982a2748, 0x156160aa328a700, 0x55833442c4451ac0, 0x538634305c4542c0]
private def c036_f : List Nat := [192004, 704, 64, 384, 0, 5504, 0, 1, 0, 0, 640, 1, 0, 3840, 3, 1, 0, 0, 1, 0, 0, 0, 0]
private def c036_k : List Nat := [
    0x37868d47412958c0, 0x6b1d80a4d9b00, 0x1786b1d8814d9b00, 0x502614a70ab18, 0x4d02c5014ddd08,
    0x9618910595829a948, 0x6954ac1293940, 0x6a9cb014d1ac0, 0x15d8114d9b00, 0xce1147412958c0,
    0x18d11171828a8c0, 0x6ae58c1499b00, 0x1ab7a1499b00, 0x18c12a543253940, 0x6b18b014dab08,
    0x15d8014dab08, 0x1858294dad08, 0x4e0a581829ab08, 0x1344703294b88, 0x4e135118294ac8,
    0x4d01dd18293948, 0x4386301ac264ab00]
private def c037_f : List Nat := [160, 96, 0, 0, 1, 0]
private def c037_k : List Nat := [
    0x5da5d194cab00, 0x5e1acb13299b00, 0x1786344b0a653940]
private def c038_f : List Nat := [448, 64, 0, 1, 0, 0]
private def c038_k : List Nat := [
    0x10e15d8c029ab08, 0x33813440e2054ac8]
private def c039_f : List Nat := [1, 0]
private def c039_k : List Nat := []
private def c040_f : List Nat := [2, 0]
private def c040_k : List Nat := []
private def c041_f : List Nat := [0]
private def c041_k : List Nat := []
private def c042_f : List Nat := [32767, 1170, 56685, 40, 1, 0, 32766, 262143, 32759, 32743, 4081, 4065, 4033, 1984, 1920, 768, 3, 0, 0, 0, 0, 32766, 131066, 32759, 32743, 4081, 4065, 4033, 1984, 896, 1792, 3, 0, 0, 0, 0, 255, 1020, 16375, 16294, 3968, 48, 32, 1, 0, 5848, 255, 188, 3, 1, 3, 0, 0, 131063, 2046, 2046, 1022, 126, 126, 10, 15, 15, 7, 7, 3, 3, 0, 0, 0, 0, 130982, 2036, 1012, 124, 10, 15, 7, 3, 7, 3, 0, 0, 0, 0, 130820, 992, 10, 3, 7, 7, 3, 0, 0, 0, 0, 240, 1, 1, 1, 0, 224, 1, 1, 0, 192, 1, 0, 3, 0, 0, 2, 0, 0, 0]
private def c042_k : List Nat := [
    0x1784ceaa2145a2c0, 0x4783d4a10a2ea700, 0x1784ceb40a32a8c0, 0x3999a0a2a3500, 0x696a0ca662300,
    0x697260a94a640, 0x5d1a14a663500, 0x27ad80c29c4c0, 0x18d11d42145a2c0, 0x1561550e14622c0,
    0x18d11d81145c2c0, 0x18d11988145a8c0, 0x62c3d66541462700, 0x6ae560a6a5300, 0x18d16c419462700,
    0xde3560ad223299500, 0x53863432222998c0, 0x14e18d1539082994c0, 0x1784ce94215594c0, 0x178656b80a68c640,
    0x33818b4a0a699b00, 0x630697260a34a700, 0x37866a4a0a299ac0, 0x1784d5d40a31a940, 0x651ca09455cc0,
    0x3a74a0c4d4640, 0x4d6a0ca662300, 0x697280a74a640, 0x66a4a0a299ac0, 0x5d1314a662700,
    0x550674a6a1700, 0x27ad80989c4c0, 0x18a11d2215594c0, 0x14e0caa215194c0, 0xce050761454cc0,
    0x18a11d80955c4c0, 0x18d11988145a8c0, 0x3381ca3941455cc0, 0x2784d6b10a653280, 0x27868ed60a311880,
    0x178d4c6b0a69d300, 0x2c64a0a69dc40, 0x4d6a10b45a2c0, 0x2d6b80a68b840, 0x6954a0b29c2c0,
    0x6972a0a70b880, 0x568694c4d1700, 0x394674a313880, 0x14e16a8194ca840, 0x1160d0749513940,
    0x10e0c8751463b00, 0x18d0ca701453940, 0x238678c9414d5640, 0x3386ca4a0a65d280, 0x2381d63a0a663c80,
    0x178651ca0a65ab00, 0x4cea10955a2c0, 0x4d2a60952a640, 0x3cd4a0a2e1a80, 0x599a14c45c4c0,
    0x6995a0a719880, 0x27a5a0a2e2700, 0x8e1a4a094d5700, 0x8d169c214d4640, 0x18d05ca114e1700,
    0x18d05c5014d1700, 0x4784ce942155a2c0, 0x1784ceca0a29c4c0, 0x6723a0a28d4c0, 0x4cea10a35a2c0,
    0x5d6b10a68b500, 0x5ac6b0a699500, 0x67ad80989c4c0, 0x18d1158194542c0, 0x18a12521952a2c0,
    0x18d11a8c14542c0, 0x3784d2d4c150a640, 0x178d746b0a4d1700, 0x47ab10a353280, 0x5d7380a653880,
    0x5746b0a4d1700, 0x6743d4a313880, 0x14e158aa12ca700, 0x18a125a1950a640, 0x18d09c5012ca700,
    0x278695a94129c2c0, 0x178599c14a45c4c0, 0x599c14a45c4c0, 0x6ba3a0a4e2300, 0x2735a0a2e2700,
    0x18d155621299500, 0x14e11ca1129c2c0, 0x18d1139012994c0, 0x178599c42945c4c0, 0x51a560a6a5708,
    0x59ad60a713840, 0x18d16342145d4c0, 0x109103b8151aac8, 0x18a164a194654c0, 0x178d750d614d1700,
    0x67a0a0a8e2748, 0x14e15a1614d1700, 0x8e1658194d5300, 0x8e15e1614d1700, 0x17844f5b0129c4c0,
    0x9612ca1929c540, 0x9615d16129c4c0, 0xde34e15116328c4c0, 0x558334421429d2c0, 0x538634522328c4c0,
    0xde34e11c34229c2c0, 0x960cd169cc428c4c0, 0x116189194b432a14c0, 0x14e18d1139082994c0, 0x1786729b014d1680,
    0x478676a80a4cc640, 0x158682aa0a71a8c8, 0x475a18a8622c0, 0x3ce4a094d1a80, 0x4d720ca46c2c0,
    0x694a60a52b840, 0x2ca4a09699ac0, 0x675aa0a862700, 0x68aca0a6998c0, 0x47469494d4680,
    0x18c10da19454680, 0x14e0cca118d1700, 0x18c10da19454680, 0x14e0e8b094d4680, 0x18d0d48414d1700,
    0x438659b941455300, 0x62c3d7280a74a840, 0x650472b18a2ab440, 0x178c74694a69c440, 0x678ca0a69d500,
    0x4d6a10a65a2c0, 0x2d7280b54b840, 0x6954a0969c2c0, 0x6972a0a70a8c0, 0x6ba580a6994c0,
    0x47469494d4680, 0x14e1698194d1880, 0x18d0e5611463300, 0x18d0e5609513880, 0x18d159701453880,
    0x43866b19414d5700, 0x53826b3a0a863300, 0x4381cd4a0a65dd00, 0x17858d510a65dc80, 0x47ab109553280,
    0x3d2b40952b840, 0x66aca0a2e2640, 0x5cee809553880, 0x66a5a0a2e2700, 0x6885a0a71a8c8,
    0x14e11ca094d4680, 0x18d05ca114e1700, 0x18d119a214d1680, 0x18d0e17014d1880, 0x27847ad621453280,
    0x178c74694a4d4640, 0x1d23a0a455cc0, 0x18f2a0a31a8c0, 0x5d5680a65a8c0, 0x69ad80a6994c0,
    0x474694a4d4640, 0x156118b19455280, 0x18d11d819454280, 0x18d11c8c1453280, 0x2783d2ba8150b840,
    0x1783d2ba0a313880, 0x18f3a0a313880, 0x6b2560a654a80, 0x29ad80a6998c0, 0x64c6b0a69ca40,
    0x18d0a541950b840, 0x18d0e561150b840, 0x18d0cc8c1453880, 0x278652b94129c440, 0x1785d2d60a50b880,
    0x5ceb809553880, 0x64e5a0a2e2700, 0x64c5a0a8e2708, 0x18d15562129c440, 0x14e10ca1169c2c0,
    0x18d11a70129c440, 0x6345cebd01453880, 0x5d34a0a6998c0, 0x694580a69cac8, 0x18b15dc21453880,
    0x18a165a1950b880, 0x149144ac1513888, 0x1782995b016998c0, 0x6728a0a8e2748, 0x14e1658116998c0,
    0x4d102b0169c4c8, 0x178c6a8d294d4640, 0xd61151294d4640, 0x14e158b014d4688, 0xd614d1614d4680,
    0x11618d0b2b0328b840, 0x538634361428b840, 0x538634442328b440, 0x5e34e0ebb0228b840, 0x5e18d15590328b440,
    0x9e34e15115c28b500, 0x14e18d11a91828b440, 0x5583dad2214d1700, 0x5584dad40a71a840, 0x5d2214a65a300,
    0x6953a0b50b840, 0x652ca09699500, 0x6aa560a6a1b00, 0x47ad80d4d4640, 0x18a0e03414e1710,
    0x18d15d2214d1700, 0x6346b5e50145c2c0, 0x62c0972a0a70a858, 0x27856f510a29d500, 0x5584dad80a69c440,
    0x695aa0a70a840, 0x5cea80a35a8c0, 0x5d6a10a65a300, 0x6953a0b50b840, 0x6564a09699500,
    0x5166a0a6a1518, 0x4dad80b4d4640, 0x18c1a541946c2c0, 0x18a10394145c2d0, 0x18d1658194542c0,
    0x6346b2acc150b840, 0x278675d80a2d4a80, 0x1786aa4a0a699b00, 0x57ab80a353880, 0x6a9d80a68ca40,
    0x652ca0b29c4c0, 0x6aeac0c4e1700, 0x4d4380a754a88, 0x18d16541950b840, 0x18d16541950b840,
    0x14a144ac150b850, 0x17868ab94129c4c0, 0x66aca0a2e2700, 0x68eca0a4e1740, 0x56aea0a8e2640,
    0x18d15562129c4c0, 0x18d151a21699500, 0x62807acd414e1710, 0x686ed4a71a940, 0x14a02b9414e1710,
    0x17858f5b014d4640, 0x19515eba14d4640, 0x5e18d154b0328b500, 0x178634556328b500, 0x5e18d15aac428b500,
    0x4ceaa2145a2c0, 0x3d4a10a2ea700, 0x3d2c0ca2a9500, 0x4ceb40a32a8c0, 0x11d42145a2c0,
    0x1550e14622c0, 0xe8aa145c2c0, 0x11d81145c2c0, 0x12344151a2c0, 0x672ab014ca640,
    0x68eca0a4998c0, 0xe54214ca640, 0x15562150a640, 0xe58118ca640, 0xcc8814ca700,
    0x3d66541462700, 0x16c419462700, 0x15d4214ca700, 0x689d9414998c0, 0x114a19499940,
    0x1560ed2222d1700, 0x434181a255700, 0x634380a2d4740, 0x18c111b43254680, 0x18d15a9082d1680,
    0x27847aba2148b440, 0x696b40a70b840, 0x18f2a0951a8c0, 0x494b18a713280, 0x47ab10a353280,
    0x5d7380a653880, 0x6ba580b4994c0, 0x6743d4a313880, 0x18d0e541950a840, 0x156118b1948d440,
    0x18d11c70148b440, 0x65046656314ab440, 0x6763a094a3440, 0x22a6a0a6e1700, 0x44ec18a65c280,
    0x46b4a0a2cc680, 0x8f6a0951a8e8, 0x68b5a0a6e1680, 0x2735a0a2e2700, 0x18d05d8194a1540,
    0x14e10ca1949c440, 0x18d1195014d4640, 0x27842f5b0149c4c0, 0x682d60a70b850, 0x63a5a0a6e1680,
    0x49a940b52a2c0, 0x6743d4a30b880, 0x2735a0a2e1700, 0x59ad60a70b880, 0x6ba0a0a6e1710,
    0x14e160ac14a3508, 0x18a18574151a948, 0x1ca3941455cc0, 0x68ed60a311880, 0x6ae580a6d1a80,
    0x16a8194ca840, 0xe56094a3500, 0xc8751463b00, 0xca701453940, 0x66f194149d500,
    0x64e3a0a2654c0, 0x5d5380a74b880, 0x15a14951a8c0, 0x5ca194a1500, 0xcb1514e1b00,
    0x14b5014998c0, 0x4ce942155a2c0, 0x1158194542c0, 0x11a8c14542c0, 0x4d2d4c150a640,
    0x5cc694a4998c0, 0x158aa12ca700, 0x125a1950a640, 0x9c5012ca700, 0x695a94129c2c0,
    0x599c14a45c4c0, 0x155621299500, 0x11ca1129c2c0, 0x1139012994c0, 0x8ee54151a8c8,
    0x2354151a8c8, 0x10394149c4c8, 0x23d4151a8c8, 0x6b9cb014994c0, 0x1439414994e0,
    0x11894149c4c8, 0x2b90149d4c8, 0x64f5b0189c440, 0x12ca1929c540, 0x15d16129c4c0,
    0x18b11ca4232b280, 0x634481a25c280, 0x434421a30ba80, 0x15612ca1325c280, 0x156115163253280,
    0x18d11bb0225c280, 0x18d11c4e0253280, 0x278631dac1511880, 0x64cca0a6e5440, 0x652d60a70a840,
    0x5ceb809553880, 0x64e5a0a2e2700, 0x64e0d4a6e2a40, 0x18d054a194a1700, 0x14e14d8194d1880,
    0x18d0cc7014d1880, 0x178689db014998c0, 0x398da0a6e2c40, 0x68ad80b48b840, 0x5ceca0a2e2640,
    0x6b2c60a74a8c0, 0x68e0d4a6e2a40, 0x4e0a0ac14a5cc8, 0x14b144741511898, 0x278c94149dc40,
    0x6aae80a65a8c0, 0x15b149513880, 0x5ca114e1700, 0xa98194a1ac0, 0x99701499940,
    0x27ad70148b840, 0xa541950b840, 0x9c8c148b840, 0x632a9416998c0, 0x5d2d60a50b880,
    0x6c421699ac0, 0x10ca1169c2c0, 0x8c7014998c0, 0x5cebd01453880, 0x15dc21453880,
    0x165a1950b880, 0x144ac1513888, 0x689db014998c0, 0x1658116998c0, 0x102b0169c4c8,
    0x66a8ce9513840, 0xd50e9513840, 0x160ac1513888, 0x14d159513880, 0x18a114b4330a640,
    0x634242330a640, 0x63446222ca640, 0x14e0aaac430a640, 0x18d11cb022ca640, 0x14e1591542ca700,
    0x18d1139102ca640, 0x1784c9d94145c4c0, 0x66aca094e2700, 0x5ceca0a6a3300, 0x68f4a0a6a3a40,
    0x18d0a88c1462b18, 0xcd02a8c1462b18, 0x62ea9414e1680, 0x9ca094e2700, 0xca8c14e1500,
    0x55ac4c1362700, 0x155819362700, 0x15aa214ca700, 0x5cac7414e1500, 0x154a194e2300,
    0x15ca114e1700, 0x1a9414e2708, 0x66b4b414e2640, 0x9ca294e2640, 0x9da214e2640,
    0x989414e2708, 0x14e10b94229c2c0, 0x63416222998c0, 0x6341423299500, 0x14e11394129c4c0,
    0x18d06ba842998c0, 0x18d151ac4299500, 0x18d1118e02994c0, 0x5d2b9414998c0, 0x12870149cac8,
    0x5735ac1513840, 0x166b99513840, 0x18c15d9422ca700, 0x63457622ca700, 0x18d153a842ca700,
    0x5ce51414e2708, 0x15ca014e2708, 0x14e173b022998c0, 0x134050329c548, 0x4d11076029c4c8,
    0x156115b0329c440, 0x2585b6329c440, 0x9614d62c29c4c0, 0x5386345503253880, 0x53863432c4453300,
    0x5386344284653280]
private def c043_f : List Nat := [262119, 4092, 8166, 4067, 2017, 1985, 960, 384, 256, 1, 0, 0, 2764, 4082, 8004, 448, 256, 1, 0, 2044, 8164, 8132, 240, 961, 897, 384, 256, 0, 0, 65508, 1020, 88, 6, 7, 6, 3, 3, 3, 0, 0, 0, 0, 46784, 6, 7, 3, 1, 0, 0, 0, 6016, 1, 1, 0, 0, 0, 8065, 448, 3, 1, 1, 1, 0, 0, 5504, 1, 1, 1, 0, 3968, 3, 1, 1, 0, 0, 3840, 1, 1, 0, 0, 1536, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c043_k : List Nat := [
    0x178696c6814cb840, 0x278696c60a651880, 0x278696c60a2d3880, 0x656b80a2d3840, 0x51939494cb880,
    0x563294b459880, 0x6baa60a70ca80, 0x583454b29c4c0, 0x64358ca714a40, 0x18b1469494d3880,
    0x18d0a44c14cb840, 0x47866ed50129a840, 0x650494b18a4eb280, 0x1785d6b80a4cb880, 0x49631894d3280,
    0x4d1ca0a459a80, 0x5d6b8094d3880, 0x5974a0a4d9880, 0x5546b0a65a8c0, 0x8d16e819293840,
    0x18d06388129a8c0, 0x65449616314d3280, 0x178c43394a654ac0, 0x4d6a10a65a2c0, 0x5b5418a70c4c0,
    0x5c32b0a2dd500, 0x5a33b0b453880, 0x14e1457094d3880, 0x18d1242c14d3280, 0x47847ad621453280,
    0x1785d6b80a68a8c0, 0x5d6e8094d3880, 0x6ae580a29aac0, 0x694694a69a840, 0x18d0e5819451880,
    0x18d11c8c1453280, 0x1785d6a7014cb880, 0x519ca0a8d5708, 0xc3314a714ac8, 0x1491457014d3888,
    0x1891469414d3888, 0x378d8c68a929c4c0, 0x594694a65a8c0, 0x8e1609592958c0, 0x178d746761453880,
    0x1560e8ae1453880, 0x11e34e158aa328a840, 0x538634409c28b440, 0x9d50e130b1328ba40, 0x14e18d11c8d028b440,
    0x53838b4741293840, 0x178d8c694a4d9880, 0x18f4a0a4d9880, 0x474c18a4dc280, 0x2d6e80a4cb840,
    0x6974a0a4cb880, 0x58c694a4d9880, 0x3d46b0a653880, 0x14a17581929a840, 0x18d0e28c1293840,
    0x338698a9414dd840, 0x630651ea0a2dab00, 0x54f41494d9880, 0x99ea0c29a8e8, 0x6b93a0a721a80,
    0x65a5a0a722640, 0xce0b41494da940, 0x18d0627014d9880, 0x528099e94129a8e8, 0x51a3a0a4e5708,
    0x3daca0a713840, 0x149033d4189a8c8, 0x178d898d294d9880, 0x4d083d014da948, 0xde18d062b032918c0,
    0x558234161c291b00, 0x14e18d1194e0294640, 0x178d546ae14cb840, 0x1383b8510a714a88, 0x3b8d80a714a80,
    0x4d6940b89a2c0, 0x463454a64ca80, 0x5746b0b459880, 0x3a3580a714a88, 0x4ac6b094dca80,
    0x14e1687014cb850, 0x18b0a8d614cb840, 0x278d358d614d9880, 0x6246426a0a722ac8, 0x49ac4096aa2c0,
    0x5746b0b44b880, 0x55aca0a6614c0, 0x4b9d8094dca80, 0x2ba0a0a722ac8, 0xce068b014d9950,
    0x95043d014d9950, 0x37849ac2816aa2c0, 0x5bac60a4cb840, 0x5af580a4598c0, 0x5baa60a8cb500,
    0x58c6b0a4dd300, 0x278d74676144b880, 0x178d94694a6918c0, 0x394694a651880, 0x3a3580a714a88,
    0x594694b4d9880, 0x1560e8ae144b880, 0x2789958d294d9880, 0x17859ad80a68a8c0, 0x59ad80b4cb880,
    0x3b30a0a6a2b08, 0x11616d819459880, 0x17859ad8c14cb880, 0x5030b0a7158c8, 0x189185d014eb888,
    0x178d958d294d9880, 0x4e1351014dca88, 0x5628e1a5118293b08, 0x5618a18572829a948, 0x654d8469594d4c80,
    0x666d80a71c440, 0x5a2e70a2cb500, 0x655580b50b840, 0x68ed80a2da840, 0x517580a71c4c8,
    0x6746b0a65a940, 0x4e1607414d3888, 0x14e160b194d4280, 0x53758194d1880, 0x16b8094d3880,
    0x589514d9940, 0x10c8c14d1680, 0x4d6942169a2c0, 0x12981169c2c0, 0x1118c16942c0,
    0x2d755014cb840, 0x3d6560a313880, 0xaaa214cb840, 0xa28c14cb840, 0x695c741451880,
    0x123a11851ac0, 0x11c8c1451680, 0x69745414cb880, 0x16ea214cb880, 0x2eb014d3888,
    0x5885999a942c0, 0x10454169c4c8, 0x160b1169c2c0, 0x3d46ae1453880, 0xe0741513888,
    0x168b19453880, 0x14e16b50328a840, 0x1160d08e9293940, 0x18d0e58c228b840, 0x18d11c8d028a640,
    0x4ced42129a2c0, 0x1258192aa2c0, 0x11a2c18942c0, 0x4d2c4c12aa640, 0x5974a0a4d9880,
    0x1258192aa640, 0x9c70144a700, 0x95e54189a8c8, 0x10354189c4c8, 0x23d4189a8c8,
    0x59569414d9880, 0x170b014dd2a0, 0x14e15d50129a8c0, 0x8d169d03293840, 0x18d0635182918c0,
    0x5d6a6214cb500, 0x16a6214cb500, 0x5545ce14d3300, 0x158d114dd300, 0x3a86761293940,
    0x18d1153032942c0, 0x18d11a3182942c0, 0x178d9469594918c0, 0xb3580a6dab08, 0x594694a65a8c0,
    0x10b02bb01491b18, 0x5d6a7014cb880, 0x144ac1513888, 0x16d4214cb880, 0x59459994942c0,
    0x1609592958c0, 0x5746761453880, 0xe8ae1453880, 0x14e15875424a700, 0x63440d42ca640,
    0x18a12594328a640, 0x18d11c8d028a640, 0xb9eb0149a8c8, 0x2bb0149a8c8, 0x6b5cb014994c0,
    0x23b0149a8c8, 0x18d1655032518c0, 0x63418133118c0, 0x18d11c518251680, 0x51a39414d5708,
    0x1447414d5708, 0x1401614d5708, 0x59ad8c14d3840, 0x175959513840, 0x14902baa029a8c8,
    0x624468429d4c8, 0x18910352829c4c8, 0x14902bd6029a8c8, 0x5ce8d6145a8c0, 0x1ae95945a940,
    0x14e16212b2918c0, 0x134408429d4c8, 0x4e1188a829c4c8, 0x14e16316229c2c0, 0x11616d8c22d3840,
    0x1560ea15c253880, 0x538634430345c280, 0x558530422b44c680]
private def c044_f : List Nat := [191748, 672, 64, 384, 0, 5504, 1, 0, 0, 0, 3968, 1, 3, 1, 0, 0, 512, 0, 1, 0, 0, 0, 0]
private def c044_k : List Nat := [
    0x37868aab0168b840, 0x6adaa0a8cca80, 0x1786b2d8c14ca8c0, 0x6140b0a713b08, 0x149144b014da8c8,
    0x15624e0e5118294a88, 0x39b27414cca80, 0xed6214cca80, 0x4cc6761551680, 0x18d0a588328b840,
    0x18d0a38d028b840, 0x6b2d8c14d18c0, 0x144b014d98d0, 0xd060e94d4ac8, 0x200e94d4ac8,
    0x28a214d4ac8, 0x18b15da8428b880, 0x5240903293888, 0x18a16594328b880, 0x149144958293888,
    0x14e11cac2311740, 0x538634288464a640]
private def c045_f : List Nat := [480, 96, 0, 0, 64, 0, 1, 0, 0]
private def c045_k : List Nat := [
    0x59b5d614da840, 0x14a0257602998d0, 0x116176b63293840, 0x178634575c44a700]
private def c046_f : List Nat := [128, 1, 0]
private def c046_k : List Nat := [
    0x5381340718453948]
private def c047_f : List Nat := [3, 0, 0]
private def c047_k : List Nat := []
private def c048_f : List Nat := [0]
private def c048_k : List Nat := []
private def c049_f : List Nat := [0]
private def c049_k : List Nat := []
private def c050_f : List Nat := [1489524, 8191, 65535, 16375, 8179, 8163, 4065, 4033, 1984, 896, 256, 3, 0, 0, 0, 2771, 65535, 16358, 4065, 320, 896, 3, 0, 524287, 5866, 8190, 2047, 2047, 1023, 510, 88, 127, 15, 15, 15, 7, 7, 3, 3, 0, 0, 0, 0, 262094, 2044, 2044, 2044, 88, 15, 15, 15, 7, 7, 3, 3, 0, 0, 0, 0, 16353, 496, 10, 15, 7, 3, 1, 3, 0, 0, 0, 13697, 320, 1, 3, 3, 0, 0, 2688, 3, 3, 0, 3840, 1, 1, 0, 0, 7, 1, 0, 0, 0, 0, 0]
private def c050_k : List Nat := [
    0x478676a2214d9500, 0x3786a6a10a2da700, 0x278696508a2d9700, 0x4786b5a10a64a700, 0x478656b10a68b300,
    0x378696c40a2da700, 0x199aa0a722640, 0x4a63c0b293500, 0x45a3a0a299700, 0x3d93a094628c0,
    0x17b2a0b4e2840, 0x5d5a10a662740, 0x5433b0a6a1740, 0x5833b0d693440, 0x18d12c2114d9700,
    0x18a12c219559500, 0x18d10c4c145a700, 0x27867647412914c0, 0x378696980a4da640, 0x378696c60a44a700,
    0x1785d4b10a55a700, 0x6965609293500, 0x6aa4a0a2d9680, 0x6723a0a44aac0, 0x6b1ca0a4ca300,
    0x5d5310955a700, 0x5ac6b0a4da300, 0x5d6580a4da640, 0x18d0958192a18c0, 0x18d16c8192914c0,
    0x18d11c8c12914c0, 0x278694cac1293500, 0x4383794a0a4cd300, 0x654dc16b0a4d9700, 0x695580a2d9680,
    0x3aa3c0a84b880, 0x4d6a1094da640, 0xba2a0a8dc688, 0x5c169494da700, 0x2a3394a6a3840,
    0x18912ca19293500, 0x115171611713840, 0x18d0e18c1293500, 0x43826b47412a1ac0, 0x4786723a0a44d4c0,
    0x1785d4b10a55a700, 0x6723a0a44d4c0, 0x32f4a0a4e2a40, 0x5d5310955a700, 0x58c4d4a4d9500,
    0x494694a4da640, 0x18d11d819291500, 0x18d16c8192914c0, 0x10d09a8c12a1ac0, 0x55847aa62144d4c0,
    0x178da33b0a693300, 0x43ab10a695640, 0x99ca0a693b08, 0x58169494da700, 0x6a2bd0a693840,
    0x18d0ea6095228c0, 0x11507461145c740, 0x14c11d4c144c4c0, 0x37843ad4214da640, 0x1786b1ca0a653500,
    0x5d721094da700, 0x5583d4a721880, 0x4d5d80a2d4540, 0x156068aa14dc640, 0x18d0658114d9700,
    0x18d10c5014da640, 0x6545d722214da700, 0xd6b80a6a3948, 0x5d7340a723840, 0x189142b014da708,
    0x18d16a2214da700, 0x18d16a2214da700, 0x650d582d294d9700, 0x5b04d4a2da700, 0x8e1705294d9700,
    0xce1505614dd300, 0x178db06761693440, 0x156160761693440, 0x9e3560e8acc2944c0, 0x55833450cc2944c0,
    0x538634405c2914c0, 0x9e18c1253432914c0, 0x9e18c125a432914c0, 0x14e18d11c3182914c0, 0x2785d222294d9700,
    0x62c0b91a0a722858, 0x1785d2214a2da700, 0x62c0b8aa0a722858, 0x2783baa10a2e2740, 0x52c5c3540a722858,
    0x5d2214a2da700, 0xba1a0c4dc650, 0x6b23a09691500, 0x64cc14a6a1940, 0xb8ba0b523850,
    0x6b23a09691500, 0xd6b40a722948, 0x5c3580c4dc650, 0x18c1622294d9700, 0x18a02d3014d9710,
    0x18d16a2214d9700, 0x17868ec7412944c0, 0x4386ca3a0a655300, 0x6344d7460a44c740, 0x6794a0a2e5680,
    0x5d6a1094d9700, 0x6b72609523840, 0x6794a0a2d5700, 0x6b3580a4d9700, 0x4dad80a4dc640,
    0x18d11d819294540, 0x18d16c819293500, 0x18d1658192944c0, 0x6545d714214d9700, 0x1784d6c60a68c540,
    0x994a0a64ab18, 0x5cf210a2dd500, 0xd6a60a722948, 0x5d7440c4dc640, 0x18a141b014d9710,
    0x18d1694214d9700, 0x18d16a2214d9700, 0x2783d64741293500, 0x6b6580a4d9700, 0x18d16c819293500,
    0x628512eb014d9710, 0xb4518a722858, 0x10a145d014d9710, 0x14a1401614d9710, 0x9e18d16c843293500,
    0x27862c3a65293500, 0x1786345a63293500, 0x5e18d16c843293500, 0x634196278145a700, 0x696a8094da640,
    0x6a6a1094da700, 0x64e3a0c291b00, 0xb9aa0a723888, 0x58345494da700, 0x14e111a214da640,
    0x1561455094da700, 0x18d0644c145a700, 0x654486c4314da640, 0x2674a0a6cab00, 0x2d6910a2da700,
    0x69650894d9700, 0x696260d44a700, 0x6aa4a0a2d9680, 0x5d221494da700, 0x5c8674a723280,
    0x2d2ca0a2da700, 0x15616a1094da700, 0xce08876149cc40, 0x4d1358114dc640, 0x18d1218814da640,
    0x37869654c144a700, 0x697260954a700, 0x6b5160a323880, 0x6723a0a291ac0, 0x6b4b10a693300,
    0x3d6b10a291700, 0xb93a0a723888, 0x5c355094da700, 0x4a34aca293940, 0x14e181b114dc640,
    0x15614551944a700, 0x18d0e468144a700, 0x2783d2c41954a300, 0x4474a0a6cca80, 0x395cc09893440,
    0x64e4a0a2d9a80, 0x676910a6d1500, 0x3d6b10a253500, 0x5d221494da700, 0x5cc6b0a6d1500,
    0x5b3580a2da700, 0x18a0e581954a300, 0x15616a1194ca300, 0x18d0e28c148b300, 0x178db05ca14da640,
    0x1ced80a6e1880, 0x3a3394a263880, 0x397580a2e9680, 0x656960c499700, 0x4a34aca253940,
    0x6b0694a2d9680, 0x5a3380a763888, 0x58c6b0a6d1b00, 0x10e0a074149d708, 0x18d02c8814da748,
    0x4c6aa214da640, 0x655d10a653300, 0x2d4d10a2da700, 0x573a0a723888, 0x18d8114dc640,
    0x1551094da700, 0x8895948c740, 0x10d8114dc640, 0x1214c151a640, 0x395c381893440,
    0x119a21693440, 0x12c609693500, 0xe3841893440, 0x66a4741291ac0, 0x654d10a4d9700,
    0x29a3a0a25a700, 0x5d2314a45a700, 0xa3a0949d700, 0xe5819291500, 0x16c8192914c0,
    0x1198c12944c0, 0x6961a114d9700, 0x6962a0a2da700, 0x129a114d9700, 0x12c2114d9700,
    0x1142c1499700, 0x69654c144a700, 0x5a3270a559700, 0x8276125a700, 0x12c41944a700,
    0xe468144a700, 0x6ae47412914c0, 0x5d2114a4da700, 0xec819291540, 0x1a3a112a1ac0,
    0x1238c12914c0, 0x5d2262945a700, 0x16442945a700, 0x2d5014da708, 0x16d2214da700,
    0x5c86ae1499700, 0x170b114d9700, 0x1685014da708, 0x168b114d9700, 0x5b05ce1693440,
    0x120741693508, 0x160b19893440, 0x18d1154433118c0, 0x63442232914c0, 0x63430e12944c0,
    0x15616941c3114c0, 0x18a068d5c2544c0, 0x18d11d6423118c0, 0x18d1238c82914c0, 0x47866a47414552c0,
    0x6aa4a094d9680, 0x6723a0a28d4c0, 0x44f4a0a68c2c0, 0x5b9510a2da700, 0x5ac6b0a699500,
    0x5d4598b4e2640, 0xcd1b56095228c0, 0x8d1358194542c0, 0x10d0ea8c1453300, 0x378652d8c144a700,
    0x6564a094da640, 0x6723a0a291ac0, 0x2774a0a68b300, 0x6b5460a363880, 0x6aa580b4d9a80,
    0x574298a74b880, 0x14e05076145a700, 0x18d11581944c680, 0x18d15470144a700, 0x17855a962155a700,
    0x6794a094e5680, 0x5d5310a359700, 0x6b5460a363840, 0x6794a094d5700, 0x6b1d80a699b00,
    0x57aa80a763840, 0x149142b014dc688, 0x189145b014da708, 0x8901eb014d4748, 0x678c9414d5640,
    0x114a094dc680, 0x1b1a214d4640, 0x5c5014d1700, 0x4d2ca192914c0, 0x5d6580a4da640,
    0x1254193114c0, 0x125a192914c0, 0x11c8c12914c0, 0x2d2d4c184a700, 0x672d80a4d1700,
    0x158aa12ca700, 0xa541984a700, 0x9c5012ca700, 0x69539414cc280, 0x66e4a0a2d5500,
    0x654214d9740, 0xdca114cd300, 0xd39014ca300, 0x6b644c1353500, 0x15d421353500,
    0x16c819293500, 0x15d621293500, 0x6b94b014d9680, 0x186b014da708, 0x110b014dd688,
    0x1dd014d4748, 0x55acb014da640, 0x1a0b014da748, 0x102d014d4748, 0x18d08ab032a18c0,
    0x634480b2944c0, 0x634521c28b500, 0x14e11c7412944c0, 0x10d1b1b0328b500, 0x11508ad03299940,
    0x10d0d531828b500, 0x178db04d5948b500, 0x1a3394a663880, 0x1d2d80a6d1700, 0x12318a753b08,
    0x5b04d4a6d1700, 0x18b103b0148d518, 0x47aa62144d4c0, 0x8474949c740, 0x11d4c144c4c0,
    0x1ceba21499500, 0x5d7310a653500, 0xa581948b300, 0xde8114cc340, 0x6b701499500,
    0x5d722214da700, 0x142b014da708, 0x16a2214da700, 0x16a2214da700, 0x5b06959499500,
    0x1609514d9700, 0x160959499500, 0x5b06761693440, 0x160761693440, 0x1561587542542c0,
    0x33450cc2944c0, 0x33450d42542c0, 0x18d1252833114c0, 0x18c125a432914c0, 0x18d11c3182914c0,
    0x178695b9414544c0, 0x6b6580a699700, 0x18d1288c1454558, 0x6b658c1293500, 0x16c819293500,
    0x58b09a94d9680, 0x84b014da708, 0x150b014d96a0, 0x18d16c50328b300, 0x634541c28c2c0,
    0x434581328b300, 0x14e0e474228b300, 0x18d09c51828b300, 0x512eb014d9710, 0x145d014d9710,
    0x1401614d9710, 0x18d16c843293500, 0x62c3aa5253500, 0x6345a63293500, 0x18d16c843293500,
    0x57a8d614e2640, 0x160b014da708, 0xcd16519c2914c0, 0x13441032944c8, 0x4e12d1182944c8,
    0x14e16412b2914c0, 0x538634522344a8c0, 0x14e18d10b4628c0, 0x55833457014628c0, 0x5584344a2344a2c0]
private def c051_f : List Nat := [1048543, 11728, 2033, 1729, 320, 896, 0, 0, 0, 16380, 65516, 32742, 2033, 2017, 1985, 960, 896, 768, 0, 0, 0, 0, 2764, 8167, 4034, 320, 384, 1, 0, 4094, 32744, 4082, 8135, 2017, 1985, 448, 896, 256, 1, 0, 0, 2046, 16366, 8164, 8135, 240, 961, 897, 384, 256, 0, 0, 262126, 2046, 2046, 2046, 120, 127, 15, 15, 15, 7, 7, 3, 3, 0, 0, 0, 0, 46912, 7, 7, 1, 3, 0, 0, 0, 65479, 1016, 1016, 1016, 7, 7, 7, 3, 3, 3, 0, 0, 0, 0, 8161, 240, 7, 7, 3, 3, 0, 0, 0, 0, 8129, 480, 7, 3, 1, 1, 1, 0, 0, 8065, 448, 1, 3, 1, 1, 0, 0, 3968, 3, 1, 1, 0, 0, 3840, 1, 1, 0, 0, 1536, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c051_k : List Nat := [
    0x178d19394a4e3840, 0x3d13a0a2e2840, 0x51aa8ca2e2940, 0x51958ca463940, 0x18d15942129a700,
    0x18d11988129a700, 0x53835a35412a3840, 0x6240b33a0a4e3888, 0xb93a0c4e3888, 0x581e94a29a700,
    0x14e113a112e3840, 0x18d0d46812a3840, 0xd2a60aae3948, 0x1511a27414e3888, 0x178d8344e929a700,
    0x4a358ca4eb840, 0x4e0e054189a708, 0x14e143951899700, 0x9e356143aa129a700, 0x14e18d06331029a700,
    0x4782c6d6214cb500, 0x238398ca0a655700, 0x1785ca314a2e3880, 0x263194b45a940, 0x696b08c299700,
    0x694a60ca8a700, 0x6ca4a0a651ac0, 0x5d1a14c29a700, 0x5c8694a7142c0, 0x38b580a653b00,
    0x4d1738114cb940, 0x8b14ea214cb880, 0x4d0ae8194ca940, 0x14c0a1ac14cb500, 0x3782d5d22145a700,
    0x2786714a0a68d2c0, 0x178d62654a6a18c0, 0x6aea10a299700, 0x6b8a80aacb880, 0x6523a0945ea80,
    0x6b93a0a31c680, 0x543570d4e3280, 0x3bb440a68c740, 0x14e0cca1151c640, 0x18c0aba0951c680,
    0x1150b181945c540, 0x18d0a384145a700, 0x278696c611299700, 0x178696c60a45a700, 0x3b1318a2e2840,
    0x47ac60a469500, 0x6b940ca2e2940, 0x661cd4a4e1540, 0x4a3474a45a700, 0x18d12b811299700,
    0x18d0a3881299700, 0x378694c4c1a8a700, 0x178da3570a4e3280, 0x376318a461880, 0xb33a0a4e3888,
    0x5a3570a4e3280, 0x5a3570a4cb880, 0x18a129819a8a700, 0x18d0e188168a700, 0x3386ca4741459a80,
    0x1784ce314a29a940, 0x5d1c14a29a700, 0x5ac6b0a6a22c0, 0x3d2d80a653500, 0x8e1a3a21459a80,
    0xcd12a8c1459880, 0x1785d1c42929a700, 0xd6560a4e3948, 0x6d6560a4e3840, 0x189023d4189a708,
    0x18a16ba2129a700, 0x178da86ae14e3280, 0x5ac6b0a6628c0, 0x4d1607814e3888, 0x8e1689594e1880,
    0x178a9468e945a700, 0x15611d81145d700, 0x10d01e8c152aac8, 0xde35615d42129a700, 0x9d4ca188cec29a840,
    0x5e04d13570229c640, 0x14e18d12171029a640, 0x2786ad580a659880, 0x178d19d50a699b00, 0x6b5a80a659880,
    0x3ca3a0c451700, 0x51a274c29a700, 0x519d50a65ca80, 0x18c14d419463880, 0x18d0e3441463880,
    0x178676a7014518c0, 0x6240ba3a0a89a708, 0x6d23a0a459a80, 0xb94a0b4e3888, 0x5a2e70a29a700,
    0x5a3570a4cb880, 0x156142b19451700, 0x18d11c4c14518c0, 0xd2a60aae3948, 0x1490227414e3888,
    0x278da354e129a700, 0x5a3570a4e3840, 0x10e145711699b00, 0x9e34e1452e229c640, 0x538634031a28c740,
    0x14e18d0e18d028a700, 0x3784c6d6214d3440, 0x6240ab3a0a8e3888, 0x3963c09513440, 0x48b4a0a659680,
    0x696c0c94d1500, 0x3d6910b453500, 0x5d3214969a700, 0x2504d4a719740, 0x4cad80a653980,
    0x8d0758194e1880, 0x15616b1094d3500, 0x18d1218c14d3440, 0x6343953981313440, 0x178d81694a699700,
    0x695d80a459680, 0x6ae910b4d1500, 0x6b4b80a4cb880, 0xb94a0a71c688, 0x5c34acc4d1500,
    0x3a23d4a463880, 0x14e0a3a212d3440, 0x18d0e2701313440, 0x17864e4741459a80, 0x478656910a699700,
    0x278696c20a69a700, 0x2785d1c14a29a700, 0x696c0c94d1500, 0x3d6b109453500, 0x5d3414969a700,
    0x5a85d0a699700, 0x2d2d80a65a700, 0x14e0a3a19461880, 0x18d1238c14514c0, 0x378696c2194d1500,
    0x178d83454a65a700, 0x6b5110a65a700, 0x6b2a0ca2e2940, 0x2822d4a719740, 0x696c6094d3500,
    0x18c12d2194d1500, 0x18d11b8414d1500, 0x4783d6b221453500, 0x178da3550a699700, 0xb93a0a8e3888,
    0x5c34acc4d1500, 0x6a3550a68b940, 0x14e1843594e2840, 0x18d0e18c1453500, 0x2785d1c42929a700,
    0xd6560a4e3948, 0x5a3560a8e3850, 0x18a16382929a700, 0x654dd069594d1500, 0x5b06b0a65a700,
    0x14e160b194d1500, 0x4b1751014d3508, 0x178cac68e94544c0, 0xce1458c1454558, 0x9e18a0e5b0328a300,
    0x538634381a28c340, 0x9e35616b42328a300, 0x14e18d0dc71028a300, 0x2781ced7014e1880, 0x378656b80a2e3880,
    0x378aa3194a6628c0, 0x1782d21a0a72aac0, 0x6a357094d3840, 0x6cad80a659880, 0x656a609899700,
    0x2a33b094cb940, 0x4a8694a659880, 0x6d656094e3880, 0x5c86b0a7142c0, 0x116163a094d3940,
    0x14e198ae14e9880, 0x278ba26669463880, 0x178d834a8a699b00, 0x4a2654a659880, 0x6ae940a899700,
    0x517150a65ca80, 0x3a23d49463880, 0x417440a6acac8, 0x58358cd4d3300, 0x14e1087414e3850,
    0x156144ac94e3880, 0x178db06ae1459680, 0x478656960a899700, 0x278da3584a6a28c0, 0x6245a3580a6a28c8,
    0x6555609899700, 0x5a357094d3840, 0x2d2d80a6614c0, 0x5a3580b4e3888, 0x5886b0a69d300,
    0x14e104741459710, 0x18d01d8c14618d0, 0x47865552c1899700, 0x506e70a4cb940, 0x561dd0a459940,
    0x66f220aae2940, 0x563570a4e1940, 0x278ca26359453940, 0x178d82e50a699b00, 0x5a3550a659880,
    0x41a2a0a6acac8, 0x583570b4d5300, 0x116144a59453940, 0x278db03ba1459680, 0x5245c26a0a6a28c8,
    0x5a3560c4e3888, 0x5b05d0a69a300, 0xce12c0c1451b18, 0x6245a357014e3888, 0x170b0a71c350,
    0x18902cac14e3888, 0x178db06b194d3300, 0x4e1287014d3b08, 0x5634e11c0a829a708, 0x5e356160b132a2640,
    0x47865696214d3300, 0x4a5ac098d3500, 0x35a3a094e1880, 0x6b5310a2cb500, 0x676a10a659500,
    0x6b940ca2e2940, 0x4622d4a71a340, 0x656b80b454780, 0x18d0a96214d3300, 0x8c1063594d1b00,
    0x18d1117014d3300, 0x4782d6962145a700, 0x6aab80a2d3840, 0x29a3a0951a640, 0x6b5310a299700,
    0x3d6a10a68b300, 0x6b13a0a2e3880, 0x5c1dd0b4d5300, 0x3a3294a6a3840, 0x14e08566155a700,
    0x8c186359454740, 0x18d0a330145a700, 0x6240ab39414e3888, 0xba3a0a31c650, 0x6aa3a094e3880,
    0x6b940ca2e1940, 0xb9ca0a2e3850, 0x6aa3a094e3880, 0xc694a71c350, 0x3d7280a663940,
    0x1490147414e3888, 0x1890147414e3888, 0x1491947414e3888, 0x3963581313440, 0x11aa212d3440,
    0x12a6098d3500, 0x1457112d3840, 0xe4681313440, 0x48b4741459680, 0x656b10a299700,
    0x27a3a0a2e2840, 0x5d3314a29a700, 0xa3a094e3880, 0xa5819461680, 0x12a819459940,
    0x1228c1459680, 0x6969611899700, 0x696c60a45a700, 0x12d611299700, 0x12b211899700,
    0x113501299700, 0x694d4c188a700, 0x5a2e70a4d3300, 0xc3aa130a740, 0x12941988a700,
    0xe350128a700, 0x6ca4741451ac0, 0x4cdc14a29a940, 0xea819461940, 0x123a1150d2c0,
    0x12a8c14518c0, 0x5d3262929a700, 0x16342929a700, 0x2354189a708, 0x16b42129a700,
    0x5a85ce14d3300, 0x150ae14d3300, 0x1a87014d3b08, 0x170d194d5300, 0x2d2d8c145a700,
    0x15ca1145c740, 0x150b19454780, 0x18c065ac2299700, 0x634340c29a700, 0x634411a2a1740,
    0x15616a62129a700, 0x18c10da8328a700, 0x18c065742299700, 0x18d12189829a640, 0x519394a4e3840,
    0x15c211899700, 0x11c281499700, 0x3432761253b00, 0xaf4a0a51c688, 0xd4a1131c640,
    0xd2701253b00, 0x19a94151c688, 0x54344e9899700, 0xe054189a708, 0x143951899700,
    0x18d12a8c12d3500, 0x18d0e2708313440, 0x4786569621499700, 0x6b5310a25a700, 0x676a10a6ca300,
    0x6b940ca2e2940, 0x661694a6e1540, 0x4a3474949a700, 0x18d12981949a300, 0x18d113301499700,
    0x278696c64149a700, 0x3d6340a2e9b00, 0x3d6c40a661780, 0xb94a0a6e3888, 0x5a2e70949a700,
    0x5a3588a6e3840, 0x15614531948a700, 0x18c09d2c14cab00, 0x2785d1c22949a700, 0x6b2a0ca2e1940,
    0xb8ca0a6e3850, 0x6ae3a094a28c0, 0xd6540a6e3948, 0x4d6540a6cb940, 0x18902bb0149a708,
    0x18d16b22149a700, 0x696c611299700, 0x696c60a45a700, 0x12b811299700, 0x1128c1299700,
    0x69698c148a700, 0x5a3570a499700, 0x12981948a700, 0xe330148a700, 0x6ca4741459a80,
    0x4ce314a29a940, 0xe3a114618c0, 0x12a8c1459880, 0x5d1c42929a700, 0x2bb0149a708,
    0x16ba2129a700, 0x5a85ce1499700, 0x16870149a708, 0x160b19499b00, 0x6d2d8c148a700,
    0x12c6114cbb00, 0x1d8c14a28c8, 0x14e0d39413144c0, 0x156148563253500, 0x14e158ae22518c0,
    0x18d05c8d03114c0, 0x178696c4c145a700, 0x51ab84a6a3940, 0x6a6560a6a3940, 0x6b2b20a6a3940,
    0x583474a6a1740, 0x50f2b0a6a1740, 0x1616114e3840, 0x10c4c145a700, 0x676b421459500,
    0x5ce910a6a2740, 0xec6114618c0, 0x11b881459500, 0x1622194e2940, 0x1622194e2940,
    0x3a354e14e1540, 0x144ad14e1940, 0x144a994e1540, 0x58328e951a640, 0x18c12d2c2299700,
    0x18d12b842299700, 0x18d112858299700, 0x178da354e1499700, 0x6a6560a6e2940, 0xbab80a6e2948,
    0x5a3570a6628c0, 0x14b01ab014a1958, 0x3d6a621451700, 0xb33a0a6a28c8, 0x1455194518c0,
    0xe28c1451700, 0x227414e3888, 0x227414e3888, 0x5a354e1499700, 0x145711699b00,
    0x5a354e14cb880, 0x144a99463880, 0x14e14529c28a700, 0x634065431a640, 0x18d12988328a700,
    0x18d0e18d028a700, 0x1785d1c22949a700, 0xd6540a6e3948, 0x5c26a0a6e3850, 0x149024ac14a2748,
    0x5d1c22949a700, 0x16322949a700, 0x5b06b1949a300, 0x1d8c14a28c8, 0x12c0c149ab08,
    0x5b03ba149a640, 0x12c0c14aa708, 0x14e158ae2259880, 0x530541330c2c0, 0x15615d422259700,
    0x18d0e2518251700, 0xd654c14e3948, 0x2c4c14e3948, 0x40a94e3948, 0x5a357014e3850,
    0x2cac14e3850, 0x18c16328529a700, 0x624574429a708, 0x18902baa029a708, 0x18a16ba4429a700,
    0x5b06b1945a700, 0xec0c14eab08, 0x14e160b1a299700, 0x134308429a708, 0x4e15d0a029a708,
    0x10e168762299700, 0x14e11c0a829a708, 0x15616076231a640, 0x53863428446514c0, 0x538634309c2544c0]
private def c052_f : List Nat := [524174, 4088, 4067, 2017, 1985, 960, 896, 0, 0, 0, 0, 4088, 4067, 2017, 1985, 960, 384, 256, 1, 0, 0, 4088, 4064, 2017, 1985, 448, 896, 256, 1, 0, 0, 46912, 7, 7, 1, 3, 0, 0, 0, 8161, 240, 7, 7, 3, 3, 0, 0, 0, 0, 8129, 480, 7, 3, 1, 1, 1, 0, 0, 8065, 448, 1, 3, 1, 1, 0, 0, 3968, 3, 1, 1, 0, 0, 3840, 1, 1, 0, 0, 1536, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c052_k : List Nat := [
    0x4786aa4741299680, 0x4786b23a0a45a640, 0x1785d6b10a45a700, 0x6b23a0a45a640, 0x42f4a0a4daa40,
    0x5d6b10a45a700, 0x5ac5d0a4d9500, 0x5b36a0a4cb500, 0x18d1aa819299940, 0x18d1228c1299680,
    0x5583b2c611473c40, 0x178da2bd0a693300, 0x1b2c0ca6b1c80, 0x1eb0a693b08, 0x5a2ad0b4da300,
    0x3a33b0a293940, 0x18d0ec611463840, 0x18d1244c145a640, 0x3586d2d8114cb300, 0x6306b33a0a653500,
    0x5d6a10b45a700, 0x553560a721680, 0x6d2d80a2d3500, 0x18d05d8114e18c0, 0x10d06b8814e14c0,
    0x1785d6a62145a700, 0xd7380a6a3948, 0x5d6b80a6a3840, 0x18a16d62145a700, 0x18d16b42145a700,
    0x178dac55a14da300, 0x68c6b0a2dab00, 0x14a158ba14da300, 0x4c025a814dad08, 0x258eb047a96a2640,
    0x960cd1b58c12a28c0, 0x9614c166a4329a300, 0x14e18d122858299680, 0x478656474129a640, 0x4784d6b10a459680,
    0x6306573a0a85a700, 0x6b23a0a459680, 0x6764a0a4cb280, 0x6b6c60a463880, 0x5974a0a4d9880,
    0x5746b0a4cb880, 0x8d1b5819293840, 0x18d1148c129a640, 0x478696a701459680, 0x178ba3394a6a2840,
    0x696b80a68a2c0, 0x8f4a0a69ab08, 0x5a34aca89a300, 0x2a3294b4e3840, 0x14a17560951c680,
    0x18d1244c1459680, 0x478672d5014cb280, 0x6306973a0a6544c0, 0x6b6a60c463880, 0x67ad80a2d3500,
    0x394674a714440, 0x14e158aa14cb300, 0x18d11c8814cb280, 0x1786b6a8c1463880, 0x6b6c60a899700,
    0x6833a0a6acac8, 0x14901e9414e3888, 0x18d16c419463880, 0x278ca868e929c680, 0x5745d0a4e3840,
    0x4d1068c189a748, 0x178a7465294e3840, 0xd6168aa14cb880, 0x11e34e150acc29a700, 0x538634505c28a700,
    0x9618c1a534328a700, 0x14e18d1542e028a700, 0x178691474129d680, 0x5d6b10a459700, 0x6b6c60a463840,
    0x6994a0a2dd880, 0x6b1d80a4d9b00, 0x57ad80a4e3840, 0x18d16a8192a3880, 0x18d19581929a940,
    0x2785d6a621459700, 0x1785d6b80a6a2840, 0x994a0a64ab18, 0x5cf210a2dd500, 0xd7380a6a2948,
    0x5d6a80b4e3840, 0x18d16b421459700, 0x18d16b421459700, 0x2786b6a8c1463840, 0x62c0b3580a691b18,
    0x57b310a295700, 0xb3580b4d9b10, 0x682c60a6aca88, 0x14a1458c1463850, 0x18d16c419463840,
    0x33869947412958c0, 0x6b1ea0a4d9b00, 0x57aca0a4e3840, 0x18d1558192a28c0, 0x6280b1eb014d9b10,
    0x940d4a70c558, 0x10a02bb014d9b10, 0x4c02c5414ddd08, 0x17857ad5014e3840, 0x18a1459414e3850,
    0xde10901572829a708, 0x63452409182a2748, 0x9618914576029a708, 0xde10901572829a708, 0x4d2c4193514c0,
    0x5b36a0a4cb500, 0x1254193514c0, 0x1238816514c0, 0x4d139414cd280, 0x4c9ca0a2ddc80,
    0x10ca114ddc40, 0x1147014ca2c0, 0x6b654c1313500, 0x16c419853500, 0x59569414d9880,
    0x170b014dd2a0, 0x15d014da948, 0x10e11474129d680, 0x8d1b1b03293840, 0x18d0635182918c0,
    0x178cb068e949a640, 0x6a3384a763880, 0x4b0694a6cb280, 0x80694a6d3b08, 0x5945d0a6d3300,
    0x3b2c611473c40, 0x5a33b0a693300, 0xec611463840, 0x1244c145a640, 0x68ed70148a2c0,
    0x5d6b10a653500, 0x5d8114e18c0, 0x1238c148a2c0, 0x5d6a62145a700, 0x16d62145a700,
    0x16b42145a700, 0x5b0695949a300, 0x158d114dd300, 0x168b1949a300, 0x4b068e949a640,
    0x18d1258832514c0, 0x18c1255432514c0, 0x18d1238d02514c0, 0x178d9469594918c0, 0x686d80a6dc440,
    0xb3580a6dab08, 0x594694a6ca8c0, 0x10b02bb01491b18, 0x17658194b1c80, 0x2166a0a6e28c8,
    0x658194918c0, 0x5d8c14a1680, 0x6b6a8c1463880, 0x1458c14a3888, 0x16c419463880,
    0x59469594918c0, 0xc58c14a3888, 0x574676148b880, 0x168b1948b880, 0x14e15875424a700,
    0x63440d425a640, 0x18d0a528330a700, 0x18d09c6a024a700, 0x630695e7414544c0, 0x6b6580a699700,
    0x3daca0a6a3840, 0xcd0858c1462958, 0x6b62cc1313500, 0x15d4212d3500, 0x6b5cb014d14c0,
    0x83b014e28c8, 0x16d8194d1500, 0x4760d294d3440, 0x16d1014d3460, 0x18d05d5032a1940,
    0x63418132a18c0, 0xce12474228d2c0, 0x18d11471828a2c0, 0x512eac1519710, 0x144ac1519710,
    0x144629519710, 0x7461294e3850, 0x28819563850, 0x18b15da84253500, 0x6345a9c253500,
    0x18d16c503253500, 0x18d15d4c4253500, 0x5728ba14cb500, 0x1ae1014e3548, 0x4d186b182a28c8,
    0x13408d02a3948, 0x4e135118294ac8, 0x4d01dd18293948, 0x14e1a312829a708, 0x18d16c1332a2640,
    0x53863445016544c0, 0x53863458226614c0]
private def c053_f : List Nat := [32705, 992, 961, 897, 384, 0, 0, 5568, 11, 1, 1, 1, 0, 8065, 960, 3, 1, 1, 1, 0, 0, 3968, 3, 1, 3, 0, 0, 1792, 0, 0, 0, 512, 0, 3, 0, 0, 0, 0, 0]
private def c053_k : List Nat := [
    0x558ea357094e3880, 0x1386c2a80a714ac8, 0x1a3294a7118c0, 0x1a214a71ca88, 0x58347494d5700,
    0x1161447494d3940, 0x6545d0e8c14d5700, 0x5242c3580a72a8c8, 0x5d346094d5700, 0x594694a7114c0,
    0x18c105ac14cb310, 0x62408067294d3b08, 0xa3408a71cd48, 0x1891057014d3b08, 0x178d945ce14d3300,
    0x15618b103aa028ab18, 0x696a7014cb280, 0x6a5ca0a7144c0, 0x12d6114cb300, 0x1246814cb280,
    0x13b014d3b08, 0x5833529699500, 0x1458d1899700, 0x18c12d4c129a700, 0x63408d12a3940,
    0x18d11a31828c4c0, 0x1785d6b2214d3500, 0xd5580a71c748, 0x4d5580a65c740, 0x1891457014d3508,
    0x18b16d2214d3500, 0x5d5e42129a700, 0x14550169a708, 0x16b42129a700, 0x57457a14d1500,
    0x168ae14d1500, 0x2ac3ba145a940, 0x858c14e3888, 0x1560a856328b300, 0x13451132a3840,
    0x18d05d8c22a18c0, 0x18d1238d028a2c0, 0xd656814e3948, 0x2c6814e3948, 0x2c6814e3948,
    0x5d666814e3840, 0x1457014e3850, 0x1891454e029a708, 0x5240ae029a708, 0x52406a029a708,
    0x18d16b44429a700, 0x18d16b44429a700, 0x594695945a700, 0x14e160b1a299700, 0x14e160b1329a300,
    0x156160a9c29a640, 0x55852c31518544c0, 0x55852c314a8542c0]
private def c054_f : List Nat := [27393, 640, 384, 1, 640, 1, 1, 1792, 1, 1, 0, 3, 1, 0, 0, 0]
private def c054_k : List Nat := [
    0x6285165d014d9710, 0x6b0614a70ab18, 0x14a144b014d9710, 0x961491709582a28c8, 0x6342240b032a3888,
    0x5165d014d9710, 0x144b014d9710, 0x18d16c503253500, 0x62c3aa5253500, 0x6ae0b014e2ac8,
    0x15d8014e2cc8, 0x4d083b182a28c8, 0x1304a032944c8, 0x4e0a581829ab08, 0x538634582264b280,
    0x14e18d09384c2c0, 0x5585304a8264b300]
private def c055_f : List Nat := [5376, 1792, 0, 0, 0, 3, 0, 0, 0]
private def c055_k : List Nat := [
    0xa269414cab18, 0x14a144b18299710, 0x14a14062c299710, 0x27862c3a8ca53500, 0x1786345a8c653500]
private def c056_f : List Nat := [7680, 512, 0, 1, 0, 0, 0]
private def c056_k : List Nat := [
    0x10e15d8182a2cc8, 0x53813444206544c8]
private def c057_f : List Nat := [7, 1, 0, 0, 0]
private def c057_k : List Nat := [
    0x9d54e18d10c68a2c0]
private def c058_f : List Nat := [0]
private def c058_k : List Nat := []
private def c059_f : List Nat := [0]
private def c059_k : List Nat := []
private def c060_f : List Nat := [0]
private def c060_k : List Nat := []
private def c061_f : List Nat := [4194280, 4675, 32504, 32297, 832, 1, 0, 4095, 16380, 16365, 16359, 16325, 2017, 1985, 448, 384, 768, 1, 0, 0, 262140, 2047, 2047, 1021, 127, 125, 15, 15, 15, 3, 7, 7, 3, 0, 0, 0, 0, 524253, 8188, 2046, 2046, 1022, 127, 125, 15, 15, 15, 3, 7, 7, 3, 0, 0, 0, 0, 131047, 2044, 2044, 2044, 252, 15, 15, 15, 7, 3, 7, 3, 0, 0, 0, 0, 131013, 2040, 1016, 15, 15, 15, 7, 3, 7, 3, 0, 0, 0, 0, 16353, 1008, 15, 15, 3, 3, 3, 3, 1, 0, 0, 16321, 480, 15, 3, 1, 7, 1, 1, 0, 0, 16257, 448, 1, 3, 7, 3, 0, 0, 0, 3968, 1, 3, 1, 0, 0, 3840, 3, 1, 0, 0, 7680, 3, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c061_k : List Nat := [
    0x37847ab2215514c0, 0x3783ba540a2e2740, 0x4c6a10a75a640, 0x696a0ca662300, 0x3a33b09453500,
    0x6723a094554c0, 0x59a214a65a700, 0x5c86b0a699700, 0x2b9d80c29c540, 0x1561690e15114c0,
    0x18911d6215514c0, 0x18d1198c14544c0, 0x278695a9412998c0, 0x1786ae4a0a45a2c0, 0x6240766a0a4e2708,
    0x4d2d0ca4622c0, 0x599c14b4544c0, 0x6aa3a0a4e5300, 0x575ea0a4e2840, 0x10e11ca11299ac0,
    0x18d08aa21699700, 0x18d1147012994c0, 0x65459ae8194544c0, 0x513680a69d708, 0xc9130d4151a8c8,
    0x18d1658194544c0, 0x9e18d15d4c428c2c0, 0x558334561428c2c0, 0x14e18d1146602994c0, 0x27857ad2214d1700,
    0x648572c18a35a700, 0x17859ad40a71a840, 0x6762a0a2e2700, 0x5d2214a65a300, 0x694ba0b513840,
    0x59a214a65a300, 0x6953a0b50b840, 0x652ca09699500, 0x6aa660a6a1b00, 0x47ae80d4d4640,
    0x1890c4d414e1710, 0x1890eda214d1700, 0x17868ab94129c4c0, 0x178652ca0a65a300, 0x2786563a0a662300,
    0x2785ced80a4cc640, 0x5d5d80b4542c0, 0x6b2960d513840, 0x695ca0a45c2c0, 0x696e60a50b840,
    0x3c9ca0a2e2b00, 0x6af4a0a4e1700, 0x56aea0a8e2640, 0x18d15562129c4c0, 0x18d151a21699500,
    0x1785d5bb014542c0, 0x62c0972a0a70a858, 0x3381774a0a899580, 0x5584dad80a69c440, 0x694aa0a71a840,
    0x5d7210a65a300, 0x6953a0b50b840, 0x6564a09699500, 0x5166a0a6a1518, 0x67ad80c4d4640,
    0xca130d4145c2d0, 0x18a103d4145c2d0, 0x18d1658194542c0, 0x2786b2d2c1513840, 0x378694aa0a719880,
    0x1786aa3a0a6a1b00, 0x6b6b80b4542c0, 0x6a8d80a69ca40, 0x2d1ca0a29cac0, 0x6aed80c4d1700,
    0x4d4280a75ca88, 0x18d165219513840, 0x18d165219513840, 0x14a044ac1463950, 0x278695b9414542c0,
    0x55869ad80a69c440, 0x6953a0a70a840, 0x695aa0a31a8c0, 0x5166a0a6a1518, 0x69ad80b4d4640,
    0x18a10394145c2d0, 0x18d1658194542c0, 0x378696d4c150b840, 0x178656380a6a9b00, 0x68eba0a313880,
    0x676d40c4e1700, 0x4d4380a754a88, 0x18d12d41950b840, 0x18d16541950b840, 0x2782d1394129cac0,
    0x676ca0a4e1700, 0x64f5a0a8e2640, 0x18d0ad62129c4c0, 0x6280cecb814e1710, 0x5d2ed4a71a840,
    0x10a01db414e1710, 0x55868f5b014d4640, 0x5e11eb294d4640, 0x15619eb614d4640, 0x9e18d0ad8432a3500,
    0x1786342b6328b500, 0x5e18d15590328b500, 0x5e18d153ac428b500, 0x6484675a214f2640, 0x22e6a0a6e1500,
    0x4ced10959a2c0, 0x3534a0b253500, 0x45ad10a673280, 0x46ab18a30b880, 0x3d66a094e2700,
    0x689da0a6e1880, 0x2774a0a2e2740, 0x14a0e5c094e2700, 0x10a06ea194e2300, 0x18d1195014d4640,
    0x5586774a814e2640, 0x199da0a6e1880, 0x4caca0b4542c0, 0x474694a25c680, 0x45ad80b48c2c0,
    0x6946aca30b880, 0x6774a0a2e1680, 0x694660a763888, 0x6958d4a6e1880, 0x14e0e05414e2708,
    0x10e0e85414e2708, 0x18a0c4b414e2708, 0x666c5414e2640, 0x28f4a0a65a300, 0x4cab10a74b280,
    0x3546b0a2ca700, 0x6ab380a66b880, 0xe2a094e2700, 0xeaa094e2700, 0x54a194a1700,
    0xcd1514e1700, 0x1598814e2640, 0x4ced42145a2c0, 0x3d6a10a2ca700, 0x6ae4a0a2994c0,
    0x60ed80a89c4c8, 0x16a0e14622c0, 0xd07614542c0, 0x11d61146c2c0, 0x12388145a2c0,
    0x3546761253500, 0x674d80a4998c0, 0x676580a499740, 0x10ba11713840, 0x115a19253880,
    0x150ae1253500, 0xd48c1253500, 0x47ab42146a2c0, 0x4ceaa0a31a8c0, 0x16a0e150a2c0,
    0x11d62146a2c0, 0x11c68150a2c0, 0x3d2d5014ca640, 0x4b7580a4998c0, 0x16a62150a640,
    0xe5a214ca640, 0xe48814ca640, 0x645c94129d4c0, 0x3d66a0a462700, 0x114a0949cac0,
    0x10ca1129cac0, 0xa47012994c0, 0x3d66541462700, 0x16581954a700, 0xeda214ca700,
    0x4d95b014998c0, 0x11854151a8c8, 0x13054151a8c8, 0x2a90149dcc8, 0x4573b0129c540,
    0xed81129c740, 0xad81929c540, 0xab16129c4c0, 0x14e15d2843194c0, 0x5243a143194c0,
    0x5242a1c3114c0, 0x14e15b2843614c0, 0x15610b12a25c4c0, 0x1491541a33514c0, 0x18d0a47082994c0,
    0x178655c94145a2c0, 0x5c9d80a29cc40, 0x4cea10a74a2c0, 0x4d2a60a32a640, 0x6953a094e1880,
    0x8eac0a72a8c8, 0x6795a0a6a3300, 0x355ea094e2940, 0xce12ca1145c2c0, 0x18d0d3a2145c280,
    0xce19514951a8c0, 0x18d11470145a2c0, 0x27864ec7414622c0, 0x4cee10a66a2c0, 0x66a4a09653a80,
    0x6763a0a2a3440, 0x42e6a0a6a14c0, 0x99ea0a31a8e8, 0x66a5a0a6a3300, 0x355ea094e2940,
    0x14e0e3a11463300, 0x18d1558194622c0, 0x18d1138c14622c0, 0x3784ca5ac150a640, 0x3ceb80a351880,
    0x2ce980a753840, 0x64e3a0a2a1ac0, 0x64cca0a6a3a40, 0x57ab80a353880, 0x66b5a094e2700,
    0x28e8d4a713840, 0x14e15d8114cc640, 0x18d055819462740, 0x18d11a9014ca640, 0x62406acd414e2708,
    0x95ea0a3198d0, 0x5ce980a753840, 0x95ea0a3198d0, 0x57ab80a353840, 0x3c9ca094e2b00,
    0x6adca0a6a5300, 0x5728c0a763850, 0x189015819562708, 0x10901ab414e2708, 0x66d49412d1a80,
    0x47ad10a68b440, 0x686ba0a51a840, 0x399da0a51a840, 0x15b1513118c0, 0x16a819311680,
    0xd3c098d4540, 0x15b5012d1880, 0x6654941653a80, 0x3cea80a359880, 0x689da0a5198c0,
    0x165611313840, 0x6c159853500, 0x5aa21653500, 0x63501653880, 0x47a5a1170b280,
    0x575ea0a4e2840, 0x12c09966c280, 0x11ca1170b280, 0x11a7014cc280, 0x45a54c132a640,
    0x5ceca0a4e1680, 0xaa62132a640, 0x114a1950a640, 0x11a9014ca640, 0x632a7414e1880,
    0x64eca0a2e2700, 0xd3a094e2b00, 0x5da114e1700, 0x10b5014e1680, 0x55acac1462700,
    0x155819462700, 0x15aa214ca700, 0x64ea9414e1740, 0x15ca114e1700, 0x15da114e1700,
    0x13d414e2708, 0x56abd414e2840, 0x114a194e2a40, 0x155a194e2840, 0x1909414e2708,
    0x14e11394129c4c0, 0x634562129c4c0, 0x6345222299700, 0xce11594129c4c0, 0x18d14d6842998c0,
    0x18d08b544299700, 0x18d1118e02994c0, 0x27847aba2148b440, 0x2d5980a753840, 0x495c18a653280,
    0x47ab10a353280, 0x5d7380a653880, 0x6b6580b4994c0, 0x2946aca313940, 0x10b0f0d494a3500,
    0x18d16c81948b440, 0x18d11c70148b440, 0x5381716941499700, 0x1d5d80949c540, 0x28f4a0a6ca300,
    0x2734a0a25a700, 0x8eaa0b5328c8, 0x28aea0a6e1740, 0x2774a0a2e2740, 0x18d0caa2149c640,
    0x14e064a19499500, 0x18d0647014994c0, 0x158681d94149c4c8, 0x194674a663880, 0x49ad40b50a2c0,
    0x194674a70b880, 0x2774a0a2e1740, 0x4dad80a6cc680, 0x6b60a0a6e1710, 0x18c103b4149c4c8,
    0x14e10581949c548, 0x18c103b4149c4c8, 0x63ad42145a700, 0x5506aca6a5300, 0x11da0949c4c0,
    0x15115951a840, 0x11da0949c4c0, 0x58b1145c740, 0x5c88145a700, 0x4d2d41950a2c0,
    0x4ac694a29c4c0, 0x158aa145c2c0, 0x12541950a2c0, 0x12350145a2c0, 0x4d2d4c150a640,
    0x473580a499740, 0x12561170a640, 0x12541950a640, 0x11c5014ca640, 0x2d94941299ac0,
    0x599c14a45c4c0, 0x16b42129c2c0, 0xe4a11299b00, 0xd4701299500, 0x95e54151a8c8,
    0x130d4149c4c8, 0x103d4149c4c8, 0x2554151a8c8, 0x472eb01499540, 0x125819499540,
    0x2570149c548, 0x6573b0189c440, 0xea16129c740, 0x12d81949c440, 0xeb16129c540,
    0x18d0a1b03253500, 0x6344813253300, 0x2344a0b313880, 0x11615b22a3118c0, 0x18d0a2b03253300,
    0x14e0d31612d4540, 0x18d0d39082d1500, 0x4783ce9501559880, 0x695560a70a840, 0x3cea80a35a840,
    0x5d5380a74a8c0, 0x68eca0a29c4c0, 0x294694b49c640, 0x18911da115198c0, 0x14e0a8b1948c2c0,
    0x18d0a33014998c0, 0x1782cecb01499740, 0x68ed80a25a8c0, 0x68aaa0b50b840, 0x6aeca0a2e2640,
    0x6ae4a0a6cab00, 0x5cf0d4a6e2840, 0x14e0a5819499940, 0x4d083d0149c748, 0x47ab42146b280,
    0x4d4694a49c640, 0x110b19253a80, 0x11d41946c280, 0x11b5014cc280, 0x27ad70148b840,
    0x3d2d60a313880, 0xe561150b840, 0x9d62148b840, 0xa370148b840, 0x629c941a994c0,
    0x5ceb80a54b880, 0x53a218994c0, 0xcca11899b00, 0x8b901499700, 0x5ceb50154b880,
    0x16541950b880, 0x16541950b880, 0x84ac14a3948, 0x2cecb01499740, 0x1ad811899700,
    0x83d0149c748, 0x28e8d2949c640, 0x11512949c640, 0xb0b0149c748, 0xad16149c640,
    0x18d10ab03253880, 0x6344213313840, 0x6345223253500, 0x14e161ac2313840, 0x18c062b43253880,
    0x14e06a15c253500, 0x18d05a918253500, 0x5586973b0149c440, 0x2943d4a70b840, 0x6374a0a6e1680,
    0x5d43c0a763888, 0xc25a0a6e1710, 0x14a13078152a858, 0x14e160ac14a3508, 0x62e47414554c0,
    0x4d2d80a6d1680, 0xee6094a3500, 0x1558194ca840, 0xcc8c1453500, 0x695994149c4c0,
    0x5cab80a74b880, 0x5ca194a1500, 0x15a14951a8c0, 0xcc701499500, 0x95ad4151a8c8,
    0x10394149c4c8, 0x2554151a8c8, 0x4d1db014994c0, 0x11894149c4c8, 0x1859414994e0,
    0x4573b0129c540, 0xaa16129c740, 0x12d81129c740, 0x15612a163253280, 0x634261c254280,
    0x4344a1330b280, 0x15612d8132cc280, 0x5304a132cc280, 0x18d11cac230b280, 0x18d11c4e0253280,
    0x17864e5b01499700, 0x670da0a6e2840, 0x696b80a74a8c0, 0x5728d4a6e2840, 0x14e0a50c14a1958,
    0x64cc94149d640, 0x656d80a65a8c0, 0x5dc114e1700, 0x15b149513880, 0x8b901499700,
    0x57ae701453880, 0x12d81954b880, 0x15d621453880, 0x64e5b01499700, 0x1ad8116998c0,
    0x2868d59513940, 0x10d159513880, 0x160ac1513888, 0x8d159513940, 0x18d0e4ac230a640,
    0x63438222ca640, 0x14e0ad4c430a640, 0x5282a1c30a640, 0x18d114a8330a640, 0x18d09c9102ca640,
    0x1782ce594145a700, 0x3d1da0a6a1940, 0x6735a0a6a3840, 0x18d0a50c1462958, 0x55ac4c1362700,
    0xed8112e2700, 0x35b3b414e1500, 0x11ca114e1740, 0x115a194e1540, 0x64ee9414e2640,
    0x989414e2708, 0xa5a194e2840, 0x9da214e2640, 0x18d0547442994c0, 0x634260c29c4c0,
    0x3341a1429c2c0, 0xce0a294129cac0, 0xce0cc942299b00, 0x18d0548e02994c0, 0x696bb014998c0,
    0x184d0149cac8, 0x5728cc1563850, 0xe50c1563850, 0x145019563850, 0x18c0ed8c234a700,
    0x6343b622ca700, 0x18d155883262700, 0x18d153a842ca700, 0xcc4b414e2708, 0x11ca014e2748,
    0x18a214e2748, 0x10e11db02299740, 0x134070229c748, 0x14e134b02299740, 0x4d014d6029c4c8,
    0x15609d42c29c640, 0x558175429cac0, 0x3581b5429c740, 0x15611db0229c640, 0x3581b6229c740,
    0x156115b0329c440, 0x960cd62c29c540, 0x5386345501653880, 0x14e18d0a1653500, 0x5386345901653500,
    0x5386345244653500, 0x5386345903253500, 0x53863454c4253500]
private def c062_f : List Nat := [524268, 2764, 4083, 4003, 64, 896, 0, 0, 4094, 65493, 4083, 8133, 496, 1985, 1921, 384, 768, 1, 0, 0, 524245, 7000, 2046, 1022, 127, 125, 15, 15, 15, 3, 7, 7, 3, 0, 0, 0, 0, 65511, 1020, 1016, 1020, 124, 7, 7, 7, 3, 3, 3, 0, 0, 0, 0, 65477, 1016, 1016, 7, 7, 7, 3, 3, 3, 0, 0, 0, 0, 8161, 496, 7, 7, 1, 3, 1, 1, 0, 0, 8129, 480, 7, 1, 1, 3, 1, 0, 0, 8065, 192, 0, 3, 3, 0, 0, 0, 1920, 1, 1, 0, 0, 3840, 3, 1, 0, 0, 3584, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c062_k : List Nat := [
    0x6484ceea2129a2c0, 0x4783d5d10a44a700, 0x1783d2d80a45a700, 0x394cc0a45a700, 0x696c0ca4ca300,
    0x3d5d10a44a700, 0x5d3414a4cb500, 0x58c694a4d9500, 0x3d2d80a45a700, 0x18a1750e12a22c0,
    0x14a123b0129a2c0, 0x62c652dd012d3440, 0x654476118a4d9880, 0x17868eca0a4d9880, 0x4d7510a4cb280,
    0x6966a0a4cb880, 0x68eca0a4d9880, 0x5745d0a45c680, 0x14b16e8112d3840, 0x18d0d48c1313440,
    0x6283d63d412a2700, 0x502d18a8d3330, 0x178689d9414d9880, 0x6ae0a0a722ac8, 0x8e15d1014d9aa0,
    0x4e0b51014dab08, 0x9d58a0eea2129a700, 0x14e18d119518293840, 0x558e358d614d9880, 0x1784cad60a2e3880,
    0x458557560a2e3880, 0x2782ba520a722ac0, 0x4cad20c6942c0, 0x474538c45c680, 0x45ad40c68c2c0,
    0x6746b0b44b880, 0x3995a0a661880, 0x59ad6094e3880, 0x6560d4a7222c0, 0x15612d6094e3880,
    0x18d0ae6094e3940, 0x15606b1614d9880, 0x3784cad8416942c0, 0x4783d5d40a84a700, 0x2783d2d80a459700,
    0x3a2e30a55c640, 0x696c60a4cb300, 0x6a33b0b44b880, 0x3d2d80a459700, 0x6d7540a8cb500,
    0x5b06aca4e3300, 0x15614d4216a22c0, 0x18a158ba129a8c0, 0x278d745c6145c680, 0x478d62e50a2dca80,
    0x178d946a8a6a18c0, 0x4d6c40a68c2c0, 0x562ad0a64ca80, 0x5745d0945c680, 0x4a3440a6acac8,
    0x58c69494dca80, 0x14e18194151c650, 0xd6128b0955c680, 0x37845ad88168c2c0, 0x5d2c60a4cba40,
    0x5ce580a459ac0, 0x517560a8d3508, 0x58c5d0a4d9b00, 0x15616c42168a2c0, 0x558e74676144b880,
    0x178cb46b0a6918c0, 0x3b46b0a651880, 0x4a2e80a694ac8, 0x4b46b0b4d9880, 0x14b1751014cb850,
    0x1560e8ae144b880, 0x278c760d29459680, 0x624094614a6a28c8, 0x94614b4e3888, 0x59a8a0a6a28c8,
    0x14e15d1014598d0, 0x10e1751014596a0, 0x62409460e94e3888, 0x5daeb0a7142c0, 0x189028c294e3888,
    0x178cb58d614d9880, 0x14e11ca014d9950, 0x4e1351014dca88, 0x5634a166a182a2708, 0x1585284a182a2708,
    0x5530e1750982a2708, 0x5618a18592829a748, 0x4782ced2214da300, 0x696a0ca8ca300, 0x696260a32a640,
    0x5d1314a8cb500, 0x28f580951aac0, 0x10e14ba114e3300, 0xcd0a8d094da940, 0x18d0a33014da300,
    0x4784cad6214cb280, 0x69710ca8ea300, 0x696b80a2d3440, 0x6b23a0a2d3440, 0x6764a0a6514c0,
    0x59b314a2d3500, 0x5cc6b0a7114c0, 0x29ad80b45a700, 0x15616b1114cb300, 0x18d0ac8194ca340,
    0x18d1148c14cb280, 0x1786b557014cb880, 0x5d0b14a8d3300, 0x6963a0a2d3840, 0xb33a0a8cb310,
    0x4d63a0a2d3840, 0x689ca094dd880, 0x6b5d80a7142c0, 0x39ae40a663940, 0x18b155a214cb880,
    0x149022d414e3888, 0x4ce9421a9a2c0, 0x3d5d10a44a700, 0x62e4a0a4daa40, 0x39ad80a45a700,
    0x14a0e1aa22c0, 0x985612998c0, 0x11d2116ac2c0, 0x11aa416942c0, 0x652d7012d3440,
    0x676a80a2998c0, 0x68eca0a4d9880, 0x16b8112d3840, 0x1a5a098d3500, 0xd0361653500,
    0x1148c12d3440, 0x47ad42168a2c0, 0x597580a45a700, 0x16a0e188a2c0, 0x11da2168a2c0,
    0x11c88168a2c0, 0x3d2b5012aa640, 0x4b7580a4d9880, 0x16a62188a640, 0xe56212aa640,
    0xd470144a700, 0x4d53941459880, 0x695ca0a29a8c0, 0x114a094dd880, 0x12ca114598c0,
    0x11a901459680, 0x3d635412a2700, 0x165a1988a700, 0xed621a8a700, 0x651db014da300,
    0x9d8294da300, 0x12d8114dc380, 0x15d014da948, 0x6535b0145a700, 0x9d10155a8c8,
    0xa0b0155a788, 0x83d0151aac8, 0x14e1654c12a2700, 0x5284a192a2700, 0x53036112ac740,
    0x18c16642929a700, 0x18d06a903291740, 0x18d05d902299740, 0x18d11991029a640, 0x4783d5d42144a700,
    0x6b5980a653880, 0x6b4b10a691700, 0x3d5d10a291700, 0x5cb310a68bb00, 0x5c167494e3500,
    0x3a33b0a353880, 0x156142b1944b500, 0x18d0e388144a700, 0x2783d2d811459700, 0x4d6c0ca68a300,
    0x3d6910a29a700, 0x5d1414b4cb500, 0x4583d4a6a1740, 0x3d2d80a29a700, 0x156155119459500,
    0x18d0e2501459700, 0x1783d2d88145a700, 0x4a3564a6a3940, 0x696c40b4ca300, 0x5a2e70a64b880,
    0x3d2d80a299700, 0x5d2c60a68bb00, 0x5b06aca6a1700, 0x10e14550145a760, 0x5401da814dad08,
    0x394c58145a700, 0x58354ca6a1d00, 0x62a1945ab00, 0xc55094dab00, 0xed21151c640,
    0xe188145a700, 0x696c4194ca300, 0x696c60a2d3500, 0x12d4194ca300, 0x11b8814ca300,
    0x69654c150a640, 0x5c3274a4e3300, 0x12c41950a640, 0xe388144a700, 0x66a4741291ac0,
    0x5d3414a4cb500, 0xe3a118518c0, 0xa38c13114c0, 0x5d146294cb500, 0x22d414e3508,
    0x16aa214cb500, 0x5ac5ca14d9500, 0x1907414e3508, 0x168b914e3300, 0x2b04ce9713440,
    0x103981713548, 0x160b19953440, 0x15614d41c2a22c0, 0x15615035c2942c0, 0x18c11d2c22ac2c0,
    0x18d12331029a2c0, 0x47867695014998c0, 0x6b5380a64a8c0, 0x676a80a25a8c0, 0x6993a0a6cab00,
    0x5a2e70a2d3500, 0x5a2e50949c780, 0x14e142b1948c2c0, 0x18d11c2814998c0, 0x178cac4ca94998c0,
    0x5631b0a2dab00, 0x696540b48b840, 0x4704d4a25a740, 0x6b2c60a6cab00, 0x5946aca6628c0,
    0x14e125419499940, 0x4c01da8151c688, 0x4d6c41948c2c0, 0x6a3294a51c640, 0x12a81948c2c0,
    0x11a70148c2c0, 0x69654c148b840, 0x696560a2d3880, 0x12aa1948b840, 0x11c68148b840,
    0x689c741255880, 0x6966a0a4cb880, 0x123a116518c0, 0x1148c16514c0, 0x69627414cb880,
    0x16d4214cb880, 0x254c1563888, 0x58c68a949c2c0, 0x1205816aa8c8, 0x160cd16a52c0,
    0x5745ca145c680, 0x18294151c688, 0x128b1155c640, 0x14e1697022d3840, 0x18b1a5b012d3500,
    0x14e15035c253500, 0x18d1148582d3440, 0x1784ced50145a8c0, 0x2a33b0a74b840, 0x1b05d0a759680,
    0x5d33a0a68bb00, 0x5945d0a699700, 0xce12a0c1462b18, 0x476263144a8c0, 0x58358ca691d00,
    0xd4a1944ab00, 0x11c4c144a8c0, 0x38eb981451500, 0x599c14a68a700, 0xdaa094e2b00,
    0xe3701451500, 0x59946294cb500, 0x1628294cb500, 0x5d069594d1500, 0x1751014d3508,
    0x160b194d1500, 0x3b05ce1553440, 0x1047414d3508, 0x15616c41c28a2c0, 0x528581c28a2c0,
    0x18a11dac428a2c0, 0x18d11c8d028a2c0, 0x178cb46b194918c0, 0x686d80a6dc440, 0x6b1e80a6cab00,
    0x4b46b0a65a8c0, 0x14e1250c1491958, 0x272a981459700, 0x4d63a0a68a8c0, 0xd3a094a3b00,
    0x9c501459700, 0x4d627414cb880, 0x12c4294cb880, 0x58c68e94942c0, 0x12054169a8c8,
    0x6746761493840, 0x1751014d3888, 0xe8ae1493840, 0x14e16c4c428a640, 0x528581c28a640,
    0x18a0e574428a640, 0x18d0e471028a640, 0x1783d6394148a700, 0x502614a6e3310, 0x39acc0a753840,
    0x3d63d412a2700, 0x6b5cb0149a2c0, 0x15d8114d9b00, 0x155819499b00, 0x2760ba155a640,
    0x15d10149a8c8, 0xad10155a660, 0xce1147412958c0, 0x14e11c7422518c0, 0x18d1139182514c0,
    0x50260e94e3310, 0x140c294e3310, 0x9460e94e3850, 0x28c294e3850, 0x18a165b0328a700,
    0x18a0ed74428a700, 0x5728d6145a700, 0x11ca014da948, 0x1a0b0151a748, 0x4a12ea182a28c8,
    0x1284a182a28c8, 0x4e1340a829a8c8, 0xce16412a29d2c0, 0x14e0a08e82d3508, 0x6342818293948,
    0x14e1a08e82d3508, 0x9612c163353440, 0x5585243b028594c0, 0x5585242b038514c0]
private def c063_f : List Nat := [1048477, 14000, 1873, 2017, 960, 256, 0, 0, 0, 4092, 8165, 4066, 2017, 1985, 448, 896, 256, 1, 0, 0, 4060, 4018, 8005, 1985, 448, 384, 768, 1, 0, 0, 2044, 8167, 8132, 993, 961, 192, 384, 256, 0, 0, 65511, 1020, 1008, 1020, 124, 7, 7, 7, 3, 3, 3, 0, 0, 0, 0, 65476, 1016, 7, 7, 7, 3, 3, 3, 0, 0, 0, 0, 8161, 496, 7, 7, 1, 3, 1, 1, 0, 0, 8129, 480, 7, 1, 1, 3, 1, 0, 0, 8065, 192, 0, 3, 3, 0, 0, 0, 1920, 1, 1, 0, 0, 3840, 3, 1, 0, 0, 3584, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c063_k : List Nat := [
    0x4784ced4214ca2c0, 0x1784ced80a2d44c0, 0x670ba0a2a2ac0, 0x5d6b10a653500, 0x6ced80a29a8c0,
    0x18c11da114cc2c0, 0x18d1238814594c0, 0x3784d2c4c146a640, 0x43867aaa0a4e3300, 0x47ad10a2d3280,
    0x5d6b80a653880, 0x6b6540b4e14c0, 0x5746b0a2d3880, 0x18a12581946a640, 0x18d05c68150a700,
    0x624095e5414e28c8, 0x51a3a0a715708, 0x694660a763850, 0x109103b814e2ac8, 0x149023d414e28c8,
    0x458659db0129a8c0, 0x961a581929ab00, 0x1562961a580b29ab00, 0x1162ce19512929a8c0, 0x14e18d11c508299680,
    0x6484cee2214ea2c0, 0x64c4d7210a66b440, 0x178c94694a69a640, 0x696a80a65a640, 0x6b23a0b453440,
    0x4334a0b4d3440, 0x5d3214a663500, 0x598694a69a300, 0x494694a69a640, 0x8c1352195542c0,
    0x18d11c8c14514c0, 0x178692cac1453440, 0x1786b6580a699680, 0x2753c0a863840, 0x4d1ca094d5440,
    0x5d6e80a68b880, 0x6b6580b4d14c0, 0x594558a31c680, 0x14e0583614d3500, 0x18d11c8c1453440,
    0x4786764741453440, 0x1785d6580a699680, 0x6364a0a699680, 0x6974a0a653880, 0x5d6580b4d14c0,
    0x5746b0a2d3880, 0x18a173159462840, 0x18d11c8c1453440, 0x3784c639414d5440, 0x6306566a0a65a700,
    0x99ea0c45a8e8, 0x5caca0a719680, 0x55aba0a8e2840, 0x4e124a194d5440, 0x18d10c7014d14c0,
    0x528099e94145a8e8, 0x513680a69d708, 0x5746a0a8e3850, 0x149033d414e28c8, 0x1786aecb014d14c0,
    0x6ae8a0a8e28c8, 0x14e15d1014d14e0, 0x4d01d9014d3548, 0x178c528d2969a640, 0x14e19d101a9a8c8,
    0x11e30e11474328d280, 0x5585304a1a28c2c0, 0x9e18d15590328a2c0, 0x14e18d11391828a2c0, 0x1783ced701451880,
    0x278d346b0a69a8c0, 0x3d6980a69a840, 0x4d7510a68a2c0, 0x5d6a80a65a8c0, 0x4b0694a69a2c0,
    0x5746b094d3880, 0x18d16c819451680, 0x18d0e38c1451880, 0x4782ced3014d3840, 0x4783d6a80a659880,
    0x17868ad80a6998c0, 0x68e3a09455880, 0x3d1aa0a70ca80, 0x64ed80c29a700, 0x3a45d0a69ca80,
    0x18d0a5819453840, 0x18d09c8c1453840, 0x478695c741451880, 0x178d346b0a69a8c0, 0x6974a0a65a8c0,
    0x5946b0a69a2c0, 0x5746b094d3880, 0x14e16b819451880, 0x18d11c8c1451680, 0x17857ad701453880,
    0x696d80a6998c0, 0x98614a69cac8, 0x18b15da21453880, 0x33868b5b0129a8c0, 0x4d58a0a8e2ac8,
    0x14e1ad8116998c0, 0x558ace8d614d3840, 0x14e15d1014d3888, 0x15609d1614d3840, 0x9e34e12d8c228c640,
    0x5585304a1a28c640, 0x9e18d15590328a640, 0x14e18d11a91828a640, 0x6280a1e1294598d0, 0x3785d6a80a65a840,
    0x278686ca0a69a840, 0x62c5946a0a6a2858, 0x6962a0a65a840, 0x5d6b10a68a300, 0x5d6b80b453840,
    0x6954a09699880, 0x51a2a0a71d508, 0x5946a0b4e3850, 0x10a1033814e52d0, 0xca02db014598d0,
    0x2785ced3014d3840, 0x63468ae80a699940, 0x5d6b80b4518c0, 0x29b2a0a65ca40, 0x4c9ca0c29aac0,
    0x6aed80c4d3300, 0x694580a69ca88, 0x18d165819453840, 0x14a144ac1463850, 0x6280a1e1294598d0,
    0x62c5d46a0a6a2858, 0x6974a0a65a840, 0x695ca0a29a8c0, 0x51a3a0a715508, 0x5746a0c4e3850,
    0xca0281294598d0, 0x27857ad701453840, 0x1785d2ca0a699880, 0x68eca0a2d3880, 0x696d80b4d42c0,
    0x98614a69ca88, 0x18b15da21453840, 0x4784ca394129aac0, 0x6b1da0a4e18c0, 0x6573a0a8e2a40,
    0x1786ae5b014d3300, 0x5d2ed4a71c440, 0x4d023b014d3948, 0x6285728d414e3850, 0x18a01d0294e3850,
    0x1561890159432a2708, 0x9e14914356029c688, 0x47847ad4214cb440, 0x2d6980a6d3840, 0x496318a68b280,
    0x47ad10a2d3280, 0x5d6b80a68b880, 0x4b0694b49a2c0, 0x5746b0a2d3880, 0x18d16c81948a640,
    0xcd11d50145c440, 0x278686b94149a840, 0x27a414a25a740, 0xaf680b4aa8c8, 0x689da0a6e1880,
    0x299da0a6e2840, 0x11614c15949a840, 0xcd0655014998c0, 0x178c728d2949a640, 0x694664a763880,
    0x49ad80b48a2c0, 0x5546b0a6cb840, 0x59aba0a2e1880, 0x5dad80a6cb880, 0x59a8a0a6e3888,
    0x14e1a0b0149a748, 0x18d183b0149a8c8, 0x672d50145a640, 0x5d6560a6a1680, 0x16a81945a840,
    0x15894949a8c0, 0x11da1145c640, 0x11c88145a640, 0x4d2ca1948a2c0, 0x4ced80a2d44c0,
    0x12581948a2c0, 0x11c8c148a2c0, 0x4d2d8c148a640, 0x6ba580a499ac0, 0x12581948a640,
    0x11c70148a640, 0x6953941299880, 0x95ea0a4e28c8, 0x124a11299ac0, 0x11c501299680,
    0xa1e12949a8c8, 0x1035814e54c8, 0x2db0149a8c8, 0x4b18d2949a2c0, 0x130b0149aac8,
    0x26b0149a8c8, 0x4728d2949a640, 0x1a0b0149a748, 0x183b0149a8c8, 0x14e15d7022518c0,
    0x18d16a903251680, 0x18c113b412d44c0, 0x18d1139182514c0, 0x178689db014998c0, 0x58c694a25c4c0,
    0x68aa80b46b840, 0x5d2ba0a2e2840, 0x68ee80a6ca940, 0x6b28a0a6e28c8, 0x14e165819499880,
    0x4c103b4149c688, 0x47ad4214cb280, 0x694694a49c640, 0x11da1948c280, 0x11c8c148b280,
    0x27ad5014cb840, 0x3d2d60a2a3880, 0x9d4214cb840, 0xe28c148b840, 0x632b941499880,
    0x5ced80a4cb880, 0x10ca11899ac0, 0x10b901499680, 0x5ced5014cb880, 0x16581946b880,
    0x144ac14a3888, 0x689db014998c0, 0x1ad811899700, 0x102d0189a748, 0x28e8ab151c640,
    0x1a8b0149c688, 0x16515151c640, 0x14e0ed702253840, 0x18c19cb412d3500, 0x14e05a06c2d3500,
    0x18d11a918253440, 0x358cd28d2949a640, 0x5546b0a6cb840, 0x62f5a0a6e1880, 0x5d46a0a6e3888,
    0x6ba8a0a6e3888, 0x14e1650c14a2708, 0x6764741453440, 0x598694a699680, 0x16b81948a840,
    0x11c8c1453440, 0x3c5c94149aa40, 0x5cad80a6cb880, 0x15d80949a8c0, 0x627014998c0,
    0xa1e12949a8c8, 0x2812949a8c8, 0x5958d6149a2c0, 0x1189414d44c8, 0x1621194a98c0,
    0x4528d2969a640, 0x15d10149a8c8, 0x15612d8132cc280, 0x5304a132cc280, 0x18d11cb022cb280,
    0x18d11c51828b280, 0x1785cecb01499680, 0x636ca0a6e14c0, 0x696d80a65a8c0, 0x5728d4a6e2840,
    0x14e1650c14a1898, 0x62ec941499680, 0x656d80a65a8c0, 0x15e1494a3880, 0x10b901499680,
    0x57ad70148b880, 0x15da2148b880, 0x5cecb01499680, 0x1ad8116998c0, 0x2ce8d614d3840,
    0xe07414a3888, 0x9d1614d3840, 0x14e0ad4c430a640, 0x5282a1c30a640, 0x18d114b0328a640,
    0x18d11a91828a640, 0x178652b94145a8c0, 0x6b1da0a6a18c0, 0x5735a0a6a3840, 0x55acac12a2700,
    0x656b9414e14c0, 0x163a114e18c0, 0x12aa194e1a80, 0x55357414e2840, 0xa5a194e2840,
    0x155a194e2840, 0x10e11394129aac0, 0xce0659422998c0, 0x18d10b8a0299680, 0xb33d414e18d0,
    0x2c7414e18d0, 0x5728d414e3850, 0x185019563850, 0x18c15594328a700, 0x18d15aac428a700,
    0x6b1d1414e28c8, 0x163a014e28c8, 0x183a294e28c8, 0x10e12bb02299ac0, 0x134050429a748,
    0xce165b022998c0, 0x4d014d6029a8c8, 0x14e153a2029a8c8, 0x6346b0429a748, 0x14e19416029a748,
    0x18d19076029a8c8, 0x5386345503253880, 0x53863453038514c0]
private def c064_f : List Nat := [262087, 4088, 16324, 2017, 1985, 960, 128, 768, 0, 0, 0, 2880, 448, 256, 1, 0, 4088, 16324, 496, 1985, 1921, 896, 256, 1, 0, 0, 131012, 1016, 15, 15, 15, 7, 3, 7, 3, 0, 0, 0, 0, 8161, 496, 7, 7, 3, 1, 1, 1, 0, 0, 8129, 224, 7, 3, 0, 3, 0, 0, 0, 8065, 448, 1, 1, 3, 1, 0, 0, 3968, 1, 3, 1, 0, 0, 1792, 1, 0, 0, 3584, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c064_k : List Nat := [
    0x3782d6b3014d3840, 0x378d83354a2e3880, 0x518b9494d3880, 0x563394b451880, 0x6b5460a70ca80,
    0x583454969c4c0, 0x642ad0a65cac0, 0x1561057094d3a80, 0x1161447494d3880, 0x18d0a46414d3840,
    0x65449626314cb280, 0x178ca3394a6544c0, 0x4d6a10a65a2c0, 0x5a9c18a70c4c0, 0x5a33b0a2d3500,
    0x5a33b094d3880, 0x1561457114cb300, 0x18d1244c14cb280, 0x47847ad621453280, 0x1785d6b80a68a8c0,
    0x5d6b8094d3880, 0x51a680a69d4c8, 0x2b46b0a65a8c0, 0x10e0f0751461700, 0x18d11c8c1453280,
    0x1785d6a7014cb880, 0x519ca0a8d5708, 0xc3314a714ac8, 0x1891047414d3888, 0x1891447414d3888,
    0x64cd9068a929acc0, 0x6b46b0a65a8c0, 0x178d746761453880, 0x116168b19453880, 0xd6168ae1453880,
    0x11e3560e8aa129a700, 0x9e356128aa328a640, 0x14e18d11c8d028b440, 0x5240af65016aa8c8, 0x51a380aad5708,
    0x594660aae3850, 0x189118d416a28c8, 0x17827a5b0145a700, 0xcd1b0b0151a8c8, 0x9e3560cd15429c640,
    0x538634141c29c440, 0x14e18d11991029a640, 0x558e946ac94e3880, 0x178d74650a729880, 0x4d6b40b88a2c0,
    0x6634a8a70ca40, 0x662d80951c650, 0x6a2a80a70ca98, 0x6946ac94e3880, 0x156128ac94e3880,
    0x14e1817414e3850, 0x116168ac94e3880, 0x37849aca8168a2c0, 0x6d2c60a4cba40, 0x6ce580a459ac0,
    0x5b9660a8cb500, 0x5b0674a4e3300, 0x156158aa129c4c0, 0x278ab45ce14cb840, 0x178d94654a6a18c0,
    0x3b46b0a651880, 0x6634a0a714a88, 0x602d0cc4e1710, 0x1560a8b1950b840, 0x1560a8ae14cb840,
    0x558e760d61459680, 0x55869aca0a68a8c0, 0x69aca0b4cb880, 0x59a8a0a6a28c8, 0x18d103b014598d0,
    0x10e16d1014596a0, 0x55869acac14cb880, 0x503610a7158c8, 0x18c160ac14cbb10, 0x18d1447014cd710,
    0x2586025a194e1710, 0x18d18e0c14e3950, 0x5618d103b1029a8c8, 0x4386300a9829ab08, 0xd630e16d0a029a660,
    0x5618d183b1029a8c8, 0x63465664c14e1740, 0x583174a2e3500, 0x656a80b50b840, 0x570694a31a640,
    0x51b380a70d8d0, 0x6946aca6628c0, 0x14e16b4214e3280, 0x14e160a994e1880, 0x4d6b42168a2c0,
    0x6a3294a51c640, 0x8276168c2c0, 0x12d61168c2c0, 0x12468168a2c0, 0x2d6b5014cb840,
    0x3d6560a313880, 0x12c6114cb840, 0xaa6214cb840, 0xa46814cb840, 0x4c9c741851a80,
    0x595c18a4cc680, 0x154819651a80, 0x123a112d3a40, 0x1148c16514c0, 0x69627414cb880,
    0x1656114cbb00, 0x1638114cd700, 0x12d4194cca80, 0x58c4ca929a8c0, 0x154a1929d500,
    0x1a0b1129cac0, 0x5745ca145c680, 0xe8aa145c680, 0x18294151c688, 0x168b1151c640,
    0x18d11d88129a8c0, 0x630541929ab00, 0x524315429c640, 0x14e16a30329a840, 0x1161588a929a8c0,
    0x18c11da4229c640, 0x18d11c88829a640, 0x1784ced7014544c0, 0x5a33b0a68b840, 0x6b06b0a659680,
    0x13314a6a3b08, 0x5b0578a6a3300, 0x10a183b81462b18, 0x3d69621453500, 0x5c13d4a6a3300,
    0x1827494e3500, 0xe18c1453500, 0x4ced42145a2c0, 0x5d6b10a68b500, 0xe0559461500,
    0x12388145a2c0, 0x5d566214cb500, 0x1457014d3508, 0x16a6214cb500, 0x5ac57a14d1500,
    0x168a994e2300, 0x5b067614d3440, 0x160ae14d3440, 0x15615055c28c2c0, 0x52c315428c2c0,
    0x18d12588328a2c0, 0x18d1238d028a2c0, 0x178672d501499700, 0x51a680a65d2d0, 0xbabc0a6e2b08,
    0x6b46b0a65a8c0, 0x47ad621453280, 0x5d6b80a68a8c0, 0xf0751461700, 0x11c8c1453280,
    0x5d6a7014cb880, 0x16d81950b880, 0x16d4214cb880, 0x59068a929acc0, 0x5746761453880,
    0x168b19453880, 0x168ae1453880, 0x18d1258c22ca640, 0x18d12588328a640, 0x18d11c6a028a640,
    0x6240b5eb0149a8c8, 0x51a680a6d5708, 0x69aca0a6d3840, 0x18d1288c148a958, 0xb5eb0149a8c8,
    0x10394149a8c8, 0x519cd0149d4c8, 0x14e10149d4e0, 0x6760d6149a640, 0x103b0149a8c8,
    0x16d10149a660, 0x18d16a903253280, 0x6341813313840, 0x10e10c7422d3a40, 0x18d1147182514c0,
    0x51a39414d5708, 0x1406214d5708, 0x59467414e3850, 0x128ac14e3850, 0x280e94e3850,
    0x189103aa029aac8, 0x324415029cac8, 0x1891035a829c4c8, 0xc902daa029a8c8, 0x6728d6145a700,
    0x1aeb1945a940, 0x4e13212829c4c8, 0xce16516229c2c0, 0x1560ac15c2d3440, 0x63440c42d3548,
    0x14e1a07282d3508, 0x9616c163313440, 0x5386344302653300, 0x5582344a21653880]
private def c065_f : List Nat := [262020, 2032, 993, 224, 897, 384, 256, 0, 0, 8161, 496, 7, 7, 3, 1, 1, 1, 0, 0, 8129, 224, 7, 3, 0, 3, 0, 0, 0, 8065, 448, 1, 1, 3, 1, 0, 0, 3968, 1, 3, 1, 0, 0, 1792, 1, 0, 0, 3584, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c065_k : List Nat := [
    0x278d8c632945c4c0, 0x454eb8654a6a3840, 0x676c60a313500, 0x692d80a653440, 0x516e80a713508,
    0x6b46ac94e28c0, 0x14e16085946a8c0, 0x37868ad50168b840, 0x62ed80a519700, 0x6adaa0a8cca80,
    0x2ac674a8d4a40, 0x278d8e0d2945a640, 0x1786b2ca0a68b880, 0x6b2ca0b4ca8c0, 0x2b28d4a6a3840,
    0x14e064a1945a940, 0x1786b2cac14ca8c0, 0x614510a713b08, 0x8c02cac14ccad0, 0x178bb28d594e2840,
    0x14e1ad0c14e28c8, 0x5e34e165503299880, 0x9e04c103b5029c688, 0x358e94652949c640, 0x2a33b0a6cca40,
    0x2b45d0a65c640, 0x683380a6eca88, 0x4b46b0a65c680, 0x18b1035014aca58, 0x676a70148b840,
    0x58328ca66cc80, 0xc4749513540, 0xe44c148b840, 0x3ced50145a840, 0x5d6b80a68b880,
    0x16c819453440, 0xe388145a840, 0x5d6a7014ca8c0, 0x10298149cac8, 0x1865414e28c8,
    0x58c67615514c0, 0x160b194544c0, 0x5d45ca129c680, 0x168aa129c680, 0x1561208ab28b280,
    0x53041532cc280, 0x18c11da8328c280, 0x18d11c8d028b280, 0x1783d2cac1453880, 0x3d2d80a65c440,
    0x4d6b80a68cac0, 0x3b0694a69ca40, 0x2ced701453840, 0x3d1ca0a68ca80, 0x58951519740,
    0xa38c1453840, 0x39b27414cca80, 0x166a194cca80, 0xe34294cca80, 0x3d2cac1453880,
    0x2a457a14d4ac0, 0x128b194d4a40, 0x88ae14d4ac0, 0x18b11db0228b840, 0x18d09d4c428b840,
    0x18d09c8d028b840, 0x1785ced70148b880, 0x6b2ca0a6d18c0, 0xd0094a6d4ac8, 0x1890e0cc14aca88,
    0x5ced70148b880, 0x165a192a3880, 0x5cecb01499680, 0x16581949c280, 0x2ae8ba149c640,
    0x98d0151a748, 0x1ad10149c688, 0x18d062b032d1880, 0x6344813253840, 0x10e11c742253a40,
    0x18d10a9182d14c0, 0x6b2cac14d18c0, 0x144ac14e18d0, 0xd008e94d4ac8, 0x160ac14d4ac8,
    0x280e14d4ac8, 0x18d16588328b880, 0x52409432a3888, 0x18d16588328b880, 0x149144a982a3888,
    0x4ae8d6149c640, 0x1a094149c748, 0x8e19c744253a80, 0x4d102d18313548, 0x9615d15429c640,
    0x634508429c688, 0x14e1ad0a029c688, 0xd616516229c640, 0x5386344842653840, 0x538634520c653500]
private def c066_f : List Nat := [32705, 2016, 1985, 1921, 384, 256, 1, 0, 8129, 480, 15, 1, 1, 3, 1, 0, 0, 8065, 448, 1, 1, 3, 1, 0, 0, 1920, 1, 1, 1, 0, 1792, 1, 1, 0, 1536, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c066_k : List Nat := [
    0x278d5467614cb840, 0x138678580a714a88, 0x678d80a714a80, 0x3a34a0a714a88, 0x59469494dc680,
    0x18b1a8d494e3880, 0x14e16b1014cb850, 0x558e360d614d9680, 0x6246546a0a7228c8, 0x59ad8094dc680,
    0x55a8a0a7228c8, 0x18d0689014d9750, 0x10e06d1014d96a0, 0x6245d467414e3888, 0x518414a7158c8,
    0x1891a8d414e3888, 0x178cb28d614d9680, 0x14e1658014d9710, 0x11318a1a87a82a2858, 0x53863444032a3508,
    0x5634e165818293508, 0x654d9865194e9880, 0x530694a7194c0, 0x5174a0a71c4c8, 0x6946b0a65a8c0,
    0x4e1631414d3888, 0x63a58194d1a80, 0x6561a0a71a8c0, 0x6c8114d9740, 0x16b8094d3880,
    0x10c8c14d3280, 0x69729414cb880, 0x1069414d3888, 0x59467616914c0, 0x1039416944c8,
    0x5746761453880, 0x128b19453880, 0xe0741513888, 0x18d0ec8c1293540, 0x42856192a2b00,
    0x14e16a70328a840, 0x18d11c89828a640, 0x1785cad7014cb880, 0x50f640a7258c8, 0x67a580a653b00,
    0x1890a8b014da708, 0xb9e501a9a8c8, 0x118d416944c8, 0x68a5b014d9680, 0x16d1014d96a0,
    0x6560d614da640, 0x83b0151a8c8, 0x9d10155a8c8, 0x18d14d903293440, 0x634440b2a3500,
    0x14e15d50129a8c0, 0x18d10c7182914c0, 0x5133d014d5708, 0x1447014d5708, 0x6746ac1523850,
    0xe8ac1523850, 0x189128b182944c8, 0x52441582944c8, 0xc90280a529a8c8, 0x4b28d614da640,
    0x1658014da708, 0x4c12ea182944c8, 0x1304a182944c8, 0x10e1651632914c0, 0x1560ec15c293440,
    0x5304a03293508, 0x14e165818293508, 0x53863422c3854280, 0x14e18d0d384c280, 0x558530462a64c280,
    0x5585304ac264c280]
private def c067_f : List Nat := [32641, 960, 897, 128, 256, 0, 8065, 448, 1, 1, 3, 1, 0, 0, 1920, 0, 3, 0, 0, 768, 1, 0, 3584, 1, 1, 0, 1, 0, 1, 0, 0, 0]
private def c067_k : List Nat := [
    0x2783d0db014dc440, 0x624642ea0a722708, 0x696ca094da8c0, 0x6568a0a722708, 0x14e1658094dc4c0,
    0x178696d7014ca8c0, 0x6a0614a713b08, 0x178b968d614da840, 0x14e1641414da8c8, 0xd634e164158291898,
    0x178656d7014ca8c0, 0x6b1ca0a6558c0, 0x674540a723b08, 0x1890a09414da8c8, 0x57ad701293880,
    0x12d819293880, 0x55acb014d94c0, 0x15d811519700, 0x3568d614da840, 0xa0b014da8c8,
    0xad1014da8c8, 0x18d05d902299740, 0x42c3a0a2a3b00, 0x14e15d701293880, 0x18d10b918293280,
    0x696d7014d18c0, 0x9866294d4ac8, 0x160d414d4ac8, 0x200e94d4ac8, 0x18a12db0328b880,
    0x18b15da8428b880, 0x3968d614da840, 0x1641414da8c8, 0x14e164158291898, 0x9612d163293840,
    0x6344803293888, 0x14b0eea20293888, 0x52c3a20293888, 0x15609d15c293840, 0x538634370444a640,
    0x5585282b0384a640]
private def c068_f : List Nat := [32513, 896, 128, 256, 0, 896, 0, 1, 0, 1792, 3, 0, 0, 3584, 3, 0, 0, 3, 0, 0, 0, 0, 0]
private def c068_k : List Nat := [
    0x1786b1d9414d18c0, 0x6160a0a71ab08, 0x55867359414d3840, 0x18d0e51014d3948, 0xd618d0a511828a958,
    0xb1dd414e18d0, 0x6728d414e3850, 0xe51414e3850, 0x18d0ed8c2262700, 0x5d1d1414e28c8,
    0x165a014e28c8, 0x173a014e28c8, 0x14e15cb02299700, 0x14e162b0329c280, 0x18d0a076029a8c8,
    0x634312029a748, 0x334212029aac8, 0x14e0aba2029a8c8, 0x10e155a2029a660, 0x5386344501653880,
    0x5386344302653840]
private def c069_f : List Nat := [7936, 768, 0, 0, 1536, 0, 0, 1, 0, 0, 0]
private def c069_k : List Nat := [
    0x59b5ba14da840, 0xca02c0352998d0, 0x18a0e51582a3850, 0x18a1451432a3850, 0x1786343b5c44a700]
private def c070_f : List Nat := [7680, 1536, 0, 0, 1, 0, 0, 0]
private def c070_k : List Nat := [
    0x14e15cb0029a708, 0x14e1aca2029a708, 0x53813404e0654548]
private def c071_f : List Nat := [15360, 3, 0, 0, 1, 0, 0, 0]
private def c071_k : List Nat := [
    0x1585302940653508, 0x5386345820653508, 0x1585305943053508]
private def c072_f : List Nat := [7, 1, 0, 0, 0]
private def c072_k : List Nat := [
    0x9d54e18d06388a2c0]
private def c073_f : List Nat := [3, 0, 0]
private def c073_k : List Nat := []
private def c074_f : List Nat := [0]
private def c074_k : List Nat := []
private def c075_f : List Nat := [0]
private def c075_k : List Nat := []
private def c076_f : List Nat := [0]
private def c076_k : List Nat := []
private def c077_f : List Nat := [0]
private def c077_k : List Nat := []
private def c078_f : List Nat := [8188, 1382, 16376, 16299, 993, 64, 384, 0, 127, 508, 249, 8167, 1954, 1792, 0, 0, 2044, 63, 29, 63, 14, 60, 1, 1, 1, 0, 2037, 4092, 62, 63, 14, 60, 1, 1, 1, 0, 32743, 508, 1020, 508, 14, 30, 2, 1, 7, 3, 1, 1, 0, 0, 8098, 488, 28, 0, 3, 1, 1, 0, 0, 32260, 448, 2, 1, 3, 1, 0, 0, 96, 0, 0, 64, 0, 1, 0, 0]
private def c078_k : List Nat := [
    0x278686d8c16544c0, 0x178d884d4a69ca40, 0x62ad80a899700, 0x5c3550a65a300, 0x67ad8094d1700,
    0x5a2e50a65a300, 0x675940a563840, 0x5506949699500, 0x6ba540a85a700, 0x6746b0c4d4640,
    0x8e1183417118d0, 0x4e1a0b19a544c0, 0x4386475b01699500, 0x654d586b0a65a300, 0x654d586b0a65a300,
    0x1785cad80a85a700, 0x672ba0a463280, 0x5986acc4542c0, 0x3d2ba09513840, 0x6573a0a2e2840,
    0x6aee40b463880, 0x56b0d4a8e2640, 0x14e14d811899700, 0xcd102b0129c458, 0x278d946b194542c0,
    0x178d946b0a69c440, 0x6b2c60a68d4c0, 0x5346b0a699500, 0x6b6a80a85a700, 0x5946b0b4d4640,
    0x14e128b194542c0, 0x2783d2d2c1513840, 0x4d7280a65ca80, 0x1786aed681463880, 0x61008ca6acac8,
    0x149023ac1513948, 0xde34e0ed6422a3840, 0x1786a6588145d700, 0x285dd9674a6a5840, 0x6b1580a29d700,
    0x96e40a662358, 0x694a60b52b840, 0x6954a0a29c740, 0x5d9e54b4e5840, 0xde1a9aa145d700,
    0x1784cab94129c540, 0x1786b1d80a45d300, 0x6b1d80a45d300, 0x3d2a60952b840, 0x3caba0a2e2940,
    0x6ae6d4a4e5640, 0xcd110b0129c558, 0x1786b1ca8145d300, 0x2786b2560a68d500, 0x2786b1ca0a29d500,
    0x4380b850ca6a5460, 0x6b2560a68d500, 0x6b1d80a29d500, 0x97540a662358, 0x3d4b40c52b840,
    0x68eca0a29c540, 0xb8508b4e5660, 0x10a02bb0145d310, 0x10a02bb0145d310, 0x1783d294c152b840,
    0x278671a80a2eca80, 0x677580a2d5700, 0x68a160a6aca40, 0x4cad80b29c540, 0xb0308a774a88,
    0x14a0232c152b850, 0x1784c9db0129c540, 0x66aca0a2e2740, 0x57b4d4a4e5640, 0xcd022b0129c558,
    0x6280ae0c294e5650, 0x9e14911076029c548, 0x654cb90d6149c640, 0x1d58d4a6e1880, 0x5886b0949d700,
    0x3546aca263940, 0x57a8a0a2e16a0, 0x2daeaca663940, 0x14e11580149c748, 0x1d50d61499700,
    0x54c634a6e1880, 0x6ab560a663880, 0x55101499b18, 0x42d01499958, 0x5786aa145a300,
    0x383354a262740, 0x5786b0a299500, 0x58c6b0a29d500, 0x158b1145d300, 0x16850145a318,
    0x150b0949d700, 0x672d4414e2640, 0x68ea80a359880, 0x16a22151a640, 0x150aa125a700,
    0x651db01299500, 0x6b3580a45a700, 0x15e811299b00, 0x165811299700, 0x14b01299518,
    0x6b6588145a700, 0x1aeaa145a700, 0x4b90d6149c640, 0x15eb1189ca40, 0x8e12d2183118d0,
    0x23440583118d0, 0x14e1291632544c0, 0x178d558d6145a300, 0x672ba0a2a3440, 0x531ea0a6a14c0,
    0x5ac6b0a299500, 0x4d2d40a31a640, 0x6b93a094e1880, 0x6ba540a85a700, 0x5530d4b4e2640,
    0xcd186b0145a318, 0xce168b0145a318, 0xcd022b0145c298, 0x1785cac94145a700, 0x6ba520a899700,
    0x6aee20a6a3840, 0x3caba094e2940, 0x666ed4a6a3940, 0xcd022b0145a958, 0x58b0d598542c0,
    0x5746b0a68b500, 0x6a74a0a51a640, 0x59a8a0a51a858, 0x1621598542c0, 0x1189416542d0,
    0x1621598542c0, 0x68a554131a640, 0x631da0a519880, 0xaaa2131a640, 0x11a0a12ea640,
    0x6a727414e1880, 0x68aca0a31a740, 0x5ca114e1740, 0xd3a094e2940, 0x195414e16a0,
    0x676ccc1853500, 0xeeae1a53500, 0x54f51414e2660, 0x155a014e2660, 0x10e14db02299700,
    0x334050129c558, 0xcd011d60299518, 0x278d74676148b500, 0x694d60a713840, 0x5346b0b499500,
    0x5c3570a653300, 0x5704d4a2d1700, 0xbb460a753b08, 0x39464ca32b880, 0x14e128b1948c4c0,
    0x6549af0d61499500, 0x672d6094a3440, 0x22a6a0a6e1740, 0x54c338a761880, 0x568674a263880,
    0x5d2aa0c45a700, 0x2b30d4a6e2640, 0xcd044b01499518, 0xce06d101499518, 0x178d958d2949c440,
    0x4d46b0a6cc680, 0x63a8a0a6e16a0, 0x5704d4949d500, 0x574674a263880, 0x6770a0a2e16a0,
    0x5daeaca663880, 0xce12d10149c458, 0x477570148b540, 0x68eaa0a319880, 0x15d81948d500,
    0xc8ad1463940, 0x63a8a21499518, 0x64ed60a2628c0, 0x6b5560a663880, 0x68b01499518,
    0xcb01499518, 0x5746aa145a300, 0x15894949d500, 0x4d2d28151a640, 0xa8aa125a700,
    0x54e09a9299500, 0x6b6580a45a700, 0x14b01299518, 0x164a11299700, 0x6b6588145a700,
    0x1ac8a945a700, 0x1ae56145a700, 0x4af0d6149c440, 0x176b1189c640, 0x14e16212b2542c0,
    0x23441032542d0, 0x8e12d1182542d0, 0x14e16212b2542c0, 0x278631d541519880, 0x64cda0a6e2840,
    0x6529a0a71a840, 0x57aaa0b463880, 0x54e8d4a6e2840, 0x14e10d8194d4340, 0x466eb014d1740,
    0x68ad80a65c540, 0x15ca094d5700, 0xa91594a18c0, 0x3d2d2c1513840, 0x52a8d61699500,
    0x656580aa5a700, 0x14ca11899700, 0x6aed681463880, 0x234c152b888, 0x56a8d594a3840,
    0xe068152b888, 0x14e0ad44431a640, 0x14e0a915425a700, 0x1786aa5b0145a700, 0x66aca094e2740,
    0x5ceed4a6a3840, 0xcd022b0145c558, 0x62e2b414e1680, 0x9ca094e2740, 0x676cac1853500,
    0x173ba1653500, 0x66b51414e2660, 0x9da014e2660, 0x18a294e2660, 0x10e18db02299700,
    0x334030229c358, 0x14e06cb02299700, 0xcd011960299518, 0x59b5d6149c640, 0x18d15eb9c253500,
    0x156335d6229c640, 0x178d3856ec253500]
private def c079_f : List Nat := [4084, 116, 2035, 7684, 0, 0, 2037, 4092, 62, 63, 14, 60, 1, 1, 1, 0, 32743, 508, 1020, 508, 14, 30, 2, 1, 7, 3, 1, 1, 0, 0, 8098, 488, 28, 0, 3, 1, 1, 0, 0, 32260, 448, 2, 1, 3, 1, 0, 0, 96, 0, 0, 64, 0, 1, 0, 0]
private def c079_k : List Nat := [
    0x178db0599129a700, 0x478ba3528a662940, 0x278db06b0a459700, 0x6a3570a4cb940, 0x5986b0a459700,
    0x3a1ea8a2e2940, 0x3a3334a463940, 0x5b06b0a459700, 0x170aca4e3948, 0xce14d08189a318,
    0x458dd28d61459680, 0x6240b4518a6a28c8, 0x6b50a0a661898, 0xb860cd4e3888, 0x14e165801459710,
    0x14e165101459710, 0x6246b46a194e3888, 0x5634e16588029a708, 0x654dc86a594e1880, 0x563354a2e2840,
    0x58c654a6614c0, 0x4a354ca2e1540, 0x696540a31a640, 0x5c86b09519680, 0xaf340aae2948,
    0x5c86b0951c680, 0x14e150a594e1880, 0x10e0833414e32a0, 0x14e150ac94e3880, 0x6240b55cc14e3888,
    0x77560a2e1950, 0x617560a2e3850, 0x6b1680951d680, 0x3daea8a663940, 0x149142ac14e3888,
    0x5a45ca129a700, 0x3819d4a462740, 0x5a85d0a459700, 0x5986b0a45a700, 0x158b11299b00,
    0x10234189a318, 0x160a8989a700, 0x672d6812a2640, 0x68ed80a459880, 0x16a22189a640,
    0x150aa131a640, 0x6b54b01459680, 0x6b3580a29a700, 0x155821459680, 0x165811459700,
    0x22b01459898, 0x51a654189a708, 0x144a8189a708, 0x5528ba145a700, 0xa580145ab18,
    0x14e16588129a700, 0x5384b1129c780, 0x10e14d162299700, 0x478b81e2a9462740, 0x6b5a20a663880,
    0x5a2e50945a700, 0x418a74a6a1740, 0x381e54a2a1740, 0xbaa60a6a3948, 0x5a354ca2e3880,
    0x10e1458994cab00, 0x278db06b11459700, 0x3816749463540, 0x1503d4a6a1740, 0x281e34a6a1740,
    0x383174a2a2740, 0x772a0b4e2948, 0x5b06b0a29a700, 0xcd025501459518, 0xce155101459518,
    0x178db06b1145a700, 0x5834aca68bb00, 0x5b06aca661680, 0x3a1ea894e2940, 0x3a3174a363880,
    0x5b06b0a299700, 0x170aca6a3948, 0xce12c08145ab18, 0x58346a94cb500, 0x476a80a399880,
    0x6b419462940, 0x1458d14cbb00, 0x5ac5ca1459500, 0x696c60a68a700, 0xb3560a6a2748,
    0x168501459518, 0x160b11459700, 0x58163594e1540, 0xc3a894e2940, 0x696528151a640,
    0x143aa168a700, 0x5d069592d1500, 0xb3580a51a748, 0x1d8c18518d0, 0x1250c1311558,
    0xaf56814e2948, 0x1ba814e2948, 0x5594e2948, 0x5b06b19713440, 0x1250c1713548,
    0x14e160b0a299700, 0x334108429a318, 0xce14d0a029a318, 0x14e160b1129a700, 0x27868ed501459880,
    0x2d2d80a659500, 0x4d6520a69a840, 0x6172a0b4e3888, 0x5946b0a69a840, 0x14e125619451940,
    0x3b068e9451700, 0x696520a69a940, 0xd56094a3940, 0x160b19451ac0, 0x676b2814a3840,
    0x59457a16514c0, 0x6174a0a89a708, 0x1250c1451958, 0x51756814e3888, 0x2d4c14e3888,
    0x5946b194d3840, 0x16a0c14e3888, 0x14e16c44429a640, 0x14e15875428a700, 0x624512eb0149a708,
    0x6b6580949a700, 0xb4518a6e3850, 0x14902cb0149a708, 0x6b54b01459680, 0x16580949a700,
    0x512eb0149a708, 0x140a2149a708, 0x5528d6151a640, 0x16580149a708, 0x16510149a708,
    0x14e165818251518, 0x23448c3251950, 0x8e12d1182518d0, 0x8d023b182518d0, 0x6b46a2151c650,
    0x149144b1029a708, 0x14e1658c02d3508, 0x538234480b0518d0]
private def c080_f : List Nat := [4069, 8184, 4082, 8132, 2017, 480, 1921, 896, 256, 1, 0, 0, 124, 8167, 1954, 1792, 0, 0, 32743, 508, 1020, 508, 14, 30, 2, 1, 7, 3, 1, 1, 0, 0, 8098, 488, 28, 0, 3, 1, 1, 0, 0, 32260, 448, 2, 1, 3, 1, 0, 0, 96, 0, 0, 64, 0, 1, 0, 0]
private def c080_k : List Nat := [
    0x5386b9d681462840, 0x27868ed80a299880, 0x632d60a6a1680, 0x5a3550b459500, 0x2d7540a663840,
    0x5946b0a299680, 0xb3560a713b08, 0x3d46aca2a3880, 0x10e1558194cd500, 0x14e158ad1463840,
    0x3785d4ba814e2840, 0x1786b5560a663880, 0x570654c459500, 0x4d2c40955a640, 0x5d53a0a2e1880,
    0x512e40d51a708, 0x2b98a0a2e2ae0, 0x4e16d4194e2840, 0x14e14b1514e18c0, 0x378d746aa1459500,
    0x178d945d0a29a700, 0x5a2e70a68a700, 0x5545d0a299700, 0x97560a6a2748, 0x5945d0a29a700,
    0x14e158aa1459500, 0x14e158561459500, 0x3784d2ca8145a640, 0x5745d0a2d3300, 0x6b6a60a663880,
    0x574674a2a3880, 0x14e160aa145a640, 0x278d8a8d61299680, 0x624512ea0a51a708, 0x512ea0a51a708,
    0x6b58a0a4e28c8, 0xcd022b01299898, 0x14e1551012996a0, 0x624512ea8151a708, 0x5daeb0a89c640,
    0x149144a8151a708, 0x189144c2951a708, 0x178d528ba129a700, 0xce16510129ad18, 0x15e0cc014b4829a318,
    0x4383300a50299b18, 0x1562ce11086829c298, 0x5e0c902a960299a98, 0x628512eb01459710, 0x62c0b3580a68ab18,
    0x2786b6580a29a700, 0x62c0b4518a6a2858, 0xbb580a68ab18, 0x6b6540a31a700, 0x97540a661558,
    0x6b6a60b463840, 0x6b6580a29a700, 0xb4518b4e3850, 0x10a145b01459710, 0x18a145a21459710,
    0x1786aed681463840, 0x2784d5d80a29ca80, 0x676660a315700, 0x4d6c60a654a40, 0x5caea0c29a700,
    0x61008ca6aca88, 0x14a143ac1463850, 0x1785ca5b0129a700, 0x6a9da0a2e28c0, 0x5ceed4a4e3840,
    0xcd022b0129a958, 0x6280ce8c294e3850, 0x9e109150b6029a708, 0x654d786aa14cb500, 0x696c60a653840,
    0x4b0694949a640, 0x5a31b0a6d3300, 0x5745d0a2d3300, 0xb3580a6d3b08, 0x3b45cca2a3880,
    0x14e16095948a8c0, 0x278ca60d2949a640, 0x6b9d6094a2840, 0x6b4aa0a6e3840, 0x5546aca661880,
    0x568674a263880, 0x512ea0c49a708, 0x5ca8a0a6e3888, 0x4d186b0149a858, 0xce16d10149a318,
    0x558cd28d6149a640, 0x5d46b0a6cb880, 0x6b48a0a6e3850, 0x5945d0949a700, 0x574674a263880,
    0x6b58a0a2e18d0, 0xb460ca763888, 0x14e16510149a708, 0x6ae570148aac0, 0x68ed80a299880,
    0x1558194cd500, 0x158ad1463840, 0x4b08d2949a640, 0x652d60a662640, 0x6b5560a663880,
    0x130b0149aa58, 0x26b0149a858, 0x5746aa1459500, 0x168b0949a700, 0x4d2ca8145a640,
    0x160aa145a640, 0x6b54b01299680, 0x512ea0a51a708, 0x22b01299898, 0x16d811299700,
    0x512eb0149a708, 0x145b0149a708, 0x145a2149a708, 0x55a8d6189a640, 0x16510149a708,
    0x14e16314c2d14c0, 0x23440442d52d0, 0x8e1188682d42d0, 0x10e1651632514c0, 0x278631db01499880,
    0x1cf5a0a6e1880, 0x652d80a65a840, 0x6aed6094a3880, 0x54e8d4a6e2840, 0x10e06d8194d1b00,
    0x674cb014d3a40, 0x6ab580a65ab00, 0x15ba09515700, 0x1591594a1880, 0x3d2d8c1453840,
    0x6354b01a99680, 0x656580aa5a700, 0x6d811699b00, 0x6aed6414a3880, 0x143ac14a3888,
    0x56a8d594a3840, 0x15d0c14a3888, 0x14e15588425a640, 0x14e16215425a640, 0x1786aa5b0145a700,
    0x6a9da094e28c0, 0x5ceed4a6a3840, 0xcd022b0145a958, 0x636a7414e1880, 0x153a094e28c0,
    0x676cac1313500, 0x19db612d3500, 0x6a9d1414e28c8, 0x153a014e28c8, 0x83a294e28c8,
    0x10e14db02299700, 0x3340302299958, 0x14e154b0129a700, 0xcd021560299898, 0xd28c2951c650,
    0x9e1abb4c2d3500, 0x14e154b0029a708, 0x5382340718253950]
private def c081_f : List Nat := [65479, 1016, 992, 962, 961, 897, 384, 0, 0, 2040, 1008, 3972, 961, 448, 384, 256, 1, 0, 1016, 2018, 3974, 224, 192, 769, 0, 0, 8162, 504, 30, 2, 0, 3, 1, 1, 0, 0, 16262, 224, 496, 2, 0, 3, 1, 1, 0, 0, 1792, 1, 0, 0, 960, 3, 1, 0, 0, 3841, 384, 1, 1, 1, 0, 1792, 0, 0, 0, 512, 0, 1, 0, 0, 0]
private def c081_k : List Nat := [
    0x17869698c14d3840, 0x583474a2d4640, 0x518d7094d5700, 0x5633b0b455300, 0x6b5180a71ca80,
    0x4a32b0a65ca80, 0x278d94656129a640, 0x3786b6b20a4e3880, 0x5a33b094d3300, 0x590694a459680,
    0xbae60c4d3b08, 0x5505d0aa5a700, 0x378da333614d3300, 0x178d816b0a65d500, 0x5a2e50a65a300,
    0xbaa80a71a948, 0x3a2e4cd463880, 0x10e1439494d5700, 0x478d745ce1453300, 0x6240b34a0a69ab08,
    0xb34a0b4d3b08, 0x6946b0a69a840, 0x10e0e8b19451b00, 0x6240b34ac14d3b08, 0x603068a72cac8,
    0x10902d8c14d3b08, 0x178bb45c99463880, 0x9e34e1608ab28a8c0, 0x278d7064e92a2640, 0x52c674a4e1880,
    0x563334a4e1880, 0x2d6b20a4e3840, 0xbb3a0a8d3b08, 0x5745cca463880, 0x14e16a6192a2840,
    0x478d298ce94e1880, 0x3786b5560a2e3880, 0x54c67494e1880, 0x568634b463880, 0x516640ca9a708,
    0x64f0a0a662ae0, 0x14e1556094e3880, 0x478d4c66694e1880, 0x178d74654a6628c0, 0x563154a6628c0,
    0xb1e40aae2748, 0x554694951c680, 0x8e168ac94e3880, 0x478d6862e9463880, 0x6b6b40a2e3880,
    0x58c4d4a6558c0, 0x14e0a8a594628c0, 0x624512e54189a708, 0x5dae94a51c640, 0x109145a8189a708,
    0x178ab60d6145a700, 0xce0aca0145a958, 0xce04d18691029aa58, 0x5383341404299518, 0x1562ce10a12829c458,
    0x558e946b194cb880, 0x558e946b0a6518c0, 0x6346b0a7118c0, 0x582e88d29a700, 0x4a31b0a654ac0,
    0x6946b0b459880, 0x6a30b0a714ac8, 0x10e158b014cd710, 0x278d358ce94e1880, 0x378d54634a6628c0,
    0x624654610a72a8c8, 0x5a86549899700, 0x2b45cc94e3840, 0x5d50a0a661898, 0x5dadcc94e3880,
    0x4d1660c14e5650, 0x378db05d1129a700, 0x6c358ca4cd700, 0x594694a459700, 0x146aca4e3948,
    0x278d7462e9463880, 0x6946b0a6518c0, 0xa34a0a714ac8, 0x278cb60d61459680, 0x6240b46a0a6a28c8,
    0xb46a0b4e3888, 0x14e165801459710, 0x6240b46a194e3888, 0x5634e16581029a708, 0x27868ed501459880,
    0x587580a69c440, 0x5a29d0a29a700, 0x3d5d20a6a2840, 0xb34a0b4d3b08, 0x2946b0a75a840,
    0x10e15ca19455300, 0x58468e94d4640, 0x656980a65e500, 0xaae80a71ca88, 0x15ca094d5700,
    0x68b194d1b00, 0x5a31aa1699500, 0x145851899700, 0x2d6b2814e3840, 0x58c68e98514c0,
    0x5174a0a89a708, 0x650c1511958, 0xb34ac14d3b08, 0x2d7014d3b08, 0x3946b19553840,
    0x16b0814e3888, 0x10e153b0328d500, 0x10e0e8b1a28bb00, 0x23859758c14cc680, 0x597580a6542c0,
    0x6b6a60a2e3880, 0x6746b0a653940, 0x3786b556414e3880, 0xb3560a2e1750, 0x6b6b40a2e3840,
    0x6b5580951c680, 0x67aea8a663940, 0x8902dac14e3888, 0x5a855a1299700, 0x160b11299700,
    0x4d2ca8129a640, 0x5910d29459680, 0x6b6580a29a700, 0x16d1014596a0, 0x516654189a708,
    0x1400a1a9a708, 0x5528ba145a700, 0xa510145ab18, 0x4e13212829c458, 0x4d02e91029aa58,
    0xb1e5414e2748, 0x235414e2748, 0x5b068e9713440, 0x14e160b1129a700, 0x5745ce1453300,
    0xb34a0a69ab08, 0x68b19511ac0, 0x6b6b4414e3880, 0x1454c14e3888, 0x59467294d3840,
    0x14e1586ac28a700, 0x6245165d0149a708, 0xb46a0a6e3850, 0x149144b0149a708, 0x5165d0149a708,
    0x144b0149a708, 0x4b60d6149a640, 0x16580149a708, 0x8d023b182518d0, 0x23458032518d0,
    0x14e165818251518, 0xb46a2151c650, 0x149144b1029a708, 0x189145a8429a708, 0x14e1658182d3508,
    0x53823442206542d0]
private def c082_f : List Nat := [16194, 976, 3840, 192, 128, 256, 0, 16132, 480, 0, 3, 1, 1, 0, 0, 384, 0, 0, 1793, 128, 0, 1, 0, 768, 0, 0, 512, 0, 0, 0]
private def c082_k : List Nat := [
    0x3786465b014d9500, 0x55069494dc440, 0x6aed40b2a3880, 0x6ab0a0a722ac8, 0x10e0ad8094dab00,
    0x378652d3014da840, 0x4d6a80a2dca80, 0x270688a72ba40, 0x2786aed4c12a3880, 0x610610a4ecac8,
    0x178ab28d614da840, 0x14e0a4a014da948, 0x9e34e064ac3291940, 0x63468ae3014da940, 0x4d6a80a2dca40,
    0x6954a094dd880, 0x60c614a723a50, 0x10902ab014dab08, 0x3d2cac1293840, 0x6315b01519680,
    0x656580a35a700, 0x14d811519700, 0x6aed6812a3880, 0x143a816a3888, 0x68a8d614da840,
    0xa0b014da948, 0x10e15b941295700, 0x10e06c163291ac0, 0x4d6a8414dca80, 0x4ac67294d4a40,
    0x624542e94151a708, 0x314614a723a50, 0x6aed4c12a3880, 0x2b28d614da840, 0xa4a014da948,
    0x14e064a18291958, 0x61061114ecac8, 0x149143a982a3888, 0x14e15d6102a3888]
private def c083_f : List Nat := [64516, 896, 128, 0, 0, 1792, 0, 1, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 0, 0]
private def c083_k : List Nat := [
    0x3786aa5b0129a700, 0x6af5d4a4e3840, 0x62850e8c294e3850, 0xde14914296029a708, 0x676cac1313500,
    0x656b1414e28c8, 0xaba014e28c8, 0x14e154b0129a700, 0x5128c2951c650, 0x5e19db5c253500,
    0x14e154b0029a708, 0x14e0aca2029a708, 0x5382340318651950]
private def c084_f : List Nat := [192, 0, 0]
private def c084_k : List Nat := []
private def c085_f : List Nat := [128, 0]
private def c085_k : List Nat := []
private def c086_f : List Nat := [1, 0]
private def c086_k : List Nat := []
private def c087_f : List Nat := [0]
private def c087_k : List Nat := []
private def c088_f : List Nat := [93030, 262128, 507, 126, 88, 15, 15, 15, 7, 3, 7, 3, 0, 0, 0, 0, 262059, 5848, 2042, 2042, 88, 15, 15, 15, 7, 3, 7, 3, 0, 0, 0, 0, 16353, 1008, 15, 10, 7, 1, 3, 1, 1, 0, 0, 13697, 64, 7, 0, 0, 0, 0, 8064, 1, 5, 1, 1, 0, 0, 512, 0, 3, 0, 0, 0, 0, 0]
private def c088_k : List Nat := [
    0x672ab0145a640, 0x4d6b10a68b280, 0x4d6b10a68b280, 0x6963a0a68b880, 0x55819511700,
    0xd4a0951a700, 0x150959454640, 0xe8b1145c640, 0x11c681462640, 0x476343150a2c0,
    0x396c0ca256500, 0x1a3570a6d4540, 0xe2a214ca2c0, 0x143aa14cc2c0, 0x12b8114cc2c0,
    0x11c68150a2c0, 0x672d501299680, 0x16a819299880, 0xe5811299700, 0x11c881299680,
    0x4d6541948c2c0, 0x475380a2accc0, 0x103aa14cd2c0, 0x12ca1948c2c0, 0x11c68148c2c0,
    0x69694c14a3840, 0x696c60a4d18c0, 0x1294194a3840, 0x12d2194a3840, 0x11a70128b880,
    0x64e47412554c0, 0x6761a0a51a700, 0x162819255700, 0x123a11254ac0, 0x9c8c1253500,
    0x677294150a700, 0xec42950a700, 0x16c41950a700, 0x1c54151a708, 0x68ad8c14d18c0,
    0x1185414e28c8, 0x1a0b195518c0, 0x6746aa129c680, 0xe8aa129c680, 0xc454189c688,
    0xe8b1189c640, 0x1561088ea2cc4c0, 0x63432222e14c0, 0x43440ca2e54c0, 0x14e1696842e14c0,
    0x189120d5a2654c0, 0x14e150a633114c0, 0x18d1148582d14c0, 0x438659b94148d300, 0x4d6a10a6ca2c0,
    0x2d7280b2ab840, 0x6972a0a2e28c0, 0x6ba580a6d14c0, 0x14e11ca1948c280, 0x18d12581948b280,
    0x18d15970148b880, 0x27865647414ca2c0, 0x4d5110a6ea2c0, 0x43a3a0a2d44c0, 0x4334a0a6d14c0,
    0x5d5380a2ea8c0, 0x69ad80a6d14c0, 0x474694949c680, 0x18d11d81948c280, 0x18d11d81948c280,
    0x18d11c8c148b280, 0x2786aeb3014ac680, 0x6963a0a2d18c0, 0x5d5380a2e98c0, 0x398ba0a8d4a40,
    0x479ca0949ca80, 0x68ed80a6d4340, 0x694580a6d58c8, 0x18d15d22149c680, 0x18d12d81948c680,
    0x149143b0149c688, 0x659b94148d300, 0x16a819299880, 0x1587512a18c0, 0x15970148b880,
    0x47ad42168b280, 0x474694a49c640, 0x1205592a1680, 0x11d81948c280, 0x11c8c148b280,
    0x3d2ba812a3840, 0x4ceca0a45c680, 0xa54192a3840, 0xe56112a3840, 0xcc8c148b880,
    0x652b94145a840, 0x672ca0a29c680, 0x15562145a840, 0x11ca1145c640, 0x11a90145a640,
    0x5ced50168b880, 0x15d42168b880, 0x165a192a3880, 0x144ac14a3888, 0x675cb01499a80,
    0x165819499880, 0x103b0149c688, 0x46a8d2949c640, 0x118b0149c688, 0x158b0149c688,
    0x11eb0149c688, 0x18d0b2b03253840, 0x634580b313500, 0x634341c254440, 0x14e1147412d44c0,
    0x18d155903253440, 0x18d11ab03254440, 0x18d11a918253440, 0x178c742d2949c640, 0x621eb0a6cca80,
    0x1546b0a65c740, 0x681e80a6eca88, 0x5946b0a65c680, 0x18a103d014aca58, 0x18b1035014aca58,
    0x1d1474148dcc0, 0x695580a65c680, 0x1447494d44c0, 0xec609513500, 0xca8c148b940,
    0x3ced50145a840, 0x658194d1500, 0x15b50145a840, 0x5d727014ca8c0, 0x106ac14a58c8,
    0x1039414d44c8, 0x235414e28c8, 0x5946ae14d14c0, 0x1607614d14c0, 0x2746aa129c740,
    0xe8aa129c680, 0xa8aa129c740, 0x15611052b2cc280, 0x63440532e1880, 0x15611856328d280,
    0x4344053263a80, 0x18d11d50328c280, 0x18d11c71028b280, 0x1783d2d4c1463880, 0x4d7380a68cac0,
    0x39a27414cca80, 0x12a8194cca80, 0xea6214cca80, 0xe44294cca80, 0x4cad8c18d14c0,
    0x18d0e52c22a3840, 0x18d0e52c22a3840, 0x18d0634e028b880, 0x5d2e8c14d18c0, 0x1747294d18c0,
    0xd040e94d4ac8, 0x1608c14d4ac8, 0x286214d4ac8, 0x18a1658432ab880, 0x52409432a3888,
    0x18d15d68428b880, 0x52408832a3888, 0x18d1654432a3880, 0x1491445582a3888, 0x14e163b022d18c0,
    0x5386345842653840, 0x538634261c253500]
private def c089_f : List Nat := [1023, 2040, 12, 63, 62, 12, 1, 1, 1, 0, 1017, 4092, 63, 62, 12, 1, 1, 1, 0, 65511, 2044, 1020, 1020, 62, 30, 6, 15, 3, 3, 3, 3, 1, 0, 0, 65350, 1000, 488, 28, 6, 3, 1, 7, 1, 1, 0, 0, 16128, 1, 1, 3, 1, 0, 0, 96, 0, 0, 192, 0, 0, 1, 0, 1, 0, 0]
private def c089_k : List Nat := [
    0x3dad42145a700, 0x162819455700, 0x11d81145c740, 0x5d234294ca300, 0x5d9a10a2cab00,
    0x3d6c0ca311540, 0x5d2c60a2d5500, 0x1634294ca300, 0x2d5014ca318, 0x16b4214ca300,
    0x694a7416a3840, 0x6ad580a65ca80, 0x6b3460a4d1b00, 0x1017416a3850, 0x1317416a3850,
    0x217416a3850, 0x652c7412d1500, 0x9d819311540, 0x115819654540, 0x6aa68c14d1b00,
    0x1aace14d1b00, 0x674694189c650, 0xe8b0189c650, 0x18a0e8a60299710, 0x6243b60299710,
    0x14a158a44299710, 0x178652b9414ca300, 0x695aa0a2e2840, 0x432ca0a6d1580, 0x5d6a10a6ca300,
    0x6953a0b2a3840, 0x6764a09499700, 0x6b3580a6d1500, 0x4dad80b49c640, 0x18d11d81948c340,
    0x18d12c81948b340, 0x18d0e56094a3940, 0x6b5e50168c2c0, 0x972a0a2e2858, 0x57ad10a653500,
    0x5946a0a8d4458, 0x16541988c2c0, 0x10394168c2d0, 0x16581948c2c0, 0x6b2acc12a3840,
    0x675d80a45ca80, 0x6aa4a0a6d1b00, 0x1654192a3840, 0x1654192a3840, 0x144ac12a3850,
    0x68ea94145c680, 0x15d42145c680, 0x15aa2145a700, 0x5cec941499700, 0x118b0149c748,
    0x58f5b0149c640, 0x11d10149c748, 0x18d154b03253500, 0x634555c2544c0, 0x18d162b032544c0,
    0x62c09715414e2858, 0x6a6340a72ba40, 0x66d4a0951aa40, 0x5ad418a70b280, 0x57a214a319680,
    0x6b6c60c4d1500, 0x6a2260a8eca88, 0x18b1015414e2858, 0x14b0215414e2858, 0x18b0429414ca958,
    0x65457ae621453500, 0x6953a094e2840, 0x22aca0a719780, 0x5d5d10a68b300, 0x57b310a28d700,
    0x6b6580a699700, 0x69ad80a69c640, 0x18c125a19453540, 0x18d1658194544c0, 0x62c4b45d014d4458,
    0x6a0c60a72ba50, 0x4dad80a65c680, 0x5bb340c4ca300, 0x6a2160a8eca50, 0x69ad80a65c680,
    0xb4518a7196a0, 0x14b170b014d4458, 0x18d1057014d4548, 0x694b5414e2840, 0x6ad580a65ca80,
    0x517540a7196a0, 0x1033414e2868, 0x171d414e2858, 0x21d414e2858, 0x68ea7414628c0,
    0x6523a0a2cd500, 0x162819453b00, 0x16c819453500, 0x12b61146cac0, 0x5d734214ca300,
    0x2d5014ca318, 0x16b4214ca300, 0x69595416a3840, 0xb25c0a4d1b18, 0x1694198a3840,
    0x141ac18a3850, 0x16a2198a3840, 0x65647412d1500, 0xab819311540, 0x1658194544c0,
    0x512eb014d1518, 0x145d014d1518, 0x1401614d1518, 0x4b45d0169c650, 0x168d0169c650,
    0x28a2169c650, 0x18a12895828c2d0, 0x52840582a18d0, 0x32840c82a58d0, 0x18d16588328c2c0,
    0x6284b4328c2d0, 0x18a105b1828c2d0, 0x18d16588328c2c0, 0x278675ab0145ca80, 0x64e4a0a65d500,
    0x6ace80a69ca40, 0x5ceca0a899700, 0x6b0380a6acac8, 0x18a16381946ca80, 0x18d0ac819453b00,
    0x1786aa39414d1b00, 0x6ae4a0a65ab00, 0x6a8ba0c4d4a40, 0x5ceca0a85a700, 0xac614a71aa60,
    0x10b0859414d1b18, 0x672a741463880, 0xee81145d700, 0x15c81145d700, 0xac819454ac0,
    0x6a8bb014d4a40, 0x1616114eca40, 0xa96214d4a40, 0x2d1c741454ac0, 0x154819453b00,
    0x155819853500, 0x6aed501899700, 0x143941899710, 0x4d427014eca88, 0x1606814eca88,
    0x1284c14eca88, 0x284214eca88, 0x18d1654432a3840, 0x52409432a3850, 0x18d1654432a3840,
    0x52808432a3850, 0x18d1652832a3840, 0x14a1443582a3850, 0x3d1a94145ca80, 0xed42145c680,
    0x5ce5d01499700, 0x23b0149c748, 0x68f5b0149c640, 0x11d10149c748, 0x198b0149c748,
    0x18d154b03253500, 0x6342b5c2544c0, 0x18d155903253500, 0x18d162b032544c0, 0xd28c294e2858,
    0x10a02bb60299710, 0x18a11d02529c650, 0x18a11d16029c650, 0x378634554c653500, 0x178634554c653500]
private def c090_f : List Nat := [16376, 88, 1, 2, 0, 255, 7, 7, 3, 3, 0, 0, 0, 0, 254, 7, 3, 3, 0, 0, 0, 0, 252, 3, 3, 0, 0, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 0, 0, 2, 0, 0, 0]
private def c090_k : List Nat := [
    0xed42129a700, 0x2819295700, 0x62b03291700, 0x18132a1740, 0x15991029a640,
    0x3d6942145a700, 0x14551944a8c0, 0x18589944d700, 0xe468144a700, 0x3d2d819451500,
    0xec819451540, 0x16b119451500, 0xdc701451500, 0x4ced6814628c0, 0x1288c1455518,
    0x23b01455518, 0x11d68428a2c0, 0x442328a2c0, 0x30e228c2c0, 0x16a21c2a22c0,
    0xe875428c2c0, 0x11d70228c2c0, 0x1238d028a2c0, 0x68ea8c1469880, 0xa5819451700,
    0x153819469880, 0xe3501459880, 0x4d46b194918c0, 0x1288c14958c8, 0x2b701495d08,
    0xe528429a640, 0x14232a2640, 0x306231a640, 0x16a2c42a2640, 0xe530231a640,
    0xa855c24a700, 0x11c88829a640, 0x3d6434149a700, 0x1448c148ab18, 0x2c8c14aa708,
    0x10c742254ac0, 0x481a251700, 0x181a2d4340, 0xd4741295700, 0x165503251700,
    0xad9032514c0, 0x1139182514c0, 0x16c88328a700, 0x5b6328a700, 0x15da4429a700,
    0x12d4182a28c8, 0x40982a28c8, 0x12a1632918c0, 0xa46282d3508, 0x4118313548,
    0xac12b353440, 0x63436428614c0, 0x63428438514c0, 0x43446194654c0]
private def c091_f : List Nat := [16373, 32764, 126, 120, 15, 15, 15, 7, 7, 3, 3, 0, 0, 0, 0, 254, 63, 62, 12, 1, 1, 1, 0, 255, 7, 7, 3, 3, 0, 0, 0, 0, 254, 7, 3, 3, 0, 0, 0, 0, 252, 3, 3, 0, 0, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 0, 0, 2, 0, 0, 0]
private def c091_k : List Nat := [
    0x639b941455500, 0x68ed60a2a1880, 0x5d6580a699680, 0x16a81945a840, 0xe5609513500,
    0xe5611463840, 0x15a701453840, 0x431e9414d14c0, 0x11ca094d44c0, 0x63a214d14c0,
    0x63a114e18c0, 0x10c7014d14c0, 0x4ce94214ea2c0, 0x4ceca0a2d44c0, 0x12541954a2c0,
    0x11d8114cc2c0, 0x11c8c14514c0, 0x4d2d4c1462640, 0x672d80a4d3300, 0x160aa165a640,
    0x125a19462640, 0x11c681462640, 0x695394129c280, 0x599c14a4cc4c0, 0x15d421299700,
    0x114a1929c280, 0x11a901299680, 0x8ee5414e28c8, 0x235414e28c8, 0x1039414d44c8,
    0x23d414e28c8, 0x6b9cb014d14c0, 0x186b014d3508, 0x118b014d54c8, 0x23b014d44c8,
    0x55acb0169a640, 0x1a0b0169a748, 0x102b0169c688, 0x18d15590328a2c0, 0x634481328c2c0,
    0x634441c28b280, 0xce12b94228c2c0, 0x18d114b0328b280, 0xcd196ac12a28c0, 0x18d1146e028a2c0,
    0x8ee7414618d0, 0x5d5a80a66a840, 0x57ad10a2d3500, 0x5946a0a6a2858, 0x257414618d0,
    0x1039414cc2d0, 0x257414618d0, 0x5ceb50146b840, 0x675d80a29ca80, 0x68ad80a699940,
    0x15d42146b840, 0x165419463840, 0x144ac1463850, 0x68ea94129c680, 0x15d42129c680,
    0x15aa2129a700, 0x6763b014d5300, 0x23b014d3948, 0x5728d414e3850, 0x15d1414e3850,
    0x189014b032aa708, 0x52405032a2748, 0x14915856029c688, 0x47a9a214d3440, 0xe0559462840,
    0x118959454440, 0x11c701453440, 0x46658314d3440, 0x62a194a18c0, 0x10ca194d4440,
    0x11990149a640, 0x57acb0149a640, 0x120ac14a2748, 0x18570149a948, 0x11ca422e3280,
    0x481a2cc280, 0x481a261680, 0x12ca132cc280, 0x125153261680, 0x11cb422cb280,
    0x11c4e028b280, 0x631dac14a1880, 0x6b8194a1a80, 0x14d819499880, 0xcc701499880,
    0x399db01499880, 0xe0ac14a5888, 0x1447414a1898, 0x114a432a2640, 0x2423262640,
    0x462225a640, 0xaaac4262640, 0x11cb0225a640, 0x15915425a700, 0x11a90829a640,
    0x68ea94145c680, 0xa0ac1462958, 0x22ac1462958, 0x11994229c640, 0x522229c640,
    0x1622299700, 0x11a94129c680, 0xd334429a840, 0x159a84299700, 0x1198a0299680,
    0x15d94225a700, 0x576225a700, 0x15aac426a700, 0x12ab03299a80, 0x70229c748,
    0x1ad6029a708, 0x194a2029a748, 0x4b0229c748, 0x19416029a708, 0x6345903253500,
    0x63445032544c0, 0x63422838518c0]
private def c092_f : List Nat := [524263, 8188, 56, 30, 14, 15, 7, 1, 3, 1, 1, 0, 0, 8188, 30, 56, 14, 15, 3, 3, 3, 3, 1, 0, 0, 4092, 62, 62, 1, 7, 7, 3, 1, 1, 0, 0, 254, 7, 3, 3, 0, 0, 0, 0, 254, 7, 7, 3, 0, 0, 0, 0, 22, 1, 0, 0, 31, 1, 1, 1, 0, 0, 31, 3, 3, 1, 0, 0, 15, 3, 1, 0, 0, 7, 1, 0, 0, 7, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c092_k : List Nat := [
    0x694d6814e3840, 0x12a6094e3880, 0x1435494e3880, 0xa38414d3840, 0x3ced50129a840,
    0x5d7380a4cb880, 0x65819691500, 0x16c819293440, 0x15b50129a840, 0x495a8314cb280,
    0x1857114cb300, 0x1427094eb880, 0x1235014cb280, 0x47ab42146b280, 0x5d7380a68a8c0,
    0xf0b11459700, 0xa58194542c0, 0x11b50145c280, 0x5d727014cb880, 0x1027414e3888,
    0x227414e3888, 0x839414d3948, 0x59467616914c0, 0x1607616914c0, 0x5946559463880,
    0xe8751463940, 0x16851946b880, 0x1560e8761293500, 0x63451192944c0, 0x14e068aa328a8c0,
    0x634109c28a700, 0x156128a63293440, 0x18d11c660293440, 0x695c741294440, 0x5984d4a4d9680,
    0xf5609893500, 0x15581929a840, 0x5c8c1293500, 0x22a69414d9700, 0x54a214d9680,
    0xa4a094da700, 0x8a9014d9700, 0x45aba214cb280, 0xa03614d9680, 0xa58094da700,
    0x1147014cb280, 0x46b194145c680, 0x68ed80a6918c0, 0xd0749523880, 0x16681944c4c0,
    0x11a30145c680, 0x8ead416a28c8, 0x1189416944c8, 0x255416a28c8, 0x58b09a94d9680,
    0x84b014da708, 0xad1014da708, 0x2d60d294da640, 0x110b014dc688, 0xad1014da660,
    0x15610a12b293840, 0x1343a1c294440, 0x634161c294440, 0x18d05d903291540, 0x634161c291500,
    0x14e10b943294440, 0x18d1198e0293440, 0x19468e94cb880, 0x6545d0a6518c0, 0x2b8610a714ac8,
    0x128ac94e3880, 0x1583014eb850, 0x1687494e3880, 0x4328d294d9680, 0x6545d0a64a8c0,
    0x3436a0a722948, 0x60b014d9710, 0x60b014d9750, 0x44b014d9710, 0x49ad2816a22c0,
    0xe8ae12944c0, 0x574676144b880, 0x594694a6918c0, 0x1288c94eb880, 0xa8b1944b940,
    0x4760d29459680, 0x69ad80a68a8c0, 0xc4b01459710, 0x6d1014d96a0, 0x9460e94e3888,
    0x105ac14e3888, 0x1457414e3888, 0x4d28d614d9680, 0x12d1014dc688, 0x18b1057502a2858,
    0x6344103293508, 0x14e125118293548, 0x18d1856a029a948, 0x68eaac1461880, 0x11d6114618c0,
    0x155819459880, 0xe3501459880, 0x5946aa14d9680, 0x847414d3948, 0x2c5014dd688,
    0xf5701293500, 0x441929ab00, 0x30d12a3940, 0x15530329a840, 0xe58c1293500,
    0x5e8c228c740, 0x14b4e028a8c0, 0x64e474144d4c0, 0x1356094e3880, 0xa581944a700,
    0xd48c144b500, 0x5d567014cb880, 0xa8b014da708, 0x85b014da708, 0x257414e3888,
    0x63b03291500, 0x480b293500, 0x4a132a3840, 0x15b4292a28c0, 0x5cb03291500,
    0xcbd0229c340, 0xcb918291500, 0x15875428c2c0, 0x50cc2944c0, 0x125a8328a2c0,
    0x1234e028a2c0, 0x58c39a94918c0, 0x2b5014a9b18, 0x1252c22e2640, 0x30a129a700,
    0x15055c24a700, 0x40542da640, 0x1254432a2640, 0x11c46029a640, 0x59ae81948c4c0,
    0x1448c148ab18, 0x2c8c148ab18, 0x16c503253300, 0x281c2514c0, 0x5813253300,
    0x1559032514c0, 0x58132542c0, 0xe4742253300, 0xa27182542c0, 0x1289582944c8,
    0x40982a28c8, 0x40d02a58c8, 0x236a82a28c8, 0x4b432944c8, 0x105b182944c8,
    0x254e82a28c8, 0x16519c2914c0, 0x41032944c8, 0x12d1182944c8, 0x16412b2914c0,
    0xac11d2d3440, 0x4103293508, 0x160b18293508, 0x12c163293440, 0x634460a661880,
    0x18d05a85c280, 0x634268384c280, 0x2344a11663880, 0x634470344c280, 0x634480b461680]
private def c093_f : List Nat := [524102, 8168, 56, 14, 3, 1, 7, 1, 1, 0, 0, 2024, 28, 0, 3, 1, 1, 0, 0, 252, 7, 3, 0, 0, 0, 0, 22, 0, 0, 0, 31, 3, 1, 1, 0, 0, 15, 1, 1, 0, 0, 3, 0, 0, 15, 1, 1, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c093_k : List Nat := [
    0x64cc9414dd440, 0x10ea194e1880, 0xd41494dc540, 0xd19014da300, 0x6529ac14e2840,
    0xa5a094e28c0, 0xe09494dc540, 0xd43014da840, 0x5cea7012ab880, 0x1658192ab880,
    0x15d4212ab880, 0x3d35b014d9880, 0xf58294d9880, 0x64e8ba14da840, 0x98b014dad08,
    0xe0d014dc548, 0xed1014dd888, 0x18d063ac22a18c0, 0x434181a299b00, 0x18d194b03293300,
    0x134261c294a40, 0x14e14ab03299880, 0x18d0cc6a0299880, 0x68cdb014da840, 0x40b6a0a723548,
    0xe0b014ddc50, 0xc1d014dc350, 0x68a9b01693840, 0x4ce5b0145a640, 0x6b2d80a68b880,
    0x11d82945a640, 0x6b2b8414ea8c0, 0x1447414e28c8, 0x58e8d614da840, 0xe51014dc548,
    0x4e0a51182958c8, 0x14b1446a82a1898, 0x6aad7014ca8c0, 0x1107414e28c8, 0xad6214ca8c0,
    0xc2b014dc548, 0xceb02299700, 0x380a29d700, 0x421a2a18c0, 0x15b4292a3880,
    0x5cb02299700, 0xa1b032942c0, 0x15a2e0293840, 0xe52c22a3840, 0xa52832a3840,
    0x9c318293840, 0x5cee70148b880, 0xe08c14aca88, 0xe08c14aca88, 0xaa903253a40,
    0x18132d1b00, 0xa2b03254640, 0x1813311700, 0xcc742313300, 0xe2918253440,
    0x1658432ab880, 0x9432a3888, 0x15d68428b880, 0x8832a3888, 0x1654432a3880,
    0x1445582a3888, 0x163b022d18c0, 0xac1632918c0, 0xe515a2a3840, 0x40832a3888,
    0x8d1532a3940, 0x50832a3888, 0x160a982a3888, 0xe515a2a3840, 0x634384445a640,
    0x634341425a700, 0x6342284662640, 0x634460c45a640]
private def c094_f : List Nat := [523780, 4032, 1, 1, 3, 1, 0, 0, 22, 1, 0, 0, 7, 1, 0, 0, 7, 1, 0, 0, 15, 3, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c094_k : List Nat := [
    0x3d1a94129ca80, 0xed42129c680, 0x696bb014d18c0, 0x23b014d4748, 0x68f5b014d3840,
    0x15c1014d3b08, 0x1709014d5708, 0x18d15411828ab18, 0x22409432a3888, 0x18d17091828d518,
    0xcd022b1828c558, 0xe968429ca40, 0x340c29c680, 0xe294129ca80, 0xca8e0299500,
    0xed8c226a700, 0x3b6225a700, 0x15588326a700, 0x153a8425a700, 0x11ab05299680,
    0x50329c548, 0x1a5b03299880, 0x1a96029a708, 0xd416029a708, 0x211829ab08,
    0x311029c748, 0x9da2029a660, 0x590329d508, 0x9c16029a748, 0x9896029a708,
    0x4341b02653300, 0x18d05a8542c0, 0x6342901653500, 0x63423038514c0, 0x6341903451700,
    0x63453034542c0]
private def c095_f : List Nat := [992, 1, 0, 3, 0, 0, 1, 0, 1, 0, 0]
private def c095_k : List Nat := [
    0x174dab2918c0, 0xe501d2a3850, 0xe51582a3850, 0x634574c45a700, 0x634574c45a700]
private def c096_f : List Nat := [448, 1, 0, 1, 0, 0]
private def c096_k : List Nat := [
    0x15c94029a708, 0x53869634518c0]
private def c097_f : List Nat := [896, 1, 0, 1, 0, 0]
private def c097_k : List Nat := [
    0x6342900653508, 0x6345823053508]
private def c098_f : List Nat := [3, 1, 0, 0]
private def c098_k : List Nat := [
    0x14e18d12328a8c0]
private def c099_f : List Nat := [3, 0, 0]
private def c099_k : List Nat := []
private def c100_f : List Nat := [2, 0]
private def c100_k : List Nat := []
private def c101_f : List Nat := [0]
private def c101_k : List Nat := []
private def c102_f : List Nat := [0]
private def c102_k : List Nat := []
private def c103_f : List Nat := [262119, 2764, 24, 14, 1, 1, 1, 0, 4092, 14, 24, 6, 7, 1, 3, 1, 1, 0, 0, 2044, 28, 28, 0, 3, 3, 1, 1, 0, 0, 88, 0, 0, 0, 124, 3, 0, 0, 0, 0, 10, 0, 0, 10, 1, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c103_k : List Nat := [
    0x2b5094d3b00, 0x1234414cb880, 0x676b50128a8c0, 0x5d5910a4d3b00, 0x142b1928b500,
    0x11c68128a8c0, 0x147414d3b08, 0x5a356a129b500, 0x14589929ab00, 0x14e141aa328a8c0,
    0x634029c28a700, 0x18d0e385028a700, 0x5d2c61129ba40, 0x58358ca4d1d00, 0xd4a1928ab00,
    0xe28c128b500, 0x6d2d8194c9500, 0x15d1094d2700, 0x547014d1700, 0x4d6c2194d2300,
    0x12b8094d2700, 0x11b8414d2300, 0x3d69621452700, 0x5c32b0a69b300, 0x1453194528c0,
    0xe18c1452700, 0x5d1462929b500, 0x16282929b500, 0x5b06b194d2300, 0x257014d2708,
    0x15d1014d2708, 0x4ac67294528c0, 0x1650c1452958, 0x18c161a8329ab00, 0x634261c289500,
    0x156155623289500, 0x18d0dc4e0289500, 0x4a358c94d3940, 0x5c2c08a714ac8, 0x607414cbb10,
    0x1447494d3940, 0x5d0d8c14d3b00, 0x617580a7128c8, 0x12c6094d3b00, 0x257014c9710,
    0x696c28169a300, 0x5a29ce145b880, 0x5832b0a699b00, 0x141b19453940, 0x48ed8c1451cc0,
    0x5d2c20a69ab00, 0x12c0c1451b18, 0x5d2b8414d3b00, 0x257014d3b08, 0x5b05d194d1700,
    0x12c0c14d3b08, 0xce12c09828ab18, 0x18b023aa028ab18, 0x142ae129b500, 0x11c4c828a8c0,
    0x5d1c2294d2700, 0x2bb014d2708, 0x16b2214d2700, 0xdc54129ab00, 0x14856328b500,
    0x158ae22898c0, 0xdc710289500, 0x12988329a300, 0x11b85029a300, 0x1033542ea640,
    0x6542e2640, 0xe42d02a2640, 0x5d0c62949b500, 0x24ac14a2748, 0x158ae22c9880,
    0x5413259b00, 0x17542225b300, 0xe2710251700, 0x1622c529b500, 0x554429b508,
    0x2aae029b508, 0x16aa4429b500, 0x160b13299500, 0x20c429b508, 0x1550e029b508,
    0x160b1a29b300, 0x11c0a82d2708, 0x1607622e2640, 0x63418846522c0, 0x634305c4542c0]
private def c104_f : List Nat := [192004, 704, 0, 1, 0, 10, 0, 0, 1, 0, 7, 1, 0, 0, 1, 0, 0, 0, 0]
private def c104_k : List Nat := [
    0x68ec7412928c0, 0x512eb014db310, 0x2ca814dbb08, 0x1891059582928c8, 0x11c7412928c0,
    0x1139182894c0, 0x165b03252700, 0x165818292ac8, 0x48c3292948, 0x12d1182928c8,
    0x23b182928c8, 0x6344702649500]
private def c105_f : List Nat := [160, 1, 0, 1, 0]
private def c105_k : List Nat := [
    0x144b1829b310, 0x6285b4c652700]
private def c106_f : List Nat := [448, 1, 0, 1, 0, 0]
private def c106_k : List Nat := [
    0x15d8c029ab08, 0x13448130528c8]
private def c107_f : List Nat := [1, 0]
private def c107_k : List Nat := []
private def c108_f : List Nat := [2, 0]
private def c108_k : List Nat := []
private def c109_f : List Nat := [0]
private def c109_k : List Nat := []
private def c110_f : List Nat := [65528, 65478, 1016, 1016, 7, 7, 7, 3, 3, 3, 0, 0, 0, 0, 56000, 7, 7, 3, 1, 0, 0, 0, 8161, 240, 7, 7, 3, 3, 0, 0, 0, 0, 8129, 480, 7, 3, 1, 1, 1, 0, 0, 8065, 448, 1, 3, 1, 1, 0, 0, 3968, 3, 1, 1, 0, 0, 3840, 1, 1, 0, 0, 1536, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c110_k : List Nat := [
    0x27868ed8c1451880, 0x676b80a28a8c0, 0x3d5d80a68a840, 0x6974a0b4cb880, 0x51a4a0a69d4c8,
    0x2d46b0a65a8c0, 0x14e16b819451880, 0x18d0e38c1451880, 0x178d946ae14d1680, 0x583474a2cb500,
    0x655580b50b840, 0xaa6a0a659ae0, 0x517580a71c4c8, 0x6746b0a65a940, 0x4e1047414d4688,
    0x14e160b194d4280, 0x4d6942169a2c0, 0x5a3570a4d3840, 0x12981169c2c0, 0x1228c16894c0,
    0x2d755014cb840, 0x3d6560a313880, 0xaaa214cb840, 0xa28c14cb840, 0x695c741451880,
    0x595c18a4cc680, 0x123a19451a80, 0x11c8c1451680, 0x69745414cb880, 0x16ea214cb880,
    0x2eb014d3888, 0x58c6aa129acc0, 0x10454169c4c8, 0x160b1169c2c0, 0x3d46ae1453880,
    0xe0741513888, 0x16895151b840, 0x14e16b50328a840, 0x18d0e54c12a3500, 0x18d0e58c228b840,
    0x18d11c8d028a640, 0x4ced42129a2c0, 0x6ced80a45a8c0, 0x11d21189c2c0, 0x1238816894c0,
    0x4d2c4c12aa640, 0x5d6560a4e1680, 0x1258192aa640, 0x11c88168a640, 0x95e54189a8c8,
    0x10354189c4c8, 0x23d4189a8c8, 0x659db0145a8c0, 0x1a581145bb00, 0xd61a581129bb00,
    0x18d063b022998c0, 0x18d11c31029b440, 0x1784ced50145c4c0, 0x6a3384a72b880, 0x4b0694a65b280,
    0x80694a69bb08, 0x5945d0a69b300, 0x670c741452ac0, 0x5a16b0a69b300, 0xec61150b840,
    0x1698c1452700, 0x4ced42145a2c0, 0x5d6b10a68b500, 0x5d8115198c0, 0x1238c14522c0,
    0x5d6a6214cb500, 0x16a6214cb500, 0x16d4214cb500, 0x5b069594d2300, 0x168ae14d2300,
    0x168b194d2300, 0x4b068e94d2640, 0x18c1252832aa2c0, 0x18d11d30229c2c0, 0x18d1238d02894c0,
    0x178672ab0149b300, 0x51a680a65d2d0, 0xd1ea0a6e2b08, 0x594694a65a8c0, 0x10b1835414a1b18,
    0x47ad42145b280, 0x5d6b80a68a8c0, 0xe5819451880, 0x11c8c1453280, 0x5d6a7014cb880,
    0x144ac1513888, 0x16d4214cb880, 0x58c6aa1a994c0, 0x10550169c4c8, 0x5746761453880,
    0x168b19453880, 0x14e1607542ca640, 0x63440d42ca640, 0x18a12594328a640, 0x18d11c8d028a640,
    0x5240b9eb0149a8c8, 0x51a2a0a6e5708, 0x59ad80a6d3840, 0x149144ac14a2708, 0xb9eb0149a8c8,
    0x2bb0149a8c8, 0x519cd0149d4c8, 0x23b0149a8c8, 0x11d10149aac8, 0x4760d2949b440,
    0x16d10149b460, 0x18d1655032518c0, 0x63418133118c0, 0x10e114743251a80, 0x18d11c518251680,
    0x51a39414d5708, 0x1447414d5708, 0x1401614d5708, 0xb460e14eb850, 0x28c214eb850,
    0x14902baa029a8c8, 0x624474429aac8, 0x18910352829c4c8, 0x14902bd6029a8c8, 0x5728d6145b500,
    0x136b1945c540, 0x4c01cb5029b508, 0x1300a9829ab08, 0x4e1188a829c4c8, 0x14e16316229c2c0,
    0x14e1a31282d2708, 0x18d16c133312640, 0x53863458426518c0, 0x538634440b853280]
private def c111_f : List Nat := [508, 32743, 1020, 508, 508, 30, 14, 2, 7, 1, 3, 1, 1, 0, 0, 32582, 488, 488, 12, 2, 1, 1, 3, 1, 0, 0, 7936, 0, 1, 1, 0, 0, 96, 0, 0, 64, 0, 1, 0, 0]
private def c111_k : List Nat := [
    0x3785d6b5014ca840, 0x6b6340a70ba40, 0x3ce3a09512a40, 0x5b0b18a713280, 0x57a314a313280,
    0x5193a0c4e5508, 0xc3314a8d4a88, 0x14b1455014ca858, 0x18a1469414ca858, 0x27857aaa2145b500,
    0x6974a0b4ca840, 0x694ca0a69b840, 0x5d6910a69b300, 0x57b310a28d700, 0x51a3a0a6a5708,
    0x59ad80a69b840, 0x18d1658194528c0, 0x62c6b45d014d2858, 0x6a2c60a70ba50, 0x5dad80a65b880,
    0x5ba960c4d2300, 0xc3314a8cca50, 0x59ad80a65b880, 0xb4518a71b2a0, 0x18d1857014d2948,
    0x69635414ca840, 0x38ebc0aa54a80, 0x51a560a715688, 0x16d6214ca840, 0x2eb014ca858,
    0x68ec7414528c0, 0x6563a0a8ca840, 0x16ca19452700, 0x12ba1145cac0, 0x5d696214d2300,
    0x1696214d2300, 0x5d6a70168b840, 0xb3580a4d1b18, 0x144ac188b850, 0x16d42168b840,
    0x69547412d1880, 0x1658194528c0, 0x51a27414e5508, 0x1444c14e5508, 0x1400e94e6508,
    0x6b45d0169b850, 0x28a2169b850, 0x14a0280632a98d0, 0x628464429d2d0, 0x18a10332829c2d0,
    0xca02dae02898d0, 0x6303d1e741454a80, 0x652ca0a65a8c0, 0x3999a0a6a4a40, 0x6b2d80a69c2c0,
    0xd0614a69cac8, 0x18c115c19454740, 0x1786b2d8c14d1880, 0x68ee80a65a940, 0x6a93a0c4cca40,
    0x5d2d80a65a8c0, 0x6140b0a71aac8, 0x14b144b014d1898, 0x672c741453880, 0x15c611465700,
    0xeca19454a80, 0x29b35414cca40, 0xab4214cca40, 0x68ec741453880, 0x165819453880,
    0x6b2d88169c2c0, 0x144b0169c2d0, 0xd060e94d4a88, 0x200e94d4a88, 0x286214d4a88,
    0x18b15da8428b840, 0x528090328b850, 0x18d16588328b840, 0x14a14495828b850, 0x4ce294145ba80,
    0x6ae5b0149b300, 0x23b0149b948, 0x58f5b0149b840, 0x198b0149b948, 0x18d165503253880,
    0x18d162b032528c0, 0xd28c294e4458, 0x10a158b6029b310, 0x18a15d16029b850, 0x6345240520652748]
private def c112_f : List Nat := [262119, 4092, 24, 14, 6, 7, 3, 1, 1, 1, 0, 0, 4092, 14, 24, 6, 7, 1, 3, 1, 1, 0, 0, 2044, 30, 30, 0, 3, 3, 1, 1, 0, 0, 126, 3, 3, 0, 0, 0, 0, 126, 3, 3, 0, 0, 0, 0, 10, 0, 0, 15, 1, 1, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c112_k : List Nat := [
    0x696c6814cb840, 0x1445494db880, 0xa44c14cb840, 0x3ced701292840, 0x5d6b80a4cb880,
    0x16c819292640, 0xe38c1292840, 0x49616314d3280, 0x1457094d3880, 0x1242c14d3280,
    0x47ad42145b280, 0x5d6b80a68a8c0, 0xe5819451880, 0x11c8c1453280, 0x5d6a3014db880,
    0x1457014d3888, 0x1469414d3888, 0x58c68a929c4c0, 0x1609592928c0, 0x3b45ce1453880,
    0x168b19453880, 0x14e158aa328a840, 0x634409c28b440, 0x10e130b1328ba40, 0x18d11c8d028b440,
    0x695c741292840, 0x5946b0a4db280, 0x16b819292840, 0x11c8c1292640, 0x694a9414db840,
    0x1541494db880, 0xa23014db840, 0x45ad2214db280, 0x1a89494db880, 0x1147014c9680,
    0x46b394144c680, 0x58c694a6918c0, 0xa581944a8c0, 0x11a70144c680, 0xac61296928c8,
    0x281296928c8, 0x58a8d614db280, 0x186b014db888, 0x16d1014db508, 0x4d60d294db440,
    0x16d1014db460, 0x18d062b032918c0, 0x634561c292300, 0x14e10a94329c440, 0x18d119918292640,
    0x69468c94eb880, 0x5746b0a651880, 0x3b8510a714a88, 0x1687014cb850, 0x168b094db880,
    0x4328d294db280, 0x5546b0a64a8c0, 0x6426a0a722ac8, 0x1a0b014db350, 0x181b014db850,
    0x49ad3016922c0, 0x574676144b880, 0x594694a6918c0, 0x168b1944b880, 0x4760d2945b280,
    0x59ad80a68a8c0, 0x16d10145b2a0, 0x6b45d014db888, 0x145b014db888, 0x4d28d614db280,
    0x16d1014db888, 0x14e165118292708, 0x18d1856e0292948, 0x68ed8c1451880, 0x16b819451880,
    0xe38c1451880, 0x58469594d4c80, 0x1607414d3888, 0x160b194d4280, 0x16b50328a840,
    0x1588e92928c0, 0xe58c228b840, 0x11c8d028a640, 0x65647414cb440, 0x16e81944b880,
    0x1148c14ca640, 0x5d557014cb880, 0x83b014dab08, 0x2db014db888, 0x15d7012928c0,
    0x169903292640, 0x63b022998c0, 0x10b9182922c0, 0x1253432922c0, 0x11c8582922c0,
    0x59469594918c0, 0x2bb01491b18, 0x15875424a700, 0x40d42ca640, 0x125843292640,
    0x11c8d028a640, 0xb9eb0149a8c8, 0x144ac14a2708, 0x1655032518c0, 0x18133118c0,
    0x124742251ac0, 0x11c518251680, 0x280a32aa8c8, 0x468429d4c8, 0x10352829c4c8,
    0x2dae02928c8, 0x16212b2952c0, 0x408429d4c8, 0x1188a829c4c8, 0x16316229c2c0,
    0x165118292708, 0x12c163292640, 0x634430345c280, 0x6344823449680]
private def c113_f : List Nat := [261958, 4072, 24, 6, 1, 1, 3, 1, 0, 0, 2024, 28, 0, 3, 1, 1, 0, 0, 124, 3, 0, 0, 0, 0, 10, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c113_k : List Nat := [
    0x64cc9414dd440, 0xa4a094da8c0, 0x1119014d94c0, 0x652d8c14ca840, 0xa58094da8c0,
    0xd47014ca840, 0x5ced701293880, 0x15da21293880, 0x651db0145a8c0, 0xad81945ab00,
    0x54e8d614da840, 0xa0b014da8c8, 0x1551014da8c8, 0x18d06b903291a80, 0x634161c291880,
    0x14e14d703291880, 0x18d0cc718291880, 0x68cdb014dc440, 0x609ea0a722b08, 0x1658094da8c0,
    0x21b014d98d0, 0x68aab0168b840, 0x6774b0145b440, 0x6b2d80a68b880, 0x1ad81945a840,
    0x6b2d8c14ca8c0, 0x144b014da8c8, 0x58e8d614da840, 0x1651014da8c8, 0x4e0e5118294a88,
    0x14b144760291898, 0x6aad7014ca8c0, 0xad2214da8c0, 0x142b014da8c8, 0x15d701293880,
    0x15912a29b840, 0xe1b03291880, 0x119918291680, 0xa588328b840, 0x9c51828b840,
    0x5ced70148b880, 0xe0ac14a4a88, 0x114b03252640, 0x5813253840, 0xe4742253840,
    0x113918252640, 0x15da44293880, 0x903293888, 0x16594328b880, 0x144958293888,
    0x12d8c22d42c0, 0x23b18293888, 0x155163293840, 0x30c4293888, 0xed0e0293888,
    0x15d16229b840, 0x634288464a640, 0x634461c44a640]
private def c114_f : List Nat := [261636, 1984, 0, 1, 1, 0, 0, 10, 0, 0, 3, 0, 0, 7, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c114_k : List Nat := [
    0x4ce294129ba80, 0x696bb014d18c0, 0x23b014d3948, 0x58f5b014d3840, 0xe0b014d3948,
    0x18d0a0b1828a958, 0xcd022b1828a958, 0x11a94129ba80, 0x10a8e02994c0, 0x155943252700,
    0x153ac4252700, 0x12ab03299a80, 0x50329a948, 0x163b022998c0, 0x2276029a8c8,
    0x155a2029b460, 0x2b0329a948, 0x19c16029b548, 0xa076029a8c8, 0x6345303453840,
    0x63419034518c0]
private def c115_f : List Nat := [480, 1, 0, 1, 0, 1, 0, 0]
private def c115_k : List Nat := [
    0x257602998d0, 0x15d16029b850, 0x634575c44a700]
private def c116_f : List Nat := [448, 1, 0, 1, 0, 0]
private def c116_k : List Nat := [
    0x15cb0029b508, 0x1340718453948]
private def c117_f : List Nat := [384, 1, 0, 0]
private def c117_k : List Nat := [
    0x6345823052708]
private def c118_f : List Nat := [3, 0, 0]
private def c118_k : List Nat := []
private def c119_f : List Nat := [2, 0]
private def c119_k : List Nat := []
private def c120_f : List Nat := [0]
private def c120_k : List Nat := []
private def c121_f : List Nat := [0]
private def c121_k : List Nat := []
private def c122_f : List Nat := [16376, 24064, 1, 0, 1, 0, 0, 16258, 992, 7, 3, 0, 3, 0, 0, 0, 5504, 1, 1, 1, 0, 8065, 960, 3, 1, 1, 1, 0, 0, 3968, 1, 3, 1, 1, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 1, 0, 0, 0]
private def c122_k : List Nat := [
    0x16b2114e4ac0, 0x58338a96544c0, 0x38346a94cca80, 0x1457114e4a40, 0x18d12c4c129b880,
    0x18d0a468829b840, 0x3785d6b30149b880, 0x6963a0949b880, 0x51a2a0a6e58c8, 0xc1414a6e4ac8,
    0x18910570149ba88, 0x18914474149b888, 0x4d1c741489a80, 0x5d6b80a2d28c0, 0x16c81948b280,
    0xa38c14898c0, 0x5d6a70129b880, 0x10474149b888, 0x14474149b888, 0x59068e945bc80,
    0x574676148b880, 0x1058c149b888, 0x1858c149b888, 0x156118aa3252a40, 0x156128aa3252640,
    0x18d0e3898252840, 0x2b8814e4ac8, 0x5a3356145b500, 0x1458d151b300, 0x1561452e2299700,
    0x6300aca29bb00, 0x18d12445829b280, 0x1785d6b3014d28c0, 0xb34a0a65bb10, 0xc0454a71bb08,
    0x1891047414d28c8, 0x1491457014d28c8, 0x5d6b50129b880, 0x10454169b888, 0x14550169b888,
    0x5745ce1453500, 0x258c14d28c8, 0x2b46ae14ca8c0, 0x128b194d2840, 0x14e0f0762289700,
    0x634411a2898c0, 0x14e158aa3289880, 0x18d11c8d028b280, 0x519c54151d708, 0x14354151d708,
    0xc146294e4ac8, 0x1456814e4ac8, 0x6a94e4ac8, 0x1891044e829b888, 0x4240ac229bb08,
    0x1491454e029b888, 0x6244a8429ba88, 0x1891446a829b888, 0x594672949b840, 0x14e160b132544c0,
    0x156128b1a29b840, 0x116168aa328b880, 0x53863441132528c0, 0x5386341053852700]
private def c123_f : List Nat := [16376, 16258, 480, 7, 1, 1, 3, 1, 0, 0, 23040, 1, 1, 1, 0, 8064, 3, 1, 1, 1, 0, 0, 8065, 448, 3, 1, 1, 1, 0, 0, 1920, 1, 1, 1, 0, 1792, 1, 1, 0, 1536, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c123_k : List Nat := [
    0x178d8c6729499880, 0x656220b563840, 0x5174a0a6e44c8, 0x6946b0a6ca8c0, 0x4e16314149b888,
    0x2d6b30149b840, 0x583294a6d18c0, 0x12c21155b840, 0xa464149b840, 0x697294145b880,
    0x10694149b888, 0x598672929b880, 0x16314149b888, 0x574676148b880, 0x128b114eb840,
    0xe07414a3888, 0x10e0e8ad1313d00, 0x4285619312b00, 0x14e16a703252840, 0x18d11c898252640,
    0xaf6501ad28c8, 0x118a818d4ac8, 0x65a5b014ca700, 0x98b014e28c8, 0x15605415c299a80,
    0x634260c29c680, 0x18d10a91829b280, 0x5d6b42145b500, 0x1054c151ab08, 0x16a62145b500,
    0x57068a94e14c0, 0x168b114e42c0, 0x65a570129ba80, 0x858c16a3888, 0x1560a0a5c299a80,
    0x23450cc29c680, 0x8c13574129c680, 0x18d1148c829b280, 0x178d8c65294d18c0, 0x6b33a0a65ab00,
    0x40350ca70cad0, 0x4d0c68814d3948, 0x5d6b50145b880, 0x16c419463880, 0xc45414e3888,
    0x588672929b880, 0x868c169a948, 0x3b46aa14cb880, 0x128d114cb940, 0x1560d0ae12a3a80,
    0x23031592a4a80, 0x14e0a8a6328a8c0, 0x18d11a66028c680, 0x51a3d0149d708, 0x14470149d708,
    0x6b4578151b850, 0x128d0155b850, 0x189118b102d4ac8, 0x32441602d2ac8, 0xc90280a52d28c8,
    0x68e8d614ca8c0, 0xeca014cb950, 0x4d18691829ba88, 0x134260429a708, 0x4e11312829c688,
    0x18d0d0b182a3888, 0x63428032a3888, 0xce0aca1828a958, 0x5581343a13854440, 0x5614a0dca52300,
    0x53863414c3854440, 0x53863414c3851500]
private def c124_f : List Nat := [8184, 32710, 976, 504, 60, 1, 7, 7, 3, 1, 1, 0, 0, 32646, 976, 1008, 1, 7, 7, 3, 1, 1, 0, 0, 992, 3, 3, 1, 0, 0, 3969, 192, 3, 3, 0, 0, 0, 3841, 384, 1, 1, 1, 0, 1792, 0, 0, 0, 512, 0, 1, 0, 0, 0]
private def c124_k : List Nat := [
    0x558e946b114c98c0, 0x463174a312ac0, 0x3a32a0c4e4a88, 0x6946b0a2d28c0, 0x156128b114c98c0,
    0x14e16a1014c9898, 0x13867854214e4a88, 0x4346aca7294c0, 0x5a31aca31a700, 0x2a16b094e4ac0,
    0x574694a2e4440, 0x83314a72aac8, 0x4e0ec0814e4a88, 0x6346b114e18c0, 0x4433a0a72aac8,
    0x68b114e18c0, 0xec4094e4a80, 0x60b114e1ac0, 0x4d6b2817122c0, 0x142ae16544c0,
    0x3a31aa14cca80, 0x3a2e50a2e4a80, 0x82b094e4ac0, 0xc58514e4a40, 0x554676129b840,
    0x3a34a0a4e4a88, 0xc58c12a3850, 0x144ac168d310, 0x3a34a814e4a88, 0x82b014e4ac8,
    0x58114e4ac8, 0x6946b1929b880, 0x158b0129d710, 0x156128b1929b880, 0x43408c129bb10,
    0x14e16b06029b850, 0x116168ae129b880, 0x378d5463614ca8c0, 0x463274a311ac0, 0x6832a0a8d4ac8,
    0xc2d8094e4c98, 0x10d0853014cad18, 0xd50868414ca958, 0x624642eb014e28c8, 0x5bab40a31b300,
    0x6634a0a2e4a50, 0x6a14a094e5898, 0x401e14a729ad0, 0x189085b014e28c8, 0x189084b014e2ac8,
    0x49aca812d22c0, 0x160aa12d14c0, 0x2b45ce129b840, 0x574694a4e4280, 0xe8b096a3880,
    0x689592a3880, 0x3535b014c9500, 0x69aca0a2d28c0, 0x102b014c9898, 0xe58114c9b00,
    0x69acac129b880, 0x160ac129bb10, 0x14470129d710, 0x5750d294e4280, 0x14e1014e5898,
    0x18d14191829ba50, 0x6300ac829bb10, 0x11616d70129b880, 0x18d1418e029d650, 0x5a2e2e149b840,
    0x6832b0a6d1b00, 0x1858c949bb00, 0x5ac5ce14898c0, 0x83414a6d2b08, 0xe0b19489b00,
    0x5bab44151b500, 0x258c149bb08, 0x5b05d1949b300, 0x156158ad42544c0, 0x178d9465294d18c0,
    0x588674a709cc0, 0xa33a0a71ab08, 0x3b46aa14c9880, 0x4a33a0a712ac8, 0x128b114c98c0,
    0x3a32b014e4a88, 0xc55014e4a88, 0xc58814e4a88, 0x598695929c680, 0x156128b1929b880,
    0x116168a6328b880, 0x6246946b014d28c8, 0x503608a71d708, 0x189128b014d28c8, 0x6946b0169b888,
    0x128b0169b888, 0x5928d294d22c0, 0x12ea014d44c8, 0x18d103b182898d0, 0x5304a0328b310,
    0xcc12ea1828c298, 0x50341514e58c8, 0x189128b1829b888, 0x189145ae029b888, 0x4e12ba2029c688,
    0x5386344420653508]
private def c125_f : List Nat := [262086, 4048, 6, 1, 1, 3, 1, 0, 0, 2040, 28, 2, 0, 3, 1, 1, 0, 0, 252, 7, 3, 0, 0, 0, 0, 14, 1, 0, 0, 15, 0, 0, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c125_k : List Nat := [
    0x67697014528c0, 0x141b19453500, 0x9c2c14628c0, 0x697294129b880, 0x10694169b888,
    0x58c68e94544c0, 0x144ac1455518, 0x2946b194ea840, 0x128b194d2840, 0x16b1014d28c8,
    0x18d11d8c22898c0, 0x434381a289b00, 0x14e16a703289880, 0x18d0e3898289880, 0x66467614e2a40,
    0x68a1a0a72ba80, 0x16c6094e44c0, 0x148ae14e14c0, 0x5a31ae145b500, 0x14585951a300,
    0x656a3016a3840, 0x58c672945a840, 0x5174a0a6a4688, 0x1288c145ca50, 0x5174ac14e44c8,
    0x1407614e54c8, 0x6946b194ca8c0, 0x1288c14ccad0, 0x4e1630a829b888, 0x14e160aa329c280,
    0x65617414e28c0, 0x1552194e4a80, 0x1542194e5880, 0xad2214e2ac0, 0x108ae229ba40,
    0x560a29bb00, 0x111a299940, 0x16b50129b880, 0x10d74229c640, 0x148aa3299880,
    0x10c898299680, 0x1452d42d42c0, 0xa542d42c0, 0x1297022d42c0, 0x1246502d22c0,
    0x3d654c1463880, 0x12c2c229b840, 0xaa64429b840, 0xa465029b840, 0x697194149b880,
    0x1058c149ca88, 0xe8762289700, 0x541330b300, 0x16b50225b840, 0x15a898253840,
    0x1068a829b888, 0x494229b948, 0x16d44429b880, 0x2e56029b888, 0x1131282d44c8,
    0x160ae22d42c0, 0x128b1a29b840, 0x40832a3888, 0xe20e82a3888, 0x168ae229b840,
    0x4343883252b00, 0x634311a253940]
private def c126_f : List Nat := [262022, 4032, 3, 0, 3, 0, 0, 0, 4080, 6, 7, 1, 1, 3, 1, 0, 0, 14, 1, 0, 0, 15, 0, 0, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c126_k : List Nat := [
    0x5d6a70145b880, 0x16d819463880, 0x16d42145b880, 0x59068e929bc80, 0x3b46b114e3840,
    0xe89514cb940, 0xc68814d3948, 0x8d1358c129b880, 0x8c12ea4328c680, 0x18d15385828a8c0,
    0x5d6b42145b300, 0x143b01459710, 0x16d42145b300, 0x5d6b50145b840, 0x51a3a0a6a5888,
    0x16c419463840, 0x16d42145b840, 0x695474129b880, 0x16a8192a3880, 0x519c5414e58c8,
    0x1404294e68c8, 0x39aca814cb940, 0xe0b014cbb10, 0xc4b014cbb10, 0x189102ae029ba88,
    0x524211829a948, 0x18910276029d688, 0x8902dae029b888, 0x15055c2542c0, 0x31542542c0,
    0x1258832522c0, 0x1238d02522c0, 0x59068e9499680, 0x1258c225a640, 0x125883252640,
    0x11c6a0252640, 0x599e6294544c0, 0x1288c1452958, 0x16a90328b280, 0x18132a3840,
    0x10c74229ba40, 0x11c51828b280, 0x103aa02d2ac8, 0x41502d4ac8, 0x1055583144c8,
    0x2daa02d28c8, 0x13312829c688, 0x16516329c280, 0x102b1829b888, 0x8d029b948,
    0xe58c228bb00, 0x182b1829b888, 0x6344501653500, 0x1344a22653840]
private def c127_f : List Nat := [24320, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]
private def c127_k : List Nat := [
    0x1454e029a708, 0xad029bb08, 0x16a64429b500, 0x160b1a29b300, 0x1608ea2e2640,
    0x52c31518544c0]
private def c128_f : List Nat := [32641, 960, 3, 1, 0, 0, 15, 3, 1, 0, 0, 7, 1, 1, 0, 1, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0]
private def c128_k : List Nat := [
    0x6b0e7414dab00, 0x617580a713508, 0x258c14c98d0, 0xb33b014dab08, 0x2d7014dab08,
    0x6b46ae14ca8c0, 0x10b02baa0291b18, 0x5d6b3014d28c0, 0x1047414d28c8, 0x1457014d28c8,
    0xf0762289700, 0x411a2898c0, 0x158aa3289880, 0x11c8d028b280, 0x16c4432a3880,
    0xb032a3888, 0x1445582a3888, 0x8982a3888, 0x16d44429b880, 0x160b132544c0,
    0x128b1a29b840, 0xa895328b940, 0x63430d4252700, 0x63440ca85a640]
private def c129_f : List Nat := [32513, 1920, 1, 1, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c129_k : List Nat := [
    0x51a2d014dd708, 0x1445014dd708, 0x6946b014db850, 0x128b014db850, 0x189128b182928c8,
    0x2240b032a3888, 0x149144b18292708, 0x1059582928c8, 0x41182928c8, 0x281632928c8,
    0x23b182928c8, 0x58032928c8, 0xa58182aaac8, 0x103b182928c8, 0x4a03293508,
    0x1558182a4688, 0x6344622649880, 0x18d09384c2c0, 0x5304a8264b300, 0x63458826498c0]
private def c130_f : List Nat := [16128, 3, 0, 0, 3, 0, 0, 3, 0, 0, 1, 0, 0, 0]
private def c130_k : List Nat := [
    0x1446a829d708, 0x14061429d708, 0x128b1829b850, 0x28ac429b850, 0x52441130528c8,
    0x324415a054ac8, 0x6244aa86544c8]
private def c131_f : List Nat := [7680, 1, 0, 1, 0, 0, 0]
private def c131_k : List Nat := [
    0x15d8182a44c8, 0x13444206544c8]
private def c132_f : List Nat := [7168, 1, 0, 0, 0]
private def c132_k : List Nat := [
    0x634462045a708]
private def c133_f : List Nat := [7, 1, 0, 0, 0]
private def c133_k : List Nat := [
    0x14e18d0cb50c280]
private def c134_f : List Nat := [3, 0, 0]
private def c134_k : List Nat := []
private def c135_f : List Nat := [0]
private def c135_k : List Nat := []
private def c136_f : List Nat := [0]
private def c136_k : List Nat := []
private def c137_f : List Nat := [0]
private def c137_k : List Nat := []
private def c138_f : List Nat := [0]
private def c138_k : List Nat := []
private def c139_f : List Nat := [16320, 5504, 3, 0, 0, 0, 1920, 0, 3, 0, 0, 768, 1, 0, 3584, 1, 1, 0, 1, 0, 1, 0, 0, 0]
private def c139_k : List Nat := [
    0x399c54145ca80, 0x16541945ca80, 0xeb42145ca80, 0x656570129aac0, 0x18b0a5b0129a8c0,
    0x18d0a38c829a840, 0x6b2d7014998c0, 0xd0662949cac8, 0x160b0149cac8, 0x200e949cac8,
    0x18a165b03253880, 0x18b15da84253880, 0x3b28d614d3840, 0xe4a014d3948, 0x14e0a4a1828a958,
    0x1560a516329a840, 0x634210329a948, 0x18d0a0b1829a8c8, 0x63420c429a8c8, 0x14e15562029a8c8,
    0x5386341703451940, 0x5386341683851880]
private def c140_f : List Nat := [4048, 16132, 480, 0, 3, 1, 1, 0, 0, 448, 1, 0, 0, 1793, 128, 0, 1, 0, 768, 0, 0, 512, 0, 0, 0]
private def c140_k : List Nat := [
    0x62460aeb014e2708, 0x6adaa0a31ca40, 0x60b58094e2b18, 0x60c608a72b948, 0x149142b014e2708,
    0x68ad5012d3840, 0x6972b014cc640, 0x6b2ca0a2d3880, 0x1658114cc640, 0x6b2cac129a8c0,
    0x2cac129cad0, 0x4aa8d614e2640, 0x8d1014e2b18, 0x14e16570129a8c0, 0x8d021b182998d0,
    0x58c68e948c640, 0x4d6980a6d4a80, 0x6aeb44151ca80, 0x4ac672949ca40, 0x1786b2d3014d3880,
    0x614508a71cac8, 0x6b2d70129a8c0, 0x2b28d614d3840, 0x1641414d3888, 0x14e16415828a858,
    0x61461514e3b08, 0x149144ae029a8c8, 0x14e16562029a8c8]
private def c141_f : List Nat := [261892, 4064, 6, 1, 1, 3, 1, 0, 0, 14, 0, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c141_k : List Nat := [
    0x399c54145ca40, 0x16541945ca40, 0xe342945ca40, 0x4cd47412a3a80, 0x1628192a3a80,
    0x68ee5014cb940, 0x2bb014cbb10, 0x6ac55014e3b08, 0x1585014e3b08, 0xc00a94e3b08,
    0x1891108e829a8c8, 0x524050329a948, 0x18d0ad2c429a8c0, 0x149142ae029a8c8, 0x11db02253840,
    0x9d4c4253840, 0x9c8d0253840, 0x3d1b941454a80, 0xa08c146a958, 0x12c50328ba40,
    0x481328b840, 0x11c74228ba40, 0x9c71828a840, 0x165883253880, 0x943313888,
    0x165883253880, 0x238a82d3888, 0xed8c228bb00, 0x22b1829a8c8, 0x11516329a840,
    0x410329a948, 0xad0e029a8c8, 0xa512b29a840, 0x6303ac1453b00, 0x63442234518c0]
private def c142_f : List Nat := [24320, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0]
private def c142_k : List Nat := [
    0x16544329ca80, 0xeb44429ca80, 0x160b1a29ca40, 0x118ae229ca40]
private def c143_f : List Nat := [32513, 1920, 0, 3, 0, 0, 3, 0, 0, 1, 0, 7, 1, 1, 0, 1, 0, 1, 0, 0, 0]
private def c143_k : List Nat := [
    0x6b2d5014d98c0, 0xd028294dcac8, 0x160a814dcac8, 0x128a814dcac8, 0x1890e0b18294a88,
    0x1890e0b18294a88, 0x165b03253880, 0x15da84253880, 0xad8182a2ac8, 0x118b18293888,
    0x2a032a3508, 0xa0b1829a8c8, 0x5803293888, 0x165818294688, 0x5301a82663300,
    0x634588264b840]
private def c144_f : List Nat := [16128, 1, 0, 7, 0, 0, 0, 1, 0, 1, 0, 0, 0]
private def c144_k : List Nat := [
    0x144ae02998d0, 0x160a9829cac8, 0x200d529cac8, 0x28a8429cac8, 0x5240960653888,
    0x5240910653888]
private def c145_f : List Nat := [3584, 1, 0, 0, 0]
private def c145_k : List Nat := [
    0x16581829c4c8]
private def c146_f : List Nat := [15360, 1, 0, 1, 0, 0, 0]
private def c146_k : List Nat := [
    0x6344810653888, 0x6343098853888]
private def c147_f : List Nat := [3, 0, 0]
private def c147_k : List Nat := []
private def c148_f : List Nat := [3, 0, 0]
private def c148_k : List Nat := []
private def c149_f : List Nat := [0]
private def c149_k : List Nat := []
private def c150_f : List Nat := [0]
private def c150_k : List Nat := []
private def c151_f : List Nat := [0]
private def c151_k : List Nat := []
private def c152_f : List Nat := [0]
private def c152_k : List Nat := []
private def c153_f : List Nat := [8064, 896, 0, 1, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 0, 0]
private def c153_k : List Nat := [
    0x696b9414998c0, 0x68f594149b840, 0x11d10149b948, 0x18d12d503253880, 0x5128c294e2858,
    0x4d144d1029d8c8, 0x18a11d16029b850, 0x18d0e0b1029b948, 0x6342240960653888]
private def c154_f : List Nat := [24320, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c154_k : List Nat := [
    0xed8c2262700, 0x163b0229c2c0, 0xa076029a8c8, 0x311029b948, 0xecb0229ba40,
    0x6344501653880]
private def c155_f : List Nat := [7936, 1, 0, 3, 0, 0, 1, 0, 0, 0]
private def c155_k : List Nat := [
    0x2c0352998d0, 0x11d16029b850, 0xc514429b850, 0x6343b5c44a700]
private def c156_f : List Nat := [7680, 3, 0, 0, 1, 0, 0, 0]
private def c156_k : List Nat := [
    0x163b0029c4c8, 0x28b0429aac8, 0x1340518652948]
private def c157_f : List Nat := [15360, 3, 0, 0, 1, 0, 0, 0]
private def c157_k : List Nat := [
    0x5302940653508, 0x634311a053948, 0x6342b18652948]
private def c158_f : List Nat := [7, 1, 0, 0, 0]
private def c158_k : List Nat := [
    0x14e18d05a70c280]
private def c159_f : List Nat := [3, 0, 0]
private def c159_k : List Nat := []
private def c160_f : List Nat := [0]
private def c160_k : List Nat := []
private def c161_f : List Nat := [0]
private def c161_k : List Nat := []
private def c162_f : List Nat := [0]
private def c162_k : List Nat := []
private def c163_f : List Nat := [0]
private def c163_k : List Nat := []
private def c164_f : List Nat := [192, 0, 0]
private def c164_k : List Nat := []
private def c165_f : List Nat := [384, 0, 0]
private def c165_k : List Nat := []
private def c166_f : List Nat := [1, 0]
private def c166_k : List Nat := []
private def c167_f : List Nat := [1, 0]
private def c167_k : List Nat := []
private def c168_f : List Nat := [0]
private def c168_k : List Nat := []
private def c169_f : List Nat := [128, 0]
private def c169_k : List Nat := []
private def c170_f : List Nat := [1, 0]
private def c170_k : List Nat := []
private def c171_f : List Nat := [0]
private def c171_k : List Nat := []
private def c172_f : List Nat := [1, 0]
private def c172_k : List Nat := []
private def c173_f : List Nat := [1, 0]
private def c173_k : List Nat := []
private def c174_f : List Nat := [0]
private def c174_k : List Nat := []
private def c175_f : List Nat := [1, 0]
private def c175_k : List Nat := []
private def c176_f : List Nat := [0]
private def c176_k : List Nat := []
private def c177_f : List Nat := [0]
private def c177_k : List Nat := []
private def c178_f : List Nat := [0]
private def c178_k : List Nat := []
private def c179_f : List Nat := [0]
private def c179_k : List Nat := []
private def c180_f : List Nat := [524107, 9360, 1873, 320, 0, 0, 2756, 8004, 320, 384, 1, 0, 4084, 8132, 2017, 1985, 448, 384, 768, 1, 0, 0, 46784, 7, 7, 3, 1, 0, 0, 0, 8161, 496, 7, 7, 3, 1, 1, 1, 0, 0, 8129, 224, 7, 3, 0, 3, 0, 0, 0, 8065, 448, 1, 1, 3, 1, 0, 0, 3968, 1, 3, 1, 0, 0, 1792, 1, 0, 0, 3584, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c180_k : List Nat := [
    0x2784d2ca114d92c0, 0x17849ad80a2da4c0, 0x6523a0a299ac0, 0x5d6c0ca662500, 0x5d6580b293680,
    0x18d1258114d92c0, 0x18d10c8c145a4c0, 0x1786b6570145a4c0, 0x51ad80a6a3708, 0x189105b014da4c8,
    0x5e35612ba23291280, 0x14e18d11c2e0291680, 0x17849ad8114d92c0, 0x2785d6580a2da4c0, 0x6b23a0945a4c0,
    0x5d2614a65a500, 0x5c8694a6a3300, 0x5d65809693680, 0x18a1258195512c0, 0x18d1218c145a4c0,
    0x6346b6670145a4c0, 0x51ad80a6a3708, 0x189128b014da4c8, 0x13851acb014da4c8, 0x601da0a8d48c8,
    0x4d1459014da4c8, 0x9e18d123b03291280, 0x538634381c291280, 0x14e18d11b918291280, 0x1786b655014d92c0,
    0x1586b4560a722508, 0x5c9c14a6a1300, 0x6b6c60c45a840, 0x4d64a09693280, 0x51ad60a722508,
    0x6b4580c4da8c8, 0x18a105b014d92d0, 0x14a02cb014d92d0, 0x43851ad5014d92e0, 0x62c5946a0a694858,
    0x5d4d80a693840, 0x695ba0a2948c0, 0x51ad60a722508, 0x6b44a0c4da8c8, 0x18a128b014d92d0,
    0x14a144b014d92d0, 0x278696d8c145a840, 0x1785d2ca0a68b880, 0x68eea0a29c880, 0x676d80b4e2300,
    0x6a00b0a6a3a88, 0x18d0ed62145a840, 0x18c165a1945a840, 0x27847ac941293680, 0x5d2ba0a4cc8c0,
    0x2773a0a8d4a40, 0x18d15d821293680, 0x17868e5b014da340, 0x6105a0a723548, 0x4d144b014da8c8,
    0x1586968b014da8c8, 0x18d1ad1014da8c8, 0x18d02d0214da8c8, 0x5e18b15d944291680, 0x6344240943294688,
    0x5e18d12d903291680, 0x9e149143960293688, 0x4d2ca114d92c0, 0x49ad80a2da4c0, 0x1258114d92c0,
    0x1228c14992c0, 0x692ca81653640, 0x6b6580a4da2c0, 0x125811653640, 0x648c1691680,
    0x6b6570145a4c0, 0x105b014da4c8, 0x2cb014da4c8, 0x6b5cb014ca4c0, 0x128b014da4c8,
    0x14e165303293280, 0x11614b0ea2548c0, 0x18d11c2e0291680, 0x17857acb01493640, 0x5346b0a6d9880,
    0x28f5a0a6cc840, 0x5946a0a6dc888, 0x59a8a0a6dc888, 0x18b168741494858, 0x636474145a4c0,
    0x692d80a68b680, 0x15074949c8c0, 0x10c8c145a4c0, 0x669c94148ba40, 0x5d6580a653680,
    0x15581948c640, 0x15a70148b840, 0x6b6670145a4c0, 0x128b014da4c8, 0x144b014da4c8,
    0x51acb014da4c8, 0x1459014da4c8, 0x57acb01493640, 0x190b014a3708, 0x15612c15324c680,
    0x4344a1324c680, 0x18d11cb03291280, 0x18d11b918291280, 0x53864f4b0148b740, 0x676ca0a6cc440,
    0x5d2ba0a6548c0, 0x5728d4a6d4840, 0x64ec94148b640, 0x6b2e60a654880, 0x15b1514cc840,
    0x11390148b640, 0x696d8c1499880, 0xed621499880, 0x165a19499880, 0x68e5b01293680,
    0x54e8d614da840, 0x9d1614da840, 0x1551614da840, 0x18c0a4a83255640, 0x18d11cb02253640,
    0x18d05c918291680, 0x1786725941453680, 0x696ea0a68c8c0, 0x3d35a0a69c840, 0x18d1650c1454898,
    0x6aecd01453680, 0x15d821453680, 0x656b9414cc4c0, 0x165a194cc880, 0x2d357414d4840,
    0x1650c14d4888, 0xa5a194d4840, 0x18d15d88428b640, 0x3343a1428b840, 0x14e11c94228b640,
    0x18d1138a028b640, 0x4d6bb014e22c0, 0x144b014da8c8, 0x6968b014da8c8, 0x1ad1014da8c8,
    0x2d0214da8c8, 0x18d15d884253680, 0x5240704293688, 0x18d12d903291680, 0x149143960293688,
    0x696b1414d48c8, 0x20a194d4948, 0x8e165b0328b880, 0x4d103960293688, 0x18d15d120293688,
    0x63451102a3708, 0x14e15c160293688, 0x18d158b20293688, 0x5582342b01662700, 0x538634350384a440]
private def c181_f : List Nat := [32705, 2016, 1985, 1921, 896, 0, 0, 0, 8129, 224, 10, 3, 0, 3, 0, 0, 0, 5504, 3, 0, 0, 0, 3968, 1, 3, 1, 1, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 1, 0, 0, 0]
private def c181_k : List Nat := [
    0x278d343d614d9880, 0x1386584a0a722ac8, 0x274694a70a840, 0x6426a0a722ac8, 0x5943d494dc880,
    0x18b128d494dc880, 0x1560687614d9880, 0x2586b44b014cb650, 0x5242786a0a714948, 0x59aba094dc880,
    0x3ba8a0a714888, 0x18d1689014cb650, 0x18d044b014cb710, 0x6245943d414dc888, 0x518094a72a8c8,
    0x189128d414dc888, 0x1891687414dc888, 0x178d928d614cb680, 0x15318a1287a8294858, 0x11618b1686a8294858,
    0x1786b655014cb680, 0x5746b0a70b440, 0x5173a0a7148c8, 0x594674a6548c0, 0x692ca814cb640,
    0x16c8114cb640, 0xa48c14ca640, 0x5d5ab014d9880, 0x102d414dc888, 0x16aa214d9880,
    0x59047a968a4c0, 0x2b4695951a840, 0xa895951a840, 0xa87614da840, 0x18d16c8c129a4c0,
    0x18d0dd8c12a2500, 0x10d05d518291700, 0x6b63501a994c0, 0x10454169c4c8, 0x12074189a4c8,
    0x6b4cb014d3680, 0x18d04cb0329a500, 0x18d0e471828a440, 0x51ae7014e2708, 0x1458c14e2708,
    0x6b4394151a8c8, 0x1688c151a8c8, 0x16874151a8c8, 0x189128d582948c8, 0x52441582948c8,
    0x18912876029a4c8, 0x52440e029a4c8, 0x14914476029a4c8, 0x5928d614d3640, 0xce16411d28a4c0,
    0x960ec154353640, 0x18d1688a02d3688, 0x538634420a65c880, 0x5584344a0a64c680]
private def c182_f : List Nat := [27393, 128, 128, 3968, 0, 5, 0, 0, 0, 0, 0, 0, 0]
private def c182_k : List Nat := [
    0x6305d2e7414d18c0, 0xd4680a71ab08, 0x6b2c7414e22c0, 0x41866294e2ac8, 0x1607414e2ac8,
    0x1000e94e2ac8, 0x18d12d503299880, 0x18d0ed4c4299880, 0x18c165543299880]
private def c183_f : List Nat := [16128, 768, 0, 0, 2560, 0, 0, 1, 0, 1, 0, 0, 0]
private def c183_k : List Nat := [
    0xb28c294d4858, 0x18d1acb332a22c0, 0x18d16511829a8c8, 0x18d02d0c429a8c8, 0x6285240728853688,
    0x6345240710853688]
private def c184_f : List Nat := [1024, 0]
private def c184_k : List Nat := []
private def c185_f : List Nat := [3, 0, 0]
private def c185_k : List Nat := []
private def c186_f : List Nat := [0]
private def c186_k : List Nat := []
private def c187_f : List Nat := [0]
private def c187_k : List Nat := []
private def c188_f : List Nat := [0]
private def c188_k : List Nat := []
private def c189_f : List Nat := [2032, 32743, 1000, 484, 508, 30, 14, 2, 7, 1, 3, 1, 1, 0, 0, 32582, 448, 488, 12, 2, 1, 1, 3, 1, 0, 0, 7936, 0, 1, 1, 0, 0, 96, 0, 0, 64, 0, 1, 0, 0]
private def c189_k : List Nat := [
    0x2786b6570145a440, 0x6b5e609522440, 0x579c14a2a3280, 0x51aca0c4da508, 0x6b4560a89c888,
    0x14b144b0145a458, 0x18b128b0145a458, 0x278579da214ca500, 0x6b658094da440, 0x577510a253700,
    0x68e5a0a6d4340, 0x599da0a2d48c0, 0x18d16541948c8c0, 0x5584da5b014da440, 0x6b4580a663650,
    0x59aba0a6cc880, 0x5d53a0c499300, 0x6b4560a85c850, 0x59a5a0a2dc280, 0xb83a0a723a88,
    0x18d1689014da508, 0x6b6570145a440, 0x6b5d80a68b880, 0x51ad80a6a3688, 0x105b0145a458,
    0x2cb0145a458, 0x6b5cd014ca4c0, 0x38eba0a254980, 0x11581948c740, 0x1656114cc8c0,
    0x5d2d8114d9300, 0x16a621499300, 0x6b65501653640, 0x5166a0a51a318, 0x144b01653650,
    0x128b01653650, 0x675c941293300, 0x16542168b680, 0x51a5b014da508, 0x146b014da508,
    0x140a214da508, 0x5735b01893640, 0x1855014a3748, 0x18b1657442912c0, 0x52840c42d12d0,
    0x18a1287602d12d0, 0x18d164b032912c0, 0x278676bb0148b880, 0x5d2ba0a2d48c0, 0x58f5a0a6d4840,
    0x10d166a1948c680, 0x62c50acb8151a318, 0x6b2aa0a6cc8c0, 0x6aaba0c45a840, 0x696ca0a2dc440,
    0x6aeed4a723440, 0x10b142b4151a318, 0x676cd0148b680, 0x19ba114cc940, 0x15ca1948c880,
    0x6aabb0145a840, 0x15562145a840, 0x672594148b680, 0x15d82148b680, 0x676eb01293700,
    0x143b014a3688, 0x5d2874149c888, 0x1650c149c888, 0x2502949c888, 0x18a11d160253650,
    0x5280704253650, 0x18a118b60253650, 0x14a143960253650, 0x4cf35414cca80, 0x6b2c7414d42c0,
    0x144ac14d48c8, 0x57357414d4840, 0x1650c14d48c8, 0x18d15d88428b680, 0x18d163a8428b680,
    0xd30b414dc850, 0x4d158ba0293708, 0x18d15d820293708, 0x178634552b84a4c0]
private def c190_f : List Nat := [131015, 4048, 1984, 960, 384, 768, 1, 1, 0, 1992, 1922, 1921, 384, 256, 1, 0, 2040, 8132, 4034, 480, 1921, 384, 0, 0, 0, 32710, 464, 504, 28, 6, 7, 1, 1, 3, 1, 0, 0, 16322, 960, 6, 7, 1, 1, 3, 1, 0, 0, 3840, 1, 1, 1, 0, 8065, 448, 3, 1, 3, 1, 1, 0, 1920, 1, 1, 1, 0, 1792, 0, 0, 0, 1536, 0, 0, 3, 0, 0, 1, 0, 0, 0]
private def c190_k : List Nat := [
    0x2786b5d8c12a2440, 0x675ca0a853300, 0x51aca0a8d3708, 0x3bad80a713840, 0x18d16c81968a500,
    0x18d16b8192a2440, 0x478579c429463280, 0x51ae80a8d3708, 0x6b43a0a7148c8, 0x18d0cd811463740,
    0x18d0ad8194622c0, 0x13451ae8c189a508, 0x502e14a51c858, 0x4d1458c189a508, 0x1586b42ac151c888,
    0x18d1684c151c888, 0x18d1684c151c888, 0x11618d1682e029a460, 0x63442c0b0129a518, 0x9e14b14436029a458,
    0x63452c404429a458, 0x15618b128a6029a458, 0x2786b63b0129a440, 0x13851aca0a4e3688, 0x654ea0a71a840,
    0x51aca0c4d3708, 0x6b43a0a51c888, 0x18b128b0129a458, 0x6545776621451700, 0x1786b64a0a69a300,
    0x51ae80c4d3708, 0x6b42a0a71c888, 0x14c0f3a09513940, 0x18d1652194548c0, 0x13451acd014d3708,
    0x518514a71c850, 0x4d1459014d3708, 0x1784bacb014d3640, 0x18d1251014d3748, 0x9e18d12570328a540,
    0x2786345b1c28a4c0, 0x11618d1ad90328a4c0, 0x2586b44a414e3650, 0x385e5a4d4a72a2c0, 0x6b4540a70c898,
    0x5c9380ca99300, 0xc1414a661a98, 0x57aea0b50b880, 0xb451894e36a0, 0x18d1688414e3650,
    0x18c0282294e3650, 0x5584da5b014cb680, 0x65059aea0a6518c0, 0x5d53a0989a300, 0x6b4160d51c850,
    0x4b74a0a6542c0, 0xb84c0a714ac8, 0x18d16c1014cb710, 0x18d1689014cb710, 0x3785d52741899300,
    0x5d7160a51c840, 0x6d5d60a50c8c0, 0x1ad80a4e3748, 0x18b160b0129a518, 0x2586b41ac151c850,
    0x630502e14a6a22e0, 0x6b42a0a70c898, 0x5180b0d4e3688, 0x18d1682c151c850, 0x18d1682c151c850,
    0x2784bacb014cb680, 0x518514a7148c8, 0x18d0c3b01463350, 0x13851851614e3688, 0x15618b12512829a458,
    0x5618d1688e029a508, 0x2786b5ab014cb880, 0x5addc0a3118c0, 0x51aca0a8d3708, 0x6b43a0a7148c8,
    0x18a16ba1950c880, 0x13851aca814e3688, 0xdad60a70c8d0, 0x1a614a2e1750, 0x656960c55a840,
    0x6b5ca0a8cb500, 0x62ea0a663560, 0x4d02d5014e3688, 0x6b655014cb680, 0x1738114cbb00,
    0x16c8114cb700, 0x1654194cc880, 0x5d65611899300, 0x145501299518, 0x16c611899300,
    0x654b94151a840, 0x6b5560a31c880, 0x16961151c840, 0x16961151c840, 0x656474145a300,
    0x9d819462340, 0x51acac189a508, 0x140621a9a508, 0x6b43a8151c888, 0x16868151c888,
    0x2842951c888, 0x18b128a6029a458, 0x524594429a458, 0x18b10536029a458, 0x14b02c36029a458,
    0x4786564741459500, 0x51aca0c4d3708, 0x5d42a0a71c888, 0x18d11d6094d4940, 0x18d16c819451700,
    0x5d2e811699300, 0x68b0129a518, 0x16c811699300, 0xbad5012d3660, 0x51aea0a89a318,
    0x1685012d3660, 0x128b012d3650, 0x675c941453300, 0xe3a21453340, 0x51a5d014d3708,
    0x1450214d3708, 0x47a5b01553640, 0x857014e3548, 0x855014e3748, 0x18d16c70328a500,
    0x634475328c940, 0x18d16b90328a500, 0x18d1656c228c8c0, 0x6338294e2548, 0x1d8c14e2548,
    0x5d64541713640, 0x105b01713650, 0x10b1a8950299318, 0x42c510829a518, 0x18d16a4c4299300,
    0x42c5180d2949a318, 0x6b64a0a6cb500, 0x502e14a6e3460, 0x10b02db0149a318, 0x577662148a700,
    0xcd811463740, 0xada1950a8c0, 0x51ae8c189a508, 0x1458c189a508, 0x6b42ac151c888,
    0x1684c151c888, 0x1684c151c888, 0x18d1682a02d3660, 0x52409442d3650, 0x14a1443602d3650,
    0x52808602d3650, 0x18a128a602d3650, 0x51acd014d3708, 0x1459014d3708, 0x4bacb014d3640,
    0xc3b014a3548, 0x18d09ab03262340, 0x6345b1c28a4c0, 0x18d15590330a4c0, 0x518515951c850,
    0x4d14591829a508, 0x4d14501c29a508, 0x18a16c1602d3650, 0x18d1688a02d3708, 0x634528420b0548d0,
    0x6343284a190548d0, 0x63452840d88512d0]
private def c191_f : List Nat := [130694, 1920, 128, 768, 0, 0, 976, 1920, 192, 128, 0, 0, 16256, 6, 1, 1, 3, 1, 0, 0, 3840, 0, 3, 0, 0, 1920, 0, 3, 0, 0, 768, 0, 0, 3584, 0, 0, 0, 1, 0, 1, 0, 0, 0]
private def c191_k : List Nat := [
    0x1786aecb014d3300, 0x970a0a75c850, 0x15869687414d48c8, 0x18b12d1414d48c8, 0x18d1650c14d48c8,
    0x9e18a12d74328c880, 0xde18d15590328a700, 0x1786aec9414cb500, 0x6aaba0989a840, 0x696ca0a654640,
    0x5d2ed4a714640, 0x8d144ac14cc8d0, 0x4786aad2c189a840, 0x6af460a50d700, 0xd440ca4e5ac8,
    0x2786aecb014cb500, 0x5d35d4a714640, 0x6300ae8c294e3460, 0x5e10b02ab6029a318, 0x6aabb0129a840,
    0x16561129c840, 0xad62129a840, 0x3d229414cba80, 0x15d42150b680, 0x3d6bb01513300,
    0xc2d014e3548, 0x5d287414d48c8, 0x1650c14d48c8, 0x250e94d48c8, 0x10d0ee70228bb00,
    0x634595a28c8c0, 0x18d15d90228b700, 0x18c0acb4328a8c0, 0x5606161753310, 0x6ac29414e3a88,
    0x1585014e3a88, 0xe85014e3a88, 0x18d1652c229c840, 0x18d1552c429a840, 0x6aecb014d3300,
    0x3b35b014d3840, 0x15d1014a3688, 0x15d101513708, 0x18d1559032ca500, 0x18d15570330a500,
    0xb28c2949c858, 0x4d143b10313708, 0x18d1650d029c888, 0x18d16509829c888, 0x18b02508529c888,
    0x6285240728853650, 0x6345280708853650]
private def c192_f : List Nat := [32256, 896, 0, 1, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 0, 0]
private def c192_k : List Nat := [
    0x4d6c7414d42c0, 0x68ee9414d4640, 0x1650c14d48c8, 0x18d15d88428b680, 0xb30b414dc850,
    0x4d143b20293708, 0x18d15d820293708, 0x18d15d120293708, 0x178634556384a4c0]
private def c193_f : List Nat := [192, 0, 0]
private def c193_k : List Nat := []
private def c194_f : List Nat := [384, 0, 0]
private def c194_k : List Nat := []
private def c195_f : List Nat := [1, 0]
private def c195_k : List Nat := []
private def c196_f : List Nat := [1, 0]
private def c196_k : List Nat := []
private def c197_f : List Nat := [0]
private def c197_k : List Nat := []
private def c198_f : List Nat := [262119, 2760, 12, 1, 1, 1, 0, 4068, 12, 6, 1, 3, 1, 1, 0, 0, 2044, 28, 28, 0, 3, 3, 1, 1, 0, 0, 88, 0, 0, 0, 124, 3, 0, 0, 0, 0, 10, 0, 0, 10, 1, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c198_k : List Nat := [
    0x691dac12a2440, 0x155819294640, 0x11c70129a440, 0x5165d014d3688, 0x144b014d3688,
    0x6b5cb0129a4c0, 0x14590169a4c8, 0x14e15c16328a440, 0x634461c28a440, 0x18d11c71028b440,
    0x6953741294840, 0x16581929a440, 0x11a8c1294640, 0x4795a2144b680, 0xa2a1944c8c0,
    0x11c50144b680, 0x5973a2129a4c0, 0x16562129a4c0, 0x6b539414dc280, 0x267414dc888,
    0x11c1414dc548, 0x6b7394145c4c0, 0x16aa1945c880, 0x18d1ad5032942c0, 0x634541c293300,
    0x156129a2329a440, 0x18d11c2a0293640, 0x55acb014cb640, 0x55a818a7148c8, 0x160b014cb650,
    0x1459014cb650, 0x43a3b414dc280, 0x5584c0a7254c8, 0x15da094dc880, 0x1983414dc850,
    0x4d15b016912c0, 0x5d44b014cb650, 0x985a0a6948c8, 0x1689014cb650, 0x579d94145c280,
    0x59a5a0a68c4c0, 0x12ca1945c280, 0x4da5b014cb680, 0x1689414e3688, 0x983b414dc888,
    0x15d1414dc888, 0x14e114158294748, 0x18d1688e029a508, 0x16550328b440, 0x1530e92948c0,
    0x11c4e028a640, 0x59aaa214cb680, 0x1047414dc548, 0x2d9014eb688, 0x163b0129a4c0,
    0x155303294640, 0x6174229c8c0, 0xcd6a0293300, 0x122b032912c0, 0x1235182912c0,
    0x15416324a4c0, 0x18133214c0, 0xe471828a440, 0x599da214994c0, 0x1458c14a1518,
    0x152ac4253300, 0x12142d3700, 0xeb942253300, 0x11c6a0253280, 0x16574428a4c0,
    0x40c429a4c8, 0x12876029a4c8, 0x164b0328a4c0, 0x14572029a4c8, 0x4b4429a4c8,
    0x12b16029a4c8, 0x2d72029a4c8, 0x16cb02253700, 0x190960293708, 0x6344903459280,
    0x634430344c680]
private def c199_f : List Nat := [192004, 704, 0, 1, 0, 10, 0, 0, 1, 0, 7, 1, 0, 0, 1, 0, 0, 0, 0]
private def c199_k : List Nat := [
    0x4cf354129ca80, 0x6b2c7414d42c0, 0x144b814d48c8, 0x18d16509828c898, 0x11b54129ca80,
    0x10b71029c280, 0x2d8c22ec4c8, 0x16554329c280, 0x94329c888, 0x16574229c2c0,
    0x142ae029c4c8, 0x3343a44453840]
private def c200_f : List Nat := [160, 1, 0, 1, 0]
private def c200_k : List Nat := [
    0x160ae029a8c8, 0x424095845c4c8]
private def c201_f : List Nat := [448, 1, 0, 1, 0, 0]
private def c201_k : List Nat := [
    0x16574029c4c8, 0x1340760453708]
private def c202_f : List Nat := [1, 0]
private def c202_k : List Nat := []
private def c203_f : List Nat := [2, 0]
private def c203_k : List Nat := []
private def c204_f : List Nat := [0]
private def c204_k : List Nat := []
private def c205_f : List Nat := [16336, 12032, 1, 0, 1, 0, 0, 5504, 1, 1, 1, 0, 3968, 1, 3, 1, 1, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 1, 0, 0, 0]
private def c205_k : List Nat := [
    0x5162d01a9b688, 0x128b0149b688, 0xbacb0149b688, 0x67acb0148b680, 0xe0b014a3688,
    0x18d04cb032d2500, 0x18d0e4718252440, 0x5162b0169e688, 0x10550169d688, 0x59109a945b680,
    0xc6b014d3508, 0x1560eb16228b300, 0x634421a28c8c0, 0x18d11c6a028b280, 0x51ae8c151a708,
    0x1458c151a708, 0x6b43b014e28c8, 0x1687014e28c8, 0x1687414e28c8, 0x18912856029b688,
    0x4240b0229b708, 0x14914456029b688, 0x524408429b688, 0x189128aa029b688, 0x4b60d6149b640,
    0xce16411d2524c0, 0x1560ec16228b700, 0x1560ac12b28a700, 0x5584343a23252500, 0x5386341413851700]
private def c206_f : List Nat := [16328, 11520, 1, 1, 1, 0, 8064, 3, 1, 1, 1, 0, 0, 1920, 1, 1, 1, 0, 1792, 1, 1, 0, 1536, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c206_k : List Nat := [
    0x6b62b0145b680, 0x128b0149b688, 0x5760d6148b680, 0x16c1514e4640, 0x10d0f2ac1312700,
    0x4345619312500, 0x18d0e4718252440, 0x59ae42145b680, 0x12850155b688, 0x10454151b688,
    0x5194941a9b688, 0x186b0169b508, 0x59669414d2640, 0x103b014d28c8, 0x1560da0e92a4880,
    0x2343a192a4880, 0x18d1ad9032894c0, 0x18d11c46028b680, 0x51acd0149b708, 0x14590149b708,
    0x4bacb0149b640, 0x1689414e4650, 0x1891231282d24c8, 0x3244a202d24c8, 0x18d1656c42524c0,
    0xd98b414e44c8, 0xdda014e4548, 0x4d18676029b508, 0x134240429b708, 0x4e1b5a2029b508,
    0x18d12216029b688, 0x634052029b688, 0x96125b0328b540, 0x5581343b03852440, 0x5608b15ca52300,
    0x53863442c3852440, 0x53863412c3852500]
private def c207_f : List Nat := [8184, 32708, 504, 60, 1, 7, 7, 3, 1, 1, 0, 0, 32644, 1008, 1, 7, 7, 3, 1, 1, 0, 0, 992, 3, 3, 1, 0, 0, 3969, 192, 3, 3, 0, 0, 0, 3841, 384, 1, 1, 1, 0, 1792, 0, 0, 0, 512, 0, 1, 0, 0, 0]
private def c207_k : List Nat := [
    0x13865a8a214e28c8, 0x3948d4a72b440, 0x5746aca319500, 0x5742b894e4880, 0x69a8a0a8cc2d0,
    0x602d0ca7294e0, 0x4e0ad1014e28c8, 0x65a9b014e28c0, 0x45ad60a7294c0, 0xe91514e4840,
    0xad8094e28c0, 0xf41514e4340, 0x4caaac17112c0, 0x160ae16524c0, 0x3b46aa14c9880,
    0x6b45d0a2d28c0, 0xa8b094e28c0, 0x68b114e98c0, 0x65acb0129b640, 0x3b46a0a4e4888,
    0x16890129b650, 0xad8192ab840, 0x2b46b014e28c8, 0xa8b014e28c8, 0x28a114e48c8,
    0x4d28d6129b680, 0x168b0129b710, 0x1560ac12929b700, 0x434510129b710, 0x14e160a6029b650,
    0x15612c16129b680, 0x5243584d414e4548, 0x5d5ba0a31a300, 0x5946a0a8c98d0, 0x64aea094e48c0,
    0x614314a72a2e0, 0x1890e85414e4888, 0x1490f09414e4548, 0x4d15b012d22c0, 0x1621612d22c0,
    0x5560d6129b640, 0x3ba8a0a4e4888, 0xec1496ac680, 0xac1592ac640, 0x69a55414cc2c0,
    0x4b74a0a2d44c0, 0x1751014cc298, 0x12ca114cc2c0, 0x4da5b0129b680, 0x16c10129b710,
    0x16890129b710, 0x584b414e44c8, 0x28a114e48c8, 0x18d04476029b310, 0x634090829b710,
    0x15612cb0129b680, 0x18d04436029b710, 0x1d658c1499740, 0x5b04d4a6d2300, 0x1a0ac949c740,
    0x3d5cb0148b340, 0x5d2ca0a6d1500, 0xe515948c340, 0x5d5e44151b500, 0x160b0149b708,
    0x5b189a949b300, 0x15615c15c2524c0, 0x178cb60d614d22c0, 0x3ba8a0a70b310, 0x502e14a71b508,
    0x29a59414ca2c0, 0x3b46a0a713508, 0x101b014d2858, 0x59469414d28c8, 0x168b014d28c8,
    0xa8b014ea8c8, 0x5928d2929b680, 0x11616c16129b680, 0x11616c12b289680, 0x1784bacb014d14c0,
    0x518514a71a708, 0x10d1751014d1518, 0x59a594129b680, 0x12c14169c688, 0x69a51414d44c8,
    0x12ca014d44c8, 0x10d1750e028b310, 0x434511828b310, 0x156125b0328b280, 0x51851614e28c8,
    0x18912c15829c688, 0x18912896029b688, 0x4e12ca2029b688, 0x5386343820652508]
private def c208_f : List Nat := [262084, 2040, 28, 2, 0, 3, 1, 1, 0, 0, 252, 7, 3, 0, 0, 0, 0, 14, 1, 0, 0, 15, 0, 0, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c208_k : List Nat := [
    0x5748d614e3440, 0x6954a0a729680, 0x16ba094e44c0, 0xca1614e3340, 0x5b06959459500,
    0x168959459500, 0x6529b016a2640, 0x51ac94145b650, 0x5020d4a6a4688, 0x12d10145b650,
    0x5166ac14e44c8, 0x1406214e54c8, 0x5760d294cb500, 0x168ac14cc8d0, 0x4e0ad0e029a708,
    0x4d02d8a029b688, 0x55ae6214e14c0, 0x16a8194e1880, 0x16a2194e4880, 0x1556214e14c0,
    0x73b0229b300, 0x580a29b700, 0x4a1a29c840, 0x162b0129b680, 0x4cb0229b700,
    0x8d12b29a300, 0xa431829a640, 0x1587543112c0, 0x50d43112c0, 0x1257022d12c0,
    0x1225182d12c0, 0x4d2d50145b680, 0x12534229b640, 0x12530229b640, 0x11431829a640,
    0x6b61b0149b680, 0x128ac149c888, 0x16c5032ca300, 0x58132ca300, 0xdc74230a300,
    0xe4718252440, 0x128aa029b688, 0x594429b688, 0x10556029b688, 0x2c56029b688,
    0x1208e82d24c8, 0x16412b2524c0, 0xec12a2ab640, 0x408429b688, 0x160aa029b688,
    0x12c16229b640, 0x4345703252500, 0x3344a1a2548c0]
private def c209_f : List Nat := [262022, 2752, 3, 0, 0, 0, 4080, 6, 7, 1, 1, 3, 1, 0, 0, 14, 1, 0, 0, 15, 0, 0, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c209_k : List Nat := [
    0x59aaa2145b680, 0x128d0155b688, 0x16850145b6a0, 0x6bacb0169b280, 0x8d1758c129c680,
    0x18d0547182a14c0, 0x5d2e81945a300, 0x68b0145b710, 0x16c81945a300, 0x51aab0145b660,
    0x51aba0a6a4888, 0xe8b01463650, 0x128b0145b650, 0x2d6294129b700, 0x16c42129b680,
    0x51ab5414e48c8, 0x1460294e28c8, 0x67a5b014ca700, 0x1351414cc8d0, 0x1059414cc750,
    0x18909516029b708, 0x2244a1829c888, 0x18910576029b548, 0x8902d96029b688, 0x16215c2522c0,
    0x58142d12c0, 0x123ac23112c0, 0x1234e02522c0, 0xbacb0149b688, 0x123b43252440,
    0x123a43312440, 0xe4718252440, 0x3d13941463a80, 0x16a0c1464898, 0x16c4c428b280,
    0x421429b640, 0xe19422a3a40, 0xe46a028b280, 0x1046a82d44c8, 0x4a102d48c8,
    0x1206e83124c8, 0x1659032524c0, 0x13516029b688, 0x2d8a029b708, 0x8476029b508,
    0x91029b708, 0x12cb0229b640, 0x8456029b708, 0x6343901652500, 0x1344ac2654840]
private def c210_f : List Nat := [24320, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]
private def c210_k : List Nat := [
    0x1a895829a508, 0x511029b708, 0x16b64429a500, 0x16b12a29b300, 0xc4b1829a508,
    0x33458198524c0]
private def c211_f : List Nat := [32641, 960, 3, 1, 0, 0, 15, 3, 1, 0, 0, 7, 1, 1, 0, 1, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0]
private def c211_k : List Nat := [
    0x59089a94db440, 0x419ea0a714548, 0xc6b014cb310, 0x5180d294db508, 0x2db014db508,
    0x4b60d614db440, 0x10b02d760292318, 0x59ae6214d14c0, 0x1687014d14e0, 0xc4b014d3548,
    0xeb16228b300, 0x421a28c8c0, 0xad90328a2c0, 0x11c6a028b280, 0xe85602a3688,
    0x94429b688, 0x14456029b688, 0x8a029b688, 0x128aa029b688, 0x16411d2524c0,
    0xec16228b700, 0xac12b28a700, 0x63428232624c0, 0x63418226614c0]
private def c212_f : List Nat := [32513, 1920, 1, 1, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c212_k : List Nat := [
    0x51acd014da708, 0x1459014da708, 0x4bacb014da640, 0x1751014da708, 0x10d175118291518,
    0x2240ac32a4888, 0xcd145918291518, 0x12c1582944c8, 0x44182948c8, 0x1656c42914c0,
    0x1458e0293508, 0xb18293508, 0x12aa2029b688, 0x1750e0293508, 0x5118293508,
    0x125b0328b540, 0x634230384a4c0, 0x18d11384a2c0, 0x434570264a300, 0x4343b0264a300]
private def c213_f : List Nat := [16128, 3, 0, 0, 3, 0, 0, 3, 0, 0, 1, 0, 0, 0]
private def c213_k : List Nat := [
    0x14591829a708, 0x14502c29a708, 0x12c15829c650, 0x12896029b650, 0x52444130548c8,
    0x3244a1a0548c8, 0x52440d88524c8]
private def c214_f : List Nat := [7680, 1, 0, 1, 0, 0, 0]
private def c214_k : List Nat := [
    0x12ca2029b650, 0x13448206524c8]
private def c215_f : List Nat := [7168, 1, 0, 0, 0]
private def c215_k : List Nat := [
    0x434511a05a708]
private def c216_f : List Nat := [7, 1, 0, 0, 0]
private def c216_k : List Nat := [
    0x14e18d10b50b280]
private def c217_f : List Nat := [3, 0, 0]
private def c217_k : List Nat := []
private def c218_f : List Nat := [0]
private def c218_k : List Nat := []
private def c219_f : List Nat := [0]
private def c219_k : List Nat := []
private def c220_f : List Nat := [0]
private def c220_k : List Nat := []
private def c221_f : List Nat := [0]
private def c221_k : List Nat := []
private def c222_f : List Nat := [16256, 1920, 0, 3, 0, 0, 768, 1, 0, 3584, 1, 1, 0, 1, 0, 1, 0, 0, 0]
private def c222_k : List Nat := [
    0x6b35b014ca8c0, 0x696874151a8c8, 0x12d14151a8c8, 0x1ad0c151a8c8, 0x18911d1a0353688,
    0x18d15d884253680, 0x6b351414e44c8, 0x12da014e44c8, 0x8e11cb0528b680, 0x18d09896029b508,
    0x2344a0329c888, 0x18d19896029b508, 0x2343a0429b888, 0x8e0eda2029b888, 0x5584341b03453300,
    0x5581342ac3852840]
private def c223_f : List Nat := [4048, 16132, 480, 0, 3, 1, 1, 0, 0, 448, 1, 0, 0, 1793, 128, 0, 1, 0, 768, 0, 0, 512, 0, 0, 0]
private def c223_k : List Nat := [
    0x52440b3d414e4548, 0x6aeba0a31a840, 0x6b2aa094e4680, 0x50f014a72a660, 0x1491027414e4548,
    0x68a59412d2640, 0x696c5414cc640, 0x4d6ca0a2d4680, 0x12da114cc640, 0x6aec94129b500,
    0x144ac129c8d0, 0x4c9d1414e4548, 0x100a114e4748, 0x4e0e616029ba50, 0x8d0c1d6029b310,
    0x42e6b0149b340, 0x5d29a0a6d4880, 0x6aeb541519880, 0x3968ba149b840, 0x178696c9414d1680,
    0x616814a71a8c8, 0x696c9416994c0, 0x9b0b414d4688, 0x20a294d4688, 0xce11cb0528b440,
    0x61681614e2708, 0x14910396029b548, 0x10e0eda2029b508]
private def c224_f : List Nat := [261892, 4064, 6, 1, 1, 3, 1, 0, 0, 14, 0, 0, 0, 15, 1, 1, 0, 0, 7, 1, 0, 0, 3, 0, 0, 7, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private def c224_k : List Nat := [
    0x696acc145c840, 0x12d81945a840, 0x16541945c840, 0x3d2294129ba80, 0x15d4212a3680,
    0x4ce5b014ca740, 0x103d414cc750, 0x6ae89414e2708, 0x15d1014e2708, 0x1850294e2708,
    0x18d1550e02994e0, 0x224094329c888, 0x189160ae029d4c8, 0x1490c296029b548, 0x11cb02253640,
    0x11ca42313640, 0x9c918252640, 0x3d23941453a80, 0x1650c1454898, 0xed88428b640,
    0x381428b640, 0xe494228ba40, 0xe28e028b440, 0xe50a0353688, 0x7042d5688,
    0x12d883311680, 0x1038a8313688, 0x12db032a3280, 0xc2d6029b508, 0x11856029b888,
    0x411029b948, 0xf416029b548, 0xf096029b508, 0x4343b01453700, 0x63442434548c0]
private def c225_f : List Nat := [24320, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0]
private def c225_k : List Nat := [
    0x12d503299880, 0xed4c4299880, 0x11d16229b840, 0xed16229b840]
private def c226_f : List Nat := [32513, 1920, 0, 3, 0, 0, 3, 0, 0, 1, 0, 7, 1, 1, 0, 1, 0, 1, 0, 0, 0]
private def c226_k : List Nat := [
    0x696c9414da2c0, 0x6b28b014da8c8, 0x1651014da8c8, 0x1650814dc8c8, 0x1890e5158294888,
    0x1890e5158294888, 0xe5160293688, 0x15d884351680, 0x11cb0528b680, 0xed120293688,
    0x5118293888, 0x1ad0e02a3508, 0x51182a3508, 0xadb03293840, 0x4341b0265a300,
    0x6341302662700]
private def c227_f : List Nat := [16128, 1, 0, 7, 0, 0, 0, 1, 0, 1, 0, 0, 0]
private def c227_k : List Nat := [
    0x1acb332a22c0, 0x16511829a8c8, 0x1650e829a8c8, 0x2d0c429a8c8, 0x5240728853688,
    0x5240710853688]
private def c228_f : List Nat := [3584, 1, 0, 0, 0]
private def c228_k : List Nat := [
    0xc0b0529b850]
private def c229_f : List Nat := [15360, 1, 0, 1, 0, 0, 0]
private def c229_k : List Nat := [
    0x6343810853688, 0x6345810853688]
private def c230_f : List Nat := [3, 0, 0]
private def c230_k : List Nat := []
private def c231_f : List Nat := [3, 0, 0]
private def c231_k : List Nat := []
private def c232_f : List Nat := [0]
private def c232_k : List Nat := []
private def c233_f : List Nat := [0]
private def c233_k : List Nat := []
private def c234_f : List Nat := [0]
private def c234_k : List Nat := []
private def c235_f : List Nat := [0]
private def c235_k : List Nat := []
private def c236_f : List Nat := [8064, 896, 0, 1, 0, 768, 0, 0, 1536, 0, 0, 1, 0, 0, 0]
private def c236_k : List Nat := [
    0x4d6c74149c2c0, 0x68ee94149c640, 0x1650c149c8c8, 0x18d15d884253680, 0x61459414e3508,
    0x4d143b2029a708, 0x18d15d82029a708, 0x18d17512029a708, 0x6342240958654888]
private def c237_f : List Nat := [24320, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c237_k : List Nat := [
    0xa46282e24c8, 0x12d74229c2c0, 0x12d41829c888, 0x40d029c8c8, 0x11d94229c640,
    0x6343881853680]
private def c238_f : List Nat := [7936, 1, 0, 3, 0, 0, 1, 0, 0, 0]
private def c238_k : List Nat := [
    0x184d6829a8c8, 0x15d82829c650, 0x10580529c650, 0x42445430544c8]
private def c239_f : List Nat := [7680, 3, 0, 0, 1, 0, 0, 0]
private def c239_k : List Nat := [
    0x2074529c4c8, 0x2d14429c4c8, 0x1340560653508]
private def c240_f : List Nat := [15360, 3, 0, 0, 1, 0, 0, 0]
private def c240_k : List Nat := [
    0x4342a23053508, 0x6343122053708, 0x6345120653508]
private def c241_f : List Nat := [7, 1, 0, 0, 0]
private def c241_k : List Nat := [
    0x14e18d06350a2c0]
private def c242_f : List Nat := [3, 0, 0]
private def c242_k : List Nat := []
private def c243_f : List Nat := [0]
private def c243_k : List Nat := []
private def c244_f : List Nat := [0]
private def c244_k : List Nat := []
private def c245_f : List Nat := [0]
private def c245_k : List Nat := []
private def c246_f : List Nat := [0]
private def c246_k : List Nat := []
private def c247_f : List Nat := [192, 0, 0]
private def c247_k : List Nat := []
private def c248_f : List Nat := [384, 0, 0]
private def c248_k : List Nat := []
private def c249_f : List Nat := [1, 0]
private def c249_k : List Nat := []
private def c250_f : List Nat := [1, 0]
private def c250_k : List Nat := []
private def c251_f : List Nat := [0]
private def c251_k : List Nat := []
private def c252_f : List Nat := [128, 0]
private def c252_k : List Nat := []
private def c253_f : List Nat := [1, 0]
private def c253_k : List Nat := []
private def c254_f : List Nat := [0]
private def c254_k : List Nat := []
private def c255_f : List Nat := [1, 0]
private def c255_k : List Nat := []
private def c256_f : List Nat := [1, 0]
private def c256_k : List Nat := []
private def c257_f : List Nat := [0]
private def c257_k : List Nat := []
private def c258_f : List Nat := [1, 0]
private def c258_k : List Nat := []
private def c259_f : List Nat := [0]
private def c259_k : List Nat := []
private def c260_f : List Nat := [0]
private def c260_k : List Nat := []
private def c261_f : List Nat := [0]
private def c261_k : List Nat := []
private def c262_f : List Nat := [0]
private def c262_k : List Nat := []
private def c263_f : List Nat := [1280, 768, 0, 0, 3, 0, 0]
private def c263_k : List Nat := [
    0x51461614d4858, 0x4d1458982a3708, 0x634524089c053688, 0x63452450a0653888]
private def c264_f : List Nat := [1536, 0, 0]
private def c264_k : List Nat := []
private def c265_f : List Nat := [3, 0, 0]
private def c265_k : List Nat := []
private def c266_f : List Nat := [0]
private def c266_k : List Nat := []
private def c267_f : List Nat := [7936, 768, 0, 0, 512, 0, 1, 0, 1, 0, 0]
private def c267_k : List Nat := [
    0x6bacb314d9500, 0x4b1459a0293708, 0x18a16892829c650, 0x634524462045a8c8, 0x6343244a1405a4c8]
private def c268_f : List Nat := [1024, 1, 0]
private def c268_k : List Nat := [
    0x5386343500654888]
private def c269_f : List Nat := [3, 1, 0, 0]
private def c269_k : List Nat := [
    0x9954e18d11b88a340]
private def c270_f : List Nat := [2, 0]
private def c270_k : List Nat := []
private def c271_f : List Nat := [0]
private def c271_k : List Nat := []
private def c272_f : List Nat := [65412, 944, 3716, 224, 769, 0, 0, 32644, 1008, 1, 7, 7, 3, 1, 1, 0, 0, 992, 3, 3, 1, 0, 0, 3969, 192, 3, 3, 0, 0, 0, 3841, 384, 1, 1, 1, 0, 1792, 0, 0, 0, 512, 0, 1, 0, 0, 0]
private def c272_k : List Nat := [
    0x278c2a8d594e52c0, 0x624041e80a72e508, 0x54c3d0952b300, 0x44e8d4a665440, 0x4dadcc94e54c0,
    0x8e128ac14e52d0, 0x278d746359463500, 0x6a358ca2d58c0, 0x594694a654640, 0x83210a6ac748,
    0x278d728d2945c440, 0x6240946a0a6a5688, 0x985c0b4e54c8, 0x8e0e580145ca50, 0x5240985c194e54c8,
    0x15624e0eca1029c888, 0x17845a9ac14e54c0, 0x5cd380a32b300, 0x4633a0a2e5a50, 0x45aca0951d4c0,
    0x62ea0a665710, 0x189085ac14e54c8, 0x189105ac14e54c8, 0x4caaac12e22c0, 0xa8aa131a2c0,
    0x3b46b1129c840, 0x3b46b0a45c880, 0xa854989d8c0, 0xe895129c840, 0x67aa94145c840,
    0x67aca0a29c880, 0x16850145c858, 0xeca1145c840, 0x6b4650129c898, 0x16888129c898,
    0x280a929c898, 0x6528d6145c4c0, 0x1aeb1145c8c0, 0x1560e116229ca40, 0x558594a29c8c0,
    0x1560eca8129c880, 0x5616516229c2c0, 0x3a262e94d4840, 0x5a32b0a65c880, 0x1058c94d5ac0,
    0x5ac6761453840, 0x5d61a0a69c880, 0x60b194d1b00, 0x5cdc44152b500, 0x142ac14a3708,
    0x5ac3d61513300, 0x1561584ec30a4c0, 0x178b944ca945d880, 0x594674a663440, 0xa33a0a6a3b08,
    0x39445a945a840, 0x4a33a0a6a3a88, 0xe895145c840, 0x4a32ac14e2ac8, 0x102ac14e2ac8,
    0x1027414e2ac8, 0x5946729653880, 0x1560e895129c880, 0x1560e894a29c840, 0x6243b44d4149c888,
    0xb46a0a663710, 0x1890e894149c888, 0x574654189c888, 0xe894149c888, 0x4b60d6145a4c0,
    0x16894145a518, 0x18d168718254850, 0x43451032d1310, 0x10e1689582d1310, 0xb46a2145c8d0,
    0x1890e895029c888, 0x18902894229c8c8, 0x10e16b160253710, 0x2584345118253710]
private def c273_f : List Nat := [65284, 2016, 480, 1921, 384, 0, 0, 0, 992, 2, 3, 1, 0, 0, 3969, 192, 3, 3, 0, 0, 0, 3841, 384, 1, 1, 1, 0, 1792, 0, 0, 0, 512, 0, 1, 0, 0, 0]
private def c273_k : List Nat := [
    0x4785d5d681463300, 0x5d63a0a654840, 0x6d5ca0a2d48c0, 0xc2380a6ac548, 0x18a0e8ac1463310,
    0x6283b46b0145c850, 0x62c0940d4a6a5298, 0x6b44a0a29c898, 0x940d4b4e52d0, 0x18a0e894145c850,
    0x18a0e894145c850, 0x3586b4294129c898, 0x6183a0a4e52e0, 0x8d17510129c898, 0x62809431a94e52d0,
    0x1561890e056029ca88, 0x96189160b6029c4c8, 0x69ad8c1453640, 0xe8ac94a3500, 0x699db014d12c0,
    0x5d6580a65a500, 0xab1594a1300, 0x5d5a741463500, 0xe8ac14a3508, 0x5558ce94a3300,
    0x1560ac15425a2c0, 0x178d728d2949c280, 0x59a8a0a6e12d0, 0x5dabd4a663500, 0x57acb01499280,
    0x940d4a6e24c8, 0x104b01499298, 0x3b46b0149c888, 0xe894149c888, 0xe894149c888,
    0x5728d2949c280, 0x1160ec1292d5680, 0x1160ac12b255640, 0x1784bac94145a4c0, 0x5185a0a6a3708,
    0x18d16a10145c898, 0x4bac941653680, 0x145941653710, 0x4033b414e24c8, 0x135a014e24c8,
    0x8d175120299298, 0x634031029c858, 0x1560ccb02299b00, 0x5185a2149c8c8, 0x18c145958253710,
    0x18d1688e0253710, 0x8e171a2029c898, 0x53863408e1053710]
private def c274_f : List Nat := [1984, 1920, 3, 1, 0, 0, 1793, 384, 1, 0, 0, 768, 0, 0, 0, 0]
private def c274_k : List Nat := [
    0x4b04ca94d9280, 0x5d4e60a7224c0, 0x1a8b114d9300, 0x5d623414dc880, 0x2d5014dc888,
    0x5746729893300, 0x10e1a8b19293700, 0x6545ba1d014da500, 0x1aaa0a723748, 0x18902cb014da508,
    0x5d5d6812a3500, 0x1505416a3708, 0x5528d294da300, 0x1560ec163291300, 0x1aca114dc948,
    0x18902cb18293708]
private def c275_f : List Nat := [7937, 256, 0, 1793, 384, 1, 0, 0, 1792, 0, 0, 0, 0, 0, 0]
private def c275_k : List Nat := [
    0x624502e6294e3508, 0x6240940ce94e24c8, 0x514614a663710, 0x1890280e94e24c8, 0x740ca989c888,
    0x280a989c888, 0x5960d2945a4c0, 0x1160ec115299280, 0x518415155c8c8, 0x1890e88a829c888,
    0x1890e895029c888]
private def c276_f : List Nat := [7681, 768, 0, 0, 768, 0, 0, 512, 0, 1, 0, 0]
private def c276_k : List Nat := [
    0x1385185a114e3708, 0x15618912516029a4c8, 0x518582949c8c8, 0x1891251602d3688, 0x4e12c94029a4c8,
    0x2584345620651310]
private def c277_f : List Nat := [3584, 0, 0, 0]
private def c277_k : List Nat := []
private def c278_f : List Nat := [1024, 0]
private def c278_k : List Nat := []
private def c279_f : List Nat := [1, 0]
private def c279_k : List Nat := []
private def c280_f : List Nat := [0]
private def c280_k : List Nat := []
private def c281_f : List Nat := [0]
private def c281_k : List Nat := []
private def c282_f : List Nat := [372356, 2768, 14, 1, 3, 3, 0, 30, 1, 1, 0, 0, 27, 1, 3, 0, 0, 5, 3, 0, 7, 1, 0, 0, 7, 1, 0, 0, 0, 0, 0]
private def c282_k : List Nat := [
    0x5d56819463300, 0x16c419463300, 0x2d8c1463310, 0x16a819463300, 0x68d47412ab880,
    0x1558192a3500, 0x6b5e5014cc8c0, 0x2bb014cc8d0, 0x2d9414cc8d0, 0x18d15564429c4c0,
    0x6342a5c29c540, 0x6346a5c29c540, 0x18d16a84329c880, 0x125ac225a2c0, 0x30a12e24c0,
    0x15055c2622c0, 0x50542e22c0, 0x1252c231a2c0, 0x1224e025a2c0, 0x695c741453880,
    0x1458c1462518, 0x15590328b440, 0x261c28c440, 0x38132a1300, 0x11c74228ba40,
    0x11391828b440, 0x1a5a83253880, 0x5d13253b00, 0x5915253700, 0x16c702253700,
    0x11516328b540, 0x58d528b700, 0x16b94228b700, 0x15616328b500, 0x6345222653840,
    0x10d10a653b00, 0x6345501653880, 0x6345822653300]
private def c283_f : List Nat := [32704, 10, 1, 0, 15, 3, 1, 0, 0, 7, 1, 1, 0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0]
private def c283_k : List Nat := [
    0x141ae22998c0, 0x8ca29d8c0, 0x122318293640, 0x5d0b8294da500, 0x16c2194e2500,
    0x143b014da508, 0x15876228b840, 0x411a299300, 0x158563291300, 0x1234e028b440,
    0x16c4432a3500, 0xac22a3708, 0x142ae0293708, 0xa982a3508, 0x16a3432a3500,
    0x16895a2a3300, 0x150aa32ab300, 0x1608ea2d4640, 0x63430d42624c0, 0x334505a8622c0]
private def c284_f : List Nat := [27393, 640, 1, 1, 1, 1, 3, 1, 0, 3, 1, 0, 0, 0]
private def c284_k : List Nat := [
    0x51aa9414e3708, 0x1458814e3708, 0x14914495829a508, 0x5244103293888, 0x2cb102d3708,
    0x9102d3708, 0x1cb18294688, 0x5103293888, 0x1658182aa4c8, 0x634442264b840,
    0x18d093859340, 0x634550264b840]
private def c285_f : List Nat := [5376, 3, 0, 0, 3, 0, 0, 0]
private def c285_k : List Nat := [
    0x1458982a3708, 0x1406842ab708, 0x524091a053708, 0x5240962053708]
private def c286_f : List Nat := [7680, 1, 0, 1, 0, 0, 0]
private def c286_k : List Nat := [
    0x16581829c4c8, 0x134461085a4c8]
private def c287_f : List Nat := [7, 1, 0, 0, 0]
private def c287_k : List Nat := [
    0x15610d0e328ab00]
private def c288_f : List Nat := [0]
private def c288_k : List Nat := []
private def c289_f : List Nat := [0]
private def c289_k : List Nat := []
private def c290_f : List Nat := [0]
private def c290_k : List Nat := []
private def c291_f : List Nat := [16352, 8064, 3, 3, 1, 1, 1, 0, 8064, 3, 1, 3, 3, 0, 0, 1920, 1, 1, 1, 0, 1792, 0, 0, 0, 1536, 0, 0, 3, 0, 0, 1, 0, 0, 0]
private def c291_k : List Nat := [
    0x5b9e621453500, 0xeba1145c940, 0xec819454540, 0x8338294d4548, 0x2c8c14d4548,
    0x200e94d4548, 0x5ba2941699700, 0x25b01699710, 0x18d16c88328b300, 0x52808c12a3710,
    0x18a06876028b710, 0x42850582a3310, 0x18d16c50328b300, 0x577642145a700, 0xa5a19453940,
    0xdd81145c940, 0x51ac54169c8c8, 0x14550169c8c8, 0x6b467014d4888, 0x1688c14d4888,
    0x1688c14d4888, 0x14a02cae028b650, 0x528090829d710, 0x528091828d650, 0x18a0e876028c650,
    0x18a12876028b650, 0x518382949c8c8, 0x1d90149c748, 0x57a5b01499700, 0x17510149c8c8,
    0x18d155903253500, 0x6342adc254540, 0x18d16b503254880, 0x502cc294e1518, 0x4d1456a029c8c8,
    0x4c14608529c8c8, 0x18a1457602998d0, 0x18a145960299710, 0x6345242820653508, 0x6345245120653508,
    0x6342244a23053888]
private def c292_f : List Nat := [32640, 14, 1, 0, 0, 7, 1, 1, 0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0]
private def c292_k : List Nat := [
    0x16b9022992c0, 0x381a2a1300, 0xccb03294440, 0x121758293440, 0x16c843293500,
    0x8c22a3708, 0xa8760293708, 0x50982a3508, 0x16c4432ab500, 0x16b0ea2a3300,
    0x1551532a3300, 0x1cb182944c8, 0x634461425a4c0, 0x334580a85a2c0]
private def c293_f : List Nat := [32640, 10, 1, 0, 7, 3, 0, 0, 1, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0]
private def c293_k : List Nat := [
    0x15d903291280, 0x42132a3840, 0x11b918291280, 0x2cae0293688, 0x91029d708,
    0x918295688, 0xe8760294688, 0x128760293688, 0x16411d253680, 0xec12a29d640,
    0x12c12b291680, 0x6342821653500, 0x634182264b500]
private def c294_f : List Nat := [32513, 1920, 1, 1, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 0]
private def c294_k : List Nat := [
    0x51acb014d3708, 0x1459014d3708, 0x4bac9414d3640, 0x16b1014d48c8, 0xcd14591828a518,
    0x52431032a2508, 0x18d16a11828c898, 0x1438e02aa4c8, 0x46022e28c8, 0x10472829a4c8,
    0x144ae029a508, 0x91829a508, 0x171a2029a4e0, 0x17512029a4c8, 0x51829c888,
    0x165b0329a440, 0x6344683851280, 0x18d0d3851340, 0x6343902651300, 0x6343302654840]
private def c295_f : List Nat := [16128, 3, 0, 0, 3, 0, 0, 3, 0, 0, 1, 0, 0, 0]
private def c295_k : List Nat := [
    0x145918293708, 0x1450c4293708, 0xe516029c650, 0x1288e82a3650, 0x52446184628c8,
    0x52440e885a4c8, 0x3244a2205a8c8]
private def c296_f : List Nat := [7680, 1, 0, 1, 0, 0, 0]
private def c296_k : List Nat := [
    0x175a202998d0, 0x1344a18853688]
private def c297_f : List Nat := [7168, 1, 0, 0, 0]
private def c297_k : List Nat := [
    0x634071a0548c8]
private def c298_f : List Nat := [7, 1, 0, 0, 0]
private def c298_k : List Nat := [
    0x15610d0e168ab00]
private def c299_f : List Nat := [3, 0, 0]
private def c299_k : List Nat := []
private def c300_f : List Nat := [0]
private def c300_k : List Nat := []
private def c301_f : List Nat := [0]
private def c301_k : List Nat := []
private def c302_f : List Nat := [0]
private def c302_k : List Nat := []
private def c303_f : List Nat := [0]
private def c303_k : List Nat := []
private def c304_f : List Nat := [7936, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0]
private def c304_k : List Nat := [
    0x2c8d029c748, 0x2571029c748, 0x128ae029c650, 0x5240918453708, 0x42450e2053708]
private def c305_f : List Nat := [3584, 0, 0, 0]
private def c305_k : List Nat := []
private def c306_f : List Nat := [1024, 0]
private def c306_k : List Nat := []
private def c307_f : List Nat := [1, 0]
private def c307_k : List Nat := []
private def c308_f : List Nat := [1, 0]
private def c308_k : List Nat := []
private def c309_f : List Nat := [0]
private def c309_k : List Nat := []
private def c310_f : List Nat := [0]
private def c310_k : List Nat := []
private def c311_f : List Nat := [5376, 3, 0, 0, 3, 0, 0, 1, 0]
private def c311_k : List Nat := [
    0x1458982a3708, 0x1456a82a3708, 0x524095a053708, 0x52408ab052708, 0x52408d4053688]
private def c312_f : List Nat := [3584, 0, 0, 0]
private def c312_k : List Nat := []
private def c313_f : List Nat := [3, 0, 0]
private def c313_k : List Nat := []
private def c314_f : List Nat := [1, 0]
private def c314_k : List Nat := []
private def c315_f : List Nat := [0]
private def c315_k : List Nat := []
private def c316_f : List Nat := [7936, 1792, 0, 0, 0, 512, 0, 1, 0, 1, 0, 0]
private def c316_k : List Nat := [
    0xb60d414e1518, 0x4d14591029b708, 0x4d1458a029b708, 0x18a12516029b650, 0x6345243120652508,
    0x6342240ae0654888]
private def c317_f : List Nat := [7936, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0]
private def c317_k : List Nat := [
    0x14591029b708, 0x1458d02ab708, 0x12516029b650, 0x524462045a8c8, 0x52444230528c8]
private def c318_f : List Nat := [7680, 1, 0, 1, 0, 1, 0, 0]
private def c318_k : List Nat := [
    0x163b0029c4c8, 0x1343900652508, 0x13049406524c8]
private def c319_f : List Nat := [3072, 1, 0, 0]
private def c319_k : List Nat := [
    0x4345620652508]
private def c320_f : List Nat := [3, 1, 0, 0]
private def c320_k : List Nat := [
    0x14e18d0d2709340]
private def c321_f : List Nat := [3, 1, 0, 0]
private def c321_k : List Nat := [
    0x14e18d1127092c0]
private def c322_f : List Nat := [1, 0]
private def c322_k : List Nat := []
private def c323_f : List Nat := [0]
private def c323_k : List Nat := []
private def c324_f : List Nat := [0]
private def c324_k : List Nat := []
private def c325_f : List Nat := [7680, 0, 0, 0, 0]
private def c325_k : List Nat := []
private def c326_f : List Nat := [3072, 0, 0]
private def c326_k : List Nat := []
private def c327_f : List Nat := [3, 0, 0]
private def c327_k : List Nat := []
private def c328_f : List Nat := [3, 0, 0]
private def c328_k : List Nat := []
private def c329_f : List Nat := [1, 0]
private def c329_k : List Nat := []
private def c330_f : List Nat := [0]
private def c330_k : List Nat := []
private def c331_f : List Nat := [0]
private def c331_k : List Nat := []
private def c332_f : List Nat := [1024, 0]
private def c332_k : List Nat := []
private def c333_f : List Nat := [1, 0]
private def c333_k : List Nat := []
private def c334_f : List Nat := [1, 0]
private def c334_k : List Nat := []
private def c335_f : List Nat := [0]
private def c335_k : List Nat := []
private def c336_f : List Nat := [0]
private def c336_k : List Nat := []
private def c337_f : List Nat := [1, 0]
private def c337_k : List Nat := []
private def c338_f : List Nat := [0]
private def c338_k : List Nat := []
private def c339_f : List Nat := [0]
private def c339_k : List Nat := []
private def c340_f : List Nat := [1, 0]
private def c340_k : List Nat := []
private def c341_f : List Nat := [0]
private def c341_k : List Nat := []
private def c342_f : List Nat := [0]
private def c342_k : List Nat := []
private def c343_f : List Nat := [1, 0]
private def c343_k : List Nat := []
private def c344_f : List Nat := [0]
private def c344_k : List Nat := []
private def c345_f : List Nat := [0]
private def c345_k : List Nat := []
private def c346_f : List Nat := [0]
private def c346_k : List Nat := []
private def c347_f : List Nat := [0]
private def c347_k : List Nat := []
private def c348_f : List Nat := [1280, 768, 0, 0, 1, 0]
private def c348_k : List Nat := [
    0x5c309414dc508, 0x4d143b20293708, 0x478634455b84a540]
private def c349_f : List Nat := [3584, 0, 0, 0]
private def c349_k : List Nat := []
private def c350_f : List Nat := [3, 0, 0]
private def c350_k : List Nat := []
private def c351_f : List Nat := [0]
private def c351_k : List Nat := []
private def c352_f : List Nat := [1280, 1, 0, 1, 0]
private def c352_k : List Nat := [
    0x12872829c2d0, 0x52428188534c8]
private def c353_f : List Nat := [3584, 1, 0, 1, 0, 0]
private def c353_k : List Nat := [
    0x164b4029c4c8, 0x1340722053708]
private def c354_f : List Nat := [3, 1, 0, 0]
private def c354_k : List Nat := [
    0x14e18d09970a540]
private def c355_f : List Nat := [0]
private def c355_k : List Nat := []
private def c356_f : List Nat := [0]
private def c356_k : List Nat := []
private def c357_f : List Nat := [3584, 0, 0, 0]
private def c357_k : List Nat := []
private def c358_f : List Nat := [3, 0, 0]
private def c358_k : List Nat := []
private def c359_f : List Nat := [0]
private def c359_k : List Nat := []
private def c360_f : List Nat := [3072, 0, 0]
private def c360_k : List Nat := []
private def c361_f : List Nat := [3, 0, 0]
private def c361_k : List Nat := []
private def c362_f : List Nat := [1, 0]
private def c362_k : List Nat := []
private def c363_f : List Nat := [0]
private def c363_k : List Nat := []
private def c364_f : List Nat := [0]
private def c364_k : List Nat := []
private def c365_f : List Nat := [3, 0, 0]
private def c365_k : List Nat := []
private def c366_f : List Nat := [1, 0]
private def c366_k : List Nat := []
private def c367_f : List Nat := [0]
private def c367_k : List Nat := []
private def c368_f : List Nat := [0]
private def c368_k : List Nat := []
private def c369_f : List Nat := [0]
private def c369_k : List Nat := []
private def c370_f : List Nat := [0]
private def c370_k : List Nat := []
private def c371_f : List Nat := [0]
private def c371_k : List Nat := []
private def c372_f : List Nat := [0]
private def c372_k : List Nat := []
private def c373_f : List Nat := [0]
private def c373_k : List Nat := []
private def c374_f : List Nat := [0]
private def c374_k : List Nat := []
private def c375_f : List Nat := [0]
private def c375_k : List Nat := []
private def c376_f : List Nat := [0]
private def c376_k : List Nat := []
private def c377_f : List Nat := [0]
private def c377_k : List Nat := []
private def c378_f : List Nat := [0]
private def c378_k : List Nat := []
private def c379_f : List Nat := [0]
private def c379_k : List Nat := []
private def c380_f : List Nat := [0]
private def c380_k : List Nat := []
private def c381_f : List Nat := [236, 1, 52, 508, 4, 12, 4, 4, 28, 0, 0, 1924, 16, 40, 0, 0, 0, 0, 0]
private def c381_k : List Nat := [
    0x4285019a2145dd10, 0x6b14aca68dd00, 0x10d08a662d58, 0x74068946b9a0, 0x39507a948b940,
    0x1668994cab00, 0x4395141499958, 0x2dacd4a662740, 0x6aa01499958, 0x52e099145ab00,
    0x6408145ab18, 0x27605a9262740, 0xa5081262758, 0x28b5141299958, 0x6985a0a45a958,
    0x95a01299958, 0x12a141299958, 0x518411145ab18, 0x8e1198c0254ad0, 0x33808b0b4145a958,
    0x6b06094e2ba0, 0x565e4014e1aa0, 0x14b4014e1aa0, 0x404194e1aa0, 0x8f0b41653950,
    0xce052b40299958, 0xce08d540299958]
private def c382_f : List Nat := [1016, 472, 12, 4, 28, 0, 0, 996, 28, 4, 4, 28, 0, 0, 3968, 0, 0, 3, 0, 0, 3584, 3, 0, 0, 15364, 128, 2, 0, 0, 0, 0, 0]
private def c382_k : List Nat := [
    0x6328d614d1700, 0x2daea4a71a940, 0x1668c94d3b00, 0x5b05d09699500, 0x10c08129ab18,
    0x3b50d61851700, 0x94614a69a948, 0xe8b01851710, 0xed101851710, 0xb060e14d3b08,
    0x5e363d1328ab00, 0x624202cc294e2748, 0x16614a2e1750, 0x67aea8a70b940, 0x5a814951a958,
    0x5b18d61299500, 0x165101299518, 0x3b60b9188a700, 0x1650812a2658, 0x4b72141459898,
    0x9a814a29a958, 0x12aa01459898, 0x2a29459898, 0x518411129ab18, 0xce06cb00299518,
    0x4ac3c694e1540, 0x5b05ca168a700, 0x3528d29351700, 0xa18d4a51a948, 0x128b012d1710,
    0xa20d514e2748, 0xce165808299518, 0x5728d61451700, 0x94614a69a948, 0xe0b01a51710,
    0x9461594d3948, 0x14e0a1a10262758, 0x6244143c2949a948, 0x83514949a958, 0x4baa141459898,
    0x12aa01459898, 0x502313149ab08, 0x8e0e5160251710, 0x8e0eca20251710]
private def c383_f : List Nat := [3844, 32, 512, 23552, 2, 0, 0, 0, 0, 0, 0]
private def c383_k : List Nat := [
    0x33808b502929a958, 0x508660a2e2ae0, 0x1af34014e1aa0, 0x5b4014e1aa0, 0x40d5031753948,
    0xce10d540299898, 0xce040545299898]
private def c384_f : List Nat := [0]
private def c384_k : List Nat := []
private def c385_f : List Nat := [0]
private def c385_k : List Nat := []
private def c386_f : List Nat := [692, 28, 1, 1, 0, 4, 0, 60, 1, 1, 0, 0, 1, 0, 1, 0]
private def c386_k : List Nat := [
    0x6528d614d1700, 0xad6014d3948, 0x12d44329a840, 0x488b29ab00, 0xea0e9293940,
    0xed6442a14c0, 0x5760d29491700, 0x165101491718, 0xec12a24a700, 0x410224a718,
    0x16511024a718, 0xec12a24a700, 0x11a118294ac8, 0x55854ab863280]
private def c387_f : List Nat := [8148, 122, 8, 4, 28, 0, 0, 8, 1, 104, 1, 0, 0, 40, 3, 0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0]
private def c387_k : List Nat := [
    0x5ccd1414da860, 0x119a014dd850, 0x38a8d59293940, 0xd50c1293960, 0x676b14145a860,
    0xb85a0a68b8a0, 0xeba0145a860, 0x28a1945a860, 0xd68a194ca8e0, 0x14e154940291718,
    0xcc828291728, 0x4b01294758, 0xd5159293940, 0x20c1293960, 0x6d09828b8a0,
    0xd5159293940, 0x148aa0311718, 0x1110311718, 0x2108294758, 0x5db02311700,
    0x1d0d528b8a0, 0x15d0d028b8a0, 0x15dd62311700, 0x634190044a718, 0x6342811062758]
private def c388_f : List Nat := [24, 0, 0]
private def c388_k : List Nat := []
private def c389_f : List Nat := [1, 0]
private def c389_k : List Nat := []
private def c390_f : List Nat := [4084, 116, 4, 28, 0, 0, 24, 1, 0, 12, 0, 0, 60, 1, 1, 0, 0, 60, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0]
private def c390_k : List Nat := [
    0x5b06b0945a700, 0x10c0c145bb10, 0x5328d6145a700, 0xb4518a6a3888, 0x12d80145c650,
    0xed101464650, 0x6b46a194e28c8, 0x4e12d0d029b888, 0x12d68129b880, 0x4cd129bb00,
    0x65162299700, 0xe3444252ac0, 0x158ad43122c0, 0x5945d1145c680, 0x16a101464698,
    0xe8aca2a3840, 0x2c229b860, 0x14d09828b8a0, 0xe8ad12a3880, 0x4b46b0149c688,
    0x105b0149c688, 0x12d818254458, 0x5ac3264450, 0xe40e8263450, 0xc4b18263450,
    0x128d5029b888, 0x1128c02d4ac8, 0x5584711652b00]
private def c391_f : List Nat := [4068, 124, 4, 28, 4, 0, 0, 12, 0, 0, 60, 1, 1, 0, 0, 60, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0]
private def c391_k : List Nat := [
    0x5d65881459700, 0x144b01459710, 0x4b45cc145b850, 0x6b4518a6a1898, 0x128ac145b850,
    0x168a19463850, 0x55a5b0129a700, 0xa89012a2758, 0x5033c294e18d0, 0x1890ac16029a708,
    0x15d8c42514c0, 0x16315c2514c0, 0x6528d61499700, 0x12d10149c688, 0xec12a262640,
    0x410226a658, 0x1650a0252658, 0x16c16225a640, 0x57a5b01452700, 0x128901452758,
    0x65b02299700, 0x902289758, 0xacb0129a700, 0x168520289698, 0x12b1502d28c8,
    0x12ab0029c688, 0x5585963253500]
private def c392_f : List Nat := [16256, 0, 3, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0]
private def c392_k : List Nat := [
    0x5b065614e1680, 0x16086a2e2640, 0x39ad3014aa700, 0x14d1182a4458, 0x144aa029a708,
    0x16581029a708]
private def c393_f : List Nat := [65156, 960, 0, 3, 0, 0, 28, 1, 0, 0, 2, 0, 7, 1, 1, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0]
private def c393_k : List Nat := [
    0x5945cd129b880, 0x4b60d2945a640, 0xb4614a6a3888, 0x166a0144a718, 0xb461594e28c8,
    0x14e162a20291718, 0x59467414d28c8, 0x105ac14d28c8, 0x1240a8289698, 0x145910289698,
    0x128a9929b880, 0x5945d0149c688, 0x128b0149c688, 0x1689182c94d0, 0x4a0324b510,
    0x12d818254458, 0x128a9829b888, 0x168a832a3888, 0x11a818294ac8, 0x634422044a718]
private def c394_f : List Nat := [64516, 896, 0, 0, 0, 2, 0, 1, 0, 3, 0, 0, 1, 0, 0, 0]
private def c394_k : List Nat := [
    0x3b74b01292700, 0x5143c294e18d0, 0x1890e8960292708, 0xecb01292700, 0x1287582928c8,
    0x12ab0029c688, 0xd5a202a4688, 0x63408e0649510]
private def c395_f : List Nat := [192, 0, 0]
private def c395_k : List Nat := []
private def c396_f : List Nat := [128, 0]
private def c396_k : List Nat := []
private def c397_f : List Nat := [1, 0]
private def c397_k : List Nat := []
private def c398_f : List Nat := [0]
private def c398_k : List Nat := []
private def c399_f : List Nat := [240, 3904, 12, 0, 3, 0, 0, 15364, 128, 2, 0, 0, 0, 0, 0]
private def c399_k : List Nat := [
    0x4ae8d6148c640, 0x510614a6d5888, 0x16510148c658, 0x4ac3d1145ca80, 0x4ae8ba148c640,
    0x5100d4a6d5888, 0x16580148c658, 0x510099949cac8, 0x14e15d0982538a0, 0x6245128c294d3888,
    0x6168a094d38a0, 0x53351414d1898, 0x65a014d1898, 0x5128c2969a8c8, 0x14e14cb0028a718,
    0x8e11da2028c650]
private def c400_f : List Nat := [4036, 104, 24, 0, 0, 56, 1, 0, 0, 60, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0]
private def c400_k : List Nat := [
    0x6140ce145ca50, 0x280e145ca50, 0x10011945ca50, 0x8e8c294cb950, 0x18911515829a8c8,
    0xe515a253840, 0x30c2253860, 0xed0d0253860, 0x11d1512d3880, 0x6968b01454698,
    0xa0b01462758, 0x154a2028a658, 0x1b022a1758, 0x15416028a658, 0x150b2028a658,
    0x11d1502d3888, 0x154b0028a718, 0x6345822051718]
private def c401_f : List Nat := [114176, 2, 0, 11, 1, 1, 0, 5, 0, 0, 1, 0, 1, 0, 0, 0]
private def c401_k : List Nat := [
    0xe071129ca80, 0x31041a94a5688, 0xe09414a5688, 0x118b18263450, 0x4a032cc450,
    0x164158263450, 0xe071029ca88, 0x1000a329ca88, 0x1656202e14d0, 0x63430982538a0]
private def c402_f : List Nat := [130052, 1920, 1, 0, 0, 0, 6, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 1, 0, 0, 0]
private def c402_k : List Nat := [
    0x6128c29294698, 0x1151012a2758, 0x5128c294d98d0, 0x18911d160294688, 0x1890e0b60294688,
    0x6d120291698, 0x21082a2758, 0x15db01294680, 0xe5158293888, 0x105143293888,
    0x165b00291698, 0x11da20294688, 0x530194064b510, 0x6343119063550, 0x6304b5864c450]
private def c403_f : List Nat := [448, 0, 0, 0]
private def c403_k : List Nat := []
private def c404_f : List Nat := [128, 0]
private def c404_k : List Nat := []
private def c405_f : List Nat := [1, 0]
private def c405_k : List Nat := []
private def c406_f : List Nat := [1, 0]
private def c406_k : List Nat := []
private def c407_f : List Nat := [0]
private def c407_k : List Nat := []
private def c408_f : List Nat := [224, 3584, 0, 0, 0, 0, 0]
private def c408_k : List Nat := [
    0x296e74145a8c0, 0x61457414998e0, 0x18d115120252758]
private def c409_f : List Nat := [113664, 2, 0, 1, 0, 5, 0, 0, 1, 0, 0, 0]
private def c409_k : List Nat := [
    0x11574129a8c0, 0x9d1282a2708, 0x11574029a8c8, 0x8074529a8c8, 0x6342120252758]
private def c410_f : List Nat := [192, 0, 0]
private def c410_k : List Nat := []
private def c411_f : List Nat := [384, 0, 0]
private def c411_k : List Nat := []
private def c412_f : List Nat := [1, 0]
private def c412_k : List Nat := []
private def c413_f : List Nat := [1, 0]
private def c413_k : List Nat := []
private def c414_f : List Nat := [0]
private def c414_k : List Nat := []
private def c415_f : List Nat := [0]
private def c415_k : List Nat := []
private def c416_f : List Nat := [0]
private def c416_k : List Nat := []
private def c417_f : List Nat := [0]
private def c417_k : List Nat := []
private def c418_f : List Nat := [0]
private def c418_k : List Nat := []
private def c419_f : List Nat := [1376, 4, 0, 60, 1, 1, 0, 0, 1, 0, 1, 0]
private def c419_k : List Nat := [
    0x1599442ca4c0, 0x4528d6148b740, 0x1251014ab688, 0x6c115253680, 0x4102254658,
    0x165110254658, 0x12c12a253640, 0x16cda2253700, 0x5386962253700]
private def c420_f : List Nat := [16352, 24, 0, 0, 8, 0, 0, 3, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0]
private def c420_k : List Nat := [
    0x155643294840, 0xe0b192ab500, 0x15aac12948c0, 0x5945ca14cc680, 0x16094a2d4640,
    0x5d61b01493700, 0x164a1828c458, 0x144560293708, 0x162a20293708]
private def c421_f : List Nat := [65156, 896, 3, 0, 0, 24, 0, 0, 2, 0, 7, 1, 1, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0]
private def c421_k : List Nat := [
    0x4b60d29453640, 0xb4614a69c888, 0x166a01454658, 0xb461594d48c8, 0x14e16542028c698,
    0x1208a828a658, 0x12c12a28b640, 0xe875129c880, 0x5946b014a3688, 0x1289414a3688,
    0x16871830c450, 0x4a0325c450, 0x12ca18262458, 0xe875029c888, 0x280ab29c888,
    0x12a15829a8c8, 0x6344060454658]
private def c422_f : List Nat := [64516, 896, 0, 0, 0, 2, 0, 1, 0, 3, 0, 0, 1, 0, 0, 0]
private def c422_k : List Nat := [
    0x4bac941293680, 0x51461514dc8c8, 0x189128928293688, 0x125b01293680, 0x128928293688,
    0x12a9402a3688, 0xe5a20294688, 0x634091864c450]
private def c423_f : List Nat := [192, 0, 0]
private def c423_k : List Nat := []
private def c424_f : List Nat := [128, 0]
private def c424_k : List Nat := []
private def c425_f : List Nat := [1, 0]
private def c425_k : List Nat := []
private def c426_f : List Nat := [0]
private def c426_k : List Nat := []
private def c427_f : List Nat := [16, 0]
private def c427_k : List Nat := []
private def c428_f : List Nat := [3841, 256, 0, 0, 1, 0, 0, 0]
private def c428_k : List Nat := [
    0xa10ce94e58c8, 0x128aa029c688]
private def c429_f : List Nat := [1536, 0, 0]
private def c429_k : List Nat := []
private def c430_f : List Nat := [0]
private def c430_k : List Nat := []
private def c431_f : List Nat := [1920, 256, 0, 1537, 0, 0, 0, 0, 0]
private def c431_k : List Nat := [
    0x5185c1949c8c8, 0x6245143d414d4888, 0x5182b8169c8c8, 0x8e125b0028b650]
private def c432_f : List Nat := [10752, 2, 0, 1, 0, 0]
private def c432_k : List Nat := [
    0xec115251680, 0x168910254698]
private def c433_f : List Nat := [3584, 1, 0, 0, 0]
private def c433_k : List Nat := [
    0xe86a829c888]
private def c434_f : List Nat := [2560, 1, 0, 1, 0]
private def c434_k : List Nat := [
    0x125160293688, 0x4345620649510]
private def c435_f : List Nat := [3584, 0, 0, 0]
private def c435_k : List Nat := []
private def c436_f : List Nat := [1024, 0]
private def c436_k : List Nat := []
private def c437_f : List Nat := [1, 0]
private def c437_k : List Nat := []
private def c438_f : List Nat := [0]
private def c438_k : List Nat := []
private def c439_f : List Nat := [0]
private def c439_k : List Nat := []
private def c440_f : List Nat := [0]
private def c440_k : List Nat := []
private def c441_f : List Nat := [0]
private def c441_k : List Nat := []
private def c442_f : List Nat := [0]
private def c442_k : List Nat := []
private def c443_f : List Nat := [30724, 0, 1536, 0, 0, 0, 0, 0]
private def c443_k : List Nat := [
    0x5806b412d38d0, 0xce112b40299858]
private def c444_f : List Nat := [0]
private def c444_k : List Nat := []
private def c445_f : List Nat := [0]
private def c445_k : List Nat := []
private def c446_f : List Nat := [65152, 8, 0, 2, 0, 2, 1, 3, 0, 0, 1, 0, 1, 0, 0, 0]
private def c446_k : List Nat := [
    0x1ac160291658, 0x11d0e9293880, 0x12d0a0311658, 0x4110311658, 0x2501d293888,
    0x10502b293888, 0x164a20291698, 0x634482044a658]
private def c447_f : List Nat := [192, 0, 0]
private def c447_k : List Nat := []
private def c448_f : List Nat := [1, 0]
private def c448_k : List Nat := []
private def c449_f : List Nat := [3584, 1, 0, 0, 0]
private def c449_k : List Nat := [
    0x16089829ca88]
private def c450_f : List Nat := [11776, 1, 0, 1, 0, 1, 0, 0]
private def c450_k : List Nat := [
    0xe50e8293888, 0xe4b00295688, 0x5304940659450]
private def c451_f : List Nat := [5632, 0, 0, 0]
private def c451_k : List Nat := []
private def c452_f : List Nat := [1024, 0]
private def c452_k : List Nat := []
private def c453_f : List Nat := [1, 0]
private def c453_k : List Nat := []
private def c454_f : List Nat := [0]
private def c454_k : List Nat := []
private def c455_f : List Nat := [0]
private def c455_k : List Nat := []
private def c456_f : List Nat := [3584, 0, 0, 0]
private def c456_k : List Nat := []
private def c457_f : List Nat := [3, 0, 0]
private def c457_k : List Nat := []
private def c458_f : List Nat := [0]
private def c458_k : List Nat := []
private def c459_f : List Nat := [0]
private def c459_k : List Nat := []
private def c460_f : List Nat := [0]
private def c460_k : List Nat := []
private def c461_f : List Nat := [0]
private def c461_k : List Nat := []
private def c462_f : List Nat := [0]
private def c462_k : List Nat := []
private def c463_f : List Nat := [0]
private def c463_k : List Nat := []
private def c464_f : List Nat := [0]
private def c464_k : List Nat := []
private def c465_f : List Nat := [88, 1, 0, 2, 0, 0]
private def c465_k : List Nat := [
    0x4881653500, 0x381a254740]
private def c466_f : List Nat := [424, 1, 0, 0, 0, 0]
private def c466_k : List Nat := [
    0x34c42544c0]
private def c467_f : List Nat := [360, 7, 1, 0, 0, 0, 0, 0]
private def c467_k : List Nat := [
    0x380a664440, 0x5a84b500, 0x2683849500, 0x48116544c0]
private def c468_f : List Nat := [7, 1, 0, 1, 0, 0]
private def c468_k : List Nat := [
    0x48106544c8, 0x40da054ac8]
private def c469_f : List Nat := [1, 1, 0]
private def c469_k : List Nat := [
    0x6963462640]
private def c470_f : List Nat := [1, 1, 0]
private def c470_k : List Nat := [
    0x18d04b88c680]
private def c471_f : List Nat := [3, 0, 0]
private def c471_k : List Nat := []
private def c472_f : List Nat := [0]
private def c472_k : List Nat := []
private def c473_f : List Nat := [0]
private def c473_k : List Nat := []
private def c474_f : List Nat := [1, 0]
private def c474_k : List Nat := []
private def c475_f : List Nat := [1, 0]
private def c475_k : List Nat := []
private def c476_f : List Nat := [1, 0]
private def c476_k : List Nat := []
private def c477_f : List Nat := [248, 3, 0, 0, 0, 0, 0, 0]
private def c477_k : List Nat := [
    0x42c445a2c0, 0x305c44a8c0]
private def c478_f : List Nat := [184, 1, 0, 0, 0, 0]
private def c478_k : List Nat := [
    0x4702651300]
private def c479_f : List Nat := [1, 1, 0]
private def c479_k : List Nat := [
    0x5960453708]
private def c480_f : List Nat := [3, 1, 0, 0]
private def c480_k : List Nat := [
    0x411a05a8c8]
private def c481_f : List Nat := [1, 0]
private def c481_k : List Nat := []
private def c482_f : List Nat := [2, 0]
private def c482_k : List Nat := []
private def c483_f : List Nat := [0]
private def c483_k : List Nat := []
private def c484_f : List Nat := [216, 1, 0, 0, 0, 0]
private def c484_k : List Nat := [
    0x38c444a2c0]
private def c485_f : List Nat := [248, 3, 0, 0, 0, 0, 0, 0]
private def c485_k : List Nat := [
    0x4303459500, 0x482344b440]
private def c486_f : List Nat := [3, 1, 0, 0]
private def c486_k : List Nat := [
    0x40ea05a8c8]
private def c487_f : List Nat := [1, 1, 0]
private def c487_k : List Nat := [
    0x918453748]
private def c488_f : List Nat := [3, 0, 0]
private def c488_k : List Nat := []
private def c489_f : List Nat := [0]
private def c489_k : List Nat := []
private def c490_f : List Nat := [0]
private def c490_k : List Nat := []
private def c491_f : List Nat := [18, 0, 0]
private def c491_k : List Nat := []
private def c492_f : List Nat := [26, 1, 0, 0, 0]
private def c492_k : List Nat := [
    0x410a65c440]
private def c493_f : List Nat := [26, 1, 0, 0, 0]
private def c493_k : List Nat := [
    0x4a82659300]
private def c494_f : List Nat := [13, 1, 0, 0, 0]
private def c494_k : List Nat := [
    0x958453708]
private def c495_f : List Nat := [13, 1, 0, 0, 0]
private def c495_k : List Nat := [
    0x40e0453708]
private def c496_f : List Nat := [3, 0, 0]
private def c496_k : List Nat := []
private def c497_f : List Nat := [3, 0, 0]
private def c497_k : List Nat := []
private def c498_f : List Nat := [0]
private def c498_k : List Nat := []
private def c499_f : List Nat := [0]
private def c499_k : List Nat := []
private def c500_f : List Nat := [0]
private def c500_k : List Nat := []
private def c501_f : List Nat := [0]
private def c501_k : List Nat := []
private def c502_f : List Nat := [26, 3, 1, 0, 0, 0]
private def c502_k : List Nat := [
    0x382264c440, 0x93849700, 0x350264c840]
private def c503_f : List Nat := [5, 3, 0, 0, 0]
private def c503_k : List Nat := [
    0x913054688, 0x95a053708]
private def c504_f : List Nat := [7, 1, 0, 0, 0]
private def c504_k : List Nat := [
    0x44206528c8]
private def c505_f : List Nat := [7, 1, 0, 0, 0]
private def c505_k : List Nat := [
    0x18d0cb509500]
private def c506_f : List Nat := [0]
private def c506_k : List Nat := []
private def c507_f : List Nat := [0]
private def c507_k : List Nat := []
private def c508_f : List Nat := [0]
private def c508_k : List Nat := []
private def c509_f : List Nat := [22, 1, 0, 0, 0]
private def c509_k : List Nat := [
    0x29016544c0]
private def c510_f : List Nat := [7, 1, 0, 0, 0]
private def c510_k : List Nat := [
    0x41206524c8]
private def c511_f : List Nat := [15, 3, 0, 0, 1, 0, 0, 0]
private def c511_k : List Nat := [
    0x3940652508, 0x91a053748, 0x5958652508]
private def c512_f : List Nat := [7, 1, 0, 0, 0]
private def c512_k : List Nat := [
    0x8e0652508]
private def c513_f : List Nat := [7, 1, 0, 0, 0]
private def c513_k : List Nat := [
    0x18d05a709500]
private def c514_f : List Nat := [3, 0, 0]
private def c514_k : List Nat := []
private def c515_f : List Nat := [0]
private def c515_k : List Nat := []
private def c516_f : List Nat := [0]
private def c516_k : List Nat := []
private def c517_f : List Nat := [0]
private def c517_k : List Nat := []
private def c518_f : List Nat := [0]
private def c518_k : List Nat := []
private def c519_f : List Nat := [3, 0, 0]
private def c519_k : List Nat := []
private def c520_f : List Nat := [1, 0]
private def c520_k : List Nat := []
private def c521_f : List Nat := [1, 0]
private def c521_k : List Nat := []
private def c522_f : List Nat := [1, 0]
private def c522_k : List Nat := []
private def c523_f : List Nat := [0]
private def c523_k : List Nat := []
private def c524_f : List Nat := [1, 0]
private def c524_k : List Nat := []
private def c525_f : List Nat := [1, 0]
private def c525_k : List Nat := []
private def c526_f : List Nat := [1, 0]
private def c526_k : List Nat := []
private def c527_f : List Nat := [0]
private def c527_k : List Nat := []
private def c528_f : List Nat := [1, 0]
private def c528_k : List Nat := []
private def c529_f : List Nat := [0]
private def c529_k : List Nat := []
private def c530_f : List Nat := [1, 0]
private def c530_k : List Nat := []
private def c531_f : List Nat := [0]
private def c531_k : List Nat := []
private def c532_f : List Nat := [0]
private def c532_k : List Nat := []
private def c533_f : List Nat := [0]
private def c533_k : List Nat := []
private def c534_f : List Nat := [0]
private def c534_k : List Nat := []
private def c535_f : List Nat := [18, 0, 0]
private def c535_k : List Nat := []
private def c536_f : List Nat := [1, 0]
private def c536_k : List Nat := []
private def c537_f : List Nat := [13, 1, 0, 0, 0]
private def c537_k : List Nat := [
    0x720453748]
private def c538_f : List Nat := [1, 0]
private def c538_k : List Nat := []
private def c539_f : List Nat := [0]
private def c539_k : List Nat := []
private def c540_f : List Nat := [0]
private def c540_k : List Nat := []
private def c541_f : List Nat := [0]
private def c541_k : List Nat := []
private def c542_f : List Nat := [1, 0]
private def c542_k : List Nat := []
private def c543_f : List Nat := [1, 0]
private def c543_k : List Nat := []
private def c544_f : List Nat := [3, 0, 0]
private def c544_k : List Nat := []
private def c545_f : List Nat := [1, 0]
private def c545_k : List Nat := []
private def c546_f : List Nat := [1, 0]
private def c546_k : List Nat := []
private def c547_f : List Nat := [0]
private def c547_k : List Nat := []
private def c548_f : List Nat := [1, 0]
private def c548_k : List Nat := []
private def c549_f : List Nat := [0]
private def c549_k : List Nat := []
private def c550_f : List Nat := [0]
private def c550_k : List Nat := []
private def c551_f : List Nat := [0]
private def c551_k : List Nat := []
private def c552_f : List Nat := [0]
private def c552_k : List Nat := []
private def c553_f : List Nat := [0]
private def c553_k : List Nat := []
private def c554_f : List Nat := [0]
private def c554_k : List Nat := []
private def c555_f : List Nat := [0]
private def c555_k : List Nat := []
private def c556_f : List Nat := [0]
private def c556_k : List Nat := []
private def c557_f : List Nat := [1, 0]
private def c557_k : List Nat := []
private def c558_f : List Nat := [0]
private def c558_k : List Nat := []
private def c559_f : List Nat := [0]
private def c559_k : List Nat := []
private def c560_f : List Nat := [0]
private def c560_k : List Nat := []
private def c561_f : List Nat := [9, 1, 0, 0]
private def c561_k : List Nat := [
    0x50a0653888]
private def c562_f : List Nat := [1, 0]
private def c562_k : List Nat := []
private def c563_f : List Nat := [1, 0]
private def c563_k : List Nat := []
private def c564_f : List Nat := [1, 0]
private def c564_k : List Nat := []
private def c565_f : List Nat := [0]
private def c565_k : List Nat := []
private def c566_f : List Nat := [0]
private def c566_k : List Nat := []
private def c567_f : List Nat := [9, 0, 0]
private def c567_k : List Nat := []
private def c568_f : List Nat := [1, 0]
private def c568_k : List Nat := []
private def c569_f : List Nat := [1, 0]
private def c569_k : List Nat := []
private def c570_f : List Nat := [0]
private def c570_k : List Nat := []
private def c571_f : List Nat := [0]
private def c571_k : List Nat := []
private def c572_f : List Nat := [0]
private def c572_k : List Nat := []
private def c573_f : List Nat := [0]
private def c573_k : List Nat := []
private def c574_f : List Nat := [1, 1, 0]
private def c574_k : List Nat := [
    0x95a053708]
private def c575_f : List Nat := [1, 0]
private def c575_k : List Nat := []
private def c576_f : List Nat := [1, 0]
private def c576_k : List Nat := []
private def c577_f : List Nat := [0]
private def c577_k : List Nat := []
private def c578_f : List Nat := [5, 1, 0, 0]
private def c578_k : List Nat := [
    0x3120652508]
private def c579_f : List Nat := [1, 1, 0]
private def c579_k : List Nat := [
    0x5620652508]
private def c580_f : List Nat := [1, 1, 0]
private def c580_k : List Nat := [
    0x18d0d2709840]
private def c581_f : List Nat := [1, 0]
private def c581_k : List Nat := []
private def c582_f : List Nat := [0]
private def c582_k : List Nat := []
private def c583_f : List Nat := [5, 0, 0]
private def c583_k : List Nat := []
private def c584_f : List Nat := [3, 0, 0]
private def c584_k : List Nat := []
private def c585_f : List Nat := [3, 0, 0]
private def c585_k : List Nat := []
private def c586_f : List Nat := [1, 0]
private def c586_k : List Nat := []
private def c587_f : List Nat := [0]
private def c587_k : List Nat := []
private def c588_f : List Nat := [0]
private def c588_k : List Nat := []
private def c589_f : List Nat := [1, 0]
private def c589_k : List Nat := []
private def c590_f : List Nat := [1, 0]
private def c590_k : List Nat := []
private def c591_f : List Nat := [0]
private def c591_k : List Nat := []
private def c592_f : List Nat := [0]
private def c592_k : List Nat := []
private def c593_f : List Nat := [1, 0]
private def c593_k : List Nat := []
private def c594_f : List Nat := [0]
private def c594_k : List Nat := []
private def c595_f : List Nat := [0]
private def c595_k : List Nat := []
private def c596_f : List Nat := [1, 0]
private def c596_k : List Nat := []
private def c597_f : List Nat := [0]
private def c597_k : List Nat := []
private def c598_f : List Nat := [0]
private def c598_k : List Nat := []
private def c599_f : List Nat := [0]
private def c599_k : List Nat := []
private def c600_f : List Nat := [0]
private def c600_k : List Nat := []
private def c601_f : List Nat := [0]
private def c601_k : List Nat := []
private def c602_f : List Nat := [0]
private def c602_k : List Nat := []
private def c603_f : List Nat := [0]
private def c603_k : List Nat := []
private def c604_f : List Nat := [0]
private def c604_k : List Nat := []
private def c605_f : List Nat := [0]
private def c605_k : List Nat := []
private def c606_f : List Nat := [0]
private def c606_k : List Nat := []
private def c607_f : List Nat := [0]
private def c607_k : List Nat := []
private def c608_f : List Nat := [0]
private def c608_k : List Nat := []
private def c609_f : List Nat := [3, 0, 0]
private def c609_k : List Nat := []
private def c610_f : List Nat := [3, 0, 0]
private def c610_k : List Nat := []
private def c611_f : List Nat := [0]
private def c611_k : List Nat := []
private def c612_f : List Nat := [3, 0, 0]
private def c612_k : List Nat := []
private def c613_f : List Nat := [0]
private def c613_k : List Nat := []
private def c614_f : List Nat := [0]
private def c614_k : List Nat := []
private def c615_f : List Nat := [0]
private def c615_k : List Nat := []
private def c616_f : List Nat := [0]
private def c616_k : List Nat := []
private def c617_f : List Nat := [0]
private def c617_k : List Nat := []
private def c618_f : List Nat := [0]
private def c618_k : List Nat := []
private def c619_f : List Nat := [0]
private def c619_k : List Nat := []
private def c620_f : List Nat := [0]
private def c620_k : List Nat := []
private def c621_f : List Nat := [0]
private def c621_k : List Nat := []
private def c622_f : List Nat := [0]
private def c622_k : List Nat := []
private def c623_f : List Nat := [0]
private def c623_k : List Nat := []
private def c624_f : List Nat := [0]
private def c624_k : List Nat := []

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem shardChk0 :
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1057] c001_f c001_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 548] c062_f c062_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 577] c034_f c034_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 545] c052_f c052_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 518] c089_f c089_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 545] c080_f c080_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 532] c110_f c110_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 276] c112_f c112_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 545] c189_f c189_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 545, 276] c198_f c198_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 548] c006_f c006_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 524] c181_f c181_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 292] c090_f c090_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 530] c008_f c008_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 522] c010_f c010_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 273] c282_f c282_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 517] c140_f c140_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 577] c381_f c381_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 577, 290] c387_f c387_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 1027] c021_f c021_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 273] c114_f c114_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 268] c283_f c283_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 521] c222_f c222_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 273] c402_f c402_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 529] c083_f c083_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 265] c284_f c284_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 522] c182_f c182_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 273] c422_f c422_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 273] c394_f c394_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 262] c295_f c295_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 262] c227_f c227_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 262] c144_f c144_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 518] c055_f c055_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 518] c069_f c069_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 518] c263_f c263_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 266] c142_f c142_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 262] c155_f c155_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 518] c037_f c037_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 146] c467_f c467_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 261] c156_f c156_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 274, 137] c502_f c502_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 1029, 529] c443_f c443_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 261] c096_f c096_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 261] c116_f c116_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 261] c214_f c214_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 521, 261] c353_f c353_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 162] c465_f c465_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 274, 134] c503_f c503_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 515] c024_f c024_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 37] c133_f c133_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 67] c287_f c287_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 521, 67] c354_f c354_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 259] c297_f c297_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 35] c470_f c470_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 261] c228_f c228_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 148] c466_f c466_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 290, 134] c479_f c479_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 138] c492_f c492_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 137] c509_f c509_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 265, 131] c579_f c579_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 14] c017_f c017_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 11] c019_f c019_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1030, 517] c029_f c029_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 67, 14] c033_f c033_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 22] c047_f c047_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 13] c059_f c059_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 13] c075_f c075_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 515] c085_f c085_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 21] c100_f c100_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 548, 21] c108_f c108_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 19] c120_f c120_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 13] c136_f c136_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 21] c148_f c148_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 7] c152_f c152_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 11] c162_f c162_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 518, 37] c166_f c166_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 517, 22] c170_f c170_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 515, 21] c174_f c174_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 22, 11] c178_f c178_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 14] c186_f c186_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 515] c194_f c194_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 545, 22] c202_f c202_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 14] c218_f c218_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 37] c230_f c230_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 11] c234_f c234_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 13] c244_f c244_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 518, 259] c248_f c248_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 517, 259] c252_f c252_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 515, 22] c256_f c256_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 22, 13] c260_f c260_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 67] c265_f c265_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 518] c277_f c277_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 13] c281_f c281_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 37] c299_f c299_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 7] c303_f c303_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 524, 37] c308_f c308_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 522, 67] c313_f c313_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 14] c323_f c323_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 518, 67] c327_f c327_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 518, 11] c331_f c331_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 517, 14] c335_f c335_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 515, 13] c339_f c339_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 37, 19] c343_f c343_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 19, 13] c347_f c347_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 521, 22] c355_f c355_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 518, 13] c359_f c359_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 517, 14] c363_f c363_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 67, 14] c367_f c367_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1030, 517, 67] c371_f c371_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1030, 21, 11] c375_f c375_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 67, 37, 22] c379_f c379_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 577, 262] c388_f c388_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 22] c397_f c397_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 37] c405_f c405_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 545, 261] c411_f c411_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 518, 261] c415_f c415_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 262] c423_f c423_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 532, 268] c427_f c427_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 261] c436_f c436_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 518, 261] c440_f c440_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 1029, 22] c445_f c445_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 530, 261] c452_f c452_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 529, 262] c456_f c456_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 518, 37] c460_f c460_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 22, 13] c464_f c464_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 262, 133] c474_f c474_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 290, 21] c482_f c482_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 289, 7] c490_f c490_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 14] c498_f c498_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 274, 14] c506_f c506_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 14] c515_f c515_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 262, 133] c519_f c519_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 262, 19] c523_f c523_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 261, 19] c527_f c527_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 35, 21] c531_f c531_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 273, 137] c535_f c535_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 273, 13] c540_f c540_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 261, 131] c544_f c544_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 38, 21] c548_f c548_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 518, 261, 35] c552_f c552_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 38, 21, 11] c556_f c556_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 268, 7] c560_f c560_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 266, 13] c565_f c565_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 262, 67] c569_f c569_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 67, 14] c573_f c573_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 265, 21] c581_f c581_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 262, 67] c585_f c585_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 261, 131] c589_f c589_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 259, 21] c593_f c593_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 67, 14] c597_f c597_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 518, 261, 131] c601_f c601_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 518, 67, 21] c605_f c605_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 529, 262, 133] c609_f c609_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 529, 67, 14] c613_f c613_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 518, 67, 37] c617_f c617_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 517, 67, 22] c621_f c621_k = true) := by
  have hc001 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1057] c001_f c001_k = true := by decide +kernel
  have hc062 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 548] c062_f c062_k = true := by decide +kernel
  have hc034 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 577] c034_f c034_k = true := by decide +kernel
  have hc052 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 545] c052_f c052_k = true := by decide +kernel
  have hc089 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 518] c089_f c089_k = true := by decide +kernel
  have hc080 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 545] c080_f c080_k = true := by decide +kernel
  have hc110 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 532] c110_f c110_k = true := by decide +kernel
  have hc112 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 276] c112_f c112_k = true := by decide +kernel
  have hc189 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 545] c189_f c189_k = true := by decide +kernel
  have hc198 : checkPrefix [3968, 120, 2116, 2082, 1089, 545, 276] c198_f c198_k = true := by decide +kernel
  have hc006 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 548] c006_f c006_k = true := by decide +kernel
  have hc181 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 524] c181_f c181_k = true := by decide +kernel
  have hc090 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 292] c090_f c090_k = true := by decide +kernel
  have hc008 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 530] c008_f c008_k = true := by decide +kernel
  have hc010 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 522] c010_f c010_k = true := by decide +kernel
  have hc282 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 273] c282_f c282_k = true := by decide +kernel
  have hc140 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 517] c140_f c140_k = true := by decide +kernel
  have hc381 : checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 577] c381_f c381_k = true := by decide +kernel
  have hc387 : checkPrefix [3968, 120, 2116, 2051, 1090, 577, 290] c387_f c387_k = true := by decide +kernel
  have hc021 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 1027] c021_f c021_k = true := by decide +kernel
  have hc114 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 273] c114_f c114_k = true := by decide +kernel
  have hc283 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 268] c283_f c283_k = true := by decide +kernel
  have hc222 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 521] c222_f c222_k = true := by decide +kernel
  have hc402 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 273] c402_f c402_k = true := by decide +kernel
  have hc083 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 529] c083_f c083_k = true := by decide +kernel
  have hc284 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 265] c284_f c284_k = true := by decide +kernel
  have hc182 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 522] c182_f c182_k = true := by decide +kernel
  have hc422 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 273] c422_f c422_k = true := by decide +kernel
  have hc394 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 273] c394_f c394_k = true := by decide +kernel
  have hc295 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 262] c295_f c295_k = true := by decide +kernel
  have hc227 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 262] c227_f c227_k = true := by decide +kernel
  have hc144 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 262] c144_f c144_k = true := by decide +kernel
  have hc055 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 518] c055_f c055_k = true := by decide +kernel
  have hc069 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 518] c069_f c069_k = true := by decide +kernel
  have hc263 : checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 518] c263_f c263_k = true := by decide +kernel
  have hc142 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 266] c142_f c142_k = true := by decide +kernel
  have hc155 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 262] c155_f c155_k = true := by decide +kernel
  have hc037 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 518] c037_f c037_k = true := by decide +kernel
  have hc467 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 146] c467_f c467_k = true := by decide +kernel
  have hc156 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 261] c156_f c156_k = true := by decide +kernel
  have hc502 : checkPrefix [3968, 120, 2116, 1090, 548, 274, 137] c502_f c502_k = true := by decide +kernel
  have hc443 : checkPrefix [3968, 120, 2116, 2051, 1058, 1029, 529] c443_f c443_k = true := by decide +kernel
  have hc096 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 261] c096_f c096_k = true := by decide +kernel
  have hc116 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 261] c116_f c116_k = true := by decide +kernel
  have hc214 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 261] c214_f c214_k = true := by decide +kernel
  have hc353 : checkPrefix [3968, 120, 2116, 2082, 1041, 521, 261] c353_f c353_k = true := by decide +kernel
  have hc465 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 162] c465_f c465_k = true := by decide +kernel
  have hc503 : checkPrefix [3968, 120, 2116, 1090, 548, 274, 134] c503_f c503_k = true := by decide +kernel
  have hc024 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 515] c024_f c024_k = true := by decide +kernel
  have hc133 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 37] c133_f c133_k = true := by decide +kernel
  have hc287 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 67] c287_f c287_k = true := by decide +kernel
  have hc354 : checkPrefix [3968, 120, 2116, 2082, 1041, 521, 67] c354_f c354_k = true := by decide +kernel
  have hc297 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 259] c297_f c297_k = true := by decide +kernel
  have hc470 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 35] c470_f c470_k = true := by decide +kernel
  have hc228 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 261] c228_f c228_k = true := by decide +kernel
  have hc466 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 148] c466_f c466_k = true := by decide +kernel
  have hc479 : checkPrefix [3968, 120, 2116, 1090, 548, 290, 134] c479_f c479_k = true := by decide +kernel
  have hc492 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 138] c492_f c492_k = true := by decide +kernel
  have hc509 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 137] c509_f c509_k = true := by decide +kernel
  have hc579 : checkPrefix [3968, 120, 2116, 1060, 530, 265, 131] c579_f c579_k = true := by decide +kernel
  have hc017 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 14] c017_f c017_k = true := by decide +kernel
  have hc019 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 11] c019_f c019_k = true := by decide +kernel
  have hc029 : checkPrefix [3968, 120, 2116, 2082, 2065, 1030, 517] c029_f c029_k = true := by decide +kernel
  have hc033 : checkPrefix [3968, 120, 2116, 2082, 2065, 67, 14] c033_f c033_k = true := by decide +kernel
  have hc047 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 22] c047_f c047_k = true := by decide +kernel
  have hc059 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 13] c059_f c059_k = true := by decide +kernel
  have hc075 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 13] c075_f c075_k = true := by decide +kernel
  have hc085 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 515] c085_f c085_k = true := by decide +kernel
  have hc100 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 21] c100_f c100_k = true := by decide +kernel
  have hc108 : checkPrefix [3968, 120, 2116, 2082, 1090, 548, 21] c108_f c108_k = true := by decide +kernel
  have hc120 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 19] c120_f c120_k = true := by decide +kernel
  have hc136 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 13] c136_f c136_k = true := by decide +kernel
  have hc148 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 21] c148_f c148_k = true := by decide +kernel
  have hc152 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 7] c152_f c152_k = true := by decide +kernel
  have hc162 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 11] c162_f c162_k = true := by decide +kernel
  have hc166 : checkPrefix [3968, 120, 2116, 2082, 1090, 518, 37] c166_f c166_k = true := by decide +kernel
  have hc170 : checkPrefix [3968, 120, 2116, 2082, 1090, 517, 22] c170_f c170_k = true := by decide +kernel
  have hc174 : checkPrefix [3968, 120, 2116, 2082, 1090, 515, 21] c174_f c174_k = true := by decide +kernel
  have hc178 : checkPrefix [3968, 120, 2116, 2082, 1090, 22, 11] c178_f c178_k = true := by decide +kernel
  have hc186 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 14] c186_f c186_k = true := by decide +kernel
  have hc194 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 515] c194_f c194_k = true := by decide +kernel
  have hc202 : checkPrefix [3968, 120, 2116, 2082, 1089, 545, 22] c202_f c202_k = true := by decide +kernel
  have hc218 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 14] c218_f c218_k = true := by decide +kernel
  have hc230 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 37] c230_f c230_k = true := by decide +kernel
  have hc234 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 11] c234_f c234_k = true := by decide +kernel
  have hc244 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 13] c244_f c244_k = true := by decide +kernel
  have hc248 : checkPrefix [3968, 120, 2116, 2082, 1089, 518, 259] c248_f c248_k = true := by decide +kernel
  have hc252 : checkPrefix [3968, 120, 2116, 2082, 1089, 517, 259] c252_f c252_k = true := by decide +kernel
  have hc256 : checkPrefix [3968, 120, 2116, 2082, 1089, 515, 22] c256_f c256_k = true := by decide +kernel
  have hc260 : checkPrefix [3968, 120, 2116, 2082, 1089, 22, 13] c260_f c260_k = true := by decide +kernel
  have hc265 : checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 67] c265_f c265_k = true := by decide +kernel
  have hc277 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 518] c277_f c277_k = true := by decide +kernel
  have hc281 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 13] c281_f c281_k = true := by decide +kernel
  have hc299 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 37] c299_f c299_k = true := by decide +kernel
  have hc303 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 7] c303_f c303_k = true := by decide +kernel
  have hc308 : checkPrefix [3968, 120, 2116, 2082, 1044, 524, 37] c308_f c308_k = true := by decide +kernel
  have hc313 : checkPrefix [3968, 120, 2116, 2082, 1044, 522, 67] c313_f c313_k = true := by decide +kernel
  have hc323 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 14] c323_f c323_k = true := by decide +kernel
  have hc327 : checkPrefix [3968, 120, 2116, 2082, 1044, 518, 67] c327_f c327_k = true := by decide +kernel
  have hc331 : checkPrefix [3968, 120, 2116, 2082, 1044, 518, 11] c331_f c331_k = true := by decide +kernel
  have hc335 : checkPrefix [3968, 120, 2116, 2082, 1044, 517, 14] c335_f c335_k = true := by decide +kernel
  have hc339 : checkPrefix [3968, 120, 2116, 2082, 1044, 515, 13] c339_f c339_k = true := by decide +kernel
  have hc343 : checkPrefix [3968, 120, 2116, 2082, 1044, 37, 19] c343_f c343_k = true := by decide +kernel
  have hc347 : checkPrefix [3968, 120, 2116, 2082, 1044, 19, 13] c347_f c347_k = true := by decide +kernel
  have hc355 : checkPrefix [3968, 120, 2116, 2082, 1041, 521, 22] c355_f c355_k = true := by decide +kernel
  have hc359 : checkPrefix [3968, 120, 2116, 2082, 1041, 518, 13] c359_f c359_k = true := by decide +kernel
  have hc363 : checkPrefix [3968, 120, 2116, 2082, 1041, 517, 14] c363_f c363_k = true := by decide +kernel
  have hc367 : checkPrefix [3968, 120, 2116, 2082, 1041, 67, 14] c367_f c367_k = true := by decide +kernel
  have hc371 : checkPrefix [3968, 120, 2116, 2082, 1030, 517, 67] c371_f c371_k = true := by decide +kernel
  have hc375 : checkPrefix [3968, 120, 2116, 2082, 1030, 21, 11] c375_f c375_k = true := by decide +kernel
  have hc379 : checkPrefix [3968, 120, 2116, 2082, 67, 37, 22] c379_f c379_k = true := by decide +kernel
  have hc388 : checkPrefix [3968, 120, 2116, 2051, 1090, 577, 262] c388_f c388_k = true := by decide +kernel
  have hc397 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 22] c397_f c397_k = true := by decide +kernel
  have hc405 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 37] c405_f c405_k = true := by decide +kernel
  have hc411 : checkPrefix [3968, 120, 2116, 2051, 1090, 545, 261] c411_f c411_k = true := by decide +kernel
  have hc415 : checkPrefix [3968, 120, 2116, 2051, 1090, 518, 261] c415_f c415_k = true := by decide +kernel
  have hc423 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 262] c423_f c423_k = true := by decide +kernel
  have hc427 : checkPrefix [3968, 120, 2116, 2051, 1060, 532, 268] c427_f c427_k = true := by decide +kernel
  have hc436 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 261] c436_f c436_k = true := by decide +kernel
  have hc440 : checkPrefix [3968, 120, 2116, 2051, 1060, 518, 261] c440_f c440_k = true := by decide +kernel
  have hc445 : checkPrefix [3968, 120, 2116, 2051, 1058, 1029, 22] c445_f c445_k = true := by decide +kernel
  have hc452 : checkPrefix [3968, 120, 2116, 2051, 1058, 530, 261] c452_f c452_k = true := by decide +kernel
  have hc456 : checkPrefix [3968, 120, 2116, 2051, 1058, 529, 262] c456_f c456_k = true := by decide +kernel
  have hc460 : checkPrefix [3968, 120, 2116, 2051, 1058, 518, 37] c460_f c460_k = true := by decide +kernel
  have hc464 : checkPrefix [3968, 120, 2116, 2051, 1058, 22, 13] c464_f c464_k = true := by decide +kernel
  have hc474 : checkPrefix [3968, 120, 2116, 1090, 577, 262, 133] c474_f c474_k = true := by decide +kernel
  have hc482 : checkPrefix [3968, 120, 2116, 1090, 548, 290, 21] c482_f c482_k = true := by decide +kernel
  have hc490 : checkPrefix [3968, 120, 2116, 1090, 548, 289, 7] c490_f c490_k = true := by decide +kernel
  have hc498 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 14] c498_f c498_k = true := by decide +kernel
  have hc506 : checkPrefix [3968, 120, 2116, 1090, 548, 274, 14] c506_f c506_k = true := by decide +kernel
  have hc515 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 14] c515_f c515_k = true := by decide +kernel
  have hc519 : checkPrefix [3968, 120, 2116, 1090, 548, 262, 133] c519_f c519_k = true := by decide +kernel
  have hc523 : checkPrefix [3968, 120, 2116, 1090, 548, 262, 19] c523_f c523_k = true := by decide +kernel
  have hc527 : checkPrefix [3968, 120, 2116, 1090, 548, 261, 19] c527_f c527_k = true := by decide +kernel
  have hc531 : checkPrefix [3968, 120, 2116, 1090, 548, 35, 21] c531_f c531_k = true := by decide +kernel
  have hc535 : checkPrefix [3968, 120, 2116, 1090, 545, 273, 137] c535_f c535_k = true := by decide +kernel
  have hc540 : checkPrefix [3968, 120, 2116, 1090, 545, 273, 13] c540_f c540_k = true := by decide +kernel
  have hc544 : checkPrefix [3968, 120, 2116, 1090, 545, 261, 131] c544_f c544_k = true := by decide +kernel
  have hc548 : checkPrefix [3968, 120, 2116, 1090, 545, 38, 21] c548_f c548_k = true := by decide +kernel
  have hc552 : checkPrefix [3968, 120, 2116, 1090, 518, 261, 35] c552_f c552_k = true := by decide +kernel
  have hc556 : checkPrefix [3968, 120, 2116, 1090, 38, 21, 11] c556_f c556_k = true := by decide +kernel
  have hc560 : checkPrefix [3968, 120, 2116, 1060, 532, 268, 7] c560_f c560_k = true := by decide +kernel
  have hc565 : checkPrefix [3968, 120, 2116, 1060, 532, 266, 13] c565_f c565_k = true := by decide +kernel
  have hc569 : checkPrefix [3968, 120, 2116, 1060, 532, 262, 67] c569_f c569_k = true := by decide +kernel
  have hc573 : checkPrefix [3968, 120, 2116, 1060, 532, 67, 14] c573_f c573_k = true := by decide +kernel
  have hc581 : checkPrefix [3968, 120, 2116, 1060, 530, 265, 21] c581_f c581_k = true := by decide +kernel
  have hc585 : checkPrefix [3968, 120, 2116, 1060, 530, 262, 67] c585_f c585_k = true := by decide +kernel
  have hc589 : checkPrefix [3968, 120, 2116, 1060, 530, 261, 131] c589_f c589_k = true := by decide +kernel
  have hc593 : checkPrefix [3968, 120, 2116, 1060, 530, 259, 21] c593_f c593_k = true := by decide +kernel
  have hc597 : checkPrefix [3968, 120, 2116, 1060, 530, 67, 14] c597_f c597_k = true := by decide +kernel
  have hc601 : checkPrefix [3968, 120, 2116, 1060, 518, 261, 131] c601_f c601_k = true := by decide +kernel
  have hc605 : checkPrefix [3968, 120, 2116, 1060, 518, 67, 21] c605_f c605_k = true := by decide +kernel
  have hc609 : checkPrefix [3968, 120, 2116, 1058, 529, 262, 133] c609_f c609_k = true := by decide +kernel
  have hc613 : checkPrefix [3968, 120, 2116, 1058, 529, 67, 14] c613_f c613_k = true := by decide +kernel
  have hc617 : checkPrefix [3968, 120, 2116, 1058, 518, 67, 37] c617_f c617_k = true := by decide +kernel
  have hc621 : checkPrefix [3968, 120, 2116, 1058, 517, 67, 22] c621_f c621_k = true := by decide +kernel
  exact ⟨hc001, hc062, hc034, hc052, hc089, hc080, hc110, hc112, hc189, hc198, hc006, hc181, hc090, hc008, hc010, hc282, hc140, hc381, hc387, hc021, hc114, hc283, hc222, hc402, hc083, hc284, hc182, hc422, hc394, hc295, hc227, hc144, hc055, hc069, hc263, hc142, hc155, hc037, hc467, hc156, hc502, hc443, hc096, hc116, hc214, hc353, hc465, hc503, hc024, hc133, hc287, hc354, hc297, hc470, hc228, hc466, hc479, hc492, hc509, hc579, hc017, hc019, hc029, hc033, hc047, hc059, hc075, hc085, hc100, hc108, hc120, hc136, hc148, hc152, hc162, hc166, hc170, hc174, hc178, hc186, hc194, hc202, hc218, hc230, hc234, hc244, hc248, hc252, hc256, hc260, hc265, hc277, hc281, hc299, hc303, hc308, hc313, hc323, hc327, hc331, hc335, hc339, hc343, hc347, hc355, hc359, hc363, hc367, hc371, hc375, hc379, hc388, hc397, hc405, hc411, hc415, hc423, hc427, hc436, hc440, hc445, hc452, hc456, hc460, hc464, hc474, hc482, hc490, hc498, hc506, hc515, hc519, hc523, hc527, hc531, hc535, hc540, hc544, hc548, hc552, hc556, hc560, hc565, hc569, hc573, hc581, hc585, hc589, hc593, hc597, hc601, hc605, hc609, hc613, hc617, hc621⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem shardChk1 :
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 577] c061_f c061_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 577] c050_f c050_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1060] c000_f c000_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 532] c043_f c043_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 532] c190_f c190_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 532] c081_f c081_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 548] c079_f c079_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 515] c207_f c207_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 518] c111_f c111_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 524] c066_f c066_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 522] c122_f c122_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 274] c125_f c125_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 530] c191_f c191_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 548] c382_f c382_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 522] c067_f c067_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 521] c206_f c206_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 517] c223_f c223_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 289] c391_f c391_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 521] c139_f c139_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 266] c211_f c211_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 265] c212_f c212_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 521] c054_f c054_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 524] c274_f c274_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 274] c421_f c421_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 266] c293_f c293_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 522] c275_f c275_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 518] c153_f c153_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 274] c401_f c401_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 521] c276_f c276_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 518] c183_f c183_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 276] c392_f c392_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 268] c127_f c127_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 265] c154_f c154_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 522, 262] c311_f c311_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 524, 262] c304_f c304_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 517] c431_f c431_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 515] c071_f c071_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 521] c348_f c348_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 545, 518] c408_f c408_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 261] c239_f c239_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 530, 265] c450_f c450_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 259] c146_f c146_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 548, 261] c106_f c106_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 545, 261] c201_f c201_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 521, 262] c352_f c352_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 273] c432_f c432_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 289, 146] c485_f c485_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 37] c026_f c026_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 67] c269_f c269_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 37] c098_f c098_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 37] c216_f c216_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 67] c320_f c320_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 259] c132_f c132_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 261] c145_f c145_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 35] c513_f c513_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 131] c469_f c469_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 290, 133] c480_f c480_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 137] c493_f c493_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 134] c510_f c510_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 289, 131] c487_f c487_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 273, 133] c537_f c537_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 7] c020_f c020_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1030, 67] c030_f c030_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 22] c039_f c039_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 21] c048_f c048_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 7] c060_f c060_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 11] c076_f c076_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 22] c086_f c086_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 19] c101_f c101_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 548, 7] c109_f c109_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 7] c121_f c121_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 11] c137_f c137_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 14] c149_f c149_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 22] c159_f c159_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 7] c163_f c163_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 518, 21] c167_f c167_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 517, 19] c171_f c171_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 37, 22] c175_f c175_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 21, 11] c179_f c179_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 13] c187_f c187_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 37] c195_f c195_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 545, 21] c203_f c203_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 13] c219_f c219_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 21] c231_f c231_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 7] c235_f c235_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 11] c245_f c245_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 518, 37] c249_f c249_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 517, 22] c253_f c253_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 515, 21] c257_f c257_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 22, 11] c261_f c261_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 7] c266_f c266_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 517] c278_f c278_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 14] c288_f c288_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 14] c300_f c300_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 524, 261] c305_f c305_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 524, 19] c309_f c309_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 522, 19] c314_f c314_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 7] c324_f c324_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 518, 37] c328_f c328_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 517, 259] c332_f c332_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 517, 11] c336_f c336_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 67, 37] c340_f c340_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 37, 14] c344_f c344_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 517] c349_f c349_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 521, 7] c356_f c356_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 517, 259] c360_f c360_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 517, 11] c364_f c364_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 67, 13] c368_f c368_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1030, 517, 19] c372_f c372_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1029, 515, 22] c376_f c376_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 67, 22, 13] c380_f c380_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 577, 38] c389_f c389_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 21] c398_f c398_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 22] c406_f c406_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 545, 38] c412_f c412_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 518, 37] c416_f c416_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 261] c424_f c424_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 532, 262] c429_f c429_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 21] c437_f c437_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 518, 21] c441_f c441_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 545, 262] c447_f c447_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 530, 37] c453_f c453_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 529, 37] c457_f c457_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 518, 21] c461_f c461_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 22] c471_f c471_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 262, 37] c475_f c475_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 290, 7] c483_f c483_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 140] c491_f c491_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 13] c499_f c499_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 274, 13] c507_f c507_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 13] c516_f c516_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 262, 131] c520_f c520_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 261, 131] c524_f c524_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 259, 22] c528_f c528_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 22, 13] c532_f c532_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 273, 134] c536_f c536_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 273, 7] c541_f c541_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 261, 38] c545_f c545_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 22, 13] c549_f c549_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 518, 37, 19] c553_f c553_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 268, 134] c557_f c557_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 266, 133] c562_f c562_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 266, 7] c566_f c566_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 262, 13] c570_f c570_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 266, 133] c575_f c575_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 265, 7] c582_f c582_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 262, 21] c586_f c586_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 261, 67] c590_f c590_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 259, 14] c594_f c594_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 67, 13] c598_f c598_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 518, 261, 67] c602_f c602_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 518, 21, 11] c606_f c606_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 529, 262, 67] c610_f c610_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 518, 261, 131] c614_f c614_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 518, 67, 21] c618_f c618_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 517, 22, 11] c622_f c622_k = true) := by
  have hc061 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 577] c061_f c061_k = true := by decide +kernel
  have hc050 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 577] c050_f c050_k = true := by decide +kernel
  have hc000 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1060] c000_f c000_k = true := by decide +kernel
  have hc043 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 532] c043_f c043_k = true := by decide +kernel
  have hc190 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 532] c190_f c190_k = true := by decide +kernel
  have hc081 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 532] c081_f c081_k = true := by decide +kernel
  have hc079 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 548] c079_f c079_k = true := by decide +kernel
  have hc207 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 515] c207_f c207_k = true := by decide +kernel
  have hc111 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 518] c111_f c111_k = true := by decide +kernel
  have hc066 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 524] c066_f c066_k = true := by decide +kernel
  have hc122 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 522] c122_f c122_k = true := by decide +kernel
  have hc125 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 274] c125_f c125_k = true := by decide +kernel
  have hc191 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 530] c191_f c191_k = true := by decide +kernel
  have hc382 : checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 548] c382_f c382_k = true := by decide +kernel
  have hc067 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 522] c067_f c067_k = true := by decide +kernel
  have hc206 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 521] c206_f c206_k = true := by decide +kernel
  have hc223 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 517] c223_f c223_k = true := by decide +kernel
  have hc391 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 289] c391_f c391_k = true := by decide +kernel
  have hc139 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 521] c139_f c139_k = true := by decide +kernel
  have hc211 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 266] c211_f c211_k = true := by decide +kernel
  have hc212 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 265] c212_f c212_k = true := by decide +kernel
  have hc054 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 521] c054_f c054_k = true := by decide +kernel
  have hc274 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 524] c274_f c274_k = true := by decide +kernel
  have hc421 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 274] c421_f c421_k = true := by decide +kernel
  have hc293 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 266] c293_f c293_k = true := by decide +kernel
  have hc275 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 522] c275_f c275_k = true := by decide +kernel
  have hc153 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 518] c153_f c153_k = true := by decide +kernel
  have hc401 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 274] c401_f c401_k = true := by decide +kernel
  have hc276 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 521] c276_f c276_k = true := by decide +kernel
  have hc183 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 518] c183_f c183_k = true := by decide +kernel
  have hc392 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 276] c392_f c392_k = true := by decide +kernel
  have hc127 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 268] c127_f c127_k = true := by decide +kernel
  have hc154 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 265] c154_f c154_k = true := by decide +kernel
  have hc311 : checkPrefix [3968, 120, 2116, 2082, 1044, 522, 262] c311_f c311_k = true := by decide +kernel
  have hc304 : checkPrefix [3968, 120, 2116, 2082, 1044, 524, 262] c304_f c304_k = true := by decide +kernel
  have hc431 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 517] c431_f c431_k = true := by decide +kernel
  have hc071 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 515] c071_f c071_k = true := by decide +kernel
  have hc348 : checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 521] c348_f c348_k = true := by decide +kernel
  have hc408 : checkPrefix [3968, 120, 2116, 2051, 1090, 545, 518] c408_f c408_k = true := by decide +kernel
  have hc239 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 261] c239_f c239_k = true := by decide +kernel
  have hc450 : checkPrefix [3968, 120, 2116, 2051, 1058, 530, 265] c450_f c450_k = true := by decide +kernel
  have hc146 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 259] c146_f c146_k = true := by decide +kernel
  have hc106 : checkPrefix [3968, 120, 2116, 2082, 1090, 548, 261] c106_f c106_k = true := by decide +kernel
  have hc201 : checkPrefix [3968, 120, 2116, 2082, 1089, 545, 261] c201_f c201_k = true := by decide +kernel
  have hc352 : checkPrefix [3968, 120, 2116, 2082, 1041, 521, 262] c352_f c352_k = true := by decide +kernel
  have hc432 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 273] c432_f c432_k = true := by decide +kernel
  have hc485 : checkPrefix [3968, 120, 2116, 1090, 548, 289, 146] c485_f c485_k = true := by decide +kernel
  have hc026 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 37] c026_f c026_k = true := by decide +kernel
  have hc269 : checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 67] c269_f c269_k = true := by decide +kernel
  have hc098 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 37] c098_f c098_k = true := by decide +kernel
  have hc216 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 37] c216_f c216_k = true := by decide +kernel
  have hc320 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 67] c320_f c320_k = true := by decide +kernel
  have hc132 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 259] c132_f c132_k = true := by decide +kernel
  have hc145 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 261] c145_f c145_k = true := by decide +kernel
  have hc513 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 35] c513_f c513_k = true := by decide +kernel
  have hc469 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 131] c469_f c469_k = true := by decide +kernel
  have hc480 : checkPrefix [3968, 120, 2116, 1090, 548, 290, 133] c480_f c480_k = true := by decide +kernel
  have hc493 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 137] c493_f c493_k = true := by decide +kernel
  have hc510 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 134] c510_f c510_k = true := by decide +kernel
  have hc487 : checkPrefix [3968, 120, 2116, 1090, 548, 289, 131] c487_f c487_k = true := by decide +kernel
  have hc537 : checkPrefix [3968, 120, 2116, 1090, 545, 273, 133] c537_f c537_k = true := by decide +kernel
  have hc020 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 7] c020_f c020_k = true := by decide +kernel
  have hc030 : checkPrefix [3968, 120, 2116, 2082, 2065, 1030, 67] c030_f c030_k = true := by decide +kernel
  have hc039 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 22] c039_f c039_k = true := by decide +kernel
  have hc048 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 21] c048_f c048_k = true := by decide +kernel
  have hc060 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 7] c060_f c060_k = true := by decide +kernel
  have hc076 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 11] c076_f c076_k = true := by decide +kernel
  have hc086 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 22] c086_f c086_k = true := by decide +kernel
  have hc101 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 19] c101_f c101_k = true := by decide +kernel
  have hc109 : checkPrefix [3968, 120, 2116, 2082, 1090, 548, 7] c109_f c109_k = true := by decide +kernel
  have hc121 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 7] c121_f c121_k = true := by decide +kernel
  have hc137 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 11] c137_f c137_k = true := by decide +kernel
  have hc149 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 14] c149_f c149_k = true := by decide +kernel
  have hc159 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 22] c159_f c159_k = true := by decide +kernel
  have hc163 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 7] c163_f c163_k = true := by decide +kernel
  have hc167 : checkPrefix [3968, 120, 2116, 2082, 1090, 518, 21] c167_f c167_k = true := by decide +kernel
  have hc171 : checkPrefix [3968, 120, 2116, 2082, 1090, 517, 19] c171_f c171_k = true := by decide +kernel
  have hc175 : checkPrefix [3968, 120, 2116, 2082, 1090, 37, 22] c175_f c175_k = true := by decide +kernel
  have hc179 : checkPrefix [3968, 120, 2116, 2082, 1090, 21, 11] c179_f c179_k = true := by decide +kernel
  have hc187 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 13] c187_f c187_k = true := by decide +kernel
  have hc195 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 37] c195_f c195_k = true := by decide +kernel
  have hc203 : checkPrefix [3968, 120, 2116, 2082, 1089, 545, 21] c203_f c203_k = true := by decide +kernel
  have hc219 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 13] c219_f c219_k = true := by decide +kernel
  have hc231 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 21] c231_f c231_k = true := by decide +kernel
  have hc235 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 7] c235_f c235_k = true := by decide +kernel
  have hc245 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 11] c245_f c245_k = true := by decide +kernel
  have hc249 : checkPrefix [3968, 120, 2116, 2082, 1089, 518, 37] c249_f c249_k = true := by decide +kernel
  have hc253 : checkPrefix [3968, 120, 2116, 2082, 1089, 517, 22] c253_f c253_k = true := by decide +kernel
  have hc257 : checkPrefix [3968, 120, 2116, 2082, 1089, 515, 21] c257_f c257_k = true := by decide +kernel
  have hc261 : checkPrefix [3968, 120, 2116, 2082, 1089, 22, 11] c261_f c261_k = true := by decide +kernel
  have hc266 : checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 7] c266_f c266_k = true := by decide +kernel
  have hc278 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 517] c278_f c278_k = true := by decide +kernel
  have hc288 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 14] c288_f c288_k = true := by decide +kernel
  have hc300 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 14] c300_f c300_k = true := by decide +kernel
  have hc305 : checkPrefix [3968, 120, 2116, 2082, 1044, 524, 261] c305_f c305_k = true := by decide +kernel
  have hc309 : checkPrefix [3968, 120, 2116, 2082, 1044, 524, 19] c309_f c309_k = true := by decide +kernel
  have hc314 : checkPrefix [3968, 120, 2116, 2082, 1044, 522, 19] c314_f c314_k = true := by decide +kernel
  have hc324 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 7] c324_f c324_k = true := by decide +kernel
  have hc328 : checkPrefix [3968, 120, 2116, 2082, 1044, 518, 37] c328_f c328_k = true := by decide +kernel
  have hc332 : checkPrefix [3968, 120, 2116, 2082, 1044, 517, 259] c332_f c332_k = true := by decide +kernel
  have hc336 : checkPrefix [3968, 120, 2116, 2082, 1044, 517, 11] c336_f c336_k = true := by decide +kernel
  have hc340 : checkPrefix [3968, 120, 2116, 2082, 1044, 67, 37] c340_f c340_k = true := by decide +kernel
  have hc344 : checkPrefix [3968, 120, 2116, 2082, 1044, 37, 14] c344_f c344_k = true := by decide +kernel
  have hc349 : checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 517] c349_f c349_k = true := by decide +kernel
  have hc356 : checkPrefix [3968, 120, 2116, 2082, 1041, 521, 7] c356_f c356_k = true := by decide +kernel
  have hc360 : checkPrefix [3968, 120, 2116, 2082, 1041, 517, 259] c360_f c360_k = true := by decide +kernel
  have hc364 : checkPrefix [3968, 120, 2116, 2082, 1041, 517, 11] c364_f c364_k = true := by decide +kernel
  have hc368 : checkPrefix [3968, 120, 2116, 2082, 1041, 67, 13] c368_f c368_k = true := by decide +kernel
  have hc372 : checkPrefix [3968, 120, 2116, 2082, 1030, 517, 19] c372_f c372_k = true := by decide +kernel
  have hc376 : checkPrefix [3968, 120, 2116, 2082, 1029, 515, 22] c376_f c376_k = true := by decide +kernel
  have hc380 : checkPrefix [3968, 120, 2116, 2082, 67, 22, 13] c380_f c380_k = true := by decide +kernel
  have hc389 : checkPrefix [3968, 120, 2116, 2051, 1090, 577, 38] c389_f c389_k = true := by decide +kernel
  have hc398 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 21] c398_f c398_k = true := by decide +kernel
  have hc406 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 22] c406_f c406_k = true := by decide +kernel
  have hc412 : checkPrefix [3968, 120, 2116, 2051, 1090, 545, 38] c412_f c412_k = true := by decide +kernel
  have hc416 : checkPrefix [3968, 120, 2116, 2051, 1090, 518, 37] c416_f c416_k = true := by decide +kernel
  have hc424 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 261] c424_f c424_k = true := by decide +kernel
  have hc429 : checkPrefix [3968, 120, 2116, 2051, 1060, 532, 262] c429_f c429_k = true := by decide +kernel
  have hc437 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 21] c437_f c437_k = true := by decide +kernel
  have hc441 : checkPrefix [3968, 120, 2116, 2051, 1060, 518, 21] c441_f c441_k = true := by decide +kernel
  have hc447 : checkPrefix [3968, 120, 2116, 2051, 1058, 545, 262] c447_f c447_k = true := by decide +kernel
  have hc453 : checkPrefix [3968, 120, 2116, 2051, 1058, 530, 37] c453_f c453_k = true := by decide +kernel
  have hc457 : checkPrefix [3968, 120, 2116, 2051, 1058, 529, 37] c457_f c457_k = true := by decide +kernel
  have hc461 : checkPrefix [3968, 120, 2116, 2051, 1058, 518, 21] c461_f c461_k = true := by decide +kernel
  have hc471 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 22] c471_f c471_k = true := by decide +kernel
  have hc475 : checkPrefix [3968, 120, 2116, 1090, 577, 262, 37] c475_f c475_k = true := by decide +kernel
  have hc483 : checkPrefix [3968, 120, 2116, 1090, 548, 290, 7] c483_f c483_k = true := by decide +kernel
  have hc491 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 140] c491_f c491_k = true := by decide +kernel
  have hc499 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 13] c499_f c499_k = true := by decide +kernel
  have hc507 : checkPrefix [3968, 120, 2116, 1090, 548, 274, 13] c507_f c507_k = true := by decide +kernel
  have hc516 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 13] c516_f c516_k = true := by decide +kernel
  have hc520 : checkPrefix [3968, 120, 2116, 1090, 548, 262, 131] c520_f c520_k = true := by decide +kernel
  have hc524 : checkPrefix [3968, 120, 2116, 1090, 548, 261, 131] c524_f c524_k = true := by decide +kernel
  have hc528 : checkPrefix [3968, 120, 2116, 1090, 548, 259, 22] c528_f c528_k = true := by decide +kernel
  have hc532 : checkPrefix [3968, 120, 2116, 1090, 548, 22, 13] c532_f c532_k = true := by decide +kernel
  have hc536 : checkPrefix [3968, 120, 2116, 1090, 545, 273, 134] c536_f c536_k = true := by decide +kernel
  have hc541 : checkPrefix [3968, 120, 2116, 1090, 545, 273, 7] c541_f c541_k = true := by decide +kernel
  have hc545 : checkPrefix [3968, 120, 2116, 1090, 545, 261, 38] c545_f c545_k = true := by decide +kernel
  have hc549 : checkPrefix [3968, 120, 2116, 1090, 545, 22, 13] c549_f c549_k = true := by decide +kernel
  have hc553 : checkPrefix [3968, 120, 2116, 1090, 518, 37, 19] c553_f c553_k = true := by decide +kernel
  have hc557 : checkPrefix [3968, 120, 2116, 1060, 532, 268, 134] c557_f c557_k = true := by decide +kernel
  have hc562 : checkPrefix [3968, 120, 2116, 1060, 532, 266, 133] c562_f c562_k = true := by decide +kernel
  have hc566 : checkPrefix [3968, 120, 2116, 1060, 532, 266, 7] c566_f c566_k = true := by decide +kernel
  have hc570 : checkPrefix [3968, 120, 2116, 1060, 532, 262, 13] c570_f c570_k = true := by decide +kernel
  have hc575 : checkPrefix [3968, 120, 2116, 1060, 530, 266, 133] c575_f c575_k = true := by decide +kernel
  have hc582 : checkPrefix [3968, 120, 2116, 1060, 530, 265, 7] c582_f c582_k = true := by decide +kernel
  have hc586 : checkPrefix [3968, 120, 2116, 1060, 530, 262, 21] c586_f c586_k = true := by decide +kernel
  have hc590 : checkPrefix [3968, 120, 2116, 1060, 530, 261, 67] c590_f c590_k = true := by decide +kernel
  have hc594 : checkPrefix [3968, 120, 2116, 1060, 530, 259, 14] c594_f c594_k = true := by decide +kernel
  have hc598 : checkPrefix [3968, 120, 2116, 1060, 530, 67, 13] c598_f c598_k = true := by decide +kernel
  have hc602 : checkPrefix [3968, 120, 2116, 1060, 518, 261, 67] c602_f c602_k = true := by decide +kernel
  have hc606 : checkPrefix [3968, 120, 2116, 1060, 518, 21, 11] c606_f c606_k = true := by decide +kernel
  have hc610 : checkPrefix [3968, 120, 2116, 1058, 529, 262, 67] c610_f c610_k = true := by decide +kernel
  have hc614 : checkPrefix [3968, 120, 2116, 1058, 518, 261, 131] c614_f c614_k = true := by decide +kernel
  have hc618 : checkPrefix [3968, 120, 2116, 1058, 518, 67, 21] c618_f c618_k = true := by decide +kernel
  have hc622 : checkPrefix [3968, 120, 2116, 1058, 517, 22, 11] c622_f c622_k = true := by decide +kernel
  exact ⟨hc061, hc050, hc000, hc043, hc190, hc081, hc079, hc207, hc111, hc066, hc122, hc125, hc191, hc382, hc067, hc206, hc223, hc391, hc139, hc211, hc212, hc054, hc274, hc421, hc293, hc275, hc153, hc401, hc276, hc183, hc392, hc127, hc154, hc311, hc304, hc431, hc071, hc348, hc408, hc239, hc450, hc146, hc106, hc201, hc352, hc432, hc485, hc026, hc269, hc098, hc216, hc320, hc132, hc145, hc513, hc469, hc480, hc493, hc510, hc487, hc537, hc020, hc030, hc039, hc048, hc060, hc076, hc086, hc101, hc109, hc121, hc137, hc149, hc159, hc163, hc167, hc171, hc175, hc179, hc187, hc195, hc203, hc219, hc231, hc235, hc245, hc249, hc253, hc257, hc261, hc266, hc278, hc288, hc300, hc305, hc309, hc314, hc324, hc328, hc332, hc336, hc340, hc344, hc349, hc356, hc360, hc364, hc368, hc372, hc376, hc380, hc389, hc398, hc406, hc412, hc416, hc424, hc429, hc437, hc441, hc447, hc453, hc457, hc461, hc471, hc475, hc483, hc491, hc499, hc507, hc516, hc520, hc524, hc528, hc532, hc536, hc541, hc545, hc549, hc553, hc557, hc562, hc566, hc570, hc575, hc582, hc586, hc590, hc594, hc598, hc602, hc606, hc610, hc614, hc618, hc622⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem shardChk2 :
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1036] c002_f c002_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1033] c003_f c003_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 545] c063_f c063_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 577] c078_f c078_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 530] c088_f c088_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 545] c180_f c180_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 577] c005_f c005_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 530] c065_f c065_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 545] c007_f c007_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 530] c272_f c272_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 274] c093_f c093_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 274] c113_f c113_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 529] c273_f c273_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 274] c208_f c208_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 530] c082_f c082_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 273] c094_f c094_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 522] c205_f c205_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 290] c390_f c390_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 521] c011_f c011_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 266] c128_f c128_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 265] c129_f c129_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 522] c022_f c022_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 289] c400_f c400_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 265] c143_f c143_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 577, 292] c386_f c386_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 548, 273] c104_f c104_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 518] c236_f c236_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 289] c419_f c419_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 545, 274] c446_f c446_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 262] c130_f c130_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 518] c316_f c316_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 265] c237_f c237_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 518] c012_f c012_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 262] c317_f c317_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 518] c045_f c045_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 262] c285_f c285_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 266] c225_f c225_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 517] c070_f c070_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 259] c240_f c240_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 262] c115_f c115_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 133] c511_f c511_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 259] c097_f c097_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 259] c229_f c229_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 261] c131_f c131_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 261] c286_f c286_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 265] c434_f c434_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 134] c468_f c468_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 37] c015_f c015_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 37] c057_f c057_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 517] c046_f c046_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 37] c158_f c158_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 67] c298_f c298_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 259] c117_f c117_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 259] c319_f c319_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 274, 35] c505_f c505_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 266] c433_f c433_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 289, 148] c484_f c484_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 133] c495_f c495_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 266, 134] c561_f c561_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 134] c494_f c494_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 266, 134] c574_f c574_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 11] c027_f c027_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1030, 13] c031_f c031_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 21] c040_f c040_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 7] c049_f c049_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 22] c073_f c073_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 7] c077_f c077_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 19] c087_f c087_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 7] c102_f c102_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 22] c118_f c118_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 19] c134_f c134_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 7] c138_f c138_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 13] c150_f c150_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 14] c160_f c160_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 518, 261] c164_f c164_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 518, 19] c168_f c168_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 515, 37] c172_f c172_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 37, 19] c176_f c176_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 517] c184_f c184_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 7] c188_f c188_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 21] c196_f c196_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 545, 7] c204_f c204_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 11] c220_f c220_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 14] c232_f c232_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 22] c242_f c242_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 7] c246_f c246_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 518, 21] c250_f c250_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 517, 19] c254_f c254_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 37, 22] c258_f c258_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 21, 11] c262_f c262_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 37] c270_f c270_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 37] c279_f c279_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 13] c289_f c289_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 13] c301_f c301_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 524, 259] c306_f c306_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 524, 7] c310_f c310_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 522, 7] c315_f c315_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 518, 261] c325_f c325_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 518, 19] c329_f c329_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 517, 67] c333_f c333_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 515, 37] c337_f c337_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 67, 14] c341_f c341_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 37, 11] c345_f c345_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 67] c350_f c350_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 518, 261] c357_f c357_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 517, 67] c361_f c361_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 67, 37] c365_f c365_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 22, 13] c369_f c369_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1030, 67, 37] c373_f c373_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1029, 67, 22] c377_f c377_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 518] c384_f c384_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 262] c395_f c395_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 262] c403_f c403_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 21] c407_f c407_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 545, 22] c413_f c413_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 517, 38] c417_f c417_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 22] c425_f c425_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 532, 14] c430_f c430_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 14] c438_f c438_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 22, 13] c442_f c442_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 545, 22] c448_f c448_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 530, 14] c454_f c454_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 529, 14] c458_f c458_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 517, 22] c462_f c462_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 19] c472_f c472_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 38, 21] c476_f c476_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 289, 22] c488_f c488_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 131] c496_f c496_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 11] c500_f c500_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 274, 7] c508_f c508_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 11] c517_f c517_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 262, 35] c521_f c521_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 261, 35] c525_f c525_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 259, 21] c529_f c529_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 22, 11] c533_f c533_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 273, 38] c538_f c538_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 262, 133] c542_f c542_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 261, 22] c546_f c546_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 21, 11] c550_f c550_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 517, 259, 38] c554_f c554_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 268, 131] c558_f c558_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 266, 131] c563_f c563_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 262, 133] c567_f c567_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 262, 11] c571_f c571_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 266, 67] c576_f c576_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 262, 133] c583_f c583_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 262, 13] c587_f c587_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 261, 14] c591_f c591_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 259, 13] c595_f c595_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 21, 14] c599_f c599_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 518, 261, 19] c603_f c603_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 515, 22, 13] c607_f c607_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 529, 262, 13] c611_f c611_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 518, 261, 67] c615_f c615_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 518, 21, 11] c619_f c619_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 67, 37, 22] c623_f c623_k = true) := by
  have hc002 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1036] c002_f c002_k = true := by decide +kernel
  have hc003 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1033] c003_f c003_k = true := by decide +kernel
  have hc063 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 545] c063_f c063_k = true := by decide +kernel
  have hc078 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 577] c078_f c078_k = true := by decide +kernel
  have hc088 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 530] c088_f c088_k = true := by decide +kernel
  have hc180 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 545] c180_f c180_k = true := by decide +kernel
  have hc005 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 577] c005_f c005_k = true := by decide +kernel
  have hc065 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 530] c065_f c065_k = true := by decide +kernel
  have hc007 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 545] c007_f c007_k = true := by decide +kernel
  have hc272 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 530] c272_f c272_k = true := by decide +kernel
  have hc093 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 274] c093_f c093_k = true := by decide +kernel
  have hc113 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 274] c113_f c113_k = true := by decide +kernel
  have hc273 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 529] c273_f c273_k = true := by decide +kernel
  have hc208 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 274] c208_f c208_k = true := by decide +kernel
  have hc082 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 530] c082_f c082_k = true := by decide +kernel
  have hc094 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 273] c094_f c094_k = true := by decide +kernel
  have hc205 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 522] c205_f c205_k = true := by decide +kernel
  have hc390 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 290] c390_f c390_k = true := by decide +kernel
  have hc011 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 521] c011_f c011_k = true := by decide +kernel
  have hc128 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 266] c128_f c128_k = true := by decide +kernel
  have hc129 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 265] c129_f c129_k = true := by decide +kernel
  have hc022 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 522] c022_f c022_k = true := by decide +kernel
  have hc400 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 289] c400_f c400_k = true := by decide +kernel
  have hc143 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 265] c143_f c143_k = true := by decide +kernel
  have hc386 : checkPrefix [3968, 120, 2116, 2051, 1090, 577, 292] c386_f c386_k = true := by decide +kernel
  have hc104 : checkPrefix [3968, 120, 2116, 2082, 1090, 548, 273] c104_f c104_k = true := by decide +kernel
  have hc236 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 518] c236_f c236_k = true := by decide +kernel
  have hc419 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 289] c419_f c419_k = true := by decide +kernel
  have hc446 : checkPrefix [3968, 120, 2116, 2051, 1058, 545, 274] c446_f c446_k = true := by decide +kernel
  have hc130 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 262] c130_f c130_k = true := by decide +kernel
  have hc316 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 518] c316_f c316_k = true := by decide +kernel
  have hc237 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 265] c237_f c237_k = true := by decide +kernel
  have hc012 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 518] c012_f c012_k = true := by decide +kernel
  have hc317 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 262] c317_f c317_k = true := by decide +kernel
  have hc045 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 518] c045_f c045_k = true := by decide +kernel
  have hc285 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 262] c285_f c285_k = true := by decide +kernel
  have hc225 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 266] c225_f c225_k = true := by decide +kernel
  have hc070 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 517] c070_f c070_k = true := by decide +kernel
  have hc240 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 259] c240_f c240_k = true := by decide +kernel
  have hc115 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 262] c115_f c115_k = true := by decide +kernel
  have hc511 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 133] c511_f c511_k = true := by decide +kernel
  have hc097 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 259] c097_f c097_k = true := by decide +kernel
  have hc229 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 259] c229_f c229_k = true := by decide +kernel
  have hc131 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 261] c131_f c131_k = true := by decide +kernel
  have hc286 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 261] c286_f c286_k = true := by decide +kernel
  have hc434 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 265] c434_f c434_k = true := by decide +kernel
  have hc468 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 134] c468_f c468_k = true := by decide +kernel
  have hc015 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 37] c015_f c015_k = true := by decide +kernel
  have hc057 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 37] c057_f c057_k = true := by decide +kernel
  have hc046 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 517] c046_f c046_k = true := by decide +kernel
  have hc158 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 37] c158_f c158_k = true := by decide +kernel
  have hc298 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 67] c298_f c298_k = true := by decide +kernel
  have hc117 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 259] c117_f c117_k = true := by decide +kernel
  have hc319 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 259] c319_f c319_k = true := by decide +kernel
  have hc505 : checkPrefix [3968, 120, 2116, 1090, 548, 274, 35] c505_f c505_k = true := by decide +kernel
  have hc433 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 266] c433_f c433_k = true := by decide +kernel
  have hc484 : checkPrefix [3968, 120, 2116, 1090, 548, 289, 148] c484_f c484_k = true := by decide +kernel
  have hc495 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 133] c495_f c495_k = true := by decide +kernel
  have hc561 : checkPrefix [3968, 120, 2116, 1060, 532, 266, 134] c561_f c561_k = true := by decide +kernel
  have hc494 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 134] c494_f c494_k = true := by decide +kernel
  have hc574 : checkPrefix [3968, 120, 2116, 1060, 530, 266, 134] c574_f c574_k = true := by decide +kernel
  have hc027 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 11] c027_f c027_k = true := by decide +kernel
  have hc031 : checkPrefix [3968, 120, 2116, 2082, 2065, 1030, 13] c031_f c031_k = true := by decide +kernel
  have hc040 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 21] c040_f c040_k = true := by decide +kernel
  have hc049 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 7] c049_f c049_k = true := by decide +kernel
  have hc073 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 22] c073_f c073_k = true := by decide +kernel
  have hc077 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 7] c077_f c077_k = true := by decide +kernel
  have hc087 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 19] c087_f c087_k = true := by decide +kernel
  have hc102 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 7] c102_f c102_k = true := by decide +kernel
  have hc118 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 22] c118_f c118_k = true := by decide +kernel
  have hc134 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 19] c134_f c134_k = true := by decide +kernel
  have hc138 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 7] c138_f c138_k = true := by decide +kernel
  have hc150 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 13] c150_f c150_k = true := by decide +kernel
  have hc160 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 14] c160_f c160_k = true := by decide +kernel
  have hc164 : checkPrefix [3968, 120, 2116, 2082, 1090, 518, 261] c164_f c164_k = true := by decide +kernel
  have hc168 : checkPrefix [3968, 120, 2116, 2082, 1090, 518, 19] c168_f c168_k = true := by decide +kernel
  have hc172 : checkPrefix [3968, 120, 2116, 2082, 1090, 515, 37] c172_f c172_k = true := by decide +kernel
  have hc176 : checkPrefix [3968, 120, 2116, 2082, 1090, 37, 19] c176_f c176_k = true := by decide +kernel
  have hc184 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 517] c184_f c184_k = true := by decide +kernel
  have hc188 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 7] c188_f c188_k = true := by decide +kernel
  have hc196 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 21] c196_f c196_k = true := by decide +kernel
  have hc204 : checkPrefix [3968, 120, 2116, 2082, 1089, 545, 7] c204_f c204_k = true := by decide +kernel
  have hc220 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 11] c220_f c220_k = true := by decide +kernel
  have hc232 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 14] c232_f c232_k = true := by decide +kernel
  have hc242 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 22] c242_f c242_k = true := by decide +kernel
  have hc246 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 7] c246_f c246_k = true := by decide +kernel
  have hc250 : checkPrefix [3968, 120, 2116, 2082, 1089, 518, 21] c250_f c250_k = true := by decide +kernel
  have hc254 : checkPrefix [3968, 120, 2116, 2082, 1089, 517, 19] c254_f c254_k = true := by decide +kernel
  have hc258 : checkPrefix [3968, 120, 2116, 2082, 1089, 37, 22] c258_f c258_k = true := by decide +kernel
  have hc262 : checkPrefix [3968, 120, 2116, 2082, 1089, 21, 11] c262_f c262_k = true := by decide +kernel
  have hc270 : checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 37] c270_f c270_k = true := by decide +kernel
  have hc279 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 37] c279_f c279_k = true := by decide +kernel
  have hc289 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 13] c289_f c289_k = true := by decide +kernel
  have hc301 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 13] c301_f c301_k = true := by decide +kernel
  have hc306 : checkPrefix [3968, 120, 2116, 2082, 1044, 524, 259] c306_f c306_k = true := by decide +kernel
  have hc310 : checkPrefix [3968, 120, 2116, 2082, 1044, 524, 7] c310_f c310_k = true := by decide +kernel
  have hc315 : checkPrefix [3968, 120, 2116, 2082, 1044, 522, 7] c315_f c315_k = true := by decide +kernel
  have hc325 : checkPrefix [3968, 120, 2116, 2082, 1044, 518, 261] c325_f c325_k = true := by decide +kernel
  have hc329 : checkPrefix [3968, 120, 2116, 2082, 1044, 518, 19] c329_f c329_k = true := by decide +kernel
  have hc333 : checkPrefix [3968, 120, 2116, 2082, 1044, 517, 67] c333_f c333_k = true := by decide +kernel
  have hc337 : checkPrefix [3968, 120, 2116, 2082, 1044, 515, 37] c337_f c337_k = true := by decide +kernel
  have hc341 : checkPrefix [3968, 120, 2116, 2082, 1044, 67, 14] c341_f c341_k = true := by decide +kernel
  have hc345 : checkPrefix [3968, 120, 2116, 2082, 1044, 37, 11] c345_f c345_k = true := by decide +kernel
  have hc350 : checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 67] c350_f c350_k = true := by decide +kernel
  have hc357 : checkPrefix [3968, 120, 2116, 2082, 1041, 518, 261] c357_f c357_k = true := by decide +kernel
  have hc361 : checkPrefix [3968, 120, 2116, 2082, 1041, 517, 67] c361_f c361_k = true := by decide +kernel
  have hc365 : checkPrefix [3968, 120, 2116, 2082, 1041, 67, 37] c365_f c365_k = true := by decide +kernel
  have hc369 : checkPrefix [3968, 120, 2116, 2082, 1041, 22, 13] c369_f c369_k = true := by decide +kernel
  have hc373 : checkPrefix [3968, 120, 2116, 2082, 1030, 67, 37] c373_f c373_k = true := by decide +kernel
  have hc377 : checkPrefix [3968, 120, 2116, 2082, 1029, 67, 22] c377_f c377_k = true := by decide +kernel
  have hc384 : checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 518] c384_f c384_k = true := by decide +kernel
  have hc395 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 262] c395_f c395_k = true := by decide +kernel
  have hc403 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 262] c403_f c403_k = true := by decide +kernel
  have hc407 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 21] c407_f c407_k = true := by decide +kernel
  have hc413 : checkPrefix [3968, 120, 2116, 2051, 1090, 545, 22] c413_f c413_k = true := by decide +kernel
  have hc417 : checkPrefix [3968, 120, 2116, 2051, 1090, 517, 38] c417_f c417_k = true := by decide +kernel
  have hc425 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 22] c425_f c425_k = true := by decide +kernel
  have hc430 : checkPrefix [3968, 120, 2116, 2051, 1060, 532, 14] c430_f c430_k = true := by decide +kernel
  have hc438 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 14] c438_f c438_k = true := by decide +kernel
  have hc442 : checkPrefix [3968, 120, 2116, 2051, 1060, 22, 13] c442_f c442_k = true := by decide +kernel
  have hc448 : checkPrefix [3968, 120, 2116, 2051, 1058, 545, 22] c448_f c448_k = true := by decide +kernel
  have hc454 : checkPrefix [3968, 120, 2116, 2051, 1058, 530, 14] c454_f c454_k = true := by decide +kernel
  have hc458 : checkPrefix [3968, 120, 2116, 2051, 1058, 529, 14] c458_f c458_k = true := by decide +kernel
  have hc462 : checkPrefix [3968, 120, 2116, 2051, 1058, 517, 22] c462_f c462_k = true := by decide +kernel
  have hc472 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 19] c472_f c472_k = true := by decide +kernel
  have hc476 : checkPrefix [3968, 120, 2116, 1090, 577, 38, 21] c476_f c476_k = true := by decide +kernel
  have hc488 : checkPrefix [3968, 120, 2116, 1090, 548, 289, 22] c488_f c488_k = true := by decide +kernel
  have hc496 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 131] c496_f c496_k = true := by decide +kernel
  have hc500 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 11] c500_f c500_k = true := by decide +kernel
  have hc508 : checkPrefix [3968, 120, 2116, 1090, 548, 274, 7] c508_f c508_k = true := by decide +kernel
  have hc517 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 11] c517_f c517_k = true := by decide +kernel
  have hc521 : checkPrefix [3968, 120, 2116, 1090, 548, 262, 35] c521_f c521_k = true := by decide +kernel
  have hc525 : checkPrefix [3968, 120, 2116, 1090, 548, 261, 35] c525_f c525_k = true := by decide +kernel
  have hc529 : checkPrefix [3968, 120, 2116, 1090, 548, 259, 21] c529_f c529_k = true := by decide +kernel
  have hc533 : checkPrefix [3968, 120, 2116, 1090, 548, 22, 11] c533_f c533_k = true := by decide +kernel
  have hc538 : checkPrefix [3968, 120, 2116, 1090, 545, 273, 38] c538_f c538_k = true := by decide +kernel
  have hc542 : checkPrefix [3968, 120, 2116, 1090, 545, 262, 133] c542_f c542_k = true := by decide +kernel
  have hc546 : checkPrefix [3968, 120, 2116, 1090, 545, 261, 22] c546_f c546_k = true := by decide +kernel
  have hc550 : checkPrefix [3968, 120, 2116, 1090, 545, 21, 11] c550_f c550_k = true := by decide +kernel
  have hc554 : checkPrefix [3968, 120, 2116, 1090, 517, 259, 38] c554_f c554_k = true := by decide +kernel
  have hc558 : checkPrefix [3968, 120, 2116, 1060, 532, 268, 131] c558_f c558_k = true := by decide +kernel
  have hc563 : checkPrefix [3968, 120, 2116, 1060, 532, 266, 131] c563_f c563_k = true := by decide +kernel
  have hc567 : checkPrefix [3968, 120, 2116, 1060, 532, 262, 133] c567_f c567_k = true := by decide +kernel
  have hc571 : checkPrefix [3968, 120, 2116, 1060, 532, 262, 11] c571_f c571_k = true := by decide +kernel
  have hc576 : checkPrefix [3968, 120, 2116, 1060, 530, 266, 67] c576_f c576_k = true := by decide +kernel
  have hc583 : checkPrefix [3968, 120, 2116, 1060, 530, 262, 133] c583_f c583_k = true := by decide +kernel
  have hc587 : checkPrefix [3968, 120, 2116, 1060, 530, 262, 13] c587_f c587_k = true := by decide +kernel
  have hc591 : checkPrefix [3968, 120, 2116, 1060, 530, 261, 14] c591_f c591_k = true := by decide +kernel
  have hc595 : checkPrefix [3968, 120, 2116, 1060, 530, 259, 13] c595_f c595_k = true := by decide +kernel
  have hc599 : checkPrefix [3968, 120, 2116, 1060, 530, 21, 14] c599_f c599_k = true := by decide +kernel
  have hc603 : checkPrefix [3968, 120, 2116, 1060, 518, 261, 19] c603_f c603_k = true := by decide +kernel
  have hc607 : checkPrefix [3968, 120, 2116, 1060, 515, 22, 13] c607_f c607_k = true := by decide +kernel
  have hc611 : checkPrefix [3968, 120, 2116, 1058, 529, 262, 13] c611_f c611_k = true := by decide +kernel
  have hc615 : checkPrefix [3968, 120, 2116, 1058, 518, 261, 67] c615_f c615_k = true := by decide +kernel
  have hc619 : checkPrefix [3968, 120, 2116, 1058, 518, 21, 11] c619_f c619_k = true := by decide +kernel
  have hc623 : checkPrefix [3968, 120, 2116, 1058, 67, 37, 22] c623_f c623_k = true := by decide +kernel
  exact ⟨hc002, hc003, hc063, hc078, hc088, hc180, hc005, hc065, hc007, hc272, hc093, hc113, hc273, hc208, hc082, hc094, hc205, hc390, hc011, hc128, hc129, hc022, hc400, hc143, hc386, hc104, hc236, hc419, hc446, hc130, hc316, hc237, hc012, hc317, hc045, hc285, hc225, hc070, hc240, hc115, hc511, hc097, hc229, hc131, hc286, hc434, hc468, hc015, hc057, hc046, hc158, hc298, hc117, hc319, hc505, hc433, hc484, hc495, hc561, hc494, hc574, hc027, hc031, hc040, hc049, hc073, hc077, hc087, hc102, hc118, hc134, hc138, hc150, hc160, hc164, hc168, hc172, hc176, hc184, hc188, hc196, hc204, hc220, hc232, hc242, hc246, hc250, hc254, hc258, hc262, hc270, hc279, hc289, hc301, hc306, hc310, hc315, hc325, hc329, hc333, hc337, hc341, hc345, hc350, hc357, hc361, hc365, hc369, hc373, hc377, hc384, hc395, hc403, hc407, hc413, hc417, hc425, hc430, hc438, hc442, hc448, hc454, hc458, hc462, hc472, hc476, hc488, hc496, hc500, hc508, hc517, hc521, hc525, hc529, hc533, hc538, hc542, hc546, hc550, hc554, hc558, hc563, hc567, hc571, hc576, hc583, hc587, hc591, hc595, hc599, hc603, hc607, hc611, hc615, hc619, hc623⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem shardChk3 :
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 577] c042_f c042_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 548] c051_f c051_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1029] c004_f c004_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 532] c035_f c035_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 532] c064_f c064_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 276] c092_f c092_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 289] c091_f c091_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 515] c124_f c124_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 548, 276] c103_f c103_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 524] c009_f c009_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 521] c123_f c123_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 524] c053_f c053_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 273] c126_f c126_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 273] c209_f c209_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 518] c291_f c291_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 273] c224_f c224_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 273] c141_f c141_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 530] c044_f c044_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 529] c036_f c036_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 521] c068_f c068_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 274] c393_f c393_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 265] c294_f c294_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 517] c399_f c399_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 265] c226_f c226_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 268] c292_f c292_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 545, 273] c199_f c199_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 529] c192_f c192_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 276] c420_f c420_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 545] c383_f c383_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 262] c213_f c213_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 518] c023_f c023_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 268] c210_f c210_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 518] c267_f c267_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 262] c095_f c095_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 545, 273] c409_f c409_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 262] c238_f c238_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 515] c014_f c014_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 517] c013_f c013_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 259] c157_f c157_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 261] c318_f c318_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 517] c038_f c038_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 517] c056_f c056_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 548, 262] c105_f c105_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 545, 262] c200_f c200_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 261] c296_f c296_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 532, 266] c428_f c428_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 290, 148] c477_f c477_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 67] c025_f c025_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 37] c072_f c072_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 515] c268_f c268_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 37] c241_f c241_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 37] c321_f c321_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 259] c215_f c215_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 530, 266] c449_f c449_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 265, 67] c580_f c580_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 290, 145] c478_f c478_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 289, 134] c486_f c486_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 274, 133] c504_f c504_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 265, 134] c578_f c578_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 131] c512_f c512_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 22] c016_f c016_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 13] c018_f c018_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 7] c028_f c028_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 2065, 67, 37] c032_f c032_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 7] c041_f c041_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 14] c058_f c058_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 14] c074_f c074_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 518] c084_f c084_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 577, 22] c099_f c099_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 548, 22] c107_f c107_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 545, 21] c119_f c119_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 532, 14] c135_f c135_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 37] c147_f c147_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 530, 11] c151_f c151_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 529, 13] c161_f c161_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 518, 259] c165_f c165_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 517, 259] c169_f c169_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 515, 22] c173_f c173_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1090, 22, 13] c177_f c177_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 37] c185_f c185_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 517] c193_f c193_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 19] c197_f c197_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 19] c217_f c217_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 532, 7] c221_f c221_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 530, 13] c233_f c233_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 529, 14] c243_f c243_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 518, 261] c247_f c247_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 518, 19] c251_f c251_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 515, 37] c255_f c255_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1089, 37, 19] c259_f c259_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 517] c264_f c264_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 7] c271_f c271_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 14] c280_f c280_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 530, 7] c290_f c290_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 529, 11] c302_f c302_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 524, 67] c307_f c307_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 522, 261] c312_f c312_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 521, 19] c322_f c322_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 518, 259] c326_f c326_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 518, 13] c330_f c330_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 517, 19] c334_f c334_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 515, 14] c338_f c338_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 67, 13] c342_f c342_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1044, 19, 14] c346_f c346_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 13] c351_f c351_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 518, 67] c358_f c358_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 517, 22] c362_f c362_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1041, 67, 22] c366_f c366_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1030, 517, 259] c370_f c370_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1030, 67, 21] c374_f c374_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2082, 1029, 22, 11] c378_f c378_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 38] c385_f c385_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 548, 261] c396_f c396_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 546, 261] c404_f c404_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 545, 262] c410_f c410_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 545, 21] c414_f c414_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1090, 38, 21] c418_f c418_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 546, 21] c426_f c426_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 262] c435_f c435_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1060, 530, 13] c439_f c439_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 1029, 518] c444_f c444_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 530, 262] c451_f c451_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 530, 13] c455_f c455_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 518, 261] c459_f c459_k = true) ∧
    (checkPrefix [3968, 120, 2116, 2051, 1058, 37, 22] c463_f c463_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 577, 292, 7] c473_f c473_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 290, 22] c481_f c481_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 289, 19] c489_f c489_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 35] c497_f c497_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 276, 7] c501_f c501_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 22] c514_f c514_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 273, 7] c518_f c518_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 262, 21] c522_f c522_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 261, 22] c526_f c526_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 35, 22] c530_f c530_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 548, 21, 11] c534_f c534_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 273, 14] c539_f c539_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 262, 21] c543_f c543_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 545, 261, 19] c547_f c547_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 518, 261, 131] c551_f c551_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1090, 517, 38, 19] c555_f c555_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 268, 67] c559_f c559_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 266, 67] c564_f c564_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 262, 131] c568_f c568_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 532, 259, 14] c572_f c572_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 266, 7] c577_f c577_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 262, 131] c584_f c584_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 262, 11] c588_f c588_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 261, 11] c592_f c592_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 67, 21] c596_f c596_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 530, 21, 11] c600_f c600_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 518, 259, 21] c604_f c604_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1060, 67, 22, 13] c608_f c608_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 529, 67, 37] c612_f c612_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 518, 261, 19] c616_f c616_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 517, 259, 22] c620_f c620_k = true) ∧
    (checkPrefix [3968, 120, 2116, 1058, 67, 22, 13] c624_f c624_k = true) := by
  have hc042 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 577] c042_f c042_k = true := by decide +kernel
  have hc051 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 548] c051_f c051_k = true := by decide +kernel
  have hc004 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 1029] c004_f c004_k = true := by decide +kernel
  have hc035 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 532] c035_f c035_k = true := by decide +kernel
  have hc064 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 532] c064_f c064_k = true := by decide +kernel
  have hc092 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 276] c092_f c092_k = true := by decide +kernel
  have hc091 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 289] c091_f c091_k = true := by decide +kernel
  have hc124 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 515] c124_f c124_k = true := by decide +kernel
  have hc103 : checkPrefix [3968, 120, 2116, 2082, 1090, 548, 276] c103_f c103_k = true := by decide +kernel
  have hc009 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 524] c009_f c009_k = true := by decide +kernel
  have hc123 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 521] c123_f c123_k = true := by decide +kernel
  have hc053 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 524] c053_f c053_k = true := by decide +kernel
  have hc126 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 273] c126_f c126_k = true := by decide +kernel
  have hc209 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 273] c209_f c209_k = true := by decide +kernel
  have hc291 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 518] c291_f c291_k = true := by decide +kernel
  have hc224 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 273] c224_f c224_k = true := by decide +kernel
  have hc141 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 273] c141_f c141_k = true := by decide +kernel
  have hc044 : checkPrefix [3968, 120, 2116, 2082, 1090, 1057, 530] c044_f c044_k = true := by decide +kernel
  have hc036 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 529] c036_f c036_k = true := by decide +kernel
  have hc068 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 521] c068_f c068_k = true := by decide +kernel
  have hc393 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 274] c393_f c393_k = true := by decide +kernel
  have hc294 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 265] c294_f c294_k = true := by decide +kernel
  have hc399 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 517] c399_f c399_k = true := by decide +kernel
  have hc226 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 265] c226_f c226_k = true := by decide +kernel
  have hc292 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 268] c292_f c292_k = true := by decide +kernel
  have hc199 : checkPrefix [3968, 120, 2116, 2082, 1089, 545, 273] c199_f c199_k = true := by decide +kernel
  have hc192 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 529] c192_f c192_k = true := by decide +kernel
  have hc420 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 276] c420_f c420_k = true := by decide +kernel
  have hc383 : checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 545] c383_f c383_k = true := by decide +kernel
  have hc213 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 262] c213_f c213_k = true := by decide +kernel
  have hc023 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 518] c023_f c023_k = true := by decide +kernel
  have hc210 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 268] c210_f c210_k = true := by decide +kernel
  have hc267 : checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 518] c267_f c267_k = true := by decide +kernel
  have hc095 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 262] c095_f c095_k = true := by decide +kernel
  have hc409 : checkPrefix [3968, 120, 2116, 2051, 1090, 545, 273] c409_f c409_k = true := by decide +kernel
  have hc238 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 262] c238_f c238_k = true := by decide +kernel
  have hc014 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 515] c014_f c014_k = true := by decide +kernel
  have hc013 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 517] c013_f c013_k = true := by decide +kernel
  have hc157 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 259] c157_f c157_k = true := by decide +kernel
  have hc318 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 261] c318_f c318_k = true := by decide +kernel
  have hc038 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 517] c038_f c038_k = true := by decide +kernel
  have hc056 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 517] c056_f c056_k = true := by decide +kernel
  have hc105 : checkPrefix [3968, 120, 2116, 2082, 1090, 548, 262] c105_f c105_k = true := by decide +kernel
  have hc200 : checkPrefix [3968, 120, 2116, 2082, 1089, 545, 262] c200_f c200_k = true := by decide +kernel
  have hc296 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 261] c296_f c296_k = true := by decide +kernel
  have hc428 : checkPrefix [3968, 120, 2116, 2051, 1060, 532, 266] c428_f c428_k = true := by decide +kernel
  have hc477 : checkPrefix [3968, 120, 2116, 1090, 548, 290, 148] c477_f c477_k = true := by decide +kernel
  have hc025 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 67] c025_f c025_k = true := by decide +kernel
  have hc072 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 37] c072_f c072_k = true := by decide +kernel
  have hc268 : checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 515] c268_f c268_k = true := by decide +kernel
  have hc241 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 37] c241_f c241_k = true := by decide +kernel
  have hc321 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 37] c321_f c321_k = true := by decide +kernel
  have hc215 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 259] c215_f c215_k = true := by decide +kernel
  have hc449 : checkPrefix [3968, 120, 2116, 2051, 1058, 530, 266] c449_f c449_k = true := by decide +kernel
  have hc580 : checkPrefix [3968, 120, 2116, 1060, 530, 265, 67] c580_f c580_k = true := by decide +kernel
  have hc478 : checkPrefix [3968, 120, 2116, 1090, 548, 290, 145] c478_f c478_k = true := by decide +kernel
  have hc486 : checkPrefix [3968, 120, 2116, 1090, 548, 289, 134] c486_f c486_k = true := by decide +kernel
  have hc504 : checkPrefix [3968, 120, 2116, 1090, 548, 274, 133] c504_f c504_k = true := by decide +kernel
  have hc578 : checkPrefix [3968, 120, 2116, 1060, 530, 265, 134] c578_f c578_k = true := by decide +kernel
  have hc512 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 131] c512_f c512_k = true := by decide +kernel
  have hc016 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 22] c016_f c016_k = true := by decide +kernel
  have hc018 : checkPrefix [3968, 120, 2116, 2082, 2065, 1090, 13] c018_f c018_k = true := by decide +kernel
  have hc028 : checkPrefix [3968, 120, 2116, 2082, 2065, 1036, 7] c028_f c028_k = true := by decide +kernel
  have hc032 : checkPrefix [3968, 120, 2116, 2082, 2065, 67, 37] c032_f c032_k = true := by decide +kernel
  have hc041 : checkPrefix [3968, 120, 2116, 2082, 1090, 1060, 7] c041_f c041_k = true := by decide +kernel
  have hc058 : checkPrefix [3968, 120, 2116, 2082, 1090, 1044, 14] c058_f c058_k = true := by decide +kernel
  have hc074 : checkPrefix [3968, 120, 2116, 2082, 1090, 1041, 14] c074_f c074_k = true := by decide +kernel
  have hc084 : checkPrefix [3968, 120, 2116, 2082, 1090, 1029, 518] c084_f c084_k = true := by decide +kernel
  have hc099 : checkPrefix [3968, 120, 2116, 2082, 1090, 577, 22] c099_f c099_k = true := by decide +kernel
  have hc107 : checkPrefix [3968, 120, 2116, 2082, 1090, 548, 22] c107_f c107_k = true := by decide +kernel
  have hc119 : checkPrefix [3968, 120, 2116, 2082, 1090, 545, 21] c119_f c119_k = true := by decide +kernel
  have hc135 : checkPrefix [3968, 120, 2116, 2082, 1090, 532, 14] c135_f c135_k = true := by decide +kernel
  have hc147 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 37] c147_f c147_k = true := by decide +kernel
  have hc151 : checkPrefix [3968, 120, 2116, 2082, 1090, 530, 11] c151_f c151_k = true := by decide +kernel
  have hc161 : checkPrefix [3968, 120, 2116, 2082, 1090, 529, 13] c161_f c161_k = true := by decide +kernel
  have hc165 : checkPrefix [3968, 120, 2116, 2082, 1090, 518, 259] c165_f c165_k = true := by decide +kernel
  have hc169 : checkPrefix [3968, 120, 2116, 2082, 1090, 517, 259] c169_f c169_k = true := by decide +kernel
  have hc173 : checkPrefix [3968, 120, 2116, 2082, 1090, 515, 22] c173_f c173_k = true := by decide +kernel
  have hc177 : checkPrefix [3968, 120, 2116, 2082, 1090, 22, 13] c177_f c177_k = true := by decide +kernel
  have hc185 : checkPrefix [3968, 120, 2116, 2082, 1089, 1042, 37] c185_f c185_k = true := by decide +kernel
  have hc193 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 517] c193_f c193_k = true := by decide +kernel
  have hc197 : checkPrefix [3968, 120, 2116, 2082, 1089, 1030, 19] c197_f c197_k = true := by decide +kernel
  have hc217 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 19] c217_f c217_k = true := by decide +kernel
  have hc221 : checkPrefix [3968, 120, 2116, 2082, 1089, 532, 7] c221_f c221_k = true := by decide +kernel
  have hc233 : checkPrefix [3968, 120, 2116, 2082, 1089, 530, 13] c233_f c233_k = true := by decide +kernel
  have hc243 : checkPrefix [3968, 120, 2116, 2082, 1089, 529, 14] c243_f c243_k = true := by decide +kernel
  have hc247 : checkPrefix [3968, 120, 2116, 2082, 1089, 518, 261] c247_f c247_k = true := by decide +kernel
  have hc251 : checkPrefix [3968, 120, 2116, 2082, 1089, 518, 19] c251_f c251_k = true := by decide +kernel
  have hc255 : checkPrefix [3968, 120, 2116, 2082, 1089, 515, 37] c255_f c255_k = true := by decide +kernel
  have hc259 : checkPrefix [3968, 120, 2116, 2082, 1089, 37, 19] c259_f c259_k = true := by decide +kernel
  have hc264 : checkPrefix [3968, 120, 2116, 2082, 1044, 1034, 517] c264_f c264_k = true := by decide +kernel
  have hc271 : checkPrefix [3968, 120, 2116, 2082, 1044, 1033, 7] c271_f c271_k = true := by decide +kernel
  have hc280 : checkPrefix [3968, 120, 2116, 2082, 1044, 1027, 14] c280_f c280_k = true := by decide +kernel
  have hc290 : checkPrefix [3968, 120, 2116, 2082, 1044, 530, 7] c290_f c290_k = true := by decide +kernel
  have hc302 : checkPrefix [3968, 120, 2116, 2082, 1044, 529, 11] c302_f c302_k = true := by decide +kernel
  have hc307 : checkPrefix [3968, 120, 2116, 2082, 1044, 524, 67] c307_f c307_k = true := by decide +kernel
  have hc312 : checkPrefix [3968, 120, 2116, 2082, 1044, 522, 261] c312_f c312_k = true := by decide +kernel
  have hc322 : checkPrefix [3968, 120, 2116, 2082, 1044, 521, 19] c322_f c322_k = true := by decide +kernel
  have hc326 : checkPrefix [3968, 120, 2116, 2082, 1044, 518, 259] c326_f c326_k = true := by decide +kernel
  have hc330 : checkPrefix [3968, 120, 2116, 2082, 1044, 518, 13] c330_f c330_k = true := by decide +kernel
  have hc334 : checkPrefix [3968, 120, 2116, 2082, 1044, 517, 19] c334_f c334_k = true := by decide +kernel
  have hc338 : checkPrefix [3968, 120, 2116, 2082, 1044, 515, 14] c338_f c338_k = true := by decide +kernel
  have hc342 : checkPrefix [3968, 120, 2116, 2082, 1044, 67, 13] c342_f c342_k = true := by decide +kernel
  have hc346 : checkPrefix [3968, 120, 2116, 2082, 1044, 19, 14] c346_f c346_k = true := by decide +kernel
  have hc351 : checkPrefix [3968, 120, 2116, 2082, 1041, 1030, 13] c351_f c351_k = true := by decide +kernel
  have hc358 : checkPrefix [3968, 120, 2116, 2082, 1041, 518, 67] c358_f c358_k = true := by decide +kernel
  have hc362 : checkPrefix [3968, 120, 2116, 2082, 1041, 517, 22] c362_f c362_k = true := by decide +kernel
  have hc366 : checkPrefix [3968, 120, 2116, 2082, 1041, 67, 22] c366_f c366_k = true := by decide +kernel
  have hc370 : checkPrefix [3968, 120, 2116, 2082, 1030, 517, 259] c370_f c370_k = true := by decide +kernel
  have hc374 : checkPrefix [3968, 120, 2116, 2082, 1030, 67, 21] c374_f c374_k = true := by decide +kernel
  have hc378 : checkPrefix [3968, 120, 2116, 2082, 1029, 22, 11] c378_f c378_k = true := by decide +kernel
  have hc385 : checkPrefix [3968, 120, 2116, 2051, 1090, 1029, 38] c385_f c385_k = true := by decide +kernel
  have hc396 : checkPrefix [3968, 120, 2116, 2051, 1090, 548, 261] c396_f c396_k = true := by decide +kernel
  have hc404 : checkPrefix [3968, 120, 2116, 2051, 1090, 546, 261] c404_f c404_k = true := by decide +kernel
  have hc410 : checkPrefix [3968, 120, 2116, 2051, 1090, 545, 262] c410_f c410_k = true := by decide +kernel
  have hc414 : checkPrefix [3968, 120, 2116, 2051, 1090, 545, 21] c414_f c414_k = true := by decide +kernel
  have hc418 : checkPrefix [3968, 120, 2116, 2051, 1090, 38, 21] c418_f c418_k = true := by decide +kernel
  have hc426 : checkPrefix [3968, 120, 2116, 2051, 1060, 546, 21] c426_f c426_k = true := by decide +kernel
  have hc435 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 262] c435_f c435_k = true := by decide +kernel
  have hc439 : checkPrefix [3968, 120, 2116, 2051, 1060, 530, 13] c439_f c439_k = true := by decide +kernel
  have hc444 : checkPrefix [3968, 120, 2116, 2051, 1058, 1029, 518] c444_f c444_k = true := by decide +kernel
  have hc451 : checkPrefix [3968, 120, 2116, 2051, 1058, 530, 262] c451_f c451_k = true := by decide +kernel
  have hc455 : checkPrefix [3968, 120, 2116, 2051, 1058, 530, 13] c455_f c455_k = true := by decide +kernel
  have hc459 : checkPrefix [3968, 120, 2116, 2051, 1058, 518, 261] c459_f c459_k = true := by decide +kernel
  have hc463 : checkPrefix [3968, 120, 2116, 2051, 1058, 37, 22] c463_f c463_k = true := by decide +kernel
  have hc473 : checkPrefix [3968, 120, 2116, 1090, 577, 292, 7] c473_f c473_k = true := by decide +kernel
  have hc481 : checkPrefix [3968, 120, 2116, 1090, 548, 290, 22] c481_f c481_k = true := by decide +kernel
  have hc489 : checkPrefix [3968, 120, 2116, 1090, 548, 289, 19] c489_f c489_k = true := by decide +kernel
  have hc497 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 35] c497_f c497_k = true := by decide +kernel
  have hc501 : checkPrefix [3968, 120, 2116, 1090, 548, 276, 7] c501_f c501_k = true := by decide +kernel
  have hc514 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 22] c514_f c514_k = true := by decide +kernel
  have hc518 : checkPrefix [3968, 120, 2116, 1090, 548, 273, 7] c518_f c518_k = true := by decide +kernel
  have hc522 : checkPrefix [3968, 120, 2116, 1090, 548, 262, 21] c522_f c522_k = true := by decide +kernel
  have hc526 : checkPrefix [3968, 120, 2116, 1090, 548, 261, 22] c526_f c526_k = true := by decide +kernel
  have hc530 : checkPrefix [3968, 120, 2116, 1090, 548, 35, 22] c530_f c530_k = true := by decide +kernel
  have hc534 : checkPrefix [3968, 120, 2116, 1090, 548, 21, 11] c534_f c534_k = true := by decide +kernel
  have hc539 : checkPrefix [3968, 120, 2116, 1090, 545, 273, 14] c539_f c539_k = true := by decide +kernel
  have hc543 : checkPrefix [3968, 120, 2116, 1090, 545, 262, 21] c543_f c543_k = true := by decide +kernel
  have hc547 : checkPrefix [3968, 120, 2116, 1090, 545, 261, 19] c547_f c547_k = true := by decide +kernel
  have hc551 : checkPrefix [3968, 120, 2116, 1090, 518, 261, 131] c551_f c551_k = true := by decide +kernel
  have hc555 : checkPrefix [3968, 120, 2116, 1090, 517, 38, 19] c555_f c555_k = true := by decide +kernel
  have hc559 : checkPrefix [3968, 120, 2116, 1060, 532, 268, 67] c559_f c559_k = true := by decide +kernel
  have hc564 : checkPrefix [3968, 120, 2116, 1060, 532, 266, 67] c564_f c564_k = true := by decide +kernel
  have hc568 : checkPrefix [3968, 120, 2116, 1060, 532, 262, 131] c568_f c568_k = true := by decide +kernel
  have hc572 : checkPrefix [3968, 120, 2116, 1060, 532, 259, 14] c572_f c572_k = true := by decide +kernel
  have hc577 : checkPrefix [3968, 120, 2116, 1060, 530, 266, 7] c577_f c577_k = true := by decide +kernel
  have hc584 : checkPrefix [3968, 120, 2116, 1060, 530, 262, 131] c584_f c584_k = true := by decide +kernel
  have hc588 : checkPrefix [3968, 120, 2116, 1060, 530, 262, 11] c588_f c588_k = true := by decide +kernel
  have hc592 : checkPrefix [3968, 120, 2116, 1060, 530, 261, 11] c592_f c592_k = true := by decide +kernel
  have hc596 : checkPrefix [3968, 120, 2116, 1060, 530, 67, 21] c596_f c596_k = true := by decide +kernel
  have hc600 : checkPrefix [3968, 120, 2116, 1060, 530, 21, 11] c600_f c600_k = true := by decide +kernel
  have hc604 : checkPrefix [3968, 120, 2116, 1060, 518, 259, 21] c604_f c604_k = true := by decide +kernel
  have hc608 : checkPrefix [3968, 120, 2116, 1060, 67, 22, 13] c608_f c608_k = true := by decide +kernel
  have hc612 : checkPrefix [3968, 120, 2116, 1058, 529, 67, 37] c612_f c612_k = true := by decide +kernel
  have hc616 : checkPrefix [3968, 120, 2116, 1058, 518, 261, 19] c616_f c616_k = true := by decide +kernel
  have hc620 : checkPrefix [3968, 120, 2116, 1058, 517, 259, 22] c620_f c620_k = true := by decide +kernel
  have hc624 : checkPrefix [3968, 120, 2116, 1058, 67, 22, 13] c624_f c624_k = true := by decide +kernel
  exact ⟨hc042, hc051, hc004, hc035, hc064, hc092, hc091, hc124, hc103, hc009, hc123, hc053, hc126, hc209, hc291, hc224, hc141, hc044, hc036, hc068, hc393, hc294, hc399, hc226, hc292, hc199, hc192, hc420, hc383, hc213, hc023, hc210, hc267, hc095, hc409, hc238, hc014, hc013, hc157, hc318, hc038, hc056, hc105, hc200, hc296, hc428, hc477, hc025, hc072, hc268, hc241, hc321, hc215, hc449, hc580, hc478, hc486, hc504, hc578, hc512, hc016, hc018, hc028, hc032, hc041, hc058, hc074, hc084, hc099, hc107, hc119, hc135, hc147, hc151, hc161, hc165, hc169, hc173, hc177, hc185, hc193, hc197, hc217, hc221, hc233, hc243, hc247, hc251, hc255, hc259, hc264, hc271, hc280, hc290, hc302, hc307, hc312, hc322, hc326, hc330, hc334, hc338, hc342, hc346, hc351, hc358, hc362, hc366, hc370, hc374, hc378, hc385, hc396, hc404, hc410, hc414, hc418, hc426, hc435, hc439, hc444, hc451, hc455, hc459, hc463, hc473, hc481, hc489, hc497, hc501, hc514, hc518, hc522, hc526, hc530, hc534, hc539, hc543, hc547, hc551, hc555, hc559, hc564, hc568, hc572, hc577, hc584, hc588, hc592, hc596, hc600, hc604, hc608, hc612, hc616, hc620, hc624⟩

private theorem c000 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 1060]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.1 hm

private def s000 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 1060], fun _ h => c000 h⟩

private theorem c001 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 1057]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.1 hm

private def s001 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 1057], fun _ h => c001 h⟩

private theorem c002 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 1036]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.1 hm

private def s002 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 1036], fun _ h => c002 h⟩

private theorem c003 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 1033]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.1 hm

private def s003 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 1033], fun _ h => c003 h⟩

private theorem c004 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 1029]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.1 hm

private def s004 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 1029], fun _ h => c004 h⟩

private theorem c005 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 577]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.1 hm

private def s005 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 577], fun _ h => c005 h⟩

private theorem c006 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 548]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.1 hm

private def s006 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 548], fun _ h => c006 h⟩

private theorem c007 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 545]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.1 hm

private def s007 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 545], fun _ h => c007 h⟩

private theorem c008 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 530]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s008 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 530], fun _ h => c008 h⟩

private theorem c009 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 524]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.1 hm

private def s009 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 524], fun _ h => c009 h⟩

private theorem c010 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 522]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s010 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 522], fun _ h => c010 h⟩

private theorem c011 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s011 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 521], fun _ h => c011 h⟩

private theorem c012 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s012 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 518], fun _ h => c012 h⟩

private theorem c013 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s013 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 517], fun _ h => c013 h⟩

private theorem c014 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s014 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 515], fun _ h => c014 h⟩

private theorem c015 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s015 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 37], fun _ h => c015 h⟩

private theorem c016 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s016 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 22], fun _ h => c016 h⟩

private theorem c017 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s017 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 14], fun _ h => c017 h⟩

private theorem c018 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s018 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 13], fun _ h => c018 h⟩

private theorem c019 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s019 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 11], fun _ h => c019 h⟩

private theorem c020 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1090, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s020 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1090, 7], fun _ h => c020 h⟩

private theorem c021 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 1027]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s021 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 1027], fun _ h => c021 h⟩

private theorem c022 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 522]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s022 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 522], fun _ h => c022 h⟩

private theorem c023 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s023 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 518], fun _ h => c023 h⟩

private theorem c024 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s024 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 515], fun _ h => c024 h⟩

private theorem c025 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s025 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 67], fun _ h => c025 h⟩

private theorem c026 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s026 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 37], fun _ h => c026 h⟩

private theorem c027 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s027 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 11], fun _ h => c027 h⟩

private theorem c028 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1036, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s028 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1036, 7], fun _ h => c028 h⟩

private theorem c029 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1030, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s029 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1030, 517], fun _ h => c029 h⟩

private theorem c030 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1030, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s030 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1030, 67], fun _ h => c030 h⟩

private theorem c031 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 1030, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s031 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 1030, 13], fun _ h => c031 h⟩

private theorem c032 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 67, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s032 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 67, 37], fun _ h => c032 h⟩

private theorem c033 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 2065, 67, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s033 : Shard := ⟨[3968, 120, 2116, 2082, 2065, 67, 14], fun _ h => c033 h⟩

private theorem c034 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 577]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.1 hm

private def s034 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 577], fun _ h => c034 h⟩

private theorem c035 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 532]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.1 hm

private def s035 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 532], fun _ h => c035 h⟩

private theorem c036 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 529]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s036 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 529], fun _ h => c036 h⟩

private theorem c037 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s037 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 518], fun _ h => c037 h⟩

private theorem c038 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s038 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 517], fun _ h => c038 h⟩

private theorem c039 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s039 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 22], fun _ h => c039 h⟩

private theorem c040 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s040 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 21], fun _ h => c040 h⟩

private theorem c041 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1060, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s041 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1060, 7], fun _ h => c041 h⟩

private theorem c042 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 577]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.1 hm

private def s042 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 577], fun _ h => c042 h⟩

private theorem c043 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 532]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.1 hm

private def s043 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 532], fun _ h => c043 h⟩

private theorem c044 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 530]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s044 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 530], fun _ h => c044 h⟩

private theorem c045 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s045 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 518], fun _ h => c045 h⟩

private theorem c046 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s046 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 517], fun _ h => c046 h⟩

private theorem c047 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s047 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 22], fun _ h => c047 h⟩

private theorem c048 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s048 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 21], fun _ h => c048 h⟩

private theorem c049 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1057, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s049 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1057, 7], fun _ h => c049 h⟩

private theorem c050 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 577]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.1 hm

private def s050 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 577], fun _ h => c050 h⟩

private theorem c051 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 548]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.1 hm

private def s051 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 548], fun _ h => c051 h⟩

private theorem c052 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 545]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.1 hm

private def s052 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 545], fun _ h => c052 h⟩

private theorem c053 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 524]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s053 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 524], fun _ h => c053 h⟩

private theorem c054 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s054 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 521], fun _ h => c054 h⟩

private theorem c055 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s055 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 518], fun _ h => c055 h⟩

private theorem c056 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s056 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 517], fun _ h => c056 h⟩

private theorem c057 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s057 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 37], fun _ h => c057 h⟩

private theorem c058 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s058 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 14], fun _ h => c058 h⟩

private theorem c059 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s059 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 13], fun _ h => c059 h⟩

private theorem c060 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1044, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s060 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1044, 7], fun _ h => c060 h⟩

private theorem c061 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 577]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.1 hm

private def s061 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 577], fun _ h => c061 h⟩

private theorem c062 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 548]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.1 hm

private def s062 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 548], fun _ h => c062 h⟩

private theorem c063 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 545]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.1 hm

private def s063 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 545], fun _ h => c063 h⟩

private theorem c064 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 532]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.1 hm

private def s064 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 532], fun _ h => c064 h⟩

private theorem c065 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 530]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.1 hm

private def s065 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 530], fun _ h => c065 h⟩

private theorem c066 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 524]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.1 hm

private def s066 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 524], fun _ h => c066 h⟩

private theorem c067 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 522]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s067 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 522], fun _ h => c067 h⟩

private theorem c068 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s068 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 521], fun _ h => c068 h⟩

private theorem c069 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s069 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 518], fun _ h => c069 h⟩

private theorem c070 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s070 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 517], fun _ h => c070 h⟩

private theorem c071 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s071 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 515], fun _ h => c071 h⟩

private theorem c072 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s072 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 37], fun _ h => c072 h⟩

private theorem c073 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s073 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 22], fun _ h => c073 h⟩

private theorem c074 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s074 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 14], fun _ h => c074 h⟩

private theorem c075 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s075 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 13], fun _ h => c075 h⟩

private theorem c076 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s076 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 11], fun _ h => c076 h⟩

private theorem c077 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1041, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s077 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1041, 7], fun _ h => c077 h⟩

private theorem c078 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 577]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.1 hm

private def s078 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 577], fun _ h => c078 h⟩

private theorem c079 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 548]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.1 hm

private def s079 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 548], fun _ h => c079 h⟩

private theorem c080 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 545]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.1 hm

private def s080 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 545], fun _ h => c080 h⟩

private theorem c081 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 532]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.1 hm

private def s081 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 532], fun _ h => c081 h⟩

private theorem c082 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 530]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s082 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 530], fun _ h => c082 h⟩

private theorem c083 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 529]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s083 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 529], fun _ h => c083 h⟩

private theorem c084 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s084 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 518], fun _ h => c084 h⟩

private theorem c085 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s085 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 515], fun _ h => c085 h⟩

private theorem c086 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s086 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 22], fun _ h => c086 h⟩

private theorem c087 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 1029, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s087 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 1029, 19], fun _ h => c087 h⟩

private theorem c088 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 530]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.1 hm

private def s088 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 530], fun _ h => c088 h⟩

private theorem c089 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.1 hm

private def s089 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 518], fun _ h => c089 h⟩

private theorem c090 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 292]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s090 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 292], fun _ h => c090 h⟩

private theorem c091 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 289]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.1 hm

private def s091 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 289], fun _ h => c091 h⟩

private theorem c092 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 276]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.1 hm

private def s092 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 276], fun _ h => c092 h⟩

private theorem c093 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s093 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 274], fun _ h => c093 h⟩

private theorem c094 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s094 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 273], fun _ h => c094 h⟩

private theorem c095 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s095 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 262], fun _ h => c095 h⟩

private theorem c096 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s096 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 261], fun _ h => c096 h⟩

private theorem c097 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s097 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 259], fun _ h => c097 h⟩

private theorem c098 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s098 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 37], fun _ h => c098 h⟩

private theorem c099 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s099 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 22], fun _ h => c099 h⟩

private theorem c100 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s100 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 21], fun _ h => c100 h⟩

private theorem c101 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s101 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 19], fun _ h => c101 h⟩

private theorem c102 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 577, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s102 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 577, 7], fun _ h => c102 h⟩

private theorem c103 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 548, 276]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.1 hm

private def s103 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 548, 276], fun _ h => c103 h⟩

private theorem c104 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 548, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s104 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 548, 273], fun _ h => c104 h⟩

private theorem c105 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 548, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s105 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 548, 262], fun _ h => c105 h⟩

private theorem c106 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 548, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s106 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 548, 261], fun _ h => c106 h⟩

private theorem c107 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 548, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s107 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 548, 22], fun _ h => c107 h⟩

private theorem c108 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 548, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s108 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 548, 21], fun _ h => c108 h⟩

private theorem c109 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 548, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s109 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 548, 7], fun _ h => c109 h⟩

private theorem c110 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 532]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.1 hm

private def s110 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 532], fun _ h => c110 h⟩

private theorem c111 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.1 hm

private def s111 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 518], fun _ h => c111 h⟩

private theorem c112 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 276]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.1 hm

private def s112 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 276], fun _ h => c112 h⟩

private theorem c113 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s113 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 274], fun _ h => c113 h⟩

private theorem c114 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s114 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 273], fun _ h => c114 h⟩

private theorem c115 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s115 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 262], fun _ h => c115 h⟩

private theorem c116 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s116 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 261], fun _ h => c116 h⟩

private theorem c117 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s117 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 259], fun _ h => c117 h⟩

private theorem c118 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s118 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 22], fun _ h => c118 h⟩

private theorem c119 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s119 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 21], fun _ h => c119 h⟩

private theorem c120 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s120 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 19], fun _ h => c120 h⟩

private theorem c121 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 545, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s121 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 545, 7], fun _ h => c121 h⟩

private theorem c122 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 522]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.1 hm

private def s122 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 522], fun _ h => c122 h⟩

private theorem c123 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.1 hm

private def s123 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 521], fun _ h => c123 h⟩

private theorem c124 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.1 hm

private def s124 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 515], fun _ h => c124 h⟩

private theorem c125 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s125 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 274], fun _ h => c125 h⟩

private theorem c126 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s126 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 273], fun _ h => c126 h⟩

private theorem c127 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 268]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s127 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 268], fun _ h => c127 h⟩

private theorem c128 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s128 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 266], fun _ h => c128 h⟩

private theorem c129 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s129 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 265], fun _ h => c129 h⟩

private theorem c130 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s130 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 262], fun _ h => c130 h⟩

private theorem c131 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s131 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 261], fun _ h => c131 h⟩

private theorem c132 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s132 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 259], fun _ h => c132 h⟩

private theorem c133 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s133 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 37], fun _ h => c133 h⟩

private theorem c134 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s134 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 19], fun _ h => c134 h⟩

private theorem c135 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s135 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 14], fun _ h => c135 h⟩

private theorem c136 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s136 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 13], fun _ h => c136 h⟩

private theorem c137 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s137 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 11], fun _ h => c137 h⟩

private theorem c138 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 532, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s138 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 532, 7], fun _ h => c138 h⟩

private theorem c139 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s139 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 521], fun _ h => c139 h⟩

private theorem c140 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s140 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 517], fun _ h => c140 h⟩

private theorem c141 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s141 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 273], fun _ h => c141 h⟩

private theorem c142 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s142 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 266], fun _ h => c142 h⟩

private theorem c143 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s143 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 265], fun _ h => c143 h⟩

private theorem c144 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s144 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 262], fun _ h => c144 h⟩

private theorem c145 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s145 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 261], fun _ h => c145 h⟩

private theorem c146 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s146 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 259], fun _ h => c146 h⟩

private theorem c147 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s147 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 37], fun _ h => c147 h⟩

private theorem c148 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s148 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 21], fun _ h => c148 h⟩

private theorem c149 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s149 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 14], fun _ h => c149 h⟩

private theorem c150 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s150 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 13], fun _ h => c150 h⟩

private theorem c151 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s151 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 11], fun _ h => c151 h⟩

private theorem c152 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 530, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s152 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 530, 7], fun _ h => c152 h⟩

private theorem c153 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s153 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 518], fun _ h => c153 h⟩

private theorem c154 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s154 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 265], fun _ h => c154 h⟩

private theorem c155 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s155 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 262], fun _ h => c155 h⟩

private theorem c156 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s156 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 261], fun _ h => c156 h⟩

private theorem c157 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s157 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 259], fun _ h => c157 h⟩

private theorem c158 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s158 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 37], fun _ h => c158 h⟩

private theorem c159 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s159 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 22], fun _ h => c159 h⟩

private theorem c160 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s160 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 14], fun _ h => c160 h⟩

private theorem c161 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s161 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 13], fun _ h => c161 h⟩

private theorem c162 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s162 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 11], fun _ h => c162 h⟩

private theorem c163 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 529, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s163 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 529, 7], fun _ h => c163 h⟩

private theorem c164 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 518, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s164 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 518, 261], fun _ h => c164 h⟩

private theorem c165 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 518, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s165 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 518, 259], fun _ h => c165 h⟩

private theorem c166 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 518, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s166 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 518, 37], fun _ h => c166 h⟩

private theorem c167 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 518, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s167 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 518, 21], fun _ h => c167 h⟩

private theorem c168 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 518, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s168 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 518, 19], fun _ h => c168 h⟩

private theorem c169 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 517, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s169 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 517, 259], fun _ h => c169 h⟩

private theorem c170 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 517, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s170 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 517, 22], fun _ h => c170 h⟩

private theorem c171 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 517, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s171 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 517, 19], fun _ h => c171 h⟩

private theorem c172 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 515, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s172 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 515, 37], fun _ h => c172 h⟩

private theorem c173 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 515, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s173 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 515, 22], fun _ h => c173 h⟩

private theorem c174 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 515, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s174 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 515, 21], fun _ h => c174 h⟩

private theorem c175 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 37, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s175 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 37, 22], fun _ h => c175 h⟩

private theorem c176 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 37, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s176 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 37, 19], fun _ h => c176 h⟩

private theorem c177 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s177 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 22, 13], fun _ h => c177 h⟩

private theorem c178 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 22, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s178 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 22, 11], fun _ h => c178 h⟩

private theorem c179 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1090, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s179 : Shard := ⟨[3968, 120, 2116, 2082, 1090, 21, 11], fun _ h => c179 h⟩

private theorem c180 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 545]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.1 hm

private def s180 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 545], fun _ h => c180 h⟩

private theorem c181 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 524]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s181 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 524], fun _ h => c181 h⟩

private theorem c182 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 522]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s182 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 522], fun _ h => c182 h⟩

private theorem c183 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s183 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 518], fun _ h => c183 h⟩

private theorem c184 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s184 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 517], fun _ h => c184 h⟩

private theorem c185 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s185 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 37], fun _ h => c185 h⟩

private theorem c186 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s186 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 14], fun _ h => c186 h⟩

private theorem c187 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s187 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 13], fun _ h => c187 h⟩

private theorem c188 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1042, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s188 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1042, 7], fun _ h => c188 h⟩

private theorem c189 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 545]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.1 hm

private def s189 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 545], fun _ h => c189 h⟩

private theorem c190 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 532]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.1 hm

private def s190 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 532], fun _ h => c190 h⟩

private theorem c191 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 530]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s191 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 530], fun _ h => c191 h⟩

private theorem c192 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 529]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s192 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 529], fun _ h => c192 h⟩

private theorem c193 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s193 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 517], fun _ h => c193 h⟩

private theorem c194 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s194 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 515], fun _ h => c194 h⟩

private theorem c195 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s195 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 37], fun _ h => c195 h⟩

private theorem c196 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s196 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 21], fun _ h => c196 h⟩

private theorem c197 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 1030, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s197 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 1030, 19], fun _ h => c197 h⟩

private theorem c198 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 545, 276]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.1 hm

private def s198 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 545, 276], fun _ h => c198 h⟩

private theorem c199 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 545, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s199 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 545, 273], fun _ h => c199 h⟩

private theorem c200 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 545, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s200 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 545, 262], fun _ h => c200 h⟩

private theorem c201 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 545, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s201 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 545, 261], fun _ h => c201 h⟩

private theorem c202 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 545, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s202 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 545, 22], fun _ h => c202 h⟩

private theorem c203 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 545, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s203 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 545, 21], fun _ h => c203 h⟩

private theorem c204 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 545, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s204 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 545, 7], fun _ h => c204 h⟩

private theorem c205 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 522]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s205 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 522], fun _ h => c205 h⟩

private theorem c206 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s206 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 521], fun _ h => c206 h⟩

private theorem c207 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.1 hm

private def s207 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 515], fun _ h => c207 h⟩

private theorem c208 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s208 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 274], fun _ h => c208 h⟩

private theorem c209 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s209 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 273], fun _ h => c209 h⟩

private theorem c210 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 268]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s210 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 268], fun _ h => c210 h⟩

private theorem c211 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s211 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 266], fun _ h => c211 h⟩

private theorem c212 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s212 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 265], fun _ h => c212 h⟩

private theorem c213 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s213 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 262], fun _ h => c213 h⟩

private theorem c214 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s214 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 261], fun _ h => c214 h⟩

private theorem c215 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s215 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 259], fun _ h => c215 h⟩

private theorem c216 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s216 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 37], fun _ h => c216 h⟩

private theorem c217 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s217 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 19], fun _ h => c217 h⟩

private theorem c218 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s218 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 14], fun _ h => c218 h⟩

private theorem c219 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s219 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 13], fun _ h => c219 h⟩

private theorem c220 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s220 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 11], fun _ h => c220 h⟩

private theorem c221 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 532, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s221 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 532, 7], fun _ h => c221 h⟩

private theorem c222 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s222 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 521], fun _ h => c222 h⟩

private theorem c223 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s223 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 517], fun _ h => c223 h⟩

private theorem c224 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s224 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 273], fun _ h => c224 h⟩

private theorem c225 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s225 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 266], fun _ h => c225 h⟩

private theorem c226 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s226 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 265], fun _ h => c226 h⟩

private theorem c227 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s227 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 262], fun _ h => c227 h⟩

private theorem c228 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s228 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 261], fun _ h => c228 h⟩

private theorem c229 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s229 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 259], fun _ h => c229 h⟩

private theorem c230 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s230 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 37], fun _ h => c230 h⟩

private theorem c231 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s231 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 21], fun _ h => c231 h⟩

private theorem c232 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s232 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 14], fun _ h => c232 h⟩

private theorem c233 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s233 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 13], fun _ h => c233 h⟩

private theorem c234 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s234 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 11], fun _ h => c234 h⟩

private theorem c235 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 530, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s235 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 530, 7], fun _ h => c235 h⟩

private theorem c236 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s236 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 518], fun _ h => c236 h⟩

private theorem c237 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s237 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 265], fun _ h => c237 h⟩

private theorem c238 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s238 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 262], fun _ h => c238 h⟩

private theorem c239 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s239 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 261], fun _ h => c239 h⟩

private theorem c240 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s240 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 259], fun _ h => c240 h⟩

private theorem c241 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s241 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 37], fun _ h => c241 h⟩

private theorem c242 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s242 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 22], fun _ h => c242 h⟩

private theorem c243 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s243 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 14], fun _ h => c243 h⟩

private theorem c244 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s244 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 13], fun _ h => c244 h⟩

private theorem c245 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s245 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 11], fun _ h => c245 h⟩

private theorem c246 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 529, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s246 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 529, 7], fun _ h => c246 h⟩

private theorem c247 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 518, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s247 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 518, 261], fun _ h => c247 h⟩

private theorem c248 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 518, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s248 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 518, 259], fun _ h => c248 h⟩

private theorem c249 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 518, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s249 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 518, 37], fun _ h => c249 h⟩

private theorem c250 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 518, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s250 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 518, 21], fun _ h => c250 h⟩

private theorem c251 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 518, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s251 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 518, 19], fun _ h => c251 h⟩

private theorem c252 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 517, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s252 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 517, 259], fun _ h => c252 h⟩

private theorem c253 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 517, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s253 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 517, 22], fun _ h => c253 h⟩

private theorem c254 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 517, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s254 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 517, 19], fun _ h => c254 h⟩

private theorem c255 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 515, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s255 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 515, 37], fun _ h => c255 h⟩

private theorem c256 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 515, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s256 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 515, 22], fun _ h => c256 h⟩

private theorem c257 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 515, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s257 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 515, 21], fun _ h => c257 h⟩

private theorem c258 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 37, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s258 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 37, 22], fun _ h => c258 h⟩

private theorem c259 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 37, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s259 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 37, 19], fun _ h => c259 h⟩

private theorem c260 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s260 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 22, 13], fun _ h => c260 h⟩

private theorem c261 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 22, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s261 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 22, 11], fun _ h => c261 h⟩

private theorem c262 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1089, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s262 : Shard := ⟨[3968, 120, 2116, 2082, 1089, 21, 11], fun _ h => c262 h⟩

private theorem c263 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1034, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s263 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1034, 518], fun _ h => c263 h⟩

private theorem c264 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1034, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s264 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1034, 517], fun _ h => c264 h⟩

private theorem c265 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1034, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s265 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1034, 67], fun _ h => c265 h⟩

private theorem c266 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1034, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s266 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1034, 7], fun _ h => c266 h⟩

private theorem c267 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1033, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s267 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1033, 518], fun _ h => c267 h⟩

private theorem c268 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1033, 515]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s268 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1033, 515], fun _ h => c268 h⟩

private theorem c269 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1033, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s269 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1033, 67], fun _ h => c269 h⟩

private theorem c270 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1033, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s270 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1033, 37], fun _ h => c270 h⟩

private theorem c271 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1033, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s271 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1033, 7], fun _ h => c271 h⟩

private theorem c272 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 530]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.1 hm

private def s272 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 530], fun _ h => c272 h⟩

private theorem c273 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 529]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s273 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 529], fun _ h => c273 h⟩

private theorem c274 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 524]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s274 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 524], fun _ h => c274 h⟩

private theorem c275 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 522]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s275 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 522], fun _ h => c275 h⟩

private theorem c276 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s276 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 521], fun _ h => c276 h⟩

private theorem c277 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s277 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 518], fun _ h => c277 h⟩

private theorem c278 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s278 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 517], fun _ h => c278 h⟩

private theorem c279 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s279 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 37], fun _ h => c279 h⟩

private theorem c280 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s280 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 14], fun _ h => c280 h⟩

private theorem c281 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 1027, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s281 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 1027, 13], fun _ h => c281 h⟩

private theorem c282 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s282 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 273], fun _ h => c282 h⟩

private theorem c283 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 268]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s283 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 268], fun _ h => c283 h⟩

private theorem c284 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s284 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 265], fun _ h => c284 h⟩

private theorem c285 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s285 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 262], fun _ h => c285 h⟩

private theorem c286 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s286 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 261], fun _ h => c286 h⟩

private theorem c287 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s287 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 67], fun _ h => c287 h⟩

private theorem c288 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s288 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 14], fun _ h => c288 h⟩

private theorem c289 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s289 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 13], fun _ h => c289 h⟩

private theorem c290 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 530, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s290 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 530, 7], fun _ h => c290 h⟩

private theorem c291 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s291 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 518], fun _ h => c291 h⟩

private theorem c292 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 268]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s292 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 268], fun _ h => c292 h⟩

private theorem c293 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s293 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 266], fun _ h => c293 h⟩

private theorem c294 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s294 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 265], fun _ h => c294 h⟩

private theorem c295 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s295 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 262], fun _ h => c295 h⟩

private theorem c296 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s296 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 261], fun _ h => c296 h⟩

private theorem c297 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s297 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 259], fun _ h => c297 h⟩

private theorem c298 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s298 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 67], fun _ h => c298 h⟩

private theorem c299 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s299 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 37], fun _ h => c299 h⟩

private theorem c300 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s300 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 14], fun _ h => c300 h⟩

private theorem c301 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s301 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 13], fun _ h => c301 h⟩

private theorem c302 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s302 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 11], fun _ h => c302 h⟩

private theorem c303 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 529, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s303 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 529, 7], fun _ h => c303 h⟩

private theorem c304 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 524, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s304 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 524, 262], fun _ h => c304 h⟩

private theorem c305 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 524, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s305 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 524, 261], fun _ h => c305 h⟩

private theorem c306 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 524, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s306 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 524, 259], fun _ h => c306 h⟩

private theorem c307 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 524, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s307 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 524, 67], fun _ h => c307 h⟩

private theorem c308 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 524, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s308 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 524, 37], fun _ h => c308 h⟩

private theorem c309 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 524, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s309 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 524, 19], fun _ h => c309 h⟩

private theorem c310 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 524, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s310 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 524, 7], fun _ h => c310 h⟩

private theorem c311 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 522, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s311 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 522, 262], fun _ h => c311 h⟩

private theorem c312 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 522, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s312 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 522, 261], fun _ h => c312 h⟩

private theorem c313 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 522, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s313 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 522, 67], fun _ h => c313 h⟩

private theorem c314 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 522, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s314 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 522, 19], fun _ h => c314 h⟩

private theorem c315 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 522, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s315 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 522, 7], fun _ h => c315 h⟩

private theorem c316 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s316 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 518], fun _ h => c316 h⟩

private theorem c317 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s317 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 262], fun _ h => c317 h⟩

private theorem c318 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s318 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 261], fun _ h => c318 h⟩

private theorem c319 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s319 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 259], fun _ h => c319 h⟩

private theorem c320 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s320 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 67], fun _ h => c320 h⟩

private theorem c321 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s321 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 37], fun _ h => c321 h⟩

private theorem c322 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s322 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 19], fun _ h => c322 h⟩

private theorem c323 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s323 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 14], fun _ h => c323 h⟩

private theorem c324 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 521, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s324 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 521, 7], fun _ h => c324 h⟩

private theorem c325 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 518, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s325 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 518, 261], fun _ h => c325 h⟩

private theorem c326 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 518, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s326 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 518, 259], fun _ h => c326 h⟩

private theorem c327 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 518, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s327 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 518, 67], fun _ h => c327 h⟩

private theorem c328 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 518, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s328 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 518, 37], fun _ h => c328 h⟩

private theorem c329 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 518, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s329 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 518, 19], fun _ h => c329 h⟩

private theorem c330 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 518, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s330 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 518, 13], fun _ h => c330 h⟩

private theorem c331 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 518, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s331 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 518, 11], fun _ h => c331 h⟩

private theorem c332 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 517, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s332 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 517, 259], fun _ h => c332 h⟩

private theorem c333 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 517, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s333 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 517, 67], fun _ h => c333 h⟩

private theorem c334 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 517, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s334 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 517, 19], fun _ h => c334 h⟩

private theorem c335 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 517, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s335 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 517, 14], fun _ h => c335 h⟩

private theorem c336 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 517, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s336 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 517, 11], fun _ h => c336 h⟩

private theorem c337 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 515, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s337 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 515, 37], fun _ h => c337 h⟩

private theorem c338 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 515, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s338 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 515, 14], fun _ h => c338 h⟩

private theorem c339 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 515, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s339 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 515, 13], fun _ h => c339 h⟩

private theorem c340 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 67, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s340 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 67, 37], fun _ h => c340 h⟩

private theorem c341 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 67, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s341 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 67, 14], fun _ h => c341 h⟩

private theorem c342 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 67, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s342 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 67, 13], fun _ h => c342 h⟩

private theorem c343 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 37, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s343 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 37, 19], fun _ h => c343 h⟩

private theorem c344 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 37, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s344 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 37, 14], fun _ h => c344 h⟩

private theorem c345 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 37, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s345 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 37, 11], fun _ h => c345 h⟩

private theorem c346 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 19, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s346 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 19, 14], fun _ h => c346 h⟩

private theorem c347 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1044, 19, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s347 : Shard := ⟨[3968, 120, 2116, 2082, 1044, 19, 13], fun _ h => c347 h⟩

private theorem c348 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 1030, 521]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s348 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 1030, 521], fun _ h => c348 h⟩

private theorem c349 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 1030, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s349 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 1030, 517], fun _ h => c349 h⟩

private theorem c350 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 1030, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s350 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 1030, 67], fun _ h => c350 h⟩

private theorem c351 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 1030, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s351 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 1030, 13], fun _ h => c351 h⟩

private theorem c352 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 521, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s352 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 521, 262], fun _ h => c352 h⟩

private theorem c353 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 521, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s353 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 521, 261], fun _ h => c353 h⟩

private theorem c354 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 521, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s354 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 521, 67], fun _ h => c354 h⟩

private theorem c355 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 521, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s355 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 521, 22], fun _ h => c355 h⟩

private theorem c356 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 521, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s356 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 521, 7], fun _ h => c356 h⟩

private theorem c357 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 518, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s357 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 518, 261], fun _ h => c357 h⟩

private theorem c358 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 518, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s358 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 518, 67], fun _ h => c358 h⟩

private theorem c359 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 518, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s359 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 518, 13], fun _ h => c359 h⟩

private theorem c360 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 517, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s360 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 517, 259], fun _ h => c360 h⟩

private theorem c361 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 517, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s361 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 517, 67], fun _ h => c361 h⟩

private theorem c362 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 517, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s362 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 517, 22], fun _ h => c362 h⟩

private theorem c363 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 517, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s363 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 517, 14], fun _ h => c363 h⟩

private theorem c364 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 517, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s364 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 517, 11], fun _ h => c364 h⟩

private theorem c365 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 67, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s365 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 67, 37], fun _ h => c365 h⟩

private theorem c366 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 67, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s366 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 67, 22], fun _ h => c366 h⟩

private theorem c367 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 67, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s367 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 67, 14], fun _ h => c367 h⟩

private theorem c368 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 67, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s368 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 67, 13], fun _ h => c368 h⟩

private theorem c369 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1041, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s369 : Shard := ⟨[3968, 120, 2116, 2082, 1041, 22, 13], fun _ h => c369 h⟩

private theorem c370 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1030, 517, 259]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s370 : Shard := ⟨[3968, 120, 2116, 2082, 1030, 517, 259], fun _ h => c370 h⟩

private theorem c371 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1030, 517, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s371 : Shard := ⟨[3968, 120, 2116, 2082, 1030, 517, 67], fun _ h => c371 h⟩

private theorem c372 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1030, 517, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s372 : Shard := ⟨[3968, 120, 2116, 2082, 1030, 517, 19], fun _ h => c372 h⟩

private theorem c373 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1030, 67, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s373 : Shard := ⟨[3968, 120, 2116, 2082, 1030, 67, 37], fun _ h => c373 h⟩

private theorem c374 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1030, 67, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s374 : Shard := ⟨[3968, 120, 2116, 2082, 1030, 67, 21], fun _ h => c374 h⟩

private theorem c375 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1030, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s375 : Shard := ⟨[3968, 120, 2116, 2082, 1030, 21, 11], fun _ h => c375 h⟩

private theorem c376 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1029, 515, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s376 : Shard := ⟨[3968, 120, 2116, 2082, 1029, 515, 22], fun _ h => c376 h⟩

private theorem c377 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1029, 67, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s377 : Shard := ⟨[3968, 120, 2116, 2082, 1029, 67, 22], fun _ h => c377 h⟩

private theorem c378 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 1029, 22, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s378 : Shard := ⟨[3968, 120, 2116, 2082, 1029, 22, 11], fun _ h => c378 h⟩

private theorem c379 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 67, 37, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s379 : Shard := ⟨[3968, 120, 2116, 2082, 67, 37, 22], fun _ h => c379 h⟩

private theorem c380 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2082, 67, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s380 : Shard := ⟨[3968, 120, 2116, 2082, 67, 22, 13], fun _ h => c380 h⟩

private theorem c381 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 1029, 577]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s381 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 1029, 577], fun _ h => c381 h⟩

private theorem c382 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 1029, 548]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s382 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 1029, 548], fun _ h => c382 h⟩

private theorem c383 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 1029, 545]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s383 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 1029, 545], fun _ h => c383 h⟩

private theorem c384 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 1029, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s384 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 1029, 518], fun _ h => c384 h⟩

private theorem c385 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 1029, 38]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s385 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 1029, 38], fun _ h => c385 h⟩

private theorem c386 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 577, 292]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s386 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 577, 292], fun _ h => c386 h⟩

private theorem c387 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 577, 290]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s387 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 577, 290], fun _ h => c387 h⟩

private theorem c388 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 577, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s388 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 577, 262], fun _ h => c388 h⟩

private theorem c389 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 577, 38]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s389 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 577, 38], fun _ h => c389 h⟩

private theorem c390 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 290]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s390 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 290], fun _ h => c390 h⟩

private theorem c391 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 289]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s391 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 289], fun _ h => c391 h⟩

private theorem c392 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 276]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s392 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 276], fun _ h => c392 h⟩

private theorem c393 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s393 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 274], fun _ h => c393 h⟩

private theorem c394 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s394 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 273], fun _ h => c394 h⟩

private theorem c395 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s395 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 262], fun _ h => c395 h⟩

private theorem c396 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s396 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 261], fun _ h => c396 h⟩

private theorem c397 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s397 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 22], fun _ h => c397 h⟩

private theorem c398 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 548, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s398 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 548, 21], fun _ h => c398 h⟩

private theorem c399 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s399 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 517], fun _ h => c399 h⟩

private theorem c400 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 289]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s400 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 289], fun _ h => c400 h⟩

private theorem c401 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s401 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 274], fun _ h => c401 h⟩

private theorem c402 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s402 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 273], fun _ h => c402 h⟩

private theorem c403 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s403 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 262], fun _ h => c403 h⟩

private theorem c404 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s404 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 261], fun _ h => c404 h⟩

private theorem c405 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s405 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 37], fun _ h => c405 h⟩

private theorem c406 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s406 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 22], fun _ h => c406 h⟩

private theorem c407 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 546, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s407 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 546, 21], fun _ h => c407 h⟩

private theorem c408 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 545, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s408 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 545, 518], fun _ h => c408 h⟩

private theorem c409 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 545, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s409 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 545, 273], fun _ h => c409 h⟩

private theorem c410 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 545, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s410 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 545, 262], fun _ h => c410 h⟩

private theorem c411 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 545, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s411 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 545, 261], fun _ h => c411 h⟩

private theorem c412 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 545, 38]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s412 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 545, 38], fun _ h => c412 h⟩

private theorem c413 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 545, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s413 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 545, 22], fun _ h => c413 h⟩

private theorem c414 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 545, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s414 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 545, 21], fun _ h => c414 h⟩

private theorem c415 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 518, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s415 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 518, 261], fun _ h => c415 h⟩

private theorem c416 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 518, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s416 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 518, 37], fun _ h => c416 h⟩

private theorem c417 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 517, 38]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s417 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 517, 38], fun _ h => c417 h⟩

private theorem c418 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1090, 38, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s418 : Shard := ⟨[3968, 120, 2116, 2051, 1090, 38, 21], fun _ h => c418 h⟩

private theorem c419 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 289]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s419 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 289], fun _ h => c419 h⟩

private theorem c420 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 276]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s420 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 276], fun _ h => c420 h⟩

private theorem c421 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s421 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 274], fun _ h => c421 h⟩

private theorem c422 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s422 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 273], fun _ h => c422 h⟩

private theorem c423 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s423 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 262], fun _ h => c423 h⟩

private theorem c424 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s424 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 261], fun _ h => c424 h⟩

private theorem c425 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s425 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 22], fun _ h => c425 h⟩

private theorem c426 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 546, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s426 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 546, 21], fun _ h => c426 h⟩

private theorem c427 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 532, 268]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s427 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 532, 268], fun _ h => c427 h⟩

private theorem c428 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 532, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s428 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 532, 266], fun _ h => c428 h⟩

private theorem c429 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 532, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s429 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 532, 262], fun _ h => c429 h⟩

private theorem c430 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 532, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s430 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 532, 14], fun _ h => c430 h⟩

private theorem c431 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 517]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s431 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 517], fun _ h => c431 h⟩

private theorem c432 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 273]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s432 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 273], fun _ h => c432 h⟩

private theorem c433 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s433 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 266], fun _ h => c433 h⟩

private theorem c434 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s434 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 265], fun _ h => c434 h⟩

private theorem c435 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s435 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 262], fun _ h => c435 h⟩

private theorem c436 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s436 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 261], fun _ h => c436 h⟩

private theorem c437 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s437 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 21], fun _ h => c437 h⟩

private theorem c438 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s438 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 14], fun _ h => c438 h⟩

private theorem c439 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 530, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s439 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 530, 13], fun _ h => c439 h⟩

private theorem c440 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 518, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s440 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 518, 261], fun _ h => c440 h⟩

private theorem c441 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 518, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s441 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 518, 21], fun _ h => c441 h⟩

private theorem c442 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1060, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s442 : Shard := ⟨[3968, 120, 2116, 2051, 1060, 22, 13], fun _ h => c442 h⟩

private theorem c443 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 1029, 529]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s443 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 1029, 529], fun _ h => c443 h⟩

private theorem c444 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 1029, 518]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s444 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 1029, 518], fun _ h => c444 h⟩

private theorem c445 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 1029, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s445 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 1029, 22], fun _ h => c445 h⟩

private theorem c446 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 545, 274]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s446 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 545, 274], fun _ h => c446 h⟩

private theorem c447 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 545, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s447 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 545, 262], fun _ h => c447 h⟩

private theorem c448 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 545, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s448 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 545, 22], fun _ h => c448 h⟩

private theorem c449 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 530, 266]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s449 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 530, 266], fun _ h => c449 h⟩

private theorem c450 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 530, 265]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s450 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 530, 265], fun _ h => c450 h⟩

private theorem c451 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 530, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s451 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 530, 262], fun _ h => c451 h⟩

private theorem c452 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 530, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s452 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 530, 261], fun _ h => c452 h⟩

private theorem c453 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 530, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s453 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 530, 37], fun _ h => c453 h⟩

private theorem c454 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 530, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s454 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 530, 14], fun _ h => c454 h⟩

private theorem c455 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 530, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s455 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 530, 13], fun _ h => c455 h⟩

private theorem c456 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 529, 262]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s456 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 529, 262], fun _ h => c456 h⟩

private theorem c457 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 529, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s457 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 529, 37], fun _ h => c457 h⟩

private theorem c458 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 529, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s458 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 529, 14], fun _ h => c458 h⟩

private theorem c459 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 518, 261]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s459 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 518, 261], fun _ h => c459 h⟩

private theorem c460 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 518, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s460 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 518, 37], fun _ h => c460 h⟩

private theorem c461 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 518, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s461 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 518, 21], fun _ h => c461 h⟩

private theorem c462 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 517, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s462 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 517, 22], fun _ h => c462 h⟩

private theorem c463 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 37, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s463 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 37, 22], fun _ h => c463 h⟩

private theorem c464 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 2051, 1058, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s464 : Shard := ⟨[3968, 120, 2116, 2051, 1058, 22, 13], fun _ h => c464 h⟩

private theorem c465 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 162]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s465 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 162], fun _ h => c465 h⟩

private theorem c466 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 148]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s466 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 148], fun _ h => c466 h⟩

private theorem c467 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 146]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s467 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 146], fun _ h => c467 h⟩

private theorem c468 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s468 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 134], fun _ h => c468 h⟩

private theorem c469 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s469 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 131], fun _ h => c469 h⟩

private theorem c470 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 35]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s470 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 35], fun _ h => c470 h⟩

private theorem c471 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s471 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 22], fun _ h => c471 h⟩

private theorem c472 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s472 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 19], fun _ h => c472 h⟩

private theorem c473 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 292, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s473 : Shard := ⟨[3968, 120, 2116, 1090, 577, 292, 7], fun _ h => c473 h⟩

private theorem c474 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 262, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s474 : Shard := ⟨[3968, 120, 2116, 1090, 577, 262, 133], fun _ h => c474 h⟩

private theorem c475 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 262, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s475 : Shard := ⟨[3968, 120, 2116, 1090, 577, 262, 37], fun _ h => c475 h⟩

private theorem c476 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 577, 38, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s476 : Shard := ⟨[3968, 120, 2116, 1090, 577, 38, 21], fun _ h => c476 h⟩

private theorem c477 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 290, 148]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s477 : Shard := ⟨[3968, 120, 2116, 1090, 548, 290, 148], fun _ h => c477 h⟩

private theorem c478 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 290, 145]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s478 : Shard := ⟨[3968, 120, 2116, 1090, 548, 290, 145], fun _ h => c478 h⟩

private theorem c479 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 290, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s479 : Shard := ⟨[3968, 120, 2116, 1090, 548, 290, 134], fun _ h => c479 h⟩

private theorem c480 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 290, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s480 : Shard := ⟨[3968, 120, 2116, 1090, 548, 290, 133], fun _ h => c480 h⟩

private theorem c481 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 290, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s481 : Shard := ⟨[3968, 120, 2116, 1090, 548, 290, 22], fun _ h => c481 h⟩

private theorem c482 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 290, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s482 : Shard := ⟨[3968, 120, 2116, 1090, 548, 290, 21], fun _ h => c482 h⟩

private theorem c483 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 290, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s483 : Shard := ⟨[3968, 120, 2116, 1090, 548, 290, 7], fun _ h => c483 h⟩

private theorem c484 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 289, 148]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s484 : Shard := ⟨[3968, 120, 2116, 1090, 548, 289, 148], fun _ h => c484 h⟩

private theorem c485 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 289, 146]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s485 : Shard := ⟨[3968, 120, 2116, 1090, 548, 289, 146], fun _ h => c485 h⟩

private theorem c486 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 289, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s486 : Shard := ⟨[3968, 120, 2116, 1090, 548, 289, 134], fun _ h => c486 h⟩

private theorem c487 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 289, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s487 : Shard := ⟨[3968, 120, 2116, 1090, 548, 289, 131], fun _ h => c487 h⟩

private theorem c488 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 289, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s488 : Shard := ⟨[3968, 120, 2116, 1090, 548, 289, 22], fun _ h => c488 h⟩

private theorem c489 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 289, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s489 : Shard := ⟨[3968, 120, 2116, 1090, 548, 289, 19], fun _ h => c489 h⟩

private theorem c490 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 289, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s490 : Shard := ⟨[3968, 120, 2116, 1090, 548, 289, 7], fun _ h => c490 h⟩

private theorem c491 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 140]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s491 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 140], fun _ h => c491 h⟩

private theorem c492 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 138]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s492 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 138], fun _ h => c492 h⟩

private theorem c493 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 137]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s493 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 137], fun _ h => c493 h⟩

private theorem c494 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s494 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 134], fun _ h => c494 h⟩

private theorem c495 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s495 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 133], fun _ h => c495 h⟩

private theorem c496 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s496 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 131], fun _ h => c496 h⟩

private theorem c497 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 35]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s497 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 35], fun _ h => c497 h⟩

private theorem c498 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s498 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 14], fun _ h => c498 h⟩

private theorem c499 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s499 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 13], fun _ h => c499 h⟩

private theorem c500 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s500 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 11], fun _ h => c500 h⟩

private theorem c501 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 276, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s501 : Shard := ⟨[3968, 120, 2116, 1090, 548, 276, 7], fun _ h => c501 h⟩

private theorem c502 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 274, 137]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s502 : Shard := ⟨[3968, 120, 2116, 1090, 548, 274, 137], fun _ h => c502 h⟩

private theorem c503 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 274, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s503 : Shard := ⟨[3968, 120, 2116, 1090, 548, 274, 134], fun _ h => c503 h⟩

private theorem c504 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 274, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s504 : Shard := ⟨[3968, 120, 2116, 1090, 548, 274, 133], fun _ h => c504 h⟩

private theorem c505 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 274, 35]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s505 : Shard := ⟨[3968, 120, 2116, 1090, 548, 274, 35], fun _ h => c505 h⟩

private theorem c506 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 274, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s506 : Shard := ⟨[3968, 120, 2116, 1090, 548, 274, 14], fun _ h => c506 h⟩

private theorem c507 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 274, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s507 : Shard := ⟨[3968, 120, 2116, 1090, 548, 274, 13], fun _ h => c507 h⟩

private theorem c508 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 274, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s508 : Shard := ⟨[3968, 120, 2116, 1090, 548, 274, 7], fun _ h => c508 h⟩

private theorem c509 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 137]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s509 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 137], fun _ h => c509 h⟩

private theorem c510 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s510 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 134], fun _ h => c510 h⟩

private theorem c511 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s511 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 133], fun _ h => c511 h⟩

private theorem c512 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s512 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 131], fun _ h => c512 h⟩

private theorem c513 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 35]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s513 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 35], fun _ h => c513 h⟩

private theorem c514 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s514 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 22], fun _ h => c514 h⟩

private theorem c515 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s515 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 14], fun _ h => c515 h⟩

private theorem c516 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s516 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 13], fun _ h => c516 h⟩

private theorem c517 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s517 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 11], fun _ h => c517 h⟩

private theorem c518 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 273, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s518 : Shard := ⟨[3968, 120, 2116, 1090, 548, 273, 7], fun _ h => c518 h⟩

private theorem c519 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 262, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s519 : Shard := ⟨[3968, 120, 2116, 1090, 548, 262, 133], fun _ h => c519 h⟩

private theorem c520 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 262, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s520 : Shard := ⟨[3968, 120, 2116, 1090, 548, 262, 131], fun _ h => c520 h⟩

private theorem c521 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 262, 35]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s521 : Shard := ⟨[3968, 120, 2116, 1090, 548, 262, 35], fun _ h => c521 h⟩

private theorem c522 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 262, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s522 : Shard := ⟨[3968, 120, 2116, 1090, 548, 262, 21], fun _ h => c522 h⟩

private theorem c523 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 262, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s523 : Shard := ⟨[3968, 120, 2116, 1090, 548, 262, 19], fun _ h => c523 h⟩

private theorem c524 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 261, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s524 : Shard := ⟨[3968, 120, 2116, 1090, 548, 261, 131], fun _ h => c524 h⟩

private theorem c525 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 261, 35]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s525 : Shard := ⟨[3968, 120, 2116, 1090, 548, 261, 35], fun _ h => c525 h⟩

private theorem c526 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 261, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s526 : Shard := ⟨[3968, 120, 2116, 1090, 548, 261, 22], fun _ h => c526 h⟩

private theorem c527 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 261, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s527 : Shard := ⟨[3968, 120, 2116, 1090, 548, 261, 19], fun _ h => c527 h⟩

private theorem c528 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 259, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s528 : Shard := ⟨[3968, 120, 2116, 1090, 548, 259, 22], fun _ h => c528 h⟩

private theorem c529 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 259, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s529 : Shard := ⟨[3968, 120, 2116, 1090, 548, 259, 21], fun _ h => c529 h⟩

private theorem c530 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 35, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s530 : Shard := ⟨[3968, 120, 2116, 1090, 548, 35, 22], fun _ h => c530 h⟩

private theorem c531 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 35, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s531 : Shard := ⟨[3968, 120, 2116, 1090, 548, 35, 21], fun _ h => c531 h⟩

private theorem c532 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s532 : Shard := ⟨[3968, 120, 2116, 1090, 548, 22, 13], fun _ h => c532 h⟩

private theorem c533 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 22, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s533 : Shard := ⟨[3968, 120, 2116, 1090, 548, 22, 11], fun _ h => c533 h⟩

private theorem c534 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 548, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s534 : Shard := ⟨[3968, 120, 2116, 1090, 548, 21, 11], fun _ h => c534 h⟩

private theorem c535 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 273, 137]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s535 : Shard := ⟨[3968, 120, 2116, 1090, 545, 273, 137], fun _ h => c535 h⟩

private theorem c536 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 273, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s536 : Shard := ⟨[3968, 120, 2116, 1090, 545, 273, 134], fun _ h => c536 h⟩

private theorem c537 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 273, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s537 : Shard := ⟨[3968, 120, 2116, 1090, 545, 273, 133], fun _ h => c537 h⟩

private theorem c538 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 273, 38]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s538 : Shard := ⟨[3968, 120, 2116, 1090, 545, 273, 38], fun _ h => c538 h⟩

private theorem c539 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 273, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s539 : Shard := ⟨[3968, 120, 2116, 1090, 545, 273, 14], fun _ h => c539 h⟩

private theorem c540 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 273, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s540 : Shard := ⟨[3968, 120, 2116, 1090, 545, 273, 13], fun _ h => c540 h⟩

private theorem c541 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 273, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s541 : Shard := ⟨[3968, 120, 2116, 1090, 545, 273, 7], fun _ h => c541 h⟩

private theorem c542 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 262, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s542 : Shard := ⟨[3968, 120, 2116, 1090, 545, 262, 133], fun _ h => c542 h⟩

private theorem c543 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 262, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s543 : Shard := ⟨[3968, 120, 2116, 1090, 545, 262, 21], fun _ h => c543 h⟩

private theorem c544 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 261, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s544 : Shard := ⟨[3968, 120, 2116, 1090, 545, 261, 131], fun _ h => c544 h⟩

private theorem c545 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 261, 38]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s545 : Shard := ⟨[3968, 120, 2116, 1090, 545, 261, 38], fun _ h => c545 h⟩

private theorem c546 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 261, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s546 : Shard := ⟨[3968, 120, 2116, 1090, 545, 261, 22], fun _ h => c546 h⟩

private theorem c547 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 261, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s547 : Shard := ⟨[3968, 120, 2116, 1090, 545, 261, 19], fun _ h => c547 h⟩

private theorem c548 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 38, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s548 : Shard := ⟨[3968, 120, 2116, 1090, 545, 38, 21], fun _ h => c548 h⟩

private theorem c549 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s549 : Shard := ⟨[3968, 120, 2116, 1090, 545, 22, 13], fun _ h => c549 h⟩

private theorem c550 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 545, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s550 : Shard := ⟨[3968, 120, 2116, 1090, 545, 21, 11], fun _ h => c550 h⟩

private theorem c551 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 518, 261, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s551 : Shard := ⟨[3968, 120, 2116, 1090, 518, 261, 131], fun _ h => c551 h⟩

private theorem c552 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 518, 261, 35]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s552 : Shard := ⟨[3968, 120, 2116, 1090, 518, 261, 35], fun _ h => c552 h⟩

private theorem c553 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 518, 37, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s553 : Shard := ⟨[3968, 120, 2116, 1090, 518, 37, 19], fun _ h => c553 h⟩

private theorem c554 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 517, 259, 38]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s554 : Shard := ⟨[3968, 120, 2116, 1090, 517, 259, 38], fun _ h => c554 h⟩

private theorem c555 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 517, 38, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s555 : Shard := ⟨[3968, 120, 2116, 1090, 517, 38, 19], fun _ h => c555 h⟩

private theorem c556 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1090, 38, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s556 : Shard := ⟨[3968, 120, 2116, 1090, 38, 21, 11], fun _ h => c556 h⟩

private theorem c557 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 268, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s557 : Shard := ⟨[3968, 120, 2116, 1060, 532, 268, 134], fun _ h => c557 h⟩

private theorem c558 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 268, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s558 : Shard := ⟨[3968, 120, 2116, 1060, 532, 268, 131], fun _ h => c558 h⟩

private theorem c559 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 268, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s559 : Shard := ⟨[3968, 120, 2116, 1060, 532, 268, 67], fun _ h => c559 h⟩

private theorem c560 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 268, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s560 : Shard := ⟨[3968, 120, 2116, 1060, 532, 268, 7], fun _ h => c560 h⟩

private theorem c561 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 266, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s561 : Shard := ⟨[3968, 120, 2116, 1060, 532, 266, 134], fun _ h => c561 h⟩

private theorem c562 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 266, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s562 : Shard := ⟨[3968, 120, 2116, 1060, 532, 266, 133], fun _ h => c562 h⟩

private theorem c563 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 266, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s563 : Shard := ⟨[3968, 120, 2116, 1060, 532, 266, 131], fun _ h => c563 h⟩

private theorem c564 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 266, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s564 : Shard := ⟨[3968, 120, 2116, 1060, 532, 266, 67], fun _ h => c564 h⟩

private theorem c565 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 266, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s565 : Shard := ⟨[3968, 120, 2116, 1060, 532, 266, 13], fun _ h => c565 h⟩

private theorem c566 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 266, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s566 : Shard := ⟨[3968, 120, 2116, 1060, 532, 266, 7], fun _ h => c566 h⟩

private theorem c567 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 262, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s567 : Shard := ⟨[3968, 120, 2116, 1060, 532, 262, 133], fun _ h => c567 h⟩

private theorem c568 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 262, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s568 : Shard := ⟨[3968, 120, 2116, 1060, 532, 262, 131], fun _ h => c568 h⟩

private theorem c569 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 262, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s569 : Shard := ⟨[3968, 120, 2116, 1060, 532, 262, 67], fun _ h => c569 h⟩

private theorem c570 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 262, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s570 : Shard := ⟨[3968, 120, 2116, 1060, 532, 262, 13], fun _ h => c570 h⟩

private theorem c571 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 262, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s571 : Shard := ⟨[3968, 120, 2116, 1060, 532, 262, 11], fun _ h => c571 h⟩

private theorem c572 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 259, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s572 : Shard := ⟨[3968, 120, 2116, 1060, 532, 259, 14], fun _ h => c572 h⟩

private theorem c573 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 532, 67, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s573 : Shard := ⟨[3968, 120, 2116, 1060, 532, 67, 14], fun _ h => c573 h⟩

private theorem c574 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 266, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s574 : Shard := ⟨[3968, 120, 2116, 1060, 530, 266, 134], fun _ h => c574 h⟩

private theorem c575 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 266, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s575 : Shard := ⟨[3968, 120, 2116, 1060, 530, 266, 133], fun _ h => c575 h⟩

private theorem c576 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 266, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s576 : Shard := ⟨[3968, 120, 2116, 1060, 530, 266, 67], fun _ h => c576 h⟩

private theorem c577 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 266, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s577 : Shard := ⟨[3968, 120, 2116, 1060, 530, 266, 7], fun _ h => c577 h⟩

private theorem c578 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 265, 134]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s578 : Shard := ⟨[3968, 120, 2116, 1060, 530, 265, 134], fun _ h => c578 h⟩

private theorem c579 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 265, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s579 : Shard := ⟨[3968, 120, 2116, 1060, 530, 265, 131], fun _ h => c579 h⟩

private theorem c580 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 265, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s580 : Shard := ⟨[3968, 120, 2116, 1060, 530, 265, 67], fun _ h => c580 h⟩

private theorem c581 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 265, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s581 : Shard := ⟨[3968, 120, 2116, 1060, 530, 265, 21], fun _ h => c581 h⟩

private theorem c582 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 265, 7]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s582 : Shard := ⟨[3968, 120, 2116, 1060, 530, 265, 7], fun _ h => c582 h⟩

private theorem c583 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 262, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s583 : Shard := ⟨[3968, 120, 2116, 1060, 530, 262, 133], fun _ h => c583 h⟩

private theorem c584 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 262, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s584 : Shard := ⟨[3968, 120, 2116, 1060, 530, 262, 131], fun _ h => c584 h⟩

private theorem c585 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 262, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s585 : Shard := ⟨[3968, 120, 2116, 1060, 530, 262, 67], fun _ h => c585 h⟩

private theorem c586 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 262, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s586 : Shard := ⟨[3968, 120, 2116, 1060, 530, 262, 21], fun _ h => c586 h⟩

private theorem c587 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 262, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s587 : Shard := ⟨[3968, 120, 2116, 1060, 530, 262, 13], fun _ h => c587 h⟩

private theorem c588 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 262, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s588 : Shard := ⟨[3968, 120, 2116, 1060, 530, 262, 11], fun _ h => c588 h⟩

private theorem c589 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 261, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s589 : Shard := ⟨[3968, 120, 2116, 1060, 530, 261, 131], fun _ h => c589 h⟩

private theorem c590 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 261, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s590 : Shard := ⟨[3968, 120, 2116, 1060, 530, 261, 67], fun _ h => c590 h⟩

private theorem c591 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 261, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s591 : Shard := ⟨[3968, 120, 2116, 1060, 530, 261, 14], fun _ h => c591 h⟩

private theorem c592 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 261, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s592 : Shard := ⟨[3968, 120, 2116, 1060, 530, 261, 11], fun _ h => c592 h⟩

private theorem c593 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 259, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s593 : Shard := ⟨[3968, 120, 2116, 1060, 530, 259, 21], fun _ h => c593 h⟩

private theorem c594 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 259, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s594 : Shard := ⟨[3968, 120, 2116, 1060, 530, 259, 14], fun _ h => c594 h⟩

private theorem c595 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 259, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s595 : Shard := ⟨[3968, 120, 2116, 1060, 530, 259, 13], fun _ h => c595 h⟩

private theorem c596 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 67, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s596 : Shard := ⟨[3968, 120, 2116, 1060, 530, 67, 21], fun _ h => c596 h⟩

private theorem c597 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 67, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s597 : Shard := ⟨[3968, 120, 2116, 1060, 530, 67, 14], fun _ h => c597 h⟩

private theorem c598 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 67, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s598 : Shard := ⟨[3968, 120, 2116, 1060, 530, 67, 13], fun _ h => c598 h⟩

private theorem c599 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 21, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s599 : Shard := ⟨[3968, 120, 2116, 1060, 530, 21, 14], fun _ h => c599 h⟩

private theorem c600 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 530, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s600 : Shard := ⟨[3968, 120, 2116, 1060, 530, 21, 11], fun _ h => c600 h⟩

private theorem c601 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 518, 261, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s601 : Shard := ⟨[3968, 120, 2116, 1060, 518, 261, 131], fun _ h => c601 h⟩

private theorem c602 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 518, 261, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s602 : Shard := ⟨[3968, 120, 2116, 1060, 518, 261, 67], fun _ h => c602 h⟩

private theorem c603 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 518, 261, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s603 : Shard := ⟨[3968, 120, 2116, 1060, 518, 261, 19], fun _ h => c603 h⟩

private theorem c604 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 518, 259, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s604 : Shard := ⟨[3968, 120, 2116, 1060, 518, 259, 21], fun _ h => c604 h⟩

private theorem c605 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 518, 67, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s605 : Shard := ⟨[3968, 120, 2116, 1060, 518, 67, 21], fun _ h => c605 h⟩

private theorem c606 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 518, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s606 : Shard := ⟨[3968, 120, 2116, 1060, 518, 21, 11], fun _ h => c606 h⟩

private theorem c607 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 515, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s607 : Shard := ⟨[3968, 120, 2116, 1060, 515, 22, 13], fun _ h => c607 h⟩

private theorem c608 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1060, 67, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s608 : Shard := ⟨[3968, 120, 2116, 1060, 67, 22, 13], fun _ h => c608 h⟩

private theorem c609 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 529, 262, 133]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s609 : Shard := ⟨[3968, 120, 2116, 1058, 529, 262, 133], fun _ h => c609 h⟩

private theorem c610 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 529, 262, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s610 : Shard := ⟨[3968, 120, 2116, 1058, 529, 262, 67], fun _ h => c610 h⟩

private theorem c611 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 529, 262, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s611 : Shard := ⟨[3968, 120, 2116, 1058, 529, 262, 13], fun _ h => c611 h⟩

private theorem c612 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 529, 67, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s612 : Shard := ⟨[3968, 120, 2116, 1058, 529, 67, 37], fun _ h => c612 h⟩

private theorem c613 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 529, 67, 14]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s613 : Shard := ⟨[3968, 120, 2116, 1058, 529, 67, 14], fun _ h => c613 h⟩

private theorem c614 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 518, 261, 131]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s614 : Shard := ⟨[3968, 120, 2116, 1058, 518, 261, 131], fun _ h => c614 h⟩

private theorem c615 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 518, 261, 67]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s615 : Shard := ⟨[3968, 120, 2116, 1058, 518, 261, 67], fun _ h => c615 h⟩

private theorem c616 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 518, 261, 19]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s616 : Shard := ⟨[3968, 120, 2116, 1058, 518, 261, 19], fun _ h => c616 h⟩

private theorem c617 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 518, 67, 37]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s617 : Shard := ⟨[3968, 120, 2116, 1058, 518, 67, 37], fun _ h => c617 h⟩

private theorem c618 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 518, 67, 21]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s618 : Shard := ⟨[3968, 120, 2116, 1058, 518, 67, 21], fun _ h => c618 h⟩

private theorem c619 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 518, 21, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s619 : Shard := ⟨[3968, 120, 2116, 1058, 518, 21, 11], fun _ h => c619 h⟩

private theorem c620 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 517, 259, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm

private def s620 : Shard := ⟨[3968, 120, 2116, 1058, 517, 259, 22], fun _ h => c620 h⟩

private theorem c621 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 517, 67, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm

private def s621 : Shard := ⟨[3968, 120, 2116, 1058, 517, 67, 22], fun _ h => c621 h⟩

private theorem c622 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 517, 22, 11]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm

private def s622 : Shard := ⟨[3968, 120, 2116, 1058, 517, 22, 11], fun _ h => c622 h⟩

private theorem c623 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 67, 37, 22]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm

private def s623 : Shard := ⟨[3968, 120, 2116, 1058, 67, 37, 22], fun _ h => c623 h⟩

private theorem c624 {all : List Nat} (hm : all ∈ completions 3 [3968, 120, 2116, 1058, 67, 22, 13]) : PaintCertificate all.tail :=
  checkedPrefix_sound shardChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm

private def s624 : Shard := ⟨[3968, 120, 2116, 1058, 67, 22, 13], fun _ h => c624 h⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def shards : List Shard := [
  s000, s001, s002, s003, s004, s005, s006, s007, s008, s009, s010, s011,
  s012, s013, s014, s015, s016, s017, s018, s019, s020, s021, s022, s023,
  s024, s025, s026, s027, s028, s029, s030, s031, s032, s033, s034, s035,
  s036, s037, s038, s039, s040, s041, s042, s043, s044, s045, s046, s047,
  s048, s049, s050, s051, s052, s053, s054, s055, s056, s057, s058, s059,
  s060, s061, s062, s063, s064, s065, s066, s067, s068, s069, s070, s071,
  s072, s073, s074, s075, s076, s077, s078, s079, s080, s081, s082, s083,
  s084, s085, s086, s087, s088, s089, s090, s091, s092, s093, s094, s095,
  s096, s097, s098, s099, s100, s101, s102, s103, s104, s105, s106, s107,
  s108, s109, s110, s111, s112, s113, s114, s115, s116, s117, s118, s119,
  s120, s121, s122, s123, s124, s125, s126, s127, s128, s129, s130, s131,
  s132, s133, s134, s135, s136, s137, s138, s139, s140, s141, s142, s143,
  s144, s145, s146, s147, s148, s149, s150, s151, s152, s153, s154, s155,
  s156, s157, s158, s159, s160, s161, s162, s163, s164, s165, s166, s167,
  s168, s169, s170, s171, s172, s173, s174, s175, s176, s177, s178, s179,
  s180, s181, s182, s183, s184, s185, s186, s187, s188, s189, s190, s191,
  s192, s193, s194, s195, s196, s197, s198, s199, s200, s201, s202, s203,
  s204, s205, s206, s207, s208, s209, s210, s211, s212, s213, s214, s215,
  s216, s217, s218, s219, s220, s221, s222, s223, s224, s225, s226, s227,
  s228, s229, s230, s231, s232, s233, s234, s235, s236, s237, s238, s239,
  s240, s241, s242, s243, s244, s245, s246, s247, s248, s249, s250, s251,
  s252, s253, s254, s255, s256, s257, s258, s259, s260, s261, s262, s263,
  s264, s265, s266, s267, s268, s269, s270, s271, s272, s273, s274, s275,
  s276, s277, s278, s279, s280, s281, s282, s283, s284, s285, s286, s287,
  s288, s289, s290, s291, s292, s293, s294, s295, s296, s297, s298, s299,
  s300, s301, s302, s303, s304, s305, s306, s307, s308, s309, s310, s311,
  s312, s313, s314, s315, s316, s317, s318, s319, s320, s321, s322, s323,
  s324, s325, s326, s327, s328, s329, s330, s331, s332, s333, s334, s335,
  s336, s337, s338, s339, s340, s341, s342, s343, s344, s345, s346, s347,
  s348, s349, s350, s351, s352, s353, s354, s355, s356, s357, s358, s359,
  s360, s361, s362, s363, s364, s365, s366, s367, s368, s369, s370, s371,
  s372, s373, s374, s375, s376, s377, s378, s379, s380, s381, s382, s383,
  s384, s385, s386, s387, s388, s389, s390, s391, s392, s393, s394, s395,
  s396, s397, s398, s399, s400, s401, s402, s403, s404, s405, s406, s407,
  s408, s409, s410, s411, s412, s413, s414, s415, s416, s417, s418, s419,
  s420, s421, s422, s423, s424, s425, s426, s427, s428, s429, s430, s431,
  s432, s433, s434, s435, s436, s437, s438, s439, s440, s441, s442, s443,
  s444, s445, s446, s447, s448, s449, s450, s451, s452, s453, s454, s455,
  s456, s457, s458, s459, s460, s461, s462, s463, s464, s465, s466, s467,
  s468, s469, s470, s471, s472, s473, s474, s475, s476, s477, s478, s479,
  s480, s481, s482, s483, s484, s485, s486, s487, s488, s489, s490, s491,
  s492, s493, s494, s495, s496, s497, s498, s499, s500, s501, s502, s503,
  s504, s505, s506, s507, s508, s509, s510, s511, s512, s513, s514, s515,
  s516, s517, s518, s519, s520, s521, s522, s523, s524, s525, s526, s527,
  s528, s529, s530, s531, s532, s533, s534, s535, s536, s537, s538, s539,
  s540, s541, s542, s543, s544, s545, s546, s547, s548, s549, s550, s551,
  s552, s553, s554, s555, s556, s557, s558, s559, s560, s561, s562, s563,
  s564, s565, s566, s567, s568, s569, s570, s571, s572, s573, s574, s575,
  s576, s577, s578, s579, s580, s581, s582, s583, s584, s585, s586, s587,
  s588, s589, s590, s591, s592, s593, s594, s595, s596, s597, s598, s599,
  s600, s601, s602, s603, s604, s605, s606, s607, s608, s609, s610, s611,
  s612, s613, s614, s615, s616, s617, s618, s619, s620, s621, s622, s623,
  s624]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem shards_exact : roots 5 [3968, 120] = shards.map Shard.blocks := by
  rw [← fastRoots_eq]
  decide +kernel

end E19DisjointQuad

open E19DisjointQuad

open private Shape.lo Shape.hi Shape.noQuad from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro tail hs hm
  have hlo := Shape.lo hs
  have hhi := Shape.hi hs
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo hhi
  have hnine : tail.length ≤ 8 := by
    by_contra! hn
    have hlen : ([3968, 120] ++ tail).length = 11 := by
      simp only [List.cons_append, List.nil_append, List.length_cons]
      omega
    exact Shape.noQuad hs hlen 120 (by simp) (by decide)
  obtain ⟨pre, hp, hmem⟩ := exists_prefix hs hm rfl (m := 5) (n := 3) (by omega) hnine
  rw [shards_exact] at hp
  obtain ⟨shard, _, rfl⟩ := List.mem_map.mp hp
  exact shard.covered _ hmem
