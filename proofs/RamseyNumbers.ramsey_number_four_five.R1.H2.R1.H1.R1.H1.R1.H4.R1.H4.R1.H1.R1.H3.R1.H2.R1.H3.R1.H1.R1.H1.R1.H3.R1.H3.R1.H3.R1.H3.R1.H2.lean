import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

namespace PC
open Finset SimpleGraph

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv


private def vertex (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

private theorem vertex_val (i : Fin 24) : vertex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private def edgeBit (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private def m8Word : Nat := 15062688

private def ev (u v : Nat) : Nat :=
  let a := min u v
  let b := max u v
  if a == 1 && 2 ≤ b && b < 10 then b - 2
  else if 1 ≤ a && a < 10 && 10 ≤ b && b < 24 then 8 + (a - 1) * 14 + (b - 10)
  else 134 + (a - 10) * 7 + (b - 17)

private def isFreePair (u v : Nat) : Bool :=
  let a := min u v
  let b := max u v
  (a == 1 && 2 ≤ b && b < 10) ||
  (1 ≤ a && a < 10 && 10 ≤ b && b < 24) ||
  (10 ≤ a && a < 17 && 17 ≤ b && b < 24)

private def freeEdgeList : List (Nat × Nat) := [(1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (1,20), (1,21), (1,22), (1,23), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (3,10), (3,11), (3,12), (3,13), (3,14), (3,15), (3,16), (3,17), (3,18), (3,19), (3,20), (3,21), (3,22), (3,23), (4,10), (4,11), (4,12), (4,13), (4,14), (4,15), (4,16), (4,17), (4,18), (4,19), (4,20), (4,21), (4,22), (4,23), (5,10), (5,11), (5,12), (5,13), (5,14), (5,15), (5,16), (5,17), (5,18), (5,19), (5,20), (5,21), (5,22), (5,23), (6,10), (6,11), (6,12), (6,13), (6,14), (6,15), (6,16), (6,17), (6,18), (6,19), (6,20), (6,21), (6,22), (6,23), (7,10), (7,11), (7,12), (7,13), (7,14), (7,15), (7,16), (7,17), (7,18), (7,19), (7,20), (7,21), (7,22), (7,23), (8,10), (8,11), (8,12), (8,13), (8,14), (8,15), (8,16), (8,17), (8,18), (8,19), (8,20), (8,21), (8,22), (8,23), (9,10), (9,11), (9,12), (9,13), (9,14), (9,15), (9,16), (9,17), (9,18), (9,19), (9,20), (9,21), (9,22), (9,23), (10,17), (10,18), (10,19), (10,20), (10,21), (10,22), (10,23), (11,17), (11,18), (11,19), (11,20), (11,21), (11,22), (11,23), (12,17), (12,18), (12,19), (12,20), (12,21), (12,22), (12,23), (13,17), (13,18), (13,19), (13,20), (13,21), (13,22), (13,23), (14,17), (14,18), (14,19), (14,20), (14,21), (14,22), (14,23), (15,17), (15,18), (15,19), (15,20), (15,21), (15,22), (15,23), (16,17), (16,18), (16,19), (16,20), (16,21), (16,22), (16,23)]

private theorem ev_lt (u v : Fin 24) (h : isFreePair u.val v.val = true) : ev u.val v.val < 183 := by
  have chk : ∀ u v : Fin 24, isFreePair u.val v.val = true → ev u.val v.val < 183 := by decide
  exact chk u v h

private theorem ev_spec (u v : Fin 24) (h : isFreePair u.val v.val = true) :
    freeEdgeList[ev u.val v.val]? = some (min u.val v.val, max u.val v.val) := by
  have chk : ∀ u v : Fin 24, isFreePair u.val v.val = true →
      freeEdgeList[ev u.val v.val]? = some (min u.val v.val, max u.val v.val) := by decide
  exact chk u v h

private def assignment0 (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (k : Nat) : Bool :=
  match freeEdgeList[k]? with
  | none => false
  | some (i, j) => decide (G.Adj (vertex i) (vertex j))

private theorem assignment0_ev (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    {u v : Nat} (hu : u < 24) (hv : v < 24) (hf : isFreePair u v = true) :
    assignment0 G (ev u v) = decide (G.Adj (vertex u) (vertex v)) := by
  have hsp := ev_spec ⟨u, hu⟩ ⟨v, hv⟩ hf
  simp only [assignment0, hsp]
  by_cases hle : u ≤ v
  · simp [min_eq_left hle, max_eq_right hle]
  · have hle' : v ≤ u := by omega
    simp only [min_eq_right hle', max_eq_left hle']
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using G.adj_comm (vertex v) (vertex u))

private def isFixed (aw bw u v : Nat) : Option Bool :=
  let a := min u v
  let b := max u v
  if a == 0 then
    if b == 1 then some true
    else if b < 10 then some false
    else if b < 17 then some true
    else some false
  else if 2 ≤ a && a < 10 && b < 10 then some (edgeBit m8Word (a - 2) (b - 2))
  else if 10 ≤ a && a < 17 && b < 17 then some (edgeBit aw (a - 10) (b - 10))
  else if 17 ≤ a && a < 24 && b < 24 then some (edgeBit bw (a - 17) (b - 17))
  else none

private def degWord (n w x : Nat) : Nat :=
  (List.range n).foldl (fun acc y => if edgeBit w x y then acc + 1 else acc) 0

private def popCount (n m : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if m.testBit i then acc + 1 else acc) 0

private def orMask (n m : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => if m.testBit i then acc ||| f i else acc) 0

private def h3ClausePos : Nat := 0x3f80fe03f80fe03f80fe03f80fe0000000

private lemma h3ClausePos_testBit (x : Fin 8) (k : Fin 7) :
    h3ClausePos.testBit (ev (2 + x.val) (17 + k.val)) = true := by
  have chk : ∀ x : Fin 8, ∀ k : Fin 7, h3ClausePos.testBit (ev (2 + x.val) (17 + k.val)) = true := by
    decide
  exact chk x k

private def addPair (aw bw u v : Nat) (want : Bool) (acc : Nat) : Option Nat :=
  match isFixed aw bw u v with
  | some b => if b == want then none else some acc
  | none => some (acc ||| (1 <<< ev u v))

private def addPairs (aw bw : Nat) (ps : List (Nat × Nat)) (want : Bool) : Option Nat :=
  ps.foldlM (fun acc p => addPair aw bw p.1 p.2 want acc) 0

private def decodeK4 (aw bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := (tag >>> 3) % 32
  let v1 := (tag >>> 8) % 32
  let v2 := (tag >>> 13) % 32
  let v3 := (tag >>> 18) % 32
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < 24 then
    (addPairs aw bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] false).map (fun neg => (0, neg))
  else none

private def decodeI5 (aw bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := (tag >>> 3) % 32
  let v1 := (tag >>> 8) % 32
  let v2 := (tag >>> 13) % 32
  let v3 := (tag >>> 18) % 32
  let v4 := (tag >>> 23) % 32
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < v4 && v4 < 24 then
    (addPairs aw bw [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)] true).map (fun pos => (pos, 0))
  else none

private def decodeI4R (aw bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := 10 + (tag >>> 3) % 16
  let v1 := 10 + (tag >>> 7) % 16
  let v2 := 10 + (tag >>> 11) % 16
  let v3 := 10 + (tag >>> 15) % 16
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < 24 then
    (addPairs aw bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] true).map (fun pos => (pos, 0))
  else none

private def decodeComb (aw bw tag : Nat) : Option (Nat × Nat) :=
  let sub := (tag >>> 3) % 32
  let a := (tag >>> 8) % 16
  let mask := (tag >>> 12) % 16384
  let b := (tag >>> 26) % 8
  if sub == 0 then
    if a < b && b < 8 && edgeBit m8Word a b then some (0, (1 <<< ev 1 (2 + a)) ||| (1 <<< ev 1 (2 + b))) else none
  else if sub == 1 then
    if popCount 8 mask == 4 then some (0, orMask 8 mask (fun i => 1 <<< ev 1 (2 + i))) else none
  else if sub == 2 then
    if popCount 7 mask == 4 then some (0, orMask 7 mask (fun i => 1 <<< ev 1 (10 + i))) else none
  else if sub == 3 then
    if a < 7 && popCount 9 mask == 8 then some (0, orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a))) else none
  else if sub == 4 then
    if 1 ≤ a && a < 10 && popCount 14 mask == 9 then some (0, orMask 14 mask (fun k => 1 <<< ev a (10 + k))) else none
  else if sub == 5 then
    if a < 7 && popCount 9 mask == 8 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (17 + a)), 0) else none
  else if sub == 6 then
    if a < 7 && popCount 9 mask == 9 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a)), 0) else none
  else if sub == 7 then
    if a < 8 then
      let dm := degWord 8 m8Word a
      let need := if 7 > dm + 1 then 7 - dm - 1 else 0
      if need > 0 && popCount 14 mask == 14 - need + 1 then some (orMask 14 mask (fun k => 1 <<< ev (2 + a) (10 + k)), 0) else none
    else none
  else if sub == 8 then
    if a < 8 then
      let dm := degWord 8 m8Word a
      let need := if 7 > dm then 7 - dm else 0
      if need > 0 && popCount 14 mask == 14 - need + 1 then some ((1 <<< ev 1 (2 + a)) ||| orMask 14 mask (fun k => 1 <<< ev (2 + a) (10 + k)), 0) else none
    else none
  else if sub == 9 then
    if a < 7 then
      let da := degWord 7 aw a
      let need := if 5 > da then 5 - da else 0
      if need > 0 && popCount 7 mask == 7 - need + 1 then some (orMask 7 mask (fun k => 1 <<< ev (10 + a) (17 + k)), 0) else none
    else none
  else if sub == 12 then
    if a < 7 then
      let db := degWord 7 bw a
      let need := if 5 > db then 5 - db else 0
      if need > 0 && popCount 7 mask == 7 - need + 1 then some (orMask 7 mask (fun k => 1 <<< ev (17 + a) (10 + k)), 0) else none
    else none
  else if sub == 15 then
    if a == 0 && mask == 0 && b == 0 then some (h3ClausePos, 0) else none
  else if sub == 16 then
    if a < b && b < 8 && edgeBit m8Word a b && popCount 7 mask == 4 then
      some (0, orMask 7 mask (fun k => (1 <<< ev (2 + a) (10 + k)) ||| (1 <<< ev (2 + b) (10 + k)))) else none
  else if sub == 17 then
    if a < b && b < 8 && edgeBit m8Word a b && popCount 7 mask == 4 then
      some (0, orMask 7 mask (fun k => (1 <<< ev (2 + a) (17 + k)) ||| (1 <<< ev (2 + b) (17 + k)))) else none
  else none

private def freeEdgesSym : List (Nat × Nat) := [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17), (2,17), (3,17), (4,17), (5,17), (6,17), (7,17), (8,17), (9,17), (1,17), (10,18), (11,18), (12,18), (13,18), (14,18), (15,18), (16,18), (2,18), (3,18), (4,18), (5,18), (6,18), (7,18), (8,18), (9,18), (1,18), (10,19), (11,19), (12,19), (13,19), (14,19), (15,19), (16,19), (2,19), (3,19), (4,19), (5,19), (6,19), (7,19), (8,19), (9,19), (1,19), (10,20), (11,20), (12,20), (13,20), (14,20), (15,20), (16,20), (2,20), (3,20), (4,20), (5,20), (6,20), (7,20), (8,20), (9,20), (1,20), (10,21), (11,21), (12,21), (13,21), (14,21), (15,21), (16,21), (2,21), (3,21), (4,21), (5,21), (6,21), (7,21), (8,21), (9,21), (1,21), (10,22), (11,22), (12,22), (13,22), (14,22), (15,22), (16,22), (2,22), (3,22), (4,22), (5,22), (6,22), (7,22), (8,22), (9,22), (1,22), (10,23), (11,23), (12,23), (13,23), (14,23), (15,23), (16,23), (2,23), (3,23), (4,23), (5,23), (6,23), (7,23), (8,23), (9,23), (1,23), (2,10), (3,10), (4,10), (5,10), (6,10), (7,10), (8,10), (9,10), (1,10), (2,11), (3,11), (4,11), (5,11), (6,11), (7,11), (8,11), (9,11), (1,11), (2,12), (3,12), (4,12), (5,12), (6,12), (7,12), (8,12), (9,12), (1,12), (2,13), (3,13), (4,13), (5,13), (6,13), (7,13), (8,13), (9,13), (1,13), (2,14), (3,14), (4,14), (5,14), (6,14), (7,14), (8,14), (9,14), (1,14), (2,15), (3,15), (4,15), (5,15), (6,15), (7,15), (8,15), (9,15), (1,15), (2,16), (3,16), (4,16), (5,16), (6,16), (7,16), (8,16), (9,16), (1,16), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9)]

private def applyPermV (kind : Nat) (perm : List Nat) (x : Nat) : Nat :=
  if kind == 0 && 2 ≤ x && x < 10 then 2 + perm.getD (x - 2) (x - 2)
  else if kind == 1 && 10 ≤ x && x < 17 then 10 + perm.getD (x - 10) (x - 10)
  else if kind == 2 && 17 ≤ x && x < 24 then 17 + perm.getD (x - 17) (x - 17)
  else x

private def takePairs (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim : Nat) : List (Nat × Nat) :=
  freeEdges.foldl (fun acc pr =>
    if acc.length ≥ dLim then acc
    else
      let u := ev pr.1 pr.2
      let v := ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)
      if u != v then acc ++ [(u, v)] else acc) []

private def symSpecGo : List (Nat × Nat) → Option Nat → Nat → List (Nat × Nat) → List (Nat × Nat) × Nat
  | [], _, nv, acc => (acc.reverse, nv)
  | (u, v) :: [], prev, nv, acc =>
    let pneg := match prev with | none => 0 | some p => 1 <<< p
    let c0 := (1 <<< v, pneg ||| (1 <<< u))
    ((c0 :: acc).reverse, nv)
  | (u, v) :: r :: rs, prev, nv, acc =>
    let pneg := match prev with | none => 0 | some p => 1 <<< p
    let c0 := (1 <<< v, pneg ||| (1 <<< u))
    let e := nv
    let c1 := (1 <<< e, pneg ||| (1 <<< u) ||| (1 <<< v))
    let c2 := ((1 <<< u) ||| (1 <<< v) ||| (1 <<< e), pneg)
    symSpecGo (r :: rs) (some e) (nv + 1) (c2 :: c1 :: c0 :: acc)

private def symSpecClauses (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim : Nat) (nv : Nat) : List (Nat × Nat) × Nat :=
  symSpecGo (takePairs kind perm freeEdges dLim) none nv []

private def symClauses (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat)) (freeEdges : List (Nat × Nat)) (dLim : Nat) (nv0 : Nat) : List (Nat × Nat) :=
  (specs.foldl (fun (acc, nv) (kind, idx) =>
    let auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    let perm := auts.getD idx []
    let (cls, nv') := symSpecClauses kind perm freeEdges dLim nv
    (acc ++ cls, nv')) ([], nv0)).1

private def isAutWord (n w : Nat) (p : List Nat) : Bool :=
  p.length == n &&
  (List.range n).all (fun i => p.getD i n < n) &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    (i == j || p.getD i n != p.getD j n) &&
    (edgeBit w i j == edgeBit w (p.getD i n) (p.getD j n)))

private def decodeOne (aw bw : Nat) (symArr : Array (Nat × Nat)) (cubeCls : List (Nat × Nat)) (tag : Nat) : Option (Nat × Nat) :=
  match tag % 8 with
  | 0 => decodeK4 aw bw tag
  | 1 => decodeI5 aw bw tag
  | 2 => decodeI4R aw bw tag
  | 3 => decodeComb aw bw tag
  | 4 => symArr[tag >>> 3]?
  | 5 => let cl := (1 <<< (tag >>> 3), 0); if cl ∈ cubeCls then some cl else none
  | 6 => let cl := (0, 1 <<< (tag >>> 3)); if cl ∈ cubeCls then some cl else none
  | _ => none

private def unpackTagsAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc =>
    let t := w % 4294967296
    if t == 0 then acc
    else unpackTagsAux k (w >>> 32) (t :: acc)

private def decodeTags (aw bw : Nat) (symCls cubeCls : List (Nat × Nat)) (packed : List Nat) : Option (List (Nat × Nat)) :=
  let symArr := symCls.toArray
  let tags := (packed.foldl (fun acc w => unpackTagsAux 4 w acc) []).reverse
  tags.mapM (decodeOne aw bw symArr cubeCls)

private def checkLeaf (aw bw : Nat) (symCls cubeCls : List (Nat × Nat))
    (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  match decodeTags aw bw symCls cubeCls packedTags with
  | none => false
  | some cs =>
    match loadTree depth cs with
    | none => false
    | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

private inductive CTree where
  | leaf (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat)
  | node (v : Nat) (pos neg : CTree)

private def checkTreeAux (aw bw : Nat) (symCls : List (Nat × Nat)) (cube : List (Nat × Nat)) : CTree → Bool
  | .leaf d b m pc st fl pt ch => checkLeaf aw bw symCls cube d b m pc st fl pt ch
  | .node v pos neg =>
    checkTreeAux aw bw symCls ((1 <<< v, 0) :: cube) pos &&
    checkTreeAux aw bw symCls ((0, 1 <<< v) :: cube) neg

private def checkSymLeaf (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  let symCls := symClauses autsM autsA autsB specs freeEdgesSym 12 183
  checkLeaf aw bw symCls cube depth bits mask perChunkM1 steps fuel packedTags chunks

private def checkSymTree (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (tr : CTree) : Bool :=
  let symCls := symClauses autsM autsA autsB specs freeEdgesSym 12 183
  checkTreeAux aw bw symCls cube tr

private def checkCore (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  autsM.all (isAutWord 8 m8Word) &&
  autsA.all (isAutWord 7 aw) &&
  autsB.all (isAutWord 7 bw) &&
  checkSymLeaf aw bw autsM autsA autsB specs cube depth bits mask perChunkM1 steps fuel packedTags chunks

private def checkTree (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (tr : CTree) : Bool :=
  autsM.all (isAutWord 8 m8Word) &&
  autsA.all (isAutWord 7 aw) &&
  autsB.all (isAutWord 7 bw) &&
  checkSymTree aw bw autsM autsA autsB specs cube tr

private lemma testBit_one_shiftLeft (v w : Nat) : (1 <<< v).testBit w = decide (v = w) :=
  testBit_bit v w

private lemma land_shift_zero_of_ne {u v : Nat} (hne : u ≠ v) : (1 <<< u) &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_one_shiftLeft, testBit_one_shiftLeft, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]

private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp

private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)

private lemma orMask_foldl_testBit {f : Nat → Nat} {v : Nat} :
    ∀ (xs : List Nat) (acc : Nat) (m : Nat),
      ((xs.foldl (fun a i => if m.testBit i then a ||| f i else a) acc).testBit v = true ↔
        acc.testBit v = true ∨ ∃ i ∈ xs, m.testBit i = true ∧ (f i).testBit v = true)
  | [], acc, m => by simp
  | x :: xs, acc, m => by
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hx
    · rw [orMask_foldl_testBit xs (acc ||| f x) m, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((ha | hfx) | ⟨i, hi, hm, hfi⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, Or.inl rfl, hx, hfx⟩
        · exact Or.inr ⟨i, Or.inr hi, hm, hfi⟩
      · rintro (ha | ⟨i, rfl | hi, hm, hfi⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hfi)
        · exact Or.inr ⟨i, hi, hm, hfi⟩
    · rw [orMask_foldl_testBit xs acc m]
      constructor
      · rintro (ha | ⟨i, hi, hm, hfi⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨i, Or.inr hi, hm, hfi⟩
      · rintro (ha | ⟨i, rfl | hi, hm, hfi⟩)
        · exact Or.inl ha
        · exact absurd hm (by simp [hx])
        · exact Or.inr ⟨i, hi, hm, hfi⟩

private lemma orMask_testBit {n m : Nat} {f : Nat → Nat} {v : Nat} :
    (orMask n m f).testBit v = true ↔ ∃ i < n, m.testBit i = true ∧ (f i).testBit v = true := by
  unfold orMask
  rw [orMask_foldl_testBit]
  simp [List.mem_range]

private lemma popCount_foldl_eq (m : Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun a i => if m.testBit i then a + 1 else a) acc =
        acc + (xs.filter (fun i => m.testBit i)).length
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    split_ifs with hx
    · rw [popCount_foldl_eq m xs (acc + 1), List.length_cons]; omega
    · rw [popCount_foldl_eq m xs acc]

private lemma popCount_eq (n m : Nat) :
    popCount n m = ((List.range n).filter (fun i => m.testBit i)).length := by
  unfold popCount
  rw [popCount_foldl_eq m (List.range n) 0, Nat.zero_add]

-- Model & Graph soundness for H3
private structure Model (aw bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] : Prop where
  noK4 : G.CliqueFree 4
  noI5 : Gᶜ.CliqueFree 5
  noTri : ∀ S ⊆ univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S
  outR : ∀ S ⊆ univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S
  adj01 : G.Adj 0 1
  not0M : ∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x
  degL : ∀ v : Fin 24, v.val < 10 →
    1 ≤ ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj v)).card ∧
    ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj v)).card ≤ 4 ∧
    ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj v)).card ≤ 8 ∧
    7 ≤ G.degree v
  degR : ∀ u : Fin 24, 10 ≤ u.val →
    5 ≤ ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ∧
    ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ≤ 8 ∧
    2 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ∧
    ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ≤ 8 ∧
    7 ≤ G.degree u ∧ G.degree u ≤ 13
  common01 : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3
  hex_x : ∃ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 ∧
    8 ≤ ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card
  yes0A : ∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩
  not0B : ∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩
  pinM : ∀ i j : Fin 8, i < j →
    (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ m8Word.testBit (j.val*(j.val-1)/2+i.val) = true)
  pinA : ∀ i j : Fin 7, i < j →
    (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ aw.testBit (j.val*(j.val-1)/2+i.val) = true)
  pinB : ∀ i j : Fin 7, i < j →
    (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ bw.testBit (j.val*(j.val-1)/2+i.val) = true)

private theorem isFixed_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {u v : Nat} (hu : u < 24) (hv : v < 24) (huv : u ≠ v)
    {b : Bool} (hf : isFixed aw bw u v = some b) :
    G.Adj (vertex u) (vertex v) ↔ b = true := by
  wlog hle : u ≤ v generalizing u v with H
  · rw [G.adj_comm]
    have hf' : isFixed aw bw v u = some b := by simpa only [isFixed, min_comm, max_comm] using hf
    exact H hv hu huv.symm hf' (by omega)
  have adj_block : ∀ (start size w : Nat) (hsz : start + size ≤ 24)
      (hpin : ∀ i j : Fin size, i < j →
        (G.Adj ⟨start + i.val, by omega⟩ ⟨start + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true))
      {x y : Nat} (hx1 : start ≤ x) (hx2 : x < start + size) (hy1 : start ≤ y) (hy2 : y < start + size) (hxy : x ≠ y),
      G.Adj (vertex x) (vertex y) ↔ edgeBit w (x - start) (y - start) = true := by
    intro start size w hsz hpin x y hx1 hx2 hy1 hy2 hxy
    have e1 : vertex x = ⟨start + (x - start), by omega⟩ := by ext; simp [vertex]; omega
    have e2 : vertex y = ⟨start + (y - start), by omega⟩ := by ext; simp [vertex]; omega
    rw [e1, e2]
    rcases lt_trichotomy (x - start) (y - start) with hlt | heq | hgt
    · have h1 := hpin ⟨x - start, by omega⟩ ⟨y - start, by omega⟩ hlt
      unfold edgeBit
      have hne : (x - start != y - start) = true := bne_iff_ne.mpr (by omega)
      rw [hne, Bool.true_and, max_eq_right hlt.le, min_eq_left hlt.le]
      exact h1
    · omega
    · rw [G.adj_comm]
      have h1 := hpin ⟨y - start, by omega⟩ ⟨x - start, by omega⟩ hgt
      unfold edgeBit
      have hne : (x - start != y - start) = true := bne_iff_ne.mpr (by omega)
      rw [hne, Bool.true_and, max_eq_left hgt.le, min_eq_right hgt.le]
      exact h1
  have hlt : u < v := Nat.lt_of_le_of_ne hle huv
  have hmin : min u v = u := min_eq_left hle
  have hmax : max u v = v := max_eq_right hle
  unfold isFixed at hf
  rw [hmin, hmax] at hf
  dsimp only at hf
  split_ifs at hf with h0 hv1 hv10 hv17 hM8 hA hB
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    have hv1' : v = 1 := beq_iff_eq.mp hv1
    subst hv1'
    injection hf with hb; subst hb
    simpa [vertex] using hM.adj01
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    injection hf with hb; subst hb
    have hv1' : v ≠ 1 := fun h => by simp [h] at hv1
    have h1 : 2 ≤ v := by omega
    have e0 : vertex 0 = 0 := rfl
    have ev' : vertex v = ⟨v, hv⟩ := by ext; simp [vertex]; omega
    rw [e0, ev']
    have := hM.not0M ⟨v, hv⟩ h1 hv10
    simp [this]
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    injection hf with hb; subst hb
    have e0 : vertex 0 = 0 := rfl
    have hv10' : 10 ≤ v := Nat.le_of_not_lt hv10
    have ev' : vertex v = ⟨10 + (v - 10), by omega⟩ := by ext; simp [vertex]; omega
    rw [e0, ev']
    simpa using hM.yes0A ⟨v - 10, by omega⟩
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    injection hf with hb; subst hb
    have hv17' : 17 ≤ v := Nat.le_of_not_lt hv17
    have e0 : vertex 0 = 0 := rfl
    have ev' : vertex v = ⟨17 + (v - 17), by omega⟩ := by ext; simp [vertex]; omega
    rw [e0, ev']
    simpa using hM.not0B ⟨v - 17, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hM8
    injection hf with hb; subst hb
    exact adj_block 2 8 m8Word (by omega) hM.pinM hM8.1.1 hM8.1.2 (by omega) hM8.2 huv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
    injection hf with hb; subst hb
    exact adj_block 10 7 aw (by omega) hM.pinA hA.1.1 hA.1.2 (by omega) hA.2 huv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
    injection hf with hb; subst hb
    exact adj_block 17 7 bw (by omega) hM.pinB hB.1.1 hB.1.2 (by omega) hB.2 huv

private lemma isFixed_none_isFree {aw bw u v : Nat} (hu : u < 24) (hv : v < 24) (huv : u ≠ v)
    (hf : isFixed aw bw u v = none) : isFreePair u v = true := by
  wlog hle : u ≤ v generalizing u v with H
  · rw [show isFreePair u v = isFreePair v u by simp [isFreePair, min_comm, max_comm]]
    exact H hv hu huv.symm (by simpa [isFixed, min_comm, max_comm] using hf) (by omega)
  have hlt : u < v := Nat.lt_of_le_of_ne hle huv
  have hmin : min u v = u := min_eq_left hle
  have hmax : max u v = v := max_eq_right hle
  unfold isFixed at hf
  rw [hmin, hmax] at hf
  dsimp only at hf
  unfold isFreePair
  rw [hmin, hmax]
  dsimp only
  by_cases h0 : u = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hf
    split_ifs at hf
  · have hne0 : (u == 0) = false := beq_false_of_ne h0
    rw [if_neg (by simp [hne0])] at hf
    by_cases hv10 : v < 10
    · by_cases hu1 : u = 1
      · subst hu1
        have hge2 : 2 ≤ v := by omega
        simp [hge2, hv10]
      · have hM' : (2 ≤ u && u < 10 && v < 10) = true := by simp; omega
        rw [if_pos hM'] at hf; cases hf
    · have hM' : (2 ≤ u && u < 10 && v < 10) = false := by simp; omega
      rw [if_neg (by simp [hM'])] at hf
      by_cases hu10 : u < 10
      · have hfree : (1 ≤ u && u < 10 && 10 ≤ v && v < 24) = true := by simp; omega
        simp [hfree]
      · by_cases hv17 : v < 17
        · have hA' : (10 ≤ u && u < 17 && v < 17) = true := by simp; omega
          rw [if_pos hA'] at hf; cases hf
        · by_cases hu17 : u < 17
          · have hfree : (10 ≤ u && u < 17 && 17 ≤ v && v < 24) = true := by simp; omega
            simp [hfree]
          · have hA' : (10 ≤ u && u < 17 && v < 17) = false := by simp; omega
            have hB' : (17 ≤ u && u < 24 && v < 24) = true := by simp; omega
            rw [if_neg (by simp [hA']), if_pos hB'] at hf; cases hf

private lemma addPair_mono {aw bw u v : Nat} {want : Bool} {acc acc' : Nat}
    (h : addPair aw bw u v want acc = some acc') :
    ∀ w, acc.testBit w = true → acc'.testBit w = true := by
  unfold addPair at h
  cases hfx : isFixed aw bw u v with
  | none =>
    rw [hfx] at h; injection h with heq; subst heq
    intro w hw; simp [Nat.testBit_or, hw]
  | some b =>
    rw [hfx] at h; dsimp only at h; split_ifs at h with hbw
    injection h with heq; subst heq
    intro w hw; exact hw

private lemma decide_eq_of_iff {P : Prop} [Decidable P] {b : Bool} (h : P ↔ b = true) :
    decide P = b := by
  cases b <;> simp_all

private theorem addPair_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {u v : Nat} (hu : u < 24) (hv : v < 24) (huv : u ≠ v) (want : Bool)
    {acc acc' : Nat} (hadd : addPair aw bw u v want acc = some acc')
    (hG : G.Adj (vertex u) (vertex v) ↔ want = true) :
    ∃ w, acc'.testBit w = true ∧ a w = want := by
  unfold addPair at hadd
  cases hfx : isFixed aw bw u v with
  | some b =>
    rw [hfx] at hadd
    dsimp only at hadd
    split_ifs at hadd with hbw
    have h1 := isFixed_sound hM hu hv huv hfx
    have : b = want := by cases b <;> cases want <;> simp_all
    exact absurd this (by intro he; simp [he] at hbw)
  | none =>
    rw [hfx] at hadd
    injection hadd with heq; subst heq
    have hfree := isFixed_none_isFree hu hv huv hfx
    have hlt := ev_lt ⟨u, hu⟩ ⟨v, hv⟩ hfree
    have hval := (ha _ hlt).trans (assignment0_ev G hu hv hfree)
    refine ⟨ev u v, ?_, ?_⟩
    · simp [Nat.testBit_or]
    · rw [hval]; exact decide_eq_of_iff hG

private lemma addPairs_foldlM_mono {aw bw : Nat} {want : Bool} :
    ∀ (ps : List (Nat × Nat)) (acc res : Nat),
      ps.foldlM (fun acc p => addPair aw bw p.1 p.2 want acc) acc = some res →
      ∀ w, acc.testBit w = true → res.testBit w = true
  | [], acc, res, h, w, hw => by simp at h; subst h; exact hw
  | p :: ps, acc, res, h, w, hw => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hp : addPair aw bw p.1 p.2 want acc with
    | none => rw [hp] at h; cases h
    | some acc1 =>
      rw [hp] at h
      exact addPairs_foldlM_mono ps acc1 res h w (addPair_mono hp w hw)

private lemma addPairs_foldlM_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {want : Bool} :
    ∀ (ps : List (Nat × Nat)) (acc res : Nat),
      ps.foldlM (fun acc p => addPair aw bw p.1 p.2 want acc) acc = some res →
      (∃ p ∈ ps, p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ want = true)) →
      ∃ w, res.testBit w = true ∧ a w = want
  | [], _, _, _, ⟨_, hmem, _⟩ => by cases hmem
  | p :: ps, acc, res, h, ⟨q, hq, hq1, hq2, hqne, hqG⟩ => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hp : addPair aw bw p.1 p.2 want acc with
    | none => rw [hp] at h; cases h
    | some acc1 =>
      rw [hp] at h
      rcases List.mem_cons.mp hq with rfl | hq'
      · obtain ⟨w, hw1, hw2⟩ := addPair_sound hM ha hq1 hq2 hqne want hp hqG
        exact ⟨w, addPairs_foldlM_mono ps acc1 res h w hw1, hw2⟩
      · exact addPairs_foldlM_sound hM ha ps acc1 res h ⟨q, hq', hq1, hq2, hqne, hqG⟩

private lemma vertex_ne_of_lt {u v : Nat} (hu : u < 24) (hv : v < 24) (h : u < v) :
    vertex u ≠ vertex v := by
  intro he
  have h1 := congrArg Fin.val he
  simp only [vertex, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1
  omega

private theorem decodeK4_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeK4 aw bw tag = some cl) : validCl a cl := by
  unfold decodeK4 at hd
  dsimp only at hd
  split_ifs at hd with hlt
  simp only [Option.map_eq_some_iff] at hd
  rcases hd with ⟨neg, hadd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  rcases hlt with ⟨⟨⟨hv01, hv12⟩, hv23⟩, hv3⟩
  set v0 := (tag >>> 3) % 32
  set v1 := (tag >>> 8) % 32
  set v2 := (tag >>> 13) % 32
  set v3 := (tag >>> 18) % 32
  have hps : ∃ p ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)],
      p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ false = true) := by
    by_contra hno
    have hget : ∀ x y : Nat, (x, y) ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] →
        x < 24 → y < 24 → x ≠ y → G.Adj (vertex x) (vertex y) := by
      intro x y hm hx hy hne
      by_contra hf
      exact hno ⟨(x, y), hm, hx, hy, hne, by simp [hf]⟩
    have h01 := hget v0 v1 (by simp) (by omega) (by omega) (by omega)
    have h02 := hget v0 v2 (by simp) (by omega) (by omega) (by omega)
    have h03 := hget v0 v3 (by simp) (by omega) (by omega) (by omega)
    have h12 := hget v1 v2 (by simp) (by omega) (by omega) (by omega)
    have h13 := hget v1 v3 (by simp) (by omega) (by omega) (by omega)
    have h23 := hget v2 v3 (by simp) (by omega) (by omega) (by omega)
    let S : Finset (Fin 24) := {vertex v0, vertex v1, vertex v2, vertex v3}
    have hn0 : vertex v0 ∉ ({vertex v1, vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv01,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v2),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v3)]
    have hn1 : vertex v1 ∉ ({vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv12,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v3)]
    have hn2 : vertex v2 ∉ ({vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv23]
    have hcard : S.card = 4 := by
      simp only [S, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_singleton]
    have hp : (S : Set (Fin 24)).Pairwise G.Adj := by
      intro x hx y hy hxy
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
        exact h01.symm | exact h02.symm | exact h03.symm |
        exact h12.symm | exact h13.symm | exact h23.symm
    exact hM.noK4 S ⟨hp, hcard⟩
  obtain ⟨w, hw1, hw2⟩ := addPairs_foldlM_sound hM ha _ 0 neg hadd hps
  exact ⟨by simp, w, Or.inr ⟨hw1, hw2⟩⟩

private theorem decodeI5_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI5 aw bw tag = some cl) : validCl a cl := by
  unfold decodeI5 at hd
  dsimp only at hd
  split_ifs at hd with hlt
  simp only [Option.map_eq_some_iff] at hd
  rcases hd with ⟨pos, hadd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  rcases hlt with ⟨⟨⟨⟨hv01, hv12⟩, hv23⟩, hv34⟩, hv4⟩
  set v0 := (tag >>> 3) % 32
  set v1 := (tag >>> 8) % 32
  set v2 := (tag >>> 13) % 32
  set v3 := (tag >>> 18) % 32
  set v4 := (tag >>> 23) % 32
  have hps : ∃ p ∈ [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)],
      p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ true = true) := by
    by_contra hno
    have hget : ∀ x y : Nat, (x, y) ∈ [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)] →
        x < 24 → y < 24 → x ≠ y → ¬ G.Adj (vertex x) (vertex y) := by
      intro x y hm hx hy hne h
      exact hno ⟨(x, y), hm, hx, hy, hne, by simp [h]⟩
    have h01 := hget v0 v1 (by simp) (by omega) (by omega) (by omega)
    have h02 := hget v0 v2 (by simp) (by omega) (by omega) (by omega)
    have h03 := hget v0 v3 (by simp) (by omega) (by omega) (by omega)
    have h04 := hget v0 v4 (by simp) (by omega) (by omega) (by omega)
    have h12 := hget v1 v2 (by simp) (by omega) (by omega) (by omega)
    have h13 := hget v1 v3 (by simp) (by omega) (by omega) (by omega)
    have h14 := hget v1 v4 (by simp) (by omega) (by omega) (by omega)
    have h23 := hget v2 v3 (by simp) (by omega) (by omega) (by omega)
    have h24 := hget v2 v4 (by simp) (by omega) (by omega) (by omega)
    have h34 := hget v3 v4 (by simp) (by omega) (by omega) (by omega)
    let S : Finset (Fin 24) := {vertex v0, vertex v1, vertex v2, vertex v3, vertex v4}
    have hn0 : vertex v0 ∉ ({vertex v1, vertex v2, vertex v3, vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv01,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v2),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v3),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v4)]
    have hn1 : vertex v1 ∉ ({vertex v2, vertex v3, vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv12,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v3),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v4)]
    have hn2 : vertex v2 ∉ ({vertex v3, vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv23,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v2 < v4)]
    have hn3 : vertex v3 ∉ ({vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv34]
    have hcard : S.card = 5 := by
      simp only [S, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn3, Finset.card_singleton]
    have hp : (S : Set (Fin 24)).Pairwise Gᶜ.Adj := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals (first | exact absurd rfl hxy | exact h01 | exact h02 | exact h03 | exact h04 | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | exact fun h => h01 h.symm | exact fun h => h02 h.symm | exact fun h => h03 h.symm | exact fun h => h04 h.symm | exact fun h => h12 h.symm | exact fun h => h13 h.symm | exact fun h => h14 h.symm | exact fun h => h23 h.symm | exact fun h => h24 h.symm | exact fun h => h34 h.symm)
    exact hM.noI5 S ⟨hp, hcard⟩
  obtain ⟨w, hw1, hw2⟩ := addPairs_foldlM_sound hM ha _ 0 pos hadd hps
  exact ⟨by simp, w, Or.inl ⟨hw1, hw2⟩⟩

private theorem decodeI4R_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI4R aw bw tag = some cl) : validCl a cl := by
  unfold decodeI4R at hd
  dsimp only at hd
  split_ifs at hd with hlt
  simp only [Option.map_eq_some_iff] at hd
  rcases hd with ⟨pos, hadd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  rcases hlt with ⟨⟨⟨hv01, hv12⟩, hv23⟩, hv3⟩
  set v0 := 10 + (tag >>> 3) % 16
  set v1 := 10 + (tag >>> 7) % 16
  set v2 := 10 + (tag >>> 11) % 16
  set v3 := 10 + (tag >>> 15) % 16
  have hv0_ge : 10 ≤ v0 := Nat.le_add_right _ _
  have hps : ∃ p ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)],
      p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ true = true) := by
    by_contra hno
    have hget : ∀ x y : Nat, (x, y) ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] →
        x < 24 → y < 24 → x ≠ y → ¬ G.Adj (vertex x) (vertex y) := by
      intro x y hm hx hy hne h
      exact hno ⟨(x, y), hm, hx, hy, hne, by simp [h]⟩
    have h01 := hget v0 v1 (by simp) (by omega) (by omega) (by omega)
    have h02 := hget v0 v2 (by simp) (by omega) (by omega) (by omega)
    have h03 := hget v0 v3 (by simp) (by omega) (by omega) (by omega)
    have h12 := hget v1 v2 (by simp) (by omega) (by omega) (by omega)
    have h13 := hget v1 v3 (by simp) (by omega) (by omega) (by omega)
    have h23 := hget v2 v3 (by simp) (by omega) (by omega) (by omega)
    let S : Finset (Fin 24) := {vertex v0, vertex v1, vertex v2, vertex v3}
    have hsub : S ⊆ univ.filter (fun v : Fin 24 => 10 ≤ v.val) := by
      intro x hx
      simp only [S, mem_insert, mem_singleton] at hx
      simp only [mem_filter, mem_univ, true_and]
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [vertex, Nat.mod_eq_of_lt (by omega : _ < 24)] <;> omega
    have hn0 : vertex v0 ∉ ({vertex v1, vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv01,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v2),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v3)]
    have hn1 : vertex v1 ∉ ({vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv12,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v3)]
    have hn2 : vertex v2 ∉ ({vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv23]
    have hcard : S.card = 4 := by
      simp only [S, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_singleton]
    have hp : (S : Set (Fin 24)).Pairwise Gᶜ.Adj := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
        exact fun h => h01 h.symm | exact fun h => h02 h.symm |
        exact fun h => h03 h.symm | exact fun h => h12 h.symm |
        exact fun h => h13 h.symm | exact fun h => h23 h.symm
    exact hM.outR S hsub ⟨hp, hcard⟩
  obtain ⟨w, hw1, hw2⟩ := addPairs_foldlM_sound hM ha _ 0 pos hadd hps
  exact ⟨by simp, w, Or.inl ⟨hw1, hw2⟩⟩

-- Cardinality & pigeonhole helpers for decodeComb_sound
private lemma card_range_filter_eq (p : Nat → Bool) :
    ∀ n : Nat, ((List.range n).filter (fun i => p i)).length = ((Finset.range n).filter (fun i => p i)).card
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one, Finset.filter_insert]
    have hn : n ∉ (Finset.range n).filter (fun i => p i) := by simp
    by_cases hp : p n = true
    · simp [hp, Finset.card_insert_of_notMem hn, card_range_filter_eq p n]
    · simp [hp, card_range_filter_eq p n]

private lemma popCount_eq_card (n m : Nat) :
    popCount n m = ((Finset.range n).filter (fun i => m.testBit i)).card := by
  rw [popCount_eq, card_range_filter_eq]

private lemma degWord_foldl_eq (n w x : Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun a y => if edgeBit w x y then a + 1 else a) acc =
        acc + (xs.filter (fun y => edgeBit w x y)).length
  | [], acc => by simp
  | y :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    split_ifs with hxy
    · rw [degWord_foldl_eq n w x xs (acc + 1), List.length_cons]; omega
    · rw [degWord_foldl_eq n w x xs acc]

private lemma edgeBit_adj_iff {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (n start w : Nat) (hsz : start + n ≤ 24)
    (hpin : ∀ i j : Fin n, i < j →
      (G.Adj ⟨start + i.val, by omega⟩ ⟨start + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true))
    {x y : Nat} (hx : x < n) (hy : y < n) :
    edgeBit w x y = true ↔ G.Adj (vertex (start + x)) (vertex (start + y)) := by
  have ex : vertex (start + x) = ⟨start + x, by omega⟩ := by ext; simp [vertex]; omega
  have ey : vertex (start + y) = ⟨start + y, by omega⟩ := by ext; simp [vertex]; omega
  rw [ex, ey]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · unfold edgeBit
    have hne : (x != y) = true := bne_iff_ne.mpr (by omega)
    rw [hne, Bool.true_and, max_eq_right hlt.le, min_eq_left hlt.le]
    exact (hpin ⟨x, hx⟩ ⟨y, hy⟩ hlt).symm
  · simp [edgeBit]
  · unfold edgeBit
    have hne : (x != y) = true := bne_iff_ne.mpr (by omega)
    rw [hne, Bool.true_and, max_eq_left hgt.le, min_eq_right hgt.le, G.adj_comm]
    exact (hpin ⟨y, hy⟩ ⟨x, hx⟩ hgt).symm

private lemma degWord_eq_card (n start w : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hsz : start + n ≤ 24)
    (hpin : ∀ i j : Fin n, i < j →
      (G.Adj ⟨start + i.val, by omega⟩ ⟨start + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true))
    {a : Nat} (ha : a < n) :
    degWord n w a =
      (((Finset.range n).image (fun k => vertex (start + k))).filter (G.Adj (vertex (start + a)))).card := by
  unfold degWord
  rw [degWord_foldl_eq n w a (List.range n) 0, Nat.zero_add, card_range_filter_eq]
  rw [Finset.filter_image]
  symm
  rw [Finset.card_image_of_injOn]
  · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hy
    exact (edgeBit_adj_iff n start w hsz hpin ha hy).symm.trans (by simp)
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    have hval := congrArg Fin.val hij
    simp only [vertex, Nat.mod_eq_of_lt (by omega : start + i < 24),
      Nat.mod_eq_of_lt (by omega : start + j < 24)] at hval
    omega

private lemma exists_false_of_card_le {n mask lim : Nat} {f : Nat → Fin 24} {Q : Fin 24 → Prop}
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j)
    {S : Finset (Fin 24)} (hS : S.card ≤ lim) (hlt : lim < popCount n mask)
    (hmem : ∀ i < n, mask.testBit i = true → Q (f i) → f i ∈ S) :
    ∃ i < n, mask.testBit i = true ∧ ¬ Q (f i) := by
  by_contra hno
  let T := ((Finset.range n).filter (fun i => mask.testBit i)).image f
  have hsub : T ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    by_contra hq
    exact hno ⟨i, hi.1, hi.2, fun hQi => hq (hmem i hi.1 hi.2 hQi)⟩
  have hcard : T.card = popCount n mask := by
    rw [popCount_eq_card]
    refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    exact hf i hi.1 j hj.1 hij
  have : popCount n mask ≤ lim := hcard ▸ (Finset.card_le_card hsub).trans hS
  omega

private lemma exists_true_of_ge {n mask need : Nat} {f : Nat → Fin 24} {Q : Fin 24 → Prop} [DecidablePred Q]
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j)
    {D : Finset (Fin 24)} (hD_mem : ∀ i < n, f i ∈ D)
    (hneed : need ≤ (D.filter Q).card)
    (hlt : D.card < popCount n mask + need) :
    ∃ i < n, mask.testBit i = true ∧ Q (f i) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := D) (p := Q)
  have hbad : (D.filter (fun x => ¬ Q x)).card ≤ D.card - need := by omega
  have hleD : need ≤ D.card := le_trans hneed (Finset.card_filter_le _ _)
  have hlt' : D.card - need < popCount n mask := by omega
  by_contra hno
  have h1 := exists_false_of_card_le (Q := fun x => ¬ Q x) hf hbad hlt'
    (fun i hi _ hnq => Finset.mem_filter.mpr ⟨hD_mem i hi, hnq⟩)
  rcases h1 with ⟨i, hi, hm, hnnq⟩
  exact hnnq (fun hq => hno ⟨i, hi, hm, hq⟩)

private lemma vertex_range_inj (start n : Nat) (hsz : start + n ≤ 24) :
    ∀ i < n, ∀ j < n, vertex (start + i) = vertex (start + j) → i = j := by
  intro i hi j hj h
  have h1 := congrArg Fin.val h
  simp only [vertex, Nat.mod_eq_of_lt (by omega : start + i < 24),
    Nat.mod_eq_of_lt (by omega : start + j < 24)] at h1
  omega

private lemma card_image_vertex_range (start n : Nat) (hsz : start + n ≤ 24) :
    ((Finset.range n).image (fun k => vertex (start + k))).card = n := by
  rw [Finset.card_image_of_injOn (fun i hi j hj h =>
    vertex_range_inj start n hsz i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h),
    Finset.card_range]

private theorem decodeComb_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeComb aw bw tag = some cl) : validCl a cl := by
  let sub := (tag >>> 3) % 32
  let ai := (tag >>> 8) % 16
  let mask := (tag >>> 12) % 16384
  let bi := (tag >>> 26) % 8
  let L : Finset (Fin 24) := univ.filter (fun v => v.val < 10)
  let R : Finset (Fin 24) := univ.filter (fun v => 10 ≤ v.val)
  let L' : Finset (Fin 24) := (Finset.range 9).image (fun k => vertex (1 + k))
  let M_set : Finset (Fin 24) := (Finset.range 8).image (fun k => vertex (2 + k))
  let A_set : Finset (Fin 24) := (Finset.range 7).image (fun k => vertex (10 + k))
  let B_set : Finset (Fin 24) := (Finset.range 7).image (fun k => vertex (17 + k))
  let R_img : Finset (Fin 24) := (Finset.range 14).image (fun k => vertex (10 + k))
  have hL_eq : L = insert 0 L' := by
    ext x; simp only [L, L', mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_range]
    constructor
    · intro hx; by_cases hx0 : x = 0
      · exact Or.inl hx0
      · have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
        refine Or.inr ⟨x.val - 1, by omega,
          Fin.ext (by simp only [vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 1 + (x.val - 1) < 24)]; omega)⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · decide
      · simp only [vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 1 + k < 24)]; omega
  have h0L' : (0 : Fin 24) ∉ L' := by
    simp only [L', mem_image, mem_range]; rintro ⟨k, hk, h⟩
    have := congrArg Fin.val h; simp [vertex] at this; omega
  have hL'card : L'.card = 9 := card_image_vertex_range 1 9 (by omega)
  have hR_eq : R = R_img := by
    ext x; simp only [R, R_img, mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hx; exact ⟨x.val - 10, by omega, Fin.ext (by simp [vertex]; omega)⟩
    · rintro ⟨k, hk, rfl⟩; simp only [vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 10 + k < 24)]; omega
  have hRcard : R.card = 14 := hR_eq ▸ card_image_vertex_range 10 14 (by omega)
  have hR_AB : R = A_set ∪ B_set := by
    ext x; simp only [R, A_set, B_set, mem_union, mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hx; by_cases hx17 : x.val < 17
      · exact Or.inl ⟨x.val - 10, by omega, Fin.ext (by simp [vertex]; omega)⟩
      · exact Or.inr ⟨x.val - 17, by omega, Fin.ext (by simp [vertex]; omega)⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> simp [vertex] <;> omega
  have hAB_disj : Disjoint A_set B_set := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A_set, B_set, mem_image, mem_range] at hxA hxB
    rcases hxA with ⟨i, hi, rfl⟩; rcases hxB with ⟨j, hj, hj_eq⟩
    have := congrArg Fin.val hj_eq; simp [vertex] at this; omega
  have hAcard : A_set.card = 7 := card_image_vertex_range 10 7 (by omega)
  have hBcard : B_set.card = 7 := card_image_vertex_range 17 7 (by omega)
  have hLR_disj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    simp only [L, R, mem_filter, mem_univ, true_and] at hxL hxR; omega
  have hLR_univ : univ = L ∪ R := by
    ext x; simp only [L, R, mem_union, mem_filter, mem_univ, true_and]; simp; omega
  have hL_01M : L = insert 0 (insert 1 M_set) := by
    ext x; simp only [L, M_set, mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_range]
    constructor
    · intro hx; by_cases h0 : x = 0
      · exact Or.inl h0
      · by_cases h1 : x = 1
        · exact Or.inr (Or.inl h1)
        · have hv0 : x.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hv1 : x.val ≠ 1 := fun h => h1 (Fin.ext h)
          exact Or.inr (Or.inr ⟨x.val - 2, by omega, Fin.ext (by simp [vertex]; omega)⟩)
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
      · decide
      · decide
      · simp [vertex]; omega
  have h0_1M : (0 : Fin 24) ∉ insert (1 : Fin 24) M_set := by
    simp only [M_set, mem_insert, mem_image, mem_range]
    rintro (h | ⟨k, hk, h⟩)
    · revert h; decide
    · have := congrArg Fin.val h; simp [vertex] at this; omega
  have h1_M : (1 : Fin 24) ∉ M_set := by
    simp only [M_set, mem_image, mem_range]
    rintro ⟨k, hk, h⟩; have := congrArg Fin.val h; simp [vertex] at this; omega
  have ev_free_val : ∀ (u v : Nat) (hu : u < 24) (hv : v < 24) (hf : isFreePair u v = true),
      a (ev u v) = decide (G.Adj (vertex u) (vertex v)) := fun u v hu hv hf =>
    (ha (ev u v) (ev_lt ⟨u, hu⟩ ⟨v, hv⟩ hf)).trans (assignment0_ev G hu hv hf)
  unfold decodeComb at hd
  dsimp only at hd
  by_cases hs0 : sub = 0
  · rw [if_pos (show ((tag >>> 3) % 32 == 0) = true from beq_iff_eq.mpr hs0)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hab, hb8⟩, heb⟩
    have hadjM : G.Adj (vertex (2 + ai)) (vertex (2 + bi)) :=
      (edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (by omega) hb8).mp heb
    have hf1 : isFreePair 1 (2 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + ai), max_eq_right (by omega : 1 ≤ 2 + ai)]; omega
    have hf2 : isFreePair 1 (2 + bi) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + bi), max_eq_right (by omega : 1 ≤ 2 + bi)]; omega
    have ha1 := ev_free_val 1 (2 + ai) (by omega) (by omega) hf1
    have ha2 := ev_free_val 1 (2 + bi) (by omega) (by omega) hf2
    by_cases hG1 : G.Adj (vertex 1) (vertex (2 + ai))
    · by_cases hG2 : G.Adj (vertex 1) (vertex (2 + bi))
      · exfalso
        let S : Finset (Fin 24) := {vertex 1, vertex (2 + ai), vertex (2 + bi)}
        have hsubL : S ⊆ L := by
          intro x hx; simp only [S, mem_insert, mem_singleton] at hx
          simp only [L, mem_filter, mem_univ, true_and]
          rcases hx with rfl | rfl | rfl <;> simp [vertex] <;> omega
        have hn1 : vertex 1 ∉ ({vertex (2 + ai), vertex (2 + bi)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 1 < 2 + ai),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 1 < 2 + bi)]
        have hn2 : vertex (2 + ai) ∉ ({vertex (2 + bi)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 2 + bi)]
        have hcard : S.card = 3 := by
          simp only [S, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton]
        have hpw : (S : Set (Fin 24)).Pairwise G.Adj := by
          intro x hx y hy hxy
          simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first | exact absurd rfl hxy | exact hG1 | exact hG2 | exact hadjM |
            exact hG1.symm | exact hG2.symm | exact hadjM.symm
        exact hM.noTri S hsubL ⟨hpw, hcard⟩
      · exact ⟨by simp, ev 1 (2 + bi), Or.inr ⟨by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inr (decide_eq_true rfl), ha2.trans (decide_eq_false hG2)⟩⟩
    · exact ⟨by simp, ev 1 (2 + ai), Or.inr ⟨by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inl (decide_eq_true rfl), ha1.trans (decide_eq_false hG1)⟩⟩
  rw [if_neg (show ((tag >>> 3) % 32 == 0) ≠ true from fun h => hs0 (beq_iff_eq.mp h))] at hd
  by_cases hs1 : sub = 1
  · rw [if_pos (show ((tag >>> 3) % 32 == 1) = true from beq_iff_eq.mpr hs1)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [beq_iff_eq] at hc
    have hdeg := (hM.degL 1 (by decide)).2.1
    let S := (L.filter (G.Adj 1)).erase 0
    have h0in : (0 : Fin 24) ∈ L.filter (G.Adj 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, hM.adj01.symm⟩
    have hScard : S.card ≤ 3 := by
      have hL4 : (L.filter (G.Adj 1)).card ≤ 4 := hdeg
      dsimp only [S]
      have := Finset.card_erase_of_mem h0in
      omega
    have hpc : popCount 8 mask = 4 := hc
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj 1 x)
      (vertex_range_inj 2 8 (by omega)) hScard (by omega)
      (fun i hi _ hadj => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [vertex] at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj⟩⟩)
    rcases h1 with ⟨i, hi, hm, hna⟩
    have hf : isFreePair 1 (2 + i) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + i), max_eq_right (by omega : 1 ≤ 2 + i)]; omega
    have hae := ev_free_val 1 (2 + i) (by omega) (by omega) hf
    refine ⟨by simp, ev 1 (2 + i), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨i, hi, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · have : ¬ G.Adj (vertex 1) (vertex (2 + i)) := hna; simp [hae, this]
  rw [if_neg (show ((tag >>> 3) % 32 == 1) ≠ true from fun h => hs1 (beq_iff_eq.mp h))] at hd
  by_cases hs2 : sub = 2
  · rw [if_pos (show ((tag >>> 3) % 32 == 2) = true from beq_iff_eq.mpr hs2)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [beq_iff_eq] at hc
    have hpc : popCount 7 mask = 4 := hc
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj 1 x)
      (vertex_range_inj 10 7 (by omega)) hM.common01 (by omega)
      (fun i hi _ hadj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩,
        by simpa [vertex, Nat.mod_eq_of_lt (by omega : 10 + i < 24)] using hM.yes0A ⟨i, hi⟩, hadj⟩)
    rcases h1 with ⟨i, hi, hm, hna⟩
    have hf : isFreePair 1 (10 + i) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 10 + i), max_eq_right (by omega : 1 ≤ 10 + i)]; omega
    have hae := ev_free_val 1 (10 + i) (by omega) (by omega) hf
    refine ⟨by simp, ev 1 (10 + i), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨i, hi, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · have : ¬ G.Adj (vertex 1) (vertex (10 + i)) := hna; simp [hae, this]
  rw [if_neg (show ((tag >>> 3) % 32 == 2) ≠ true from fun h => hs2 (beq_iff_eq.mp h))] at hd
  by_cases hs3 : sub = 3
  · rw [if_pos (show ((tag >>> 3) % 32 == 3) = true from beq_iff_eq.mpr hs3)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨hai, hpc⟩
    have hai' : ai < 7 := hai
    have hpc' : popCount 9 mask = 8 := hpc
    have hdeg := (hM.degR (vertex (10 + ai)) (by simp [vertex]; omega)).2.2.2.1
    let S := (L.filter (G.Adj (vertex (10 + ai)))).erase 0
    have h0in : (0 : Fin 24) ∈ L.filter (G.Adj (vertex (10 + ai))) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, ?_⟩
      exact (show G.Adj 0 (vertex (10 + ai)) by simpa [vertex, Nat.mod_eq_of_lt (by omega : 10 + ai < 24)] using hM.yes0A ⟨ai, hai'⟩).symm
    have hScard : S.card ≤ 7 := by
      have hL8 : (L.filter (G.Adj (vertex (10 + ai)))).card ≤ 8 := hdeg
      dsimp only [S]
      have := Finset.card_erase_of_mem h0in
      omega
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj x (vertex (10 + ai)))
      (vertex_range_inj 1 9 (by omega)) hScard (by omega)
      (fun k hk _ hadj => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [vertex] at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj.symm⟩⟩)
    rcases h1 with ⟨k, hk, hm, hna⟩
    have hf : isFreePair (1 + k) (10 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega
    have hae := ev_free_val (1 + k) (10 + ai) (by omega) (by omega) hf
    refine ⟨by simp, ev (1 + k) (10 + ai), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hna]
  rw [if_neg (show ((tag >>> 3) % 32 == 3) ≠ true from fun h => hs3 (beq_iff_eq.mp h))] at hd
  by_cases hs4 : sub = 4
  · rw [if_pos (show ((tag >>> 3) % 32 == 4) = true from beq_iff_eq.mpr hs4)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨ha1, ha10⟩, hpc⟩
    have ha1' : 1 ≤ ai := ha1
    have ha10' : ai < 10 := ha10
    have hpc' : popCount 14 mask = 9 := hpc
    have hdeg := (hM.degL (vertex ai) (by simp [vertex]; omega)).2.2.1
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj (vertex ai) x)
      (vertex_range_inj 10 14 (by omega)) hdeg (by omega)
      (fun k hk _ hadj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj⟩)
    rcases h1 with ⟨k, hk, hm, hna⟩
    have hf : isFreePair ai (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : ai ≤ 10 + k), max_eq_right (by omega : ai ≤ 10 + k)]; omega
    have hae := ev_free_val ai (10 + k) (by omega) (by omega) hf
    refine ⟨by simp, ev ai (10 + k), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hna]
  rw [if_neg (show ((tag >>> 3) % 32 == 4) ≠ true from fun h => hs4 (beq_iff_eq.mp h))] at hd
  by_cases hs5 : sub = 5
  · rw [if_pos (show ((tag >>> 3) % 32 == 5) = true from beq_iff_eq.mpr hs5)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨hai, hpc⟩
    have hai' : ai < 7 := hai
    have hpc' : popCount 9 mask = 8 := hpc
    have hdeg := (hM.degR (vertex (17 + ai)) (by simp [vertex]; omega)).2.2.1
    have h0not : ¬ G.Adj (vertex (17 + ai)) 0 := by
      intro h
      exact hM.not0B ⟨ai, hai'⟩ (show G.Adj 0 ⟨17 + ai, by omega⟩ by
        simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + ai < 24)] using h.symm)
    have hL'deg : 2 ≤ (L'.filter (G.Adj (vertex (17 + ai)))).card := by
      change 2 ≤ (L.filter (G.Adj (vertex (17 + ai)))).card at hdeg
      rw [hL_eq, Finset.filter_insert, if_neg h0not] at hdeg; exact hdeg
    have hL'deg2 : 2 ≤ (L'.filter (fun x => G.Adj x (vertex (17 + ai)))).card := by
      simpa only [G.adj_comm] using hL'deg
    have hLc : ((Finset.range 9).image (fun k => vertex (1 + k))).card = 9 := hL'card
    have h1 := exists_true_of_ge (D := (Finset.range 9).image (fun k => vertex (1 + k))) (mask := mask) (Q := fun x => G.Adj x (vertex (17 + ai)))
      (vertex_range_inj 1 9 (by omega))
      (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      hL'deg2 (by omega)
    rcases h1 with ⟨k, hk, hm, hadj⟩
    have hf : isFreePair (1 + k) (17 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 17 + ai), max_eq_right (by omega : 1 + k ≤ 17 + ai)]; omega
    have hae := ev_free_val (1 + k) (17 + ai) (by omega) (by omega) hf
    refine ⟨by simp, ev (1 + k) (17 + ai), Or.inl ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hadj]
  rw [if_neg (show ((tag >>> 3) % 32 == 5) ≠ true from fun h => hs5 (beq_iff_eq.mp h))] at hd
  by_cases hs6 : sub = 6
  · rw [if_pos (show ((tag >>> 3) % 32 == 6) = true from beq_iff_eq.mpr hs6)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨hai, hpc⟩
    have hai' : ai < 7 := hai
    have hpc' : popCount 9 mask = 9 := hpc
    have hdeg := (hM.degR (vertex (10 + ai)) (by simp [vertex]; omega)).2.2.1
    have hL'deg : 1 ≤ (L'.filter (G.Adj (vertex (10 + ai)))).card := by
      change 2 ≤ (L.filter (G.Adj (vertex (10 + ai)))).card at hdeg
      have h1_not0 : (0 : Fin 24) ∉ L'.filter (G.Adj (vertex (10 + ai))) := fun h => h0L' (Finset.mem_filter.mp h).1
      rw [hL_eq, Finset.filter_insert] at hdeg
      split_ifs at hdeg
      · rw [Finset.card_insert_of_notMem h1_not0] at hdeg; omega
      · omega
    have hL'deg2 : 1 ≤ (L'.filter (fun x => G.Adj x (vertex (10 + ai)))).card := by
      simpa only [G.adj_comm] using hL'deg
    have hLc : ((Finset.range 9).image (fun k => vertex (1 + k))).card = 9 := hL'card
    have h1 := exists_true_of_ge (D := (Finset.range 9).image (fun k => vertex (1 + k))) (mask := mask) (Q := fun x => G.Adj x (vertex (10 + ai)))
      (vertex_range_inj 1 9 (by omega))
      (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      hL'deg2 (by omega)
    rcases h1 with ⟨k, hk, hm, hadj⟩
    have hf : isFreePair (1 + k) (10 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega
    have hae := ev_free_val (1 + k) (10 + ai) (by omega) (by omega) hf
    refine ⟨by simp, ev (1 + k) (10 + ai), Or.inl ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hadj]
  rw [if_neg (show ((tag >>> 3) % 32 == 6) ≠ true from fun h => hs6 (beq_iff_eq.mp h))] at hd
  by_cases hs7 : sub = 7
  · rw [if_pos (show ((tag >>> 3) % 32 == 7) = true from beq_iff_eq.mpr hs7)] at hd
    by_cases hai : ai < 8
    · rw [if_pos (hai : (tag >>> 8) % 16 < 8)] at hd
      set dm := degWord 8 m8Word ai
      set need := if 7 > dm + 1 then 7 - dm - 1 else 0
      by_cases hc : (need > 0 && popCount 14 mask == 14 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 14 mask = 14 - need + 1 := hpc
        have hneed_le : need ≤ 14 := by dsimp only [need]; split_ifs <;> omega
        have hRc : R.card = 14 := hRcard
        have hdeg := (hM.degL (vertex (2 + ai)) (by simp [vertex]; omega)).2.2.2
        have hMcard := degWord_eq_card 8 2 m8Word G (by omega) hM.pinM hai
        change dm = (M_set.filter (G.Adj (vertex (2 + ai)))).card at hMcard
        have h0not : ¬ G.Adj (vertex (2 + ai)) 0 := by
          intro h
          have h' : G.Adj 0 ⟨2 + ai, by omega⟩ := by
            simpa [vertex, Nat.mod_eq_of_lt (by omega : 2 + ai < 24)] using h.symm
          exact hM.not0M ⟨2 + ai, by omega⟩ (by dsimp; omega) (by dsimp; omega) h'
        have huniv : G.degree (vertex (2 + ai)) = (L.filter (G.Adj (vertex (2 + ai)))).card + (R.filter (G.Adj (vertex (2 + ai)))).card := by
          rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
          have hdisj : Disjoint (L.filter (G.Adj (vertex (2 + ai)))) (R.filter (G.Adj (vertex (2 + ai)))) :=
            Finset.disjoint_filter_filter hLR_disj
          rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, ← hLR_univ]
        have hLpart : (L.filter (G.Adj (vertex (2 + ai)))).card =
            (if G.Adj (vertex (2 + ai)) 1 then 1 else 0) +
            (M_set.filter (G.Adj (vertex (2 + ai)))).card := by
          rw [hL_01M, Finset.filter_insert, if_neg h0not, Finset.filter_insert]
          have hnot1 : (1 : Fin 24) ∉ M_set.filter (G.Adj (vertex (2 + ai))) := by
            intro h; exact h1_M (Finset.mem_filter.mp h).1
          split_ifs with ha1
          · rw [Finset.card_insert_of_notMem hnot1]; omega
          · omega
        have hneedR : need ≤ (R.filter (G.Adj (vertex (2 + ai)))).card := by
          dsimp only [need] at hnd ⊢
          split_ifs at hLpart hnd ⊢ <;> omega
        have h1 := exists_true_of_ge (D := R) (mask := mask) (Q := G.Adj (vertex (2 + ai)))
          (vertex_range_inj 10 14 (by omega))
          (fun k hk => by rw [hR_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedR (by omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (2 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 10 + k), max_eq_right (by omega : 2 + ai ≤ 10 + k)]; omega
        have hae := ev_free_val (2 + ai) (10 + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (2 + ai) (10 + k), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
        · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 8)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 7) ≠ true from fun h => hs7 (beq_iff_eq.mp h))] at hd
  by_cases hs8 : sub = 8
  · rw [if_pos (show ((tag >>> 3) % 32 == 8) = true from beq_iff_eq.mpr hs8)] at hd
    by_cases hai : ai < 8
    · rw [if_pos (hai : (tag >>> 8) % 16 < 8)] at hd
      set dm := degWord 8 m8Word ai
      set need := if 7 > dm then 7 - dm else 0
      by_cases hc : (need > 0 && popCount 14 mask == 14 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 14 mask = 14 - need + 1 := hpc
        have hneed_le : need ≤ 14 := by dsimp only [need]; split_ifs <;> omega
        have hRc : R.card = 14 := hRcard
        have hf1 : isFreePair 1 (2 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + ai), max_eq_right (by omega : 1 ≤ 2 + ai)]; omega
        have hae1 := ev_free_val 1 (2 + ai) (by omega) (by omega) hf1
        by_cases hG1 : G.Adj (vertex 1) (vertex (2 + ai))
        · refine ⟨by simp, ev 1 (2 + ai), Or.inl ⟨by rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inl (decide_eq_true rfl), by simp [hae1, hG1]⟩⟩
        · have h1not : ¬ G.Adj (vertex (2 + ai)) 1 := fun h => hG1 h.symm
          have hdeg := (hM.degL (vertex (2 + ai)) (by simp [vertex]; omega)).2.2.2
          have hMcard := degWord_eq_card 8 2 m8Word G (by omega) hM.pinM hai
          change dm = (M_set.filter (G.Adj (vertex (2 + ai)))).card at hMcard
          have h0not : ¬ G.Adj (vertex (2 + ai)) 0 := by
            intro h
            have h' : G.Adj 0 ⟨2 + ai, by omega⟩ := by
              simpa [vertex, Nat.mod_eq_of_lt (by omega : 2 + ai < 24)] using h.symm
            exact hM.not0M ⟨2 + ai, by omega⟩ (by dsimp; omega) (by dsimp; omega) h'
          have huniv : G.degree (vertex (2 + ai)) = (L.filter (G.Adj (vertex (2 + ai)))).card + (R.filter (G.Adj (vertex (2 + ai)))).card := by
            rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hLR_disj), ← Finset.filter_union, ← hLR_univ]
          have hLpart : (L.filter (G.Adj (vertex (2 + ai)))).card = (M_set.filter (G.Adj (vertex (2 + ai)))).card := by
            rw [hL_01M, Finset.filter_insert, if_neg h0not, Finset.filter_insert, if_neg h1not]
          have hneedR : need ≤ (R.filter (G.Adj (vertex (2 + ai)))).card := by
            dsimp only [need] at hnd ⊢
            split_ifs at hnd ⊢ <;> omega
          have h1 := exists_true_of_ge (D := R) (mask := mask) (Q := G.Adj (vertex (2 + ai)))
            (vertex_range_inj 10 14 (by omega))
            (fun k hk => by rw [hR_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
            hneedR (by omega)
          rcases h1 with ⟨k, hk, hm, hadj⟩
          have hf : isFreePair (2 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 10 + k), max_eq_right (by omega : 2 + ai ≤ 10 + k)]; omega
          have hae := ev_free_val (2 + ai) (10 + k) (by omega) (by omega) hf
          refine ⟨by simp, ev (2 + ai) (10 + k), Or.inl ⟨?_, ?_⟩⟩
          · rw [Nat.testBit_or, Bool.or_eq_true, orMask_testBit]; exact Or.inr ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
          · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 8)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 8) ≠ true from fun h => hs8 (beq_iff_eq.mp h))] at hd
  by_cases hs9 : sub = 9
  · rw [if_pos (show ((tag >>> 3) % 32 == 9) = true from beq_iff_eq.mpr hs9)] at hd
    by_cases hai : ai < 7
    · rw [if_pos (hai : (tag >>> 8) % 16 < 7)] at hd
      set da := degWord 7 aw ai
      set need := if 5 > da then 5 - da else 0
      by_cases hc : (need > 0 && popCount 7 mask == 7 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 7 mask = 7 - need + 1 := hpc
        have hneed_le : need ≤ 7 := by dsimp only [need]; split_ifs <;> omega
        have hBc : B_set.card = 7 := hBcard
        have hdeg := (hM.degR (vertex (10 + ai)) (by simp [vertex]; omega)).1
        change 5 ≤ (R.filter (G.Adj (vertex (10 + ai)))).card at hdeg
        have hAcard := degWord_eq_card 7 10 aw G (by omega) hM.pinA hai
        change da = (A_set.filter (G.Adj (vertex (10 + ai)))).card at hAcard
        have hRpart : (R.filter (G.Adj (vertex (10 + ai)))).card =
            (A_set.filter (G.Adj (vertex (10 + ai)))).card + (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
        have hneedB : need ≤ (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
          dsimp only [need] at hnd ⊢
          split_ifs at hnd ⊢ <;> omega
        have h1 := exists_true_of_ge (D := B_set) (mask := mask) (Q := G.Adj (vertex (10 + ai)))
          (vertex_range_inj 17 7 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedB (by omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (10 + ai) (17 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 10 + ai ≤ 17 + k), max_eq_right (by omega : 10 + ai ≤ 17 + k)]; omega
        have hae := ev_free_val (10 + ai) (17 + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (10 + ai) (17 + k), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
        · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 7)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 9) ≠ true from fun h => hs9 (beq_iff_eq.mp h))] at hd
  by_cases hs12 : sub = 12
  · rw [if_pos (show ((tag >>> 3) % 32 == 12) = true from beq_iff_eq.mpr hs12)] at hd
    by_cases hai : ai < 7
    · rw [if_pos (hai : (tag >>> 8) % 16 < 7)] at hd
      set db := degWord 7 bw ai
      set need := if 5 > db then 5 - db else 0
      by_cases hc : (need > 0 && popCount 7 mask == 7 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 7 mask = 7 - need + 1 := hpc
        have hneed_le : need ≤ 7 := by dsimp only [need]; split_ifs <;> omega
        have hAc : A_set.card = 7 := hAcard
        have hdeg := (hM.degR (vertex (17 + ai)) (by simp [vertex]; omega)).1
        change 5 ≤ (R.filter (G.Adj (vertex (17 + ai)))).card at hdeg
        have hBcard := degWord_eq_card 7 17 bw G (by omega) hM.pinB hai
        change db = (B_set.filter (G.Adj (vertex (17 + ai)))).card at hBcard
        have hRpart : (R.filter (G.Adj (vertex (17 + ai)))).card =
            (A_set.filter (G.Adj (vertex (17 + ai)))).card + (B_set.filter (G.Adj (vertex (17 + ai)))).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
        have hneedA : need ≤ (A_set.filter (G.Adj (vertex (17 + ai)))).card := by
          dsimp only [need] at hnd ⊢
          split_ifs at hnd ⊢ <;> omega
        have h1 := exists_true_of_ge (D := A_set) (mask := mask) (Q := G.Adj (vertex (17 + ai)))
          (vertex_range_inj 10 7 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedA (by omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (17 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_right (by omega : 10 + k ≤ 17 + ai), max_eq_left (by omega : 10 + k ≤ 17 + ai)]; omega
        have hae := ev_free_val (17 + ai) (10 + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (17 + ai) (10 + k), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
        · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 7)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 12) ≠ true from fun h => hs12 (beq_iff_eq.mp h))] at hd
  by_cases hs15 : sub = 15
  · rw [if_pos (show ((tag >>> 3) % 32 == 15) = true from beq_iff_eq.mpr hs15)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    obtain ⟨x, hx2, hx10, hxc⟩ := hM.hex_x
    have hexB : ∃ k < 7, G.Adj (vertex (2 + (x.val - 2))) (vertex (17 + k)) := by
      by_contra hno
      have hsub_A : R.filter (fun u => G.Adj 0 u ∨ G.Adj x u) ⊆ A_set := by
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        have huAB : u ∈ A_set ∪ B_set := hR_AB ▸ hu'.1
        rcases Finset.mem_union.mp huAB with hA | hB
        · exact hA
        · exfalso
          rcases Finset.mem_image.mp hB with ⟨k, hk, rfl⟩
          have hk7 : k < 7 := Finset.mem_range.mp hk
          have h0n : ¬ G.Adj 0 (vertex (17 + k)) := by
            simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + k < 24)] using hM.not0B ⟨k, hk7⟩
          have hxn : ¬ G.Adj x (vertex (17 + k)) := by
            have ex : vertex (2 + (x.val - 2)) = x := Fin.ext (by simp [vertex]; omega)
            intro h; exact hno ⟨k, hk7, ex.symm ▸ h⟩
          exact (hu'.2).elim h0n hxn
      have hleA := Finset.card_le_card hsub_A
      have hAc := hAcard
      dsimp only [R] at hleA
      omega
    rcases hexB with ⟨k, hk, hadj⟩
    let xi : Fin 8 := ⟨x.val - 2, by omega⟩
    let ki : Fin 7 := ⟨k, hk⟩
    have hf : isFreePair (2 + xi.val) (17 + ki.val) = true := by
      unfold isFreePair; simp [min_eq_left (by omega : 2 + xi.val ≤ 17 + ki.val), max_eq_right (by omega : 2 + xi.val ≤ 17 + ki.val)]; omega
    have hae := ev_free_val (2 + xi.val) (17 + ki.val) (by omega) (by omega) hf
    refine ⟨by simp, ev (2 + xi.val) (17 + ki.val), Or.inl ⟨h3ClausePos_testBit xi ki, ?_⟩⟩
    rw [hae]; simp only [decide_eq_true_eq]; simpa [xi, ki] using hadj
  rw [if_neg (show ((tag >>> 3) % 32 == 15) ≠ true from fun h => hs15 (beq_iff_eq.mp h))] at hd
  have hcommon : ∀ (base : Nat), 10 ≤ base → base + 7 ≤ 24 →
        ai < bi → bi < 8 → edgeBit m8Word ai bi = true → popCount 7 mask = 4 →
        validCl a (0, orMask 7 mask (fun k => (1 <<< ev (2 + ai) (base + k)) ||| (1 <<< ev (2 + bi) (base + k)))) := by
      intro base hb1 hb2 hab hb8 heb hpc
      have hadjM : G.Adj (vertex (2 + ai)) (vertex (2 + bi)) :=
        (edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (by omega) hb8).mp heb
      have hex : ∃ k < 7, mask.testBit k = true ∧ (¬ G.Adj (vertex (2 + ai)) (vertex (base + k)) ∨ ¬ G.Adj (vertex (2 + bi)) (vertex (base + k))) := by
        by_contra hno
        have hno' : ∀ k < 7, mask.testBit k = true → G.Adj (vertex (2 + ai)) (vertex (base + k)) ∧ G.Adj (vertex (2 + bi)) (vertex (base + k)) := by
          intro k hk hm
          by_contra hbad
          exact hno ⟨k, hk, hm, by tauto⟩
        let S : Finset (Fin 24) := ((Finset.range 7).filter (fun k => mask.testBit k)).image (fun k => vertex (base + k))
        have hScard : S.card = 4 := by
          rw [Finset.card_image_of_injOn (fun i hi j hj h =>
            vertex_range_inj base 7 hb2 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h)]
          rw [← popCount_eq_card]; exact hpc
        have hSsub : S ⊆ R := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          simp only [R, mem_filter, mem_univ, true_and, vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : base + k < 24)]
          omega
        have hnoI4 : ¬ Gᶜ.IsNClique 4 S := hM.outR S hSsub
        have : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
          by_contra hni
          apply hnoI4
          refine ⟨fun x hx y hy hxy => ⟨hxy, fun hbad => hni ⟨x, hx, y, hy, hxy, hbad⟩⟩, hScard⟩
        rcases this with ⟨x, hx, y, hy, hxy, hadjxy⟩
        rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨ky, hky, rfl⟩
        have hkx' := Finset.mem_filter.mp hkx
        have hky' := Finset.mem_filter.mp hky
        have hkx7 : kx < 7 := Finset.mem_range.mp hkx'.1
        have hky7 : ky < 7 := Finset.mem_range.mp hky'.1
        have hax := (hno' kx hkx7 hkx'.2).1
        have hbx := (hno' kx hkx7 hkx'.2).2
        have hay := (hno' ky hky7 hky'.2).1
        have hby := (hno' ky hky7 hky'.2).2
        let K : Finset (Fin 24) := {vertex (2 + ai), vertex (2 + bi), vertex (base + kx), vertex (base + ky)}
        have hn0 : vertex (2 + ai) ∉ ({vertex (2 + bi), vertex (base + kx), vertex (base + ky)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 2 + bi),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < base + kx),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < base + ky)]
        have hn1 : vertex (2 + bi) ∉ ({vertex (base + kx), vertex (base + ky)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + bi < base + kx),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + bi < base + ky)]
        have hn2 : vertex (base + kx) ∉ ({vertex (base + ky)} : Finset (Fin 24)) := by simp [hxy]
        have hKcard : K.card = 4 := by
          simp only [K, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
            Finset.card_insert_of_notMem hn2, Finset.card_singleton]
        have hKpw : (K : Set (Fin 24)).Pairwise G.Adj := by
          intro p hp q hq hpq
          simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals (first | exact absurd rfl hpq | exact hadjM | exact hax | exact hay | exact hbx | exact hby | exact hadjxy |
            exact hadjM.symm | exact hax.symm | exact hay.symm |
            exact hbx.symm | exact hby.symm | exact hadjxy.symm)
        exact hM.noK4 K ⟨hKpw, hKcard⟩
      rcases hex with ⟨k, hk, hmask, hna | hnb⟩
      · have hf : isFreePair (2 + ai) (base + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ base + k), max_eq_right (by omega : 2 + ai ≤ base + k)]; omega
        have hae := ev_free_val (2 + ai) (base + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (2 + ai) (base + k), Or.inr ⟨?_, by simp [hae, hna]⟩⟩
        rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_true, Bool.true_or]⟩
      · have hf : isFreePair (2 + bi) (base + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + bi ≤ base + k), max_eq_right (by omega : 2 + bi ≤ base + k)]; omega
        have hae := ev_free_val (2 + bi) (base + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (2 + bi) (base + k), Or.inr ⟨?_, by simp [hae, hnb]⟩⟩
        rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_true, Bool.or_true]⟩
  by_cases hs16 : sub = 16
  · rw [if_pos (show ((tag >>> 3) % 32 == 16) = true from beq_iff_eq.mpr hs16)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact hcommon 10 (by omega) (by omega) hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
  rw [if_neg (show ((tag >>> 3) % 32 == 16) ≠ true from fun h => hs16 (beq_iff_eq.mp h))] at hd
  by_cases hs17 : sub = 17
  · rw [if_pos (show ((tag >>> 3) % 32 == 17) = true from beq_iff_eq.mpr hs17)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact hcommon 17 (by omega) (by omega) hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
  rw [if_neg (show ((tag >>> 3) % 32 == 17) ≠ true from fun h => hs17 (beq_iff_eq.mp h))] at hd
  cases hd


-- Orbit minimality & symmetry-breaking clause soundness
private def PermOK (aw bw : Nat) (σ : Equiv.Perm (Fin 24)) : Prop :=
  σ 0 = 0 ∧ σ 1 = 1 ∧
  (∀ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 → 2 ≤ (σ x).val ∧ (σ x).val < 10) ∧
  (∀ x : Fin 24, 10 ≤ x.val ∧ x.val < 17 → 10 ≤ (σ x).val ∧ (σ x).val < 17) ∧
  (∀ x : Fin 24, 17 ≤ x.val ∧ x.val < 24 → 17 ≤ (σ x).val ∧ (σ x).val < 24) ∧
  (∀ i j : Fin 8, edgeBit m8Word i.val j.val =
    edgeBit m8Word ((σ (vertex (2 + i.val))).val - 2) ((σ (vertex (2 + j.val))).val - 2)) ∧
  (∀ i j : Fin 7, edgeBit aw i.val j.val =
    edgeBit aw ((σ (vertex (10 + i.val))).val - 10) ((σ (vertex (10 + j.val))).val - 10)) ∧
  (∀ i j : Fin 7, edgeBit bw i.val j.val =
    edgeBit bw ((σ (vertex (17 + i.val))).val - 17) ((σ (vertex (17 + j.val))).val - 17))

private lemma PermOK_one (aw bw : Nat) : PermOK aw bw 1 := by
  refine ⟨rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => h, ?_, ?_, ?_⟩
  · intro i j; simp [vertex, Nat.mod_eq_of_lt (by omega : 2 + i.val < 24), Nat.mod_eq_of_lt (by omega : 2 + j.val < 24)]
  · intro i j; simp [vertex, Nat.mod_eq_of_lt (by omega : 10 + i.val < 24), Nat.mod_eq_of_lt (by omega : 10 + j.val < 24)]
  · intro i j; simp [vertex, Nat.mod_eq_of_lt (by omega : 17 + i.val < 24), Nat.mod_eq_of_lt (by omega : 17 + j.val < 24)]

private lemma PermOK_comp {aw bw : Nat} {σ τ : Equiv.Perm (Fin 24)}
    (hσ : PermOK aw bw σ) (hτ : PermOK aw bw τ) : PermOK aw bw (σ * τ) := by
  rcases hσ with ⟨hs0, hs1, hsM, hsA, hsB, hseM, hseA, hseB⟩
  rcases hτ with ⟨ht0, ht1, htM, htA, htB, hteM, hteA, hteB⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change σ (τ 0) = 0; rw [ht0, hs0]
  · change σ (τ 1) = 1; rw [ht1, hs1]
  · intro x hx; change 2 ≤ (σ (τ x)).val ∧ (σ (τ x)).val < 10; exact hsM _ (htM x hx)
  · intro x hx; change 10 ≤ (σ (τ x)).val ∧ (σ (τ x)).val < 17; exact hsA _ (htA x hx)
  · intro x hx; change 17 ≤ (σ (τ x)).val ∧ (σ (τ x)).val < 24; exact hsB _ (htB x hx)
  · intro i j
    have hi8 := i.isLt; have hj8 := j.isLt
    have hi := htM (vertex (2 + i.val)) (by simp [vertex]; omega)
    have hj := htM (vertex (2 + j.val)) (by simp [vertex]; omega)
    have ei : vertex (2 + ((τ (vertex (2 + i.val))).val - 2)) = τ (vertex (2 + i.val)) :=
      Fin.ext (by change (2 + ((τ (vertex (2 + i.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have ej : vertex (2 + ((τ (vertex (2 + j.val))).val - 2)) = τ (vertex (2 + j.val)) :=
      Fin.ext (by change (2 + ((τ (vertex (2 + j.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change edgeBit m8Word i.val j.val = edgeBit m8Word ((σ (τ (vertex (2 + i.val)))).val - 2) ((σ (τ (vertex (2 + j.val)))).val - 2)
    rw [hteM i j, hseM ⟨(τ (vertex (2 + i.val))).val - 2, by omega⟩ ⟨(τ (vertex (2 + j.val))).val - 2, by omega⟩, ei, ej]
  · intro i j
    have hi7 := i.isLt; have hj7 := j.isLt
    have hi := htA (vertex (10 + i.val)) (by simp [vertex]; omega)
    have hj := htA (vertex (10 + j.val)) (by simp [vertex]; omega)
    have ei : vertex (10 + ((τ (vertex (10 + i.val))).val - 10)) = τ (vertex (10 + i.val)) :=
      Fin.ext (by change (10 + ((τ (vertex (10 + i.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have ej : vertex (10 + ((τ (vertex (10 + j.val))).val - 10)) = τ (vertex (10 + j.val)) :=
      Fin.ext (by change (10 + ((τ (vertex (10 + j.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change edgeBit aw i.val j.val = edgeBit aw ((σ (τ (vertex (10 + i.val)))).val - 10) ((σ (τ (vertex (10 + j.val)))).val - 10)
    rw [hteA i j, hseA ⟨(τ (vertex (10 + i.val))).val - 10, by omega⟩ ⟨(τ (vertex (10 + j.val))).val - 10, by omega⟩, ei, ej]
  · intro i j
    have hi7 := i.isLt; have hj7 := j.isLt
    have hi := htB (vertex (17 + i.val)) (by simp [vertex]; omega)
    have hj := htB (vertex (17 + j.val)) (by simp [vertex]; omega)
    have ei : vertex (17 + ((τ (vertex (17 + i.val))).val - 17)) = τ (vertex (17 + i.val)) :=
      Fin.ext (by change (17 + ((τ (vertex (17 + i.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have ej : vertex (17 + ((τ (vertex (17 + j.val))).val - 17)) = τ (vertex (17 + j.val)) :=
      Fin.ext (by change (17 + ((τ (vertex (17 + j.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change edgeBit bw i.val j.val = edgeBit bw ((σ (τ (vertex (17 + i.val)))).val - 17) ((σ (τ (vertex (17 + j.val)))).val - 17)
    rw [hteB i j, hseB ⟨(τ (vertex (17 + i.val))).val - 17, by omega⟩ ⟨(τ (vertex (17 + j.val))).val - 17, by omega⟩, ei, ej]

private lemma PermOK_mem_L {aw bw : Nat} {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) (x : Fin 24) :
    (σ x).val < 10 ↔ x.val < 10 := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin 24)) (hτ0 : τ 0 = 0) (hτ1 : τ 1 = 1)
      (hM : ∀ y : Fin 24, 2 ≤ y.val ∧ y.val < 10 → 2 ≤ (τ y).val ∧ (τ y).val < 10)
      (y : Fin 24), y.val < 10 → (τ y).val < 10 := by
    intro τ h0 h1 hM y hy
    by_cases hy0 : y = 0; · subst hy0; rw [h0]; decide
    by_cases hy1 : y = 1; · subst hy1; rw [h1]; decide
    have hv0 : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
    have hv1 : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
    exact (hM y ⟨by omega, hy⟩).2
  rcases hσ with ⟨h0, h1, hM, hA, hB, _⟩
  constructor
  · intro hsx; by_contra hnx
    by_cases hx17 : x.val < 17
    · have := (hA x ⟨by omega, hx17⟩).1; omega
    · have := (hB x ⟨by omega, x.isLt⟩).1; omega
  · exact hfwd σ h0 h1 hM x

private lemma isNClique_comap' {α β : Type} {G : SimpleGraph β} (f : α ↪ β) {k : Nat} {S : Finset α}
    (h : (G.comap f).IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact h.1 ha hb (fun hab => hxy (congrArg f hab))

private lemma isNClique_compl_comap' {α β : Type} {G : SimpleGraph β} (f : α ↪ β) {k : Nat} {S : Finset α}
    (h : (G.comap f)ᶜ.IsNClique k S) : Gᶜ.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have hne : a ≠ b := fun hab => hxy (congrArg f hab)
  have hadj := h.1 ha hb hne
  rw [SimpleGraph.compl_adj] at hadj ⊢
  exact ⟨hxy, hadj.2⟩

private lemma degree_comap' {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) (v : Fin 24) :
    (G.comap σ).degree v = G.degree (σ v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
  · intro x _ y _ hxy; exact σ.injective hxy
  · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨σ.symm y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa using hy), by simp⟩

private lemma filter_card_eq_of_equiv' {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {S : Finset α} (hS : ∀ v, σ v ∈ S ↔ v ∈ S)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ v, P v ↔ Q (σ v)) :
    (S.filter P).card = (S.filter Q).card := by
  refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
  · intro v hv; obtain ⟨hvS, hvP⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(hS v).mpr hvS, (hPQ v).mp hvP⟩
  · intro u _ v _ h; exact σ.injective h
  · intro w hw; obtain ⟨hwS, hwQ⟩ := Finset.mem_filter.mp hw
    refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨(hS _).mp (by simpa using hwS), (hPQ _).mpr (by simpa using hwQ)⟩, by simp⟩

private lemma Model_comap {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) :
    Model aw bw (G.comap σ) := by
  have hL : ∀ v : Fin 24, v ∈ univ.filter (fun v : Fin 24 => v.val < 10) ↔ σ v ∈ univ.filter (fun v : Fin 24 => v.val < 10) := by
    intro v; simp [PermOK_mem_L hσ v]
  have hR : ∀ v : Fin 24, v ∈ univ.filter (fun v : Fin 24 => 10 ≤ v.val) ↔ σ v ∈ univ.filter (fun v : Fin 24 => 10 ≤ v.val) := by
    intro v; have := PermOK_mem_L hσ v; simp only [mem_filter, mem_univ, true_and]; omega
  rcases hσ with ⟨h0, h1, hMblk, hAblk, hBblk, heM, heA, heB⟩
  refine
    { noK4 := fun S hS => hM.noK4 (S.map σ.toEmbedding) (isNClique_comap' σ.toEmbedding hS)
      noI5 := fun S hS => hM.noI5 (S.map σ.toEmbedding) (isNClique_compl_comap' σ.toEmbedding hS)
      noTri := fun S hS hC => by
        refine hM.noTri (S.map σ.toEmbedding) ?_ (isNClique_comap' σ.toEmbedding hC)
        intro x hx; obtain ⟨v, hv, rfl⟩ := mem_map.mp hx; exact (hL v).mp (hS hv)
      outR := fun S hS hC => by
        refine hM.outR (S.map σ.toEmbedding) ?_ (isNClique_compl_comap' σ.toEmbedding hC)
        intro x hx; obtain ⟨v, hv, rfl⟩ := mem_map.mp hx; exact (hR v).mp (hS hv)
      adj01 := by change G.Adj (σ 0) (σ 1); rw [h0, h1]; exact hM.adj01
      not0M := fun x hx1 hx2 => by
        change ¬ G.Adj (σ 0) (σ x); rw [h0]
        have := hMblk x ⟨hx1, hx2⟩
        exact hM.not0M (σ x) this.1 this.2
      degL := fun v hv => by
        have hv' : (σ v).val < 10 := by
          have := (hL v).mp (mem_filter.mpr ⟨mem_univ _, hv⟩)
          exact (mem_filter.mp this).2
        have cL : ((univ.filter (fun u : Fin 24 => u.val < 10)).filter ((G.comap σ).Adj v)).card =
            ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj (σ v))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hL x).symm) (fun _ => Iff.rfl)
        have cR : ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter ((G.comap σ).Adj v)).card =
            ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj (σ v))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hR x).symm) (fun _ => Iff.rfl)
        rw [cL, cR, degree_comap' σ v]
        exact hM.degL (σ v) hv'
      degR := fun u hu => by
        have hu' : 10 ≤ (σ u).val := by
          have := (hR u).mp (mem_filter.mpr ⟨mem_univ _, hu⟩)
          exact (mem_filter.mp this).2
        have cR : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter ((G.comap σ).Adj u)).card =
            ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj (σ u))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hR x).symm) (fun _ => Iff.rfl)
        have cL : ((univ.filter (fun v : Fin 24 => v.val < 10)).filter ((G.comap σ).Adj u)).card =
            ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (σ u))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hL x).symm) (fun _ => Iff.rfl)
        rw [cR, cL, degree_comap' σ u]
        exact hM.degR (σ u) hu'
      common01 := by
        have he : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => (G.comap σ).Adj 0 u ∧ (G.comap σ).Adj 1 u)).card =
            ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card := by
          refine filter_card_eq_of_equiv' σ (fun x => (hR x).symm) (fun x => ?_)
          change (G.Adj (σ 0) (σ x) ∧ G.Adj (σ 1) (σ x)) ↔ _; rw [h0, h1]
        rw [he]; exact hM.common01
      hex_x := by
        obtain ⟨x, hx2, hx10, hxc⟩ := hM.hex_x
        have hxm := (PermOK_mem_L ⟨h0, h1, hMblk, hAblk, hBblk, heM, heA, heB⟩ (σ.symm x))
        have hxs2 : 2 ≤ (σ.symm x).val := by
          by_contra hlt
          have hval : (σ.symm x).val = 0 ∨ (σ.symm x).val = 1 := by omega
          rcases hval with h0' | h1'
          · have he0 : σ.symm x = 0 := Fin.ext h0'
            have : x = 0 := by simpa [he0, h0] using (σ.apply_symm_apply x).symm
            rw [this] at hx2; simp at hx2
          · have he1 : σ.symm x = 1 := Fin.ext h1'
            have : x = 1 := by simpa [he1, h1] using (σ.apply_symm_apply x).symm
            rw [this] at hx2; simp at hx2
        have hxs10 : (σ.symm x).val < 10 := hxm.mp (by simpa using hx10)
        refine ⟨σ.symm x, hxs2, hxs10, ?_⟩
        have he : ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (fun u => (G.comap σ).Adj 0 u ∨ (G.comap σ).Adj (σ.symm x) u)).card =
            ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card := by
          refine filter_card_eq_of_equiv' σ (fun u => (hR u).symm) (fun u => ?_)
          change (G.Adj (σ 0) (σ u) ∨ G.Adj (σ (σ.symm x)) (σ u)) ↔ _; rw [h0, σ.apply_symm_apply]
        rw [he]; exact hxc
      yes0A := fun i => by
        have hi7 := i.isLt
        change G.Adj (σ 0) (σ ⟨10 + i.val, by omega⟩); rw [h0]
        have hi := hAblk ⟨10 + i.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have heq : σ ⟨10 + i.val, by omega⟩ = ⟨10 + ((σ ⟨10 + i.val, by omega⟩).val - 10), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hM.yes0A ⟨(σ ⟨10 + i.val, by omega⟩).val - 10, by omega⟩
      not0B := fun j => by
        have hj7 := j.isLt
        change ¬ G.Adj (σ 0) (σ ⟨17 + j.val, by omega⟩); rw [h0]
        have hj := hBblk ⟨17 + j.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have heq : σ ⟨17 + j.val, by omega⟩ = ⟨17 + ((σ ⟨17 + j.val, by omega⟩).val - 17), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hM.not0B ⟨(σ ⟨17 + j.val, by omega⟩).val - 17, by omega⟩
      pinM := fun i j hij => by
        have hi8 := i.isLt; have hj8 := j.isLt
        change G.Adj (σ ⟨2 + i.val, by omega⟩) (σ ⟨2 + j.val, by omega⟩) ↔ _
        have vi : (⟨2 + i.val, by omega⟩ : Fin 24) = vertex (2 + i.val) := Fin.ext (by change 2 + i.val = (2 + i.val) % 24; omega)
        have vj : (⟨2 + j.val, by omega⟩ : Fin 24) = vertex (2 + j.val) := Fin.ext (by change 2 + j.val = (2 + j.val) % 24; omega)
        rw [vi, vj]
        have hi := hMblk (vertex (2 + i.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have hj := hMblk (vertex (2 + j.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have := heM i j
        have eb : edgeBit m8Word i.val j.val = m8Word.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          have hne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
          simp [edgeBit, hne, Nat.max_eq_right (Nat.le_of_lt hij), Nat.min_eq_left (Nat.le_of_lt hij)]
        have eb' := edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (x := (σ (vertex (2 + i.val))).val - 2) (y := (σ (vertex (2 + j.val))).val - 2) (by omega) (by omega)
        have ei : vertex (2 + ((σ (vertex (2 + i.val))).val - 2)) = σ (vertex (2 + i.val)) :=
          Fin.ext (by change (2 + ((σ (vertex (2 + i.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have ej : vertex (2 + ((σ (vertex (2 + j.val))).val - 2)) = σ (vertex (2 + j.val)) :=
          Fin.ext (by change (2 + ((σ (vertex (2 + j.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm
      pinA := fun i j hij => by
        have hi7 := i.isLt; have hj7 := j.isLt
        change G.Adj (σ ⟨10 + i.val, by omega⟩) (σ ⟨10 + j.val, by omega⟩) ↔ _
        have vi : (⟨10 + i.val, by omega⟩ : Fin 24) = vertex (10 + i.val) := Fin.ext (by change 10 + i.val = (10 + i.val) % 24; omega)
        have vj : (⟨10 + j.val, by omega⟩ : Fin 24) = vertex (10 + j.val) := Fin.ext (by change 10 + j.val = (10 + j.val) % 24; omega)
        rw [vi, vj]
        have hi := hAblk (vertex (10 + i.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have hj := hAblk (vertex (10 + j.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have := heA i j
        have eb : edgeBit aw i.val j.val = aw.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          have hne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
          simp [edgeBit, hne, Nat.max_eq_right (Nat.le_of_lt hij), Nat.min_eq_left (Nat.le_of_lt hij)]
        have eb' := edgeBit_adj_iff 7 10 aw (by omega) hM.pinA (x := (σ (vertex (10 + i.val))).val - 10) (y := (σ (vertex (10 + j.val))).val - 10) (by omega) (by omega)
        have ei : vertex (10 + ((σ (vertex (10 + i.val))).val - 10)) = σ (vertex (10 + i.val)) :=
          Fin.ext (by change (10 + ((σ (vertex (10 + i.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have ej : vertex (10 + ((σ (vertex (10 + j.val))).val - 10)) = σ (vertex (10 + j.val)) :=
          Fin.ext (by change (10 + ((σ (vertex (10 + j.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm
      pinB := fun i j hij => by
        have hi7 := i.isLt; have hj7 := j.isLt
        change G.Adj (σ ⟨17 + i.val, by omega⟩) (σ ⟨17 + j.val, by omega⟩) ↔ _
        have vi : (⟨17 + i.val, by omega⟩ : Fin 24) = vertex (17 + i.val) := Fin.ext (by change 17 + i.val = (17 + i.val) % 24; omega)
        have vj : (⟨17 + j.val, by omega⟩ : Fin 24) = vertex (17 + j.val) := Fin.ext (by change 17 + j.val = (17 + j.val) % 24; omega)
        rw [vi, vj]
        have hi := hBblk (vertex (17 + i.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have hj := hBblk (vertex (17 + j.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have := heB i j
        have eb : edgeBit bw i.val j.val = bw.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          have hne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
          simp [edgeBit, hne, Nat.max_eq_right (Nat.le_of_lt hij), Nat.min_eq_left (Nat.le_of_lt hij)]
        have eb' := edgeBit_adj_iff 7 17 bw (by omega) hM.pinB (x := (σ (vertex (17 + i.val))).val - 17) (y := (σ (vertex (17 + j.val))).val - 17) (by omega) (by omega)
        have ei : vertex (17 + ((σ (vertex (17 + i.val))).val - 17)) = σ (vertex (17 + i.val)) :=
          Fin.ext (by change (17 + ((σ (vertex (17 + i.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have ej : vertex (17 + ((σ (vertex (17 + j.val))).val - 17)) = σ (vertex (17 + j.val)) :=
          Fin.ext (by change (17 + ((σ (vertex (17 + j.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm }

private def wordForKind (aw bw kind : Nat) : Nat :=
  if kind == 0 then m8Word else if kind == 1 then aw else bw

private def sizeForKind (kind : Nat) : Nat :=
  if kind == 0 then 8 else 7

private lemma applyPermV_lt24 {kind : Nat} {p : List Nat} {n : Nat}
    (hn : n = sizeForKind kind) (hb : ∀ i < n, p.getD i n < n) {x : Nat} (hx : x < 24) :
    applyPermV kind p x < 24 := by
  have hget : ∀ k, k < n → p.getD k k < n := fun k hk => by
    by_cases hl : k < p.length
    · have h1 := hb k hk; rw [List.getD_eq_getElem _ _ hl] at h1 ⊢; exact h1
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hl)]; exact hk
  unfold applyPermV
  split_ifs with h0 h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
    rcases h0 with ⟨⟨hk0, hx2⟩, hx10⟩; subst hk0
    simp [sizeForKind] at hn; subst hn
    have := hget (x - 2) (by omega); omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨hk1, h10⟩, h17⟩; subst hk1
    simp [sizeForKind] at hn; subst hn
    have := hget (x - 10) (by omega); omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨hk2, h17⟩, h24⟩; subst hk2
    simp [sizeForKind] at hn; subst hn
    have := hget (x - 17) (by omega); omega
  · exact hx

private lemma isAutWord_props {n w : Nat} {p : List Nat} (hp : isAutWord n w p = true) :
    p.length = n ∧
    (∀ i < n, p.getD i n < n) ∧
    (∀ i < n, ∀ j < n, i ≠ j → p.getD i n ≠ p.getD j n) ∧
    (∀ i < n, ∀ j < n, edgeBit w i j = edgeBit w (p.getD i n) (p.getD j n)) := by
  unfold isAutWord at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨hlen, hlt⟩, hedge⟩
  refine ⟨hlen, hlt, ?_, ?_⟩
  · intro i hi j hj hij
    rcases (hedge i hi j hj).1 with heq | hne
    · exact absurd heq hij
    · exact hne
  · intro i hi j hj
    exact (hedge i hi j hj).2

private lemma applyPermV_inj {kind n w : Nat} {p : List Nat}
    (hp : isAutWord n w p = true) (hn : n = sizeForKind kind)
    (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) :
    ∀ x y : Nat, x < 24 → y < 24 → applyPermV kind p x = applyPermV kind p y → x = y := by
  subst hn
  rcases isAutWord_props hp with ⟨hlen, hlt, hinj, _⟩
  intro x y hx hy hxy
  unfold applyPermV at hxy
  rcases hk with rfl | rfl | rfl
  · have hk00 : (0 == 0) = true := rfl
    have hk01 : (0 == 1) = false := rfl
    have hk02 : (0 == 2) = false := rfl
    simp only [sizeForKind, hk00, ↓reduceIte] at hlen hlt hinj
    simp only [hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hxy
    split_ifs at hxy with hxM hyM hyM'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxM hyM
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hxy
      have := hinj (x - 2) (by omega) (y - 2) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      by_cases he : x - 2 = y - 2; · omega
      · exact absurd (by omega) (this he)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxM hyM
      have := hlt (x - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxM hyM'
      have := hlt (y - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · exact hxy
  · have hk0 : (1 == 0) = false := rfl
    have hk1 : (1 == 1) = true := rfl
    have hk12 : (1 == 2) = false := rfl
    simp only [sizeForKind, hk0, Bool.false_eq_true, ↓reduceIte] at hlen hlt hinj
    simp only [hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hxy
    split_ifs at hxy with hxA hyA hyA'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxA hyA
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hxy
      have := hinj (x - 10) (by omega) (y - 10) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      by_cases he : x - 10 = y - 10; · omega
      · exact absurd (by omega) (this he)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxA hyA
      have := hlt (x - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxA hyA'
      have := hlt (y - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · exact hxy
  · have hk0 : (2 == 0) = false := rfl
    have hk1 : (2 == 1) = false := rfl
    have hk2 : (2 == 2) = true := rfl
    simp only [sizeForKind, hk0, Bool.false_eq_true, ↓reduceIte] at hlen hlt hinj
    simp only [hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hxy
    split_ifs at hxy with hxB hyB hyB'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxB hyB
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hxy
      have := hinj (x - 17) (by omega) (y - 17) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      by_cases he : x - 17 = y - 17; · omega
      · exact absurd (by omega) (this he)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxB hyB
      have := hlt (x - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxB hyB'
      have := hlt (y - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · exact hxy

private noncomputable def permOfSpec (kind n w : Nat) (p : List Nat) (hp : isAutWord n w p = true)
    (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) : Equiv.Perm (Fin 24) :=
  let hlt := (isAutWord_props hp).2.1
  let f : Fin 24 → Fin 24 := fun x => ⟨applyPermV kind p x.val, applyPermV_lt24 hn hlt x.isLt⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y h => Fin.ext (applyPermV_inj hp hn hk x.val y.val x.isLt y.isLt (congrArg Fin.val h)), rfl⟩
  Equiv.ofBijective f hbij

private lemma permOfSpec_apply {kind n w : Nat} {p : List Nat} (hp : isAutWord n w p = true)
    (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) (x : Nat) (hx : x < 24) :
    (permOfSpec kind n w p hp hn hk ⟨x, hx⟩).val = applyPermV kind p x := rfl

private lemma permOfSpec_OK {aw bw kind n w : Nat} {p : List Nat}
    (hp : isAutWord n w p = true) (hn : n = sizeForKind kind) (hw : w = wordForKind aw bw kind)
    (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) :
    PermOK aw bw (permOfSpec kind n w p hp hn hk) := by
  subst hn hw
  rcases isAutWord_props hp with ⟨hlen, hlt, _, hedge⟩
  have hval : ∀ x : Fin 24, (permOfSpec kind (sizeForKind kind) (wordForKind aw bw kind) p hp rfl hk x).val = applyPermV kind p x.val := fun _ => rfl
  rcases hk with rfl | rfl | rfl
  · have hk00 : (0 == 0) = true := rfl
    have hk01 : (0 == 1) = false := rfl
    have hk02 : (0 == 2) = false := rfl
    simp only [sizeForKind, wordForKind, hk00, ↓reduceIte] at hlen hlt hedge
    refine ⟨Fin.ext (by rw [hval]; simp [applyPermV]), Fin.ext (by rw [hval]; simp [applyPermV]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp [hx]), List.getD_eq_getElem _ _ (by omega)]
      have := hlt (x.val - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
    · intro x hx; rw [hval]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro i j
      have hi8 := i.isLt; have hj8 := j.isLt
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp; omega), if_pos (by simp; omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have he := hedge i.val i.isLt j.val j.isLt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact he
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
  · have hk0 : (1 == 0) = false := rfl
    have hk1 : (1 == 1) = true := rfl
    have hk12 : (1 == 2) = false := rfl
    simp only [sizeForKind, wordForKind, hk0, hk1, Bool.false_eq_true, ↓reduceIte] at hlen hlt hedge
    refine ⟨Fin.ext (by rw [hval]; simp [applyPermV]), Fin.ext (by rw [hval]; simp [applyPermV]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp [hx]), List.getD_eq_getElem _ _ (by omega)]
      have := hlt (x.val - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro i j
      have hi8 := i.isLt; have hj8 := j.isLt
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp; omega), if_pos (by simp; omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have he := hedge i.val i.isLt j.val j.isLt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact he
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
  · have hk0 : (2 == 0) = false := rfl
    have hk1 : (2 == 1) = false := rfl
    have hk2 : (2 == 2) = true := rfl
    simp only [sizeForKind, wordForKind, hk0, hk1, Bool.false_eq_true, ↓reduceIte] at hlen hlt hedge
    refine ⟨Fin.ext (by rw [hval]; simp [applyPermV]), Fin.ext (by rw [hval]; simp [applyPermV]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp [hx]), List.getD_eq_getElem _ _ (by omega)]
      have := hlt (x.val - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
    · intro i j
      have hi8 := i.isLt; have hj8 := j.isLt
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp; omega), if_pos (by simp; omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have he := hedge i.val i.isLt j.val j.isLt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact he

-- Scoring & lex-min orbit selection
private def scoreFromPerm (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) (acc : Nat) : List (Nat × Nat) → Nat
  | [] => acc
  | pr :: rest =>
    scoreFromPerm G σ (2 * acc + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) rest

private lemma scoreFromPerm_strict_mono {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {σ1 σ2 : Equiv.Perm (Fin 24)} :
    ∀ (xs : List (Nat × Nat)) {a1 a2 : Nat}, a2 < a1 →
      scoreFromPerm G σ2 a2 xs < scoreFromPerm G σ1 a1 xs
  | [], _, _, h => h
  | _ :: xs, _, _, h => scoreFromPerm_strict_mono xs (by split_ifs <;> omega)

private theorem exists_lexmin_orbit {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) :
    ∃ σ0 : Equiv.Perm (Fin 24), PermOK aw bw σ0 ∧
      ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
        scoreFromPerm G σ0 0 freeEdgesSym ≤ scoreFromPerm G (σ0 * τ) 0 freeEdgesSym := by
  classical
  let S : Finset (Equiv.Perm (Fin 24)) := univ.filter (fun σ => PermOK aw bw σ)
  have hne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, PermOK_one aw bw⟩⟩
  obtain ⟨σ0, hσ0_mem, hσ0_min⟩ := Finset.exists_min_image S (fun σ => scoreFromPerm G σ 0 freeEdgesSym) hne
  have hσ0_ok : PermOK aw bw σ0 := (Finset.mem_filter.mp hσ0_mem).2
  refine ⟨σ0, hσ0_ok, fun τ hτ => ?_⟩
  exact hσ0_min (σ0 * τ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, PermOK_comp hσ0_ok hτ⟩)

private lemma freeEdgesSym_ok :
    ∀ pr ∈ freeEdgesSym, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true := by
  decide +kernel

private lemma ev_inj_free {u1 v1 u2 v2 : Nat} (hu1 : u1 < 24) (hv1 : v1 < 24) (hf1 : isFreePair u1 v1 = true)
    (hu2 : u2 < 24) (hv2 : v2 < 24) (hf2 : isFreePair u2 v2 = true) (heq : ev u1 v1 = ev u2 v2) :
    (min u1 v1 = min u2 v2 ∧ max u1 v1 = max u2 v2) := by
  have h1 := ev_spec ⟨u1, hu1⟩ ⟨v1, hv1⟩ hf1
  have h2 := ev_spec ⟨u2, hu2⟩ ⟨v2, hv2⟩ hf2
  rw [heq] at h1
  exact Prod.ext_iff.mp (Option.some.inj (h1.symm.trans h2))

private lemma adj_of_ev_eq {G : SimpleGraph (Fin 24)} {u1 v1 u2 v2 : Nat}
    (hu1 : u1 < 24) (hv1 : v1 < 24) (hf1 : isFreePair u1 v1 = true)
    (hu2 : u2 < 24) (hv2 : v2 < 24) (hf2 : isFreePair u2 v2 = true) (heq : ev u1 v1 = ev u2 v2) :
    G.Adj (vertex u1) (vertex v1) ↔ G.Adj (vertex u2) (vertex v2) := by
  obtain ⟨hm, hM⟩ := ev_inj_free hu1 hv1 hf1 hu2 hv2 hf2 heq
  have hpair : ∀ x y : Nat, G.Adj (vertex x) (vertex y) ↔ G.Adj (vertex (min x y)) (vertex (max x y)) := by
    intro x y; by_cases hxy : x ≤ y
    · simp [min_eq_left hxy, max_eq_right hxy]
    · simp [min_eq_right (by omega : y ≤ x), max_eq_left (by omega : y ≤ x), G.adj_comm]
  rw [hpair u1 v1, hpair u2 v2, hm, hM]

private lemma applyPermV_free {kind n w : Nat} {p : List Nat}
    (hp : isAutWord n w p = true) (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2)
    {x y : Nat} (hx : x < 24) (hy : y < 24) (hf : isFreePair x y = true) :
    applyPermV kind p x < 24 ∧ applyPermV kind p y < 24 ∧ isFreePair (applyPermV kind p x) (applyPermV kind p y) = true := by
  rcases isAutWord_props hp with ⟨hlen, hlt, _, _⟩
  refine ⟨applyPermV_lt24 hn hlt hx, applyPermV_lt24 hn hlt hy, ?_⟩
  have hblk : ∀ z < 24,
      (z = 0 → applyPermV kind p z = 0) ∧
      (z = 1 → applyPermV kind p z = 1) ∧
      ((2 ≤ z ∧ z < 10) → 2 ≤ applyPermV kind p z ∧ applyPermV kind p z < 10) ∧
      ((10 ≤ z ∧ z < 17) → 10 ≤ applyPermV kind p z ∧ applyPermV kind p z < 17) ∧
      ((17 ≤ z ∧ z < 24) → 17 ≤ applyPermV kind p z ∧ applyPermV kind p z < 24) := by
    intro z hz
    rcases hk with rfl | rfl | rfl <;> simp [sizeForKind] at hn <;> subst hn
    · have hk00 : (0 == 0) = true := rfl; have hk01 : (0 == 1) = false := rfl; have hk02 : (0 == 2) = false := rfl
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => by subst h; simp, fun h => by subst h; simp, ?_, ?_, ?_⟩
      · intro h; rw [if_pos (by simp [h]), List.getD_eq_getElem _ _ (by omega)]
        have := hlt (z - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_neg (by simp; omega)]; exact h
    · have hk10 : (1 == 0) = false := rfl; have hk11 : (1 == 1) = true := rfl; have hk12 : (1 == 2) = false := rfl
      simp only [applyPermV, hk10, hk11, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => by subst h; simp, fun h => by subst h; simp, ?_, ?_, ?_⟩
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_pos (by simp [h]), List.getD_eq_getElem _ _ (by omega)]
        have := hlt (z - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
      · intro h; rw [if_neg (by simp; omega)]; exact h
    · have hk20 : (2 == 0) = false := rfl; have hk21 : (2 == 1) = false := rfl; have hk22 : (2 == 2) = true := rfl
      simp only [applyPermV, hk20, hk21, hk22, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => by subst h; simp, fun h => by subst h; simp, ?_, ?_, ?_⟩
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_pos (by simp [h]), List.getD_eq_getElem _ _ (by omega)]
        have := hlt (z - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
  unfold isFreePair at hf ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf ⊢
  have hx0 := hblk x hx; have hy0 := hblk y hy
  rcases hf with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · by_cases hxy : x ≤ y
    · have hm := Nat.min_eq_left hxy; have hM := Nat.max_eq_right hxy; rw [hm] at h1; rw [hM] at h2 h3
      have ax := hx0.2.1 h1; have ay := hy0.2.2.1 ⟨h2, h3⟩
      left; left; rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]; omega
    · have hm := Nat.min_eq_right (by omega : y ≤ x); have hM := Nat.max_eq_left (by omega : y ≤ x); rw [hm] at h1; rw [hM] at h2 h3
      have ay := hy0.2.1 h1; have ax := hx0.2.2.1 ⟨h2, h3⟩
      left; left; rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; omega
  · by_cases hxy : x ≤ y
    · have hm := Nat.min_eq_left hxy; have hM := Nat.max_eq_right hxy; rw [hm] at h1 h2; rw [hM] at h3 h4
      have ax : 1 ≤ applyPermV kind p x ∧ applyPermV kind p x < 10 := by
        by_cases hx1 : x = 1; · rw [hx0.2.1 hx1]; omega
        · have := hx0.2.2.1 ⟨by omega, h2⟩; omega
      have ay : 10 ≤ applyPermV kind p y ∧ applyPermV kind p y < 24 := by
        by_cases hy17 : y < 17; · have := hy0.2.2.2.1 ⟨h3, hy17⟩; omega
        · have := hy0.2.2.2.2 ⟨by omega, h4⟩; omega
      left; right; rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]; omega
    · have hm := Nat.min_eq_right (by omega : y ≤ x); have hM := Nat.max_eq_left (by omega : y ≤ x); rw [hm] at h1 h2; rw [hM] at h3 h4
      have ay : 1 ≤ applyPermV kind p y ∧ applyPermV kind p y < 10 := by
        by_cases hy1 : y = 1; · rw [hy0.2.1 hy1]; omega
        · have := hy0.2.2.1 ⟨by omega, h2⟩; omega
      have ax : 10 ≤ applyPermV kind p x ∧ applyPermV kind p x < 24 := by
        by_cases hx17 : x < 17; · have := hx0.2.2.2.1 ⟨h3, hx17⟩; omega
        · have := hx0.2.2.2.2 ⟨by omega, h4⟩; omega
      left; right; rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; omega
  · by_cases hxy : x ≤ y
    · have hm := Nat.min_eq_left hxy; have hM := Nat.max_eq_right hxy; rw [hm] at h1 h2; rw [hM] at h3 h4
      have ax := hx0.2.2.2.1 ⟨h1, h2⟩; have ay := hy0.2.2.2.2 ⟨h3, h4⟩
      right; rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]; omega
    · have hm := Nat.min_eq_right (by omega : y ≤ x); have hM := Nat.max_eq_left (by omega : y ≤ x); rw [hm] at h1 h2; rw [hM] at h3 h4
      have ay := hy0.2.2.2.1 ⟨h1, h2⟩; have ax := hx0.2.2.2.2 ⟨h3, h4⟩
      right; rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; omega

private def takePairsAux (kind : Nat) (perm : List Nat) (dLim : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | acc, [] => acc
  | acc, pr :: rest =>
    if acc.length ≥ dLim then acc
    else
      let u := ev pr.1 pr.2
      let v := ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)
      if u != v then takePairsAux kind perm dLim (acc ++ [(u, v)]) rest
      else takePairsAux kind perm dLim acc rest

private lemma takePairs_eq_aux (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim : Nat) :
    takePairs kind perm freeEdges dLim = takePairsAux kind perm dLim [] freeEdges := by
  unfold takePairs
  have hgen : ∀ (xs acc : List (Nat × Nat)),
      xs.foldl (fun acc pr =>
        if acc.length ≥ dLim then acc
        else
          let u := ev pr.1 pr.2
          let v := ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)
          if u != v then acc ++ [(u, v)] else acc) acc = takePairsAux kind perm dLim acc xs := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons pr rest ih =>
      intro acc
      rw [List.foldl_cons]
      conv_rhs => unfold takePairsAux
      by_cases hlen : acc.length ≥ dLim
      · rw [if_pos hlen, if_pos hlen]
        clear ih
        induction rest generalizing acc with
        | nil => rfl
        | cons _ _ ih2 => rw [List.foldl_cons, if_pos hlen]; exact ih2 acc hlen
      · rw [if_neg hlen, if_neg hlen]; dsimp only
        by_cases huv : (ev pr.1 pr.2 != ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) = true
        · rw [if_pos huv, if_pos huv]; exact ih _
        · rw [if_neg huv, if_neg huv]; exact ih _
  exact hgen freeEdges []

private lemma takePairsAux_lt183 {kind n w : Nat} {perm : List Nat}
    (hp : isAutWord n w perm = true) (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2)
    (dLim : Nat) :
    ∀ (xs acc : List (Nat × Nat)),
      (∀ pr ∈ xs, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true) →
      (∀ q ∈ acc, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2) →
      ∀ q ∈ takePairsAux kind perm dLim acc xs, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2
  | [], acc, _, hacc, q, hq => hacc q hq
  | pr :: rest, acc, hxs, hacc, q, hq => by
    unfold takePairsAux at hq
    by_cases hlen : acc.length ≥ dLim
    · rw [if_pos hlen] at hq; exact hacc q hq
    · rw [if_neg hlen] at hq
      dsimp only at hq
      by_cases huv : (ev pr.1 pr.2 != ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) = true
      · rw [if_pos huv] at hq
        have hpr := hxs pr List.mem_cons_self
        have hap := applyPermV_free hp hn hk hpr.1 hpr.2.1 hpr.2.2
        have h1 : ev pr.1 pr.2 < 183 := ev_lt ⟨pr.1, hpr.1⟩ ⟨pr.2, hpr.2.1⟩ hpr.2.2
        have h2 : ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) < 183 :=
          ev_lt ⟨_, hap.1⟩ ⟨_, hap.2.1⟩ hap.2.2
        have hne : ev pr.1 pr.2 ≠ ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) := bne_iff_ne.mp huv
        refine takePairsAux_lt183 hp hn hk dLim rest (acc ++ [(ev pr.1 pr.2, ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2))])
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ q hq
        intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hacc y hy
        · exact ⟨h1, h2, hne⟩
      · rw [if_neg huv] at hq
        exact takePairsAux_lt183 hp hn hk dLim rest acc (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hacc q hq

private lemma takePairsAux_lex {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {kind n w : Nat} {perm : List Nat}
    (hp : isAutWord n w perm = true) (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2)
    {σ : Equiv.Perm (Fin 24)}
    (hσ : ∀ x : Nat, (hx : x < 24) → σ (vertex x) = vertex (applyPermV kind perm x))
    {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v) (dLim : Nat) :
    ∀ (xs acc : List (Nat × Nat)) (accS : Nat),
      (∀ pr ∈ xs, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true) →
      ((∀ q ∈ acc, a q.1 = a q.2) → scoreFromPerm G 1 accS xs ≤ scoreFromPerm G σ accS xs) →
      (∀ t < acc.length, (∀ j < t, a acc[j]!.1 = a acc[j]!.2) → ¬ (a acc[t]!.1 = true ∧ a acc[t]!.2 = false)) →
      ∀ t < (takePairsAux kind perm dLim acc xs).length,
        (∀ j < t, a (takePairsAux kind perm dLim acc xs)[j]!.1 = a (takePairsAux kind perm dLim acc xs)[j]!.2) →
        ¬ (a (takePairsAux kind perm dLim acc xs)[t]!.1 = true ∧ a (takePairsAux kind perm dLim acc xs)[t]!.2 = false)
  | [], acc, _, _, _, hacc, t, ht, hpj => hacc t ht hpj
  | pr :: rest, acc, accS, hxs, hsc, hacc, t, ht, hpj => by
    unfold takePairsAux at ht hpj ⊢
    have hpr := hxs pr List.mem_cons_self
    have hap := applyPermV_free hp hn hk hpr.1 hpr.2.1 hpr.2.2
    have h1 : ev pr.1 pr.2 < 183 := ev_lt ⟨pr.1, hpr.1⟩ ⟨pr.2, hpr.2.1⟩ hpr.2.2
    have h2 : ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) < 183 :=
      ev_lt ⟨_, hap.1⟩ ⟨_, hap.2.1⟩ hap.2.2
    have hau : a (ev pr.1 pr.2) = decide (G.Adj (vertex pr.1) (vertex pr.2)) :=
      (ha _ h1).trans (assignment0_ev G hpr.1 hpr.2.1 hpr.2.2)
    have hav : a (ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) =
        decide (G.Adj (σ (vertex pr.1)) (σ (vertex pr.2))) := by
      rw [ha _ h2, assignment0_ev G hap.1 hap.2.1 hap.2.2, hσ pr.1 hpr.1, hσ pr.2 hpr.2.1]
    by_cases hlen : acc.length ≥ dLim
    · rw [if_pos hlen] at ht hpj ⊢
      exact hacc t ht hpj
    · rw [if_neg hlen] at ht hpj ⊢
      dsimp only at ht hpj ⊢
      by_cases huv : (ev pr.1 pr.2 != ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) = true
      · rw [if_pos huv] at ht hpj ⊢
        let q := (ev pr.1 pr.2, ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2))
        have hacc' : ∀ t' < (acc ++ [q]).length,
            (∀ j < t', a (acc ++ [q])[j]!.1 = a (acc ++ [q])[j]!.2) →
            ¬ (a (acc ++ [q])[t']!.1 = true ∧ a (acc ++ [q])[t']!.2 = false) := by
          intro t' ht' hj' ⟨hpt1, hpt2⟩
          simp only [List.length_append, List.length_singleton] at ht'
          by_cases hlt : t' < acc.length
          · have hj'' : ∀ j < t', a acc[j]!.1 = a acc[j]!.2 := by
              intro j hj
              have heq := hj' j hj
              simp only [getElem!_pos (acc ++ [q]) j (by simp; omega), List.getElem_append_left (by omega : j < acc.length)] at heq
              simpa only [getElem!_pos acc j (by omega)] using heq
            simp only [getElem!_pos (acc ++ [q]) t' (by simp; omega), List.getElem_append_left hlt] at hpt1 hpt2
            have hpt1' : a acc[t']!.1 = true := by simpa only [getElem!_pos acc t' hlt] using hpt1
            have hpt2' : a acc[t']!.2 = false := by simpa only [getElem!_pos acc t' hlt] using hpt2
            exact hacc t' hlt hj'' ⟨hpt1', hpt2'⟩
          · have heqt : t' = acc.length := by omega
            subst heqt
            have hall : ∀ r ∈ acc, a r.1 = a r.2 := by
              intro r hr
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
              have heq := hj' j hj
              simp only [getElem!_pos (acc ++ [q]) j (by simp; omega), List.getElem_append_left hj] at heq
              exact heq
            have hsc0 := hsc hall
            unfold scoreFromPerm at hsc0
            simp only [getElem!_pos (acc ++ [q]) acc.length (by simp), List.getElem_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem_singleton] at hpt1 hpt2
            have hG1 : G.Adj (vertex pr.1) (vertex pr.2) := by
              have : decide (G.Adj (vertex pr.1) (vertex pr.2)) = true := hau ▸ hpt1
              exact decide_eq_true_eq.mp this
            have hG2 : ¬ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
              intro h
              have : decide (G.Adj (σ (vertex pr.1)) (σ (vertex pr.2))) = true := decide_eq_true h
              rw [← hav, hpt2] at this; cases this
            have h1eq : (1 : Equiv.Perm (Fin 24)) (vertex pr.1) = vertex pr.1 := rfl
            have h2eq : (1 : Equiv.Perm (Fin 24)) (vertex pr.2) = vertex pr.2 := rfl
            simp only [h1eq, h2eq, if_pos hG1, if_neg hG2] at hsc0
            have hltS := scoreFromPerm_strict_mono rest (G := G) (σ1 := (1 : Equiv.Perm (Fin 24))) (σ2 := σ) (by omega : 2 * accS + 0 < 2 * accS + 1)
            omega
        refine takePairsAux_lex hp hn hk hσ ha dLim rest (acc ++ [q])
          (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0)
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ hacc' t ht hpj
        intro hall'
        have hall : ∀ r ∈ acc, a r.1 = a r.2 := fun r hr => hall' r (List.mem_append_left _ hr)
        have hqeq : a q.1 = a q.2 := hall' q (List.mem_append_right _ List.mem_cons_self)
        have hsc0 := hsc hall
        unfold scoreFromPerm at hsc0
        have hiff : G.Adj (vertex pr.1) (vertex pr.2) ↔ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
          rw [← decide_eq_true_eq (p := G.Adj (vertex pr.1) (vertex pr.2)),
              ← decide_eq_true_eq (p := G.Adj (σ (vertex pr.1)) (σ (vertex pr.2))), ← hau, ← hav, hqeq]
        have hbit : (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) =
            (if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) := by
          by_cases hG : G.Adj (vertex pr.1) (vertex pr.2)
          · simp [hG, hiff.mp hG]
          · simp [hG, mt hiff.mpr hG]
        change scoreFromPerm G 1 (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) rest ≤
            scoreFromPerm G σ (2 * accS + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) rest at hsc0
        rw [hbit] at hsc0
        exact hsc0
      · rw [if_neg huv] at ht hpj ⊢
        refine takePairsAux_lex hp hn hk hσ ha dLim rest acc
          (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0)
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ hacc t ht hpj
        intro hall
        have hsc0 := hsc hall
        unfold scoreFromPerm at hsc0
        have hev_eq : ev pr.1 pr.2 = ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) := by
          by_contra hne; exact huv (bne_iff_ne.mpr hne)
        have hiff1 := adj_of_ev_eq (G := G) hpr.1 hpr.2.1 hpr.2.2 hap.1 hap.2.1 hap.2.2 hev_eq
        have hiff : G.Adj (vertex pr.1) (vertex pr.2) ↔ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
          rw [hσ pr.1 hpr.1, hσ pr.2 hpr.2.1]; exact hiff1
        have hbit : (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) =
            (if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) := by
          by_cases hG : G.Adj (vertex pr.1) (vertex pr.2)
          · simp [hG, hiff.mp hG]
          · simp [hG, mt hiff.mpr hG]
        change scoreFromPerm G 1 (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) rest ≤
            scoreFromPerm G σ (2 * accS + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) rest at hsc0
        rw [hbit] at hsc0
        exact hsc0

private lemma symSpecClauses_eq_go (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim nv : Nat) :
    symSpecClauses kind perm freeEdges dLim nv =
      symSpecGo (takePairs kind perm freeEdges dLim) none nv [] := rfl

private def symSpecAssignGo (a : Nat → Bool) : List (Nat × Nat) → Option Nat → Nat → (Nat → Bool) × Nat
  | [], _, nv => (a, nv)
  | (_, _) :: [], _, nv => (a, nv)
  | (u, v) :: r :: rs, prev, nv =>
    let e := nv
    let pval := match prev with | none => true | some p => a p
    let a' := fun x => if x == e then pval && (a u == a v) else a x
    symSpecAssignGo a' (r :: rs) (some e) (nv + 1)

private lemma symSpecAssignGo_preserves :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (a : Nat → Bool),
      nv ≤ (symSpecAssignGo a ps prev nv).2 ∧
      (∀ x < nv, (symSpecAssignGo a ps prev nv).1 x = a x)
  | [], _, nv, a => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | (_, _) :: [], _, nv, a => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | (u, v) :: r :: rs, prev, nv, a => by
    unfold symSpecAssignGo
    set a' := fun x => if x == nv then (match prev with | none => true | some p => a p) && (a u == a v) else a x
    have ih := symSpecAssignGo_preserves (r :: rs) (some nv) (nv + 1) a'
    refine ⟨Nat.le_trans (Nat.le_succ nv) ih.1, fun x hx => ?_⟩
    rw [ih.2 x (by omega)]
    simp [a', Nat.ne_of_lt hx]

private lemma symSpecGo_nv_eq :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (acc : List (Nat × Nat)) (a : Nat → Bool),
      (symSpecGo ps prev nv acc).2 = (symSpecAssignGo a ps prev nv).2
  | [], _, nv, _, _ => rfl
  | (_, _) :: [], _, nv, _, _ => rfl
  | (u, v) :: r :: rs, prev, nv, acc, a => symSpecGo_nv_eq (r :: rs) (some nv) (nv + 1) _ _

private def LexOK (a : Nat → Bool) (ps : List (Nat × Nat)) : Prop :=
  ∀ t < ps.length, (∀ j < t, a ps[j]!.1 = a ps[j]!.2) → ¬ (a ps[t]!.1 = true ∧ a ps[t]!.2 = false)

private lemma LexOK_tail {a a' : Nat → Bool} {u v : Nat} {rs : List (Nat × Nat)} {nv : Nat}
    (hu : u < nv) (hv : v < nv) (hrs : ∀ q ∈ rs, q.1 < nv ∧ q.2 < nv)
    (heq : ∀ x < nv, a' x = a x) (huv : a u = a v)
    (hlex : LexOK a ((u, v) :: rs)) : LexOK a' rs := by
  intro t ht hj hbad
  have ht' : t + 1 < ((u, v) :: rs).length := by simp; omega
  have hj' : ∀ j < t + 1, a ((u, v) :: rs)[j]!.1 = a ((u, v) :: rs)[j]!.2 := by
    intro j hj1
    cases j with
    | zero => simpa using huv
    | succ k =>
      have hk : k < t := by omega
      have hmem := hrs rs[k] (List.getElem_mem (by omega : k < rs.length))
      have he := hj k hk
      simp only [getElem!_pos rs k (by omega)] at he
      simpa only [getElem!_pos ((u, v) :: rs) (k + 1) (by simp; omega), List.getElem_cons_succ,
        heq _ hmem.1, heq _ hmem.2] using he
  have hmemt := hrs rs[t] (List.getElem_mem ht)
  have hbad' : a ((u, v) :: rs)[t + 1]!.1 = true ∧ a ((u, v) :: rs)[t + 1]!.2 = false := by
    simp only [getElem!_pos rs t ht] at hbad
    simpa only [getElem!_pos ((u, v) :: rs) (t + 1) (by simp; omega), List.getElem_cons_succ,
      heq _ hmemt.1, heq _ hmemt.2] using hbad
  exact hlex (t + 1) ht' hj' hbad'

private lemma validCl_of_agree {a b : Nat → Bool} {n : Nat} (hab : ∀ x < n, b x = a x)
    {c : Nat × Nat} (hbc : ∀ w, c.1.testBit w = true → w < n) (hbd : ∀ w, c.2.testBit w = true → w < n)
    (hv : validCl a c) : validCl b c := by
  refine ⟨hv.1, ?_⟩
  rcases hv.2 with ⟨w, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩⟩
  · exact ⟨w, Or.inl ⟨hw1, (hab w (hbc w hw1)).trans hw2⟩⟩
  · exact ⟨w, Or.inr ⟨hw1, (hab w (hbd w hw1)).trans hw2⟩⟩

private lemma testBit_eq_or_lt {w v x : Nat} (hx : (w ||| (1 <<< v)).testBit x = true) :
    w.testBit x = true ∨ x = v := by
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq] at hx
  rcases hx with h | rfl
  · exact Or.inl h
  · exact Or.inr rfl

private lemma symSpecGo_sound :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (acc : List (Nat × Nat)) (a : Nat → Bool),
      183 ≤ nv →
      (∀ q ∈ ps, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2) →
      (match prev with | none => LexOK a ps | some p => 183 ≤ p ∧ p < nv ∧ (a p = true → LexOK a ps)) →
      (∀ c ∈ acc, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv) →
      (∀ c ∈ acc, validCl a c) →
      (∀ c ∈ (symSpecGo ps prev nv acc).1,
        ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < (symSpecAssignGo a ps prev nv).2) ∧
      (∀ c ∈ (symSpecGo ps prev nv acc).1, validCl (symSpecAssignGo a ps prev nv).1 c)
  | [], prev, nv, acc, a, _, _, _, hbd, hacc => by
    unfold symSpecGo symSpecAssignGo
    refine ⟨fun c hc w hw => hbd c (List.mem_reverse.mp hc) w hw,
            fun c hc => hacc c (List.mem_reverse.mp hc)⟩
  | (u, v) :: [], prev, nv, acc, a, h183, hps, hinv, hbd, hacc => by
    unfold symSpecGo symSpecAssignGo
    have huv := hps (u, v) List.mem_cons_self
    set pneg := match prev with | none => 0 | some p => 1 <<< p
    set c0 := (1 <<< v, pneg ||| (1 <<< u))
    have hpneg_v : (1 <<< v) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.1; omega)
    have hc0_disj : c0.1 &&& c0.2 = 0 :=
      land_bit_lor hpneg_v (land_shift_zero_of_ne huv.2.2.symm)
    have hprev_lt : ∀ w, pneg.testBit w = true → w < nv := by
      cases prev with
      | none => simp [pneg]
      | some p => intro w hw; simp only [pneg, testBit_one_shiftLeft, decide_eq_true_eq] at hw; subst hw; exact hinv.2.1
    have hc0_bd : ∀ w, (c0.1.testBit w = true ∨ c0.2.testBit w = true) → w < nv := by
      intro w hw; rcases hw with h1 | h2
      · simp only [c0, testBit_one_shiftLeft, decide_eq_true_eq] at h1; subst h1; omega
      · rcases testBit_eq_or_lt h2 with hp | rfl
        · exact hprev_lt w hp
        · omega
    have hc0_val : validCl a c0 := by
      refine ⟨hc0_disj, ?_⟩
      rcases prev with _ | p
      · have hlex : ¬ (a u = true ∧ a v = false) := by
          simpa [LexOK] using hinv 0 (by simp) (fun j hj => by omega)
        by_cases hau : a u = true
        · have hav : a v = true := by cases h : a v <;> first | rfl | exact absurd ⟨hau, h⟩ hlex
          exact ⟨v, Or.inl ⟨by simp [c0], hav⟩⟩
        · exact ⟨u, Or.inr ⟨by simp [c0, Nat.testBit_or], Bool.eq_false_iff.mpr hau⟩⟩
      · by_cases hpr : a p = true
        · have hlex : ¬ (a u = true ∧ a v = false) := by
            simpa [LexOK] using hinv.2.2 hpr 0 (by simp) (fun j hj => by omega)
          by_cases hau : a u = true
          · have hav : a v = true := by cases h : a v <;> first | rfl | exact absurd ⟨hau, h⟩ hlex
            exact ⟨v, Or.inl ⟨by simp [c0], hav⟩⟩
          · exact ⟨u, Or.inr ⟨by simp [c0, Nat.testBit_or], Bool.eq_false_iff.mpr hau⟩⟩
        · exact ⟨p, Or.inr ⟨by simp [c0, pneg, Nat.testBit_or], Bool.eq_false_iff.mpr hpr⟩⟩
    refine ⟨fun c hc w hw => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.mp (List.mem_reverse.mp hc) with rfl | hc'
      · exact hc0_bd w hw
      · exact hbd c hc' w hw
    · rcases List.mem_cons.mp (List.mem_reverse.mp hc) with rfl | hc'
      · exact hc0_val
      · exact hacc c hc'
  | (u, v) :: r :: rs, prev, nv, acc, a, h183, hps, hinv, hbd, hacc => by
    unfold symSpecGo symSpecAssignGo
    have huv := hps (u, v) List.mem_cons_self
    have hrs183 : ∀ q ∈ r :: rs, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2 := fun q hq =>
      hps q (List.mem_cons_of_mem _ hq)
    have hrs : ∀ q ∈ r :: rs, q.1 < nv ∧ q.2 < nv := fun q hq =>
      let hq' := hrs183 q hq; ⟨by omega, by omega⟩
    set pval := match prev with | none => true | some p => a p
    set e := nv
    set a' := fun x => if x == e then pval && (a u == a v) else a x
    have ha'_lt : ∀ x < nv, a' x = a x := fun x hx => by simp [a', e, Nat.ne_of_lt hx]
    have ha'_e : a' e = (pval && (a u == a v)) := by simp [a']
    have hprev_lt : ∀ w, (match prev with | none => 0 | some p => 1 <<< p).testBit w = true → w < nv := by
      cases prev with
      | none => simp
      | some p => intro w hw; simp only [testBit_one_shiftLeft, decide_eq_true_eq] at hw; subst hw; exact hinv.2.1
    set pneg := match prev with | none => 0 | some p => 1 <<< p
    set c0 := (1 <<< v, pneg ||| (1 <<< u))
    set c1 := (1 <<< e, pneg ||| (1 <<< u) ||| (1 <<< v))
    set c2 := ((1 <<< u) ||| (1 <<< v) ||| (1 <<< e), pneg)
    have hlex_step : pval = true → LexOK a ((u, v) :: r :: rs) := by
      intro hp
      cases prev with
      | none => exact hinv
      | some p => exact hinv.2.2 hp
    have hpneg_v : (1 <<< v) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.1; omega)
    have hpneg_u : (1 <<< u) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.1; omega)
    have hpneg_e : (1 <<< e) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.2.1; omega)
    have hc0_disj : c0.1 &&& c0.2 = 0 :=
      land_bit_lor hpneg_v (land_shift_zero_of_ne huv.2.2.symm)
    have hc1_disj : c1.1 &&& c1.2 = 0 :=
      land_bit_lor (land_bit_lor hpneg_e (land_shift_zero_of_ne (by omega))) (land_shift_zero_of_ne (by omega))
    have hc2_disj : c2.1 &&& c2.2 = 0 :=
      land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e
    have hc0_val : validCl a' c0 := by
      refine ⟨hc0_disj, ?_⟩
      by_cases hp : pval = true
      · by_cases hau : a u = true
        · have hav : a v = true := by
            cases hv : a v
            · exact absurd ⟨hau, hv⟩ (hlex_step hp 0 (by simp) (fun j hj => by omega))
            · rfl
          exact ⟨v, Or.inl ⟨by simp [c0, testBit_one_shiftLeft], (ha'_lt v (by omega)).trans hav⟩⟩
        · exact ⟨u, Or.inr ⟨by simp [c0, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt u (by omega)).trans (Bool.eq_false_iff.mpr hau)⟩⟩
      · cases prev with
        | none => simp [pval] at hp
        | some p => exact ⟨p, Or.inr ⟨by simp [c0, pneg, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt p hinv.2.1).trans (Bool.eq_false_iff.mpr hp)⟩⟩
    have hc1_val : validCl a' c1 := by
      refine ⟨hc1_disj, ?_⟩
      by_cases hp : pval = true
      · by_cases hau : a u = true
        · by_cases hav : a v = true
          · refine ⟨e, Or.inl ⟨by simp [c1, testBit_one_shiftLeft], ?_⟩⟩
            rw [ha'_e]; simp [pval, hp, hau, hav]
          · exact ⟨v, Or.inr ⟨by simp [c1, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt v (by omega)).trans (Bool.eq_false_iff.mpr hav)⟩⟩
        · exact ⟨u, Or.inr ⟨by simp [c1, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt u (by omega)).trans (Bool.eq_false_iff.mpr hau)⟩⟩
      · cases prev with
        | none => simp [pval] at hp
        | some p => exact ⟨p, Or.inr ⟨by simp [c1, pneg, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt p hinv.2.1).trans (Bool.eq_false_iff.mpr hp)⟩⟩
    have hc2_val : validCl a' c2 := by
      refine ⟨hc2_disj, ?_⟩
      by_cases hp : pval = true
      · by_cases hau : a u = false
        · by_cases hav : a v = false
          · refine ⟨e, Or.inl ⟨by simp [c2, Nat.testBit_or, testBit_one_shiftLeft], ?_⟩⟩
            rw [ha'_e]; simp [pval, hp, hau, hav]
          · have havT : a v = true := Bool.eq_true_of_not_eq_false hav
            exact ⟨v, Or.inl ⟨by simp [c2, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt v (by omega)).trans havT⟩⟩
        · have hauT : a u = true := Bool.eq_true_of_not_eq_false hau
          exact ⟨u, Or.inl ⟨by simp [c2, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt u (by omega)).trans hauT⟩⟩
      · cases prev with
        | none => simp [pval] at hp
        | some p => exact ⟨p, Or.inr ⟨by simp [c2, pneg, testBit_one_shiftLeft], (ha'_lt p hinv.2.1).trans (Bool.eq_false_iff.mpr hp)⟩⟩
    have hbd' : ∀ c ∈ c2 :: c1 :: c0 :: acc, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv + 1 := by
      intro c hc w hw
      rcases List.mem_cons.mp hc with rfl | hc1
      · rcases hw with hpos | hneg
        · rcases testBit_eq_or_lt hpos with h12 | rfl
          · rcases testBit_eq_or_lt h12 with h1 | rfl
            · simp only [testBit_one_shiftLeft, decide_eq_true_eq] at h1; omega
            · omega
          · omega
        · have := hprev_lt w hneg; omega
      · rcases List.mem_cons.mp hc1 with rfl | hc0
        · rcases hw with hpos | hneg
          · simp only [c1, testBit_one_shiftLeft, decide_eq_true_eq] at hpos; omega
          · rcases testBit_eq_or_lt hneg with hpu | rfl
            · rcases testBit_eq_or_lt hpu with hp' | rfl
              · have := hprev_lt w hp'; omega
              · omega
            · omega
        · rcases List.mem_cons.mp hc0 with rfl | hca
          · rcases hw with hpos | hneg
            · simp only [c0, testBit_one_shiftLeft, decide_eq_true_eq] at hpos; omega
            · rcases testBit_eq_or_lt hneg with hp' | rfl
              · have := hprev_lt w hp'; omega
              · omega
          · have := hbd c hca w hw; omega
    have hacc' : ∀ c ∈ c2 :: c1 :: c0 :: acc, validCl a' c := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact hc2_val
      · rcases List.mem_cons.mp hc1 with rfl | hc0
        · exact hc1_val
        · rcases List.mem_cons.mp hc0 with rfl | hca
          · exact hc0_val
          · exact validCl_of_agree ha'_lt (fun w hw => hbd c hca w (Or.inl hw)) (fun w hw => hbd c hca w (Or.inr hw)) (hacc c hca)
    have hinv' : 183 ≤ e ∧ e < nv + 1 ∧ (a' e = true → LexOK a' (r :: rs)) := by
      refine ⟨h183, by omega, fun he => ?_⟩
      rw [ha'_e, Bool.and_eq_true, beq_iff_eq] at he
      exact LexOK_tail (by omega) (by omega) hrs ha'_lt he.2 (hlex_step he.1)
    exact symSpecGo_sound (r :: rs) (some e) (nv + 1) (c2 :: c1 :: c0 :: acc) a' (by omega) hrs183 hinv' hbd' hacc'

private def symSpecsAssign (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (dLim : Nat) (a : Nat → Bool) (nv : Nat) : List (Nat × Nat) → (Nat → Bool) × Nat
  | [] => (a, nv)
  | (kind, idx) :: rest =>
    let auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    let perm := auts.getD idx []
    let pairs := takePairs kind perm freeEdges dLim
    let (a', nv') := symSpecAssignGo a pairs none nv
    symSpecsAssign autsM autsA autsB freeEdges dLim a' nv' rest

private lemma takePairs_eq_nil_of_fixed (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat))
    (dLim : Nat) (hfix : ∀ z, applyPermV kind perm z = z) :
    takePairs kind perm freeEdges dLim = [] := by
  have h0 : ∀ xs, takePairsAux kind perm dLim [] xs = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons pr r ih =>
      unfold takePairsAux
      by_cases hlen : ([] : List (Nat × Nat)).length ≥ dLim
      · rw [if_pos hlen]
      · rw [if_neg hlen]; dsimp only
        rw [hfix, hfix]
        have hf : (ev pr.1 pr.2 != ev pr.1 pr.2) = false := by simp
        rw [hf, if_neg Bool.false_ne_true]; exact ih
  rw [takePairs_eq_aux]; exact h0 freeEdges

private lemma symSpecsAssign_preserves (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (dLim : Nat) :
    ∀ (specs : List (Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      nv ≤ (symSpecsAssign autsM autsA autsB freeEdges dLim a nv specs).2 ∧
      ∀ x < nv, (symSpecsAssign autsM autsA autsB freeEdges dLim a nv specs).1 x = a x
  | [], nv, a => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | (kind, idx) :: rest, nv, a => by
    dsimp only [symSpecsAssign]
    set auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    set perm := auts.getD idx []
    set pairs := takePairs kind perm freeEdges dLim
    have h1 := symSpecAssignGo_preserves pairs none nv a
    have h2 := symSpecsAssign_preserves autsM autsA autsB freeEdges dLim rest
      (symSpecAssignGo a pairs none nv).2 (symSpecAssignGo a pairs none nv).1
    exact ⟨Nat.le_trans h1.1 h2.1, fun x hx => (h2.2 x (Nat.lt_of_lt_of_le hx h1.1)).trans (h1.2 x hx)⟩

private lemma symClauses_foldl_sound (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (dLim : Nat) {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hfe : ∀ pr ∈ freeEdges, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true)
    (hAm : ∀ p ∈ autsM, isAutWord 8 m8Word p = true)
    (hAa : ∀ p ∈ autsA, isAutWord 7 aw p = true)
    (hAb : ∀ p ∈ autsB, isAutWord 7 bw p = true)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ → scoreFromPerm G 1 0 freeEdges ≤ scoreFromPerm G τ 0 freeEdges) :
    ∀ (specs : List (Nat × Nat)) (nv : Nat) (acc : List (Nat × Nat)) (a : Nat → Bool),
      183 ≤ nv →
      (∀ v < 183, a v = assignment0 G v) →
      (∀ c ∈ acc, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv) →
      (∀ c ∈ acc, validCl a c) →
      ∀ c ∈ (specs.foldl (fun (st : List (Nat × Nat) × Nat) (pr : Nat × Nat) =>
        let auts := if pr.1 == 0 then autsM else if pr.1 == 1 then autsA else autsB
        let perm := auts.getD pr.2 []
        let (cls, nv') := symSpecClauses pr.1 perm freeEdges dLim st.2
        (st.1 ++ cls, nv')) (acc, nv)).1,
      validCl (symSpecsAssign autsM autsA autsB freeEdges dLim a nv specs).1 c
  | [], nv, acc, a, _, _, _, hacc, c, hc => hacc c hc
  | (kind, idx) :: rest, nv, acc, a, h183, ha, hbd, hacc, c, hc => by
    dsimp only [List.foldl_cons, symSpecsAssign] at hc ⊢
    set auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    set perm := auts.getD idx []
    set pairs := takePairs kind perm freeEdges dLim
    have hspec : symSpecClauses kind perm freeEdges dLim nv = symSpecGo pairs none nv [] :=
      symSpecClauses_eq_go kind perm freeEdges dLim nv
    have ha_pres := symSpecAssignGo_preserves pairs none nv a
    have hnv_eq : (symSpecGo pairs none nv []).2 = (symSpecAssignGo a pairs none nv).2 :=
      symSpecGo_nv_eq pairs none nv [] a
    have hfix_nil : ∀ z, applyPermV kind [] z = z := fun z => by
      unfold applyPermV
      split_ifs with h0 h1 h2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0; simp; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; simp; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; simp; omega
      · rfl
    have hps_lt : ∀ q ∈ pairs, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2 := by
      by_cases hk : kind = 0 ∨ kind = 1 ∨ kind = 2
      · by_cases hidx : idx < auts.length
        · have hmem : perm ∈ auts := by
            rw [show perm = auts[idx] from List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          have hp : isAutWord (sizeForKind kind) (wordForKind aw bw kind) perm = true := by
            rcases hk with rfl | rfl | rfl
            · simp only [auts, ↓reduceIte, sizeForKind, wordForKind] at hmem ⊢; exact hAm perm hmem
            · simp only [auts, ↓reduceIte, beq_self_eq_true, sizeForKind, wordForKind] at hmem ⊢; exact hAa perm hmem
            · simp only [auts, ↓reduceIte, beq_iff_eq, sizeForKind, wordForKind] at hmem ⊢; exact hAb perm hmem
          intro q hq
          exact takePairsAux_lt183 hp rfl hk dLim freeEdges [] hfe (fun _ h => by cases h) q (takePairs_eq_aux kind perm freeEdges dLim ▸ hq)
        · have hp0 : pairs = [] := by
            dsimp only [pairs, perm]
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]
            exact takePairs_eq_nil_of_fixed kind [] freeEdges dLim hfix_nil
          intro q hq; rw [hp0] at hq; cases hq
      · have hp0 : pairs = [] := takePairs_eq_nil_of_fixed kind perm freeEdges dLim (fun z => by
          unfold applyPermV
          simp [show kind ≠ 0 from fun h => hk (Or.inl h), show kind ≠ 1 from fun h => hk (Or.inr (Or.inl h)),
            show kind ≠ 2 from fun h => hk (Or.inr (Or.inr h))])
        intro q hq; rw [hp0] at hq; cases hq
    have hlex : LexOK a pairs := by
      by_cases hk : kind = 0 ∨ kind = 1 ∨ kind = 2
      · by_cases hidx : idx < auts.length
        · have hmem : perm ∈ auts := by
            rw [show perm = auts[idx] from List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          have hp : isAutWord (sizeForKind kind) (wordForKind aw bw kind) perm = true := by
            rcases hk with rfl | rfl | rfl
            · simp only [auts, ↓reduceIte, sizeForKind, wordForKind] at hmem ⊢; exact hAm perm hmem
            · simp only [auts, ↓reduceIte, beq_self_eq_true, sizeForKind, wordForKind] at hmem ⊢; exact hAa perm hmem
            · simp only [auts, ↓reduceIte, beq_iff_eq, sizeForKind, wordForKind] at hmem ⊢; exact hAb perm hmem
          let τ := permOfSpec kind (sizeForKind kind) (wordForKind aw bw kind) perm hp rfl hk
          have hτOK : PermOK aw bw τ := permOfSpec_OK hp rfl rfl hk
          have hτScore := hMin τ hτOK
          have hτApp : ∀ x : Nat, (hx : x < 24) → τ (vertex x) = vertex (applyPermV kind perm x) := by
            intro x hx
            have hvx : vertex x = ⟨x, hx⟩ := by ext; simp [vertex]; omega
            rw [hvx]
            refine Fin.ext ?_
            change (permOfSpec kind (sizeForKind kind) (wordForKind aw bw kind) perm hp rfl hk ⟨x, hx⟩).val = _
            rw [permOfSpec_apply]
            have hlt24 : applyPermV kind perm x < 24 := applyPermV_lt24 rfl (isAutWord_props hp).2.1 hx
            simp [vertex, Nat.mod_eq_of_lt hlt24]
          intro t ht hpj
          have hpeq : pairs = takePairsAux kind perm dLim [] freeEdges := takePairs_eq_aux kind perm freeEdges dLim
          rw [hpeq] at ht hpj ⊢
          exact takePairsAux_lex hp rfl hk hτApp ha dLim freeEdges [] 0 hfe (fun _ => hτScore)
            (fun _ h => by cases h) t ht hpj
        · have hp0 : pairs = [] := by
            dsimp only [pairs, perm]
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]
            exact takePairs_eq_nil_of_fixed kind [] freeEdges dLim hfix_nil
          intro t ht; rw [hp0] at ht; simp at ht
      · have hp0 : pairs = [] := takePairs_eq_nil_of_fixed kind perm freeEdges dLim (fun z => by
          unfold applyPermV
          simp [show kind ≠ 0 from fun h => hk (Or.inl h), show kind ≠ 1 from fun h => hk (Or.inr (Or.inl h)),
            show kind ≠ 2 from fun h => hk (Or.inr (Or.inr h))])
        intro t ht; rw [hp0] at ht; simp at ht
    have hstep := symSpecGo_sound pairs none nv [] a h183 hps_lt hlex (fun _ h => by cases h) (fun _ h => by cases h)
    set cls := (symSpecGo pairs none nv []).1
    set a' := (symSpecAssignGo a pairs none nv).1
    set nv' := (symSpecAssignGo a pairs none nv).2
    have hbd' : ∀ c ∈ acc ++ cls, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv' := by
      intro c' hc' w hw
      rcases List.mem_append.mp hc' with ha1 | ha2
      · exact Nat.lt_of_lt_of_le (hbd c' ha1 w hw) ha_pres.1
      · exact hstep.1 c' ha2 w hw
    have hacc' : ∀ c ∈ acc ++ cls, validCl a' c := by
      intro c' hc'
      rcases List.mem_append.mp hc' with ha1 | ha2
      · exact validCl_of_agree ha_pres.2 (fun w hw => hbd c' ha1 w (Or.inl hw)) (fun w hw => hbd c' ha1 w (Or.inr hw)) (hacc c' ha1)
      · exact hstep.2 c' ha2
    have ha' : ∀ v < 183, a' v = assignment0 G v := fun v hv => (ha_pres.2 v (by omega)).trans (ha v hv)
    have hspec_match : (symSpecClauses kind perm freeEdges dLim nv).1 = cls ∧
        (symSpecClauses kind perm freeEdges dLim nv).2 = nv' := by
      rw [hspec]; exact ⟨rfl, hnv_eq⟩
    rw [hspec_match.1, hspec_match.2] at hc
    exact symClauses_foldl_sound autsM autsA autsB freeEdges dLim hfe hAm hAa hAb hMin
      rest nv' (acc ++ cls) a' (Nat.le_trans h183 ha_pres.1) ha' hbd' hacc' c hc

private lemma mapM_mem_local {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], _, h, y, hy => by simp at h; subst h; cases hy
  | x :: xs, _, h, y, hy => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hf : f x with
    | none => rw [hf] at h; cases h
    | some v =>
      rw [hf] at h
      cases hm : xs.mapM f with
      | none => rw [hm] at h; cases h
      | some vs =>
        rw [hm] at h; injection h with heq; subst heq
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hf⟩
        · obtain ⟨a, ha, hfa⟩ := mapM_mem_local hm y hmem
          exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private lemma decodeTags_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {symCls cubeCls : List (Nat × Nat)}
    (hSym : ∀ cl ∈ symCls, validCl a cl) (hCube : ∀ cl ∈ cubeCls, validCl a cl)
    {packed : List Nat} {cs : List (Nat × Nat)}
    (hd : decodeTags aw bw symCls cubeCls packed = some cs) :
    ∀ cl ∈ cs, validCl a cl := by
  unfold decodeTags at hd
  have hmem := mapM_mem_local hd
  intro cl hcl
  obtain ⟨tag, _, hdec⟩ := hmem cl hcl
  unfold decodeOne at hdec
  match hm : tag % 8 with
  | 0 => rw [hm] at hdec; exact decodeK4_sound hM ha hdec
  | 1 => rw [hm] at hdec; exact decodeI5_sound hM ha hdec
  | 2 => rw [hm] at hdec; exact decodeI4R_sound hM ha hdec
  | 3 => rw [hm] at hdec; exact decodeComb_sound hM ha hdec
  | 4 =>
    rw [hm] at hdec
    exact hSym cl (List.mem_toArray.mp (Array.mem_of_getElem? hdec))
  | 5 =>
    rw [hm] at hdec; dsimp only at hdec
    by_cases hc : (1 <<< (tag >>> 3), (0 : Nat)) ∈ cubeCls <;> simp [hc] at hdec
    subst hdec; exact hCube _ hc
  | 6 =>
    rw [hm] at hdec; dsimp only at hdec
    by_cases hc : ((0 : Nat), 1 <<< (tag >>> 3)) ∈ cubeCls <;> simp [hc] at hdec
    subst hdec; exact hCube _ hc
  | n + 7 =>
    have hn : ¬ (n + 7 < 7) := by omega
    rw [hm] at hdec; simp at hdec

private lemma checkLeaf_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {symCls cubeCls : List (Nat × Nat)}
    (hSym : ∀ cl ∈ symCls, validCl a cl) (hCube : ∀ cl ∈ cubeCls, validCl a cl)
    {depth bits mask perChunkM1 steps fuel : Nat} {packedTags chunks : List Nat}
    (h : checkLeaf aw bw symCls cubeCls depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  unfold checkLeaf at h
  cases hd : decodeTags aw bw symCls cubeCls packedTags with
  | none => rw [hd] at h; cases h
  | some cs =>
    rw [hd] at h; dsimp only at h
    cases hl : loadTree depth cs with
    | none => rw [hl] at h; cases h
    | some t =>
      rw [hl] at h; dsimp only at h
      exact runSteps_sound steps t (.mk 0 0 chunks) fuel
        (loadTree_all (decodeTags_sound hM ha hSym hCube hd) hl) h

private lemma checkTreeAux_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {symCls : List (Nat × Nat)} (hSym : ∀ cl ∈ symCls, validCl a cl) :
    ∀ (tr : CTree) (cube : List (Nat × Nat)),
      (∀ cl ∈ cube, validCl a cl) → checkTreeAux aw bw symCls cube tr = true → False
  | .leaf _ _ _ _ _ _ _ _, cube, hCube, h =>
    checkLeaf_sound hM ha hSym hCube h
  | .node v pos neg, cube, hCube, h => by
    unfold checkTreeAux at h
    simp only [Bool.and_eq_true] at h
    cases hv : a v
    · exact checkTreeAux_sound hM ha hSym neg ((0, 1 <<< v) :: cube)
        (fun cl hcl => by
          rcases List.mem_cons.mp hcl with rfl | hrest
          · exact ⟨by simp, v, Or.inr ⟨by simp [testBit_one_shiftLeft], hv⟩⟩
          · exact hCube cl hrest) h.2
    · exact checkTreeAux_sound hM ha hSym pos ((1 <<< v, 0) :: cube)
        (fun cl hcl => by
          rcases List.mem_cons.mp hcl with rfl | hrest
          · exact ⟨by simp, v, Or.inl ⟨by simp [testBit_one_shiftLeft], hv⟩⟩
          · exact hCube cl hrest) h.1

private lemma symSetup_sound_aux {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (fe : List (Nat × Nat))
    (hfe : ∀ pr ∈ fe, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true)
    (hMin0 : ∃ σ0 : Equiv.Perm (Fin 24), PermOK aw bw σ0 ∧
      ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
        scoreFromPerm G σ0 0 fe ≤ scoreFromPerm G (σ0 * τ) 0 fe)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (G' : SimpleGraph (Fin 24)) (_ : DecidableRel G'.Adj) (a : Nat → Bool),
      Model aw bw G' ∧
      (∀ v < 183, a v = assignment0 G' v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs fe 12 183, validCl a cl) := by
  classical
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := hMin0
  let G' := G.comap σ0
  have hM' : Model aw bw G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G' 1 0 fe ≤ scoreFromPerm G' τ 0 fe := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have heq1 : scoreFromPerm G' 1 0 fe = scoreFromPerm G σ0 0 fe := by
      have hg : ∀ (xs : List (Nat × Nat)) (acc : Nat),
          scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons pr rest ih => intro acc; simp only [scoreFromPerm]; exact ih _
      exact hg fe 0
    have heq2 : scoreFromPerm G' τ 0 fe = scoreFromPerm G (σ0 * τ) 0 fe := by
      have hg : ∀ (xs : List (Nat × Nat)) (acc : Nat),
          scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons pr rest ih => intro acc; simp only [scoreFromPerm]; exact ih _
      exact hg fe 0
    rw [heq1, heq2]; exact h1
  let a0 : Nat → Bool := fun v => if v < 183 then assignment0 G' v else false
  let aFinal := (symSpecsAssign autsM autsA autsB fe 12 a0 183 specs).1
  have hpres := (symSpecsAssign_preserves autsM autsA autsB fe 12 specs 183 a0).2
  have ha0_183 : ∀ v < 183, a0 v = assignment0 G' v := fun v hv => by simp [a0, hv]
  have hsym := symClauses_foldl_sound autsM autsA autsB fe 12 hfe
    (List.all_eq_true.mp hAm) (List.all_eq_true.mp hAa) (List.all_eq_true.mp hAb)
    hMin' specs 183 [] a0 (by omega) ha0_183 (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨G', inferInstance, aFinal, hM', ?_, hsym⟩
  intro v hv; exact (hpres v hv).trans (ha0_183 v hv)

private lemma symSetup_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (G' : SimpleGraph (Fin 24)) (_ : DecidableRel G'.Adj) (a : Nat → Bool),
      Model aw bw G' ∧
      (∀ v < 183, a v = assignment0 G' v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 183, validCl a cl) :=
  symSetup_sound_aux hM freeEdgesSym freeEdgesSym_ok (exists_lexmin_orbit hM) hAm hAa hAb

private lemma symSetup_of_min_aux {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (_hM : Model aw bw G)
    (fe : List (Nat × Nat))
    (hfe : ∀ pr ∈ fe, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G 1 0 fe ≤ scoreFromPerm G τ 0 fe)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (a : Nat → Bool),
      (∀ v < 183, a v = assignment0 G v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs fe 12 183, validCl a cl) := by
  let a0 : Nat → Bool := fun v => if v < 183 then assignment0 G v else false
  let aFinal := (symSpecsAssign autsM autsA autsB fe 12 a0 183 specs).1
  have hpres := (symSpecsAssign_preserves autsM autsA autsB fe 12 specs 183 a0).2
  have ha0_183 : ∀ v < 183, a0 v = assignment0 G v := fun v hv => by simp [a0, hv]
  have hsym := symClauses_foldl_sound autsM autsA autsB fe 12 hfe
    (List.all_eq_true.mp hAm) (List.all_eq_true.mp hAa) (List.all_eq_true.mp hAb)
    hMin specs 183 [] a0 (by omega) ha0_183 (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨aFinal, ?_, hsym⟩
  intro v hv; exact (hpres v hv).trans (ha0_183 v hv)

private lemma symSetup_of_min {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (a : Nat → Bool),
      (∀ v < 183, a v = assignment0 G v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 183, validCl a cl) :=
  symSetup_of_min_aux hM freeEdgesSym freeEdgesSym_ok hMin hAm hAa hAb

private theorem refuteLeaf_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    {autsM autsA autsB : List (List Nat)} (specs : List (Nat × Nat))
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true)
    {depth bits mask perChunkM1 steps fuel : Nat} {packedTags chunks : List Nat}
    (h : checkSymLeaf aw bw autsM autsA autsB specs [] depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  obtain ⟨G', _, a, hM', ha, hsym⟩ := symSetup_sound hM hAm hAa hAb
  exact checkLeaf_sound hM' ha hsym (fun _ hc => by cases hc) h

private theorem refuteTreeSep_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    {autsM autsA autsB : List (List Nat)} (specs : List (Nat × Nat)) (tr : CTree)
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true)
    (h : checkSymTree aw bw autsM autsA autsB specs [] tr = true) :
    False := by
  obtain ⟨G', _, a, hM', ha, hsym⟩ := symSetup_sound hM hAm hAa hAb
  exact checkTreeAux_sound hM' ha hsym tr [] (fun _ hc => by cases hc) h

private def cubeToCls (cube : List (Nat × Bool)) : List (Nat × Nat) :=
  cube.map fun p => if p.2 then (1 <<< p.1, 0) else (0, 1 <<< p.1)

private theorem refuteSubtree_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (cube : List (Nat × Bool))
    (hCube : ∀ p ∈ cube, p.1 < 183 ∧ assignment0 G p.1 = p.2)
    {autsM autsA autsB : List (List Nat)} (specs : List (Nat × Nat)) (tr : CTree)
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true)
    (h : checkSymTree aw bw autsM autsA autsB specs (cubeToCls cube) tr = true) :
    False := by
  obtain ⟨a, ha, hsym⟩ := symSetup_of_min hM hMin hAm hAa hAb
  have hCubeCls : ∀ cl ∈ cubeToCls cube, validCl a cl := by
    intro cl hcl
    unfold cubeToCls at hcl
    rw [List.mem_map] at hcl
    rcases hcl with ⟨p, hp, rfl⟩
    obtain ⟨hlt, heq⟩ := hCube p hp
    cases hb : p.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨by simp, p.1, Or.inr ⟨by simp [testBit_one_shiftLeft], (ha p.1 hlt).trans (heq.trans hb)⟩⟩
    · exact ⟨by simp, p.1, Or.inl ⟨by simp [testBit_one_shiftLeft], (ha p.1 hlt).trans (heq.trans hb)⟩⟩
  exact checkTreeAux_sound hM ha hsym tr (cubeToCls cube) hCubeCls h

private theorem refuteCore_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat)
    (h : checkCore aw bw autsM autsA autsB specs [] depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  unfold checkCore at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hAm, hAa⟩, hAb⟩, hleaf⟩
  exact refuteLeaf_sound hM specs hAm hAa hAb hleaf

private theorem refuteTree_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat)) (tr : CTree)
    (h : checkTree aw bw autsM autsA autsB specs [] tr = true) :
    False := by
  unfold checkTree at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hAm, hAa⟩, hAb⟩, htr⟩
  exact refuteTreeSep_sound hM specs tr hAm hAa hAb htr



private def autsM_s : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,2,1,4,3,6,5,7],[1,0,3,2,5,4,7,6],[1,3,0,5,2,7,4,6],[2,0,4,1,6,3,7,5],[2,4,0,6,1,7,3,5],[3,1,5,0,7,2,6,4],[3,5,1,7,0,6,2,4],[4,2,6,0,7,1,5,3],[4,6,2,7,0,5,1,3],[5,3,7,1,6,0,4,2],[5,7,3,6,1,4,0,2],[6,4,7,2,5,0,3,1],[6,7,4,5,2,3,0,1],[7,5,6,3,4,1,2,0],[7,6,5,4,3,2,1,0]]
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, false), (44, false), (86, true), (72, true), (114, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0xb063000070630007a14b0005e14b, 0xd063000430630002306300013063, 0x19063000450630002506300015063, 0x51063000310630004906300029063, 0x2c0630001c0630001a06300061063, 0x3806300064063000540630004c063, 0x1c07118b0007c1630006806300058063, 0x1401748b1400f48b1800f38b1000f38b, 0x55471000494710003d471000354710, 0x49671000396710005d471000594710, 0x5d67100059671000556710004d6710, 0x4d87100049871000418710003d8710, 0x39a710005d87100059871000558710, 0x59a7100055a710004da7100049a710, 0x55c710004dc7100049c710005da710, 0x59e710004de7100049e710005dc710, 0x560710004e0710004a0710005de710, 0x566710005e4710005a4710005e0710, 0x5e8710005a871000568710005e6710, 0x4d48100049481000354810005aa710, 0x4d6810004968100041681000554810, 0x558810004d88100049881000556810, 0x4dc8100049c810004da8100049a810, 0x4a08100055e8100049e8100055c810, 0x5e4810005a481000560810004e0810, 0x594910003d49100035491000566810, 0x5969100041691000396910005d4910, 0x5d89100059891000418910005d6910, 0x59c910005da9100059a9100039a910, 0x5a0910005de9100059e910005dc910, 0x5e6910005e4910005a4910005e0910, 0x49aa10005aa910005e8910005a8910, 0x59ea100049ea10005daa100059aa10, 0x5e6a10005e4a10005a4a10005dea10, 0x55cb10004dcb100049cb10005aaa10, 0x4e0b10004a0b10005dcb100059cb10, 0x5e4b10005a4b10005e0b10005a0b10, 0x4dec100049ec10005aab10005e6b10, 0x5a0c1000560c10004a0c10005dec10, 0x5e6c10005e4c10005a4c10005e0c10, 0x5a4d1000560d10004a0d100049cd10, 0x5e4e10005a4e10005e6d10005e4d10, 0x5a5010005e4f10005a4f10005e6e10, 0x5e931000569310005ab010005e5010, 0x514618004d461800454618005ab410, 0x516618004566180039661800554618, 0x5d86180051861800458618003d8618, 0x51c6180045c6180051a6180045a618, 0x45e618005dc6180059c6180055c618, 0x566618005266180052061800460618, 0x5e8618005a861800568618005e6618, 0x4d481800454818003d481800354818, 0x5d4818005948180055481800514818, 0x458818003d88180059681800456818, 0x5d88180059881800558818004d8818, 0x55a8180051a818004da8180045a818, 0x55e818004de8180045e8180045c818, 0x56681800526818004e081800460818, 0x5e8818005a881800568818005e6818, 0x454918003d491800354918005aa818, 0x456918005d49180059491800514918, 0x3d8918005d69180059691800516918, 0x5d8918005989180051891800458918, 0x51a9180045a9180041a9180039a918, 0x51c9180045c918005da9180059a918, 0x59e9180045e918005dc9180059c918, 0x5a09180052091800460918005de918, 0x5e69180056691800526918005e0918, 0x5aa918005e8918005a891800568918, 0x55aa180051aa18004daa180045aa18, 0x4dea180045ea18005daa180059aa18, 0x568a18005e6a1800566a180055ea18, 0x45cb18005aaa18005e8a18005a8a18, 0x520b1800460b18005dcb180051cb18, 0x566b1800526b18005e0b18005a0b18, 0x45ec18005aab18005a8b1800568b18, 0x4e0c1800460c180055ec18004dec18, 0x5e6c1800526c18005a0c1800560c18, 0x5aac18005e8c18005a8c1800568c18, 0x5dcd180059cd18004dcd180045cd18, 0x5e0d1800520d18004e0d1800460d18, 0x5a8d1800568d1800566d1800526d18, 0x55ee18004dee180045ee18005aad18, 0x526f18005aae1800568e1800526e18, 0x527018005aaf18005e6f1800566f18, 0x5ab018005e9018005a9018005e7018, 0x354520005ab418005e931800569318, 0x55452000514520004d452000454520, 0x45652000396520005d452000594520, 0x5965200055652000516520004d6520, 0x558520004d852000458520005d6520, 0x4da5200045a520005d852000598520, 0x45c5200059a5200055a5200051a520, 0x4605200055e5200045e520004dc520, 0x5e65200056652000526520004e0520, 0x5aa520005e8520005a852000568520, 0x55472000454720003d472000354720, 0x41672000396720005d472000594720, 0x4d872000458720003d872000456720, 0x39a720005d87200059872000558720, 0x55a720004da7200045a7200041a720, 0x59c7200055c7200045c7200059a720, 0x4607200055e720004de7200045e720, 0x56672000526720005e0720005a0720, 0x5e8720005a872000568720005e6720, 0x454920003d492000354920005aa720, 0x45692000396920005d492000594920, 0x458920003d8920005d692000596920, 0x41a9200039a920005d892000598920, 0x45c920005da9200059a9200045a920, 0x59e9200045e920005dc9200059c920, 0x5e0920005a092000460920005de920, 0x5e8920005a8920005e692000526920, 0x55aa20004daa200045aa20005aa920, 0x55ea200045ea20005daa200059aa20, 0x5a8a20005e6a2000566a20005dea20, 0x59cb200045cb20005aaa20005e8a20, 0x5e0b20005a0b2000460b20005dcb20, 0x5aab20005a8b20005e6b2000566b20, 0x5dec200059ec200055ec200045ec20, 0x5a0c2000560c20004e0c2000460c20, 0x5a8c20005e6c2000566c20005e0c20, 0x59cd20004dcd200045cd20005e8c20, 0x5a0d20004e0d2000460d20005dcd20, 0x5e8d20005e6d2000566d20005e0d20, 0x59ee20004dee200045ee20005aad20, 0x5e8f20005aae20005a8e20005dee20, 0x5ab020005e9020005e7020005aaf20, 0x454628005ab420005e932000569320, 0x458628004966280045662800494628, 0x45c6280049a6280045a62800498628, 0x4606280049e6280045e6280049c628, 0x454828005e4628005a4628004a0628, 0x458828004968280045682800494828, 0x45c8280049a8280045a82800498828, 0x4de8280049e8280045e8280049c828, 0x5a4828004a0828004608280055e828, 0x5688280056682800526828005e4828, 0x49ea280045ea280049aa280045aa28, 0x45cb2800566a28005e4a28005a4a28, 0x520b28004a0b2800460b280049cb28, 0x5a8b2800526b28005e4b28005a4b28, 0x4a0c2800460c280049ec280045ec28, 0x49cd280045cd28005e4c28005a4c28, 0x5e4d28005a4d28004a0d2800460d28, 0x55ee280049ee280045ee28005e8d28, 0x5a4f2800526e28005e4e28005a4e28, 0x5e5028005a502800568f28005e4f28, 0x35473000569328005a902800527028, 0x496730004567300049473000454730, 0x39a730004d87300049873000458730, 0x55a730004da7300049a7300045a730, 0x49c7300045c730005da7300059a730, 0x4de7300049e7300045e730005dc730, 0x5a4730004a073000460730005de730, 0x568730005e673000566730005e4730, 0x45aa30005aa730005e8730005a8730, 0x55ea300049ea300045ea300049aa30, 0x45cb3000568a30005e4a30005a4a30, 0x5a4b30004a0b3000460b300049cb30, 0x45ec30005e8b30005a8b30005e4b30, 0x5a4c30004a0c3000460c300049ec30, 0x45cd30005e8c30005a8c30005e4c30, 0x5a4d30004a0d3000460d300049cd30, 0x45ee30005e8d30005a8d30005e4d30, 0x5a8e30005e4e30005a4e300049ee30, 0x568f30005e4f30005a4f30005e8e30, 0x5e5030005a5030005e8f30005a8f30, 0x5ab430005e9330005e9030005a9030, 0x59aa380055aa380049aa380045aa38, 0x55ea380049ea380045ea38005daa38, 0x5e4a38005a4a38005dea380059ea38, 0x5aaa38005e8a38005e6a3800566a38, 0x51cb38004dcb380049cb380045cb38, 0x460b38005dcb380059cb380055cb38, 0x560b3800520b38004e0b38004a0b38, 0x566b38005e4b38005a4b38005a0b38, 0x49ec380045ec38005aab38005e6b38, 0x5dec380059ec380055ec38004dec38, 0x520c38004e0c38004a0c3800460c38, 0x5a4c38005e0c38005a0c3800560c38, 0x5aac38005e6c3800566c38005e4c38, 0x55cd38004dcd380049cd380045cd38, 0x4e0d38004a0d3800460d380059cd38, 0x5e4d38005a4d38005a0d3800560d38, 0x45ee38005aad38005e6d3800566d38, 0x59ee380055ee38004dee380049ee38, 0x566e38005e4e38005a4e38005dee38, 0x5aaf38005e6f3800566f38005e6e38, 0x5e703800567038005e5038005a5038, 0x5ab438005e933800569338005ab038, 0x55aa400051aa400049aa400045aa40, 0x5a4a400055ea400049ea400045ea40, 0x45cb4000568a4000566a40005e4a40, 0x4a0b4000460b40004dcb400049cb40, 0x566b4000526b40005e4b40005a4b40, 0x4dec400049ec400045ec4000568b40, 0x4a0c4000460c400055ec400051ec40, 0x5e4c40005a4c4000520c40004e0c40, 0x568c40005e6c4000566c4000526c40, 0x49cd400045cd40005e8c40005a8c40, 0x4e0d40004a0d4000460d40004dcd40, 0x566d40005e4d40005a4d4000560d40, 0x55ee40004dee400049ee400045ee40, 0x566e4000526e40005e4e40005a4e40, 0x566f40005e4f40005a4f4000568e40, 0x5ab04000567040005e5040005a5040, 0x45aa48005ab440005e934000569340, 0x5daa480059aa480055aa480049aa48, 0x5dea480059ea480049ea480045ea48, 0x5aaa48005e8a48005a8a48005e6a48, 0x460b48005dcb480059cb480045cb48, 0x5e0b48005a0b4800560b48004a0b48, 0x59ec480045ec48005e8b48005a8b48, 0x5a0c4800520c4800460c48005dec48, 0x45cd48005e8c48005a8c48005e0c48, 0x5a0d4800460d48005dcd480059cd48, 0x5e8d48005a8d48005e6d48005e0d48, 0x5dee480059ee480045ee48005aad48, 0x5aae48005e8e48005a8e48005e4e48, 0x5a9048005e5048005e8f48005a8f48, 0x5a4d50005ab448005e9348005e9048, 0x568d50005e6d5000566d50005e4d50, 0x5a4f50005aad50005e8d50005a8d50, 0x568f50005e6f5000566f50005e4f50, 0x569350005aaf50005e8f50005a8f50, 0x526e58005e4e58005a4e58005ab450, 0x5a8e5800568e58005e6e5800566e58, 0x5e5058005a5058005aae58005e8e58, 0x569058005e70580056705800527058, 0x569358005ab058005e9058005a9058, 0x5e4f60005a4f60005ab458005e9358, 0x5a8f6000568f60005e6f6000526f60, 0x527060005e5060005a5060005e8f60, 0x5e9060005a9060005e706000567060, 0x5ab460005e936000569360005ab060, 0x566e6800526e68005e4e68005a4e68, 0x5e8e68005a8e6800568e68005e6e68, 0x5e706800567068005e5068005a5068, 0x569368005ab068005e9068005a9068, 0x5e4f70005a4f70005ab468005e9368, 0x5e8f70005a8f70005e6f7000526f70, 0x5ab470005e937000569370005aaf70, 0x569380005ab478005e937800569378, 0xb9062010b106201005ab480005e9380, 0xb1462010a9462010a14620109946201, 0xa9882010a188201099882010b946201, 0xbd622010b4e22010b9882010b188201, 0xac883010a48830109c883010bda2201, 0xa9ca3010a1ca301099ca3010bd88301, 0xbd4a3010b4ca3010b9ca3010b1ca301, 0xac8e3010a48e30109c8e3010bd8a301, 0x9a0c4010bd8e3010bd4e3010b4ce301, 0xba0c4010b20c4010aa0c4010a20c401, 0x9a4e5010bd904010bd504010b4d0401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4d25010bd8e5010bd4e5010b4ce501, 0xa25060109a506010bd925010bd52501, 0xb4d06010ba506010b2506010aa50601, 0xbd526010b4d26010bd906010bd50601, 0xb2507010aa507010a25070109a50701, 0xbd907010bd507010b4d07010ba50701, 0xb4d28010ac927010a49270109c92701, 0x628831105a883110bd928010bd52801, 0x6ac8311062c83110828831107288311, 0x7b483110730831106b0831107ac8311, 0x628a31105a8a311083c831108388311, 0x6aca311062ca3110828a3110728a311, 0x7b4a3110730a31106b0a31107aca311, 0x9ad4311062d4311083ca3110838a311, 0xa394311083943110ab143110a314311, 0x728c4110628c41105a8c4110ab56311, 0x6acc411062cc4110a28c4110828c411, 0x7b4c4110730c41106b0c41107acc411, 0xa2d4411062d4411083cc4110838c411, 0xa3164110a31441109b1441107314411, 0xa41c4110a3984110a3584110a3d6411, 0x73145110bad45110a2d4511062d4511, 0x6b16511083945110bb145110a314511, 0x9ad4611062d46110b35851107b56511, 0xab1461109b14611073146110b2d4611, 0x9b94611083946110bb146110b314611, 0x6b166110b41461109c146110b394611, 0xb35661109b5661107b5661109b16611, 0xb39861109b986110b35861109bd6611, 0x62d44190ac1e6110ac1c6110b3da611, 0x73144190bad44190b2d4419092d4419, 0xbb944190b3944190939441908394419, 0x6b164190bc144190b41441909414419, 0x7b564190bb164190b31641909316419, 0xb3d6419093d64190bb5641909356419, 0xbb584190b358419093584190bbd6419, 0x93da4190bb984190b39841909398419, 0xbc1c4190941c4190bbda4190b3da419, 0x5a8e5190bc1e4190b41e4190941e419, 0xaa8e5190828e5190728e5190628e519, 0x6b0e51907ace51906ace519062ce519, 0x83ce5190838e51907b4e5190730e519, 0xbad45190b2d451909ad4519062d4519, 0x83945190bb1451909b1451907314519, 0xbc145190b4145190bb945190b394519, 0xb3165190ab1651909b1651906b16519, 0xbb565190b35651907b565190bb16519, 0xbb585190b3585190bbd65190b3d6519, 0x9bda5190bb985190b39851909b98519, 0xb41e5190bbda5190b3da5190abda519, 0x9ad4719092d4719062d47190bc1e519, 0x73147190bad47190b2d47190a2d4719, 0x9394719083947190ab1471909314719, 0x931671906b16719094147190bb94719, 0x935671907b567190bb167190b316719, 0xabd67190a3d671909bd6719093d6719, 0xa358719093587190bbd67190b3d6719, 0xb3987190a398719093987190bb58719, 0x941c7190b3da719093da7190bb98719, 0xa41e7190941e7190bc1c7190b41c719, 0x72906210629062105a906210bc1e719, 0x7ad062106ad0621062d062108290621, 0x839062107b506210731062106b10621, 0xaad462109ad4621062d4621083d0621, 0x83946210ab1462109b1462107314621, 0xac1462109c146210ab9462109b94621, 0x7b566210ab1662109b1662106b16621, 0x9b586210abd662109bd66210ab56621, 0x9c1c6210abda6210ab9862109b98621, 0x62d48210ac1e62109c1e6210ac1c621, 0x73148210bad48210b2d48210a2d4821, 0x83948210bb148210b3148210a314821, 0xbb948210b3948210a39482109b94821, 0xa31682106b168210bc148210a414821, 0xa35682107b568210bb168210b316821, 0xb3d68210abd68210a3d68210b356821, 0xbb588210b3588210a3588210bbd6821, 0xbbda8210b3da8210a3da8210bb98821, 0xb41e8210a41e8210bc1c8210a41c821, 0x72927290629272905a927290bc1e821, 0x7ad272906ad2729062d272908292729, 0x839272907b527290731272906b12729, 0x73147290a2d4729062d4729083d2729, 0xb3947290a394729083947290bb14729, 0x7b5672906b167290a4147290bb94729, 0xb3d67290a3d67290bb567290b356729, 0xbc1c7290bbda7290b3da7290a358729, 0xaad492909ad4929062d49290bc1e729, 0x9b949290839492909b1492907314929, 0x9b1692906b169290ac1492909c14929, 0x9bd69290ab5692907b569290ab16929, 0xab9892909b989290ab589290abd6929, 0xac1e92909c1e92909c1c9290abda929, 0x8292831072928310629283105a92831, 0x7ad283106ad2831062d28310aa92831, 0x839283107b528310731283106b12831, 0xbad48310b2d4831062d4831083d2831, 0x83948310bb148310b31483107314831, 0xbc148310b4148310bb948310b394831, 0xb35683107b568310b31683106b16831, 0xb3588310bbd68310b3d68310bb56831, 0xb3da8310bb988310b3988310bb58831, 0xb41e8310bc1c8310b41c8310bbda831, 0xaad493109ad4931062d49310bc1e831, 0xab149310a31493109b1493107314931, 0x9c149310ab9493109b9493108394931, 0xab1693109b1693106b169310ac14931, 0xabd693109bd69310ab5693107b56931, 0x9b989310ab589310a35893109b58931, 0x9c1c9310abda93109bda9310ab98931, 0x5a928390ac1e93109c1e9310ac1c931, 0x62d2839082928390729283906292839, 0x731283906b1283907ad283906ad2839, 0x83d28390ab928390839283907b52839, 0xbad48390b2d48390a2d4839062d4839, 0x83948390b3148390a31483907314839, 0xa4148390bb948390b3948390a394839, 0x6b168390bd948390bc148390b414839, 0xa35683907b568390bb168390a316839, 0xbbd68390b3d68390a3d68390bb56839, 0xa3988390bb588390b3588390a358839, 0xb3da8390a3da8390bb988390b398839, 0xbc1c8390b41c8390a41c8390bbda839, 0x62d49390bc1e8390b41e8390a41e839, 0x6b169390a3949390839493907314939, 0x93589390935693907b5693909316939, 0x941c9390a3da9390a3989390a358939, 0x839494107314941062d49410941e939, 0xab589410abd694107b5694106b16941, 0x59082000510820004908200041082, 0x538820004b8820006908200061082, 0x4c0820006b882000638820005b882, 0x421020006e082000648820005c082, 0x621020005a102000521020004a102, 0x5b902000539020004b9020006a102, 0x5c102000541020004c1020006b902, 0x4b202000432020006e10200064902, 0x6b202000632020005b20200053202, 0x63a020005ba0200053a020004ba02, 0x64a020005c2020004c2020006ba02, 0x5bb0200053b020004bb020006e202, 0x543020004c3020006bb0200063b02, 0x6e3020006db0200064b020005c302, 0x6db8200064b82000543820004c382, 0x5190a0004990a0004190a0006e382, 0x6490a0006990a0006190a0005990a, 0x4a98a0004298a0006e10a0006d90a, 0x6a98a0006298a0005a98a0005298a, 0x6d98a0005c18a0005418a0004c18a, 0x64a8a0005c28a0005428a0004c28a, 0x5c38a0005438a0004c38a0006e28a, 0x4b9920006e38a0006db8a00064b8a, 0x6b992000639920005b99200053992, 0x649920005c192000541920004c192, 0x542120004c2120006e1920006d992, 0x4c3920006e2120006da120005c212, 0x6e3920006db9200064b9200054392, 0x63a9a0005ba9a00053a9a0004ba9a, 0x5c29a0005429a0004c29a0006ba9a, 0x5439a0004c39a0006e29a0006da9a, 0x6e39a0006db9a00064b9a0005c39a, 0x6e3220006db220005c32200054322, 0x64ba20005c3a2000543a20004c3a2, 0x53b2a0004bb2a0006e3a20006dba2, 0x5c32a0005432a0004c32a0006bb2a, 0x543aa0004c3aa0006e32a00064b2a, 0x6e3aa0006dbaa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0xffc00000ff40006e3b20006dbb2, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x106c000010640000105c00001054, 0x108c000010840000107c00001074, 0x10b4000010ac000010a400001094, 0x1104000010e4000010d4000010bc, 0x11240000111c000011140000110c, 0x114c0000113c000011340000112c, 0x23d000000f5000000ee000001cd, 0x31d0000038d000002ad0000015d, 0x2b500000166000001d6000003fd, 0x39500000245]
private def sub_c_0_0 : List Nat := [0xd43a8b51bd4d440000a6d8d51aab6c800d580776c0000360680d000c8406c0d800c8403f6be42001a9f546aadae0000ceb1d5babf21000d4e02c05800c85905c6641001b01c638c001a9c04809001a9c0500a00001f53807, 0xd99b3d0e21c001b37678dc1b8003306dadb400351a59941b68006ceda09652c800d9bb385b6a3001b3367208cc000367280500003676d04b696c0020a41797b2f800cbd9832fba0cbc0036aed441682c006ccd9c82905000, 0x6dc003682cb5960036691f23e00342e83d08f13418002327ba446dd001b24f71ee001b348c919001b27661782f000364ed13786f0006cdda23d07a000d9bb3c69edc0011f282ea3db6003676d04ba974006c9da063cc7800, 0xdc400364ed13686d00018f4bb40b708004185ba816e0001b276616e2dc003666ce4188300025b4142ee53edf001b37670bb176002a45c6445b78006ccd9e889110006dcd6f425a5d0a00368b49d0800368b5b6b600368b6e, 0x1b4b69be7dd40036a6d542fba4003fc7c5b9f74000dadb2c346e7001b7f72cf6379b8a7c6e6001b7e814f6dc1b84da6e2dc73e372178a95b94006d0573b90000d943529f71800d99b3d0d21a001b37678d91b200367b0c, 0x7d1bd8006d37e5bd4006d44e3bd0006ca7c8f95ee8b51a0f7f79800ddfbaf781a5de306b79000d9612b78800da5b4df33f234bbc0006d6d9619f77800d94f9777000d94f9376800da9b576b21745303f76000da5b4df36eb, 0xdf20020bc0d4e89d0006ed0d3bad032057c5bd9ff0d0de8d0b7ac0c0984560bef9001bbb77eebdd9013793e2de7bd102ef5decbfd39c0b8207177bef8de400369ed2802fccae95f7ccfbcbf6f8001b536aa16dee003696d3, 0x7f6003796f97b3bbb77eeddd7bb2026f5de0bfdf16f340a5fb7b4012be45604a2b82e1460c3ed38fbddf0bfb001b5b65be17f619df0800dddbbf768b5dd8f7775c040d3be779bdf81ef89a16f034bbc5fac181064593a416, 0x83cf80e388119cf7c40800da5b4df43f4353bf0006d37e907c8aefb001b2c3f6fa001b29f1ef9001b536aed681e85e1140a451088006cb097bc8006ebdd901376eeeddfbcb7cbd97f7bd378be283069441bf581257cbfef6, 0xdecc037e4017c2f5cc08cf7bfc00006efdf506a0f300dfe000269a44e6f7b7f000da6fd37e800dd9011fdee7de508a07ef5de09cc26affdf2f6777efa7ff0788b6fb6f620604c217da8af7bc107f60036584adf86a580051, 0x7b9c0877c1622400365ed3da4fb4afbe8dd901f812ff7e8fb20284b2fef75f315ee04003656d3da5bb203bed2befa2019a65fd017813e47caf74af3e61065fe04f02001b2f6b0680a103defa76e040036b6d5451c04006fd, 0xe00000896ec808f69f5bfbdfe000286edddc2d5fd800dd9011fd95e2baf75f86f6dcf08a079121d6611f891682d0313b112001bdcc23e1308003764047f6579ee95ddedb9e07ef2dfbbfa113f082a44b7fef9169c020d701, 0x80b01e04a577b4138283e409c00376112dd5bfcc140ae05013796f4ddbbb9eec0f7c420d03414dd633076bf88280036aed442c609f0982001bfc896eadd90137b2077c3bde05181812f6df608334dbbb806f2e0400369bf3, 0x9d0852bc1f4583b202c00df50338270538aff427000dabb5a112287b83c48c421e0a003696d37cefccd3f0400044a0a700dd9bab7f982815bb7776fa10707c277030001398004e001b5b6aed409c85d14c0f09c003652fe, 0x40d06dfeb4181903c0004e38b024006cb0fe7140004e22e448006ec09c13800404225bab7ff0230502a0a7005ffbd781ee781e9d82737b2270320ac00454138006ec80844a0a700e07b9e07a765ffbd7756ff30502b81409, 0x7dbbc4c0800dd5bd9039a67c2fb1381817b4fee10eefdddbe45a181001b576b41c80e8a610800da89c138000dd50508c6f6dfa69a0a0006f7ba9ee3eddde20d80704ddaf8773c0f8280036a6d5da6fd10b6f84ea69dff9a8, 0x7c29c37e9a322705377eeedf2f73739c51e30760d84d2260020a6e7df1089eec14001b536ac0e42d02876914841088006d5dad08a052298140036b6d5453be00004e7c29c1ffc0f391050006ebdea68cd18008286048c3dc, 0x1683c782bda7fc60ce43ee0966a20f27100013b756edddc2d5ed182842bfcc0c0530200369ed2da8f9ded1a82fcf89ec3e64e24520e981001ba889ef7e02609f0c0e7b469dfdc1cdcfbb777083226000276ea30300d801a7, 0x5ffbca0ea7100013b75181dcf0717f9a8de4ffcd1c1d40e9c48a181001b4b69be84e2f8938800dadb55f141c7dc8a5f1000da5b4f65ed62baf9d7f9a8834f60760687fcf88006d2da7b57656d6d96f9c33a287caf8dee068, 0xdddbbe0c30034f05089800d97b283f07f7ca604006cbdadb28253e50961a03fc190940036b6cb09419c3f41809400089eea302c00d3c1f7c29c089800dd460777f01dddbe7738b47b49c603ee9306ff0c080009dbbb7c880, 0xde30737f80083302773c141a0448af41a81907877422837be8001132be575802fe7eb088006d383cfd17f3f283400204ef2828fec681122bcf7e0f1a3832000271c5104fee0f3fb00044f8041400013b75113094714c09a3, 0x226facc13dc80e9c1f0a07decff878c0e38fc0e0b34145905605c020989c9f06fa00013810703001b376882004000374bee808340af3df819bad02a06decff877702001011f711780800027080168000598b4dda2cc006ef, 0x2ba6a37b3f634dc20006ea7b460f83800dcfbe1eef0600057b75912dd1be8686edddd03381eef1e1c11fff050001388b8d0e09c10003df81881d036f67fc3bb820001662d77cf03001b9f746e9833beb7fef91662d3816ea, 0xda4f9def8cf4ed04b86000da7b2b6b6cbdabb537815d7e9c29f23e57ba14433a178310483f21683cfb48b70b001b2f7807f83c209bd1c87bf074659a509af7b85000dd4f7c67f0900013b74ef87f9c1d031c8307bae0095e, 0xda9bc0aebf4e166a1f1217de69d8283df0a00036a6d5dacc03868687da859144127c4003656cbdadb4f692fe0d01402587f7e50748a0807c619f861a67d0f8834000d95b2f6b6d5da8f91f28b50cfc32093ed42dc34006d3, 0x13b836edddcf7781eefdd3c1f844127bfbdf84bed4ebbc42807e42c003656d6da7b2f6aed47ca19df23f3838145fa41b1dd0588ac0422f07d0bbd80fd049f12160fc00369ed2814de8e44087ce600aebe67c400369ed5, 0x3930593a2fe0d3001eda2b7d00002737a19e45a09f0b00106201f0180600375beedd3049fe3f330057df56f67ec69205000ddfc05ee3f3000fbb74f067c5049383f2001bbf78be27d00036aed6838fb914be2000f610b3dd, 0x7dd05386a73df3bd77795d7ffbd903f0e000138401c5de41360ef0d001ba374eea7bfc1779bf27dcfef860007bafa3793f2000139f76e9dd085b833e8df22cc40707e10f7df93f32be3bf84ef67ecf86051a919700f85c0b, 0x1b576b2297dd01078416e20000af6ebe0a81b76f037be343776ef225c3c3f07e00013a0e4124ea9c03f41a38a1f80004ee0457df9c1c825c3f87800da7b49efbe74eaaa06811782d0447770f001ba153f0cdd3c19eebf2, 0x9d06089b00e2657f7b6fd7d9bc4c26eedf29c4403f6810578bfeeb4e20038940eddfc05ee713001c477ba757b8f7c27f12000c00899a77c29c37e9a32bbc440004e226128e2eeddddbbc5ac0e8309d5803dfdfa68caec18, 0xde0003742a7e19c3a0c6fae0bbd3771137d7bbf789828430680041422457b75f05de081a0c6e781307a0d70f2be2cdf9ef983813e0c00082857b82ef0debbb77707ee209c57f18110707e0c00009c604c08004e300d38800, 0x138e31c6000139bd70e001ba374c0be1dc14ae95f7bafc9f4bf181268f7bc1e82671cd1800dd444df5a0640bc00c117edd1bd2046e980fbc5386ee7c3b9ce3bfe82cd0787000dd10637d705de9bb889bebddfbc4c1421, 0x9c72388000e2071b759c60001388a71000068f82eeade0003746e9835bc1eebeee1af79029a3dec68c006e8347c41f96f4df5c17771137d7bbf7898284268c00414e205777af10001061eec09e1c71a0f6e85ffba5f7710, 0x13b8aa7019fbf37ef16dde14776ee738affe0f1c8105c278a80009dbbb7cee738bc3459c1ee04f7ce43fce2c000276f67c3bf0d4ef1dddbe773f0d166fdb8111782505877f1500100e07270e2800378112e21bab89800, 0xd97b5b6507f5fcc020ec1c10019df1880001ba77b3ec7b6fc381f19dd4f7c68719001ba4d320540fbadf095edefc037a27080fc64006ea226faf8802282dc60006ccdabb3f6b02204400138c03e29c55f9f1700057f8af15, 0x16a19e0941c4eac01efc0f39019c006d4d97b4f696d5dacfb914a170fe2020fbf4836454af95d1dcfddf340c3009d5f7c124501fc004187bb02783414deb074aef0ee33bf60f6e87c7c6b8d80009c1438d00009c201f1800, 0x2bfc69f9bf1dd1bdd39c107cc0020c3dd813c1a0a6e9dd1c683fc1ee1dbec4040b16a32f7b6eb3488a0006d3da4574673e6348601f03d90982d40004e390209ef8800001383387f001b536aecad97b59f722942e1fdf23e5, 0x197c2e07800dd7061eec09e0d0538d3ee0ff028c041edeefbe041167e8003781c6e2706138c03e29c5e00f01dd5020c1f184aef992b8007cdbc5386eedf2f87790b480d0560584c3529c9f03e6001c6e0c7068288a1f83ee, 0x8110813b881dd3045ffa2b7e9c5f8d800e37061eec098285777b719dfaf6f742fe3481320f3de10032f8b80009c147769c5dde6a440be081c9dc40800ddfbbb7cf0d1682cf73bf3829060aff027dcfdb747087c6fd1efc1e, 0xb5359d0af1f001b576a21542a0036622f45e0038e71de3c0035171dd4cef5abb60c95c74003be6c2d6325f1d000139ac358000139b0b6100095deebf281303f8df1c001061eec09e0d05138c0381d07b8aef7e1dbedee3f1, 0xceaed33a800ceb9d1d9e74001b576a20d41a0036d6dc1e9470b71b431f5ea528bee4000366ece17c2f80000b4b797f6d6d950006b510dc439294c7a5d8f9b6f6e0f43785e2d2eddd060788facbd0bb7b7371e45fc7f6e800, 0x20e00366ecf1ca394006cdd9c30c61800d9a4a094000d93b40cd19a001b3b67ecc4108627ba08001b45a8f24001b37688fd1fa003914a52ddc8c0047ca39b7391000cea2fa52f2100083106e74cea0033a675ce80033c677, 0x4cfca8006ceda099d33800d9ec9d9380055c4d11eca7e520036623d47a00366934268003682ae55c000bc19ae4fca0004a225030c72907a89c979347c1fa2f86e582e4e000b71b431f52b93000d93b44d6725001b3768907, 0x5ba002ee72b43cd92a4f2e001b45b2364001b3367a1e43c002e454a441cb4006ccd9e8811000001696f2feda0343f76ca80e43694b7208a0bca39481ee56aa5a25c7e5800368b44688003682a955200193f2ae56002e4582, 0x41c838006ceda098530800d9bb38608c1001b3944288001b394c298001b37670c8190003676d04d5cc8006ccd9c84909000662c5b98589e6200367b05e6000367b1662c00367b31662003682ec5d8003972dde5e003682dd, 0xe6a0036694128200366ed120640c006cdd9e38470800d92784f080009c458411176f471773be2e681437dc1d7d2ff0e3efe7bfbd9f00ce0a000373ef2839cd0006f6e0dbdcc24127e1ba5f8000182985074aae66003666ce, 0xb4a5e0b2cad1eb8df9bea4c6cf59bc738e73a96eaaa4b796f5e7165001b51522a4001b0185739001b015af38000f51eaea5e6e0010c4f82cbcd8b16432ca00364ecc2c3cd8007354319050c000d99b3d0c218001b576b219, 0xd985ccb9800017b677121a1b3b912dee8dd268f756f3e0afbb86ef9ddf06b863f28129da0f70b7e2fc0aebd9e0dbef8741ddfcff8770ce7fe2060185010702def012c85a8a8696e36863cf0c8c1c240ca0d81b5c373924a9, 0xda52564a800d97b582d05a000138388710003f45f0dcb05cfc006c9da26ff9f0002e6658dcd4be7a0039997332c6e65554b1c2d6f9d73be78000b99963735279d800438832c0f3a001b27689b937200364ed032c658006c9, 0xe189da0f6fb10300c6473242404b99ed9c84a214c0d9dc45979e73d32c6e4b99ee31fb879f36e6b76ba554fee7f694a09ade81915a6165000139a634c000f75f74910e309c1b85a92f25644b8fe8000369ed2913224006d3, 0x80632399212025ccf6ce42510a639e73d32c6e4b99ee31fb879f36e6b76ba554fab4a3e0a08dc35bd0322b4ce8600366ed11f03e00021ce83d080020c2dd3eba080001696cd1eeadd1ba779f057ddc377cf06ddeffe04bf2, 0x7e2fc0aebd94563b8673ff10300c2808353ea8a4c5320ba4c61b56d0b9d10005b0ada82ab6800d97b582e85d001b4f694989300036a29f53e000b280b4b668f756e8dd3bcf82beee1bbe7836ef7ff025f970c4ed07b7d881, 0x42404b9980bdb39094425b2cbd0ba1d0d9f66d0f0a1e1c3232550f8b5d5f86e316e8926a9aaea0ee0c164c732ca000270770ee002460f8347bab82f06dd1ba779c097e5c31f727683dbef8741ddfcffa0d40be1bbe777f0b, 0x2e663e554fa1c2c5aeff4300002f6ce42e8432399212e66a2286cfb36863cf0a1e1c3232550f85bb1cea3234e8600366234468002869b4e4d6b9b2473001ba3749a3dd5bce04f057e5c31f727683dc3a0ef0de0d06864732, 0x6dcd6ed2daeafc40cdca1ca8c63e829adc8ad31a449a2ca00027348690003649d73ae00364ecc2d05a0006c9da0637a2800d93b44d874400004805a12e64320b2ee3e868285dca72ca00005ed9c84a2109732191d0f9e196, 0x7e90745aa28e71bd875dce3adce5f0c11551d2000636c6ef57a380009c6bba3000191cc909012e6602f6ce42510a63741a3dd3bab86705de7c19f93ee813c353b6f983dbbf7dbff10300cb2f44e8a5a0ebee394f5205df3e, 0x68f5734139773af09df65625c0020c5e4dfe771cf12eddd82c58bb085d0b70e86be922b231c950664b8006cb0660cc006cb1582b00060ec3a24ba4800d962c45880071bc19eebf28130538d07f7dd7920f6e973dc38406fb, 0x37240f739dcddbbbb81eefde300da59ad68ef864cd3b547c2593d00406770006d4546a8c006d667c7700038de8dd220c12edcfbbb77ef1806d2da3e82bc6f09df39773b9589700083129c976f2de9bbb77ef182500f7bb4b, 0xdf4be8006f9166f85ebef74e1c2603f084060006400bdb3a894c73ee6fa90ee1b9207cc9096e3ddbbbb81eefde3bfe01ef45f4d2cd6b4782578e4cd3b547c2496b27406cfa8022725a0036aed644e89c002121912b19f000, 0xbc43ac1200009cdd92a000daa950ee00009c1ec96800e6fa939f00bdb2a63510c8830718ee12dde5bfd019d635a9c601a705f504e07416e02fcda18ef81106dfd71804905412000d9db53680240480020c112de3bab77710, 0x5946473242404b9980bdb390944298d45d13a29683afb8e53d481764a39f36e6b7696d757e1b88718b54631f417a3645c898e9c6f47c6fcdf5212e049c19eebf28122c496c14e341fdf741e3b9c392a43a7e907496228, 0x8387a559d51aa20037ba707db00c7b48f001b59843080001387b8f7001c19eebf28130538d07f7dd07b870f57e90771ba28e6e3531b42d001b4f6948f25c00365ed60ae15c006cbdac14c298004385bba0d0ddc47ba7f12c, 0xdc004b99e41d45b66460e12073eec0dae435b8b718dce49b92d2d4a2f13e10c05395b10a2205725d0b60c0f7c8b9131d308708e371bf37d4923e07350aa3b9f76eee0e194dc1bbdcae16417090b9757000412dd2a937a508, 0x889545f942d86016a7564611d0b4006cb11c238006d39d53a8006410a71110c6a28300b32305a8603df22e3acaec2247f49aa317b7c551001a8b1d3abcae0036582c0580036b302604002d150d36972c0000bdbf408da6e1, 0xf21e4006e3ba1739cf748000139bcb79001b2c4555c000818c06ea8005777b3f6349544000242ca32399212025ccf2080bdbfb6721288531b8370d02e786d0f0d5c1b23e0947439ed3eee5d7edc886029b021b92a621178, 0xe0dc683fc1e101c39fa0cbe17c5f7dbee83a2d77b1847b9571146e97e70495441145702075d517bda8805ed9e8cd3b2263ac6e623a38b1e6ede79cea45471afa425be95876c73b0dc582ec439ee960003c8adb79d280004e, 0xdb390944298d45cddbcea4c6ca8f9c5a9e48dbb9edcb4b682aa15cb001b5519232001c3b5100bdb39131d1882c8e37a38b1c6fce79bb79e91a912dee4547d3235d79e95b8ac7188001c92e1544441d30006417e4f7604c14, 0x511a88ee5cbc6ee31c6e36e918e1cd2fbc152b1d6938b511a0da35b0b7cf67ed0d1c22ee4474d000e6b61b9a001b0361748000fca0a7062cbc69f76e97bb0243fc1e101c39fa0cbe16fce0941ddf60906473242404b9980b, 0x71b8dba439ac14eb7065a88d0e7c7e9b40e616e4552d1b2620006417e4f7604c14e0c5978d07f83c203873f4197c2f8befb7dd0745aef6308f72ae228dd2fce092a88228ae0437baa2f7826024191cc909012e6602f6ce42, 0xe8d8dee5bd6d4a620003f27bb0260a7062cbc683fc1ee1cfd38befb7dd074400b5dec611146e9197c2df9c1255104515c086f6fdf7e3dcaa2f78260eb04990405ed9c84a214c212e64322ae74b3108cba6ea5d4cf5b1bb8c, 0x3126b601f4d001c91b25aee96003713279f772c000c8e6484b9980bdbfb6721288e7a658dc9736b72aad70e12823e2c08dc9632b51a52d00123df09d635bbda071277e71a0003f2829c18b2f1a7dd904c4643c8b8e5c6232, 0x1c9747f4f001cdb47545d1e00364ed030fa38006cc46c8d8006d0580b00006d16a8d500068fd1da35e768d001d3c09ea8d5404c006ac039d3c003080a72b6184a11b23e3a6cfbafc385813160b52632338472f4d3a7000, 0xea800366ecf1d23a4002221cd2b3a890e28bd4a4617332d2aba9800e7c5eaa6f52001b276617a2f40036694528a00366ed121c438006cd257d44006cdd9e3987300043496fa2ea8d463d36e6aaaf33db6c3545808dba7f50, 0x9f842d114aceb200366ed121642c0054d42488a7e5cceafd60006cf61fd5c0075567d3f1110e6959d580073e2f52b0730c8b01d5400753ea243874f5437fd4c006d1da1b24df99db986fc004fc424322561459185cccb4aa, 0x93a0036b332664003649f23e400365ed60be17c006ce514a28006cf654ca8006cf637d7400741eb63f45f57eeb8003ad5102e6658dcca8afe387ad800182985074a8eb400364ed033a67400753eaccf9aa759ea6003a9758, 0xb28737af800daccd59a800da8a694d00089b1adf2b532146fa48bdddd011774beeebc000271be37c0002710a214000273536a600320e91d258c5e808ac5d90dc63e5001b2f6508b114f9445000d97b5832064001b4f6949d, 0x2804346d52b87d7474b2ae8361a55a884ba2f9455c1ba2d6cda05fa56580cb1f2950306c9a221ccccaa699d25d2743243aebdd7f49336ec1d8400353537ba2c459539dd80006d4536a6c006d666ccd80029a66ae39f0d87, 0x190746b5353642b747067bbd96c40ac8be629193eeeca001eef06c83a35f288b6a6a6ec4765001b2c4588b0013ee460c1ec8000c2a619f7d8c000c951561baeb1637f3f3992121912b3b1000d9bb38648c9001532bccf6, 0xd258c5e829ac5cf85c6643312e34ea403dd460484b7424cfcdf6bdd7efcd1f82b718b07abedad0a019862800c83a37b2e91d258c5f2bd05358b9f0b8cc86624ea403dd4424933ed7bafdd18f0d8bfbe43c765001b5518a31, 0x6a6429e47069239538d1ce7dd62374ab7001b2f6b0620c4002bcf6518a31400579d1b5f062b5356ea6c856e8e0cf76c418a7dcfa20a07f83dc3b7d88083a2d79c6f6349bac65bde8176b0328c5000139b8ab70015f346e91, 0x37371cf90e9af23155bc9d0c913baf06e84edc4850797ba3140068d0bfa4855eeedf3b9c3a70dbd4dc40004e0e81d0006cb1562ac004fc9ed90746aaf0c505224ab7d23a4b18bd070b8b8933dd0e32472a1ce56e0020a4f6, 0xc913baf765ba3d7f4976066cdd0004fcd1acc95bdd156e000374276e24283cbdd6e20027b01402004ebc8f86a9533b0f62af9d7474b2ab0ca212e8beeb26767e0e6ec7d90dcdc7368316558c50000500857c6553dbb1f64, 0x1efd191946b7bafb85889393f12422f5e000050087643e53db46b53214cd9eef60afa1d21389389dd7abe800d9624c49800c1d4bba357d001d06c30be9533d80a010d1a3a5957642e6658dc9f295171c609b46e2ade4e92e, 0xecb5f485760e0cadc006311efd1b833dd1637c24fab2afa0000a010ec87ca7b68dafba4b18be5ebe3dfa346b7bbba058893dd327e24bee08b1ac00010ec8658dcdc76e2050f92b793a4ba7b641d1b54ae8d7dd258c5f2f5f, 0x32d2a862800ea5d6085f41b0ca212e8beeb25164617332d2a1ba00002067565f329f8c5873741b0c2f95b8e143d2325419656e001ba741b0c2fa54cf602804346f642e6658dc9f256f2a2e392e28a304da49d6e3d7a35d8c, 0x1cdd06c325d17d1accef52958438628006e9d90b99963732a2bf8c18d600070a1e9192a0cb374000adccef329f8adc00754e7c5eba958021c322562b70003140a010026d52a676256fd4bac10b6e8c5a7e21295851646173, 0xafa0036b3096120007e8be26f2ad8348c2e6658dcd498d6000808c11c360583000d9a4dc9b800dacc195b800028040098c51f1d47ab19d597cca7e316e836185f75aa206e6bf97332c386540c50000500801318aadd8b222, 0x3727ca5454928a6d1b8c9d8b917c49c42893d7da990ae0cf77af074c1c314000140207c8cb641d23a4b18bd06138b9c6643611d78936ea227051f5982568ace10f5f000f7458874afa628e75e7ebc001eeee893fba422bee, 0xebe0036a27e4fc001eec09e0d0538d07f83c200840b8c5dd780010ad23a4b18bd024d8b893000da89692d000dabb5104a090003150c552c8214c0a01002667565f329f8c58732b7e83d707c35425d53235b74953d90b9996, 0xe653f18b75c6a83e3a08e6c83a3462a09aa496a0a54c8d6dd3ad4a9ec9644b99963727c9454a8a92514da37124dd7b7427eebf8c6beb5393b245e40c500190746bdd163d7b7449fafa9fa24e31126f209757d00113a2f826, 0x46b657189ceec00037452e51bd78006d451aa3400641d1af7438a4edd12453f3c8c635f4003dd813c1a0a68de341fdf741e46a20348e92170f431724e001b5527235001b576b2214420036aa3524c0000a010027d4cceacb, 0xcbbd8800641d1ae15e4631afa0010d0100260511b75333ab2f994fc62dd707c0e6c83a34629264424b95b862ba312557c187bb5f438d86ec02f862800e0d053a0810d1add3ad764b225cccb1b9a926d28e489ebdc69f76e9, 0x920bb978690ec6001ef013e6467746a5be8a10c22512920aedc7690ec60020a3dd813c187c0131cdcc8cee8d4b7d14314490e35f648f1a7dc1fe0f70edf62020e8b5dec693758cb7bdc2c16bf37ef449f82ee7b9a4017bc7, 0xdf3bbe0a409c82bc748e92c62f415962e71990c92bf17e08c4aed45dead3d7fc1eeca0002734f69e0020a3dd813c1809f3233a96fa2f1a7dc1fe0f70edf62020e8b5dec693758cb7bdc2df9bf77e06a5ee7638920b417d12, 0xecafa379765000f77830146a83e0098e633ab0320e8d4b7d17b112eec7ba374beee1afef7ceef7ffd9648b8f131a47496317caf413f442c5ce3321e2d71a753a43dfecca9e32765000e4761f66001b2c4c098000f75f770d, 0x413d87b0800574bb49776900004cceed9ecfd4bb4000027d4fb2810ece003a810e6a928fab2aeeca0010c660e6d3dba8000027a350d25be8bd40080145808dba999d597cca7e3161cdd707c0c5ecb0615d2ed25c314003dd, 0x25c4981654c8d6dd254f642145cccb1b93e5a47496317cb2a2a4bd071d08e1d9453698ba4eb8cc87d86b076adddbe83a1cec970ec006f180642439c8ac94737b5000474e62b0560001b551d23a0019077a2b4dd154ba3218, 0x8fa00369ed28fb1ac007501f1d4651f5655d0ec00418027a350d25be8b904080145808dba9acbe653f18b0e6eb83e3b4c3b56ecc957dd1028003a2e8d83096d0d01302005160236ea7cca7e0e6596c5bae0f8ed2d53a08c5, 0xd6ba0fa8418d1b1f49302ca995492caae9edb83ac7302173f214a8867d4089b8e931f2a48569271ced7446536df00f78a70dddb9f7912d1537ce3a14841e98a54148001b5131262001b576a20f41e003658a91520035bc6b, 0xe613f2b0000d09a3c85a1845f3da567571935f23a0004b3982a294800106062813d1a8692df45029aa3556acdb1ab960236d61acb5af65e9f0ee3e94857405000014d51aab6c2c046dd152da1a026317b2f4fd59abb586b2, 0x83c720413dfdb0000273eedd20740b01c42488a7e75738bb9c08684d1e42f41e8d0cf079bd6fb83a2d79c6f6349bac65bdee1702e8184c0b0fcdedc298241ed54654be7045db22bd255a5dabc0d0db60000f81b368a7b288, 0x380434210be7c07741e8d7ddba7742167d07160a06783c201bd41ddf62d77b1a4dd632def04c7b702f8370b7e7049544114563aea2ed8e712b2b48ea192562be730be2ddb2a5f376cf034968676add80004e38b05033ed8, 0xb87d5c7500009c0400e684d1e05dad90be7c0580ebeedd3ba10b3e838b05033c1e100dea0eefb16bbd8d26eb196f78263db817c1b85bf3824aa208a2b8e95179c569a07581bb39b1330a43dcf51d4326f9d7ce601ec0004e, 0xd810d869ae8fd44a69abbd20e38338004313db468eadd2c35c7e92b1ca698680009dba77423235d1ac4c30d0006b836c4235c0036b30d1d40000e01702c074086846b7a3ca407b596abaa28ea430872e087b00150d0c4f6, 0xce0002701ce640415719d03a05b546aad5dac3596b5d1afbb74ee842cfa0e2c140cf0784037a83bbec5aef6349bac65f0b7e6fc1ef04c7b702f8341255104515c087b8fdf7e218e6d3d86cf57b863d23e8571d510a24dd4, 0x71ced729b6f4e300e0f081df60580038f0cf4d43d80009cdc0338000380580e87b0cf537ac17a02c0000e01702c074082cb55c19f51e6029128f92f5126f2863e16e0ce0000801c55c05d6581d0cf5147a725947b809bca1, 0x1d152da1a0263176cac046dda3994fc62dd056587b9421ec002c026e8da5187b000f7604f06435b651b768027a37a9f58d060400b684d51d421df4fde5c34a46aa829be67b6aee35bbf986b07ffacb5ac7d24d59c3de92, 0x21d152d813e64398e29f2ec5d8e4eee8dd2fb986abf5e32455f800dd1ba5f73ddc62f955943293e2c586800e828587ef3ba2123060a16001d05ba47cec86d0cb1b9b8e85800510918304e28000268692df45ea0ab83d948, 0x71edd9f76e9dd16543f9ce83d91322be871b0ec0004ec638b9b9be8000e3e0a3dde0dc6a48bc808b276248936ec0020a0106e9ceccb3dde0d8c5f2c300e8dc38d52e61a2624ec290c4c34007067dd79f749cedd0dc0006d9, 0x10538371a7ddba6c459539cafc0068d24db6409f454b686862ac046dda00a016e653f18b2cbe82520080e638bcecda4fa5145cccb0fd950517ad3743e485bae07b962afd86d4c6e30efaf87b001050081c57bb0278368d, 0x9f8c5965f41290040731c5e766d27d28a2e66587eca828bd69ba1f242d905eef06d1a1ed0c20957fa47496317a0e391962e7dce3386bfbe3590f7ca31ddefc5ff9d439bc26ca07b000f75c7abfdd124774bee6ec116272bf, 0x4343176cac046dda00a016e653f18b2cbe82520080e638bcecda4fa1fa85bae6417bb027834140f64ba44d7dec4adc314490e3d7b2a760e341fce754c83d91322be871a1ec00414db204fa2a5b43431560236ed00500b732, 0x1b8314007454b686ba86e4469c9f518f4db95e7a607b0008692df450263176cac046dda00a767ecad5165f320213f3ae316028003a2a5b4343176cac046dda00a3f202605965f329f8c58a4010eb83e03d81400004fa2a5b, 0x911400f730f001b3949292001b3d8db0f9f4c340054ab908715f800da2d9d0b000d93b44e11c2001b45af1480000511a6e443496fa287bd1c9667b6e0db9b84628be9524a083c7ce4c1ec006e1dc1408da726e4841ebf4a9, 0xe9b90f22b4d56d0755b00009cd35a6800daa8dd1b80009cdddb38002505064417332d2a9af0005808d88733e6360003d814469b910d25be8a05408ac046c520e110e6a885a5592818639483941e4cafd2ed7eb5cc346e292, 0xc899171d38d2238ddeebf256cde604c147dd07b7487fdd0dc4000f7e8cadb743eedd2dd8006416e306088e3a5688c9a65616e2000271112220010c641e0cad9f76e94658eac43586e2001f94147bb0278370de35be777bff, 0x21e0036a27b4f60032095a41354ab2cb16ed9153ef4d7c2568006d44fa9f4004fac83695b8d522b48cba334cdd1d020c111de9584ad00043190722645c74e35189116b18df833f2b10f560a6e9d48fc4ad15a000dc658b76, 0x7aaec0a3c1eb6da8752271194eace1d0089b2542f90f0001383e87d000048708c1c8391322e3a71a9f5ac637c1cf55d8147d43a91d5b3d72f9aaca37c6e20036b33d67a0020c3dd813c1a0a6414fdba38d07f83cd3c87e37, 0x2e66e509196a96db8644aa3dc371af298469b911b90f5830796a2c3c165680035b4ba04860dae31f3e98b4fc1908490e0dc5979059f15adc28253dd52aca4b92d414830f760490fc899171d37171a9f5ac07dc6ef8707379, 0x6bca6320f37d48f5b52b582b44ba44b67757838ad0001b8974c7a7b70bb86d2f46dd1ba7a0418df5c177a6eedd444df5eefde260a10b67000c3d65a1a4b7d14c7a5d9f4c5a7e31be6fa91eb6a56f3a89b387bc6ce300a012]
private def sub_c_0_1 : List Nat := [0x469b90f717332c6e65554b182d6db75ae2b58ddc6643c6ce37a4644c70d9dcd12ec148ddaabad21f83160ac46ad07c8780061e1ed65a1a4b7d14c7a5d9f4c5a7e31b0245ccdca1232d52dad8c8954306d70146dc7bb510dc, 0xe8a63d2eacb9f4c5a7e212190c6c0910f1f1cce8697332c6e65557f1c243c0007b61eb2d0d25be8a63d2ecfa62d3f18d81219043e86c8c18243c0030f5968692df4531e9767d3169f8c6f510141b88486407b024d794c641, 0xe79434da726e48d92d710f0008692df459f80511a6e42b5d05aaf5c1f1c91aa54a02a3f4734a938a504b999695056800014469b9008812662b011b14821d722559076aa0027e0dc438c580a8116a9d6cad00061e1ed0d25b, 0x1f04a239a0c17d2a5b88000f60511a6e443496fa2811024b011b54ce4841e559371d32a5aaf416ac001b7316b9960399355000370ad15a0003f45f54aafdc90ad0000f60511a6e44b7d158790f2b5cc9090c8510c6c09733, 0xe8a96d0d7420f60511a6e42b52a5b890729c05560236a98dc4006cd29c5380010f6add152da1ae840511a6e4953d68a0b712e665a5437100043c3d814469b910d25be8b4427db7102204b992c046dd62a636e6e200070c8c, 0xa4906215a907bb6b84c074c1d22f259ceac0003672905200036b31762e0011a2368e71d0006e45815325590e8e600160236ea32ae1d800d39a774dbd17a2000730c89f8ddc006e44b7d147290729c0556030db94dd80010f, 0x140001e8e414f616a23c37d36e17503a3708a7b0e60d123bba3488bd360036a29e53c001e8e414f7915c26a053ee930e879ddd1aaae69b000c5e4ab32533402db000da8a654c8009f53f0312b762f1264ac896640b047500, 0xf79040a234dc8dd9bbbd102a04560236876c363a4abe486f1b2145193220f9560b6da6e4aa99a0017d93c2b89b81850645709a81e410dc59875ee8a16ec0002710d21a001e8a994f6e17503c7708a7b15e1c141bba3688b, 0x378d921dcab28a3264617332c7cab0213d372aa4ac894d6a660c5007ba17e15c4d06228214e45130e130769ed41a7050e2cac0001e53c8748e9b37e9c001b5135a6b001b576a213426001b898fe8a8692da5d9f437087f42, 0x74bc1400654b2ad313f5a5db0003836a2c899171d38d7318df07657760b5df76e9b2aef9e166ad420012df455808da3a7586dda74003766e263fa2a1a4b69767d0dc21fd083de410288d3723d102a0456023661b53392107, 0x75722f8d07f39cfba0f6e18f9c3b88082df62020e8b5171bdb1bf478a6691e137fdd79ff3f0cb74b6d73f00009c20841000c82df782e37718e0b1b66acfef033f66974bc1400641e6fc171b705000df5e137fcd59ff3f669, 0x424b2dbb1969543840a1b9a96db9adf33d44a6087a34dc84b91bd4c5830520c6a1cfda97533d6c6ee3321e3671bd21cd60a75ab4f066f55885777ee7e001061eee41117027834140246e75118f4bb3e86e398db0df78285a, 0xab9062356f45a5bc6a64214a795c006d54a694c0049591217d1bc2b89b53019705000856a626f5490520c6e8e0cf778d07f547079f0c0ae1c200d68cb827b60006d44de9bc0007b0245ceb021a4b7d15b898f4bb3e98b4fc, 0x13f3afee953e68b7d4193eb57cd1000e80fb8d11a2001b9f741f53457b6ca8af0e30a7af800d962bc57800c829ef5101231e9767d0dca00c9ebff050b511e25e576cfc14006a2c8391322b8dc6fcdf52657e93bb9eeeef, 0x2843eb0371597a74091b943496fa298f4bb3e98b4fc424ddb9997332d52daddae954385b76a253037320a34dc89ef70da5694d9f22645c74e371bf37d49b63829a2a988de4485a88f12f2b9a2000689eec18582b4a449a2, 0xa9689d8e0e16b6dbaa657f1f19fa44b67583a860c1a2001b598e31c0015810d25be8adc4c7a5d9f4c5a7e212596dd83d81421fa74097332e6658dcd4b6b76b8d10f83440000a07b21f581b8acbd3a048f767e3446880007b, 0x21fd0cd10000f60537221a4b7d1487b7131e9767d0dc6ed58165b169f8848d10e520ed78092c061b728878000295810d25be8adc4c7a5d9f4c5a7e298424b2dbb0dc21e1ef20a34dc9a74096a2e67434f717332c6e4d14aa, 0x800d9c006f4dd1bcb76bf25fe694266eb7bc57876a72dd50478834182cd9c0040282e8b1a5000d9609c1380085a597a3645c88e371bf37d480906473242404b99e41017b7f6ce42510a63511b431e7879e74bb97cffa721a, 0xe8d9172238dc6fcdf5263a311060120c8e6484809733c8202f6fed9c84a214c6a2a5b436e598f3456246e4a1e9a09d59be1807bdd51b50b181919ea278430c8adeea226faf8820682cff5a53672b6001f96f4dd071b8c367, 0x25ccc1212c2cb0b4c41c6831907a3645c898e9c6f478d056d189a2e286b5a83e14e0fb79a421ddbc0f849a8e2081a0b401dd6ff5a515e6ce56c006ef7e7bbb7cef216680ceb1added00e0415fe308cf83be634400216965, 0x24b70a0a25a310003833098317092d18800032399212017b7f71f432b60006473242404b9980bdbfb6721288530090ad965e9769412000191cc909733017b7f6ce425106d1add0de7a5940000bdb39094c288191cc9096df, 0x530a2064732425b7f9992cc8209104965e97594d1234ac43e25f0e1441cfe56d8262c56f7227b7e496aa1f4c31ec2286e45e7a6588f73ebda4b89682c8528cc006cc48668800641d819131b6434fdcdd3ee37311049f9b08, 0xe70ffba67396ec0020c3dd81307f8364141202f6cc1c7dcf8f74c1e825c393ea7783b90e06a28e71ce7a6376001bbdf9eeedf3b9e048b3169c3519c1483fc09f1ee883dc59fa70b19690c006efdddbe786ee702402f6ce42, 0x305bd9ee12783200373bdfdd5c08686f2e350b4003f2c83bcb7a6eddddba209703de3bdd3ebedc879178492340dbae0c800c8282405ed9829063833dd81307dbb71add1068d1a7ee199171d2761709f60f747821c3a0eefe, 0xdc9909440c8e6484b6ff332cbd2d4c12cc82826b2a204695887c73f95a6213dea2486dd92d543e9863c29d0de7bcf89702c833b9f7c309c7516dcc243000fcb20c19dff07101eeedf29c37d0b3825c0a16a7e226fad03e45, 0x6f707a3471109ec01efefd4ea2e5f0be039213c004187bb027834144e300e0741ee2bbdf876fb22afc6044204eef6f74a2b822454004187bb0260a0834e300e0f051df71a000714833b9f76eee10716c00024017b640915b, 0x7e68cf776f982906373c091662d38695f7ddc09fb708dd0f8defbf483c32f8584f00116e0a418e0cf7427ef9167c35f7702e1104b7bf097b813c004187bb027834148d0455bdc1e09ef8b8d6e8347c313b04f001061eec09, 0x758e964322a0007b8f6c8a2e4006410488246473242402f6fed9c84a2027f44e8a5a371d486b758abf21c09e0032082441232399212025ccc05edfdb39094429825856cb2ee4e975951a220ac5cfc7c4ad31090c27eef, 0x4fdd1b742430006b53ebe148600377f017e7bbb7c8b3169c3607bf2407be919a06e1081f75c07dec9c078bfa19904c5cc80e8c6b722a33001bbf776fadf3c3459ee77e7bab8795e2243bf7b6eb82c9c45cc8022bd1b22233, 0x7bbc1a0a64168ba893f348699ba209654e349f5f707fc878e60f38c69aef44063783afd3413d6450a87528ebbc4e7a10000c83a89f97144872007be45c898e9c6b7c696efb1be53e6fa91cee0b760ebf3727500190521e45, 0xc84a23a27452d075f71d4894fcf9ad928b5d5f8819b91b88718b498a8cd14c7a334eb08322c5b4fb0393a800831c1a0a6414f7a8b22e44c749f5c6b7c696efa09637ca7a0b74f377dda938d39773a68f8665a54516c00418, 0x9c4588bbf122e0038dc187bb02783414c83a893ee43c8b8e5c634d4fca8f1bc1ddd1cddeb71a7e9071f707f2ba8a20f3f61d6dedbc0804efce2068cbb7bce6de3ce671755a280009f9041227b191cc909012e6602f6fed9, 0xe96a609664104882696d0db9663f9fca169a00320ea2829063833dd813c6da2c12dd29f9f7645c898eb8d38d6a1d1d5241a347c331bc1f8209db9bc1ed49c388bb787ad075f85bcdfdce0673feb7ad079cbce671755a2800, 0x82c9d17f0238043b647c10224001158ed1da003776ef4e3bb441c005fcbfe0bc1c7c41a476bd91da003676d4da008c1180040c60b759c8390000271c8e10f6a0095e350fb8e4000017b6721288191cc9096df025ccd3a965, 0x80702247b8de8fc54bf413dd62dc12000da7b49f3bda2fc5f80000bdb3909440c8e6484b6f812e669d4b2f4b2b7b9027824c82a61a2bf24b5c53781c669a3dc5ce45c88d420cee7ddbbbb81ef17da723753df2bc448783f5, 0x2fd8293a800c1d875c917e001d23606dfaf368f71ac8d86448006af1ee3dc006acd5a3dc00218e6db985b800e89d14b45481680036727a09e0032082409e44b77f017e7bbb7cc091662d207bf24b4d347b8b9c8b9131d271, 0x244d37921bcb455e6d18fd368367716e305b3fba2c270e816cbf5154ea00205ef9ddd696bddaa1fbb89100e50c16190e4370e816cbf60a69a00205ef9dddb7f60112e89c92d2d7bb543f4da6e2440394304fae850dc3a05b, 0x24e44ba2724b4a59741b7d6f9a219b800817be76fb4daf76ab713370c161a3346d0b416d9ae25ce0c959b800df3b7f921bcb455e6d18fd368367716e305b3fba2c278ca16988c8969a0036b31162200205eebdf3bbb6fa75, 0xda1b3b539b031ac16e35804d4634000d9435b8a56cfe438d34006c939e73c006f038cfcf8ac184e0f8775207dec81b75afa82cd0dfd0cc817c62006f1dddb9f7941b04813c05ed9c84a214c212e643207a6dc4ea48c45b37, 0xdc6d3772178a88d400002409e32399212017b7f6ce42510a63921073796887e9b490073f9b34daf29a982800049cc005ed9c84a614404fd0a32399212dbe634b2e8360581a979b04d4000271b93766eb441b0001b2768ecf, 0x17b672129809ea22d29b41fba1464732425b7c7c7442cb1f3419cf604f690d6e2dc72b77221ca893f8bc3da001d0a97cad3608d2e4f27332b7f433da00002f6ce42368a614402409fa1464732425b7cc6a6aa0473d35000, 0x510a6182da51fa636bdee2440396bcd86e88873a84b131a00005ed9c84a601204f510c16d29b41fba1464732425b7d0c7300a6d40c6a6a2cb40ba10f87b5a0ce7ca18612b58103421e8d297d15bbfc9cca18d00009398218, 0xdcfbe7781c643014e50c428883703cd7e435b8b71858dc95b2f513c60a0036fd02369b8770418dddbcb73ef9de071b72a180a7286210dce7fb89100e5afc56a18871dc80feef5b82789a80002409e32399212017b7f6ce42, 0x191b7d9b98dd1c09f9c442a060b42c15b9eda0f9830255577cc6800de071a0040b8309c209eeb7c3bc77cf3242402f6ce42530a201204fd0a2d0646df31bc95351bc60b3da7c6e231a000de724dbf408da6e1dc1063776f2, 0xd4ceadd762266e0002706d0da002c05c6e64c140004f19084b996a794e3e2a45a2d089a8006f038cfcf8ac184e0f8775207dec81b75afa82cd0dfd0cc817c62006f1dddb9f7941bdf3cc90900bdb39094c28804813f428b4, 0xc84a614402409fa175173267abe6e61c32214219f2157b40001204fe6484805ed9c84a61446851683236fd03a046d3986dcde3be7776a24d4c151a0f8e4831635da53348de8483f8881b4bf3375f32b2a69106a0003516a4, 0xe60637781c67e7c560c2707c3ba903ef640dbad7d416686fe86640be3100209ef1dddb9f7941bdf340da86e405ab2062c42d874ccbc748a12f6b526a666fcddcd9595845fb26cf40dae21503a7b4ea80003f34e0f8405ed9, 0x38cfcf8ac184e0f8775207dec81b75afa82cd0dfd0cc817c62006f1dddb9f7941bdf2a839c0549431086e57e1f1c9038c6bb040b1100e5bbc3161893c07f6e150000017b6721288191cc9096df04813d4c685169408f09b4, 0xde3be77773242402f6ce42530a2027e851683236fd02dc06d1500d9435b8a35cade7e15f921bc885689ed05435ccde81d092fca800004e35c6b80000bdb3909440c8e6484b6f82409ea63428b4a046d370ee0db8860c6ef0, 0x9f4f9e23a064e0f857d50ec440b44797e5b0c16259d58f1c90cd1febeefd80005a0b7889f3800dc7b939397869ae9c005a2b4bc91a8000049cc36e21831bbc0e34184e0f85f9f15dd481f7b206dd6bea0b3437f433205c13, 0x41e2a800418de3be7781c68173e9f3c4b88e8197d416dddd24eabf6a2b8c96d32111d82f0a4087ec001d03a1c9b020006f0831bc7776f938d02e7d3e788fd24eaafa82cfd96d32115b9c9e761a7ec0020c6f1df3bc0e340b, 0x67acf4006c0d82ad4912fe2bbb0c982c89a2cf40000bdb390ba11b49f5a0f781c67e7c560c2707c3ba903ef640dbad7d416686fe86640be3100209ef1dddb9f7941be03be7513e77eccdd9eaf977b733436886c02aa3b462, 0xe2b061383e1dd481f7b206dd6bea0b3437f433205f18801bc7776e7de506f7cf3242402f6ce42530a201204fd0a2d0646df431b73982a0d1dc95a80fd368595d3cfae85287940aad81b042a4300b74399eec37402a80038c, 0xdf3b7f47736e4ad40da2a04ea48c69ee2af7627923e7b4711c2c0d300102c5b5797cfc93a65aa3340fe258d3001b3b67ecd16c34ec30b6001b7f92b503683f79b68e74fd0abc8f8e492b6bda341cb2c55000031bbc0e33f3, 0x8846b8de0537b5a9353337737838c68007e706378eeede5b9d383e15f5bc0e373242402f6ce42530a201204fd0a2d0646df82dc55a1eea83681903eebdecfe86640be31000c68aa1a7b967b1bcdc53e055000de071a05eeb, 0x4054210aa6f95953488a02001bc0e3418de3be4598aae22f7df99132bec01f615edd7bd8bfc0004702f776e7de506c6473242402f6ce42530a201204fd0a2d373739e608636fd02368d407a6e04e23650d6e295d2b42c73f, 0x7b40002710520641b4433d001b599732e0005e0cd1bca888080073242402f6ce42530a201204fd0a2d0646df31a808bc19a18a63400024191cc90900bdb39094c28809fa145a6e6e602a88995edd69c778418d44f6b526a6, 0xbe77c1e6204001a0e0c00b169a8b6c8d974ef6b6e3bed4ba99a02f9ba902000683017b67213503683f60c685d45c9ea26dce495e46cee2b12c59ed3bed4ba99a02f9ba8fd8006837e7061383e1d11a1d972e73f37264433d, 0x405cc909642530a2027e851683236fb502cba0cda0fd39efcc551132bfbda0c6f1dddb9f793008363bf88a714e0f87513f64413f98b408408efb4468765c7e697a04001bc7776f2dce9c1f0ea2d4ba99eb204680be69fd3d, 0x46e63400418de3bbb796e7e6484805ed9c84a614402409fa145a0c8dbfa89f98aa2269c58015f837bd8c6f256a03f4da165d06813726e39f4c59828f87b4efb52ea6680be5dedcc6c0d5f250aa00002f6c82431ba3b9b725, 0xd4cf597e95c67d3d113a15be77310029f38663772204681c9f47502a11c98de15c001b717cd8cdc4d00007501e9b727b579d1dd317c8004405e280204001cc90900bdb39094c28804813f428b4191b7f516e360a3e25392e, 0xd0a2d05bedf31bb90cd6e32b6c16846831f0711df5ccd11a1d7194d9be6340004e38871000502368d43938c5e4dce3711bca07402848583d25f8d718d00081f7b1a7191cc90900bdb39094c28804813f428b416fb7f516a5, 0x9fa145a6a2191b8cade8377c803445df5ce56c006d6656800004184e1bc7776e715504b516f07c3bcb8a6f91670b7811c87b8be8d3c167d681f7b118694571521c640dbac66c10e310006473242402f6ce42530a201204f, 0x1670b7811c87b8be8d3c167d681f7b118694570e3206dd63360871880032399212017b672129851009027e851682df6fea2dcc634adee4e4e3179c0d962140e358580a7108c6800dacc4188000e6484805ed9c84a6144024, 0xde5c537c8b385bc08e43dc5f469e0b3eb40fbd88c34a2b8a906473242402f6ce42530a201204fd0a2d05bedf31ba3b92a02e4ed43720fddc6c14adf42e492c6d48e5389400ad800de1061383e1de3bbb73ef2155c52096f9, 0x40fbd88c34a2b881b758c8e6484b2129851009027e851682df6fea2d1dc95a80fd368595a6e83e84efa50cadd11a1c7c12877ab9ca6b05d492ab7215931b35e4aad229a0036aa4431a0020c270de3bbb738aa825a8b783e1, 0x9fa145a0b7dbe56d1a2202f0536816e0dc3b9a841b43d2d41356e42b3ce02a4a18883739f879bd415000503a120b4bf1ae2b200005ed92b65e11a6f08309c1f0ef1dddb9f790aae2904b7c8b385bc08e43dc5f469e0b3eb, 0x2b82c5520541e9b713ab50dcc34cb288bd06efb443bd6f91bc2a0008309c378eeedce2aa096a2de0f8779714df22ce16f02390f717d1a782cfad03ef6230d28ae2a438c81b758cd821c62000c8e6484805ed9c84a6144024, 0xb135ef925791b3b8f720aab19751378cd000c7188489154003781c6831bc7776e7de5be459a7015504b8142d40dbac66c10e310017d3e134f059f5f14390f7103ef6230d2b99212017b672129851009027e851683236fea2, 0xa900e0c732425a145a0c8dbfa8b7368ee4aa81a80fd368597418cddc4be6bcee429bc7747dc344e3340000bdb3c907c683831a8937ae3b5337eef8d3a9641b443bdd4cd85ac64b29a0002710620c0036aed643e34c006df, 0xe06721efeea1a057a096eb2b87de97959001b599795c001c9747dcc44e56c00403de106160ae35a58264ab0231b81a97caa67a6c1f6be1dee564006a2017b647c724e3b2b6d4a3442b59ca6800017b672129851009027f31, 0x82d00775bfd694579b396500009066edc017b672129851013f98854807bc20c0c8e6484b428b416fb7f510fd36859681683d1c73f92a0274fd0a5094d60bb903df2795a4a0accd72b6447533bd221a1b443f37dbcd37beed, 0xb5824164483606ecb2e8865c5940004e3766ec006cf602910006d3da52090f800de1a8b0352f3606e1f0d08902a8c88ea6406003784187c3bdcb2eefddc80f791a80010638a3e14e0fb79a421ddbbbb81883e126a388206, 0x17b64bc220dc9c976e4038302d36fea2406c09000d343f5ad221654ebbdf80a4d4def868059e38680c0021f40100cb2ef7e02935f0def386ef640e88222d21db62c4ea0036aa4d49a0002e8d3807bc20c3ed67b2aa1b262, 0xdc3b8066edce621505bd7e60a3737207b18b2b494165b5d5afad20fd065940000bdb25e1101a8e4b00f780b4dbfa89a21b0d074bd019652ca0036e418488c09000d343f732b5a6f5c6596556f7e029348359ed10ef4b2800, 0x8d78611bd4d67c447533577544426eb2b0003739fd7ee48c04000b4dc080c6e73f440314cd275a969896f58143ec097d00041e34ec0a750012b658a3440600005ed9c84a2064732425b7c1204f531a145a1596a1c96811e1, 0x3c3b87700cddb906358ed71efa0f988b75f439580cad21e8d062b2bbbf52469afa00002f6ce4251032399212dbe09027a98d0a2d0acb50e4b408f08f8dc02dc66edc95a43f70ca1e6215201c18d63b5c7be83d44b8d6f2aa, 0x425b7c1204f531a145a1596a1c96811e119bb7398854807bc358ed71efa0f511651f0be8d852f918c088346bd10ef5a3ea6c56e61dae4bc30eacb2800017b64b2f241f1909440c8e6484b6f82409ea63428b42b2d4392d02, 0x2f6ceb1049b5c7be83c84a614404fe6232399212d0a2d05bedfd44152018cddb8565a8725a05b80f09651b286b714ad1b9cff92106ad69d42a000351bc3419b091841b443bd68ed97159060006a005ed9c84a2064732, 0xd11a1c3faeb83dbec66800daa921240007e5051eec09e0da8b86f1a7f7be7741a3e18a913b6a5d4d4fa0f3d61601e4b2c58526000273732ca003658b01600036a2932b20037121ae4a3d2816e095a6d06e73f4ebc92b58cd, 0x42acac0000bdb39087ecad29a43d82b2b001c9083d79407b717d0007e4f7604c0f829c1b4180bdb22d05bedfd4486b716e3dc8335a80fd36940b4720274f3fb6e0aaaf7d32c65d4adc56469d0db9265549c1c7ddba5246e8, 0xfea8e0f6a6df6efb446875d6dcc003f2828f7604f06d07a8b8d6e8347c3152276d4d079def0ed0da220eaea6e6002efd491a6cbc0000bdb390ba16b1dae3df41f31d0ba89a80fd369408e7afa657b72bdd79441c76b3da9, 0x7bb02607f1b829c1a0e3eedd3ba20907f83dc3b7d8826f62038841d7e89dded73845032e08d095e8b7edce86644996dabf6001bab7bf097daf7378c18e34fd1f8d517b4001f93dd81303e0a706d07a89b9c1c7ddba774412, 0x81303f8dc14e0da0f5100bdb32b501ca121e8d07290718b608cd32f6e7421fb70de35ba20d1a3e19ba5ef27683dc3b7d91783afc0673fb77ba1b442ea810000d200bdb266b41ea2d49a98f33beb71a1d7a2aba14fec003f2, 0xe3705383683169a8b7441a347c3374beee1a9d9ef41ee1dbedbd91783b02cd23f07fc574677397b3039deea4d4cbf0f317da9b6e3053585e91fedcb4f27b0409e800c3582dc8410001a1b442ea81c002811b4dc3d09f93dd, 0xd0a2d05bedfd4433595f251e940b731b43c30206e301afc9d51054b18adcccd50827bc683fbee83dba787082101c420941d7e8f6954228196f7a08f39a07424302df889a182986d77acdcbf0cd00002f6cf247e4f7604c0f, 0xe1cfc37ec1e7c6c01f68680d0000270680d000005ed9d620936b8f7d079094c28809fcc7428c8e6484b6f8cd1b23e182e060f634eb70cd000151f93dd81303f8dc14e0c02f6ceb1049b5c7be83c84a614404fe6232399212, 0xd49a9b9bbbed0edb60faeb7c5c6b7441a347c3374a7683dc388bc1d816fc37f2fc7fcd04725f1996a893b0001b83f6bf358000784e7d022fa000343f2828bfc9e93d0001fdf76e8dd24f4003f27bb02607c14e0dbd60e95d, 0x81000374a28dd0389fa3e3001a8b41a007e4f7604c0f829c193b686d10da9df41dd4ba9a073d6838fbb74a28dd10483fbf4def07b8a8eb1c532b7d880542bf6f8a76000139b536a001a8b41a007e4f7604c0fe37053833bd, 0xdf3069ffc1e160f7b7d91622e69040bf04a6ff8724085899256abb18265e0449399433b34724ddcc87d8141b000f7666c3a8652e0448890003e0944a91fa2f86e57e8260006680bdb39094c28804813f98e85e657319f102, 0x7e0f84aec221c9bae056f583d034d29c719dc3072000d4402f6ceb1049b5c7be8340032399212dbe13f21298511a145a7311f0c17722f9251d08668547e4f7604c0fe37053830b7d0da21b53be83ba97533e37ddc378d2ff, 0x4009da5541b77a417526a677da1db6c1f1c8fc5f6ee93b8c037441281107b87082101c420ebf4196f69614205a704d104589423f580905001a3b9c5038b0003056476fd080006c06fcdf8003f27bb0260fc0fe37053836f7, 0x4813f21298511a145a73160bb917c87b19bac76b8f716e73f92aa0a5fce4ddd63d0eb20e65a454000005ed9191cc9096df04813f21298511a145a7311f0c17722f9e843342a3f27bb02607f1b829c1b58ed71efa0c5bea2, 0x822f79ee2a0a05b87731b43c32879cd7ea5f160dd82d60110a300537cec0000683d102a180000d962a0540000a8fca0a706e34fb9146e97bb02607c120ff078402a8823c39fa717457bec5aef6e36dec05ed9191cc9096df, 0x16094ddcf381138a0812fba9ac040000bdb3909440c8e6484b6f8f86b04141204f531a145a73160bb917c87be843342a3f27bb02607c14e0dac76b8f716fc683fc1c7dd07b8aee9451c3b7d882101c42093f4196aa1ed6f7, 0x204beea68b200002f6ce42e648494c28804813f428b4191b7f70f4216fb9b6e0f86b1286811b46a03342a3f27bb02607f1b829c1b58ed71efa0f51300dd0fff749ba7dda1b4440ee1abfddf348955be60f6a5d4d8b37d917, 0x7e89dc65bdad49a9a08f39a06e6ecae4b604cdd80800da8a514a0000d0fc9eec0981fc6e0a706d07a8b86f1a5ffbe77441a7ff07b74bde375c3b7d917d0da220740b348205df348954ff8286a5d4d8b39c8b24a6ee444e28, 0x4a768f7f3f0112b2067102a1e56d6a889000150340cd7e4f7604c0fe370538300bdb3ac4126d71efa0c647324259094c28809fa145a0b7dbfa8b73301db8cac5941c7ddba5146e88241fcddc1ed11c3b7d882101c41dea94, 0x81fc6e0a706017b6758824dae3df41e42530a2027f31191cc9096851682df6fea2603a3b92b506563f4da0f8250c0182d79dd1068d1bffe19b936e6e9375351f7686d1103b86aff6d4efa556f97bd07b52ea6397bec8b8b0, 0xdccc0a3595b838fbb74a28dd10483fc1ee1dbedf1a77d0d045def39d4ccdddf398c96224000f2d06174343f27bb02607f1b829c1b8d2ffdd107b74b7b22e393439026911223f8982b60036a2952040002a06819afc9eec09, 0xe1dbec41080e20fd040a77196f6a08bdee7340c2c42f0d814e41c7e8d687dc707f0001503400bdb3909440c8e6484b6f82409ea63428b42fa335f93dd81303f8dc14e0dac76b8f7d07cc45bea21134bd3b105954cac79725, 0x3781ff86f1a5ffbe77441a346fff8641edd2f7b876fb22e410d240b102fc1ff0501ddce48285360510a9d030545308ad8008d615e178550da1b0021050001a1f93dd81303f8dc14e0d071f76e9451ba20907fdef07b8abdc, 0xc56d953b000dc7b905bedfd1dc94e63501fa6d1d3edce984493b000dc7b93710d916fb7cade8ee4a809a80fd3694367f3a72b22a9a015b001b8f7121a1b21a1f93dd81303f8dc14e0c2df6fd02dc1b98da6dc6a12b79f907, 0x766d8ed3295000139b327700002f6c8b416fb7e816e6369b71a80b21640037121a1b2f75f940927b07841414df7c383440fe37c1b418b7dbefbb81708dd0f7cddbf41962d744687decef53b502dc1b98da6dc6a12b5a3f3f, 0xd0fca0a3dd813c1805f0edf67cf8d1bb100fd1f76871962d4896f6398448003dd105025f9414df7c3805ed920e1a207f1be0db7f7441a7ffc0b7f112375c3549ef6d0da21ef1f324872d3be28b4725e082953e60002737a, 0x9fce9c556dc6815efa61121640002a3f27bb0249ec1e017b6721288191cc9096df04813d4c6851685f466eb1dae3df41f3116fa88448d9435b8b71cbedc856d3b0b2d1dc95013501fa6d27f3a7155b71a057be9844844800, 0x16540b706e1dcc6d36e35095a3739f9073781ff86f1adf3ba1ffee9dfc2048bef67fdbdc890eed0da2207598bd8f16f5de57502c8006d548e4480000bdb3b8f726e21b2fc9eec0927b0785bedfd45a3b92a026a03f4da50d, 0x369b70dc26a95a7cf721282f06350fcea0a616a181b800002f6ccad9624a0f98000162d36c90f46977c62b73329420dc195a9a6e0006d548c56c006831a683deec097e50509ec1edf61a207f1be0c02f6c8b7dbe3650d6e2, 0x83dbec4108941e34c594fb371c95958f8541ba20d3ffe05bf8dd70ddeda19ef15d2e8f642a000017b6721288d620936b8f7d0622469a0f191cc9096df53013f428b4e62150668b2b223727df42d4456cbebf216f40b70ee6, 0x48e000dc24648e0038e11648c000c0bf23700005b8cd3020020c41e27a3340071c3022dc000898282c8003f21120010973219002f6ceb1c84a61446df049b5c27e851682df988f7d06153833dd7e50260a40fe363343413d, 0x830a83781c6e27b9f7c6eddddc0f789c8dd4f7caf0f07eb05841883001c73776ed1069d378afe046bfe0340b1da20c003ed7b9bc550000deef71f6ef1e250794980048e989310004ec989310008309d80024748e00059247, 0x104d98000ed602c04001a3602c04001b8e20c04000ed600c00002ff600c0000089600c00000b783ec00001b85febfc0071c6f6bfc000ed0d0a80000831da0005bf13de1061f9a9354020e096f4dffbbb7c8b33910b441800, 0x77b02153f02205c3743bde4c8fed538001db0220400016f02204000e0cfca0940f81000076bf57ea000dc70e7ea00076be77ce00044f007ce0007693d74e000cd267a10de8000ed7bada8000ed6ccd98003dd6ccd98001b8, 0x377bdb4399854e00076bee7f600076aa754e001f93dd81303f8dc140d1c1b8d40e7fe6e953800d0602f6c99a4c4a818073854fa18cba635bf42531800d0698980b667bedab7380bdb3a88acb7a74ef9d802a07ea66a82a94, 0x7d316c000ed6e6dcc00247554aa800276554aa8006d6650ca00001a017b64cd50503c78697a63b02a9d3180054f06e0f9b054e0038e1b0360001239a883e00123ef0836001b52a074ec05b33007cea9f73bdf7f7c0b740b5, 0xd06dcc0001e0a9a0c05ed933560872ea24c6ca10021f604aa9b53016ccdcf73b7ab0b196169c4d4d641deb7dd1098c0036adcee9df3b66540fcf41ee88b7ba7811c38c503b7bb7cb1f194000ed7e31880071c38670c000ed, 0xdd106b816fe816ffb9cc6f0014063446d0007e8e7d088d0003649fa3f40036a283506001939eea571940001acbe02d2dedde41b6b6ca80e43c8c7edc4e49cb396f2f03da157673126929d17ca04c7772abb734c600069a1e, 0x66f208006d450aa1400366602dab5142d3890235328477aeab25482001b51422840003b637c76000fc9eec0927b07a07f1b6f620a0a068e0d1bf8d0807ddc0914412e72aa206c6f000f75f940927b07841414df7c3834706, 0xd44ca100302c311ad41c6db0b20941800017b654001adba98cc7f221fa9752de5fdb5414de5829efc835168303cb2c2a5df650801816188d6a0e36d8590523c0048283707ce21c3d4d2080036a8edb9e416e88b6a14e1d2e, 0x77a70f2540e7ae0d9fbcae0003b5fbbf7001c71abb57001a0c05ed91ca068c7ea28d720b0c6220beb6a18e240daaaf43bbe76d8b241000017b654001a4b797f6d2634bbb74c7d05e443f4de5828ca07b98e850a9a0e7bf20]
private def sub_c_0_2 : List Nat := [0x6805ed931e975405058ca07965e5f4b7b782a19a2f06f351195905532c2a2732a001b56e7034974c7cf78ece9df3b006cca8005ed950141632e832f1a8a4105384710c38caed4cef8e264bdd00df81482000a8341b57, 0x2d2de5fdb5b654001ad45b779026331e977914f74114147ef28379696c1465d060782a685e6323d41d2b54f60d311596d51d8cac6d0c91142986d8d6cdf5362c77ba20811f1dd065400683d44ef9cc688c96ef59bb37, 0xd46a0c0025be85d403dcad4c600005ed9035a8b2fa5b501b68cae8ee4bcd8b0ca030fc936e18f4bb696bd8fd44072b8fe83e3c654001ac233220e5000d92728d6000a9d2810e6dcb9a61c006ccda1b476496130e6b2a1161, 0xe843e3922345072bab2a673695ece501e39e15198cfc9a20011b234acf594a44ae00086f2ff421fa372a1c8291e000c7a5d9f52080021a4379790d800dabb590da1b001b7351d798da00005ed903496f72263506cdc002f9, 0x4dc9b80018f1f1d11aa52da660012ead19bbb707a6a39e9b867ba82ebb5f296800d9ca0941000d1dd3ee1a269e8003666cf44c8980047ce6dd3d1b23f95b374006cc47e8fc006d05a2b4400744e4a86f2ff50d1d23f6e6a3, 0x9e73d8b4fcb300038e32b6560025047ce6d58c0072566e02f6c81a3951b54181e9a2bb2af91f94f58000212a7b57c002222f53f29e800e8997d0de8eea1a8f6e7250f723e68ed946cd5299f4fb9a9bbaed7c9a2003676d0, 0x690e337017b6751725e6ccaf2fa80db5296569614bbb70e5724b4b5ef41a20e3d6a6b3a156560039b68e0348719b80bdb35826756340697461b2b03c6b2cf32b00197d0dc881c23067dd9e001cdb9281a65766195800, 0x192851374acb4e003666ce4288500001a31e6d3a100bdb22f86e358e49cab96ee4e5e0782a3313c33f2b000032a06995b378f82f86e4fa65600351edc9eccdc0001a32bd0ba868e65720a7d0be9435819580003437195b2b, 0x6560000d195ea1d09959b431f58347725a86654001956575800d18f369d0ba800bdb2cde50cad4069651a1079ed528cd62403c9131cd60001cefad4fbc7200061cf6e60538f0aae9f88482a5a73cb42312000d92794f2800, 0x7bbc1b8d70ddd0fff7cefe102ff82810520a00076e57cae00044f1acae0012390620c0038e10620c002b75b141f908006cc494928001a26895af1d000d1dc979b543ac00000d18f3685b805ed9dc486f7226794b51b9ff24, 0x15c1782d25d1af3967e001859c237cca79c8000edce19c0000897e99c00036adcf1d9d3be743795c82ee80a7ba6118570604ba5849170b968000ed923244000ed9612c0000ed20a414000b7e38861f941419bbee07868, 0xac002f6c995dc486f51543a9c3d3724a1e51c9c5f0dce5574792107c75a0c0f0543c3a109a24ac84419fab6a540e9d80b667cf1db73bdfcb4fedfbf02dd1023386f77b432dee3decfd08c2986d43f3651acd90003b66ccd9, 0x9b20000d16e36863eb000bdb2657714d94308273f5d11b9a8654a102f13e10880042084746a10001b576a211422003666ce42084000107d3b528bc6a100030c72cf8d3a000cd2679f19f800660413905048000345b8da18f, 0xb453e36ef4b521b740000bdb3c935168303c1534222fc84d974434877db776e80003c1534180bdb3a8b5362c77babf446dd001c913be42d5e001a3b6577b8adb2800e38d95b2800e38d1da38004ba2fa54ead000840bc4f8, 0xac002f6cee2437a89081789b3b72568be1b9cfda86f5e4841f4181ea8dbe8f093420d9683f9060003b43f87f0009d6b5efa000d1154ee5dea002e3d496e7b940001a2dc6d0c7d60017b677121b4319fb50cd9a95ab7921bc, 0x36863d95e5ae495192da1120c9677aedd20c0000d18f3685b805ed9d4552b92107ac52a7568dcdeba0f7d365d10d213bbbec59bd400195656068c79b42dc86c05ed9e5b5286e10694a96f2d00032a8452cedd0345b8da18f, 0x30d33ca2dea0008300bdb26577121b034840bc2114b7b7504ea395a2f86e4fedba00005ed92f08408365aa0ad4392edd00041805ed932bb880d0be4bb5826cc7cdb9968006daa8c58682a5d422000caa1b017b640d16e, 0x501b68b0f3fb4b1f07a6fd00041805ed932bb890d81a20e6f356efde0a96d406da2c34177e800035c1504f36dc3c140000bdb206ab17251e940b93a59e0a0000d00bdb241f569bcac151a54a5b1b940a7f2084b3a8f7aefd, 0xa04a0385800e7f697928f48f9c140068ee4bcdaa26fd00002f6ca11e48418caee2436068cd6e44cfb6b9fca54bb416d2f25dba0008319543602f6c81adbbbf4cd6e44ce8450880020c02f6c995dc486c0d6fda9497782a5b, 0xdc39680070fcb51f36e0f4af79680070fe4bcdabdcaddb996800106017b64caee243606908f24dba8439ff0fcb5c1508800413a8e56f0f001b7405ed9423c900d54a4bbbf785a094b3a8f93edd00041805ed932bb880d705, 0xd10efb52ad558943f88800d4da917e712000c05b33df6d5b9dd3be7600a81fae83d44fdf816e88119c1ed0cbdbaefb443bdd48b4d6150ee22003536a55fbb7400195436069088fde1e41805ed9dc5969080c34cea037eca9, 0xe1e41b716a242099d406ad95340b477362c3c9f6e1cae2354aea227e24003517115a4b0644f1100091d60ac10009d960ac100091d692d20009d9692d2001a0f5136a540e9d80b66600f9f73bdfe2395f746fedec33b893bd, 0x20fc740d1954368447ea5d94bb9356f0f20db8b514d9d1d746ea0aae3a0038900bdb3968de72432a86c0d2111fbc3c836e2d453fa828aad1dcd8b0caddc9b72ea71d0008636e4ade2c00005ed9cb441f92195436069088fd, 0xdab73ba77cf2267572c0e9d0f2bc8b92ee3fa68001db25e4b8001db22e458007f73b51af430003b676ced00109e1588ee5800076cea9d400044cea9d40020fc1b67a6c24471f00091d9eb3d001c719eb3d00002f6ce5a, 0x17b677225b37841f920fddc486f51550ba292b2171f6d4e9d803e7e9a16a19c2b0ae1e49774ee14fde76edd757b74000ede15c2800089e15c280004ee15c280036adcee9df3b66dd125f74f027480c26174e0003b6614c2, 0x20c02f6c995dc486f6d65aac7968005638f9a3ab1800017b676e0f4b133dd33e8ee6c587a665a00041805ed932bb890d81a4223f787e5ae486f3897169f1c77477362c32b52d9cad06078e791fdba97788a11000069ad854, 0x4239d483195017b640d47cd1dc979b6fd404d35086dd00006908a1ccea41805ed932bb88839bc9fc840e5480d1dcdb7aa2700002f6cee44b68473a90632bb880d6a2d47b7370e8ee6c72b88dd4aa489ce50000348450e675, 0xe16a00de4fedba002bd4f7e4b968006a3db83d2bd22700006908a1c017b64caee2cb496f721ca44fa8f6e6e0ba3a38e5000cb472805ed9dc841a3e6ddd1c41e6a22700002f6c995dc5b9113eddd47b707a1caaf6840e5000, 0x2c26540000bdb2068caa1bdc441908e754387287ea27dba8276d259dc9ca393cfe42041800211cea0690e1ca1fa89c8300bdb26577121bcb48636ee8e941ca3724fee4e8436e8000347287ea114399d48300bdb2657716e0, 0xd45c2f4434877d8b1db21f60414e7fedd84a6ef7441bdd2daa58092e1600005ea268eef715bb543ec0829cffdbb094dd3e183ef5f7b89195fc2c0071c3746e8000d94350bf6e800688a42d7211000977909ca001d13a2968, 0xc97c2c0036adcee9df3b66d07a89fdf024a302273294125a23893bee2400341ea2d4d8b1deb48d11c48000ed9cd398006d54a2944000ed9c3384000899c3384006d39c33840033d55529b88800da8a454880003c1534180b, 0xe8bd100d70b2dc63ea370b00089c059062d1d176d6d93ae657a201aa0b3dd040c3501282405a2afdb8908e8303da139493455dcc2a36fa1685eb85a9141e87c29edd84b10c2bf116d4e9df3ce1dcfc4b2b837dd14e481092, 0xe38d8ba70001da594b2800370594b28007bd41ad185b0b10cf8e800dd6fe065f120003b5f13e20002df8e3f28283378d6fb22cf89ee0817c4000059062d1d176d6d93ae6540d70b1fa6d282cf7187b724070b00002c83168, 0x6e40038e3726e400076aff5fe00180b667bedab73ba77cec01503f57e768abcd05dd10233870adeef6865bdc7c5c49ef0ebe3bb01c62b5a4d7094e16592d75fa775f11914c46000e381cfaf8001dbd3ba7000371d3ba7000, 0x6d4a81d3b016ccc01f3ee77be23374c2de05bfa2df0ddecffb7c8ce102f80468740b531e4aa9b11800076cc798e001d3be71dcc05b33df19cc017fbf3af30ce21859b480a09208db8549aeb37211a00076b726e4000dc372, 0x838817869a57bfba1ec0d034e001ecbf37de1377b982825ba7799a7001b9c59bea7de1377bf017c304a0e6e97dd010683df34e60a0084d001c4fb0800e38727b00003468190300048e57b8e80048e71846800b4541508480, 0x80269c78415816f68d28218241f8268ef042003666d5d9db50108210009c4e4a740d3056058234e2001eebf20d102466efb34813375bde196f600024740a8140076134e8140040182cd0875a2a7b2fa8599a72be3bf8aef6, 0x34e003606c14e20020f95fdedd838eeeb40c16a0d88d3490020a97f40bc65edf030420d784bdfdf32ed3a6efebec50f0412c99837253236f993b0487e34e0036b3120fc003757037bef60af6eb1a1bc0e371335106138c16, 0x3b11641580413076000d80489f7800e384608c00048efa9f5000ec3059f500083623600415e30c8c001137d6c480005a8362360ff1d2bfbaf7b206ec069e0117f800f6410834ddb2ea628743bc774bf64bd86df538e22, 0x92a69f75113624c8d032077d460b75ef6230d29f7ada069be5ef6ef809d7c66421a0eb6c93e26c39835dab8ecdd825be9a700091e024040009db78c04001baf7b3ef230d2a0d88da0c33206be01d80d77cd07ebe49f12bef, 0x7dfa0d8e364a49810e21c3d4c1d4006d3da5249f7800017d10b46d93ae06ba29ca1b88734eca531f41533a80af3b884641b83e6c19eda2d4469e15c2a0ea2964ab1ca49810e21c3d4c1d4006cb14a2940041fa0a8424005a, 0xdafa0f278f7232aa5666b19bf7e88610dd412480024721a4340071c21843000247598b3000276598b300024704e09c0027604e09c0000be885a36c9d7035d14e50dc439a765298fa0a99d40579dc42320fc1bd44cf4d8075, 0x5976c6fd2629240000d4b941f2e80f0546b76c65d000017b647b973d63ace156b614bae75e6bb974000059062d006ba29cae163710e716e89b676d1d732b294c7d05501a76400f4af216a19857dc499f5131c118b4aea075, 0x86710c2be0904f509174b92320782a35bb621d4006d545c8b800106016654b4745db4068e570b1b88738b6d93af294c7e9d9003d03af44a0a99d40579dc4232d16d7d441698e2d28670ae21dd40ae09e494ba2320782a35b, 0x3d23688c00002f6c81a20dd14b41953afb68e570b1b88738b4a5d3a63e404920eba0c8ccb97de5cc3a800017b64831d70345a3a29cae163710e4a531fb68caf16d3b24a4ac801e81d7a25054cea02bcee2119688d3a91, 0x9ed2ef984c50016027e73e9760000d00b0ea2ec7c0d920c5b8da18f9758e7a2968a8d2e80000b0ea2ec7c01a3683648316e31fd68461a79255836c92864e9126ce7ed5b2e8005aeb44d1249000412966509a70002f9ac106, 0x1763e06c906119b64946839759b8818c11c35fe5d000d06fbcd61ee9019b800609d6f9380001a0161d45d8f81b2418466d9250654ebc80c980000d00b0ea2ec7c0d920c230b71b431f2eab01a703c15262f452d151a83800, 0xe38dd5ba8007a3ae697ebb0c4adf99e094d60b224f0b00091c1602c0009d81602c00091d35a6b0009d935a6b00043086ea0d760020fc1b3819bb506b9000138e0e6e001c70e01c0001b5525a4b001b393c27800006805875, 0xea1d0a58f5a2f1b864af2535892ebcd6ee16fd5d3b016ccf9e3b3757bfa539bea4e2b6b20d0cbce1c2c000ede2bc54001b8e2bc540071c6f1c54003754a9a81ba8001da9512a0003709512a0001dadd5ba800370dd5ba800, 0x3733efad278e32977b3da297400351763d4cef9b0b98c97d9c003bdec4e5f25763001c71b076200002f6cb64689a89481594f16a78c800017b676b8f7d62f465d01a0ea2ec7c0d920c230946a2afe838aca784c3717a287b, 0x4bb20a5d01e39e152cc7319f92e80001a0161d46c8bbc99d087c08cea041b6c9289625e24068e94297792cba4886b358a78a1b2e8000bb1b23e2bceb100002f6ced71efac759eb6c9c1d46c8bb035933a14ba1f041b85b44, 0x9b000044cd89b000369cd89b0000818c11c35ff5b00003402c3a8d917741f267421f0233a8106db24a258978901a3a50c824ba840e7854b31cc67e6b3000068058751763e06c906119b649464cea1d0a58978421203474a1, 0x17b643a9280342ec7c0d920c233a17509625e2406b303c6b3474a19052e9e8b17e4a97686a78af29129785a86014e15c47468587726a2d72da9504769b0dd45608ed298539b82dd49be5d53d6157a9739babce600076cd8, 0x3441846507c99d0ba84b12f120392e8e942974d650d4f15e522482974f458be73c0cd911a161dc9a896970b9af7db53111e1600123911222001694d7bec44385800e3844088000d66f4683cbad44e91d5e95d2a00283e4c, 0xe4a58650ee44bb2082d43088f0af59bd103cc5f5b1a23590da86a784c35e522053a5f9cf03695e16da9d3be79b1b9c56077e9325ce8f0ad277b43a800600a835069f5ecf4f49e94e6fa4c0000bdb3acc0f0751b23e05d928, 0x9753e92e8be57ed78093562912e80010f2f5cf80a14edc88d083f260f7d146e3166bc04960236b992b0874ba000050838e50f7b900ab0f581728e8800017b640d0751763e0940d911841a83e4c975d43a14b12f08d24068e, 0x41d2e66c00021e1ec0a234dc830c72907e4c7479fcba29c5ea6c19d3a2003a2cd86bc04a6c0005808d874cac9b00003d814469b900ab0f5808daa64ba00043ce899d97474400014dc88d083f261ca43c3da1a4b7d14a717a, 0x62d2ef4a000017b67724a24408d0bc210e8a96c0d0f8e49cfe6a4ad31e977a134dd2600005f454b61d40a812db2068839283a230c7294129dcfe8396e47b933398009112f8b9e4c0013625c9739107864651019141c000c1, 0xe0c9f53f412d2a003a3ea5c6fa99eb69400091d2d25a0009d92d25a00002f6cee40ea0480d4a24205e11a220345a4f4a0fd17c3739fcfe6c85bab5e93001a4c05ed9dc928910178421d152d87502a0900d4d431e9767f34d, 0x33bd9c001b92062f89a48c2f478799d0ded0000dc9039b1220f0c8ca20323b38006e65cd074fde8e00005f454b61d40a824024068b718f3c3cece2f190001d720a5a8ed90f4a6b371b913858001dba57598007e4f7604c0f, 0x1dbc1bb600083707fa376ac8bdac0071c35bda80000b4b61d40a8120343f45f0dc6b04d10d8d9e33d1fb423d97c40c60daeed00003a8120343705f0fd02a4d005a5b6b03678cf47437d17b3d6bed0000819b9ece4d3b448c, 0x35dbb3aa5dd5bdbd1a1a20b55af96b64edc0005f20c861dbc00768017d152d87502a0900901ab45db7706e1a05d6b9d9e1a21db80076b600d995076c164adb9c3f7e0590d5c6e8c89d1bb68001daad95b0001da2c859000, 0x91fb9f730009db9a77300091d59ab30009d959ab3001dc005a5b0eaa8180476ee390f4a5a371ab23a46c3ee400180b667bee9df3bf583432f38771000fd60d88dee00036a28b5160010c693e161d720853017b6772012, 0x4804b516754bbab545f6f407d69081780b4366d8c80976d90dcf6d56f6a695b02c9fdc8c538cc6fcdf523aa72eda32518a001c71b436800106c3ae41c87a5159b0871bdcf226ee314c277f98a00091f7feff0009db7feff, 0xedc6d1ad98aa05db7b976f439d091ef47436366b77743140020fc1b67a6c25f488269dd00018a035db8da7680eb90429a18017d152ded94070c06c85a9f5dbc0001a0ea057b735b369da10c693e179042980bdb3b93a2a5b, 0x1c32aaa590beee0000d07502a8f405ed9e483e0090fd269cfe5f2902063879d77600002f6cee2034843b7f3feea00005ed9034840bc34dede0036aa4048000005ed90359d45f203edc0010c693e1602fa2a5b0ea0540901a, 0x439d1c0aa3de1740b92641a1a6e4c2f776b7c7b9ee4f55edaa3b071c87a51c238dc88e172ee546b2e0b2b6560003b5acb590006e1acb59001c71acb5900091d57aaf0009d957aaf0000683a81547a8700900bdb3cab9d2cb, 0x3540bb6e564063f5a856542195800218d261d405a5be8bc2e8176ddb262b920f8c8214c0a812035a890e74247a903a3a1bdc5b77bad67eed959480c169bde0f76560012fa44134ef000005f454b606ba1057db3b883a812, 0xe2fc5c006cb13626c0007502a674058d9c8215c972af6d4a8180071e7190f4a38dc88e1648e5439dc64003165977472b0004301d40a80bdb2068c50f8edd958b71b4e3280c9a18a00002f6c98ae483e10c693e17d152d875, 0x25ddb9882c1ef32ac88111d4dde800567431813bc800c822c9f9f6c6d5db9fdc62e1b95d18f7583590caebde7b258bb70001dafc3ba800602d99efb00540fd459641dd28cb74644ce02d78bef62c9db8000ede2fc5c00089, 0x6d4fcc59641c87917a3232834fee3170deeaf78ae9627b25880000be8a96c0d7421b31f36cee24361d409675439d1f5124002a8f73998adc8093261031823849650db02841add6ee7b60f9219dcaddb78cc278920984dedd, 0xb135ebba210520592b750de49cf6e12afef793f8f200c09dec0000bdb3b8b39ee4d44c4160f7995644088ea6ef6000858e619160cb2000c83dac593f5540c05b33007be58bb52318b718b3874616bc5f226f62c85880076b, 0x735b77050570e2eb727e0c708e17bee5d0a0b2bbf0001da1402800037014028000e38140280000b20ba0bf7d00159e5a77c223a9bbe00096959c8877c0001d40a90b0163676cee243604ba3ee4e8a96f2081ad44827b7162, 0xed1ddbb7800017d152d81ae843650d8750259d50e747d449000aa3dce662a3e77a217def49f6fedbdfab71b9207223b7800ce7a4c05ed9dc41d720f24c0759f8f77c7e6da97faa074ec01f3f38c87a531b38de919131c08a, 0x638c5b02110956856809c3389a9888800220447531100001d40a824b0752d1177e0001d40a82402402f6c81a1fa3739fe03420a43bd520eda58a5177b0007e8f7510ef400005f454b61d4096d90359d50e742e8e86f7176f, 0xdb206bbda038f8824b157b420a4356ca9a1b3e965f3d62dcfa7e77f00002f6cf241f1dbf3998adc9d152d87502a0900901ad4486f71767ef680e6c47ca0e827b71621c35ee0dc1f421ab654d0d596b48b9996efdcf9ade03, 0xd0634f6e7501863979fc7c9432a0da726a926699e8b27eabfd50780c499ebc0bd3cf7a7c723d28c59e7c16240003b7c1782000225f1f820003b4720e4001a7b503d2f0200076f80f00000dc104f000003a815abe0900900b, 0x3b7c2f85000225147850003b6a8f840003b5ad35a0006e1ad35a000139ad35a001b4f6948590a00258cb426fe0c006a7e8882b7021a9ec91341b02db9d407c724469892588fd17c370ad72a334ca10fe24001b827b244, 0xcaf9c216bfb2bb04bc1775543a1a663bdf0e001b33017bfdb3742a2923505cc786000cf4597805ff945ad784dd11ff74b488c5a1c727850003b63fc7f000d9980bdf541db1fa8b2caf9c1fdf84197e1681d0b1d6e669ff84, 0xd07a37c4688c96ed5c7e92f12001a43b6c3be20000ed02c058006a7e89d427b6dcdc1e0f983541f091341b028d634c7e8be26e4d2a4d022fa7967e485425cc9004aab4ecf4808b27e6fd7b636a540c05b3476acef7fc2f86, 0x6ccc05efaa06d5db1fabf3165a0fc3657ce10b5fdbf72bb04bc178b543a1aa03bdf0c00076f8bf1600044efcf160019eb66602f7d5036aed8fd5f98b28d7a0e42a00f0be1b2be7085afecaec12f05dd550e86998ef7c5000, 0xd06c0a358d3ea1b831268d03a070933286a88db98783f0f1f250ca8368794f0aaea933f1bbb3d202848593f5ed8a8180b666011d80b567b4ef7fc4f8a1d3e16c20c4533e1b1dafbc7ba61c4629c34561eaba9ce15040e800, 0xb0bcfb5400001be1f546aa01a00356017f0e00062218ace4050a5a9186a63120c4001cc0be0e9193406c2f3ec480010c730db92d240a264287ea8097c001b276617c2020027b757dc581062000d4e3e3a220a4353db6e244, 0x69ea7dd344284d04279e59127964006d39e73cc000c8e6484b6f854eb173113787000fc9eec0981fc6c9ec1e6c6d8b3c362000139b1b63001b27681a03400014c0c8e648482a5a7a9a89ac25cc663aa8006a7501cc14c4fc, 0x191cc909054b4eb032cd08384406a6e59000151606e4834f77833f28124f60f082829ba38170d7bc32399212dbf408346fbdfdbd8aebd92de64207bffd093db986dce365e0fd1bc18be1ea510e384d88dae786c321e4f86d, 0xe05bfa05f0ddecffb7cbde2ba338409907b2f811596fcb2c147c7246a929f552364686828419aaa1528da8480d814c1402a008120003e07e4f760493d83d03f8db7b82845b7dc4288a1c02460d9cb432bc38b09000342298, 0x7bc1a114298e36def7d8c8e648482a5a7e48d53551a0a16bec23dbd88ace036d842fcc74db58208e000271b636c003420c8e6484b6fcf6e614090c2987e4f7604c0fe364f60f082829bef87068e0c152d3ee883468dfff0c, 0x9edcc28146f7e4f760493d83d03f8db7b1050537df0e0d1c182471a100fd1f7702197545144127bd40d5441108ec1416ac835c5f8db57eb60c8823800e0cf75f940927b07841414e35c084040f824aa208f0e7e832df7551, 0x3b8de1d54f5a7f9e306ba4710e3b2d89400032399212dbf3da37e28530fca0a3dd8124f60f40fe3645b87068e0c152d3f1a100fd1f70cb2bb545f83dea07425ee1fa0d91081689460b115aa1a0f0e12000684191cc9096df, 0x8fc1c221053c651adc70940019d1f93dd8124f60f70e7e905034706e34fb9140eb10032c64732425b7e7b46faa340def40f8385777e634e21a13986dce3645b7d8545800b5647878846b8871c2eca14c0180490b21913632, 0x191cc9096df09ed402a742d0bcc47e9b4290c36e62d14dd286be6dc6f0003420c8e6484b6fcf6e61b7237a987e5051eec0927b07a07f1b22dc3b8371a100fd02441c7dc32caed51c68fc37e5097b85e0cd1fa18a251828f8, 0xcb396f982f9000a6064732425b7c2a5a760bb916078721c70bb2cd744c3968065b0015e792354af76a5100e51928525a65900013d4c0c8e6484b6f854db8be6bcee41f1c91aa4a7b528d9377585f200392354b533d400298, 0xdabb590ea1d00196f3c3616ba6da4fe5b000139aeb5d000fca0a3dd8124f60f40fe36459ae1b56c127b2d8000a8a606473242569c27da9385b7e7ad79db9b9160544eca811136590001506473242569d4c04f9ea80b6faf9, 0x1cb4032dcfa43a16b7e44be639df3c35c6c127a661c77e0f7c670de81a71c003f27bb0249ec1ee1d050347066c2d764fccde34201fa2281975446ebdea2a0ff988009f41698e43088f12c29e2799e23b7e000da733e67800, 0x6f620b87706dd1048407107e8f69540cb7f1046d25a31d6c89d02c8bbabe400298191cc9096df7e4f760493d83d03f8db7b82845841054b4e13f471cfe4a809a8378ce93d57cd796ddb72d490e385966a12364695125a128, 0x636c15bc000dbf69c06273e66d8ba5b60001905eebf28124f60f082829bef87068e0d87dc6643c3ce37a4644c40b6b4acf55f3c0b7f71a4e7bd9ff40bb463b9916c3740b22eea73000f7604bf28284f60f6fb0d0b6a07f1b, 0xb4f9d0067334e6d8ba5b781f0d51fc4a746c8d2b3e59001b91605f67f0002bf21dacb5891a378000a6064732425b7c2a7246dcd81bc3f09f55f8da360000dbb9275d62cd5582ac07e000064732425b7c2a7422915fab1316, 0xe6484b6f854cb3d0b7e7316dcd551b78aa9b2b087355001d0968ac0a86c14da3169f5e2800742e62866b12c036852186cfa6aad54004ae433589fc148e620036b6d5b815090ca190003e3923547f129d1b234acfbf0006df, 0x812fca0a13d83dbec34355e7190f20a98191cc9096df0a969ed4e95c88e3710f4295d9647c4a7581aa9add65441612c175d6aa00064732425b7fa1054ac46d1adb0d9f55218b2c0b9996400621c3f879d9e210019054c0c8, 0x1b5520a41001b2c518a3000d830fbb4c420033c3606c00033b61f766d80003f27bb02607f1b27b079c634ec86d5400298191cc9096df0a969db03556a89cfa137895c9cc00742291589bc000ce89cdbc3624e6001b03dd, 0xbaa45800355c439df0fbb3c3cf773a0a36c4fca04c0fe3690c9ec1e6f620a0a6fbe1c1a3836450dbd1a31c66dd1068d1f0cdd3c0b7f40b22fc377b3fedef9677c95d19dce5ecdb97c161d158900e15b448000ce8d8120e59, 0xce8a6064732425b7df93dd8124f60f40fe36dee0a116105bef87068e0c71f20a7301890daaf33c4387f3bb6276628fa5e1ee70240d6be17fef5f7bf1a101c41fa55c22fc0865aa87b5199145b88236e5ef0eb0c00ff9cbce, 0x6f620a0a6fbe1c1a3836414e6031aaf33c4387f3bb62767d2f0f73835bba20d1a3e19c0b7f40bb71bd9ff0ce1ddce6dcbce670bd2ea9ad000f75f940927b0784140f8281a38371a100fbb812288249f5544f6823ce4d6800, 0xe0c71f8d6e883468f866feb47bda080ce71b4116439160b6adb71c7000d8a7b46f7bafca0493d83c20b8740f829c19f7702e11ba2093df7e86d9ed0cbcef40d7cc1071a71c0011653032399212dbefc9eec0927b07a07f1b, 0x8df4094c3f27bb0249ec1ee1d05383054b4ed427a9c7451c68403f47dc32ea8daaa126f0e3800c50f75f940927b0784170e829c1b7441ae056ab869bc7bd420f3228000d8a7b46f7e4f760493d83d03f8db7b829bef87068, 0x320799ecbe08851b28416f2f0668fd1bca94d88dae780e917539b055800c355535ecaa8913255be2120000c8e6484b6fbf27bb0249ec1e81fc6dbdc14df61a02a5a76a81c3c3d925f6c76ded840c29cc000c8e6484b6fcf6, 0xdf61a1aa070d551097d828a1845c003f27bb0249ec1e81fc6c8b1ad09e32399212dbf3db981c769da1237edca04a6041414df7c38347060a969f14048dd1068d1bffe19ba7816fe81645f86ef67fdbdf7cbde2ba3387706c, 0x8f8a04a6e883468dfff0ce05bfb86ef6df2f78ae8ce320799ecd082de5e0cd1fa379542a50c536a1233c60dc38eb88bb05581e1c874870db10a3609108e0014c0c8e648482a5a7a106f1f06df7e4f7604c0fe370509ec1e, 0x33a9c06e74d0634df941430291b870681d2326c2ea8e64848646aaa972a8d0104a11994cd362a959d423e76cc8905f1bf109000064732425b7e7b730db940a37a18530fc9eec0981fc6c9ec1e1050537d868e0c152d3e84, 0x30067922346a88d86204896830c72917a9868137485b088000e800334bb0821a04dd4208b800129d59aa104001d659f0940009100c684e60067418d31d232424585425cc8644aaa96cf4240001da1202400048806398684, 0xd06c0869c6b03bb840b818033c911a7306a88d8626840903a464d85d5161109732191aa9944aaa9668313b3d8d1e1a3b7850320027b30296830c72917a9868137485b0880024000d4fd110521a9ec91341b02db9d400e817, 0x1388010000190721981566c21c6f73c89bb85cb09dfe71c002471722e4002765682e40024710620c0071c17220c418008ec074c09ad00060710e773020030fe1e766604000ed6aa074006a7415d107c21a9edd436e244, 0x5b104a6d8c085b408f68c000091c600c000091d6cad90009d9382d900091d6c2d80009d96c2d800091d5a2b40009d96cab400091d512a20009d92f2a2001b512f25e00136d2aa4643b529398009b77212325500091c80246, 0x2e20020fc1b43003c0380dce830d33c7394471dc661f6c18873ba73544ad16c5021807b77c6ea80e4f8b8cb11800020deffdf22cc607015b29556c407e0e9089f4b11800036aa424840036b31f5b20037c8b3ddd06fb9ad9, 0x3c29cc0021e1c29572f009416c9f70ee09503f45f0dce549540021e1c28287c6e1dc12a07e8be1b9cee8172b0264d0f0c8c4aa0000c80701a0380600f4143e39223465438593b5446d3d90c56735a20c605844dc326a6117, 0xcc2e8539800e8906e0f9b236398d2a800e386c4d880009c6c8d9000033904b8a55d060218120a9ec5c4006a7010020000e143c95539f246c997905ee1dc1526540fd4aa000048130288287c6e1dc136c7e8be269cee8148c, 0x6faf8f319b2475069fdbf1b4cb6df18001db311f88004abd132f1b1472f5df6cc306cf8c006d54728e4000ed69cd38001b869cd380071c69cd380035b291731bd80017c372c3355001a9f0831f000957a22736b2be400663, 0x8220033aa1cb0cffc0021b2e3d132f20b00e06720b027c79d50e5867c60010d971e88024043270339058167e00f97905b550babe58fa55600a81faa1e1c202d9500a9510d96598f4bab467bb166f77539c6436f8d39c6e44, 0xb995b40054b4445eae650121c85255d6d000d910b5caa06001adb6eacb310000dc62d2a16598f5a310dbd85a7de7c8f71b9a0a84061a67531595b75cca96438bd4aba02852378006aaffe5418f4bb3de2185a7de7c8f7524, 0xd506c91d45b8c46c77ba41b25c1c00255ed82cba2663bbc6c72bc5bd50002378be4bb2a2378008dfaa2540fda93ca9b246f00063d68d6da0a6f0b399ab95594a46a8000b4565a1018699d4c4c4a075b6b6800adb52ce1222]
private def sub_c_0_3 : List Nat := [0x47a8fcb74439ceb2d68caa21752ea6a16032003a20074399d52a809011c1e738fde557f1b24e70003b6fe5fc000226fe5fc0002defe5fc0003b673ce700022673ce7001b4e73ce7001d1003a1ccea955b53f3cbc82d0d8a3, 0x8d3920bee8997d0df5a9f65ce54141d5bb9133ddc2e205412316b26f8c00354515d76c217100086c0ce412e3d1003e5e01602005009416ca870a1e64e955503005f2c7dc601dc8783df1b8dc239116408a82286237e75, 0x9b9370000899b9370006d39b9370002ec62d77efe000cbe86c098143c37718b5df9f9cca37800cbfd1370a1b9edb807c019a042fa3e6dc7c604009814eb4a22ee59362d0440021be488d1f18126a8d5aee17118699f56be3, 0x2dde8bdd7e43344170e81f050347067ddc0b846e8824f7dfa29e7b432f4f5095dc1a000019cbe86f2f7441f1b827b6e1431044da46fe488d3936e44cf7739fe39bf8f4408edc99d1ac29ab786177c2d2af9b9c1c000ed, 0xe361a3814de9f9ba2cb9e4e6200076cde9bc001b576c16595f8dc7f142df725f1b0003b78df1b000fca0a3dde0dc6820d3ee360023b36aed82ca8465f4361b429c852b364c34657dd121d527080003b643c870003b434068, 0x971d64000ed9712e00044284c24fab000dabb5911a2300086f2f819c7207a840c99ec0476e6837a336eee5dfe62cf535d49b2683f98800cbe86e7b218e110c39885ae620032fa1b9ed1d9b336aed82ca2144484c1c447618, 0xdb8d511b1e5ebb421370c9e62add11b1790b863ab6225db88ed390c21ba8208800b9953511e2300091d76aed0009d976aed000860593f37eada980b668ed88836f598ff83b3842d76657604623eeaa8da74b7c440011d398, 0x885cc6ee0dc62de17ad732b27c1c0000a01197d0d8dc62d8e7ad35b9f7724dcf85001a9c1636a540c023b071c1f98964731001c1c0ce5f437d107c411dc13db709b48de86392234e4d594cd6e44cf7739fdfcc72f440881e, 0xc1ee3708ac8f1577165a5dbbf645110e6e670440065f4363718b5df597ccbad593f14000b721ccea86fa22555f3a9f2f00b0100258fa0b03b64548292a0a6f2d2da929082c00411d4f90405008e0e0672fa1bdc13db70853, 0xe620032fa0bdc286e7b6e0033a9f2f00801590429c42e63e2aee7070010440ca1be889557ca0bd4e02005009540c018fb3171990f07b8dc22b23c55dfbb8b2d0580003397d0dc11d4e020057074aabe505aa0600c7dc6643, 0x417b827b6e1e0e3e398ddc1b9e3009c6ff151f0086dc4160032fee1437cc6ee0dc9ec863702341cb2c654edc33499efe6417a204429ab7c73d6a221b4b2617e81495513e30006d4512a240065fdc086c0a1d1469b9062ead, 0x283cc40065f437ceea4cfb41dc1c006740b48750c00701a8d32fa1b8df904061ad0a620e18246e7752a7daec18377e6f8e68de00383a46cf09180071c1ffc1c00218e6177d762aeaa11bc006e45815320880003397d0dc11, 0xb48740db54e483e3a24428b9e363588e43f89c72b1c127612190c9f1c001b5071600f473a78c749a834fb84746be306bf70e1c377cf8d001c7038070000f473a678c1ce8dc2ea0f18000768fe1fc000dc0fe1fc0026dcb1, 0xb5c900db5446c8d10c5671f09185976c6d4c05b30fef1c14c36c6bf1e1c5ad23ac17151fdc6269d95d1cc5bc1be43c8800e386d7c8000cbe86e7b4766ccc05b576c164f463fe0ecaf0b5d2068b2fe3c0000701a99ccd674, 0x33fbdbcb80033a67f4f99f000d691d60b8c52d9a723971f837cae27f2c001cc640755e54000ed96d2d8000c31cb613ca000969214618e5639613c980000fd1029f8d885e480000701a99ccd65f437d127b00edb99d1e8b17, 0xcbe86fa24f643159c7c0198def440701862fb71a25dfe0fcc523791164da87f54c3409bbc946bf263a7ca7980db10a2e44511c24f13c6f0011af2fa1b9ec863cb47fc1de5cdb4fca04a27cc000600fd45947fc1d9c1d215d, 0x46c8d32fa1be893d90c5671f19d1763d101cc5d666dc164fcfb636a5fea8180b666011dbc77927be1b635f8f474fee3170dcafdd77cee819c1b37f40d7c00102af8e001c703606c00082f3a05a43a01c06f24036d511b234, 0x3b5a7b4f0006e1a7b4f00197d0d9fae653f3cc00000e0373a65f436c5de8f301cc7e8067643dde440020b00e0340df24468d511b4118df97d0df449ed9d00cd4cf1d77d8bbd1ea7cc00678e00001c06a67335c900db54, 0x41601c0681bf1c9b8d0724468d511b4118df9d02d65f437d127b218ace3e00cf91bbfe61e880e030b336e1ee164da980b66f253ee97bdf8d7e4c6098e1d32228179417fe6436f97f2c63800366602daa214530e2d3fcbf99, 0x3409b8c7508186deb922346a88da08c6fcbe86fa24f643159c7c019f22f44cef329f98919880c35a20c604b428a3000000701a30f9201b6a88d91a65f437d127b218acf9d18bacc35bb72512ae031e494821fb26a67c8800, 0x41dccea590c21ba8086000ce997d0df30444398061ade66a8ac898e00082c0380d037c911a35446d0472fa1be893d90c5671f19d00cf8e3409b8c7508186302efb177a3cc07300c35b37c419459683000020b00e0340df8e, 0x8df4acf71f2a11820003006cca817ff6c1640380c3447a39d35069f696e8f3c676c39835d9ada5b6f35ace1be0582f2438060fba3041b68de0038e34b696001e8e74698e933c677c3ae8d6d69ec32f2886800cbe86d51591, 0xe893d90c5671f19d2ef98e7a20380c223db8d10860b27eaa8180b666011d9efe089f76479e90dd411bda5ba38f99e33b60d17ea352fb59dd102e966701d643000476600a8007018688f451180701a06fa229052483aa590d, 0x5d86779954c6ef3f0d026ee60030d6f645447bac8d08520064006747a2b31503004bee933c677746b734f3f75ee97c006747a2b31802a0d41a7dd1af8cf19d9fbadb4be0010580701a06f922346a88da08819436302ee65f, 0x8641b7acdd08ff95d3c80000e0373a65f436a89695919f4302c1290d0643148e274160036a279218001238c01800038e1a8de06d8dae781800032fa1b03282f3a00701bd107c01be488d27b35446c862b3c111817708625f, 0x43797fa24fca7adde0881941359c7c683018967980f4945e5074a79c11274314490e3e3b2bcd3bc2df7c88001db34e69800dd147d3f78e000dabb60b24361921943a0da18897759ba11ff2be08000dabb60b24371ae42864, 0x93e001679925ad2796780000e0340d8e96d5db1fabf316486f2ff449f9c911a35446d04504d671f09647a279c11274314490e3e3b386572bafde69f75f17acdee51e0e18200036aed82c80380d036d511a236e49531371a0, 0x6ee06daa23446dc917654c82206504d671f177105f91ec87b967f3035a82c0076c16401c06a1b33b97fa27329f8cc40db544688db922eca986829eb7741359e8e5241d38200eb60c439dd67bf7caeb5d6849f59e00076c9f, 0xcbe86e8e791180032e42591e8a8a51582187e440000701a86f2ff449f8cc40db544688db9254c4dc6829eb7741359c7c2cff220312c8f4c1128bca796000715951eea49e440073035ab3c0000701a86ccee5fe89cca7e331, 0xf220000380d037c911a35446d0440ca1b4160380c25f4b3772e6a444160000ca0900e0340db5446c8d3925671f1d132fa1b5d86779954c6ef3f0d026e66282fcb791e61904060834b4caa517944160000380d46806f3a209, 0xda7382700002825165a7980000640c00e4f08240380d036d511b234e4959c7a3d14170447c744ce997d0da44bb977e7dd91446adf9eaa28d62c9b52a0602d99804767be4375046f746d2e3e678c1a2fc51b59473151ee070, 0xe7be673c3a451ba8204384def835ee0708471c84279a001b2c420840019d1513006ccc055036aed8fcc070f47a201c7c744746a3350412748435a642dceee323fbb4c16d6bcc800da8a31460001db3827000011338270000, 0x3dc7cb9ed24f323a73c6769472d1d228d5b69b861ea0d3f021fbb84deeaa30e4b779abf6def9b000f440c8071f1d110480d036d511b234e4959c070f48d69ee08818f313812ca1bf237353c20bce997ee5b27bbf64511862, 0x51b65fce000540da80ca0900e0340da3446c061aa724ace0387a7986889e12cbd18223e3a2674cbe86fcdcfb43c176a5c28f321c73c676748b6f2a4d36fbe6c003016ccf7d802a05fe01c0681b6a9c92b380e1e8061e8e74, 0xf35e6ec885d10e1c7c678e74995f2a4d36fbe68004238e421c438007a20653db6aed80600727841201c0681b6a88d91a724ace3d2088f8e8997d0df9b44777c2ef9c0e308e39087f360036588710e001e8e74cbe86fc63a4, 0xd3da82f1a24678e91a6578cef5356aa24000c01b576c1641c51d4237f718b86e57473be62d86c10334bcd8006d5db05901941201c0681b4688d80c354e4959c070f4f310452ca1bf237353c3d14163e3a2674cbf1ae7027b, 0xdaaa0c8bdc8470373b870456e928f6a0d3f791d1b4b6788973b54daeeb4d12000600d99502ff6d5db1fabf31640387a3d100e0340da36ce886f7441a8b71ff74f02dfd02e3170ddecff91cef97bc574409907b39d915ba3, 0xf23472e6a24544302c8b27b0430d33ca24480000380d037c911a35446d0440c80e4b286fc8dcde8947104d671e8f45058f8ce82c9f9bf5ed8da97faa0602d99803dff35e6d12670caf0b4aef17196fde69c08deddd605f8b, 0x4dc53bca4df654cf741d491a7e70000e9193613cd000cbe86e7d582181e440000701a06d048e56632d2ef8e9192c9c0668409f6160d000d4620d1280000e0340df24468d511b411032826b3f44ce997d0d80e0309647a278, 0x165e3ae8657f3c001802a04b3ce34af9d0003b74ae95001904c0e43d2ae37226950008240380d0368d91a56744be73ce000f389652d641f380000380d0368d11b41141359f3a65f437bd60d791ceaa8a50ddc48de68824b4, 0x4dde50d036a219e7eee5df31d473044e60e3e6e11ce110821fcf800d064300679d6d401c0681be488d1aa236822826b38f8e8997d0d85d605473044e60e3e6c43ce1f3e00341f9ded82cbc779ecaedf6736683c93980076c, 0x822826b3e74cbe86e0d6f5f344125a1a04dc53bca4df283a0fcfc854f2803d018ebbe63800757638802ee7a00008910de5f00fd100c80d4688240da36e48d52b3c114170687c79cf3bbd7cd4b429d37ca080c09f4f741904, 0xed863b518f50186b70fb60c43d4d3ce77340d8bcfb2765560a92298521de8c7000cbe86eefd9144439b99f9f000a3146c126c400076b624f2000768f51ea000dc0f51ea0000c807e883e006f24036d5105a24f39e751a236, 0xe0340df24468d511b411032826b38f8e899040700c65438505aec33bccaa67964dc8952d79494482c00236cbe86fa9cdf4dc42c730c8b0a82c0000701a06f922346a88da0881941359c7c744ce997d0da0b449e70593f3, 0x6d5823c06659cc1c7cd8879c3068002a0ed8fd459683605e3a73670caf1f09dbfbcc9e0a73000ce88740380d037c911a35446d047a2209cbe86d7619da99541bbcfcf2c890d02d262fe6a4ef96001b8998b059f9d1112000, 0x36d511b234e4959d05a591e9bd60d01864ecabcd5849469b9058000328240380d46806daa236e4959d058f44b3bd4c74111f1d133a65f437a1027d3df2d06aa6f9a3409bbc9cb4f28539954dfd064302e8d360552d9e8b2, 0xb0acc7040000328240380d46806daa236e4959c7a259dea82cc74111f1d133a65f436f440c3174f177ec9cfb4f69acf71f28d62cbb636af37068748c9f35e510f85f8621b63fcd3caf398004a3f269ba0d0000328240380d, 0xccd9970e3b4298003436883efe4c0001941201c0681b6a88d91a724ace3d12cef59cda1027e089690447c14e9466833a18e4dde518e31793a6766f941d07cc20d20be8886c5976c9c3e6fc779ecaedf6f0de10003a464f9a, 0x9cda1027e0896928d377946386820d14e43797fa253d4170447c31793a6766f941d064327dde167b52ca66ea226c49f5175ccb7fd8c94c00091effdff001d86ffdff00107e0d80701a50741f1d2bfbaf7b7933f2530a1b7c, 0x3dcc64d6d241d2c724eb1900068104a254b5bd6a879a5a52758c800cbe86eef99de653f0ba80041601c0681be488d1aa236823d100ce5f4373982794cbbf3f0ce94c0019d0c700701bc900db540328251b234ace3d12cef5, 0x6504e5f4379d00380de883e00df24468d511b5678226390594c01c030bab1744439998b19ea737f999a028be627d8833ddcf4d6f3ea492758e14c00003007641ce88750480701a06d1b234acf97d0daec33b533b21a0, 0x605472e69b43cbc992d549e5466933aa06003c944524f35ce10064393ae113eb7c0c421f29c790e10680065f43602c09024e8863b99d10e78c640021b012050080f831d37eee0e14160016598f4bbb7e7d0b4e88d6ebf18e, 0x83559d13584f2899e735ca83400168a3f9535287ece6000cc4a6316c8206504e5f43706a3ca5544a96ba1482deb2879fc1a0000758fa736b31e4003311cc888a6316c820672fa1be883e0c710fe8537eee0e1d064302e8d3, 0xb4e06504e5f437069aa1c229043804216bc32092ead14ab60a564794208feb2c1a00171ee432a33499e805e1000cc473222298c5ad3c1a4208d3cd584010899951a29592a968903b8f52dadc1a000888735a76625300ca09, 0x4179072fa1be883e0c77429f42f9f1c7c60434741c88e7af8c0014c62c888733190328272fa1b835c91b7107011cf799b64a96914d121eb233ef3aa555f3e0c593016ccc7def8b86320036624548a00198a221cc5318b319, 0xe8488f99c1a9bf3eca09453dc7ca562d1bb9cec6e75d62e6d292495664c640014ccbe86d8b2221cc82d98b193f5cf8f0d207c602399f3d8356467da5d4aabe6ee2a06011d98fe43c1ee356461141600070a1e9550680014c, 0x446adfa20f8e488d11b354e852eab3b19bc2c9c70dff90463d688dc8f953479a0b0008d32fa1b9b656b9fa67bfe0032fa1bbc2372415dcbc20010de5fe84f8cc7ad18f953479de100197d0df5ae633ec79f3d7c60010de5f, 0x3693ecf71f292b491995e1000c5fae8dc31eb46a619a4cf78472b3292b7840065f437492c21f25253eef080043797fa1236468c9d950e1bff208c7ad11b95324419a3e54918c800c825300ca09cbe86d05bd101404c08815, 0x33a531658e662d9072fa1be883e1b8f42bb978741810604bb392234a39c9bcb00038add39d8fdbc20032094ccbe86de880a0260440aab7e883e39223446cd525d319bc320aee31900086f2ff421b9d758bde19b78e7ad141, 0x58ce891ce6258e8ea03fa300091d63ac70009d963ac700091d632c60009d9632c6001e858fa736b3e8800300540e3321e0f71ab2308fa100087870ca81fb526e4364f3c00320a555f2c7dc664371bacf2279c00082d8cf32, 0xf2c5eb9f41aa964d10b4a8b98b47d200063397d0db779f90690979600197d0d99de653f18c800c825300ce5f43682d8cb16597e5804009662bb3ce742f3d773d125acade8d8fb8cc86c21c6a7dc889f984c124160032f273, 0x1002fd30dcf0bd74c7ad16f7e9dbbcfca5e8494c173e7a7b8f95a7954db902141acb20041f85001cf8dfdc942de9c00319cbe86e417a52f5cf8f0f3da57e9800319cbe86dbbcfca5e84b9e7a5000c650de5fe84ca870a1e, 0x4063cbd5000632387cb17ae7c7860d73d269223d4800e88c650de5fe843e0ba90f0287477273e3c3c911a474d5b724094fa2066e46e488f500010594c0328250d80b01002bce319f4977fc2fa2f0a0000531943797fa1009, 0xf06894790b2ed8da980b6665f208c7ad11b9d76a6584334ca24a85a84e1c7c765785b7920434c4fb917d50001cbe52c175df58002d38d3a97d60791a0f06397ca79a401277d58002f5cf8f0f52a9747168a6e1b9d77ca4a8, 0xf31e0c72f3fbff1f0c7fad00086f2ff42bbec9c70b2a9bf7fe4118f5a2372e647c1e7eac0014c43797fc2f44e843e105e410328258cfa8f53a0c080121a6c0b9223446cd5257411f54dde7e4df4f68494c288b4feadadfac, 0x5300ca09cbe86f20a0bf0bd107c742f54f440981102a9ef923549f92ea577abf5a2c9fab00f5d9153f385dd067f386f62ba82c00366541db0593d14fae120469ed41c097bfae00086f2ff424132b91b234c8296841ef5, 0x8f9284c7faa0005310de5f417a9fa27421f006751a5941204f92234debe140f2366a9e0c72f9ae7f28e50ad1f0a00104a59d47a9d1a6f543797fa107b4f1e15018be1b9cfec8b27f0a0010de5fe84394a0f3fbff1f0c7f85, 0x9100780071c29a53400725437d132ff50d1dd0a47ca190463d2ed98027c925701e4f06b28681e0000340df244688d9aa5672980032fa1b032824a620bd4e9643dea3e883e3a178509fea85f0dc9053eae69e19f9cc00c800, 0x28040a6a0bf52384734df33bccaf0c8f00086fc55dc4160011b65f436b2d68f5329a003a265f437a3ba8725299d0a47ca1a67b679201e03c0010df44cbfd439294ce85a3a47ca131e0787c2344072bb7ad6529ba0cd6141, 0x7eaa81802b6e70fef21f826f9a195b00043797fa10150240934a53d8ecd5501ca129c63d65b5e6bc0038e243486003a221bcbfd080c81e1f1c911a4aeaca054090241fa6d29ea033a253b98b5e5976600021bcbfd0809ed9, 0x6bcd7800276de4d78007441f00640f48fb3090fb581dedad791b2b656c003a20f803207a47a34b31db77af2443797fa1354f0704472f3ff34ada51ad156c003b5c8f46886f2ff42e637fe6701156c5d6ee31656c00341e41, 0x2fe2e4d2c02b318e31b39a9a182a1e3ad05d8321e000c83b0321e44115d21036f68362360fee76bd01f7fab3353be6030212ff002cc638c6ce6b053ad9ad0f81a43e001c907c744cbe86daa3f899d20968f5db8766000247, 0xe883e247a34e4886f2ff4202a04a1f57b18699f56d8662dea3d4c3e0000480af441f123d98b27f510f80001eedd07e0d9624368272fa186ab9047c71d2bfbaf7b206ec045760748c8990cb308a4630fb76eee043011ecc07, 0xe8407b20a366a9660c482780ed79b3eed817c0c6640d7d73d6bda6e514396a6586b4a668da324a2cce430c406480038185c6490f59200018699e54d4c5a2fac002476ced9c002766ced9c006ea226fadb3f10695059b3800, 0x4dcc900033164e5d55b0000320787c744cbe86e47ab6430825aa962edd06e0f88d879ba889b1240e58df56f6230d2a1f59864990f9c40082bc60b180083fba903ef623081b75b1230506cc19137d42350de5f6aa8d392744, 0x1d9d32fa1b87890fb59627e7db0d681ddeb0f5b0621ed59dc483621200007689012000180b667bee9db576c7ea2c9f0c5b7b59c3a342de243aec435ab9d0f40000de485310c209b84c921e00046dd132fa1b4cebb27af53, 0xed6d8310981c419dc6ff1d2bfbaf7b1d21be0020f80dce997d0deea226c4903beadec461a5323e71102675cd48c3806fdf56c499da80df00091c700e0001ba98918283660d6c2b480f1000000d03c03f9223446cd520880c, 0xc43880939d6dec58c0041f24a753750df00091c48090001bc321e453a648f758900003e3a201903d904b180d01c03007f244688d9aa41156c243b694c430827b70df836e3321a3171b910b30e001e0020f98917301c70000, 0x43606fa872529806c0001901e58c0681be488d11b3548239d3a265f436038062b687890fb5bf36d4e9db33e735a07773c3d6c1887b5677c8a28db17460db18f746e9e0518b86ef7df361c3801b001a3bb694cedd07c480df, 0x4130f9aa23443797daaf4246cfaed4a6e51561baedc3312d40da54cc828c59259e7a2580e6a3055ee12af2b6001b551823000123d1a21bcbfd0a5756502a048120fd368d6e9ed9ee7ab2cceb71416dddba163001d100ce5f, 0x84f95038b74000c367d5cc62cdc4002cb5d954192000aa554168ab6001d107c01b03203e68c8f469c910de5fe8458d0c2096ab0f91b3547d76a5370c9a98ad8089045d858c0001901e06e68f441f123f92163edc2420fa18, 0xa9352dad8d30017f2ee43e00197d0da12a7b0f00001be8886f2ff421f006407cd191e8d0b1f6d2c40459268346cad8cd7246a9045f5f6b03ada921e4190463d2ead1ebb7f082371604327cd43df28ca3b5495c8a169beb4c, 0xc8bd19c2ee8d41ba5e3c62b1bbde6800043736c70ddc28377d8ba2392af8d995a7b08f8c0021bcbfd08a6cdb416385ba000037d110de5fe843e00c80f9a323d1a163eda5891b2b6e48d5208e83022c91ba4db1e50f21f0d3, 0x84f0ac3885f93757ba36e8917c09d5841939270000ed939270003d1c83917a4b84749a82af000da7b4a4dc9b0012564485f86f0e450074c3b839c7cd6000f458bcd0665256680007a3dac0ebf3eda90f20b1756f2561ef6a, 0x4d8f228ae1d74c5c4003d1ed6075f9f6d4879061ef6ac8ae17503c753d636c68007a3dac0eb6ac8216a13c2b0e357ba33858b722f5076a6c6e8f05e0d6b3358000ed6c6d8c001b86c6d8c0076b6d5b9dd3be76cd9066b05a, 0x4d8003a20f803606407cd191fc911a2366a904469b747a286f2ff422c7db4b12b6334fafb5b6adced9980aa07eb9066df5a1c2504a2e399f7770da1f2ebaf8e685939385c66b495b1b1db21f6a708f862de9ed41d19ed2ee, 0x5dd042f8bb01a6003b5e45c1dda91d3e18c5bde680000b4e9213c4be93270003d1ed6dab73ba77ced9b20f4670bba22da6cd41c0bb5489747c342d60ddf309c383e3001dadf9a43cbe86f7445bdd3daa31643dee8e63b587, 0x9a258fb5b6adce075d3be76ccc05503f57e658bb6a43e883e247a34e499050de5fe848d9aa3eb822ad8cd0d36e8f44b8c8231e97568f5d7c7917b53847c316e1ee9ed41e05ed67056f1d9fe8eb9392266869c74d8b30ce0a, 0xc8323f922342c690fb69621a63f45f0dc6ab20b95550dc977193b02d0603c0001901e06e689632c5db7a20f891e8d10de5fe8434c0a812048c90b8d9e3c2ddce28d30010f32fa1be7bcf885cfce78c5a411710000640781b, 0x6e80010df2e31eb2fcfc1a64eca90f24aadb5967f1bc2c6000038dc17c3f40480a01197d0df4287920a7d73b3c206e7df07a5ea41b2331e7e34c000070144d06e009010c9e0d79e5d806c00019cbe86fa20f801e06fa14d1, 0x120280400bcbc01c0ce5f4363f45f0dc26e4d069a55f391e7d176e6aa14cb196e47e8f5ba5dc64ecab958e1605068839bc9ce677992ec9fd18d0806e95717cd026e126f8c69800a023995bc9d7c60000500b00eb4565cac, 0xf4edde7e52fb4ea60f973d408dba625a541323c0021bcbfd0905c8262de2bd23fd00082c70a1e95082c006a74aabe5b53a77cec7dc6643c1ee3708963dd65a42696b000135ec84d000e9df395de2fbd8b596300003f53e41, 0x1bee372248f46e3850f4a801e0010de5fe85d684541b7fa0b21e6399f66d1ad9733e5cf65419de64bb18c94128adde24ca99a8c58312109f527545237408192191664623811b80087886f2ff4290497568acbebac5bd237b, 0x1b3d9e6c5b1e7c42dad9c5ad65cc69800edf9ccc500bdb3b93a2a5b0ea054120120343e392111efe88193b31d5b64e7d0c14c23728380f0320010de5f03203f53807cbc02c0400a0139046996be84ff7d17a3ed6c7dc6643, 0x9192f8bd18a0019ccc500bdb3b93a2a5b0ea05412012c8206bb7819ed034f5b4bb62d4727d482d5a4451a76da0fac52d2a0601ce321e94d66e37220190002f9064a19a9cd472dd1222003b400be8a96c3a8150480480d21b, 0x1fa2f86e4fae8e86f71776ecfcfd4850db0265a47c9c00087870ca691e0003a8150480480d16e36863cf0f3ba20717ad13446e0003a8150480480d00b4b7d140c96e36863cf0f3b21f441070c1eb462bb40f80320025c934, 0x46e1d40901a9cf436cf1ca9ce000058f846e0664e47c0ea054096410346e4b999601f23eabcd095a728b22cbedd29c19d5f46111c970579ce001238330660013b033066000bd19dab13400000b1f08df6cf240ea0540901a, 0x9a1560b22cb9a9db78cc2789226c1312edbac410c76ec0907ec6b8cc6fcdf523aa6af837251cd2580003af6e83790721e94462e37221661c1634000c14c329ab6800033270058f80ea04a73a619b003e73800033270058f8, 0x46f6610d906e852eecf31632d20905d980008dc3a81203472a73d9800139cb9a0ea1b39c0056da1a6e4cb5479ce0000c87502a0900900bdb206b510f8e488de4e47c9cf9d50e74247bd1d0dee2ada4b2868c34ce6e4cb48f, 0x480480d6f220630470cfd62d3fec1f3ede40003a81502406af0c88e8e37379000ef06291ede10000643a81504804805ed90344b2cc1281b241ba155f976c5a4175c33bcf8f0d489f48d105ead5ba4b00007502a0900901a, 0x5002ece57102dc6d0c7ca5a8c3739272de56cad6ec3e2580000d1ca0ea05412012017b67791b93dc5cccb56da8f23f92710b033f9adb31b07c4000075025bc8dc8150480686e21c62d1f256d83412589adda5e200003a815, 0xb45c480001a03202c96168395d1195ed93ae1d40a8240250f86e31695b36104d052c5695b236ead760db9c3e000068e532b0ea04805ed9e8f3fab6d6b64e6e67ec3e0005b8da18fa8ccac000190ea0540900bdb20689665f, 0x97dca885acb169c480001a03202c96168395d1195ed93ae1d409641a8d0f9080c3500a43a5f121b841b71718a4086029ef5acbc2e218338ec0774a43e0008403a80bdb3c637ad65edbc60002182c580f8c00095b20104962, 0x2ed05433e6a0000d1ca0ea05412012017b67a3cfeadac9d98cfdb066e7970000340640592c2d072ba232bdb275c3a8150250f90e23de8f5b7892809fcc9e7ed813730f80000b2d1d103a815025b640d5aeafdd2c81ee2, 0xb62b2cdc903a912e4bd3739ffdbc0001a0ea0561f35b1fa0640592c2d072ba232bdb275c09641d44a039721c0b4c718b4ad94bcd50c209597416a46deedc58925230dc415d6957bb1993ee61076c885517110a8f2ad6ef35, 0x9fb2e593a3d4802d25f2cb1cd33982f6def1df150300ee3ce321e94c6ce37a4644c71acdcd5a387c0003af6d017b6409364c83a8bb758d55fc45c664fc6ec439bf79d48ea9b4397c95de00007502a0900901a438c5a6c4a5, 0x55fac64c302555773be000ee01d720aa0601dc79c643d298d9c6f48c898e359b9ab47de00057eb889779a800ee00680c80b259d10b432bdb275c3a81504804b20ea23950f87eb5be6bdbfa3f2eada84061db1900d90dc903, 0x32002b15a2413e14005aead683bbf8000170f86c8bb2585a3a20190ea0540901ae6ad6d82f7c4446e4b9d6eef800005ed987c4a0961d7034067a21686562ec6c9069001d4096b602b90582ede1ccb2cceaec9a9db7bc25a, 0x7bfa531bd58e671d96ed930ba8021544cb1975035a151940ca190320001d40a824024dcd075932580003a81502402f6c81a0324b3a21683aecae1f0bb250364836b6901df10e05a62cc15add464bbdfcdcc2af0a58835430, 0x31e977bff85ece588ebc80d3a4b00016841486a7e0ca0001d40a81a62c8706e01904804805ed9d443e0940d9d6d2eec012ce8a5a0ebf3e216d6eb5b2ba8c6e64025d596fbfc2962eda90fb59f374ec05b33e703a8411024a, 0x2a0900901a9b141fb38e1b067cc000320ea0540d3164383701212cb0086c69f6f2580001907502a0698b21c1b80900900be7cd6c654d82592979df45a204b00001a4383701900b0ea05412316e7c32a56a09430d6c096d9, 0xdb206b510dc438c581912ce89c911bc7c3e7cf8654fc95b41f710aa430827b71622838120fd7b22084133dc2b1ae331bf37d4870e80a154352ac1900048e8690d0004ec9bd0d00046e1d40a8123e70f2cf319e7a7cc00075, 0xe7c42dad9c53725cccb00f2599d51ef4297db8860f772580003a81202bcf81200be8842ce299601fb64f71b9034d6d1bf24065ced2ec82dc560861a90e3044370d2091e82785e93258002c0dc74ba4400007502a0900900b, 0x4b005f4446fb67920320321d40a82402406b5167547bd0ba3ef2e7bb88f72cb33abb27f776e5430e44c7c9a815d8876d89209b6ea18edd6370241f7198df9bea46afd8b2560d39a8540000bdb3c93a207502a0900901a, 0xe4886a3e4ad9b141d37a18412588a0d0daf69750826795286800075024658b9815017b640d47c9732b66c1411c286104962efd5ed65aec4212a537800017b67927440640687e8be939cff956e4ce7c63bdee1431c2f49a1a, 0x2a0900901a01686cb4106e852091bd9ee77d68dcb5bb627cc000320ea0480d00be888dc9621b01f3e8cb0beb3c4b00012c017d111b8320ea0576c81a42a86b713319f47cc5f12c0001d40a81203402fa2215ece4b11bed9, 0x7cc3a81502402f6c81ab308dd0aa1a1a79d51ef47de49bcdc9eeadd3f9adb6e521ddd0a8000ea0493099602a06ba3cfd1c378537800b31da03a81502406b5b742a0e8680000be8a96c3a815049b677133197685400075, 0x3afb8a7f43e47a04ba3d6d03390470cb91fbd2f8c52043014d816ddc8c15ec6800017b65338c30ea0481912c42bd14f981a65672ba3d6d3ae0640ae41e243f5adc80adc2d0dc903596fbe6a711edbde21f00037265aa3a1a, 0xedb202c6800b9b7477243e0001d4096b60344180597332c86ba2f429052a0f98000641d40a812017b640d12c3e6857a29d765672ba3d6d4353f5938e1b1b3f88343e9728f4960000341d40a8322587cc05a15e8a72995ed9, 0xdbd61965aec487353bc25a0320000c80b2583e03a8121b3ad80d1067dfb6494032c82976c6d2be8a75eee4805ba4455576def04440001a4bb9d40592c1f01d4090d9d6c41b6c92806590593b736050fa542dd55504fbc178]
private def sub_c_0_4 : List Nat := [0x1b23e01907502a0900901a3e6064c79e1657d73a281900002c960d91f00c83a81504804b6c81a2233eabf0193aed6d485809fccc40c80003202c960f80ea0486ceb6034419f7ed92500c80ae419f55fa7ef453aed6d81480, 0x240c8b71b431ecae52f24e7fcb77172f0640000d019cbe02c5da5b395b6540075025c43a3f443ae86ab6cfe9fac9c190000ea0541201203402c1912c1f0364830192d10f3a1482977d6c7319d3c3cf088cfa0320000592c, 0x1b88718b4d895b2950c20931fc40ebd052c4446bdb646dd60db98e19720640000b03296f6ca80cbe2ec0d0324383725298fe21d103a81559604a6c316049b8993edebbfcf8cb4ff2220000d019cbe02c5da5b395b6540075, 0x63c76c0043cc8bda9a3b4b9330f000746690d30f9c3c0003b64d1f30016bab5e752580000c875106074888000ea05405ed96dc42c090e16e6069400bbe7f2fa5ca3d0640003a81504804805ed90340672fa5b5002ece5032, 0xee01d488e37e6fa91eb6a503220d802a0d29b015ac76ee302dd3be7034055ad90be7c04870b7304802f6cb2b435440eb92c8794806e21c972364ede45690d332a1f373d9c2e70eb3b6001d3b4769794e4cb9d3b773b05d24, 0xdecc780007502a090058bb1f0366c01db0001d40a81a017cf885b5b06476d8f0f81b3cd50e785a8c974190000ea04870b7302a0900d00b39523e5f19647b443c2f4463c0003a815e7c0900900b3b7d107c51091e658ed800, 0xdd42ccaf8ef7bfbd9f57604e9ce605c150472680024704608c0027604608c00247833064002768330640024724648c000190eac79d3be79343d7b6e94ba31d87a8000eac7bb7778a85268000190eb07c480dfd29b00939d6, 0xe06085ef84a1a00012384a094000af6eb830128686f038dc4cd46f97b3bbcbff144e0726094021e06920b4154e9ce42500019afc8d42932be33f7b270e6881f76bdfe069c0004768362360fec0c82c2491c19dd7bbd036f9, 0x38c00123f044e0001239c93920013b6f43920023b41f40fbab738f0dda6a01084a38c001239a8350003b0c0c350001238f01e00012395e2bc003b095e2bc0005ba702bc0023b41fd819064d64561049e0cef6dce81f76eea, 0x83e234681c6c8ac2491eeb40dba8afef6ec0a4c59821e12f7d383db8245fc77c007d408d3a40be7223400476dd681b7515fdece30253d988c5ff81bdb5260023b41fd80c2093ef640fbab8e95edd671a091c94e1bfc59ef9, 0x6ccf7d7f80bdb2049b2015049a8bb5347818f864caa87176fe0600016fb62060000347280c87502b90405ed94385b91eef2169d10ebacb9fca007ad2043023721e94610e372230922350bbc2b317307149800c8214e3b41b, 0x4802f6c81a3b672a47add32ca4e5c98a1fa3709a7443af5ae5f32b9fc5e925280f0a20c88b016cddc74a6377bf1db9bd20d49c55eb6a5819917a3348dd07cd53387b7c628000752238df9bea47ada940c883e2ba5360301, 0x1cc6e56599d5d96467d8f5bb99d4ebd204302355bd4ed2926088aaaef03d40007502a09009641017b640d3731c20c8c531644439a5f0bb1f036595a1aa90638ceaec1ebd70ebd20604ade4c032001dc03a8121c2dcc0c815, 0xc6c15dc68b884fd23226380e8e69b8464e1b030000ed6e0dc0000190ea06b7052041234385e94a88445498000347283a81504804995db13733f46e76f314000190190ea05412012c8202f6c81a1f0364edb2bb63adb6f316, 0xb8e02f6caece888dc0c82481995b8cf6de7109e24b76c87a531b07404ce37a4644c70dc1cd70d8c9030000ed6ecdd8000896ecdd80031e602d99eff7174ef9db5075024658dc815034c5ae3a3703390429ab78ec4bb21e94, 0xdb3c93a201a3941d409582369bcb971ee3140001907502a0900900bdb20687a9ca315d139249c46fdea869b92e665ac1cd0efcc5965aecb23cba52a10527030b20f5000c7bb8b00540bfdb53f30ea048cb1b903405565b16, 0x372628000320ea04805ed90343d5400bb39462995c169fbcb8f70f50001d40a8240240686e21c62d296c1acb3735227f97a82c0000d00b1ea2ece56d95000c83a81504804ba2724e7e6290e31694b60cc79b9de46280000b, 0x33a8a0cd0541359441911c6fcdf527157ad61352aa35490220c8000ea05405ed96dc069adea263ddb980b66acaf7c88a43d298de3b737b19a9151bd6811a95534190001d40a8240240699598a62d3fcb9a1a82c0027ed81, 0x10644519b6a540c05b3300d298df6047656bcde925d4d487d53f42dc8b16da59f43437b0d08000ea4471bf37d48f5b52819106dab73815e7c0927fe41dd1020faa7db3b915a61f50002dd19a330001d40a80bdb2db80d35b, 0xee359773bdf816447b6e94c6f1db9bdd4d487d374408ce1c2b7b8eb7eef8aeaad692ca70fa8006ccc05b56e985a7d22db4ced5914fa0001dbd00fa0000ea0480af3e0493fccb00bdb27b80d2cb31edb9ad819c83b8504d65, 0x1d40a80bdb23d5b701a6b60c8091ca3ebca8c518f3ea003b800b0641d40a8f5e7c069ad9ca82dd136cb6e216090096a21b88718b4a59fe63d659ee2e665aac4b9bbe928a08aa83299d401a163ddb9f9b6a74ec05b33e7, 0x4344187af356b7b7965f5aeb99d4ebcfe0640000d00b1763e06c9060ea049308c141db6548015049a890e31695076e7e25d59642cebf33bbe92a0ca00638fbc7a8000ea0541201a0160c87ab5b3ea2ec7c0d9b27cd58b032, 0xb262ece54a531eb2eef9969ffbc8bd73e1687d40007502a02f6c83266204993ee20480687a9964c364e7fa801767eb9f1e1e5c3d40007502a06aefddc5963d40007502a0900900bdb20681929041c986b6cd01763e06cb2b, 0x1cd20a5f75a1f1da07a8000160c92df45035d083a815abe04930a0e0492ee7e0f833bcfbb3d4b1ea0003a81502402f6c81a065b8993b311ea3710e1f54c3d6aefacb0640000d0f54383703a815017b6419331024c9f71024, 0x1b01c32a4000a8d5240854600301d65431064002221cd2fa0b0000160cba2a5b0ea054096d9034a41070c11ebb886ca37bc27b8fa8d39b1c939f8f50019d50e4fe3ea0003a81218283805832e8a96c0a81aabfd087ab16, 0x1064471bf37d48f5b52aa3e2a05412386b0ae1800770017b67710190ea05412641d4480188646c9e8c2b2883222fcd7fba7602d99f3f71d298ddefec08edcde906a4487c55eb3aad4aa8edf2a4b7e339546f67c3628eb386, 0x7572726007188f1244dc9c00192f0749139d3000034c25b83a2487193800076c9a93400044c9a93400369cee934001b54be0baefa1a4990ae1c4976544a32640036a88c1c61a4990003b660446001a883a819017b6771419, 0x1ebdeb72019d4434e83f241fa2f86e134e7fcb6c0cbe420b2cbd419106445b5694c6fcdf523d6d4b1da9038693326a4e6460aee622492d981951d83c2cd4e18000752238df9bea47ada940c8836d402d2df4546e054126a2, 0xc181782b871efb22428240562b2ab3e5dca79738f09c5ec178003857a5a033fbc6138003b860a81709e1a4498c82702f5ba0bc0018f075223db74a5d18ed2640007502402c1925be8a3651b81a02b784cb1b982db6771024, 0x160c92df451b28df6cee20ea0480a8241ebdeb72019c8206b515e1372659c36754388f4faa1597c8439277621659149f77e7ac7bb72cb33afcdb52ff540e9d803e7ee3266a2376e7190f4a63671bd2322638114e6b053ad, 0x8844b82ba930006e79dd836b69bc0000be8a96c3a812035ced2eee1b4bdb90856542a0003a815024178818f51c2590058324b7d146ca37db3b881277adc806b3aa1c3ebceb792154de8407eb5be48a4fbf58333b0304e000, 0xbd4854002ff0ea02f6c832dc8065f989c1a6ddb920120bc384818f5e8a96c0a824035440cb2151fad6d49f7e42a0003a81504802c1925be8a3d68809c1a60482f1031c25906ced9dc59cf72641034b2d37ca981936429ab7, 0xe481d40905e1c240d2df451b28df710150483d7bd673dc80672081ad44dd90a97a33bcfac1f3d62dbc85f25dd5bcb50874daf6a2c29ab78ed6a721e94c6d6ab8f38d2363579be4fe918e29b057620e697db638c97bb86bcf, 0x7c4d2d62c900bc0007a80bdb20cb7207502a0900d77eb07959c30000ea048709030160c92df451b28df6cee21ebb900a8240345e8cef3eb07cf58b6f2ba297549800ee0dab73f7174ef9d80301540bfdf980bdb20c84e0d3, 0x13834f9207502a0482f1031ea384b225be8a3651bee2049deb39ee4035a89f9b6a540e9d803e7dce85488e94c6fb023b2b5e6fa938abd6d4aa8d49d1032ce19ad910e763718b0aaba9611081a13e9ba204746e15bdf22bf7, 0xe8a3651bed9dc41d4090150483d7bd673dc80672081ad4427069f240bd06e0f88363c2aa810bed5a8426c8538840b244a8b3116a4e21c3d4c17800508a0aa2cc40000ea06441e414b4622e10d0c87a51c68aa00002f6c832, 0x4ba3e36cdcbdc834cd0eb1a39264698000eb1dbb96942226840000be8a96c0c875c8220d8f6b10a6c095bc42c9e0b0698006e65ce7d89c0000cb3980bdb3b93a2a5b0ea0480d0d946e178d1173de59d75685e00002c1925b, 0xabf9cf6cee4032092e5cfba203879f1e1bc34347c6adadc841b20d3154fcdd3b016ccf9cd0bdf171de34a5c28ec34c000ed3426840008968a6840007502a0681200b06496fa28f5a21cf80905e1387867d8e1bc276d8b50d, 0xd5a84198f240322a9f9aff342dd85500001670c7c0750240c92df451ea1784e01ae84056afcbea0e4d0e20000ea048699b90160c92df451ea1784e01ae84056afd6ead6d6ce18000ea048058324b7d147a85e13806ba1015, 0x221d3545ba77cec0055210663c900ce41af76a63b2b7e3d90f4a63671a3548df48c717973fb9ae9ce27053ad74b86f0665c594e5a760d500002c1925be8a0682f742db3b93399c31f08dc3a8150483d4091c41c364d8b4fa, 0x65d152d85eabe0907a812388386c9b161a66e4b218edb2cc4e18f846fdeb720d52232674a5208ec3540005e0160c92df453863e11b87502a068120f502471070d9362d3eb516d9ef42fb39f42dc9ab6af8d3372590c7196, 0x20d2ed05b169040c8000190ea05412012c8202f6c81a06496fa2ee4ce63d42f55fe8434cdc9c31f1c911b9c41c364cb233162c63a7d73cd5a675080aa1aa20d8f111af64b82982c884064002af56f958888000341d40a80b, 0x3400540000b035b643a81203286f2f968469d081901582656bad4a946f6784e14132d2a009000016064b465f4361d40a824024068c7acb9045c46e316b3d2ec7c0150000672f80b2d00690df420ea05412012db3b916e80f, 0x97603e7e1e1e7cc67a10dceba2a8040092e2b74122613f573286cfb384a2993d0042030e548d300004b9f2366a9d4ac2a6e154000bc05e0ea001082203ea178000120480c8006d05c4090000125a2068000124dc06400012, 0x9ecbeb7268e95c61c8d80039fc887a80002486f2fcfc3c234e7d28a97603f9f319e8402004add049e98fd327655615bd9c2e5b40083a10d5a35400012cbe86e5d80f9f87858cf5d1a62a92e8082e2986868aa00004b2fa1b, 0xaa159ec9f6d4b142069800c834721f76d55559fb717100046e3e68ee6d33a50ac047fd3c8d800db83d35191b4b68294128094b5f27aa1ceae5868e11b001a8c7a6dc237d5ebe2144dca2ba7d02236003518f4db9d43a1283, 0x60559ec9d2b4c4431507718ed42321f6a6f916f437935beb928c0aa0019068e5cdedaaaab3f6e3420000965f4372ec07b199f9cfaaf8d546cd52a6824d066807c1e11a73e9450bee8446d1a1fae49905f5ca91ca5c50c302, 0x8ed69721f6a6f8f862de86def9c16fe285c9aa88234b28d3286a80002597d0df4216dd43c18d30000498ce5f437d0aafcfc977cf8f080f15520a7d0d517ca291b0f86a83d6a6e41580090d06830208d0fd7241a6facd0a18, 0x21959d01d91106c09b52a074ed99803e7b9bb9f9c6436f89f607408e043d400012c8397d0dd7ee488d341b5446c3558158641290eb38d5001dc00964153197d0dd7ee49a0daa23601e3218cd5fa5f644c2a0f4c4432e6aa0, 0x3cb2098cd5f19169fa1234e48a63d672633434f208d51eb4209ba09219206b3d91106c09b52a074ed99803e7b9bb9f9c6436f89f607408e0435400012334a632fa1bafdc911a6836a83e11b00f63357c645a7c8235684209, 0xce10b7850e2810fdf4329a558b9b159c4001dc3b8c0b74ef9d80b6ad0797d0dc9d401d5bc306d8ff9c3c20eba6470c00582a10ca0ca52f342001238f51ea0013b2de1ea000096834362a94465f9f4784879b4afcd511b00f, 0xdd10233829a2bba4b7b3b6331a1cd0800d1ba0c7ab6adcee9df3b66541c0934c0ed24ed4ed800025a0c2ea996d5b9dd3be76ccbff2fc48918260e193799c7137447fdd3c0a312ad1c9a1ce1800ee1dc605ba77ced9980b6a, 0x3b7ba20470a7b4a69fbd0bd24b91db686d0ebac8500021442749109001c708490900091c8510a00004bb868d24c86f2fd869f46d3a1482021583a80b6d0643ebf3541f003cf2f26aca3d5d3b007ce05a3b1a14c1644e19db, 0x37bbdb490ce76da1d55ae5a1876c0036adcee9df3b6654042a84194a5f230e1ee88b7c08dee92d20bd4e1800e386f4de800ee1dc605ba77cedab3870a37c389fbe92d0cb84e1800ee0dab73f7174ef9d80366602a8346e83, 0x81da49da8d3001dc1d3be7600d9980b6ad1ba0f3842d3885760448cdeca68cc692d0eed8e2000ee0dab73f716ccc055068dd0676e169be811a49ed3b5a17a19721db000c05b33df6d5b9dd3be7600a8346e83dd116f816fe, 0x46c3e069824ea834c00012cbe86c552889f46d2bf3541f08d8079e13cb2098cd5f19169fa16831aba34086d716dd4027d60d5d61b586b2d6b1f4930d3342425b52a074ed99f38168edb9ce1d503b742148d91389ba38129b, 0xb5c03ce180002441db236ea97cf56ed0d31e79654a043420000500800e6d1add0de7a3540001263286f2fd5f154322d3a889053e8da1e53c234c04009f4aa6395b276546f2800d300004b2fa1b154a227d1b4afc03cf0b19, 0x1e48540068409ea21adda23420000965f437d08d0a3629bd4d6002441653400012cbe86c6455fe66272d3a88e840246aa9834270e8698f3ca855021a10000272fa1bc735280dadd42a000040e143c06e5401b00197cdc996, 0x3425d597e41020cf5812346dde510aa09edd3d91b80033bd493000002403d8c8aa1a6373ae94d011a0d0de5fabe322d3f42580680bab056e6d6cd0caa65f9040833d6048d14c36ea9466a800e542a827b74f646e00258d65, 0x25a169816e722ea8c86448131e3af270a22e00076aa354600044aa35460005bdf95460010c209dcca4c000121cbeb2801c24d20000931915434c6e75d29a0211b68343797eaf8c8b4fd0807a376f6410877514c1d61ab4df, 0x5300211a28819197d0df42e7c45eb02c541258ad29170012c6b2a151070f162800024c64550d31b9d74a6e834368dd53f3ea5e175b9e5fe840211a54a5308d9440c8abea4e58d6542acdc41c8c8710db20b6a74ef9c7c751, 0x5bc00076ccb5c2003b83a77cefcf20f46ce1914aeb7c697dd6652de0000491bb1915434c6e75d29aa9d4c008468a206465f437d0aaf91760a3e162b3d42bd43b729322e002464883c2b140001246ec64550d31b9d74a6aa7, 0xabe322d3a88e84d50e110e60a686d7104c82988862a0b4b420b14b15bcb8ba3670c8adf3432df234b93142e6000dab73ba77cec01b32a0d07ba22df02dfc40bb56f6d0f90c8e6c05c400107adedd116f74902ed4b8722b4c, 0xc8ad14002092c56958f000ee00498c8aa1a6373ae94d0108db41a1bcbf57c645a7511d09829a1b5d9053110c54169684162962b8ba3670c8adf3432df2358a172146208be800012ee0c64550d31b9d74a680846da0d0de5f, 0xa3cd655a800ee004aa500846da0f2fa1bac0c7b20cb1aca20fb6a4303aa81bb746ce1917b537c87ba1a3b2dfc50b90a310470c00041b6adcee9df3b006cca8341ee88b7c0b7f76a81dbdb21b45d81a1c8e376001905be37d, 0xebaa63a10dc29a0211a54a3349a48ba37d06be9c32936f52c6b2ea310607720b6a540e9db33e7dcead77427ee059160737c5f4003b8771816e9df3b006ccc055036a7e79073842de1457475c087ee9f7c5e43d811d95adce, 0xb7016cbb8006d5b9dd3be76cca8341ee88b69b374f029b918b86c0e0b45df7c8a886c2a000012011a0ed3a936f52c6b2ea310607720b6a540e9db33e756bb9f7427ee059160737c818000090aa510c650de5fabe322d38d3, 0x46fa0d7d17760a686d76414c4432d2d085bc5dc00012ee086f2fd5fb4fd77a1008469528cd269d063707c2c58195818f64196359441b6a540e9d80b667cfdc773c0b151d1a16f0ac8b021fdb7c7b5a23433de1529216fc36, 0x7b4f5f435347bc1b16f870b7118c2dade001dc320e834c4431505a5a0a5896f4b15c5d1b386456f9a196f91a28d8a0a3000d9db453d349b529e800012154a218ca1bcbf57c645a71a7d754c7421b853404234a9466934917, 0x3ca41355260ea29eb20946b5d43571293a05202b288303ada9503a76ccf9d5aee7dd09fb8164581cdf08b800a94c658f38696359441ade150b8800770ee302db56e76ccc05503f348790741e5f437d1a16e45811da9be34b, 0xa0479571210a955947ae848ecc1485354b9842800012ac197d0dda5a11a1182b542ef612a53283294bd71000420886c21770000491bb1915434c6e75d29a0211b68343797eaf8c8b4ea23a1234531528cd26922eb98bb9a0, 0xd06a81b33a77cedab73917810a6b493b6dd1c29fda1bcbe0419ba910103e1aa47d02c7111d59522e00346e83e04a6e0769276a45c0001246ec64550d31b9d74a6808d0686f2fd5f19169d4474222fa340875009f5827b17d, 0xe84043a804fac0cde50cf6a04796841a18ec76c0b76502c0020fc1b37a6fb491a1000048852376322a8698dceba534042365103232fa1be848414c010dafd4027d6066faba5097df07ac084eb2d6a45d829a122e0000968d, 0x81cdf106000237d14b41d722e6576d4a547a871060b49ef41799210187890e2000d927688b80051197c27d0203d344850000248dd8c8aa1a6373ae94d01197d0d90a22e05b9236e60a058000120108d90de5fabe322d3a88, 0x86e8281c071151d1b3842dc8b6206a37cd0cb7d72628070001bb42a1502a00016841511d05000912daa4af2c0e8a69c7e0e917d194d00092f877a329a000c05b33df6d5b9dd3be754066b20e836f52005c2b5dd09fb81645, 0x60a42808298070058000120103e1ad948369a0c6e21bcbf57ed3f243899041c2aa99c20f7e5a94120e000012ee00211a65f437d086e75de48523ca4a93359047c1a0369a0db52a0602d9bb8ee7816833b74ae40690d4d05a, 0x48790741b6a540e9db33e703bb9d5aee84fdc0b22c0e6f82a00000f020668c78081b997f70b50ed6b78fa6e80700000931915434c6e75d29a0200b3566360580001246ec64550d31b9d74a68085103232fa1b02c6d1adb7b, 0xdc2d40a301600051bb5946000bff41946dd1ba481462d0e390a3000ee1dc605e41d07d1b386451c4df3431460008578ff6e5264280001033451a86dae54e3500001201043c080dccbe86fa100f070826570a840620c1c000, 0x2d8f78aee6109a5a41c000ee0e9df3b6a2d197b3870a2c6fef3123a0700000965f43757fa1319154321445a71a6373ae94dd060211b01631eb45bd90421dd4696dcc4c19040810f468a61b7794a980e06a4df2ea42ad710c, 0x718d2b21e0f71b8456413060b36c85acb9be4280003883e5a3538d3dd4c48b531f718753218d400107f53f1d2bfbaf7b0aa22a34c006a7d81847079dd154000b436a540e9db33007cfdc773838dd116f74f02dfd18b86ef6, 0x71b90c8a80002c0e0b46a7215c74afeebdec2a88ab1f718e372190a0004280b038cbe86cb40082d7ad883273f464c982cdb216b2e6f9150000581c41fcbe86cb40082d7ad8836a7dd444d8932340c81cb53eadd7bd98f918, 0x2025a353838e3bbacafef61544558fa73745988b1c1fec08186a2382d25b2004152fe089ed9a8a5208425022001dc17f34a82e6a29482361502cb6000ee107cafef6ec1c7775bea40ad2a0a9a42d200307e1074258c0038c, 0xb5c85a81a2064f532c9a454240882503b5fc695f64e480e5fd524047b3323770216fc0e84c441042003b8271d8bbdb75c009c45fd524027b7324b603bd8d0d81a83b001b0f294202d80012384a094003b0c0109400009770, 0x438025b710b0104296e8240435290822049572ad39c24080840001202c5a01c6a7e3bbacafef61544558ffa3cbe5ad0db056b7cd7aea1c4e6e8b3116374306cb68096dc42f2f23926507fb02060104296ea61049ad88325d, 0x44000090162d00200490a5ba984120382d7a9f2fa1be3a57f75ef61544558ffa360bcf9adb6ee6a873ae821597ccaa5220a0772ad71c251540410800024058b4038d4fc777595fdec2a88ab1ff4797cb5a1b60ad6f9af5d, 0x99be5ef6ef808332f9407bc62e5cfdf6a1820d04ca202c0000954c42840721ef6dd790776be0dced7866407bc97cd59b9bbed42c41a099440ec00012420881255cab4e7090203a00004965f32a9488281dcab5c70945501, 0xcbe86c0b168d4e0200496bc820e20dc1f1a8428122615ba08775113624c8d032072d4fa8c1982dd7bd98f918718455a5643c1f847222c8260c179f10b6b6dbb9aa1ceba08a71b897140eaa525db5c85a81d4c1ca4050a03b, 0x2d40002736c2d40007690a214000dc10a2140038e36b21400341cdb65ecf5d3be76ebe033d0aa000048053d1d73aec655a74260ec00012cbe86c0b00a2d1d0809a3446c39410811ea1d3fc1b370440016eb27bbe08400012, 0xf35cfccd65f4365a3a1011ea1d3c7a7839464a12cee11545b4d2e7ae1b95e073dedd0f18d2687decff956a661dd1fed75e26b46a0000ed7ec694002a7214cf75cebb9185b400375cf4428b56882140007696a2d4000dc16a, 0xe7e668b41c4f5737cb176d1e728cea000db7d3ce20000240581da8a01404d1b234a9899e5d022e7f97d0d968e846a16ea9201e270e1eb6a1b2a0c79a80000480b00a0268d91a54c4cf2e8115826d5b9dbaf7174ef9d802a0, 0x4fb3f2cb237d408e4e0c623a80036a6d5dac85d14eec7f8704e08001da8dd1b8001128dd1b80016f7ed1b80002402809a3446cf47a79623572d0650f34272a90600002597d0d8160148d809a34a98b7407eb64cf2e81179a, 0x4ce08b9ff79b08a28d41b43a8047a80f4389e0c940220000480b00a46cf47118134692eaa6022ef299ec21a83680edf9a8af35cfccd168cbe86d6ea9201f77c4e50dd6c6e4f91d42508328152490091046e41c869ed81384, 0x4180000965f43605805168e8404d1a23697408968a6ef286a2c21d4042047a84aef063d011000cbe86cb474246856a549d400004b2fa1b2d1d091a2367d699cad1a80000480b00a97597d0d968e8404d1a2367a388ea619a, 0xe84f468690c46efbc2d437414262af3854fd65d1c00002597d0d8160145a3a101346841d1b72441885fc1811d6cf47b6ab6dc8b76e35df1e66adb9caa19484d14800cbe86d0c209af33d8b121700004b2fa1be85d4046783, 0xe8485fc1883023adb20906378f47722675ba086e35df1e6dce554a842663d2ec82dc28e0f9524a0023549e43709acf500676bb8751c0006c8a4ad7293000049b56e7cbe86c0b00a027c90b423646841d06011d6cd9320906, 0x20e8db9220c42fe0c08eb6c82419e88837e6a8180229471ab654ab618a63d68f384f788e55e439f83cfa8b844fbace446a0b2d910cb067382ae30ec629dee911cb7cc8c8a4000124520580516846c04d1a72420e8332fa1b, 0x4f72aabcb50d771db21b84d4019dc2b5dc3aa6c0065f43602809f24023ad9b9ca86c9904de107468f475cb6a540c039c643709a8033b85383875fd8377490dd0543692a174472374700000965f43605805168e8404d1a022, 0x427a6d3dcaa92b226bcebb533cb23b36aa0190c2fb8489ba80502ad5bc0002fbc88571371661d142ab40001202c028b4013e488d91a10741885f2fa1b023adb20906e84f47722675bb71aefb7395063d2ead1a8a8e065213, 0x46cf441172420e6f08320cc8285d14a9bd5b2a55b18f5a320b11cabea23256f4fcd72da950300e7190dc26a00cee14e0e1d7f60ddd24374152564488e044000090110145a32fa1b027c935b48832c5ccf964137841d1a3d1, 0x4b3c157100002499ccd1c2cbe86d0b021b5d401492de00004b2fa1b02c0281135420cc3c871483845a3a10134688d8839bc418045b22294ceb7410df8a0097549a9b00004a54cab5a28a400012cbe86c0b00a2d1d0809a34, 0xe6a418e1168e848d11b750118832b01a79424a28428a076b79b52a074ef9c85375155b9ed767a34b95e076e878c99b4383b0000480b00a02699d4d82261e438a43544688d8b465f43663d2ead15bc047a808c41928c940e5, 0x44d50a410e20ca6c1df26a948a52e92815404541efd8f80880001218797d0d90629085acf5ae3dca49348aa0000480b00a044c3ca4354026b881d81142cb76fc03b0000497101601404d3399a53686c1135461f71b2f948, 0xb04a281100002486cb465f9048d11b106e6a830da14825046d34800024b75955df1540000921b0145a32ff5d9043a7a10134688d8ad22982641ce8f26a94522a611b022504124db0760000965f43605805168e8404d1a236, 0xcbe86fa8267dc866ba123446d209348f86a9c92577251e9e0c72f3f23669cda1e5a116094503b00004b2fa1b02c028b47420268d11b022ebb2081d99adc899c55011ea09a47c354e492bb928f4f063979f91b34e6d0f2d08, 0xddc1c03660d3c6eab3e62b28650c003d10da1c7073a47579f716144288001239442880000901601404f2fa1b2d1d091a236f064a2358c920f2ba7b267334089b56220dbe3faca9b0000491a2362d03e09420c41800009168, 0x880b3d1cbe86d3126bb265100001202c0280980f5bba0f2fa1b2d1d091a75046ccdfc18e5077d753399a1b84a23e1e5a0032483cae9ec089e8b730bac0a35c85eac5641329b1ea9af0c4fc8e4168a1c362860020f944, 0xe625100001202c02809e5f4365a3a1234ea08d99bf831ca0efaea673343709447c3cb4006490795c69e7b4a1dc808807addd0650ca236a74ed99f3c76e11b9e184238651102d0719b9d5a42f1b0d1c0a6f4fcdd165cf2143, 0xcf5603c0aa10d0f4e0469f4da1a00036adcf97d0d8160145a27b47674ef9d802a002699ccd0222db60034657dd09b73ee9f5d4bdb3c96d000dab73ba77cea80050134ce668b6b75b5c6973d65781dba1e3266d0e5b4002dd, 0x480b00a0260efae8dc2d197d0df504cfb90cd022e848d11b3d1ac0cdfc19a794241c940e58f87968028a2865103426b9f96035c868000d9980bdfcbe86c0b00a2d13da3b3a77ce37009a67dc86681116d9b77e3c010a, 0x59abba8a96d001905e8aaf540c039c643709a7966aeec3250c0001202c02809a673348d8b465f437d401d8dc41850c3425d5a34ce96edb11843b474a30d00000914302c02809a0c076370b40682365203400036863c34143, 0x2450d68a5d31e02809a67dc2695a854529078c0064101404d3399a7a3dadb52a074ec05b33007cfb9def96dc8bd19c2ee8d3fc0b7f2ef59dbda8b0ce34a003b836adcfdc5b330154002809a67334f47b53847c316f4f3da, 0x95027034000024058051680d004c08add01e85f2082246cf472fa1b3c69ee7e580d72793d7266000dab73ba77cec00a1a5d31e028098115ba03f20ee42d0f472fa1bc879163b385b81a834f9a55f1b85fba7ecafba0f2000, 0x46cf47208114cc63d2ea6d01e85d5b2af540c039c643709a7b503855ef911fbab8536000cb261a1a9b40065f4365a3a12342b4752099073a2394a0f26bff220cb26600197d0d8160145a3a10130d00456e80f20dad93375a, 0xd3eb78006b9541a7b502f7382fed5080000e5a33a65f4379d50ecfa0d000009216688d92b382200004b2fa1b02c0280996846c8d3a10220d0a6fa8283e4e833c1e8e20e30c72f26e7f1f00b00002597d0d80a2d1d0809a34, 0xdfb1f2358dd5cd4704c8007ae14e11b848fd87048c5c5cc003b8b005409662c2e2000d9980b6a7422662a0990000580c3d100e5a32fa1bea00351a6744bf5434725955340807a899f96035cb00542701f0c5bdeefb7372f8, 0x2d197d0df5001a8d06528953c9b50540885bc0a9a8305b777ea8244d1c9667b20a001dc00b6747479e33b3b36d428dd2771817b9db3301cbe01c06968436a0fa82347c316f7bbda53d9c216c627bd65d1d0995c528883928, 0xa615760615c28b2100800ee0dab73ba77ced99503d102c01cb465f437d4006a34ce8e8f3c676749a7c4ca0a403bd8aee70dd1c0946adbaa1a392cd021320000b6746d4f45d1e78146e933b6e774ef9db3301540b780c007, 0x7fc3784c8001daf610500002cf473a6a07499e3c0b66602f7db56e774ef9d802a07e606003968cbe86f4725955340a7b00f512a31224fcb01022cb5dfb279b8e0f02dfcffa316f61dc8e4675eb7c0a5d00e4b8840c100800, 0x308d3cc21b945548942c004937c07ebbb8c804000125bd97c0b00701a5a10da83030f47a823446d9d1f9b6a74ec05b33007cfb9def899d40e933c67740328aa955020e4a1600245b9bf63e5df7eefb428244cafdd50551c, 0x5f5c96e0244b8a859b25675f40000900f00e5a006e5f4374093c50d3727cae2b27654912922fa001a392cd025bc0032f81600e034b421b506061e8f50ce8b784ca01d1c96554d0201ea267e580d722640001202c01d1b00d]
private def sub_c_0_5 : List Nat := [0xdc899d6e80f118be944cfcb01ae597dc564eca9224f6a48964d01c2b8128fcd1076d7a80e0b4c0cf2d84c800746d2da4e1c6d60038e36f6920000968ee4b701225c542cd92b3b2f000048078072d197d0df5001a8d11b2de, 0xc36e24003d1d3da81773a4790e1b0eb877120031461927079b75b86000f45b5ea0748d3033e1d6de00009244654c9d6eaa9049751b6000cbe86ee2d7f4c2be80001202c01c06a364685a32fa1bea0060113d1ce81a04c99a, 0x488e24000127a29adb56e774ef9d8036654097d0de5f11801cb475001a8d11b107968327a88e93780635b022ce93d93c259affbd6513275bb4013ddf887d36d0fb89746a79e3e78811871d21b6e05bfb4fef67fcbbdc58de, 0x600a81371a0746d2ce0678ced872433a451ab6de3e9fb42fdde6bec5fba29f6000ce8eadd56787d80000910ebf136c601b31f8e29ec0001db96dc50000242640b00701a8d91a168cbe86fa80180459d392b6fb8d601c4e06, 0xc1dd66008007a205803968ce997d0de755133f1f66a0748d30e0bfc7d800076cb37f8001b33017bee9df3b00540f440b0072d19d32fa1b1f96b9448bf9f8fb3503a46984370761d71986b05b957ec000096747a2a25b56e7, 0x9449bbca0cab8c97ea843e43a3280001221c0580380d469288941a0030be99565f437ad9e8968ce8f612fa019beda9503a76ccf9f73bf67d96b8d98ca4f71ae42c01d40e8d4f678ced0216df021940000900746d9d1d234c, 0xcdd9e22da8c3d168100800746d270e2010000490de5f1182640b00701a8d91a168ea0060112fa64eca92236c65f3d93c259deb701c48ca335490d01c2947e686500002486ee065f02c01cb44f6030be99500d64e8d33a5d4, 0xe0f59486ea0746d2ce02e6c1b21a35c8572e26400012ee197d0d81600e5a27b0187a20351a236ce841cde36f969420749f2a5e6cf5cda27e6a81d3b016ccc01f3f718ed9d544bdfb472c5640bf70db0e0874871a807503a4, 0x1940000901600e0351a23603026407b54e48b741254c1320000909902c01c06a364685a32fa1bea0060113d1ce8230652c0dc954b472595533d922606afea41492018e9044941c221d420f752f367ae702aa06011d90e85a, 0x5280013b2e8528001238390720013b039072003658390720036b32040200009016cec03c03968132c65aa21bcbf57d1b750299a12a6824cce9b8d072501b9d2c9cfb51213c23d0883e7c0f80001da11c238004c44094a408, 0x6400013b2e36400000900f02c01cb4099632d510de5fabe8dba814cd09534126831e9c9406a34e490447c674ccf9e33b3a4767995e368719564d44a9809f644f80470b48070e039528df2386ffbc91af770985d000123a94, 0x325dcef1eee0e0e180001201e05803968132c65aa21bcbf57d1b750299a12a6824d063d3928f801b9d1d1e67cf19d9d9e6578da1c65593512a6027a9eb227c02385a4038701cb20528e12386ff8d789c474783e000123b20, 0x49741f001e05803968132c65aa21bcbf57d1b750299a12a6824d069b8d072501b9d2c9cfb51213ec8d029ec8742d2d970ca83b8c7608f990cbae4a167c00001202c01daa23601a8d39241101f97d0dc1f1800e6a5470, 0x90ae183206d84c7c00076c16534e3fe5770c0000901600e5a04cb196a886f2fd5f46dd40a6684a9a9b8d072501e0351a4f68ecba27e6248d030d74000025dc5500244dc6839280701b9d144a9808f1a33252f32eb9285ae8, 0xd06989b526e3403d39280d469c92088f809e964865858d63a7cdc8570c19036c265d00000900f02c01cb4099632d510de5fabe8dba814cd09534126834dc6807a72501a8d3924111f07c13136a5d013d2c90cb0b1ac74f9b, 0x2d19d32fc9deac1b7acc7fc1d0b7853ab810fdf162653e3a21ec00002405803968cbe86fa814ce4b3d84cb196a957d1b684a9a9b8d000d4693f312468186e240001201e05803968132c65aa21bcbf57d1b750299a12a6824, 0x46dd40a6684a9a09341a6e3403d39280d469c92088f84c4ba1c48c853138634508a5ef6074f9494499343e6619599f433b478b995ec00002409341a626009b8d026455666172d0c4c8000096834c4e9df3b66602da803a36, 0x540e9d80b66600f9fb8c767bf02dfb66408eb6b3aca92706937b0ce273035f05bda181a59c0610511b09c800dd742c9c138000049371a032eb9285bf600199f433b478b995f60000247c00781600e5a04cb196a886f2fd5f, 0x836a52009eadd7c777531230660a0393900106d031f7dd5990af9eadec7a8000072d197d0df502983d39280de483e11a6740d11f16f24654552a0080048eb9d738004ecb9d73800025dc00380d531e68278244dc68392aff, 0xe4a0351a4a22739df331ea74ec05b33007cef7d559985cbbda860ce2720020dc1f8027ab7571d2bfbaf7b7933f27a8001f83db994f500002401cb465f437d40a60f401a8d251236969c9427cf601e09341f246a8fb09cae7, 0x3f07e0000b73ee7e00041419b0777dae93ee000090071f05a006a6e09e6814c46825d97d0df50299c968400f049a0c7a7246a84e472f9a93ac83ab3be6d41b643e2c3e27a80001209e03c1226e34001cb465f437d40a60f4, 0x1907a80077002401cb465f437d40a67254dc13cd000d5314223400f049a0c7a7246a88d0f5668d11a1de3665767991bf1f83ef8660dc9d3de3a775f94e3b28b754013da7a8000b73ee7dc002e33ee7dc000ed3f07e000089, 0xb9f78dc23d8001b9daf071bc9741c2bd8000da838b865c6b8c0036aed8fcf2fa1b4f69f845eb370bba204597847bdd5bbdc7c41c28f2e30000480b0072d02658cb5443797eafa36ea05334254d3e0f62c9cfb3d47c0001ea, 0x43700419aa28e1030006836050077ceeee1bb9c38dd06fba21972e7ee700400683605bbe02070b9edf34415c529bfe00800aa10f90ebd80000480b0076a88d806a34e490447c168cbe86c43ae37b0b8c003d8dddbbe02070, 0x1e05803968132c65aa21bcbf57d1b750299a12a6824d067c02ea6e3403d39280d469c92088f8ce9615c48e9400965744b490a394a73025c6f620636a74ec01f3ce1dcfe6dc378e6fbc2b446877eebadc4800d0617407e5f, 0x641e19d3b016ccf9fb8c767bf02f19329cc811f3acb117f99471947a7e11c00012ee003c126834dc01cb465f437d40a60f4e4a037923544688db3a29809e7a8244f65123a7cd302f28ca09ce27d0ec80fb847cc84e400012, 0xd0603d0db6a74ec01f3ce1dcfe6dc378e6fbc2b446877eebac24000025dc00781600e5a04cb196a886f2fd5f46dd40a6684a9a09341a6e3403d39280de483e11a1f07123214c04f2731a0244f69183a7cd302f28ca235e27, 0xb268025a4850ba539812e309106e0f8f580312071eea226c4903bea30660b7b1186944e743e66528fb203ae708e00172ae0d144e40041f837a0f8e95fdd7bd90379365cb9cfc95eee7a1c71ee9de638c0015c65d04871800, 0xc4ea241f5a2f223002d44b2720012383e07c0013b03e07c0036583e07c0032fa1b9ed5e7928480000480b0072d02658ca1bcbf57fa800d4688d8078f86a9c90a6411d09c947a54d3409b81268308e99dbd04f4b2ba2c2e08, 0x6dd420e11a02035342a00002486f2f8471182640b00746c5a09cf4feca4e40001202c01cb465f437d434700de4a8084c9cf08f2ec27848489a0d8155f632322d3a981188d11b67458068182b6e4f5510874b41cb4010049d, 0x119d411a236ce891341b02272150a62c0340c153d10e969214943205a537d9edf818091a3e1390000480396843797eaf8c8b4e0354c236129d94a3a7a298002e658466251c002261d3d944a094000a6064732424152d39bc, 0xc0d5ff41b6e4f49898d9752720000913902c01cb421bcbe266afb1908f2ec645a709e0354c08cea0150a62c0340c16efd08d089e81220221da0d554856405700001202c01cb404713397d0dcbb09e122afb1919169c06a98, 0x969275829072503977edaaaca4ba800aa0c9a0e26c2eec68001fd2fbbfbe56f87ad0d3324f1cd3328e6690aa001c703d07a0003b48b1160000480b0072d086f2f899abec6423cbb19169c06a9883707c9c95c39f4bcd81ac, 0xd0c9906568722c0000904713205803968cbe86fa800d4688db928aaacfd3db72c060a2a800012ee005b3a65f13286c0396808f2ec9c80dea045944e75d1dc95011cf09e1223b77154157d8c8c8b4ea604623446c7088731b, 0x776ef346199000048d02e5556662866f619c66000664d0d9a343bb378d994ae00002405803968cbe86fa800d13211e5da98abec64645a709e2a846054298682842c060ba11014680904e63b7715414beef9ee54efdb41d7f, 0x34142160305d088088b2444f443b41b0290a6610023446d2d09446b0bb1a1b56e7d0f999df3ec1951204989885c4b6a0de4e147c0006837eda1b323bd2b8ef8cc666765994cc9ea33000315e40776e0b0d1ea001995c0e1a, 0x605217a823446d2d094508d0880a34139602d99efc76ee2e9df3b00540bfccc48c3e07e0726867dabaccc0000240584ce5f43601cb404797613eafb1919169c9caa0600e9df3f710911d980b667be2a84600d0a8533a8298, 0x22c91341b0290b1afab1989be7c37b8e4811a1f74f0277d2e015047001dc341aa08c4fb5ee782053a1a5bbbd3e00000977002c01c06899cbe86cb4047976a62afb1919169c278aa0a8230a62c060a9e8871a009045922683, 0x8e0000965f4360580396846c11c0700c633d4c122c001e5d582f96e7c0580001202c01c06a3446c5a32fa1bea0266afb1908f2ec460c853013ed3848272da97fba76ccf9f738aa0a8531601a060b4234227a40443a5a128, 0x22d6306491600004b2fa1b2d1d091a236f0728c83f6d95c458000120268d11b65f43603ba100f20c85c4c9ab1e62a84c800025e0e3e1281540000901301f97d0d80e20c05b20bd156f2bae02381320000b65f43757c734aa, 0x43797fa100f20d2a2413175a2974c7a2395418b20ab742faedb52a074ed99803e7dce2648b4aeb815e4839bce709ee4ae43892e113eeb3d4102033f02c3a0de1bc3611c177230990000491a236cbe86fa10f3f062a861a43, 0x877536a95039566f079c88913aec64c95af27cb9636a540c028073852190ed7384d661d35061d0ce26400012cbe86c07eb66e611c0774220d2a1688167a288d95236026c9c4cdfaa9a8584c800024dcc23813468059e880e, 0x3348da6d98f4bab464430d3727cae2b27a00325491c329050ea29a594620f70d24f5c237219160000499537301e85f2fa1bd6d9040b0477a20395ba2320dd0a554a831e97568c8262e02809a361328d1939d161fb925d783, 0x602d99f381d7bf87d3c8bfafc5300001201f97d0dbfd20c4e40001201e85f20816cbe86de880a0260394dab746c8d083742dc845a5412828678fc1dc0107eb8f211600004b2fa1b02202809add01fad8b421720d90533ee4, 0x3c8b3d81246545260f71f2386a4149500298000090161cd97d0d9989eddb7b5d5274ec05b33e703a9b9efe1fb189e45fa90a2070cf200002590521975a48682a979d4b46600077a3dc4324c1750019d00b65f436c5d663a7, 0xace7900067442f97d0deb62987910e868b883013c81dc3e530002ece6467720816cbe86ea876d3c8add57cf6f3a7900001264e0587332ac8279167b0248d2639d9e400004b3a2ec64fcc8ce8161ccca90be5f437adb2094c, 0x4f387dc6115c3d8816d1f900003cfbdf848c7dc00770ce8da950300ee3b9e059f043b5439c643c3c605c68ddc41baf38322348ff8fb800ee1dc5d3e5f4377113ce1f7184574ada3e915e761ba0c91775819f00000490b364, 0x4dd6c6802902ea0000965f43603f5b3731324589ce745d8c9f9919d02c39995217c82530f21f73f2a6d662a2b456b8baa5a520a4aa9500340530002a06008e0c0c76e717014d800600a81c6115c3d8816d23800091950300, 0xce88352f4a82003ff3c0ff001db72fa1b35be767b1f000004b3a327654dcf2fa1b01fad8f21753ef2a2fc21d0d07c0601750019d320e5f436a6c19aa24b409ebcda238e30034443860240e31f7000048f2544405549b71a0, 0xafc8758bc36330176c649852070c9c800945bd4945009187b92f000cbe86c07eb66e62648b139ce86740b0e642f907b69f0106abd2d0279ecc0a4c1b92017e019aa28615f90e9f70003fc60502200001238ff1fe0038e418, 0x4861a908e76c5b71750019072fa1beda7c157a5a04f3da2130205993ca60000242672fa1b01fad9b99165d8c9d1a236e646740b0e665485c9ce742985d4fbd523409b92f0837e6da8d681ddcf87db06214f39dc51b62, 0x27243d60552a06530ba998540c03b8f9de7190cc0da371ab23a46c32720000967464ecab2fa1bd6d90557a5a04f5e5811c793193dc61ee3e40b1b0621cef40064c9d51768a318733300003a0737ba95c398000e61d377073, 0xcbe86ebfcfb3724e40065f4368384e09900197d0d80fd6c059b989922c6779901400ec5965f5c0280000965f43603f5b3731324589c80d028ff48301400004bb823613397d0d80fd6cdcc8b73233a0587332a42e8d193aec, 0x2403c0a1395242650be5f437ad80b106e84530c7ad1904c5baebd101404d11b1746c8d08b4aa5205d57d1d1dc92ea1d9bc911254f9332a004580001242cd90f254df283cfc197500197d0df4201e41b5b4a8eb4270a6000, 0x46d9d1492175f4b02a914c1d32ac83d4c3845d702998540c03b8f9d3e09e79c61fb4645564748d86530000fff22660000121d2c5d8e49d2ea0000914c20e4a3ca48c3847ba8014c0000491a2368e70ecde48ca007c8a6000, 0x1a0391b234662a407304733abb0a62166c86e4f254cb09047cd7643404a0bacb4bb820d1c3f36d4661b0621dcf60b3bb620280011c279c3e66000012ee04580380d01d97d0d80fd6c26423aec33a05873014272a4198a34, 0x285a004b6442c0580533100ec587322201f97d0d9061a80e35b641e6b5fbd1e754baa298fca8b90e30d12454cebb321c19f352b07b18c6f48252d4a122c0038e0f61ec0000965f43603f5b01642e0504c93952445b3a007, 0xe458da3161cc88807e5f43641b2f0d4071904d1245e8edd33aa8a417e8d8fb8c22b90f2214ca98b04c6508b527e9a3b4893ae11c2e82298000092094b4ad8c6000334dea9027d4fcc2184c122980036bea9d564e400012, 0xf34530d010195898176111a99260936bc298000090142d0025b221602c02998f9a00e458da3161cc88807e5f43641b2f038d6d904a64aa33ab2d76111bb92a24ea3f3eab04b3d4c298000090142d0025b221602c02998f9a, 0x1fadb209b922d068ceacb5d84440dc98605959ffa5a22c0000a16800e458da1b902c0298b00929884061a675213f73aead22c000091b90285a004b6442d9072f00a2723df596b5d71ae80b3311cc88803838cbe86c07eb6, 0xc0a83948733368520ceacb5d84465423f3ea6f0b3d4cf3468160c9d028000090160140259880762c3991100fcbe86d9541ae64b2c0de752dd5f8a435bb62a49485843ea6f0a600002c050b400a012cc47322200e0e32fa1b, 0x2ce0000901401886c04168cbe05808b1690404198c3e01e85fa119d5d843cea73520e6d25751ceda5300001662d97d0d9b43c3cd48791600004807e4102d97d0deb60285a01c007cbc028049064443998b33122c532bfafa, 0x20e6f13b9483a94e71654d4ced8d7e3be34186b05d5db7d8a1e723c720f259e519ce5a5f2939c1c40000901401886c04168cbe05808b1690403d0b810469d0b41e41dca6d0a435b9f4d59445c5bf56c581324219472bcf6d, 0xabe05873683c82c08a65a72ce0318b48201e41ba1373950cf5d3be7602d99efbf354004198c3e601ce321b7cd0de0a3177519ddc6058e2ce0dab73eeb348ff97f8e4d10df7221157f7e010ba3446d3ea8e288edb31257602, 0x87c66933c76c86df3432df32eb928c0e200065b41a62ee2c01501851c5ce3433f61c400341a64195a1c7100002405b2fa1b01e0500400c0225a11b316904458715dc6ac43d6010e33bd540a000025dc00a0082d086f2f811, 0x48cb010d07904ceaec649530c2aaa3402a24ec450c83900001202c0510db162d14accb0106628d153e5f9f4a2ba12221cc6391b217aff814a435b1c5535761d4a9841c7100002465b41a62ee2a832090c020680712b6, 0xc833ea958be51465b41810468cc4710f86a9c91ab3ebb085c7cd21856e14e570e4958680a62b694266841aa0ee22a23b4e1a1190d3637cf27a196fae4a303880021832c04341e4130aaa85508d541dc4546437ecdf34314c, 0x24050120102d086c7243e1508605400002405012010335a0c7c168c820590dc3e942adc4192e541dc454476a1190d3637cf27a196fae4a302a000010d07904c2aaa6f42a07200002597d0d968e840598b2221cc6391b014, 0xee03888b3541f0784879e536997d0d968e840598b2221cc6380a641049a0c08234663c93931a8833ca8cd73f5102a162d104c4431f9ba7602d99f3f71a10f7e05962eda30a50c3e6ed1db386431d6df3b5530a62d6454000, 0xa07ae9130e94c153256126223af24c0a800005873014cbe5a0711e122c3e0547321c8040cb1c51500008b234e48bb3930e4000048711166a80598b222436398c72362d197ed38a8ea7534820106dc3a5989a8b082a000012, 0x32c987a999de654407200002997c050130225a0cb2615ba998c7a5da1a38800014cbe86c5400a0225a0cb2619f62a0000120299040b65f436888730a8cbc0209c80904865930add1eecc67deb20705af5ad7fd6dae10b364, 0x2c38998a6132d9798b0a8c8397c2eb02ba2aa9b503889026331897472f708b000d9625c4b80002c3898b0e64442a00a64143663872683020c0998c3e554a8180738c86df34440e6fafdf222b821e000092362d197d0d824, 0x8917772203dd67619aaa8f7e24980077021ea8180738c1f90f2fa1b071d0bb8c0b602d99efba77ce2a0040e1cbc058713166e605320c627dbba51d2acdd1023316704fab21d00ebb0cd56eecc351c4980001421e02004add, 0x6d5b9c1c3a77cf97c4c23a890fec1ee577e3ba14683d00043d50300e7183f21e5f4360e3a13016ccf7db56e774ef9d7fbf3150020708144c265b2f0161c4c59b9e4124dbdfbaa3981033b31a73dd3c0a06963130b2477115, 0x71d081edd4430adea84984206779f5a740870880d4d0700032fa1b071d09b56e7600d9980aa022c2a0878081c205130996cbc058713161ccdcf20f38c864995bc983c33e85f3ef07b98faf23985afb6042ac51930c1e800, 0xe64a20a683d6b03e80048cec83847d80002cc587365f437cf8f0cfa17ca2162db107a3e80003d1f598c1e800e383e87d00048e0f41e80009c3ec1e8000244580a10f0100256e8161c4cc45432a1c2658120e64459072fa1b, 0x6620905432aa063853099662c39b20e5f4364581c0fa1a85ac9349856e532e8bff4b40e00001202ccc58b0e644597d0dab7223746d3a5a9b361ac66ad1865300073e3c27ead8a885313f8930000100587365f4363ea880fb, 0xd069881c0ca7d9a1b331f8150003b86872b87e01c0000280e00380e0183900a0000240500b65f4362a07131621e020048244c2ca998adda060e0c7a5d9045aebf1486b772ad89bc5313f81c00002443c04009028b740b0e2, 0x5b0b6500c1c1a80000f0d403c0000965f029a9cb421b5063900b331e608d3a804809e966ea6f5580681375c0a01a10fd5b1a20a9c6a00002597c0a6a72d086d41816663cc11a7506a9c900f5ca9ec9b92cd84dea07800770, 0x782ed9de68922c00332e8377cef4cc9ea21e001d93b4cec3e8000d4d0d991e3665766ecb3b8d4001dc341e74029a9cb41f878aa5332aa2f22351738e21a800071678ceeed071000ce8ecd00e76838b6471000ce999df6677, 0x20e30f7ecf64b2f62519a01a99a344687070f19512e7569997c88e203c00009014d4e0372fa1b2d1d411a23696830c83e831a9999f60facca43e42b7d6f84586a00022cf089363576cef344916000ed5dde8924c000f562c, 0xf11e36861a8003b80a8029a9cb465f4363eb3be66767990fc37e83f8656fc0082ac8f8e95fdd7bd9032052ffd80fb3db9f7c0d983df4e80e000012029a9c720a8d0605806b31e608d33a65f4365a3a823650607874cb4, 0x2dcc0078484b213d1a65f437d411b099045ad93c5b108edbb422eca880e000014d4e3934181e0719946a687cccfb08791603c0009362776ced48b381c78f05e168c22c0009362776a45b15b827838f08b0006fadf08b126, 0x703907d67776799b3237ec32ee741a34cbe86cb475001e2300b7300909677a84f6639d11b3d8aa5289601a020f7037ee8421edf64290ec1043c0062c5af75eaaef821e00341e651a9a1f333ec21e4587200002405353968, 0xceeecf3237ec32ee30db83d06ee48b3be77ba2f1f3bf22c0000a6a701a0781c0e41f59ddd9e66cc8dfb0cbb977186dc1e832d005b9800f0909650d90fdc8bb2e0684bf4d2316635780ed71f68a78645800012029a9c0681e, 0x1d32d0944df67a50b3815c00004b15814d4e0340f0381c83eb3bbb3cec5a00b73001e1212cb314699d32fa1bea08d9ec5525ad75aaa70129a001bf3ab77ba2f1f3bf298001bf3bf7878f893000029a9c0681e0703907d666, 0xcc8dfb0cbb8c36e0c936832d005b9800f0909673a21b299a2b45bb57618af1a94ddc8572e06e88369f9a7e3c29800009770029a9cb4016e6003c2425943797c463311cc8891a75046c66b722ecb81a1392dfa6d1534d0524, 0xca8ea5d265129b8af1f3b5733a2b14babc8011dec552580b4ae034f08e0001c683029a9cb4016e6003c24259cbe86f722ecb81a11a7dfa83ecf4dd0476e683e7d847000ea9d7e9729a0000a6a701a0781c0e41f599b3bbb3, 0x7b15496a2d2bab54db53e7ee28ee0584d1d6530003a8753a689300077ef03459160000480a6a701a0781c0e41f599b3bbb3cc8dfb0cbb8c370833b0d4d065a00b73001e1212cb314699d32fa1bea08d9c191624c531c93cf, 0xc32ee30d847d10ee48b63e71b9d86a6832d005b9800f0909650de2c24cdf728e3b299b91765c0d08d22fd12600004bb8014d4e0340f0381c83eb336777670833237ec32e431496802dcc0078484b2cc51a674cbe86fa8236, 0x34149074cb425137d9e9426d59c373d2803c000273692980000a6a701a0781c0e41f599b3bbb3cc8dfb0cbb808fa21dc916c370833b0d4c7ce34933b0c52e4328ba8793a6493000029a9c0681e0703907d666ceeecf3237e, 0x7a39d07d677766e933b6a07460e000012ee00535380d4699d32fa1b2d1d411b01644439b9833103c03c460484b20e3418e41f59df333b3ced991bf61977011f443b922c499d510fc7666b722ec6fb70316684e4b7e8a654d, 0x69752ca680002405353a34cbe86cb475046cb037255224c0036b33a22c0000f018029a9c06add21e43c0001203c0600a6a701a8d32fa1b2d1d411b024553548878000240780c014d4e0351a23601ed53920245bb53023800, 0x2d9d1e8b17c0abe92ce8e75623208c74384438945088d67bbab52b36dba243f0205459c00014d4e5a32fa1bd1c9667b15c00004887847029a9c06a36cbe86cb47504680780c02213205b3a3d162e88c932fa489736e025f, 0xd4e0351b168ea08d01109962e88dc263b29ba392c95c488beabfe05dc8a48807712ce41cde4b443e439993c7b58d2ea5a5f5637a4b5800024dab73ba77ced980a6a701a0780c236cbe86cb47504680882395c4895fd48292, 0x3008b3a19adc899d6e80f1181217d32f4b29ed3c327655702d8d246d6680e179a946614003d3c76e130e60d79af1f0de8a73ef5b24e8972982f28b802e200009770ce8079e8ba4d40e8c0b11621f97d0d81808fad80a08c, 0xc344593fef78f4f705804800004b2f814d4e034b421b03cf473a3a4d4061541b8402caddd1e7622cc5d1a75046d54a512c020f736a22d26d4a818034fdceb6d7eddb22c0000901603cf455b814d4e0351b65f4365a3a8234, 0x7a2e93503a3ceda7c1c014d4e0351b65f4365a3a82340300880b31756ee130e3cdc366154195cdeb54a512c04dc090838e5b9a03f7ead2090bea8e36a540e9d80b66600f9fb8b2adceb6cc83dfe05badef59f810544260ad, 0x3cf458b814d4e0351a65f4365a3a8236aa528960107251736a246b5a4d39cbe0d15a0000967403cf45d1814d4e0351b65f4365a3a82340300884c816446a0ea94a204841c9454bdfb51235b4b72f834120000259d1d581e, 0xa96232e032f6962b70e60dc3582dca02400004b3a3ab03cf45d26a07479d80a6a701a8db2fa1b2d1d411a0180442640b3174462b4cd6e45bb73407a5f5f57020d54b64ecab5dd246d4a81a79a0dceb6eed0ad0000480b674, 0x20e6f25a21f21cf1ed661c69ce2f0d61b79c2b40001208e0535380d46d97d0d968ea08d00f018044498122fa48809000012029a9c06926ce8079e8ba4d40e8c1c236cbe86cb47504680601109902cc5d11dcd4be0916e80f, 0xdc91ac9443b0900033a01e7a2e93503a3d3f8a01c0180285c4240245522b412000025dc31401e7a20e33a3a4d41a7dd197109197d0d81808fad80a08cd4e0351b168ea08d01109902cc5f472592b8912bfe05524403b8967, 0x1a8d8b47504680884c816ce8f458ba23749a81d1e762d78f81204824cbe9225cd4bf2aaa5ebb540c016d02400004b3a01e7a2e93503a32d78371f21bcbe0502388cd4e0351b168ea08d00c02202da38ae2b74898ed7d397, 0x7cec01b53f3ce897d6e4aaa96fddf68501f80a9208358602c00001221e11c0a6a701a8db2fa1b2d1d411a01e0300884c816ce8f458ba2324cbe9225cdb8097da654b15a0036b33b0900000910fcbe86c0f01808fad80a6a7, 0x200a81d3be7ee302d998b0bd595d7bc5b95552fc80fc0d05ac1200022d2874716b00045a401281871f3a296822fb68b3d05516458006a7a11a8d2ce609404a3a8c812ce000eb9788f82ec6cf51251d425a4b1480458003a7, 0x4457122605201dc605d7f4472aaa58e71f99c3ad45b0d1e4024000ee004887e5f4360780c047d6c050466a701a8d8b47504680884c816ce8f458ba23c500933c677747a7b503ca091875c2e3b15ba392c95c488beb02ee4, 0x4b20598b80d46dd411a0222b891302900ee302d80b667bedab73ba77cea82bf8384461217bf02dd1023386f71ce3ae655e552c12000012ee007b3a3d1747a7b2f90f43606023eb6029a9cb4099d1c9640b31701a8dba8234, 0x2511f05680002597c87a1b03c06023eb6029a9cb4099d1c9640b6747a2c5c06a36ea08d01115c4898148030054023111e78cee1216d0b0c33828bf04800004bb801ece8f45d1ea0d3d97c87a1b03011f5b014d4e5a04ce8e, 0x29a9c06a362d1d411a02213205911caaa963f3ad0684846d9fdc62dd1dd77f0e87fc1a000012ce8079e8ba4d40e8f3b10fcbe86c0c047d6c050466a701a8d8b47504680884c81644697d6dcaaa97587810fc485ba2589b6, 0xcafbdfbaa0add033946d04b242c11ce140900000910fcbe86c0f01808fad80a6a701a8d8b47504680884c816ce8f458be8e4b2571222fac0a401503005902c00001203cf473a3a4d3edab73b00540fcc87e5f43606023eb6, 0x7479d969ca321de681200002409087e5f4360780c047d6c0535380d46c5a3a82340442640b6747a2c5f472592b8add222faaff815601007e6da9503a7602d99803e7dcef7c243a4d41a7dd1e7675c2b4342f8560fddf6850, 0xd40fdf62f8b29ae8a8f0ad001b0f62068000f474f6a070ee930761d72a1200001221f97d0d81e03011f5b014119a9c06a362d1d411a02213205b3a3d162e88c1204824dbd57d24464f736e025f95552f5db6f540c0086ea0, 0x90e8f3b0add1c964ae2448ed8148001e0000480f0167a288c0a6a72d00604c90f01a8db2fa1bea08d011126ce8c5c23afa4897352fd4bd6d2ab5dba77cec01503f365f4701c02471982d38ada3219df636eb748b6c3415d, 0x4804d1a65f4365a00f7420f7d411b4824d20eea872450656b4772615411c00014d4e0783d81643688873316e60638ae5cd04800009014cbe86f53968ea08d80b67401a8d00f3d1030c5c4c82207011f5b10f048e330d60b, 0x186396b2f26132de8a2485eada0f110f501f36efc33d02c0000910ef3426400012cbe86c0a6a72d007ba107bea08d80b3d1026c5d1a26907720b922832b5bf7930aa0760000f014d4e5a32fa1b66e232688480000480a6a7, 0x52ac0160000490de5f029a9cb4236ea007ba10240268d1060471b8123c190795dc963e7aa31e0580a000024078238dc029a9c120134188d01dbd1cbe86cb47420f7d411b016d1c964ae3378f8adfc19b43cb8270c107, 0x4800353e41cbddac1203bc24241cbcd4c5696823da90480038e35208e0032f41f836e34eb31fdec9ccafac6745ba98966230660963c0707600353e41837b0308e44c8783dd008a63e37e6a4322cc8c4700240000526801e, 0x1b9cee7d5c73c2d9297f2a66206c0025501557c0dea7c820240400bcbc01c07f5ac733ecda1486b65ccf71f2e7b55e5419de64bb01614128adde7e449952cc58b0624213ea4ea8a5828111306404948240d0843020d2d545, 0x5a2b2faeb166f60939f7a737e8790b54b0360000555f01202005807d4edde7e41ab4ea62979733dc7cb9ecaa408db8a0945049daed2cc44120900000901401f53d0290282441cc40480012a80aabe024040070360907e8be, 0xb8e78481c8c0900001e808cbc01d2a80f0360924784894b7706e01b00002803acb09177eac2220900000380a59663c0417343d4aeefb16090001238240480013b0240480036a25c0480000500801601d2ad5f037208c7a5d]
private def sub_c_0_6 : List Nat := [0x94f37d0924a2825167f9ee3e5256808ea4292ad338aa430826925a5ed62a80000901402005807d4fe62620831540003dcd89fa5ccdcd58b028491135bb061ec000fd26937c818c1b021ec0055794a5cd070fd17c3709a4fd, 0x26e4d2e3d81596a4860a90e668491117ab93231b71ee3e5cfe808ea1cac424d8aa0019782b80a01002c0384831e97568acb0f6373aeb168660cc555c9b9885824000016028038080f6c5baeb7bf4e3726c009cbda9c85b6e, 0xa9bab4d02c115b26c5800001601d4525d0120280465e3e5cf0ceaec93b2a5882104082c000024ef4592c1f3e6b7442149f2e760c4c7a5d5a20ce4ad8115bd7680a14b4f2ad2503100091c568ad0009d95d0ad0003f45f0dc, 0x1002f2f0073dc7cb9dd0031e3aa4a8b000002803808cbc12012767016024554d82c941ca29410af0cfbd031662c59114350c4440da1486b62c27f50d42099f9eca95960c40065e0480240500801601c581c533b52d229a2, 0x97c63d68a124445e92548c3dc7ca7f50118699d0a4ab0360032f0570120280400b00e120127671550ce6c507282514b2031425cc94c288b4e356c0f5d62c16ae4b6e161434c79e5a9281122f2667c66856ac19360c400009, 0x15400193b2a1c287a444be3dc7c8a710b1cc3227f73d42099cced014dc326558480000280400b00e3f49b9346e971c70a1e97c0c40003d0120280400bcbc01d2a80f0360c593b2a1c287a47cb90483f45f0dc26e4d3b3d49, 0x8c0013b04608c0036584608c0002bb1086b2742110f00091c210420009d821042001b2c21042000873a15dc0482c0006754385b91fa3d090538858e6190592e4a92182a410719d911298f71f20493fa80f421d4c4074c9b, 0x5d960d98cfe4212ac5805721f0d61384293a11a1c92628959f02218062000a214dddc56b73944001be77770d0f21d2f515a001bbe02078bd25340071c0f01e00075f0e7be77770ddce1e6f5144001dac41c8124c00123846, 0x360000a54701e0012a80f00e02c0400a0120f40de754385b91fa3d06240cdcb649103f49b9346e92fb95a0e9fa02c000070148f405a3f2dc8733a80901197b538310902ab260c1282514884fd6e8521ad9ee3e5cf4cef32, 0x32e00110204b08614c6000024708c28004205e1104fe2e2000ae1669fa5ac00012514598000125245700021021e404a6a042b40000921429a000091012020000922621e000092161540000a32b090000b981b0620000a21a, 0x192324002094319d52e9f76b6a22a66ad02a394a769d3f53fe4ea222228150580002952102800029518fb800e6c588f8000acf6a5049ea000049f59d400070eee3733a20000a557386000090e93500000932a3320000975d, 0x441366d49f041600104a1800e6e4cb9990913f52e8becea025b26a7c8202b2f1a821e40c551d1950c40d11d43d47c041a0b335a750d20b0008310b2179002f90d000025422829e542e000091e542c0028448119283000012, 0x29c0551c9fa9ff2751111140a82c00505a105991c800025e0d1b000d4f9052d0070147ddad8092066e5081784946890d205386538ceaaf5552611a000acf6a50821e000052a721b000025b210f15486104a0b064b76a6210, 0x416b751a000012d900399733243cdc8aa41602c1e8323955327ea104406d2c120b000050e51ca000025b200732fa9f2080a3326a0879b91541227e96bcea2f92ea884167dd0db5b04e9690f76b1070c83223446c752a60e5, 0x32536a623b000025b200a1548411024a3448d0cc98c033729762dd02c8d0000092b4841b200a00e6e45523432ec58c6019474571304ff46800064819e64cf91d000420025b2007441cfc3a9a22066e4b5971318977ad4a8, 0x2929d47800024ded3f80021e404a6d014d8001322660340c8e1a6900004922a660000491fa640000280381929a5711d16b4c0c5a7fa5c00066593d8429a5991df79335dad1e5054ae001048c929a06720a5a10728d1e000, 0x1cb7515d0001ca882512ac00107e0d9b0155a9c038096c88d12ba5c01443d32584f28cc5349bf4d884b990c8511ccd3fa8f9faa506e56596220d4a0004128608794d5247c358d7c0102a94a00029a40487a184133e549000, 0x6ccf7dd3be7600fcc672a8deddd5f09a97daba0000142c2b9c002e3946b5d7280002928171800025d5d70000024b016b80003465ee8ad6000ae8d410e5a97525122057400072907b95e500cad40000488710e00128e6b90f, 0x32056512102f0810879a8902b5b3a0075aeb81728f817770173f6b7e6da97faa074ec03b8ae803bb9d7d40dc3ed83109814f39ddb13b3b60bf17eb03001ce79c38c682b218a3a0b9cbf400770b5ebf000770816be800301, 0x96d9765e048cb80025bcbde858fa73744cab3132e000a1142c086540000a8075aeb947c12863320792f6b35ac6c00014a84c6400178420ab15d30303241d8789921eb5803ae5250c0c000e520fe528018561e001562ba, 0x5256b3b0000489bb3a000c0cbc2105580540ca0421e6a18d81a32ece883f3fb91284da1f56360000ca1002a810bc30321e6a18d997034ab240cd41fa2fb9fcfe2dc86eb05435aecb893008f44d9197b3a000053bfb2f, 0x6d2dade88186ded10d135844684ec2b03001cc1b7260f0f615b580000fc900700c494db9ab1a26b0da400014adcd6000012a06d580001222e45c0010e67485a401f5e9fdad9d81d8ecd498fe0f2c6e833135500004ba8b52, 0x540e9d807715d11d9ba90d5f503750341696702f8c86e2ae18000187a39d1ac2236aa8f930d50b9297dbb000daa8f91f00044684ec1b55000049aa31b000ab108178606c6cad4a3350438648994095156a355ce801f92117, 0x7a2f75f90cd10503e0a7067ddc0921412e92a79c2ea01040000a42f78200076bbd77a00044bbd77a00369cda77a001d43a91f8ebc00014ad6ea400014e2cea00001497ce24003d1ce9548a690121e84d1f501aa1ae52faff, 0x4ccdd84122356ee2642baf4802080055229a43ec200763606122544688999bb3d1e4b9d08089970ce275db6a74ef9f73bafcea8752058277a3f029c7c84cf04d98720fb4053dc6610595f7454153e208000ed104208000b7, 0x27e33c0010129a43e80e746b0dcd335c9d063905415b1f52773ba8976740ad767619a2a00071c36c6d4d1ef0e18f85f4eea19e3340030394441ea2725aa443d566f5202536800073af6118d928ce8ae84cbd1030911a2141, 0x202536801d720f6118de745755104cf25105cc0a76843f54050973209e2a0550e41f59df333b3ced991bf61977186da313f1040009fe75518a35d45508104fa2013f00151392d0219b60adca1d5d0ea2a80cf8804fc00247, 0x34600181ca220f5137aaacaa443ca6d84105cfd320a86764a35380827ed59333a91040001ec7927e0000914815000181d5221eab37a90129b402510073ae2080700c29c7e8a0a5e10400003b039444a171a5baa443d566f5, 0x1021d8006f9dddc3773877bce1cc00242748127b58428490b03a073ddcf0824800ddf0103b5e67840038e0760ec001b53fb70c124248001db335c3000d79af75f37600004b5ab4600004b592ba000b949425e000b5c942e3, 0xe8e7b8a081920e2a3ca199064193208534c80680ae5e2720287b94e3f4d6d1eaba955275c4b46d7e4ff5c358d74dd9f78490840763b31fc1e58dd0662084003b58428490b039876ebe10800073dde1d9e15e6926e9d803e7, 0x9a97446e0820017526b9a80ec000618e50921cc00049ba865ee8d894ba124000195ad63024800607288411a3d4e01c210420019044130394441ea22acdea2640d73fe4cafea821c4c87d6e8853864978040420840010e675, 0xec6a064a20a98979e8b6f4bf88d56000662db82a5854bc000212094301cc412204bd35cd410e192ceae1cd43e063e7cc802026f2a60820001090c2090e6209100150353507e8be1b8ceae09f09033dcde7264bc0003b01a, 0x518f84da800c0aea50ebc30011f28e0fc43aea5e100043088d1823ea5f215d4b1c367471bb00040ad55818000295b56b000d988b5168000847c104a1802a61480aac1ca41e6cd4c5580008098502a108f8082ce88250c4d7, 0x518a35514087b0000fd14e2827ba463c200001cf8218413a74ebae09ec96c728c320e264946747a20600725f6888b4a09993dcb5981b76712f09e19b51f9625e221d6ec0000a4b97880033a1b5cf06d946ee836a0038e1b5, 0x2500c8a0bc27d203916beb000052533e900020803842430824f869d3ae39461907133364942acce975087ae0a993d98da5b6ec538fd3c2018391178fa51f9df333b3ced991bf619770f62c4b1c93ab317fae84f36e5bb000, 0x7fa001560423e020803a0943030c72907251a75bb0195af3e5f580c030390a71fa45e3e947bfdceedd8000e41f42673a3b3cecf62c4bf6638b324ebfd000ba3b8aff1c999b32279b72fb1dc3f6001dc2dc3ec00001d6b9d7, 0x65a003336771c8ecf3237ec32ee33a6767b00600668300efda0fab4880b60aff1d1c5bdb75d899efd80fb6e2662336c35b98033e6844683af4bd00328653a297d40c65a9ca0b9f6001dc20ac0c0000494140100006464cd7, 0xe86104cf95c043d0617837875cfb1ee332cb67b03217703de880e4be8b6ef8164467d8000073aeb833a1faa5e88873175662a3ec4f3251aa89ec6e8810da9503016cddc73b6e7770b3569d1a81e003b83da77000009473, 0x253d55600002923cfb00010401f3a042412860f82ac6ecff67c9a85c135e40ad73af3d85da803ec3e8721ee3320ca079faa5e88873175662a3e8e589e64a89802e85aab38c8d1b322001e880e4be8b6ef81644703c00677, 0x559d414037600001d6b81902a8250c6b10647d96700e81fcd9704f96ec0000cace5c1b893758caf9709402905302a9b75b159c0000926e4dc00137354eaf5f137000d62b5c191f6033703922acb84a014829866364d67000, 0x350439106e29f24048bd4c9edc912f36f4b6f440c5cd64ed918be060ec0002121882b35cd410eb86dd800082084860c8b7682b35cd410eb866440020943030c72907af7054000074128600a8195aedd8067369f2b82e0744, 0x4f29780019110401f3a042412861bb1f00ec30c72907251a766cdd4ba2264eb90f5c08758e4f6a995292d98563733a42a464f2390a0bc23322a9e880e62e8c116e067123f03b000084dd8f819110401f3a209430ff66b876, 0xe6c8b67c9c35c0876e6ace000208038765ae0640a991ce810904a183e13e4d42e0b9a8752f4d49025e0de54a48c9e4720323868b40ee1f4bc00041674084860c88070ecb5c0a8194133e5705cd43a4a34ebebd4333872246, 0xec00021007dc80640aa6733542358aac5c733973df4edc9183b0000848610488200e6443b015032b5d2f41559c0300c7369f26a170481b805e0de1d7636ab062280084000090c418800003ad70320573a2094300c96700e, 0x6402c052eccbc0640aa673342a1add7cb526a1b25fa15ab064da5e0001d8212673342080400a064bb0c8ca1a863f4c88002dc871321f5b8288193b316b6792e499100010b722e36323e04100008401f72076412b8d8c8f8, 0xcea5b90e23de8e058c88000321093387603401f72082412ab2e02e0dc56303b000032054212673341d8c8a0982b4239b76e4bdb9358aacbe93387e8760000640a99acbc0201900b4bd704cbd7c21d7d056ac193697800008, 0x83797939ac67444cb316ea624b1cc198280eff4006a7540c023b7a1c1e58d646627d6000416a700e020050425d864597267334b3a50e752dc8713223db447d7a3b5b44152cf23760003f45f5a259c0035380bf449780021b, 0xb5f53e0f576b0b142c2000dd821267335b90d1ae3436d4b3a96e4c92d27f2208300006e21c942dd8000420ec860416a700f9780400ac82068192ec0a66452f3767d60b1e0bfd63ee308ae43c889f58427e6130483b000, 0xd83b14b66c6645064b60005b4ecae9419000b5f2f41b832c7d39ac674598963abc0945a77518330501d618005aec7d5e2c3c52af0002d7cbcb0456ea771845708ac2800c8f8e95fdd7bd8bfca457ab1345419001dc200400, 0x5d86456ba5ed4ecb961aff540e9d807715d0075612fa81ac7d38b414e6e8b61ec52d8a932837ec93b2363c3d9423f45f2fc3220033a96e4c88f57e4fee8ed6d1042c8763225543d00004bcc43b001dc2d9c2c001ce79c6c0, 0xed6038062ec584b0c1937606242e1e00fb8adccc88001f02ef5b3760006779f2c25860000a6de5840003b015084668c8e7400fb90d1ae3436d486c8f843b206e6ae7ed66b4c880083002005191322000193760ec1093399a, 0x3e19f803ee4dc468cf90185bac9e07c18000bb117e84a9a7c800007dc445c8098501c03130331322c9e979a3000048f91910001093399a02a0643b1914127c2840760001d80a8423346440d007dc868d71b521b23e240ae7, 0xec1093399a3e1a750667e3e50610b166a0a7c80000734645f71401ea10600020908499ccd2183e1a750610130b9f83b4184359d0039a3dc9b88f95cd0308756ea2d3867c8001f041299ccd4184ba85e0c0002026150c209, 0xa9a88a36000b9bb9197008af2b7405c7300099ec4d7a8e5b91566e2b811c800008014b7593b645d8cc5addc98e4000cba164ce59ac4c415c0020c8b272b93f636000b0d00597008b80b7405c4100086a8296687a00104a18, 0x8d8002e05dfe48cc6bdc6c0007c904a180ec10933985b871b003ee45c1703922acaf70620c0003e48603b185b866a080c154121093399a42c65e1ef4fedd1b2d4c72cea2f92edc18e6b800400a322667ad2605d8cf9adcff, 0x350c424db100011cebdb3164f1d1addf4b4a9763a000063725028aa4245ead4cff2b91d0003646dd7ea398004ce66b726b15c1b88e55c3a002a200b508e40013380701c033726b15d8b74fb46c5c1b8ae1d7b6362a9b75fa, 0x55872ae1c4132e7c800008016b763c000b815e5974740011b13399a8e59780400a5babb005c7465c2b567310b862aa3c5001515ecb32938e40000929352600198b27b92dba3c478001cf9adda5cea9754473beb53fe3c000, 0xa8a43c8094d2b4992804c4663730410000847c84100a5d80216e8070ec99ccd10e15528c8794d2b4990c2d00988cc593dc9882000f907621e6a251c180001d821267334861049f282b06106736edd1b2394748f1b9358b1b, 0x4251b3726e231c86c410000111e56ea667532a881c6c001060411f20ec1093399a30a438544a329a5693230fa012c6408dce4bdae20ee4dc4c6d71f35177104000088f2998553a9882000f907608499ccd08200e02976441, 0x3e41d93399a10528c64b0f8d8022395cca9a8884100019242dadb6e1326311b6752dc8711eb27e6662a390003e410b723525c71b0000425d8208f90764ce6688094d2b49928030f962cc47e8dc6744d2e61bf903a1280f6b, 0x177c806e21c94a2080000901ace9a933b0ec0002119a4ce1d8f941810401f7246c5c728c940d91f0404a6c815cf4000700c662bb010842001060f90760851044100adc91b171ca32503647c0bb2b4990834b1104000212ec, 0xdaecdfa14f695a3f45f0dc26f3e8f29f2d1a04f566aee6157d5717d269a0f584a79f969f592c0f0fad44a6848fb06220e9276ad25c7653128001c786776d952208002ef5960c000e49cb79519a1cb204f9000029a9d9ba5b, 0x3426f9b53a76ccf9d9bee88ffb9c327028640aa208001dacdd9b800112cdd9b80016f8059b800d1b107493b5692e3b29a81001b5140a6a00084b996a719129c7c548d082ed355625108373a20d000050096a76a83e12ce8e, 0x44ca0746bb571d94de38883cb414d09bd66ef85ebc7e0c9bde193ed0526f40068d78f4224e9a137a191ebc7e84d138440880000480a1a1540c039c683503a35c7bb637d247446e8791ba620c6234076c895573b600009226, 0x1100000a012d4e3e2568fd12896f90a826a8967476d7d1a04f566ae55c4d106e83d61b7f592222f5ad63ea6a42e2239fa2165152aefd2f32822000014025c850be83d1b2b49ba81b0a76f493b571c6f72988834022000012, 0x5009259d1da9c7c35412896d41088db83d39057ceba22000014025a9c7c0944b7c8541354d1c2210e23fe463f49bf29027c914072af588825a0880000480a6a71f02512df21504967474ad1fa37044724501cb50b99a, 0x6918b236000025d445dee425104e40978514000096a7d1c6805d906e842092ca8a3b604f7246c82679508178a1076c000bbdc84a209c802f11b000259d1d315441db00020b538944b698c831a000005195c7c1fa372e2094, 0x1e973650730176c1545000d08d6eb15c4438a2800012029a9f470883402efa10824b3b5d601db5bc6d0f2d62afca2809eac62d314bee84f0eda2b5e066e676c00683d1b1b1db68876ad1db462b6d000341e8dd24ed74414c, 0x506e21c94a25000014025a3b53882111d412d8bbe42250ed96e368796528dc26e7c809aae2688bf6f8880011f1040dc3b60000a68e105a9c441a0177d08831db514cac09928963200bc088001a9d456de55d53aa121c, 0x431736e0316d08c145b000029a9f47259111d13a28b617623095813514ab917a18169ac742088000048941d72564ac006c9d9a76895c812560000a6a7111d17a232b4b3a3b90894b888207ea8a02675e82a801862da400b6, 0x2405251a1444d49110b2866417ea859193a2b548b6a74ef9e26ee716224e1786dbb521f2ba8a0002d8446a7431d412d894b9a76800014111a9ccaf44e8acac5b72112861d040b600005353f45e88654440bb1184ac09a8a, 0x27b5f566aed61acb5ac7dd07a35604a34288992dcf609f4054547a15a686a817742800217bbd93baff5c6bed75af63d000028daa3606d85f09849c2f0000480a4a344ccacee3989611b00036adcee9df3dda90f95d95800, 0x1d3d3e51b548da3a400014105cd8446a74b62ecc39870002d8446a71046805d8f8ea1d08834a11040000a01216c208446a7340d50ed1874b6b0131f421fa2f86e137a873e8f29f20264d0f0e84429cc27e787340000096a7, 0x1052086e53331e97586ad1596c5a5db7b09f58b70f2516c0000a012104b44c7ea74b62ee506dc1e9509aa5339e83728e088000050096a71102d841736e4a61fa154eac0b00748fd29170e50edc10400392e8ed4e96d60226, 0xd4e3710e75de2d4b67c9c216c000090824ba63f53888431d439b2084b62eced8dc1e94cee0088000223a10b611000009014104b44c7ea79043729988c95a2d809928e5061e4016116c00009751dc84a26b9870000480a6a7, 0x428001efee785bc0b7f2d0565bd9ff60e1dccc143de03e4001e8a133409aced67af02f4d4f69f810a7cf28001a85ab439da000052a44a7215aecd0000024974c7ea74308206e75da5b3e4e1187000053901610000500918f, 0xb8c42b5ca63000f4741a1483707d57acc36186295b28428000097707a2709b52a074ec05b33007cfdc63b1dadcef7e05e7af02f4f3de9f15ef4b3c9f83e5ba20470a3fbbdded2a87ee851ee50b0a21f5dfc7b42800076cf2, 0xd1c965410b6e444dc7ecf74b7c80c3ad1500de90ba04379cfc72c65f07a0f7d1a041a5f0be000024053419c27a279531a230c4add991a08d72170c2142b71385309313d180d0000d962784f000d962985300002470a80a14, 0x4ba63c442de177a392ca8216dc889ba5b5a25f11ff29026a01bd2174086f255f3f1ca5f000012029a9daa0824ba63c442de177a392ca8216dc887e9874b7588be01355da136f17c000050091c2d4ed504125d31e2216f0bb, 0x1b5f56683d08a06d49c20000536f562d0868000012029a9c4125d31e2216f0bbd1c965410b6e443f4c3a5b5a2d50e117c44c68009aaee53b7ab16842f800009137504a01bd2173785e39fcab1ca6800001202870b53882, 0x177a392ca8216dc889a6df2f53df981874b63f50697ce40b476be8dd59abb41eb0d65ad63ea6a3844dee61370000492ea17d1a4dd68a2637bcfd10b28a9977e9799426e0000925d42fa35689a137ba49c79be883245e41bd, 0x810fdf162653e3a20df000029184de8000282984989e8c061c000140245f3538824ba63c442de177a392ca8216dc887ea5be4061d68aae269ca76f9a026fc9140685495eb0a3f8344c4dc000140242092e98f110b79576a7, 0xdd444d8932340c81df56ebdec461a51572ac5574f8e300091cab156001a7b3c9575d39ecab800ee0f45992b7ee31da05e32666ca73c9e5001a0e95aa7b02989b506d0e26f8df000d06989d3be76ccc05b547fc1d0b7853ab, 0x770aa14f50bb7eefcab000ee07e0c38001a8f17439570019e74f67dd3ef15e9e7a2ac001802a05ed9ef4f8d47a59e8aa800d0640487bd19ef7311186256ecc902a8f8d72170c15b02c61e2282537a6f8f2c1f06698a250e3, 0x56ecc999e322ac000ab3752ab9eb3c9572aa001e8aaf5989af5ce18a02cc8ab00020243de8cf71c655957acc4d7862c2b321c6001e8b6a5fea81d3b016ccc03b8be78edb9defafa2aba7b3c9562af9e9e9e7b30e7cb74408, 0x9a691ff22b194003b86703ca003b85b537c00065688d0ef1865000d06329e2e86194003b8afa602d99efba77cec01502ff6d461cd21fbded864ae8ce5b413606d7245661c003a77cfdc775d062bbc5c9aef62f7b7cc3800, 0x2f84dde881350085cde1783356a79fd4c8ca43c80a641c6554656b9d77b7d11a13a02220006837a33dc5dc014b6da97faa074ec03b8be7214dd63b6e75f49d73d0d42af9ef3c95630f40509a8f02c328df2da26b5cb759e5, 0x9014146190a001a9c4419510463d2ea08e8bd107e90644e2ed718b61c604ceba80a0a38c006a7111d10830bb1fbd15570ca34038c00014e5232800014db42d800082034974c7ea7111a392cade4b70045d8b62c3c887eb3a, 0xd08584be000029e14b0800d4e223a2195104974718bbafc230958136b655471800024554aa800596b47a27452d02d36f222eaedecaa8001c7a9c4419510463d2ea08e8a2da7bedc750b8c8501355c8f45a18e21638c001d7, 0x222afcbbd6c321447334da272550e3000677994fc1100035388231e9744411732bd13a28e31b8870cb97c16cea27cc011195e485013597a116108200038ccba1cd4e223a2f4432a2080d25d17623095813596c596127f, 0x8d92750419d42800076a0841000044cf341000004813e8bd11718d91777379a9553f6000aab5b2aa0000a6fa3f00000480d0267c5979f2000053b39f1000052b11a000010804f454b60340988220c0425098f90438d8b17c, 0xd61b5f572260007c597b1b44d93d3db32a026fd13000218ca0c522600002409e8d413b5c4104fd59ab86ce83d60b8d5d25be8ad1a3e47d1fa2f99d1340ae2b5729014c8851dec2f2c370d8da14000daa11a0921821045887, 0x7e6da97faa0602d99807715d007773f385f503721b414fbace934122cb0b69428a001c97b6a650015f9706e244fc97b6a43b1299eea5d103498c002e0dc54929021644e0006cc7c17c3f409e8d5c03aa35c7d68cae913010, 0x6f668484f6b77e8252d3d24bb20abf7447a40004176b107737a2f42a392850b33a24cf48005869ecffd2ef45e887dddf80003b8b9681656f600348e927a0b400072420e6f131e754ba7df726ad44174532a279b220b20a5a, 0x9002fa30800d1adec419a1213daded20988285a7bc8017cf680076b9f249864c41000f6841c4142c5b8934a1674f680076b107482402216752d093101882003b588331e9767bd2090082510b3a96849880bda000a2841641, 0xd08858b718f3c33e6e881929a324b32e5b128bd48c486d06dea6f32a21d17a204836e002d76e5b03d10ca05d89112000520a4885a3d800d6f1ae367458d800076c6c8d800044ccf8d8000d09098c285a7cc811931840065a, 0x5afab35747cd07ac19d134574b95a31018fa15c756dd8f668617c7a77a6748608441021c43800514f49703dae4a3d06c9b7cb42f8e547ce8a6dc003d25c0a29ed725d1a3647a013dafab3576b0574d1a30c6c1d51ec2be83, 0xd4019daee1d44a000438d9176f484380010fd13a29ca9ee8245b2e344adecde227a41735de8116c8c9f02887000db965ac277a0028e2e01b221d2d9ca9ee2d9ed1bc44e21c0051c1b2b81451b7d1a04ded20916c13f6b8f4, 0xd60ae9a347d8f43a8d0c7b85e0000a70f7a4001a49b431ef4ae6a5b69200041087a39d17a25cd4ba555e8813022894de364e8f481ac00f64ed5530b49000f4720a2570ba81c235c69387112800e38d71ae0007a390722b84, 0x44e0036a26836e001a4ae01b26dc438fd44e04ded0f48f9d14aacce10e000de22744e001a4ae042c5b8da18f85e86d049b79f3004db8003685b90b3491b2b812df455aea28dbe8d026f69049e1dae3d1e96acd5cce89a683, 0x5ae96d9d2145cb7508094d4c88990a00042804004813d1a8268e0d95c71f12d8fd17cce97290129a991131f165ec6ee1887e7e89c0ee2e5a09a1a4e9042800180b667bea754e408692001683cf4d000123a2744e0013b1b7, 0x574d1a3e8ea5cbcc043bda85e5f0005c8b0489e17800084024068134c8cec9a0dc29a40487e8d8f53e50a1e17b4000a690121e024099bfa03e1d728000840240681331eb2f70a14b99cc113000412024fdd1c5c036571c7c, 0x78964db9c7a00005252c6c00005230c610000276c80d5a2b0252c610000526c42f0008706e33b4128623e4f631e96c4a2260001080480d4c843c09e8d4b7d14be0d96763f45f0dc3407cb418103f1b5f92e846d1ab9136b0, 0x216a3d0924aa0253464c0191f4164c95c219a0e4e0002c36bac98f26e6f124c80043837061a6745323c0021c1b8ced04a26e89d163d0482151e8000dc4382080842f8c28250c31632e45fa27459f31b0a68c9802b2f5b33e, 0x21cc6dbc104106822d70aa1e5a0de215b6f00000a0126f0de0004a09773f18df3eb0b2880042f219a0e5080003253464c01208677994fc940000091042080023d31632e8706e082c8245fa27453ae1223601a596b093ff3e, 0xdce075d3be7600d9980aa0c8329b22645696df13ee53810d6616f02dfcffb7b0ee1ad476568006ccc05b534c6fa1b72a0716b514253000025eb252000024fc1f800032ec584455f94432147ad74fe20b20a7b1b887250a09, 0xa0f2cc006419432b6d71b92b656c000836d5b9dd3be7953904792a7788dccadcae0bf0de59e454fcd31beee8bdbc28ad8006d5b9dd3be76ccd1d3ee88811e238103796600076cae95c00044cae95c0005be0095c00041b6a, 0x7e1732c24a4074cb66272620220e86b6a74ef9cade839665164ecbac8a9f9a66e897dc28ad8001db2fa5f000e0cfbaf99dc97c001b56e774ef9d803667e6d2d3ebe1811ba781462e1a94f7cdf21032e80001228a51400014, 0xa0331080883a98fcdb5021dcfa0e56b786e6fc322b4b6f89f6ce4a40009f9a637db3afc0003c47523c9bc000024a0941000504a02c228200020b208dc43928504b169392823d197abe222510c85309ed47ad7dc89fdbc1bf, 0x42f9f4a06f540509298dbe81062cad000c596588812896e5200062d2725047a32e8706e15b4b71b165ca430ac6d6173e21740547a122b6000cba1c1b896e362cb62c0693f882c8328504ca037f73085b6e51ea090924a, 0x1b887217b1632e9fe645cc4b6c6c555ae94800165ca4129d164e00062c65e4e4a02b729256cc84b7b92814a218a8594c2042b6000cba1c1b91b2e301a637732640006dc42e504ad02a61480a16a04a036fa1749466aa64ad, 0x71e235a678e97dc283d00074ec05b33e77be2e3172d02ca35c0064105820e1adc311b90c6ba7d23b651635ecee61eb7707a0000521ac350019052d2a074ec05b33007cef7f9c0b8c878b7176b379f8c664800025d4e56800, 0x1b928280991a5eb1470ac5000208ad8101b887230c9c94842f9f19762c9fe17e8d8f59052df45abf288f8cb395b2807db2f28a38480f3b32cc6f70a099929ec9749d0f4da9d3b016ccf9c6bee77be2e20c62e974b4321e45, 0x957d147a00004ad3ac5000d6f9f0dc43802217b1610456de21031c2ea67fa6f4abe88cb2cbbbe9bc003732e73fcad80062c65d0e0dc1051e8ad8108c30be4e27f949cf88587a51e84962917e894064cc010f40018b197, 0x4de84b992c551f1ea5202c0490cf5b32f2c2169e21b9106ced0c20945d3e5f7a169960032f36a5fea81d3b016ccc03b8be7f42f7d7d31f4e6e8b31163130e8538c33d8aca97e6c60b6c89ef40d34833b7b4a400005219c33, 0x3e00041641cbc024041391eeae9a36b8d74c58cba1c1b8c16c06b605884b990c87890cd62b7334416b030aa6c9733ca015034b06548ad6f5af00fa7b03e0018b21c1b91b2e32cb99a0003d008cbc65d0e0dc10590485b5b, 0x62c65d0e0dc99a07db52a074ec01f3fa1948c7cda0a84e6e8b31163130cab9c433b01ad82d074425cc8643c458bcf53fb73344999f781a065819176bc6c959ea838ff29e20cd497583c280f8001db3a56080099b9780f824, 0x99ec7d39b599a0001c611517183e66f480d1b196d4cf0001e98b197438370414cb03e9557cf9c8f4a81807718f2c7e3638c22a06965e0fe909fc344cdd8cb6a65800ee169a668001059043d65e0120209c8f7574d1b5c6ba, 0x2e606c1200043837259eb69a4002658dc4381e80442fcbc20a6800b32d344124b39f6386680001b887217b168d863d65f1f910386979642f4a3e6880062c65d0e0dc540e9d80b66601dc5f3c79f44f7e3618f034b2e3e27f, 0x480004101f394a21970240f5d123d01f000c58cba1c1b928a7e008e7d0bcf8cb3b063843d00062d2eec07454de090003164383704107acbc02217ccb9a007f9f10b6b60925246c596a3d0915b788ea48181f001348124d1]
private def sub_c_0_7 : List Nat := [0x41202809e4110696ba626f000c9c72d0db267b99931792a3140001f01404c12724637d106e21c10404617bd132f905972d7dc972872a2064f72f930c53dc9eec9b3262f2543d000e48c6ccba1c2cc72bca2d7dc9ab6e5220, 0xb0bae580b667bedab73ba77cec01503f3e899045c2b5dd116f74f02dfc9f8e0462e1bbd9ff644543bdf7c8ee1ad68040d29a3b78dceca400002ba23d1c82add8bcf99129bdb53a7602d99f3ee77be2e15aee8f1ca1537800, 0x708da9d3be7913a814fee8811c2b7ba847eef725e0364de0000a4bc978000a6901014c6fa2011026f47208c55009be80d85d72daa524f955814c46c43c86169a5c89d40d33371c1dd0fed42837c1c9bc0010129b4040531b, 0xa0a8253dab510696ab3dc3948add37800c82da9503a7602d99803e7dcef7c5c2b5dd1c0b7f27edecffb220ee1ad477c735a56a0023600a027c918df440230bde8e41b955308094d4de9ee814f950014c46aac88790c4185a, 0x1069698ccd00008706e1a24cc8a665800789220b9ca40010bc4e6b67889bc0001f01404ccba1c1b820b20f44637c91130240f51b0c781a4de840bc220a0b61104ab529a20d2d5450f400005013e48c6fa23d1c829bccd267, 0x602d99f3bdf1703bb21cd18ec3b8007715f4c05b33df6d5b9dd3be77e790722a7edd1020f2ef71d6f8a8ed1e50d344003016ccf7dd3be7170dab73b0054190759a7dc8902216f02dfdbd9ff0ee1ad4768fa871dc00104e41, 0x6c9532688000f42080f81101404de899743837320a264de96e00a803941225214520650470dc532cb7665ba91503b90b9783788a6d49011073e5b505311aade21e43c0d4bc2d07470922750385cdd83b7428544c002683a7, 0xdec574590006cca83b60b24fad2e0469ed41c097bcd800004922a45000914d156748a0010e0dc21c2a914dc55bb3500042fd6d64de23739a60015bb17a48395994959a40006e21c85e841400c34cfad9e23734cd32ebf90e, 0x4fae126c59c340df1b7bef7ea001b33016d4f47d727d70988e046a085a19daec979b0000092b656c00008a66c82f453da0901404d22d85a982c810bf50002ca0dc1fcdc703500b2001904593f560136322a7e699ba0cfe70, 0x57094df6cde0003b66d4da0002266d4da001b4e784da000028098e56d4f4759b8455ba826a0001040440501364e3946e21cc82f453dcd38028259dcd0600a81f9c6c03412217997788998b9cd4b0afd5b25c55baadb9c643, 0x9c39153f385dd1a7cf295de2fbd8bd87a0014025d4d495d3840001101404d938e5802dab73e417a29edb7c959a99153f3857e102350646508d7306bf000002809d001cac01503f3c82f453df38c87acd3eb849a9912d04da, 0xb2657130d01bbe2cbd7319c87ce11300032e8706e082c8207de880a0260461787a44dd14eb9173951b02401a9a341504a7b677341d3be79a534e00d0040940472b277ea51481dc5c0cb7665a297522a26f3191e62c9f828f, 0x90334a924d00a6235b5226c86dcd816b3036fbc2d42b7e157a2c8004120287c011177ad8099287a3904eb92b9a5341b52266e6c9c0dd240a6235816437dfacc2d42b7e1579fa800029165f8000600a8320bd14f760104811, 0x4121e8050f81040445deb60264a1e8997438373208487eb16510327963341133179a47bae5bef218fd4000821b8870cb87a0143e0243f50264a1a90bb023164bc19a82732f5681a4dad5807c5900082408eb601404de8e41, 0x250d48cba1c1b888193c13453ab4c794d18aa40864597de7b8dccd292acbf034fcd7335322b85d40f1dae61c9a2000a680a02688320bd14f6c5c2d4fcb010de23eb90beda9d3be79b5b9eaf27e70bba2d0f0a3b8fee2c800, 0x283d013250d487c0bb104045e899743837320a7b7ebd156bee4997345ab3a93682a2e51bc90334a924fcb002375ce436d4c05b327d7090235042d6ba19e4bbf500002809bf5dc8b5fa2882c82f453d87a1f00445deb6, 0x509612c000fd40507a0264a05d88202265e68f453af4911ca1052134d33cd300020b208530f40287c011177ad8099286a465d0e0dc99606e09ead03510dab05aafefbd814d300065d0e0dcdc3408b337a952841024d1, 0x6a43e05d882022f44cba1c1b9905facd3440c9e6a4d13af3491ca6752123f56d9329aa667cc950a616a21bf50008706e1b431e1231cf459a80003d00a1f02ec4101102665d0e0dc9a66d0c7848eb5d156bee4138d58964d3, 0xd7334c0030054002809e419565e1105849b190e3b738ba934400082022fd4c8a1601445c8087a1f02ef5b013250d49e8a1c1b990510327b968a7ad20e4c3b937080f4129ec861e47dec5e97821b002c8590000141e809928, 0x370050134388a4bc480420044cbe412b9d6b70a099a220d2d5459c200059082022fd4c8a1601445c8098502a1e87c0bbd6c04c943527a265d0e0dcc833ecae290eb483930d84dc2d913d90c75203df7ee462f34697d80, 0x104045fa99142c0288b90130a0543d0f8177ad8099286a4f44cba1c1b990514b564205e1d4c809c34352e9669a33d90c05311ac0a21444c86fbdc205a513a83addb170ae90e0d5e8bd344000117a39053dcd1eb76c75ccd1, 0x6ccf9f738f963ee308ae43c8822b59c420e398c386f97b9c377bf02810fd4000ed1f23e4001b81f23e40007a32e8704100a0260445d8f87ea6148ba163222ca69b739a3b9133add38603d2eb64a1b610ae0b200134db98b2, 0xd0f34f7436d374f860fbf36d4a81d3b01601dc5f3c769c27968f2fa5503ae06d1d7444bcb66505483ac000ed9c3384001b81013840071c6dadb400641d07a2343b7c6fd90e69800aff6b9b9b5b6b1344006411f00f5b53a7, 0x21943404352abfb9cdd44f8a1bf898bfea1ef802e1ba001b9f41e886fba193d808190a81d3b016ccc03b8be78110b7816fee1b03b7b3fe7bc5742697402cb5c1833e411e3880bbe1ad21cdd000d0790721e45718df53f688, 0xc8357c443f597638d44683a0443286cd11d6df0dd688ab86ef7ceeedd106c59f0ddcee9df3f021d600320e83a0443286b7c4fba21bee4422a6ee0d9ba6d46e80041b74ef9d80f0c7e7ba374c62eea339fdb006cca8341d02, 0x4386e9d4b586b66e8001ba062c58cba1c1b840db699d596bb297ca864e0c9ab1ba000d905503158405b9f0324c2b767fdca64edb40003162c65d0e212e643214c20558bcf9adb6ea5edcd93ba9b082a8dd000164c583d082, 0xc826e8bd24aa5f2c5938e120e30ca70997ea2abca01929b72a51d675d8b752d2c27fcff8003005419079c64368ed2f59cefc88ae1ff00032e87007ba9064b74545ca7ea000cba1c1b8b2d761f79512a45403220f729b6800, 0x7fc000cba1c6b6dba622102f0882d2a392cc616c236d0008c5194623740003d0eb1760204132e164c58cba1c062b0e97b7364e384dd24a6dab09adb6e3eeea52e81a155728cd267a0a3b9ff0ee00082418b1632e8706e082, 0x7a209d3be71f2c7dc6643c82457226b38f26e9b6bfe6d422f2f0082723dd5d346d71ae86e4430b513d350ba530a424aebc3f47b9f7cff1c22e8005053f46f0f75a5a5e2a193da9ef2536278004205e282a392cca20c2d85, 0x33384000f8f38db4000bb1f1d15828ee0002c98b07a32e20b208eb1763b81eba77cf1e47cb1f71845721e44d666e9b6bfe1745994444fb0ade8c28ba000c58cba1c2cca2356d8520e2a2b2c4f00065c593160f43ac5d8ee, 0x1414de5a51516a6b394d9c80018b1972cca2227d856f46162780062c65d0e0dc43082671ca9034b2ee618521d3e51494d9c6000cd2679c48e4b328830b6167180033499e82ce20008411024a344ff9b6b58154d91ab584, 0x42432193addd6d81a551e44cd13c00107f2959ca6ce900006965a7f9c80018b21c1b82094c0c34cf60254b2e596b0a6780062c65d0e0dc89f38a720c39632a40d2cb4fe6807c03d5f2a81d3b016ccc03b8be763ef7e67c4f, 0xcc4d1b5c6bad7817dc7c370e9e224bac1e15344000b25d82e98b07a32e8704125d035392715cc6db719977450102a997ccf0002e8593160f465d0e0dc10513db69a015133e724e9952669765ccb8c0540cb2ee8b61680008, 0x3ee2d19731f4e6e8b316112c6e8538ec55f9b199160781a9f276000104075d3be76d42c9762673342e98b07a32e8706e6411509fc0a8194736168036d4243214427bb8c2d19765e0104e58ff5a5bbad87ba737453464d2ba, 0x105056eca86e7724555ccf280667600099f13d0e0dc1052c6688839d80004101dee2bfc592ec4ce6685d3160f487268cec30a8e5b69f765dd16c00085102a997cd1000be8593160f465d0e082b980540ca39b0adb509288, 0xb8ccbd974ec0002c98b19743837271c4f9d934654ce49a20003d0b262c2e8770dc1053bccd4cf90134441cd1000c58cba1c1b92a67701a5977327780021c8700413f15532dd4cee0002c98b07a32e8706e2ec99f3b083928, 0x32e2085d0ee01138668cec20e30c72bfe430826bdbfe0001e8593161743b8cba1c104b50544ef89e681ff79c7fc000041975a82a85407a4382089fcec75268a77800164c583d19743820883928010b50540aaa949756593f, 0x7cef7d7d0f963e4545c748b4b112668680ddb19f83220b7035ef0ce349bda708007fc858da0b20f465c4164120e4a0618e55a93bf930081545e1251a2409491ac16607b695d3be78ec3e721b1fd664572244f0002c98b07a, 0x34552c55364b996100cce10002ec7c6e460b13c000b262c1e8cba1c1b820b20bfe36863d0b44f952840bc220494812920191925990c05390223670ca01dcff8002202f08400460f344d59ac03d27ebfd503a7602d9980771, 0x5d81ea278085bb384cd21c1b820a689b431e858f0f5ae773b1bd500a02825938215112c697b2e8f458441affee20757d31f4e6e8b316112c6e8538ec55f9b199160781a9f13e00003253464dcc67c2a8add499d80011024a, 0x178e8894ec3a4d8697e32125200321e4103baccb1e1389e00104e410a6c09f785a86020c4681dc8658f59e137fc000593160f465d0e3fe33499d7644f010b753e14e61e064ae2c54fe5ea7618f99e9f000197164c59ff267, 0x7ce07627ca87bec7d38a73178e8b61ec55f8b6b633210002c9760c90325359f1663349f1adf3e62c1e90e0dc1044a072808282b74ae15b95063c5d4e2f38824d03a93733fdff23c74ec05b37717ce07627bdf5f4c7d38a73, 0x811d243bc2d7487ccf9800164bb06481929acf93e35be7cc590e0dc010b74ae15b64263e54549206c84000b262c021760c90325359f27ce7c570adadd2ccd6c3d21c1b82085d4e2f38824d03a947840d503a7602d9980771, 0x325346496658acf9251296422ec7c6e49401208b92b9c4824f9e8321964ed73736041750ad2486cca02d4950ba002712092c220db33016d466b20add2b9ad99782106377cadd240a6c0846bef93190c2d27dd670da15bf0, 0x3e6000cb99a4ce175878b25d89f1ad90be7cc583d21c1b820b208bb1f0d4b720483ee2ea4025d03445d0b961a033413db3e6d4e9df3a089759153f34cdd12fb851290002c97619a4f8db9ad90be7cc583d19743837041641, 0xd74b757627c6dcd6c85f3e4388494441a42e7cd04f9c4f6cb8d032fd6c20c551b99552617faa074ec05b3300ee2f9c0ec4fb0868b5e3df5f4c7d3885f4e6e8a1bec3d8abf36305b644f7a069a419dbd8f98000120216edfc, 0x32e6693385d61e2c97627c6dcd6f9f316438370416411747ce8098532361010b2765d1eac9eb6eb48392eba942e5850490c7de16a1b42b0d40adf802b000668cba670bac3c6e48017420b20929cbc2c8041391eeae9a36b8, 0xcbc0209cadd1eeae9a36b8d740acc7a16e768128037aa0208593a094f6a219752f963313ce083d6cbfd503a7602d99807717ce07627c9a7bebe98fa71d789cdd105fd870df62afcd8c16d913de81a690676f605600094808, 0x27e5e2a554c5962a99f3a92b64e4000c929a84247929000020cba1cc8285b932102f0881021a2a48064b33567520f49fba77cf1dad28f9c86c7f59915c88174000b24f8d6c85f3e62c65d0e0dc105904cd2675d817587929, 0x63e9c5398bc745b0f62afcd8cb6990800133611ab1857534053333e42a0018b1974388414c54aa02068c2901a987cc0005d010c58cba1c032534649662b84a49ca096da6811e2a060113f9c476aa575110139000022d2d05, 0x6436949fa151cb3baa61019f28625888311a0758f9634e6e8b31215000c58cba1c412db4d0321420a6061d4aa033b80d101a98c840021c4126800431632e370c654a034b2d0a8e596220d503a7602d99807717ce07627bdf, 0x1b820b209f3319c9aa5229d5a2e80d2cb202584959d7a0220e82a7b6d4e9df3a089759153f34cdd12fb850ba0000ac5927c6dcd6f9f07a32e8704105d1744e4f998ca948552e85d000870cb9393e6632a52cb0340218b0dc, 0x1532e52211740003d02b0123e05d8b262c65d0e25d5107de517450ba000593160f465d0e0dc4f842dadb6e0561747c3522502e80c94d9408a7a283a3eeb2c158000f4174943521f02ec158b24f8db9ad90be7cc58cba1c, 0x22fd1746e4144292e4c302a484e60f8f54f9a49daa4d5e476179a4d000052acaf300091d792f20009d9792f20003d60da0876c8d4eca154f80000a55a42a00123a084100013b2f34100034681dc5cb4134235d2118926939, 0x372027a2e8dc8306c41a3c44f414a99d93b0fbe4c05a4610c21b06a2a6001043021eaedb2a215699ba77c5883b000346a27a0b07c04f45c83a47493e55a07fd791d88878bb7b05a71854df7e439623d5daa315e654c00009, 0x2cd280ae16165e3bba2917373cf8858483eeb2d62b3e2b73fc6737b342424930ce000040dc8aa29a067468ba49a54df9aff540e9d80b66601dc5f381d7bf8b968268d20d25e83ec5b56e4672a8deddd5f09a97da33800010, 0x1040435b68d164c58cba1cc8263d0b1e19a81239dd016e7d1509732190a21d4caa1545df9303e44e2b47ac98c8c9ec2d4f68cc14cec00010668484926900858a98000f40ac048f8176208086b66a42c98b1974383700c94d, 0x9ae7fd9b3b6255952ca92d393bbb7f92a00091c9512a001a37496315a0ed5a6348c5da09c634bc867fc003ef9301693dc368861a8ec8000a4c09940f5555750290007df2602d27b86d10e7c8520a40006707a0560247c0bb, 0x81abe9f65b9644338000ce0f40ac048f8176208086b66a5a345931632e8706e6412a6760758eee8a45f9f10b3ee0c680a5d034b2d0932f67dccc5526602c148ec8f5255728290001060247c0bb021ad9a968dc820e555438, 0x12035320132f8b8d8ca1b1b22ed2eacb104b0d61010216d6c18b7665f5f815f6b8781740007a164c5815809176148da35b1d63b8158000f40ac048f81768704105d2c21497ff7103aded7462e5a09a3483497a033829000, 0xb875148792d0001080480d026784e79bf2fa8539812a00002406a64026998f887a1ea5e8cef3e3c352d368f500002406a640267c53314d20243e809c51d6658608e12203d40001482c3ac00212e65ccdc4d811c21e800042, 0xd1a54f985015ca13f4250283150d40e4ed6e4b94c97c5fea81d3b01601dc5f3ae88ecbea06ccdc28d056d2c8a1f6a3249a41a8c10e66eba6c4ec2780029a40487e8d3420ce8044b0be5f00004201203496e5ae4a850a9800, 0x21e04f4685d1f1d118dae367696c7e8be1b84d07ae83021b5c416aed60ae9a304f31f50eb06848fab9475730ba8f685684f00043c21009e88c6c7c2e34b60353233b17c3707e8132683d40812adafabb582ba68da0ca6901, 0x368b7a7bf4522e87236155027b88ebd242a6000094f425400004b1b01a2a16b81a3ee174000420120348790129a99027a184133e4f8736af80405431b154999d484f0001080480d4c81d827ad703486c2780008402406a64, 0x31e97565f47958cf98b17aa0276000218412c6ca9c745c02a0c2df4b8296d8b5a25116c680f3e3b0003538825c054cc28a82f9cda7cc012cd688a9800150c6cd06754395e8be000d4e209706b1af806600966b864a9675a2, 0x9f259a00dae0ba00004b1b01a2a0c2a094302a9d4b733b13e4cbae0c0a764000aa012c6c068a82cd005979d800017404b1b01a2a104a1802654c080aa752760b3401b4417400373154838b2218412c6ca9c745c0438c29d8, 0xba81a856b6a600ba036b2b3fe8204e99bd22851c7e5449a00346e9176c850002bd5de66e8999b000052302080008b907c858e0ef9cc09dca87fc00014c847640020943002406985150c6c2e9f03b3a0c08368104ea57020f, 0x1203408082e6c3657024d9f20550b1174f876c5f24d00004a6ea7c00010804813021b5f576b0574d18068825c03650c2092a7a1117f36d0613c2ee8d032324b34014c1537992cb3b27dfa2d028fa8582b8eaf1308e24d24, 0x3497565a609ee65c15b169f236464c012b8cf99795b206f1179800e8bd10243040008250c00901aaa17921609096e7b1f25c059a7caf3000af63e2f20008250c0be1b93dd5e8004128606c8bb9ecaa00004209e17504a18, 0xd080439d9c56da00104a1832eb81dfdcd4b6cd800209430bcccbd7ab8297590800412862e1d7c032bcc0004209e17504a18012937566d75e67c23a2e0b875f00ca4d0009342104f0ba8250c00901a04d79f4522ec10fbabd, 0x6d47fc36b2b10e0012399b3360013b19b336002e8d895d86df4699b001a3456b6a600ba0cde91428e3c4ee5413a00104a180130067b00d2cc04f4695cd0604148ed7b13ab8756b08faae9a329100004bac3980000240990b, 0x1d6a881733732e6c18e13280002104f0ba02526f4401a04c7c3213e0bc8f0a16412860c7b369f206600a3a6dae627b166193a34438ba5234439de83021b5f576b0574d1a3e8571d508e24d24890653c486a8e0274cd9c3, 0xd1a9347c7446427c17921631e7859b4f90330067b23a6dae60438dc128c58ca683021b5f576b0574d1a3e8571d508e24c33a497502d09d15a66db508bc1d875c78870003b4cd99b000224cd99b001b4e6a99b000050ca194, 0x32c934e55cd0f6b2c2e8000281ec3d8004c096d0a39849a00123a144280013b769428000214d7bec424ff80041286358aa83e06dc0035b1fbd14aac6c1b37344e99b000c58777459393204e80008413c2ea0943002406813, 0x4361d80004201203409a184121773a96e4388f67b9f0e6d5e8080a86b6bcd701998e8fffa225ba577379eacb0ba0010c04f08402406813d1a174438fd368d6ccd9b78c31f13e1f0edc04179f1f3326a0cbae03ff0bcb252b, 0x1dd770732b7605260210000ba1080480dcea5b90e0875c63645dcfa10e0002100901a04d1ea1c2dd9d42e84f5ae96e5187b21c3259d3524f8043a39457123ac858c8b0a21c0001261a1ec0005d09e1080480d0ed28d6b81a, 0xcea2f92e94eeb52b27fa220ba002c2331f29904f5083ed61092d21a3347eaa6015a033e5097324308165a47209e000210090260342785d0ed9d4b721c10fd17a21fb5c6d486c8bb94620abf2c30359040835b6edd1c1901b, 0xed696a7b876000add814980ba00003848468025b26a7c820285541f8366c12ba5c5287a827883ed66a0cb84204e9682e8150340ca8437a84c7e90584641c70f3aa3d9ee0590c2af969274a704f001531302ec3353899f21a, 0x1cc176e8f6de713de279fb00044df38b7001dc0438870003b443887000224438870002de0e887000028190072dc8733af4747a05b990095d80783a81a03205753e4101603c1884f2062a9b22904173f680b271cc177bcdd1, 0x47a05b990095d80783a81a033a9c819b9154d91f49fb9faa40f501d63e9cc5e3a2cc5845d09632d9ce1852a4ba47fc9f8bc00002803c2c6b76c17e3b23fe00004b641546e48188760001c0d01902ba9f2080a332c9e80f79, 0x2c6e34fd8000eda9c0396e4399d7a383217803e3c80a47a05b990095d81d40d01902b97ae0dd1b9a2a1ad8e564ecc475583b0aa41881ea3784fc00076ee2be97fae881ad0580b667be2dc43b0074e028190072dc8733af47, 0x5f4bfd7440d682c05b33df6d5b9c5bba70120291e8165d81d40d04227e8623b54440583cfdb14741772eeb1f64e2e0ffa0b6a777b54657a5c4fc0036adce2ddd3d39bd5c29058001da7fcff800370a54ff800d4f90f31611, 0xee15a13b0006d41c404b27dce2ddb33f3cbdba12e6e9e04a163170d9f518f7bef93626bec972bebe6bc001af4abdb0d9353a726bc0041b8b69700036adce2deef6a8caf4b92b8000eda9c0396e4399d7a383217803e3cf71, 0xe6560c5e00006401c0d6a7c820240567547a870b7075e8e059760766d4bfdd3b0010fdc5740b7dcebea06b4117803e3c93fe7190f079fb628e82ee5dd63ec9c8ae44115accdd1ff4ae6bcf2f0ae2f7a915b537249d83b000, 0xe068190763866880c815d4ebfd80087ee2ba17d40d179b01c6738614c7d0da73413db9acb7a0901cd5eca91780017fae881bdc57d0070340c83b1c341c024d1373015a9f21e0f3f6c51d05dc056c7d8b76e69d77e621e4, 0xdd64960d809386689b9c225fdbda0040c34c600bfc077b68c781a367be30d3a04f6297149f800836128b4eea30660a0393200107f6038c63e9cc996ea226c4991a0640efab75ef6230489a5042e70488002ff23046000009, 0x227c777595fdec77503125e91b105404801270cd101927f00a0b9842ff01e10c00464d0d1b4b27f241fca6c676408ccbd2c5f4c509f800179a9c0381a0ec0c8059f71fb1b091643c82acf079fb740c7c8ae441724c889f1d, 0x63e4fc2121b1ed3406fc156f52a43b000d4e2f00381a0ec0c8059f71fb1b09160f3f6e818f915c8990e0fe415662e4991132bfbd89ff6027e0005e0070341d81900b3ee3f6361223f7a9f07e43c82acdd031f22b9105c932, 0x4aa0f405c7817865aa924a44068868d432dc1d4688000840280398f4ba4fccbb741ed750b20d11a2003a3cfd1ec3849f8000297847b00041cb585e00001201f53815032068190763866885e00b3ee3f636122c8783cfdba0, 0xdec758bf9b431f7044a1300004c3619fb4e24c000218d4e10841c1f00ee818f9251bfba903207dd7bd8981ca2fe6d0c7dc11284c00000982a8250c0079c53de5599721cbccbf800d4e1084187601202803d45632438550a8, 0x3684c00007601201f538421063450c20926190c481223946bcbf9b431f7044a0d10008826c9af001a9c210830ec02405007430824982104415ec24c7834c4c0002dd5d91ccd3000431a9c2108383e01c9860fd80488939ca, 0x4ae5b8da18f0911b23c33ad432ad2b8007459890c41fcbc01e7babd8f80acefb110fdba8af6ff825be7810b34ae00003ea7c86488e52180120284189082a4c06e197438c584a4e431f38a71cab6dc43ad29d42fe002bd4f7, 0x80ea50006a7c828c548e0f3f6e818f915c888c8700e000107f601d6dec460af913624c8df5738694a44006a7c8296a0fc1bc879170938c2442e58f97f4ae74f75f1ddd444d8932340efab9c6f6694460bf80000e7290c009, 0x4b409e0fe5e00e5fd18ab31c0a5309e4471ac7cb1a73244728d9127107bd898207057ba98887e2bd086091c92fe000039ca4e68620fc1bcbc95daf1c9ddbbbb81eef12f08cd91df091c267bc120561f8d90005668c5190b9, 0x120234981af32e8718b0949893916598facb7327110721d2acd900013025f7717f001a9f208d14b41d80480a00e860bfa10494880d11afed6382bde43c24db9b21226b072823d89c5665d8b0946aeb2ee604700086353e41, 0x39383cfda57740c7ce4800c82acc8a925c8844c5c9324ae0035388300e72b208274b46c80480a38ca44d793032e8718b0949893916598facb7327110721d2ace480001202b2f007d4f90f0938c244c7ce53a2cc45fde0883, 0xdddbdb8695f26444d85000837a9f20e634e7984ef31fdd64578ee442262e4991de00001d4a8bc394024052a82e3d1c9fc3b32cfa57180052a5b8da18f3c2cef9d93491840c70d815500006e21c676a54006a7c8209d2d1b2, 0xaf8c400014d1932d18500001201f538dc4380ae58f6b20e30c72d7b5c600003848012029251783448d02f358752d6d1a000610c260e1c900034753e410ec09d2d047364acf2f1c9782b8cef17f615988bf80083e25cf06f9, 0x839c0477c077f26013a40062808d7d02300107c991132bfbdbb071ddd68186d4218386137c0f080cfe57f274818c506d00001201d71d2b62066593e7517c59a58d8c186b8c0000900fa9e95d1c332c9fb5d89af430c5430a, 0xee15a468800d8c11c23800ee2be97fae881ad0443b0074eb69d9322bba11c00076d4f9072f00783707c688274b411cd92b32fe0f49104806383cfdba063e4552be441724c889f1d2bfbaf7b206ec0774e4a345c636b3187e, 0x73436b3a9664ba3bc541f71e08af8beeb348f802646e0de27df806f001dc2b30f0001dc2d60ef000bfd7440dee2be843b006d402403ccd1fa2a0da0d1457c5f759e5348f802646713e1d02e171acf17c839bc0f325c6d000, 0x4e3ce0b66c5549941bf649d91b1c4fa1b5969757e0a86b7536162120de0000480a00f9d51e8755f95485435b5d95344f8005feba206f715f421d806a7c8201f60748c2391321e0fd8822b59ba0628c7da7047c32e471561b, 0x9198b089fb654e848aa71e705b362aa4ca0dfb24ec8d8e1cd2ea88858d6f3a9f70e600004a184126bc050075f938a7bb5b0e738c39800ee2be97fae881ad0443b0074e02b2f007d4e1bc8ab1f4e6d65d1048cc47ed953a1, 0x29ba9f20b1f7180748ae43c1e7efa4644629b13599ba08f865c8e2a7343bc544cdaca2f92e9073872a56e847001a9f208760461bc39b1f71845721e4437408c006a7edddc57d2ff5d1035a0887600e9c0565e00e9cdacba2, 0x8491117aa021bc0000904656803a6421e02b2f6a75fee9d80087ee2ba17d40d68211d39b590e6e8b316113f6ca9d0915e705b10db245489772837ec92b697e35b9c881511047000bfd7440dee2be8048232b401d32266, 0x9ed592e9f364f3f4118005d8b2cfb8fd1512a56a09f0000281190f202534378074c8998e50bc0e61d9c4a8f20638565d811281cc0013478840c709640ec0005e0070469913310f0143f5e246c20638565ce42c8a3d11073, 0x32ec5827a05b98848bd0aa2b6ea439800179cf885a8f4253fcad8e178813c000f8176364412c26b67df9aa5d056587b584700001c0500904643c8094d4cc990ad26908e1bc3983d0900c44f81640ab7530f3e6b6db9d49f7, 0x2d02d252a3d2d0003a3832036b58fb4fd2fe0000d0820200c8fb5dc2be0000981a438c133af441b22ec4157e5879040835b6edd1c1901b1dd7707305d7fe96950300e7190c6d6b322b91078000c5b8b9340da0000c45e0dc, 0x6f9a18c2000022dbb20e8308536d9eaff540e9d807715d076b9c2fa81b90da0b7cbcba21be95fc3b2d8ffee94fb020c0000029abcaf800186394fa8f00000690e304cebd1009a3d1e057cbf81055c328b46e321632800745, 0x21cce9a94802ffa3932e83023906b3a3d6dc2d0cef32a02cc4faa803b2611b9b021d66cabe2a0601ce321b7cd67a234315f3bb2d865000ee1e08ee800029c44d9000c83a0c0c842300a9d554fd540c03b8a58e703bf21ae4, 0x9fada97faa0602c03b8ae83b49639c2fa81b5f321b410a6df29b43181c7fc3cced3ba00008b6ed07904213736043acd957c540c039c6436f9acf446862be7765b1840009910e304cebd108b842032068651d71e017a5a1a8, 0xcebd11401dde8e7911a2904e8f4512b58b6284cee80047adb9ac274000a03a5a90468001402674c8c10eb85e1e12d08704267520132d67d1d905a90c93503290e675e8845f4181147a981b7298a9b404ecacb30860153aaa, 0xdbf5f971800104ab85a6e3216774000ca4c887182675e88108eb8f00bd2d0d410e192ce9a9480d1c996b39dd3ea9d008a3d6dccc6a6d85e6432800747036c9d6b4fd4e8001323043ae178784b421c1099d4804cb59f4721c, 0x8022ec77dad1d6cfec2b2b00004f99641084365703e91d761600afe540c03b8f38c8636b1681d22bd232262fd67d998832a001dc2d1b1000010813aaa55ef07278575fc003a390b6b6b8d65dc41b2b59c498a1c2b8c006e3, 0x268f4eee41021d1c0dae3168d60cef325962a881b2a65696957b361763b9ff8e60bb262ee2aa194003a3f4403645d6b0eb9fac14ccc01a02cd800641026bfd50300ee2ba39c2fa81b90c6d62d03a457a4644c5facfb3310, 0xa0a39483d82180fcdb53a7ee2f9da1e78cec90a313fbeebc34aebde7b25bdab800180c05b33df74ef9d802a0ce890466f908c4fb5ee6778b62d428ef67b65c1a1800802a00b3b2a000050091672ce0033af44084c110e0ca, 0x6d4fcf3a21dcea9e4722a9062911481459faf65a1cdbcf19d9211388c45bfba84d2baf68000c06019d1daa4119afb73badc7b200150674cf19d9212db7f6ed4000c3420a61cd39a00004b1239a0001092ce8ece88773aa0c, 0x63421ff265155694607479fc03d93a619fb00000508b52995ff000f3a969f2800194034ebe7443b9d7a2117085a392c92b654d5d080c3615204d410e9f2e680c031488a427ec92180f69ed000d1c964d44f98ece9df3f71, 0x35a71e0d8c0719ca9b0621cb39de0b1728300016c2b480f058001037d23ac193056acb8206000e8f3f8bfb58420d5855364a9843e03000e880301880d3ae45e004012b90086057eb05b8a000009fd3f593c02001905f280c, 0x22f2d0d410e6a5532b3c182ff1079f0c038f405c63316c18872cf2acef058b9172000034070b45d9cc8ce80c3af9d10ee75e88892034186b16c5074180000300700d3af9d10ee75e8845c55364818dcd22a0eb2299570524]
private def sub_c_0_8 : List Nat := [0x9693f48785dc09084002ff540e9d807715d0a6fcea79e70bea06e1f620d048adddb48e814d800e7c42df1b89d630740000c01cd48a2c1871242e0b0000859d46567443b0010800d186c280729850099e0de417ca030ebf44, 0x43b9d48bc0042030d40298520c28b910f48099a0b126b443027e8e183a3ba0c172000328070b4e64677a200c063904069d7ce88773a8426a44a06c8bb256dd877224afc9947329b55e3024c4213b23b8003641553f908290, 0xcebd10b92ff540e9d807715d1ce17d40d302d040e9154718807d40050105ad5b385e8f3af4172001dc2d5416000a81807383024540eaff5d1037b8afac82f95885a2b48a6d8a400000108656417cbd100603101c034ebe74, 0x1c030189726dcd905a0ee33bcc976418802a020e8ee000030070426b0dccd126641dd1e7fd81662302802ff540e9d807715d1e753c998351ce17d40da1187e5a3414ca45483de8b57059e741d000108656417cb9d10e80d, 0x6ccfd9ef8bf17e003a21170859d46567401a875ed64101c030773e50628491117a4948f8b94181ca4a0a7141b13261814ff41cb5865000615404879a8969060000c3520c2a7fd013325c8000ca01a75f3a21dcebd108b842, 0x83a0039f80e424888bd2d67b40039fe41018f94188bc9fe56ccc9f6a000c96ec016acea5232795fea81807715d187f9c01d22ac420b748b57d996b000ce83907d6777679d85fb0148c4f8fbc401dc000720faceeecf750cf, 0x5fea81d3b016ccc03b8ae88ec680fba23426f7d7d40d21b3fda0ea0be2940e034b7c32dd52c38000aa4a0cdf8440033a2ae4bef44fbb5544684d234ff600a85d1a50cf0fb5d22f8d3f084006d54a094000042d1c59e408c3, 0x1803f21743514c24d1b8a6001d10650c320e4a19d8e5e7e3b8a09d722e109ed2a9870fa4d13da0004a3a20ca18641d9d8e5e7e3b85e03113275c8b842d1c9660eaa9655a740c94d3ec08abfae084308afd14ed763f1babd1, 0x9244352fa8bd417c6429c0708f86432a514c0039f3d1d723f0d9a8f310a8642ba3380e1029bd7c1b219e0c3212b0e00073e7a22655bb1790aa2cc45823670b8000424b3a3b9fe741333ff983d156ec5c31485898a2cc4582, 0x166001e8e740a6f062242ed40e91c2f498820033a289746a79c2678c398343a0918d30b80033be7e3b8212a93ec5340ca59d1c2f018e741336c45373ed72f457faa074ec05b3300ee2ba23b3757bebea06b4185d0e0d01f7, 0x45c6533b48cdaa20c858ecba1803d1ce810a1c0b4390e8d4f678810e91d5ee9d3e67dc32b0ded428a81c8000dab73f71540f473a69ed40679d22f7dd74273c0b329eeaa661c8001c077bc12dd2fef7fc1bdf22cce442d, 0x552cab4e94d3ecfa4d1022b8ab805323a7a2a2597d0548cfcdb57715f5106429c870da7b503a453f9e374408755e40f2ef7999500738a6000bfd7440d6d5b9df9bd1ce8e8d4f678810e91d59b6dd3a7ea0c9f8c43a3bab86, 0x5d8b58e41a03ee9968469d03300567d4c5442a9978a6001cff20be548c6617faa074ec03b8ae84f3ce17d40dc3f879a081d22b05ad5e2079cc8af41c8000f6ba20ca18641c9433b1cbcfc77141ce8264eb917085a392cc1d, 0x85cfc4cbe5902994d057b48c7223b2ff540c03b8ae83030588aaf4b56f68002124445e92541870c000210fd67468240a655ac000eb8cae8845c210c31ca41c9433be7f9d0771417b429b2080e7ca539c4a8f344998cef32, 0x22fb8998ac32e51200011714dd10651d75ac039c3042c82f94063da441b8985331586c9e0c7321902d36ff336dd5fdff0aa7b4000ebf4422ef6a1c30417c3727f3da0000380636e6c8e19ac1a24ccc2a5a5003510e000641, 0x420e18216417cb9d055460350d49c4b7348a9969205359f06d231c73eee3151033c3ed8310d91886b633b8e2326388002d601810a40cb44ca43d331a06ac918cc03238718000373332175c4cf9d629962f800530843a2031, 0x1d9d132d240a6b3e0fa4638e7ddc62a206787db044327c7b37519300045fa20ca3ae2996b00e7b4a61084181ccc28062905000c5c3042c82f975b45fafed90710e2001d108b8ca3ae2996b00c7b4a035b00e1cd12148267, 0xe7190dc26a06bae14e0bfc326000531d7195d108bad601ce187173e33a2d07100022fd10651d714cb580700c7b51214c28042010b20be5830389701933409197faa0601dc574279e70bea06e1f6204558a5a41c400320be5, 0x65e7235b4383704e8884feb5e362c21f0b58001b432e8706e08201204c083166b6274718881f09fe30acf0008412e966eb48127f999326003a20ca084994d033b1b2b0cc33d13277185a22330c001e8e41085ae550300, 0x6d51e80ce5e81b6f562448cc4d055d9631305b1526508c0df915e49e2ec8b759a47c01302e471576003b8014ae1180000195f4f69a0bfc1a6fa889c48000a81802fb7f8003b85bc7b4001ad8a811157d3f8d5032a22c28d5, 0x4fe0540c832b0a84864288531069025c9bbed9081c7af29612554a94cc7abb5aa074ec03b881d5f4c7d39ae85fee8a06abb671989a09637425b1526508c0df915e49e2ec8b759a47c01302e0408ee100007715f4c01d3aa0, 0x1aa100cef325d856ec05935a89563d2f92c638654b6a74ef9fb71c363e5e37399622b91045bf00b41d24abefe86df72babb08000076c945760012ab6a0e398cd88707ae58c001975ac872720dc011d686ab5b59e2a015882, 0x2c600167a204200ac4176e600a802000a1506d0cba1ce8a45fa2204b00064b30d544b728a19a563235400011344881e8e4138686d6ef38b9590dc26a070a19daee1d1aa001678a83680accba1c1b820b20b5b9c8b580475a, 0x7eb2542d44b589813b69ab87928c798d5000da9e8e410a71d9f8643abce11c2ea0588002c2dcc03258c002cf440208200110142a0da02b32e8706e0d59f858ec05851f0572525931c2354003d1c82894d5aa1c08e123b643, 0x18699cea5ca5f3120000129ccbe40000ae48896c02d6001dc57d2ff5d1035a082b105db9d3be7080044053d159e2a0da197438371081784406886a9636ea894c6099032534b315cb9564f722dd1c37880b1f61f292c94031, 0xed5a800b3e14a3bde310f90002080e82beda357b8afa5feba206b41edce9df3840022029678a836865d0e584132064a69662b928ee5411b26b750ddce6e6384fb1a51f258c18bf53563ce1e0f900004a08c1100065d0e0dc, 0xacf6a48090c44dd17723f88b3379f79ee8b2000093f87f00006a82b105db9678a832f122c214d1f359c7c800104100088a832eb3c6ac48b08572c9b730337296e80a29b044b302bedcf44da21cc83db47cc76c8686dc216d, 0x456e9c302c50c7c8009628810804249688d09c953273f82005a04f0c06a80005620bb7040022029678a836865d0e0dc1aab587cb27b26573ad5854ba06a2c9ab9f94048b84000002808c2f6a43e060a902b8c9c72e41, 0x4408405d8d9c8275c8bbd101c045820a8062dd8d10d51f2b58cb9999fc974b375a9515fdb25a94f6968c9b6a540c05b33000c5b9f9c44cc860943ba7d8610203a42da7009400011344038542204208100cdca6ac895ac2d6, 0x864c142d072216a6ed4ac555e198002654408405d8d9c8275fa21176082a1ad89d60ab0a7f2b70c5cc957966d631397faa0600ba10273881b90d3eeb37c3910eb2b07c16fc330660003886533b25661ba20424ca680534b1, 0x4ae18330d593a2798235b13ab0a7f1664081921943a04c09400042ce8f96bc8538610c84f09e00042c733051aa0008b8a604ae18710ca6764acc3744084994d04b12b4881080bb1b2d4b209d70cd9d1f2c38af214d5bc30, 0x1c40000c3d1902324d44f941884029ab784af04b942ed40d75c2f4913c0000c0bc7a39d2d8dfa532a2535a1f65eda829c257830bb50385749d243300014c75c6574422e10b208e26772c5a90d91764ad082202b4994d0186, 0x78f8704f00067610b474816744392ca0c1926a27cb9a030840a2aa97d2998112441780c5e8a461f8da97faa0601dc5744769bf0361089e43ea660c0628990d47105784b3805289e00014d7d057c281618a3dec2a6902abe0, 0x21a0940036adce324d44f98eddc5b33016759d1d19c0cecf862d9387705c800042d1c9650633b902ce8649a89f2439cd018552840a2be94cc088330bc4895fde8e7413c680fba11544a25503008ed06086ab7d4087dd1b4b, 0x3baab8416ac424888bd0d95c1a0e80b3b3950047e8dc59c7e3423682c6198000cae8845c211d714c09747259256caa40a0c6766a0870c96748427cb9a7a2061549457d29981106613dae5503008ec5cb502a19be3f0d01f7, 0xd6277557aaa930618002a06000779c0da3ba00320ab7930aa97ff715d11d86d62d03a4558862fb48e44c9800b236182e9860006839aa650565c8006414b4a8180738c8636b59915c882980002501a04c6574422e10b6ba59, 0x20d6b8d01f7423d1d32a5a04e6c9e0c430ae0cf232d600190550300e7190c6d01d22b68b226b34220005301001a04fa21171b22ec831722aad6d67f5a60ab08c319300004d110d91aab0c08376063904069862cd17eee193, 0x372c6cfb01e2c96047eb5b6771f11ea6502cb2f995dcb06b82be05356ef04970570cc00021117e883281281301ac1033010326cece50bc5ac3f46e134315d1e008e1332e2475a122f5404128000219042133b3942f07e8dc, 0x36658dc81929b0051d31b3ec078b207b9f540ac08ca1fad6d1133ba9a64c2bc8925d5f557b6a0e2b5a6024203c0000a4c25ac000216dd892098c98006b69fec1f32194000080bc08429b2080d52a72809825e8e4fc0d996, 0x341281303c4df46842d1db5f566aed60ae9a347d1d5a0d702ae4b2a54e50665bd3dc7e934803b7d35730327c14bd501502054c2dcc41a0000a20d3260000a5630cc00006a9539404c12842c82040530bc551d1c9f866, 0xabe040b90a86b683502f5be640780001231ed6c9ba0d0003645da5d596b4586cfab98c589b80001a04f4682508407b6be8e26eabb566ae5c1a0f582ba68d1f47520d2dc6d02433b326c6c9a6e344458f42281acbcfd0801e, 0x251b7d62ee304a10806031e662aa7ddcb13803c961995ba721024b1cea8760026d180e1800732190a3c7c2056ddb7d62ee35309e806031e673eee5999b08c34007426b65c95400004a1080980d03c3647c0bb10441961f42, 0x4b4aa000205e7c42f71edf55003018f33a20aa00068e4b33155400003c09421298e6432371a8f58bb7da91281f0815b72a861a615c319383a5e25a4211c89e5230c0962b7b3a993000aa45526601f08400185ce8a3c7c01e, 0xe5571371386000094212a870c81485b5bdc7b7cb97425500015419303c3e18da8f268538858e667658cb72643512d0bc05e70c000c981e04a109540f8637c914794e216398b190f350b82a6cb49400550817883affb20f9d, 0x54f164002ff5d1037b8afa600a82bd197af806600dc3e71335915a822a369a81298b200029ab77824b82bc4c00010a1c4b4186396c173f1511f2b3a658700002110e67559e3e265870001a91289690840036e6b67df3aa1c, 0x8b23f63e26503cb80542d4dc48733ae413787d42f406500c2b41d853b3130c257c30043153d10300001700d903db893221ccea12320825085ca8839bc3ea17a032806152d34190e674766c2c7ce3f13132c593084327e980, 0x4ab2c243863007dc7eb3b2503645dc13977d6cbc316d07200eca653a2a9e8852b4b0c0b58980000079542cb70c1217619d084ab8c9825cea871320758430e0839bc300c2a5a742350439405853eacc4c00000841206c825, 0x390610001a24cd0ecf6000084aa15700c063905f2e7433a64c0f0251b22ee5dd106625714820e4c203ce18aa6c9612d490f4cb0867b1780a66b60f9c75440cdc650586187db01ec27dba8c2000084aa15764103cbb0ce993, 0xcea109542ae0180c720be533a64c0f02517871646280206384f65819ff3f5ac331686302c4e786d4adc29b5d36c4b9e0c9113096000042550ab8c000c0620797619d326094c233b178716462802063867fb313d8d61d4b6e, 0x550bb0ce84255c64cc014e2163986a9840181209a33b4c81d65a30a35043ac29800000c45e4ff2b6c9ccc9f66b0d58191840003645d8d51aa000212a855c094c06743099d50ea581b22ee004faafc300c00003019d0c221d, 0x78c07246363e0212a855d9057619d326094a710b1cc960063e517900108178441131ff01994172970258000054c8dca9fe66626000615062c28152026a255c0000007b920f804a4d0e52956765b9320758709600001e, 0xc424fb3beea227100f6beab91415933256c44f80045f7fd13226000033282e52e08be00110210ce99d50e971b13609ecb431811d9b02ff74fdc57427935a4557d41681b6ada0bcebd1164002204207294af3f2e2cecb7400, 0xe4d0e193000876e264617364c0012c01e301c918d8f8084aa1576415d8674c98254205e1100998019d0063e51791662633b3904fad4d7bb4b0055ba8b38b274c8b25000841101c8c82f973a1784cb364d6c1b38ee330fb60, 0x21e407ca4183f2cc4c0000300c6c0f2a85d9c9192a3b084ab8ce8f84b0c9887f94203904c98255057297ce740182f133032ef4e24a2c814cb1319dd653867e4fc800c08862c221053159df1a408980000f02564c030e5295, 0x44528371401032848bd26c8426151dce95d858f421f9018714c8a580007294aa7fb047e4002124445e93624aa02054c2d856dde52b3d4c969a11338993468f51b19300007821193550ab8ceaec3003e18df244b0c951db26, 0x7679d95467543ab7ac13435500019d8ee550000e28314b00012c01e300928c9b0a29c41c61825445283710194245e936421334bb0fcaa8018d5d9d8ee6373a4b1e843f20021dadd9beaa00001e300928c9b0a29c41c61825, 0x3f20000f1804948491117a4d908412993033281856e218641cfcd4c4b07294a8a8b0464c00025300848bd01e494889364213270058514e20e064fcd4c636962506e2084031572a84b00033a01e20e30c128428443907d677, 0x76633f4767543afdac10c048d1f0678001c83eb3bbb3ccd991bf619ced9d19d8bf60281a0fa4619fbad03b23ded100a554a9beb7c6780003c601252124445e9361933512d0a742104a2f21d95b918fa4cb258001cfd1eb3b, 0x178728c513f3ec658c000031e0681184717872818873315d1c9f9991c2ea43b1177883adc48aa0df73200961d0820fb58cf57a5280001e04a108c02124445e92526c84264cd44b41863948394e3f39d12c00c1c8ab87d677, 0x42b81119221294002b3a3b63c89d19000c8306d79af9718a47176455a07385ca326a68550a800c8390c6d29422b9117c80019f51448257522369540006dc928ea3503a800104a5aa8a96000083ed71f0fc8000254ccc9800, 0x949c7c7096451e8491158308e00011847178728a51f78d82539da552684fd479e142488a464ff1c25280002308e7280d18f294c6d2a9801b865d8b193b986ff2090b09ea3cc897332c84837a6c8027e52c6e13a9a3554218, 0x8c2399d5968549a0fd17c370fbf3b1f09545e48c206386c084700011f992cb33a08e360f8176364188d53efd6c416b66b79044e9d1294108ea08342a0000a2193a8001552af9305280002308e2f0a50fd6b66d236155, 0xceba348892e93a15c5842708dde4bbe0403286029a5855110823000d1a68484cfe42089e5594408d0e4230005c0954ce96e4399d600a15d1a4449726a1616127f1a1432000580ea16000176b32222444002e0dc5c9141215, 0xafa9d7057c03370cb3401d63689671b45bd3dc8ba1c86616b0c0eac09490eb9a122200368ed0d9ed455cb0cb942c00021cbb8b812a8a81fa5b932675c827e50c846dc45c79277908c000b70fd3f39050e5dc5c02a0cea64, 0xe884ab70eb12cd70d6f1b4af42505801355cb151794d4c1a346e6e02238249705a4970ceb386e2130dc88800d4e2097057c033a3ee1966803ac76b911e88b7b709b4af42505868d027ab07526055da0f0239850244400082, 0xe8e8f411b89206384a2d819fa3f5ad99132c06ec1a5508c19888846001a9c412e0d463d36e6b1dafd118da6eaf970c954012ccb7b709b4af425058013d59ab88feb0574d1888827d6f1082b911001a9c4126e5c0c6ebe401, 0x601dc79c2fac5aca58765561800346e04b1242508227956ae4000834315155408dc863692baa8000b74c2184000fa407b3d4d40009a0bc08e5b90e675e3e4fcb21963ec8c80011f55cb2c9a4ce432003990bc08f9d50e16e, 0x4645a02300017811f3aa1c2ddd1d3223d046677990462163990ce41465d108b8312fe9a9ac4fd2062a8ccb36a02324c22a8084bf92d30c4313dd5cf6b08c002682a855000041aa8b86ae5862a8001907468ea65193d57aa0, 0xcea8f50e16ee8e1196581632c984b40f84aa4fc23000046b8d0296800011cb721c47b9d4118461f02ec6c8311aab8c412c3d6cc1502e412d020e681d4af25282eddc08c000210cf4b4862c316800011d1e82308ca3c9a10b, 0x11d110bc4245e8ada6c04611806a4a636957922193ecfa6ef9035c1b8ac1d81ef2918606843f28c8000325bb5310c800425cc8239840005e8ce8472d000011a8f2163986420563658c879995c1536ef83208e00011847, 0x6dd6c6c2c015fc00006cff332c9dab26c30a43a80c01b5d440601d72e300a558c35fc0005e02308c03423a124445e92526c2b68c818a6a9fe0c96e99964ed595418521c1be55c011876ba880c03af3f91900043258db72a8, 0xce80c57f0322fe7d9350c09fec95331a21cccc4818aa6c8c3b95779598d1041c98c8233d172fe0000357f33161cd5992b731c23ad7f0009fb60460325000034ccae09fb64460280b03609b230e0000367f99964ed597f5ca, 0x322658fb35148c300b8a3ba02cc541418c08863980cfa899052d1c7a0471993000c82718481c60007e47a066830002e3d81544d440000da20c9541327652000819b9919440858e68036159300004611806a325d9cc8ce8bc, 0x9fe8c8000bc04611806e7483f06d1919de64bb17f31be48c98879a8332b8187220662866a64ffbb8054d82cc5a45924ea32000034ccae0b22a01875823dc3027f30e00008c2300d5fdc912ab1b464bb39919d1799d193329, 0x5fc0001184601aa0200e74464876362463eec6d110e666211d412ec21e5d6a50152f0bfb20b0e4b0ab17f00027c20c2130e0002dab07309f0bf8000bc04611806e744659d55146c48dcecfbf24e5abb16e8473ec8491117a, 0x1906110834b169611000c8210867a5a430c78d7c22000ab88c842652000ccb27b08c980016808d9d11921d046036362463eec6d2aafe424c357f00008d9d11921d8d8918fba55046c6c5e00da21005402fe9fe66593d84, 0x43b531101a2133729e219963840e4e9648c20008794d4d961198c5f000065693269fe39998c9d1331300002308c035766745fca88c21684642f288401500c9a7f8e66632314110f2ea056a6329c83089230c0830962d4c22, 0x1795310cad23ec9aa7f8e6663274ba945ef32622622d1e82784f000c8220d170cf89800011c2222fd117f046ce8b3006aec544610b423243a2f22645f8c35312330e16d19ed2b0e0000531d46700153320b0e4b169587000, 0x8959041ce4f0af5fd405003af060ea0274b510ec621838e33ce34180006658e16493ac380002308c035761842d108ba209e21e9993626a6620cae509e00008c2300d61ca0061a1084475c8bf445fd9d1662ec3085a11921d, 0xe491840073055d7521100008f0601184601abb33a2320b48745e26a6b0ea41910b48c301c4c33894384a083995793d082040af006bf839000610b4046ce88c82d21d17808c0690f29a9993626a752cc475a4618038594c33, 0x8eb304f18521c2a98db0e073060adb31072000236745fca8823acc13c614550236370608700d5d8610b423243a2f01cb7334456cb249d5a52ae111411879064649845c75e26025633186680c0a0b5ece31c7830000d0565, 0x13c11d762cc93ab4ae52206635313609e0008892506f4d960e506e2ef249b4209e000610b4046ce88c90e8bc0460341ca224949b0adcff332384fb3277880c96ea1948cd598dba9072000236745fca88c21684642f01180d, 0x332b827fdc54440c9ac4ab3442780016808d9d11921d17907e0d823072644d817332c7d8e1be92c85144f2e061c5d6efacc0720001184601a0e4b99967d2504a28bc83f06cd81f62c806d2ab1bce88c90e9c33dc644c2168, 0x64b76e5185425cc94c2c5075400eba6dceaa8a54c180016c5ac2125fc0001184601a2f0b4184073c90839bc6dcd90d3031b630054009e465406c2985072001110e6662d62802663440548bcab9185151900006208c879a8, 0x3645d8f883170358a594b59060c0004300958cc6d38e234e341800008c1c8d96ec3e1618d5062118069286a42ef3a57f6e6c9c0792c064b75b62461819057f36eb946160c5103ae498ea25a295ac41d05d9569b01d000, 0x36f3ec6795c4c2232e2cd01062a9b221e61a000118391f03656183108c0341d15c4c28394800f154d920c326b094bd9883a00008c1c8f81b2b0c188bb08c0341d0aa831442afb0d0740001180d250d488b9d7830499a2418, 0x6ccf7db56e716e21d803a77e742240e9517187db06214f39ddd9b625f96c17e967000b9cb384600008cbd19de7c5a1028f8074000118460723e05d8d907466586c18aff715308390000e8cc90f0460e47c0311b22ec2300d, 0x6a42ec18917072034eb928520d9023167edc09586a1eb534020c33160a1180030dedd9d161b6adcefcc87a1e03b0630fb60c42c153ce776625d5b158243c000d58f387906000641f3a90cea30d0019d17fae881bdc57d301, 0x5863545d83122e0e4ae26141c03c5504660820b20a1e3321bc0b2cbe6470e80e75438176e6ae365689148364b081180074420c59dadf35438c5aefca85968780074413ab0aee2cb2ce00011f444c2838078aa2b8365bb0d5, 0x3368610f00004636561732176c1720b76586354188396e66642edcd656c9d763561aa000118bb08dd106cac2e656c44ef35150b2d82882c82dd9618d506259ce89990baffee68a63aed9193c7bc09db4b3800046365bb744, 0xe88b0c5d83122e0e44eb05585cd565f321516c4b38321ab644b5e7543c618eba24420d917189d001905b56e716eba043b006ccfcf9c3fec869f759c12c89c0955ab0dfd45d718005963645daec8268900018614c6180021b, 0xc40a6d910d5001710fba1d1aa0033a2ff5d1037b8afa6d5b9c43b0074efcd1c198c3ed8310981ceeecdb12fcb60bf44e80008c08c6cb76177d1018839104275adf350a4873b71f704a6812ec18b5c118000231b220982046, 0x22ac42d231443c0002302322fd136bae7d5875d95167119b71706e2a486180002308433d5722f08e59c0002322fd101c8bb1b2d482300d3ae4a06aae711920423000ce8bfd7440dee2beb2089d1aa9e70fb8c03a4570f1d4, 0x604d58838c329cb50961c89302a1e267447c72000186c82118c216817808fa203122e0e423a224941bd3615b9fe064648e13ecc09542dd1552ac96107186538541983912633a46c47ca6c004765feba206f715f46b4c0e95, 0xa488610f1c853611d1124a47a9b27fab63ecb74e400008c72811b043082f3a22ec596251c37478196c54d80008c72811b043ae618c2168179d1018917536bb0e42cb128e1a031c80019051124a0de9b0adcff032326558e1, 0x60948443b00e71d11b56e76b666db1a3d7130b0901e5dd148d3f30d000bfd7440dee2beb61b145c60010e0ce336aa0003016ccf7c5bf711b58b40e915171d2317b10ecc878000235c0618231842d02f3a203122e0e4ebee2, 0x5d1035a0ba7b72fb20cb2a00061b208463082f011f440620e7b8afa5feba206b4110ec01d39c801ac10e521e7189c63b738c5c9a1686902caf41a4aa89fbd1e7b8e15c6c357e5b9832c34003018eddc57d2ff5d1035a0b8c, 0x30c08fa2039edc21d8073863290d38ae38ece33600463085a05e0315d1dc57fe8d01b8b9bdb043949a1686907a0d25544fde8f624708ea651955bf32a6b666e1623d548e268b9203a5bace900010ec039c476719dc57d2ff, 0xb5cd58398005feba206f715f46074a81d22ac42d231413a0001c98661bdb811ae008c2f3a2087600e323b73863274b71073ce82770fa1b4f39d50ef4be541cc000233ae1188bf44394a6c2386f47a064cda630e61cc0030d, 0x30c1cc6a9ca609ad8c2168e6acd9ad89d00086104f6eb0c07c0f80030d9041c88760008c3984219fce3b76433906e86d64422a1cc000235c0618231842d02f3a203122e0e439a1edc4274e529b08e88837cff0327d93fadd, 0x3aecc6801076dcd904f1c80014067f9993360001181f802118c2168179d101891760872839cfde8e664708eba022740019762d4043980030c118c20bc047d101c8731aa418e501f04a2750e3160812640f80008c0e411f44, 0x3598e7410ec00e938c8edce1b0621b1298f3bbd853600198c3e4c6003b8afa5feba206b4174e6040e915471880e90fabd0748002e8ee2bfe0b5ab79c7480002313a03423117e880c45e16830807e0099b44411d76280, 0x36e33c460d5e84120830e362d20a7d75b51011800039047d108b83108c2f0b418430c07e0089dce8034eba803368887333108f401761c82ea98d7001f00003598e746d5b9df9a9bd2be75c64764c6d8310998cef609b1263, 0x3225cccb1b903670d87238302d8310c76e70e8f3bdce748d65ad65d30c0033a0235c06640f8394c74bccb1b9bb88e0cc360c436073bbd82ce00011c0117607c5b16723247c7a48c5585cc0d89d0000e80f8390463e05d8d9, 0x536000550a8b02720000bc046b80cc81f0739d0b3986a5e39a46175206614cc38c03ba56d49860019d1b56e75d1dc57fbf330387db06214f39ddd9b6237d6ddbf1980019d10e8235c06a01cf715f4bfd7440d68221d803a7, 0x3320e67dd2fec8985077331f003c6aaa81aa0015773068970154000046b800fd5f333d08cb98ee5b770da196a56a6c000235c06648781f1770045e09d30c728cb9c85366d29597132d532ee01a30c000e501f30160b93220, 0x22b87b1032209e00297d0164c614b38000621185e01f046120e513f1b88718b49c99013c27800046b806aac32d03e06a800046b800f986abeddd4de741aa644b99960360587c088178e24ba967652354000235c007dbbd5f, 0xa210044e84fdc459cc28aa2d0120e507327e13c002ff5d1037b8afa330e308ae1ed2b880e93222d0000091672ce003abee2b0859c0003a03e118c20bc0634404e8238023541caff5d1037b8afa09e59c7326391840ccc38c, 0x54a1c0aef177bd55a9fc27dec9482d9ccca58298a1d200107deb98600190759d023e9d1b741680017e8b1b1b1aa0002318407408c6a84f63717c4ea206628eea650102a13c00584b940644e80008c6105e03a03e0e411831, 0x74ef9f73f0a7c42cce900031f9057fae881adab738b710ec01b33f3c865a3221d2dc31f29227d1ad04b7b702dfc5a0006436960740cf715f4bfd7440d682c05b33df6d5b9c5bba77e7db8fa76ded5ba204186a81240f2bb8, 0x81ad0580b667be21d803a77e608c27aec5ba668239f64449293615b9ff77df499137206d706e22821bc6a964636a0bbc819d08074cc1cae7e8f5ad9c3b0263cb4476e71492ec1f4dd1020e974654b916a034b09e001f9b6a, 0x88001b3301a0514359b5ac1ca6c00524ba3db51c00010ec023b738ba27d0000461780e80f98404613d4051032c7d8dc9642e6fa4c8a67072b814dd3d9f99d023975653770cc2382d0000231841780e80f839ee2be97fae8, 0xd2a3bccc2fb22b6b42200007407c23184179440cb1737d26441181b6368ec37847653906809453ec6e4b20396d4074cc1cae4c1cd65cfa3003f4fa64347014d5bbe325c15e13c490e8a6fb53e130dbdfafbed914111cbc9e, 0x636c44f4015008ca80d8530a110000463082f01d01f04613d082804cf443bd1912e606d8da3b2d1404223310880001183a03e118c20bca205cc0db1b476659f49b93220e57477110ec017f86fb9411d94844c09de63b269, 0x32c06cfb31bbb8b80b41f4c8636b169154d1d23225e85c7acf050efb5aeb17ddee3000007533225c5a000073a0266ccc99637360c8835b13c000c8a1627e3718b4889fe3842780008c6105e03a04611392107378db9b21a6, 0xa05515b870dcaeaca324910e25a00001f0741185e184046110069ca09e1cc4f0e63004fe461b4206386c087300008c2200d08c0e85e18403e7282789e44411d658e60e7ab36be41d1a0e7b8afa5feba206b4110ec01d3973, 0xd6782ad4322300000230bc07407cc20230e7006881b932c7d8b2173036c6ca6819089ab36be4101a72b46839ee2be97fae881ad05b56e716ee9d1131608f644882cb2d06d0fa6431b58b48aa68e91912f42e3115accdd363, 0x8c2f0c2023088034e504fd1a9b0ad89e94006600ae0a202e80db1b036000226acdae1181180d3946105e03a03e0e5bd873803440cb1b93ec5a27e5836b7604c062e5a059439800c82bfd7440dee2be9c6115c87d23222e3, 0x3380e80036adce9f759be1a46748398001b58b48aaf4c5e13c00044d59b5c1180d08c07c1c81b444c58b40473ba075658da8ec7d01d01b0000501d03a001a35990090263991100d62d29d6599db9a4b87503a0001cc0f83a, 0xb82b41700a82ca2797989e0000504f09e0000276c80d2903f746dc3c08b456022194b59d1f89e001904069caee2be97fae881ad05d3bf33badec0e8dac5d1d9342d0b9a0eae96905c0d26c4d824866d1b1f4e8f61ce915d3]
private def sub_c_0_9 : List Nat := [0x3613dc662e4d0b4348165692f400f99762c250674e4036000226acdae0e58008703613dc662e4d1a41e82d06925942302301a728c20bc03eca9ad9b427e658dc9f6b0688823acb0742780f80001a21d8038c8edce3175cd, 0x12863c0d1ca04604ccd19722e0e4d28b2a49b881c800047d101891703604d6e9f6178669e8ddfb99b8879d2451e6ad09cff07200138aff5d1037b8afa10ec01d3ec35fa07c00023072bfd80087ee2ba02304401bab0e56d7, 0x32e37320bd115170c1cca408c40f92225b8a112c1ee28029eec604600006c070a812863c118135ba7d8e50bc334870cb8dc9485041d1a553577e6b6e2088a082300002939c2200032e04c596e2505492869910740000d80e, 0xe711d80d80e0342a2e1bd144663c118134ce6696eb8cee2be97fae881ad0580bf3c83c9083b6444b25407a05664998d2d05a4d361b9645a4e9f8e96e808e0000d80e12863c0d023026b74fb1ca17899c43b00e7010a3b21c, 0x6e45949fa7dd66f86941d208c00322d276987035013f00006c0709431e068e50bc04604ccd2dd10ec039c0428ec65c6e3d115011ae1a2362e11c4f1a551e05879a66c462e80000e32e373208137a33481d11713c00043b00, 0xb194010491734122521857a4d0d5b90f340bebb22d274fc74b7413f00008c0d8135ba7d8071ca17899ccd476719dc57d2ff5d1035a0b6adcec05f9a1c32f905e884619dc91b274b06371600ee2b188253d9a0b073fd21d26, 0x8ec65c6e3d108c88d8b93f15170c2389e34a05947a661e753423000036f44233170c488c0709431e08c09add3ec7285e26733421d807380851d9c67715f4bfd7440d682c05f9a1c32e373208cee4841db274b92b71600b32, 0x81bdc57d322d8c1a00999a10ec039c0428ec0390e0dcc82f4511b18d3d941c237ec8b6dda43852066e455681948279778b483011c001970262cb7152430a45c1d03a00006c0709431e068e50bc04604ccd2dd10ec039c042, 0x34a90eefee2b190041c8aa636cbc1c8000471d92181b01c65c09a675ba7d84a18f394696efee2b190045d01a17821d80738085b03b8afa5feba206b4116ee9d0e0dc0737325250d6ea40ef5db739852f7b0390009c57fae8, 0x720018df2408e1a108220c09608cb84700159eb2a640d0003920f8cea974e5024dc9cb42380004606c074760266685e1ca12863c1d2ff5d1037b8afa6442e8238390720005d01b01c250c7823026b74fb1ca4cf1d90e197, 0x803b8971d00b186148bdc394890e9316513c6f88d1e5dd14a13f0390009c5c62ff5d1037b8afa645b1adbec5774df9c9e51ca182dd289e0001185d01b01c250c79ca17808c09a6733421d807388eddc5f603aedc0e58c847, 0xe9771600ee2a01630c2dc3487499e7b7208c749f0d274fa118006e8a509f82300017406c0709431e068118135ba7d8e50bc4ce66843b00e7010a3b271719dc57d2ff5d1035a0b6adcec050e1971b990423039e48d93a5dc5, 0x3463c5d0395e811adc83a645db84f40116863187ee28c2696efb176652541c8004ce66a00a82a006145a000c8ebf3a250da1c72c4f00004606c09a67334b7443b00e711d9c67715f4bfd7440d682dab73b017e790792364, 0x10ec039c0420360390e197c8208c09add0723e06cb760902c8ea76e4360692e9a508c03ee2b730720001881b7a22aa0c5cc40a88c2300004606c09a67334b740fc765feba206f715f421d8000e43865c6e3d11787284a1f6, 0x1222800036a01c870cb8dc1412542d42b8542e8353f00d40018036ac82f46af385d41a7dc23a35f187306bf7123c377c8ba000f4599585532280500007a39042fc3789a28322aad709a80500000462ec7c00fafe9844f000, 0x81ad0580b667bedab73ba77cec01503f3d41a7dc229e7a790e046c08edba7816febb163ec3ef673a48728ae152e5200000e43865c6e3d162e282c293f001905e8a7b6d4fcc2d43788eb12af08b70ba81c229e74761e34e1c, 0x290e154fe45dd1021c21e5d3de04b44763084bf052cdb992a879968001bdd80b667bf82f28f4e52d30cc2000ee2be97fae881ad05b56e774f762c85887aae79ed60b794d8f0e96800004460a0ec82f453da13ee2be97fae8, 0xd40023b7715f4bfd7440d68221d8073874ee32ec0426d5b9f20bd1290a7dc2d88b20e78a400001c9740d01f10ec039c042719dc5e8d852d05217e29f59b0234f29e3360000ee417a29ed09ba77cea8008c2f52083860a61, 0xee15d89f80007206c07087601ce10e76e4360681181332f1daea220aa4998a6901719dc57d2ff5d1035a0ba7dc5739938e54ba63c0f8421b8f447c0bb6ec0c58ca4313c2a9b241808c1a8ebd0d27e66d99148858ccd66e6f, 0xdd2ae2045524fb388b680002299805013345905e8ea070b9174f01d1506d17fae881bdc57d36adced9980997439dbbb6f6a56cf862d99a4cfb91dc1e5437c5d2e81a2da8af11a256bb83b0ebca72b4549fe1ac52eb0a4000, 0x340f2ec588bb4e781e0007b9dc57d2a056f1db052cd0b77321b4301e72aa6503c07800320bd1d40e1722e44022028099b45feba206b007e665d0e0dc344998a402bdc43665274522e75ce5094a480690c33b1addd6313ed, 0x438371e20d91760afb703c4372a0cdf455afb90cb040b96adeea19b000f105d8d94372a3a2ad7dc865936cfbb96a26ea3ef60466c006e83cae9df3a1c1b8f1097f716ccdab73b01810ee1ef70a7efbdd7d2ff5d1035a0997, 0xd40e1722e9e03a044050a86ccc05b521c1b85b5e20d91760afb776d487da9f0c5b7afbde16d5c8c466d28f5a0780f0006417a3a81c2e45811bddee55c6d4e9df3ee8e14fed28b00c88fdd5c27dd3c0740880a0262a0da197, 0x1404f710111c2304a090328af44541975afb90584cbb94895aab58336000050d9027b880883c1c2304a090328b905e8ea070b914541b432e3714032e802a08e5094e486f11281aa00d5480b589b052265ce22da00320bd1, 0x3467104a7bf5c9f59dbe1811ba781462e1bdd77c91c1ac204d3744a1a644f7524338000050135d0bfed8db244a3cdd15ca9cbb90d3000034974088e118202809941206515e88a836865e7150299772ba22256aad60ce000, 0x36865f710d92da66ce5094034673b51487c3bde3125134dd139226db94058d296d000044050137ead61129a60005b4050d9027b880883c18240f20bd1d40e1722e441506d17fae881adab73ba77cec01b33f332e8706e25d, 0x3a044051b4602d99efa1c1b80f08196d056ddbb776a290cedf0ef78c4945196b66b0a187999c0780022d9e57c3bdfa23596b5228ce60ee9c481d361ac33829c82320000526099c0000441e103c82f4750385c8a028098a8, 0x34499ae71ca128ad95badd34b77d1f800ca2044053d1c83dc57d2ff5d1035a0ba77cea80609496edad9975ce39425018ab7a297896696d001dc57d2ff5d1035a0ba75417390dab78ed78b0cacd29000320bd1d40e1722e9e, 0x7940afb776d291b916be45ed4f877bc624a316cf2b666d5b9d80bb8e9c044541b432e370b6a3f6a44a05dccb30930da3d7f6b0c9d12dca2da00015f6dedc0740880a026f4720f715f4bfd7440d682e9d0e0dc948f13a2b73, 0xc16d8f0ebcac1dd3b22e446d42bfc081101404cda3a77cec01b330143837015f6eedbda9f0c5bdee795f695ddec523a296d65c3e01207185f2f286c55594730e865207800005013439905e881dd3de041e6a070b82db1e1d, 0x1b80e443b00e71db90d81a04604ccbc76ba8882a92660d4f1081b8cee2be97fae881ad05d3ee2b9c07c213016ccf7db56e716f905e8b78d6c03c1e384c8ae17a369fdd0a9381287ca19517516d001a834f6417a2e140e83c, 0xcd63cc00087601ce0210936aa3cdac31b1260000fa715feba206f715f560d8bb321e6c8b63671d8acd2dfb9c1e60017fae881bdc57d420cdf6ed9c31ace23cc000f33573fd1186262ecca1ac4e9133684989300006c0721c, 0x53c3ccc20007c3bddf6e417a3a81c2e457af5732201101404d80b667bec01b53761e6a01434bcca60d96e37c7070ce3366babc3cc0037674ef9e2d9e52bbbd9f0ef77da305c2b00d6dd11acb5aa1b22b29e0e398b71be3a4, 0x10ec039c01332f1daea220aa453480ee21cbdc57d2ff5d1035a0ba77197612e98f602d99efbd1a1a24d09984dd2a1d4f9215ac24c00087601ce0216c06d5b9c5bb667a3c094fefed3fbd8909210000392e98f7a3ba2041d2, 0xaa4998353c428a40c5e38cee2be97fae881ad05d3ee2b9cc9db56e716e5b7a235a1264877470ae8d7403500003edab738b7ee221db36e9e0448786adb7bd91ce5921000050909210003b65e92100090c0721c1b8f100d76e, 0x1adbdbba9a48c4f7b74c084fb10e8305b0d400043b00036038cb8230271db9c0390d42c86cee21297500d0390000e443b00e711d81181b027db83574c6321a80001b01c8706e03910ec039c76e4360681181332f1daea220, 0xa500ddd21d78672242b86a001a834f0877eebdc0718f035905e8b85f03dc57d2ff5d1035a0ba76d4fcd0e1971b8c616ddf1be58778abc8b94b50499bc2da0024a85a8670aeaf093000bfd7440dee2be843b007e610aea053, 0xdc42f0e509431e1a8cd4e24129f59dbe182474b816fedec3581d526a505941d00001c63c0d013165b886ce417a390dc26a070b9134f2ff5d1035b56e716ec01f9a1c32e370352b87eefb72ba31eeacec6b16dc15865e517e, 0xc82f4721b84d40e17c0e9eee2be97fae881ad05d3b6a7e60390e1971b8f29e4619126c6083df1be58138a86a0019040dbd107390dc26a070b9108af715f4bfd7440d682dab738b710ec01b33017e60390e0dc04604c590d9, 0xb6001c2d8ec3b8b15bba6c15866082ee7617c4b680001c63c0d0dcedc8719de417a390dc26a070b9108ae9e5feba206b6adce2dfb888760004f86e575efbe5ef25c102693b56f61ac1ab0eadbc158660836334011c35000, 0xb63977109366417de4021857874d2fae59a1d26685b000038c781a02699ccd6417a390dc26a070b9108af81d3ddc57d2ff5d1035a0b6adce2dc43b66602e9d0e1971b81ab816e88109f5dc3de2daf2b4e6190b70ce25f49, 0xd3ddc57d2ff5d1035a088774e0390e197034974b6e0ac330417717e6c66819797208c10823000630b35d35e2be38770739579586b143ac2da0001181b0266681d6417a20e721b84d40e174f77110eda80721c1b87284a18f, 0x4363e05db52250dd8b92b882732c543f7420880ad4a813abdc19225c4616c0003aedc06c0721c04604d6e85b1f0364231c3436dcd331a2edb714f204600008c2d8d96ec2ec7c03aedd9040dbd107390dc26a070b9108af81, 0x37c40c2d800c82df00dbd1709a81c2e4422abea06b4104604c189a0edbdaaec3e14b8add813b8a77450d5a90c0d6e5b2184000ed1d966c2e40002303aedd9040dbd107390dc26a070b9134f0876000390e1971b808c09894, 0x637c92e516d0000ebb7641036f441ce43709a81c2e4422be074f7715f4bfd7440d682dab738876ccc05d3bf301c870cb8dc04616c0d18f4ba5b705619820f28bf62c748d8dd8629720f3b28bb7cd2df0b91841f1d105e4a4, 0xdc42500d18f6ac5b4b910737824c353c87ee2cf8161dc58f737440874cee3056197bd0402c3637610cdd4e2906c689b94c60720001181b026038cb8460b7b886c8940345b5ab03aedc872e53f5150998d11a0aa5db4b9000, 0x192515a950094845c2300004606c09b640720390e6417a3b8910327165717b5a613a95fd578bb607aed12a8f8c28c01d0000360390e1971b9904118137a2da980b66ee22df73afa07390dc269ed40e17221150741182d8d9, 0x62e65ee61b401404c2d21c1b8364940bb05760215a6b4f6fcd7fba7601dc57476e5f503562341af20741e76dbb1739c23a30b78374fb9d5f17642d80070ae931305b00008c0d8136c86f08384843865c6e1f775297665a34, 0x126003419974383716e86a0149fd7606a000367a243346e15c3500001404ccba1c1b845ceb85b1046546cee2a48ea02d800015d10099d7e8a2a1e8b1732f730da05a4383702dc33128729660ba85712c6185b001904543d1, 0x17572a65f2434c2e80000a026668a1ce2857db8d2ac4b862e800012a5a24c0000a1b2f44608e120760c54197b989adaa9b4026504a2a1c1b9d17a20946b099a6586a12646516b3b0d4000050137a3904a1a7b45d516711a5, 0x1c21a8f76061410ae6b724440b130206a0006d00521c1b8364354a42e4001e88c11c2c5c81d835122a0cbdcc6aa6d0050132825142d0dc1b3b88350ba3364653e06a000f4535a891506d0050130b465d0e0dc12824f20a7b, 0x794d62d9fc708e8f0e03c001904cb80a0262a3722d44b6f458bdcc3688706e2135129ad3dd02edc1a86c8f86a428265a206b0d58350007a22a18b997b989ac0525b368a2720a7ba05db809ee45a81690e0dc85f29286903, 0x2502eec02894d61a93df6e06228286a102f0880ae42bb18b101e0002e420b2082b150f458b997b986d0050130b48706e42f867290a29031c2506c1e066aaa253586a4f6dabb70badce1c5100a086ea0200d5e558e17a34d6, 0x8021180002303604db210701c1201883943837320bd16e6998d120e996c0ca2aaf7dead91705b0002a0da00a0263702d83c0222086c8930d40f0000122361a8000a87a2c5ccbdcc3680280985a438370b90820579041e0f8, 0x1c1201ca1c32e370118137a241cde3640741196ea6701edcd331a241d7146c9ca0b68941e30392abb41d000c82cbe00d0030a45cfca588c35f10c05b00008c0d8136c8038cbbd108c2a11283c0b603cd326144684ed8d85, 0x344abc13ce24303e5e262304a92c9409092aacd843840b5dcf503854a2d762f03c000c6504af3b442a023000107dad1e10a0880001181b02699d6e80e09003db9a663457146cee22ce7285a77908820fb5a3c2140f00001b, 0xdc4881938b2b8bdad8f0aa0d00f00002303604d3383a07203b20bd11500f3710b2ed675157a5a0436a55bc01af20840001b01c370cb8390742a01e10304604d3399a0900c50e6417a22d2c214d2b859a86844ef21192c604, 0x841d01b01c1201ca1c32e370118136ad729fa90e150998d14cb3ef23ca09284bb2902d9d70780001d01b01c1201ca1c32f904118135ba669338213ee9741e0b42c220fb5842a0a968108000360390e1f74ba0e411813, 0x3603824031072870cb8dcc8208c09bd10740841e0e5dc4881938b2d5bdacea2af04e9682da80520586bceb61508615bcb1b9977ec9890554acd843847dfdcf5005a70ad754fc6a042002d28441508ec2d800b5369454044, 0x56ec21c227db380f00000e31f290709f903590409bd144056ae50b4c089616ea1856f3899dd453c624159b08708476f603a0000e40d80e43808c098210320c80d2691287dce18d96a42a1b99a216571647f6b6c87a810800, 0xdc4abc628164260840001b01c370118211f00e52a89431e7e50e4a40342f009824e48c6ccb83c165b88b3f7929a0f00002303604ca08e101d905e883c0b6110a6c01acebcd180f9a1a5801e000c828252d27b9624b44811d, 0x1e810954b44047d101280f45a0e40002104606c098dc4382086c9ca1282d9d418f32654d738f40cc4281200004606c09bd1c820386e1974380e4108f8636957920241782500d18f9487e4a29410740f1402678909b665df6, 0x78129ca52a24c1e03c0010e01e16e1ca8d81e00003c1aa1d82520fc925a048062cea4409300033c0f025084060089cad1c964416e207841cde30a4348d9406e00d40014ac3836863f9503c0003e06c80fb8adcc1d000, 0x862766176a0748e17a48f900010b6ec3504c2e8004df4bf36c2100e4b3a3b3a3d1b061898bc35b8f7702ba46dc4b82358a0f1aadcecc015016305a000da7b4a468a00019d1e8eb9542c01d19c0cf0f85d26f7d3efb57c093, 0x6d4bfd503a7601dc574355dcfce17d40d6837945d0578d6283c68f9186266c48e256f0cac1c41334b52f407223719b5042e236001d229fb37665de11b00010b9c2e0dc40392ce8ece8f45854b421c26541267a980567c8e2, 0x30b4aa5c62c16a7f77b19f04c0033a3d18cd0bb503a470bd24b9000ce8f475caa1ee2e8ce02faced16c6e9e52c00000f06a8761086783c01caa66fa5f9b6095f49739187d811259d1c0e33a0bc7a371fa3ddc48c6cf712e0, 0x2e72326fa5f3ec0892ce8e1782e82bc6b140abfc6df804c6ce21c4a108098000427a203b470ba0af1ad57aff5d103550300e70c05b33df6d5b9dd3be7ee3e35706e24b39d2c18f9186264b90261c422e1d4f8cfde5d6a096, 0xdd3c094ff0dd40b5b7c87112d0d413000d962b84b0004d6dab73ba77cec01b33013cbc2a1695d1670237b3dc10867c380af86a21000014108210006f7426a7a608840000f33a11b0b433de8b1704a0783543b08403954be9, 0x863a78713cab17865910260000392ce8ece8f475069f33ee8dc22b07c18702cbcda09429400840000783543b08433c1e00e55337d2fcdb04afa4b9c8c3ec08b3a0bc7a246d8b9606ab60c1326bb8ada9d3b667cfb9c426e8, 0xb8aa6771058b3fb761439b10d92c420000d407a1d84219e0f0072a97d25ccfb0224b3a3b3a0bc7a20966fc8c126d545a2894d6099b52ff540c03b8ae820e6f3926e7e70bea06dc517415e35884748a7dc2e78cefd270eba3, 0x12c0006783c127dc57d042540c039c36adcee9df3b6603c1aa1d80e55297e6d8267d25ccfb0224b3a381c674178f4412ba4cf0e8f4f19e5efbadef7021ce4d6c1e0ac33040a797e794c2a5a34f70a6a0870eface6f39221f, 0xacea0836061862210006f9084a81807380afb74360aeacfc9057000c83a9c6caff5d1037b8afa74ef9d802a06d5be5ef1a4decf80ae85105079426bf7dd08ac156e9008258360ae6298518828515c0000a56415c0000a4b0, 0x26c3a36353ca742b9e2e5015c0036160cd882b8002ff5d1035802a003c1aa1d84219e0f0072a94bf36c131f67d20892ce8ece82f1e8825109a834f99f746ac37b3e026c1330def92a0f365a61c350439c246b15d7144e724, 0x602d99807717ceba373f385f5035a088415da7b507815ecbdf810b3dd0f88f28e726b4be9d53bc14c51e3652108003b8afa5feba206b41540c039c36adcee9df3b017e79d1e8ba3cf19d9d269f7a6bd97c2b07eefb72bf75, 0xcd36f3aa1d7b36045780001d9d1e8ebbb92c5da8a461801985700004c1a8210cf078039549f603c08a1d8bc7a297e6d8844d7aed23583b8e36c4200003c1aa1d84219e0f0072a94bf36c133e92e67d812bf36d4bfd503a7, 0x7d25cd2ce8e0717e2a531b33499f3f2822ce2640cdf116995c5aee80a7ba5533c197015da78a094c2d00001420a2d400042540c039c3016ccf7db56e774ef9fb8a59d1dc0859ee8810ee152ae2a132de0834e1680033a33b, 0xce8f450eb17b923f2308b421ba81d1e78cecb6c6ef023cbba05a0000799d06786a084039549f603c088423d162f7250e8251790ec578261f9185b7ddf5c1b8857375ee2be97fae881ad0550300e70c05b33df6d5b9dd3be7, 0xaced2e37e1cc1af3438359c36f0705e480dae03248db6148ef4e99a1b6000c80baa9899dbd5bd3d2e7f200db00005569d0b1740001286a17807a1d83c19e038212a90447d8578261082bbb8afa540c039c36adcee9df3b66, 0x1c42ea7cd4c30a36c0061b5c1dc57d2ff5d1035a0b0174e10b470191930051da8b96eb88c2e8a7acc5294deec92e51c06481c4001b56e77a39d1d1e765419e16d8b37b8e934fb005b410b9c2e8ee2bfc07259d1c0e18df24, 0xc34e006d80002956c710000d41086783c01caa4fb0bc03c08ac0e75b8e0941308415cbfd7440d540c039c36adcfdc52ce8e0719d1e8ba3cf19d9d22db51ab68c869f167ba06ddc5341b897036f69787306bc779b86d83e7e, 0xd41086783c01caa4fb0bc0456073ac61b8e0961d8af04c210577715f4bfd7440d682a81807386d5b9dd3be90719d1e8b7521ba834fba31b6d2f3c676bbf7af0e60d5b6b68c83cd7f77b775e1b78a9249ae501c4c51ca649, 0x1c400067bd10799d03504201caa4fb0bc03c08ac0a89b8e0941308415ca81807385d1dc57fa59d1c36ee48f91b60017d6747a28158dd4d02a064713a3cec64169d0b1f20000cc0dce8f474f6a0678e92dfe775aa3880001e, 0x75636c00618c4ee5dd560d20a001700250d42f00f43b07833c07042552088fb0af04c210577715f4a81807386d5b9d743a77ced9980aff4b3a3b3a3d140b7258df24a9a0540c8e29f3e51d1ab716b2d33b702271ba2043b8, 0x447d81308415ddc57d2ff5d1035a0aa0601ce1b56e7602fce1dbe92e7a381c6747a371ec0e755131846dd2ba6c38886ea0d3ee8da5e78ced87051adb51ab69e3bcd167ba30dbe2a6f489ddae660f86a35905c4f7b5c1640, 0x19e038212a90447d8578261b63f102b1be4959df4973ce8f47a3d2b512388710005feba206b6adcee9df3b006cca81e88e7e04a7f7f69fdec3a073800ee2be9e8ee88107954f0e7d3c39c0002519e1a85e03c0840395481e, 0x32de8715dcdc4b80b3de89f3e515bc6b16a15dfbf02166f06043dc052a725a82900033c130250d42f01e04201caa40f0223ec2105743b15e36c7e5c91cea81807385d1dc57fa59d1c3887c8e20002101286a17807a1d83c, 0x21adbf5069f746941a5e76c38fb5ee2da79a146ba3e02f6098000250d42f00f43b07833c07042552088fb0af04c210577715f4bfd7440d682a8180738602d99efb6adcee9df3a59d1c0e1e88db1f8816e4b1be49536b3815, 0xe4b9d033502545e67b8e78cecbe9468dddd07941e000046d107a0425520e80d8134cc6891682605200067bd103c0942106a1790ec1e67401caa4113e93ec098420ae5fea81802e8e702bc5a02944684d1f3552b63f2e3c61, 0x43a16810823026d107a725084aa41c83a1787d81480f7d270d8d94528297eef816b928550983c0cd3ff5c86a86680c2ba308d60a4006747a2c0043f71e70be886ea0696e8f129901bbbac350003227ba408660003d021259, 0x5002d95603910840c8c8ae01e2bc0022d3d82b8000b604606c099f67d2998d122d07808b6e5c55c1b8ac608400008c0d8134cc689168268420f00002904208c0d813064aa56e842db9701706e2ba80e40001b7a20933a317, 0x7f97af3b60ac336b546314821021c0702dfd4446d8004cadab73f71600d9980aa029a40487bd1ce8063ce90d6de999bd6a001ee8ce031bcecf862ddca7702e85d0007a29933a01847c9980b0b40000a41082303604c5dc01, 0x430826be4f93e036c000b4026f44a690121e10b3a00e0300e347259178998fb4f96f4058e1be901f77ee4ba8426517a231be49b892350183b7294136a5fea81d3b66601dc5f3ae88ecdd45d1b33ddb9d7d40d1df435a0ad3, 0x5f4bfd7440d682c05b33df74ef9eefdebdc42e8e511017830b41be94ea3080014d202109b99f60300473d0d42ae7299d18f4b30756f67b30f9e46a0007a284d4781617a99b418184eaa545e8001685348090f1b63f45433b, 0x842d0a690121e9954933b17b4046aeb9540c000f73803c0006781ecea9933a01843a2f0fb58103c000a690121e33c0f0256762f6808d5174078000baa93b95330dc0302e8003750849946a5df185b886e0ba174001baf71, 0x499d00d8137a2c6f92779c08840bc1a24302d20b01649687c29edd8881c41ff8cdf2f79d21a4d40f81280517da2e8006e22cf7280c8b40001085a00a026568a690f1b607a30a18412a4abe68e63604407a6603c000050db, 0x4208c212595520e81e3e938636758a5f48977c1d00004210b472a9036f441267462e87411813206304709452820e8334fbb962b8079c34be07ae481617484f5ccff0740002130010fce1747716d408d70021d1caa52c829, 0x7137efd6bb1f8bfdd3b0010fdc5743758d90ce527385f4c4206ae3628161a0f48b64f7af5b803210430c8c20000a41082303604c7c31be48fa522a2d17a000cb0326d8aa56edcb9f7751700ba0000a40dbd10499d18ba1d, 0x62103571b14e916c95869f7499e33bba364437b4f781c33bd97bc102fc693813807bd02328858518e85f8470c96218120000420e88c82303604f6e6a3053ac45e0ba17afa516b190499d10e9a04cc6881146d3ecf458b85a, 0x1b7236ae0dc54905d0000462bc127440720840d8132064645700f07400014824ce88742d01b070084118137a20e88cedcd47ac45e0ba17afa636a663448b4111a06323092fc6c48cda97fb6660021fb8ae816fb9f9c2fa, 0x900c41082303604c5da801787293a4fd804384de1d7e7f220148000840c41181b026b9c1e25955203c818aa6c8d11f48bb1b24af58a449f6571485a90480001181b026084148af049d108b9d732a0e41d0ba0784adf4821, 0x4308260aa3059dac6bcc80394b837176eb44abc54205c088941d0000360382403104208c09bd10720c930add4db72f3aa5d3947dc6c8a8a56665ab5ca44b6c5ac213072000078392060e400021046fa46cc82e8270c1c800, 0x2668ba3e754ba7286c9d1826b741d00004208c0d8130480382402907468ba3e754ba7286c9d1826b741200003609007029090108108230260e41d025eda8610492b9ee7281d00003609007048c82108118137a20e4eb825, 0xd5a841102043335fdb20af1756a4ea25a4f6da97fb00ee2ba05b9f4b27b9d7d40dc8688dc27ae4fbacf4f6a0f02815f0e44678d74e91d65574e37b6522d44c7288af0007c3b6a1b174002845204f6adec98af0000841181b, 0xc82085e8a134f60582dbfeb0c9ad5b9680b6000070a87a29856ecfd332c9dab5ca44b6c5ac213184000118d903604ce1c135ba2f40001b01c0a4108231b3cd4541060264a02403a07275c8be41062f473a9664bbd68e1add, 0x3604c6c8af01c0a410d91521cd4836b6250d482403a07275c8be410480c5e8926466bfd80f715d00757d40d68235121a26f5cadf22d21690d8fa72bba447486a000c828e6c341856f6006a00004606c09a9001c2a11d81a, 0x2603824029074084188d9e6a2bcb88bd03430807b641504189435207275c8b8247a32ad1d90f6acc9ec885b1a977c0b2230b60001181b0263645780e052086c8a906c9cd4546411a96a42325af5cc0043e43e7035000023, 0x15e5c4148d9e6a418943520740e4eb917c820c5e88bd0343082da679fcc9c6a1433a8499199a55fec07b8ae803a3557d40df5cd0721e458ec9fa90ee8e9c74a9105b00066933adda0a70d2e8d500177c0b2231a80001181b, 0x166b05ee07710312a49f5f01e0001181b026084b880e1504a1a90d9075905e8d912d627930a906c97706a1ea03449919cab5fec07b8ae803a6957d40da10d07d7643c8b1d93f521dd1d38e952213c0001181b02603824021, 0x3ec99c61356b5c03c0002303604c070290900e81c9d722f904188217a2365a9128d6c41b9a8a815e5c42da6413c66593cfe52099e5583203403db277924c8e1b530010e2dcfa302dcf90df7b8468e8fb4f6a002cbddd23f7, 0x232085706e2cfd624618317d29981ccab02a0667c83a00043864d7c072000192a9ba80c40002401fb73518231e9ac48c81b026232e0401500aa4420290000c41082303604c070480520e81c9d701e2f0e54fd8045fd3a199, 0x1b897072463781392e7e35e5b51d8159f20900002104606c0982401eb9c8cedc1e9a8f5895335e0a5706e20740e73f675062fa53322d3406d6901bc48b5ecc28c39f32ac0c80f00009007edc04606c09ae7d466bc7a6b1, 0x800274cd1450cc40c5e74404297ce1e7564be4814c7616a0e8000140fe0a40002303604c078f87d2514a08662068605e02142099c1316d2029a73a01e4be70f3aa4064b217c901e00008c078f87d240c0dbd102c0791181e, 0x2603f920f8430fa4a0b1bdc4b810a81eb08c2a0067413a668a681928a1985e7447a20e80b62344684d1f4ff387ae5b530010e2dc14c76dce4372bea04b87001480004606c0980fe483e10c3e9282c6f712e042a07ac230a, 0x748bd34fdab5600780002904606c0980fe483e10c3e9282c6f712e042a07ac230a8019d04e99a29a064a2866178f440b62344684d25cff43fae429b6a10fdc63b6dd84b0583883ff19be5d2070d40e8dc260d0740001181b, 0x1e3e01081b7a21081e2a93ed7706a25f0520001180f1f02d85e01b027c918d8217a2b8371215048861226dc0840f154e8e7d240ca29410cc07ac209d6150033a02907497ee39c3cea5c592b435fec0043f715d11db3c416, 0x6d0c7f2a0780016e83232dc918da19e4c43e7e96d64e0e8002104405c6c11b40520001181b02603f9231b0523d00f032552b76fb01e0000a47a11903c2081181b02603f9231b1f0084fb5dc7d303d2281e00007841023, 0x3dc3f4a0cfe50099c3d96d4d206bbc9f94708cdb52ff60021d740b703b1d90c6e781b90c13384d3da83c0b85c8835b7b775349189f6bdcdd7ba52888146582f28b6329282ecc83f7798a30ce297580980061d2fcf2b2803f, 0x1c08c078f80260845e1cae480a41d1f604db8aee18f3143f67e9917a3d1c6a7448ca06ac8a80802c6ea61ea286694fc842472ad41f80004603c7c01b0260845e01e01c72b920290747db20f44636f441e7479fa629f4991, 0x322f47a38d403564540401c82c6ca18420b6ab2e1a7b1a0adec1d01c86a85c205b00006de8823026084078f8178078071cae480a41d026dc47daee18fe8e350a18423143f67e991e89196c8a803f26955aa390b60000d81e, 0x520e8fb026dc5770c798a1fb64600a80034f47a38d40b61dcfc83f4c882521b3b56a1fc00641027c918dbd1becab157b0010febb9c6430ee0001f90f04603c7c01b0260845e01e01c72b920290747d8136e2bb863e7e9b9]
private def sub_c_0_10 : List Nat := [0x27b880f00e17872b920290747daee18f8cb64600a80034f47a38d40b61dc7298a1fa7e67e9910ff4214d1f0636ff80e83f4c8fa720b84ed5a7b507811e6e15d2148c3af284200003c08c078f8e8806c070210262f0e5724, 0x1e3e18df44e482f00f00e3940a41d1f604db8ac8ddc802a000d18fe8f3f4c54651a86447e83f4c816c3b9f95fee9d80b66ee2ba00ebdf5f5035a087f7fd42042643c8b1dba35cedd0a1c9080f00008c078f8043d101301b, 0xc8a0781080003fb01b56e716e21db33f3d07d19beee8d11a1f74f028411896df75224fc48e01e00003c0601102190404683107dac210cf5548b80d9b75e46c8b71b431f5240d80001e023a212b4d406c00023036f4409821, 0x3c000093710740000780c022b09d4b5b04c001f6cc386c0d811800175db4217715f4bfd7440d682075803a7c8203f41c76b9c07b22b84ed4df1f0a5cd11a1b29ef73cadf9d14627da46b24a48986b700f000eda10b20e43, 0x7fa582d800d2f8a5e483f00003c060ba4ba63c08acb035db42136adcfdc443b666039040468303d90dc276a6f8f852e186d1194f7bf467702a6313de49008c790261f0c6fa20708660d3056192fc28e44a8407557c85a8f, 0x81bdc57d36adce075b3301c83a0dbeb45c899174376a7c2970c36f73caee2ae3ed234f782de53c94d2dc5836d540e99bc01500ef8a3dbf8cd8b19f87f074003b874a0fe00043b590e182e19834c15864bf3b9c58f01d83be, 0x59663885ac2a9ac6c10800c8203f418ba043da9be3e1d11bde3101e4900780036a01fa0f208ba042df3440a9ed4f877b98603c03008acbeda108118f20740980f000020023927446363e00625d31e0456581aeda1097fae8, 0x740000a4bf0b600007810011c918d8f8ee2be97fae881bc5d15e4460021f41e416f9a1974957d102dc08a8f2175357213f04cee4aa62cca2ef9ace53708e2c1fe98ca4e701d000ee15dc1300001e0310e2640228f40401a, 0x3c003b8afa5feba206f1745603f41e416f9a2043c0e7f6921ef36a153a1810810cea030b721c2e299008a3d0103e18df44e49d0a00a80074677992eca980557213fa34ee421e1dc586f6272420e02866e05b8cc508474ea, 0x7715480a8195c942c1d000ee2be97fae881ad05b56e703a21db330101e03008810c8202341f6d0840791ea1c2dc086e6b020a71daee643ed4df1f0a5c30da234340edee797a33b82aefed2403a70d711ac0f23554da49f4e, 0x2204320808d06746360f8176121c330558488b992243b2840bc1af54e8e58152b22e1fc0000f0180adb56e716fdc443b006ccc0408641d079d53216e0433883acf7430c0a3b5dcc86df34468681cdf5fbf02c89ba2042b8, 0x2390741e886fb917b53e14b8a1b85653ba0d2dad2c2108000838c31cbcfc3f8005feba206f7110ec000780c0239040468303c0ac1d07f31e9767ba180a71d867c43c86df34437dc8835b7b1a47bd4181a01e00003c0602b, 0x34044040dc268639112122f49b0b8b3a0ff2ae7176d597dc57d2ff5d1035a0b016ccf7c0eba7c83a0ee7586108df1a2e43c8b34c0ff46ca1ba1c3a87ca82100001dee2be97fae881ad05d3f6db9cc05b33df6d5b9c5b80f, 0x9c42104f72477a2100000f0200300d0110103709a18e444848bd26c17c63cb8b3a0ff2ad33acb1fa0745bae810ec017fe41d06c0a3b5dfc87da9be25cd0c79574adfc32b689de49b7382f0d39313c000078100180785f18f, 0x662c0829c76a5f77321f6a6f897344686f27d19723de7b4ee43061dc5919a1c8a103c0000780c022040040ba3efd139272de5466933b3142f2804f00001e0400601e0fece86e0be0224d00401a31e638b8a124445e9364ab, 0x6743707e8112680206c9cadc40a79573f034b2d4c26751f2ad1117a4d80e8007715f421db500f01804408641011a0c0f1341fa2f86e33a0fe2104f5c447a990b703a1f0c6fa272451e1d67d76d3e1ca8ceaec802a02e6d52, 0xe486f1b70489fca014c28a4311d867e436f9a21bee441addd6312481087dd1e9d97123c84200001e040060dc011b886c9ca075c90241bc9fc99c08a982e21fd9d1345c006965cab51e404a6a222f54044200001e0400607f, 0x334055bb0715fca85435b6b16ffa22fb25c0982b84337a098007246dcd60578005feba206bf301e02341a1819e3c86b389eea922310a10013dee8f6d13c0000780c010364e5010dc4bfd7440d7e604720e832683f46e03a, 0x47610c0000f0200300401e1b22123616e0ea99008a3d12872b712e05feba206f715f4c05b33df16e21d8036a7e790741ee333bcc9761f4c86df34437d1539104f21814233c6b6f6eea828d24627daf6def2485708aea9015, 0x47a253b8afa5feba206b41602da9f9e41011a0d0c3028ec33f21b7cd11a19be8a92af9106b7758c4fb5ee6e9491e2f740431e46ec2d8a1a6d4de150970e1d38512a3086003658a21440000a43414200057b5863658ec2aec, 0xb7d1b7425ce05bfbb570d7c17677c85113c003b6b6adce2df22ddaed595d2e05b0003b4218430006e1bc8430000784200f0180206c9ca021b89700111291b0b702621639864043b122793382600003c0800c8d85b83a811, 0x1b2728086e25c0dab20e832163986414e9c97308731b40a5e92523d4d92accd2679c53f8f829513d1db21b7ced5a21f0986153bde31248046ea4790a1001db7b8afa5feba206b416d5b9c0e8b710ec01b33a77e776021f15, 0xc83a0d0c3028ec33f21b7cd11a19be8a92af9106b6f6eea828d24627daf71edbde490ae3c5823aa43ca713a963658da5e53a76d64381ccca22d619a5206994b053140680000a54f16a0000780c04c63c08acb03407842008, 0x81bdc57d36adced9980e41d06df3b5688d0c971be9e585a16f8bd8e7808addc93f16a000078110180996581e01028771a224245e9362e09c88f40824a31e068420d9394bfd7440dee2be980b667be0745b887600e9db53f3, 0xa195e07231eea0a3744df19f10c810f22380d6db81e000030c7811596069b56e716e21db33f30219074199a4cf38a7f1f013ca54b1b6e16b90f22ec003fd19beee8d11a1f74f028411896df75224fc48e0b50002797fae8, 0x3c82467a43018040b718f090c107c72456b1b01d02600003c06011021904046837e6da97fb0010eba05bee703cb806cee23942101301a59663c50ee3424888bd24a47b3913603416b753b6f38c86df34437dc88ae1fbbed, 0x142003b8afa5feba206b416d5b9c5b887600d9980e414fbace04644e05bfb7b0d6a421cdb188400003c08808036079048cf4860307e884b88ad41a80001e0440401b03c82467a430191b07e8843eead41a00001e0440401b, 0x220200d81e41233d21b6adce0745b8876cc04320e831280d11e835142e1902aec16b90d3eb7c1090238140e9b77e0790340011d8fa51cdc42d40002601e0440401b03c82467a4303a043922b5dc5ca8426438ec7d29019a, 0x8edce28e2e0dc5482ea19a06a0000601aee2be97fae881ad0741e41218dab738b710ec01b33010200213eeb36f902322688d0dc0b7f0a9e1bbd9ef0d6a3948439ae0dc4ecc1bd20894668f7dd4c33ce01a80001e030e5026, 0xdce2dc43b0133499e935285ea105db16519d144a905a92a1040000c035dc57d2ff5d1035a0887600c05f9810c83a0f21e458edce00fa7e6fb7537468733499ce9420a4d49d6d3d06e56e45080001806843b000200201ae43, 0x6ccc0408641d060d00d0351b865d8b02b9c9b8850a7dd66df1f0c08c89a20e9702dfdc377b6f91ad570208ba379728c2d2aa5210c1a000ee2be97fae881ad05b56e76034929352830a596e50ba001dc57d2ff5d1035a0b6a, 0x9a1ce90037dc5128109743f0fa479037000bfd7440d6d5b9c5b887600d9806010c82020cb82bdc42869227dd6702322702dfc35b7b04100003c061ca04c0440401b03c82467f715f4bfd7440d68290db56e703a2dc43b00, 0xd11a1e69ee23cbc2b280217ee480fc2eb9be3c81b80001e06c0e81e4860440420919e030e503422e040eb955083d1013683c824317fae881adab738b7ee221d803664fbacdbe408c89a2343702dfc2a786c0edecf78ae8d6, 0x12828721a7dd6621204644b89c0b7f2e0dc5bda3d8d606800043b0001e0223b738a41737710a100003c0800806875c8bf4401872813011036079048cf4860745bb0074edab20e8359655420837c879163b01f4fcdf6906e8, 0x5c1b8c858e640b7318d81e00003c060110200200d81d03c825218cf04c0d07c0bb1b20af9ab5b108c1561643662bb1659f40360001300f0220200d81e41233d21aff5d1035b56e703a2dc43b006cc03008641069d10eb837, 0x8c26810824a4405698df44e480d00f28220807800012f340d00000f018974c78115960680d8100105c4130218c3310541555853eb9240150159ca390f04c0000780c022b2c0d01b0200217001e4448f67246104c00007808, 0xe71734130006d5b9c5b887c83a0f2bc0edd0df13f64506e0000b5dc6e60d00020903cdab738b710ec01b300f01804720e83437ce321a7d6f90238140e386745b9b16bbe0980001b01e030088100100696582632e8718b4e4, 0x70d8291eb1440a0dd58073000052b883700021d8001b01e04320e83c879163b7386fb705010341420d0001b4d11a1f343c619b9973b3b30680010481e6d5b9c5b887600d980780c0239041323d4380d01bf028109f721c76, 0x36030086410689f759c08c89c0b7f6f61ac1ccda04808e0d0007715f4bfd7440d16edab73b66c828241a27d811c0843b00dfdbd8ae84d457acf2200f022020678d6602f7c5c341036030085211081cee0847767ce0d0602, 0x68b2cc7a5d0e60d4b8f442ab1851e82140bb8c8582100003c060115960680d81001065d0e3160573906cc61340928ad31b51f5348587300003c060080680ac4a0d90680000781101082467aff5d1035b56e716e21d80366, 0x1ac8f53216e0eadcd9804db9a8ad5865208e2a1add67aeb5e13be1dc58d8de03bec178a1d13a07399c81fe9608e0000f01b01e03008008b8811c2380010ec023b738b9a0d0003016ccf7c5b80f022021048cf17006c06010, 0x8e0010481e01e0300881001009b9904762c2507c0bb70d6001300004c8240f021602d99ef8b701e044040cf170bfd7440dee2be9b56e710ec000d80c02190741834c869f759b7c7c302322688d0c75b812eadec746ee15d, 0x1704300d8482e227d1ea6406ec502c8735007d4de5c8ace2a01b800c14bfc1bb6a153dc63842cb621cf95277c3b8b050bb3298efb1460baf0e89ce67207e1cc0061dc58eb8508001501d2b3e1d4ee1cc006e25c0c6f92604, 0x37905761f4c869f759be1c8875b7b0d608ee181b8210019040781001009b7120903c0306c894022bb0fa643d67911802ff5d1034678214faf84eb6f61ad745587715f42ddb515d09a8adf06836f9a23991ca5c0c05b33df, 0x4300980000f01804408008412078132e00420ddc303a0420000780c0228150922247a58cfb8a80740000f00f0180206c89439406c0831be480a41d5678d89901b8004120780780c0100986c894021b881081119ebfd7440d, 0x74bb1658942e27d04fe434c8df34437dc8816467b19570fb7ba8d6b125f01c8c3af92ac0c89f000863b71300b20000780c010364e52e00360450283a424888bd4e406f68a0083a0016168098506e0000d80f02002023837, 0x637c92b38340000784f821ee2be80d80f01804408641011a0f5897c3942501a586c870054037c1df5f2c4da9559a23433c0658cc5bee2cc0c9dc1a000042bfd7440d600fcc0d80f01804408641011a0d700d9dc472813048, 0xe7c0840d808431dbb589ca26169533859042000f99290b20001081b01e0300409f068863b76b10567282c834000bfd7440d600fcc0d80f01804408641011a0c6781e0691db21b7cd10df7220d6eeafb55c21b632990b7075, 0x3603c0600806886104eb1af47281a00001e0300401e0699d4e51f71f00d00001e03603c06010011ca814ee20d17118d83400006c0780c022040040346dcd6c1081e70c3e18d9ca1281a01482100003c06011068d6c0836e, 0xc8203f418bd605771312aab2286f3a8bd00006c0780c011ac6c31ca17a0005e01e01e0301a0fd15006c081ca8d80a5325670680000780c0682a00d81001086104eb139427c5e586178001706e2c082f0004015001104f800, 0x69c90de36e0902f1700d9dc472a7f2805301195525a4d40e96720f59736ed8b3d042000078100100d39202103603008e41d06ef4ea2aa4b5771b9b024d5ac45e00004203c0880817833c1a0f8176366680bd0680000f021, 0x43806c080081f02ed82b5b70c5852e83a000098078110180858b21c1b8040047246dcef582c6c1760d00000f02203010b1643865c0d810010364131ca128b2c0f4e44125841d09f6dc0980002103603c0601102190404683, 0x4b0402100003c0d88203005c04750abe33c8fa8351ebb00f00001e0200801101806c10997438c581302b0680e8e509403d3910c20963c11894961af8c6c0d80003603c060100102ec4f9ca08c0001300f02203010b16, 0x45ea3cd7d4d1cc3200ad85042de8130164f2fdaa567502c0000a84201e0234181690ac801a01600004bd003400003f41aaa45c0580b00002a03c0c01b01033d1784255c3907d6777679db3a6837b0fd9694855548b80b026, 0x6b9d8b4d01600003c720faceeecf3b674ceaf62360ee04c0000b00f0362080c21845e07957042b803d01080040aa3c8581e00006c5b00f1043907d6777660600be74010c6fa272403d005405a91e9a139284219ea4957218, 0x1e0237101b5ce3645b2e04308bf3f01e55d7500a8199f205c0001b01e020410170300587c0bb5ce2306792b36e0580001b10403c720faceeecf3b01802e0205b01604233f6e0f411970200a8055cb09b75a904d695b0b5d, 0x19eab91781e02e0000d80f0100586c8b6db83d0a982100006d7380f0100586c8b65c1b880b8cf23fb707a1afcfcc641caaedc68491117a4d80840ccab20e30ebd81700006c7a6dc01e0200b0d916cb82be4f930a08400016, 0xd6e4bb0a05a6290cc38858c9af79d21eb9220980000f01005d8d8165c006d1781e23e3d371af355c0780000f0100586c8170362d90c02401a72b9b22fe88108edaae2dc63d47c6c2680780000f0100586c81b02e03410842, 0x25b004b30265bc6d00b800dafb707a6a3105ac4a9ae0e88c6d37111af970c952a0601dc4a6c012ccb7b706e1e71336bd0dc1282c346813d59ab9302ae23fa0f58398574d18130ea503810130005feba206f715f4c89b564e, 0x421228147c802a010bf3f3780840000f010078128161b205c0c2950847280e6e2036c6f92215078b781080001e05c0c01c0360200b0d916db701082403c0000d80f0100586c8b65c005d8df4403c33f6e0f40489babe00d, 0x95892c970ad60021c9c84fc091d80b80001e0258d985e8a96cec0aaa00ea57020e1380580000f01006c0b0d916c05c0e0183940782168e042860120483b6af48500f00006c0f042d1c03c040161b205c0c1ca039b885b025, 0x4c1516c0d10993cef7081c38c2406d25703c0023b1801b40700000f013d156ba5b01a04c80a1632298286d1051006c0000f01296c09f4501a364f8ae0d59b5d6be8d4428404cf3fb9561259c2f29a8e8709644c07179dacb, 0x272602e18dae700780000f012b5f46c1b15b75010b3b5f2e3148e2ec8ab40e73530cf95012800120a452b8da042000048d9d59b5d0c33b03c4e44181e00003c048d9430cefa280d4b604e598e185e7c7566d75ae534b323a, 0x4b603409ae01b20789a0be1b83d67f26042c63e8073b4745728801e00003d0868d4420580b8094b604fa280d1b27c5706acdaeb5e59c2f1c2514b201ba00534b323a4c0cbec081ea20c5a9273bb06b2e5624b25c09580087, 0x4a0d28010f32e98256c826efccb9d8fbeb83e00b00001e027a2ad74b60340990132206d304ad18298507377597232540f820c0d00000f013d156ba5b01a04ca6a3a2b898256d10597cec1280001e84346a2102c027a2ad7, 0xe7fac12ce8e55cb795d4f82fa85d62a16075cc125c7d93aa06e631b59cea41e016001a0db2e886909dddf62c0780001d346074000096b4074000410261b2109e93a8d1d3e00f00001e027a2ad74b7a351080d0268400b01e, 0xb0a1200875a03612000316e9fcc23d84800003c0480d026d6c7e9b4151d156ba5b29a5991d2607313f965b1659e364e21940201180000f013d156ba5bd1a8840681342005b4181031bb5c4102603dab9700d90844d05f33a, 0x14cff9328674284241382155f27497064e590fca208c00002406ae01042997fb0010fdc5747385f43be068da67e456d686700003c04f455afa3510813ba29349cf6ea8a1600000f013d156ba5b01a04e801014c0e63992cb, 0x510043ad8341f02310c33b1288e45354527220c0b00001e02406ae010443d6b867a8a4e7b589400002406ae0104994108670ce0000780901ab80416414b7d14cbc820262a16b90f4c0dddadb983503f4da68d4428428e058, 0x2ccb80cbc8202643d6b9a820867441010e65d707c0881cd9063e51c11aadc29e431b52748a864c8911423048000c258427d4fd0482300001e027a2ad74b7a351080d0268400b0a83683f5ad84609043d701970f698041482, 0x1042224119de640407375c3323e18df64069cecda0fd6b61ecb30480b01099d8a64cbdbad49a1090000078094b6037a2ae032f2080990f5ae6a08219d1040439975c6363e0440e612819d0c0580b00000780901a96fa287b, 0xc5a13c779154d17b9ea5ad0680005305808419c0068dc8284110977a00685d3b016ccf9c2c3df171ba033a7e0b0000768670ce000dc3e80ce000768580b000044a4e0b000007816013d156ba5b01a04d0810f350b80cb904, 0x442842c21a15fee9d80087ee2ba09cf6e5f50359db410b16323b0dac5a13c779154d17b9ea5ad0b000007810012034da0a809005ba2ad74b7a3510a1059e0d27d166b086857fba760021fb8ae8272bea06b410cf6323b0da, 0x20027a280d36896d368131fb0bcf8ad7948384653169f4593208a8b12adc2992e0ae2261989d342dabb8c760e83688af48c88b8db8464e1a2300000fd1a2b5800878ec13c4480001e0400480d1503f61781b0900596be8d, 0xce6867caff74ec0043f715d04e63b2fa81a36b1684f1ded048aa68bdcf52d686700003c0800901a3f4da0a809005ba2ad74b7a35108134207c65242f1c2328b222262c160a69662d6b15302cb11829921d454121600000f, 0xb000007848013d156ba5bd1a88406a101506d07e834104365d427c7a43d2c612a2cd4081a00001e024068fd3682a3a2ad74b60401a0d985e1600dc7c0ce534b350241229aa29391060d00000f09005804ad7d1a88508584, 0x4d17b9ea5ad0ce00007809e8ab5c06813dae208136acd5c364216b04b3a39572ba0751f42c1c2b197339805800003c0480d04c2086cf45085a3809ed7d59abb582ba0751f52da59dc2abb41ad729a5991d260730db540da5, 0x4c03640bd103425cccb73b60021c9c87659663d62b984964b940c9a1c26280e180b8636b9c01600084346a210900d02c016b086849c86714c35c2106700003fb8afa5feba206b4110ec01d38095af6323b0dac5a13c77915, 0x680598d817d06040c6826752109b425934054d0c01600003c04b1b21c617a2ad74b6034099d81541bdd4b2f6e699907173510592884ac33a05c0000f0681200b009e8ab5d2de8d44203409a100b00403394d2cc8e81295c, 0x74ec0043f715d04e57d40d682094537381b58b427ccd22a9a2d43b25b57a01a000a8abcc1280001fa351080901a058b76754208727f25b6362a2c11a10384e508da208435c0e00001fd152d8265bc1080e00001203746848, 0x4b7b81328135ae9900e260068d6dcc2cb2dc1ee7f7425fee9d80087ee2ba23b2fa81a36b1684f682455345eee917a171e0a75834515979e2fbac2400001e0700480d4b605b3af452dc1ef46a214208727f2645af608d0aff, 0x4b6b5c068164c9d140981c4c00d1adb984399d4b7010e8f907a10d90f7a3510a109fc8f4536e0b12860298480b0085579a1dbb72ac202c49a573279646040d000014ee81600000f0120340b21cceba3510a1014d6250c745, 0x5afd3d2d8420683d2a284800003fa2a184133d80e034000b5d706e2dc97500e00001e02406a5b5afd140b6754c85b80e034e9eb7b70042d460580000f03802406a5b02d9d7a296e0f69916b8340840949c88306800007809, 0xee2be9b56e78ec21d803f3d4fd152d978421bdbba9a48c4fb5ee458a12f7b74f0d05bba2211b6cf19dcbf75f5b8c89045e710c1d8001b41802dfb8b6a7e79d1a1e78cec909fdc62e1bdd5ef15d2de1343380001e058ad6a7, 0x2c6be3b7712f084040416c50324839e6902250000ed100200003f27bb0249ec1ee1d05383228e34201fa3ee197546d550937820000016440842f45e5b35799dd88c00003c338164b26bcda0c04f2391222a9344bfd7440d, 0x600dab0689f0a60a81400416c00007887600ba1f004cdf2058bc2108891084882ec39411c689f000058d7a1849ef3aaee1b13e0a3254428ba269c064913400007bbb78d8732489f05ce4e2161b05027c0060bc90e044f800, 0x7e79d36e218dc88803b15ddd6134f29a43208af7425c7c1ba78179009918b3c6f9dee1d04088c6442504d61a16ce3442e1ba095ab2539673e27ef785363ac731d87600003df038da080ba2120810a214002e87c0058d7c76, 0x5b80b77b22b8848206885310d79f25ba1724e6f245f07006a17031cca5215839e23234bc3b00001fa9fa28484b6b792c816420d403395a5afd3cd79b41809e47224455268bb8afa5feba206b416d5b9e3b0b710ec01b33a7, 0x2c56b53ad7e9e1212c9afdb8863727454b6881082de6a06d33a0c06d4bfdd3b016ccc0043f715d02dd3cc76dcebea068e4344aa5220670ed9db0ce0a19be4164410d879dcbf3e14b861ba46f77707978575f7daf78aef17, 0x2cd9d1458164408404c95ad4eb5fa78484b26bf6e218ceacef727454b7b5cbc30117e9107b95c119216570538891084747d074ae9e8a8956f64c4a000d4f0048ba442b86467d88c00004842885000b01aa757b942140000f, 0x1345704628b7a321544ab7b262ec001b436a2d80000f0ed9d40b15ad4eb5fa78484b26bd0c6e4440840d00f8e48ab04c8852cd9d04a2a21340612209f13e00007f454b65739dcfb13e00007ea7e8ab5d2daae2082680000f, 0x4f2d9980ba76d5201b2218dc8b5cad09a7a2a258bd80a5e3f1ba893bd72b125a1f9b414d8e4448a70caf88797002c5ea652179a2d260b1000052b78bc00003c4167402c56b53ad7e9e1212c9af4881db6e25b4408404cda9, 0xee2ba05bc764f34ac77afa81ac41a0ac8b482c4d436b7a2a258bd80a5edd449debbe2561cc84dc168adc00bc1620000781634420954ea74b7c935b0ffee2be97fae881ad073a0b64b26bd227452f08436e1074186469585a, 0x151c7ee557c29b2acb8875176d6d1d260494c58ecce4329a0c3a800c82f4512a3055f5345d80001e058ad6a75afd3c2425935e911549a20ec27c5b6dce8a96cbc2101059d05df2420ed935b20c1fe6444636a5fee9d80087, 0x1767c20ad79d5ab8371210b181d40000fdc9d152d9af9ed2a5706e21876305d80001e8250c6e45ae96c3a96e36863cb09f05246bf50cab952ce83a80001fd14dba09431b916ba5ba041ef9b1f0edd056bc839b44b380e6e2, 0x83e6c0650006dc894610004ba5985f675953540838c3d1ddb6a55a91502f40000f4ba5985f6750ebb9024ca9aa041c618e5d1ddb6bd84900003f7225b420882c60495c1a3bb6d7909200007ee44b686104875cea2f8b325d, 0xcea6805474fc82599085a909232de881144aaddb2199c0c32c0000f32e6a16bee40ea2f4ad6753402a3a7e413681252e966e8a96c8235b4c092944088eb9a0cecb02a563297ff715d11d97d0ef81acfed6dbf60e32c0041b, 0xb526d024f454b633db2683022c09444a262d4ac652ff60021fb8ae88ed035882c8b496d1838cb0009745f67519edcd81358d0692bad3d1b6284c678004ba2fb3ae06afeadfad3d1d06929441d919e00007ad7dc81d45e95a, 0x18432d700d91a89812528806eadd8b0e625c15e198d56c9c7f41b6a8ec1d321a0b6f857f440cb00003d2525b15e764d16831aa00320a207a20455bb56345615ac2131a8000078cb5afb903a8bd2b59d4d00a8e9f904b3210, 0x20833e5df2d33a3c8d50e63681769585d00003d256f78c4c05b33df6d59d52d8d56c83c9a3e83d102a4afa4886d876618a451d8670541014800007ee40ea2f4ad2202f084024a5d2cc2fb3af455ae96cd00a8369d3ed4e41, 0x420974b30becebb93a2ad74b6175e881170868bad6a04a2d61b23563542a9932e09f61740000fe4bdafb8b668ed90fb525c6d5b9d80be1770f7ba301dc829942115a4408412e96617d9d7727455ae96d440a431826570197, 0xb200007a5d2cc2fb3a875dc81245ea1044032f9285d356291adb6eb90630cb84900003f20a20421b916bbd1022adcd175a148631ab0c27522900000fe8a96d70199a5f5fcdc8a400003f92f6b8ed90fb53e1def18b20a20, 0x177b902c85d20e6f356a10435b70088c2344d91d48a400003d2e8becebb902eca9a9430c728a88222748785d00003d2e96617d9d7a2a5b4205e0c65085c020808f5a3326467d85d000974b36756b6dbb9f72da9465c2c98c, 0x5f5035a08d400003f41e75d5a974b30bee8ab5cd42e032f4ad538caee33687798d1e52a06580001e2912ee7517c598248bbdc9d156ba5b0ba41cde6ad42086a846dc30a0446a75a322b80cccfb0ba00007a5dcea2f8b3049, 0x17c598248bbdc9d156ba5b20e6f356a102b49286aa1aa10d936e08d30a85b41e41c869818137c0a7a23434426fa57cabe44c3b8b08abc077d8a065d8556ec587369607eec06a52b1b215c9703f000a9c652ff74fdc5745e5, 0x8222748783f00003c1f85d5102912ee7517c598248bbdc9d156ba5b4205e11015a318266842e032e410c2a16105cb4ceda9c83d70298cfd0710a22302a56329b50b53b590c6a3476c7a23a4b7d0920000785d5102912ee75, 0x5fec05b3300ee2ba05b9f47bebea06e431709f759b7c108f8722688d0c90ceb3f87c0ac2dfdb467e0b9ed4337721d30e85d00003d2e8becebb9254d4a1863945441113a43c2480001e9745f675dc80fc24ca9a9430c728a8, 0x9a2903a3638bb8686a24f6598a02e80001edab86ef97e682f073b60613aa573f0144802f30a400003f726754ba59824a1031865f969b4150b8041641440264ad03f17c1d7a2ad74b6ced37ca1d06045ada882096c78fb6a, 0xba4a3726754ba59824a1031865f969b4150b80416412b4880bc03f17c1d7a2ad74b6a2125260eb9a0c861d9a20a9c653f36d4d998077116e7d0ed6e75f590d3eeb36f8f8604644d11a1b74f0222b18b86f75df257440d5c, 0x16a000d3ea314800007a5d2cc2fb3aee4e8a96c24a10318b80cb882e5a2a0da05d0b2047ad326aff4acdc85d00003f726754ba59824a1031865f969b4150b804164107e2fba2a5b0baf4408a7beb4c9ad8d2b3721740000f, 0x19610aa28f21706a81e4a831b368d4585ba8c5868084c8633c0000f16eba043b005feda9f98116dda0f20a5be7190f59b7cc89a21582b82bf6d02861d05c0a03a3f0196000521a2eb4d91d48b5176003208c2b62bf93dbd1, 0x6f8f8604644d1074b7495f8c436e947751ac33c000ed90836c000876011db9c1f4ba865c6a00001e1745f25d07f9d45225bdc841f568bb022a21b70d5c83a0c867452b4b5d30510194d9980bdf16ea9d2554d4405983a9b4, 0x22db9440d519e614870a8a00681701970796008228a1ccadccec9d07e0000785d17c9741fe7514896f72107d5a2ec08a886dc35525641d06430ad2203781d7a2ad74c1440653f36d4bfd746e781a33cd01aa1a990d3eeb3, 0x51217511b896b0ebc2e80001e32523087600b23b8afa5feba206b414f22ddd3b6ae8ab5d2dd851f8dd4e2893bd77c4ac39909b82d15b801781740000f0ebb93a2ad74b79d45f1664ba0fc2e907379ab5082202b4293208bb, 0x499a2c3c8004461895bb588d63f02bc350c4000078484b3a9c58ae002cb5c5807607e27cad74f35fb710c6751b2ced232e84b6bfc43b00ee31d9882c8b485e1086e45a8830c8e74440d585a24455268ba28c928a3bdb5bd1, 0x3442c46cae0160883723564301db3ab3b7a21881fe74512175232e84b6bfc43b00ee31d9882c8b48bea06b414f2e9db5178420b5106191168911548efb0a3f1ba9c51272b2f5df1496f51eab9943f82c29b808899485e079, 0xba9285785d00003c2e8484b2058ad6a75afd3cbc21035fb73720b15c0b51061910ec2c01fe7413e8633a8d967691910356e8a96de8a890f257145db1a213687e093496b142e80001fa9fa28162b4b5fa78484b26bf6e09f, 0xd4eb5fa78484b26bf6e6e42f0840412e05a81d83c80087a8310b07600003f53ad702c1d82e8790302081fae01601740000f09096753ad702c5690824a55d535b710bb52b143c80001e05b53ee45ae881081a2162b805a356, 0x86419cd98530da1ae97c3a1f9d6886ea0d3ed2d83804148000d421802c568bc21f9b414c3243213e000078162b5a9d6bf4f090964d78790309102eb44344f473a6e44408404e96d6ded6109a236ab614ae09d00003c0b15a, 0x349bd9f015d0a2795fbcf11b6b244ab4f00d8f1cc80600003c0b25935f1d85bae8ee221d80366602da9f9edcd4fd152d9784201b4143e00a0690d4ab88b14252e1869065f9e70ab36c1d22b8b10006a00c674430c703252b]
private def sub_c_0_11 : List Nat := [0xd4fd156bf4f090964d7edc0ba1e40c24413ab80bc2104186452dcfb3459d1a23c35523048036a60021e3b2ff5d1035e8ee413e92dac0a46dfdc57d0b71186a01c218c76cff1edbd1631122143215823832e14df2f79640ab, 0x88910a9788ef1a1c45054df182947e1b30e90a83280001e1e40c0484b2058ad6a75afd3cbc21035fb710619148896fa289d5c13ec6085d688aa4d13d1ce9b91e190013e92dac00656f4bc499b3e672007e00600003c0b15a, 0x8ecc004605d6899d282c80a56a247e31ca978ed9fe3db7eac05200002c5e1084448842384700001e0583c818345a9c030f8090964ad2d7e9e5e1081afdb8830c8a444b7d144eae09f6305e8ee45524004fa4b712da829ab7, 0x712860520676763f2a5ae8600bff9208c0719d158028163a7df05bd74879f3b88c00003c328160f2060d16a700c3e0242592b4b5fa79784206bf6e20c3229112df4513ab827d8c17a3b915490013e92dc4aff5d1037b8afa, 0x4186452225be8a275704fb182aa4d105ddc8401b547613e1963588e0da2300200269c1940000fd4e96fa28162b4b5fa78484b3b90d7edc13a1e40c2a92f084106191488b827d8c13444004f8061f01963588e0bad11e8a4b, 0x4186467d8c100c3e39206511897c4fa2362ee26a6d2bd76c0043c768de434030004bef440b178a5f7275cb0010f1d84f90dd40d2ce03c790627c00549b908744600001fa9c030f80f20602425902c5696bf4f2f0840d7edc, 0x10ec01d3bd1512aa41c25b2f0841baf9921b9e33b46f51a6416ddebdd165e2c509bda7a5c94107058b04f800a977251186500003f5389d5c0058ad2d7e9e1212c9af0f20612205d688aa4d13d1ce9b73727454b6880bc210, 0x5bce24356bb13e00007816441a9f72079ce8060d1048552175a200620e230ad2d7e9e964d7a4413ab81e1bd10ca4a0bc210b04a884f894a102500000f02c964d7818489a9fa2991a579d1517715f4bfd7440d682dab73c76, 0x7a20583c8183441215485d68856b53ad7e9e964d7a440ca018a092820e27570674db8863727454b6880bc2107862304a21d62ec719d89f9f9ae5800878ec1aa5710da0ba83ccb4b78f8704a00001ef473a6a7e8a96d44a13, 0xbad10d7a440ca41c4eae0ce9b90bc21042692d11cfc95c6ccc452b32227c0000f0901e40c2a9d4fd140b00628296cad2d7e9e964d1094200f442eb4435e9103292820e2773a6dc431b910eb1c6772b87e24b71227c0000f, 0x1f8e2509a239f8290003c48f819c4f80001e1e40c01600c507539282b4b5fa78484b26bd2205d688aa4d13d1db9d143289413ee247e3c48f819c4a00001e27c24079030aa753f4502c018a0a5b2b4b5fa7a59344250803d1, 0xd4fd140b00628296cad2d7e9e964d1220dc99d02eb4420e2512f88c201dc57d2ff5d1035a09af8ec2dc43b0074e274d4038db88625731c0c97a2190530040a3193e02a2693758a5000dab600530da0100134e004001e8893, 0xe8a96d103d103068954b4413ab80031072505044a25f1184004f8a414a92dac0ab88423bc6c6b00c000078164b26be3b2e8ee221d8036a7a3a9fa2a5b2f08400106d050ac1f069f348e922c5092fc2ac0000f0901e40c2a9, 0x420165ad997b041740001649456910210a9adb8858999581200000fedb9040b1784200540cad7a109698008789fce00a80001e058ad6a75ae1202e806494abb4254d00c00007879ce81740b15ad4eb5fa78484b26bf6e6e4, 0x11800007f45edacbb20816ce8031f293e35f1650c05335a20d9dc301f00cfad83300003c0b00602a121767322b4983b6b2ec82881b75ca0bb9d00380c7ca4fba2ae035f1650c05335a20d9dc301f00cfad879000059b7220, 0x44172908099e645693076d494cbb20978e8ab827e377067cfd659970537201f8b61f14823e1f90a6adc46b6a6cc2dc0e92ec87b9c4244211c1c65706487423374491e04114198006d5b9c5bba73a5c28c33f71661c15899c, 0xc8205b2f008344d91ac47907a9544182705908c2f00001e05803015090bb0ad260edb90510178421728198070101179facb32e68814dc816d481f58834b52011c94129c6465414a0660002f16e08a0000781600c054242ec, 0x56329a68d99b43c9e218d11800121e419024986836a5fed99800875d02df21ee781a9f759c08c89c086b6fedec23000243c826148748124c341b52ff6ccc0043ae816f90f73c0d4fbace04644e0435b7f6f60c800007f6d, 0x3402a0da0fda1b2a46515a495516a6f321961900000f6c8045b71bc20fb93a2ad74b6190461a8192cea54a102b4811302167305c799316b0a1900000f6c80f121e41d06430de107dc9d156ba5b1184050b4ab2e3435080dc, 0xebb916ba5b0c8238b0f2da9490c6e1974200acc60d9478cedb52ff6ccc0043ae816e35373c0dc869f759c08c89c086b6fedec2500000fe8ab5d2d8a83697283d88e00003f2083f0ebb93a2ad74b641db2683022431b7064, 0x14a00007f455ae96e515851b23259dcda1e4635e20a400003f2083f0ebb93a2ad74b6238b0f2da94370cba102b4d58c66830228e98b4a21b2cec79083788fcd7fae81a903721b7cd10df5246448c435bba89d00003f2083f, 0xea96d250a52683719d1062e23650b49b31ae2479042902994528004206f0838a5107dae4020c42c2940000f6c80452515a4200f1b768320f907722d71a990dbe6886fa9df1614c4c1537990a462c3995b97142c8124e8c9, 0x9443678faff60021fb8ae81a8c41645a4b68ac04a00001e0fd2d96114ab80cbd7e1560000789d6c80f0089071299041f875dc9d156ba5b14b2a6a833a4cb2ae81054202534f0be314a0000789d6c80f008e8337841c4a03f, 0x1e0592500665d90510178eda054247325d81e4199070bdc906ab64079a0c060455961d44a1af4b432d450dc32ec585201500003c1f875dc9d156ba5b12827483b64022db8558a83683f43dca914a56925171a8b5358b732, 0xeb590cda5101086451c87900003db33016d41099764102c880bc210d06031658d432f95b21829b9014dbe0b6d10211bec44885d25b18748a61780000fe6405b7274565c880bc36ee48355b200c08ab2c4a01ccac22019800, 0xc425d40fa79cee645d9b62ec8bf07c09d00003d977455c0221bb83302db916bb6adcfdc5f9842420178cc879ce898cc0e1f6c1884ba81f4f39dcc8bb36c5d917e0f80bc00007999e64cb80b2202f084022f3f596350cbe39, 0x285cb27505e00003c2108303a179977455c022019f3202db916baff5d10345ba202f08404e845e7eb2c2e8d4cadd6b21d10ed46e52e1e5e8c577226f6398c1edd89d00003cccf4565cb81bbb6adcfdc5f9e744c66070fb60, 0x2b4880bc2105afd1772260091cc819dca5c0ddc4405e13ba0c06045e7eb2c2e8d432f95b21829b90c095bf6a6f85981f8b67c2970c3688d0c3e295ef73cbd18974627da57722248dec73183bc4ca56fd6533f914f6bafa8c, 0x4e6e8b311fb7429c4b66c5549941bf6c8c93b1c4e81a0642907e8be5f80540075a9516c8818a40001780301508420c0eb1f4e6e88fd80702c880242ec5963504e80001e0180a842106bfd7440dee2be80e8b7600cbb20816, 0x2cc0a45280001fe846a31fc1e7edd00a400003c0b24a4405e1082d700e0202281a3440c92f05e6c840f9fca813a001ac3a96b61780000f00ccb80b17802a10841aff74ec0043f715d00757d40d68217803808f44c7c229a2, 0xa97e7286a6114a00007ee47f17098d8a84300fcd05824382900000f13a121658162f0115767322b49812500665c880041a21482942f00b4aa65930d100160000a806c82058ad09d440121762cb148960042106c8d5ad4997, 0x14689250a55d8b752f0ab08a681d4b21154290000a8368d6ea69f5a9606a541031560000780a011cfc528a8368d6efb1f50640692f4a86b040c5280001f7090c00a010265975f5034b2cc7a5d6e97d8fada52162a8d073d, 0x3c0b1a2e8ab2cbc0455d9cc84eb2ec82881080f8e485b4f88a4e7e214cb9990bbd69e25912ccab104a5a676bfd80b66600ba05b8d47bf90c5c27dd661e5f0e443acac37b5bb2381e40000f4205e11015ae7e29353808, 0xba0a6e416616cab104a5a676fcdb52ff602d99807715d02dc6a3df5f5037218b84fbacdbe0847c39134468631275958050a276fc1402e67efc1ed0747738742e80001e058bc0455d8929972203441e41f85e2c2d9047079, 0xe8ab2cbc0455d9cc92532e4400fc2f0752c3514da35b11c5c58b0881b21617fb00ee2ba06a0cb5f503588314b496d15805800003c0301502c5684ea6009002c3ce83e8ab2cbc0455d9cc9976414408407c7242da2939f997, 0x15e1600000f02c274242ece6456930015494019972202f01156580be8a1e74185d07e1d42c161a8a83cda35b11d440b8db1194c597fb00ee2ba06a0cb110bea06b10629692da2b00160000780602a058ad09d4c012005879, 0x2820544cf5a9f6644930d4c86074b376d7fc21024000085203b681500003c0332ec82058ad2204209280a89d4c0123992ec0179d00380ce8a6882c099bed729f2ae03336a6bdb771105715bd103225d64ed9151602c00364, 0x9f66471c8b6132f4720926466da97fae81a903721b84d40e17220150917455b8d6b27dd544c629d5227962350e882c0a80001e058bc0064408400580ee7ecb822811015b916bdca5c1d14cbc823338e4148b63440fc7c3c4, 0x16c5984cbd1c82568522ac0ee8252d27b958cedf9b016cc2dc6a5937bf90c690b84fb481f09cd313652f3359e9d82c2400001e0180581102c5e0070453448810873f015b916bdca32e0a41f8f87885057019965dd164175a, 0x3c0b17800c02c07045015b93a2ad7022f45976414408439fdca5c065cccc82053d68b303f02aab02427b44764c0a80001e0180581101405b722d74417297019965dd14bc00e08a8439f997905d6a7d9960520fc7c639, 0x21c5e1253d149726c0531b4b6881080451500fc3a9a0017401498150796b8240002b85674181500003d2dae032f5f80580001e058bc00665c02de880a01c047a28453440579236407eea4da0c20f6d6109a23b63614ae006, 0xf2000078061559d18da5b5160543cae03335fc0a80001e05b727455ae96d100775bc10aea6dc0f20000780615496d8ddb102c689d4f4530a880bc1b39f94402e8d9358ebe92077000438c28c07141740000f00c6140b107, 0x162100004802c41c0388401c030d10580b000007ae002db93a2a5b00c438c2978ea0a0c3cc811080000781620e018871852f0841253d101484d25a234b7d177249b0919d00701847c055022e0ea0a0c3cc81090000090e9, 0xc6140b1784401628016615056b53808014cb8ae23a5271e92f1964db440f088500003c2400621c058ad1780b0114cb884d4e0200532e3442a8cc89d0bd1e92f7a232c9841e9c82c8a22561c533a160000061500598d83f, 0x4747641e49b31bd140c9261189944f1aa0840cc4a0f220863c7b0d9066000078061502140b31b0ea5e0229a0e8a96d081854401628016621d49046094dc2230000061500598d8752f0114d010e30a09b92c8113a00007a10, 0x66840031852f08802c50003201f7236920e43a92481db81200000f420018c28162f08802c50020e2a0b30854b6c6d4989d0220cc1980001e0590800630a5e110058a002152d966150c6d49e8320e4383a845340db82415a, 0xa70c83945310ac41a734fc802300000f5d021d802ff5c6b23a45b27002140000621c058ad24a55c53a5605800010aea6dc0900000780630a059101784201628001906601f72048066001b4848d1c10aea6dc09000007816, 0x1e059100334206300c807dc8120bc00630a43b47524db92042c018552d5d8d9a2154ea52df454b2504807715f4bfd7440d6831d9b330174e4a1d42442b95fde8862070860ad06575edd6565f1bd684d25843e2a0543be27, 0x6aa0543be276ea24c29d3f8470ca220430e42920b31011eb8d643dee906915851302a00007f715f4bfd7440d682d99808181540e1e8e8e00ec6fa2a5bce86156f453512d39a7db1c80dd449f15a7e29000358712ebc4e800, 0x32001747715ff05ad5b910320000780600ec6c0b6e4e8a96c19a10318064871852b4880bc0484b3a3a92218db9205ab928750161e88183442a8ae2a9488505d4d7f2001897fb0160021fb8ae88ecbea06b4111827509a4b, 0x1be03885f3e22b91003f45ce8cbb209882012744638470ba084600048e4784600000e035106417ca71c311afed61dc006417ca71ebd862000d8310b5cec59ddb0b5dd341600000f65cbffb8ae8330e300e915d2ac42d2019, 0x3c0700701a30910099216b5d2515a959cc8061a22f03012341fe7c6048ae44c4187b21ee4e8acbb2088324a95c6feea226c4991dc27f081df5185dec461a52da08d4222c95ceb74406c9967122308e88f00003f21981, 0x41e290d5524129b842081e001436881e11480002f5ae41e17800006150058bc0453442a9d488f00003c19816420630030074b6c6c0a80e018928d10aa2b8d60960190b01ddc601500003c0380d1841dc2108311efe18d877, 0xa937216e81e00003c1980602c5690818c02a5980f31b4bda9c0400a32c9859747a4742900a80001e0cc0b2204200180a8a831859ac173f2f0114c295a11fa0c0425be8a0783a9610229291d3169763654a88303a178793c4, 0xcc6c553c34f20cf0fb8c0820000798122acb97fb0010fdc57469503ac42d22c80660000781503c01d700066362a92d999afe573a298502c5e1087504f01e6840290000541980602c880bc04515065c42029010974d10aa, 0x3c01d2dad7e8bb91700290180614184100c000097650820000781503c01d70006637d156ba5bce8438c28162b468855199d6cf0ebfa6105203925104082d60ce8881803fc859752e20a40002902a07803ae0ce86640b1a2, 0x8375f8f6a1d17ecee5892802c00007806085a3806ee4ce99d5ec28d518a26a540893a3352302905200009116052002e627a03c00007806e8ab5d2d841a980580000fe8ab5d2d90f3504100a80002c0180300001e56803015, 0x1f59ddd9e7619a02006ee4ce8fdac154a83e8056c9925690701480020e6f10601e00003c030e41f59ddd9e7601003772018ce9d156ba5bea0a0c21259d1caba7b730940056510c85301500b1018d00788731b052b79fb0cd, 0x4b2364720faceeecf3b674e8a0a73abd851aa320404137807a926dc0520000354a19a91a3e3a81e95ec2080001e02006816dc4b5f722e0091a392c8e41f59ddd9e76ce9d152dade19ad407a01eb040a50e82900003c030e4, 0x30000078085ae0340c6e402cb8371048d1cab814dca378dbae6222e615369210102c000078060100340b6e25afb9170048d1c9640c18521c0a461a989565367cedce61205361fa0520000780801a05b712d7dc8b802468e, 0x5ae96f51edc1e809a7c8a8368534b30255bc0980000f42c614410d95c1d152dee0a042f8b347c7515f07a04100003c030825c1d156ba5bdc9b88b684807e967472dedc3b83931b442c41cde0269532059d029001a8d2c842, 0x10058412e005204c0c04104c10957045109b5f576b05740e86cf458fa96f702d7d06a559d8be11f7318d9a03f0da04780000da1140d6511e000078821b3d156b8a83683f53e0840008887373058b3e42280001e20970745, 0x1e0216b81603009b9b725d1c10b6e12a2f80580000f0300200b029026209702d7082098212ae11e8614922f9f2212a6ac52160980000f010c6c0b026109d152d8424b3b80148825c1a0e7c9532ccda2d73a941e2100000f, 0x21cc6c5403f0471853221ce852af711071876081180001e018040160180418d83f15002cc2ee4023907a2ad74b7a0fb5a656d427aa947629a9932186faa1da9be05e31ef84c36881e46ab7b8a9a1a83c7b0231b241811800, 0x3cb774565dd0b7107bdc8b5c545ca3787d4610754c8870b8d521b23f720f1f6acfcdb52ff60021d740b7d060479c23d53190ea6b7cd10df53be44c3aae1580740a16d22382e04c00007806010058086e4019d156ba5b, 0x81b90c5c27dd66df1f0e44d10624eb2b00a1bdada15d05cb20268734561cc0000fdc9d156bb2e4385bba10a80f7b8ae51bc1847d4130417a2047a3a906b16c50982600003cb7745e85b88de1f547aa60579d9b6283b41841, 0x1e21d800160200223b7380382080000f00c08c04016021b9006011c83d156ba5bd075313054520fc91b74ab07ee60d40c9674d4b992cb06f2a598a2262c5b813041b45c7c863f36d4bfd80b6660021fb8ae816e7d1efafa, 0xd5a6d07eca941b39198b162db72a7d1bc9fca60ecf1fee220b21b7cd11a19bea77c898b08abc01083bc3980001e019b56e716e21db300802c0437200c1fb2a720e83c869f5be408d11ba78127798eb6db1e0ac3304042000, 0x109730791aa1d7435078840000489b88400003c0b00c31e020086e40239056ba5bd06d6e7233162c5b6e55d4378ade7f3375300f0ec83c00003c03023010058086e401804720f455ae96f4187321e404a6a645a81be30cc4, 0x13dba12e6e9ed518b229126fba205280016ee9db56833cbc28aef177f7bd8bb248d0e2780076b1e46aa0c08f00003c030230e605bb5a65018040046e44862f56bd5221e044a69010de992a832407863fa2a5bd07c91b705e, 0xdc8b5c87dcadc52086e0116626fee618f5a9dafb8afa5feba206b414c82dd80ba76d490f20e8368adf722f6a696f852e186ca7bdf8506c6b21c1f6d328c69502d03697d226634ae71c1c00000f02ddaf20808e8ba0dc4c8c, 0xdc803008f455ae96f418230e7dad32a43aa42f48790129a99037d5064863c1e084b95b8998ca2b986fc6408f0bc3e052870153436979460460000b641d07a2343b7cc87b00e611cdec2a40000f00c0207c016019d152d810, 0x9f46d03800001e05806010011d152da184121d67b0470bc0000300f010058086e4019d156ba5b637c9208849e4c43c584fa0560f00000f00c0200b010dc803011a184121d4b131be490451d90faf808c0000f00c0200b010, 0x2c0300803c07e17839d020e1b886cae0dc804720e838c3310540fd11cb50de4a99c88898b47b9fc2354c6433b211b8fe4406a4544200000c058060100106d0b74610e6000078060bc0200b00c0200f01ff454b7d0815c61, 0x1e018040160180401183c07fb9320f455ae96f4185e0e0b8371073a04432868844c887013552b5c969f9aff602d99740b7104f7e06e43170df13eeb306ba220464457e6ef749bc1751886b7750bc000078060460212df45, 0xc8296fa2d022196b83805e1060777257e06bb895f8645141900000f00c08c0425be8a058060100780fe8105e106bfd7440d6d5b9c5b887600d980eee4c82873a102606bb88412bfc86a293eeb3811913810d6dfdbd838000, 0x9533901ab160220000787001096fa28160180401183c07fa0f20d022194342f0836d5b9c5bf716ccfced70f20c8370290d9104f132189e6f9ba3436e9e0518b86f757bc574ba04d0a400007806010058060100460f01fe83, 0xea0477272642c5b8839bc9032c59d02300003c0300802c0437200c4b7a0c1183c07e17808f2636863cb7107952370831f8515b884a01100003c030160bc20c0e8080180401183c07fb9008f454b61ee810700a42a07ead4, 0x11d152d83c07e08c1ac7c1b20ae7d02300003c0301108405b208084b7d14060100780fc11d024b4c0043f38c87acf2236a16efcd5c0500509f6046e97c27483a87f20d2da188d9dba24a3f83500003c0300802c0400603c, 0x4135f01a80000c03c0b01108408fb680c021904047454b60fc3a8354c9d0813421b44969f9b6a6ccc005b882dcf90d3eeb37c302322189dd3c08280960500c36e8350000180881602002258b3b2500d40000f02205806010, 0x21fd152d8dc17cc6f920b0e4d3e80800001e0180425b5afd140b010019b9008842047db41a8fd17c3719d07f95643d32161637c90587269f40200000f00c05808842047db404010dc80301ab1be483e208a3b21e9919da18, 0xdecbdb2356e4d5299398a597ccc11800010cbf96b6402c00007806021a9d9707f6742f87e8424c85ba5a20957b68bb681100003c030080fece85f0fd4b6b5f724ab21e9900810665fb89ab01000003c0307f675b916bcab, 0x3e29983d01100003c03010d4ecb83fb3a17c3f4210112c29940b19a4cf2043b1014128d80880001e020030fd17c04353b2e65e2a9b20dc02c06aa602321e0580000f00c0200800a269a9d9707f6743705f0fd956404a6a64, 0x1002409b1b5ae96fa28f81ea983566d714d2aea610960cbfd80087ee2ba1bdc8ce71334b9996372369c491547b6a372ada02c00007806010ce86e0be1fa1fc086a7014cb89a0114bd1ebd11960649856ea6d07b2ac5216e, 0x84047566d714d90404813269d156ba5bd1ace86e0be1fac6c7c0f54c0058118ad44e9350a03e04e4ba5633e4610c484a3db4a0c80b00001e023566d714c027a2a5b4cadb770832000023566d760021c27f3804600007806, 0x3c04009e8a96c09c2f3e34357f17306a000079b4013d152dacf9f40c80000f011ab36b8a6013d152dda24cbb80f90d90575f80b00001e020210fd17c04404eac4b7d176b8a602c41ad10d94ca7cb7001100002007806, 0xc60c259a8c68241480024718e0f400008d59b5f208dac8645559e443922e41e00001003f566d701296d7fb0010fdc57447662036964115b480d40000f010027a28130221080b1b46b60c86c8354388f7a3b582066e644016, 0xb6240cdc9f1a20364db99d59f4ac4e0e3962056540354ca7767c827554ade2164f0580d40000801fab36b8a6c82027a2ad74b7ac429ab760593c448352120b2e55a9078e33172d007a14a2129106a000046acdaf90746e45, 0xdae29b20809e8ab5d2d81302205b3aa5d511d681af3ba21cfad89031547c5300d936e999729a0950c59329dd77e09d552b788593c160160000200300f02205b3aa5deb402409a882cc10b566d714d907a2a5b1506d1ad81b, 0x6768618d81b28a10b566d714db841e44252509a7b1b43c215b9d9c59f28e81e80036f1f01e00001e020048161f010b566d714dd156ba5b026045329dd3f3b83709b43c32ce17b3be7651549510e64cf81a80001003c216ac, 0xc83d152de8d0735eabe2b96b65707539855ec30971640a400004042d59b5f2082783f06c048161f00459daf907aa47229d3dd7c7775113624c8d03beae71bd9a511807a000078080220240b0f885e96c09f453e32cc70964, 0xbd0b2d6d398b50d6c0b0005feba206f715f47fdd648b1a279515f170a40000780800c0d4048161f0c6f566d7c83d152d81108409c1ee754c8870b77420f7c7c29218dbb59c8486e8620f40000f01002409ad74c1ab36b8a6, 0xd4f83cfdac807a0035382906a0000400f02210804813d5896d6bf45daf904530166363e01a83d6d4bfdd3b0010fdc574023e70bea068dac5b90da09154d1d2317e44eccce0dd08ac14a559dbc1cea990b70714c01eef7052, 0x10e10b9c03d053d140896e8f815bb70560000200300f02c9921d96e4399d42130010fce008c7c911a3bb69ee65c3c27d4b421d59c2b60f3f6b202b00000c03c042642dc058784b421c6a33a8115aed345823404c1580000f, 0x221994129cf11173ef9308c04dc350c80024069d0bc0000301642dc99bd19a1932074e85600003c03016023d1772075079c939303c00003c0301602210980087e700f4148566761d7b731be48a4a0882900003c0b300, 0x837d14698e0dd5917091d53bec7c1e00001e02008b3b85e10814e4104e969970160799780502c8849540d3640a8dbad881a00003c040060520459d83ccbc0b0052924301092d0160ac178c59fa3dc19114ca921c06aa601a, 0x1e5b90e6750859052d32e02c861ffcf7eda15023875078000078060840a720a5a65c05808b3b43006bb6c1507815372075e49c9b56b1b0f75f11d81a00003f20c1bcbc38321e45c2474c5cac6dd64cb8e9130a800007c1f, 0x186396bd8540000f0911fb83e778999e0dec11c0030010e0f79c03c00003c0301606a06997011e8a364941b7e852c41480001e0a40b0110859059725a04e06b3a96e078f041665e5afd177207b3f3d0b7116d04d6880d000, 0x3c036e45ae1502b4ab21e5353257cd5a2a18dda20340018f9fb4e6e880b00001e0182101102c0d720b2e0340a72f03c4b409c913fd05990d8fab322b9105c847884727b68540aca5258cb44c8044001a807215800107, 0xac00007808e8b3d9706e0dc20a40983ca055f0da14d2b88eb9d8a408e0005431bb440f00000f00db900801a952860838e58c21244702900003c08a57c8296841c1f65c085488160340a7221273adbd8108005662e4e4829, 0x7182345c856cbcc7f0902c58ce8a216624ab5e58887e8380840000fc8209d2d01110707d972575660842b65e63e0581627311b108d8ba2af398988ac70fd0701080001ecb808f45dc1b84148da11b3d9700472cd3e6be185, 0x40efa81eef66944602b00001f97939ba258cc47312c70fd0702f00001f97a0fe43c8b849c612358cc458feebee677dd16eddd598b8195e0fc9c20905600003c4803b1bfb000b03b00003c0888365d9052d02704390f22890, 0x44e0faa2c4429a686d482900107c1d85611b90c0b125dd444d8932340efa81eef66944602b0000761583205600003f2f02c65d906214f60bcc7dc6115c879104506400003c41c1f65c956bc8560bcc7dc6125dd444d89323, 0x9f26140d00083e2406f8dad8049ceb6f60780000780800c0442b2d704220d9764143014c1489038c37c6d6e417b54aa203c21e404a6a664c8d9392461184d6037bd156e84ec282900003c037455afb8370829a87543468a8, 0x2025353326420ed9392461d5a6d0610b56b1284378d91653e81480001e023a2ad725a614540aa6366833aa1c2ddd0ad700be8e3640e15c18204c37b896b042c1480001e0840888365c1596bf450520681e4f608eb80b35c3, 0x340581088365d80ae0c7a9040f80041f71990c92eea226c4991a077d40f77b34a2300f0006411a190c0b04622b9100b00001e0200301a4120840888383ecbb20ad7e8a0a46864308d9108a9271b5bdb720103ad54aa210f, 0xe668aed97176c9bad931a49faf803485c8e20680000f00c0200888304206904829cbc0280483b4040581e31f4e6e882f2c6cc40ad6393207c2a0da35b25b4828e2bc64ecc52ad44c0cd900b00001e0441483b078c7c2f02b, 0x15499f75b263493fdf00690c71d404800029dc2b602100003c0401610ec001e81f4e3e858fa73745b157fae881bdc57d34174e5b1526506fdb2324ec7cbcdab31098f440240532e1506d1adc2c425cc8642985111839eac5, 0x1e020ae16629a027a2b2e4742900500001e0200b2ff5d1037b8afa68221d803a76d4cbb2f00a013e87d103d63e9c40fa7374598b6296c130a932837ed919276381a5f99d45f1664baa2010f5ae770b115db26ddcf82cf17, 0x1db0281d80001e0200483f016cb814b646dc1059782900003c03008013b93a2ad765dc9ae56e266238c1480001003c0300965c534b315cb5c6e4050130350441080001e0200483fe8acb8de364468cbcb77423ebb880d000, 0x7b40f04783c00003de8aff5d1037b8afa682dab73ba765d9041dab7630cd2165d8d3ef55c2a9fb200f000087600b69e8aff5d1037b8afa6d5b9c5be41b0b73109acd8c1a7b2822b708a7b8be43c8a0edbf37f5b79b41d800, 0x220f10f38c8edce3172685a1a40b2b497a0f6adeb3f7a97601e00001e01804009e8ab5c0b2ff5d1037b8afa10ec0197011dc80403a83f016bf16a029034cb793068b949900eee265f2a67d1b95b42cae5f6d486a42dcb38, 0xc02004f455ae05974087600bfd970110420f00fac843d90f61ee40201d41f829035d203400bb61046e572622a9937132fa95ada7d1b968eb6859619ed504249bb4016000078095ae0597fae881bdc57d34110ec01d3b2e, 0xd20d25e85bd7b4f500b80001e02004f4502ccb80880b1540690f38cc5c9a1686902cad25e8021cea2f92e817753d697009c016001747715feca86702100003c0400b154027a2b2e07e06ad732f520873a1582dc40680000f, 0x163e18df455ae0597fae881bdc57d34110ec01d3b2e0239d45f1664bb2ce17f3b1c33ed700176f635ebe47609e36b168ef22a9a317dad670f52f70170000197fae881bdc57d34110ec01d3d4a04613dc6476c5d761342d0, 0xee221d803a75fe0440b8290429a31701d1700680b800c5ba41c662e5a0d25e80210420017477110ec01d3aff6f635c0d62dd20e31b962e05200206afa6829a31738c22a13e66e2fb50c896d3387657a00d00001e02004813, 0x603da9f0a5c30dbdddc06c7daf783045c0b40da44c95915259c702100090fb681dedcbfd7440dee2be9a0b6674eda9f9e41c879163b08be8dba3749218c41c5ad6f7b1f7600d2560340000a45a0340000b3016ccf7c5bae8, 0xe8ab5c0b2ff5d1037b8afa16ecb805b1b1f005f72010e49c991dd4c0921ed332641605b56a3c485f52a7d5cb2060acf776e0d006bb50214b8797a315de2f9137b22b3980a6dbb22016003b8573052000037715f4dab73b66, 0xed4e12a053473a0680000801e7b92181d7a2cba7d266202bfd7440dee2be9a08b7600c0720bc485e9bc0d76a7c29737b9e5e8cfb4aee44dec731c20c5f023cedb532c16743a7652914b280b8006633900800001e02003009, 0x644f573885b668e174f82100003c030087a3b916a4a9e8acbb714fa82240593a3b5afdc4dc9ee02e3e2bfa907b40698bb3292a05c003d15feba206f715f4d05b56e7602fcf20e06356dd69fd327aa06b22f4670b5040d000]
private def sub_c_0_12 : List Nat := [0x1f00869781a3560a70cc7603f7621050e7aaf50d205bb7af80458360c31702d017000019f7e6f0bf0dc3a7880b99b41b000b98f4443e41076b340fe9ec86e1014800eda075e8aff5d1037b8afa682e9f20b17664adf37dd8, 0x9f40afb72ff5d1037b8afa10ec03208177f1ce321e194ece1115e9ed41c5d8c1e5081ba14f81700003c04006eddb916a4a9e8acbb714fa82240593a3b5aebfd7440dee2be9a0887600e9db564103bdb40bd0d52030617bda, 0xc03c04641016025977453681ef7208e1fa2a16a4114c92a4083d14f605d1d81610ec01fc044e70a414ce43a1ae10f769ed41255c2bca7498740d00001e0180580965dd14da07bdc82387e8a85a9045324a9020f440b6e2, 0x1fa2a16a4114c92a4083d1dc53e815a3b5aed05b330174eda9f9e414f60680ef6d04390f22c76e8ce16ec6e8d41ba54f462b1e94deb4aeb7aa640d00000cf457d6e7ed4e11f0a5cd3da83a33b8794f7b0e8600e90dc10800, 0x6b00680000f00c0277200b150cbba29b40f6b507e8165feba206f715f590447411dc49927d4a9020f440bb380341018bb326679c74f31a709a7f22b8502e0000300f02ddc57d00b013b90472ff5d10340bb3865dd14da07b, 0x425cc86429815eb1533500a9a6141080001e0200580902fc90130c26c83f4da74565c06a178d99f40840d00001e0200580902fc90130c26c9b905432ee8a6d03dad41fa05937b52996d6109a2308008400008a1b6c4b9a13, 0xc5a3bf17dad7a8ce19fdee02e00007806013b9008675093ab48381000003c03008013b90058fd3682a3a2b2e0f6b500bb64e4809a5481a7a20401481000003d971bc184086d895c52083a8035830a88ac282900003cde2d7, 0x3bb8b86d2685a11db483d06936f5ed33f7a97600b800034c05b33df16e05d048a61704b46d0d002e0017477110ec01d3affb5205d342d0693a400b8005d1dc443b0074ebfdbd8d702eb40b281a0010357d341c5ce308a84f, 0x5d1037b8afa682dab738b710ec01b330174ecb81184f7191d80fe2ebb09a168690034794e970a7c2fdddc2be5e144a4812003400064b016ccf7db56e716fba3812a65e327ea08e60340017fae881bdc57d34174e0680b81d, 0xc5dce3b7115c5bd2317e445c6ce045e0abdc08ef41ff0a41c5a9c64bd5c340480001e02004810026cb96b80b6b7d145401102c05ca6a60730b2cb30321b28e87ea1c62c650118001da07c0f8003704200f80001e5351d2ff, 0x1201c050000100276b835d580240000f01001808e4165c059b52ff74ec0043f715d02df73afa81ad0404ad7e8a02c541b41fa04009b5b02e534649662b80293007b06406cb99b97303657f2cb03553255b7b1ae07c12d02, 0x721500fcab0460008094d9f207c0000a01e044058185c1d403ccf60360000500f5ae06800009ce805c0001101604c0780a02010b6e2830380580001001403f7201300002807a5b0220000480a01a0400000a01fd1405800, 0xb98404228290000280880802a0980c185636116e4b73488bfa7c95c02a0000400b014040030110302a9a23641880980000a5c00540a80001404405806026068879a85c1d404d55204a000080060260680b68e031b707a01b, 0x200281497a33a73f9e8260245b4243585529980aa6002a000050110160400d00833ac9d98dcb02498409000025e9c0900001002c088100140a77132766357c4452fe7a0a4000130100440580a0340602468e552ab80ab98, 0x60021fb8b105916938a90e30a098858b7834b1799cac9f35fd33292db8365d4b3b1fd869c6885c7d921cc82b00004c048177d487414de81f59ddd9a42ced1892082900005c04b0076a906313ed484b733b82900006804013, 0x31a106231b30a099f52e8ee221d802ff052122f7738552abb8ab1059169015a2f0df57e3095c065869c6885c7d921cc8260003b4190320006e1af83200003c058100260180d0080140440c02502adbb7ee84188c6d742ff, 0xba19c7e4b10640000501a026018080081ca43a55a666362a993ee2c0cd611182b0000180880a02602c080080300940ab6ee7da137e8c421c09872ee264ecc541d2f0cc0980001a02603c058100140180401104a055b76fd, 0x5fec0043b8cee2c41645a4dc42a9938e521d2ad333c3afe198c2c817a3035ba83236624e8152bceac5e58deb1f8e0399e52179924bd8dedec0d40001a0260280b80802002c04806dc42a993b1b1ca43a55a667874bd8bc65, 0xc65a799c3a3c679e183ba4d3e0c80000a00c04c0800801202c0b81a64fb8872bd17d4614870aa637206558664ccf0c15b750640d4d989369cd3e95b17be210f8ae400560000d01302003c0500902202c0b806010c6df52e8, 0x760000780a0200200880b034018048171cacb5331017d4dd58504264fb897fae881bdc57d57f786a41ff1eea5e6cc49d02a577c73acb106af5adeb38c32c886ee773caa37740360018fb203d506a000048177a2cc95b956, 0x8b19256403d00005c09806012dbc2121d9635283503e00004405aff5d1037b8afa16edaa8152b8f99d5910ddae41351583d0000200880b01205e7d8c15feba206f715f427cd9d02a56c886ee773caa377403c000d65ad617, 0x7a20601e9ee418a42c9a895bd644d983e07a0000981700c0280800801604407b8c69cd3c1abd61cadbd96a66689b8941842553a3ba830a64ebfd7440dee2be843b000313ed485bd671867143d5c7ee001e03d07d71cc82da, 0xb26a256f591366876b283d00004c0801101005c0500b012069f5375031b8ba8283085a395482b7180e180b4469cd3db78361f00ef245321260f6f883600004c0300f0140400401701604472b6f65a40771283085a3ba8327, 0x64ef457fae881abe85b887600da849debbe2f52d6b8007ac416403e52083ad4b6403c2f080a2b956134ac03d0000280880b02002193ee2aff72cdc83e00004c0501001002c0881700db8ba80e5506c2821327031c9156290, 0x1cac2993b8c7a2dab738b75d1dc580aff06c3bc1ed2f9f94c8c89ee0cd4fd061587a8f55cca993cb6b58821fa82e341db8506c0000500b012044078080200180981adc5d4072a83614061c6042d1caa415beaee20d877b75, 0x602e355869f748a7f3c677dd1021d19e53a5bdddc7812bbc5cc34b58b0f7b7b0a25900b4b86527e0e0029e5125ee8635c7ec1d92dc735910c87f5b4283dc0ec0000602602805810010045f5375031b8ba8283085a395482b, 0x5533d81583206d732c283be900f62c60a348f828206905d190010efb5ac41d6aacc36a659c6320a60ac0000f10ec01646c307a0000980a0120180b80f02202c08008506109e8a895bc063474f6ea0dab738b7ee221d80366, 0x602063a403d8b0c40d234e69fbd9f0504c2c0d40215d0d20b9d13d63cbbe63262ac7fba12e05372ca9a7ce1c3d028a2a03600004c0300803402c07811020029c63d17d4bfd7440dee2be843b00030397717505061098568e, 0x8fe255a91b78430988083b00002c0880f71ae317fae881bdc57d36adce2dc43b006cc0622c310c2c691a7ef67c00d4ae869050e74f2ef98c9ba017097e040141800500003c08817017a39c62ff5d1037b8afa16e21d80366, 0xc7dc55528ef0800000581101e04003013034c0043ac871ae317fae881bdc57d36adce2ddb36f67c0574920690507977cc42dd1c096483b69e0ff24399c7dc556a0ef29a3265583b000e01c165807e000058100140181ae17, 0x6d40614820e681425d4c832fc1e0519b68ae10c0000601403c0801a02772a0890f0820000500f03404c08808020dabb8bdee1ac0043ac871ad58b6b8cdceba17fb4f080f55ccdf0c90e001fdb2724a4284c1637810000771, 0x2604413038c34e31f53017f22dd74087600bfdb53f30300ac1496d090d5af768e06ce3402ac8076828d2050352f8420035e2aa9420ad40876c9c0648742e770b8050000200800b026044050173786192e61a719dc5b3301, 0x4cf441c61a718014879a85c066655f505061e67b10725030c72941045044149856375fcae20ea10ea44e9ee42688e7e5803660f295e76c338298e02b747214bf6a070a0140035d6c2d73b169a0560000480a01006807810, 0x40fbd88c40d1e281b6b8f79f3630c2991186a4020d7ca232acde0f470051612d258d71f43c0b90757bf0e17e5751009d0389d00a4007701d8098002ffee2ba17d40d6820880001a02603c0300a0200200880b01205c0c3ea, 0x620a22102c03e0a46495c9576c8839410a9a75c00f47851ac1c78c5680ae742460480012382b056003b0dfe0560000500f02201808008016068098170120600d81f8840b27b6e20620706cec3e90e353893283e128b4eea, 0x694c8d646c3e910340c30b049cdb47725e98072bc81c000028078060340440800801605c0980900a0882541f2d3ba903ef6230d2991ac8d87d2206b0b03706cc1a2c682f98992c940dbadf0026df20627b0d9dc407012356, 0x2e0141104a2d3ba9036eb83e81f7b11881af80136f9694c8e0dac8d87d213881cc340e07d02502b9ddb76843daecf7e824cec0a05145203800123824048003b0df70480000980f0140400880504412a0f969dd481f7b118, 0x4412a0f969dd481f7b118694c8c0c678cee5016d4eb20e4a02a02bdb83023e0290000247d3b3cee0980000902004c0282209507cb4eea40fbd88c34a6478681c0fa04a0573bb6ed08ecc1260ae700900000f02001809809, 0x5680c6759072500ae3e0c00620000b80a02004c0480b038091c660a04c0141104a8365a77518383e81f7b11881a8b1a0be626481b75818052ad018ceb20e4a02a02bdb83023e02900091c9e0310000280801301202c13005, 0xd97b2a03c05096131f2024000040050130160240e0247198281300504412a0d969dd460e0fa07dec46206a2c682f989934a6460a47a031cf19dca02da9d641c9402b8f83000e00002e040050130160241304a2d3ba9036eb, 0x160440b81a02605b4701888409e0d8230373d80f8d9dc51ad6360d0486bb0bf95c7789dcdb8fbe006c0001000c04c0d0390a92ac1200048e0801000009c450ae913e01bb7776f1806fb4100ec7f505c660248168a810000, 0x2e08c0b2a9d1c0607c0d96ecd4a109014cd214802403400ac000100140180401701204405816d1c0622102783608d54b4435c09a358f81b2dda10a667864001480001e05d6360dc2fe571de27736e3f160260000400500f, 0x5f5161ef367684b2016820265b0e2174804eae00da184880a415c6b58d8356c0318c20d90eee2b8ed59700050000180b80a02204004461cea875a85915200d80000901608c0b68e18091a3e031000040050060100240880b, 0x18091818d022519d65881b0000680981102002803008030365706e2062d58b6da2ceb185d4a2d0360000880b01e0180b81a0200200980a04605954e8e0300141141b83e128b4eea64681903982307baf7b118695ce00e0cc, 0x602fe45bb6a7e6014118f86a44a210b100ccc28879014ccb227dc81b48a40de416b52e42080aaa60e35c0652178ac1c43074577c42683be2a57505486f161400e0000100240880b0200280302302da380c01bea13d922036, 0x6c9e57fae881bdc57d087601ce0113017f2dab738b7caeb27746e9052a5f24390c322028175e51ac8b3b829000052230290000240500601e044080080160680d818ea005b474f64880d93caff5d1037b8afa10ec039c022, 0x61405b470189ec9100d887601ce1b56e716eba3b8affd6cc42bfac852169014bf7166ae1ee01496a20417b72884cb6d485320243a35c8590ce5c0a0000292bc0a00001003c0801101605c04a0e52006c0c75002da3a7b244, 0x9ec9101b01b028c6f922ac188914158410280000501001002c088097a2a400b68e0313d9222ff5d1037b8afa10ec039c0235520cae5d933dc19909a9928ae250f89f1f814c32c42f1a0ac000080220280780602002fa8023, 0x6d5b9c5bf716cc017470189ec9100e01420e30c7294182c104a88aa6367958857fdd057014f020280000301101604004016d1c0627b244ea008d850143722a9b24fbb52a400a00001602803011010043a80236140600b68e, 0x36ba17fb0010e05b9c771620b22d20d981adab738b76cc08f471071865042a2d4133058c295179fbacf29a4dd0f838105559310a1347f0ae1f635d3e3dc0705037d05200076c8e038000058100140440401603621d80738, 0xa224b37b14b4f39201900001403c0880b1b2dab738b710e08c0b68e03195d6481c8fe0aa210578d6281be81c0000680994d202dab7382302da380c3fbbe01f4ee44590a14c158000340280980f0220400400b031b897016d, 0x6d5b9c11e8e0646f00f3729f0404c8a18876071fb8b35712d40f0000260680500f00c0400400b0220241481b60021c0b738ee2063712e02dac416435616eba1b5023d1d5ed968411330593306679ee4015f0d038f78609a4, 0xa7c15dd746bf180e40000601ec0043ac86d5b9e5ae35c682cdc84105939201f83600005b4701803e0901200002da380c2185240901900001e0440981a01404004006052063712e02da06d742ff60021c0b738ee2c41645a4, 0x8d7e301d80002603c03010034028040110160257002405208c1930a031b88b681b5d0bfd8008702dce3b8b105916906cc0d6d5b9c5bbf3d1d2ad9690e378595b90ef6d60e01b38d57182e083f70a0e870ce57038154c8c42, 0x6d5b9c5b823d1d95c0e6e80cca7487036082dc80e00001402008810016027712e01b2bfd7440d02c21d80738044c05fcb6adce2ddf9823d1c061c6ab8c17041fb85074386714657038157741ee0cd1094ed3e21c15dd739a, 0x3c0981a020028040110120197002406407948029031b88b681b5d0bfd8008702dce3b8b10591691ab022602fe5b56e716ed98118392029989627907607059f0296b0214e01c00002808008dc405843b00e7008980bf9, 0x4f219980087590ba17fdb2e7008980bf96d5b9c5bf716cc0601cf0dcaeb277cbdedd09723f9a453a0ab7b3e006d10a18c26296f404887d0e583745f9014f1581b0000200180b68e046406409bc082dab738b30572d5a4839, 0x385145743b2584053cc813781041b38d570e0dfb850e1b95c2aef9dd09722143184ca743e8390e5a3229891f219280a000e381f01c800026068050090100400780b022018a2816d1c08e1d9019026f02096d520d585712c, 0x8840c02bc7f8d71f41d2ba7a2e15c26a003c0000ae840380000501a02603c0400902002c0880600a08c0b68e03006df9b6a5fec05b330010fdc5740b7045b9dfcf3881a0506cae0dc45b5ab3105916901481e5216c819024, 0x30f441c3a4d41951d1e1c6e4a71ca32d0822672401f056ef012000016045b56e716fdc443b006ccc040b01803cfdf812b8dd1023a43b807b1600f0000100400501101e02db56e716e36411816d1db5c7b818e1b95f7c86c, 0x7711fa2c02f5940f6211aee90091d0e0bc90215c02902b994ac62b071086029b0796b1aef8b8e20a0d412000c1c090120000160240b80a01e01808016d1c364118b77eec01b56e7166f7040c7e6cdc0a04022602fe7712e0, 0x7c02df73e5702801411816d1c0601402a00407d969bc2ca36c0f8000260280480f022040040060160680a01e5feba20681610ec039c36adce0885bf716ccc057001c071b88b68d968801411e8e030fdc59f027b9ba204081, 0x8840a036504002c5724382ca992dd20010000280481101e02c0b8145c00701c3d11b201411816d1c061b50b7dce0781265703f108180578ff1ada7b85c17a81d1e1cc1ae500f80001403c030105d0c0043f716d5c35ef1a4, 0xe70d7b76eee0491081c3d168801411aa9c1d85d5a3a4053951de6353fc2461282900091c14829001d86fe82900009c1406c0080900000a01203c0880b02fbd88c40d6bdbbb76ae00380e1e88d904605b470181731ac162c7, 0xc1d875ca82400003c0b0147d412a0f969dd481f7b118694c8f9c35eddbbb812005052b270b02ac698d5e782900004405816d1c062210233fc2461282a0000200481101605c0b68e030051f504a83e5a775207dec461a5323, 0x590c4f6182dc17d22211ae71a09c1346b03e0000480a01e0440581702c07c25169646faa0feea40fbd88c34ae7036418c1b028b800e0387a201411e8e030d79b3eedddcbe9390010491081602e8d741014b8d70982f503a4, 0x6bcd9f76eee5f4147778394e57be069fe7a08b187e9d6af5d0ae244750379a88240000280480f02202c0a2e00380e06c82302da380c01f83707c253ea2d3ba991a0640fbaf7b118695ce012132809be77704c7c03317d458, 0x40dbad91ae003eb50c2ee218641c4c82302da380c44284c09099404df213016be08b03301200001406809809020018040177d412a0f969dd481f7b118694c8c6c831836b800fad430a30c83ee2028d100282302caa747018, 0xd1c06013c6b0081b37ceeee1a130993e0570333a4458591b0c020000160440b0270945a591bea83fba903ef6230d2b9c206dd606002028ddaf81af0cc2651601300400004c0501001e02c08bea09507cb4eea40fbd88c34a, 0xded82b0b0282a54130de2a73eeb71f0240000286c81402d06e0f84a7d45a77532340c81cc1183dd7bd88c34ae700900206dddbbb8100517bc4c9390010020000581101efa82541f2d3ba903ef6230d29036eb64605011816, 0xdd1020409e57711fa431518b0b2b8ae19c518d01e8a1729d2305e4810aeedc03bc2b99481358c560c1ef8824000f31e5e8204c0000781101605843b00e70dab738b75d1dc5f9823d1c06386e57df2f792e47f10269164850, 0x6d5b9c5bb0004605b473f7166f704082f8fc098000090260280800b01e0440401a002bfd7440d02c21d807386d5b9c0a01e0442dfb8b66602b800fad430bb88619071320701c16d1b2d1002823d1c060368247ee2cf813dc, 0x4a057420150000280481002202c0d01302e0500282302da380c0d95c1b880e3d107007c838c35a8264c28017e6da9800b703db9c1244284c15c3ec6b04dc372bef94b921c1c88169ee16f7e0bd40e51d1e0d0020000780b, 0x5d1035b56e7699a834f9c060f4d412000016044040170020700a0157a205b470189ec911a22a903c1974fab27498380f800016044042ff5d103580016d1c06000cf6488051a22a960eac2e481e00002c0401141c2700e000, 0x771161ef02d03e0000400f0160280b8115feba206822602fe5b56e716fdc443b00028055e8816d1c06000cf6488d1011aa9e1b95c183dedd0691f002ea0807dba8248ff8387c3a4affa7f2a29760eac2f581f00002d2e2ff, 0x44d9980bd16ea1ac126a0d3e0957c022000024088170160e1e8ea0d3ee8d4f307cf187306c49bd628dca3808a9924f102500005c059c17491570761d72a0900000b02203db56e716fdc443b006ccc040b01803fc0b74408, 0x7a205b470180033d922005552fcdb530010fdc5740b78ec07e2106d00414c143e00a06915c458006b201101ed3f949d2380c1d87412002000e55e6651048001b577160021cd23dee1afec368538ec00cd4be1004bfd7440d, 0xdd706cc198200a08c13c6b0081b776eee0400a0363de4e543206d04672b2319e1bc2ce380f0040018af0e3b103c0000500802e0240880b0040040e016d1c0627b244028d11548f86ecf0c800030000200581101e05c0a015, 0x8840b235aaf56e01432866d73aeca2d0171284c008007a2add57d2fb93ae4028000260180b8080140400880b01e0040a34402da380c4f648807001003062f0f9231b8224051d8410945a591bea83fba903ef6230d2b9c206, 0xa956c5b7803000028048110160200b80174e06da2016553a380c0f81b2dda7b01c200911e180200005c0980a00c0440780b02002011816553a380c0146880067b24402af440e0020060c5e1b1be481051dc111ca43c80804, 0x8000040170200280880174e0081881b68800d073a90099d50eee2afc00c000110200200b80174e0081881b02af45a23a92599d50ea3e521609ac36f0080000401300c0440b80174e0081881b02af45a20189259d551289, 0xd1c0600a2e09f2adee4eb9d7740509a89e672480a00002e071e18140000280880b00c0400400174e06c0abd102cabda2023553a380c0e5dc4c9fa84f6038015852b70ca19b5cebb35051680b8942601400010014c6f92041, 0x4605b4746b55e014c290182241db7cabc466a0028000340440401002e04c0300174e0c40c005008050a68c92b92ae49107ceaa8aa50050000200b68e030050cca449f20500000a02e0440400174e06c0abd102cabda22a9, 0xc04c0480802002807aa9002e9c0db4402af4401031006c6f92004822c9d330050ca97ea55c743a0040000f02202c0b68e030005d380200a0b22101b02bae75d86b8520140000b01e0280801700c04c0d00174e06c0abd1, 0x5b57d41a544420928d10776b005000001c820140000300a00c0000a004044058085fcd60ae55f4445e9092e006e0140000f00c0680800b0220280131be4801208eaadc4cc487ca20060000080901c0080001600200400017, 0x100440480101600f9f36e9f89b06cae0dc504596985187404ae12c032301230583f2e300a816000024008620280540000f08590d9700701a0380661e303b91fc115154c6f1003383e4946feea226c4991a077d5bd88c34a, 0x91c6c01b00003e0d98122b9132180701bb916be74c832ac0c0df39c1094a4b1481275c2385d040600000f00eb5c06ee495603149066a8895c0c0000040440800802e00db712c752a433aa1db0405c0000201403c03010, 0x3dc01c00002016044080080020272198183e00db701666210487185e7c0540a0c352095c96510ef4300331cd00e01c0000f48c03885f3e00e0346118122b91321ee4019904b999603084031042b8406d8408c4fa9fa09007, 0x321044c85d0b0918c2b8c22b90c0ae44107dac454268481c80380000404000809006db80b33108205c2c38c06601c038000040140080901402c0881001000db7016662104c290be7c01c41f6b084f94e3cf61b2b80e2d24, 0x40400880b03402809806006dbb9f10b00ec6c7c004476397711a366357c440fb9f8e27999ee53051402926330074008000120140780a0216a5fc3e500a000080020100440480100a00c85f3e6dc01d09732531ccc1f12c, 0x82014000010102a802000002040043640060000580f00c0400500201004400a6641c5cc4e5cb5c001001b2d6dc086d8801000044050080160400100141c271700d96e6590b98c3282f0a4630f33a5e96280300000404808, 0x380900602c01001a5e0040000502000998802000014008030040480180000643c018000060180500f02001208803000004041b90020000280a021b880480000a0400432700e00001804]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11 ++ sub_c_0_12
private def subTree_s : CTree := (.leaf 11 11 2047 63 5292 100 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 486176 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

private lemma scoreFromPerm_eq_foldC (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) (acc : Nat),
      scoreFromPerm G σ acc xs = xs.foldl (fun a pr =>
        2 * a + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) acc
  | [], _ => rfl
  | _ :: xs, acc => scoreFromPerm_eq_foldC G σ xs _

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 486176 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 486176 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
