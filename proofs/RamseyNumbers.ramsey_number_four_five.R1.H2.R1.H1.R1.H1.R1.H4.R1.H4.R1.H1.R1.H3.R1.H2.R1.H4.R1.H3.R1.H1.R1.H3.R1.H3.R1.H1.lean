import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,6,1,4],[0,5,3,2,6,1,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 477984) = true := by decide
private def sub_pt_0 : List Nat := [0x100001031c0000031800000314000003, 0x140002030c0002031c00010318000103, 0x1400040318000303100003031c000203, 0x2906300019063000150630000d063, 0x4c0630002c0630005106300031063, 0xc01728b0c00f28b1005318b00064063, 0x1004738b1c03328b1401728b0c01b28b, 0x3541001407148b1402d48b1806938b, 0x3d81000041610000396100003d4100, 0x3dc1000041a1000039a10000418100, 0x49c2080059a2080049a20800596208, 0x45630800454308005a4208005a0208, 0x45e3080045c3080045a30800458308, 0x45a408004584080045640800460308, 0x45e4080049c4080045c4080049a408, 0x458508004565080045450800460408, 0x5a4508004605080045e5080045a508, 0x458608004566080059460800454608, 0x45c6080059a6080049a6080045a608, 0x454708005a4608004606080045e608, 0x596708004567080059470800494708, 0x45e7080045c7080045a70800458708, 0x456808005948080045480800460708, 0x45e8080045c8080045a80800458808, 0x594908004949080045490800460808, 0x458908005969080049690800456908, 0x5a4a08004609080045e9080045a908, 0x594710005a4c08005a4b08005aaa08, 0x5d6710005967100055671000496710, 0x59871000558710004d871000498710, 0x55a7100049a7100039a710005d8710, 0x59c7100049c710005da7100059a710, 0x5de7100059e7100055e7100049e710, 0x5e0710005a071000560710004a0710, 0x5e871000568710005e4710005a4710, 0x496810005d481000594810005aa710, 0x498810005d68100059681000556810, 0x39a810005d88100059881000558810, 0x5da8100059a8100055a8100049a810, 0x55e8100049e8100059c8100049c810, 0x560810004a0810005de8100059e810, 0x566810005e4810005a4810005a0810, 0x5aa810005e881000568810005e6810, 0x596910005569100049691000594910, 0x5989100055891000498910005d6910, 0x55a9100049a9100039a910005d8910, 0x49e9100049c910005da9100059a910, 0x4a0910005de9100059e9100055e910, 0x5a4910005e0910005a091000560910, 0x568910005e691000566910005e4910, 0x59ea100059aa10005aa910005e8910, 0x4dcb100049cb10005aaa10005a4a10, 0x4a0b10005dcb100059cb100055cb10, 0x5a4b10005e0b10005a0b1000560b10, 0x5aab10005e8b1000568b10005e4b10, 0x59ec100055ec10004dec100049ec10, 0x5a4c10005a0c10004a0c10005dec10, 0x59cd100049cd10005aac10005e4c10, 0x5a4d10005e0d10005a0d10004a0d10, 0x55ee100049ee10005aad10005e4d10, 0x5aae10005e4e10005a4e100059ee10, 0x5a5010005aaf10005e4f10005a4f10, 0x5e931000569310005ab010005e5010, 0x514618004946180045461800354618, 0x456618005d46180059461800554618, 0x5d8618005986180049861800458618, 0x45c6180059a6180049a6180045a618, 0x45e618005dc6180059c6180049c618, 0x5a4618005a0618004a061800460618, 0x5e66180056661800526618005e4618, 0x49481800454818005aa61800568618, 0x456818005d48180059481800554818, 0x45a818005988180049881800458818, 0x45c818005da8180059a8180049a818, 0x45e818005dc8180059c8180049c818, 0x566818005e4818005a081800460818, 0x454918005aa818005e881800568818, 0x594918005549180051491800494918, 0x4989180045891800456918005d4918, 0x49a9180045a918005d891800598918, 0x49c9180045c9180059a9180055a918, 0x4609180059e9180045e9180059c918, 0x5e4918005e0918005a0918004a0918, 0x5aa918005e8918005e691800566918, 0x55aa180051aa180049aa180045aa18, 0x55ea180045ea18005daa180059aa18, 0x568a18005a4a18005dea180059ea18, 0x5dcb180059cb180045cb18005aaa18, 0x45ec18005a0b18004a0b1800460b18, 0x5a4c18005a0c18004a0c1800460c18, 0x55cd180049cd180045cd18005e4c18, 0x5a0d18004a0d1800460d180059cd18, 0x55ee180049ee180045ee18005a4d18, 0x5e4e18005a4e18005dee180059ee18, 0x5e701800567018005aae18005e6e18, 0x49452000454520005e931800569318, 0x498520004585200045652000554520, 0x49c5200045c5200049a5200045a520, 0x4a0520004605200049e5200045e520, 0x56652000526520005e4520005a4520, 0x5aa520005e852000568520005e6520, 0x458720004567200049472000454720, 0x45c7200049a7200045a72000498720, 0x4a0720004607200045e7200049c720, 0x5687200056672000526720005e4720, 0x49492000454920005aa720005e8720, 0x45a920004989200045892000456920, 0x49c9200045c9200055a9200049a920, 0x4a0920004609200049e9200045e920, 0x56692000526920005e4920005a4920, 0x5aa920005e892000568920005e6920, 0x59aa200055aa200049aa200045aa20, 0x5dea200059ea200049ea200045ea20, 0x460b200045cb20005e4a20005a4a20, 0x4a0c2000460c200045ec2000566b20, 0x49cd200045cd20005e4c20005a4c20, 0x5e4d20005a4d20004a0d2000460d20, 0x55ee200049ee200045ee2000566d20, 0x5e5020005a5020005e4e20005a4e20, 0x49462800454628005e932000569320, 0x498628004586280045662800594628, 0x59a6280049a6280045a62800598628, 0x45e6280059c6280049c6280045c628, 0x5a4628005a0628004a062800460628, 0x5e66280056662800526628005e4628, 0x49482800454828005aa628005e8628, 0x456828005d48280059482800554828, 0x45a828005988280049882800458828, 0x49c8280045c8280059a8280049a828, 0x4608280049e8280045e8280059c828, 0x526828005e4828005a0828004a0828, 0x5e882800568828005e682800566828, 0x45ea280059aa280045aa28005aa828, 0x5a4a280059ea280055ea280049ea28, 0x460b280045cb28005aaa28005e4a28, 0x45ec28005e8b28005a4b28005a0b28, 0x4a0c2800460c280059ec280049ec28, 0x45cd28005e4c28005a4c28005a0c28, 0x5a4d28005a0d28004a0d2800460d28, 0x5a4e280059ee280049ee280045ee28, 0x5e5028005a5028005e4f28005e4e28, 0x49473000454730005e932800569328, 0x458730004567300059473000554730, 0x45a730005d87300059873000498730, 0x49c7300045c7300059a7300049a730, 0x4607300049e7300045e7300059c730, 0x5e673000526730005a0730004a0730, 0x45aa30005aa730005e873000568730, 0x49ea300045ea300059aa300049aa30, 0x5a4a30005dea300059ea300055ea30, 0x45cb30005aaa3000568a30005e4a30, 0x5e0b30005a0b3000560b3000460b30, 0x5dec300059ec300049ec300045ec30, 0x5a4c30005a0c30004a0c3000460c30, 0x59cd300049cd300045cd30005aac30, 0x5a4d30005a0d30004a0d3000460d30, 0x55ee300049ee300045ee30005aad30, 0x566f30005a4f30005a4e300059ee30, 0x5e933000569330005ab030005a5030, 0x45ea380059aa380049aa380045aa38, 0x45cb38005aaa380059ea380049ea38, 0x4a0b3800460b38005dcb380059cb38, 0x5aab3800568b3800566b38005a0b38, 0x460c380059ec380049ec380045ec38, 0x5e0c38005a0c3800560c38004a0c38, 0x59cd380049cd380045cd38005aac38, 0x45ee38005a0d38004a0d3800460d38, 0x45aa40005e9338005693380049ee38, 0x45ea400059aa400055aa400049aa40, 0x5aaa40005e8a400059ea400049ea40, 0x59cb400055cb40004dcb400045cb40, 0x566b40005e0b40005a0b4000460b40, 0x59ec400049ec400045ec40005aab40, 0x5e4c40005a0c40004a0c4000460c40, 0x49cd400045cd40005aac40005e6c40, 0x560d40004a0d4000460d400059cd40, 0x49ee400045ee40005e4d40005a0d40, 0x49aa480045aa48005e934000569340, 0x49ea480045ea480059aa480051aa48, 0x5aaa48005e4a480059ea480051ea48, 0x460b48005dcb480059cb480045cb48, 0x566b48005e0b48005a0b48004e0b48, 0x49ec480045ec48005e8b4800568b48, 0x460c48005dec480059ec480055ec48, 0x5a4c48005a0c4800560c48004a0c48, 0x460d480059cd480049cd480045cd48, 0x49ee480045ee48005a0d48004a0d48, 0x569348005e5048005aaf480059ee48, 0x568d50005e4d50005a4d50005e9348, 0x5e4f50005a4f50005aad50005e8d50, 0x569350005aaf50005e8f5000568f50, 0x5e6e58005e4e58005a4e58005e9350, 0x5a5058005aae58005e8e5800568e58, 0x569358005ab058005e705800567058, 0x566f6000526f60005a4f60005e9358, 0x5aaf60005e8f6000568f60005e6f60, 0x5e706000567060005e5060005a5060, 0x5a4e68005e936000569360005ab060, 0x5e6e6800566e6800526e68005e4e68, 0x5e706800567068005e5068005a5068, 0x5a4f70005e936800569368005ab068, 0x5e8f70005e6f7000566f70005e4f70, 0x569378005e937000569370005aaf70, 0x9906201005e938000569380005e9378, 0x99462010b9062010a9062010a106201, 0xa1882010b9462010a9462010a146201, 0xa4a220109ca22010b9882010a988201, 0xbd622010b5222010b4e22010aca2201, 0xbd483010b5083010b4c83010bda2201, 0xa1ca301099ca301091ca3010bd88301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010b50a3010b4ca3010ac8a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x9a0c4010bd8e3010bd4e3010b50e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010b50c4010b4cc401, 0xbd904010bd504010b5104010b4d0401, 0xaa4e5010a24e50109a4e5010924e501, 0xb4ce5010ac8e5010ba4e5010b24e501, 0xa49250109c925010bd8e5010bd4e501, 0xbd925010bd525010b5125010ac92501, 0xaa506010a25060109a5060109250601, 0xac9060109c906010ba506010b250601, 0xbd906010bd506010b5106010b4d0601, 0xb4d26010ac926010a49260109c92601, 0x92507010bd926010bd526010b512601, 0xba507010b2507010aa5070109a50701, 0xbd507010b4d07010ac9070109c90701, 0xac927010a49270109c927010bd90701, 0xbd927010bd527010b5127010b4d2701, 0xb4d28010ac928010a49280109c92801, 0x6106209059062090bd928010b512801, 0x8106209079062090710620906906209, 0x7146209069462090614620905946209, 0x7306209072862090628620908146209, 0x6188209059882090518820908386209, 0x8188209079882090718820906988209, 0x8288209072882090628820905a88209, 0x6b0a2090828a2090728a209083c8209, 0x828c2090728c2090628c2090730a209, 0x839420908b1420907314209062d4209, 0x8b5820906b1620908c1420908b94209, 0x728830905a8830908c1e20908bda209, 0x7ac830906ac8309062c830908288309, 0x838830907b483090730830906b08309, 0x51ca3090b3c8309083c83090b388309, 0x71ca309069ca309061ca309059ca309, 0x728a30905a8a309081ca309079ca309, 0x7aca30906aca309062ca3090828a309, 0x838a30907b4a3090730a30906b0a309, 0x940a309083ca3090b38a3090938a309, 0x6ace309062ce3090728e30905a8e309, 0x930e3090730e30906b0e30907ace309, 0x940e309083ce3090b38e3090838e309, 0x6b163090839430907314309062d4309, 0x520c4090b41e309093d630907b56309, 0x720c40906a0c4090620c40905a0c409, 0x628c40905a8c4090820c40907a0c409, 0x6acc409062cc4090828c4090728c409, 0x7b4c4090730c40906b0c40907acc409, 0x5a90409083cc4090838c4090b34c409, 0x6ad0409062d04090729040906290409, 0x839040907b504090731040907ad0409, 0x62d44090b3d0409083d04090b390409, 0x7b5640906b164090839440907314409, 0x5a4e5090524e5090b41e4090b41c409, 0x7a4e5090724e50906a4e5090624e509, 0x728e50905a8e5090924e5090824e509, 0x838e5090b34e5090b2ce50906ace509, 0x729250905a92509093ce509083ce509, 0x7ad250906ad2509062d250908292509, 0x935250907b52509073125090b2d2509, 0x93d2509083d25090939250908392509, 0x6b165090839450907314509062d4509, 0xb41e5090941e5090b3da50907b56509, 0x6a506090625060905a5060905250609, 0x5a906090825060907a5060907250609, 0x93d06090839060907ad060906ad0609, 0x7ad260906ad2609062d260907292609, 0x7b52609073126090b2d2609092d2609, 0x93d2609083d2609083926090b352609, 0x7b5660906b166090839460907314609, 0x941e6090b41c6090b3da609093d6609, 0x725070906a507090625070905a50709, 0x5a907090b2507090825070907a50709, 0x6ad0709062d07090729070906290709, 0x731070906b107090b2d070907ad0709, 0x8292709083d07090839070907b50709, 0xb412709083d27090b39270908392709, 0x6b167090839470907314709062d4709, 0x93928090839280906ad280907b56709, 0x839480907314809094128090b392809, 0xac9c8090935680907b5680906b16809, 0x6b169090839490907314909062d4909, 0x82883110628831105a8831107b56909, 0x6b0831107ac831106ac8311062c8311, 0x83c83110838831107b4831107308311, 0x62ca3110828a3110628a31105a8a311, 0x730a31106b0a31107aca31106aca311, 0xac14311062d4311083ca31107b4a311, 0x5a8c4110bb583110bbd631106b16311, 0x62cc4110828c4110728c4110628c411, 0x730c41106b0c41107acc41106acc411, 0x62d4411083cc4110838c41107b4c411, 0x83944110ab1441109b1441107314411, 0xabda4110ab9841107b5641106b16411, 0xbad45110aad451109ad4511062d4511, 0x83945110ab1451109b1451107314511, 0xbad4611062d46110bb585110bbd6511, 0x6b16611083946110ab1461107314611, 0xaad4419062d44190ab586110a358611, 0x7b5641906b164190839441907314419, 0xb3984190b3584190b3d64190abd6419, 0xbd9a4190b4da4190b3da4190bb98419, 0x628e51905a8e5190bd9e4190b41e419, 0x62ce5190928e5190828e5190728e519, 0x730e51906b0e51907ace51906ace519, 0x83ce5190838e5190934e51907b4e519, 0x92d4519062d45190940e5190b3ce519, 0x9394519083945190931451907314519, 0x931651906b165190b41451909414519, 0x93d65190b3565190935651907b56519, 0x941e519093da5190b3985190b3d6519, 0xb2d4719092d4719062d47190b41e519, 0x6b16719093947190839471907314719, 0x93d671907b567190ab1671909316719, 0xb398719093987190b3587190b3d6719, 0xbd9a7190bbda7190b3da7190bb98719, 0x5a906210b41e7190941e7190b41c719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0xb410621083d06210839062107b50621, 0x8394621073146210b2d4621062d4621, 0xb31662106b166210b4146210b394621, 0xabda6210b3986210b3d662107b56621, 0x62d48210b41e6210b41c6210b3da621, 0xb39482108394821073148210b2d4821, 0xb3d68210b35682107b5682106b16821, 0xb3da8210b3988210bb588210b358821, 0x629272905a927290b41e8210b41c821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0x62d4729083d27290939272908392729, 0x8394729073147290bad472909ad4729, 0xb3567290935672907b5672906b16729, 0x92d4929062d49290b41c7290ab98729, 0x939492908394929073149290b2d4929, 0xa3169290931692906b169290b394929, 0x93d69290935692907b569290ab16929, 0xbb589290b3589290ab589290b3d6929, 0xb41c9290941c9290b3da9290b398929, 0x629283105a928310b41e9290941e929, 0x6ad2831062d28310829283107292831, 0x731283106b128310bad283107ad2831, 0x93928310839283107b5283109312831, 0x839483107314831062d4831083d2831, 0x935683107b568310931683106b16831, 0xb3da8310bd96831093d68310b356831, 0x62d49310ac9e8310b41c8310bd5a831, 0x93949310839493107314931092d4931, 0x931693106b169310bb949310b394931, 0xb3d6931093d69310935693107b56931, 0xabda931093989310bb589310b358931, 0xb41c9310941c9310bbda9310b3da931, 0x5a928390ac9e9310b41e9310941e931, 0x6ad2839062d28390829283907292839, 0x6b128390aad2839092d283907ad2839, 0xbb528390b35283907b5283907312839, 0x9412839083d28390b39283908392839, 0x839483907314839062d48390bc12839, 0x7b5683906b168390b39483909394839, 0xb3d6839093d68390b35683909356839, 0xbb588390b3588390ab588390bd96839, 0xb3988390ab988390a39883909398839, 0x941e8390b41c8390941c8390b3da839, 0x92d4939062d49390bda08390b41e839, 0x8394939073149390bad49390aad4939, 0x7b569390931693906b1693909394939, 0xb3da9390abda9390ac9893909398939, 0xb41c9390941c9390bd9a9390ac9a939, 0x8394941073149410b41e9390941e939, 0xb3569410935694107b5694106b16941, 0x93989410bb589410b3589410ab58941, 0xac9c9410ac1c9410941c9410b398941, 0xac9e9410b41e9410941e9410b51c941, 0x5908200049082000410820aca0941, 0x4a102000421020006908200061082, 0x5c1020006a102000621020005a102, 0x4ba020006b2020006320200043202, 0x4bb020006ba020005ba0200053a02, 0x5c3020006bb020005bb0200053b02, 0x64b820005c382000543820004c382, 0x5990a0004190a0006db8200065382, 0x5c10a0005410a0006990a0006190a, 0x6298a0005a98a0004298a0006e10a, 0x5c18a0005418a0004c18a0006a98a, 0x4c28a0006e18a0006d98a0006498a, 0x6e28a0006da8a0005c28a0005428a, 0x649920005c1920006b9920005b992, 0x542120006e1920006d99200065192, 0x543920004c3920006e21200065212, 0x6db920006539200064b920005c392, 0x6da9a0006529a00064a9a0006e392, 0x5c39a0005439a0004c39a0006e29a, 0x6e39a0006db9a0006539a00064b9a, 0x5c3a2000543a20004c3a20006e322, 0x6e3a20006dba2000653a200064ba2, 0x543aa0004c3aa0006e32a0005c32a, 0x4c3b20006dbaa000653aa00064baa, 0x653b200064bb20005c3b2000543b2, 0xc000000040006e3b20006dbb2, 0x540000003c0000003400000024, 0x9c000000840000006c00000064, 0xec000000d4000000c4000000b4, 0x10240000101400000ffc000000f4, 0x106400001054000010440000102c, 0x10ac00001094000010840000107c, 0x121c0000121400001104000010b4, 0x123c000012340000122c00001224, 0x125c000012540000124c00001244, 0x1324000012740000126c00001264, 0x13440000133c000013340000132c, 0x13740000136c0000135c0000134c, 0x31d000000ee0000015d00001384, 0x46d000001d5000003fd0000023d]
private def sub_c_0_0 : List Nat := [0x644c8f29659cacc632a000cf8ca991b226319732d32bca40032be58654ca80064fca1944006a4cf5940006a4cf793c0061ec3f8780061dc3ebf30f800646bc99164e00193b27e50644c88002f2d28bc800651ca595191b23, 0xcd99b00018232e6a6a7e7b0019af516a43526a40066bd41a90cb9970019af50ea43046080066bd40654ca800cd7a84bf97f0019af511a734e0034f66bcd60032c67acb00034fb3e67e3f33d000d3ed072c000cf99532b800, 0xb3fa9c006a2d48b5353000d45a9168a5d001a7b368fe1fc00336ea44ba8ec006a0d3da9336ea1476410f14eb3c400336ea44b8970006a1cdba90f16a50019b7506a44779b8006a1cd99bb36800d3d9af3666dcd80034f66b, 0x1a7b3791b236003366a0ce39bc006a1cdb9b33866c001a8736e6ccdf9b00069ed45a909d13a00086d0e6a9d540012eea6ad7aa4006a1d488710e000d43a910da1b00194327e57cdda952e1e247753c7f6a7d500012eea6, 0xce280ea8d6bce199ecfe68001a87369edcce00350e6f40680c00664ccac8d9131dccc00333e68cd4cbf32800cc99973332ecc80033e25dce3aaf56529d5a00337abbd5800337ea4553aac005b5b039c338800cdba8121e70, 0xd40660cc00020a78e7deae001a87369e33c60034f66d20a414006a6cd579356800ccda9b356544baa12f2654001a8352284508003506a450f9a80067bca193ea793a9d63f88dead646c8b33668ca59672b318ca40035325d, 0x411ac40069ecde4b496800cdfa9156aad000a1357dc8afe4a1018fe9dbac00069ecde4a094000509aaee46af00194b3de50c9e4eb2a67ccfa9754267eaa280eda91bd5b9fc0aeaea6e660d55e3bc600335ea23546a80066b, 0x30f4bb58000cd7a84c398700050cd7cedd6a80e976b6001a87369e9d6a00335ea235e6bc0069ed4450ca1800cd7a84c5eb400154a77148d660034f6a22905200012dd633bb59000cd5ac15692dd635fe770fed6000350e6f, 0x32b5435d000cd7a84c19830019fc0aeb900194327e5732a5fcd3ea8d5578f5b9bdd70003359bd37a003336a8ca994327e57a9e4ea758fe2379a35b800ccd94327e57ca9ac32a000cd4a135811bd65acf33eb4d6d5475aa03, 0xcfe0575d53720a78d1e6bb9d84807f11baff9f00069ecdfa9090120000417574df2a3aec0069e2a25440066dd408f11e000d3d9bc92124001a8737a0040000337aa054000350e6fd487f0fe00034e660c19aad75ae80017f, 0x43994af1eb0d780032864fcafaf6da6b0d7a0032864fcaf78d2eea64375af5e8004004932864fcaf9f73f1a72fe6573de7ccfe86c0aebaa6e414f1a3c9e757d4b6bc001a814b29600069cbf995bc79ef2864fccd9f33ee7e, 0x21200336a6a4d40032864fcae654bf9a7d71998dee7dcfdae75d6bdbc7af8f10fed700032864fcae9749d67bbc7aed2e1e2b3c5449dcdfd7c0034f6a22764ec001bdd4a7f35e6bd00194327e5734e5fccae7ba52a835e6bd, 0x32a5fcd3eb8d7a943336b7d55ae00066d4a0940006b8ca193f2b9952fe69f5eebed55adf5e8004d49b753ebe0019b536a6d001ae32864fcae9749d1a72fe6573de6637b9f535109cfdae75d4df20a4eecf6bd001a7b36909, 0x4e400337aa4548003359c138200323647c8c00324e4762f91c001a72fe6573deba67b4dc829e39d9afc006a0520cf40066dd409219e0006763b076000d3eced9e33d1f6cec001bd380c8ce0000cdda96a7ebd00194327e57, 0x6799132864fcae86cfe67b382a929ca464e494edcaebaa367cce148a5d3fc946450019af5019c338003512eb5d600336ea048c9180066bd4067f22000d46734e680067639072000c8791722316c8600336a534a600336a72, 0xa1b2f843ec200196324de0710d955fec0c2233e5f087d82de531907a1bb080013d5bd4376080067633c67800d466376000067622724800d3da90af647001a87369ec3d80034f66d2204400066634e5fcca91bca99490e6b3, 0xcb187b2864fcaf3fca1d5133967f23ddfa1db09c59b527ab7a8ccf91b1b02cede0ad89888307fa192f842d0c000cec42885000cec3f87f000cec6c0d8001a8cda9b500196324ec25c8b856e13c6f38468c50c4c641c67ec0, 0x682a571c0d9d91921322dfb0c9900033b14fb200067a1b03671c638000cec6c8d9001a7da0341d8ed040033b112235ca6c700196324a3dba16746c6c6000a4d71b8bd8a0015fec3d8800148ae1711b0c0038b6f28fb61000, 0x665a5400586d2d8732eafbc7000343e95b0c0030f650c9f95e7f943ad8d94b5a91a02b7c00646d846d6dce43d89b156f6114c9b18b5ec09de99000658b7390f232de36b437635e01b1741320ca37854199264000e2323394, 0x36b90cf237544cd2ae86954c6c29ca63852421b246ca44e3676436eb2e8fc43000cb03634bec236b9276334a6158e34add1d94354430a4b762900069f681b2800658c92363648d9d91746e880067622b64800cb0328de150, 0x19632323e1b1a5c67b2257e5ad91b18d846d73312dc863b3650d9d9165d493537286f0a850d17cc2977638990b01c823f1118eb2ab191100032c646c863914a9a6c72cca6396c5240032c0cad8e354006581b1a5f236c2, 0x39a44129e50c9f95d391ecd66cf322322a1821843000cb187b2864fcaf99896cff287544ce67b02644323ce0d66cf139253b3f951235b9c867b323644645b08daa64ad4b7d131e4b40dd6ceabf19f2f8520861aa30844086, 0x34f99b2a6523f886d0e088b689775356b1100032c61e34e5fccae7bca9948fe529ccc8732864fcae86d913231d92e48deb3546cf35fe46026705525394e494f218e439b2ef53e4510c2200061eca804d235b9ccc4b723643, 0x1a7b37921242000829e34793c14e0005080540a0d9208a5932292001a9337aa957773132000cdeb0c82000d40a706c800d3d9b7521041480030f650c9f95cca97f34e2235e1fcca578f3e6b01100030f650c9f95cca97f, 0xd6e7f32864fcae86d0e6a9b699ed54813382a92a32a900069cbf995d6e7f33367bd74a4aa2aa90019bd5aa9200187b2864fcae69cbf995cf6223370a4d4a78aa78fe23697734671ccc80f56151aa2a494e6baa5737c90888, 0x43886f546543f9aa6da11bad65227fe47aa39c191323580e2dbce494e0bbaf05a019eb00002e15b84f308d1819ebb80056b36ab8f60ec0ad8d943fac0001a78b9172000cf55addf576003512e056a000d39952ff99b54654, 0x32badd0e6a8ca87f32864fcae86f54db4237acd9e5513399133856b2913fc9452e55391d913231d99ef23013c86705520d92e47347252ab73382629ec10d6725e2c0a1db130896b19e1fe878860019630f650c9f95f336b7, 0x2ca0032864fcaea906caebb72b000069ed48584b0800ccd878d397f32badd0e6a8ca87f32864fcae86f54db4237acd9e6446467004467baa35af3819c2913fc9452e552a8d5d81310c70552253a5421800658c3d998d397f, 0x480fe4dfd5c4eece4c700194327e57afe480fe6ab9bfaec90d8f5dc00350e6d3cc7980066dd4090120000c3d94327e5732a5fcd3e66d519535b9fc43687354db4237acc431439db3fcb0ac0026cf4b2d0e10c0034f165, 0x9fd91400658522acdc45bb164e2e504a6ba232ef1800526a2712dd1000cec590b2000cec625bb000cec7c0f8000cec7a8f5001a8972d97001a8ced9db0019832fcc8990003316619914300032c65b98e64000d439bcfe9fd, 0xc858a57faff000acf30e23d94a2067ded98d984006581dd8ec59877bdb7b4006581e5b20798b5c85984000b50f2e305a8006763cc798006763c879000526b79c5e600012e2508cfcbe0030f650c9f95f23cfdc1781917162, 0x17633db2cc645c32eb9625cc128c0033b1762ec006583b63e30f650c9f95e6fe479fa61d0dcf31eb78f05e06c8ac91443042c597eb94fecc0bb360625710c7730cbe4dede57fe29d957b46aca269451f21000d902d714800, 0xc4abfd8ee6045db02b92ec295925c42b3c53b29a08b3c778417b660000e2da514a29400279cfe9ec1d7300006761d43a800cb02d03c38bc840032c0f53b63e30f650c9f95e6fe479fa61d0dcf3bc790b05e0694729d44304, 0x1ce39c00658c3d94327e57cf737f23cfd43753f58664ccb28ea94eecc181959ae17115a324ec029528c0061eca193f2ba84c8f3ccb1660c1744c388759719800033b0e21c40065860987b2864fcaf3f4c3a1b9e6c932fe42, 0x36b7dd8207197531a5c6420eb89705b245fe91d4451248e0032c31d9e61d4dae49c3d94327e57c8f3f50d962c8b3fab923369451f4acf548edd714eca1dd8ec4a87771491c00606d06acc3ae84bef28250e851cf7dc0033b, 0xb76de6fc26f97c2ef05d13bc658a890bb001961820f5c3d94327e579bf91db2b88466acd04a07c174bab9324cbf90b12aff63a9bf14b79d957b46aca269451d03800cb03d6a361eca193f2ba849bf91e7e9879e751724b8b, 0xc9f95f3ee7ecf64266fe479fa86ea7eb0cff322a350cd01a0732e643b6942ce5453cc9013559794691c5de06622acdc45bb164e2e5c4a094c1cc65e251760032c5461f187b2864fcaea126fe479fa61d0da039e751582207, 0x1ea76c7c61eca193f2ba84cf737f23cfd30e81f05e0664997d82642c4abfd8e8b5d9491c651b57281df1de105ec81c00658716de537cbe19f3187708dc762cc4ab8a48e0004b8b516a00159de371179170a070019630f650, 0x32b9ed7711b54131ea29fd24337e79e474793f6ce21ba9ea1358665cc99fe861c3a8ca9a640bb40f925c59b52c581ab4291d817928914a1760032c649c3d94327e5750991f3da880e3792894b82c45283acfed8058800658, 0x1a8974162001550fe57fb70a80a5000c3c700440864a04272864fcae9a8d397f32b9ef5d0bb2749766f9052776785d800c3c654bf9a71779bb52d4f1760032c61ed7421b2864fcaf9f73f1c0110940f31094809a8d397f, 0xcf67055252a48c7b0884f536a00359b3d57777eb593b28743a7f961176000dee50c9f95cca97f34faf0fe652cf9ac044000c3d94327e5732a5fcd39c011021b3ea403cc9433f0bbd73aa35f6b0a9e5290da1cb2e58ab5886, 0x24f87329b2124e001916c8416b0923b74c744f89f000d46ccd9b98e48e0019136473c70cea63a6a04f903800d46638ea000d46750e180027ab8d6f4e927a0032c56bc22c755fae1ad9631c41f0c93b05b49c000069cbf995, 0xd6e8710d91bad65227fe47aa2670099104a69c952646d66cf3221fc6459ed319079d35218eae3c22e2cb5e4910f40687ca797c8790393e71049d440f311edd307da23a8421a288f000cec62a880019619132363bb29238ce, 0xcb143dc40d8d2f521852dec70e2f646ca68230460800d466ac938006763506a000c3d94327e57c8e5ac6787fa1e42000658c3dadcfe67b026a9295643c8c39191b221d99525ccd811e3cc00658646a8dade1eca193f2be66, 0x26a933dd2a48d6e575d51339acf2233c4e55aca44ff2514bb239103d990f230e464577e871c02d6c609eb8bc9343c799081b12fb4bd4810e35185263c712f0938c16c8e78d5e48c74b898cb41caa30c61800d46738d5800, 0xaa26732233c3f99ed5252a4e44a297643d89844b5b2354791c886461c99509e8f3717b08846499792fa879271b03074bd486c8c28d5e38c90b894ab941e60032c323c3daf72a6b73f96d151b5bca193f2ba1bccc8708d8bb, 0x190d911c33578e8e1800cb1844b5e1eca193f2be4733990f230e49b04225f4bc33249e878c11b0d934bd48356c296f648c70e2d71295728738006a33326640065864599b0f6b743994327e5743646c09aebad65227feb3, 0x26a933dd2a48d6e575d51339acf2233c4e55aca44ff2514bb23a53c87918723221d9b130896ba023cce72634d08fb615485c9675ba8d843d2e64e9c3308d9103ec8416b0a6936e47e3cc0033b6b8ce853a07001a8cc2184, 0x17604d5267b3834a9235cc546d6edcaebad65227fe4722094cf6643c8c39359b2236a30c79d6ab3879531a6847db0a7cd48b7641d6fd9d3083624e9b500196061b23c3daf72a6b73f96d151b5bca193f2ba1bccc8708d8bb, 0x48d6e575d51339acf2233c4e55aca44ff2514bb239104a790f233236443b0435cc546d6cdad1718681ece1ced886d4006584d1b0addadf6ea80503800cb021b0f1a72fe6575e8886479535b9fcb6994327e57ccc86d0e11b, 0x52a003519b636c00097ec8584ae259a95000d967793c47e0032c2075474a6c219b35ae2105800d466b4d6800d4666ccd80067629903800cb187b2864fcae5fcd3995d7a2235ba1bccd9510e1fcb6846c5d8135499ece0d2a, 0xcae6709452ec8f6e6da11bcf6a8f6261139ca5e7029530d2b55c5e0576b72e7a9500187ada11ba1f7809393ca512acff2bb0019606c0cfa91354662b8001a8cc3186001961b2cef47e49eddadca512f067dcf52ad91cf1b6, 0xb0866cd6de071081dadec5d8498c9ed489d2360a14b152a0032c61eca193f2b99c2514badce43c8c392da11b1d9af73dcd852b4a6c25913366b5b2de071061903ab6c227395c4ad39c0032c6bd1d990f230e49b187b2864f, 0xd6e86f336bdca8870fe5b42362ec09aa4cf74a9235b95d7544ce6b3c88cf13956b2913fc9452ec8e441299ecc87918723236443b0e7295547b11adec2c2298d342e427aa5ea459d6ead946c2019623cc79800cb14a876529, 0x30d2b55c50fbc04f060800cb0c8d910ecc87918724d80276d30f2a4a54441235b9ccc5209eb8bc9394327e574e446e94d84b226b6f038856c48b088cf97d2f0609c36c83040035b71698c83a9b9d273800658c3d94327e57, 0x52e361b2c9d30830400658cf7af591b22c3dadcfe654b6882dade50c9f95d0de6643846c5d8135494a9235b95d7544ce6b3c88cf13956b2913fc9452ec8e441299ecc87918720ec1e74389eb8b39d9266c23f18230ce04e0, 0x2c55ac61800cb1878d397f32baf443650c9f95f3d888646c8b336b7ca87f10da1cb6846c5de4602790c721c15494a9231ec4e494c885b95d7546b59489ff91cdaa0b6b6306b559cbbe79531a68d848fa7cd48b7641ed059d, 0x94c25b1287763a1dc0065860951d8e895957298658950019083b8950001dc590940eae203b8006762504a00099143305b245fe2d7650f3166255c50770ee0031de105ec3cc002503cc9032864fcafaa35854f29486d0e597, 0x1d44a3881e60032c61eca193f2b91b9fa86ea7a8430f6733dd9fbc8255820b562382f2f896c842d400538c4a9bc5a800cb18788de065222550388e71129859095001961ada79495675c5dbb12a0032c61e236c104a88e, 0x31462800658c0cc470f650c9f95c8de7b9bf91e7ea1ba9ea10c3a03b395147a8f816ab86b459d1e72ae534b811c32dadd479c67c13ca770e658db4d12d86a44912b6bcb6169722e28e52a570b5001a8cc614a000a9af1922, 0xa8a7f490cf34796703be0616b65c4a8b21e61dc00658c0cc470f650c9f95c8de7b9bf91e7ea1ba9ea10c3a03b395147a8f895729a5c08e19751e718732c6e2e895bb12aa449156871151afb2b631451e974ae294254006a3, 0x7176eed059d52e361b2a1e9f242c83cb116a0030f650c9f95f3ee7e37a218ca97f34e900849e6187ae75d0771482543b800cdda967889500187b2864fcaf9f73f0c3cff322866b9cc9995281e62129013567b5dc46d504c7, 0xc8c39359b3cc88c8d910ec6b69c131d4816b7328b90b9d2c770896ba0232eefd0e5c623dc5e4910f43e524be1b087877cc524edd49f3643579218aa69cbae0d6e88f000cec778ef001b151f56a69479465800cb09c076242, 0x644c8c4308f40ea8c472a9b9929ccd8a57116ec5ae116314f931a429d2da4839e594c23c0033b1802d400658c3d94327e57ccdadd0e21bd7b950fe5b42362ec09aa4cf74a9235b95d75aca44ffc8f544ce1104a69c8f6643, 0xc8c3919132340ea8c472a9b9934e53cd5336e205aadcc2373c678c00019630f650c9f95cbf9a732a3043beb743799b5ee544387f2da11b17604d5267b3834a9235b95d7544ce6b3c88cf13956b2913fc9452e22190f230e4, 0xcb1925ca38349e488006586b76ed6f2e327b676a44e91b042e588cb0019630f0c10ee69cbf995ca193f2be66d7b9535ba1b4387f2da11b17604f3d9c15494a92988fb3891adcaebaa267359e446789cab59489fe4a297643, 0x716cf139128a5cbadbada0b3aafc9292227c51f0e65d5ecb771c92500196191b5b21792733148c87918722e2c918e57b2716438367496c6a6237654d6d90331b249f35633e5e147001961855489d236043c9f97c3bc9f000, 0x17791323013c86390e0aa4a54919392532216e575d51ad6670a44ffc8e23ece0c06b69c065b8b4857328b9255c249f08cb89784203b800cb0c8dad90b6443b333644c8d90c7261e0274a92991029194327e57c8f671380cb, 0x9d287878d6c97c2d484000cb0c8d910ecc87918721cd18331465800d4674c60800d26bf860000d36bcb08e9d63023c0068ad302180065810d87b2864fcae69cbf995cf7af460877646c8b336b7ca83b0fe21b4396d08deb3, 0xcf7a28430d8d17a6a4fe8ed39a44478c063b848659082db27a8b92533623c0065863a3624fe1eca193f2b99c1d83924f5179623054c35b40ee22dd8b56d32f90f0f19df3a4b412500196309689d1587b2864fcae86eb5d02, 0x71051c0033b14628c00658c3d94327e57c8f6e58c16dc233828b8c1336d6ef020716b73e5712527c0019d8bc24a0032c612b436ed71d9dbc1672efa3d2100032c61eca193f2ba1b9ff91ea899cad6c8d910ecc8791b4b689, 0xc3d94327e57d7bac2a7a1b4387f2da11b17604d5267ba5491adcaebaa267359e446789cab59489fe4a29764722094cf632264790f2308f210c609f61163a51e5f16c10144047800cb12fa570d21e232e7496c00028c5a885, 0xc3d94327e57d7bac2a7a1baa26710e1fcb6846f59e446795aca44ff2514bb238bbc8791b4b689cf751a7010b2104f98c69d2d784b4e2c15c7a69c5e49a1fa2b4c147001846d02e127c0035ed9cbbf5a91f1e569442000658, 0xb3b6edb4b8b3d081e56dcf24a628006584e187b2864fcafaf75854f437544ce21c3f96d08deb3c88cf2b59489fe4a29764717790f23696d1242c8413e631a74b5e12d38b8f4d086b3b43cd699bc936e1c5ac12d80032c270, 0xbc09a03fcd897c358c5000ad784a81318c224f9709f0ad85b000658c3d94327e57d7bac2a7a1c4367f2da11bad65227fe471d82ef21e46d129c0a396ca2e908cd98ad15a2f476911816809f5bbb395a9b49e528e0032c5b9, 0xd7bac2a7a1baa26710e1fcb6846f59e446795aca44ff2514bb23db91d82ef21e46d2da248416c63ab8f08b18d3ba734d086d326296e18c52f926e638b58242000658a1f73c9e207a1db14c6000cb187b2864fcae6707259d, 0x2db8467051753066cc55a0bc09a3450d89b023c00658b76b85b4d9cad4794c5000cb03b30f5b4236c7708b18d3ba734d086d3262add96ca1e5c67051735aa6ec238b5825b00065852f926e638b5825b000658c3d94327e57, 0x32bae35e88f11030c47800cb1878d397f32b94327e57d71af75854f436870fe5b42362ef21e461c9acd9e6440efa5b44e7b646c88098ec382a92952463d89c929910b72baea8d6b3385227f928c8f4b8479472105b309318, 0x11e0032c61eca069cbf995c9f9ef2beb8d7a1df4488fccb993330bb37b9f44426a2129430367e623ae707609d74bb88daa098f514fe9219d937d1e647b393f4c39089712f0690770002c879908000c13450bb001878d397f, 0x3c68f2799df000414e71d30004849dd8839c000cb98217623e759c1001ae0441c000190f23665cc8c44da800ca395c478bb314630006b5ce05b27698a001a7b3690c2d80007f08f176788a3800d439b4ef8bb0019b750237, 0xd6b55d4c0004bb65ed1d6e3cca540013b20a487529fc4368dd1fd91330975205cb4e2a113b800306909388003306aaaba42001a94fe58347e00352a1e46e000c11fca5087800666d586d4e9a002496211e1dfb7aa5905800, 0x38e71c0066bd42614c28003cc900848955c40005209512a000cc1aa30754d6f80033060d3b93b20a4854aa983a680f55abbb22a114b1093cd3c56e800354660c1d57570aec0014335460d4aaa957000082a3c9e8aa400670, 0xa566144ac9e9623648226493c0030f4a3a193217bcb1001a1f10e1f946000d4eb82a2cde4f000ca395d722ee5fe4849da5035961d9b800cd7a88d61ac000484e76abd595157f800a6736c82aee0013766d9c75c800335ea4, 0xa073cd0da964e3358006a5cdc2914e2963389724f4b396236663ab224973269000cdeac9590001b2a5a8bcf1258802634c7000a114b5cc98c0034f66f2584b0006b828f4ce59800d4b9b85229c52cb88ce25d4b94b0946ac, 0xa260008292127760e880002424169450200041490cf9a566b27f0002773e67c800242416c3cf90009dd6ee6e4b8b7d2e9d3407aad38cd25ba0014b25dd4b9b8524d23066626b4f0b964866900033060cd5298d58491001d3, 0x1fc6305de51cae706a3cdbbbe60ccc284bc73f6a3800bc0a5a8a5e3001a78b55e00006a8cc183aaf688a1ddf000660c1cf4b440009d921ccc82d6ed47000b767f26a5c544f559d3a706bd6e80020a4869653800140a881a9, 0x27591efc4dd508b7f048009bb444cc5f8001999281473806d4478bb1fd9472bd472404eb23cedbee672a3800a217966e8bb3ee660d5183a497b6fb80030465ea9ded001a87379f73ee0027ecdd307794006664a051ce01b5, 0xb2f8249d905b4751c0059735e50d2ede59ba86d141aa3075bb04800d428a114000ccc940a39c036a23c7f18c1779472bd4740686cc39d3c127070854700183b5761000182e6d92127762307000d5c6a8c1d889f648705800, 0xd446c71c000208a92a1e2900050c96948c398840016c25162f0e000d3d9b48891100051c618feca395ce39c838258723cde38200335ea43907200007734e5fccaeb8c9c220618c30002ec7f147ca395f331b54a0702a3a5d, 0xca395d29e3ac77912a964259791503104b9156c6ce48001a8737a0640c003212a4c8a00165e42b1b9080024659770f21000d44b2d65800ca395f14e39c7600328e57ccfac75a629c7294d39534c7400297d8dc718e40066b, 0x23c5d8feca395c88e21c9061cce4edc9000328e5722388496947186704478bb1fd92329165ca97e2f29cbcaa80f240003399c2976550019ace59cb00136e6ee47ca800321e46a19321856520005209691128e30c478bb, 0x19472b8fe31951ce094718661f240bb11f9873119ccc73b723e68ca475929a5039f4e738800cd673ce7800cd6758eb0004e274e6de680004a101cedcc6000a19af9bd988006b4c893bb30800ccf97f300006784467765f, 0xd32000c299a35955b4c000cd7a80cd19a001a896dadb0019b530a6100000c00a403cd0ab42800caf9440781201c00c00e6767899536ae085ba10006a4d44b51702e8b46b800066d4ca9940065702394741800cae03b2880e, 0x40074269b8a7ac55f42dd67ae74d800cd4ab59ea92b97ae4006a0533acc0066f57caf800657ca203c0968301c08410003d4cad4b1685b46984f1a3c8c17b74ce9b000b6d1e1e320ba634ca4021279a79e990018e130d39, 0xc010018a51c5236ba00000c01001cae03b41e5102403f4d8a4d4a8ef5d453d62afa16eb3d73a6c0002104000c016a656a58b42c50248802b722087f414a36ba001a7b5114628c00350a204400032be5101e04807003, 0x9efb0c00553b6e7f360800ca395c0180200365d5046f8a09035f800047a6c1102100600800e1e96393b5debc8e1147386be00000c00eab407ab0826ba5d70ac6ccc6d7800010820006006cbaebd7481a1643f48c79a306bb, 0xd8a003665109ba60ce5cfb9bc5876600004608801001d8aab59e47ed98000d79434bb794829212774411fd2c33060f60a9550999b636cb001b0f62ec600000c0112055bb1229cde291b14001c8397aba98ec400044733b3c, 0xc009af3390af6600004400c016cb8a3498d7ecb0007df28e570440841000300400628ebfccdb2f292eb54914a38a46d9600011002007144d79434ba08f65a1bd98a1362d109ba660d5183aa7b2c00120d8bb1088cde, 0x3553d1211054bb68f698009ba41490d25da4003686c3da20036858255b5fe921a9da0003531b3aff49d56ed00015fe921a9d9e000dae5204608801928406413666cdd754d1759b38c5b380066bd446ccd9800cce4467fecd, 0x2680036b4fd9ba60f6b80020a4eece6d60019472b8030049c975aa48a5b540065204408765904d9dae8fbacbda9b38006cfd57b529358135fb50006cfd5600c01001d6b9c0b66cc8e1b47331b5b2e9ab696d3da8000cc183, 0xca5b5ef29052424ee8823fd8d9980aa6ac9e0033365026869f27ac7cfb9fb3f815da7b60478bb9da054006d838fb66989f73c64167eed8001490904dba624176c800da5375501052424eec3ed8001a8963ac7001a7b51134, 0xd577b69265000097411822004007696c63306aa7a5ed20a4869223f52bb073366a55b1fb6a8003c660cfed25d8c00328e572d99c35ae5236ab2d396c38c6520d9cdeca0000fbe51cae08c11003003ad73816cd990ad2eed5, 0xd4a2933702304400c0165236aa914023bd7451975cf28a3189169282906cf664dedae00350a2d45a00350280500000da821187b3b5ae702d993f68e50d9c00328e5704608801801d6b9c0b66cc856977286d2d8db54cc1aa, 0x4006f290527744299a5d85767b6be6658fab14b46fdb6000b29cb9bdb5c0002136bb3b6b9a72fe657546ce0006d51da5cca408c11003dafb6901904d99aea9a2eb36718b6b80000600a28d2635fb68001f73c59472ba5c, 0xd589f6e5edb001a813ea7d001a97370a4538970018028a3b68d7ebfa6799b65ed40008ece5d34d9600011021d9793f6a650ca000367022041b2f55928407b6f661f7da5b1a921983546a6f6ecb0019472ba03d984a355803, 0x6007696c6dbe660d525d9e10ac90ecbcccb1f56296b79b48006d2d8c660d5553dbe0036e6c6539b7699cf0331b78001212776036e8001484809d57fdb8003528a4d5c78b28e574b99bb55928407b32f2d3324266365e66, 0x4200c01001ca187b274b1d79aee28c70ce194000651ca01dcbf995b0d938f167d1879fb32e64cffa0182681d0594000304d2ec10006ce0440832866ed4a9736a203db7b30fbededa594000651cae80f661284b9a945266e, 0x47a6f2811b2686d7416b5ce05b12e6d1187a08001b5ca5af811e9bca046c9a022043a075daebc9dae83b904db5a0800022d008ef53e6e00760755a03b69b30cae81d0200011822a69188d9e8100030f6d6cfd57a0000022, 0x8a1b1900503ca0003688c3d9c00328822d0399b3ee7ecffb3b376a5db61df6a6de407b334080099143343af7db600001802d79aae28eda4bb65c44685d9c002bfecfd71af000022d01a07376a535fb78bf995d51a04006be, 0x5948daa53d03144a19af5d7a0b2fc578c64b4d9cdeda800333eb4d634bb41000ca395f55904d758e165d2acf7a04006be047a6c1102000600800e5026846f6e682d03ad73816c4b90af5e25d3f9b5b676662a29aacb9c0, 0x600861d508a250cd7edcdb800011822d0597e2b92dd6537b226dc00078b28e57d564a101eccbcb3b482921277440d4d2833060f6bd50cccb1f56296b79540001b511e2ef6a1e2187b5000651cae23c5d98a3c408c11003, 0x12c70f64ed775401000300400627428d56ab54266ab8258a2de85ca000010820047a6f5f6501fdb52a85500000880180200223c5d98a3c5b733325038154228a5d2866becbc504010a94b5f820a4eed1d50000788c5022, 0x913b84004b1c3d93b5dd5004208000e50d4db536fee0dc2a5b59d59ca00030f64e96322618a463cd1a3708005099aaacee000187b274b145a8a224edf00187b274b1ccfad358a29d7d1276a00040c7b31cebe001a8514a29, 0xc9daeea802104000c00e50cdda952e23b851b876fea6da9567716ab55b62f2800096387b276bbaa008410003004007281fc436872276a6dc1b86acee24e49aa3465000000800b3cd671e3562beb17b880061ec9d2c46ca96, 0xa07b94000200435436fee3ca06d658e1ec9daec0180200313a141205089c7726e528d8e373109d0b380d66e400116e9b9acdcc002a8021007aea1e206dca00130e998b9b900000300265cd4c28dc6001426e1dc200258e1e, 0xc3d93b5dedfdc89c49d6ebdc800010021aa12c70f64edcfb8f741e6213a1774c49358593754e0dd600335ea1313ba80069e2c859000109d0b37cd66e900187b274b18d14dcf6185893ba00026120a78e346e5dce000f3109, 0x1a7b5113f27e00001801358668c2c2adda0000082004354370e5036b2c70f64ed7600c016e43f86090dc4e4e24eb76528242acb74c92a6e800d619a855b9000550042081309058d1ba77600000208010d50dc3940dacb1, 0x36b94801802d564a10190489dae8d4ea6597492cf9f7d9bbbc0055004200c00a5d5d7170f6246859b900055004208000e1e96393b5de5036bb877266e149a952e29cdc7b7d38eed5ffba66feeeca0000018022484fe286ee, 0x1c9bc8006581c8390006581d83b00055004200c010018a3aad019048ad0ad232848f3bc400652042a935d2cb36a00c00ef0d4da9f33b3c85bbc000652042a935d2cb3ee6d6a8003004006271fc55b0a35be6a5011ff78000, 0x644c8f2963828dbcb21e46b394cc939cddea6127dc4827a79dba93ede8c61bcd4d4dfbd40064e644c8db2d68ad81c58c4d3a6a9c137b75a9bbd37a800cb081f7a0006b74d4475350019604708e00199d9e4f8de600323643]
private def sub_c_0_1 : List Nat := [0x9689fc67892acc7a11653aad088893d67df0000da9b3c9cc8991e43c8cd6ea6a6863168308ae9dee000da9b329000c0144ec8791988a6f5d5845adb18a6b2d24e09205b17b7b000cb00b416800cb02484900036a6cca464e, 0xc7190f231cddedbdf7c4483087958c611ad8ba51100004208001001c24a8c4747d9689fc495663ca88a9d1e50006d733e4e645bd37c6114dcba5baef800190f231cdca47b0fe64e644c8c108200040058c61254623a3ecb6, 0x1939916114dcba6d06f80006d4d994800600a2764e644c8f21e466229bd756f6c22de465b181256862f08e05b2737b00004154010e52d740940180289c480fe1b555a0061466ab82520a36f33d91a37ae6732f93991323, 0xc9c08410002002a8c4747d96c9fc67d669f9b037d00036aab4008033f90a3355c1c9cc8991ef7df3bdc006523d86d4008033f90a33519724190f230210400098c6123caa8c475678911f65b4b44fe33eb322c9f95a09e6f9, 0xd8799ccbb226478e321a229b7bdb7c318c25bdc658c19c05af7d5dbdf69fc383468fb2d8160cf8bb120f22218d288800003005138fe1e74031762c2215b959e2e8006760b016000cb01c038000cb19277d800646c898c612, 0x6f3b0151b698fa9ff7b800646c898c0200431a00180289c7f090001c25beaedefb4fe1c1a346f96c0b067c5ddee00327322c224f9376f6000082a8021ca5ae812803005138901fc36aab400c28cd5704a4146de67b2346f5, 0xa9bbe4f2cfb3ca003219b500600a272adb8208010e52291ae8a36f33d91a37b120644c8f1c0cb183bde706f700008010e5236a00c0144e55b704a46ba28dbccf6468d8799f2732264790f230016305af7bb114deb8e80da1, 0x154010021ca46d40180289cab4009fc8519aae0948d7451b799ec8d199cd9997240097273226478e321e46dea88a1dc98decc637b9e54deb8dadd359692704902d8bc79400318ca47b0da8010067f21466a32eab490646, 0x3d91a0da80100600a271fc8519ab5d146c87bed3f87068d1f64e45d89079110d228d23522e800ca47b35d6f2c86008f3a018bb16067a2199b174004fc68c1c62f000d46764ec800d460ec1d800d46740e8000df1bda4c222, 0x600a271fc85065c9014618338321e4639b4c4101b5291bccf6468d866ccec83b2d717b604694df17571aea931174005a16d31762e80036b94810eba28dbcf33d5000200c0144e3f90a335612acd17634800aa008010e52, 0xcce0061466a32f90c10e128d359ace531df69fc939847111f6242018d200321e4645889a244fc00000c10007aa190c10e5236a5235d146de67b23422200200a271fc85065f2732264632e2ec5d00194810ebac7001ea8001, 0x9f759ed093d11c0030908e19953866000cb033066000aa008010e5236bae8a36f33d91a000803005138fe428cd465c90638c8791a2f4696229bdadef41254ca9d2a36151f69145848316000020aa000c0144e3f93f18c1b5, 0x2d14877dc3685cb70a04983ca000da807aa000c0144e55a004fe428cd5704d994832e48012b236443b327652043aeb1c146de590f23020ccfb0f799ec8d0795111d06300ee7016b8bb16252cc593e33188a6fa02d6cc208e, 0x55a483276ba28d91b091e5d811751145b5471f53fb6969450a2e800c24c899182104000800ec03ce88b7a2a36eb1f62c27f6d317400658b771600059abb698c83873a12888006580e61cc001b500200e1466ac8791a2f16b, 0x85065c901466446d556e6ab826ce9a1d09c0c8d8c148a5e7b27c02089209721e4639a32e6dd318ba8ae34d6d6d21cc3843d9380b62e8005c6baa4c46900154000803005138fe42832e32d91b2263008010e523d9124dae6a, 0x6d2d28a11e5000c63096523d9124da8010070a335146c8c008f2cfc3ce88b7a2a36eb1f62c27f6d2794004fb9b66121b000646c898c1b5cd593b21e468bc5acb8ce9a42c2b7dc362e200329021d758e2a800100600a271fc, 0x5138fe42832e480a3322a687427002036aab6979ec89393991e432e33f21b1e58cf672989e724edd6ce8902e20019d8901200018c612ca47b0dad5000200c0144e3f90a3352ad2400875d146c8c080f2a228b6a8e3ea7f, 0x6479198c03b8ba5c652caa1988ae34d6d6d21c0b88008bac8d9131836b5400180289cab4009fc8519aae0948ca40875d1463678e2979ec9f008224825c8c5c515c69adada43987087b2701697100194810ebac7154000803, 0x600a272ad0027f21466ab826cca4025c9cc8b29021d758e0a364304023a979ec8933e0b8e114555b170ae9930238001b500f5400180289cab4009fc8519aae0948ca40875d1463678e04752f3d93e010449a6848012b22, 0x5011f4b8800ca4085526ba596518fb807dc86d4476a6d4faab33911d6f5ad4022dde623800007de194810aa4d74b2ca31f7aa1b9377ef136a00c0100189c7f156c28d6ea1335280b825204718745ba0a7c08e0006d403d50, 0x5867940066e149a96791710006d729007aa008401801dc9bbc47526b02670e3acba49ae956a06b210b19e280b9023800007ca5b90dad50042080011f7549ae96588e541248901fc2e33ad426b0d5a2380002104000800a7d, 0x93884e1902d4560032c0b016000149a9b9110f400652d75bcb2180300384909d7c8b0b2856c6096a8a8851e768c9051ec88456002323755668a80065815a2b40066bd4067911000d4284909000cdba8737d593da822c6dc1, 0x284000108038c6097296ba40c4b321e46aa008309213af9161654608bb1118550da7e42c85800006008f3a2a6eb24500c5d0006d72202525bac556d50040087296ba40d12400803851a98d4e46a808ad5bc3db85728580ad, 0x439492346304a4b758aad4440835d2068924b321e460048ace690b87a50816a13b94add60c9105a00000803850da62c0b08890ba1908105b2b81680067620440800aa008010e52d7481a24e430073f1b4b4a8b050a2ec60, 0x522a6a4410b000c89919b5c8801ea80010070a353021ca491a3182525bac556a22041ae9034492586a7230023a0c601dce005a32e5510b87a50909c58716add60c9105a000018018890b840a130006d72255000200e146a6, 0xd796075588e0006d41697f32a30cf102d0006d72964300f540108200060080088ecdc29352a3b850977536a7597ae896206208a90b8c498a362e932461b2a01569878c6794f1025424c8b2702dc2242ee4abf56d24416800, 0x187b923426a026b2f5d45c5486a7535243caab7225270280012e6b52d804c0a272da0a908d9f7284520d9cff9bdac4eb52f026002b5eb1d694bec6e38284000dae5200f5400180105a4d08d88ecdda951dc28d4e0b4006e4, 0x199d32d9e354ad699d6b30e84c0002100600416acbd74818822a45650b06c88e50171c16800d40a3447000dc95401080211c46cfbaa4d74b6ecf2618ac480fe6ae05a00003d5004208001e5236a0b75ae702d8971396c3, 0x4ba50cd7c4e5347f146800dad374d5183acea68001f723600c0100151b9995029a20a78d1e4ec4fb1bc9fcf33cd154901fcd5ca340059e3554ce989c753400001802427a9ecfc4e56a8aeb39fc51a000f1983b394c4d4a2b, 0x2cf132c2da62094cc1aa3070a6170003eea349a0030040054d44e2746a7575313306a8c1e0b9f64a101d5750867275ed7ccca813ec78534000906abd5d82e99d3138ea680028dd79aaec0d2635ea340000300446cfba8d, 0x3eea692e94335fafe276662407f3625349bc4454d00004154016edb0eea349a003004a68fe1824371389d2ee3389c698cdb20aa680013a436608fe002002bb938a8485d999502968f0bb800182d4c870e5c2ea690b800003, 0xdaf9994d00000600946c4e2746a57253120aa3400003002480fe6aea6265cd4c2851a002a802005bb6c3ba8d268a6a176aba4c6be1902d00061cce1c74e3b661900000600a275243530b800020aa00b76d87751a4d001802, 0x88800001802d4db34b2c539ffac54d000aa00b75ae702d8a6a1707734e5fccae4edb75475d82d001b1a171fcdc6aa6989983549c67a1af52bb7733134daf0b80002d2d99c35ad5004046cfbced32aa34cc1834e33d0d7ebf, 0x9b648632000d8c29352e6e538970018023306aa7859e24363d01a71339b2f332c7d59a16284600009775c0a4d4b9b94e25c2367dcf160e25080e224fb5c860e220003ee46c018020024849dd9e89e0954d666540b1d3ec6f, 0x9b7484004602224b6974600013ba6f66ac8f3ae300002906ce774decd591e7582d00001ea80200060040a02dcdc29352a5c539b8e146b84bb11230533a4b190c399c2424d2c09288d399b61ea7028000a89cf9bf1a400525, 0xa7c94a9f000c2242d5b5c9acc000f16e4ca154010803003add65eba8b88189d6a68593ac6ce6aa647969a800ca395d0d987d6a80e90d3200148733eb4d634ba90800ca395cd382d8c1910e46b29dd72088961c8b948e5965, 0xd760021eab7b94d6d2960e0014067790bbb6002c5da187aadee15ca5956ec006124a4b2ad85a100073401001adb71e48999b35846e4abfb340018c1d0a7d0f560dca6b694acd000accc60e853e87aadee535b4a55b400612, 0xca06d40a0fe11e2ed29d5004078a34250a6a008fe44ed54b2e2b206858888c113a25862b23643d02c8d9164e43997d526e4d4d62d0dee0d6436621825c8966a701cd25b3ff78d666305aeddddb87e8b30757ca7d1601dc5d, 0x597a990e45640d10c12ebb922006162223044e89618ac8d90f40b2364593b2faa4dc962d0dee0d643672259a9c073496cffde2c60b5ddbb9584ad0d3e4a50fc1ddb08bb162cd00087ab06e535b4a57280065204201c01801, 0x17694ea802004278a34250a6a00c011fc89daa965ea64391590344304a006160d9dc9a04c565fb16a9327322c87aeee3c9133366b08dc957f66800007ca1948da8141fc23c5da53aa0080109e28d09429a8030047f2276aa, 0x18660aa0322c8793ab3318b770fc96ef1de5aef096c44a40eed845815b17653d01d7faec00318c2494ad845815b29e60ebf0594062eec4000afc42b88d7e00188c3d56f406e11e7403161baebb00001f2865236a0507f08f, 0x2c461eab7a03708f3c581608aa3d02e05c0032c02e05c0019d82e05c00003e50ca46d40a0fe11e2ed29d50040084f14684a14d4018023f913b552cb8ac8180098ac8db9340b2343997f532a4437b82c5eb285836621825, 0xcbfa995221bdc162f5942c1b310c128c330550191643c9d5998c5bb87e4b67fa222584e8766f1de53167016bd771e017612d7e9481ddb08b1175154ef4820b800318007849295b08b02b66082c19e8aa87a41d7e00001802, 0xd0294191b22c9d4d4fe18243687227456cbfa9b5520654962f702cb85910f590d904b912cd54005c306b682e00001f2865236a0507f08f17694ea802004278a34250a6a00c011fc89daa965c5640c004c5646dc9a0591a1c, 0x33060e7603b0002ec7f08f3c55401000300474c1dee345513890610d5c1df27250dcc0ec0013ad7184115000006008fe18289c4eb5c4db07600003e500282ec7f08f31478aa802104000c01001c8d90f291b54a7b9061c68, 0x3f8050000bb1fc23cf1003005aac9420389c6a75c5e520a48694198daf71b332a04a11562e800ca02ec7f08f31478aa800300598c1da5d2866bf7244edb6480fe077d5d7e09093ba5860f6ba95ccc904000bb11e3f8e983b, 0xddb5401d8a4d4bb8f74cdfddc0ec005500060081deeb2404ea2703b001540100030047f0c144e275ba776467076000018013306a8c1c2905c00003d5004000c01001ca00507f08f176788c502e482a10ce45d07697627428, 0x2fe2ecfba14b03499659873390b1232804830f35345d3caab7354743ca002e0d8b679174006a53f915120800d428510a0000060087f1342371341d80000e00c01014cae03b41e9bca20940782e0764149093b89e05000020, 0x45b4d400003003aea16206ada000dae5201c0500380300309e17cef5099aae46b2aa00001402236b94807003004007529fc436872276a6d53b8277c748a823e9a800548b2f5d4ef00000801c51050088dae5201c05003801, 0x60080088f4a678a13e6389cb2cce6a63176367f92d3da00336ea1cd79bcf6a08317636972c3316000f2d353ca0029a8fe26846ec0d3500000801c51050088dae5201c05003d35aa023d4056d28cb2e1bea7cce44779ea9, 0x25ab0c0065250023c1402236a0380180289d15277aa4d4faea2b667678444a31ec9f0b0c001ed01c4a0daa03d9baaf2901400e00c010013c509f318c38a9138ce6a6a6991322eb24100000712836a80f66e52209aac0a007, 0x36b94803803003b34f6a08500b0f370a4d4b0a3536a759766b5892d9fe7b400535aa13cacd00040c7b2c6d500004409658da6a000f2a0832a7b40712836a80f66eabca405003803004b0e2a44e871b3353534d699127fe45, 0x89ab2f5d028d990ad420d94116e69213ad4da951dac3a69ac72255b3ca002cd4f228cb0c0018232e6a6aaa0800003b291e520880c946ab0280ecda807006007669ed04408e1c42b8c4b2d420d9d4d6e4f680001c79501928, 0x767975ae702d897361c2b186088f698a1767de2a6ab55b72293e443ca000076b500200f3842b0440992e6524e40a23426a36a30cb66c311ea0009d6d5967b4001b5ca40380a007006008009e5d5680c821ed2fe2ecfba14, 0xca0000010038a20a01302236b9480700189da9a2eeb157d24a2aa063cc90224c78437b8328000ca403801802003aad01904d587b6158228a95b40002605124a2a00001dab329104d56366631ed0006d40701400e00c01001, 0x34e5fccac2784e0032900e00e00c009e501b5b7286b5ce09713926a856088130288d07940000d36a0380180200314411026051b872866ed4b0a36fea68bbb5156d59dc5940000020071441302236b94156c5dd4c58a2de85, 0x9bd4b896d21000038f2a5dd030df55c370000501d80eca4795759af286974da807006007409fc55b0a337284cd430f28685b907de1bd2186e00047a80a4d70d5268500000c0100189d1b737681000520d9cdeca000001801, 0xd55aec0055b9ee5235500036a038f294335e0501d80784f943292eb4bb0dc11023a43aad01904d55614c5a3b88f1985dc3700000c009ec48c442dce9bcd50b755000439ac6e1e6a9e56e49d69b001a0801801ca10b72233c, 0x4368a2cbebfd880012eaebae5afc006ab209ab2fb6bb00003b291e55d66bca1a5d36a050038030040041dc27ca10df5ae704e5b0f5d8238a7ac496c2d9bd9121b800d8600c00e813f9aad56c28b1b543352a4b9150d406b4, 0x55aafb356b3b71b88001b5d88038a1ecbd8765f292eb35e97401801d027f355aad8514bb6c9b3d7f5436e80036b9ab376cb01d65f292eb286974f3229b4a7b1236aadb200007597ca4bad2ea841b2a5af46cb0019480722d, 0xd4d36ccc1aa3070dd4219ca1d3c047ea5482bbb6e8008bb6f54943700001c071e586e0376ea5cdc47940000eb2f94975a5d4d49cad2ee200003b2925d5d765f5d9b5d8850f65ec335fb7411023dc5b7400002003a0a2bc34, 0x35336ccc183dc89c54219ca1d3c047ea5482bb9208004368a372d03dddb90001e53a79472b80702909c1d803003b77409203f8ab771c28c2136f370bb3ee72e19543dba000010038a2098f29d3ca395c0381484e0ec9d1a9, 0x4e2094ce4de2224b629a9a0006a49d651cae00c012e420a4849dd4089e7dc12a9a53400328e5700e0521383b3ca00c00a41d02480fe6e3851843370bb3ef0ca93241001b7733002007144131e53a79472b80702909c1d93a, 0x407a049d1a953599b562ee5086714b610d4aa719b99830772e781214820021919835460ee5e982434a68a109c20001721052434a21900000600538c2b5c809882eed5febb800651cae01c0a42707679401802d4ca68e582e, 0x534bbb336ac52d6e163c598702ed20800ca1106316675dc00328e574820880380100600a28a03856a1366128d560521383b3ca4e8d4a9accdab14b610d4aa719b99830772e7812153400328e5700e0521383b3ca90755928, 0xcdca114d025a4399acbe1035460d4ad6e5528a36e8005c841490d2cc2000328e574ba01c00803d027f21466e24050c0a427076794172e420a4ee2d29a0019472b80702909c1d8030040052082204714755928407b3215a84, 0xd0208c1123b8cc23c5dedcdb800328e574826bca1a5d00e0521383b3cbb7411023a4399b6d60920a4849dd2c47e660c1d5352b9bb6d000ca395c5d9f7db5b6800651cae904d79434ba01c0a42707679401801d02480fe428, 0x2d99c35a80784e794018018569c41142e51a7de26800ca395c0381484e0ecf28030049052e94335fb6b55a03d0208afbe6edb999acbeacb709f4f10bb3ef137692410007940a03b00f09f28e57482974a19afdb5aad01df7, 0xd6b9c0b625c3191352e9afbee480fe6ab51bb54fbe4fbcbab81212127713c0a0003ca0501d80784f9472bc4d4ba904b625cd6a6befb9fc2406333829a85c094fbde5d8aa375713bccc60d4aa8d0000501da413199472ba5c, 0x8a2098146e1535a04901fcdbfb8e14271cddba7746e74820000a61ec9c7949d28d3069c77229a0006a49d00702987b276eddd337f7728d00000c01001d5680c826ac8a90ac6ccc6482000f281400e00c0165107709f2ba41, 0x5a2b96f42d10000530f64e96200c010014839c12e2724d4a6a3802204c0a234241000413566ab4e49aac9a9a0000530f64e96201c0180200290411451d5680c826ac856366632410000530f64e96279403803004005209d3, 0xbca7f55966e9e96e44744d0011361752c3faaca7a585bec238f6110248801044f53349029bde50004149093ba214b337198b6f134001e35530b80061ec9d2c50da2d4515c972800962baf0f64e508a586cad15a2003526a2, 0x3faaca7a6e511d554f658a24880281e4f000974a19af5d765f5dc4d3f8482175e55717da9c52cb4a7f772de500065cc12463d8442795f600097575d97d766bca1ab8a710ba961fddcb6969b9ec30b5caf280085d136d152c, 0x8a6ab7278000289040961ec9c7940380300400742453d62afa16eb9d6779400014c3d93a589e548297575d975a2b9626a5c4e49aad2a4100097575d97d766bca1c4d3f97973764f3306a8c1d5389a002269fc2410ba9c52c, 0x51a0000a24102593d1dea6c3d938f280700600800c53d62afa16eb9d67b140001448204b531e500f7941282705d93f27800c9ea3727800028904096a63527940180220a4849de4f89e097278000289040900700600b42528, 0x51b1c4f2a5e7b3690003fa882c3924401416b9146d8a0033728d00e00401ea585008c0a2410248ef0f64e3ca00a29eb157d0b75ceb3c9e000f2807d8a0954682e51a0009d1e5c9fa973729c0060081282751a4849dc4f, 0xdb40000a24102587b274b13ca01c0180220a4849d964a208fe2792055a097424535c0588f3109add415106d5000a340a24102587b274b13cb9b8526a5476b894e64f366ad4b16c5add54d0008eb0eac9496d2b15554f664f, 0xdd2000feee74408fc90572a0a51b740003fa78ec1ee700078f6eedd0009851e5edd33694f3240aadb7400657ca203c0916201cad75321c45288eb76dc001a8511a23000a340a61ec9c01c11827d03bb4901fcdc737f74eee, 0x9639392081251b93f6a99835460c17025bca58b6eda33cc902ab014000a340a24102587b274b13ca01f6aedad09794a41b356bb70b16ddb4679920109dd15baab1fc47e2399eab2525ba4a36389f14bcf66d5001616ac1ec, 0x55a67b381b18e00a0f280036ba980725dca46a49d6b5ce05b1395c1d8703735644d7c889619b10000500140155baac01c518bb62c140d9ccecf08898981a7b0884f833c00350ea0d459acc499e36356cc480000e7940a61e, 0xce09ca38481d56a6882644c9d4a83be383ad08b5d0213ca0000a00300400520e676784463918955b004114519024106cd2a3d84427c28d000050018028a718956822802904001b5d4c0392ee5235205001802003004fe6ab, 0xb92aff7480004a08f58d59acdba0000020031e4962069e51e40000347697327814004b8b6ac03d58afac5eda000b88cd185ddc2576a80004c09e3164f001aad56d8bbca000daea601c977291a902800c010013ca08811a8d, 0xdd60841dc149fe7df748003524e80147983288b7580036bac72707701ac881282301c977531e54b88eef2803c9fa9737652c866a49d014004006288288f2889230d950109202aa4b6a4d0f10bba4c61ce8559c23ba085c91, 0x5967940002301c6d52eea63ca9711dde5d4b9bb291a927405001802c9c0343bee9b16413758210500ee0a1f73c423d40459b34b2f74800c9c1dc0682301c6d52eea63ca9711dde5d4b9bb291a902800b5892ddd24a101904, 0x6a52ec79275a9b74ee9000ab7559fc04a08ce9de58ba9954240b33060e786e900009411eb5ce05b138c2e8171e40013a02800c0765236a977531e5cdda952e23bbcbb6806ee98c408814479dd69186ca80208a9231db5, 0x8166b0cd18520a78d1e46f9e649374800352050010238027f0139e527497755c793a7ba7336ec33060e786e4484a123c800028794d480204700774e66d569763c9d33f809c1293a00600611c0b358668c29e38df40c926ec, 0xc3c1df74eec33060e3bcf0243bbc0002504705e6d921dd80007f134d4fba40002704a08cf29a927405001802003004fe479caf94407ee93306a8c1c6ed30486066e58f20023ce57ca203c13825046794d481400600800c23, 0x4f1e7376a5539bbf2be5101eb8b6ac0e3306a8c1c6e9e04863c8002747963cea5cdca70138250280092ea5cddf999716d5ddd00e076ac40060ce9d03dde0023ca5c4bba9737025046794d493a02800800ea6477b6af2e4e, 0x2124866fef500128f0f0cdde20032c0cd19a0019d8cd19a000d493ad710c87f11ba490c80025d8f2794d4803005a9b77a418a7ad73816c55aa4a17528de000001802002cf132c7255aa4a946ef0007949d01400600800825, 0x1a3588efa001be2111be35188f7cab6df0001c4375493be4006a33506a0006a337c6f8001a03a588f152b6598e237c000d46748e9000d46680d000035873ccd40fd330badf0d9dee000018020026b0cd46fdec00294d45, 0x13c003519c538a000111a9006004da1d2c47be879e8c9592e16b0d20e60a64148200196014829001960690d2001a8cda1b4001619824793520500180200318a4bc81df1078e9623c55be96668c1e7be544cb8de82c1c5ef8, 0x25080f5643294787b78cb1b0da2082304dea73ccd185dedbdc10024d7451b1c2dbd334aa941ec48c484fecc6b993d74c109df120a0942283c6f8e2e23c54c477d2b6d196516b2544f367a9db7935027879cd59040032c09e, 0xde19992e9e535205001802003006190229631c14d6f7001bc33325d3ca6a49d01400600a411fcd5674e2882204d2b2064df213208001cf30bbd8925033fa78e964ac001bc333664cca9763c9e53524e80a00300500411451, 0x354660c1a988f26a40180200393b3361e0efa98e5a4167844532c729bca487f134237603780004ba794d480300400778666905ad73816c4d50ba9bef7d571c011026051bda34272963ae150015a636d447c82001208b6670, 0x7949d0030049764119835460d4c6f03f9aace9c519e009942271b7bb93336a6525176410003cb208d51984ba60d4c1a902800c0140104514501a71509bc34c6ac52d4a6e59e621248679ef00007952ec824069c4ce128, 0x4587ac332acad96400a41825198d81d0c5596962388cb867643a41000e21baa38cb800195657ca3878010018f923cceaa5711968006a333a674006a33606c00066b3a2744006975fd9640065ccb596595e56000cab2b32a, 0x33b8a97be5a54b160d45949b70292c0ff6f36c9a30a53d4782686e4001960528a5001960790f20006a4f2c82d0795f288128f3a9801003ddf14d56a92a509875880f57c4eb7a99ad72626956998c60937b0203a28f00a401, 0x37c6a31529d588e237800090595f28812d4c03e3c8020066a4f2eef8a6af89d2addebbd81001480208a4b99ad7200640a41d06a4a94261d62626951e3478414c2cf3213a66318243a2cab2b0f2c3d61b2cef194723e0d1d0, 0xd06a4a946994c3ac75c989a5481aac1e347841679909dec080e8814802089956561e587ac3659de328c00c8192fb93784db845028e819dc54bdd625947109607fc586f36c9a30a53d4782686e400195f28e1eb0ccab2b659, 0xc478a97bac4b28e213b458164de6d953a93b2845287321ada5a321840b3437c000d46658cb000caf9470f58665595b2c8028346c0e865ac55bdc0024190595f2880f2746a4f28128f3a9801003ddf14d56abedea614d619a, 0x524afa00d28dea088829e34789874c9ac334614e8ef6d3118ee5eb99e6080121892134a903558483b937bef890f20378422360740cee2a710b1120800a5561b2cef8360743152c4502e237c000a543cac36598446f8e2996, 0xcaf94407983d31a0ce5012d4d1e4d493a00600b7245357d4a6a31092593837200000600800b3c4db1ca94abedc8003359ca39400241657ca387ac332acad964096a601fbc651e838f2794d493a02800c01001ddf14d56eb1, 0x2500812e93a3cba973729c353ae01db3790400120a5c4bb1e4f29a900600b5323bdb514f27e4e5258783bee9a807de221e211f110004793ca0500180200320b2be51025a99209cbdc8ab603472678904001e5482660d5482, 0xa8d8e0eb47181e09222000482b889d1a9904974f2a5cd4b9b94e2ff9bfbb8105e0d700ed726e40009052e13a3cba973729c02800b6a9cf33409a07c0404920a58904d749931c24680b20800241daa0992e01400473e026ac, 0xef4d26f0fe02000120a5c4ba794d493a00600a226ab3a7144136e4cccb8a416ee9bf1100025c4bba991dde5dc800120a5c4ba4e8f2ea5cdca70d481400600800c44cccb8a412ff9be4937754504c7f628cf0dc92c48208e, 0x90752e6e3ca4e92ea5c888660c1cf024274f55a034e320b336ac52d72e220003ca976222414b99b89d6a533060e781d34069c4ce29c3540080192189e090946ab8f20535323b3965976d462020088826eb90400327010, 0xd4aa7222657d079440900fd4c8ed71453524afa4119835460ce55879e1a609f9649c079400444caf9440900f8f3a98010034828ee29abe3caa4956ae2d064eb52e6e5386a40a001805514121ac33561f5cdcb5b720c47482, 0x2800c01451250904e39c88244466f0fe26846f402410007974082200400e289044064a03be1e046051469483669076199cca03f88dd244820003be1e80d04b589d6a5494e9211b3ef3fd208000060089d1a93cb1e520e6e, 0x367942098fe90549222000c71ba9112089040003be1e3cba041101400501082585d7494c10c098f20032964e0ef878f2e8104400c01001483ad73816c4e5b0e38104b0ab2c09c4400004c7f18c0260003be1e3cba0411822, 0x366ad408406dce671492a9a509040000300514e312ad045a0775800d6b9c0b66c385d1e6989c7bee4d08ded0d000007f18c8f200327077c3c7974082304405001802ca5110a19af5d71e75ae704e5b0ec290454905810c63, 0x237b3d208008899383be1e3cba041182202800c0145125080d209c73917de090fe4cb4cd208003cba0411002007145019288899383be1e48299761d313383fafba410007974082200400e28a0325193920c4404605375948, 0xd020880a002ca5bdcd7d97dc4bae026bbdee003291e5d0208801802003bdb3829a8e1bdc006523cba041182202800c0145125080cf6eac209b0f759b382471ceb1cfa8dbd8001e5c9d8783bc44a21a012094335f3747f134, 0x824cf132a6db22b814947251a001209e5d02088010038a3ab101928dee08c0a28d33873f61d45dd6a48d9c0651a000f2e8104400801c51d5880c946f70460537c4b151a6ccb1412b089b5468001877dc7f11ba49be0001e5, 0x4d5b0e172e0b0914d5f24100165cd794380880f565844816e0cba84df113658efc0009077b9e5d0208c1100300400546eb5ce05b1356c38e10b9706acb2314d4928d0009077b9e5d0208c1101400600800c51d58a34e39c8, 0x27a9a1bcd36de8a8dc447d337bf00064ec220981132293159cd6a24ad8a34001b32901df0f2add567f00a002a5da0aa191b3eea932802dd745c940638de7014f602d0007940a003005a0411023483bdd46943b2fbf35ae70, 0x38e722fb482a87015526fc000907558020071441402604594b21e46c9c1df0f322646ab4fe1203ca0500099e2906cc169873ad092068c13a07b1231104a7846796f3a636418ee6a80c46cfbcef5493e012cdbd74a357093e, 0x82d17010eff0000881445cdfc0003be1e3ca050018028080881445cd7494d52526dfa0032964e0ef87920eab3ca00c01001df9ad73816c4e51c36182205004e2e2cbdf80032964e0ef87920aadd564800a003005144146fc, 0x3fb3ef8100055baaef2d2e367c04006b5ce05b23cec385d4c4e39c8a870188d8259bb00890f000019383be1e482ab755e52df850cd7aebdfbad7384794e5b0f7f9b3ca149c8defc00000cf2efe0ef8780a002b1b14d52023, 0xe0273ceb424e00000cb98248079a78f0300079401c5b8d058afb19ee0000120aadd564800a002c9d8783befce01c08a19afc203f88dd26df8003559203a7c08e3cdb1fc4d08dd81e04003559d33f848380a65a674b07f0bb, 0x9bfc18000260512664c800df8907559203ca05001802003c133826a8e00881345bddc588d640c807c178200032e60b562be40170678eb3e0a0037e241e0194a58f02187c10006ab00400e2882804c08890014e0042536f03]
private def sub_c_0_2 : List Nat := [0xe08086337060003f85dcffe08000f62462205c77e0003ca00c0124155bbf382143b2fc1b5ae70dc49ab61c2e5c114c118278b6904006fce0965cd7a4155baac901e502800c0140404409a4cc5b5d642536e52e074ba9c1d1, 0x600b0f07728fc1b29702539a069982204661cce4518c44a0a41b356b01b58a929ef6dd9ef0700051d1da5c3cbbf383681d56ab6f2f01b206cceb2a4a5fc1800014006008110238a318894203208520d9c1280c75b58c05, 0xd03aad56d90b1aa938380004408e04c63043b6800241476970f281400600b83e4edb6b8b6d6fc36658b84681dec08811ab58a301b56292beb7d40001400600b55f018a273ceb026051043840004828ed2e6a51499b8f2814, 0x1ab10192833871ce7c2ea537d658edb4a01de98f0700071c821d6a8d7d4001e502800c012414b97d4d7f07c9db6ecbaebd7701011499482002fa9af4828ed2e6a51499b8f28140078783b947a694ccd9a9cca4baf7e6da, 0xde8d6f0ea56b495320f8f30572ec15800cb00ac15800c418752c61d00008c1165c71121cd070a0006b0cd185b093d484f090016171c2dba5501773824bdb03d1e619000bf57e62265e00343619c30cb99700065ccbf34b2e, 0x3680ae58edb0ef3747f134237b3c15800483997321e5d0208c1101482476f336ac4064a0dad100040073f904cfd9f728ca3c3ccbac332f609864f62462209866340f049aeb1c2dbdcf60e7a709837518101978cd7312070a, 0x600640c97c4076f85ef9de8d6d2538b594b3aa670c000b216662ae1600332665b0cc121141e38a6a37cef456cd6ed2279c4000120e6636a008019e5d0208a28f070471881582b0004a0f2e81046089209b5a219900a412, 0xccb87ac330465ccbe51e810460880a00200308a0f1c5c3b67b1070b90e65add6f456cd6ed2279c40002c2583c3dc3574e1dcb9be643e1d001bd15b35bb498770e800c478a95b254b29c340001400506c10664ccb619821e5, 0x3b787699d9ee15bd1ada79b483cf7d2b69a7a323f82949507e39ace0560037cb8890e65b85000ccb990ed9b4ccd518cbdcc4816130f586608cb997ca304608801001c3bc2a3fef46b69292b38ba98bab0e8003cb612c1e64, 0x572c76d8779ba3f89a11bd780ac0002b483998da802006797408228a3c1f56023cc99940a001cfe4133f619cfa7b1231104c39466370981f28f0f6f104961b446ba6098e16dd46837b9ec1997bda082e6240b09c33101b4, 0x600800e810451c14d6ace0f2c6c2479110b1f5e5f72378640024136b9980a0030040ac901fcd57144e982204d2b239c03819bb900197a06a70fe9c7a580ac00109e0737e398004826d7331e500600b40d1004514494707, 0x407ab2c2240b70a121744d963b6d28077a678640024136b998f28140060080082bd6b9c0b626a85d864901fcd571c011026051b9a2deee8d17d8d64b18079f23cac75408036b6c6a060ac00241ccc0ad3516cce1ad4da9e5, 0x9631e444015db18748d83b2a2480fe6c604140e2820002a002c22a0d79874002725d76970c80048399815d9735e6d4f281400600b0c9203f9aae0253804409a5645b8e72b000241ccc0aecb9af2866d4f2814005a0411404, 0xd0208a289280572c76d9470ef4cce39cf5feb923483b000907336ac3cba0411015d4a6d45266e5389700a6fc2080ac1240f39f7d41580002800b5d405c700ac0024136b998f28030040aca1d97959ad73826a85d68c9de19, 0xb2e6bc0aae24b87940a003005a0411404d580ae284b1db6080a38778120ac00015d4a904da8a4cdca73332e24b805001802077aae289d304db57774039be800e3d03a587f41d80002ba95209b51499b94e25cccc79401802, 0x33d8e165df680b7d15202d00193b0f66602a79401802d03112880223306a8c1c51bda4a101ef8b446701580002800c01241ccc6d40ae6e149a952e2e25380ecd7d97057aae02538a58098feeee8a140d000150009073303b, 0x27d94b0f2a4644c8c010014e00edbcc7dde866dc403b000c8991e4ec22c7721e460ee4f89ea706f34d95183b00199815aadd567f09064e0ef8780a82dca472ea191b3ef82c16800d5600801c5105008b0f2ad24005016efd, 0x55b144110260500b4c399c38e9c62ee46c87948a41b339a75a06c243d8918882533a1bce79611a4f01b3531d2367de77aa404b3e35d28d24e4fab643627a0ee33a686f34db7a2a37111f4cd82b001998d9e462904f721e4e, 0xee0aca19af05baad5683bca472e9754322246e6f02b0000b75582b35f93975efd076000159af28793b0f66602a7940a002d031101119835460e025ed407be016800c9c1df0f666644c8c0a9e502800c01001056480fe6ab, 0x5baac159b5dee0ec0002b02a7940a0030040b4d7d97808088134998b6bacf3240ca4660d5183aac0b40002b02a7940a00300514411026d02480fe02d3306a8c19d3d317b772c0c05a00015e5236bc001680002b93b3361e, 0x35ebaf7f9b3ca150c8d82d0000af2927205baaf386b52d999b61e4e0ef878f280300400638013dfcb2c1d800ccc0acb6670d6a054f2c44a216881680002a7941582dd57ab01d99835460e88698bdb4a4f31099e690015800, 0x2d80b53503b4e3b4ecb82b0000ac16a6ace000c01001ca5b894d2728e0088130288d00ec0002b2d99c35a8153cb93b3361e0ef1e4169aa4e30bad11afb39b5c9a02d00199816aadd560af386b52d9b0f27077c3d9493903b, 0x579bb52a5c5bf9481683b35f65d75ebb80808a4c8150000acf2815cdda956fe5205ab88daa3bdf89737b70807600015e4ec3c51f3323b0ee970f2814007bf3832eb35f4d0d9edad03aad56d26b1aa901680002a0af5ae70, 0x33c0000a80ecaf944091cbd06728d51983ca05001802003a041182b05aa4ac1c6e4c20920983b0000572be51024050018028a7018d982d00195f2880f02403801802002cf132a6d5c11c9492beb220ac001e502800c01015, 0x32eb6c125cb9062397f80002b95f2880f025a0c071e50060080099835460ce55edd300ec901fc55ab7f3519e482b81384720760001182504f19d38000caf94407e8301c42772ce02c890400657ca203f4180e20a98772d39, 0x460af759b32c4ad6036ddb06a4a1b00002a7974082305603a88657ca203c09014004799201093bebfcd9ab580d60d492ff000054071e5a2195f2880f3cc900849dfd0208c15812d060500180200314d492bed734a2c1c02, 0x2800c010013cc90084a6de073c605e6a04b1ca031b38160000ae57ca204a1b2ad01fa0c071e502800a221b32c4ad6036ddb469b64c80002b95f288123ca00c010018e5bad9e4440000572be5101e04b4180e3ca05001681, 0x572be510250d9569fc24003f4180e3ca05001c0b5d0b822202504f19d740004caa7130997d32b52d2e4f35903174000d49a896a2e8b4ab50001fc2400572be5101e03a059053c7b960580002b95f2881255a7f09000f, 0x4b111000015cacca8ec80ed069851e1e5d0208b2be51c3d61b2cca30040072d47cb4e6752c5ba6b7bd21b00002b95f2880f025a0c071e50070d8902ad93208c128275d0660d51833957b62d498d31a653293f2c53829aae8, 0x57cba2c8ae8000054076834c28f0f1aff3cba041182b044ba32b32acaf9470f586cb203c094a302800800a9257d612c99aca8b00ccb9c89057b4105cb82504d6dc66d666c0ec82486d1132e38890e67574000de8b11adda7, 0x4005741203f8ab62d40b5c09c016c72678ba000015caf944092ad01e9b60582d04702c00015caf9440781201c7940a0034ca414f1a9c05bb94cb82304a09e11c5b35916800015caf9440781201c79740823056bfc16a92, 0x7603d5f2ffb086b2a2c82b229840a1c8826090110028347660182091e78d1e5ed5b665ec9eb1a20ba30f586cb3bc6518f286c6a164623c542c97baa59376507fa7668cd6e9f9ea3c0296684360000572be5101e04807003, 0x57c0ed7fd91479610d654532f72f599620060064081400500c10497d07209309c8826090f1ded5b764d7465665587ac3659834764cec368146a32d5bab4fbd13b35b86c0000ae5665595f2881201c797408230560b549683, 0xa8b208e45914c364f58e5665587ac3659de328c792c8c478a8592f758926eca0ff4ecd19add3f3d478052cd0958002c365938a6a1226f4588d6ed3a76932001c4375488910001e5d020880ae57ca20480780e0460ac16a92, 0x1e038f2e810460ac16a9257c0ed7fd91479610d654532f72f59e833c77b56d81400500c101c84c364cb1022a20ba32b32ac3d61b2cca30060064bc8186d2661140a3b2676562448890d800683caf9440900e52403d5f1ac, 0x1a8cc01800010d80ae8307795f2881201c797408230560b54900f57cbfec21aca8b20ac8a61028722098243c68f2f6adb00500c10593044ba32b32ac3d61b2c8018f9068d81d9cb4912d3ef44ecd6e2200002b95f28812, 0x359516f6adb32e986c9d10caccaac36599596eb7a2c46b769d3b4ac00195f28e1e9467174181201ca4807abe359516411c8b22986c9eb1caccaac3659de23c973623c542c97bac494365086a7668cd6e9f9ea300296684ac, 0x24038f2e810460ac16a9201eaf97fd84359516415914c2050e44130488f0cbdcbd6678ef6adb00500c105932c40897461e947959950030030865619690f2024cc8000195f28e1e94671407683024a4807abeb2278d1e584, 0xcb203c0968301c7940a002003a057f8220460ac16a9257d646c21e3478984d6593a8b00ce4482bda08209adb0490da224803607664ca4495921974000cb8e22051969580037a2c46b769d3b4990011121b015d060ef2be51, 0xcae03b2881201e0ef370a4d4a8ed7129c5beba17f82d04a09e07014000a495f52b5fe000d619a30b5517400002b95f2880f024038018020020ed741203f8ab605c5a4e0b8016c726780ec0003b5d00572b32acaf9470f586, 0x7baf906ca1bdc150292280077c12b30bbb6ac60b5acbb7776e1f9e74587962c37556caced8c0b00009c12823af8da61e9e500023c5dd60076000018020034a9116388e20b400014014010009e6480425ed815000050f2815, 0x3524e80a004002a10ce0d97da23f53d34a48b2f222a4ab6624f652a86c0032901401401000c0b3d8918883dd816000da80ddd39383bb226464b75882704a08f53652c879192e9a927405005004006004169045484b1033fd, 0xdc1565f88d98b4000050044368b5f24440004409652a87a000da92dd6209c0ae4e0ee0352e9a9817ad4b64790274909a1f79ff02c001b5d6208d2e81401400c01001c9c0343bc0b0420a21b42b8e080e0580036bba753652, 0xce10d9eca1ca6c0027782d05a0000a00a008004f6246220f7677800208a92c5d248f32640002336ba9b2925d3524eb5892d816cf0c4c3d8b40a2400d9de6818f652a8160000a00a00600800c2b8e080e4000002801000c44, 0x98da04000140140101692c40cfaf3e00000600733b3c85b880001b5d4d9492e9a927408c13815c9c0343bc0ba6d99d9e1113130f62d02890036779a063d94aa0580036ba9b2925d3524e80a00a0080064c82d0420a240284, 0xd4d02f106818e5aeb35644d7db5620c8043836561c0b0019481302802a0b72700d9321df6a800d6a80ec5eba0006d7536524ba6a49d01401401001801d624b616e6acf8084144978832010da2d1b33c8b912c7f64d006abe, 0x2a09a406d5963ae12853120a77f6a800508425201e63524e86cd172c851a1ec73dd46b2ac6d500102d2e9a92740500202304a09c0ae4ec3c1de1916c25074dfe4db1fa4d08dd811fa0012e9a927405005003004007291b5, 0x2403f5324021205413ed88e59a99ed1420a486940fd0006a52ec0b1fbb5727666c3da9b6c432ddf8707e8003524e80a00a00800c00ea6d624b54942da50cf4829e37b40933e4b1d715026d91bdb000205a5d35279920109, 0x35ebadee585d6a80d16a46221a0aadcf8291b9800104549492e408fdb4000dae5202802802001d624b605d242367dd526b205aa00144802866bd75bdcca08b6aded50003f8478bb9dd02c000030040049d1a91fb95c07651, 0x2367ddf0eee000028020fe176f877700000400401eb10280280212d7bd9aa368223cc90084abeb7165cb14808823666322d9ea4b37580036b9480a00a00800c0100104609e3681532ea133564e01a1df6aeda05a0a240143, 0xd88f737b000dcc6d72901401401001802003ac496bdecd59119e46d045baf2700d0ef9f0c11c78c1ad73816c7b9bb8005341fc23c5dcde8c04a23000036a4b758e520299f377021cf8000da92dd620280264e01a1df77524, 0x7b9ad501c90a4246e908000280280200105a4115212c40d491ee8fe11e2ec6cdc89019119e6b6d6c000018020020881446d05aa13356dadfa000da8030049a93681504dbd8ce6cb3db22e971b3dee0000a00a00800640143, 0xa4250d758217b93bd01d85a86a929080036b94801e4e01a1df7eeb60434854219cce03677fd245496e4a36385974a8f670058125d600002906cf79d34e000000a00a0080047f08f176f637f80002802802002003200a19af, 0xeea4a945403c646cfbcdbc8f3f66e987dcc0000a00a009948daee6dddbdf2700d5801dcc119738e722416e3045487380d9c536e565f00043bfe9a6cfcce46cfbbe1223484000020033be3fd2f679c000001401401000c80, 0x38e01000e4eccd8783beb125a723403de8c0cf3830001fb486886e63cc90084a6a02a77c135283fb3cf774b156423972a84b7251b1c4f5a547b380000963202cbaeb89ab957280002a0800a00a4a109e98eee00193b3361e, 0xc2184e37c6e00183e305e8c7f25e3dc7992985b0b000cbb0fe87d1199332d8660988f7d68c622cbf0c61a60f8231831363ec871e321000ad95fe23e0e0032c0f81f00000a82002802928427a6709c0001401460b71823, 0xc46b0479b799562e596000cb02e45c800c3d61b32e6460928e2c70b92eba585ac14a4de59600065ccbf0c61f642c2d85800d0fa2332665b0cc1311efad18c47152f76179a58963f64192b17306c14be17ae2fc978dd9630b, 0x48042535015aa877c1059790109e51e1ede32c6c36eb1b3997325621f0c1103220b73731324f35b74b383b2ca67670d4375b75bef0fb0b0949ba464d70fecb0002c1594e2f0f800cc987ac3665609c1e51b2c6ea9452c30b, 0x508366dc946c713d6951ece000028801401400c01001c9d99b0f077c6f36f2a6472c261f67ecc8da08b758005099aa8942e11f4c7678000ef8789a11b1fdb3f1b8001fb4868801401400c0170030465ce3ee304408f831e6, 0x5d4949bcf0c00005005003e16ba61c623c5485548d63e100000a00a305b8c1182238f4400200300400727666c3c1df1b9c8d0137494143917a0a97148678f7b830001fb486886eb3cc90084a6a02a77c13528ddd2c572ab2, 0x609c238653338bc3b7a2a16b6c2f1184b5d43ce46f0f0960032c4a09783a387800b75c3b870006ea05001802df268148cbec461fc2548ce1c0030f586ccb9918270ce1dc3000375b7494548e23e1c00332e1e947bd150b0b, 0x5253cd9ec72db8521ef32c0003f40a00a00800c01001a434419670030465ce3ee304408f831e648042535015e06ba2aa1df04191ecbc2790128f0f4b1b0c366b120645a882dcdcc4c8f9a79c8ba59240121628ff997320f8, 0xc54a0535800a594cf80710e00001badbacb89464362a53bc40000b2e1d88e4bae6e1c001640b2c47c3800700920a8552e2ae180015e2c4c55c000001401400c00eb157d0b75cc2700195f2881201c05005004006008009fd, 0x3018aa7b29d50321a7b00000408013027b97c30008038e55500a26be00dd6dd71033b21940e2a0952de470854d60000a00a006004d8497882b20c462aac6a7540c86e000035198831000001801983c3b80375b7491135c86, 0x30465ce470356ab6eaa16184f1ca9aebe67b55679dcb48c88ec2beb049c313584ae016e8ce99690c1280002700400401c7204c0800a4f66eb6e8cb48653a913154be0942164704a000050050030026a38749787328573144, 0x9e2099424804d60012eeab3f84800a00a00800c01001d4cab425bd904408e458fd000a13355c10960000a00a00800c010011fa12f2b80ed06cab2b651a203cb0f6f102403ec326d3cc90084815cb277c1002604ecb294583, 0x14010962067c9c4c001b5cd4ab729222501abcfbaa49dd4bf33f120004d08d8fe2af50e93c4435fb0ec096ce220034f1572ae0000a00a00200c114285080a0259435d70f116d50d87c40001fc2409747ee663cc90084815, 0xeec8991ee355b90c90714e2d682ceb75631bd0480cb96927dad8cc4dfc500001401400f8ac3a931c5b8b0008b0ba4a05014428b291369df7c5800458278b856e501a448b37db69e2a001331e720d4078a000050088fe120, 0x647b8d56e43241c521dc489f9c5ed059d6eac637a0901972d24fb5b1989bf8a0004cc418f2501e2e000da948c8716174940a028867e5226d3bee7e00002a034da9483f8050050010070a3356678179490a2cbc70518d9e4e, 0x60080082204c0a2146e302b3bd4266ac9c0343bf1036652388cdbe25c4e38aeb28d8e165bfd888f9297e67d8702cb6531b03c523f825e280000a80d36a520fe01401400401c28cd599e05e52428b2f1c1463679383bb22, 0xcd59119e718d7c91961f18000ab7559fc0280280200300400677f188e408e1428409650d75bdc8788b78c80055baacfe1200280280200300400735644678f671c823c5322cd7f18000128daaadca49af559fc24005005004, 0x187c60d9948e3399d9e3de0470a1424802866bf28543237c600001401401000e5590050cd7bdca5dad78c80055baacfe01401401001802003c6410effe311c811c2850812ca19af5d6f735ad26d0a46df7718000ab4fe120, 0x19a9568140147f371eab2400100180200212e3914335e0978d6b4e36f8a6d9fd3c646c7f525e3800082965a6302f8d800a8646e6dcde2cbc680004a4d7948daaade29c6006815dee09f8a00055baacfe01401401001801, 0xe4008e1471ce420000a00a00600800e208e5c672272000187b271e6480425354f15caa138f800e2812935eab3f84800a00a00600411026851b8c0aa84c9d99b0f07755bc70d9f1de0450cd7f1ae3c0035a96c8f30ba98f1d, 0x2403d569e64804240acf104f9aa396dc290f78250000947f09026be29c7b8ff21ccc79920109e07bb8829df4d600156eab3f80500500400230f909b3291c6733b3c4caf7a05823a63b8f90800186ab7559fc02802801801, 0x183a9a9b443dd04b4129d02d776cc343f35a9ae5c4bc19e0b287bfe336a3a4402c00190d35eeeabe8f5358006eae211ea3d00190f236f456cacdaddb14d1bb8001e43fcdd53580002802802003004004251203f89af2be51, 0x9bd0d8b90217e30d80040b3134921eaa49f14a8f63fe0008710d982de594b218c3094050050040060080082204c0a016cef208a9096206a81491ee8fe11e2ee3ca221b397e76d39ac050f23eedcd56d5feb2364593a36acb, 0x8dba9a9b6856780b0000c386ca13356d586c00096814015b332900400600800c368da08f3e3e87bdacf7b5e0c8e5c86cd1786c00096e521869775368190008f380d97fccf21b6e986c003290d9ce04e8618140080072233c, 0xd02f6411f1400030c0a00a00800c010010440a37182d5484b1035247c8f747f08f27591cb08d98db44b356ee00194861814014010018020026090da1c059b321b6b6043bfe9211b3ef11df03d80465b0941439010e1422cb, 0x58023c5dacbcf7c88006ee186050050040060049d1a94bba99eceb690008c108d9c4125ecd2cbe3e003296ee1860500500400600800eb125bc52368237bd9119e71ed98fa23016ce28000c3eb58c1c78000140140100093a, 0xd6cf731b821d6a80f283eed0a0b000652ddc30c0a00a00800c01001e29c7e36823e451c8d99487bd99f8c928406fd766670ca14d07f714000008008038da08f290c302802802644679c6494203208f73666701b27b69a5b9, 0x1400c0100104409a36a84cd5bb41dd29a48a8391800187c7d491213044e92eea686536c941342377d39100043660a9454020a78c8d9f79b73f723f1f00030c0a00a0080072902cdddc50cba84cd52037b6d52866bd75e4e, 0xca936cc3e472c3b3f678004bba9a1904b251c980001401401001802002f663693ae4a0000a00a5254a082ee657dbb6a2ee60000b06184a028028c121b439c7c90f22d01baf91eccdf19509414326846c7f581e4800061814, 0x3c68f356553e40ad793800dcc0b0d4a5dd4d0cb77e1cdde0039202c02802b9382304fb8f736e60004b758ecfe480b06181401401000ed87bda032233ce3d18366727001c90160c302802811026dddb8f6de37dcdc9793510, 0xd9e000250c3059b3f736ef32ea13936eb901440a19afb2f3749a0fec3a0b0006e6d9fc90160c3095c9411eefd01443939c7e0dca26e9342363fb6f6ef0004a323f20538b8394000e49c9411eefdcdb3c1604add6ba29bd29, 0x60080082204c0a37346ddc391cb0e6a9efb8400182d9e8710d814014010018020024e92eea6ada12f736f6882a58118278f0fc0926eb00005005004044098146ed05b4a4961247fbb9800014014afa94eed35809ec2681, 0xc3d93b77f0602802811026051b8f6f82ddc281914c49e480000a00a2746a52eea6dcdb3eb684be41c9411f0600187b274b102802802003004004c121b439b3f75ee1deca10f6c6d047c80d9948e32f799e6ef00187b274b1, 0xc9d2c40a00a0060049d25dd4db9b7044190008c1282752d22376a3ca6fc900061ec9d2c777f06e49bd94219cce0b44f6a96e4ba0811f27400afaaa7202c5bbc002961b20500500398d6109620627e58a7ac41451c9c004b1, 0xd41a7b36ea150e67d24290532992972432187a67a10c000128166efc3d93a5881401400c0100130486d0e724dc3c9e4072850910636823e480015aae02c5b7794000c3d93a58d975a31370cf270008710d9820940b377e1e, 0x84f62c822640580030f64e96320172d97c327a4004b1c3d93b77f2802802811026051b8f6fed4dc267c007240940b377e1ec9d2c4018020024e8d4a5dd4db9a4028433836792a9c0474a36c4722427f55910c2180035266b, 0x197406a6b1140400308da04cc67c00014015bb591b2218393b2900300400638e3828d90f2343b93061b8b13d6cb5b37d99b631709b4c7d4044300004a0280281661e96393b77f24219ca0cf9e95099c1688d952dc9411e20, 0x35a67ce83184871f4cdb88de8d6ea6a6721800191b2218393b21e463f880a24717b40dd58c6f46b753533a430019399164330c80933106a02808001b5d0403556e4e0ef50cfb91b644c8f21e46b41675bab182d7bd048201, 0xddb3be9cad4c7090c00652c87918160fd55baacfe12009405005004006008008c3e3008813028e27c4371bd99de6cca4284cd5c47894db8e31fd75946c70b2c12bfd7c91129cd2f429bb733ec3646c8b2740b2d83069890c, 0x1faab7559fc2400500500400230f90822dc6f654271ce3a6cf8114335fc69240000583f556eab3f8480250140140100090c01a90c11023dedc80ce67036652297682678f7886000ca405005004003b8deca84dec09814710, 0xa2f37ca343d35956375287000a586ca843047f2632b2a5172d1e248000608fe1b5ccd944e067de3f9f890e7f9b7b6f1b90c0001280a00a008004161203f9aad568fd2189230f4b1c9dca3881e9e40a1011bd90580008602c, 0x1119508d8fea49680001fc0586d54851043660b3304a028028018020020881346dddaa1294d372490ba6fe475320010d9823f80b0dae660940500513a4ba43258ee6901b31426701b2a59246ac50f4e1480003047f092200, 0x30b3c6f01248652c46cab298ca40001a92746d73304a028028136e6ddb2c76dd373818dc82cdb520000161b5ccc1280a00a0087f0c121b5214414ceccb412c4f4a841b2a5924287248803239dfa507f5593e605a09143800, 0xdf76fdb4a0a66e0033312436a700a8b37380000d493a50e0b0dae66094050050040060080082204c0a1eceed5094dc82cdfbc04909fc2e8de61f6fa7d380546fc299000974d493a50e0b0dae66094a424028452ca7294537, 0xc463cee14a1db00009d1a99b799332d8660805005666dda080da9fd0463e00180298908ae162307254a822097112303fa09001a8c1c8390006a49d664cca00c016fa1e7a324eaae0522c06948db840022c2cc26b8aa8c2f2, 0x5394b07c71a979310799d2c47c6800664ccb619821b53fa4e94e01400802800bd9b8588ca950442a7828c5ab0ffc680013a35336f32665b0cc13331859e2490da9fdac2050056ed0406b0020017b208c01c4192ecdd049d2, 0x30a6b0020017b208e9c1a91f000c013e888fc6a2c1b42933138e71f5e588f156fa179a3069092053234d9000d46cecd90bc93e2f0005a9aee7878f800b0cc1188ab7a08e2d0aefba31c700013a3526d69c4dbcc9996c3304, 0x2f676c1b2052824e96231e770a5082900158ac3304d113c40a004014005ec8f800600a2c1b466f3121c71ac478ab7d0bcd183484902991a0a4002f22a5c7f8e71a00199332d86609a200a00accdbb4101b5274a72961fd, 0xe331616b6f95267e282209001a1f4468ad198b312e8e5efa4315293001c7d49dbf3648240011e3f4d28d9000c478a948a15ac62f00013a3526d69c4dbccc616b1664ccb619826889e24914e52c3fb5840a00adda080d6004, 0x66fbe77a48da087bad587fa30bdeecd98494cdc00664ccac4549a915acd96bba3391a00332665b0cc10050048b0b328c6fb0feda5f4a3366e0012e93a02801005001900a11ec82300600a45d86609586788bc5e4748a9209, 0x8fe82623c3866f88f15311df4a456668c6ca3cd6b233943276bc8d291a0033325d900a594213a30b3c6f0014014011f3024002f64118028fe00e459243596fb32665b0cc12b0eed36aa733819c1f0bc8e9152e3307262039, 0xb560001666650e9754cc8052ca109d04a3526d54e53730b3c6f0290d566733852c3fb4e00a00a008702588d9ac48b5f30242486b1595be5b6518f6664ccb87ac3304947a2378d61dda08000bd904600c014dba620a645c90, 0xac56fb0c22d5b6f981248d37cc2d90e235edbeb1868c60f9a5895abc5cc83132af9171fd6b8bc5235e223d6346870000664ccb619826fad1808c01aae55f6fe4b9a81e770a50aaf000b596bb9eb7e00183308c4d82b17af5, 0x4680029b905a524926fe4785c61f6fda04680014382c36b99b32665094050050040060080093a352975486ab5332014219cce0a59eca9ca7008e9bd2cdda6b0c29fd0413c6b0de024870251e1e962cbac36881b2ac997b04, 0xc6f37494647bc13c54e212a593ecfec8d0004909fd84532000e002c36b4411a6660947a6400882866becbcdd2683fb0ea900007014382c36b9982501401400c0082204c0a371c28ddaa129b9054684826fde027f0ba1da28, 0x88f6fd85e2a5d4b050ab8bac7bef0e800b0cc11792e96eae20f06fbadea4cb1d1e69485edf8001b331ac8ab2b400006ca9647877d004c6b96ac8b50002e4578af000d49a78af16aa2e578001b5a2199b28888cfb9fb3fedb, 0x304c1148d6fe4000332665c3d6198270736b2c56d9fd947c2dc46fbc3ec2c150f3ade8cda5369271c700038800600a50ca00fe0aa4602a000cec1502a00005005004003999003db04158aaa664ccb87ac330494600e20be8, 0x962acadcadb28c050050043faf981266640158400bdb04158aaa664ccb87ac3304947c9411ae8007c1f0ef1cad525edfb0bc54ba960a1571758f7de1d000050020015d36ff903f7b7e002c330432edd6dd1e0e41c80001a9, 0x14010da96a3399c35652c3faf98122b2b7358400bdb04155263e64ccb87ac33045a328f928235d000c015339bb87645c908ffc23906f4542c2f118bc5d4c45488f388ede6b1f0f2048ce8550a001be5c4655341c80001b5, 0xc3d619822d1947c9411803e0f874c002ab3925edfb0bac6ba960efb7160a800664ccb87ac3304e0e6d658adb3fb28f85b88adfbec79e1f054c2c1500004005005004006f821c447e398740066652d2c46c95e40158916814, 0x9211ff84720542c2f118bc5d4c454889488f58f87a33af20a80002c50e7011a1b5a20a40256665326733829691aba25896aa6f682850d9d594b1595b95b6518af200ac48b40a00a0087f5f3024ac2005ed820aa931f32665, 0x7b9ad70811b1fd498f48005200a94202a00012816666380a6548296ce0670dad10468a1f326650280280200300400792ae80472370f4b15a36186cb042bc5aad06ac4014b1edd54ac47f55902045af9ab0db9048b6c1548b, 0x4f1c816b3d048f68160000940b3331b550e70015120d567a54219cce0a597429ca714de961fd4692c6415f65654b4922009e20a800088a663f85dcfb468000156ab2408d0e002c36b99825014014010009e9900220a19af, 0x478701ed1e9d620963902c00087335229d67584f4800caf944096a635203f4180e02802802003002414f1a3cd32f681202505b10d031c00000ab2be51025a98d480fd0603825014014010018020034de946ed2427f5492b2, 0x1c4215fa290000cec710e200195995657ca387ac3659c478a859281588e2143800d3c5b8b7000caf9440900e02802802003004004829e3478a71ed66a04b1c8e000005595f28812d4c03c07014014010018020020b0829e3, 0x2d736e1148d0730ae23a907d8862852d2169896df800cb02d05a000af4da54150a00195f2881201e5b80700200200c0a00adda09e3933d30a6b30f4a3cacca8022f22a40e5483ec4088c247458af4da54148d00005002001]
private def sub_c_0_3 : List Nat := [0xcac3ca60cc49b708943952072bc9483ec431429690b4c4b4280001401595f2880fdda0801300101c04b5300200609e3933d3a3a0f5f16e00891b1c92c7d60924313b7e6b6cc29ac3524eb0f4a3655958794be978a1d791be, 0x334617355613fa008008274464ea7896e009a0c963eb0491f010486caccab0f586cb200e15c47a146f8cb180ac78400001401595f2880fdda09c0916e009a0c963eb0480396d93b67a098101d130a6b0d493ade387a51b2a, 0x3806a72b32ac3d61b2cdbfc21234df196c5558d621803d4dd61c9a891a0000a00acaf94407eed04e048b7004d064b1f582401cb6c9d82604074778b2acac3ca60cc49b708943c8d91a00007657ca20499e81401403f76826, 0x9e35852316e2487f511e39b0e4b1f582490d1f2469d0c54a0562563710620d842bb7e00007657ca204b5300200200c0a00a01fbb413c7267a098cd185cd5584fea233a3a0f5f13a9e25b8022c348d8e4963eb0491f010486, 0x28028020030028f130e997b56141202540d10f0e8003047f0fe9e3a518400002acaccab2be51c3d61b2c80f025a0c0704a028028020030040049d1a9d4c0b0fe2ad3814df769ac30a744cd02004c09f42472d7d9a99eac3, 0x140100092d57cf7b59eb9e1e000071053c6050050040028f1ed025caf9440781200600b589e98e5c200004a055a0f2be5101e03809728028028fe1824394414ce10c3b4de946ed30a66813b2cc3e00007510caf94407e83, 0x1c04b9461fc3a0500502304fb8f76d37e100032be5101e04807014014010009053c68f1ed025e11c3ce071c2418770e800caf9440900f01c414f181401401000a3c7b40978470f048997418033917b75f2db887c7000014, 0xcb865940d33ae87ab920000280280180185711f8e7210015cb2b32acaf9470f586cb328d792e6711bed40d74430d2ab215fe380000768311d95995657ca387ac3659de23cb15287503306dd4f650e0001504ad0795f2880f, 0x400af9040220475ca3924611d10f59d850420928a70c7e721a3e287e00e2140e2aae9c84c428700003b41adb02802801c430420044702490c011f9d14ae595995657ca387ac3659de23c943f21e49c3a7b4c150e001bab88, 0x67a7a5ed5ed048b6e2182b00012815657ca203d4c80ea21c2341812e5187f0ed37a50614cd32c6580002502acaf94407dbf53203a88683025ca30fe1dcaccab0f586cb205005004006008009fd44688373d28b22b6ccbee3, 0xca203c0968301c1280a00a00600800dbfe5187f0ef08057a10902ad8e59ab226b35d14defb6395654ac922009e20ac005bfe100a825683caf9440780e025ca30fe1d0280280200300400688287056cb0cb9c85d0bfe396be, 0x731d5483ec4307e247458164da5fa6fb7e600013826040050054470054b20e49050f88f1529d54b58dc41801653054380004e0980a00a008fa0104470026f8b5839983311483ec4307e122458164da5fa6fb50e00015657, 0x40744e065665587ac3659de328c7944188efa143bf3c478a94eac4ac6e20c00b2982a1c00657ca20480796e02802b76827009a0c963eb0480389dea600400401c7267a098101d1de387a51b2acac3c8df16b9833121150a, 0x7e8000138f2028028021be073306624db2a4a41f61ea460fcdbadb154afd0000140080062c0b26d2fd37dbf300195f2881201c03cc299ad4c0080080302802b768278e59a99ed614464ea7896e009a0c963eb0484ecfe826, 0x58958dc40b2983bc0c04390720000100100609e390260403c80a00a0086fa60cc49b7088a9039520fb10223091cfcc1c8009e20080080304f1c813020b0d964790140154b20e4907e988f1529d54b58dc40b2982600d4439, 0x3a067715563311104d865a710b1016000caf944078123a3a0f536be01c614cd00200200c0a00adda09e3966a67b5851193a9e25b8022c348d8e4963eb048b6c9d9fd040700d4e5665587ac3659de23c943bf407388f1529d, 0x2cb29baad5d11cb351c00000ac1565665595f28e1eb0d96407812d0603825014014010018020024e8d4ea60587f1569c0a6fbb4d61853a26681002604fa12396becd4cf561cf1ac2918b71243fa88f1cd87258fac12039, 0xb0d96479290710911baefb53b5d1964477c30e5183696944e14800030078299b2c00005005004002f6c10003e1d3da60a90000050050040027f5593dac7209277a870000a81604ad0795f2880f01c04b9461fc3bc2001802, 0x39005005684d7db8c1102bcaccab0f586cb3bc651804a20a668a16150f646c1a005b6f6eb156104091b1cf0c52088c15800028028020017b6082b1554b0d96401c43048a438019d710a400001401400e21824008005ed820, 0x9e659015800028028018020021281565701da0f2881201e0b39461fe11877421c032e721742ff8e5acc15920bed8e55952b2488027882a0000ab2be5102403c2568301c0b39470800400401e1fc3a700cbae85ff1cb59b3d, 0x439b8321e460075998c16bb7783aedc3f4589aebe4583800010e21b678445ff5591b21280001401401000bd9509200146eeda9b7f7002c0006a49d02a02802b2b80ed07944cc1aa3060b8e500fd3009277d393cc90084ce0, 0x208a9096206a48ff5eec5a11e2ee3cf041b2cf2daacb3811de4899950ec6100dca87f684e00006305aee55db3ce8b100b75af916100800c9cc8b08dc957ea1c0000eca4411030140140100092c7ba366da9b56793bc96a1b, 0xd84b28e0000ca4039030140140100092c7ba364824ef36a4b721803acc5aeed9864d70fcd6a6b0000500502a04a0b8da80e1fb93b1b87701ac8991a1b4bba990e6e0c8d90ce6e5204e08cd493a00800c0100125b0d81402d, 0x4366d52eea6439b807ee46c86737290270466a49d00400600800b2364593806877c6e12a9b12d86c700144ef05a4115212c40d491febdd8b423c5df04444366dad395969ae3bc91332a1d8c16b3a176cc343f35ae237a544, 0x1b223edaacb36b9111112de091e45dcefc9cc8991ee0c8d90ce68030049ae3bc91332a1d8c201b950fed0a010015998c60ec2494a9fb5b5689ac000140140a81282e36a0387ee5204e7000aeeb3800000a00a0540941700e, 0x47a9a2d0277fb3bc96877dc03f72364339bbc8d4803accc60b5ddb30861aafc3f3326b687b8852033c6c6f4567336a0b5bb622b4f81e515a0032c0d81b000148ab6710a40000140140b806e5201c41152206008004963dd, 0xb6ab2d00cd8a7270c56d918ef620cc92750ee21b2b182d67437a18430d43dadb64a890fc678d808db21614cd8f5b29a0e5319c2bcd71419b80b40065819c338000140140941700eca44112ea06008004963dd1b36d49d1b5, 0xd4c0b016815dd60b0000140140a81282e01c4e811827ca46d52e8fdd4c0b10da1cdc07032364339bbc8d480400600800b23645938068ec0ef8dc2553625b0d8144ef05a4115212c40d491febdd8b423c5dc79dffc11110d9, 0x4368722082615b93b6d815dcc2b4000140140b35300100687216e444ba86e20822dc03f71013a0558783be3705ba069b0ad000660d51834e2a60ce53411f438e9ed72500b40013a0540500502304a09c1700eca46d52e8fd, 0xdb7938568fd059a07836f7058000568fd4ba0500502cd4d8809d02a00600800e1e0ef8dca0e81e291cb351ae000660d51835303394227186e80ca080033060cd52983960b6782033a6338000fd4bba98161a927405005003, 0x27e54688c2a4fa0ac0002a2740ad2e82cccc6d66b1983066a94c6983522b6948fd000054f324021209a79c8024274d425cbd582b4001a92740a80a00a1fa6bb276db058660d518305c72b4c02487b3be705392120b0001ae, 0x56004010033040b236823cf8b001600043660b2964ec3c1df3302b02801005001cd4a136aefd900f70a182c0000a80a00a0060049d02b4ba0b3331b53306a8c182e5300907e9fcd5674e782844e32011402204d40f6fde0, 0x280281502c05c0950e0fd43672cd5198c9d8df0f077056004010038db6dc11292d99c66fb92835c0000a0040140059e1117bc3f40064ec6f8783be6605794816714ddc65f35284901b557594335fb6ac2e5048d70c16000, 0xccc0ac1501401400401003c6e0b0171cb04a6b96fe6a508700a19afca137a3912d0580000a00a05c094d519830601000a4253080cc3e8286ef78a41c00000500502a0580b812e6600800401a1c35d9aa16bde2906b800666, 0xc3d9490a014015b8c158010070a015646c86734c21ae24ed96b65682d6c6038d0194b2e98e8cc35c0032182a30987b29214a5e050056e305600401c28c8c736cf4989f8d94cfd682d6c6038d0194b2e98e8cc35c00327077, 0xd868501d96cb026ba244fb875c5900d3930cd96b65680e266ce84d88fa8081d800ccc6cd56d2f2907f191323c9c804b5b18485675baef4120d6e64cba4de33100800ccd99d9164e4dc79e80a42000c8b2756c27c79d00800, 0x4b9a94247238050cd7d43ca046c16000059aaf332ad3f848191b221d993b0f0770560a80a00401400401003c8d90f296f239bc638802804409b899483673be146e3cd4a1388f128e31fd65e3828cbac12d2f7fb111f2667, 0x5794a90eef077c5377284dec0ec0002ba420b377888ca40500200a30486f6783bdfa0877b6ccdff9c1422963da3669315e2367ddf003b001bf75b03b0000ac1501401400401003c9d9983be1e0587f156eab0760b8e5adf, 0x3542216fe6a508702cbab8adc8a01d8000540ecc182b3306aaf682c43886c4402602a66c44000e47b84cd8000280281503b05c0950e0fd059c3d0d983056660d55edd31440e5ecce324a3565a2df14a7382d115a2200002c, 0xd317b412088bbfad501a1b4515bacb93f9002b67982204d4a76faa058e9f6da83b0000a81d9b53546601602b52c221425e611000016296ce00a81d9b53060accc1aabdba628859727e2b679d294002200002c0560a81d983, 0x2a60cd52df508aef5aa28add65c9f9d3a060540003bd567f01602b0280280080336a0577b67050867365c28e03a08118fd02a0001d9b555baacfe1200580ac110264860540a8000580ac150140140ecda9833306a817510, 0xac40ac000151480500200a003a97373d904600f276660ef87b5323b28f4d35a64485a0a8000140140a815815cae03b41e51306660d502e39403f4c5ed0493be9ca4021279a79d102c8482700150000ac1502c076480fe6ab, 0x1100034a688076000158151480500200a003a97373d90449764025c3380a94b02300400f5323b84faea3944167a88cf482c0000545201400802800ea5cdcf641125d900970ce02a52c08c01e5236b5b46cea6d051051422d, 0xa6736c14c7f92082623c3866f8ab11acc1e6c477d291979277465631a42c119d79052000018020020a80a8a4cdd2ce58946a2e4909fc6f04199332e1eb0cc101def1028010056a57b208811c97917b60d41bec463cee14bc, 0xa5d11eb194a0520000aa5c1480500200a003a97373d90449764019c054b8815a9c9672c77e49e56400c010d99a5aace71fd52c579f30248e38e0a35172494b4c293f8de080b8adb05999332e1eb0cc101dcf0de328cd4823, 0x65f86015296962364af664ccb87ac330493cacb7e03b9a5aace71fd9e128d7102300400df30248e38e0a32dba2e5c49f9248df4b4101851100a4df32161788d7b6fac61a3183e696256af17320c4cb5d57daa8fe9805e291, 0xcdcf641125d9006701502b53934b559ce05260ccc4f00520000aea5cdc29015a9c028010050017b20892ec804b8670152969672c46c8294508b6b10290000b00aa5c1480500200a003a97373d90449764019c056a7259b2e, 0xdeca716fae528f4ccd397f32baf4440000540552e64eccc1df0f23b05651e9a02c0000545201400802800ea5cdcf6411803d69910d9c2d0560000a8a402801005001d4b9b9ec82230fb301500002a9705201400802800ea5, 0x28010050017b208c010034760ad7ff0115b6e29593f2c44868a47267a3f40002c110a581502902a97352e6e149948daecb4760af808ad98f6e09f8bc001ab15f52e15a0001602a0520552e0a402801005001d4b9b9ec822, 0x962364af1aed5674e961fd56470238d550488b5f30fd001bf17166e1498e0a352da2e490e000052da97370a498e4fc925b835c0012e65128f9f699e7e0ef9ff6d99b0000a40aea5cdc2f16f8a45380b0442965d0b881525c, 0xd4b9b9ec82300400e3942dd620a800015d4b9b85225c0520a8162e25d02214b0bc538b7c7ed975a3550cda004760ad7fdb8a5daac1480005205752e6e178b7c5229c0582214b2e80549700a004014005ec82200400c7e99b, 0x5640b2959ac91b6f044000053a0c0ae57ca20491d82bdf8038078a402801005001d4b9b9ec823055ace13e39259af99e98305d3c0f48242cafac1700005395f2880f02a4910009505800014e57ca20480a8a402801005001, 0x1d95f28812d4c0a99e80fd660b3418154760af7e0a402801005001d4b9b9ec82384f8e55929c5c40ba959acb782201c8390000a72be51025a981581547603d71683df9a97370a401ca700a004014005ec82367bace13e39, 0xcaf9470f586cb205752e6e1480394e6830248ef5302bdf803c0a004014005ec823055ace13e39564b881602ea560e4e862a259af8c2cf12dccf6b0a237d609376820586088010038f92196228171158cd818885622000029, 0xcaf9470f586cb20481581547603d71683df9a97370a401ca700a004014005ec82204600f5302a67bace1382cd7d8e4962b205d4acc2eed9e35841016e446fac120393a18a84419dac6622209b0cb4e216202a0000a72b32a, 0x80545266ed4af6411829cae03b28a9c01e0497102a5beba17f82bd671c8a46dc7bc0040002901d95f2881201e05752e6e054b7c5229c5c4ba17f82b477a0f7e02ca56484feab29e14b71c88ec7058af402b0000a72b32a, 0x1d993b0f0773524e81182504ef2c1482a056003510620540034fbc805200011028028024033eb01402e0081500118e2180a028000fe6a540dbaa95003000cf322651cae5b13918c9bd49096aa4c72008000030040040a00a, 0xb7776e1fa2c3ce7962c375566adad88590006d75300e4bb948d493a04609600c203f9aad56821363176c5a841b399d9e18981a7b0884f208a00336845072003378610660035005905c0034f03305800000806013bc991b22, 0x170103080000399b2761eca395d2ea1bd4c872acb3c11fa94fe6371773b70e12de45948b95515966a529803cc7bcb21e46dc0c8d910ec0ee4e81402204c0541282b0520b0170337fafb41c8458d115803aa4a81ba18c16b, 0xccd93b0f651cae86f5325d4395659e644d4a7f31b877353c8b29002a6823c5da53aa33b7318032e5870968590c21880302b88efac108590000077964ec3d9472ba1bccc872acb236443b220c2b04a09c170290c40000380a, 0xcae9750dea64395659e077c886a7529fcc6e16538e520054d0478bb9db87096972aa2b2d29803cc791b219cdde5b8191b221d84e81402204c054128290580b819bed7e20e5114688aca9135c7792266543b18b954f844000, 0x3f9a983b84ace087353d24a68b2d52644b86ff896888001a97271fcc6f87b28e574379990e25dd4c1dcd4d59c88cf02ca71ca400a9a08f17694ea8cedcc600cb961c25a2203086200c0ae23beb04216400001ccd93b0f651, 0x9bc5c89408fce04e8308fd00c0adf5c470423f400001ccc872adef2c9d87b28e57437b83529fcc6ec8d910ec88208c128270520b819c2c8a2084023ed1fa000fe6a5ca395e4ce391780002ce4ec3d9472b8d9d4a6a73325d, 0xde41286c88817694eb580359756f220bc25b378b90fd0500881301504a0a4160577e2054006a00ae15c004de02a5c80a800ca593b0f651caf9982c8d9d4c8712ea1b1102eeb5acb35294c01d5bc881df529fcc6e1285e12d, 0xca395d91b221d81dc1402204c3d4160577de0942e83779b1c8150370019ac1b8370019bc2e85d001a7de48f5001322860881780032c0f511000000859c9d87b28e57ccc8735325d437b83529fcc6ec8d910ec0ee6a49d652, 0x3f98dd91b221d81dcd493a0b39c00af223066a8e582d6784453284a9bd02c5e128a49678e9d883ee0dc3085788f104108200543d40a8000022f191b221d993b0f02504f0fa230210543d42b800003999490bc3966632761e, 0xa54b2cf64431fa00328e5743623c5da53aa200d658141fa0033583a074000110283f9a94d493a7a001002c010b2000110283524e8048067a0128001fcd4b8783b8bb3ef4901b80000393b0f651caf9990e6a64ba86f706a5, 0x3ad0f4ce6374bb99b530772746c43100900cf41e5821380000fe6a500e02805c0136200000ea53f86a729015c9d87b28e573ad0f779666437a992ea1c3395659e3236443b03b82804c1282c8070740a4128fda487dd5256b, 0xd1d73f7d885c05161c5aa33cb84b460d63ce0032c0d61ac0034a6893ca0019d89d13a0033364ec3d9472ba1b4395659e0628c402831000d4a7f31be1eca395c3ba723194aa922a439c0007eea53f86a729015c9d87b28e57, 0x1f0214b350040230465ec0a8c3528c0888995f8320678b18495edd01abb287c8f6cbc32c0033b1ec3d80033b1f23e40041eb167a77a09e71184a2c05bb6109931a0100153a982633d2000763183a027477e9398b51b488cf, 0xd48194328000026a49d6a5c9c7f31b8779b799b5361eca395d2e8153383f4e0023ca4758e706200c0261eef2c879190da1cab2cf3226e0644c8deb3a325b2670e6bec7362dee3a848c94c06524d4f02a98bb43eeb2cf3e11, 0xcb03e87d000d29a5900800cb021c438003f86a5910153a151877b2363199b2761eca395d0dea64ba870ce559c89b8352e370ee4eb090cc547269c58cfdf773cf38003524e87c085198e22e7c9a15c2b80033b15c2b8006a2, 0x76990f230cb39b871d4253a4962dd1d6b597b831b93a6307404e8efd3b382a369cd342bb0145824e79c43970716a8cf2a0110d73cccd5730912c37bd7405b29442092e00037dec9730824000fa1ef97501000cb03dc7b800, 0xab516057000cb03c47880083d09aa705b13d848f3800002703336a6c9d87b28e574ba054ce0fd0466a7291d639c18832ef2646c887621c06e86c04d59c89a94fe43d00cf5896b3c0ef2660f00b88e08014ebec72919ee80c, 0x3ac73831006013a94fe43dc879181ba1b4395659e644dc18dc3bb226464e9eb3a325b2670e6bec7362e0f4ed48c94c05bdda4911c65ba8018735da170c223e0429e71e2223090cc15d26b7a0d4a30598b7d179fa9fcc238b, 0xd4a7f10d81533818b9127102a000d4e4e06f99b0f651cae86f5325d438054ce559679913529fcc6e1df291d61fa700119ce0c4024030ae04311de680a0164b603062000007336a6c9d87b28e574ba054ce0fd38008cd4e52, 0xc9d87b28e574bb99b5307735399f58eb4c747585766ecd5266956424a69cb538cb00199b536be02b93b0f077274b0d23062c7251d5252715c0012364ec3ca000a8773524eb1bd2a9d6a905dd240c40032761eca395d2ee66, 0xcae3673863a8c0cf11dbfe3800009d0fd3530f6954f23d85c00023b222ff8b300025881a790fd0000572761eca395d2ee66d4c1dcd493ac88cf0666e9a6823c5dceb1980033333cca593b0f651cae1dc09a5c0044d066000, 0x188b000001de594991b221d8094139ce05279c00023ccd9383be1ed4d8e80ae51cae6a49d0d93819101e9891fb064028337a170ca31ce0019ac1e83d00193b0f651cae3640ae66d4c1dcd493a38044496ebe58670000651, 0x646c887602504e0a4e7243ab298f2233c28e9729a1ce00001c0500b08a98c0000104bbc991b221d809c14823ca40572761eca395d2ee66d4c1dcd493adc15672233c05cf641ac60026970011344860034f03506a00241c63, 0xc8cc8991b180fe3bc67d22be25ac831688b145e7046c1821bc333d7b9fbd131b8bd949fd016120cc0037a288d90e7931800646c88761d2147316e78cf19e0000400985a90c00001c9d87b28e57ccda992e877ca58eb706f2, 0xb9ea8f7db8b8b0192c646b4d019000666d4cc8c37c58160e237ddd0a464983780045801ad95f220e1bdffe120a41bc006581001bc00001ca593b0f651cae5cb336a61b28b0033a33524e9e812d0ef9c374cdb02a3f779643, 0xccda992ee52c75b8066559ce1ba66d9ce4860546c8fd38062779643c8cc8d910ec25affa05efc967a9d65d5b42878a7f9282e549916006094f79e83a37c2ea406065040ec814866c223e0e90a398b382a30d40de3c444612, 0x8a00329015c9d87b28e574bb99b530773524eb1d6e0199564c48d91fa5983200701402e029103d93c8320002740572964ec3d9472be66d4c9743be3adc0332ac8d91fa19161e42429aa4320000026a49d64e0ef87b28e57, 0x5973acfba1402802403413018f64115277b84b4b93d602800000e66d4d93b0f651cae9743219cab3b83291d6de590c0ab236443b03b9a927408c128270520b9ec80400a01a1583a8461160cc173a0970822a41fb176b3280, 0xc8672acb3cc89b83291d602a4e8228141fa5c0a3a5cdf9a9f1cacb25a19a09804018f59ec972044f702280001002638c4100a089ec86600199b5364ec3d9472ba5d3395659e644dc07580a877274a012306228e97353ee9, 0xccda989d6e0ab39119e04500e0280586f1fa5c202efc08a0000080b01401f7965202b93b0f651caec8d910ec0ef998d493a5009183141380a9701182504ea9374c140533ac1f06f001a841f03e00199b5364ec3d9472ba5d, 0x40221ae7a63110114006f46c8ccc9788800184ad857c4fe7a1c5d8a546200006a339819000652c9d87b28e574bb99b53077352190eb045ccfac75a0aecdd9aa4cd2ac8494d396a708a0032964ec3d9472b8643ac6700aa5d, 0x3521dc6c966dd24e80a8fd2e051f53e4225ab2eada149fe5cb7e1e745812803128a4c78b23643644c8c229c00c98458c69dd39a68e68ec486f79d4ba37c2030103b20fe3be915f12d71628bce074e70cd688014ae2d3f9e5, 0x848410e8611acc42e48a870280032761eca395f336a64bbb83290150ee6a49d0ccab2627380d91fa598b86e928fbf353e425964b6ada149fe4a0b91e74581282286108a00000e66d4d94b2761eca395d2eee0198626ace70, 0x72761eca4b2f793236443b33302504e0ac1482e0671c44000000394b2761eca395c229d6ccda992e99cab2cf37064415dbcb21815646c88761a9274a003101428e9701182504fa9f748290573ac170338567dc1d419, 0xc3d9472ba5dccda989d6e008a670eb559c88cf00a00701402c378fd2e10177e01400199b2964ec3d9472b8453ada992e99cab2cf37064415c4b40a93a0283f4b81474b9bf353ee959620033413008031eb3d92e4089f4014, 0xde4c8d910ec04e0ac14c2b05c198000150c45c031000ca432c0a02804393b0f651caf99b5325ddc00543b9a9274332ac989ce03647e9662e1ba4a3ea7c84b2c96d5b4293fc9406188e08c15bdf008016288450019480ae4e, 0xdd201c0500b815000159f78a33fc9401400199b2964ec3d9472bea64ba32f700453395659e1d6c882b8968140500843b9474b9a9f748668cd1040200979a19800001c9d8789a666d4d9472ba5dca432c2299cab205014024, 0xd4daac25e5202a1dc9d0fd056cf088d59b8702f382cba4daa4fb82b00193b0f651caf99956eab0979483bde5b3404d6582b00194b2761eca395d2ee66d4c1dc65ee00280841404533875aace446782b89686228e970336a7, 0x54805000666028ab72761eca395f55e524bba983b82b33875aacc5dc88cf139479a4f4bd5202b0019980a2adca593b0f651cae977530770568882282b0019472b8d948d5672233ca5f8a422800c9d87b28e574bb9980a2ad, 0x35259b1b862a48a006c9f7d5b4c833000c9d87b28e5702861d01e66d6ba0b2922d02a97753077b17ba496f1ec8902f53d265967deadeb25000ac00652c9d87b28e574bb99b53077028ab415e67d698eaf29d64e51e697d27, 0x8c936cfb9653a73fc9402b0000572761eca395d2ee66d4c1dc9d652029ad50198745ba0815b3c22302c3352655a46cfbc5d09797c6ce859e45180a000c9d87b28e5702861d01e66d6ba081591167902f536523128ed2e877, 0xee4e87e866678446acc0bb879c2932cb3efaa4378001faab728e57bcab0ecd272428b2ca10660000500ae4ec3d9472b93a0c488b754f22e472a190620000540a13ac9d87b28e57ccda992eee05381dcd4a3b28e97374941, 0x35211733e3a197794ce6e4e3a9c42280002993b0f651cae977336a60ee6a77002b0c5aad568453389c62ef1d08a0033364ec3d9472bea64bbb801586255a1dc37a2208a11400666c9d87b28e57d4c9777002b0c4ab755815, 0xe0474cc19989e00ac00651caf9c138f1d0de0000a81427593b0f651caf99b5325ddc0a7015877c6e188e58ce4e260ccc111ce13c0e992833937831000c9d8dc0a0773524ea944db24218800014c9d87b28e574bb99b53077, 0xc380500a8772758de191411000009d6b1438cf32266aca4cf511cf02424ecb28620c400341a5d02018800010c38040006ba53155ec599cd5604356296b960400001402b93b0f651cae977336a60ee6a49d6e005618b5586f, 0x40a66605799f2761eca395c4025cdd288d2eeb1d4d8735a07728f49cfbcfd2764e80a941a6962f53845178c8d910ec35209c2b8f507417f760570019bc2f85f0000841202888c2180064ec3d9472ba5dccdac753667, 0xb161885e3236443b0430571102b86080c814080280f5020003500500a0001ee48100c3040000801320457000002050908bc02b93b0f651caec8d910ec3524e8110261ea0e82fc170aa0c5ec888001a7818831001a802a855, 0x199815eb4d6399c0a015c9d87b28e574bba983b9a92742012e6e92820400380a017bb2030100000073301405688c4066eccf93b0f651cae97374a5dd63a9b0e6b40ee51e939f79fa5949d8452420429a19c9da4e80a941, 0xc3d9472b810407ad733187d040ad9e1118168ec0a0154ba1dcd4e37455490fb84500193b0f651cae9740a010407ad4e9815ccda983b9a9275ba4a0cdb0560032761eca395d2ee66d4c11415e67d63ad031010d57956e0810, 0xce20400a02b79a1141085700104deb00408a00003815056000040098560540000400a01a28efe028000d493ac9d9983be1ed4d9472ba5d02a050086b540661ce9e82056cf11d9114cb02c22d3155a60ccc04b9e00400064e, 0x886fac0308800008c13bfd87e018440000206a692534540a93221d1313518400000206a49d1cf3ad0f6701092494a43100004408f28e571fc51ea38c3c902ec47e61cc5980e098c30e672a8e639db91f346524a65c8eb2cb, 0x11000328e57dd3a97700103522012808f17694eb5ac75962224cd8d110000d4803d4b9472b81025aafb594ffa5364f59928bc05c8af1855483651108800e1842c8880006a49d0880420a21844701008e0a3cb00a22000088, 0x80608066000ca395c0813a9d6a00af59a9fe4b4658000204e94b0d998e3f6df12410000044651cafb80d48621019c23cd59a480088d8020019472b862275ba44008f1773ac40000ca395cd4ea50c422338479ab34900111b, 0xdf8b8b53ee958eb2c40559c89ace9a1cf3ac32d091f74293c4b75e02494b4960cc19c3500a82120d105fd806004000d493a04609de5c1800a418000cf886fac030d400008c13c4919e0001402204d1246700000e02805c00, 0xca395c081a92745066d9212774a2a01474b8b89506a7b0eb1c44000ca395c9d6a5e458dce582d10000328e5700599f58eb4c74188a3efca4f8e5520020019472b9a9004cf2ac9661b200800651cafb800813a110008a3a5c, 0x817c6e99a5c110000016a610000008651cae00b29088ccfac50e080cdca13932bb00400001652ca395c081a9dc02019e26d47644532c0ba494c5501833306aa94e9811000001652db79472b93a100a70446e9c6e97040000, 0xca395c7f64817623f30e6231998380cde251a0a3021b1013bb3564738232e8866867b78c65800ca395c168881960032761e0ee220a196c25074e6d98232ea7299d2c1767f67d88800193b0f077cccb90829659bdad3221c8, 0x7a117004941000f61f0808046f2c93000ca395c7f147a8e30f240bb11f9873166031808c11057e0337865928ca5a08309728c086c8308088e42c10beb0ae000fe6a50080140345189c088858003047b00190600051ea38c3, 0x38251c61e639db91f34652596758b9253c919870e52fd4ca900a5c8cd53ad0e1b124c085e845c0125980008fca395cc39af176672a88fe318704a38c3cc73b723e68ca4b2ceb1724a792358aadd64203350149d66c493021, 0x18792330cde287c04946828c086c4016636391c85926040086976524a65c8834687d6940199ad24c00191b221d9bc8149ad00000414829001006270092cc0007f0bb11f980a096628200047e51cae61cd78bb3395447f18c, 0x11e2ec060fe014011ec0390400872466128e30f28e579bd91c65e5235a5caf03fd380000478fe3182eca3e51cae70461e48cc3980a0cdec8e50c946829dd1833521b24c74c16e5424c000a39c11fc630a08bb11f98328e57, 0x28f51c61e4817623f30e62cc0704c67019bc32c94652d045ca3021b362418403eb21632c00651cae3f8a3d471879205d88fcc3988e098c24c0280200c7b00841003938061cce6639db91f3465235a5caf03fd072002a3926, 0xd6a80cc3d26a687dc8d9119f737b238570019472b9471fc2ecc608fa8e70461e48cc198731057072094120cb30e670a0e639da02802647cd1949299723ac4990352aa5eab41c8007c8fad0e12600015c1c82404b9472b8fe]
private def sub_c_0_4 : List Nat := [0x35e672176c3d9c972cf59f56a7000064ec3d9472b877c8e49a6d88838e50400651cae4a0b614307246c9a58124c0030f651cae0e43beb540661e935333ee46f574ddc8e32c0064ec3d9472b8390ee043331835be72d425df, 0x196504e00a424070f1b99c9ba15c0064ec3d9472b8390ee04052120c8f8de175f7a6271ce1800c9c15c65e1eca395c1c8775c846c9a1c0383b7a99a8485c7000064ec3d9472b839ccc973386ce3820032761eca395c1ce66, 0x7b81410080004e098103fb3d0000029e5dd879c0000400b018f280001402e036ec39c000039c03980000400902b0a0111c000193b0f651cae0e43b810ccc222998a4241a004400007246c9a5802820032761eca395c3b857, 0x4048a800638dd555501000646c88760bc1ea804000011ea3d40064ec3c1df33651cae15c8288835e0e4e3d314b9c08c399c38659490d253ef3ff58ecdd68043371cc3ce7389da23aaf9a1008220bef660b8550be00276be0, 0xae003330572cb93b0f651cae1dc0805f5be72f6ba84cc461d3885f0019982b96520a4872761eca395c1c877021494fb88830e6bce399cd9b3fe989c3d63ad111e6e4b8733811ce3ce218f405f4028a9526fca5e17c00222, 0x3046d4cb9a95bea73332e8a714b2399fd1105076dcb13868d0e7000cdc6d752a9c0bf9983be1e33671e34cdb386002fb4825654b4a08002488028188800195c096510be0032761eca395c2b921276414a085f2865b094588, 0x3be79cfea010014b2c41aa3ce000e985752c738c1a71a068a0e70000aea58cd2403a737ccb9c7336a70e42ff8bb4b97023b39c0002f9c733666c0005f36b998c1197352ba14e2df39dab16ec73a56504fecb13368d0cd800, 0x4b0a3110b0a8b00013a24029084a994020002b9432d84a323de03a673900a2c9bf1cccb9a938e66d4e4f13ce7217fa003fa506976db4778791a1e700015cc1a2ca068a11600030666138cf05088b0001d30ae614e7d03, 0x36a4ea8805fccc01802804a487df04a6f306660d508653080e28a87000290906514ddb6f1b8770726d49d5100bf91f2a53130e6721726f00195f3367fcfb9f9370004c7bc53580000298d31800d3ef1931800d3da9018030, 0x9ad501a2d451146cbebf55e003326651f02f148a9800000548a91001a7de52910000c3326651f0088118214d7945376db50e60948287000290906370ee6d49d5100bf91ccb9c75bf3754800014848328a6edb78dc3b839, 0x274483326651f017f3300600a0101102332ea41746db4dd20b28a6b040abd5c2c08a3ab0822c28360556b8000bf9986ccc65840002fe664d59c13941002ab000026eca24e85205f36b99968f2789a9a95c0000bf99803005, 0x85c056941fd5653d04731d8a29c996452c70cdc0000400b0159600036a290905285644e91605fccdab18ee38dd5aef8493fa6e900f34f563a000521202748b2a32e5334c74000a42404eae6197a55518f67095ca00143830, 0x5700002fe6600c014020220460c143a985ae6090dab866f9c1420d952d1453210450e0001183050ea60112d778cb5c0005fccc0180280455eae19be705083654b4514c8411e30005706d49d0a42414402fe4700c014025a2, 0x220f99f600048c7b27abe6000f2401bca7b000111638ab0f280043da5400d594f511cf22815283bef2400183355559e4000db72c43ba50a62f18001fcd5740e961fd66e0002fe6638e73e6fad70007f352d10a26b752ecd6, 0x334fcdf61247fe00003005008b47384517fc0002fa1b3f9a94c11b5ccc010946ac208b75615a27dbbd5f99ac7e8000028068a0fcc002e278cfb40005f36b9993524021279b81c733beb5cd6337a507f772bc67d8f18003d8, 0xd4a7f15c3f40409ac193ff82f37dfa0003950f6704170007f35298236b998d6185334fb1ff800d3c0c819000ccc6d42fab84369bb2880600a011fa3fe7ff0b8a196c8a2fd00005f4367f35298236b998025df7db4dcd6185, 0x100a0282486e00281d054410d8006ea7950c80066b0700e0001b530666213427860003376a59e109c0005f36b99a11abb7fd0980066636a17f562dd25080ccc5a250860e784230009bb28e64cca3e02f9b5ccc08811982, 0xccc08d37651cc99947c0204d60c9fa1b57db118cb9a99057d81b29c5d10ea25a0088c0029594156537e9693fc7162a25800cd7a901b0360000ca6f9ac30a6681c43287511800436a064b0881e33fb0e61d0000080161bc39, 0x8d00123600055e17cdae6e4b866e2646b8d87f6358000bf998026abd59515f99ac8d8003331b50bfab16eee5208a727846411d12d3219a8d6000f645a8c8001231109e51680026eca217cdae6600c014023fe8a313626000, 0x3fa60cf185fd586b2cbcdf32e6a4e3cf18514b14b022d6b0ae36000ccc17f562002486d4909052c88de829ec4408b63646f4b8a58e9c4d46e0009220012b1bc001b527641403e660bfab0922953a69ab38015050088133fd, 0x49039600008f537e9bbfebc10ba3d000009aaf566f57e66b23d000cccfb4da804358614cd3f38651c49243a8ea0033312446eb5c0385fd58800dad038d878cfea20d7f4b0676b5ce005638800012020039b5ccc49100503, 0xca395d502dd8600014385f36b999fa2c02424ec82add2c903a38924401417751ec40d0e560000ccc8002f9b530735acba5dadd0380002250efd157a6eca217cdae660090c1f6c468d71d63d197353208cda9ce4f9c160015, 0x9f65b3384792364d06654f10c0bc0400c4e0a44280558100bc004b1237b6c3b8bc0bfaaf32e641f11f011822522f701b05c05f05817800d3c0bc17800cdfa902e05c0006a4cb9827b30a00347c0000e49090586149618000, 0x336a44f1985a06330004df336a44006db9621dca8cdb3360036de6636b2c43bc303860e42f99738e66cb62e42a38dc8dec6a062227802f198000dae660beb75e318530465d4e52b3fa6a514665cc83e36dcb11781dd09234, 0xde82e28a0b0004a1019833549c67e99c243b5f3320b5ba82c006db0ef2c42f9b5ccc330c19983550396ec799e0a106600030777d0d98745140c9fde02a3022fc27d8f2000cc3c881000258839db61dcdae6686070c66531, 0x8d6b000000a0170163580001402e01446000089fa2af4dd945058070be6d733005009119f6c6b8eb1ea01c822488021d2c000017d0daaf50e0000300500808b331b50bea1d606db9621dc66182d4a7f10d8375718df04cdb, 0x50e01c2fe6600b06e35eac4e51320d8000be6d7332bb5bea11ff0004dd9442fe665083654b3fe4c8411fa0004dd944112870befd16042384d1312e2c000082c0385f36b999fa2c02424156e96488c49100505049ba8f6206, 0xa209ac108207e90ba0dddf3058427a08e63b13135299a6effd4380050e17f239b57e90b8900a427544003805008ffa0d997a507f5594f411cc762627280b6171c41b000a1c0385fccc0117422a8364122626a4e50420d800, 0x4de00143cb1073b6c3ba0b00e17cdae6600c0140202204660b529fc4360dc1fd24c6ea61500210489df0486f8a30263292833878d54a77001a875203f07e003326651f082c2f9b5ccc08811a6e50f945600a42404eb23830, 0xd051469306150e50c8d808ca198a16e4453000002005808a1c0000600a0108892d29114d3b8000080881185f41601d43edb9621dc1ca771982909d0304dea61ff021d6a61e04a0b0001dc2f9b514848323a6fa278de6e9c7, 0x46970b6670d86aa437a710566a4e46803caab5548009639472b96cdb61dcd7aa955baae299b3ca150c8daa90012c728e5735e974b625cd6bb6c3be52c6f7dd548009639472b839db61dc11a0b4ee01802804045ad501987, 0xaa658e51cae0e76d877ca482d6014335fb0e17534a6672d600005532c728e57073b6c3be5204682d3b80600a010112718a24a361c2e8c46cd5a9e5b3dac5491349ff494fbac00012c728e57db61df2920b00c01402022, 0x338ffe99a9c24191d8eb1d0012c728e57338a101cedb0ef948e5adfa69a9b33b3c7e8ffc00007486fd0002a99639472bedb0ef94905822580a10ce287251aad8eadf4ba201600009620e76d877ca54cc82a9c9ba2931bb1d, 0xa010a19288a2aa4000234169dc0300500808b6dcb1ca395d4c2a958060b529fc4380df1bcff2864a228a980012c728e57073b6c3be5241608811aa9580c741594335fb0e17534a6672d600009639472b839db61df29284, 0x7fe0014c1063f9a94c10234169dc0300500808a28904d58ffe94d464809b4f33ca8c4589ff8002084190e1fcd4a608d6185334f2a9543d48cc753266a7fe001231ec9f0c740021c3f9a94c1039187490fb91b9feb0000006, 0x195f2880fde3959950f2008425f9820064f1613000002f15e2800d3ef15e2800d66900cd41b313a9b944230014e61eb1d83600105a1c3f8a6011a7700a010112a958187b273ffb2e97568aebd873df5dc57cd5acd5f5b8, 0x3051f4922007d91f400657ca203c071fcd4a60a1347a7d879a3e800b091d63d00079319775475001130081a9274f2511638395562811ac9bf19400010352798c2a00a53130001a987a0409d4e0358615f352a79281a82bc9, 0xca395c1c877208a9228d2635f2040029804682d3b80600a01011182d4a7f10e1067ff95c0765101f08e3e93f2c46b232a2ca21201369e68a73d5492be11d516799837fe00294a009eaf99115399000032be5101e038fe6a5, 0x4682d3bec38cc08641efc48c7b31bc8d93d146311b391c794e3eb1a493fcfbc8300187b28e570ee6bd75e6250f23b5a644ab72780061eca395c3b928d579431bc8e00001c0402b858bae468008a58e175c0505720c0061e, 0xc0140202204793808077c3d9441ce5755320641a84338365015b928cbad65c59043236028075dd8dd1dd348c46cd01000008018028228a2a6011a0b4efbf0f648ede718a46800044010028065312070f651caeaa41c877, 0x9070ca1ebe6a5441103451d7f2340020b00c010110232c565e3148300079884a0b4daa600300500808811e5665595c070f2ca31d778a2ca20f9a1b1df060f1410aee56a58b73d6e8b200229c63524b6ec1aee000ffd4c20b, 0x91a000030050090ca1ecc948c7b1f36f3248a66134504bba9b27cc90010c8030050094aa5980e811316899df24909a648008110ca9452a56531400206209afe28cb30006150052993c0014c20b00c014020224da424f3459, 0x5653700023c11d646e62b29b00010596200c01402022046afa29e676789b5fa4c9caccab2b8f2ca3bc5e28210410426900000c01402597d591466480053008d05a7700c0140202291b27a649623594a55f453ccecf0c4c1b, 0x5657327e00067b9135cdcbc72aca7b00053008d05a77044aa641ec3de63667780040c7b2c9ced0004fdffc8d32e6a5742984592090580600a010114f17cc0c2694dc55320ecbec38a23666310498c0014c00e8b3362c9dcb, 0x40d493aa2e888474e0a284ee816983073bc000fdb99318003ff91a65cd4cc69b96e10048d000608cb9a9aa9370002987ff234d4a2c32e08d05a772c5319149e64013b67780e9b89198eef39f93180033dcd53dae5a46, 0xa1e000081a92754a61e9249c1400000102753bf52c6f98c23ae59213fb3c2778000206a49d500a153f2779892125b98ed2aa1eac94e5919de00285003a553e15908eb9743c0012c87b7311150a0000415f1249de51a9ad00, 0xcddbf11dc6f5c53191153035920e9680e56423ae5c8d0016e2286a6c9f14d2eeb101d48698000b71a9a77d21000040d493a9dfacd2019a31340352efc53943e9692c5653829593f35561e778000206a49d2be249380a3535, 0x1a98d996256bca05266edf88ed4e6c5454b7eb72ff4014be98532000a715952bb0e6aa9800041680a46eb353008d3b80600a010112a952db0e7bc83d63ad229c573cba9b5d82b5d720c003ff53082c0300500808e468a4, 0x35540e370310640027f43aa8200350841082003500560ac00105a9848066807532caf94778e566543cb598234ee0180280404514e3923bcce9940442331265cd4adf458a668831da6c0c1e28210410429f00086d12d00536, 0x1e401802804258518884520420d1e2834001a781a03400195f2880f27e49213202000ffd4c20b00c0140202204680a46eb348066a41e5665595c070f2ca3bc69953ed62af9491897e900c103c50640c02b42d083504c1998, 0x1002615020070f1627800044a601a202caf9440780e06320b751caa0b37cf32009fc0c40002240595f2880f01ca610580600a01011ce032e6a781df6538b7e995368a64849dcfe47768e27cd20620c400657ca3bc72b32a, 0x5a80c8000234169dc03005008089ff832240ab418aa9d571462b9af47799d9e6c350eb45fa0391866ce6f5262360c40029804595c0765101e8081a031358614cd3e6a0b0da0443240c48482c3900f13c18800cacca8796f1, 0xd3ef0de1800d0e334668000ef87a05039906003500580b00012e25d8dd93935597c331b800077c6f98a370004160c4b6670d86a613925c0469dc0300500808a299b33ca0acd7aeb0659383be1e91d37aa191b7fe0012e26a, 0x82c18e702d808d3bbffd633df2266ad86a61390040440ae6964e02120d150218273480020bc899a956a984e59c12e00600a01011023535acd5f47098dae5116f2826084120589063364683918702a69000002f0e46800, 0x55bac41a20201c60b52906847ae63ecf835888a7046e0000c54c0234169dc030050080892e16cce09cb61bffd62ab67be448dc0ae6918220cb030f6f1c9c9ab59abe93dae694ef2359611e5450d4d04c104410492341fac0, 0x53008d05a77045ac556abe8dd34b3723b5c4a72a0d325ff3bd6fc6e00195f2880f01c6b0cd521a820001120b0469dd4c46ecaf94407abe01ca4956eb106880a694238b327a76d059a4000cbf0353964669000caf94407abe, 0x445ba8f34f5ab4000cbf03bed3c69b2009fd51c001833306a8e55449c1514001a9bdb51000657ca203c1a20201c6b0c299a8110c9f347da0b0d90312120b0e403c4fa82003376a5476b8a29ea6a64ba269000caf9440780e, 0xaf20014c20b00c01402022046b032b80e4040d32880f8dd34aa0d45ada608fe4dfa26b000056d20aa726f997ada0000200500d34aad6b348159970537a6d1ca411219fc02100439a0a81ab6800bec9869bd6600151e70537, 0x57dbc5fa3c58060829f000580804902981484e91603104682d3b80600a012bcd8090163135459b3568400610307668001201484ea8822c90079a79cf511d6300013a24029120423e5199f58c53b00000900a4dd47b10352a, 0x7e9042dd800240291492beb97362df8005804ead098232eb7c18a0bc8f9c1ffc2e5ff6ec005a1304b009d0a4062a6011a0b4efacd20728a7d91f383ff9efac6da80048082f598302400140202204795995657a7c3cb28eb1, 0x580804902981484e916510b426b0c299a7cd370efcc5b42001601201480c6d0982b6b6ed35459b42002daa98b43208cbac02402909d22c06008d05a7700c01402022e516ef2b32acae3cb28ef178a084105bf8a799d9e31d, 0x7395f23e707ffac67bcffc887de6f52438e0c4002c0240a605213a4580c0188234169dc0300500808900da101dbcb71647ce09c9ffa6ad860af58abe9ef61276e44d66588d64808072081004592f20c122c719b236d0800, 0x8dd506a2cd2ada608fe4dfa271b8006b540686d16a288a3afecbbff0000c411a0b4ee018028040441df0f65107395f5aa0330f49954c51d04a1c3091bcc40232864485ab00000234169dc18ac0148482d0e4e0ef87b1be51, 0x275442bcd8093d200efbe6359316a0800044010028065300c56064e7fe9022cc590011b85202200801403298062b03273ff40403811a0b4ee6088359ab011f6c61ac8fa0001129800801403031581939ff83440403905823, 0x149612d2a003d95c834800d441a41a000d441a81880004408c0200500c82d3ba98062b03270cd7ff9599565701c8081a0f2ca31b8521202740c1e28210411f62cf28a8265e412e8a7d6fe29e67678c75fa41006000052120, 0x5cd5bed21ea5300032b32acaf9470f586cb23cc3a8945d973d05800d4210821000002f090100027595f2880f32eba24105f391bc4b0e566543c8900a44580c011023012f581082478af44188340d2900f34dc0d40009d120, 0x8b2be51de3959950f24044e94c40f8beb014c000caccab2be51c3d61b2c9883615bc79ac00004e8905b9caccab2be51c3d61b2c8a404408d4c497e163ceb7da43d4a600013a2416e72b32acaf9470f586cb229105e23, 0x5dc0009d1975bf2082f9c8caccab2be51c3d61b2c80fde2584791201488b018022047ca2dfc53ccecf132bf48e4f581082478a80a010583faacadcef35b610aa25a353111e1f20bc46b9ab7da4300781603ae000005d72c0, 0xcaccab2be51c3d61b2c8220475d1b2a8153b21de1000caccab2be51c3d61b2c93a148dd6d3aa558923dd7000002e91d200027465d6fe57ca203c2f8a42414411602375c9b4f31df7cd370b14535ddac55f292d72091fa402, 0x172eb80057eb647c207800cb03a875000c5588c6e8dd000cec6e8dd00195f28ef1c3d28f2b32a1e408811c0f38a602ae4acde8d6d2c27677eefc0000177eefc00657ca3bc70f4a365595a10ac082a7652c53d6b6a9a07800, 0x14995f2880f5dc903946b332eb7d744823919599561eb0d96778ca32c23c8905104580c011023748f581082478a809e88568e5ac55f2925fec75ef5849db64d329e34781067c5ed5b7c39d73c277ebcb150dd5ef2b47540f, 0xca203c9d0a4241441162404da798efbe69b8589d72dbb06ac94963977e0032be51de3959950f22744805202204718ec28210c0f15d7000cde18030000caf9440785f27429011aeed66903943ae010fd2396b15dc0002f93a, 0x5cd5bed21803c0b0105800002ee9dd0007ef03c04415000f5a0f00581e00005997caf9477885f2c3959950f22744805222c06008811bc240c821233aeccecf1ef3eb0b0085e2bae0004e8900a4b0b6e5233c200017ce4657, 0xa2065d6f86acaf9440785f5dc02ddff2875cb6d05eddb4682c0005f2742932be5101fca0cbadf5d1208e465665587ac3659de2584791204580c0110235b7b9ea233d4782397fd835650541082478a8081b2987750f905e23, 0xdb793b58eb4453afa9abe787e4fdd700001802a4105f39195f2880fde25872b32a1e44e8900a44580c011023dcf7b59ea3c11cf797fd837ef99d59021a5ef1426aee0019b42684d0004e8520695b7b76d1a980004e852120, 0x1e40c011023745084c0447460d2ab215f8b2000143c484200010824842f1000001744e8800657ca38799528153b2194e800002f11df8000be7232be51de387b2b32a1e40c0110237ad10c1b66775cf15d700004008404807, 0x42091dfbc5404f681b060e1c88e3970cd66e2042a9dafb8a9dd3ba001bec12021caf9470f32a04408d79459310eea20bba00195f28ef1cacca87913a060088c419d750eea4371c77400000ba875000010e57ca387b2b32a, 0x921240000c0144e8cbadfcaf94407ae890417cb08a424144116030e50a61772db7848195920811ceb8123da3c6bfec8bba5dc0032be5101e8016d9977848190408e274b7f2b32ac3d61b2cef11e417c52120a200c011023, 0x7740029bd394c2eb80000701402e00c06046bb80057927429090510458900f33e63bf3d51108ea553cd59183a5082c00657ca203f78e566543c89d0a42414401802232eb7c3520b014031772403ccf6c1004978a1a80066d, 0x57d08f33eb45dd1662fbc50a68a96fbae0d4003506a40a614c00021040f9e2f8000d55e72be5101e17cb093a1484828822c06008d4c1ac901ace11bba446660e53daa72091233f78b20001802375d4dd111e3478fdded024, 0xa820019d87b0f60032c09612c00271e252bf4f80062c9cc57e3e80065595f28e1eb0d96651e2ac46bdd49ce62bf1b8000a42404ea884590004e8900a44580c01165665595c2f8f2ca25877880f0d55e505a9893c6b294c80, 0xde84e82ba387102dd4c5544808e00033b16e2dc006f48b215d0093a2402903d9dfb2560d6dbc240ca9ab158e11c8e2e3238001bd09d2df148481164590ae804feab212cf0a502dbaa623ae7efb0f7731005649ea8bd0bccd, 0xada8f2e5da10004e9150a42408b02ba011c039251238b240017b93a5be8a8521204591642ba015275051c4a2941602a0800c5989470580001960700e0001bd0900a40ae8e0f3200531646b6a3cb968e0000b70f6e22b6800, 0x9408e2d0db54816ed4c2380015b44cdbb000cec4c89900015ed0a008b28049d12014877eaa58316eb6dc43c2df6819a5562ae8898474f3b6a0009d22a14848116057403685201e6b9623a7aae540d6840012014815d4c591, 0xbdee7efb71716167375b38962a0800c8f95f28ca3c3cbdc9d2df65561b2c8a42412c5166f11e51642ba01de9504afa383faac84b3c2940b6ea988eb9fbec3db4ab988027aa2f42f3351c000de8bdc9d2df8b215d00d92, 0xb84002514a01c16d40013a2402911e08eb074a16dbc241081ad0800274b7d154592402902b9fd564f096dd5347823aa0d921c81e1c5c5859d692ce258b240032c0780f00009d0a42408b100ca0132b95205934ea95a6ad92, 0x9624e8902dfb436dd6dbc240d5552305f56b28f0f2f765561b2cef18b22902bdcbb849003d9e34caa605bda7ae89613b1f0b94a09c5b4a168516cf938937298c02b500171aae5c9b94001c43653f172400120149646e5a40, 0x8c128278911f4001e33074dd5a800c8ecab2be51c3d61b2c93a14848258a2cde328c794590ae805152df8dd1f69f2386b764ad0db75b6f09035b556a8004cd72ada2dcefb886ebbed2c2767173545a23800191f2be51, 0xaf282e4f2b5b194a611a98e50afb33eb45dc33a3ec4978b6d6dde2ac471b8e51c23af4fa608e4470003519d73ae003519c2384002c9166008031d3c720696d4000050bce9ec9000002e9dd3800cde1782f00004208224c49, 0x14995f28cb10afca15f2002408b10086ade25862cd7956b63211eb3ccfad1770ce8fb126113c5010026390050bcf96370007cef94123e500191d95657ca387ac3659274290904b145815d0086ade217cb08f28b28e0cbe6a, 0x9628b10086ade31b8cbc825bf7280380a0170862758c00cedde98268dc0029f421b18edc130ce7a67b10332cb9400000bb776e0001058c7a763000021041090d480400a01a086fcbed1389058c00002004c28a7c0009d05f, 0x4daf9822c7d19e882e800027429090657ca32c5160574021a82f9618b28015f46e4809b5059df9b8f98cb9c890458a97adfd7cacad0db79e6b6d11dcaa7c35210c6e00001c0544684304c12dca00015d0013a1484832be51, 0xae2909013a40391d956570be3cb2896194787b78cb10d48e0e29d98dd74105d29470001161973912096fdd000e02805c2189c019e9bd604f740001975bf2091653e843742c63b704cf4c020058ab7400048239015d201e6, 0xa64bfe70505391afae80003cc8027f5e6000424924febca0002bea69dfac75a2294474bf5f0fda0a2389f924d314c2f1800445ba8b8ddb0011672be519624ec2bd13a2060ccc1ca353a6280241ba0000a196c25162237000, 0x2c84149d9210ae8ed715dbbc77a0d619ab0f1bef1800d4c6a62c964a1f3827c93fbd0000b25db0aeb891de6e8b2b7d745e5bcd4ca70505391afaf18008b395f28cb12c817c8293b0af7433723b5c5bf2edde35beba2f2de6, 0xc24000b113f9c1ba8c4a1c45341709000bc7164b21052764842bdf8c1c4249fcf9bf00022c9640af414c2de6a8b83800057dd47b1035f7358746c3d2f4db7e0002063d9baaf6d2dbee0002ba4021356af6800ab5516ad000, 0xd1988000222dd53cb0f80030a66a78e1d00029090513c320032be519625908293b24215cc19983955134c6125be4e920d4527e492c3e120004ec2b983331a62a2657ca32c4e51640be41490e6ecd563890241a8b84a7c924, 0xc9eaf1c41960eb3bab7980a8e0032b32acaf9470f586cb38ab11a2e0ead9727800caccab2be51c3d61b2cd59c40a5c3ae23c900032be51c3d28ce2e5665561b2c83bde23c9b2b88301bd15e4d094b8ab11af71c953b468d6, 0x9fd883090000ae882829e630aad724000c3215ef2e57ca32c4b261dc3f51e70220e074167f200a8e0002bde5caccab2be51c3d61b2ccb12c817cb29052771930ee1f9c06a781d4439151e7f5325fecf4470fd9e54bf33e48, 0xc4665c6e8e493fa371068cc9e00058619c400003989271786400105276486c465665595f28e1eb0d96658964de23c82f8579ab67b095253517970cd4732f9ba89aadc9179a82eea3d881a701d1d306fa97e23c9f99d36875, 0xcc20032c0accbc0030f4a38b0b3b2e5b6cb400314636620c400003bb0d967464e0a0a3ca5e1d93a18ab11af7d1b388b450645c85666e5400065e7066ea0a0ece29bec5588d7be4f971883464e2d1a5a28322e30133729800, 0xd7d5b8475c3ca72724d620ca993d792bc5278b312af76201e32d38b6d28150b8f9c26003102f2c58bdf33e6acbf5ab2e2ce71798765663ce3773198f95e6c67098f90002c4498747199c4004585108273180015e1cb2f38a, 0x65595f28e1eb0d96651e5a1c1895563797169611d375b6dc2f2d00097b2903d8e916f712e20006763a4748000af3f95f4b1bca592f350544081b75105276486c461eb0d9641def194659479197cdd9aa705135c06b0e8e98, 0x6ca85652ceb1ad7753fa3a6f2357650e5d918fc758ba0fd7172d00067639472800caccab2be51c3d61b2caf25797132d62c5599f32e3886eb3b83a9e0adf9680065665595f28e1eb0d96651c58e16de5c5db64759f000656, 0xc3d28dc4375df66752c5596b68149534ad020032b32acaf9470f586cb3bc4792bc2538aa8322e42b33740000caf94658a06b8617f5f6673d9bab2b32ac3d61b2c83bde328f2d62ac463757b8751c92f65268dd18ab33e388, 0x27641637657ca32c42bde52c979a82a2040dbab09588caccab0f586cb217cb28f29fcafb09e1d9e3382996b3353510e46beadc2391de67b8744f2d4bc977a03408b7cf988c4daac5278480065813626c006566547672be51, 0xb8784dc5a0542e3e5028006d35dc3c6130004849d9058dd95f28cb12c815f0918333072aa2698a8a9049f924b0f8480012127641637657ca32c4b205f0af796f3505dd47b103220c24b8b81a414db44ce8aada5f84800121, 0x3347461958781049282e1dc9081b5f66aca7a6333c9c9354c447620b8795327af2542a4f166255eec403c2058b0b3b2e375aa4960f02176944a9ade95736dc5559f9c2caac006205e58943c586cb38b17ba93621a9b352ad, 0x3cc9b682eead7d380e8aab0006a49093b20b1b82fe57ca32c6e82adbc6590b28575574dce55e8a7399d9e31d5560009093b20b1b82fea635316709588caf94658dd055b78f2b32ac3d61b2c964077bc6519651e415cd6185, 0xca5a0f288392424ec8298333195f426c1cdd68f6b2c7d060009d25d5bb35b42000ca441490cb1073b6c3bcfea4aa83418000ae6b0c299aadd68e6e6482137a0001212764163705fba0ab62ce57ca32c4b2057353a9955909, 0x77bc651965a8f27343ef45424a7156231bb4197b8e497a85746ca59d7a306b5dd4fe8e9bc8d5d943976463f1d62e83f5c54fe001c465c6ea1d6771e0adfa1c0066e32e9034199a276414b2510a6f68c9013fa8ba10004b1, 0xa6e722f3505d7d99d1055ad673fac46566543c93fcbcd01a053f8002424ec82c6ecaf94658aab0ae5922c85fba0ab6f1de8bdb68c9fd5ad09516f3505441b04472e0a6e7235f66740d20b59d669fd84ac465665587ac3659, 0xd673fb09588caccab0f586cb20ef78ca32ca3c93fcd5a8f2725b1d9d01725c44a5de8a87156235ee392a768d1ada313f80033a1d6acd6f311a00001212764163705f0af95f28cb1ba0ab6f19648b2aaef45ed5c168c9fd45, 0xc2d51c006fbd00e3b40800cb0237400001c9161440e573d8fc4e5470019603e87d000a84949f8a0c7e0001212764163705f0af95f28cb1ba0ab6f19648b2aaef45ed5c168c9fd45a6e722f3505d7d99ead684441b0503482, 0xbc20032c0dc1b800339673ce400351e75ce600339672001a8f36674ce400337ea0cd99cf36000cdfa8336672cd80022c65665595f28e1eb0d9641de2ac463750a8751c92f746e8c558e2c3ed47d95a074009a6d78c0fcb03, 0xc3d95ac36593f12c682a060beab6e1f0b94751d795c416f2a4fdaac2547ea8392a0004962c38b6f3bec3c2583c28ea8c625ce59daf0eca5119cdcf3743f778b050793f60004909373d9cc006fbd03a006e36bc6c7e45ede1, 0xca32c6e82adbc71672b32ac3d61b2c96494659479057b1184955de8bdab82d193fa8b56af34fea6f59b426b3a0a72241206441b04475c34ffc2f6b5672552f25d9d916f8a97b92542b292831779d3398751f8000cab2be51, 0xcf9304952ab000af43eb8b5560009093b20b1bb2be5194787b2b32ab0d967152f796215c921648b280282a203d9ba82fdd055b78c1def11e46b0cd61dbd10226e653c9f26a60e203b338a9d10e4fe0009093b20b1b82fe57, 0x43494b752520002b9212764163705fcaf94658dd055b78d701242c91650050540d56b59a20dd5382a208eb866a6b71c832f51651e1ecaccaac3659c54bdf119ecde259479458e17b5ab3a15a0c5dd55a939ccab0e29d9, 0x3535baad6b394787b2b32ab0d967152f7c46818fc6f11e4aac94d0642a8bab3d59489bd15eaca1d734094800526855174a5ab33346b2441c97746aecad903971f8eb1741fae28eb000cab2b38b6f3bed22b886cb565022bd]
private def sub_c_0_5 : List Nat := [0xca32c6e82adbc7164b227fbda4a4948002424ec82c6ecaf946588572485922ca00a0bbab2b32ac3d61b2cd4525328a5d8dd2520009093b20b1b82f857caf94658dd055b78d701242c916500505dd5380e46becce882a208e, 0xcaf946588572485922ca00a0a881031ecdd47e02fdd055b78f2b61eb0d964b2deda8b56a702e0d6665cd49c8a895bb5f08eccf70eb6cbb3d5c2f6b567cb44a895000488e21bad590ea7aab79ea0007e09093b20b1b82fe57, 0xca32c42b9242c916500505440818f66ea3f017ee82adbc7bc70f4a32cb959950f2252bc95e12a358668e8e1dbd1a60df1d081137297e6ad4c23a4e49aa63306e1e2040b8b22c2ce489972f21290004849d9058dcca894abc, 0x401415102063d9ba8fc05fba0ab6f1e5665587ac3659de328cb28f2358668e8e1dbd1a613f9be3a10226e543a5f9ab5308e5e52724d531982a86e0dc3c4091149e2cc4b1617bb100f184d17a171f23e40012127641637657, 0x8b2592ad6b3bdab82e0a97c3cbc90050540c883754e0a8823ae19a9adc65f2b586cb328f858b7dad59efa4a2952a84929fba307e849177a0e7a800657ca3879952f363385c950002524849d9058dd95f28cb10ae490b2459, 0x441baa7054411d70ce46becce7e378ca32cb958f52446cbbd150899be728a54d8040ab3955ddd1ad272539803d40003c0d548bb2955800c9b8fc70a45000e2dbca4540a0009093b20b1b99505fba0ab42b924caf94658de3, 0x52e0009093b20b1bb2be5196215c921648b280282a20dd43e6701a9adc17ee82adbc756aa2ded3d52eeb68993d40009093b20b1b89532a0bf7415685724995f28cb1bc7164b20f9ab5acc94ded5c17054be1e5e480282a06, 0x9478797bb2a6339370bb259780030f4a35eebe326b1900195f28ca3c3d95995586cb38a97bcb1a0bbab788f2976a5e8317757a8144dce638a76660abd0011605cb6533b306731c557a0032be51de387b2b32a1e48b90accd, 0x9c0b83599a9391512e0ebeadc23b33dc33d58ab11af757a3743acbd94951d22365de88145c8eb1d60032b32acaf9470f586cb328e2c70b40b59efa09b3f52f1b4d3ad94a204e07e71951c0065840e2b046b8ea740032be51, 0x440802b7459dd4590d4ce0c3bbc5956561e528f0f586cb266a046539358801da7fc9f9507c8003f04849d9058dc17f2be5196374156de38b39599561eb0d964b26f19465947905724880282eea3d8819101291f37b6a2d5a, 0x24983910206dd43ad00459caccab0f586cb259378ca31e55b8d4ea69c066b0ee988119ab2988e93570f100f95e44a8e8293c598965e633982bb588078ce2e2f656611f20009093b20b1bb2be5196215c2fdd055b7e09260e, 0xcaf9470f586cb3bc651ae62552f094d80b772a449145717bedc42a15787a894800716de77db65a319cb3b25821b63cf5000b0051576aaba473986b1c5938514004bdb88264948002424ec82c6ecaf946588570bf74156df8, 0xcaccab0f586cb3bc651929c5588c6eaf75d92f03aa9397b291c4365de885652e5f1ad776a71c53b27a86aecad902e83f38c2520037a0f26f28ea5b276244517656c8174e78f50001b82e31814500017e701c832eab72b32a, 0xbdb516ad4e0d67510475c32532eedde2a5eebb14bd066ca5df7d9ea9cc714eccc11d60017389b7167a800657ca32c4f66eacaccab0f586cb24a5792e71bb2f44d87d7164a400657ca32c50305f55b70f751ec9c072297e67, 0xdcb09e9c910252000b260e9c1ba8948000af432646db962c903b9266543ae6dc79306661424f01f20002b9212764163765665595c2f8f2ca259651e1ede32c6c3164cb3166e82adbc77e0922001d783b752064403e4d6162, 0xf748874cc43b35337a0967109162c6cab535de9d10246748d028002746a64d1f800195f28e1e07728d7bcbcc584ab1064f9507a80000e39460ccc657ca203cd5698a88904961102c94b44400f00015c94cdf306660e5545, 0x4832e6554a80f62f870522b523a53aa569ae9d400586cb3423155a3a534e502a419509fd028009552d05f0e04ad6a53f800cb02f85f000c40a4f12e336219c7650af1221c9c524100168ec3d291e58b3104b99552a0fc4b4, 0x27f3e4c199835472ce500f9e109ccf539bef9aa94d87b469198eaad565bcd14dc38107ab1516b255421029c53009d71654cc41bd1564b99552a03d896a44e2122c58351b2ad4d77a748c119d6aa466c08752e40a003155a3, 0x5ce00122d49d95bd1733888b0b98005faaef4e919df25cc0032be51de387a51b2a1e4714eccc457a0000813a4458e2ac53527f41555800a6f12f7e27500015d1c0f925378195657ca387ac3659de328c8485fa645b879124, 0x5a7b29238e694b8a181e5bc2c43d7e1546758531f1c496d351802d300181f1a30d96c003432fc5f80037de806a7294006581cc39800657ca228870b9e6c9899699c4c2eb4c0064dde8e222c57a4677ca9d6ca51028870dfb, 0xc541ec950e61ab353145ea6061f30b63ebf2bf25b2b0514e3ea3800cb032a6a0006b63902bde065595f28e1eb0d9671512ac9b8b0b585f4ca3e7756382124909fcf99e109f78ca31e55e9c5a18460a1757557abe8ea5a4d7, 0xa443a55ec9d9544ab26d08b86ac9730e45ced6d69c585a4e22a3eca144385b262640876142a867228100032acaf9470f586cb3bc479617cb671181cc4c6d8a0ec26967276000557b7a811020008b039195657ca387ac3659, 0x711b28d40a21c360aa51c4c44a0d5438e50c0022c0b47115277a26900015d1c0f92537802f909a644909fcf99e19a902c2775c6275a566c716977ae2cc412e595657ca387ac3659c545ba9ba6555b4d4b5a22453ba95587b, 0x55a39b404a5c50c0f0b2fc2a84df0a63eb052d88ead8baee715512b0003932be51946ca91861e43157d1d586cb26a2c12d2d9491c7368094b8a181e16cb75948e95421e7daebd9925643c000a2510e7969000c3d28f7a53a, 0xacd69555eb4de328cb70f2c59937104b99552743dd221d2af502269b5b5e8f82184608cf575f250b57d1d4b49aea1aa48e421e48895eca144385b26263b0713112fcc28c9d8063421e0007232acaf9470f586cb38a89505f, 0xca387ac36592dd8a8b592a21e9065ccaa93a1ec700a1a4552474abd21e0032c0a11420011c0f940a15c949092484fe7cc2775dbaaf032acaf9470f586cb217e9ba65a65bd556e38a6b8a8b5d0825488a7866ab86ac8c4a29, 0xa643c89213f9f309e7856675dbd69be38dd4ab532d35b4a43d7bcbc38475f1612a9838806ecaa21e0011c0f90ae4a484de00bf4c90292427f3e613bae4453c3356f555b8e2e1ab23128a69ba65dd559ad2aabd694d595657, 0x8b1b02ba1d8001960418830017d8e2473896710005e59fdc0ce2000a193236db240ef879950392d871e9992b0008e02b8f92524249f9249f28153a9e347843c8780040a15d1c0f925378195657ca387ac3659de328c8485f, 0xca387ac3659c544ab26d5557a35b01c58ae9b00bd2451c2210720b4c4d79c6b893df77786b8008b0cab2be51c3d61b2ceca48e3706a976c6cd2b2d8821be5ea8b17a0015c97b975c556ee5dcbd9536007008312538dc5b4a, 0x1a197e97600039195657ca387ac3659de25db0be5b2b4c0e53c9cc6d8a0ba0e662acd9994b03025d000586cb38aad3b884b09d950abcb1e810000e4c551605a5a7ae979d2c1f0df69face34aa1c4e0bd000c5824995657, 0x946390bd38bdf7454bba042e93a0db176c2f8897e61464f8d18060a1c3b28730dcc505d0000e465595f28e1eb0d9671512ac59bc479176303852621c6cb6c0f1b62864c39b256ca6379cf19176001a8ced1c6001a8ce3181, 0xfce303f0009e35572be5194787995586cb27631605fb1a4451def1ae58a8955bb9772f6548921af4f6a70d62e891671eca2ee3731b0821bf45b0415d94f43a4e1804fcd1841000c583584932acaf9470f586cb38a89564d, 0x20538d1325b695294ac4e7a787246b80065595f28e1eb0d9649562397a1fb650ba0f98c181e5bc2cc957e614638caf17615600c2268e2f44ebd7050b80001f04d0b87141f0000dc1758c05d00028a1f04d38a1740004e0ba, 0x9057d8445363fa880a312c2e5556b932acae17c471621e5944e42ff447acec6ca3c3dbc51dd86459964ec62c1045ce5e12ac474185c0dd9401fb652471741f257cd3c60c0f2de165f98518e179c5c35ce29d99822080053d, 0xc2cc957e614638caf17615600c2317af5c142e03a8dd1c92925963c1c45e0bcb179f4d450a876acf3319a2c946d5c03b00065561b2ce2a5ee3c94bd062ef398e29d99822e0002380ae43ccba9c352b7c959c440049278f03, 0xace9611d5a4b6ca84fd8b800049b0f46e654e22d22a15784347fd8f0fc002c032ab0d9642fb3d277bec3ab8b8b02fad25dd1acaf69ece64b04e36b07c000cab0f586cb35bb78ca3b778ab11cbc5261fb650ba0f98c181e5b, 0xed2ee514a91bb6004912a9781f28c07e1c98fc72969d9491c6e365c6dc2c5e8dfacf5c7042160ec00090a9c2771b86e92a979462c05d012417d9e8574015b875926c3d28c3f458e16de5c58b80fc002c00921ba4ed4e6d6, 0xae614d607c28c592b90884401f8000573346144ac36bd04ec3e0000ae8e087997352a716f92bbed208e2124401c0e788822424ec75964c1d1b893206440ca82fdd094787aa256ea647217f96567b618475e3a5f966e1e67, 0x8b16b6bd1024b035e8d38b1c8ab2a110fc45858ad303a418a0420e6d942e0006f44b6aa1be10f0007877da8547554ab0135460d186b800a6f4c4df0ba0005d470083a342e000657ca387a51e205278b311af74824a841000, 0x46c8f4a31ae0002b87630a6b0cd4dc1f22543f4759e30ca041462204b0b2172110cab2b85f3fa881118f2ca2af8e8e6ad4d56251e1ede34bc475864db964414a99752746ed801704a8df1d017426726cbc9b731074e02, 0xa8598c87ecac2c3dd81e36170001796944b0946d492b000cab0f586cb2374954bcbb9beec04a3a3c40895b79bbad6e2c1381c7a56c4e5c7376d922d52d947807d371cba7e46fe16c50c0c71800cb038c7180055835ea112b, 0x30a256789ac9b83e6194080fd1d45c436a0af9b241212763ad036988dc4984732a0bf28f0f6f11e4af8e8e6ad4d61a97dc3cb399d36882ca72a65d4b8a62376c012a3a02665e4c41d37737d8751c62f87038bb524ad56375, 0xa277e156945001998da85f5baf196b8eb30b37cc1197a28a72959fd283b6e5882f4258de7d8eb000b74ef8e335937075edb9621de98cdb1fc3ac001df8f47f19bc364e44b0a358a1d600295cdf3fa60a818e300015c3b19a, 0x2b58597da5bc6c5a4b9efb475462b02852b4001c5dd917c5cc006f456366cb4800606ca71b15a000b6c475562b0000a3110b14514000570ec6b0c299a9b83e61940812a2e0759d128b0d8a31102590f6c52ad4db4bc5c000, 0x6ca4d4ba000b4761ec532acaf9470f586cb3bc6518f29b8c931516b37c7405d4c12b52e841518df65a712d6412c8bd0bb8b5dab3ab595a0002c04938b2d200195657ca387ac36596498aac54a3b002f870613e3f6a495a2f, 0x1741e1a3245d945db09da92f28e8ba8000becf333e57ca328d951e1461580bc8008b0354bb0002eb8a86ed6352e5d40032a2d64aa8c4bc2ea003160f2975290580921ac5a5bcd4edf6714eccdba633051d6133c3b02a9346, 0x3fba60ac6f32b58b0ba1752e65a77a2ac93a3744b12a37c7405d4bc48b36ea1cc4d9435f2f5231f03eaee65d0ea2f46fe05c5116181da92578588795a0018b2d1b2acaf9470f586cb328e6e6fb2ea7a841285c55274b592a, 0xca3bc662580c3d61b2ce2a2545cd56096a5d50d228d7d9548f2f0f81f59745eb784aa9d30b0bd00015c3b1ac30a66a6e0f917042492145bc017d7032acaf9470f586cb3bc65196e3a23ca045e586562a97adbccecf2c3da3, 0xb0d96778ca30be5b83b1d11e4614d619a811794921099b83e6191452b4918f6464b7dbcf352db63b61ed1a233d420b4c62a955274b592a37c7405d5089b69fe620bddf61e2912451f1b28bb53ac2753b600bd000ca879657, 0x248424cd561c9e6f8e80facce4a80380a2e9085384267ac3e800028044568ba0003524e9e840d00856800657ca2668c29ac19d13c6a4212540002f9d1caf944cd18535972a3e8ce89e116108fa00015c5c5e065595f28e1e, 0x1f488c9562ac4793c6ed635eea4c594aa95ce20580d654ab12d6d7ad813a48758f47440a871750006b0c2d72caf9470f05f2dc745951242126f8e812a00e028ba4214e1099eb12a0006b0c2d72caf9470f03b0be5b8e8b2a, 0xdf65d65c082ac288c9562ac4758d7ba931616b6bd6c04308c2680d69d243a6aa3a20543887000df615c3b18535866a6e0f940c2e08492456561d6dd5811c91ab912cbc017d7032acaf9470f586cb20ee5196e3a3022f2c32, 0x17a818962b2b0eb6eac57248c2388717537c740954c14463e85e800c46a4cb4caa93a374ba8000ae1d8c29ac3353707ca06170424922b2b0eb6eac08e48d5c8965e00beb8195657ca387ac3659de328cb71d11e5022f2c32, 0xc5588c4a0f3b28bb0bca7317a00315594598952cf17900195f28e1e6546f8e83c42ea00000ba621c00276a464c3562c8adb3fba607d0000ae2e084de00beb8195657ca387ac3659de23c83b18535866a045e52493707cc32, 0x55b484bd0000ae2e2f005f0ec614d619a8113705ea9255b4a05e8000ae2e2f032acaf9470f586cb217cb70763a2614d619a811794921099b83e6190bd87b3b6944c53faac9230fab7dbcd6daee8fa33a279e581e09087175, 0xdf85ea97ab2b0eb6ce480701402e2340604a2e00005f0ae614d619a811797372e8d4c7451d9242f5afab108e84e88e196fca5e4b32be51de25ba6e0ce89e35213021048f15e70650c008c23cd239200336ea408e11c006b1, 0x3b00032be51de217ce8c2730a6b0cd4dc2f51f46744f08a7941082478af89ed0532f400003aee2e82f4f5175c545e80066e32e114118cf81a0285e8000ae1d8d61853353707cc328102e084924bc0ca82f8f23a22f73723b, 0x17078c82a3c538984efee5111a6213de05b6cab2b85f5a962ad28f2ca2744b7265cd4818962b2c3dbc6ac586cb25eb589d8042090143c54041603047b0705d7156231baa75498e41652a9c4073de974c5c00017a01dfa0cf, 0x7f801002c023b4000cd1accaf944038ce89e5e80005730a800949c432ea707c800caf94408857306660d50b8d302e00054501e2e0000570ec6b0c299a9b82e100e47caf94408a984161d8000570ec614d619a8113707cc32, 0x42c0002faadcaf94651e1e6559598c586cb38a97be23077bc4791da872e90fcca9c41a33468e43f609235c1e19ce9d0202078a814001204004902f05c7c6810000017407ec0009b1d5538fc800b1b629369ea00008c12827, 0x191f1ef02344e000f3e57ca20445c0f986c4b088146a068802fa233fa78f2b32ac3d61b2cef19461d98c0f20ae6b0cd61d3a25eab943212b9a8ed4398eba9956d353d4445029c53b308660c6b1baf790b00c42c00000bb3, 0x14163ea20470000f3e57ca20445c0f90be15e81c363c67f511a2028c440962162531cce22ff32e6a6995354764459e58545e01e9f3f404685800657ca2046416f1cacca87943944f0dc05a0419cf14108208208bc0000a, 0xba0597751ec40c88156de3bf0944d619ac3a1f26e653c9f2e260a97c40766834e22ee1f00005f55b95f288111703e778e566543c82b929bdb568e4532d674bf33a4187289d3843781e02d02021050f152880000efd11c241, 0x52f58f7dd192d295400623c541d479d635d8b310aa2ead48b800586cb38a97b83b1e593e5c6209c4714eccc142c000961452ee000f3e57ca328f0f32acac1d98c586cb38a97b83b023bc47905f0ae2e07ca16242414b260e, 0x4a091eb276000040d493a0500881304a7a1090020053591413a0000ae1f09f985335370f3e57ca2046194080be7472b0762da49084ca3c3cca98c586cb38a97bef13d88191058a5b6562c3d6ed30a4a97a3b98a859174b8, 0x3ce17d701854aa5e89f99a9b995f28811865020e89249f39583b16d2dd28f0f32a63161b2ce2a5ef88c1def11e49d10b426ac423ab09fd44761d6da7688c7ec6a0dd1c80865d4aed1af17460581aca7674d0dac7b013f000, 0xcdc8ecb8d2111c88e13a7e00015cf39854aa5e83e13fcaf9440899a8650202f9d12dc49084e566543c956a7ecdc8ed7452f4e8aca135874ecb6e231c94fc0012a85730a1f09f9e7caf94408a7eae57a16da7e00015c3e109, 0x63187ac3659c478ab78ca31e4954bd27edf891a32558cd4b6d8ed87b47ac511ab24e885943698042091010941e7651761794e68580040f04609e3ec92016a18002550ae1f09f985335370849249f279f2be5102217d3f4c5, 0xc3d61b2ce23c540ef788f242c78d1e29c4c299613e98d33696c52062f42f6ac274042091e2a020b0374720b253b2eb46b88d19bd0398b07162f4000570f84fcc299a9b879f2be510230ca0405f3a39583b16d2dc49084b2a, 0xb0d967152f7c460ed0b255df97da32566a52ad4d51cab4793e54620d1938b469cd2da00225d2d394954004f90ae78d1e29c4c309ccbd8ad32858000570f84fcc299a9b879f2be510230c82f9d12124927c96e6559583b318, 0xb0d96711e2a076047788f20ae1f08493f2485dc5e96d40caca98197cdcad694a554c3a64cf5a5394708ebcc11ba3925568dc41a303e000a5761cd525500079f2be5102215c3e10927e490bb8bd9f39583b16d94787995318, 0x4fd2804d8b96f2949364d54d8003118dd1c928a5268d1362e47568cafce2cafefb9d358f6027e00170ad0a5500195f288110bea495952f2da0002b87c40279f2be51022a61201e64173705e8003cecab2b07663195f28e1e, 0x7163cc002734a96726af0b1e63cc004a2940375430000ae79c2f8bd2c46b32be510221f0521202748b0b0c5940328f0f32acac1d98c586cb38a97b83bde23c9201e64da82cefbe632e722412df2db686c1a55ac2b6d11a20, 0x2f071a751780003ca66ca64603fda329d001bd1c40f253b3365323068c51086935b3e510006f4710860fd346afe6a09ac9b53a002e355c3f49cc001978b24e8900a4c478a8feab278564d6da61a883ceca6f41292803e8b9, 0x4104346e8b297a1f45cb69717bd139b885023cc00657ca2044521202748b251e1e6559598c586cb38a97bef11e52803e8b96d2e2f7a5944e6a04a2258b516c8af8ea57aa750c3461fe4364dcbe2f185cc0a596c043400325, 0x403164088a42404e9160bd359208cbadf50c3cc3e90d1e60004d8b97164340007c27465d6f9e7caf94408c820be7213605717a588d64594024805232acac1d98c61eb0d96711e2ade328c794ed1e7686c8db73c698532adb, 0x1e46226098035129f3da3a9a76384d6ca510e79ba1d4462d170b91f134003408dc1358c04d00067627c4f80063161b2ce2a5ee3cb602184613a6680ea2f000346575d1a898a20003cecab2b07663195f28e1eb0d9642b87c, 0x2f1434752bd95c27dc409a9a06004e49c96bb291d2581dda06e3676c619c981ca5c2c4744d000cb03b877000caf9470f0f6510e79ba09c3a886716b45c2e5804e000717bedc46560be7215eb7965595f28e1eb0d96778ca3, 0x9ea8ba502971362e6b1b8bdf62680007c8b215d009df27465d6f9e7caf94408c820be7205e9623582909022c2c328f0f32acac1d98c586cb38a97be23077bc4795a1b075856da23440f093f4a01362e5bcb8bdf758ca215f, 0x401362e59fd56554de12db1340003e13a32eb7d361e7caf944088a42408b22c85740277df309ab269555909a0001f09d1975be15c5e9ac3cf95f2881114848116459402cab2b07663187ac3659c54268feab29e6f08472db, 0x80140303089c1d8000573cf959956570be1d879651de20443e0a42404e9009610d48b05e9ac2c49b04d2b5af327a40529d6708d5f667d68bba3e8ce892f16da87d21a0440026c0f84e8900a43cf95f288110ae65c7989a, 0x83607500019cf95578ee00001c050d81d400000bb11b000378e660bfab332e641f009c130204c60d02b05e8e02f4005861352e655cad5e42706e8b9001a5c6c09c0001f48689a00048052039540b1f5e07c0004e8900a4, 0xb8251000057480a622c92014866808aee1e765d4b6ba85d68a9b8f300015d0057919c669200a456b1f54c07cde24e8901240be1ab59c49b6af1479800240290b0e678463b80019a4808009205fb2ea585e8ea19cf947702b, 0xd66af94c07cde2492cb8b60d5125e28f3da9120120b60001581a05e8e43cc000572488012019a1491655ad795304e89022c0f98785ccb99572b6c00ea57d4c8b08ee847ad0798d2cad65f562962883a80013a149ca359abe, 0xb76c2d5f6b3a6458477423d68bba3e8ce16c2614b07a0d5125e28f3da91201207a00015d000ce8fa584cd240a65acd5f2980f9bc49d0a42408b22c924022510576ac130795f2c5f7eaf142b09800015d000ce8fa66920532, 0x4001e84aedb0ef87b2883954195e926c6d584828192120ba0ec7a6a1300002b9244806683d129d062226f9830f40002b8a42401eb6d877c3c0e5505240f40002b99a4802915ac5927448100124af2a611607cc3dbc45c8ea, 0x3b27410288293b2e86e8b90001e82ba00248260949ac8102545b1df86cf183f1462204b15f26dd4d6345b0000f415d001241304a4d640812a4849d9052c983af40b60beaf8e8a6dd4daf85b000d5873d3552c16c0002b924, 0x2865b26b1d386c608774df3583cc00666400490da982d4a7f26f99a7ccf60770003588015f6a6173ab35f84b172001006566545e8794391723a9d10b90000a06746b1d40032b32acaf9470f586cb2800bd1d157d4bc88924, 0xccc800921b55c937f1b9ac335b6dec0ee22057c00666400490da8f3ca2a832be7dd5850cb667e9ac74f3fedb28940cc16a53f936f1b9440019472b9b5ccc78cfeec6a58940a39c739f4dca2000ccc800921b5962048b96ac, 0xdf42c3461c600199332ca361788d518e86237f4c0800cb03a074000352568108248405e000008012056150262c00002f9b5ccc60b529fc2bf40a884d64ba57c00666400490daa1b2be60ccc5df9e6a58af8003f9a94c1144, 0xcbc3ddc76360e49cc000017729b000001768940004581617f149a3100199332e1eb0c2701def4542c2f118e8623beafee8c1608c0000ef1cf8a902800002e8cf3800ccca800925d36a4ec90e1eb0c2735603bcc999711981, 0x12416eb56250c659deaec07d39c889677cf19e539eca5103b5cc6330e89f8005861388162c125c54bc950dd16d2e2cfd0920b75ab166250c63c4b3bd5d80fa739112cef9e33ca73d94a2076b98c661d13f0006763b476800, 0x5e56184e205b7a2482da93c59896fe2f71e259e2c3ea4667bcfd20a8c35aae0863ba2fa739112cef9e33ca73d94a2076b98c661d089000c3d6184e20504408f326659476f6acc41df31613f1815e5745b4dec7167e97b8f1, 0x42e62828ec07aa1482db8b0a4001a33e90a214400160047997320f84d808b0f5861380ee51cf17b6e9c0625080a8c13f112c466077d0b0d1844800586138e9d02af22247be2c0b0bf8a4c89000716de4399133df41cf7800, 0x5277f31280c80ba604726a7ac940890522ce52683a17ad46042d9efd80d19f4e630c7b2a30e5e1ee9e5be6363ec2bc393680a40002d8d77aaf5c789ef0007bdc5b79ba28eab0181000ea3383dc5278b312dfc1e259ca4d07, 0x4c6081d39c60a474829000ccca8251e1e4006d49dcb12c849282a20adc04890eac20a976c425cdd47b116e70353380cd1602e8819963a8de31f732e641f13c5ee0534c6081d39c65e535a8158613879d02a30463867162f7, 0xd5880092505dd47b110206adc9766b5884b81480380a0165d202bc40a40033320036a4ed504b12c849282a20adc6a4828124bb35890eacb1097298eea9c066a78e7045a818f66f1ccb9907c1608fa5d0bc3c4658f71d4053, 0x39e04aa101200057cda93b81c4873305fd5965cd7812a841480066654004b561b52424149d8522865b2c40120006d49d9052439995001296249029182d4a7f10da3f8eb40920296da6148001b5ccca825896427641490812, 0x2bf9982feac400490da92120a4ee070523a7ad53525cce16f4091aca6e65cd49c79e3509504b12c89c8474821fa2f47b8070100240ac2804404800421658f4c7b8000bf99b561b50a474d2e26a2be4ee0710524368cd4d37, 0x1ee000dae6624857d005033fa60c2feacccb9907c0070100263605233473e1554204e0801c2a04d61480015f8d80240400736b99892200a067f4c19e30bfab239cdf32e6a4e3cdc8514b2a1296045ad52e2a002bc9c29000, 0x8e737ccb9c790482278d2c8422386c8bdd6acb2dec107a20280604c0d10ac26000d441a034000cda13026000c3d6184e1b5ccc490afa0002540e58a2007660f3266535337ccd1d28df3c632e23df5a305861922400000bb8, 0x3020001002136b9989220086c440a312ca06880fe9833c617f564739be71e41208a58cb2080d9d6a028060ce7b859c004b136b998922002be04a1b11028c4b281a20de2148fe9833c617f56665cc83e07ba6b2255c8d6597, 0x4a0605792a1c418b3128f12b220e83a250a2e2e2c2e3df356426000c3d28c2d9fa7abb00e3063ad7544a48510a20009a8637d218c006f9cb9580e30000bea130f5861380ee51e66d5999332b0bc46a8c74311df576346073, 0x9626d73312440057c094362205189661eb0c27281a20de328c291440be60d721fd3c7ab332e641f0130108202ce6b0cd1cfd7f5ca6e46f9e2f2a32d58a5950889531508cb0476b59889b1d25bd8d633a1fba77b681406405, 0x1e7997320f89be59ccb9a94d73c6b972717af4412040820338063dc0a2003508400800000200500d00a290240a20003bedb90470a6fe2a37c130006664004902f9b528857c095033c660cfeae40a4768262a01fd49409000, 0x98b5e9625cc21414a3051358668295728ca144000120efb6f33200249414a35861380ef32665358668df5729e388f106fad18148001b53c67f42fe66d584916bd2c4e48810025cc21414961460a39c1356b5cff9fb3ee51, 0x38f3c6b705217a148001b5a265909090543d417756660bf9ff3f67dca3997320f87a6084120284d70682105c7c6148000120efb6f332002486d5100512c941752e100a2000da8120efb6d101fd3c76184e6660bfab100124, 0xc6000da93b20a484288120ef6184e03bdb79982feac4004933266543ca54e9a6aa26148d619a37d68e78e23c41beb460630006d4909052c99990012443d417751ec40d0e42feac276a54e9e704d59ff3f67dca34dccb9a9, 0x20a59223238d4a878288000efb6c263fc875a9431863000014021823f9004318000241dec309cdb7999001240a218e8184c305a94fe4df87a6b0770510000483bedbccc17f562002486d4b2063d4b1bd2e50552c74d16c4d, 0x2833c01784c00017cdae660241df6de7fcfd9f7288f30986aa6b40e4bab47529fc43768a880120000483bd86139b6f331240a28dc26471305a94fe4df87a6b07704c0000483bd86139b6f332002486d42882304a09c31921, 0xa72364df4f4a22c8585e234366597b6fad5ca731868c300c1c6e073160d9734eca624a22d5b98c5c1d1906260c60016ea2830b4df7a9e34790b8fe4f0508144006661d64fcda85f5baf18c119735271e6e29c532ba2959fd, 0xc5cc83130ee1e62c058a09ce77377a6c873c18c002995d07f0798000e61d07729912424dc88ee0001d0398b0162e6077000ccc17f3fe7ecfb9459732fc3187ac309c07728cda8125bb993329e34c28f34cd8ab4a819e5558, 0xc34c1d8ae081e60005813f1dc2c739ced795362e5ab2a55731230ee001998da85f024b75e30ebbc01302899bcff9fb3ee5165ccbf0c61eb0c2701dca327f99332cdb0c74dcdf32161788d7b6fac61a31838dccd3b29895ab, 0x942348a4800de387a5185fccd7809fe65cc83e1791be3a454aa14c468ca988f0d2d816b67226797e21316af363d86ca48009b172d5952ab98918a200065ccbf0c61eccb88b0d3211e6bcd83af2c658218fb13c7844800665, 0xcbc8455d20366d5a89b954aec59c0061ecc8bcd8f61b2be002d49029c85640020936b9989fced79451039b8bde8e21cc3690bea133fe7ecfb9470f58613928ef0664cca3ea952b22094a2de699ab052585e232aac445951c, 0xb0c27378ca3bc1997320f8412e61c414947823ac8d583faac96dd2a4e45e5791be3a454a99cc468c34919ec02b28615b95fc4d8b47996770e95f0db1452981cc0ad5b8356501949000e11caa4c3020037a2584b643dbe543, 0x22ee55994d438c000db1c27344c963343732778a734236c000dd94f686708001d43e2d80c0800cc99950ea33a1059c00528b788f0ac8001606d73313f9daf28a2073717bd1b485f5081887725dcff9fb3ee5165ccbf0c61e, 0xa1047b601816ae68ca5a57c3652c0036a696d6f7a388df6d80e11b6734719a1b5e2fcd09aa1b9732b15cdb906fea78d191972ccca6a1a3000d6f7a34b6d4d80e139a36ce237d9de684d74a717e732d5562b9b720dfd4f1a4, 0x266824001bc370e54e30006a8d0cd31c2000cc59a98f36c001aab9629e53c00665cc83e25252ade817d2e94bdf2bba9720310c580d1a6c04652c001a9274f420c8053460037a375c3c95251a581ff9702fd6040686ea1dc1, 0x6a2874dc378266d6db1114156e0dc60c53840019db89724315b538c41c874001dd414de0dc15072a82800133412d8962a0a000d1cd31c66f04cd04a0a7223250736a38c0019de7a266825c8b8b58a29c6239a414001c7b54]
private def sub_c_0_6 : List Nat := [0x58a2adc60c5710e65ba889372d29ae2116da8d8f8b7043c00055a0e6b2dd9c4a4b43a0004636d6d6874e30ab41cd65bb24b4140019db8c6b8314f89f47027180069f676a79a39b6116d019ce7a118774c81c266c71905089, 0x3606c000fc6602333d133158ce4eeb43036a78d33540360035166bd46ceceeb433219e85321e6d08c1cd01b46231444b9803600351b4f422dada198d4620019dea3cf48d51b36d114e21b58c418a635ba230000cef3d0a6, 0x6d6e49c735148e298a612f73c3240036d7206450733a6ec7d0c8800d3e3ed9f0aa158e7499800676231b6a36322875c61c618adc064800d3ecece13406739e8eeb311f82319a190692da1b69b832282844a1d718e45c80c9, 0x1889f1b8383d8edf4f81f16dc320003896ec68925b592980034fb3b1903ed9f0ac154a7dc4b8fd8e310999b75e2d65c324e25e0034f8fb67c320651331900034fb3b3bacc47db3e668641b41b819032864933322a7dca889, 0x6b42a056358496321b439741edddbf2f1376e71af8c4707b1db79f03e2db864800d3e3ed9f8ac1503286339c190000e101b192320db33168e6880d800d3ecedad0fb154cf99a0ac190da106a3525ee5ca62f13724cdbbb5f, 0x66a3251a92f6b42a0560c86d0a7846b8f1500034fb3b46c8d47db3f348da1b68ca18c6e86429f72ae2444a0c71ce745312f000cc1a3a9f53c324c93686da6e864193720841bb9f5496ce9ac0a91920034fb3b53ca7c7db3f, 0x14c311cf11a000d8cef1a5660e306391a000cedbbe7a14eb19c68896a8469c28c42a0e6c7d80071ee454f8c90019e99837773a81dcd2881922a5ac1f2496d1c54800718de9270c90006f0a83421900034f81b6603ed9fb31, 0x34c93d9c91a000df5c024c2340019dea3114685998fb000cedbbe7a68ed687db63234ce07e0ab660d9cdca0c718229c6b9314c311cf0ab000230558fc718d8d981b91560019db63cf4d1c8d1de6cecc1060c7718229c6b93, 0x234e249788c49ccd598a0f03ebc0a6b8268e7c4c7b5066054063b9e03e0035066d7139e9ca6c734cce40fb7d22ed1cfa18f6e6cc06381f0019b351b936a4d21782f1ce883db9e753e39d89780053e469263936ecbc1ca6c7, 0x726ddc98ac5234d3d1aa366a0455bd35c25ee254fa9e6da468000c729c6e59812f000cec8d38573c45062b822340019de9ecdba873d0896eeb1462150704d9763914672df5c035b02c0700fb4b2340035198d262b147de7a, 0xcef36ea1d479e8448c46cae09c9b77262b1499b7d700d6c0e18d2344bda891803ed2c0e0006779e8448c46cae09c9b77262b14f811a25ee25a894d729b1d27b392660014fa9e728541a7a3546cdb497800676e0b3d089, 0x3785406533236c0019de7a112e20530a7d8ee5127a9e672e48d21a6662d85b208c372e30c88006779e8530a76f2e006527c664535a38ab0385300033bcf4e20530a7727b1dca29e34ce499933949e45d26b7968e2ac0e133, 0x14ed95c9a9f03ce31c10c73e0cd09792f000d95c9b76738e25259506eee08989f025ed38dd8006779e844b8814c5f49819129add9ce1172a03299c9bc6c2d0cee9b7000cef51b6531b9e9c40a614ee4d9ab7269e231c8991, 0x676d99a394d2fa4c1a0e7a113b1dc6b9372829c5311849ece4d21a6662d85b208c372e308c0006779e8530a7112d9498118700df5c127c2300019d930cf429c533806fad6cf8a7c230ddc0fb4b2300019dea0cdb9e844b88, 0x34ace08d000677a8f3d089710299c99b737629db291873c31d983343706e5ae3643e89f0c691a6e4d451aa9f53cdb48c0006779b351e7a112e205339336e6ec53b652a04bc8c351ce99d73b1f069e7c80e1b8378d848c000, 0xcef50e6bd479e9c40a66c26d853b65726468de1a673ce7063b3029a539a4b560322319891a000cedac67a71029853b9323432846b9e73831d9814d29cd11ab08c34acc48d000676e2053b93664ce48c24f4f6d8dc808c, 0x66a231c667a2606e4dc36431adc8a80ca6644c0006a366ad3c4618d718d90dc930000a7845a4f724ce4dc12f000cef50e6bd479e9c40a66ca4bc0ba9e662e49c788b32293cdc33902e00350e6bd468d51b0176dacc44612f, 0xceccc88a1bc68605c0039268e6e4dc14d29cd10978006779e9c40a614e2314fb31724d1cee9de29ad119914e194e788c000677a8735ea3cf4e20530a76cae4c0bb35118e44c892f7204c1bb39c2303299b33203005c006a3, 0x73c31445800664ddc46b8b72c2b045b383bc63da236366a4c845800cf45348c0ab23400098b9d6ee3288cb392300019de6cd46e4dc40a7cf429864b653224680b9187184bd4f1a2720cc47e33436ed59a994ece8e733a8ca, 0x6b0d8499b6531a5300b88b4f8459bd33018e22c0033bd479e9c40a66cae088d332116234bf353688450c73501160019daf06ef9e9a3b3218c32998385116d251ab723ecd69628aa158e3d9c0893bcd45c6b446be45453b82, 0x6922300cb3803200351b3b726e2053e7a14c325ac361266d94c688b738e246529f53c92d99339720070a811769c22c0033b726e2053e7a14c325ac36126622d4fa9e71831d9814d29cd5845800d46cedc9b8814f9e8530c9, 0x6659d0656757399d8dc9156b8078006a0cdba8735ea3726a79b29b86ec079bbb822627c1ab3496a65f80c11469c0600033bd439af51b9371029f3d0a6192d95ac36131a4cc459a6378e79bcb9c6e431c0bb302fc458a6b56, 0x23205c0033bd46e48dc38814cd95990ca11ae79a492f3728d5b237231a0780033b726e20530c96cae300c3923726e1b191866407846818000cedc9b8814c325b2a9e7200600f13173addc651196720600066cd46e31ab353, 0x6b69f0c6933704328de1f1664ce4a81176a0d380b01c6a2a7d4f39002c0019db9371029f3d0a619205f63b9453c93dc933934c775b21b9718de84624e67005c0033b02ee4dc40a7cf42986481853ee48dc01e2fa461ad0ab, 0x68ecd14f8c771805c0033b6939e91b1f26daa7c45389412e340b35114c29c6201702c0019de7a112dddc2b9e18a31dc13656607c0dcb726b8d911b11503ed2c0b800677a8f36e9ecf4e20530a76cae4c6481902ede5c037d, 0xcf43f198b35348649a4b683743205481602ee2f24b8ed90e41cf29f18ea21c90160019e903b8ec93b25b4b6d72005c0b800d439bc0e81700005962816000cedac01668ea7d25b6d6ee64d0838c6b805c62b826de7c40b000, 0x3a457f16ab702e05c0038bde8a21bae660bf9ff3f67dca38787fb88d92da5e543d0c4cb997e18947997320f836a7f559556a5423939254ab02fe521672967810d34d2ba57080b5729e058be17bcd205c0001b6602a365339, 0x30c49b060a20605c006a33b8060006660be6d56e8eb09866f3fe7ecfb9470f38bde8a21baca34b0f1af005127f3b5e5144509bd4ac9fd56405eab52a478952d4e2a5e405c0038bccc17f3fe7ecfb9470f664ccac47119be, 0xd329e6955ad54c060006660be6d56e8eb09866f3fe7ecfb9470f38bde8a21baca34b1971c46c978d7802893f9daf28a2284ccb9907c0175b75612308ea54ac882528b8ea988f5ad6aebc97b62ac478c040a6660f2ff349db, 0xcfb945e35e00a23b8890b00c787ac309c9464ff32665deb3b5e51440e6e2f7a149510e21baec902e06185e232aabd9abe3060f9a589626c145580b800ccc17f3fe7ecfb94778e1e947997320f836abc8df1d2a634925ba61, 0xa2b8330388e1a15887ea2045b6f96d946a30be119215abd5a83cacc98533891137032d4f40019000cc99b1900320008932e65f86251e64ccac2f11af6c60c1f34b12c4d6ad9062e0300033305f36a0496e8eb09866f3fe7e, 0x65dbc65193fccb9907c0ee22405cfe620124a71c5b79a6e73c0c2f237c748a915fa633131362d4749600ce69c36c1d7c2fac658d97a2fbc9605c006fb68d9982fe7fcfd9f728b2e65f8630f586139bc4da8125bb99189314, 0xc36c498a628c1981c0de365ef92d96b0fc958f4734a571624a76bca87b3877a86237e75650cc21a0064002f95f792c0d8005f0beb1b64b5f6064000b00be97431e6636a0496ebc61d7780260513379ff3f67dca387ac309c, 0xc3187a51e64cca06f1b2f7c979357d61b60d81d8a63fc1ec4592b28c519018b01b0019982f9b5024b747584c3379ff3f67dca257f0f0632a4bc80beca1b82c1e35e00a2cb997e18b0c27378ca327f9931362dc645517a019, 0x320000beca1b99982f9b5024b747584c3379ff3f67dca387ac309c65ccbe51af22be0640daf4c578917cafbc9a0731ab09c0f8d186019000cb997e18c3d99332af8c36c1b03b1462d8ff07b1164b89f203020380019732f, 0x22582179b135e58f306607036c2715b19c6ac3b1eb1ac823480e1fcc40a729b9cf37c74a62017001bd4311be3a53100e00063f8f18a81b00005f650dcccc17cda8125ba3ac2619bcff9fb3ee51c3d6184e4a3032c2f182f6, 0x380033305fcff9fb3ee51c3d6184e1b5024b74fe093719b243a51511c3f68c5be28c06c00623c0da41790190019982f9b5024b747584c3379ff3f67dca2cb997e18c3d6184e6f178d997320f802fb286e019c45869908f3, 0x320651b601e001a8f35ea0034068001b5ccc9874cdae03a001b54ed7945114201c62e975cc01da54ac882528a808f1532a7bad80545ad972e070006cad9073d392611f54cec88784acae66d3874f07c5bd81d000ca706afb, 0x2a625e6c81a001b2ae06c86d53b5e5665ccc17f3fe7ecfb9470d315c1b82180b2e65f86182e07c7cc3726622de387a519b54320722c3886ebbecf881db234c4feab212eae52c52a98736a679813789e1cbb580340780d000, 0x1399973203b02fa337d019d1ec5704305c0f88cafaf2c62c7f1f317c1b89d80e409478b17be34c6618ca93c6bc01477893f1f073cdf1d298834473eca16236c0dced7950f4a22840e8daae001aa1086d0fc2e69964698900, 0xcc3b28588d30e8dab07daa20696672b753a998da301e0007b1231fcac406f6509115e1c9c501e0002c40d81b00181e5b314c999a58f81d000c1982e690380033305f36a0496e8eb09866f3fe7ecfb9459732fc3186b0f586, 0x19982f9b5024b747584c3379ff3f67dca2cb997e1eb0c2730c665cc80ec0be8cdf588cafca35e58b17bbc627f78028c3275c0697de33c6c0731881dde273c7c1be3a5310319524e4918f6261a675612b2db03c512caef4, 0x24b747584c3379ff3f67dca2cb997e1eb0c2730c665cc80ec0be8cdf588cafca35e58b17bbc627f78028c3275c0697de33c6c0731881dde273c7c1be3a53103195216234c0de0f2894a9420745657029454047847e8e81f, 0x6aa3696d08a66b5e2aea3602e0014f29f72e22800587a84b6ec512c40ca9a8435bd80224005861398b17bafbc6c2bdd71cf5081cb30b8a1234aacaab2a515034cc2e4ce4775ad3494a9612db8bb671603a00003d9982f9b5, 0x94799332a5d02fa337d623033a3d791522bf8b319af737c7480d2fbc6c0731881d03c07f650af0e8510fe6ab122a71c5378a63a011ca5a4b7590449fd5655868258a11c863602dbac4d6d16ab7ad550d6711e70ab349b635, 0x36b99ab35a55b768f6e81a001998da85f024b75e30eb27f7802619b0a205d4c9fc035696b91ec02e000dae665b7a66d181a00017f331b5024b75e304c1d666c9fde00a30c9d71cf0c79ff3f67dca2cb997e18c3d6184e03b, 0x33a3d7915fc598cd7be71d94c40578910e4e280b800ccc668da85f5baf180d13f9be608cba9ca5638ca0cb158e9f50954f034003331b50beb75e35843f806b6dcb10eea44cb9c75394acfea349e05b017ae4a065440d000, 0x5dee1c0e000ccb99312b11d4b9bb331b50be0496ee5e12373a636fb11d4540e0005393c0fedcba59aac0d000ccc6d42f8125bb99332bc602e6680d1a9a6fbd5489e34787f33fcf0cfd8833ee5194787ac303b139a337d623, 0x5ba3e34a58619bb6d7b89ccffbf315310cfd9f72895fc6712cd618533473d741be3a5372190954ba2be6dd339885486881c714de3405640342387edbeac49916da2045a85e9656a59ce2f7a2b77374bd2f669c357fd3025b, 0x2a5c6a52d18ad4c6492e2203c4dc0e000cb1b1c0f000ccc17f6de7fcfd9f728e945e58c190af603a003331b50be0496e8173876184e03bcc99940e68c5e5beb1181c001997326256238b00be6e36ba954e05f4b999971012, 0x5f371b5d4aa702fe66024b75711c3db7bf2259cf4b86680d08e1fa99296185ac48b5101acb7c5196ddcc5d09744ac329b99ff3f67dca36184e694ccb9907c01c1603704938b6f3bed2f81d6166f8e915fa6736f694bf, 0x5c4a737e44b33473c0d08e1fa6b2df146b986144ae7fcfd9f728ae8b0c273328b0124e2dbcefb4be075790181639cc0c000ccc668d66db30b0ca6e05fcff9fb3ee51d29997320f86166f8e915f9b72fca95185ee3db2681d, 0xbe0496ee64cca05f376a55c49714e1c3d2961b6d83b1399ff7e67e8979f4d618533473d746519b82540d08e1fb7300e6ca031a337d6235e46f8afe2c9b78cd7b95203605c0001cd95998da85f024b740b9c3db7a973725c, 0x39406372cf032ea129cd29bbe44130a2886c4fed18190320000ce200320033305fdb79ff3f67dca36184e03bd2999332e8cdf588c0caf22bfa3f166335eec4338eca15e2443938a032000c11fca530f484ce0030003331b5, 0x187b32e64b0cc106eaf2b0128c2fa84df2a262c0b27177546ba49a343cc7010fb5a05c0066636a17c092dd02e60ccc1aad3109c0c877c3d1e5422969e1450c11fc2134a409000ccc6d42f8125ba05cc199884e6ab4c6db, 0x7a5618123048d68146ebdc5e46f85d1d2132032c04dba849400b819df606e2c2d61699728d5e427005c0061eccb992c33041babcac04a371635e8d0f31c16b40d10f03600332e641f03374a2584f32dc0d000baae2059019, 0xd56ab6e081d00195995659038000dec300360005b0574001e84c1242526b2194089e2254088883bf0d8fea200fc5188812c87b560470b9ccb9902fa6e024b5e388f8d58a135fe519532765d3373b50e4755bd94787b5aba2, 0x3e0edf34320a393e5c05100015c0de1e0776189260e40c590829214000484e2becd4744b2ea6c9fafb33a418729da2302f470130060510004459e3de09800000bb005e0000e29503d9973230403e0014266ad4c0740f000, 0xe8003519a10e40004c05724805f072060f4800b23e612a4149493bbd0484d64328113c408e5665417c791d057d9a8e8ea6d7d99d20974872e88318000ae4910007a12b3c40b93b20a260949ac81144cb25e8c9006f0f586, 0x11381f1a0de994834f9b7d0e40015828a71e224002f25e696444872a4047c9cb8c0e40019d35cd9247e90089000bc9c592b1ae3828f07e001879794a38b198f09b8b3f435eb551e1c04aed490fc44bcd67dee1f61c881b3a, 0x3f128d03124400f98d609539ea114aa2da841d2fe65c6ea39d2c07e0e435c9c35bd5b997320f83b731039000c3d28dbaa585e56034803bde3479a52f71c085c5f68fad5a2c396225f8bed68636c08ac55135bbd76b360371, 0x9474e887ecac443b54463f1c21e68fb8c23e1d000099de3878df1f839f509169244002554aaf2d3128cd607271116309b8b0fc7e86bd6aa3c4d470346b5243f112f359f8fef707948e47c81b7a0e40034c075133bc70f1be, 0x45a4910009552a2e979698de328cd64329e32a64fcc03f0266c0072df61e1c4458e3e4aed4d6a26ad183a079c4496dbe2a223b295a9eca5183b522e2b5f61c8004585e4bcd67e3f73c47d238e10f347c3c8000f1bef0f2f2, 0xa526b00d8000ae8009207a12a2600b92027482ebca98459200d601700015c2886302fab00b80013005c9d8572484a50007a12a5932469811c416f41ac81006e89e0e2422da7886352a1c8092bed4c12c0b800c3c6f8e7d42, 0x7a601c04063480799ed86300015d008769044e85212045865d743d30a21a80400753165c31a004513b4e63dd1b218c0000800e4e8521204581d900be77b68b54b1cc0c6000d499700f4f8288000ae8049d12014805d05d84, 0x480799ed86300006c3182127465d6f8574021da2cae8048f442882306c1d03500800e0a0900a45314cacb8797b6fc9004d80f40014b6b315c1e40026e0e59443a000ccb991358f80e40009d0a42408b03b05740265e412e8, 0x4ab0082f0490000801302740282ccb9e6480f9a2c9df0481f82f8744d471c2488980b0108208a0001782ea551120003b1613909d83f0000ae804d619a5313710587a0004e80d9975be15d740768b2804318247a201c0407a, 0x9f8955faa920f59542480052c364822640f40003b4590ae8049d1e64161e8cbadf092f45e98240920009d05740282ccbadf3cc901f34593be1d8900a40220981008a7a4fe8e3e37caccab2b85f19a3cb289c84daf14b6849, 0x400981381b32e1d90093a00e020288360d41d2cb9c82c41e6df84cd747303d6550f20033384c0980003182004c09c9d01b32eb7e410a42408b03b4590ae80408a403cc1266e1df0101441b06a0e871d351613909b4b10ad, 0x1180002b0550bc176e588b0001e42b84953018c1002604e06e411972742909022c0ec80408961390fedea3d6c6e71c66e5665595c350f2ca2f141a07a0181602b44e0c01797288a0004e8904288da02c3d0000ae1254c063, 0x122000900a40ae491003e602e6a4cbcf511d58773adbb0a7f66e07cde3164efc825beba32b32a0be1a8795322c288ce405111a33a248d478a0902c0608ee1a80012014802805c4689c9d80308d001164905cb3faaca7a2c2, 0x481ca1e06811a001e941a00a25c001fd015118202700481cac609300005cd48572488027a86a1b265e6e5973984805208eac3b9d6d9fd8b277e412df5d004699161446720468ce1a8244120274e12200608d001105f4006, 0x6eae2040d743dc529280a6000a855fc901300001202588718e4bc8b590afdbab883dc206ba09300005cd48572488027a86a1b265e6e5975be23ab09fd8b277ce3d2cd6a730900a4dceb6c3e4825d00444689319d1244b825, 0xa580c35ac5f7b8f4cf380c0d0af8b09c80e41a00041c7a80143900004a33b0f586de215f32e640e4c107c0680bc24f1562310227eb1b88448b862086800009449ae9130dd5c40a610229eba1803c0b0049800002eec53800, 0x32eb7c3cc590c60984505f38ef482b849530080138740682909022c0181542b08b7fe231005610801a020000048095100ce0af165009df3fa60c900a4a5065d2acdc0f84e9743e6dceb6ec2c829ea044356ac1b271ecb88d, 0x4879ec330419a3e1dfe944ed08a0e1c5e0e1a045af724b231ba88d5821a8340006b707c2788d0018aae7d965e5bec3538b6b71605f48c83e13c4580025cade7186a0003bc3fdcf0d00034a1c53b70882a8000221d89d01b, 0x4b167385898e0e29aa0c8c11a2340007f1df6eb152bf14c00066c908ffc80d02a1ac7724a50a7130000edc70de81aa45c7f369c80350005821a83500032e6081802204622dfb94a340d96b1ae9e1725c49800002ea445800, 0x148481160769041e408adf8b20982f9c77a4090f3e65cc8a42c3304b2e3e174201401ab0efbe68e19c06cd2c808185593c25b61a0ed8930d423453707916260da068000480525966ea494530006b71c066bbfd284e8900a4, 0x2f00460006b725e29a4a7162f96554c0f4003859b492e1a80008a0be1240d997240290088570d13603508c4501a0004590ae804ef84903665c900a49b1646b09fd0d40000d9970ae1254c06304009c450740681003d13a, 0x6b62355b541a98bc86ef0d2f32d44670a11a002c3304c46bc866e941f04e85235ba9895ace08ce169e6d208d001619820cdd283e20f47f3b66803507a711bd03d0006b61e846d4c5d4a6dc587a0009585f08c71692846800, 0x2265d6fc597a4090f3d866083347c3bfd2815c24a980e80d137651b2eba03429617b1c082203534f0ac9bdc85cb6d2300ab221e846ef413cade7253b25cfedd23f72041ab7c88c0d000052120b2364ec330419ba507c13a, 0x761d83507a2c7a33166fa5e588c35000d28fedd208b7ea56ca51a068c1e8005866093997906ac461f474311a381a8004ad94037435000cda120240000c609c130200f222b32e64036a402f9c70aa1009d0a42408b03b482, 0x3665e412e85be18c138260401254c0791159973205f0e8a407c1c7b2e0d066bbf7a4090f38400aa1a00585e0ba22676da12d4986170487bb72edbd93d6a80d1406a1063c450b8bbb0d6d71a678c406c005866083347c3bf, 0x100b081bdb787b28e57072480526370ef16408d243ee12065d319fa78c2000030672e7ecde30e1200001bdb787b28e570721dc9d12014815d4826fa4860cd53fe3ee8a2b3d6e58e100000768b215d0093a24029008a2c, 0x1f337c661c7390ab6a184000187b28e570721dc0d8110af0c1726372364d33725cdbc71e3484800187b28e570ee06c2b9833306aaa20175bb1e678284080000088a42404ea2c81bdb61df0f637ca395c2019738eb7e6e81b, 0x32e6a4e3f03c3b3c6b753852d65d2e1cc0aa14b82f280a40023ea7001415400040db606c08857ca29b8244305c8544ab8f986c1240017f186654d3ea80900000d8110ae1df0f65107395c204305c8120a891bd57b1a81985, 0x2f37cd61cf2eecdd3506a0001036d81b86c4b088146a06880f1aad023208e39c8410cde978d9d6bb0c35000081b6c0d8110ae798c2a0045018d4e42e5081a00027538818c00040db606c2b93b20b79af2addc1c05d1022d, 0xa5c8ed9e2e063a7a96dde80aafd0ba0720fa000206db2ee06c08857d6a9733827285db0e25ae03347471cc32d7cacb5fd87b9412d6d8ce02b551e20720f21e8001a927408c13bd087e0183c800081b6c0d857a070d8f186a, 0x3615c351092481e8cb9a9beca717444b0f40002b86a248424206db0360443d1cf33861d3ac2e0f40002b86a2dc4909f90955baac206db0361e83ea164ca81b80ebf0f400341040db65dc0d8110ae9d69619a3a27f559432, 0xc7fb0072b12d9491f34e1b23e40d83b80c6c408500f01bed2aebe800780004502204dc4e0608b000abdd108a000888038080130b01e08a0780001402404248156aaf0e8f881188a0019ac1e03c000544a961e112000206db, 0x140dfc4680068d996c3664608375795804bbb6d16987d6aa10cb8f8d563375d52e5ac76cda14ab92e237a38ba92a247251b40a22c038081191f44600014f0d41088c000d1ac00dd2bf99332aae07822d02819a3627d88d49, 0x11800332d86cc8c106eaf25096952eeabb7bb6d1698732e3e066e94a732e5114320f60f04608d40a22c0380801233a3ec2c77e0841e00068d6006e95fcc99940cd1bde827d88e3f1cac4b65247cd386c8f90360ee031b27a, 0x126002ac58011a3805a0f3c9ae2c49eca1c2210515d411a000734a5d00474aa5d2126002ac5d3a9620f60245af5b2a2c0d511a002c032ecc99940cd1bde8c44595d3c7e20c72b12c9bb29a0e69c36be859b07c97893042f4, 0xb01994508d755d4b84f0b44cf6b45000048b4736565e1316b62c4d413c2780065ede82784f8f2c00278006581e827c006f4cc99953c90f6f98693d098001562c066568c2307908dde82846baae7114ba2c5adaf499f604e4, 0x134c2c498000d01eb32840b0d991820f80ae06df6812022b9024eabdb63374a1e3478a7130888a072a2139975084fe5a69985c5dd0b5a5d6a61d16ab24bb2aaa15bd1babc8af889078668e94c4127bec505d37162d01e000, 0xb0e5dec519a3a50d9035589882265508e14ce2f7db46118234790a80011605a5d310635522eca14c000206db03615ca32db86d61c920a000015c0dbed081b6ce7ad70c64904d0000ae06df681227e6b254cdf1c665e78dbb, 0x6954704f0f2b9406467015102f10bc5080f20c36023314f070f7879000c2cafe4dc58cb997e221e64498cafac7f8d65b30915200024b0b2bf997320f80ae06df68120d004572040db6336a152c4b99c1395a535205e60537, 0xb0d99182057036fb4090115c83374a0a8b4a6a52e8179814de5a5872ef628cd1d286c81953432ab02271608e55c2a43c8b4b5a0688787900150854aa80252ab32e641f0c2ed29a9a6e74a624b498035f7a15f48bb2b409b2, 0x24b5a854a45d94d06529371500025a5334b829c00040db7aac1e0680f426a962724b9996c366460815c0dbed024334505a50f26a579017980374bbd8a9548183c8000d01e824b0b081b6f5583c1354b1396704b9ad6a1665, 0x988bcac00115c940c44eabd29192aa4f0b14974472db9e48b45417312cabaa1d2f1ae2a9a52f71e346272075d814103a800de8374af8a948aaa365098b531626a39b15400332d86cc8c106e95f5e5a537d87868d4610aaf7, 0xd8040a720a8001996c36646083757958019ba504b2aea874bc550bec27c7ed492b13043d58a11cbd32c4c0000803340d8680f40481e09a09224c2bbeddb61e4fe8880c666a6e0a7ccb9907c5866092a15914586527c6e9d2, 0x9a85cf7a65e7362a0005565083366e0a7ccb9907c4c4b0cc106eaf2b0057f6dc3228acb997e18d57a504c173df61e144b4615166054a4547496f652472ed29709f1f2b88cda956002c8b67c17b2f99a44c00017c3c709da9, 0xaac260f627f1520584b0782e61d400556ccb61b323041babcac0245d942a30981602c003652f2db651732665d296a495a5b1545cf7db4648e8cc0b01600199544ca563a571a90162f65f334816001bd32f37c1540022c176, 0x3615c3407a7da0f0498793faac8440633341d6c55be48c0f000075cdc1006681b0d01e80903c134124498577dbb6c3c9fd11018ccd4dc14f99332d866092a15914586527c6e9d2022b92818892bebc99732fc31a516d958, 0xaf997320127dac103c88895018cbb99a37d372190dd93e1e40066508161b323040a42682b81b7da048346db3fa8805052cae4970d481793b4dcbb9be9543743c800d561483404903615c9fd030d478c49875000124206db, 0x1c0400919d0b1578247b41e400075d561481e068081b6c0d8110ae1e55686a212490b70632ee668e79d19b90c83eeb54b99c1392e0d874bf5f2b2d7e282d287a00e580350002e825c390250f400029068081b6ec301b, 0xd00f0e28750d478d1e29c4c222372d0384e65d4217742da6617206565694c3ebfb7a07b32e64024c124ecaa1babc8df580a732e5114320f69a43c88b40a0677a38ba92a24700e41e75ea8d9522df3ee8921a430a0db5819, 0x2ded1a8d894622e231fc5835639589577674ccf0da189f640e5a59e3500f000556a8909e5c87b5e52a36d977a727b25558719ba50ed864bd346e2c1529f7268d459ee3e3804b54c07800355840db761b4a01b02215c24852, 0xa72a10f62614e568ac3da352a61d142b203e0781e0070100246742955e0903201900002003a462207b1ee86400155aa24270252e6546db2ef4e4f64aa1ba1ed376512bebcb32e641f0156d1d8719ba513a2af1148141e3a4, 0xde6ac80fa743ca9d9eb03c04393de2af20d0208354060b803c0000175e1a8002460081360a868000005d603c0007b00380801233a14c260481900f800081b6ec301b02215c0c9833306a8e5698a8805c94add2124fe13cf0, 0x796953a4267449d8e81fbc9e1a0002463d95601e000081b6c0d85775d1cc0f80003217d56e57ca3959950f20816180e03bdb63340d8110ae60ccc1aa01e2e0e51cb111b9613cf0d315109f96ea739a8cf56e48c7b2c3855, 0xb0c0701dedb19a06c2bee5a06eb89f96e334744bb8684782382a8755b6282f42b24e903c108242ea80b27a2e9e415400558b7c8183a800081b6c2b81bdcb40c9f97703217ce899a2dc03f2b32a1e56180e03b0233c34c2db, 0x2ef4bd3683c00015c0c85f3a26682aa23081b6d101fd3c605c07e566543cac301c07606c089092dcb80bb8a007969495274c47099d12763f711b278dd1c8ea25568d311a32b1969df60f00001701e0642faadcacca879040, 0x600da2584c78a49297ebe8be4b00f80001e0642faad081b6c0d85707865cd4df6538ba239c4b5c0490444369e27f51022328c4b29aeb345e4441e00001e15c0f9ac0780f00001703217d56840db606c2b9d10790d88812c, 0x1eab72b32a1e46b0e8e1d2db4bc502063925e80500b88d0181283c0000672be510ae0f00380801207cd619a89f0a81301f0000f00400701e0642faadcaf9472b32a1e41036d8cd03615e39d6603f4c8cb9c80a2a7011822, 0x163450aacb5b5eac59eb0f400000ba50f200000bab0d000000bad0aa0000500b8070181383c00003c0c85f55a1036d81b0ae07f3723b5c5bf14e03ca6512c9243628d4d40f80003607f3729c081b6f7e0575c40642fa3b, 0x4cb6355912927f0c8f1a3c84f6969a96ecacca8795860383374a01107833a3ec26744155d41d93ae623155085e4548414db95e1a0f44aa9721e410d801d21eddd5f18b06c0d407a716d6ea4a850a838288c4a4747aecf855, 0x86403c00040db607e41017dd488b1c00f03217d5681b0af1ce9906325278d1e29c4ca4fcb7427cd54d42a807010024673ba859099f102401e0000c85f081b6c0fe3801e15c0dc73a6488b7548202e18d4e66aab7ad156a61, 0x3cc07c9f97703217cb72adbf08a4c281b306660d54279e15133553963a1540000f0321036d81b1f22e00f80003217d56840db606c2b80f242414b25f82cb78c92017a0a65e415f640d8752880f0001036d85703e03cd619a, 0x81b6c0d8579047280b929dea4249fddb2ee06400040db606c2b8190be03cf31854008a69901f27e5dc2ae1f3139a80780003217d56840db615c07a00bf0614f301b0aa18cf1a3c53898613997a7215400040db615c07a00]
private def sub_c_0_7 : List Nat := [0xc7740296ac0a40000b9a90ae8009200f081b6c0da2ca210d83d000306b7e81e6ea2018c0000f081b6c0d819df97da948190001036d81903e06c2bd2d5641554e530a564fea281900065f375390aa0008812ca5a07c0000f, 0xdb606c2b8192124a78181900003c206db03615c0c92440005ccb9a953818c3d05286c5183e85f5fe8ee99535032000206db0ae06c290884408000b9a92490d8a35720f465e78a5cb2fab0e707d00003c2b9240368000b9a9, 0xcd47475327484ce893b1d03b2f38fde2ac4608c6eaf71c9a35d23d6955a30710210e63585806878ada6748650a656e423f533ad19fc188088ea00e0000ae064c29ac081b6ccd4328113700781b5c44261ed1386c14800040, 0xf05cc3e800532668c29ac9b85bb351d1d4c1a00380a0169d031c010601e8004dc19c1103180400a0c200868000f493b063000020048ae85409c22000db66b0bb9853350ca6e03b19b61b4a65665595c2f81c2f43cb2896e, 0x60abc3502b1040002b81101e064cd185359020206db8653700b8529fc5dc0dc362893b54c81cd7ea10e787accb61b32304025276550dd37cb90448cd968124afaf265ccbf0c6940eab6f4c95998a7f5590fa4fe2a40b096, 0x226f5c4580011a16c6bbf6114000094aa1ba57c790efa102342d8d77ec1d0000123585dcc299a865370450ce10418c3c80801208e150200701d03180000e0293a0630d40c045000334614d60080130a8100380e822000004, 0x384420a2ba8210003dd0400483c82319d3724ecaa1ba57f32e641f094202074df620da308c1e42342d9ef895b003a0000410a9ee8120f233a554dc93b6006e95fcca1d046081a102287888b0ce16dc58740010ce356c0, 0x98b4a8f1e99565a62a007408c3c4790a9c9a230426fb103b2a8409f0cfbd06baa8695b00f7bd70d81b64a046000299c5867000374af84614c235c5b46df6118005801ba57f7a0a11ae2a726aa8109b2b40bf608c19ed6846, 0xb60000c8400ae0440799a30a6b2046db8653700b8529fc5dc0dc362893b54c81cd7ea10e787accb61b32304025276550dd37c3e0670820f208ce90cd1103dc104210c6b9044cc4968124afaf2d28f71eec2ad6a80d2308e, 0x19c2083c8231116198249d954374e9046018940df0cd1ee08210ae41133125a2f2b00124afe9448c23a62d2a3c7a66172b2209a635ad4080816f7d8830a8d18460a98d43c80d08d21e06800020cca19c508d70b627a35267, 0xae064cd1853590226e0170a53f8bbc3686403c08a992893b40e28439e1f52301a98b4a803c2e2089d35a8610220002b81101e064cd185359020206db8653700b8529fc5dc0dc362893b54c81cd7ea10e787accb9907c012, 0xd4a6090e161846068002614787f352d10b34608d51cad31b769c93f480798ef8190007f3529823cd2780b8003f9a9484a990220002b81b081b6c07819358614cd4dc81005c294fe0239ba6308eb9709cfe80f00006c206db, 0xb34870c101a3306a8e523fd30acaa352a248801f35458465840d8003f9a9688182034900849e64171cdf61ac034000fe6a5304a664f537358669f601a00005c089fcd4b440c10193be66a6f81a0be86f23c2e52c064001fc, 0x1b2b2d595b9036000c11b10c20880d000ad48ac0c8003f9a968859a3040440b819db72c43b837c6f9472ba1bc121be7e928c8f36f3419852d3cc0880002e044fe6a5a216680c81a0366602fcf352c86eef819001a94fe22c, 0xcd0660d51cb338a127601905a06c088000204459e61e11e46cfbe82ca395c3b9d34cb4ccc199835582ec41fc43606885ddf10ca100d8bc038f79f08200a03d40d80017808c128270383d40e0007f3439f785003800328e57, 0xb206c0000f022040c16570bf944e8a6503606c0000a00f959950f2de26c41183f826f141081b00003c088104377814242e032000c16a53f966a88011c9cc8d916660ef8781be371d99441ce57a4886e7e9432d84a323cdb, 0x3f529fc023130081ac3350c8c13ec248424a243da264189d59a48c238ac4c5033959956570be3cb2896e3a29940d81c84d13d3b3ce7b408c29845043bc5e281900003cfe6a5023130140260950fc0e00001e0440381b, 0x2b3a6262ab20379973205f21804af04a3c3d2764fd86608375791be174b904481c02c9585f5a902400332e64c3d619820dd2bebc99732fc3003cfe6a5023132cd0a902c058000960f05cc0e00001e0440821c2dd9a98e81b, 0xdf36ef0128cd066279a9601e000078110204eb52d9a3f86080919835472b4c01882e4900900001e0440813a3f9a94c1513025bd66f92402400007ea53f944c08c4c0204eacd182358669f64322124921e9440321d56de99, 0x8551c01383800afac16838001bc812021de32341680000e1853a01c001ae0a8cde0360015f6acb160640000fca40580000f36a0480000f01c0440000f305a94fe59a0224e80844c025b6c3be1e06f8df28e574369755c4fd, 0x8c0000881201e05b52e6ed4c9746709104609c67c3105a16020000022048078160204eb376a5c3a5b8e89cfbc006c6c98535866a1925cd4c9751d8195c45df4101c19c0e143bd404633dec82d0b00fc0000f3346b004009, 0x580900f0220409d66ed4b874b71d139f7800da5cd4c9751d8193353186c9853590cb7e1a907e41101e39d635642000701402c2304907e00379644963bc609404046094139048f10141702191a1240002205001c05c19, 0x22048078164b80435325d4760677e2e2d4b9b8d493a358614cd1cf3a3874bbc3298d780b70d90360fd0322dd7dac6ac84a0a49d04882304e68e1882d0b00fc000080130a8138268821480001201e0440380a0161182484a, 0xd4f49965ac75496282d8000206a70f077c6e16d11280a553ad520bba4816c000fdb9964d2005b00003f790570000440b012020b8b7e25cd4c9751d81907e12b52e6e2758e1111d631756e636b30a80000b6ea40d4b425000, 0x45aa013e866d9a57831800ca395cfb91b9d6a013eac32bd58b66a280c60002daadc3d9472beabd4c97408077be84d165ac73d43f5400d99d77045de4467949c2f800c3d9472ba5d0201dc406b540661d16c5a0b6b891d947, 0x8441603002304f1e0368000cf105f58060d8000d493a04609dfec0d00819c00010d679109d12d2dd4ba8b90448d8e43300001f90c318004b8412c585f0011930f651cae0412eea60b617c3185b000ab728e573ee46c31ceb, 0x963bc4d493aa2e8892352a0b200c36021048f0e110580c008c13c780e8000081a92740200a82804409a3c0057fa4fc84960a5261437800003bca58ea50c5bc4081a9275780af22248d4aa70003358614b00590d8084123c3, 0x52c752862ab391056eb3de5b83789a92741983686f0e84fc84d2930a1d6e62062095631c05912208c12a877a0f701082e7861b400001de5a9658ef13528892352a0b22441182504e56810bc30b01823c075000007796a5, 0x8d08880200c7e21f40001002a1bc1402204c491004687ce0103c0000206a49d222c7145c9f924ab14a4c2875000040d492ca158e55f074000042aceb3c8800a58ea50c5b80d48ada141b40380a36208c114120da00000810, 0xc89acc36a6a2d89c8018740ea2040380a3621f411c22826084018000026a4014b1006042aceb3c89bcb52ef10f01f43ad2a100084123c384418017023802f700208100056811c41826018063dc1000035293a05008813059, 0xa293d2f007d000004014b1d4a18b706f10206a49d6f20079c14b0d93da57ac592d57d42ae651740c4fc84cf80eb4a4369850a41654389104609413bd0042f0c3002e8f000c000070c2164368000052c752862dc0040d4d59, 0x2e81b0108247870883002e04609e3c06c0005d0080800d978036000dc000a588103524eb528030faa586c881a2e51a8553557c00c006a50206a484924b414a5241e3479a60d5081001a977001027556538eb367b842ab93b, 0xa72818c28789e2338b709110008c128270430c5e182e0ea003750750de000014b10c4042aceb3c8800f701a92742b66322248c1b29529c576aca9406c000007796e00215675980296218b220ad0de19b789a944491a95206, 0x9621b0880740d8000014b10c4042aceb3c89b80d486c00e02805c0104608a114120429a9394130de1b000010ab3acc01ee00052c4d493a0d89a8b62720df4a83aab2538aee9406c00000779010ab3acf224b1de26a49d52a, 0xc0085e1866000007790105c497359e440052c77893a15a19837a740e8084123c38440b811c2b7b2018330003524e83a3d67a008c3a000df89700200550f014820740000200a82204cf663c0050de00008559d6791370002, 0xea358580d2b6040a74aa6716a0947c850920030f4a33524e949af22ab8aa712f70ea00000bb50e800000bb60de00000ef20201b171002963bf2aceb3007b83789a9274198e7ce02dd7809206fa5a9d04882304a09e0c424, 0x4444b0a3546b146b0248000052c770559021acc366fc4b80667b6f2c879189d00398cb8b2261eb0dbc6519a9bb61980380a0169d0249cf9c14b6fac032dd7822882704001928413814fec1220291a1bc2c06539a1d20a09c, 0x3a3afa7aa4611d4a9593c8a054a0ef86c001a297f066000040d493aab29c7356b367b3f092200a282568104900000a58810275b8001849ce0a586c8191fb73001800007b80014b10206a49d559d661b12e6fc5c406663049, 0x201b1e493f2125ba8031d3a2616952065653e0473c8b795003c0070149d0bc023826084123b778a808e8065c5588e312a516491024800cacca8796f10a49d0bc02388201832bd678a0843c0003530f4082be248802879ac, 0x862160248000052c4081a9006cf136a3b223564c4d0087a6698ed2a40dbcc6c80e4caf2559124b2200c000029620400180e9df9bb35189092900cd500006000014b100603a77e6e3539a8c4c3d0938781de56654198796f1, 0x42735db87404612400643c8d87ac36f13531203a09c0ea1cc580d26d37c1128740000946786f0421e0000c1824030360000204e8d4cb187b4149f8622e036523049a5441024800de52c77896019c1c81182504e33c10c8d, 0x87b4149213f5dc3383161c09288e7e07450812cb029a0d808c1282789012400170ac22383a000de590f23003d6399f0e0029621890e010453ad35f1a95dc33b7893a87b4149f96e9bc1254266a0965814d06c04a09c67878, 0x42091dbbc50fa74029865c46f6a1f23c21164424800002ef43e80001c0409d1a99630f6829242125e02ea61b221740000e962acb2b32a1e433b78c4978b0801205d8321740001027400d14e670052c75a6b1d7c870d4aab, 0xf33802963ad358ebe0208a50e13a0939bb7e2c3c7217c0722311d584248000052c401e67d6287008229d69af955e1e077bc4d493a5dc33a1ed0527e424b7124a001272b32a01c3c8332230e91f627c08a04174f2bd6, 0xb6228c20000002f042e8000500c42c0608e0124001c5d2800c0001027400a58803ccfac50e6b4453af824a40334177376fc5878e51112c0bf43e8280e27e88d4e08e5653c2c393b004000081a927540294e382494d68285d, 0xd4c9751d81907e12b5281fa0b7809fd2d0be4b758e6e1fa3648205b19b61b4a002ab212001e44d661000380a0169d201cb304e080030454a1199fda7605a808328490ba2703a8b01a435abe5b03c24092c6a99d26a17bb75, 0x4e8a1c30bde7d60302c021049199fdc8d1fc1d00001101e05867010275416f013f1fa3648225d036198040098551c0138057d60b43006600003c0b0ce50ef50118cf7b20b42c06600003c0b0570c604409010274b8b7e25c, 0x440901601e041716fc4b9a992ea3b0320fc256a503f4b48204030e0706713aa0b7809f85f25bac7370fd1b216c669a90cd9102207450e08c1282719f1260c0600fa20033000de523440000d70545e607d001bc9113f4, 0x2403c2b816020b8b7e25cd4c9751d81907e12b376a527416c66d2d03e4107e85fa0bac49693fbc0100c381c0cdacc3e874046094138cf10312646bf30b0f6420000d4b9b805004018f6440800ca25453ee57bc0a5a8907d, 0x941529681f0803f42fce04508a46c92d27f780015590919104100701402e018270821141683f00004808a5c021a992ea3b032b889d0661220a0110267d6205f988200005807ea5cdc08c138817e6f65f205805a19800011, 0x4609c6782d06613a2a8830019b42704e00090dea08200003f23054000040d49092494a4208000220580920330fad74122d0208a10dea6444627356b3ac41000001602204807ea64ba040d493acdda95716fc4b88ec0c83f, 0x3b01241688a0006d4071bd8c02200001202203c0b0d948c88a95104b83ac6aceb5436af90343db704ea7885b2137806681b0383382208350e1d0118cf7b20b42c0840000580880f024412e0eb1ab3ad50da0619c11143882, 0x436af90343db704ea78909bc01a0038614e81a000016022048078d948c88a95104b83ac6aceb5436744e798535881a1e9094db4144413a11422c000110240580780d48c88a95104097ac770228436afb3520687b612b926d, 0xc6ea028907a0000580881201e36523222a54412e0eb1ab3ad50dabe3a273ccd18535881a1e8680f54149d5841149b4440680000580881239e9191152a40d0f46c909bc01e83d000024058088d948c88a95104b83ac6aceb5, 0x275416f001b0f56183a08300e1853a0680000440b00f02415c31854de2366e0eb1ab286c9d505d6a919111d80e80841202805a08c138610671202e844922271438880ea1cc583697167fc3a000002ea8440000220586ce1e, 0x19c6b2c213aa0b780e7ba23087f83c1be30165249bdf09e1d46904f000d6e0e84f09e0002a2b40e820c00054246ade748740000480b0540c6044341cd1b29191152a20970758d59d6a86d5f1d139e668c29ac40d0f445d84, 0x5a0ce48858de31242eca30f4338820d910613c3c08a716a0947c8609e0000b0540c64e911078717bec39b469c45a04500002c04431d8613836511458160d943ad129bc6583c00002215c31827047156c309c30b12778c7d, 0x39e668c29ac48c88a9510440d0f46cdc157dac6aca1bd6a21045868b080709d0ce08941543de010406c3d0cf94613ce29cd8421100005701e0440b0120a809c119d14450f53b2be30a91a952063596109d50539f7800d8cf, 0xa0a5b8208440800000881202da0b5325d0206a49d1ac3347461943da0a424925e003806c224f8cd45c0220000220580781219c668d643287b416f01d1d043642266a070a1dea02319ef641682e0880000b01202218c2a1d1, 0xf173559aa591e1940001602218c6c87751c65a430780000481182705c0ce3c0680000440900fd4c976ac8917b808c1715a05a13c000160220fc3144c27541422041088000088160241035aa2d0208a10d9874066a49d43d, 0x2080722e8520d01644887a0000480880f02c15c3183f3530f52eea60800083b8cdb0c30c3144c0204e9230d9a544122ee8225bb82ace44679acc220180da6b0df0520b2a1d3b04fbc117e46868882114328580c01744e62a, 0x839ab706c3088668e89bed624117752a19c5804106c01814e3ea700d4273152f74c56537a54ea90894398b06d2110003dc856018410000220580903f3530f420062899a992e8102748700c6e0ab26b0cd5172bd7308496e, 0x3c0b0110241941f9a987a1003144cd4c9740813a0887b54b284d0545e6315e27e5b836ef39f014ac58590d0244220000240440b0630a81941f9a987a977530400041dec369400618a260102741ea829702124fef016e, 0x220581f9a987a1003144cd4c9740813a438063701ac3347468bdcc2125b88201c0a416543bd67a008c3680001e0440b01207e6a61e8400c51335325d0204e8f6a96509a0a8bcc627e5b82086d3a21482ca877acf401186a, 0xa5410361a5dd4c008618ce2c02080606505a1603017080214c3500019e1143280001e0580881207e6a61ea5dd4c100010c30c51300813a0ca1101686a0db414b813fbc0107356e0d86668e8eb15dc338b00cf0d811000012, 0x7e613c0001102c0481f9a987a188039b15dc1641183025af50310000220580901007e111355003a2668d6272ce05b0d4c3d0c51309d5052dc1a80380a0169d200823060f5035000022048078160200fe2613a3530f68296e, 0x204fc20c323341040001102403c0b03f4bba9820002187130081a987a110b66704d49cb61d00358668e886a439564311600b22080604f2dd3d433c1305a1602200002403c1706705a19c000120229744100cd4c24427827, 0x439accc484400005809222c704b29adc36781100001607e040d484408213c2cd292ee6b02080002c1111103f898040d4cf509e66a94859000044090164d479920638445baa191d69ea5888850a3179a8c484f0000581fc4c, 0x2c6a41f802dd47b10352a0040000881201e0581fa5dd4c100010c3898040d493a082493562be0961121e84f358668e8d177cc3662edc12d8cf1771602e8208060678260b42c00200005a1ece009e0000901644411282cf5, 0x1323a43d8e7bb41100000176410400016024045031eca5ecf088e6745a4186c9ccd865b32383f0c21002000002391cb62a908008c13be30800000b00f7bd03c1085888f0881697f0800000b2063d80a011026658ff41f800, 0x1b0baee0b6588019c3706a84a3a20886c6ebbd2a72ce5bd258350000a818c2ba584d01b036000002ef836000cb0308350000efa537d996716da6e41fa0ce000088160c6bac01059ae6b316e4960c4003150990f773c2c800, 0xc409c3385e81e30c1683f00009c130200c205611067000044078160c69d975dc17c6361e9823042e9223c222fe1dc169800621103106a8b06a05a86792d3e89393c7a21880001102c15011c220ef61b4b9802ffbc651803, 0x6ebbd0368000c626473dfe6ea9983500016e107150620000440b0635d6b316e4960820000b01102403c0122c3d881ac2aeba5465ce39c8248803562be0814bd9e111cce9b4832e845b707619622d991caf03f55289e02041, 0x440781602415c31854c3d61b78911ccebad169060420a016a021220c42702304f1f53805d1b02703106a0da73439c210d40003b8030e60000b01102415031d8613999d16906c54886b1efb0fe436bda936229986954d, 0x50184b6670d860fc000160247b10352a390afa97b3c22399c8303f010144118307bc0fc000160220480122c3d881ac2aeba5465ce39c8248803562be0814bc88a6d20cba01fa9698f550af0760fc1f0b106a81ef4c1383f, 0x38e65c015855d68b48322c5d00fe76a402129a936f030814bf238762c273358cf70d41a022bd40500fc0000f04e1a1e982d0d00000901109118035000508366e6040000058088123d881a951c838e8b7562bea5e0fc03c6b, 0x66100006664764a0b6143646c887664ec3c1dc0800400a0180a4510500881302c8ac1015682c0001005e0f5080000fbe6723797c88b3c8179472b946c70b2d8eaa4501015098080531fc12840000058088123d881a951c8, 0xd624b6b5cff91c5b323c606780b113a76081012048200b46b420000cde1682d00002215c0b00f0247b10352a3904b40122c45a0fc06a14c9d8df58cff07361565d7f0ee418e396c8c00b13b33cc8e89c1402204cf5a2b1ad, 0xa5f99c88b3cd9a0b0b6128c8e89d3b06d0500881346b0f4f7cd6850080001ef3f10461e80000f01a0e7270778090241005a35a1b40001602415c0880f0040fc068393d881ac2acbafe853276370ef4a8e41c75d68b48322c, 0xc0c22704000005807811024008f620620c8b6c2d2a5d665ce39c807f93806877072100038080a270011830ce01329a03f0000580905702203c1f80d428418f600240d61565eb75000e6bfe4ec6f4a8e41c732e8b516040, 0xc880f5fa03d000058090110f9ad4b66704e537b286c325b8ec3e00002c04409039a6999c88ef39bca009465fa4c7dc3e00001e0440b00d0739383b80900471cce18735f49015aa405008a950640080162707a00000802005, 0xec0f40001602403cd9eb407b91003a4304a1e83f6f1100744e403f0048b09220009f17c3b03d0000480b1d13900e424524540a92a307e0000580900f00e0fc0122cc9c0343be370f41f35a1b3c880f52182504e6b43d000, 0x25bb101c0380000440901601e0f43d00901001c1f8024594a6a32402127993526d2093d4278d9c8e1d8b0bdb04e099ee187437b134106a8e0fac3002d1060000907a01001f5a1c8367910e8a4304e0f694a40212799ed84f, 0xe6b0cd1cf8553d5f302704c36441da55d60ae386b500a2b4260840000440926a4da2b4418000220580900f07a1e80480800e0fc0122c1066b0c299a39fc26c242ab709186ca6a4da09c13020cd54aa43904501a0a97434, 0x70491006ac57c21027876114901368837b7954c39af04c22c1c0008571c00588b000058090110f40e0920024580fc1e88409e5843b647d5802003c80a72a5b59a720c8c74146827b861c4500002c044096ac40049004808, 0x7e009160070101e81e83830471c288230440c01b04c0ec210451283daf701c00002403e9768225a1a9f582d1140000896cce0f704200002204807a03d6b4bb4112d0d4fac168760000580901107a1e80480800e0fc0122c, 0x2c0441f802459ad0e41b3c881da9531d01a9188892d07390aadd9f5d61e800016024747221c8d680091652aa8cc749216109e1d80001202203c0b2032084a0016704e4a6b61d85c9c03575877026b2c1e80002c0480880f, 0x7c93c82c02d1b20e4246c3a682340001102c4129508a48c228003d67a80a0460000220480b1042c244496d2f48d7d84508b000058078112080fc0122c11403756546e1222800016024009160390914903e11b11400007812, 0x4c56537a09db5ec45125dd6cbbec310000c61ec73b65bde89048800002e844700002c03c088122081e8451973040091603825022c4620348c36761d2fd633dc3500dd58ba100eb30d01a80000f0220580919730480c9447c, 0x4e228c119711a1ab798620721229a062000044078120ae0582a0630048b01fef3208f097587a0709da51e1ede2036c31edd58ba132201481acc473d3b0964d8e8210500b4b16b14521750103109b1204e4670c4247152f7, 0x721229a0910000580908b07e009160390901fa9307c2361f800002212a644680002c03c1f80245993806877c6e2283e07a11600009016072121525261140002003d0c418800016022048821280700fc0122c0f422c46023, 0xae048015855d68b088ef31b313b7880d4db64d002be893176469620bd16c4a8000220480b00f0f418b4103807e0091652e25a244068ad1274aac998232e900f3428b981942c02d1280000b01248cc77356b3b9824c00012, 0x1340000940d30465ce43e45d104d00bd304e260000160244459e31d4dafae3402712e0000781605a1804b000024058316820800e01f8024581e84a111679bcd3b31da55614c1095072121402cba4d9ecfb8950000440b00f, 0x9c1304d00002c1001c03f0048b046bd37ce6144c00001e058088120c5a082003807e0091644e12a2280689612e2612309a13afad8ee6ac89acc56d2eb71c243413f12a000091612dcff44e80002409c133eb824584e43d0, 0x13b4b896beb7bc25b3546d0c0000091b3c890b44e80001e058090950181883f08b11a1004c02d09a268301c83a34e5201e67b61800000f0220480b0621162603f02d12a0301c0021282b43046d91465cd64180c00000900c, 0x48b2c2a46b739a98ed5b29025c0001201e05b410400048b01382612803209111de625c1685812a0000880f02409f410020982b69712d7d6f7816e6ad660d2dc094000058090620fda082003f0048b04a80c0c009c26094, 0x6f2adc4f8000ae05808863c3c00c6cd86de21744e03f0042784fc8685e602e4d7451c2800019613e27c00063cb8d94ff09f00015001584c3d28e2c0b7c54bdd52d944b14fdbcab713c0000b00245882384c1813a0000b012, 0xf70860b53439a6104f5746ca27d474860f600031ab3502e204f8000af87ac36f10ba2704fd9f3502803d878c541ec000636cae20ff0a000015c31854c3c00c01584b0dbc42e89c9462823a09f8b02df152f75676512c53f, 0x12d0100607b30a669ed86000015c0b01202203c2a06307e0e03108b0fc1804a89805a0c74109712c100144041342b44e8d9a5c4b41249109a0330f586043bc42e89c11a0084741830465e3e478c8e90359cf75a88a362448, 0x240443107e116237410400700fc0122c0c0720d9e440ec74427e472c306e7c1e64da3667ba1bd883380c87b12cfac6781900004b4140483003013bde0f60000900f02c1803107e116237410400700fc4a8980500b418897, 0x461883f08bd041001c03f0048b0300760f6f58168961262b77984c0b01800001611a00916093a5564f818930000488892da5c1ec0001102591cb088c0ec0000b01211a1001f8024587203b1d109e258b0beb0c00000b00f, 0x16e6a2cf88510e2777a0a512b7364789c5681d25457e3fe0600035b7168e84e80002c0442a0d990d1d84ab5b71678547887afc21c000a554c7eabf095001beccb38b6d31d8fd085000d9442878afa1e00000f0220480b019, 0x7bc13cb081800003c0901602215c2a04003208c110380c41820200c0981fb0f58694622c46e8207e009160760f707056bd64ece90463de12608416943cd5ace115b8a2e00cd61621b206238049a0a2511408e88e6003c458, 0x721203e11b269af03a00002c03c0122cc9c0343be370f81800000f02c04409018d6a1001f802458210140267ba2632700d0ef8dc1ca800f8628e41f7a48064000120c41001c6821162340c8230441820200c030723221d1, 0x7e181356e20e81a2978780fd04e030961080000900f01808c1382e8d00b43f00002204b3816cd6b3deac9480f00000b0110240fc3a06011a9ab3816cd6a1001c0024584b55f08c9ef613356b30d06b03400002c0480122c, 0x89c1ac0c000d441ac358001878a44280001e044090160309cb3816cd6a0fc421c8367912954f7ab24b7712ebc9c21442000c3d9472b877208a9314d24c8823ee455b1b221400016024044078190180635ae702d9b0d39038, 0x8d0188006a108610c0000f0240581fe4e01a1803b839391492952a40320000b01101e15c090400700fc0122c0c40635a96cce09cb6181901821358a1cd694bc42860de29ab7108d45317e829610ec9d8328230fd2344b5c1, 0x54a210002a31aea9a730870000066f6f2de2084123cc7870881a8840000440b012070061390190cb913588680d00000b01102403c2beb5ce05b361a72016029356e20f1ac75a52f10b01b7882304a10c3148d0ca00010820, 0x4102129781900018c146f1c3d28c4200310f7d247c7635027d1ee2a132210000570a825151aa610f4f67308820e21c000546b7b08364586eb69d52894000048078630a80a378e1e94750e1088439a21dadec20d9161bada7, 0x45808c114120ec18733911127ab01e80002203c2b8160240600580a0800e01f802459ad4b66704e40f7618194d5b8846865cd591359874c3dbc6c306880cbb81182504e9c03f1828d01882ec4e8ab236442e81380c43588e, 0x3cc20f81d628a81a8308340000581f8190f41804687403002c050400700091616630465d740348d6f4efb0270ec0d00000f0220580500b0051381402d0c20c7566bb8aa0d01a00002c0480883f0321e8300180141001c002, 0x38e234e784f2c391cc38400700091609804efa1eb6b4034000140261300640001102c1001c0024580600500b0320d08206103422c1402204c234b33d332eba00c0000320600580a0800fc0107a0c02341e966068608cba40, 0xa4901d520210401683d3d035a5853b03d0000440901601e060e38022cc02cc399c0700fd1608d39e13f23ec303206810834a55519232009ea902060270bd1981683907a0000901612c0e4242a4a480d0000160220480c818, 0x16a106ee5222381d0000636cb724c20860d40012b1023f339834000d597d4e785d00004820077c6f20de69110b40000b01103071c1c0022cc0f53952a81a0d01e8000220580781203071c011660800e11603dc9c0343b839, 0xd31981c82d062f7029bfbd287343435bde81d2e44ac16a1043b5dc0e80000900f02c18f7a03905a0c7272469ebacf4a074df61d8d937510c9507f984a161d0000630a86677d8028b049dc5b69aa76dcff8760000901086a, 0x621d8000160c79392024600416420a62b4c1640000f0ae048088160c61500c1c7a549c83d03807a08c200210b5938469cf09e585d205da8caf81f802458919004f5d666701202219a808221af30f91f61d8b2c4901f421c, 0xa60c42f0440e8f443782f00616434697d16d6f476f4137a4a088c00dc1d9bac42300790430340000580786305a0c466821005160d40b58701d8418760001df4a2dc3504f2916fb32ce2db4db43f420c0000e5d609040496, 0x12fa6c0d000022048078160ae1503180b07a0881181835e61cce1c70800e01f80245808412034a549193907a0b5a52c364e19a0ec469cf0ba80827d46c8e585002bed86f71fdbe87493d6c5c66438903599620721a416d92, 0xd699127b83b000058088120340f41181838e1001c0024581df0f039a48a92952720f416810c1e7ac4b41a00001e0440b01207a08c0c1af38e1001c03f0048b005834035938068770734915252a48c9c83d3d6222522cfacb, 0x39a1cc3781a0003374a04491f1d829b5b13a1b22c37513e28ed88440001515a0a59d34fc8105300015066e94088d6c3625220539829c5871627547c86088001baaa51476c42980054c2946bce9088000088122c391cc399c]
private def sub_c_0_8 : List Nat := [0xd686cf225590680000881201e058318540ae060d798733871c2003807e0091603d0460880d034c9c334469cf0ba13f23961d860ed3b3d674901810eb157cfee7bd29a8d9ab599e64d56e27abe68a3198b103905a0c42c044, 0x14060d798733871c200380048b1eb02105020b23844c9c234e784f07000020077c6ef342200002c0300524609af741e80002c0e5525240760000881a0180280c1af30e670e388d39e06427882c8e064000110246bcc399c, 0x700000b66e0045c6dc9460340000100500c0c2368190000582b80f0240440122c07e1000c1c730e0680500c068067273236440371b8ec0721dc1dd24a547dd2303d7ba084120287c00a41384c0718840c00002c0440d00c, 0xd4b9b8523d904408d1defcd686cf223eb8684b75d58d5d60f40000f02c04752e6e148f641100d5003641ce4e0ee970b91577b8789019873ef4981d80001e05808812c9c1dc068d950121f22091a5e61cd792d02af71e6926, 0x5d6b2ca11483662469799cd620ae238450420e00001102c85116ea5cdc291ec8221b2a01ee1e224c0ec00018cdc0640d0380700000b0110243651da5cdf9a97370a47b208c110380420ec1ed2fd624b5f58380000480b011, 0xd660ec0000f02c04409018d4b9b8520197b208811a3b4b9bf32700d0ee0e41c12c2082295219c30e6bc1a581b200ac9a12d08af341083800003c0b0110240340c6a5cdc2900cbd904408d1da5cdf80081c22d4280eedc946, 0x1480f67012407700c1383b0000580881225807f562be0c34bc1a03d0000440b0120319b80ca3bdf9a94520027b208c110385c46b97403b9c05189617203ef71002be45b5cac69620700000881203200af016e27e491fadb8, 0x4518961722af6e6358d9500085f70440000581c0070319b80c8a408c0fc960400000a0113d007e0000b03801401c0c6fcd4b9b8012e25d00ec140268200ec000120220580c66e005a95741ae5c40e00580a00e8ed2e6fc, 0xb7100c826b304e1862b987d633dc1c00002403c088160308ed2e6fccdc2900c83800e0280583bc9c0343b84008813c10bd08d608c8208a8260d00c8000220481ca3b4b82923340004646de584f0000440b0070319b80cefc, 0x1d80e4034818d60841246604e0a4210580340680001201e0440b00b4769737e0a4c9c0343b84f0431ac96104114f401a0238260ec00016022048058190180200c23b4b9bf352e6e148009711ae5d00f6705e02dc4fc92546, 0x8760e00001602215c078120309715483000c0140c80c0108ef7e64e646c88068779023b01cc190420923340980009cc38343ee46c14d2f06bac67f8350000440905701e0580c80c0100611da5cdf802c1c64e646c880683b, 0x2dc61f58be80760000b012248afa70146259636979b30700000b0110340640600803097352e6e004014030355d00e01383ba8c41143c5135e0d4000110248ed2e6ac57d15c1d8000239b8016a55d00c0030054b9061004c9, 0x7a0ec000120fbacc1e80002c0481d818cdc00b52ae85c40d40d0190108ef7e0a40955180fce02dc4fedc6b30fa25822bebd680ec000160220480c66e005a95742e206a0680c80c0108ed2e0a40775180f9049c10122bde0, 0x520f4204057a00cca352fb1a6cc198000220480b0390180211da5cd4b9b85200204216027c09b720cc1a6d20800000b0082583f5e805807a0000b0120340611defcd4b9b8520025c4ba01c04a03e0ecb8ce02dc4fc335b8, 0x340000901102c0e51da5ccdc008203eb45afa0a1d9fab2b2c6cdb908800008816004518b9157b7236540512080000088162082281e8000ae03c0b012076c8d910ecc9c1dc0683503203004018477bf352e6e14808c12827, 0x848ba32707701a0311defc1481199603f28c55edcbcb500788fba14b690f0151ad04b04cd9e44b1a1009682a00003c09016022064060080308ed2e6fc0340d41d80d0720ce33021827ad0d9e440680f42212db1b90975d9f, 0x220480b05701e0611da5cdf9a97370a40040640400c0340a011026848ba3273236440343b8ec054818960fd5480f41fa80b680d002806268b2e09c143c50f01283e0520640001601e0480c66e005a940d02605006404022, 0x8240600001602403c08ea54b871d1d9c8122035710addf94b48201a0f7a082501f1480a830be47d608c1500002c0480880f38e9711d9c8122035716fcd4a290110261021460802a000044e380400a0c028c0350e0980d000, 0x1278f301a0000580901911a00916018dd48890e0179ebaccc4cf829005c0001603000b376a54540640001202203c0b002030293376a5df89711d81938e7204880d5c4ba056d2d2083f40d02a0500b4308587b208c1b047, 0x404755819000008092ad0300000112002e0000881202c063751d6032008306b4367910c4802000058078020328b00c6ea44520b1c08d02e8a80d4f5ae4900cd00e004000dae6a01ca1337197b2e5880ed2957dab02580e, 0x46f2c150002e2fadee8230100320683500187b28e570ee4b4a456b932b2ec2db948c0cc0061eca395c822a440c4b03b82a2906cf79d27caa23ee402a00187b28e572088183bd5bccfad31d65535f704150000047f00d000, 0x3006408816c9c1dc06810c7088b751d64540ab355c32906cea191b0f9378b90330004b10317141193b0f651cae411520770200ab3564467955714d27caa7f10e21b06e6bceb0fe31894d770339fe42f238350420a1f0815, 0x240640b0180660341ce6edf89711dd903ee46d52035a5e0d81b8000240600d0170220587eeb4367912e19465d6b2e7956b45a0d80000f0220580d0170320480c00d0739383b8d95013acfbdc8c88cf29383500003c0d012, 0x320480c0160220341ce4e0ef50e936b43679103c5c35d60f80000f02206406839c9c1dcc3eb5a4c0f40000f02206406839c9c1dc8d83b30fad69303b00003c090110320349a11b24c0e727077d9c704ce52607600007811, 0x5810011bcb7a00841f00001e0680c0120220580c8170760d47ec640660341ce4e0ee0401e83e3386bc1a1cca4f99c88b3cd861e0b958159605020023796f401083d0000680b8160300d47e833c9c1de0abcd0421000000f, 0x7d378b902c08b0542002100ef841b0000ae03c0901a646c88760100460941382909c11003d3e08a0000b8190660fc368440000600781a0240582b81102e0341a9f706d9383b8fd8c80ce97911cc4cf00819c30e73361972, 0xf05c81607c07a090118270520fa3e3df0a01000001640c01e3584207c0000c025049054120000240600ce8282a084143e10c20f40000f02e068090160ae0440c03b0679383b80d8c80d47e83d3ee0da97e67222cf331078, 0x346bcc38070563382300001e058088180259a942033c9c1dc069462204b0b9157b87940d9987a5fb0c228000320600901602215c078170340dc1d833646c887664e0ee0341b03538e7207ed43a5e7df339116793af314de, 0xc9c1de979ec63a1182382304a09c1484319f12426c0709a000088180ae03c0901a02c61f352840660341cb236443b3270779efb0e979ec08c11c1182504e0a4218cf8921360384a00006019e4e0ef03cf282179a11c00011, 0x30f9a8155c336652022a840679383b8100945b026e67de6c740a04282a084143cd0561280005701e0480b0170340350a3236443b01182504e0a4274680c4109ef8420000440c05701e0480d016cd4a101980d072c8d910ec, 0x79a0ac2100001e0580881203006422e6a0679383b80d0200aae194836612aa19f72361f3286623d85b297814d0410a0a821050f843082a00003c088125080341ce4e0ee61c251262364d361ed00940000881202c0640c1af, 0xda350cc38130000640c00f02c048010115099a8152ebb826cca400d5961141ce4e0ee10a93813549c042681300003c0b01902415c088185099aae09b32901141980d0739383be67de6c743c20645b6076182c08505410828, 0xc8d160a02e9a0289910b69a45bec27800002ef025000002f1c1500001e008088160300481980d0219a809a46501abcfb91b549ac330645a5e6cc0980001e058090180320473528401a0e727077054bad65dc136604c9311b, 0xee0340804b2906cf2854310a5b0b91f7a5da083e4ee63a8b54002c0ce0f4118250540a42706b08801c15be30950ef7f04f5961448545e308790298440000e69997f32b5802980001e0080683902193aceb7512014400643, 0x300440b036cd40ef2707701a110a1aebca18e827111aa156d23280b1babd5204400003c090160320600880dc9c1df2863acd4a12894f7d0bad4270000300440c8120ae03c0b01703418c1b013cd4a101d833646c887664e, 0x6ca1c42c8000300440b0190ae03c090170345227b97263a0ce7c206a5e0350a078076c8d910ecc9c1dc080140400901483e13414c1186b7bf170108140000580c4f840d055f08210a6000138260400ade682000003c09002, 0x2e45227c2140f00e40864e09e5ac8561127c2d64c0090d6e902780001e0440c81802415c31817034c8d910ec0559a83c04b2900ec06839c9c144cff173c8ff22f16b0b4000078630340d806839c9c1dc08531b3c61093d68, 0x260000b00f0220640c0120ae0080b8540c606991b221d80a81b04b2900ef3500d2e4c77894f84293b819a06a5e1e00864e0b216a2c04fc3317910a266d35a77d870a4529c5a84f0000440b05701e18c093236443b01480d, 0x6c110d783409652009e67a4ea929784d22004c000120040600b01902203c2b8360886bc2594806861c09e6a5080ec1980d072c8d910ecc9c1dc3c4f72e4c77894f840c85297814597604160200480a41f3a709414c27823, 0x4844280a0000320600901602215c078170340cd91b221d99383b80d07604ccb9c73917d81ad4310a7de97cebcce4459e6629bc1e0b902c0f80f41202304e0a41f47c7be1400980001e064088120300581d83301a0e727077, 0xa4ea0088ef3028000010180240580c81101e15c0d0170c61033528432e0dc0983b0660341cb236443b327077a5f99c88e62e2412c3c045de68b50a6c3028b2c215810580901002907c14c1182a7be085fe84f9f75ab8a851, 0x3405c0901803205808c64cd47b1236b436756c25aeb05400007819024058010180220dc1d80d0819a80a6b43660d0259435d613888d50b1b56d52280d5e0500000f0040440c0160241033500d0739383b81440c4b1526af, 0x48c442320370761f0d784b291bce93aa430f9a942033646c88760240400a4160470560e8100000220640b01801e0480b81a01a0e7270770280a8f62462211901b83b0f86bc25948de749cfbe6a9f008c21bdf7c808416000, 0x848740c361151b5b1708130000680b812032058078110300dc1d80d0287b3270772200a83e1af4e4018020058a20a01ca468c812ca46f3a4ea93350478fe020120000320680b8120300582b80f0220341ce4e0ee050151ec, 0x6009009c5104a09d658280530f02180d00005c0b0120300642b80f0220683180d0739383b8140547b1231108c80dc1d87c35e12ca46f3a4e7df354f830f7d939013066c8d910ec02001002806061144140260480941483a, 0x287b0d75eb43906cf221d19ee6269a96e9c00800001701bc0c0a00001a045350130000348481000005c0c0110320582b80f03404b27323644040068771d80dc1d81448c7b0882728c99a81507c35e12ca44f804001002806, 0x32044030050080ae28e700540000881a01a03c038240600192ed97a7d0ef6c8290000340b011034018028044508b5ff8ce048000090190300440680fd89b2ca19afd860829725cdc40800001101e0580c01201a05f65ec4, 0x40c0d6979b3c89704120000340580681200e0901482a066338f60280600111da6d8d00d40000d01e05c0b01a022008090070480a4150280100c0030043cc615003f301d19214468dc80cc0000d0220594b2841b322416000, 0x4ba0781600002c0680b80d048018028046588189602c358616829092491401600001a05c1203000909208109e060b00000d02405b5a1c8367910e89898480a40001a02c0480c01906001c040240520a81402c06633b751ec, 0x8b65881200003204416028048018028048a3010d782c00005c0d01202c044068240600a4162463d8441395f68c99a8199d639f090160000240674107b9f00cc0001602e068010120220c0030050080b31c2228a43f73745c, 0x340480200600a090133ff04e0c003808055b2d2ec7ea7d9a81500001e0080901101a0680b83000c0140202c4b89ab7102435916e2801e2498741200001e0440b80d0240b12e6e24d59c01203000c01402403818490d4f05, 0x222cf136ec3a725c98e8060000340b0190220480c00400a0181202704cffc1502c8a322cb6670367b0e030050000580680f0220640c01205401003005048099ff8274efb2ca19afd861ca299b30580000b00d01e0440c818, 0xb1a0c8180000300080b02804409814c1e827c4c18000025ad0d9e44ab20b00001100a0080b0183ac61c1a00680c028060247b80a389c1e0540000b01101a05ce79d638e5caf04e004800006812022058e79873ac71d1de67, 0x80880d0240680c81802c014150304508b75af018ba447531b32c55ca0e146c700a1eb02a0000640c01202c0440681700a0a81641c05008813030d865caf03fd0600000c80202c0600901101b07380a7280c0c389e38, 0x8768a40480002400808e70339c041a0000240340281603405c088020320a94b6705086706ce82e03190af0fd4764459e26d061ba819946118720e8d390540000900d030b52e18330000680b816024036324f228cb52ad830, 0x3005c0d01644475b80a7206412d61832000048100020225b0127010480000b018dd47b10352f06a00009020004044c3eb5e020a80001201a068028110040640c01705401c040090980d23802204cf673504b03c520b13de, 0x40007d148090174bed2a5c0bfc04a41c77d00fc0f8000320800d00d0300480b01102e0140480b27e6b0b104bb831769ac64d66971354e0a5e71c42896826010063dc06c000110268d0010063f00080000100d0400480c811, 0x6407c0f80006c07c0f80001a048028170340440b0180400640101f353b935301e8bb4d63226aa7273f0e88c2dc07c0000d02e0680b01206b5c91481f48d1935566a03e0000d00d02c060100020240440281706b5c8c29e6, 0x28c0dab9af2112a4e840921acbdea70360000580b81a28cb309ad0806c000010200320600b0110240340b80503f8e0a30240540b00480be022312e2724d4520b752f09770442eb312d04c0200c7b8010000200480a816035, 0x6c602229e4b4cdd5796f45267a46b003000058068190300440901703415c028200a800831d860f22700f04b27e424b763828c7341b18488a43a1f1e027a49ed36195e4a4c1b80002c034318170340080c586139a509fe38, 0x2c0640c0200220482b8050c615001586138078258cd28d8e13b1803c01bed31cd308bc88729327b8641780001a058100110240080b8050ae068318180a96183c89c03d8e2979462dc9d89f90907e0d41503705f080019a8, 0x906feec30cd2a22004b0580621736952f2e21e60601e4e42702b4660070e24a82f8b01070ce2a526bc80180002c0800881201a18c0b81a0056184e01e28c5c74a12427e424b702fae6d9579089df6a4e840925ef76417800, 0x80028170340340781601202c1502c06a00c15808050088673d97c8798c2a0001c5dc0180001e0600281a02e0480b01101a080010630480a81603501202c0f946c70010e39cf07f381ee16e212031d23e87ac9d914821, 0x400480780200a05c0681102c0680480b0068ef339116789b40304c03a023531b32c40118ead4c70f593b0210510883b8c3b0c25816a040b00c42e52d9f01e4c29be45a2731544742a106b98030000580900d28c4416a004, 0x60940580000608c0480000609c040000400440c8170340340901600a0240580352d9c14219c1b20381a4642bda087ea3b222cf13684c066fa004146c700a0110261180a40180001a0440b01a1b2a114b22845b58807000, 0x1202c0c81a02e0480681102c014100540c6060070d952ca10af6674da8ed9e030dd51907e83328d45c9219c0f14b57401c27e617530522e8ea1ec80c8ce7448881b9471f42daf7442d977d87faf6c45335dd6ebbd00f000, 0x2d22277dd1801c000028200240580b81a02203431818032024012848c89b46c8fdcce8ed9e030dd4a5819946a2e49296ae827e6175300e3381e00e0522b416ec30791387440f62a5e46f949d432f05a4356fb03c00001808, 0x12c054000110320480281a0400240781601618c0100d02f99d9e0784da4451da965086706c80e8c85787e830067ba8a351727e492969853a2ba35301c03616c3cbd90a56184e00c2e85683102d06207820e2a5e46f949cde, 0x220081001a0240351da6d6780380e80402a8a116d05366018241510f806c000020320800d00901a0140b818024058088084dacf00701d4764473380463ab531c1b300c1e361de07fa0a0308157c6615004e0a5a89c42c03, 0x540380000d040008090080120440b01747799c88b3c4da0380e80463a05403468888018000020400480681101e0640b01a0120200d8154509b59e00e03a8ec88e67008c756a162d4c0183c02805a18418c3b00c0000b017, 0xa0580a81c01a01380d8b38e758e7ea684801ce006408c154f30040000580880d4b89c9350040080000301802c0700481a02e01404468014f90a35350080100001b00c0d40e00001c0541002c0360000302006805400006, 0x380381302a08041014000018120130000400981403e08411010000034089cf0440000880204004803701042000040170120140f3cf03e000038150400381581e000010140070000080c006032044090090100380d020, 0x100b0580500000780405a03c0001a02e0587e8270000440b0120360604282600006c0c006a5e0940001004609011539048000088163ac0900001138e08c0001f04607c0001c00c0c81180002d8e00f8000140300a014, 0x589602900004012025a721541302735203c1402900e0aad282b0580b41400002405c1001102a0378282d0000349f82c00006c0301e0300f01580001a0496a02a0000140980701c055ee0070000800a80403205824829, 0x5c0b800012cd40d00000801202e3383300000c090430640000681e0ca0c40000d0245b80280000a05c0f0090020040000173e0040000d3340c00000d2480bc0001703806a8282d000034c282c000034d602a0000104b004, 0x380680bd090340003187507c0002a0636140f40001aac60f00006351c0ec000635260e8000370742c01db7906e0002a23e076000010920740000116906e0000580801322005800034072b103600006806ae806a00001812, 0x7c0802404a09b0f5860500b0150309b80044e02905a014078210140c4190330680b81a8360160dc1d2f2c540ec1e01a036038c000100004c074ff01c0000d8139bc06c0001fc3c0e97962a07ba501f155d800680d000, 0xa084038220020000480803d0300380002c05efb0050000440b2720080000801f0480941402904c0101502c01e0b41780100e0300280a016038008000060483580e000048088020400540e80b0000222800a00000c3f005, 0x200ac0100000a01c0101f0120140000d00c05c1c0090000080403500400000e6e0100000080200400009002023b900100000201c0380002dbf00380000a08c0280000808402800002010020000229700200002005000804, 0x720040000100e0080100002ca900100000404004009014014008030020000181c02e1980180001402c05000024034b100b0000100500a0000641000603162c0500000e0a40480000e0201380800001c0f82500e00002802, 0x2002010018010000180c019b2000c00001]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3755 99 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 477984 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 477984 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 477984 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
