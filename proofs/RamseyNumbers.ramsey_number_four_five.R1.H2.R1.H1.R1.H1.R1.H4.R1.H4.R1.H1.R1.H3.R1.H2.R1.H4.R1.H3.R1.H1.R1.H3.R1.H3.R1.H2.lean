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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 477984) = true := by decide
private def sub_pt_0 : List Nat := [0x7a24b0007624b0006e24b0003e24b, 0x23063000130630000b06300007063, 0x1000f18b0007c5630007c16300043063, 0x1002d18b1005318b1002b18b1002718b, 0x1801b18b1801718b1007118b1003518b, 0x1c06518b1c01b18b1806918b1805318b, 0xc01b28b0c02728b0c00f28b1c05918b, 0x1c00f28b1401728b1400f28b0c07128b, 0x1001b38b1c06528b1c02d28b1c01728b, 0x1800f38b1007138b1003538b1002d38b, 0x1805538b1802d38b1805338b1801738b, 0x1400f48b1806938b1805938b1806538b, 0x1406548b1402d48b1401b48b1401748b, 0x4d8710004987101407148b1406948b, 0x5d8710005987100055871000518710, 0x59a7100051a710004da7100049a710, 0x51c710004dc7100049c710005da710, 0x4a07100049e710005dc7100055c710, 0x5e4710005a471000560710004e0710, 0x568710005e67100056671000526710, 0x49881000354810005aa710005e8710, 0x5d88100059881000518810004d8810, 0x59a8100051a810004da8100049a810, 0x59c8100051c8100049c810005da810, 0x5a0810004a08100051e810005dc810, 0x526810005e4810005a4810005e0810, 0x5e881000568810005e681000566810, 0x4989100049691000494910005aa810, 0x5989100055891000518910004d8910, 0x5da9100059a9100051a910005d8910, 0x49e9100059c910004dc9100049c910, 0x5a0910004a09100059e9100051e910, 0x56691000526910005e4910005a4910, 0x5aa910005e891000568910005e6910, 0x59ec100051ec10005a4b10005a4a10, 0x5a0c1000560c10004e0c10005dec10, 0x566c10005e4c10005a4c10005e0c10, 0x5aac10005e8c1000568c10005e6c10, 0x5aad10004a0d10004dcd100049cd10, 0x5e9010005e6e10005e4e100049ee10, 0x51461800494618005e931000569310, 0x496618005d46180059461800554618, 0x5d66180059661800556618004d6618, 0x45e6180045c6180045a61800458618, 0x526618005e4618005a461800460618, 0x5e861800568618005e661800566618, 0x5948180051481800494818005aa618, 0x596818004d681800496818005d4818, 0x45c8180045a81800458818005d6818, 0x526818005e4818004608180045e818, 0x5e881800568818005e681800566818, 0x5549180051491800494918005aa818, 0x4d691800496918005d491800594918, 0x458918005d69180059691800556918, 0x4609180045e9180045c9180045a918, 0x5e69180056691800526918005e4918, 0x49aa18005aa918005e891800568918, 0x5daa180059aa180055aa180051aa18, 0x5e4a18005a4a180059ea180055ea18, 0x4dcb18005aaa18005e8a1800568a18, 0x4a0b18005dcb180059cb180055cb18, 0x5a4b18005e0b18005a0b18004e0b18, 0x5aab18005e6b1800566b18005e4b18, 0x526c18005a4c1800460c180045ec18, 0x5693180045ee1800460d180045cd18, 0x5545200051452000494520005e9318, 0x45852000556520004d652000496520, 0x4605200045e5200045c5200045a520, 0x56652000526520005e4520005a4520, 0x5aa520005e852000568520005e6520, 0x4d6720004967200055472000494720, 0x45c7200045a7200045872000556720, 0x5e4720005a4720004607200045e720, 0x568720005e67200056672000526720, 0x51492000494920005aa720005e8720, 0x4d692000496920005d492000554920, 0x45c9200045a9200045892000556920, 0x5e4920005a4920004609200045e920, 0x568920005e69200056692000526920, 0x51aa200049aa20005aa920005e8920, 0x5a4a200051ea200049ea200055aa20, 0x49cb20005e8a2000568a20005e4a20, 0x4e0b20004a0b200055cb20004dcb20, 0x566b20005e4b20005a4b2000560b20, 0x566c20005a4c2000460c200045ec20, 0x45ee2000460d200045cd2000568c20, 0x51462800494628005e932000569320, 0x496628005d46280059462800554628, 0x5d66280059662800556628004d6628, 0x45e6280045c6280045a62800458628, 0x566628005e4628005a462800460628, 0x5aa628005e862800568628005e6628, 0x594828005548280051482800494828, 0x556828004d682800496828005d4828, 0x45a82800458828005d682800596828, 0x5e4828004608280045e8280045c828, 0x568828005e68280056682800526828, 0x55aa280051aa28005aa828005e8828, 0x55ea280051ea280049ea28005daa28, 0x5e4a28005a4a28005dea280059ea28, 0x49cb28005aaa28005e8a2800568a28, 0x4e0b28004a0b280055cb28004dcb28, 0x5e4b28005a4b28005e0b28005a0b28, 0x45ec28005aab28005e6b2800566b28, 0x526c28005e4c28005a4c2800460c28, 0x5e8c2800568c28005e6c2800566c28, 0x566d2800460d280045cd28005aac28, 0x5e9328005693280045ee28005e8d28, 0x5d4730005947300051473000494730, 0x59673000556730004d673000496730, 0x45c7300045a73000458730005d6730, 0x526730005e4730004607300045e730, 0x5e873000568730005e673000566730, 0x49ea300059aa300051aa30005aa730, 0x5a4a30005dea300059ea300051ea30, 0x5aaa30005e8a3000568a30005e4a30, 0x5dcb300059cb30004dcb300049cb30, 0x5e0b30005a0b30004e0b30004a0b30, 0x5e6b3000566b30005e4b30005a4b30, 0x5a4c3000460c300045ec30005aab30, 0x5e8c3000568c30005e6c3000526c30, 0x568d3000460d300045cd30005aac30, 0x5aae3000526e300045ee30005aad30, 0x49aa38005e933000569330005ab030, 0x5daa380059aa380055aa380051aa38, 0x59ea380055ea380051ea380049ea38, 0x5aaa38005e8a3800568a38005e4a38, 0x59cb380055cb38004dcb380049cb38, 0x5a0b3800560b38004e0b38004a0b38, 0x5aab38005e6b3800566b38005e4b38, 0x566c38005e4c3800460c380045ec38, 0x460d380045cd3800568c38005e6c38, 0x5e4f38005e4e380045ee38005e4d38, 0x51aa400049aa40005e933800569338, 0x51ea400049ea40005daa400059aa40, 0x5e4a40005a4a40005dea400059ea40, 0x49cb40005aaa40005e8a4000568a40, 0x4a0b40005dcb400059cb40004dcb40, 0x5e4b40005e0b40005a0b40004e0b40, 0x45ec40005aab40005e6b4000566b40, 0x566c4000526c40005e4c4000460c40, 0x5aac40005e8c4000568c40005e6c40, 0x5aad40005e8d4000460d400045cd40, 0x5e4f40005e8e40005e4e400045ee40, 0x5ab04000567040005aaf4000568f40, 0x51aa480049aa48005e934000569340, 0x49ea48005daa480059aa480055aa48, 0x5dea480059ea480055ea480051ea48, 0x5aaa48005e8a4800568a48005e4a48, 0x59cb480055cb48004dcb480049cb48, 0x5a0b4800560b48004e0b48004a0b48, 0x566b48005e4b48005a4b48005e0b48, 0x460c480045ec48005aab48005e6b48, 0x568c48005e6c4800566c4800526c48, 0x526d4800460d480045cd48005e8c48, 0x5e934800569348005aaf480045ee48, 0x5e8d5000568d50005e4d50005a4d50, 0x568f50005e4f50005a4f50005aad50, 0x5e935000569350005aaf50005e8f50, 0x5e6e5800566e58005e4e58005a4e58, 0x567058005e5058005a5058005aae58, 0x5e935800569358005ab058005e7058, 0x52706000568f60005e6f6000526f60, 0x5e936000569360005e9060005e7060, 0x5e9380005e9378005e8f7000526e68, 0xb9062010a9062010a10620109906201, 0xb9462010a9462010a14620109946201, 0xb9882010a9882010a18820109988201, 0xb4e22010aca22010a4a220109ca2201, 0xb4c83010bda22010bd622010b522201, 0x91ca3010bd883010bd483010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0xbd8a3010bd4a3010b50a3010b4ca301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x9a0c4010bd8e3010bd4e3010b50e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010b50c4010b4cc401, 0xbd904010bd504010b5104010b4d0401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd4e5010b50e5010b4ce5010ac8e501, 0xac925010a49250109c925010bd8e501, 0xbd925010bd525010b5125010b4d2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd506010b5106010b4d06010ac90601, 0xac926010a49260109c926010bd90601, 0xbd926010bd526010b5126010b4d2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xbd507010b5107010b4d07010ac90701, 0xac927010a49270109c927010bd90701, 0xbd927010bd527010b5127010b4d2701, 0xb4d28010ac928010a49280109c92801, 0x5a883110bd928010bd528010b512801, 0x62c8311082883110728831106288311, 0x730831106b0831107ac831106ac8311, 0x628a31105a8a311083c831108388311, 0x6aca311062ca3110828a3110728a311, 0x7b4a3110730a31106b0a31107aca311, 0xab14311062d4311083ca3110838a311, 0xab583110abd631106b1631109b94311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x7314411062d44110838c4110730c411, 0x9c144110bb9441109b944110bb14411, 0xbbd64110bb564110bb164110bc14411, 0x9b1451107314511062d45110bb98411, 0xbb9451109b945110bb145110ab14511, 0xa31651106b165110bc1451109c14511, 0xbbd65110bb5651107b565110bb16511, 0xab1461109b1461107314611062d4611, 0xac146110ab9461109b9461108394611, 0xab5661107b566110ab166110a316611, 0x9b1441907314419062d44190abd6611, 0x9b94419083944190bb144190ab14419, 0xac1441909c144190bb944190ab94419, 0xab164190a31641906b164190bc14419, 0xbb564190a35641907b564190bb16419, 0xab5841909b584190bbd64190a3d6419, 0xab984190a3984190bb584190b358419, 0xa41c4190bbda4190b3da4190bb98419, 0x628e51905a8e5190b4e04190b41c419, 0x6ace519062ce5190828e5190728e519, 0x7b4e5190730e51906b0e51907ace519, 0x73145190b3ce519083ce5190838e519, 0x83945190bb145190ab1451909b14519, 0xa31651906b165190ab9451909b94519, 0xab565190a35651907b565190bb16519, 0x93985190bb585190b35851909358519, 0xb3da519093da5190bb985190a398519, 0x7314719062d47190941e5190941c519, 0x9b94719083947190bb1471909b14719, 0x6b167190bc1471909c147190bb94719, 0x7b567190bb167190ab167190a316719, 0xbbd67190a3d67190bb567190a356719, 0xbb987190ab987190939871909358719, 0x941e7190b41c7190941c719093da719, 0x72906210629062105a906210b41e719, 0x7ad062106ad0621062d062108290621, 0xb35062107b506210731062106b10621, 0x73146210b410621083d062108390621, 0x9b94621083946210bb1462109b14621, 0x6b166210bc1462109c146210bb94621, 0xa35662107b566210bb166210a316621, 0xb3586210bbd66210a3d66210bb56621, 0xb41c6210b3da6210a3986210bb58621, 0x7314821062d48210b41e6210bc1c621, 0x83948210bb148210ab1482109b14821, 0xac1482109c148210ab9482109b94821, 0xbb168210ab168210a31682106b16821, 0xbb568210ab568210a35682107b56821, 0xb3588210ab588210bbd68210a3d6821, 0xbb988210b3988210ab988210bb58821, 0x9c1e8210b41c8210bbda8210b3da821, 0x629272905a927290b41e8210ac1e821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0x7314729062d4729083d272908392729, 0x9b94729083947290bb1472909b14729, 0x6b167290bc1472909c147290bb94729, 0xa35672907b567290bb167290a316729, 0x93587290bbd67290a3d67290bb56729, 0xbd9c7290b41c7290b3da7290b398729, 0x7314929062d49290b51e7290b41e729, 0x83949290bb149290ab1492909b14929, 0x6b169290ac1492909c1492909b94929, 0x7b569290bb169290ab169290a316929, 0xabd69290a3d69290bb569290a356929, 0xbb589290b358929093589290bbd6929, 0x93da9290bb989290b39892909398929, 0xb41c9290941c9290bbda9290b3da929, 0xb41e9290ac1e9290941e9290bc1c929, 0x72928310629283105a928310bc1e929, 0x7ad283106ad2831062d283108292831, 0x839283107b528310731283106b12831, 0x9b1483107314831062d4831083d2831, 0xac1483109b94831083948310ab14831, 0xab168310a31683106b168310bc14831, 0x93588310abd68310ab5683107b56831, 0x7314931062d49310941e831093da831, 0x83949310bb149310ab1493109b14931, 0xac1493109c149310ab9493109b94931, 0xbb169310ab169310a31693106b16931, 0xabd69310a3d69310ab5693107b56931, 0xbb589310b358931093589310bbd6931, 0xb3da931093da9310b39893109398931, 0xbc1c9310b41c9310941c9310bbda931, 0xbc1e9310b41e9310ac1e9310941e931, 0x8292839072928390629283905a92839, 0x731283906b1283907ad2839062d2839, 0x62d4839083d28390839283907b52839, 0xbb148390ab1483909b1483907314839, 0xbc1483909c1483909b9483908394839, 0xbb168390ab168390a31683906b16839, 0xab58839093588390a3d683907b56839, 0xab98839093988390bb588390b358839, 0xb3da839093da8390bb988390b398839, 0x941e8390b41c8390941c8390bbda839, 0xbc1e8390b41e8390a41e83909c1e839, 0xbb1493909b1493907314939062d4939, 0x9c149390bb9493909b9493908394939, 0xbb169390a31693906b169390bc14939, 0xa3d69390bb569390a35693907b56939, 0x7314941062d49410bb989390bb58939, 0x9b94941083949410ab1494109b14941, 0xa31694106b169410ac1494109c14941, 0xab569410a35694107b569410ab16941, 0xab9894109398941093589410a3d6941, 0x4b8820941e941093da9410b398941, 0x5a1020004a1020006b8820005b882, 0x6b2020005b2020004b2020006a102, 0x5190a0006db8200064b820004c382, 0x5a98a0005298a0006990a0005990a, 0x4c1920006db8a0006538a0006a98a, 0x5c212000542120006e1920005c192, 0x5c29a0004c29a0006e21200065212, 0x6e322000653220006e29a00064a9a, 0x6532a0005c32a0005432a0004c32a, 0xc000000040006e32a0006db2a, 0x540000003c0000003400000024, 0x9c000000840000006c00000064, 0xec000000d4000000c4000000b4, 0x101c0000100400000ff4000000f4, 0x10740000105c000010440000102c, 0x10b4000010a40000108c00001084, 0x10dc000010d4000010c4000010bc, 0x111c0000111400001104000010e4, 0x124c00001244000012340000121c, 0x12740000126c0000125c00001254, 0x13440000132c0000128c00001284, 0x136c000013640000135c00001354, 0x139c00001394000013840000137c, 0xee0000015d000013b4000013ac, 0x1d5000003fd0000023d0000031d, 0x46e]
private def sub_c_0_0 : List Nat := [0x47342400507a8201803000a0c01c0423da1000283d4101002000507a8201c03800a8344a83800a094f684d060014fa82d04a114100053ea0b41283d040014fa82506a0a0029dd03a0941682000a7740e825040014ee81d03, 0x533514005425a21497c2d00db50d382de61a612a20005bac30c1543000375518dd00150150938104a6151800a84a8425aa20014f150aa254628550800a78a9d52d420014f1522a5144a940053ea0c01cbed1200141803007, 0x52c6bc9e2d842cae4650c959751800542542b4425852a8f512a3545576b78d7d485b1526a40001c02115ca9542c4e97baba19832d65d49000c3586181a9000150d420cc1b57ed47001514d82de1c42194d546000b7470084, 0xa946016254b4e0bb96e96da9600168aa25eab34c054a58952577ade2df52c0054022552800540300448b5ac4a9200150d420cd520005405434f2a10815a212c9c0821baa8d53052a88aeea2d46a8f521380e210cc315d29a, 0x9ca00283d419cb45272800a0f50689ce500141ea08090120013dd079ca9f0005224f69ec005074f69f273a7b0014128550b00150286d0a0015028250ca080028353da0942e82000a0d4f68250aa0800168aa2a8cb357ad49, 0x9f2731cca260013dd079cd3980050c9dc76686800511506774ee00137143a8800150543a889dea1c0027ba8341e6e4dc0009f272d19a18000040099cb4627280001002672d179ca000030079cb45a7280000c01e72d15, 0x574c0c70d22000c0168aa2a8cbd6a42e559b42e87549a1a2ca89ab15b1462a1acc1c04ed545190014528ab2da300028b51765acb4005425434327708aa2e002a12a14f939844d16001502864ee29d454005404f9398a2514, 0x228456a89800ceab14c0c7aa20017da1655cbf0660cb5555440016d2d8bcea80005bac30c1d4f0014f15354e000a8433d4d00151968aa26094655dd22600bd6a42d8a869bc7030d5bcae6a65190008590ab005b0612a6000, 0x5435029ed050969bea8d52aa844aaaad35808581a2d45e645cc21ee5835580054022449d69d55000a61505535f6858e12fc5ce614b5ad4aa8000c00c755954c002a10cebec27a16532bf06f18555d548002a136060ea82c0, 0xab0b7986985ab2002a12a1a7d40ea00520969bd83af85a1546ab2450d2a64650de1920d033afc0a28594d2965a645c0e2aaab0002a12a1a7b41425a98aaf55569a9d42c0d16a2f322e7b9608340015014c29c22555c00542, 0x5523880c8001c04ed54544000c115dd2242cc095c8dfa32002a5819562064005465a2a898254b5eb466a68c7a9caeea2819032002acd44562b60d7ade0322194d0190014ee9f81903200150d425c0b4425852a8eb9587d4f, 0x5455197ad48033516a754d5ca7154f92a59952d66d0ba1c2c95c0b3a88bb186302a864994daa802604c0053ba0c04c09800a8414aa2800a96b45515465eb52172acd03346685d0ea1a2ca89ab8a3031d665446048598193d, 0x4e04ec42b03592a547055c56204c00051252a59650c8ab800009ad15455197ad48033516a754d5ca7154f92a59952d862dd6048555d303a864f443d5a59556c098001906054d55b00049c27a95ab4001692b11c550c002d1, 0x5c1574002deab353aa6ae05a2a897e54b5ba60d7b2e242c5b4e03075e8b049e29753e2e470ab6a96002a6afd4dec1d6805142d5454d2ad1bd52c005425422040c8005a2a8aa32f5a90b96a5819a8a716a729fa9a4a966013, 0xaba3286486a554a6c8b2c152c710b70b45e6a7410d0a00150281d3f042084000195a2a8aa3559a9d5357eae0a961b122a9a5f633065abb57d4110b50a5a943aae96b5e9436898b25574528ab2da08002a12a1a8020489138, 0x544bf6821b030ab757e50a60e9bd7196f5e952eaf55f5804e94ba9f17237d5ad040001a94c8ca192afaaf800a0b4f419d5e000bf556afb1943255f54b00006568aa2a8d566a754d5c1410c2afc360b757e85142cb4d56afb, 0x12557800525a4f498004eea19496935250009f273525a4a000c8d23a4952c005079cf4900027c32148c00287322644002874f748d438009b8a1d43800a48a1d43800544bf0e29c35e8ba0b5d0a000066a3559a9d535702d1, 0xac9595b33a9acd59c00503a7a01c90566001370785650013714056400145a8bb1b636002731fcac60026e22e45c002a0d079bd58800540a1842484800a8143097d6100144e86d263c157ab01e000145a8bb51ac000150d42, 0x13968e51ea4002a9080a0013968e00a0140013e50c9cb46e728004f943272d1a9ca0028627ead6002730bcad4002b131bacf389428f56d2eaeb456900140e9e8092455a0004dc1ea3d4004dc50aa140027b9c538800562, 0x9c95ac0514b7a677eb04564625ec2c3cea34fa19d0616740028b27b674ce80053e00f4f402d3fa064d09010e23c4ca05d1a0014fa830052f65ec0050600a02518a31001414028093be77c00507a8201402800a81430a594b, 0x14169e8053755a40006a19558a9222e32358eb4d6a675592724e150acf048b49ac05959d000a7d414029652ca0028b517684d240033c69346d9e000a074f804910a360028b27b692d24005164f6cf19e000ac4cb671285, 0x2ca2b4efd69adb59ab756f70f02eb8571ae529e2a231ae60029f805012992b9000a77418038c4ae20029dd0500e2beb8000a81430a456f00140e9f8072695b800503a7c01c8756d0014ee8280515a2b40050500a020ef56c, 0x12202abb56f9ed5de7d9eb79ecbe8dd68af01e6bcc44a2424400007a7b416494543795e4002a10f21e400503a7e0249b57800145997b2f001508485770013ba8627daec00286283aea0029dd0501a03400349ac0596ba000, 0x79f212b757a0002b6b49bcae0ee0f5800a0b4f4039bc3780015087f0fe0027e4f6aee28000564a8c06570185a08b4551559a9d5357e1b042ab4e8529f250b04b7af4a1b44d969e055abec352dd5e60854e8b452d5d4328a0, 0x9a15eeb913291114046d08af95f50f3217c9596b6d6670e24400517642c840053ea0c020bf57d0014ee8300818b5f000503a7e014991320014fc028084c75ec002889a1340001df032bd286d1365a7805057601452c3f9eb, 0xacd5be53b3c00006568aa2a8d566a754da08b80c2afc42abed1716515a77eb6569360b4e8529f250b04b7af4a1b44d9690955b5746512a556b296eaf304237d4d9e067548eba5610d4a745a2964df3899e5641235e82c097, 0xa7e01804a6b908000efd46032b4551488378f3d9794b0155ac3cc840f2000569dfad3222b580a76c52eb83cf910000569dfad27addc4841b52200053ba7e01c6d0da00077eb6569a9a1604bcd0af75c8994888a14210f3e4, 0x5f86c10aad3a14a7c942c12debd0f050da26cb6b9965212ab57dd5d1944a955aca5babcc108df536cea91d74ac21a94e80d168a5937a2e122a159e079ae5212181662f913c3c800a7d4180317c2f80029f50500c598b3000, 0x5825bd6eaf304237d4daf4a1b44cf032d212ceab0d69ad82b4b2d730f2245044077075ec990bf8a11e59e50843cf903c800a0c014042306780026e0bf17e00277208410002a0cef1220000cad154551aacd4ea9ab80c2d04, 0x14f4028084128240045091c6f6bf800a0b4f4041bd37a002bd9327995ea2847967887a2b57e001414038083d55e80047489c16244000032b46a3559a9d411701b0545534c2afc42aab57dad3aba32a8529f254aac942ca, 0xb0efc8658180f22000503a7a0148f58100140e9f0052184300057bae4360993bf6788c4bdb8341282a49d800014f4028094148280053ba7e0146c0d80013b86057e000cb6a6c88af75fab356fafecf28457d94f02504c88, 0xa0a018570ae0014169e8063776200047c7ba4cec3800a074fc0313326600143a74b0c001444e8b0a0013e24cb080029dd3f01036c6d8004f939a95271a5400292d29b06002a1057b04002ba2a21228224457e6375aac0474, 0xb0560e95587411376c4cec4e692669c302f961c002889a734c002874e69cc0024e4f1356c48005113566a80050e9e13c000a8341e6ecdd001138bdb3ca8c06568aa2aff01c6dd844136041cd85b0d61ec40ae77361c0053b, 0x6788c4bdd7f8a0820ded7a9bb24de65634155b6b3410b14002a30195c0616822d1545566a754d5f86c10aad3a14a7c942c12debd286d13a475d0f02adababec6512a5561a96eaf3042a74068b452c9bd6546789ccf0bd858, 0x26562a2b56a6376328457db1a82204a0942529eb7bcc6bf5c03c800a7a01c04212424000990d89bb182b1a66b17595afd6dacce06c6800af75c89958aaff1410457a9bb181e65634cd5b6b358b703596c60004f737ec5800, 0x3ec0027321db0e002a027c20d220005404f84ad9d000a8c06570185a08b4551559a9d5357e1b042ab4e8529f250b04b7af45d278289d0d55ab75798df536084952caababec652ab65b58484b3aa461e64422eb0f5eeb90d8, 0x2fb03ac8800a0602403d05a7c440b397d2fa00282809a0c01e9f5032fe5a4be90e7925f400566378f1ac8000aff00ebed87ac7026922093ec87ac6586b1b3ea4ed8eb1e00273219b1c001439f1b1a001444ebb18001439f6, 0xb0c42601d8d986ecaca5950014ee9f8061b3650002886d6dac004dc4c164c00560264362bda6f78515ab0909ad4c6ec7a089bb182b1a66b17596c8cd54f13b139d8507269dc05920004c86c572af7422bed90748e0504a0a, 0x628c50000d8032b45515465c06c282559a9d534c2afc42ab4c3cc886754294f9285825bd7a2e9a2743556afb0d4b757982153a2d14b0df5364a96555d194aaeb0592afc8b848a08b276544b83975f64800562264362c2b6b, 0x5825bd7a2e9a2743556afb0d4b757982153a2d0952caaba32955d963388b98db83ad4822254ddac358df74113c365c0027b823044002887dcfb80050c33867000165ad24c86c296122822c9b8375f6548489762965800517, 0x5825bd7a2e9a27434952caababed568ca556b76c9569ad8596cb8bfb3112a2856a70158e6ed2441087ac7c7933963c004dc1a9660005922cb5a4990d8032b45515465c06c282559a9d534c2afc42ab4c3cc886754294f928, 0xafe8bacb595ac025c1cbafb1e00048cdd33958d8dd6a89b230df5970014169e80937c6f8000bfb315fe254504115a8decdd92758d05380b240006c57b032b45515465c06c282559a9d534c2afc42ab4c3cc886754294f928, 0xa2c9eda234400158ac358d986ecaca4c300006568aa2a8cb80d8504ab353aa69855f885569879910cea8529f250b04b7af45d344e86aad5f61a96eaf3042a745a296254b2aae8ca5575eeb90d8b1ecf11897bb2565d04593, 0x91b656618000d41611ab44b2a0010aaad168a580cad1544b4d6ed46ab3539704c3ac364c48cdd33958eba31bad564a0248a2f730c00296b020e5b5d92000a890aad38cf5a4b2c2780867048a0898130ec28973c2d1261800, 0x6366703c800a77418028c2b2c002c78195a2a8aa32e0361412acd4ea9a6157e2155a61e64433aa14a7c942c12debd174d13a1abec352dd5e60854e92a595575568ca55730c5fd9889519eb55692cae0213d63339375044c0, 0xb1e002730a614c002732234460011722f12330c004ee45e8bc00546032b4570559a9d536821855446c17e2155a74294f9285825bd79af4254b2aaeafb55a32955add5d343689879675222c7cc315b65a33c4bb3164eb5091, 0x250b057d86a5ba5bd7982153a2d17a12a595574652abac3662c98919ba67117223ac6c6c5359a674cb4dc59b928f8ec0d9c001658bdb8369364acd8009dc6e0dc000b1f664bdc0469364acd00089722ab4d990002b6cb44b, 0x32e65c0053ea0c024bfda00009f13bd9f001398d9d9e0014ec028091fc3f80053b00a0207e8fd001459aa35400145a8bb10620002b4d81ad429a25bbf67567400019a8cb80d85045a2a8aacd4ea9a6157e21555ab4e8529f, 0xab353aa69855f885569d5d5f6ab46550a53e4a955928594b04b7af4b3b5a6c0a0a4121e6ce06a5babcc10a9d168a5937b1b33842448d6262082117b3a9a131c1ca0e446c51aa0fd1fd679da382b3e87ad0197960ed00050c, 0x5e8ed246da2371139da0002cb342469e14110466ed63b440003cd9ca8c06570185a08b4551559a9d5357e1b042ab4e8529f250b04b7af4ababed568ca254aaeb4bb4b422fe273b40013b855da100006568aa2a8cb80d8504, 0x123374ce563693046c11e1469498025a30006e1044749ba67213d899d89cd24c309a65f2d180098101cce5a20001e6ce0195a2a8aa3559a9d536822e030abf10aafb360b4e8529f2544a1654c30d4b756096f5e60854ea6f, 0xa9b411701855f88557d9b05a74294f92a250b283ccc355ab04352dd2debcc10a9d168a5937af4b38ed2cb17bb2b68ec0d69b48d24ce1098e8c5054bb4001370548a90016081cd260080091a5a40005ed9e2a25a7689045a3, 0xb196940040fb1b2760c17cb4e00247409afb69800132338425f747912ea41a25a50004c86c57b9d4db6c35a1b18f5ad1d6c8f31e4002874f368c000ca6785eecacd591d5fd049f615303dd799cb380000cad154551aacd4e, 0xad4ce98ddab74968438570ae2f0a53bc6ade1c0002a10e01c0005166236ac005a6b50826cf1f6b19356c358daf9276d497c759022d09338acded0f5aa0014ee830061876a400503a7a02090da80015eed2da641303ed39f6, 0xa09566a754d30abf10aad355ab768529f250b04b7af31bea6ea5bb4264362bdafb254b283ccc30d40854e8b452c9bd7a55d194aae6ed2441164ece5a52ca1c0ce1097dd1e4d40700004c86c57b544bf2d32094256aa4a403, 0xb54002d3494413694000195a3410385630f351aacae0a9d534c2aa2360bf10aad3a14a7c9512859488d56add5825bd798df53752dda1321b15ed7dcc30d40854ea6f33842448a08b39225f1b3a8f20000cd465c0b45511b0, 0x9d29ced70008ac299c05ae38d17a84d9092b6b80058cb0a9e0e49a76bad6845dae00145daeb5d000a1ce49c90015a62b5ac8bc71ac283941cd6ad6800a2ed69ad00050e718e3000ad282a84daab21266d6000a0c01804a3a, 0x2544a165070446ab56eac12debcc6fa9ba96ed0990d8ae55ed7dcc30d40854ea6f5e9574652ab8f36b99e59c9aa6e22856c39362a2533a8f2002b19321b15ed4f92842aab45a2961bea6ed29b84116b6d716582278533585, 0x5e84a96555d194aac3ccc37695c86c1320e088eb1c79ac3662c9b146d764ac5494370f08b29e18221c000019a8cb804899c63629968a31b3765cdc33a65b62800079032b4682546ab2b82a754d30aa88d82fc42ab4e8529f, 0xf200282019a8d566a754d5c0b45511b030ab757e2155a6ab57d86aa14a7c942c12debcc10a9d168a58380510e00000cd465c0b45511b0a09566a754d30abf10aad355ab768529f250b04b7af31bea6ea5afb0d40854e8b4, 0x5cc144949c453d1e400215a96beeae800a94855699835f4b9828929388a7aa5800a94b356a2fc0e06c1da2e65a649c279c253b1e4002fa5a4615da0005a2a8966813ab353972b0fa09534381c55a8a7d0a928254bed65246, 0x48abeed7dae5ab628002e65f56717e2fb3096b96a5af0007097396bb5c0015084cb380017aafda08be973216388bed22ae82d6b5569982b1400009d59a9d522a6b0faba00009d59a9cb8168aa2a94b343cd488f3576822fa, 0xa36d94d1b035eb7d5b8dfb6c0014c051ab6378822e35547108c2c456e60edb000a90b517e02bb6a0029f5060560ac005402236d00059cb64a62d9800a80492d900054220ad8800532ab427db0000bd57ed8aa08bf17d2e6, 0x59ab4c0caa35f2c16a42fbb6a4a6db82d22ab98e216d582a794e86805a0029f50605a0b4002a3032a7028a9e52c7105a1045e8b995b86a30c5c14eac25c8086db800578afed9ab0530aaeda2cd5a606551af960b5217ddb5, 0x5bebb9385b7001508445b6000afed9ab05796d816d4a0d00657cb05a90beedbafc57a32034000b675217a929b6f6dc002b057eaf2db02db696cd7ad485fc1a034000586aaed92cd60555cb550ea1757181aba1bc1a0005b3, 0x5e8b9adc82f5a96d2a52abb720029f50605e0bc0029c56e1b0c317053cb097213cb7200166ab05eb522da2c32d543a85af9b6ec056621624ebfd5d2c9550322dc00059abd6a45b45865aaa6980a9d6d9822f042a5c0e0b03, 0x5cf6e4002b057f6cc345b842c06551abd60cbe6dcdbb09f5694aa9955606d6a1b035eadd6f8e10d0002a0503a7c06c0d800a915394c5bab76002a05422481b57e85257849c27295b74002d9a16a90bf0641041bcb88e10b4, 0x42cc1ade54e5416f45c5be198bf1745bfb7800150d40098490dfaa0b7e001872cb10c4f14f5be00150836dbd00085aa459c09ebf14aa99198b98e10b8b736ed22afd59649ade000b68b9d7116a272b1add800a90ab2da8b3, 0x5b4a6442dc400060cd83095b69bee1800588c00599865b05ad592b3361708002a8552496e08005f35215e0685616f07130642a85ae05b1614331805bd30c32d4ddbc001539505bd170c01718ccb800017cd485781a158308, 0xb92b846eab33606bd6c5ca0002cee42b35b06bee48001665ad592b33617200021642b522d8ae1b85712e3295532494d7a965b621ee3800b621a842b09b8c002d8ae15b0b42e25b42d5716e2000a80448b5ac8b8a002d8dc3, 0x42c8540cd4e5416d983af85a16f580dc7533728d78c756771c0004d0d2a594d01e35e611602da3de9c171dc700150281d3d03c078002bc0d0ac17cd48b78af50aa16611706da5c7a9ca82deaf8b94a65590841bab6ade000, 0x602be9800e230cc29578cbb8e0015e5bc0336e0342b057a8550b5c1b6971ee5ae1b922894d5cc60370ae1000b8c1a96930761261537b0ab9800170a1642aa554c92552d7256206c61421d69307b8772400548a9ac06e5800, 0x5796e0342b0b92856e73015f4b10710b359ebdd5902b35ec255a085196a556581fb9e002a0503a7a07c0f8000d0ac0662ff5ee389695cd5b8c2cc35ce00170d37adab9a000345c7198c28712d260f70d37adab92000342b0, 0xba03310aae360e3880d0005fec04665d0001522deb0bb9e002e12bcb78066dc06856172d70dcfb685a9542c35917145c2d258c3880f15959ebdc0d0cc53371d6584e30c32d4d81a00150281d3e034068005bc03372d70dc2, 0xa844dc9b800a804dc442f026e00065105602b315eaa92536f000068560af2de019b717080d216b396fea72a05c36d8e10b8a90bc1772ef5fe9c0662cc61d6d122adc5d45c00d000b856f00cabc0d006aa72a0b6c2e2e7b01, 0x1c170ae98ca5f6b9edfdd4000c3965884042a76e98005f6b9edfdd2000b11500cab38beee88005eab86dfdc20001a00d10557a859582f95fc066de0cab68b11669c416d672dfaef5dd5389ba6f4e0c396e2452e0baede000, 0x341a1585bd30ca6c64dd1610b480cae161237d6e5b42d45ad645d6000382d8b09ba20003401a20aaf558216b79522e101960b7445b5d2195752a759c0a2a5aea8c930ca6ede000596bf4945d5001522e88b6b7b752ea000, 0xb7a2daeb8ca5c438184019b6cc2eeb000600b2c9405052d75c00548b781a00d10557b75aeb8ca5f4c01658e0b628549430b60aaa49f5d600175aa45bc0d006882ab0ba2c217d2d2032c2d84a6f6141b017a9abae002a45bc, 0x20aaf5808ca5fc8557c81903572ee8b095a4c1ea526f5b6c28c2dbc0001a00d10557b6f2eb2f9602064652fe42b762e5dd1612b4983a6f6141b0c2a9a034002a72a0b6c2d983ae21c1760005bc0d006882abda9175aa72a0, 0xbb43896ddb4550b28ad5da0017054d5b409aacd6da9918e9c0c1309bb40006629a0d61b2a75d90001a15edd0bb000180af90341a0828ca57abf90adbca9d6d97c2d060e381711c0bac61035a9ab7800171ac127b75800068, 0xbb5712a75b65f0b40d7984533758349c0580b889ddda00172ee35c45326bee2000b78af2ec2155f20658081a56176adb54eb9771ae22955324ec8a30952ea7d235d66142dc43a9abb40015e2f9032068342b05f0b42ecaff, 0xbb86bd4cada10976c002db53421aee000b88b6d4d087bb6000650e061376800019270c22ec000a804e09c000034be580819b78af2ec215bb4b4983d4ab6d53ae5dcdb78002e6b0a5b6616e6800b78af2ec215602be40d2b0, 0x5b96d2a516a5a57695e2a842a568932bd58ca7c5bdc90016f2a401a0d0ac2e4db4a94b4aed2a827656984aa948c389855c90016f2a4068b9ab4aed2bcb928555edceb92000345bca91735695da5617256c5dbb92002edd4e, 0x174464dde0004f443a96bba002eddc95f56f0345bdb6cc010aabc60a382ee000b92be80d5d8b79520342b0b9ec2ea7186536b42e72bd42aaf2e88c9bb6000710cb615738005bca9006aec2e10d0ac2e4dcf6166194dad0, 0x58ab08b65c1000af6e4afab795200d5d85c21a15854e537775855c16008555e0e0ba2b38c0adbb685a95495a250b15610b5b82002de548035762e4afaa9d7758529b57a1a1585de578856e0ad8b68b6d229b0612a6442dc1, 0xb78002a43095b40aeef000b685a95415a24cb19610b7bb8002a75485c2618d7a9910ab6ada16a550568932c6584a5c5bdd10017257d5bca9006aec2e10d0ac15eddca9d706ee9866008555e0e059c6bd6ddb42d4aa4ad128, 0xac03401ab796cadc10557a4a554a96b6814566d4e0321417cd470340000d5bcb64af2ad5b8a9c0657cd48b756e00001a0d0ac2de548bb0b86e4afabb7704828e2b8eaf18521560cb3edb54eba2a6ee75dcbbc4ec42a95, 0x226c0d4cdc1b66ac6e38001c0b885a8b658f70400245308a6d5bd45b7a1ad7f29624c138ad113532381711c116cb1ede0005eeb3ed8b03545672dc5cbb740000d5c25c2b65859840d0b72da16a5876e0005bd19a6194d868, 0x5b8065832a2a8aae9698dd24ced17329f06c5bd795c70014169e83606c0017bacf30b5296216f2d743977d0b032ae9832a2b920017bacf308b416fdbaa9c1aee3a962b571c002cf5ef6f122d45b7a1ad832fe52c0649304e, 0x24c49ea42aa5fe32ee3800b66ac6e70005a4b7ee1184a90bfee380059ebdcc22455a171c65a9ba8b6f5832fe032498273035b97396fab7b7574093dbf540bbc5c5ba0006c2a5299554416e70005eeb3cc22d0b8e6c0c2dc9, 0x171d515d1b7406572ddb5f97716fae061e6bcb854d5e75394e105170a6560869272c32ef0001c4a8eee00048a611862df4e176c00548b7abf0659845377440001ab8e06568af90d171c005bab8e389382b1b9cc0ae1304, 0x16e5b160ae2273780005c7b7550ece2d41c49c2d8b025eac1093127a91535552cc1976d17fab8a8aa7c5c8b75d7778005baa8771d515de609516a75dfb6044cd7adf5369c043b0253c4985ba9fb8e000820de52ec08935df, 0x60942c0cd0e5c05a8c32e5036002ef2dfb8f6eaa1d9c5a860af05bdbc232ef10195eb78ea6ad75fc06c93acc036002a1052110c12f18005f2b95705452d4aee8750bbc40017e2ffa9b51587b0403378400182228a5d4f8cb, 0x3057917f2a2a8ab51822fb032ae6f130f02a0540053ba0c0540a800a9c49d501c2170b889ca9e5821aef200020b5394caad1421a493aa03842e17129e273778005c7b7550ece2d4bbcb7c0ddb020a4106f2ce24eaa8932bb, 0x308bfd51545574c117e0c703237587dbc00153adea9c036055575ba5a0b7ea2a705feb392286bb784982729653256ae0dbc000055575ba2266bd4b2d05be21ea75bd0d75157f81b0016eaa1dc70375394e5bd20a3896fdde, 0x36b416fa9b4e1776d8ace24ca7ce0ae25dc91464db0532ac4352c4166ae95101a5fe3340d80055d6f6e0a4530976d682df033515385ddb7172d7f2e2a9a709625b8000bfd51545575785820ddb820000aaaea9ca72dedbc, 0x5a56717e548a9abfd878196097794f959254b280a8002dc71575dde0000555701b3096eade5b810f6c54b15953e5bae3aff5d6a88e2b04bb6002a41865eab86e0dc700150950d40096b642612437ea82e0800b74056de5b8, 0x5d5778002beba176c0059cb67792de00002b6e97ab0459b526a501b5e14396650bb68aeadc5455aebfcc25b8000b357ad4ebc177ed82ad054705382eeb70001692fa3000a80053ea0c0a80d800b74055575bcb7006cc25db, 0x1bd52983b0faa3552d85510000657caa25cb514e2d4e53f6c493159254c3d65246a9abeeed80002b6eadc2a25fe914c22fe55cb5c65dbcbb649aef297b70001512fe24c13aef2f0b7f7415554a22ab694c8debbc000e0970, 0xa90914c12fc5456700d55f5f433443abe52e388aca96aa80000adbab700657cae554576ea8afcaa86081a30fbb83755d551000a8aa6d53a9ca8c34b070680d0002e55f2c313830761f55aaa0005f2a8922984618ab96a270, 0xa916f4c354ea09551512f55f951922dafb71410002f55f8bec3812655ca5c65db80016f40d2d719a6c14bad624d55000551b7b538c354802b6eaaa55660f672e12fc5f661093ad4b5d411625040009c2d8b09aac002ded4e, 0x324648002961b75198b3710fa1f4002886e2dc40051762cc5800503a7e0209ad4600137103206001430ed1530009f0518a30009f0670ce001496a108a1240013e4e6a193baa02a1114224a7144a4e54c493371140000ad51, 0x75ac50395b8000a21d6bad0016041e554b5e0028bd1666f550005629db619d8d547ecdcabe3f6001652d4d51b505460649121acf1f6d5400140e9f00621a4340050300a020a895100140e9f00821f54400288762ec400287, 0xb28594bdc516de0014436f6de000d81a852025da25e000158ac2badb0d63dfa5de7e800281d3d00c47c8f80055d588c9185360fdad1d8cb0d3aad7db8bc0eb4d429012ed11fb000b2d63e4eddebc000143a18bbc0006c132, 0x4f8736f100050e885108009b881d03800a182a1fb0009b83e9fa00052d6f6a75b155c615730b376813d880ce146cb4a989145e8183ebf66df606d7b6d7e1659b7800b1047d57562324a58c2db87e9782755863e8dbe025a9, 0x1652f3cbeaf77a00059415d3063a9bdbce002cb23141f795d2499ae37980053d00c025085e50014f40300741e83c004e1ad602aba8f46d2549f3b62b2cf9c0050300a024a91520014307a0f4001606d7be76c565af2000, 0x4f891d2380050e922f600041f795d3c95ae37ac005e9bd483dd2495ae37a8005e8bd57a80038070c598869877b17a8001652186a1ea9a8000a21eabd5001658bdb80bcd7a1c316621a61dec5e9000a21ec3d8000a1cc3987, 0xa916f6a729b19a069512f55f96c5228cb5f6ab95d126360ed0c2a9faab6c1731c1b5c5bd712e72722cd54d14a2a249b7bf4b30fd848cdd65a81eb1a21bc4296f23e7bd26a2f50d81fd2d6f5cbe2677b123bd884059852800, 0x598b12da16b5e143a85c2048b77d772ea2727140d2d71725bd4da9e0d6294005db3825b57f2ad545516efababbe0017faa2a8a7155d29b5d62de10000a9576cc02f55c2a88b5aff540914361855fca6aec926196aa9b7800, 0x44577c002d154404d70559a9d576c52f45e6716dd0005f95397d2e66de5ae8750b5750817dab9190dbc005ae09e70922a9d59649a10000a9cb50d85b05a613ce129d24cb2d4b8a51bedbc005ba02b411680a5bb6b72a536f, 0xa13422b8d129a4e1eca20f425598de38679e598909220014f69fd030114f804806a0c43cab9362444420717e926f1d1d1210000269f53d0114fe819362444408792126b0388780092b598de3c0bdc00111ddfa497b400287, 0x4f6fadf5800415606b4bbf675222ccdf0ae57c400406919682f800049b15af780024531eb4d6c3be2b4b2deea135c6894cf70f652f620f425598de386b18f3cb31352429340028749a4d40057b1b04c9dfd69ad877cb2dee, 0x8739271285086001c3d70ae316a4c9bebea000bdd964635b6b356e70f02eb8571ae52662a1bebe8000b3d12adaf02f9800a7d414039672ce00196d61ac57bef8dee44f38672285456faca93e577e78af90004f6f95f2800, 0x400d1b5f800149aaf5f70001b0f7a9e2b37d923562a4867110d6328d5d2f90580873841c564b177c80028728c5180024691148eb152444358ef9043ad35801c058b17386b25f60005eecb231be758afa5f5378cbde0061, 0x33842626cea65b5e2c33cab1850efe000a2cc718e0002f765918b3c71b7e6fd560ae95b0ef99c2131367532daf1619e558c2877ec0028728650c005f7b0400801a36bf4001438cfbf20013db8d71a002b4d60bee162c1038, 0x400800002a25ea77effb2d78358484d732a509f0035fbf37fc00570ae2f03000003bf5b1512f528d7f66ec4d4115e2d13cabfc50a335ff0015013e14228400286259bfc0014392cbfa000bdd96462cf18e560ae97e6b61df, 0x5f69bd739c15c8ab86f29925456564df82f765918b3cbbeb517adfbbf97dec1071bff808a35fd9bb1a904236b0b066c319c9d57ec002888330640032dbe7586d1206c0337608563c04002b31bc400cbde04f60c3804004ee, 0xbf80026e2564ac002f8c94bf60026e27f4fe001512fcbbe918951595929bd7dae7382b91572d40d8bd59e231b2c5eefda370b1615a631cac1618ce5f9ad877e7689189b67d17c668957fa33000a2ea21a634c000a897e246, 0x28d1292b46e3795c0b3b87bfe000951595929bd725fc2ca4322b3e545e51a6edfc00162efe0919ba672b1946be37ce07c103fd7f0004dc3fc7f80058b4deb906f20845e9fe2b5fbad22b6b1b8dbf31292b46e3795c0b3b87, 0x4108bcefda2c09816b8d1270f818002f599129d2ae050014312aa5500083cde49da136aa2d604000362c7e030005948644b77eceb010001bc5b54cdff12b7fc0026f5c9582ba56915a594f119c212c72c589165b7e53fa2f]
private def sub_c_0_1 : List Nat := [0x212c7048cea65b7e50422fb0c51b0258cb0a50d32a8f78938284196990e1c6d466000a897adf70701c70160665b58484da284e81afccddc0f58dc06080003facb0ad77e430a951a6c780303800544bd701146bfb37701c4b, 0x638d2484b14b02ebd1bd85b0c395d937023f7d8002871ca394004dc3b97c8004dc36c6d8002a25f89189506c5a85ad739ef53c56564aae1bc5b54ca6f5f6705725ae5eb7daf95df8cd7f2ffe08ac15d2b4d6c3be2b4b299c, 0xac548c48dfcac242646b496375eeb91a0bff7e6d31f889075d434708e00027728650c002771d73ae002731f83f00029f005012686ff800a7c014041a0340002fe33abf2c42fe000c06ebd8a1e226512efe000ac4332cb17b, 0x5336b8665f6bf71c2b1d8b4fe749ab87a8dcceafce0764f1c000516a2ec9d93800a2cd5dab8009b8748e900036cb45510135c1566a755db147057adfbac71c2b4a0c6a91c0002d154404d70559a9d576c52f5bf758edd5f2, 0x8dc002c58de5329befdd636ae1ea3733abf2f970390c71b1b8002d154404eacae08f3576a758a6debf1232f50e0b516f26fb745ad73afb382a7d572e4196a6e335f2ac577e9192a0d87bd4f159592245178de2daad6d09b6, 0x55cb7937a465f6b52dd16b5ce705720cb536a7c9506c3dea78acac91bc5b54cab5b5c332331b6be568448d62a4777e385f78dc2541c07175f302cb58fac381afcb108dc00137ae448ca7c952c945f53ac5a7f3a51b82c5fa, 0x717f0001b6be568448d6245f48eefb7f213302cb17bbec161c0038bf57d80049441282ac0d69b591c1f6ca123f30000508af95f6c849918d681c54700014ee8300918c31800013ab2b455155d5f8bd570479a9d629b7870, 0x4f6d9db3800a2ea21acb5900158b033a664e432bf34c928a42c59feac8ea64ad717520010422f929824002990d9658bddfc2bf222b119cc0d605d32370b0d3304000b56d81b1095c0c0013db606c0000bdd96532e018e38d, 0x2645544ac19915616c59febd9257059550004cac090ca135c68948f70e83f0580048c3607f48abd782947895b0b7b247cc54768ec0029e53f490a3159a9cea4568fe6b2d6b0528f752002b158b7cb590a94e46cea1705000, 0x2b2b25570cc5f6bd704ba9bee5551d8ad1b03fa39debc155844ab109c35fab5bc2c17832519550004328d152a136a9f460c0013968e60b00158b033a62a4256c5e0aac831a723eb50a8ec0052428c565570cc477819d310c, 0x89cea6bdc0e8e6002b948499eea400517662cc4002a25f89194f92aa9c1b14f159592b91570cc5f6b517ad62a48671109462ab606b4be5c0c0e1060d8aa8d6ab0a2f89c8ec002a25f95383629e53f490a32e44435892312a, 0x1fd7ae47ca348f838003e57c61c6b0e0d89ce0056e0e0005948644e7855870680025456564aa25f6bd504a0ab035a6d64708e77dc1c60a7cb60ca352a9bb1910422fb1128639800a840ef0500066358484b1b6935f8d05ff, 0xab2b823cd4eb14dbd232fb5ea1c16a2de4df6e8b5ae7382a7c9506c3dea78acac955c378b6a9956ab92d70cc8dc29acf5f6c108ee91ddf8e782448cdd3385198dd7ec1cd248660db56362370005eb7df0710c265831c048a, 0x5f95383629e48cbed739c15c8a7d6a23b8e748d1d800544bf1b7a465f6b50b5ae7382a7c9554e0d87bd4f159592ab86f16d5329bd725ae5eb82448cdd3397c8a3155a46c6ebf60e69243306dab1b0554002d15455757e013, 0x8a3032bddf60015a6c091fb10f151d800544bf1b7a465f6b50b5ae7382a7c9554e0d87bd4f159592ab86f16d5329bd725ae5ea55504a0ab035a6d64704766daf909145f30250d61b111ccaa80078a4ce69451af71cc002a2, 0x41e1c653c9091a9570880053282ac0d69c1d426d5590c1f5c0b3b9163a7483d3c2925586b944ec200028b31d63a0013db91722002c83c6add14a49572c1e00104a3b9435f2bedf615c599c460e0008eeb4d81412f1486933, 0xe9a935000b5542708612ae4360a6bc6c1f5b8df45429a0026ea99ae059dc639163b7fce927f0f50b1e14e3674a10a6beb29a0026e284508002c849091a36ab725678ce44b3e120005f2d4d09532bd456965638e19c6df7, 0x2541b0f7a9e2b2b26f6955ac73750422fa4948f085092f9844a690c26583246dfd9909a9368da4ad02a71391bcb84b099ae2fb03a209f829a0029f0070106b8d70009b896b098009cc7cf09000a7e01c0426d4da0029f806, 0x71a1c4a680093afb48fe14001276c420f5ea4309915191b585c8d089209a92ac5194e2b6fbb1cc22001f891f26723dc88005a2a8aaeaf502756570479a9d629b787055cb786f2fc48cb5137dba2d6b9cb6ab55f67057229f, 0x28cf9438a65698554002d15455757e013ab2b823cd4eb14dbd7a8705bc9bd232fb5a96e8b5ae7382b914f92a0d87bd4f1595937b5570de2daa655a955ac73769220845f48f0814d93a47ec4611c28f16b090915a59646b49, 0xac3844001c153e56448cddbe558ca348a7ca0e10635ac20000951595935a4aac8aac73750422fc29236b0955000594951595935ecaaa0845f840aa800ad95a70a49d9295848491fb1184ad35a83f0f7f080002b22466e99c, 0x90c908aa800382a7c951ef53c56564a6f5c855708615c2d85d178919bb7c8a33e50e2995ac95500127707617000a78ac9b640d374a33e50e2995ace1600047ec43c5c2a000e0a9f25456564e104108bf08e1000183a46e14, 0x4aa95b02cae9c57dd423499c665ccb3877123fb0b000a1358ca360c7c96b2b3495c20000e0a9f2547bd4f1595929bd72155b024c8a8c8aac73750422f91b85eb0a0f23f62309391a112413526d4ad1467156c3bea1309bdf, 0x4852b8004dc3ac7580053ac1749afbd30a6b4de995393f124ebec0ebfe65da4d380013993e5384ed4c80052fa654c0004eea194be9852f0009f27352fa5e0027750ca74a0a9d0009dca05408009babd486581265242468da, 0xa9d629b78705a8bf16f26f48cbeedd16b5ce7057229f2541b0f7a9e2b2b26f6aae1bc5b54cc6e29b7e4aadaaa13266b1d24a47374be4c898e9a936a554ad586574e2bfca1271a81a7181504d6992783dea57daf475a20c86, 0x5a8b797da6fb745ad73aae1bc5b54cc6e382b914f92a3dea78acac9bda536fc955b5542665d6e1b49a8be209ad324dee60fafb82abd44181cc61215380f521a712844840029f5050125a69c000026b8168aa2ababd6acc79, 0x2547bd4f1595937b4a6df92ab6aa848cb53683ef291fb11266b1e129bb49291e1695d5eeb90d899636921441c316a0de9f87be9080049381d5f70c000bfe5f5c3c41000b4409d595c0a8aaeaf5a9d62a3cb6f0e0bf12306c, 0xc2c8f1433b59c77dd3fb3465962ca028fb0aa1800287280500005420b98580027c9cc9c657000a0a018039e63cc00168813ab2b815155d5eb53ac54796de1c17e2460d8b516f2fb4df6e8b5ae755c378b6a998dc7057229f, 0x8ab218d1a4198b632c32410005f2d520941524e0657d658000be5aaa135eeb90d826532d3556e7c85194320941524e0657d50c0026ed097c85f2d4ad154404d70559a9d576c560970c594d05ff78d030f357a3f1202244ae, 0xb151e5b78705f8918362d45bcbed37dba2d6b9d570de2daa66371c15c8a7c951ef53c56564ded29b7e4aa97cb5542465d0ea176b92128699131d3526dadd5852b4c09c558f09cdda48a119640a2ca43306d9078c75b02d7a, 0x463266b41be7935c0b3b872aa00168aa2ababf009d595c11e6a758a6debd4382de4de9197dad4b745ad739c15c8a7c9506c3dea78acac9bdb1b9570de2daa64a6df92ab8426ea0845e904a68005a204eacae05455757ad4e, 0x32cdcdbb4ed48567d454f7c162641f0005422644c800a2cd0d210002f96a68497bb2c8c59e2d170c83ef291fb10557092419969b649da837a7e1ef9f8001374bdd96ae52121dd82470d267019670f02c6d2410017d0bdd96, 0x98a001b9c1c280fa224000a06018049578380028180600e559b9800a49374be5a92f765ac658550d68d1b19c9db3802ea7f64562c1c343000a220e28600149291cdd2f96a4bdd9623f623093dcb048e1a4b229c06701f05d, 0x53c565648de2daad68750b198f72c1238692c8a7019c0baa053f9966ed3b67158b4848dd469cbb3ea2ac2cb0c0b3f04f60b9eeee5360db1d5201210009cc3a8750005422784f0009dd431416050005ed18d6dadd24a14572, 0x98a00118a8a678f26bc5799269b5dc800ad06f9e4a8a001414030093ce79c000135c0b455155d5eb5663cd4eb14dbc382d4a4948e6e97cb52534bdd96462cf2372fc55cb7937a465f76e8b5ae7382b9065a9b53e4a8361ef, 0xab2b823cd4eb14dbc382de4debf1232fb5a96e8b5ae7382b914f92a0d87bd4f159592ab865a9b8dd7b4a6d24a467e2b4d814148266ea082f96a68497bb2c8c46f16d5323324c83e68761a243760b0c8a62e16484798f3bb9, 0x5bc9bd7e2465f6b52dd16b5ce7057229f2541b0f7a9e2b2b25570cb5371baf694da4948cfc569b0282904cdd4105f2d4d092f7659188de2daa64664c541f598de34377361a241e76ec9082c616644908002d15455757a813, 0x686000a697bb2cb455155d5f804eacae08f353ac536f5ea1c16f26f48cbed6a5ba2d6b9ce0ae453e4a8361ef53c56564ded8dcab865a9b1bc5b54cd24a467e12131c71a0e1210005a2a8aaeaf502756570479a9d629b7870, 0xafc8bdc1891339314003437d15a22400029a5eecb2315a2a8aaeafc02756570479a9d629b7af50e0b7937a465f6b52dd16b5ce7057229f2541b0f7a9e2b2b26f6d09b525f12156328cd0d055e570c9080049991959abc3e8, 0xbe9122b8d1270e83d094c59ef2330de1c0005ed9e57290967e054912cd864868dba8ce29e3e1ac360029f5050105a30d000a7c018049abc320029dd3f012372cf8004006f2b356837c811f04f70013b90220400084907ca1, 0x5a2a8809ae0ab353aaed8a4108c59e61da246a8aae1eb1184920ccb4d49b649c5337b87c0017bb2ccf2509bd70c2baca4538155ef0f000a7c018039aa354000bdd96462e1eb88da92502eb961d0005eecb2316784aab1946, 0x45f2848fbf1a8c50a49c8e9617fb1000063ed26bf15f911492aa563ac322710000a2ec7d8f800070162fd61f0005eecb33c5a2a8809ae0ab353aaed8ac393769220845f48e62e1fbcb2870f5a837a59886bc7c380026ea2f, 0xb2c8c59e2d15455757e013ab2b823cd4eb14dbd7a8705bc9bd232fb5a96e8b5ae7382b914f92a0d87bd4f1595937b6372ae196a6c6f16d532ad52161c41282ac0d69c3f880db2066b2d691b242000a897ae2033842448d54, 0xa4737517a082f76599e4c5c4388ad43f121a47f0f4c5000b45510135c1566a755db1558e6ea2f4108c59e4a1bcb84b0ec93354907110002f68c6bda6d81744ab6be8c4188400152af15a28dc0da25249f2231c40000a697b, 0x2daa655ad0ea176b8662426757e7045639bb49104523638e36fb858b0587c38d83b454aab0cc5a136a4be3b541f84920e22c180f81f0002ca77eb65696788c62ad7b4db02e2a167c4400009ae05a2a8aacd4eabb62ab1d24, 0x6757e662dfc47800168aa2a136a4be23c76b0ed07de54d52124923c0009f139241000534bdd965a2a8aaeafc02756570479a9d629b7af50e0b7937a465f6b52dd16b5ce7057229f2541b0f7a9e2b2b26f6c6e55c32d4d8de, 0x5455757ad598f353ac536f0e0b517e2465bc9bedd16b5cebece0a9f55cb9065a9b07d19af9562a466d8a697bb2c8c49506c3dea78acac9bdb1b86f16d532ad68750bb5d7dc2c582bf53a838d8648368ac2d6146d3c51e61c, 0x5c0b455155d5eb5663cd4eb14dbc382d45f89196f26fb745ad73afb382a7d572e4196a6c1f466be558a9194d2f76591892a0d87bd4f1595937b6370de2daad51e31cbf387284da92f87e1c356328d795a19f800004d702d1, 0xd8b516f2ae5f69bc6f5ba2d6b9ce096d3dea7d7229953c4a8ac8cb592a6ca6d962f60fa335f2ac548cfc581ad387d1e31c28cd511c23641949ac1d85b174a8729403a53c18ba421340f8005166a49080051665c8f000013, 0x157568aa2026b82acd4eb140f90aafb8f2268a6928baab0923183a14b4c4d000582a79230515f45340003e5a2a8809ae0ab353aaed8a5ea70d7226f5bc1c0b7ae613400168aa2026b82acd4eabb6297ac795f8dbc38246, 0x14a8556e54a3f0915dac665ad6d161acc2d4601709f8001528c1ac4602710b596d5deb05771398cc001515455eaa6ea48c9a1cae685bb5000b717f2a2a8abd54dd495e1438e2d0b5d4ae45a9f8000a1cae15c000a1c520a4, 0x5455157aacd52e602a512a5987e00021559cab6edad68dcb3662af0b7ec04655fca1b44e8c2ca2b44a1555fc001316edc6e586bac8c297554140ad13b52cbcc6f16f5b77f0001c32e0bae62800b68b0cb816a5e11b8005db, 0x42aa5d4f8c938671560aad5e4bd01016d5e382000540a074fc100200016f40d0cd0d0a6d4bad62297f0000a542b76cfc2fe5455157aacda92602a52f0a1cb30e2d0b254ba95ca9716a7e0001f8bb62950aa45304ab464dfc, 0xc25871040919ba670fd59ab34001439fa3f400196b3ac07222a55b1388be8c1e1c33988cbdd9575edb6c0e1c00180ce244bb335a5d79e4b0b635d649db5388c00574b3764b06b83c38000993146d61cb0900048b53ad8819, 0x64e672c93a375e1604bd85b1aeb24eda9b2400196c885f41a8c1e1caf7892bfb3cc38000993ee78499439165689890002fa30719eb496591b68acae1c000a890adb1388be8c1ad365b2219d16f59cab46f29a19512acc603, 0xb1692d20009b8540a80009b84c30e000a90855512fb48ab04b7dbda9cbd6d89c45f460d672ad0323254d9865bc3794d2d3a9432a61b2d675222cd56a44737692208c396618dd923382b6cb0fd784545b9371b476680031b, 0x102000bdd96a90a897ab3abe6a6ad89c45f47beb31bcc00cbc2239d102a402c1e46a62040027ba2cd4da9800acd521512f56746f1e032f0c3806c15749c220440800a84a853e081320945700810015a6d2560c4a002ded4e, 0x50e6c8d900050e73ce7800a90856fe2a25f6916deaf5c104a16096fa9d6c4e22fa306b3956819192a6cc32de1bca6969d4a2543295586a98766b0e1092a1374fd223894ceaf9def6788c6cb17bc4b7d507a121030625097c, 0x4db0fac12386933a4c43868156531280042483cbda3167914249d6cae5212f7c0a2f980400493ae521238c91b117bc0017b6795fe03d7b73a0010917bb2c8c59e5621bd586cc07d63ee0efb8589ef38649d6bbfc0283e800, 0xad6029db5feae15c46d4549326fb00800678e7504450393630e32738ecd703b62500145dae35c0005eecb524a90a897adbda9c83c3eb9dc4b3dcd560170d5eeca40ac020010797bb2c61aa42a25ea065cea084013df00d7b, 0xac4672921b22deb3956819192a6cc32de1bca68b5d0ea1730c95601b035a6d231faa9660a835a4708d107526b07616951c64e73c23b26c470000bdd964636f6a7548544bd6d8af339f49111d62c0388712d9863f7dc2c4e1, 0x250b04e1af3388be8c1ad310273eb119c3645bd672ad0323254d9865bc3794d17b470cea44349b2b7ded2582971044392340088e00017bb2c2950a9f8bf8a8aa42fbb7b5397adb148b820942c1386bcce22fa306b4c409cf, 0x6b800160d4eb62bcce7d24af69b23c58c38c9ce3b35c0ec9b0002783931e23c000928cea4448aaf75c9365f09ef25684d08a2534a02a6a970000990d8ac3661f73140e49b0000a542a7e2fe2a2a90beeded4e5eb6c522e08, 0xb5af08a81b2000b06a75b15e673e924944112e13660d914d72b0be32a254a8d4767eaf10e4c78000a21fabf5001422be57d92afa1094f718d681c547600113ab635c6b8001ae135b1871939dec8ecd7000478b1871af6475, 0x4d4912b2b97906c61e3478c02002a10608f00026e14972e00144397470000fc54814a856fe2a25f6916deaf5c104a160d4eb6270d7996f388be8c1ace55a06464a9b30cb786f29a5a730c9508139e6ca922234711e2c0d69, 0xc02f8df6bee23e505074a19d282300800ad3605052094463794d5485ea06452e1c8e7620f31e715c598e358cb0a8e13c1c907380663ccf26a91e424ab90d24f12a4490f804004e64f89db12800af75c86c26592321a49d8b, 0x8ec000b3588ad22b5c3627001251f190c264544a951a8ece4684daa7d1898000a542a7e2fe2a2a90beeded4e5eb6c522e08250b04e1af3388be8c1ad339f588ce2233f4064b7aad192a6cc32de59d30d04a0ab035a6d6470, 0xa124ced41bd78e79f14bcaad18a400512a11211351bdc51156bde290008250940b81b7ff14000447252a42a25ea064861322a254a8d48a8ed83267a6a90965099decb189e0e493578e798f3e2779521a29244a2520e05a00, 0x338a315d7b1b134b1562c4d53de22387bff8a8005715455d90047876cce2fbe2c0014599c338001422454cfc537b2c61c926b156499bec5600289508544bd702a049198aabdd849609b71462800142269493c538a800508, 0x6f8a3902000a8419032000b4088df2508929521512f503322a67a6a9084cef6247b189e0e4935c5af1e32bc5aa36a3129df81d21d024650015217a819b10798f3ca390d7dd223389071e3168007c944ab8d08929521512f5, 0x2965326962c713059352128890392218a3193fd020004f8628c50004f705a0b0009b8530a6000446f9289571a11252ded4ea90a897adb15e673ce22fa03231ad0465af75c86c4d24d58b2222040c8e259286108938672377, 0xb4090ec640d4f07249a9be90c810000d84cae1ec296538d1cd22000a917f1512fbb7b5397adb148ab0452af3388bea61ace446ab569cb8c4d871d4c7692837a8750b192a6cc30197c9422b8d12c5431ad04654095ec6c568, 0x59cab40c8c95366196f0de534b4cb5cc32558065c626c391d90250992af92b32040017f2a42a25f691560dbda9cbd6d88a55e67117d4c355ab3969a2397189b0e476752812b6d66adce5e4ace2b17422b8a4491533f15dec, 0x2f68c6b15b15f4555091bc0faa29dc9d89c95927114c7d0ce921cbdae45300027ca804ac8342748600118b3caf043ca6493918fd49a94c0007e1118a53f55210adfc544bed22dbd5eb820942c1a9d6c4e1af32de7117d183, 0x8891249c8cb081100057290967e18389c3291000571a1283c224a16eea3a7de282995e1be0440013b87b14c0005eecb231678a897adb15f4064a6509ae3449c3a0f4246f03eca14013df0de289269b622483a701f4005f4, 0x323254d9865bc3794d2d3a944a8652ab98673eb119c408cf118d962f61f504a0ab036918fb49b31222aa044933599f457829724e464b0b081100017bb2cc7d18b3cac5521512f5ae344991c780c338672235aeb62e58397, 0x80aa3800231409264aaa0a408000bda31678a8969ace425598de3c0514ee59d488a71132464164db5cb09c8e486820ce091408000fc22314a7e8d954842b7f1512fb48b6f57ae08250b06a75b1386bccb79c45f460d672ad, 0x323254d9865bc3794d2d3a9432a619ef254cf118d962f681284d120c37d507a12942821004f712386cce4930fb5ed36d2387cd26c106100144ab897bb2d6f6a706ab035a6d223c6a6c8d9d48846a185473790c2002b356e, 0x77ecea44599be15c83e800a11425512f597189b0e24d244efeccccf2181f43e8000fabd6932479461f4002f590891e51cababd611a4c933156820707d0015210adfc544bed22dbd5eb820942c12df53ad89c45f460d672ad, 0x250b06a75b1386bccb79c45f460d672ad0323254d9865bc3794d2d39864a8fd223088186f8cb80fb7b822000544bd6f8cb8c4d87126bbf21848a84d120fb33d3540b0fa00284509544bd507a129428227b8913381f6c0d69, 0x91b6610033ab24812020feae344affb9031400246c042ca432355907dd24147a56b1681000561b30c41000001b04c9c03ee2ca1c932b53314001609c3b035a5f703941cd503e8003647e2a40a542b7f1512fb48b6f57ae08, 0x1bca68f7be37dcceb01a4d2cad503948db3188dc199c49a001a23144cb66246b5400112d328726a69340049d23f63502204000a21f9204000b06d8af3a4873efd98aad4628002c1b62bce921cfa465bc6f29a388be8f798a, 0x6a8fb9b859891a994393536885943e800a94c6cce3b26e047db8000a475289915191b6618dd923383f5b9371b46d50002c149a43099152a3583246b3ab3112daa24d00077c56b8333988d9d5f3c00f3dc39bc6a80016096f, 0xaf751ad13f5ad36909ac6a6a68d126800b507d9faa040016f6a72fa3065eecad961bc32a61d92639662fbda4b05688390020088d0c500058353ad89c35e7490e7d232de855672ad1bca68e22fa3de1f4c5204b52936b521a, 0x2de7117d18359cab40c8c95366196f0de534b4ea512a194aac354c33641126ed242a0822919cf0facf2cb17bb2a62ab5061408936cc59b338ebdb6d81088002ded4e48ab05799c45f460cbdd24a476559e1cf0d530cf7c8e, 0xa0a024588b10013711698a00157568aa2026b82acd4eb140f90aafb48b4294f9285824a8bdd96ad3606aa23cb5642452349552570532de5e89bcf784458a184001f8a902950adfc544bed22dbd5eb820942c1a9d6c4e1af3, 0x42abed2297bb2cbd63cd0a53e4a830c88408c71a4ab93383aeb12ab45a1840027c1d88b40027c9cc3ac758002f76599e5814148264433a69267084891628820c559891d5ed368db85059e891aeada5f5c53b91628100053b, 0xa9d6281f2155f66c0c1ade5f4b981e1c42dab049ca9d0aa00c0120e408002aead154404d70559a9d6281f2155f6916c08615a66c0c19825bcbe97329b38833464ac1272aa28a515aa81840055d5a2a8809ae0ab353ac503e, 0x5a2a8809ae0ab353ac503e42abed22af50c3609022d3a14a7c942c149ab783816f5cc1840055d5a2a8809ae0ab353ac503e42abed22861b0481169d0a53e4a160aad4de37add2963896917d24d0017deaead154404d70559, 0x42abed22af58f2a7d4be08a14714e18c95581e569af45d02cc66983550bea8a515b5e810a9bc265a8bc51de29bb79111879000245f818a408002aead154404d70559a9d6281f2155f691430ae538aa7c951285941840055d, 0x5f49bcc186a986b4d56a9d194378222ab52c99504150c1c1f684daaac688e4cd900c2000e1d819bb58d11dacb5a8ef0b9b84ca00168aa2ababd63c813588bcc3826f5bc9340009a0c35a6c0d5d5a2a8809ae0ab353ac503e, 0x55aa89698799bb58d11cc03716683e8a64d880263b5c0f20024433a9158903e80054485569a080fb58d11e090f2002aead154404d70559a9d6281f2155f626922af58f282ac0d690c21e495128594534e1a4d3de5bce22de, 0xb2d30d0a98355a329512d30fa802d0b83339589d7d23b2a1f400596b3473c53562746672cc39d400000bdd9642a60d568ca544b4cdc208b34244e78a6338e99c005846b2218fd8bace1f40026f3dea742229f2504a965215, 0x194a8969d962f61f4dc08139e299d33800b08d64431fb1759d000002f7659ceb83b421f40026fa9c1a8f7a9d088a7c94245254b2a6185142a60d568ca544b4c3cd962f61f6cf563103490dc5a1a46e0eca99c75e1e40017b, 0x1e00030d5d5a2a8809ae0ab353ac503e42abec4d2455eb1e4381830d4b7969aad4df4286f5ba53ea695b16b2544a028ae85947be61a9d0881e6b09092a1376b1a23401250dc0814d9229ae0700001a8f7a9d986854c1aad, 0x265852d4bac6d447daa0004cb23499614b52eb1b511f4d8002cb0d891a994002873f69340056344730100000123374a9a230f2f8d8810c2645470608189d33eb6594266f5f138ed00143069881000a1c768790014ee8280f, 0x5ea3b504200a48936f15182a6fd9885f94d8d51b810c2a2ddf0bb9141f421b90ed001426d497c6e483d093867603f5bb8005eb29e5b2556e4001aa26caa984502095a136a6c5b5c4ac2b6483ac41edc00027b79ad70000d8, 0x621789f3b776f854a8d36718c3d1f400aae35adb30ed000da5b3a856ce0014ad54c0c25456d8b6e0895be0002ca430d3370b16895bb8009b889512800b21255b80005448557d8c948a71171ac127233554092a2b4514aae8, 0x1426b8d1270e83d094a16d2000bdd96360326b15241e958d11879620679f3855520d31b38004f6e94cf0009b86787a0005448557d8c948a71171ac127233554092a2b4517416b5a65b5560ed45e2466e953ac688c3cb2d, 0x2daa555b2a8a29454490ed679658bdb67bc5460a9bf6122820c53836d2e95d63a9b520f800596678eb250e1e15d6a0de90d78eea40020fbcaddf0e96732adf1d28004f6f41be0009b8654ca8002f68c6b6d6e92502eb9377, 0x1370ce8700000f96ead154404d70559a9d576c516d5c4bc4c1a4538abe97e29f3884a160861000b45510135c1566a755db151e41f2155f6269228610e0c3d7d2e60a271160ae85c64a09c96b53ea5d562d301e324669b0, 0x898ed8000da2f765870a9b198aac383497061f6fba55764ed9db000a193b87c3b20005eecb2314a558c21b80808292b944d9186f821800b2c13e44523086e9852043000a1d292520005ec362370b0d30ce8003381c04889a, 0x3608556a54e0d87154f93c52c3854d89a25433155a9ebda67421cdd4108bddb3cd7a0000bdd967061f60c5a1ac2598be10d786f340033cb2c5edb4a31a9c1b0e2a9f278a58952a241f7970ec992cf67ab1df39bb2219d3b6, 0xb3cfc90785d832f76d0c5615a786c5a7f889381aba6813eee2630da0ba002b816770f1100031b7077e46c58f7ba002c411f588594864567bb856d085db525f19005d00145d9032000185ed497c709062d09658acfc8002a2, 0xa472f639800914362b949436cd5cff4659c57c142d2397b1a8002023fd38a328009b88090100092b5c6893a470e290b2c566ae0024557241f7964ac8cae3448635a071227c001c553e4a955aa25a953a6ed244108bf04d23, 0x4f7325dc000a9c7154f926168a542792a556a890aad458817529563915826bdd721b02444fc6aafd21a4ad7144eee02e8004251cdd6383906681c2c860015f23b0aeb5365229c830014ee828081611d8001fe8cb38af8285, 0x9bb4910422fa467499d5f9be6c6f03da18ad5d196965bef5cdc66003a4001714b0ae4748e90007e447c991d2b4315a251dfac3135f6daa3a4000995e56a8f76b096534d12b0ad8b3a5426d560f3a4003013b869225658000, 0xafd2182e800588a890aafcbdb8264a8919bb426b8d124a52284fc6aae43609957e44ee91c38a42ca68ddfca39104fdeedf051d65de29be456799f09a300146eb457880cf74005404f84fc9f8005446c17b2155a8bd6cf563, 0x4193a5ad2733106d9431d2001606cb17bc3ec7da4da19117e2d58a4346001511b058860d7b2155a95397e06c38aa7c9e2961c2a6c4d1265c4a785a29509e4a8662abbdabd5e805d3a5824d18919ba83d2948a8d55eeb90d8, 0x99a7480058153e4985a2951c2a6d512155a97c6d61c61488ed291d29bb85d041c60015a6c0a0a412a7c930b452b7c6d64701488ece961736cf0a2f56138d31ec657b393140e3000ad36050aa9f24d5f917b1b9bb221f2838, 0x26b801f2dd360b7968aa2ab353aaed8a5eb1e430af45896e8e2d4f306a7d7b2e22544f0932155f8b50365ed53ca58708cc168a6d55a95134176c0d6934671acf56377f3759d20845f12f07456ae56a8e944d3ac1740027b, 0x85059ce30006757e5b035a000efddc33a522002c5d83a553c0d1d690068def8c59ac6718005855233d679d763460002e8135c00f96e9b05bcb4551559a9d576c54795f4b99872cb2da4f1712f138aba4b5ad438853430800, 0x87375042917075f82180038aa7c9554e0d84f14b0cc556ed9e6a91000a557b2e2382b910aaae544b5104a0ab035a6b060a07160ec5d2a9e068ce3268522cf118d962f6675ad4678d758691bd6ac93dabb00abfd24d36c68, 0x4d4955e2c342ccee00058b544bd90aad476c94ab1c8a264f964440f3fd2560851276c002c5af642b3750427f7070667057e4d1235dc561674cb5db0001b163d9d5f9c0ea44002a23608556a2ae1c2a6c4d0cca9d658bd99d, 0x4a57e66ed2441148d8dd7e8ac594f0c1976c002c5af65c47057221555ca896a2f576c594d05ff21980a2b3bf6b55eeb957e910c6ddc5639bb1650427f4d138ec2a841ca749d65aac2ad68002f513edc284d129470b30593f, 0x5e83303612a278498709e0a1b44d55a9e5362d04d29509e71821a916b4ed9dc1e140c2466ed63b335ca39c95ae3449c3843000e0e0cd7e3c3158f0800544bd4b29a0bfe433011a577f5eeb945991158ddc3b8000ab9512d4, 0x636e02bf165bfe43306bc2ae5586034038cae925d8da3c200196d6f7a2d9ab81c60006c04a9a6520d30d300050e2ec5d8000ba04d7003e5ba6c16f2d1545566a755db14bd63cd4f306bd9712153825b57e2d455ca7d722e9, 0xaea028f09c6a57221ad31b9e35f9343c289d584098009cc9d5ad0009dd4329627d3c200027d623381b0d81e1b2c675d319d001588ce1e115a36233d6165b2218dc04afd834f080009f588ce3a634d62eb24e4aea028e3488, 0x54404eacae0a9d1e6aeaf5b140f96e9b05bc17430d4f30610d7b2e242a704b6afc5a8ab94fae45d2bd06606cbbe2ec9513c24c78286d13556a7ab15241686712956352a676c0d69ac18281c583b174aab24f09c3390d1a37, 0xab94d1c00a2bed842a20c20006629a0d81740054a0276d155d572d4b8573db12da09974af358e1a021ac927409800309618064218000260985caaf38a705842fbb660980053ea0a09813000a94b22e296d5ce0f8002d1]
private def sub_c_0_2 : List Nat := [0x60e61821843000c3421a6f086000135c307c18400542542bd425af95a2b718598607c000c19b0027528c05b407c5a8132e15ce5b55005d5d16c4f72e95e6b1c3090533ab255406804c000ac821594bd8341c0034bf15119d, 0x166ab159aa2b7e3305c3085c77716e80033a1b02ea9a5bad99512fb5a88550b2fd57c32cce800026069842f9b661a17dad45fa855b3000aad6c56dadd000676ab5b1614674000435456718419d00004d7dafc42a8597ead5, 0x42c1aeecabe53432ddb000306b748aac004c6c009d48a9abe572b0c5935395154559ab52a9ad52705c2a8118ab02116130d52a1ac6fa9a57c2d094a9e6cc0016ed48a9abe54c2a2aa6b74000263066c03099d530a80b6ae7, 0x6cc000cd99d636b740027c9cc63cce800a193b8cd99b000b4d0aafc5a8614308000266c0c18265ba455b306133a4e2a73b60357617cdb20d151d7daac7700980004e53a708e0af45d22c9dc00033b539515455f6b5021afd, 0xa2ab95d2fc056ec875ad35ba0ac005b25f35216881ab7b51de6aae60cbf15d3b21d6b75e81272b40b54b3e179a002d90a110cc39720ca5f649ce0a9d7c2002a3dbda90ab1dc2fb5a60ade80002521414b3cd000ec875add, 0x356c89c3cda9c0adf0aae574c197e36605aa588bc6a09ea74e12f4164044c31705d20ac0029b5be0449e29f0220029dd05022044002fb5a756e350001441b14eae616c7081682d0004a428a967c2002d954824e5697da96, 0x5e2ba4270122e0abc08800a7741409012000a5aa4011b7a0b6d9d9cb7ea805b2e7194b2d8713c02200157548574bf1b33d005a0014b2aea9153ace2ba5f8d9a3504f53a709622f405e2c8089862e0ba408800032be6a42d1, 0x538a805982d0000658302b5f20694b0112725658282d52ea7c5c8b55e204400548b7ab2d610125f951d231c15c40b4005b3b396fc652a05ce2d809000032c1815af9a90b440d0115476c4700dda9ca8182abab7a2dadfa9d, 0x220658301a5f2b443402b05a565e6d4e5302844329d61cbe0930e060a0b40001a032be568868a91672d88a25fac394ea6f24cc15e68002b2b2ede959001522a7297b383357e2cb0d8564002aea900495d2fc05e918362e7, 0x85aa759c0a2bf57da96baa4a035246584a5ce18b55c6a749c82d0000680caf95a21a015d4860c04416959a9d672d8afc0d8b11871c24dec140880060c0697cad10d1520432e45f070582dd44e16cd4c30e5f81b0ac800, 0x5f21a17eaf55f8855672fb57232951b08022379719c4386bd17496a0560000d0195f2b46a402b0d00450b30505b752d9aa353151d7d851534a58acdd5250b4d232c25556d0e18b916ab1571939022000d81af5beadc6f959, 0x16c1354c8160014ee8301602c001232ae59e332abdb3aacc21e800059cab409308546381e6800b685aae295900004c0d2f90d00997aafd0c20ad231855f6855572cf199772abb08aa56b9712f43825a97482d00006809b66, 0x5abe413013a9456570bcd02c0bd7416f541672d8b0802c0000981a5f21a174ae102cba0f72e77a0bdd575dc6116cece0b854005800216610a8ed88ca540a645c04d534f40002e15f2069233d042cc2173aa3b620595029a, 0xa9ca643482f00032864abe05e0000b2a25eaab06e84376c6141680004c04c0d2f90d00b40b02f7a0c2ee6816000c21e6dd81bb6c5502b216c328702e27a0002d9aa3610f34005b205e04a85ab205e002dfd11a1f44017800, 0x42a706a729f5f8498c285d59218434473000bf5749c18d4000acaa248cbf1743b65faba4e1bb6000918acd0ea176d15102fa8a854e1a9f5724a0652ca0c21a1db000b6952955861000059510260c2bf41682f086002af82f, 0xc24a0342ca086000acd0ea16aee3cafc42cbed5c8c976c000218165440996982d42c9197e02d0000595102602610cacd0ea16ed97dae78d51cd5dc795f8ba0e004300061465dd953555c36479000a88acafb5cf1aada545, 0x2e154d4c2cd5f0b080e82d48cc316482103a00186aca2780b400503a7c0740e800026059512f505a56421afd5d351639d4e48d6c68501600004c16959b6952821816544bd4133b6a8b1cea7246b636c17e2e8a14328e22c7, 0x2d522a69805f2b96a72a2a8ab36a9ad3546a600e81461b5618602f0681a50b12710ca656a29d22ea794b0b4028000c02acaa7536a71850d6b514d216028af80a000a774180a01400005aa42e5026be551180a9b53aa2ad5, 0xa28144d829a42b52c130b3620fda8c5e2a4888ef20ed6ce1840054e5eb6c5732fa5f6854e12d4580b88d85556de10c0015904c9157ddae0680017e2e838809800014026be587aa202d52ada2cc03a00166aac1ba05800026, 0xb035a6d7a048e6d71020009cc9f2a0516a2eaa14a9440aacde398009cc5d1db000523301b3d81b5edb5488002f765918b3cbe97ce245f5a1283d094a16ce002ded4ea90a897adb15ccbe864db02da9157e12ac10a7449515, 0x536a897adb15f4b981a2d555810d228c904cbf2d80b3a96710289b02daaad71a9aa294549529fc1071578861bf21e451cdda494610418a49afd8a9a9176c81076b3cb2c5edb4c0f74b1cdd48340005eecb5a92f8e1a39800, 0x5a7554279c253a3b400014068076a42f55fb516a75b161cb997d0136deb2c950ed5e2810f78ed000bc96313c4080017e8365d25a9560b3164aac768005eb6c5732fa5fb52ce25d529a1840001da9005009868b7a6180d54e, 0x4de5bd788b25d25c05ca9bb7cee093b6f000bf57aafb3856b9602e202c10c93dd3086001622e6270a440003403b5217eaf5029516a75b15f4b9876afb0876b876800028076a42f5068bf6a2d4eb62b997d0130c23b6a55b5, 0x2804c21861a94565b30266deae50ac2060caeaa7557171772df0430000446436f0000500ed4806810c76afd5ea04c0b36f60ab4eda96d388186a7050ba6a78948610000501a01661cab07681a03b5217e81342a709832d4, 0x4e0c18e22f22e02e5579280a0a7830800086a881a0145f4c013830625070c2829e0c20001a01da9005009af51daa4421afabb16c40b0dd546b2ea71590c2c155c8e00860017ec6a24c1394e8610003b40d03403b5217eaf5, 0x15a595c03cd0015013e119770002bf179636ea4004ee2f25e400192b26245d28009b8984c900032264a920ed00010c0ed48028b8430d4eb396c57d06100010d5101da90b85e68345d2c140a2cb58806809861ba8ab4b6dd3, 0xa22394720015028611b2360015101a7524a14f32d770f36b04200ad1a9ead8190c0015101ab2c5edc01fa7713759691db271aa350002f7659c01fa9ba67d8db9dafd1a8004ee33e67c0044e7844ca10000ad2f35e6800, 0x8ad7781cd858d40025c19f2f337646a653f55edd1b80afe596c8c60aca99ac5cb8000c6ebf48daf75fed31bd8ef2c0fb49497000143a1c960001444778ee0024311b544069d492853ccf2cb17b8d55fd8e569af615a3946a, 0x7e9dc1f69bacb48e99f91b69abdb32001158b29dfad32188db2d7704b608d243c561a5c4a623f6201fb3207e0028bb3266400284daa92b168de4b8001252d39fa33f37643000250a795101a7532188dc6a9715a707560, 0x9428cc003328a15b2393d5264cc80057ba8d1c9e256c66400225456ad35b01fd8c6652525d91b0c5141e254607e0022b1dfad95a62549497046e4332d6664b6a8d462a3375f699f2670d25d800a2eccd998002cc435e1c86, 0x463658bd856466e0c8db6b264544a9472ad877de54bb000825055698e55eeb94934660009429e07ecf08ed69ac0159994722375eebf91d0004a1199fa7713759691d33ee748e8002f76599e411466cc88db692aa83d09473, 0x7fd2988fbfe000a21ed3da00144912a269c562e0a3475187f42f80a9f7815a3800a2c9eda3b470009ee0a4140013b913226001254de1fd8ae028efa018b568114c1697a0026e22945200286201402002861fd3fa0014f33c, 0xbdf544b422982c5f80050301341404506a7c440bf9692d05f9e5168000a788db47b035a41cbd568e0008db2d770a880d57e53d2f6843477fcd1c003fe8e4f54993fe0016156256c3be2b4b2cb86d7044a89e27b5262d1d86, 0x250a79622a20343208ed7e2f35d25db472fd05a0a4bd21869ddfc597704b60191d000e0e038d897a0023957b1b04cac0383770681b8409a2489509414828000569657070580057441282ac0d69072efe393b8af71c2d6409, 0xc06a39ce36d6f35adbc8002184ca08c4b51e4b62cc1400046d96bb81da596ff90c350f55b81a7ae344a2c92d89780d475726dade60356b402028d400082d2f4863bf7705fa0192d8b299947c7268e0013dc962fc001802cb, 0xa115f2bec956426f0314576e35b2a34776f20008db2d7705f96d9b0bc0a3dbcd6c3bf05096cdd9c09fcffc96821448ff8004f726a4b000236cb5dc48aaf75ca3bdf089a22d00da0667544a14468280020a4596e04b6b8d12, 0x23700ed647025a8ee925e7923619bb13323a0017d270b62b6c42acb274a546fab41db5d1d28e05885bd4f29d360c01a391b65aee0bf1a83ff615bc8e535b1c9ea932350000ef8ad3c52e1c99aa35b0425320f35a0014f3fe, 0xad28ceb005635a002ba56033e5e6b64dd8c712a2824e3500017d27010b522d8b0b5b6c28d82c42deb2c9d29d52a37d5a0ed74aa880d3008d55a88e8e0250a781fd7e2f35d0d4209415606b483977f1c9ead857715ec6c075, 0xa1b44d5a1701dae963556a23acf0d4056b04396390750080093311d000a782b58535a5eecb33c54406ab556c3fe93abf38397646c72b93c4e435b53d72a23940033c73acc88da4e00067cbccdd8c712a2824e3fe00118b3c, 0x10f5382708653ab90e091d0000501a2cb58810d513050c36fd7d3004e0c189411da9ca62eb850170a78308000280d021861b7ec0165aa260abe938306250b10b581a03b52009db110ac2d6db0a2745bd4aaf253c37c591e0, 0xad87fe4d0000ab60ac5d833474aa784960005ed9e3b6ad509dd4d7baff050000f433e245ff0004a4d1e92379000a1d29b470014ee8280e01c0000a0340876fd802fa03b5201f2e4b6293aa729d09ccc800505a7a0c527000, 0xb055fa631ff84f00ec011a2340026ec9a992156c158b3fe9fe33ce04d13340017b6795a6b61e43fe00d3440740d3766325284e7fc0017bb2ccf2b01a8ad35b2631ff9bac7d0357e73b324004e63273180017b67925ab034c, 0x5c48188dcdd65b319dc5740ab60a4b1ff829012b4c690009ee34c140001d5340033fe000bdb79278a587084e5369c14f1ef5c4469034dd98d5d213855b052583aa680064680017b278a587084e536a7a0a49a99312a66855, 0x4fe77e71c4d4b718c004dd89b1712dc5c0005eecb33c6f29c0f7ae254406aba055b0525ac59ff8295a6b61e482d03c01d7e770cb4988919bb18eb21f75173da0f5769346b9ce28b0013b87949a000a220f41e0005edbca70, 0xae44c83aa68b01615dc5869d4a2ed52297f3389b9a25ac8ff1fe00089b230df28b000de40f91d278a5870a9e3dea742729b4e0b890aaa20348c48d469516eda634dd262cb5dc45c37c77e46560ae41563191a001376c5c14, 0x7e40013e1f08d20022e44bb0118c0056982d1700037959607c8e93c52c3856229e3dea742729b170a61382e2bb8a880d3b698d375033fcad305abf44a9284c62cb2d7f8002443b859b164005246f2a880d5608ad16625d7e, 0x4e73b13c1a98328250541e80d544b41a9000694d4802352001712157e5666b95f0516828df46f45280a4a4c90009ee37c6f00180d5101a770cb6f991b8c75fa254562635a4ef9659bafcb024198d27c9c3cf1ae2369344c8, 0x3d6000b29dfb17590f5cf72a5469e79eb00162cb28ad6c1595c635fadb3dc004148c069547c199ea0014ed81ad20e1ae4cd0015d1bca7079b00cd4c14071010861a578518098c1e000de601d722641d5e11319bb18134585, 0xa3652d8f00a2995dab5cfc3d60028b31e63c0028b3309ea002501321b15ed96b5c50d18098d7fb4d421094aaad73d0a53cc6bf5c1430004d06960ca86000cb58d9ef91a4c448cdd9ea5960c9e43d6a3e74a733e4a1b0b97c, 0x530b682700e3c143689a9b2e0de5ff11a7f9326b53a93d646d96bb879af0886581265010070006375d17d37960007c8e93c52c3854f1ef53a1394d8b84e08555101a83cee196ccd3d75c899075940a18efcf78dea14474f5, 0x50cc1937ac4596076a400e5c2ba41081a600abce10b95e2cc8000132e0461021ef5e2b14108210008550b30050c00030814068b2d620435440680e8132d76fd7d30003e8558327023acc89e29e52c7bcb78b8bb83854eaf1, 0x5c2c000d01349cbc45917056818400043068076a4014596184072e15d2cc9872f8b6207ce0d4e53a13807000086a880a0340c2a198301da9003974ae1596b100d0214decc80f9c15e2a745c84e536cc8000435440501a061, 0x3520018004ea9cbe9bca6f6655a6b0414070cc8002c25f4de543300664ed9f948a664001612ec5f4de537b0054406a64d6a3d646d96bb879b011e110c6640001a01da9010d5100eb657618581450cc1aa526f5b46c1570e1, 0x6644c8d4c1e3be5967bc19a14790d4800b65281f932dc28ee25c40f76d4280026f5440690311b9bacb6633b8992f36b54f70004cad92faac0f083abf22372820f000a81430a7bf20004c961569ac1159e14cd76c46ddc1a9, 0xa76d92fa1b01d5d783899b62e0cd629c35920f000b64e9996bf2236ebdd7800b64a880d419771261d356a74c002a027c28b064004f78b8cc8005b2600a742754ea90a8aec2e1a27434f02c25d8be89e91d53cc2dbca86, 0x15a4569658b8ebc8d9e265b045dc4110000d00ed48086a88075b2bb0c2d70814600beaa501a026a198326f6f2b68d811555c388708615d8b08b6af153a2c8f050da261395a54e7fc468d4d7e6655820f44b76d5a9d4861, 0xa261415a54e1db1a842d6a53a0fd9e1a80ad60872c720ea0080226607e0002854ea90a8ad95d8614be80d03fafc5e6ba41199b5c86c1320eaefdd7bb893082af803f00112e39039930cb5df91b2192f6668008324b692498, 0xa956c9805d85c2c2c30b054dec196d9b055a37c1f8325e42c8b82b401c00282d3d0640c80001408603ad92fa54418582d4abb00d00ed486169bd6d9b055a3806f917614c189dba55c2c000d0135d8b08b7af253c2c8f050d, 0x38b5357e84300003aa729ca8abf6a38c761e0fc000162776d1b32a80680000981a5f2c19b354859a0597eafbbb070c9494d53d5382801d000039515ceb64c158413b1c0a5442085a9c05000013028076a4034086a880d00e, 0x6a2a703fa8aaecd40000266a021a9b52f520b82f55e8084d4000a8abf6a3d4d61e6a00000e0264e0702f556f520b82e51ca00007013572ab40e8345a41841a00007e10ea42fd5f67157a2f2388bf1679810c200172b0f, 0xb682e5540170000380a01d60ab39812f6270b48d40345720fc30817086f86a42fc55c6040a000a774fc0b8170000385aaf138abf6a430f0863294e0340000500726f06837c72ad2350be58301da90aed7aafb386dbd7181d, 0x3dcb000a00027a38aeea96a9c2180e80002805d7cd485eabf6ec1c124ea742784ea9c05c0000e02605c0b1385eb521729c52e05a96c50ea3342c0b8000286a00b8df16a0d1710170000396912702756aa703fa8b51d562e5, 0x61cb481a0140000500baf85f35217add8270c381a0430000d17e2465f670493ac00680010a929386bed60a46068001515b25f3762a430b02e0000701302805d515ceb64be5845d8a900758330a42aa196c2462e0c257913b, 0xbd40754538b53ad8adf086854e18515f65343512852e184b60b555a394002f153a0d030800a9cbf12306c5f6705602f124ca5c1a16e16eab8218005e4a789c834000be5729c502e000070145f005c219c55cb5217a938, 0x1c04db302b5f6854e0ac05e2499382df5e810c2736f35ea64088de022001602d455d6ec5c0b7554dbc0036601c04d232fc42a70d82ac15d09c09cadf5e80acb629d58a1aada29c5582cc158005a60ac1580060cbc8e1b66, 0xa8b538e2a460d4bf10a9c30a2b05718614de3845aace534a54898430000ad232fc42a70d82ae34de0ac002fb42a705832e24de0ac002f501c04c7281a0225c05cadf56e05ad88dd2d4a8013246198bed5d21502200072af5, 0x5e2a745c84e536084002f50560680a3066cc70eea8b953ca6c2803400005165d4538a4aaa75b161c810f72c55e24e8158005ea0500882ba8a716a75b135010d7da15382bf1602e20d89bc6f83459f6c05b91352c0440002b, 0x9b876c1080002f520072f5022ac5695b11bb53aa282142ac155c8e00220000730657550c10800028bd408acb056be410b0eb6237551d4e068c155cdd4022000e092609ca741a0005ea0ac0d014596a44108344dec14e0926, 0x430b2e0d7855eeb091bb4aa4400084692394d41d01b132a0203a3b60005c9a814ce39c003a3a0002731d0350002f897eb321c472800674ee15101abbf5aab13a979a0ae104032361840050c4be0ac00021be424410800, 0x1b04c838b601ca0015101a1725c2a40846163755a19b33a394edab7a486a196df123703c728004f89455b800544068b290c522efdd48a61ca0015101a1725c2a40846163755a19b33a919dc33a0c276d48ba914d5d072861, 0xbbeadced8a6752dbf06cca98ed244a58b7ca9fd2b51a7d50a289061000360993617cb6ac4a36f000a880d32dac246e25463afc76c002950c2a880d0b92e15204230b1baad0cd99d48c396efd6aac5491d4bcd0566a227574, 0xac802a7114baea238ed8e50014599e9db00000c0120e0060019691bac25ec72c07af63940017bb2ccf2e732dac246dc1d7f834304728005440685c970a90a544230b1baad0cd99d4e070d71a460a0a78940611ca7ea6ed24, 0x581522e70e052b719500215440685c8e535029a6ed2471d77c4a58b6c09fca94e37d6a10728002f6d26c1596462cf2a45c64e0b8d5101a65b5848d8e546e8cdc187dafc3940032dac25eda4df71ca00c38c2756f58a70d6b, 0x3a050eb533dae490e02613414dbc728004f726db7800770ce945b3d000ce9ee97b6937dec1d2ab2c8c59e0dd568918943800753c5c7273b19614a1a7846f0040187151290e00192508244a18002f6d26cb2314e070d71a46, 0x9e28dd39803b18a24edcb1466002b128511cd28edd1b3b60028b34a69400126ab7806ebc001a83a1490da1d0000a880d0b9a91738701c30a0a7956a705c64a1658cc53444d4a8846163755a246463658bdb49b04395dc33a, 0xa05c05cae353c4a165a46198a6889ac052b718422a06163755a19d33608430a31b2c5ec72b49b0474119bb867450eb533dae490e02613414dbc308002f6d26fbd83a548c59e2e348ccb6b091b75f490fd40f4128281d233, 0x1c046e72a202f5200a3050c2b4ace5bfba8a81568e560c9bd872df2d86bd73aae48c2e174061000ab5691c30a0ba14f128596918665d25345b089adf52a21072800022a898281a01d7380bd4802804d380e060cd99569c3, 0x4ff38ac5a8446a0103928c854ebd18a3500158a5908b4f168e00b50aa2ebc005176a0d40004f43c33829552b9e2d6928800ad3604cedf17855a9d4a330015a50603a6a6740004ee3ba50c0027ca1941ea0a514bf37872800, 0x382b9d232e8170ab8d7aa260ca7489a9610cb7c6e81a4e0bc45cab433b5847282b1235890314339e8d4b297b218f0919d7e7536e2b56024660000999b33b5d2fb89140cf744324609c8540740f412828e823367960ac1a51, 0x42a818a1c0381f5d15b9652f75891744e7d61ca0080048d6715101a45cebc3ebeb91b00d349320e4ce95bb398000028b3396720014449e7d60028620575e00009817a917080706109c050088345960494ca15b9d671505bf, 0x60ca7489a9610cb7c6e81a4e0bc45cab433667519c004135a6088919ba8b9d79a8b4d00ce81359d363139a330009190aa0628700d5bd6245d69abd93589d0059e411000a225140100167150215800246b140139f00000246, 0x566a21907d7d7235349320e4ce40900009c7050aa09ad2742d357b85450e274676784d600c320010ca6897b8540013e1f980000009817a917080706109c050088345960494ca15b9d671505bf382b9d232e8170ab8d7aa2, 0x238000393492ca691a9a33000738e7d2439e001439ce39c0000a061068b2ce084e53a0455121560c068075ce02f52009d9cb7f708092a05cea65232e8170ab8d791352c2196fa701babc45cab43368ce003b8ac5491173af, 0x9ba66cceb49a90a584330b84e90e1532d12d686c2add6d69cef656a9a98311980010c7042729d226b050aa3391a8188e4d1936259479e36a678c005857dc43213dec99f0c0be49b000a7489932466fadf711c4660026e11c, 0x42aab889a9610cc2c6eab4336675382e248c1f6bf22e752246b156a40c50da3e0375b05aba4670e41f40019b33b520e084e53a8555711352c21985970544068f1a31b2c5ec3ea062388ceb9612b42cb5dc33d7015a83e800, 0x53aab8075ce194a6489a9610cc2d96e127716751a97b3c60015101a1725c2a41c109ca750aaae226a584330b1baad0cd99d0fb5841589140c50d96bb881e594bd90c7855f9d4db8ad58083e8005440685c970a907042729d, 0x42ac180a034596038092d2a86705382f109d739710ca5329194eaae226b054b08754073c3ed694120685c970a90219858dd56866cced7e45cea448d62ad4818a1b473c758608c67771600f180054406ab5603a908558304e, 0x5a550d382ae5e2b88b80b948c3294c913582a5843087616a806eab433673c3ed81ad278d19d611ca0ac48943784cb4bdbb846a0480004e382742c0a0a412a741a43240c471f7c2a6788c6bdd729268cc0001302e04430aa2, 0x2203809ae5a90bf5515ceb38b496c300b6371aed5c4532174b630a5e29c00900001c04c08aa203404aa759c5a4185b327060abc4e08110005c05ca9b0c200008aa203403ae7017a900500986142a7042703460ca7565812, 0x60abc4e12330000380929ca9c0457c0140265c16c2af172069515475ab6d0b550e59942c3eb0c48c32986aca572aa07092557478c0026f1bec355c8cc42cae83e800022050070130245c16c59c5fab56a454db68b3009000, 0xbec7a278bf727e7a00027b8b10580017b2ca46cdac20822002ff9a02f682904c094da36dc2b8aafc2c46359fc1d5e684b660015a6c0a095a55d11e15336aee2b141f81300d28235001430da9b50008cd37b065e471119800, 0x7ee0014443146a002b49e3022be137af23dcb96a42e7026050092a0a9d51d5123301ca71690e0108a66e05ca3366756c2952285b94d1cf60ce940d17b3408d6fb839b0ad988dc1136aea6b541634a7a1969e8001605dc5ac, 0x2000f18115f09bd791ee5cb521738130280495054ea8ea891980e538b4870084533702e519b33ab60b729a60ce940d209415606b49e8692fdc1cd7bae4361ca57eb4c46cdabc26788c6499e8000a21ca394000d251a839, 0x86ec8445c9e000a221bc3700186abec53936000990d8726da886c58000d26a3aa2034be2c2a35af6360990737295fad391b36af0996d6c3beee2283cda115aa4ac9797083d39ca4864002fbba54de15ac12350e601000a67, 0x2366d596bb83c9081d4d6a1a505a09290002001691e479b048691e4000a880d57b9452f607d7eb4f69ac61f6944000993495a4a880d11b36b27996d7e770f09e69e4ad504a250d29440014d57b1b0e522c0aeb5365241c9b, 0x430bd9658acefcdabb89290480010c2f6596a42e73c9046469e4000a880d3a9ad4efe0b44b770a40693709c3589139e4001521802465ce04c072d21c0be042299b9466ccea9aa8ea8937b0674a069a480186528a13c07, 0x2cb521232e73366754d2a2034be0f257b1b10de1957e7535a9dfc1677069544b7092f426846159489cdad4a2236c5045b211d520e7ca383586b000403812eb1249bd15d14e5100054406a09411bbf5aa585625bb5fc56432, 0x28049501e3a9cb96a3aa24675200729c5a4380422994df702e519d5e473d6c16e3dce958001a48cb9cf40012ca5ec861acb0a792b55de75385608e170020008617b2caefe0b3b834adc24bd094e7856521e4000430d017b, 0x1de3bc0019b33aa695101a470d241cd8546a36039b941f937674a73470000cd99d544068bd9acad4b75d49e43d08e00017bad282706c20af646ed31e80003f0560913c8002770fc1f8002b4d8177f7c5dc1ac00004c08af8, 0xee121b801b10c80019b33ad26a3aa2034be16ecbd1df5a88dd2456f09c990737c725ddc289000d255101aafc8b9d4cbd12358877d6a236adf01c277295c8990739c09fe7158b452a114833d7d93aa0e0e86d43a0004e6, 0x236c5251000a90c28cd99da8ea880d2f81d0a259e231944b76190fc1222b1ceb2d2363a0005486143beb552456f09ebdd729aaa2e269f637d24e51000336676a3aa2034be1a4a891f82466e8ac1df0c99691b91b27c39a89, 0x54406abf0fc3c8a266eb9d1de46e1932d3c8002a430a336676a3aa20343a0bdca2afd290740002caa880d2f81f824456574c1b0803991b93f2900010c2f6594cd99da8ea880d2f85ba3beb5524c04efd5b8d877125e01873, 0x3ed5a9d219e1e699e70a38000680bdc8d8075ee1bc093ec7900054861466cced475440697c2381d0b9cf217b9455fa520e800066cced475440697c3493c8b765e8efad446cdab2d77090eb907367b25d189e400066cced47, 0x86f61936d469db1a10f1bc920e4684a3800158ad188b6a0d400010c2cad4d44a90512002b110c340596bdc37b46d4276d86b0a22da9a894cecf80051767ca240057e218680bd9651c0996469e4af6ce95bc37812efeb1212, 0x67c00124a479e291c0054861404ccd99d544c180d00e2ca5ecd05ff2188e16ed6ac04efebdd72770ce99eb70b5544a1626a86859886bc5470000d017b2cb521852a2034a814e57e47046e100acac4add9f4d0c04a25a858c, 0x65a46dceda7b4d630fb432000ce95bd62158cb48db9d81f69ed358c3ed2880040784e90c8dab765b58856243000d26fba9a97a46e4f23584e90c4b2b765b58a921b55ce8b923c3021a5f19f4cfa8ccf1f8c9e00133e6933c, 0x718a3ab8571792f74005484dec280999b33aa695130674b5384201a5400394e23869327abf243af63625143215958a525a39db61ac2b50117545a011b81f698fb23800145da03400010de6ad7d9480015101a8955aa19380, 0x7280e5ca000ad36050554861466ccea9a54406abd8d87ba8f01ccb15bae52b517b3592c40020954406abf4a4b4d2c48dcb10015a6c0a3c65a0e456585ac561ad1ced9620006c572544069dc33a7bb7c20356aa71682ff97d, 0x56f5ed1e562a4969afb87315891cdec348ea5991c00002666ccea9a5449bd833a5a9c2100d5485400394e30a471606b4cb17295f9fb97bc1b34056039ac48f144ab777046e0183900066ccea9a5440696ed6a359658bdb49, 0x594bd90cc04efeb93b867adc114a259c4cf40010c2f6594cd99d22951d5101aa90b9d1c56a77f04b01416770ce9eed7e1b0695b8403405196b891c9c4eddb627f470000861a02f6594cd99d5440696eba982279246b3a, 0x470cf6b52dd752a248e48d3c95ed9d2b7b4c8f2b152437b7dc398ac48f0d23a9663c8000861a02f65955029c7dcf0856562512d42c6437b0d51a76bf543ca240010c2f6595dfe0267aee2bddfb6e047284d087db34899b3d, 0x8642b2b15a39db61ac288b6a1545a011c81f698fb00100066ccea9a962fdcf2000a9d51d5130624b52185013336a680d00e2f6791ca1ac6cd5f88e289358000861a02f6596a7547544c1892d4861404ccd99d034a800729c, 0x70e4040053b00c01c808e8000a896d3d007200008af8028049501e3a9cb96a3aa2466c00072d85a406aa429c0269bc420e074ac19795c052aa64f716e39ea6ae511433a66c00b0a1d00e4d63493c927abf243af6362524a2, 0x508a154621ea034093c6059fc4040027c3ea6b0004271b15eeba29954406aa444a8655a984b8d700155dc32d23769ad39f6b184700019b33b09c6c572af6a880d57e7532f6b511b8b0cb4575a9b283a1dc49b8697c0d5465, 0x7015aaf828b4056808e1e40009ee1711c00004ccd99dae8be007543a9c2194b13c5a4de54cd47544c158001a84f5ec6c1320e64062511cad4b75c6b80770cb48db9db4d27ebfbeb4246b07e508b0e9a5b0ca88349fe711db, 0x8c75a91c00002666cced7401cb495101aa9103ddc32dac2c24fb23883435d6eb83ad4362c79f60008e134a434700013dc294860002aa907d68e0005f792cfacfb000afcea5c1d6a1b163cfa8005440688db2d771012b90d8, 0x71a84a841db9513893f901000be0072d26f2a66a7547544c140d548540a7009ae8166ac8ce99bae97dc809e481eee196d613eac24fb238486361c18d78349a6c2c96b4e4040001333a66cfa80e5a4156d3d855210686badd, 0x5f153839932af6919ceda6aff27d095089509fe7158b3b777df21f5adc7d80027b9987d4002f801cb49bca99a9d51d5130560006aa401320291984bd033a66eba1e481e7d5dc32dac309d32b9d8955ec39c9fbbf5aad357f, 0xb1072c0033c463659b4bc451243df42b700140c038082b0a240054ea8f03ddc349bef52180246612be2a188652c4f1693795440695029c1b04c839b833ed58415891ac50687e5df14e9a5f1b61b0b60939d839e34a91c000, 0x5407bc0729c16c406a7547a9004ce5ae81668e15940f33672c0027c3628e0002a03de0394e0b6202be169379532c02a754754552009a46612f40cdc0f7708e121c27ac20aeb141abbea40f1585b0d3b4e5ab77858330bc5e]
private def sub_c_0_3 : List Nat := [0xb3f5e1ca3b70017dd18d82b069452ba7f7bb32e893f70009ee16bdd000f8ca8952a35831ca39118d421f43b700145989b940015eeb91327c6cf1189d240524ed41bd788cf400404ae4361c056abe080a3291c8205f55b800, 0x5d0f412319b692edeefd6aac40ae13d721b0e34edce22387fa9c5a0883112b88da8a872c00349bef522a3aa2034add1c2e177046d7c33d48709c4a02b12358853bb711d388ff27f9e89452ad8385160a894a876e001dbbf7, 0x3de0394e0b6202be16937960153aa3aa2035520099cbafc5e5d48a7ac48b98482b84f2f6bd932237160575a9b2926e3ac34ad8435ea101000a80f780e5382d880af85a4de54cd4ea8ea8982b00035520099cb56e8e1dc2e1, 0x3b67f970a3877ecf118c93202002b082b65b588539fe000ee15101aad55eea41dbb4d1288da3867aba1231db000a880d56aae55eebf1cb237602048a7afb58a49d64457390ed800af7160575a9b2926dea43421a72c002a0, 0xae276c002a2035522b545677f5f9dc5f051682914c976e0c2477d71a25585b628e4fede0ed80002753aa3b0007266cceaf801cb49bca9c5402d94c9ef544c140d548202d2504a0ab035a41c58b4875eeb90d871b5aaf83b8, 0x355200729c3fd5a853d62056a1570b4a470126f822b00151d5101a3b67f853d62ac8a16721db000676a42dd75235de1562ac3789709fe000362b919b33b51d5101a5f15d2fb8733b6b75d48d77842447e27f9e95bdfd378, 0x6f35c88e0d833753aa3aa260a0680729c3b762d15d740e60e15badd75235de1456ac446eefb3d4d33a90d617c2a76c002888becf4002a2034be2b545677f5f9dc5f092edc1010efae3449d728e7bade12bab700004cceaa2, 0x6729a515800ae55ec8617b2ca04ccd99d5cb51d5101a5f15d039a2bad4efddc5f08068083980002666cced74bfe5ecb2aa2034b956eba98950808db66b4d5fe4fa1237b422c3ca84ff62c4731e16253243a2b00004cceaf8, 0x54153aa3aa2466bc4f7af2202432ff97b2ca04d800393366740754310ca589e2d26f2a705b29960a06aa45721b0470ed87345778853ae15d0ea4f45df840a448dbb8b567d839800ae558942ce469559024d8b80c239dc359, 0x3366755130501cb480d54853821ab50a7ac412415ae16128e11748a7856b08de0e0560015101a89d5f82491c9091c45716672d0d06d849001589172859c8d2ab22270927d60bd6e770f902480033aea4ff44e10c00172af8, 0x16c084b62f2532de41c99d336404b297b3417fc860730575d225c67bef5a96eba91af835e156261246eefb3d0937970a8862f886a34cea3b6a402d4f00020028bb4f3b600203382b3e21800562c2e5f10d41d09200009839, 0x552b185b817000ae50b2fc57432c0a00000203809af95ca05d511705b0abd682d50225aa8750b5728595d0cb1c2c340900019237c5aae2022000070130280457c012a9ca71501e35cb522a3aa20348cd692d8600005789ef, 0x5e8b480a5b03847bc10afb5e4916da94d0863841305125203d4d2ab2274528ad18bc5490159fa44694a455e40920014a8d8265818158000276d007001b7b53aa4068034a897adb15a46194daa802942e8716a5e803d5595a, 0x4d80f02d0000036f6a75480261a00d2a25eb6c4c329b01cb7c088175aa7157a2d20296c024af14debc8e21cfb6b6e57dac05ce49d55d14a2b461883f609200000dbda9d52009868034a897adb130ca6c072df02205d6a9c5, 0xb6a5341312914603d55d180920008617b2ca006ded4ea9004c3401a544bd6d89865360396f81102eb54e2af45a4052d826f5e4710f70b739ebf2daad4b72bed602e724e44d55a96a294568c06c478fd8a989145e822c9bf0, 0x296c0e11ef042bed79245b6a534218e104c1449480f534aac89d14a2b462f10a3a480acfd2234a5012f205a000006ded4ea9004c3401a544bd6d89865360396f81102eb54e2af45a4052d817b092169789c23de0857da45, 0x556a5a8a515a301b1fb1536202446722f41164c39a654d8eb480a3662878c9956380805c0051668a78c005960aceb480800b036bdf836db2c1cc000490036f6a75480261a00d2a25eb6c4c329b01cb7c088175aa7157a2d2, 0x12233917a08b2780c39a6c6788c480b6962854a8d3e8092000132455f6b9ce085a00000407013a901a2de9860355394daa25eb6c5692df0236c00a0175aa7157a0490b4bc537af23882dce7afcb6ab52dcafb580b9c93913, 0x3c4255483590020013dcb720e001439070e600000812b7a04cc329b0d00695101733aab00b2d538abd2a400e5a416807d4e5be046d82cd76c1250b55a382bf2daad4556bc5600cb2274528aa6f52cbc8361cfa30fd8a9b10, 0xb094fdbd01e0000701300204aa4068b7a6180b81aa9ca6ddb19d544ab00b2d55a4b7ce28115e96c02d00f092beeda8433861457914d4de38494af1534aac109130e74544951852b78851d62a480aef23107ce7e929107, 0x17b065e6d600b4f0886581265010cc000a488b5e6dbda9d658bd858056e027020ab029fc433d69c410c24b1b0b4002860f90920026e198086002ded4eb041611a19e0060ac004e64f9500a214555605c005485fab54c3012, 0x67530e25081c06069045bda9d4912681783330116a313d0c9d45d81ad20f30502bbfcf5a7000a5035ae7b1f600179a399e23d0000bdd96679219c30aeb29186051bdaf7244f100065b30ede986536324343b644749126817, 0x3ed3a6ff52a6b402a9a9fe4000027750ca6c9f4ff000a5f4ccfb000986914942c13881a2de9865363240d12a55153828a9641054196b3a33112b018813ec1e4fd20064e8c6c102b51760eff52a0153c4f0b5aa566600032d, 0x8ac488b2a2b244002ccc566755a6b60ad65b586f7509a1133e30d94b10599c322b0013708510a001375119faa90bee61af589580c40d6164ecb500456b335a4ef93213f2e1f6ca327e89c004dd44780cfd231b040ad45d83, 0xa90beeda80e02cb49562f50021a2de98648a06aa729f536b556f8512504a864a96582aa0709c45ccbd2619e0a1b44ccc0919ba1e4fd22344e4b5df607ac2429f92ab092c9c9117b0573a523a739a76a4be393330001df561, 0x679422b860f44e0009451855206aa29145363846733a65b58485150123375f91fa5561258dbb6c0e4899e17bb1289c910004a4428a80919d8fc924a7355734c24da92f8e4d1380053aa540600c0014ee8280c01800169813, 0x76c9480032da9094ab49df79aedacc89f9704c9f6ca327e27c002368acf09db581265011290002ca5ec863c246c0028c44a76cf3633d7bae4360992272f708085150636245f90495568ac003cd70082505406b405f649b8c, 0x13e0009451855206aa2914536411735485ea1e4fd22b10358596a3613e8c6cb327b041612904376c7a145d81ae57fa3580a8335d9eb4f6ad6adc0031b700828430434d2a46cf8430009edd52910009ee5e2690015a5e69e8, 0x5175ca33c07ad2948005968b8c9dd1858b02f59290002514615481aa8a4514d9042755217d94d388b99232f5244ade6ed2441054126b2d46c05e0ca2d13e8ad18d964a4205938437476082c3b6b02a2deb5fe0155dab5cf6, 0x2a093596b3a02f06516a5256e205bfc5c76d58301d997464c81e3d6018002b132d8335217ab3a2f2bee01bb6b335eeb91325176a914ce24d2895055e56e179e51965c4e9049fbd956e002b132d832ce91897b4a420601bb6, 0x168660000b3384a714e84f29a000070165a4ab2a4001026bed69db5330b91612fd2500317a2333880fca680c0015217e8015844a1722fb01cb497a81316478286d130354601faa929a7117306a0184e84f97945c246b1208, 0x41177ef9a332f31286760764e94a2b5693be596b9e04c00e1d198005cccf11897b0b15febdc74ad277db4e218b46f12900065b5857345cac16023a2330b08cc003bfc0501ec0a33000518a3d2428e0014394728e00154a9e, 0x18cbc9b1d7377e4328d07f0015c2b8e008af5cd790004a57cde09be162e515bd711b5802b356f9240283f87f0014e0589be712d8eb32b700181ca914b0155bf0035f4a4002a2d4e5cd5217a91653651d96d617e4246b13f4, 0xc2ef470ac442cad2800209ad2d2a4757b4db1a0de16780ad640057c960d15a5000510ecda2800a90bd6b087f19d128bcc5c8cf6019e8009b83ed79000a90bd6b0ddf45a1fca3073675376253f42f2c6d290005ea9483fa31, 0xa24d280054522ca6c8254ea908597e2f5ac294ab15245e481eb194667aed9a50ce636f34bcd606b36041e3ce67a001d1d961b1235ac80076d58aa42f5ac2bf2019796b29965ad7b2655fd9e5086952c10958c94f77ab7d6b, 0x58006a8c5455515383619822c8cd4daab1becf5969460e6cea6ed247e977d16e036365e62523623865671a7f4ae7d6b8d12718534002844b7388e9195b410b1c60da32a0026eb4a9c6a112d91c3a56808e0004fe95dee9f5, 0xd15217a9460e6ce8a3cdda4980d55bf445e8b593b1bbee58d2944a46c470cace34fe95cfad71a24e30398009dc58cb18000260480b2ac00203c0614d29a002a400e5a48597e2f500204c9314d5ccbd179a4616478286d13, 0xff0cd16bf25567480054842cbf2f6926b7b53827a9d3841a00d12aba2aa5542f565b584cc0ce8945e51789140efc955b3d0937de2e5603300019687fc0f7deb05ab3be594a951a783801b18c6330002f6dbd30ca6c6fa45, 0xba36f6a72f5c0718d9e2312f6c7dc1df7b0416104d81b071aefd52a418946789d26208b5ca8e69ba8bd40a7f9ed38ab59d6015134fadfe1cc00213c8e1b6d15c298b3ea0014398b316001ad2731ccec5ba91f1cc0017ad61, 0xaa8d24861d200081d030913300027315e1cc002a400e5a48597e00101e49aded4e09ea74e12e6bdabd0098680344aae8aa95506196fa9b5ea1cccc0a92c639867607620c9c3fdf70e6000db5485a48597e1c25cd7b62e580, 0x15258d8d8ce807584e95f71c903d04a0a07982af8572bfd0ac0522daec9567b428ad66b9cab851fa2a4005485ea33a2e17b3404326022f9bb8430a9d69143906c0e400128dd60e41c80013e0e41c800104df6836598eb000, 0x415607055ac8e17c2c1e159094aa48caba8c7d58b1f5000a843e1f5000c6c673495a48281e60abe15ca13c2bbfc8b405395aed5ae7b1b6001520072d242cbf00080f24d6f6a704f53a709735ed5e804c3401a254aa17a9b6, 0x81f7dec0d6907982ac1d2a36c205fa403123375792ab7e47d6fd20c48f3c539a0723f621ea1b6000a22612070015a6c0dac7cb8563220c2cc91e041f5000d26fbaf56366d8671f536c001a4af515b6586c0fd84f22ab0a09, 0x24d6f6a704f53a709735ed278068952a85ea6d8b297b3417fc861f563633a01d613a4392fb8e4000205fa4039ba33b086153acdc2b8d12720e047f5666be7d4002d23315210b2fcb7b53827a9d384b9af6a455500697ab49, 0x67882505233943426d4b4393233ab335f48e40eb2bb048e0029d80701040c818004f6fa523800ad2828fad964626d90791fb11265ea571a25585c648919c8cc00494b59838fa8002f64324a5acc1c6d8002d23315210b2fc, 0x2fa95e140730000396919800352174a165f803c935bda9c13d4e9c25cd7b5228130d0068952a830cb7d4daf5152390bc9b648f604a951a928cf118d966d2fa05480036c7d59e231b2c91dc05f46d233a242470007d6cb231, 0xa0a0941280000203c09d485d21a00d12a01c6196fdbd537539692f542c49827afcba2aa14ea4555237ce12e65e97b4398e6b3c6605494667451e6ed24556fd117a2d36d2258dd6123858e601e84636590548c32a21ab94e3, 0x2a841ca300049a27d96df702f58116bcd238000851630344a8942a9a90bd45489f244efa255f7c0620593879a4805c720ee000a1c770e40003985259e980cf1189e841282ac0a339434264cd66378ee458d387042a40053e, 0x2556f4c329ba90bec64aa821458d734c3250aa49d245a9cbd4773b64474912691c148f342d3101030819e57fa8cf11fa9c90b4002924dd9868d80d12ab7aa6c64aa867405e0c946bee169e15812650102d00066278ec0932, 0x13f12b01df7102c9ca300046cf3421bc2b024ca020430008dacb1e863810c1e04971e05c218004467ea61a36b7a6194d8c90d006996b101cc205e6c20679658f431cc157dec182ba553c539d8c392f12285462380003401a, 0x5ea04d9d09f1cc2a504091b3c10c21800a90bd44fc4ac077dc40b2713e002b1a4da4851c005485f6b9a6180101e04c3401a2544a15480e30cb7edea9b192aa09d2f4a9cb497a963214169040919ba1e4fd223238ce82195c, 0x203c0d12ab7a6194d8c9550914072df5ea10eb0950122fc9558496365709144a13e002a42fb986004078130d0068951285536f4c329b1920396fd4e5ea10d9691c153375040430000040781a2544a154aa827403969548, 0x3383c8a49bb4930195049a390db4c091205d18b671037cd45a0ab5ec7eff34372b7dc05571ad6e7854800a90bee6180101e04c3401a2544a154dbd30ca6c64aa813e1e4524dda48540723be02e27c005485f730c09868, 0xbef6094582bb075c928a574ff1a0ca9bc3920013dcba32a00261cc0b2cc408e081238001884c336d30023554b024ca0391c0016f6a706a1937dec105805760d28a7f5023c48e1549ec118230004f6ea0aa000a2c9ed9491c, 0x7e4aac24b1b97a572c087fc0f6aefb89f00130c64a45980cf1189c99ba78d9d310103626762494e734e8497c81083ef2c99392002cb4c336d22440b1b63e572fba003c600261cc0b2c8c4db0c9238cea448816371718f95c, 0x7498da239ba8229214798632522dbda9c118ae40f33c430d23ee392003075afc1486ac74f22b8000072d20261a00d14730cb7edea9b00203c95128552386a42fb9863255413aa9cbd44f9b81526d8e4d612a122448b3a, 0x2e204e945cbee78d16dafc14572c18034689452ba7f466654de0250009ee36a33001171c197b218d51f74143488b4001d2b2c360ae41481e690863ee3c600111cdd411490a3cc3b7b5398d881806ce8e91c9b2c994ae1c9, 0xc14572c18034689452ba7f32b598de3cc0e60000981201c059692aca90bd40080f29aba4345bd30c06aa729b5be4a839afb5a691464db504cba1541285ccbd01293a55330ca314713eed911cdda48820a81c919c2905ec03, 0x636f366ec0f4ca5ec8619e7dd85147d099c164078ba40e60000d2239ba8229254842abee619475ea338520bd80605c409d28b97dc3989f81e05c0017b218d530a509b20dc84f800bee88e6ea08a4930ca3dbda9c856c0daf, 0x5363250a91c67522440b1b8b8c7c735f7b04a2c15d83ae49452ba7f8d0654de02b0001a00d12aa908557ddbd30ca6c64aa8274b9a6192855251ea72455eaed911cdda48820a805a02ec6c40c036747483995cb2c1180b800, 0x5363255413a250aa470cc35a451d22af50866e0b1cc06780ae6e846103226c4cec4929cc2d4d32f80ac0028886a168004c3981658db5bd30ca6c64a15620c6d8fb3a1cd7de44a0008c0003401a28f30e605964626dade986, 0x15210aafb98604c3400101e068955bd30ca6c64aa801cb48a3adf48abd415d6121454048bf25561258d8e60866e1159220560017ad6136d2265eb3ab021ff03dabbee10c0000101e038099865be1a00d12aa908557ddbd, 0x5c8b480930542a07d8311da864f14b0170003809d295108216a701200000407d4801c04d7aaac02cb48090255a8854942fb5a603174868b7a6192281aa9ca6d6f8265d04a864ae65e8aa5544c302e0ac3ccdd4103b85480c, 0xb7eb48093055e27bc0bac860c0740b800a0b4f41801700000407d4801c04c062a2b9c068342e95c96fd6901260a05d6c3000726bc8a025534acd5704d1baa56ed00c000b4aa18cc5b6b8ed8dd8170a801280054403ae7001, 0x30d6f6a75480d0069512f5b62b7c065b400203d022f43debc56293a04c0000980cb6800407d485d2b90b520402ebd4132f43debc56293a02e00151812b624e178aa03de098000015c803c0980cb695217496a408039515ce, 0x5a660813000018b940996aa1c05c0000c5f2a897a801026ab00a5b457776ea2ac953e9157e2ca2500500000e027520060170d16f4c301aa9ca6d512f5b62b481316aa1d42c0a00c000050649045f6ae90b01400003809817, 0x592b309d82b0000317caa201c04d7a814562b480b5b12716d2a72cca8ab601330d4e0c3017982028002ec98404c000062f9544bd40080e02942c6e81704cb7d6addba8aa7c952c905a9140a00004c8597e2d4308098002fb, 0x5e1488092156040ac0029b55f51418000018be55100e5a40580bd0b0276d00082b61ab2818543a8aae94f9280560000980c5f2a88072d202d6d186aca4e04f5862cc05e608180000260317caa201cb480b5b45629141330c, 0x5a00ad228c961aae470a165741180000ca9b6c5878430000ac0a00c5f2a8972801027516a729fa9a4a987acc02d6c4b50175e142c16d22196f841c800018be5512e500203809ab15a4058b5017a160ac182d8a8b5394fdb1, 0x4c062f9544ab2da03005605007039a3210ea729c08c1f5860c93041a54c82b00003187acc2701180002b0280317caa201c04c180395aab42da017a1746421a9c08cc303eb0f5984e018000018be551030072b540bd0b, 0x5f2a880701404142c0bacd02c10d87a9c18e050000300280317caa201c04d565b40571b821846a9ca701354561ab295d839618b2410020000324c10695320e400013018be5512acb6800415abba8aa7c16a45618b249d02b, 0x26be5510165585a974d4d5d810d7730238408000001028031728135f2a880b2ac2d4ba6a6aecb68b3187843584b900901d5dcbbcf78170000040a2c25c80317caa2a1605d6681661e0fea6afdbb64a96482d48c0580000c, 0x41464232460fac3000800018be40bd4ea8a0394e001028b0972013544059565b405ab498001248cc3010000002050062e5026be5510165585a974ae401d53421aec02eac41026f606bbce20170000380bab1002050062e5, 0x280000080c5eb6daa754d604859818145ccb100e81400000406302b6d53827a16384bb94e8b3a3348893297028000062cd026000062f501c000008190180000980e0020317caa2028b91610165596d016817a9ca72a2abb, 0x596054002165ccc38e10a55c4a743484fa9c05c0000c002c090b3035eb6daa754d09e0509381653ab98e101400021c27d5a24f7749ea9d168a780b0000180040a2f5b6d53aa6d48604b35662c4b684f8e12975dc38ea4ab8, 0x608054c054da9ca72a28c75feae8660140000300a30460485981af5a90b340b8155895289381627b5394e5451c4bfd4b11d0d60540000c6040500bb0442cc0d66af5384bbaa48155382cc712ba02a0010b04f02ca740a926, 0x142e870b35dab1286d131640768c2b65535308b2e353e05c0b800a7d41412017000004062b15eb52180de3a9cb3415303a86aeaeed0b5894385981600003000acd5eb6dcc054d5b353af18150000317ad48604b350b014, 0x42ab6182286562bd6a4301bc6b3415017a864140cabb52f42c9f50e5862c95aaa822805c000011c632d5aae33047017101900003000a15608a197ad4859a05d5d8e356d530d7ab5022a7c9f01959405c00540a074f80e019, 0xa95439772cc58942cb681102e7049529f022000063045774880b80001800566db450c855822bb27c38d4fab50220440000c6040500aaf559a0aaa42b102c85582017b68b0d6616a03abb9779c002c00006001028c080a816, 0x22b300a54eaae0580bd441c006580a150a04a55ca9e1640800a000032070e18200000317801c00003182019000004065e302e00000db602c00042d4a276b254a8e0ab8ac40a0000020317aacd6055200a01560378c0b549, 0x14ab7d6498248abfd6501738b5394fdb022c3795702d0000318182b0015200a02a42c091662e62527114f051a9c05828019028002a454da9d55c0b8c75fcae465024000046a4014a9b53aab8161c031c0cab942a050002c3, 0x9935a9d4b1b3d61188dcf7840124004ee1ac1180000c00204551301a90c257081a072b681fdb627c38d4b84300003185adc3040fc005b45b3528b5ac407200006011b656fd622ee3840c0000110569bc0ca70586b318754a, 0x2dab14b80b2a1b44cf011a3535f99956083d12ddb56a75216800001b6d5387108703aa596593c03a00006001022a8818301a90c241fdb603438d4dbfe5f46bd6db7952e498c154e086b856216d58a5c05950da267808d3fc, 0x302ac56caf70d0c2c0e849000ab967ad7a865642d00000203018043022a8980d48612be80d03fb6c38d4da973046bc932db55cb5ea18490b4bb0309c158a1240000c0036d95101a1c6a6dff1af5b6075bca9724d53aa42e1, 0xa9ca6d4babe5ee21c8b0e252c1240000c06010c08aa2603521708495b416839ad9a945ad6204900003000d485c2a880d0682d4c2edb0e3536a5c9311658ab19271ef5d81cc0000c022a8818301a90c2570afa0341242d1b0, 0xbdd679810f20002786a5f40c042873000a66d806a060be84284900003008aa20340c180afaa90c2424a8642b6f466a45a9ca6d4babe61421c7129a52c458180000180455103060352184afa03412580068b7a33522ad7, 0x5f0b40c10ce000058422f85a0a64c10a9000206a701610827d4ca950f22957c5455fe9181830e4e02040000cb9e27c0001609c1a57c08400012439a950f21fc08830b3860ea18810009c1378a50fac3aa687f0000318587d, 0x5b21f43410a0000316d0f1000031770dd000204828c842d6cd7b8111bc2a40008142c85454d4e09237580246a9a60c775431020000630a1dc00040a15153538248ce0e6a5492a163049154dad858260c5b83053e4e86e800, 0x600446edbf5c4a880d11a3064756cd435864e08d0001645a95992235e4e00000c5b8488005482381f48e800b7a334c129b238000180111bb6fd712a21e2428b52d9301528b587d5400bc3521553a2948d000034b0ee2d48, 0x24c4680008120a3208d2155ee37808830b9c60c8d00010241082abe19c8580b11a52e4f88d0000024f89f000190bdc0f8de234000088ddb7eb895101a0604680b146a9ca6d4b86a53a4500fa9957c3280f80000238ca3000, 0x32a001670f1022a8aa755713e5410a84e382bfee82995c81ad570b652ced15013d2b8001670301e2045512f85a00bca394d5b2600a8000018c24a68000191b8a3800234204821051908557b8de0223c6e7557a941cd5529d, 0x5455217f8a9000204641052082a558abe42a4697b8b438237960811060a88c1aff0b403c9e081000b38180f1022a88ae54d32a5343ea460d40bd4ca1538232864aff0b4ac40789f2d6a6d7991610eb054b0b40b4000062e1, 0x60159ada3605700054e2d8b92a196daa0a807111527a5717fac13804f40006b196a795f0b409ca54ae000022a880d54801e534c191d5a550c0b13c52d5384391a00005aa729fa9a4f89e14d594918640005ee3780894d, 0xb6773aa41803823207892227a6a400011544068d796c2343217201c3045357b54da9c4f55729a3801ad758b22706a49e8002d8468642e4304536a6af635e045512d95ae570b6d50380854712a057d758659a9000030ae15c, 0x60e9415aa2602068e49d2930c6e6eb2dafc819f91e33d6e74d6a0000113a46d693d6002bd875b4d5fd04b3c94078c000013a4748004e64a874800001392724004e61a27240009f5c8a6cc21b8000414408de022534182e2, 0x56a898081aae88010420623624596bb883280a33c272ca820000d82655eeb90759c359271202be101ab55ff44e80800574544c040d403408ee196bf23c75f98dc5c177601040008cf5a4b2c07408002ba016a9c85567bb4, 0x4624c905569be0efc842470015c86c56979a2ee255f0afd795d65e8468001f910b1228b400016a9ca880d2062362466eb2d3a4ee20ca2b1b04c901560628f36bf0bb89480800467ad25960222b00005aa721559eed0183a5, 0x59e61580d4832a4f88b2c6a274354f0ed02d539da03074a8210122d65aee24c25245680800572af64c86c29eb66a898081a771066b15247e48d2b03d50ea159d324749b5a913a520017fcd0572af68250540e49a002b928b, 0x40e8202d9e615c9565f2097613046d85b0009a899c52a12fe6535814aa0010429e8e365099a527b0f502dd8194c16c0051762a9480058841e47e38bd44d56048640b9214490400049761903c71b1081c002150576cd515ce, 0x2b8b336a7324ccd025b81811ca11bd666a8c002a108e11c0000c88096c00255b0695c0052fa62954000010e825c005420e81d00029e02d5390aacf7680c1d282b544c040d22b392749e6cdda495823920612e15a2757e, 0x4568d11a00042a0addc2cf7680c1d2aa26020682dd725475a4b2bcd3922ed1a5f051719518c1092b44954800af64c86c29e54406ab03d512e1592bbc2a555f951aa3000a8ec411f7a8a8c002a37a84cc86c7537b86a062a3, 0x32a03c9f11658d43689a34af6aad579d29ba42dbfd7eb4d5fcdeb3c8ef696582ab0015cabd9321b061007c0344e42cbddff49b019d1de5afd85e25460bbc69ec2aaf0015c86c1c917712af857e415795d65e8556001e69c9, 0x8d95e1578008d0f30992af0013753c08b6baaac0028897eaa40031bafc7adce9ad35a0010a82b544c06a419501e4f96791658c78289d0d53ced0183a5034ee15491b46958155a2b8e4724e90569bb13885d7e6fe8d000548, 0x59e4596350da26cb48daa2034aace48bb8cf7cec7d692cb0a1350da97ce1d07ad30000aea419501e4f96791658d43689b2d236a780b2a20346b485cdd3a519eb48adad859554b1c5571dd36c282cf5b557aab000abcefbcf, 0xadaabd770005dd0b2ffaee000e30740da7330b30caee0015b86d35f5aa000020024cc00800572af64c80b54e74a7245ddf35a9581df8970ea158020024ccb500056c3be59626da08589aa3a8aec4eb500002ba906540793e, 0x168704079b802ce949f54e536458c20ed53cb197600da1b44cf016b4048d19691b5a63609957bae4b52d58970ea95e950020acb55771d29ba42d8dd7e3c769abfa094246f6844aa8ef5925858b7c8998a525101a00177167, 0xb84410000815f006583db2b396f1502c03842a4001052080355f216b66044158de01a00082105102854549a9056b3ed9dce7686141800d5804989daaa01a00082a153520aed9aa21022a6e72cf30ac06a4195060069da104, 0xd9382fa02aa8aa1a6f15285406881382b900e2f314a7bcb5a9524413841a9f53c4596b986230b24418004de9c05483638270979836000412a426f4e02a50a881580ba89392614a1fd502e4596a601b0cc5fe0d80000c, 0x6c85415aa2034b3d7b80d102b009308314a1f5725485d42e54b84e5326c0d7dce5be3309dacb22a000008831060007193ab6ca5c4180001a20537a701528541b5435f4055510835802943f87da9d520275d0532a608a836, 0x2a000062ef352000a30e10340ad510e100005aa704f10abe80ad4d352a887701a0ba5195f015000032e61a90000d806a155ee0ad67aa2034454e09a902c20ea7295b38215da11500085406ae414a32cc2295536138d4800, 0x341b01522abe16804d52a06551216380c1d5f2e310a332a7301b7a0340000d14a70092ae353c32c2686b52ea648a04d000bdd679843700008a83601a0580aa9952a20c9d01a53ea5d5116c3dc3840701335285aa4ad8, 0x16e384072e3a9a32d4300d00020406ac022a0d97c2d00322955121624ac1c9d8151966115f04d198c0562548404654b5815000032e3a020000316d84d000b04775cb530a805c0150004541b0155f0b40dc1c001ab8c6580d, 0x5fe85454800a9c05808db3aae1689113d1c20004080d5c40c00881542c7010a8365c6af8660360002040694d061536a70165c47010aae35f032c1b0005eeb3c66185b9c0540008106c0356001502c20c9d54e034a7d4baa2, 0xa9031d7f95c42c8556c05a27a454000114df534125571c20b400011a9005015a6f4e00a816d4d04955c708140002a4070130220653821557542c63d0e5cc2cc708001020340894d060b8951548a9b5380b0361c2388660a9, 0x23a124000a924abfd575482081f583ad214a6c1600ca0924e80029909c126a70490008590ab0724a0008aa7024b5217fa1642ac1c8a800152410cab075a4705798b6b904940001a22a410a687d0b4470672ff42a454000a9, 0x1fb3b1b8a78468002aa1017c6fbc4b585bbd275f691f458002c0d54074fbdb65962b80028622c274001228a5580454002a20920c1382fa24a4117fd48092001511152749c1710dd1956fc24af819c0bc2480003485424aff, 0x142995d69f2286b524687250d580b2aef0001b0bd85646e9996a0009bb672a715cb708b0861518088d2001f25a6000509f250c5948623c3e400133344520a180051668c9980010112d3a5399f2763276d49f2001615d6a73, 0x55ced2ce5b25407088ab0e30ab7edf81c209521232ea287374c89a81224e95101ab425baa72f809ca749ca9e35e2e41a1985a64270e4038b900177d813a08f16a4e9b0a9cd698005c8b50394d189c50d6a000350ab8c286c, 0x6180026ea0c07562ed5b974ff659f2365ae2bec003617cd65978000b024325ead4000a1cb91720009c05492555ced2ce5b25407088ab0e30ab7c8254848cbaadf81c54406ad09439ba645699c9620c6c84ad30002a538125, 0x62ac300027b8b6c54005f3c00c318600061946eb4152704d7c7f30c000d8dc08b1378f3d86000b396c9501c2a9c1394e998636644b9524800b517830c5f6e8e5a8d85a80018d9915e0bedd1cbdb2c3607f1a7bd76165f5ec]
private def sub_c_0_4 : List Nat := [0xa90ba83b1db618f36079a82f6bc1b81a7ae34498eb810bf598de3de0ec002b11dbb184d4c5da387276c00562b0d7b0c3c363b6002b140396a362d5872b0b618c39db86c1d83b000350645863290017cd8656672ee06b8571, 0x55ced2ce54eb64a80e11155f0139871855be6bd4caa20356fc0e104a90919750b953a4e41a1982138716a2f2ac577e00076b02430994070ec002a704e53aed0825485d4ca41a1980ec76c3b0005e0beced8002dca79da104, 0xacd0357d8005e0beeb8d657d1388632846d0bc0003656c69fc7ace25f6003102f0ae2d94ed8455e0000a9554af15a1f22310ad5e5ea9df5e00006d56e6ca76d3f8459c43d5b1ba7ad0b500051662476c000e10929c054925, 0x9cc38c2adf35ea66df81c2dca749ca9e5440688254848cba85c8340ecc4196af2350246b15df800b51785665f61283b0001eb38ab2a7f9c138c250fe7496041d554094001ca3a7094128002841eada07a800af15a28dd6d, 0x39229996909c38812bdb0c80158a9213a5e4646d32ef4121d800204ae44c81a04e806644b944a5168c47abe677e740f2dee4aa8a00530c00143112228001431140f500038424ad34e02a492aae769672a75b25407088aaf8, 0xe415986599274c4ab13290009f1103120015a6c0b31784159860000021197780021387201ad300038424a70152495573b4b3953ad92a03844557c04e61c6156f9af5336fc0e16e53a4e54f104a909197519854406969876, 0x9d604e833d674002861762ec00054aae2dd521232ea1720d0274035decc8a1891274ceac09d067acc80036c7df6599e80081e5ec861b67df850d3ddeb0ace80045c53d5d194db881e4051b599274c4ab1332000a7ac0bd5, 0x9cc38c2adf35ea66df81c2dca749ca9e209521232ea330a880d1c914cb4d9917636c8d9a1b44b035a594b315a6002025b868800177af2895589893430002e41a0a955d684a1b3ab71010bd90c36cfbf0a1a7bbd614db000, 0x50c258db000152ab8b729e6525d84314336d374d4086000ca4bb08646ce02020d810c001e6a9e415604433d56637fd860722ed09dbfaef10c001bfc035deca400076910385dc0494e02a492aae769672a75b25407088aaf8, 0x5de5458b3710c422dc8d85bbc1880029eb02c31eaa86001521232ea1722a557185a9c0d0275a1287374d433a7476587e8fe928c48db5ff218e0b0a5e5b53779d89b6001374db151468c59b8a861166d80054e67b852ef585, 0x12c1cad6286410759069a08661880058b82c9fcd44e050c001e6a9e81f7a4861a06e0f5598b50a121cac6615bd92f8db00079aa7aa42465d42a4db23650ce0031596ac1250d4312a481880023679ae02cb0d81fa995e1494, 0xa90baaa704e53a0d01d08641b3a8db586341632c2b5010c002b14ea8676183958536c002c5a8672e9feb2d966f0218003cd152ab8b729e35eed08254848cba8c2998a9c2183113a2ec246b137f28777d779b6b02f5598856, 0x5336fc0e16e53a4e54f2a2034412a42465d42e41a1980ecee2442d379a18884e1c6febcab15df10d03cbddff218dc2b8d1263ae05c805f08b598de0fe7bcde0d385f000662c08866925ecd05acc2a75843000b0358848904, 0xa864db00523856f8e1000031da8e10014fa830290520017f2ff48a218000110569c137817bc2bf92287600004415a6fa9d55c0b85f5fcbfd2286200038424a70152495573b4b3953ad92a03844557c04e61c6156f9af, 0x9eb596f96d05a0017f2d630413c0029f52e69c5adb005a00008d480569bd3802a05ab99870a50c41d8e104f53a0ac005480220ad37a7005ac38310a55cc0a80c8140ec2189529f52e385601a716b6c03b0002da5b16f9a7, 0x5b5380b8505fc13d6b29e48ab7c940762da188168000191983b0003880650a8110a2a789402d0c4088fc2e35be91427aea02e7154f82d0000041102200140e9f8220440016029d48a1a575a9f52e7145c81a0c400016817, 0x57205c000190c408028a9e0ec08000129250b2c3b0000229c171a1548abf80b92aa9ca7d4b8850a271465a9e5d4a685adb052a44c2880004071176d0da27460100000a2142a70620000ac0ca15048052da548054b99871c4, 0x56aa7c158193862dd5b1b02dcb600c80002e05aa754d0540440a13e52e37c42a95276b11659464de0aeda1a95c752465ab156c2cea62b9032000158140235200ca150480b53802060205c9529f386714d4aeda92ac4700b3, 0xa1047c99c910560001181a0480000caa20460000701302e064000110296d01581702c4faa7297a9a37ca301942cae685d0ea92ae059ae65882141029502e0000082004000281d3f04608000014b680440b81627ca5c6f946, 0x4d437c28c9b1b16205716670c3840005116b14c5b9bdbcb2446f8008a726cdec7671503acf8b7001620b348f8145ec5a80041282ac0d69923856c42318a726e49c7671567c28800aa386a84d08b1047de382d0016a2a3509, 0xae2822422868583f8e4b8c41000012512ae29aa4242c720725430001c3544b41a0a25426841291bf0a0db208000004db1b6001399279b6001544b41a0a255c684d081b15ec28c9b70f62109491252002a89683414268426d, 0xad0d0c005512d186a89571a13420f3b328c26f112a33466000df0b1712cc800551c35426844844d44cde39e63cf1b18e800208de5692fa5a6c300000cb9ab4c00024244058a329b56a0027318d31a000120e1aa25a0d0512, 0x2620001231d28c0594bd512d186a84d08466d16b95781bef283f26e462d1199b5d99e4c4988000029b9370000021f83f000a841f83f000aa25a30d512a13422361e6379185a1b4468a00112a299c4d10004554db51a06bca, 0x5ac9c09283f00008c3e9045b2535381255fd7f16b2c0aa08cc00023048654822b5aa25a0d0509a10058a32d34dec32a7297602be8a68f10864f04391c228a79801c35d85b562d0da26c7498a6d1be1464d8d8b102b8b3386, 0x53054000023058bf96b04f306c05871374e04f40003059c044825b2b396fea454e1bab30b613126e000009372620001192542a859382f82a0c041613d5c40b00053ea0c0b0160000466355a9045b23b426ad72628cc1f8f1, 0x624390aa56668d7f5a51296a17dda6b4c5205500051769ad340000c87ad400048463b338d434a0009edb2346001370bb9770007ea0052468a001232455f01d83129e4dc002a42f9b6cbe1722163861417f29e250b2c6554d, 0x5d6b049c8762a8d1899bf12372870be29462550000190480b470d512d06830d512a13420948df2ee36c3f4a1236c59e25a168c00104a128165dc00019046a6aa42feb9c134709a0a255c5a22254504e8bbd8b9c4246b1284, 0xa1342242133694f1ca59e7794d300000c886d280051268cd1800228ae231ad00f5742d18003469137b1a28000460641fd4831aad416d51a1342026ad727b7056c81cb656710b2a0a9cbf96b04f388338b61504dcd14310dd, 0xc34550c58ed3226bec65ceb82b666ed241e2b5ac31870396cace40042c5b95054e5fe6a4e11723089c17c30e33013863a4653aba89c9437b5871a2a28274d1b05cea6984a60534d4165500000c874d34000e1aa25a30d512, 0x32ad307ab5900003242b4c0009f0adb45000fb70bd15236038098142e400284e1aaa342099bc72cd6524202d1c25a0d0512ae2e190558181ad7eb315400008c0c83f2a805aa759cb960fc000230320fea418d56a0b6a89a0, 0xa104cde3e273ce79a4220807f2231282d1c344ab89c936d155188c62a8361acc0baccd8ca9172798d14cab4c1ead8400508a1386aa893378e79e42455462682ca6273cc8201fc88c4a0b470968a2482ac0c0d2e5599e6345, 0x1c344ab8b861b03fa05d666ca549b18a6587454493f16c88a1b280003365016d09c355468413378e598d03861b16590403f6c2c75a2995c4e79a440e12e45d9144186c846efbd546ca0000647d6c8000121a0b294270d551, 0xc3542684484b284cde39e63cf89db0b1d68ad9504d816b35edb3ca17e246dac80032a386a8e1aa108a1b33641eb7dde5554296d9c0000c904d98000244100fdb0b1d68a656a41a0b294270d551a104cde3e272cc79a4402d, 0x3ccdc4000240335a6c0d512d142284b5925237c3f0dba24680709774100fe4402dc355c65091b6c2fc6aa3168397dd77ccf462f28f3b326ca7f705b610000323d365000066a8e1a36a46d99b610000650403f9100b6a89a0, 0xb82d16a516b3211a11e2c45407982c45107e002a027c2d6448ad99079c640000246c35a6c0a0a6b24a50403f910386a8968a255c684995a908a1b8df71248f1618a6b576587f451712798f3d666ced8ebc36100182db2365, 0x798725a2c286b20028180900c02003d0621e55d1ca3d78e8200012905b544d061aa134205ac0a78e434c680005b544d061aa13421ac92907e2d6053c721a0fc00019aa25a2845096b24a46f9b64100fe4418d1c3606b4b61, 0x8c1f82da13422954ae4af2b2c13610000641261aa115450418dad342494c51462f2858a0a1c25a0d05126b2ee244428704725ac8000495c6a8968a2586a8420831b5a6849298a28c5e5332379659e3b73b02384d035f, 0x6f0002730e71ce00012509a11285d857e6ea002995396e4002861d53aa002575346ce0012ad306c20000cd71aa25a28961aa10820c6d69a124a628a31794cc9e3b7321b604d00e12eed35a813f6c21099c338000a8421042, 0x8a28c5e5332379659e3b73b026807097705ad659c5f7124d84f033558610a3c37864ebbebf44f9426d59c000032091b38b131b5a6c0d512d1422849291be36e891a01c25dc1f82dae23add0d3a3aadc998d372374d5ba8e7, 0x2c000070d512d144ab8c0d71367dac800046090c6d69415448d00e12525dc1f82daa386a84d0841114518d96794ce0cad489592ce57365bee249619d78e3581778a664ece0000240335c6a8968a2586a8420831b5a684929, 0x966dfc0000c9acde000023048064c6a0a6b35999c16615c79ab4d81aa25a28450925237c6dd12340384bb83f05b868211fd66b285babb0bee8a2562ef32b2ba1834d2c0424cdb33b83528b599c7b6a81eb08d6b200286160, 0x318d6a763a6000e5c0e14373c00000b9572e0027726272a002731c738e001c6b3571ee4400224adee3c0050300c02003d06a18560ab23947a891f8a24000a842f38d000655bf8923c0b0dbf80004782e84d08014de302a31, 0x722dc4493a6586298e4c686e20001182403342016d1234038494977a120fccad48958ce0571e73cc636b4d81aa25a06f8dbc355c52a89258671d1e560485685c6b277616587f0ff236e41b7488838ad5d0bca1eb33dcf4dd, 0xa90dc5b200a36b815e24b31eadc4005f7124dc5619e06e200012359c16ce0b30ae31a82aa8968a11424948df1b7448d00e12ee0fc16ca16eaec177c306fe5d9a6df7124dc5619e072200012195a90ce0f318dad3604948e1, 0x6d5604c68000320901f8e1aa25a0d061aa25426841291be5dc6d98d415606b4b383ce2b9ace0b72246db89956fe6d598bc4bef5f9bc36e463071e512900006411b91236d659c1e631b5a5055123403849497707f5470d508, 0xafcd11c214d2f2425ac98d00006411ab532b70494d512d0319a22861da1356ba6f466d640001931a46e84e1aaa34209493378e79eca48405b8a62ab751b6ce000024a1386aa8d082524cde3966b280b4d03f1afcdb87eb86, 0x29a4a6a896818ca1882301a1386a8413378e59aca02d340ad5accc69ba67db8bb2708e4c8d8fd6dcd640001956a411598ed35f739692b2670dc40000cbb4ce0000190494270d551a104a499bc72cd6501698d236ce118e17, 0x2ea4883ed242e6d64000192524cc16d51a1342118954c2efc48d9540000901198d32a4a41f82d1c3544b41a0a25426840c650cd664434563a725bf954958360bb954000005bfb7f0013992537f00008c1201931ad117f0a9, 0x654c69541c2248f02c31c20001181920863580995a1386aa8d082524cde39e79080fc168e12d068289571c52f2a2ab439595a17dd7b6ff2ce1431dc0b44d1c345014b0e462b5085451ac9dbb9d7045ecc6a48384002d3, 0x5860b40000c31a634004844d5208051e031a0001f8e14503d4051540000641fa312524cc16d51a134230bbf12360b4000231c352284e1aaa34209493378e79c1f82dc52f2a565686ff2cd8ee0538eb0e8a8927e20291403f, 0xaf75ca49b430008c6d00c62a8c740002da13420dec7671482af2c8f9235ecaa000b104a49480015c598709290000b684d08922e206d8e10014528ad5407e00284d08c355449493378e798f38e1a900fc16a281ea550c6892, 0xa10824debc73ce2d6bdd728aa55000228a1342118da018c3d690ba82a8f1ec41e715c59870a0991f5eeb934c1c200016d09a10e99e39bdaf51d8c6b8a37cea0001e63ce635d3000723481c8800c16e45c88009cb479c8800, 0xadd7fdb2df766ac518fb8d212e4409a5b54589690cb3c0aecc005512d0ec4005f7a91608caa5736b4a9c2b4d2c0eb80001454406977da19a4b0ebf3aa0005f70cdff81562107de58a7876b64517500000701302805000509, 0x9a582abbcb3c4aed59096373c2466ed6b76eefa7e4ec334a152ea7384938a7ed8c4aca4e2121102258c004e64f4ef800576ad75d67e3b7001508463b5001421353b1c329b504c0cb1142629d7a477659055a09275cab4d81, 0xa71682ffe199275cacfba88a3606cb3d4754da98a0e8beeeb961d0d32ad9634ba739229a3456e2c6ee5e7000a109a9d8e194da82606588a1314e3b57a41568249a0fad3606b717da374e2d0bb3c174aabb38d45095d9ab36, 0x7545d9c2bda001796d05888a66f649d72751606b611f669146cb3b1c337fef7bd4ac14540a2a27a006977b2763e29884ac34b7521ec1957b20013e1c87b00015083d7a00000a2a203447ef2a0fb1114e4d8b7ad86f6bd476, 0x72278070df705a551ed57b4da36def58815c599c43da00009284d0878f5b2bd451b2cf75938a63931a1ef000048bbed0c717ba0000c892a90b0db0b67450e44f00e12a97dc16d09a11246c45e579cf1c5b91b8ed865eca5b, 0xb4fe731ea3bc98d27c687d20000c8248ed5b3028925877def2d68403009d83e6b43581f38009cc729f300012552161b616ce8a1c89e01c20b684d08a42f69d362978f5ea3b18da706f858b8a7c200049548586d85b3a28, 0x7c1658bdd6670ef68000236c2d9c49508a908a161b913c0385f0e057ce551ed62596700ab40e10000b684d089089aaca6297cef1ec41e72cd155c40db7ce00011e05124b0df3c93966fb9f33e7000005f4bee00141403808, 0x6297061410956a035f08ed5a63c426afa4e00d8000135444116c81a2441f5f08ed19ab596bab301a03400036102034a6830a9b5380b21642ac1d5f0e201a0007a070122f8400512ae34268420abcb5a0df4917955eebd48f, 0x5b426843da6860da28befb2cf80a914b6280d800538162e29f78000495babd56c124654f02c3afcd85b3df7a2542684451b2c0d993881392f62340360000326d0810000900ca6daf75f8ca904b2c5ed8fb27a345e4759c9, 0xa3767d8d3e01000d80000110020000542100200002a113a274000240335f8ca904a25426bda6d8a3658bdb2763e3ace49798511a2e0b4556a035f08ed5a63c426afa4e0f6800024c0b1dabd56c252248ca9e058689abf5f7, 0x73e3fc004ee45427400024032248709953c0b0ebf509a100d9049bd78f620570b51b04c9d636a2360d8000921c2654f02c344cd85b3df705b4268412978f5b2bd47663a0d9ed081922f6290de579c909c8bef16f24eb789d, 0x140e9f009a0a0228353b2205fcb48b018af29150000480daca26a908248709953c0b0ebf5f705b44a84d08412848dee2978f6804ed883ce59a06d687c58947fb6e1fa3a9938ff000064123616ce9548dbac7083f47f909, 0x64f4d4759fea6ee7e99036000005f13e20015083bbe20014169f00900b4fc04007a0c5fcb4a634c924e2a23d7b0000120ff06d652420921c2654f02c3afd7dc16d08b1079cb33881fa36e3b22a64f156070ea13b5a1f131a, 0x3788c5e55386643fc00548ad95e9ed0ff0004349991fad2596050e1000064123616ce24afb82da25426840e132a78161d7e44c0da4226ab283fd8d3c7ad95ea3b36e236dd5c2a0fbca42606dffc32f6205d81476cd2cb3e2, 0x450e447ad21698fc000209a25426bda6d2ef23cbdbda0000da0e10d26647c495f705b426841299235ed368db1c31447fa312f6b0e0520a7def29eed7a635659938ff000090e48a68d0c68000ffa915ee89571a13421ed451, 0xb284cd8bbe21ff5f961cac3c1685134557e0f980056c7cd58113000032c51d611b1fe002d454605b42207493b40274003616ce24a84d0806c47c99b738383fd049bd7b514cf31e716af2ab93f03c0b0d1309d7c00d800195, 0xafcfd40000800b419e2bf1460fd8005e5b1114cdec932a6656a44b3598fd09d4d27ea00000bf47e80027725c7e80028695359054c00036ae4275f35e57cc0001182406d5c84e9be414362d45462a2d85b3892bef42684491, 0x46f981b5a8a8cd85b3892bee0b684d08b117944ec841bef3a29bd92371d9d5385212ad5fa8912f042cb12c27cc0000d3d9b1114eb65e5b406f649d728a3659d458123eec70cdff69a96c496257eafcaaa314285685fb2c3, 0x266fb44ebf74625ed051be402c622ab873c55e8211b56cc78800023048d85b3892bef426840362a351ad43e6923212ca13313a828df3f762e3fdf157e5872b0f05a144d155f80360000b684d9615a3f5e2b882ccfdc00019, 0x4120dafbd09a10f6a29cd215c2d5778d82643fdfe000032090f10361257de84d0894246df893321a4a648d7b1c3146cb17b81560598b1436b684caac3a90f980001906d7de89571a13420a8d46b50a2650c9123721135594, 0xae28eecb323c336523b0367e224816b9664e42475b1a73eb0dff478a5aff0004e64f94b93b3fe000955fe3fc001496943fc00047ec4509a116a0debc77cc0000c836a13420f13e67f84cf14bf146246f0b9e2000091f31bd, 0xbfef9abd3d88176059a3e2a6a7fab8a3bb2cc8f0cd948ec0d9f889205b5223c195a6e7829939f213715a4dc133aff0000246c2d9cf158823f7de84d0878f5b107d124d57964240dbfef9abd3d88176059a3e2a6a7f9fe52b, 0x7ba65536bb316eecc0002d3c4f9af2d09b1047e843c78ecfbebd56c41ed85b3892bef44a4226a81b682ffbd88176059a3e2a6a7f9fe2c37ce635f3800048065fe3b26c2d9cf158823f7de84d0878f5b107d124d57964240d, 0x7f8001d9d4832a782891e2b10f9e8491fa10f1eb63e6bcac75a1c512f77deb8d966471e016c767df5e81b0924db5ba69493af0fd1f03de001448f120fbcb621f3d0923f421e3d6c7ccc75a1c51c3ad85b3892beeb0cf03de, 0x64123de767520ca9e03c5621f3d0923f421e3d6c7cd7958eb438a25eecb476af40d9f891b1257dc16d125dec9dc28eb392425fe4288d0ad66e95d98c6440780d09aacc9e0a458c29000548212e5c9107d13e42c66a97, 0x78e46eb657a7cec75a1c51b2c5ef0ed81766f78524067196ad93bb8910ec9d3ab5b3f0365ce1982505e6319f9ba2900001956b520cadc101a3b58604d82e0001217bb2d0c18faef82400012019a90654e4d6a8d12251c406, 0xc2af42cb41269ac50848a40000641202305b426845f7124d85b38363c5622f2be61495184ed7290837de745363b34b0c91b8ecbbdfa385212fd52d891c4aff259836000064121e27cc47ef2a0fb100dafbd12ae3426843f1, 0x14d581e78b73c4000b28adad26f2220b70005441fda8a8d4268412992314d8ede56862dc523d9754290005a8a8c54684d0814882af2c91b284cc7fbf71480000cda8a8c5441b509a102764212992314c5b91fad97ff0cb34, 0x72000011824b280b689571710e1a110eabfeea9c80c6720000b290ca125ec99bc52cd6524261534142314b881b71da2abaa000064125a81484cca8d94908276f2bf737c8281f90f5135c684d08aa846e50bac6bf5f961da1, 0x266fdc7fbb25dec5df11be07f51816d09a1128604d7e720b0e562268ab6806334468ca197f104152c05b8a26000092a3509a116a2f2c91b284cca8bf762ef893548437c82a8957121266eaa4887218654342c18c725d538c, 0x587522bf1959426d4520000327885248413a5451311b7b2cc5c84882cad24f10000336a2f2951a8d42684491b284cdfbc844140d816d71236806aa00a2847f5d9c417b200006446766000120232a2292ca48413a82af2da8, 0x5b2e40002a1a1950283d41098814922989bca8053a05000d8dd3bb844c0000cda8a8c5441b512ae34268420abca8064880ab284ccfea287eee1cb917b3c400012019b5054684d0807e29242594266275055e57ee3fcf15a1, 0xa8c5441b02dae34268411b36a656a41e213b5ca4259f1be4a648c5363af3907d6caf51da8a226798d9502e0ba54c06e5d7671a8a12ba3ea9cc6669131aeebbe59cfc76ac85c82b52c4244cd25d5a481400023a90c04cd980, 0x1bf14d8ecb3bff86712bbe69b3b305a73aec8f9dbd8c9f866942a5d9fab4949a11884f780054840a0aed45462a20b684d08812e147ec76906daa8aac373c245f92cc275286c45e58a6276423d90000641202314843d44da8, 0x266da9fb964000ad544da8a8c5441b512a13422b94841be4a629dffc335b2bd34d79982cae8a771b5ada4348001459a434800008c0cab5a90816d454606c0b684d08a9b5380b01c2c42466e93a94323ac45e513b5ca423f4, 0xc3aa804eb43ad3212cf8df6cb14de7226a7182de8211af5451c6b3f79f5ac53b3b2c80028b33b6760028bb3f67e0001181956b522d45462a3426843de6036cad9d9c598b12a7514a2a4c588162123374b234813b79648d94, 0x9011819a90816d454605b420b22efb4323a04ac32ecad5ef301b38ceea70912625889880054350026124530a805633b0000650282b21ea26d45462a20da89571a13421ec9642125d9c84a17db6cad9d9cb1083ef2a31, 0xb7f72ea701640a0aed4151a254268419f2c41c16cae41e2b58bc0a9942fb559de54625ec7689d6870a309a569c4d20000fd906da99f80003208c98dbfb975380b548602816d454605b422474092ec4e95a8912f058972164, 0x6411824a904c686ac3a29454b22ef6203aedfb0140a0aed45462a20da89571a13421a4091275285f6de5463658bd89d686e72423f41bf5d91f4fc334975693480000641202356b52098d0d5874528a9645dec40e48eb, 0x738d2048d6233e58838397bc4b65798f14e03b8269857b2002bb3f4ad73f0cd25d5a4d200053b00c024811020000aed4151a1365856bc5c2a2b9fb9640000910282bb51518a882da904c686ac3a2a59177b3f70a581a4131, 0xa255c684d0867eda85759420524629b1d79c83ef2d6ca28e25a1bc57b37ff0cbae602f6400024046bbd880eb2a351815b3f262654b02b520843d44da806c0b689571a13421b50aeb2840a48c5341f796bd38913afbde7dff, 0xc32eb9d700004859015da8a8c54684d085875f9b5594922f39e70002c0ad686d1558654c4890b2c48bd612c2001455f91532a60001213132b435ecd15586ff048bf22a6f640002403208d77931208590158a4b51518a882d, 0x1d6eb980bde1225e9175ce5a4ba99c161564584004dc2c25840002356a410cf9785b21f569bde0000900c93132a816a3508b50f66472c22c80ac5215105b44ab8d09afccfdb50aeb2840a48c5363a83ef2d6c712d0de2dff, 0xa10da8575947a914eb616100009015da8a8c54416d09a1081498995a1a58604aef70b1d99fd152a6b0c48b970fa8be50d88bcb14c4ec84262000120230324c4cad0d208814b2289b51518a8d71a10581ecc8e584f3a8a35f, 0x2a34256111b6d4f0c572c20004c6d402da1342250b85b111da30ac2000066d454605a5848db85906816c41667088140001905b6a0b091b70b1da2e164057518a8d09a10f162997b908e0c4ea0a40a00098964057518a8d09, 0xa8d6a102aef81246d6157e7644c6845883ce2b8b31297112123b09d8aa78ad00c6688410caa865fcc0454b7168b22196ac20000900c9310576a2a302da13421612ef91d1426911b8ed652433c3711621610000324c4b202b, 0x65a584000192364c4b202ba8c5441b512ae3426843d4ad35b0b2c5370f210fe89d01480561000048064989640576a2a315106c0b689571a1342102aef81246d613d4ad35b0b2c5370f210fe89d014805028000480641182d, 0x75cdc484bae00006411b445fc2a6dfb01584dc5a33ae000d164432d584000bb3463c40000c8240464c6d454605b4208d9615deec9615883ce2b8b31297112123b09d8ab140f15a018cd12bf10432aa197f301152dc5a2c88, 0x48eb9029312c80aea3151a255c684d08212b09ea56c3be59629b8c9089a8e4c55859681e700004808cb0a05262592d454605b426845883ce2b8b3129942e224247613b155055a018cd11d62867655f97f0a93c4410cab01, 0x75d425ecd6c78a5ee3b3ceb7e58502964b5151a8420abcada648d94760dd580bde122304bd5ce6d20000c824046f3adfbae2c24c4b2546a1342230c539096504ea0abca6f9d64557655fad00c6688c05432fe6e22a5ec800, 0x7b200272d1d7b20000cbce56b6fdd72052620ac87a89b51518a883605b5c684d087b35b2bd4767a8f168aa312f6da44ebefbded0e4259f7e837e48e1941ed351360baecd21f00916341c078e134ad389b480004606415951, 0x4af3484b8df75066904d81ad360a48e153340029525712f82decd1f122ede90d6baed3f142cfd9bb6830cbb17508250560a81924e5981ab1047d2ebb577cbbe29bc39d91d939b21b18424cd293026b4a2121133400305bd9, 0x923286ca228758029d90f5738ea908800032da6a43ce56aeb90293105629087a89b51518a8836ae34268457290967c6fc918a6c76ffe1941f796b657a69a89af7bd4c172b9fa515450f20cd31a0e03c709a569c48440052a, 0xaf57bda6a267a8fd305caea2a8a1e419a6341c078e134ad3884e800048844ca9612c96a2a3036a255c684d08415794df491943651143ac014ec87ab9c754584000242c2592d454606d44ab8d09a10f39b4a1113a82af29be, 0x23e0d816bc4ad86f63b40c2535ee27b655df2b98b4ac0fc274005090564c502bae4226544e9092ecf0c15800032844cad4875c8149882b14843d44da8a8c5441b571a134215a96113b5ca4259f1bf24629b1dbff86507d6c, 0xa10425f8c1c6e64349991fb7f6cea403605b44ab8d7b4da36ded0e18a2d95c44a12f72b89f90275f02a56363ac4828db0a77150a05213100141683503a7c026a027c2205fcb49062e2f045200004808e8482ba10fc486933, 0x1380000c8472376cace3af428d00b080003352015d09a10425c83f1b396fc8f9338395380b01c13a4c4f392937af2918e1775e244b11b75a04c40050905742084bf126647c98c918a66f49880003208dc859cb64a828482b, 0xa104a504a1237af685acd21b04cab92ef70d1062a8ff708e599017b2ca3184b91b67ef09c4a5794adce0e1b54034a80534c71a6b18cba4392586e5b01a9c6000b09c5b20727894733a23d6844785e6dc74b9811e002a109c, 0x78cd029b37684418370004f8a843705399014c004dc9dd5019daacaae3ec562b95e8a805591224eb81541111380000c82ba13422c408f266fc48dca1c2f8a51888f000064120232cc2b8f3d882635201583605b44ab8d09, 0x2684808740b374479e2b340a6cdda112b20d3215604c54e12d68af92e814c0000900d4fa9e805a074fe9dd0500ea8677507a834313e5401a69783792f2684808740b37514857956376479e2a109bc97d9daac7749fa7089c, 0x3f2a9953aa05313be4cba711212cdf8a75f2cc10ea1f4321b45e2e977a7744847b1d20029f503a7e01d3e540a78a867313421c4ae6442820cab0262a7096b457c9741380029f53fa0b4f402d0300c01d3e540a78a8673156, 0xa0229ed05a7d41a81807a7e01804a7c4ee4d0bf969420560883ca47b5e535a644606ec903c199126472a4c3e86d24092400140e9f009a0b4f403007a7741804540a7950550a7c9cd3b862a3d3768408817f2d21309233b, 0x5f92001a835000b9a3e21a37e0029fd3ba0c02282d3d00b40c030079cd4f13e2a754c9d8ab1ba460479e28c547a4d10d96407614a6cafd0da6dc0050300e0229dd0600d502734ee186560ab2d15f24450cb7a7be2acb2000, 0x24043a059ba8a42bc8f3c5186370629680dc14c4e0e9558ef1dd2764ee9f4e89242c86dc4103c37e0d676c3c158449bd8350000229dd0600c9f14428754339a9ed0510486d3b0c318a6ed3a0414353ad9230f4381f10cae8, 0x2de449598530014fa81d3f00f432774e64bc4d0872d15f2c20ba0e58501040053ba0d4fe9f0050134169e806a0601c044e64f93ba862a1a80560dd9563426ac9a17f2d2840883ca47b5e53226b8604bdeb8d34b297837a30, 0x375148ed1d43b9385738930d4029521e14fa0ee94cd9a554ad0c86e0014fa9fd0300e02004d05a7b4ee830064f939a86287a809d8619bb420560ab1342404393b97544486a144ed9f49310c9f3902c35d39da15833d7437b, 0x2acf5c9a21047b5e5322302406848740b3751485791e78a30c6e26b18a5a0d5882610b497d05354a22425b377741b81da7d5e936455a190f814c00540740de8889235581f000505a7a016a0d079b8a869e50c9dd496734de, 0x47b5e53240b23c37029b370dc14c0000900d4f402d0601140e9fd3ba0a01e864ee2688f5181ba8a42bcdda10240ab1dd1b74fa1b800005a7f4ee9e806a0b4fa83009a0601c0427c543432774e62b05fc8816979486d3b1bb]
private def sub_c_0_5 : List Nat := [0x77810400008a7a01a82d3ea0d40c03d3f00a026732a14f95009a17f2d2840ac1107948f6bca6421c6844484b55814c9590685014c0053ba0d4f804d3f00b4169e806a0601c04158376559eb9342406848717f2d2840883ca, 0x8166e88f1ab4d70c1181bb25e1bd2f0350833224c92b1cacdde0b080766ccf9c7b06a00002d3ba813b80453d00d4169f50601340e9f807a18a86a10d32685fcb4a102b0441e523daf29652f06f25e371320c534210425853, 0x5433993e540a2f45aa1525096bd4332cd374440d59a12fe5a5729b3782419a103ba4f4a61dd2a2d51e82080001001a8353e01340e9f807a0b4f402aa19dd4313e540a2d50a731342406848717f2d2840ac1107948f6bca64, 0xa4f4a69547a2d4765ea45617d52429ab80dd3786094f5981b8002a1a853993e54050e5117a8663f651581aba5984b0662ca0dc00283d41510a1d7aacd054ac46bcde83e94d3cb039d67c429800a0c01a81d3e0134169e805, 0xa551eaa4ab80a61bc3e4ef9bc988da3045e64a8290aa52e104000c1158b983e000a0f505438d79bc94cfdb030de00003503a0b4f402aa14f945e8b4e6a8549677507a83432a004b5ea199669ba23c6eca2106586d08d983b, 0x1340c0380854339a86540a2d45e92d07a833baa11582d06ae0d97f2205a5e50c570a0d425af50ccb349a1203424390823daf2992059ba23c9ae1823037655a644993e61046b25c0dcf04d9bcb29c444453d766ef8c1dd29, 0x606ae86786e0000169f006012a86a15079cc0ec25af50ccb34d59a13e614a739fc60895172c3b2d4148002a19cc9f143d3ca847cc1d84b5ea198fa1fb4413c98183c4a6a9987852110c1029000a7f4f402d05a7741a9f006, 0x6a4d10823daf29911812034243a059ba8a42bcab1bb23cf1535c301b812d66af508285cb8c286840ee93c7aa9214815053562e9c6b8d29bc1040053d00c026a12a14f937025af5420149d38ba0dc859812b91a814800287, 0x4f9432774e59cc37135a643768409a12021cb357a8665f23592e2b077aeecc79114ec9f6142c3a3893cb547f0a40029e805a7f4169dd06a7c01804d0300e02150a7ca2f45aa1525a0f504ac16835706cbf9102d2f2862b85, 0x15e6ecac1560a619970cd7290745eb86f00001a9d809a7d40e9f807a0b4f402d0c9dd396a01342404393240b374371359bb420be46b25c560eed3ed1c87b1e88896a58614c0053ea0601e82d3d00a01a9dd3f01350950d40, 0x6a2730d8bdf9328742e00000d4169f009a0601e9dd060113ba864e6a809f0ac17f2205a5e50c52d0558d59d9150f7d3b21d73e418adbc10f800004006a7d4f402809a074fe9dd0500f50950d40a184d13212021d02cdd452, 0xa2c4d0901a121c5fcb4a102b0441e523daf2992059ba0b8b0cec9cc6a21700053b01141a9f009a074fc03805a0b4f403542a2f4593e4e63764d0901a121c5fcb4a102b0441e523daf2992059ba2ac4799a23078a30c2e07c, 0x35706d08134240438881a12fe5a5e523047a316bcb854c89ac6e40b8606ea290af06a1042906fa4f4a045037a54d082e2e10ccbe5618d64b8ac1dd95e3a6d441a80001001a8353e01340e9f807a0b4f402ceea193993e517, 0x14fa9ed3ba0b40e770050134fea100601001e831582d00d4583853d4778d5c1b3765589a17f2d2be5c58d681298e38a6b0ef1511ca3d7fa1040053ea06022830060134fc02d3d00f4169dd25a84a86734eea2f458ac168, 0x420560ab1202bc7295804b0806cd66b7a2e230e4cbfd47a10000503a7b4169f00501345e8b2a1a853993e00601001e83066586685a11ab6960d4ef1582d106d081562405fda895e39410425840366b34b8c994728f5fe841, 0x2d06ae0da102685fd1ca3d0bc1493b3e9927101358520014168353e00d40c03808a8543004805a7f3b8ac156268440d59a12fe5a5fec020eea0a412644b90c029000a074f404d0554350a7327c00d4ec04007a0c199618b0, 0x342d08d5b4b0cc560b4035160e14f51de8368409a17f2d349e9408aa54b0c208ab080d48522cd096be4295794c89ac6e4304b8ef53b3e98801700053ea074f682d4201001e832a14f939804806a7e1996684b5f20d4f5158, 0xa8545e9f4eea2ca840280900d4fc2e1a16846ada58662b05a01a8b070a7a8ef41b3768409a17f2d2b0c208ab080d48522cd07a14abca644d71e820000a0d4f682d0300e0228bd3ea4b45950d4200a01804d3fa773b93e4e6, 0xa0d4f802d3da0601c04806a7ea8686525a853b8331342406848740b3565fcb4d798a49ac2a47a8611f69527da520ed7ccaf4b81480053e00a0267327c9dd432a0516a2e6868d0402885399b84000141a9ed3ba0b40c03808, 0x1a817000507a8235c694de0a400002d05a7c0229e809a074fc03806a0d432a02a1268560b41ab8368401a9ea7b0778dd9a1a3455820052472171e29480a91f420000a7f40c03806a0ca84ab134472891e2c7d0a817000505, 0xce0f16639b29e92e6f03c0013ba86507a823e15c0d21f33783b8000a4ac55c05c1641bc00005a7c0240353f543508d59a14d70c02984b0bcac55c05c16414c0027ca1941ea08525a4170760f99bc178004dc0dc859812b9, 0x2205fd1ca3d188f146105487a028b5549148a09c64024ec14e49a4f5c0b442586f8601dc3703c56234a6f4e71f69e95ccf842a9258203c0000169f009a853ba9dd3f00ca8686540a0f5046c94e0cc6acd0a16604ae47029c, 0xa86a14ee0a41797004b1acac0298009cb50282d3ea7a02681d3f00c02003805a0d4ee864ee4f8a86a1541a0f372731342b05a0d5c1b4200d4f53d83bc1003314e586732341d90825228e12034243a058b070a6ee8d156, 0xa82a1e770661f22cc63cef9bcb99622532b4c0d6554c42ab79822620bc002a050c9dd4ee9f8099b8370a725a1a84c1bf05c0014fa9ed03a7e01e775422684808740b1ac3c968c3e07614c0027c5422e829a9c5621302e04c, 0x5cc94d81d4c066b8c19800a7d4f681d3f00f502864ee54350a6e27b4f941ea0d490cc5396196a2684808740b29337c2f06e606ae8712d224e8356643f4403ce6f05e0015050b215054c115d8d71ab3bc3700054350a86507, 0x801989a120342438ac16835706d080353d4f62058b070a7788817f2d2538a42c3a38764e60418d00f2bcc528b49ac610548610e80516aa922914104c71814d582b80961718105e592aa07d9051e032a6f2b69be0e14e8b6, 0x9dc198ecae51acb0c542cd070446a4ab05701b981aba1c4b4af1aa60cebb4561c21713bd752eb4c491587038001371812b91a80e000008a7d40c03d409cb3993e00900d4fc02d06a77432772a1a8537283d414f6a1e9ed05, 0x3b5378e6c68148929c639a1a20cc004e64f8fa52795b84e0f000505a0c01404d3ea7b40e9f807a4aa86a1540a193b8331d958622972934240438d097f2d23581c04b5604461ea7d4492bebca5c07000286542a814f150d41, 0xa854f150d0ca0f5053e4e6268480d090e2b05a0d5c1b4200d4f53d88162c1c29de377468ab17f2d2198200337a876572ac32882299b8388130c1358d98a88e51e8c4448f161e80a184446a4a82b820f25983bbc6a9833aed, 0x14fa9fd4254340c03007a7741802ceea189f28b517a81398ab51a472f14610c4096be49a10e7a876561944222cdee0ab02245ad622a00b06421438c1a20e000505a7d4f681d25a2d45c04d3f00c02003805a0d4eea04ee, 0x70abe41c0d65605a888ac307000002d05a7d4f681d425420269f80601001e835409dd4313e4e6066bd425af95c24d0ac16835706d080353d4f60ef1bb2ac684bf9698130c01e26b8a88e51e83829cb0dfe9d939892a33838, 0x78a15c1d800a7d40e9f8075433993e507a833b943d429b8b857adbf5a412c9a10e1acac0c7c2857e35e77cde4c494d85b0a0da6194dad81f432d5e2bd42a0ec0053ba0b40c03808a84a8677540066bd425ae12b05a01a8b0, 0xb82ac0a40372245ac600d61a2029622a089d0261828218415c2c03c49402c7938c20c6401d800a0b40e9f0054f80269fd17a2d39803806a0d5097aae1343468ab13421c6acbf969b8a0eee0c3031e9ae143428a89291cbdc, 0x490c19854313e28fe4e54c178af01e000a0a0200353e0134f681d3f00f45e8b2a1a180168353ba8539a7727ca800e019af5096b849a120342438ac16835706d080353d4f62058b070a778ddd1a2ac0ecec9cc2d4f51a8c68, 0xe0168353ba8549677541a0f4326e27b510a1e731342406848740b5ead081bae1b7eac61404b6106ed0851a2ac6acbf9698609ae2a239188f14610577194a5ee47e1a54a93ecde9ce029418fb4eb39278a809bea3e744f3, 0x240684871582d06ae0da1006a7a9ec40b160e14ef17f2d20ed842d12d463ee2c28684ac41b83c0a435e6f41f4a69e53ba5060cc2a759f1702312bcc529329ad1805743136a94d2a07600282d16a2f4fa9ed035420269f806, 0x66bd4259342b05a0d5c1b4200d4f53d8160e14ab1a12fe5a41c03b29c44568ab018035a1826b8a88e51ebf107000282d3ea7b40e73517a2ca8683d414f8a2003d3b01201a9f80800b41aa1287a4a0e019ae15eb6fc25934, 0x114cddea3f1150e669503d3e14a5a74b90ae2317cb019662401dabf183379394ea9da2353caa669f3ac442485b8c2d852db05c0b8004e69dd458688f66260ec00005a774169f53da0750950d0ca813b804d3f00c02003d06, 0x3620ec0053f01202282d3da0601803d3b00b39a77540a2d43150d25a0f5053e53ca2ea22a1287a0d4f8ab1582d06ae0d9bb06a778d0d1a3d45fcb49344d71511cbc51848f46c838066b857adbf0962c1c2a10240440a214e, 0x4723649a12034243a059582d0558d5a4a49ede87c0c07e25228e43d73f49e940377fd4ad91d2d0c01000053f00d40c03d0500a0227750c4f9398ef1582ac4d1619d939919df4a4a7fa0f00053da074fc03a7c268482364b9, 0x7b8d2c2b83d0013ba860f81f2afc20800a0f5066f2504973b420000a7601a81d3fa7c02682d0600e020f517f2d24d135c5447a8e45803c0800f00053e00a0269ed03a7e0180453ba0c01e734eea1950272d255435086223d, 0x29e4b9f8ce718064d5fab45b83046845d74e3dc17000a7c01804d3ba0c01550d42a4a308d59a106e15dccd29a541300050300f4f804d3d00c0169dd050113993e2a1a2f508581de3766868d1582d0558d59c8398e7d3883d, 0xa7745e8b27ca1950283cee9cc0e019ae15eb6fc25934240684871582d06ae0da1006a7a9ec40b160e14ef1bba34558bf9698130c1358d98a88e51e8c478a3081703b078b457cb080801041e84c684d45971743b27688cac8, 0x61035d30ab157ec256d0c03060edfb2391871482634266e5d08cc990760029f53da074fc03d405434328bd169cc9f16d13424043a0594829f0f5620373b45b5a8af13980ec00505a7d4f681d425420269f80601001c02d06, 0x5c2bd6df84b076359582bf1f635d592bc5a4be8d81835b6acd848cc4dec1d6e30b42a6197f83b0000229f0050134f681d3fa84a866e4ee00e01a8353ba2d45e7327ca80b857adbf0964d0901a121d02e8d1582ac5fd68af9, 0x56861970dbf610c1584ada35eb6d59a531c4afa342b1398734c1af15d80c418800a84a86772e15eb6fc258d64c4ac16e30b30c0f184ada3040f0004dc602b715f8d4564af0d7adb5669c0663075fe8541e000a84a86774dc, 0x66b857a84bb7e0e0170311f02a020ab057ef526f0b329c5207643d06ed09a89cc362b0d6417428b26588a39184f1402800a074fc03d07a833709a03b9df3781e03e1aa0c53003100150950a879cc9f29ed055ea12d7cad1, 0xbcabbed0c0d8bd7fdec005b2ce758d5816bee3244007000030028050014140453e0134f681d3fa8541ea0ceea18a868bce64f95028b00700c0168353b268480d090e2b05a0d5c1b4200d4f53d88162c1c29de377468ab17f, 0x1b6fc470c5121a5edc44305dec583f4ac95c39db2adda93704170000320ac16d09a117948fbe67e2f1e8a91bad91d98eac370ad0dee8080000641202b05b44ab8d09a11211351337e2f1e8a91bad86f6bd476587285c2a0f, 0xc35024198000560da84d0805cd96b60e178e0c400509a115ee299bd922d0ef282e000066a4549b836d0b52c3010002a4509a104c4478070100b8debda8a601c00023048066a413111e01c0402b06c0b684d089432448dd7b, 0xe8a0bb00a1ea020189e706a4a4de954795070038000320c4b30ae3ce79ac40360140b68426ac52eaa0de27402d91a18350000641203601582c1582da1342018a6a2678a5e3d6caf51d9b257b686805c28335de0c4001bd, 0x3201cca82b05b4268458815c59894a0937af685a8d82640c61a2ef1fee104b91b36a95d99d2a08e204188000336205712941259a848b51b0e18b29327b46f40399505742084960662ccc4b8474ae206950310000ac1b508, 0x480c684d0806b246bd838ad9144bda6d00e65416d128370c08d9b55deb098dc283920ec0002d06a36c1bd7b057426843c707038518c5107000015d08410f281c00037cfbc1b8007cc0d41a800a13420debda8a60d400024, 0x320901183b21b86418d09a100d648d7b0715b22897b1b69b4039950560b6893f10786d686b855df5f81eac34156d1c559f299094db3ee858d141d800a134225f408af659819c5307a00012471584bbd8dc283920f000019, 0xae2e1577c0986091136e1981a0f0001092c0f501d8000480c41a80732b44ab8d09a11246bda6d0715b228d962f60ec849605850a1c61c90700000c824063426840359220e2b60dbaf60b41dd15237285c2d7e7bab0c1d800, 0x7545c86328668b2223623c07adfc4bbac94b5f81f00001c6548d9b565a0f40057b4d521104a0a81cf601c00003201cca82ba254268403106a0e107de523ef1eb647663a0ba2897bc3b6041d83c2366d5ea03100009016d12, 0x1fa36d1538681c8281f000046090f39e60629aa4200732a412ff90c2caea86328668b220cec6c798b64e4afba945ae91b94588a81e9865080000118242cc79cf35880624ceca26a90801cca82da123609903870c5eeff965, 0x4d521003995a2542507de581b7ff0cd1b7b102dcb23b5df65825b45910f3c1e80509800012512ae309dc61c9096000bd90c78a104000198ec6f499d940560b5c2b6e23610000031b289aa4202b05b44ac416607c100bbb88, 0x48064188405de9a81b51209682a05c073fa8040504b0000c4201bdb280b63b04c711865c504b1fc12c000240466f63b031b280b426388c32e2a4240e4d401ccaaef29812da299d7dd094258000480b4dec7606f5e818d94, 0x45cbf8188000480ac16d12ae34268400732a0c5355942660f9e3840ad86f63b1092c00ec20ac2b024ca1440b39283dc63881fd865430070000900c83126601cca82ba13421e3d6c080bbc2084b2655ec1991b36af5020000, 0x91f2f8203015f45e6c12d94aef869552b1e239d3838c09a3b418800208f784897a45cb48a699208000012023032412bf3017bc2446097ab9c0f8000240464128450994201ecb0fd1fd23d435946eaec180bb27bcdc4488a9, 0x12258829800046ad4263e11da14878ad609ab5d379250a40015abe11da3c426a700a40026319f9ba13000024a255c61438c39212c000190460901b007a24d40f097756b5c684d0881683cfe8429428a0820316460f9d6594, 0x64fea01014170005721b144ab8c0d70e8282b80041f796068540000641180756a0d816d12ae3426841776a00c5055f6b2c12c26052b82b64caa280a728507c0d71367c18800033672a7016038656a400756a46dd789d, 0x1dd50c2b8000480d816d12a134206c57bae415c2a21237903a488380b8e0e04aef0700000383605b44a84d08062362bdd720a815d091bc81d2441c5940b9285d605e07c0c40002400e0da89571a1342250bac450ec9ce05e, 0x76a0e000512ae20c41c05781682a06b89b3e0c40002403208c1b007a240c41c3502ee0ac16d09a1083cfeca18368a08690432af1e3b3855deecabf03380ec05055f67148c6cb59f29812e59b7136cfb854a385fd23123359, 0x6c01da851ba100ae9c5a07955e8ded6c56b5c684d9f070130292d9b82412a438f45089829b1a942b0c8fd157e215c0002403208c1b007c33211a6d2a4af46e8402ba71681e51bd45544ab8a4407904977bf42376098b4b3, 0xb04ed4e4cb344c5301e000a2ed382f00004606425d128168281b0076a0ad415d71a1342026052b9cb66e0904b65521c7b8d45014e5091f7e3455662c318ec68eda2677040a5cb9936d2b9fe85300008c0cd9609744a05a0a, 0x95cbbd2bb1676b60a5603c0000648d82ba12fd9ea22836a6542f00004606412031c3346e8402ba71681e556c37b5e816d09a2502efb5960ae82a49853b028a803836ae306c0283c70a47eca3b27334a9e84694aecd02f4b9, 0xca000b3d6d78c180000fd1b160486151814db88f85e0009f10b85700054a0e3d40a60000c8240460d803d126a00c68dd080574e2d03caaf46f6b622ac320b684c0b415606fb5960af24c2983c2361788f93369b04a1852a, 0xa421b80000c9b61b4000adb2c3622885720803951301adc9b4be509b5582ebb0fe1fb641e33d495f5e88fa0a37d02aff9a08196a0333ca744edeb124143d3b433800b525f305bd9a3e3f87e847a42c91930650cc0015089b, 0xb6970437b96afb544b43ca66419c0010401ca898099c123589cbddf0fabfcbc18a5a0bf90a86f0002b6cb0d88a25f2d4c710ae0395101a5de179ea11f4db6ab05bd9a3e19f02bf465948436c0aafb7fc37067001815fa3b3, 0x5861f0000daadcd7db18fe0ee0006d56e15b6586c451a136a87f514a2a14df43630ce15eb500e034a8833800a314568a0daadc36056c71b2d146d497ca136a87f0fd7d0d8c2b80e32aa885181a5de1783059078cf0abd067, 0x814e11d85ff3401983e0660015b936e0b7b347ebb07c2121b9ffd48208ff048d6b76f3f1d9a854bb389692561e83c43e0001b02b638867028a880d2efb2d146d497ca1214c2f07c0fc002b70adb2cf509fbe40eecb6b50a6, 0x95efd22ad7c70a424412d95a61f49104f7c22a478ab330a3b97fa7024a220004ee33220800001102204004ee4b0204005a0a374e1e49bc932fa1dc07c00019c0a07e23636056c7154406977d968a36a4be509b543f5055e5, 0x4da8260611fb115a6c0c757a8bbc40bff7e91559e57cbed6a42bb9611442444000b525f2be08973e2280027c436224005a0add46e9c3c9af49a9d8e194da8260611f41f622b4d814144100719554543580c757a8bbc4091b, 0xa374e1e4d7ab10ec70cd14771041d3c88ad4c0561d0d8eabbc40b9695e2096cad32ea1f4915242e623c005a0add46e9c3c916f5e8f326a4db43689c75ac14627a8817fefeebb88c000b0c445a0add46e9c3c9af49a9d8e19, 0xaee24c005090ae2223481302e240004952aa22000067028a880d0daadc9b456d961b1146d497ca123f87e860b20199c4dff0f88982b8ebad465561888119028478660005f6ff8da41ee1c7f00e54406ab75e50f8654825a0, 0x23e83ec417dc337fdc38d81fd146d488f6c75a849ac3a2a249ebb6e36a26d77e0b01501da699711e002861d1136000072a20355baf287ca36368bedff41ee1c7f363ad4656d05387922debd588a1b44e3ad609ea20657ca9, 0xcc0003f0d815b1c433814544069778daadc9b6cb451b525f284daac16f668fd761fc19ac090c2a302907de51211a5e822611e2219056a712425ff9ae0dc1980000e54406ab75e50f8656d0538a36f26bd3ca6782dc6d22a, 0xaee26d63b17111a4098170ce00056d961b1146d497ca136ab05d761fc3f6388668a46f2b816792082505581924e26bc3f4762e208fbd4a2b5bc0a37d7fe1f11356a0cc00056d961b1146848fe1b419a8d952ad0182c8389, 0x54489a3489b36a068443c93935a83f4b5a2abbc2f00e00005151509b54b0e579d70fc00033d6ea1382c56d96b20f184d9950aef928a0147716b04406e0016a4be509c163f87e8d815b65a291bcae059c4dc9032a82505581, 0x7100c4000190460c68dd080574e2d03ca37a8ab0c80756a0d816d12a12d401e20f3fae2250c1bb288a1a690401c12c260525b20f00060baec3f86c0adb2d146d55092f96a433067adc3683758121854a0520fbca24007195, 0x9237964982e1bf1dab600756a4101e33e690244380f1c2695a7103c00008e8482e8a36088230132a0d40382ba100f9ef0401231c4bd1535b2c58413b59660f00002b05b42018d38b418668da2a7946f6bd03c7b00baf2d94, 0xa25426840314da9aab70358a6c7648d6caf51d81720fbca47e288371bf87649e19a376041c34dc174a9e82576696081e38d450cd9f8b3e1014556184b1e21c04899a2a658c17000c2695a7104b00142284a6d4d514d8e835, 0xa4b66e09046c88a01e00005c594bdd09083144998310014481758815c59818a0970c3601c17705c002c4509a109b5350b59228241c00005c598575880560b494b889083f46da2a70d039050310000641200756a0ac1b02d, 0x780000c96615c79a8482e2ca5ec86615bfe0b504c8f2678a4b90c650c0f03339670836d9f91b0780001202368801dd957e68cbf8820a9602dc4330000460641717ba125948661541323effe2918ca189997200ead41b04c, 0x2360f00001915c79c1703149a362849652f64330adff266ea8b90c650c199d636a2360e0000310700c4000380780e000019a120b8b297b219856ff82d3ce2b8b303c252e22421337543f46dc0e2e4319052860cccfdd611b, 0xae479e8482e2ca5ec86615071244dec552cc01c16aef7650d2691e207c19800024a100c6bdd723cf424171652f64330a8389226f62a96615c01c16972078bbdd94343c40f81e0000320b818a4d1b1424b297b219855d636a, 0x9ab5c9e86700008c0c82e062934575092ca5ec866151b0199d6508af60e2489bd2360ac168072cc3fc4ba57a5496c23b3336a584cadcba9c0580e5486035c8f3c557e00f1b99e656af8de63122bb4903380004942018d7b, 0x5b29e2c614059461426ad727a1b8000190460b818a4d15d424b297b2198546c066759422bd8389226f48d82b05a01cb30ff12e95e9525b08ecccda96132b72ea70160395c8f3c557e134aa42b50cf45161b9e2e13756c991, 0xa12594bd90cc2a360333aca115ec1c49137a46c1582d00e5987f8974af4a92d8476666d4b0995b975380b01ca90c06b91e78aafc269036a2431ab8dff424e250080a3c34acd63a4078dccf32b5586298f4b9e2e0f32764dd, 0x3cc79c57166071245091bd8aa3181e3730cceb07f91b12e95e9538940296c051ac08e584f0ba46674ac759b532afc2a45cb6035391f01603819c375147c6f31891c7a49054e72eb30a2ed598070000641202305c0c5268ae, 0x27ca5c1680000e5eecb231679620f31e715c599c32097735b944afb79586a3b3880560028450905c5ec86165c2a0c6bd8070824cc1ac9100e000120190460b818a4dae55ec6c5092ca5ec86615bfe01c1583605b44ab8d08, 0x336cace2a027a71013a6e5d609c0053ea0a09c13800046c055a84d06abf9231835fe3c56b4c54e0c1c1b0001520b1570350000901184d56b5203e8685ae8cc8e0f15ac9c0928310000928ad147643ad8802e0000900b146, 0x460f18086600006411ab52dc412dfd480706a41e30e308bfd7593d2e01040002356a6bcc296e1e2bfd71aeb4de5c09e83c000ad4d796e1e26a53803800006411ab505a1341883606b6c97f0275feb5c43246230b2c13800, 0xa2b4514f0d826584aaa2efb42bc839518ac4f54531b4bbf5a4b2dea0ce00006018030002e15485febe40d2fe48c605872ce0309c2d9b030300029dd3f0300600002456a0b41396e08219aa409f0fa334c229758245813800, 0x6808825018000ab8b729e35ea880d0b930b672a75b25404128a5150ce12ad09436202466e9c914c4e8c895c458430a8c04469000f904a0014568a29e5440685cd9ca9d460d40a69bb491885df800b51785665f612825000, 0x7a4124005421300880001904609ee72b505c0b478ab220a38159ad22dc412dfd48352061758492e0b580c000046064172b204f738788e05a56cace2a016cad482ab32dd6fcd4d4e209520169845f0c38a8246030ba960198, 0x1726a09c928a31684a1b101223909d02221854a8d049044000249d89c9590ea37c09200024bcf50a7527204900009048d14a2ac414e89207ecf4110944af62dae52aac82b4efce4aeaa14050493c307295b6a1ce0880027b, 0x5ac938250000460903e94d092bf96b09f19a5b14d8490001f4549c15a0c1d380ee3081b14d0490000641182405c0b68ad1456a09ee701835e5b0268315662a6a18e25fc412d959cb7e6086754e540375870b848cbfd75ac1, 0xfb435602ea0dd7f04000003208c122e2b680b6df808b834341c87d5d4294220cd24ab415f27004c3b8370000336d01084a32a19ed959c54008400023a90b65809800ce00011819b680b6df808b820e43ed4a540124c182f, 0x108000118195fe2952330161d6cc7008400021039d4e0e60001202323a33849d0d1ba0a97fad7302250001953866a538139054b053702a000090118ce23a208c0a465aec05769c44dc24c000235febace188200008c16808, 0x9f0b888400008ea40ce3f4bfd6b8280500029f5060500a000019046086da5bfb820e6a516b5402002206a53a200000190476d0168945ac212df808b834341c87d05e110220000461cd4c9951bb5204221542cbe017b01, 0x24c6496593a6749b11617ba3425000019046111715b405ab585486e32a19ed9d9c42c17ea72d714a6a6e4af82dc1396fa991c02600002304801eb756dacc08810db405b4568a04453a1cd6b093051685881c991701442094, 0xae290000072196044e884780220de0a30016049940413a000ef8b779e27000024046064115180436d016d15a286546ed480cf6cad9d9ca9c251602ea5fc2605cda12862a42fa161226a567aff14b725d796e226be16fa96, 0x146fa11bc001089985180004808c115b405ab014e8735ac3385211d104605232d7602bb4e226e1040001182400f6d14eac00e6b5a8c02d1254568a50db426546eb103920a05183f798d70de1670aa1c5f208480a9a9b2c51, 0x5a208220a332a1f68686e5d57f03700004609003819a30260222e2b680b68ad14a9019d752feb656cece216173684a18a90bf539502ff5ae29588091b926e4d79135f07256fa9624c6496593a6749b132a2c4625ec80bad, 0xb3854aa7028580ba97f098173684a18a90be85848acf5fe295d79135f0a58932cb274ce91602800008c0382404546040094042374cadb405b4502229d1041cc5bad66f8cbde00280f4211e6aaf3920a000023a282728c022, 0xb680b4375bf011704400390fb528b5aa00f4b01751b214b7f066ad003caf9608261040003509305ea74d907a0006546e9a9a909c175aea48c9158706e000090118190456d016d15a294601088032a3744a5480ce1bad95b3, 0x5826a5665b45ac338311280ec0a027adf4e03886ea9a16c44d4a82800091434aeb53ea5ce28b90340a0000190460b4115b40506a0e708209552033db2b38a80e12fe5ac24c110000476d0821955b2128b584a00008c12019, 0xa90919892c15fe4a00b82905200003829acd5ba4582900001e6ebea8909fd18ce27c88a4994c7052002a40175448597f59ca9c05ad9db2b7ea80140ca55a338311c44dcb04d4869052a556f9131c4a680b8003888597f26e, 0x126a756b07305200011db405a410ca87d5b20e44054a2d7461505130f40a00001904808eda52405b4568a1ee04212a8c54801019cd4db2b67671501c214ebf96b3102da338d3aef68e0a4142ff5ae6041080003208e92400, 0x19c14d8930e10c1a41529d0500001200703345422514620bbc4904a7d08c6d50c67c8e52c090c26414c445eb0147f70bc072ec14c002a10c614c00007accdcc44581ad2f502500083843c29bd7ad811000023b680b4a1844, 0x8e8c5b405a0a4821950fab641cd13bc552aef9b25403b983d5605200011819a9002033b125fd6cad9ac40be73cd4829000064118220436d2924dd05a0a2a40080ce376d95b3b39002a72a0053460e78a73529c02fad6, 0x7d8da06302800008a6e8210500a44014332abaaa4021000064120220420a1712c0b694928c02905552033aea8002982982900008c125185816d01690432a1f56c839a2778852d4a1046c9752a05a0334b723357c1747702a, 0x5f4acc6516f58245c8b2aa0420000c82404601c1702da2b450114dda480855a8270306bee716c09a0c5598a9a86388722fe2096cace5bf800c40c10ce5403f1870b848cc48372ff58250c940440940a1f52844ff3880c000, 0xd49c14e85a044000118195c89140e5bf56a6095902109a3b9719b8a9172c111ef6035385a2a005e328285ce52c45c10800046066a45cb603538178ca0d37394e9f80440000cae456a609590c91e29140e5bf4e037979ad2, 0x1dc6101400003208c1102d0396fd725b40100e56c94da945ad63aa05e69c0428ee0d86163cacf53576454abe5fc4a2fe29e580a545a0270000641182d0396fd7202e48a086da008072b647754a2d660d63aa05e6b5817926, 0x5c96fc1102756a0a6a45cb5fc2a5599af3083c5592ff24a9c0702e3530700102c00300000c81cb7eb90a68284e00a56902900008ca6ae40509c179ab5052610b7ac122c03d7fafe0580a40002356a0c41aafe0520015a84d, 0x32a4115aac36022c969dce5a4ce2e32b252a4501080003208ea401e02d53ace5cb04000011819048b0d5a81c5c82c810ac95fd4100f0a9594a595982003c0000080c040080001840d6b714d8e30400000c82305a0b80c01c]
private def sub_c_0_6 : List Nat := [0x5c0001257474a9bc0b54e054724e91ada483609957b0ea0ce3ad9426692dbb02c000e9537816a9d5d1020970ea3609957b0040ce3ac77b284cc45b7604e1e015000a2ed6c13800048ad4419141e2088000230480640b54e, 0xa9d1d63bd942669e1aecec4e7616f008b6ecc5c3c02f0000900c995030b1a89d0d1647814f2b54de136e70ed2083b9da3a5ae80b08d83d05cee0e4bcd752a8e394200ac0b00001965aee115d7bae4a8eb61df16f1d63626a, 0xb9c0a169aec2deb1a89d0d1647814f0ed74a084e902e2360a88582f45719ddc0b75575a9e044cadc0d4000073a4e940b54e10aa7c0926f2655c817d6c37b86abd476ac00dc4b8758d800ab705678c0bc00019af64c86c5ce, 0x45a67d9682e9ba4b4178000480640c02032a0594fab54de1348b1041dced0095ce050b4d7616f58d44e869e053c3b4a32be74a0841619f9ba0bce90354567e816000032090038180406540b29f56a9bc269162083b9da012, 0x1da08aa708552ae941082c05e0e4170022360b00001974a9bc0b54eae900d020970eaee2bd80265a0cdf94758ef3a83c08b04e008000190495d08214602ca7c092be74a9bc7754e393262353a965a0f5559e37e40e4002b5, 0xb9c3b4a32be74a0bce902e2368b4010020000641229e02d53a6ed2440d0659690b7e55d1002043c64cabf31b8b92eeb53bf05e00012019030080ca81653ead53784d22c410773b4025738142d35d85bd63513a1a2c8f029e, 0x1dced0095ce050b4d7616f58d44e868b23c0a787694657ce9410d4e42a0081acdda488181710bae80a8e49ad1b04cabd8750671d6ca133496dd8010000480659682e7707242dbcd5460b800024032ad53784d22ca79da012, 0x15a408aa2034bbdcbc5c9ba46c1632d7700b000001b328c545d782f76d808aa203438d4ba9b5ec41e02055211581e09df058002b0414896154150000463c4162d6152008010000320900c02032a0594fab54de1348b104, 0x65afb62c3b8266504573579d918a4da124f0ef8309c384c0b80029d463135459df771581ae0550580006e816022a880d14652e4f962d13c076fd7154e53a1a980830a1a0aab49650591290257e236c7d96bb8b3241c2a82a, 0x8acdc114a259c40bc005721bab88089df89b1bed52298940b817000b7f4615101a05c475809835b350c9c2c305c0015101a5df460b29321b15ec0b14672f5394da979ba608d7914278b154e86a144c014d29ea86f862e11b, 0x2f8e4c170004d52125b46c3780b000016022a880d146536376df9afa9ca5c8a29d144a6aa1be15c41a97d3790604f962d13a1a0aab91320580b90556977f159dc28b4d28a4150002655c97101105cefddc28b05e0b800231, 0x7463f47f0350720001aa0f425061d81662f9652288350012d86d56e74ed8eb4035000006db2a203438d4ba9b65a8d9dc02f08d19eb49df0590c0be48605e00000a3665ac6c844dd72b19eb49df15a0b01743090c0bc005a9, 0x8b27e9ae4dd34a12a700440009fca537c6bf5c02500005ce0f070030aa1100000159d6d808aa203438d4da97228a757b02f236810233956371726ed608287e8840558c069547d854e73b0c6039413839c282e1fa0e40045c, 0xa115f6c385088814e361be3be79e4945eb541100026a1b50d1c39aa0a600000afa2cb5803a075b0728255564ad738ac580a50a69702d028c001128a8c5034027da920a00000080c2643608a29d637171938740ea11126ba3, 0xa904740eb7932a058a32b1a9ca5c4393c228a78e1aec2da0a962d0da267801c8d8088cb51b4582100b8575949bb13dcb839000030008d8ae55ed5101a6035aaa411c6176d871a97537539802fa236110235a6afe8250933c, 0x8c0000c91b08881022000022a880d0305ecb38c1137602be88e81d072ac6b502a2d85b5760390000455101a060bd967137602474c11af6360e5572d7a86ed81516c2dabb01c8006360c17b2ce3040455101a602be821b00, 0xafa63a56a41313359ccd94088000120190300800b29f042ad4011af09a9bc8211a5f4534c101db9cbb0b682aad4654112c5a27434f029d7c2c32a70395de11017d7bae411ab042012e1564b1ff072002b61df16f1d63626a, 0x2458dab10a03f47f05306a825053855235f514a85968eacc7050001374d01a570b3a504a123112d9cb26a15d6a628853000c6d58ba341282ac0e06088682ffb851b640e0735fb3f5b6b33890a0000065814120bb0a9d6, 0x6004a2a708753c0c97616d58b44e86d60afcc6cf00b253a5acd7a9a6f319e0a39512b374fd10865a46c28035746825055816c4110d05ff0a636c81c0e6bf67eb33a706a0026eb1b1fa3f880053b0a0d539a099d8e14c6035, 0xa1039093a4972368220009ba044df2014071bc0505050b5dab58a00a00028b3580a00017b2094149a514e189277ff0cd7d05ce66fb0ae08800006001022a8980d485c210c182ce034bd88e30bb6c38d4da97228be80eab1, 0x3c144e868b22d6de6b0035af636099075089164fd32d6b8d8a6e91b72a12a7026834b6165e82eb1b61904cc17f24cc1a8000035803a583a544c86c572af6c6edb01154406871a97536111d191b65adb4844dd72a72cd05ff, 0x8b80b88db2d7704226eb950880b21848f0a06a907a6d8160b0004308ea59828000af7160575948ea1100000c002045513010355f98dd485c210c182ce5ec47185db61c6a6d4b9145f407558b0025153843a9e064bb0b6ac5, 0xa1aa75bcd7e6360b2cb17b63e1564b5823ff052b4c5c20e46e2cb2d05800006001022a898081aafcc6ea42e10860c1672f6238c2edb0e3536a5c8a2fa03aac580128a9c21d4f0325d85b562d13a1ade41ad69ad877c56965, 0x27cb14f0513a1aa6ebf02c636c9c4b875b060c996bf212358a7504ab0c946c2a6806a0020c908a480c80000101804551301a90b842183059c0697b11c6176d871a9b52e4517d01d562c009454e10ea78192ec2dab14f0513, 0x5dd4a8190000320900c02002ca7c10ab50046bc26a6f2084697d14d304076e72ec2da0aab5195044b1689d0d7c2c301cd7e0580d58d83265a0f5f9204122e5c16000264360088ddb7eb880b54e53a1a97d2a2602068a3297, 0x2ca7c108220046bc26b0c4de5348d1825f4075765ce2daf856282a3c02ca86d13ad40b16bbb67520c88d83d05eee01a8020004c86c572af6a880d31b5df00d13c1106a00012019636bbeba403408ee06c132ae425d6aa57, 0x1e3b922c7930a1b167a9abb22a55f2febf84a14ea9553c04007800a774140801000008d6ca70aac60d6b05a03e03c0001856a080012e403c0a41420248a0c40798222c3c560a702debcc010000460900c818040654822b5, 0xa1b44d96bb8584bf8a681e392c6de6aefafd081ee9e8267605ea02000006596ac27715d00ea2bb328c4bda8b80984d0536f03c002b9071be0a2d052312fc074000190460900e2e4b7e0208516a5b3528b5ac7588bcd505c6, 0x5df5fa100030b0078000230495cabd9321b09197f5dfad5490cf1d249a89c108000460641201800403c0b54eb3972ccad0da26cb5dc2c248cbf8105dfad54918dbcd3a4bbe3382000008c0c82403000807816a9d672e5995, 0x3f4f966ea3172f32c19a6a8ea07400024636bbebf0200400000ca951b04cabd871afed819e3b83ea080000230320900c00201e05aa759cb96918a688352abf8cad13a1a78196ac27715d0100d80e225c1081e392c6de699e, 0xad5493031d23f52219481d0000641182400f5c80c00201e5180b29ba9d672e59952b2b584d5c5a274354f81d91148e921d23f491d45dee4620740002304806403d72af64c80b54eb3972ca688352abfaba0710407240ebb8, 0x3a47e9023295df2222e5608d6160d358bac8958e3020042000064d7040000118190480080c00f02d53ace5cb32b716a516b5881b0c2a9a1525182eabe5365656b09a53e4a14f24629a20d6001003c46d4aafe1b04c80eddf, 0xaf21f2710b163c2380180003208c1260302d53ace5cb29a81177b978b9376259fa4625ed45b83c26829b78220000641182400e05aa759cb97528ca96b589718a329b2b21b0c2a9a152b584d2465fc1755f14dbbf5aab1524, 0x32aa7ca329ba94564b5dc558878286d1330a918362cf534174a68a957c20d7f2d6250b004d29e020a540f11b03a084111c93a537692397a475d18dd7e3d6cf11897b0b1609ced7f46a95d0556900683936bdd4a3210a527f, 0x13b5a5063d49d25040e8000336716954310ea580800004808c0c81800403c0b54eb3972ccaa9f28ca6c77003b9d705690122d453523245060c01762ce2281e5629283deb18018000460900381903000807816a9d672e58ee, 0x656084002316788250520c4875eeb949303c000118240320600100f28c0594dd4e006a7c9e010b3972cca9594de536a516b588919609835ac07ce02d71da1a94c8ca57c322e2d13a1a46c1ea067702466ea2e3a48d8f2243, 0x3c0019e39dafe8249ac010220001181904805aa759c28d72ca686a5323295f2ef72e2440222e0080026e8115440698d9c9ad580eba2ce06153aa694d48d1722b33c2f760acab8303c824024014f022dae8218ec01000517, 0x52d53ace5cb4de53435010306a64642460080850256a6362fc089eb022000118190495d00b54eb3851ae5a6f29a1a94f93c02060d4c8ca57c2a54b0c848c0110201e3935f98d821001128e94dd40c0462b5697d61c8b2c07, 0x460641201800403ca301653753801a9f278042ce5cb32a5653794da945ad6224658260d6b01f380b5c768a952c21c355c5a27434f001d022424ce32d122ee1cba2b392f3638c74bd9782c28110000641182402ca7c9e0a9, 0x1db44c6406a5323295f01dae81cac2d72af6780020338eb7b201846770086bf5806375a802000aff6999e209042084003eb91a1c810800032092bd9321b02a54b109338cb709091770bbc5fa06afecf0fac20ad4f340e800, 0x5aca645481f194a58e02be5ae3b4088d803b5d00211b07a81b093b89babbc5f9d203c0d6b500200008c0c8240060440c00201e0594f93ca9d672e59950205653794da945ad621835ac2a54b5c5a1a5194da4658207ce02d7, 0x600b14e19705ae00c0001904808c0b54e28ca5c9e010b3972d3794d32a0080c2d348c60cacac15ac7b80f80300008c0c8240300080781628d5394da9fb3972cca8034de4f0a6810a94564b5dc558943689a461901a8c1ac1, 0x5f40104181210b7395f29d3dc5b0e0ad62b25c026ac622c01000019047672e58ee29a0c122ace6004503c96c3864a14ea9e1440100002403208c0b54eb3972ca32975360080c26f27853401afa06021d6729e35e450c116c, 0x4609001802030b0ea409f2086543e90a19aad418a972dc6108b2c10080000c8230480080b146a9ca6d4bd9cb9600c7700448c1b0a68835807b94f11659e174942be0060001201904600c0b54eb3972cca94652ea6c01018, 0xb2cf7593df7022ec07435f719220095a978e0440010d27ed340900003365993df72f646cfeb5e6a0ee244382022000039df16f889dcd660200000397bb2c8c59e00f3795ea224554149b6bc80f00001d18bb98a95b807800, 0x36d2cf029eda433fcc64dda4938d20a7f9f538ad198e4a13f96ca944271140f00005601118c6791944c2b99503c0000cbb06d446c0e80000ecf11880f37cd0c08538c309b4158049246f18d0db7de6bb0d56641f5185897b, 0x32a6a021548a48d2a0ce055992cd891b699607c0000704808c0c82b0040115a97001e6f918d38c3036df7e1aa8ccf00893378e5f2cb26d92483eca01db42ec977b4335c6f2b30102f6d41cc842a552b9ecb354af47ec101e, 0x44614b71705fe6a49e82100008d80ab506c614b72eb0440000c82332b739690c7070095598210000900c82300e0ac0259601e6f918d38c309b64920f1b6046ca13303b685f79ae37959808002030cf1dc01ebee782b0335, 0x4da0ac02492378c6ab30b1004079c13b879944cd4195a495220002103c000038196788c4079be6860429c6184da0ac02492378c6ab3002b2c07ed5bccbef44cd401e32b4920054804207800023602ad4cadcba9c05810836, 0x4062cb5ab79944cd4195a495200fdb2b39001662a062473e659a9bd808ac601f0015ec9ac719192101100004808c15804a26654011a817200cbdd96b9619ea71701ccb41c703a03e000038196788c4079be6860429c618, 0xa706fb0c26d1b751a493ef41f869a18108e6f1c9990d81403c000070480659e23101e6f9a1810a718613682b009248de31a41e36c58d96b02046ca13303abbed081e03eee2443820200000c807b028c536c9237959815804, 0x8e702a489aa4db02eb31bc772040000070320901180faf167c15804006008bdd96462cf00820f888ddf0ebb935c0dc81a261d40465989f0c25f61281000077e4257200875dfa4710220030dc730200000382b2f68c59e00f, 0x2e0079f081f5ac10454ab303c0001b06603e000118190560080259601f212b9010ad2f74bd82eb036a6a355181847db510956a5c00c5c15b2656d959c0aeb31a6a5b464c4afb9426720780000701f212b917b678042f29be, 0x4635e144bcaaf4c6993df7adadcec097bb520b9b556f212d401100000e0641202301f212b902b008042b4bddb0282abc59f006008bdd96462cf1dc9bcaf55c0b3bca44ce26a35511d78643e4538195aad482e23eda884ab5, 0x65b535e1d0ee1d382500008807c84ae40ac02010ad2f76cb01eadccf118d78512f2abd31a64f7df0d59f4151d9c5619adadcc0c17b69ad42954aeade95d8b58276aff41100001f212b902b008042b4bddb2c07ab733c, 0x7bb6050559f2f76599e5666e75b6b72896643a2b81036d4c69c556f64f86b05df778ed95a802e0760780001901f212b902b008042b4bddb0282abc59fb2c8c59e01eaccdceb728979586abd476634e281102523642402805, 0x4148241b8dbc31032420290000641180f9095c8158040215a5eed9664f7dc0f0050234e105578b3e008bdb3c44c40dc561a35d545e382e212ad5a8170aed08c12800a706f2b816766408800005a7003e4257205601008569, 0x9080a9ee82a00006642231b2c5edc302935c2c69c33c414d0ec0b27bee0a88181d76046daf3b827ee09a6c880540000c807bef5e2420b1a700ac0c17bb2c8c5c4d66718ade4435069b5d82152a64a95ebbd827fe0a800538, 0x80958d0250000648d805a700410500fb3e0950782a7140b2a88250000169c00f9095c8158040215a5eea0ab3ecf1c53b0c356a5e382c0000169c01001f2119e0db9061441517c0540019e231b2c5edc320a6875a415804, 0x640381e05603c02811a71212b90040215a5eea0aaf167c018020305eecb23167846c12a6d1b41441710956a5c01520f98212c408f17fe6bc1882500006412023a70cc9131ae06e3aa1282a00001411010ad203eb902b, 0x2160407c84ae40ac025697bb6598a5f704a43402822a7082acf97baed82db2b4da1b44d6147165a205dc31a7040a80000703c0ac07805023212b90040215a5eed81af0062cb23104ac51ea5f7a1a655b2d48c16ffebb025, 0x4a4340281023e0a6a8e1a0440781580f0234e2425720095a5eed814155e2cf803004060bdd96678c52fb82a7ff5204fd822086543e8614aeb6686d13a551c596bc469aee117c88a945adc1091588c691704b29a0a800019, 0x220781102523e43414e1a024656a43ff9675db12e0b6ca0aafba6d64ec68028000191fc150000540940282203d4e007c84ae40ac02010ad2f76c097bb2ccf0f051379804884c8805cc6c6fb1a4da0480000704808c0ca31, 0x8a6a280487e02000000810002002a107b0200019e509b54f25dcd7837b1500326d0120029fd0301201a8310f2ae4da2abc7474018000054125ec8f90d81403c000070460ac02018b2c8c59e00fae5212bc0104155a5ee805, 0x236fe86d137af58084ab569a5c2955c14ae07ec101000004002da80566f59e00f78e655b281102200002a124131cc480110000900382b008f76cb17b00a8250944437a06118b3cbee7819399514cc6aa45604849b6b7001, 0xa91858cad353aa580ff3b3a42e44088007270d1778100009a93697cb5524e065e501e00003d962f601504a128886f6d402b67803de3c73bcaddc048103be0240001900b6a0159bd67803de397c00800c0117bb2cf740802e, 0xcf2b900f37a849049321b55b93526d2f765ad497ca137dc49361644c600a367002a880d01002358198c75212bbd2db27358298442c3ad40040017bb2c5f136a6ab520515101a020d9c6d33cb54824dec73883156f287e, 0x824bdd965440686d26a4db6a4be25b7326b075ba404a00284d883cc79c093c68e6ee50481e00079cf3588b525f284daaadca257dc54ae51499e4737948270d4767100480017bb2ccf06d26dc346ba2ab8737c82649811, 0x4d56a6d5011020cf007a0905302ac41bdb5047deb909a1388a38881bca36a20b2204f7dc23b4d7674ab02a5795f60816000a138889901e2f76599e2a20349a936da92f803c008104131cc8fbd4212096953d04aec884b829, 0x22da812909002002d560b7b347c481953ab484368110000515101a4d49b6d497ca136a99e5962f78880880f0200a504da837b02ac411f8e2f5d77909058f41a6a5bbee6b2b032711029ab52c301e0015101a2f7658be26d, 0x13202400019bca828990d8267651b53ac23601400007463658bd80541284a220019089aa2a49237c00400007048064029bd424824158040305eecb2316780249957bae514f114552f96a6399be23f876491ae00203c085a1, 0x5e002b41be0573d416000542120158006be3f9c4b63ad00a400007032004121320c1641dc488b23014e482500006403824046008022b52e15f0be00373e6b0443a4ad4228822d903e044001321b182e9556f4ae25d8c334, 0x5f7ded5d6014c0940002403208c00807ae082899060b20008020b91b009417d6f0140b2899a814c656923a4b57522000970cf2a4b80e63d8e481780003209003801ad04c83059000806014be814d5801656a12e029fdd76, 0xada0c400019264361afba47700c0000244d5210e48a68d80bc000074d5212d50253be2de2a025000004038242f96a80257b26436099d944d5212c8492415794df3868a97fcd057aae1156be388b50015d95a17ae02408825, 0xa90b0029726ff5fa528370004c86c31cb572201b000032ee2443cd06a0001202300201c9993204af16b496500877c5b82f06321135454b415b06c56d5130342a0052e56864d57e7af2a4848976936ae44032000361c3830, 0x12f5a418c844d5150635a01b16518f03735402dc9b6a21202c0002400e0064226a2664c812bc53be2de2a0040315ed77da1934feea4064b0e65405d136fe1180580000e090118019089a89993204af14ef8b78a9682b4c0d, 0x80080c51335065692548624085665b2064000008070460109993204af14ef8b705e0c81abe40166744210432ab6686d13585528b5d2379ecbd503d1296278c680b00001c008322644cc12bc500877c5b82f06af90b2836, 0x74195d9d210740028b355074000008190084cc9902578a77c5b82fad2362ca36a2360e5d1bb8072000008042664c812bc53be2dc178d8b5625d2b838a540e41c8004d5211e7c6c296dfcc6d353fc0e4002553ec0e000019, 0x830644facc6245d4cadc10820028b32808200003801046ad4b857daf921135454b404ceca1fea6e6369953a73edc8d55870a85c87a9045b207c1d80000f211351df16f152d057b26436099d94c174a9eca57a3e25d8b899, 0x7400000933264095e2d7d0640e93548416e77e3637f0080bc018021b01041ddaba6a25c1c038000090008194d52109993204af145b9df0651b1bf802008ad4b802f2ca2e4018181b16501dd35070d844b9e57333c4c4524, 0x4601c0c80200802d5a9702664c812bc5ad2594ef8b705e0c64226a8a96806c03aadb03402bb29340e21088812eee2d5838000004038190164cc9902578b5a4b28043be2dc17831074221f23b807400012032072eca4d038, 0xaf63601880b78f6a2a8a8981d794029725df26abf3fb12f6ac1b1427668047ac0907c02c0001900201c120042664c812bc53be2dc17965ad2362ca00b070c71c05f712eee12b837a546aab6b997c8ec81903901600000824, 0x2ca362ca56901683dc31aa2e5599090043be2dc17c844d5152d0018af754607005afc0dda53b3aec509fddab12e0e000024032bbd008f58120f81b80004801c008190084cc9902578a77c5b82f9089aa2a5a02cb5b2b4818, 0x16e0be4226a8a831ad056c004062bdab52e00e1e3d7cafa075c52efb435f81bbd7694ecc8dd76085025fd83e12e7958e0525b36cace213598d049d24012358a76978217619fd5854fea42c5837000090038012664c812bc5, 0x1eb2a40557606c000b2e2704a000120070024c86c133b280600202578a77cb28b705e02d07a12acc5c81b83606a25daf90303b5fa4d3fb0160001202303201c00933264095e29651b1652b480b41ee18d5172acc848021df, 0xb56b0e445a163d5819882ba275bdb302b0000641180100e828990d8748ee2d5b94bee25c15ca90155d81b80004808c0080726565005825b21211351e73cd152d006081a82ac4133b545c8e482f8591b161b451240fcca897, 0x2664ca4226a3ce79a2a5aa2e565012d90b4018206805afcf181fac3b4358198d13ade655d30f506c0001180100e0900c932b2802c12d909089a8f39e68a96803040d414f197dd882676a8b90c61b15f81b0379352a44b83f, 0x3cc0962900b0000041202303201c99d944d52109900bb10798f3c54b416a86317204b6403040d414015d957e0560d84bca5952dfebb49a8591b1d09c71eab0c8219505ac051c07d6e222014359a860140000700209005d88, 0x30f6309ada30380700026a908220de20f5bf6fc0e104a90a8918da0b5525252c521ea794ef96579a6366c18b4266593fc4987f62e7128d0380000380101601499a6a909148de490415606493c5b540ac00007002016ca26a, 0x4f6d58168000480041181900f5f9d92ef05659456d94ad20153549041ee1a421df16f15005804006008d40a6a27376921951ead98fec072ecad4190212e05e0384c8b656cece4001e2b595937f540f34548e02be73d599a9, 0x8a96aab480592083c0e46c6ff294f2bb25de0beb3165006060ca8f56cc108feb2f80eee01abcd56a084265b2b66b30608912f01c17c2d605a2a55982d000064119bcb656715054e35e6456b4e03841393f84505a0b400516, 0xad20153549041ee18d500b0095f80e02d3c00d8103500100700000100e066df80b0080acef8b705e01535569921598b2803004108feb2f80eee01abcd56a07c265c106c000008070480641182b0160080257e9089a8ef8b7, 0x4d56500280b0080aeb48ad3be5945bc9041ee18d502f038c9dd65f72367f58835006a014000070480040c82b2ca2b6ca56900a9aa4820f70d210ef8b78a96a8058045df6840e1eb90c46c0e00004800403aef05659456d94, 0x1b40b646baf042e401780000e8250502005a000008072ca430305903417fe4845241282ab8020056001c4d9f92503936820000016181a0868e586d81c00001c00805b107985716604b14ab73c6b024320500b00001c00819, 0xa90085c80360000140081999e5f2d481c05f02a46d882360081b143a1a244cabafa90085c802f00001400ccfb5313856d6c1c2095b53d72a20d80000500e0040cccfb557fc861653416403001e89c00a8694332a246a402b, 0xb520bc021e63ce0940f0127925480900000a01c0081999e5f2d481cb540bd05581ad207a27002a1a50c48cdd3500dac85b2b38a83079d4071265dfbb805e00002819ad36040f01832b522d92cc0aec49b2ce14160e000195, 0x4ee9044047ad4ece57e050180000a2a20345f136a6ab5204104c0ab106f6d411f7ae4263a8815df79684daa69a96efb9ac64e222b52c395e7805360532b580061df0180000602f01800242c551120bc0000500201e67daa, 0xeecb48219514cb66e282f001071b9d09b5415c9fbe80700015101a5deecf02bb7122e5c9119f84779500bac05e0028bb2a0200006d2098826f6d40145440693526db525f284daa814042c45e523f1d5eb881212031e8469, 0x338a81edbd611a09c0001454406806165218079354715de03e8486037b6a104a6db525f0080276417dc2382f6ca96edf99b212b66a516b338a81edbd611a04000081028a880d2ef1b510536da9c160bccd9096d50709f838, 0xb525f15101a03c9aa38aefaf8e586d2098826f6d426da1209d2d9ac08ee90443331d75a84511b208655d6301bcb04dacdceb822f6920ef98cad01380054406a38aef21209d8a365bee09c001bdb5066c84dc1628ccea516b, 0x162cc9131ae39229a25d6a95e1fb02bf4ac1862fb80c0143f40739669a03c07800a186500780037b6a10480f028a880d0da4d49b6d497ca136aa2080c2185940f0608e2bbc083328ab5f1cb0277a00bdd6047236ccc06000, 0x3209005c51b525f2d5581218544a951a81483ef2c904da36807bc9af459e223ca1fa3f82f00eafae59c4a2621223c3e0eb11403c000190020900382300b60405c512f84320520f9202046d26dbcb468a95a9b540100c538, 0x2120e80000500e08c40a6d0455e8ca82aa9022657bf48aa0e40000700a0040c8240c00100180201c15c82195a1af0884ab52e17040f852ad4e3017800b525f0170fd1fce59c4d512d009c000054157960501000000402807, 0x749154060eba1a044ca85702200000807032221f23b805e0000280100e066b801201e182c800b8a25f2d501004e0be4cbe47700400000100a02e2897c0215c01783a05e0000380500364005c512f96a8020393c1435a6bc2, 0x770046f2d688196a1e557c72c0381010956a96cb8089208b640f852ad4e0407000032016d400446cc5a86847054080000050320389fbac6d446c0700003201c123b8b555c016a6d0455ead480b008061c48208263facfc88, 0xbee080cab650ae038000193417fc11570af401286a3623604484b967095f2f2c5571367c100000336fc02003004ad40f970b82044000070020640282304802e28daabff5c00900fb20180d002d4da08abd5a92f801001802, 0x35c00900f0c164005c51b540100749005682813c92b3f5e1fa38944c1f05356a95f5d8083c2ac0426fbb5001c002771d302000003801048016b801201e182c800b8a36a4be5aa0089b4085ff3400b41780e05229ab523c, 0x14038230020640900f0c164005c51b536a8020020315eab802201cdceb72895f724015bca4155f2be827924db9fa11bade42705b50bee780ca836a916cad9caf59831c0808aac07d4d4400a480380000503209003823, 0x70e6ba20a6d0242dcefd6c0160100c5aa0440b9e4909af052c0312176603044d0d32a01800007b536a8569df2ca2dc70b6a2a5469e482200001400c0a91e5f01000000e006b356e920048000070020480780e8a4f1ab700e, 0xad802c0101805e01a29bedaf846e2e109018f24632261d75a80899506c226d902a744b3305e0576ec4ab101f000064120230080095a97088200ebc14b242eccd6089748412b501f5b20300000100f5a4b282041e2b6480da, 0x2408107de59209b46d3878826b80f9527936a86345344d5f0759c914cf3ddc08813b5aa4401132a08444db2054e896660bc0aedd8956201c000008070480640280ead25941020f15b2406d38735d10536de50243845b9df, 0x10de01680004831abe0ebad4044ca8f5112e88148000323696aba47700880001900e092be0042a4f24632261d6724533cf7702204ed6a910044ca8f5112e880f80000201c1201900a02c0200203003ab48adad877cb28b7, 0x5b31725a86f05a0000380500209011c8f41e0480580e8a277cb28b7bcb2406d26d9375b2298ad88207c17822ad4010531c9af8319c502905b0124419d1084101ead98b92d43782900006402801017146b60043591a4151e0, 0x1b526e29c4103e0bc1156a052f248782d022030ca8217af6c8a1acc1224e80600004801c0080504602e28d6c91e83e4826d3be2dc0902979248407165bca36a4dc5315b1040f82f0455a8020a63920b60248833a2108203d, 0x324494168004468be6e82900002c0181f32a1f408a2345f3740f80000a064058320080080c5480ae045b2821bef6cab02cc2864e84881f0000040282400e0640900e016010010188a323c56d6c3be5945b8e141f7964826d, 0xfb520042c356a134b803c5b20c8000235804550aafebf80ec00019046090018023dc6a571dbf48c0c8e0afea9027c3ed4e0d01241d0000326a6dfae35f0b40c202609b7395f4790640001187d0522466ea2e4425357f2ff, 0x460c81d00300470d7b91559e9183e96e30ab02a454db9cb7c89afea9c38027299036000118320060097c2d03705b8268261dd5200d94702eb640b80003209ad9dce57d1e41300003208c1d003004060d4ae30656fd2303b, 0x484c86c00252c1b2a7246a90bf81a0185862e48da061226489d026b42c51b5b6c12c0ec000190495cabd932ae8cb5dc02639211a253d47844cc2b44fb0b7781300046d5cabd9321b0f35c03c24128299e23192609800019, 0x83268219df2ca2dc2340f70f150e4bb8ada1106322604c000df5682cf5b5e7844000cf22b45e96177ac6043001171cb45e2f8104000240315216180300450ed08919bac6cc913a39369a01a093eee0e1c1a007800011819, 0x49641df8608aeee2b838151c72420800ac495e95585b0d3a933d8b9e068c198000495d0990d852c09977e1c8b8dade105604c00011807048066ba097bef5cabd8d806609abfda68eacf2be57d412849355949535d80514b]
private def sub_c_0_7 : List Nat := [0x49616c30919da818a1da3066bbd022a94a08241d833000a226203b0000922e31b8967241980000ea583654ea90919600181b04cabd83b0795d2fb8974ae0989d091ac4c48198960ac9453fa817f61058a8b704c00003819, 0x2e0c8011c35ee0556796e0064543e9855be06d4b06c48cb009daa039ead5c82d933a09aa70a1a90bf80c2c36240ccc913a07731ce81c9552b748dda165b159dc3cd0660000c0030fb521618023244ea152062867ac1d800, 0x2ab3cb700322a1f4c2adf036a58362465804ed501cf56ae416c99d04d53aa42fe0682840c2c3b0a0ceb15243244e81da733a0aa48da06079779f9ccf2660cc00024032676639c95bb6862b32d79aee01e0000460900c83a, 0x5ee0556796e0064543e9855be06d4b06c48cb009daa039ead5c82d933a09aa75485fc06161896076246b1206286c481e2ef8b8c6e259c90760010203cad25960383c00158a0b2075213a81e0000460641d017064008e1af7, 0x914b056b2cbbf0e1926d6246c0a062020ec000190460c801017386b3cb72b55ee6156c99d0060e88a87d72006c0aa960d8919602df276a80e7dce1c153850a990660eda4965348d4c198000460641203a02e0c8011c3, 0x2e06c190023860554b2f70060e88a87d59e5b95ab9030ab64ce97b69215ac2d965be1b1232c0276a80e7826a9d5217f034142061618b984e7256eda17bb6509983c236aa6c09d071cdd139834000065ea32db02ee1c003c, 0x5fcb240aa7024a1fc0a8000460900c80206405ce1af70360554b06c074919602cf2dc00cc2adf276a80e79150fb5217f018586ad56cb9033a0981997b6921581dc27068726b4bcd5baaa5dc5a1236cb40a8000460900c833, 0x32032d497cb540480700b0080080301f02a0202b8842ecd958d81c4ab7dc5300fac0d26c83c6286680159a2072245cb067bcaebc7ebac00c0000c80504602c02003030410ca87da1a5aae0c71a945ad622a00520b4c514d, 0x2ec15c0e0270720ac0300000a01c0081900c82ac0d69017146d560fae1640300040056b1dc3e477f5b8d451305749013c0006c030000070320480600601e22017bb8c180180000100e83c1010c2cb6400780000a09003801, 0xa02cefd6c8ab14ed501200001ab900f0002b81280e0000189900c00001abd80b0000900280700202c02006b42bbdeed69ad803e3ac904da0180000500e0040580e00c82ac0d690c1146c85aa2f96a707d7001807c0a808, 0x3080200001802a00c9ea1502e05c0001932b7056829b03e07c0002302c27c3e9f8592918c1aff5ac8540f800024062a408902ac4ab101b0220200e00000a03c059dfad80a9a660bc0aedc0d80004606580accb640540000f, 0x14058245df5b0128048eb6841280000c3601000000e02c0280c00283d09566379642b61df01c48401804024071e4d7d32a1f6d540c21a5c81481101005c0002403208c0c0150042e4018082d41f6e081f09e05d6baff, 0x560000380b01e064ded6e8a8a24ca8f52ecd99d9d6f08eccc158000180041200501609b0aaef008f164dda121b0323a9bd04e0001200501601c060015df6a8be5a904a078025a18ea6f6bd026c1f79413000c351d9c4026, 0x18c0ad61d141240fc4bca9aed268050370583d4e499507d0b1a280a0000800580501803c1180100e018120273cc79de356e8a8318136156e65cabf1665de2b9c31a0869030305ff81abeed082ba27582360973932a41bc9a, 0x4060efd6c8eb434a19951235200a93a0362262acd2b5406c000050160917780aad8094570048eb684050000400140580c04600403806032090078265de1830a8273cc79c5716678ce19b9d6e5f77fcd01728a90361a57e, 0x32b44c5b9653be0280896ab826722e31f07a25c1aca93922063602b0000900380f00c080060b72ca77c0556a052089938318a825c745a0b5495e95025726e19cc90923eda81280001e030009aa21a150b902500003c0280b, 0x2f80bb07c923400e61a01f00001c00819040032c41e615ceb1e311b6e6da80e00001c0100d81b0000900c823030008018b9036070ca87d164780128150225aae081f05758aef8ee5fe4f40d8000320800302300201c1200f, 0x23e4344b8102e1295cc35a01000161d0d32a0515101ab437de8482523edcc1c365ae425d9647378cfec08010000656d4a526d40946c36504a0015085904a000030200180040380f00a02cca81b014eb1aa5e5c2a24084daa, 0x1004410995625589d7bacbcb854485aac1f110080080015cabd97cb555c2bd1a0bfee26490b14d51552d889020000120190400180600501608c0081802a0085c81b014020cab12ac54909d01f236ebde136a6280d833943, 0xb523a24de1578a435b9c0c0606f45356a1cf14e52897ac08f28693f32a0a844808000090060010320800380f00606c05008a915a8ca87d04543414bc28bc46ed53ac925794040000320300082000e0180101803618005015, 0x2fb7fe8a8927a8e704d81400004eb720a0f9606d051ba70f245b9e61b49a95101ac337fecb0d81fcd8eb508c587454493d469a26f0581100001405801bed26c0800001406c0e004010020000240460040300c00a02c0d808, 0x3c11d5ccb9c102f668fd21c0b2beb538c76c0340b14672ea6d4bcdd2100340057a3ccb0defd8e02800009d6e4141f2c0a09b4146e9c3c9af47986d26a4daa880d0116be3aeb50145874344647567915659bf40220005b9e6, 0xa374e1e49e66797dad48134141f2be195af46f3128da54406affd147705080a0b2a1a7823aaef102e58068d81fcd35d3e0b7b35aa8fcafa43814068000275b83e195b4146e9c3c9af46f0f30da4d49b55101a2fb866ffd0d, 0x1e0800600600a02c03817010936b4a0a41209c085aa2f96a41732c925861a191f1b4ec5b500921296c06889012000cada0add46e9c3c9af58953526d76386504c0c23e044a100d7940340026aafb86536a0981847ed056e, 0x172038000090040080000900600c0000701200406008b20f1417b7301a000048040080000600100e03cf31e701cf1ac8060add152d040d4140280e00900005c0400800002c0280c010826b4809b105980f40c9235f404000, 0x5f4f85380f10040000280b0120440080c00c064100c641f26d0940c21a5c8d5619a903d5fc3a112e109918110000240c0110000200380c01e064100b72ca77c1780a6e75b6b73878a83a2d036a0a846dd600a00000802024, 0xa9027cbc9e12081f54db9c5b25e0ce0910040000380800202406019016014100240080080182301a02907c9b42503086812af807474172accf91dc0b73bf5b090bc92ca46e2e4c1746424758e756a5c0089040fa1016c828, 0x70c83c0180001602402804048036b60025df6863a80200001c0401901e01405809018018120010060381002301a02907c9b42503086972c3303ab33e47706a80957c2ca074740026297dc4b85c4af171d1d2a1d639e52d2b, 0xe00406590002000015690040000180b00801407e1800a0000120900a0000120a00800001daa0060000100902000c000010100300380f032080015aab5209801d9005edceb736a92446ef2bac00400010002b525f0b280a, 0x2801008064040070f800400001adc0040000301e01c0200192400400002]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 3245 98 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
