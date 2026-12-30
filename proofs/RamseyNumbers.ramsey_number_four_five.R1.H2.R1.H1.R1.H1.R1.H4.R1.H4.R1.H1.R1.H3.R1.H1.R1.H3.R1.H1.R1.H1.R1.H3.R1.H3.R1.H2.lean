import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true), (43, true), (85, true), (113, true), (99, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x6e04b0005e04b0003e04b0003d04b, 0x5e14b0003e14b0007c04b0007604b, 0x7a24b0006e24b0003e24b0006e14b, 0x7644b0007a34b0006e34b0003e34b, 0x43063000130630000b06300007063, 0x4506300025063000150630000d063, 0x31063000490630002906300019063, 0x1001b18b000700630006106300051063, 0x1800f38b1001b38b1c00f28b1c06518b, 0x494710003d47101801b38b1802738b, 0x556710004967100041671000554710, 0x4d8710004987100041871000358710, 0x55a710004da7100049a71000558710, 0x55c710004dc7100049c7100041c710, 0x4e0710004a0710004de7100049e710, 0x566710005e4710005a471000560710, 0x554810004d481000494810002d4810, 0x49881000556810004d681000496810, 0x4da8100049a81000558810004d8810, 0x55c810004dc8100049c8100055a810, 0x5a481000560810004a0810004de810, 0x5e68100056681000526810005e4810, 0x5d491000594910005aa81000568810, 0x41891000358910005d691000596910, 0x5da9100059a910005d891000598910, 0x59e910005dc9100059c9100041c910, 0x5e6910005e4910005a4910005e0910, 0x556a1000496a10005aa910005e8910, 0x5dea100059ea10005d6a1000596a10, 0x5aaa10005e6a10005e4a10005a4a10, 0x5e6b10005e4b10005a4b10004a0b10, 0x55ac10004dac100049ac10005aab10, 0x4e0c10004a0c10005dac100059ac10, 0x5e4c10005a4c10005a0c1000560c10, 0x59ed100049ed10005aac10005e6c10, 0x5aad10005e6d10005e4d10005a4d10, 0x4a0e100055ee10004dee100049ee10, 0x5e0e10005a0e1000560e10004e0e10, 0x5e8e10005e6e10005e4e10005a4e10, 0x5e5010005a5010005e6f10005aae10, 0x5e931000569310005ab010005e7010, 0x5946180055461800454618005ab410, 0x556618004d661800456618005d4618, 0x5d861800558618004d861800458618, 0x4dc6180045c618004da6180045a618, 0x45e618005dc6180059c6180055c618, 0x5a461800560618004e061800460618, 0x5e66180056661800526618005e4618, 0x5aa618005e8618005a861800568618, 0x5d4818005948180055481800454818, 0x45881800556818004d681800456818, 0x4da8180045a81800558818004d8818, 0x59c8180055c8180045c8180055a818, 0x460818004de8180045e818005dc818, 0x526818005e4818005a481800560818, 0x5a881800568818005e681800566818, 0x5d49180059491800454918005aa818, 0x458918005d69180059691800456918, 0x59a9180045a918005d891800598918, 0x5dc9180059c9180045c918005da918, 0x5a091800460918005de9180045e918, 0x568918005e691800526918005e0918, 0x456a18005aa918005e8918005a8918, 0x55ea180045ea18005d6a1800596a18, 0x5e6a1800566a18005a4a180059ea18, 0x5e0b1800560b1800460b18005aaa18, 0x5aab18005e6b1800566b18005a4b18, 0x59ac180055ac18004dac180045ac18, 0x560c18004e0c1800460c18005dac18, 0x5aac18005e6c1800566c18005e0c18, 0x5a4d180059ed18004ded180045ed18, 0x5aad18005e6d1800566d18005e4d18, 0x59ee180055ee18004dee180045ee18, 0x5e0e18005a0e18004e0e1800460e18, 0x5e6e1800566e18005e4e18005a4e18, 0x5aaf18005e6f1800566f18005aae18, 0x569318005ab018005e701800567018, 0x51452000454520005ab418005e9318, 0x518520004585200051652000456520, 0x51c5200045c5200051a5200045a520, 0x5a852000526520004605200045e520, 0x596720005d472000594720005e8520, 0x5d87200059872000418720005d6720, 0x5dc7200059c720005da7200059a720, 0x5e0720005a0720004a0720005de720, 0x5e672000566720005e4720005a4720, 0x59492000454920005aa720005e8720, 0x5d69200059692000456920005d4920, 0x45a920005d89200059892000458920, 0x59c9200045c920005da9200059a920, 0x460920005de9200045e920005dc920, 0x5e692000526920005e0920005a0920, 0x456a20005e8920005a892000568920, 0x45ea20005d6a2000596a2000516a20, 0x460b20005e8a20005a8a200059ea20, 0x51ac200045ac20005e8b20005a8b20, 0x5e8c20005a8c2000460c20005dac20, 0x45ee20005e8d20005a8d200045ed20, 0x520e2000460e20005dee200051ee20, 0x5a8e20005e4e20005e0e20005a0e20, 0x569320005e9020005a9020005e8e20, 0x49462800454628005ab420005e9320, 0x458628004186280049662800456628, 0x45c6280049a6280045a62800498628, 0x4a0628004606280045e6280049c628, 0x5e662800526628005e4628005a4628, 0x454828005aa628005a862800568628, 0x496828004568280051482800494828, 0x518828004988280045882800516828, 0x45c8280051a8280049a8280045a828, 0x49e8280045e8280051c8280049c828, 0x526828005e4828004a082800460828, 0x5e8828005a882800568828005e6828, 0x516a2800496a2800456a28005aa828, 0x51ea280049ea280045ea2800556a28, 0x45ac2800568b2800460b2800568a28, 0x460c280055ac280051ac280049ac28, 0x45ed2800526c2800520c28004a0c28, 0x45ee2800568d2800526d280049ed28, 0x520e28004a0e2800460e280049ee28, 0x5e8e28005a8e2800568e2800526e28, 0x494730005ab4280056932800527028, 0x556730004d67300049673000554730, 0x558730004d87300049873000418730, 0x49c7300055a730004da7300049a730, 0x4de7300049e7300055c730004dc730, 0x5a473000560730004e0730004a0730, 0x5aa730005e673000566730005e4730, 0x596a3000556a3000496a3000456a30, 0x5a4a300049ea300045ea30005d6a30, 0x4e0b30004a0b3000460b30005e4a30, 0x45ac3000568b30005e4b30005a4b30, 0x4a0c3000460c30004dac300049ac30, 0x5e4c30005a4c30005a0c30004e0c30, 0x5a4d300049ed300045ed3000526c30, 0x49ee300045ee3000526d30005e4d30, 0x4e0e30004a0e3000460e30004dee30, 0x5a4e30005a0e3000560e3000520e30, 0x5a8e3000568e3000526e30005e4e30, 0x5e933000569330005e5030005a5030, 0x596a3800556a3800496a38005ab430, 0x5e4a38005a4a38005dea38005d6a38, 0x560b38004a0b38005aaa3800566a38, 0x566b38005e4b38005a4b38005e0b38, 0x4dac380049ac38005aab38005e6b38, 0x4a0c38005dac380059ac380055ac38, 0x5a4c38005a0c3800560c38004e0c38, 0x5aac38005e6c3800566c38005e4c38, 0x5ded380059ed38004ded380049ed38, 0x5e6d3800566d38005e4d38005a4d38, 0x59ee38004dee380049ee38005aad38, 0x5a0e3800560e38004e0e38004a0e38, 0x566e38005e4e38005a4e38005e0e38, 0x5e4f38005a4f38005aae38005e6e38, 0x567038005e5038005a503800566f38, 0x5e933800569338005ab038005e7038, 0x516a4000496a4000456a40005ab438, 0x51ea400049ea400045ea4000556a40, 0x5a8a4000568a40005e4a40005a4a40, 0x5e4b4000520b4000460b40005e8a40, 0x5e8b40005a8b4000568b4000526b40, 0x51ac40004dac400049ac400045ac40, 0x560c40004a0c4000460c400055ac40, 0x568c4000526c40005e4c40005a4c40, 0x49ed400045ed40005e8c40005a8c40, 0x568d4000526d40005e4d40005a4d40, 0x49ee400045ee40005e8d40005a8d40, 0x4e0e40004a0e4000460e400051ee40, 0x526e40005e4e40005a4e4000520e40, 0x568f40005e8e40005a8e4000568e40, 0x56904000527040005e5040005a5040, 0x456a48005ab440005e934000569340, 0x59ea480045ea48005d6a4800596a48, 0x59ac480045ac48005e4b4800460b48, 0x45ed48005a0c4800460c48005dac48, 0x460e48005dee480045ee48005e4d48, 0x5e934800569348005e0e48005a0e48, 0x566b50005e4b50005a4b50005ab448, 0x5e8b50005a8b5000568b50005e6b50, 0x566f50005e4f50005a4f50005aab50, 0x5e8f50005a8f5000568f50005e6f50, 0x5a5058005ab45000569350005aaf50, 0x5e70580056705800527058005e5058, 0x5ab058005e9058005a905800569058, 0x5a4d60005ab458005e935800569358, 0x5e6d6000566d6000526d60005e4d60, 0x5aad60005e8d60005a8d6000568d60, 0x56706000527060005e5060005a5060, 0x5e9060005a906000569060005e7060, 0x5ab460005e936000569360005ab060, 0x566f6800526f68005e4f68005a4f68, 0x5e8f68005a8f6800568f68005e6f68, 0x5ab468005e936800569368005aaf68, 0x566f7000526f70005e4f70005a4f70, 0x5e8f70005a8f7000568f70005e6f70, 0x527070005e5070005a5070005aaf70, 0x5a907000569070005e707000567070, 0x5e937000569370005ab070005e9070, 0x5ab478005e937800569378005ab470, 0x9906201005ab480005e938000569380, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620109946201, 0xa9882010a188201099882010b946201, 0xbd622010b4e22010b9882010b188201, 0x99ca3010ac8830109c883010bda2201, 0xa48a3010b9ca3010b1ca3010a1ca301, 0xaa0c40109a0c4010920c4010ac8a301, 0xac8c40109c8c4010ba0c4010b20c401, 0xa49040109c904010bd4c4010b4cc401, 0x9a4e5010bd504010b4d04010ac90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4d25010ac9250109c925010bd8e501, 0xaa5060109a50601092506010bd52501, 0xa49060109c906010ba506010b250601, 0xbd906010bd506010b4d06010ac90601, 0xb4d26010ac926010a49260109c92601, 0xa25070109a507010bd926010bd52601, 0xb4e27010ba507010b2507010aa50701, 0xac9280109c928010bda27010bd62701, 0x6a88311062883110bd528010b4d2801, 0x6ac8311062c83110828831107288311, 0x628a311083c83110734831107308311, 0x62ca3110828a3110728a31106a8a311, 0x734a3110730a311072ca31106aca311, 0x73543110a314311073143110834a311, 0x73163110a4143110a3943110a354311, 0xa356311073563110a31631107b16311, 0xa3d83110a3983110a3d63110a396311, 0x628c4110a41e3110a41a3110a39a311, 0x730c41106acc4110728c41106a8c411, 0xab1441109b14411073144110734c411, 0xab5441109b544110835441107354411, 0xac1441109c144110ab9441109b94411, 0x9b56411073564110ab1641109b16411, 0xab9841109bd641109b964110ab56411, 0xac1a41109c1a4110ab9a4110abd8411, 0xb3145110ab1451109b1451107314511, 0x9b5451108354511073545110bb14511, 0xac145110bb945110b3545110ab54511, 0x73565110bb1651109b165110b414511, 0xbbd65110bb965110b3965110bb56511, 0xbb9a5110b39a5110bbd85110bb98511, 0x73146110b41e5110bc1a5110b41a511, 0x73546110bb146110b3146110a314611, 0xa3946110bb546110a35461108354611, 0xbc146110a4146110bb946110b394611, 0x73566110bb166110b31661107316611, 0xb3966110bb566110b3566110a356611, 0xbb986110b3986110bbd66110b3d6611, 0xbb9a6110b39a6110bbd86110b3d8611, 0x73144190b41e6110bc1a6110b41a611, 0x9354419083544190735441909314419, 0x931641907b164190731641909414419, 0x9398419093964190935641907356419, 0x628e5190941e4190939a419093d8419, 0x62ce5190828e5190728e51906a8e519, 0x730e51907ace519072ce51906ace519, 0x7314519083ce5190834e5190734e519, 0x7b16519073165190835451907354519, 0x73547190a3147190731471907356519, 0xa4147190a3947190a35471908354719, 0x73567190a31671907b1671907316719, 0xa3987190a3d67190a3967190a356719, 0xa41e7190a41a7190a39a7190a3d8719, 0x82906210729062106a9062106290621, 0x7ad0621072d062106ad0621062d0621, 0x83506210735062107b1062107310621, 0xab1462109b1462107314621083d0621, 0xab5462109b546210835462107354621, 0x731662109c146210ab9462109b94621, 0x73566210ab1662109b1662107b16621, 0xab9662109b966210ab5662109b56621, 0xac1a6210ab9a6210abd86210ab98621, 0x73548210ab1482109b1482107314821, 0x9b948210ab5482109b5482108354821, 0x73168210ac1482109c148210ab94821, 0x73568210ab1682109b1682107b16821, 0xab9682109b968210ab5682109b56821, 0x9c1a8210ab9a8210ab9882109bd6821, 0x729272906a92729062927290ac1a821, 0x72d272906ad2729062d272908292729, 0x735272907b127290731272907ad2729, 0xbb147290b3147290731472908352729, 0xbb947290b3547290835472907354729, 0xb3967290b356729073567290bc14729, 0xbb987290b3987290bbd67290b3d6729, 0x73149290b41a7290bb9a7290b39a729, 0x8354929073549290ab1492909b14929, 0xab9492909b949290ab5492909b54929, 0x9b16929073169290ac1492909c14929, 0xab5692909b56929073569290ab16929, 0xab989290abd692909bd692909b96929, 0xac1a92909c1a9290ab9a9290abd8929, 0x729283106a92831062928310ac1e929, 0x72d283106ad2831062d283108292831, 0x735283107b128310731283107ad2831, 0xb31483107314831083d283108352831, 0xbb948310b3548310835483107354831, 0xb3968310b356831073568310b414831, 0xbb9a8310b39a8310bb988310b3d6831, 0x73149310bc1e8310bc1a8310b41a831, 0x73549310ab149310a31493109b14931, 0xab549310a35493109b5493108354931, 0x9c149310ab949310a39493109b94931, 0x7b16931073169310ac149310a414931, 0x9b969310ab5693109b5693107356931, 0x9c1a9310ab9a9310ab989310ab96931, 0x6a92839062928390ac9a9310a41a931, 0x6ad2839062d28390829283907292839, 0x83528390735283907312839072d2839, 0x73548390bb148390b31483907314839, 0xb3948390bb548390b35483908354839, 0x7b16839073168390b4148390bb94839, 0xb356839073568390bb168390b316839, 0xb3d68390bb968390b3968390bb56839, 0xb3d88390bb988390b3988390bbd6839, 0xb41a8390bb9a8390b39a8390bbd8839, 0x73549390a314939073149390bc1a839, 0xa4149390a3949390a35493908354939, 0xa356939073569390a31693907316939, 0xa3989390a3d69390a3969390b356939, 0xa41e9390a41a9390a39a9390a3d8939, 0x73549410ab1494109b1494107314941, 0x9b949410ab5494109b5494108354941, 0x73169410ac1494109c149410ab94941, 0x73569410ab1694109b1694107b16941, 0xab9694109b969410ab5694109b56941, 0xab9a9410ab989410abd694109bd6941, 0x4210209c1e9410ac1a94109c1a941, 0x621020005a102000521020004a102, 0x5b902000539020004b9020006a102, 0x5c102000541020004c1020006b902, 0x421820006e1020006d90200064902, 0x621820005a182000521820004a182, 0x531820004b182000431820006a182, 0x4b9820006b182000631820005b182, 0x4c1820006b9820005b98200053982, 0x6d982000649820005c18200054182, 0x5ba0200053a020004ba020006e182, 0x64a020005c202000542020004c202, 0x53b020004bb020006e2020006da02, 0x543020004c3020006bb020005bb02, 0x6e3020006db0200064b020005c302, 0x64b820005c382000543820004c382, 0x4a10a0004210a0006e3820006db82, 0x6a10a0006210a0005a10a0005210a, 0x5a90a0005290a0004a90a0004290a, 0x5410a0004c10a0006a90a0006290a, 0x6e10a0006d90a0006490a0005c10a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x6e18a0006d98a0006498a0005c18a, 0x5c20a0005420a0004c20a0004ba0a, 0x4c28a0006e20a0006da0a00064a0a, 0x6da8a00064a8a0005c28a0005428a, 0x5c38a0005438a0004c38a0006e28a, 0x5c212000542120006e38a00064b8a, 0x542920004c2920006e2120006da12, 0x6e2920006da9200064a920005c292, 0x6db9200064b920005c39200054392, 0x6da1a0005c21a0005421a0006e392, 0x5c31a0005431a0004c31a0006e21a, 0x4c39a0006e31a0006db1a00064b1a, 0x6db9a00064b9a0005c39a0005439a, 0x5c3a2000543a20004c3a20006e39a, 0x4bb2a0006e3a20006dba200064ba2, 0x4c32a00063b2a0005bb2a00053b2a, 0x6db2a00064b2a0005c32a0005432a, 0x5c3aa000543aa0004c3aa0006e32a, 0x4c3b20006e3aa0006dbaa00064baa, 0x6dbb200064bb20005c3b2000543b2, 0x9cc000009b4000009a40006e3b2, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xab400000a8400000a7c00000a74, 0x101400000ffc00000ff400000abc, 0x105c00001054000010440000102c, 0x10a40000108c0000108400001074, 0x1104000010e4000010d4000010bc, 0x113c00001124000011140000110c, 0x11840000116c0000115400001144, 0x11ac000011a40000119c00001194, 0x11f4000011e4000011d4000011b4, 0x1234000012240000121c00001214, 0x12740000126c000012640000124c, 0x12940000128c000012840000127c, 0x1324000012d4000012cc000012ac, 0x13440000133c000013340000132c, 0x13640000135c000013540000134c, 0xf5000000ee000001cd0000136c, 0x38d000002ad0000015d0000023d, 0x31e]
private def sub_c_0_0 : List Nat := [0xc3175ae7800b9d85aee5d5b9c002e761cc37752e7000b9d85f0edd3b9c002e761cc3774ae7000b9d8670d5d1b9c002ee616b9d742e7000b9d8670d5cfb9c0030ee17b9d738005dcc35776ee000c3b85eee5dc0018316b61e, 0x7cda81fb3014ada1381fd3fece9a93572ac1a99234b6cd7402d5d26cadb9aa04055cca9ac231186d8190822044001abb59587745b0347462ab9ac5d2000b0cb8b606568c6e8800692d90e1dd000173f0c5cebaf738005ce, 0x2e4ce4003496c8710d5800c3b85ee7e1807cda9b403f4e0cc01135665c558ac33a686cc9570de6c8d1194945382cd47b134666658b8b613561a87cb6c69ccd82d1a567a4d00034b6c4694d5b393560030ee17b9f862ee616, 0xc3173c9a33107ed31b3b6a6d29c4d5b2f0b0291b11fc400ce9acb612aac8d61ac56c6db4202af1c2c89ac171184c8562800c2f8630edcf268cc41fb6a6d29c5b3b4c65e291b132d2aa569a2b3367237ce23266c4001b2344, 0x2b4d0da216f6a6d8c201fe658380003576b08c0e2000c2f8630edcf6620fdb53694e26ad97858388cd4701fc65a554ad34566637c70000c2f8630edcf6620fdb532f148ce9ab955460c8d958e01f2db5a316f1c00030ee17, 0x6d47f5b41ff6bad7d980a569f76aedb3f2b0c91b10c3352c9ae98006bccacb7b6200185ee7e18268cc41f0540d4d9962800b9f8601f8556ce4d0005cfc3b8630b93458acc59783f698d9db4b6a0b09c4d58e03887f196955, 0xbaaca9b1158bacc91b70de1866fd92b266a279992800c2f862e7e1d6620f9b51fd6d07fdaeb306cc1b9afa7014a561b132446230dad32155a5bdb25d60001002bb65baa001aeb5a6768c5b15d400185f0c5cfc3b7399883e, 0x6643d99db4645e2fd95b3332c38000617c3173f0eb3107cda9b4158660151b306e4e0296eaaae1bcca9b232945e6fce0b2b69c5147b3351ec0030ee18c2f73c70134662cc01f0546cc1b9b436a14ab14fe9ffba6d7daedd4, 0x6c2d50e22af382002e7e1dc3185c7b36807ccc41f9346d2d0d0015565a3d8005cec3b862e78e0bb07f9b483f3fed599715668636cdfb291ec002e7e1dc3185c7013458acc1988a507c151b53686cc1b992b5665cd84ab158, 0x65cd84ab06e686d982a0f60018770c617b9e7041f934698d9db4b6a6869c41f155356cbd96b2368c290201fc658d65579c46b0d846117164271000617c31876e7b636d00f99883f268d31b3b696869c4aa9ab65ad19619fc, 0xc2f73f0c61d1ec711b1b6807ccc59783f148d31b3b694e26ad6196f6c2cad18325001876e7e18c2e7041fb696d455c1f32c65e100e2000c2f73f0c61d6620f9b51ff2b0cb8e0800c3173f0ee171ec704e23306620f9b51ff, 0x1ecceda98e0bb00fc9a34c6ceda5b53574e255c1f1a6356cbd6196f148101b0b21656c8810020001862e7e1d1ecc95931fe382da41f8f600185ee7e18c3ac95178f66c6da01f33165e0fc5234c6ceda595a712de6ad93000, 0x1ec002e7e1dc3185c7b353676081b403e6620fc9a34c6ceda5aba713f86ad96b5a2de554ad34468aabc10000c2f73f0ee181eccec70020660cc41f36a2b0c919702258a1506ddd66ccdb83702000173b0edcfc3185f0de1a, 0x688da13836407ecc2ea8572e2d14d5800c3b862e79341ec0f9b503f1c0c91970db0445bc005cec3b85ee7e181ec0f9b503f660da0705d8bb2d58111fd3feb142a5db6cccfc375d66dc4d000617b9f8601033165e0fc2c367, 0x404d15736407ecc0705d8674d10d5b201bcca4a2b35044169b33391f2cf59b1a50400030c5cfc3a3d81f3686d45bcac1ab6540809a2ae2acd10112706c8d14b8b656c27f811000c2f862e7e1d0404d1570f607cda8b7956, 0x656088aab692b4308360406c615da2858690d6d000c16b8cceec0251b4ca070000658c88608c2000cb5918c2044002e761db9f860705d81ec0f9b503f2680806d9bf652080005cec2f862e7e1d1ec0f9b436a2de560ab270, 0x44568610406c6d202c05768e5cdb23493803080061dc3185c105cfb9cda81f32f6621b05206b6d2c85958222aa568610406c615c7033c46030c60b5d66ecccd35d818600010618c2f73f0edcec39865b503e65ecc452321, 0xc3b8630b820b9eda81f33165e160610c30d6da538b47678654b98e0400d91a4b5e66ecb46e1442aacc99434517a2f06d0001783685e0001b62f1ae0bc000080a29736923800061dc3173f0b820186da81f32f6621b1b4a71, 0x6a6d8c9a1fe658d7ccb1fc65a4d0002c36a6d8d180403fccad961712680030edcfc3015da9b63080da41f9ff65c3e000617c3b73f0c32a65e0f9b536807e7fd970f6001862e7e1707ccbd988a41f0c88b895a6560886d800, 0xb9d8730c9735883d87c33007e155b4b6a67c0f89a16f400cb4ad172644d55b00dd1c27f999334651760128250000830be1dc3173d9803f6d40f835b2c32c5c596b5f3f85bc00020c2f8770c5cf6600fdb503e6d21b435ac4, 0x6402f89a00004185f0edcfc30b10b98252683e19783e0a8da9b303f0d4cbaeb025001876e7e18c2e080ca173588cc0b7b2207e155b4b6a67c9c50003e65acbcb91346c0374ff33435050d9bb351f44d000020c2f876e7e18, 0x445699632218208800020c3b73b0bdcfc30095621340ae28da9b63642cad1822f17c1007d1c4664da6ec03f662ca41f05437ed99ae06a0dc3e5afb3634a28c00617c3b73f0c02065e0f852b6a6d0c859583f1f4c90ac32a, 0xd8da412b536c6100ff32c04a0030ee17c30082e78c36d40f99886b65eda5388581b4ab42bb64658c886d9731f48009b33e66ecb5941552e4089aab5238a699a7825001862e7e1d04185c128a36600fc36b696d4c859583e, 0xc3ada87c800c3ada46d8000da9c0518c118436800618b9e0f861000c3ada060800c2ecc451800c3173c1f86d0018770be1804173c61b6a07ccc435b69184094ad32d3f8801af35f2e20940061dc3173f0b8206d40f997b31, 0x3280030ee18b9f85c1016f6d40f997b310d8da59633c08015db19710018770b820b9f86061b6a07ccbd9886c0d6da53895a328cb4fe2006a4d75af8552e2d91af2306b6ab557b462de000102c426c0006d0db1f29c46d000, 0x3560009a1a826800010173350002e795634c0030bb3034a0030ee18b9f85c1036a07ccc5979940b030db4a7104acd4b8a0065a5119416f2e65c9a3b550ae385910570018770c5cfc2e080b8b6a07ccbd9886c6d2d4db19fe, 0x2b04d0d40406566fdb31c50b4d11a2b3a686d95182c3ba28bcdf80055cab5adac300173cfea300018602a1c500015c368a3184304d29ab0dc6feea9bf0001b4518c21826949b3536d67fd971a62680882036537e0030c06a, 0x64a0030bb2f646000d506d14630860a70696d9ae82c5000368d536445e0006d1aa6926fc001360ae1b4518c21829c0dfb2e6488c0ff8fa6bacd4d5b4b6ccd80e29c3354d60d50000403e87d0000ae1b4518c2182694529a6, 0x34a295a5b6638a16ae8231ba4cd00061dc2f860105cf6d40fd98368080cc5380540b4db1aa06a3fcd2d955d02b055d6232e68ed4db01fd55c8c5ac23100055c51b230da30cca19564ac980026f080694368580aed1db22ad, 0x588710ff1c40009bc610f90da560d2b2e460cd0d586e6ba8c59c9575880030be1dc3173c103686d40fd98040662295383660d41b9aa1fe654560abb2e68e7f5aedd4588ab9b2157000080b85d665cce4000c21f21b597230, 0xb9f8601061d662cbc1f8a40d8da5b53214e2d25b22ad38437db1b2708037c0022f55acd0001bf45e1b56293434a28d6206e64c001b2b4a384b100006d14630860a7034a710201571ec4d2e82316961b89a00064c710e2000, 0x34a28c3717000185f0c61db9ecc41f36a6d09c1923292b0559a18221bed24a2822001876e7e18c2e0806f83e0a8da9b436607e9c035330692d905286e55a70990b2b69410193b536765c2eb32e1be0005f1c1640c9c00617, 0x6a4c81ab000698c9ce2352000c9da60406a20019f34a698000dfa2f6c6d20e034a0008bd93b3a1843e46086d64c710d2aad0441019eb2067c000100f767a00051b23672ce8000200d8ce4001bf45e36d6217064e00036ac5, 0x694d280022f3546fce235b2e21b562b2634a28c2d2ad1846ada336b66c37ca235b0008bcdf9fe6a6ab5930f91863090032d650511ad8006b0cd1acb5a000d49a33590008bd57b5800009436b2634acd01135126ad59ab800, 0xc9d00362000d31939fe6c2001adb546bc0019d34a6b6001179bf2e036c7c8c32de5c4ca0c240070051b2365ace4a23486a01007db2269400193b3a67400117b4a6743087c8c10dac98e21a555a0882033d640ce80035b, 0xbfb74eea000a8350181303b6174c005d1c18c0a9dd35622ba6add32624bae9cdd200149e9bae9ba2001ad3676dc001b29966ce001179aa67c30c36ac564c28cd5aad1bedadb28006b4c99af0f96c2d89b1b5a000d49a0b63, 0x90d76aed800c3386cd1dda001771602c000152eebdd9000c618bdb6bae001179bf58a1b4519a50dcb10610c13881019013455a0899e8f6ba851d1c55e18b43a25164bac0030b5dc2c85900061ac3831462800b9e8e11c000, 0xc3f21a3f1d4bba0030c9d43a80030de1933065eaee1f00130a5ba13bba0030da1342600306535ba8592250c5191576ecd2caaad70d6ac056e2a23f4c290d2dccd99b0017715bab7001830628c8abb766aab5c35ab00544c2, 0x58a694518e30dc308d5ac41824d118840388991569c2044a619532069ecf4ff1ff6d6d7eeb4fbbb7438cddddbd82989bab796f1f8ce19b0018670d99c3380030b61926e4dc0061ac3629853000c19752ecd2caaab015bddd, 0x5140030b5dc2cf884005cf46e8dc006180ec1d8001bf45e591569c0c197b0628a656f42cda28f8fb2d49ba108678800061b420840006180401aeee800b9e5559e80037e8bcd50daa4d4dae95d1c18c0a9dd35622ba6ea06d, 0x9f6b0310e2218e6b5ae623c48750ce13b90d184d483cc4a2a41e000a4d2d577bd7444f521484fc4a0030da224440030b6192764ec001aa1b4d222f47d5de9267e6240006fd179c0368a3e3ee2300142e89a8ac440030e28a, 0x8fc748000bd1782f40022f354368df99b3287007c8c264628d9c8c31b65c50032d288d40b7b48080c887d8e33fd4da935d1c18c0a9aa6455aab9a38e066ecf5a2ddd69c654525d2a76c4574dd4c41576ecd2caaa1d91bab7, 0x51f6d0005dcc2d25a109612c20030de19340686d95b30016ced95b462f6c80061ac362c712800c3386ccf62400185aee161c40000dfa2f55a70174b02c1874b0fcba4212d547d0b18a6b6ae9d20006fd74b02c19204ed9d2, 0xa6b7529361f97589312a103e7016d9db4abb7651b9adc4d89e51a88c500030ce1c37189c0061db9f85f0c0206d40f99886b65e1b0ca3694e20959a8576c8701a7171400cb4aa96f55ad162fcd035b8980022f18a4dcb0c2f, 0xa76c46ea1d2c418a240e29c4876e5d0a6153555ae2ba18f436431bd0780030ce1c37a6f4005dc574ae800619c386d71480037e8bc7c8c264628d9cddd1b65c4ca1c06907f9aeaad2de80196b3d68ad3861aae68e6569b302, 0x1832f652aa58bd8cd800a6d4997483cbd94b01e0001b48bcdf83ca6d49ae899b2de3e4613231b6650e00a3672d2020322c18c0a9a971400cb59e8c355aab9a39951c0cdda2ddd3fcd745eb32256511a80fb1c6991a75d2, 0x46e80051b2365b3f19cb3d2887eda43336a07f87dcc0a1e2a4639340006fd17aae55a2a1aab5c1538a03693434a28d6206e152000718e458a6531462a0008bc6d2ae55a30cb7b3768e3831400004039072000a774d5889d2, 0x420840061abb83b8770000da28c610c14e06942d0226cc1b9623356923e87d0000da28c610c14e0d2db31c338b7419a9361f4d4d921c134cd0c9b00045e6a86d1bfc194eeae902ac34f4e02ad52ec986d8f91865bcb88c2, 0x3881007733b6407f810b6b3872f0596243e520a029adc4f3659200045e6fcca1360da28cd5b260443e8610c138869420320042dac3733b3fcd7cff9c269e16b0653bac35770f8a8904d70ed27a90b448de9c300186aee020, 0x35ad722f0a83a86709dc8534f305113d48521409b000c301d43a80037e8bcd50dac194da935d10794f57b5256234ed79554a97586ae99bba8add5d1343284d836a3864c69451cfc1f4708112901846ac3724a4bed3c60cfb, 0x4947ee6061f15388c63ccf26c001178da37e6a992536a4d7441e53dc18bda92b115e5552a5d61aba66cca1360da8e1931a51461687d1c2044a402c8c23561d43734f182711320406773ed901ff58188410cfc6d7429250c8, 0xc3e2a463b2456f43f14a97902c900022f55ac987c8c2146c8d9ce0cc4742d9200037e8bcd50daa6d49ae883ca7b8317b525622bcaaa54bac357592136380ab5930db1f25c461237146c8eeeb3969cd21321fe9f6d75604fc, 0x20552ccddd4380ab5930db1f230cb79711848dd000a3646cb6eeb3967a511a734868accda81fe1f6c914ba649f6b02605da4272165a9ad56f43c8100037e8bd56b261f230851ddd646ce46d971380d20ff35d69d8a8cde0c, 0xda28cd5b260443e8610c138869420320042dac3733b3fcd7cff9c269e16b065d1a7a7497352562354eb0e2aaba66f0f8a8386d715ba7aa151f8da3240006fd179aa1b58329b526ba20f29e9d25cd49588d53ac38a89b55d, 0xc5a000dfa2f328b14368a3356dad930fa184304e233b3fc694371c269f833159adc58ade5bc7e3398ac004bc9058931600045e651930fa0da28c610c1388cee8929e515372851f256f25f15800c38a794f00045e6fcca2c5, 0x3561b9a78c13881013233b6413ecff0211dcb01b5b24c578a716a88c5c6b7162b796f1f8ce0fa0006fd1799458a1b4519ab34a1b9930fa184304e233b3fcd7ce134fc1944a8529e56f2f0f921080b28ed9e2e00186b0e0cf, 0x4210d09b00037e8bf065d1a7a7497319b380ab54bb261f25bc6144b146c8c9bb39c471f64b19c204000df9aa1b48be9b526ba20f29ee0c3a4b9a92b11337752aed61a978a89b55320465036ac5470c98d28a31f4708110c2, 0x672841a44b53fcc90006162fe6d000616c324f49b000c197469e9d25cc408ca1360dab14d28a30dc408001bf45eb10cde0c3281b562b2634a28c2d1c2044164610c1388101a333b6407f810935a14c84da29032d1fa5b937, 0x644417065d107866c7d5d4a7a314531d2204a5d5bd0f2e0000dfa2fc197469e9d25cc66c811362c86d19206d64c5c051aad384b12410c226e304e233b88c7f9484bc96e8408100037e8bc6d8f92e2650611c052e28d91c97, 0x3a4c9156a97a1ec90001bf45eb10cd9940dac98d28a30b470811059184304e204068cced901fe26b2f3163214204dccb161860a419200037e8be9b526694b10e02ad64cd507c8c32de800610a3646cb59c944690d40200e3, 0xa6f4f58bb133a54969e2e61f4000dfa2f694b12935362e065036ac564c694518e30b40882c8c2356304e204068cced900f63fc0849a9a66bedad908bd32cccc82e0c07866c7d5d418a298812b7c40c901e00045f832e8d3d, 0x1b48bf061940da28c610c1388694200f664c3e8b853cc4695e7d62ba4ab9d7bd27a64c6552947b6b13288621c5c0011799bc186519331763149ea8af652051e85446c418ac0053ba6ac4311800c1974581317a6a5c00060c, 0xc600030ce1b3418bc0060ca7988e928cfa4f4dd738cf0008bcd50dac194969e6233281b4518c2182710d28401ecc998caa56276d68853dc4295d73c4c9f451eadd3262aba29c8cf001872ee61bc3433c758b192e2c4001aa, 0xba82c4ca06d1466959305a588308609c468c164110406404d5909966767f87b53cc4633d8bb18baf4dea8a579f451f184bfc5e2ccfaa2a80b2ef1263000186b0d8b3166000d55d762f832ea0eec430db179f54550165de24, 0xda28c610c1388cecff1a50803d9931c2c5d8c318d37a7b2f316317632a95899d23e487a92db5a20c0d09621a912da2614726f34295d5450aaea51cc14458b80061c50aa140022f328c9981298a1d8c40022f37e368d560c, 0x186b0e0cc1980030ce1c3646c8001bf45e6a86d62ec19751621940da28c610c1388cecff1a50803d993317632a9692d35b6b44173302607886a444c28f4ad5bcf73de93a5be300017b295d2b0006fd179aac1975162194, 0xba8ade93d37604a629ab18aa375a7ba4ea146c86603148b75cb244ac474ed820eec42a3313b7f0cc13abcd4f58c3f4bb3f75180030c04e09c0006d1aa37f4acd960cba9370faa5e94b3f26ea10580a325b55534e4de3ea8c, 0xbaf546eb4f749c9168528c97f8bc599f544921202937c495525328a5180006d1aa45e6fcca06d1466959305a694b10610c1388d182c822080c809ab2132c3d8d32c5356085b5b3b3fcd7c5eb3320a0f071e30ba34af0662e, 0x26ea871255394c84f1800037e8bcd50da3281b4519a564c169a52c4184304e23460b20882032026ac84cb0f634cb14d58216d6cecff35f17accc82e0cba80f071e2e2c82c4e1630a4f4dee8b025314ae9dd35c471295bb18, 0xbae59058ac40da28c610c1388694200f6676708a3e301dd88719553bbc3f319bf5c600030b5de2e98cc0061a1f83f00028a58144b1900037e6a917d2b58983311b17a6e95d885d7ba82c4ff4bfc5e2ccfaa2a90934602cb6, 0xc60001179bf35583292b17a6f49eebdd4c5c590ca06d1466959305a588308609c468c164110406404d5909966767fa95ab7a14a27184224212d9154b486d8871800045e6fd8bd37a4e65193289c5d832ea52b56ec62a8b10, 0x92d8d800527a6eb9f1a80037e8bf062c43281b4518c21827119d9fe34a1007b32638466d7b2f75deade93cb7a64c5d8caa53387bedad108fd8862614726f33ea9e32c6800117e2ec19750ca326a4ac5e93e30336a415bd0a, 0x17accc82e0cba838c1e62e5194f311e30c694ad5be35c6cc5f1ba8c0006fd179aa1b58bb065d4c694ad5be23588650368a3184304e233b3fcc98e131954ac4edad10a7b88573c4c96f1f89b9efabb5867ba38c6e000ce1b2, 0x35436b065d4588c0973a57a593e95bcb78fc6731b80045e6fcd50dac19751621fec583ea95ab79ee938f7cb7c68001179bf3281b4519a564c169a52c4184304e23460b20882032026ac84cb0f634cb14d58216d6cecff35f, 0xc5f8dc0022f37e6516286d1466ad93022694b10610c138869420320042dace134f518169a305926ac84cb0f634ccecff35f17accc82e0c18b574d6d614707fc7183cc698de9dd3562f75e93af0bb72fe4262fc68001179bf, 0x384d3c7183c518316aed614701d4d6e34a4b4a98bdd7a4f4df1bddbc70c092bd3c9f4c41562f22c8adea9cf758092a30ddac727523e9a796c841e942c09aa3000616c3250b1c80035436a9de23aa8b027e26cc700025fc84, 0xa553e95bd0a8fa6cb1a00045f75cca06d14630860b26c70c0a9e31055954e892c0bb6001178da37e6a8ca06d1466959305a694b10610c1388d182c822080c809ab2132c3d8d32c5356085b5b3b3fcd7c5eb3320b832ea1ff, 0xc760030e616c37864da93d33d0b31d00045e6fcd50da62f4de93994ac3832aea380da28c610c164c709625db9087871a53bc46bc136554a553f15d50a8fa6caed80035436a9b994ac3832aea38ba81b4518c21838d581257, 0xa6f76eaae3bc6ac092be34a554f27d1e156ec424250ac6576c0022f354368dfb17a6f49eebe0cba8b10ca06d146308609c4676c98e153bc474f3189705314ad5bcf749c916851b25151f66e9e14bc7ea4246d5818ea43639, 0x387364deab749c910f7c858fc7689dc6d8536cc1080037e8bf065db328c9a92d35c6aa968854aba8709623025cf4f067d2c626adeaac7e580752430cf0008bcd50da37e652b0e0caba8e2ea06d14630860b26384b118bdd7, 0xdab15931a514638c2d1c2044164611ab69e304e204068cced900f63fc7fc1093534cd7db5b2117a65999905c197514661f14c2a2aed616b88e13d5dba4b4d6a563554b443108cfa7a3e989d2ba79551604fc4d897f19512, 0x3651f23f1e219e001179aa1b46ff06525a6b8d6a55d4380ab5930f918428d91b39690d516253d1f4c4e95d3caa8a5e87ab79ee9392250b364a2a3f4dd3c49b12f9fb9071b56063a90b8e46780045e6a86d1bf078d2962194, 0x8daaded9c7d8524ed460003543698bd37baf832ea348c6ac092bd2aa793e9882b7aa71f5601d490a70c0022f354368dfe0cba870156b261f230851b23672d2162525a6b52b1a8cf604b9d2bd3ca593e989ab7aab88a85ac0, 0x37e08556b262de3e461323694b10e00a3672d202032220b832ea5dd6a87f9ae8c3400cb4a23501c6d381e61f14d5751b8cf62f75d52527a6f447109c3a7788f1c53caa85c16052b9f944d2f1bd51521a6c9db49c914f8481, 0xa23886268eec19750588f918428d91b3969144aef0fc26f8cdfa9362c92068980045e6fcd50da62f4df06623a785c295d3bbaf44477527ba82c5aa2c4c71551604fca26979454d948a7c26e4a3c538be02d120008bcd50da, 0x55ac987c8c2146c8d9c8c3694b11aa20065a511a80e32ded202032220b832ea28c1627f81e317baea929bd111dd88626946a278d581257a793e988164bb74aaa9ab75812d660213a26002ef0fcc66fd6ed80062ec98b7dd7, 0x1f4c4e95d3caa8add4bac09ef3f12225f9b98e000635c1975173b02a594f15bb13aab889606220006fd179aa1b470156b261f230851b23672d216263260495e7d6340008bd56d3da1ec4d4bd3cc64000dfa2f354368109c0, 0x3548af065d4a7a3e989a26a574f2aa2b752ea7a5b4a64218ec004bd9a27db1c00037e8bcd50dac6b8d156b545898e31153d6275516029e9f9264fde220006fd179aa1b58d7065d4380ab5930f918428d91b39690b131153d, 0x3fd2f7178b33ed20e3363b49d02e858cda160030c9c6c76000dfa2fc194969ae356336d6ea0b1588ab5aa1c064c3e4610a3646ce5a41feaba8df1a62297b8e3178b33ed8ed81257a7901589aa1c53892aaca64458880022f, 0x37f7787e5ec163831622ad6a8701930f918428d91b396907f861aae2ded1cca96456f42c77621bb6fd61a939c5f03714e2484542c00616c324e49c80045e6fef6636bbd83292d35c6ab1156b54380c987c8c2146c8d9cb48, 0x20b832ea354400cb59e8c355cd1ccae28bbadb0ff35d17acc8a23501c60f1460b1a274969ae356336d71150bc658d18125728d8f25ee2f1667d915c0597789115800354c66dadd41dd8861ae2f3ec8ae02cbbc498f00022f, 0xa26001179bfc18b11a41fe518c5ea550b5180025ec83c5f42c0022f37f832ea2c4a6ea32d9cb8c487ce2fa8c0006fcd5537c197524247f3b66a7124bb518000dfa2f35408556b262de3e461323694b10e00a3672d2020322, 0x6fd179aa1b4d281e021380ab5aa3261f230851b23673775a70c3588801969446a038da41fe6ba5bc2032220a8ac62e0caba8ddb61ad18f58454a8ca4b4d6a5635a274f589d3caa8b009a4fc4d84d0001aa1b4c092bcfa, 0x96a6714600035436aea1fea56ade7ba4e3e12d4e180037e8bd158c7042ab59316f1f230991b4a58870051b396901019110518b58454ddd6d8d3b0655d35a8deea3543fcd7461a0065a511a80e3078a309a1c397520712134, 0x6738318bd4aa174947d170a78c4d77d55581216601a4b920030edcfc2f8601061bc32da81f3310d6cbc363692e26513882566a15db21c06907f9aeb4e346692e41a4001722e4dca63b7200060cba8d20ff1c3336bd95bc7d, 0x45e6fcd51c055ac99623541f230851b23672d20ff527b933df06317a9542e9ad25a59586ae876ba82929e313aaab02e52ab493184d26393a91f8d4cb6420f4a1604cb920007c8c2146c8d9cc85980692e50001f230851b23, 0x45e6fcd50da694b101e021380ab5933541f230cb7a0018428d91b2dbbace4a234e6d8d21a80403fc38d91105c19751158c518f576b0a3735a2a49a16451949e9631756f4d6a550bb92c0a9eb13aa8b027e5ca4d8084000da, 0x6fd17b4c64ed6d9f60cba8ab5a99fe3858bb16631a6c4d00031763354071000c35770710c7000ce9a633e3548bda93276b68c47cb2655ad18368a358a6adb58df32c694200f634c089a99fe6be2f599b20c1840c1e000, 0x51800117b5255ac094c44a456000dfa2f674c9da61aa6b6cf810e0c00229af62311f2c9956b533fed700106d146b14d5b6b00c9e8110e4471750e113456f8da3f45e49d49698d0a5f0a16934b662f8c108537a7929d82134, 0x6b68c47cb2655ad4cffb5c0da28d629ab6d608810e0c00401aea0011c89eaf60a62684dd46526a6cd28812b7c40c909a00045ecf956a2bc62591a500045ece9adb3e043830008a6ba8ab7170e22c949e9ba2ba7988f182e7, 0xd4993b5b45ecf8d5560bd83e59306d146b14d5aad6d637d18b46518b9992531306c900033e6a4d31a9ae688ca16684973e4c90003276b6cf917b4c1f2c9956b5346351e872ea5114c66d4a43dea300022f67cd3193b3a, 0x6a67fc368a358a6adb5a9650a12cb0bd34218bc0061809612c001aa67cd3193b5b45ed487cb26ba8d2918aad6a67fdae06d146b14d5b6b1be694200f6649498715c952d6918c19154f1331700067cd31a9d0e9a125cf95c9, 0x606768f94014668d6bfe2f000d6d9f1bf698c9d178f964d752b013769577b1ddecbfd80300e021628c556b533fed70369a5c098b814a38c5f43a4bb033b47c90854980258519d781c549975292a678b80022f67cd31932ad, 0x534a14b099cc658d20063c64933e6d5260c2389be578058c90003274668d6bfe3c0008bd9f3276b6d30368a358a6ad932ad6a67f9af9ef3dd4bb1a000b9e7b8f7000c3586c56e320008bd9f1bf698c9d932ad6a743a4bdc9, 0x83e5935d4695582f62ad6a68c717285895089819f24218f26f4b65d4b9a98e2e0008bd9334a2c28431a42299ea6b1e62e000cf9a635b45ec9c7cb26ba95809bb4abbd8ec58dec462ab5a99ff6b81b4519a558b8b80262f, 0x64cab5a986d146b14d5b6b34a586852103df08a6784b052e571780037e8bd9f560bd98daef63b26f750588f964cab5a99a7c5d8bd42961c658d20062e000cf9a91bf698d4e254223b47ca00e2f000c9dada2f67cd49a61aa, 0x58a6ad56b6b1be694200f663064553c4cc5c000dfa2f67cc9dadb526986aab0137ba97b2ef5fec01807012311f2c9956b533fed70d3b242c8adf17604c5ea16254226067c9084b65cd4c5755499bc8e19200045ecf9a6327, 0x1f2c9956e3da634297c28596d0890863d000ce99f22f6a4d6da61aa1b4c9d188f964cab5a306d146b14d5b6b1be658d28401ec698113533fcd7c5eb3364045973a4e5ed5e2004f74678f400327698cf8d522f6a4c98368a3, 0xc9da91bf45ecf9a61aa1b438adb560bd97507cb2655ad4cd386d34a1019002256f8db1ed95c7c93d7bae822f0027bd39af48d71e80045ecf8dfb5b384ab692d0a3c233205c901dd8f80022f67c6aab05ecba8adf1b164, 0x64cab5a986d34a1665d9f24213e8b0829520129e6e3d0006fd9f35b6986a86d32745f75058d60bd9779188f964cab5a99ff6b869c369a50b24df1db24a6d4f071623c5d8f65de243e48427d4012c20a519d66520129e6b24, 0xc7b88ea3d0ea78c114d5a4c7a00117b3e64ed49a61aa1b438ab05ec0da694200f664cab5a9e3dc7d4f25d9f29f451e9cd29aa4ba18a525ab4c431e80067d8c581da4c7c002ea326c7ad2981da4c7a0019f34c35436993a2f, 0xc7a000dfb3aac177aa85283c24623e0eec4302dfa939c820029c53e629900003026076931f8006746fd17b52043580638a6bd97515be362c838adb0b1a6b88ea39e1a78c123e5a41dd8854d5db8958f80033e45e389932ad, 0x1f21b4d28406408c5932ad68c28d629ab6d637ccb0f634c089a99fe6be2f5999a726840c715b618d580530c7bbc3f1925d41637b0ffb5cc7a5915be36c7d8fe9e6400c79058a55a620c7a92d5c49cbda2f4b605251d08395, 0xda28d629ab6d637cd28401ec3802cd5a620c78f2d25ab893d7bae8b4824320cbba27891080297952025b3cd0c07940034c6a46a99386d34a1007b16456f8da2f4b605251d08395c82000dfb3e45ed6da933a6986a993821, 0xc7e7958a550a5078579e412c8adf1b4b69218c877621816fd49c9e50008bd9f34c354c9d932ad6a61b4d2859146b165de243e48422fcb6052185e6e41000d486d22f67c6fda632735438b11e3fc81582f65d464cab5a99a7, 0x80c8118b2655ad1851ac5356dac6f9961ec698113533fcd7c5eb3334e4d0818e218d580530c7bbc3f1921ff6b98f4f2d3cc7f51f1f304a1d6914d63d0008bd9f1bf354d6c71595b6d75058d60bd9779932ad6a669ce1623, 0x32c694200f634c089a99fe6be2f5999a726831810b2020758063dd414c2c6ef0fcbd87fdae63d63064553e2ea4b542886331df76cda3f21982bb1f496c7a0030d5dc1d18f8001bf354d6d93b4c6a4ce99f22f0423e4369a5, 0xc7990c0035b64ed49179aa67cd30588f964c1b451ac5356ab5b58df34a1007b23168cd4cb218730d43b18c97b935271e1f283190800525a6ab9b2080037ed30d535264ed6d17b3e6748c47cb2655ad18368a358a6adb58df, 0x14c31eef0fc64975058dec3fed7142a92c8590ea3c4a5d576e99dd69f74a0b4643000cf8d535b64ed49179bf6983e720a6564cab43682234a1019012c462d1851ac5356dac6f9446a6b99813033b54c57554994e7ca0c46f, 0x8094ec14db342abbdebe447a930432a150006a8d39e197d910001bf674cf9adb276988bda91aa1b43e4369a5080c8118b2655ad1851ac5356dac6f9961ec698113533fcd7c5eb3334e4d081e3da4d4db20a6525808463560]
private def sub_c_0_1 : List Nat := [0x82aa30003276a48bd9f34cc82995932ad0da088d28406404b1a9d0ec6325ee4ae66067ca98c185d58f2a4bd7000d6d17b3e698c9cdf9aaa4d4db20b2655ad4cd386d146b14d59fe6be709a79a50b38da4b50ac647bd7345e, 0xac029863dde1f8c92ea0b1bd87fdae12c4cb90d0aab7c418f9eba9a518b9a98c465d58ce9c5497e451cb44fb42a001adb276a4cf917b4c1f2c9956e31c829943682234a1019012c6a68c69dd47518c497553fa632931e1ef, 0x462d1b1fae660699298d0aa72ba8c1861c7d4e22309d28edd67d968518000dfb3a67cd6d93b4c45ed48d50da1f21b4d28406408c5932ad68c28d629ab6d637ccb0f634c089a99fe6be2f5999a726840f1ed26a6d904108c6, 0x64ed3293536c83582f62311f2c9956b460da28d629ab6d637ca235351951d75531948bd97b9d7c647becad29ad11ad3223582aa680035b45ec9da633e6a46a86d526a6d906b05ec1f2c98368a358a6ad56b6b1be694200f6, 0x1637b0ffb5c288a6942a9052565694a64c851ad7330260676a98aea94e7ca0c46fc783180022f64ed6d9d35235436a9b52604358063dd414c2c5188f964cab5a32c5a8f12aeb2eabb73ee941688d60019f1aa45ed49ad9bf, 0x14c31f1ed26a6d9050a8c61684ae5f5b61dc3180033a67c6a9adb5245ec9cdfb4c42a3e4369a5080c8118b2655ad1851ac5356dac6f9961ec698113533fcd7c5eb3334e4d081e3da4d4db2082118d580530c7bbc3f1925d4, 0x55ad18368a358a6adb58df32c694200f634c089a99fe6be2f599b201684ae5f5b61dc4d00033a698d4993b5b37e8bd9f1aa1f2c9956b5334e8c5a306d146b14d5b6b1be658d28401ec698111fe6be2f599b200424d081d60, 0x3af4a6b446b50aa68b44fb97c8e11454e53400117b3e64ed49a65de1f831c530c5bd81b4d28401ecc9956b53bb6fd4b09392938c8f7c005340031fd47608baad25315d6bdacaa15000ce9a633e45ed4993b5b3548c47cb26, 0x1b46a8368a358a6ad932ad6a67f9afcfb97c8e11454e648001a935b45ecf99d34c64e6fc6d1aaa4d4db2082142a9907cb2655ad4cd3d6014c31c9a0c5ba82c6f60c60da28d629ab3fcd7db58df462d1aa39865d54c6942f7, 0x64e6fda6526a6d90410d6018a31eea0a61637787e5ec18c3e5932ad6a669c369a50803d918b4658a4d10aa64534b99813033b4a3298d39af4a1575538a7cc5a9ee426485a2edbf58444e4a49f28024d00022f67cd3193b5b, 0x67cc9dadb4c3543e693536c82996b05de0da28d629ab64cab5a99fe6bedac6f9a50803d918b46a8f4e29f2e66074c6a49835e6c90b4ac198289d16a16b910b90563387089c0061b414828000202d25a40035b6a48bd9f33a, 0x3546fd17b3e674d32ea021ac17b2ef5fec01807010c518e298588c61f2c9956b5334e1b451ac5356dac6f9a50803d99023168c08a93536c824d09626544e61975531a50b997bd336491acb48666ec12ea2604268001a922f, 0x6a669cff35f1de19913a2d11a871bb4bb2c8a680061811a23400545c088b40035b64ed319f1aa6a48bcdfb18a6a3e59306d146b14d5aad6d637cd28401ec646ef0fc18a8c5a31da30d76dfac4c2726ea06a27000d6d93b52, 0x58a6ad932ad6a67f9af9a50b34f116b1411a872ad4bb7a4bbd5b82996d3dcf7ac1000d6cdfb27698d4917b3e6746a8109346315407cb260da28d629ab55adac6f9a50803d8c8dd4ac17b2ef5fec01807010c518e298588c6, 0x146b14d5aad6d637cd28401ec6447156018a31eea0a61637b06335334e8c5a31963fc7094d510374b05811da30c89e490b656f2d221a1044e00117b3e6b6c9cd50da69949471535c6b542ea560bd977aff600c03808368a3, 0x1ec64458decbbcd4cff35f384d3e5b2b7c418f94d3f22725d206c2eb66c90006162e85d00033a6b68bcdfb2655a1b4111c216c3c24c492374a68000201e03c000327698d48d533e45e6fdadb3a0424d18c550a6a3e59306d, 0x356dac6f9963fc694200f66306469ad5044f9029e641604769926324205d05b29a88659113800bd85d1f93f53685d00035245e6feef1392e9036261ba2e8000dfb5b64ed31a922f67c6a99306d146b14d5aad6d637cd2840, 0x67c8bda93276b66a858a311f2c9956b460da28d629ab6d637ccb3533fd8da5b63242110c59bf58164e5920006986a9a93276b68bd9f1bf6740849a0e2ac031463dd414c2c6ef0fcbd83187cb2655ad4cd3a3168c1b451ac5, 0x96cc910be21a5f1f3021378958bd42cc10008bcdfb3e6b670956d0ec53248776217eb0349cdd60006fda932745e6a99f35b675750588f964c1b451ac5356ab5b58df462d18e1190648ade876299243bdfac0d2733040034c, 0x8884df179e5a4e318002e7a4b4c5882ecab54e18a62f000d3193b5b45ecf8df9aa6a438adb5d4ac17b2ef5fec01807010b11f2c9956b5334e1b451ac53567f9afb6b1be8c5a3215c7f4d6a39e160861a9bcc1a517595be36, 0x2680019d352698c9dad9bf45ecf8d50c61f2c9956b5334e1b451ac53567f9afa3168cdac6f996043752b05debd97f8628a618e3f300601c044d0712279834f116e23c8087160cbb6205915bd5a628c7cc95285e72d90b432, 0x64ed3126a4eb2ab04005cf49a9340052fc0a85b03d6944e000f2dc15f4b3e9fa16000be56753e3ca0029e640ba9582f65debfd80300e0245b77ef05e1bc4c52a95285e6b9297e05c0f79ab4af959f71ef193434e002f25e5, 0x1b438aea560bd977aff600c038087cb260da28d629ab55adac6fa3168d4f116e4034f5698831ea4b542ae2ef32089d722c19833de6d2b750b72560800698c9da906d34a1007b0a305251d1c3a1a9a26660800c302644c800, 0x662cbd9686b1481b1a73216a6d80e01726c85c80061dc3173f0b8206d4da01fa703facc198b2e14a56190b2a6765ceea86e696d9ae85e40008bcdfb3e16377956d0ebad8a6d994037520611937bac001a93276b68bd9f1aa, 0x2b4c85a73333cc50da7b321f62fdaab3c1c278c005cec2f73f0c020bb0ce01fb30662cb9948a507c55990b4b32a1a83733269e3dcf334e1ee002e7e18c2f790b903e07ecc6f2800b9d876e7e17c30082ec3386d2da93883e, 0x89576cf20006a48bd9f34c64ed6c7c86d146b14d5b2655ad4cff35f0446942032026a78d153243c80030ce1bb9d8770be1804173cd05b23437619c5d7b6a8a18c9e3b6c8a4f25e51eeda5b503e662cbd96b280d629036155, 0x28064310d288f92409be3b230229cfb7c0e07900034c64ecf8d522f37ed6d9d3520420f2b05ecba83e59306d146b14d59c269eab5b58df6a67f9af8c618a29863dde1f838aeb2b7a6a2c518b4632c79221a1092d2d1428ee, 0x64887916443458001a633e3548bd939bf6b6ce9a902107838ab05de1f831c530c5bd831aea2311f2c9956b460da28d629ab6d637ccb1a50803d8d30226a67f9af8bd666709a7db65828571fd4760861abc5d656e18f1b1e4, 0x34a1007b1911c5580628c7ba829858dde1f97b01122cbb63c0695104580030d61c1a43480035b64ed319f1aa6a48bcdfb18a6ac0a92ae61f2c98368a358a6ad56b6b1be694200f632375118b4632cd4cff9fec5d131ae1ba, 0x18a31eea0a6162319a99fe6be8c5a31963fe089165b2132b07173a16b80a5144f78867bd0f4b64580019f22f37ec60638c526f76c785109066e96080064ed31a922f354ce99f03c042c62a80f964c1b451ac5356ab5b58df, 0x356ab5b58df34a1007b191ac031c530c5bd975118b466a6b9981a2c2c861aa4cc19ef724f7a8592c8b00035b45ecf99d35264e369a61aa0787918c53560549573021aa03e59306d146b14d5aad6d637cd28401ec64471560, 0xa4a3e59306d146b14d5aad6d637cd28401ec646b00c714c316f63534628b29e2c1629736ae55a982bbe7b9ef49325a7128a4580029b53c62ab040035b64ed4917b3e6746a86d34c078084f2318aa14d6928f964c1b451ac5, 0x1ec6458c0b16a67fc111741e0a6a8835c54e5d00035245ecf9939aa1b4d318c550a6ac98368a358a6ad56b6b1be694200f63234f160b14ab956a60b1da273ead5258648001adb276a48bd9f33a354369a603c0427918c550, 0x8090161b206864b09ac1a6802f48533335000193b5b6740841e560bbc3f0638a618b7b2ea2311f2388f2318a6b541162b7c7cc91811742e8000ba629c4925cba00064ed31a91aa67c8bd9306d146b14d5aad6d637cd2840, 0x26f8ecb099c3df0026d2333c800117b3e55b428e09c10008bd93b4c6a5582f6620080ab698c460c38cdd2c5208e704001a81b65c4ff1a80006597086d4e07fd329a5146705970c234c6a070364692ca4a23366961b9621fe, 0x5ecbdd736323df5cea3ccf82aba91ad33458001adb276a48bd9f1aa699906b05ec1f2c98368a358a6ad56b6b1be69420320462d19a99a83827905763e92c7040035b45ecf9a6327ac17b2ef0f964cab5a9a315cd51e40aea, 0xac17b07b0a358af5f18e2950a706bc09d4598831f29a5ccc0e98c465d4186a4b7528e5a67d9c1000cfaf653b90274989137b985855d2134212e54d00064ed4917b3e69990532b2655a1b4111a5080c8096560bd8d4e85496, 0xa6d4981083cac03157bae6a8f1ad75533534001a922f67cd3193e414cac995686d04469420320259582f6353a15259166323df33e0aa3345800193a2f698cf9a91aa1b43e693536c82995932ad0da088d28406404b2ea0b1, 0xb67379ea029458001ada2f64ed499d33e6980f0ba526a6d90410d6018a31eea0a61637787e5ec18c3e4369a5080c81932ad6a60891892c4ca704b22b7c6c8b142a9aa631f575137a8ed2a113033e55266f418c787040033a, 0x34c089a99fe6be2f599b20257582ef0fc18e29862dec18d7532129aa62baaa3a8c1986c91647d56e186e4bb20528b0001bf45ecf9adb4c64f4daef0f90da28d629ab64cab5a99fe6be709a79a50b28c49be3b84502cf921e, 0x34a1007b1a6044d4cff35f17accd5be3e9027909be3bad85858410061a672e2c0c39440000619394728001aa45ed49adb4c674cf9938f90da694518210785d2935363828544ee414c88c5932ad68cb14d5b6b1be658200f6, 0x34c089a99fe6be2f599b2038285495a644598a542a8ca8ebaa98af7a535a080496c647be67c1546a3180033a6986a917b5264ed6d9f03ca8ebaa98af6c83582ef0fc18e29862dec4623e5932ad68c1b451ac5356dac6f996, 0x402e8d47a7cc098b53d2e80029c5285d44000033a0425d29353618d4e2942ea18c0019f1aa45ed49adb3a64ed301e174a4d4db20821ac17787e0c714c316f60c6ba88c47cb2655ad18368a358a6adb58df32c694200f6, 0x32cd7c5eb33079752b00c514c31c588c60040191c1c1a6d4f071623c618d40100038349871537604c12a39c1000d4993b4c35436aea560bd977aff600c0380801604080c82e8e411c44ad324fb200274b417430c235bb1c1, 0xda65155ddd2e27f9aecfa56f3dd249ee9bb259438df0014f29b31862069ead0c600173d2a83c00183071623a4f4df178060008bda91aa64ed319d35b67c0847ca310dab15931a51466ad56822080dada9b461ec37cff1a6, 0x3f20030c07b0f60030c08e11c002e79f93f20030d61b172a1c0022f16329a4cca9c488b1534012726be6a4542c895400619c386bcd7800bb8ad51600042084e531e4000a1d4aca495284ce080064ecf9179aa1b4d329e2ef, 0xa4437c0033e6a4d3117b5b64e36836994bbaab5b6640c47582f6314ab4aad8eb1eb98704619713fcd04c80b1bbc3880335d55c09717d664670656d2e3adac057cdc0b7c954d22873f33d60308e5d0bf49b574b105f83db74, 0x664c8c2016f644c94128c30434da9e64000c29c81dd4ac038b11ddebd97f8628c71f980058e01c048b41e0c6a4b540c8314ab4aad77b1d63c89ee62e41be704f21f9b555e1742338329556d2e34155d0bf43f44b2d95baba, 0x67cd4a98d6018e316f61c05d460ea3d3e52e7065adb456eaee4bd0dc49200de9beb907900033ebd8671084972c8ade1147d26e7040033e674d3117b271b4d48d535b0043085186d2e27f90034167a653145dd55adb1ae8bd, 0x187494f25261c4a92ebb18c7f51d821863838a5429f956f8da4b47d4204de199c1000d31939bf45ecfaf61943805c4ff4819744dd081613f2001a632737e8bd9f5ec328ab4e01713fc5bce0c5b96b8855bd0c382000dfa2f, 0xba831d428c5c527e55bc964210ce9a8b142b6da932a4a123bb10ddb4aa000dfb5b698c9d9d22f67cd481080218428c369713fc801a0b3d3298a2eeaad6d8d745eb32646100b7b22207580638c5bd9750538df04a5c9b01c0, 0xc6d4d4e08b104a5c992a556304b2935db5ec5a63e51f5186e6d925500185b0c93f5180019f35b674d49a632745e008610a30da5c4ff0df328a5d003411860859ee28bbaab5b635d17acc9918402dec8881d4730c29eb05ec, 0x26e9547112ba4d76c801688f9425461b9b647e40033e45ed49a6327674d6c1080218428c369713fc801a0b3d3298a2eeaad6d8d745eb32646100b7b222075806fa9718751cc30a7bd975063a8518b8a4fcab792c84219937, 0x26f76cb447ca12a30dcdb24aa0019f35b674c9da622f6a4008610a30da5c5918402dec88538213fc801a0b3d3298a2eeaad6d8d745eb3220758063dd418a2c6f60df04a5c9b00c3c52a5d42d35a8e7e4c32b7c6d25908433, 0x8f947d461b9b648540033e6b6d49a63276748bc1080218428c369713fc801a0b3d3298a2eeaad6d8d745eb32646100b7b22207580638a718b7b31b1f9383750588df04a5c9b00c31c549947e41200b9a4b12ba8e840c3422, 0x664c8c2016f64440eb01374aa31c538c5bd98d8fc9c1ba82c46f8252e4d8061c9642125cb2215a4ca6a9ad506058fcc85db8b63c0dd47c42a001178c718aa92ebd091dd886eda9a000d6eb013718f904802f642a4b2ed968, 0x3fcd74ca2adc505bc61d35aa0c0b1f9905356ccdd4bd8b63c0da3f256a000dfa2f67c1b4ca1c0c5120c780676fea68000200ce19c0033e6b6d49a63276748bcdf8210043085186d2e27f90034167a653145dd55adb1ae8bd, 0x2e27f90034167a653145dd55adb1ae8bd664c8c2016f64440eb00c714e316f66363f2706ef0fcba837c129721864df19a1509233147d2656aa92ebb18c7f51d821868b650310c7c42a001a632745e6fd9f560bd977436971, 0x3c6a6b1dc0b1e02dc59c876b807d162a6515436241644aa002f181f03e001179bfac17b31b0b1bbcab5525d76318fea3b0430d16e11140c438910847c9698ec59c0d56a0019f35b6a4d3193b3a45e6fd2a8210043085186d, 0x2c88540033e6b6d3193b3a6a48bd0aa55042008610a30da5c4ff200682cf4ca628bbaab5b635d17acc9918402dec8881d6018e29c62decc6c7e4e0dd4bbd77ef05e1bc43f06faae04a30c248cc51f4995ad35aa18fcc8435, 0xa4cc418a55056a0019d0df04356a9f2ef63ac7982526b5588d81a55000cf917b5b6a4d3193b3a3f2084010c21461b4b89fe400d059e994c5177556b6c6ba2f5993230805bd91103ac031c62decba829d0aa5592c8424bc22, 0x43085186d2e27f900341328c8cb7b2518661cc3547a714faa4e3f0ecc62a6d5861c9540033a1be0852ad25a62ad6932ea5e74f92a8001c588d8c63f56a0019d0df0429558fab5a76b9981303a4d6a871315c7e954002ef, 0x3837787e0df2c2124d928f7294992aabb54975e2450cc429540033e698c9da922f1c5582ef06d2e27f9a0ddd6ba651572adc505bc128c3a6b5418163f3210d62d9e354ca69ae63b16f02d5d8006a4d3193b3a0423892a8df, 0xc418fa4be244aa4df19c815cd4987163f630645f90f097b20cf19c1000cf9adb52698c9d9d22f042008610a30da5c4ff200682cf4ca628bbaab5b635d17acc9918402dec8881d60bd9750628c714e7e50aab792e8431f620, 0x14c78e9bd3d1c474a932e63c80040030260951cf180037e8bdadb3a6a4d3193b3e1be008610a30da5c4ff200682cf4ca628bbaab5b635d17acc8e03230805bd9132504a30c108a7207752b05debd8314638fc3827e50aab7, 0x37e8bce0255000cf9b0215000cf9ae9f9000d49951e4000cf9a99c10014da936411be003096130420029b53c6260080035b67cd4917b27698ce81080218428c36ddd186094b89943fc80156b416c05c9b60df38383000dd4, 0xc6a37c7161f35af51ea0006b7889ea00045eab9d90000027059a3261f2d79b136367b8a0f235134b7755d9f9588c90b7b2204a4798125766cd24000da824cd80032769895d2b8006a4cc9920006742f5620006b6db15d800, 0x4c0ea431342a570f235134b774fcabb7649558cdb5abb551ea0cf4f2d7104bd758172a090cf000c9da61aa1b4c75364fc8240019f50b7ae001ad8cf19e0030655d3c8d44d2ddd3f27059a2bb64c0947cb5e6c45ca9ad25, 0x9f93f00033e90b214005e3b736e17dca40007059a3261f2d79b136367b8a0f235134b7755d9f9588c90b7b2204a005ea1318251ac000da8290480034c64e9b1ea000c194d692e351be388e0b3464c3e5af3626c6519a4d3d, 0x1f400989d2b19f77aefde026f8cef0de28d72912fbd7906806d994087f83f08612c2633c0035287f0fc0036537e500a0000c368050080067d20e418000023b9604859f87792fbfe4be00193a5f4be0030c9de3bc0006d1aa, 0xa56e0d8991621d551ce112304fbe85800c2c608c1000c344488900045e1599280045ea5d2f800698c9d928fa000791a89a5bba7e4e0b3464c0947cb5e6c45c90ab634ab8329ad25c6a37d8cdb51c57530715c28cd269ee15, 0x7401fdc1916c64e71e693b046ecc1180037e08c11800c3386c118230018670e1ac35800306535a4b8d4009c1668c987cb5e6c4d8d9ee283c8d44d2ddd5767e5623242dec8812b25ac1576b087646ed269eba00fe00b20d26, 0x6c45c8b7a55a7a00b20b034bf49aa444b6326b2da8230b8f5c77621a2608c003eec4a43618becb664ee045130018688690d0000802e05c000004e0b3464c3e5af3626c6cf7141e46a2696eeabb3f2b11920252e45bd91325, 0xc4344eeb0006ca630c6000382cd1930f96bcd890ab633c85bc7d168c425a6dbdb40018329ad25c6a791a89c1668c98b7b226bd0d5f70b5a44001a943586a00285decc194d692e35002791a89a5bba7e4e0b3464c0947cb5e, 0x9ea08c00618b9e0ec1d800c3028050000c3014829000bd9830f235134b774fc9c1668c98b7dd63592f627a23557889558006a50df1100045eaad5580067d2f65e8003c8d44d2ddd3f27059a32604a3e5af3622e4955eb8ee, 0xab21485003b9eaaac005cf3d07a00050bc194d692e350027059a3261f2d79b136367b8a0f235134b7755d9f9588c90b7b2276408c8f3024aed269b53c0043898ca37b6a00ea6d59a456d0c62ab0b8dc1d208f0981485003b, 0x93450241d48564aac00020564ac80061c4e49c800365322644001c1668c98b79e46a2e822584ca44000009c1668c987cb5e6c4d8d9ee283c8d44d2ddd5767e5623242dec89d9536a78008c653d7484792bb496e07a04784c, 0x34a7052ae41604c0e9354828017241dd60016d285ddec1975011a013c8d44d2ddd3f27059a32604a3e5af3622e587e9ad25c6b7b000b6367b8a15dac46485bc7d3254aaaaf20b02607499d05223221fd3957a7063371963e, 0x644956d98b5906fb9580ebc4a47a4dc4b4e57580061abb83ac75800bb8ac1580003c8d44d2ddd3f27059a32604a3e5af3622e5832ea023c3f4d692e354ab6d155dd6a6c008a053d906d242e1e8006aac005b4c194d4f2351, 0xc5d89c694837dcac075e2598b8bc005de382cd1930f96bcd890ab633c85bc7d4484e51524e160c5c002ee616040578b015fb245800060ca6b4971adde382cd1930f96bcd89b1b3dc50791a89a5bbaaecfcac4648094b916f, 0xa4b8d46fb19b6b75000d0b55608e25dde4029caeb0ee7dc3af12c9b84c57b17800c2d770af15e00142eef60cba808d009e46a2696ee9f9382cd1930251f2d79b1172c3eaae9ad25c6a37d8cdb500375b17dd6001778e0a55, 0xc5f8c2d2991c834aeea1b42c84d99ee286a2696eeabb3f2b1192322a916d4008ee0cefb1b890ec7a1703b55e35920a049e2c84000df9e23c4001adc829040019a3262de45866c47c7a001b2986c60000e0b3464c5bf06535, 0x660cc0033e991320001c1668c987cb5e6c4d8d9ee283c8d44d2ddd5767e56232404a5c8b7b227d833487632c7a6b204db33750a72180037e8bcdd1ba0018306f9c13c8cd19316f1f54d692e35632c0c7cb5e6c4d8d8125f, 0xc8a0006d413c88001a63274c8328001c1668c987cb5e6c4d8d9ee283c8d44d2ddd5767e56232442a5bd910fac194d692e351bec66dadd400377b218b51a50d650201c4a8421c1602725226449c8c6328230336fa1180034c, 0x896e80d70337fd72a085b31d78965c4312d25a1605b7c8e001179bf35c6b8001c1668c987cb5e6c4d8d9ee283c8d44d2ddd5767e5623242dec8b06560aba8de9552c22c93a07646000d3193a4e49c001b297a2f400000e44, 0x3f27059a32604a3e5af3622e49570664726c59287e2635c0cdff379b956cf12e48c932e1e83720cb91c00616bb85b324800c3577079e48000d6e87d0f000791a89a5bba7e4e0b3464c0947cb5e6c45c90ab632de3e92ae0c, 0x2e4856b0876b6792b12b797086b82789b8475e9462cc02d594da2105cd92f260006a50bf25800606c0ad816426d4dd8bb5134a97de804f1372965057ab4a6b9661686f3594cd98021afb3250006ca600c00003c8d44d2ddd, 0xb605909b25fac21da9eb11aa65eb23a15c95895c204f13708ebd5a5564b1d6616891563e8c1afc9400181b02b604db06560382cd1930f96bcd89b1825aba8de9b8ca62e791a896f644cf7141a5bbaaecfcac46484af2297a, 0x1f2d79b136367b8a0d2ddd5767e562324256c5d81db0c19895c209baf4b32b299b5cc6010864bc9a000e0b3464c09706560aba3e51bb02a6e3298b9e46a25bd9135e6c4d8d9ee2834b7755d9f9588c9095e45c98ff8d7303, 0x44d88b26ca6300e11b898b02c434da28a81d11e109f0300001939f03e00030b18b316003065602f4d44d2d61aba13c4dd7ab4aac963accacb63ccd9804fca2a8c4452d06000061c4fc9f800302a6e791a89c1668c98b7b22, 0x6f711cd764700186b0e0d82d8002ee619c2c5b0a146928400181b02b605930655d38297eb09e46a26943b560668c987ca37a6e32a9eb112dec89af3626c6cf7145dd5767e56232425754c12b17c8a5eb23a15c98ff8d764a, 0x2dec887cb5e6c4d8d9ee2834b7755d9f9588c9095e46c1958012d5d46ec5f2297aa7ac46a9d610ec97d81db030191cc00003c80ce086252c84d8e0b3464c5bdaf60c21a6d20736f0ff92d099f0c4450b24e3905d284b628a, 0x64c5bd910f96bcd89b1b3dc50696eeabb3f2b119212bc8d832b0025aba8dd8be452f45c90ad610ec97d81db030112dd01aec8e0cdff5138216cd460ebc4b6c8dccd795e5a0c000045e9f3238006054dc651e46a27059a326, 0x6bcd89b1825aba8dd81537194c5cf23512dec899ee2834b7755d9f9588c9095e452f45c90a8faac21d92fbb26076c323180c6112dd01ae066ffa89c105183b2d91b99af3ccb4980000ce8760ec000c0a9b8ca3c8d44e0b34, 0xd21a40060cac07059a3261f2d79b13632f554eaea37ac2791a89a50ec5bd2ad3da6f12dd01ae06772b24e2244c690fdc6ec490c6da46051804c0b22c414ae909cc38dc001939fb3f60019d62a95e00306560382cd1930f9, 0x6a2696eeabb3f2b119216f645832b055d46f5843b0254be9558153da6ec0ed80ca622c5c95d53c8a5e8c04af8dc4d8b2630a1f898d7033b9592711226348edc34dab62d5e6d2ae058c26ebebd03e21a4005cf3e27c400020, 0x382cd1930f96bcd89b1b3dc50791a89a5bbaaecfcac4649832b055d46f1a3232443688420742119b8880034c4889100033a25a4b4003274cc99800579b4ab2cc8d653000019d0e31c6000e0b3464c3e5af3626c6cf7141e4, 0x420334d6c21c540006d40f81e001939f63ec0030654aa4a7059a3261f2d79b12153c85bc7d56086b6d1464bd1c788a9331932369711000b68791a89c1668c98b7b221f5832b055d1f28dcc026625affb111aec44000b2136, 0xb662d4fb405066911c062ac952be879ae7ae19ebd5a5598c66b2e220018949b1c1668c987cb5e6c4d8d9ee283c8d44d2ddd5767e562324c19582aea3781391a071ae36884066c21c9400312936668c9812801a5703e049b4, 0x382cd1af53744c791a89a5bba7e5930251f2d88b95b34ab83287e269726b819bd776cf44328650016c0b2136c1952a929c1668c987cb5e6c4d8d9ee283c8d44d2ddd5767e56232404a5c8b7b22ac15751ba55a6f58712e22, 0x7a3595662cbb0019400365320f440016426d832a5525382cd1930f96bcd89b1b3dc50791a89a5bbaaecfcac4648094b92152dec8ab055d46f5843b537b662d4fb0651c6ffb231ae3698f60736f0601940034c0600c00053d, 0x1f2d79b136367b8a0f235134b7755d9f9588c90129722dec887d560aba8dd2fb02a6ec0ed86300ca0069352b6326d2d299186b6cc5a9f67d8ffb1e9ad0ca003111c1668c987cb5e6c4d8cf216f1f56c2b0e0cac01961a980, 0x1f2d79b136367b8a0f235134b7755d9f9588c90b7b221f4097065354beec981303a9190695d25c6a37d8c8e2ba8007179362c98c0da579b4a64721046aba1943b237412d713ce3d6df03c1804600183034e41a4a7059a326, 0x2dec888f02564b75000b850981feeb39c3697580060ca6b4971a8df1c47059a3261f233c23002a7ad251bd5ebd8d79b136367b8a0f235134b7755d9f9588c90b7b2223cc66dadd40023bb10bee26c6d3218690007059a326, 0x4acd42bb64380d2020322186ab956b471c0cdc989321e7730798006743d07a000c34494928006b721b11000c194d692e351be388e0b3464c3e4678460054f5a4a37abd7b173b5e6c4d8d9ee283c8d44d2ddd5767e562324, 0x1f2d79b1172c3f4d692e35002d8d9ee28576b11922152dec892ad36004c669edb523cd25f71e816a3b869003a9b5642e4833c477f1162ec53028928f41e772c118000418770c5cfc2f7730d16f6d40f997b696621b0ca271, 0x382cd1930f96bcd89b1b3dc50791a89a5bbaaecfcac46498329a96f6454971a8cf08c00a9e91ea789546fdd400320cf10f3c4592324c0a7de4d87a00037e7807980055742eef60cba808d009e46a2696ee9f9382cd193025, 0xabd77af65dfbc1786f10690477307a31e046002f1db8b74bf07a000c194d692e351be388e0b3464c3e4678460054f5a4a3700695cf235134b774fc8256bcd88b95d4bac08c2e1362c83d0f061f97a08c005b33ed1a0f0000, 0x2182f800617b9f8770c03f3facc198b2e14a0f8ab3684e056199135652381958be654ceeea8dc0dcd11b30540a8001adb5f19e0019f36b0d2001a61ff08c00306535a4b8d46f8e2ba87059a3261f233c2353c0054f5a4a37, 0x4c60030c0480900030c08710e002e7a6349e001a624f3c000117aa52b0001178590b20029ae41ad6bed8186d34ad45ab525002bc127116b7f03c6e2ff470432d5d4dab0c3cab000b4aba294d6846a430000da82e3700033a, 0xaf4bfedfbd42630491c235a8d4c1725963c045c6e1560018329ad25c6a37f20d6b614c0981d48046d85af3342e21b4110a358a6ac348cf588150d2b516ac3082c9586b0c6400b0cb367808bc0f7148e2a6d3049e21c244ee, 0xa6b4971ae0e004c0b0a8212ad83f0815600183292d35c6a00981615042c0ea46411bec4c11b616bcd619a3596ce5c43684665c698110a358a6ac348cf588ccc2a1a56a2d598c801c1d6170887d5c02f971d6b5f655931da5, 0x4aec0811b616bccd0b886d04428d629ab0d233d6205434ad45ab3586b2d9c2332e34cccc8f336a4a98c61059c6a37cac319c1d842c287d17cb8dc627012012e7910c58293eadd4d47008c000da8329c0002e7c2498c0060c, 0x64408c00d26ba232895e4454a001a933f2ac003061e3a6f4f4711d2a4c5d1732eaa624300060cc1d4969a956a7a98c11e0fc2208c0060ca4b4d4ab53d4c6c0b1a8df63238b07610047616a2ae358d5f0118000038329ad3d, 0x4706959a0226a2d589a932824da00034c4da9b4005deb1d575633440018497b33f000d5c612ab646c89a8b2b0000052811881eaac0033a230460003274a09400036e6b4d5c7cb3d3298a19a3452e2d84ab2c464830991b51, 0x184d85b1334832c8db1b516444620794646837073d0b9fd473100eec42fb2dc0006b74728e0001b46aa7f4fe00186b0e0c9a16000100e71ce00117aa483200000b681f2094b78c246f03d919186a2c8a0b8000021b59326d, 0xa8956697aedb701b562b264db6e8d28a3356d619a298184228e08699e8d84232aa53e33dae4f242e7d6eabe45540030c5cf06d7540034c3ea7d40022f530a60005cf4ad6e80052662ec62c35d7a560047c8252de5c4ca628, 0x6ce5f49a9a630e33e2aac466645a079474708aeaf27226a001a94558aa001b298730e001b297d2fa001a90f61ec0029e823c1983b07e1167f49931d3b6214f182318b4a432bf34462f5470924ead6bf9805c05e365a0bd4f, 0x22d03ca323746957aa7d44a5eb96cb5b8420875ae28d50738e571f4554002e79f43e800117a8350600219c3d4036e00035287b0f4003528670cc00304afc9380086d58ac98d28a3356d619a022530d44e08696b2d587b361, 0x28c8de26d5e4e52b8003652fc5f80060cc1d83c11e1167f49a9ea63a76c429e10c6095f9a23176315470924ea5775000da55544d47c8252de5c4ca628184d85b133476506451b236c6d1eeeb5167a5f4c3abb3f2c8962324]
private def sub_c_0_2 : List Nat := [0xcfa8cd190006be85a844e5001ae19c3644ed14438842812eb00045ea11420000478330760fc22cfe9331763161b0924e002d84e09e4669065a8b2634a3e41296fc51775b10fa644aecfcb632fcb119ebd16491608b40f, 0xa76c429e10c6095f9a231763161aa8dd7c2493a95dd40032b8b8b5e0dab15ac334044a60d28a335670434b596a233c233672faf45ab0f6588150d333322d03ca3a3846b57aa7dd68aa590da5197d839c2e8d26e7140254ae, 0x9aaaf955000bb8af95f0006b747a8f000b9e98931000c389d93b00049d4ac009716bc1b562b586680894c1a51466ac34b596a233db3b561ecb102a1a666645a07a351b839e85d199fcadf15000c1983b07823c22cfe93263, 0x4775000a6367f84a9dd2649cc418bdd76314f2a8d86218c12bf3445552bab5b07616bfae2e2a6c2704f2334832d45931a51f2094b7e28bbad89912bb3f2d8d6233d7a2c908b40f28c8dd1a44dabd53c6e2724ec98873d1e, 0x2e2d799a1c108c1b451ac535633f2164334b6ccdd3e4852200da376c94001adb4fc86001179bf385908000b31a43ba4f62f00183297544ab353d772e561d6af17000a4d5ad83d1e00174574b08ad92b80053dc1983b07e11, 0x60515515a72c9c00000c0f4869227a4122d84cae664d00173d2424800173d21a43000d799a1710da33086e32c7d8bf2564d8a46be85bf581a4db250006a514a2900034ad447b64c2766d1e2b76101934000da6ca38326000, 0x95d499af358668d65e89710da08851ac53561a467ac40a8695a88f66ad47981304afc5f5b38c2382a618bb18aa349eebe23a56431a253bba8006af52ea89566a7e2e61c2672564d28f938da3ec1691021b201c5c0014c334, 0xa88aaa9755e04783b07d6a95d4998bb18aa349f11d1e218c12bf344a765c5af62e0dab15ac334044a62d29a51466ac34b595cad44610cf6ce5f6cb3561ecb102a2ed34c61d99e4e23051f26e4f00008e9ee0cc1d83d5556a, 0x1f45f9a89a5bba7e55d8c2832eca93e0cc1d83c8657e689750a323746957a97544ca2501e8da530eb94475b8b2d8910ea5078ed732928d50738d0e8006980df2900064c5be26c584e5944001bf6ca51328000ab34f58160c, 0x64c6947c8252df775b10fa6447e546b6342a5f955e537a298a2c651a169c8ae1379a3950773f27fc333195b385393c0033e2778823ee54001696cb2e5ca60019f34e51a001b09c1668c987cb626c794011b17631618f216f, 0xc1975000e514e4572688b13863ba084ba3e7954003273e67cc0033e9752e80034c67cc9ce19c300008e9ee0cc1d83d5556a95d4998bb18b0d49eebd1ea5643181304afcd1000d5ea5d512a7e4f6c2874e09e44aacd20cb51, 0x224609f91c3000d49a63270b01600026f3fcca99d84034a1b42c0f92de15c612006c8cb55695c68f588ae858000080ae95d000d8411d2662f49f065d438744a5d1adc487ce2f9c3000d31add12a24001b0823a4cc5e93dd7, 0xc1983b07aaaad52ba93317218c098257ec9eb1ac2318b0d546ebe23a3d4ada253b002309310a36461b6ee8a40ecd44b79713283e9b0b62668eca0c97e3f2d8d0a972576f462c283a16d7104e55aa870c2c3a212ae1dd2125, 0xcfa8750e0008a10444097e82960512880001adcc2a24001adcbf97e001acb67382d870653b04775000b711683b86912586d0490425e6b89e937cdc2c87c65044a000d4a2526f000d312f25e000c9dada3146200011d3d, 0x8e9ee0cc1d83d5556a95d4998b90c604c12bf64f58d612bdb18b0d546ebe23a3cd129ddd43863e51886d58ac99b41a51466ad9a298b98d443a8993821a5acb566c2119b397d7a233e2515c880d713d284a1d154b21c3, 0x2280030d10620c0030660ec1ed8411b1763174693d37c7ec129de235e11aeb521da3d448005debbf782250006dcd5f0660ec1e5c5b08f921808d1baa562ec62e8d27a6f8fea8d86656c129de2358f1aebdaaa3875bf29c40, 0x8ad1e8b0139bbf352442b72280019f4889100030c9d0bbe001b735a6af5b07cb3d3298a19a3452e2d84ab2c464830991b5164428c52362b4ac5ad5aee5b2282c5305b384bc4f393176450b6106c90fae0aa1b4872860c0eb, 0x6c4d84b9194668cf5a2bb2c600f225a729cf158dca9f2725f27ac72c747eef0000c2c5f0be0006aedb9ad60c3a4c0981d7f32897f0760fad4beef65de668ec9a3e4c1f25c5b13612e48559eb454aa4531803c8973cd391b9, 0x61f782d5b162669bb2ad8acac0ccf8a517cf0811322045235dae4b355235c000da841080005cf4a29440035a6dc6519a0f967ad15d94f553e9fa73e56000b6176d67caa00193a6e4dc0019d133266001abb5a6dd7787c971, 0x6b4d5c7cb3d3298a19a3452e2d84ab2c464830991b5164428dd936221808f065d4c1d83f08c40abd93eef5ec895786f1512a4d53952dd167e5186512b3a4c46b552e604c0d7da5faaec22a356c5f0bcab94a44684504db09, 0x6dcd69ab8f967a6531433468a5c5b0956588c90613236a2c8a2010a5c245259800c3b862e7e17040da81f32f6621b0ca3694e20959a8576c8701a460f4811000036e6ae30991b516442f971a34229068000da8344500036e, 0x1ce2a9c9add327625b937760a1c8b5be1a067dcb5800b9e7dcfb8001b46aa81d03000080b596b000d94c999300186b0d8aa154001ab91482ab7489393caa00175512b57780005cf4989300052eaaebb6890006ca60cc1800, 0x874ddc0035a6aedb87c8c2646d44518a4328cd19eb4576408c00b8673813c244ef436001b7357af2c8da8b2214629083d0b726b74c9d896e4c14393e143688255caa5447dc003273d87b00036e6aec8da8b221462932a907, 0xa9d57af65de00628c523b268ed8aea0013a4c45813034beb9aabd46a5d5aab93085f6ba97c183a24932f0579b0172d87aee5b2282cd92f13c5acf61f74361c9c72dd2fce4dbb8bb224841f4b730fc00c006180fc1f800352, 0x1f2cf4ca628668d14b8b612acb11920c2646d459110c0478330752654b7446512b8352cc01d3d604c12bf003000db9ad357c198386b823a4d744650f967a6531433468a5c5b0956588c90613236a2c8895cb3218a960d146, 0x17747ab596b4a04606e003000db9abb181f230991b516442f97189ea3d5ac5d96b4a04606e1f700194ecd30b2d6001b735a6ae3e59e994c50cd1a29716c255962324184c8da8b2249c4586e0bb000c9d2109e000db9ad0d7, 0x63147ab58bb5fd66985aceb4b65acbdbe600bbae02420002f88557e43600171ae1afc7dc0036e6b4d5c6b8f967a6531433468a5c5b0956588c90613236a2c8811e0cc1c00d8bb18ba349e9be3fa5ec12a21f7afd100852e1, 0xb2cb3d28417b809080057badeb946b8006b4db886023c183e4b8994c503099eb61668c8da29566a2b11913241ae00d1baa562ec62e8d27a6f8fd8253bc471acfba1b4849004f57e006001a63274809000036e6083e51bb2b, 0x54b57aa7e514e4988ae1379a3950773fe7e56cc6663285287400361382cd1930f96c4d8d9ee283c8d44d2ddd5767e56232404ac9400ac60ed62967dc0264285c3aa500149b11d7ea77696cb242a5d51172a42000b186bd8a, 0x230bb726a1d000b19b458ab80b3d210000474f70660ec1eaaab54aea4cc5d8c586aa349eebb02c4747a9590c6095f9a253b002d84e09e44aacd20cb5164c6947c8252df775b10fa6447e546b6342a5f90eaab484f462c50b, 0x59f5fac42c648400011d3dc1983b07aaaad52ba9331763154693b02c4747886304afcd129da1d2e2d7836ac56b0cd01129834a28cd58696b2d44610cf6ce5f5ab0f6588150d333348557a97544ab38bad29875cb93acb147, 0xaf55a172a1d000bc2b560f5b6a340036e6af83011b176318ff11d3baa200c369a56a23d8d332666808851ac53561a4e0b6119eb1199b560028e1213d426304921000c1808d8bb18c7f4ef11d51006da29bb04218876e0240, 0xda695a88f634cc999a022146b14d5869382d8467ac466616486001c9eaa8e1875adf94c8c08a70670c005cf47e9080060c0474998bb18c7f4eea8d37006c999a1c16c37530751ead6bf92155ea5f512ef28d43a902b562a, 0x35000117a9043a001b73570061b4d2b511ec6999333404428d629ab0d2705b08cf588ccdab023003832933176314df1fd516094ef11a1d3ef61921235386f5098c12386001b7357c1983b07823a4cc5d8c63faf74dd82003, 0x4428d629ab0d2705b08cf588ccdab059047830e1dd15ecba57c21d194c5c95d3dc8a74981d484708d69757aafe6a01656aae4c2571d6e49aa405f38d386000368a3184c99ac1a513a14277290000c9c1602c000d31b29a8, 0x34ad447b1a664ccd0110a358a6ac349c16c233d62333c8590c61358ba800669ce39caadf1063e3722f952aab809893129ac3ab029ac8006a5119558006b731d52800c35770728e5000db9ad3570061b4d2b511ec69993334, 0x35816e6a3672bc80612b77000d6f1636700157aef546c194b80186d34ad459364266828d6290cba8396858aa20cd6521e3405f2695be209a8aadb1e2935816e41359000d49cdb63001862e782f05e001b75de15542c7286d, 0x6b20019f50a7260030c5cf0640c80036ea8d8329755e0061b451ac5356c999a1c16c233f2164334ad44865d400290f1a02f8318b475e2521addc9d9b486987dbc05bca9208ed3770006fced1da001778e0b61c18aadb1a72, 0x34cc999a022146b14d5869382d8467ac4666d58610596b043011e0cba8004cddd15ecba57c21d194c5c95d3dc8a74988af26075211c147abd562a354ebbd12af0de2948d65bbc155204371f38683016c193937169c838ce5, 0xd6b283e1000db9abe0ca761b4d2b511ec6999333404428d629ab0d2705b08cf588ccdab2f022caa8fba1b1b8aa80035a6af4ac369a56a23d9628012b851dbbc0fc7ce6c000da3553ddbb8006dcd5ce18030da695a88f6, 0x1db89500cd484c5794f8000403b4768000da28c613266b1695875ab9e89b6420006b7212230000da28d629ab64ccd0e0b6119e11834b5834a0d2dd1f1b4ac384cbe83ea891144e3962a7e1d00064e0d01a00061cbb729c17, 0x37d1ec9b6249550ad00e21908a7c0035bc6f2100000364d832ea0236b34998bd376946b2ef2726318ff11d58a9f4ed4c304baf4ace186d146b14d5b34382d84679a56a23db216430d2088008d2374a7e2362190861df7513, 0x66808851ac53561a4e0b6119eb1199b563ee86e7f0dcc7d0e8003e1046d669331862f4dd8252fa9f8ff06544c475620bddea7600d93298bae70d9a1c16c21b451ac535790b21869184d62ea34a4e46b21d29f9c67d52f4f4, 0x3561a4e0b6119eb1199b560b2432ea001a5f5614fab00b70eb279310b4e1c1a083182d8cda1c4000d49cf8c100186041883000c9c2d05a000308609c4080c805285a4d84c5c38531453d02d0006dcd5c369a56a23d8d3326, 0xa6ec118c551c7f4ace18030da695a88f664ccd3065d4003838e223881f8f9bbab08753fa69e0fb0c5f93964e5566d0e20006dcd5eef359a4d83011b176318ff11d3b006c9a9ba986094ace186d34ad447b1a666808851ac5, 0xc3386ccc999000d5c860036b208e93317631545cde0cc7f88e9dd37baf4ac368a358a6ad93642c86cd0349a56a3750009c4abb5511c07581e4371963e2258be0925e8200d060936368de5559ad388001abdde046d6693317, 0x47016eaf52fa9f512ac34abbd05d45a724d8a7f07d86c9f5fab53d40e347a7a17e3e2e7e131b4388001a93a573e001b73570da695a88f634cc999a022146b14d5869382d8467ac4666d58fba1b1b8a7c000aa33300136000, 0xeb4bea7d44ab105d45a489e8aa8003270620c40032748a914003576b349b0602362ec631fe23a7600d93537530c12a8d2b3861b451ac5356cd0e0b6119e695a88f60d23082cb5821975000e0e736aa8e20cc36412a07b83, 0x26c936b455ebbc93a9dd5134ad447b1a6044705b08cf588ccdab001c1d83f27d6a26347a0917e28f938df0006ae00c369a53880c411b59a4cc5e9ba45c18c631fe2364ca618252b146b14d5b340d23082cb5821800466383, 0x146b14d5869382d8467ac4666d58610596b043000b830ea6f8fba1b7141c423ce8386001b73e16af832ea0236b34998bd373889140186d14630a97b18c7f88eac24860953ea241758a6ad93642c86cd034b585313d0df47b, 0x61b4d2b511ec6999333404428d629ab0d2705b08cf588ccce191838893811b59a4cc5e9bb046318ff0652fa886f8fbd1ead65acb58006dcd5c0186d34a710188236b34998bd3748ac994c3046318fce1b511ec6999a022, 0xba55217596b000db9ab8030da695a88f634cc999a022146b14d5869382d8467ac466643011e0cba8005acd26a56c5eebb18a6f8fea8b045314ef119c448aaa8e190dc658fb1796b6d08e03ac100b497ae64122241680036e, 0xc1949b20a64604c0ea410cba8004ff1716a81b5629ff55eab4e102234a28cd5b2e6d6d19a78406be698cb1866402f42a33325704d1c147a8d0d046e24c4a7c90f3707dd0142ddb35192f8b4968b6e1500060fc226f800532, 0x30c2f59912b8268dca3546a5d55e2583c3586582e38609e26e799860006fdada2f64ed319f352654100d2ddd6bad4d56b261f2d5100360682702e565485e6710a47d86eae8b6dcb32c000dfa2f67cc9dadb52674369a61aa, 0xabac99aa1a51f2094b7e284017751bb22682d75b641367a2f495b320a800117b4c64ecf9adb3a6a43698153dc1949b20b114c8b98cdb03a9043000b53654ab5572970ac1019335434a3e41296fc50802eeb22682d75b633d, 0x257914b5a3862355d81d46abd77a980460b2d6126aeebc15c83eae05c62fad5b8d22815046a9046a804863df6b88702a00045ea48860006ca1502a00045ed3193b3e6b63699d352c1949b20a642180042a35365461956840, 0x6aef848a589a1641982cec37901e3a9c43780030c9ce388002e7a6b386001abae317c450c30006dcd5c2d023a4ec5e9360ca7a74973615c29838df610006328369a56a2d587b1a664ccd0110a358a6ac349c16c233d62333, 0x2d68e2af5dea61538cde42c86309ac60cba983a9ed463a4c4581ae6c2b55f0a1bec215a9842fb0a966c97a366135e91a986ae4ba8c1d12bc1696e5ad93866f16e97e3ff082290d920e44942cf482a90c2a00045ea08ff800, 0xa8c0982298a7674aa264fab27dd0d91446a0b1c689d0a025279034b747c6bd3df625731f520a0060030c094128001b735a6ae00c1185aa4e3298b86d34ad45ab0f634cc999a022146b14d5869382d8467ac46664af22d26, 0xad55c97e2eca25702d5afd1b2001aba702162fab5572a3cbe02d000af55a172854000db9ab823c1800c36ac564c694519ab6b0cd0113510b2308e08696ac3d9b084634c33d623330b549c6531725749b2296b47157aa75de, 0xa84bc2d44013d5aab951e5f0168002dd5beb8971d6aae4bf176512b816ad7e92f000db9abd36a7988d2bb1063000436ac564c694519ab668089a89c10d2d587b36134c33d6233323ccd91c545a5c1511a85a5bab7d712e3, 0xa6f49c632351f2650a3237468cd1d9419abd646b93475f0bb28f5792fcf47288d9000d69b70230074d98be0ca7988f1ad374aec62a8d2762031b070d91f25c4ca628184cf5b0b34646d14ab3496a2b111bb226495169711e, 0xc1f5c9765797a36458c58618c308a30a36461b4ca3348323eb2897e428000101bc3780030be18c3b73d5b2bd0d6cc41f06a6d48fd2b5013780011ba381f24bc0036e6b408c01d3662f8329e623c6b8382d60fad4c62c3551, 0xaf2c518c5865bf5aad5afdb82bf2af545a9f4b972b05b146f10a0f94621b5931a5146cd0450993821a5b084647e33dae22842ef90de000c3b73db525647ea59404e847e001ad36e0074d811b17a4f4df0653cc478d70705a, 0x2be17608a2316adc1afd5ca1c6e05c6b82e7d0a0732766d0c13c6720fbcd11bb1e2a1f244a247e0030d5dc1e23c400619c386ecdd800c3386cd11a20008bd5621400000e9b53c046c5e93d37c1988f1ae0e0b583eb92ec, 0xad4bf2d5e535fab95e8899b8171ae0e4a5e4c16c507a4ac0c44004abace9e291b44ac001ab86d34ad447b64c64c16451801706e7c3993b78cf14ee256001864ee1dc0018603d07a000d5cd2b516ac4787b64c0b228eb52fc, 0x23e518b4b0dac98d28a3668089a885935670434b561ecd84d314719eb119991e47e958483850e29adcfa820948fc005de8a4aad392820017b2ef1b4304dd1f79064d6001ad326668704233610da28cd297d5bcb7ef65de, 0x5765c5b09f9588c908f55ebbc5f4a3419ca36d12adeca5d55d2bdd44ac9c8d651c32c39d1620190a9ace240132c0030b61bc398649e99e36b099358006b74452b0006b4f85b73572fb4f16f2df25f57af652ea8b4db11dd4, 0x648478cb2b00b9471c29afa169c8264011b04d8cb000c39869f7c491b03600035a6dc08c01d3662f4df0653cc4631aebb18a4f5471a85ac1d83ec356a60e36497d4f378c416f5cb47e30991b51644cf45186d3298a2eeb34, 0xcf87c0f8000d69b7357047830018c6a6cc5d8c55125f57aef54f1b34f311e35c1c16b07d6a60f61a9ba57a4ec42ebdd40026f16f17db968fc6133d28c28d9186dbba291a89713298a191361669064fcabbca2b12da18c, 0xb583eb5196a3cbc97c0c663154497d5ebbd4b988557a8b4dd2b80164cd787c994c50d846133d765064f2156146d1728b5164ab10c63d1644c91d259623c2801d8525cae167a84c378001ad1461f21b59314734a3d87c0f8, 0xa9f75c009bc6b0cd10ea3f3287054106d6c21189d98234a28da135135661149069b2c20c290947a2a5f251ac6f020c0035289ca5c00352746a48003653086100033e6da8fc0035a6dcd5c01d3c0474d98bd27c1988f1ae0e, 0x146089a135135616cd33560d233cde2c44e4ccd5511e1ce9c0de00067d4595500067cd4b159bc000db9ad003a6d8329e623046c5e9bdd418cc62a892fabd7b2255e1bc4c4293e35c1c16b07d6a32d479790f45f177a97557, 0x6c23099ec193c855851b45ca2d456205cb68c899225623c9c93851c1ca20c0036e6ae20c11803a6cc5f0653cc478d70705ac1f5a8cb51e18cc62a892fabd7b2ef0d9b0d4dd2bd276b0cd10ea3f3287054106d6c211b101a5, 0x63154693b1018d750008d925f57aef5ec895786f1196a3cbc87a0f8106578be1bc2c83adf7a7020c168000da355400de0006b4db9ab996047830018c6a6cc5d8c55125f57aef0d90b54de9e6234ae20cde3266bc3e4ca628, 0x6742f0418006a4d0c2d000c19838118006aedbb0600104600e9b53c62f88e9ba570b4cd9a4b612e2d799606d58a1199a351146cb8113563566988f06919eccd62003000d5c11803a6cc5f0653cc478d70705ac1f5aa9ba57, 0x106658852ac0002f06c8f46acc91a8ac434a1b4ca62832c0005e36e2acd01b08f40002f1b705a68acd06c8006b4cf47c86d34c6947b351178001b73226a2c8cf20f6184d87260f96bc1b4231a6668ca42d33368020c41800, 0x106d19aa000674481a300032c20c8f34300008f07ae1558abf0860ca6eadb0a821640c5c6532a682d0800357228d04001961064ad95000a4b5915dabd6400030660f590af40060cc1aaec0053da6e7495b000c1e90157800, 0x194db5d180032c20dab9f7436451b680032cdadb6000106d8095db2b6c4a9b58002543e436b2634acd1a88226ac4b0950006b43099e8a30da6531412a258c90950001dc34859ca06c0002fed406be0029ad76576af5ac800, 0x159a273c65ec93aa3e0c82f87881c0f8f6002bc5665cf1380035a7a30dc002e778cbd927547c1905f0f10381f0bc0035781f03c0008332c40c8180064ed320bc170018311cc170006584191678c0004190f74a001acb17, 0x9672f8002ac5c32c6598006ae9c2588006dcd6a55b266bc3e4ca6286c2cf4f215668ad456232264847a558006dcd619a23f328704368466c26945182265cd44d59a66ac1a46791e588cce55800bd94aad05605eeb5e95c85, 0xdb42800500c994040036e1ecd447d1a53281b680000bcd4e18cc2fa4f1ef0f2caac151cf1c85bfb12a55a5797d786f113498f5aec4af79d9656e3b1860b60a7b8005f4b3ea4cec000c2ee3dc563731c00134bc64d000240, 0x58ad40ca2556a00019f3506a0002e7a32464003204f7a79444f1c179ee0029c3198f790217801a7878d813593eec62caaf722f03eb802f49ab947cd4918428d918a40eee0e888006aee0dc1800a146588b91700140594b37, 0x7cc84ac9452e63dee81e76cc1a83734f07e002e761dc2f860105cfbb0ce1b4b6a07c7f198b2f65b794358a40d8554ad32169cccca21e6286ca1a7b321f62fdaab3c1c21ac0050a6a03b8778f0b6e3c00033a1de3bc003e1, 0x18b44c7d800bfb7b0370a6810fb8868f70018670d9970dc002fedecbbc4df1986b81043604bf5c5342c554260d6002feddb0d41ac000c718a2985886a0003d1ab83f07e002e7617b9e0830c5d86701ac1f9fd660cc5970a5, 0x1549ae04db31ef09ca18001e80fc6cdfdbd86d09de25c5a1aed98f78563ec001b9c4f6c87b800bfb7b0da620bbc1ac7b9431f78ca1162d7dc3f1fac0b2721ac005fdbd83dc7dc22c5aa15f749618e50c0003f1e97f6f61ac, 0xd4fd49cc0dc53892111430003d01f8d9b663de118fb0017f6f61b41f650eed86b0d60007a03f1b23145306bb663de1186b00177afedec3681a87e3f52724ec35c0dc481ac000f407e3647ddfdbd86d2ef3ee26f8cdfad0b, 0x4d656604e251d78b64d95a0003d01f8d9b663de1395900185aee15b28a00035decbbc31c628a61f850f19bf2c658f866496286002ef0fc14c31463dfd0d41aef60fb2864da069397e58c866161286000628a61f77787e5fd, 0x192fd49f9678111f0740e80003d01f8d9c665149b9430d77f6f65de16256df950b1549ae04db31ef09cb9800c658f8664962b60001f8d9c664dca186bbfb7b0ad3f221a331fac5026c3de0495a0018cc9b943bfb778728aa, 0x843114370f7812324000f407e50c35dfdbd97789b945c665693950b2e6fc90090dc642b61c3f5b646849b40915a0030d61bc2d8730c8e88126e09f9a084e325fa97f870fc8568ad00186f0e619c2d7730d13d33c740dac26, 0xbfa4f49f800bbc3a09e800bd97fb01600c023a0000f00d62b464800a00d69a81682d3886db8ad0003d01f8d9bfb7b03594315afb086e32198fb89b0c9359026d98f78521ac0003f1b37f456943bd81adf610d7dc4d866632, 0x16c002850d53420019d0d41a80007a1ee3400001415a2cf754cb8f90da6791c24f7ac65c000f4460678005d51845fd313d532e0007a1732fe002e79fc2e60007a1f42ce0007a1e82b40030c5cf0500a0000d2167270a1800, 0x146c8c52077112e0ce800058f58aa4d2927eb9702e0737200293d3882e8cab05473c7216ef5fd1924fc35cab4af4f302acac0f2c6858e51546f15b943b6465e7ecd534035261db63422d8dab5c3700007a22936a0019d0b6, 0x1062f8fe00095695e9c3198f6c0a5f640a793de179e75d1526c02c73ce0029f53861cc6693e40b2a79adecec60b66ec5afc3ce001862d2b367980053863349dacd4763187881d95372bdc8b85481f81cf06051f24fc61562, 0x18320be1e206c85980006aecd99080085f4e21bb19c811ee7b9b8a4f2ad2bb02a78b28f39fc962278158f946255c369fd34b3782ca294f679c003577189ec000d90968a40022f4f67f4003272ae55c00618b9e0ac15800, 0x5949aa0fd805ca79ab75bd5f5130001fc13d2c60f800b9e9a935000192cd0feb556cc515ea80067d441b30006a5131aa800372151a78006aece1a70001b507d9c00067449c93800ac158a0be1e208c848200032d42882104, 0xa6cb28f380085f4fa9c4376339023dd279ee6e0e84ab4aec08f3b302094f2d9594bbc32435aca24e34859b4e69ec61eab266bc3e4ca361185130f20a358ec943dd4911c9ec72d1137000041d10a220005650b9394400053c, 0x6b34997bd952593de09d624ca1ac7c94f8f6001ad14f29e00306103c3cc60964134ca3e4610a36462903b89b8993dc0035770d1300034c4ca9940035747304c000da64ed311ca390008e56b413472000cb50a2584b000577, 0xa706e23dd13a2d87ab05473c61ae55a57aef495330f92a15916657aad0ba0dc000a934a574564001400a8150000d5e0f52500036a0f41e00000401d363c6c0a09b591954580008325b44c0042fa711ee939e73c6c0b0f103, 0xa6cb89665d6ac58149fde5000c62ec536ac187aed8006304b035d252a053da6dd8001405f0b4d69a002b52fcba15bf03dd60014f976dbeaed7ac9a5eab9d7a6e8000bcd79ef45ce0016fae34ecaec00289b191954968b000, 0xbca0029c32095695d815dba2d61af2e40a7987ab04b327f816eb5e85c4b4ab5de500174303d70b14b8a7658cbd0002b013fc098169f547bfb7b2255e1bc583af3e35a4f4c57add6c1e90259cb30014de9eb16bce00181577, 0x5a1796f459b5e9834002d0b80b46f4000576af568d6abca0029e330bac0016f314aeecc000320a712ad2bb02a2c412f65fd8944fef0e05bc4cc298de5bad59a5f1040012ad2bb022097f6f644abc37889fe055f175af2cbe, 0x9953280050a1d43a8000201d43a800357825048001962444880035771b8b0003571e9792f200069896d2d800a0061315800a92bae94d9b6138a80008332c86f13800c3d4fb205265d2bcf06d49a66baf08800c18aed5ed6a, 0xad83292da622cf756db0f9bc81b59324d6c269451e425301643ee2c1e049c691228248f60b0ea99467508c909407755e49182c001adc91922002ee2bc5780001f9dd3ba001adc909200007a2114220001f8f433a6740035b, 0x3282799a3b28378b928a869e78dc000d950ca180036e8b58b80035783706c000da83706c005d6a3cbaebd56cb0705a488f024f3ee092b2a042791eb4d82c0006d1aaa05408000da3553ee7d8006af91648800bad47975d7a, 0x4a306c8c8f171740c4ce507ef95c00651178fddfb800a143d06cac4ca2002803506b458328000c344648c800a144548a800af449c910d28258dc36b2647a69451c1b0b21f41ce4dc9e001abb8ec9a0030c5cf0720e4000f9, 0x1858c2985000db9d6bad000db9d6657001860440880014e29f61ebad83081c170dac99269a5146d614c40e0fa3088ac1247b95e6f658cb3969ff1150003641f8f7cb40001f8d935b9640035882f8326f4e74eb96000032, 0x400cb59e96f55ad14619904c5169d659409099000538a7d05f0f60c206b42eb51ec553dd75d7a58f05983dd76330df15d6cc9e4547c9941842799a3b283228d91e2ec6e221a8a862323c72bcf3124945d6d0330b941fa915, 0x2ee5dc000d9085168006180841080061811622c003ac47a526093f724aeb4005002925240041b2443c5fbd03ca0eb00036e882a90000f94c830b293234c8000ca0db1f29c42bb64548309918a36720959a9c069099020171, 0x5a040e0bdaf6415b3139f7a3d8aaf2de8b3771b15aeb9ef5e963d6f5dd722df41686ec66ebb0722a96d3206d64c678d28a36b0cd14c3510b21f4611c16c27d55221175a265f40320fc22e6f39fc9b168bb9226e222c00500, 0xb095bec559060a988b3dd51f21b4cf27781e68017be449b058005e46c23e59323164175d8c0cec9446126cf09b45f53b8001b29dcbe8001064608c000106338670006b45f48a80020951e9c53ec3caed5ed7ebad8470656a, 0x1d58c9d2e2f8202653ba511600008aae3c3d49b0610382e3e4ca0c22fecad9a3b283228d91c581481dc44283706d705863779c2c0000f44138dc0050a1602c00036e8b11600036e656be1958006415a92dd266330dd8c52b, 0x630c6571915b0c6e6c25e6adf62ac841661cc167657626978af0c4aac42c2ce32b2303e518c0f0dac992282f34aa626f0598b4e0c4580060ac830f2bb57b5aa8f115a4d75d8cc37a5783081c171601b59324d14703c610ce, 0x2660029f31f1614e18b320ac151cf1d31bbc32655a57a78bd5a75db967598755b63ceb2a58c37a163945506b286410003274783a8000832662c00053ea70c80825afa8f8315dc17c3c40d5ed6aafcb42eb08b5d349a95d1e, 0x112e0d2500078c93a079b8001526d24f72660029e536c804100053ea706e045b16160c7c8260c57705f0f10357b04a9e26e6043e518d7e0dac99701a51475982c8a25ea4cd74a3c81f168674da116001abb8747800193a4a, 0x709040194160018604d09a000d5c6e0dc0007f036b2634a28c2c87d10e265c3baa820e2c19416000658873aa000d5dc53870002787c86d29269451b510fa2653ba83000d49d527700187a0b91781e7807c8c2146c8c52077, 0xeee0ebb0001f28c436b269bc6962d0597075d800303576af481c165c760163d82966b4168d9b82c002c5d8860b2cc003205ccc671fc37576af60bd6b616bed8658badc7f163d82ae0a0e0b0f918493051b231b81dc4d3aa, 0x3715252552bc7f5e2d84160195d9d50cc2258fa08032486ddf253ee26c26118cdacb3169bc89800105f0f4121849b851b23b542903bb844782604c000a0057725000c3c41173303a9305e07a4405f04316d7618428d918a4, 0x266c817352bc7f5e320437a936c15dabda7d79c81c170d75504c2608245b143e482253f3253ec368fbb128ebc5b2844c0004c03e527a61b056a963ae0b0098000640c3d4e21b86baa905e9f08bbce40c823036324cd902e6, 0x1e14aed86251d78b5b04d7b656072d468bbe76a0b4c7b873b182dc791a0009b62d1d78948c9d882d058004161546660641600105b280e584d030d7c1600126d371af82c0019f48d4dc0030c9d83b00030f104116c0e9c319]
private def sub_c_0_3 : List Nat := [0x9f192a7fdaaaecfbc9b3fd8d1967278fb9fe0001f8f433193c001542a6d36bb0006b454ca9800a00550aa0005c03aac04ff5653fc0008bc3c41181d386324cd904175cd4faf390381e9115dabda935e31fe4013049e09260, 0x1b2a8f2d8006987bcf78001e14ac82538cb71832ce4f9a38d86a490c84c99af194cb86a52fca796c840d48003552da5b00037e6a4d48001063132e00067431062000cb196a68e597fb8a71242bcb60007a03fb67960005b0, 0x57b87882303a92c66bc133c7f05ef3903c8026093c124c03c1902e63714ae1bdb081e91246cff2c8adcd4e4a7de528a9d761f28c6f2157b541b4cf3613df908d28a3548164516581662d91e490b64d722d1b2cb711646800, 0x8146532e659c9e97e53898000d6e494920003d0f8e5e0014fa9c127208b98dc303a92fbf25377352910d480061d7220bde720787a092bb57a54ebb17c1f28c4abdaa0da69451b510b22884ca774781c32e800a714f845abb, 0x3524cc4c00020744d8c8ca8266a40061e208c0ea488bb60aed5ed3ea7179c81c1786ec67205782678fd902e6a562607812782498246baa1998cb1f62fb65605875c8cba6a49b1649ff979224d6cb435249466c847519335e, 0x27397c00352750ea00050030f974001036304b132c139fe002762bb57b5a990538a675bace4f737299d82d8386ec1dd64a700173d33a67001626df30b61d60e4680062cb82bc2600018788253ea7022ef3b0313149973320, 0x1175e0fbd1ec4f4e29f57e4c175ad7de75a040e0b86d64c69451b346a21f67fda4b6d97575dbaa535a2f2de83728f6e359c386da0aa58eb916fb2fc5c60a9f94f5839cf0dd83a5b75a550003528b917000629c5a8a5beba8, 0xa7d4e045de7576af6b52d0afd759905783ef47899aeba67796e34f7adc6e6f3134bc578625554b3898246b05b06c1e1bdb6c4e40e0bca77583e528a5b0721b59315434a28e090590fa49726c102328f400320c3caed5ed6a, 0xadd670dcc8d60b60caa6402a80029c08baf07dd9053ec3caed5ed7ebad5aa8f1335d74ce7bde5adc6e6ce5e75a098246b05b070decfdafb8d7989a5e2bc312adb62720705eaa23d13c3e4aa149824fdc9295400187acfdaf, 0x6d0000d4903c3d4997baf6b2a4b27bcff8275887c94f0d68f400538a7d8795dabdafd75845de7ad4b41905783ef47899aeb2a8be31559bbca55000538a7d8795dabdafd7599056a1175e0fbd1e266bad305e75a14cef2cf7, 0x1315809fe05c0ed3cdc800a7d4e045de76335e320098a8f8fe9e2cab49582fedec895786f13685d15aeb44c73724d2f31540014fa9c08bbcf05f0f103130d64d4d78266550fba3d630da0dc5953a0b96b8098000bdd7b595, 0xb8d71c98305b65608692ac5c29020dd6b4cf90518957a78f54980001064c0980006744c0980001174e18cd78c80262b05fdbd912af0de2a8f4faf3da4c7f4f165154a626e6f313498f70eb5cec5f171ecab055cb650aa000, 0xbd37a8aa30c630c82a388ba7cc0d7dd4958f5bac02605b16aaf5af1b7899c001301174e18cd7813151e9f5e7594b8c82303a93601639d00005518c08ba70c66bc098ac10dc35e40bfb7b2255e1bc54faf3de626931ee1cec, 0xac04ff02930c0e5518c640bfb7b2255e1bc54fa9c08bbcec2e63b0c26973af4dea4cf4f16934fadb636e82c75eb524f33ac4ce001acae8640eb0002605b17aedf34f000262b013fc0a4c303dfdbd912af0de2a7131c9a5ce, 0x3a099eb5898ac04ff02930c0e5518c53886e1af20319bfb7b2255e1bc54f845de7b7b3b2f5c8dbd434af4db2b9cc149a5c791a00190560c82bdd7b53cadcf5563b26a66651d6a8fc5d2340022f51ea3c0035a306eb400098, 0x91a001aba678380006d41c4ce000e806d64c6959a351044d588f9d0000d69b70f92e26531433d6c2cd08f95668ac91621d0001526bfac72a80004c56027f8169f154630c80986073a099eb5af791abb56c533ae8b1c98000, 0x5eebd8f3d77ae75e2b62cc61b4cd79aedb7b3b2f5dc7bd44d2f4dceb1c000dc898ac04ff02e07260326f6547a7d4e045de7a4d59565578a261acaa3033a14113315069b410004a7a4a90e820008392371f4a7000368d5504, 0x5c67f2d53126828c84f49146255eeb3343fb8a94ba9ec540011909e1f28c4aba6549acd0fecd952ea2b15000a005eeeb0006ca5ecbd8006b4634c68004ca53da6dd00004c04c560bfb7b2255e1bc54fa9c08bbcec806fe41, 0xc3cb5ea2560c09778740e80018799a1fd4df9800032746797c00538372262b013fc0b81ec712c0d77429f18d2617f6f644abc378aa388bbcebcd76dc8b7b3b2f5deabd37389a5c6b8ec3582d78b6479d81d4958f5bac0260, 0x5ef98463577a66b32c70006aebd97bd733ceb9b30b6dcbf9170f2d7a8f9840035a106d5e802f65ef5cf182ea5cd5d1668be30d4cf2fa4013d9147ce1e2f61b5935606be69451e60bbc3a1a887d11b8a716b7d7504e730800, 0xac14fa9c08bbce6e68258e2a879f20ae65f64b2b506b558b85205d068255000098a098aac7130a8f4fa9c08bbce552b63035a54d8aa0005ecbe298e2a0006e44c56027f81703930a8f4fa9c08bbcf6389606bba18aa98ae6, 0x895786f1154bcc4d098547a7d4e045de73cec0ea49b9b873b2e35c761ac171fd835940046f92c0d7742488284703e4610a36462904dc4c2600004c560bfb7b2255e1bc4552f3134a8ebeee15c59d8c72e31b90004c04c547, 0x9ef8febd9f758f47abd5685d6550002bb57b830df0986406a67be3fb0d5ed6393000183081e1e82ecff091b81300029c08b131582f65fd895786f1154bcc4d0985783733b2e1dc263622c005c6b8ec34dc800131582fedec, 0x9d96398c9a9a4cd657308b0014127bb59604c0ed1d8061cb82d458e00183081b68ad092a82000260aed5ee0c20787a0bac76375ed873025cd6a1251b85c12cd682d1b373b000534aeab1d8d800260aed5ee1ec18c82b51a9, 0xc3d8329323d5ccd673100011787aaf5ecc1840e0bd3ea710df2006bab049d87412b654913524807634859aed1f28c4ab86d34a1651e0449b44c037137847638001b2198ff098000a7d4e045e0427f582b160cc3c41098154, 0x32d428996640014f89988ba5d4c576b20ab0ad579d2656a0029a58e61d84400604a756380008ba7d4e3062bbc3caf48258ea4d53b3130e6415aaac1a95a0c7f08af3b7cc1731933a66bac998006417967bda45d767331800, 0xbbead400133a8ec0ea4ab5bad4fa9c1e3bce22e98d12a5cbb59056027f84464dfdbd977989664c7e152898ca598b7035d65ad4637153087e35b0350c718a2987e15b68397e68e5a8c18ee05c0dbbf994000bcca2fc5f8800, 0x60eb496a56ab80b73328006404cea3d3856ac658c63f56a00099d476075255add6a7d4e0f1de71174ba98aed64158064dfdbd977b32daa62c2c31fd78258b283598dba0fc4350c718a2987e15b68397e68e5a8c18ee05c0d, 0x3fa69451aab10ea186636f9bc0a4a980064e0a41480019231c628a693199c0032063165694e2a5995ad83ad25a95aae02dcccc0009988ba5d4e29f56027f845903180a8c655a904a6344af3d78b48b2972d95a538a97ad6b, 0x2a75dc821331174ba9c53eac04ff0885459952694ae5cca0015a904a7c4cc45d2ea62bb6e45126414e2b013fc237b2a3c376339018c5d70d6150938d216799655a5769cf52ace665cb526eb6677e254cc10f946255c36b34, 0xb7b76c005773ceb32bfab5000ad482153aef9a2a4accb00b8eedd7f2a600332ab56404cea3d3895695eedddb000c833292c2a6ad69c53e1164ceb013fc2351ce85db0656e87c8c2146c8c5209bccd9a000357723998002b5, 0x9822880034c4a4948000da35541e838006b4d40b6e6a000d38196691847147c9570da6942c8a272428800357724e48000d938a714005fdbd828d91888134d47346573699a40036e75d9a000580adcb8178daacca00186306, 0xbad7f6ef5ecbdb7bef85f227f8457baf1ad76a985cc75a4981782dbbe762efa0a2ae1666fbdfc394288005fbbf37e8e50000d64b2a6b0eaaef52e4127bce4ff08dfd1441a8759197e39ab1cd0706494b34c071847287cbff, 0x51f11678a9c5380006ca9c538001a6249492001ad2f73076733680061d76ef3a605e0f516d9e6b376f582d8b4d39a735e6c000d5e1066b0006584192ecd2001a63274d29a4005e756b0dc35b19b484b2a6b0eaaf722272ca, 0x5941ac9393fc237796956bcdaa72c59fc5079af372518363c681d08458a70000da35542284000bfad38350eb7e341f3566e0007f2fed764dafc47c86a1ff07e0da51cd60030d0ff1fe00134e69cd6926bb26d7e265062bb2, 0xcd58e5ff9cd399256038f139a001adc9592a000df9cc398000df9cd39a002e40c9bfb7b2ef0dc1f942c728aa7e33fabb17c56f9b935959cbd22a4d9c6c5a73800619bbc718e740a38c000fe2831b99ac00305b8eb71875c8, 0x192c16e3a9cb36bd9273c6ad79aec59cecbe732bb26d7e23e4b899418e3145317f4c4d85d94d186a350dab5c398002e40c9bd977b3725239a31c628a61fe3ece62ba4598da2f487c76730004d237b186039cc398002e43f1, 0x259536edb05add66d7e58b3f8a0e58a83000b496a59bb80bc603800a92412eb15326751eb008ba7d4e2f3ab586ec672006b89d6909392ca9ac3aabddbcca28b365aa3996f6df2d25380003592ca9ac3aabadc59449c9fe11, 0xd70debbc7ba4ab313357a1f2540e180026751d2bcab2a70bc8208ba7d4e28992789d1ee93acac80d3941b0e4d5536920f9630bb4e1b68ad6c2d692d4adb701701c30010de55a57a2713a5f52759555dea407ad76f57bb68, 0xa9278e9f5e75075961b86b6338fc9654d89d7589fe11bfb77836b2698269451b583faf55a88c21339694e4de0e18a514ba17818edd08007c31bdd08006a4e854e000598b2abfa83001524a9933a8f5829c1045392ad2b9c3, 0xbd912af0de2ad731ef1dd6bbce847c9713285fd31361668ec92fc6fcb4351ae1b586a1b8532013d31b5f8936c485f21e3a1000c9cf49e9000326fec0785e592378006dd16e178006b7482038001164ceb0538a8e54ce1ae6, 0xa9a138d08d4cb44ff08ba106575864dfd6bc55db0e5c184988f235c146d44dae6886a4d8371e97751802e3ba000f85dd3ba0003642704e0014fa9c08b267582a3953386b9aa49e3bcea0eb2c370d6c671f92ca9ac3893dfd, 0x1164ceb013fc22e872f1c3a8e54d735493c779d41d656338fe1b86b1937f46a1a1774cd0ca1c133cd85ae0b68f7254b23a1000d6e65c95000dba21c7b00022c99d60a7151ca99c35cd524f1d3ebcea0eb2c370d6c671f92c, 0x6c2308f20a364a285c93a1000d94df938270000a9933a8f58045d3ea7070d733a1a4d0dd8ce400d78feac12c61d534e1800a7d4e0999c33c779ea39535cd526b0283acb0dd8c86bc7e4b1d0bd58dec992f9947420029c53e, 0x16c7e952212432672482b7574e85dd000355335d08006987e8fd0005d0c0c35d13c6b138f392ca9ac3aedd6eaae49ce813fc22325691e65cebc2e05be3984e0a2ba1cb520d2a994b749b5a71cc000f5637b266bc8a47c994, 0x5954f89388b27f84464dfdbd84b2a6b0ebb7722ab9ccad76f715305cdaee9eae2e64ca3cca4cb00144ce8303cb4350d084e774cd1af1576c2308f20a36a2c9447e57724211dd000a2674181994382c98cf5ba6c3909ae34e, 0x1175809fe110d744c93c4ec6a79d656409976d9b4564b2a34859d6bbac939e366761731d692d4b38bd6e01cd61cbb6921cd000b2ab5ad27e36f8e7576cbf9b8e6a5139a00099d47386c0ca9d38ac01ae89e3589c79f20104, 0x267582a393fc2254ce1b033a07361b9cea26411a6d250656e87c8c2146c8c5266613426ea688b000998a834d69a00099d47386c0e9c1cd86f5dc821535d1592b42cc208002276353ce73800133a8e70d819042a6ba29c53e, 0x11670c0032747454c00536a7905f11a57a8a8b48213f63f5811b92f1f24ce9cdaa582410004172084bd1c08bac03e41e13f45a41000536a7905f1190446e3e499d39a7eb048200069896099800ab95698f1040014e29f08b, 0xa5534a0297128de8d64d20003642905200020db012db6f3340050032664c0050028e51c00539a7eb066580033d978ad2387e2fc40006d0656e9e9bf100000c008323863e4369a5146294149cd4b0001abb8539a000a983c, 0x2a64bc7cd5e9821aedab604b00029b53c82f88eea0034ae4132f1c34b03e4e80ebc5a1b5931a5668d4414bf1abd32ca3cd2b54c4ed21916301ae60db56c0410005003226440055ea794d800ac1326c7ad24cdaaea498b86b, 0x58f64a69000a78c7960d36ab469cd3800a6d4f20be23ba800ce84ab1d789716a589bcb06d20e22a64bc7c0f90dac98d2b346a20a66925800074255daa9bc0020bdd4c5b89475d36a7988e559d0006c4d8eb1fb49568c8b18, 0x3240007c86d1468c44f8520773d0d3800c3027c4f8004b04129b53c82f88eea003002b04d395325e3e6a2908af55a02a2e8a5c4200019382eb7e69108210000a3a35962394841bc7de59084000a1442084000bbd63eaeac6, 0xa701fa9f36f1998c9e362fb2b75edad133240031063e6df4f80055ebd800697d206d03331963ea278bedbd380002f328beda400007c86d146235149a56a2c82973100fd55db19a7524608c95cb9e8001ad192324001b2992, 0x5357af64f414623514b513254e03f52f5df55d491a7324002af0c9bd83e4368a334a29400d3ea70e0db7b6875ac66cb5380003e5932311998c9e3595632c5cac4f2a9b278b3d3800157af6545a794d80099231973435982, 0x82f4d80190818454c518c6ac038aa806d1936da1b9710d6d84f48b386b2f7251080004212c104a6d4f20be230060047c86d47051cd28a3abd51452829bd873446cf4324ba2d5da562842000536a7905c825450063e4369a5, 0x9e59940060ca8e00f072cb3ef5fb07d7600095e8303cac941800577a6d812c75a2a70c3e9fd64000a0ea3538000309918a314874047d25ccc0f04d5a2a0c002929921d73d0000da355418c90001b21542a800c301542a800, 0x65841b571e8bd97bd73c259870660ec2149eb75682e8b9b20ab6aecdb50dd7e6122787c86d64c8c0d28a35301643eb8dcca0d3352c63d5512dd1f17be5d0005cf3d47a800588b06c1b350000da28c613266b06942809d, 0x3e4002a35305c87c4005006b4db9ab8f4cc200d7b2f7a645eeb9e12c1983b085682e95debb2e3ae9600c19d083c4cd220f92e265061362668ec9478a364711c5208f4e8e467309b1347b2c15a20567c5ef1740008bd3a274, 0xda6945189d6b08c162983a6cbd97bd322f64b70f5a00c6204481f1c084f6a55600eae68b428c324910f941ec658f8663949ac82151b5c5460007a03f640e09bf8e33af20def61f83c001adcbc7bc000df9d73ae001a61f2, 0x5c2b8ec28a313a165a8ac5ae860e9b5322f75b96a12dc3d6b6d130649f70cba2a37223b1a30b221c464f8e0427b52ab00755385a0c428c7f30784392d001858c418800020e8035a1e8365902e6b4493ed6b26668705b0e35, 0xb004b56a1835c87c60f2cfa95582e1875232a71fc9887f20022513dbc2a8ef141e00181703d63ad37997c934b8ebe9832cfa72a8c00500a023d06cb57106659ad0bc64ccd0e0b610daca5623205ecbdeb9ae63cf8d4d2d77, 0xbf37dea830db8f7d2f9b9100187a735315eebda99d735999a8002e45f15c673000c08a8d724bc0014047a0d932d401ad0bc956742d832021c1b594ac434ad4451ae6a6d87abbaf65ef6819fe0ea646f8bdacc5c75a2b7574, 0xaee22c02d3f3cf9858966aaaeb66a48006aec98369a50b2c8173536c3d5dd7b2f7b40e44e84abb60fe4f3ad7acd5b2bfd605a4b32ef5ed8944f6a4d33a734fef7de15bf7c2f15f297953587dc8a756f7352e460d7f2fddfa, 0xc615240034da270dc5688ba6d87ab05ecbfb1289fde1bc53d12225794ebde830f90dac98999a51475902c89d11ae473310d0d503aa4cbc4714cdc8800a6d87ab013fac8bdf1557711752566283afe7c571d74a920029b61e, 0xa517897a9f1c08b9151af5000e45730ad69b0de89e62ac17b253ddeacb4998188b609526a453fa66b28c72ee5e2782bfdc8ab46533631666897f37e704fc6380036e8bb9c00036e8ad9bc005002fd9b00050031c6380035a, 0x5cc2b5a6d1394e9109fd65a4d5260f4bc31d75966283aff79e9eaf55c6b75ea574adabc4f02f95ff7347c994b7a3099a3b24be28d8b4f50ed964de85277a638003e177aef40036e896c580053dc19582ad5ec8944f58b5e1, 0xc6445cadd3328b9ca10e73000d68a5e72000c8c5189a1375373880049d596935b0116b3141d7f3e34c29eaf55c60bd88d74a9a45cf00f918428d918a4134ef6258006aee3dde800116e4582303b610df31560bd912af0de2, 0xb4fd656733c14cd72524bf2c3cc7000b91492b356cae2b4986d9860d7f2e3dfbbe77eafa5f9bef7e4002e6aca22d82303a4c0156557fcd8912b05ecbbd5247c9713283099a3b24be28d91e6f1480c1394df3d39c5de8cc, 0x61f7069c000a4d595653910010dcc744ec6a73973526acab28c700086e22dc8b0460798973560a4d5949f98ec0963a9a53861f4fcc7000116e4582303b610df31560bbd7b2f6defbe17c9730ad69b44e53a4eacb498c744b, 0x595582b5dec8944fd85cc75f6b49865e1bc44d29c5fa83d2f2f35ceadb672f4dea69f56ae0af169e001c8acaad6c3185e1e631536fd30faaebc6b71e65b8939e366bb177e8005aab829818758baaeb6efd000c0963ad1e11, 0x98ebed865faac158a0bdfb4946e2c5d6eb38b8d63b1bae0c3d725a89d96ff323d4824c6c00594636b918d800c18b22fd8008944fef0e04bc50789a4bcb9d672f4af15dd7aade5ebbf40017344ec6ae4445b046076c0c761e, 0x6375ad71ae1bf59aecc5bdce6c3ec12eeae8b658d800b316f57230fb479cc002f960b68f35800a5600445d6db173b2b056282eb41251b8b36b46fd0008944fef0cbcbc53b0002e689d8d5c8b1569f4ac0088b608c0ed830b, 0x1f26501e25fcac65c0008332c4c4988005cd4ac0088b608c0ed85b2b059cd63c4a0d75d2f08d222f78af1925ce88e0ca3344bf1bf3980000303e09248ce8002b05624955d163e73000d3d7344ec6ae458c08b608c0ed8315, 0xb82980cb80060622d825aaa7eb9a95801c6b13ad856b5c6b856ed91adb9aecc5c3b7b9cd87197ae8b1ef34b326978af0c4aac105d682d137166ccb800b9ac0c45b04b554fc00ae622e92ab055a27e4c5ea604ce865d1c65f, 0x6ef929f7bee3058e4784d6cb519aefc0acb393e1099700173d2ea5d000bb6958012d844a0782f4989207ca310dac9a711a58b4165c1cb3000c2d865fab829813000060622d8231bb54d3d7344ec6ae458c18e32ec2d8656d, 0x25000064ddea560073a4121998cb1f248c5edded92b061e976d54fd1d4980002e669f4ac00c4ec6ae4445b046076c2a498e6374fed51979d95820bdfb4c15ad71addbf555335d98b7ab92d1cb3ce90486663221b8f92425d, 0xbbcc1181db0a923ad5bb1b3f0b9142d749bb9b0d62727fb150ed26bcb49b8cc9f8001778fc4dd4e49da8a9f800097d499c196727cfc1f8000d30fc1f8000cfa91cb300187149a930019445e3f0636002ee2b356600285128, 0x4947e2e6dc324b9aed95c160c7e00030360957835928b544c6ac2e6ad76c295c4abc378aef52f00378cb664822449607db2488681244fc28aac159d083f136259a5f49e650fc00019336314e2d7fb1a0371ac1f72cc000c9, 0x6479c72b3510679a002000abc4fd7352f00313b1ab91606c10fc30b6194e17259c4954fd8aaeeab07e0002e689d8d5c8b036095acfc3155bb6a8fc00089cb9ab5ae3bf705eaf06ba5e0071ab91630c0d825584c04a093d3f, 0x619704cb800a142dc5b80031c01289b190d798ab0004000b998188b60863a27635722d3ccb9f8008c518ad5ab54c7402000722c62a6804abc1aeef52f60622d82549ab0c3d875aab9b56898bd44c197e608f93283093125f, 0xbe77d05130fa7555d789e6b38bc1725beae17defe1ca14400035d1339cc331aad26164b2a6dc1b80c38939ccaaf4fd783d4bac79b370a24ae28800334ac0326f662a51f8b8fc6204c0001add1f3f00018a315ab4bbeb5b0b, 0x76c0cd4a800668c987c80431d58035d1339d13b1aaca32e4fefedec1163513056b144c2e76604ada0f0e641f8df2ad4a8001b2a54e60000d64b2a6d1389d8d5655fdbbd7b2f6defbe17c8e744abc378ab5b0b98eb49865e3, 0x198ce220a4416d359ae0d51aa0019d129252000c75600d6ec99a35ecb8a55ae0b764c3e4610a36c27900251339d13b1aaca32e4b064dfdbbc22eeb4350dc804f4e37a9a28b38a624c196a302b00b93212046435e4e535c6d, 0x26d1a06a8001e9404cb0836af49094b0fb7ac1ae3d6b5cd13af606d58ac991824f4da69451b291ded619a059264705b08d51ff08134839b162f83eb8e072000cb0831784b87fd8b7da2fb19bf41fe000cb3576dc43b1963e, 0x5ee1ac9654dbfb77af65edbdf7c2f951339c3249430fb914eaabdbdbb6be6fe66db395bacddc75c8b72f9df4bee7281c8f93283093103c668a3c51b23ce38b8520a16a396b2b8d50ff9a1c9354072001a80d51aa001ad165, 0xae8e673662574e734390ef000ce8920a1000010c75600d744ce7039a78c5177d5a0720017be2aac17f6f644abc3788c706b1a407ed9004a2673b1ac4e27e32445aca52a798cbd3375b3b01cd3fab98458712777555c1c800, 0x370491c192704e09c0035772049c00357248490000da83a4900008315e2bc000c9bd84ef104661fe680870001fe4387f800bbd2d15848798666487000bbc1b900c7c986ac07f800002cd1af3613c8c95930f918428c4407f, 0x83d5b6ce10e3f827844e5717609c0003931d58035bb2668d7b2e0d46b82dd930f918428c695b213498b2d3613c8c95a8804a2673a2713f1937f445801a788b560b1432e0f2ae2275c63557256d6162847790e73195c579a0, 0x730d72c0b7166d72d91cc4c539c6aa728903bc000c9c944de5ec83cb00e4003346bcd84f235164c3e4610a3cb8ec80218eac01ae899cec6b1389fdfdbd822f2d0d21a96c9ae2621342dc1c82759465eb58a2616c3276604, 0xa6c00c00a582106458c0ef1f28c436a3898269451d5ea8b536da8a50521ad278d239a8a446cf21de0029b108630c80c8904a7905f11dd4006308bf95314622eb00e2aa01b42adde1924fc35c4e2e265116e5f6c27a52a827, 0x4522344592963313b2facd9d142cffcb12520007c86d14623445a2934a0a5a899e4621aef632082f6d6bc8d259b3ca2724f0715354e15a58c4deb187e79e4a0ce129001405da928000c9c1c038001572a831421000082417, 0x58689c005911f2c999a06d34a8c674629452134995a3272665279cc2b3014691e6000d4a2b9cc000f863993200142cffcb125c0009fa2dbbc3be65d36630eb190191a7905f119d020800c008f94621b5931a5146294149cd, 0x3cc2352c063b4693d4ac181caace6a6293cc0020c0aa1cb01631959272acc000f01a5354e665052a001a80630c6001f0b6e6ae004518c21f2695a88f634d931949e408cd851385a6966ac67ac4666295a309070a9600022f, 0x4e6001618f90da69593231af33c96304daface0000f90da28d18a2911b3c96180097cb36c2a950000069b53c82f88c77ccb3a000d60b1821054c7c86d14669452929abc0a0e6b26669529901912097522765f97cb36c892e, 0x3a0c61609083ccc654a9531f2c98ac0010da28cd28a5253578141cd2b4cd0cf5e4462eb190191586ce12c063afab19195679d420539bcf6aa8485734f71ce0d0ca950006aa5db8e000d41ad15c69e000cb0ae15c0006ca73, 0xb44b198cd7971c0029b53c82e3bd60b1821000ca98f90da695a8991253578141e652a0e14e34f49ec6400e23996740518a539a568cf5e4758c8046863aeab1ab388179e8485738e706865090000064129b53c82f88c77ccb, 0x5d1516972e52520029b53c82f88c77ccb3a000c00ac1322c61903ac21054c7cde42521b59319eabd4b4d28a36685681435114a734f33192b0a5527838538d3d0957971cb1ab187e79e2b8ce3822503c32cb66210002bad34, 0xfce39c7000f863a38e001405dda9500059eeabd642400094801a6d4f20be231df32ce80032114a5d60c62a63e4368a334a294149cd62e79ad1d754b0b1abc9e600023572d79ac6b18f30001df32e9b53c82f88c84529, 0x52b0172ce29c4929950a7f9ce9fc0022f4fe9fc0022f542a84001961682d0000ef21000e0bccba52eb0631531f21b4cf1a50524a4ad1e6424c9918d3662f4f3119d0208b19195794b15e25f59125d3ab2d04e52ae38e3b90, 0xe42be53ca6c3be65908a52eb18841745a4fea980318c54c7c86d33c694149292b479909001c46740518a539ac9af23172097513f84e74e7febc3384b0ce0000f90da695932319d539d6684daf0e9c005d77ad9605a222, 0xaf28ceb7c1859a42ec31e600065a8510b21600193b4c46761919241ade8cc0039025200e0b8ef99642294bac18c54c7c86d34a0a69b317a7988d7457c67197ebc5864b0e9d6fd79ad4b797e2fdb8362967338000d3120ba7, 0xb095bdc80994249fdda800af962572afab2d67182b900000057c118706ce00010b5c52c52080025256800d36a7905f118ef99674001908a52eb0631531f21b4519a514a0a4e699e62f75d741043cc849c8338586235728d2, 0x2a63e5933b597cb36c892e0021b4519a514a0a4e6a314b0136743ba0014f29b0ef99642294bac6207998a5cb25256800c17c46740018c62a63e4368a334a294149cd33d7918bae8209752b3578b0c20120d6a60ece2b92c6, 0xda28cd28a5052734cf326bc8c5c825d476b2f966d9125cee9dd88d0c768c4ca124ff2c4de0e52080007c86d14667af22319d18a514932b464e4cc899424565eb405168eec00104a6d4f20be231df32ce80032114a5d60c6, 0x32ad2bb212080029e53600705f118ef99642294ae87583198b9531f24a4f331420997d19a32af161972d7c74eb7eb52fd5f9706c52ce1de0029e5361df32c84529758c40f3314b970dc9495a00305f119d0006318a98f9, 0xc9d2c9e60014d9acb17a7988d5dabd630c4001d7eb524a58a31f5bc6fab35a51315a96851e5f16586baf425cb62e05be5f42600053ca8b88f202bb57ab1abf12e00022c842cd252002bcb14afd6a6fdb10a6a420000ef, 0x576af401d8b76aeeae0d1e5e8ed4002dd5bf7a1dd0005a2c269cbb50014da9e623576af6a2d7b58eb78002bb57a00c00b1f5e692ab551ebd0b7d3f80014669401a585d81e294259000b8cfe27b466000778016a879990a32, 0x27f5896f57a4feea0be3af0a40ee71052000d49d7baf001400a727f0004104c2321f21b4519a50069603c0ef002d519083414b4d9acb176314f311a59a5154acad660e08cec3a7f5bd6e9dab01776964002e45f3665dd800, 0x14b4d9acb17acc3bc00b546420d001a580e08cd8c595a789658a623b7532ebd3b5602eed2c800a6d4f082623576af44c2321f21b4519a514a3bc00b546420d001a580e08cec8b596209658a5cb0f0c9822351462c6116da6, 0x6a88c9908f94621b5931a5146960220780a4bb122cda19c876078520003bc00904130d5190a321f21b4d28341462952c5366b2c5e9e623576af58c003b2b598382330a56e92cccbae4da1250520004104c2321f21b4519a5, 0xa794d801af65e4c818c317b495e099e23bf75aab92cdac4b7af45685e8960000521df4f29b0030026e19031862f692bc13320988d66dfbae48c800001370c8298dfbad55ca8f2e320800000af6370338000ef00600482098, 0xdeebc00052a6cc818bd78631690610a36462929e0030020f01908b252b34e8579ae55b4e6dfb5c2ab185a7b0f89616706fb12964006180de1bc005680a8ba29725800014a9b2325ec961905ba630c5ed22320008b49f852, 0x646291da9b86409658c317b495e0823af59b5c8dc0004643e4610a36462902953ca6c00d7b2f2640c618bda4af0966a2a2d27eebeb557259ab8eb0562af97a163af4ad0ed400545a794d800dfb5c2ab311d7c3a00cce6a7b, 0x640c618bda4af074076e231308cafdd6aae4c1d66ae3a504118a2f24b2bd294d68bcaacace1bccd6ed6c49b80008f9210f976a002e7a3e47c002ae5e84b20006d1aa9f48c80050a1da3b4000521df4d8018014643e4610a3, 0x83a000290efa794d80180119cc80dc31862ecad7c118af03e695c0f0da694518a5062ce03c08b18d7eeb5307a3d07694d6249b7f67652f370002bc2e3bf75aaf2bbab1b5a2c3e6b49b6620e8001de004dc3210a54f29b003, 0x6424cc7c8c2146c8c3b0a4066736208003714d99031862f65429578a7800c458c6bf75a983ad0a3cb7571c20ac5796f43bab1b61ddde6bb51661773ba0014aefe93f9d88b697ae4840000dc536630c5eca852b4951697ae5, 0x59b5cabca62b28cae598006af8316b00182ec0c36b262666959a3366a20888fb568e800029536640c5ebc00359a6e18c595b494f220e23bf7796b50d760eb428f2c75bb15ee0598b7cbba3200059cb3ec6c570003bc009d0, 0x6dcd5dad5396078316b53662f4f000abb57b05e948f92e2653140c267ad89b0b3476506451b2368a854ab34968e29047ac4af05819211f66ce1421ce196768d3155259b5e6c394d0bcdd073cbb0000802f05e000b941e640, 0x82eb595e801a6d4f18bc741f25c4ca6289763099eb61668eca0c8a3646d14ab34968e29047b515895e19132423ecd9c28439c394a59da3a8a988fa55259b646bcd8729aebada5109821bdc63742fc5f80057c7ec5fa60800]
private def sub_c_0_4 : List Nat := [0x5ac001b735aa7988e0bb5962000475e25c5b75db03171f25c4ca3616c4cd20ca1580f8862d94d26c8c82c1a4580060869b47d8690001944aa5c5b0ad666c690d200067d24d9b00067d3316b0006b4db9abd396074a7062bb, 0xb66ff8068006dd25621e212ba001ad625c5a660d68b1844574ae5622b80019a1c16c3909acb10baec5e49ac092b24ad9c930019099a38537a851c6493000d6e4a38c000cfa90b8500172d8a31f5b1732c3ad966c001adcce, 0xbfa056ff812a81582aedd3c00b5f00d42c064808f604b62cc88e83e0016b475e25c5ad66ebb60630c5e9b80d1d00069e22da8b88d8813d82f698d206d58ac98d28a3356cd3213510d2707218f66c2b599b49326c570ae9f5, 0x6dcd6abb8032f4c987cb3d6bcd84ab36242b34226cdcb68f46505793e8ac6a79bc58c27ac206c0000830ee18b9f85cb7b6a07ccbdb4b310d86513882566a15db21c0690101910c355cab5a38e066e654b8a0065a51194155, 0xc184804f1bc2beac62fcba2ab779392014d64800035a00791dae1aeaa25eb0660ec1f619a21202bcaca2fcba26c556dc1200008bcaa955001582aea7c412d70aa80023a6650291e8664d89000067d22c8f00067d3188e800, 0xbaec620cd27aa243c361ae2415fabcc407a26f0b01988666b4aadde07c00001e0c867150aaa7235a001ad36eaa200f065472f4d449b15f1c6171593a2b015a3291819aefb077198000cfa4095f000d68019aeaa2cf4ab215, 0x8e64d9379204e4d72aed554108b13f431942890cc00045e9f490000c1951e9d803c475dd65adaafc1b00036e6b52ac01e0cc1cc99af0f93280f9b0b62184cf52abb2c5a3af129e442a55851b476a2c89a35472f55dabbb17, 0xbbe9adfe199062df0b00006b4d5e938032f46ac67b51c181d5040c19082007738a6e6e217c1840cd658c20006b4f8706547aecc5d8c5519a400cbd5af382d851f9940da28cd58cf18411a9de0eafd5e707adb480f46741af, 0x4bcb02839e1001464d7dd7bd89c937d0e26c6d07191e309228776217d8660001bf3c26100035ac1951ebb31763154669527baf6bcca06d382119970a334ad851f8032c0394cc2b10bb340901ae6b917c9b184abf7b062a72, 0x3a35f01f0006ca6fc9e13c0004daeb8eec430c6d9a2a44902dd0ddf580060770006dd75d8bb6123c6124546dc427d61b1f4000f84ca06d14751eae875baf6bc6153b4df4389b0e323c612450eec42dc605bec0cc4ee3c818, 0x47e650e086d08cd84d28a3044cb9a885935669834e4319eb1199b461a36bea386caec3af1297aaeec5eebb18a4f54487cd22c06f157d1935f42ccc55d0ea784901ae6b8820fa136182200774841c6dbdbc13b279676bf2c6, 0xb5b8109e97a6b2c618b8e8aa38971686c6c2310e09e4866eca0cb5134b122ee9553f21b0000836dcd68b886d146cb1a8b466b2c618bdadc3c3a2a2547aa25e83a92f1820f81a06c000db9ad60c9574ec01e0e07cd619a642, 0xc3c3a2a2547a4f544bd2c621eb1c97d79ad00f9e886c26c3b80700d000db8773612e2cb0a73511ec3b80036e6b2c618bd51c3c704f22556690647d32689a607141ae7d857c720ee000d684180d68c4bb0f544a8eb1abcbd1, 0xc7cddf17b4f7dc1b00052b0020392640f1998cb1f377c5ed3df706c000d68a680e00020ed680daef4db0f0e8aecd1a9bd3d3a40340035962ec6006d7caf6b8970d8601a00041b5ab5a3af12e2d6b375db031862e035a312e, 0x1de006fd97ead426006d1e6421b056c3728161f360ee1f26512633483303c6663e3f01b0000ef002c844c052a6cc5ebc318b4800c36b264fe69451b34c847fe2a8a50f18a4e6c920c63b80052b0021b07ca4d4ff03c66632, 0x3714d98c317b2a14ad25d71df4f00086cc46741909331f26506124c66906451b2381e290198ccc658f8e6b77c5e7e22d34f15afba228ee0d8002801811dc000dc536640c618bd950a569172dad77507632578006b3695dd7, 0xda650d2334832c840724681e3331963e6ef8bcfc34f15afb87d00083b4ae9b3170a4c62d21b81de004e83212663e4ca0c2668eca0c8a3646d445203339b16a70a62bab5e407246cd103c568ccc7c7e077000774c820ed2b, 0x5a147acc2dd59c3e87c9606420357d5c0b1ab7c36000a574d98b8526316929e310bae3bc00dba4fe4b806da681ecd866632c7c449bbe2f69efb9f798c2c000294d3948e4b80009884150695d3662f75cdc0521de004610a3, 0x5ca8b49f8ee59b4c6b11600d8000dc536640c618bd950a55e29e003bf7796b52d0a3cb76d45c05dc58000572adb59d70b0bad63b80032083a6e29b31862f65429578b483be9e003002ee966c640d965077623bf75a86bb07, 0xb5b68e20ac701ac84c08f93280399a41985f8b9429810007f17186d33c694518a50fa2651988cc9a4885c3e22c0df8c09dc30200280bc43020001f8f43345800061ac362e05c0003714d99031862f65429578b4800c3600a, 0xda154910d69da630cd1d83b9034c6000a031d8cd00007e364d818c00186b0e0d61ac00001b2018c14a9b317af17eeb52d060e22e9e1b8631654362f4c57692eb8ef00367e945726290dd71d5cbcb71ae0e6bb1366572d45, 0x6eb92874ccf218001a80e91d20019d0e91d200163add1167f0c60f94621b59319e34a28d0a0a50fa8cc4664d170f88cd1a4360d72549d83180006ca7a3b00007a20b3600007a20d3480007a202334000fe0c213c94c51c1b, 0xbe44306100e1461b4ca3348338ba17a853c37c463000bd8056f7011bde784002f45e7573158f946379036b2633c9fd23b611468504c887218d70d21d8548430000f4450760000f442e69000231c56760864e24bb364693ee, 0x8bd48981000786f890c0014f0dc536640c618bd950d8bd315852af1691885d71de00c0088b18d7eeb53075a060579dcb4b35716ede5b8d705ddd45b5a8b6d1d7cbf11056393f01b6999098cb2361e1be6bb337dafa5f3, 0xa78c40018f946255c36a7f668850d28a38b82943c64939ae14319e1000c5d9a419c5c6300062b50a604c60cc3c23e6f219e6c2d70d21d8548604000c24c4039230a381c1b46919485e374f08001066586e8dd0003654718c, 0x302630ca06d64c694518a50f03084c88739a78431e295267d32813923c612451f91e0af823b75a2a3a474800a02f0cfc8003281b4d2b518a4e7c229f400036422845001860228450003bc00b2113031a9b32062e1498c5a4, 0x7828d91929148742209cda5c1dcc08000a54d990317af000c632cd370c62ca86cc576929e310bae3bc00d45b5a8b6d1c4127f88c4c2de01b69afdde5c1b636c95878aec86b957b5aac2e1bd99b877e19b5f6be97cef910c, 0xa6cc818bd78006319669b86316543662bb483be9e0011d2b94c0b213a03b488e234657eef2e4aae4786900e9000be17a2f3b82b55675993c200285111222000dc536640c618bd950a569074ae5af14f001801b740c87c8c2, 0xb483be9e001b740c87c9941840f1d9419146c8c94d79148740bf26439b4ba70c5a3f200029536640c5ebc00318cb369e1b8631654362f4c576907780164274076911c46035195fb5cad3eb5572a40b4179a16b3260400052, 0x27342186f9c2988b3dd57c19a0b014040a824003e1784814001f9a8a60429536640c5ebc00318cb34361b8631656d253c2663e4610a3646291d7d6aae4bf4f0a0200060474852a6cc818bd78006319669b86316543662b, 0xda3e4bfb236a259eeabe0cae580a0205450000ca419baec6270e594164c14618c42e00280c70416001905361461b4ca419404260c08f901c5fd918a46a2154fc85262f5e29e623bf75ec06d453716507480318cb358c0ef, 0x38f1489813000059eeaa122bb93d08295548a3129800b9e9a1150004047e429536640c5ebc53cc477eebd80318cb36b9098a8a6e2ca59e3023a58c5950d98aed20ef00228c368551f29190488242e989145870f6824000a3, 0xbf75aab9591af6b40f0d9959c824611c50ea3e6f21570da6793f92e454d859a1a514a734318814a64c12cc37132e69a7a5dcb02d14ab75cb393cad9c5000575cc2104ba0007cd87484e392c9dd4b2001f0c754b2000d7939, 0x5488409800064ccd0e086d1463098c1e1b0ee39211e1000d8451b17baec621b8997349754ab4f16996727b752b6784001811d214a9b32062f5e0018c659a6e18c5950d98aed25d71df4f000d9eb287e6a2dad40588c4c00d, 0x1d214ad21c55ca8b49fd56b476b6a2981af000c632cdc563bc0086d2669fc971a514788c4c00d14a1e2fd9cdae5646bd8631037e2fb13002e432fa5f2be62600059164ccd0e0b6133c1b590317baec60982533c39614615d, 0x328309d9419146c8c44351148ebeb95914984b90ba622cf756bcd87cae03856930af6740bf0e5a221b000651a002f26097e00028d1407b26000190017a54430bf5f2af77cefc5f4bec4b80053c3714d99031862f654362f4, 0xa794d801801a52eb17bae822ec5f11c0faf168cf02cd1f2650610fa76506451b23ace29044a62707384218980006e0290efa794d801801640c618bda4af16543662b5e8319668e930271572d45b5a8b6d193faac2607c971, 0xbf71a086ddf82c334001961a0340003501d83a4000c2646d4407033cd0334005450d83be9b0019962618c35975874190a442663e4ca0c276428d918a40667362d4db51e31a07898000658668c60008b49fd629961b0290ef, 0x1b23d1a815c25c000783609af256da9a116cd707600032c2c8590000a54f29b2c11315158c3598836a989da3af003cc8a2d27f6b4778011f26506125566828c3b09a19ac84748d0c4a8cb253711e0d8203813b6b52b2d262, 0x26d77c973fc30200193334382d85ac052a794d960898a8ac61acc41b54c4ed1a4f33c03cc8a2d27f6b4778016422c87490dc5a8cb250ec7d86d0971307fc5f8001710da28d629ab19ed7b21643b66500dd42b2600028003f, 0x38a59031c7b39a2cc380137be9ec5500f0003c24ae5816724aa5629bbeb46485bc5746ea509c50003d1119ba000d86070ae1998f8891a17fd96079c7b8144d879800cb393e67e4a7dd084da1a10003a486c0e1e12572c492, 0x58e03ee0d6e5ee45eb5c0f638782e30cd01e0004c545a7814960d36630d6620daa6275e16ed7c58ec758fdcbb4603cc8a2d27f6b4361b81de00c00b0c60d70c6686d64c679279a5146cd32121414a705b097e4887c8c08f3, 0x328309d9419146c8c5208970716a70a62aa4b347d5671300003653ca6d5144c00f19b105ace235bcc5e8200f000262a2852a795ead22c70055f2d52df19a0004c5450d814877d3ca6c00560b186b3106d531363f5e16ed7c, 0x184c8c519947645fd222e85debcd47dbfaaf72d7ea52b8371e788a00a26edf48fabb4144003e17963e8002cd5ab5b079800b2b691740cd0001b0dc0521df4f29b003002d6711b17af0da2cada44950748bae581f650f00f9, 0xb4b32ed80ef002c847490d4645fb251810019447d17e0002f151bed1f40029b0523701b00789819ac6477d3c006004e82e86434a6cb2442660cb2f4411f23081e0a364622ebc8a41e67343b85c0a303dbbe3e0a2000998f9, 0xbc44fc649932fd9289bbfcbbe6ece28b981468c7a9657183d40035a6a0594b2800a143d47a8000403d47a8006dd110d1800c3586f0c8b93470285c8001d38b65047fcb0714001bf3ac6ec005360a46e03600f1303358c851, 0xcd358166d855589020d8f50016fcf298100003e9b0523701b04c0cd632146d2ae4a7800ad531e9976c077801abd4be9244a1924fd79badbc372ef1181cbc0f118de42aed87211584883d4570ccc7d27a6b1671ea002255e1, 0x414665d7ab54b7c7aaf722e92ab5c0f1c4c28f056c1f2b3461585146c8d560a41121f1c38020014f028d7a0a46e03600f130334015aa5bec7a9b319b4b32ed8317007659720f558f3b2b85699ccbccc0acfb36c2968269, 0x646c843689a0ee74074994b608c868625c94d81b88980014d801318b6ad64c8ac101e14877801b5537a20b21abc4cc1965e0d63e4598c22fe0f1f38a36479c44e07739a1440000f0d86e0290efa794d8018011303358cb17, 0xb0ab3445d285c96504c0f9463790ab86d33d1d127a1434a28ed80a50fa235198e91382cb16b600d703aaf24442c8cab4d99c94b1d683ec7bf6f0da1823610b04c0006744404e000a6c0098c35932203c290ef0023081e0a3, 0xba8c758fdcbb6ad64c886c1de0047ca31bc855c36a4f6c2850d28a314a1e0469cd1d22705962d6c103922232379929163ec9426d11147b19a0029e05163ac7ee5852a6cc4ebc0026316d5ac99158203c361b81de00c00dfb, 0xcb426000536004c60c880f37014877d3c006006da8516275e04c5d4aa0b36b3d795c9650668c207828d9089a1d389716a326c19282e3710a20029e5360a2c4cdc00f0a55e001802630262a82cdaf359d72594b0a9016ecd2, 0xa6d4f028b14b9ac658c35932203c361b80a43bc0083c64274074baa1a16c119625c942607836080f6cb2d2a14c42686ac689eb9a06687fcae334005df26d880c1490c75909af6703f6334000010d6fb2af13b3684ba17c08, 0x19b6ace844111cc84e6a441a83340055e0d6326fedec184c8da88a3764cd12a97f6400042e077a9b9c5316689ec6d31f40f5eca3f1765a1a920dae0d026e2de1a8d40000fc7a61f1a0000610a30da6519a3236a2154012c1, 0x34a296f236133d7369b1911de00c009cd0881e0384e2ab48cd3d83dbf63d5f5591bb4829c0bdd26c8963d90700020c838f5000c9c1e83d0014da9e051628c64013186b26456080f0d81487780118428d9186d1485c4ca361, 0x25c68c0006ec9f578c080046255ed5214af0b758edb01f21b4519a514b791b099eb9a1103c0709c55687503dbf6faaed11026d77e3da2244b605eea6c22000280bca22000118957a7814960daa4295e16eb1db603e4368a3, 0x1926c1f655e76d92b27e5916275800003a6d4f077852004b04c8b180a2c658a0cd6b21b1220f926603c1965e20eea8885b0c5b6ac7486d1468c4abe42bc8d8400930346ff2efc9276c6c0e28006a0198d8000302e549bd5e, 0x3704ecce5df3aca932c1100003347c86d1468c4abe42bc8d869b53c0a2c518c802630d64c8ac101e1b0dc0521de00c00a442660cb2f5b0b5641c74baa2207149b1b43ad9624aaa41926c0ce55e7a0ff327907000006490f0, 0x20ec84e85ab11a14ad80ebbc82c8363aa34a29518957c84d858c991370604d1bd226c6d10c9d6549960e280001e3347c86d14600960d36a781458a3186b23bc00907642742d588d0a56c07586c7548c4abe42bc8d858c991, 0x4b069b53c0a2c518c3591de00483b213a16ac46852b603add52312af909b0b193226e09b1b43aca932c1c50004429b002630d64360ef00241d90baa81eff0e29c500003c668f90da28c012c1a6d4f028b14630d6477801, 0xbf66f1f56504ee6c04cc95b648881e80020e3bc00b210a54d8013186b2742d80eb465928078cd1f21b451ac1a781458a5ab11b8b6f20b20d8ea9b0991220714981a373b0204cb60b64440000cdbc81b0e29ef01e3e4368a3, 0x7b32c778013a0c84999940d8911478c681e14400536004c61ac99158203c290efa7800c00851632c52bc5cd19a3e518de42ae1b4cf36134a28da89076427426f0b2b616ad8eadd4283af1688d2201103c0709bb5687503d, 0x81e3331963e9b6ddd392b09a7268f60d4000d6e8b9100001487caef20e6eeaba6a18c318005fdbd83e461323328ec947aef9b66b021852aaf77cdd8c619a0ec838007c2f2466800a031c463000a031b029000a6c0098c359, 0x996741743214884cc190f93283081e33476428d918a439a1466dc5a08757aef06b3589c82919c18d03f1f377c5eac2da9101a8008000033cec61ac8f9184c8c199947645c5b0a576409118a319322006af545bd80f06a107, 0xbe57cefa5f501ec829559f576be1d6aea57b68045d6a5a15b166d79afc6a71fb182593fe098f9ba030851b23110d444de5701e0017b2f7b4003c001b80d800ad052b5ee0080006c3703be9e53600203c012c1322c61ac83d, 0x2a668c005e40d841da8910000db9961070002fc6a0ef000c82b3573ad83198456a1a800085ba75c4d04630002e21b0f20bf000658418bf0d800000b176543281e851000d5f2203d00000801801bd80540c01102f4ac8655e, 0x7419c1e5000740f29d00006ecf08593ca000eb06c3c87840036e678758001cd148740001a56a2734001b8376228450003706ec3c1c500041c361e4376001919b8000c80010035d4be045d95194c5c288ef3463bc00110, 0xc986ea090d841da8a250008506f0de001428cb0de1bc00088262446000e687642e0010a41942c0010486c20ed450a0006a4ced04800640008018efa4cc5ecad7860822cfc9a34043bc001106568080000338a228f29f9, 0x2cf041168004d2f91350000da5c4361e44d2000dd8314d00005fb9b4ba000dc0994b20005f99e4aa000012e9a4d0dc35d5ea520050b2174468b607a3205e8b4001d07068c8000de01e0046610d45104122a2d00089677a28, 0x4faa39168003a1131470003706ec4ea7d0004413d27c000c800180162eca8654139234c4a9a7a0003becb320ad14a4078020060071fd95af0c1174dafa4c02e1b86babcb1c97d8445a954e2a596e297522a683408c93510d, 0x5ac001609e95a200083b515820010a28f54200116a9552a0005fa9152a00036a3834a28ea235105223460a910002fca3a2d0014da932ea352000010036403becb22d1174c5821a9af03bc000efb2cc800180145ac5d3e1c5, 0x39a1719780039a1d195800a4ca846f2d61166a400a8e5e8c4c182286420010a04f62600179bce5e8000615e40d841da8af300186d0d21a000b7a19adf0001b083b515bc0016d5ecbfb7896d0008957f6f65e15b40008817f, 0x172cad958006dcea5958006a22e4001cd0e41c800526542b58008038275816d5e31166a6ce0025cd4ed77dd42015269480f5bf89312a10434c850bb2b65f53aac3312c2c38421ac66c2e4420005e6fad9b0005e6f9598800, 0x26f8cd9da8e642c4cce2286780c0420005e6cf19e0007c2ed19e0001bd5e065568a5285c3954465670d98a2966cce32d313a166bdbf33b00082737b380003750486c20ed450480044b3cd9b00039a2399880022070ce1800, 0x39a1ec3d800afb5c5723210006fd179b13620010a25f4be00077802116c12bc0846b385573021a4c6f8712bb1080000108b6095e2a48efa5203c01801194c5c28d2635304d732f6201582b65de61ac22e2a951bca8568884, 0x5c88cb1f0cc21b8ca4f31b2ce8b5b533c0001ac9b9407fcda8001b810eda4001e12b056000002a934998cb5960400cd1a5f4055b18556bcd8b899c585362d1285b2158e1ed9dd5da9a1aca037e8057559e0002208f99d800, 0x714e31c60007c31e5c6000184c8dc500017f6e9c28007062e85d00032c2e85d0003c8e0c001d0478e04000841df5a29480f00400c00b59604c0f0aae6b60086931be632aeed2d96a92cf0e29f92b0c8563d5da9b4bc64b69, 0x108cf2cab6819d49a0b9a325e7e6aed960d70dc420001083be948020060059e0ca62e146934133464bd732f6ba8716aed44a9d4eeb628e5b41ad77ad56109f6ac5c5b6f6584a5e3518ba9c098bb4a2e8b663a70ae319e000, 0x93d53566967768e38d7b9b000e29c738e000e2a753b4000008019005d4b36bcbaf00000801d26352402bcacd75200000c37a9ca392cb9b0006ec14b3c0002fd1c0ef000784708e100020c708e1000ce8708e10014a4018ef, 0x75f4bdb4d5e1937f5d4b9b01e00800a323cb8f86610dc65654ac31793cd6581da5a92b929a31b2ceda9b50001c22129480f0060060be5f1de8b59e55dbbc32435b9bb6f659463a975f4bdb4a323cb4f866632b2a5618b8e2, 0x1e00801d5ea5e4fc35b69518da9dd1c5116b929a3c2c7f5116460b786da80057bc1581b03e09c10f0c000e14aa561dd8382cef093519c78400134bc278400280bc5784000dd838070001c54e0776000dd9e1088ee800084, 0x2ceda800651178fd9e2800ad14a563baf75200801bc262e3899035959033ac2ae3ad6c297dd9bb10b3de20001175a294ac70058feca8ce784b92b7d705c2f0800002116c1007803b5d5ee762c8ac0f080008475eea6dbb9b, 0xeaf240036a753654451e53ca00000b194faa39d4800736212b452901e00801801752ebdb52c7788b34e29f9af3656a4b042b0c5d90359b0ac0d70aac4816c2b83695c88cabae3e198437193c5ca05de7f3ee4882b60c49e, 0xc58f2c0054eb06b1de500000422d821e5b2ce6c42568a5200d8cc37b2a1ac67104abd58331ac7590c2f35d72b12b8db50003761c03800073621001b6a3caf28e2d5e1161acd4c373ca000013c91166a575319784f28001b8, 0x7a32abc2cdaf298ae8594cae221f28003a0f91f2000370f89f2000002f2a260997c400171ae1ae4f74001e5b2ce6c42568a5200c381c56d5499e73d2a635c9643ce000009733686b2145e90003f8b8de53cb4b2f38001d0, 0x4f58febc31825826e263eba514c43bc13ac574035be5000004610a3646292260032a6b341ed72aceb8556262b078b2a706f7d600001302006004459537cb8fed2b196543281ebe500000c45953184c8da88a3002c609609b, 0x1c0cdda2ddd3fcd745eb32214159c6dfba8eb356b905af2e1931583a9c1bc2b00018428d918a464000801801608ba93d578b48c609609b898fae945310ef04eb15d00d7058000c2146c8c520025d78ad90003002c09f2aea, 0x5642f4000c2146c8c5200107b9493144ca9c1d83b0001f200c45953184c8c518016304b04d83d19559966856afc158002e104a5bc7c8c264636c51b393289c59a8576c8701a404064430d572ad68e654b8a0065acf4a2328, 0x62f0dd32419acd693176271c0332799f3256fb1f917732a00095b6c856590958006dcd69930f967a653143456bcd84ab2c4648791a8b221664aedb12b0008bd440e000000c459530ec3c1955663eeb36bf24079498a7dd02, 0x4c994c08b006b34368a334a1e0610a501e00435d5e4709908691247825d44384068ab800231006006742754fd3752f4dc820349440007d8fc8bba6400000975e2b64003c008f92e26519a3b27cb05ad8856af54e6d28bd, 0x7d0db01a1641d6fbd440f8510000cb12624c001952a4420db215964664002d2d39af56c445b26668705b080f00400d8bc37baf8feb35a43ef89d669295315fafda40a773496e2dbb57731570b41a4a910836c85659157000, 0x6b0694078020062d195566b496d8fbe2759aa60693caafc266fda40a773496e2dbb577319918d518a231262566e0d27440135ea2000501790cdc00126004c99955a453022c01acdb6ccd0e08b4a736c4368a3184694cf001, 0xafec0a9db12a7e8e0a3d2e6c621c438000da28cd28031161e05280200369557288c7eca84ec4c510001575a5a735e8368a334a00c4587814a0054444c132275e55663eea20002aeb4b4e6bd5b1116c999a1c16c21b4518c2, 0x6304b132c4c92221eb32cd1e797ebcd80b235f8d809960553ad1bf13519b0ffc529d038043800a04d04729a8000d68d40f3000c8144318258996488010da28cd28a500622c3c44c9fed440109daf2b3479d6c6115aacd0c6, 0x608ba99957ab48d7595087000c8065317006006098c6a635aab930859b5b1ae80064ccd0e0b209ff4c557578ad8b558459a6640019031859a3ceb92ae000655933343821b4518c234a295ac0025d78ad9000300222c3c288, 0x6688771549114a0a4e0aae8995e2bf89d52031ab3a4dadf4b96333200021d7c0025d2baf15b20006006bd539b48c5d950ca4f504e488f946255f1523846a51c6333443b57ab93445043248a9a832a000012eb64000cca887, 0xed05cca800002c80960c2146c8c523181371313d087004ba6bc3ebc554cc3b995000c80012eb10eba57c1956304b1990f91850593d0a364622ebc09b7d621c0032032a4b18c0875f000974aeb00600436b269fe994d28a3, 0x8943249d9b493d7872c221bc4f9af186830527d3b2931b043475b320d00007a03fbfa1ab12dde8106b30fe3b16302d5850b15526d990006a01a034000acd5cdaea7a000c809631810e3093d0a364626ccad667d74a298d33, 0x635a984b08b397183412858cb3ac5068001718369a56a267807d5ea9d8d1e786e28e4a1f313b122d8ec52063e84a00035a2ec818006181222440061b40c51c000030da69414b51ba828ccf32001e0051c147abd8d1b1d3e, 0xc3d576b01d25af4f6b0d5568c4be57d7607d342b29ae336ba62f94726d77cedabac45768dee3985851c0035b8fc76c001bf3b651c002c659d62894000002c809606d14669452b1800699648829898276b3cffa62ab93d290, 0x681995c105b37b3e0d73fe8be3ded99369e50acb41bd000cfb189bd0002f0ab0f7b6735eda3ec8566d08b0006ae20ccb10dbd843d1cd2aac04596bda0a4cbdc878001077b3062b6a5843c87800106d658be251d78b40086a, 0x3da528003e16b41b562b26cca28d158c20ea4d9b8c688f25a0b980007e3d06cb5a0064587bb619af370b8920c8eb17329bd460d7017973a613c8211686e2108000bc6dcd6b0f06d58ac9851b58669908611ab38216b21b61, 0x5af5d98bd77acaba4b599b6be0bd219bd1f25c4ca0c26c4d859a0a32ac5c9a29167fd87e19cba368171b7973000d5c652d7c3cff8d74dc2e63e4b894a6c4d84b914a0002f1b7171328d859a2a02ad37627e1f49252a5364b, 0x13e00041b57aecd658bd77acaba4b592fa60328a521b228902bf56a834c207ca350a8c4984dc02e600307caead45280035962f5dabbe0c56d5957496b33751ce953b006108a5544a605cc210006ae2f1b735919503b0f547, 0xa8ed658bd77acaba4b5cd23367486560e6bf4ec97d5da895669817367e6fb0821bafc4520d0f90dac991a9a56681502c82c382e342305013f9393795e4e54644f80034ad447b3121466d1f61872d36ae6bca013e0c9123ea, 0xac17b2255e1bc44f6a38e82284d8da3ec238cd0ca06d34a0a5b782f546fb4a68006b58c19335e1f2d84a6db48d0648a011c00187b3035e6c27a619914000ce88e09f00020ccb6251d78b7062b668c1084f84200020dabd76, 0x2d013c0035a6af879afad7ac17b2255e1bc44f6a38e86b2fb07d02f5c890db7d31a50f44b4b266bc3e4ca361184792da0a364b3e26b85c09f4cdc7af709e001ad3d1c3cb5ea3b586699811fe302d0648b4800179879afad7, 0x34a0a42cb860dc00041b57c8b4d91cb463c654c7ca312ae1b7329a5052165c305c000db8418bc6aed6b0f35fc4a3af168e85af582a3dec13e534279b4cc0c99af3451f2d846203c296558b943342b4a0373feb663de6bc2b, 0xc4b8b42104f4734da936450b81bb182ea2974c57bd335225c5b09e98661080035a6aed658bd36a4cbab181531f28c4ab86d34a28da88290b2305c308d13b512b3acd58d5f4a58006aed658be4547351ca98f946255c36e65, 0x3d8110006251d6170feb5e6c27a65d14b000d69b7357bbcd658b94747389475e2da6d9143705cc609ca13201974d85af32c6681102cc5570c52c284e7088001a61eb296001af8ebc5b43858b343d2d782e0006aed69acb17, 0x5af4da936450dc0a11b9e825eba87ca312ae1b5181a5146165c309daceb356357105e7b926bcf1ee001ab8831e80fc6cb6e6b2c5ca3a39c4a3af16dde26e517198445af51da314b7fd17e685b31ee4d8fea7295539e2b35e, 0x6b451dacb1721e10875e2d472112aed601eeb5d27536a4d914375d92978c17502846e3e5a586d64c8c0d28a365c1641895c70cde02809d27735eb3e2159ab18bb4547e5642858280017b29514b000d5c7a35962e8e6aed60, 0x5d2876bc29013a14018d670d031abfd6e606c26cd2d525153a97634a88c1921d8a0501e9ed842089060148001e87a82200032c2ac210006b2c5ca390f0500a0000836b41081460c006ad8bd346a8e0a0003e11e83641fb57, 0x6b016451c911841e2260d41e6b372fd6ab235fabcb096046c04c89dadc6a2a75a3cd87fdf8c529d038018800a1465860031000c809631810e0080180132a3e518de42ae1b4cf4ff4cacd0d28a3ba94c6488a5052aba2627a, 0x400c00b182580a57c3ad5d422c189c13c97919a3b26a2c94a9b2634a0f44d8ca89959966d790ec98ae854eb2995e2d24c08536c148001b2120210000040a57508b75abe19012c63021c018016c20c4b8b5e20e89c36a65, 0x146c8c52051c7f65574af8b4965ab6d72cbab56fdae15589003e53b5b8b6ee030006357aa20c911c120509268379352e0740d13ee812b20d00029db510030df11e68478254340000ec1ae1b848000b1d6758906200043b20, 0x480ab170d6d5aa0a443d960d08c4ab8f9ad14a590002002ca850e3fb2b6da9dae943a3496e2db24d692e030006306e972364a88aadf06e822979244d99c69d43a0001db89716b6c0dc00001acd10e0a6b452964000861153, 0x59a3b83a00005221d90002006005668681f28c4ab86d34a28c2c8780e8be175595af2c5d9509d8981a0000681f21b4d28031461e1189570b2b3443829ad14a6cb56dae4b843a3e286ec2c35831abc1d00000359b5cafddd4, 0x4cc238005960e8212b452900400d8cc37c7f65435d5e58e1f0674173475803e0006b200dee87859a22e98ac8bcb5eeb559c5f2c1ec487c00000c775720d0b2298878000212b4529006e6cf2d9679cea6ca8ce7baf91b5068, 0xa935b6ef0c95b4bfd869a8b379b1708bda8870c6a41821a0a20a8280002b06050b4d63526ae25cb50146a0005bd0f46a000a1439c600005822b0560001062b05600058eb3ef35c32682f40008330c2ac0011017a27400110]
private def sub_c_0_5 : List Nat := [0x400c3e41734775045d60352baa76317a5f8fd725440f800101051b2a1f0000741094a6cb07ca4c0a1900680ed4c60b8280004403b0760001f2935960e8212b452901e00801ae65ecda1e935911d05f2f9a313a2aeea560, 0x1081d01407c640d671fae6a4cc647055082eb21e2585a5eb8c738bd13a0a00011013c39c00320004d657352663200d669a3b0a80970a40ad6c2acd89d17b66697acf1c00008824c17a0000780181f8f9bbcfe5642740000f, 0x45e09012000c33870120240000a03a56020e1ac83800a4c2121b8f7a5041c0008b01f752b04eca5f511720f700157a9793f5cb5115de0b57af0c70000a4c00800b03c7f4e58b8e2640928420005ee21c3a00000400e94d68, 0x22205eae44656b887e3e1984367637728e16056bee21e001608580b0001a80580b0001049f828e002af52fc157fb04e00c118070360221e000e6888110000e68770ee001e908710e0010a0240480001f8d9048090001bf, 0x15afb8a980001f7f49fceca5ef0d7214d001498140841ee43eb15520d70dc8780000422d82028108d6428da4af14990b202006006fd87749582eb50d7bcab428f2e3b2243eccd2fb28b1ec3d8d60a43c000026095250100f, 0x6004a39b2921020e4c0b90e300b5800c7c330a39690014990b05140403c00956c5aa15f715769f880ae3772d0000886722b80010a18c2ae00104c2f2ac00001304a4c85828a0201e0045eae481f6bb1f0cc21addca3858, 0xafd82ca6953b295798252642c0a007801b5d5ecb40ad2810dec396981e570b5862464154378005e61542a8001461b47c97f328c8da88550861be70a622cf755f06572c050102855000734310620000803106200003cb4d66, 0x15a5021b969b0f03cb595c2e4188b9a322ec15649468ae05ff2911e3181782a80039a1782f0005e6814c600037e73cbf80037e8bcdb976000826039730000815c9720004401e160000d6428a020054e72e90f00759966dfb, 0x33d94b00c1036f80c88843c0a8cb039bd1ae154001cd1126f40021408610c002259c26dc005fd02b7fc0960033c0005ce6832a00087803404d6428d6659b7eebf06f2c000a9ce5dc16534a9d94abcc12932160480a007801, 0x2e73b0bb5548d0aeb2925e8d2dfcea055000441231c3000c12bcd7e3ef5ad85afe601636e02dc2220016f46b0de00001539cba43c01a026b2146b32cda4c8586f02801e006fde0bafd6458214dabc54c37960662154b4195, 0x2d60002a90f006809ac851accb369321605003c008ad2810dcb4d8781e5ac5e862a5e8c90b96900043c01a026b2146b32cda4c8581400f0040069ce5d0ab7529de230de444b40ad2810dcb4d79b0f03cb58bd3865c83152f, 0x2d14ec8886f0de000b486babc15487803404d6428d6659a0a001001af361ea4b042a6b1ed2168ae174d70a4a1ae7240055e404d6428d66004b1ce18bd13b5faa495313a00170a4013a27400570adeb84e180000245cdea32, 0x34982ab03c7f4e58bb2022e5ae07a1717b4bc2a80021f49901028006d6428d6659a154b486babc85cb589d8ae1becc59760e1540000221e00d013590a3599668552d21ac1455e42e5ac4ed7acba726930542a76b084154, 0x1f8c86663e0058fd825afa4cc810b2e2cd95ef29c374464220850b48a0c9fa9a16f24d88780041316084000a4c00e9780a13b6183c10459a1e0002c7ae15bd7109d000c82930030f0f7566d6ba3d4a185d9a0de00014002, 0xc7ec803c10fabc4fc24653a8982d64bc309000088048090000140870aa9f037d7864149887d6ba3c54ecd56761643c0000260822c37b20ad74797f59a25054c0002810e15437a7cb0cb1ec8584acc1e04400142e8cabc3a5, 0x4e20959a8576c8701a40402e280196b3d2deab5a28c332098a2dbaeb4612c2580005021c2a8024f98fc37d86af0c1045848a7238087ae2ae435d63048000c829356ba3c54ecd56761643c0000205021c2aa7c0df5e182586, 0xe4cbea4954906ce09de3ba1702c24000172550aa0006dce98aa00010f4986f00200685e2d539607975d605142d598dbe522a6b36b3d6d096c2d8256b3ee12c0008ba50c10259530008942584b0003e4613231b628d9c994, 0x1af5a963b07a3cb8ec3d8dcd76602aae581f6b31f10d6eefbb250870002fd268550000901400f00400c43d260aa1208b9bd19d848b584babd7786486b2810de9456759b59ab61be62ec295db597595ad8125fa735ead2e6c, 0x4c0980007400245c83c0f2d00005f9e020e00014074a4c0080088b108c11acb17af169070107bf621e1bd5249435eb52c7a3d61d7188700041e0b84800422d820280e94984235962f5e2fdda41c1524078010d7589255e5, 0x86e50056c170900984380fcba3806bac6acf5e6c39f96099b2b31693205da491729206c89d9a13920006ec523420006ec553200006e9d60d87906e8003c27fcb48003c2098130001b20fc130260008bcdf82604c0030ce1c, 0xb0e75963e6c7e4684551b22b3023279c73cae38f40004d2848f280017e908eb00017e91ce78003702044080017e530a6000a00530a60000501d293437004c818b9c9b49695821c900000814074a4cc818be3f576af6b551e, 0x2604c00006c4d294cf50000d8790360000d75780780200275b363f2342640600aa3645da3195981071cf4800576af4144170905a0e486babc21c3a00181e156b7ac6b22c82b551ea4cc5c019c54649a2b3169b285312a80f, 0xa20b8482d072435d5e0041d29332062f8fd5dabdad547983dd710e00ce2a5501e00607a3229815534594adf6600556658cb38b49f7b2352582081b4873cf42597083a4f4c57b1abead662d3d5894971307fc0280006c, 0x305d5d84857a714b4320392c5c35e3fabc028f4acd58d59abc56fb095ec6b9f96081569ce534ba965b880a00003c6663e2d0c803a56aa3d4998b8020035cabf1f9a92272b33ee2d2d3cf4377ca0530d09e9000375551e8, 0x640c5c0156aae5646bf51e3f3526b31693d194072bf53d20004380338a00814074a4cc818be3f0d757800acd58d59abc586b087e58210f5c55bebd8d70ab94e9ca594badc4e480010e00c241a3090000438280e949801003, 0x1f8f86600aba8434f4e32006006a4b047dd5e2d234f0deb85562403d47e6b5bf53d6bfd80650b1a7b4a61cf3dd060fa1cf000e0cfa9f40001b1521ee0002fc6e9ed3da001554d374e7b4001e14ea7ac000dd7267a800526, 0xc7e03f1f0cc015750869e9c641bd562403f27b4da65d3ea73c000bf5107d4000740de7e4019c5a4cc818b86babc03c00bee7ead3f281ea3db964a60553dd6532c2596f47b4000bf8747b4000280e821c01526640c5f1f9c9, 0x45eaa0ff8000054998be3f608444fa9f80000a03a526640c5c43d66af1618fc90f5c47b4001c90040a03a526640c5f1f86babc02aea08701f8f86610d3d273eb3578b0c7e487ae239e000e49cfaf20a03a08700549990317, 0xd7578f686f5c2ab1202db3f2da6b5d1e1b870ecb94c59cfb1f91f8b48c02c6adc2ef702e09ff10ce045d20533484903b5c95a86c5d0001b2a010d8001e881d038001e8821090004d2f6102800370218430003c27fcff800, 0xc8014074ad547a9331710f5c8fcd662d200b1fd7e006714055d401e0072866c3d161d42a59386e10749ed0003768c9c30006e030861000d403086100021c019c50020a03a1cf46472470a550154980132062f8ff11d3b, 0x38407802006640e4e2d50b5e1faacdcbf644e78e50c334cf4800715394e78003c2a60e48000040a03a526640c5f1f80aba821c07803002714e49cf4642eab5572afd478fc8616d352440d66b285a4f6990c5aa14f48ba, 0x758c5c0165d60621c019c500245d191071c202aea00f3d394336115275618b4e5f3da5c8309c339ea14f48009a7188d91ed000d94df93a27400035d5eba803c010013d25a6bc3043935f9a250b7eafcb1292e2764c2041e9, 0x7594ed8baf13d286d70ae2b0c2e80056b6007e1562401b886c00566af0bc17f5c03f00001406babc1205d1681df4e5d600260621c3a1e9ad7478f6ac6af75c1729e90015fac5aff3da00014074a4c1aeaf0481745a077d39, 0xacd5e2c31f9608727362e2ace61d63344425612bd8d726a795c29073d2e32ef935000e28f49e9000f863b9e90002fc9a9350003753498730e001ae32e50861e2a987000120050280e94980106babc2e88b9072d03be9cb03, 0x1c19745d4372802b4438030907141300aba803c0093559ab84b49f7b0f59d8266c3f2640bb62d925024b9063cb2342480c1c6cd3c9a80037018c318000501d2933ac62e009818e01750dca0087006120e28e14aa02aea00f, 0xa770dedb94015a21c0184838a09aea00f002b36c3d67af27b56e1f9608bfd6ddc5b807fd0dc90c7c1851921b000098d95df2766724942a2e4624f4a1b0001b2651e900186d0f989000d94c49870000a03a526758c5c01303, 0x560840ce46272a9b02fa21014000362a54420006eb6643e001c54ee4360005fa353f00002400a10e0a03a526004c0dd60e0a76c5c9ad6b60086eb35783f243d789f826a000010280e84d6b5b00175498c3baca3cc5c05303, 0x9021c0063e1998bc24000b6d6de8982800003c010030020a03a52610e02aea0481c27145d0ad2810dc9ad39af5696a4b04b48c5cac32022e41cb42324ba3bcfc55ea5f536ef36908559d0dacd07059dbd1ac1a18ed0fca3, 0x2ca85d513640d66dbda522e928839681082cea4dd44ba3bd9e52f464da42121b070a70a013544823431b1b6c18b49a8004d2fa112000c4989469b1b11a4d4001b811a2340026966e34c001e11742e8000831a62e800632, 0x8469c00003004c10459c5393498780014bb03db841706869e6b9a700000c459c56b20069de2324c979c0bef34e50ae41a7000e28d39a70006ec1a0340000089ada46098fdac94c4d07d4fa8001c29543a526a7202801003, 0x26b8fedb5a41a42cd821c91176bed29c586e69cb22b78568402462f3d28c8251350006ecf084a0940003a5260044d6d2304b4b0dc0188b38b8fed79c90156d8598d2a7203c00b60c49895080484647d6079a71de6d297c29, 0x6c0d8005cfc300d81bd4d06c0016f4bd456001608b516a000418b516a0003a53926b5e8d3a17a5e1de9300a00400dacb17b48c10459a3a7788c93558ce87d4000740025ad19088a5e274d38000e9498050f001e00801801, 0x614bd192171080020b9a31c41200000a01e1d293037c6445c24320bae0dc001351bc1d2bd5390143c00100300269d0b8770e4cbeaf52fbbc220fae3f4be2105ab2aa2668d9022bb6f03d008d2340911ecb3606c0dc0034c, 0x5021e9cb2a6400de89d961083852a8b31a400c00935a5eda51926a7747141c3bb26a0000532a6403380782810e00607d3906f44ecb084004d65815a5af400d63b21788b34e2d85464b8417d7026a00293003002122078bd, 0x5e607292327301dd97e2046002c002de4608c00033e96a8c0002c13e67cc002092564ac00003002714252323ea000598d2c5f0a7101a70000de9c80f0140a043803002caa89b20b2c2109a8ef6794bd1936926a0000780a, 0x6416584213500002c1b80f0140a043802006006cada4256c120788b3464d4002c13e04ac0052606f4e40780a05021c598d200400c00935c7f656d235960822ed7da586e69d429f51bc1f0d192b81e33b126253e602dfeb36, 0xb48ba49a8000140a0598d21e003c015260164d4f863fb48c10e4dafb4a8421bca08565900580026a02c1bd3901e0281408700600595513641658f7c0f1decf297a326d27c0003833de7bc00037a7203c0502810e4d595513, 0x82f98d64affcd6286b5572b127f1daac78375792ddfd06f0dcf987b0748c01b8003a1935180006980e81d0001664d4f81a74207cc0006c8f67c0001e143a4d4004fba04ac81b8000140081b80b26aca9903595cc02c00595, 0x678964825a3784b92978680000280100b606d6595578b2a0de9365d050348078031bc1f2cb06f86e3392715682e68eea285451948a983a0000280100b606d659565d0503c007aeb6d14a6b45955f0ba6cb5787ba1a045e2a, 0x1eecf164e0b788536af03a0000e805002016c0dacb2ab2b5a294837a4d974140b301f0dcf80684217f6e9daeabd05d088ce13a1a000037a4d0dc1d25501400805b036b2caabc59501e0a0438b3006004d39f509422d1926a, 0xa536541d3041176bc370800f868e078ce0f00bd192170ef4ef11926ce95601d000004c1045803002715192680d0975b80800006ec400680000280100b606d6595595ad14a41b80f05021c01801af00e8345961147e51908b, 0x166348780030021e0e49c54649a03440f6e0569a7c98cb2de7125df9404c0b947c0f0000013041160dc05b030743800535965400cd18ce4041bc87d865c55f86bac60f00001bd2601400805b036b2cab2e80f05021c01801, 0xb0eb1c7b800ac5581255fbad42740013f0f9811728800017f49fc1ec081f000037a4c0280100b606d659500360822c3c5663eeb36b5d1e3dab229d9115b61e000002016c0dac80a6096bc3708b06e0e870526cba03c14087, 0xf95888200001400805b036b2ca83c5785c63796b08b06e0e870526cba0a06900f0023de1b956208d7087ae529b6b0d3a852080007a21829a002bc2e35c222c3e562ac0b1d2556abcac1ec6d98cd643c0022f53241000552, 0x298840f710400168eca2e51ee00005002016c0dacb2a0f15e01b83a1c14980782810e00445880ac55804ec174957ee8f40f1aeb8c820551ee43c4e8001160280100b606d6595078af00dc1d0e001eb84820d7af65ad72a17, 0x59b976d79f725389ebcd7ead70dd64240600c2e9d8dcadb634932dcb82410128400ae0008824b0800011282504a000b78f9184c8c6d8a36726513882566a15db21c0690101910c32e2801969446508e96b905828094001f0, 0xaf0009818e0a4d974079070aa1bc6be070c27a4ce490280412fe99eb5d80702e0308000001acda4c00981b590035ae8f3005fe7b6b6d8d590ab12053bc46370932dcb82094e2a327022181280004a10012800606d6595578, 0x32b61ca007b319240bf862000734410820000280100b606d6595078af000d6680f05021c1b8b3a4c0e82b8255c36447b8e01a43c000a5538a5a51904081e3bcad65f10c30c200001c2954f2a5976830c002697ac21800026, 0x6b830c6d9042819b21390f0003d107104000896758db000895058c30003653c88600115d6388200003c050f00800a069002016c0dacb2a07421c00837464188a39b21041e2bc0031674982b8255c25ac6bacd1ef97729223, 0x402d81b596541e2bc00f05021c1b8b3a4c0e82b8255c2b34700d21e0004b5a32ad435c44307b301884110f36e110436594e650e560c3ca10dcac86200000cd18de5ac0dc058026060e8705260140a0598d236e21b2ca73, 0x16634878003002b342b8255c3644202d61bc68e0786242f168259b717a57329223b0f9b06190f2522b254086208094002c14064a4002f37c043c0007b0bc218618c3000b06888c30002f328bf410c000018403463796b00a, 0x5980940000aa735e96600b00000c0100f0140a059887016c0f2eb596540de93078af0275668250741beb38ce86f05cd19f0ba87d5081a7014000019f93468081d000016028013036b2ca81d0781ef5e01b8e0a4c03c14087, 0x55e4293805a001428cb11f0ae0005f9330960000556d5a6b5c11d6b0160ddeed72c1e1000000a5a75ac128375d00dc0000a5af87a9daf006f56e94af106e000052d75a75aebb61e25eb32a25685cabe6cc03700002a94d68, 0xc1eb857b320c3c1895b2e9aeec5e1b86faa24bc3c0000c583d70d5dbfb511c285a0dc1ac37800c1eb858184b0ae168310004d21682d0007c2db9ab8a31843e4d2b511ec69b263293c8119b0a270b4d2cd58cf588ccdab60f, 0x19430c2000017e318618005c35dd8bda468695e5f0b400002b0f55dbfb5e811e0f5c2bd9901353369569dab65b6b7174d59aeec5e1bdd7a9e1ad2cb0e13a69ed5a10120890560003766e048090000e0c5a09d0000296b823, 0x1b842ec5b076b36171ab190f00000561eababe005d65ad62288c255046c829730762f5aad254fc1eab1760dcb4a1543c4374b21ad3509d0f00005fe340f0000052d704759c202f66415cb07878a735e8978ac16974689b19, 0x222b6c878006b45e87b8005f0460052d70469381b8c6ad75947be0f480ab06e03700162c703071ee001acbacb0ac0f1a825aeec647000001587812ae8aecad9760c60001017c118014b5e9cd7a0164bcfc56bacab4c3c24e, 0xaecad97611f00002b0f0400f00dca5b20114be08c2d70463dd8bdd7a6f5457612faf357697437bfa1ac4e86e1a599c87d6aafcc1c912fdad644412acc5cb6358d873368d8c878003701cc398003a049c88800c1e18837d3b, 0xad40dc0010f0801e01bb20114be08c00a5aec0c258572675e57653765432a92933000bf42b84b6075940561e296c807bad7a2d6daa892f599576a7a58b1b7f52cad324e27469122cce4458d873368d8c998003a0ef493800, 0x14b5c118f7c3c460450c623e52d8184b0ae18ab52fd0814dea8aec5995e6c6ad30f096582927b303c09105522249039a5b6c72371010f00168ac9ae50f0001950caa4a1000000a5ae08f0f0405f01e01b90faca47c31133, 0x75843eb3d6d5a648abb35fa76ad8483546081e12cb052676607851313a49972d51a88f24609362c8510c925e822390a3c5f1a043c0006c97e51c0050a1c8390000bf4fe510001d0ccc4cc002e80c55c891000aca02c12bac, 0x5f0bdab900a5ae08f07ae121f59d8cd514815b5699351c23df0f3c959c0c6c4d68c56d8ca9a684e673cb78001baaaca9800014b5c1190f5f0bd990572c1e90170aacaef745950ca68243c00037014b5c118f7c3d5941280b, 0x120d51825cc158f25670c1b316f49b164288152bd8b42de9781dab32e24985a0003a0e48b8800b9e8ecb780069d41f240b400153ea23055cb6605600021e0296b823c3cbe17b5676415c98cc37c1f744b786f1582d037800, 0xb8011cbd2fe1a2904bf8003c234468800106344688007153a0bd00037678423847000741c396f0002fd4f9220001bc8780a5ae08c7be1eacf5b58cc375a74dea8d6b59809405d86b24eb0912e12d2f76bb35fa7788d782f1, 0x390001c51322640029759859c794001e151279000320ad616983d6a38000011d37c2ac658bb20b0b84f07e103180005a08a2301bc878e1014b5c11e1e6b34ed5b11f62ebb2b5d51afcb4d6a60f480b6ec6aac244b70b7a45, 0x30995088b630e61cc0033a2024040017f1681bc878371c20296b823c3cbb1a1a575cf5e59031986f544e0025016b3031586b255a8b4b075fabf0bd5c6b1a790f28540ab6b714a932653909c99939096cacc6d0c4000df9c8, 0x2610123509d1a05644e8003e896cac9241a040450bfd7dc4d880800640c1c7bad7c3c793149113e896cac9241a0405fe9110001b0ac959000dba1b159000c82eb8f7c3c1ccd70d09b23ec69405222000a5b207fb1b472101, 0xc4000052d721e5fcc60376040dc0000a5ae43c5a17f318bb2bcb19aa2b9d905d786f878a5a576862288c06f06e08c7b862380abc1280bad4c1d7eaccb1a7942a055b5a4448089d0e66b8684dc1f634a028370018909b5df, 0xabf555ae2121684056010f0001b2421010007845a0b40006fd17b3e698c9dadaad6a67f8e14869857685a0003c2d284e800b355a88c08ac1eab03996f0fa000dd9b80fa1cc000bf4da1bc00318608c1d7f5c5b8cc2d805a5, 0xcc002a3daf3281b4e084665d930d2b51146b158c198aba1d46093629c47ad2984914f20331220006e02e85d000d402e85d0006e03887100048b1382c2de444001bb0580b00061e604d7c130e14aa3dd6b8e413a6b862920, 0x68304b21c30ea1d4000dd0cc1d40060ca8f6bce0b61328b14368a335633d8bb18aa200c2332e2f7930d2b5164cd6293e0e35f42c9160f55ea7e0019b5ec8749e5df556480d72726b95750407572aee0a7184b4b229e4066, 0x11443c888e6a1670cb22bc2445fcc60620008bd3c18c000374bf97f000cfa8e97f00037537922000d40730e6000ce8730e600044669359baec5daf8dc2deed4fc0710bb612bd8758223af12b6081ce0aea911000d7dace5e, 0x3da0002be35b4ac64f20007062c8590000158780585756d5d9aa1c200037687111000d415890f0000281bacb5ae08c7be1e5d272582302ad6d65afd3b5a6c1d7f06262f75d46d519a4b52e006fcc81f5e324e5e35a2ce2dc, 0x8d90359c2a084df610b0a1ccfe5b76c15e870b883e76597b9071b8ed4a4d82ae09dc210ad437280b39f30002fca494900002b0f5399a56c12a88a3e2da440ac6b3d5c0f6a2475b77f2c0868164e4f98004aa89069e58, 0x3c83a6db857b618b5b057aa72ea80561e1c4708ff1f158d609012e46d35f0b7e413fc0018bb5968615ed8320ae15a57bacf122802cd9196148c10100059eb3ae3a000000e2cb2f720e5be0a9f776a10ab81fe0002fd481f7, 0x3082c8d84463c8000dc1b0360000e10230158787131763256190359754d0c590573c9856d80e90438b4df610b0a7f0399f30707f9010b2000385272f62de1284521b40400011b17640d65a1e150426f98ce10b0a1ccfe0b2, 0x3855249f65db63697129ed4fb49e9bdd10c5594df8006ca6fc9f13e001941a1b59015879af8ebc4adb011e0f558abc3990f2226b8f252762e328559e4000d0dac9c2015878133a50d05bdc4373336be17b2e9c57952bbd96, 0x8ccb8d3326044b14519ab0d2d8467ac466790b219a56a2d580197bc98309ac527a778383351993783c852af3328314fc00336bd97c21d27977e72aab240d710220daf96ead2d7a7a2b721b3eab576cc4bbc8044000052d7, 0x26cc64f6d27a6e965d2b43a9ed642312f48a0f823000014b5ce15776b2c5e93837baf879afe251d6d82a8ab6b4a7b61ba59a9e4bd6303eb0808b13e507ee118000dd0440880035a6dd832bbb17631546a3cd2b5e650369c1, 0xbbc32500999971960fa4020cc000052d73846febb8f7c3c954230572883b5acb5f56c0341f31726c1ba93d5174a4beaed4fbd83243586a3685021bd208d0ccb29ae53e9754ce88a4d41180000a5ae708dfd77a736c6d2e25, 0x7c4bc34800640b4d83d9a19e0008825012e00011e0f55ed0daa359c18d7c75e256d8e8e93ba555905522b6d63022d7086206e6f033069001941a1b59015879af8ebc4adb1aa0f704783d562af0e643cf2046182e5de4d5d, 0xad63705d8cf12e5ec002251762ec0011029e53c000b92144280036e7444280060cabb53c649679403b400023c1eabda1b546b3831af8ebc4adb1d1d2774a22d70aac006db60ab1849c916a886912e85867cd7ad632574d5f, 0xa4e19ab2d775d21980006904783d57b436a8d670635f1d7895b63a3a4ee9445ae16303b4310370cc6f01a24504419800318aa349c0188b1ee08f07ae1558abd0b6521da85c850ad29f282bc97b2ceb197c575ac794c76800, 0x2b0f3436be3adaa08b6b2345d296f0d0119d40c1ca0f2476d5d3300006e8ed1da001a81981da002bb359047596bbdd15d2e8ca51bec241a40060c684d0c3335fc5a19800023c1eb8557e0c686d51acb5f1d7895b63a3, 0x11734a93837686d7dacdd61a208db456b5a6c1ee280d3f85ff0780d0018787350b3865915e1222fe630bf80016549d27368a6ed0daa08b0c40340561eaa270a690376b375868ba5046371579980e20b02ed860ea7e01f00d, 0x6c149daa08b0c40ddacd51bace94e156a60f5ac116500ba1181a06807ce7c9793c3695749833201a001aa08b1a2d0c233a808c001aa08b9a4d0dafe251d6d6468ba51db57c9783e0689141102200002b0f0b2aa270a9bb54, 0x2e0da01165021e1186815fca84d9f90d115a3b4aa8220008252b1550003d0aa8ed000b7adc0d1000b7a5d046000090111bc3329148f400bbe088000e61540881f0005bc474110000158780694b1654dda1b5fc4a346db0eb, 0x2e0fc8bf9b43300016f17f2fe0007a1ad2fe001049702e0001b744d2e000088234290000880d11a2001ad1481a2001a1b59c18d7f168ebc4adb0333541175f9a20031ef5d834b1862f54406d275ac3781221674a0f8bd99b, 0x451010d59800000fc6c9b335600280180300001aca1662ec62a8dd76d85fc56a8c30f281f9967277010bf8001bcb5b0635f2e0fc8bf9b42fe002bdb5942c3796b317a4ec62a888bc195f9a20031eed7ccdb685f15bf29c37, 0x6b3831afe2d1d7895b60666a822ebf3440063debb31862f75ea880da4eb586f2161cecec1f0d1290e96bdd843315aeb82d360f5aae2a4e2325fef655f42e600b810a1db9482340e1c8034000de1162b61ba8c30128172967, 0xaee66ee890d3a40f87387310d89c068006b232abbd65afcf2d3e919068218ba56a61052ad2d685d621800312613700a50006b2329da949af6ea0da0866e690c213693ee218000bfcca464002e90466f8a561207c00011343, 0x58c758225463300c8d69b3000e29619ad0009a5ef99800160ec4891300000dd9e10a0140001962344680050b1543964d97f000037062b60af6c086baabd94a8110000cd831a1b546b2d7e9dd76afc3af12e2d6d808806d65, 0x15526cf200037d5fc10acca63852b2af83840029bb2a194c5cd98ab683646858aa1cb26cdf800a6ec5ebbe0c56cb9ab52fb3675c9753adb00758a4d6f73eda4d9800a7b4dd88b2a194c5d2ae0c5c07f2ad3cb4609f428180, 0x3e6000dc08c1180019d11b236002b5363610da6cc9e4000b2d70d74ae4bdcdf80001b4dd950ca62f8315b057b618b7128eba91854330230075dd7356a5f6c208d1bfad95fce12f89a55c8f23417968c0eb1803000007350b, 0xa7b4dd88b2a1958315b057b618b7128eb007522eb066336434c000b5995fcb4ae3b236017a9bf5f0eb4f8bc98ae7917bd6e61362ec411b3e62a82219a82a7f8f79800001b0ff1fe000dba181fe000954cc49b118205c48e5, 0x5ea02d950ca1390708db09b1b5b9699070aa7944e00001b4dd95180194c5f062b60ae00ea45655995fd71d80139072d853d622bd4335912d38b7128ebb175a96991b49c910f99f115515ecc5886d2111c44e70a046c0000d, 0x2695b6ce5e6b9d7a6f51805b0b82df5eb144002ad5c15e2600000bf7f246c0000dc18ad82bd48a6e19801b17194ca8c05655995fd7189cae55d1d51078382700000da6f8315b057b614f588803a90c5cc05655995fd71d80, 0x49c224524eca88b92925307235cefcacc61d57061000a66b32b9d745c62900012c22e7807c8c2146c8c52089136ef444800ac17f6f644abc37889f88b0d744c963596400122763539cb28cbd6b144c2e63ad26193b30241e, 0x14a002b013f1937f6f608b1450deb28c26414c4965d09d929e972e44980bec7611a683e587d5c0da935661a51475b852899612ef6b51185c35cc510001450deb2d60bfb77af65edbdf7c2f90c9116639acd3b259741894a7, 0x2de560591910d6602afc5a58ca72c1570baada4178423ee65c000dd6aa6000060c01aad9903aa00615ea45d6a6e9f58cd132375949380b5982886141c49c41c17d6ea60b5167d982360013eb4d14aa72a6bc91840005fa4f, 0xaa1615b02cb32e66f20d772b02c8c886b30157c9035c424780f99b41c8fb04e0000d8f78f98000d8780f00006dd0d0f000004783006ab6c2a2719002137c1988dd853f954001acb0af6c312e2d1d76d5b03aaa9175a9bd65, 0x56c15ed86251d78569b8660461cc2e87a37c886c857d0422a8ccb202975a85910d61046aefd8a81865cec80007e764cb8006b7230590003701e83d0001c295406e0c56c15ed862dc4a3ac01d48bad4dc3309c640ea88ddb5, 0x15cab553da6ec45950ca62e00ea45d6b618310102b68305405acc613602c6d6e5eab4c2a94ca5c795e4ace5f079101000ad55bcf982c68305405acc0aac26b72020015fc03acc3e6000ec8662376148d80013809806e0c, 0x136002b2d775d446c0000dc18ad82bdb01d789716866b225fc1109c2368084e000b236c2a460c56d8569ed3704600d8b8ca654c450102137c0b023b4182ab3127107489602ba4e79a8bd4f8e5aca04be011c83331b535a02, 0x4180cc7220d7050381582fade838002259d2834002de8dc830001363680388e2087d83910580044b8990400022003807000a6eca865003bac809019363683908e3ec4080010491c23800104d0f40600104b16404000e689b, 0xad4c22b9317007522eb60c56d57d0ba0eb00b3163d65aef5bd7c3ad5f6862c488859f66d070001728610c0006dce710c000a9157d0be0cac04bca5d3da6ec45950ca62e3796b003bad6c15b11b016b304da044e83b505b95, 0x598838005376543298bdb0a91830a5d7241c4fc03d809d889ea3007000b929756fc0f81513800ae5644bf803bacb302f07b0e5595a0807adebe1d69ec43126c2127243a01c0020943a8740036e88e874002c13d87b000537, 0xa7ac457ab17194ca91a0de5ac00eeb60c56c46cf8acc25e85e2ba36336eb5024ec41686076b950fe8100032a194c5e0e23517a8d800599b30c218e58b46a0017b24e8388d00020eacb07005acc1135d1188005eeb9aba577, 0xbac82e0e0bd2b80c29821842e82c0032046800ea45d6b618315b19bc82eb6bbaccb007c50bcec4315803f92f46c82d058001728d91b0006dce811b000b61523062b6a6e00d8b8ca65401d18a04b00b32b2d775cc01c00537, 0x47019d0b92f9f064a6b8e4a939691d3fe35c82c002dea448e8001cd0ce19c0054d1339c51c0001bd523062b6a6e00c03b20b0ac668988e41683ab2c1c016b312203024e26ac102b08a8340380039a2684d0006408d001d48]
private def sub_c_0_6 : List Nat := [0x5eab4c442383cabe0038003e2b3acca380015dde5afb1248c049000a6f644bf807416ca865317b61523062b60068c502580599596bbae640800001d48bad8315b5376416158cd1311c82d0756583802d6624406028ac0388, 0xa7ac446f2d6b618b475dd61c61a9018ed0ca831020005bc194328006a038c718001ce2ac4e000044037062b60af6c316e251d75229ed370cc00ec897f13801d05b17654c450256aae4c208d092016b304db09b00e22c6d6e, 0x3855fd665b01d7897168666885fda0948409039dad65049758a5d6a2342482f072ade82cd7a3b05e2480036fa7c4f24423b00082505a0b000d6e8d20b0000369bb170078315b057a9001cec8ca654272bfaccaef854119c2, 0x66577c8b000640bdd7b319c188609e3ad385658f1204384000e6a9a4080005cbb3384002b2d77c82468000073b383006ab6c2b4dc11b17194ca84e1be1240844900001b4dc650226558315b6150af5201180362e01cec89c, 0x3ec7040060c12590406ab60af6c312e2d1d74dc03823c2ac80109be5c64698cdb56c0388fe1d91ce08801d48bad0552203037843d019ae38485eae86b22c6448b0005bc4588b0001b20fe80dfd0d5894e0b3464d7b08b47a, 0x14df062367a04d8683b64767891d800172ee51d800640bd8cde0ca6e38801d48bad6c15b388408861c11b41c68e8e11ae3840010b872abb5e835991408000881f63ec0030763537d84065266a9b60aa858558c7d8002c1, 0x35c9c8e10ed00e0016f225b947080000dc18ad82bdb0c4b8b475892a6e01c11e15640084df2e3234c66dab600cc389a21fc3b209011003a917588b1c13ed754e107f47685d97a04aba80dee0c935c8051e116000b79eba3c, 0xce88282200002ad22d71c40340060c00608c3300da6eada9ee150af522d80ebc5a088039d95ac37812092640084df0e75c6b80fe11a1c4d108b56b17637169ad4614910185c1b365bd78dcbb7ebecde10f0bc8b101a0d, 0x3221996bd5014409c4905e0008513009200085013827000091acb430af6c316b207540040164146485d97d5e19219b2d4833026b05886600082637866000c64715b55ae089b0002015904c8a320d685eaf05e00020c11022, 0x81e261220920008966f89800003c00b5968615ed862d1d6c81d506b0cd58aaf09269f16a07cd0488248001101242480035a28c2480020913019800359640b5ea80a204e248138006b2d0c2bdb0c5b89475b2075401c2f5a4, 0x1240006f35968615ed862dc4a3ad903aa00e17a9cd3f322c54493191c4122daad7044d800106bc835791940f8b49104c05e000d642bd3fa72379a1db0c5b89475b2075401c13801005905190926c16cadab0f009560d1c5a, 0x20a001acb430af6c316e25640ea8da13b2604ba040ec000d659024449c3852a9911c5582ca06b14a2485d8000d83b04900000ed65a185701ac81d505e1240c02f0003222496b8271c4248003596400040164181e68ea8004, 0x19445e3f826000003b5968615ed80ebc4b8b40685e05e2ed6b802c834bd9024e20e030e282290a91070a55322eaabc59459a2944906b1d8fb1a79051f056b2f8b122c7ac4097a16200134bd322c002686597fd17c98136, 0x18000364951760016b82238a0091964116200003b2049d215aca440bc41c70a5568615c06991b618b7128eb7540bc5dad7044714016410194bc58b192b16d5b006b1d8fb09834f14a414a30f82b42048b00c000e2a79146, 0x2618ccb4c543b2002ef01302600070a55322d65900e2aa1580020c90d60085d8f816c4c1ae1c20008bd53930000785ea8f800017870a5500ed65a185701a646d862dc4a3ad903aa488030588e2ac0324358bb6c024ad9167, 0xc5b5e32f9d90d757aa50ec25e569f653f69ec564bd54cb28111dcb9445768aec8026c5740006c2ba574000205848ec0002617796249408bbe8100057804c3852a9911e0d805ddb20276d6a565816c964bfc926b8a706e136, 0xbc030e12d704400807e4181e5758c958b6ad8035d5e1d84bcad3eca7ed3d8ac97aa9964eca3b9419620447fbbe030004b944576a15c8026c764000076b2d0c2bdb01d78940685e384b5c063207540880164181e03ce2991, 0x1d6ea803968044012dad856c0b8cfe06bad758aaf0ec618992b70220003852ab596400097340f488028c88ce38ab351958505ec66ca52f14a9644937120ad3c11000c1840c068006b2d0c2bdb0c5b89475b2075401c06991, 0x1b8796b91aaa158005aca31d13835d13018000015265cc0340035968615ed862d640ea806417c3c034012e681e910110de0608c83b8431300300000cc3c028c8b206b20097300f68785410abb37caf406c170af6c316e25, 0xae08a9891b9d802d41d3f62556a8902200015c03ad7116d5011539016ad6b2ae60440002be1e00eb5eb000cbfb8b4458e9c4adb035dec21ad50c75282373b141acaa7f13abfb1219555d1a2d964208800007640d642b80c, 0x6c23101e3b2540855a3cd88bb9247616db9a13c000202dc3b00061e5af582ef6606bcd8619db84025788e877000dbb0f2b6cc116daf4076c36d02f0006b58c0da5777d83e9e8ae4a5010c0061e00eb5eb05fdbd822daa00c, 0xaf0b2821e602281783bb266bd0396d8f9328d846225e078ec95021568f3622ee491d85b6e683c00020db735ac3cd7d5b2d7ac17b2255e1bc43a2a389f27b89475e2da76d64278ca4bd5e165043cc01783bb266bcb6c7c994, 0xbc001662e2a534e46baf70ee0030f35f5af582f644abc378aa3aca0bcb3171529a7235d72a4eae21780057a0a95c6b4a4e5f4be6975c7bcc4d02f00017820db735a6b2c91b5e1e6bead96bd60bd912af0de227b51c7453b, 0x6af879af9d2a7ab5eb05ec895786f1547594d646553b0bcc4ad566a0ee31127267254d82d905e0014c572569a5cbe97cde6b8e4d062000ae2b9172d33ae6b303b8006aeb296bb5919587a6685e4ce1deb40545ef5c698af8, 0x13e4f5653590ee32933af75ed5cd66529a66b90c1e07c0b4920705c7dafb19e98f1f23d836b5134a1700035a6dcbdd6baca5ed5cd6653330787ab00c428a170fea7464d14cca28f0b8001b2975188001b04cdb644a83b800, 0x784e0a28438feccaef8220019632d4a00860005e61e6bf89475e2d6b2ad8742d7ac151ef644a27a27ef0b24bc4dac2783c62e32a0711436810c7d05c5c94c41e0006aed6b0f35f3a54f56bd600d58b475e25bd84342f547, 0x6df0569002f09e0005fa650ee0005fcff0bc001128560ac00064843bfb7780780109f0202e5df5612289c9af333098278008111feef85c000604d613784413c0000c00f8796b88bac0d5074decbfa3243510dc4b8b5b6022, 0x201c4585638a1dd47491cc230ebf2cd58d59abd91918835c000bf7e2310005602019884f8000454980502901abd80612c01e00800807bbd7f475e25c5a434bf84fa926d32e88b0ac7142f077a7724730b12a7e8b4fc0ef, 0x4413eaf00c0144b24892fa4c0a40680100f04e9db12a7e68f308c3678bd83a566ad8ea56ab08acf671632fab1040c0065f2d232da08fa000784658cb00020c658cb00070cc86501d80001104fabd4980502901abd80612c, 0x51d59e2d21729e88c829560cd65017e5a69e4502e05c0003c033b7f6ea4ec8a00044b36c828002208dc8180004400b168d7a926a47584fabd4980502901abd80612c00f247309a367830c760faacc40dd4d7baceb1876000, 0x2008055262580a59f80d09e27c2e5d3b5f6b20babb82617a7bb54353524289be13750d66b31ace654a782200008827d5e0058b46bd4925c6a5aa00f21a3ae9300a052bd83a00c258004038ec1941debc0de136a8481acd, 0x816adc9ce3b35e6663fa6b044002f60c714c314addde1f8324359408171f31d82200034859e670180000380c044c618b80ac3cb5c45d606a83a6f65fd1921aad2625c5a434218570dccc81e5df2705163f80700003003822, 0x2761982b800bbc19b1dc098f831c3300081b21c72866000d69a81620b8000cb1130ae000039823165f9f708709e002f1db95a4b52e303c0017b0638c514c030111b2338584110000d6502f60c714c314addde1f8326fe822, 0xbd94a2765d75b44fc64b1b5c815e272caad6b496a5c6bc613df792550e448b606bc75480a005c2761982780000f4a045e1eac17f6f64ecaa0c62a95d6636b92ebada27e32711d3b07813df792550e15cb606bc75480a005c, 0x3685942b887a40b907458e89cbb56555aad6c40932d25a80f2e31c60d46143748a28077a051ae1a03ec27800ca0395f986e0018689086a00001c64dde0d650204e3b81b2287285700001f0f55063154aeb0e26d158045dfd, 0xc3c6b8680fb1d800312136c530ac75800c3c6b8684231d2002b02da13ec52ad5cd63c35c005e3b7331c4f800c3c38845d2809f49e9baec09e00003e1eac1542ebb18aa5758110e26d022efedeca513b16d13f19377827936, 0xbfa1ac690b31d622c7490d2260000612521a4340061eac013e1b86b5b57f47108b00d49f1aaf66b34ec515d724d544690b30197584f8e91d63ec8680600001c64dde38d02b1cbef2cb1fe452b021a000038ec3bd0287d800, 0xc6f00380005eebdb0f56019222eeb13828b4ce41c7f25475e4812a000d415c12a000d66b05fd1c44752b9c23e0590908007067c88e80000f87ab006b1937f6f60d2166030928eb2264e0a2c0a8fe7515bc7c2260030f560, 0xc0003865a00c13e1be1eac038aebdb61f009c03000c3c13c6b80686f58064dfd1c422c89db2baf6d8138a24aa384528f84b24c1ae1d8242354386243e0e6448070000099acc4ec3d58064dde1164a94e33c0e11b63463b, 0x1d827c0003f3be1c00000664187a98d6027e09ec708bbfb7b27652e5db569883185b578c4fdb9b775496a31cb8c13c00560bfb7b045d319d8b929702700001f0f560bfa13e1b86b1ae1c32c65a1d799c031253bc3ee05138, 0x81003000007c3c22eb05debd97f46493f00cc829882763175e7658ea694b976d5a09e0321b940aa57581131b26c5942b8d2166498869c635c342454985600180061eac17f4359131a42cc0612613e3ac0600000e1c205138, 0x2800187bdecbfa0880604f1aafbc691640ae13c0000700c3dc115fd3165005684f7de27cb20b30ae35400007bfb77b0f1c67de592452b08fe6b86849813e00003dde24a41a04c0dc7613c0000726d8a6efbef1b0494891ae, 0x3f64840020922644c0036e89e44c0000781b228730c0b0e4340029e3162b4030f75af8786b9ae1a10906c2221f00006c2164563600015828e3600014015a35c1315888c35c0014015a0910b4831ae001e4a171aa0000398b, 0x80b312a00001c030f735d87868424bb4a1ca04373222b56b90d38e722c7a0a226098ac12192549ca392a0c40de0357c21f97a62913000e0cfd12a0003754b92100001d0b1136b248603257066d09c058209c44c002c1, 0xa815082684c0980010a04c098000dd9e109a1340062427b502a15ad6045740003f1e867c9e80056443ec392e00001c6929e00cb5c27d5f3165007be1e8126b868424444a1df791325444c001642ca4aad892a0014009512a, 0x33282a16ca11706895d64890edca089660760d70396d6fd58cb702a8060a8005cf4b45b800651178fecb680007e744b300007e364db1620018714d95e001778090120017b00a8150017f40d01a00001caebef6e0a1f1d42c, 0x7de4954396c8126b8684241f0001632c7b0e0ec000065ae13eafd611aa4bcc594086e644568f7c3ca78690f81c644c9715d0984d89f12a33c0680a812a8150ad695e3118052be03c0a0aa62a223130b41500000f040b10aa, 0x30e00165accb0e63c004373222b668c982ce5540821f38260c003173e8554aa80000c38d6bd612802b70f0d015044cba82643f1198b975000500568242ab20d8b975001878640ed226002850c81900019d0a815000003e1e, 0x2c658c000202c658c0000735c2ccb3810aeb58dc00540fc8447f3b17290349d93c272664d781702b5ad0d18c850630005ec02e05c0050a1fc3f800167020040001940207041c0100007d3291940006461b83b30e622c4a00, 0x25e2b4c19ae8c0630305d576c688db47c76217c2f800338674cdd7036c0025a3cc0be6880000715a5023043732208ebad63cbc151088fe96867dca07e73ced8300358c271200aafb04c5f291470c00002e163b2c67c00500, 0x2810dcc88ad1ef8787c0e32ea60c2f9ae864e56302220c051cf006362e0e2d2b206b2689742e74276802f800254e5515adf62f94b1a9a229684c3000000c3dca018b2543e071ad709f57eb099186e63cc383bc3d348150d5, 0xc3c4a82f8602eafbc2616c0be00003e1e00cb5c2785f2ba4a81555fac23549798b2810dcc88ad1ef0c9caa2250efbc7198335d180301473c018d8b838b4ac81ac9a25d0b9d09da00c00009502a00cb5c27d5fac23549798b, 0x985b02600000e0196bd61abf0dcc88ad047878cf015025502a160160495f01dadc0a58a5017f9ae59c3005458eb3258aafb04c5cfa58428f59ebcae43440008841f28e00303d630c00000382a00cb5c27d5fac2354c58f7, 0x202cebab8045274400650273228e300000e17c0319186eb5c27d5fac20ecc782a1aa4bcc59401ef878681750983e1feb792d80cabe1c20015272eda52d8000032d7c3c5742604c00001c032d7abf5846a8f7c3c6889b3ef, 0x21502a14684ae130000073be4bd14b800207cab1d694007e8fd9858507c8000d95287ec000f44407e8002863e47c8004689b290cf9000a19460971df00001e04b7924a8a5f7d7c2d875000007c3d1fcd70d0a193464c167, 0x3222b4030f75af878c584fabf5849782a07617ce104c1c6744ae9a29704d9114320540000385f00c6461bad709f57eb083bc3c63e6902a1aa4bcc594015a3dc261c63a23e09716c9155f0cc9afa3050e4e1d44526b9c01f2, 0x280600d94015b878ba98335d1802612a56f1f2ef93b338e525a18c2cee56bad630fc130002d7ac357c97c600763547be1e3a25749b5df970e54b3810aeb58dd887e098002ef014028002f6018030002fe81b036000a0437, 0xbee0027010aeb0172f05f00017ebad630645d66e85f0003654597500001c271676ff0167b02d0be00003ab7c6c4a8adb958448a542d7599e138b3b7f80a0b4278000540187b82203c620c8c375af57eb083b31e354978e3, 0xbe0001501403006ee414086e644568061eeb5f0f0e304557eb0d5303d554978d5076621ea04c1a435caf1ae1a0360c485f2ea7188699935f0a0260002bb8a64b9750004a82f95dc530882f80000eadf1b15b09e840b0a85, 0x5609ca43c9b3326300055fac24be2d3fe6f4040c6000c7d8c87fd6125d21e629993100030f1ae1a1088ba80000e3482602a02806ca04373222b4032d7c3c71a0490d0ae340e419935f57eb081e30e57a141894343626292e, 0x35e62000007c3d77c9d99c365024d70d084217c000d20980a80a0180365021b99115a0187bad7c3c17f12136c5377cba8101ae040004081998cb1f188319088d155fac24bc6abfe6f40400800056080643c9a35e6880018c, 0x20adc950d20985021b99115a0187bad7c3c35cd70d02eb8a542866abf584c412f1aa0ec6c04f09e00003818036adc690142810dcc88ad1af026040cc310ac2439393326bd358d70000600dab70295840f12e2bcaf243d15, 0x7580ec000070980a80c01b2810dcc88ad00c3dd6be1e1a4040952b70be35c27e2442019aafd61aa607aaa92f1aa0ecaf2bc4344c5ea37093f044190ccaea139bf82d08503ab49882dd19c0800007e72cc400000e0a80c01b, 0x15b8910804f167260970d756f21e6199909e000ef92e35f2286b8000378900a14086e6445684f21a15cd7d613be13c00007036061086240285021b99115aadc3355fac207897abc43460c9748798866427800aa34e694b17, 0xaba434000ad2800500de2938c061429910770de4563b35f57c0f51430ea4ccfc511ae0030f0d035c0196b9910760402602a02806ca043715a3dc2797526c4a86b84f00001cbfb603bf034d78d70006441d81403006ca0437, 0x1e3e12e90e4e4cc9af4d650e048d7000018c8c375ae0ecc78100980a80a018036500568f7c3c6b827a851aeade8492e90f450d784f00006c0c285c52340c883b86e35c9716121a8406b8003220ec56cb83062cc97857, 0x86e5001501b0300502601007613eef99c36417c59e2f56e35c9747f35c3424c01000057a450d70000196b9910760402602a0280600d94086e2b4278d7c7cade040b321b1fc9715e91413c0019935e50caf000c498a65010d, 0x28ac2afd6125e355593fd6f315c1684c03066e9552c0d4496cebc649d029fe63907e3e0b698507e0001f9d507e002e1dc4b84c682600010e0a9fe02d6f00b40019c36469c15000bbd64ab0ab2028000030f75af87856991, 0x632c5ec2ac621f60a30483baa0914e0d700177af65fd56013c2f800054ade3e04f0003dc598d21d2b5f0f03fbfb502a155fac295d8112fb5a13c9e9629400fc000078feff47184f00001c7b8b31a43a56be1e1d71fc7190f, 0x1182230262159483700000e95c690b32544baafd6125eff47186e09f4aa962e709e000598d2ca00680a8120d421c150e58f988037140818664d7c270dc0030b619282500000ebbfb502a115d6050aed696225c0029bb42, 0x7dd0249f12a1d6576d6ca02c43f400007ca0fb9fa84f1fc396c905f000ce87e84f00001c080061eeb5f0f0d21663a41f92a0bf57eb092f1aa35c27b59630c5e9386e1c643d5937006f5e83203f0007343206400008032064, 0x6e259cca3206b38d5319f60705000012a5af586afe1e8fe4d8ae93e03604ad6a2c44458a5cd0c4244807694000001d6b86bac39407be1e1d23f471940254fd4278fe1cb6487e8008fe3ac9715d27d282d69622800000386b, 0xd75842fd5f1aa4bc7190f564dc4a094100001ca0b59630c5cca57a2e1040a214100001ca0b1862e652bd17082012ca080000ec80c0635632706bcc1001c504000060200fc7e8f75ae1aeb085fabe35497e1e1ae50071bfe, 0x1c0cda1542af24d963141b04138a08005e6504a08007c2f1ca08007fcdc4ca3206b38d4ac1c1280000032d70200fc35d61abe4bc7be1e1fa500d70d0283344aab206b287f1a96d1fa0016f2c12da5b40033e64f8e0b6800, 0x42c4da9395509a275c00372da1396358409a0003996d2da000e82332da0006edc92aa0009506bac357c6a92f28038e3f94126cd7ca0000255586af92f282c5d0b5373e895e7c1410004aab0d5f25ec831ab192b07067c257, 0x9420d543a136e50b8c11400003f4030f70200fd6b86bac217f0f14035c1342680000e1aeb085fabe357280d009a38c87b7102813872bf738f0349b15d27c06ed6a2253c58a5304d00001c95561abe4bca0b596bead98c317, 0xac217c9555f1aa4bc7190f7fcdc60481426c5749f01ba816b51629e4ae58a6c4a106aa1eed37b0280000386bac217c9555f1aa4bf280d072c360270e321e05072bf738f0349b15d27c06c0ad40a856b51629e4ae58a6c410, 0x1b0001161de90035c0001b025502a122c3bcc0a405ad2ba5882184d00187a692cb5996481f8000200187bad7c3c0fc35d5fac24bc6a85f2543f4269401ae0506c47f4244d89f01b0256b51629e2c5434900ed0280000386b, 0x7fade4190fd368fcb1f632199278860000d757c0c19b2194aa9659dbe4f19275f381d7d2eadf67ef7e07e8001ca4a835e5acb1940268eb1ae3600c043368a15f9429c6436000658cb43ac956501ca35c0c1b4420fca148cc, 0xd4396cebc6219030ce9abc5f0a42e163b420440065acb0664d7c27218002f6011022000038f71d996b2c6505af87835d5fac24bc6a85f2540fc728d81c643d593718ae13086540a84c092bdad7fa588ae8431b0000038eb, 0x4210ba1c20103c00222c504e45040006a30afcca000000e0fc7b8ec5ae38d5855f25e355feb7905a060928fb09a002fe81b02a136afd6124a7784382a1c64bc6abff6f6de1fe02e05c0032d658ca17b00b8113374aa961dc, 0x17781728534e84218c3c4020b8005de8911513902e0003607b8eccb5963282d7c3c4a81701eac377af61b4282a1421a1085d0e10081e0019632d61e5ae3dc760d82540b875e5007e394268d703021cda14003c50542843, 0x3b81a87290c81804400007c3cb5f2d65803c4b86c0f71d99401755fac24bc1f84d1ca44d42c488a90ac90273420f172f45f56f2d1090ed03c00003ad71ee0bab0d5f1aa69d0842b8630f10919a78a8a5b811388b42710113, 0x25eb5c11e07ad2b396781e1ae58a682749635c157e6dade078002d7ac20fd1655f25f879099a0c0f5a40f0d72ba58a5ccd04244807682e00043d5945703c001fe45e1c6050006500200196be1e028360088870540780d012, 0x2183dc7665acb03947805f25557c6a92fc3cfc8da6202766780d81aa8150b00a2c3b8af92bb02c07032d6e051ac2e00a02e93ea2a5120a84e07817b781c63631aae73c476c0f000640134c20d8000cfa3e84d00001c1f8e5, 0x1d635c71b717fade47e83203c0000381000c3dc7665acb0044782d71935842fd5f1aa4bf0f01ec7d8c8664293684ec0dd40a847788925705c38db8b7b820ffc1a81e0003631aae73c476c17000021940032d7022326b083f, 0x8216b702dd50c01518c067640600ac63506a000038c9abe3c1ff409baa4d89f19e02b502d6e01c078143005463019d90038c6a0b80000700cb5c088c9ac20fc728f70203c02f92aabe35497e50c3d9632d0ec03c05c0a818, 0x7e3947b8f00bf57c6a92fca008f0f0e321eac9b882e35c0d40a99ba554b09b3c649d0346b9c838e02404800c1e901562e11b835c000071e00d49b1b481afc8cc9afc643321283500001c64d5f1e067aa0542c0295d81603, 0xf878681ae03c0196b8111935841f8e51ee0407805fabe35497e5002e054cdd2aa584d8c2d9d78c93a069c83326bce3d6b7ee0b9cb1892cf0a2020353573640b80045ea741a80009d756024d93560b80000700cb5c64d61, 0x2ba589114d0972481090ed06a000038e52540540c136459202069c405c00003810022078048065ae326b083f1ca3dc7805f25557c97e50c3c6b8680172b6fc8da13ba8150a05a5760471e685ad7ee58914c057017540b800, 0xbe0fc0f00902e0b872d5f25f9430f3f23698809d83533d502a101409d805813f7c076b563e050c00bc2a114630561906351b00016bd6107e397283f21ee17c9555f25f878da13b037502a140b45895d8119935f17ed6c27, 0x2820018c067640099739db28000163e074e61518c067226450000dd39844c000c9ac357c783f70c0b1c2a16663019d900265ce76c86000193586af8f009cfdc302c70a8c6033b202b18d47e8000223c0030f7020b5c64d61, 0x21213e858e5154418de1647defc31c97c2a49ae0310900173ca9152000ce884909000de62f8e430e0007a21c306001c54f02dc002b556f60ebf572d6bb12be16759c2aa00003b024ae08d906354c6b9d8c9be3b7614a3826, 0x1c2955760906a833eb59352db83ec31092a46203885d1824d8b21b438654cd792023cd70c218381ad80848003a09ecc40001cd42cf41c356e548004d2af8b1e9d5445b0b652bcabb9a4251f2421f242400357a755f2d6a70, 0x26c86f2d4053180006ea822a40021ba5973a4d8da0d33db9632d21085234c0000a06eb2d9056a60f5ad7c2d762f4df0f3441ee42460e5326c5912c9c31a66bcc211e2120000561e06eb2d6bb2062f546695d7296188118f7, 0x1a61c40035b91e34c0000a06eb2ebbb20ad4c1eb59355f0b5d8bd51a6f878a58f71c295484a571a765b29e2b0aabe4a99206b860c540a8000630b23956e02a0540002a75dd905d7ad4384de1492a557cbea122dce55b025b, 0xaeec818bd845ae08f07d6a60f5beb5af87204d6c4d51a6f75ebe0080ba1c70f3441ee09870a551517f40d540b6357d2bafc5f24bd67d9cc56154a99ae2405f5ae16e3068492db952ca6f1b0149820684721af9f117d5f197, 0x6300096bb17a4e0dea8d37bae08c7be1e1c2956fed40b5b57da1a577924bd6316d0b47000456fad45557c13560f6c6c483159f673158552a66b89017d6b85b8c1a124b6e54b29872c41c5b018882013c2d00006e1e8052cb, 0x2c5340900fd2197560c2af2281c6b4d6f2fab3c48e354c6b9c8bc9fb36c658b9beadc2e1855851ce1cd662300e2002eae1e193500032d7a84c0ad69624af586af9662801516614162f49f1a95566c964d685a0e200190577, 0xc3dc082d71935842f83f03c0240b82e1cb9406c6321981c49b1b481a664d7c250e2000038111e00187b8105ae326b085f07e0780481705c36066632c7c3949555f25f94011e1e33c06aa0542c02af92bb02c0717ed6e05, 0x3606aa0542c028b15f25760580e2fdadc0a574b14d02402a01aa9e942889cb2121da0240063ec64330540d32cd179d882f15000303d691a6000bec9f31281dcb0a800001c9b1b481afc8cc9afc643321289100001c088f0, 0x5a6c32e3822000c81ace3503c001acb20046d0b07e104c605c000070200187bdfd192b681106bbc6348599251d63a47dc0a13f8e4088000200187bad7c3d940088f019357eb092f1aa17c1f92a1ca0780481705c1c44899e, 0x5a0018b86e0e200003bfd05a060928f88158e41680000ede41682d0004aa8c48a0760ec0012a21a4f8b15ad0760002620006a000780aaa1650c1700000cb5eb083b022c619001703cc66c2acb0455ad7b2f7a6408800006, 0xe2000419230760007800900c0fcaf0b31a40416be1e05b576f65fd0223ac2603b3bb53ea6b1705a00243c8a56e0ec000f00120181f95e0203dc598d21d2b5f0f12f1aa0d4ee03b25c0b471c600e2c81acc83c6a0914e038, 0x80091416800413470488001e0024a180607f87835035aba804260b31a40416b8231eec658b83ba9a1c6e30915a8c184f8a8c1e900c7d03076002850a8150000100f21500005fa2a13e0006e8911220019f51b1220016f435, 0x76c5d9035930011da160fc2098c0d0005bd3202380000f49e9b97007611dbe37d0d00ec0006c0760ec0035b9920ec000070120181f82e1e0578598d20203dd6be1e2860b60606a0340d475d5d4020ee93d372b2244f6401, 0x25788076c2e022000048f090e0196bd5f0203dc598d21d38798cb1764005ec2a6e58c092c118053811eeac6a49c7be961fec402440003bbbc32435a7240250c238005af5849061e4243b41d8000460681a8ebaba9ca11a01, 0xa554b1e302e0002cc6902a337674ce9abc5f0a42e163b420b4000220217b0358870540440d0000120181f82e1e0578080f716634874ad7c3c0b40d0110d557e0612f1aa77243891a4e078370e37f8de127268296b586f170, 0x5a000032d702e0798cd85046c819f9be3f8bdd7b01104406aaf83507e024080f759cb3ece59bcdafc9f61391c702c761dc3c5030ed8f1cd20b4120730c2df01680067d23816800044040032d7c3c0b41701102200043dec, 0xdc00003cb18ca9444880000f6182a56f4812fa32a510dc002b42c7063626ce2cf0d400003d37a4e355632c706f5cac310a4812f95665282a9141700000cb5c0d55f044c800b81e5ecbdd8cd85596b1816d88b12c696a59b, 0x35d91c23b78af6d7071e3529b951ca06e000c658bd8502e0b80001100cb5c0d55f0440fc048101ee0b58c317a4f745b42f819e0b8372cc7bb618168006d00d43562b7d95f2c4aceada13df9139816772060f10dc244a48d1, 0x1ee858b86476b80240d55f08e6b8110d521594812025016b330f06e1109cdbc0db1c65342202b7282472a0c60dc00179bda122000112cc00cb2d6b81aabe354048101ef87a9381e6300941b854b0cb586f02442c5c0442e1, 0xe65b4b7868150000032d70475ad69d2703cc618389fc1e9006baac49c5ec3e87d0015b6c583712e35c4f80005a0196b81aabe08965acc8ae0b80f318b0cb84375985a6c1ec586e0000196bacb05d49c0f31806e3796b010, 0x3cc618389f58d5c03ed6ac6a939afd3baf6bc02a5551b04290b170ca4254d746a81c3900a6583bc38f24ab71d72003e800172390720006dce907200000e1885458418c13c6e1497eafc8da0d8000dc6075d518c000039fc, 0x538560b683835a3c80000762ed659002e63227ecdd6c1d2b829ea5760451ebe29c2b05b41c1ad1d2002e0dbf5e23a4000235cf4f70aaf00436fcdf2e013e0000302d0dd5ad69811044b5c0d55f1aa4bc080231ef87a93d37, 0x15ac11b076b207973afbc2b5f0108f237c1f40002d00c0896b81aabe354080231ef8783756b5a6b503eb1705cc299035958c3a57dd7c1e46f810a63c2a1b80000762ed65901fc1e4910190dc2da39c7900000ec5d8c947, 0xa54b5e9624e1b95ad698f702008aaf8d558c1f44fb5962e04497a162e0344d73f20281707c00000ed64a49ff7ea4a8c29361ba6be0591e3083c8000dd1e4374003528b23c8000076b2c5c122161a2421fa9af2544d88f0e9, 0x9e371630231af5ad6987d13f5eeceb596301515b53b07e02578da15d83e0379491ec0d32f075b4a5892c9ed0de0005f8f61ec003288f61ec000369a56a23d8d314eb74fd87b0006201bf3234e0de000032cb05b8780d06e, 0x58c08c16e1e0dd4aa9624e1aeb2eb5ad31ee040110d50fa27ebdd9d6b2c602a53b5e0c5d5b2d402a0441a92f07e026c20c609e370748621e41bee006f00001c032cb05b8780d06ea54b5e9624e1ee04008822abe4bc6a8c6, 0xa59675270d70de0ba9b81ec6ac62bf0375d8b586f2162e1684d764708e6f40a35c2c6535ca0140018780d06ea540196bd2c49c0b41155f1aa0407bacb58d5ad6987d13ed655b3180de7f06e0e70c42a03780000cb5c0d55f]
private def sub_c_0_7 : List Nat := [0x42d5ac35170c5611c1686f000b045786f0000196b81aabe088048100463df0f02ea4e079e311863052c67d7206f8cb07a162e0b84770470d40b71586e000b7b2582d000018112d703557c6a92f012040118f7c3c0b43752a, 0xdcb18088221aa0fc048231eeb5837d27a58c658be3ec643319035902f60b091be3f839c3aa440610610c167baa570578af000bcdf18af00118a699af0ea0000306e596b5c0d55f044024080f7c3cf188c06f64033d8c317, 0x1ec0032c4601dc42a230261e40018b9c15383b80000715e0980a01100c0896b81aabe354978090203df0f3c615d49e963172b18f9aca9c3000e0d70473b67f871bee8206d12bd421d2001c18ae15c000038065ae06aaf814, 0xc083d87ea9c630c5e93d370c40dd65ac6af83f40000772d9607c0fb1661ac85317640d643f833763016ef818a58889602e71fb4f5780fd000b787e8fd000cfa600fd0003b8851f45383ec0039d76c4d87c00033c05701e01, 0x2104a9cea291a61f9d8b9a27604800007167961110601a659cbec6080ab00aeca2864a793f17c8a834c0065844517caecb9574b023e4602cc59f03d632100030f0065ae3dc081ae8b402423b96166dc47186bac24bc7903f, 0xaab77d8ebd4262ec5a701b604d08f056f0fe06c0035956c7496fb18a4e1880d80002a1f80a800762e68b313b76d4a81946d1dd8d4853593e80540045a35c3dd6be1ebfa06c0a812a8150ab0a5725e0edcb658166625b88e3, 0xbbf6740900000c3dd6be1e538c618bd27a6e0dd65ac60d15c1d8b9a27806c0000700c3dc081ae8b40487c229064b5f0f0b33121aeb083b07e4bc0a8602ce06e0281200001f038b30d758497c5a6e238c7c1362ba34c0c553, 0xac2048262000240007ee1e00cb5c7b81035d1680484772c2cdb88e30d7584978f257c0480900000f878032d71ee0422d00908ee587d8b30d75849783fcb06b8096051ec3e01901580a5749b01b214b7d8bb200feec5cd13c, 0x1c08806044b5c0d55f1aa4bc048101ef8780a06e596b18578e11d2c80a5b1862f8f866527a6e460310cfaf95ac35589c56b38a9b6335c11c0917d4d1178ac96e1c665128c100280000481000c3dd6bc5a08ee585986b, 0xcb5c372cb02806aafac636c024080f7c3c055e3527a58c5cac13b3007f8238150000196b86e5960500d55f58c6d8110350120407be1e64052d8be3e1984ee9395323011c67959b12624bec9f8540540a800c2d770b5015, 0x5ae06aaf8d501208f0f527c2455d0c21d05c6f81804709e39c38c153820540001400c0896b81aabe3547b86e58c0546f06fa4f4b18b8cc276c800bd820368608b812060268275d54500480021403606c001961078f40d800, 0xc8c0b8000de028018112d703557c6a8090203dc9d99c3640552701b630c5d0b10a2e194823a287286f40a8005ec048030225ae06aaf8d50203df0f35903c0b965ac60fb5ac4fad30360000801200c3dc08814276fb0d9022, 0xc3c0559014b62e8589d99c2e00b42381500001c12014022018112d703557c6a83f0203df0f0150314b00db1862e85a9b90ac6a5c32953b35c0b9780951c63931c97c0c074cafbb7254191fad7a1fc054000b9778180002de, 0x6d18d5270370c435dafacb58c2a06c00809e0000381502405008806044b5c0d55f1aa0fc048101ef8799014b630c5c9d9b2a4f4ddf61536c60dc310470d0b2c279590b4fcb2c5df273034170000280196b81aabe024080f7, 0xb08020630fe1c6370a4bf208f33cb185cb42020000265ae6b823901168b002380005c0540a0065ae06aaf8101ef8789d99c09e0780d9583fc6001d84f0000b80a812022018112d703557c6a92f02008c7be1e630c5e93d37, 0x194bb2b301000044004809000d50f3525012000881e6010000032d701175eda81e632018000065ae08c7be1e0200241101aabe4bc6a8110280480a82e09e060cdd2cb3a9380d9ab1aec618b837a6f8d565ac60c54ec542f0, 0x3cf58064dfdbd822c040100235980962a5d864a98ab749d2340800000d8796b9e33cf5deb05fd11759b152eca634a0e72231443a2c980b04ab940900000e01b0f040a275400880000d8796b9e33cf5804586b01253ea8528, 0x60d5dc8dd692015d05f18613c0ac7c86d64c69451859132e340a800c3cb5c7402702800003806a4a0440880002001b0f2d73c679ebbd601937f6f608bacd8a976531a50739270a21d123405ab770a6480900000d8796b9e3, 0xae80540061e5af4ba982f60300000a818c3d4baa3af65eeb9a98573aeeb280a8006ae00401d364734baa3ae603000041b5702a00401d36c8a8e57552e5ecbdeb9d74cbe6180a800106d5e9261ea5cbd97bd30ae75a2b72ca, 0x7154099d1302a00003ad711604048006c3c78cf3d77ac0b689f8c9bfb7b0090114aed669d8e8028ca9c29330169f589528a7f2f1762e45995cc0a90794e0480035702a06000803a6d9151cd2e5ecbdd7357359b97db6aea, 0x4abc1662f110161971d6d158c056a5c002400003806c3cb5c45d603c77f6bb9e702024009015acd8a976531a5073851359a763a2c300b04a979782cc70abc43c55cbaac389992669ccc2b6af96036f80800000e01b0f0ca, 0x2f6140900000e0400361e117580f193f5b40480a81101095c1a359034ca899a7da512f1762e4a6004400604a8806800012c3c78c458caaa02384801502a0000361e3c75deb05ec11604293e2a5d94c6941ce1454eea880b, 0x4ae141af815abb586963c906a0fd660c130b15cda13628806db4ae46c7848df6102d35edda02c088088cc13942086a1c8150009a411022001405e082200166580b08b2f62f0960fc2006c0035fbd84fe7601aa60b900a800, 0x2e95e9282e02a0006108e05c0000bb200163800b80000f44c650400120d13e93303600008806aeeb2c0801202a3280a8000200440357759604995015012054000071203852a81100d5dd65d675d83dc08023c3cca820133, 0x6fa664d7c250b2002d296c5d6ea2b414909e00003d256047243481baed89c8c82c79611c0030207d5dab281b00001c088f702001b0f577596056bb5794af44e9284005c05c0a80000e044035775963dc0861e02b44c0db59, 0x2fca80590017f40c8190017b00b016001596bbdd109e0000881000d8780ab04604d65afd3b3a55d9950ca037595d1a40c4e66ee957e07e27039847392f2c430344fb8c86604f0b2524ba56a6105280a80000edd0da136, 0x3d44c3591a59616ad92591ee325ac8160321642e0e318a2990f95b0c41700006b0b23852a8c902d6cb2d65b6b8848ec0608087bc7f9fec401880013b3387f83000000ee10194f4820c098192fa90170003c606e8d02c85a, 0xc821900000700d8788d2cb02f52ada81ea261ac64b596400580cdb24b21682c85ca6018832133a4a95c195460b80000361e234d6590302c8351aa44a759841ec05745c81900004b6073d031000c3d5289fe04792019905b5, 0xd63240311a6b20580cdb259605c2e09a69a1927a0686061700032000d6d40f513b641730f11a59605c4d019a941ada68c902c1927a64194e0c09391749cd6581548599602ba4ec3e21a0000076b2c800361e4880ce53933, 0x56c78c0d06d136cc49986e00001c9607770b49436800b6401b0f0a5b6c3288d00b04aeb03400000d8781412c640d648d5b50b8b2a89c4e0c80000361e640d648d5b503d52a8986b0b8638058257581700061ea956d40f513, 0x4e1508bd304680140061eac0324458066061892c009a8c18800007c3d5809f8c90b8066d90062581b98186fc095192bcf4baa294998780dc000e688f0f000003b0311601b0f0270da738b00400de0000392cc3d5809f806, 0xe0170f56027e22c2e0160336c8032b603478ebb80b25818804034266966944ec23eb929800500001c45840bb149e942ec0c40000361e0dc016bb9e3606ad802800c3d5804585c02c064035b60500946508000ab3031544, 0x20c1c0e240d0fa001798cd1000000981927e18af95f3be81bd72e04a8c1f40052ebea1bc00062bd97c0310000c577afedef0c4002f65ed0c40000385c03201b0f56000a1b8f1a570c4102db00500022e9bd3d5eac4437000, 0x1c38ac2ab63084da4b71532fa23c0059b0d4be04000000e0a2dbdb600a3dc2e0130336c80361eaee10005acb04a95c258335d14f5a15e7266c46b55cb610bf4dc87dabf5850bacc46d632c6c5726c0396ead3b7a250b8880, 0x1c0307d60602eb28056055202e5b6684b9ab53085f757ebd2c7b12b3c4062bade0c46a92f1940a2db8f702c066d961e4aa384132590aa23db1a52085040a98e31906b81db5c1327615bb969ec2b4400000d8d9c4c800, 0xa90328145b700a066d955f25e2006f25f0cacda0865a13c38c4f8a34184d84000042828c518006742a45180044a27c4f800a031e84f8001b2a884f00000ec0d81548abe3547be1e4be0cd1b12a0ca4d86803b6f280c71865, 0x6b8278268001e88b8548005e6fa45400039a2805000004837802d48af4b6851d460b96d8650281ee0580cdb2c3ccdb2d04e13e4f49b5df2ea80862b7a810cbf1f04d09a0001aac72697985180000e172db07d6054f588b03, 0x9f02a15b828000ce8810a80016cadba594aa0580c91d06490d121edcb04db14ddf8d45d4500000b96d83eb02a7ac470f005607522bd0805b428eabd4600c02eb2ae6b6f79ed92d61bc97c26833cbc582d58a01506e854cb0, 0x84dd1be1390fa000038c9a6e170030401940140b013032b32b29a83f1040718c514d3e0542b709a000038051ee1700b01303201b0f5b60503283eb0260752005d7aacab98400c95b46a051d46a5c134fc0a082038c628a6, 0x58c61ab7a4014000003c1002c064648c514d3e26892a56f968f06360cd8904000000e171a156a6134dc03040a914f5888ca25805809db2c3d57697557192c3c26d7fadc15653de0ae4f74fe0735c0f2ed59f7a92234d58cc, 0xaff5b8540a9158d8c9de2b8bd070d70d02b62a4000ac6d2228505998ae2b0005727ba280fe073084f2cfb8ac0000580c806c3d8815baba6c73e4308eaae42ac548001aa3287b806c3c5302ab631409a2b94573c82a000083, 0xc56155b19531687dc3f1ae0762b5bb0992540c4000160333e27b2b716800003c1800d8787502c7969642709635aa49ba6492553e4578003762584b00000e0147b85ca6e32aa412f82038c4001d1aad0ab5308a7a0580361e, 0x25e357020a98204fd662c71fc076bec181d40b0a4bcb78a258951365245081880000e1729bb42ad4c2184826a914f5888ca2580147b819b6401b0f07d25e356080e310007454acc58e3fab2831adf060a48afad8be09ad9c, 0x8c13472d0a90001b0548a9000d6e5b8a9001600b48e1c3c96427096768a487502cc739267cc610c66b8e44dc0445d84e8000334dea609d18a1f400007a6e17003040a914f5888ca6840a0960051ee0670f56a612bec18d46, 0xaed89db69197960b04e80000eb5c2e006a4a066d961e56d4f44030362207418ae6acab2ec054913a2a45795dc527826803b13a00003cf815b0162f8ec15e00003806acab2d6b8160338795b8636ec2b42d4a73de2a46803b, 0xc3d0407187d036c115b615100c0eb08315cc086b29be5982740d80000f8787b806a4b0416b8e30fa171e481b08ead840303ac20c5662e6aca06c000075ae17003525c3c2740dab6afec0c0d80000eb5c0352513ac09821c9, 0x36c0823d76ba35940d80000e1f56b806a4b8795b303a900c40dae6abb59426acbb0006c000075ae01a92816c3cc115b303a900c573565596b300dd5d1921ae5385a20e7c6ba07d00006c7781b00001d6b8237923dc03525, 0x1879b1723217516603d2f9b161340008bc3d8a9752f71481f400007c3c06c0c8051d009c18806a4a22ea4d601c205ab291b5ef4ceeb295245041428c714c11cb09ef09a001c54da08e000f09fd06200003806a4ab5c2e07d, 0xa4a06c4584d0fb5948dae6a6206c00303c3d5809f9e300a22c0b019b64a0c05d3f61f63813804aa14a1894ecaae1f400007c3c06eb00c900d49445d493c60140b0196b23a01388d09ab2abc07d94e93883d6cae629169308, 0x4262bdd08af000e0d0c8af0009a5ed8a900001d2a93312c5c44ea8714800134bea13a000320160336cb0f2d750622eb053f0d6c3d8918eaaf4a2760800001903401bc3cc81acdb5a941702586b5ae02cc704d00001c0361e, 0x762bc002691903200050177e320006180f21e4001bb3c214c298000d01900b01303201b0f2922f83086e82b1aca4c6317f18c000e865518c001a93ab1840028018a17c0017b8e14aa05ad925909c259da292058113248a9, 0x57e0800004d0c81a00da5710001565d4859957e2bbc903a072c053dc2a084119be5ba5a69bb111eed092211d02c04ed9006c3cbdd7b20e75b5b984ad4b116f2c5b0f14818c4088c15ee685f0c60a61e46113a2f832090860, 0x2d34dd888f76849108ea5502c04ed900615f29e0e0adc7d8c8663c622e8d6b75745c8da584ad404169ec458b190c3c668a40c6230630940f2e68610a92779402207503a0005f8cd19a0028015119a0006d1aaa0a32000020, 0x3a00035cec0b47c41000000e1343206803695c40005597521665801ee9108e81600d57c7781d5cd52653c1c3c02b71f0cc076fba678e303a000268640d006d2b88000ab2ea42ccabf15de481d0396029ee1504208cdf2dd, 0xd415a07900002ed913f040a0d6607500b601658750004fc0b019c3ca0d66342afef7513ceca8c1d40061ea914fd6bb0f04f638100000c81a00da57c2a1340b01900c91010880046016a41be596b32c001d192082539bf, 0x60915c998c14b26d2c3d6723e79307879100001c18f30f2000268640d006c0b01900d8792b84b23a02c0e875abb581e4ad71eeb2ea4537684b32b557f612c212958dadcb4c540ac6c7883159b4838320f00cc0f20ecf501d, 0x56d5d965b040b44cd2cd679d8b929805a00001c0e8640d006c0b019b6401b0f08027e06813b85064b5d65875aecc1099a59acf3b17252e1000000381d09a1900b019b6401b0f55dac0f256b8f759608eb0d4c56d5d966090, 0x26c5112c84eace47f091be2d2ed016022272664cc2104350e40e0001018780ed3b09a1903401b02c0186493f034e1405b12a7eb302d2ca50798653a4520f5cc2680000e1903401bc3c0749f81a0641ac400160336c803005, 0xac0f256b8f70475315b1bec207481a30439389c60d7e6da5d0da1360e6525be8863326bf190cc84a074000070c81a00d8e14aa05809819b6401b0f01d100136aed60038f256b8f759608eb0ab6aecb30483041824ccda185, 0x8e0740061e03a4fc0d01c026018320681926a16d56567ebd97bd3baee06c0b019b6408c02ab6ba34c8df610608724e96270585d1e588614613b1f0cca613592182200001c0301cacacff0f53baee1903401b02c04c0cd5d, 0xd01900cdb2a760740a02356d7441f3043a589db6aaf0595a9e5b084b252adb81d0000180e577aca1903401b1c205809819c3cbdd7b01d1924fcd401a0640896b831cc222c619493ac46ea4d3352aea2eb02c2455c542a43, 0x276c8751b31703c46b0347963945550b93a0d00025912d5e5705cbb56c3eabbc9525924c9d08068000028f70c81a00d81d09695ea401c0276c80361e3502ada08ad193602bcd5d1fc965e4b710440000301caef5970f11a, 0x260888dd49ae4780fe0731560d2aed464020c9ba198292088000f700d5970f3c958c282c4ace11f6701a0000440b01a02200001b0f01c235596bbdd103ab983206803695da156a6100a184dc65f694a9eb1100a3dc8e84b, 0xad4c201156c5f15c89a84bafe0a1848051ee474099e00695741d9282a767315847000325009a80685241a0000d80d01a0006dd0f81a00000e07414006c3c0708d565aeeb983206803695da156a612bed290051ee47425a55, 0x3ab980dad71174c48d81b0000180e565aee075730640d006c8ea57c3c4681301602606402dd16843deb53080455b17c135ae411c951b426c54cd748221e88459199036000320680360752bb4200c072b2d775cd8788d5d1, 0xbee72afe01d0458ccaa04567011d4282200082423847000dba2984700001d6fe2480b9632d070ccf01a901120440000381d5a30400e8005820740e80010629c0e8005ae22c0c806c3c0529887d23607000006c3c072b2d77, 0xab8e4493b3131b5e04a8453a411c000b908a1140036e7601140001c5ae22ea4e1e3c606409d600c57c96d01f19206c32016b640188dcec5d4b283ed44af0d669d9605c832a53a4e060924ae56c642b49845985f3716f9df4, 0x93d28d5b9ae9ae57d14b2f6e0088005d60376ca94223c3d5816d13f19222d6b06402c01ab28a294eb301285406045cbf2f4c40cbe5a04d0000647461ea76d656b822a5007045d493c6192b006b03601a99af15ee45cded3f, 0x2c091099e0406c11e538255ee088002f3ce211c000070336ca7a0404476d4110005ae0180e0225cc1f6b281c00001c0ddb25ae08a9422303822ea4e1eac03241206402c0647416003a11eeb2dfc4884202e58cb599c26aa1, 0xaeeb680f8c91bc19009db2a4a02426ca706603abc57d04b8a899b115dd5b02709408b5718417c5995a99585a05636c0f8004281682d00045ea042d0002214182680000e0180e577c3cb5eb013f19222c0d86402c73811033, 0xe06c32019b6401b0f2d71175806481c3ce07dac8e82c13d020223acd5e2942ec0380000301c3ceb5c45e1e044c829881f19559abc2ec03e00003ad7c3d5809f82204f63a9888b03205a7652e5db5680d8bd6400180e1e7, 0x800cc1580000e07c0e005036192d90064aec0a92d77446b2ebc8220000702e0230361900361e56c026bb069acb5dc0f83eafc39c0f80044b1000f80000e0700285c036192d9006608022bb809080b2d11d27acebb004800, 0x610c26e325fa7ac44650de5ac04c0cdb2c3c194198c95b46a09a04d138ceebede6cbd55d87dabbce168da8686b92c83485a00036554869000b0513068000bcdf385a001602b90a3bc155d8784d000b2d6658007c00003933, 0x612c212f8ca1ee04f0f09cad8be03455d1aa4bd631288215bece0e3c56221cd0ad1693e0d012a05a8e81d82d00001c649a8291040718c59f0808950680000702e022a6ed080f8060c806c1409b05601581d4807d5957356a, 0x702e01b03e0a04d8051ee192d9006c3c08a9bd3d684c4415b03a900fab2ae6ad4c218482db015c826bad5f0b6acdd5d1aab1d0c56f110088000070b40700f8280b8089a10060c806c4dd3705601581d4807d5957356a, 0x4882260857425e7c40280000e97ea4a0218ab6981d486855948dae6ae4272bf8681465818d82d00001c1100903807c030640361701409ba6e0ad81d484be0147bd494054f5888ca1bcb580ce1eaba1947692f41904071819, 0x8b485cb85611a41ac0d80000f4947812c91a648058252e40640000706e4b03bd2502c002b93ddc1e0240000700c04c0b0640360702e0051ee07c1409b0440269b8ca05752581a5f4055200c8c918a0b565acc0eab9a53a4e, 0x5d959eb68095a6bd9e324e02c0201b92c0ee8d00400009e07a938160320732922329e492a790a14285c35d6102c0008825c0380000880602005427acb03d49c7b82300b5dabca5760473804af802c25c0ce5244653ea790a, 0x78c8d0088000115216657f5c602ed834200c1b8089184695a984d8dadc0557c011000b4c0361e8387942a815000022a42ccafeb8f0f2b604601804a3178c044005136540480800000c040118111ee0569381e09eb2c0db04, 0x460540b0195960400d80978c8d00a8005f04604bc1c0360000461e117580b013fa8d8100c8000114df0f0ca11d540092cb02c00003806aef878042b6a6e12ea400b5995fd71d800200441c0a52676884681500001808b20, 0x37c29571da20200c89981e00001c0a806aee021a153704787820320c246f971810b0a05e92b4d0d75807b82e03800003806aee0230f2b6c2ad0a9b82302a101902f60426f971810b0a05e928a21ee0b80a80000d5dc04537, 0x1bc58007546b448d88189a09d1690b9b702c0000381e03805403577c3c0215b5370969f6a4133bacb3019546c0807c9f8a2a58f2653a9c15a07c000bf25a07c0000703805403577c3c0215b5370463280b3200960e30900b, 0x160664225cb6fb5a4be1365c8f141400005626c1100000e0730f00856c9129b81003c054035776856140f83303205899867044eb2d053294eb30ba01f000022a403e04400003806c3c0215b033a6f5dc0cacb0204cc7b816, 0xc06d1d8b9a5180b40061e010ad80e04b00d5dea42ccb0175ad816923a3869eadd6856440f015a6e0153e85012d59dda1f1058f262ba920500c831881c084fe9655330462cbe45050a330bfb730500000382c4aa5c4cc0f5, 0x46057091be0114dc0801e03801abbe1e56d4f40fb1104412c8ed48b617596606eb000a099832a8d8109f82d1035d11891703c0030f553a58f240453d00a0b41b982316e6816800524484298370014b1e480800a6b81d9e0, 0x5fa05ae3579bcf72c0fdfd27e18af95f3be81bd72d46c080580001cc3c0215b006aee02c258191ee1e01281e6414dda156a61052c0ad5dac35090bacc46d15cda5994302200f80000d5df0f00856c078058255d007800007, 0x4385004800038054035770118795b6156854f69b8230200799014b0135ab0a3116106f80b02261212c8ed48b617596606eb01634141f14713b1b482d0120000f3200114dda156a6114f588d9103801abbe1e56c02c1284b, 0x6115b09ad3d5e4c0ebfd48b601b81f99b622329955d600a3256d06b35129051a8c316758a4818aaf60ca913bc406d0870663758921903402c0000461e56c02581d48598b8ebf8150000230f2b6c2a08c0357702a025719be, 0x5cd5a98456c5f0c0ed806ea7ac446532aa917580282626a05aaed531deb18943c9afb62ab7d9c11f8ac2aa526c654cfbc100fc070d703b1c6a484c98b254e740e0003762140e00000e01ab2e1e2340229bb4256c0257356a, 0x626062f3d574876ad772280466ac1180044a08c11800a031e01180000a1ad460c9bfb7b09e936bbe5d5010c54e50231f6321991f15849a90e6640f80000d878a78cab0a4696581e00001c03015acb8788d008a6ed095b009, 0x3c0000385406658121a3694e4d8ba38064026c1400000f4dda106b03c01b0f5460475de92acb5980ccb05802669602382300001ea35376841ac0f0055183781f8f7a7a01b0f3034be07e028332c0e001f047235596d2b11, 0xb601b86532aa9175802b0903826d2f81eaba19481ac625085e0856fb3838f158887342b5464f880b180956242ea08c0000707e3dda153700a01af65fd1924fd6d06b518078118d506a28f0260526979b03828a4b0152f81f, 0xc3c46804537684ad804ae6ad4c22b62f85f6c0ed806e194caaa45d61bc97c0f55d0ca40d632170d50419b583adf8ac440e3cb4139cd40515b8909b4602ea08c0000700c056b2e1e2340229bb4256c0257356a6115b17c303, 0x2a4686532a038270fe07379625988ae0b96ad804d655cc66d81db00dd522eb3c9140a48c136305eda4211f704600004e1e010ad9a100602b5957356a5f6c0ed811a0dd5201181603957567ac6b12070000070460180ad65, 0x3000003808c3cad804b03b61521a153700a0180a91aacaca86506e336b981f81c1387f039bcb0475740c0c90d6a301402d272664d7b9f4d64ef1006602a00003c0d3b577ddf02d0000bdb48423ee0a000008a7b4dc0361e, 0x3d9268140000380229b8150218795b0096076c2a434200cc82b956aa5d5bc3701b61020acc8230000540461e56c02581d48bacd0a9b806194c808d58502e0b80201c0000540461e56c02581db0684018373202356140b804, 0x700453702a0430f2b6012c0ed8548ac01941402800001f0f01eaba4be080e300d4952fb031ab508120de5ac3de9ed3700b5febd09cb015250123635c3b50631164046b20a3c5e01fd3a0ad0cf4b093a0d0bf8fb190cc, 0xae55a80dbad610bed0c589110b3ecd81800001f0f00856c0252f81ca6e05408342b22c0ea45d600b576a301e0d607c0ca8c80a0640001c0114dc0a810c3cad804b03a9001811ae6acb67405accb000a06481e0f929e25823, 0x6856470f2b6012c0ea45d6b614f4028064fa1404b012af359d8886ea9246d720112d351b023c927ea4a9655330462cbe4548a0a14090000300700453702a0430f2b6012c0ea45d66840181181942e078142cc58e46ab2ae6, 0x1def241a81e35c0dcc5de3aa6b680f8006f51807181e0000230f2b6012c0ed806ea7b4dd88815021522eb06babb54de4b9a2766081b9ae076ec5cb6580360000453702a0400361ebd866e9552c24ef180c8000114dc0a810, 0xe0229b8150218795b009607522eb5b000a0320480c0006e01682d000d402d82d0000229b8150218795b009607522eb53d06e6b862b7a050002525cb63e08c000055182b40461e56c02581db00dd4f69bb1102a042a45d6, 0x2b638c060000118795b0096076c03753da6ec440a810a917580281b15aa300fd5d5b408cc582805a030d70d024256d4537f2c2670060000114f70f2b6012b6811826607522eb5b000a030628a62422654f28a56f42406000, 0xa6e0540861e56c02581d486840180900c05eda6b920eacb07166117ae8030000070114dc0a810c3cad804b03a91759a100500c06406320235906c281759804493804b018f88bd743e23bde4a9c15aa324681e4886b868410, 0xc3cd095b0096075200a8180195fcf9acc58e05aae8090000700a808c3cad804b03a90d08060105cd5ca9756f5d4b1ec000c0000700453702a0430f2b6012c0ea4006acb67566011b014c03e5608af66169ad4b1a04000008, 0x200030f0095af58064dfdbd822c040066060316500b5075e2bfd3f020b9802528aa13b0960ca62529eaba4e5b2c8406000c3c0256bd6027f7f6f608b0114c4138209d94d008000012b5c45806c3d5948dae6a6203000008, 0xa500400061e012b5eb05ecbfa22e7600800c030f3d78aee4fc05d3fac8b929230faaec4aa851331c1ac0900000e0200480601879ebc5775af879740250215402012c04412c088000100240300c3cf5e30f2d7ac144cc706b, 0x195dcf3d78020c8298827080caa765a2b1c1ae972edab4c440880b04a12d7702b0f003ae60943161140600000e0200480601879ebc010640ca82061e5ae09eb013fac80882581100001806577012b5c0401156a02c09010, 0xbbe4463e2b70240000381170a58a028120007873001100187804ad7ac17f40601401001abc36872204000007c3c0256bd60bfa03074359116020035773ce02ebc0402c0e140700000f87804ad7ac04fefedec11602002806, 0x53d03624e2902a000038095ae22c07549c3d582fe80c1d0d6464dec00aca86506b518048b040503b892efadfbac4e0a2d298f8118b901200001c02e1e012b5eb000c6b2ca835a8c1957f4740c9bd80c5c281280a4e0a2e29, 0x241ac05d39b54a30d45d6cc8c781e18b7de2980a8162c027d6fe240160005fe3c02c00003e1e012b5eb000ca76040e90080256ab3208b01d5269cdd600ad659506b5b4c781e18b7de31eef0fc18aa30650c9bfb18268e3b, 0x100181916070b4fed52833a5594d4578cc20b0a4a407500400061e012b5eb000c6b202c9606b116020030ca0ee53ebc5283cee457500e00001f0f0095af582fe80c1d14edacada1937784580800a01807549020749950ca, 0x12b5eb000c6b202c9606b518326fedec02101712629bbe0449c1458f98f95bc0818a29a4b805000031ac80b25987804ad7ac17f47408bc498a4089605be07408800018d670f53b016c48960095af582fe8141d0326ef08b, 0xcbce044ea87014000028010020000280200400002803006000040056400a58c5260120000280a0100000280f00c0030f0060100256b88bac17f406359a763a00592c6241ac070052544daa491c0daad69f80500001c02e1e, 0xafa02e02c1035a51b2c0ef2b4a16149164200300000200e014008065cc0c9220c46f303f2c8cc9b202c0000301000800805a9222ce2a55cbb4981480d6b24b02f05151d4ece93125df7329fdaa25e726a7544ab04644a032, 0x630644ac319640d66dad796058556682137caec0608716203942b6028c4740500000c3c0709a73de86e6b06101c000040030040140080700d5244580a6335e566b186b2c099015832271470a55cbb6c4da13e25415eaf2c6, 0xa9222cc88cccbb6c4da3186b2a14060f07d8d3c64b205cc71519042a5e6c89524423b01207a5dcb105cad53fa952958aa3bcb3550ec80f0000098100a04c4f8954929ae10c8e80c0000200100300c386a4e5db6222c9500a, 0x59b5e5733023227152200bb46965b8b4f01e56b2fce33d632cadc150160000080500d03dbbe3e01e0000400200c00401807a9222d8c320014d66272cd1c3976d8a850183c007c10cbe5ea0c0cb0180000180600400404005, 0xa93976d89b427c4a80600b1e124b2c429176840058000040180400100601c06318640029acc4e3235272edb13684f805c058219632fc298307bc65ce30160000400200a004018062544f82bd5e01952445b18640029acc4e, 0x100080380500200c0300aa9222ce28261c3976d893e254c60c8b206b2c097344e59b5e405e5a9243c0649b06f5016af3713039652211d69e56e4b80f46501142e5fc6d054308cb39e02c000080040198c35960464405026, 0x3684f89544e2e6b372d0d2af31a009810488719ae40f01e2df1934f85d0e0948110008bd53010000b79a480c000004028020114981e8295cc4b1ac80b000014010030115244580a01749814ae65ecd66b32cd0f35f805000]
private def sub_c_0_8 : List Nat := [0xaf2b356310fb2082cd7d0b165034f100c00000c0400200c0140080aa9222cd180b630d652fb205cc4a878011a276d4438d281f35d2201100000802801010018018f0015524459a3016c61aca5f640b98061911bcb5b2edb1, 0xcbb6c4da08b27c4a8051a3016c60c8b206b2339730110af042af24481e03c6663269e0300965a8126072cc2101400104e2e0240000280101000801807a9222c051a3016c61903595cc0460824401e4a89f057abc97c06319, 0x400c0400600e00402d4911668f2edb13684f89531832215d90359abc3380634f7d83300965a8126072c811022000008067d833319421022000018024beb9aa488b3464f89520801e910060000060200100600e00402d49, 0xb21aeaf077641976d89b427c2b8f76588126072c95b0240000300800600800d4911602808877640d66272cdaf2c08e285904d976d89b427c4a9f637115c6c0f7492cb004800002010016a4811a4c0a5732f66b215808800, 0xaf20481d0ce78c93ab68c4cbe7d58593239f5acd88110000200100500200ea488b0140443bb206b313966d795cc034e28a51c365009232084da417d6d81ec2f2fd6b39e5a4090000100080380100a01aa488b024d3c05011, 0x8530272d00c0000140100800600405011194d658165da9222d9000d6335e566d7f2544f82bd5e58c644529c5071609b890b40cfdc09000010008018050155244593e0223843b8a50b2715903590d6035812e689d57ad1acd, 0x16b44edad796c021d66a1081f5fcdf56c060aed85398ad60daeaae258d608088000040200180600a01c0080aa93976d89b41164f895011194c81ac80d605854c8857632086af57959a6f95d812382031a7bec0e233319181, 0x1e15272edb136822c950bb42069cf71f50240000400200603096359604c807800aa9222c9525f023138b9acd1a55e6d922302200001008006018028010184b19054911668c673594bec0b0a82101a6457300acbb6c4da12a, 0x40200300500200ea4e5d1160280612c640d65816155cc084088a538b6c843a3202544ebcacdafe6f95dd4d58d60ab18145c442c178dc0140005fba70280000100800c0140600a022296d90871664b19035901a64573302, 0x34e039081ef14a0e1b039981e8a60bd34538569a7cb80180000180200c0140400a00e004963206b2b9a89db510e715193036056c0069911742cc758f050a109b052f23b35c52838ac6b1abcd67102e75bcb4fcb343006000, 0x20180400a0184b1903595cd44eda88738a8c8598ba606c0ad800d322840f7c2b81ea160b80e14a0e2a6b9945218ebad7958c038000030040180400a00a004963206b2b9a89db510e715190b3174c0d815b001a6447800c, 0x56e038d3a85856474089460c6dc1bcb4f3032d0060000060180100801401c00805258c81acae6a276d4439c5464034c880e34e10a97b036056c0062b71742cc758f014a0e2b1ac6af218dceb7969e6065a01100000c01005, 0xaa02ce0b9f019c840f49eec400380000200a020963206b2c0b0a8215cc0368980c1c505d5d8ce2d0af4df5855c75ad8630ab360300000800400c0300a00e0040292c6b2c0d815b0640034c88baa276d4598eb1e0384e280c, 0xc030963206b2034c88f03dc7a7100120000080180801401400806258c81ac80c89c039669c5606c0ad800d322b98785b5ace2cc439f93e08c9080613d204400008004028028060184b1acb036056c19000d3223c0025b5, 0x1a6460be5fa94a723963335f140098000040180400500200c59db22cf9600892c640d640644e01cb34e2b036056c17300d1e009870a55c7cadd194920c389314d6d124b5585b054895aeccc0f2d210b2f9cf02800002808, 0x100180281101c03096359606c0ad832001a3c0130e14aa04b2c0b316d6c9ae167260052485df2766ca6b2440271b4c081502c04800005cb26b2af0160010864b34f02a00002808006046d9259026038e292c640d640644e, 0xcbf59eb69cf6165a6b580e00002001005006384963206b20357300c89c039668110240e8673c649c7d6b6e5f61673eb5969018000028080040180500c258d6581b02b60c80069911e00980919c4207c32c01492004800002, 0x7eb5acbbb0cadc04400001004014048030100280380c1c2339e324e5ed05d9e232a4c22825318322d65f706b604c0eaf56001cc64ac567436b35032c614b5fdfad822160380000501000c1d0e119c9397b526630d66272cd, 0x1a560c8b185ccc0d8100c38aea40757fad8c2ab5ae2cd9615a21137eb42c090000060140100c02305d9e0e275349880011000014010090020280380801d848061680a2d6406ae6008644713ee0d6aeeb12bd37d614fe2e3, 0xcd8818a4d027dc2b40b80037624c0a80000a00dd7acdace0500000500400c050070100260b80c38aea40700d5ccc60c881259b97ec2aac5c2fd6b5e50618c2809d9b20e04c000061b98fa7f01300000c0100801201405007, 0x380700036e876070000090060140400ea4c052b62d501998461d8b02e1d070a1bb38066af54e0d6c185f5881841e80d800006024f79c501c954ad0ef58c062b882f03200134bcf030000028030120280380101949b30e50, 0xa4ceb60bdd438a3240ccd6c7cadc30d3e28a4ddbc5df3ae57c0c80000200c0400900a02803c1727e069acb1802e03293661186d129daef0e87154731201c954f781903953aac0aa4148044a20545a7e060c180640640006c, 0x2000809006014061c575203870a5582e04dacd3b3a4c6065312b9949947074cc214061814ad8b5584015b1606cd4819abc56877ac6a7f5eeb8b856d25180c01c348d700c8001b2a580e0000060200280100c025acb18, 0x35efd605a8ca969c891145032444612b70ba070098006b72240e000c2c5e00c80000a008048080140040380301d848061c575206428b5901ab98c8bee69e03d2241014a0e00db8411b5e5669be024aec09000179945fd01b, 0x752330098516b20357319146503c3584248957a080a507006eb1b8458c236bc8110000200080900601c0280a00c044090cc364030e2ba901c09a0b813ba8d6542b181954994766102830eb62d5610056c5dc502ed10c850b, 0x2e001b744202e001ad17902a000018050120040400a00e03808d6659a0300a567af34998c1916b2fb9a780f4890405281bb28b9009800002014048080180f4068776b20480000300c0080480501002800807018044e2812, 0x7ea5de9fb15039552091120260005fa610380000500701c046b300c2d2b87365917ea3005549a0320000080501401c018060181aeaf3ee01c046b32cd04c23572376ada6c16a81559c7a4266583132400b93b02e00036017, 0x32204dacbee0d6b9802560ac4b22c29fc5c6fd6b59776195b8090000060240100a00e0200280100c04c07011accb34e280c630645acbee0d6c0d7334f01e910f7c1014b6c80dd9405e8c86663e02f6000cd6b616beec5aac, 0x286c12c8770f35387d6616db645821a935168eb6e6c11ab55671906e166c2629302ac246e815000020048050060280941701822eb006b323498069a90e8a56998130000140080201200c0500701003808d660185a009318, 0x40200ab186b2c0c0900c322fb916d3f62a1aeaf417c8203808d66026b36b3d6d02f5d16756bb7ab856cb0fb040640030b6196700b800012008028030020280380801c046b301359a04a0bdd4cbecf00652651c0346f874, 0x40380a010018010050240300a9910d7578ad0137dcd3e0bb18c82d66ea2100372d80d8007068780d8000060080380a010014008090240300a9910d7578ad3ee45b05d8c6416789551901815c0600000300a0040380a, 0xe0080280a00202004806018054c886b630d65818127dc8b69fb15aa9578ad417a9404da7b0201c046b32cd6783852a819030da430d9414a06cf8116cb088840d794b2761bd35c02c4c0ada1fc6d0111d9ef93325945018, 0xb336f57700c00001c04801006014010080140180941702ac6320b3c03045d1910701864435d5e2b4fb916b59606c0807011acc04d66e5f4aada430d94036294f811682b960408cb559012c05913386c8600aa93406400003, 0x2c055bcddf02a0011285202a0010a049026000060240240000400c0020158c12c136a38088000183780700001401c0080200a0200180c01c046b3012026b340ab18322d65f706b6068b6af53f62a0600cd67adab5585ace, 0xf6410488190000316b01800002001009a500100a8000040240080a00e00c0900c022d65730300fedc00ae4a01f05cd1ad1031580090005bc0e40c0000040240180e01801c00806022d643f8300266f581303b614ccd1905, 0x5cc04919302c2a084069914bec0db8019acf6d566a0610f5fcdf3387ea42d5dd0b6880640000100a0240100601400c0400e01806008b5902ab9809232c64f18b580d32297d8131902f598ab195ad6b340809a5c35d1ae582, 0xe0140635901a64435c10abc88d63d820380000400900400c0300100a01c0600a022d640aae60248c8069914bec0d81567b6ab3443d7f0d6fb8bbd5e7eace163d0bb2006c0000800a024010010060180600a00e045ac815, 0x2e000008090040180500e0300200180c00a045ac819066054d1ae60248cb193c62d6034c8a5f60406d8c817acc55ab5acd020b86ba35ccd80705b81d2520780f810000741e681f000b050781e000b7a1f81d00002404001, 0x2c08a598898022000028090040200180c01c01c00806022d6406b0260697cc8db00240540c9a30660404c0167fb77c0be58cb43ac0800000a0240100c01001805007002045acae64658f80699176226833db28f821da7bee, 0x36342dfa88705503dbe2440e41044c017000008050070020140600e01297d733030d6fbaaf0588b485c0789848804800003012020008020140140600e346339acb182581582889ba4c0f435b04acc6540a223abc1dad1c5a, 0x1202002801004028061a319c05dacb182581582889ba4c0f5825662ac6540a22345368c0b8000040200180a00e01802801012030071a319d8480800d604c0d7325f6305598cd67b6ab36bf9bead8aed8556b5c4455a2338, 0x1f03d97887a7e416d931561f16aac0110000080480a03002001805018038081a302204806b184bec0d810ce02f968695b2b6a2684f223632064cab5cacc0cc5bacdadab5582d9921d57a2d21713005c000b9cae06400003, 0xe44fc0d0c9a76c4b1509b116c12b356c3a4c36d556d662e2d958e6cd83468101000000c04009018014d18ce0226469300b01a53dac8140a3598058000060080480100c0380600800a68c0801101ac0d7301202e6f409830, 0xac0400000800a024018070180280588ba50055acb182588f6935d4ac01d2ef0c927e1ae9981a29e1d8b066102197e0c1a85599b06a00b000008018090100140380a018040058156b2c6293074a664b29423dac01aca7e61, 0x32a1fc0c93bc40572330180000300181401400403809020054d1bee820d3d2200f02e00008009004b980a80001a020c88140000400100c4be04c00010004c08088000200240280d01a0000580901001406359631498d4af6, 0x316d40d00001a0218c018000020080020120340280302204c0580c0280280380102a0118c83a3465580c223b65650690bd7dc03da78040000080280d026020050110120400a00601802d8c956cb40101d0171e034ad909a, 0x60000a00c010066ca09a02200007009042038000100238540700000c0680880a036050068030160140a80902001c00813004030070d210e2ccab0eb09021207a447fa2600b00200000808db00360000800260600800004, 0x300500500702a0200686b7dc00ea85625769295e9beb0a7f171bf5ad65dd8656e0060000380a0060400480b00a054008060180200a06b7dc162af03a3460480783017a5711963ec64044e0b9813419eb1cb43350e261e50, 0x14008100129100080000801c01802003040008000080140a80f00a00002806018160028000040503580600000800807014051f70050000120b8040000140c004aa00100000300405c0280000400c0180000202407004]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3798 90 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 746529 486176 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 486176 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 486176 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
