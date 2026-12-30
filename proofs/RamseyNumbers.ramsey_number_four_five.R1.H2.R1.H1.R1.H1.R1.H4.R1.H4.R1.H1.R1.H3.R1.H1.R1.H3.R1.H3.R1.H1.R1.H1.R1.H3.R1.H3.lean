import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (148, true), (162, true), (176, true), (134, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 666115) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x230630000b0630006e44b0005e24b, 0x1005318b1002718b1403508b00029063, 0xc02728b0c01728b1805518b1801718b, 0x1001b38b1406528b1401728b0c05328b, 0x1801b38b1801738b1006538b1005338b, 0x1406548b1401b48b1401748b1400f48b, 0x49671000456710003d671000494710, 0x5d67100059671000556710004d6710, 0x4d8710004987100045871000418710, 0x39a710005d87100059871000558710, 0x4da7100049a7100045a710003da710, 0x49c7100045c7100041c7100055a710, 0x5dc7100059c7100055c710004dc710, 0x55e710004de7100049e7100045e710, 0x4e0710004a0710004607100059e710, 0x5a4710005e0710005a071000560710, 0x5a8710005e671000566710005e4710, 0x49481000314810005aa710005e8710, 0x5568100049681000456810003d6810, 0x4d88100049881000458810005d6810, 0x55a8100049a8100045a81000558810, 0x55c810004dc8100049c8100045c810, 0x4de8100049e8100045e8100059c810, 0x4e0810004a0810004608100055e810, 0x5e4810005a4810005e0810005a0810, 0x5a8810005e68100056681000526810, 0x3d691000314910005aa810005e8810, 0x458910005d69100059691000456910, 0x45a910003da910005d891000598910, 0x59c9100045c910005da9100059a910, 0x5de9100059e9100045e910005dc910, 0x5e4910005a4910005e0910005a0910, 0x5e8910005a8910005e691000566910, 0x4d8a1000498a1000496a10005aa910, 0x49eb1000566a10005e4a10005a4a10, 0x4a0c1000460c10005aab10005a4b10, 0x566c10005e0c10005a0c10004e0c10, 0x45cd10005aac10005a8c10005e6c10, 0x49ed100045ed10004dcd100049cd10, 0x4a0e10005e6d10005e4d10005a4d10, 0x5a4e10005e0e10005a0e10004e0e10, 0x5a4f10005e6e1000566e10005e4e10, 0x5aaf10005e6f1000566f10005e4f10, 0x5e701000567010005e5010005a5010, 0x5ab410005e931000569310005ab010, 0x514618004d461800494618002d4618, 0x456618005d46180059461800554618, 0x59861800458618005d661800596618, 0x45c6180059a6180051a6180045a618, 0x45e6180059c6180051c6180049c618, 0x5a4618005a0618004e061800460618, 0x5e66180056661800526618005e4618, 0x5aa618005e8618005a861800568618, 0x59481800554818004d4818002d4818, 0x45a8180045881800456818005d4818, 0x5da8180059a8180055a818004da818, 0x4608180045e8180059c8180045c818, 0x56681800526818005e4818005a4818, 0x5e8818005a881800568818005e6818, 0x514918004d4918002d4918005aa818, 0x59691800456918005d491800594918, 0x59a9180045a91800458918005d6918, 0x45e9180059c9180045c918005da918, 0x5e4918005a491800460918005de918, 0x568918005e69180056691800526918, 0x556a18005aa918005e8918005a8918, 0x598a18004d8a18005d6a1800596a18, 0x566a18005e4a18005a4a18005d8a18, 0x5aaa18005e8a18005a8a18005e6a18, 0x566b1800526b18005deb180045eb18, 0x566c1800460c18005aab18005e6b18, 0x45cd18005aac18005a8c18005e6c18, 0x5dcd180059cd180055cd18004dcd18, 0x59ed18004ded180049ed180045ed18, 0x5aad18005e6d1800566d18005ded18, 0x5a8e1800566e1800526e1800460e18, 0x5e6f1800566f18005e4f18005a4f18, 0x5a5018005aaf18005e8f18005a8f18, 0x5e931800569318005ab01800567018, 0x514520004d452000494520005ab418, 0x49652000456520005d452000554520, 0x4585200055652000516520004d6520, 0x51a5200049a5200045a52000518520, 0x5a4520004605200045e5200045c520, 0x5e65200056652000526520005e4520, 0x5aa520005e8520005a852000568520, 0x4d47200049472000314720002d4720, 0x49672000456720003d672000554720, 0x458720005d67200059672000556720, 0x45a720003da720005d872000598720, 0x5da7200059a7200055a7200049a720, 0x45e720005dc7200059c7200045c720, 0x460720005de7200059e7200049e720, 0x56672000526720005e4720005a4720, 0x5e8720005a872000568720005e6720, 0x59492000514920002d4920005aa720, 0x5d69200059692000456920005d4920, 0x59a9200051a9200045a92000458920, 0x5de9200045e9200045c920005da920, 0x526920005e4920005a492000460920, 0x5a892000568920005e692000566920, 0x516a2000496a20005aa920005e8920, 0x498a20005d6a2000596a2000556a20, 0x5e4a20005d8a2000598a2000558a20, 0x5e8a20005a8a20005e6a2000566a20, 0x5e6b20005deb200045eb20005aaa20, 0x526c2000460c20005aab20005e8b20, 0x49cd200045cd20005a8c2000566c20, 0x45ed20005dcd200059cd20004dcd20, 0x59ed200051ed20004ded200049ed20, 0x5e8d20005a8d20005e6d20005e4d20, 0x5e8e20005a8e2000568e2000460e20, 0x5a5020005e8f20005a8f20005e6f20, 0x5ab420005e932000569320005e9020, 0x55462800514628004d462800494628, 0x45a628004586280049662800456628, 0x51c6280045c6280055a6280049a628, 0x55e6280049e6280045e6280055c628, 0x526628005e4628005a462800460628, 0x5a862800568628005e662800566628, 0x51482800494828005aa628005e8628, 0x458828004968280045682800554828, 0x45c8280051a8280049a8280045a828, 0x49e8280045e8280059c8280049c828, 0x5e4828005a482800460828004de828, 0x568828005e68280056682800526828, 0x496a28005aa828005e8828005a8828, 0x4d8a2800498a2800556a2800516a28, 0x5e8a28005a8a28005e4a28005a4a28, 0x5e4b28005a4b280049eb280045eb28, 0x5e6c28005a4c2800460c2800568b28, 0x45ed280049cd280045cd28005a8c28, 0x5e4d28005a4d280051ed280049ed28, 0x5e8d28005a8d2800568d2800526d28, 0x526e28005e4e28005a4e2800460e28, 0x5e4f28005a4f28005a8e2800568e28, 0x5aaf28005e8f28005a8f2800526f28, 0x5a902800527028005e5028005a5028, 0x5ab428005e932800569328005e9028, 0x4d47300049473000314730002d4730, 0x49673000456730003d673000554730, 0x4587300059673000556730004d6730, 0x4da7300049a7300045a73000498730, 0x4dc7300049c7300045c7300055a730, 0x49e7300045e7300059c7300051c730, 0x4e0730004a0730004607300055e730, 0x56673000526730005e4730005a4730, 0x5e8730005a873000568730005e6730, 0x556a30004d6a3000496a30005aa730, 0x598a30004d8a3000498a3000596a30, 0x5e6a3000566a30005e4a30005a4a30, 0x45eb30005aaa30005e8a30005a8a30, 0x5e4b30005a4b300059eb300049eb30, 0x460c30005aab3000568b30005e6b30, 0x5aac30005a8c30005e6c3000566c30, 0x49ed300045ed300049cd300045cd30, 0x5e8d30005e4d30005a4d300051ed30, 0x5a0e30004a0e3000460e30005aad30, 0x5a4f30005a8e3000566e30005a4e30, 0x5a8f30005e6f3000566f30005e4f30, 0x5e5030005a5030005aaf30005e8f30, 0x5e9030005a9030005e703000567030, 0x5ab430005e933000569330005ab030, 0x4d8a3800498a3800556a3800496a38, 0x5e4a38005a4a3800598a3800558a38, 0x5aaa38005e8a38005a8a3800566a38, 0x55eb38004deb380049eb380045eb38, 0x5e6b3800566b38005e4b38005a4b38, 0x4e0c38004a0c3800460c38005aab38, 0x5e6c3800566c38005e0c3800560c38, 0x49cd380045cd38005aac38005a8c38, 0x55ed380049ed380045ed38004dcd38, 0x568d3800566d38005e4d38005a4d38, 0x5a0e38004e0e38004a0e3800460e38, 0x5e6e3800566e3800526e38005a4e38, 0x5e4f38005a4f38005aae38005a8e38, 0x5a5038005aaf38005e6f3800566f38, 0x5ab038005e703800567038005e5038, 0x496a40005ab438005e933800569338, 0x4d8a4000498a4000556a4000516a40, 0x5d8a4000598a4000558a4000518a40, 0x5e6a4000566a40005e4a40005a4a40, 0x51eb400049eb400045eb40005aaa40, 0x5aab4000568b40005e6b40005e4b40, 0x5a8c40005e6c4000566c4000460c40, 0x55cd400051cd400049cd400045cd40, 0x49ed400045ed40005dcd400059cd40, 0x5a4d40005ded400059ed400051ed40, 0x568d40005e6d4000566d40005e4d40, 0x5a0e4000460e40005aad40005a8d40, 0x5e8e40005a8e4000566e40005a4e40, 0x566f4000526f40005e4f40005a4f40, 0x527040005e5040005a5040005e6f40, 0x5e934000569340005ab04000567040, 0x4d8a48005d6a4800596a48005ab440, 0x5a8a48005e6a48005d8a4800598a48, 0x59eb480051eb480045eb48005e8a48, 0x5e8b48005a8b48005e6b48005deb48, 0x5a8c48005e6c4800460c48005aab48, 0x5dcd480059cd480051cd480045cd48, 0x59ed480051ed48004ded480045ed48, 0x5e8d48005a8d48005e6d48005ded48, 0x5a8f48005e8e48005a8e4800460e48, 0x5e9048005a9048005aaf48005e8f48, 0x5ab448005e934800569348005ab048, 0x5a8b5000566b50005e4b50005a4b50, 0x5e4c50005a4c50005aab50005e8b50, 0x5e8c50005a8c50005e6c5000566c50, 0x5ab450005e935000569350005aac50, 0x568f5800566f58005e4f58005a4f58, 0x569358005aaf58005e8f58005a8f58, 0x527060005e5060005a5060005e9358, 0x5a906000569060005e706000567060, 0x5ab460005e936000569360005ab060, 0x566e6800526e68005e4e68005a4e68, 0x5aae68005e8e68005a8e6800568e68, 0x566f6800526f68005e4f68005a4f68, 0x5e8f68005a8f6800568f68005e6f68, 0x5ab468005e936800569368005aaf68, 0x56707000527070005e5070005a5070, 0x5ab070005e9070005a9070005e7070, 0x569378005ab470005e937000569370, 0x5e938000569380005ab478005e9378, 0xa1062010990620109106201005ab480, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c462010b946201, 0xa48620109c862010bc462010b446201, 0xa9882010a188201099882010ac86201, 0xbd882010bd482010b9882010b188201, 0xb44a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c20109c4c2010bc4a201, 0x9ca22010a48c2010bc4c2010b44c201, 0xbd622010b4e22010aca22010a4a2201, 0xac883010a48830109c883010bda2201, 0x91ca3010bd883010bd483010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0xb44e3010bd8a3010bd4a3010b4ca301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbda23010bd623010b4e23010aca2301, 0xaa0c4010a20c40109a0c4010920c401, 0xac8c40109c8c4010ba0c4010b20c401, 0x9c904010bd8c4010bd4c4010b4cc401, 0xbd504010b4d04010ac904010a490401, 0xa24e50109a4e5010924e5010bd90401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd4e5010b4ce5010ac8e5010a48e501, 0xac925010a49250109c925010bd8e501, 0x9ca25010bd925010bd525010b4d2501, 0xbd625010b4e25010aca25010a4a2501, 0xa25060109a50601092506010bda2501, 0x9c906010ba506010b2506010aa50601, 0xbd506010b4d06010ac906010a490601, 0xac926010a49260109c926010bd90601, 0x9ca26010bd926010bd526010b4d2601, 0xbd626010b4e26010aca26010a4a2601, 0xa25070109a50701092507010bda2601, 0xb4507010ba507010b2507010aa50701, 0xac907010a49070109c907010bc50701, 0x9c927010bd907010bd507010b4d0701, 0xbd527010b4d27010ac927010a492701, 0xaca27010a4a270109ca27010bd92701, 0x9c928010bda27010bd627010b4e2701, 0xbd528010b4d28010ac928010a492801, 0xb4e28010a4a280109ca28010bd92801, 0xa4a290109ca29010bda28010bd62801, 0x7a88311072883110b4e29010aca2901, 0x82c8311072c8311062c831108288311, 0x834831107b083110730831106b08311, 0x728a31106a8a311083c831107b88311, 0x6aca311062ca3110828a31107a8a311, 0x730a31106b0a311082ca311072ca311, 0x83ca31107b8a3110834a31107b0a311, 0xa4163110a39631108bd43110a354311, 0xa41e3110a41a3110a3d83110a358311, 0x828c41107a8c4110728c41106a8c411, 0x82cc411072cc41106acc411062cc411, 0x834c41107b0c4110730c41106b0c411, 0xa35441108354411083cc41107b8c411, 0xa3d44110ab944110a3944110ab54411, 0x9b56411083564110a41441109c14411, 0xabd84110ab584110a4164110a396411, 0x7b945110b354511083545110ac1a411, 0x83d45110bb945110ab945110a394511, 0x731651106b165110a4145110bbd4511, 0xb35651109b56511083565110b316511, 0xa3585110bc165110a4165110bb96511, 0xbbdc5110bbd85110b3d851107b98511, 0x83546110bc5e5110bc1e5110a41e511, 0x9b9461107b946110b3546110ab54611, 0x8bd4611083d46110ab946110a394611, 0x9c146110bbd46110a3d461109bd4611, 0x731661106b166110ac146110a414611, 0xbb966110a396611083566110b316611, 0xa39861107b986110a3586110a416611, 0xa41a6110b3d86110abd86110a3d8611, 0xbc1e6110ac1e6110a41e6110bbdc611, 0xab9441907b944190bb5441908354419, 0x6b1641909c1441909bd4419083d4419, 0x83564190bb164190931641907316419, 0x9358419094164190b39641909396419, 0x939841907b984190bb584190b358419, 0xb3d84190abd841909bd8419093d8419, 0xb3dc419093dc4190941a4190bbd8419, 0xac1e41909c1e4190941e4190bbdc419, 0x728e51906a8e5190bc1e4190b41e419, 0x6ace519062ce5190828e51907a8e519, 0x730e51906b0e519082ce519072ce519, 0x83ce51907b8e5190834e51907b0e519, 0x9b9451907b94519083545190b3ce519, 0x6b165190abd4519083d45190ab94519, 0xab585190bb565190835651907316519, 0xabd85190b3985190ab9851907b98519, 0x9c1e5190b3dc5190bbd85190b3d8519, 0xab547190a354719083547190ac1e519, 0x83d47190ab947190a39471907b94719, 0x731671906b167190a4147190a3d4719, 0x94167190a356719083567190bb16719, 0x7b987190b3587190a3587190a416719, 0xb3d87190abd87190a3d8719093d8719, 0x93dc7190bc1a7190941a7190bbd8719, 0x941e7190bbdc7190b3dc71909bdc719, 0xbc1e7190b41e7190a41e71909c1e719, 0x829062107a906210729062106a90621, 0x82d0621072d062106ad0621062d0621, 0x835062107b106210731062106b10621, 0x7b9462108354621083d062107b90621, 0xbbd4621083d46210ab9462109b94621, 0x731662106b166210ac1462109c14621, 0x9b56621083566210bb166210b316621, 0xb39662109b966210bb566210b356621, 0x9b9862107b986210ab586210bc16621, 0xac1a6210bbd86210abd86210ab98621, 0xa3548210835482109c1e62109bdc621, 0x9b9482107b948210bb548210ab54821, 0x83d48210b3948210ab948210a394821, 0x83568210731682106b168210a414821, 0xb3968210a39682109b9682109b56821, 0xab588210bc168210b4168210a416821, 0xb3d88210abd88210a3d882107b98821, 0xb3dc8210a3dc82109bdc8210ac1a821, 0x6a927290bc1e8210b41e8210a41e821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d2729072d2729, 0x83d272907b927290835272907b12729, 0x83d47290b39472907b9472908354729, 0x83567290731672906b167290b3d4729, 0xbd967290b4167290b3967290b356729, 0xab5492909b549290835492907b98729, 0x83d49290ab9492909b9492907b94929, 0xac1492909c149290abd492909bd4929, 0x9b96929083569290731692906b16929, 0x7b989290ab589290ac1692909c16929, 0x9bdc9290ac1a9290abd892909bd8929, 0x729283106a9283109ca09290abdc929, 0x62d283109a928310829283107a92831, 0x6b12831082d2831072d283106ad2831, 0x7b928310835283107b1283107312831, 0xb35483108354831083d28310ab92831, 0xbb948310b3948310a39483107b94831, 0xa4148310bbd48310b3d4831083d4831, 0xb3168310731683106b168310b414831, 0xa3968310bb568310b35683108356831, 0x7b988310bd968310a4168310bb96831, 0xbbd88310b3d88310bb988310b398831, 0xa41e8310bd9c8310bbdc8310bd98831, 0x9b54931083549310bd9e8310bc1e831, 0xa39493109b9493107b949310ab54931, 0xa41493109c14931083d49310ab94931, 0x93169310731693106b169310ac14931, 0x9b96931093969310835693109b16931, 0x93589310a416931094169310bb96931, 0x939893107b989310ab5893109b58931, 0xac1a93109c1a9310abd89310ab98931, 0xac1e9310a41e9310941e931093dc931, 0x829283907a928390729283906a92839, 0x82d2839072d283906ad2839062d2839, 0x835283907b128390731283906b12839, 0xa35483908354839083d283907b92839, 0xb3948390a39483907b948390b354839, 0xa41483908bd4839083d48390bb94839, 0x731683906b168390bc148390b414839, 0xbb968390b3968390bb5683908356839, 0xb3d883907b988390b4168390a416839, 0xbbdc8390b3dc8390bc1a8390a41a839, 0x83549390bc1e8390b41e8390a41e839, 0xa414939083d49390ab949390a394939, 0x9416939083569390731693906b16939, 0x9b54941083549410a41e9390a3d8939, 0xab9494109b9494107b949410ab54941, 0x731694106b1694109c14941083d4941, 0x9c16941094169410835694109316941, 0x7b989410ab589410a3589410a416941, 0x9bdc9410ac1a9410941a9410a3d8941, 0x5b182000531820004b1820a4a0941, 0x539820004b9820006b18200063182, 0x4aa020006b982000639820005b982, 0x6aa0200062a020005aa0200052a02, 0x632820005b282000532820004b282, 0x5ba8200053a820004ba820006b282, 0x543820004c3820006ba8200063a82, 0x6e3820006db8200064b820005c382, 0x5990a0005190a0004990a0004190a, 0x4a10a0004210a0006990a0006190a, 0x6a10a0006210a0005a10a0005210a, 0x6490a0005c10a0005410a0004c10a, 0x5318a0004b18a0004318a0006e10a, 0x4c18a0006b18a0006318a0005b18a, 0x6e18a0006d98a0006498a0005c18a, 0x64a0a0005c20a0005420a0004c20a, 0x64b0a0005430a0004c30a0006e20a, 0x5c38a0005438a0004c38a0006e30a, 0x541920006e38a0006db8a00064b8a, 0x6e1920006d992000649920005c192, 0x5aa1200052a120004aa1200042a12, 0x5c212000542120006aa1200062a12, 0x542920004c2920006e2120006da12, 0x6e2920006da9200064a920005c292, 0x5439a0006e31a0006db1a0005c31a, 0x64aa20006e39a0006db9a00064b9a, 0x6e32a0006db2a0005c32a0006e2a2, 0x64baa0005c3aa000543aa0004c3aa, 0x240000000c0006e3aa0006dbaa, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0xbc000000b4000000ac000000a4, 0xf4000000e4000000cc000000c4, 0x36c000003540000033c00000114, 0x3cc000003b40000039c00000384, 0x55c00000554000003f4000003e4, 0x58c000005740000056c00000564, 0x5e4000005d4000005bc000005a4, 0x774000005fc000005f4000005ec, 0x7ac000007a40000079400000784, 0x9ac000009a400000994000007bc, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a5c00000a54, 0xddc00000dd400000bb400000abc, 0xe3c00000e2400000e0c00000df4, 0xffc00000e7c00000e7400000e54, 0x105c000010440000102c00001014, 0x10ac000010940000108400001074, 0x1114000010e4000010d4000010bc, 0x11540000113c000011340000112c, 0x1194000011840000117c0000116c, 0x11d4000011c4000011b40000119c, 0x168c0000167400001664000011dc, 0x16d4000016bc000016ac0000169c, 0x170c000016fc000016ec000016e4, 0x19a40000199c0000199400001714, 0x1a04000019f4000019d4000019bc, 0x1a3400001a2c00001a1c00001a14, 0x1dcc00001dc400001a5c00001a4c, 0x1df400001dec00001ddc00001dd4, 0x4a5000001cd00001e0c00001dfc, 0x4360000058500000515]
private def sub_c_0_0 : List Nat := [0x6003939823040036916ddc662b666bf47073eb472d001b48b6ee3315afcb2148ad1cb000727e50520a4000e4fca0b2164001c9f9498a31400393f292da5b400727e53ca8de9bd001ca05f8bf001ca0e79cf001ca11c238, 0x1ca42a855001ca011022001b8ecc72ca3260802003da45b4c56e2d99aff5adee1c2b97975ae4da8eaedded643cbc007294da9b40024319075a6df2e001ca572ae5001ca4708e1001cac02004001c9f949af35e00395803, 0xb31cc4006e2d986bd36d1d8ba14b98000e5231062000e59b8cc56e2da5b32cc51930400cd7f2f045cc2cea6da3b1742972f001b4b97822dc7663965193040100196d315b8b666bfd6a3842aae5e5d6b936ddb93928c36730, 0x8be08b97800e4e62cc5800dc5cc82aeb51c3b335ff33e6273622f34001b48b6ee3315b8b666bf03612836de9aca8e0e6d98e66003966d22dbb8cc56e2d99aff5ad9dbdc31011730007cc5199cd9abcc8006e3d983685e0f3, 0x3157b870f2de5fcb3666bf35eb968ea6d1827411d5ed0e9cc802733e6279a22732001cb76916ddc662b666bfd6bcb990ddbe64003966d22dbb8cc56e2d99aff5af2fe643879a0030086bd72f2ea3a9b51d5db64262c3d5ed, 0xe6408b97803009cc2ce8e10abcba51ddb0f5cbc006d2e6408b96f2fe585b77198adc5aff99f343cd164c115facbcbc007272be57c0072de5fb48b6ee3315b8b5feb5bdc3842af32007ccf989e688bcc8006e2d6bb48b6ee3, 0xdc5afef856a3e5cd00072a3e47c8006e2d981484c09ba3b28d37f33001ca44c098001b8c386b51ec6176645d87230799000e51ca98d31a001ca038070001ca07b0f6001c9f9418530a0036916ddc662b716ccd7fad79672d, 0x28650c006e30e1ad47b185da45b4c56e2d7e7986d04a86c608afd65e6c00371870d6a3d98d185dc5b4b666bf35fcc39902a0a41d399d1d008304e8734545cd4f30da0953521b15fe60002a55ff2bfcd400728e54a8951000, 0x46606e8e45c0bdce00072a0bc17800728e549a134000dc7cbcc2ed2d99cc001f36e7057d19d19e6000397f30007cdb71870d6a3d8c2ed22da62b666bfe6f464e68bcacb0d836f38001b48b6ee3315afcc1143acbcdc00727, 0xe5036c6d800e5013827000e51ca970ae1001b48b6ee3d99aff5af2f30a3d83873047073e6c738006010d79208720a84c09b9af2150872f001ca490120001b8b5aed22dbb8f978f6d99cc11c6bf39f36070a6837bcdb0015f, 0x1b88276b51b7afcf46cc13026e2448518875a51f3800000cd7ee2e5eb8771ed2d986158d7305448e39902a0a41d2f873000000cd7804dc5cbc276b51b7afcf46d22db360904390542604dcd790a84398000e507a0f4000, 0x941b6f5f2c001b8f716ccd6a3685e0f3a3973d3b73b001ca7952764ec003696cc2be8cc0dc59e740039c8e1e720002aebf3d87a06d84e891ce4007293d87b0006e2e5e13b5a8dbd9800c021afe61cb396f388bb0e460f30, 0xe528f91f000dc7b8b696cc37bcbd7084ee61cb0c2f36e5a57d19f3aa389a396000e61cb39b6e330bad77172fe721386ded22da62b9bdeb1e61b61b72d001ad77172fe73cc0270db5c3b48b6ee33146f79672de75cdf9dc36, 0xd7fb4b6672f39e8e05ff2cdc7b88afa3303716c17877e615a0f30da0e110f9b000d99afce7ed2471ad45ff2cdc415417d1b9b031398000e521dc3b800e520bc17800e5a3139780047c74c5fa3839f36396800e5274ce9800, 0x56a0039b737d6baff696cce5e73c5ff2cdc5cc28dc5b1c3ce79e448e6000371870da40880d84a0db7a79e000e6fad75fed2d99cbce7a3817fb8a699cd28746e5a8e1e76003666bf39fb491c6b517fb88f30da9a7cdc006b5, 0x800f5fa10295b30e7eb517f122429201370e44d800e4e528a5000d99afce7ed2471ad45fcd788e0ab9c800e523e87d000d99afce7ed2471cb371ee2d6bcdb9bf3b1783cf98143ae75915ab1abd9598f9737001ca7952b5, 0xe6e00f692ab05e013666bf39e8e371a101361c2f6b1d6436339f000e52c758e800d99afce7ed2471ad45fee21b87a66bf3d001ca555aab001cdc01eccd7e73f69238d6a2ff71cd81f4482b4070e725284dc39131cec00737, 0x2d00a91d08f8c1cd000728e5423c47800e4e5a0b4000e4fca3951ab356003666bf39fb491c6b517fb8b9b803e760bd55f3de6813a2409b24135c4d800e6e00f692ab56bb335f9cf471ad45fee3e7d35c7bdede68c6b9a000, 0xda48e35a8bfdc660879f309a67379b800dc626cc29abda5b311c268dc5aff9b94a3a07a6902e10bd18015074bda1d0006e3136614d5eccd7e73f69238d6a2ff9a0f724159e6c2abe6e003666bf39fb491c6b517e9a26bf39, 0x9ab1791f72d0011221d148e6c00371ed2d99afc11070e79cc06d0bc1e7cc6f4f2d2bf16f9680086f114a1f30001b8f6902f0ef5a04d800dc7b4b666bf47073c4d9850e800f9b737ac8734a1f300e80003a003e6db335f9cf, 0x88e84242d8c0f52140009b0e9b8f716d2d99aff5af2d1b613a240c41f5271199cd17934e4e000dc7272e786d9380003a72cdc7b8b666b5e5a310708fab3bcb4006e3da5b335ff2de6c2fc7b731e6006c2506db317a4e6964, 0x1d371ee2da5afc4dc9c00601242f3063bcd9729e95d759d55aaec0e26c006d2d997b6ce23ae6c0004dc9c00601242874dc7b8b696ccd7f5a11f2abb3ab96f6b21bb7630eb7300001d371ee2d7fad46d84ee711207d120, 0xd7e26cf414890b2702af2d00800d72f3630dcc28e89b001b3136ee36429beedf30001c9cc3186001b4b6659dbdc8fa4e000d7e26ca46e23d01d3966e3da5b303bf2d0060118ef365cabae8f55547c5c303c85001c9cb8170, 0x938003666b50e9b8cc2f2cdc52142ad1e1883db981b4aaa38e5ff30001c9cda1b4001b8c386b51ec6143a72cd99cc84c73387431398000dc5ad79d6009f836a4e000dc61c35a8f630a1d3966cc875178624850001d371ee2, 0xd7fad44d9851ec1c24282f9387a26c0c4e6e00f9d57339a50e9609b001b8b5f9e8da5ad44c7332405a0a54d7e6e0037104ed6a36f6645d87230799800da426e4282fdc415771870d6a3d8c2874e59b328f0c493800c02730, 0xe59b335f8c4a3c7a39b803131ccc9014a88fcdc006e2d7e1d36909b2c9cb242855a3c7a37187705fad47b022d99cea4e52c39a2f221d650dbcdc006d2136088b2074e75b8c3b82fd7e608a1d659380003a72cdc7b8b696cc, 0xbd7cc0006d2136088b2074e59b8f716b51ed2142a82f0efcdf9873a9392d46d0f3bd72140073790bb8f5a8f6da426c111640e9cb3716bf0060104c730e647a0da14a97f11c92f30001b8a42855dc7ad47b6d2136088b2074, 0xe9cea42f2cdc7b8b666bfd6a1de4e730e643139bd2c3d036ce6c36b0c1b64e000dc7b8b666b51883847d59de6e0036909b0445903a73ae6127017ee20abcb35feb596b3546d9e6a97cc8006e30efb4817ee20abad46d0f3, 0x1889b61d0dbe646d22ed1d0a4148006e2d6bcb36909b044593660748bc3121d0dbd7f2700223ee5d47f96f32001b8b5a8e30b50f79680090bb484d8222c81d3966e2d99aff5ac9ce5b178f40db1891224e000da426c11164, 0xe6e14800732dc61483bed205fb882ac9c009afef8d6b3de1540072c9380136909b0445903a6cc4860d62ff32001b8c29077da40be4e004d7e538c5970ad7cb00072729c5380049c00800f6909b0445903a72cdc5b335ac5e, 0xaab2fd0c8f6be57bd512f7001ca7952f743200394f2a652534006bf0a4157711ecd9874cf79d6a4226c00729e548643a000e4fca4a6855001b8f716d2d99aff5a874136590114859380102902fe581547e07a8bf0ef970db, 0x1ca79512d25a0021dc49291270006e2d7e148f66cc3a7b8f5a8bf1b63dacec85001b8f5a8fc317afc2905529a3e83baf765200396ee3dc5b4b5ac3d0f40d57baf7000bdd708dbbe4a895ad045ee0017b9852c97bd7b800, 0x4413838329bdf48521b29000ca44789bd7e1483a055dc5ad42d72d8984b594800dc61c37104eda408b5f8523d80bc3bdee6520035f8520e8157711ecdc7b4b5a98b1f81e99489b90b2701104e11e1c2f744c05e4b61e87a, 0x1360035f8520abb88f66cc3a7ad41a8e31914841a8001361eb5f8520e9b88f66e3da5ad594af790b2702d035be2ad6b64dc1fc0d40072a1fc3f8006bf0a415771eb529a3e83baf75ee0003d6bf0a4157711ecd9874f71ed2, 0x29c1e829074dc47b35ac85be34102d12d898ca40072a0740e800246da40d4b86bf29c1e829074dc7ad6b64dc1fcbdc006d206a5c35f94e0f41483a6e23d9b30e9ee3d6a38c645a029b5b1512b513781ed12e148c00395246, 0xa014006bf0a41d371ee2da5ad41a94e2e09197baa256a0e9948fa0f54102d11b8980d400728e5446c8d80048db481a970d7e5383d0520e9b88f66e3d6a5347d56c544ad6826071b61e8006d25ee0e95aaa248c0d4b86bf, 0xd7e0d40283a0081d02aee23d9b30e9ee3da5ad45f8db1ec46e8f736e626aca40dcacf398b4143970838006bf0a4157711ecd9874ce79e82914783d00006a0135f8520abb88f66cc3a6734f3143a361680072941c0e80072b, 0x6a01771b1d0a5afc1d6e2da5b335a9ab29159cb402a474bdd347348c03702f5200bc0001a805da414b5f83adc6c74a45672d06ad076b51f401371736e623727e4b82bebdc006e30efad47d6bf0a4154c287087491800052, 0xdc5b4b666b50bc7a0275672d00a91d4471b8bde3dd850da17800035009b8b666bf39a798a1d1a5ee0001a805dc6c7507077d6a3e8296bf0740103a055dc47b3661d3da417a8f43a4d073c47f3cace0a91d47e93c7342f000, 0x39a0a800052d7e0d40283ada5b30d5948ace5a01523a8c0ca40003500bb8d8ea0e48c1df5a8fa0a5afc1d055dc5b4b6643a356522b39680548ea23d201b8bdc0072a1923240072a1c83900003500bb8d8ea0e0a5afc1d004, 0x471cea8f45ee607a04c447e66480b44b5ae850c11000d7e1482aecc3a7b8f69077054590112388bc0a80003500bb8d8e852d7e0e8020740abb88f66cc3a7b4b5aa0e48c178720c95ee13847f3c653478e7d670548ea3f49e, 0xdc5afc291ecdc60aa4282209417a2184e0e17b81100006a013716bf0a47b3661d3dc7ad46d0bc1e76682f0000540d4026e2d7e148f66e3da406c2506dbd612800052d7e0d40283a0081d02aee23d9b30e9ed2d6a590112a2, 0xfe20c2241909c00002035094001d23a574c2c81a8000361101102f00006c5a022054000023a7044000590b300a06c00004750014006bfd99b48291d30aa1d01a80400a0e82d02256a0bd55d742be8cc0dc5b0080003d05a, 0x41c00393ea31300000238b11e0000d82a05e1b4110050e01de0987a0001283b8770001fc400630c90a43b800094100380000360a82902200a1682f06d0001284005e0001a034c290b40000d84e0441480004a09c13800040, 0x200fff960007b8ec883485000011d4ba6000e94663f67fa3fc828e61d9095d2800094ca4693a4100fdc730ec7f2e94003f27fe398833f7748001fb3fd1fe399f932900107a0fc20592bdc0020e48c83800727d4891800098, 0x7aef2945a4d81f05ccaf2c2f7031d57301d45d5dff2d000e41df040e60000e3b7f7621085a40d82c2144097c49afa600c2990a7811615632aecdd6f2d27bcb4003f470cf6c2140d10afa4fcc0e853cb1c83be081cb4000cd, 0x2f8214337328507d4cac0ce5a001ee3b220bcc8001c7e62f5f9940b82a204bdbdd454f7242994853cc4001c77aef28ef24d7c903e0ba2a32a5edee73200019a06c1610a5f214c8532a7d60673100071dbf8b476210b96866, 0x850360b0851025f1f4c017b8788ab1f97670386a3ad279cc0803e67fc76b9b0007b6ec481f340002d1ee3862f84f20b04608505de00ebe66000f028c7ea21440be97bc7d527c0ce62000e3b7fe5bcc42304282f03a0abc0, 0xe72000be17b82fce00008510309f9b800e5afdccabfd38edfc2304282f03a0abc02f819b99731e67cd8003f46102d1c9bf77f8f38e3f333ebcd39b04281a21440be9458558fcbb37ec33c6a3ade66001e71c77f8fdc5a734, 0xfc9fc9001fe34a01ba5000394733a579ce98028b4652ca400329198fd9fe8ff20a398764256520009e3291a4e4f968e61d8fe59480038edff96bf77fa6579b7390ccff399a8ce5a000ca9c77afcde06bdde71216061f8, 0x726f04ab97c7b8e940032919a34dd23a51ca39a14906e58ca40032919a34dd23f27f2400760eb852e94000ff20affdd2000652e919480074a3b075bfd7ee34866100748e90003a5199cda1290620b00dd28002003fe01f36, 0x3c2f9dd2800706eb841196045ce60ba50e750679d8000941079d0002fa1c20d739000ca49eba481ce9599c27e6c655d73d9390e9400004e6dcd8003930ca211d3ba8169cd800393796194328007fe179d3005706e245a046, 0x76b05de09db2faf9ded3ae702784ab870726088593a5000929ed4193b6941c48457267239c3ae74a00194ba57ef0a6078ff20ae91283dc8327879d3897480019493d74a349fb3cd7fa3fc82a8b7fdcecc93cf724209c4951, 0x3e9cf87fbf681dcf469046726f04ab97c7c3cfc0073b7127d002ba627af6b9e87020a215f3be83f48ad1640c7c6b2964bc1e7c0002573ce7a0002006381dcf00004a0c9cec0032927ae90663f679aff47f90574ae90003a5, 0x82402de0acb7c2545d717d2f0f5c058003f4b2926bdc7c2ccc80b322a3009c1bae4a21a421bb3734e15bf80b0160039380b0160000239a73400038175044e99eb8b372671ce33aee800019493d1cae939dba600ae0dc48b4, 0x74802df940a198fd882c25611d04fd732e84f056573a82ae983800b000b2d64c15e84001c4bb5e75d04003a4e7eca49e8ff7ed038690cc7f2f25844277f1d020900b712ed5dd05e594935f5a2c3c4f7201332016000fd308, 0x2f8eb8bd1c6767051bf9f6202f6fa38001a494201f4600104d65412706e24be1f77aaf80a8f45001ce9c1976792f546624a32b00fa20007e502a128cc495cea01b8332a5d9eaf4300002c75f3f1fe41612ba4001cfd9493d, 0x850eccfb1fb7c0facedf43000e9802b831685f1c9bd5e8c63fa4000e75d11c1c0c2ec5f1eaf44000ca79f80b1d6e93a1f477e9033a305e707d14bb17c7abd1c00329e7e02c75ba4e864f7a241359504ba285e0ce117a3393, 0xccc83104706e25e09953ee929c9bfc514a3200f4800102a09acb5930760d85e666e9802b837e81a8c7f447abd1c0024e2f4f33a200074802c75f3f6524f7a1f47e8904d65412e9017822bf7e8cfe5c9bf42f8eb8c997a, 0xe9000020333169cf2073de836fca1206a84dd202174be78003a5906706e24ca954726dfdc90cee96001c3380e9454915b7f7123a7a580070ce00ab195e93d28003d97b018cc9c26e92003a43867008ad151957c8e5925748, 0xd55aadd513b19ceb1f9b922b07db626c3000ccf623fe164fd606a8c4a210832c187b6657a4b967067dd251067cae19161da7d1b100040179acd031c26d880035fed2d81b0c00727d99b8f606c7d87b1b626c5d800002573c, 0x74c015c18700d507611bec7aaf5b62bec0005e8cac0cd8a00002ba631e54612f48d86fb1f6000095b0f61800667b2361ba97502d1ed3e6081cf19a3e8454e1883105706e25c73b4784654aa09848c5d9c9ea5d4da9f546a9, 0xe8fb21d717a391030c9f3c0e0f7a0e85e84c1a8fdb87d90000058ebe7ee57638d27f3cf000329e7e02c75ba4e864f5e0bece8e71f6340f83a1c0110677a85d5caec71a4fe764000704e54666c7000178cac25d8c003a3bb5, 0xe8eed5ef41d84617a12b3310906e12401e7833945f4875cf38070676fe0380072701c038001517cc550fbb7f7f810ba47480007edf43872083b474386700548ab3ade9000200c1b499cf000329e7e02c75ba4e864f5e0bec, 0xa17a01a8b803b23a3a5074800207c1ce86f07a380000a4ec68b94322dfde5067e86001c9b801a7b2000382710540fdbe274800038175704ca40013d653cfc058eb749d0de0f47d90f2dea8d201c1c0bab95016001e0bec, 0xe745d9cb74d00002dda74881c7efa5a5059506de013b766e1d2706a044e9840882805d30003c283a403a5800e8e639c1748000f55e5b2981504d65c14748e90003a4e8e639c13a40001283ff4700093d65b297ece902206a, 0x2ece59c18d3e98001e113c1a6419e041d7befdd9a41c804a31450d1e9dd3de53fb2f0e0435042045d38000673eee17a780074c014350427f6e14fbf4e00002dd23d5797d3205425e9af089e10678107564b34839d3000250, 0x7aaf2fa8745e7502a09c14e9017ba8a50594939fbc1b781049e619119c19dc9750001035faa4eea2001eabcb7065da05413e8a63d283f7e8a001d23d57964f069bc059504f9d17672dd400000b748f55e5f4c827033a773a, 0x818fd127f54000e9805f5020063dc1f5300102a1287020cf0ba8000016f2deaba4e99d41e10d3ea6e9802f54e9707612906e98003a408584dd50003c2279d4a0ebdf7efd23a7c2584d091997530001284010684bd48003a4, 0x78309c9e0cdeace5bac00038edfc330b2611d582304281cec5e00853eefd7abc0c7e893bab00032a415f5386455d5c001c76fe1985930881a21440c0e7edd50c9995799d55f4beb3efd58001e27664106a38675a55baa800, 0x84e4f066f5672dd4c00753792e9ba600b815094383c283a4f06699475ae58e3f58000e9ba600bea7d61f940a84a1c1e141d278334ca3ad72c71fa9800ea703c02ba6e9802fa474b65211a09c148381a9fb75449e411993f9, 0x815097a83c276aebd99822710ca524994391091fb3d675c19cfd90479cfa0edf58001d3005ba600bd4fa8747201d2dc187008c6560a7540d4fdba9800ea6f2402ba6e9802e07f58e8fd2c38046829070353f6ea8411993c1, 0xe961c209acb829073adbf4ea8fda0186a1a6a2de0f43803d6c00193208cc9e0b812781aba7c27eb6003ac40f7bf02a12f590e0f0a0e93c329d3dd6c24321d680040a81e089c10673290920e990652f53ac8000bdb1ba93f2, 0x705d71c40b32ac2612339ad4ba9b53f58847d2f54f48d55aafa9800e9802fadb82391d4fac40f04419cbdc13818ca4ca3c97a8924e3990807006058cd75c4120e042498e53ac000008e37ae000017d33a9f5aeb103deff47, 0x498e19fb9013bcf6faf0002a2655f575f000fa1da3f23e6f75d7bd93e8191f5396666ffbae8d0781d78004007fc933ae80020a20cca382eb600212bf4819d1d282ca2f8089d33ce0cfcea09758001d321580bea7d6bad822, 0xdd1ba7756eb77a93200b33806fa8edc300010be184316650bc003af704fa1e6bd3ec0e8fb0f62ec2001e9baf19bd88003a372076c833eaec200020063815d80003937d0f75da1da800fc9d1f5e38e657afbad7d4f3cab9f4, 0x75fd8d28c0019b009e7762ec6000800e67e502924f62ec4003b13d180033fb1800728e5c67bca7243a033bd886200393b937ba119f442f596f19d6ea3d48650e4175d4ba99ca41f815a9d28ea87ec18c1aba3dc9b97736e7, 0xec0eb5eb8e886000393ed2dc7b8b5feccd6badb5beb8d73aeb5debcd7ba8f526a6d4faa7556abd7cdf9bf000704fa1c9f5f7ba11bb0a5172871a186bf7370c0003e8727d7dee84670eb2e1813b8625f7b1b9077c10218000, 0xeb0653adb34705d1df940a84c92b9d39600a6543540279a78a186a3000e09f43dd860a32001da768b2c2324970ee5218b338305e1d693b700ef8caf63860002013ea3b70c4003827bae4faf046860945c3b7e7eae501a9c6, 0x705d33a9bb4d470380286ad6dae35b000d70fd2062502f8e5b5c00000aed351eb7706e59250d37f3ae00040e7041a8bb1c77aceb4c99017eb0360d842498e4b5b800827050bd17ce88f61c1b96d49ad8000e619afe752000, 0xe8e4f0803b13ecf75d99047e9d5128403d460039d07074dad800753e9802dda6a381dad8e46b8827ce9d30050d4f58bb38372cf6069ea4d460016517c7804ec9e3aed70003a9f4c017adb9d4135945f1e03af279ad80000b, 0x656148e6d77aec006a3d7202de6f54d745f0e399575a4049e6bb7ef0a7a3b348310692684672401421ebc001cedc49f42aef875d80075ef64736ba00012831eb900002fa6753d47ada054135965ed6517c828e0a093af, 0x76210defc0f0c904cfd0ea7c2f58a8753000ed0a81587d476de7bfe2f0405e074c000cd041994834e4c2317d728eb868ebf001a8f5cebc3905ee061947edaef5eebe706eb83b904835af0001061cd0a75f00008c945ca6bd, 0xe770a599c180865e5bfb9219dd4c003830efceded6bf79cccd45bfe3b6769ddf4c00012b5febf000e0e0506479c18decc197b50a59a08332906a143807264175fa8b769d31d77531a3000ed4317f67db5f800706eb89db85, 0x7d2404078007eca3127c2966663e1380feb1d7c0780079ee48333fc3c3d7baf8003b6929f0f5e00003caa3db01e0039380f01e001fb28c7b5068fa33284f060bcf587fce48ed8667f9d6c0028b19cff1bf866eb00035c877, 0x20233a0c0432f2e4baf80075aee4a9f5b001af1e5ea3d7203fa3f4c00bcefac334e72e51c08d101e002067544a0ff7ac000e8e11842c1ae980035e3cbd47ae405bf6ea893f5f41fe99d4c02b8908dd6c079f47c28acf03b9, 0xd4da9faf8000bccce0c6bc001a8c05eb9d78f2c07bcdd75d5127c1febe0145a74cd7cf21c489848dd85cd3e1d4ba98fa151d4f0bb55ea9d5403c0022b3c0fa480bb9ec20035cbcd5181dfa9bda09dd319a430729000ed75b, 0x328cd354bcbecce6b536a7ebe001161e17d5d98003e0ec8f2f642507c28ad163ba7d4413b28002f6559f0f64000011d0ba1001d7fb1b932f6559f0f5f00093cf03e1ec6000f99da2a10bb55eaad530a4ca3cb5187820339a, 0x7e9031287650004ec80c1b7b702d9a4280cc7d9c3f5f00017841418eb00035180b01ee99c473bebefd2067584a07cdfbbda0bc03c0000f74c08821c1e017d704c246d47cec59b88705af1fbf5f743d94f995085d0a755eaa, 0x80ee2755843d54e4b549792f0f61d713b70a7d9f86a6d4fdac0040ee8efdfb3b34851da16524ded25e5c93ca08619802f6a00020dfbf477b3afcca6c8ed2001e0418203da0003f4818943b3800044e9821f3b781d61fbf5f, 0xd7303ba3bdaed839b9d9f471203c0000bd4603fb2eb981dd1ded3b4ed5dadfa40ceceb29e73fd781060ed13c19c649e7b922a2209c4f6c0010b9ed40e016ed19a76820ccce0d2ca791d760f89848c769febcd49a76ca83f3, 0x85e01442eb9d6ced0733c8e82e0c4c2463e85db6fbe8d57b79166dc7dba97536a7ed9b4e086d5db7b5b6d6d7db3db400004db5b6800727dadb5800004da7b4c006a8d53aabb6000e4fb736e000095b7b6f000d4602c07f65, 0x169ad9da6c2da6ef210ec1daa261232cad4bb5a066d7db3b6b6dedcdbdb7fb7a4a49bdc1ff179320e0f643bc00092926bcfee0001fbbfd66676bb775d7bbdbc001da3c5003b7000009b0760800e4fb0b61000e74e9b9ef47, 0xe74e9b9ef4700a2145a6b9d6ced1de6c27eeff7b8c003b4fa1163ed7cfb0dde000518789c9bf4860653b8800d6c92bb3ec17804f080f417b6ff8ef6c200092b9d3a600a2d126f707fc5e4c8383d91b040042e85fce9d3005, 0xda4dfb60175d95b2f65000456785dcb932ac55dd7ec2000fd1458d3784ed4381e1044e984105e7fcf9cedbed00039b9dbc274c1c1de000d4602c07f3a74c0175cf3d169db5de1767b2e0de76c8ece65007800017a8c07f6d, 0x72655dd7b83390559d7388768fbc9d97bd4ba9b538803b7ac5d184083eefb546a9d55aaf566af100000bda2b2acfbf65040ee4f81ed04349a2003fb927d26408140c3f50a214b09100000203da10103c321fa827dc800035, 0x3b6fd9e82517780000780bd46ef207ec2106211d36c200003c05c0f20cccde43c276a26123070652201d3382d56e682f194d4ba9a17bcbd4ea2fb63feda7044eded5dbfb5b6f6d7db9b676dedad84001e409848c8acf0ec2, 0x100e68edea5d4cffb53a8b3bce4df49953e6f64a817bd5707fb66c200003f5180b77903df6906667b09e43c276b0cb9e89848cca4113a6704e23558b3100e6b52ea6d4fdb369c11845b54beed6dafb676d6dbdb9b7b6f9f3, 0x1cdcede13b574c015c19f4d722d0233f6100f05f090449f071c9995026001de00fd4602e07906666f09daec274c015c1eb9168118cabf685d09c4039a783059e5a4f276410333e17bae1409813000f204c246666178423da, 0x76af6a0d1dbebbdc8003f4818a2c69bc276ab2de08d1d85cef6540fd940002f3da83476dff082044e4ba6191729b28003a600bd336100001fa8c058137e8a2c69bc2ea8fda00eb9044e9b9d88281e04c003bc01fa8c05813, 0xd5706bb7acb4a3af60fbfc8105f4bc76c7af0c0fb3efd4da9fba00001fa8c05ba6d72ef1e1070d85dcc0001301fa8c7340f82eff48375477800007ea3016ef009eca669dc9d36c2d72f0a0b8e60260039dc0f20cccc2f6bc, 0xbd0bde73c8784ed44c246ee8089c40b3105dd5fec093e7b7ded3e6dbcca515edcd56e6b536a7ed9b4e08ed5db7b5b6d6d7db3dd000754668657b8bcb80078127a493b4f87ba8000bdcede76b90e0139febdaea85459a6bc, 0xed9b4e08ed5db7b5b6d6d7db3dd00077301fa8c058e677903f5c90020c089d33887e8208f9be67ce780ee4017780000980fd4602fb9f3b81e17bba13c77841b5cc0c044e20411f37ccf9d1622b7c8b2d64bc0ee60039dc0f, 0x51893dcd40883fa9bb66a7eea00007bbc76a02de13c8ee604f5182274ce09c40b3e7703de70820bd0cbba1513e6fda13f543b4655ff3cb514ff2003d00cc410ac3878640004c246dbef69f36de6528af6e6ab735a97536a7, 0x840f04823dd81b073bb33332b09de59f6ec6fa4078003e854617429d56ccf55427d527d833399d4ba9b53f76000011ccb9900003c05bbc785dcf51c32d72fdbaa73d790261233b5027cec3bc0f79cf68421952a2f2f55f61, 0x778ed1e174b81c7e4833e702600002ba601e1c02340a828400753c177800002ba601fae79ec0e7b4118803c17064ec7540d82cc2213f37324dfc09800017a8c07813ee6ef1e43c276a26123432d73cf5fb754eea015cb046, 0x209051ee6b97edcdd27b7f72671c0980000ae9807813864119de6b97eda8ddabc13e83aa0b013000e9b5c87000a2d09e0e620041a0ca4f727cb396b96d460000780b768f0a071f92783b184c8578105964c3200003c05813, 0xd4fd2d65f637c307fb66abd5854757bafd625f4a81db71100f5ef730001c194b827925f524bd67ecc27b180001e02e113bced8ca755f4b001051e08ea77800007ba600a2d009bdf81f074763083f41c0233837830709d8ea, 0x10506411070eea0000980b01fdce19763e7705984b071d4fda13bc1766ccc4113c3f0f71bfa4f325cb1e772c000179f940a4921c3b1bf6044c2441416848c23b180002603c05bdf81f0779d8ec3f41a5e439a13091b52ea6, 0x6127e5ee4165921940000f01604fb985e865d8f9df2c597dd7bba517ed0075cb095149301138271102cbe9f90caf61ee1950260000780beed09f5cb09704f30bef7700003c05b071cef30beb8275a1c0bc418eec0002f333, 0xee6001fef737b8559c9ec83c2ed7b980085e04c05906328ed5c9f7451476dff773001ced84424ec00002f42feeac2619022eb8e20599f990af71dab3484dcecf9f74e58000257608640000780b768f089e0ec78103e0b906, 0x7f004800308ec102df9f47498089c10422fae53b980059604c0780b0bddd796760ee61c205419830cd3b93fd4a3af7bb17d2f0f5f9600001e17965f75ec002c09f2c044e0bae3881665f7b9f7672902c21773000b2d28f73, 0x3f5cec763080d2f71cd3c8668261236a5ee6049f940a84c1c124b09eb2fedc9a8a51700809000596f719a39a01e02fa3f48044e09c417d328049eb393612fed4528b804048002cb4a25f5ee394202cc821402824ec409249, 0x735d320d6a5d4ce0753996ed8f37adeabd5876b57eb102400011382166208bdc0b7e6e4d25f5900017b9df6081420838022e960000900f016f7e079fae763b034b9a791d2c4c246d4ba9b53f2c00004c0780b597cb1efc0f, 0xd72fdb51bc8712e0c4c246027aafb6065734200abb935187e9fe6a6001a97536a70ca000a898f7b404c000130ca049d36c20e00480001301e02c09422e5817ba5c16612c1c753c17664f0831f878cf71f389848dd6427070, 0x8dada106c2790e25c189848c197b66ab2a2f84be3934a093e01ea7000c275cc14d4c000096b6d84015d304616803f5330960e3a9fb427766cccfc3dc59493e09393d465f1c1ea3000015d3046025ada106c216803c05c14, 0xee6001d3005168e25c1f2c2f8941c9f2c000f87af151793cb0003a6d7202f51bb401e7e4090ec610e25c1c125945e5f0ea7d4e000a89f47a9a9c0000574c0480780bd6c11b616a3d4d0a476389d4e7eb5180074c0145a39a, 0x1d87d1c4f76001a8c02ba602403fb9c0ee8f029ed7741d87d1c4f7300103ba3885834fde1430782bd082124d832e4bb4979ee800005ea3768e98028b402403d849f9d73a9b53bf7851cb09e6c8780b28213dc6fe64cbcbd8, 0x803dac0000bd46ed1d300516804807f73ed6c24fceb9d4da9dcd40a200f21c4b83e58261230137f819755bd6ed9dde0fea70005e927393eee003b9ea300ae980900f01703ba3885814f6a0d776ed70656574278039fb5800, 0x666655c9a8c515007b9800d4e02f51bb474c0145a01201fd1e0773d6127e7b5bf7850929e4976706f609e6c878064d653dced6001d3005168e6ba3f3d200f21c189848c63c32eab793db1254217f8b29ee33332ae4d4628a]
private def sub_c_0_1 : List Nat := [0x1a6f73a0880ef40000780b78105473f79001daf53ea300ae980900f7e4929cb176ef103842c2660f055ea179ef000353812ed6fc9253962ecfdc05ea3768e98028b401ec24fcc267f8217b9bdc594f020d8e7324f53bc000, 0xdbc76bb7bff7b87836f00085ee98028b4dbefa36f1f8db8e69f3c85db7b0de46dada7b676aed7dadb7800004744e88006a374dde35cf79d4fcf7b580516804bbd6c12ecf65c1994d91de800012d4e929d300516802dffa50, 0xd47a9f6f0ecedac21e4741706261231fa2ece6b55bd40ca5e7b6421d4600353ea300ae980900f017dafbc6b9e7a217bd396dbdb78003b474c0145a3f77fbb79fe1e2518fa1c99da32afff6f0007fafddd142e768c1e0aaca, 0x70fdac0024f1a4ecbae00074c08b9d8677f0f14003a6044178413fe48c0004c246130001e1f5c016f10003c3788f149dbc300006c1502f0440176f0680d305f6f80016811402ede001a8c0973ad4e0000900f016e98028b4, 0x74c08859b86794f3c33c0f7efdac21f3a01603f5638271039f58bc07c3d9128393d5e003566afd58001d30220cf03f9d043852fdc59b8677eef5d80e7279d9c80f5f7b700565a518267cdc43ebeb8545e5bae326fd4331f6, 0x48cf1607f3a04410e14bf7166e1b57f78d63de8f9b88e7e3addef67202fcfb5eb0d5babc0024678b0a757f78d62f25fc76bd59de8003a681fce8110b370ddb5d83e172603cbe1c6612f63bc00081efdf9d2507c3db400246, 0xd62ec39d40f0bcf9df310676a779e715432aea9c98ced5c000113a60ce2cdc300b01e04b55b8271039c21f3a2a0f03ac76dec8e4f5780074c08859b8648cf1607843e75abc9e93b704e21debc0d56543b6f64726f14003a6, 0xef4001e73f732a179fff78001dadd3022166541ca8d2727db614bd90bc655fff6d0007cc75bf9eda001c13882a1dac0002274c19c59b86761cea0785e7cef98833b53bcf3bb9c007f8410fb3b8e7e001d3022166e1b576b0, 0x4410e078b370c4f40928b51434925bce90aed409951ef6ee3bd8007ece54babde3f6561e677b000f15d3022166e1833eafd5dab79ff6b27bdb5f4f7a516a29fe0663ece1fb6800166e4fbc1de7d6179ff90676bd0421f58, 0xd5a5d5f3bc220dab80038274cfc9e485eed7075d8175ef8003b6c2778ae98110b370c3afbdf3b7e4fe42f28b1a500fbd800edb09dd3022166e187593d81610c093c581fab82f6adef6e4dfa10632af05d775d327dec003a6, 0x70cf179df64025df1e2800044e9833f3b087cea09764000e21c13a6045ab8413c5166e1a07bf7853ce945b93ec9dacf9bc978a000e43e1ec9ae3b200078ae98110b370ddb605c2708604bbdb82711df39d9f381fab9d805e, 0xdabb876b6d5000013706ae000e98110b370dab8413c5017d0207bf785210f9d0eb77bd9c80bc50004f5d3022e7619fb23c983bdb4bab951a4fe4758ece81d000000b27b049df842592e06099782fa3adebf6d000e98110b3, 0x32a349c9ee0000e982f3f248c088410b370cf6e05f7be7ef38f99512a9de9d50cee7e00083333e82f6dff1deef6001d30221041789e8b3085d75c097d326e55c98d2dc0000256dddba0036e841dba000256dddac00369eae, 0xdb5b6f6e6d6dba04a11423596f7370382653df0bebd0e76eb068c0f208e4c2f082ebbde3bdbc5000e98110b370db839df407e417b7000074c08859b9a70cf104c06578bdb211423596f700940f0bd215daee0ef7cfde73f6, 0x74c08859b860bc209233d027bcc882bff516a286924b800ff1cac0b32c199c0bd0000919d305e0442cdc16ae7fef9d4576b800f40cb3d0000cd0ca400726a2b5700074c08859b9a70cf104c06578bdb3576d5dc3b5f6c6d9, 0x78826032bd081efdc21f3a83ddb36cedae904f405f3220aefddea507e8b2c758e782af40006abd5aec3586b1db4001d3022166e69c33c4130195e840f087cea0f76c7eef6b58ed6ed7aaf56eb0db2003991054a0fff6b000, 0x168215c340020bcf9ffbe751434c6924e3e8ff9cb3cd838f94c915079f07800732e8e1c16584e834e188380b77ef400002274c2cdc33c57a1cec33f647e4f27a418e27bcc9ca8d27f23ac76742782f14003a60442cdcd386, 0xdac001c33b216813802c1708b078007477e5ae79941e7a1b59c30b408a015e800020bb59ffbfd1a5b58007477e5ae5e873283cb2a0af3b00a2d042b868004179f3ff279d45273b17ba7d9e80007a1ccba3bf2d7305f9d805, 0x328e05c98d1db2003a3bf2d72b2b6b73adb2b2e0d3347fe94127bfddac0039d4187e5ae60abc0ed039dfff67ed4339e7758324e4b6c800dbdd1df96b900a216006d60e1b0b6b000594ed20abc027839dc1f712f8ff5c9a50, 0xdb6017a3b34801b59f96b9835da02124cebae4999979ed3b800004adb9b740007f080f6a0fc19669068233a86fdb0365ec9db8003a3b34801b59f96b9e7506b6cf68086933aeb926665e7b4edb00020d9a7474a2119e6f39, 0xebb06b6b000e8efcb5cc1e7a1b59ee334107001cd6dbd47b75da6e0dc3cfdeec0d3c4ff5e6a4dd82ff9fd9502027d9db6c100001600042499d75c93332f2641fbb83d91cfc003b46690020abc01ce407b8bfe79babb70800, 0x596b2770eca001d1df96b98341c370aca785070836d6001001f973b00affdf3a4eea2a31451f47bafedc48663ec4f1c2eca000f43a3bf2d7307b60c1781e048386d659705a0d3bf6683ab657547fbb04006c27b9dd59a6bc, 0xd72f4360f3b00a2d042b86735003653dcdbaed370ed67bb034f13cdd5cff9fd9010cc7d9c2bd0001001f973b00a1092675d7244059999070ae4d463fb3eee25ef8d32f2e5b6b000e8efcb60f3b00a2d1c30857a1ae7656d6, 0xdb6fe76ebfa0d47edc3ee0001cf1466dd000c2184bf87f49336d800767b075cbc9d941c1ef41b3f6fe8f1401514105fcbc11d9b040004a082104000412ec935cb041001ae753413d94002074270e0c21df80fd82003a3bf2, 0x83bae5e4edb826fe79d176706e5869ee10003af6dbc0db60003804600ae079d97d826c22096db2f0f5f7080066441360ee0001b07706c1001b82074270e011984005827cef70000d73b8038413611b6e096e0001ae5ef41b, 0xcc7d9c2f7b000011ceb9d000fcb5cf3de7703802ea308d069df904ef60009e93b78db84003d0764f73706c1202ccf70bdd81bde8383e183eeff5880b01fa8de373b0b4261e4b9ad58197b66c1000f7a071fbef400370c0e, 0x81dae76dc137f2345fa86ae9c0179d3f80001c023005e7704d840ea7f1049fd24c7f0001d96c1dc22609d93d7a0f737077b7bb037bd0ea0e104df0c1fd941dcfa3f600ae25ce8b420c195f5f6c3c5b6a01150d90eb4c8427, 0x209005c3a4c3baf6fbd8007bd03b5cbf2793b05fd6db850cc88241be79b75261e27f2e1c34042726e48c99c77b1b800005e31e419c1edb00103b5cf7a0d4c2402b87826fe79d13de9db04003dc764f43706c127a4efbdbf8, 0xd820037007008c0179b77b7e504c2f309853b800004600a1c35c8777ed0a75ea516662135e17d2f1001ff193726338693adef600023005ef7ae43bbf6853af528b33800ff1ff427326a2f9b736000015f93fa0bc94614332, 0x20d09f9b41a7fd060823bf78203f5181860e211e73fcee6060003b27b8fe1e86c1d730a48373d83e1df6d805e6db685a098ed8e6832f36000011c7736001b81f93c9db703dfbc29d941c39d176d82015c1bd881a2d364193, 0x61e2bd0d73cf6073f6088b2d27b8672707dffbf40efa8ddfbb02763abbb3bd82cb2a0f80081c5ed65bf8853cef51bbf276411dec1c59507c0010632ae0decf3b7f0001e2bd0764f71fc6e0d83ae79ec0e7ed0a60fb33, 0x76634cefb86efc000758ec784e0cbb77d001a8f9b3fa792fcbbdc1681ab2ba6976836fe5c9b837b06447593c390eb7be00049ddddc9bd82f863e07f7b000fea0a2c949d049debf91cfcd80040e7ec1c165f54828efc756c1, 0xd4c2407bf9efeb2d27bbf80694145c0f839007a1f43001077bd2ca70eef49df7f0010539b2cb59202c07c1278039f9b0000e1cea0ef7e000f25f9005d462d36086a7f5cd83877cefafe468f4d83a63d2777e72cfe8003c1, 0xe6c1c20741d0d5d37be3f9efafe8006c1d460179b06a81cfd965a4f77efe475736000f25f93fadb7d0fbf40e7ed0a565a4f7f2c2076412778b2b608007e4fe82f77ee87039fb429d83d5009308595049fd0007e417bbf736, 0x808f70418840b5dfa09eb9e770a602800036088226de7a0fd03486882f0100001b045b7822083109075e8000030f140c0008090160328a78a001e2bd003107df93fa70c2d0226de00b0742f018000f25f93fadb7b04028b4, 0xeb6eec9e736000f700281881cfd8383e13b507e09c0a0bd0a47630884f04b60901320dfc21ec10001c2093bcd7a5f4bc3d7d82001fb40e00bcee14f757f0655f4c27390e05ec6bd2087d9eec1f000410c9b8180c0000d822, 0x79464360800d72f720300586502b9d426613cdbad38727bcd80040ae74c27bd75ae65cd8003dc70c01760f47e64cd0ca3cd861cdb60800e6c1c39d3c282fcec7675ae6c001e6bdc030f860541a3b5cedfc3b481efdf5ef5e, 0x807dfc001db3b4fa9fb1fbefe003b273a85304d84f7d001cd80c40d7eb0a3b23df83a947a1c037c276fbe0004a2e54e41757add0c003dce64651c1736000e19ee40600bb075cf36e8e17bbf6ca826c25fac28611049263f3, 0xe6cf7203005031e039dc2881efdf9d75e7c2fafbff80001cd9ee40600bdf3bec1df01e00003dc80ddf39b02200a0600940f7be19fc024972b00ce41753b6e05ea13b320ed9f99def00000110187c3db7bfb88f00000ed77f, 0x60e19fad6c6ea4f389ebb53b6e1df31f6f00001c3005030f72036c1045cdbc04850bc208caf8176be0a1342460e19fad3ce27a76dc3be63edb040073b79ddc8edbe87cc779f9c013ec925fabde3c5e080073a087d63c0800, 0x781e0800005f022082f405727b05c378080cfd3b078482cb2d64c1bf0000002f8110417a02b93d82e180c780f04fd1f3f83f08b2e06f80000c2583c27f08001ef40e3e7e0c0005e20c655daf82f0400002f8110417a13424, 0x81fe2000406f0a4f405f86f0e00002b812f5071dff3af0c001c117b3287220eeb8f0a0001100580ae4f60b86031e03c13f420a651c178000008bc081210417bb078282cc247541777e5ed24b95f0400165ac982f02c758e7, 0xf0eb2b9d17cf13e2b5cbd92f67235c78700104983bd88285ebc5000e76c220978900103f9d8ec7841c165bbcf0e00002c05727b05c3780f0efd3c43822f67235c40f7843b3c000000a4f4058eb702718bd1c87aeefd8473a, 0x2eeb240978a0e05eddfbad277e2800012784ed09e3ad754543c500000a17a03106f0eb25e0c1a27a1c1e1406000ccc836bc0e0f0a0d905f0e00002f877e803e0378627a4efc441c596b25e0786000b2b9d3bdf1000002f88, 0xd79029fa6b9e76f64bd9c882af6183c0500001602b86727b07c07860bc04a033f47cfe2fc678d0e0b2ddebbf277018003c27804f3c68000244f475b812f4f05df8ec0e105fc6000024b27c513d1d6f05df8ec0e105fc5800, 0x595e035180b01fe25e76b819a5edd7eb8000b28be406f0003c05eb8f0c72363eb8000b2bbc8ebd4dae0bd786001de60abbd1cfde4003bd2764f1d73bf2f5e000073a494e5a0300000b015c3393d83e03c305e80cb2b9d17c, 0x74c419e093d785d67ac8000ce19a07c1632a5e9ec78e00008999881f0b07082acb83be30003a6045ae3c140fe763b1843bcf0d02c40c1c597d09e10eb77800164977782f509eb29785e18000ece77e25de2c9778000be406, 0x83bd1c42c1ce85ae435426f14001efc0f0241c165bb077e7d09ec12f15e28000120e0b2dd83bf27a4efc53bdf0a00015393d70048113a6778fd3c678e816b24bbf5981fe179d93d20af520ef8f77eef000175492e57c7800, 0x70cef1c9eb8f0dae60ac0e2efd1deb9947e8f9fc5f860000a9c9f8a82b03a0b977e8ef5e05194f0cfd0767860000a9c9f8af181aa0b414f1de18830ec7e9e280040bf1accc75bf4f1c00164f42817e35998eb7e9e300078a, 0xf20001dabdf20cfd0760eb82fe38006b8f1a4f40978c38c5e9e0bb3278ec5d578b3ecf7e0b106610fd3c6000f1a4f4093acf144f1d8f8b7bef94831503b4fd1e68ebf18000ed9513eef3bc580076aeb8a8f8a0000620282a, 0x1d903fc300080a0a9c9b86031ae1de785f0de3164977f22fd18430782cef0007907844f0833ad83a653c880027a415e0c1d20de40006b8025e349ef8c771e41db3db1ce405fa78c001e38fb1f781f05a0b97a1d6f61fa195, 0x80a0a9c9b86f0cf089e48581ef7e0e885329071d6842320e14fbbf349877a0178c001e19de3dc80a0a9c9b86e644f7c840e83bae43548532afb1d705e32709bc300077901415386f0cf0b990eb81de18003bc80a0a9c3485, 0x31ce821be172476926c03f26002073b4f18ef20282a7260620338375ef84219c82a1e0c113d60d5e48003bc7b901415393030656033837c217bc1c0af22001de3dc80a0a9c9b86f1808b9b04283be4242bc2f18001de3dc, 0x31adf9b334329d1dd79c732aeb480f913b4f375c86a84dadc000187c2f99f424ae82fde011f73bafcfc8800769e31de3dc80a0a9c9b8603103bc8f9238fe4dd36a37121abaf4033b4ec35beb9d6e000bb6b77ac7235b800, 0xd6e4f3c8f3a80da8ce3976755adc0078c76901415386d6e4f3c8c0e779215ee0187c276bc1c03826935848ec8030a199791000ef1ee405054e4c0c736329d1dd69c780cf86051dad72f37c8800769e31de3dc80a0a9c9b86, 0x7ec769dc9f684ecce14beb3e9e4c0002274c10fc900008c1081178c000ef1ee405054e4dc3018f19adf9913d017039ef0ebf23ce9254062ece98cabac0d500cc99da7eaee0f16b7000f8609f83f22003c6405054e4dc3018, 0x66709fca80080a0a9c36be025adfc63bc7b8060383e177fe4fca00080badfc63bc7b80a9c9b86031ad9f0f92f27b2ba63bfd4603c21f94f0905206ebed7664dd76be000404c837ff280009e93b20906a06bdd1d504fa3eb9, 0x727cdb5f022031adbb27817c2fde14f5e7d6768f9b95efa720a83d6efa0020d901666f020e80be74ef75f000778f720282a726e180c6b7f19af809794e6de55e0bbf90be3e0e3ac327adc0002227a411c440d7bb070fd866, 0x25df4380467c2effc9f7d001cdb5bc05054e1bc378defa0035bbbc7b90141539370c060113a6e6dafbbe812f29e3d24b95390eb09dbaa32071e058660cef639b000025af1dec0f20219e05f9400101415386778f735bba6, 0xd4671cca976754fdc9e101e8302ded9f780a0039b6b7778f720282a70c061f0ecae6c00365786d94003c33bd20306e0c747f0c0035180bd7dda3a3f8600011ba66caf26eff5180fd79e2614eca001cd9de3dc80a0a9c3018, 0x54e65cd9536fee486777d000011cdb9b001087583b84548b1f1f36000f0c4c6b3d65ab7b60657dee74fc9da3f4ff758000734fbdf8a2b7de003586add5a0009e93b781adc0001880a0a9c3393778f735bf7de6dce925406, 0xf6e05c050304ec6713ce827df61f3a78303fc3f95e65e35c178f2faeb361800d7d00524f95000f6e0593ce827de028ce054e680c3a67061c0aa421836e4b99334e8fd7c3378d76909b61a4a3b5ae5feec3001015cd01b, 0x664ccfca870d6de3d24ba683903dd53952fbcecc83ac7acf54756c30010140c3c0e6434a0ec03495e54006c3f2ae983841b781ccb61800817cebc3c1bf1bccbca800e750140c070f1e924113950cc19e0b17d758f3068f87, 0xf1bccb61800d4fb0c02f3a80a0603878f492089caf96816f6c33c0f90a17ba0f977544edc0bc12fbe6000405031e54aa0d1208f39ca1db2a6fa3cb800202cc999bb1755073ca97d1a2e53cb000702e1ca9f9500006361901, 0x202ccde074620bd180078d20b06e0eb33f30003cb6a7d87cebcc2cb0e1e1e05f59665073ac800d4fb0e0281800bcebcc2cb49e1c3c7b95045e5a05bdb0cf03e0b1063ecf05ee904f2c0035f78d20be60006c300bcebcc6be, 0x1cf5545bac32a721e9f59001b0f53c05031e4b9d4062f25d802baa276339d63ca72439c2106681a214c9f3d7abd18006a780a06361f96eb2e983879880dd1a05bdb836cd082f51780198fb13b19c4f1c93ba2a9b0c00798, 0x785035fac26278347a43aa7585e3cd000749e5a0e78c2fae05ca0d1f320019985e84909983f96001a9c38759668417a3f4e784fd61313c20ca31456b981ef7dfd9f73e8edbac8000e1a9f9ec0e83accc833c227a34875c01, 0x30415c1388f35cefcbc0f516338833cee82f0bc7a49754ff4aa1f376de5c00405e8dd6482b88704cd1d36c3d4e0639dc0f6664182f3f3e82f0bc7f87f2e76cf9f6ff2e001f33e8f2e561d5381277e5c0019420acd3ccf4e, 0x1d6b242100ed82f57ce000f2f017a375974da9f9dc0f66641bcdbc2f064f4697907710079e77a516ff3cd800e8d017acba6e7703c83741667e5f53818f1e92600bf6516339e73aa2a8ed9f49f3f3600202f46eb2e9b61ea7, 0x83900deb13b516eaa00991e8c00353c05031b0fa3759044e980df97f37e73c7a4972afdbceb88f3c3449d904754fd7cc9773f7b05ee842d86001d617d2b0ecfcf00027a3add63d5391e740001b80b03a0e9067844f469790, 0xf1af0925ac927834e00bb3ef5d460b0ecea4015cb081324dffa900081c3449dbc0496b2a00c1d78434fb1c25ea4e58c918f755e5c003091d8ff3b1800d86f7353c050301c35b78f492b2dd33957ec5efcebd5711d8d84f9e, 0xe8d03b61bdcd4f017a913d1d7097bd41d0bce980286af3663c073961a6038003ac7abd10e33c17544f3cd800d86f7202818e9bae1eaf7a001d1b61bdcd4f0140c797ea4b2ba6a50d7101a0dbc0806f54c90e77a9d480041d, 0x7ed004f98ce496e21f4baa8164f7caf8701c000113a6105d18006c37b9a9e02818e8d039ef00e518348ed3e7ea4b2ba6f7a836f01848e7ea2f31ea19101c0020741d7841789e0d3ec6e9802b960d463de63d575471ba9000, 0x82de3564f7d001ceb5b6b874dd8dfd747ef4001656b7843b7e053f2d69ceb53c06494e99e1976130eb39b77dea419759f6cd65ab7b180070db0c073e7e8fd48006c37b9a9e0281801dcf5d373ae7703c2f7467cfe0fc7a49, 0xef5df4382cb49ee99ca975f0fd2c7679b838f04070ea32cf5ba5800e967e9eff9b000e9a07c160bdd1983c24f0e0036fc05727debbef855965edc113d766f04fc0ec82dde80077d6103b1e113d1d6f07a177d00105d848eb, 0x82fe84000eb3f2ed3d00001d87e9daf9f001adbbd40e7bc7e7ce000e74015d36b6ec7d1d84b077e5056031762f2f53bd000e8e21613763001b0dee74b001ad353edfef5d2d6573ad6c943a6ba6d6fd8de4f47e6c03b9b000, 0xbc169fbc291d67e5f5a2b100ee49e05a0003a8fc3b370e11bd2000e6d048739f5763e8c0073681404bcfc0f0bce9802846828efc757a2001cdba5f9cf3f03fd087074de1fa305e7e509124f8f60ee55eb17de6c003cffa0, 0xf2a5e068b94f2a002057477b8f8602818829a9bc23f6664ccced28c7d700baf7a3000338739017e7e8800736815e8bd1f92e8fe902d4141d87e8233890bc10df5a2c3f2e1dfb13bd7adfcbc05a001cda05747f4905023005, 0xe6cf840c40af1204bd2fa6f26effc4800e8f0140c04600a179ef9db807d735e9782faeb7d3000824ef473fa5001cda057470b4f71f0c05031e8c2379500b04bc485e60efde1475e516cc9f5c013b5e240004600a10dc2b7f, 0x80a0639b40a7c2f73d1789044e982f6af825db7d3792710e0999012f35dffbe799d5e002053a60bc08a0976d7e7e49c4382516048ed79a807e98007365eef104c022036e6832f6c814e982f308d5f03fd2f92d5e0002d3dc, 0x180002f6db706f50bcedb000f840c40af25d1def1da7b9017be4850bcccf966dd7f9df00040385093599401ef80035785aefab2bb68000b5cda097a51ce02de06af001cd82d405d5e93d65c14612c1dfdc124961680005a, 0x7bc7e76d800eda168066db90af0b990eb81c0300000ceda16a0ec0fe643b1e16db001017b6bdcf45cd9f0818d5e16a05792e8fe8e073de6123ac341da735df1840ecdb700d26f2c79410cbc97870aebdeb00c0180039380c, 0xd47cec3b85e710e09fba5080ae4cab05a001b7d6505ad5fcb1c997cf01cd80585a000b28be17bf01aeb9b0004a093dfb3fdd85cef960003e63af5cb88d5e003bc9f31d6ed02d000e6d0282d6af019b6fd0f47f240300040e, 0x3f5dfc0022c019cb199906eba76b9b156727db5dd0ea1a2fd7be0003c27d1fef6d000f35caeb9e6c0000d82a0440175c883e7621214f2c000b282d73ad6ce9802eb9e7a2160a8e760eec7a89f580a168006df0b4f69d800b, 0x3c3e25f5f89000fc9ed1f3f12001f973b0310a5fb40e3c093fbabfe7d2773c000000a0a8063b4458f75f43ea085dd915b857ee4f04077c001e4ba3fa001816a0cbda6684160d3b4459df3bfbea1d47e9c3f74ee8002143ea, 0x32c08840bfe516a28ee3fd798f6d84a4b819e64003f2e760620028a3beff9eea4e833cea07f46eebae60bf890000619a6ae800ff8efb337d4fdcf0eae000fc80c780d73e27a32463b8f99f49f3f00001f973b03103dfbf3a, 0x63cc8d25187820038810be9c00334519e69ca7a620e349c3b802abe680038276893c38419f4c003c03f2e77cdbccf9af13cb3577a3000cd0cb38172841c68b88768138383808325efcd0007e5cec15018e6dabbc4885, 0x7e5cec0c1e0459cdbccb87d5c55bc4b8032c345ca6ae001e01f973bf46a3200334f4e06c116b909d05c22f3a833e8c00780f46a32003347e5cec0c79af4e215c0022102ff9459dc79cfddfe3db2afe0525842818f90fc7a7, 0x7e4063573a600bae7c0085e7afda071e049f065993fe7d2773570007e5ab9d36b900a0620028c51477dff3fb7d0f752776d7d4e25999038187d5d8b85085e00003f2e77e03d1eae037cb0116b909d05c22f3a833ab800780, 0xcacd3b6419d57d23be000f41dd20a8e73eaec7ba000f25d1fba73aef9e2603383f0041bba000e74014156a72ec5e5d513c1cfd05e515719ce4fc4800f25dd39d00510bd1c0677c20be01253f7e7c3b3be000d5cfffc0000, 0xee8000066c2e77df09e13b1cf02c80f75832fdfa3822037e25f06aff330a0fc3ba766785c9957f40eb8bef7c00055cfa3d9f4000040b8132c645ebf990008a915bbaf120017bec2762ef4faa2a45602e05bf078ddd44c3ea, 0xf50003c900c0b4cca0c87700ba8c40bb06ffdd8bc9917b1e9c0000cd724ec73bbf84fa8c80877833e8c0000cf25ae4236bd00a5e0be8436fef5c73f99001035faa51ef80000605aee9adbbe792d73d1fd2419669069faed9, 0xb5e9c73c0b203067d1f64e8d0a7ba000019e8c230050efe8c006db018ec5de9f5d4702f9df75853e9c00774db7ad80605af25ae7d23f6ef9e67d1fa784ec20fab857d206d161e0766e4c9efa82ac5e5ecf99000eb5dc956, 0x2a1d7866bbbebc0000605aee9d2df0c057b9e8b9639a789abc0c6ca77a0179d877d79061fbb32ebc33545c287d4eed83f6e7f7b28002f7789e484c3bd0ca02fb676bd56f100000cee83af5c9f9711dd000799ee9b6f5b00c, 0x80bd2df0eafd95cc8693f60b40000605aee9d2df0c057b9e8b9639a789abc0c6caebddafcac0e768cd0ed7362a0ea8bc3ac1d4345faeca000effc9f6b001d2d7bbdce58e69e30980cbdb1f0818d47aaf9d8436fe5e75d3ce, 0x19d2df0eaf7eccd02d73bee4ff7af00001816b6ff7d49eb2f9b17b1d4c275cc1674dcec75000018169fb6c2e76ff60b6c81d4f047500080a0302d13d1d6349fb732efbb0965f3b782ff469eca000e9b61070d840002d774, 0xd940000605a1d5e7fd0fa482cb2c2341900a1df578001d403075eb93f2e21f08000181680901880bb287574b7c2f73d13bdd5e769da388ed7af4bc17d75a3a80000c80a3aba5be1d5e169fb75ed85dda0beaf001014753dc, 0xebce4dfc156328fa7af0001d40302d79f81e419daa2b3c034bd13b9ebc0000605a1d5e7e07fa1d5e1c124ba6f0017b578000181687579f81fe8757ba60bd0676524fd5e0000605a1d5e7e07eaf74c17a0c822036fffc1393, 0x74a34f646ca3901c3c7bac0b4003af00c0b43abcfbe1d5eff79b7a1ee834f646ca2ac1c1c4782000ed4407740000302d0eaf3ef8757bfd7ed03f9610620aed44075e000f8757f5ed5e0000605a1d5e7e07f2c666419daa2b, 0x7afe30bc394ebc00357bf0d94001cd3ef459abc004297d67e9f080075e55ce3b897ae179844291d40000602f596e020a17b60f049eb9770b40000605a0180002d0121d5e87cfc0f7c3abf9b3f67fbb082f75ef0014bc113d, 0x207e7c003ae206341efbf772dce9650e9e7704bcf8002aa5e9d9f99000548c81777b7e54003d784e643c100011e839c038681ce08382f77ec168757302010a5f09fa6108b36575e0caf8bb61dad57ac75605a000f3528c12, 0x72634bd0800ea8031c002f0db067cf8000cc7d9c2f85001039c10700b4031d24137f5e175c05a001039c10707ece19c005aea904d65c14f05e55d68e8f32ecdc0a2c454199f4b92667e7e149571d2ebc2d000f3e5f1dabdf, 0x81afd599a5151906fd23a3720337d38007b0723a487ff48000748d07b064ce340d72410bd180081c014230707ec03007f54760efc8213b81af77c2f8272693fb0f6b031e88001e000a0abcfb80f43d85c4beb20dd8400380, 0xee6000383e97b6769656b1db5cc3567aa0008b1153e96670a5f59f4731ea40015772c785c18050548acfd6a47e8ed8c8398730000683927941987493c700f60e43987a3e9e063f42f49420b3980003a5ec13c701e8cc9c28, 0xb400047a0e700e1a070460e0bddfb3dd766f8bd03e4d94197b67aa102409c2be20007d4a93d7f56001c17a211e839c038681c014230705eefdbc17a97baecdf1332327e81c4be4d94197b67aa2a4eb4740e97990a5ec773, 0x18e19c077381fe1fa305e7e509124b0779bd0de617de86001d379bec9dcc000670cd0a075000728e046a06d001039c10700b40a82206d00b04c3b85a000e0a073f60b41dc02fa270ce03b9f541d5eadf122c7d2ee5f0903, 0xee7eabd60007b271deb822036e09d32f770c23cab898d94197b67aa60fd50cabdf853e48be33477dd5f63eab7c1ac7567aa00006dc3157ef9e1defc292f8cd1df4191ffea80005ef026560b419597e1c0007004406dd36b6, 0x7ec16a0707af43d53c105e853cec33fac0e104d27acb80afe60a795198dfddf8e8f58001fb02274c06c2f7a185219e13bd738c64036881f59eb0003a60443a9eb9c77b3d920e7420850320a80cf59eb000022036e19e6f43, 0x1a8f61df98fd57e880000c00a0a9c33083f509debb89206399debbe2efe88003f60b50383d7a1ea9e0bd63a600be883804670deb7d4bdd766f88c98d42a4f30330e86ffe080075482705127f950ccfe5bf8cc1d0effd6800, 0xf368b3a1c27825d79eebb3086409c285a001e09fb05a81c1ebd080c70deadd30050e011bd14143f0c1fc23dd767cdc81385e6e002073a60e0bdc02846f04fd82d07af42031c37ab11e839f16af458554fc0657c2f33b67a2, 0x81ce98028460e0fdbaf7540b41e8bd956827ea5eebb3664411f4f30456e25f5900f040002d40e0f4031c3380e6e5edf085e74dcc08038371255faf00070ce00ab7370010383d3f60b5e87c100c70deaf9b85e852f879db08, 0xb400038022037d0fcd9752f6f2606249328fd9e48000e0e01c9bd5ed65d7cd800704e546976b001039fb75eea81e9d30050e011bb0c05030e1bc124f01fdafb080001803c073b0f04002073a60e01e9fb782727d87b0800, 0xf545ecab3be7103ffb0800328e083d75e000f341101bf42e999a10570c1ebaf3947023503d00074c088753d738e641ecc0bec810a0e75e000718aabd77d419cabbd90f4001fb40e0f416baf7610bd0a79dbc982693cbdb93, 0x1fe5ede4bbef5a00183c15f2503def9faf58001c03d5019ea400105e8fd21c13d5329e880005ae8fd8527fa201834807b88760780ed018ec2003a3822036e19df1e01fee23d10000b5d1c1101b74c17a02b93ebdd5006773, 0xe7703fd7800328415c07b000016bb0bcd31dd1c1101b74c17b9b80ff3c4eddef9281fcefd17adf5e003a3822037ea5d305e390f5bd6fae81903cbd86782af50bbfad001d93b3bf7f5c003a3ba60bc0880d80ce6ee19c47ac, 0xf53eb7af7610000880dbcd704f5fd087a2ef033b08000b5d1c1101b74c17bb0f3a81fcefa1bc9f36f37af7547920002d74704406fb0bcdf5e031c07372f6e21df0ffec20002d76179a63ba3822036e982f7af711ec3d6fae, 0xe8ee981105e036f27af00c70dd87b21fa7be16800022036031c37ac82f0a3c94153eaf8dedbb145820481387ec2001e485ae8e0880dba60bdd860bf3af5dd79c0105f45d97af00079216ba3822036e982f73b0cf057b098e, 0xef7dec00194668e01c9ec8ecc414f0bbbf58003a3822036e982f05a018c25c33803f2ed07fbc981f0a39d10777dd7bb0800f32e05d302281efdfc97882f8f8dec3ae2a4198683caebc0001101b018e1bb21fa7bef240005a, 0x79c55dc981b09c08bc2000669e11e59932aef4bd980070a06dc0177f51ec800412f5ee1c35066045ec4000ed1d0f03d7800814ed1ef0ffe8e089d301b0bce03bd8ed77fd7964867825eb40001b8150516497a824f59e6067, 0x81fcebd77ad70c417d1765eca003a3ba60bdd8607fae6690a39d3f704406c2d7ac72ae087f8edf42415d83beebde10f9fad001eb5167b1594b25eebb37c83b515bc2f64408743f349634067f84f08003d9bf4613e10fd417]
private def sub_c_0_2 : List Nat := [0x38ded0003df81e784fd3f4f66003a382274dd9433f64e77d842d7a2819ecbd6fad000033b5bf4f64003a382274dd9433f64e77d840d85a80ae1bb5fa2f5b033d880001803cc73d5f3af53c6977f5a003b0f4704406dd305e, 0x322001f2a2b7c6f79c4022f6c109eebb320fed8003e5456f8def38804406dc393d20ee01ee957593ed4e41948187ea0bbd81dbed800022036e209eb807bc41df2ba672a351fab941dbed0e3417e9ef5fda8002763a1c03d7, 0x36e99efc0f4567eb9d8677f3b1ced3b876c351fa8edf69055ca042f680001101b7e9033dbfb372a6479b991000fd3dbfb7000783d740cea9eccc8fb7000e981140f0cef7d15c1d769ed9f19df497009f9bca20e204c8b81, 0x1a9ed0003b31a83b7dc7b9000f75f23cc82c7e9fa3cb327ee0001067844f7c8387085e400022c04406d9a3ddf68559c0393f30417a70427eae1c68fb70008b1d3395f68179f41da7e5cecf9c17f68001ca9e07048b1ee822, 0x77cefd65f65000f7e07c1ce76b2d28c13804924f0bf9ec2003a3822036e982f761ecbd91effb1457eb5c0191669ed0ca41c7c7ed821155f6ae04c880004406d167b781d077a341bf20e00ab38272bed0f0193f72109c3b94, 0xe8e0880dba60bdecbd6fae31d03fd4f3b31c000c8f4704406dd305e0b4e19c0765f5ac25e49f981f0a1c473a20e3fddf3bf597d9400754818e54bdfad001d1c1101b700e18c8ba60bc1699a19472ae0bbe0ff6123b7b0f3a, 0x70493c76bf977fb1fb2800748ec80674b826e90004050300bd27b860186443878f72af54bdba400003007acb828efc7693b748ef4bd97775a6440005ae8ee982f76501803cc77a220bcedc440f3e7ce9d818e001d9406191, 0x3e7d9609ebe000e2082b9c74c089e2781202fddf5be93b68ac0c740000011ce39c00003007822036e982f18e0b503e0ef3b749e8bcdf402ea55bceb88748001cab82493d03a0000ecb04fd100005e645c017b59705184b95, 0xbc6382d73af25ebb5f764760efbc19f3596fadc43bf4563b5edc0d665af8006b904406c72b82711cdc0600fec80001101b700e19d37a2827e13bdebe000e982f00c749ebb5f3a400003007ba631c16b9d764f24ec35f740, 0x45655dd8bdb7b02048115570ee9000022036e91c038674c178c705ad7cf7e07c1d45655f9d867f5be8bb0975e6ef51f4990d7c001d340fe76f7d15c1d72bd8524b327f2fa7b2f6100078200bd3517d9400022036e91c33a6, 0x70ce036d9f90e1a98230050bcfacab9fa7b0718aaebed4c000fcb0979211802b870bcfafbf9fa45703df4902762dfc21ebe00012831bc90001fc2006381418c0018e0b4e981105e036e91c3380d7cc25e49f985103df5f92, 0x7285587686a705e88003bc594c24fd41705ee4cbb97b7afe88000e860ee15fa3cb0cc64dca77f000169d26b931cf79f5acb457051f486aec23b5dc8e820504a0e2caef6003ccb81ec20001784583baf8003a431c16984868, 0xef0810cf7eac2476bf46670086808070701040000664ccdf57b1001a982d3a4d7304fc206a597d8476fb175a548bbbb1f08001ee8e8205049f9a4b19fe8bd8800594f91de22b7baecfdc77ff44fd1e5b3466464df4c27, 0xe88b260dbf47f2201de000459ec4c822b100f81e89da100001de22b2aef6dd8880f32eb8818d07eee58fd73b7e8fe602332100001cb3b17b7e65d71037efcec749907a904a0341c597075f1994458f4ced3e8771d2066404, 0x7e4f98ab9db79d010003a6f69ce9f00007780141538070ce902d06ad4dae4c7413828b2fa22c97bd06dfa3f9e6e20040000d4c169d26b931c17bbf413d7ce01de3bc001a982d3a4d726382f77e826e1bbdf37459e120a2cb, 0xbafba3c17e7702bbdf417be40c4133370adfe129520d23b1c077b001d1c02f3b8147ea12b3410709ba4380727d67bd80000a650c83d7e9e3a1c0b872abd200040e7bd0775c9f90bccce12ebe0008ac113a6e8c06c2f380, 0x20a3b5c038170e557c200000bafba3eb91d6f7e079fa84acd041c267d08b1da1051dae01c09551d6003bdeb900bafba3b331d7095159f97cbdf8006b900bafba3882666e16129036121a1e142620e3adc0b8770055475800, 0x1ce9163ea2af019cb3f9ecdd98003093f3b6fce3e53f48ae07c04e8e1a3b1bf27003acabbe679c76f5f00000bafba3f7bd73029f977e7bf03d159fa1d7094edb3410709bc23b43b5ed1c0393eb23ac00157328f4fda000, 0xd4dd99fa751e88205d99026fee14a977b000639d20800e0f79de005054e182d6b9dbacce0ef66000f835f73a00a0a835380ec7b74c9b327ad06cbb04180d005fc9e0dba0039d0057c1d8d163dd7ebd9999995dbb019fcedd, 0x10ae01f33e82ae8b1cb38380cf8cf0a4d7e4fff5c994320f65e51fad483a5db6a4001ce80282aea48ac3873d81cf78fca2cefce00abb9680c785fcf7e001a8ddb3b8277df8003bc00a0a9c318e748200383de458e002d06a, 0x3c0e5a00a8bf6e0020ebe40bde73d1800d488add30050e00a9c015772ce0cf0f7ee7b039ef41d0d47e79a3f47f2ccc66bb61a1e8df9f9c00055c02ba6457d1c42be67d0555cc4177b01abbf000457ceb5b3a600bdf815747, 0x516dfdc2c052a5edc0005a749ae5de005054e1b5377b819d984007031cf7b6ec1d700657dbb96459e8df21dbf46001de005054e18c73a41001c1ef22c701a982d6b9ef706d652c983af93d195772dedcedf7b000fc9fc85e, 0x802003a2b8970655df60001000302d3a4d7263a0e85e00afb0351067e903069f4472cf54c7bbc000169d26b931da99de0050541a9c33801001c1ef77b819b77b341d836655c1b96f4610bdbb92802fcca97a770a200000d0, 0x639ef08001803c2d3a4d728b1fd3dd766411fa40c802781fd00027be5e0080031cf784000c01e169d26b9778fe609bb07f4b24ed78677bd9c9e4037d8179fd000d4e0339d3ec279006033967f234dfc8002ecf55d51c7, 0x169d26b9100030c707032304c2d0001000300785a749ae4c73de7f50140c78201de44ed401778b25286b877b00dea93c0bc63dc198e000fe80c18e7bc203c11da01803bc8c0501e169d26b977f0535b93d803d3965401, 0x7b47cdc474027be51c0f8c31e0002d18e864e9b9d82201803f5b6c32eb03dd608220c4f7a0b884567cdf318f0001680600f7e502924870d6c201caba6045e3c0dfa9f3bd68c70000e00880df43f36fca12a4979afd8ca080, 0x830ef480bfa000169ed18f4a203165c0c31dcb39dc0feebaf08378c76ae50be978748e09d6c32dc04ee139da3b6e1df4bfc3ecef0007a127bb05c3955748001d300508c6440005a018b2e0618e7edcda1917d74c08b9d98f, 0x1d181101b2f672206195328f61fb4270cdb05c0b942ac351c4403001ad8383a6e7703c1101be6ce09ecf54f42656008000b4638c8f3b31e03165c0ce58f69de3faf25e32196e0d7a768bec1f7b2e4fa9bbc0001680600f, 0x7dbb0d2482281f00041106209007c4be9104003b26b974dcec1101b3e6ec1dc73a45903dc36c30bcf9e008000e0e9b5b73b81e1781101b80300dc0393d5c925feba5d90fb7ba6c37da0009e80c7ecff482bf4f00e9469ba5, 0x20e3b606c1300016a053daf06ef00005a01803cc7082778f6a0d3bf27a413aa3f68647cdc4082000208c700c0e1ad9f680e74dcee07f4631e8ad153e47780002d3e67d27ccc78000b4638062cb81863d28991e76ef0386b6, 0x760f60f98ed76904c006b904406f5bb8070ce9b9dc0fe8c17a0dbdb455ed8f99567d0e0883c14001ae5d373b04406e09bb0e7503e0b7460bc3b5f33888287edf3be445704c004163f6f75d9be42088adc34140007cfc1bb4, 0xe19d901b0540bc11005dbcf42128690d105de80000b40300788281cf79de00e45907df94257f2f820ef59ea0f2c9ef8e2ac655dc1db3b4f4c41000d73005f041381907c006b974dcec1101b826b275bb802f50539d17c, 0x1dae53d4178836000c9bcceffd140005a456549daf40e863a076bade8600025749e8600074b7f08419c02f4000016999c247a08b1d9b870541083538084db80ca993798eb9260e9724e14a96e000012ba56e00000335f6a6, 0x104f4353425dbb0760db800542100288400016a073bc104f43534257bdb760eb33458fc8ab195836f9115be63b476de9c1b000168413d07bc55a073bcd4d0976ec1d666657b2be0837b82123f2e86f98ed73ce8b098350e8, 0xee0039b3a6705cedecfaa019d50ca905852ef00005a458210414323e7004fcba6044f69f473be7406e07b80e6feb4c9b8232a3b5ec3b7000210413867640bc17800105039ef3bc109d93c1bb7db707c420000b4ef1ef40e, 0x761e4e0141a74c17a42800455015e080e81692dee3b2d86049dfc1b0008aa029dd3ed035e64162a67dc74bdf6ff2140d867496e19d3005d46ef40708501c003963bce6dcec3bbd932b03e1497ce98cd360c1a2afaf5f5155, 0x90a92e059f77ef059e70e860e551bf81b0cce180293d20817bac3e784b06c07000836ed0f99da7fb06c00070492e21fe9f3836001151dd80aa2e0dc8549702f6d80e82ced4fb80e00102ded9f6db60000c3dc765b0c82012, 0x81cffa0c6bd208b28bb80e7d28b3d13b3eaa33c8200074dae40288581dcf59972c3bcfa516156766413986bb7b2e0c73104000e9b5c80510b03b9eb32e580391524d766e58826bbe607780000e7c8ecdeea2b3bc06202a8a, 0x208778386b649208bb9bff03703dc073732af64820000b4211dbbf6208781160827b4769fff2c701cdfd5bbc0eef88029de000168f03edea8f2ded1563b41dcc8904834410003f274dae402eae7ffcb1c981810acc8c9f3d, 0x105cecc8b897c8399653be32200214beb3e86480005a7ec410423e13bdd1999f3d832ccbcfacbf57069dbbd738c5dcc93b1e68409d7177000c1d843d982c5f1db800f3f064bdb3200109df49f53bc0002d084104eddfb1e0, 0xb4210413be5965dddfc161da644002cb595069dfc1877a408bb8000b4410420827ec5ddf6f545eef6b9608f700fbd07065d506499999583109df4a2b454548c8bd98065ece46bd77cf61d9be4012dfc2186600a02400084, 0x454f91659de70fe32059930cc648048000b421004f642090c9c43a6e766475b40fe8c63d15a2a7c8b2c41022036e00a90ed325e00c9a49f1f02df9f36755e30679c8728778003b28187d4c980032af60be99372bdf0c9000, 0xdbdb7c02c17105cec420000b509441000012148178000b42084202f012fca052490e0201ca822f1e06fd4f37390e21eb3091db095c0866848f50c8009000168420822080261976474c089c473b036e00c8eb681fd18c7a2b, 0x20af8400009d72e9b9df3a82d03cc99de20a419e1193000024067b2818fd127751798658ef000d72e9b9d022037cefb238631e644c980083e7e4c880004406dc0386f6cf94aa9577b063c0040c10406c116b91084100002a, 0x7d7b7f9dc0382fcea0f8000b506601800612204c9be9d4cfac0005a7c4fa4004257a0031f10000b5028c98000b5d935cba6045cec0d9937c304ddfac9831d6207bf785094040c05727d8440800ec8ef9d800c3e7e0e063b4, 0xe8d03f9dbdf3f48ae0e8220370959a41c84cf59c43e320a109c0784e90f5800425668fc9163e83b6769cafb42a0f55eb0000b5e00c700001216a053f20a463924870100e01caf8f390651eb4256122000002a05fcb082005, 0xb4f5a02000326201f03e9105a99f000001216a053a6e74f820200c20bd69e5be000016804b3484c202053a67c1ce882f4e8080002d3d0101029d33e07adce9f2c0f808f800040ae740880d867848f59c33e2d86f58003a6, 0x7aa651ea8007ac014153a67c52161280c3f5cddf2ebb00102b9d3d67c52161280c3f41a79bbe57ac00041994669ec1c039384dd3a42800815015e83e2eb2f88004177fa92a190007c109e1480074c64c4073a80905e13800, 0x1415193e69d15da3e5f43d20ab9db72dd2400009efdd200073c055cf4ed745001d49f422ce7a0002d3e87d000004885e780002d3e2e6800004f7ae60000406dddc00002d3d5dba001e6c0e814fca196bbef5018bb425, 0xee6e6bbd800ee6fb9f7000d5efb9f7000ee7b2bbd000ee7abfba00003707c11765ecddcc00009107d9800080105d57b28007d6638c9c29dc0fa79874982e7eba53e51d7d4faa8003b5d17a8753000169ed75000016bb074a, 0xd78e4e0d78c5185f5ca78e00063bc4f89000e9b9d822037dffc1b93704f643d195f120000487a0f40002d009f05e0c00780d5dcb0ca393f040002d6aeefe001d373b80901000404101010007737dfdf80022b454fc1f8000, 0xf1de38003da49fab8ed388198349df78e0000242d332664001996c2f1dcefca332000149ed3f7f23e4ced1db329e87643bbf28001ed419f01e4cbd9db76bb23c9800ecf0640617b701e4c00018f01eb3c88000a5b08ca334, 0xf280035a41277a39fcb80080a9400c2caeedcebc473bef239dfbeb9817d1bca00074dddbafeb9768ff4697760007cced3fdebe000113a6f03e4b9d01b328e03afbc4788003c4bbc492ef000022036ccbc73bc726ef00005a, 0x1b7d656b872694005f76e75cefbcbf7d7304ba300b001ce82f418824001656b0d4e02e093c01ce02c006dfd70e4d282ca843e53cbfa5e75d37586b0001b7d654217862600c405734197b6794f2facf596ade9b049de8e7, 0xf4305decf92f025f20cf32669e81f5757458f8de200082ef6a07022f2406fc0c157efe44ed3b47c7e846619477bd9c739f570c39c0040ee6de08113a6037cee0bbfde75e4bc0bda82a76f653c4833eb805b86e6e7d5f180b, 0x37d40f9bbc79af11febf6825ac00005af270480005a0a4fd8003f6d85cedfe852328cd35e380ee506bc978c2fbb65ca05200016805bc4000e9b9dbbc1cf05f9d3bc000169d300be7639de20e7000f6a0702274ce080df3b, 0xf5afa3c99f9000033ca7978188b115acb7c9e6c0005a7cfe5c00793d86fa1167940000259a793000169f37910010a41101b778f35f6f37019de4000220370a602750d607ce07bf7778f3473f92825cddfd7760010a602022, 0x1cb0101101b74dcebc0bf7eede6d2841380ae4faf75e000168bbf9b00100ddf105eec0000490520a0001101b853011d3776e747e60bf643e6645c3797d867e40040474dddb9d40fe8c0880dc29ef27cfc8f9b70ce01161f9, 0xedddb80005a835e9c00009d85b08003bc853e9400193f45ae7d1800f3e7e5c4429808089d3764ebddda07acbf3b05876fa20007e5c442980839faf3e181fe7c004291ca089d30817c23b7cebe1000effac2c9f3a001c4429, 0x725d5c00009eafd5c00009e99d3000750327cecfa005d85cf3d53b4f5803082bf4f700000485a7b5ae79d9f400af95c48851cd069df7425943a5defac001e9fa81daedc63bd8c18f51ea80005aebbea00005a8310600005a, 0xdbeec80000c1a4415fa7bb00064fbf98ef07eabdd000eae014c9eb9e6dee1ecc05ea1e4fb33930efe80cafaa7d4ed0aa86df54000c9eb9e6dee1ecc05ea00ab9e74c72705fd01c72f9ea9ebc03768657abbf7850f8d26866, 0xe6d03a0bbfd74b07bdf72c328e020f000ea1e97dd1da32707d993b4f77d73d0fbcf7beb39c41779deffe00000b5efbdf800833d9d654157c67d7df000013ec3de800eec333de000f77015c375c765cb08275c000031c33b2, 0x853013d1fc5f4bcdbe3000ee7e8fe0193f7cff599412f89ef7e28003f2e23e2000327ae76102fe98ccbe0c12f27f0be1fa7700e536cb320000276ced900016b9cfc3000024ca7c2001ae79dbfdf820002d41ef7c001da00b, 0x7c1d8c357cd000027b1f63000169f97cc001f29077cb001dcde188f01803fe5000ecbf23c9fc900016a137c8001dedf8399ee8e6fbf1f9e78f74217c70e01a833415ef6003e37baf47d40c9f7eef4768ed9f47fbf1c001f9, 0x818e9802f3cf9db5b9ff3f00016b9ff3f00016b6b6d6001dcfb2f93f910a440193f9908e10f3ae61018bb17900bf3bd4bd40cdb80cab7fea7f3c74bb47d9f43e880080ae18697d000105dfba4af9e00002ba6d73f37e7000, 0xfaa003e998ef27f500005a801f4c006c2101cefa58005ee0339fc238441c165fc48184179f800ee6033e8af7d6dcea10ba600ab2b9e40ce96415da22ce7af742173f80df48bc93c6ffcfc007413b67d20dfd2001dcc062ca, 0xe9703d7b870e8df10fcec2845cfdc3380fa3f08caf367b29460efd8001e4fea3f5493f5bebbe50bd0740022b7b6f982f40f83a7eba382208419e0e3f3668fd20624b0bc00004f84fae00124fd53e876de77d6001018ed3e5, 0x76eedc003cd665f6601884fb400201b32327ae7ecfdae7705fdf767e6e033ec800ea064fc1fd93b6ccb5c805713cf066fa7593d09de8e9279efb9bfda00064f5cf50f82ff4029f4e78e27d38e6593d09de8e9fb2003b9c23, 0x2483fe100010926394fc000205bdb3ebf7c0073672af37b2868fbbf780010570de4fe47d7f9bf7400766d721a04106800063924fa3f4bf6fee000e961c201fda66493decbb7fb600017993d73ea9c9c037e871d65bd7, 0x5efcfdc0386847088387c4fb1f73ef17de97eb607f46fbe08bf03f360ef60abf41fc4e05ca18eda6e1352fd1011d91fe808000e136a384000011c238400101207f46fbe7e5c47e2f1905bf100060e7e205f8c7baecff0fe2, 0x79df97f3000fc905dfe97cf43f94003b4705f13f1bfdfc8003bf9e03b4ec3f180070c03007f52760ec000764827ae5d373b04406dc13883e7cddd83b8e747efc6c16592e0800773e7ee19c02f7707d04abed4001f2fb9fca, 0x209fa40c209f9b9d805e79d9ff3f36fb5fa39ef373e834dc4fe70000179e070768f94fa7527d1e71159e13be03f9f79176d00881fe800016b9f73e001ceff1f48769f43f380000a0aba5bb47cbe87a41f4e900020ba50, 0x1b09d37cce9301bf6800327ae7a802ae99d5fbf9da76834bd08ccf58ef9ecc172f9fb0007ced84e98c77e73b6031d9750f39fac00005054e0dcb6c8f9db09d36e0e6de0fe17d9fcf0ca037e9fd400006386e6e7e9f2fe9, 0xfe1fc4007ce7b20141538372db21d373c49bfbcc83d7725d003340dfe00002d3fefde003f5fedd84015d375380cf97f7000f9c015d37c0fd9fb400005054e0dcb6c8f9ce9b9e6c2fd7f0bf63d9fda7d1d873df38ed3ddfeb, 0xe68208f01fa7cbfd80018e80c5f0e3c0c7aec1ffa800e6cf34c9be9105a99f4800f84655ebfcf1d3fd00018efa9e0cf13d71d3fcc003cdf2705dec97632a71cabbea7efdc0f122a7c67880072d75439bf9000fd5fb8c7783, 0x81819ffcffa00107d27fe6ff2003ee765ff00179d84382ffe0007dc31de940df3cea6109da40d7bbe9fe81f87e9033fbacaff000038417fec783fb80031dd14150703c020bf41e0000031c31e03f4f94f00000e1cea0bf3b, 0xe78fa7faf317eb035c924cff0003d298efb9fe20affaff7cc402c057b9cf3a8f3100063bd2ffaff60179e753e63035fa0423eaf8f9880003619e0bfbce75fec00750f4676be0417768f67d0fbc2f9ef0007650ccc1c02bf4, 0x240480005a012f5bff000ecbcee0bbce102c24f0bf4ffa003b9b8670055ffd7fc001fabf5ffa001dcf53fd1011d935b73aff1b53c1f371cced2190cc010003b9eb6e75f3b6a73f701f4610ff12f2015d3176fe4e1bf9ff4, 0x1dcf9df65f27f20c9fcce97ffa023867000491673d7ba769e6fded7df35e13d61d6e1cedfb4014f7fd7867d8dd0dc280a00016a127b400016804c25815ce9e9fb4d8cf7deb000012169e9bcee76201eb3d3001dcde188f, 0x59706a10085750dfb606cbd92190001503b5cd809000ee7f2c042f7327d43b60657dfb28fc9f4f75d7ced808001f2fb9ea7700e180476c0cafc1f7eafd94e64fcb9b2afff03873ce75ff5ee8427b6cce078eae7602a15008, 0x7223a9d69942fae4dca0d100c000a997972e3a8007277b5028fa3bb7681901aee3dc5b4b5aee4dcbb9b73ee8dd3bab758445965ddc841a77ef91ef93c1d841842bb97e8345ca1962a6eb4220000fe101ed40a3e8191f8edc, 0x518eec22380729d6c9e06400016a18044000f64c9c1f727ea9dbc0382e5f01a80001216803006001c9dda06406bb8f716d2d6bb9372ee6dcfba374eea7b502b759f4776111df41927820d9a10677ae3ddcbea834f7c03043, 0xe0331da0ea00020fb2064011aaf9b3d9f4a5d838417106000326a7e7639bfe741106000046abd5864fa86b1024193e2c04e97cefd66a30c8003b9808d5664fa86acd6204bd1ec7e6dfb0667ed76801b5d7db06a547c9877, 0xc9a9dc0083ecbf0be67de1983a8007730c9a9c41f83e6e3a841800ee7d90326a770c023558ea2eadf9da177f38333f53e52ec3a800064011aacbabb41d85dc667ea6fc0039d417e77ff8bb8002ec545f28ec00019363f36, 0xe6cfb406380390eb3f0864765f89ca40481fd1bef9f9739a95839f87e6f740b0ea000ef1e2083000023e23a6e75e7fbb79b0c800004064010003558640c8003b9eac0c820fe6080d690a7b2f931d4ed39eeb2d6619000773, 0xee67e602380727dafe27a1751d7882c163bcee40005a74aea000009e64e5c0006480903fa342904505c40c146fce440006480903fa37c404505a110ea1dadf9c7800817b6c333876fc003e5f73011f1214f89f8c20fc7fa5, 0xb5ae79b0700a414800009018cd1d3022711e0600bc2ee4fb5f8000044191c7c16084e440006480903fa37c404502dc7b917e0b2c33397773f7cc97ad71e003b986480903fa37c6f890a565b97fbefb6067d7772649f8000, 0x840003b9b80726031f840c7e200004b33514fcd4672ce6cfc0ca7b0700344833f17fbae600b887e00002d73b7127d0fbbe67e20000485a519abb96736329ec1c06c801803c68bf00a4ed1e124a7b476ca83ba758561f8000, 0xe8aed3d0995feba8c00773eee721f8c30000021e63d8f910361442038e654c742a81900dee157e830c0326b62edae796c3275833f98b928540021841708df8a18000d72207f14300005f165c171030a800773f90e4df8f51, 0xd47fe362995169017d598ee63d4dc93e302c7740039f036089cf0b474077752898733ab0678b4000011c56ac000011c6399000e6dcc9dd3ba000023a07400000239e73c0036639f73e0014677f0e105f9d24a00afddfe02a, 0xd4baa40039f861aaa1800073f0ab54c30000e461542a001f2c32c2a000e45cdb9f001f29ccb9b00083832ea5d51b636aed7732003ba77a7dce6fbdfc93ba7d1c8800723d8f9e6b981b0a1fac2a08d0821841738dcdbf63d9, 0xd800034f6bad81b1763eba001ca38aec7001cab94f16d8a00394714d8000395f17d7400394713d3e00395f12d3c0034ee9ed3ede34e800f943135a800f95cbf56000168f1754eaaefcfba039da7dc0014528b811aa8007cb, 0x1caf27e4f000d1f91347001caf23646001caf24648001b1f90ec9001c7f906c7001941a26c500193727343ca000395e4ec9c00395e50c9a0032664dc9800325f1ac9a00325f19c9800395e4bc99935a164b001cab94f18, 0xd8bb25a3f1fc9da4f1a37bce998d9c34bd99c8f2a7256a79632ce536b7a4c00364e4db30006c5d92d1f8fe4ec9eda5b2666cc7949a2b38696df1a8668cfda4f2ce53d96d89afe86d2600325b3cd960032f65f6b0d5b3f67e, 0xc9db25a2b3869799334f23ca8daf92b3ccbad3c0064b679a01a733bc6acf00064b69ecf31b33c000d85b4e69cd200364e48e3f919a3b7ad3da7f5d6c0c99a77336746c3c6f3eb51cc0d6341e7cda5b7000658ca4d6f69000, 0x68ace1a5e68e479fb9233cd96d59b1693d0d9a400659ca6d7f49800d8bb272471fc8cd1f34b696c999b31e52696d4791f24cd20034eec5c91c7f23693d92d1f6e34bca8d3f31e526a39a4006c5d92d1f6634f69e00362f1f, 0x18d364e48e3f919a3e9ed3faeb6064cd3b98f29351ca8d2f35361e379f749800d8bb25a3f1fc9d93db4b64ca59a9a2b386979a391e7ee48cf365b566c5a4f4367e001b1764e48e3f919a3e4ec9fa7734e346d2d9333652, 0x6bd9f373000d3bb172471fc8d9a73f6346fba4da7ec968edeb2764fd3da7f5d6c0c99b31b0e55676cff41ee36739b3726886eaddf386e5000d69b6e71dc80033265e6d7b8b366e300192d9b6e200192d9db3b001c6f3eecc, 0xcd2d85b4e7ed23b732db556d200362f1fc9d93db0e62dcdb899fb40cc39f8006c968f99b356556c8d571a669001b1764e48e3f919a3b7ad3da7f5d6c0c99a7734e7ec68df749b4fdcad572ae5b6c3c6f736606acd3c00683, 0x778e9b9dbfd516fedd0bcd789e241101b6fade9f6eb6f1eafc0630782c23dc0737e885f5640c971144b6e6e50004dc98bacdb80002509e13c00362f1fc9d93f2de7067fa0dbb671dc4ce72f693000d3f62e486f5c7f2369d, 0xc969652c80009401328344c9e224453a9dd40032588a114003258891120013e28231df4fc9ee9000128526e8000128546e7000e981109e03625613f89778f139dbcd742ff534273945b96097c27ece0207bfaf25b9400427, 0xe980bdfeba5e260000485a00a27b62e4fdd5ae79dbcdf0496939c8d8cee01c98d174ae05c3996e72561da3a5001b178fe4edd4720df9a38cf19c0064b4b4968006e8dcfba544eebfa9c48006c5e3f93b752594f323f75800, 0x922e45800d8b93f754944b52a604a76e2a0024a48f4ed250003cdf07ba362e4fdd5a75fef134b5c524a48f4edc4c000049292500072b929250006e079be0f62f1fc9dbaa19750f7c868eba018e9c500064b40280400070, 0x454ed1f1f91f7ac6c063083f0e01ffc8b000c98e43ff000559fac0de8411a07415e8e6502124c832e49fd9c7518e59ec3ff4947e9f2b26000dadfa40c594b2525c1c7f6c6d932e3c54c6c0069d3e875e45c889141d244000, 0x711ef601acbf3705b72800e74afd5ce0cc54001ad6c5e3f919b2e866d7921bd6836c98d34eee5dcfc4a45c8b00122f7048b000f377435ad8bc7f23365d0d921b26346e9e0f89f3b5e20176102ae782c78ac88ea1d49f422c, 0xe31e771560c7040039d24484783307ab5c1800207faee300035cba6e76be57eb887047cf157507040035c822037e4fdeb883e67edf4717001ae5d373b5f2bf440e2adcbcd93e77c31de4f8b0007c1d91d373b04406fa81f3, 0x3dcfa7c9fc8faeed0fda0343d1d8350000b40275d9ee000f8034080327f31ba6c5e3f93b7573ae6903f53082f26ccfe47b46001a9837d7c18ed0f71fb4071d835000d73d917eaf974c08b9df16612c19caf83e2f031c10ed, 0xf069dad2dbe4b5aec0064b5aab54006c5c9193f7569ddcfba35cb820d1c4a4a7cc32696b8af3ae69a99eb380726f27060000b50280675984af2400009792e08006e96e9b178fe4edd4e08c98807c1ba0347cd00bce835734, 0x6f583040f7cf26cc59718ebc6927c75e30000259732e00002598b31000df762f1fc9cc25835c0b52977060006b5b178fe466cb921bd6836c98d32764fd3b22c3560c7c0bf56aaf9d769e144da5fa89664580074dcef9b3a1, 0x8a43d85f8dbb384dc0042f1ec3d80004a0b616c0042f30daec0005a85f0bc0004a0ac158003a684fcede239504406dc039301803dd40d17dae23a8150f3d830005e384eef2f1800dd2f82f1afdbc600362f1fc9cf816ab7d, 0xf0709d83081dcb8a89b800b537052d427000e85ca822036e984f35ad8b921bd683c69c7f2764fdd5a7b4fe9d84fe25e273b85cff52d2739182be46e0cf84720d197b8cf04bd6b818aaf702b00cd7655847b88c544dc2daec, 0x600c16e03c9700f592ca8c4f3249828000b5b178fe4ec9fbaa49caa4bc976563d3f83028403d5e74f25e86be70055f633df4bc001ad6866a5b171a374c90deb41f1fc8d93b27e9d74c0884ade372a4dc353e05fab557cf3b, 0xd8bc7f2733fdd5bade2eaef01295882584d572a47bfe6449b6e1b2200016802ee8d8bba982f3bf83baf57393ef0c140005a00b0284073a7c43ad82ea6ec105d8280001216840005815ce9f10eb848fcb7471fc9d0959a426, 0xd0cd4b33364c68dd1bef1fc9d9559fe83dd4978588920fa0144f305644e95f940a10096939f3a7ab235f10eb0c3a9a126317c0cd188426b86c03c2186b80f0a2aa66d90662988610000242d40a1018c79d4857c00000485a, 0xd8b8d1ba64fdd427b9dfc14b523058ba505fd9a0bc32dbd00c3080069fb172437ae3f91b4f69fd3bb9f74061055d982700531dbac346dde770ca0bc03dbc1380000909c1380005a0130bf746c5c9ece73635ad92d1f35365, 0x6739b1ad365d0d9533965d6a522c9b84e0d44dc0069dd8b9238fe466c98d1bd6836cad68356e9dc0f37c1a70d0db9f7406100bb081573c163c5178c88ea1d49f422c454ed1f1f91f7ac6c063083f0e01ff86a001b81e6f83, 0xe57be4cc000e57be0c3000e51be835000d8b93d9ce6c6b5b272471fc8cd1f35365d0d93b2ab3fcccd482706a09c001b4ec5c90deb64f1fc8cd1f49e9d69f9fb3366a6c98d1ba688d3da7f5d6c0c99b3327e4ecaacfdbeee3, 0xc9fba92d273926184588054cc0037437dd8bc7f2733fc9fbab4f69fd3bbade2fccefe63b5cf83e58661c98b11240165289ee76961ecf7891e690e3a6a4db1562bbcf36a978006c5e3f93b75493954974cc00030c660c3000, 0x74a7985b000821aa1d2800c962d85b000188315e18c5001ba9c33b0170318e4c4018c003259c9392003746c5e3f93b7573760a2e063440406805d83220008690f750ea4c140004a09612c0064b4a494800736f07ae762e34, 0xd00179d734d4c20bc9fc8faeed0fdb054071d85c000dd19b1ad666d8b8d1bef1fc9d9559fe83dd5ae79b266f07f05fec0972c017614a95e20a858a6e9272a9295b2096c89f79d318c72c62c4016c2e1e1b8041c55c32c81]
private def sub_c_0_3 : List Nat := [0xe29d49f42f14588a8ec5b2768f8fc8bf5f7ac6d6f8c5001b17757cc326203707cd3ae1a002c76ea5ce9150ebf22314006e8cd8d6b62ec9c91c7f23347cd4d97436666c98d1ba64ecaacff41eea0d46192f0b6326203707cd, 0x18a003746c5c9ece73635accdae79b7834c29c030805d840ab8a2f1b6412c633b03e879e409cb001b1727b394087f6408c6001ba362e4f6739b3336346e9c7f2765567fbaa3a0c5d73cdbc1a614e075c30f5000bb081573c, 0x60abc5f7bb4b641d3de84b4ccec2449d74bc0000282a7dfb0b62e4f408e25f28e678683b529d394092bdfa66001b1727993101b83e686800ac179d3e5e688112f000d8bc7f2764f18a72cc9880dc1f3402f3ae6880d023e5, 0xc69c7f2765567f99b756b9e6de0d30a700c20176102ae782c78a3055e2fbdda5b20e9ef63c1d7ea1d49f422a3b0f8fc8bf5636b7d91000dd19b1ad666d8b8d1bef1fc9d9559fe834bdae79b7834c29c030805d840a858f14, 0xcd8d6b64e48e3f919a3e6a6cba19bd64ecaacff41b64ccdbab4f69f09c2e3748c54bcc88c9880dc1f343400560a27b9d3efe683adf2874075a9915c721041f5e7d8309c00004b1079e0000487d0fa00062ee8d8b93d9ce6c, 0x818751654a07ca784ea0006f5b178fe4e67fa0c5c6e8dcfbab74eeb78a060c721ee58fbccc1d312523e51a5818a003746e7f982e3706e9dd62e0000803261a3e6b0500aed39d734d4c20bc9fd7f902e00069ddcfb1727b39, 0x9d9637469ddcf93d9ce6c6b59a9b2e666c98d1beb7ac9d9559fe83dd41a8c30b8d723145b3cdf069853806100bb08150b1e28c1578bef7696c83a7bd0967512f47809c00002f3c055b08ebf50ea4fa10e1d87c6fd56fbf4, 0x1ae7746c5c9ece73635ad939238fe4668f9a9b2e4ecaacff41b64ccdba835186d3a2d9e69cbf071d130a703ae187a8005d850c81573c5e3d49f45b24128b11504b902ed0fd79c01fcf89e3b60c200362ec9c91c7f23347, 0x3f680e3b04e001ba373ee9dd62d80004edd1a7773ec5c9ece736666e3f91b246c968f9a9b26346fb93b2ab3f6f5bab4f69fd7218774eeb78bdfcc7783e58f3ccc3931622483e80594a27b9da587b323cd226d8ab70f5d861, 0xc9c80d00bb016c003746c5e3f93b751931002e370068f9a0179d734d4c20bc9fc8faeed0fda038ec184006e8ccdb178fe46c91b25a3e6a6c98d1ba64edd5a7427061f9864c400b6dc01a3e6805e75cd353082f27f23ebbb4, 0x164ec0cc1d79122c80072a3b2660000b21682c8006aa73d01d463a08102c9c339a1a434f52bc81302c800005e780ab62e4f673c7f276ea8e875fa83e8ea482640f9c2244c2200c5001b9f750b68e875d123e817000362f1f, 0xcaacff41eead3bb9f7404ee241875cf36e27e0f9daf100bb0b8a82ae782c530a70b6412c593057deed03a7bd17099a3c1d73a8fa32c22a3b0f8fc8bf56367e027000761224eb8b80000179e02ad85b9dbd0b87deed0628c6, 0xe8c184edf4119aeb09d7e1a24b21eec0d3f02c800061f2218400061f26415f4386454184007506fadebcba2b454f95f23e857eb2d6433165d86830800d8b93d9ce6c6b5b272471fc8cd1f35365d0d999b26346e8df5bd64e, 0xd50851830b839a7986281870c76c895b587e9b93b0dcb622e0007b6412314004238530124001c0975d7022ab1700002501c038001c44298080880dba66fade9de3cdf12f11feba8f7ae19c04123905efd6f3af1eafe07edc, 0x597e8601992170001beb7a612c1876bbff3ab2161e0d18c0034eec5c9199b8fe46d92d1f35364c681381101b71101207f460c2e72148b21caf0d076a50cabe57ee4f6739b1d309e6b4d97276ea0d461b4f69fc5508df2881, 0x6b5b272471fc8cd1f353656c98d33369d7102c872afd5f3d7a078b8e8c1849d3e5c5431bac77682cb2430800c968089d00009d0a74eec5c9199b8fe46d92d1f35364c682c97eb881cb0101101b74d03c5c3e118db960b395, 0x6b44dc273a604406e024290c22cb9d792f03d41fb9f3778f3473c12e6efe8270008530101101b81fac059417103d9200b093f66460a413819e41c30b20010a6023a6ef2bf57ce2a164000274298080880dba6d8b93d9ce6c, 0x6719b859000c96cd43080069fb1764e48e3f919a3e4ed3a139a2b38ce59743084e00197b39b500c2001a7ec5d939238fe4668edeb2764fd3da7f5d6c0c99a75b4e93cfd99b356556c8cff1a654d98df5ba6e3d10ce736365, 0xc99c6f8e3616c5c759e71ece59cf36e6e6de4dc0071fe44cdc7380017031872800d45a85bd0c6001caf238b8001a7b4febad819334eec5e3fb272464ec8cd1da784e677c6f8e361e3b9578f3456962cb36e6f6ea13800061, 0x794f535cff21ccc99fbbfd02840c03bddeba01c0005a3a8750003b87ccf9d151d4000128451cb0000102569d18c2a5bcba9d402a063000d8e64b91992001c7f9233d324000270b8693a75a28e56f391b638e7d3da7f5d6c0, 0xc523cc7f80085e3cc7980085e0500a000e4fca8c68140003b1ef19439071dd6381d4e3ff5582a70c23df7957130197a0be5ed9ce8be42174d033b808500ec1dfac0d084931c900700026352eab0cbdb36aed7db0e98e41c7, 0x170deb240e56f391b638e7cba6499d635693979b1357d00d5339b023f2e219e86a30c0309e91e26a417d940c1feafd54acba0e3fc0018e808e9b9d40fe8d0a7b21d47867e5c43e510276d703ce2a201dd61aaaa26ac0a4b6, 0x74c72e14be5103ed911a2b3c3f5fc886614c4e8edbf38e9f50c69d59227540064dc9c970c6800808e9b9d40fe8c7e4c711e7ca8acabf9179c76c9a80031cdebd6a495c8c25ca9c835c70aab91e0010a74eb4526f945b084e, 0x9c2e1bd6481cade7236c71cfa75a2937cba6499d64d3970a59ee84ca2d89a4e5e6af9fdb0e35d00d5319b5d18cbf47fb867004d7c9fbd32ae55e71d5493df3bffd448df5d3d25b14d244ea80080903fa31f97100880de4d, 0x18dcea07f463aaef1e6f897fb05df6ba8f7a9693eac470ce00e41c22f715cec3fb816764fc7e07baecff09d5001059e624c3b200207b073eb059ec3db52aaecc0e14c22534ec00085e534a6800808e9b9d40f3f2e201101b, 0x25961d8000128568ad00008a024290367e5c41d5f3fe89de3cd7fbef6091d50007e5c40220361385c37ac90395bce46d8e39f4eb4526f974c933ac9ae98e5c29808cf7426516c4d272f357cfed871ae806a98cdaee73, 0x8e9dd4b8d166229c5a0927a43de388a00192c8790f0001280210e1128250e000e5713904800c96438870001503185c344e3f923230aa1500000204ad3b937272026862a05c3a96f42a7508a8001caf24a020000258e1e1, 0x263a8845000009b85e393c714e31e188ac9c2cf8fa091162280064dc9c43c59bc81660000271f21ef1dc713d220e2dc50b3166000026e178e4f1e338a718f0c8721c41222b27a2368822c5c6466f22280072bc9488c0004a, 0x3da1949b6a889638499000c96b5898800700033a83b43b4e4fc9993d729693e9dbd90a2dc4bc280e2a39d8b3ed49a1f85de21e003738ad9262cc000893979345400009422444800009b85e393c78ce29c63c3d3a2a045132, 0x327e0f5cf505ee1385c37a1cade723648d8e39f4eb4526f9759ee84ca2d89a4e5e6af9fdb09926758d740354c66d7739e4dcae31bc9fbdf84760f0fa7768e010f9da018229fd20e592a555d90ff82ff4989f4befb29c4856, 0x8b05c228003aacc8c9f83d73d434eb4509c2e1a4937cbd945b0b7ac90395bce46d8e39f2e9926758d5b1357d00d53398ad18c4ca01fd93b4a0d3e3b4f42330e41c20db18b9e1c4f4eeb164f421a8ef5fa8e8264000eab32, 0xce62b59ee84cff8cdaee56cae31a11fe97e9fa39b80f11483b9e9f42a08950fecae821946993c26daa1cb3aa89871cd112d236392a49bd3575165f85634f1b49b000105cc20b9ee264000ea993d72cc89902aecc01601f3b, 0x6bb9349893634f018bb2ca2f90860ab80726c2007eb7ea2eb17d1aabf05b41846d3880002503006000325a9434e000270b86f592072b79c8db1c73e9d68a4df2e9926759349880511dcf038349cbd945b0e356c4d5f40354, 0x3da000229d50e04c8c717700bcf0421c482f0ca0324ae71e85da41be7a710001d508a1c04213231c1385c0e56f391b638e7d3ad149be5d3245dc0288ee7995f28b616f59219d635693979b1357d00d5339b6d67ba133fe33, 0x324ceb1ae806a98cdaee4dcae638991c4818f7006380e6e721da1ed26cc20fd1a780c5da0abffe8271cfc0e6fe4f75d611025eaee7b12f0000a9c008e0e0ceb26c1786469e0317619855ce3bace83fc88d11025f13e7b030, 0x9c395b10b86f391b638e7cbad272f357d00deb2433d2ee0179e02a25fef7e11d83c2ed1c073dd8687d1620db1c4bc000453aa1c0bb805055cf0270b86f4395bce46c91b1c73e9d68a4df2eb3dd09945b1349cbcd5f3fb61, 0x4ceb617d0b49437e026a3eb687b40064b45e710000706f5ae4347cd00bceb9a6a6105e4cec1e1f91f5dda1fb41a88ac712f0007542287025fae7e6805e75cd0996a61041140005a013214990003aa1143869d68a4df28b61, 0x82fcefe67c85069f059a5a3887b4471ee94299ef2209029188f6800d8e39cc93cd94299dc9a0938619de93d738c824006c71ce649c9ca138699de95de38c95dc9209000a3135dde3dc0020bf3be6908f268eb957ed3a528c, 0xb5740e180000ad15a4b54ce6ceb26b7a5069f0f740572728533de4029188e1b8372c968668be926f0c45a09f6f141c913c2a4e145f00085e3f9048003c2763b379325ef3438345692d53398adc9adeb426c71ce6485473a, 0x30de4fb31d83c27b40288e17cf17bffd472699e50a764d127ce1a0d14c6090e46b1946dc530000d4618c10b818c3974f69f8d66be961ac6fee48650cf87d0e07991678e328001bd3574b10e00085e608c100009426506800, 0xd2000c73cd0e12ac1573c7ebd15da7a1feb05df2ff780afd0fd0be000114270b8d3ad15a4937cbc395bce466f5923638e7cbacf728b616c4d5f401d525ef34c933ac6ad53398add099ff19b6acc6dc32bb6d6bb9586306a, 0xd3ad14270b86924df2f6516c2deb240e56f391b638e7cba6499d6356c4d5f40354ce675456b3dd099ff19b6acc6dc06307025ef345318e5069f05f28c0d3015fa08e00bcea0b8ebe942980028c4cefd25082a00bce834c17, 0xc9ba10633703aa2b4228a6327d435cf3617ddfd4028c50676a5582ae98ed0697a1199eb1df3d982e5f022800327cdb5c8adf70f67ab805151ea8c74037e8a0d3e6df9562cdc9a5a4b671cbe3f7724f5e0bb07f0e2f800045, 0xe76f660b8a6f5500dfa6df2f8e4c53000327ae402f3b82fd41bd77f500a31359da94ced04b0d2f42330be3be14c000270b81cade7236c71cedeb2469d68a4df2eb3dca2d89a4e5e6af9fdb09926758d740354c66dab31e73, 0x3c0000978be22c754001167b3a8c8b000519dfc387f600a7801573ce8afd5da7f5f42458002806f5e4cec1e13dc2f80037a327ae7f6005e76f64533b7500a3135a4f94d00c38f933b07b8530000121c438800327ae7f6005, 0x9b6d8f6ae109a0002d6253da0000486e0dc001ca5de38c95dc91e0001014380ad31cfd1419e00d20179d74a1d61a4003f480a780fd18e0e00ab9e08ee8ae4c34be5feafd43480031c1c20bf3a4940141508e7261a7fabfc, 0x1681c056e84cff8cdaee570d461b4f69f5069f3a2ca1768fbd339cd17a416ef45011e300e792d9cb13c3a03a41b1f85980072701438345ce62b7638e7cba648028a8e7505c75f3be95f33da42b5069f0338b33c099e5086e, 0x4ec9a24f9c341a6090e46b35e6df5d94ca58328a49ac7ae19a068428425a0b256709a000270b81cade7236c71cfa75a2937cba649bd349c90cf728b62cbcd5f2b3616758d74035418c298979d5ce61a7c9f663b07842688e, 0x1d9be13930d20034eb4509c2e1a4937cbd945b0b7ac90395bce46d8e39f2e9926758d5b1357d00d53398ad67b9ff19b6acc7a11aee56cae31835186d3da7c5307025e7545a4050d3e4fb31d83c2e4c2688e167f5133ca1, 0xc8db1c73e5d324ceb1ab626afa01aa6735062b59ee84cff8cdaee5718ce4f9b9c835c709f7c620282985988e0dce52eba67166000478b40d461b4f69f94299ce68bca75118e78bf25b3962783a41b1f859800e4fca8a78a6, 0x6f59219e8c609a2cd4028c4d62f8607e3194e03d080c769d50268006f4720d71c2a743280002a12d2986000009a1a5fa0b30540bc346df00a5de018b300013434bf4019a74c727c68a1385c34926f97b28b616f592072b79, 0x41da960275e81fd1b638e7cba6499d635ce6c09c4022037935d31cbc66205f2fb65c0c27eb85e27485808db68e69193b0994b72440880009595f288991320034eb4526f945b084e1cad885c379c8db1c73e5d693979abe80, 0xd00d5319b5dce79372b84d74c08a024293f2ef0e581b710e73b22fd605e8baf7a17863fe07a0e70dd1b52935f267605f19579d07533811588afd24f7cbe491970309fae5352ddb60cd8c13b056922044001f97390a7b23c3, 0xd6cb104784d7fa9f52d7e27031c08d0919269dd340c99294de80a0d37a6bcb148e97030426800852bf48f04d001ef4bdc0308a0002284e170de872b79c8d923638e7d3ad149be5d67ba1328b62693979abe7f6c26499d635, 0x789e7d7e8ff26ae1826800022e54270b8385a75a2937ca2d8472b626f391b638e7cbad272f357d006b8e41f97100880dfbd853e0dbd648324ceb26ba6396e860233dcff8d5aa6336d598f39e5718da7b4f97bf5a115ee00c, 0x3426a9eec6e5686f6fad455cc2640002fecc2120605e000044114043f2e540db8809ae002f3a809a0007ffa20bc000fcb8804406c08b95f7b0a74eb4526f945b084e1cad885c379c8db1c73e5d693979abe806f59219e84d, 0x31e580f023b81e6e9d68a1385c34926f97b28b616f592072b79c8db1c73e5d324ceb1ab626afa01aa67309a2b59ee84cff8cdaee4dcaeea3de93de764c79f40cfb201761136279d379e08e34eb29d8baa759d460a9f6, 0xc90395bce46d8e39f2e9926758d5b1357d00d5339e4d67bcef613b4167d43ecbfa3e8540ec1e121ee25cb13c20cea9ef9791660004c811dc1cef613b409a0179e00c79603de6f83e7bf48a86c8278e59e03aa2f3d649b0b3, 0xd3ad14270b86924df2f6516c2deb240e56f391b638e7cba6499d6356c4d5f40354ce79359e899166ff45f070864264006e079be0dbd332fb2760f090f17c0004c80c01e047703cdf061374eb4509c2e1a4937cbd945b0b7a, 0xcff8cdaee4dcaee1b9b88ffb21c2191777684c49b00534f018bb73c11c71cab97ce83030737f2610eb088bff234bd2285f525aab27b08e000047703cdf061340605e133f0a067d92f7ae21917726c26400011dc0f37c184d, 0xca2d84270e56c42e1bce46d8e39f2eb49cbcd5f4037ac90cf4631c835c7084702a12d1c047000022f37e11c8133b83c1e9d68a1385c34926f97b28b616f592072b79c8db1c73e5d324ceb1ab626afa01aa67309a2b59ee84, 0xd819334eb616cfc6f3e0840018f34171f67a1340004e170395bce46d8e39dbd648d3ad15a4937ca39772f3616c4cf5abe8009a0475c92f3260440004d022f344c88e7000a817f661080160197702200008bcd09ba75a2937, 0x132000270b86f5a1008e9ed3faeb6064cd3b9572db616c1c6f3e896000044270b81cade7236c71cedeb2469ed3faeb6064cd3a1359ee52cc0d604208eca6d2b36362e379f0268006d6d6f366596942380004e171a7b4feba, 0x68d9c338e74ceadc408800ccd9a9aa6336d4daf3fe6c6aed19a565dce6d384700009c2e1bd04dd0804472b79c8db1c73884cd4265b588ecd99c1a5377cb221000084022138728b8d3da7f5d6c0c99a7729b4acd8d8b8de7c, 0x10800008ea0d44de45c6c5c9ed0364e4868fc7dab350cc6139b267f108003196416ca1380033f68993da033867398426800d3da7f5d6c0c99a74270b81cade9bce46d8e39c0884dd082584208e6c2d9f8de7dc67945b0354, 0xcd021000011405a83513791701344266467fa1762ec9c90d1f4f69fd75b032636c6bc239acf1bcfb945ab061cc02100033f68993da00b2cc3b899ce6e11c00008ea0d44de45c6c5c9ed0364e4868e213293646cb8d33fb53, 0xe98cc9e6bd94e4965dbc8d5182740004a13a26400011d41a89bc884d062e362e4f405a7b4febad819334e86167197b29f1b677b2db1685d00d784b000023a8351379171b1764e4868f93d0169d67ed0042655d00185b1365, 0x6a598db2634ce8dddace88e3fba875c8de94a31448820bc2c9e787d12772e512690bc0012ca729182c800084023a17506a26f3a0c4b6556bc2e362e4fca6ce730ecbcf8267246c968f9834eb62cced4b31b64dd480a0b870, 0x6c599da96636c98d33a377dd5cecc9f340bdcf058f45918f953c2893f4209e78b3b92178000096542cc0009de77cd008a024b225b2a884d0ba8351379d06d785c6c5c9f94d9ce61d979f13974b13392364b47cc1a75b1667, 0x1147d1073897ca1946993c16c84ca86a872ceaa391c138e7c85355d17c0004ef4b0bc01415749ea6f97a41f4760178000114049644b655109a17506a26f3a0daf0b8d8b93f29b39cc3b2f3e27213bd2c4ce48d92d1f3069d, 0x42654107389d951c8328d327829b543967547c8e0d5d180003a5f3b00a0abf4811d41a89bc8b8d8b92364b4712d98327884d0ba0f2ab5eca6ce730e9dd979f1b16676a598db2634ce82c57f423132dcb7540570ce69d800f, 0x17c301da7bd18df642f00000a0a8387e97e9fa063000023a8351379171b17246c968e25b3064f109a1741e556bd94d9ce61d3bb2f3e362cced4b31b64c699d39d805163cf0152fe132dcb750b6459cdcab3e801e229c99f4, 0x3f4e020ab8939071cbe2a81cceb3f911c2674184e800e9625808ea0d44de45c6c5c9e21342e83caad7b29b39cc3b2724347cc0fd2067515945f20abe30ccb8cee608724598e0d5613a0004ef4b0bd08de6ee0e76014157e9, 0xf3402f3c055d2c2f09d459cddf400c3e8301c4bea8424196540c13a001e6e9d023a897f005e780aba585ed40de442683d0addc5c6c5c9e25b2ab5eca6ce730ecbcf8d67446c9c90d1f303b4f7bf66032c02ec27406308, 0xe9a5f0604157546b5719c1aac274003ac703a9c1538618000008ea0d44de45c6c5c91b25a3896cc193c42685d07955af6536739874eecbcf8d8b33b52cc6d931a6741620a84cb72dd42d9099508e4ea8531f238271eae8be, 0x3486568aff535e7229309d001a7408ea25fc0141574b0bda81bc884d07a15bb8b8d8b93c4b6556bd94d9ce61d979f1ace88d93921a3e6079a27602b86734ec00600f1147d1073890ca34c9e3a572c2f9da7bd72e4f7ecaca, 0x171b17246c968e25b3064f109a1741e556bd94d9ce61d3bb2f3e362cced4b31b64c699d0028b1e780aba585e132dc9bbeea405a7b4f93113a9c92cf53164ed1f7a7851232c667a17eaf0d0706574beefd64534950186e402, 0xbc2779df3a3262740005e10804742ea0d44de741896caad785c6c5c9f94d9ce61d979f04ce48d92d1f3069d6c599da96636c98d33a6ea4040141573c162274c9ee0e6092a0317616420bd4a8932b0084e800023a8351379, 0xd0ba8351379d06d785c6c5c9f94d9ce61d979f13909d13392364b47cc1a75b16676a598db2634ce8ddf7548d518a25c98b22f8289ecc6719400362eea17d23546069f542f800793f4fd98237ec769ef45f0000942a454800, 0xea00475169d15221342ea06f3a0c4b6556bc2e362e4fca6ce730ecbcf8267246c968f981b16676a598db2634ce8dcb752024e4964ed0be807b78650b1e982c9da0cb199eee2a453f1049c650000bdb7808a024b225b2a884, 0xfb476fe1389d903940009d0bc047506a26f221341e856ee2e362e4f12d955af65367398765e7c6b3a2364e4868f9839d193194f35feb32f7df6bc9f66f7a1a7d3f37516031fd76a7f6b05543f07eac01716081940002f73a, 0x32a693fa9c837f4982f000194014156c213a17842011d0ba8351379d0625b2ab5e171b1727e5367398765e7c13392364b47cc1a75b16676a598db2202ea0395392593b42f9da403f43f40be7bf72c2f80075000a0a9e6bfd, 0x30ddf62a0345887abf89d00021008e85d41a89bce8312d955af0b8d8b93f29b39cc3b2f3e099c91b25a3e60d3ad8b33b52cc6d931a6746efba90105e13a32802ec2055cf0588be49501a193f74b3d4c593b44f0a27d0bf5, 0x79a047506a26f22e1013cf109a0f42896d8bb2724347cc193f2ab5eca6ce730e9dd979f1b16676a59d1b971f768fbfdd8c311f14d072090cae94725fa54d82171bd7c446405f000023a8351379109a0cc70b3170809e7f93, 0xe07885f73b0bc00008e850bc2774efccd44060c77d4f07dffd57667261c0f12fed40de45c6c5c9e4c7246c968e25b30084d07955af65367398765e7c6c599da96636c98d33a3cd512265b90051632a3a41a75802f85f000, 0x4896cc25adb93a73e3e9e6195aa065000e577ec65000823aa05f000023a8351379109a0f42b77171b150105ed72e0834193f9a0179d734d4c20bc9bcf167f23ebbb43f680d0f57f0bc0002f018f99dfcc77d4f07d9bd5393, 0xcc0e9811095853b2f3e359cae1a8c304b3cd1f47f800f4471008ea0d44de45c6c5c9e9684b084d0ba0f2ab5eca6ce730ecbcf8d672ba523f2e7214f6478683b528655e08096aec9c90d1f303a60442560269d6c41a8c3270, 0x67398765e7c5e0e2364e4868f981d302212ba7454b766c599da96636b395f4f69f4a4968654a739e2fc7fdb34da304e85b588e388f609a890328001f973825808ea0d44de45c6c5c9e21342e83caad7b29b39cc3b2724347, 0x109a1741e556bd94d9ce61d3bb2f3e362cced4b3a6ea405cf48e11e0004711291c00084d0091c238000568998e44700000930043c004043f3d79ce429ec8f0d0706517da9442011d0ba8351379d0625b2ab5e171b1727e53, 0xe7469d62805bd0250989367b31c8d21c714d1a49b800c9678c9b000009b34020001322b5418b216400393ece26a0009793525e00393ed026a00393ecf25e000026d124e003b379312c047506a26f22e362ec9c90d1f3064f, 0x6eed67446ea405a7b4ff93eccf3c8f3ef76849fde90525ef35c338011e4d45920e009f33bffd40ca35144ba595030ce84532368249c0e48a24ddf422a2abe45f186d758cccc809472493020c1c12800362f1fc9fbabd03e5, 0x79bb8219177262bf981805055cf09b8c6e7a4704a000023a8351379171b1727e9d34eb0162dfa26e00038084023a17506a26f3a0c4b6556bc2e362e4fca6ce730ecbcf826764e4868f9834eb62cced4b3a0adcc6d931a372, 0x66402c0005a01602c0000be6d039ed11c76907b9d9f400ae25f282a10a39a0d7b0832b2ba13bd1d202c00096023a8351379171b1764e4868f98327884d0ba0f2ab5eca6ce730e9dd979f1b16676a59d3752020e0250c70b2, 0xc90d1f3064f109a1741e556bd94d9ce61d3bb2f3e362cced4b3a6ea404250c980b165dfcc7783f5402c0009432625808ea0d44de45c6c5d93921a3e60c9e21342e83caad7b29b39cc3a7765e7c6c599da9674dd4809e680b, 0x32af3a0ea8c5132a93ea7f48c250003a60d00475169d1530a6026a06f22e362e4fdd4ef3c4bfd4fa9694249310a000250ae0d000005eb97041a0c9fcd00bceb9a6a6105e4c8f7c8769f5c0580012c047506a26f22e362ec9, 0x50929d30a7093b6cc258b20009c92ca83b462b80000b808e9b9d40fe8c7e5c4022036047506a26f22e362e4f109a1741896caad7b29b39d3b98765e7c6c599c340a985392364b47cc0d4b31b64c699d1b97bd20ae55c3380, 0x470a96110c5000e9b9d1f97390a6d1a523896c425c9d93c73c15c7dbe6315620c50001281582b00025808ea0d44de45c6c5c9e21342e83caad7b29b39cc3b2724347cc002dd302212ba7454c29809b2f3e359caed8b33a68, 0xd44de741b5e171b1727e5367398765e7cd93921a3e60d3ad8b33b52ce802e14b025aabc04a18e15c7e5ce76478683b52ba6e740884a86815398db266bc68dddace88cafbab4f69f18a3053823b3a129e499cf17e7126bdf3, 0x12a06f4eecbcf8d8b338681530a5a96746b395f75202d3da7fb23025aabc1e1a0ed4a250c70ae164315c379722431860a70476742499c439333c4a0003f2e7214da34a56c4259e793b1f4e78c600004501096caa21342ea0, 0xb52298f81f110a02c0005ab2421400011d41a89bc8b8d8b93c42685d0625b2ab5eca6ce74ee61d979f1b1667016217d1094016000059f9738e204b011d41a89bc8b8d8b93c42685d07955af65367398764e4868f981d3022, 0xcc6d931a6746efc7df9dcb21e02d7c306103058ba9de2faeaea31bf01600008ea0d44de45c6c5c9e21342e8312d955af653673a7730ecbcf8d8b33ba68087e7af40fdd42a64987ee8d0a5012d573802f64e4868f981a9518, 0xc699d1bbb59d1129ce7c860169a5353fc60c3b6d49d43e002c00011d41a89bc8b8d8b93c42685d0625b2ab5eca6ce74ee61d979f1b166774d010fcf5e81fba854c930fce201101bf7bd1a14a025abe8bb2648d92d1f30352, 0x169f530a70b476cd8304b85b274f31cf8fa02c001f97100880dc29e6def5ce76478683b52c04ebd03fa3011404b544b6a0d44de45c6c5c9e21342e83caad7b29b39cc3b2724347cc0e984ae9d153b2f3e362cced4b31b64, 0x808d672bb6219402d344a74fa9853849db6612c058003f2e7214f6478683b52884023a17506a26f3a0c4b6556bc2e362e4fca6ce730ecbcf8bc1012d5d93921a3e6074c0884ac04d3ad8b33b52cc6d931a6746b395c35186, 0xd93921a3e6074c0884aecbcf8d672b86a30c12cf30da1ff358a42342bf1644a0005ef08d248850007e5ce429ec8f0d076a510804742ea0d44de741896caad785c6c5c9f94d9ce61d979f1786c9c90d1f303a60442574e8a9, 0x6f3a0c4b6556bc2e362e4fca6ce730ecbcf8bc364e4868f981d302212a06f4e8a96eed6744362b676b93eae294afcd458ae001010fcf5e7390a7b23c341c1945f7a212c047506a26f22e362e4f109a1741e556bd94d9ce61, 0xd0625b2ab5e171b1727e5367398765e7c5e08096afa271192364b47cc1a75b16676a598db2634ce8d672b86a30c02d3925949221440b06b469a0659981362505723439a2f26b00b001010fcf5e81fd1a14884023a17506a2, 0x160001101b023a8b4eba61527e602096d40de45c6c5c9e21342e83caad7b29b39cc3b2724347cc1d7a0780befff51233934fc253bc00b000e9811095036a29354a5128000fcb9c853d91e1a0ed4bd7842011d0ba8351379, 0xcc193c42685d07955af6536739874eecbcf8d8b33b52cc6d91bbeea404e98114048527e45481b12ae2005bbc789e25e6ba17faea3dec124fa969c338011fce9f697594e720d1fe217f15e33b818a426899c518ca498db3aa, 0x20ae55c3380779e896af5e81fd18cabce83a26924a461289f8058008087e614b8804406fdeb95779d7a07f4673841447a0e0ca2f9c36c5e3f93c40fb67cbf5d152040cd5fb0f9ec13400008ea0d44de45c6c5c91b25a3896, 0xcf8bc1012d5c91b25a3e60d3ad8b33b52cc6d93d69c8346c26a08b20000247c0ae00192d49894000178fcb8804406c08ea2d3ae985480b8530104b6a06f22e362e4f109a1741e556bd94d9ce61d93921a3e60404f3c59fbd, 0xd06d785c6c5c9f94d9ce61d979f15880b3f2e201101bc91b25a3e60d3ad8b33b52cc6d934f69fd762b8593800184489ec0c9e8b2c590000bd0a40598ef449279b084023a17506a26f3a0c4b6556bc2e362e4fca6ce730ecb, 0x16638fcb8804406dbba495622539b0b2bca314878c6701eb4e41bf5f6c26a30b200002c2f1f9710047506a26f221341e856ee2e36280c2604f6062cb57b3dc630000123c4628000bde8808a0212825b2a884d0ba8351379, 0x81e83ba306517c2c840be56123b5fa40c3a84e91048618c7a1064787c61f925ac9b06fcde08c561cc0220e2d1fa2c800728e54828630000bd0a442011d0ba8351379d0625b2ab5e171b1727e5367398765e7c5e08096afa2, 0x39068fa32684d515fefc937e61f983dcb82cf61872c154e6330c80b00002c2f1f9738e204b011d41a89bc8b8d8b93c42685d07955af65367398764e4868f981d302212ba7454c29809b2f3e362cced4b8feea405d93af3c3, 0xa8c17800096023a8351379109a0c5c6c5d93921a3f1fc9fba90169dd0b957303776bd94d9ce61d979f1b1359ccfa21a905e74c08a024293f22a40d89571002cc70b2778f11e6ba17faea20924a4fa969c33807db03e5397b, 0x85e3e84a800023a8351379171b17242c105e23f4eec215280805b3b1083da295060481c9550010020001780c701d2c40011d41a89bc884d062e362ec9c90d1c4b202016cef49b77d73e896aafb613ad924c16e6c5f4df9a3, 0xd84639257b3eebf7c08a02129a8b4ea7d153a81bc8b8d8b93d2d6ea8ae23dc074b10021341ec9c90d1c4b00b677a4dbbc167b07656095738e631f9bb5c327d466aaaf22eab4413457215a7ad461882549b5a09a27c059000, 0xe011601fda7b293ddb8b20000bc0638070dd2c406c231c047506a26f2213418b8d8bb272434712c80805b3bd26ddc113bc79ae85fe97b3906fcd1845495ecfbaf8ffc5f7dc0c67fc22c9839f87f6f77f00b20000bc06386, 0xf665efbafdff1fa753e8a9c9e96b751a38ae088ab9c7319d0466baa19e4d1f9b0782cb04008b2c3243155452d1009065652da5975b2e7c68c32f3600100192dacb61d338fda3335ce232c0004a14a3280002f018e03a58b2]
private def sub_c_0_4 : List Nat := [0xbdf6c113bcf88f35fe97b390115257b3eebf8befb81fc2005ec3073f0fedeefe00020001780c7006382f080fb6ef1e69c870df1022f4b7fa92bf1394702047506a26f22e362ec9c90d1c4b202016cef49884d06dde33ec2, 0x109a0c5c6c5d93921a389640402d9de936efb0817880003d5206736596af54b17b700117e0fc42604489ecf700200017c0c101d539b17b700b2dfa74b31d049250d30e0fb60b3c1f883b422800e9620017ec231c031c3380, 0x19632c0061ea8660065800023a8351379109a0c5c6c5d93921a389640402d9de936efa767b8ca2db486a1a4421f79c6500018874d1f4d0194000f60e18813802b8b20000242f05e000f09e08ed20fd442f000023a8351379, 0x44092dd53ac882fcce09531fac00590ca38832c7c5f1c3c91087c570bc000058114043c4a6d4333c43eaae215c23e00042f3143c400011d41a89bc884d062e362f1f405a752096d574ad6908cb9c0910a6874ad832c00009, 0xec9e88c885e0002290700f105cedfbbce023a8b4e8a9818fd00098ed40de45c6c5d93921a389640402d9de93109a0f8fe4fdd44c08913d1a4efdd9f36f82ff604f3ad5e088fcf465aa2042f4227ca194ea6db2785445f13a, 0xe79d47d3bddfca329da7e3459cf5c37d2278f03c2a4b7f6178003f4818e9802f3cea220b5c8b2fd1fdd1673de6ce18a815827a300650002f8b29c0415e7de149e0b2001031fa082003cede77e40bce19c017c2af05df2eb9, 0xbf486570d43aac67865800818fd04100131c17bb3a8b181ae7b24138030138c7467ca750ed85e001031fa08282f0139d805e79d47d3bddfeffa39b3fb459cf79b958f0a5406013b180002063f4104004c705e74c015cb6b9, 0xbcf02f24e805d474eafe262b2610ec9c90d1c4b202016cef49884d06ed1f78b2e7de84981120cafa09e736fb4e94763aa58070465cf5bec3f50cde7bf443c6954816400393f2a2e83480000b108047506a26f2808b6ab5, 0xd93921a389640402d9de936eea5cbe38001e22b5ba0e1642dbf1f36fb4b03a6f3d7587d0ac38973a44c9e065780ea9d2930383384659ecbec2c800001208209fa40cfcdcedcb17c7002290700f023a8351379171b1727a97, 0xfb5fa39e8b6e6e7d0456b7f1ae75070ca26044832ce174ac142a83a3a6878f66881979a44bb5edcd2104c88a000520e79e8a3c32c00082002fd206104fcdcedcb005e79a7408ea25fda81bc8b8d8b93c9885e59308442683, 0x11501045000104005fa40c209f9b9dfe774422845000104005fa40c209f9b9d8b2115f8fa43b4fa0228000b2104005fa40c209f9b9db9600bcf02f2c9023a8351379109a0c5c6c5d93921a389640402d9de936efa7b4ff36, 0xd26ddf8feead3b512fb543480632935e7392316689d7b402283c433114000048780f0000048fb114000153e5fd3d4de68820000044140c2081796488ad73d92098810450138c746db702dc38660bc00000904818fd0417e6, 0xa912fcd5882000047506a26f2213418b8d8bb272434712c80805b3bd26ddf7569d95f0ccc66e8bcf95f440b21f047f0c9669803e80065cd0cd187c000012c3459000794047506a26f2213418b8d8bb272434712c80805b3b, 0x31c047506a26f22e362ec9c90d1c4b202016cef49884d0793f4ef3b262bf9841fa00b0b20ab89055cf07338011e2096540634eb00bb179348ea9e53d7269cddff9c837eed0fc3ac7d0fa86788a5f8864708fa218316f398c, 0x207f7c45116feaf5dfac0de66931c908200063866011d41a89bc8b8d8b93cd217c4049642f00c109a0f64e4868e25805b3bd26ddf4e9c837eeb06a5264f231f2be8868d9a48fee6a0d301b1166cac228000010bdd55f580c, 0xd0600459bcff26ddd3da8c4bb7242f00031c0042f00c7d7d5441bb2105d4201fda3b5b7fd638082e5f3dfbce0020000085e7d6030c7011d45a834e88282f0cb9d406494b00bb0057ee0ab9e745700ed0ab9c7198e25d5134, 0x79fe4dbbe4f7ebd384525a51676f645c97f701f653893a610ebf9f62b0e15d613b1140035cf93115f06011f420ce24450000b5dbc450003260079b05ef54ef3d1082000047506a26f22e362ec9c90d1c4b202016cef49884, 0x327d43d3f2c105ef7e17c4700e4d9900c01efe9da150114a2868bac2b05e1c3b9208403c00082ea0004c9f2cf7bf11993b42a0047506a26f22e05b7c2726179c03fa01803f5cf83d8bb272434712c80805b3bd26213418b3, 0x6f22e362ec9c90d1c4b202016cef4989de7a7684e80001e00408ea0d44de45c6c5d93921a389640402d9de9320aed3ca09d3b4228006b9003d9807870f27dfc2f736865ef7e13b4701e53619f4fa48b0833ea10400000f93, 0x1fbfbfd43964ff0860afb70cd8810c8e1bf4ad44dcf5b522e87d00000203fea1e2e74017c9a2a2aaf8dd6041fde641ebb92e8019a06841000ed39b00f002333eb24a1d871ccabf7754f5c748fa000007b300ff26047506a2, 0xf26fa115791769cd807fd41a878b9db98e91d04208e6082001da73601e047506a26f22e362ec9c90d1c4b202016cef49884d0600459bcff26ddf27e9df41d05f2f3a34eb00028fafa8350f11315fc39af38417bafabd8995, 0x2aa2083699038fed3c28e81d2eb8450002abf33707cf7ae1b7c28e81d3d05d715710400000f6601e1c3c9eb91042d202869727cd84508f41c275da3ef0cae947d3e8455e45999907ae104663b6f9fcedcc0e9e8210400001, 0x408f8c743ae782554e357f72474c0b5c911400020801ecc03c383b4fbbb8082b8070df33c9fcf114fa1eebea86255d158d47c6e1c2124c70ae48bc19075ded07488a00003c38001ecc107eefccf9fb8082b8070def7c9fc8, 0x13bb83e69fb00b5ff9d21ee6810400001f26107e47ccecc03c38011d41a89bc8b8d8bb272434712c80805b3bd26213418b379eddf27bb47dfef482b8670023d076a5fbbb812c88a32accdecc06f69d2611be53efd3c74867, 0x13ad883965613a0002d5dc13a000209f974d0a400c0401fcea07b3304406fe2105700655c37bde6cef20ef93f6cf752888a00003c08ea0d44de45c6c5d93921a389640402d9de93109a0c008b379fe4dbbf66083f20450b6, 0xd41a89bc8b8d8b920209f974d0a400c0401fcea07b3304406fe2105700655c37bde6cef20e88a455e47eb2464fc55436bdb08417b4e8a9d92d1c4b202016cef49884d062cde7f936ee2530924257395f44346cd29b3734a5, 0x1148abc8811d447e44ebe5441a81bc8b8d8b93d026c9c90d1c4b202016cef49884d062cde7c29f7bcd9de2d5134e00cac1dfac9193f1550daf6c21422ec8351d639c153e4dbbeeac245b55a8318c31d0b8874ae03e800011, 0x6f22e362e4f409b272434712c80805b3bd26213418b379eb544d7d648c9f836bdb08508847b9c152ddf7569ed3e5b418c8f8e82e83a03a9604b4904de1340032595b1f60034e80108301007ba6e7503d99822037f1082b86, 0x5abb272434712c02d9de93109a0c59bcf6efa7b4f8550e80e8f65941752c0969209bc23c000418520041101bf89ef79b3bcec87e5d340401fcea07b3320ae00cab8683a350451557583e87de9d455e4408ea213af95106a0, 0x109a0c59bcfdd43e87d89a11f5f47ec411756522b8e22e336c478000830a400822037f13def36779d90fcba680803f9d40f666415c019570d0746a08a2aaeb07d0fb023a8351379171b172789d7ca811ce08f41c1945f202, 0xc243f47dc419b62e8b8c570020034e80108301007ba6e7503d99822037f1082b861148abc8811d447e44ebe5441a81bc8b8d8b93d02648852e00cafbde6cef20efd648c9f86a15575dd91d62025aa2a764b4712c02d9de93, 0xd8b93f64e4868e21341896016cef49b77003e4de78b301e105d30228090a4fcfc4153ce80db9cf7a41607f3670ce00cab330bcef05a76483a3504522a2aaf6fc886d758eb8217d68449193f09d7ca8111008f18e74d1f57d, 0x168002178fc13a000de9ab97e2680039b3d0b842f084b4423c4b000114536c608f0010bd8d08a000004a70840000042085e0010bcc5841001f286d81100074f5aa3e01603c007ca003cb805800d3a04750202d44de45c6ea, 0x1f56728eebb208003e50f61fe000710fab394775d8fd000005758fa00147ecf05e1c4001f71d3737ad4089e812c2e05f4e918e000009ef17c003e50011c62e0003ee736b84e9a76d6a25a910141356885a096000007e509d, 0x4da44c821e812c2e05f4e912c001f726d01fab1cda3e4ec3f445113a3e17842107b444710caa2c0e44c007ca7335b2f91f2238001f739bd5803d369043a68fb5a8b817c3ea6dd1d20e6be5f913000004b81070003fc088e2, 0x29c5c2b593700000498130001c9cd3130000fb84b00322603c63eac3a6e6d1f6b51704785f4dba3241c8f982287596cc0f11ff2fc93000002a648f800002b688f000f9474ce68c41788f919cd5226001f700fd5874dcdeb5, 0x2c803c63b9b3569db56126b3c17a91219c0e5208993823f662b21e62920000093827000217b122700021798524c001f700f18fab0e9a3ed6a25801926a3e388421072604dc7fcdb1e24565a896001f280091522a00000841, 0x2b6478b8a1912c0028e59b3045c4000015b4a670015b000fb93694f1f5670ab0007dc74c4b16447c5209356835603c63eac7369dacf05ea44867039490069b4a7953b3959cf4949000005571530010bd8e94f000fb91f096, 0xf944b4c6000f940046418b001f28c518a000004eb0c848626c649989b862800001486600000013ac5d4007ca4125d0003911085240039112c44c003ee47c9d9cd9d3d5803c63896356498a4164ad0534a48beaf255801913, 0xf27df04002fd85d73d0fbdfae1ddf69c1001dcc221b7001dcfd09b6001dcdc01ad001dcff19ac000bdfe3ea930062cbacdc3426302a9a635400000fca2dbcb8d30009b8630c8974ad817a5f9482c9364d0800f9446cc8800, 0x3c0003e51d73b800000a0ed4ae64f60e1e5c75c000552db5b8ea800f8deeba819326c7249d516c9e504e1000e4e03406800fb9e4fa588005fb08116b90e1d33e0750f75e9ce08770880d4ed6bd701d6dfd0ce2f0e4817800, 0xd841dcdb1b7ea1d301aa8c7286b3bf1adeb64f1dd80d7405d57b980317ee83c4c80f69f2261ed3dc280f800009428050000011430f7000011328f68000121ec3d800f94254f1800d52e6eb70550e832eb82a29b23fc08dee, 0x2ea754c9ec2fb61dcdb1ad729e4cdbf5b278eec0602f7f410e0780f3170bba81dcadc780658743c75c1510d29b23fcc8811ad381c2f1f03e21f02dd0f3dc86cf000087b12c2a9f1000178f1fa3f8cccba5bd9fb7e4de6993, 0xb87dc000ff236046ce9f0001f285f91b001f2fe50011f9a9464b991c846c968c60e829a7494e3ac7be910fe001f2fe5001d4a325cc8c81f83f00042f1f83f8720e3b443f0002f7f47f19993cde960d4d677ee98a31d0180, 0x518e8065fdbf27df0c9ec20ee6d8dbfa77286b5fd1787ae7dbad8ce20203017af73e1364b2238a70092249f7b196404505cbe47dc007c6665e8fedf93f4fd31e6f4b06aa31ca193d841dcd6bfa2f0f5c0602f0bc1eeae698, 0x880000d844f43f41057657d6206060661dbd840d800036113ee8810cc82905000fa1f5d05000f88ed35cfe3ecb01434f9345811022000ee7ef104800ee6e9102000010ef901000f47d2e177c6664f341a9acefc7c83a74c, 0x480003e50c945e0003364fe3f939060575f524912000c6990f8fe3cb8e889b214fb895ece8223001c7d0da1e6c88880072bc6e8780072bc7286c001ad41a5550b000ee6e190680011272dd320c00190719364414003fd81b, 0xaf67412c0000e1e9d7b880c87c7f27259c9e8307894d3c77353419845e6284da40a6f48520a4235737161ccd990a0c3c1ed91e16d27800f96007e56a573232071d21484003e57cb003a95cc9d63df48520800002104a7580, 0xa19dca3a060f8d321f1fc9c96438382fb8707e1af7ea1e9dec9b7f547690b1f6eb6fe88093c19c10dddc0f02688d1224fb92aedae21e4b09752f0be60160511800003682f8a434bc00000a5c4ba00217b214b80010f5c4, 0x405f1999307382e50dbf503b5d6c809f65eee838fe43c6882b27259c9e831119d3d6a9d91f00bb9b2680a14d2e81803ed7e44893e910a117112e66cdb072704007cb003a94eb1efa4493c0000108253abea24000e6dfa866, 0x2eaa00538f129a78c3c4ef9901d1200a7000a0362f1fc9d93d465c7b9229dbaa2347cde7742584cda1c53800ca0d1327b3f681a4133000677b2f48258000de54069947c0031e6416e088c0039b7ea19802844fb8927d3acb, 0xfd8a31ca204413f73c99b7eb64f1ddec5c9e4e9e780c05efe821c0fefdaa4c59751e2534f18780f288c52a7c9df3203a24014a00362e4fd19a059fb401482940004a148290000a414ba2852000677b2f45223001dfb5498b, 0x14a292e48a4001b1727e4ef8dee8c9fede76827ee3cf4b3e8fe0035ff280bf628c728813a81daf266dfad8ce202bdfbf6a901e296e3b75d068f99fb401482900063dd062391f000ea1f1bdd1da327fb79dfa3f800d7fca02, 0x1fe46c08a80a3d6e8b219fad21783d8a5148003b9c6814a003e37baea0768c9fede77e8fe0035ff280bf628c72881104fdcf266dfad93c77633880fa77f45e1eb80c05e10e07af7efdaa407ec5c9fc7c9d311c9c7052c8a7, 0xad21791f43e1402900000898e8f800008a20810006c71cfc7c18833cb19c0c933a14e003e374cf46cc9e6f4b06aa31d042e5ee6b3bf00f196290c9fdbf27b083b9ad0180bdfd043ee503cba9803166d9ec8a83c61e674cef, 0x1f1819fa3664f34c9ec2fb61dcd680c05efe818af756bd33a5835518e82171acefc03c65bd9f266d8dbf50729d6c9e3bb01a10e0797530062fdd07414c3f8fb9e30f229274cefc9b9007f91b0229f053d1e4098f0b20ab, 0xe53ca38426b001caf8326a0008113326600192f8726600192f86a04001a0787f10e227dc007ca1c22ac007a3f8ccc9e6f4b06a6b0c9ec2fb61dcdb1ade98a31ca79336fd6c9e3bb5eee83bf00f2ea600e11e056a292b80a7, 0x30062e177ba14e7b10c8ab3b81595a8339de9f11f1f74cc9dd37aab368b96f9d2026c29ab80a7000004da1b400000537a6f00000535003e0fc3135a6c4ee9dc002774f09dc0072be149e00072be129dc00729e51c2d36000, 0x57c7b6ee85bbf435b272598ad248ceb41ab09fc00001f949e93d80048632268a7a001f1bdd7503924ea2b64f2829e4007a3f8cccba5bd9fb7e4de6993d841dcdb1b7ea1d301aa8c7286b3bf1adeb64f1dd80d7405d57b98a, 0xb917ac6824526003d1f4b85df19993cd06a6b3bf1ec15712d0caf756af67edf93327b083b9b636fd43a628c7286b7ad93c776037d3bfa2f0f5c0602f08703dd00a8f74318530fe9d33e07f91b0236302f07c0f745264226, 0xae031a748112363fe25a191fc2993dbd9ea0037d3bfa2f0f5c0602f08703c2f07c0f7453204cd99089995a943daa582da29bf58cc6b27164767172a1e54adad53000e578ed52800ee71d54b000c858f5b92940015a6f9164, 0xe189b15d26a4f1c1d35a6a000ae95eaba001ca7772bd001ca777aba001ca3766ed568003956f1de0aa4007a3e970bbe333279a0d4d677e3d9d31463a02ea62c55af7301b0854394fb7e4cc987736c6dc079adeb64f1dda79, 0x180bc21c0f31462e177ba3d886455c4b4ff3a4a68ff236a4c2f07c0f745266cc844c2cd5f1ed0b77e86b64e4b324b62aa6528a592c2294d58cd383234d69ac0045630370d358000029a93500040994779061dc4aa73dab4, 0x57c7b42dd5bbf435b272598ad248cee84cb4d2167199a9e2cc007a3f8ccc9e6f4b06a6b3bf2f7e98a31d018056a5d7610a8729f6fc99930ee6d8db80f35bd6c9e3bb4f35c07f0a618c9edecf5001bdf3d3bfa2f0f5cfb101, 0xc7a3c012000f47f19993cde960d4d677e1fd0b8f90a60e83197bab57b3f6fc9993d841dcdb1b7ea1d314639435bd6c9e3bb01be9dfd1787ae0301784381ee83be0a8f7478e748ff2360468f164ad21783e07ba29321130b3, 0x1e2a13ca6b048090007c6e99e8d993cde960d5463a0359df8baaf73007815ad700e9b085447418c7553d993fb61dcd69b6729e4cdbf5b19de9dfd1780180bc0798b85c2ccf84e99b25911c45e04809a9c4ed25c1ed4057d, 0x4f93341200009417c2f800f47f19993cde960d4d6193d85f6c3b9b635bd3146394f266dfad93c776bddd077e01e2a053a7904878012000f47f19993cde960d4d6193d85f6c3b9b635bd3146394f266dfad93c776bddd077e, 0x52b93853800c9b93d4c03e001e8fe3332e96f67edf9379a64f6107736c6dfa874c06aa31ca1acefc6b7ad93c776035d01755ee628c018b85c2a3dd02437a3c42a96d34c7549b98c26c7249d64f2831628c1f20bf370f683e, 0x81e5e17bba001e5d4c51803170b8541bd1e2154b69a6ad64dcee18c3e04ba6e0c6af2591494ed4f81ecf01ed9390f84812e00012848090000022609e0001c7d514d93d17b8450b3303736e5ac625c0022c5290782cc00298, 0xa3d5ac9b9f09da9f03d9e044c9ac007ca44c898001e81b613e24a260001282784f001e8fe333279beebedf93f4e64f6107735afe8120a7e3f9392c83ee96f64db1b7ea1d301aa8c7286b3bf75b278eec068ce20203017843, 0x4d80c6bf5253020c40071f8ad248c0abbb8e9b0007a3f8ccc9e6f4b06a6b3bf07418c4bbedf93f4e64f6107735afe8120a7e3f939ec9b636fd43a628c729d6c9e3bb01abddd000f2ea600c5c2ef74772bc80b2c8a491c1e3, 0xf46ccba5bd979a0d5467dbf27e9cc987735afe97bba0359df80780c05e10e079b67286dfad90119ddf0bc3d73ec0901f750278eec9d0a7f75c7f2725925c1d1358313c65d4c58331481e6778564469f3408a4001c7dca178, 0x85c2a0630743e49ac1894d3c62915aa6c062003e374cf46cc9e6f4b06aa31d04e92363ffdd71fc9c967edf93ef864f6107736c6dfd3b9435afe8bc3d73ec6b3ad9010180bc542f78e924949abe0f73bd36000f8dd33610a8, 0x56a2ccee1811967066cac63e172ca68240004bbd1fc6664f37dd7dbf27e9cc9ec20ee6b5fd02414fc7f27259ea1d2c1a9ac36dd314639436fd6c9e3bb07c4ebbe1787ae7d8671010180bc21c0f5eee83bf00f2ea600c5bd9, 0xf8dee8c9fed413cec18800f8deebd1f50326bdf6174b665f6fa60a885cf641abcdf261dd461acf4e6b4db3a0729df8063fa36e62cc018a2ea03c178432f1d6e07bd72024f0673bb0480f89d0a7e3f9392c92e062685510d2, 0x41239400773fcc9b000193ea0827afa6b00064f9b7a383f013ed7c23ece01048007f5e4fd3f50327cecfa005712108830d3278f7dcb37f2f27d800773e6e7040000148634a6e12e000e6f5480f3b87c052000ee7ef41a800, 0xd87cf7b6a2cfa4fa883293000415458d378492872bfa0865e5c9292000030c77d44ffeebc99055001c1da280001dcd4028000016804f71500003e6783e6c9fc0005aed09e4007937bbe9c386c37688b13c000efff39d30e5, 0x11b05df2a657a4ed5f00070adfca92bd000e05c395554c0014b0800e1cd999296000417c9bb452d0154c22c32a55df5296001dcdc9a98000415da2805249afaca93e74a58006c2f9db839b005055ef5da7c2701dfdd373c, 0xa5443d62800e3f2632083d60190d628000b5afd620003bbf2206bf58510815fabe00be8fe3417f0ff6d60ac100002560ac100012bd22c100008b5cc170e0b2d5f2be000fd61442081a77402f3af02af8be17a7b0afc00773, 0xb7438f721a01600012193f8de8fdd7503b5f6b9b0693827d93626b1a6a59620e5025f1f549751febdcee39b01e290788cb30062cc8cdc5455a42f1e325c9f43e1ee3db0f6260a0590001c917872993f8fa5ac9cb15635cd, 0x1f1f549751febdcee39b01e290788cb30062cc8cdc5455a42f011c0e78c0594d25c628127c6f75e8fa81933b5cdbed06906a707c99f64d69b072a784f2a5960c1751634c542c4086fedf82c5d8ab2264b2b0f38f4f89d8, 0xf8e773e11adf261a472fba4d7dc806209ed5d40092921a7aa4c018b01e5d5cdcd9a08520f41cf196630f19eec0e156b59374174203dc4c9381c90d4c54fa02c001e03da2410d0004161c4f043b0b682c007ca188256ce9ee, 0x8961ec2de0859193f8fa5a920b58006c559067b272955af7e964000ee7199640000bced11f1ed44b44c3dc3d87c28162800d5246dcd8111fe2acf71aa000bdcd52a21a402d5a80b000090c9831e6de8fe37da06aed005af7, 0xc9fc7d2d4905be003e3ea93165d4058c65ee6026c91b01e1d2bc96d7360468f1f03543feb485e56a7c812031f47f1bdd193e6df681abb40d29ad45bfb1ca2a3c9fc235bdc904abf019da93c84352434fd3a7d9920d195abc, 0x4fb3241a44b0f616c08e08578b7d643948bc25e9cec599cdcf216334e2c8daedda5c6001642e240267a6fd481aeb200064ed8e39f8fe50c9b9131fb72528ddf19ed267ccf5716846ccb8800689cfed7d71000010eb170000, 0xbb567174097001f18c9824063cdbd1fda0d3f08d6f931cbee81abb44d7dc806209ed4fc3e3ea93165d4058c65ee6026c91b01e1d2bc96dea1e9d3cabf150a2dfd812086e48bc2e014ce6cf92b51ff5a42f1aa1a6a487f2c5, 0x517e4c72fc235bdc93c84315002c630743005d6bc98b9b23feb485e2da34cd5292ea0048530fe56ab153ecc9068af16fec55c78f406209ed4fc08dfa757efedc91785c0e6cf944b0f616c08e08590e522f097a72b5938b23, 0x24a4869a8b5efaa4c518031603cbacd9af23fd5a96dad2178d52c54fab5a6483457912c3dd135bfb144be334e2b2137a5d5cb67c1a000012cbd64000e578e138800f8dee97bfc7d5203c12031327cdbd1fda06aed034a6b, 0xb380456b000f8dee812031327cdbd1fda06aed034a6bf8faa537a715789d1b669658a0034b8975780034aa716d625c007c70163f9cd9f214c1d0637c60480c4c9f36f47f68348e5151e4fdd0357689afe11adee49e421f50, 0xbdf1f54af70688e0b200b1fce6cf90a6f47f1812031fb464f9b7c235be4c348e5f740d5da26bee403104f6aea0049490d331462cbad9cb3e045984ce4fa1f0f02265be003e3ea95ee0d11c1640161d0c5b9b156b94d34bf, 0xf846b7c98e5f740d5da26bee403104f6a7e1e9d3ca8b086e48bc39457fd40ed81252434cc51803165d6749ee5c69f6774ce04ecc224c470f615289de06fa1500005e1fc299da39b3c07b5132250f744d71800f943706e000, 0x69c55e1384c0b5ae705400002593ad60000053026000017be3ea95ee0d11c1640161d007b9b4bab582a011355478d3054001f1dcda5d5be7a46e05e5adaa57b834470a88b200b1fc2983a0c6f8c64c12031e6de8fed069, 0xdfebd00072adfcba00000130cb9000728dfa618001860061a97206a001cab7e2e40001a97206a001ca37dae4001e8fe3024063f6962854c6790991fc7d52bdc1a238270982e72e3001f1f54af70688e3d1fc60480c7ed054, 0xea004945a79f4e600c5ac50a990b19a813b0c8e89a253dab8c352e45d0bd130dce626a9eed2f96d5a3eecaa80a800319e426ccbe40063354f7657c68ed04d61ade5954e003216336c6be00064be00bd0002e85e8ba00072a, 0x688e15139b0167c9f8333516fed5ffa74f2b24c500f00686d0f1384c0da9792b3b9f824a6dcbb9aded538000bdf1f54af70688e15100b1fc29be31930480c79b7a3fb41a7e11adf26397dd0357689afb900c413da9f8333, 0x7689afb900c413dab62e4f62296b8faf7068a8be3b9b0167c9f8333516fed5ffa74f2b26e25c55e4acdb52dfc12150007a3f8c09018fda0a864f9b7c235be4c348e5f740d5da26bee403104f6ad8b93d88a5ae3ff1f54af7, 0x2c9f1c058fe14c31bd1fc60480c7ed193e6df08d6f930d2397dd0357689afb900c413daba81db02434f5498b2eb2721f0724353b93ea1a001f1f54aa74de9742a054001e8fe3024063f682a193e6df08d6f930d2397dd035, 0x1ff3a4902f7068a887f0a6f8deeba802406264f9b7a3fb40d5da0694d676c097931cbf08d6f721a6601409d89dd44c13a2588e14d3caa72d0a040000898ca9c00008a149e40004a0a614c007ca240480000541fe1797b834, 0x63f68c9f36f846b7dd0357681a535a920162982f0fe1a6397c9f72018827b521a0f93397b8345446003dd130a8229cd9f27e0ccd45bfb57e62937d9f1f4a06aeb7d6f9782efaf2502003e3b9b3d202c3a6a92ea62c63054, 0x58ab7caf8240000225dadf00016b0c2c5001f286d292001d40c9fc6f7409018f36f47f681abb4025f1c058a60bdaa4c58fe5ee0d1511804341ee89a253da1504518a50200d3b9384c0812e9270502003e3ea9317e8fe3024, 0xd52bdc1a23854402c7f39b3e4298637a3f8c09018fda327cdbe11adf261a472fba06aed135f72018827b57503b60486998a30062cba85e0a82287fa1a0f61f289cee44a09cf6a810e697401a772709810259b4e0a4a4d84b, 0x10ed81a000ea0837cbec30480017bfc7737aa4ba98031402c6307414c7c81a2a204823c2a0034c034c05800be447a8e59b30434c002f7068a8be3b9b0167c8126a93005d46307411f7c85318a4de3ea9059fd76150007c7, 0xd49cee07a1a001f33a0bdf0c9adb5cff35020001222af220d0809ad320ccd1621a2afd05efeb6e75fd3e721a0000902a40681fd2f9dbb410486800765853d9beef93f91ef4401937d08abc899066620841000fddfa82a000, 0x31c8a9162c50c901b5b73a495ae5da3e300afdd7d179e78031841f835af5dffac5001dcc652fa001d95efc0f809cecfd2c57e8b14002c55c6b14006b90e105d71800ee7fa1628000488a81a791666404d6990435f3140ffc, 0x9d2868007500480d0000247d00d3c9fe1ecbf139e005e75ced71824000021dc0340000911622af220d10d76558bd1881870e82ed17dae3e77cfbfe0240000911622af2286962f460e0f8c1a103e83a916500c818bec00765, 0x600001cfae55fabf8003ee73ee453798b2ea7b055afb5f8bf6ce25dd77474a79855fa0021798530a000c2948b18614001261ff474d79b497ebf4003ee72246ce7a1a5f8001cfb910227a10d2fb000e7dc8bee1567b0ba98b, 0xfc0c4400024eca6382a7d680cf4f9df363b6b8fa09f960cf94e47ad7b0c247530d001dcf64306001f7bfc08560a003e898ef07f63fc303001f45816b6e745da10ff160400211fd80e1e3cc7302001cffe2070846ed3fc1c1, 0x29b8b18d0005eec0d890005eec018173f35ac0d829c85c1f850683508a55d62bea62200022fa3f8cc3422800fb5f6c18b0d001d94c7054e76f381240661bf5a11c225c6c01828452fae3dec309622114000221d4c1e113fb, 0x5fd6744b3114dec6d90b22636000c1e7b308c880000930660c003917dce7d7f26f3d052295b1dd766d2ce5551f4c84003ee37a6bd37b1c63a00297d2b4d0c700039173e7a0a408a27060a8cd2b23daed8d59c5cac6c0008a, 0xe745d9f1ff164c0001a3917dc734352e45d0bd190ee2c9a1873c986efea60c77cc32accff7a6579ce5b9db230000d1f739130c9ffea1cdcf79e933b21000023569ce000004e69ce0d4bd0c32e830c001f739f722228a69e8, 0xd4b91742f46428d130b23e07a051fcd51e83d73db1b0000247a0f400192f81323000bd190b2100192f80b210000d2153ee722734c306a031f30c76b15c9e4d742f4625db0e7321410c8defbea0c88b115326f74618006b6, 0x7227a0a432a4089dd369e92954759580073e0d1c8b126227a0a43273a3476ce14a3106274bb2a000024c4188000bdfe88243d4c9c0039f722fb84514d3d0bface89662202f9f9ad41ac498283508a55fa09d33dcc6cc3260, 0x7dce7dc8a603d022acc2923cc03c07800722fb8058c62e8534455cf01fcfd88b12600834d6b0506a114abf41657399965ce4da9dd022664e07dd3700f0003dd9632c0002b87ce97658003e50f71ee002178f71ee001f739f, 0x4e07dd97800f943cd970007dce441a39f2ea7a0a688a4debface896fa2c6f1200f0d4b91742f464279d91b2eb9c97597b1a1f4c6c003ee722974a7ebbb3b474e998565e001f739112cc48e980b468986b2f0347fa0597000, 0x60a834d683566a117a095766a001c8bee068e7cba98b12dcfcd6a0d624c47e89d34edad4f414829a05001a774c09999780f27060998d19a564d8e491e6348668c1404e2af0ddb3500137ebe8c51e5935988007222598926e, 0x35a8358930506a114abf41623f44f32774cccb825f0f88a9102b33766e001f703473ee44ba0c62ea62e6e2603d0520a688a270cb8c1331a327fc8f1e6caf7bc25c468b20859b800c967fcff800722c6d3ba0401625b9fb12, 0x624c0982a0d35a0d422957e82cc4ffb375bf95c2b44b88acf00d3449acad807800f94d11a20003d83866ab44000e45f717531602e6e4db56ccf00039173efb805b1b00603c9c1e8290980c151923cc68f60ab66b4b0d373f, 0x1782f0005eb636c6c0039173efb8f6219aca6198de1611566ef609b636001c8bee12c8e1515cfbd82298d8007dc0d1cfb912ea62c059e8290318ba14d028c6c01a6001e4e197182a32478f331a1567b19ad2c34df479fb11, 0x3d1619a400073efb90c88a028cf28e26868e001c8dcfb30bec63b3c000fb9c898617961a6b0c666e001cfb917dcc6cb6896b347c06598617898269a382c947a9bb350bd76d9a80073ee447f88a5c27a2f64d3544cd4007ca, 0xb3432cc3572ae8cdc3a5ecb0c229a500073e5b55ae015c2cdeffb49000e45cfbee5c28644b1644714799b80073ee458dab566a864f65ec1145d19bb4769050d9a800722fb9cfb483d8cf2c31cf690001f739f72366b121d3]
private def sub_c_0_5 : List Nat := [0xb01378abb4fe82d4c000c51e5935a7800c967f0fe00073eb947d52169c003e50c1182003e50e41c8001cfbee5c28653b268b5ed28003ee73ee44cc1f2b36cd40031b66a00d55b4a636001f739f722c6da4ab52da259729e9, 0x24cd6da9a426bad4c003ee97f4dc8db5d000fb86091b4708ea6bb5b000e7dc88e45c28647d34e0bc211a9b56ad8d5dac000544ad703b57000e45f709620e60290b56000e444205e5efcfd8030360ac44121ad41a0d4fe045, 0x10d0de2e02e6c80002508610c0032588610c0023944005cd8c00008754d600000140a8140073f35abdd8030360a5ee11c062f85ec0039f7dce44a6b4aba439170a1966a78c788cba376bca18030d430537ae45d0bd1ac623, 0xa795fefce93f82d08ad8069ed92680196cca3620070d72da43c60334e18726b53000090382e3e767d002bb57cbd4c097366b07049e36900192d46a8d001f18324238442532771f52ad980004a0320640064b03206400363, 0x1692fdb80007dce45cf9d03d3665b200073ee45f714d66a78c78a195c2d2ae935312c74d36af7fa3cfd813006065ed82b110069dc121ad41a0d4a1a054081160654b4769b8e3957356498a456aaced63a0d98c468e48191b, 0x29a499b83824852fdc4000722211bd2f7e7ec0181b05622090d6a0d06a7f022d809bc55da7f41704001b8b736f4001c8bee12c2d0c5da06e43c483d216e6001f75a2be426db900072217842107239365513710003fc9305e, 0xcb7a15a2b8b000191256b91cce28003887fa39874bac7f633c73000198351d6388000e45cfbee6c85359ad871e389acdae51f43713b26845e32e8ddaf286044352e45d0bd1c45ce4ded382f382704001cfbee7223c4659e3, 0x60ac441205335a8341a9fc08b600abf4169f379c64d06c621a1bc3805ce300017b5eec0181b0506b0339fa0d6226b422957e82c08e3b58207f7ce42e0fc3f44f18196cd101b487834ee29c5e4dc9efd5a09f81bd62dc6000, 0x438498a41ecb9d66008ce9168455c638e136bdfe8b025cce61a98000112e5cc000bd95a9c6af76068edc7000722814a194dc4dc3dc656cbd8e354d2f771800000a99ad35b15138d000fb9179e329a3c44daf7fa3cfd80303, 0x7dce7c7f9260aa3c4de9e639a815c65195c27a28e4e94ec2aecd38c000e45cfbee0aa3c4dea6839f47274a19d6b669c600039a50ee7d1924ce080039173efb87894d3c6cd5a9e26b36e093b2680069dca1a0540899a9651b, 0x4891cd6a0d06a00d3b84581850d02b82408998e3957a58871c61e85f6b9829b58e822d08a9f7206b7fef9fcafad3dc74726c7362b5cd00420d9b345f0e1ae5b49732ee69e3c9730001281b036000498358868b2e3800391, 0x4e3a59b5b9b00043cc0e4d73400325a564ac000121fcafad3db1b9a885100173630003fc9306b10d0d9cd000bd75ad4d363000fb9cfb9166ad4f1359b4ec9a11789bb3573d7bfd1e7ec09803032f6c15889ec156b94930ff, 0xa97465c626e476b80ab9bd39e2d0c58b822a7dfa0b635bf95c2fa394ad35ee539a8b1ba9cdabc4e2e70942722586edced4a4e6bc5b12f0b845cc0071fd8e39f2933dcc79fd9f352c6ce740021e736e7000271736da9cd800, 0x73eb953ba6640847d7bfd15ccabcfbb9e000e45f727612d7497bb034769b5022776c6001c8bee73ecd5a9973432b847234ab35892e96b512c74d369261febdfe8f3f604c0181b0562200d3b9ad41a0d4a1a05408998e4045, 0x182d6d7a2f7e7ec098030360a090d68353f872022cde5c071dac363c9fc7f7164ecf6185ad80022043b27363000450873ac21c001cfbee6a6cd4b9d6a6c76690ce26b377b172a2f73c00cb9800722815cf56c9b82d1cf000, 0x114cf2cd624d6a74c089e818e5d4c5ce92e6001cfbee7225cc0a08a6a67b055b3c23673dadba0b18211cf33c0001785a39e9d2e80003ee73ee44cc1f249ee780039173efb90c9732e8051341cfa3850c0186a5cab92ccae8, 0x6a789acda68b9ee087f9e85f73a45a0b864edc84d91fbd8e88003912e6d913ba0400650d9e353114050a6b5b742001cfbeec4966970a76a38d6c003ee7229d84b5d25eec0c121d16a6002cd51b1e2cf0003ee722e7da9973, 0x31426dd252cbd8e9c9311f71b3705a173000e7df739112c318a41e839e32dd2d372ea600ee1a156ae9c00001f9432071d1f74a001c88960bc21083d6c114536edba4000e45cfbee7422ad0c9ec2e6d913ba04006814a1b47, 0x9d32fc2abab0010a9f70342e6cd6c3b644ee81001e26b36c9cf53a14d1db04dfcc327ad2e7566d66498afeb2a56738a5ba90007a8e8fcc742001f739173e5cdb20034ee50d02a04742865d10f129acd5a9e26b36c9d3422f, 0x77a001cfbee23c982d7bbd000e45f739f1e2cdc4b219484904f92e174e78cd0980a42eaddb80323e47af4bb8778001cfbee7227c872219304cba8dcd639aee0003917dc6007889629ed38a9ded76e001cfb911702f87f926, 0x432b8520a4266eef1debbfa4200dd594f69cedef6cd947446ece3bc000e45cfbee56aa89d3896432b8520a42a4256c8f4d9c0046d19daf77e001c8b9f7dc600c597512ca895acd93b83fc0891bad2d5dde8031f497537d9c, 0x73e534452195c3891d48007dce444b173b9e9747b9cf2368e2c64d7420d9000001420840001736a6228a6b482e6001cf8342e6cd6c3b640069dd02353752865a533cb35748981d1778bdd81b53000e7dc8bee1e2e9cf1896, 0xfb919964ac8f2c000553d9485e4000f95f2c00ea53a6e64f605529c7be90bc7000e45cfbee2e67b2c33c418c7a0e7e235ca00c5e2601c4f17e8a33acb3595abc6000e7d72a774cc811732ec3eef1400126291619e2000, 0x46995d67a56a2cf600064b59eb3c002f7600c0981b05e7e6b4e42e0fc25ec1ac0c7bb035ea3d5000ec8fc3d4000fb9cfb913d1619303c717874c3a05502376c2f0b4a6ef21e5af7fa2c0c2dc9c44d1332ba34ac935810bd2, 0x285d1d4bc6c487a2c35850aa74c1d0034ee8113320f3eef49ec233471591e30007dc0d1342774085cd7bfd1e7ec098017b622c9d819ad41ac14e8835a401160614c38e55d38b58e83b1481e4fe3e86fef9a443cf5559dea, 0x73e318f4587c467a593a77408f600039f722fb9e3173796318f4587c4988cf49ec0068ceb2d6656af48003917dcf484b586b0a1541d0034c0f2eedd370bcf2c003917dc73d1c586b0b5901d233006f480039f7220d1f7173, 0xad8dc8630b89d2f68004bf7a4f600039173e909e92197a4001cfbee16862c5c5a2a6e9a1e900073efb9c8ae55fa7b04b36430cf1ac325d39f76db2000068e7dc8bc67a5f45ec586b0a7b01d6244eeb85026263d4f1800391, 0x482685f3000a917e87dbe4000e7dc8bee3e439170a192ea6026e3577c4001cf9b47bcde9f00fa7c2002a554c5c2f80003911a42980a05e10841eb63de000e45cfaab56a5b44b2191567b172afd6c8498450ff6e0f6042107, 0x7f8535b911c5c2d5df78007dc2d0c5da07f8001c8bee73e25865bfb544d5e6c8117f6001c89a12381d047bfb000e7df739112c32d215217c4ef5f33f0000e45cfbee12c32c2f0b4a42601f13bd7ccfbc0039112cf90de8a6, 0x46863bc9a7f031f31f83dd4588a99341c667fbd1ae7917a9891bcdd4c40001a18ef27dfd4c7ccf069ffea0187e09442140154c351f80007686dfb7401001dfcc77d4f50a6126190724fc0003ee722e7df78967e0211fd98b, 0xb57860380009412024000c96120240007dce45cf83412c905214300d4b91742f4469ac4e718ef27dfd4c7ccf069fc0c7d430c32d468fa3d2d39ab3ef9c8fec9b25dac0989c7870d73004f10c5263935310000d4b91742f4, 0x531e0e04064817ae5ecc080001935c97c2edd43dd409806049da7c2d841de05800011dda0480073e63bc9f7f5309ffea018170b8e07822f88e3fa32461a80dfd440854da2e0b1550ba9a661c08000e3c1138776610a04000, 0x5c8ba17a31b860259ed59a469ac4e716031de4fe67834fe5b4659f0556ad54692611552d70be1484905ec18c2413c9315f3c4c1209b2cf4bbaee5a3e016a298975c6ae14869ba9a80e0c247c08e964c600e4d18b01c0077f, 0x3e01784210726e9783a0b8343365514070000d3c9b29802f84003ee068e7dc886a5c8ba17a31b12d0c0b6ab5556f6acd1f01966191a6b139c58203e24b0cf2d708740743de6bcda2c8630ba3d87c2f2c0039f722fb81a06a, 0x9c852a0c8000d4b91742f417a3173de4ddc5050001203193ca7c1538240001a561bcc4da088007dce7dc889648290865d9a30c7c0692a277b365a75212a7038a503a7c0f12080009ae4807bbabb0b038003ee73ee444b0cb, 0x722a886909b00948893800f940100200000249c97935008758642439b20100039f722fb81a096b34618f80cb80e90920c108321d01d1a130054dab34eadb0389b337be701c003ee73ee44c30963e0f127492082304a0a4b4, 0x7dce7d72afd1fe46c08ddbc469749a800068fb9cfb91796c6c352e45d0bd146896861668f8186469f30c727fd63e0ce71607c301cde85535e4dde24117c03707d1e9968ff12f4144baf184558718c7c9d01278244bc003ee, 0x51a25a6c2382c973c453ab6e566ca9a9a45f7cf81cf226d03b40f04ac3c1462c10c9bb8898e5c61d75607a4a82000325b6e6b58db33b36820000044bc81c001cfae54326f4d7d4c80e001c8bee12ce9e6c2382c94dd21800, 0x26e90e0396039dac51a1734bac859189682073c631483d173dd2d1f1150505f56c535040001e0e070500039173efb81a4300d4b91742f46364bde58ab3d8b957e93748701cb01ced63acb59eb44685cc7ba5d35e86590b23, 0x780300600008185e564a4b180300000697e90400039f7220d1f73cb25e7b09bae55fa2ad0c86a5c8ba17a31b86090e0396039dac51a4101376c6cda3a114d91b2000068fb9cfb916361a9722e85e90c097bcb1567b172afd, 0x5cabf5ed13526e90c9780073ee441a31b12d0c0352e45d0bd1e592f1567b172afd26e4d521b6480ff10b007039ced3589dad65acf5a73618070497800011dcfe200ce6d0413feb97da5dd49bb400bfab9e73dfa45409e3aa, 0x50073b591dad663035a3640000d3e20707683fc932774cc07387c5943e1c742cc43645e72a86149600395e3a2f2001c8b9f7dc2e05f0961e2154b6d6b9b64e055d9abd68cc9a8007dce7dc8b1b12c4bd1995fb3501c559ec, 0x687b001a3312d73c7f8ab9d25b66c2774cc810afc30f881c1da24b6c8ea8e71b07967df2b9da43e08ded3cd8901642c800d0b8fd9dbda0001281182300016ae9bcb0000d358eb23b5acf9b6b47540001a7c40e0ed0e0950, 0x7cb07c00773fa107800034722fb9340963154dc4da2f4ee999021b07c892ca59693ee3260c8aed8a5e74be4f1b06e5b13d95a8366629b90003dc572bc832003e50c919200064998137368648009633e07da4b000fb9c8b9f, 0x7ae5f0dc8000c85f201f3a00bcf140c0c610c1d5f97c00019201f3a00bcf35b02438f02dac6b9f846579b40183c55d40f41fe8a0400064d725f201a02f84a5818fed0ef00c007cee77e8f9d2e3f88090f9c1e36df5924957, 0x4d0cd4c53a4b9e49a9b935be42d28c9e81fe870b9d4c0b26e41a98831dd9422e97d2aaf0dd189d8b93e01eb92d902c000706d3f3cb61a72637ccb60000c901207c030000d2187de36c6e4e76b1d65acf5a7d683e71fd2b69, 0xe0f36872e9648003ea27f4ea9d4000096486e4003ee722e7cf426812c62801a33b9e49a9b8ff2be8710ca7740847c2c9b906a620c776508ba5d789897ef03d25059000fb9c8b9f12cc6c978034676690c91f2bed1ecd89b, 0x7f3ad0caeb37efac8701cee8254613000ee7d9614993700e4f61bc97f2fe4000345ccbc60dbf7832cb362f41c9e4eab6a8f51b95e12000c96a3d4780073e0d1c8bee4ee811d08b41570c34b6973729d51da721922bbe2364, 0x1b05e42c800722fb81a27740909822f9374226d1da730a8325e73d3849d2fff2727f30074ac275e70ad79800ecbed1eb990856003b9fdd84e002137ccefe63978a9850265607c26000e45f703474226e1823b4e632612765, 0x56ad127e6000224bc0039f722fb81a096860c6c978034ee8cc8f95f4085cecd3474322acf6335b369a11789b314872e7ba424c3fe9bd192da4d4f45f29b02d205859638c92130455e7f313feb1f06bc4e73d97c892df0af0, 0x1f47a5925851fef61bd12f000e44933c4b0a53d9200073ee45f70743e4619198bcbd93555aaf3000fb9cfb9130c534f18f112c4bc0194fb0e7a50803ac4c865de33719617883d6caf2ad4978007dce45cf9864662f2b32a2, 0x816001cfbee7223c5d39e329aa886909b77adea910037563e8a7d9f474742b3bbf000fb9c8b9f3c653478aa21a4ad44dbbfa44478b89cd1788ce7e344023801bd000722e7ca69e31e2258c312f18c7c83a2f300653f132e5, 0x2f24486c20d35b0b3e6080dba966921401f75b61600006909a1627f858001cfb91069371258be174f92921361f75b61600084c1c3c7c26000048763b408bf581afde84c001cf8b41717ca12000722534981432beef1dfd66, 0x168b3e74e5740a0722dc7b0b014744051000e45f70341369a0c53a445e25a180c9858d9194c2e84dcd8c73e16520001a39f769f31fcfc93b4f37e7309e750b5e100a1f303e170000b5d6a16800722e7e6e0be7c892e0c8ae, 0x85800214880f99f3ba4ee00b0001f703473ee442c97329e9dd0200329acd7bfa980309ffea7ccf0663a186b139cf846a2a63c63c44b51b4327b2cda681366290e52cbd8e92a612629047de28533d4b9978d98be4f90ee811, 0x66a5cca780381746d0cd9b1377b08fa2f8493705f268314e90f19eca5849acc0114865210e2774cc81194ab20565a556051a987dd1dc266c516a148580382a32bc2c33918c4806888f83e8a0e00a20032599c3380002d627, 0x4cc8115902b5588ecfbb620d0c8194e40d0d11e256cbcae07146ee28b57e8c4931aa615049b2900053d3ba044cc7ddb11e31e23e590509c8132765989caf1680e3290000d207bdf3e81a0003ee722e7c1a05925e53478896, 0x7fa017610e5527cf0603dd5f4a4c0000cf769e1fa7dc358ed227000862a061d800d84e994c1ad20aa59da1ac86200207bf74950bc000343c63c592b201f3903437419924e8cfd6da487107c800722e7ca6c249b82f8a7a77, 0x9b82faf9268314e90f19eca5849acc011486590a421c860144e76b1d65acf5a3291923e601c2f0d07d39da4a80c0161df3c7d500962a0d80af714981702e001499054f0a4c0044e019d95fa6b9527f6ff3a930000335cfc1, 0xd0da6765b59d2aaf33304e670ca4006c5e3f93db5e64ca6d034336509da2da804e001ceb5b7cec1cca4000348587b6130f9001f30e184f0a2001cfb91068fb82c8f125e258a6b352e653c01c0ba36866cd89bbd847d17c24, 0x9c05c006c5c9ece19ce66dc8d4000277408998fbb5a652db742e3f7b5a65a83684e2d5194800d8bc7f2764f6a994d9fb40d14d50006c5e3f93b27b386739c5aa000d18d519fe426a00013ba044cc7ddad644652f7d92e40, 0x12c7c288007dce45cf8340b23c49789629acd4b994f00702e8da19b3626ef611f45f0926e0bebe49a0c53a43c67b296126b30045219484389dd3320402e8450a70f3ee0c1ad43d8901447cb290f66e614979d2aaf1a804f, 0x45e26cc521ca597b1d212629047ecc0118493705f5f202ea974b6976d8144dca71d0b8fded35467f94d9ce67cac3e508b1f15d36815ab188f12849ba6f9c24b07017000d926431f000fbacda2f4d1c3cfb9c36dc3e47c800, 0xb2f78690a60286acde89697e684c60ab30047e9091ebd86099751b9ac7344980073ee45f73de14c6acde8963220448dd3774a5d497059000fb9cfb9106825a180591e278ca692f2e6cd4a78034ef02d02266a36866cda68, 0x3307c93011e2e30b00039f7dce447c8034de3e8c018a17c2e0de8f10aa5b4d31afad66329025d5c27c994cdc39eef5b2800a3b67093329000e45f739f300628058be1702588f26002e4d4c151b43224e8e0f9000e7df7391, 0x8124141a9adfbc5e836fec0da001cfaf4642c8c5c0fb51b05300adb89e001cfb917dc53ca68f117c2e07d1a1be06611d59f89c001f73912947429043d000e45f739f14c660f942c0069bc7d59fa41aee16000722fb9cf8a6, 0x89f807e64098a40001a409327ad07deb339daca0480073e0d0352e45d0bd190b2317113d6dfc60da0fa0a332024ed2048000681b7e37a361be4fd386a5c8ba17a3cd803af41f15ddc5c7f3de4e0c20f8007c6f46c37c9fa7, 0x9c93fbe66b430dace966b22c073a33000c96b31660000d4b91742f451b8067f0d5b467105a98e4ff73a298f41759e7274548ca00073ec78a80001a7c4f989ff58f83f74f84e7453000e7c352e45d0bd0018fa1712c67c28d, 0x73efb81a0be17025a1800b3146007c8030d43e937ae45faba17a365196ef4d09f20e82987f42c87b4822708a11e6d0b46bb3e159dd02382c848229465be71980be01b626191a4e4f983b89b5601f2001c883412d0c06aacc, 0x18c5d09c11eb9ee09e30bc4bacb13bce6408ca99500073ee44ba0c6290228f400f1c42f85c4dc29a2595ad9d1567b26dc52000e45f70c62e802cc597501ec00c00f99b8d94078007dce7dc8ab5300ef4ee1e86aed9400391, 0x1c42f85c1ec9b714be8bc5e7e6b506b00624c141a8452afd05813112e831a6e14dbb6179aeb2a0061a92eae45d0bd190b238cab6f11c0764519400174029c0f409ed56d1940039f722fb8a688a01f76c1a845622520f40e2, 0xe441a39f7dd14b9f9ad41ac018930506a114abf41623f44ba0c6290228f400f1c42f85c4dc29a2acf64db8ca8fe3385b3efa05331ff4eecc52e46500000575a6d4b96712e00089912c17467000e45cf8ab290228f400f, 0x4db1a4003917dce7c4514d3d1674a400f1c49700193823d892340007220d1cfbee290228f400f1c42f85c0c62e85366e452fa3cfd88b12600c15069ad06a114abf418cb674f71d39b719d1f85b3efa05331ff4eecc52e465, 0x4ee47933624e1ecb8c15195be6181dcd588c06a368000940ec1d8007220d1cfbee114534f459d12dcfcd6a0d600c498283508a55fa0b113a67b8a400f1c42f85c0c62e919d1f85b3efa05331ff4eecc52e46b000e7df70fd, 0x170318ba0148d71b41b44c9aa0ed1a2df8d6001cfb91114520f400f29b676348031c447b1218265c9dd330966042f85c0c62e805236c4ce1e0ed6fc6d000fb9c8b9f114534f459d12cc08e99ee8ca520078e218c5d00a003, 0x622c498130060a834d683508a55fa0c686627fe3480323d89197182a3261a35cd646995d6fc6d03511a228a08d00022644b1411b4003ee73ee44a41e811403c7114db3b1a40191ec4860a8c98665c259813123a67ba328be, 0x773580d4450ac7ddcc26635e9de3680073ee44a408a3d003c7111e18c5d0c114302f88f9fb11624c0182a0d35a0d422957e82ca99632b9cd1ac003ee7220d1cfc65290228f400f1c42f85c0c62e85340a59d3dc74c4b73f, 0x64411636800722e7ca408a3d003c7146878a7b055c65170bd1742e40d447a35d198da6198110723f1c23680072225a6ab5d2db1c00039173e520451e801e3897a2e85c81a88f05b8d0f14f60ab8ca318ba014a32f816f986, 0x6a72022ae038e55dac7416551d73ce7b2331d8000612359373d6e28ea001cfb91068fb8a408a3d003c7105b170318ba14d0291b787a664ee3f6348c13a176e7305e4ba618f3ba2a324e0a21ed0773691d311624c0182835, 0x1e7a0a40c62e85344570f4cc9dc7ec691827423b3022a736a3daa28ec001f739173e7a0e7ddbbda9763d80073ee45f714d11403ca41e8e1e9993bc69bb61787e9d01823885c0c62e8050f683b9b48eb9fb12600c15069ad, 0x78a2ae328c62e80517a2e85c81a88f47d8d7465f043830c069a24d656ac096fab63eee61331af4ef200003ee65c2f2cc47d000e45cfbee290228f400f1c416e343c58db1d97a2e85c81a88f32e1796623680073efb9c8c65, 0x1fb1a4609d0bb71282f25d052d766d47b35ea8b9fb11624c098030541a6b41a9c808ab80e39576b1d05954848eb9e73d9198da0001a06a5c8ba17a17429a0525c4e6644618f3ba2908001cfb918da520451e801e3882dc68, 0x8ca5340186a1fb1a5720c13a176d7405e4babd1aec765b6a6b11c0790054d75cda5451d8000015d6abaffaeb000c458930060a0d591045900001cfbee722520451e801e38a343c51571945c0c62e85342dc6d901c3d33277, 0x2e897001938b3188cc30bc65939a4300008a71e4276531ce3f5c8706d3054be485001f1bd1b0d90800083c7023f1c00039173e520451e801e38a3b11e8fb1d8003ee722e7c631481147a0078e217c5d05c46d8991a1e28ab, 0xe7ec45eab12600c15069ad06a11642957e82ca93b4696569de73486408cb19893639346244489917c7d4ab2a001210c75e5b268ee45800c9ce70d1c89000bdd88b12600c141ab9a08b2200039173efb8a408a3d003c710c6, 0x1c42f85c0c62e8536343c58db1323b32a0061a87ec695c8304e85db5d13982f25d5e8618f3c5fc47466401539b51ec10b2a000e45cfbee0691d8a408a3d003c7146878a7b055a198ca2f85c0c62e85340a11e8d7464c3470, 0x722e7ca408a3d003c7114d655f444b5db8ca00c8f13802eca80039173efba32b2afa241dd3896290228f400f1c4318ba14d1fa3e8a9c6818336a3daa28ca001cfbee7226bc7d1d0a3b1a00039f7dce441a465290228f400f, 0xb3c3d800001732864ebd1f0824def914d3ae001076a51e68ccafc651e6001076a5470a88b23991e71ad0cdec114536cc56539a3cc005eb1e2536a5d662871ac0018254483879ea58ca7366acd625a3cc0016447146632800, 0x18336a3daa201e001c894d11447c6d138c2c3cc007ca1b4368003995443cc6d1e61ed3566b12d1b400000b991e63696d20ed4a8e15116453257ceb8f626f7c68f89d3adcba6e12d1ec00000a0ed4a3c44ad5596bcb8208f6, 0x29b883798462ac632287e66075d07000ee71b8eb8005030ecd6f3a018a5818bfa05e10c7b00001e534455cfb0c61879800722e7df717429a228631483d003c7132a326bdc4b45220ee9cb6d9dbb6155e28f30063f4a9c68, 0xc47618f3a0e001213c9fa7f47f18c98f60d06554c1ad862664fb296d7b05ccc8001501a9722e85e80510767bcf41856d08d62993b2271f6841f5643173ae664cc800ee71a98b800012c5d8a00009423446800012c516d000, 0x54400d729ec1568642f0b4f8deea4206df4664c352e45d0bd190b232e80516dacc09679f81d3fbe7a041f056f85f01990698971f0d6bb44129b072a964d65420bb170f8c18f6827d0d339b7027000027b4b170000d0a688a, 0xa3f4de6d24f35e838138e5c02c639b7aafd87694639400c585ece7a1ec61034027001213d1fc6f85f01990693066b7c3209cf39ee0baa0630001c8bee12c6605343da986bcda6bbbe022ab3a382c94dc72800722e7c1a2f7, 0x8f45140003435a030352e45d0bd0c31e740f9e73db4d28bb898ad1caa3915440e5000fb9cfb9106800ca688a016bdc4b5db4ba17a42793f4ff1bdd06df4664c352e45d0bd0079740296750c9ec5cb672f68c13a0591510c9, 0xbc2d0352e45d0bd190b2301e5d371315c9b93f22861403b143f330cf30f95014549f4887d05b87b05109027000e449316430b59d2ea12000fb9c8e33c846604d945ae8848e82159dc83aecb5228a00331e328a883800773, 0xf8409f3d861306b6846b14c881f5641d704e0001a39173e050c994d11402d7b896bb609d708f3333f1bdd054e76f3a427a37b3f0834fc56649b1832c45166b7c3417086e4bc9fa72f0eb89db851caccca81db15004401a5d, 0x942304600073f48a900fa3ae001c8b9f7dc2582a9ec78f4dcf81649b2514003910065344500b5ee25aeda5d0bc03c138550754deb396404e001c894d11402d7b896bb7f1bdd484f4664c352e45d0bd00a0f33321539dbd9, 0xe76b85ecbcef84cc834fc560ca2cd6f8682e9b0a82c401810df8c147245e1ca3ae276e14729d73313705f21043f8383eac887d8345488c62757e62c7e424a115402d138886ed691d1cd54138000942704e000ee720909000, 0xdc5bcb3daa9568ae8728000d4b91742f4c9fc7f7164ecf6184548007dce7dc88340d4b91742f4642c8c0180f2e85340a08a326bdfe37a3017213dd096f2776fd38b40bc97413a3a2d054d559451e75a0cc9645441507e904, 0xeffac7bc2467e0350e73c17c892da784826cb3d0ad614d83ec15c555080002d5d84d8000c68ba42a0001a7de36c1b7eb41f4246543d07a0000d0387d63b43d9da06836c65509000002664cc800dc43959decbcc266400061, 0x425cd95400073e0d1427ced84e9bc9ae12e85340a08af85cda00a1220b07bea6b1ff8788e77417c892c241361b2b3f26e4f4d897c6282bac31547da8b000e7c1a2e12e85340a08ae75cec342e3f88e3c1a905fbc1e8d6fd4, 0xed8c4c001552aef30efbf4f27f08cafc881bcd9efc284a21939dac4102017ab1df001cec74b895880001a0a904e35c8a7c9f88d9142070e6c639da1da5160014228b5310c7bfaa95080001a045facaa39b035552003e2364, 0x2b0ed082ba8fb5f9f9db96194260007730108b0ac3b0758540ac000e96fb7a67c53f22600005a0ca1940040ad68fca02bd0d87a9df3c257b8f0f59898d65b7f57865627ad96574d843ab7b6065001a9fbe870597e3e116ad, 0xf83f6ff38ca000fe5dceb95306b79e3f50eea304c077001dcdc03931a21dc001df80a061068651947239b76b83c6b35cbb4627b09248770ca0002d7a662600032a0d80af31460d17027744c73bf9c32800773e6c0304c083, 0x38ee9802ec2f9dcf206bf50caf2a0aa4c0ca001d3005e78777e7065eacfa1621f40ca000329ad530fe5dc87700bcec651ac518345fa9df0ca003b99df3be0000485af3477c003f9773ae54c28cff2fd5ee7931a20035ca96, 0xe76775950646ab03cc71950ca003b9fc4852d55c0aa6391f439b355001dcfe3064f887e614b30f7bcdbdaa496aa00004064853013d6c0c82f04d980000cbcef5cb13f26fd206314654003fcbcde70c50002c157eb8d89800, 0x1940001a7c9508b54c704584c1957000c42c6b5c39c7390775ebb080ee003e48650ca000328770ca000650d100a1dc3b8007f2ee4650053bbcf1fabe88407d1f50d1000ee5fca9835bcec651dd358a3068bf53be32800065, 0x1d3015f60ca000e441a0890e0228a6d682c825a186c531dd9422c2626c73a0a2e068d900651c86c8344d297735a6d862805526262b0d8b3880b62a8980001c39e17700a34400045eca638387367544592cbb4530314e05c8, 0xe77f7615f4f1d22080038070c55fe17defd7e4e07c1ce77f30c9eb4105f74666b33b70af59402ff7ab46a24cf14e48e3082000fe7e70588563282c000ecbe4fe430710064fe673a80c92802fce38e654336e0f9f009bfa8c, 0x1d235bc59db54ceb9e0e4e7c655430a5933220b3de4f62ab4a8a528b161f8d602d8e477c0003406a1b4661ced621e89f6b43580000413e27c003598ccd65ab49f000c964f866000ee620841000700e18abfc2fbdfae07882, 0x5c8ba17a3216461873d9995161dd692d91d4261421df0ee001c8b9f0690a5fcfc20b1ceb9a0a8168178ba014f99ad359eb239c92d70cdc17cf93e4880f2600d0825d0d4b91742f41150af6ec17089004ed2bd20af94760e8, 0x2e82d00a0030bcb84eb9989b82f92e82701ea1214bf93bff3be6f3a54dcd0ef800012c644c00073efb9c88032e854d5588a29a03c4b5db168178a2d685440511d1682c83f5709d7331371080be2094dc79a5d8602a41386a, 0xc9a5d155d685440511d1682c83f5709d73313708243015209c352e45d0bd190b235ae35cef98eecb09898c1485e819458ea11a1f571c464943d20d9df001d975cb0971fd180abf3516001f718e818fd00a815000fb9c8b9f, 0x3ae6626e0be2083cd2ec3004e1a9722e85e8c8591877c9d9362a6e2cf39e84c1dff930354213131cc4d5fc263f3f10ef4141e863d034d653a1dc0039f7dce441a07712c5340788abb62d0019530bc51479e4e8a99e56d644, 0x9f092c0ca8d39d05358eb2d67ad142136598aa6214de1b8f80ef070d721f70760668a1dc0040331ec8b9b1de00063a14822e6307cc78007dce45cf8342e800ca9aab11453407896bb62d02f145ad0a880a23a2d05907eae1, 0x73443e184030d10bf2764d6c9ae468a4a3e868a017417d4d61c513c42c77c003ee7220d1cf8032e854d5588a29a03c4b5db168178a2d685440511d1682c83f5709d7331371080be2083cd2ec3004e1a9722e85e8c8591877, 0x55364c7717e3be50a95f3675510bee18f4c61f6bb877000093b298e285cdbee1da769078db1c72aef943217cd72f5ca1000048333b2b9a21f93b26942345d05efb580c84f35c8d141afa9629420000d0c776590909822c88, 0x28a00062095b283f4003ee7220d1cf80355654cb423a12d0c01386a5c8ba17a32164603cba14d02822aed8b40bc974a28f3ad0591510fd208b84eb9989b82f83bbe4a917e8e7414032a3758eb240c71359cd6b4bad172a84, 0xdbab5e00e4e17548c7d8ccadc1dc003917dc0d0019202e862cbacdc0e8bf8352e45d0bd190b2302863bb284584d05130b1c3bc1c35ca8b26cb3167d6e81ca3415c600fb83b03345516001f7548bf45f8e2145516003e50fd, 0x1142d0c5ddb148001f739106825a180a904e00c0797429a0504523a2d054d558773165d57f18a77a3e4524dcb3a979f14d90e8e802f25d2c83cd45f93509f30404297f3f275a7c2d661635973a39dcd1f224b1aea9be6c2b]
private def sub_c_0_6 : List Nat := [0x17c3e66e1d7330c64003917dc5d0a688a0bc211545db9b862d898007223183a08f550001c8bee12ca100794d028229de89bbb675c2f29d0000d358eb20f5acf5a28b000aa01a87a0f4001cf94d114b850cd9d508001f714d, 0x6540001a7931010a5fcfc9d69f086beb30b1acb9d1cee68a9be6c2bdbab5e00e4e17431691d60198ca8003ee068e444b313148a103b8270065d0a681411576cebb153314a26e0fb198842b6b15000e7df73912e8051f20b8, 0x1e1e8404297f3f27e1058e75cd06baa6f9b0af6ec175af004ed64e20a2e8763e50c2667c59dbcf39edf1ade10405d8a9751f3371950745bc0001a3ee722e7e1807ad69acf591ce0285d4c53e211f4812e9e96543ece2523, 0xcf499fbfa98f99e0c54b3332bfbd2dbd9654ca8006b93f31546619765546995000d727a9784736540032599732e00062a5fac148c7db150000d1f739104e25989c30516738ba01414892c01a84633e4c3b8a90d4b91742f4, 0x6270c1459ce6321a9722e85e8b7be62cc02e4d8244534fff50ba01414892c3b8a929a228baafe315372ced20550b3cf4a5d4d814e30315c9d9362a131cf2b69956448061f56d00006993a2a679fa89fc352e45d0bd326ee2, 0xada37146e01632002f9d3f1f6c540039f722fb86e1e9192b78000347dce45cfc3004ea2ce7096148a103b86a5c8ba17a0032e805189b195bdf309b2cc5b475ccc4dc42136ab68dc51b8056d000068fb9c8b9f04e00c4b284, 0x62a0458cfcc6548401d4e9240d567f6011ab38a588cc53a0000a3152e8a34b04f2a992e06ab55000fb80a08aace591955744685818e32a0000d1f7186288c7195000068e45cf9740284d9663193d3806a6160632001cfcda, 0x54df3615edd82ec1c2240157a3d074e79cf7819e0f8a69ab20bd605590001c8896369aee9b9262c959d6d0007dce7dc883486009d459ce12c291420770d4b91742f400603cba14d0282294eada30041eed9d74ba6616f59c, 0x29a7c0b21759b81d1fdba024119879d9d314a1054cfec023b96442659e1209b7d44ff14d365601e814f3cc54c9c2516aa5f63381a4607d4d8003e30648530104a2d582ec6400034f262a7e6080852fe7e4fc21ae1639d734, 0x7dce444b11f270b22f908a0285368e26831576d6400073efb9c88be17047c499353048ccd0d1c330b200039f7dce441a0270d4b91742f412c2921828b39c00d4e9b401e1df5d88a29559d511740286bd6d1804963e57f3ef, 0xfb919b16cf6b577164d62c001f72334699e73df7f31de254f2985c61a39db1632ae5bf7a6562c00300ac86fe00cdeb2a654001c8b9fc0225a8d8ab59000d7eb2a356051ef3d26badfc003ee7235328e14a3315b595000, 0x282294e94ad766d0d7d675b4591511755fc628c00f99b87c1f7bfb4961d1d00f324119936160a388d1317cc5909b0003eec02c597a2e85c81a919ac85900001a3eec02a36f99366548cd1a316fa89fc30a67c9b9eb71316, 0x7dce7c4b0a45081de180270d4b91742f400603cba14d028229459ce4d8304e826f19376c2f25da4559c7d1645454dcd7b156ab3fb008d59633c87da6c000e7df739186009d459ce12c291420770d4b91742f400603cba14d, 0x6540001a18eecb098229de0e1ae56d73686460cfa679cf7d04d41196b0c5800034ecbae43804531dcc4ed3b436d0787a15757b9e73df41232b68000347229b3b287712c09c352e45d0bd0018171e679c3a03aae8a7400391, 0x6270518980031eb696d00073fd961806a5c8ba17a0032e805166017c023716f4fe62d47195355000ca8c7ada6540001a045eca638352e45d0bd39b3641e99e73dc544c99396abfd809d2cfa73b1a3d047abea5f4b140620d, 0x12ca11aa98e0d4b91742f4626b22f9add4c90bdfe8941ebf3b5c8817d7ce9c78ed818f0564b130000d1c8b9f7dc9b0c706a5c8ba17a25230c09c3b896508d57b2c26148c859180301e5347d2e53d2b7ad49f0ae460130964, 0x1e99e73dc54c9cc4dbfe01a38b796d000069b8a18765e6cd90c7014096b76178f5e8276dfefcee742044a5f3bfcb783f45c6fe003b2eb971e205f58ed818f0564881000e46180274d9d956d7366c83d33cc54c9d9ed8b077, 0x5e99e73d9a853cda4d40007dc0d1cfb914d9d944b2840ee1a9722e85e800cba08a53ab6a7f1201b83dc60e01b3879c6dcd60e8a74007ca3d036e728db000e441387712ca1136355ecb0c0352e45d0bd00181462cb6b9b364, 0x1303716f4f2a3877b5c9a80c260f2764de6c45b98a9880ab695ef4122260c00034f40b680039f1b83700006a5c8ba17a28d08bd96f9ac83bdae4d40613079379b116dc44c54c67a5c7fd44c2bf13000022f6531c1a9722e8, 0x77aa895addbad0975365670ee001c883a4d80013676531c44d4207704e1a9722e85e800ca6814114a7546a34b9e60d665f3626b7afd35520f488c18007dc601aa80073e3e9898000d4b91742f431c8d146845eca00cba014, 0x7999edd63d41eab32c5cb8c384a9d800073ef81d6000606c01817d1e74e2b6a3a8001582f2b81712000c1a9d6fed3a9bce22b4e06f2b860000d09b381000e45e3b7f000e443a29d000e442a98300000c0794d11444c3b983, 0x1ea3d33db8600009c3b974007f4454b02600c4982f3f35a7217003508a71dac363148534455db0bc9740a4b191003eb3b861e720188a0d2afd0481fe12f703242bd50d4b91742f4712d994aa912b4da7275377505f0309af, 0x22f40003917dc661e3800722fb8e83c3000e7dc89e9760001c8a104200003b8a904ec098031260bcfcd69c85c00d4229c76b0d8c0a174148534455db0bd2c6440034ba834abf41623f4407d6770c3ce403b01b8d38d7cb8, 0x2eafb4000a45082a413877604c0189305e7e6b4e42e006a114e3b586c7f440180f2e85340a08abb61792ecb1910e190826c760f0e1ed9c78ef42714e97cefb1c3000068fb87ebec001f289b1c91fa3f40039f156f9c0039f, 0x5d0bd0ba0141143cc47ce9900975f6567713388e215a51ef1eca1e05989868e41b000e4512413000c4be8b8180b6520500006872602800625f44ba0144d8ec047ce987a179e3cb19c5221f63f2000fb9cf9f03e0001c8bee, 0x70306c0000370cbf9f68a415209c3bb02600c4982f3f35a7217003508a71dac3632e85364440a9c4a7609c1b8360003bc8801e00c54827604c0189305e7e6b4e42e006a114e3b586c6a10523867dabf8a69f07e5f44352e4, 0x5fc7c1f941b1b935e1048881538a67bc753a710ad28f1e704eca1e0900b3130d1c70c000ba0149632b4da420000e19f68a45082a413877604c0189305e7e6b4e42e006a114e3b586c7f440197402906e5885e368aa29fce2, 0x862001f76b5850001f726d84a0005a41b84167863c21000e44638c7000fb8c5c20000e7c5c41b000fb9c89d37e4000548270eec098031260bcfcd69c85c00d4229c76b0d8fe886a5c8ba17a00301e5d0a6814508291c33ed, 0x8a519609c6a8a4001f94282e80526f4df73d1a8000343f9194000037610c46e73f41a6b58031260a0d422957e82c47e886a5c8ba17a17429a050455869003d65c4d435ea340e4378230e0174520003d47a67b1ea001cfae5, 0x7e453609c6a8d400001c257e5cfd069ad600c498283508a55fa0b11fa21a9722e85e85d0a6814114e0602c65b2761b5dc801eb2e2358007e50a054b02600c4982f3f35a7217003508a71dac3630d4b91742f40065346e3b0, 0x390b801a84538ed61b180f2e8050453867e508629488962178a488f8a400001b8684afca1407704e03c454528d63dece3d018f3a5f6c52000fca140a9604c0189305e7e6b4e42e006a114e3b586c600e35cdf8d484235800, 0x2e822a1080f7e51b658c8884a834abf416221a9722e85e8535f6b9e42031ece0dc8d5196c34e61eb1a8003f201e22847c6e7db67863c70000e45cf8be8dc0002f14911f1b4003ee4ed1ac000a904e1dd81300624c179f9ad, 0xb0c37218bb09003d65c4e635f1ce914769aa8fd1f261a3812e22c440511d80017429a0514681c8231161c02e8ec001c8b9f3e51cc003ee73e9712e0000071c12e87715209d81300624c179f9ad390b801a84538ed61b1814, 0x35f46e3f00006879e3e0001b90c5d81f09c91e80045215209c3bb02600c4982f3f35a7217003508a71dac36341a55fa0b11fa21a9722e85e800c0797429a050454288d6fca12c218db2c6444704bb1aa74cdf7a1196ce25c, 0x482468dbb3924000014509530d7ebb90c5d04551ca36f1df3ce61b7236ce48e000fb860c8d000e45cf8db1b6001c894a90c000ba01430d1f232d1c78e91e711ed40d2080003440c8180017429a0506e4318f52e0c347c, 0x624c0854b0060bcfcd69c85c00d4229c76b0d8e3b28414803e368f390120801b1141a55fa08f58fd148ba14d02822aa6486d772391a4909cd391e3b9e9247c047cd55fd250364458880a22900089718817494000e44d5492, 0x390b801a84538ed61b18142e829007c6d96322188a0d2afd04798f50065344559d81436e7112042139a4d8000285d236cb1910c48a6bc773d48847c985fc9112ed93815344e249a000fb937c980001a9722e85e809c3bfd1, 0xeec098031260bcfcd69c85c00d4229c76b0d8d06957e82c47e886a5c8ba17a00301e5d0a68141143ce36c801eb1fa4145259812e1c03b3dab6e4d49b7cebf86dddb4bb242ce4e67871480007715209d81300624c179f9ad, 0x624c179f9ad390b801a84538ed61b1fd12e85363b0a48a460e4129d93a5267138180b02a4f4888a4001f739193d278000553a745a4f0002e85340a4b19352227140a93a001c8a41934001c8b9f3d920800476148a1054827, 0x61a9722e85e81dfe8827152c098031260bcfcd69c85c00d4229c76b0d8c524761e720188a0d2afd047ac7e8daa100a49d9366be3e54c936001897d12e8534c1c8253b274a4ce27030160549e9111d8000a904e1dd81300, 0x3281a2023e0ad26c0017411436e4859c9ccf0e4e800006534452febb69740786a5c8ba17a077fa209c54b02600c4982f3f35a7217003508a71dac3631491d879c80622834abf411eb1f8ba01435f01e5c47c92101c0000f, 0x66c003b9c4d89a001c8b9f688d100044b86e1b24e80001e00c352e45d0bd03bfd104e2a581300624c179f9ad390b801a84538ed61b18a48ec3ce4031141a55fa08f58fd1b62917429a22a4dbe75fd76d2ec0793b196694e2, 0x8ec05236c9b73c23d2e86a5c8ba17a7d11e720188a0d2afd047ac7e508f1e1eb868a5b14ba08a7cebfa03cdfa45196484b893a1591f2db0b723a312346880a22208689a6f19b07e74db0be707d11b8183e800c978db33b36, 0xe7e6b4e42e006a114e3b586c6834abf41623f44352e45d0bd00180f29a051420a48ec3ce36c801eb1fa4dbc773d0f44787d3e0e80904e430d1f28e07d00000c0787715209d81300624c179f9ad390b801a84538ed61b18a4, 0x7e509610c708d537e74c6d4bae0602c657a12c6c325cb39222400f51b90c5d84b89cc6be39c9daab6a43f51c097110468289a93c94682700053445568bcc568468007e50a11a2619aa8f91f87e0002a413877604c0189305, 0x11efb44680004e03ca6814114fca38138b0c6183b87d6b6d1c3f000722e7cf307d000e44a187700003cba14d0282280186a5c8ba17a0271521dfe8f3f622c498130060a834d68353901157015738fd05ac3638a41f61446b, 0x5608740048243af52d0e3e48a874002d159b97a0380006883d07800e3e86dce21e5a2b35b56537f60001a38670c002f3d6226ce180009434f08da38007f6d594200073e4792e0007dc980798000fc09c0794d1143cc9c5db, 0x3e022ace98314809c0793865c60aed80b7da3ce8da5c0faa13e8f3f2f6c45eab12604c0182c7641a6b41a9c808b0317015738ff87a0b5869ed8e0561ec9fc7d662cfc9d95da3b867f794507ce41ef58156407c22876c157c, 0x5eff479fb11624c09803058ec9dd069ad06a811331c808ab80ab9c7e82d622936341fc7cfbc890b749113252cae03c0039173e89913000722228a6d860e85d273585659148003ee466c6e038007dc2f1580000fc53446c82, 0x4091aa385203106274bc7e0000d0e8c700000d0f546a0005344517378c6190e800069098520007dc9a0468007dc46c3f000722fb8e78270005344500f04e1f85208d30720acea1db9e61879ab0bb6dfc2f5214b8f1a03a5d, 0x30d1f232d1c9c51ce4d80001e09c4558543b1f10e8007e51da470009081179f9ad41a55fa0b0062203c4694d0282289c25c7528763f48e6914703bc7e00003c1398656114a47000908c00c7305622117b280f11a0512ea77, 0x5c327c003ee4711f80018e909d94520458dc1785a00f11a1f813974029cfd88b0060a834d695739071fa0ae06b11f80186a15297589ae46c6ba258af491123a74be7240fb27147387a876400f59373910e80001e234ba014, 0x114ea69121a1e6d21ad8776900010eca05eec498030506a8740046e16803c3f02729b1fa504d90064e12e11f6372800048443b280019384b805d0e80001e1fa370271691fa6c88d0282292eb132a759ef6c3d93f2800039f, 0x1144e1a435b0fb61a293f28ecd8f8fca06900025026c940001f9482307269d4f3f35abdd8031260bf443f0274ee8113320f3ee91244cd9a868e566657940001c8b9f790ea40039f524d6c0013843a1780788d0fc09ca6814, 0x937471cf2063da17e1c44210cd20000035efcfd069ad600c498283508a55fa0b1101e1f81397429a050455869003d67292097139243476000bdd8173f35ac018930506a114e3b5841a55fa09c85c0c450e85e16803c1394d, 0xbc875a41138fce89d4d22ad126cb6d2143a001cfa19936001c88047440002f0b401e234ba14d028bdfe8f3f622c498130060a834d68353901157015738fd05ac3480061a854a5d5c8d8d7448e5e91d8c347c8cae8a400f5, 0xbdcad65080323e971dc31b942000a680f8fc229a4482bdcad50e91304e1f9d15a053a5d189aab4d97b66d0f794200007c7e2268744682729a0504546dad023cb6a4f93526da4000722e7d27a4f00003c4687e04e5340a08a, 0x9420010e80f0fc09c4547e744d21bfd6994200d361539af59c7bb480012844521d01e09e3f07e744d21bfd6929a44e415a011a0512e11f636cb8c14d3a3861a50800114874078278fc1f9d13486ff5a4a6913905680c1c9f, 0x8da001a42f7605cfcd6b00624c141a84538ed60e42e043a03c139740281a854ae46c6ba256af491128e3688f8ece7a32cde11e001a417429afca4129d81537a518007dadfe5100043a03c468270291b447c6e49f27e4db1a, 0x904fc9a42f7605cfcd6b00624c141a84538ed6106957e8272170311fa28740794db4106e4734f6c771b27f1f3889592d64ede496535657946ab2f34a50004c56abfd94600000c768ec003956f18ec00000c6d8da003956f0, 0xe44f8ca900003c3f027115392c2b2e950002411837e41dc3ed1b94e0035d8f7943209f93485efcfd069ad600c498283508a55fa0b1101e2343f02729a0526b88f568aea36c7694a3ce4c52f3041decd4526b623c004a1, 0x306fc9a42f7605cfcd6b00624c141a84538ed6106957e8272170311fa22343f17429a05210498489239a7b6381593f8f8a9c9c3cd064a7b0b2a19718224134e8dd2f4b86d18d61e3da8f9662cfca20ae390a09530dc0d31a, 0x54adb159a7143cd0e52800e3e86d0f2b363400250c827e4d217bb02e7e6b58031260a0d4229c76b07217021d01e09ca688a4d823eb3b1ab412960dc7691d1b5b1aba152ad04780001e09e50a6c11423eb3a1d9455a54ec82, 0x4a4a6a7dd9a65c23c0034811f2ad7bf3f41a6b58031260a0d422957e82c440787e04e22a6bd676592b0002f7600c4982835e7e6b642bd56352ab62abc9560013ba047ab2a158c2395400252b1a579b16540004ee81159696, 0x892d3c10dc69b89494d5b1b34ee25600094328a413f2690bdd8173f35ac018930506a114e3b5841a55fa09c85c0c450e80f0fc09ca688aad223c01a7740899a55cac41e7dd225a08369724734f6c771b8fa1b4ac87b2b92a, 0x4ee8113320f3ef2b21024491cd3e055626c6d9b27b6934f2b0003485eec480788f4732853627740883f2ba663ef1c3e8c6a0072894ec82306fcb9fa0d35ac018283508a55fa0b1143a2343f0272e8536d041b4b816e4744c, 0x86f3580d437000004728e5000d217bb02e7e6b58031260a7217003508a71dac4a1841239b18a91e7209f914d65cd6ecd4b0001286514827e4d217bb02e7e6b58031260a0d4229c76b0834abf41390b8242b11fa2874a6a6c, 0x944a76411837e4c0b9f9ad600c141a84538ed6106957e82721704857aac450e88d0fc09cba14d0290824734f6c702b27f1f15393879b474189aa53d62489a06584529c8609965606340ad1d8e52411ca97adf1406d01dca9, 0x6c702ae364fe3e2a4e225ac9c9a92cca3bcd148c32b04a53932bb2c5595800780029a87650bf29050ded03485eec0b9f9ad600c49829c85c00d4229c76b106e47363152970c1d1bb3460a29000958d217bb1201e23d1cca1, 0x56b411a400001e41c2f41b840875b949b43a0000790729217a0db7311f27daba1d000e448e08f000534078270fc875a42f7fa3cfd88b12604c0182a0d35a0d4e40455c055ce3f416b1285f948211e8e656437b4106e4734f, 0x959d063ae79cf64648c800600c141acbb001208c1bf22612d55835ba372e40043753b3a658000fa3cfd8948e41a6b65095779d2b0000343b7284000343e92380000f29217883a1d6915b21ba9d9d31480039118d0dc002a2, 0x7dc8be6300001f1d4c347c6a7668a7cc100003e411837e51497bcace82c0188fd197200c352e45d0bd08ccb59011d4c347c6a7668a7cbc00003ec3ce46591d40006a5c8ba17a2f7605cfcd6b12976114e3b58600c14e42e0, 0x976114e3b58600c14e42e0959d0588fd10061a8549195c8d8d742f4983202639864a5391960dc91b329c0acc9c55326ece0000e7c724dd001208c1bf2624bde5db0060b45ac99df9940028d84b8f910c10c468b931a63800, 0x1b923676cca5993b4002f76012b3a0b11658c495d0dc91b1b6a647693fbc994a399da0017bb02e7e6b5894bb08a71dac30060a72170485255b15cdb9c41d151526529c20038fa1b43c4a89500090460df92f7605cfcd6b12, 0x604c47e8a5c0fad6e723986593846e48d9df4826eadf56d3d1c0ce2b00d3e76800904c497bccabec7127a0005eec09894c648eb7e7780090460df97d19db46e63b5b9da0015a2f7959d0580312623f44c32b04a5391964e1, 0x90460df94d90bd5b2292f7959d0580312623f46701309db46cc32b09c8cb2708dc91b5326ecf4703016654e000003d7bcace82c01889490bd38ac034f9e800007c522932c02f56c9d33665e1ab9c04c2769835ef2b3a0b00, 0x959d079f9ad600c4982b11fa217a74bf230720a701b49db3df629a3c9f405a3d809a2d3e700007030168b501001cfcd6af7600c4982a715786ee7b800e7e6b57bb00624c1727179e3ed08dda719da000079499613a65e1ab, 0xc4200d2e1301e7466878007dce7e8750e0005d07222fb2d438000343fe7fc0000f5ef2b3a0b006225242f580a14d3e860009c537cc650a00141e830277e460e4151ea12001c8b9f3d141c003912914180000f2932c2292f7, 0x60417a87467a1e3c66023fa3d26f10bc5c3653e88003260972a550f000c497bcbb08ac0182b113126234bd10000022604c000003d89405fa2e057b85ea1f1ad1fd96d0326c2de1ea1e00007b1280bf45c085e81571a4dafe, 0x8a4c48a4cb0a19017e8b819b617ab62f7605cfcd6cbb08a71dac30060a721704ace82c45a7b63a1d93f8f8a98cf93898347bce9702dd19d02ac079a3f96b44878d1300171abec05a2400007c526245265850c80bf45c0af7, 0x9f2b70712fe0064c079d2c5b80028350704f47a84c52fa2179e2adca2949401ddb5fcb7000507a0d1497bd14006464a7cb5c4720292800a0f418139308fb2d68a000624bde5d97b819f452e0495b846622e778f8b700000f, 0xa323ceedc6b47f46340cdd0b719e8a000c597bc7149b5fc3ce8c4e1a333183eb5b897450004e49cd0de2580001f1482f1499615b013d06a0f4266dd0c3ff43e445136250157bb022f7cfe6023f06147a1d44b8adba835819, 0xa4cbe32933dd1ecf9a9645268001bdb7cd37498001346f33e49a0006f04ce7cd250000225b4b6001213a0902206b15f510200003c984e05b83c4dec520bc5265856c04f41a83d099b7430ffd0f910c4a02fd1702bde8a25c, 0x88a0ba1ac5c98cbe0001305687fe84d06624bde5df3f41ac098030535a721704ac08a71dac10290bd05ea97b292178c32b096dbc91a4768daaea55cd4255b15cdb9c41d1514a93456f94ac82005f0003638e7e3ed0a92934, 0xa0f4266dd0c703014ffd0f910b70deaf80061a88c9b45c8ba17a465a2712e6ecc6a30be00048d1b94768980001f3816e0f137b1482f1499615b013d06a0f4266dd0c3ff43e445135eec0be8930a28be28c87d6b72d9c704b, 0x1b96724fd20a99319664f4995016700000066d25e5072bd44caf0005f11488c8033692d0af06a5c8ba17a149960bdd81509a187fe32c0e9a935557aacd02578001499613a65e4bc00003ca4cb08a4c4be885ead938013d06, 0x9bb32a7a3812bc002724b830d1f26ed1c9c0000352e45d0bd0019b48a4464a4cb05ef2b3a0b00623f44af12635741a74bf2905306404e09c92e0c347c9bb31a8e15e0001a9722e85e800cda2f7959d0580312623f459648d, 0x622cb1897d191a372cfcdd9e8e0602cca9c000007af76012b3a0b11659418934abad559e70cc100003ca4cb08a4bde56741600c4988fd10061a88c9b45c8ba17a15e04e23674cbc7e5208d5cc19013819648d1b94becfa52, 0x969194de9b49db3de259a39bb31a8c526000ac1add19a4a000af1302932c2295069d33828a4e430d29e70000904fc9972b06b6cf28a0005ef2b3a0b00624c47e8b2c9832346e4e098d3d1c0c059953800000f5eec0256741, 0xad5c3e70d294880d94d4fcb2b19e444dd98d460af000568bdd81312fa29728c9865612db792348ed1b55d277956811334d4e1f385765ffa52002704bc8a45265815e973430ffb1280bf45c0930e7e6b57bb0060ac0a5b4b5, 0xe3ecf747b3e6a59165e000f940049292500003e1041b8e6f1ed12f8000e447e0fc00003e292f7959d0580302624c47e89490bd2c17c15e5684c2704bc97209e83d0c703014ffd2596d2d6936f237acb23b46d5749de55a66, 0x5eec098031260bcfcd69c85c12ec229c76b12b3a092ad8a9c55e36c738e6dce92941d153294bc267215b1bd552b38332cab622cb106902fc25242f56ab1f3851559056f5ae7e29c2660027037b9c000164ac62733ea70000, 0x5f04ce93405e7e6b582b020072ac981159b512e5a4b59db3dcdeeea3471956fcef0771629c0000d44657244b5d11957a52a00003ca485eb01379a7d26000178af2f88a4496609332660000795e24a00c8a93096a3c65cc52, 0x2bd06e100fc5f04ce9338180b655a7c88a544c08ac4b8cb4e0d5cad5be6d2884f79575ab7503b86a4cc004522bc3f099b115eec02567410bcbe29352aa714e4da5380004c08acb4a7200229312622bdd804ace825787e05e, 0xa75504003913434e80000f368178af191e7ec498130060b3b6884f79573d0d6d6add468e02c659deb7e2c03ba70001c8985a4c001e807e1fed6e3ec52000f403f0ff837082cf15e00003c2f4525eff4588b12604c0256741, 0xfb9cfb91be42280a14d2e9511544dc316321fe5db3d95140a000f97f2b529cf17f396a2800003f284e8e3190254708c4b40320003917dc210bad22bb69a2a20001e64c2831ab016178af19129339a53d261e34e083bbd, 0x3564ccc89308a52e1542a80006d02f1330fc3fde859e1e64c2831ab016578a4d418e6f1d4ed1c0fa053e8f3f622c49803059593b6884f79566b7a0ec534793da3974ac137da7aa8000e0602d182e80002f11320eef40a014, 0x1e253d7a51e5091adf973f624c0980305976464d684539071d703586c737e02c65b8739a4454195b5180039114d5040005e2661f87fbd0b3c02caf1912926ae832a80066d17f498c583c4a7a842332e240585b9c61954000, 0xa82053e8f3f622c49803059593b6884f79566b7a0ec534793cba347ac137da7814000aa02f1330fc3fde859e323518980f38a54665c07da8339aa300001eaa02f1330fc3fde859e016578c89490061a854afe930b93162e8, 0x2d28ece76b1a9e001f7186179352a48007dc8cea30005eff479fb11624c0182cac9db4427bcab35bd07629a3c9e5d1a3d609bed3d540000bc4ccaf3d00fc6447f949b3c02d5454636800c980f38a54643ece686f1cde3a9d, 0x793f75c9c2d726001cf80a014000078f136800c79a774cc810981490bc5a55654f39c7ddcc55151694bb2d53b94f16cfda370337c629796c21471fd5600063a42765149f1180070860ed1b21ce75554c00034d6354400034, 0x62e1a528250000c46187c46c81c1da3aa39cf2402fce0b1cf1e68a4838639e48000690060e000e741a207f65014f25e4800ee7011c9f9320be61e11067bf0736b3c93e9d439ebc900064f707943b4f2400773019f3b5cf65, 0x2611492e204a3261a734378e6f1d4ed41b183c6a5aa886041ea34dba93558c9fc60db211e2fba4a1e4d99fa7830b258d202d8a9c55e39b738b59b639db3e9cd39296f82151e4800f88f24c9fa3909ee8340f60a9cedfbbd9, 0xa7536d5ad5b0006447f9490bd0de39a9da83631fb8030d4c4ca7ae45d0bd216af7fa355c8cc8097155c0000fb0b89a3e5570005242f10789d5a55142d00064498452970fdc0000f0281789995e7a01f8c88ff2926d001a77, 0xa0c5242f1072c95a6bb8000284cde807e322f26abd770064c22925c9cd464c33c90004cc0a3c9aae178af3d00fc3fd89d1d931096ed8f1a3d20aadd5d260972a55770001a9722e85e8178af1912333d273465aba000a4907, 0x52a5d3081dfa70002a0a9d78f1cc2f1332bc524da2a87920002f1332bc3fca48147926aebbd388e6f1d4ed575506d00a0002663fde4d77a715769c0007926ac2f1332bc644a49308a4fde7318694f49878d5b5ef4e29c000, 0xa475740003419956c0039f1a634c000140bc4ccaf0ff292f269c48d1b955de48008e6f1ea0d20aae00007af7604c4a5d845e7e6b4e3b58600c14e42e06232b3a0b2c90af57e8d4153af1e39c372552af62b63acee726fce1, 0x9bf54ae5523af65fc4cb9b7391822ea0e8a99488589157a42c0000fecafe7e1429327f30018d330c9dd021c44a584ebd8998c117411e57060d662286e97596ebe092aa55480076584f5f000179578f3ebd800a82f1eadc05, 0x38842c000010825c309841000f17b2bf9f85f313ba04af69c9e6fde5dcba65d63f614ba400009614c280000f85264fb2bf9f841639d734f989dd0205e29223c01a5c8a44c21615e53b36c7fc37ad363078d4178f1cc3f55d, 0xd3ea8b800001e9dd021070bc524478034b84c3e6193476d2574841b94710b800001e3fc2f437292a76c647320f5a55108f85a00d2e54178e34d79c522610b2bb8f17a01f889d1e860eb1e2fcc327d95459ce216ba420dca, 0x6bf08349ad018a5860054abaf4cfb332c9ea97b96c5ed49c5945810001512ca5a7a75740064e2f3c7da12d64e35480000f0075188385e29223d2e4db8603c4b83c5c0355be306d908943c9b33f4f06164b1a405b15388c2, 0x1b6018706230c39d068e6903fb2a2b20a208053e310400152e966d8bc938a1e68762c0000f0bc106e51c4082000078034b8179e2d9fc0355be3484f75606c15cab06002bdad64e3b15e7f1fc9d60800552d73e4d2cf36, 0x8a434d2e2044cc61979d462165c2c1fcc326203b2c297f3f26ab28bf84d24e705836bce8fb83088a1b820d7b6b32eabe42b82f62c702ea5279c43790b0001b601870e8220802fceff8e0f9e00c20aa4e063f4fce93a01293, 0x67af51fa9dd57e39a37abe4e60f04452b8e3230799bd8d638a8f3c51cc000a485e20f371512b5ad336e8497000003c0a05e266579e807e1fe5261bc7378ea76a0d8c1e2f261811320f5de8f5699b6a8847c2c85a00d3b930, 0xbdb236559b500003c998ff322178af10b2e0bdd80302624c179f9ad390b83f0cbb08a71dac0146232b3a0b2c90b3d20297b818f57e8bd00fc37001a779824a898204d8a14d38abc736e727bb6c5ea839cec5458cbc72958f, 0xe7df70c81cc000079490bc4cc7f9910fcf40af0142165c17bb116012b3a0b2c1cd5b2b54ab2cf2346e329028000998ff322178af10b2e0bdd800146232b3a0b2c7a01f87359c36b236708e6000bdd80311959d059659c, 0xad5b15ce39b8a88395265257c0023d48d3694815f000722e7df70cb3ba001cfbee0682ad7bfd1622c498030506a115cd57d1fa5c0000e67cf0a0f198c2921794ecf42164ce44167000c4be8b8180b2789980001f6020510b, 0xe1e7df2163d5bf2d9b7c2d59ed2e8b5e44a8d2c0034b674b89a5800ce0f26168006b2db7333c900003c36b02e7e6b58930506a114e3b58390b82429f03bb3919629d217221a79339c46326ecc696b2bc931ab57d2aeb392a, 0x85a000369f030c776725a08dd06fe8f3f2f6f558930260a6b41a9c890a116062e038ff85ac2be9cb498c61702409dc952044cdb15b1b9c4e2af1cdc5452a6ed076529c064a80ce278f505a5b4b00003f62d4b93f531762ed, 0x4ab51c001f096a4813ba664081b63741bafb1042df0f3ef2d956030148b222b77f31de0d4c333af6657f79231bf541ecb0ae76635cb577000e449bd560001b7e6080ecafe6be03532b0af6ebd90b10b474f4f85a0001a7d5]
private def sub_c_0_7 : List Nat := [0x17551cbca030007c0ee9869a65925a98c54506e7c2034060000786d3ba618f84d351e0667216496a4813ba66408cdd515777034068b01831c9ffc1d475795ecbca03c362512aaecaea7dd5620300003c918c3b3e37ea8547, 0x96a41dd218c240a753ba6685a80ea3b4f9f00647da8f39d2daa8a8be1eaa4a105b88280c005c6afb014d618ea8e00216b4b3ba618f84d32c91fa9baa2748a76ab3c79c92d49010766ecb2d046e406d3ee357d80ae053ff83, 0x517cebef20d39c8adedd7514928614d7cf68f3833f4f8275eec1123186266a859f0dcc286ee4e8ff152ba800b8d04e02c13001f51f80d47835d40006d3e0618eeab09c83cc9c5a04b91ba0d9826970c2a34d38fc59151537, 0x407d0656430a8d34e3f164544cde9bcb5748f1d4ed752a273aa8a8b943d96475777fbf3b5cf3a71f60d069ad2ae80c0000c27b031e0ac9b06000db41e2af5dc000342a25440000f2409dd0206de832b218045706ccc1a905, 0x14156c874dcf36173d7d0f95153e3f22ed9269901d2f2815000ec7ae79e73691dcc6470000b523a47000095b12470008060179e06d0e063bb284585f239f52fa58a03106afa0001b4f81863baac2720f32716812e182, 0xd4a311cc8e112a4b53d4e21c6276d009d000e7dc8bee1f48e05c0be17ea64352f45c8ba05f80073e3e975d4a2c0a64007ca17e2fc0000139e2fd1c4d9532abaff8bf00052ca514cd2864000089c9dc7c4588b0000201502a, 0x1569a0933061f454c904d73200e85f9d013a38c4e80073efb8de96d2b61a9722e85e8a64f3addae79e8b023663838c0039f7222acf18be12c478352e45d0bd1662ddcf6184c6d16b476507d8cc3e4d3c4e89d001f2fe5001, 0xe1e7df4b8c336048e2ee0304609533e5f04a001f739f7222e05f0ff24c73d1c4d920eeac5589d0069dc8f15b23e810b68bfa977fca19eaae427400266408ab157e81e1fc43888bf000e7df739139e2f87f8b847136483bab, 0x241476a51d09aea8a6d1f2c0247cb0236cf0094003ee722e7c4b1077562aed79263014dcb68551e26f401a772b647d022a21b57acf918204b805f016904a001cfb917dc9dd332040062f0e68ab1fe49ba59ea5d8bc429ce4, 0xc002ae7e32e7055941280073efb9c889630041e9b96d0aa3e8a99afa3b528609d01c7cd54c86a5e8b91740e3000e45cfaa21b5368350e45c9805741605e838c003ee73ee449309630041e9b8ff75663055daf04a3e8a99af, 0x4ba3eacfdf04740940039173e2e05f1261c6154b69359b600c3518c1563e8d7ae49b9529742a25e9800b01cd000e45cf8ff24c25a8f1a1156ad6822a21c6001cfb917dc3fc9309630041e9b8f10aa5b4128c61c600c8f8da, 0x4a001cfbee7224984b1cda3c38e96219330298cbd181c6001f739137a3c42a96d35f36c9bd1d2408e8e826f19349c7d8cc3aa7340039173efb85c0be1fe2289309604a734631980e87ca6cce954478c55d1e2da4d6b5803, 0xc26673ce7bc9e9956ea5fa3549ccb8e300193b2698d5b16944e80073ee45f712612c2f85c09d04a4780186a1f4b91742f4598b773d67b0c299f2698d1c660083953a6e6f4788552da6be8e8c13a0326938fb19933eb08f2, 0x1349a2911cd000e45f739f1fe2289309630041e8fa6839e8e071d214322aed14bf16838c003ee73ee4483896300f20de96da453610c89d1c647eb9e003cc38c0039f7dce44de90730000c3515335e481724d75d07a4e82f4, 0x5049faac60bc1d446610713c22c4512273cd1df19af96be79cf0800d259fda91e7001dce521e600002762b10c9f658989cd000fb9c888a12c736dc238c0ead4b6d210bc2108e084000e7df70ff1144990c8ab6e41785a51f, 0x6ae4702f55537a154b69a6c0e6311c24b3c2d3f2764d31a5156c11c000e7dc8beefda62c451752381789355537a63125cdc3e431b038551e23ffa5c15588ec5153c01a8a3202089174314e694526c366b0e4f5223ee76458, 0x44215e8691c001dce488e3000e7df73911ff0139e74b82ab11d8a2a7d4f03f682a04a38c42175316470f60ab3b869a74ab534231812800722fbbf682ae97055623c0809cf1d8a2a7d40947188431462cba88a24cc18a9096, 0xe96f006a76cd62739cb38360dfb54640d12cdc82f0b46e026a748f12db48a6c22f13692da7be40904d86cd61c9ea447dec59d42a9188aa000e7c55b701681787f9268ae1ec8e3776ea6fb4c4c31542a80039f156ec71e8e3, 0x9b06faa40fb19862cc580020e1209b13159f93727a5f316a447d9be8ae6f80003806da34df000722472b1b4f3160002a96d9a04700042a722e7df70ff4342acf608a0ce19984065ff50139e054031f25623b1454fa9fafea, 0x1fe228930670ccc2032ffa809cf02a018f92b11d8a2a7d5db3589cee96f03f57ed706fd6068963d82ad0d0aa20e62c5a5a24d06604dd3737a5b66c1bea918847d8cc69e4705500073ee45f71073d0b844d4bfa445b4cc09b, 0xd1a770003ee722662b19be69e62c0039f7dce45709e86e6dc493896316631f318013b696908ba37b2c6910fb1986f84e800d5266117cd237c001cfbee722b85b989a97f5202a96d34c3ecc5df63160021539f7dce44f42e1, 0x8bc38c2ab768ee284003917dd7cb27ec56e6ec7a5bc080825a90d222da6611798b9b83ee2b87bc178394a32d44391688a863c2001c8bee4be258c0521a443c6d018b1f715c1c07b06c772af685d02a25b6e9a3b80019db41, 0x6e6dc493b062a4351460963b97c8f09753140111c0a13ab5c13dcbf0e8d3cf1d6e1c600d3ba715784e1302045ac5c7082cc558f2c4e8007dc97537dc31c6001cfbee7225d727ec53d03ed48c589d89fa610505a18f3208a1, 0x12c2a9b9b7124e274de8a6a42904d098013a001cfc2a722fba0273ce97054333f5f9303433b080cbfa9cb383fda1500c731ff40a9623c0ed9ac4e73b1454fabc1c8e24c2287f82515427498e4dc9e97f62acf26c121709e8, 0x17c258de8a625c2846652431a728448ba8692c82e0a1001389a7d631f7490c68ba1420021539f722fbba5c150ce19be4c04e79035fab080cbfa9cb7fa707cc42a018f07db3f682ad62739623b1454faa470253d0b847f88a, 0x73ee4620b4f3c24c63c9e60017a2b19f23c2001c8b9f1702f81c05c9d9309349dc000e45cf8b817c350c688917497e20ce3070728001361994625898d1746840039f7dc2acc61361992c5a794531a2e85500073ee45f70b8, 0xf62b07dd91bf0ddc56000854e7df73913d0eacc60b817cb847f88a24c19c337c96101942a783809feb9e3ea91cfd7f50d4ed9ac4e72c4fdae0dcb40d12d4dd342389b2684e55241f67724e050984c04f30470d765823800, 0x4be7982e4c299679e938fb3ab5841c34f9d9389a8a279993e8bd17a000e7df73911702f8cc2859b93c41c1e7000e45cf8b817d1062bb4f1f7584f3000722e7c5c0be6110139e74bc9d934c6f1f684b62ca5a669eb8a58c41, 0xf07db3589ce7d52381289d1147a1d598c14211cb685515678c5c2e11fe4986a28051822c4b0ac2f593f8f9314427982e4cbc7879d1b047000736d35ac6de8d80039f1707285d24b442001cfb912da1545c0be2a48a86a6c5, 0xd62739623b1454faa470253d0b84453062a4f01d598c3c62845504731460125cdc69e1d2bea151c600c8f2602e211c0039173f0aba5c150ce199840657061500c7eafdbcc7fd396055f25623c07628a983152809cf206bf5, 0x966805138afafb38f1a3cf5f211c0039173e2e05f0a169f3e07da8fa2d1589b030883a042d8a1000e451259426c2840042a722e7df709d1702fba5c150ce19be4c04e79035fab080cbfa9cb7fa707cc42a018f07db3f682a, 0x17dd2e0a8670cdf260273c81afd584065fd4e5bfd383e621500c783ed9fb4156b139cb11d8a2a7d5238129e81fe229831527803504589608e17883cd9ad81d0530fe9d278c559372da284c6a5f42b93f8fcf834e3edf2c35, 0x1dce4b0ac000e7dc8c04e7819a06bf50cec2032fea72c1500c22af93e0ffd3ea91c7285c0be706c18a90d4589cc7f6a8c11738a208740b61701c0ac98532e761cd44ed4450e9a076284007739322840042a73ee444e8b8, 0x30b11d8a2a7d5239cb38360c549fafea780353b67ede620ab589ce5190344589624c2287f8255c27a04e8be17011d510d256a26c024d920eeac5518c3c62ace55271f6285a7dcab2958498855c9b4dce69dc1591e596804, 0x406c46a34d38fd76c0273a104f7c128006230c036afa06a4142c7fc0f41a0020040001900c7ccefe63bea312f75e0f5ca98503adb9d1e2fe20140241557ab1002000854fb9cfb91e9705433866f92c2032854f07013fd73c, 0xbb74de5aa02748480833c753a9de09a044cd5eec1047c9ac2d874b7cad9714b35a4e47decfaec0ce001850b279e0a823800cab96d38b5e6d98f74b3686cedaf4821ed8e39f31e606a4cfb2282a0007749c2b01e6618f806d, 0x3184814e88a31dd9452025000c0083c306c9f10383b44a1e4d99c538381ea09bcd7f3f27da047f9a7eccae4ec9ae1deebafe3e3cbd7cf852a2280000f3044e1580f330c64d7bc84f7551bc9b339a7e9e0c47e2c8a899bac9, 0x56ae91e3d9f8322bb62e95d2f93cdd1892d82740000faa7213b298e8dd06d88c88959407a0b2c69f67e713c7116000ee8f32716820d982560618f84e404bf11280676001c218546768d9269baa8fc591511cebb74de5aba4, 0x14200007f6531fcda01d5308af7aab2b5748f1ecf89d313a5c5080015c6225c09d00003ea5c9f3194dea9845eca638902774091aa3808b7bd5584ebac56b00dd23c7b3e2b8c4e9711600007f65d7354e4204531cf7aab3ac, 0x35b407a094c69e9c6716c578f93ecfb0b61c6272b0aa00063a432774091c3b2c6aaa721052045044191c7c0331fcd8efd01143cfdeacac95708db320d35bd04be94c38ed3ff02719c53cb756c578f5061af1f1660ed292df, 0xa6e63a42765148094eec6e83704c45cb490c9dd022668d51c050eb90e02aaa355656ad25d202b558f1cfb85b8928983587196ce2d2948c91e28b0330a68b9104580001e63a432774091c3b2c6aaa721022f3f6232225620d, 0x8821280004a10e1280064b10e21c0018e909d94520253ba3cc9c5a04b91ba0d982560618f85db24d2d6a598c116a7536277408999079f70b713224a2696c8d269cd604222c000f32716812e182bb649aa5c9f3e0ac25a98c, 0x10e002a9c84eca638ee8f3b411ba0dab030c7c14ea6c4ee8113320f3ee16c254d38fc8e588b0595842f2b9dfe8294a80d1669e1222084a000774f80f3b411ba0dc49aa7213b298ea8c8d188b0595842f2b9dfe8212a80b4f, 0x1162342558c9cb498c654b93e21e5b6f24a48d050c76b8d34ea0c6d8fcae8b80aa4eeeb291a0415e22c000347422bc001863e07767298cb411ba0da5246971a69c7e6232b0b8741a02d3e710a100089827a3986d34e6c81a, 0x5161e8e7080852fe7e4fc20b1ceb9a0a1968eb09027740951a69aa28fd4de0988aaf75f05542b7cb62c5988a0000d10a0b30000d1098aa000e441a190142000129dd1e64e2d025c8dd06cc12b030cad0f818eecb21052553, 0x9a65915147e7494dc4500001e22c129dd1e64e2d025c8dd06cc12b030c7c272d2631952e4f88a326bdfe306da8c942698675451fa5a4d6a6f219e3c134ef6090246a8e167c3380056061a7298c27149ac61821e72ee18093, 0x35f5304580073ee44b68553e4b850c95b1b419c000f32716812e182560618f81dd04a19fe6018efec4aa8a98861518451ce9a6a76a08a12c93965a3ac2411a93ba0404a000459dd3e019d4e88a5ef2ec338005603ccc3546, 0xf74943c9b33f4f0618d2c9d8a809ce271578e6db62d673b67d3927352ce59e996c00003d3ba66409354c654f2d2abecf9ce3c07dcf6a8b046a3ea9c368224dcef89d9625e46296c001cd9d57dc31e1b9e4d7626e000dec7a, 0xceed993d9026098000340240e4007c69a65f43702679209800484f27e9c36a5066706164a02f47f19ed603cb611b6c826072b0d554a604c0021c4431205f400008a005e80000f4ee8126a98c9acf1ea66012d9f1836c84, 0x531f33c198e031f5023d7bc9cbc38fb42f12b6938b9b0e1d05b639d3c4380bd0004fff50c74531a9f32d046e83771aa3d7d8232c45d64ee3e8c4e63b308c003e37a30db210bd7ba4a1e4d99fa7830b250110604d2d81cbb4, 0xacf35c7f9370009dd332043e134ed046eb19354c65268365b2352ec9c9c3cfb82608c1e8522a9aa6738f01ed51e5f6089373be5ea5886471f00da7d8376a834d695704c0035c8700dcf270197a000118bd0460009dd0277f, 0x9c850cc000073ee45f706a5c8ba07d0a60e8660f90c617c53d2eebb1ee616c65201feeace81708608ea6baa2be65b204fccf0713c1f16c000e7dc88a63e5533009592d8001cfb917dc660f90c6c3767c609d09108eaf82a2, 0xf46c353ba04665f0034988769a5d35a733200001a277408c48b61d19c8634002f7e7ec49801ad60a2ba0c9793465b00039f722fb8530743307c8630be1f44dca7a5dd763dcb658c30b4808f1711fe7405e18026e001c8cb4, 0x38ed61b1e4fe3e691ce1ba000e7df73910062f0c311e17c2e2749e331b01cdd13830a634003ee73e00c5e1864ee8121823380f34cc12a27c1806a7993f8de8d86fbaf27e9cc87360629cb5eabc2d5b150d9ba001f1bdd06d, 0x73ee45f70033307c8531711786193ba040e831919af32c93549c182ad37fea60bf327f1bd1b0d321eebc9f36f4e0c5396bd5785ab62a1b2d40001a277408bdf9fb12604c024416c35a7451db05b2c0d4e41c4392115704cf, 0xa9e64fe37a361bee8e8ce4185cd939179578f3cc6800f8de8d86f93f4ff099906921e6b7c364e184c69a1271184001cfb917dc4dc0191e3307c85317117861a1607418c2f8c68ff236044d51ba12c8ccb54d5a6e5b4b5000, 0x3307c8531711786193ba040e8318b561bc4d220c1430467530c69aa9aad26a7993f8de8d8686df75e4ce8fa7af69cb9b7c26641a4878c235be19da209c9aa5964a6b62e76d8327361739c610000692221827740934d515f0, 0x100fe2429312a974b6976d862138f363486d8c6800b04114b54033126055296a00160a4276531c1c35c96a21e965f496a0000d2c176531d21213045c9d934bc9a2302621ebb5885e7d16216a000e7df73910684dc0191e, 0x807d18c684579df601a905861cd9eca0dfac64358a467e0350e71a142a76de094b2d2cb2679db000e47e773bf47ce971b8ff88090f99c4461f513feb1c9c7385d0944be3ece53e5c9e4e8ed800963388531ca001dce0e990, 0xe967d39d831803d04f3b96658c4b58fef860738d0a152965a47dccf34200012249faa79c007833105e55e55dd8b93cf3000069f30c9fd13927100bde8270deabe9dc000e45cf8344ee8105f0b874c192024293f3f13e338f, 0xd72c3552e96d2edb0c4271e6c6908b29822c000d08f60d0654c4a9835aa974b697efea59b62594e3939a19a10000d3c9eb94ee810f31a1e6cf643474b3e9ceff8831803d05f541583c3a5153b13420001a333f27ae79b3d9, 0x3307c85f0b82d560acb1dc3425a80027740863bb28459084597898985e5a80039173efb89b80323c660f90a62e261a160fe0e83185f0b818567ed1d202d476cee6b9342c34c70453897a08b1896228cd512b5ae630800045, 0x54ba5b4bb6c6b29c5aa1a46dc6b7338c0336274cd8007dce45cf83426e00c8f42c0e8660f90be171e4ec15963b954ac0a7f625ac7c1fba8601c00b9ce8024e0660baafb37cf18cc000fb9c8b9f1844dc0191e8583f853074, 0x31dd9422c84d72bb0f507084c7dcf699b3b4685da59636d07a4415738e05df29822f92e1eb8ae21e5e46600073e0d1c898e3921145f0b8e627692cbb4c9d934bc9b683c688572bd7253905b9aa9be68400277409cda192f1, 0xf47f3b9d1c8e6df412c955efff53db7b94a266c000344ee998fbc03f8d0a4c704584c634f698f72ae6acb1c4bd0ad81dde68c0efcdd16a000e45cfbee0683089b80323c660f90a62e22f0c32774cc8107f07418c2e0b50cc, 0xc9ed691184e670ce73896a000e45cfbee1844dc0191e3307c8531711789dd020fe170331d30648527e7e27c6807d19e2aec0a65aac1552fb00d482d9602ee55069ad3b660bd2995970640cdb2c1a8eb866000ee7ae7e21f9, 0x7935430196d3420013ba04c9c5e763f1f68439d38b9b6d9949ce9925e295171fd41ed018cd80073e9dd3320400647832429f8de97ec2ec83ebc00b9f72f3a5f4aabcaf64e0b5596320f252a96a00016af1190001b178fe4e, 0x19c3d880f727e61a2c59816b56a0808004ee998fbf9340866fdd7a706296528e4e2f3b1f8fb426b29c873a717378fdb66636cf7832137b336001f72774cc7df5ca040061c0cda596248cc0b938304684cd8004b2957c1990, 0xf85b83ef7c8f9aed1c39fb336001cf96a4ee9990200323dae5e2aec3ee66ecb57b2021c1097d4031dffc1a983c45fd78a71d2cdb0808007220d244096af7ae7c9a774081b7dd7a7fda0c7e01b73b5cef5ef7cf54f67ada16, 0x101f30ed3b4af90afe8c30d69acf591ce1d8f642a1e7e9e3a4657c91d0f07c5be3088eb8e339202cb260f2a62d42a1838fbf269dd020fe17165abd97f336266c5a71918bbdb64cebc08a41edfc02c003e6080ecafe539793, 0xfa2fe7e4eb43b50c3e16b327ced35957c83c73a158ec0a879dec8a8089d3c748e875ca98e339202c7712cd7b2ff93ac5b9b4a62dd77e52cc71065e05d02c0001a3ee722e7cf91988584dc0191e14c5c4610cc20264dfcfc2, 0x3b896abd97fc9b93d7b30a4a80ab2a3410ba003c9fcef47ce812080852fe7e4c27f9bcd0993b4802f09531fb7ac343dbfaf7baeb7f01c607a001c8bee73e0d0660c226e00c8f1983e4298b8c2c0e82f85c16a203f30c9880, 0x2e30b07f07417c2e0c9880fa2fe7e4eb4dbb0c3e16b3f9d5f3e6b09d642a39d3b439dcd0fd8fb54c3adeb3ddf680f7d78e87a2b255e978728176cb57b2fe2657758b73733539ddf451232fe03c0ba003e899302ff25fc803, 0x4f0301fd1f60a8f4d997c559305d2695062efc4f6b3344a3412d64dc9ea9487ec54e6e7138abc736a55b65dfbd17816305d000e7dc8bee3307cacb5ad21e340003917dce7c1a0164ffe4c660c226e9dd0200323c660f90a6, 0x180001c8b9f7dc0d08f1711786185f0b8b2c724e2560bd0ab01dd6ebcd0f8f1bab9ab6140d182870174000160bbf11ca83502c001cfbee7220d00b27ff26330611374ee8107f0a63307c85c05dd72bb39b035f841a4d6a96, 0x4e37a1a1e4e43cf3c684155e4c2206bf5821031270d00009dd022f1d2cdb138aa5687939e79a70c9ce802f3cf9dad96540c7b8031840c035a705fff7a390ed0fc2e0258315f43dd3d5296b54f21fc3400020dff87eb9d417, 0x3d5098fb9ed0ba343ee18f3b507dda1b683c71cabb69e745f002bd7e78e6962bea02c0013ba04e6ce6887c030d1934bceb90e069c6835956d7e0680004fe9dd02064d6d018bb73a00bf3b9e6e079b0c978e9654adb0d3931, 0xecb0a5fcfc9f26a2fe11ce0b1ceb9a51208f93b26f1f8a8d09cde52324c319f7b460eb5c0b5274b4951eb4027c30b4cab0b96e1740039f7dce441a0b818c7c8cc07414c3f89b8034ee811330c2198058c776508b211e2aec, 0xde51da36aba4ee8113370f5d8eb276b0a164e2f2a9b2184000129831e64e2d025c304ac2a316d26a19c2ec37a0f8003a05d000e446d07400003cc19862db354c65568616823752637a7c2c64d35451fa6b3c711609be6193, 0x80b3766351804a001892f7976116567418dc60e8930060ac469318c1856306364d616c3b2e6562486ce5a0cc000c285965bcaa48cd94b418c0023718362544988af76012b3a0b4f60ac0be8d2637b06c13c37bb7388ffcb6, 0x5749de55a044cdc3d763acbd4624c4697198001c8bc4184000128f330d01ea325cb40179d4d21aca5b42e8005603ccc32b43e04e0c15a08371b92e02537a60c2eaf7fa2c458930060b2b25dd123bfd05a78cc9cb37c61381, 0x4cc3691a2df2fa4066c81a893104359320011ba0d82351f1266881a20200007c6e836bdd817d19a77b011aa3892b7c2df0f1b40017bcace82c0188c373fecc67118c1a0001892f797611580305604c47e8cb6469bca3b46d, 0x8e6b7d5b4d61a00023d1b47585a80046e836bdd81312fa26191a2df2fa4de8c4730bf1300d4d99b8a8c9b8008dd06d892f778e91e6e01a89313048137000618c1ce5318bde56741622c01a79bd8dd06d813129c51cc45a77, 0x69e6324fd0126538aa08cc2d4b3d1304f4ef45a1b26638836a6881a264001c89ca2640023741b5ef2b3a0b00604c4988fd130c6f4c18c2a25221a78cc1a16327298c9624c9c0c0526f5966982389216cb52774cc36b879f7, 0x10f2d8f02340b77aef64618980b8680005ef2b3a0b12976c0188fd104aac079ab43e16820dc6e4b8341a593253a12885ddb910d3c9350196b388c604a0007c2d00d03bb1ba0daf7959d0580312623f44c30c2a25396a5c88, 0xfa2618f81dda974dc68087a82330680000941785a3125ef2ec22cace82c0182b02623f4412ab01e6618f818353b289d49dd4b8340931ab78d8912eb2c93e9de722048d5530c4988d2e4c80000f3ba618f84b5a974dcc649f, 0x8a71dac30060a72256741622618f84378e64dc7f08b8149de55a661b48d16f97d2033640d44987c2404580001eb8147901546d8f0812a13b2d34b989202001c883508a3f85339a69f2c47f0007223f89b8008dcbdd81312, 0x3dab7c7c38b0c3b88b796eaf05b80046e076ada261f70b65a80000f4bb1a2c39010011b8c34e531836a69cd60468e551c5f3da16c1180030c8d16f97d1b406a6ccdc546368004498982406d00037b1b97bb02e7e6b5894bb, 0x3fe4053ba044cc5a8c64dd9bed8c954b42dc624c469704600007d87c4d1a8b700001e6f6372f7605cfcd6b12976114e3b58600c14e42e0959d04e0b11fa261a7134f6c793f8fecbc9cceda3c11ac65a96f96e4685a8001bd, 0x624c17e896e8d527ea55b890d3b4a608d4ac9c6939a32d400239bc7a443400025d6582765a697312330004dd98d4884580030c3082f0b45eec0b9f9ad6252ec229c76b0c01829c85c0c47e89f08dc340de8cc11608c13d07, 0xb31295a52d400007986184179892f797611656741600c1581311fa27c011d2137a22c660d0b0e5aa5b234de51da36aba4ef2ad025ea8d408c0000fa426f6c396a4089ddd81af7585a80000fb0f484def3f35a8357bb00, 0x624c09803059592ecd6f4108a71dac04a168178990c2046972909bd116340665872d52d96f8da4ad014e25b893f4892398b046002909bd1a022ce42e030d6942438159f6e01388d47348a93cd30be36a212106c72278f8da, 0x4225d8006f2de79472bef4dea4c8000da04e8e6698da001484de88b1a135adc50793eb3c27cd3a9117d519df3db9884e04a4bacb244ce6873c7da114c4e23680000fb0f86e3504a00003c12ab01e66195a1f05eff479fb11, 0x4e236699a2b0f1c235176284d3db1dc3c9fc7d1725ac9d79651a59354001892f7976116714b1814508a100004ebde56741600c4988b2c9cd1c0bb51034427224c4c3426880008d04f0e6301a134400269cd604268400034, 0xe825ee0620d600c1581311fa27c2b2cd61b59472b9e056cab37bef62651da36aba3556e283cd3383b15ce39b8a883b292a41b40024ff1f7f7226a41c100003d7bb02e7e6b5894bb08a71dac30060a721704ace82c47e89f0, 0x959d05894bb600c1581311fa27c2589423be56605411ac66aadc0278ea8413ba663b6810bb1aa0007b55b1f73b6000078d011741e4fd2248e7b731176b0f391961aa001484de8d0116ea4613fcb40c497bcbbe7e6b642cac, 0x9460c2f2c74a200d84e4399b3180109f30003424f9c1a449755d2470951b77bacf8ed95c996f63cc00007d2137a340459e03da76d51a4707699a9144687c9de4f81a4bb6e2c3827421364ee00001f484de8d0116ea5fe2f7, 0x623f44f35b804e7ce3a9e600003fe8c6a6251c17be4fe3f939a388d3e6976e1a564b49672bca3559794f980011a09cbb7d18d4c4a382f7c9fc7f27347418c0b9f9ad976114e3b58600c14e42e0957224955274ac9692ce57, 0x4b9681fe16a753484611bd1163406d1aa69ed8e0564fe3f939a3c11ac6770f3204ca39893baa348e0ed2ed2288d0fac3c9f034842dc4d904e7d80000fa426f4682f7c9fc7f27347ac6ea6567416252ecbdc0ce7e6b580305, 0x605cfcd6b12976114e3b58600c14e42e0959d0588a044ee976c3bb07868431314293ed3db1db8c9fc7c46e4eb869a92b1fa00003c2eaf7605cfcd6b12976114e3b58600c14e42e00464c256741623f4412ab01e66195a1f0, 0x38ed6180305390b82567416227c013c753e6d8ca11764207813ba394cd34f879aa35400007b128e02379f9ad5eec0182fd1c9fc7f2734782358cf9d27b872252e9f3000bdd813124ac948f01f33e6000078d0116ff2d02f7, 0x82358d689dba045d90889c893130109aa0010f22e82142200007a774cd0297bb02e7e6b5894bb08a71dac30060a721704857abf4762b637385094a97682358ceda03001028c33a918434045bfcb40bdd8173f35ac4a5d845, 0x3f40017bcace82c0188bfc1166aa4434f9626a80000f30c7e9d48c21a022dfe5a05ef2b3a0b129765ee0673f35ac0182b02623f44f840a3556e283c9f8ea5ba3825d6594413bcab4cc80f27f1f437939ce48943cda9a3d48, 0x4ee78102266d96cecb71f7429a5d92b5ad0c5b8001b96b3a150a000723515098005ef2b3a0b006227c0c19dd6e11d5e326ca209de9fa0464e848004df95e60d018005ef2b3a0b00624c464434f962632634afa4e60e02cdf, 0xa405b80046e836721700c29be84c6dcbf6c64078fc8942400007c1b8dc7e89b90b98d374c640a5eec0b9f9ad6252ec229c76b0c01829c85c0c47e89f0a4e712b1a036c793f8fa5ac9c96651de6424309098db9292fc8085b, 0xe7e6b5894bb08a71dac30060a721704ace82c44f818353a774a14756c69b38fc8942a0020dc6e3f50297bb02e7e6b5894bb08a71dac4ace82c0182b11fa27c0c64dd98c4dc8596e42460ceeb708eaf19365104ee8123846a, 0xd4a311cc8e129c904708000121d43a8005eec0181b0506b0339f9ad39083611c22d85d2c387e213d03c1138f4471bff03f30a0c1eaa223000017a37751d688c0039f1f49770da21000e7dc8ab577f586f31ec42c0017bb02, 0x38ed60536d4714298002f7600c0b9f9ad606c14e42e038ed61b1ec71cf948c933dda6e12900a63566f7f0ea941bf45fac02a6c7e18391b7d0f292bda30904d967455a9b6c5cd1304c17285a09a318386710a6001f2fe5001, 0x69dc8f13840966e44ec7e3ed08880e74e2af1cdce26d86ef319912726304d6654a829a9e57a3742980003473bc7cbdb273a386c530a6001b1c73e5267b480d5f3f35abdd8030360a7201ab02fa30311186480c92b9d075, 0xb287b10c985b469a28e8113d0868088007220d1cf98eecb2121304517c2e2c04e244200c8f13802fcfd801ad38e721ac2e06c64e400391068e7cef98eecb2121304502c2f85c596392712c05e842dcfcd69c7390d6170221, 0x3a2002aa46f0a06e80030860f05a06843f25cf0028430007d0abc0f00eec80d80032b031fa314f47ae4111f9f88cc3d6f4637401c0dbe900e000041d4374001cf8fa44386c0894fb8c5d4003ee73ee4537975b26974a7ebb, 0x74c088fcb8f086c1c4fb6b256f954aac9084925531bae6c440d5c4d9e672c442b1c9aceb2a99e35d2b4ea19100e003b9c513a80038fb3d685d05efac4278b8c03a0d74c089c784360e2794a84254c442701ba3571c6ac860, 0x6ba048001c700ed600900700010c1201b7be654c70127ca1c3c7812001d43d1fc6f7406c093df7ca657ed84300001fa87a3f8c06defac432b05fed807001b1c73992e3ecf5a1024036f7ddaac43a26549e2e300f98cc720d, 0x6b026cbdb117aa40c09012000e7df703431d21123f1f818837efa95ecb098229ad38ed60e42e0220727638e76848bd3b0b84ee9c55e39b408db0ddb9dca598e702487e65f183807798f15762ed1fb650f6e9a9f23c4d5a45, 0x2baf74090000126580d800722e7c1a3eed8e39f8fb424ec639179393925d5cde5232400c8f7659090985f0b835a72170012bd137242a957ab0c00b91f6c8cbbf0cd67ba7f809000068fba4204541a6b4abf4131dd96131c7, 0xe7f0321809b6c97a09e9c4128b80ba9a573993d4b9129c48049d3e5036001c883473efb85322f4ec77cc77659090980b0be171b1f8fb421ce4e4e4975006e6c8f65232404b9fc3013605db25e89b8cb89e91f9acb80ff01b, 0x73e091728fab4a090005e54ba53ee30240000d1cfb91433210c7096779650e49c43c37995a81b000e45cfbee06877cc701617c2993b0120366b644a212eb600e4812000e45cfbee06993917a763be63bb2c8484c2f85c00c, 0x3b2f304a5cb47ac12705ccb1e040080007958711e088001796f695a086002c981190a114e3e4e909d9727b4704810cbe3cac388f01200006863bb2c8484cb81807e12f7032c9bd5846da7c6022729f811ed97c3ac1c21800, 0x68e7f270e431dd964242617017c301edcc4a9f20b8b0c25ad7fa94ccc1800039f7dce441a18eecb212132e008a6b4e3b5890a837272195c364d369d04df652e50f1778dc1ae97b7aac0012043819f84870882f8c1d84423, 0x31dd950c9df1fa724d6c891f521022a0d2afd06131c76b1938d1c85390391708be1709daca0111e2ef0a78cb6ba5ed88b00b26eacd599e81840c609d004843821a3b1105f211b691280883044c89416c149ed9f091c12000]
private def sub_c_0_8 : List Nat := [0x3927127157a3c3794a51d0074ca4e791b4ad3a4f1de656ac008764f4d439556657020001cf8347dce450684535a55cc7765909098e3b58390b80814891f5938d181243277c0b0b828b64c081d00495e808000068e7df7391, 0x74001c8b9f7dc0d0092195c277fb298e02c2f8d6c89020976c01c91fa0900800073efb9c88fa17c53d2eebbb2874d36985a3a73dd5d8c0480001a39f722fb8d6c891f4723270121c8865709df31dd964242602c2f85c010, 0x9079701711d0c0180004d897e5203000090a114e3c84eca639b4807044f2bf0007000e7c1a3ee72263bb28b817d3887e9c990979aca23f0749dd5e2044cc7dc2daec8987c4174f855f796790ae086001cfbee1f409136d93, 0x684a5731ce06d8e748f1d31e2834abc0c1c8865708b815cc82792a40c0bb0299ea5da8fa254f947e17f0069a53818000034723217638e7cc79495219273b213a098eecb098229c76b17fc03f3a2f8b1c02d4d03c50cb1c81, 0x601c7da13d5e7e6b642a9531dd96131c85c0114e3b586c610c788b817d3887e9c96225ed3b03a0069dd38abc736810ddcaa0c1796e1aec4dc8f81d0007dce45cf834d8e39f2919235b214c77659090997004538ed638fb63, 0x73c88f2a4a9b7fcb1e71cb8ce99f64d00e0001a39f723b1c73f1f6843910c98eecb212130b81f4bb0f50034e2e6d1f11e5db98f29359c858f4c93046df53b3814330446ac3ce615c18000391068e7df72e14323924201b, 0x684f579f9ad90aa54c776584c7217004538ed61b18431e22e05f4e21fa724bdc0c6221824594f4e2e6c038070000d1cfec71cf948c966331dd9642426390b80229c76b1c7db1c8552adb0ddb9d00e5f1595e529e2b990051, 0xbf2dd83cd3d8c21702e000e3fb1d9e8e7cb018000391068fb9cf98eeca8645c0be1c92121301be7e6b4e42e008a71dac300e3ed8e710fd392f5642a95684b8403abc1f409245807000e45f703473eb850c8e490806d8071f, 0xeca8645f0e49c43f5022771f472408b5d356b84125933a0304d6c85e3ea56f28cb756d08229c78192121323c566f29c917c60ec2016369c571283005f55b988f6cf69ea1716db76535b8b020110014860206481e089d35e6, 0x17c2e0ef8125c28647201be7e5edeab0035a040e39c890bb1f8fb426b0b8073a956c7f86711c91fa10c7883a00e8113b8fa04964c609d00239a0fe02c9cccb87a67900e001f739129a53ce8587058001c88347dce7c5c18e, 0xe1223741b605cfcd684538ed6180305390b8242cace82f5588a779572253371f52ad8e08c410b676e796106580400003431dd9422c8400fcdbee18f3b507dda1b638ef5db497c00e001cfbee7220d0c776590909822816, 0x2406be343c33e703846dc34ac0400000f30c8546153711a774fd312a250297bb02e7e6b65d84538ed6180305390b82567416227c0a14756c793f8f9f3c9d2253525d78695ae181200003d2eb13c4c0440000ffa2c497bcbb, 0x4bac4c08c9f8e761e433c3652234f9d274d49581200001e62c095274b49665181b000e45cf9e1024000079862dd06e371fa814bdd8173f35ac4a5d84538ed6180305390b80f82151854480825d02327e3994242404ac3b63, 0x3b616e1f46105c040007d1622c497bb00959d060dc6e3f502981305e7e6b4e42e0976114e3b58962d8f27f1fc9cd1c0da0c3e144a088240589dd330240011ba0d9db0b70fa3a02e05800007986185c7f2764f8371b8fd312, 0xa4877e44c0ae3f389b1843001126261a1074001c8a420480017bb02e7e6b5894bb08a71dac30060a721704ace82c47e89863e06aa0dc6e3f5028b7010962d8f27f1fc9cd1c0d824306a74eed248ea9692ca6c9469def3266, 0x81442e71363c9fc7f2720c68f0442e5244a4958f06570b60c23a05c00003f27007912975e1dc34b49665185c0000924d5213babdd8173f35ac4a5d84538ed6180305390b83e89863e09b13ba044cc83cfb85b0748d32ba56, 0x30c3cd580250babdfe8b11624c0256023e824c0fb01037a6aea09dd9340925fd378ea6302185c910d3e80860020001f739f722630641ca0c00029b88d3e00925f98c9354857bb02e7e6b5894bb08a71dac30060a721707d1, 0xa544c292cb68971941180001e0507318c86f3d0ffd0704e524f185e2cf4997bb02e7e6b5894bb08a71dac30060a721704ace82c46493e7850481960034ef2ac951300208113356ad8b4965b5299efc3edc52b4e008c001f0, 0xbc59e934927cf0a0c652a26004292d198961f4440007ce78ca485eb1809e838430b8001f71ee0860002f1493c659cb8312fa2399f3c283186f6a0d019e80940014902878c2f167a4cbdd814921cc63013c37a0f3d0ff823, 0x2cf49a8f0230b8bdd8173f35ac4a5d84538ed6180305390b82567412f703188fd1924398c64f4216e0602888240cb001a779564a8980104095ab62d25a333855e4f70fb36491d2b8ea9c8635a7c7efacb90880005240a1e3, 0x976114e3b5860a721704852f7031eac921cc630900034ee4a89801040899b62d25a329c55e39b7393dd2e07d6d848d07295a576e2704d14e199787adf96c5f5ed172846facbbba800af302609f00003c0a3e7850524f185e, 0xd8b33f27b4713e0001194902878c2f167a4c5c17bcace82c0189311fa2f9e1418ca3c6f44447378e5d2beb4f13f2b4da4ed9ef2af62ccfc9ed1c44000622bdd804ace825242f1e32cf5f5a7be785149a8f1bd605cfcd6b12, 0x8506304fbeca034a9a79bd2612b4ba1b49eef1d3bcabdd4811334da9af0d52382189311c4e70f5becb8530ab000e7df70abd6aa485e59a14c0002f14902878cb39705ef2b3a0b00622398c64f4afb505a7cad3693b67bcab, 0x65800d3b92a260041026c56c687138abc736e727bb6c246839cea95a57380922734e59945e62fa7f53167088000bdd894bb2f7033e8be7850bd578dbf1780001185e292050f19672e0bde56741600c0989311fa3248733e7, 0x1cc63073a724e62f1d625c0fad6ed0270e1eb7e5b17d472f6a6cd722e4079f597700a014003ee63839c0000f292050f185e2cf498b82f7600c0989305e7e6b4e42e0fc32ec229c76b1216567417aac45f3c2811127c55920, 0x431262389ce1eb7d970a600a0000a1205eec098031260bcfcd69c85c12ec229c76b04ab62abc4e2db242b637aae714ab9b41d38332cace82e74921239ee9dd3320485078df38030204c2558880465242f167a4c5ee06492, 0x6925804f80001e040698880012487314920ecde6c823000a7684cdc9b2a880f000029248733e73c6630a485e5eff4588b12604c02567412ce5c01182500a27c55beca551cda793095a6d27ba77957ba9022669af36a1a83b, 0x63e9c0311b7b261089000cf79e95091b0000d0ed11a0010c03d098224000028147cf0a0f1b8180b4064f16daac3f40000f29241c5585eaaf476b65075453645e00004f1fa6c8ab000ad6187cc31d546299ce0dac55663ac, 0x758d2489017b35f1bd186d908949287938acccfd3c185928088311ee6cfd94b069768f082a3d3412afe508d72b0ee87e800909e4fd3fc60d4b91742f406298c8d833dc596f268b223c000897c6f461b64231879a943c991a, 0x5c8ba17a003556a11899b4a4c2ae180fd327d95459ce95b4fe333ac6925807e80001e3f4a48141cd24802907156f79f3c283c66302f526aac172be96d56b4794256c93ef1c440030d42a4da313556b9256d3f5d01217a2cc, 0x2560015aaabbe64900007a148aa6a99df39df79d57dc36d07ebb9c77caf5cbe1230010c2490e6327d95459ce62a65c7dcb47590486a91e00003c2f0143c70a1f380520ef78a498c1cd2480f55656a5b4ee823ad8f1c4406a, 0x234491d7bbb2a22f00043024721036a50667063c9fa7592808837a3007f001f3af24860567e4d81c2c9394bd248002181239081b528333831e4fd3ac940441bd1fc6e6cfd94b06921ef082a3d34139395fa4d52afcc922d7, 0x5c8ba17a09f2402f00280001e1780a1e3850f9c029077bc524c60e692407aab2b52da77411d6c78e220352e45d0bd0019b4a4ca11898bc5562a6160aba3c172180fda2447891fa30db21128793667e9e0c2c940441895fc0, 0x69ac84400001e41c2f149ad84dde3c737bd0c002bb00069dc980d3408ac2354b8327d940a28b39c08c000342960500000f2921780a18c3c70a1f38e692401483bde03d49aab16d56a7754256c046f1c440030d46d189aab, 0xa3016c2444118b93b26979e3ed0898a717370bdb639d3124900000f20e178a4d6c26ef1e39bde00a3f5d80031a6ac2a34fe1fa000079070bc526b63c78e623def00587a00d2e0d3c035187e800327ad05e000069acc4f800, 0x7bc41c2f149ad8f1e3982387a9dd0200326023d2e54c0287384409f1791c2cf8d3a8d7b07ec2c53a8743d2a908354c919242570bd7d73b1fa0013ba0443a41ca498954ac2f2b30ed961732bcdb5584ac001744ee9992970f, 0x256ac8340d300003e427c600a1793ba048e11aacfd82b037289c80078f1cc6e43d1fa000079070bc526b608f858f1e39bde86001411c3d0069dc9825c40953238014b3e7384409f1783f7e3484b0360ae502300003e18005, 0x463f53ba048e034cc9880ecafe7e4841f8560abd858b3e2ab9d3b47cb5f059c2bb1608c0000f00af788385e2935b0118fd4ee8123847378e00c6988f4b84c21629d43b0c09c87a5521040bc6aaa648d64557b3e2b892697, 0x54428684cd9ad23fc11800046ad50e90729217a6dd6b3c62840000f7bc41e1800529217ab608f8e6f1c11fcc031dfea8a9839c28420b1387a08c000050069dc9825c4095323504100003c8385e2935b047c2c78f1cdef005, 0x3c02bc3368ec2ab8a14d808d897d1292178931aba4c1706994f9d23f0928fd248e0602d93256001c8a402480017bcace82c0188c8869f2b47e8007a01f87fbb078653ece0d300009e83507a3a284001490bc41d0e823, 0x9e85440000f306015360032614501196796a6ad3ba6640883cfbfd18d4c4a3850953a5242d8410754426359f2a200002a6c00608cb39261ff2e4a580029217a6cd691fe5280043a8801aca40004d86d1d83c342636e8e939, 0x357441fb83a000f403f0ffb3b478789510000153600326008d7bb02a2859cc1a7740883dcc2663ef4254ec827e4c4be894996a6ae639861e68d1291519bb3d01d3810b76941d00001ea76413f2047f442f151b4b689c0cc6, 0x1fe08d7bb129761158030500b418ac3c3208bf9959512ba001cf904208001e807e1fe08d897d100a9dd024708d56728ed102b000007823625f44029490bcfca4129d4d9426b60034ee8123846a295384a583a0fcf40a8d9c, 0x18c00007c7378f67ca500001e0e811fd100a5242f0ff2bb630698034ef2acac14a4086aeb608f8d51cc20df0a2010400452260f403f1911fe0e811b12fa2014a485e29563069a779c28123846ab394425c51d3565280007e, 0x60a721707d12bb4ae839300d42a5726c56c6ba17a47c9ca5ac73170a154560296e0011cde3d412d71ea1e96b001505e3c73624bde5d97b819cfcd6a0d4ee9c50214c3d71c29016b00173e8e9262ba0017bb00624c15970c6, 0x2405b80000f786ec0da26c2921797bb02e7e6b5894bb08a71dac30060a721707d12dc09c46dd21ef2d09806a152b9362b635d0bd23e2132d6398b850aa2b014b7000786ec0da26c2921797bb02e7e6b5894bb08a71dac300, 0xa455209048648eb31539ed3cc3940000fa426f4fd0d05ef93f8fe4e68f58c45b02625f4446d274ac781351e68e012c72dd2887118d10215353647280004f41edc175001f45361b47865b9662f45d0b90351300fb2d295a13, 0xb40ea6908c237a7e8458d0814509b1e4fe3f939a3d638225d672c751cb224cd25d241219e1999ba4369239dc54e7986d00001f484de9fa1a0bdf27f1fc9cd1eb188b752c4a5d97b819cfcd6b0060ac0be8ce51cb6e24f9c1, 0x5ef2ed803053bf029fe59a605cfcd684538ed60e42e090af54931ab18573cc1a154d9280c6277e3ea55023639a283d2223e2fa00007810b34971fe07d6b6bdd8173f35ac4a5d84538ed6180305390b8256741623f455a1f0, 0x6b0c01829c85c060762b632d7388c63d89be60cc080001ec497bcbb600c14efcace83cfcd6b02623f4727f1fc9d225a399a4d92615d47a90c666bec6d4bb1dae908d78e62d23d1dcc527c252cf3c195c996f7dec60400312, 0x3030dd4ece49ca480c080001e42ec3a5d302001892f7976c01829df8143680859a4b8ff03eb5b605cfcd684538ed60e42e05687c0be98104f0de839dd307429b1f1f913261d8486a3a5f40000f5eec0b9f9ad6252ec229c7, 0xd0c668003fc5ef2b3a0b00624c1588fd130ae06055011fc6f6a41429ba6580006040661400010b341f5adaf7605cfcd6b12976114e3b58600c14e42e090b2b3a0bd562277e0517d3032ae44f1f52ad8eb04cf6585f4001f0, 0x302604002f7604c0189305e7e6b4e42e0976114e3b5832cd8f27f1fc9cd1e56741622d3e0517b819f44f84ab25486dce21e9c8daa1b9ddac042e731bd9bb521662cdca6cfda019acdc700dfb543420013ba04429a5d92b5a, 0xaaa6f4c19ed822688e016f10b08edcab911c214005bad0c9f4d100001ebde56741600c0989311fa29b24c2ba7612186157d8da9763b5d211a62d23d1d93f86d662cfcc47832b932defbd8990005ef2b3a0b11600659a79a1, 0x622b31fdacdca6cfda015d94068abea443347dcd100004ec4988af7ac466b2ba399b26880000fe3e8790db6a7392ad7be4fc9cd1dfe59a6252ec2297b819cfcd6b02fa374af2e1011b31923bfb262b5566dcfca64999fb40, 0x68e604992774368123846a10a68aa1812bcc60cd2ab757682b1f0da000c497bcbbe7e8358130060a6b4e42e0958114e3b582045ee0661fafc7d4d2800a21f453ba048d4c4a3871f43c86db5266738bdf27e4e68f2ecbdc0c, 0xb349713ba04957cfcd6b125ef2ec229c7959d0580305622368cb5303bf1c2b04cf6584c80000f0216692e3fc0fad6d7bb02e7e6b5894bb08a71dac30060a72170485959d05eab11fa2ad0f80da2fa659a7b6381593f8fe4e, 0xe7e8358130060a6b4e42e0958114e3b58204f5642fe1006042cd271578db1b1a9541d38332ace7ea931f9ad0e83f45c5423376b31c08484b8ff1ada774cc810f84419a20d8fbb5926417898172c58f68934b626400001810, 0x5eec018131260bcfcd69c85c1f865d84538ed6242cace82f57e8ec56c69c55e39b7386edb620e73b1514ace0ca59959eace7ea931c53926d2109d309e264525f6b7f934308dec6f8e224448800d8ae6dce454ca4c497bcbb, 0x254d1e5a510ba42366321cb9f0d6790b261c0ed6fee20c3984b900001e7c17bb02e7e6b5894bb08a71dac30060a721704ace82c47e8b8159824727f1f25593a5a347a2174846cc631691d0e2df26400001810b341f53ba04, 0x2e51c0ef932c3c4c8001f00bdcfcd6b125ef2ec229c741bf4401a772608123846a265878b971f8a8d0938b9b29994a9852ba2a95cb900001ebde56741622c01a7cab605cfcd6b12976114e3b5860a7217064e739bab62e4f, 0x2e0482569bda83406851320003c4f19390064c25a87e7a1478b700001ff44990f13c65b8980030d49b0da3b078653d72599ba4ba046af4a3b1f06d9320012d69607e2dc0002f3125ef2ed803053e1668b70034ee4c12e204, 0x69e42c12800292178f1d260465c01285c7cf0a1897d100a00d3b9300208123846a1cf3b68814aa1842e808c62642982e0002921797bb02e7e6b5894bb08a71dac30060a721707d1264618b70100062a5361b4272d8cc60e6, 0x9d336e8656c04f41a83adc3fee0602d0f91017001a772608113352596d1c23570fa3b3b688061b382c9c5e553640e800005368ec1e1d150b800011af7959d058031100a5242f18c3c70a1f38252e0170da3b078648256d57, 0xd1ca9099000d8b93f9fa0d624c47e8b8180b3282e4e530c1f4fe973ca6c2985b3f681984630005eec0988827a0d41cffd9c96c2c987061dc59842e00037a6ae5a84100003c11af7600c4982b02fa2014a485e07410412cb0, 0x2642c99fd690427504e16e2cb08f9d16690f959b11320004549805e2bc398a4cb996b6307896e00003c11cf7d8a86f8f83a0064549805e29306c4795e1ccbdd894bbe7e6b642b0060b9572d9b8364d825ae3e24c88905569, 0x2654266844005c4c80000f0473df62e4f07400c8a8fc260178a4c1b11ebdd7c3116012b3a0fd19dad1dc334fdd4398af31200a9dd024708d54439f9ad41a53063442076c0820adfdc41853370f60a721704bb08a71dac12a, 0x625f44028034ee4c08aa048e11a82093297138450d6924c52dd64e50fa4c80000f00a08fe8a774091a98947007400c8a9300bc5260d88f2bcbe0730fc5ef2b3a0f3f35a835803119db4427b94cdd5b1727b4770cd3c63442, 0x60a7217020d623f469c86a152465723632732d17418628cc897a4658f9600b9c8829f2b6c656b37a520174420d61200c88687252ce2b360501d9d36c2f9c2243adf5050003b9c502960000785e2920ea0d88f2bc3987e023, 0x66c1d9d348a6d2b001d00001e08d897d100a5242f03a1f8be0991b424a9b1d83c30506ae9314f1fa491c0c05b260a00000f00a4c9e1bb03682853603a24a178a4c1b11e5797c0e61f808d7bb02e7e6b5894bb08a71dac300, 0x46bdd81300624c179f9ad390b825d84538ed60da125a722a5b19192721a9722e85e9195e1bb0aae526c00a16232d191186fa31f0b994fb183f07e9bd290c8591a0d28c0a2564d09a40b8184429801ac4370387252c1b1c5, 0x256015e19b476155c50a6c046bdd894bbe7e6b642845600c15eab11fa25242f0e62bc4969c86a15246572139968ba0c33225e91963e5802e7220a7d8c074065b31c452b1543ae4e1641872a83a00003c7305e2bc0153612b, 0x4ee812353128e000c980a1aae491c0c05a1d456c996c10c094b3cb9a286ae5c12b00052412ce904a0001d0037ee560d588600008d897d100a5242f1b44d8ec1e18a1aae0ea8638180b4564459329f630b80ff9d20e80000f, 0x62501402fd14ee8123547070332a7bec5c9f3b49200326009413d06a0e1729285c00001411fd10749dd0246a6251c07f87e7a16709580001e01411fd10749dd0246a6251c095d10294491c0c05b264900000f00a08fe883a, 0xaae4ad9608604b208b3cb92666ae7a4dd98d4801280001e08d890050749dd02470fa31a82e5571424924412b04b20899cf49bb31acf92b00003c02823fa20e93ba048d4c4a385102944ac2e4f49bb31acf85c00008c1d510, 0x90b2b3a0bd51432e0956c56c6af1cdb9c258839cec5452b38094e52ccb2f14e05c9ad34e7085c00001411fd10749dd0246a6251c00193030c1f68d05c00001411fd10749dd0246a6251c001af7959d05803112492202e0a1, 0x4091a989470260e06028c6b26318000251cc178af03a0064c08a8411f808d7bcace82c0188d106592e04300004a3982f15e07400c98115082be07e005047f453ba048d4c4a380285eec0b9f9ad976114e3b58600c14e42e0, 0x956c0989305e7e6b4e42e0976114e3b580b93df6292a9db93da3924dd468c7305e2bc00c98115082be0a4d8069f0d6204d005c4ac0000f9e5841a792400008f9f9ad00a8342e14c0753de768860060948a85e2bc39be8a77, 0x8e09981417b292fc8c1c8241eff099b983ef60030ee25340d9a7cfb9ff1e21982198e134171d44a45aa652d52624b038078c0601400005047f441d2774091aa55ba60c827b0112c00003c128fc10c08d88af76012b3a083a, 0xaab68a4d823000318028050004ae8480500a000078251f821811b115eec02567410752ad8131260bcfcd69c85c12ec229c76b01727bec52553b727b47249ba8d180541a5307305e2bc00c98115082be21041bfa29dd0246a, 0x5ef1b92e0259360e878b7a25f7b19a91fa741040000f4b91b89c0b463701c8fb35b364d41453a074001f709b0500017b91304b01ecd02500001407af722602dde37a25f7b19e15f04a0000280f3566f45a41b840f4863c6b, 0x4b8cb8c151b115518081916f53584300000b209f904d1f29702f37a0bb6682f00001e01426a5c7e5208c1824944a769d11f6377b1de05e00061a5385c000015f948230609284ca253aea5ab3bda741340000501e4e05a00b, 0x267ddcc0c65996f2d599f18c0001a22018c0024206d4a1e4fd3b33830b2501106f8dee8c9839768eed9901375e04c004840da943c9fa766706164a0220df1bdd193d841521dbc21140000284d1f34254ec82306fc82e05e, 0x3e0001a21f18c00002be71b726c058b45ee44dae9aba44234458130dbf18c9b3218c15a30c450f612c0fcc85bef240f80000a64e42793f4e1b52808ad78b25017c60a403017f81ee441bdd11a776cc9d7af722602e9273b, 0xda02cc9831769cd8cf5080f631a47c3e3ee7b45012b000e450292400001407c9b08202c5a3e75ee44c78b5d357488469381a102e9237a10df18450a80dbe8cc987d6b75986d91fa7407c18bb4e6c67add87b18d23cfb856, 0x2f1d6deb8ce03a15c2b0780f34ccfbcc89d600a2a1176c2ced8f39c43d94c27697004000270506c413800686c80d002800000af417bba79081b528333115af089c488b61400edd103a00002af72c86ac5a7c61142a089813, 0x5ee07c978020040000780593600c2080b168f9d7b9131e2d74d5d2211a4e06840b116dc242193f8deeac0d2474ede93ba6640821aa9793f4e1b52808ad78b250100cf477b2cc11f7a14e8924e5256149996bd05e468dbfaa, 0xb15611470b10000157b88622604c059933e1694ba85da43668b68550fad6d6656518561a5b11f59e2102b800722154a196d2bf5942a8000688040f80000a1f5ad8c242636e8f81d00000c9c2774cc81242193f8deeac0d52, 0xa4e05a2f710df18450a8016268685228e4234140b19d341a83d1f16200007d63327213c9fa70da940456bc5920c79b7c27e2808833c2f03f1be0a4d7245e1ca3337e7ced608135c04efc2bb4f46bdc920c6acc47f070b1, 0x5ee44c18bb4785cdbe081ff0293458b92a986215e695d8a45f8f8b10003c4d8dc722e0017b91301664ee3138162f152e05db342c4000055ee44c05dc627064e3505310c15e4dbe75cc7dc588ff0fcf42e7d1f30c30858800, 0x24cdc058852665af7d53af2f0f5c8ba725ac6e695a7199a62762a87b16c6b048b1001213c9993115ced6086d4a0af34ae97d8a6250dd4c5e445c002774cc81242193f8deeac0d52b0400c36a50f27e9c456bc59280883333, 0xf7560401af722602c9c0410054842b8f100400001841270bdc4300b7ce0080ec071620080000f00a009f3c9b0064e05a27740921036a50f27e9c456bc5928088300c327ced60fc6f74bdc89fa363766caf88d98c0a10e5cf, 0x24959a6b32e00400007af700621a42793f4e1b52808ad7864e3725c0aef16c038d7a17fdc081f6357a1da0a722e0000280f016bdc89d3724ce9c435219349702bb8d7a114a6b5af30c2c40041b8dd3a42b80000b210c9fc6, 0x7584ac001af1e26f5972b06b645c2a917000fb9cfb1c7c09b572d9a22e0017b9130163fc3f5db1620000280ff8dee97b91390802cc9803b0554ac0802b9571846cc678e0a0789e3778e9e9b9262c82c48bd95be4e048fd80, 0x453d2e8b1d76f9e1892c25f1b92e057a4d41c50f352604bc003ee4744c00000f5ee2180114f4ba2c618be725926c7b80b6e5688a991f0513ef00b5b25e0000280f226591ec1af2da6f48b92b9ca36e1b8742580003e877, 0x254812a4c6a0954fe88143001209f959a0204e400005d8bc7f273f290460c124a279e63bb2c84aa6314c2c882464c899000855db09900000453d2e8b1d763dd7b91301621897da00bb1b92e59aa4c609974b425e0017b886, 0x9464e4f1b5d356949d4ab030cdc1811c76b0c01829c85c050e4f946af588d363274ee810a18005ef2b3a0b006225ef9fec5e3f93b2794f6589de55a1b43d3510236a41f3ff2bb39670cef65e6128c000c30a92700453bcab, 0x1523cd581860bcbdd814bb08bcfcd69c76b0c01829c85c12b3a0b11a12a74c1bf269c9dc952048d51d6731912900000280fd8b93f8fe4e306fc854a9d9444cac01380bcbde5d845e7e6b4d20f3a489664102430b2b3a08bb, 0x4b22ecd5ca3286520a5a6c4ef2ac955e5a214fe6ea0497127d07a3ecae16d2b6cb8c2560b1b6974d0103cdba2860032b65c6405600000fd8a2a55818653b288995802701797bcace82c0188d09af51d5961919cc52c00005, 0x5ef2b3a0f3f35b93b27ee2352428a36532c6cfe11962cab96c2894600003c02ec5152a7651132b004e09c9e30bcbdd814bb08bcfcd69c76b0fca4118304993cd2185600c14e42e0959d078fe4e68ec45580f3753491aea52, 0x1e016513f290460c126c5c9e2a54e932b004e02f2f79761179f9ad34861580305959d058897be3f9389c9e328729e8db5329ecb255a1b43cda8a315868043729d027b0ce0b34232cb9572d8512720036294f437c7d0f36a, 0x1ca5d4728007f8bdd813123e0525f6b7f9345d6dc0c237b39046976a4e7812b14800003c02c82d8b93c54a9d9444cac01380bcbde5d845e7e6b4d21834b950cbdc0ce3efc81257a4d92813bbfba3c810933278e1670a1800, 0x302214930c2b9f280428004ee813e88030216692e35b0fabdd8173f35ac4a5d84538ed6180305390b804892a2f7031fdf1f912520c0c6a8e12b3a0b1132cd3c6d64fc9cd1dc0bfc5687c2aacb4307442bec1110a39442800, 0x12286d0f08528cda8f1b98ca6cfda019a12200002ec51524e02f311e3f93e413f24ba86d0f0856d456329b401220013ba04006042cd25c6b61f57bb02e7e6b5894bb08a71dac30060a721700912545ee063fbe3f224a43fc, 0x492894ed874ba53c6d2bea282440000f944a77628a92656009c05e625f444885e00003c02ec5152a7651132b004e02f73f35abdd803026225ef8fe4ec9efca41183048c165dc0c08a690c29394b81f5add43598b34a1a5d, 0x8a8a55b620e73b94a68d63324a92b229c978d8992a3eaf483c2e00001ea76515804d8976bd0e500003c02af7600179f94823060925129de3e2a72739c1224e2c048818a6144880001e0142e26c5ef2b3a0b00622fca41183, 0x9b21f9e859c12200007805318645d5bd82c9364a9d679ae3dc2f00000a03c2f3f290460c12509944a757bf3f622f5589302600c165d9ad08b214e41c75c0d6048b6330b38a4418cb00dc0728034ef22538abc7361709c204, 0xb8134430034d8178488cb03c54e6bcda544078000051fef40f8151778591df8cb1960006590776e32c0039f722fb84b0f1196536275f2c0e39465800722e7d2eaabacf7c0f48e5000015898f92403de46bab6ba592b3953, 0x2c91f889d376aa1700586a5c8ba17a321646a8a18186ba54b0729ce828a2fb284562c77a7f070350a348386168b5c49900006881c8380006851072800722fb8c505c0000160d8247f83c41200000afc8c1c8253b28a84824, 0x31c9fe29a5f1e993b3cc5413600002aa22c91f889d376ab4eaa080b5e8c8591c301dc6152597e39d052965514c23200000f0038407709b000e45cf801002003e5fca003a94968c89f13446909b29c758f7d2200200007805, 0x31c9fe29a5f1e993b3cc54136000078052c91f889d37930a89aad3a1f2a112e94a0b802d9b9200d4b91742f426512c4ddd2c2e989468010020000280f4ba5923f113a6ed542e00b66e1a9722e8152a8a1809b19038ce27d4, 0x1e480f186a5c8ba17a47e54459089c3003d4dc058f90b8d564c284a7550400aab2d15b84d986a58394e7551516713b28e3a4648c0080000a03c352e45d0bd0b247e2274dc0581e6ab5b94685c1530c225d6519038ce27d4, 0xd4b91742f4544592185f0627489aab1d93026c72dd251a73a7f28b62c4b4003ee7223246480000a03cc31af2da6f63f2a22c90c00f1532613704dd6ba571cde38e53ae73aa8a8b389d9471d23246320003913aa26c00005, 0x26bcb69bd24078c352e45d0bd190b235445908981e1903266d47325a976b59326aac4c9ccf2be650d4d4142c12e1d60d519000300cfe1aa50c00005240a88b228dc031f3e611e38949c9c8007dc9789900000a03cc31bd, 0xc9d9e62a14400003c0280b03238e918ee1f71061fc1481c2709c80000a004d79bd24078c352e45d0bd23f2a222661864193f8c02e3e7bab5f66a4f92d2a64c26e1d778e3200000519348a8e3132244b400112c0244800005, 0x2c8518685276263ec0b1979e4355d614600063a184530db544e71af37ad564c09ba463eca300000b12cd796d37a1a9722e85e8c85918a95445921801e2a64c26e09bad71cde39d7016a3547d65272713ea18e4ff14d2f8f4, 0x5e8a88b20d0a4ec4c8f44f29000002c7303d3cab75616aa3b868017626356f99460001a9722e85e82a61801ef99f50c727f8a61b4a325fc9d1512de79fde3d199d860d00139d0040000140798e86114c36d5139c6bcdeaa2, 0x716288a5a7981c240a400000a5243090f297311b094b00195733092296003226356c2524003917dc518a40009271e0cc146000481514da19312cf1af4642c8cb211303c51946a8f389594a40f99304e49913900001639920, 0x8fca88b201e9d278c9000137a5b4d78c889651064cda8e60109c99301634189df04bb632be9484a44b566016a7e0040011325b6689680001e014058d00dbf18c9c735e8c859181ea4e058242cca9865e0a05b8be5223a071, 0xad454c980c8b0e4e66f4b11b85f9d60e728892ce755151648fb280100064fe316af745100012d2724809c80001f396c38ee27200007c4bb0e3b89680030c012958c80000157a32164681872c140080000280f0d4b91742f4]
private def sub_c_0_9 : List Nat := [0x2411f8b251d93f55c352e45d0bd190b235452e1d60e71dc354c30b5acd456f9a8d23c01fe37a307cb6fdd7c00d2cca0a039f7c8245a80001e014352e45d0bd0898248fca88b243003c006373ed9346f4789af73d6812ed7a, 0x4a1e4c1cfa776801829332013af5ec9b7776034030007220d00680d001dcc0480900002420009000cd08338032865431f627201fc2041a77cb2c2000020ce00ca994668ccde73d90c6e4066900800e8dff28a0c600007805, 0x2ec24321078747674d5793e78c9050a9b8d54a9d37be06f52ed80b196805a80939d052a888813e2f16d85b22517e2622602e1ae077c60db1d038b8b145668a5a528ae00400197a7e50c03009000580c9fc6f461b6427ba, 0xc6003e5ea53d073ed7863000ec21e840000e45f71a601a000898248fca8800c37a0e0366e46e7db6e00080000a59283c7e74e6be89c3754444daa9532eb36a3400d00003c0286a5c8ba17a32164644c1247e5445921801e, 0x3aec4ca9c8dada1fe5a3ac1ab4fc038b539d05145adb326004000fbf8de8c1f7c00d22d7e2a0916a0001a15016a0015107f1ca01aba07f00001489824544592181ce8295444409f178b6c31e014a45669387f000e45cf863, 0x2260923f16435e5a35dc9aa6ea10648f39304e2e90cd0000163f1642263e589a5ca6e6f4789af0baeb2cd1820fe0000780522609151164860078352e45d0bd190b230026326ecc626ef604d00d49e100b69af1173a6854db, 0x7c41724c5202000000280f0ff1f9511642274de8f8f193e176d01384ba156f80e72604000007f2c844c6e3b019a4007896d0ba4c89c59a0aad6e5a0cd00003c02913048e9e4d3d8508600f193814c4000000501eec06e07f, 0x8f8394c9f6539ca2c8f00000a03c352e45d0bd190b23860018aca8d82949cc9eda4a4b6c8959b200001cfbee74a1fc0000554444c120010fe334801bda83269ab53a00200007aa22006bcb46bb66f7c0800000fe44c12100, 0x5c8ba17a0a914ea39da3c2cf441d5067928800272ce90083225a48d0080000287fa3f3a63713200003c0281e002f9e1892c0d4b91742f4226591ec1af37abfa4dc7e5450c21bd071421fe89d1f7864c25a0c9ada402ba601, 0x35e6f57f49b8fca8a1811e9ca4c82b88ba4401092c2496854c728c99fc739e1d5111027c5e47c22405fd186d908943c9b33f4f06164a0220c512f9acf81c41dda3bb2365208f000068820a400030c468838aab6441c0006a, 0x5d0bd2180c97874ac729ceaa22204f8bc8f84498d817f461b642250f26ccfd3c1859280883144be6b3e07107768eec8d9481100000280f226f60d7953261090644e929a0000280f03c005f3c312581a9722e85e844cb23d8, 0xaf43ba5889f2fceb0738c649673aa8a8b247d946300000a1a9722e85e8c8591993f8de8c36c8407cb33dd0b5f8043d992528296a9da0c618c001c89be13e0000280f0d4b91741137b06bc7894dbe02207b888000618352e4, 0xa03c6301e2c8a8a3f001936f9e1892c5fc4c889bd837a15e910881a022ef81538493a5084de25b5e88380001e0140f1645451f800c9b7cf0c4962fe26444dec1bd0af488440d0116478d7c3024a3de46ce9be0840a9d87, 0x5928088312d59e355d600981c51326ee2cf4420b0ae0210000352e45d0bd054ec50c22cb3ce7bcab1514daa05ad905dae336f82ce859440000164206d4a0cce0c793f4e2a6a45f307ca5487e4e25a00146817be635489000, 0x421600844ad13e2d47d9ceaa2a2c91f6516a000c9fc60db2109683ef262d567fc2665e9e071adf0c4485a8000d4b91742f415229d4abb4c9c2a8308b2caa4480000f0d4b91742f41523bab31123261b642250f26ccfd3c18, 0x83029d64a95062ed10164e52c0e4308547a70533da645b766c1c80000a03e180171ab4fd8a80739ca2c6300000a03c8f01e002f9e1892c226591ec1af1e26f57f49b8fca8a181320ae22e910d011031883a5d6e576ca98c9, 0x5ee44c05cd72a6aae6c5797cf1bad00540000140791303c5915147e00326df3afe862f60de9af2581a854ae45d0bd190b2323c2d61bd071421fe89d1f7864c23756aada3266fa5db003b863193f8c1b6427ba4a1e4d99fa7, 0x23e4005f00000a03e4206d4a1e4fd3b33830b2501106f8dee8c99171dc1a854ae414ea55740317859397a32152dfc430b237a79ee0a2645b766c5c000722e7df70b817c7c8722e19b819c019af1f51a28e8c12a73685a800, 0x19f1bdd00b3260c5e173652dfc41fb187a7cefc087266d89acda4d583315942527e6b0afa2d792a0fc000059081b528333831e4fd3fc6f7402fd195914ea5693831c9c94830db0182000649af37a02c1c8b5ada2e27dcb4, 0x1e01489bd82da1fe8200ba3e6f642793f4e1b5287c63273ee5a11f0d42a5722e85e8c8591c140b6b6e2fca98c41ac388c107fb088d872dc4d187c6451463180000f00a1a9722e85e82a64206d4a1e4fd3b33830b2501106, 0x3c02c84f27e9c36a5066706164a021e044dec16d0ff41005d1f35f44cde80cf8dee8c98c622e3b85c06a5c8ba17a3216470502dadb8bf18affbacb361ac1f852665af417a372346dfd5178eb60f33c8cea7ca6c1f800, 0x56a2d01258c93653ef803f00003c029137b06bc0f0392db36013d07a26285e18c90ff37e8200ba3e3c63dc3737bf1bdd06d3262f81fc9b9ba19c352e45d0bd190b2382816d6dc5f953188318710be949c5aa7a4e288a583f, 0xc9b6fb228b24b231a6207b19c001f739128d23c518c600001407927be02f80046e4205d66b8b800003c0280b07244c0f03f8dc84033bd82db36013d07a3e0fc00126a0d59e6b8f70ce0000781307244c0f03f24d41a6c4e9, 0x152b91742f405e0c5e173652dfc7c0bd3e7693560b922f0b806bda54a439ee931805e000028130d4b91742f4642c8e0a484f27e9c36a5066706164a02019f1bdd00b327b0ba58526640bc8df8119ddc81780000a2a371346, 0x7033609392d2583380000501e0781f8e62260e405be72402e26bc8678755e854d93c768290a5d2db5a05f49fa3a23417cfbae63b8c35d205e0000280f01644e909bd02721036a50f27e9d99c18592808837c6f7464c8f86a, 0x592808833c23260c7e0a4d7e7cdbe100ce76b045421019d5f6850f01c83eb2710f19c003b9c641f40038fad752b7d07200001e0153614f761219e18a1420976c60ff016bdc89fc6f7544a93193836399e902405e6f4b6c9b, 0x785e0409fc63260c7e0a4d7245e17013b70bcdbe13b4018b586738103e2daa064e27e3380077316c2d8006bb14355d2e94f1623dd7b81e072151080ce2a6aaebc8ce00007be3075908b58a7ebb4ba1b528333f27e9c456bc, 0xf82935c91785c0a5b9b73b583ee97b9130169b1d821078749a890a1b183fe5f30ec9b93c87caea8435c800005ee2847d01e0721502a0000daed018fc6f75e8cc9b8180a07ed20fa001aec4506d4a1213c9fa7d78b2501106, 0x2602fe31939af40c33827a0f1ec3fd1f0ec1d8000344161d80025d29e2c75d8f70da940457c65ee284670fa0a80781ca10201632930768721c6819535575e42a000027213c9fa70da940456bc592808833c2f03f18c9831, 0x63f0526bf37680339dac103e2db270e416c00002bc35ee4c06488a0da94242793f4faf164a0220cf0bc0fc63260c7e0a4d724ed3dd113017e8c3b1648fc0e69bb8180a07cdedf5c9d49cae0760000157b9307861b5da113, 0xf4e1b5286bc5928094b106151ee97b91302602de19300ecb583a8b603c0e66b86704f0de83c7b8731ca8f8728dd2fabea7307f038c609019c19c000135ee9e5538d219c0024206d4a0ccfc9fa7115af164a0220cf0be3193, 0x22602ee351280a0783a8000db21128793f4e22b5e2c940441be37ba3261488d3bb6646df5eaf722660c0f1c20ce0017b913016974a78546270c6d0054000974a78b10a819c2a00000a53f5d8f74bbf1845193063f0642793, 0x80a948a38390c734c5b00000b0d22094112000002af722602c0125d29f680c985b8dc4bc352e45d0bd054c84f261b7e3054664940291b7f4faf4450a8f74c6ecd11b4a5b89a3457c81914a08c60ec0000114f4bbf1bdd2f7, 0x25e1a9722e85e8c859180229e97458af72260920a076017680c985bd763de5a0b616c0000292f0d4b91742f40db21128793f4e22b5e2c940441be30020a8cc9d79930a46df5e94f4ba2c4547ba5ee44c0597e30915f3d11b, 0x29e974588545ee44c0980b326092d046e0cf49a0a0765b619c000055ee44c058024ba53ed046e0ea0909786a5c8ba17a3216462a6427930dbf182a3324a064c291b7f4faf45888a15004e0a05b0ec2405b0ee0ec00002813, 0x49747b86793614a372106e5688a98c90040000780500419e18c827cf26c978a9909e4c36fc60a8cc9281930a46dfd3ebd29e97458ebb5ee44c3ad267b06f4b6d6b2a60fdc0941a7e1480000525e1a9722e85e8c8591802, 0x1fe210f049f59f7c2fd31a52bb15ce07500003e3700b5ee149b95a298cf1c140670064908fcd6acccb83380001e02e37052b44bddb92102a61503380001e0097bbc70515a82a00000abdc8980b936ef2d005200003c05af7, 0x5c8321740b10000097b9131fef40f859c86224000005004bdc8980b1e278da7243652f403b00000a03d7b82878e234338b48dc00a42793f4e1b52808ad79f1bdd01301664c01a772484e102587acd1a8bb47023f51ae7126, 0x5ee44c05993703016d28c600001433802168235e3875420bdc2a1302d02c49c06a5c8ba17a321646aaca980b6fe44d0370316c49a83164ad031878bd069d6705b000011414630002083205b00001f61cc3124b9c1a8930ff, 0xce0085a3c71624e0549530511ba42793f4e1b52808ad7864df3c311354101cb81c374fefd03e52a43f2703e00003c468755ee8402a130016dfd559680ec2405b3c798d1b8011132ea31abd0392733626f12016c003e37ba, 0x2eb484de8f12da93cf849fb711fb0387607c0003b00324847eb98760008403a9530ec0026c4d72401d40000507c19c5a46e016bde4dbe7a441644d0670002da4d83e07c0000280f11a1d57ba100a84c005b7f5565a03b090, 0x5e8c86f68c96470502dadb162eb2ff871182e245b06330c94ac3c572fc2d80000f005f1bdd2f732726df3e2607e5f8ba0b6000e464e0b10003c52e13523e19d8dbe765d3f04800073e56c3380000abdc8980b8dcdfc1f067, 0x54e3487d00001f3ec608ee050ad6e956530c3040000f9f785c770c10000fabcaf727047c12d730fa0940000f00a0f8017c61142a3dd2f722604c0599304f0de8350774e1fe8f9bd12000c350a96266be342e4a3b44d74130, 0x5e0000291307202c5c1930261a9722e85e8c8591c140b62c642793f4e1b528333830b25010f0f47f180f06b0e31d1c58a21f43ba5a3182fcfe2620a53b029400005326b6c2d813f8dee83680b226046cd05f4a515ca5a79, 0x786482909af37a00be37ba027e8c46dc34a495ae90e781c2a98c5b2ae71f01780000a03c1781e07e39889839016f9c900b89af219e1d57a15364f198c02664d2e8c123e1a9722e85e8c8591c140b713052d68bdaad64fdf0, 0x7ce78c1f579004bdc8980bb414841280335e54c3abb07860bc5f32993e0bc0000501e64e6c3e75ee44c059e3b400945486d4a1210456bcf27e9c1f57900654eb412618c1d5d802f82229c18f360d4b91742f452b93830bb4, 0x5ee44c099930061a890153626b903aae890cf0d7a321aaec8e0a05b1620c6260721f028d9b03f11b67c2f8ce166d8a7703f00001407bc390c0097b9130174de8e9bd93e102f802807e003e37ba01723e3a40506200002cd8, 0x6271a93ba0414a000078026a649a4206d4a1e4fd388ad78b2501106327cefe37ba2572193bd7b08e8105564d8e0eed85ca11676cc5280000a03c17cd83c75a0930e63180fabc8029081b528793f4e22b5e2c940441be30a8, 0x7365360912a735c1280001e0f8014840da943c9fa7115af164a0220df1bdd2f722602cc9d799b078df38e6ad04981783f0ba47c12a5c0ced4eb9d1293e609970932e22942a15308f93585b0e96f3f47b025000970c98a5, 0x2dae9d5a83e005f18450a822604cc98030d4c4d55ae4be0ba24fc739babd190dedad4c8c933ab4d90509005b1620c62607105ee2c1780001e1b7e319356a0cef83b4a0617c5527905e0001f2f72262d81298390413443024, 0x4efb15022bc4e2e6dce36c8a9a5b2933d063cdbe0fc20d29d1f8dda06200001484f27e9fe37ba0dbe8fe041c4e4946ed0310000157b8252dae9c1f113837364178864b847c2b9e37cec6c2e982a360bc0000f00b06d7b825, 0xb9e0beb2986066001c8bee12c57d19d2cb9e3c41780000a03c1f0025ee44c0599304a5b55aba705eea690c9b7cf3a5ec0b45f1090935a211a0c45f56a8631a93ba0404a00001484f27e9c36a50115af164fc65ee64ca9b1a, 0x1644e3f5373065b41f0f107f5ac8f9bd5450c0c9d65304cb9a205db402d52e0260c60980000501e0cd7b96401644e3f5371e26f55103e1681049c08b1a01566e38c23f5981f80000abdcb200b2271fa9b96d3063c6ed938, 0x1644e3f5375441485a83300001407af704a590059138fd4dcc18f107c00a4206d4a1e4fd388ad78b2501106f8dee801a774080cc1fd12af6098c307d0eed4d97047c9ac2d87656cb92dd4b1b34e54ac1300000abdc01964, 0xa994fc0897e02600002833168bdc12826072590059138fd4dcc183ea3e31a83be79d2150002f704a0981cb138623182900000a03c132f704a590059138fd4dcb69831e2a881f002ad654c19df06270c6d00330000157b964, 0xad21041300000a03e0d813924f403f0ff07c0097b91301664ca8d37937209e296d9b60c6f6df05440940000501e0097b91302602cc98252c8a8a3f53737a0981c9af7020cc5a03f0d4b91742f4642c8e0a0520a82d56de1b, 0x263fcc887e7a016412d1f1a16e2cf5062c926c5a52205137018dedacf0c635277408008000130fc3fc1f0025ee64c12d062c8099898034ee105025698d40c6b3825000bdc12964a0c04de807e1fe0f80159cbda4c018803, 0xd72060c77831edcebf83d9f27fea0abea1d28a9d8826000017e676580a6b2920260000140780237a164d59137b0f9c05d417a463009d211a53712e09323e05ddc025000fb897013000e447080b000014c9af701644c0103e, 0x11a78e18026afb58d2ea8db8785e7f1c4fa86393fc534be3d3276798a80fc0000504c0cfe60bc80a0fa920260000d09f03e000f9dc0bec063f50c727f667fbd2fa5bc9c0cc003ee28a0c4000027cf00d28070526099f6068, 0x82317c4adac9a1c3a08f23c41a1f573b1ec8b1157f17c61480006df9d5f35cf3a83ee3e01fd47e0d3c6a3c10820000280f004094352e45d0bd0019bd74e164899ab7b002ea0bd231804e9bc7e24034a6e1539aef0d360a9, 0x4a0f087904100000b26e4e852fe7e1058e75cd3e4880f27b148d41cf761042a3e585705c4122b181d3c6b33369ef6c743c1592a54725f3bea8624fad697d7b5870410000d07605400000be67d4031dfcc727ff0714d4c793, 0x274de3f1201a5370a9cd790cf0c54ec5f26a2c3d1ce1010a5fcfc9f841639d73408231430a507c2ed33db3332be59e6fb47a7f356c83d4c8a99e8f9538ce505cd241f665efa53142e104000027f3f082c73a10193420fde, 0x3c0280207e094352e45d0bd190b2337a164d59137b002c693d2a826326e0032a6481f3813a430c029041eca2920a2db53405e7f0ee082000078050050c01f85204a1a9722e85e800cdeba70b244cd5bd8017505e918c, 0x37ae9c2c913356f6005d417a463009d378fc480694dc2a735d363e7a430c020ce2825195468199ad5ceb33490d3f30c75518a6b6ce70f4359c0f3dc345bb0201f80000a00a02867a4873891a8beca1a400005ab701692067, 0x976114e3b58600c14e42e0fa3504d59bd6ba78df3d2104a2a5b1ce28154064403f0009700859aa366081280001e016a09ab37a44c2cbd87a4631f380b0274841280307ec4c0980001e0140103f04a1a9722e85e8c8591803, 0x7e6acde8414b83cc36be75f8bec4d52c1fe60acc041000014d59bd2a20965f9e30da0000100501e0fc09b02e7e6b5894bb08a71dac30060a721707d1a826f4018a9626bf5b1ce27034040384100000802813605cfcd6b12, 0x622af34b979d8ac81929a3c9fa1a5790d12600001013fa2e053ba04605cfcd6b12976114e3b58959d0506b0060ac46a0c889125004504a8a8af138b9b6d994b4b11d640c974309100003f10d80702228001198a41b400005, 0xb9e2468536325539993c70a3b6728809100000802a7740826809b02e7e6b5894bb08a71dac30060a721704ace82c47e8d4137ae0448caf69ed8c4504ae3e24f2705137243342891000008028f19252b3a0f3f35ac0189305, 0x97e78c20d553ba0fc79813604c4be8d4114d6686d07d43821cf04b648812e6ccdc86d118108210000080283f1e610409b02e7e6b5894bb08a71dac30060a721705413566f64dbe7904bf17f2fb1354b13b8ff0da6083ba04, 0x401409b02e7e6b5894bb08a71dac30060a721707d1a826acde83f04200c54afe6c6546714bf7d94064402100000802813959d0580312623f46a09ab37a244a8cbf3c60849c10b910d3e80860042000028023566f448951, 0xe82c46a09ab37a01e57b4f6c793f8f92ac9d399a3b278e17968ed100c0001cf9560820000100501e0861409a7a01f87f813605cfcd6b12976114e3b58600c14e42e0fa3504d59bd0062a634b635fd38a57d5570201c1f800, 0x1fefc98173f35ac4a5d84538ed6180305390b83e8d413566f6aaa5ca966083be240829dd02060703429b192a9ccc9e3851db394402080001e0140127740804e5589a0daf403f302e7e6b5894bb08a71dac30060a721704ac, 0x26c0b9f9ad6252ec229c76b0c01829c85c1504d5a7725481133087a3ecbc79dceb314403ed1d9ccc9c438004ee81009b12fa3504d5a5c78b66311986a2139a8ec7010e00234afe0c00000100507e04c10c281341b5e807e, 0x390b82a09bd0430a2358419360fdb1ce295e246440130000080280f3560861409a1fe1f9e80410c126c1f8130db1ae56741e7e6b58031260ac46a09bde3e21e4493895ed3c48d8007e00007b12fa2e0602d9612200001005, 0xdf4c8208007dc0fc1f800f943104addb07e00089c311b8ec0ba8cb9ae08c00005a0d41e8f821000014de9ab04604e373ed0162687f87e7a03880980000a04cc619113404c0000200a04d8173f35ac4a5d84538ed6180305, 0xa3e3c4b6d0793f36093be7c2f6809c041000014078026aa13489c300069dc8fa04c2a4e0c132ebb76781f8f177941c6dda2ace619e3c6a15ff3040765852fe545fc239c1600a73a0cf602bd899155169da0547ca20a508b3, 0x76000d3b8f3270812e70af08200002c2086ee9e6e00d3182540000510f41a83d1f10e0000288709a44ebcd692daad45a537a746ac680870000142691324c2129bd072db5e44380000a03c269136aa08c0184123e4987fd37, 0x80284d2275cc3e817270268930ffa6e3c6d04d87ce2940059e07ef426c09a00003c2084d10f081f13650b97c84aba2af23fc2caab0069dc799384085c6e707d15f6144b00001e13420887840f89b2df212ae887fd67, 0xb0e3c6d013812c000028417da294af913a8c871cf11f2480842689624c2689c5ceb0a2bc4b00000a03c01430a3f27db9138b0f1a857f65a56a2c0a1ce12c0000104112cd54a98034ee47c5f8a5082000028a5a0d41e8f8a5, 0xae6a3609139823f33b2a345174ace7006016000028417da08426913248258b6ab50174dda71263569ddcf2041344e19759e1b602c0000facd616a30afb9c2680000501e104923ed226294afd46438e784b2044ee841a7431, 0x12c00001765852fe7e4fc230e16138f3ad8bcd38fa1b43c379792a6857f34208004ba53e18da00460000280209a44e180417da084058030d4841a74310466bd721bd1e25b4120cbb704c17439e1175a26c49f5e8498938c8, 0x11712c118031e36809c0d04ee810c7045aa68ee0c8aed8ba5cbce4f5e29ce17c75e835dc4d4a3adb694e20a70000d09d09a0000093ba04082258c7045aa62bb4baf13130bc208000043c53ba045161eac11ce8226c146bcb, 0x51673925be416266c6b8de43610400002ecafe7e17c9100af34ae97d8b0b90dd7c5e50ac5880000a00a909bd11712c788234ee81053a8b0f560aa91cefa8063bff838a7045f229815c2516ae973c4bc45380000a00a909bd, 0x22602c11a774cc8100182109b0c012521b706f47896d93ef40458d0ad16802e8a524f3609313823e57e6e0a6718104bb46a15e7dfb2d2b360a2ce70410000080282300748478da02706f4458244ee812258411ce29fb2fc9, 0xada21c0000200a03c01913861f33b2a8bb04738579862481f43ba1c10e05c6811f270296c016d0ce2bc0000f0040145382109a44e728db1fe166cf0d0a444e0145861e219eb19c41f749057800004cb9ad81714e00002802, 0x2700a00bd64b0c47caf8f114ae632b8a4496670c727f8a7492a90ba0820000128d5997e85280001e014012774cc7dc5780314e81089c3030c4903e87743821c0b9711a047d57938050294b688ab0463852123731492329c4, 0x64e1cc65714892df219cfa8063bf98e4ffe0e29887090a62a90ba1b1163c48ad0e1578f11b939aaf0568000b5758438000040140584d2270c0108230069dd02041936f9c538af8d4b9843ce51b63fcc8859a3f67a910b4, 0xb9e9dd020a72db0c0528ad060b985b1ce5bf54545d53170af34ae972f2d41b5af16b594e1785064a0bc000054ba9dd0209d5e0144dcd5c170000010052270c0523ef4966393fc53386122a919c1751585b00000a00807a5d, 0x517f08e7058496f902807b3732a55e695d2e0c03c36b3eed513e079fbc94005800004017b2a8b39cfe7e1552f93248282507c2c7d99bcd0a3ed16ce955e486c28000100f42be10cc101400000f0049740193805e57cb8913, 0x8028f14ee812493d0600c4982fd1126144dce857b58fc8665795eb98cf55505e000078050050c08984d016106103ed7c4d942e35512a23e6cd794ba3fcc8c920b25b401a771e64e1335cf2e21f6b202ff99d9614bf9, 0x48973af7938034000010057a06447f9f73b6b9aaadee1e20700000200bf453ba040a6c9d330038a52ae491911ff2b3a0b00604c4988d106592e21e1820ef39a6a44486ea75cf0d003961a1002fad29100d1f73db2a45001a, 0x390b82567416226180e01e9bed3db1d7a1531cde387d2e20700000501e619897d170301632d435e9221745c3c42b91a506a0fa0700000f00a009e80ff016c09897d10069de55a044ccc9c0d56786f41810d6a0fe3cc0e270, 0xb9c6182800001f262e18e329f8b020800004c0b9f9ad6252ec229c76b0c01829c85c13980e06a152b91b1ae89bcbd23281c0006183e877249662d7cb8271086129afd760700e00000403d8173f35ac4a5d84538ed6180305, 0x6c793f8fe4e0829652d4a3c429745681a0000080280f168c0b9f9ad6252ec229c76b0c01829c85c0fb64c050270164350a9232b91b1ae85e86be57c880ff01632dc39ccf1c5680003d37c3f8000044e24011997016400585, 0x818f576288d5789c5cdb9c9eedb10745452b3832909f5489200d3f3ab2c1c4f8000040140780b605cfcd6b12976114e3b58600c14e42e0959d0588fd11fe645e84920350c46e3b00da0721bc7378ea75cf0d08403f848cdf, 0x7022d801a775789c5cdb9c2484e10236c8a961825696ca4c819291dd0c27c0000f9370c52ee1b16c0000980501efb63752273c27d2ea10af427c00002026c0189305e7e6b4e43025c12ec229c76b0d8e5674162240e4297b, 0x182b5857845aa70644ecb8e6c6f0db09d00003c015f0b0aac9588aa166f946080001e976f859c2602e00000202601762c6e7db26e9108d04222dcf37ffa3cfd88b12604c0182cac9766b7a084539071d703586c72c64409f, 0x404c02a774086e428bda63ed53429c3cae2b88607a552d6a5c4b131a45863000420fb5bf924270c906200000a04df6c6e24d26e9108db3c085f388b73cdff6289f050590058b80069dd5e27114e4909c2046d961b4b40b, 0x11a22c578a518c08010000004082a9c530f408000002026015f6c6e93748a35be76ba4984688b040a2c3d1ce4fe70d258ba3394901000000404f4ba77408f9cc70a45bee61a80566b594e2db3f68066b2e0685f408010000, 0x8dd26e9146b7ced744e88d04249acf0a918886f8fa1e6d49dd0239c6fe4e0925868a593b2788b73c0a0b240b9ac02c8fd460417c2ce585477f50c723d3a5e4dee82000004c0280202efb63749ba451adf3b5d2c80a218126, 0x26016373ed937488468217cedfc924e56b71f42b00000401409bed8dd26e9146b7ced749308db3c0844589dc9fc7c54e4e188083e8f3f624c0182cac35b227a0d249635212c8bb21843498ad5b7a0800001300a03c013ed, 0x976464d68459ca720e3c655c0d62bd3639112c44e80011b1ad2e94fbb61580001300a00807bed8dd26e9146b7ced749308d04222dcf59e04015801c314ba842ce48d13ac45804aca55d066f57a69e0800000524e2e04e800, 0x7db1ba4dd228d6f9dae92611a085bfa100ac2bc924e5648cb85780002601508431040f42373ed937488468217cedfc4ea4317caac5780000403c098050d4b91742f41531b9f6c9ba4423410be7116e79bff3f624c0980305, 0x280e6f2920e548320004aba0d3066b8c600003c0100502600c53b02e7e6b5894bb08a71dac30060a721704ace82c47e8b5b65cac1a9bed8dd48a35b63c9fc7c8564e91256084d24a90b512c8bb5ab6dc62000026014103d0, 0x116dfdae8207a02bc01a7724881272b2e6b6ac0538c26a7cfd88bd5624c09803059592ee559ade83215960c49632278f8c852a5da791ed48e0800000502600b9f9ad600c4982c898a92ee42a0d9571b9f688b73c31a6d4de, 0x8d6339242b7ba83380000fc51624fa8ce000b81b1e4fe3fb2c8564e676427308c4000008028134ee812373ed11a08445cb1913c7e2a34252ae6e7920eca491d521ed9ae5d85780001e014098028dcfb64dd2211a08635be7, 0x1e31b9f6c9ba4423410be7116e79bfce565cd6d580a7184d4fe8f3f2f6c45eab12604c0182cac9772ae8820d35b033a084590a721961c75c03f5ac10215e311b19e0c9fc7f64976c9d2266d347a90e06b08cee4446057800, 0x9bd58eb09026c633b64f22230074000341a4348001363936568bb9a1a40009246e7da085bf93865d76e728ff188000028130403c6373ed937488468218d6dfc0192415e3fea25862702bc0000f00401409a7740800c92020, 0xccfcc0700000a009f6c6e31dd9602b81b2745c918ce00004c0280201e841f6c6ea442363588b73cdfc920c4184076c3d1f02e9747b8dbfa3cfcbdb11624c09803059592ec7eab041a6b606045b8d214e41c71a471170358, 0xf84160544558aea981682b0f7f36c7e7dabcf69ba066000e3c3240481fd1be242926de440704282cb25cba2a70efa3f08420001920240fe8d0a49b79101df10750ed5aae1f271e5e3e1080038f0c901207f4604410a0b00e, 0x4bb26df38201e26bc0e8a94210c6373eda442341088b6ff0c01416dbe04c0a9b297a13601c8ce51673925be4ab6e04217cc101f26028d75a4796750667f2e1c82fc2f9af876e8660000080781300be4deeb9e7db1b9069ad, 0x403c4579af862074352e45d019aed89d24c3fe8f8042320a04400400004c0280f4211b9f6d2211a08635b7fbb63fe729196e454c648be1ee2740049b7ce080788af35e07454a104ba1984e8ff13e1980000f026014010af, 0x35ac4a5d84538ed63e8c6e600c15888d2390b8256741116e790857a1ee53e6f61e6c793f8f8bbc9d28d2c86600000809805959d0580311910d3e58820000015f6c6e9356807881d00004c02bed6ff1ba4dbe7a451ac46821, 0xe7ec4589302600c16564bb35bd04229c71a4d60105ca38958c334ab4ee8113309d963342449dbe3ed08bb2bcaf533c5701d000014e42e06c793f8f8bbc9d2252cca3a878787889d00004c0280201efb40ec6bb9444d8173f, 0xb9f9ad600c49829c8604b825d84538ed61b1f1fc9d93e56741fa22ed2cca313a00001005c9fc7f273476252ef9f9ad90af57e8d431e3044d2ab757682b1f0660000080281301e012373ed116e79bf81d8511ac89fd1, 0x1760000281301ee7b8f8a97384909c25db0e2bc0000201e04c02b02e7e6b5894bb08a71dac30060a721704ace82c46373ed116e79bfd7a4bb441960039561666f1249b4d8e7371f436d6d584890cc27693c6b9356687889f, 0x15e0000980201e0158173f35ac4a5d84538ed6180305390b8242cace8283588fd18dcfb445b9e13ee0602da5a2e31ca00af6c62ec01cab912e6c921388a883b2958765939a6d4525483226bd1f04e27c0000f8d697612dc3, 0x7dadfe3703b0bf58e911c48d63224d0851e2320000050040c6d2d1747f2278fa952213406400000401409c6e7da22d8100403a0804fa104ee810bb1ed6251c193cace82c0188fd1703016d2d938d7441965220bf0fa1e073, 0x1bc00001005026012373ed1160800e89f42000c9c2774cc810bb1f76047b4578c8959d0580311a20cb0670ce0000140981d8dcfb445c3e8781cc6700001e04c01005605cfcd6b12976114e3b58600c14e42e090af57e8b9e, 0x88593da3e10bca91c4edc313e0000281301e008670af8dcfb445b020080741009f4209dd021763dac4a383274cc00c9c124957f45cf37f1bc76d23d22b8774a4f9c4560ca608a133c63780000201f7c2b1c9f388ca6e188d]
private def sub_c_0_10 : List Nat := [0x19c000029139343c4f816d8dcfb4bab7fb711f83b60719000002bed6ff1b951127ad01da4f88415e0000281300403c0e8048dcfb445b9e624c081009f42000d3bcab2708113317664f1c0fb9ed15e320670de9db3df756c5, 0x1e04c89c9a1e2e79f6b7f2481749c587184155080e74ef1c1020de0000140980f00427c898049343c4f816d8dcfb4bac3003ae79bf9af0069dc92138409596c35871845d88f8143c0210e749faa2a2fb2c6a59f5230d923, 0x238390000132267c0c34651ca0043ad68260498738e2000008098050080744f8ce1bc1a9722e864200d081139343c4f816d8dcfb4bac30116e79bf9ce517d96a992396231727454cec4e6328016475a09320682838400005, 0x15e22dcf37f420006bd0760a492c3b00000a04c078ce13e0740239e1bc38401d7a4203840001300a0086709f2260124d0f13e05b6373ed2ea07445b9e6fe3780186a420b91740e15e83889ccb1ab63ee6f0e424038400391, 0x116e79bf8e1f986393fd518a67383b0034ee4905385d2708126b587184156c346a23e39e5a08449630e4f852579a5cbc8be09504762ab263393d719310ec0000780200a04c4fc301c3544e746e7da010899759343c4b69f0, 0x1bd014018a9421696b53810844c0407657f3f245e793f84b48f283e0b0f7658f3a15035f9a4578aaa983d82d057f36af4e8dbaa0c6e05a0560002d62e0b4000078050260086709f8dcfb4021132eb2687896d3e02be1801d, 0x7681522bfde3ce20a5089a0f94a01680002600802fccaa2e04e73e405a0000281300827c6449f8611b83b02bf9863a29b813595201580000404c0280f0ec339f6c6e00827c6449fa4444cbac9a1e25b4f80af86007445b9e, 0x7f2a2ec1552f8473ab08897c83ece24570f61d9f0cc479ab4c3b000004017b2bf9f841639d080af9f7a0b91a0a8f94414a10f94ee942d40ec000010054ba44e1802d80b695c0842101d95fc8bc51754be103e39c07c44858, 0x2eb2687896d3e02bc4592473c29e6b11f270155bf8c202e3224f8761482965b2cfb4b7d8e207600004c010058dcfb40201d13e44cbac9a1e25b4f80af19127c15a5d00622c9239e14f3588f82d6fe4e06152211b0c3b2c29, 0x1160100e89f86044e4d1751e25b4f80af19127c15a5d0064905385d2713582a91f05a1dbe67d4031dfcc7551f0714d4c58212d548e756197025125be4832363629e2c9e4c4020000260140109f03a0ad2e8038dcfb402113, 0x136f9e495792c8005478034ee29c2e9384085c42aacc79621cd84b81ce30d5e695d2e5e5a835a09c1380065e09c138000049b94e8c600d05a0000281300822c684dc05600002813050d969101d00004c028028dcfb5bfb9e, 0x156e88b20010069dc5385d270810b8d2cb9e1f56615f79759556030c2f3fa2f5528321c96a8ba0e0788e6872000975d3404f881905740fd2e1c9ad325d0c1c80000201e04d8905cf98e04c74308a7544e71134fe3c40696d, 0x408f40c731286114c89f7f531f33c1a7f031f516a8ba219e243b07006078b041f739ad855e084000016a44560901d800005026008078046242541693709d0c2a89ce496173e638131d14c89f7f531e0d3f818fa878df3c92, 0x39aa955e2715e2b586082b00003d3ba0431df32a9179ba56153ac6ad2c3044380002603c3f3120b97ca1855139c44cc77cc2a232cb20034ee0689c0f3408cd43eacc386670425522f367d3a8c1d2c2100001300403d3ba66, 0x6250c229a7ffa9f305d64ec9bc7d2d9a7fde1a19982d0000140980201e639894308a7544e704defea63e67834fe063ea004be40ac2e09505a4dd2584e0e4e826db70108bf801a772703cd023350fa21d6a8baf121c0f1131, 0x56d57e6048861544e73811a001045ce20a558c7d82d8ae22a9177f5300613ffd431d14c6a2a6c9d934989a70d0b8ccaba6044e3c2700e48cf383e03722357e7828601c001c7864808c672771f52b059e08d709c0000118e, 0x39ddfd4c7ccf069fcc7018fa8011c0848056d54458d0a453882908aac63ec16c5701cb544a3193c41ef9dd5e5121391622ae90c9807000efea600c27ffa8639894308a635153793008f767883809c0000780200a04d8901d, 0x9309740c5d230c3ce72119030000010dc6252ec22b0060ac47e89380b2c883511935eb923d2e830cbd28dc7c0300000100502603d895518607380e80e7c9521aad5b1f622c680129a41480700001e04c0280262407618551, 0x738658ddb6c41d1514a9df9c1028095e6ccaadeea0cffc0f31ca022098266360220009dd024ab624bde5d845959d079f9ad600c1588fd13e193f8fe4e912d1ccb181a86d3e351bd30787af2d481843326e82b00003c6e3b0, 0x403c02cace82c0189305623f461bc7378ea749bb9e9603407f1e3850f9df657d03000c7993814c368b88850fa0880c00001e9dd0259a624bde5df3f41ac098030535a721704ac08a71dac10290af5415ec56c69c55e39b, 0x2801df2bc54736231076520788023f84c00003cc61e3850fb00857a65935c3187d6b73981580001e014d69c76b07217001eaf4cb26bd060432fdf68f1afb429b1e4fe3e86f2739c43cdaa8133f680668471c037ed5011000, 0x959d065d845957f440182b045015c0d0e81587a35bf22702464f84c9af3a660beda3e1300000501e009f946b6250153ba6640800e5df3f35b21506b0060ac0a830213fefb479b2f3c174922510c0f37230523a5719d1fc89, 0x72b3a0b11605cfcd6b12976114e3b58206c01829c85c1214bdc0c41af54114bf7023c4c184c936b9aa4091c43224a0138e3f1514aa71736d8ef42e741d3d9242b77e79b4fac65b100880000200ac4b9f97b622c0980305, 0x62207abd25d29ecc5f682104631c9962c24c08c0000f7610c5897d13c70a1f601eaf497411d7d7da0ac000020160680c4ace82c0189311fa200d3bcab408c9c113e70560880000200a03c0581a0309dd0232718df4429cab, 0x15d80dc86213856b4e18e1700000200ac0b9f9ad6252ec229c76b0c01829c85c02b4685b884a1409c06a152465723639ccba26f2f48ca1380000f625017e8b8181587a35c254bb70c2600000403c15bb08632b3a0b00, 0x24673bb2a8b044000010050172b3a0b00624c47e881a910d3e58cdd98c5d1279850340000100501e02c0d0186252ec22b0060ac47e8822862371d802b046e0602d0ea541307894f97e49a8305c1a58864c49f0a00719701a, 0x1d0a982e3c1f320e2fe69a6fa0e000034f141700000200a03c09d2211a08635ba9a90038020fb389695f3ce91fef428fd9e2b4068110b6c3600c9c4520465b255d109fd2e0ac82b0000080791f02f5983e82300000a44430, 0xe69e4fe4880bd00101c3cdfbdf37533934a0ed1e10eb54c8b0050f2f69ebc743ddbfcaf5d6ac906e54afe4f06f80dc0000f0040da14f657f3f082c73ae69e4fe4880bd046a0e0547cb5f0828c57b22086042bbfb0b7a7a83, 0xd100c00000f00401226429ecafe7e1058e75cd054793f92202f43cdfbdf37533934a0ed1e10eb54cf591600a1e5ed3d78e87bb93eff2bd75ab24580a32a471afe4f0c80e51443791722b01c00001e00a14f657f3f082c73a, 0x577a0180229c556c1580001e0080288d8d6012f448886048c40765852fe7e48bcf26a2cbffc207c7382c73a151cd01bc4c8e80e08d41c0a8f96be0c57b220a15dfdc9d0b7a78a2e3e3a2b7aa60b8f04b68300654dcce19d, 0x320000100501e04ea400e0080adaafd1e7ec45eab02600c165d82035a7202288abd1214e3ae0388d99b4d9634f1ac46e4dc9e68c8a2959c4e7019afe4ba50b0d8f1760371b81dd15a0ac0001300a03ea400e00948a35ba9, 0xe3e833270190006b4e42e0008f9c5b4679d29de44a04e3f151a13635789c5cdcf66d9949ceb5f23ad8b4303000003c028130052ec22f3f35a71e42820600c15817d1032711b35960e1ae5b4a472ee928d39ed4880d960497, 0x6b0065221ed48e2440f50a6c793f8f9a47389742057a032000010050260381581d032c0a5d845e7e6b4e3b58600c14e42e0fa20101008a959d04bdd48a451ac46a47752084f68368980c290da51e3016f314205cd8e3a64f, 0x38eb804eb586c793f8fe4e68e0ae9108d48e084f683689915e3a48905c976b0d7a3c634e748300000140100f026910f683b48e38e2c4890560000280202603c07004a900ac0efd1e7ec0980305976080d69c808a228e3ae0, 0x39ca2fb288a06e00d2e9535bd7c01c00027008c1b80001e008027d1e7ec0182cbb7026b4e4045a1558e429c75c0d99ac3696c669f2783200004c0100501e0640700403bf479fb02600c165d820702120d69c808a2280f50a, 0x3c74de749267a16780c800009632d00ff7cf3a4318000040140980f01c0101c302226135aad2206f602890671e20e00000f06e00d2e9535bd7c01b80001c0e1aafd1064e040f03800004c0280201e038025228d6ea419430, 0x114f54bd8f13c74866dce90615205b489e3ed094ab637368395ba482694f418000004014078f1605cfcd69c85c0c03e88047034284eb63a49c7e44a5d1a75e818000026014020190600e01011309ad569108d06e084318f1, 0x35ed8c2cce21b92423286c00001401013042ea4024dca434ddf3cdb9d319c368382712003649d8700b83180024c30ae79860700000101300b488468218d6ea40eb02e7e6b4074bb08a71dac30060a72170485959d04027d1, 0x8a71dac30060a7217017b818083e888aa451ac46ba90420c03186ca3ef4274be7284d8f27f1f1539389c0da0202999e4ef3821c8180003321843900000404c46c6b604b8256741600c44021260704e2400f50062a677a5d, 0x991ac46e1b1e2ec06e1dd6e02b43600000403c098040333700e820fa22292e8305fcc0007305e7e6b4e43026239372790e9c4245c08330991ac46e1b1e2ec06e1dd6e02b431800004014098040333700eb02e7e6b4074bb, 0x333700e820fa22297f25d93018c362f45d0b90351381e6d4ee935b8d623677dce1b44987f8f13c6f603180000403c098040333700e820fa22292e8305fcc0b9f9ad01d2ec229c76b12b3a0b110e593b8f9119c4245c0833, 0xf6beecc07d6b739a350a1a3a8683b87b00078c78f3f35a834021dd0d81de74cd903c4cca0489737151076525481ec000020260153ba0460024db0851c7fa148619e9621dc0000f00a78c78bd82a21b00001301e01418004, 0x63cc9c4bbe7e835811ad08a71dac4ac600c14e42e0205214103d5623f44024dcd8ad8dcdb9c9c483a2a2951220cd244f58d6234edab74e01eeea0330000093ba040063cc9c4ace82c0188fd1009370789e36e173a8832c, 0x5c040ba097b818f55f3c825f736e3389c034d4c3eb5bb0e12a353812bb42a7b94c6c64444eacdd924aa7f87cce5c894f81a0011ad5ba48b8e1f00000202773c934ace82c0188d106585750881a034000010050269dd33204, 0x41f444513801d2ef9f9ad90ac0182b028d6235239ed4e01ec0d59a1b4d6e7781a00004c0280201e064024dc03ac0007305041f44454bbe7e6b6428300c71ac46b0248e7b53ba044e01ec018f32712ad0684538ed62561c8, 0xa03c098634ee810180031e60100ccdc03a083e888a270c0b9f9ad01d2ec229c76b0c01829c85c12b3a081a1225c40f50a0fad6db1911255226735488e0276e9523a200680000200a04c31a774080c0018f30080666e01d, 0x8d40680000202603c0280e0080666e01dfa3cfcbdb0060b2ec1008a41a6b60648506018c01a772703cd0226606793f8f81ac9d225ce70f68e83258d483c89c16609d03c5ccb8d6ea211ac46c550f61cc42c677ce06400002, 0x35a03a5d84538ed61e3891959d0580305623f44018d01e65c5ad87d4ee8114ec3700974a8832caaec9c298188883fe4904bb0d37c17911c432244ed2305e0000980f78e247e8a7740800d4e80427060abed2f3c74415459f, 0x40c01eab114ee8100264f54bb15b1b5a7392c66fe4052a78cb856064a0bc0000500403c09b02e7e6b4074bb08a71dac30060a721703c7122340018f353a0100d5d205f44327d576c60626fc920340000280201e04d8173f, 0x3ee0bc184b09beaa07f911a7193a44cb8419520c109db0d160788a00ec0680001300a03d3ba0401c0641001a8e09986832f78e244018f32e2d6c3ea9d00878df3c92afa6840c44b2705b042e1b0600000101300ac09704ab, 0xc7e0cc0000200b93727aa5d8a25cdc85163fa148603000003c015fab2c7101780001e00802813006065e38d01e65c5ad87d4ee9990229d86e038027d1e7ec09803059592ec101ade8211448c8539071dac01a4e0cbe381ed, 0xc7f11285536c81c3c987a838fe7e4858dba6556cd5de3e86e2b39c43c1e03cb546d41cc0003309412c3180021812d5e695caace028e97096001b5e53680c95906860a2000dc851d0a12c000025270bc6c84a0005e4dc851, 0x1e0cfe2250aa6d90387935161e999bb4838739fcfc90b1ed36ebe40edcebcb03df9ae4d6c9fb75f5779a3d154c02b8fa1b7ba437cafaf73887ae5b1a2b0da979609672df028e0a066003259a00ec000028130040cd06548, 0xf84163e4a77408941f0b3332bed1e9a73d2f62c19800026014078030080746835511e4e089c3078e3ccb8b5b0fa9dd0229d86e03a5800d42737c7fd8606173ac2c700600000780e05e010478300e618c1983000004c02802, 0x36c78d4587a39d5f02c24b0a90ac2204a3ceaf599a2b2435f83180002603c028020063ccb8b5b0fa9dd025d24e11c11dc4bac17c1479e0148203b2c297f3f082c73ae680cebe7de8569c82269557a37428800004291fcf65, 0xf554a173b4839f274be96dba66cfdad92455fc318000049dd0241915db174ae972f393d3986306bd94229319475de17f4165818c00002833b178fe4ffbc6da0f063eca1149895785fd059606300001409802fbc9248d41e, 0x1048ac740d61d2ccebf05c738878aaec5afe86dae07600000be2250aa6d9038333f261eaa93b4839ed1fcfc90b1b74653073f6b679a3d607b5ff27f1f43696ae3a1e6b81cc0000292478d3ba048e112c31fc4aa6d9038793, 0x83f5dce448538e5dc68f31e82f95c43925f4fd40a8cc658f50afbdd9fd2a03c000005f78db11a4921dbb284531fae6bb9c77caf5cbe07600001409802fbc9248d41e36de4d4587a39df26be05849615215f3a08879decabd, 0x2f2bc0c45570600000980253a00c9c0c20f00d422f652269dd02079e970bdfeca1e823319615f0ab5967f51e558b3f2b8550000081a845eca9dd02177864be898aa5312bc6ab87900004c01035eca2902280336c4692498f, 0x702fe7b2fc20b1ce84057c20bf7a15c17014111f2abd13435b27b9cd8a0280000f0260140701978e0680e8d06aa0bc0180411e4e089c301e65c5ad87d4ee8114ec3706078df3c92184e88558510c61cc3b035ecab302aad5, 0x3d3ba04b055ec1add2fbc9c81800000403d3ba04aa6a2ec11ceba48ec19df005e000098050040646801a6aa076183c701c0bc18381084203b2bf9f922f3e103e0b12c79d734014941da33303fed32771f5ae02800002, 0x6aa32c47ba21c60060282f00052aabebb034000078050260080c8d078e038020031e65c40d43003ad54479380140bc1876508a48e58d4818b93b26f1f8a8d0825131736d3f29741325286bbace7fa1975c80c772834ab80a, 0x410c089b5519623dd125d00367c668a9061d95fcfc9af80d4d642b96352062ad7c9c0c00000202648cba0300000140980201e064050d09300697f29d78f0dc0700405e2440c0ff7a124820cdf388276f402f00003d7f113, 0x1fe1f9e849208337c4ee214ba13805000026008028190143424c01a5fd0dc0700405e08018430226d57e2250aa6a2c3d0cb9b21c1999cef9200466bb4f68f905481f5af9380f80001e014098191a002a4c2fe78f0dc07004, 0x404c0513798c63007004fa2c45804ace820624434f2e81fc0c00002603fe884012222abd25d0300000281301422c9b98c0081340eb55a740340680000a03c098040330dde3a9d1a00297f4980800686e01f03a08048818, 0x35b030228034ee720e38f3408b81ac1710322444501ea14d8f27f1f437939ce21e912daaa409d59b94d9fb4003f5eae1c7001400009a774cc81188d1033548cfba7003e00001013959d0580311fa20124434f2e81fc0c800, 0x4014078130091ce6e820fa2e06c0300624c179f9ad390c09704bb08a71dac01ea14d8c5493813a12293c581c63cc2fa773da811385d2a47440068000040140980f0080380518c98c4dc4580dfa3cfcbdb02600c165d818, 0x6b121580305390f55d424c846e4b6178c07827a3881800003c075c34ba53f0f00e00126212da501c0000100f605cfcd6b12976114e3b58600c14e42e09ba083e8c73008e040f50ab00d8c4ef1f01b2252ed7ab86f0c06800, 0x6d8e76398049c53dd3ba0495600ff097b819f46790187eae529e309f191c139423106b1c4cc4a0be7b5383616c5696d5645d389613701fcae0aa3299e12539a1cc5203e0031a66567407c00002026c0b9f9ad6252ec229c7, 0x408c4a5df3f35b21656741600c15eac89e3ed094aabc4e2e6db639d03e5b2e1c8b4e49cc6f8e07fa07c0000200a04d894bbe7e6b642b02600c14e42e001526e6e82001a03a44f1f684f554a84538ed61b1b9b41d3815e271, 0x4bb5e9d848678628594dd20fd3a4f1c2802003800002e3e07b9f9ad600c4982c894361980f80000a03c0980a01b3741049b01c00d3ba044cc07e8bd431e63c70f594270cbee9523a200380000201e02a4dcdd04003407277, 0x7d83c4a786c3ba4980e381b26070000137603700e050232cb80e00001f1ce4fd804bb5e9d84866520a80000201ec0b9f9ad6252ec229c76b0c01829c85c002a6e8208e726e4f80401a03a029c403d42ac05636c62a49c01f, 0x623f466ec9b8143c680c89281c7e7babc4e2e6db1a956d8839cece00558427932c05e00001312977cfd06b0235a114e3b58958c01829c85c040bf0c852f7031240187e6fd58382a00127e4ddb8625f466ec739300aa0284c, 0x391214e3ae06b003a3588db7007001a771e6811a507d6b60bc0f50ab00d8c9c64fe3e4ab274e668e8323818b48e07cf68850f62741580e00000807a774092ae35b02e7e6b5894bb08a71dac30060a72170485959d0506bd5, 0x40140549b01c135de3e22276800249fb707c055d212da070352e45d0bd190b238fc5d6b412653401a0a01f00044c2e93823f66ab287d03800007802026014054dd8e726e4f804e7ec4589302600c16564bb0406b7a0845, 0x9bb1ccc35735348d20a7cc82214a58ce2ab60ac0000502603c0100a93603826bbc7c444ed000493f6e0f80aba425b40e06a5c8ba17a0038fc5d4a98757873a4901af4bb5a09308d86039c0fd739f6394e728bba4c580f800, 0x5d0038000050040100549f9360388984d778f88f85a0b705d6908ab8fc5b40e06a5c8ba17a01f30c0aeb9a8d0140000101300a02a4d80e09aef1f1113b400124fdb83e02ae9096d0381a9722e85e8c8591c7e2eb5a093430, 0xb0b3989c47378f72b0d89113b37c0f800004014025795348d146f0f6249993b81c1fef42b43b703800009805624012bc953014c4e1855139df302b87531878df3bc3822068294b19c556c0e0000043e479b120d48d1722f4, 0xa6f39ac01ed3041de3562308200007a77408f403f1911ff39ac04708d412ece03c00004c02d27a491ac1800000404c0280f924645894bbfa2028024b10fe01dc082b0000140980f924f403f1911fe010fd00a62653c699b5, 0x5514fd760533db18c1d83c00004d3ba04625f463846ab394828804200000807805026c4878b0060bcfcd69c8604b825d84538ed6015b63e3f224184052549dd023d00fc6447f8043f5f44052f45d0b903525c8d6f1d23cef, 0x5d0b90350ffad03c40f82b6c793f8fe4e9120c20289d078d1c0901200001409802009f4588b126007e815b05e7e6b4e43025c12ec229c76b0d8f2792ae3f93878c890610141e47313a8313ba04924f403f1911fe02820842, 0x936f149c011c4c9de8832c4082863844b98c24509561a4e8b40f800850f9c0801c00061805004af28c80e2f45d0b903511f5600482b9e3850f9c080120000140980201ec0b9f9ad6252ec229c76b0c01829c85c0010fd2f4, 0x8abd0e3ae86b0b903501f8d610602b81a4e01c0f8000260140e2b030c0280257dac24e10922da4e1040000201e04c02b12468bd1742e40d40715800a4b8c0b9f9ad976114e3b58959d04021fa600c1588fd186e61808512, 0x1409802a0c09cc300a03f0c2a33a70061a9899af5c8ba17a234f986393fd518a6738030417582f73de7953cb74342e371e9191a81f0012d0905131b61040000202601407c37014013e8f3f624c09803059767e8d6a34, 0xda8d3a08458d2cac1e4ab9cd5a99601200004a83c3704e6180500403e3fcc8c92bdd36c208034ee47d58204fa2c4a55bc5bda6d6884e61431c02080000a04cc88ffa0f41a1b8276261808247ba6f76e4695335e16480841, 0x802b00624c179f9ad390c09704bb08a71dac02b6c66447f9e31e30de8335d8d2cac954e6084000029e31e20282bcbfa0c1040000500403c0500e30c04813c37a0d41c208f13c6e9daecbf622c49803059592ec7f991, 0x1e78c6da135e8ba17206a0087e8050ff3220ac2103c62653c69d859213989c47378f72b0d89d0780000101300ac0189305e7e6b4e43025c12ec229c76b00adb1e4fe3f939a3cace82010fd311fa23c41e4890360c20283c, 0x80980501e0280700486044ea31645451f80186aa6e2d589ae435eba17a23451bf32a89ce00ceb1665e8a7e14aad816a1413000005014038788410fc10889964a6e12800002082028071866241b51a03c08400002813, 0x360000100501e04c0500e0080482504cfa3cfd89302600c165d9fa35a114e41c75c0d600f8ff056d8f27f1fc9cd1eb0c1180ae064dbc500f86ecb53f0ad440090000040482504c6248d17a2e85c81a80e00a01c15c0f81f, 0x5c0ba1ac2e46c61ab27f1f4b806d8981fbb749a3482f000f407f9384bb88c0f80001e00802813c9c831a3cace83cfcd68043f4c0189305604c47e880a4ef2253301b80ae0693c5705e16ef41db036000010050268300d82c, 0x2daad40186a152e9d89aab5c93a5741205e935d1a28d7870480d052ac609826000024028070ff0fcf4017913a8cad6ed9f000726d898b805e000013d00fc6447f8120140380273f624c09803059760acd6a3408a7217a1c7, 0x3f48d17a2e85c81a95801c42636c2bcb0a0d2fc272774cd2ed817d10251ad1f9f7cae16cffc94ac60c916807a4e04800506014970023138d06be898a196939a129829bb4480884e0000140100f0240280700486044ea304c, 0x80781300a619890043f4ac00e2131b60282bcb0a0d2fc272774089718173f35b2ec229c76b12b3a0b0060ac44085129364e31332ca20286384e698c24685212a7f49c4e8500000080781300a6180500e05e13189004, 0xf99728e2610aa42c4178aa7680d400035175f781780000a3e43f1131e34dcb23bc77ef407fbb789c04800005014038208420943fde8546778efc01c4e76e038000020140381784cfa2c491a2f45d0b9035012020141e280e, 0x143e489c309241f8c88ff01c618020f1778efdd3d372c9592b98120069dd2e2b02708126b56978e2feb96019fd1abe6080ecafe7e4a8bf847382c067e7537c1ad7b154ed1f2d7c1670aec583500000807a774091abb2880, 0x3221f9e849206bcfd89302600c165d86d0566b4e40459aab80e3b586c793f8f8a9c9c3cd2e01b6261c80f83ca4d76e3481b000f403f0ff01c618051131f20d6edd9d9360e801b134ba2e2ce2a256a4c23dd7306a00002802, 0x1f440d8410143cc0f8100a0f140800000404c029861e606c20b120087e95801c42636e72cb0a0d2fc272774cc03a6afd10151ad1f9f70b72526b01f9ba07c0000201e2440f302ac6712cb03203e0000100e30c028020ff, 0x4c0280f624040352e45d0bd1290030087e80fc6b1777280f800004014098043f5cfcd6b00624c14e43025c12ec229c76b004054b63d8a46401fd1036104c351203f02a854df86e5ac904e403e000023e716d37dc081f, 0x5d0bd001be73180421800e30c028024b100ee056650a00205e1bb2a9a607c0000201e04c0281b014013e8f3f624c09803059766b4e40455c071dac0100d42a5723635d0bd190b2303f0b130d0a828e06830079d32c4c6010, 0x642c8d2900324002989be71480421807a01c0040d035a0d41dd3c142dab6f00035000014078021f30c0c34d3ae65b55a830acc01d9503500004e1bc7378e06820130064068000399ae0c80001300a03c0101b082070352e4, 0x65cca87a00300f9ef3cc6835e54da6d131939de93a5203e0000100f026014084300f40287c91303610407186318f9c0e06a5c8ba17a25203e0d5c0bec00e1a69396d78e0a2b2cd61dc07c0000200a06c2081c0d4b91742f4, 0xfa80287c81b082038c30040af2c013d06a0ee9cb6cd5acb36d970bd0062a73cc6835e54e2a5131939392fd27ab63ee855610a40d40000201e04c0280a0203e61801b082038c30040f554c0f85704f41a83ba72db356b2cdb, 0x381a9722e85e800df398c0140407c9138600380203aa4f2c5e38280a5372ca5c606ee056649f0038001d0000040d40d84103800c9000a6260421855139c012ad8fb03558685052074000098050040421855139c63a29a7f, 0x30cac00e4d50ae5b5d381c00006c2081ffa89fc1a81c0d42a5722e85e80e92fa54c9b9eb7101f0000080781f06a06c2081c006480053133180421855139c3e41d16d56a0c2ad8fb03558e69052074000098050361040f835, 0x1f2010b22a28fc0e45ad5ba7f49e5894378e54e6e03a00004c0280203ff300500e0361040801c0d4b91742f44a400e187655167387c98600815c13d06a0ee9cb69af8d1356b2cdba2654c64d27ab63ee6fd611dc0d400005, 0x516738c303aae609e1bd06a0e0f2344e6074000098050040280701b0820400e00335e61ab283524007fe606a5c8ba17a2526270c3b2a8b39c3e40202786f41a838a18d04c064d27ab63ee855611dc0f00001300a6bc05313, 0x3184801d16d56aaac180679fc3ec0d5639a55987700e000008028357ce0280701b0820400e00386007fb2a8b39df307c91330c0e9d3867ae60041d0000040280701b0820400e00306a480c601ff981a9722e85e894a18765, 0x1ab58c189c405a0700001300a630050f92270c2ad86704d2c42901b000014053132dae9d5a9130083fc3f3d019604ac60b89360400000201e028c300e036104084302263e40ffccecaa2ce701c0061a989ae45d0bd129035, 0x51b4bc73cb8ac62341c0ee03600002813004010b6ba79d24815584101444df382515206c193c390cc4c0d50a0d4b91742f4318ad4073499fc070728d5a5e39d8a88d24d27c2181c00003c011207ce0298980403559a850ee, 0x9ae1024f81f24d0516da9a04c0400039f5d60980058cbda9740f80000a03df3d3724d49821a5d93f7c00e00000a0080980f5560298996d74ead48980e0081067498c7ce4801286a152b91742f40360681950a90cf0c0e006, 0x78bf3040765852fe545fc239c16033f3ab0160abdae9ad42a84c814768151f2c5a1052845986fa640400001300a008b6ba756a0287c91386001189aab0201067481b7ce480e70255161abb2ae45d0bd190b230382363f0ab, 0x8b4ed02a3e51052845986fa6405000506a0f4640e0000040152e01730444e4fc9b8e6ef03a51b3e02400d800026014078020143e489c3001c010b6ab574e04001a774b829d0201727060a8dc9b7ce5c5d5bc771b4e85fe01, 0x11a00c0525c02e6089c2774cc810538f92270c00703fb183c68dbc5f98203b2c297f3f2545fc239c16033f3ab0160abdae9132052b516955f2e22d1f70dcd665d534af846a15c170a962d778e05d53240f800005ce80a0aa, 0x24d4648f9384ee999020a70203e489c30008abf879f704a5a4e74b63db54545d12ecb54c1104f9631646297a2f3010c7ab15e10c812800026014011260066089c2774092e2958464760940000f0260080280498c0a1e3cdc, 0x8600380208d98cf1c144dc23e07c7fbab082f9c12cfe08d448130a4101d9614bf9b055efe156a132162380140280000101300a03d3ba0439c08945cb1ecb54c62c6a2f35a85702600004c028021fe1040180a4b805cc100e, 0x2706080d97111b319e38289b847c0e014a99804b4d4f55e73ad71f73db54545bd0ecb54c20ce9a4d449f39e004413e58c5918a5e8bc86480900d58c1769e2040a0000260140100f0060292e0173044e13ba0414e0407c913, 0xeca0180001300a65c04cb10120000781300454c1443002ed2b00df023faec35098a98b9145ae839cbd0030060000141408d1f244e4fc9b7796749353716a0700000f026014010100143e489c3001c01001a774b881133017, 0x240240000f0140518980e008236633c7051370a981c06f7c00314f1efaee934daa56f0c0300001e0140100a01c0518980498cf1c144dc00c970352e45d0bd190b232a63e618037be053c7bebb0ad4987f80939d05145adb, 0xa0080525c0d4b91742f4642c8ce7414516b6fb282600004c0a00608007c0480a6260407c9130083fde8492bb736d2e8b82a77b5510250000500800404e1fa3f0ab0ea54c0f8002c80480e00024d41ab401200005005041, 0x280182001f22603a960271e209c0000f00404c0280a01c01a8e25c0d4b91742f4028101898f92270c00252c35f4ae46930be0976ed8ff9680998aacc1aa09fe618c9bf56e02d2704e00009805014c4e6d01aab72c413800]
private def sub_c_0_11 : List Nat := [0x640000980500403e1480406d18a54c5f0761c42d38b144524a58c506e00009805ab7016938350000080980f014970352e45d0bd00a313860010522cca7f86ead8529be0c80000502718a2e049062000b22a204e0a000013, 0x1ab4ff0dd5b0a448dc74290b5c141c0368bf1d038b8b144524a58c506400381f0407000009cde95b56c1b80001e04e1802504c0500304003e0292e06a5c8ba17a321646c4c7c804065f302d70506b37ebd0d5a7e0df81f04, 0x7162881c06118b4b60e0380001a9722e85e993b2245468b9e41c00002603c010050200241401204e028070f900d4701883b0281000f913a586be9593062723412cd78f70de5a43004c970352e45d0bd190b230080c8c6037, 0xf269420e3c21e5934308b2a5a0e8000130040140a0324ba028070f900d470188100120a00904003e44e961afa564c189c8d04b35e3dc378600992e06a5c8ba17a0045b60dbe6080ecb0a5fcc5fa240d7c9fc20d61c685474, 0x1e008080090500481380a01c3e40351c0620ec0a04003e44e961afa564c189c8d04b35e3dc378600992e06a5c8ba17a0040649741c190a242901a880ecafe6857c20b1ce81d7de18a46b268547cbb88414a1a5cc3819000, 0xaf9f7862c1723593431054dc496a9a832000008e202d05000009c8678639c1380002600804806014051898102270c007004a381000f82505004813d2c04c6be95c8d2612d26bc37064d20c60371ab4fead8fbadc04800013, 0x20050898cb0037b80500e0361a9722e85e9374030f98616be9603104c6be89cb81aa0caca5270a448c038807f3f082c73a0755f3ef0c582e46b268620a8f97714a1a6a004000020260a2b0852148203b2bf9f841639d03a, 0x4c028100120700a1138600380201293f26e39cdd19609c0081f96342ad7d5b04c0040001300a0508981293632e4f80900c040050f98600381381fb5e0041355b06b49fe605205b0440080000a03c0101302526c04c9f, 0x782171c917804c00202fd431d14c17e4ec9bc7d2d89a399fbfd881f00001409806014051898f98600480dd27963014c64ddf98e0657d3f35e0480000200a03ead9ce517d9403b8103600005014626012854df9244800d012, 0x8bd94db41f38fcc5c9027000008297935161e8e7080852fe7e1058e75cd013250838f0999f96dba3cbda7cd07b93d533d1172719ca02600000a14858e75cd1fc880af9f7862c2b23593b268447cbc7d5ea2b2204445bbe3, 0xb0609c00002019032a9845ecbd079f1540630c9f18815940c400034ebe0c40055318b9372776569e4457d06801002000008f10020000450181960655327a317273587244f077b7eb06b281780039071d703586c60b400553, 0x4bb70e46bc3af51cc0d0250180000143005007eb085204dd9422d531483172764d4b409c5bb5838e6b4db00c8180540438f0621c00400000554c62e4ee3f937b28a408a09fef02d35a0320602f011d05498312a8c3f5b3db, 0x12365abeacc4ba5ce8e480012001890203193766301900c0000980500402a180f9020018048010240229380c2fc05d2e0140a4088cb8010019df3c6766980500000502603c0543000c3e4080090240229381b028c4c0257d, 0x35ac4a5d845600c09828a905a00fe880a008024e24059a3428c2cdf8e60589004009133e20c3f0520240000202601407801e7e6b5894bb08ac01813051520b41584100c0380500401337406cb100e0240000f02600801fd1, 0x40140780e014971a53c7002019894bb08bcfcd6b0060ac0be880400ee068558005a4e38f81191203000002026014078016252ec22f3f35ac0182b02fa2028020a905a026633c796342803b810120000100501e04c00f3f, 0x9620b727f1fc9cd1c3927740899b87aec021015c0c8ba7f440088000040140980f4ee99800f3f35ac4a5d845600c0982cc60192c416e4fe3f9390634778e0292e006959d0588fd101c012c018b2700b1a9d6108212c08000, 0x80252e0112e31ce6e80d00f2c416e4fe3f939a3a0c0e49de55a044cdc3c2daecbcb44009405b0158c1656108212c0480000a04e2bd234e00480000500404c050094b8004033129761179f9ad600c15817d101d319a500c, 0x401409801e7e6b5894bb08ac018130501c0240a00a4b85c66e80d00f2c416e4fe3f939063478e601988fd1009602b19386a69753ba660595842084b0220000780200a04c008066252ec22f3f35ac0182b02623f440700a, 0xb000412e81000004e02b81a7ef16ca5011e20440000f0040140980a0120512e00100cc4a5d845e7e6b580305605f44071719ba03403cb105b93f8fe4e68e83008c058b017cf6e620b6bb24581202a03400510d760540000f, 0xe0180000500404c0780a00803800fd1e7ec498130060b2ecd684500c0240a25c01b319e3b4a0192c416e4fe3f939a38102e66089c32eb013bdc0de8002000078090280340600e014971a53c78d600403312fa20100a811, 0x1680340000403a0300001300a01004d2201400000c200120000082400e0000204d00c00000c1b0080000980500802800bf23074240f0068603e44301b0060c13601f0bd2c4008000040140780103d208057d16252ec99b81, 0x1a004af01a0000047301900002406ddb02e00006809b8c058000090600540011300f26e1838102204aad81439d5440900000448c0a00000803407e210240000201300b52008800012010108100000100780dbe403800001, 0xc7e0cc148280000049402900004ea602800004c134b804e000008fc04c0000d0199ca0940002404608c0000d002be01200000245411000004a2c108000040d8100000120162b81f00001002809a3e074000190353600d800, 0x1d0c4a982c0580000201a17c0b00000124a0ac0011300f26c0600e025f3202c301780fa14f657f3f082c0a803e0800508d02a3c40b81600c5b40e02139c04001a77af608811a044cc094c10473ee6183e9b06b209c1452b, 0x1c01a18012f982f20283e02a3c4b681c02c05c0d81d0500ae189af2a60b06482f0600c4190340240000c8db0680001202600804c0d1080640000c81a1100c4000190344b01800002609a5682f00044c03c9b0142340800c, 0x42fc180000340240c8054860bc0001a0332d4140000042900e00001e0341258002c0000911300f26c0508d0200180a816036498b681c02a0000281a01e065ec01c0000242b0160000681c81500044c03c9b0142340800c, 0x38050088480163c4b682803ab3c17f0f04007c04030062020000191c80c4000023880c00001a96c0bc0000da4c0a00000322601e4d80a11a0400302204a1f40600e0466088fa770500bcb203069202c0580000802c05800, 0x2a0a00e81202c6093ba6640808a1801c0280456782fe1e07c1800f8d403c0000fbe003c0000f0495a818000004abc0f8000323100a80002444c03c9b0142340800c01c01a180150069dc110234cc094c112402d608c7765, 0xc7e0cc1480f00004c9581c0010a7b2bf9f84160540120100b00191300f26c0600e0460284680b1e20540b57b02e11d3ba0400c080a4b610291d05163f0280001247802800089807936028468060100b00180c01c08c058f1, 0x8a8d0808b9b2639480ea9071e018000025c60740000234e070000021f6050000120100b00191300f26c0600e0460284680b1e20540b01000c0881298605005cc12774cc8121800feca08423d7b39c050fb9b06b209c0e52b, 0x4c00078000181140700000c02c0600c00000a5d80c0000198900b00001cd680800001b9f8070010c08980600f26c0500c01c234080120100b00180b0463c4b681702a06c0b00ff9863aa885208e73818e4ec9a0500e71f, 0xc0ac06a1090c0580980d00004c130fd026000120269bc0340000e0280480a80b01202400005012010068d2012000037d102a000033110280000300b01e04809000004c140900000c04408800004c080880000c03c07800, 0x6b00840000e01071c1000003e0800f800005d041000000d2b00f8000388100e8000369dc0e000010038078110240340d02dc9dc7c0d8000100380881201e0241580d05a31454816044840920170340001301a89605c00009, 0x6844454a828056036769794e2e6db0b6c41ce77292e2c7eb195bb6267d8f55c02a979a19bc4230145f0b7c9b00801000005009568020000333401580004809a690280000200648504e000033d50460000481e03c00010011, 0x1a0381700a0000981244201c0000cc4001a000013470140000400e0220480780a042024018220080b46292a02c490bb017010000028115c0028000080247200280003e0840f00904609c0300802a0381064ec9a5278fc54, 0x1400b27cf7d8a0080000904609c03020016054028070180100564f54bb15b139c4e2e6f22a956d8838142c658e06211802729f8801000004da40100001a0320600c000018bd80d00001d068070000180f0090148301402b, 0xc8004c008010000049480100000c048160060000200324800c0001e008094028100080000ca1300a000018220080000d803006000010043ee0080001c4cc0100001d004008000040340200100a57993f6280200001802008, 0x18020038fc00800008074013590040000180f0080a40180000206cbc8040000100180602600c0000103601a768040000040200a0020000181403e03da78040000080e81b00c00c0fe4f54bb15ad4f7]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 11 11 2047 63 4876 98 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 666115 486176 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 666115 486176 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 666115 486176 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
