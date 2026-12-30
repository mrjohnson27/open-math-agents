import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x5e04b0003e04b0005d04b03976223, 0x5e24b0003e24b0005e14b0007604b, 0xb063000070630007a24b0007624b, 0xd063000430630002306300013063, 0x19063000450630002506300015063, 0x51063000310630004906300029063, 0x32063000260630001606300061063, 0x4c0630002c0630001c06300052063, 0x68063000580630003806300064063, 0x1007118b1006518b1001b18b1001718b, 0xc01728b0c00f28b1c01b18b1c01718b, 0x1c01b28b1c01728b1c00f28b0c01b28b, 0x1805538b1802738b1801738b1007138b, 0x4947101401748b1807138b1806538b, 0x556710004d67100049671000554710, 0x49a71000558710004d871000498710, 0x49e7100055c710004dc7100049c710, 0x5a471000560710004e0710004a0710, 0x568710005e671000566710005e4710, 0x354810005aa710005e8710005a8710, 0x59481000554810004d481000494810, 0x556810004d681000496810005d4810, 0x49881000418810005d681000596810, 0x5d88100059881000558810004d8810, 0x55c810004dc8100049c8100049a810, 0x4a0810005de810005dc8100059c810, 0x5a4810005e081000560810004e0810, 0x5a8810005e681000566810005e4810, 0x59491000354910005aa810005e8810, 0x418910005d691000596910005d4910, 0x59c9100059a910005d891000598910, 0x5e0910005a0910005de910005dc910, 0x5e691000566910005e4910005a4910, 0x5aa910005e8910005a891000568910, 0x5e4a10005a4a100059ea10005daa10, 0x49cb10005aaa10005e6a1000566a10, 0x5dcb100059cb100055cb10004dcb10, 0x5a0b1000560b10004e0b10004a0b10, 0x566b10005e4b10005a4b10005e0b10, 0x4a0c100059ec10005aab10005e6b10, 0x5e0c10005a0c1000560c10004e0c10, 0x5e6c1000566c10005e4c10005a4c10, 0x5a0d10004a0d100049cd10005aac10, 0x566d10005e4d10005a4d10005e0d10, 0x566e10005e4e10005a4e10005e6d10, 0x5e4f10005a4f10005aae10005e6e10, 0x5ab010005e7010005e5010005a5010, 0x4d461800454618005ab410005e9310, 0x456618005d46180059461800554618, 0x4d861800458618005d661800596618, 0x41a618005d86180059861800558618, 0x5da6180059a618004da6180045a618, 0x5dc6180059c6180055c6180045c618, 0x4606180059e618004de6180045e618, 0x5e0618005a061800560618004e0618, 0x56661800526618005e4618005a4618, 0x5e8618005a861800568618005e6618, 0x5548180045481800354818005aa618, 0x59681800456818005d481800594818, 0x45881800418818003d8818005d6818, 0x5d88180059881800558818004d8818, 0x55a818004da8180045a8180041a818, 0x45e8180045c818005da8180059a818, 0x5a481800460818005de8180055e818, 0x5e68180056681800526818005e4818, 0x5aa818005e8818005a881800568818, 0x5d4918005949180045491800354918, 0x3d8918005d69180059691800456918, 0x41a918005d89180059891800458918, 0x45c918005da9180059a9180045a918, 0x59e9180045e918005dc9180059c918, 0x5e0918005a091800460918005de918, 0x56691800526918005e4918005a4918, 0x5e8918005a891800568918005e6918, 0x55aa18004daa180045aa18005aa918, 0x4dea180045ea18005daa180059aa18, 0x55cb180045cb18005e6a1800566a18, 0x45ec1800460b18005dcb180059cb18, 0x560c18004e0c1800460c180055ec18, 0x45cd18005e6c18005e0c18005a0c18, 0x460d180059cd180055cd18004dcd18, 0x5dee180059ee180045ee18004e0d18, 0x5e931800569318005e7018005e6f18, 0x4565200049452000454520005ab418, 0x498520004585200051652000496520, 0x49c5200045c5200049a5200045a520, 0x4605200049e5200045e5200051c520, 0x526520005e4520005a4520004a0520, 0x5e8520005a852000568520005e6520, 0x4567200049472000454720005aa520, 0x45a720004987200045872000496720, 0x45e7200049c7200045c7200049a720, 0x5a4720004a0720004607200049e720, 0x5e67200056672000526720005e4720, 0x5aa720005e8720005a872000568720, 0x458920004569200051492000454920, 0x51a9200045a9200041a92000518920, 0x520920004609200045e9200045c920, 0x56692000526920005e4920005a4920, 0x5e8920005a892000568920005e6920, 0x4daa200049aa200045aa20005aa920, 0x5a4a200049ea200045ea200055aa20, 0x51cb200049cb200045cb2000568a20, 0x526b20004e0b20004a0b2000460b20, 0x51ec200049ec200045ec2000568b20, 0x568c2000526c20004a0c2000460c20, 0x460d200051cd200049cd200045cd20, 0x526e200049ee200045ee20004a0d20, 0x454628005ab420005e932000569320, 0x456628005d46280055462800494628, 0x458628005d66280059662800496628, 0x45a628005d86280059862800498628, 0x4dc6280049c6280045c6280049a628, 0x49e6280045e6280059c6280055c628, 0x5a4628004a062800460628004de628, 0x5e66280056662800526628005e4628, 0x5aa628005e8628005a862800568628, 0x554828004d48280049482800454828, 0x4968280045682800416828005d4828, 0x45a828005988280049882800458828, 0x45c828005da828004da8280049a828, 0x4608280049e8280045e8280049c828, 0x526828005e4828005a4828004a0828, 0x5a882800568828005e682800566828, 0x49aa280045aa28005aa828005e8828, 0x51ea280049ea280045ea280051aa28, 0x5a8a2800568a28005e4a28005a4a28, 0x51cb280049cb280045cb28005e8a28, 0x520b28004a0b2800460b280055cb28, 0x526b28005e4b28005a4b28005e0b28, 0x45ec28005e8b28005a8b2800568b28, 0x5a4c2800460c280051ec280049ec28, 0x5a8c2800568c2800526c28005e4c28, 0x4dcd280049cd280045cd28005e8c28, 0x5e4d28005a4d28004a0d2800460d28, 0x49ee280045ee28005e8d28005a8d28, 0x5a8e28005e4e28005a4e28004dee28, 0x5a8f28005e4f28005a4f28005e8e28, 0x5e9028005a9028005e5028005a5028, 0x454730005ab428005e932800569328, 0x456730005d47300059473000494730, 0x49873000458730005d673000496730, 0x4da7300049a7300045a73000598730, 0x45e730005dc7300055c7300045c730, 0x4a073000460730004de7300049e730, 0x56673000526730005e4730005a4730, 0x5e8730005a873000568730005e6730, 0x5daa30004daa300045aa30005aa730, 0x566a30005e4a30005a4a300045ea30, 0x5aaa30005e8a30005a8a30005e6a30, 0x5a0b3000460b30004dcb300045cb30, 0x566b30005e4b30005a4b30005e0b30, 0x5e8b30005a8b3000568b30005e6b30, 0x4e0c3000460c300045ec30005aab30, 0x5e4c30005a4c30005e0c30005a0c30, 0x5aac30005a8c30005e6c3000566c30, 0x4a0d3000460d300059cd300045cd30, 0x566d30005e4d30005a4d30005e0d30, 0x5e8d30005a8d3000568d30005e6d30, 0x5dee300059ee300045ee30005aad30, 0x566e3000526e30005e4e30005a4e30, 0x5aae30005e8e30005a8e30005e6e30, 0x5aaf30005e6f30005e4f30005a4f30, 0x5e703000567030005e5030005a5030, 0x569330005ab030005e9030005a9030, 0x49aa380045aa38005ab430005e9330, 0x45ea380055aa380051aa38004daa38, 0x5e4a38005a4a380055ea380049ea38, 0x4dcb380049cb380045cb3800566a38, 0x4e0b38004a0b3800460b380055cb38, 0x45ec3800566b38005e4b38005a4b38, 0x4a0c3800460c38004dec380049ec38, 0x526c38005e4c38005a4c38004e0c38, 0x49cd380045cd3800568c3800566c38, 0x4a0d3800460d380055cd38004dcd38, 0x566d38005e4d38005a4d38004e0d38, 0x5e4e38005a4e38004dee380045ee38, 0x567038005e4f38005a4f3800566e38, 0x45aa40005ab438005e933800569338, 0x59aa400055aa40004daa400049aa40, 0x55ea400049ea400045ea40005daa40, 0x566a40005e4a40005a4a400059ea40, 0x45cb40005aaa40005e8a40005e6a40, 0x460b400059cb400055cb400049cb40, 0x5e0b40005a0b40004e0b40004a0b40, 0x5e6b4000566b40005e4b40005a4b40, 0x4dec400049ec400045ec40005aab40, 0x460c40005dec400059ec400055ec40, 0x5a0c4000560c40004e0c40004a0c40, 0x566c40005e4c40005a4c40005e0c40, 0x49cd400045cd40005aac40005e6c40, 0x460d400059cd400055cd40004dcd40, 0x5a4d40005e0d40004e0d40004a0d40, 0x5a8d40005e6d4000566d40005e4d40, 0x49ee400045ee40005aad40005e8d40, 0x5e4e40005a4e400055ee40004dee40, 0x5a4f40005aae40005e6e4000566e40, 0x5e5040005a5040005aaf40005e6f40, 0x5e934000569340005e704000567040, 0x5daa480059aa480045aa48005ab440, 0x5a8a48005dea480059ea480045ea48, 0x5dcb480059cb480045cb48005e8a48, 0x5a8b48005e0b48005a0b4800460b48, 0x5dec480059ec480045ec48005e8b48, 0x5a8c48005e0c48005a0c4800460c48, 0x5dcd480059cd480045cd48005e8c48, 0x45ee48005e8d48005a8d4800460d48, 0x5e8e48005a8e48005dee480059ee48, 0x5e9048005a9048005e8f48005a8f48, 0x5a4d50005ab448005e934800569348, 0x568d50005e6d5000566d50005e4d50, 0x5a4f50005aad50005e8d50005a8d50, 0x568f50005e6f5000566f50005e4f50, 0x569350005aaf50005e8f50005a8f50, 0x526e58005e4e58005a4e58005ab450, 0x5a8e5800568e58005e6e5800566e58, 0x5e5058005a5058005aae58005e8e58, 0x569058005e70580056705800527058, 0x569358005ab058005e9058005a9058, 0x5e4f60005a4f60005ab458005e9358, 0x568f60005e6f6000566f6000526f60, 0x5a5060005aaf60005e8f60005a8f60, 0x5e70600056706000527060005e5060, 0x5ab060005e9060005a906000569060, 0x5a4e68005ab460005e936000569360, 0x568e68005e6e6800566e68005e4e68, 0x5a5068005aae68005e8e68005a8e68, 0x569068005e706800567068005e5068, 0x569368005ab068005e9068005a9068, 0x5e4f70005a4f70005ab468005e9368, 0x5e8f70005a8f70005e6f7000566f70, 0x5ab470005e937000569370005aaf70, 0x569380005ab478005e937800569378, 0xa10620109906201005ab480005e9380, 0x99462010b9062010b1062010a906201, 0xb9462010b1462010a9462010a146201, 0xb1882010a9882010a18820109988201, 0xbd622010b4e22010bd882010b988201, 0xbd883010bd483010b4c83010bda2201, 0xa9ca3010a1ca301099ca301091ca301, 0xa48a30109c8a3010b9ca3010b1ca301, 0xbd8a3010bd4a3010b4ca3010ac8a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xa20c40109a0c4010bd8e3010bd4e301, 0xb4cc4010ba0c4010b20c4010aa0c401, 0xbd504010b4d04010bd8c4010bd4c401, 0xa24e50109a4e5010924e5010bd90401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd4e5010b4ce5010ac8e5010a48e501, 0xac925010a49250109c925010bd8e501, 0x92506010bd925010bd525010b4d2501, 0xb2506010aa506010a25060109a50601, 0xac906010a49060109c906010ba50601, 0x9c926010bd906010bd506010b4d0601, 0xbd526010b4d26010ac926010a492601, 0xa25070109a50701092507010bd92601, 0x9c907010ba507010b2507010aa50701, 0xbd507010b4d07010ac907010a490701, 0xac927010a49270109c927010bd90701, 0x9c928010bd927010bd527010b4d2701, 0xbd528010b4d28010ac928010a492801, 0x72883110628831105a883110bd92801, 0x6b0831107ac8311062c831108288311, 0x5a8a3110838831107b4831107308311, 0x62ca3110828a3110728a3110628a311, 0x730a31106b0a31107aca31106aca311, 0xa314311073143110a2d4311062d4311, 0xa3983110a3583110a4143110a394311, 0x628c41105a8c4110a41c3110a3da311, 0x6acc411062cc4110828c4110728c411, 0x7b4c4110730c41106b0c41107acc411, 0x731441109ad4411083cc4110838c411, 0xbc1441109b944110b31441109b14411, 0xbc1c4110ac1c4110bb9841106b16411, 0x9b14511073145110b2d4511062d4511, 0x83945110bb145110b3145110ab14511, 0xbb945110b3945110ab9451109b94511, 0xb31651109b1651106b1651109c14511, 0xab5851109bd65110ab565110bb16511, 0xbb985110b39851109b985110b358511, 0x73146110a2d4611062d46110abda511, 0xa4146110a394611083946110a314611, 0xa3566110a31661109b1661106b16611, 0x62d44190a41c6110a3986110a358611, 0x73144190bad44190b2d441909ad4419, 0x9b94419083944190ab1441909b14419, 0x9c144190bb944190b3944190ab94419, 0x6b164190bc144190b4144190ac14419, 0x7b564190bb164190b31641909b16419, 0xab9841909b984190bbd64190b3d6419, 0xbbda4190b3da4190bb984190b398419, 0xb41e4190bc1c4190b41c4190ac1c419, 0x728e5190628e51905a8e5190bc1e419, 0x7ace51906ace519062ce5190828e519, 0x838e51907b4e5190730e51906b0e519, 0xaad451909ad4519062d4519083ce519, 0x9b945190839451909b1451907314519, 0x6b165190ac1451909c145190ab94519, 0x9b5651907b565190ab1651909b16519, 0xab9851909b985190ab585190abd6519, 0x9ad4719062d47190ac1e5190ac1c519, 0x73147190b2d47190aad47190a2d4719, 0xbb147190ab147190a31471909b14719, 0x9c147190bb947190a39471908394719, 0x7b567190bb167190a31671906b16719, 0xbbd67190b3d67190a3d67190bb56719, 0x9b987190bb587190b3587190ab58719, 0xa3da7190bb987190ab987190a398719, 0xa41e7190bc1c7190b41c7190a41c719, 0x72906210629062105a906210bc1e719, 0x7ad062106ad0621062d062108290621, 0x839062107b506210731062106b10621, 0xbad46210b2d4621062d4621083d0621, 0x83946210bb146210b31462107314621, 0xb4d46210b4146210bb946210b394621, 0x7b566210bb166210b31662106b16621, 0xb3586210bbd66210bb566210b356621, 0xb3da6210bb986210b3986210bb58621, 0xb41e6210bc1c6210b41c6210bbda621, 0xbad48210b2d4821062d48210bc1e621, 0x83948210bb148210b31482107314821, 0x6b168210bc148210b4148210bb94821, 0xb35682107b568210bb168210b316821, 0xab988210bb588210b3588210bbd6821, 0xbbda8210b3da8210bb988210b398821, 0x629272905a927290bc1e8210bc1c821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0xb2d4729062d4729083d272908392729, 0xbb147290b314729073147290bad4729, 0xb4147290bb947290b39472908394729, 0xbb167290b31672906b167290bc14729, 0xb3587290bb567290b35672907b56729, 0xb3da7290bb987290b3987290bb58729, 0x9ad4929062d49290bda07290bc1c729, 0xab1492909b14929073149290aad4929, 0x9c149290ab9492909b9492908394929, 0xab1692909b1692906b169290ac14929, 0x9bd69290ab5692909b5692907b56929, 0x9b989290ab5892909b589290abd6929, 0x9c1c9290abda92909bda9290ab98929, 0x72928310629283105a928310ac1c929, 0x6ad2831062d283109a9283108292831, 0x7b528310731283106b1283107ad2831, 0xa2d4831062d4831083d283108392831, 0xa394831083948310a31483107314831, 0xa3d683107b5683106b168310a414831, 0xa41c8310a3da8310a3988310a358831, 0xaad493109ad4931092d4931062d4931, 0xab1493109b149310931493107314931, 0xab9493109b949310939493108394931, 0x9b169310931693106b1693109c14931, 0x9b569310935693107b569310ab16931, 0x935893109bd6931093d69310ab56931, 0x93da9310ab9893109b9893109398931, 0x941e9310ac1c93109c1c9310941c931, 0x72928390629283905a928390ac1e931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xb2d48390a2d4839062d4839083d2839, 0xb3148390a314839073148390bad4839, 0xb3948390a394839083948390bb14839, 0xbc148390b4148390a4148390bb94839, 0xbb168390b3168390a31683906b16839, 0xbb568390b3568390a35683907b56839, 0xa3588390bbd68390b3d68390a3d6839, 0xb3988390a3988390bb588390b358839, 0xb41c8390a41c8390a3da8390bb98839, 0xbc1e8390b41e8390a41e8390bc1c839, 0x73149390aad493909ad4939062d4939, 0xab94939083949390ab1493909b14939, 0xab5893907b5693909b1693906b16939, 0x9c1c9390abda9390ab9893909b98939, 0x93149410731494109ad4941062d4941, 0x6b1694109b94941083949410ab14941, 0x9bd694107b5694109b1694109316941, 0xab9894109b98941093989410ab58941, 0x410820941e9410941c9410abda941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x5c082000540820004c0820006b882, 0x4a102000421020006e08200064882, 0x6a102000621020005a10200052102, 0x639020005b902000539020004b902, 0x5c102000541020004c1020006b902, 0x4b202000432020006d90200064902, 0x6b202000632020005b20200053202, 0x63a020005ba0200053a020004ba02, 0x64a020005c2020004c2020006ba02, 0x5bb0200053b020004bb020006da02, 0x543020004c3020006bb0200063b02, 0x4c3820006e3020006db0200064b02, 0x6e3820006db8200064b8200054382, 0x5990a0005190a0004990a0004190a, 0x6490a0004c10a0006990a0006190a, 0x4a98a0004298a0006e10a0006d90a, 0x6a98a0006298a0005a98a0005298a, 0x6498a0005c18a0005418a0004c18a, 0x5428a0004c28a0006e18a0006d98a, 0x6e28a0006da8a00064a8a0005c28a, 0x6db8a00064b8a0005438a0004c38a, 0x5b992000539920004b9920006e38a, 0x5c192000541920004c1920006b992, 0x4c2120006e1920006d99200064992, 0x6e2120006da1200064a120005c212, 0x64b920005c392000543920004c392, 0x53a9a0004ba9a0006e3920006db92, 0x5429a0004c29a0006ba9a0005ba9a, 0x6e29a0006da9a00064a9a0005c29a, 0x64b9a0005c39a0005439a0004c39a, 0x543220004c3220006e39a0006db9a, 0x6e3220006db2200064b220005c322, 0x64ba20005c3a2000543a20004c3a2, 0x5432a0004c32a0006e3a20006dba2, 0x6e32a0006db2a00064b2a0005c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b20006e3aa0006dbaa, 0x6e3b20006dbb200064bb20005c3b2, 0x540000003c000000240000000c, 0xb40000009c000000840000006c, 0x100400000ffc00000ff4000000c4, 0x102c000010240000101c00001014, 0x104c000010440000103c00001034, 0x1084000010740000105c00001054, 0x10ac000010a4000010940000108c, 0x10d4000010c4000010bc000010b4, 0x110c00001104000010e4000010dc, 0x112c000011240000111c00001114, 0x114c000011440000113c00001134, 0x23d000000f5000000ee000001cd, 0x31d0000038d000002ad0000015d, 0x1d5000003fd]
private def sub_c_0_0 : List Nat := [0x771b18006bcd74d19e9c087ec6401bbb27f7b17630003a438dd6ec5001af8e615e2bef5b62000d6c7c8843ae0dc1c9dbec3001ad9dc3b917db08006b6773b04006b677188400621c41b0310000d56d6360000d73ae85febf, 0x7702140022f7c88b9f31cdd89b1c006bbd7104206bec81f009ef3c279db0e096c639af981a9d045d021fdbe7592efc830e37a0640c73d8d8c0035deb8d6cf7a0141079db0e093c281aff9f640fd88f981aa2e7cfb1842887, 0xd79aea07c0263b045a36c6250f7a086c381a7c9ff3ecd8fb21f41cc2bcfedda0370e4eb9d99032eeeeb64000d79ae9ef40263b045a3410d87035ff3ec10aea0c71637541c9d4bb32060dddd3fb2c0731f36c8001ad842887, 0x1af35d6b6824ff9f60e152a0dde897774e129dc0bd76463a08ecbd960018e1f0810f70bcecb0007c18e3bf810b2765000822c6cf831c7b902164ec900103e013de63a7ca08b4681bb18946c877eeb5648857bbb20006be, 0x81fb19ef40281b04364928592eff653ecd96fece61d27cdb31e81602c6eeb65800824ff9f64027bdb3208be73e1b30006bcd75035648de804f78943bf3e08bde2ecc7f6a541bbd07a263b66000d75ae4e90287a0f44c76cc, 0x81fb19ef40281b043649287d904842ba875a638c86c77b1b2842800d79aeb5b410d8c411ef40281b03f64928d94ff9f62c977fb2f668377a25ddd386f094ee3650007f6730e93e67a0580c86cc76bb34003cf7621bf66000, 0x1adf5b06c772edc5e9ea7ceefc943ce20c400a6bc5752595da6c53a8f41f798ed900035f40f804f79f66c810ad1a089f07ce730af3b40e0eb76490679c21400128299044f86c620cf72043cc593b24001f020eeb763000, 0xd87a9dcbb71082f606be6d907c9f46ca7ceeb49412679cf1480085001ad8f931d772edc5ea2e784f916484a800eb894108750ea8b1eca001adf5b06c772edc5e86d3d50216484ad907c117c007d0eb8933a831c641ec6c8, 0xd9e0020a3d831c6c4d9ece7dc7c1d6906298eeb67800528a59ea6ce000ec9d40e4d9a002013de10bb2042800d90fb1ff6cbd90001236cad960035bebe0925d5daeca001adb5b86c3d4ee5ed049d900035beb6804f7a07885, 0x7e9b37681f07e6a51266d152d000173fbd9e003668e4d9ceb4b1ed1000eb4940e4298f71f9aca20cf3368000d6dadf5f3b87722f8240817bd00a0786c0e45d5d5bb548cfd366ecfd8cfcd2629452c392003fb75a62cb1ece, 0x10b009ef06c3d4ee5dbbbd1041b45e84b200fc606be0798eab68b1d82820c14bae75259414800da0932003e168a8b9f522fda2001e83ee2c648dd6ed0001adb5bebdd7dad442c027bc124baecad96ee1dcecf7561b0390be, 0xda27c369bb976e2f425badda441b69800d6db458ec06da61c1d6bb820db4825a49762fc8bc177638f6369800da21c85f40675a41b69249094fc9d8b1c2f05ddec6d3001011e6102da4001f9c05499b44006b6d6faf75cecf, 0x7fa62b6b000d7bafb5aa497f6f50bc02e779b376b000d6ceb5df84c09cee026000d6db4f6a6d57e701565404dac7cb61bcc206eb83906e76fb4c003f480c92b6b00063afd20331c7e5011246d5001af9f8bd3315b50006b6, 0x52c52c6fbe07f80d5e3bb03dbb31e882fdae0016534668a48dd6ba845e5edf53bc45c411f03f139bb5c006b609cee1dc8be09c0035f3de80421767829da6c74f840609841b692ca7b8f84e615e7541c36b6d2001afb6b3d6, 0x804f7b6b95eda0ef5f024c245b51fe90406a7494b3b075aff03794b1beec5e382f3daf4417800d6faf84118a244eac91000d77ae35eebed6a0a767ed280ab29e640d808f7a01085da7b5df724cda8411de18a2f6ff5d41cc, 0x53b3f6940509c0bd6540d7bd00842ed3da0ef5e49cc2bdb5ddabfd315b40006bdd7dad5261cd7a0fb9d802e1c2f536b8002443741abfd2f6931e86d0000eadda8de06a0035deb8d7bafb5a829d9fb4a02aca79903602085, 0x80db40416d777a375fea4c1bcf41f717b05c5e5e8bd87761bf6602574e094006b7d7bafb5a885da020814ecf7bd00b694055950102702fd8701a06ed3398ff5261cd7a0fb8bd82e2f2d15ec3ea0de8bdd3bad247b5c006be, 0x76aee1dc8be757b3601072244f7817c0d7f6b25238e1802fb9e18303a0f45f21cf05e00366b4624afb9e1a951c8eb4b19607a80bc000e4250fb814800d6faf75f6b5d75ae442c027bdb3c14ed3da50156540481a13817ec3, 0xd7dadf5b08504b03c413b87722f8c53b57560a5d6bde05e749f76d068c0bc006bed6fada0108504b03c413b97701c8c53ab76a489ef40d59302367bc31c2411f6ed00008bd173e4d9e0035b6b7d7bafb5a88504b03c4118a, 0xd6e21412c0f104629dabb87722f9d5ecd8041c9ef029d8cf62041790520035b6bed6e21412c0f104629dabb87722f9d5ecd8041b1ef02975a8bc17ed081ab25f21cd3a6fcc148002c6d1892bee52a749ea1762c0efb68000, 0x80421412c0f104628913b8772ed5d58720d82fb6682905e7c117c0068d03763408d9ef90e9bf339af0c709047da0940004ad8cf45ec2487daec482160759b18006bdd7dad4181777deec5246c6000eb5ee12805e0035b6be, 0x7f4639e8bb30dc129ffc0d000f99f49ea8040035b8490db00def000d6e1203640517c0035b82580a0a424085001adb5f6b777300012c050925d1d53b448afb1f988252c38f62bdf75a8b8e9be97f8d1414800d6fadb5f3de, 0x20037b483af755a44b1be1d1200207ebbd79a3a0780081faef5e68d81e00207ebad71a320780081faeb5c68b81e0035ceb581fa2a07800d73ad744c0f001adb5f6b776eee4128492e8f79da08268c0bd22c0245c8b5f224d, 0xd7da3c80e9082af4c910de7b5a4745800d6dade07ebe81b00012bb90521b60abd37b2208941747b4f2b478ded21a4414800d6dade0002517cee5db8290daf4f66c0dd12f2b4512809700e06800794f24a668a00103f5f68f, 0x77af2b4515f2984a1efbeb82a5e0af06d774ee0a684f797a2c00190250ea206800d6fadb5eebed6b00012c0d05212202e8b77af28a612882a1b4f5bb876afac27ecd2bcf2c9314d802faa063ba05d04c371ed7580a40040f, 0xd6fadb5eeb976eee436c03096f78803af7547ab643e17c058d17a2e750f1df502a0540035b6b710b0001282981ba2c5f3b976e1b5ef4037e212f66e8ad120a400415d17a2c006b7d6c1b480bb9d17a2c006bed6fad812848, 0x3a0fe345800d7c5d1233b4784914e83f8d140035b6b7092919dcbec0d8918006be04a2f814885800f1cc519068cf41d46892e8ed1d50e378e0035b6be76eee5ed40a2be12de1689001adb5f3b97bc0a9de9ea2befade3800, 0x7a0d154b1d37f80c0006b6d6faf75f6b50522160002517cee5db86d78ef4f45bde8060a825bca792ef49194b3d5029ffbdb796eedd797c76838de80308281b8f6bae0540035b6b776eee412b4610500b453da81412de11cd, 0x1adc8184809e1ba063a724c581d6e8c000f41d40e352af21fc1cdd160035f346314641ed40a7a0ea0afbc27605e025ba776237de3800d6dadf5f02a7e00a442c0004b05436bb8772eadd804f09057df13e145e8b8b23e9, 0x60d19e3bb90da20b459747b2ea8c83d075038c14800d6daf9dbbb9d12f6a053d37b212caf3c27d2734e83f8d160035bebe68d04df8025090f1dd586d104f4decbda2bcfa7459b37b0eef463b349a396063c824c8b9d6bc7, 0x1adf5f6b67b80a812882816120ba3b7768ea8422457f0fe7629ce7d20c0006b6d6e0a412ec20e22f5db8480e1054438828160a8006b6d6e09600029d8421c5ebb70902fa02c150da0a4006b6d6fafa0002510a0a4153f0, 0x17c0035b6b781faf8183dc052095dc3b909e12042bf082a7c5f5bb045e41df13ca399a3f48e9010e0035b86c0e501842800d6dadf5f02a052094183b877213c2440b244629e53cb756ed4a610720a53766bd83626cddd030, 0x10e0c1ee02a0520942440b17db520ac030d8c74f8406828fac27a2e3a6fa5d91647b0589d712477ceb0258be001adc1284810e0c1ee02a052c70369f1808f7df584b3e08bdf84137d4749d91637ae6c4b03ac248f01d484f, 0x1c704debbb205c21c006b7052f701808717c12601bdf3e20c0006b6d6e2f9db887060f70149226381b4f8c047be12c5f000d6d03f5f40b17cedc438307b80a76a4158067c025baf7d6419173ca7c1a3ce6e90d22488006b7, 0x52c720203076e48b6a90639aebf623c7000095f841368b0382524d7665f0bbbd72440035f15f20e0958eed520d018e6bbc7fa5f126bd117c0035bebdd7dad41802a052094241747bc125da3aa806f7d22b1c3e2fb1d6906, 0x2f0ec9de0e32440035bebdd7dad443be1054eb436bfe052c720203017cfc209b4524648825ba705cec94b3fc492735f90be0000c0153ad052c71f08be82648da2bf0808095e392281ce9c27a4d2eeecc91000d6cf84153ad, 0xd6ef60c76cd778578be3af80c1b1e38003e0fadf4a2e244000180296382f8f8beb3e08be09bea68a2f8006b7d7c21c36bfe052c7202030054eb5f090717cf7df595e245b54831ccdac2f8006bdd7dad41802a7e104deb82e, 0xd6dadf5f0300540a412887770ee42784810b0558e41368b005ee9ef75af8483bab76057c43800d7c0c01502904a21c5f4157e2c760a345244eb5f090624cf1cafbeb3d457a033aa09eea4c73b252afece62967e821c006be, 0x826fb5ffb1d17c488f89f07d273916bb2320638b03d1490f01f20e0492e9dda84b2440035bb46638fb5ffb1d17ceb41790624c489e6a49d94f86031eb0daec09100017c921e898e2ee5f1d93ba1be488004017de9205f000, 0xd6fa25ff06cd120035bebe0905d1d568b001afb5bc0568d02345ecd78e628bae897fc1b1e3800d6fa2e02ecd810eac410497b4f1de3800d6f021a36cada8f4e0340d0d9a2745800320639ec4050000c043b460540a412b1c, 0x802ec9d46cd52a38c933ab780208b2bda7f0f20e69650004881808768c0a81482563af1e00bef49afed4a248764ffded9903d8f61d682f2f8419de02f000c75a3405750419e3928d17a25ec3bc2f8f1c006be315a2744800, 0x525e8152cb784f34b23ad296535dd030000138bdbb205e0035b04dd84edc5e82a001af8128290540c043b462440bdf84136365960698a320ec9d42961c6fdb45a957b4fe0af9cc7900a4006bed6ed19e9bd87b25d0be1b3, 0x5e0c1658878101bddc8487970188084d001ad8128297e092c153b23645e9ebb1b0dcfb9dc1900df0544380004a0a52582a7640bc181b22f4b2c26bba29a395d69647bef92069627dcf458d84d00041081c0809a000d9025, 0x1ca134006b6d6e09414bf04960a9d917a060f658e2cb208eadde06f0daeddf98481bb019e590309a000128297e092c153b22f4b2c179b27ae0c026ba72090560440d636fb818000d6daddf802505292c153b23645e9eb84d, 0x2f40c1ecacb6387b9f70873daf75e012610e000128297e092c153b209a6c4182cb802f44933c0776750943eb10e0035b6b704a0a5f824b054ec8bd0307b2b2debb1c7dc135dd3a70deee1dcbab0dc12200c0631c405e8bcb, 0x780eec8392575a8bcf8beb060000128297e092c153b209a5d843bdb316fb9df2cb296491d6c017ba7bc9100004a0a5f824b054ec8269b12f40c1ec96075a21e0998b7dc41dde3bb29a21c000250520a9f824b764134b03ad, 0xd6e09414acb7800c18ec01054eb5d41f02c48b5f4ba9106edc2408510e0035b6b70600941482a597a2e0306c772ea9d786d2f47aa043b27b49336a04d0000941482a596fc125bb22f40c1ec84d2ec6c443bbe7b662df7122, 0x7e621c006b706009414acb63a1342406c80c134006b6d6e0941482a060c74269067505e843acb772ed07292248a125fa4080da134006b7060c742690610e0941482a75ab2e00c062001b6042ca792491ffbdb3d8488006b6, 0x3e4fadd4bcb09a489e6acada3010e69ee7c0488006b7d6c0c012848052b2c42bb80d8ff84140609a421e03cb7527c9f58877fa489e6acada3010e69ee7c05940004d04a0a4150ded9afccb10e475a4880004d052095258dd, 0x5f011de104774ef8b01ed75af749318a001adf5b16506009424029596215dc06c7fc2082682a780ea4913fd496ec9f717a2c46c4c73ad775b32073fc246b28e7bdb2440035beb606009424029596215dc06c7fc20a033c0, 0x10473dfe92209a0a9f99d352aeb5f914b0de7b9d614b001adf5b12206009424029596215dc06c7fc2082682a496fb9f998a81cf7da292675a8b9f4a2f398f88e7800d6e0941482a7645e826bee244594242cb0601b2032ca, 0x39eff41324c314098006b7d6daeb5c83004a12014acb10aee0363fe10473dfe9222cb0182682a81cf7ca59cd77af88f912445a741d6bfbd98498c63ee766098130007d2f1892124001adf5b03004a12014acb10aee0363fe, 0x31c21c00026768ea81810010e214006b6d6e134180250520a9658480d8216033fe770208136d4806b2b68a4c05f011d917a244f00f91ed7d6f80e682600042081bbc79237891000d6fad8180250900a5658857701b1ff082, 0x7f7b30bd083318ea1d4bb31c4488006b6d6e099dbbb9052125650870da1be02087001adf5b029594099dc84976e09443a4b499b51fec0a10821c006b7d6c099dc84909a0c012829054b2dd93ee05e5e9d508579642200bd8, 0x2508b5d6825001adb5b88704cee418025052b2c42c08806209ff3da3d4ebc84100796214006b6d6e21c133b77720c012829054b2c3686f80cffa0208281c489d917a754214843cb10a0035b02676eee41282905492d23bb4, 0x31e20400411800fb8bda4c7a6ed42686d001adc3684d000eadd8164060000128880520035b825102098006b6d7dadc128295960a81804d04cee5db88710a5d345bb4496915d93ee7e6f7836882108642044027a6423453c0, 0x758e9cb008800021710ec10e5b09d43ad06009814887364f65da8811c21b5f69ef24afa1f51cd3a6fe4438007aef3c408e1d94f4e0597b10e00310ec10e5b09d43ad0600998d86e0da205ec9b2320ec5d3bf11c221400025, 0xd7c5d492000102641ec922001887608260521b209087001adc3606c001b09d6ba8d8209b108290e421443888244f5c4086d3def742504f80e214006c2750eb443888c43b04390292c06c9df3d959412840c007ba7bc91000, 0x4c0d4938817b26c8923ba7b4530a5bb02be0035f15f2960001292724e0036082624ceadda94c1c8fe765835816f2565035001b07108870e421c006c104d88414ec27502160a087244499ec3d93662140017b24902c93000, 0x1bcf24b28000921385e95f04c21a0584e00009443086001ad9db95f001adc24849001b084295f764595d5bb51c8214006c22beec843885d8209b10829248f6a0614b09eec0a60e47e2fdc940e3816f316516500021c42ec1, 0x24eef0ba8817b5031d915e75ef21e09cd09e5f1fd3a91c45f0006be2bc5780002568e624003d310a13824ecd2ca49c40baa7b2098363fe2ca001e98e429821424bee2ca098babaa7b2418b2800d7c094c497500102dfcaca, 0x63af60bc96280d005e006c252ebcc500004a4a49480010a13882ba80925d4d9c0b0daf616517a63ac6e03965000f4c4284e092594be10549902c13175768ef071905000ec9f7105366f65de10620a001ddbd820a41400189, 0x1adc41082000b28c4ec8815031a32cb7c68b916bea31c000c5100242ff8c5000778ea86f0260d8fb0c500020a2142496531502cc6026754594003ca816484c600004a484908002caf644284e20aeb5d43d3092931f71f0, 0x92b2817a4cda8fc60534620a0004284e092f4c82ba875a594c48817b2629e52ca31c0984141405cea88402e000098afbc9794ea0d9bcb0dc5e5ffbbb05c385e782e001ad75f6bd05c0b8003a875a63cd9800752eb8b118f, 0x1baf4816000d7da40b2800d7d03f4792300049c91bba1c8000a598968cfa94a96524e390163c82bc0b000127246ea9df3ba7981b01604f7a4ecd4b02c001ad75f6b80580b0003a875a6c8b11d179eec5d986e2ca00017085, 0x24c6301317575439000085092414160262eaea8939217940b0001053120b84284e0930301604b2f0e9dd8a48492ff0c83b275037c160007b452cc4c0c7fd029a33f1828fa8163b2364204723ad7948bc91965d22379e4100, 0x7b502cf5aca76053080bc905e0002484d7fc0b8000850920b8160e409d02d6502f814931f898d108e9dd88df0580007202c05c2142704904c5d4afbb475412c71921764fb9e49b220c409eb84e0000b01708509c125d417b, 0xd41782cc43b0761087052099d440c8161b565aca63901c1780005e0b365849c43b0761087052099d43fa7f21b54a296638fd41a80005e12765124d840d766bab05e0001602f04db04af84d0de12e0202f0000b0173fe, 0x80e2080008204db043680005e62416035c43b04438267fcf6a061eb09eec08084e794b2a03bc92080d40018924e4a1e0bea2bcf48e61d47f41380002c09a0b81315f0de12e020350000b01a82f09a0b81315f0de12e0202f, 0x7e6f8f6222f78a0c40017504cea9da0e552db0436c0309af7c9095f17a62493c0e75a6cd269f145c129f9be339a0c5e2831001ae35d031062000ba826754ed072a96d8257c36c030def7c5ebee3e2eb5ee10720cf3526ac9, 0x7544a4c4ec12be1b60186f17aed0414007dcb2471bff36620c4180004db04af86d8061bdef8bd2eaea8f8bad7b841964acb80e20800026d821b60184d7be5d5d51212be2f5da2961ca208c4927063039d69b349a7c51704a, 0x1c8000136c12be2f5d6975754484d9bc50948bdf18df00020c36bdf04db04af8bd2eaea9da0e33a6eb4428000621b5efc0304db04af8bd2eaea9da3fc3124a441bc079a214838e37dc20c003a875a590b13d510a000ba826, 0x4db04af86d8061bc268317be5d5d512117aed1d69f145cfb9f998939b039f7bbd48a37c8440709440818800c4249dd6ba810263c720e5766fbc8404b362408000817ae40dd384b0df00dec990096001e93b421009836412, 0x1be000189f063a1c042c1220c4a4149b31be001e0e8b10a00018849806f7def1f182220c0004d0d902441000d6e12024000062ff83680004db04188350920c40017504cea836c0310a0c49394d7dc20883bcd06200042883, 0x7f89214b3f52ea0035c6bb0680d0000267fd0476584824ef38930003dec75d692181241de71250000c5f3bad24e484000860e47c8429272106cc82800062f6824049104f9c41c111bf024389f1638f0a08107108495d4088, 0x7ccf8c4208331240a0704a31400018be82520a5d718a0000c5ed04809237c431897d020a091257d8eb490926250531efc0e7985d437c102f0204c5bd72f6001d96cd7f89214b3f52f000018989824eb1d383482062dd96cd, 0x1baf5de19042f6000164092c800018bda090124410df312fa2091058125906f800062f682404910437cc4c127d0218bda2f45a215f2be67c662893bac750204c59642c4f5c259047765900003117af682484824262917a2d, 0x5e0d76502c05db08923abd9a20760848d9649ca63cc774924c5bf82ea000188dfc420a5f4087d84f68243ecd96494bd92724c4a0a63df81cf30ba84a24a000188dfc420a5f4087d84f69d6ba80608bd1688110af99e918b, 0x45a20480be678662c823d724a000188dfc420a5f4087d844941a3ad7500c116881202f99e198b208f5c1a0000624946fe21052fa043ec27b41209397579c4a0a61017bf039e63c30940d1d39782c262ddabed3a00d000031, 0x45e8b5f2be67c67c492bee3a6745dabef7f8635e7bb10dc0d0004007dc91c9280006237f108297d021ded048069049f792524e5d5e73c1250530809d47bef31e18be3dcfd41a00006237f10829069049f4087d84eb5d4030, 0x106211f322d7d04a5e28dd7f2fe0e71210000c5d56c12be2f490bda092ed0c4be845e8b5f30847bcfb06f8dd24a4940003131249df440e7888b5f190209449400245090ed06f800062f68240dfc4221c14be82c80d017be7, 0xc5ed0342424976095f17a125f3883108f991722d784f95f43e42c6584ba3b2751046001ce298135252c97db025e8bccd8620c000253225d0000313d87c20840909a584006be2e8494000317b5b04afbb47542f490925, 0x244ea0943c2296f4cbe1610000c760e2105212027c0c09e0001a1cc2420001a1ea1060001a15e06c00018bda069b04af9210922f492883312205f43a824ef39e092829900def3df81cf3037c1206c5e01a000d71aec1b036, 0x680b0b20482c302c152cb819020148e2296f08b1bb2d9a92dfb82a0006c8bd3d27ae92d8dbee2c6000b202a058f4dec97a2e8389d98e2000ec9d46cd1c4f09e69d3494f7093bced165f1f094b1c40001a1640900b201886, 0x2bc1c0bc3d205273310bec1041c0000342bc5e1e91780000d0189cc7f2fe94b1780000d0189ea822c74f8070d92eb438000760f08161742e80001882e2e80001a1eb2c6000713aa06c584003c175e13c3602a09a38800031, 0x521c0bd40d68c5ecbe0000680c4bdbce2bc591e91cc7d8fe9fc04d490ed5e60e12f600018835d949181782c05db08923abd9a205e96c1091b2df61897f4f04ea3dd7d07adf53467f092070bcc2f600018c0c2f40001a031, 0x6852cc70000da20c1a98a2c85d1ef84d203887608290e05e894346794635649010000c60518d0000c41a18a3d4fb0c618a0000d3621cd3180001a0312bc591e91eb398fb0c50000da20c1a961054134b1e21d8413cba3df, 0x596401e51281ba00018c0b2000008097c2f4f2c948de000404be06d246400b29ce1ba379fb8dd0000d3489ce0003884286d2f80003683506c20de91212f84042784d8060a9ec95f31c2f4ba6c581a64480800062fe4c8800, 0x20c7c438bad2000008097c06a374e81005965e9e69291ba000368dd2e85941a84f09b00cc4b4639c5e8c69cf490740000317f073c000317f47380018e1bc48cb280076af4c269230000d0e68de0000d43684f09b00c6e8de, 0x3e301dd6bdc592535e69060000c41a14b05e590f5bec8227358e1f176b01dee071592419e69070000d0189eb20d044830003e241dd69060000d01894b05e21c804037a6735f63f9104a54afbf81084000003406221cf5c11, 0x784f7df295e7a4731f604dc43b0814c0d7f4fe54b0dd0000d4369011baf94389632ca626019ce2f4d18c69cf4901b400071782628388000620d08016420e7ac94c1120db08388710000d01882f2f0f95e09eb20d0460931b, 0x7ed001d431b364f5c7180005e1c5f29290000c5f61070001b4178df0e25d1efbe50e0485da1010001b41783624af94389000001b765e21d83b084384f052374153ab76a4186f6cd7ca20490bd21ba0001a0310900a8a5924, 0x206f089314b75aea1dd96224c00018834312136093ec7fd04203b467bf038e6ac9d88ff04283724fb31fabbf316a58f7bd029a0035d6bc06e0dc0006dd8257c5e84d7bc59042125768f646f98e39e5d20699152a92d4a0e3, 0x10262424bdf7cad19ffbdb0662088397a243b0de90330000c60917a00057dda12120e1bc199640660001a0330660035c6bb0660cc0018a45cf8cbc000d842f44315f29a00018834312136093ec29ac70379ed2beeb043104, 0xe2590ba3df09a1c3608700001b48010132241c9484f090135ef15f7686344224b52c73e0029563afd8948000da5f07190731a4946f98d0001b76095f17a124be3e52c81c493189066f748104a31a0003692729aeb4bc3a8, 0x45af8d249cf316f5dd882e0950041700005c1bc3762105c000af82605c0c0823ac74e58017000062918c880005900cb20000da4003818e249035ef9290001c0c49010001c0a69000000bc8010120e644948837a4749ee24b, 0x63040f58003a0401d69ea000744380813a6000e81007507440006d0e05d49397cd16f38c512839a7400006d7be6cb6590739a000369000e0404ba129247b34b23df7bc5d4c8e2109eeb4171b2000205efbea06bb2f6522f, 0x2beec439048812411e6bc22ee52ddd94b0001b483884091b2df28713125e8be14d1ba0cc8107224eea040bd73d662cf70000da210928df10800036ec12be2f42497c7ca638389651bc62419bd320412837c0e3d621042000, 0x314eacbe3e324e8b9d68bd10c57c430002027c4e71cf4907c8001770e0d18f88002ee1c0e89903e0000e99012001c0369ea3a2590e696320e5eb658df1bc632071787f85f0f70372041b8a58882ee0001a14b2960008186e, 0x776410f68003e07c4368703a25ddf69eb246924240820d8374911f22c66c8ea000200404383dd2e9b3440ec110e13c6e8bd7a441ce71d4364f95a324939e6c8001010da1c024086802f748282a80e410f6bbe17a000ba18e, 0xd7dae01582b0001b43810109e120928df76841ce73de49ad1a00bdd7fef6c190320000d019032001ae35d83206400122a4600188522a45001b046e9d43e47b5228002027a8368703a25dcf84017ba1b8b115f11041481922, 0x4003803210c4a492bcc24eea04083310ef49da8c2187890a60002001c080886298eb4bc1257c6f6d17b467d4494001002021c04314c750205d69780568b5f53467fe410163d37ca384e7bd4242494000340560ac006b5, 0x1ad75f6b805a0b4001ea45eedc001017baec8003ac3e4ebc003a97580001934774ef31d48000e00cdd38003e0495a3800496b2da28003a6ed1e906c59600125a4c594000f812349800083a4b0001b424a4a000918a6247, 0xc48ee4000711c8534001f07763900006d3a6405dc04b1c83946f9ce0e2000ba07129aee093ba8102624c73ab066408c50e41ca739f78de1081c825bd536212c0006d2e8639d5849d16f39dc0003d47441682d0000d01682d, 0x31af19e3bc80001b4243c70001c0933c60005dce8870244488001ea3e2f15e2800063b1de28002025e9e2000780f0c003bd77eb2cb29217caf000006dd96efc001d30da37dde800d7e91d6534575eec9db82d2f8534610c3, 0x10a214001012001c3109020640cdec000786f11eb8003e074deb3d50007c1e9bd1000f0de7bd00007c4f5bcf000f0de53cb00041c6ebbf788ec9e2bc8792f28001d30da404800701be374be0840661c8813c9000edd25122, 0x7881c88198f7c8000f51d131e63c003b97a1afd23e207a2f5437a527c4f83110c07c6001e58dd77ef5de81217b85f1f03d87c2f88003ac296f840006d29652c001d13d4221f0000758f69ee0003e412890bd810af680006d, 0x7e4001d63f07e2000381000da405dc12775a408ba18a45e121ee95f094fc0001d3768fb8001d37a4fb0003ac06efac0006d06e0dc003ac094fa4000dd7a0f81f31047cefa0001d33e0f65f3800758f91f30002bef80361d4, 0x7d2fd9fbbf91826c5d9bb900074dea3f9000740801b37ee0006ebcb7d6f5df63ee7aaf24393f17e8ecc709b17eafd8001d3774fd4001d13626c4003ac7e6fd0001ea3e2404e9a2f7e4f75e91f2242fcc001011065e8f5ec3, 0xfa9d7bb276e0b4be14d216fef123fd0005dc863fb000919df3ea0001c0801010642189492579849dd697877c8b5f510b219891df00004a42c85800d73aec738e7001aff10247494ee5debcb7c6379299747cb88df4121, 0xd0fa21d340b001a0f42685749028000e77fb01604409000f41ebc0681000355ad880c003113fe2165f20040276efedd900280820d6dbc480a000f89013e05ee020003a67c1de4020001b745c000001c1923fe00009592324, 0x81f7a9bfb7e820d8e08e36824e3327c0f000d8dc6e36824001c9391c9f0440040fbd98bb14b64690e471b410000da5b540c81ae4a0762e6f0dfb25c0f000dfdbce4b81c0020662ac74dfdbcb91c970340038d7198ea06000, 0x740881a04604400695d2608c0069703c0740001803a08f49e950300034b82304600338e72ce6e7a0a8001baf5ddbbc8793050003bd77f04208be5242fd9fcc130007a8e882b822000f522e8200031040ac2f02dd2e86, 0x3dc0035c20c4180035c6bb3ba774006b841e83c006b8d746f0de000702e0b2768300183b6001cc457a5ace11c1f9cc006ae6bb84400622c1b84711b9f6b38381100003588b56b5903800355eac0340000b82203808f4b817, 0xda4003815f17a12043164d1221c6ebb580e41f669042c6221ef84e09813000034062138270000da1c0248337be5f0c5689000b14f92c977eef7422cb2ca485f2e85000e79e23cf3dcc46dde8400041d8db1d3dc0d890bd2, 0x316099fc18b0007c4e7e8e000404e768d0007c1dabb50007a8f61ec0007c5ffe8c0007c5ede8a000e074283280ed1de60a77b1a24001f009901c0006d0e0400af84810c131a31287fef6dd6ba8056221d89041c2f4c26000, 0xd137af27382d0a0ca03e8ad18d1de60a83d8f63608871baed43712220fa374718b5aea12b73f86201e73b362c52e12ece3e732dcf31e8f000e5dcee61bb2000128790f200080dd97f0000381d131662c0008152aa5b673b4, 0xcaa0001a1542a80035f1542a80035aeb82a654c006bc558ab0006bc55eabc0001137877741e8fd21a3c0039ed0a0ca03e8c68ef31ec3a71681b86ebb57dfa38c5a848dda40001008dd1b8001017defbc00011378775cf415, 0xd0a7e90001af8a794f001ad75c14e29c0001a1c33860020a8b21679db2b800d6e2cc59800d6e2c859000d6e2304600073c0ca03e8c68ef31ec3a71681b86ebb57dfa38c5a848dd958001532a9954aa000cad9572bb81, 0x398000f815e2bc0001a15e398f58af0003a6eab628003e4ef46ebbf022061079bc2a90542515fcae209e20727d894a32434387adb62000d21a4694eb60001b4b3167c41a44006be2ce59c006b5d78598b300029da4310690]
private def sub_c_0_1 : List Nat := [0xa44730006bd65ccb8006bd662cc4001f256a0f9df8dd77b938afbe00f4750413c4206fdc3914b7d892129578d8800080d78af0000bb87a0f40000881841e6f0aa415cacb14f90dd119b11ec17cd8a57b2ba538c90d0e1eb6, 0x226f0e63b2d1eedf4517c7b07b5e7bed3a89336095f108a545a68d5091b8540a7c9c730001f17dafb4001ea45ba3c0001103083cde1dd02e83341e8f55eab0e66c406501f46347798f61d38a70dc21de21225aefe198b2e, 0x116003636830940cb46347799958373a77de375dae8e4dc9b7276c7001a0dcf3b2d1eedf4517c7b07b5e7bed3a8930af88452a2d346a84d891b936a6ec9db18003b2d1fa29db97c7b07b4ea15fd822a053e4ed8800341b9e, 0x61219ca023a48be9664b746994ec8d9200133b31ae3b20006ba4ce99c006bd652ca4006ba4b696c006b5d7a5f4be800d71ae8e51ca001aeb5e2434860001a2234460001a1582b00035f1582b00001a1fa3f40035b88b, 0x6ab1338e7273f9c80002567ecfc000184b690ce5011a34ca7646cf001ae75d0d81b00000c00d4b6051398114ceca598b39afdb38006bd672ce4006ba4e69cc0006d0e0061219ca023b271000dc1c59d2d97ea34ca7646c9, 0xe4eb8988887742ecb05541100035b84108200111a242e85f08610bc485900041524c88ce69260001b4800702025900c0d839490e4ac15a539c961bdf31c628b197c20e5e8859021ba2106f072a58f59fe12652755493000, 0x218ee01804b7e042c8108c7774b0bdc502c42f2aa84b00040436870200ee093ba81025d1d6a2e31ceac2495f108ed0839ce7bc395a31b379af6c2517b0001c080eab1038831210b2f8ea8c522f1174b5eec502f621c3617a, 0xd21b2425e76ceae80258000da1c3670181b072b486202ce90e4a80dd9eef840ec973f9d19fba024c12c258000da1c08004b75a5d493928d16f38258000da4003810173f9d1d033fc1aefb1041568c640b2529ce410561888, 0x8605d400011030ca5989502ce000a8517a76590de5712a00035d6bc468590000bc18e40893571a304a0a8000d75af11b92800054cee9bc9b4498006b8d7676c81000d71ae8dc0c7001ad75c1501780035ceba18e220001d1, 0x687e4dc000d81835ace0f73d9cf636207fc0880e611399a0c0681182bb1cafc077c0f1cea08b3e4efc6ee57104f10391227d8411291747707ea2595838688e1ac64ceda44258882ce5d6bc91932000012919232000801d0, 0x7eef612517c801b15db9b81047e5e23cf5f1a2481ab5798890001cdc9c1e8fc800203500e6800d81835ace0f73d9cf636207fc0880e611399a0cc86217eef612508c2f900362bb737020a26bc479ebe081bcc56ba14c8000, 0x7f15b8889800f2c417ea34ced2b9b10cdc535b5a6a37001ae75d0cd19a000e01e02ab3751a000d6bae0aa955001ae35d9e03c00035c6ba380700006b5d7a600c0000d73af488911001ae75d0280500003808645e00363621, 0x2bef80411d47881c89110478c5d0fd1f907e17b44990001881ff359d8183707b9ece60880e611398641126830280460a83280fa2b4622f68e29f479ec0dc175e65ebc9cf11f7ba7498b2d4b028d8221c6e922d1cb5d4226e, 0xa888dc006b8432864006b714c2980006d07a0f4006b707a0f40003f0bda25120003f2e18e663372ee77309f90018e31ab5a3f2001b135ac6e730006c0c1ad6707b9ece6073088227fd880e66c63208911b9f2094efc6ebbd, 0xc980f4533ae37a551061dd41f5e1dda34662cb8ac3cea82cdd1200004acdd9b80020354de70003e13dddd8000686f4de8002e9041dc103cec0440c1cd222cc6679412332babca194868ddd559c632eb800101a8aea8001f1, 0x1ad75e16e2dc0035b85c0b8000808be17c0036060d6b383e0a99070f9d8116206927300e611bb38f9cc9f973d9cdff01402205c0c1ed58a7c8253bf1baef4afbe0104f1188872296489f6248208f19292812e8378fd224, 0xc1a641c3e7682ad670781cc2208b103493f2e7b39bfe022891e7bed3a89305f6c12bfb1471a496262a02684a07c29d6b64c0b96f4b7ab975c602ebbd666e89000101ba0f58001f0a24eb80006d2dc5be0a96f001af8b796f, 0xaa6530000882506f24b5530002f0639029b7514000882506f24d544001ae35d9e63cc00080de5a80002180eb1895727b800d73ae8620c4001ae75d8eb1d60035cebd21b0c000034444ff0006b714a294001ea2f0f78006c0, 0x370ff0a630ca8060c8ab379bb504de21995c530006b9d7a4548a800d6baf4c1983000060a6541bb47a0a6000d71aecf41e8000f1165bef5100c9a3bccd15a3f1901401a0440b91966f08a7bd4029879ab2bcea8855552d45, 0x3ba6f26f5e50000500681102e062a01839bb514de2674cd4beb11685c1426a00003a742684800d76b8170000d6baf0b4168001ae9332660001b5505d000188019347798e9f6088b788b2d2622f7de0a34568f0280460a818, 0xc7ce6730e323f2e7b39bfe01a0440b8184480ca03e8c68ef785a0a70dc174f6bccc98f11f7ba707a93165a88d8221c6e8a5245a3983ad74f2fe088980662cb8a63e5ba1501865a22dea96f2e72b5e530000eb20525b39000, 0x58a6c74884bd6ceccb38464907e5120003e35f4fc800d81834c83876b383dcf673299885fbbd84945f2006c576e209d93c479ec4481be07980f82e8a80deb16de94c001b0011620320d2706b59c1f055c3e7639807308dd9, 0x1641c8f91227d8949409048c85d1dc1bc1104a1339fa8965621ae912cf462bc980233076a000004583406e200230540c6217eef612508c2f900362bb7370ff32b88276512c83bc479e550de20f2bc40e282537c0f31fac34, 0xf1165bef52c0460a8188dce05c14602b07961d98034a735fc6905e1411fc000d76bc178000d6a694d2800068794f280037884a376890007a909212000128f915f77e3744157d0007b406e200230540c06e2bf01df008b, 0xd80ff9ace0fc1a641c3e76298891cf6730440531001182a7b6a03c47de93165a9649aa22bec07d148bda3bde169a3de63a705021c6e922d1cb5f44bf81109b936c602b0862234ae300456a7828000406a7d4f0007c223446, 0xe0cb596800ceca204601182a2209426e4da806259fd7cb4de5da010001b561cbb000ecb4788c6b2ffb601584034f3481fd86af946129f9768040006d53ea7c001ea3fa7f4004497f01de9e0002ee1dc3b8003e34f1fc000, 0xc1a2d0116c111893124a9582a732ec81cc238f9cce616a39031939ece603408a018c91b8613816e393318b2d412fe29e1fd1d6161f2c298b0a7c88ab2a8080400101b955000006d564ac8001f1bad4f0001ea41282400177, 0x7e6ec9e4e8d510804aa1dd3797961d2348dc5bcb6183704dc6dee31558cb504d40a38cb8b257e05000080dd3a800035aebc2d85b0006766b383de7acbd18753628e37da2f9f9bc9d1aa23603fe44857c253b2d1f8816b108, 0xced9d30739f29800306e0e73ee7b3a8b100005006e200230540bec0038ff9ace0d04583dcf611ce6641cab876939d8e65d9c7ce67196616a3900a6224051a31e7bed3a8931658be4f3b04afec51c6a5524b1309a2c4250b4, 0xa8167994b39205472a00003e3552a00003d4744b0160001af15dabb001af1532a60001b518bf20000d1112220019c73a222444000f8bf276c000590b3402cfc001d33e0ed900800d5622cafec511af60e60000e0cfcc8000, 0x3d4564ac80084442ea0967b94002aa121116212aa0004a4a06325540005500a0113787751a01841e037104157dcfb1eaacb78e22c83bc479ef25412db0e4ed8dc2228c90edfbc507e45bc81d297c0f31fa84654caed57960, 0x6a00080c15386738839c5cea88cba02625248c130000e01b413415386f7da31cf05eb0dfe3e504c0033a67650a0bc0002f06a62765849d9449360ec210e8fdd5826ceb9db66bfa510205e90260004051f1c57ba714001d1, 0xd724e09c000201aaf602548ca624001f07564e80001103083cde1dd2a8e833ab9f321aac06e2082a2cea055420fa3426a587ce20c362d661e5f0afcd7acaf63486911a6236e515904d076ca5a206a42d57cbd2480035c93a, 0x388001d067573e6435580dc400460a817030551061bc41e4936088709e3749d3b51162c8913ec20fa37470e1316624b1a583651921a1f21a9a4348e8a79972a08a122b209a4391106a4e0e1aaf559274920003e3744e1800, 0x88113cc016a3876697c9c40000340881838cabcb523f83a7a01ad9c97a59ddf1c60000340881855e5aa0e83592aef8b3dcb47e0035aebc2d45a8001c5857075df180b90718000f0223668e2800d73aec780f0000718e2674, 0x47e56161d44868710001802d454e8fac30000440c4403005a8d2d9aa08bc11f8000dab10eb000068758e3000274533073a0ceaed46a0dd20e21c911633647cb4668a82ac434704f73e64310011896564e20267ca71b48dd0, 0xd2259cb3800022d1a0ae9038ceaeac16f2b042d61c177ba003484d838cf11e7c0675600088ac468c00078088abeb10000b1d5637746a5882a533073a0cea41c4392262058dda93a09e490c8620022350e2690370719f29d6, 0x2f85d1f2bc777aa7e5d98d20eb5987a4cb2842e1091106ab10e28d455f2f4e2000162533071247419d4c86ab01b88008c1503021c278dd274ed491107d1ba3870963620960d91f2798712323464cef7625c212b2efa1ad79, 0x4cf0d6b3aa12debc2d13a70006e0be690d560452604d38cf9c360842f7a352c3dd1a90a0440f022335eebac32165be0c3dd0000c9d3ba7000e833a99082a56511be578eef65d98d20eb5987a3f7be00008c1503112dfe223, 0x162533071247419d4c862082a59d251c4d206e0be3df74ef748384d61e488b38000230540c5544a4a04441284cf0d4b7ac3a3f05d9890baf2f740024a3886e0be3a77b1a435581182a061ee907788f3eaa252503018f6928, 0xb14f7c0039f320711d3b4b70b4a2f683d6b7895ee800c55939b0b5bbd4e0f27b847138d9d38001501e8b39c40007c6a8167001880589cc82a533073a0ceacfcc81242cefb1eaacb32241de21c47926e0920000da644c8800, 0x802f7c003a0ceae7cc86ab023055f73ec7aab2de388732241de23cf50437839406792fddec1b8444f1481bcc7eaa85f01603621bdd98377ba774de3df74efe9a5bdd000e9ed2ded70a0f5ade257f40005407a7bef7c001f1, 0x790b6c82bc92105ec83e8d498c3d4b258acd35eb2a13d21a446a5ca2b209a445a22220fa00962000f7dd93b72f8f25ec1070dcc3e00c010007c6f1c010007a909a130001c03690520a000f51ef3de000f51d12c458800101, 0x1ad4ce99d001aed80300001ae75d8ff1fe000f8dd4aa000290d9c3d150000017022cb80c33141e83157aaca4521c00213b340fe1580020379109800022061079bc3ba5520aba0ceacfdcf990752f69efbb276e588f797c, 0x678842638114f542a80000e04048003210c4a492bcc066374e712775020443bd252cd652c465aa0003460113ba5520a94cc1ce833ab3f73e6400a00d031502a859c2b23fd802e00d37946a41f33a6b28441f001ad4d61ac, 0x275a3870e8d4b1055d067562062f60811378774c80140310ac88b310f321e0faa65769cab2d5459d6b40a000662b8121d61aa80034668a3d8e7f558d499884aa85eaacd8a1b72cec52e253956d4e40003803210c4a492bcc, 0x2c6c40709b27b5a2b463ccd1e1b8728142de75af2be51a8098dc02f8a0efaa0b311a684e588a20280035cebd23c34c0041505e2c869c2205e0000682829983858eabc40730923dd2c5885da8dd20e21c91163364f6b4606e, 0xd5d7e00d31c000406c7a72000406c59620004787591e0010c06255b23c000f81d3202c718dbd92f41b013000022061079dd2a9880140b1299838923dd399055d067567e6435580d2c58876088709e3749d3b524441f46e8e, 0x3e4b2550bbf1ba949409211045f1f2bc47b03791194b80cf441bcd7209a4025c5083e4459887a90f505d390b6972f0258007b0641d011eaea5888583f15228ad1a7270234d8e49577ca9a0f8003a12d5df0006c18b1b635c, 0x696e16f6b616b78d8c780020012c25800d5695046eac6b1ab9b626013918c2580002857e03be03a812def9ed20663c0a00002857e039d404cf1df001103083cde1dd2a9880140b1299838923dd399055d067567e6435580d, 0xc98d6dad3856918e8c780082ae833a98f764edcbe3d83daf3f47e8a3a9b0426bed498924c695f73e641fd4017f4001d0675023054c007a74ed2dfd41fd22fe8001f0a0707c003b2d1fa29db97c7b07b4ea15fd822a362395, 0x80fa302e84bc56d6dad62c153931c2b48c7507c003a772ad2dc2ded6c2d6f1b3a700021dd4bda3e457c9086c792f11f68007419d755c157beecb47bb7d145f1ec1ed79efb4ea24c52a57c4218dd1ab6c2598f7f41702f62b, 0x638d81b0a6ec532d5c4a7960f5b417800c698e5cc39c90f8e9c2389cc12d40036e6b58f2438000e05dd9a9d60019d408c154270ac1f96f3acf94dc222a7c42c17b4686b24f4882f00018310ec11baed483e8dd1c7c8c585c, 0x752f202687a7b47c964aa1788f3cf73e077a48481c067cafde082232cec71c103fb4605000101aa2c70003ed245055d067567ee7cc8621d8213c6e93a76a41f46e8e3e462cb1b104b038603e8ad18f30f606e05e1e4eb5ea, 0xc21b03073a0ceb891a5cb56b6d86f568374e29b15eae753aaf1002f09afe9e23cf3dcb2550aab5cf67c920003e2b5d6c9eb05e00357eae050003104150502c4a660ed56e80c867573e730923dd02863df692274f07c17a4a, 0xbd5a0dd38a6c56ea4eb39f320491f38df7beeca009052be49000622035abb606abc407c964aa1556fb46fbee596751e21ee5cf67c6f8003a61b4f81013e237f65e22c49aac17bd31bcf944197a3d6b606f8000298880d415, 0x2001c080ba875bb04438dd0600a88390c2c60b88600002988b1234bd8183b083a0ceb0565ab61bd5a0dadba7035ad1d48a6c560a3599240c0f9c6fbdf764179dbbd810a21400415029843116c0c1ce833ae246972d5adb61, 0xc45891a5ec0c1d841d067582b2d5b0dead06e9ceb35b67e64355e2010b8876088709e3749d3b524441f46e8e3160bcb1b104a8384d93e03e423425e8cc561b81e85c14b0aed25d72dfa44864d8830350428003a043086000, 0x24441f46e8e3160bcb1b104a8384d93e03e423425e8cc561b97ba13baee0c86124b484a0b517a8c90d1f28d4d2088a110d40001b55997a00048817811d23740923e52a85a91159a8965bdd5c181a8490001d3a0449000014, 0x7beeca00bd8d1ba38c5e8f3ba12cb3e2b2b288d7b3e589d2ef481d847e05000624c4041de23c950494de2c641be9b3158df000135e786f7c0410ba4104464322f1240007a90a90c00075b3aeab0230571088709e3749d3b5, 0x2b200333e6970a49000665ccd99dca0df00005f4ce9fd39a786a000d2408c4280002305710014c4988b0834bd57b03073a03219d5cfb3f74f2d5b0b5bbd475b418851a8928463a9248f9de8be41beb2c4186c61efb4be084, 0xbeb8cdcee326d8271302224440008046c444001c6b8fc378235035abeb8cdaeb9dc648540041520fa374724c59676092669ceb9d93c959cd07ac002784fb9a0ec000d6e2bc57800d80d2f04df9bf9831bf98f000e11c5e67, 0x150d27033a7000fb5efb1d7069c17d56e67e003146aed617a7592d9000fb5efb1d6b2b6d2c56856600165a8874063dcaa15c18d251135a6c57a31423f4f09f6b705c4440008046d4fa00136a70c0a9e0003837038151f800, 0x67f8cdf6bdf63aec9d4be415e92808ba76eb8c5b6209bd2e0b03349c097c97b3ddb7a5a81f43a9bc6a9d3800d7c6a8d5000976a8d5c3e5a64871ee8000688710e0000daae15c0000daa8d5180015f89d3ed6e6d8172f4e04, 0x7b042346e8e3d662d8ea88444acf56ad96c58a59fba71104a1fd26ec0cf59a4af6c088880001182b6f4b7ab875d324c01177acf580017722e45c005f8bd3845fd000ced9d5d03e7597055878830d821346bd1316a21b1629, 0x930f58006b83ec7d8006b925e4bc006b9d7a428850001868c0da49367e0035c6ba3686d0006bad788c118000752f9df23d10282174b8dfcd22bd254152499db3aba031e565ca8181a9ad008acb1061b187bed2f8210bdbdf, 0x8d8000c3cd94b7b2236000031a492d96418e3100b92f046074850e7d7e7d9eb4985390057041fab261e15800d6baf4c3987000538da1d59b307c006b8d76754ea8004b6592c959e652bc2acc01001af14e29c000ab0979f6, 0xab259994b31b8b1b4006b5d785c8b90009ad55a15c6c001ad75e97f8560034902303a060850e7d7e31063964aa70ae361e85c0bc2ab98066335cb3401a34abe008008560634925b2c831c1181d21439f5fd5965345e36166, 0x24c4a0441d59265996926696b324d14308e1408006b5344688004dcaba61a64800d6baf4c318600031c814dc96a0035dad25a40000c692d7f004850e7aacca6361668db65636800d25a4f4a81d03042b5faa655e5c921cd9, 0xc50be1c0baeb70695814e0a060000a085d2e37e0aab82de0440c267250220de124cec2c9f3e752b3a49b12a5c539ca81baeb5a695814e0a06000088184ce220de0175e017eb3c6d8507568149e26940c000e7d2431c810bc, 0x604c08001f0a2b454001d134e69c004150282174b924bf8ea5f3be4444f11e786e20ef25db3f7206fd4d8bb3494f1564ec5cecff1e88de2e99d5899eecd2e80c7b951be0440c1bc1104a133b3fa6e5bd1f2c55717e304503, 0x22c08b53ae3553d21d0a507d809810003a73d27a000a06ea5f3be4444f11e786e20ef25db3f7206fd4d8bb3494f1564c150282174b924ceb9d9899eecd2e80c7b951be0440c5bd2de8f962ab89bd7e3041a534ee3e8adb8, 0x82a2c9fb96aaa2558d558ac52d6af403d8510ec69551000be82fc5cb140001a1562ac0035f1562ac0027a43a0bf544005030282174be691bf054925fc692f9d11107788f25db6c52439d73b3137a29ddd4be415ee80c7959, 0x752f9df2222788f3c37107792ed9fb9037ea6c5d9c150282174b924cedb145924a78a485fe3b7ceac4c6fe697a29dc6f0af74063cac8110317f1a4d0360477578551a6e5bd1f2c5bf18202eb8f877454d2b02000044ee8f0, 0x2e460161c1fb95546a8800d8ba499fc64b1f59e8c0e70a970748c30856c9e395ca00074e3947200009593b270015c69d8c7b82000bb875b1e002e082cb1600008818877454d2d8a0002c9fe38d71e8570d9b811712e81800, 0x1bc5d33ab131bf9a53bba031e5646a01785034a81e0c693544942674d8cfeb3e021ce756812f893d8a09a5510002174be691bf0549260c692fdf3ae76d8a2c8089dd1e10a0690185e0f9d89bd115e566c516f35562e1d243, 0x44441de23c976db15d4be482a05042e972499a73b67574063cac8181a9544540a60bf80b14ea06b554400011030bc0ee8f0604ea5f3be4444f11e786e20ef25db3f7206fd4d8bb382a05042e972499db628b2242ff1dbbd1, 0x2a8830de20f4290eb13956354db230cdebea2291f440b77ad95788a000e80c7b95d40d25ad60cc538cdc6a15a06e5dcea14c659e6fce276d0d573c58b0007a90a2140002a0535f8bd3809aeea0c64d69cee33b14001813e7, 0x2e220945029268c0b34d688000200e920460740c10a1cfafe365562ccca6369e85e146957aa6b3d004005f964a9f52bd57aca444691751a40003817764ac94001ea3f87f0003757058c6f4b6c47c003193b70230540b818, 0x10ba5c92676d8a2c9fbbfccd39d5d018f2b2e546f8181a98a719b9dc6422a81e0c47d89c9a36cbea228003b67ea58362811bf389cfe36c896150690888810bcba92e26927c9a00020074217c2f001a488140102231c5e126, 0xd240450aa3fc197e53e8d264a95ceac6da76540aa210d233992b8003a739a730000688410800022260217c3a22e55a30c6d000406a5c610007a90520a0001c19632c0000959632c0017cf18b54268001db3f5362ece0a814, 0x626f243717476c485e2bf7d8ab24818b27ea6c5d9b02aa362ac588a6b4d8af45f2be98c93613473acb1052576b3826fcb656d31b73d399114003045f86f51b40062876f0540a085d2e49334e76ceae80c795972a37c0c0d4, 0x355115110584ae000e9d0c444000e89a1342000d8c102bee08865f8bd2fe9aeeadc5023c9a44c883a40d40003a26a09a0000282174b8dfcd22bdd4a4a82a4933b67574063cacb95030351f3bd17c888883bc479e7b86f277, 0x5584e2680ce000742684d00001b51da3b0000d108a11000d89b65f5604001f0104206391fb97482a57c593a03517e713b59d5ab65fd362342be52bdb82daae1115bb5bc6a00006d2da5b4006be2da5b40001182a4a0b543b, 0xcd2c1cf76752b2e546fe9202233a8616d3556e09416a876338003eca8b4ecc05039ba9ae860003a743a8180075222826bcf0def808224a78840de6ac97ee52c0a085d2e37f34974438c1cf710715ee540881747633adc427, 0x7d8a05f010449440de6ac9350857063492e857c59011bf389cfeb256058c96cb9dd5b8cdaa35a6597a1088ce1e0be617975bf05050a80075222826bcf0def808224a78840de6ac982a41c0a085d2e4933b3e47d8a04af8b2, 0x208929e210379ab260a9070282174b924cecf91f6281cd2c1cf70df15f9d5d018f2b2e575a1a842a8fdc1628bf17a5ae9a800005042e97cd237e0a9240303533ae762b2e80c7eb472a2bc4504d788f3cf706f60eea5f2107, 0x23054639023fe49a8fd8a0000d0ff9ff0000440c4cfa960d6a8800a1d34d532bca656cc8154b0001b55e2bc000d91c6e3aa1c0015c3dd54640ad9d0c00186f3c37a6680003821542a00012b3442a001d488a09af3c37be0, 0x77057c5930777a7b857e7574063cacb95d240440c362c538cd0ab976eb8c5b61a1bd37c92bb34a195448cd8ab174c8b6a3b57888ad9ae00b0b7a12dbf2831b56f0001d63126ddb30005901e456b1762c001533790dec5800, 0xceae80c795972bad16f632c50b65ba39d7028ff56e31c677e2f4b59733825b2b69cf4b6400632c50dd1ba0000282174be691bf054921a8bf8d25d488a09af3c37be0208929e210379ab24ba21c20f9d9f23ec502391fbbf0, 0x3337a0ba1fd362ea5253cd592871fbbf020eef4f70af0237e302ac5622de2c52af2d56fe209e80734b16f00058ba16c558a0003c0eec2799e506c50003a2664cc800cf1aaaa88006cada70eade0010540a085d2e49334e76, 0x20e045ad3626597a2fa632c50d516f2f856a33adc1543785b51dcdd19c0020a81410ba5c92676ceae816cdf96c58cb348df3517f1a4b5abe8d500c0d4d45a93536a831ee5713df26b2b7aa888a09af3c37be0208f10818e4, 0x752f91f628178840dfbbc82be2c808c6e4ad1902aa222a8600e6d575f0958003bb35488a228584440020a81410ba5c921a8bf99db3aba05b37e59288a09af3c37be02085d0fee6972b89c6fb49752929e210379ab25839ee, 0x752f91f628178840c7224a79afdcaf8b260e2bf3aba031e565cae920226a2fe2d9bf389cfeb2519d8cdcee32604db0d0de94ae958de08888162dfc49686033800676ceae82fcb59bf8c9426bcf0def80821743fa41c6f415, 0x20eef5cae920226f044128a9f2b96f06047da16fce087fcdf16ce0c5bc000ba18fbf8d24d45e85b343304df999f1b4a0ade000d64fe9cd5b2000bbb203500000a085d2e37f3488a09af3c37be02085d10e41082a41c92676, 0x400e842d85a000a3941862504001003a10c6188006b2ffb025784a4c80004150282174b924cd39db3aba031e3384504d79ef1037be0206fdcaf959c522a71436cbd2c083c8a5c6637c82174438929e6ba97e0f91e4307, 0xcec567148a9c518cc4fb9d72e1e452904494f35d49072960dc6fe692e8871f23ec502fc1dc0b260eef457ba031ee5749018604db2f4ade641826fcb688dae09bae7958ac46fe349bd181047941a970b47f8d8d7e39eb389f, 0x20840dfbbcd1c8b246709f6c58cb1439d1521781fdb92daae2819a2268506ddb0e114000e9d132820020a81410ba5c92675cec56734b95c538cc4fe27c62dd44f80019c22826bcf7881bdf01037ee57e0a81410ba5c92675, 0x3e11215f8000daafd3c0005102c9d035a6c5a82fa628bd027d1fa586b223c67141000402338ce0017e5aca78adb1b82e09f0010540a085d2e4933ae762b2e83348df02205d253a911413483bc479e7b9de86f60e57df03e4, 0x2b20606a08ac43b0443bec1ba41f46e8e3d6ed4c592260a58cd91f2d19a28f6141c538cdcee3247d7f1a4b976eb8c5b65e96697ca8721216413f490118c0561fe2183ff119f29a54f0afe990ab2d162c55800d6e2ac55800, 0x72b9db3aba031e5640c0d4115887608877d837483e8dd1c7adda98b244c14b19b23e5a33451ec2838a719b9dc648fafe3496eb8c5813835102cb04c6d1562970225811e338558000282174b8df82a49334e76ceae80c7b95, 0x74063c45621d8221df60dd20fa37471eb76a62c6f92260a58cd91f2d19a28f6141c66e7719629d1ea205938342add51f631bf8c09b6349bd284855b597fd810e68a5d206d0eac602b07966c0ab00005042e97cd237e0a924, 0x275a387084f7999db3abecd1aa20c5885d2e7ae0aec1164e8008817d131b8441284cc9b8bad6fbf91810c2d267e796ac2180005dc8d2180004608c91acec468006b9d7a4608c00082a05042e972499d73b15903035334b95, 0xcece55d015931e22b10ec110e3749d3b5244fb083e8dd1c7acc5b052c6384d93e03e5a2b461ec2838a719b9dc642aefce27604db1acbfe6ab7a50c0a914a1770256d6929bafe014000375da88724441cb19b23e5a33451ec, 0x229c360847c0000a0ab10ba5e0adf9c06504c7e75cece80a0800cd59a1cab85ccc63c000141562174b8df115055c2348c299d9cf94100022b110b1c1ad65c360f15600355b4a1140020a8180282174b8d41be49334e75, 0x115055acabfcd4e11a4676c097a3010a96b7885fbe2a494ea4410a83a8f11f010357e0000a08ad5af1c55885d2e37dca41570b9d51f3fa71ce3f0f349c082a710bd8494ea44117c3a841de21ee78ac197c2c9580ad6dc2bf, 0x7282a710bd8494ea44117c3a841de21ee78ac197c2c9580ad6dc32000005055885d2e37c0c0d411505735384c299db05b86718e4f052dec68e633cb54cf0da5cd5f5ceed95870006bcd6f505f25bc001e38141562174b8df, 0x1560619a0871baed5f668dd1c62d37288771101218d83948c0da6bf92aee000031aed100001008deee0003c70282adca01102e929d4882150751e21ee7c8c18913c80c0ec99a2c9580b4adc5be558cd000031bb0cd0003c7, 0x7700020ae75cece2dad6296400003c81472989c55885d2e37c4541557ec39c2e75cece191f38b6057e1c738fc18d2592de86b58cefab9d6dad973db566418b59a3b81ba4e9da8a1d1cf8070abf00005045386bf1054593a0, 0x28e53138ab10ba5c6f88a82aafddc5e8c04c80c7b856b6e118762ac699d1acbfe734e1b0560471ce4f3d355880cd15f8006681e99a000c423749d3b514fa39f00e18800000a0ab10ba5c6f8181a90575032031ee15a430e, 0x5f36e157aacb7c3f033c31882514338003a135220800d73aec7e0fc000e81cf614770001833a9728be19a1037ee7b564ac056b6e19a0005f0c19d4a4a728f803786e7cef61e4bf578a5d9602b5b70cd0001d12ec5d800141, 0x788c18f7107caee50088677c01bc373e77a2fddec3137929ddfabc53625d9603b31a43c0bac2f28419c00014156e5008817b70ab0945be1a4b4869000028ea4ea24a78e209e23063dce500881703040dfb8723da48964ac0, 0x752208ea1077887b99a6046b2c39c2e75cec8f9dc38b6b4c0b19df573adb5b2945c5a514000141562174b8df82ae173aa3e71cafca0b7cc199ec33b5628a0000a0ab10ba5c6fc1570b9d51f37cc199d857ba93a8929e3882, 0xbd1808a2e2110e3749d3b5244fb083e8dd1c7acc59631c26c9f01f2161a29e627dd1e394de0884db0bf0235961ce1582917ceb9da7bb5a6052aafaa08274000f52084100000a08ac057a0a0bc772989c55885d2e37e0aa4a, 0x5055885d2ee506ebb5881a37471eb3169b93e941001adc570ae000051ca6271562174b8df2824e8a2e6a61cd209d0000282ac42e971bf055c2b49ceb8311f38f28a0015f94178e051ca6271562174b8dfd2422808c15, 0xbf0d5833867000051ca6271562174b8df11505735384ced9d1cfdf961cd6756941bd2db35714100005055885d2e37e0ae6a7099d1c367673f7e5ca62761cd66fd08a0303516f62a15cf1ca0a4a752208ea1077887b99a141, 0x3a8c1855885d2e37e0a94170b9d51f38fc199d9d00b2274f1dca0111bc9dd363e54fafcc90bc552b01164ac07f2c4c391b17eeecc690f085e5d4a10d20004e8530141562174b8df82a505c2e7547ce3f066767417e445386, 0x5045394c4edb3576ad1562174b8df82a505c2e7547cd95b6e767417e5c35f87164e9e381102e929d488215e75083bc43dcc199a62d14c19f1fb9d6a8349e895e5f25f1f2bd84387b564ac0b70ab2df5383cc19c00014, 0x6402951f38fc18c95c35f872821c6ea1824441d8289f000050450ab10ba5c6fc15282e173ab86bf19d9d00b2274e5313b6c6dbabb5686710e375da9227d841f46e8e3d662d829635106c8f968ad187b04fe2d5ee9bab6867, 0x70d7e04fba93a8929e388220ef10f7334bd6c185793a6402945938b72989c37be07c840c823ec7eef34722814d6b25601a14ae95adc2f91a40000a0ab10ba5c6fc15282e173ae767417e43388a28b7c9ad5f57178cdaa93a]
private def sub_c_0_2 : List Nat := [0x70a5173ae7670c8f8593a0bf0e3efce0c64a19ef93206b4296fab5913e929d488215e75083bc43dccd0693e77921c8829fc420fdce691185e5d4a106700005055885d2e37e0a94170b9d73b3a0bf219c45145be4d6afab59, 0x510e2dd031367f9aafc92e64a27c8c9750832e069544d225d8ac47813e000e84cd1a400036841082000088184ce6f00a0abd242280b89faf2756813316534ec4f8003e376c4f8000282ac42e971bee504501182af1c9d141, 0x1562174b9ebd1c57dec0b01be0606a3941150553ea6e13e63dc2b84c559d16f09f000051ca0672bfb15ec0b00222ac42e97d82ea5f98843d6fbb46a964fa222179283785ec83a4cd1c385ed1ed7be63445415ceb9dafe386, 0x160e10c7e6acea515d05f91a419c000d2bd78b5acb6dbeb7c9ad0d2000c3dc2362604db104e296b37c9eee04b7abd8690000282ac42e971be0606a08a82b9db3a3855bd8a8580000cefbb60ba9d8afcc4268d52c41d26014, 0xc62db3576ad69ec3b02e0bc12df84f8000282ac42e971bee5045415c4e19efc5e970cdb1ae6aeceb7e756b8561cd64338000cfb05d4ec57e62108384d2befb9ed3b231af612501472989c55885d2e37c4541513e2a05383e, 0x7be7b5e4bcf3d6135d38d225034800087752f91252cb106349ed3b21a40010ab5976e7f10a1cd2320018162d6db7cafab5a1c800358b81160000338141562174b8df030351ca08a82a63dc2b84ce82c1cfade7058d2f4b76, 0xbd77f192bbf1baa0535bc67caea45784d1bcb64ea3c42a8c1ddda222742bc006be3364e8000670282284fe7570d7e1c0e767411b704b82bf8c960a8ab10ba5dc5e6a28a391acdeb6c58a48c97c7b037dca01110eea5f204a, 0xbf8c9455885d2ee2f35145160e046f81182a391aceadc097ac14362be58a50a9192f8f60691227d8634528b615e41f46a4c09a58d4b2883647cb4568fd13180e69583cba40da1d59b02bc0062931a295e3bec2445f1ec359, 0xd2e2171160d038d6708debc70d884f800029057341590ce0000a08a7282ac42e970ce27f3ae7670c8f9c5ba0bf11b5c766a702e0b04b8fbf82bf18b56cf6e75aa633bd6d880a00013f9db3aba002822833b868db826fc382, 0x10ba5c6fe6870827c0062216383dac8ab0000520aba00cfa5c42e20c442c706822ce60704fe117038c313b9969ad3b1c35a6c58f5a8b50cc827c003a00290544f959d2e2171160dce6071a6e11c4f8c71837113e0000a668, 0x13f9db3a39f15e217106221620880e0abce78471839a1a4d35a7638c69990723506ab8f04f80082ad6dad6761c800313e316e23480009fce99d80a415031a5c6a0dfcd04916f38572d8ab1a627c62dd8578000290544f8ab, 0x2b2fe0ba8003d482cac8006d4da33d9580010571963f716d6f3b145000db87263f1c8001a8b56cc0508003506ab980a08000298c31c36e15f8fca08e46938d457800c7f99072350c7a504004156a2e6b1ee766b42bc00014, 0xba07ac839b24175f4cd8003e3719058000daaa8f58000dbb28f28002f8f63068ab73c2c40e611c44ff806e2082a06043a4a752f95f23c777aa7e5d84a7dc41f46bdf3dac3d6b296510c769e2e0ae16992199b000cb6081fd, 0x7a888005d03d682d0c0003d4748e900076eec8558b1038feb113fec1a21c41ba9788f3df206e4480f82ee853640004f8b1045889ff60d1560730897582a053106307322bda46356b79d99697c7b066cc6bc77caefd251e5, 0x76eeca0ab5bcecff1ff175717986ecb2d1c8e780681102e489f61213a441f469f209ab9926a8880fa2b46621d822d0f621844482d125b647cc32b71bc251182d78a502e0035daea47c00036a9d448000b416454a49a30537, 0xc6a514ac19b76eeca0ab5bceccb47234d7f4ff806811c966c8913ec02e48483e8dd1c7c92604d5eeb996ba4d4ddb06eae563000f452d09b5e5a00b8001638884fe20c1a0885581cc220531839915ed35a464bc6a514ac19b, 0x1baef4af6c51050112fa533a8f11f21b20dc0dc70bb37ea6c4068003e35ccd9000704eddd903280fa2b46347798ea50c2127b0ed86e8b424441e302e60ba0f5115af1680004fe0d1560505881cc238c1cce20c4408857b48, 0x13e053106221638341101c1578471839915ed21a6e352825087200dc80034000abc1a0505881cc238c1cc89fc41888110af6918d4a28e47f4ff80681182acb5ade76716560ba974336eddfe3b202ee07261191687c9f9bbf, 0x2f9a09234f04400006ec0ced9d305dfb73edfb0481700003760675cec19dd0697c1c214088000290540c09f01a2174b8d41bf9a1c2676ce8e7d6f3852498d1cd398c60db3576ad69f82dc6393cef9e5b2e09cf0d5006800, 0x70a037606ab028e133469710b8384fb5a6c02af316646a4e89cc63d90e27c003977378f05580001bb000a668d2e217070110350571c633c7419dcbb9b6b78f04f8006d9ab833800022037606ab0290573a14c73e216fce97, 0x16205dc2668cc59374bb7572e21643e20c74d240b80001bb000d0ab0cf7a80a415c497b442b76d2f8c73438472d9d8920b10000340a4156a6e8b1263110ba5f3438472d9d8920af0000340a626c60d4db9ded15600008c15, 0x730e7243e31712e28578170018cf1d3976b78bc5780001bb0355c1502e2bda7b84cec53092085d2e05c0000d0342af576c00290573469710b838a63a0ceae15cc39cc7521c5780001a06855828d8019ef50b0d5c0520a8af, 0x280340d6c00220884f8df02fa5dad885c6b8bf07067730e5f1b3897159900680002f8d006ec082a37f4b885c1c531d06757142af203977379800b8006b4d831b0ab0000376001a82a2af5706702e37f4b885c1c531d0675, 0xeb1628af000f0cf70ab000eb16489f000550c01cd10a001d62c80440030b3a404185c0e021000d9b570200006e0fd3e502e003603fec440500069201e03c000130282140980001a0440a0000420834ee98d3604400415, 0x38f474e9000d71ae8e39c700054ceea0c3788d2a490218f56ccd800d7acd8c2800d7acf0ba80001a514a6000d7ac98a280001a3908c800d6baf4c28e40000348c0d40007c6a10b4000375e589f7ae2ade80af622e7adf8b1, 0x1104a12b49a3fc85aa319b001ae10b216001ae0ff1fe0008891d14530b7352b000d78a891d000d78add110003a440863d7eab6860e00cd1e08fa4cd5d55871e901d2001aeb5e23a430002a31c03c15faaf16447d46eb02ac, 0x3d47445e0bc000548a88bcc842f0000342a2544006be2a25440032577e375debc07caea5e23cf7947f09095e7e6fb9f62530e4fdc81bf52c06c5fc3b318e0dcd91600005300c8163367480000d33666c0017530a460cd9d2, 0x437a5bddfa16204e0a014c40ef5dfe2302e216f588c82603c5a0d4232530e91607f04446f18c2a431de897c0def61f44510862483ed4486e95c3d27d0007c2452570005dc3e87d0002f2159512a4003604103fafe0a8800, 0x444ade98abf001af160ab70000350fa1f001ae10fa1f0000350b216000034ff2aa000034abaa5001ad75c1572ae000069c25440035c6ba3847080000d3c8a74006b8d76790f2000d8185b11359c30e91e58dd044f41ebb19, 0x8610ac88d9c93d2a096a7d00004c8898025ba216cade5d57b49730225a000f84836040016cadec54ba800177666b7800177656b64002c158b8a6f62c825a4b4001d3904b2000025654b1400025664b040000d57eb000023a, 0x2d5954b58000da5acb5800d7c5acb5800d56c3987800758a8587000c2f859d2aea00104e0a3cb1baef5dfbd77a00580ce2002603f60014c45859ace23c3005c108226337a5bd8854faa75512a55548590fde57f0b00e694c, 0x2ee44d9a00022244b2d333000094891120001c0e89813020008116b2a90acb451ba466034832b026cc80032a632b80ced046560000699a6540035a99a334001902a6b4cc980000d474c800000d5b8c64006bb5b8b700016b, 0xf11efbc03e4dcc003d8224ccf2c3342e85360802d362cfdd93e975ef81d8bd01903c6b2da26ccda00000d47ad98006bad788f51e80048da299f800461afcda492678003105fed81888dc3592f988d999fa6685d19b000, 0xd73ae8688d1000e15c24d8726002825a62dce3c002dc1f735a3b99a7160035cebb1f63ec001d51cf255c2800d7e6d24ab840005acc0b36678da362c022f8f1d9a3b7cb3969d940410edd97d5a22ded9a6c368000eb1b9b76, 0x3065568f3a40005acaa33c214e2eb3b9b6cd47dce00001ae6dcd800384792b3b9b000035c5b8b000361219ca708e174925b7166766b2e05b9698b723d726e2c000d8486729c2385d2496dc5b8f5c1358cd3938ee345c5800, 0xce4da28d94c653769ce010024e91d3d6176c96d219ca4e6ee2d34f078a568c35226640035aeb82b45680000d56ef140024038f2746abb8001ae75d0d51aa0035d6bc480900000d81ff585db0002d655151366a3ee9c0016c, 0x36a0020a81854cb8194d9582a000a2a3a5b96520a800632b81933dd000600810eb6325acaa67273954c7814cabee9de30002d454e8db9c0004098c96b2a804d70326a46cc999000665a4199000026b81991021d6c64b5954, 0x217b16004467ee40c60bf57666c624000758752230002f900362bb70e4eca024000003c0eec9e8820015296b2a9a426c1b4c406d74681642d2a217cb87d4ebdd902d36c53711bfb8620000694085e0035c9402800001a1b5, 0x216f34d897978f118393e9c32ebd8dbecb50ec5d3343b4ea35d03eb4e49c800070686d0c00025686d0c001d12f25e4000703a25f8bf000214fa9254487f70083894d7b042de69b17d3889f03b11811200010a7d4ddb12623, 0x6f319ad3da95f0be9cfc6f636003296501651bc0000da314a2303fb1e124e3380047549ad11e48c000125882104001d63b18a2001dbbf3808ec9d880004a1d03a000d6e2e85d00021585df537649502a0107129afc4bdbd8, 0x9515188ac15000cc9e33dd8145ad8cb20b443c0c01021d6550a6415586e9d52c31882429f5016494dd90b4a822b1226c17e4e4fef12623c3442c5d6c52f9001e387488cede28bf73142098dbb27cc4b23395e51c27c37d4f, 0x1a8cc80016b632cc9e3320b4466d5131b82a66c000f03bb26a0a80001a3458d8001d6409993c66405ad8cda27bac6e0ae903010c48ccd83680640b19b336000b5da21e0b0eca431862000781802d6552935188824280b216, 0x95d2ec006bf1cf562570002d7689992aa8de3c0c01541a920aca4962d120e18c412140640b1a2914e9217c84862000069469140035c94628c00178326906000069339040035c9332660015131b82b1bc001802d65528fc15, 0x9b1a40bf5232c85a24181902d85d3923e34487dd22167f737285e24c34355200f6216e9666ca8d8a5f34343078f518c508263f19c90cd46feda6f54f100074e78cd40000958fb1f00086066c9b99a0035cebb1ec3d80010a, 0x77137278800d7080901000298c80e902447cc85e2d989e20035eb2164200006a564ac000c019b2d6552d10f0664aaa18cb89e25328d964906748856bfaad0c40016bb443c218cb8664aa952c6f30066caa594976faa2424a, 0xa0896d219ca1b1a4281d231794300aba4a1c9ce6d9e09323da8980001a88a8700047c689dc4dca18000a71662fb256575030005accdc31641679b316f3005512b14ca377145e0c79e2bc0d2a029c1411218d82fa0551f1a2, 0x86135a8d8bca70000b5954369afe49d130000347dcf100066cb59548625bdb3320b3c3c278d13a652ee49e90369362188001e05acaa01902c8f9e2d0eb623d8f0499a640027896b3370c59059e1e0d98b79802a8bc0d2ce0, 0x92d8256d000eb11e23c00092c26d51001af8c999300031c5e3202d6551d250ea8530466d4b000036a1542000b717dcdba840035dafb5f6000cd96b2a944e9c6902fb4629e0002d65529c49617831e6b5380005acaa0c4, 0xadeec9f3d70ae6edc3656d8bb1740024b0d81b00024b0b95cc0024b5ed5c000031b135bc0024b3c2784000343c2784000df477a3aa8a3c7cf9a2b6a3c0001b420040001adc2004000037ebf5cd477a3aa8a3c7cf9a2b6d6e, 0x2027c4f80dfc40704839ce39e48d659d8cd2d253ce24cd0d22c4800068704e08001beddb103665701011e45d7a0ef5e58ab13f67d964d4aecd2334da06155f400620690d27125760019ab344d460efb5f3cd4000ebea89e1, 0x1a5d6be800d724dc9b8003003c218a9d664c829e1542d7a428c4937d4dd8bf52318e2f31019ba9637c0a99347c68a6e50b4cc35642109adc532bed1e3c3625e83bd7962ac4fd9f659351a421bb40f26a580006886d0d800, 0xfc0006fbea6ec92a4d9e177af2c5589fb3f341a0b42b159ab3448bb1642e68000c45891a5d8b00074e45c8b0015d90de347ca566c50002ee1c1a13420001c1a0b41000095a0b410001c0bbb3a6779a99d80004ace99d000, 0x300550b5e90a303c249bea2fd48c5e62053acc9b30df02a64d1f1a278b4326e50bb309986a9c7afb5b99d9099a0ae0202bc83d1743f3d057b9a2bb348919891fdabd0007c24648c000bf55ee6b57a001d62bd57a000bb87e, 0x75eec8169b629b88c619b6001462a58183fc5169f54b00080994aafa3552c004b38ee4de680003005acaa39c92d0c20f0003370c54eb326406007853ca645acaa690a462f063a02a970c09babd74943aa10cd3812655e800, 0x5acaa51f2990c6ee460000034c2c310000357dabd0000363024700066cb59543010c54ecf136d678b2320a3f510a655b36c00218cf153a600cd96b2a83c19916f6414f31053234aaf69c41e9a112123d92a966d746aca, 0xadc0015529d02004aff21643fb03113feb2853218d7da9352c001812d0c80b21b63365acaa526d21358da336bfd26b604f11a988aca3fea78000db19b2d6552cf2472c8c80b4690b453594ecf1369268082bd8c06059b4d0, 0x2e0000b595419a7024cdbf0019632d382b72000b5954727a40bed18b14000db01354cc80b219b3034f14eaa254ac98f40ffa975b9c9e902fa062ab53c0016280c145475466ca1e403000153329a35654f458a0007a07fb84, 0x64c7a07fd8a02004aa5a16600e910fdb99b6e0c66a18cb36fe8f33986372ee350b1f922e55cbd90522c003ea1f9274b848bc48fecd44029183cd77be79160018f90bd8a5f245bc78a2bba458002e061a915c6001ad75e170, 0x9086b2eb000937674f35d4001ad4d49a90003106396492f74c0015a2e061ae552240486655dd1000a995dcc4b940007e0d523758a46000d73af48d91b001ae4a21440014f0db01354c5a1901649a066cb595453aa8952aaa, 0xa7922e9351fd20350a64d636804009431afb7524e21940551a4580001b752ea0002884dc7f8d81a7232e8c842aa5b2e99ac3537515ba40bacc2ece4e028b762ea0004e2616c15d8001ae938a71001aed85b0b000360a24e1, 0xbc6000db01091604cb59543d05710c9ca4054ba9e5d9a46aeed34f1934cda8dd1f29976c0018166ccd80000dbad764001c23c855e705d60000369e53c0008e91152ea780035aeb82b8570001b602666cb59542c8c80b42a6, 0xa8b6c4668fc989878000c71797359c915c1b838b92439c0c02a2db13807987e49bc20001dc4c93cc3f24ee0e0003fc9b8d89193130680078b4395ede4b637d00000d6177900016b2a947c6a14c8635f68ddcd178aeeea49c, 0x2666cb5954c20606ff6c0c44ffac914c8610ad94d41d20cd8dc4969665f063cd636a309a28c20005acaa3a4bc65bdb3256a1cf16fa610a374f2181e0b627987e498c20003084306538787b3009895848d8fc48767708000, 0x1846d31b1b6027698f40ff9383524151f6d1259b400053aa8952cd8c6c0035c1f33e600245cd036d954b5954c400406129d544a9555216a474f34854b9b16e4dab83ae1965f3ddb18400125af7bb6002ed9b60240431048b, 0xa3e531b4000c7af5dde8ddc9a44a0117c6691472cafac7a0031ebd0cb59619a2f92e8f446f64d001955a2e3dcb4cd2ed94d7ce0b5f6bb2c7a0016568eae0449f3ec5805545e38e1c758f4002467998e80016b2a922e91e90, 0xb2530618368001ae49512a0005adb42aa2a866c610bc18f9369350e749460beb1e9ad479271e0a8b948006ba49c938006bd63cc780069036935b2680018522e681b60265acaa523d206d0f9d2ea78aef1b3689e326b1ed1b, 0x394e11c2e92d27a552d81e29d1b17059565261f6401d5b9412d316e03a0006c243394e11c2e92d27a552dd29a34ca6ab102a2e8eb4b81e4cecc6b881e00030a45cd036c66cb59546d02f063aaac9b49a87652c7b24c8512a, 0x75810b290008dd17dc4c5f00092c718e3000e59ca6687280031edb970796724382c8c22afc386638edf4797c67e3cde4513001ae928a510005acaa48ba46aaa933661846d80999ba2724c8559203a53194d7903c0006c243, 0x9f17e2f80048cd1e2f8006cc551bb0f25f0fdde844680017b4768d595544af8e37e8a5136d708be1072958d71a69978e56a0f8492aa550007c283d07000e31c6b4969187f2b000496bc578800d7c698d3000063636c6800, 0x9ff3fc000250ec1d8001008d799c00246ccb994004719685a332800caedd9c1ec0d57a3b46b45aa2a512a2707cec757d566cc400123507cae001c1eab06501da3bcc752f63608871baed4468a97d9a374718b4e062683800, 0xa445cb32800184550b5cd036c07b1ed182fa04c8538b33722e918bc18f359555266d037f2a94c860ca689e477299a724395c8d9a12a88767e8046ec5f880f9e08e8ed1b76d4a26dcb598b32a08bd599dff0769fe954001d3, 0xccb28c6a513ce391f2339472b9a40f00003e79af23c56cc5bc6f813cab44f23b3b72973ec16485708ed75e6730f38178e71ce6dd976af3cf39c400246d199cc002ec5e59df38800a456355e66700092d75aeb0003fc69ce0, 0xa3f9371e8c418f25b3a000d206d31b16b2a8d998da599359371e8bc85746f3880001a9552c800d749652a80036cda00f8c29173400999b2d6552918bc18eaa9015262ded99e281ec7b460be90a643359c5a514ab662f21e6, 0x1840034900c0180034900b016000cd9b6027342458c26d007c0f6903698db38e747160748501e0019d3481b4c6c7d80996b2a93a0ae18733a5cb268c418f25b1ed1b2995e690b2178b48b3a000d206d31b16b2a8464b7b2a, 0x7805980019a48b5954d800700a5ee051462c98671e030a8719b36d89c581f5bf0a90fa800758a915200048c7d4fa8003e3724fa8003d47d4db0000166000616b2a947a4c9153360000f00b01ebc0d2b3253b766d3243, 0xeb2e4e71000b25b9af856b68ee48003e351ea380006881d0380048cf79ef0000daaa554800c8b911b74d00001b4b4969001af8b496900122e6848b0000374dcd00000374d48b0000374c368001a4b4a2a4001a480700e, 0x7ee2c081d477eb0473a800203522a4000068819030000da0e81d000d6e0e81d000d57040c53de40f51cbe6b1160f6338882ce857c46e74000eb33a67400041f46e8e59658d4b26d7ce625f20a7ce8001bb3d07962af38e71, 0xd1da3565662cecebd2a3e7b48fa9731cc371082498c611158f31000496b997300049620f3b00076eec80f692bdf341b6e43c4003c0700c549a59b448bd3da7f50206bdc069b76b0016600b59547a0f5c6e8ab7e827e005a3, 0xb7e66cf050b9be99b3abd71ba8d490bf48a35fa1c3ee5f44543dcca9940001287b0f600036a3546a0033b2e67cf9d40001ed257be6836dc86db9db80b3005531000f01c031526966d122f4f69fd4081aa43b2bddaacb5e75, 0x553ac33a3e5995462c9e901e0bc11f0c22df43a825bf57b42e6fe754cc8d4dad719940000f692c4003c0700c549a59b448bd3da7f505ef9a0db721aa96dc7ac1d1692a85ac05980748688ba3e576e81aa46621e08f86150e, 0x36a7ea3baca2e830c618000160391f0f00185acaa50e78b6c47b1e09333280001ed247d6f7ccacc47d40032d9a19880001ed258800780e018a934b368917a7b4fea02d2550b580b300e90d11a5bdf341b69ebbdd90c0d36e, 0x301a4b1016b2a998af7ec0c44ff9acd18c467d0db1b83f4504a117c2e843887e40cea000bb90f21e0001290e21c0001a1f43e80000598001e69749620018038b595422b0bca25cdb375f7315efd81889ff359a315d711e90, 0x414efddebe51840000f692c4003c0700c549a59b448bd3da7f501542d602cc03a43443c11f0c22df439e2ccab7e66cf04df4cc30e60e75a37714ee3bf77a052f7cd02b2db5f2e4340c3080024b3b8770000343b87700000b, 0x7cb7bcfeb59c467d40024b38c3080016b03c02c061803ea3095136663630dd3b32a890c6d155e57a0780000d4e230c0001ed258800780e018a934b368917a7b4fea0016600b595418567ac9814bdf3433136da3790cee159, 0x1167e86f4359d41f73a8003e13aa7500001603cd2e92c40078b5954a4c7f7480c29d06d5388004867286c49c3fa0000598001e6974962003c5acaa2a26ccc6dd3d26934467480c206af41ebbbf77b1de03405c45714dc662, 0x40f7e704deec86811b5369d56069b720ad602c3135ce114929bb632a75019a92d477b780ee2710007c6f05e000091ae75ce0007c6e75ce0007a9022040007a90020000046710690184f41ebbbf77a374dac06c446e0423e5, 0x53aa950b014b34714cddef5e12e15dcd0cc538202c487d546ce53ab49480103e092e8da9fdd2d336000fae92c4003c0700c549a59b448bd3da7f5000b300078b59542330c6bea7142d4795de75a474600a5ef9a19890036d, 0x16601d21a234a66e788d485f22acd2c3b90bc1528149c17bd33a434e73433159c6db46d9ce431795f9054843725f062b453360001a1b9372000fae92c4003c0700c549a59b448bd3da7f5000b3006940f16b2a89c561dc8, 0xa1da4b1000f01ca934b368917a7b4fea02a85ac0598074868a8ddc5b9a2f00a1159097be6836d40f90cba20a2f83b2655961d8000768ec7ce3b0006901853a0daa000007d74962001e038062a4d2cda245e9ed3fa80aa16b, 0x3c768d839403921bb80189cccdd0e2a85ac0598074868ae68ec22a4e07e4999be7807600001866e8716f3ea550b580b300e90071a201e6974962003c8028c014bdf98ae68ec6724e06a8fc918c02dfcdf1da0000619b, 0x49614428800d6e144288000166034962003c5acaa6c002988a8c1b86b230b11bbf77a7e9f28ed00002cc0692c40078b59543ea3b476662bdfb000a5181859d4daa001d80031100fbdc99ebabfe336db668200001a4af799b, 0x99457df21d479009a033b2543724ea000a0e914472717d8f21ed3b299400043ba97c8dcd7d271764f29dba4c596f00be68dd1cf60c5a7014e6253880010eea5b9b1dd81aacf92a1592ad5e05a379eb6138800496b58fa800, 0x8403187600048c8bd17800d258800f0edbdf341b6dee8103080d6436ddac00780e018a934b368917a7b4fea01d8aa4f5e62016600b5954ce7119d7ec51c6ec9fa1f5d1ef97125272b351f589d499400283a456e6e0f606ab, 0x1f67924a52d00092d6bcca000604c05fe1da0000f16b2a9a480780e01603152620301a59b448bd3da7f500ec0743b6f7cd0cc4db4f5deec86aa6042ca68a30828d18995019efb767dafa917bde7cf24df2ae61103c10355b, 0x67fa3df3a2fc423b0658f485a531963a7abea7678b19a5b08990043b5ec732be770003b08f42d18e40aadc2d000cff47a01c43b007616b2a948e103200794b6a459acae352de1900f90b61680004a1f03e00001b4b696800, 0x4003803210c4a492bcc06637483ec110e0a893bad2f01717bc4f24e001a2acad1c22065678cf40032c65a4dd9e00016b2a8dda8c3ea9278800f3457befb5f3ccad1a93428acacef806f68881e0cb616e770005acaa493, 0xab72847844f0018800f3457befb5f3cca6eccff47c5fd1a9371d201c43b00288ec2d65528c3ea9279df3d2f785a478a642a74f57c3b29d9e2c6696c2264010ed7b1ccaf0b4001003a10aa150001e049f2aaf700091893927, 0x89e531d3d5f53b3c58cd2d6419de9183540528e2780001b9df3b8000320595bb0b444beed8e770005acaa4931e03b227ba7abec6696d9664113c0016b2a924c760d43a513c1ad23640a9a5ec4f00003627c4f000408639fe, 0xce7119d7ec52be38dd93d87e87d74797bc48fee49e7a89e12f452940005acaa4931da3b0085feb73a25c18f3cb2e0b4525629949aa3aaad14000aa3a7abf1914ed2dca459f45000cab6e453383cb3a240016b2a924c760f0, 0x557a280001e529020b5954a3005202c2d92713c4444f0018800f16b2a8a53111f57cf5466533f8bf88e08b597eb0b476d1880b24e27e7a528002fedfe702e0b2cc2d001a3747294c400782896b2a9aaf602541db46216c06, 0xbfebe345e942c1040c50de7f05f1e4bd518eaa881252a4c6c99050e7d76bad6d746dc3d8f05af9324494a0002035d2ba0001d85acaa14c653a4e91b2054d72f4a00065253155202a83a4c0009f0cfab973e8ab5da2c003ac, 0x185023113bf77a6e1f29fac46d6476c2d1bc210459b51bba407616b2990c215ba7b915d59055318f0ce278779c8000f84e489e003100ec03c5acaa2947a0f5dde8dd7962ae0409fc4513cc09801da04c085fd038051ace23, 0x77eef4dc3e53f588dac8ed85af5de4be77a0375e597c7b0fa5f01041d85ade35c5b2d014782f9979a540001ec40a5061408c44efdde9b87ca7eb11b591db0b4da8ec2d7392e29646415c6e40d4ceb511514e400007b10294, 0x3f588dac8ed85af5de4be77a0375e597c7b0fa5f01041bc2104589f36ba407616bd2a5919016886713c2d4ba80b5c6e40d4ceb511514ba001a5ead8889752f1c14ba0007425d4ba0003c17ccbcd2e0000f62052830a04622, 0x3ca50613d7811888dc3c97cef406ebcb2f8f61f4be0208534d8bbf77af94fd6236b23b6168de10822cdae901d97a65d14c8610add3c3f0ef1ce27c0518e592bad53978000f84738e60000f62052830a0462277eef4dc3e5, 0x55513d9935e2ded9a7513400007b102941850225d5f89c90165e3d7c446e1e4be77a0375e597c7b0fa5f010429aefddebe53f588dac8ed85a379e41b5d203b0aa1646405a34544f6dad7af54bf268352a42c35544d000620, 0xc40a53480c27a0f5ddfbbd1baf2e046223705f0423c97caf6045be73f4fa5f01049c90149a4308571ce0b0772680025e01ec40a5061408c44efdde9b87ca7eb11b591db0b46f1b5d203b0b59549757e09a3c6a376585e0c7, 0xaf33900006d488910004bc7ec36a5e0007af029f63ee7aafe43928e362fdf43bb31b4368003e21b32f0003cb1bb02946bdcd0cf806c8d90000d0e59cb00102a05ba5689a1a5d00051aa39eab440005dc383445280007601e, 0xd360020568ed1ab29a2e9a526e3343e6a71ba6c00686d10a434d000856530e5a44a8346952e91d31a640000dd2fa60004e29ca9574b8009251c348e95000312406951be5b4ab5d3ba6000624802d8556e9e950009652db29, 0x38f2634a80001a6ba06000d6a6b8d700001a6a5ac000856532720134b231c62164aa75d4c0111ba702b4a92daf3a674768d594d174d2934b9a1d4825dd364a9ac40c81ae4a075ed6044b948000c2f85b0c3586b00006fe9b, 0x4aa590638c43345b8ab8e429c42873ebfaa6b0e6bc157ada701269d353a880069d2223c1622dc5f74234e8008e12009569d000590620c7aa75d52db31af3a700016f54a04ea98cd1ed0bc953580333760623e82b37d560d5, 0xd4c000aa96c307390d49921e1a917dacca03a98006bb598b30001111e0222af6a4000600b5153a3d390006b53246480042b298964b20c718939009d53aea60088dd3521a4272c70d2a05b524ae9e2a400000dd45a9000692, 0x142ed896dd3a0021594c4b23127be97d2e00006e9dd2e00006cf79ee003491552d860cc91a99c9a9b4b9bc9ef3dc001552d860e72192d242209449919a3d8954f78e13dc001552d860e721a9325a4b5fa4ed4d1c23a133, 0x92d80b0100037dc666acd0e55c6e33c52e01bc18f65b89f18b7531e0033466a1bfa9b01df6c18ff9c398fca1946b7b82d50f41ebe2860c63c005f9bd4d7f54000696d2592e02c06e0b01800bdb42968ea60007c28550a, 0x3b1385c71ad31e0035f1ad35a0017e061adf0e81eb8e00092c30861001adc3086100092d7e2fc0013c5ebc145fc3e167ca56e8000125e41bf029c666acd0e35cae8731ecb1b5ac5c4f8c5ba08a71d8217ebd0d36c06b118f, 0x21431c6216402754e1594c4b3396383461e0c666b9d5925a5c6f82431e4e20629c909310b698f000428eac920265f6380f0222d18b7aa5aa70286f824270c86065e45392634ea0c38f47cc7e8871b9a5ba68ed1ad174db01, 0xd5ba5000376d8af61fa05310801428e50000dd83a3fed8af61fa05331a210021f5008000a60e73aac82969c5026ca701e3300039ceab2054d4b6fb59cc06000f40ff70b7d80001e268754b5954a31a50c001371c0014817d, 0x7c0fd1f63c820781b0300003c4d0ea96b2a839e498f11d949c890ca74f81aafb19a5bab1906060003c6d723f70596756000d283c1a329d9e2c6696ca5640fead723f70581b03000d29a99fd615c2a002f4df86bda98006ab, 0x494209e5c4604cdd99694c3aa5acaa694c2b819fbbd82071c9fac1134fab19052655527f5768ac0c0004fb7603c4d0ea96b2a839e498eca46aa881526b5c3cafd5eb15ed8b0a6ac000f1d2508279627e230266ecfa600072, 0x27810800101aab554001d51cf28f0a8002d65500f1343aa3b073c93c6748d01329298e9df02aaa4c5beafbb6ac362a530692e4bc8215f8084001d600d0841080023d0850f42100003c4d0738ec8570c03bc1671c013283c7]
private def sub_c_0_3 : List Nat := [0x494dd83bc16009941e3c46104099e589fc0c14dfbbd80e240cbe3f576e628af411a50cd065ba708404c78346b5d3c51fca4638c44210006ec40c7616b2a80789a1d51cf24f19d2355453194b8b40410a78ca4c2ac458e555, 0x84000f844488800073cf18f18558960cbf84fb560001cf02809b469e32d23c312c197f09f60600039f0ac772bb2d0000342ba574006be2ba574002469688fc0032d1d85acaa01e26875473c93c6748c812aa71d0ae1814c, 0x195434db9706dbf2ce826e11100067dcfd9fdd08690005ac0f1343aa550760e79278ce91aaaa4cd98b7c3029810b3988767e3762fa3f7cf04208be02e981994b8b405ab1db56170a5ca3e3670d38322243d6bc14420e12, 0xd81022f568ed1ab29a29814a981a05013110d1a78cb4be75bcd34e8d34a4c6de878043702100008308828df36b6d93065f30005ac0f1343aa550760e79278ce91aaaa4cd98b7b8e652e2e741a52e5112fb3c55a4c86cee06, 0x8e78ce91aaaa4c5be0536629804da34f19684fb06688d0e2219a6ab811a3b46aca68a3852a2937c13a0d356f08236e113e711a1b1ec6c51b800125b101b60019696b03c4d0ea9541d839e49e33a46aaa933662de530216ab, 0x71c5f4215ed1d90c21581e1cf1ccb59d52a924f19d23555499b316f204532050131e0d1a78cb427da23060dc52637dc666acd0e1efc13f8f1292088dc001439665ad5260009a38e2fa10af681e3aa5acaa0e79263b21842b, 0x3c5acaa1d51d839e49e33a46809554f1c2a3fc9fb8e2fae2d94c3085610a39ded66831d8801f74893aa15f3000b4990a51ac4c400013471c5f4b581e3aa550760e79278ce91aaaa4cd98b794c68c6941acf18ee4fc00134, 0x2d65500f1343aa3b073c93c6748d0138e2fae2d94c3085610a39ded668aaa933662df3c70a8ffbe73a0b967d03ef1569321b3b7cc0016b03c4d0ea9541d839e49e33a46aaa930c771d0add250e63d50a8f1c0cfa0006e134, 0xa4cd98b7b8b652532f9bb686010a39ded66880ac51729d09465abc51be40b06db1cfb4799d917c8f9a8d231f22d8c63932ccfc0001291622c000e89a4348000f09c1cfa00194c30c1b31251c8ac1a0035f1a33460006e13f, 0x27e07c0f1345a45acaa1d51d839e49e33a470adc717d555499b316f716ca4a65f376d0c021473bdacd10158a2e53a128cb52b4c85e28dfcfcae11de67cfc0000f1341b84fc0fad22d6550ea8ec1cf24f19d23856e38beaaa, 0x1e23df236ac00007de28df6ccae333bd07ae3760467f70591dca648d34be2afe67000f2c6ebbd77ef5de80c87ccf2761be97ee40c64bf57666c74d0007cf1443797c7c0f60643e1190003235f85739fc003ac572ae4000dc, 0x6429465a95a3479fb33e0dd595af338001bf58756301b21ab000031b21640003d07afab323b82b73919c1b06c91ab00016b2a8cedca51ecd392356395abf91b4d6ac00037cf0bd07ae375e5eac7c0fa5fb8f21f192356000, 0x6cc5be15c3029810a39ded66837194b8b4057cddb58a2e53a333ba459893aa28420004d1c717d2d6078ea9541d839e49e33a46aaa933662de371c5b292997cddb43085610a39ded66880ac51729d04ff2a90218e07de2ad2, 0xcd2d253ca50bef81f341a6718e36746887169400016b03c4d0ea9541d839e49e33a46aaa9310218ee3a15d0e598c79498dcc7ae928f545381628000f01116b66d16a1b80009a38e2fa5ac0f1d52a83b073c93c6748d55526, 0x2fa5ac0f1d52a83b073c93c6748d555268570c10113f03f91de2ad2c1b8188b2518e52d5961a4c62690000dc03ef15695b11b8002c50df0844d1c717d2d6078ea9541d839e49e33a46aaa933662deae11de8ed1ab29a29d8, 0x29804da310218f0ad7d824344b4928cdc5f600006afb5f6001276bf460bec118115b90c215b3c18f7ce6d983d491c25996a5f6002f98245f6938c94dbbe6000cb251617372f9800d6a658cb00071d628211a8cd4c7d9d934, 0x2d6078ea9541d839e49e33a46aaa933662de40863c2b860531280dccfb478d240a026bec12346270f15693219e33125a0cc1ea4527459d2e63300006d2e65cc006be2e65cc0016b03c4d0ea9541d839e49e33a46aaa93366, 0x1baf2ec789f17eef83bb2c9a8e310de887cae346f10d294000f84f221a0035aebdd75ae74910d2ff0ce0b0bf17e00278c0a1be6a33531f71845928686d11b160117c5fef1ca5451c74528001d38f49400058a1be4d1c717d, 0x2ac785e83bf77a375e5d8f13e2fddf0776593510dbe51bc8708694a0000789a1d52d655073c931d90af19d2318e40955526b14370660df71c1099297d6cc5be1814c81404c12346270f1678cc496852a8f1563c2f41dfbbd, 0x1cee2c763291be5acea9549278ce91aaaa4d0af34e4972d91dc1606c8cc412888abed2d73fabc346376c81a40017dace97f000332c50df71c109929342fa5ac0f1d52a83b073c93c6748d5552620431e15c301b8528d251e, 0x1048bc001772404800006d57caf8001a4345212780d55f6002404ed1106900016b03c4d0ea9541d839e49e33a46aaa9358a1beae02138e6524fc0fbc55a4c84bfabcc0ed27351a427e001c7134b144fc0fb2103cb4b2a97d, 0x2d6078ea9541d839e49e33a46aaa933662de31e15c30298330a516d5715149fc0a0260915e3465f6f15693219e32d07ad9d45f9ab343495a2d2df3e1210eae4660008145b55f38cd10e34902d98045d11790d7e83792517b, 0x13e44adddbc7124fc0024b60a3300001e268754b59541cf24c76430856e3b19d2318eaa881526084c96c50df198604c0647bd404c0fb946588089fbc5c1b9a46e2d172af9f3456d5a03e5decb7084002c50df0844d1c717d, 0x1ae93f22f0000789a2d23aa5acaa0e79266031e9811d8c8153526a5b7d9512a527f66d90d7db9661c69ce070a728a500027e21df356d610929bb3d0796f243789f7e36ed9a38ab7a4fc003e77d83318492177a375e597c, 0x4fc5bd900dc2eb73d9098603b504c38d3c2b3c6414e09883e5f38fa6070095bb335f607400177660bec001f0922adc00087adab407cb086ecef5e5bc996e27d055ae1f2000069752ea000a2a3a2eaadee797500003517a7e, 0x1d85acaa32054d49afb5d930e6970181fafab48bf94a0000789a1d52d6550c0980c8e07d9db94cd2e573414aa462f00e81d000600c0e477299a5cae6803c4d00fad2676754b59541cf24f1e8421d831d55102405326930d5, 0xbf6c14000344408800024b3ce79c000343ce79c002a62d175190b030001080f1343aa3b0b5954a30c7a8f5cd42cc82932ff0001080f1343aa5acaa0e79263b00ed182fae2ca55232056587801f5a4c86cc01d0000789a1d5, 0x3c4d0ea9541d8c829321654d7d873d2d2d0bfcc06559278f4c0acc2fac79c5dd92b861cd31ac92b80c9b9446061a4d1c8422166e901e7440f5ddf8dd7962af0389fb7664182e8244edc1a8d286100001a22744e001a836f, 0x789a1d52d655073c935fe6031eacc1d948ed69026600000f1343aa5acaa0e79263b00eacc5fe6031eb08a476b48101d0000789a0e73aa3b0b5954640a9a9352dbeca8952b08612570e54e06100028d4951a6c240016b, 0xd17473af484ecb403b71ae5f25b800758909210009c1588c3c9100092d69ad30001a40f1343aa39e9696b2a8f5ddf8dd7962ac4fdbb320c17412276e0d469447a000035c738e00034c7d9181a2ed9c70002b872a70385, 0xa5b7d9512a542ce164ab091a6361c71446065f58f603bb21a4d61a360a4de4247a0006032a96b03c4d0ea954a4d764d30691d8aa952aa21cf4b649e3d3021088854944181e3d68e0a2b4e0c49196ecfd009c90f9a0182b05, 0x612e140e80003c4d07397d7167547616b2a949a96aa254aaaa91aa6bed764d281f5a4c8520491b140002101e268754b59541cf24c7632078b48c0f9023003c2cb4f20000789a0e73aa3b0b59545fe6032ab306405a153526, 0x5fe0789a1d52a85ae8c0e79263c04440a0843b29352d55471691964b9b47accd7ecfb7cc005cdcd46a19c38dc1973400177670ce00038c63ecdf05dcd0000789a0e73aa3b0b595403b1ea79526a5b629512a555548d535f6, 0x54cb81c2c9561234c6c38e288c0cbeb1ec061a4d1cf090844182e652fe720f397f0000d0e41c80000746faff03a0017fb3030004e3d3085fe0002101e268754b59541cf24c7601d026600785f3640f1acb01d00007409980, 0x2a80789a1d51d9499555232fa5fc73b8bb14528a500003a1080f1343aa3b0b5954a1cb30b6218a4d5150b17fa315198f17f0000750c0ec2d84d00f2cc2d6550ead45a465a2d99649b743a9321654aa8873d2d9266032a813, 0x2056587801f5a4c86cc2ff0000789a1d52a85ae8c01d2fe37cb68421cf24c76526a5aaaa919642d052a05013048220e28f03444e190a1f23d73642549afc70491e8ed1ad17349d85fe000f81c120e48d0e0d02e848c0016b, 0x5a404cea96b2a839e49e3d2da108763209e4ae2918bc18eaa8812029936606ab2130d5f6a0b09a1634d5e4a3c0f20966b489083e46ec512f949c8901d00092d66acd0005fc2101e268754b59541cf24c765185fec8279523, 0x815021ba66971ba21c66683c4bf47bca41f20001a21a1d8000b59542da55a970420005acaa01e1d84d0ea8e75fe6000981da4d4b4a52a254aaaa91aa6becc25c281d000074bf8df5fe600c0e477299a5cae6857c0789a01f, 0x946f5de5c141ea3e46d669cd4bf87c30a71886dfbca51080e5a7c2282d3ff058931b40006ebcb13ef5c55bbd77f029c6a1cd0fa21f2ba6718485fb0da295384bf973b84368001ea4505fc001d39f0528000df3c2f4278a9d, 0x5be7881d2d6550be90a0270286f8243444e190de45392634e9f60852106d52e1f0af15c5f734d3a23be9b1eaf2ece97fcd2e374438c6f0b17148da000ae94de132fe00036a981f0000121c7bc837e78a9d8143b0f0e7d, 0x45157d4ea9700004d2c96418ef1a0f2c368d9dd140004b2590638c446925c668f69bb6b5ac3199bc868000f03bb258c7800026a421594c4b2590638c431e5ac0e98078d079a30f053ab0c6d31e3c4af6cc8da001af14b9e2, 0x924fa97ebd068958571be70debd5723e8604a5c00376792b8d7a3f4590b8c003455740f5bc3795e3092b08774b98b97e8000636215d000aa68d24bd3119a3d88a9e638f57ab032e5300000b0c718859009d534b263d0d180, 0x13f69ddfbd04e4fa1fd86f7b96a5fb39f5309c8001f1b1ca60000da5200530bc0b74ba194a016033880638c42c804ea9c0a8565312ca972d6ab14c0f03ba8fae98cd1ec456d8d9b6326188db2e93071e6fb58d31a4748193, 0x4b2d1a0f5d31ec4566e98f5fab29a2afeac36712ea5c560af206aba72503b25e2e42abf40006d560ac0002fe5fef9d7f000496c617f800496c5d7f000026d1b55e86814375e5c08688c39394928e1a417e8007ae2ac6ebcb, 0x34ad1a7429d2deb0d140005210aca616418e310098da0280640b617816e970b2972d8bf54eb19bc8af514508a163c0b815a30d74e4c2fe1aa368000cd1ec456b02fe0014390c16c816e974329418e310b2013aa702a1594c, 0x7caa5c004147963764c3ce272dc9fbb037d3041f4174606000f8d52606002f24f153a7d8e3d623d03fe51aff000af46f81f5f878590de4538bf6c6d2eb3aaf17e800b1ac057e80003a5aed69e21be07c215e481942d4b800, 0x9d0574b95215fa1a40f9a33c4af69e1acb5a7ce85ca31dc5124229700042990a9c5ff4897e8002b85760515d000a74b595492c0748516fa3f8f4c0a9757abf46f81fc8eefddeb21538cedca669c90e57236685fec0d0da1c, 0xb80f416b2c831c6215492c074f1300a5d6b50b63dc20c14001e8caa5acaa49603a1a40f9a33c4c02975ad42c554f9d0b9463ba17c846060012c94c1b496d4817d2d6590638c42a92591465503a42994c2b53b3c58ca97, 0xc7a60723b94cd24fdcae6852e00152a1f9d1488b940e0000747c16f5713a3039a681a0006f9e17a0f5d8c647b72e0f2ce48704c1b23330000ef5df8df7299a5caa1ccd0f950db1800056a065229d05c98b8003cc3f24c308, 0xc919a46fe3dc8d9a1c093fc8e4fc005b942a6a40000d28c518001a92806b8a3133335210a30005205f4850da65296e1594c4b2590638c42a85ac0ec964519554bd6176c7a170303642a71828df610c5f4eb30a5d0360751f, 0x2f81d0efce6092000f89d02005dce89ea0da0c03a8490e2f34d997445cf6c2515f0e80e01ceab00a0c0006b70700e00024b3bc778000343bc778004feb3585678b050018f67f6159e25186fe9d35391dca66927ee54d7000, 0x1baf2df406f7b8f9df70749cc6cd7a1df00074e759b30001b41c0380019543ae8ed1ab29a2e7acf1009380cbcb26b80006d4701d4006552fa428d751f60a778de8498690642d84a000f2c6ebd0060fa1f486f7b8f61f3bee, 0xd5601401b25006001230bd17a0032ad51562f9f2c57060a001d62b1562002386ab47021f10b3f40317e08be07ea2373d4168681d852d73a128e000470d56ebea8bb27ceeddf317c7b19e846c3482c29ab9877a148e0003d0, 0x6430398b8c418e591842e01ff9548542b52f1c0a65212e53a0252b007a6ba1a47a0600e27f607c2b3c4a348aabe37d9a69d355924284848743e8683d10940032a83d5610d0180383be8e30db05c428045e8390e800e3d000, 0x77a211ea8761954be758002145f6381ae52637f4e8d08f5008ba030cf46306f4167aef24423d50ed424650d000032de8bb5594f41f406f8f40006fe59cb5925c1e4772b91b3469aada331f38d00009646d25b652a40be9e8, 0x18f72a9aea3e778de8d00009646d25b652a40be9e8642c5c620c72c8c21706552150ad4bc700945bf4c4e835c5c97ecd81a13af2ce5a9e4128004f2d1ad15384f2000f5d35afa7d93c80047a8045d01867a31837908c16, 0x7db5c1968776edb15d95b98b0422f52653f72d8840003d47ecfd8001ba77ec79748fe379e8afd5ea77c001f08ff1fc006553bc37673e5a422298ba4343bf548000dd77aefd080847ca2946f211868bf6c7ce70007c273afd, 0x4b65312c96418ec220704a924754fb4fe93148b1e8d52e53a0b78d0aa547d5803d86877f472ca4716408465a5655c1b7be7b6c7eea8a018be1d91fc594c21280024b2c67ec00345d1b9541ec922f576db83e7b6e21c36676, 0x5ff58a4c24009400148321caa3108517d856a5e380da65296ca616418e7a07fae0094a71e2a409247567f636c7a34290972aa547d5803d2110d2c81df09400036aad2100006d2e01fe7a148321caa3108517d856a5e38329, 0x288124ae972947484f996fa79a60de8490003771ee552fa42a7441f2df24a8f8d009339c5365a092000ef1bd0930d0248000da5c4b8800d7c5c4b88006b06b2742ad000a40850da65296ca62592c831c62321095586465e4, 0x1a4ad98e31837913884d053f67c8b787d0f0568ad001adc5b8b70000d106a0d0000d0ad95b001af8ad95b0001280f8da6525312ca5bac2af54bb19856a40beaada113c54e869caa310854702c831cb8908a16bac77484, 0xa113c54e869caa310854702c831c772eb93056ce420d908334a20362ba5ca51d213e65be9e69835c1200006d1bbb2c56836108f94240360003743495b06c89890e827693f27c0b887d0f056036001adc5c0b80000d113226, 0x42da62971bd15a00285db12e22b0001e83c54395dd21bed8d82480009407d4810a1b4ca52d94c4b2590638c4ac2a758cabd092122d89e2a1caee4952183e574240000921280f8da6525312ca5bac2af54bb19856a40beaad, 0xa4328cb79f3d314b8d70360009646d25b5205f42501f55aa5c242e0856c0284069caa590a63290922b1758c42151c0770ff3d031cb89089090bc56ca33e6bd69716f37ba60b8800c7a7a068521a3e5caa92f500059063aa5, 0x8e036994a5b298964b26550941a40faad090b81805080922b17583654a2b74c1ae06c0006d25b0941a52ca902fa07d56a97090b8215b00a11954b214c652124562eb18e310854701dc5c64c1c89883341b17285e8347f9e8, 0x7aef40ae96f06163c02be80080e5ee3f77b0fd8d984a2065f2088ad9485c4d804a000744d81b0000742689710007a9158ad00074e7604a001aaec78380080140280001a12024800384790abcde090000622902145f615a97, 0x3d0c30001af6186a97e50b35e00125b0c6180035f1af35e00190de45396757f8000925be8fcf19aef41eb8dd8290202541686908915be02bef9881876a12fdc54864638bd4001710c77e1158007580f8b88001baf2c4fc08, 0x2da1001ed088747611e66910e331f38360007a0aece52de37cd7d6fb1a0f4842381d90d298c9706056cf3ce1d3ac30e3bb41f4e35f3c3e10e1b191e5000856c00177646c8c001f0a2d0f800669cbce51a165c76800290d9d, 0xa805bd4b800aa7881fec92d2030a384d71e08f0003195c1584ad8001b4ca52da908565312c96418e3108517d52f1c01b553d2e4447803568d3946f8499af3c58c96f3ab856491e841f47d57af5d1da35a2aff0d26bcadd6f, 0x2174922c00055a8a078346632af6843b40012497faff000fa9e589f7ae2adde8145ff022cfb2c65abd6013f12174917f8007d4f2c4fbd71560531140521767e0132d5eabfc000dd77ef41fdbe8b421bd7a800ac2bc024cde, 0x9a2000638c42c954d4803602836994a5b8565312caad76907ae9c709ca3347b3fd54a5be6ed40a42bc18c95d8b136602c5800154f55bd71baf2c55c0813ec3acfb2c65b163484e59b25bcaed218b00006ebbd882bd6013f1, 0x298964b20c718934748c5802b3b20f228450002a9a979caa76f216f819484ae9e89c3230e3a409313b0000c7188592a9a592983692db292b60d94842b2688f14ba9d5ffa422c4e502a5bef240ca42574f44e191871d20498, 0x18806f8f88b0b35853d07af889a466acd0d2583e237ceb6d85000c4037e68eab7a0f5ddfbbd1baf2c5589f61d67d9632d6155d9a4e68b42c1d850001bf9a73530a69168185000810b366880031f6b62c00006c36994a5b, 0x18e311142af4344d18523c7aeefdde8dd796bfe0409fd2188a029b877c5f1e4be565af61f39d97d31cdf41d900063ecf30a000310639641b48a15798f2e554d2c94c4b6ca4ada9006c05348ce854a5bd61cd7614aed0d21a, 0x219550d3d71baf2c55c0813f67c33e266958a1146362ba5ca9096fbe9361140009fc375e589f828f5c55aadcab3a15296f8193658050bbc969dafb1c37b549140007fa8e10d0004b25306d25b65256d4803602988215964, 0x2990ad480da4b6ca41b15b3b28a348814bfd6e5c1e593530b409010caaff50d1542d725a75a3853b57eb85db7ce8680016b2a859063e10a3e8669e2380008a3484925feff514000268052ff5b9707965c11a985a06b55812, 0x47800006a38470002ac4d81c88e00021aa16c007b4841ab23270987450000b8186b308680032a33b3a0ec800d23a428b8da000964b20c718853215a901b496d9483602856cecc2dd568a10d0dd796c381b00018831cb2259, 0x45ccfdfc376d5cb9de84463ebb1471a3c001a4556ec04517907e3084705c11748467efe0733760cf6b713a9ab5cc756d3e7478000e89ea3e07c4e9a2e0565d07523c7b273dea0e92425f1170003e074c753d97a63a470bba, 0x4e002ff659704ee800620c450b5ac81cc468b99fb76534b69fc0c23f45814d000d5cb9d6d0007a1118faec51c6a680062006c964b20c42a85ac0ed1b92da44c00ed3038f409810024cdb6001c4b7889ace233b28f18ca38, 0xcab8801b2592c8c6570567535aaf60408bfda3b46aca68a62c611a9b734edc1a10775964be2117b05d013be0097899a56287a6f95e3a4d1c6f7c2c051a2ea7ceda9a001aef5c1db5d3128ed8004945eae73d3001ae75d027, 0x67efe0466901850d26bd738b000009e55c400d8b242dbfdaacd4db9706eeb2ce267a6d2b143d47b304108d477a8000be3e577af1d590e3b2d5c1ec8004b60d92ca10a7751f481b882676746b45cec30932cff7a800009a5b, 0x7d9a3747296096d1c006c00397f4146ae161ac5ea3d07ae375e58ab5f0ad745c58000eb15aab5001a3b46a607a80014d6554798801b1647a9b03115fd6b388eff9512c1a3b46a6d8b1a3d173b2b24ebf488388810d14d000, 0x4b23111e29aaa73948cb2ad395d67c111ba68f000016d2b3e00029a8b0a680045885a06a75867d5d3b1ea458000f0dd62ab9d8003606ab788f3cf73ca5cf01955aa159367d5580048cd1e7580006501da3bcc752f60438dd, 0x82627e30cffb5cdb28b0003e352a7f80057a78ad6cfd0013c58da389f80011e16406c3692c8c4aa6a688cce59f2a680039c3013e4000e72c80d92ca3863364abae9c30044672b2aba64a81229c65d792cc29a0005901b0da, 0x80af298e0792cbf03a83d4770eaa50003bcf41ebaf8a6200009e55b243691c4fcc6c550b5d1b92c6071ecfd1be07f238425397919db94b3086b34d7da16e56bcb3030e34e974d981a3e0f449c57981d7e3d71baf2c55c14, 0x53404d2d9d918945a7f655b253f31b57930e34e744d92de7a24e54aaea342e992a03ea7097c983ed4ecef552a2c000de1bdcab54800655632590621a9c7b74c950df03f91d4e5e4818cedca69dcd392198395a39918b68f8, 0xc46f2ddec045b7009f46c50e8fa80a3b9aceb820561ac2e2e9d2a948cc9c94c6524e40012da5dc34a68002592c80d86d23c1ce8e18cd9253545aa501f57a78a18d974780014e5e4afb662a500047839cb20361b49651c319, 0xd50989c117c792f96d00de21724b481fa5fa988006a81baef5ebbf4243146003f67f26c5d9a62b10988003d7156f41afe09ad0de988b135319b9a1d88000125cdaf0a940030d6176d545800319214ff71210b2f8485fb3d7, 0x2df24a923f17e857890c517d0bd7629714bf0eec40654213dac50003a73da7b000787622c4000063776c40002f949085d24000069eb8ab79637755b0e02827e0459f0ce07a09c1477aeff1051ba8ead6a436e77554ea531c, 0xbfc7766bd66d2124adb3f12bcbd5325dd000ef5ebbc9a48fb131db6000f2c6eeab61d0200a58ab1d6280067170363800262aa4069eb8ab79637755b0e02827e0459f0ce079debbad62c29579dd41f52b5855f9afad9b7690, 0x41f52aafcd7d6da40b7c92be65f1e4be57b0f9c6f10c07eeee1d866be6001eb8ab79637755b0e02827e0459f03cef7103f17e857890c517f6bd762cf6c4899032b6039833af9800aa4f5c55bcb1bbaad8701413f022cf81e, 0xd216280001a7ae2ade58ddd56c380a09f81167c3381e77aefd31552b15899a55ddbe78a1b762c4285f1e4be5b4043085e59924777484d74c4002a901a7ae2ade58ddd56c380a09f81167c3381e77aefdc1db9c58c29579dd, 0x8cb194005eabf2d86f980079637755b0e81007a0a3d72c831c621a942b54c88dd3b14426f9c022f9001642f52bc485fbb6e4be4b230e37436558e0cf49e80000d067796375ec3e97c042c95decc4cdb8586b0be600249470, 0x4b2590638c4d570218701eb3e98a7a5febf3776a9911b15818be3c9108f6085bec7d3892d03e0b1edb931b60207196555fb152078003d7156f2c6eeab61c0504fc08b3f881f895e7f6bd532624be6732fe4650f581800100, 0xb15a40888f006ad1a72d969e25bd57cbd9e8002a9b0a8db24ac56901e13fa7a0007ae2ac6ebcb13f67c85ec58045f03a3e87f6bd4af36d4c97a4b8c658c8e0afe36116b82636c6d000375e589f828f5c55bbd7a00512d836, 0xc12dfc0f000aa663e6bd961db818001f0a01400000362c831c623b431f658c01118e0ed0000c7188592a9a5b4b25ad57ce58e0a94b783568ced278815938ab2f240c270574f44989c271dda0000290b6a9e222693d202c92, 0x42b5a0675539ec19539000028dab04c686c2266fe1d614977624cf400040234468000375e8014c400d92c96418e3100f62285b54e7a691070ed20290b8045f1f43fb2421bdfb5007f3818b5ce58685c6fc6a63617f3065f9, 0x13229224d52bba8527b099000d003e8ce9e8000bb870680d00003b9478429fee242165f0af3bd314591dfe20370fa9e5e2361d4954d1347af0116d921d8a1d04f8ab0280d92c8c44e567d3251603c989954f4c197cdb09a9, 0x2f8ef6022db2bd880dc18ad8a1d1dfbea028964b20c461d4954d272132c66b3ae081404ce961aa2c2eaf54663ac1f6fe099000465de98a77f893101b879788d87525268484af09f7ae2ac0a59f4c93d3065fc6d582634190, 0xa4aa693939cc34ba84c800632b82b3b9c0004280a42daa6ff5dcb0a8da9c8001648904281b01485a291ce0ed14800062164aa6429fec484b33966b9196543c2e9cf84b6bc00f567632290003b9478429febd7c4988de590b, 0x147126ee90cbcae0f2ca72000f5de862280c9658c8a44b6e70520007aef431140681585f0cc0b6d2d12f55676feb9315392824290003b9478429febcb77aefdeb814c40964b20c4c4988c8597c808628dc15e5b626452691, 0xe22301b25918896d394f1130da705b60bf23383307c03c989951d666695c4c0009e2a760a3d71575a704c683d03fdb006ac177ee5889814619224c64aa4260001347aef4311406156ef40a5686c16a305dfb2deda634098, 0x7d4f41ebbbd7962ac4f8997f7008ba3f12167e86f6227a3aae0330ea48292cf898c2f865b4898000591dca3c214ff5f53cb132fee0110bc45aad876202e87e9f8bd71560504fbd080c379e8bbda48292cfdb6268f25ec17b, 0x9249880001902d792062bd6b142d1e0004b6964ecce5768464670002c80da7c8c4aa62612c8a4d233966bb2a1e11c0520002c80da7c8c4aa62612cc92d213966bb2a1e162852000d23a4249099000591dca3c215881fe814, 0xcea9c995014b155d488b0e0018804c16418985e05aea4e4a69721b59249c8002307e588172000d57a3b46a545340006216402754f100984b20da7c8a481030a49441d233948cb2a47898aafa72000444c049e8e049b48964, 0x4503f1841709083da8463d03c6ba8d9deaa4078002594b676672c342335cc0f57503c0001b0c42c82604ca5961c04c080124b676556a281f8c21e29709085107b11585f2f6cbabb61c000621641312484ca59aa6290674e5, 0x71f37a78c778e80d5850001e0bc23a3449e2e3c0000d71ed1000492d2162a7f0f061c001721b5924338000c42c82604ca5903d54c674e5232ca91e47068c0780062061c0e01b0c42c82604ca59caa04c080124b676556c70, 0x466a7c0bc4171e989da4fe9f3078d294c06b57d4ecf15871dcb7a620007d6653e776800062098882592a9a59856ca8cecf99bc12678b0e8ee0d5c78008e9284aa30e000310b2553c402612c934925a406130a55ec399519d, 0x1ba73843bd21caf6d1688694b50c8d4040004069eb8f000310b209819ced1650994b354d3942b65564919a9f02f1066f5d59e24463a30a0011c27f0f04e400139620130964b20c419da356534553588a16a58aa788d85691, 0x1885904c0ced1da3536b0a02696dda359534b284ca59856ca8ced922a28cc1c29f2e8f940b8e176f9da103f871f14608e2188105e1d89282582824dd96f63be3e41200091a024120007c4f51d30e07c080977064495e6033, 0xbfb7fe094709fd8f4ef4481c1248dc1b72f85d0728277c08fdee5511192d9f3c164ca3cc3be29690d34a1141c800780029a595a374723353e05e3345f1c0385d7bcd1c00024fc71823198005922a34ed19a9f7ca6e224000, 0x18800f01d53f7400b9542c8310b5c9613026467262d1cb294d0e00290aca8d1b7f05d19a4111c2ccdfa942000078b59542c898876836a36504006201885904c09903c3393168ed1ab29a2a9a029889ace23768c2b2ac58, 0x5312ca5b65256ca0800c40964b20c403c550b581d92c50760014c44a7dace23ba05080bcf9300531a353e53a078000134b71600901003c5acaa6201885904c0994b25081b1d955b46d140edbc9b000a2382a2ed0b0142, 0x284d18781199bc508001641303104c81e2833e6a9b59c46c67102598e0caa72de58e833a4f496768cac0c816914ab217c98950508fb9f436d980a10003d47e0fb8000687dca1000632964b20c42990aca081378d1c1a3141, 0x422851f29b600026062164132078a0b19c40967600146b388ca10138b096d701512e8583472ca768386b3b2b8cc380dc1b62f8dd9d788c7b07d20b05828400080dc73e80012320b36c0004c0c42c82640f141632966a9cf9, 0x9c07e0003461e04666f1f70005084c0c42c82640f141c409672a8138b10b6ff25b3986a6dcb83775964fa29a738308fac927cea7cfdd512e88062fdcec74294b58cb1960021a417196329ea8cb00104cdb5473e8001debbf, 0x53282c000c42c8263100cbc4450b1201e6322652cce59b154e0402f026f9cfc06c8e1b173d1f80003394d14200026062164132078a0b19c40964a10cbaa73e4fbc706547e272e1719ca6a05aea196001953194b296d7019d, 0x1885904c09903c50465e22d80508aa16b1db46c0f0001885904c620197888a16c0c482640f141632964fc2a5232caa3834602604009458bfd8012d95b28ce0dce0d3672eea0402fc4c309f3c9294621d0ca0ba38508003ac, 0xb6dacd66bd4990fc00092c505e58dd77aefdebbd0caa265ec112666fd01ce5814cf244252f82cfb0644641277edacdea8ca98ca1000196ccd9a17429b04016b3f764ebca0800595a3b62c022f8f1c360e18a38e865800, 0x7f26c5d98c93f11c9142636db6bb13ae96998c94f1396a8a649c8003a13194c8001baf2d87bd0be49881c1d582d192b28930c785131800796375ebbd07ccfb5f4bf67eefe481c1193e988005eabe6db5325fcbe519446228]
private def sub_c_0_4 : List Nat := [0x7a04e74a68bbd2ef5dfe55678265f898a2bc485fa4517d0cd1f7262cb396a9869a14a97d141fc8e498ca100092c5046ebcb13ec3deb8ab77aeff1ee55678264a16c58045f2003e8668628af1218a2fdf2ce5aa60fd852a5f, 0x3b2505e83d777eef46ebcb15705187939d29a2ef49422f8f24423e57b044999be77d83203752f6682992f07129b7c8d883887f1904f093940754fd636acb4da788662de7e09c8003e11ecfc00092c5046ebcb61ef5c55e3d, 0x7b044999e5814c32272c3409335c8c9d581014e4969400afe1140b4c22a6400101a868a0001391885900f33c1302652cc70655396a9d52cab2583a9fc000310b201e6780d84c0994b2550b581d9f325a8de550266071ea5b, 0x7ed00037e59cb4fe5fb8a54206c5d98c99cb0d26b9190a875604492284ad6fc1b0bf2d30add79a14c97535fc2840008881330e34da634c00044960b0a698000e9c7e61400088e55c7b04e0a0dd77aefdebbd0678264be3c9, 0x875552e152ba128d984615b0482500020074219412000eb02304600186f0eb786a8001e58ddcb37b6fe2b5d4ca64003cb1baef5ebbd0272310b201e6780d84c0994b24471ee550266a52d9d9532fc490bf48a2fa19a3ee, 0x2696e0a03627d5218e35d27c0006ebcb2335d4183e87b8fd9fc9b0cab63e04004070d51e806f7cef5dc1afaabf3c58c8630944fb0fb78c0f04b066477284909f00063cb32ee412000f2c6e805072f60be0307d0f72c7c08, 0x28496672919aeb63d528134b67660a3cb06c756044920080141cbd88e44fafc61456b5218e36227c0006ee5507a4e4621641302640f33c0eb0d0fe1424b33948cd75b1f0214c9d57a1248183e80def9d31004796f72732a5, 0x1e8a647a0001baefde85f8c10be558b7c5e56b14c8001bb63de5830070fa07a3e97b8f46803d87dc97c3a5f28e4d75b16141e80026bce52de46552d671fe77cb9187a8077c000ddcaa0f49c8c42c82604c81e6781d61a1fc, 0x1bb9541e9391885904c09903ccf03ac343f85092cce52335d6c796f54a04d2d9d9826f2ddfbd77a00d89f4d773877e788f456a3cb2c1677eebe8373e77d0c48184bf1e80006ed8f827051ebbd0cb35218e3112cee0b546c0, 0x7f0a10dd77aefc9c8c42c80799e0361302652ce551e946ea94e52335d673e5a14c8461a3e5242fba730741e80032a9fc284ef5df9391885900f33c1302652c87507b3961a119aea3d273e5a422f9490bee9cc1d07a000, 0xa011f4039ca01bdee3d87a2f9e734721bc9889f03d9ce77c4ea99a10b3c286698749dc020002da55a4bd33a8c45d4c8003be55a2b5460e677c00445a10140ef800810376fbd88c046a84d17188b4202813e001adc4d09a, 0x4b67647a000272310b201e6780d84c0994b2f41eb8dd7967f0a10f4aa6290781f79ca756040499e2c648cb2ab2d5d60900486908915be07cc40df63f77c41901fbeb2c4010000dfb2d24a043cb1baefdebbd013363c18038, 0x2839ea72c3423250b2a83dae765aafb192840012c8c42c80799e139130264020cbcf53948caa58685041b0a41e07dceacf163308acb13e07b5bca10004961889f000d6e18831000272310b201e6782604ca59655396a9813, 0x1305904c9391e91c0a08cbcf40799e2599ca466ba836abf35d8c9d58252480fa9c643792cc1fc0009646216403ccf09c898132010658f48e19ea729192820da8d9deabf6598c9df000010659391885900f33c06c2604ca59, 0xa3b660e3ae02b7384c3a780000132a9fc3bc04d2d8c41305904c9391e91c0a08cbcf40799e2599ca466baaa506c75515b9c1bf44f23b3b72951b34b3072b65f3421c4560010da1c4f0af9f2a1c000c78f9d46456000020c4, 0x2696cef9fc3bc8ae490304f01a40f90863c78aa35cf3c0866cbb9c2b634f0ac2f9884748e6823be0001291c238000bb91d23a000621641308ae490134b60104c9391e91c0a08cbcf40799e2599ca466ba8366430314e308, 0x1e07dcea8519e2c66495968247f06f8690486bc1ad6fc0f8548420f1d95199de5c457a01a0d98a3a79c02000742e8b40a2b000c86f229cb307f000004188260b20992723d2381411979e80f33c4b33948cd7554a5081b655, 0x174a39be4237aa579f1be22f8f95f5a687b15e0c015206da46710c71300d80051a06caaa285290860d8001520085440f2d906c000f84ef03c000621644b22604c81e6780d89c8041963d238141cf450a72aa52335d4ef8a4, 0x2a8600e682100003e15c301baf5e0528d7d8f25fa3ee0e5050098a41106f1641cd89a1e45200001ea421594c814a34e5a449c5a644c6915835d551366a52290001d39dc260005fad817a6051cb978911e58dd77aefc0980f, 0x4192a09c80022acbaa49c73ccbf87a0005548590fac006c532bec31a922900000d06c0d800594a327901b000828375debbfc4004c07c0a97585f60014c45859ace23c3005c46021bd2deef5836d10dad46bd51bc94cb00a4, 0xb24408a880001e0640b3cb1ba9f70bc0b5d4c3e040a4a32350a649477250863902aac5080000f032059e58dd4fb85e05aea61f020525191a9251dc813a890c6be9d22984d002517aac5a07593938055676942000446a48f4, 0x2603ea21afb24c6481238b2801061a7eafb0c6c11df0005a0b24e235e0000980f2990ad485799c4d9aa21420009f70bc0b5d5021e58dd61ea501089f02c0671000f148509b33202a253218579a82ee46720477c33800517, 0x284000638042680031040f043b031135976988c670007963753ee17816ba987934810a5010e2001e33b481b59f98d8a11df2ded99903abb24c64108000429f70bc0b528f2c6eaea61e4d067690c406d6044fcc6c5080b019, 0x268ca8f3a6824c9e0001df6544d310622c46ed346e8e54b956fedff4da79ca0a044d1368f38001d640a3849e2a89a000655c7b4c650a04000ca89a11954b4f8ef5d79b4c64f38002de465529542854f8a09df000550b5c9a, 0x1a668cd00023c668c019a0004cc8f0c41d64466d474334668005eebde19d3c000c4188b11bb4232a953c141a7c9f49a32a3ce498eeb19bae79c0000f01683c1aca34fa0008caa59429e00780b41f506518d34f000152ca1, 0x460b914d345d1b8892c694773a47102cac468cd4f8173ce0513c32a2de46552c2d5875120783884466a380359465753ec194fa001182e468ba354d6224b188f4a0cb7b18801c691772ca8cd20282c3835709212f8293e800, 0x45a0acbc0862d46963e0d81fe34c1acb9540f94dc5d694a4687d8d176c21800100520a40006b116029d36c6b5200015296f9289f4003b954ba45182e4c41a35653455358894fa58c468cc0b9e70290b53e8f03bb284f3800, 0x982706e9cf39c981ed82b2f021a3a8f01100d63e15c2e5301503e537108c5143733b7bd92404384790abcde056000e89f13d474c381013e01b4bbeadbd37e308e0a04185b07e23bfb880191257980cc6e9ce10ef4872bdb, 0x26e21800694c4432dec68d59462f4716f2337baf82787a80a03389c028a4015bfa75e218158002037304300048c0ac158003d4744809f13e01b43803224af3019ec1c4022f56de9bf184705020c2d83f11dfdbf5ab9b6621, 0x2de46552c1510c0504e00f55f2f6e58d310c000f39197729f4da62036a308b788602965152c151e1a400eb2a6331c11e13755f2f44e00054a5be0a8f077279d3e9b4c406d5a2e8d5358892c694d2007607a7855ecaa5ec70, 0x7c00ad9508602004a16b58818052ca5e457ac6685886000ee4f3a7dd206d3101b5534d1746e224b0b2b4762336e5d070be0056ca89a0c203a5bc8caa5a88218cd4da8e0c64a0da2bae05207ae055f6984300077279d3e9b4, 0xeb47ce7000c41b03115fd370d64be623bfef60fd174234f41ebbe80dc7080068ed1a9b48d0002685bc8caa5138b0c6880054a5bd955449c42700016f232ee4f3a7dd206d3101b5d1da356534553430b11258c466dcba0e1, 0x77eef604622bdc05f11df16b2db6f79cf0005bd5280ba8803cf208623335e0aaf055f364ae987a4279c0000d3c8790001572dc7f4f2000c41a4043134654346716553857f8d49ce19630b3d4d68e03ace78002de46552d52, 0x5bc8c90a1ce0441b01100003408811000538850e7d7fa48118e42dd6516e0fb8d85912ad92d440452db29af20440001d10c9f7481cfd244d0688133c88b51e0006545bceae4d632b82d34d92e48b400690c4073cf38c2, 0x2dd464720004780440e8862de46552823a323ecf3d94268c6636023001880430c2810efddee2202f88dacc2d1a37bef75f16da3ec0023c022075fe8233cf016040230008f0088147fa0744313465434671655bfc738d4823, 0x50f194ab8006544d11e011047a40723ea7faf2c4f81481ef5c55bbd77ef43100862dea971142d217510936c58045f2b1d26116fa1fd98a5e0abc37d2bb596a9d2e080c6e7e25df90badff535ed29c000068e41c800072157, 0x7ee1be95dac7ec40dd2957bdadaaf986562218e259c40be1741eb5b6c802736b7d0be0001ebe62dc5c7159c400021dd4be4035ab955a4c78020f46e8e2f862dec04b2dc00257e6e2e219614065000e954a37fbf2e7d4c1c4, 0x77ef5e69e6f26ee80325f9896df82f5ec954d893c0003d48b116000a596acf42550008f008823d20391febd7156fa9e589f0296a95296fd6d49a079e4826ef5dfbd0c402188c9cc217b160117c800fa1fd98a2bc486288ad, 0xa4c3c1782afb5417f1208c7f7008ba0717e2f606f52a792f452aa780cd12c2f03d0c12c00f5f36fd7b004b62161abb5814e000e9952823d208f0088e47faef4b7beac48fedf8d2ad6c5d1164027b01c71008c02903d01414, 0xac7499782afb4c5380041382846552e55bfc6a6dcb83cb2ee8db167638e793c0006548f00894e020049ac2bd8197928594e0005380d32a2688f008823d20391f53fd79627c0a40f828f5c55bbdc400744316f54b51093563, 0x3d0a400014e0165bd52c15b44a4000692bdc9e00023c02208f480e47d4ff5e589f02903deb8ab2dea94a73195c169ed327855f056d114e000ca89a23c02208f480e47d4ff5e589f02903deb8ab10c5bd5294eb4e9e2a2126, 0x2208f480e40297be6836dc869e1ac16f54a02ea240c81e791f53fd79627deb8ab77a07557aacd6c574f420f433386d51c71aada666cdd1e017f125ab7f6f25f885f00053805a3c02208f480e402903cb7aa5520abf5b5a6, 0xa893433136d4f190721eab034dbb5805fa4d055065a316189845628c64e0da9290530cb94c95e24297dfb2a00be000f8d80540001debd72f8f2485da4532000f8d4c530001debbf414565f2a900005380629057a03af223c, 0xc2217d3c5ff1a2538000dd7962bc4fbd77a0e057c2b50be17c003c3d0817c00011d2221a168d1bdf7ba6836d0460011e011047a40723fd0bf016040110008f008823d20391f53fd79627e09bd7156050b7aa529c03805def, 0xba05eb399c37cf66831b128a870c0024638670c0014ed1ba3b10011d2221b1102353ed6711dd002eed0ef9e7268ca868ce2bfb7fd3682300188008e9110c46552bbf77a375e5c14826c3f11023038051ace2302e2d1143fa, 0x1f71b1704d9ab261c7d800047b02ff5b9707965dd1a9016ca89a65529c32dec345d1a3956568e0238801c69110c5bc8caa53bf4fa711de4204333d1741c2f80e1be578ea7d5924d1c733acd3df6261922990c0000e125191, 0x10c3440740c2dea96a21e423277c69b31aeb4f93f20f3bb3864e5e455f668ef800023a44430d101d030f216f232a96bcd414fc83e70d3ebc8506a049a55e77c0011954a574c3d4121800011ec081e79008e9110c02c9a10c, 0x2e4abd5d9dd4190d91a045936901124e1b217919759a2180003684508a0035b84508a000f40ff9463ec0014ec40047488862de46552823d8103c7dd44586344061e76b0308861df3d0bc1805419bacc461d7504600008e91, 0x86873c0700c3cf08a063581f6430aea0f9425047851f55e0f4efac4a8030d9ccdd574b3486000bc84fa70d6f4fc77c002a529c08dfe81481e5bc8cac339e3ec08e9110c3440740c019510f262007128c69835289486464a1, 0x5c05380015d2e461e9090c000047488862de46552e2007053811bfd02843005dfe268ca8d49cf3be550b5d1f04600065ce282f9e8ef800b73957448a540273c0002302903cf214e7fa04710038d22218b791954b511618d1, 0x3cf388aa142a3e5046e8a6cb4ccc52ec53ce00008e9110c08f490d1caa79f4768d594d173c0a54e08072c8a63ce00011886023a474932a1a204cf22a52325bc8614e3ab9546ed5239c29a50e5a6661e7629e70004d26b4d9, 0x792211f28937ce37a1144f3ab9342d2b1000a94b79422a8464b5d1f282375de823d24ca843011d224d219ec58045f19a1218a37f2f6a3c128166114d63aaac4001d39c68f000011d2221811e921a3955951342de4655283d, 0x5bd52919a3e5060a0dd77af60893f41094d85b0934517b1ac8b6001a489a46c632b80b355930e598005a22cc8c26c966000a94b79422a8464b5d1f282375debbf7ae08f4932a10c04748934866ff992ab1224fd2fddec, 0x7d134c4a800200742172b10002430389534d0d84a800d6e2544a800d6e24048000022a94b79422a8464b5d1f282375e5b0f826ef5dfe9110c08f490d1c7aca89a433026791589663ab0885a0b68045f1f43343142d69b8b6, 0x5988c5188000db68ab2a31462002fddec6c02e800011d2221811e921a25bd529542325ae8f9a916d7e6f5142282375e5b0f826efdebbd06544d2198133c995611095be4d72525f8c118488193b6ca2cdfbe1c5621b8228ba, 0x2bcfdd58d37207195cfa8794875726b9c462000a0d5235cef5dfe59666a18be5f8314e7e9bab1001a68a0a860006a6fcdea282375e589f7ae2addebbf7a18f4893f4cb02e9e4d367d8321b0465c52a19a43891be78adc2bd, 0x562cd2013f1224f272c0c816c00011886023a474932a1a204cf22a52325bc8614e3aa2d84aa3112a00008aa52de508aa1192d747ca08dd796c3e09bbd77ef5de869110c08f490d135204cf232a2697e518c022f90019a18a, 0xa9411886023a474932a1a204cf21192de430a71d58459549a0959c477ce70757a10220be3d16c8c5f43340c7966fc69a12a0006ebbd77ef5de84027e2449e4e581908c40059a2826a5e83d777eef46ebcb1570204fdbb, 0x7a06a71e9e712a0e0eae552699672d333d8b008be4007d0628af1218a2fde9bbf60a840dfcb546988f0d9ca46f0e00ef9b016b81eaadf950480abcb250957b49bb5e6b698c250008040c1ec0b407277d14287000eb3429df, 0x654344099e454a464b790c29c754aa16b28547ca0e3d352375e5c1482702143be8668fa5ee659094fddfb0c97f2eccd884a00021808e91047a49950d1026791529192de430a71422d65528f94181104e0a3cb1baef5dfbd7, 0x75e14dd947605a2d800011d2208f4932a10c4d0254e21a204cf22a52325bc8614e3ab955e83bf1baf2e0455239c1d650e3d16a8c5f43347b81bf2cd0a7aba6b530dea6e2d4003194d03405b0b500079c4a82310c04748e92, 0x23a4411e92654344099e4218538250e702200011886023a474932a1a204cf22a52325bc8614e3aa4d0f38950953885ae8ed1ab29a28cbcf59e250a70cb26fd371741c2f805b67367e14a08c7509400065bd868ba3472b76, 0x4808013017880088234867286c1fd4e612843541184eaddfbbdc450b5ac817c46218003c57704d194b39c1d608811860a53c0aa886000034290520008e91151c0a400190319be8128004e8af261c1180054a464b7886, 0x594d14c58cbcf4ff4616787b09c32ca6ebfbb02ff1a939f4fa0e9de4206fcba0e17c012ce1e267ca2295924dc502d4490b5000406e90b5000048080130160444343112b3a0fed0e2ea218001722bb0c6bedd4939438ba895, 0x4fc2d4a60b6afa2d40000dbb02d8003661ce2d4b594274e3b59b141c7a6a7600141baf2e0a413c442d1ac9df4502d4003b90164d073e200710cf2a811d302d6045520eb88a16dfd934d674d5ff16a0032a8e7c400474768d, 0x7962ae0a41381188a16dfd038d6711dff02ee057c2b5d16fe194baa46edecd800054aa894e9e870a2d4000e702404005c09c40ee4088866cc2d40ee981a3464611c28110b4430004fc4d0a657d16c3440000b26839c09010, 0x3536e5c1d75195965dd2694d470e9dc306532a2e31159e0e915917a3cf4ea081fb7bc889f392b7cd2a4258ca0007c6a7222001aaddbbf4a9f3ada56263ce001651de4206fecd2b22f4f94e180002602f103d07aeefdde8dd, 0x1ce044058130200484329d544aa85aa1643e888a6431afb524430001cf024d801377208c6522200039f100cac450b5da359c46328000cb7b039f100c2d1ab28c5b45d1c04d218121b0ee008273016b009a655812ee7605fe, 0xd14e3d9229e65e00080d4d64800018d865d40031057d0d2ac5a86826a2ba97ddfc562000bbb3e5d4002be869c41891a8e82562afafdab100009597abe0000959eab10004d34c57130098c000234ce8c4002a26cd51111000, 0xa348919f582390b4eceae0601571978004303364cb3e000a995dd1c67a000a62a2ceaaa9319bca76ac49a620a930c46f8154cccbc0b32f0004a0de2a216a99e7417230f4681c433a448907c52e074ba86ebcb82904e043f8, 0xce974f5959c8697154a06a747fc002cad1d883115ee768986f8b65001524441bc25099d3333e9d1608b918737346a91341448d2800031b18d04002a2ceb8809a2aa29898c441bc2514ed58b2f43e1a40c81516acc618b3d, 0x30eea91b82045c000aa16b3002152e2f8703a2c428003e34fd2e000c4003c0700c549a59b448bd3da7f506a1d4687c5aaa2a927ff52b4a9ca074c01a59c95c6742bb4306e46c2ca68a771dc3415a6892cc365035b02f7cd0, 0x54502473bb9cea8b90b5891be0300b0152ac4d15514c16a87d319bc4ce99a9dce89e0cc4b95c645c00073aa2ceb027103b965e03c0700c16b5f6189ffcc57bf6001cc457b9ace237688b9e83d71baf2c55c1410b39533ce8, 0x21873c0919cee4088883784a133a224633a33aa2e2ba5c8c3d44a349749a14c6419c997815afa999e2cc9a44799978006405331043112b4392b069562892e7b2f00099c0700cafa999e2c31a1d488f3562b36c012e800, 0x552d8db253a6c600036aa754e00169b41744000fed606f6c00c38d39c3270b82bba40e8400560ac4c01bd80019c04672e752a85acc01a59d090ce50d83fad280700c344ee218d0e7489ce721e0abd37d1f36b000532e0b4a, 0x7aafd9f325f0df4285407a7b6f7c001f1aeef6c006b1bf4fe9df0002a8030eea3401c833102a4d2cda245e9ed3fa81a2b65035b02f7cd0cc419ea4e433b8564dd3636c6000eea0f2a8b4dd12cd9bb578b6331b2f641539eb, 0x37388af753bcc57bc0e35910af8c0062019c038062a4d2cda245e9ed3fa80fe95441e775064e2468e85b1bd07ae375e5c0837388af7549cc57bc0e359050b6b11bbe1190d1ef9214bcfb4be084a12f6054bdf000375e83ec, 0x549a59b448bd3da7f503d07ae375e58ab82904e041b94b988af753bcc57bc0e359050734582b5d16fa40062019c038062a4d2cda245e9ed3fa80b581d34acc8d13a4abd3c1801e09c34787c3a27a0f5c6ebcb15705209c08, 0x827020dcbe94b988a9daf8cc4736f7b5939a003100ce01c031526966d122f4f69fd40d1428b6559aaea1a01ad800f6b9def9a198833d3bc86770ac9bab2c7ad54be580a0000762047d579f4acd5a6d0602000c403380700c, 0x47c8d29016c9ba96966ad36827340062019c038062a4d2cda245e9ed3fa806ebcb8106e51ae22bdd477315ef038d64143be56b7e1fd25ac147e41025a0018806700e018a934b368917a7b4fea07c738a0256080af41ebc14, 0x1688a308a5a000602baba745c0019788681239ddc81145c734a626339a001b5b66c400380657d4fd0c461bdf39a309dfbbd81188af7017c477c5acb6dbde7340000c1860393f0ce6cc7f7101cd30044598ce2934ab1bd9e6, 0x65e735176989cb3880700c544d993f0c32187f52d5ef9a0db53c4080a230a1a4364c61e088b2ea827a107d6293579157d4010c0029f20f3bb50469b3993957957abdb3498c00620d80073115ee6cad65dfbbd82904f11817, 0x662cbaa09e841f58a4d5e455f5013180002202d174e5544d98fe90c01830c0727e0a230a1a4364c61e088b2ea827a107d6293579157d404b4003100c277eef604622bdc05f11df16b2db6f79cd00039e048cec40ee408886, 0x86203abe80b1cf02467011222cc43d37bbc87991f234a9298d2b92925200094d121d44a40017765098c0000c016038676200228ba72aa26cc9f861a5a77eef604622bdc98c0be23be2d65b6def4b4000fe80c01603931911, 0x10ca934b368917a7b4fea02d22f008929651581bdabd60061c69ce186c8684026365f454750ea0007c247b2f0005dc4008000039e04622796375de9e61f88f91a55ea923da5590f804fc4bdbd81d24385483fb5eca00000c, 0xa923d993ac5956ca08712900074e4732800061e18d7dac0c02709704356d562b556ad9f09480077239f100dd811889ace23119024059cdbdd051eb8ab826f41e581c10b0d0143be5b43392d36b6cc7f4060c301c9fa18d7d, 0x46989ea4b8364e4a5aa8e91d2000e9d116aa000e9c892520021a0dd79627deb8ab8635f45e1296f67987e23e46957aa48f695643a0117c7d0485fb3f97b67e4cf8a186c3d800431afa044c38d386c200949e61f88f91a55e, 0x9a0db4748001cf022f7622827051eb8ab796375e840919cee405a5a6d6d98fe80c1860393f431afa73443620549a59b448bd3da7f50169178046f781c6b20a16d62310aef8464341d59147b1116621e9bde2abc87991f34e, 0xd3da7f501690162f1b5b664fc30c748eabdf3407b0e900032da28ce3fa7340600b01d989b6d829f390c628f6a76cc49cb7b4688f87b0003fa0300580e41e77506363468e847b000c41b03113b46b388c750001cf022f70e9, 0x1f0d06f7c148270200e237c457b810359754214000e739a0300580e812ee408a5aafb0c474aa242d394ffe62bdfb000e0eac457b9e83d71baf2c55c14826d6442885000031dc8e781296a1880eafa21b100ce549a59b448b, 0x8565a28d93900004533a229d03d8000bc19ca885a9d936099c7480010c2f073c0919d881dc81101c02c062a4d2cda245e9ed3fa80b49cd10a220de1284ce889335239d08c4ae97230f5f618a5da8885a071ffa5ccf912662, 0x118fe21a02877c96907c9a07ead5ec3fad8a8a2290790f84a52e80046eea81025a00188b1042dbfa6a40e359c477fc0bab55f0fe3459ff001023110ce33a2f2a90e91ed954081b085b7f43aa196b24e69e5ff50d26874800, 0x93483ea087d886d7b154c3692b44758dfad430da0800023395b32a2c458834a62302e231fc4340ce0a12d5ea77c83c58383934fe81fa28c14f6193929320c9c005eac12df593800023395b32a266244711620038d6711817, 0x7f0d055783d07e02804b4e536d3f27b491be30db1af06caac6188d116d73c34a4101400036a414820005a59c624d94002346c6d8c0013459ea6eb53561d6d8c00497a38455ab000d07931a4b4e000534d8b665444d008c6f, 0x9cb0d1513668de178b8c8895ea107480010c214b442b2682f073c0919d881dc8117a0f5ddfbbd1baf2c55c14827023110e9ae27fe7c911663395513664bac9c742db7eef9e288530dc211f2c347d01e46f07a4aebf40bd17, 0x8681e5b346f0ba0fc038e90005dc038070001c00380966a01c001de24e49c0000a196f61a2e8d1ca39f10051d1d0246708610a675dcbb4995889f38877cc1b33b3ed2f6ec89968f05a3a72ae00ae03a4003760223d8781dd, 0xd9824c5f7c0cff478bdce60449383f1445de4d28450a83eaac540f818daa9ff00091a6617700091aa812700002865bd81cf880610518123384308533b0ac9a3b90223a7121f57ce38ea8e738be2f5f0127caa3dab8ce5, 0x8bef8339a858a81f031b554ba000658e30f2cc4a0be7aa317df033fd1e7eda2e8d1ca044038a11b79465820f425506fc990680d562a13e27c001f3d513f632c71b45d1ba39442846ab9b85ce6b27c36e2a0db001adc5c8b9, 0xaa236f2ac2dbfd806759a9b72e0ab8bd3a766f9f28db000f9ea8c5f7c0cfcfd8cb1c6f61a2e8d1cab2b470111ed5c672c34092505988796cc7f61b1ff27c0f64d20fa82974bb8a1d628486de08bd52200d4eb343ac06d800, 0xc7cd48ff800cc398da89a1000d15f6bb205a32dec1edc45a3b46aca31621df304b6ed9d8360e50239e87b270bfceea441a939e4fb1341d1158a0ed8922ee000f8dde27c0005e62018545c7505168a33b126233eaa7df39fb, 0x707b0355907d1ba38f924c596134c5a544e0ec9f39ef5cabeab32d85a84faf032e4ba00355b524240035b89b13600317e25c6edbda8b6e3ff98f1f3723fe0031a625c5edb6f4eab11598f1bb6e3ff8b1b79ff000db5b75e9, 0x8d21ec3d8002036156c000780f28f7383792fb57d15e7dd68d2fa5314a4a23129b000915b9a12707b0355907d1ba38f924c596134c5a544e0ec9f39ef5cabdab32d85a84faf032e492001df9e5493a38f280042541d22b73, 0x8ae780e01552a8774de4dd0f600124b6e76e8290ec6149e000f521d43a0003833a492000456b4d80e0ef536d034dbb586b265baadb9a4513623124bbd780f3de5406542b254d9227d8ec4c686f4bc9ac52c6a8c40dd27ad8, 0x25118ab307952aa803d80048a79596b6d244ec4c686f2f8f95ec4102b22a62ba0c8b6a603f07e001b01c1dea6dacb4456b4034dbb586b24baf01e7bbda0e9144db733ca1ef25a4949e5f0423c97caf61e44102b21b854c61, 0x792fb57d15e7dd68d2fa5325118ab307952aa80d0800114685bb87b0f6000456c07077a9b69ffa0e9144d88c6e6cb734eb4035aad09680c7cdbb586b24baef5e03cf3dcf2a032a15921ef3207e792fb57d15e7dd68d2fa53, 0xc838ad35848a8e444c042149e4acaac27090000f84f549e000069543ba83024234a54afc2400013697a2bc6937892400349691990ff80042541d2288c6e7b01c1dea65adb755b51c7626d2ebbd780f3cf73ca80c1f950ac9, 0xf01e53cf6dcdcdf23c97da1b9dba0a436fba2d0ae4920004564ea0faade03ca542f3ddeeb4c55b01c1dea6da069b76b0d657e5b05f3bf81ed2288c3cacb7349227d8ec4c686f4ec5f1f28ae7c0f62081593f437854a49, 0x596134c5a544e0ecb15be73127bd7b30407b59add2d42d8925279a2090000f851449e000f850f4920031508ac9db01c1df3bf81ee83b73bd5aade03cf3dcf2a032a1592121e4bed5f4924af3eeb4616529928ac759932048, 0x76e7bd049055f5598e32d68941ec0062ad8022b27383be77f2f536d09198f193536dd8f824000c5422b276c07077cefe07ba0e914463733cb7a996b6dcd3ad00d6ab425a031f36ed61ac8d0e643fe12083e8dd1c7c92ea4c, 0xbe6db596dfca0edcd2288c090ddf31e326a2d4c34e3b1361eddebc079e7b9e5406542b26e487e792fb57d15e7dd68d2fa5325118ab307952aa8024000d80e0ef536ea0e915b9eab20fa37471f2498b2c2698b4a89c1d93e7, 0xce0d431e6796c81f800630425b000d6ab6dd8e1a7e246a656304b610f61ec006c0035aaef55f9be6db6fe6260f741db9a451189c4913c805e135d93cf3dca86e482f001ac729eb06be1ec00620d81aaf1508ac9ce0ef55fe, 0x18f0aa1345b2603100062148a560ac000d81aae03e8c752234376c110e375f789e7d9a394b2654a8414ac00020118c8280009006b1562005e2c014383c9d8c1b8eb00f78c5cb638425b02fe6536a6e21b1664c12df9c860b, 0xd1c9302698b4a8997609051344c0000dd75226c638c7000ef5f63b131a97935a5214b1886380082057c0d0b0051ac0ac371c62e5b6019b706d433239a7302e1138c420a9be310a5ca2e21b16096f4dfb370c4000f83600c4, 0x790ec9ed15f244134839212f8f604f24a77af95b8e3172c849c1ec04a43131e1306b631f28b88c12de9bf390cdc635cd0c40019933d98d6ded4305b976c5944c6800c799e5b218d000d89f6122d81aaf1e487ca231c83e8d, 0x6e38c5cb6c0336e0d0ae20189891a99facc831c6063c6df945cba23c174a9bf23d475826cfb402043acb15531800036019b6b697903e514d6296314491807761511e180001c4362c1382dbf0c700006858028d60561d4bec, 0xfb3156200900bdc1e59c9c06858028d618c1b887bc62e5b1c07e2b0ea5e43b27b457c6008b1198903f00001a4880d0b0051ac0ac04d20eea5e43b27d8f69f024a79edcc9097c7b052c1b95f13cef5f2c06593aad509ee, 0xd1ba38be18b4a82f932bd8c48235a9905d039904d877c78c51b7d6c1809985f0000635fc6000017db0355a484a8ec9e53c8596301328be000b2de068d52cb5974b1dac8300000480358a89107ec4cdb7573475569142687e, 0x2065a0b23f536269dd98371835926b27ad2119c1f08b11d8901b800c4cea49403e9db188c18771880f8001f1b0831000620d566d5298c1a518909403e39936a108f018200043ba96e6ba50931d7c9883606ab498b2de0083, 0x358ab1004805ee0f270376db8985807bd600dc0007e10eea5b9b1d7c892b156200900bdc1e59c9c8576001ad5666cb7626c602c1b88d2d60e5b346385d22f883bcf794ef5e4c060dcfb550ac9314fc1f9a142bcfddf759f, 0x3a71081f000014d1473e20773024430852690acb40ce33a3a46dcca7cefb5d968f76988b3b06c2f64cb470cb7b1a356518b10ef98258bc18545ee80ea0a25deb8c3442a1e81bb496964b86f82fc4c8d0b8cacb603ac17800]
private def sub_c_0_5 : List Nat := [0x10b0ae048bc2d039f1000a18545c65bd868ba347285159462f470ce33a4d1dc8111d236dda4cac44f9c43be60d8fb425bb205a0bf0003ebf63dab8ce5092505b32883fb2221b0a214f2371313711482da5e69468d5817800, 0x422850ba0e17c012f1308ac500bf121f57ce38ea8bc7ce6f96032ce2f4122e443105e00080de109000065bd80a2d15da4ca7ce21c363ed6ec7b49f1db0b00bc004091cf880430bc10b0ac050c21d40bcaa0eda7602800086, 0x914fa188d112a1ec3f6b654caeecbabd60138017800863438ba87e00090c6c1fdc1cf143d800196f6346aca317a38ef2112e8385f004bc4c4f84540659c12284183090001c18cb7b1a356518bd1da4348e201b54ed901de, 0x17c0000688e11c00185a3e4cc8be6f08e000b280ea9d5457969dd183b8565031285595c424d7510a8fabed9810c0011b2a97ca214000ea595a3b4881dd20338089342a15c72a8100250b6ff678707965dd02f178aa881202, 0xafb6605f00005e3aaf7cd06db90f2080c016039a2acad22077480ce0235128cd718635f45f20f3ba8335b23455f526e29bb374214428001d57be6836dc879040600b01cd156501da77460ee1bb374ab042dcfb3086047404, 0xb9172d57886000d9990575aa6218005efcc4214000ead220774801105e0380580cbdf341b6e41c8621842b6678b4385f53b379796baabdbc90c6bed9b05e000ee15940c2f8f5aa97ca2f8003c56cc076e2df425137abaa3e, 0xac5661200c4000531948be1820005f366af290ce551a17c002ff1a910c00075690d22338178852990c194e9310c0485f366640f16bc8c148746817800610574f41ca9195e64c27e2b538460800a3372d51243af22f800086, 0x9c33717012e001af8cb8e90004a1564dab3a8f86d800268a9957d17178aa88149a24c34800690d2233b1036664145c5e102405468b924318e1a40aad386377d5eb009c031c00320d220743f0c41be64d66d0818e0017823e, 0x3eab99f39300000348c118000462a24ed3005a8a9d1f28a616bf11800046099940348600b5153a3e46000134595a440ee201b61a40a8e95a70c4975df57b38098624bf8d414068226400034b45768d46fde824fe4c000134, 0xcd04c8001345623a843331196d156568dd1da440ee203ac854993191d73809848c5589f868d9d27c79ac49d8957527349164f39a0980000e074676d823266133313e0004d31006902ab4c618b6b3a46098108327892f6e25, 0x26832da2acad1ba3b103191d73809906902a3a569c3143230c5b59da924602219327c0ea0dcb71aecff401c908800018d8327c000368440880035b8440880009a69103b882462ac4fc346ce93e3cd624ec4aba939a48b279, 0x6622f95894103b8800893418231c6951a16a574f41ca41e80aa25261b45a0985f93201106d86902a3a569c314324baced4916cd4113118a541100006d58c460002cad1da034128b16c000b4690d222d507d26404728f415d, 0x7ce0bc0024b5ca4c00001d231790f308e5a64c28d1ca433642a493211c0001a20326400169972486aeec82a7b2ec0166ce074430c98000bbeaf5800c72e490e705624fc4600051ab3a7292056218e000178ced23a4075086, 0x39483c9f5266cd7d27013e0000a1df4137963755abfac14080fcbf6242f70be44c7b00fc9f0009a0db4470005b4b9c0e644bdedb422000d21a44676200223a8178866622f95884401c032f7885863341b6e41c8623973130, 0x3b8800880e016032f704411d7bc0e359d5c0a311e8a77c2309f0d3662501079ddaa4124a5c9c55f6b8583db7f4fdb051217b8080be4557b011c100006cd7d2f294b0014612e2b5280001e58ddd5da2a09c144b42d4ae9e8, 0xc4504e0a3cb1baf5de869103ba4067620a348dd53172486348115177542f0812db7cefb1f13eb1881a40a8e96a10c55de80d0573d2131525c310000c478b36acc2665a84f8620002036449f000c44375e589f826f5c55bd0, 0x19c02b48e9005f020100c126988a09c14796375debbf7ae074a81116622f9588c416a7a0e520f404369fc3202d0a9b4549a71e3a16dc517ca34a460db18e3acf32d495a310006200d2055a8431433a0aa4a271a40009a408, 0xa08d98c39fdab20bc003b91cf882048ce015a474801d05ef41eb8dd7962ae09c0813f888101341823132ac2dbfa071ace23bfead57c381d166c8b03f87d6fd8a92aa2055d1f6cdaaa49ae93509640dbad700a000ee6048e7, 0x214ff4db383796fa98781d034ef5dfbd77a04d0813dd5b548cfa6260eb0ac45437c501dc2c3f77b01c4be3fb31549462000014ee417e91d20310178000164d0098c12a3559ee8c400002c9a013014ee408e368d8c65704d8, 0x829520fa36c9d836c00690214ff609c147ae2ade5bd0028fa89a42b2990c1948c753aa885aaaa42c87ddb2ff54d719dc4dc1f92ac669159e153c690d2000f5de8195258535fbbe80dc3480009f63859c57b9e62369c63800, 0x36c1ef1b0c729836c5e1029ac0bc0065505e4280a5feb72ff5c1e5936cee8e7bcb7d50b587eab10d04e0a3d7156f40090100164d00980a773a40620d21b62f15520218e1ec68c310fdad9532bbb2eaf5805670f6000db383, 0x406c093e000069f63f65405b83392c0009b135bd51f8001ebd8e5f58b0740001e0222b18d200158ecf128188003486b6a4cabc3d800014ee72a80b2680bc853fd7d4051e83d77962ae0a41385b7f84330fb72e0f2cbba, 0x5e4d0810bc24c31ddccd6d20075dfe202800dca5928a889ad2b3d51be379a4d28280001e5811ab64b0781217b8211f40a54af0743e94b000074853fd796ef5f50a61f90dc963e2242fb5f597c1084f9ec10b13c0f2d0140, 0x7d0f9c9f3d82164c4a94b02a60dc3043783a2481b800c4162da4e4a2a6000ba18e2fb890a910b778548006be330548001025544d01780a25151190256b3c056bea3e4cd574a5800014429f50147faf41ebbcb15705209aaa, 0x7ae2ade5bd0028fa8050c729756c960f07c4485ee3eb2f8f809f10b2637eef64b06c4500006ab0142f1dc93420535817926554074853fd827051eb8ab796f43100147d40450a8c728052ead92c1e0f8890bdc7dafacbe3e0, 0x6e500889d600e4c60117c800fa1fd98a7ef4a081aaf07b2bf5b41dca40dc006abd200748501481eff60a3cb77af5de83ea05e045ec10b7e81ba93be055e0f498eb683b2c021931001aac179342042f0932aa214ff609c14, 0x29756c960f07b92c1f407106e0000e90a7fb04e0a3cb77ef5de83ea05e04488cb00e240df43fb95e1bdee39f7a2fb86f079a57077291310000285e3b926840a6b69005e4988501481e8095501d7fb04ddebbf7aef41f5011, 0x6f8de735940000074853fd77ef5de83ea05e0443706f7eef44388de7f74a2fe5ed2505c60ec371284c40001a0142f1dc93420535b4802f24caa8853fd827051eb8ab796f400a3ea06f7aafc867c4c22b146a86dd8b0988c7, 0x7733583db20b3eef41beb1051ac1b70a87ccfa2d04022160dc0002f21405207aaa4044d0810bc24c029dccd60f634b4801d7d404498b82151aa20e940150000853fd7a0f5c373f70e2fedc10147d4c8020e525eb946f9e0c, 0x2684088501481eaa9010bc24d3583db20188fa9febcb13ef5c55d9f1a5a400ebd0022f99e4bf1414fed7ab6d1d00def49310bae0a0edf3ca58330437c1500000d00a204429f53fd79627deb8ab0280be07aaa4044d05e126, 0x7faf2c4f81481ef5c55bbd7a00bc053b9178aa88120224d3583db20b3e2a1f3c510de5f085e220340dc74067b1d8981b800114429f53fd79627deb8ab02967ddee207ccfa2011742a442cacb4bb418e5b70e8000ee40502f, 0x429f53fd79627c0a40f7ae2addfbd0c40ee6cf8c43babc0543e67921bdf8bfb5eb890dc52355f6b2d536a150000853ea7faf2c4fbd7156052cfc0f77aeff104512f8f9485e24b407ea91aaf4ab6a9b48a80004d0853ea, 0xc9cd91bee6d252000853fd796fb5f73ea7aef25f8bfbc481d1fb15e77a629e83e60de05207aa664027e098ab77e0bc053b95e120ed55ac53adaaa21fda577b4a014b00055dbfb40bf2500001342d135b48126ac691c940e8, 0x214052078e8906a764d2a69ada4294d447faf5c55bea79627d785aa03b04ddebbf7a0045f33c97da1b837bf1314fd1f73f77f640f120742976b2f53a5a56dfc56931bda1975312c6bcc4431a15c4d12f16129114e1ce235a, 0xb1e069d314b0137aafcba01752c3379d415219a2f0a90001bdf010353adfaf60095f2180eb45e2ce1f00480053a0452b8668961781ecb0012d8b58eaed60024003d77a0c4988e6f2960000502f2680dc54320772348b4126, 0x6ccda5ce29120a2784d05a00c01800037268074853ea7faf2c4f81481f04e0a3d7156ef5dfbd0c400bc053b91a42a19016854c49a6b6901d0bc241daa53b4a64d1297cf1443797c108f95f03e87b042d161032a588a95255, 0xc481d0dc523a4aabed35aab58d99b51f7739596f52926fe416fe09d1292a60e85d06e0008501481eb81eeb19268fa9febcb13ef5c55bbd77ef43103b97cefb22897c108f95ec10bc458900d58f3f4b6a91d2455f69ad5255, 0xb4d6895789d0000748501481e0bc05011152c65700373bb795b35a6b44abc1b80006e0bc0510a02903c54bdd1d754d70319268075f53fd79627e09bd7156ef5dfbd0c40ee4088067ccf25f686e0defc4c515e7dcfddfd903, 0x216f26d00a90004280a40f8562761813403afa9febcb13ef5c55bbd77ef41dcb19204f7570006aa6f99e4bedd301bdf898a2bcfbb483fba4b48f1232d0eeabc3a105b4d6aad62926cce704f000268074ee926632b82f2b66, 0x7faf5c55aaf7d4f2c4faf0b55a4069430827051debbf7a1881f3c510de5f0423e57d0f6085a2c2a588a95255b1e069d314b0137aafcb2d740c0b37af90c019a2f009000429f53fd79627deb8ab77a052cfb2c65abd6013f1, 0x7ae2addebbf7a04a157cda5e16aa41a9d0f67f5010097ccf25f686e0defc4c515e15afb9fb3f77f74ac81e24b581d1d29400cb7b498b5e9520240002f2140520780a06f0addc93402227a6b09d152c800e9289b520d4e87b, 0x82b35ed1e9016149b1320c1158a3193836a4a654c15e242cb92f92c06e0008501481e0bc053b90220dc4f0a96400247448382aa74048000140dc0882f13c2a59042b7724d26b6901a44280a40f13b0c00ebea7faf2c4fc13, 0xb560dc0010a7faefde83ea7d0fec37dac252000f40ff5e1270248650004280a40f05e029dc83753b689785a673690c1b8000124280a5ef11c9e00d6436ddac1fecd0521aaf2088501c075f53cb13f04deb8ab05e029dcd44, 0x7c4979b4d8f7d718b0483f1744f83c931000429f53fd79627c0a40f7ae2addedaa6d4da494c027e242de4a550ca0000490a0297bc476439a0075f53fd79627e07bd7156ef41780a06e4a157865b54da9b4929804fc485bc9, 0x5e168ed28b03ac4b2a3d5227c000853ea1360740a40f7faef5dc92855f397480655e159498bf12bc48628be87f697df7624ac61d16fc629ec5c43c92c262001b710a02903dfebcb77af5df53b92f8f24423d8216fb12ae24, 0xc4d8a045140000069b76b0214fa9febcb13e05207bd7156ef5dfe2027c5f1f290bc487e832af0b46a6458383c4d8a04513e000069b76b0214ff5483ea79627c0a40f826f5c55bbf7a1881f895e242fa1fda5f0df890dc065, 0x2bc485f43fb4befb837e240e852ed1da516075896547aa4024001dd8934a02e87aa8e52c0001ad60429f509b7faef5df8142f8211f290bc4963ca01ddce9126938792800000d6b0214fa9febcb13ef5c55814b46a6458383, 0x2140520782f014ee408b195c1362823664451bcd2cd7258002f7dee11c0dc0010a7d4ff5e589f02903e09bd7156ef5dfbd005e029dc8110137bc42cd011c9e320e4303426d4836ed600ddb313127c5c921ce8d20501f898a, 0x6564b00002f014ee40890a7fafa80a3cb81e02748b0fc6c0dc9616b2513966be986ccbc0ce9fd9b202400009d22029dc9342593585e42b2624b000009d224280a40f05e029dc8112d06767c8f69cb35db346f26200004e91, 0x42a4f80056575ca14a58007580ec1d8006ec0d9d789f7a02ae09da77f0d00c813e5c5821ae5ea3ac8572a13e00102ad324426356743608582d732a5ea3ac4f8003ac5504c400134259a47480c12a3559ee92c0004d236698, 0x6621f6082a7fe130bc2e80af16419000ce78862fbe00dc37746bb5316cfcf60877d88045e96bacb5990ab5532169d442b62f3440a98002d6dd89f3b2797a3de468e59432ea8bf87ccf601dc1a2e20f43d5f829617803808, 0x402f1d9fe8f17b8873980a0120d817bb92515c48896b0227741985d0650761b87c0980f2d45f271f2a8459270640012584c0980035b856098001008bdc437a41903f07a1e403833000918190320007a8f89f00e00c892bcc, 0x17a54e75becd1f0474768d31632df01dd9023944685d8926241e3819540cc0000a0125459003605eee494134ae2444b41021d6c640896b2584fb398877ce54c192f93ad7e2f4deabf2d701900010efb06e8cbd1a3962fbe0, 0x20632e54c1324e0000d16e0ce4940002f3badd80d1112505ac050117cefb1e4551242ec9e80ab2f827dee2da7b169df03e868095d7c87ac4d0dc4512b0780eb1bca89005582b000d564449416bce621f10b3f402ed46ec5f, 0xde1b84fbdcb5369df73f6320165fc953c6b8e05738c43782e2e34f0ac0004534b3299a64012a2a60000d6abd1da356518b196f6046858313ac0580b0000f99bb1277a111b472ca75f9d8bdbb21c3a3e5493e0001b9fbbd8, 0x6816a5d71530f589a1b83a0b38d71c38cd0da21be0b0000eb0bb0ae000045dc80a05fa418c8eb204024a89282695c59016806c0c819b76495aac8896b25903e051dd0acf998e92527c5c60ec370fa0e8583d0797051e4d8e, 0x15d20419000758ad0b50006ed02808bd07962ac90ada13ef71f697cb4efa1ec34032095daa87a86e0e81e6b02b18adbcb78d1059c0058ed62560003457ec55c0037649406a07c0ad1cf89fcbd0156fb1f70ae5b4f9ad386f, 0x22ee4050092d60bc9412c81ec641914c95c0d9b303200040875b19d20045dc80a0125ac179282584d0a8d716405a08883606406819a4a6ec158581572cfa356518b196ebea88e5764f9de69ef24a386b31d675cd02d396a, 0x6cd9a5d82f1a44a0b5e8ed1ab29a298b196ebea88e5764f9de69ef24a386b232db4215b134812a6158000cb7b1aaea8be77cc235d7bb205ad17468e559462f473762d6044b8c1d312191c0c880ac0034940128a0cc00690, 0xc4d8c17612b2a61bd7cbe8604158005a1b6ed4ca9800758ab895800796f412516b160fb1fb3e67f21bca9da11600004516b7b8fb5f03e72572027b8df0499a4b68b060e2c0005e45596c4580006ec92b4800a772026ab033, 0x1a5aac2b67310f8859fbb51bb17e75be78227b34768d316f8240d6411a1757cb2d658627172150ac0000d690064045dc80a0125ac1792825903c9a5560660d9b34bb8610ac0c5631a4929bb0567a0f2c5589fb3ecb4338b0, 0x7cefb3479ec78fa34c58cb7c0396b232d65968033df8bd218d0436c83b2a81f8670000bc943b9012d9aba96b022be42ee2e83a85421c6545023c33800d200c808bb9014024b582f2504b207934aac0cc1b366aeb0c215d63, 0xd1a62c65d647b0cb5b605ec5a23c003760dcfddec103d8afd43c8ae59167d960ae000dd808d517a0f2c5586f62427df4257b3e759ae5f911e0014e80a0120d817bb925158cee8d2aac5ac08e7310f8859fa0176a3762f8bd, 0xaac34ab18330310ae181dd06cd9a5dd7553a15833b7611e2b85a0b07c057df3446790c457c1039600c80016b0225c72941d16000347c13764ebc570006ecee40502f1a4026ab011bf17a447bd17cef998ee5283a1e8573d0, 0x635c8338008bef81008bdc439cc2e83d0f20fc03856000f58121e23e6d5819800022ee4050092d60bc9412c81e4d01946c9ae6bf4c0eb2043c0eec2b2a2f581212a3e72a019000022ee4050092d60bc9412c81e4d348032, 0x7f1808a99712dc00125ae12d40035f19e2ce000576918690901c12b7a0f2d87bf82a615c9580015cdd9f015f7cd119e42da206b9dd96947ef2a81caf80bd130a980009819c95800ae3a44b58dd0ad0d21203809819c47800, 0x7f054cba86f7b85c5e4bd17dcfdafc18a0f2fe6730072ec574b996733f8951b9770e14e704b9f2dc000e88703101c00038d69193cbb8008154102daf386da1d47176000fb1e43dc7645d40003d15da46f4167a085a9e5b0f, 0x26903c19691c6d1b272cd735fa618c8eb2043c0eec2bae20cc47a4a6ec2b89596ed1da3565345196ebea88e57b0ec9f3bcd0bc0b5f30e19105c5424af0640020516bd2335cb70380f40f457376495395b36367a0ef5e5b0f, 0xd310ac478ae6ed5c4d7ce5c6c0cb6012c2dcf41e5821066fe0a9ada7b85c74a3ee6b21e7028210002b9bb24a2d60474768d594d1465bafaa2395ec3b27cef342f02d7cc386441715092bcb7000022ee4050092d60bc9412c, 0xee4b5928259a42729af6cd65019bd60484a8f9ca80660000c8161a20cc001021d6045dc80a0125ac179282584d348cd735fa60781dd85623c10c342560e019e20042001dc80905e4a09a16b015a466b8eb2043c0ee811, 0xd2036a8c96886e23c43e2167e8045e83cd1ef1c3e38fb50d64478007724a09a57122240875b198480cca8b20b2823c43e2167e8045e83cd1ef1c3e38fb50d6495800b29b01bb0ae7f00ecafbe678f1183e2dab51a51ac88f, 0xd805ade3c460f22096d12bd28f9dacbe6c0a5c4958007a01bd743e86044ac0016b02221f10a011ba2f5f603f0f3a3465b551caa22445fa3320fc0002f7724a004934ae2444109026320c8b580a023074959ddbcb40424b66, 0x7e85c437084bf054d655512961780380842a4ac0008f05eee4940092695c4889021d6c64196c02d6028089ddbcb407480da2d00fdbb0ae0f4fe095ec52bef61fa1710dc212fc153595544a596e0007c6ad1530001e9bb24a, 0x88c1e4413118288a1ac999c0a534583e80660000480a772c6410833299652ac366042000109021d6c641913405e4a0b5809014ee408d7122223cb70332a25a0d792b0ac0feb28330000f76016b6ec2b83d3f8257b14afbd8, 0x83b0dc1f887c42cfd008bd087a3de3876451681ac821000a741b6c06ec2b85a6522bef99e3c460ecf2188da0450d641f80053ba436003d0acdd85707a1680cf6295f7b02c02f00701085419800d80a77480ae168dd9253c7, 0x9b75ac5e16938e3564c10ec8a43d6ca6365e0fc005594876541980004203c179282d6024053b90233966bb665e07f6accd930e0c80002f2505ac0480a7720449a0320431b2ab0d2ac7a474842b2980601b366aeb5614e833, 0x1e0bc9416b012029dc81107fa4272cd76ccbc0fe8339b261c1f800043a4842ec0bdc0735700c57a03af229dc4003d526966d122f4f69fd400bd56128012029dc81104032dea5633babc0199871a6cc59cd3eafb66cb6218, 0x37277058000d21a46cad1a3d023c0029d065a4348821018af4075e4d2588007aa4d2cda245e9ed3fa80179282d6024053b90220fec916911f55e8433165c60c8c03f0000300700f3babc019b316734faefd7d11e0014e821, 0xd43a8c17aac55e4a00480a772a76f22bd065a474803f11ecc59cd571e07769f57db374390c07bac0864e38b010bb03110206b2188261dcc47a955d03d89222c4620107e001258620c40016e862d417a21405c0c4002b8d49, 0xc40a934b368917a7b4fea01615c69d9b93b82c00000f1a661f4962001c031526966d122f4f69fd40025dc81110bb00100cb3b92a08764521eb6531b2f1600029152067218800021d258800780e018a934b368917a7b4fea0, 0x6d122f4f69fd41a875196baad648b4a35074a8f472ca68a32f52aba07b06862e43c8a984690000420301780e250ee40480a01ecc6aba3e5e00fd5781130f41348da6a1cce556366ab15f6cd9e01a6e15dc2fed2077478692, 0x55803d5780cd244a00480a772044c38d3662ce6ab8f03babc11f504d23a42d3366a1d56270385afa9cddc59b5fc7803115a16034842ec00397b8106ae196f526e0bc95043b2290f5b298d9783f001a4b1000f01c03152696, 0x222c2bec311a43fd8049c6cd439e2a38b3779058000014ee71b00e01e026ac9fd6ccf151c59dbc8348005216cc0fc580004628ba7283f000574f41ca9b20c80000905e029dc82101eabc1f88fc6c0c81080007e0bc1080e, 0xd4faab5490e00092d6e90f001a4b1000f01c031526966d122f4f69fd417bc42cd011d527219dc520438003664fc30ed137bbc83480000f0120bc053b91605c9218f6ab2bc2abcd73002c0003b901403c196360180380482f, 0x3988b573597a988ddfbbd82904c0ba5a21e0001780e01e2c34880a01223d2181d773528199e8018aef480beafb0c5802f004234ab2de4b36f143da0c4808d349620549a59b448bd3da7f506a1d4643b600202d443ec86a5, 0xd4008404bb9b9f48c429dcd800808c000b5b420b490f000cfab05e43cd68a903c521c0000502101e038060b0d2202447a4305eee419af0d202fabec311a47a349011acb7908756323043c42a78d8034800692c4023af7ec0, 0x1e038062a4c41a59b448bd3da7f506a1d462c348e9011e074198be486aed78300afb0c6c99111a46f13310e42c700aad4478a43c8c2a7547a9753ea9d556411a820b05b0042820001a4b1000f01c031526966d122f4f69f, 0x4522c00003a0405a19001d2680840482f014ee40888837888aa229dc6d652d169029920e8c5568143ad53c1ab2b4682d96a2ba72e1ebbf1baf2c3e87a99efa0babdc5c6fb81987c11e000e9cfa0660001080905e029dce92, 0x8de23c0001d0404d01080905e029dc8116405a01d08f2590dcd7c0ad20a9c0c036b2b46aab5713b45a8ae9cb6323ac88bd07aeefdde8ddb441e8eec6f0b70f43ebbb99e379f43e50ba2c093ae20b6002056861602c000034, 0x5540dabcd588159dea09cbd364aa7bc80160000101340420241780a7720442d8d21106f33946caada40608b081416c0001d2684b20508fd205445842b29877493036632d9ab28d20005469194c5544caa08b00013966bb66, 0x39756419c022e84586f127cd44ad9c0ec0007c27d92b0000d115127000f2c6ebe822e5d5ee66a5c6cdc198330010288769bab24600024b21c438000343d2438002aa42c292540192543480001d77254739523856532180c1, 0x4cc87ebe9961d946819e8ed1ab29a28cb0ce64c93c803b033f34e684f20cc001642d13c09380008a5cc6fd561ba461224a8a935661e8330fb008ba1161bd9a895b8d066000ab1c19e046000024afa37e0515d1d92a2a4918, 0x6344f9f382200037e05668cd4e3743e0c044d2d1b82200037f4768d594d14658673273b6401d819f9a7342792560034805b03a0809a0210120bc053b9022220de222160c80b401848f4981b5565543adeec0a1a437c0b024, 0x2a30aca60366cd562bab1922249858022000045dc80a0120741003325902b4805b26808417b202d00601b556ae2c6475902223688eec6f82a3486f82443e3b28d17308a4ade80dd79704d2255987a1f41138cd0da2098af2, 0x660001080905e029dc8116cc88a3788faae600110000420241780a77204410134045a4636319470d991146f11f55cc00200000809a0210120bc053b90220741146c11ec6511238044000101340420241780a773a4019822, 0x2682200e80a772a758cd44aacc8215c30cee4b6404c19ee5b46f85b0000800482f014ee41123806603c2d8f630e088003b9014024112380660315e80ec6c0841781111e6011755782b5f51f3c586343acd85b0004d236319, 0x7189d88b337d0cfb2691315e44f84780077a37e0566a71a9df4415e5834d067800d1da356534519676067e69cd09e4580001be5b6404f0477a3b46aca68a32cec0cfcd39a13c88f00008017822d21a44108093794619880f, 0x2283b33538d22ece19788f000045c611666eca076000045a440e82f110083480210126f28c33101e4d0053b944416eac14caac3aca8968641510690244cc058cb08fafa87c6fa47205028583d077a3748c274a9359c8a0cf, 0x14ee4441bc4454619880f26816eac14caac544759026405a2a20d21be23e544802ac16c000220400bf48691042024de518662028078887724d11105bab0532ab0eb2a2c82a20d202c090cb57d4cc37e0501111e49ec11ad, 0x27c33c003b98565321812d06d5d5b312b0004d00e8d225755ab89511d6444b44801a400215c309084ac001562da23ca64300300da623c51a40009a556ae25458c8eb204445904a8b4477447800045a440ee900400840482f, 0x22ece1978cf000ee40502f01208411691d2016c6f80c0220749602402c4bccb0d28144d010556ae25458c8eb204445973202d1652d14ed3bb1be0a8b043ef41de8dd4767053a0cfa9359dc627622ccdc8a6867d934898af2, 0x1d82919023482a3b00001d2684b0a85560323d0810ec00155e8c1dd1a40002d822d22077480200420241780a7720446f80c2684b2050160484bccb0d225755ab895119ec648132e640558d6d94b450550fd492283b33538d, 0x19e3499880f1d84440c08f1e88d0ee8090000bddc80a01208411691d2016c691111d80819880f19e23ca8a166412687a0002990c00c0369834380c0000400bddc80a01208411691d2016c6933101e33c0e8112544ac0c951, 0x41f28c0c000268c66b5021000024104933bb64c05021030545900180006f00e9dd4694382480901e039e2a0f418c2521b319363ee460210003c088d9304000004d2d9716887800a000ee40502f01208410022d23a400e85b, 0x400264a4a1030444a653e0400009a00a250074048113ba1264a36603179615b1924c080001516400600001d0120440536604124ceede503003190319b3c0280000904124cee81d3781240880a6cd7955e81819a08407944, 0x120289402001e038062af558c245a9e841f25250d956cd438889f76734f95ede4afb66c050000144a00e8090224d01029d544aa8249f78831d2180eb2a3558b44830442900ca4e9ef3b41000002c090cb23e4a337011000, 0x1fe02c9b972024042465e428972ae892e4800d80000997a3fc69d9505e00005e905558d8da620020048daa1643ea69605fda96e09c0e590400000480a01604c0c0369285305a951612a9805000640062186939240600001d, 0x2004a87300358f145261e05e001e2d0eb62c2052000012044c38d38ee23c0036602602f480090225c921c779d03fcda5040200482505b00002810013017a40048113fa0bd531728ee3fe82319b250ac1b41f05e000098d3, 0x9ae6d3101b5d1da35653455358892c62336e5d070be01199cd9fa0182222e3c4180c6028000cb7b0d17468e5012045bb3af118eca0c02d0c91e446000015a400481101604c9a02f64016c47d955c07a07fc6cb251ddc2430, 0xfa348001f0a0a3480000ad220261683719a0ceaba3844433c001343004444e47419a0014fdd002e29000620d5788f115d053e05c46000c40fcb46aca68aa6b1125846588c0ba3305e0000481103a02b4847405e3c044501, 0x3fa348000341e83d00014f3af3607a000015a4404811016216f8e415cd754889808e83b0000cf196f6346aca317a380480ad22047100388307edef3e77cc12c6903301621720e43261754889808e83480050147034876ba7, 0xd8103c760330163d0440f68e869469000aaf35cc00f400032c05691c6c04680a382a85ac76b6693555f3d0ec000b280508cd220bf1b620022d654f9b881e23c520cf1a4f9525191ce6cfe75be71d84d019c6c1e8b81b3559, 0x470d986901311eb80fed591d8000048111e0cca3a0d200002b488cfd248c019a381a404c7a22219e00005691461a4819a386cc0468096bc6c7f4b30d20000281788c1a4375e5b0fc4433dac8cf00002817e9101204469622, 0x1f6362ac8ec0003c07a0881d800251c772ba33c0000ad22024088cf1d80bf1b0f61e034a3a3664700cc079a58ef3a06c033000028678ec05fa44058130200489a0338d823d70238bb43447b000015a47492302680ce36636, 0x6c0000980906602b4881119e360762e461c5047da305357f5a2e8dc44962ff91a11e0480800b1e83d9db4e033a2547a000268c655e84abab1826d42b1ec000688c3bb40855e8f40000cc056910120471b30e19e3b00988f, 0x298380002305c8d1746a9ac4496311e94196f6310038d235ccef4218925069dc2b2990c1db0e0847ab84b892c1425c0000a1d88c00901002602f2aae4067a440481161c33c7d9411b03d0ef53eafa5329d8bc12b75282036, 0x12f1dc7f882000a96ecc771b025c0029d554380410000143b1722ca460d1746a9ac4496311a3346402748811c400e20c0cb7b00cf2a80b0277f6ff88f2340d94eaa25542d44b8492a8380a0c2114f100af88206c002ebd3b, 0x15a44198ec460b9065836104c3867e7a2823c01a80f02c064e90f6bae0280003606602b48809022208781dd8e86005380f5554ee20c30104000088091e11d0d2af012e29c0029d06c0cc0569101204680954300208079a5, 0x14f3685e0e00000119e5539c5395950a700022019c0a26958e6bb19204f18aa16b9b04e41b3a710437c125cd2706893f546afc55a421181600d80031e1875f84100001a0d81b00028a8e96e59a06c0000a40f06600004811, 0x41e274700bc1322740048226f28c700000140cc1b17d06c0000481106c444c047406c00005033012044701b406d1d0a132078d4e01b0000140240888806c6681b0000140cc9a009022c384419a06c8c00ec94a02d9990319]
private def sub_c_0_6 : List Nat := [0x9d03604e8000120441b09d1ec074d2c7706a3fc6c30e83f3641783600004404c741e14047a3199fc3d80003533b1dc7a00006c02748e90928c804eca11d84441a91e9462650109d000220944931d800348009d2325190011, 0x1a6360a248c9360d8000091f6444440352708d0fbca3bc8af4ae9ca25526e66915abc4ac001c72b53849500006da480501406f88007809022274440358ee33cd2cd736aa688d00001fa48048118e8c38a101d34a0bdb3477, 0x6c02804811c6c2740ea300666944bc771fe2740003653a02408c74a023c04e8000120441b0f03bb2874809d1a51d19001d300f1a9c1b405e0d80000906c03c0700c235a474801d9283edb33c5a1c4ae509bc41e8311a4a3, 0x2fa07419de516a34b480ec01c030249f743e8597849355eab2d3495a1c34c6c14491926c1b00006c0284e97d0662d408aa253ba440ede5012aa8690ec0927de20c9326eabe4a8d20000d805690c6c6d01982f1ec07469000, 0x3bc70eb28f60000d80500901604d4e820554274088b592a5ca3b97d2fd7fadcb83cb2041534928608599e9153060490fac039e0772acb8838ac8bd07384284108be51a40007f93764d2484e8000140240883653aa884ee91, 0x3686d7100d20001a5b7b70d042740001d06c04c05e5501402408a9d544081550b513b255531729251de1817d2fc0400942dbfc2190b21fb72cf560383863965dd0d21ed48cd704922a3746d8200015c2edbe722a000db29a, 0xbfc4b0003c50400241b0131f602d9036603a028088cf11f3946c1379244090111a76c532bee65b307988d00001612af2010642946b111a001a40694e51ec0001001d06c04c05809023250fee901a5a60cec771ff3646d800, 0xd205f4bf0fb92804216b66094a69c2d679463609680006d9544e81d0140447e0db6cc3d88d12c7061f83f0000220741b6551f836db30f67ae2ae09c14796375e8020016028d4c447046d88d17d2fc0406387e0fc000be97e, 0x1a7366b12d2262000b7b6678b3968eb3c3cc3aecc12f0011ea01174cf4631e83d777eef46ebc919032000014bfc4b40001d06c02c9a6550120444e87e19645496c74a0244b3d319ab73fa1587e0000801b01301602804811, 0x224c4da4942344680069835e2f21592f2620019097d2144bc98aa254b3959e48226e4c8978004611dcae1727084c80017d0084c58dc8267938a72b2a262000851fd2628c0da4942620019097d215388ecb2a33a9fa3b8ff, 0x29e9385e4ed9fd0dcd663d5f3382bf3e757a1dd8b5b7ad6904a9800d244087594b67853c001b4460ee74932054d4b6b73262960008533c4606d098c824fa4f80017d214cf2411372644c40000a06c4b49602003a04c05809, 0x32f3d4379b43c2b9e552cc0009a4feab70acb2000d305721595c0013952c8c3afc570000360fd6e72c0110120740512c8e83208d6550d2dc34168125a07d8f013716080059347a0f5ddf8dd1b6299b33201ed3947d93e, 0x1904680fb1e2a6504ae14b3684f8a7a4e1f72505e1649db5f9b35db3580fa7003e000d15f3bed7640b443b760d80db2a80b0156e4960110131d0a08cbcf4c64b25737b1a3472934857358b3077a0163e0c03e0c89623c83e, 0x178592769deae15cd759ac1c61903f37b0e8bdd9187e001545f3be6595a39a28cbd1a395253af79a3845701d0120454d1b4949253293668761f8001d3a0c1900002003a0d805934027954050090221fadce582591d096b8b, 0x5f4be2703e7bf0af58a95cb62080003ac584570006c06a77e6f55fcbdad84a98000140d81f65acb2e0c960090264b5c581103b1d0478200164d32ae8d68a32ca0a702341a40fb6f63da085b15c2966d09913e29e9387d93d, 0x2591d03f3d07aeefc6ebcb15627c1026b35d3c9f65a37ccc9437da50400003f0dd7aef400503607d96b2cb832580240992d7160800e80b2699540891a1b61a40fb66641439b78f69cba03410fb27c53d271531793b67f1ac, 0x63336064000041a457263606c04c0580a0120463a07ed31394ceb668ee7f47fcd90fc0032a9ae07c3f32cb839e44b43f07e001a4405d016333f8b442b9fa7f00f87e0019632d0c807c0001b6550140240881d07d9672d383, 0x804fc4895361b60006ebbf7a0fa19a06fb7a468004147963768d8db23436c0011ab72e0c8d000cb3521c168abd24680000b2684b46d8821b600323b3b6315186d800041a441b0130658d8059340120463b97233b2726b366, 0x77e375e58ab5c827d87e360fc550b58c81fe3626c99d9ace718cb662844306d83e4d63f1eae591bce0e79537b76d003f000c6c375e589f7ae2adde80b26804c7f8d89b26766b319204e71b310c29836cd4e3db76d00c811a, 0x738570ae000041a441b00b26804c644d61b0764ae0000290b46d8000fc32da2acad1ba381b013041a4447e5501402408e7acf11d13865913a9bafea30642a731b03261c508fb05ba4416c00020d220d805934027954053d7, 0xd80980b041a443f05b5343207f8d89b2674658090231d34c67a2c80003f0360260834888f0164d0050110b636d186360643207f8d89b2570b919d6cda60a110c2825304101f642a72ced223cc16c000360263206c00b, 0x40040b31d56955e5d38200006749b9acba8510c34840400000503601604c1069111e1f86585b5358d8190c82b83fc6c3669b2430b919d298590a1141cf45b80801212a0280000b2685980f8822dc00190a9cb3b488f3166, 0x2d6074d19e290816e780c338147a18b1eaf20d8000cb68a2d86b85b000028ea934012046ecce86cd4864a14cae25b81b0001b03fc4780a022082ecce86cc9fa908d1afa042b12d2040000478ff1b12300501133ba60aa01d, 0xcf45049a00a0220d953172bb33a1b307eae23206be201d404aff051bc673e1a0360015c4410d70000400fad26429fab10c80010aca669874e1f800035caa4dc6c0ff11e32f3d1412680441006902407ca203633a6b34c154, 0x1d57fadcb8322b964b2000caa32f3d141ae351a18b1eabe3aaff5b97064572c964000a89b349c2b8000478cbcf45049a00a0220d47f8d806c5767407eae2320618d7afd880755fe862144e7ba78680d8000d81fe0d4478cb, 0xc2a33f100c206c001902aaa370c0b2216a785900001003e46cb200043ea729149823646c0015d2e45700549c2c80400fa9c43f2769111b2b80015529dcaa674b90cbcf45049a1ac42c590a6575abf671703009b68628f31e, 0x81432f3d1411be090d6dcd3444e2bf484160590001542825acae01d0263c065e7a268d99903c6b2c531172c4ade0ce7e8df570bf06e0dc0002f09c95c00032f3d1410140240888f06d1dcae97233ba60aa16b03a694ae164, 0xab736888b2a8e85dc0017d2143c0eec74942270da1760005f48500414f208b72303689f63a0881e0668538001393963a0882dc00065e7a28204c7811e8144d0aa16b03a698ae0dc586748a65712c90c5661e2b3237000013, 0xaefd9501840000f46e830070fa3011712fc001e19792f200018de22f20006ebd08680c039be88ac1bc2bbe74c45e00040a197a6e7096a0d0438604365600c29092023fa20b500004a47c8f8004961a034000d6e1a034000, 0x704ab0dd7aef421a4228400f4c21797c057df30aa206fb21e3f77c40046cc360020035b8010020035b8aa1540026bc081bb2486f97807a5e4bf42284024059de81f125cc23e88047e08b349cd42cc003cb1baf41ee171, 0x4180040040a9253886f8012ba59cb99ada422a8658c023e0f7444342400c00080092437c550b3228706620f80817a21d03d154002bf5463822a8004921be5a800d7ea8c704008009af022490df166558e08010e65fa1d001, 0x2638da742d22e5246fb0b300007c6f8042a85ac0ed1b5386068ee4738e7999dd98b0573f3923b2822a80017d2140127c8a7544d998dd442ec6699e17713938a6bb198e8754e29111e9028124b46424e1562d24fd474ad001, 0x3e71f2ad5241ba3b46aca68a32d756784e19e826659c911c21026e7280c32364704e228b3c75bd38c4b5027000744d016a0007a907167000c84be90a538901c5d5d9d056cc38d9000c84be90a53aa8952a1fa3aa712038b, 0x2e43640000103ec84f351d78ab4af20131662a89797d21413280b1b1a11d06c80000207cbe84cbc8b4a6c04c0000040981f6422a8978df2fa428020d9a3b660fb1c71d724813c9e35d46cd4941c8ec619dd2eb048ec26000, 0x4e09c000df93c6ba8f9a928391d8c33ba5d6091d9670004f8be90a008e2d16a7d9252089880000207d9081321479a8ea9c1b2cf0da1319049f46c80000204cbe90a03ec84f351d538e2de2ad2bc80106cb2a9acb82d34d9, 0xafd262e79d84199a6a321c4f39a0020002fa42802001caa04c0fb211544bc598d927c09c263666369fa3a55d35c3418c8ebb35404a09d537a59c008001b20040981f166c845512f2fa4280216f262a728ed983ec71c75967, 0x4e00065e7a2820d8098f023c4d00229d544125a31542d6074e914c2b95c4b221686278a7200400032f3d14106c04c7811e8144d1a2acad1ba38050090223734c4e535e2f215b66ae20cc411d51be09000c94b9a4e14e321, 0x6437364c57eb9e830ec546cd28713ce68008000020cbcf45041b0131e047a05134014044aa16b2b809c1984c1be0934d9a2270b4a7407e74e9fae6cb5afd518581569080100001d2d60cd6631e3c5664260002695c51714c, 0x1800029159d2ba43a741cb1a00015140a2e61fa7469b0fc00152aa22e69127407e00127a3a15406c0009a0cb68ab2b46e8e01402408941cf40da050131e0478026989ca6bc248bc856d9ab88331047546f8240032509c29c, 0x4d136edf8d9000338198ce000044048048e8550b581319a5709a00a04e0cceab0e4d0aaa0f0368603018f216a8c300002a206604e0501d19602808824d361f8d12d2538c850fce89b8340ae9a677047c6068807448219830, 0x6122d5c2c946364380069226e3ae184822695588517d9acca8cec77214000088090091d0b5954268028098cd2b8300671d54d0370121a25a499a6e0c000004404c742a85acae3a41b2370000110131d00e934014755661e2, 0x2e4c7a4a9763c42cc002aa42d470bb000d252089be1554aa88738eb8604d0978da8ee5c8ce9872c807d661ac3c565e6dc314e75e4b38005a487ddc5c69b8590001d51cfa4887492a2f0c0978003aa39073e92640a9a96df6, 0xb6765c61b39af25d8001d51ce5f63b9194fa59cb7000d240058f2cc3c565cb380016b20907ca11e04444411e166000850e7d244de18482269855512aa1673e45396e1b429c0069226f0c2410e73ab855529672fa2ce3b81f, 0x9f22704e00050d286a968ed1a9b4bc0008612089a177ae25e0bb800caa5e250d1b35c5e0005523bc5e0006551d70c24111eb2c1d4d768ed1ab29a2ca1cf06f9382b2cb26fcbd3e52ee003494823c8ca88c8eb860b31ac1e2, 0x2ee6a723b3b7299a724395c8c810bc4da2845060a4131391867fb6c138003490eb861208ea8e71baf2c4fbd7156f409a2a52329f4702022ce5d84e17935391dca669c90e57232f856b6b84e000a775c6a91790010c241134, 0x185085872aa06c4de3b9a5bfc73c0200011e04404c74268028eab0e5542d41b0eb26e2723b96854c694b201f35836453800d244d2414301d64dc850e73aa29c5a95d4042ccb712f1b51dcb7b2a2ec37c0fad25390334eb30, 0xbfd0b6dc9cf70707610e59774841089741c2f8025e261158a01b429125220169b17652052683c856f95e9836001a3b468cb7b0b28c5a112e8385f004b4210c0758482d0f65e9836000028048110091d0aa0c014f88075051, 0x3ba400481106c1209b8b392b28d57a9d54524ef2892001a400483c94327955048001a440ee90268024089dd3781264a3666413784cb191793681e000015880288ead22077480cb7b0d17468e559462f4700902395408086, 0x8e82480012f2fa074ea8e7197a4a491319044de3a477cf46774c092001a440ee90196028048111d4248a0e7a18195408012bfd6e5c1e5922a1264a36609537825000d22077480091e00d48f0499472510132013230000691, 0x595a374700a012128be89221c3045e2aa2048084e0d9967284856553bd36b3c23937c9c32c97a422f944900003ba489a1261d924e712af2fac24850001965073d5711b20009797d03a754738cbd24248b41afcf51c24127d, 0xe4985e168a2e01c000040142486717dd23a4009848860540048c103a4d065bd892728555049a2e5a03383d0ac1e9bb5510bcf9df317101001d0a80700002804c2186e1441d0670ce000de0ec1820000269103ba409a345, 0x9324a4a3200ac0000e934012044ee926092c664a5e56cc0200029a68ba37106224b0ed3118070004d005009009a474801d12404c6717d18201ca08d91e053218049a7c0f002000008028490ce2fa04f48691268122180eb, 0xac19c781decaa1580001d26802408849ab72518cb669bc19c0001d008a689a68d0140261594c8600232a8130ac779948029b580c814920ac0012580200400165e20c44ff92c2d60044896b8020010c00e809caa04cef693, 0x268d156568dd1c028851bccf1954098364e05f497e591784084e92206c00128ad2992488000920220240e8568e80114d134d1a02824c946ccc826f3199b42f28b8d9004428006902fb45c6c8003ba77b2a89200032ca0e7a, 0x2fb1d33d1418605321583626936878655026ca49938bc063be493105541a40fc945d69396650ea8b6c5d21080940000e804535a340500902215a3a036094008be8360010c00503c02612b4992f0940000880903a15a3a004, 0xad4f87529d5450b4fb80200007465941cf54f94eaa25547dc978130ac00004ca193caa8250008605300e80453432f4680a0120440117d8e99e825319205249904945447dc09b29c06008000cb0220240e804535a3405002, 0xe4d004908942129550eba2e4bcb4013244091274f75996cc1b0000040d80500400e4d065941cf415a9d8671784087812203e9388410800003484108001a48a29855995708400006c0740229a196028a6430004128a0e7a, 0x2892324d8360000240580ad247346081d018038078f0093251b350e78a4ac0200001401003a3036800801000014010039341960240881d0040d8bec742839e8338f00264c9c588f1dec400fa4e63d5f8010000040d805004, 0x1603c048118e8c38d2c7712e3fc1b000015a48e680b01c03c0481103a304020363bb24e50aac55ea75510b543f2546c0d3ccaa5ebe8040000100480b015a48e68c103a0300700f0928d24a4a11f7439e2a0c41f28c6c0d3, 0x19e694248350000280140882705004811d2403c059cd0080d81bdeec45a441a814038d6447c774b4574020001bbb14423f412e0000500902232c0169201e02ce6804d220db3d0f006b1dc679a509200800004d2202b491cd, 0x26802433c94856531b34da588c64338000140d46740a1e0220888040120463b8cf2ba5cd4eaa2092e4da3154460532e084c0484e10fa9c93a0f00000423da441e17d03a19c2494ca7c0d8000f0110444020090223001ac77, 0xcd3489c6870229a22e13ce58a47dd1cc704e0006f804268008a65cdab75f8811c1a8c300001111103c00503519c0da0500426800808867461a60d7ce51790ac6b9791be09000dcd5395f6bf5cf47619c000881e012488804, 0x7f2fdcd88c97660d4000042680086ebcb13ef5c55c1477a028048112222207811e06b028670360792f0339542d6074ae23004e1306f8245a44e0d129c642301d3ac49d0a758c95d2e66b561d5ba17372423206e871c7c8f5, 0x4b909a00a81002408ba7aea36c1b15d2e40800f9ac3c4c7a8f21638033ea13b60780000500281036c09e9111eb9002134012598100fb5c059010000004b93488090231de740d806c0032abd707c9ac7e3ec7dc55f2c872, 0x7800004aa26cc9f87d9fdac40f00001303ba44478025c85acaa00426802a040090225701e14c69436c1f01f0411dc1b0ff1b032010000026574b90200400000e96b2a878a18d7ea3c7001f000008550b595c0260774888f, 0x235009f8912a6c19c00431008530010dd79627deb8ab77aa75552160a56eda0190235009f89127936f026000862010a657d1a20d8ce89555487d0b54907c00009e9111e0280481003eb494e57d0780d8ae972a4487ece8fb, 0x79627deb8ab014b32dc43129823c9a408826f402954939160ab10670e05f2002267efa0081b0d948148001812d65506ebbd7aefd089333108f269a5360f4fb03e1904f71b8380003025acaa0dd79627deb8ab77b6eda0190, 0x7ae2ac052ccb705532a80477aefc29102a8b6b590070d8b008be33431457b2d535a6e2953e07d6811b82900004e0800980403a0d8ce95d0125acc0e3d0781307065507c1a4d19acd22044679449084406c0fb024788010dd, 0x18619c1082100009c0981d078027488112d6080c0e3d09833ca20d80140f8092cccaa1a4d18042680081b15d33a6b070484220148e04f0042904e46650a40001381303a0f01b1ac2d6080c0e3d0980f8091e2004375e589f, 0x3ba4447821a804300481119e3617215401502209c1477a77dcf91a8045d1f8a877b04486f43608f4d9ea845cdaa042900001400a04413013292fc608276130000270418f4c081d2d604c020020140f01f01259813029366, 0xd9813820c7a5ac013cb1ba6040481dd220446784c3beb90aa004269051debbf7aef40051037ef2960006e0a6f85fa11266657e0c5360f518849dec6b37e632a830ce000b58021baf2c4fbd7156d9813820c7a606dd813, 0x6c56c1195d2e44306d96664007d4985200009c1063d2d6009e58dd3020240ee9102233c261df02636010ae42a9955debbf7aef400536621814833be02eaf7031bc97dcf56113f13141519a1b3cb396a9bb806f0a0b36852, 0xce270380700005045a9a9d2407f23a1f53846d9db181a6ca4380700015264e9100e0000b595442c78a9706700004c5a804554028014081b66c03180004209c1063d0260774888f004b90b58040150200481119e3ec6c052, 0x7a91288400004413813004075726910421495103601423cb929d008081550630e0c82ce13476c6745aae02c806c11e3d2d6375df8092345d0184d31bd08c35bd10d60000901b03e6752dae03589cd664db0360000e813, 0x178d58091e2078000010dd022d9b2943b0420001381303ba44478025c85acaa004268375e589f7ae2addf80a0406071e8210a4a75512aa16a0d9db17233a18c38320b396ed7016403eb30f1216b701ac4238a2e94d59a020, 0x15021e83d70e4fdc81ca404325348ae48680e02a354792fd008a509ca04cfe8fb2aefe4d8bd5078574d9b7815b81c588b250511f378bb078000138130120081a82009328c698041c00464a6b6a42b90a603cd306bd1a03e, 0x2601005408826375ebbd0012045f63d52aef99e4afa0e4fe437bf4092fdcd89039480864a1fdd22b9067e989cb0d09e0380a8941aa03c33a6cc23378c0e2c94144775cc4c1e00004f95401035040124048a51bafb1f3413, 0x4e0d41065acaa295e583c7daf9ddebbf242f946f03e0260106e809022a98b92430a43ee4a366877381dd8660d600009804014025550639244bc4e13e0a4000010dd015a45724345fa1541f00004f96b2a8a5cb20081a820, 0x77e024088a5078485f697c7caf9c6f03e0d619a5ec94a5a3fc6993d545672e043b0f80f00000204e0d41065acaa295e583c7daf9ddebbf242f946f03e0260106e809022d999043b7761483e8661f6e16518d376c19800002, 0x8138350400455103ed22b927283e00009c318045540086ebf17d0ef6288350419544b83c14c04c9a00a8100240885225e5a0bee9886e0f81da6207c000ea8e7d252089ba7d2640f800027cb40081a820027955e5bbd, 0x1380f80000204e0d4106551ba25c1e0a601502209bd77a0025f8bf47d1001fb90307d29033021042000048270260f87d80212e0f06ebf16680d41065514c0109a00a023250fee915c823f4c4e58690ac1c571c4020864066, 0x8681305e42b06014eba3f894ad741f000004f41eb8dd042f24babe020609f2a897078ef5dfbe5422f9cbe3d806a080530130084d005408827051e5809022d999043b08729429c4c5f33798ccda1790acce836a2f2486d93e, 0x42f25f2be72ea845f03e807ca88248638778f478c4c4b8154be8303f023c2907dc06080000027a0f5c6e8217925d5f0103796fb1f13eb7d05f1ec02706a0832a8970782980213401502209c140120441f494d22b9067e98, 0x4e122f2c30842369fc168d150ddc783b0a6f81fb903042000022aa01404c3192f04e0015129d0220241047400425c054082fa36f115e50e90841080000425c0200a81104c6ebbd77ef5de800902209c1e6550260d453020, 0xbcb0c249d3b1b4fe03d320d14e3c1e3f78001b9fa3e87ca5352b9991080f8138003a12f81f00004002801408826375ebbd00121c481be89445c41e000008aa95129d02202410474d224d00500281104e0a3cb1baf5de8021, 0x1325190020942028240088602f06c8ce1663800400002202410474d2201005002810a755102104e5f4670db16a122f293792725557821000011552a253a044048208e9a44010dd79627c05408827051debbf7aef4013848, 0x9280232a82783a0f1089747d01bb293f794840c0400000409f2ae91013250104a1828f2c6ebd77a002b2ce5a706840be3c97b05d421be07d040ca6ca533214c1e03c000400e842c0780032a8971ba2945365a04e00002691, 0x4075726910233a23bcbc07c000b59540084d00157e4767068f03c0000080401d5c9a44100092a9284020130c629c10800040008048118e9a440455218324f2a875010000088090411d34880a005022098dd7aef4010ca1, 0x950c1550213014ef488dc1be009720a70484d1908eb014b4aaea660790281f1a65380443f2a243e3420f1682bb8388a034335021e8038061809f405d086002108380e77de138340680001a2170680001000901055250aa2, 0x2d64d06ebbf014044538dc81437c1207e344c856929c43f574682661aa6681e03e2ba698c160ea164501a0438660eaf40f8936121f33e87ce5d0301e39960d00000a0050206ebd00ba0eef4848000024100082a807650804, 0x74e0d801000014020ea802811889dfbbdc4005f11b5985a3386969000802408c741e82234c020000028048200105500eca15440841a0ce06c69404000008080041540950c004ca1554084c053b83c5a075aa200407572691, 0x254fa17c8a5548590fcab0220001a8cbcf402800002636024000021a8020000029e20100002003a008010000120234801100425c051d5c410231108b830375dfbbd02ef5cdc3c92eafa0fc07d00834b11b5985a334671a5, 0x1004808004a94b59542df47ca08dd77ad1805b2a905954a342f0d3a08d1b6f9099699a4027e251e9b035000744d583400191d661e2b70084000020160400914604000002009010009a300b904b91181415340bc6d810, 0xcb396b2bd70aa2f9c1f000caa36c96c08b72455c1e59078000020093ab8806dbab06c000040090085500896b68c0295296fa3e604a0e3d7aeef46ebcb1575944fdbb0400841a0357299a5cab8acd0469c4c027e244a9b035, 0xd244d348a300730cc2500000432dec345d1a3972ad73595a38099ca71c456edbe710e1b33b3ed6ec2b8bdbb21c20b65328f8fa14d6dc4e0900032aeab811a3b46aca19662eb9bd807c456eddb97ce62443be611a10c00655, 0x93a87cad51f96b371902e0a376759484c00009e098dd7aef432ce5a5f0be8babe88980c02500000404ce538e01720b2ae91d1da35a28cb1caf602465aae0f9c71d5167f17c5ee8f822f823e47151f29c2503912d08c24000, 0x487360b59540172089a655abf5d41b03c086121e83d71baf2c5589f0941303481f13ba07411a385ee91661e24e7961d1c849b73c17c8ee5c090527c3eb856f9c90480000080401339490cb595471c02c9a3215a4a72453b8, 0x580001287f05400014bc479f01b113febfd6e50a8290004441482c806595e1113cb4448711611060a81480022258c26e21d83b084384f7600a48304e75aea04082e7a444c90e5a782448148000080200480268c04f48ce8, 0xc7a04ce5243d23361c700b9044d01b02906105a1182c05c07d66273ad40a40000202672921b8e0164d16929c914ee24ecdc2b40b8000027a202e41134027a44812e00b016a5063f89ea796a325bd57e45d357d0570cb302a, 0x486e38ea82c09aa72454d55bcdf11b84d000f55e88971ba02c9a6550d3a08d18b75130e42685a09a000f84f309a000059340260b80facc4e75a81600000401004808282f5c6ebf17925d06f402224f6038897828f2ddeb46, 0x8c90584884d0007c6bd84d00001004808d233602414181104de58dd68d8f4c08139d072805b348045d0a69121bc6c72c3d1d98fac1484d85a6c19b622554d645a5ff09c17c148002035f0270000045d06f408826efc099ca, 0x9a754164a6204b81310578401501c30a09cd31c0378b3981d903fca61505b3966cf7a09bb82900074e7484e000008020080125059997c24255dde98a804fa1a302781002e41013d238806dc2d360cdb1160107013749960, 0x9a00018de609a000020090105060434602661cae80b1b66c19b54155412000002012010046919b05acaa346026e3805c82cab3a1219ca0905071ebd07aeefdde8dd8270204b829cb396999c022f9001f418a243145fb903, 0xb29e1186a00a0000100801202c0995baf2e389a691642b494e3b89b8c5c27800008024046919b050604413828f2c6eb46c7a604b5813017954ea82c204b82ce04d64010438435a82a1cb33340d3a0b2d36f09c001e184d, 0x8024040022d6551a300b90404f2a95b09e1a40f9a385ee9166484a163b8240000080200100968d954149a602661cb915dd23361c700b904505eb8dd828120ea84eac35e4ad84f0d207f409a385eab566484a163f56a3f7, 0xb9e06c00004010024016919b05acaa346026e3805c82caa0a4ae97230e016afd750860d81e0480981a40f81bd0468e17ba44e6dbe4204ecb19687705b7a0efe09a415f23c6e24a66f801400134d30550b59a37493c027000, 0x3fa06179e2672a7ae7cc42200a400004012008041d5282375e589f68c09e043d715704e0a3bfc7a02e41134caa59c00c2f5987880ddb892e1a74136fcb4cd0ba2871bc0a6313d198a1680d8003d4878148003c4c7990a9c, 0x3950200d8db36001400004012020011411baf2c4fc087ae2ae09c147a0d1b1e9812d602e411d50e006ea0bf8d17a5014a9c91412323b94676c6230ae76d96b80d8000050bcf14c409000002009010008a0bcb68c02e41013, 0xd233966f2e40227780d8000080240434601404c05e912a85ac088359b001473c090475d4e51812838f59b086360375e5c1482702155622168d64efa2800a000040040125acaa34602602f48cd800a2f0b442b2b8764a0a43, 0x2dea9748bb95c88c346b45196a6b100e57b18881c25882fa501480fbdce3886028832ef85147dc140b5fd3b2880ebc140000052099547005200004009009a45a300b2680280281b6540827123000a00004009008d1805655, 0x9c2f09d0520a97e6b42b342a736fdc2026a13000107adf57c2e054000744ce05200032da2c709c43142700000802749620c440dcfa81447013000008d24375e5c14826c3f11037bdcd640a01c1182d11461106a00001008, 0xd2cda245e9ed3fa821a278c87b004d04ebde2f09d0529a0152fcd683ac73665420bf84d81300001001004802d1ab28c58cb68ba4b1000f01c031526966d122f4f69fd410d1bb3afaa2ec9f39ef099aaf60125bdf90e6809b, 0xd2403c05e200700d4133fdaeacc6a057948612c0000800403dc716f54a4320cc34d1da35650cb316f602633f8bf045f00260971d63e0a104c000040040120082633f8205d043be74039cc1368d59462f4962001e038062a4, 0x9c0000480800803c0598034b57e822f0098000048020100134884b9cb379dcae4460a6b1002f00e0e20bd73caa1324100f06ebc00a5daa0861c258008e11045e04c001a441404b268caa7104b000010048080505bd52e91, 0x16817c218000080240442d10c10eaf8430000080404b2a9a45dcae4460a6b1002f00e0e21084c9040364f10209c04c6db8e4054fa11d410f0138000090100102618058757d9053234abc28204e0000342700d0004ccff49e, 0x103397869171d8801c1a5832550b59802b84d002bd07ae376046220ab431e32686402305259c5b6201f39758fe411f00580001a7413500aa00002009011a466c0ce087b000a0eac457f411c14826d64e508cbfe6c155228, 0x9832ecaa1d593c2f0d12d253922990db1b301dedbe340ba3e82f8003e12182e8000050bcf14c10b8000010040120234880509d36025954c403381c4350868b8c01a581357e742433941606142101a151618410b000001004, 0x93c4085e134d22e38d2af084743034e81d041551206309a0a83360b5dab51cedfa0540000138e12e375dfbd065220015598b88c288e06f9aafa03300017218d8560b7b0e742f6510c60035b8a00c6000020090100080296b, 0x9c85598c123a8a784318000040200200900a12cb5c820b05525de9109d360ea80d586c802e0df30157d1749e2042f01c4358430582085477e3747c05f048694154e84860a8000020100104bbd72a80141c42101ab0d90482, 0x241240a1beaf15c50cbef0365e69b0d4000048021bec80810bc9044d002e9171c69674243a181a740e82cbce8f2e395cb79a1090632daae2fbe07c2468db7b8c73384dabdfb61451ca1c840cc0000133b1bf208b5cc1]
private def sub_c_0_7 : List Nat := [0xa12cb5c820b05525de9109d360ea80d586c802e0df30157d1749e2042f09a02a0cd028121a25a4a7190cb5d3a71c354c10d73a0b99a635b432915f7228106724353c39f4283bf1bb0e02f82a0000920569b9789128606b, 0x3ab2ee4f0bc2040a809a0209e07e17acc3c5266df9559b60a80000401204f48cd805d3a0b918709e13c00002008020048050b12ee4104b2a9a44274d83ab2780696b586c802e02a2ba80a7440a397a6c1500000802001009, 0x8048040100142596b2a9a44274d8055a480780e016030e6e2071c694d122e3000e274409abee921ac21486729002735e08f9dc4089be152b9acd082aeace3390540000400900800b4880509d3602596b2a84d241058, 0x5201c0001d09841c4001f0a1a1c000002008024044bb71c4d2784db4d19c8eaaa6064ee0360001be2c13b2777aa198000040120200116f0b00825d80b6544d0b5954d230bdac1e2b7f264f99e04d136c2f80054a46561858, 0x11a440284b2a85ac1516f0b002c098206548c02f81f818a968f981c8ee5334b95cd120a454840cc1b09a4f0c8d9225db8e7a0f5c6ebcb82904c13af813ec3eb29d55a527934421404a1ddc3e81f4a98babdc0e01c56823c, 0x932d34360cb2877ef05b787239b015000008f41eb8dd7962ad7c09fb761b0000020100142582a0be5bc2c16b2a8a968f981c8ee5334b95cd007e4540c1be0811800b65520809e91908198360701995b5f386600000804804, 0x636550b5c9a0e6000020020100240648297619a3813483cf19554d6587408b782434a99e7407000000a410bc2d154c330000100080284b2a85ac152a52de1628fe5530217c6fe4772992334b95c8d9a0331aa068558b6df9, 0x70c84efd07a0534060b8530f80000100800804d184822a85aecd15c2dec824b67240413c3d00068ab2b46e8ecf192138078000010048080052ec064822686f0334700e0c802c2c30e603438000d2475726e366323ae6c470, 0x39f05dfe8234d29ab3e3756df981cab96cbf9850907d0000080400900922a4142fd232ecf129c8e1310b407d00002404004196f61a2acad1ba3b488df0195da5da300e19573c01f0f09c1ca659c8e455371a939f918455f8, 0xff2ed181e25381726c5bf933728b41d5598b490ca68ad6ee02e000bfa21b6007f00000a4142f64143a6087e0000080200901002c0282a0f9957472cacf1a35a2a70cb2274a326e22a04f48d010fb880038eaaed7f41c5fe, 0x2002002103200c059a640038d148a908208001682d220040800c859044708000000a1796c2ab2643e8000040200200900a0a83e42f68ab2b46e8ed2395405813cf04d24138e4e19648aa6e13a51a4507d2a85ac3f59a, 0x126f09407d85e32da2e9110220a4169201e203102670740e041886a020a219a3818a05321def11c21c00002905a4865b4500e3aa19def18a23b2188600002402008d226002f9a5b353827450e600a6803d99c4575d8f883, 0xa0201c6143507f3a1fe95d30f08eb0868b1a106cd10c65d03ac822410600001004010027496200702000700f0fb0bc65b45d22a94b782881947c86436663502bcabb08a05260c99b1b7bce013a11d3c3218c511000001004, 0x1e03933af04cc8fab09879c138606083000008041bc2501f617c820cc1fa402c355485a54087000008041bc2501f6178871072083307eaa720161aaa1060000100401002443928379a474900f01d881c72674cc0e041888, 0x53575c1b814074000010040120200780e0f9a4b100381001f6178cb68ba44b785fb34220143311022081d57986605062defc8623814000010024022f047d584c3ce09c30303e0000540143e05c1061700000401202041887, 0xd1a8c31058b69296311882000024941bcd2221f4900f01c99d3307c0500e8038689d061c1400000401004009ac27a03e620070e3b488071850d41fce87fb08c3458d0836688632e81d6411206800002402008d254066c180, 0x55a61e425d11100034892805037c066680cc2083801602a99d330681040003407c0d000001004012022416910d05bc2c59a8e0cc5fed790d000002009d23360418680d00000480800861d98b299c166970320b2c20c00345, 0xbd25a9bae3112a0009a2689b824c000020100100480b90404f488889768c0ecc700f460439e68c8ee544780000802404002977208ecc702d65509a1460fd3a03990c01a1cc0000201322805c82026080085fd85ea68ecce8, 0x387439e2cc41340020bc212a825800002010024022ca00a0a82e082d1ad17476784e19672a9154dc27447a6a4d39f009b8e486729dc48a01720b48cbb539274fb15a3cc24c5e08133b278242b72a99a03c0e172a22a3ae47, 0xd1ba3815005d221704165501604f3c270cb24553709d11e7284ae200400403fdfd071b014d3abbfd360e78967fa268501c3a7caa90b21f1941700000285f22a41320a1cf16620a00000080400485e2764548217820615d3b, 0xcaba3965678d1ad153865913a9b88a80b196f6348cbb4601cc3c64672822b23df835273dc307a4277e814c179b014c39800010008020095388c25dc8a01720809e9128c1cc244d8394204eaa6809e1cc00009008021a2aca, 0x68ab2b46e8ecaa02f3c270cb29b84e8730201fc3d0a03861cc000090080232ae8e5959e346b454e19644ea6e22a04c05e91c400800807fbfa2201c0a0534eace559a9b05ac1ec177fa26a9f2aa42c87c6507a00002002009, 0x12a000040040120fe744d88126963808f000024040dd796c3d7269101e0d41baa50280fc44000d241c04387a0000a802e910b81cc1466acbc1a1180700b800039a66050030330df2518800b3484cf8883429a0d000004004, 0x172089a6550eb5481001002436e16cd885e1f64502338490ce51b017840b49c84c1c5c011800004010048080b8375e5b0f5c80a802e912501eb106220aa998444820cc21c0b2670f823d5296f0b16688602966253a04d79, 0x828efdebbd0843278068bc20480a384d609eb48b7c0c39d370c0bb8c8ea99ca318d3b9a72405072b09f232f80d8a1dc50fa7a36f536050000010048080052ee4142f3c41f64c9f33807824f5451420000200201202009b8e, 0x8e008c00002008027488050541706ebcb5c954987895caa02c09875268e38118a103f2294e0503aa7d8194d893aca9534d6ce401400009004020026915c8375e5b0f04754805e550ea2840fa9c1bf2ec09b8e9044d013c13, 0x1baf4009b8e269956c54b355440901693a3340ca8bc5082ac2042d2c0e2d34e993ca520276be07cc3ddf66684ec170000bc102264190000040264101d8e00a45e0811ed2481500000402e4165503a02aa90759272cf48081, 0x40100400997602e411340260774817d0643926f63daea1b249102d2654491095000438a586c0000240200897608c0980b0545f42e10e6416502e0000040240200801720a5d8230540c81381d2fba407243b03e6586fc13, 0x5dc260528000059009a00503b369e58dd77ef42414c87d05d5ee06f1316dd770a5000010048080052286ebbf7a12ee4113400a074eaad29242f0814e286e944914dc0ee5c2dbcc80defa05100001202c9a0133b33884c800, 0x3a6d128b3c29e2f1552029b50ddc217214a546649e614c3c97c2ed7ef9625907208ebcdc04190c81d0238000119572ce4872991edc9b6a26298000022682f00281d9b52284bbcb1bb2083b876c80294b84b50bafa0babdc, 0x49d5b9c24ed70ad60320000040200480400b2ec1181371c02c0e81f0b8255c58993689442388154c52c365f692ab4990c912ba4ba060470000080200901002c1380597608c0f85c12a28a45097828f2debbd0026e3a41134, 0x486409ac1839c13698055c0ee1db200986de1a5288a50c800005934cb026078bdc7c0260000080120100593403b38b4817d1c95d66f63d12a0000200802602c0eb2054c190d797db28438390000040100481371c02c9a01d, 0x40100400997602e4100503a08c150bc102ca81933c9ca0a8000040120200104785e0165d8230172080e864055200c902a000008040090080165d82308e1c80593404e0761b897796375e84820279544aa4e0c8cf276972, 0x4054f9c21729c0bc43224a15cebea8bcd7ce385f357094d9632d30508cdf29341908363f03e0c0a22528004600000809b8e01720b39b3f8bf045f023f8f8245795f80c8000010040100265dc821782059503267939423800, 0x2977d80fa515a5032708640000080400401202c9a01d08f9565dc828e0506afd7386f388da01371d0ec232a6297256fb38508c000010080120104929a3692ec0e80b9051c0a0813716d1465e8d1cab2b4738ecaacf155102, 0x8ca94b78e4a3e1919e102404e11580911be07e89c8a4a2c8606647728cef34b95cd0264514b5652baec80460000086fc822695f8584842db65c510001995b5f3899000939ac4ed122000040132dea948601d01611d53072, 0xaf4288000020080240281d05411b4817d1c93780584790404c3633c205a4ec90a20d800015345d1a02c9a6552441a40fe81d04bad272cc5195ac510000080240400203a02c23cbb026e3a41134caae2e384e22826d2af892, 0x1720a381962fba413711502643897ad255440a5ad194802806f878c8da75ca08ac8f7e0d4b864277e967878000010010080120aa5d80bcaa0140e84708da40be8e49bc24ab9c3b0d8256ac42101a1468c8a20821b000031, 0x4dd7f43fa9a75626a493fd0d80000100800802405c820260165d82a0d81e05e081064cf1c59d905400001009008020054bb0172080981d8e1a40be878b280603c00000402404004caab2b47678d1ad153865913a02a5d81d, 0x4e1966ff9154dd7f43fa9a757668e183d4725ea541e7554f968c9fb7bcff5f3c217cc2341e800aa41d43e8750000080500b9059545e0810d95483ac960d8000010040122045e01004188005c82caba3b46aca68b9e138659, 0x400741ecde141955e83d71baf2e0a4131563da8c83c25a050d4db9707965dd1b618e0f0000029150be412aa42c87e5586c0000080480401002c090101410bc106209059540e80a0d9200c19550eba3b46aca68a32f3c3d8, 0x19c0cc0cd9402c2800c8000120140e80b0540800801207a1b01e07507d394150000080240402003a0f66f00b02404050655d21464960dbb720f88a83e0000100400b0240405029a00e36eca075000010048080160400906c, 0x55795a2e8dc41395dca9a00f8882aa58c461fc4548201e0dd78014bb5410c388a000010048080040a91f48a68c0140ec70178204c7aac93071cad08a1140000142f950700f01559be228000df690d273507f0000100400f, 0x1004808004caa4102a68c0140ec2f6b120051000008020b78e4b283084d0000080200488ad200140ecde0557957838511aee5fe8beaeacc4450000080240400271c0a9a30059272555788d000024010080080140ecde, 0x4e67017823e0f84a8570ae0009006accd15c0000136a6d2adf3813615a000040020120100642f00a0641534603b2005e0819252cce6aafacb699780a7000010048080040a9a300503a4d24132a0522886f9939013b4580a5, 0xab1a41dc8ec15a000404d011cb9b21be726029c00004a4d688e68a5000020010cb68a0140cb8ec400a80e88a2de4304d0147fa2941bdef01c0304029a9a023a4540c6b190c5393518a2b7048529da2ba6d1305ccf9c29000, 0xa42b4438154ce9983e48a1be19a41134250e3b1001d9002c2781702b50304195bac336cf42cd93b679530b1000008040040120a8291283780140ca6768c0740700c10099a1787d0f8294b7d0e932780878a7bde0507503a, 0x100140c82a0a4a9445267250076f2e2068d20843aaa02b259333200f9688418071842f8763fd15a0000200901000802819c400a9a301d0a499c56c820cc21c6f8b13271c1dcbfd11e26829000004020020090540140cb46, 0xa4065a31284cd2643e50e57768acd4086620dee581415a00004804011586ce2431140000480200802002819c400a9a301d0a4a96f288a25099c5680e01899a17a160f9266875a2b3401c613311d82f9fe85200002401004, 0x80200801203a4505200a065c702a03aa945aa1fbca2b521a6793a1247b3c55e0236ce5a6772cc604d7515a000010050322d40738e054074568495e01f2ecbb82e42b4000020120100400503a0a952de501885a1780e, 0x810112f70b70000240200815a0140c82a03a90d338b39bd57cb7b31a802cc000040120140c82a4ce729218ad0a4074eeaf01640501bdef811340475a6c865bc7b08d0ca2cc00002163a40e68d29f82c800008a834f9988b1, 0x2df43a4c9e043243c590440289e321def10a06a0436e9a168e80eb0521a405c8ec3ac501f898a7f74a00d0001bb04d48158a8e2e40000801201059880018149ebbd000a0641501d9bd57cb7b586635854bb0055eaeed110f, 0x9c45482eab7d201ee4f2050ba00004808008148028190542b45981a3babc2b0987663380b7d1f55f69a041cd06e3900a01a000024040020082b40642f1001486ebcb13ef5c55bbd77ef4002819054d180e8b73784a03e8a5, 0x5e07742901d11461d9885d70b38121a67b4c3d846bb98135d42e800004010040090342880ac0c9140140caa5218ca8152f03bb2089a0521baef5dfbd771d881a301da3e4a157da68118883fe235b6fb0bac514a4fa1f2d75, 0x8136a856ce512eef60117429a549f8bd8216378d8d8fa58f45eaecc51aa45f584dad01063205e0c0589ddba01097ee280a30bc002048dd77aa51a1929804fc485d2c15a0000400900958670187144000020080120140c82a, 0x70a7740d0521baf2c4fbd7156e3b1001d4ce3d846bb99cb5d40a409b542b42f3fb7d04a7123dc0aaf564523e770281e2c9d1bf674ad3483260973514a4ea09400025644094000040100240e96f1ecee6babd7156375e589f, 0x54074eeaf00ba5bdc28a248699c128f66622368d3b90c01a741055c4963dfd9747e237a963d551a13420b978c97ec3c8250000240216f14490dc2bc50bc1800033165d48ace9e60bc0000200801200802819054bc02e96f, 0x25099c330831447a029320b4415553052000010048080052081534600a07690dcb812036386900aa000010040120200d02a04a0140c81d9bc99c940832b7209a34b3b3cee604d790a4000040040121484b8dd77a0140ce20, 0x97619a380250000100402a00a0641285254a5bc2ab31a800692181a00000802009010148b7aa504a06a410050320a9a35402b6a9957cb3b3cee604d790340000480800957ecd1280aa0000480404a06802819054076f2cde, 0x9760140ee9290414823c70d205f4725e5926ab24505d1be0368cb20901310b6860000010048080040140e81ad2414823c82054d1a17cf7900174000040120200101ad2520a5d82a68c0140e825183a402900001002402692, 0x837dc298450000080200901006b49005054d1a5d81d90414823c702fba40725e501b4659049e20524d690a032cab06f993d3b20166cd11eaf5c6ebcb82904c5a42315f949143e80a7009ec053000008020090100a9a301a, 0x2fa392f2c9e2041746f80da32c8012196926ab09a4de0455616969d0c03d605301a069102284500000802008012068153469760140ee9290414823c702fa4d3480e4bcb278814de0ba08aac0248140368cc932e6ac022c3d, 0x2fa4d3480e4bcb278814de0ba08aac0245a40369f32ea32c8249aacb3037ccb69d814c05eb8dd79705209c081682bd1404559e72f34d7971ba2160b8c58b8a42280000402402008035a48153469760140ec820a411e38690, 0x802029c0a0ba0a9a301a9760140ee9290414823c70d369125e5030f20000100801201022c0a0ba0a9a301a9760140ee9290414823c70d205f47215d9c072f4d85300000802009010068153469760140ee9290414823c70, 0x1b278228b1404014000020120100405d1be06b4902a68d2ec0281d90414823c70d205f4725e593c40806d3e9273789a40a044092ac2d265c659564dc38e18022853a821e67017335b40e769141607051dd2008a00001009, 0xa8d5f8ab0b0900114000090080210c9e83955859ca0f66351815000012010041e870a5bce556116aca74900b10b881a320f586cc40a51f1344a02581a000020048040040140e82a68c06b494bb90414823c70d205f4725e5, 0x4a414c005719c5027484410a6000040090092ee0fc4108a000040090087a1c296f16a83ce556166347c942c368c068150df018ca822852951200ab01a0000b46591622f9a8290002e85360802d67eec9d782d0000309a0df, 0x8020f43852ded185aac341e72ab0b31a3e4a025aafb4c154ae81a810114299cd06f4f80a01a000020048043d0e14b7b4616ab0d079caac2cc68f928096abed301a8105742a845c45881eb934654ca41507fc46b6c29bec, 0x68c83d61b310ab47c942af0976980d0bc405a480700c1007345742f6b14fa404ed0286e6f7aca05b3406301a000024020020107a1c296f68c2d561a0f39558598d1f25012d57da603520b4900c39a0aa9f08502806800009, 0x66721201148234154000020080240416f0400aa5d80b6552089a49ea3e028b5ce2460cf032053000008020090100825d80b6552089a0290153891833c0c811400008d225f68c82a000024020020107a1c296f3955845a95d, 0x65280a41134827051e58dd70a3917230face5e5fc33103e6a64529c5a44ab23c98728cef454610c0000048040107a0e5561018ca50115d66207cd4ad2254c8723d4967617400005004010a096b655208b7c2f28c1a5b81a3, 0x5a59a630b9527f3fe85ae70a600001008012010ae8b53d0729c296f0359540582090480a5dc1f054114aa16b03b27829a30c7a504d4d677ae375e58ab13e086dd8340aac602e86003400004009008008f41ca2bb07eb080c, 0x92b2ec08012140154000020100240200b9044d0b782065422a5d82a6532780505308b389c5a3008a0000400900802805b2a0405bf2a96b03b47d181413538f6b2bd07ae375e5c148262ac4f821b760d02a81f728ced8c40c, 0x888555b81a3cb4dbf4005d7ae375e58ab13e1809ce3d666084be15e2428754514a0ba000010051baf42411349093c1453d17aa1bdf13e01ac180001342822d8ae4f00ba0000d84b0e61400d80000402004804016069c7529, 0x9b01746f81f085229e2bb893a5683cc849e01fc580420004611dd2e0fe0000100501007e4516b01720a4b01a71c676159391540057dd41cb4ccd60abe0c81e4001d39201900000200a5ac05c8264125b2ac2f1409ce9e069, 0x8547cd4e912194100588a6532080d38e1be07c08647914a71694bb728cee4ec9ecd2568a0b957a0f5c6ebcb82904d8c13f9ff187452e70f3a743f8000080240104514490c2a81b2d7a4405c82268069c732092c02808843, 0x8a289218550365ac2108a21947c3fa731061a4093703462872d141c7accd60b6f8041908d1480840000100567202d94c82268069c748a771608c32fbcb4af9608642252583e92710600001008012010228a24861540d96b, 0x16b824138e0252ed180452dec826c3030ba7642e80000a0200480403a02cb5812142028f1230caa1a5b844426947ca0e3d666f5ddfbbd1baf2c55d65ad5008be09f380468c55bb0434d5c50450000200200500402f2ab8e, 0xd2202c212e003413e6c081856b483ca1a0f2000010080120774896b01610970134034c002e9461404328f9a90904b6a0b2967357139a189d16fc0885d000008059469152091829c09e1204084800000804004012c000ee91, 0x6792555302e0000080480401002c212e09044d00ee910ba07c084bb4612783c96f65414e6b32905d5e6a000154c0040000c6545bc8caa502007c4e001538c8606329610c30b912e38e3564c0010000100481d0ba0411801f, 0x161097000105c174008000121741001b07a0f01f0759ca174000020120100400b9044d25dc9e01411e6d63da7c5f6712306781c82e8000040240200800202c212e09044d00d38e0212ee4f00a08f36b1ed13a7c4b271230, 0x93a108000020172083381f914a710fc9807c000058100241b01e8000100240200b268004aa02e9760f74881b460ca814ce201400400002008024040012a80ba5d80b904156492a607a000048200360f41e03e0eb39417000, 0x44e5d0a4149bf8f8233351c248859fa4a0774d6104251120ec000020120172ab70cb4dbe17811015a4405c8226921255ba455a89ca0e3d6665d06e8973900b02abe81705d61c859058000e9c850aa0000101a71d2294e21f, 0x42c78b2d36fd0054c1603b0ab008895750b20b0002163c4c7a8f05900000802804caa1a5b801f0164d00d14823a1543108a0b2b802ecdc1dc3fade8550001a42da410ba00036ac70b20000980b672ca6a485500000802a20, 0xc6c06c000020100240200b904069c700107b2ec0dc95924a98008000040055281b2a802e4149e0140442183e1020b00d8000080080280801200552e9103655005c8293c0466c00a0865af2ab2054c1083481f888dc0d1c2f, 0x5e6d43a80100001004820c41a426c0361846c0160000080240400200206f4800b268069c74bb3aa6d26c16f6544326b14e5c090dc588a6520b0aa0530be07e4529c3ed2740d800016ca89a0299c402816000d200f4ea9b4, 0xa381c0880001002c100100242800d82e2a85ac0ed1f1da0b17201109c1cc080000080274881b04002e6c0431d40282802c00001004820c41a400dcd875630b1142d078d644601b001880179b50ea06c0001a00206f1002c, 0x3c001ebbd014cbe32c64670791dca395cd206c000040120200101d97602e4105c8e10bcc948002400002002010024058015540400d23071ce112181d9764085e134caa1e0234da2fa0a8495731c80602b43b14508420af1, 0x16aa8082300220489a01d2052ec11cda04f0dc4bbcb1baf400d38e7085c953482cab0bd272bb6013b4c1d97653a4c3b0771300784ec8a4a2c86e8d605def9c79af45dc1900f0001baef5dfbd70164d32c81e5f437a28be5, 0x36000b595402002cf10485996b422b2003c0000400900a02808655c7a06eba8480941a5b801b0000080200901002c00aaa0212ec810bc268069c7230708075218110473680901b1220785101100001004808004014008bc, 0x1004005934caa0284ae919ad388aa16b036506afd1f2dec802786903ebacf12cc7482b0050000120200200a0164d008095d23388b59549acf5c6ebcb1570204f81babe6a41081e03ee5027ad2cd25be06395b764fc1a50b, 0x9c53682597d05540c495731c806249c21876ac028841c0e060000020080240401a0022f005aaa204044050109764d1c71542d6077488a19ac37c0fa9c09eb48b7c0c12747ddc1a954d91f4eb94cd2265cae6803600002009, 0x82904c1381213ec3f4884b9ac258aa16b14237c0fa9c09eb48b7c0c12747ddc1a954d91c38e9d7299a724395cd19197c2877d01b8babd85a0f263920a024000010040100240d00117802d55102022028084bb269955c701b, 0x2de160050000164d0008bc5544080800a0220040064d3aa04400004012020058015540425d9021780680880a0240603c07301400011850030000010040120200d00117802d55102022028084bb9044d1c70187a0f5c6ebcb, 0x2d180581054a5bd9510cd2473409565096bc1a256748602c000040120200600ed24005a31bc25099d3307c14a0a01a81200002002009017a41a34e59b01983d1cd020000040040122045e69068c02a0f4d8d2473405800, 0x120b5651340190bc0748aab13600a3588197be424d018c044006920224d00800001001348001016ee4da02f1a4a680ee8d68a01f112580214057850430e676ed03702802c002ca05ba3870be06540ac0800001002402690, 0x218834800139b358179b55340741bcfe028bc04d5daa0861c0c000021a409a1cd0223480c0110000631b018000020048049b05bc0083503b3f8862f068959d218180004d34768d022a681bdee0389835701100000804004, 0x402748001021880089260312080d8c2810efdde8dd12e34b110171166e21997c7ca37a2781c0150d67509402000002009010005a34e28e04a13390b11f5e55296f66347c0e000021a426b3b905e9c80e81b00002002011, 0x80240080b020045700a24cf2089a69068d8800bce59b00fdd581d1850271108c070f5c6e8a45b70cdf39750b4fa239811001a41dc82f8e00740b80001202002690003a48e6e209b06d54d03a06ebc00a504bb461c08800, 0x3006c9a4825c005c454e26626f09451f01600004804010005a36900220280c16f54a02c0808039a04825d940297be6808e14f90c694e24bc97dea81b00002004804d252ec1481800001004e90022754da4d802200001008, 0x100131000b002d180d2a52de028080120963929481455e0de931ddb45026040070a209803800008024042a52de4300080a016d180d1346540a5dcce237899c5894e812040000040120080400168da4005810022a94b780a, 0x2e0000100800802403801bca02da301a71c030093b902e12e49c9555e04800004012021dc80b002d18762e405005c000040120200600700379405b469cb3601fc091d80a04401200001004808002ee66c03f81204400009, 0x90806c000020080240400b002d18038110245531001d071084c0482018200440280a81382655f86a3a97809008221445086586ce45e216a8c060000090080080381100379409017904048000040120200580168d1c24f0bc, 0x92aabc0880000800804009016005a3007022048aa16b03a6940c49e17806c9a00d204b0c3f0150393a17204e0d19a84100700000802009010004c001a71c90d33d0cabe070000040120200116b2a8d180700c91468a1787d, 0x85f202541550300000293400fa471000b0020695510224c1ec5896f64005008bb9812ff5f50a9188f5de58ab5e027c5159f4876a8090696a25497a9296d404800002034e39e2e0e024000010040120200580168c069c7493, 0x368f97848003c2c03e4dc9929d0c30e965207c0d80078607c0f80006379c0f8000040100480803a005a34829004d0930117733b66da67aa63983e0e803c000010040120200eb46905201dc9349b5422a98e61d006c00002, 0x487552a987cabe078000029152080d38e48071ddc49854c07800004012020010129044d003e9103a005a301a71c4980c01591406d201c77712615301b00000802009010005a3007d22076410122684980c0150238806f993, 0x1004802010e3803e910160680901b03d256452e09044d00ee20002d1aa981f3ba63c0c2ac1bf2742f19343f4fa404eda5302484d892de27aa30200000240201d01606824cdea525bc0f8000040100480803d20800aa6, 0x15afec94d25c48a394936a0e81348284113615e321c4bd25c4030000100080480490401f4881d002d180901b02b0bc0c480bcad60090000040100401b5c004803e910160040d38e03d255dc820640c9ace409652cc4a801b, 0x6b0cc557abbb4405045037bdec020410f14e0480000201001004807d220740580168c0689a4820242f04083265419a15bb9bcb3786d4965e005204bfd7d4abc510a8b4cf41ebbbf77af2c5589700c27df33c9b54fc4c515e, 0x402004807d2204808bb900c03a4500b002069c712855eab00fbb893abc00aa1f0bc80058ec08137be6808e0cb90c0a800008024040010f9586afb3102a000048080080184000c00fa440e80b0026f0eede5abe07cb78e4, 0x3c1f440007d2202c0d81185e03a4501d034e3a9181803f3b5334f02e0568c349d57726d0b0b1028ff41bdef10b05209eab11d90d4c36e6a4c900c0001008d5653451960b4630c5c8a07c001c067c078000bc2d348c0d800, 0x4ce018072660f8061a300c0240543e88000fa440581b85f2280e81a71c5c0ad40c93a2895db009374210b1dc162f41eb8140897bf21cd052005000080372b29a28cb05a31862e4503e0000100401202000b4600c03009015, 0x200100900801b494829760040381002f794038000100240200697602c00e912fa044725e500e000020090100080580168c01f4881d00c0380608085e0480a81b0fa0780c48003f3b5330149e00180000200802404001, 0x2a9a48b59802b8d1850c829760320147322c6a33500c000008020090100180381d2a9a4800b462d6284c015c26920a5d80b93c40b4880a4606967401c67797115e5b7aef43403a3cbac186ebbf01b47d903e822e1beda00c, 0x68d2ec05c9e2040774880a4606967401c0d20368fb209b02846f8b07a0f5ddfbbd1baf2c55c083828ec4fce467797115e5bd00e8f2eb061596c806159520db5f2df58a2b54070000040100400900201c0ee9100c8c00503f, 0x80400401201caa006d245ac009802b84d24134697602e4f10203ba440523034b3a00e0691421c2af80da3ec806f80e9823e15c23b0817dc2a2eb34709e859e101c000020090100080395400da48b58013005709a482, 0x5705fefbe12cd268d5ccf0cb6a29cd3d19d4b44088000080240400200a0380395400da48b58013005709a48268d2ec05c9e2040774880a4606967401c0d20368fb2014237e608f85717dcd1c849e016d450607aba0144810, 0x34b3a00e00da3ec8050bd07ae0440965c45796f40306747974088000c6e53348120000200100400a0240080701407748806461362043cb1bba4a4134697602caa49e01d514b59802b84d0811a59d0070348a11be0368f8f8, 0xd225534916b1421c2af80a9b037c1f80b9760368fc8293c03aa281002232c292cd3c2185ec4e45701522e8964022f41c87400600c0000401202001006d2520800b4697602c0395493c03aa296b3005709a10203ba4405230]
private def sub_c_0_8 : List Nat := [0x2000f8d8702000002009010008028dd7a001caa006d245ac009802b84d24134697602e4f10203ba440523034b3a00e069486069c7241514721e8bd593a1bdf12897c1a006b00e000008020090100040398000c07518346, 0x402004805002d1805806d252ec9a48200e550b581d3006940549e01a28748a302b947e741021bec800e0032ac5b6608129c99702900c456d09e83d777eef46ebcb15603b2de8013ee8f2eb06b64cb4acb6d020f94ab921, 0x3ba440b4bb2a85acc015c0148c26c1d54d01eaaf9cb0d603c000060052080700000c004028030100280e96b2a82844383309c8b8060000030280580000c4d00380000203c030000060100480868c0140000102600c00004, 0x100180080301202c038df3820774880a02c8c007ce835a25de58dd77aefde81542d6600ae4bb9b075534024344a716900d586c834e87aaeac86cc03817e1dc3b4d4cac86c86be51bc0400000600a0100480801601c01801, 0x6024aa16b3005706f81dd2205a5d80a461360eaa680486894e2d201ab0d9069d98327a5a9c70f55d590d5f914f41eb8dd81003e7415d2e669a4ed22229390085f7c041057c435c080c2c7acf2418309200f00000802804, 0x9768c07c4d80f4756af80d4d0b0d5c06abef034e5e9b014000008040120080400601c014019542d6600ae01dd220286f8160492ed1829c345360eaad201a9a161b20983a74078523c33900780001c008028010080200300b, 0x9da0440000100c01407007014058078471be5b6404ed1608ec08000008024040050140380180c97609460e9001e0000180501403b4884b04a030000040040140300800e00c0480b002550b581d30002b4895c01837c0b00f, 0x1401c04001016058078471bf2ee386900185f4725e593c40812196926ab26f23e01b4659069d91404262022ab12d4e3d3e65cf41eb8dd797052098118114805a0af450b3f34b8d22fa20ba38c1bd9a1e8b0700e000e0956, 0xa12c0400000800c0280610e01c000010120280200200a0200300301c37c0b0249772280600f08f1c34817d32c040725e59bd24e4f00d47cab081519a7d2d59032e38f3134e8070a4786900040000080180401201407006, 0x80300100800e7b8010000180700501400a400020000100142f0040000080700c02823806000020008190020000380a]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3814 79 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
