import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, true), (137, true), (44, false), (72, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x5e24b0003e24b0006e14b0275b223, 0x150630000d0630007a24b0006e24b, 0x29063000190630004506300025063, 0x61063000510630003106300049063, 0x640630004c0630002c0630001c063, 0x1005918b000680630005806300038063, 0x1401728b1400f28b1c06918b1806918b, 0x1c01728b1c00f28b1402b28b1401b28b, 0x1000f38b1c02d28b1c02b28b1c01b28b, 0x1802d38b1801b38b1800f38b1001b38b, 0x3547101402748b1400f48b1803938b, 0x5947100051471000494710003d4710, 0x4d6710004967100041671000396710, 0x3d8710005967100055671000516710, 0x518710004d87100049871000418710, 0x41a710005d87100059871000558710, 0x3dc7100059a710004da7100049a710, 0x59c7100055c710004dc7100049c710, 0x4a07100055e710004de7100049e710, 0x5a47100056071000520710004e0710, 0x568710005e671000526710005e4710, 0x3d481000354810005ea710005aa710, 0x5d4810005948100051481000494810, 0x516810004d68100041681000396810, 0x418810003d8810005d681000596810, 0x39a810005d88100059881000518810, 0x3dc8100059a8100051a8100041a810, 0x5dc8100059c8100051c810004dc810, 0x5a0810005208100059e8100051e810, 0x526810005e4810005a4810005e0810, 0x494910005aa81000568810005e6810, 0x516910004969100039691000514910, 0x4d89100049891000418910003d8910, 0x51a9100049a910005d891000518910, 0x51e9100049e9100051c9100049c910, 0x5e4910005a491000520910004a0910, 0x5aa91000568910005e691000526910, 0x5a4a100051ea100059aa100051aa10, 0x49cb1000568a1000526a10005e4a10, 0x59cb100055cb100051cb10004dcb10, 0x520b10004e0b10004a0b10005dcb10, 0x5a4b10005e0b10005a0b1000560b10, 0x5aab1000568b10005e6b1000526b10, 0x4e0c10004a0c100059ec100051ec10, 0x5e0c10005a0c1000560c1000520c10, 0x5e6c1000526c10005e4c10005a4c10, 0x4dcd100049cd10005aac1000568c10, 0x4a0d10005dcd100059cd100051cd10, 0x5e6d1000526d10005a4d1000520d10, 0x5e4e10005a4e100051ee100049ee10, 0x5aae1000568e10005e6e1000526e10, 0x5e5010005a501000526f10005a4f10, 0x5ed210005ab010005e701000527010, 0x514618004546180035461800569310, 0x456618005d46180059461800554618, 0x5d8618005186180045861800418618, 0x51a6180045a6180041a6180039a618, 0x45e6180051c6180045c618005da618, 0x5e061800520618004606180051e618, 0x5aa61800568618005e661800526618, 0x3d481800354818005ec618005ea618, 0x5d4818005948180051481800454818, 0x51881800458818003d881800456818, 0x41a8180039a818005d881800598818, 0x5da8180059a8180051a8180045a818, 0x45e8180059c8180051c8180045c818, 0x52681800520818004608180051e818, 0x5aa81800568818005e681800566818, 0x45491800354918005ec818005ea818, 0x45891800456918005d491800514918, 0x45a918005d89180059891800518918, 0x51c9180045c918005da9180051a918, 0x4609180051e9180045e9180059c918, 0x568918005e69180056691800526918, 0x45aa18005ec918005ea918005aa918, 0x45ea18005daa180059aa180051aa18, 0x568a1800526a180059ea180051ea18, 0x460b180051cb180045cb18005eca18, 0x51ec180045ec18005ecb1800520b18, 0x5a0c1800520c18004e0c1800460c18, 0x45cd18005ecc18005e6c18005e0c18, 0x5ecd1800520d1800460d180051cd18, 0x5ece18005e6e180051ee180045ee18, 0x454520005ed518005eb31800569318, 0x498520004585200045652000494520, 0x49c5200045c5200049a5200045a520, 0x4a0520004605200049e5200045e520, 0x56652000526520005e4520005a4520, 0x494720004547200035472000568520, 0x4587200045672000554720004d4720, 0x45a72000558720004d872000498720, 0x49c7200045c7200055a7200049a720, 0x4607200049e7200045e7200055c720, 0x526720005e4720005a4720004a0720, 0x5aa72000568720005e672000566720, 0x4d49200049492000454920005ea720, 0x458920004569200055492000514920, 0x45c9200049a9200045a92000498920, 0x49e9200045e9200055c9200049c920, 0x5e4920005a4920004a092000460920, 0x568920005e69200056692000526920, 0x45aa20005ec920005ea920005aa920, 0x45ea200051aa20004daa200049aa20, 0x568a20005e4a20005a4a200049ea20, 0x4a0b2000460b200049cb200045cb20, 0x460c200049ec200045ec2000566b20, 0x566c20005a4c2000560c20004a0c20, 0x460d200051cd200049cd200045cd20, 0x49ee200045ee2000566d20004a0d20, 0x5eb32000569320005ed22000566e20, 0x456628005146280049462800454628, 0x45a628005186280049862800458628, 0x49c6280045c6280051a6280049a628, 0x51e6280049e6280045e6280051c628, 0x5a462800520628004a062800460628, 0x5e66280056662800526628005e4628, 0x354828005ea628005aa62800568628, 0x5d4828005948280051482800454828, 0x598828005188280045882800456828, 0x51a828004da8280045a828005d8828, 0x45e8280051c8280045c8280059a828, 0x520828004608280059e8280051e828, 0x5e4828005a4828005e0828005a0828, 0x568828005e68280056682800526828, 0x49aa280045aa28005ea828005aa828, 0x51ea280049ea280045ea280051aa28, 0x568a2800526a28005e4a28005a4a28, 0x4a0b2800460b280051cb280045cb28, 0x526b28005e4b28005a4b2800520b28, 0x45ec28005eab28005aab2800568b28, 0x4a0c2800460c280051ec280049ec28, 0x5e4c28005a4c28005e0c2800520c28, 0x5eac28005aac2800568c2800526c28, 0x59cd280051cd280049cd280045cd28, 0x520d28004a0d2800460d28005dcd28, 0x568d2800526d28005e4d28005a4d28, 0x5a4e280051ee280049ee280045ee28, 0x5aae2800568e2800526e28005e4e28, 0x5a502800568f28005a4f28005eae28, 0x5ab0280056902800527028005e5028, 0x5eb32800569328005ed228005eb028, 0x4d4730004947300045473000354730, 0x458730004567300055473000514730, 0x49a7300045a730004d873000498730, 0x4dc7300049c7300045c7300059a730, 0x460730004de7300049e7300045e730, 0x5e4730005a4730004e0730004a0730, 0x568730005e67300056673000526730, 0x45aa30005ec730005ea730005aa730, 0x49ea300045ea300051aa300049aa30, 0x526a30005e4a30005a4a300051ea30, 0x49cb300045cb30005aaa3000568a30, 0x5e4b3000520b3000460b300051cb30, 0x5eab3000568b30005e6b3000526b30, 0x460c300051ec300049ec300045ec30, 0x5e0c3000520c30004e0c30004a0c30, 0x5e6c3000526c30005e4c30005a4c30, 0x49cd300045cd30005eac3000568c30, 0x520d30004a0d3000460d300051cd30, 0x568d3000526d30005e4d30005a4d30, 0x5a4e300051ee300049ee300045ee30, 0x568e30005e6e3000526e30005e4e30, 0x5a5030005eaf3000568f30005eae30, 0x569030005e703000527030005e5030, 0x5eb33000569330005ed230005eb030, 0x4daa380049aa380045aa38005ed530, 0x45ea380059aa380055aa380051aa38, 0x526a380055ea38004dea380049ea38, 0x49cb380045cb38005aaa38005e6a38, 0x4a0b3800460b380055cb380051cb38, 0x45ec38005aab3800566b38004e0b38, 0x4a0c3800460c380051ec380049ec38, 0x5aac3800566c3800560c38004e0c38, 0x51cd38004dcd380049cd380045cd38, 0x566e380045ee38004a0d3800460d38, 0x569338005ed23800567038005aae38, 0x4daa400045aa40005ed538005eb338, 0x45ea40005daa400059aa400051aa40, 0x5dea400059ea400051ea40004dea40, 0x5aaa4000568a40005e6a4000526a40, 0x51cb40004dcb400045cb40005eca40, 0x5e6b4000520b4000460b40005dcb40, 0x460c400051ec40004dec400045ec40, 0x5ecc40005e6c40005a0c4000520c40, 0x460d400059cd400051cd400045cd40, 0x45ee40005ecd40005a0d4000520d40, 0x5e6e4000526e400051ee40004dee40, 0x5eb34000569340005ed240005ece40, 0x51aa480049aa480045aa48005ed540, 0x49ea480045ea48005daa480055aa48, 0x526a48005e4a48005a4a480051ea48, 0x49cb480045cb48005eaa4800568a48, 0x460b48005dcb480055cb480051cb48, 0x5e6b4800526b4800520b48004a0b48, 0x45ec48005eab48005aab4800568b48, 0x4a0c4800460c480051ec480049ec48, 0x5e4c48005a4c4800560c4800520c48, 0x5aac4800568c48005e6c4800526c48, 0x51cd480049cd480045cd48005eac48, 0x5a4d4800520d48004a0d4800460d48, 0x51ee480049ee480045ee48005e4d48, 0x5e6e4800526e48005e4e48005a4e48, 0x5e4f48005eae48005aae4800568e48, 0x527048005e5048005a5048005e6f48, 0x569348005ed248005ab04800569048, 0x5e4d50005a4d50005ed548005eb348, 0x5aad5000568d50005e6d5000526d50, 0x526f50005a4f50005ecd50005ead50, 0x569350005ed250005ecf5000568f50, 0x526e58005e4e58005a4e58005ed550, 0x5aae5800568e58005e6e5800566e58, 0x5e5058005a5058005ece58005eae58, 0x569058005e70580056705800527058, 0x569358005ed258005eb058005ab058, 0x5e4f60005a4f60005ed558005eb358, 0x5a5060005ecf60005eaf6000526f60, 0x5ab060005e70600056706000527060, 0x569360005ed260005ed060005eb060, 0x5e4e68005a4e68005ed560005eb360, 0x568e68005e6e6800566e6800526e68, 0x5ed268005e5068005a5068005aae68, 0x526f70005e4f70005a4f7000569368, 0x5eb37000569370005ed270005e6f70, 0x5ed28000569378005ed278005ed570, 0x9906201005ed580005eb38000569380, 0x99462010b9062010b1062010a906201, 0x99882010b9462010b1462010a946201, 0x9ca22010b9882010b1882010a988201, 0xb5222010b4e22010aca22010a4a2201, 0xbd083010b5083010b4c83010bd22201, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010b50a3010b4ca3010b9ca301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xa20c40109a0c4010bd0e3010b50e301, 0xb4cc4010ba0c4010b20c4010aa0c401, 0xb5104010b4d04010bd0c4010b50c401, 0xaa4e5010a24e50109a4e5010bd10401, 0xb50e5010b4ce5010ba4e5010b24e501, 0xbd125010b5125010b4d25010bd0e501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0x9c926010b5106010b4d06010ac90601, 0xb5126010b4d26010ac926010a492601, 0xa25070109a50701092507010bd12601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xac927010a49270109c927010bd10701, 0x9c928010bd127010b5127010b4d2701, 0xb5128010b4d28010ac928010a492801, 0x72883110628831105a883110bd12801, 0x7ac8311062c831109a8831108288311, 0x838831107b483110730831106b08311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x838a31107b4a3110730a31106b0a311, 0x9b143110731431109ad4311062d4311, 0x5a8c4110ab583110ab163110ab14311, 0x62cc4110828c4110728c4110628c411, 0x730c41106b0c41107acc41106acc411, 0x62d4411083cc4110838c41107b4c411, 0x83944110bb144110b31441107314411, 0x62d45110bb584110bb1641106b16411, 0xb314511073145110bad45110b2d4511, 0xbb945110b394511083945110bb14511, 0x7b565110bb1651106b165110bc14511, 0x62d46110bb985110b3985110bb58511, 0x9b14611073146110aad461109ad4611, 0xab9461109b94611083946110ab14611, 0x9b1661106b166110ac1461109c14611, 0xab5861109b586110ab5661107b56611, 0xac1c61109c1c6110ab9861109b98611, 0xb2d44190aad441909ad4419062d4419, 0xab1441909b14419073144190bad4419, 0x9b94419083944190bb144190b314419, 0xb41441909c144190b3944190ab94419, 0xb3164190a31641909b1641906b16419, 0xb3564190ab5641907b564190bb16419, 0xabd64190a3d641909bd64190bb56419, 0xbb584190b3584190a3584190bbd6419, 0xb3984190ab984190a39841909b98419, 0xb41c4190a41c4190b3da4190bb98419, 0xb41e4190ac1e4190a41e41909c1e419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x83ce5190838e51907b4e5190730e519, 0x73145190aad451909ad4519062d4519, 0x9b94519083945190ab1451909b14519, 0x6b165190ac1451909c145190ab94519, 0x9b5651907b565190ab1651909b16519, 0xab9851909b985190ab585190ab56519, 0x62d471909c1e5190abda51909bda519, 0xab14719073147190b2d4719092d4719, 0x94147190ab947190939471908394719, 0xab167190a3167190931671906b16719, 0x935671907b567190bb167190b316719, 0xa358719093587190a3d6719093d6719, 0xa398719093987190b3587190ab58719, 0x941c7190bb987190b3987190ab98719, 0xa41e7190941e7190ac1c7190a41c719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x83d06210839062107b5062107310621, 0xbad46210b2d4621062d46210ac10621, 0x83946210bb146210b31462107314621, 0xbc146210b4146210bb946210b394621, 0x7b566210bb166210b31662106b16621, 0xb3d66210a3d66210bb566210b356621, 0xbb986210b3986210bb586210b358621, 0xb41c6210b3da62109bda6210b518621, 0x62d48210bc1e6210b41e6210bc1c621, 0x73148210bad48210aad482109ad4821, 0x83948210bb148210ab1482109b14821, 0xbc148210ac148210bb9482109b94821, 0x7b568210bb168210ab1682106b16821, 0xa3588210a3d68210bb5682109b56821, 0xab988210a39882109b988210bb58821, 0x9c1e82109c1c8210a3da8210bb98821, 0x8292729072927290629272905a92729, 0x6b1272907ad272906ad2729062d2729, 0x83d27290839272907b5272907312729, 0xb314729073147290bad4729062d4729, 0xbb947290b394729083947290bb14729, 0x7b567290bb1672906b167290bc14729, 0xbbda7290bb987290bb587290bb56729, 0xaad492909ad4929062d49290bc1c729, 0x83949290ab1492909b1492907314929, 0xac1492909c149290ab9492909b94929, 0x7b569290ab1692909b1692906b16929, 0x9b589290abd692909bd692909b56929, 0x9c1c9290ab9892909b989290ab58929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0x73148310aad4831062d483109c12831, 0xab9483109b94831083948310ab14831, 0xab168310931683106b168310ac14831, 0xab988310ab588310935883107b56831, 0xbad49310b2d493109ad4931062d4931, 0x83949310bb149310b31493107314931, 0x6b169310bc149310b4149310b394931, 0xb35693107b569310bb169310b316931, 0x9b989310bb589310b3589310b3d6931, 0xb3da9310b4d89310bb989310b398931, 0x5a928390b41e9310b41c9310bbda931, 0x62d2839082928390729283906292839, 0x731283906b1283907ad283906ad2839, 0x62d4839083d28390839283907b52839, 0xab14839073148390bad4839092d4839, 0xbb9483909394839083948390bb14839, 0x6b168390bc148390ac1483909414839, 0x7b568390bb168390a31683909316839, 0xa3d6839093d68390a35683909356839, 0xa358839093588390bd168390bbd6839, 0xa39883909b98839093988390bb58839, 0xac1c8390bbda839093da8390bb98839, 0x62d49390ac1e8390a41e8390941e839, 0x8394939073149390bad49390b2d4939, 0xa31693906b169390bc149390b414939, 0xa35693907b569390bb169390b316939, 0xbb989390b3989390a3989390bb58939, 0x73149410aad4941062d49410a41c939, 0x931694106b16941083949410ab14941, 0x93d694109b569410935694107b56941, 0xab98941093989410ab5894109b58941, 0x490820004108209c1e9410941e941, 0x4c082000690820006108200059082, 0x4a10200042102000648820005c082, 0x4b9020006a102000621020005a102, 0x4c1020006b902000639020005b902, 0x4b20200043202000649020005c102, 0x4ba020006b202000632020005b202, 0x4c2020006ba0200063a020005ba02, 0x5bb020004bb0200064a020005c202, 0x5c3020004c3020006bb0200063b02, 0x64b820005c3820004c38200064b02, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6d10a0006510a0006490a0005c10a, 0x5a98a0005298a0004a98a0004298a, 0x5418a0004c18a0006a98a0006298a, 0x4c28a0006d18a0006518a0005c18a, 0x6528a00064a8a0005c28a0005428a, 0x639920005b9920004b9920006d28a, 0x5c192000541920004c1920006b992, 0x4c2120006d1920006519200064992, 0x6521200064a120005c21200054212, 0x5c392000543920004c3920006d212, 0x6ba9a0006d3920006539200064b92, 0x6d29a0006529a00064a9a0005429a, 0x64b9a0005c39a0005439a0004c39a, 0x543220004c3220006d39a0006539a, 0x4c3a20006d32200064b220005c322, 0x653a200064ba20005c3a2000543a2, 0x5432a00063b2a0005bb2a0006d3a2, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b20006d3aa000653aa, 0x6d3b2000653b200064bb20005c3b2, 0x34000000240000000c00000004, 0xffc00000064000000540000003c, 0x10340000102c0000102400001014, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x10d4000010bc000010ac00001094, 0x11240000111c0000110c000010e4, 0x11440000113c000011340000112c, 0x31d000000ee0000015d0000114c, 0x46d000001d5000003fd0000023d, 0x245000001660000044d]
private def sub_c_0_0 : List Nat := [0xcaee41c8b921aae40003b67a78df1c000cbe7b31b800c6c6eaed1ba00197cdd1ba001966ed9b9c6c0032c951c7176c00656c6a5471b95100195b1ae362a20032de5fc6b964a8151bb45400065dbb576da25da00195b1ae35, 0x66c4adf139c398575d507b5e27c5c4bb429d985602c174af6487e62001979c83a474214330800cbee55261cd76d9800065bcbee51c7bb62bce540065b7205dc28b8f7280032fe5b70ee2caf39200195dc839472a351c8800, 0x722a49ca1cc497989c98d570cf8048e64724e74493df0a5995dbb89469990003b57ae4a4883e2cca0032bb91524e5125b867264af31bdf224149ebe64000f09e9a4ccc60032fe5b70ce28aeb86000e432de5f1a8141c9660, 0xccee4828b9d39b999f0091124f7c2966576ee251a66200195dc8b90cc5991c73931aae18a792b70ae2731e6032a145f13b63e599c00657cc4e19c9a927299933312bcc79803ce6400196f2fb9273a1e4af3abccc0032be5f, 0x784e55db10e746b05ea66c000e432b8d40eee4dea079cd60031c3d377af3b33e68cc0f073491270d9a8003901a99a4003bd79d98b3400077b98b3266700197d259cc76b99000391cbee432de57cc4e4dc30d5cc8e38ae976, 0x7b59b400390cb6240c838fcde0032bb9024ee486a0927279b80065bcbf979d0bc2cd6e49c7e6d29c438af3ce746ed9772c27af9b40065bcbf979e13a1724e3ca710e2bce8f363b6584bb9ebe6d00197f2de5e724e3caf190, 0xcf4001c8051cf2001ca677cf000336ac1ce19d33b38fcd214f39e770005eb3ab8472c14ca7b92cec0032d9b6cea000a694ece2e4b39669ce79d0006577279cc003910a59c80065e7459c40065e7479c00065e7439b73766f, 0xefa0c0024f1dda0741000cbce8740800cd59a73ce7bcfb9ff4067b0008cd1a3bcd0000339b86cfc53dc4e7f000e446ae7e000e18a7e70ceeb05610f276ee3b3e67d00197f2d95dcf800334e79ce79e829bdacf6001c8891, 0x73a734af3abd12001e766dcd3a0f4267370cf09d5e7ece414f42bdbce2f65ce81ad0c53df1b89d0fa21dd01a0008d119bb9d100032f9ebd0e001c8878d0c0032b65a0340680065fcb657b42800cd3a0f39bc2125a1000390, 0x791a11c7b95d16cd5e568b001a15db39dcdc64dc639674f9fb4367a29e4adc4bbf3a4745dde8b00199344e8a000e432de5fd13a2b3012b70c1d82839c398575d5689000e43448d40eee1b3192bd14001c865bcbee483b851, 0x781a2c0065f465a440066f72ba400067cd1ba3c0065b2ec63ddae8d001a2f4668dcf99d74738f76ba11dee62d160032d976d1c001c73acd199a5c7b95327a34003c8797a273168c00199f453c8d17a133ab8fd1600333b94, 0xeda50006707b84ab49800d179b5e1692724e3f42bb65825eb3814f29d9d5cb6920019a739879ce414ddf3dfcf5a4800394d17a3f4866fcd2ed9e9e7370ce3b48e83cfc1e5e1bbecc892f3d3dfce4f5ddbaf1468e2478129, 0x2a2001c31b8326e15e4055d2ae734d000ceaf38a794e70ce5b4a193754f21df695d30e79d81edd32001c865fcb6e186a392524731c7b9c36da5ca739673c57f4c000cbce8f4b055d2e001c2b892c3a580065f399a5400390, 0x580b05d13b9c74f64863be49d8eccb3c00f409dc4e3a000e45c2ba90f58ec002c029cbb8873af7c6ef8bc92b49ce15d4b860ab8e71d000caee446ab930f61e9ec6390005472c63b2a20032cddb2a38e8a8800cb376ca8e39, 0x580ee74cbdbceaf39c3694755a69c6396cf58eb4d00072195dc8e5bcbf97b37bcecdb8e86a077726eac6a8520a6579d13b97b2534863a370ae25df1963e0939e063a00196f2f3912a397f2ce6f79d9b5c938f29c578db3a3, 0xa7a19ece84001a2f4966f79d9b5c938fd0ba4d602c1773a674d12bd386e0c9b85790f2f3f695ce6ed42ae99001a15dcb8c74f9fb43385d2cf674daeed380032db9136c6e1d83af0f1a6c0068bd259bdc938fcdba4d60e85, 0x760e35d4e99d34001c887ad32001c43842bfa480066d034e4b49ac171fa15603b97b7a112767579d9fb3d38dc746e0cb39678053dc4e9604fa6dec912d160032ce5f2a209c13800d179b74966f79da6734e83d099cddf672, 0xd38a533d3c6ce7a534e800790f294a69c000a55493cad340000d394d160033681a724e3f42e75d16ed96097ace053ca73960340000d38fd0ae49e766dd09a4d602c149cf6f38bb9d179cf4a69a24b8eb45800ceae13491b8, 0xd3e495c4e71d41a84003910a9a80002c2583a79c9669cf39cf3be81cf4949e7bc021ba7c0014f29ce934f000d01a7560ac2d3cf01291cfd09a74001ee79ef5f3d1f1ce6ed74a668d3c003403dc7a39e5ca6603dda69debca, 0xd48001c868d76ae38286a300197f31a4c39aedb31800cb797dc8657cc6e51db15e464e3c6a38a7263543ce8d71da8925af176ba8dd4bc02c24a5c4e6300176f2fe5904a3c1c4ea3000e39d79b770ae34786a2000ed160e81, 0x7486dcbc38d74a3bf31800cb797dce2322bae2dcb14e716001c865fcb798d99990120e1dc7a92783a8caeb8e0a1a949514f1e2539e03960f66ddc6b87000e39e0e960f7a91cd8547bc24de0293796eb0c8ea5000744b0ba9, 0xec1edf1336255a94f6000caee432de5f3d8355c98d4cc0e482814f256ed4e615dd4b9940065772197f2db87d2d98dc9b8629ee4828b9d39a579193ab3d81e5f0091124f7c296652ec92dc71ec000e40280d472453ca738b, 0xcbf96caeb9c70c351c914e2543c5cf3c04661edda38d2f9a980065b720e186a3c10ecf38c838f724e1ca712a1e2e59e01b70f6e3732800cbce8f4b6a50aae1c00390cbf96f2bb873d8355c98501a8e4b30665738730aebaa, 0x46657dd3b847587b46a85236cf41d138f0304a1c6bb42f806000390cb797dc30d472599599b3679cf703b3aa2ba65dce38fd2e154be0f171b99400390cb797f2f3861a8f043b3ce320e3f3295d739a99d1e960ab99400390, 0x70e0032de5f721994f61cc2bae39d50d40ece49e714f11ee1ce6000cb797dc865e3d8e186a392d319940c2322baed9d507679c23dc394e742e58bc2c17aae89eb10fcca001c865bcbd76f2b3861a8e49ce69729ce79d09ce, 0x724351c9929d4ccccc7b8e5243c1e13c00f2bc7516a7000e432f3ce7b81df4c3a21de535e03a121eb05ecea60005ed2838dd300032be5e720e8f4b0d50a8e4dd169776a23c4a3ce7b61d9ec07a780a4dc615f322e21df10c, 0x1a8e4dd0926774f3cf68797cbaa800390caf978a7b921a8e4d498f01def2dd11260a4e8754800bb797f2ce5ed4faa0128ef768e8b4c6a8000e432b94f724351c9bc071a440b0bc1768a48be3c2d441e75400072195f2d94f, 0x72396ce68ed1dce49d00d4398e39cc1b63d8001c86573d9994e638729ee486a3931aba9f54090125a99ed6a90a4e35ed994398001c86573987b332b8729ee486a3931aba9ddaea8d52e34ca6aa0a414defea8000e432be5e, 0x76cb09dabb731e8cdedb890a8e1c003907b4f2c47ea800197f2de57723979c98d570c574e666529ee8dc2b892f88cddbea700197f2de5e36c575ceb9829ae8dc4ac2466edf32800cbf96caebbb77863f373da70e0032fb90, 0x78c5743c1ed726edc6a2c2724e8ca738700197dc865e722a48e69ec70ee39d53ac1a9aa03b392cdcf39ea14e76c23c873a3584949ef3e50a8bbdc2bc03247b00065f72197b2db915247b0e695d70fa9c6a39229ce8f5466e, 0x7239b9e4bcd39aed9de292798efde73870ec7af55b9370c3543c6ac74eb09293b771a580cab89780441c3800cbce8dee129d58001c8657722efc3b2ee7261e1d3eab71ca4b5580079aeacc9eab00196f2fb91caee432f3aa, 0xcdcf25e6a9239af31de3b670e3b9c90d40eee4dc338e1abab0ae9b6d5ab09cc3b729a8cdc4b8700195dc865e1a8e1b4b129726f4de10510a6e84a6ba2d56e34b097b769ab40065b70c4a47825271cf70c7eab000e432fe57, 0xd5853878eaed58001c3094cd0e374a195754e5949192791ab8006787a4f0529ea10019ab3c682ce6e1b3ee7fcfc53c7968bd00e15c733432af2f4e800d17a75da2c14a4f29263dad03a84f6387d16001c865772397f2dbce, 0x124f21edbda49bac800390cbce186a39229ce79d09ce2be149d3ba20f04a1e86b100195dc83931a8e48a738870857f5800071ae17570f179babc0038d70aa4c78e84d5c0019a6ac7b5ab00067849eb059a3c8524931e5e70, 0x46457758929d67aa800390cbc53f54b9273ae346a053328e39d0eb224cf75e7a530f2f0b59800721979c30d4724539d0b962f06ddd138d1dfac400696d624a7556aa001a58a7ea9724e34ca6b2d5414829bdfd54001c8090, 0x1979d13d57864335300072197b4b6b0d5406353090d66e84a6ba2d30ed0e896171a0600065e72014829ba27a63bc3bbc07aa43f59800cbf96f4b39229e53b5895d36ce700c39e71e8cd4abb471a5f00c000cb797f4b6aa, 0x79049cc8b957be94b53000caf97dc865b1aae4c6a0180a1ac1dabd27bc5743b07b127a95debc052ae3dca990d4a0032f657030355c9eb0d2ee8c2a6a6710e10af81800195f2f390744e4c76b8cd4c1d9e908f790f6cc8ea6, 0x5263bb5338f72a250c83d277a1db52800caee400c0d57261435815fd4a150bc39b76e747521f1d4cf484a6a5000e41e53c011e1ede96a600195dc80d5d25ac1c9818d4a23c4a6a6794e6ce8ea5000e406a39211e251e5293, 0x72198dc314f724145cea320ee1e5debc3d1aa4f513c0221ad40065fcb6e434b66370c53dc905173a8cb583b52ece38786aa7a61dc3cbc5d444435a000720240493c877473b55000caf96dc80181aae4c280d4725a4b52b8c, 0x195dc865b1a8e4dc30d5d2c4a752ead0ee1e5de98f71da8878110781ad00065772196c6a386726240493bd794f203b8f0528e39d59b6d4a001c8018d4ba5b31eb070c53dc9051d684a75abd3120249e53c85260600065f, 0xd6da586ab93d2423c4a3bd792f283b6b7528e31e4191d6c0032de5fcbce49c7b95784579d1e9721ced960bd7d6e001c865ecb797f5a392031ac0a794e1aae1847bc9d6a3c5c7b9536ce85cb17a2bcedb5b00071af28ca6b5, 0x7941db5c0d5123a59e414e1e2e3ccbbaa72c57dd939e49c749da15f000e435a392d6c4adc333377a1d99b3cad61a4b4b1277903b9c7997755adc2a25149cf5dec3b23dbae00039070cf71cd8503a4e735b800caee435a018, 0xd70240c839271e3c75b00072196ddebc90ecbb848b867903c14a38e7566db5c00072196de93c14a23c14ab861a8141c938f254641ee6b6000ea9d7e95d0c65dd86b4000e44af997000e400c6b4725ad895b3366ce19debc9, 0x750bb9e291021ee5f5b000cbdadb5cbcd784245773e37a4f043caf04a2e49cabd129ce8494052744bb80039079a245e12ee5e2f103c3c379e149273d17ac4a1ca39574c350a7b865dc0014a295798f2c48eb9000e432deb6, 0x253aedc6bca78063c883b00f07c1ebbaf7685e75e00072196ca7b921a83bc7839871c6db5d80072396f2fb901aaed5e915d3d7adb5d14f220e49e28d41e0e3b5b000720e19cb8d41dee49c5b8d78a444dc10f763ae800391, 0xcb797dc8ba80f1ad9c339c1a823caeb92792e5ca709125043dd23be794f45276bd00196f2fb90723ad86aebc70ce706a08f2bae49c5bbd72e5383b0ef748ec1c6bca0a41e0dc12a250649efb8f77c93f5e000cb6e475b0d5, 0x370649d73ba77c94ce839dd7e001d7be3325af40014f22043dd7b98371af000391cb63575b6bc7501e35e929d7ce35e53c031e440f83d775eed0bceb6000e432db9129ee486a3a80f03c1c71b631eebb5c29478daf800390, 0x250f4de4890d78001c865f722355c694f724351d407871daf1e2bc0253af4f5ebf74fb004889224cf3760ebc000e41c93bf792f303c0904a6e9dcebdf3a0149ccec1000e472de5f724ea03c3cf77414dce95e3a0ebb60000, 0xa4e8887eb878af003b12a250f25e6bdf11e94de0eb8001979c8391cb61406a39229ce84293a25dc3c447b8f793ae0db128754f7128eb8000e475e2eed7daf00065bcbce40a7b92751af0db17673053487ba178af0029877, 0x7443bdc6ebc7804a35f3db11fafc0065e722e432d8501a8e48a73a10a4e88951287bef416087821ef583b6bd7826d929b8fd7c0032f390cb6e886a39222243deabb10ec6d9d86bc000e472f390751af1c30d40a0e48a73a1, 0xd7ee1b5db8d29ee4894eaa730578db19673ae38288534a6e85e11260f2f3c28800cbee41c8b9229a4a3592bf73a8cb553d37be1dc3c852786e64e76aa001979c8eb274214829bdfd64001c8e5e7203546a050724539d0852, 0x77c93ce83b62ec001c8b8d7521e888bb12bc0032fe5b2bc5e9db12a32064dda3ca7909383b80072196dc88d5d6dae35fb8629faedc938d0a3a95e0110d36e6087bb17601dc3c9767a9acc2880072397f2db90cbc3575b6b8, 0x1e4e71e4077324e30bb000cf59fb48e7cd0eef1d56b4d2a648cbb850a21dc00390cae145c98d472453ca73887088cf3087771e3c4af1792eced0f692a324ea1d89ce2227bde43c576c23c3b3d278294c288002f2ed095192, 0xcc0ef1e0bce7b7a1f4a672d4ae6753ea7000e4b5281a79cf6f1c67276ee65298ee759a940039272b981dee3857ee71db8f249eeb352800cbe734e6800792f31e6a922f4003353ced3ba5350e78d05ab04a6af32aea929a92, 0x783ab1daeb2000e6cf8bd1669aab56000d22749e62933a2f2dde335d54001e73db7b98e339252732f28f66a7001a940d395d4a00353bbdc71a95e0bd24a7a9400392cfdabf43e94d4aed5c368e2f853f386a50005e8e6a92, 0x3a2e24cb800cfce48bd6a5cdce67393db766f7b476af70ce38a7e64712f29e49d12f4001c8050d5e001dd3b2ce4f43433e07c7a1f52800cfce4b5797ad4a6e1c7ea7cc1ac9e43ca5285e800392cc0ef5e563852a3c5292bf, 0xcf45e8cb892732e1cf6197000069e73dc3d98e1293ca3d8001edbdc58065c0067e2f465f396a77645e80067e7245e8cbe72732539c4e6ed4a069c3ea7d4e0033468972af29e49d33a2ef352800cd0f6dd9e8932ef29e4851, 0x5825d800197d5f9a5caea7cc1a6b343cad298e14a3aa2ee949e367c7a2ed177af076fa95ec3b1cf406dc617700196f1ae5803606c0065b2ee5dc006b272ba9c0001a79cf734d197ce6e234a66e7558e33e2c1584edccb800, 0xcf65d95fe6077a5dcbd694d42250cbb9ccf8ea94ab8d748f203b9927185d80067849e3b9d23a400053c79385754654cb800ce6e1b3f14f1e4e15c767c32aed4bd000cf1a2f4e177ce65eb3d1770019ab4e976d16f70bbbb2, 0xcd4001da2c1585a7dc4856d40e931ca527801580066fcdae55d2000d00ed160ac22f4e274f392cd39e735e7370d9ddf2e864a4f5de011032e0033f6a0ce6f784797a000e404788f000e1b47e79728e39c90f22ee00335678, 0xac8cd1a67b7a27bb45e70ce9a04a694e74065c0067749f9d1d3bbecec644b067ace79a5c90f12bd9d0001eecf2afdca177cc19a847a4f76af49e1e87d160002b2c15859a9e025239fa133d8003dcf3debe7a3e39cdda88f, 0xcb78d72d02004000334b9229c3c5c4399cfd9c9c6bded7da740066057eed5e96aad0e7c5e2e8b0019fb39855d402533dbdecfa001c8893cf6001c3177cfe53c7967dd019c1c7197668b056118f7bb9d80065b31e63c00197, 0xd178e1db3d37bfa1748b8f76ba7757e70580e65ea10ed1600047e69d17a97482bfd3af79c4b9bd41a2c00677d3ae273867dd4a00334b9211fa2f3be9dce19f5292c1584e35d939976ef48100eecf9a1cf8bac78aa4b45800, 0x582b09c4e9ed3c001c92bfcc0f49dae943e2f15291d21e2a53563cbd4e000bb678cec23f50e94cfb9ec3de8b78ba7478b9bd4a0033b08f32fa019a69d49fa09eeabfd3a001df3cb3dc94d4aa927a4f174a69d0019a447b92, 0x4a6a55490f27a4ed5eee94582f597887b5dfac9d8ebb0019e1290f1ce1ad800176cf19d847ea1d299a747abfd4eed5c4e9ed223c75905172eef0946b4000e1b34b92cf8ef447bc571a6ddcb14e7139c0f8eaf7a5ac80067d, 0xf79c9c6b8c3246480014f29d98752800722730e60002ed9e33b08fcd3a957794f1e4e274eea7d17a099a3cb5de000bb678cec23f50e94d69a09e1eb678ae3578aef7caf119a194d76f2f3a97d4a7aeb382ef001a09e5bbe, 0x710e65cf67ece59f1c6ebc72c6dd778004a4b05613c076ef48f8e9e00023ccbaefd3a00334b9276894960ac2780e65e907b29ce25778002ed9e33b08fd43a5177a92498737416b6796cd345bcc779a74e669ece0f5b52ebc, 0x19a5c93b6ceda45da3b50aae24a794e73d9d8003b67a7a14f938f78074f3b000cec7bcf78003a0735e1e76000734e99f278abbc00176cf0648c9000ced9a44799232fa7577ea732400334b92ceebbf4f6707a253ca70f1, 0x5dc57f4b0d57279d9dabd23d61ede2e7600195dc865f2be06177393d61a486a67676af48f5bbdcd8a514ab8c798f2cc8aee000e434b850cec000af8181aba59772ee000649db6917a78e0bb2efcfe23cf7e76775a2d9a1ef, 0x74e149c314f724f24483ccd8294dcebdf464740bdbba7684983c00072053dc90d571bad448994120f01da110584f8de9879122001c865bcbc6dc6a39229e539c5b960a06d8be3a171eed02912a328f7de62530a40032be5f, 0xcd39cf3f38d713ad43c1940aced31c17b788e9887891000f01c69940f0001c88180a40032f8182bebbb3b6b01aae34b085270c1e1dabd23d6441e2818000e406ab8d0a4e18a7b92122f244807879a1e000390cbe6dddf878, 0xcf494dc73cc31ebb8001cdd23a15c9669ce79f9c33891223c0afb8e25263f4e3c9cf47ac00391d7257c00392cd39cf3f38970c245cc6b875043ddabc025224400392cd39cf3f38d712e1829091776ecc9497b76824400392, 0x79fa19d08007247adcee79cd39cc29e6bd039f961253ce0e38a6e75740e60b0ead71a57d770007259a739e913d68d1772efcf214dd939976e499616703d60031c3d35debbc001d346873748e69ce6f29e01f27a614dd93b7, 0xce67adce853cf39f9773877b4f75d93cf77e63f3568671cea14a8785dc0033ce69ce614f40e7a77ee1dc3800cf39a739853cd6f97433d47afa1ddb997d00e85df800cd39e5d0ba10019cdc367e71253dc9053d039ac933e5, 0x29a65dc32c24a6ed1c73a124c4a73abcf3d6e60868783d6001c8ea93d6001c9669ce79f9c31eb73b9e429e815dce24a6ba032eb0929bb471ce8494e652be651c69970019a739853cf2e19c3bda7baec89499732e001c9669, 0x21af5c880007259e734e730a79af40997cfce19c49eb5dc4a5da69f77e7b0f5800cfce2740ea176af74886875dc499f12ee001a073f3895dc499f2bb4d0cb09ea3d276ba1d77000668159770007259e734e730a7a073f389, 0xd42ed5eee87cf4f39df8770019e734e730a79af3f11070b9c12917d3d81df432ee7caec43c077000f51e7877cf4edf400770019e734e730a79af40bc05dcf3f3d3bf3d87b0006863dcf95d967a5dc00340b86253aade0110, 0x18e08867824c000f7877c70440001977259a739e790a7a07359eb0eeb0929e7071c5373e110cf4ec91a2337401dc00670d039cf403e5765a18933d47b84408800076eb0929bd1768e381398f77644000669ce614f3c877, 0xd265f5609eb000ed5ce12b3a000029abf585a4ca68007259a44867329b9e42997d0a600340bdacdc5f400392cd39cc4909073ba14a6babccd8ddf014d001a444909039af234e1d066cee8a6800cd224b39892000e4048090, 0x1a04a78f2ce0f05601127b27ad4a2ee742efc0038770b9cf3f3a10019c1c285570e000bc97c758bb8003c0c77a64bcb897087c33d3bb3d60033c05329a740f5a4c77ba1f509ec66da68a68007a4ea895e7c7387b000053, 0x12457b3a990326069cb3bf1240032d990320001c7bbf70c579e769ad28f04af000d02e19cf3da70e3c4af3c071af973f699708f900f95e00196f1ae5a03e07c003c071a1edf28007a8ed0bc97c72cf68006882c19c9c23d4, 0x71af8c2a9ee768f68006810a6f68af12a77e000299d0124ee9c3b8629d8eb383a11dc155e5bbe712a4887688466f20bdb9f320ec48610c00014ca7ba12bd8e8790ee796e1c00670d025e5ea3847139f8af0000a67419ae6e, 0x528939ca3d17698e31bb9271e4af42b86773abf4a0277b009c00638cd3a0dc33ab257a15cee37001a69dfe84794f2549bda00199f453bf000e3dd5e83218000299d0124ee9c3b86218efdd092a7b43c73781a124001d4be5, 0xce79a5c914ed5eee9e96877c41ecf8b89cca00339b88cd2e4b303951dcf231d0007659c813bbac6f8dc0063757ee51e924cd0eef71b800cf9a45dce37d0ef8dd5686cc8ec029637000f81f16865e0f671b800cd1a25e43ca, 0x3d98e74a38970c53f1b8000a6740496afd1d9cdc367f71d9f8a78f2cc8e174266fcce430cb3da79409ce789200009f3767a71009c003b2c6f9cdc463acd3abdc914eccb9a01392bd13a516039c7959f35bbaa04e0031bb88, 0x3e21edf2b8f7126e0a7b8bc74001c790ccd399dc710c0019bc0d63700014ce8092666cd895e6870da535781ad265f74d2c0c6eeab4417c73ce84a70920019ff4a6373d83c42ab89c6e0033fe94754f031b85571a5f31b800, 0xcbe54413026000a4f3e1d239ee39d5027d28f333467600014c95336ccc65b55385cf79a80067ccde43029e3a254cdb3319670aea71de7b3e2f931d0000a64ab32b89ccc0002992acfae6f32800cf8f01e53bf71ceab34eaf, 0x762f64bde76000580bcbb2cd4000298f2d2ae1b57bda7a5a50f8bc5c7400199b36d34f6800678d0814f37e371258eb3e10ccd59db3fbb4d5e93b5282671209c00092d2214f503b9c72f8b439ec7aef61ed02604e09800659, 0x580068003bd24c53741892cf9a1dd568a00053449683d06000a68270a7a554abda77ba6b43e66255a0de963a743a0c000270a63cb1d677d060031b892cf814ccb3352559c33eb89cd4e58773be71843b3b6770019fb43385, 0xd5e49def68c7ba935f0800720f39dee6471cea86a050725981da92766af883d9f171253c87ba5cc2e5dcb17824e0001385370ce38796890019a344bdb0019e013bb6d23a171c668218ed74710c000f380d3db22014cbee93, 0x254f035294e7cba5ce809273dabd613b42c07b9d3e827ca0033e1f172ced0bce9700014c491d0585a2c000531247415fbe1000069f090c77a440a6e831259f343baa0340000d10c7b6efd261cd782f31db092cf9a1f44be1, 0x798cd5e5bdd49a08c0067ece79a5c914fce1abdcdbd1d321ede908f256e57300f2794ea9e3a933a274f3ab8c790f19de0235e0ec411800c6b96811823000f844968bd439c34be9c00009c2994f7cba5c00386cd2e48789ef, 0x31fa39ee2f000009c11e7ece79a5c929552474de8ea60f7a6529eaf1259c33e14ed4a445cb3b07b25e0e980004ea5734b92ccc4ab386afc74e70e9800cfd9cf34b9229f9c1cdeaf0462533dbd276af7b4a1f1d54f174ae60, 0x75d9eb513e331e74c0067d0aba81e06392220033f673cd2e48119ef72a64b1c3d37ad9c08882300008f3f673cd2e48139d35e0cd8953c6cf79c0773ccd5f98526bde0460019ab36796f180067ece79a5c93d10f6f04f63aa, 0x7259a739bd30f2f0d4a2f05dee25e3bc8ce2f55ee3c70004a087bc07b8001e9bdfcd79c9e40003dee483be697a79cf35e7278e0033f673cd2e48119113de74f422935e0000c93d376da14f7b8fcd2e18896730f39f8bb3cd, 0x36c001c88540aae942a00077af15ee67370ce3b3f66bd0aeadc93981219e5e98795e3a89ee000d0a53c793897567c9d58007403cb37b9476d9ac0066911fabdc93d276a1ecf8b8d71253dc5b9736ef70001263de1dddb1cd, 0x722f33323c57920614abbccde06000657cb797dc9bb574a575cbba249a5e1c63a2000e432fbb5464351c96617ba53b3739b779a91d1000caf979c865fcb6e4c6a392744e8deb14e0ece1330bc12f0e5cae9b673ee3c28a92, 0xce61500c3d17681ec286af738f4b3e08f755a54e93ca03000339e697259c73814e710e1330a332f0e7dcbe7c0a00032bb911aae4c2a0941260603d07b7c806000657cb797dc839336c141dabd27448c8ae876030e5c0c000, 0xcf8e5f4c6b20a8e1731eb10a00002a1b7ce4eb1d22950a80032bb90cbce4c6a39236ee31c214e1dda5b37b9a72a5edd1854000e1b34b92030a4dc6850734935d26611dc1400038611e14828b97cf9a35dae702f81400067e, 0xa0ef5cd2934a0f0c2a389ce1a3c3b08fd5ef49da9f13a41e9e8bcb668150003b3776941e8b9bd541e800673ce4e394ae6f784e903c876000e687814f724e8334e91ce6e3b46e72d02f5886854000ef5cd386030141cfe69, 0x5de1e745389786a51e2af178fa342a6a276043c3b00077b9cdc338ecfc1d8a78f27139bdca3c272aed83c912d0aeaf513c575c7442a0540019cf3f38e77ae484867974cf4ddb6720f3a15e7b98cf4149ee2950a8f343b000, 0x667a859ae6e781a04f8ac17685740005370d9cf4492b29f9fb3e3b5ce0e14be10d00014de91ec7b43500009371fa144a000cf009ddb0930019a447b92d386483b3b671fa143b8005e0498f7b920ef9a5db3d370d9cf489cd, 0x5de94b56232000f03531f1712ed352ac15de001eebcb49e8c8000271a814ce82951e58e9f29b63d800029e7f712e6cdb05536c00332bc07698e7501b6000ccf4e1900a6574bc17b0019e3416bb796e187917800014f5b14d, 0xa6e15c68f173e003383a1726e5000092c6f9ddc9990666e182990e2f3a0752e6ecd4f75c48557260004967c0a6e5b3714e1dcef9c610ecec4380067c79da6b43baa7260003b68a667a733e6890a7a874b97bd5e7b119335, 0x747abf476897560003b05321ae8d493aa7839f047e8bd26e8c0007621a35029e8a464ccc493c1cf83c9ca3a025453811bd172ce7cdbba272e43dd18000a624b3e3b0d28f38c83b1224bc5c9bd67440002ab9373ee8000027, 0xc74001e63de4a0f900067cc74ea8f8bc066acd9e5bdc0001d9d5e97d16f87383da001a4449bc70ec14de4e6e1dcf2de5000d2224c3b3abd0f9f34488fcd0f2400295524ef1e38000ecead19092d0fa5cdb3c53e2ef0000d4, 0x71e7bd4a0ee36ce20b03dc0019f029bdc1e2a55c73aa759abf4a1f178cf45f1333796f90c8e7a75a73d281d20019f348e73cd274b1d3adcae9394a66c39ee64e7800718f2c0fe57000a4ce8bcb734ee492ac14a5a0737b95, 0x1e59b8889b6764b09cf96021c580002c2582f7561000c6e14f40e6e1ddaa31b80024c09dd5bdad0f9ac00673cd22503b3c77b4eade4e9779798d4a66500009f39eaf1a814ce81b63a47c4773a9708f7331800ce79a5c91b8, 0xc6e5e73a800736f44f8e6f00006b3988fcd2251e3bcc0eef29c4665796f94e73b3cd800335bce2fb9b1606690ef9c1c969129e24dd1be57ca0033990dce41db36e6c0005833697d0001d886853d4a5f71be81ce0cccc8295, 0xd040000d673cd21dc4a076757a5f363350f59bdc497a0ab9b0006911261d9d59f1d2ef1de4bc0d04f303d1d10f4003488930eceacf8bc9d0fa5df166f780a51e5e75cf59dce7e8200008f506770019f1d638e712e14e9670, 0x70c3c125e96771a4c0019779af34001ef32e65c0012604eeaf439ebc6e00013bc24a6000f5be13d6000868270a6248e81eb4a79cb1b9eb00014f3894dd6ccccc86a12f1a519ae6e2baf55e0681d0443cf59eb0019c1eb10f, 0x32e14c958923a0afc9580032e09c29b9ace39f344eaf1a8e974392b1e453def3add2d9f811e7b0f6445f1294cae4ac001973a79e1d3197000f5749e840eca55d5e977c39d7498007aaa5149893219a41d43c4d23a3f34b8e, 0x1d929e73c6f9f9c33cd75d9e83c3e05e3a89f18220440032de35cb4088110003d61d849e8571f9a5c32530f3a131be7e526f35d767a79ef833924ed264af4168d71da88782f170af441082100196f1ae5a04208400671, 0x655da97cd1d9c0ca800cf009ddb68571f9a739e7e71af083cb86d238e094bb5d30433476a3d7b99178bc5d300033c02776da15c7e69ce79b5e46722519c74c00011e63dc73cd000f68f58214a624c4a685cd21e411197, 0xc6b9600e01c0019e013bb6d0ae3f3490cd1ee39e16730f39f9c3638496150783c03e4bc5c4ea221eec078000cf009ddb68571f9a739e7e70cf0878251712f44f90f0000f35e08274a624d782f1d22e35e0077d30655c7699, 0x496edd28800cd39cf489eb0ec94c10e85c6f9f9e29f27139fc48e981e05f5288910019a7399eb0ec0874c0f02fa945e1000723acd288001e0433478277859e1db68571f9a739879cfce35e01f25e2ed1ebbaf0383c00065b, 0x464b0526670d3c0003b3dacf9a25e497d7bbabf4e800cd8f5f3f6917938e049bc7778f2d4a680001a4449876757a5d9ab890f58e00066ccfc069ed1eb04265c4a699784945c4e807ae000f5876127a15c7891cf0f7de4672, 0xd2ee24db6774a4ee753000cba6ecdd800cd22503b3abd2ef1c3bbcad239f047bcc75ba7f49657d40a5331ea400024c3b3e52f6ee7500002bf9eb4f800cfd9f348bc91261d9e3e9d2bee7f4bbadce46db4f16177257c00678, 0x374001de09312824756800d01a2b526a9ce7aac006a932f9f348baa126f1f54800cfc57ded0214a624d78e850f0ebb54800d081d9e3b33797aa0001bad01a2b3d334ce79a43bea41298e03d1bb047a9b538000ecf69d5e91, 0xd620003b3dad139f358000d1eaff57e8971c1d9db39549624753800cd6f3b1e80002a03b1f63c02200008e3e0118f004000c798f71e000cb98f71e800cb98f31e000cbb93b27000cb2544ea9d50006eb456a7d51aad49ead]
private def sub_c_0_1 : List Nat := [0xcefacf5beb90018f75881acefacf5beb8001ad5ed69dc71adc00093d69a451a3b7d6a00013893128bc348e69712f5f39bc2cf5aa75a0005819cb32b34d64ed3598000f4f69298931287cb34bc0ce608759000d4fabc866b0, 0x2e40031a9b03600031a9a8d840031ae592b656c00635cb4634c6800c6b960ba1740018d72e1a3d820000b6bed800031f00fc79af8003e5d71ae758ebbd78003406bad76003363d7cfcf274ae38d6ef79e66a849bae8006b1, 0x1966ed9c638c0032c9513c9b14006562a39707c8f900195aede5c1b8370001b0d85b049c13d28d13762000cac518a3000cac4f49e800cad9709c1380005c8ac98ba01b0c00635cb462cc5800c6b964ac9590018d72c172, 0x195aed8ded9a0006e0f9963b3000659bb670365800bb79611feca0005456cad9001961562ac0003a122c74d92002ede5848a91400656bb63a0740001f3b1c6e6c538d4bf64000cad96b2e117d8e0007c8dcd8a71a59ec6, 0x195b2d1222440007c8dc023b00ba18d2b7b0cd8008d85b05562459673216cecad97b3367ed10003e46e011d805d0c695bd86023621b0d85b0764500d92ab259cc85b3b2b65eccd9fb40006cdd9d1c367800cb376cdeece, 0x23037a986d200195b2d11c2380032b151202404000110111362913bda20032b13b27600008ec02e8634adec3011b10d86c11b9b1b686c91c732368000cad76c718e3000047606c12e8634adec3d8c023626d0da248a3a6d0, 0x8dbb54005dbcb19711de0c001b54aa60b001b58aa60a2a80030560bc18da305000cb797caa1540018d72c953dac002ed951cb26f4ed4b4daa002ed951cb99671a9bc3b254a596d400038c8091cda5b4c00151cb576f2b0fb, 0x2abb5c0065a618c300065941082000011d800236097431a56f611b0d87b43688e3203b5f629c696db4000011d80023621742b7b276818dd866c3608e3203b4f6a4c8c172db066d52111bd566d7001958a8908210003060dc, 0x1966ed9c9db6000a8adc5b80032c2af55e002ede58479b6800635cb05a0b40002a5b628eed90018d72d65c307b6000635cb3970a91520018d72c16cc2e0036b956c2b85800617c2b859bae1500196f2f9562ac0031ae59, 0xb140032d99933200312964bb45900065b2c859000635cb058f12800cbe89112000c4189312b7ac440032eb44c4200310e22c40def10000cb25472e1d9dba0032d65c608c10002624d95436e000bb69b136000bb797131262, 0xd8b88b1058acd39cf5867ad53a1129eb4d57b7949879d65b7d94e99a93b8370800c4588149284d0988d436e00019adf06df0019752e6de001ab7456a8d56a4f558007242506dbda974890b2199a2b8f6c5323b1400335d8a, 0xc49b8400623c48def1200001785c0880861882362ddac4173aee37ac4373ee6ee1034f5f4067cd23a5449b8e0ed9a57dd8ab1400370afc22baaf712372c92eb708007cb9c771000cba4548a800cbabf17e00002202186208, 0x64db9a8c0662b103373000cb797cac158001b9372d15ab270f73000cb376ce19c300196b2e2ffdca00013e20b9ec9942d59dc8001c88c91920031e9102c92eb7180046e431de91029a24b41e7cd0eea888000c4173ee6b7a, 0xdd00032e8d81b0000046da2d188b10673d619e864e844a624c4a6b4d52a183ca25468f3e8ad163120ee066e700196cc498900197d12a25001b8710dccc4173dbd6c06098880d66c7afa0064e7cd22f274a893782e383b285, 0xc1d702e0b68dda0030560fc1cd9f070007cbbaf76000cd6f5775800cfc08d786730a609dd5e8b22244919691794a51ecbb9711ba4146ea001964a882805000335bc3dd20032ea5d4ba0033489450a1db52326a928dc6c6e2, 0xd9bbc779ef400054b796f3001bbb6ecb1de40032b1511f7bc4000238f11e9f993607b0f635164de00032b65c26c4d800152dbbbb8aa6ce3b52c777800cb2544ed1da001966ede5c379bb800659cb87f4fe8007202604c000, 0x230000119fdddfbd37aef6a2a5937298823efa224c7808fbc4de9bd00144b776dd3fb4b46f1bd0019632b5dbcb28f06f1bd8e237800656cb447c8f800c6b968c4188001b58b46f59edbd800635cb46137a800dde7f4a96f0, 0xdefbe800658cb8a8f7c8001b9b1c7c9364793d4b26f82ae5bcd08de8f0550ed4b1df00031ae5c34268400635cb05bcb7800c6b964ab957001bde215122a9be0006f523110b7b800d8e3e46e6cdde246296a3c00195b2d118, 0x51bb348ec71f28f28a036834d6b7d6fb2a9bf1f9efb00055289083deb82b7e00072020c418002cf833406abcf59cf348940eceade3e8a0ef9f258c0898c19b7d800c6b9632e1672ce0011e136d8fb3b6d0dea251a8ab964, 0xbc9bf0003911562ac006abd15a033d6730ef8e19a07acd225356b921e208de5384cefbab30979d48a4f74876756e2353028dd86f77c6fbdf60037ce8ad01aaf3d6730efab752293dd39a44a076756f29c43340f58e011ea6, 0xb6ed49b28a5ba708505c2100196505a0b0016d2de349e020037f475231b3778d12dcb454abeffe000037e9c396bbfc00154deb44b63ee58eb45766ef1dfa70e98efe001964a89e2dfa00327efcdf800328efcca5bf00064f, 0x5c00234ef98d73dc8ff0200055f7fefb00176b2768ad01aaf3d6730efab752293dd39a44a076756f29c43340f58e011ea6051bb1c2677dd5984bcb921e3a46ee6ed686263709bddf71ddf90abdf9c0108db4e02d66dedc9, 0x778f09dfc3077c006592a2778ef0003b5b3b39e691281d9d58b96d4f9e1bde123022035d300d6001c8888110001c88b91720032eb396720032ea564ac0004c64edf11ddf90ab159c0ef9337e0800327df0e06001c802e, 0x709984bc855c73c112b339bbcd66db86b889378efed2c16618c3e150d60032d98730e0031ae5a30c6180068ad01aaf3d6730efab752293dd39a44a076756f29c43340f58e011ea6051bb0efac6c3178480b678dd7754b9df, 0x3bf378000e620b2d4ef800cac5448290500195aed8e61cc00345680d579eb39877d5ba9149ee9cd22503b3ab794e219a07ac7008f53028dd86eb3beea030361c90f14bb1ddf90368d2592ed64e157bf108e4f15876b7f421, 0x9b96896906b0005472e2d25a4003406abcf59cf34894d5ae4878b34d141dc3d1bad498e33beea0303612ec773b5b3b7f293dd21d9d5bca71008f53028dd8e1330979cf8fc8560368d259035c4034337a24be813e1ac001a1, 0x51bb3671da0d7be3661670d6000dd68ad01aaf3d673d481df1c677dd40606c6fed9c76b7dead4bb086ed6691288c949ee90eceade53886681e811ea6050f67763921e39f23bf022c80b9f906b158b39a1c40db06866f6f7, 0xc7008f53028dd99df750181b0e4878a5d375bf835f001b9b1c9b23cdf1452894788f459f7c8362afbeb7bc082c80f64786b0006eb45680d579eb39ea40ef8e33beea0303637f6ad527ba7348940eceade53886681e811ea6, 0x6f7a2b406abcf59cf526ad5101df1c0cb6681eb638f9a28d2f7e449a25688ed6fa001ab745680d579eb39ea45262158ac39892001c888510a001c88cb19600345680d579eb39877d5ba9149ee9cd22503b3ab794e219a07a, 0x2fd768bfb8f5289494a8f1d18602ee19e754e3b4a6af77b989f2127302ec4c0000cba604c0800cb6678cf00074e6033b38c300001df3a7300e9c0065b2fe5fc00635cb45f8bf000cee08f39855c7276908da58722e6d2800, 0x61ec3c0062274f886e632744d455d3800c458833f691b9b45c65a88c48dedbe83d4490e613b6974e000a9167db13d4c08002fd768bfa9452aeb1d538ed299a5debce725983466afcc43c59a99376af8b562f130060000392, 0xc4a5fa7af050018f80b7040018570d6196e986800008dec6071f6bec78abc072ac74ec3d864f83ce86ab5ec521198b814729fc471d3800c2fb2a62f02000371dee620018337746f77a0032ca1a4340032c9513ce79c0065a, 0x2a396680d6c3b2764007075adc2400151cb8b596b000e0ec3eb1d2ce11c1c005dbcb092384000ac3b6957d2aac676982545a25bbb838009ed584ed56100195aed8d7e0c0032b1511ea3d400658cb8a9d538002a1b60b3952, 0xe1923383f06e1200383f095b879f8560ce1b5b1822af9f1c1c004f5ac1b77868002a1b1c0463c1eb89782469416c1153cf8e180031e704011406356ee1ebc1b8570b001c1cf3adce134a69b304d9db6a7c1d954fc280065c, 0xe1d44b87800609b1eb19d51eb3e23a9ffe1c0032ce5c3fe7fc006353386700063cc7c057820082fc5408c30f619c267c1e741758c7af0b8d55ad567090005456470b000540bf008ded8f38270554eabf85ece3b5bca7aec7, 0xbe8a2c0065d58ab140065b2da5b4000270a79cf579d01a9a1cf6697cc6a50e93c6ceae6c3df117c5c44000270a67406a697ceb9f19997acaeeb53cd49646c0192301bebc44006c7db120e29616e20002eda574ae000f39ff, 0x528a55d568778da24298f1cea1edf13337979b8e939b4a59df3f3acd2344b63b049f079f6d95be1f58f7893d2763d785c699715af061c64afc4388cc5c2c61cb6d3058af6489104031986881452f2a2d9632d923161522aa, 0x541f0e7c04e600b2008dec6070a80b02a05b8499c558abd459ffde53e196ad9609c1a88016001bbb6e952a8b2cd34d1000176d34a690013e23612465a0032b65a2484900019c2c9c24a83e1cf809cc0008ded88b10181, 0x5b3c3e9a10148b5f388800de276a3870f00185b65cc574e0007cedd8daae400658572a2c003e1cf809cc01642a0a50298f152b9d73f3aad0ef1b4487b7c4ccde5e6e711abce939b2f595dd6e914a59dddce6974f8680b016, 0xa03833816be8e13149699972e4487bbd9b9c16863a24a0706d52083bbbc480039018e31c00391cba1682d000cba4b4968001c7b2c0463ed7d8f10580e8e04609da3c9f920cc31598a5af8002a7e10a2e80ab9dddbc9d3adc, 0xaa7b1d80880b28fd952083bba038003911002000056b9fdb1789800010f873e027300540b20169edc2407b0f0177688c46aded880c0a95755a1d4a3c6d1214c78e750f6f8999e7ed5e749cd97acae94b3bcf83ce7fd0d563, 0x699bf224da501d44a206d802c000a81647c39f013980302a50298f152b9d744eaf3a4e6dd568778c1edf117ac41888046f602d3d88c709bb402c0780ec9cc3d867119f1c48f39ff43540706702d7d1c26291c333c0f89a45, 0x6681e811ea6050f65c90f10d7883116e1b9ab39a1e2444805b66ece8f11ea3a9374ebbf00b000c49889bde8ad01aaf3d673d49ab544077c7032d49ee9cd22503b3ab794e219a07a047a98146eccefba9c90f1cf9bea3bb4b, 0x12a2540060ac1d93f28f03ca795624800d5ba2b406abcf59cf522930ef8e1ac0ab4cf0d21a0008ef45363a0f00197d0786b0006eb56e8ad01aaf3d673d489743be38cefba80c0d884376b276691288c949ee90eceade5388, 0x84376b27293dd39a44a076756f29c43340f408f53028dd9985c90f1d239f00b60ec15705b40b94eb835b506bb86d0d07c348929599cdde86eaa9ac89511108df98ac23344ad2ed88d3100b201600037363d50b4a0032eb91, 0xb9e0236d168bb588b106e6dcf9a77407772425356eab02cf283b0f1cf4cd35f3ab711acb37a26d4daf800434a2b88993ebe0010d372d12a8bbba1a000a93454e1c340006eb56e8ad01aaf3d673d489743be38cefba80c0d8, 0x3f2003116206d8cdef9dee6dade700e126bede40065d3f87f000076757a5cdb3c766da71e667c3e39edd68784bc0032b65a22845000680d5abf48aa5e474367713c1d479bc6c800cbabf57e8002fe5faed6e6001b8710dcc, 0x2ba0002994d66664350977d6c5e19ae6e2baf0340ac17699c0a7b9e3dcaff3a15d0008ccf8bbb57e000a6b33d439e029abf2ee930e8694ab6f157787b3e24a9c4977001a873c36a6d23c53b29452a94b5655bab60032f9f9, 0xcf6bf757e63d0cf77390c97b2f521d2ec10b5128b1da2ba001b3dcebb4d0d8a6e42ee003488930eceacf8e87cf9a274bbc7b9d768fcbca792d9f10b4378ccd58ca942baef1d4a72dc8069e72fdd5f98deee727a8ee68b212, 0xa8878d6a1067e83607b536ad9830bc000cba3d87b0007222dc5b800bb593b115cdc436d1a464fb9cd0ee7b4ab6ede6eeefc0119f348bc97947e44987678eeaf4be89d0e7c43d3c666a5754a287778ea539177034f38a6be0, 0xc46a1b3f0c98740219ae9d49b9f344eafce2eaf43bd53e2f59e75bdd23a5f4f3b93f976807dce2bb9384c2a216e0ef7e1783b5bc6351ee1b03db8517f57e548b3d0101e002024ad0c0afc003910c01800060cddd404f7000, 0x1db3c66d76da15c7e69ce6f2339115ce2bbc006226f61d9d5e97ce05f5606717b5a1de717bc438833e689794f274885322c4508addcb9ef79bd3a10aaa88af38971003caeb69567414bc0000ecf1ded07a78d8894a25e, 0x66a074005dbcb00a815000d14f6ddfbc1d0e0680e9947c4ed0f881d00196f1ae5803a074006c0022718acec5017b40042dc97098b6daacdb45a186208bb5629a1ee1c4373371ebedccbea5d0d946eeec6c8002f0bbc13bbb, 0x22a650006e22180743b0ee00009c29e8a77ef6ca6bc1125a1f3e689d5e075cd3a5224f6415127d0c7b5e5b881dc074006687c049c1500029a24b3e689d5fa29edbbf78209c29e7773e075d6b9729ee273a9f1054a51e03dd, 0x1db45333d399f344eaf1a9990e91f1528f1732000d1e49999e89d5fa51e9664001a2848890cf2edac5000d63b997d68f975991e93db71dacb34ea4cc09774b9b6ab6001dae911261d99aafdd3b9b1ef6727b60000d0ee, 0xdb4abe982dc971b6d316dca82c136ec751b33e0ca6e697556f70b435f77703b6841262536f691cd265f398d9000652ed621bb97317d3bbd6356ddae80d5762b3a115c70062ad800ce99df75674001a29c969029f991c4e74, 0x7221b837000722228450002a5a8750800dddb7656ea1000247488947b5a50003900f81f0006ddcf3a04006ee2a52cf3c800c2db2cef4b6ab600008808410718acec5017b42ed6c01c64048e6d3a652d986616c2fb667e168, 0xf802311620dc3735a1afbc48deeee2f00ecbbdbd678d0894c49894d69ac747e91d299a759234d6ef5dce67371ccd194e7222a65f7039a74db79138f8225a85ec480231bc69355ad462e35b000c45b821588a0dd4c751800, 0xab636404208bb588b101940f9b9b5b621bb9731a1afa6f6eeee7eb16f4ed5e93dbd22f2b59093769a983b3c7d6014c48326d2fa90db3897c89752867e22ae95c46741ee89942ea1900462acd272862ea0eeb6000653735da, 0xc052140065d676cec0039113c278003681730b38a0000eceaf4bbda78f9f864e387139d74eeb250f9c97ed31df5c29fa712000f41d99e3e14001ebbc97a0f78836a7ce3be800093d69a47593d75fbaf80000b023b14ac9c6, 0x757a5c4c485034bf7597127121ee42800cd6f8b890007e402378918c458803b6b0756c9b4bea4e259b242afd4bbac8db485000f69e5076757a5f5837bc439b1c42fdd659bf5338939c89a93f14df82ac4f485836ced9e0ba, 0x76853c78b8b71a070e80007239743e87d001a2b1ebbf055a39c76af24e0031ef1576b9f015127d0d99415000cd649c93800cd60a815000cd79a38a800d6c02c08ec52b271aad8d9010822ed64ec43772e6343b9faf83b6b0, 0xd3af2f6fe65cf8f291266918f9c8e8294cfda7e0dbb97b2ca5c69ce224bc56752672d4e5c583b359bf3474ae153148cd484908001c88a9152000a9167db13e747000cfcda05bc2d7160034d3923a19f343b8e7c41ecf8b89, 0xce241883000c45735bd808d804f48c00bda176b2762088e561fa52613ce2f7e69a0007af3967a0ece91e7a530f2e90006226f789004011277bc48c64ec41a280d63de2aefc9390c4987343eafcd62f043b3dad6096dcebf2, 0xde24635b00b023b14ac9c6ab6365045dac4588242ee1b9ad0f1237bbb8dea4207cdccbedf9076d0824c4a6b4d23a5334eb2468f5dc3673668ca410997749a676f6e0ab54c74d10620fac5ec3b8d4678c5c526908001f2eeb, 0xd68ed28e0560ecf69d5e97d22891079b654ca468885600189311620668ca755d18448711ed54946fa8f5b000d099b51c6a300197ce21c4001830b3cb3d3400363ed88a521400011d8a564e36810108235b47590921000008, 0xc2f3f0b446ec19b0157b04da1a696b4b8db73e371aacad788370dcd687892ee056cd8f5f40291cf9a45e4a24d2afc849d15782e383f8614b6c8ef4cbb332158003900fe1fc00391cba26948800c41891bd6c0db73e35b6b2, 0x128fcb488761001fd935184457d6f4a23333a825d01646e1580065f44488800008de246311620cd8f5f4067ed238e049e9d0eca1739326a63463852a6001768088084112136295938da046c80bab72008c512db04ee42986, 0xd64717536e800188b10323648c075b6e700193efaeb6001768088084112136295938da046c80bab72008c512db04ee42986c2f3f0b446ec19b0157b04da1a696b4b8db73e371e22c4015b10ddcb98d0ee7aa6dcf9a44c077, 0x54d9fb48dcfc7024d2de9da552eb391647a1b887b056001b01825dac9d88373d18dd0f683be841279cd12e9432f73ce2343a937736f716001a4449eb0d481d9d5e9779376b11620449739a1dcf64dba356eab02ccd356549, 0x34c00259cb85ac3640000b0220236295938c8206cd5bd032002b6cd0ac0000401141036405ec52b271aade819004ef78918da176b60484a25b6242b0430d85e7e46e2d0abd5660cd34b5a5c56bdb73e371856e2d9b1ebe80, 0x1975652ca00009d9b3c6d3893f48bb9e2e003363d7d019fb48bc9d2b8e049bccd3b9c9e83ded63b886c0f6a59c5800008d9bb3b6d46d2cfb5408a69d809b3680d934c62d530e32024729948400120226e1654c0031a9a6, 0xcf5a77397173e39d74fa930f14b029eb07939f00590128c044842d9d9d88b1005a5943da5639745e4487bdcebb953b8c22418f88497c1bb9b0ca768b3162ca53a2720074558cf19000e44588b10019a748b7a18e89210718, 0x109b0f3b04a59a4449876757a5c29bc7cf9c5b11620cfda7dcfb89ceaa4f591f10f065b8cbb1e34449bd28572f88f1254c25a57580ddf4e7c64000f51f173f8d000d2224c3b67e73eeaf4bb89d64659e3ec00109b0f3f16, 0x1efa9a565cebb95391771844831f1092f83773676b7b5109d93943ba2e2cc58f1d8760000180662dc7400076757a5d4a3dcc77c70003ca709a444987675614f58620dd99959a6383266443dbb1e25c6993285a99c6c006c0, 0x709a4449876757a5f583c724fc73523c6cea97737911958003488930eceaf4b853d60f1de53c9d80021361e7609c580590128c044842d9d9d88b1052ce32e21c271b24fc702d2ca1ec643526a878d9d40c6b2cdf9dc88912, 0xe3c001c8e5d13626c006911261d9d5e9778fb000426c3cec138b6dad9d76b1043b4b7b86e7e216f573312719cfd9eb4fb89ceba746c15d49fb893a237a0b0ec006911261d9d5e97794e12566ecccb98cc8a5d751c64003ca, 0xd6014dd5e97877a2b56eab02c8cb52294d599e99a638a5995f74a50711acb753b9cc2e5c1412d7b33b07c275dc38844dc29876003676cdd681d9d5e9736ca51c4e7e7b599b378f9e3d20b060365550a614800d9db376d2b9, 0xdbe02f685dac9d88b1052ca98c9580989b9d3025bcec33abab5b2ea00196cce99d00009d29893128bc348e69712e1b39a343e43dc108797741e36f98f7613b0006c00109b0f3b04e2c02c808115b39f348bc979424c3b3c7, 0xbb8a4b6f6845240036000b23804404269317b37676dadaa38ea9b043ce698b926ce2d0eded6844a624c4a6b4d299a75923470d9cd9a02132e1e5dd698dbef37702ea1b5b7aee2ea001b0182716d69ac99a0944a79a739879, 0xecf1f583ab5f624030cbb9923dd65b378a157eee8b36cf076af8003297694969179224c3b6b0756bef4bea4dc23612eee236dac7593db876000ca3da7ae1dc13893d699cd77e9446865f3d68f524ee949000bb423d7d38e, 0x10b67606cdd9db6a36aa72cf1d76aa694d815b685da2e4698c5aa628c38c8091c8e954cf3a1a6093fb0bce55d46503e6e687701203cb00ff57ded3d70ef9e129ebe22b9cf70ba41f0e9975000329b983e404cf9a45e4893, 0xc2db2e64721000044840084d3b013600bda176b101948761f37340480f57f8fee1b9abef120766f494c49894e34b3342c599ae29f90000c43afaee07678ef6b583abcf8b2e6b4cc14dc7c004b095ab5aaf80002202e42108, 0x7220d41a8008da59f6ac801c6472646173333f2ee883e460032d99f33e0022cbc77b5ac26be7c977c88534048141622c80080f03c2c722000f69e4e7c78f53a6198d9ae00129893128b307c05cd0b1666bc0480e29e2c800, 0x6ec00335d83b06002ed0110109a766ecedb51b4b3ed5017c86400e3990664cfb43bb9886e6dce90993b11620e477a5fb376c277c5a5b4cbf1c0d6512d336e61d88f86ec0032e99b336001b8371e0784c1a880594f4309800, 0x6eda280d63de2a49c776b12c8ed496a24e37c0e81e7e522d2c402a58557e1bb000cd7a4efc000bb404404269d9bb3b6d46d2cfb5405f2190038e64199d804730bcfc61e406427205b2a9f103760fec01fb083b0659152594, 0x8adc0dc23f6152dd80065d2664cc001642ca5f709800ac679d6b4f89b05422c800bb4d0eee621b9b7382b00b02202134ecdd9db6b6ac6d2cebab90c8023838e646179f8c32906c061f1d6427202109b36864ec458822c999, 0x8b0fd81b4580019749a1340019af4145600015805808d9db3408a69db5b56369675d5c864011c1c73230bcfc6193fb6030fdea4063ac84e404216caa74d9b42ed64e687771bb459abe593099992fb8f77158353c4b499883, 0xd9db6a36aa72cf1d76aa694d993b1162033c6662c4599f079f8b682100c060559454ba4c24aa4bd2a9000390092124006ebdc43db49800e064b4cdc5772eb287bbb0d04002369672c98f5f2eebdc515ac193453e59841b85, 0x736d29a467ecee1ec2aa944a5bf327b79718e21dcbe27c8f2f8181f44cc998a33b75b7c52ec58a4e553671da2efbced83c3834b4d75aec06d6080f8005299f85ca768591600040481416152800011b0187ef50224216cecd, 0xd2ef1de53c9c4602311620ccce24db39bcfd9dc3da944a4e21dcbe244cc998a527d9c768bbdb0786bad763d95a6002e75da68773ee6e21cf9a4449876d12260fce4ecd2eaf43e9778ef29e4e2301188b1015db69999c49b6, 0x16c001c80c81900032fa102ee002e75da68773f488930eceaf43e7cd13a5de3bc9c4607db4ad30f47c5e3335528a1d3a3bc2eef38a6be0d5f98f433ddce4f65762dfa8807c0001f6d373aed343b9fa4449876757a1f3e689, 0x594de3765f469578af9b7925ac54776a8ccaa1b54ad3000f5f4069150a24d08000cb66b8d7000bb593b27e20b9edeb126e1c4373311703bbadb6f7b4ab6e07d0801f000d9ded093d0a894bbb8fcd23205b426420001c80b6, 0xc437715255f54ab4c400357afa4de4eb17bc0d4006e1c43732ee5cf016470718110109a76026cda176b1001f35d301082d35a6003276fc022021866206d8b4dbbdee6956d18aeab50a09eaead3001881b664ec9fbf3116b6, 0x7b5a1049894d699a75923470d9cd9a3ba32fc55e6ede1b5771698007afc59e4e953cef327c0d846fb89520000ac02c046ced9a04534edadab1b4b3aeae432008e0e399185e7e30c9fd48080c75909c836026cda1769bb6e1, 0x61ec329003502ca9169e91793a54970937830283b25b101a5f70dcfdf98878cb7ab999fb4fe247139d53995d06a0000591c1c776b3e691792f2b4a893782e383b25b0e5b86ae621e337733f69f25ce7c6c39672e6dc97000, 0xdb5b3aed6205a7a444987678e14dd5e971b7b86e7e21e32deae667ecf5a7f12389cebaaf4e8d82ba93f71274a0a8dc9700002202134ec04d9b376d6ce0ad76b2700bc41b5636c752cea9e422eae41c86400e32393230bcfc, 0x87ef9855a3900176888691127ac3522390eceaf4bbcac4096d1bee1b9fbaf71456c43c652eb7ad0cbaae667a36cea7123becd4598aec3e4e8d2adbaeb0001ecf890f712ba80065d4728e40066b2204400011079c44000008, 0x7b41df42093ce7a5010997d33b792d5dc472002ed008db5b3b6692e8d44401a952c9da45e4bca1261d9e3eb0757a5c486a4472baf56eab4649754a6accf58e1dcee1719ba71d388dd4d0cf6c7acc3773762752f2594176fc, 0x6ec0032d9702e0001ed093d2825334e7332fad359334468eeb8abcddc00236d6ced9b1ab6026c017b42ed622c40d0d7d5cf44b1e175989241303711645d8003600084d9b3aa651561ebac00008d9bb6b675da25d1a888239, 0xe2af35d4ee05d973aee37a64b88548dcd7e6dd8b895844f3026abb8dcc592a66eb8ac49187abd7eb6805a171001b000426cd9bb6b676205d7b9a1ecc0deb3f4b8171dd7158b880001188b106e273459113c3d981bd4b84fd, 0xd02bb165cd6998299bb000d2224f583c7cf930e5d8a65d80001782ece20bc00391cba0bc17800011b6b676cd8d48e7600353fe5493600bda188b103dacf1a1013a531262535a685d299a7592343e59cd9a3b2774084cba4d, 0xfbb997dbe687ba8603ee134da078fb78001a4449876757ac1e3e7c2a5bb805ed0bb40440416405cf9a1eea180e6997668159735a660a66ee003488930eceaf583c7cf854b7700bda176808808dc40bcb23e687ba86039a6, 0x7c4badf1000da1b0004622c40562606e62c9531f2eebd40c1187b1d3c6f0e5bbe2000b716b2e4b4ef0c001515c8b900065a63ac74006911261d8046cdd9d76b1162064c482e7c78686892e737900054b7700bda176808808, 0xa30715bb800cac5448510a001bbb6ed296ec0011c83502202134ec04d9b376d6ce8d45c7488930ecdd9bbe3d6f0de4b8800d2224f586a4011b6b676cd8d402f116206f2f8873c7838871755a327738e33bb79001b000426c, 0x3606c006911261d9d5e9778f9df3939fceaf71bc800d2224c3b3abd60f1de4ec03fe0213600bda176b11620c7af9771693d40455bb7076094b085377112c98c4920b9efc1a1874a9cde00039011222400093d61a93113e2, 0x3fe54b770084d802f685dac45880b202ed4301203aec6863dee7b96cc2de40de9e772455f168a50b300ac1705d6379f842600006b1e9202180743b3f000024f58076011b3b60622c41a91933e26ee71587d157c4001cbba5, 0x17b433e69179424c3b6b0756de358c268b26503e915dcda86024075d83ddcb66103606c000110109a76d6ced813d987b0c9f0a9d45c581c64048e532af0b662c800d9bb6a4ac58000de358e911261d9d5e97d60f2b3e6c0, 0x4a624c4a6b4d299a7592343e59cd9a3b2774084cba4de2af35d4ee06f116575cc02c9baf71456d26599bb5cd608ca6a601b001880ac1895d6bac00253cf0457736be74da87708f86f0000b8a39d800d4ff952dbbbb80426c, 0xcfd8e354691127a7526bd07bdac7714567821db4ba9336c7c75939f2e3b001a9ffdbbbb805ea1dcd165bb1666097369bb776048e40066c7aeecf3f691ce58e049e9d2e2003600353ffb740426c017b43112392e206ded684, 0x793a034abcc0359b33f638d51a4449e9d49af7b58ee2cf8e39e0971d809b005ed0bb588b103e2b9ed0ee722418f1e20f0e7df4bae5b874a9cc1187b1d786de0000590b4f542c8007201642c800036f5de4e80d2af300d66c, 0x6a96c6c6dedc31aaee2a20360000dbd7793a034abcc0359b33f638d51a4449e9d49af41ef6b1dc51583b6c006a7fca96ee0109b366edad9c02f685da473a4c2cc6a6f1b997dbe680fb85762a206a000046dad9db36353d7, 0x2fbbaf7145658376b363d7d00f7f3f68679209f1c3be7bc96d1c6e1bb8a891c000bb4f683be841279cf4a02132fa676f25abb80d4005da011b3b6d6cd03606b363d7d019fb48bc9d2b8e049bccd51a7526bd07bdac771456, 0x582ed9e501bbb593804622c41b86e7e21e32975bd326bb97333f67ad5a6d9d4bc0c485744c0c9cd4a15ea1665fa8e777c767e42a77e21216f0e91c8000118891c918de3456989e34720023abf32a42ddf343edf82a51c800, 0x172216e0d17ddef0c00334422c55b45176f0002ed17ddd7b8a2b2397b5a1049ea349da52ee6994b48e4002382fbbaf7145658376b48bca126ee5db6b0747a5f522ea472d0d2dddcd57b7b3d6e97107b51c800d2224f586a4, 0xbc6ce729f03cab164003e20466f4feee505d46a7bc2608eaf21cc3900070d214f784c002ede58484908000080267f7728147c4001821ffa300500000a02604c0000a02990f1e641c7e02800293c4573465a886f70e465800, 0x842a4f74e691281d9d5bca710cd03d023d4c0a376384cc25e5c90f11967f61cc596b32112b33986e254441bdaa182b069852321af7843700196cc298500054b7764e893c0ef99bd6e80baf96f615902242000c9f9477e5de, 0x3fa54b6eeee047bda58ef18f03988fd1a9ee5bc23c0c9ac00306dc36d535400152dbbbbb406abcf59cf348940eceaf450772a9bbe58e0d3b9210005dac9dbf00b152ddc6eb56e8ad01aaf3d673d489743be38cefba80c0d8, 0x696b3a6d0cb00005b6e9bad5ba2b406abcf59cf5225d0ef8e33beea03036210ddac9d9a44a232527ba43b3ab794e219a07a047a98143d9dd8e13309790ab8e5c90f1df8de1e1c371976d61cda359d2126a9bd9ac0b865800, 0x10bed2d816303bd8ffeefde4cb778aaf8d46f40001bbb58891ceb146e593406add57a52c5674cf4cd049b86739c675907678e8c94a08f7958e370dcd769a99d599021d95f74e617118e5a1afb2f20a2ee016196ec76e952]
private def sub_c_0_2 : List Nat := [0x1261db583abd2fa90deee1b9f8852eb7abb9730db6242ba263591f166aea74ee9e7a8e211ceef6f0bf5edbd0d6203f71456566da68280f0000237b181d807ff77ef265bbc557c6a6f0001c44767e51a41a2390001daed6c0, 0xcf4249c267c322eb46580003776807e8a0358f78abbf221ac4863c176a1db5825b498f2b4be69dc38878cddccfc261cfeb7712741ea2fd472de00780006ba4407893ceef971c665d3b9c80780019606eed008c41a45e4bca, 0xc410dc1dcf6a02c3d53cf8ac679e1b80081906cac4370000237b620ddef0c1dc0c836562108000106077b6f2de3bbf601ff0233d987b0c9f1c45e1800d1406b1ef1577e3b96990c7823603b0cbd3f994de800cdc06b4194d, 0xd2fa906d8d8dc373f716214bade9936b1bb9733569b6cc78904c0c946e93142eb23e2748aee7ed6e9378bba52243ddecc2186e82ced43955e0ee7c43a61e84f7200f001b0004622ac35c587b69a31510f1c390000237b6c0, 0x653995ef672908000e6876011bbf6020b9f0a9e7af08c4173e81285607531818007cba4e1c800d800218215d8430dc0060cddd3d610800608c3ea295d00006c05ddad800231162001f0ecde835d22f244987678fac029bab, 0xd6f9f811e77cfa09b3666339fa90c4d1c511038278260019ace79cf001ac334876757a5f58e2290936b591d036da91444da001ac334876757a5ded6c0e1188b106b1909ac8e866f713470c484f81d368006b17b4f243b335, 0x46907a1720edbc3620dc79171468001cfdb6c0e6d00045b8c717b816060031a630c66e0116800cbe8b4e780072034068000d63b000420b9f1c2005ed0bb588b100767b5ac1d5e9779293181b43b9d771120c7c43462e6cda, 0x780033488607ee1b3f8762ec74ddb3d33e5a1149ede781770c90da79a0fc0019276da14f7b8fcd39cf3f38629ee15e99120f3a44bb3e3d7acd346bc83240032b5dbcb235cdcbf41ae00334e73d227ac3b6841db9f9e1389, 0x10c0020f4da39ec0cadc0ecd39cf48821cfcf09c4a3187883a0d8b83d61db4242edbd6f1bde222de6845b5c4c9d6d1299f2780e34c560a0ce7ab3c118deac3e8d5335a44146f3f41af1c65883f4cae9b7e03c07e001c883c, 0x3c07800684cda934dc800cd39cf488213d61d929e7e784e24f93c0d08e366d41e1683406941b606553672143b498a0643a13462ae45316f7888d0ad296235400391cbaa4c6ab441349721689a00014c3b0937242d8bbc1b, 0xdf8e981e01e0015a298eda3a600334e73d22084f58764a79f9e13893e4f011a086c15a133c38dd0ae185a0d2836553672143b503215c3a13462ae45316f788882bf41ae362ee3a673036b391b971cedc0f01e00196f1ae58, 0x879b7ade1b507e078bb112324ebcc783f0019a739e910427ac3b253cfcf09c49f278021b05684cf0e346a81e83d0b9071cf463b7a0db0387819c5c15bb896d2de40ec9cdecc56223425bce9cfd5a44176d168962fd1328d8, 0xcd4937383df2c82161345e3100fc0065d34036800673cfce35c36e04843986f3f410d01e19434304354006de1ae36aee0860019a739e910427ac3b253cfcf09c49f2781079189cf60656d0741b1713683ce8471ae1a1740e, 0x84d5246a80083c83a0d8b6c1473d8195bcd39cc5c4dad227ac3b2533d42443ce84cf19f810b8dc6ee19e13893e48c5e003f32ae3b700d51cc4637ab0f7e821a03c32c426086d5bca58a187addc1efaf5d7bb0cd00807b3cf, 0x427ac3b253cfcf09c49f27808d3420b41a034a0db03d9c8510730f8562686c51b802bf4bb000b9106f67154712e341066ace036a1d40c36a0800041bd9c553700e67e821a0297f2c946c6ab0f1b40006aee5a8b0846a800, 0xd099e1e7a4d7bee980f6e0488368733d57e85d8d00f610cbbd87d2c03c0006c0f6a552b88a914035768bf9a00019632b5dbcb2920751c98e65d800093d0ae3c0f17603c0008c17683d468e7edb6065d800118cd39cf3d691, 0x36b34010000cd39cf1b89139a94c3ce91cfda14109eb044f09c4a3471a7c9e019571c9473d3e0d08e181f8751a03485a3038365dd0a20ec15b384d5d7040079d791203c002e441b0ec24cbbe0ad9c94ceea0e2a9a15c7891, 0x3da473f6850427ac489cd4a61e4113c27128d1c69f2780655c7251cf4ee9c302007f0c17ed1b61f4aaa5d4968b7720f8f5242fd00f000baf9cd28e7a7747adc325abb907eec8d77064870edc96f4bf6ad51b61e0fc0037c, 0xe0f76b11620dde82ced4f8e10a9e34c39d6209b5a8274a624c4a6b4219a4734eb2d1ef5ddab9cce6e399a6b325265c3cee077153044b25312ca6e74b5b9ad0e760f73c7886a785a75e0780f0003b455334e7383c34ae40d0, 0x127a45ebeb4d64cd11a3bae2a25013e78d8006c07c379f1b6cff808dec02f685dac9d88b1008964a62594dcec47032e6b43c4373ecb40e16952edb885695bf289b0104c0036000855ea9de1d010400000d80f86e0237b6c0, 0x23890e81aac10dc4f0b8d7001b6957aac968b716cd6b10c003604f8db67fc04707c41532ca1c4487455f2e932311d41f800d8006c07c37016078104f8db624c4a6b4d239a7592347af9cd9a3ba32fc55e6ee004d53013000, 0x11bd8c0f07bb588b1028538973da1dcebb831f10dcd1af3daa55121b4ca581129b6af9775ee28acad1ef0d700048758c84d6e4a400023cfa48400669d6545dc48ba6d509c6d000c4071008ec00104618647554d0e471901, 0x529a752f69e49af51c40dab9b886ee5cca2c2606483b8563680012173f76b11620c48cad9498a18f73c0d3de818d0c6d03e1b4002a54be2fe3680000f0370dc0f00b0400fc133da7921d9d5e9739bac1e3ec09f0868f39ff, 0x9f07fc046f6bb593b116209ed4486d6b2cdfa99c49b6cfd9dc2ae397c8a51c4712114c0754189df8c9e065cc1726286d000467884bfd173140032e9fb2fe001ed3ca7939f03b3abd2fac1e380f03776b1112178d9999ab9f, 0xf80681000001e06c2b5dac9c02c08ec001188b10181ded0dc0f0209f07ff6d9e74340981f8d71b44618647554dc588e08aa40c077e085818560e4bfa03c000c4bf0392001ed3ca7921d9d5e97d60f1f6001b01f0dc05820, 0x3cf2c06b8000ac0988aee2d6376b27008dea0800781b329b9a02885df8045866c0c459e129893d69afb5ae91d65b86e6eb376ad0da5ba6b6a3e18c4aea08b716caacad635c00011010c308c6c08eb1a8ffaaca000980007d, 0xc465e013000010461ed076757a1de70da2f11d4a96e687a5e0006f530b8286d00003c15813194dcc0237adda04003c0d80bda1b0310115dc435c3b3dad6014dd5e9722db86e7f185faa16e76b297ae24ac1700314187bedb, 0xd2b8e049b8ed3a1db3905322cf7b70f18d6388ddd9780018886b876127ad35f691d65735ebb291ae002ed62064cbeee78d70017680f02003615b100261af9b1ebe7ecf9a45e4e95c7024dc769d0ed9c8299167bdb878c6b1, 0x668d0f1237b7704aeee37a50889ead5266d22e04d1780005e0ca0d7bb4083116200ecf1ded6b039a14dd5e9722cccc483cadc3c617ee23c49b935966fd4ce273f38844d49c5d36a83a774005da041883363d7cfd9f348bc9, 0x3615805811d80020131783bb1d6356ee2a47fcb42ace04e9e3650028c48a390260000476000827a4ef69c6c3fe86a419dd00176b1162032835cbc115dc5ac7479ddd0809c49894d69afb5ae91cd3ac91a6e1b9bacf39b8e, 0x54e7fd05d013de0000f00f03615805ec001188013154dde82ced1ef329b9a574393f72f4e2243a0c098001582e1418fd800023b00f54698d9830b390a28ce9e419081d048a9a1ef0003ab6dc6c3d40032b5db1d43a80001e, 0xec735262640a645a8125c00188849894d69afb5ae91cd3ac91a5cd7af9cd9a37b09b4a12880049024c4a691cd39cdc7197dc0920006200eca1429916b9e9200010123959d22000c2db2cef4b441c003658e38dc7ec002af, 0xde24ef69ef26895e0d34853bc61a7e383001bbb6ed2d6880036000804c7bc05a8b54fc2157dda03c0800781bda1880aa6ef3b51a4fda0e3291bb730d72024712240595d01f05cfa1070e76c6b1d1f2e9244c02b06baeea51, 0x2c1325c011b018792403c06c2b1783ba078006c08d8774ffc753ba0036031d010c3d822a74b8970002af51765d2e00003c03c0d80bd80020132af54ea2d2e1eea02549c1c6a3285e3736f597409800152dba04404118, 0xa68edc0000804dbbcaa6d0023b00eea5cd947ef061671b31353d186706000b918bad29e8005db4f4970000e32027741300003615805811d800201330461ec740f154dde7690752024520c719013ba078001dac174c0c31dd, 0xc9d2ea62ee3962590ccee67cbbaf7152a58a3d82d7037e4181dd80002248874108da1b01dbcb8608c74b91c047e0032cddbcb9960e023faa68ecde4fb3800032e658bb766ce023b380002ede59aa73f8e01c000042074122, 0x8dd3ede18eae1082df93f579d8f54ea977c17a45141f000e40510a20019aed8be000002f6031d01076905954bb593b106e61aebce573c8dd8a76f49a297a71121cff79c0032d9a234400162860e06f2000564a5bb69e1800, 0xd81880134832103a09113b706b911fa624b8eecb3ed89f7482a2c1f329b9979cae873a3d4ea48bd32f4d13830017680d80fd8002c2b154010769076ef04d20c089081d04edc1ae447e9880f25c777b62a28202454818e967, 0x440430cd80c3f11620d625901740597420cb3ed88dd4814bddd3452f4e2518d742158e5ff90800005a0ebb588010194dcd016574ba1070e4b3e8f8dc9214bcbdbba68a0f80001606caa0083b483b7781e01e15aed011, 0xb4d4e073889312fb8cd80020385df682c0d50a381860ae2001f2eeb2fa4048c08393f7770be4f9b4182903f7a341ab365ff0842deff55d000e443506a00022042dffa340036c6c7dea46226cda00197a4fc9f00197498931, 0xdd7b8b4993195d4d8cd9999b54818d887a3169a05f0a5a82177e4cb000e4043887001b0005a0e20320d7223f4c54da576e27cbbac0880861fc2186108ad6ab12e0e823176b27622c41576b8c952cf31604060e0666d714cb, 0x618422b5a6241607807ddac458820fccb0358f4776e32c8a7498967db11ba90297c237a58e1a2a312f4e241f00006c0781e2a8023779da70602c80ec00ac83a41ae447e98a0f811416c3f846c34b8c32ed64ec45882423e5, 0x202b902b4832108fc75262e115ae0fccb1d04610596405d2121ebf2db148297bce79c0031eee32c80b94e9677d3015f93e08dc2bc51297bbb32c0039015e2bc00008d80e0d8780b5c81580d9543b483b779019068ff84011, 0xa414beb8883abb21043e4f7ee182b88002035c5f6887ae2000b395233258b0aed730d3eac10007cbbae5743d0b459f6c3f280b4bc30083c9f2124b000cbd25a42000bb402f6801b01e078aa008dde769076c0706c3c08b0c, 0x61e4600581b2a87690720bdde07807856da176b27622c404057248347e420747081d49892e56bd86ab20fccb79cf9775ee292db9ab8cc5962666aec080c0f238199b5c452a9c47b388528003e5dd64048c64e2cfb62c146e, 0x7fe560e206e96affc006e27cbbac04118c9d88b1053e974666c18838101838192d28b1ecac1c47dd2d43741f00083a41c6ec1859de73ce00004474108d81136589865ad4c91fa5c79c00365617c1666c00011010e0d866c0, 0x92c000088080ac02c0d9543b4838a519b706c337791879c4727f2aca41b6071e0bd805190580fda176a0fe0c4c55e16b3ff9610f61cbff001b016b6e27cbbac0430f23193b11620dcc666965830b50e441bf20c1c0ca2c7b, 0x61e82c0f00fda176b27622c40fff58e8f2c80b94eeba87b2ea02885c1898841efcaf101d808805acfe24b4c0a994ccac17035c4556a4ffbd37fd28a6435e1d9e3eb039a93286b9776014d999480e5570d7800c4071124518, 0x41ce0c8c30f618528cdbce2394827f6d85586bc0d63de2a49c776e3d62590173b54c52ba1ec053284b442f1bb099fb59eb729400008808706c3005856036553779da230528cdbce23838d074fe48b4c8842aca41b6305ec0, 0xdeaab043616c2f3f8b6000022021866c061fbd48c00bbb5b8f776d554cab0719012aa218aa800bb79732ce58c6a6f11d9552d9430aa800022021861182a459f6c46d9f6ab0d780003c03c0d85601776808ec0010553779da, 0x30cab27f15500038c8091ca835a522a510001580d81e2946bcaa811010c336030fdea4600780bbb51d5531461c64048e16cdaae9e5d70298a593734fe7cba4d22d325b34fa0fad6db74b0aa80023840471811010c336030f, 0x1858c36179f8ffc006eede6e9f8170f9f8471c1800d807ff6eeee017768088082d0abd566f374f2eb71f025b3b98aeec3a012cc916c98e45196a00029406c2b00b0220208c6f56186bcaaeeedbbbcdd3f025b294626f0f, 0xb62000088082e46993d662e0565800011010e0e41e168a45c8d366274f32c000110104207413b54d200d355b70600005ed0023b00046dd5a8e0dffc1f34d25a292e42113a16a0008a4420744b896698a4b0001c64076a41f, 0x5b2b7369946bb593b10596b6375cb446d7fea9e5b245d935af6da1ae2d4b27e43952e590174041000cf81de925aa0877549dcf658003900660cc00011d8002262cba7fe59157aac7cba4e3a52cdb775c00011011b55deaac, 0x3d4a7c55d2303e000b918b9f652800056022020a515503c548b3ed8d1cab237cfb244078001552940780781b0ac02c088085a932c71901239b4e984755b25e2895961d048a9901e001b018200802202d6a4cb20238c8e530, 0x2953eeadaaca411b48e31d2a882e3728b336b91dba6203e606a296405ca754bc05bd220c429a2bff2f58e1c5a3007c0001ed57a5049bdac71a2b4067ace7a9356b34d64ed1286ea0301d82b5dad800817d9155e6fcb7081f, 0x2c9b9a7c3ce0000200893b2443a0846c0a64973650e347ef396e2d40006188e44d2aa000040112764887410803dab74a093529ba7406ab669ac9da6a6cf41db373883dbbb345673d4803c0d85601776b60622c40548b3ed8, 0x529ba7406ab669ac9da6a6cf41db373883dbbb00fbcebb40216a1015c8e0ddba0b3b5c213125c7772ea7c6e65a8000910e8211480e055b2e575c006cb3bd4cacb0000100449dec0deac3caaad4202b91c1bb7417c21314ba, 0x16b508e1557065516a0000161580d80f03da2b56e94126a5374e80d56cd3593b4d4d9e83b66e7107b77601f79c0200893b2443a0845965a8550b41a6901b55ff8e3990b50006c002202c2b5d760806c0781ed15ab74a093, 0xcfd9dd4a3b9422f2dc466e7760016a00801d32e5d6d3b62e0c00008dddbbe5d00e5a80000f6add2824d4a6e9d01aad9a6b2769a9b3d076cdce20f6eec01e06c088082103a00fad4dddbbf4080e34d2e80f80003e0200893b, 0x9960000400b20266c136d33b5a2b406abcf59cf526ad669ac9da250d2824d19294dd3a983b66e7107b5eceec7b58e3750180a72ba1e8f825bb86c2621136eec42c2c79c00119076d14ccf4e67cd13abc6a1ecd2f991c49b6, 0xd5ba5049a94dd3a0355b34d64ed35367a0ed9b9c41eddd9a2b39ea44a0f6b1c6ea0aaeac0781b0ac02eed6c0010b51c1a0b3b483a418e3203b4c1360b336c3cb63ce2c9b98cccf899620c35beb54f266bc06101e00335d42, 0xd15a033d673d49ab59a6b276894375018529ba753076cdce20f688f78f95c0d85601604760008c4403caa6f52d0699ffc521c64048e6d383f4c2d8c758dab716ccc8aa045496aa748ac137b4f2ad7ba19251501e0000f81e, 0x5a8002ed020011b38aa4057cf0ec2b0003b466ebc01f00059ca930c410ab27d81b00002c088080ac06c0f80f2a459f6c46f558078b61da41d20c8091c3373e80780035fa38b60002a9bd74701e00007c0f6abd2824ded638, 0x358f78a927d70430ca24cd62f49dabd90edac0e6c6c7eae75e52f1225c4b30b355fb9976fee1b9a1356737bb9132c0000b23976b276e65e615841c9fbbbac727e50707a035d056000b5042af4706002ffe525e80032eaf4, 0x4165509c64ec45a280d63d24e3bb5c11021865358964498f61ecc050ec73578885773c4b7e6665fa4dee6c7b44f3c800011010820a900fd8e02f671543b48387c8dca5ac329001bd8082cb3a3c27176b11181ad80802b68a, 0xec7373e2f110ba5ddcf12df8486c269675b3c80068ac7a430e6876e2aefde0a4c24eee5ecaf1e24f199a824dbf50b10acedc36100000fd8f88ae651369150800659cbf76c120240017681000f1f3b1c046ce1b876a96ec0, 0xc42a7b17d22c600033f3581530ab17800011b0187a3cc4588162dff940c6c9b8f6a31bdcac61d0017680b237be2000078f9d8e023670dc3b54b4aa5dac9da280d63de2a49f5c3bf2204327924cd62590173d276af6694c05, 0xc5f48a31000d62f6347827d12f84f61cd499a91e54628c40002980f1f3b1c6e5f1a5204522d2f210ee5ec912cc38c319e21bb8b1965c628c40035900fd8f88ae6d146978cc005f1bb40b807ec71b8485e3335bf009332d42, 0x61e52905e4ec4588042efcd73876316add57a529fbc4bf0cd0499a2047acb19cbdd4d884e2dcca30c9d93800cd6f11e2000cd74fe9f800d737c6ed02ed6203f638dc8c4bc03b660bf1adc49eb4cd23c11a67366950b10a9e, 0xc4289ee6e1d000e1a9fd3f0014ff34894a7e0003b3abd2fabdca53f00054a65cf2d62c9f406ba64e000a94cb9e403c7cec7011b386e1daa5a552ed02e2c88f00881b41002d0730ca4015af8c051074a4b381f23861a7dec0, 0xc458821cac55951ecac1c496a78f501cd44a94ee7acc58f85166000df8215f68870d5c0f1a000dd9b8a2b17d582f976000f2703e7638dcc459b1eb971471ae9efe7e7938e294d3f04eeaf4bb87872b1565389bd64dea147b, 0xd41ba5c43da7460a02b000dd9b8a2b17d58202f602e42386180400f1f3b1c6e52d61e8f09c5dac9d88b1061dc684dd6661406b9f348e95127a81db38e4b7a92e78d864d1eed31e3c3a0006e0f9d8f4a70a000dd9b0007938, 0x1bb371456c7a5f7406add57a512767a24a24f506e9710f69d182864e0000400b01e3e4b3ec7023b386e1daa5a06c0fb0c2a48227da45a5e55107520d8082d1e4cb9e41599397ddd9b8a2b61dd01ab755e9449d9e892893, 0xdc515960b275984df27e34746f5f5d3df1061af3e69521afb66684359800335d7974600193e3d01002c078f92cfb1c08ece1b876a9681b03ec30a92089f69169795441d4836020b2718816656ca6d8761dee68f7bdcac2cc, 0xe078dc00390082104002975e6606bc8002b05c0c4cff9e400005ec00aca2c0420b2a403c9c4f23031b0ca4cb00002c2b6ca01003c7c967d8e047670dc3b54b40d81f410548aa20e6194808e18647976b276222fb8f5f2eec, 0x1e8f0aa0f9d8fb386e1daa5a045041520168398652030c4702b2ccd63aeb1b96703607e7d94a5a8606f8c6258b4a721800c458804504513c1a2b54240d98e800622c4022822868ad41a00039008a114006fc10afb420888, 0x1003c7c967d8e047670dc3b54b40d81f5c8c30a92089f69169795441d4808e18661e82d1e5dac9d8835d6379e58eabce43cae215f6c0c38890e8302c2c904721800c9d7fd7a083ca1032f49c4486a768365700176b27008, 0x294c3d8601ba413ecc311c48b4bc8401f5c815945eca599ac665cf2af390f406add57a52c56b9c6ecd049b92ce9ac878ba5768e249b8681062168d5ff81ab5025981c672294d04b000fb5f70680d0001666b1017b002b28b, 0x8f04df7e08517349e6580022a1f5f9acc00059ca90f9d8e37008ec0010abd45e8ea14158ef5780d000187adc5b2c32979c648b3eeb5aa70ac000b395201003d1e0f9d8e372ed64e01604760622c4055105ece3b48210752d, 0xa932f77ae330000440415201fb1c25d12619b20b3cfb559b0187ef5d64ed11e5dac9c02f6d9e7434ede9018623942b1be3353ea6a4548a0019eb37388c719cd9a6b201003d1e5dac9d88b102cc1ae4557dafce3173312226, 0xd56cd3593b4d4d9e83b66e7107b5eceb1b159d1d2b92bb40b8b204b2a403c7cec71b802f60008c458828901661f4a679377112481933e8e34ddc00680d579eb39ea4d2824d9a6b2769a9993964011889bbd18c66715bb800, 0x57359922d2f1b9bba36c8a00012cb395201e3e7638dc01776808ec0011a0355e9464fae59a093d620bac56b20ecf6b3a3b4d4ceaf4bba599744986056d913ed5648a6eea2e855783bcddc00327d01ae74a093465ab54a6e9, 0xaa647321ef56efb42ed64ec41b9979ad4e0795f7168f46ea75c1de97e7014d12484d9301c18005e793b58a9dbd3941c1e80d74e0c0000847988b1011526f1e37b958cae0032182cc86000b902d7df90c0050aaf077a65800, 0x74a4af703aa79ae38393b5cd355748907150d5ee741a687a08003901502a00000f1f3b1c6e5da46f4a408ec88c4b16310008310444f668000044a900f010c3364167d8f3ec25a3c5592288400b1f3b006e05699785d22eca, 0x2cfb1e7d84b478ab2451080163e7600dc0ad32f0ba45d9554c8e643294c3f7ab770d176b27622c41ac74796446ea76bceb9c6f7a4d16681062168d5ff7dec72314b44d9530e2243a30378f3d6ad044de3100001fb1c6e5da, 0x1062152dba3df9b84d1137475bdcb367c71c445c6e82001b88046c061e8f07cec71b988b10529a990e4e23f38f02149befccd000311120af35e400008deb88b10089312c6d8e3ee106216ffd79000e0c0895201e021866c8, 0xcf9a474aea071da93418d88f0e0c00622c40560f19c596fa0c0000801e8f06e6c7022549866c82cf3ed2280b1f212f6005655932f655538c5b8abceec8ace0e45108c2e47321b77bb593b116204d99a01a92ed23a55f9893, 0xd759f348e95d6224dc76ecdc51583b2fbdc3c61515ce8c40000895201e021866c82cfb1e7d84b478ab2451080163e7600dc0ad32f0ba45d9554c8e643deaddf685dac9d889c1c62dd9b8abce82a7cb931a61d26fb6f34035, 0x1b976b2700b023b031130c0adb227daac48b228844cbc2fb2aa991cc86e0f363d72e3aea3167ecf8f274aeb1c70f31c73e5dc5aa0e66bf470091c4d29872fcc41ba3c9e4dea1478c4289ee6b83000730291cc00176b103d7, 0x3bc86b65e8224462e3a4b838da34004fba6471b410008f1108ac66800059c0423c1f388b106e2afe4dcd1442c3a00335d7fafe0004708dc515080039011a2340039111c2380065d5f2be40037709659ca900801e8f07cec7, 0x46fae73413774a4af4b4bd487b82b53aa79ae3883e690cd73b30343dc8ddc005da022020a9167d8f3e5560f91b8f0d6cd665f1b016e00b0d04e3686203453caf4edb5e7a374b000d1bb74ffd6624462e3a4b838da340051d, 0xd1bac579ebb5f2b5308b830005e340327b15ae48aeb1ce8e94bc00001603c258682ce5480423cd804e07cec71b9b42ed64e02388b103777073e5e1d122d1b69562dc5b2083730d78c45e2b33e97e6be17ceb6a8587758e8f, 0x44041672a412dbbd01559b68c080b01e1a3601381f3b1c6e6d0bb5939e1adc5b35997c1783d4e0f46e4f5e77a434000bb4ddcc081101059ca904ba02ab007ec71f2371e1ad9accbe3602dc2d1b9805868271b40f561d, 0x5e3c499ae65035aa758bb5795ac029912cc2735dc8ee09659ca900801e8f07cec71b976b2700b023b037ab0c0adb227daac48b40665964c2fb2aa991cc6f95f1837700012cb395201fb1c088086ef40556068619b227d868, 0x479b1ca91670961a34501ac7bc54938eed70efc866b176af043b6b039a931e50537b2ee4892f1cc3c4b33335467995bbcf9a24b317e83bb9ae0c25800c44def12228653499c18000d18f486076d14eff8abc1d7049d263d9, 0xd804e07cec71b8045e1ad96ee7ff0ebff91507cc5ec69d12ccef6c9e1ea2dbb800d804e07cec702202157aacacc488c5c74d8d87400008023b1c7c8dc786b667c968db4ab1d3f02acd430c5ec66ee000acec60d00000400f, 0x5f049c8858e80829330000722290520001b9b27184c81c78c0006c06eea9c0423c271b1c089ffc3bb1b64e815b2d136d3ff83f8c32b8001b9b1b64f219911c365630001b009c6c70225c8ac98bd87b24e031dc3a0000423c, 0x7ff76807ec709795e89020d80ddd538084784e07c8dcda0047181e74354748e31d8e1b2a6426948b4b4bc2d98d55af3063d64ebe179c625f2b530897800008358a972c8fa73001ad01aeb300002c8083276b95f2b5381e11, 0x4873f46b800cb66d0da000d15a3c2a669d5e1dc47b92d20f49e514f224ef119664712a533f677dd2e21cd3d90519800066b0a8150000084783e727622c418f7766e2dccbce6c43958b9a381937c60003656cb8e51880000b, 0xbd2920da4c01ae002ed00fd8e02c25e57a25b01bbaa72f18750d51d5e79380401134c3e46e3ff2e479f6da3f23918a5918b63b5ad6ce30d63aed6a703d7235f73020479b43116208d59a09bba5cc08de02033bd26d2601c4, 0x964b67180d70343b8ca2d48d4a5cb2703cd04dc6b800bb403c25ec701795e890080225e0d36c06eea9f0ea1aa3a3e46e3ff2e479f6da3f23918a5918b63b5ad6ce30d6208368620dccbcf47ebbd7235e1d915808e9419e60, 0x2203c258681f3b1c6e00bd80021bbaa7cae35cb46da5594b5d3f025b8b668e91c63b1cab59221ae00005bff01fb1c25e57a25b01bbaa70108f07c8dcbb593808e22c405e0b91a63178776d9e74348fe8e91c63b1c23156b, 0x30db2a6461d3fe4736d0f91afbd4bc23cd8f76b27622c41a280d71524e3bb5c3bf2198dde08764984ddecaf1e24cd732ea93684b8ca584a526d00046acd0590da000d9c76a5897800003c7cec71b80206bece3b54b46b800, 0xd0c3f63b0ca5eb92ed64ec6f8eb5ce8f4d988b1057926e456a65291ecf621deadd57a52c53c4bf03bd44334cf424f3a023b9bacb39e21d4d770e2ac67f52222d8bab08000e22438e30ec006c001603d4584b1b804404269, 0x38890f700dead4ea8838f7b9c41c0000b2386180400f1b83e4258d7dea5e11e6d0bb5880102d4dcc9222d4c010a5620da48001ac40591c011b68078dc1f212c6bef52f08f0ef470369aec976c051604534986d953230e9ff, 0x1f212c6bef52f08f0ef47051604534986d953230e9ff0d0c3f63b0ca5eb93589b4d7776b27637c75ae74794a4d988b1012eb08e95cd12bcc07312452920e6258db1c8b4215fc8578310441999dbd241c006c00118813654c, 0xc458831a57926f1e0e254ca660d4f1e91d406d00004b01e370088084d202cc311cdb43e46bef52f08f0ef470d95320346c7d80a2f0e9ff29576b589b4d7641e3502e52efcc41ddda340ce04907001b000580f2380236d0dc, 0x20ec9f716ec7ca02f602e401e3e7638dc0220206bb0c4d34bd366da097bd4bc23cda188a351b47ae5c51c3c9d2b4a5e62ca58ba0ef5c7826e4dc00327dc5bb31e80bd80b908e18601003c6e0f909635f7a97861e8f2ed64e, 0xa5e7fd22ec9acca9c07800d801580892e000020078dc1f212c6bef52f00458623cd8e02e58eda4d241ea9eca1c7b2e38107001b000400f1b812c6bef51f32c53617861e02eed1869cab9083be5c604df8b69325d85083800, 0x5e641ef48a226e00335d8d20e001229c64d31d2d29ff90635c00008022b67602dc3b403cdd1500174bd349c61d09165d566dea5a0d32a77ff3a2b590163b18aa804b0000476000801e373638f927012c340d761841d6c92e, 0x7ff3a2429011ae000079ba2a12b4040115b3b016e6f13b402f685da096c309118b9669a4e3245975514b40207ff012741d42031c2294625164e1bb8d7d93b6e03937d620ccda71576a7e57604b000be179de93680031eaf8, 0x1b9bb9316d52d0ab153101af985e74159b628fc258000100456cec05b802c25ec760835c9bd34967c236dec3096000040115b3b016e0e848b5ad53a8b9369449b80009602008ad93b403cdd150016c309118b9669a65d168, 0x1b98300fd78b6385f69c5247000306011d800209bae43c785e72ce834c78c000110115e2be2ac3c6000088d7d8098b681379704dc006c04c4044b915947f9889b80038c3a122e621ae00005811d80020ed6f15b8b6425e0c, 0x962551bb8003bc40408808907bbd244725585ca38452230ffd24000d8077880c833feb9368011c2ea2e4b172d871d092248001b14ac9c69668e0000111b9bb8f1908d8a8e0809de90678c000113c642362e622e4021566ee, 0x3174bea9b1db6387602407b1af6813a53126250ec685a9f2f053a480001602bbfbc3a0000780bda17681058d7b494c49ebe3b1b86d88002a06ea03c043f2bb2c68009634b77ad840005c922cc892c000088088e4ab367c70, 0x105c8d318b9cb858c36179fd8c000617d952cad880002202c259e3471b01722482103a09123f9674bf846dbd86c11240000167788080f374540259e395bb42ed011d80021246c72708f1bbe17517b2a4b474db761134cc8, 0x7b4f5d29893d69ae4ec3b8dc27f2b3800ace910c36cf90b4b522000022022396571c64718653eacfb6b418008e53f88e6570008e259d412e438e3163a000044041082444ee59d41a5e5c8d36cad8e556b4e34000044f1a38, 0xd973e7059e300002c0880809678d1c248b62911348e848b4fb41ecb0960000584b3c6922d8e300228e0079ba2a12b7685dad800231a63ae42a9741aac4884637ab7797438c8e26ca5dc8b63c3d87359cfcaec4880035880f, 0x127af8ec6e1c60000dd6911261d9e3eb0756a94333770019f0a81f997ca94001ba2a056cf3cb04900036295938d2d922000022022be565211b14c311c9f678d861e3001b156c9e3787593312ac3c60007cedd8df20d561de]
private def sub_c_0_3 : List Nat := [0xdc15e6a65790019cf58197127a4718000cbe7e8fd000097b60b3952016047600083c785d45eca3369127de3024478c0004bdb059ca900f374542ed011d80023314fb8dec309c3c39f31d0b46dadb6922a282080addded253, 0x75730ca6bb92fee2148c070e92c0bdbd91f0449f3c451667580065d3ac5ec00076464534bda4c29a002ed5dc3f38d000008d80c3c8c00f375769ed3d7d0824c4a6b4d287eb34eb2469b8718334764eeb5f1fc49bc55e6b9a, 0xd78540bdbd91f0449f4be788b13059c4c0000446e137211b16419e3001af025ed82ce548079ba2a002f685da023b00041e35589140f01fd1c461866d525d5e30beca96954d36579cf9a45e56343f224f1087678fac370853, 0x2a46e8a86d0d80022bc968db4a96028667874d88c44c9004e2bc800d7803c49bdac68f28a6bb92fee2148e21dc3768fce7c0eceac29eb0017b00eb2e4097b60b39523745436800803da388c12e8da4e2265369609b2bc800, 0x773884bfdcd7119f948b89af255341ece3b45ed52c05786f4109885b6bbf1a5d79001b3b1d6830006e8a81543b52bb1d000d7803c49bdac68f28a6bb92fee2148e21dc3768fce7c0eceac29eb078e02ceb1de20212f6c167, 0xa8ba4f7a84b00025334e7337454202cbf171a4c006c0011b693668ea98c3f480001299a7399ba2a05536740597e2e346800d7802c259523ac404ef6c05c878f6c16701e6e8a85dac9c023110930ecf1ded14d757a5de5634, 0xc43af864715b98a1a03549312758006bc01e6e8a800bbb5b0004622c4012ca96d83ac404ef2e43c75e748e85d287e8e6bd7dc373f42027129ad310ebe1919a759234b994a6a4630668ee943567695c542cdb480c62746e90, 0xc7057f4bb893a3aaf11621b9adef105da3f37391216803c550259ba2a193a935499fae2d21efcdd818130c046f6002a2e0cddd3e4f1800d7803cdd150bb588b10678d0809c49894d68f7f489facd3ac91a6e1b9f8c19a3ba, 0x29aee4bfb88cfce2759638d57882ed1f9b9c891bd621b9af25e39682a86eb111e3a94ded949290344a4006bc7b5a44a6b29252c0b5d3d0dc515adaabd6d543c94800d780237a9d60eceaded3ca01f8d34894d7725fdc467e, 0x1604404154dea5a0d33ff03c4a766a69dabc86644801c64a4006bc0105a00f6f50963e407950bb47583b3dad6053429babcf98d0fce21dc24a57d91624ef99ec86122510094800d780237a9d60eceaf4bbda79403f1a691, 0xdba02f685da0220225d60c4c44de584075b242362a0e8df20d566d3dab0f5e7439acf9f0fce95986e39528b326e00094ec0096b587cedd01e6e8a800bda1768046cedb5b353671edab2c0b3d8d87b59e1cabd00012c7cedd, 0x7eeab2ae88747e0035e6c001604404208096b595e9293b483b6e8f926ec0a41a3f1d44ec07e83da176b3e691c687e449e210edac0a6ee10a6eaddcc4c47e0036c167202470cdcfa6040009480f2a06e95ec05d8012d6b0f9, 0x73ee25c1b967a25e4948002cfb016b0f9dba0440411861ec30d7c6dd8aabd5656b35e0009bed82ce4a407950374af60284b1f3b76ed64e016044046833b4821073028dd20ccd922baf3ed1fbda7af59ceb085c7bbb37e060, 0xe10989365632ba02c006bc7b453748bcac68ee54897f7104dc006bc09603cdd150bb44a55ec0526e8fcd7e8e3ac1d9e3bdad6053429babd2ea973e691792f2b1a3777720fb10cae2fe5edef5cd710e65ece7ecf40ec892f1, 0x96bf75904b000069ebbb37921e9f2bdbd4e12c0060ac1dad03b3da757999e506bd2f9bf06b89d4c8473f38801e0035e6c001176805ed001e540dd04b5ac4a410137127ad3489fadc3884fe5dc734ee358eec8ac165514b0, 0x25c0017bd66e1642362d6ccc53ed1b62595a5497b800bb79611b2360009157956c919c2c6e52f5ee0032c29c5e40032d2f757a0009b0f91b8540eae3695b850d0914dee8fc001295a9868eb000cb4bc8948003f812c25800, 0x5a858d8b51d3060032e9f52c60032b65acb376f2e658c6a6f11d98322f0f4a81638d245c0004bd681d9d5e9771226f109ba2a075750ecdd9db6a1492ec1837236b770006e8a81d5d4245256967db1a3a36a3f25c0455eaf7, 0xccd9bf531ba2a075750914c18370c1918de32b8b44f9d1cf98405df5a858d9dd253060006e60cc1dad1e3bdacf8f283b3abd2ee273f666cdfa9b493add601ef891b6529aa3361ba2a0757509149051b533a682d177edb917, 0xd2ee273f666cdfa9b493ad137ac0ea91437454256d36de24b93396880a19952dbbb6668a5ec426f6e0c000e61cf889bd8000747d53380047a5a6029f500196cb4969000e401d03a00183825eb40eceaf4bb89cfd9b04dbda, 0xbc147d9d880bbf574006b40eceaf4bb897b599b379ba2a120a3696706d01226000374540eaea12285a1e74ba02259f6c2bd3ecab27dc29001964fb1f60005a36d4aede30f4d0cbd884399e7000097ad1e3bdacf8f283b3ab, 0x5a858d9dd2500c0030763a37454202cae9741996f8061060eb4700600183825eb40eceaf4bb89cfd9b04dbdaccd9bf531ba2a0757509837063e614c4c231a3a0255d15777d6a16367749626000d681d9d5e977139fb36666, 0x78e6e8a86a12d1bd7471831b8f9a2055d159130001ba2a12b6024bb0c260c001d5c1c12f5a3da795ac03b05375644b30b77c75a5dc4818ccc1ef8967ecd86d94a09bcdfa98dd150d4260e266e900c5a37ae8e80957455ddf, 0x175114001ba2a1a8747183c183722650b7cc1fd845b8aba003066ee9f31300060e097ad1ed3cad601d829bab2259874bb891379f1e39d52286e8a8377c74019a2c4c80b2ba5f06600c003076b40eceaf4bb89136f6b3e6b0, 0x7cc1fd845b8af2002dbdbfc1d9fb366692a159c5d413deba3aae983c9c372266fc7cc202b3800b7d6d9a756700012f5a076ccdac1d5e977121ef891b6529aa1ed66f4a426f48e7c78f884ea9142a0beda2d5d231bd622be7, 0xe246d94a6a8136541ed3ca2298873f3ea3279bd29691cf8f1ceac45b7f6deb39f95aa4637abe71076eed9b475b00035407637454350e8eaf32b6022d5b993e419db85b0d2b74dd0a76a156a8000fec22dc5cc001a386e44c, 0x7b59f03b3abd60f1f10950b7f6dd6ae4e3f260c6e44c4d0f984007fbc1946f2b3bca77c32aad500012f5a3da795ac03b05375644b30e97ccd9bceae0e00cda559ad8d9d8e803000c1c12f5a0760a6eac89666d61a5dc487b, 0x12f5a076757a5dc489b7b59f3583c73aa6e8a83772d10165703a0cd2f952b45b776cedfdb768eb600004bd681db336b0757a5dc487be246d94a6a8cfd9b1ed66f4a426f48e7c78f884ea9145aabeda2d5d5aa00347294, 0x87b2f4d12d50010a5c18f968e000dd15080af9c6fad8000019b404bd681d9d5e977139fb36666d601ef891b6529aa18abda794e2337ea642214c89018cc2f1f3e69275a26ca8114c42fa8dd2d55b05ab0503a80af9c6fad5, 0x2ae70e57b470019615aab5001964f99f3000b5403368097ad1ed3ca0eceaf4bb89cfce233366fd4c84429912031ac330bc7cf9a49d689b2a045310bea36ca50ea9ba2d4b601d60a6ef2bb78adf0cdba552dbbb66d1c6e260, 0xd8eb55b4369566f9a22db7acf730fcb77000da5b460f5aa00025eb40eceaf4bb89cfd9b0eb666d601ef891b6529aa1ed3ca7119bf53006422c55b42d568f868b1b3ba4a018001ba2a075750e3c3e78fa8ecfcdcaad67eefd, 0xe44328650019f91f03b853014b4445000a4f072737070a40060e5aa2de16b8300012f5a3da795ac330876757a5dc4e7ecd875b3307be246d94a6a81365408a6217d464f37a52d4da473e3c73747575096367747692ed8, 0x1bef9e0016aaf2002aec2c2d55e400673d6024eb3e9132f59c00127dcda1b3f6844a624c4a293d22245e138dd32f5dc49150fb9e8f93cf780bf622bcec1d82b06a71a77574b59698ad59c0040595c196ae80085b4e432d3b, 0x24f59f526691281d9d5e9778e1dde508fdcd9b1c438422a1f5e760ec15c71e33cb0f59bd7e6a6051ba53397daf22d432e0db9b2b86fc3d34310a6e105af2000b51692fb7340039016a2d40066912849c3bbca709c7352579, 0xc347cf1f347a3b83f63b7700159f348940eceaf4b9270eef1ebce7eceaa51de3890f58e34eea4725ab9756e622a1f57ebcec1d82ae72678ad73ef853baba5af07800d9a37f075f0000f9e0096bb9e003050b5077836e7000, 0xe246d94a6a87b59bf531ba2a075750914c78ddc6d315c1c46346811c7caf4fb61a2c74836c6c787addc00118374540eaea147ef3a1ec6d2cfa340004bd681d9d5e977139dc036eb0a64480c67ecd8758dd1503aba871e377, 0xcfd99b37ea6d24eb4dd150d2183b6763a6ee00025eb478ef6b3e3ca0eceaf4bb89cfd99b37ea6d24eb73b9d5374540036eb6efa43076cec74018001dbd21a400015437f2bb48000097ad03b3abd2ee273f66c3ad99b5807b, 0xd8f0f71d000c1c6e8a81d5d438f31d61a3e78f9a3d1dd8ef3b1d000d681db336b0757a5dc487be246d94a6a8cfd9b04dbdacdfa9b109502c6cee8ed25db1b1db4be6101bf2f464eb998e8006b478ef6b3e3ca0eceaf4bb89, 0xc00338ea73eae96c5674d2c0035a076757a5ded666cdfa98b1b3ba4ba4c001d5097ad03b3abd2ef6b3366f36c949c4e7700cf65bbe7ecd875b5807be25a98dd150d424531e60ec743688c68d0238f95e9f6c3458e906d8, 0x68f47763bcec158345ae968010b2f863a0019fb8a2756ee00025eb40eceaf4bb89cfd9b0eb666d601ef891b6529aa1ed66f4a426f3b9ba2a075750914c78019ecb77c74c55b4693c347cf1f347a3bb1de7579c159c74b03a, 0xa53ae8004478f65435c8002285fa23eb80006e8a84d8306b496b6a34c54eb59800bb79712fea3001ad1e3bdacf8f283b3abd2ee273f666cdfa9b493add601ef891b652826f3be21c75a4f0d6930006e8a81d5d438f0f9e3e, 0xd2214cdd1d5d42ddf498da10b0016c11823606305008027836098fdd2cd1759967d7b42ce1a4269543df50002cfb60d0ec195f3037ead220a3ab6debdd7a0035c6b9d743d712d60d7a002238f5e0daeb5d00095f30169262, 0x610f9af436abce2b2f63416bd7e583800cbad05a0800c1d6f2da1501b446346be7c4420da45c4df993b59800c436f2da6b40ed99b583abd2ee243df1236ca535409b2a0f69e567e7d464de3e7ccdfa9b493adcd894b3be69, 0x71212c001d522812f5a0767b4eaf4bb89cfd9b0eb00660fa0f0560d0d601800621b69ad1e3bdacf8f283b3abd2ee273f666cdfa9b493add601ef891b6529aa33609bcee6e8a81d5d42fab59e3ad27868b1b3ba3bb6363b07, 0x6117799cb3ac3555eceeca6100003b6786b2aaacd49ad8ec200068301fac890e0ac1c550dd1500a609dd5e8b66ccd5cfeb0cf9a45e56ab585a74259be580e5a573b922476decb0700197cdf1be0019a5c9179d4af7735055, 0x682000eae8301fac890e0ac1c5500311437454183876cf1a1129893129a4742a343e45df348917aee1b399be0facd3548217061e65fcae80b575dd3b249ae343c60ddbe2177618fcd4ec07eea74ce449dc3984243b6dac43, 0x12625348e854687c8bbe69122f5da0b86ce66f83eb3421899f54cbf95d01614d5d765a9dd23c210b835dc3d81fa84adedb5921c05af5de6b2f5b06117b34fa800076127a1663d52db0f5800076cf0ce94c59d6bc00335bd6, 0x71cf334ebcb0eda5d26b07ce0f7b57b070007574180fd6582b07006374c21f505304ecd99a92a78ef6b586abd3af2f3806b37ca5357e65c1ae2f3907d7bcc20003083aba0c07eb224382b0715400c450dd1500ed9e342253, 0x5a407400423bc542d9d034bbd08c005bfb6efaace800b7b6d5a6bea0007540430837454350b47c357e8b1b39a3b3f2de6e556f3f59b0003745437e9573872bd840003aba0c07eb2242c20eb3d7d019f348bc9d2b8e049bc1, 0xdb1b1e1e961000e7c13babd2ee25ed638d5693348e65d3b9c9dc961793ac357bde78ef194a25ecd39f0dd1503aba870760a01004e14a67c1a2d5b3b0866cc5ededb58036778091972e0747e8da846faa87a422dfaf66e4d8, 0x80d88c64a430013f43f329b7b0c1b4a4348600049a8548743d2180068f868b1cfc374540eaea1a3b7b2de5246daadf11308dcb3f55b80068f868b1b39a497b000307374540eaea12298f37a918d1a0471f2bd3ed868b1d20, 0x4845bd5b6188db2be03374d9bbc56906fab35b14be3ab7690c006b0cd2f6b488b56cf0971d000d8e6e8a86a1611b967eef94845be36caf80db377890508d2f69cc483597b000638ccbaaf489ba2a1883112b6486714ac224, 0x7a8ee5ef07d3ac074b0a43db45a2576f1bd9474f9963c3490c001ba2a1b608bcbabd8001ed3c9d61abf1c665d3b9c9ef6ab499a45dca5e794f1cdd1503aba8747347c35854b1d1d9f9b1df32b708290d846e5bd93f59cef9, 0x80db3778870a73569b4eb30006e8a860a85299d9b3360007571e1ba2a18f9a3a6779d82b528003e658f0d69300008d83806374540eaea122809dd5b9f78ef6b58697cdef1b48bc97958e1c4e70529aaf4e9f1d5f99526672, 0x1299a739997123a13202734e379f20000c2b8683b093d2225334e73042e2ef3b67bd155c55374b718619ce40001c131f64002b90b2364402a00363876127a444a669ce608529eb43e46e8a86a1611b967eef94845be36caf, 0xc794776c6c77cc1ff52b3656e99de75b302b9219b000c2a1d8861ba2a075750893d2225334e737aee9353bb8d274743f880d1ee3b5a234d64cd1dd3b21238f15bcfc481acc0ae48b72c2b202b7001902d9e400001d849e91, 0x5b0d040030700c450dd0234861db422531262535a6914687cb34eb27aed073987d3accd0866a732eee9d23b866c58705429627835218000ec24f48894cd39cdeb90c749a9ddc693d688d35933476465c48e84374540eaea1, 0xcd2247593d770d9cd9a02132e1e5dd38d0f1b7cc7bcdcd4369d7912730d0707118d1af9f10622c7db8041e1ac2b901b6b6bc30ce6de0b888c7eae2db3630d1af099700186b0ab6d6d7861b6800c4588f120c986190000085, 0x6ef6f2da5bdb6ad240e8004864500330732fa2de53c9d239f013babd2fac0299d5374541cfe3871212f4eac2d64e5960112772f64b0927c1d8280e8daaba20f38df07ce0740063c374541780764a624c4a6b4d23a151a1f2, 0x343af62137b68200306c439ba3f4cb800cb25441482900090d8380622865c13babd16f1f583c903ba91e663d197a7f3281d00090c8a00660e65f45bca04fac1d59ba03b9fb3e9110f79b1c46b2529c4b536a82fe58707315, 0x6280a40024300c7548a1ba2a00743e81acd8f5f400dacfca473e691792f2b4ae38126f05c73ccd3af2d61076d2eb01273b973ee25ef3d005258425ea7a7fa1b070080279c4cbad54e74e47e3419750f46e01d000754dd150, 0xa1940e80003a759ebe91127a000d129c2abcd83887cf9a55c76690ecc8521e6ccfd8e34eac0792b09dce932c36cde0e97713ac8035c5633789320292303688a15025c3e55cc3d2ce990000930ec20d8a4252c2003055fd, 0x79c3709b4ba2c2685320008851e0a816100090d838063aa6e8a801d25275b0a81acd8f5f402f310e61c6d67ecf9a45e4e95c7024de0b8ed3ab083b697cd2b01dc990642e25ef3d0d27ac814961b8ac660ba6407db681dcae, 0x23e8ec0001d60e450a823bd1c45f66c3d1b83e497117001a38ea9ba2a12ba5d6f189845c8b80060e6e8a81d5d424536d4aede37b13201157a7d9561bc9f72e8b3a3b0019632e5dbcb28ecde4fb378000a81badb52bb78b08, 0xd43476a81c1d01aac3ee7a80d9cd3cea46d60032f9c138200311620c358558db1c0346a00065cc6a68cd44ba346000b468e37454350ecd6832b7060dc8dad04006cd2d06e8a82b9477b01366c25ad2c1a0800611be67ec71, 0x3a90d83806374540eaea1228c03245b3b720903ec047d20d857b6dd1ecd813babd17a271c0b50c3a76f32aa04800335d756da003363d7d019fb48bc9795a571c093799a75e5ac2580aa9dcc810480900001d60e6e8a81d5, 0xc787558381d22e5a0dd150d43b54972b947605710300c916e6d9e8e683b00d1ad654f2c07563e3500455eedb3ecc12802f2049889219140fac06023e906c2bdb6ea7d1eadcf638e04eeaf458b50c38e2f3e6516e090000f9, 0x2a07575081acd8f5f3f6917938e049e9d584b01dcbded27a9e4067128acd80063c3aac1c0e9172d06e8a86a1daa4b95ca3bc7d8570d6c05acd04d1e22c406a1f8089313381b5824cd8f5f3f691c7024f7d69dce409000006, 0x88d3f4ac2169c12002e94580ce68959c50480032fa1642c0036ae8e580b06236162c6ee5cd691d0a514ab3da71e3a048cc838311800452906558ab0009013f0a2ab6ce31180017d56e0cc13e8bc916e74e836c70e60001ba, 0x3ad011f4c94a3b540b19c1773a52ba800c7ac103fd00c916cd790af7312500065e928e600063c3aac1c0e9172d06e8a86a1daa4b95ca3bc7d8570d01134c7db602d668268c0ae22c403e74724300c0919b07d3ad011cc2c0, 0x88e560d74712e0f9738d757afa01d9bc9d2ba4de64801c9320742458e8090002432a07558381d22e5a0dd6a1daa4b95ca3bd80b59a09a39603a88a02488f880ac4712e05f560be5db78f31f615c34044fb2bd54e0574707d, 0x2ae5beb44fdbd8550eacd8c8000082efd8f77b000262d47302f3000ad859f064adb8a0000eb07252d1eba8003aac1c0e9176825a3471ba2a1a848a63cdaa4b87cab947788360011c7c68d6b2a73ec69b0d6159603ab6d824, 0x31111f21000de2755a0968d1c6e8a844cc85b000be443ec4eee2e625e5714001ba610b4b72d389fa90b22000479bc4b41d53745436126227b2c16b5c5c80044fb13b5e4ef721000374540eaa6296079d6b6e5bcd90320000, 0xad53fcf16b30019615dabb0005f560be5ce3baf1ee6c7aef7f3f3c9d2a09dd5b9f798e4f0cea54b83930d619001b4a6412930f8575280020240c81619c3200169642ad191b7ce7d001b75695684854c7676cd8db9180011f, 0xc32000ea9ba60e0748b968d1c54256824479bc48a67dd80b5a4a4b0e11250001ba2a0757508244784ecfb48322e6995eb0703a5a3474ad4864531e2d6961b6e3a245c321f4eb4047d34758249402b9095deb3928000a8e59, 0x488f09d9f690645cb4575c3490f0c9d60359b1ebe7ed22f271c093d3ab01ef6a7ce32509e94745b2500002427645cd31f63aa6e98381d2d1a38a84adaeb85778b41d434767e644d80b589ecb0929c236d96d4811d264245, 0x2772530b16338332122c6f2e275aa8644d8068d6b30454f2c2806db928000ea9ba60e0748b968d1c54256d75c2a09378b41d4325361303d806a5842d2c894e28ea423ad3f40d31b5e76ee4a000cb66a4d4800374540eaea1, 0xcc20632207f2f3b02dc9a327ab5b0cce314a090001800fa455f4e1900045cb45750488f3789d560e075a0e8e2286e8a84ad9280440b9a327b9f64a0003aa6e98381d22e5a34715095b5d70ae1a0488f378b41d42af4fb1a6, 0xd7a940734b0d7042a4a000386399211764a00000ea4360e018dd1503aba848a1172d1a39a0824de35d6e2cad929a2b406add57a503e9d6cf4cd049c04ce7ac83b3c77b4a53526a67579bb3e638718943499830f7baa8e9f9, 0x1d4b20006f954f2454e000cb45472ce586454d1642e83c95ca8029c3c8003371885acb4b6d95b96f90a706d0249c2e9a6e100176d40ed00019699166e000490c6e42c88000dd1504845be57ce3000020099d5374540d0ec1, 0xdd0001692d6a75b9c000249280230560e3aa6e8a82c80780e8beeebce32b47cd67af373b720003aa0218401303ac1cdd150d424534757595a049692d657a7da71cfddcb91370cf954eb22802c800047d53ef948abc8f229c, 0xe400007adbd8bf884bcddccc23df90000cac510a2000229c7f8f8001ebc1a95f1f0005438a1d5e35c6c0017f3af7738d000609b976c4ade23c50002d65a569b88800869514a86d8dd12e8b51692fbba8006e5a9270d214fd, 0xc1cda3348947b41e9da6a64226283b3abd2ee273b813c15b6363ee5609c6e8bcf8a2a26cfeefd2ae70e4171fa5776aee0071ec3dda1eebb86591b3f208db0101b7200019a44a076757a5ded67cb9aa98a2720075046300cc, 0xe41c9294edd5a544b1a7252a1c9b7500031047e579c34845db930005acb4b88d2b31a90b92f250015891b625a572c0731c32edc94000131ebc6803809a247f68a91fe445db7cab5e47c900066e57766f91800cb4c6b91000, 0xd47736a48df54c4b096e1ae480006c61402782b077205ad4a7066eed4779a7cd12d837371a4bd1bea989612dc35c90006562584b0004b0a5863790000c1cda3348947b41e9da6a64226286c07675604f05708db698b750df, 0x58c778ba18d36121a2dcf85345aa3829a000b59725a764400140ad25c36a5740002a2ba1708002a2b8540800cb976f2d2ff4be01c04a77634a05915534be0006c013c1583b0a376a245431a720e48b58ab96f34262294cfd, 0xdd4a6b72b04a9870f51d15e36a680060ecd2253532116d01d9d5e9736c949c4e7739c361ed67c72404f057241ec3d5ecddce35bb4038092243e21a512cc370c6fedd3fa7fdb3a72a2bba4c425fe459b96fae864569e5b8f3, 0x90dc9c0060e8694493ab763143d6e018a00182b0686b02783b72eeae370d28aa75dfa70cc571fb81c9000304dcba8d3154cdd40033d12570864739e69128f1ded67c75a3619a07a769a983b3ab71045409e0e6d0c550898a, 0x2ff8d2de0f56edc9d3ad45a550b351a6213752790188650b596f5e695f68cc6efde0353a139f9113744c5000b699cf348947b58d30560d0d62d5b38d80f41d9d5e97712e4b0751fe02d66dedb7bc426d9e92f8597ec6f9f3, 0x6b0d64565c9b6f789b235225f7664033e2c77caec8005a4b5b92f26e41c94003f67d654b938001ec3d5ecdc31f1c9000673cd2251ed60ac1a1ac5ab670eceac3d6977121ef893b4d4c7386c1b6793a45e3813c1dc90c5150, 0xc15834358b56ce1e9da6a639c1d9d5e9736ce25c9013c1c540bfe34b683d70a376e4fc96d189b8270b13ac826b37899e92fbf7218f9c860019a44a3dac683d43b3ab0f5a5dc487b769a9ad1f01bb36f6d1800b699a5c9701, 0x858d153ac826b22b01b5e2a8f6459ea62c4b7ef9072552c02972565b46003770dcc180209480a63a473915a3bb31b805000c798f94b2b5517652ec800c798f8f9a1a42b462d1800cb28550a800cb0a594b000ce79a44a3da, 0x128f6b0560d0d62d5b387a0eceaf4bb89768e4809dc0b683d70a376e4f68e8a35906d6def14f525f89553725343b0694de6b46001bb614b6970339e69128f6b0560d0d62d5b3876757a5dc485536cf2748bc70278384dc1d, 0xcd2251ed60ac1a1ac5ab670f41d9d5e9736ce25da3c978ee4b076146edc9e8a0ac06d3d709dd9bb5706e1b434eb51f51a6897b788d092f54d7640060ac1ad9c09f25a5298934720b6f7899d5fa52c02972565bb200339e69, 0xcd2e484a07678ef69d5993cf81eb4bbad769a99c49b61b19dc3da52e24a6b06b673144646d72490db95826eae3768dbd9c3485460bb1e7a586280052ba99bf76dd18b4600339e69128f683d3b4d4c73a435a3bb321800621, 0x182b076991e09c58bcbaa2a55150800ce643493076cf094f368f8ce4e99ea8f624c00129e9d534a85ecaa00019755029a00176ae1dc2686948005a3386399215182ec79e9619100045409e0ac1ccd092e7a710e1339991, 0xdb062b0560e3863992142624cd9ee160d6d17049a4ec0ecf1ded69d7579f1e4bca1eef2dcb2746f3bacb24ba2a85aa8ac71232498000f5bb494ae1b43bb9886e0aa01f0b39c905379fb7f34af00ec498b258a542a6afc126, 0x774f8f441125e2e25d33c0250a68000f5bb59387b6c7db04570560e0ecf1ded69d0a6eade4e97797a794a3bc36c1e92f24ddd7c90b202e4e50125d5491005508ce4fca32032992de07954b500002645772b043223d47b6ea, 0xd23a14fd669b879cdb38210f3708114ec7845a80001322bba9826e5315828c88f61ea01c9354ce11b6e8c4f83fa854b5678d0809d29893128bc348e851239a5c36730421e4113cfdbe935e16995353b2e127162752493000, 0x1ea5aaed07678ef6b4e853756f24fce9779770b4f2946ce6db9207a49a978b500031445409e0add4498a87141ec3d6ed16a0ecf1ded69d0a6eade49f9d2ef2ee169e528d9cdb7240f49352f1260003d6ed60a04e94c49894, 0x562d32532a100182b0737b47a5a65e9a1310a9aa49196f60027cc6d232dec0012c25b869bc8003f81e9e4b762a182b075dac69704fca91424c5ee10b55418327ca3d2d3015508006ed85294d47a8a1846fbf6540003050f6, 0xd221e92f24d7727f1e51f1752f51c467b0f0ef33e6890a64549316a6ed850a8013c15839d13d9d5e449cb2a1e4b4a7066a34c5c80f390a6f2decaa06b37e84a5ee0db7b6d4ab96f3426205b9b5a575244d5c820a46639c50, 0x541c813137b001838a818a2d4f1ded3c9796a503b3abd2e6d83d25ed3ba7b48a4d772a87483ca3e2ea5ea388d0db7c8a9266ed85009e0ae4ade694da2232615531a1d83799bd8000eceaf4bbc7314f69e4bcb5286db4ee9e, 0x3e658f0d2a00001d9ed67cd12f25d5bc72a183aed5c13f2c5ee12a04c5c826bade540003071503145a9e3bda792f2d4a076757a5cdb07a4bda774f69149aee550e903f99f34492622a04f0537bbb5704fcb17b856885aad6, 0xe40b59bd8006ed850a8013e4b4a7065605420494b1f30153e9508003ec4c1793bd5420032b1302600008a9263145a9bb6142a004f0707678ef6b4ebabd22f274bbcbd3ca50db07a4bc935dc9fc543a41bd8651f8a81bcc80, 0x54f5c92680024c6288a813c15838a816ac28dd95068404e94c498945e1a4742891cd39cc10879044f3f6fa4d785a65c4aa1bb47eae1b6716d70b06b684e7704fe3b84979c15137ba53516a41190c4fd8bb96a00183131560, 0xc424d0b329f70b8ee33e7e13693827abe8630c4006c538c8865c176bb2002eda774ee0012852b23fc8b374862edbe55af23b46000fea1544348243000cb2885108005acb4b90726a5670c732422eca8000529e1ab496b6f9, 0xf85cb23e5dd7158beeed26784d4f4657097d12762f8ca000b2a9853d34a32800c23956188007222304600072022c458002c8f9775c562fb89618eed26784d4f3848cb9fb4329157c135df43249caf8001647cbbae2b17d, 0x9064b62486081422c4661105a0031280900e45694ad6a58c76a998b244634925dac9c591f2eeb8ad8f4beb76c2982b0746f57d1cd0d4fa9064b6248607f00b44588c86394f28465c424d0b329fc777d927358a8c0b400625, 0xa98a7c00013dcf4ae9d18823fc88f390a5c92beb2e2556aa2c04c73cdd2189a00022a499bb6142d462809d2949ab496b2a02c98971ebe5dd776803809c9d68e9d52c38639921277da06358ed5324462eec82d2cf3230b199, 0xa2519c0065f4128240060ac1cc3a8ad494146f9dce91d0a245ed38f8ca0016eb11b450c4006e5cdd5995f000cbaa654c800027a8d316e7c198509a28153f5976561752c02570ae824462e5b1c648aef49a0004c5a8d8ef22, 0x5a89311502782b076146ec0b7066a34c508773934c358540381225b894982f2e4126e37a99d8a56510abeacd530c6de6343148b697dc7bbae2b2c186319633e28621456d15493b66f9dce91d0a245ed38f05a00104b0d, 0xcc7c93392990003db7668f1eb8294ca5312625334891ce6e383ca7175d7094c80070c09f3c3b6d0abc34260ac1c3d6ed3431ef70f5136775d83539bae0003db7660a0ecf1f4e853756ccf4bbcbd3ca51de6634e59cb92299, 0x8620033f6ec1eb82b0707672b9e342253126433348910f3a4747b8679e085d238e056a68783d8771a607bb89bb970b10b13b830d1093ae00176f2c02b0560007b6ecc14a674571577e433461cd4989c9e0876d3aa51cee97, 0xd0894c4990ccd22443ce91d0ba3dc33cf042e91c702b534089ec2651ef516e131304400054e7e5323d47b60ac1c14c13bab3d6f1f4ee97cf99cb4f389ceae3afc7240f4d9d2f5c2c1a9942d8b785119c000d5868590aa405, 0xbc030cfade9bdecfdae359bf2d77092c68cfb742fc1a04400335daa8ce0019b8419425a4fac5b3327d40039118630c0033b11100c158001edbb332a9922a08a89eeedba816a00220019f94c8f6dd83d48ae0a8ce1d9cae78, 0x6288ae0ac1c498b502d1ec3d6ed64edd8a6732e7e75ce7c298277567ade3e9dd2f9f348bcace5a79c4b8e7737e1ecf24cc87c7446691f0449b3b96b858373505b6d0e0c5be218624658a6df5be08b27c4925acec15c03, 0x5a49af7a7f1870e093000d2224de3bc95e6cdeab5e1d95b2d3f35a55681a8692600024c3b3abd2fa7955359add40b6e82d0019ade282b000628110d8d539cf32e692fb8f5f2eeb8ac2503bac178f9f348bca75aee749022, 0x73f9a829eafd3ba79ca112d0cf259d926bc193c169260007f3108930eceaf4be9e78e0b502c180c1364b3ed8343b06815e66b554416800544d0f488930ec14dd5e7cd13abf3f638d3ba5f4f394224f25e3bcb528e259dde0, 0xcf9a2757e9dd3ce508968678ef2409dda00f773273435442606aee6d2049a2482dbc0bd59e556bc2973652772d5b9eb713a3f7bb8a92bf05a003060378505a80067ed2224c3b3abd2ee24fe2a21abb9b3e689130d0f27638, 0x24c000b542149a7ac0001368aa8ae19142d50852698a001b95821912d40033f6911261d9d5e977127f1e3bc9c14d9d8a27205a452a50d55444980060ec14d9f068b76d1a4449a720ecc533f3abd2ee24fe621c70e7f35053]
private def sub_c_0_4 : List Nat := [0xd214a68960c268c530d615bfadd2fe618672dd689dfb4ccad28598a000f273f638d2224de3bcb39da743b3abd2fa79c4b9f02783b109fc24c62aee1142d4dda899eb2cdc9748529c184d13361ac2b7f685b3b6e97eefe2b4, 0x22845ae0dc35aad9f0682200004cc51505407d550d2900edec9a24d001bab8a1f500024d4a3c0027838b51eb6ec62803809b824d109529a24b496b5a3a594f58918a00004cb53763d673849e9d0eceaf4be9ec1583b12f25, 0xd119d54a392d5cf2b48ea1aba5ae9d89a3f8bfa0c47683a0d1b3c695456fadb0a085706ce182b0018281101acd99f9ebe7cd22f271c093d3a1d9e3e720a6eaf4be89798f2def3d0766ba9c48d8529abc7b3c00571589324d, 0x540eacd824c002b3e69128f1c3b1270ef5e73f638d3aeaf4bb890f59cb8bee6d4983b485ce04582847e0f7bda9e2b392d5cba8158df7e773cfe02b0019a44a3c70ec49c3be7ec71a75d5e977121eb39717dcda934869e, 0x6b2d26e45d0562d4aec1a95332b66d8dc4c579a3acb02ae5bcc41e79fec1197d116fb565b3de25ecdb28ee153e6a64006bdd423e5696e77ed2bd310612df2ed4c8305320036ead68d35cb1b174e112c14c80087d3647ca4d, 0x4a0bd61f1a1d83ae25810a5ec001286a31cd6d6deb49b91121a91a1a7b2b56b2f50001f5ebe911279b33f638d3aef94887673e5aededb5e028f86d6b079212c29be349f9c9ef53f224641e3bcacf81f2ed6e6d43af526aaa, 0x75baf388650564982583c0001f73667e7afa444987673f8e3583c924fa77393ded4f15825e0edcda19f195f767a41753be529739e52910f976811013c145aededb5e028fa9c8fc5323997aaf649a4e0d0ec1d7012c000e6, 0x610075839ba2a15d56444c025b95822bd3ed3f4b7abbbcc5d0add000780000eb073aa6e8a802401004d846e40795d626012dcac115e9f69fa5bd5dde62e856e80024000090046e4d466e8ea8134c5b9c6e494c158380303c, 0x5759c25ea487b2f6f81f8001974fc1f8000b2316e2e6fcbd40062ac538adbfac8000af4fb2bba00a640003cc1490cea9ba2a05c43e82b4cf6284a664d4c8f8003e5dd79c41582b0006e8a868a0358f43ea6724c000099d5, 0x2698b51e0c3aac200eb0737454350de695e5d0c695b20a7e239cff215b968e929024af4fb1e49f6914fc0000266e8a85e62b6634ba0dc47da8f0603c92982b070063aba848a299590bd4091f356a7e2862ad55d8f775e71, 0x2286e8a804b0fa0ad33d8a2d3a3f3a05287b015c33971bfa90158000265d01e24300c7548a1ba2a19b1ebe80cfda45e4bcad2b8e049bc15841db4e99073eb00bcbd07bc43b436a7ce20ad4884b89665d5884b0003711f693, 0x9fec128e92902412cfb02b0013fd82615024af425af237812c001149fec109251d3ac06b363d75e6c7b3f6917938e1cc093d4fa75ef2c009600009a621b98281e1263aa6e8a81740572c08502b0008f81e494c15838121d5, 0x24c0ae568f95a4b591f4e3d2612c6ff082e92c015800dcac12b50df00182a8e9293ad855ebe8010f9f348bc9d2b08849bc171c1d830b21bfb8e939551096000099d561007521b07374543508dc4c48fb499f82de62015a48, 0x7cbbac44e710e651dfe1f8000e44398730019aec317500196f2f95c2b80032d97524c000b468e374540eaea1d85c2153cb09f2b596e10a95b900870002d06e8a81d5d437176a83c0000900eb07374540eaea1c1404e4a03c, 0x276558c44afda08b778ee5c34d041267d28e4011f1632e2e683e84e80e1380039109c13800168d1d474eb01a7afa018dea55e621f3e691793a56ddc22126f05c727e0c39a61298547c000c2b67aa2614001a924c570bae3d, 0x2a04501e4ad1f3a84870173ec699842d29c73f48fc71276558c44afda0c0d16ef1dcb869a08243f19f4271001c48fa6461609c000159172d15d70a9d5374c1c0ee8e2a04501e4ad1f3a84870173ec699842d29c73f48fc71, 0x31c001792acade4380002b22e5a0eab0860e6e80ee8e2a0452ba83c95ab4a71cfd23f1c77898895f8548730302e69b6804e9c06a4931b12eb8f6640894f0fa34007d09c0032d9b1362000159172d15d70a9d5374c1c0ee8e, 0x11d01c15800cbe86d0d80009c0ac8b9683aac21839ba03ba38a8114aea0f256ad29c73f48fc71de262257ee5c2ba876130302e6c4ae2bd3ec69b6810e991400c71f8d15474e0a99000c0d16e1ac2ac7d8f01a3f00032d98e, 0x11c002705682b0624bb3f009c0001201d60e6e8a81d5d424518402b22e5a1a0e8eaeb86b0a83c95a3e5694e39fbb94c411f95f1c77884e5339f67013d45ac0c0babd3ec69b6813b21c5588023ec2c58d0dcc82e34007107d, 0x6dba3f4007d2410182a279d481500002bc41888a86c03740208bec23aa4518381dc798f81e168d1d2b56b4b01d511df8089c2b8693de80d561f73d406ce69e75223e001a3a64530c2cb8a7e6ec2da388001582ed3f5f8189, 0x3ecaf40a9a87e0225b5b04601403242f248a3891f36d0a8705204fc0a800015e222a1b00dd00822fb08ea91460e0771e63e0785a3474ad5ad2c0754477e1c200ae2068386b0a9a8112dad80648022af4fb6db6094017923e, 0x2a05a3474adc2b86b11024d4210520422d15a035585d0fb9ea036734f3a914c800d1d320711873ac0691f0002a00af601ba01045f611d5228c1c0ee3cc7c0f0b468e95ab5a580eac418884744709db6f84341c2b868089a6, 0x227db601ba01045f611503aa4518381dc798f81e168d1d2b56b4b0e103ab6dec96838570d1a6c458802708e88e1527ea1620c8f94ccfc3ac06b363d7e15a9f3f6727938e1ee84e000754dd11460e0741580822f8f31f03c, 0x1c84ee41a7b0000af601ba01045f611503aa4518381dc798f81e168d1d2b56b4b0e10d070ae2004890f509d60359b1ebe805e621f3f67cd22f274a9c14f09ee11638126f05c705dd3a18615ac0976f78186a76da1500002b, 0x60e1513de8ac7a7055b4fc4f60002a1d53744518381d0560208be3cc7c0f0a8168d1d2b47cb41c2b868089f6c45880126a14f61f60205d8569e13ceabd499eb39a7b000f5f403c9d2a705e64fc570ad9e86fae159c4373fa, 0xe103ab6dec96838570d1a6c45880274c847c6ba7004e00013815ec03aa6e88a30703a0208be3cc7c0f0a8168d1d2b56b341c2b86b61622c409ee705382e09e13ce3dd01aaf5267ace61380002b01045cb463cc7d8571001d, 0x3edb00dd117d84540ea91460e0771e63e0785a3474ad5ad2c3840eadb7b247ce15c346995ee22c4090f50cc8c2c6ba404e088e3fd9b5323ac8f80002b0227db601ba01045f611503aa4518381dc798f81e168d1d2b56b4b0, 0x2facda231d600c0011f1ba2a075750824228c1c0e82b01045f1e63e0785a3474ad1f213b78bf6d81b096b4b01d4d070ae1ac45881218060a89ec2e88e88e4199b07d856add3c27904fa2b526b000c000158080221396cef1, 0x48000058113ec754dd150d80023907081d5b6d3115dac6bca3a500244090001ba2a18f08a1d5d42c1d2181d0480af10622011b0008e3e22fb08fb1a6c358541e168d1d2b47cad696013b78c6d7ec01a7015811c0c4b83fa, 0xa8150004f5a24a9d05c6c0a8003600085acb73664b18d383027000d9db6b66c6a078000058060480180000b023b0004150374754fb683d43850126dad9a9b0b66d5e412b56b02400002cea9ba2a1b00040245b92ba956f5, 0x2c08f0b1ea093600084ae8d8c0ef66f08f8270544865d0adcf84f60029a4b831690c007083d48f8001ba0168d8046f6303c1b6037809c152b1aa722fc376396c00045f1b1170008db8346922e000126c0010c109230f, 0x2e9c22605344aebd800485901859610000163d48a625022bcb6000895cb716cf20e10988aecba3475af6c30c570ae0002b7960b716b5a25700013126ca8aadc001543b52b95700000c02c0470646c0f14ca990005b13da99, 0x388717300500a0003358500a00001200bd8002310707c4ac025ecae2b06256e307e40c3f6dd18600002a4d15d9cc1c0000b049b0004707c4ba8408af2c45880aa6f5a2552695304602c00c4adc5b2bd992323beac000056b, 0x5ad2b55c000d7802f128f5d424530a011260bcb1e63ec2b86b60008c44ab95c6f52d06980f52aa25bc56e304dab1b7902a71d5b6e3a1c6584de7710ee257ac75db000a09e68c4c8350c495c000c2c5b67e312001b8b11620, 0x240bac0000b048023676dad9acdb60707683895a0800d80021366cddb5b38122ebd43c82606d55adb0656b41001c191b46a66c0000300bd800207aab8e0eb080000bc4bb00041141eb85350ab8d9db6b66a6cdab1b790167, 0x2e8634adec29e52f5a0800d799e013bdf0fa09049e941299a7186b4d64cd348a34775c5739821d33b81782533e41e0c7b86d0a02f60008c45883676dad9a9b19b2eb6823d42d05c8d4ec312912981309d318dd84896a6161, 0x1188b100f50b4173763b0224e993db52c4bc277b54ba922259298981988c5c0b6b69711a464ec9193c2e000d8002311620682c1f840eadb6988aecf2c6711c9035200009360008c41300ac18960f53187b07001b0004620, 0xd299a7592340fb9cf183347740878ae99dc00917585c601c191b181decde027054ac6a9c8bf0dd8e090006bc5d79e013bdf0fa09049e941299a7186b4d64cd348a34775c5739821d33b81782533e41e0c7a9170c02f1e015, 0xcfce271c3d0d0cf3de4bded62e85ea00bc798fb0d3c77989594881a022af4bf008375c191b03c4ae2570ab360b91e4b40dcd8e0eea9c0b30ebac000548d45a02e0008eb0f4a9054001af005ec00119e013893129ad1efe91, 0x17c191b03c2d8bac9eef1478091ed07dcd99fb1c3d0d0cf3de4bded621d9d5e97743b8a2b17929af29c4bd45225f81063cc7d8684ae152d0abe6eef38d8e601dc698ec86c1a4226000035e02429af69e5076757a5c3ee6c, 0x2d81f73667ec70f43433cf792f7b58876757a5dd0ee28ac5e5e3bccd22535dcb893a38f31f61a4aca440d17e040f284ae15d80bad1e118de24f5801eed1c7661f2a7068aaa363988130d90d9872dd3f0b7000d78023601ba, 0x16020dd70646c0f0b605a4f6f403e96c000020dd00be0c8d81e011d805b0bf2bd2dc55377a0b3b4baf638f92708f36646c2ceabd7b96c00002d1b706375b00044692cea9e1ec6c27abac006bc048f68041ba017c191b03c, 0x770cd198002a05f8046f6c79c1382aa755f6427b561e1876b6ecb164a003060dc8d2c00006bc0100f36023e2d802c3e97e7a01695727b2d1b080f1eeabebdc006c00105ba570dc5b868e5827b0012b8ed6f10a85b8006bc, 0x29aee5e5076757a5c29eb00178f31f61a12b85408ec00108f81e2f7303bd9bc70786e1382d70b76fbb1e83d9d6244978ba5cc2c025d19ce12c96a2b2dd8fc30adc6901d3d9219b6cc6f012f1c6466a473d1568ed45872034, 0x1b9b1c7cd2f618488c5b5c6ba00288512411b3aa28dc77ad70000110109a766ece8ea1536ee7934cbdc006144bda87676cd8ea978006a1c285b8aa6f58eb4ab78a5e0005b005ec00108cc8a0f5e0e8cc006bc2d8091ed691, 0xdeac325d5662ceeb800391cba25c4b800d78f6b4894d772f283b3ab399a4b4fb7f0004637ac3d6fc000088082cfb62b330c24462dae36c00002f128115e40206e6c71f35177ab0c975598b3b6b00002c088084bdc2d34af7, 0xdd9ac5d282e7a1a45dce3cc7d8540ae22c40f53842a79af1bd01649b67929b064bc99934ff58012efb1763f1214f8352352506574003013fd454ff000cbe80901000ad7400f3bd40008db12cba78200005e25022bc804545, 0x4bdc2c2d15d7832cd861543fc7f8006bc7a188b10324a93455419c47887f8006bc0225b11980b0118955c25ee16bc9aebaedb0f04d34b31d00903b3abd6016ded3c978fbd6a51544719f02994d0b4f648936b881b00d195d, 0x168cf12ab84bc16ded67c0a65342d3d922404785af26badae203d06ffbb358ba5d22ee7606229d625cff6ee4c535d7611827a4edf666214c82111bf1a2a56c9047b12e0023ac3d2a8bb00016c01604519af2c4aae1ae808, 0x12e0035e16c01604519af20118955c25ee16db04b85a048f41bfba86baf6b4894d773889ae301a92984e2bc1a2a5504b8002d88cc058110118955c25ee16bc9aeb6b12e564d34ba87aef49d897001af012076757ac00416c, 0x77388b102621af988aca0897056f6115d2411ecac1c597a48000549a2a714ae8002d88cc058110118955c25ee16bc9aeb6b6d825c9113b2babb37709700002005a33c4a5b15c0114bdc2d7935d6d6db1bf0972b2699decba, 0xd22ee73e63cc7d8684ae15c45101bf2ec0c24ec903c12a85a0d315d350c4a04c521c8480006bc01004405a33c4a5b15c25ee16bc9aeb6b12fb757613bd804f5bf2d60b4091e837f751bb3588760a6eaca6bd9224e95ed691, 0x5e5b000425ee16d744bedd5ac480b3ed8d827f9861af9f68204b800023b000454556f4486ba08970528ff000d7825f6e8082d802d19e255709782d0247a0dfdd4011e16bc9aeb6bdd9ac43b053756535ec91274bac02dbda, 0x2ddbc49e93b2d1b0a25cb051fc236da629c91d25dafed8b4e6b5b049f2aaadcb46c4972adf5c96c8a3c006a1d9db6b66aecdaa3e656ab7001a84088082cfb627dec5411b22b31af5ef3e4b7168240000b623357002f12811, 0xb8c090006bc0105b04b87d7a016805a33c4aabb36686522ae0123dacfd8e1e7bc97bdac43b3abd2ee87714562f2f2808af257a48126bc7799a44a6bb9712744f8eb2d4214e9f912cebac01801a3200833e6c0c403e56b2ec, 0xcd9a194896c466ae005e25048f6b3f63879ef25ef6b10eceaf4bba1dc5158bcbca0b4045792bd240935e3bccd22535dcb893a27c7596a10a74fc89675d600c00d190010a3e56e0c1b89997616e9b7bc4b42feaf74e5b4943, 0xa652f593a784660004b806011bd9bc4ba6005b0000060160440403c6babc84b8000220237ab0c6fc373638f99754bd34830001af0b600b02202119af2c4aae04b87d57af402d12056e0937ab7e97437012000d7825c3ebd0, 0x7222b456800d7801805e3cc7d86b1168a1dc430e694529b1eddca2351e0000302480bbbb0600bc798fb0a815c41858d716d97b4281d24d4c01ff45260001922d9a4d00002c08f0bc798fb0ae1ac4049d62ce8af861cd716d, 0x80bb000401101697b8596c6d7bb97613b5e40c3311596b8c110413dde235d3160c7cd8f00ad345ac79dfaa33dd8f40405804c1b467286951e1fd2683aaf42b606ab860ed057f0000178f31f615c3588b102784f2f115c000, 0x17c2c0363cc7d8680ae22c401ff5da4d1000e980df5648232a4d1558a88ce24b673562b3a0e470da904600000c02f1e63ec2b88b1008c6495268aab842d036850411180000880841001b1022264745580800d7825c03024, 0x3882300065e93a710006bc5fc25c0302480a0200880b4bdc2cb636bddcbb09daf2061988acb5c41035f063e6c798fb0d622c409836888cd14068938ee218734a294d6feee5d415d114fa1fa1581180035e6b102202104159, 0x60ebf93ca616034563d9a80fc39f6941bdc5279628696255ea068ad68c0035e622c4056180c47602000739c5734c0400630d48bf8000080220184b80b4bdc2cb636bddcbb09daf2061988acb5cc18091f32fe1198f43fb01, 0x6d6f9979030c798fb0aec0c19bb9310d75d84f49de622b2d7046168d852e16b1e768c06b1e92710160147c859365b446000d79b00088d70160200325ee169889de622b32e0f3ad627a091f4b5c411bc70663cc7d8570d622, 0x6d6f9a5d1542ba1fc0ae48c9392b25e4c49abf8d36c03478889e8ea7e701c6cb0715ea0f26df568c0035e09700c09311620d1406b1e927218535bf9cd750ee4ae87e7e0fa1fa1582ba0035e00604825c0581101097b8596c, 0x2ba1fc0ae48c9392b25e4c49abf8d3168d8068f0d622d63aec403467d2d4a8a9a80fc625894068362bf26df54f2a0e6435c00025c03024c4056180d4980c1f9a9000c4002f1e63ec2a25c0880800c97b858301195141216c, 0xdc402c0880800c97b8583004825cb636b7cc232a2cba2a85757f6c0347889a90ea68cc1c4f0e77d0c1c0015d5fc018126226a511e8a8e70fd019a9000c4002f1e63ec2a25c0880800c97b858301195141216c6d6f9a5d154, 0x78de363bf28d30df7b00bc7805711620d1406b1e83f100c901987ebea9354103a8185b00000604988b10158a2a1f8c4bf07e85740000604802c08808c4097b8583012e5b1b5be61192eaa29542bac1cac189a2a2300035c, 0x7e53d8adef127aab06cd6b2ba5b1a303fd5ba519380e1261d807000d7802f1e0150fe9357f011010ab003024c7d86b116203501f991b464f2a0e985f558a201e83460010ba060af074c1da3000cbd2ad8380058401812008, 0x5fc9e473d53dc475b58ebb07e0000300b023b0004299584038a9167db1c17609814bc25d7970b6d8b58ff30c35f3ed0400e0000181200b023b00042c2119894ce709dedc1d1f03c6f10df85b0009d51592bb7d8fc3196f0e, 0x2a459f6c6c12413ef8595938c8236456635fa3a3aad62d0abc9ecb880afa53104e34592324a4dc942bc1d64b20f9332684e00002c0880e57a5fb1e63ec2b8825eeb807fa280d2783ad54c27000016044072bdc798fb0d622, 0x1c450acec638db1740a088ea4ef1063cc7d854d74522b1b009e97e06186b114ba1b25a36d88e8f65c0a2ee211c000089c62b3b140580e57bb0306262acd2e16b08c00002c0880e57a5f88a0060498f31f61502bb0004620, 0x2b2719046c6061a063abe6de24f49d88c97561047168d7025c1f81a1dc758a2b128a40c0006b1016038bf0060480231162007faee0308a08a174e983f00002c0717e00c09311620c7a4181fc06a622244b8000100440300b, 0x3ac25c00011d81c236dec911c0027dd66dba2300000b01c45003011d80022598d9d023e7840eadb71d63a13b0ba0000580e2fc04760108e1757f840eadb71d01f80009c02c0717e2280181263cc7d8570d011d80023116c5, 0x2a90131e63ec2b88b5c4c012e5587ca3c7e641b1eee25fc39c4b800016044072bdc798fb0a815c4588358833c9192526e4a15f92f2664d20cbfb5da83a844180066bb584180000e0178f31f61ac4451470ee21dd54358ebb, 0x9fa5c018ee27e8514180000178f31f615c406a0c4d1daa1a28e090700188005e3cc7d854d715801c4500361a0118887ca3c9d11e1629c9dd93f4b8106001b0008aa7249b24ff88e016038bf11400c091f48e80112e8d36f5, 0x2c0880e57a5fb600080605d0c695b347403062621afb16b35345ac0c00004e016044072bd2fc45003024c798fb0ae1ad80023116200606f25d4042a9bd4b41a607e1747408c54ef509208ed9357cff8972b0418ab107, 0x35c238006bc0160388a0060485f827030d8ef9b60304022af71e63ec34054046222e856f611a3d8740202c3d2dd831310d7d8a8237893d2774d1faad6467bb1e826010121672d800d2a3c3fafe6829353c83a81b5e856831, 0xc78057104052dc8cf763d04c020242ce5b001a54787f9e49365e83a5715ea068ad1ce00363c859365b44b800d80047629c62b298a5c1e7c19b1c0580e2fc4500363cc7d8570d622c418f77107f5fc7111147b28a39e42cc0, 0xc798fb0ae1ac458817f4f2d773035c1d6100385809456254c24f2c50d35ea068c615b06c8300072231863000d79b0018811d8a718aca6297079d6b60c016038bf11400c0900404e061b1f40aec27afa49def1410f99822bd, 0x38c565314b83ceb5b0600800c02c0717e228138186c7d02bb09e8247cc4180d12751e202c0106001af3588081ce5a360031023b14e31594c52e0f3ad6c1802c0717e2280181204e061b1f40aec27afa49def1410df9f3304, 0xc093116207a0202bd58051ebfa794c0d7038580c0d18c2b60d96c001af27460c0160388a0060498f31f615c3588b102168f65147fb9a2574e0e61e038498675d7a81a31856c1b2ba0030b16da1441c006bcd800c408ec5, 0xc458835889720c41e740692bb4295b16c24e4097107f5fd3cb47ebb734e969c56849bae0eb1c5cc03843f6e0836ea9e6b8e2062d6ab07e001af005e3cc7d85408808410567629c6d0383083ec04c52e0f3ad6608038bf114, 0x8afb80633aa79ae3a0d90316b558280000160388a006c45880ac1708f73f4e48e7001af0040e72d1b0018811d8a718aca6297079d6b60c016038bf11400c09027030d8fa057613d7d24ef78a086fcf998263cc7d8570d015, 0x1af01880b01c5f88a0060480236004e061b1c08959d8a71b40aec27afa49da086fcf9b1e63ec2b8680ae22c1898a5c2d63ce23b588970fcabc83ce80d239e606b81c2516068ee7344add28500ffa3f5d9cc4c3981269d6, 0xc798fb0d6221cebdb5c1451dce6895ebb398a0c4045711c000088e80160388a0060485fb63be6c798fb0ae1ac418f7763270feb14e24e85046ba6007e0000c7600306081380581101caf76295938c1411c0d95adc22b5850, 0x8f13f4e488e001af3588111d002c0711400c090bf6c77cd8f31f61ac45880631458f10ef456945fc24ce294d772384006bcd8e3b9cd12bd76731418808ae318006bcd6204474008016038bf114d8edf8030247cdb01822bd, 0x61b1dbf006048f9b60304022af71e63ec2b86b114ba07e550b41a67a8177842a71d157e37edd3fe1fb5889711c42873cc0d70318a283100004474008016038bf114d8edf80363cc7d85760622c4025c4713d1c3300ac170, 0x2cfb600f4694f63e785d2f06000360008016038bf011060bc8189a300c4511f2452e557c6cf0b07e0000580e22801b773000620000580e2fc45003011010138186c70a00c7773bd5d84ec180000a00c40400b01c5f88a04e, 0x5b92ce589a607e0000581101caf4bf11400c0201826907eadf85af7d8e3e6978dc06000005811010018071140600f1796cddb5b395e97e2cfb609048ae160fc0000b0220395e97e22801b60008060ab17924547c0c41f952, 0x5d94d15393d8d882c276b10a075aa9d1d4ac7057f68a09c0000d6bb0a00036018d016038bf11400c091f483046c0452babdc798fb0ae1ac7bbb17f08d58a959cc5325e61380000b0608d81880800c0388a03c02295f602d6, 0x1b2fa76e8f92b2698a52eb54e82c2e9d6035aec46af3d62db41f8000160c11b03102295c072bdc798fb0ae1aaa74752b1c15fda282e8000160c11b031d800180711447c0452babd2fd8f31f615c3402297edd1f2b5a34b7e, 0x2118f31f615c35bb37136d20486e4187e00002c182360620200300e2280f008a57c798fb0ae1a3ac0697f1874ad322629a609c0000583046c0c76000601c4511f0114aeaf4bf024c798fb0a80807f4d18212431ac3e9784e, 0x7ccb580883fd8bc2c840310798f31f615c340557f07f4ad9236907e11c3187f95690669b0b4c502a0000583046c038bf620ae5380b80c600002c1823601c453106b89225c047000d8002c071140608d80346954e04762f0b, 0xc798fb0ae1ad80023116dd1f2f9a34aec54e4f63615b02ba2b1ef151dcefc866b111ced5e9145d619f241861c2c7042ecc902a0032fa1d0ba000046c000c02c0717e229b747caec27a0c11b46954f1b105b7e09c174ad824, 0x1af00401100c02c071140608d81e03107eb640acb134db16c2108d805fb639540b84f7859683b2a9e361ffe2079f616f509c95f1e63ec2b86b1108e18c5147112b4ac0900001107fb148400b0608d81880e2fc45003024, 0x57a0c12ba36062018a9167db045c7cec8a5f3ed6cf0b5595b0030000160c11b031010018071140780452b97ec798fb0d6c007eb648470bd8a056c24b1d8e550b41a60b87649eaa78d87ff88024c7bbb3712fe20495b52806, 0xdc438c7261a060000036a3048000b4169c14054001baa54754a8011a8b2eb6c0110000180701100183351d49016038006e53112d56956401603003ae157cab005800dca6239100b0160025aad250369c058000100440580e, 0xd2224ddb39d4b61fa89530238bcf0a88e0004608ddc30fc000031ba343b60b3952dd9b888112dc7a550188f95a51a48bdda06ba475003f969372c104e000768ede0e07e003766e22054fa971da23b838b89db0620031eafe, 0x8d0e82700000e0316c8e700001b0aed82ce54b1eafe64e3857a9c61d09152bcfbbb59b92c00701ac1d79adc63d69871000cba96470800de23f3070c60006eb6c1672a5bb37110225a5f62b2c164f8f69f0f922f1d6ed035, 0x606388006bc00c6876c152dd9b888112d2fb15960e3d5fc6e82708e18d1d47c936a5d1e08e11ddfb9b0b8ebb7bf9fb4353f1c5504e1bd704eeaf4bb33c70e7dc4bbe794e1cbc9d1dbd1e473f0546ccda214489225ac1dabc, 0xc2abceed02b8ea4da3c6fd3872bc8300000c684b39521f2ae63a95079c04c046c120c000040135a4b5a70008000018d0ed8a7cb4a9c1c31cc90a39c911c511f12ee6bb560a5a15001c3687f800869514aa00e01c0036095c, 0x180375dba10ad4fd7715e225b7a76c794e8480006ce37d8287f80000c6876c6ecdc440896e3d09c3fc631060627681fe0a02603cb8ea02efb075923423ba440433477554382b134a413800006343b60a9106a534bb7311c, 0xdd9b888112dc7abf99384ebe03fc831203751d49b44288e36b60e8e027b682700064e3ff1eafedc57c36c152dd84089697d8acb04a8705dcd768c0d828eb4481a8f91b59f348bcad2b4b849bb673aea88e11dd2e6408f007, 0x8ea2387c920a5d8388e11dcd8f5f5dbdfcfcf25e5695a7e09dd5e97c719d5c3ede8f20ed9b4f90180342b1580001947e3f3240000031ba34254b7112dc7abf993df01fe4823a93688511c6d6c1d1c04f6d106000018d0952, 0x374418ac0c6a7c2387c95422f1a65a4dedf776ac147b88e3884700000c6e8d0ed82ce54b766e22044b71e9582a80c47c9178d37681ae91d400fe5a4deb05108ac000d786eb6c1672a5bb37110225a5f62b2c1c7abf993bf3, 0x39b541298941b4f9e5f8672ba000031a1db18f69f2d22b05506d545d1db98b4013d8311f210e6a6256000006343b63716ec96937b7dcb5485246398e22b1c16c15da2b000223cdc1ec56000006343b60b3952dd9b888112d, 0xc1403c8ee910ca5df59234aa10159a3bae0ac4d2915800001b766e218c6876c1522044b71ec752403e49b60ea5c4700f442e0bb980600da24158b60002d00780f000dd9b886305a25ac9f1e9503aa5eeed171d407e88ee85, 0x2d8000033271ff8f57f6e2be1b60b3952dd840896950e0bb9a3abf32d94487c9361074ba3c60a239bf4e1edac2a03006a216189b187cfba98aed8d9752ba0037604e0b423b6c6e22044b71e9582ba5b0aa03f3b45c75060e, 0x342548ac475d9c0fe5a96e001b3778cb52b0000030dc34259ca9013d8311ef314422e01c4700000c684a96e225b8f57f327dd81382d08e2b17c07f95d2d804f60c4726c5123a8073aa1380000634259ca96da03d1b621136, 0xc7a550df00f96bacb441db2e3a819a6912ee0d5dd252a92c4cb800000dc030596e00001b519a1c7abf993ee211c078b74bdbe03fcb608e0000186e1a12ce54b7663d37445c1ae91d405b882dec88e388b700000c07b518dc, 0xbb401ec1700c1623800006343b60b3952dd9b888112dc7abf8270dcd46238a8705dccc02ed5822dc04c03809d82988a211c48835ca54b65c32dcf3c7b90d9b8b8475a2431af80da96a138006bcc15838beeecdc515960b27, 0x2044b71e9522ce6842714745bb049c1241d4428a308e3440780381222f302586d0e1690c2700000c3a8851892484e31eafedc51089edf000e0488bcbd961b4385a43344000031051cd2dcc480000db60b39522a1c1773469, 0x38c916801e4000018850ea24870d211c500e048e4ed02b67f8f21c50005d0c695b9fe7f80000600e04b68243e16b86701c9000019210e63865509e9688e2714000dc1f26a25911c30f854d7800d8e3e6971a800001b766e2, 0x18d7c00953043a61ce280000d854adec200e04b619e4577be50da33a679ba9a500d8a86c000061b45516921d5c3858c3cb3ad7a068eabd22fba9198005c33a0b918bad68740000638c95e8066e57b5310d80000dacf371e4, 0xcd8f5cb8ebb7bf9fb48bc97958e119d3f0a624014b1470e5230c5fc67230c35c7c8ed089b789d84e714001503765ee5723300046041e0a43a000036152143a892138c7abfb716ec2a8368e2a1b3132de606fd5a46ea3c13d, 0x3fc4152c93d4170f63896838a00003007024edd70a4348a95d2cd6b57a964001c6da1530756db8e896400006d79b88a3a2d28d8549c04edd84089697d8acb071eafe38b0f49e8c6be183b056f3969becefe1630f4c10e919, 0xdc5bb31e8c6da52d0c3a61000018c416f2afb8b7663d9fe79d05d6a5a44146f2594bc31b694e530e9800043d8f0370dd4ba4bc000031882de55c6d1689fa9640000609db889694745a4e0920ea214518e29572de62359d6a, 0x1901d9e3eb06662d463d59190001298940ce323048c8000030739a64712cf64a99001b38ed60ba6061d47800dea4637bc3d26ca080063d4c0c3d3dece3b582e981874c0000031882de55f1ea599fbb6930c3d4bc4d93d800, 0x3772bc9700000d8f7766e22058549684e4c0a09479c5b4bb4a9843d5b85a361447c84414731453133836da62db81686fbe97cdbe43fab99192114c8c846c320006e2dd98f719c0625c481f98af191872e38a4c9dbf064000, 0xddc0311c1495771d14c800cac524a480088f10b611bb00001b1eeecdc440b0a92d09c9814128f38a3208e9872e3b50dd8c64c3b0a23e4220a39a988c80006ee23c42d846ec00006c7abfb7613620a39a3a92e376000a817b]
private def sub_c_0_5 : List Nat := [0xdc440896e3d190513699bb2ae5bcd68dec169792c8c80018d4d69ad000018e284edd9b888112dc7abfb0aa60504a3c645f0db49b0dd9365330f56e6c2312320000065044d8828e623f0f6b46c2df26273ecc08db230f3a36, 0x1b24e32600018d4d99b300001b5e1573105bcff60ac7abf993eecdc515a3c4739225da389ba490754f385a2f776b501fad23a14e6dc3989a2ddc6844a62535a367462bc1499f27842dae14b9b9ea892400000c714276ec, 0x95b2cf85af7001b6cf395b31311d7580000c55cb79883fc9209b1051cc51003812366ae36d9e7584b08002c29615c91b2c200075785aec9707fd302c20009814cab65d9a8740f0b570000031d50574ad5b0003748da36299, 0x2e45663a21b00001975a60c2aa6623c4231a36b61b01436b597be0c1b9bbb51c753aa0ae579f5ac153170af257c86c0000631bb0ddb9e4484aed0dc74d8c86c000064c0a6531250991858c39a85efb756951d571b9580800, 0xc7aa650d94488f108c69b01b507d7bac85ea69d80b0795e70d21473436000032d2bd93a015adb3eb689838003aab29764e81f2c040065b34e69c000064c1b0e644b6d47c2d70caf5ee000032eb02486c9b1051cc47ca4ab8, 0x191828e284edd9b888112dc7abf993ac25d686eed00701251130447884634d81a9d8707d224c896c373519085c31d63a1ba25caef50473603a14e6a253f53090d800cbd2a18080000db88969c509c321612ebc1583b76102, 0xd2e0a5c4b9f291a20bce18672dd461c768977ee110a36d0fa4cb85a32e0031eafedc57c3760c65d6a656118d5ee61e9821d1b50165705a60e00003447c84414731dfa623696100000c5108e5301b52d0d69b088e89400006, 0xceabaae75fdd65aa8bc96b28626aa1e0dbf912d9db616c76f5b8371b4387eacb1e1cc84180a10001af30ae3d5fdb8af86ec18d8388112d2fb15960cb4d99bcf0b187a608748ce6c7ae5c75dbdfcfda19e5233a7e14c13bab, 0x30f4c08cbd7d76f7c35d3f0a60a6fe1482900035e006191838e284edd9b888112d2fb15960e3d5fcc9d0d8c6be08970a807024c1cab96f3107f8cb8daa613f48ee6c7afaedefe7e792f2b4ad3f0a609dd590dd2e479c4b9f, 0xc04e1e9682a8df981bffc2a0340b9b134d11f211051ccae0e54c0374cd908000cbe728e500038a13b7112d64e323052102a86f8a443d1b9b1c7c8311900035e327c146f8aa60edd9b888112d2fb15960e3d18d2d112e15, 0x204138d792d5fc71464303026df9080c6be1b4f6961501a05cfc26151e61d2cac22b8a657b8c800001864013dc44b42763ddd8408d7b7e60671593c3d2a85a12ca10da91d636a3b3aa0340814434d11cae260dab32108000, 0xc1d8288ce6c7afaedefe7e628e7d291660d770776ab46d0a459cd0a7e57781a2b800001a34ef99ef1ac8fa1b00001b731502a836a1a530239854c3ed42dd44809807c4a45ce2a10001b95826f954f650e280000d8f7766e2, 0xd23a14e6977243aa1c287706aee129894b865f0bcb86ce61e5a189975f7708962167314614dde1545f00039013226400006d798f773150dd9b888112d2fb15960afe18d7c1084b4de7bef0b21bc4a58aed199c2a47369d30, 0x5adb41f58dfaa618186e4fbd2bdc00006bb58f7766e22046bd5c6e62a04b4be1dae007f76a4783325130a97c00001b7112d00e510be4788ea7f4be000d79bb3070657d782aed63d5fcc9f714562fa0fc07971d41ac99a128, 0x5593f9a300000d8548e144dc44b779c75df7bb31e8837d618327de961a8269034145ac0ca3a0c8f6d040065f4188300000661ec95a0800dcbb6183cb164a0016b2d2ad4908b7cb560e000032d2bb593b7663dc1404c04883, 0x2044b5a0a2d606040a3b468f760d06352000018a21464171eda080000dbb37110219176a5a199c2a472981ad2884b71e84e35e543736f3df686cb12b88eb85b2760cdf34f9694b55eed06c1b4602051905c7b5ee0010430c, 0x2a04b593dda2f8bdc7fc753fbb523c1992898557b80000d76b1eeecdc4408271af190ae37315025b2d379efbc2c6663aa1bc2a5888e5305ef3eb72b52c1404c41b047d6c1c3fb5c5ee00335d7d6b800003615238513766e2, 0xdddb74feed48f06608fe159ee61cccef9a5cd85b5a2d60651d0046c6d60032fa0040000372ed8dddb74fe8142a07571b4ad6d60032f48d6c20031a998330000030ff0791d4099ff65ad7400006c7bbb37110209c6bc642b8, 0x5700c4aa0da8ea7f63c51523e0c400006c7bbb37110209c6bc642b8dcc54096b275ef895aeb6b06286f7e957387beced01347ccb4f395b96e0c4006eedbbbbc18be2062000030c8c4b8f7766e2204138d7ab8dcc54096c75, 0xc2f6c65a0d75b34c9b600000caed564716d60000330f322d74000061bdb6b7cc6d5ee000036eedba548feed46ed6c70b6e52d54540830c4713f95daac8e2320000068eb1e0fe84e00001b716ecc7a4b48104e35e320a86e6, 0x75cf770670274edb5ee8009f7a0b62bdd000540b3981b053ed223ae000543730c8bb54546d35d020c31b5b702cfb60c0d829f6911bc00000cc31b5b6c5a54af51f0274edb5b80006d95a5b6ad941cdb0004fead3b15b6800, 0x71d7c830a470018f57f17d7b41df422531299cd23a8e0f39ead9247000e40600c00001c56dbf8bbe181f60007221c4388007cb66df2800c1859f813a7aa795ce3be500197ce39c700001b0bab59685d96e52c7c00018636b, 0x64e91f06167aa6e9ce3d2048e00003327c35b95f2eec8db3eab2e164348396b473a5898a62d53d8271df62477ecfe01c24700001b5e61a41d85b72b27dd98f4305dfe0767032bfa816228448447e23030e247cf9a542ebaa, 0x44bf86c4396f2322ed64e64fbb17bb78869b946d3dd590bd40819d262c3ca33e048ec3445b237cb3eab2e1641cfb0303f67f0194e3e0596cc90f29717e00035e5dfb38c39f600000d8337cd292ecb5a963e500001b72e1a, 0xa53c09642f5d8267498bfca4154ce3bfc001bb31eb0d116c8df8b017f8182eff030ca30205bfc000c9f763f67f0194e3dff86a301fe00000cc32431840019672d6352a66128e95300001818e1a2884048e150c7bb9b7104e, 0x42b4af72d1d2a6610083fcc1859e94ee74d9bee62999e06181fb0651077fdf800000c0c70d3f042a5108091c2a18f7736e209c0897f0d8872de4646fd3874af729538dbb6b7dcfa56b85e8eddac9cc9d879465b94b1315a3, 0xd8f57f6e21b10e6111572de620ff1768e72c0f3c2700001a01af795d2f56e6a34a068e5842200001b7e9c395f00c0000687bbdcd0bfc00001818e1a238404a263d5fdb8b76150dcc138110d8872de6ed64e190fc37e9c3, 0x2d096636c03df31c61880000cfc018e1a238404a263d5fdb886d3fc1b10e5bcea186204186436806bde574bd5b3b42993fc000018ab9a135abde5d4b45b26cc6bcb686c0000363d5fdb88a20da7f83621cea128d09e18800, 0x7fed1c2d17bbb4f9b5068539a7ea1ded4daad1c000944a72ca5e0628760000343d8846861d00000cff1f8031c3447080944c7abfb710d8872de750c3186e040a342784e000036a186d00d7bcbdd472eaa86d886e000036a1, 0xc9c911306c38932d8842e18df2bc972bb0b45c639be61008568ea48000018dd1d50567ccfad1d88c000031ba0272c9fe0093aa0af92c2700098361cc87f8000033f00638688e101288c9f7663d7f909c271ba874078b4431, 0x816cd348e8539a5dc3ba5312933b39879188d1f82e2598ac0062000bb570f27099892fc8400a90c16ada380000c0c70d11c2025131eafedc5bb1f8347026088a304e4910e975c4737436b6098d361b5213e0cd4711aed009, 0x68e0fd091d1df7705c6a1b2cc310006bcbb45f7766e28acb0407e88d65829938ffc7a5c750334d22734bb877d16ee929894b8694b39879686c4da3ddcaaece9a380001facb0560e2a0c9c7f954dd98f76a4b407e194b8ea0, 0x64e3fcaa61a238404a263d874543730c43b5bbf0599b3bbbed071986837698181033282186346b074818820cdcb461a0800c7bb98a80c4dddb75f152e1880000361a18866007eb224383b1eee62a0c9c7f9545fdbb371456, 0xdc5bb1241541fed04110d8872de4ed6efc1666ceeaaebb5bed076e6c9c6658170368f3eb0652e0c0fac41d8368c04187be54900000363d64e3fd576e62a876b7de83dca5a981810410c31a34feb06aed8820c9fed1c00006, 0x2fbbb3714565838f57f24818d7c369d30c1d828098221b4464a3225969bcf7da0ecd9aedef950dcc310cc6174379f829b140fce7eed25268659b275dcb8312548ab47e54283060ca7c310000060638688e1012898f57f327, 0x3424d91e01e8844180063dc2a0c3766e2c344086e1a810e61cd79672a43e7638312a1b9b8280701a03305a3c270abd2214aa241598653e9149a48340da525742c0c40000c70d1012383106e1a8062000036bc0638688e101, 0x2a8d1c000e6da05da5c3470006e91b46b4900000301200e04e2390a248726604b74aeb85219c9000018038132a46848bcc01cd11c8512439257400006dd9b8b0d10225a0c018e3d26c6bcd08c420c04c9c17488e31000006, 0x3106cd243477e0754159f6d43c96af9f5ac0bca379bc244d1c000064911ae3daf23fe79eeccb08dfc2c744b87e00000324864fb8b7663d214492eccb00b475785be68d6d1d21af2a994cc6babd5a42303fd7f4d54f9e0920, 0x7d25221e9541b4fce7e83932e0031eafedc5bb350aec18d7c29c197000018186e2c344b7761021880c409f0854e5d1a391f1cc414aee3d5fc31af814832f4c46d148000428925337e00000315d02401c09e0ac1c724ab96f, 0x2bbbb08134720a3988fbf02910f4aa01200f854ab96f36665cdd1174ae8db6a6818d53dcd770b84e081f4bf307265c0066bae709c00006dd9b8b0d12d1880c018813e10a9cba15d204d1c828e623e01d5b1970b45bcabe3d, 0x20a3988fbf02910f4aa0da32e626602d637445d1b336ddc7f76a51530f4ba138950f81f5b0e6c7afaedef87fcfda1948bc97958e29f90d77ce1ee74798669cca40007d2fcc1cc27000018626e2c344b418031027c2153974, 0x7d2fccc4893754e383f8730e896e424d415fc630e1450006277b84e51f09c000063863992143a8e25a1a380000d8f4d0b7e51e9eccb80000daf0626ecdc58688112dc2a0c01897d8acb071eafec1c04c03f0854e5d0aeb47, 0x5845512c945000018a40c4dc586896b2728a5507f9da87b0ea6f145000018dd148189bb37161a2044b70a830062c9f1e84e0a91d42e0e628a3680f1684b3bbb6e9fdda88da8acfd30f76806835df34b810708cf9a474abe6, 0x4c24600f16834d0cd692e19d112c00006a635a121433000018a40c4dd9b8b0d10225b85418031374514ba30301a6c4ae236da982c1e1178ebbe4632612305a2f656828a000a46ecdc58688112dc2a0c31eafe28a31af8261, 0xe101698180d7ccfa55b0a2064fce420af4f600003327c7a369bf43a2a459cd08e68db2f47fc67000018a40c4dd9b8b0d10225b854180312e8c0c06817363b5305c4b8ea755e746d2ce8edbf45100001b1eafedc5bb0635f0, 0x1a9ec00148dd9b8b0d10225b8541863d5fc51628a7b18d7c130ac22a8964a280000c514a40c4dc586896a7bdb45a21ec3a34239a5ea7b000018a2c51290313766e2c3440896e150600c71ec6751fa393dc4720a39a604af, 0x28e6c4a2ed423f1d61d1ba3ab0c53d80000db8b0d12d0600c53df0845a51f211454f60037161a25a310a43470618577610232e9ee601ba4f600003030c2bb8b0d12ddd84086214832f8f61384e0a83988f9689805159b10a, 0xdf20dd691759935442ee3a28a0031ee15291bb37161a2040c0cbed230e5162593d02e514000060618577161a25bbb0810c429065d93a7b2a83fced43a3be65c00006290313766e2c3440896e150600c71ea7b2e88b58180d, 0x32e0000315031047c271541ff82ced6efdfe6650dddac4a520006bc00dbb37161a2058541817d8acb071eafe64e520cb8c6be1b493091823a61c4395403c5a1ebebb7bfb533e3c9d2a14c1390d23c51772b1b8993e659409, 0x1880031e945dcc540626ecdc58688112d0609ef6a16e2dc000033270618577161a25bbb0810c428b8f7732b8290238a803130e666ed625079bd8cb9da8eb1ab776dd3faabe974f7607be5b0a0060b4613d80000dbef7921b, 0x3f5960acd223c3bb920d664929314324000036e5d8fbb31eb5c0fefc82d5a65c290ebe2452dc000031fdda87fcd6eb928a00003030063b8b7663dc3585496902188514a86e62dc04c03aa7c4b1a7776ddda8f88c3d2e, 0x2dc0000303006204cba0c428c5137102235b11ccc5da33393804e3ddcc54080945516a9c8e6169f4c1372ec7db1c2305327dd9ae4f396e5a5c465b85ad46fc8307035711e0aa0ff2f94c0c96b04a624c4a6852ee18a6396e, 0x28c0c4ba145516a9f8411c5fdbb37e9573868565bcfa5adb6363ee52e0138635f09ca840be00000c0c06214420204f7102228c0c4ba145516a9c8e63d5fdbb30b1ad9f511f63ee52a1b98cc16edfa70cb804e18d7c37da10, 0x20204f7102228c0c4ba14554f8f4be705c4a6be3497c000018b703018851080813dc4088a30312e851545aa7e1047004a442f91ecf3a1a9f54336c6e56089164b243d46b869997c00001b1eee62dc0c06214420204f71022, 0x1261d9e3babd2fa25756af2fb8f62b3a10f8becbcaee0ab70dc22946ceef1e060d4e40b5c182d00001b51ed099084000006060310a2101027b88111460625d0a2e3d5fdbb0be4473426bd760c6be0894be00000c0c062144, 0xd0c7c9dd6df780f34c7afadccbf525ddcb85a42e0c566ce9c589ab45aa5e7473af0329ef63be61011256a339bbd4901a0aad9677a4d53018c0b40068e12894c13c4c95b012a90624f60032b151032064005dac159f348bca, 0x76a9c73d3131f89ecb5c0595c194c7800c437056addac9c01f076d8d8ef98404495a8ce692616d9677a986d41f91d47e000bb593803822c1583816bda7af9e3420274a624c4a07d5263b4e72f0122f09c6b8873ce65c4e7a, 0x4e52b95b6d8d8ef98404495a8cee92dae3bc0a00034456cad8006911261e9e03895299f9c651fb9ba3a264f98080d95b000c1db9b485da0f9829b3dc35f6d0d78076bb9a1049894c42a4c769ced227e848dc171ba65c43d7, 0x7938e049bd2d3b9943b3c7ce5a5d7dbcb7bce6f37dc35299917eb674e5835c598f00176b27007c1583b7307cd2063f06a52b84da17d5c176af4b3e6917947e44987678fa5f44b145d4481ed87a780e254a3e4cfce20146e9, 0x12770cfd07cdcc9ec7e02d000e9339e6911fa703b3953720a8005da04582b0702d055b983e028d21158c7bda7aeed43be84126251e6aface673848ddcb859e9b3b134e370cfd1201f92b93d96905000011dda0f982b07691, 0xd12beee1b67c1ada2e0ea0d5e63dedea60f40a8005da0f9b9b0560e7b4f5c3b82a7719e3420274a624c4a386ce6a4d780917859eb43699712a6925a343e4bea2b3c0bb97097eb676269c6e0ab405a55202cae0ca0a8005da, 0xdc4088be15088e684d796f2af908dd16e28b8388e2fe64fbb22b22518c1961d1541b51c6235da0126cd08549050080bdea0d2273745e84129af978293784e36e782a00049c110280540a0005dac158381567cd22f2449876, 0x88d768049b34200b43d304acbb9cbdea039a7eb425c34e6d9f0682a00001aed6e2044543211bac7abf993eeca67530140202f6fa75068539a7e9298949881d43d00000cb4970ce805a0000363d060310808310265d0a3144, 0xd40f9b429cd3f50ec7e0003745436d16897a24400006374540ab96f35bb5305a598e30d9578100f4000030c4238404a20300638f57f327dc5bb30760a026088a370854e5d1459452dc5f0a81ba88e684d782abe03fe1d0da, 0x55b4c809440600c71e9af0f42447e1452a8369ff8fc00001b1e830188404d79ba2a00ab6994464f0f65ec391ffa85842f728a000030c42020c01560bda98f4d79ba2a1b4ca22fe64fbb236ed5df32ca38ad26104b82d439, 0xd8f4180311885108082ada64707e6a33501e8e1a421bc6e8a8152db007aa8442873a0e1101028ac303d0004efb42a9945000018dd1501880ab6991c2020c1938fc2a459f6c1a103c2465e8ffe3db56970fc00001aed0c4, 0x3325b8000062024707e6d32884b0b4c3a09c663059690005500f04e35e5a4000dc3503f0000061880ab69944c7a540dd07a25875415e83c290ea1887a000018dd1501880ab699441f9a8ce1a421bc1ea5d1542d11c43d000, 0x2383f3698315fcc9f716ec2a83ff059dadde66ceee166045b86c43925aab8ccf032f960c41beb0c15e258e0c2dc00157b460205f0000062a8c9c7f82a3b5bec6210106182f0b1dd3378f43d169bb44707e6d3288d061d352, 0x1b46b70b8fc31e6a36ead22f8bde6e0103866137352bdca6a000006db55e306167df32b6970dedcdb977e9c3a566a0000061b57687e6fbde72b8be6e66f004372bdd31e00157aa78da5f00063d0603101507a2d376b27101, 0x8de59cc780000c3f0eeee68694497bee5dfa70e959dd0003f218c373ba000030fc350fff6d2af2d10d0086e686e6a00000635b85f0b0fc1b46a0dcee61905f00830c5b2db69924535000350c03844041b5b0c6da6e400006, 0x55b4c3d0fc2d25b8270d88726a36a17c020774c7eda44a8d01500000c620b79579fb1c48c2340003f112ee6d4300d7ba250000187e0c82f8bdc086fd38661295ee544a0007e6d42f8041860da48863d6cd321ae3a122cc5, 0xdca63c001543754a8ea9503c75140a968c183701202a8720c003809a920c53107a1885a660322d826c1dbc522dc000031882d2000ac94a188000037220f400003644062000030130600000363d5fdb88180311885108091c, 0xc89a954f70c00013eb06a4001914bc68200358322000ad8fd2ee000adb42ab800024f582b6000a52c6a9a000f684a6695280035e0594f600003242496000030e644a000031dd3ba00372ea3a9277400006dd06a000006, 0x7c8000036fd7bc003776dd73ce91ee800a5bb60c7cb1a2a551d200000c7f5cf0003754a8eadda2a0550b76d8d8e63cd41dda92054b42254970e53d8303fc5d9f330480ea695c2ee682e185396e000e30538a70002535838c, 0x1b9b1e96c51000044aa16e8a25b8004373754a8eabde876f9298c4631f130488078961ea8ec510000190ac4b001516a498f88c00003157876001eed1231f455ef43186e001f2427a62550c7d12862000036fb84e000031c3, 0x126aa2954db12ea4e80000d0d24d00000d09a1300000cb48b70002a06ea951d5bb5938089542ddbbb6e95268911a289a802a5a246c394f601cbdbe6928ecc4053e892b1408800d78ecdd980000c9de4a000d79bae46800, 0x1a75ceb000b9140ab5516c779156a9d6000030df1be0008091ca61390004319731ec9c124437460b498fa245525a82497934a6b80046d515e0ed89a40000325f97800112caba632e40000623f2ac0016493a8daf8ca8, 0x3ce56e7218f9e53d50dd1186200003510a220009b1385394400016931f2de89024978552694f20010c68ad312a809125c269a401d074949c93ca8846ed8e3e696ce400059d53cc51be61aa851000185d45cb41bf3aea84f2, 0x1cc47cfec0c9ef46423556000019d96c726d1e0fecf5a260d2a780032fb30cb800cf0536a5000ddcc02a300000c4da9ec75a86000031dad9c77e9e800d9c76a5ad3b00063d8220ba313c8000117ba0c218cd70010c66bedb, 0x4ef7f5a6b2669a21d9094cd39cccb9dade31aaa783baaf45ab0800a95af013bdfd69ac99a0944a79a739879dbe24f48e88774ec8428671060ec0200563155c00006a8ceca0454f09d1d6ab11f3fa5be7bd4f00001827475, 0xac2f1ded3c9ad39b1e667eacf8e2a7d4f0011a8b4181ac2f69e567c78e0f1bfbadacee233d54fad20035e54a00cf6b48bb90eceaf4bbc78d45a01e546303021f99ced10f1b3abb413735a3aa0fd8e0da7ad6700152b5e03c, 0x99e8a2dedc99268bd98ab29f0ac80012110ac5e00d69000fce355460785a2a787d04006aed6e6ace1508354f00001a5d43d26d108ab96f49159c003f3a9ea4739e6ccd2251e3bda6ff9f1e53ad71159ea78003031a8b403c, 0xafa0000361537454350e83901b1d1fe14bb403179b0cd91482bc80000c6e8a81051cd2beba80000c6e8a86a1d0646187aa03eb4a751a62dab53048988ae60032f9f43e8000036b2cf91aa3aec726d3d63c510df255ce1a2d, 0x7b5ac126053756a94890667b28cd260002ae460b7c7126c414d0988deb1b55314401ac3d53cffad479ebf80000c0318600dae7856ed1f437454350b08d07bd48c5752c308abe913d8fb22901130006e8a86a1af3200ca614, 0x2a1b695646f77a59e5d3bd00001b5e1ba2a1a8741ef52318570d5da01a7d2b98202275fd32580afa4b489800dc4054776a737454095b9a74b98133e0adb5015266784a624c4a3a6225a14fd3d897e8cc33d800006e83b3c7, 0xc6e8a86eedba54b779fd3ff2e91c6da4d8ef6a618823f301b5974a015f4000061cc90a38bbd0000188982b47f5cdde913000018dd150d42c2341ef52300340be8d3ec4c1dec6ddaa59f7ccad8e2b487311fe3eef4001ba, 0x3e60000330fdea6e8a81a13115ff674bad4698aa658d00001987ef53745436d583122684c44baa9898ac300000cab36d30cdea6e8a86a31cc90a5d1a32cfb62c1cfb5ac566ecd83001b60b3952559b41864fba5fb16c1800, 0xe44608c1000e405d8bb000e445e8bd00197a4e1b900001a1ce3d5fdb886c0fc1b446015616c2e6b6401b92a1b98640c80004618659cc2d85db6c70559670000fc23136a26ed4488612eb9676d71bece00000c7cd1fc80, 0x5520193eec7ecfe0329c7c0b56d921e52e222c0002a1f9134b3d65dc44c64dcb4da91b760c39c7abf86c327dd954d239c7088181fb3f807030400006055134b3c9b343bb327efc37219605bee17a2ec223f11823030e044, 0x1cc47e95ee6d432bd531a108800003439c7abfb710d81f83688c5dac9c0ab7659c590bd40813161e3226d44dda859cd0ec19005f236c2242bb6b7337833b2d1f02dcacb4b0752622ec3058688b0c0fb0220440018f59188b, 0x9f6304005da2a1b99ae810618ab1d70c100001b1e8da2300a87e044117bbb6e9523fbb52d8d2e6fd85a386e52a1b980a010618db55604400001a3aaa62a06e8d096c68f2f44580000c3f31e8da2300a97f6e21b10e422105, 0x372041862473720036a2446d73ed2380000c687608c89692f56e2509606e4000064d832260242190001360de98070c6400000c110c36d405536b9163d1b44617f6e22aa22cb39a11b10e636eda1832f473422020c31222ac, 0x5838f57f327d227343be84d699cc76a4ad1012a45877001bb31ed4c96ec7846c0e7eb03cf40c52e38458f8c5000e40628c500196cd21a400197a51b780000186e0f9964684b393605536b1e8da230bfb710d887385373403, 0xbaccbc4680000c70f1e906dcc543766145941dd87a6ca981dc00006bb593b279c3dfa684beeecdc515960b27c7a8b581939348314e53f511a1cc5156a0810903b89376cf1ded28d666892eb54d6861dc006bc2fbbb371456, 0x26c368b09c3dfb768beeecdc515960b27618910a53ae576ab122c8aa14b6484643968fcc41ba36f01dc1ae9144824ddb25b11a31536303baca34f4800cf8c9f4ab8e754f27716eca67578f48747ea42c9c22d18a00187b03, 0x20cb20ceaf52ce540154dada9b9a7a9c3dfac9f716ec06a9633e691793a565b6a0754e38849e55941c6d33fb7e2b703a4b4db49b28555e56a0b1123f32ea20d2500000c3707ccb22ce6e48315005536b6a63ddcd3d4d0918, 0xdcdbf4e1a153d2b217a81061e4e125614a981696526ce11b6df9d41968fd44186438e3a432d6a8e8ad6380387f621e8d5ffcd830c1ddfe088000030c1089c88c30dc1f32c8d091826d8f46d1b92c2854f4810271b0587dda, 0xdc4089214396103986f4badb12bb41eec8ad768220c1a52bbc10027756437459b978e199529e9001bd46f4053720036e8f920277a400c100001b1e8da2300a97f327dc5bb0be844e44618608dc1f24da591a1372418b0950, 0x2a10e750ee2045a0c151e9d97b293bc808e03707c89195a684f480000c0ab71022873a0cdd150d427cf1e8da0887a5409de4952bd52d7f3d2000036da12268662c4d1b8a9400006c2e6b63809149400003150c7a368dd6a3, 0x4fa215c74bb983c9df70a05040035e3b8d2224ddc94d47e000031ba2a18f7713270550e46d022d07a84f4e1ac2b5e70b1c13e858eed6a047fa14e6a1e54c94c4a1678dbb6a574ce0cf02e028953d20032fa1e43c000031ba, 0x386399214ba1bca08006bc00c460899d501a032c358d2a0a08f4eb147e5edec050618c3f0adda3e9bd70d1ba97bb393617c901b5636d4c9804b77c91fdca56c7712b74b1c7479cccc03dd10ddca014819cb1c30f8622f496, 0xb1aa08b3ed8d831b6f31dad9c820efcbda41bdd212503d3ac51f97b7b0bbe4192d1e63b895b1f30e9e705a82001af0281ba2a0e965208580a4df3c25374c4498f80076eb056b2ef0004207452f582000036f5374541416a3, 0xafb61ac6a8226dbdcf4eb147e5ef64615bb47d363d20c34140440dc1f2158dd4bdd9c9a5360c8a5f530ba15bd82b858e50057762042bf925a3cc774e530ecbc00006d7844cea80c61803587e15bb47d37a918c346e8a8586, 0x74ac83303b5499a4449a4c0004cd9c97f732e224484a7d80035e23f2f6f60eae34bb8e707bbe0001af0f4eb147e5edec0503aa6e8a831fb104b442bfb80a161dc000d47b4297bae00001b5e113230540ea80ddea03187b0c, 0xc2b768fa6f5231868a857db0ca0ac68dcd8e3e49b6c858215a906f73d3ac42808865e70d213ae77a379709782cf3eddc24c25a3cc95d3e4f27d0006bcc35ac5f0339c301404423fc2a756ed1f4374541fd85880afb07712b, 0xdea44cfa28265e4d87343d2a459cd089197b1b767113000018dd150875108830dc2ae5be5d0de65e0035e1e9329ac42823f7c0454bdafc2fee95ec6a87649333c24f5040035e3a67b24492600000daf0899d5018c3006b0f, 0x269a0eb9ef523185350b08d47b576d264122684c415554c51071901258dc0081f400001809aa03ea4d294b7b26800294934268000031ba2a044c09807024754159f6d42a80fad29c18ded796629f64888980000c6e8a8118, 0x2a4990000063aa0acf99f4000018899ba2a0c2350e142684637ad73d067d0f98106187da402a6c2db2cef167db068523d753e6000031441c64048e2f786d2ea5eed828a7d800006dea460899f3d1a4b0f980000c540dd113, 0x1af1ec3ca266f69ce678498ee0000063745407311fa989b1314ba97a685bd800d788b4eadda3d3ac51fbe02f7886ea3816e1758fd0930ec53429bd91f053400303c64e01b800000dbd48c1132a0cbc9b1446fc6869e88b, 0x2a06e8d09f3230990a6b0f6f7b04644bd48470f6c1672a47a7588503ab76889aafb076527fac85eaa74171e74347de02d80ad54327d8850744c56942252e206ff91c110fee120007d8a06110004efa8e973ec00197cfb9f7, 0x9248c7a3ef26615c42c050ae000036bc4847a758a3f2f6f60ea8f42634bc95b1f5063d000006d78d012130eb104cc918f42572e141923001af1f7bf111128099b9971122c2693300196cb9973001975a0340001af0036f5, 0x9fec0945c951f24e29f2815c815d863ae410b070ec0580e216c40f49174a164a86a6a15c003997101347a00000c44ca6a775172547cd3e5c8a05074fa30c4e1281e9d628fdf017f2f6140eadda374541642f53eed0286173, 0x250ca5c4dbd6d380d63ae797f809ed2131e8000031c355ea2ddecfa3b48387a00000daf0f99184c85377a95037468587b7bd823225ea502269dd211c3bcdb60b39523d3ac51fbe02fe5eddc3880a19eb54c2477a76905a0e, 0x1e87a758a3f7c05fcbdbb8710a4710de6cfd7e0eaddac9c14202885df98bd2840748470f3d6a9398e35ccbd877a76905a0e8e6c0a7d52121585ccdb39588a062d6df77d62041a86bff9572a650bc62c279979370ec578bd1, 0x2307a758be047e5fcbdbb8710a442867ad579fafc399dea53587b7bc42756ed64e374540d0ec1bcc3202bc0510bbf3178f407699ef1ddeca0ce72a2f4caa15c00006d7844c8c6f54c8534a9167db0684dd150d823225ef22, 0x2465d0adec43604cf676da37093f65a7724600071eca8e09dc003fc590bd4fb9318e85cd234c849e003776d5370000031ba2a12ea5eea3266000031ba2a1798644ba2460035e3d81dce975424ccf093c7a000d78018f9a64, 0x24653400006d7808a1cb9ad625ec91933001af2a53a57b0930918002309902ba821e8000031f33ab768899ba2a04637aa643d253758b0f0a08fdf017b2fededdc3997119eb558571e848cab96f310378bb4baa99a8c2b800, 0xbb47cc1588f00152b5e6b147e140773a574da3c9197b3e60741058049e449e93aa11ef1f3febed64a088c6833700740060eb82c5d41000a947cc0ea537a7ac17d87e371a0cc924f000018111150ae15c006bcdc4e6b5897b, 0xbb4540b8a3f23221758e3d0b2369f385900023d3260e1b854127eb10a04661e95402a6e12780011e9930560e1b86e8a863ddd8bf86d08387ab60635f00b52b92780000c23f711e90444604780000dac42823f0ae48c0e97b, 0x266535278592f6b13763d002a0e88ccba7ce8f49bd8a128b100054ad78018a68f4267838fa5da2a05ef763d07b3ac48c8857b0bc4fe0da87af9c9b02e88523cb7ac40007d0867120ed999411fc3f80035e14d1e84cf071f4]
private def sub_c_0_6 : List Nat := [0x5a576b2701389258d739884be4b97380000cb59692d8ad542945ae7001be553ad65a55a96c000d79528fa5da5887cc1001acd8f5f406bb7a0f7f3f686cf8f24fce95d624371c3e3dc460d27ac9001af0fa1ba2a03d30760a, 0x6107d2bf8deaeac7c0000695ab4809ad64be622b51fee1157d7380000c04d694af01097cff25f001af0031f4bb47cc101ba2a1a8584113dc43b9cd12bb01ac40e8da74a48e5d4ad57f9807fad29c6b9ebf8deaeaafc00006, 0x9909800e800d78018fa5da5887cc102bf61044cdd15011e15e56cbab00b4a71b1f4be04c049ad366490c6d5f4b9c236dcc84c023c000063e86e8a830857e93e56ad29c6b9f7acbadb4c7d5f80063fb398f80000c6e8a86a1, 0x3e60816481d1b5a2b1ef151dcefc866b176af4927eb0cf87e4c181d000019621f33e86e847a6403b8f7766e25fc0a00e80000c7d2ed2c43e60815f9133745413260e0260244292431af9c8c81d95b57c0425ce11b6cd69b3, 0xd22f2b1a1f9126ed9cee212fef1f582fbd2ee203f67e884e242beb2b00a0b41c7177b38e034c10de5fc006bca95ac51ff1524e651e93d94c8bc4fe113001af2a50dadea06b1ef1524fac5e93d947ebc4fe08f0007d2ed2c4, 0x2fef49d533378ee55e9bb6d69afb429fad64a088c264d0615ec047177b38e034c20e015c006bca95ac4f99f42fef69ce253d69af8896b274ca088aa642fe002a56bc00c7cc89e8fd628fcfa5da040074d0d7561023cdd150, 0x26c3981713797b23049a3dd2807400006d795284781d3427d2ed1503e75d42b81ad76f7f588535f61f8f4c420ae000031f33e86e82be3ddd9b897f1150509902b800a95af0031f4bb47cc1001d3435d5841ba2a1ac489e8f, 0x40d1e2da93663216402e3d10623c0001d079bd48c3190afbbc2cb000b20033e6ef4265e1f94c60c2164004758d5bcc1d03b0cc0142b800d78018a81ba3e97680e96734223c2b8f429a1670760a2665ef763d010a466213e7, 0xd1ab3d6a9d5623f4225312955f6f079869b7f6d0f411e0030560ed08a4d39e99c1a9c47a000d795280367ad56a4754e7ec431a8c0d460ecf1ded6b0d3a735d5e7c79219ae703b773a5de583c713b7a636b28695a5591fd, 0x11e06b363d7d76f41efafecfdac74306504e435d5e382fbb8a2b3bec1c0f81daea49db781e3c01aa20c0180563223c006bca958863508fce79a44a07678ef69bfbabcf9a45e53add2eee5c41ced10f1b3abb48f40f447800, 0x183b05065075bb0c1800d7952a3508f21a6073d113d69586abe88c1d4585b97f001af2a5076757a5ded3cacfd9e9c4e9dd100ee3c913001af2a501acd8f5f5dbdf6679f9e56b1a7f8e0beb870771e486800d795280346a, 0x15283b3abd2ef69e51130359b35deb17425f4af03b8f244c0054ad78f6b48bb90eceaf4bbcacf9ac1e38856fe44e68b8839da21e36757687a42ae39226003890833d27a400027757a5de4eb2cdef01c4a9307af2f8e9e9, 0xc2d85d1c1498e51c15617f00001b7e9573867f77f53b2b150e21625e0a0f2a799711e434006bca9401a3508f21a5ff39e691281d9e3bda6feeaf3e691794eb74b866772e20e768878d9d5da1b607b1e92e9830783548988f, 0x9c1f000006c7a3688c02a2a092952c6726d1091a1f400001b5e54abb4c9f716ec026c0d16835cf9a474ab8e126ee5db25b11b75946b80a67754859e80e6261fa9f300001809c78a2a4db7ac750a9bbb6e952c4b13406810, 0x11859cfd00000d8f441918182779408da054bfb716ec5c898936708db75a8b7ab5df32d65ec700cbb9a95d1858a7f6ffc80333b1e7d05610eb217a99d5940e1f7c0d1d2204000810715981c00000dbb31e85a0f94af0a11f, 0x394c31fa873163bf1318a408185cc3470072ab38984000001986118088304ef281c7a368154da5827e96cec53f9b6934c70aa6ad759975081024a916790052a7dba326cdac3b84000001a62cb53427f00052f4d271922cc5, 0x4d9c236dcb57ea196ff99998a59e7d2b50eec05bc0c0070fbe068e9070000031fddca88991d200ee0008c63d5fcc9f713f3080c3c4122d6063ace53f50800031e9187e620c221debb5938152fe64fb8b7608145ac0c080eb, 0x3bca071e8da2300a8c411fdcbc88274781b8611640100eeb925b9b0d833176d4706f0ad42000000c110ef1f423030540e3d1b5768152fedc5bb1f98401066208fee5e4510827478dcc370fe984a52b217a81058a675650ea, 0x900150a96e61634af0b9ad332b16385ffdb44825a83800113471901da982e3a8b100001b1e918bb4a043e3f310636b716ec09d1e363957885b9a95d4c58ac3c4122d606040c718496ec7885dff7ea214f417110200003044, 0x265fcfeefd2ae70e3aefe1b9b1c7c936a2510b1280d020855866c85827cc1c2778c4ab02000000d8f46d118071a8ce18e64851e0b08de2a06865d038000018221de5038f46d118bb40ab716ec3e81f1f983810610040936, 0x80000031fd027bf8ab9c3dfa5629dc75d8e0340830c3081039104000001910a150267f77f157387bf4ac4751b83e5608408d460440840000ab36d657e04204000062ae04cfeefe387bf4ac5438845931e8400800000302a, 0xde3b37776dda5a23c0000608004c8c6f58f04da3a8542a442f1283ca9e65c4788f000018099180811e09b4752a5b777711fdea03408144162c30a4a382ff85840c6a216000030133fbbf4ab9c3dfc5629dc75d8e43689040, 0x84cf065402a87335e7910d01a041077022aa821564839fc488b880000c04c47eefd9c5502023c43642f12a369a5a8ea4cbd310434000060268f3779dad9c55006810da68389da0890642c0000608004c47d1523fb963c512, 0x3f862c62534608854001f47bd2e0c695ba314d0fd1fc00001b371fa000019709f400063cb8824a63b1cee8117bb8308bc372a909e7900d04c838bfc6e3367cc000065025fc0018fd8fb6008c372a909deeba42dd69298c33, 0x872888004317bc5b90aba44c435cb91720007d0b71fc2e4564c5d346094b4de17200079c851f342a000035ec3e60000300e01c00008c372a909deeec731e5c7060243ba45e989f3060025820d7a30854f39710007d306262, 0x9634c76b16848470e7ea4e0000186a8d50008db8318132e928001710230dcaa3dd060888b72d69af390b4cb50492f2a2f06444000b881186e5529682484288b12a3697b524b4a220005c408d2d843688183dd01c026f8972, 0xa6202d3200000c02c058004445c408c372a89286ad2aa8b8947a8dc87443527a4a0004609eef1d9a8f127a644e309d059f38f689655d3149e000037004e2000036fe4c8003776dd3fe938f9a4f0000192724e0014b76c6e5, 0x7b425334b9c0000192825000092d0707a928c7dbd80000cc7d8f800aa1b386f51d3fac7c00294792c04002c957eead738000ec25334ac9000afde3ac400025334abf000a941aab2001a4449eb054a0011b5f14e200306024, 0x8168387096715b1ba06bd11880405680000cf45e8800e44c7545b077a20014a06b77c0007c9544c92e61396996adec06a0b5ac9423dbb8248ee0002b2762bfb0d61501895947a0876e78241bb8000e72a56bc772ec400691, 0x1af338bb80000461b95484f2e5252647483e5ee8ad4362b40001186e55213cb9494991d20f97ba5c407016bb593911271221234152fe564b1173b017716913dbf20c01877e64faa2efaeea5551f5416298710f86af5cc5, 0x84376807271221234153e041c5fe3719b01c0017f61ac2a95962a8f7c0000031056f6001111710230dcaa4277bb2e52500e02c990569bd5fc361dc3d19eaf5e7b96996adec06a0b54f4185680000dbe5eb80046c8deed3d1, 0x38ed6b12c88fe4e83fddc5c49182244400003022044000123002c89c6a49699352f4aa17100076807eb2bb4441593b10220ff55c8d7a22b4002c966a0440001101c038003dd86e550b8a2215a5b9bdd2d8a36892560c, 0x568a7ea2b5e851b6363be389ca7c003527acd7800673c18370eea9f7c0ff5af3e3bbca7c0038c154f8c003526bcd780054a6a5669f000000ca7d4f800645a11ee8007182644c80054a0841080056c5dd9a80091aee06324a, 0x53e000481900a63690e91b82624000294cf8888005da01c550ed60ec140c007807d642b51117d91aee22b24a07e194113b347eec59a1287439cd9a821cd494ae1899686f9eee166716a7c4c80053f8c14f8007bb9cc7689a, 0xa90f69e9522cf83a3488505cf9df880003a5537a815c1d1a84282e7e6f580054ad7976b58918c1c2148c8ee256e99d2923cc0368a785a53f0147a0e00ed70da1ddcc4370541275d646d9af000a957681ae91126ed92d890, 0x2f24637ad69df8fc42cc90b6a0e81da056b178df94690661640003ccf8fadf9c0110076b77a1360131ac20617e2000035da03ad79eb3f12ae5bcd0c3d1b83e49b4788d65e01760e7ce215af0007ad109f8bf10000189b01d, 0xcf809dd5eb0d627b01e1dadf71adfa24208b2d70286f0d733ddf80000daf2a5164bb593b58a3f03a55cb79a13111ae7b936dcc0834571524eefc863b57a4f643b6b0cf8f2978853d2e60389112cc6ea4db1215fae5b30a82, 0xae000033e1cf809dd5eb0d627b01e3f13b484f7dc6b7e890a5accf0de9080000604eeaf583f38d45841d03bdfe014333f100001b58eb704eeaf4beb00788fededb5802d2d02d4377f1a8b083a077bfc0186677e000033e1, 0x1813babd2ef873e01d2c80f37a9180afacb379b67126037a181a8690b661da7e71aa3d03d0ae0000303c09d1a4ed6f9df71ad2100000c09dd5e97d600741e6f5231ac490b34ccd5a75be65df8efd8ca4226d4f5f9857, 0xce6ed4c09973b4fce350850ce20c1d80400ac602b800d795280eb5e2c80f37a9180b376b276b104ef84f66b06feeaf3e3ca75a15f10ddc5a0efcc09973b4fce350850cc7a490b34ccdadf32e880771e42b800dccbf7893bf, 0xd65835293d9668b7f6fbf1001af013bab0a78388c91b74a9487ebfd001af2a560e10b82b5881d0ecf4ddb10cd22ed589a522eefcc8c8fe74cfc40054a6bc5935881d231bd41e0575e01d9cabd376dadf5a10ccd3a47596e6, 0xa609df09ec6feeaf3e69775aff48c87e1dcd0c6d6e6bb8607109975057075927536c7b0003f1c1c216ed6b147e075eb3f301e6fd096b2b82bf4c09977fa0035e54ac1c217056b147e075f88277c3ac1febf301e6483583f, 0x24776b0760a232f58cb8f18d48f756bc44eb7e2e089b7240037660ac1c6fac53c4724250dfbbccc83c75339b1e20017f3a8218dfcf60006bc5900e8577e27b03b3952196297f0dadcc3d0c09970ae001f8e0e2c976b5881d, 0x8f20edb4db7b7eea0273eb1cc286063a80000186e136810fb850ba8001af0036b147e7323503c0fa60756eab0a37e0e8b3404626e3d03d9acc02a1a4241f0237c03672a0000e87d302e4b7a83c32ee48006bc03a1f4c0eb1, 0x1de002a56bc8d40f1eceb17b0bc43e981246ea1e05f841e26d07800d7801a3503c303ac491a3f1df7e0e88232420f66b300a8690907c08df00d907800d79528035dad624859a128d6f995c4a91d11771a1898d61a104a0ed, 0x231bd4ed19e33c0035e54a00c5923503c7b3ac5ec2f10fa60491dda47ee55078ef7804859a128d6f995c4a91d11770cf343130e3b586894b5a104a0ed8f20eeab0dcd8e4da045482c22aa899fd33c0035e0efbf07444dc7a, 0xbb4d78b20590ae1683e92333d83b0501300e0248cbd648403d095c1c43771a1898b87ac0bb8930ae0000318141e13a3a91f288527776dd3fb1351c4f7c2d85d5dc72484000036c726d440b0cf53fa83c001ec2c8e482c81d, 0x1cc47cfe9ff8193dd9684556171d078001df86b0a89533302df68e433c000037053303bcfe9ff83ecb62697426c4e35c8ef000019804c51c713763d109ea3bc006b124782b0723f1e31a91eead4ea3bc2c80000dac51f81d, 0xafac51f81d0b47b02cc4226c39a1e8542a459cdf91797a16400006d79528f66b1246f643ee0e10a04f0523f03a5938285932e3bccf61ac2a83c07a12d657ed9a375bf5861ba5fd2eeb7ddb6df052164000068d483c27475, 0x3a04cab96f3426202cbe787a1683e8dc26c7b27bbc18f06fc0980000c620b79572c85fa7b85900001b070850278282beb147e0742cbe77e65938297e01e84b59121669aacdf1971de0ff0d5fb246cec944010260000360e, 0x242cd33331741ee5b30eaecca16f35291880809035b89310081a2420008db12cad41e0000304e23f1d4fed153ff461878148d53df7cf0d2ee06b1e81302a678006bcc1420c6d3f30b5bb1e80132ee0000360e10a15f58a3f, 0x8ea7f68a952dbbbb8731053ff46187e0ec14679210da2ee15295a0f2c97681ab27d2224ddb25b62970c1a800d7952a3a952dbbbb80d63de2a49c42eb1218591e93d93d8fcdda876d601534baf105d9f1e505302bc4aed112, 0x7ea559692e8968e49450f4af80000628a514001742152dd2d0003f454b776dd4707fcfa1fc48a90a802a73f8000032be484000fa16e3f862e9a52f6087f00008f06bb1c9b5128f0e78cf00000c4d89b00000d5282711f, 0x133268882fe564889d89cc600361dc3977a39804c80011e67927a4a0137c5cf2dfa2ac00003e23fee78a96ddddc5a6559fa8f6b049c10a2483a8fe2df65bb0d1b00797851a5bc52360b7c000ea9565a55f25a2c892e35adf, 0x71828450800645341d400064531dca80054ae29c500031e5a4ed60e2a8b11113013b983667d5116f022060a07240014a1dc3b80035e3d871c0001808f3b4c0000099c4a8d9800990012764d0242a95265e969600000075da, 0x1dbb7b06c7c16e32a063bc000e30650ca000c89a955a76c0000316f2de002a56bcd10ea000706956e49f224b490e4800169495ac51f83f71c76807eb20a0cd332e0ac1c551c938a570cd5ca8fd7518345bc08818285c9000, 0x724000b7a4ad628fc1fb8e0a07b0ed00fd64cd332921d6eea307154778f10ee1d2c1bb785bc7c818118ee000528b255f9d23a40014a3ca788001256b147e0fc91b8e0a07b0ed00fd64cd332ba8c15838aa38a7bacd5db0fd, 0xd8e71634bca000018e29c50009411f44646d7c5de000132038c08d5e0d519c9426495ac42823f07e7b0ed00fd64cd332921d6eea01823ec145527b96f7ae7709b37b22efc1f11ff8d9641581838181142361ba32ac76f558, 0x49e929f0edd73cf88ffd1565ab7d53812ac0b0d2a07aa5cf60005db4a895000151586b0c0008fa24f29f080013235783546302038aa1daace0c12539273cf79de3d8000ef2543ca9eb44553a1b65b0edf215b96e79dde000, 0x2d28896260a30770e5e3ee810d9e67cc614100800169de260e5e408818ff5fe800a9494de9bc7d60eac7eccf98c281fe80057e36df8800739529ceb9d00023ccf3e149e929cf009a2ab7df080013235407706a8cf604799e, 0x22463e10bfda25b7655969d6248df8c13602b11eba4bac03dc2d5dcb238876f3c63a50928bc3107afba0441d140daa67c370010d1ce41d83a00334c34000a5337c31000afd64a94ceb090002c978cf18002c9d2f04c004ab, 0x2646a80e7c26f55939d5cebf86c222762731cb9129ecee00abf1303454c7d12843b75fec0286f13806810e04e9c3d1fa5588e27f3fd0007fd57d0689c000070993033d86abe137aac9112fe1b0ee00abb1398e5dceae7, 0xa1919c00006577188000064428840018f37abf86c2b2444ec4e6397770e75f8ae75893da010f7bb98876f0db78c74982517b28abd6acd586e0015f8db1b60003b053e0c36eeb5d46e0e086d80000d00a010009ef58b7ec02, 0x608b7299c900006f57f0d8770054c0c90de201e33ba78ce001eb98fd8ef91ef39e37abf86c3b802a605530d698b85a33c899160418217c5b93e299edb920001cf2ac44343245800c2e5b70ac89000f5dcf007013c0910c62, 0x778f29ef37b9eb1adeb971000ee1cd6b107e48dfe800d78e69cd000132354074f67c2ff5cf3de7c944a1bbd78cf2424d44b93802510c62a18f84003de7c92422598f916041313045b94ce4e00000cad64d00031e01c06a62, 0xdbe24e00006023ced6ce2a92436670520d2400003011fbbced6ce2a81010de255d90ea33c9000001a6f4670004d89c47b86e000073d87c2769fe8220120c04c9817945ca7aaeca22ef00010d2e25c80024f2e4928b8ca8, 0x3607cbfa08ddec327dc627712349b5da6068b53dac57e97ac9cc7b4185d5d189c93ad0eeaca369f0660c80054b0660c8005288b251800cbe8b116000607758e7b508352740039c86906a0d00056c73ce78007202704e000, 0x2c8df81300011e550186ce3b4035075da5ea8237784045a373638f9d994b4b3b0c0372729001fc7b2359387a2ff06694ab276296c46d18b4c7a20c8005922344680057e96d2d80001a3e4186ce2a876b66167d8ebd46e52d, 0x2af1b65aece2ae000aa6ce3b4839046ef93a66c0fd0c5592740020e2fe40641c6e21048b0b8b1db0685d74b593a000033ae75c000031a134200237d0c21048b0b88c163b624e00000c524a48002a9b38ed20edde0a981026, 0x1bb38ed20e9389155646293a5b82021bbb4c0d16e173362c480ed834319e41dd788455c841220f459219e3d91ac9eb8ab276296c46dd6a3070cf43b72ae0015fa8d386000031572ae0006e6a32af2d46f157001bf4fe9c3, 0x6023d046ef3b5b38aa040607242ed00d41d0650d826906488a4c3a2c98f4abe0c2ce5e058955e045b8ccdd79fc63d5643393ec410651804c0001808f920034206ef436098aa6ce3b4838abc6e2ae0001808f2a9bbd04490, 0x1d829ece37d83b45333d399f035e89c1a8c9dd8401a8ea8792957284a8a73c072ce8011b9f36ee89cb90f080000b02320eda2999e9ccf9a274be87ce0b0338bd57737c17505278aeb54a8400000c01311821a098002f5, 0x29c0000316a254000036ea21e002a524c21a0000d63d24e3b8f65f01e800339e3016235029879cf43cb6f8f2000c887a0f2000e303c879000c89298d4000d4aa56bc7be2c4001be08014c3580056da502980057ee7020040, 0x2c1188b00002484289c6c33c801dff9468a45800002649f8297a9710d744b6c6c731ec11e55157bcf91108f2444ec5738f45fd7c0e63b872fac53890d0a043c9554c0b4377846db7e4983618808ae420914b37a8b5a310df, 0xd57994b02a77a36427b9835605be0604508d86e8cab11355606e80065aa651bdda2c00011c24fc141ac790f4a2a889d8afe2d32acfd5f03991ed60bb872f9806ea3d9ec590b017457c7243d16a1ba000032e82d400092500, 0xe025fe822a8dc09de39e3fecb553c3787a3752513c5bf09a7b9dc8c45124d94e000018a214400009927e0ac1cbd4a76eedba549cf1ff7c4375d2545495ac42823f5bf4568c15401e0fc926b2750848f647b242cd112eb7, 0x196cc618c001af095971000039256b10a093f070dd1335189e1608d71ecb7a4b2484fe065181141170e160000039256b147f8384c9819574567bb9241401c04f0274e512314722c00004c8d5302039ec3e12a876b07030, 0x47fadd9a12842599477c269ee5be06046a3388548c011de001cf1ff86e0d4aa1695be024090ef1de0004c9ff65aa9dcf6dda8c354070dd49e92b0760a7c5ac6c818302aac0b00ee2e2ff4918e1a2ab6d6fe79a5eb20c6160, 0x876f90f395b96e3bc0039e133518a70d5302038ffb2d86ea9cb0035918550ed3fd30782877e3d91a0a81fc4d762ae19aab272a660dbe156c26647780056c6dcdb800cbe80cdb80073c7fe1b83501fac890ba8c1c55358850, 0x2a003b788d51de091ded452d1b625d0d5000264dd5491de5a47780001dbc44c9ba88c244dc0ef00003b788993750edf24461226e06a80001c2646a8efe0c6f5f0afe7fa3604c8001320398023e1def2a7ad1154e86d96bde, 0xc158384c9ba2a003aa29e3c18373770244c460ea496997a3bc0aec13538f64682a4952030b1603aa750038090f5b2c622448a575cb00009565a4dd15029dc8257bfa5ba1b844e1c2c00000330829c000035e61de0004c9ba, 0x2a06e8071541aa092a4cbd2d20380000e2a8264dd150a8b2eb6c0d5000264dd15001c35418160db063cdb9a83bb2eaa49d5306055f224b4a1768ff27b85101d4d2b85dc751a08a701c001914c43a8000031f536e0006a830, 0x406000f19270b4876029f5001234ee6b123248cf18003b4ff4d460e87a3188c9dc3ba0035e3d03b8000ed3fd0446a0006f51b40887716000063e5580d0201e9d3f02618611b5cfe6da8e0608d50010ecb79699ee26400099, 0x3423715300d02051071c3651a0013130fa989300016f01c0761d9699ee6846e1dd95c80c8c37e1ea82806a1b89a38c80cb43ba000031ad436000b4c3b03a82d87d18414003770dc03b83b051f55d83d4115da1dc0bc41c05, 0x3ba5bc0701d8765a67b9a1ddc373061186fca98156b10a093116b0351a3d78fb792592b8b70ee52a05d6ce605e4c32b329a60ac1988b10bc8774001698775328c1ca5340035e3a552a003771a11b8a9806a8d202a34006ee, 0x8da6440060c01c0765ec3b2de684b4cf73bb8381820321e988ff13449864695f2000e048922155e44c0d99f404598ab33b87345c7589cc0a0c4546c663220035e54a8caa34000063666cc0000632264400006540930004bd, 0x3426440001d2a9bd46d60ec140c00d63de2a49c771dd21821758bd23c6089113f306af589b138c291e02dc3b98311d019a9b8e8900029444880c003222184300066bcce7740000ec18373771912a9bd46d60ec7a49c0a9e3, 0x9361e898d6a246b755f0000a0c4442918260c316cd6b5ba48dbcc80937858163ed57c001792ad590a80005b3b762714d000d62140c8824975b600760e060215124053ea16809923044a34005294988900000e3228925ecba, 0x115461740005ea05c9629690126f0b1317da5c44a9cc8b4b000019144a038124ba342a377b918d621400e981db059ca924b7c8214dcbee05d7687aaaec292b91252977afd916b032dcc454d2b0540af97a81761c4b14b59b, 0x7ec0b94d2e8000645f200e51a461deabe44a0925d1a1defac51f81d303b60b39524960e8dcbee05d7687aaa0c292b91222d606ac160130618b657437990126f0b02c7dab000023f0a0895f201d1dc5c491b103995ae2f1e8, 0x9c0498c756b7280015fa8550a0021a674744001112956f32030b55b8b78542eba0000b24c8190000b9dcea2272448c8937990185aadc5bc2a175ca0005281742e800a95af1ecb9200001b68333000c8aabb08000460dcbee, 0x2dcba1842c4444b9c334be728bd40b92c52ce824dba42639154a923c8e4c926e27348d3e705e75ae4c800006c82e9000006c7ee80002e773a5b912ef71ea46358b0c188ccd6cb9424e641d03a22244d671285b7793b7e2d7, 0x5927a4f4800529c61bf80057edfd2680001c460c8824975b60b395244af9257224a5203408494182c316ce8248e61923800580645f200e51a461deabe44a0925d1a1defac40e981db059ca924bc783d70a4ae4494a516b03, 0x7480324a17fa7ce9000006748e90002d2db059d70b0cacce90004057c8ef7588500492e8d0a2503ac21622225cef112686675b2f87bb4352b986300f66fee4b02af13d2e519a3c675199543487076e80002c9ccce5000294, 0x77600180ac461e94360d4e80e2cdde00078998562222d6214126bad7c8ef512bbb750749c428607721ddd80078998511396589ac42824d75ab9e09a25736ea9c481c5100f62fbbb000b24db3aa0013be2f0f674a0001216e, 0xb7b6d5a5932000c88780f0000c8b4cbd5000a95dabb5000c8b5abc5000038c8824974a349911844a6877babe5817680e98105c91dd03a480bac4286d858888973b0149ae95dd8f7bb92faa3e21778c0eeadd469ed91aade5, 0xb9dcea2244a31e303a22244d542b929c449cc8247000b00c8be401ca348c3bd57c894124ba343bdf58a3f03a604995dac9c0bb7e40548ee81d23bbce78c1ee853042431e2bb57aa3c01d9cc74aa1b025bc50988703b18, 0x57c6451280e0492e8d0a8ddee4635885003a6076c152496f91deac0264ab1642f553a5cc24ddab676ec7ae1495c89294ae8610c0c0b96e58888973a4d3484b24a06675b382404be0c985923ccd82825a06bef5064c62f049, 0x5cf04d12e0548ee6dd5389038a201ec5f48e00162222d6214126bad788ea0e938850c0ef02247000b9c7ba221eb768d41672a44c90730248eb180f99b1f31b899000d6316e5148948e00358a95c3585496b3752f28899000, 0xd6214126bad1eb768d400e230074c09a1db0895f2024590bd40800c53ac3d05c94749461d287a648a0ea9a47000b9d112c455c3d6ed02e80a0925d1a144b2f87bb438c0dfc9903a48e4c8003c4cc2889cb2c4d6214126bad, 0x1eb76817405350463588f752a2bb0d61501a4b54bb0f4a1b0577c9580e3e49c0b375d1a1658ae001b600db332a459c6230c77cb9d112c4231ac428024928838a2b0230d2d1634d35962ba97c0d1f346a4aa9715c00162222, 0xd68a10003525e091c002a5718f089900001c074c8824974605129a151bbdc24aae1eb7681740557c4636c2c46024c9df24715d772a3bbcbab88581dd469ed91aade515c000124badb006ca9167188c3173a2244a6877baae, 0x44a038d0ef755c3d6ed1a8230074c0ed82ce5481220861806e7da9ebb944c7bb436b0ebd741795de8517400056c8510a000a803e64c2ef000c89742e800024f42827a972ff7aae80018854f62fa44a78002b63e4b0000322, 0x3a644124ba3026876c2257c9ac42823f51a4637babe0926a1570f5bb5938176fc15d9cf183dd218f173d1cc39da3d742c85ea0400629d61e82e4a3a4a30e943d32450754c24800c604c923b85ce60846a2845801e5c5191, 0x770644124ba342894070b115d838111198842b80004991aee22b17dc7abf89924770a5e5423a81639cf3d0d40f2644124ba343b60a924b44af900701d231bde1caaec292ba94bbd6105b8dcbee7eca4689ce113a2b80000e, 0xc0256efa83000644124ba2a4038fa9180920a9129a1def0e55761490185b6c52995c2b980ae7589236ae8657ecfb43086012b51ef909612c00024bb83220925d1a1db08940760e060089124423ea7d4002945d46e400049, 0x70aea146b882244d41dce290ea1c2480057ea1d438002dcf91dec3995cee246ae73738f4c841373a889622fe8ac0a993824974684a928310619a5f1e9130486ddb8550aa34891359c4a0c002c9a94e4d46800901859fb3ed, 0x451a84b00001c074c8be444a124aa6f51b58380d0ee23208a3c04900064512be404803a5d6d8342124bee3d91aee22b2fe15cb111139d5cef12099903727d48c6f7872abb0a4aea52ef4b7096507014334be3d2485ca3c6, 0xa05c5cd1cc03b18d6eb113eb5325b9fa0f45a941800e11b6e7c1f50004e0851241d451a5bd4c54c7f0f58002e8634adcf83d2002134bc322000031eb2ee0001801d06b850bb81ac7a04c5700003a5537a8dac7a3b8b2015, 0x842e9e0409e57d12727bf958a38e62d2e333b756b5e99ea67586bd75d1480f580000d7657400013c2f624abe0007d6a628d0000380e8497705904c9e9d62140b8b9a39918d889f5a9863cfd07a5065aa5aa83000ee358923, 0x12c074180ae044ee0b21812ee3d4038093d64da55944292a9a26eeedbae7b0b4894713de394623d60000701d092258180ae044ee0b21812ee3d4038093227a44c9ebd6248c2d60a1dc20e15ddac9c14307283114a358231d, 0x3cc001dc6b12461407716e31e1e9d3f022ff4bab28e31d0b217aacab52c3591b0e6498147400000c3a0740005a459f062e14f52cce30e848b1c8740005b85b8c7b0f03a7f02b1fc0012d65badc57c0021328d51a00007049, 0xd903d6d38ace6ba87b8015c0bbc0080054b0717780071800400800720e4400801000c8974aea00094c498940e1a16682e9000b11ceb013cc44aaac6814cb68003de219c49e21e6728047163a8dbeba56d4874f40014a1e6, 0xc0a9e8004ab03a225f730873a18c7c1e64f4001ce54aa10798002c964c18c002f103af7a3c0f5018e9cb717fa5c9dc71c39d628fd7ada9a407213d68f002c2033063588e74f34c681503c8946814c004003de8f0fba043f9, 0x873c59642f5019ac4ce87a74fc087417f1ec4c6975657247b1c70e34eef5d53af189d3e153138002c399227a219c491139d78904c90b941f044b5bb853cce5976ada2f3192552300020014a23046000164b2b5b40013d30d, 0x7c91e21ceb171ce49788503d93d5dea4b842604ee90ce24e75e2121728f18088f8d6eea3329e650f21c1dc0806944d4889a83a8c0ee800592c651800001c074c7c21956c3cfa9e91326044b2be7bc5ba3c5841eab72ed1fc, 0x73ac05e24131f0448f3396cc29eb59431780e240e29350f17de583d566a26045bc06d8868a1dd000b2594289000afd44a87000f11623e477a0380e921728f1808b85750a1dee4870770201a51352226a0ea304f40000701d, 0x77a92e2718f8426044b1ec246e38eeb8ace6f7410bc51e0ed47b8ed39d7713d621522caadeb17631bf177e2f6100ee40ecc3ba00152d074f40000701d956f923c43931e77747eb171ce49788503d93d5dea4b842264c0ac4, 0x1e19e8e70f8224e1576b8675e8c4bcaf08102158445e962ca4b758c1e00033982148e0d053d138658857800056c8c518800644d4aa42ed00152b5e3a64f40000701d2ee7ad87a8d95612400be48f03d6ed64e873ac51f850, 0x50c00164e635e00017398f956fba0408a0c317ac2056590bd40634061c1e9d3e2ca408a9188005288a915000cbe8a9150004f50e758a9529e8fce605001c0767c18f9eb086558993021244b6737ba35123a840f2b0010bc5]
private def sub_c_0_7 : List Nat := [0x7883deee5474622154345ed6ee673f02307aea178488510004002e75889eb58a9529e8fce60507c8ef442c5e50cf18e9424862ea81ea88910a18003c44f5ac54a94f47e7302829339cbc143286000f91de88507717a43a86, 0x4eeab0080f53311370a2310000340b8f58c5008ee8001ebc7e9496e1e00000701d132604f584912cc3cbb9f551b2acc7c21002f9125c7877b13a1c8f555fac67c05047e79cee9270b43d97f68f4f4a54e614f1e0b1173b01, 0x3a23e130f0020034f584912ca18342860000380e981e04c31442776045547c86858220434000618076cd9847af3dd81000e05314c34feaa67194400001c0740088f3027ac248963ba8c66298633004186245aa6a18000e3, 0x1e00380e80111e7ac24a310204b0cc4da462000786c701c074c084912c557813a700223cf5b0c50c8c6312ac48b3de0147084e3cd6cd32462001b6cfe1828e14300001c0761300111e604248961e0035433a71e00000080e, 0xd621418a030020c65864705581a1434da30c1a00011c20238c18010deac325aba7e04b65b6d3248ac640000e03a2665a9a80026f54439d7e2b4f055c3604c50002c9628c080000e03a7a44cb0f57c7d56980054ab4d44000, 0x200358631404909a4a33331e1eaa9b1400004007030619bd48c00d03a264c0d3b96ab658a0dcddc35caaaa61c6406993140000380e88f061bd48c00d302354343140000380ec26132604b04b574fc08d423137abf86c3b8, 0x7c889525c268d663d8cbbd002abe271bd564059522fe73afc4f306361d86b0a80c4ac7e999cc5aa661c0b00031e0924a07a646b217aa58aa6c399230dc0ac380007a31e090fd14564600377a0b9eb3e153b190000380e830, 0x73d5968c31d6500036d9e796ec98001e91332acc79fa0f4a9169cf5dba7fd87176a0d2dd45ae4acab4c0007a31f2698730e00001b91b0e000f5d53976a0d2dcf3ad300001a432a4000c52ed00e03a6048c6f561eb4cfa824, 0x7c4c10e2c6951a088deab24f4fc5815c302c0000701d132c50f4816322c98048075a782a10b2865a5801106896aee07727a655ac5292956561a0003131faf4995800a9446c7f3d3654000f4899e10a9d45cb79eab58f3ae4, 0x5bf4667bc2608c5be062df0018382811952b9e98ae73c1ab9c7eb930000a8e2452138666e39c4000019b2364001be55dd666c8001f13ca628001f22254971ad69800e0c3d4bb8680000380eb1402d82804807322b4c346c7, 0x127a1529d461540d263ba41fc09c006f3d991a5d20006441642c800d628fc4a669c6024f48c1c824e802c859000018df83fde7becefecc8d31af7cba0001ac51fe65d519f8e76ded6eb7e7ad13068b7c006b1ccb9fb5bb9e, 0x7eca8c09cc1b5a3c42c085be5de5d05a0afc2cce09a85a09c890d4589076633450c36fa598a06670ac1380030302332ae7d3616413b9568b44edfb9e14306c1380064409c13800a95af013bdfd69ac99a68876425334e73, 0x29318a1bd18c2b8286d083620c365ac0c8107101385904e003588130a0164006b149f8382811952a5c47760a727aa195e0d04e9cc1380049f82b58e0e0a0464772956569e8a7b93ccb9f9c4eb262ee151f971d5073949923, 0x1327a59360e02c6078fd4647ccb65baa75acc519470d9ea04b85b9e9eed90c58d94ae1241381ac7a3b88c81312c04c0001601c0744c9e964dc7d96b1465004953f0de168faa318196eb5a7ab9e9eed90c58d94ae125f847b, 0x3853141380002c0380e8993d21a11f2d3027bd55f0130000380e8160d004c1381300063c4c9e964c8f996cb754e9696b02704e0000302704e0008f8272a189786cf51ea7f63d8270006208fc471ebc1a94de604e0000701d, 0x5cb15e9c4f866649a078711299cdeebc50683393fdea126001c88ce19c002042c45ce25089061154396634cc6be2500039c86909472800a9562c5500057e3944a00024ebfa906c538d54d2027c6dab96b94b824c24c00616, 0x98ab753e53a1260002480e12c7ac0e98100263e108d511e3d5bb61454c4b00b99c260c3015379d62a57301275fce68e6050c2b8693d68fa525bb86bd7956c0d16899126c70c39f810f17a628854809f20452c0c0b74399e8, 0x921c187ae14dea264c0d3be3e63c49b7691aa9b58b79246250001275fc0380e80111e8b44c9813d61244b4ab31f0846a8f5c28ddb86d2954cf5cb702a6f24b358b9ac358540b850398c30138936d6439f2221a40c70c3c5e, 0x4711bce2200d6225c2823f6f273013adf91261e7f093000dec93afe01c1244b4c505a9f17154c8bcc456f8000547f66d19940000335d6d3fa00182a00a307100003054d1370b19802e4c1044833100000b00e03a04c18118, 0x19c73a912310010208f0d4570189ca91e000e30310620009e8771901e04788f00086905c8f0005924787800001c07449c2624ebf80088f6068b44c9813d61244b0f0d8e8c70d61501a05cee8f5e3e4c0ce30c804f78b73d7, 0xe1add925a257c985024ef56068b44c98125986b0a81704ec31999303388208752063861cfc0888bc84042a0d4f890204506a580c8301265cb03e2b87123c8c5622e71e0184890aa98d331af8270008fc286737baf173d034, 0x6f209c09800d622512582402c0380e813060462487061eb85024ef53023b8918933515bc13c4dc2d224cc61502e61da30270000580701d0260c08c490e0c250126b124624cd4295cc08fcb89cc1dda3d3d0501eb098c7d29, 0x6400358a95cc08fcb89cc2463b8fa37b7bc1400ee1691261cd8b6d5c4b962f4b862272a8c03200003b7a9180265b80e9812f024c13800a8d1e0bc0160000380e98102c04c18118deb243830f50938504a42631edd8c402a, 0x380ec2131f831ef4f70644b080c9a0201c41900000c1c4388005a4b855dd7c0e2001bd82ad628fc2800e03b084c78246068b44c98109225b0d61501a05cee92d338c306b9712467301902d5c41aa2f08562302ea627c, 0x126001539efe1b460c789300003b7a918026decb73de03a6040800d3e8c30bf8322f03578136b8055f1eb8880018306e6ee1af134aad969131b819000771ac49180e23004c0e977c2809f066eea8d084194dac2d22637027, 0x61838c8e5326d891444000771ac42827a1dc0380e981026f78b737b231bd40b027e0ca20443f11ac2344981001a7d18617f2394c9b624504e00013bb8d621413d0ee026f780701de0ca21f888d11024c440001273e2b19e7, 0x1540000701d30204def16e6f64637a81604e3d47988861e250008d61dcee0fa30c155855b58f031e7140a57ca025b44308600004cb700e03a60610da998a61c780001c64729936c48a2a8004f2632250006f52dc040069f4, 0x3673c8dc54c2a80000e03a60409bde2dcdec8c6f502c09c7adda771ac54ae60246140770f31107a5879f5128005440d65cec04d78f7bb8219642f50189616534023950716532ddc2a8c617c81f2e2ca87410c001c80cd, 0xd87bcb6617c1540004300e03a60409bde2dcdec8c6f502c09c7adda771ac54ae60246140772c85ea040062ca3d2c3cfa894002a212c2e71ef771a062c4542a8c6173a68334f3d181ac000030cd19a0032e65a5fec68e00cd, 0x3d83601900001c074c08137bc5b9bd918dea059dc0271ea2186b1f46182a80697f065c08744f77ae1c41380001c359860133e821b7a9186f65b9ef01d3027a5879f5128dac550d738d2c5ea1fc3df460550004862a96e1e7, 0xc0c0730c0267d00e9817bc5b9bd918dea05a7bbd76c918838ec79b585406f061ea4c024c9b332620b69fdc7a7104300000c1c4388005a4a055ad7c0e20001380e03a60409bde2dcdec8c6f502cc3c498948723d8009dc, 0x60570c13800026decb73de01c074c0918dea0581383210cde4068882fe0580003201c074c08137bc5b9bd918dea0584301002fc187a849c28662268860000380e981026f78b737b231bd40b08631f084bc0d5e0c3d694886, 0x64218000324a6ba47f0320001d9e3eb07561bc7eccf0640001501606004dbdbde01c07413c788d6c50aa3d70b3c341380002d8380702ad6214042830c1404dbd81d132580110687dc3b93d12301201cc886e28ca0d443f1, 0x9cb8323761704e0000b030c1c04dbd80e03a264156b10a0214139e323249d3d0da10c1a00480732251a0606e506a21f887e04e0016487e0fc0001500e02d838139e324fa3c6d6b10a04654aa7a10a04c0e899302b4ccbc0c, 0x106e81f73b15d4cd41900002d82b0701301c0744c9813c649c6d08304eb4ccbc0c49431b58e8f4f4a54190270000380b60ac1c78c938831b409c180132dc0744c9810441a1dc27a00e64758e8f2ff0314a832963bcb6620e, 0x6009c190220d03b93d013324c0800dc37e20040000e03a264138322c004dbd816c14088770837dcee3588500601a0c8a885d40059a81300009c0b030c1583809b7b7bc0380e899302b4e3c46b628551ebf0d0b38f646afe, 0x6bbc9dbb169956a9a403ee2cf60a36bed059075a1ddcc26eb1c21ce134ace2ec8113a0bc00095059868fd9de0880b00039d03a441f8afe1070746c02f04e00009801c7a6f4b204902c00000e2546c1240980001c0740b60a, 0x5fc580098016040bcd419277dbcd87a0aa7afb8190244a01b86c2717700bc000010925921cd36a58b58370005ce8896253b99e1bc19000788ec5112c401c5800081dbb409c249eb2c85f71ec8d7700aa2b4395fc20f0a12a, 0xdf92045482c0000380b0832c00740982f162a20008492c8ee0114396bb2acb4bee1a8e2a46a84d64bf89924770a21b39879cf515b353af032c3d5c1a866b1843853b04894037088000e3038070000a94ca8860000380b083, 0x70374db8291bacbbda1888000a95dd02f0000380b0835fc58009ddac9c0040e82fce6f74588d448ea103c821264a233d385d64ea024bcf2c9235dc02a8ad0e4110ed2cd85095376111c9d534802cf60a36bed0590b58bab3, 0x87385393888788c0849898bb984d48b84110000b23b891ab9cdca22588c0eed41d687772eae21c26d82ea3acb6d6f9498616aa2829bc2b04824c0016491aee22b22d106bfaed01dce62c523a842659e9c2ba805e59989dd4, 0x410c30b26ef04925199e0bae2220000d84e2ee01600002c038b001303a0b0068106060c18631004e6a377a0841909d0751831e1ea9002700005809dda002038442b204ec08138000580380b0835fc58009dda00207424964, 0x6bb2ad87be50551b8b144d1278540630c41006e7dd208c4c6dbc09300066e4d2e42ed4b0498002c80ab055da01a04107088db1368aa962332d1a4f888000821866efa40470c315590659cd081b2111b84419ba765fc44000, 0x64f0e70a02a1104a9aeb0f956f9449e1641d1370d6150187058620818806f05cfb9087803546248b93dd9bb181a5db39bdd5081283767a7514893284a0000380e8010265800b027350bfb056ef058124b2439c2822095427, 0x12813e0a02cbf8071600260040e82c09259015439c28a9a40167db11b43700d018d74be09305800187b0c5593ef62a42ad6b5849800d967782206e00009f050165fc038b0013bb59380081d351bbe1382c092590bec8d, 0xa3063c4a6b12c9a3c2823f092a20e60d846ee5dd1016000ee21c8d86ec2500030c470b6528c70558205432c12abb1c4080001c580166f373c54b6eeee09409f0501303a034060e761e7fd86238a312acc7b6ba0159953893, 0x89a491879f38f601d12a1b2e009c0039e2a5bbaed01d2d32ae3c154ddf10b79ee301e591feafe325aca46c5616291c9928270a598138000277680080e03a5800b2fe04f8282502cdddb74a939ede624dd3f02102041879ff, 0x20380eedd2a4e7813eb12c80b8280496bcf58882b246f36173b01827ab75582c15a1291d08112609c00006de024c00294c7020400294d58128002bfcc80b00000e00204c0b02773c5480ee3d05436b79b003ff0de8c035, 0xd642c523932504e14b30d60000fced3b376203d23932d64e15411661aa000070271278f46d0160260040e849564254569921550f61d46715a003661061540004783526d1e22143b12a000098012c97c42489300005809dda, 0x15a03813893c7a36815013bb44d9bda259563c0ed00900e5c0d9949436686290f00004da338f089a6650de151e0000031df1e00000700102609c49e3d91aee22b0ad1acbf86a8da054685056cc89a0350d8e8000bf807992, 0x1b4356138f005405aed64e03b1370b1628dd832588889e4c3df285a7e55a4306fc21c0007400e04e24f1e8da00204e46bb88ac2b46b2fe1aa0aa26e162c51bb064b12dd4eeed199c2b09c0eb030202218820c64746044000, 0xbb407487167db16085f8102ae43800284d64bf8992b81623680eb0f4174623d90a1d54b02d3f4ad222445605106cd5f6c618b82fc5f8007182fc5f80015a09c49c8d77115800e3d5fc4c923b852cca13590135642c4070d6, 0xcd4218b33af0324386e6c71f38536605a2cf60ab48bfdf80980862f594c3104513acca785f8001a8e281389391aee1426b2c7abf89924770a21b398798ac2c73d66a75e064568012cc04d590e801c3586d0d584e3c015016, 0x45a0980681041cc31041570374827d8dc1f207c3d2452ff4bd656144b62368c5a63d0098000e801c004098271278f646bb88ac2b46b0da5fc356138f00545f40b5dac9c075c567316235123a840f2084992b2cf4e17593a8, 0x5ea030ceaca41d2e0e38e9906238000dabb406d642f50186752c20e970424f2c830360036c1671b48200dbb792b20d1aa0e11d868f001b001b60b38bf7620380081304e24f1ec8d771158568d61b4bf86ac2764e05aed01d, 0x646b217a88e33af952c4b82127964188e0000196c0260002fdd880e00204c13893c7b235dc45615a3586d2fe1ab09c7802a64e0580e82661e82f60c37a311ec850ea0374b04720876f20d0761ac2a708f0148036002ed2c8, 0x2c466637615c185565896ea7623981810110c8da325b93e235065180360007400e04e24f1e8da00204e46bb88ac2b46b01b5fc3576602a89b858b146ec192c4b753b7af768cce1517eec6138f064e0767930f3605d96b026, 0x1b7b09bac17e0000e88f06a4da3c3de1f3b1c6e48dc7a20d86bf311c16a905a60f423800327dd871cf2d2f11c003055c3604220000ad01c09c49e3d1b4bfa46bb88ac0a993813bb40040e8d584e358740bf037b3226e16, 0xdc5158e8ede5570a86b00001c09c49e3d1b40740d81611e0d49b47884ef921d8f9d8e37056afe054c9c09dda002ac92dac4444ec57388861eb702b2c85ea0303708e17f7704c3f30cc35667c70934dfdbc08e000afc898d5, 0xf8c3c2b1207e6b217a80c106675650380dc9713becaa98af98407ad82b11112e70cc1de7d4b398c357029c71ad48192016000afc6b0d600152b5e6217b5a45dc876757a5de4eb078e06b366bb7a0f333f291d620ddc4e75, 0x4945f4ee66cc2fb294c4b4bbcb1454c490f8001ce0063141dc002c923609c0054ad7806c0d8003e0ee7489f2124f4c0d8000277680701d02c09c49e3d91aee1938da15a06c478351b9b1c7c9368f0f7a1dbe484e23857614, 0xa1ac40d2fe766733360b1d7ee84ee3b88ac598a85f04959f9c49d10365f562424102e77406f32e44610e8270fd83803992ddb7052925b71683a0c2b40ee1f28508e068ceaef077000e72a550e11c000286b17700697f5f0, 0x380b118c1c04eed39d0fc1dc24a5bd00c9dd1119d62a543b8000277680701673a1f9a1ddc78846004e0e00259309bb87080888ca910ee1dc00050d62ee00d2febe0928a80772a83684797249ef89a2077001896ed64e, 0x1bce7824800b796d01a09d9eb06dcf049000004796da0a63fc58e302ee04d16a6f5bac4696016000018098130019732c151cb276551d03ade788098007c8ef40700001c00409816231838f19270ee2c559119092ee0b2001, 0xb68d4d5487ca0263dcf5180f8001a954ab241f0000990023cb7a8531ffb376d1b8ce60854224761e9b146b8695663df72ed093886dab560ef0ca0c0a70920015b2070ee003398d40f22c73d3cf00214c7f8f2b7812423418, 0xf801402318008001c60b40f800116dd66e0e05a8dd4b69884248000023c81e284d6435058bddc609cc42b1702c1687c0491ea1f00b0000038c1eea73ce63503c8b1cf4f3c796da0a63fd16b03bacc45b81cf7053e2ea621, 0x51ae180287595663e5bc5e7bcca638c307af8867ad1b3fe1d40038c1a41d40038c0ea014005dac9dbf04c8011e5bd4298ffd9bb68076731a81e458e7adbea11d402f48eb0010878d6412587a6c51ae1a55c5e114fb841c2e, 0x702d46dfdd4195886a651960ce7a898a70012ac4545e126000020010a63fc796cddb4039ee87560775849b7085c9b83a80071834049800132004796f50a63ff66eda01c91c588d4508b03398210f0ea35967a3d2c3d3640e, 0x1e5b376d00e16300a95bd77bdc3680b064034603a8004f40584c8011e40f37aecd48e2c46a2845819cc108781ea1687c5dac9dbf00207512629d46b0f008000008531fe3cb66eda01ca11d40b1ce79e9eea2dbacdc1b1a6e, 0x786077aecd0a63fcbbe146ecbdd5337901a040aa98402c000c0eb147e004796f50a63ff66eda01c6e1238b11a8a11606730421e13d12302c010bbe1445ac0e2787531fc3694bd72dcb5e9d5724920100017745a004298ff, 0xcf40bf6d6cd48e351600210f1ac8298ffc604c9c54ab31e0587a8f6bb4e3853e4e22577056efcc42c62dadbd40ad2e7abd71bcf785a4ef1a0b8069000a9529c6800056c8a45a00054b410568006453b05380031f2ac008f2, 0x8b113644875000264008f20788ff7aa847502c739e7a05fb69238d45800843c6b20a63ff181321ea3daed38e14f93aee0addf98858c5b5b7ac2502b4b9eaf5e7bbde1693bf04ae01aa0004c8011e40f11fef5508ea058e73, 0x31e059f70f51ec22453ddc15b88548b13b6b6f70204669340ef1b9e9eb060198d2000004790d245ac3d468d2000004298ff1e5b376d00e1638c137b11a98348000040023c81e181d628ff7aecd1a43570a4020eaf5eef92d, 0xd9bb68076731a81e458e7adbf8c0c083c8725df0a0168054ad81aa67aef78b70943891610049ac2a058000011e5bd4a86731a81e458e7adbea11d402f79fb6b66eb20a63ff181327bbac4b203c1320103aa7310ac5c694ab, 0x4f71e02756973c3e77e62fa263570d61558ace70c5ab6403540044b0709dc6a80000214c7f8f2d9bb680704487223d87a6ca98110000010a63fc796cddb4039aed2b01a5fc370444ee110000d2054ee0008f2dea540298ff, 0xd9a67b18512128348001500023cb6d6cd0a63ff1813248ee177a8d291aee01545602d894b304431e3570a3768daa98b3816000110c7cabbb593a468010a63fc796cddb46e3398d40f22c73d6df508ea017eb2c604c810c39, 0xbb5938174040682037e273a2d1646b00000214c7f8f2d9a67b6d68e02c038dc0d287263e56d2b2dc348001691aa3540043b2df3f46a80000214c7f8f2d9bb680715002d3d8cf164872348c7d15a56f780b00000214c7f8f2, 0xc9c0b9ebc0480c228230e96863e2ee27ac423b643a73df8816dab697c1824508d2000ae1a08e81423a4003229843a0000d200214c7f8f2d9a67b6d68e02c038dc6731a81e458e7a79ea11d43ddc61b1cc7d1573cf7a36f1f, 0xad8ec0f00015d46b0d6000058008f2d9a14c7f94ec29a857b8d6000004796da0a63fe7b0d21a4000008f2db414c7fe8e02db34071b8ce63503c8b1cf4f3d423a87bb8c0cf0d2d628fc6b51273cdda8a8f52d32aeed471, 0xa63fc796da1aba380b6cd01c6e1426b2c604c923b8510c2c46a2c0ce60843c38a21235ac99d51e0f5c74d900b4a4763bb0bb92307b90e000058008531fe3cb66eda01c6e06a0d63aa3c2ed0e905c9ec84800809018748e9, 0x73c0ce7a8040012acb48160023cb668531ff85350c035ee3580001600214c7f8f2d9bb68071b8509acb1813248ee14430b11a8b03398210f0e2b470d51a44246b10e3aa3c25598f1d36402d2917aeec2ee48f1ee34800001, 0xf22c73d6df10a20f028750003480e98131f2acb48160023cb668531ffbd44aeda3719cc6a0791639eb6fa847500bde7eb2c604c9ee8f5873ac4020751ec9cc42b1714efbaee0ad11388548b13c0d6d60260408cd2681de3, 0x9b344a8f5bb50e4176731a81e458e7adbfb680716980c2244507515a63cdc2b85da3a0508a70019cc6a0791639eb6f8891141d4b481d508ea017a475800843c63026424f028f662629d778930010420c15215a003398d4, 0xcf5b7dd402f79eb00108787ba5a6558d61eb0e4025da05d0184488a0ea2b449a7362e29da18f8bb8bbd3d6216263dadadbdc08ec06504669234238de3bbcb81cf033672a638f61a996010000d203a004796f50a63fc0b0d6, 0xa63fc796cddb403b398d40f22c73d6df508ea017bcdd6424d4654c12600197332c6224c000041a4004298ff1e5b376d00e61e9b2a6075000058008f2d9a14c7f8d203bbd44aeda01ca135963026491dc2886ce63503c8b1, 0x1a814c3c8f2cf43ff66edadbe010dd2b266c010000010a63fc796cddb403b398d40f22c73d6df7bb8c00b0d203bbd44a8040ea8b581893c6429d4754c31d30203899468def8fdda0880b802000722344538000eac0c02001, 0x8b3d6e39ff6c0cb63dcd44b41bc688000020f01823e3d2c516989973cf7a7acb71a04286880000ca7068000d784ac773154e7aa049800a94e7282875000afc700440000041e0306280d49b5118f13d5cf016000007398b1, 0xc1583969899008b9dd8b9d444b100b0f4088bf8c81ccbe0ee1cb90dd639808905047b3d83a8da12696f068fd02616868b7b956625934f17e0fd4a60749a8344000010780c11f1e962982969899008b9d112c41a31adfa3d7, 0x1e000173c137882173605016ee863c8e01d0002a515e1c000068dda008007050d21ac96ee18d2000afd390d600183b456ad5fc9d52edc11a4000dd0040028db8303cc14344df00f64e0b068800e0c6e91b0010780c11f1e9, 0x73db1d3630fdb403980bb16942108d9ce44cf2f02a896fe3144200052831462800008f11c4513cf446c000046039b02808422646e89884000b26a5387236002a553f226002da5bc6944380015b64c424003c47631e6de226, 0xdea2545f884b91771a1db7b7e4384783526d1e1cf16491aee22b6c75cf04dca3aa4756768a36269b7248d8003740046903c1a3768882fe008889626cdd9c67b7a89517f771a1db7b7e438b20987e63a04188f06a4da3c3de, 0x1e0213032277551e91d0840006e8008d2d9c23f6683527001068dda0784417f22258867b7a89517f7704c6da01c4d91a4787bc425fabf3788da44211bb90ea058388108000dd0011a40f068dda220bf802222589b376719e, 0xc76fc8f479b68ea1ac3947554511d08400001180ac40023c08dbcb23c00164b162360015fa741e0000021ba00234b66ece33c0f068dda220bf9112c4dea2545f964bb8261f98e8107235dc45611e0d49b4785cf04dd8e05, 0x6e0d4c0a000a955b86280073cf7a808bf7ae2fc0054aae82fc000011a5b3b66eda01c346ed64e37401173c137888896203c33c23c886f561e9b01aafe12bb1c9b0bf2c91e2ee48d771159cf3de130d0df98e8df8211bf8c5, 0x84972c744f611a2676680e7ae11e80c0e3ff3e28e04f1d00015fa701d00015fa7617e0000239d108fc6e59ba00234b676da1a26f57f0d8770ec4e622272f981e8cf60ea47973912bb96d07b8bfa06f5f86d01e3c63c0a0c5, 0xd9db697f0d8770ec4e622272f981e8cf611a2676680e0298846d8e8a06e79ef501212a9e7c0140000531080400234b676da73a211f89ba1a26f57f0d8770ec4e622272f981e88755cf04f6f1d27542fedeac478d0c46d9e9, 0x70070f10a5d29029eeadb4b7843b3f0986f906a1e09d14e0014a4ac290000008d2db4210689bd5fc361dc00476273111397cc0f47671ba73d405ef39d7e33d846899d9a03884aa79f03a0000041a2210deb9d7e2348dd001, 0x28000deafe1b0ee1d89cc444e5f303d173ab9c893f160636eeb380c43754870f718a3a000014374004696cedb4210689bd5fc361dc00476273111397cc0f467b39d7e21d48f2e721bb34075da73c3a116b031b7759b8381, 0x3d2f82fe1a200000ece10829c0060a008004df00f64e0b042000008b9dd8b9d444004dd0d11a5b6b670847e26f57f1cc1b0ee1cbe607a33d83a88d1ac4780a0a7a06f5e80f1e1d07fe8c18f0c7c37020f7513773546de, 0x1c9b00a18f609530a4000003b3b66eda01c9b00a1691ab531878e8000005dc0d1c7a29c0a0221a4540cf0da15c348003b804400468e3d14e348cf0951b4348000017703441548d14e050023b12f785350934901868b18d2, 0x1b58540630c0ac886904e563659dbc4fb8c41580039ec7abfb0b44b385854064b2488859861676f13ee3114e00005000e142ee530b263d770c9d7f0ffbe00d4a60000284a9120244c5c810ad2b95e5a4a6000003b3b6d6cd, 0x8724aa94856000540008d2db4ee0688a70280f0cf6250ad8681c06e4ee0e00063d2a0005dc0d114e67a4694c0b4fcc4183526d1e00a0d2db40393630fa983e41e62537052015004762b14a76cf2c41581c2770ac001cf63d, 0x29a730dba2472f131d123d1a400053814008ec400c8d770344696da4d83a0a41b801c0e260224d850e4bd895070000690142a00e21c94e2ee0e000001d9db6b6680e3709b00a1640ad0e43714e00001b7386e000050a8164, 0x762b11121d52ae5789bb88a8f9eb5596d01da38b8137000050022225885400e93780835660c061405c000014003b6933e0a2da0015f93726e0014a1d72bc0014a71a2ae0000e95014e050023b1444007668f41a38297f3b8, 0x28011112c4977304b902e4f689095189000007676cddb4038dc014009012030a02e40007a814003b376d6ce4d86e00706e2ae1590796d2e2000036bd2da0000a177a52540db957001ac4280d203a54053814008f1180ae7, 0x3b376d1b826e7a4ad974d82634022c4445ac42824d75aec4d86c4263b2d3b931000ff1642f553a4c63a15a39132098800cb797cad15a0003a000eced9bb68071b8bb4050022225892ecc497031400000eced9bb68071b8, 0x32a0014a202324002e0cd5322000022c44440e35885049aeb4538145ceec400ecddb49b07414837003a60137448637616c12e856cf48952e3768c50f752a4c70d6150184b54ba69d87b3f0b1c29904c400171bb45201c0a7, 0x285400ecc0b20634c7d4c32e0000239d5ce449c91275fc007676cddb46e2ed64e02904d80bb1872168bdeb17453d83ad010a02346b28d31e18ec8e04324df144de3c0d994ca8bfc5fbf046800592654ca80062e9d7591b6, 0xcc21407b1ec32f3d83ad0161ee794698fb22648ceb021ada2846800d6214310814008b9e09801bc6675be289b7b994ca8bf5238bf7e19d0012af58bc45cf21f023a80c6e50ce99d0010d15fac93a0674000014d9b692596f, 0x3884c8eced9bb68071b802801180ac411a59deb9c554f51cb80999ed40d87bde9f042446800003884c8ecedb4234ab81db2164cc788d00140681b9e2ae002ed64ec42050023c460200766edad9dc78dc15787223758a95, 0x2a05c25d99d000007676da2e4354b3ecd01c6e1360143125921c86e2554a4b90007ae59c00eced9bb68071b84d805002301444b137ab0fa985a65598f8e351dcf1972c9304b902e2e400000eced9a0501543954d850cb800, 0x8b9e0980111a3d4b8e0ec1408b06bb81dcef9b38b55fd6753aaf0523074a818a36e2340000654262800621028004c8ecddb5b39361b801c234cef1e1d015a6018ad8223400001d9db376d00e3717680a004444b10b3972, 0xd9c9b0741b801c6bdb4db70ad3066034ed832ec2b0002e376800ecedb5b34dc0042a01d4b9056e3c1580000133bb3b6d6cd01c050022225896f6ceb7d23c3c260bc62a1aca8b9af0018296adbdb3adf5b3dbe33a00310814, 0x1c6e07426c028b9d114c080c637616c10df532024af95663c4f4391ef817588b50a17862824d58ccdc7cba5c2a1e8b95b1a5dc3f6599d0003e7638dc1e638c8e52e2e40014a1f911a003108140088896200111a67766eda, 0x11b93800ecedb5b34071b81d09b00a2e7444da1b4efcb6e1d60e94e981018c6ec2d83532024ab31e279124391efac42829549a3d8cec6016a19b02cef08af7a389af000de9a719d33a000b8ddac9dbf002098003b3b6d6cd, 0xc086f987d4c5b418f597127121ec3d800b7a007676dad9a038dc0e84d8050022e7827a3a7b14e98101a0218d37b531c4adad646f8005bdb6a27cde8000085c6ed08d003b39621afb3a478783c6d6545cdb0000085c6ed098, 0x5ce88a896dd73d1c5ebd640cd182ccb4e37c00000ecedb5b34070e84d8050022e7826f103d8bf755ac9d4230710e667b14e981018c6d4c95663e8939e8e321c2307b000007676dad9a03936014008b9e09dbd6fadf303b67, 0x523074a818a36e15800014008b9e09a2258800766edad9c9b07417137003aed08d1306d83ddb7b3a1d60e94e981018c6ec2a992acc7a248723df5885052a934450f675a6f8ca99dc102d4336059de115ef47136c00002301, 0x2eedd8b251226824f0d5fa67262800001044ee305004d62a55d123d763838772fe37e050a801d266930dbe8e95b13099800c42050022e7826ec40085636d83b050227703bb58afe52a6fdd10f71ad70ecead54eb835780b5, 0x7c901a608a031400099801044ee305004d62a55d123d763838772fe37e48c28621028b9e09b01444b10c50f50b5706e119516ba386acf6899448b254773d0128ac1b9782826098a000011d8801c1c3b97f1bf771ac428014]
private def sub_c_0_8 : List Nat := [0x37ae243d800869058e1800003b3b6d6cd01c3a13601431ac3e604f629c7000062102801173c13762e75112c400383b050227703bb58afe0a0a54919bf7444d51e933315b60c790f254c11468f50b4592e0cbb8086546ad15, 0x115039f70b3b7cdf6e48d37130c01287b0019672fddb04a0940000473a1580a18a29c5dc7c39224ebf82d0f6873ac4286f63020076d6ce9ec5c6ed19f4d9b34071c0a992ac746215cf04cca8851276f5f53ee0f6b68e1eb2, 0x2e3769a1801d9db6b6680e1d09b00a1c0a992ac3d8c8d827a4c487b000050008563149b3676dad9a038e054c9565c6ed343008b1180d4e1d188573c13762e74a71773d3bda1c8f8d62e48281271ec16926afe52ae883dc5e, 0x1ac42824d5ce2d4336059de115ef47133e002da5bc51227732989000007676dad9a0387426c0286076094e98034c00294c681ec00014008c05620010ac62b66edad9c5c4dc00ebb4d0ca45470f6074b868e0ac0002b18a, 0xdbae786f3d7ac867c782e03a51824437d130000025b783a6f8cf8000081580a0014d9b3b6d6cd01c5c43d9c0a9976aee0981d1018dc0d380852112439313ac42808a5ce3dd4a8f6981b0a55b4323d6de0e88533b820cf99d, 0x6f8a24f66abccaf2c6b67e526e15e0179461297030466f5039f74609a82cc4c000008158b887b1a605000a6cd9db6b6680e38153255ddabb8261a19b82903a173c13444892604068090e47bec2d62a547b3923126bcced12, 0x5cee749a8f7b6e4a9bb10ea2424ca7000028011738682ef7707b8d30001580a0045cf04de2301444b1000ecddb5b39360e82e203aed07bbb8701a1d4c36d2ac4c14e2ee1d67b1e9ded0e47bad023dac5cb66152b6f0280f6, 0x38739c30898000050023b10021584c60ec1408899bb81ddac57f05052a6fdd123d1ac34cb214ebb83d49537644944b060933124382b00073952a8598900026305001008089dc6b152ae886b3b1c1c3b97f1bf0a04cc2b014, 0x8f09b07430f7bcf92a654e212b69fadc914cd56150ae0001580a0045cf04d80bb173a88962001a8c0f0c0b14a8f83b0508402c3d0220d15fc641dc1ccd62e5c281127448f67b0da10624ccae0d656260873eac42260002e7, 0x8904c6d08312665456e0d0c2cac744e729c59cb2800a955eca700021cfab108e8000158a6014008f1180ae7444b1000964c4a5f71ec8d770c9eee1655fc6e42d0ffc42eb1c25f05279f8cf0357803686e6c726c4e057547, 0x1266547419d00000468bb8d9b828022227623d17f1cc72ee891eeb12461684260e028c05625472cba3a890dddba9ad654b3a5e62cc62c833a000008d1771b3705004444ec47a2fe398e5dd123d73ab9c896b10a06404260e, 0x2980500230176288962001d9a3d068e0a108bf9dc1ccd62e5c91ba20b48f4ceed831e43e5dc042ca3568abe4a9b0185008400000468bb8d9b828022227623d17f1cc72ee891eeb10a02130739d088b9e0999dc19bba26189, 0xd640956d43008c123020b0c3d86c570b0000e40678ae00183b050851060684c0000ac530538140088896209815c2104a99e06bbd46d6c726c4e30501ac7b1e1af3d6876f90b2cc1352deae388400001b5d16500026057056, 0x4d9bdea61642fb8f646bb864f1597f0830c6de058085c0a228596212cce171de7e526e2217a260c6001fa8a77e601173c1319ee263d47f1642c8003e4028011d8eb204a89c90c3019e0000a0045cf04dd8e6c0a19f951389, 0x73627c238ada0659056800bc4ceaef0a7008b9e09b0173cf78c4bd7b0e2c1552f0cca12859000a950d1ce4231600032eacd104000420045ce158a605b14e05209bc47620040b0357e64d89c4787bd0edf21097ea2084c6da, 0xac5302d8a7826f11d8b9d44400431ecd1e811068a1dc1d8297f1901b4ee20e9e3399ac568b4572e141d11951268f5f55b5b7b83780b7c656208590ad754bc1d4399161b74a94e70c600053c1b008b9e09bb1588a4ce8c24, 0x105b1cc7be221ec11f35151001fdef3e421301aa67084de9b456cb30c2b58134cc1be116e3e1cc9cd0d9fa2389370d645e942ebc94bd0c0c600361ac82b4630b9d0015a00053d12899b773cd2f31663164082000210022e7, 0xac000318d22a0158538141b9bbb6a81587b0e8d08841080000311f1cc98af318da982100005614e050022e7762e75112c40025304205b0c66786eecd1e811068e0ec14bf9dc1cc4d7ac5cb850246e896523d9eda386a964, 0xa25830126150240a46216d20e4c097c520c60016482905200053814008ec4008632a03482b48d0545ef0a6a136e892406d52c7b6b0d1340ac000318d22a015853814008b9d112c41084df6c6c736f0f4ea95e02b2ec07170, 0xa8c43f6ac4c1e8110688da6bc24cca99052b8348932b108b0c05296aca5ba788b02de0280054ab122c00061abf57edba8840004c705038d6215853814008e74008222663b94aba21ac8f6df98a26b7707ae14255a8512134, 0x71ac54aba21ace75739121dc6403194cc1c1402b0a71b4d7849895587835958b07bc5b8593d79355e067800a94e72878b20013c45816f1600003194c26382b070045888881c6b10a0935d685614e05173c1373a007066ee, 0x1ac02b0d615bfadd30c3396eb7ed6aa7532aea9783a8cf545805000071ac4918ee01418ca6131c1c011622220a0935d68a70280046799ed1c355ff8dd5949ac4118f609455ef3e42135338425c15b3200500026382800804, 0x14e0100080a02a8f44aba21a2a54050000c653098e0a071ac4280a702801173a22588004050d101c6781a8957ac2609b1387e71e02dc3b98311d019a9b8e02800131c15838022c44440e35885049aeb453ae78260054aba2, 0x605a281a80007029c0a0045ce88962131c1d8283180a03a3481ae8e3700389b9b72bc7565d970014000022c4445ac42824d75ab9e09bc46020040aa3d075ab755ba27ce9d44084a72d9844d9798880d4000632638281c6b1, 0x2ee01162222d6214126bad5cf04d80bb173a004893a21ee34dc90d6a8f53b109270b56d4c835a6aa70c560a67130c812825000028a80382c81a0022c4445ac42824d75ab9e09801c1c088caa95b8234f10863000010008d6, 0x4a000030680d0000d81ad331300340000ac29c051500705927b035b7e7b84c8142ee01162222d6214126bad5cf04dce80102c0384b0634d852187d4c9563e1c91271ec20d4abee04a228cac5e04a00005150070590c0814, 0x444b12ee05b6861d6e591e0076f2da36669135302b7f0060005380a2a00e0b24f61326040a177008b11116b10a0935d68565cf04dce80106a097668f41a3838319901b4a54ca8935a68f82b912c1a210340fd5873967896e, 0x826005180bfd64ea82b8000145401c1640020970503c2e376b276fc14f3d82b003c436d6deb586978248f5e3bbd9419ce545e9954018000145401c1640020970503c2e376b276fc14fb340726c9ec264f48142ee158022e7, 0x2c800412e0a0785c6ed01414fb340726c9ecc3ea61483dc264f49812efac428056008c0573b9d58800c2bdbfc123e1a188a72551ea740e1ec1d14acb7744f78b70b27af404c95dd332ce301ac56392cab2a40006000022e7, 0x1510683a00002801180ac4a8f539a6366b7c18c00025071ac4280045cf04c5380a2a05927b2c4444935d680132b81842e0a078520f70142eec05ce9121ee34dc9547c423d82d5b5127811a4de33242a20c057000028a8038, 0xbb986aff337333805703669a81be5bad65c93942b00014e028a80382c93d80207523c15ae580104b8281e171bb4c3ca426cd9a7b8c08142eeb9d112c4e02d26f1dde672db8cd61ac0018c2db370e932765a770c6001ad192, 0x826ec767ca144015c0001414e00412e0ad9a0393600a2a00e0b24f661f5325583c2e376b7b0993d2604bb80458888b5885049aeb42b2e7826f11ce88532afb844e060aee594a8f67243e03adcb23d81031db5bc18859db6e, 0x5e3c49ca0142ee3e03a91e023995cb12170a0702161a751b344c80e4d8c3ea64ab7dc606eedfec006c82b8bcc096f24389c522e7a0c063001055f683383f4042b80000382b6692d0af225f68410857f821000003b34022e7, 0x788e7489661014590a8025c15bd800ecd1320505380e4d93d987d4c957ac4280857dc11836957212a9e7c0740000e01280a2a059000e0a079bdb5885014f3d801885008b9e09ac4444935d69950ac3b9e239d24ee4889661, 0x73a0067b025c15b353603cdecc3cb880ea9976a5580310a6542b3ee24e3b9c92f12243e389396cc21d490b94022479c2e6503810b0d0633321d30204517655e0a85706978c01800006158022e724ee4978f12023b7c1c665, 0x14578eacbb2e00280001d2a000401830db5b3453814c29a840546d0140000323b014000538040020e35880a2a059001edac148f5d12951a20880b003000028a80382c8264c08142ee01162222d6214126bad14eb9e09bc4, 0xe1ae78c7d1802c000022c4444935d68a700200c186da0eb3db7b18111fb3573c1373b40cabb9e06ca9a4112d25e65701825000a500b016000c0d16a2c45d8c80b00014e00401830db5b34071b802801173a225885400ee8e, 0xe1a63ea630662377c96c4d8b12241c0001f03d9c902500001162222d6214126bad14e00401830db53d81a875dec23f66b03028b9e09bc4602ec5cee8ad5baac16083620a4c40e7a095ba5c41ed02ce487c614e4e095ebd01, 0x4db53aa63609576dadf3ee140face193a02c000020a700200c186da9ec0d43aef630223f66b03028e740b26d04b8501c3d7a07009cf18f54cde4068100f46100b000d62140538010060c36d4f6dec60447ecd01c8b40a614, 0x60c36d6cd14e65e3696704a000018a711e004186dad9a03981814303bda7b016c7ac9ccbafe6209b44a54c31e0580000414e00401830db53d81a875dec264c088fd9a03981814602e75626b102c3b94a990106c41d1135, 0x30ee898926d621302a61690840000b00314e23c00830db5b34071b86060531eb274da0e37a81e4b26a66062501a041ffa6934dc86642770700000a439c280a800803061b6b668252a5a8626e162c5b3c1c0000290e70a001, 0x4f986b65a770840001c01600629c47801061b698180473b85a44ecf084ffcc312c2020d6ed01011cc3097b6db6f7594eb736a17a41a80000200c186dac2c0e244ecf02c593588a711fb34073030280130d61525a6c477295, 0x200c186dad9a03981a2d029bd4d48d59809b7456ad5201082be16912ffe7e61530e15c0000306007853801db5b34dc056590bd7131a75153202b8000060c00f0a7003b6b669b84d269a6405600000401830db5b35168a7, 0x1c651096101469768080fcc9c0b934b0c8dabdea9967807012590800c3c0e5d92d1eea544100000200c186dad9a0507a92c52d8524ac4d2ce1d0000010060c36d6cd14fb2d3b86300001162222071ac42824d75a058b20a7, 0x5ea041351c81ea4b14b68ad5baac16614d4220d4501110212a4af27a460d8250000c629c00803061b6b669b8db1b1e6d41f2884b0412f7bb40414bc4b92ca1841000d62140b20a700200c186dad9a6e00a0045ce8896241f, 0xa0935d696401cc0d168142a532e7da97c6ea76f4e5034994a6026f11c00000803061b6b668a72aa548b3c6d104000318350ae01162222071ac42824d75a058b200314e23c00830db5b34dc0145cf04d80bb110554d34ac8, 0x11e0582b8350e80401830c09420b641361f24726d0014d218f6d6cd37023a644b2294779cf6cf8e32684700000629c478160ae0d43a010060c302511c9b400534edad9a6e0410f9a5eb649b234d9176b270045888881c6b1, 0x38d3204700000200c180a711e0582b8350e804134838bb40bb27063008b11116b10a0935d6964db5b34071b845a0518604a2381ea6d0821f24db0a52f468b64fa40611c59e024b23bdb3f1b89e74ac4537d4c094000018a7, 0x200c186dad9a038dc01411e0581c16406a0347ae14d431b4b3a0f2ddc7e5796902c0001a85702c00c5388f0020c36d6cd37018c3a0104d212b474c892c238c58cda2ae79ef512d8e55626c6d202f5e995685b20d400159, 0x94000022c4444935d68a700200c186dad9a039168146229bea6038001ac4280010060c00826901a18eed64e01405853edad9a6e00a4f6d1cffc174c811d2582b4043163368ab9e89744b6388010593e7e5dd52e0d4000a7, 0xdebac4280014d203431ddac9db6b669b845a011d8882aa663c1c6fc60c12900b9ea301280001414e00401830db5b34dc00a11f0e7588500200d58600d0c69a77a882aa776b2718f071bf04040454c404fb532442421fc058, 0xbab069a182e00000c1801014e02847c3906ac337a804d62141268014d203431ddac9db6b6680e370050256c71f24d8b96c8aa74bd60a340f46196c9f40712c9d2efc3bd8760240613c128000030600405380a11f0e41ab0c, 0x5c000008030600413480d0c776b2700a02c29c47edad9a038dc30302801180ae75890e75885049a0d77ab0c094548b3ed83426055cc6d91554c171362e4b64fa07a30d01a65838c6ea5dd289ebbb7fc5ec350e5555a7b57, 0xc1801014e02800eda05c23c0a6cd01c6e0068634d20d42552b8725927b30ca834bc809de9b5b3e448560005b8bf9f4a821280018f0f47eaa983500029c00803061b6b6680e37005017614d431b4b3cad2dd4ae57969, 0x762404ef61dd9f2264d49689b368ab936aa6e942089e1480ce175dd396aea3a594272c787704100000401830db429c1700a11e0536680e370034080634d20d42552b8725924d50373d2267b181d621400b4188121068d041, 0x30205981a2d0acb6420cb2b62664c3578bbb54debaa860d650208000060402b108060b6453801db5b34dc00a05c23c0a00e01a18d348350954ae1c9643028e2ed64ed621427b038df80116222249aeb5866f613205981a2d, 0x954ae1ceb12c81437b4f66180e37e041dba3e78f0c1104f5e99553211b14403067f1650392a8ab97759bb72baa058005dac9c00c5380a11e05000830db5b34071b801a04031a6906a12a95c39d62140171649ec0e37e30c, 0x96405ccc02e000050018a701423c0b0f5c28004186dad9a038dc5296ec5bb8f512e3e59f7a96954c096579640264b16c81704a0000501600629c47801061b6b6680e370c0d16814008c0573ac4bb40340864e0c69a417035, 0x5c000018a701423c0b0f50020c36d6cd01c6e00a6d831fc7cb717f95b2cc0b99c05c0000b00314e02847801061b6b6680e04a63c1771f2fe7d00b82500000c5380a11e0587a801061b6b6680e3700536c18fe3e5b8fa4ad, 0x3700baa0edd2ddc7b8f9672d263e57d12dea62096379c2a05c7730c33954e6418704a0001281400629c0508f02c3d70a001061b6b6680e3700ba94b762ddc7860d12e3e59f0d61502fbd4b4aa625ac32578eeaa6670c3cc8, 0x629c0508f02c3d400830db5b34071b8028095348172580bb6c18fe3e5ba569982ff2c81280002800c5380a11e0587ae140020c36d6cd3714a5bb512e3dbd4b3aa605c0001281400629c0508f02c3d70a001061b6b6680e, 0x3700380508f02c3d70a02506b4a5bb51205c5bb8f6f5054de78f967d623b8b4850246bfa57a4d0858969d0135bab5e278010000040183004a18c0ba6914e028478161ebb6b6680e3700536c18fe3e5b8fa4ad9666701a800, 0xcad372210fb02c0000096e2fc5a657a4b2280c0042d60140c40a1743c802800006e4c05000006dc202800006056010006305fc00c01800006b9f1ee6500800c002942be010002c919600c000010080505380345a0c366eda, 0xaa00ac0016e02405f66ad602868e58014000004b717e2d32be559146460280b02b34c02800001c2a5f88a0041f3b75766cd27646157025d638f415452c2c61e8e82b0000070ae1a0a08fceb550a3a704e168a5fc09400151, 0x1260d6648e867d7881c0005922401a8007c892d281feabe050000012fc450020f9dbabb0b716995eb4c052f50284a64a02bc1c0c0040312e856cd802e1e83457f3b84d62b66400a0000af073c1aa0368f192705c00366918, 0x252450020f9dbabb0b74afa710ecb7a4ade2054185030dc0b92e041000004bf1140083e76eaec2dcadc7a0d11e583b050305fcee13d2c4444b9e09844081ac4282950fae8a0223d0c32ec0a4af0dd0ecb78d543697059195, 0x25f8051140083e76eaec0840c00a60e0705ba5d5382a892b5885004a4646d0ee0ac0000096e1f25f88a6cd08246378c33084000033ce0820000080a2fc450020f9dbabb094838082b4e4a02e0700000097e0140e25d154, 0x4b717e228028d0caf44a0200f016010000d0830011b04040000023e76e97e2280117600a07185421030024050372bd1d5c236da600ac3d0688f27709e8226b1bfaa542bba2aa61600500057e9f82c000592c842b800, 0x2132de8318d3c8b217a812252950d844b015542629e31b449c05000c143c87a0405fd47470b0daa60280016e1f3b740423622e59deb80a060b5953d720100000097e2280107cedd5d8b4cb703c6fdbc698d6f2d25a0ac00a, 0xc6f0031800cbab3c3180018cff42b0000020108a2365a65bb6ed31495ac42823f3ad5412a61a04a9581f9ec07e000b4c3b2a940c0ae3d7709286d0d1a620e0000011f3b748b83054e8d80211447cb5b073d75a65f97616e, 0x3c78288b80f0e8464280b106eb11113be98c0dc000012fc450020f9dbabb02b6b224206dd41275fc1691b2d32dcee1cd27ad62848e8850d6e18ea2072b6a8e780bc42843515c3950c41d0006bc2563b97e6ded501c8002fd, 0x104464393b8d620cd4a890ce6ed44711ab70bbd7d0370000041a874b7023b3288f1036e6ec0a51200014a71911e0004e8a3b90238000012fc450280b1d620d5cc07410400164afb0e8000008988105f88a0041f3b757660e, 0x23e76e9177ae8d8bf114008bb30500a8760dc790f41a2101113b15fcee2819cc47ae5dd100a0000040216e2fc4507cedd5d88d9699177ae0281c03047c5a5f80268767f953e0ac1c0201f8983c70209385a620fa41bc1b, 0x152ac2837000004bf1140083e76eaec0105b91b1175a6f5c0503c6fdbc41fcb92d2560aa037d638f646b270b4fa0448821200ac94af3c2a028002544ab85448000cbd248410000020108a236078140129d64a80ac1b800, 0xc2162a88250320015fe3a04a00000eddc7a5f8051140083e5763b81a32e86d15404a44c0448dc34b170a9682dc92a7cbd786616a5ca597d0224bac04056759799871622096222273ab9d808610ae064c2cbb9920dd4d819, 0x2535428eecb04a0000097e014450020f9dbabb1dc0d19740649482b2a7b2c0c8000025f8051140083e76eaec7703465d1682dc928aa63d1b53e5ebc330112342d4b94b2fa044975808c9f0a81938254ceb087162b1173b01, 0xcc0176f49a74d5320258003c63689383f0000040517e2280107cedd5d80231ec8d770c9c2d0d18092e8aa0da0320970a837c2c706a81d6162b11112e70c2176648190000070560edbb474259d6cd82c45b8b5c1a0dc00001, 0xc141001860e0a01f4bf6160ba0c449835c1acf87eced06200000e1543512d1e97e2293e5ebaa70673f6f48314d42b7908310000af076dd2a80fe8e84b0960030b0152a80af056b1dbb5427c8f21a20cd622e76021854ad54, 0x33ac42807d8087588a0041f3b75760082dc0af0760a0972e8790f41a21016222273ab9d80c1308864030afe52a44a5dd54cc0b191e831a3a24c1a995c1acf87ede21603a01880000234758a95cc03c9ceae72243d0c8044, 0x6a0cc001c1d978541a800003b37050d1d62a573023d4f43c973912246180308f4320112098405fd8382807d2ddb768e89306a65706b45b6b6f4420fde03b28582fca143a33284b0660081a033000aff4e84b000004bf00a, 0x481980188000024500215403d1d68ee0e07e064000011f3b74bf114008bb005019d621411f9d60620ccaa0822a74770703f0140001aecbd158697f1c210400000eb10a01f6024bad9a3d0688f2d1ea55622e70c39825d833, 0x1219cdee8217aa9fd3ee180620031eafe91b158be96e58888973b0178904c309b9aa2ef8bae05120380bcb88759a1b3d0b74ff6b44800070b8ec9083d5016b848000480a5f45053534875622e76021845ad51066001dc295, 0x1f3b740516722e684bf114008140eb01906215221225a7b2f4078f21fec9c160310000076e80a2ce140eb4fa1f20108a46952d85418819c341f5f9117342020bf0d197b01512a4b7d00cf1ec8d64e9297f21d58a9e13ced9, 0x1b40dc188005ce18580ac4d62ee068a4a64f8f4d0cbd80a92d3c21d1295474703e1280035896e588b9d80861aa2ef81f1751280030d6b1c7abfb39bdd042f553fa41c30240000012fc450024752a83fe214bd44a0cc00001, 0xdba4523a83101459e349a10105fb1ec8d7700a9250d18dca5b0d61558a24018037d82368d12c206e001dc0d103c984480000023e76e804228028b3c6922e6840417e063ac71ec8d64e0a82d46e7e4a5b0a833120250aa01e, 0x6e0ce21327a7a1642c8002a84630760a13078c3585a80a0dc000010623e76e804228028b3c6922e5fa3a837d621403e9d67e53e80ced9056a584c4051203c80c800c2a0ad6239d5cec0430827aa97f5ba0900000047c804, 0x2ce45cd08080620642c8901280aceb1290347730d61551eb140c800003b747c80a34259c8b8191200202c9540625f88a60a0601af60cbdaa089528129392250000012a85f88a033884c9c29d3d05803c48000002550bf114, 0x118164000010320c47cedd01459c8b9a10105f88a1540b22401ae0a0601af60cbdaa0895281293920d4000012a9b747c80a34259c8b890de20678f20ec358580402bc16759629dc06a0004103576214c188000023e76e80a, 0x8ea45cbf553b362517f26b04a3684c1e380a1684a800d158f5230940000055eaf2b3623000001010028b38f9dba0108a46903385818859061b04bf0122baaf475708db754d30082000004eb1293b9868092c557bc2d79244, 0x3c4637882b04b2d0eb61a58a770040000023e4026dd2280d63a819063858051678d202305059104a58462c85ea2557c81a0a0c3758d5077034441000002028b38f9dba0108a4690100670b0310b22094b08c5eab2307035, 0x3b4ec4ee61a30e064f03f90ccb1580ac45e75441295232483cfe825000004043c33b45f88a0048eb3e48316898a094000012fc450024b2da841a3a819000b25cf80a0000048a004dba3e40400a2ce0670b03106b1d44171e, 0xdea461f6883b76094a91a120c0cc8b8190000048c6f52fc4500237e2f04db34025000004eb01a253854c3850d63868ee0082fc450023c34947680cac504a0f0b620f032000009d6162021e1ae70a1ac41524a2538540d087, 0x565f88a550acfbd412800002020bf1d625206b361dc0a02c70d6155fc21f3f686d62b1173c1310202a121877125f5dc456cd4064b3c099640d162cd995bb780c800002758286b1054c9c0d129c2a61c43af30105f88a019, 0x10066970042280941e20f5878576702b8f1b6819b1f42d86962c8dd628fd0b80e2fccd8ee07d1ab01a023f371ce496239d602f102e912c315519ca1f1411e5c44a616e2d702835000004bf1146fc4db7ba3406600000819, 0x2f5c12ece0320af6d00e2fc0119b008a5c4501e20f587869629dc0fa0cc6ac06808fce46eb147f8563c31f73c85c1ae737baae1e285dcf40d0e7082a3c284460b7c120d40038c17023000322994208002b643c17400001, 0xd621f491bf3066356031ec06a4d82e8547ae116cba97b8f6ecd48af980fa5360eb45a094000012280109b4ab8eb3f5cf05d0000040c808a5c0108a02507883d61e1a58b237676da067855891dc3d80ae3c03573d3e41a800, 0x57a982a9835000004a916722e064186c1342020bf11444a9435c15d2144a65852e586094000012fc45002019056094a916734241a3a917120064000010320ac0452e2fc45002025db5b381e00e66c83d61e1ac2ab16469dc, 0xc2a21f58bb10ae61d9382abfa0a6590d6a5a781251db0cafe414800002064181a1d820949b138d70094000010320c3609a12ce548bf1140091a48b8252db303840eadb60d4eb1290b206b0a98704a000008190114b961812, 0x10e9ac174ba8f055017000d79638438000027589481a3b986b0aac530f2c8410000024d8128190605f88a0045d7ae0f9c3731a5d1f229995e0d4eb129035854091877f81640000104a0670560e0107589481a3b814058e1a, 0x2fc4500261a024af6a9a454af2b562f0b91b59b58aa72460d4ffaec1a278ea802e000004128190618380417e2280109b0598765be35a4886e83cff9e71054b961e1a024b155ef0b5e48e2469dc3d954eb3520d62a9d1fa1c, 0x95a0d40000104a064180082fd4b8172c35c85fe56a0f06a5d27021b0b2b217a88724ebf870d5399063017000003234ee1ec1c2be6a98870000055ea57aa6164000012fc4514cd725d65bc1a8000020229702e04a0641860e, 0x95ab0c092bde1754d22d66ad6a9c0c80006a0a42c8875ea0d4000010320c01482e1d44280452e04a5f88a00424ebf81aac32ff2b5078595a6b217abf01c25a6a9cb73186c26403500000404029a5c0940c97ec3404962859, 0xd632252007d47e48f456add5614dd102c0a4146020e4d1ea4d4002e5f8495cb6617360d80e5e08a6ddc9b60edde8f23c029001af2fc02e0014be7f1c605200001a544ad86812800002020bf01906009414d2e05c42892035, 0x98101822e8ad5a14c7529ab8fa3c288af0a20015fe190a2000008042290dc2747b27a0d4000010320c40417e2a65e25d51ddb40cc16000002064188082fc450022bd471c2e9052fb52e7922ac3acc0a70d61558b234ee1ec, 0xc201601a800592cb028800002e7b779ff06b2ad12b7b2fc450024376fc066469dc3d9ac4918e40a2f5ce9cfdde20561e835000004bf07d80806404114008e7b779ff86edf9e1ef15990f42705c68e5a3614951aa17520297, 0x620227e5a73061600a9a791b3a165059000004bf1149750f47a0d149414b5887d0a0160006bcd2c148000012fc45377b7e9f9b68b44ba0a2000008295eab200c808c35854090170580d493ac55956a57c850163ac428b27, 0x73c0641aeca9280c4bf114008970ff86886e147050582a92ea1e8f20801000060ac1c0d561819d9438c14af55900c404059130162381e324eb2986da90b00002ece50b0160000da02b8f42e800c140d561819d940a57aac8, 0x2fc0a5642f506b251618400598381825c0d0144aa4ba9ca3c8789db7620a400001c158380c8310104500251d130144ee1e30fafcc2880024eb2986da90a20000081906bb2818914008e7820030dde1449b23c8f010000001, 0x162b9e09ac4cfd0930d27f0346430a98758ae742811322415e7500ad625f5dc4562f3a1a74b590580d602034152450021789ca0cc900400660035e5980800036d1689740d400003cfd86afd2d58537819d82c0000040c808, 0x2fc450024ad0527589481acd8770280b1c35854c867ed0cb142d6b1226b11ceae782615cc380a849010bebb88ac44a7527f2f33a4548346b20b01a8332a8369e18402400a4000030025f80c8250112b4149293ad9b0ee05a, 0x10064128293420cc186c10805b6607084b83ab6d81257bc2d3052f010000008302fc45112c944a0724200000020a4d09672a4064128082fc45002106058f0c8c4751200cc00001228010ed6f18ea0b00000100606412808, 0xc183708b97e2280100caecd9adf814cbd2d20b0b79d32dc4a561da708000000804228022a360c57bc2d79566066000aa1688980a400001ddd8306e1170485f88a1a10320c00f4bdd9bb38b6019000687608ef0320000097e, 0x660000097e228010046ee1b80657660c22f5181202c6fdb3414cbd84e5bcb49d32dcdeeb2033590bd42061ac2a14562c8d3b81f4eb2f980afc9fa03a534a5d4ed9b0800000080803369e729d630e06828800002020126ee, 0xb2e1440000100610019812011bbb060dc008452a32963f64a67d2c35eab230560e2fc0657626b1281450724ad62a8123597d56e4c288002a836a2653002a92828800002020200304c5bbb060d757bc2c620335ad2e29a18d, 0xdc988200000025f88a004011bb86e0195d98308b82408183818262066b217a8120d01457c81a0a063358bb80544f229033000004046eec18100198122520108a54652d3e97ae0ac1c5f86e0195d966c28d96595234f1aa0, 0x2fc45002008c1837377117032bb0198406fdb3420cf955c020000010800cc046eec183708b804229518120300249895eaf20dc6f2b36c5080000008332fc45002008ddc3700caecc1845ea3024252a5a7d1fb3bdb4ab2830, 0xd6241c4b850246a56741000fa1ab3014f7e903524d6b0379e998673c64b1173b010de502ac81b00000f58850ccbaa33f68619ca39c4eae9e9ac80da2bcd4cc6c781b001af24f0400000188291f8660cc006c21de06400001, 0x6068b4160045d9b341998f0494c6a361ac2a05c6babd276bc8fa1a6036570d89f390b3a0151472004987756b31c05c0000300398981a2d1aaf78bf1140080236c6c7ddcbb30611704863e606b84c69f0758407703b9cd27a, 0x2469dff97f28c0b2744521f40b0002969960b0000010084510a8086085f95eaf23e8bd80d8000025f88a004011b6363eee5d98308bd4631e0b366841084aba5701752d32c0b8000025fb77008d8f8308bed8228df86a819, 0x2fc45002008db1b1f772ecc1845ea302431e0fc160157700a9250d1a62f790acb03fc5bc0dac85ea048d393c0d12140d8000025f88a004011b6363eee5d805f0703f2a98308b8240609883760aa8c356578ef2b67cc0dac8]
private def sub_c_0_9 : List Nat := [0xc805c00003002023638042285fb6c2ec495ac42807d7e582b070f20d63447a2c473ab9d8092352a1107e86583a627068744e6f2d7e04008200164dcc08000000eb10a01f41d26780ba28688520580000081706098b0560e, 0x6f679e9981b0000040b80831fb1f6c17e22801350cad5d85b821030608050374afe11b6e1d96f9fe0500000101063f63ed82fc4500260cddc0908baec02f828182620dc06e6c24ad621403e82c0832f602c3b2de7fa58407, 0x780e2427a5d8fe14400001d621411b0042291b3593a8668ecb3284d084f74e9051000004019140083b76f47e08400000a360084511f2d301063d5381b7bd0edf81098d806c0000154ef5d1b0042288f8043045a663d24506, 0x49460f588150a01f5f4c110a29e83912352a1cca784fd64ea19a3b2cca1369447e192f10a5e1f1a80142b80000200d1b0042291b14239b754e2427a5d8fe13c0000100692b58a36008452360c6724e3978851508e5209bb4, 0x7507719a3b20fb995f484d084f74e9058000004020300280236381b22e7fdcf11446c8f96998f7e11ef6ee0edb05f82bcd807e0565cbb81a215c000010608d8046c703645cff8042288f96998f7e11b0ba39e8f6c129997e, 0x73db751b0042288f9822d331e5f9f85338d85d02bd6c0b092b588500fafa4320514f41c9fea9583653c27eb2750cd1d966508c136e40570000041801446c0236381b22e7fc021148d85d1cf6dd2fd5b281a4a01eff42b6b2, 0xd078c9186b1f41b09fc9b55a5cdffc0f01e827593a87f6cd1d90bdccb870230c3144302945ef1461a0006bcafc1ac000030023857cadba681a0000010084510a8086085f95e9f48c4bd82c8000020c00a008d8e06c8b9ff, 0x5a60940bed82fc15dbdc6b0b2b217a8121c25fe4d5419641a29f5789b03440abb8024000018010606c30b0042280236381b22e7fcf994673c8d9bdc6b9345fc70a15dba8f98260ac1c63f6c17e495ac42807d7ccfd040045, 0xc14b4c1281731fb60bf0122de920ff5066f6fc2998380b1360c1a4ad62ac02807d7d21453d3fd246a560d873cc053d1e84f98bac9d421b668ecb0ae6535c1370e52819204800001006050046c706006c8bb9edba0108a236, 0x401a360600236381b22e7fc0211447cb4cc7b9e2fdb621e9548f0dedf846c918055dc48d2fb838c19205999b058e7e522b11d8ae778904e121ce0851e55881700000418014011b1c0d9173fee7b6ea360084511f304, 0x20108a01446cb4c0418fd8fb60bf60e0608f80d91773c7fc0943d9185502e8158f0ee1bdbf08d85d00bcb91e40e03eacc7d20e40900000200d73c13788b10bf008d8fb608a43d2a801336050cfce86120e0dbc9ce3c838, 0x24050bf114008fd1f443b084001bdcb9072001ef3e4a620e0000010b41f4ee0140000040418fd8fb60bf1140080511b2d3024df81e038de34c4b74d82a85a0098120000040901446c02363ed82fc450022ec0b9bbc1c000, 0x48a37b008f78092c3c34b14ee07d7e85f8046d8d8ef9a46eb171d856a316e104c49c946b7af404b7ad331eb111139d6021bc8944aab2b4563075992d9db50a80a37942b8005cf04c5604d7121440029440c13400001, 0xcfd9e83eba879f0183804676d4982c85a000e302c8590019a7398b86d30b42c800645af82c00000200c0211401063d69d317bcdee3596ea8c04812d3e58786962c8d3b9ac43ea3f246fd02be737baf14230ed39db7a3e057, 0x7af9fb3d389d5612f593a83a21197ed2671777c346fc24eb172707fda55e1b0c9a48185435800d795e834000002b9e098042291ac0418f728e6dc48478fb49da2b6a0ea174000012def780418f2fd9cc588d45081e410858, 0x602b9dcea22588f5cb78120df306ac85b808175d43880d60682807fd6244db09430e81d42b800006004bf008db1b1c8a37ed9bbc40254631eb4e9896e9625a02b8127bcdee3585a5ce8896216f0df3042dc0410075a09bb1, 0x6b3f42e800003bc766808db1b1cbf1146fc63e98c330480d42d800003bc766808db1b1cbf1146fc0480a18f008b4c2bd317bcdedfa057000004046d8d8e5f88a37ed9a0116998fde34c5ef37b8d7518b74b12d015c2d3c4, 0x8e51cdb8908f1f693b45174daa0e87300000573c1373a5f88a008db1b1c090147cc0100d66c3b81403fe7ed6244dc4bb88ace8c89143d64a885a94e83a1ac3a5b90d800164b0b0d600000808db1b1cbf1146fc63c1224b, 0xdf306ac86c1001cf593a83a21f408afd764e203f84624f4983438b0b4000018012fc450046d8d8e0480a3e6100f11d898fd64ea0e88115faec9c4046a4ce2f7e5e4c9cd9edcde80d61f4000015cf04c21012028020c7914, 0x736e241ede5a4e27c3600000200cbf114011b6363812028f984029ac9d93de22c431fac9d401178cbf5d938888b78e9309d0d8000018012dc8d80418f0700e42117e229b6363812028f986acfd7ae16962222762b9d80bc4, 0x5cec0437d590ae0000097e2280236c6c7024051f318f0d99cc6a2840f20842c070cfd9e9d46df76c1fc2c873bc74984e86c000e305b073000004bf114011b6363812028f984018f588b9d80c130df5645aa9ac9d93c36394, 0xe0378c4ee0435d39561e1a672b170c48d0b6dd14b85d0b6002a539ca1a174002943c216c000501620f9622e76021beac85a0000040418fdb1b1cbf1146fdb3778838072108090140ae8d82d85d0b45a20286c0a02c41f2c4, 0xe60f7895e50e82b04f87db6f818a19ae8813959bdf28a97b562b5f7257b882082000afd3407d001af31c87300000c0097e2280236c6c7024051f308053593b27ddddf8f1173bb122e553593a83a28497eb88bcb6f5c586b, 0xe02c29f189db6d810a19ae4f510672b38587156f9902672ec30c1030b40000097e2280236c6c7024051f318f07210a98954c1845e0285a1012f4025462dcb111139d5cec060986fab2ef81f29ac9d93eee85b728e6dd5389, 0xc34ce19cac58ab861d81030e0000018012a85f8046c7c1845e5e812029014c7d312dc0e421114db0f982d080104e2b398d4570a103cac00424c82c070cfd9eb593a8dbe1e1d4bb605e1fc43335428166eea9abcb6f6f1afa, 0xba16c00003002550bf4bd01063e9896e0721088a6d8d8e0480a3e67159cc6a2b85081e5600212641603867ecf5ac9d46df0f0ea5db02f0fe2199aa140b37754d3a3bcb6f6f1afa52fc05853e313b6dabc604286b0cd7441, 0x97a0480a405008452a318fa625b81c842db0f9840070588889cebb15cec05e24130df565df29a0b7939ca39b754e2727e7e0aa1cc5d5dd746e23895e552e1d05609f0fb5e2dbe0658650cd761a880b159bb92c311510f904, 0xb400000808db0450026cd0ae5502d0245a6f042b80000215f77954011b636397e228dfb66ef1072108090147cc63e9896e2f18308bc050b416c0d0501621ff58ac45cec0437ba3ab22d42d000002168aa17e011b1f06117, 0xbd14985b85a000e3033867000004bf114011b6363812028f98c7b7e0ae011766ef7e6d1dcf43d2d13f59b0d580db77774786f69382d0807aeb11ceae760219aac848141266f39120cae482e8000a02c4242c45cec0433559, 0x7ba2c46a2840f216033e7a100ea36fbcf0fe11a93273df97a327077b72174000010ae010bf114011b6363aecddf0f4b4336024051a3b7e1ab019cf4786f663e7ebf3dbbbb9f324e0b42002ee731a8a1033e7a750ed8508ca, 0xa4e1f4000010065f88a008db1b1c090147cc20180ac4bbfbf03864eb738857ebc0e24a4c5fbcbb6e1003c000b6b7819d8700000040185a0ae010bf114011b6363aecddf0f4b4336024051a3b7e1ab018c7b9e9fafcdf3673, 0x60480a057228010bf008db1b1d766ef7e617573866788c05d8b9d444b102d18f6fce7a1e9689faf5d9b3471ab019f32f122444f30c990a02a050051982b443c06591a1f732bcb08c2dce75261040019a081d64ed0238b9, 0xca427af46510d793adc85d000004bf114011b6363812028f984139224e1fc2b8045d9bbdf98650bab9c33222588168c7b7e73d0f4b44fd7aecd9a38d580c200436fcbce6e7270a00a36e66087868a21c006bc92e21800001, 0x16a53b0406b13d6e77e64e0900000085a01063cbf114009b63638575d9bbdbf39e87a5a27ebd766c0480a3471ab019f985c7cc175622225cf04c3308272449c3287f10f9b02867ed62121c4bb864f15a424c1c11ac86b2a2, 0xfe2d6f38a00a33043c5b968a120000015cf04dcea225881742d00831e5f88a004db1b1c2baecddedf9cf43d2d13f5ebb36024051a38d580cfcc2e6dd7cc06b361dc0a01ff3f6b1226121c4bb864f159d1912983ac86b2a2, 0xb80444087dd64ed02a85009000001bc4602ec56204b79673939b88a4c1182e000002b9d112c40ba1680418f2fc450026d8d8e15d766ef6fce7a1e9689faf5d9b012028d1c6ac067e7b75f304810021b7e06837393893a9a, 0x6fc15d7643d73dbbcb43f368ecd86acfd80c168246737ba2c46a2840f21604067a751b7de787f08d4993988cdf97a327077b72120000010b415c0217e2280236c6c75d9bbe1e96866c0480a3476fc3560318f73d3f5f9848, 0x31fb1f6c17e228011cf3de5d8345dc123074196b405a00000c240f258983b050b5c1a9cde36b2768b9e09c240aa1cd80bcb5aa261d89bf01063deb87d08ee79ef5b008260c2b80000200cbf114011b6363812028f98c7804, 0x83836cfe0c036b55398a08492ecdeb4508200000803091838793b137e8896260a01063f63ed82fc4504c0b5c1a9cdd60570b53f41d5cd7710f468857000004018481e4b130760a16b83539bc6d64ed173c138481544c008, 0x72f8347eb9d225829dc66047a3d0c8044c1c6fc0403060863f6c39e7bd0ee788e831339c1305a00000401848c14345dc0f276273111397cc08f758e0e37eb9e09b015880c0bf114011b6363812028f98c7cfd73cf7ab40fd, 0xabd5e037ad6a6610400001006120792e773aec4e6222024053071bf2280102bbf31a2e5c8960a7719811e84483a3d0c84130100c18218fdb01041f89332b8347e85a1643a273edd04c62413000006120792e7762731110d1, 0x985394ccc03533c5be90eba3884260007201302600000200c2460a024053070f27626fc8a0040aefcc68bb8398889cbe601e8e742241d0e809822dc74da92deba3d5cf04d80ac40100c18218f126657068841fad8161c9a, 0xaefcc688f4088ee1cbe603210751e87404c5bdeba4b08b71d36841098b5539bc6848f2ce93b408ebf29384073c6241300000371d73b9d224c05620080900c18260a024050c797e228013068fd6c1578379097e14cdfaad6, 0x1063f6397e22801049a731aa74a0310946c06e34a3e73cfc20f04f08a0000084244a120180120280236397e73d0ee0301b22e10400003002123070f27626fce62e7826c05cea22589828bf114011b6363812028f98c7804, 0xd8fb60bf11400809820c1b16b83539bac08a0eae6bb887a34413000006004240f2c140480a00404d839d89bf08306c5ae0d1301091297e1ab01822b361a211400001006ee01304244adec2460e1e4ec4dfae78260c009014, 0x2845002048c1c770286b17704800d026011b1f6c17e87a1386d03908a0000080309182b07012028450020f2588ec573c1337e09b36050cfdac6123b84e634706bf316a09800001006123070f27626fd112c4c140480a008, 0x841316a8b71351f21f09d08a000008030240508a004091838ee050d62ee09002608a0fc1c84201063c1c456162b9e09e6ccfce14be979712ea162424102f130517edb1b1df360da4c2d42309d9fb0f8b589a09800000812, 0x16b0140d91708a0000080304c123070120280236397e2280116a8b71350151ca360980000080308a0480a114008123071dc0a1ac5dc1208ac2c573c13cd99f9c297d2f2e25d42c4848f101317e011b6363be631e0fc1c838, 0x209824012028010210418360e44c05a0001230560d6ce04961e1abf57f562b397256f163b6fb7e15c0000104c1201860ac1c0480a008d8e5f88a004cd8770280b1cfdac5622e778904dc4c242faee1d412008bbcc2660d, 0xd62e3978bc00b81182e838a4c170000015fb2375892325012307012028450f1d690ba00000c8d04c1230560e0240500418f2fc4500205c7e678c1c8389fa9201605c0000b00a82c0000982460a01063c4c03a0713f42e000, 0x24051f30800b41709387fd50a4c3186813b6d2ef45967393af5db96817d1addf76b578adbb3a0b800000803d50098240120285fade6de0d02606d4050d00001300831e0e29306800016822e7a7659f81300831f235c902e, 0xc15835b3e0e2fc450046d8d8e0480a3e631e01093865241aa1f9bb8d62a547eb2b5ce18c4e878b6899f6f082000118650680f0001a954ab401a0000010240500204183618c000030021173d048c15835b397e2280236c6c7, 0xdb1b1c090147cc63c4e846b697785e08416a0e83c07800000401b39c341141739291bac5c72f178017491928091829b3812028020c797e228011f98fd714b121241ddbcce8160e59fb12c4200000200c2e045cf4ecb55848, 0x1200418f08218e9309805c0000085ccfc12306845c140480a17e105235c902ed62e3978bc00ba1e02106344a2d41d38a1aa3f60301702e000008451059f81739291bac5c72f17801742e67a7641230560d6ce5f88a008, 0x11b6363812028f9a204c11401e0000017c81042460ac1ad9c229d604c5f88a008db1b1c090147cc63ddb0a1bc56dc3933aa481c8002b64321c80065b3561740000108a0982460e024050bf114008261f991907e1ca02841, 0xa7db7417000cfc05dd4284712b9e0981700000401845cf41230560d6ce09b07012028020c7ec7db05f88a0040b805ede02e083499cf43b7c8bb2ac24adbdac65e85d0e4b9c7ea95240e483c0b583ab440b800002b10bf114, 0x6182b0717e2280236c6c7024051f3004c1ad9c2b817ce6b11113b15cec05e241316b075c43f3750739ca389736f2c2a8735f9c4a1607f0e806c47db905c2b07ec4052ab449039202e00000826011b1c8a00446c0948bd46, 0x588c05d89ce796c55113ac04d8280418fdb05f8123e44972ea7edcd08200000a845cf04dc4e7e09005d6a8450605f88a008db1b1c090147cc63c0223603623d69a3e22e6f5cf1ff085079bd84f7e00b80000300211413048, 0x24051f318fab36d85005700000401ba805c1230704502ea1162301762739e5b15024050bf0420b418d1298380c354210000039f8bf114011b6363812028f98dedb5b7a109a4a2585e13c00001006ea017048c1c1140ba84, 0x8010b073153ac09b050576cf7899edfba4a16961831a6010000003002098bf3a805c0480a28409182b0704502eb1180bb139cf2d8a8420ae2d602914008fcd73a224943f40a8781aa16800001602b101317e2280236c6c7, 0xc1c1140ba84588c05d89ce796c55113ac04d8280901401063cbf5cd80b2f4c1c3ba621b01700000200c240175aaea1423b139cb9e09b8908ab1180bcb5f80b8bf114011b6363812028f99ca3b40aa1cf8907f0e96e027b45, 0x1063c2460e08a05dd4284588c05d89ce796c54132d50840b8278380b4b9e09b892fc4536c6c7024051f31bd72875aac8a0bc215d9e52505c0014a2180ae001422e7826e25ca3b4a4f3f42384f00000401841084ea017048, 0xc14d9e0ea5b0836e84edd2ba031c20800091829b3de2024b459f392be57b562acb6b6d0aa0ac808291420800a9560420800508b9de2413710e273f0400000042460a024050023a85081042002e6ce2d60e82e00000401841, 0x46c096a32d347214420de198c0feacb7117d0e012800006004bf114011b6363812028f98240175aa11417040d64bf6daae7826b1090c2404cf11c460e16e2699a3b2008ec4e8b8346c8e428edda8c0c00d8250c61af55880, 0xc62691b01b0feb4d1f11773c7fc3b80213a23ae43f527cfc23e37b0040000080309005d6a84505c103592fdb7b6d59a3b224209b0717e2280236c6c7024051f318f008b11113b15cec05e2413848745c40b7706fcc3189a, 0x2a80981817e2280236c6c7024051f300446c06f6f54622ee55f1877b696d56a804000004018260900c30717e2280236c6c7024051f318f008114400175aa0b8206b2242cd17edb504b9cdee8d40f2084178b7707b7d853f3, 0x8260461204b77c849c460d099bbb79cc649413758db57b6008000012fc02363ed8228008aa43d04c12307012028e2b398b10421600238b06f2eb06eee04816d250561fbac5c7004000004018020918299a858570f773980f, 0x86ef9a1f0a906993e24a560e0cec28c38bc21a80a0436b805000390184050002943e204800004c9c044000040020800400000576802000002450bf008db1b1c2460ec140980115401f0f7593a824201162222762b9d80bc4, 0xddcc0573b9d5882dc9041d836fcec202728663d275590de05c00004002008040110079f840ae7826e24056b25fa77180bdbd62ee22b66a1b0609cf152dbbaad2dba8764b12126de762744dd3c4c1d828185c35aa2dcffb67, 0x200c089ba602b9e09e7e713ac9edeb177036162424dbd7717e9dc8aca8969913dbbbb840eab4b6ea1d90127627440a6ef02fbf10281b0761d635369de35000a000011bbf6eeee83afcdb4ef1a8006c00008ddee78a96dd, 0x788e763cef10fdbcec20392d063dfa4fd08c06c002c932c05c000010060080439e2a59f840eab5cf04d62424dbce25d46b20146e9e23015faf6cc101ad62ee06c014b816d2de6ef8f2a7d1e6f1072f99fa09d02800002002, 0x73c54b6e881d5696eee389750ecb5900a02e6e9d89cc73a88ade01b328363733b872e8dc890f79b6438101e608c06c0043404008000420d23a15c787639a24919020000008045bcddee78a96ddddcb9e09e7e712ea040bb2, 0x72e8dc890f79b6094175c808d06c1003b7d41d5b482e00009c3ab696c6faae582e00002173c13cfce25d4081764abc1d82683ad8c13800a94e7284826001bbdcf50389c09400002006004020085cf04d6267e849b780a6ed, 0x8279f9c4ba8102ec9cec6aa07bc43f046066fd01b800011bbcb403bde6fcf7882f000008018010080200dae7826b133f424dbc05376eef73c54b6e881d5696eee389750ecb5900a02e6e9d89cc73a888ca0db1b1b98ffbb8, 0x2044041ba5cf04f3f389750205d92c4849b780a6ed0360b817eef73c54b55a5b014f101b91046fb9a46bb88ad9a820bf38f02dc9b6fc7cd0f8548370000080439e2a4f11cea3cde21f9f343e066275fa041000008042e7, 0x26c06c00003008009cf152cfc20755a5b5cf04dc4ba8764b12126de0146e9e239d029bb77781b05c0bc1bc7c26c1077887e06605000004022004046ab374fce350b72208df7e6e691aee22b3e6cd42a61f04100000c01004, 0x3783ae0273028000010030020100467e103aac0a0ff73c54b6ea5b5cf04d62424dbd771c4ba8765ac805017374ec4e63c473a88b66eda0366506c6e6770e5d1b9121ee1d681cdb1e043ade02008c06c003a83751e63c041, 0x7d10ec170008f91221d82e000010008020060200a67e103aad2dae7826b12126debb8e25d43b2d646e9e230176383b055c3dda3597ebdb034773588887711586c2a24723e6289db24006c00002006b9e09ac4cfd0936f014, 0x788b9dcea2272c449c9127dccf9e218b7066000043f38f22dc178000060080400400206c0a67e103aad2dae7826e25d43b25890936f00a374f11cea3cde21f9f92398ec0e51bc8d77115b3502e221b98170000100b84ebf4, 0x762550d421241709e6fd70b6b6f557f0104d4185bb632de92ee440c08c0cc000030080040401b028b9e09e7e712ea040bb2d56b12126ded64028dd3c46020b8179543b40cf35670d628dc283db4735a47cc5105e00000808, 0xa0411400008b796d173c13cfce25d40817642742341a3cc43821800010abdb40b7b7b06c1bdc86c609c209e7084002a557708200173c13cfce25d4081764df0231e606e00000994dccb9e09e7e712ea040bb2d640280b812, 0x9600173c13cfce25d4081764048240655b8109ef43b7c938206174ae4106bb046705720258000110760d84308540e80bd7084000042e78279f9c4ba8102ecb5900a02e04e13cdf0856d02182021d06822834090001ce54a, 0x54eabc22d6c7d45b8f34e22de0bc00026a0cd8d5e5c8090000210130905a021000d0cb9e09e7e712ea040bb20cab70213de876f92704e1d845d20657208c10800001329b981984b06600025968a0204debaa75b940eb93de, 0x21c1080000245b74eea381066000010030080040d814cfc20755a5b5cf04d62424dbd771c4ba8765ac805017374ec4e630173a888179941b1b99dc39721bac51b9121efa19ed8db0679a82115435084905cdd84f37ede848, 0xba96d5aa02600000505b9224fb9973c13cfce275900a02e550ed4df84eea040bb2024da6de84355e0ec135066c65bd25dc88180dc13000002da6deb9224fb9ab804854e116b63ea2dc79a7116f086000045b40862a41041a, 0x804400808036768aa02fdf80533f081d5696d73c135890936f5dc712ea1d91ba788e4893ee604c10c5523904c00001bb1398b9d110d81eee5c21800002009c9127dcc768aa427084b9e09e7e713ac8050179be099b4a2d, 0x36768aa0145cf04f3f389750205d92c4849b7b5900a374f11808267b660b58bb81b08e45502600000c00808036768aa427028b9e09e7e712ea040bb25890936f1ba788e7419a0b04c44889a950a04551cc3704c00001802, 0x6024411bee691aee22b0d80900b819c757e71e49b1380768d0dd84b000005edaa20900000880400200c0402fdf806c0a67e103aad73c135890936f3897506e9e21543b409888237dccee06c0aa8ecfc85482600000401808, 0x8765bcd09e69b6fa826800a0204debaa75b940eb93de0980000180809609973c13cfce25d4081764b12126de374f10173f38f31a81d82e000008020010060201301b028b9e09ac4cfd0936f5dc712ea040bb2d57ac8dd3c4, 0x4401801010c0573c13cfce27593b8d62f6c19b9d762731113972244377e3a8102ec8050172d00ee0ec186d2182dadbd696136088278bdbc4a1cdcc101bc138005cf04f3f389d640280bb7b44b38884b7c04f72013800, 0x7836021bb8099ac46dbdb04e0000100402200c008080360533f081d5696d73c135890936f5dc713ac805017374ec4e630173a88817efc04c12c171941b010f733b872fac4893db06613013db40842a5ef43b83538887026, 0x30006c00002008004019ba5cf04d80ac4cfce2612081d65b7b55ddc02806c130ffd9bb681391046fb9a46bb88ac360244750664d89c234376050000020060040d826db59f840eab1fe05173c135890936f5dc713ac8dd301, 0x404404014cd823d62301762f11c41ce796bf376eced9aea1ca2e7826e6dc48550e7c483a033444ea80db84374fccb647a1722ff7e5b7b7e438138547cc6b055c3f04e003676dad9a4d89c23437609c002c9326098002bf, 0x400401804010f100a388750e5173c13736e242a873e241d33608f588c05d89ce796bf019eedbb8e101322275406cdd39ddb5b38138d8086ee00c66046e4483a84c17fb74a939e04b6d6decdb08ed341002700001001801, 0x750e240c66046ee748966c588c05d89ce796bf2ee043728e6c2a873e241d1c2026444ea80d88fb7f72c17020b936f5b282000000402008788051c43a8728b9e09b9b71215439f120e86e8101e608e080003de87738817000, 0x319811bb9d2259b162301762739e5afcbb810dca39b0aa1cf8907411e0cf76b8404c889d501b375726de82f0eb0741e82f000da5b290e05db756b04c082abc178009b6314b382e00000401004006361dc2e7826f100a388, 0xe823c19eed708099113aa0366e817b7cb797202159d7d4d8c176dd5ac13020aaf05e00000804010f100a388750e5173c13736e242a873e241d0dd3690eb0741e84200000401004006020100d8770b9e09bc4028e21d4389, 0x710739e5afcdda0bf778201b0ee173c13750e240c66046ee51cd8550e7c483a1bab6afaa0d04506c0d800001004010018201b0ee173c13788051c43a87120633023773a44b362c4602ec4e73cb5f977021b9473615439f12, 0x826e6dc48550e7c483a66c11eb1180bb139cf2d7e033ddb771c2026444ea80d9ba73a36021bb8031980892370400bcaa6ef3b537c1b369b78439be02e08b7256b2a76ca1040c00000800c008020100533608f588c05d8bc4, 0x84e09800002006004088080300533608f588c05d8bc4710739e5afc067bb5112e7826ea1d501b736e25c21ba7e60f45cefc0401523a81e408f9ada0ab3590fc1000026c4e11a1bb04000001001006011e2014710ea1ca2e7, 0x801c043f47d072080000030020100100803009de2014710ea1ca2e7826e6dc48550e7c483a66c11eb1180bb139cf2d7e033dda889d501b374e741023cde21f89e83904d0ecd0a597e91f5f36f313f1dc100005d6b0a3dec2, 0x7e8f98de81400004404154dde769088aadf8fc85582e00000c008040220200101804ef100a388750e5173c13736e242a873e241d33608f588c05d89ce796bf376a2275406cdd39d040553779da84e2a9f9477157bf05cb68, 0x41d1b8178000280631e90c0400000101456406000003004010008085cf04de2301762889621ba0299b1c408f750739ca389754e6de58550e606d7e712dda0cc3a027030082cedb5b7bc048d82e8f48f37893d07209a1d9a1, 0xa2102f7c909e5e836028ac81780000200a2100706182b071fe88e4e08512428d382b52a75160bd256b10a08fdaf0360300b27e80fd648497edc105e00004002495ac78a927218f49c939d0283fa02a520cc0d8006f3, 0x1079b16230191af11c2042796bf03dbb822ab9e5e82444a0d6211522cfb608324a787545f90610860015ff1c084000008040058f43a327db582ae18d608200000964dcd8f41b0000080040144205e3c87a39d0e8112e182f, 0x3a6fd0b74e613e0ba9382e00002000802cd8b1180c8d788e10213cb5f81eddc1150838f7730142d1014418b50866841a8dc0490f422a4a08e00004039602b9d62038a63565fa06f08a000010010101071eee60285a2028b5, 0x6bbddf44422a5b608324aa5afc8b70609e193c4fde505c000008020101071eee60285a20297d0779b16230191af11c2042796bf03dbc65cf04ddc4562f2e15c43a822aaccdcbb18765bcd08351b9bb8123f287adf925039, 0x84ea1c2bc6796bf03d82e2d32acc7843deefa2210891148f125605c0dbcd08bf2a3e27c17000002008040110838f7730142d1014be83bcd8b1180c8d788e10213cb5f81ed73c13771158bcb8522aaccdc84705d2f412225, 0x7118f43a48d77115993814c140a2e18222f6359b3ad3b7d8355138b0840000302805000000808c7bb99dc48d1ec08aae968076000008020101071eee60285a202c8d771158beae7826f1180bb15880ed59e6c708e208a979, 0x1562023beeedba54ac2048000010018010040233f66c588c05d8bc4710739e5afc066484118550e7c483a6b25cf04dcec7a4781f89e83904d0ecd0bf47cc6f4238001b9b1c7c906b0810c0000400600401008762100e8bc4, 0x960015fa66096002a56760900037a9180a811c0001101000c00843028f1180bb15899f8118470919b1c4111df8739bbbcb5f808c000030020233f66c588c05d8bc4710739e5afc5cf04c243fe7e481024000243acb3f66c, 0x9e548b3ed8342079f904ba5afa0b709d9dc05c000010080203a3c4710ec8218147cc0d025835099b7426cf931e13c00006c8c13400008072eca5d24eb080d52cbde31f3f5f452608c1300000204812edbb6a08a63c05829, 0x788e21d96ab08605180ae7588d1296bf20be1841a6dfaa33e43a04f6d45a1339a1b6f6fe5eb4a50b810278000100e76c18f7cc0e2933f413a120000040020201cbc4750e2359017086b9e09b9d4459a9cb11272412093874, 0x8480282184bb6b6f616b4910a121a23f20693e4b4427a4c5a405824a5a0d4b705f34b3b82580001000802001788ea1c46abd6410c0a2e7826c5c0be7009013f0644c05212d33a640e85b82884b0019aed405100001000808, 0x96068ee0500e9ac489bb88ac1202781702e0000103909ce76dad9d55413c1202928602c2284f00002180ae773ab101cb44a5a139f90612875442780002200c04002028f1173c13046e25d43887627477e38bc9e205d92c4, 0x9fa1314c168c19bba3720e0700028f34409600004003c5e9942400000602008bc45cf04c11b89750e21d89d1029bf1c5817b691640b80002200c04004002051e22e782608dc4ba8710ec4e8efc71610c23881764b121200a, 0xa0130b706f0e81ff589137af821d194316b07426000004357066ee0491325e98f1000642684c01b26a65819001af2cf04c0016d01c03800002021847072139d95de67386b6984bdb063df3038100fd29301a3b81183046b, 0x34059e3483e02f6f95101900000c040145cf04de23b158810c11b89848205d41d1764e202383909c05c240387171146ae8e7d0f984f019098d12c24f92dc181eb84f02e0035e58809e0000200101027973b9d31e2021981a, 0x80b574d09060ca214bdc4203242c1313d0320000200101000801ac4081ac9e33c47118f43a6e6771234be814602ec40c8507b645622991db45a00ba33032000008080060931eee691aee22b01476210b6d16806a8cf79c05, 0x118f77348d028c0573bb158809112819085b68b403580b574a9167db06843283e2f70e77b843aa2f0df90610320000200100602001225048b10206b278cf11c463d0e9b99dc48d2fa05180bb10a0f6c8ac45323b68b4035]
private def sub_c_0_10 : List Nat := [0xd64f1973c8d7706e71e874dcd158be81460208f0500900f70c445ce6cf56615c05b7d8365598f0f47e8aa16b716a90b51201355115147c06e098000010118f77348d028c056216880b2f43283e3425a421d596fc08c00001, 0x281041de3d0e9b9a4697d602ec40c8230a0f6e229912d10165ed5d0ca214d09692f610e98c3d02e42c9ea0b3e6064000030040040cbb891a051d883b0460981417b0460000080400402001819788e233f3b1080745c6ac4, 0x5880e5fa06f14099263551db00980000400200c04002588103593c6788e200a0410778f43a6e691a5f580bb10a0f6e229912d1016ae86510a5ec21c2707205e1d10b27a82e3d8230000100080301000962040d64f19e2388, 0x588101c41d103208c1360a05170c445ce2f6d9e02e0db84551c592054551969c2808b0acc78a0aa20640000101008c0c8140820ef1eee691aec4b4405aba1941f17b087bcdf9026230dfa1d46704c0000400284ec0573a22, 0x6bb60b395244a0ba02ae791aee0dcc56826f1180bb1589bde211064948cde1bf22dc18030e4fdf95440c83e16aea0e70e00a0e25e583d5f93c2f2f0104600002003002008040140820ef1e874dcd235dc4562faf1180bb1, 0x826f1180817c42f6f590407123801ece6a4fc04140000038f77302a55d2b95324a04c00000804022008171680838f43a6e67712340a4bd04808c7b03b95dbf024a50346b7258023000020088030020531eee62d01065e824, 0x41071eee691a051d89680465bcd096906a3737702404c5ee1caec6fc928e982821682c9e9f3046000040010465a40a63ddcc6841a8242de37020968ddc09a1cb7e763234bdaec49474cb740508a0fa1d82e5ceee0dcc56, 0xc7b235dc4562f4b1180bcb5f8ddc3da22758e502083b3721d37339dc140c2e180f111702e6b67241016138397e91e013028ab349c3e82450e7fa5d5cb34250561019000008b4cbc97a0a0002e71981bed84f02d209800001, 0x14049d467a47cb4c0a02304d4ea9e3f0212b7a365ca54e2801748e86e028002944500b8003de0db498130005a70ecb7c6ba4cdecdad3c04600011e0e0320640000400200c010085cf04c0cba8712ec4e73aa028f10703a1, 0x6183b5885002a05173c13762e75114052a1b980d96424e651783aa5a68f9c9546cf5aca15912851b7d7eb8bddb70541191c1a849a1ace0dd4d8054ab31e7e83d2a48d6f5d87012000005113c472c14173c13755ac97ee7e, 0x5e543730360358f78a927218b4d1f6b17a4e49113b1826049f82f1036341dfbaa2af7050901900000c0080201006758850028ec70760a074048dfa3dd15aaf730525f80b08a87b7e60480000101000802019c140e803809, 0x36efd53baab8255d0901900008001a2526d83a5e8f2762048df8260a90f40ee8e05e000020010043c9ce8f40881d2e182600000810009060065ef1f42ec7f811c47980428923334860640015006d1ac118000020081860e, 0x52b9813d60a1e43581c5c3076001649160700000085022a48c1b800004080038090332acc79fa0f4a90118288840980c8000020081860e032ded1290905e543730360358f78a92747dac4863d2724fc11fa2282604978c6c, 0x504cd1d42d54258363550116a345cf40ca4c118140000400652582f97b108130280000080080804001c04e0a032650116e6771ac41ba95cc099c1dcbd80a0924a3330940a01e8190018384c065ad00f400001004089dc6b1, 0x3f60bc000020126cc03a1b3424d8a49448a40a000020002065258283280ef734bd0320000080203202403bd761c92f0560e050543730360358f78a9271ddac4863d27248fd1139d78904c092f122406ddff12cc2ea9785c1, 0x1e08c07800006064d096f877838078f204cec40943d37e4da3880f0000080402000e0650d9693430165d0981b809017c3d01f4c65a17f01e0000100113183925065307ac4ee0d547e03d096b2b82bf407800ddc373066ca, 0x500000400f2a98380e89807efcc0c8000060040100f0240573982126416246bb88ad8eee096b02a0000100101008003e0ac1c064b79a12d286c079940440ef733b880b2eb5883a05e0dc3283d9685fc078000320a0b7c3b, 0x9762801d000010080020e95dc1040000201e550048308ea0f89c18d2e8ff0200000413001e83e0003ab841ea88e0d81e8000100800200f2a8038dc12707a369f9e8e2f6ec474aee07400001007288024a493673d12d10c83, 0x100800080201f8381f954c15a280d63de2a49d33eb1218f49c94fd866e75788fe807c4ae1b345fbb7f76ace08000001008008081f400f2a801c181b88e2039cf44b8064253b83a91a771eb3ffd1d01020041588235114c1, 0x73cf9110c0349442758a3f0843183292e8300f8c6974d875a96b10a5bab92488439d0278842ca8e9ad94e83f001af25484300001000802495ac5c938e084e743a0feb86108000010100830738ace60842c0fd71783421000, 0x9f80480001501e5500c8d59faf78140120240001d01204c048000150240e80900004000c0080201f8281f8120599cc109320b1235dc456c77704b5812000008100030100440204001f8381fbe82a801c048309fb0cdffe8e, 0x2402403bd761d18a4d24b02a03caa0191aa0c08482888e634ba6c34c00b2ade81a140a0006c52111d0160001d4fc014000004026313d700e7d0388260000080c81501e550038090252acc79fa0f51315247104d54018eca, 0x358f78a9271dc43169a3ea8d1ab58bd27243451139d826bc40d91277fc49786ed668e2f6f991c1ad0d670b50270ae1400a95663cfd07a2d4a9084d3a8f64280380000401c048127af26a310260504d8a494493604800002, 0x807a3a7ea5f31f2b62600a00000401007044ee358a954f582804ae70703dee1dc26ce02400001010080010070449e81de0ece6350108587163e0c8809000004010040100800a80f2a801c04830c158380c8d502454373036, 0xde20c53b9680152e92f00f0240000080201e0500780054aa4807800002dedef150dcd1e0ca00a000550b46f59fa0240000104003caa01500e650b06e61aa0240524b04d2bc0380000200810007329b980a80f2a85806a809, 0x9fb134b40190007fcf3a0b4354cd87b1da3a0540043b6f60486f012000004bfb7b2dcf78d0a1b0243737702fc168d0b44e5de2b700515589a9781500fd630da5805006ebd57cacab520480021b3425fdbd96e7bd612591da, 0x3fdae49e9242c33fced19b54eabebc028000004ca00fdcd300130008767f8093f002a0989b1440440480021b3430ec6f47354eabd45a342a9bbced6cc3f72d01110104c000d0a1b03208800019dea4622681900074ced6f1, 0x5b874c0eef557d4ec1e04706c048000010240a1f802c96e0996e4473a6543736f5c7aaf8b203c050000c6ec2d826c299adc5acb927282c000049ef16e2fe7f86f00904c0a0ffa0b4345848c6f1a5b474179869680a000009, 0x3b5bc4051552c237007cb206a0c53b83a0005bc1303a074001ef49a7ae5bc186b93fe82d0d1618dc8f01d0007ae5bc9c13d884cbc05036ddf1a41800003c5a37a8290512c818828001c3ebc028000048141366f60b25b826, 0x1bd250121a1437314aa168468054000122def5e4d01526cdeca2458058afa5b9685b8b59725780240000949a7ae5bc1d3f00580565b8265b8b5972447af05401b2af8d80540049a7ae5bdef16e2ff594c311c0500eb60ce5, 0x8000112c472a00d96983f0004e09e90a24851ab52a755ea2e4a83b00002000803496895f20de02b2501216e2fe0ea9f18623876b78adc01458407c059610e75885047e0dc8aad43981962d03a00001a1103a00092d12be4, 0x19f60430000200081204892df200944a3780a9fe0740ec1f80f329b9a5d1672a501480ae43bd2c21ceb10a00dc8aac508010ab530f63b474200002ce54957a8ba14108001da416f0e3991810aabd458400800035e4a0, 0x8a000ed19bc1683a7d186088000008405ac3e409024496f9004a251bc054ff03a0760fc07994dcd2e8b3952928404ef46e9d6a2d8fd6a61e10c00012496f90ff0090748946f49404810021d3e63a76b78adcad51c557840, 0x98a10800006d661000025c4c49b16e2d65c94f81f80061ec741d03b0009736e03a000004090247c889525c9402a7f86f0090740ec1f99401fb9a5d1522ce1007cad608611022842ad4c3d8ed1d0240006f21a41d1cf7897c, 0xd7265007ee697a550b46f57fe0ea98cf9239c3f6a1de0500002139e8960f41e80007a550b450a07a00000a6c4a14ee8509107a65007ee697a0f4000017bc5b8bfeb9aca65007986239b98144bd0500012e2624d9b0b609b0, 0x4b89893625007b858ef4b2da982e9f01ede222cca00fdcd2f41e800002989362508dc54ac26f1e1e5a04883adcd2ea1e80f07a000008044c5c20ca6e33d40e800001025c236d83f0761024d3d72de1092e0ea4d89401403d, 0x411b306bcb82151cd57d6403a461861f332803f732f355d6a6900f3c2d13414000002049287084d9b6c1d83f0805bdebc9a0504d9bd94407bb74219dade2ae4b408b32803f734bd02400298842dea10c0000660e10800001, 0x2dcf781423455eab2b312207665007ee606a35e5c1e72151cc14000468abcd0bde0771cc1e9ff0760011a2ac55e6ccd08de8e7244f38365d097a37a3c07a0009c13d0150f41d800008004d99a17bc378fa16edde76905978, 0x6c02a34a3c086000010120187d0b73dec2a7f86f0090500fc13024666eb98618ba5b2e16e0280000f49eeb988e0d8a81ef9220fc0032f8851ac1b03d000f786f16e3420a306178b09bc40525e97403c140000026ccd09f4, 0x505bd25b6461862c226c2d825d0ad84532803f734bddb5b3934c4c9660a0001f42dcd90c59226191892596f7bc0c1304748f72cd040918981140024b7ae5bdef0260864f4181540151e2601ba088001ef6b988e7fd05950, 0xde7b32c2156055ac4282d40904609e82b0980c505d1d05600239c7b54eabc0e84d09800197c3a5a60d8240008760246f1a17e01151a2af8e7244f3836a6697987ef13a6114001da41674e3d81d08a00001001024030b71f4, 0x7e01151a2af5591ccf3ae89711bc8402b0000080200101e653734ba049bb8096155e60330d1da410ab8e9c3961ec3358d33a400dd6b61658b394228000040061d8091bc7f80900c36668414615c34114123331b2b6762908, 0x2e9b6b58d6a3700dd6e2d658a74e9730c06348026800098f90ff03f098001f81092b06ed9783691f1b15784c0005a37aec20135a1f22dc96e120000020020a00900c876684d99fe1bc0241599401fb9a5d60c1b9bb8120d7, 0x1f213c003bdd1c460270000040100080f329b9a5d1520258557980c3b482157439d621402730c5f2be2b452da84abc2104200154e9003109c0000100100804b0a9945e7b9807848019869cf3e444300c13158a772f61c98d, 0x4004040280240301584809865007ee609a7f86f02680e3bd99cba0841395784f3ce42a3982b000020008020240301402b090130269fe04c03c6f194dcc3be5d407666108272ac55e548b38c45d12e2b52d9210c3e37d2d, 0x3a7bc4158000040040900c0500acb7bd7497189f8109084138ca00f04db98c6ec2d825d25e958a77b0d306dae3c6e11c4b38e842014000213ae63dec22b0cbc27000212e7910cfb61848a3a46f2e8abc7ccb7ac8b7021000, 0x97a550b46f534d0ce7c8e7d020280039e4433ee3a122084001ef16e3e94bd8618b7872cced6f103c584054bd01e028000040020a07526ce10940096152ece79ef43b05665007ee65e72f4a9ef5063b70158009220db7b9bb, 0x800c9b02b2a1b981b1991dc0f2a345298a3901c80026d0f5bf6cdde20e415800014895bd93673d0ec26848a7a5623a95003a2461ee8e0500000080202403014250e109b1310eadb69801596f7af1880504209c65007ee6, 0x840758784fabf40c26edd872a5d53c95af03cc2100000d5fc278000040040961ac2a02806149050024d09b30726537300f3fc895bd936974117770d708474c8c30f2f813422800ad53fcf384d0000096e0e797010800001, 0x895bd96f2b14f5eb93687a150a90918da1080000a44adec9b0283fc0242102696eafa9e9585b9b68e981d0a940c1b02800000401004050024ff012018028a4b7b26d8570d1a13660e4ca00fdcc1176d6ced9a9a67e9b8, 0x520000100a44adec0900c7e00a0b7bd708a550b46f5053b0a7ccb7dbab71e182800000512b7b2de426313d72934f4ac04232803c136e697bb04ba6dae3d1d0dc23808a00112b7b2de56084bd726c108a80369191b157842, 0x4d80480600a2924db0ae1a052148aa01edea024d339e442558156b10a0b52a851d062078000014d8895bd936a7a5602785132803f734bd0a4003840543d40d8288002a06ea5e84f000004a4c3b3426cc0483932803f734ba, 0x9708210af10374534156d3d6386b0a85047e47472233a60e49c7012c30ce43dab85dc75002805000b8d9bae6b940480000202403005149051c20756db4c0078b7bd78c414a3a1542d1bd4d36c59f3a040500000400414262, 0x58a0b6bc489024000b717f03e0480043b0127f805304d8fb6011c3d6fc0177884dad0abc028000045bb63ed887bbc40280c4365fe72805000020018020085ba1d8dedb1b1e1eef19638309ebe99b1bcdbf1b33e84ec6b83b, 0x609b1cb7012590bd4062f84365fc17ce5c17bc56e2a62f92c0156b1d1e1411f83722a73165397a695af302460240000096e015b621d8091bc014ca6e601f2eb061fe6086ccfa0d7970b70f3cae9ff0e557eb14680dc0961a, 0x32803f730ef97404800001014c136c43b1bc0240299401fb9a5d60c04804826d3355eb716b01ea7186a1ceb106eb1672d789120140021b342b71721d39cbbd40f00000401000803015b621d8091bc014ca6e601f2eb771fe, 0xa048048487bc0140000100402001805014c1363ed8024e79ef3e47e14cc261582134ed6e2d632803c132a62f92d7734af0580ab6d61a019ac4569b825a9802823f06f2ce021cc210b28404570240000080adb07f86f03f, 0x609b1f6c2a62f91d41514432803f588adc34033734af0a08fc1b92d4c0526021cc9662016545703c000010016f68956e1d3deab5805304db10ec0f04dc35854062a755e6cca4839329b9a6c439d620dd62ce5af122409000, 0x3cbd56526b966048006cddb5b38dc16e3e89a65981e000f792596f8840c366c7b09e0480000a609b1f6c0056f6895f85335b8b58f39d303bbd48c01296b4f76d1b803ce78129fe06c09a1e805000008008080074f512b7b, 0x73c138ca00f04db9a579740590e4060ad4d2dad1c4b38e8420090000885d0ad812024000008122a1b98ca0303e6048000010100440196e7bc92cb7b04d8fb600919401f2f76d6ced9abdcdc6a18090e7588ad0a00dc406fc, 0x4db364603698009c882b200a00001005496049bdbf02de1142100c04c0b00f00000a92cb7812debb08224b704cfc16e447a625401b03c0240000080200a92deb96f014c1363ed8024fc2999092b14ed6e2d696bb68dc46d, 0x2dc7d1304b303e00000a624d9c2128304d8fb602781e07476b78ee60a32f40781e0000199281e0000176da624d9c20053049fe101ef2dc5ac93a13ef502400002002014c13638052def5d258126f74cd6e01e2d1bd761433, 0x402b6c6c76080178426c4c43ab6d8122def5c0f1542d1bd76101f867bc55c825019b0c130050009816ccb304c001ebc6d934ffe0fc9504a000008022dcdec2199401fb9a56c39d622b41b81f5ea0316517f7ff3a00f800, 0x240000100501a0561d936288088060000040040800d7bc5b9bd97f3e83780500c07a65007ee697a0924a333094028000020200351e6f1da64ef79a0e906564e369a8ddb2b0ba440180000100d2fe040d0a1b3660b405000, 0x700048000078765bcb480901803c000020020140501001b0ecd0a1b02a0306f01232803f734ba1b9bb817822da640705c360180000100501a0561d80a1bc08c090dc87408b698120000080243b0466865d1ba0291ad596e3, 0x6ac0cca64f3493803240702ae741c5d6092dc1a8363b6e078000036068b739bdd0a6085eaa8e5198c80a80000200916c39d621408aa7a0243502c0f8ba9759c0b7002400000802873ac42811552a9e981ae70703deeb5d5, 0xa7607c000010040800400732801406810025a8601809015372579dade2b6412225928ccddeb6b1bc0d602967db0312ad81e03e5158fb0c03c000020012386d2404fbd9007c000070220800400100404a578243b500f78bbd, 0x3e09b7a91897b178dc0c810bb0608022588b9c7bcc19762801100000202010403873ac42811552a65347be480d13347022808b11738f79832ec50026000004040208070e75885022a9e9f20d41d23e01100000ef91ef154, 0x2ec68e03826588b9c13cbe9862cc140000030e47beb152a1408a82700002000820873ac4281154f501e028d45703e0ea0260f80980032297e0980000100601c0402031f2acca3e480701a1c812d63a3c2823f22a228e6295, 0x34757c14800004034083230580000382003d2ac6f4af0245d8d1cc0054000008200119cc588d45081e4108580c59fb3d3a879e0a41a0590960a4003226a55481480000201c0402003d2ac6f1942a8aba5ec058720481268f, 0x97b014123e40585d8d1c070510e41368f588b9c13cbe9862cc0f00004001e574b05b80a00000703d2ac110288e20a48c0220000200382003d2ac110de31f1c62668ede3012c23442dd3e414ac4444b9c30cbb05409c16176, 0x873ac4281154f40252596f1a83a47c02600001c1024b2de553674bd044000038204965bf6d16897a0780000204002525bd72de034080128c52bcfa0710240000381e8765a40480c01200000807010080ca01e95608b6d168, 0x125bdeba4b80c04802cab03c088146f52312f4dc2b9191b06024ad87209b47ac45ce09e60cbb1400240000100e0201000903c0480298f2de92e033d7329133474f9809a861ce8f04cb11738279832ec5002800000404020, 0x1c008020100827ebdead1bc4dc3e473da3802809ce62c46a2840f2b00108580839e9d4dd47e71d76f86726c054344429802d0d55bd0420000380903bbdc2393603a000038020125529e90b8840480000100e02010194, 0x380ba4981c0000081000800801c0281001a0267ee8e7fee79ef3e48975a2036f13709de0202104c2363a82726c9a6214c834c08400007010c0573ac4de2fce3a866d8f566a88a004e00004020444b12024069832ec50026, 0x9bddf468a0358f78a927d62431e9392444e740a2f122499f890275fa31c0bc4a11a0500066bb5e09c000080025437303604606b1ef1524eb4e13eb1218f49c9158a76889cebc4826bc4893f3036eff30b960ccea9d4c60, 0x40100080c00a0280800d60710b7b816479bc4ac6d32164eeb4427de68392749466720f629590280625d6d930cbce5a01102e05c0000897101c3485e7ee05c00004010044711a431d3fef49263ef235f93c802200004001, 0xe8bcc08b9dbad11c0b80a000afc76017000008060050140400681726c894a4944a7a56045eeedba549cf238056064a8036c2d85e81c725580300000c02fb6b66c8f8840d80b8000040300280a03910b7b817de29900b800, 0x4a4da3c004370028000040822341300400001d1e6d327726c0a00073d12e85011000080038040020080281203a04006b030120876d1685592f40500c048f9112c9402c0d41e9522cfb60836f127754237814a5a61922015, 0x41005000550d9c9a68ecc8dae050000070152ac04bde0240fb611588840480000231e0340807a3f4a900900004001c054ab0125536701f0240fe5e9a3048044000070040240280d0200480e80a7ae92c0f49a8c5a3808814, 0x7e0180002000e024054abdee63e260127c80b0070de3464f40300600001b21006000080038090152af7be8e31f130020121bd1c65eef1a5a0501f1a30240000100731e0340807a2766980a0140003e76e8141c7b2e41d1d, 0x1201c0703c0220000500132803800004003b9805000008540048000080d80300001e0100200000e024054ab31fbdc033d7496078114f9899a3b6eb9e0095923c6f1008000100070152ac0481100db68b44bd048f90161a3, 0x780e80100806c0080003a8880f00002a0288601d00005c057120340000b818002011df8190000280d0180000480a2f102e0000a0167a405000015d620580000ac7a0540000ae2a050000127240480000a24e04800006, 0x45edc3195d615cb39fa8eb85c04caa1da0654e41280a000a51098250000380300900f1a809ef10260001200adbe0280001a030cd01200000c024072d3044000050ee0420000b23f02c0000081d036ea80f00003a0520981b, 0x2d004c0000f0440100480701c02802cab0265500fa0ba7608e3d830014000048070220380300a00a63e55c6a231bc49eb441a13e40980002c00805012012038018210100880380f02e044008200320780ea2d6060ceea381, 0x10088090010280900500700a8b58180d021751c0b3145f8c8573f51d6032173d708d26a9448b8960040001e7500500000102a0740daf00020000901d0299840900003af100a0000240500b9120240000eb9d02e00005007, 0x2711b00100000201c052af004000010040020140681061c004000070220040100504404c8c6f1016020000047ae0140000700604c0880f01c0101181c7bc0100000195600c000190040600d01e02c0740480304204c07020, 0x4006008070090030dc0080000601c00a0b0060000200e01201802c6900800001807dde0100000800404c0180e01e5840180000a03c1100100c0240700273cf7a34909]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 11 11 2047 63 4660 93 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
