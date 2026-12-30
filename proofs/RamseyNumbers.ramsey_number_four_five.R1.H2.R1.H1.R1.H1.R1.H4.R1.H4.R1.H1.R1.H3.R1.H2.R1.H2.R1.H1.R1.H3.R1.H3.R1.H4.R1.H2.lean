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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, true), (137, true), (44, false), (72, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x6e24b0005e24b0007a14b0006e14b, 0x4506300025063000150630000d063, 0x61063000510630004906300029063, 0x38063000640630004c0630001c063, 0x1c06918b1002d18b0006806300058063, 0x1c01728b1c00f28b1401728b0c05928b, 0x4947101400f48b1802d38b1c01b28b, 0x556710004d67100049671000416710, 0x558710004d87100049871000418710, 0x4dc7100049c7100055a7100049a710, 0x560710004e0710004a07100055c710, 0x56871000526710005e4710005a4710, 0x5d6810005168100049681000514810, 0x5d8810005188100049881000418810, 0x51c8100049c8100051a8100049a810, 0x5e081000520810004a0810005dc810, 0x5e681000526810005e4810005a4810, 0x49691000514910005aa81000568810, 0x518910004989100059691000516910, 0x59a9100051a9100039a91000598910, 0x49e9100059c9100051c9100049c910, 0x5a4910005a091000520910004a0910, 0x568910005e691000526910005e4910, 0x5dea100051aa100049aa10005aa910, 0x568a1000526a10005e4a10005a4a10, 0x55cb100051cb10004dcb100049cb10, 0x520b10004a0b10005dcb100059cb10, 0x5a4b10005e0b10005a0b1000560b10, 0x568b10005e6b1000526b10005e4b10, 0x4e0c10004a0c100055ec10005aab10, 0x526c10005e4c10005a4c1000560c10, 0x49cd10005aac1000568c10005e6c10, 0x5a4d100055cd100051cd10004dcd10, 0x5aad1000568d1000526d10005e4d10, 0x5e6e1000526e10005e4e10005a4e10, 0x5a5010005a4f10005aae1000568e10, 0x569010005e701000527010005e5010, 0x35461800569310005ed210005ab010, 0x45661800594618004d461800454618, 0x45a61800598618004d861800458618, 0x59c6180045c6180059a618004da618, 0x56661800526618005a061800460618, 0x5ea618005aa61800568618005e6618, 0x454818003d481800354818005ec618, 0x4588180041881800456818005d4818, 0x45c818005da8180045a818005d8818, 0x526818004608180045e818005dc818, 0x5ea818005aa81800568818005e6818, 0x594918004d491800454918005ec818, 0x598918004d89180045891800456918, 0x45c9180059a918004da9180045a918, 0x4609180059e9180045e9180059c918, 0x5e69180056691800526918005a0918, 0x5ec918005ea918005aa91800568918, 0x45ea180059aa18004daa180045aa18, 0x4dcb180045cb18005eca18005e6a18, 0x5ecb18005e6b18004e0b1800460b18, 0x5a0c18004e0c1800460c180045ec18, 0x45cd18005ecc18005e6c18005e0c18, 0x45ee18005e6d18004e0d1800460d18, 0x5e6f18005ece18005e6e18004dee18, 0x5eb31800569318005ed018005e7018, 0x5d452000454520003d4520005ed518, 0x5d8520005585200045852000456520, 0x4605200045e5200045c5200045a520, 0x568520005e65200056652000526520, 0x49472000454720005ea520005aa520, 0x4987200045872000456720004d4720, 0x45c7200049a7200045a720004d8720, 0x4607200049e7200045e7200049c720, 0x5e4720005a4720004e0720004a0720, 0x354920005687200056672000526720, 0x456920004d49200049492000454920, 0x558920004d89200049892000458920, 0x4da9200049a9200045a92000598920, 0x4609200045e9200049c9200045c920, 0x56692000526920005e4920005a4920, 0x5ea920005aa92000568920005e6920, 0x49ea200045ea200049aa200045aa20, 0x45cb20005e6a20005e4a20005a4a20, 0x5e4b20004a0b2000460b20004dcb20, 0x460c200049ec20005e6b2000566b20, 0x5a4c2000560c20004e0c20004a0c20, 0x45cd20005e6c2000566c20005e4c20, 0x560d20004a0d2000460d200049cd20, 0x45ee20005e6d2000566d20005e4d20, 0x5e4f20005e6e2000566e20005e4e20, 0x5e702000567020005e5020005e6f20, 0x354628005eb32000569320005ed220, 0x5d4628005546280051462800454628, 0x45a628005586280045862800456628, 0x51e6280045e6280045c6280051a628, 0x526628005606280052062800460628, 0x5aa62800568628005e662800566628, 0x51482800454828005ec628005ea628, 0x5188280045882800456828005d4828, 0x5da8280051a8280045a828005d8828, 0x51e8280045e8280051c8280045c828, 0x5e6828005668280052082800460828, 0x5ec828005ea828005aa82800568828, 0x45ea28005daa280051aa280045aa28, 0x45cb28005eaa2800568a280051ea28, 0x5e0b2800520b2800460b280051cb28, 0x460c280045ec28005eab2800568b28, 0x5eac2800568c28005e0c2800520c28, 0x5dcd280055cd280051cd280045cd28, 0x51ee280045ee2800568d2800460d28, 0x56902800568f28005eae2800568e28, 0x5ed528005eb32800569328005eb028, 0x456730005547300049473000454730, 0x4d8730004987300045873000418730, 0x49c7300045c7300045a73000558730, 0x4607300055e7300049e7300045e730, 0x5a473000560730004e0730004a0730, 0x5e67300056673000526730005e4730, 0x55aa30005ea730005aa73000568730, 0x5aaa3000526a30005a4a300059aa30, 0x5a4b3000520b3000460b300045cb30, 0x460c300045ec30005aab3000526b30, 0x5aac3000526c30005a4c3000560c30, 0x5a0d3000460d300059cd300045cd30, 0x45ee30005aad3000526d30005a4d30, 0x5aae3000526e30005a4e300059ee30, 0x5a5030005aaf3000526f30005a4f30, 0x569330005ed230005ab03000527030, 0x49aa380045aa38005ed530005eb330, 0x49ea380045ea380055aa38004daa38, 0x4dcb380049cb380045cb38004dea38, 0x4e0b38004a0b3800460b380055cb38, 0x49ec380045ec3800566b3800560b38, 0x4e0c38004a0c3800460c38004dec38, 0x49cd380045cd3800566c3800560c38, 0x49ee380045ee3800460d38004dcd38, 0x5670380052703800566e38004dee38, 0x45aa40005eb33800569338005ed238, 0x49ea400045ea400051aa400049aa40, 0x49cb400045cb40005e4a400051ea40, 0x520b40004a0b4000460b400051cb40, 0x5dec400045ec40005e4b40005e0b40, 0x5e0c4000520c40004a0c4000460c40, 0x51cd400049cd400045cd40005e4c40, 0x5e0d4000520d40004a0d4000460d40, 0x5e4e400049ee400045ee40005e4d40, 0x5eb34000569340005ed240005e5040, 0x51aa480049aa480045aa48005ed540, 0x5a4a480059ea480051ea480059aa48, 0x49cb480045cb4800568a4800526a48, 0x5a4b4800520b4800460b480059cb48, 0x45ec48005aab4800568b4800526b48, 0x4e0c4800460c480059ec480051ec48, 0x526c48005a4c48005a0c4800520c48, 0x49cd480045cd48005aac4800568c48, 0x520d4800460d480059cd480051cd48, 0x5aad4800526d48005a4d48005a0d48, 0x5a4e480059ee480051ee480045ee48, 0x5a4f48005aae4800568e4800526e48, 0x5ed248005690480052704800526f48, 0x5a4d50005ed548005eb34800569348, 0x568d50005e6d5000526d50005e4d50, 0x5a4f50005ecd50005ead50005aad50, 0x5aaf5000568f50005e6f5000526f50, 0x569350005ed250005ecf50005eaf50, 0x526e58005e4e58005a4e58005ed550, 0x5aae5800568e58005e6e5800566e58, 0x5e5058005a5058005ece58005eae58, 0x569058005e70580056705800527058, 0x5ed258005ed058005eb058005ab058, 0x5a4f60005ed558005eb35800569358, 0x5e6f6000566f6000526f60005e4f60, 0x5ecf60005eaf60005aaf6000568f60, 0x56706000527060005e5060005a5060, 0x5eb060005ab06000569060005e7060, 0x5eb36000569360005ed260005ed060, 0x526e68005e4e68005a4e68005ed560, 0x5aae6800568e68005e6e6800566e68, 0x527068005e5068005a5068005ece68, 0x5ed268005ab06800569068005e7068, 0x5a4f70005ed568005eb36800569368, 0x5ecf70005aaf70005e6f7000526f70, 0x5ed570005eb37000569370005ed270, 0x5ed280005eb37800569378005ed278, 0x9906201005ed580005eb38000569380, 0x91462010b9062010b1062010a906201, 0xb9462010b1462010a94620109946201, 0xb9882010b1882010a98820109988201, 0xbd222010b5222010b4e22010b4ca201, 0x91ca3010bd083010b5083010b4c8301, 0xa48a30109c8a3010b9ca3010b1ca301, 0xbd0e3010b50e3010b4ce3010ac8a301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd0c4010b50c4010b4cc4010ba0c401, 0x9a4e5010bd104010b5104010b4d0401, 0xba4e5010b24e5010aa4e5010a24e501, 0x9c925010bd0e5010b50e5010b4ce501, 0xb5125010b4d25010ac925010a492501, 0xa25060109a50601092506010bd12501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010a490601, 0xac926010a49260109c926010bd10601, 0x9a507010bd126010b5126010b4d2601, 0xba507010b2507010aa507010a250701, 0xb4d27010bd107010b5107010b4d0701, 0xac9280109c928010bd127010b512701, 0x5a883110bd128010b5128010b4d2801, 0x62c8311082883110728831106288311, 0x7b483110730831106b0831107ac8311, 0x728a3110628a31105a8a31108388311, 0x6b0a31107aca311062ca3110828a311, 0xaad4311062d43110838a3110730a311, 0x6b16311083943110ab1431107314311, 0xab983110ab5831107b563110ab16311, 0x828c4110728c4110628c41105a8c411, 0x730c41106b0c41106acc411062cc411, 0xb31441107314411062d44110838c411, 0xb3984110b35841106b1641108394411, 0x73145110b2d451109ad4511062d4511, 0x9b94511083945110b31451109b14511, 0x9b5651109b1651109c145110b394511, 0x9b985110b35851109b585110b356511, 0xaad461109ad4611062d46110b398511, 0xab1461109b14611073146110bad4611, 0xab9461109b94611083946110bb14611, 0x6b166110bc1461109c146110bb94611, 0x9bd66110bb566110ab5661107b56611, 0xbb586110ab5861109b586110abd6611, 0xabda6110bb986110ab9861109b98611, 0x62d44190bc1c6110ac1c61109c1c611, 0x83944190ab14419073144190aad4419, 0xa31641906b164190ac144190ab94419, 0xab564190a35641907b564190ab16419, 0xa3984190ab584190a3584190abd6419, 0xac1c4190a41c4190abda4190ab98419, 0x728e5190628e51905a8e5190a41e419, 0x7ace51906ace519062ce5190828e519, 0x83ce5190838e5190730e51906b0e519, 0x931451907314519092d4519062d4519, 0x6b16519094145190939451908394519, 0x9398519093585190935651909316519, 0xaad4719062d47190941e5190941c519, 0xab94719083947190ab1471907314719, 0x7b567190ab167190a31671906b16719, 0xa3987190a3587190a3d67190a356719, 0x5a906210a41e7190ac1c7190a41c719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0xbad4621062d4621083d062108390621, 0xbb94621083946210bb1462107314621, 0xbb166210a31662106b166210bc14621, 0xbb586210a3586210a35662107b56621, 0xbc1c6210a41c6210bb986210a398621, 0x73148210b2d48210aad4821062d4821, 0xab94821083948210b3148210ab14821, 0x6b168210b4148210ac148210b394821, 0xab5682107b568210b3168210ab16821, 0xab588210b3d68210abd68210b356821, 0xabda8210b3988210ab988210b358821, 0xac1e8210b41c8210ac1c8210b3da821, 0x8292729072927290629272905a92729, 0x6b1272907ad272906ad2729062d2729, 0x62d4729083d27290839272907312729, 0x83947290b314729073147290b2d4729, 0xb31672906b167290b4147290b394729, 0xb41c7290b3987290b35872907b56729, 0x731492909ad4929092d4929062d4929, 0x93949290839492909b1492909314929, 0x6b1692909c149290941492909b94929, 0x935692907b5692909b1692909316929, 0x9b5892909358929093d692909b56929, 0x941e9290941c92909b9892909398929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x62d4831083d28310839283107312831, 0x9b14831073148310aad483109ad4831, 0xab9483109b94831083948310ab14831, 0x9b1683106b168310ac1483109c14831, 0x9b588310abd683109b5683107b56831, 0xac1c8310abda8310ab9883109b98831, 0x9314931073149310bad4931062d4931, 0x94149310bb94931083949310bb14931, 0xbb169310931693106b169310bc14931, 0x93d69310bb569310935693107b56931, 0xbb98931093989310bb589310bbd6931, 0x941e9310bc1c9310941c9310bbda931, 0x72928390629283905a928390bc1e931, 0x7ad283906ad2839062d283908292839, 0x83d2839083928390731283906b12839, 0x73148390b2d48390aad4839062d4839, 0xb394839083948390b3148390ab14839, 0xb31683906b168390b4148390ac14839, 0xb3588390ab588390b35683907b56839, 0xb41c8390b3da8390b3988390ab98839, 0xbb14939073149390bad4939062d4939, 0x6b169390bc149390bb9493908394939, 0xbb589390bb5693907b569390bb16939, 0x9ad4941062d49410bc1c9390bb98939, 0xab1494109b14941073149410aad4941, 0xac149410ab9494109b9494108394941, 0x7b569410ab1694109b1694106b16941, 0x9b589410abd69410ab5694109b56941, 0xac1c9410ab9894109b989410ab58941, 0x5908200049082000410820ac1e941, 0x5c0820004c0820006908200061082, 0x5a1020004a1020004210200064882, 0x5b9020004b9020006a10200062102, 0x5c1020004c1020006b90200063902, 0x5b2020004b2020004320200064902, 0x5ba020004ba020006b20200063202, 0x5c2020004c2020006ba0200063a02, 0x6bb020005bb020004bb0200064a02, 0x4c38200064b020005c3020004c302, 0x4990a0004190a00064b820005c382, 0x6990a0006190a0005990a0005190a, 0x6490a0005c10a0005410a0004c10a, 0x4a98a0004298a0006d10a0006510a, 0x4c18a0006a98a0006298a0005a98a, 0x6518a0006498a0005c18a0005418a, 0x64a8a0005c28a0005428a0006d18a, 0x6b9920005b9920004b9920006528a, 0x6519200064992000541920004c192, 0x4c2120006ba120005ba120006d192, 0x6521200064a120005c21200054212, 0x5c392000543920004c3920006d212, 0x4c29a0006d3920006539200064b92, 0x4c39a0006529a00064a9a0005429a, 0x6539a00064b9a0005c39a0005439a, 0x5c322000543220004c3220006d39a, 0x4c3a20006d3220006532200064b22, 0x653a200064ba20005c3a2000543a2, 0x64b2a0005c32a0004c32a0006d3a2, 0x543aa0004c3aa0006d32a0006532a, 0x6d3aa000653aa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0xc000000040006d3b2000653b2, 0x540000003c0000003400000024, 0x10240000101400000ffc00000064, 0x104c00001044000010340000102c, 0x1084000010740000105c00001054, 0x10d4000010bc000010ac00001094, 0x11240000111c0000110c000010e4, 0x11440000113c000011340000112c, 0x15d00001164000011540000114c, 0x3fd0000023d0000031d000000ee, 0x1660000044d0000046d000001d5, 0x246]
private def sub_c_0_0 : List Nat := [0x5c757c002ec5b8bb97002eabc002aed5c5d8bb0002e712eba0005555b8b9d740965ce002ae55d5b8b70005555cd47400011a4148566d1c001474088110014728f2ce02200005811a754f29d80b00156a9dd3b00156a9d53a, 0xab9576acadcaaa640da5605e3588988585b4b9ab08d612eb8988962480bf6b10005b8bb2acd556460b48dae65b425eb0ae22c4bf520043622cb89b562001572ae8ab2f0bc6b0800ab2c497c131ac00016e5595d80b48d9c8, 0xaccb88b12fd48010d88b2e26ccb8002ec5b9572ae82d5be73855af15b25dcc7b0c6444dab3000ab2b72aad602621616d2e612f5916cae215759400162ac6bf4222e45b62b6b2000ab9574851635e2bf46b0ab480c46b1800, 0xb717655905c471725660015656e555ab957592304ac4cb91f24162c7d18a56626216171ada5cc7d855897088b9178ad9214cb8002dc5d9566aab0305a46d732e312f59ab30005b8bb2acd55ac5582b2b2305a46d73097, 0x8d5ac005595d8b72aad6605c4716d8ad3ec86581ae65b425eb45695c43e17921b05ec0994936ad40016cade2135a4000975c4c0d9198e2106d188936652c3417a766515a0002ecab2b701711c5b7598988585c6b6856d67, 0x5ec0994936ada002acadc5d9572aea19606c8c1711c5b7598fa1cf158c75789772f263986b224eb5b0005595d8b72ae55d432c0d9182e238b6eb31f615b5a820d6b62c588c72f11f0b617921b05ec0994936ad4001712f7, 0x5d8b719702e4324716dd676075aab656d5ccb8c4bd685c55a47c8f85e486c17b026524d9970005d8b72ae55d432c0d9184162d5b4c70bf5e35b4005595b8bb2ae55d432c8c20b0305c4716dd6b62c588c72f11f0b617921b, 0x39b5c00055cabab65788462f2c8982276ade002aa533a660017655caba866b53236075beb69f439e2b18eaf14ec6399156d000bb2aaa19606b9971897ad235c7c8ac1f15a1793024375bc005595b84c82cae4adc002aad59, 0x835c6b5b162c463978d721f0b62b880012eb887c8f85e40bd94af326cc45208be64f5c8002ec5b9572ae82d606c8cfa1f6158c76b82f12125dcbcd6f60e736b88005d8b72ac533ab2b8c16d603e82b18eafa02e58994d6f, 0x616304c632dae2002aaae6ae8b8d6d0adada002aaadcab2cb93a1320b35b96dd6dae2b9aba2e35b42b5970005d95648dd736475d0005595d846d81897ad22b2b9573001565762dcab957597274adc164992dbada0b591b03, 0x5d9566ba2e612ecbab1303236b8cfb2e22c55d57e843318c418585aae800120a3e62d5d4005555d9566ae55d5cccbab731363f5882d3035bec2c8d9b3318b8d78b2d1562fd1f316ae8002aaae6adb5b989b0463f5882d2df, 0xaecc9182562ac4001762dcab35c416b23082c0c4b32e2655b96dd7431cc58fa9f663ac786a05a266b62bb0005d8b72ae55d05ac8d788d71f22b07c572604bcab5ad823d5d0005595b8cbab8aeeae8c90990595b75c400555, 0x5d8b719731505c472b3567ad4b6d8f5620b44cd6c2e1152c54002ecacc8658eb28399588005595b9555975624e84c42c324608b8d6d2e6aca25d1f241aeac54fb0ab086c7d6cb140b44d990322396c54002ec5b95c416b03, 0xaec002aed5caecbbc7c2f15b2422bb000ab9574d917420ac2978afa26e2b17157600025c2d31a3eac7171136ae2002acaec5b95541711c5b6866b532360758820ae65c625c2d5696523e47c02f5e55a8002e762acb800559, 0xaf0b7482b09266c68fab1c5c4176b5000ab9574b10a91f0c6978ad926617584b1b6385debc0005b0b8454d77001565762dcab95758756a05c4716dd6612f5c584d763ec2b58e2e226e588842e95e23e2bb000abac258dd76, 0x12f5c584d785de3e178ad92115c40055d636c24829b22e8c298d2f54ecc918218caf0002aaaec5b9575872e6aee0b420b23af0b7482b09266c68fa976638c113bd76000b7176559aab5758702e2395996dd6aaecb9abb962, 0x5bab62bc107266c118d277af2b740055cabab72acd71ad4c3abb0f85df5e02d31aaf235c6ab24608bc11f042318415722fd2c35d80055d614c70bad79001572ae8975e2b64843090b44d98431a6385d6bb000ab9576b5576, 0x1555762dcab3572aed6a61d5c6bb2e605a25820b235c85856e8f85e35e984b1b2105dd6cb1c0bab740055caba3e178d7a6104cc6a2fd6482f6bd000ab9574d91b35e0c10692776355e6bd0005d95556e30e5cc10416b23, 0x5e35c42e136634b8854576001556ae55d5b8bb2b52dd5dd5d8da1b361016899a751a4b9970b1c5e00b4541f42f242182ad9396c882298f6335e80055d612c6ebc308ae2420bbb1c5ee9d8c7b24aec002ae55d614bc469d71, 0x31ebfebb23f6295e0002dc5d95659231305c47054adbaec0019756aad400173addad4002aed5cad4b75775765df5e0d9b0a5e21713a9361aab898d2f05e87d0fa9055b00bd90043318c656e800ab9576b52dd5dd5dabd30a, 0x8fa8eae8ad35ec608abaf4b8ab4800a3aba16fada2f04257157b0008fa8eae85b35e860adf5b55a6b4800abc6d0d990a606c2d6dd5f0b75aabc57a0015556e57862c5e57cae45f8258fa2e6628112bc000abb570d9aef, 0xad6c088f580000bb2acae7ab957591b032395fab3315afe63920af15fe2fc7c23f5e4c50e657f00159abf3163ec73eb13224eb5fc002ec39359abf000ab2bb08dd7d0008f9208c11575798b190abec0ebe000abb57178d7a, 0xab9575730965c00b42c303646106bfb04add5dec018eb02bbc54d8263a5e0f9b16b06001773041a9608002ec5b8b9c4b2e005ac8d8258036441983d6b2ea2b0fb2d963a0c2b7d81000bb16e55caba0b5788f81583e46baf2, 0x5f0c958797823a729712f608b61c002ecaaab72ae55d5cc2597058360961016ae15b1609841b22eabc188d8531c62d7ed86001562aa3035da052c2800aaab7173d5d5cc2593b05c1aec216c9062715dd72584000bb2aaadc, 0xabab9d841b220cc1ec398b640c3c8e9f5394bd971045b1200173b116442b0182d9b0e001765555b9566ae55d5cc2597058360961016961b0c58c9ab08364bc183d85b0ecb188d882f1618002dc5c6be020d88000b9cc718b, 0x5d955a9aae612d5fac155fb1406d0d2e164463ec58d426ab6ec60005d8c4d921c9b16000da3062eec44c798d64f628002e7aba16817b09654c84bba7631ac469b000aaf4d29b53500155299d34a6b4d000554a674d29a000, 0xb4b996c09620c4d5721f3b0b635790f91b0b6591830ad75be9b0005d955a9ad7e3646cd8381b434c88c598e62f6340055cabb55576556a6b57ebf2efb046d181b05a6cb9ac62754ec34c2eb2a5b206c9a2e1a6c002aaadc, 0x1574bb9f4610c3cd998b60ec88e6d8e000bb2ab5355cf5f8d91b360f57d9401b05eb858e9062f0bdec6800ababb2ab535afcc20d99b2316c1d9030f0375bc0055cabb5556e2e7abf5fa9b1b3364bb982307b04c2578276, 0x1572aeae7aaab729b2f161557ebf2764ee35d843285dd5bc6ab096525d017ae163ab98839f312cb92b7800ab957573aee5e0bd17597405e41d70d6f001572aed5fafd4d98456f3666c977304612bc2c2d8d4ef63988d36, 0x60630055000b16c10c80c0001576acae7aaab706b304612ca8552ea2c24dd758f8180bc97b82f158b9972096154002ae55d5cf5546b0f7154bbd7918c2e80bd70b0f5cc4d02eae2154002ae55d4ea355842f03185d187d8d, 0x5c4bdc4b8455ccc8416d82368c140d91d5c24740055cabab75852f10b89d49b0d55c4c21781f420ac3d70d6f4ef62c2218c5c0c1056566ade0017631d3902ad942f305f5bc0055cabb57ebf536614bc6b7d8b60963455323, 0xb9eb790520a002aeaddafcc248eb0aae2c20829745c2c3c21b2105f6353bd8b608630828005d8c75941c8b1a002ae55d6155fab8a765df62d821052e86317ad71001572aed555b8bb2ab535612b76bf1b22105dd842ef, 0x1aaba882800aaab72ae55db06b984b2e060811578b0a1ae114002ecaaab72ae55d60960d730965c00b6c25865c95dec4d82266bbcd91065e0c1ec2d8731c62c229753ecc5c228005cec71710aa08abd822800a6c2a8828aa, 0xaf2474002e70b4414005555d956573adc5cc0b44b2e0b061148e57eaccc396ed77082c8c8291d6387d8fa9cf62ec892023f5fe1140005d20cb65710ac23a002ae906268c2083000ab957578b0a15817482ae226e414000d6, 0x6342a4e62f26502b49bd880280016e2ecab2b9d823074ee4e017b286400b48d8435b4bf97f8c123e002aed5cab1551738450b4c20d92f012e476bf55f154c118382f650c800a043316bc97b3221f047d6c8140015758431a, 0xacecbabfb236508f8e62ff61e5d4c58005ce10cba800ab2bb08e11f000bb10c85a001572aeaec5cf578228145e2c287c0f91ae355822195e4bcc17814000b9eaed5c5d81142d308364bc04b8141aab649b11f4335fab330e, 0x1527d5909b22e95e97b0f91aebcd888bea6c00194240646ba8549f56435d4d92ffaf43e46baf36222fa9b000abb57177b21000ca12032361ec74ba9f664f5d5750005ce0bd20000ab24c91f800029578229050b447ebf566, 0xafb5780a0f8652bc92004500011482d5e02862d8256ea6d5a2beae35b42b40a0005d8b7016d68000c12b723f4e95799424060f4d99756d3e75bd8ed683eb4d8002e7ad15a0002e7ae95bc002e7adb5b4003284814d8f9b1d, 0x17eb8aaf311ad25e8f9b030b4c911fa76ade2fc0056d6345dab7800abac22b6800ada8fd6da3f000b702cd6d000c4d7c938ad20028eadf5b55f4c5af92f55780a0f8652bc920536001564b098b001476b4d7aaf8b7d6d190, 0x5b8106ba0005b82585f800a3aba0228bfaf4b66bdd712f06d0c755e6222b6b4845000c0c2d55f6495beaf01415ac32b4d6e638c6cbbd710006cc85321a6c3502dadbade002aeb0861759d3a324a6c00022d1d5d14d8558f9, 0xabac298500008b5a00a329abcc0eba57baf43e07cb215e49010d2d8604588b1d691aebfcf9d8161a068e6314034002abd3403406800534aad4e69a000aaf4d69a538a68002abd35a694de9a0002f063988b16ad27cebd800, 0x2f07dabd56e1aec2a9c800afd59aba9f6a7000022d686075d00d1b42f55e989af9adc62d8730a1555a53b319ad75b595d6120e5d570ae915006800045ad0c0eaf01aad65e29b81a0014debd5370002b189d6e1aec2a9b800, 0xaf4b64bb9635f80680001a6475f6b451dabf5a97f1755facb5742da0b4b88b1934638c4422938af463cda5710b40007c8be5d64e00055e6082b6b7045000116b40bf60606920990abd4e182539ad75d5889383e6b900d000, 0xabc642b52db5d74e05f8f7648be68eb210b65d97505b000bb16e02ea700000d05a606c48c71b4028c79949cd2ee7d19130d63a9d986000ad15f57185a00006991d68afb57e8eadaad4ba17f17565abf48285aac27d855b0c, 0x3416981b125d46429b85b23e62d9258847ec39750006195e97501a0b4c4aaf0141f14dc563295e48fab324061cc129caea001476b723fb015de9c80003416981b121f3578c805b23e62d9258847ec397500003416981b12, 0xaf4baabf0c015157a9b8ac1ae9051f56e6582a0002eaafc0698905a6063018657a3214de9cb0a1549d98f328adac746a976150bd17ca4020eb60540005b8bb09902e0b2bbac5990a72002acadb5c04c8c858b2640018657a, 0xc9193d6e47e35c560f9622bcc5f0d70015e87c81a0b43e179303624354c80a81aec92b12756529028ead8ad64d175000af42a00d05a6255780a0f91f0c7994af2480868e551d5b0c098ed6b2683540001a0b4c0d8930c, 0x63a7282d8001500682d303624354c80d70b6c290db244ed5b58e9765f35a4c5d6b5c616c0053823eb6d0d8001ae0682d303624354c857aa728fc2db2423e16c0001a0b4c0d890d53215e87c8f85e4ba98130a4368686b8d7, 0x60ac89961cb434bd05e2f526ab917c8d71780016e0421ae0000d57eacd59cbcb1c1aa0000d274abc0502d9b26435b46a0a80015758485b0000682d81a000c482d30315016cc71b45eec440a10963cca6c4316afc3013b328, 0xa3a6345fb195ecb6cf98156315ac0a800a6755c0a815000068541b36429d2b68d41aa6d0bc8bc1a4415752f4a3a5deb4305434c88c698f6322f00055dab8bc1750000342a0bc9b36429d2b68d41aa6d02d977636c42af98d, 0x5e63dcd99b26243dc0030d028c480001a5e6c847c0f7abc86d7a1b4648c24c7b0c6441690d3051ee000558d6622c30002df5db5a1848000349d0540bc366c458e321ada2a87c0f702aba98818d5e6000c79b364234882aea, 0xaeac457f56331ebaebd0be17c002acd555cf572aeadc4eec542c131aceb9971ada608c904b8d65b2bc4c790a63cb917e042088c598a1f46280016e1f615ac596d84263c0000d2f3630b698c8005b81618c000ab24c579800, 0xab225d7116226cbf4222e423958d82136001572ae8975c4905888d626cbc48430d602640d982f60a4d8000be3e62f8001f6ad559d8a2f36309d16d32415a2f85f000abecbab457d5b4b8d8a0be15673abd32231ec78002e2, 0x61ec040001a4eec10da55f5da358d9b056549028eb180ba2a82dad963e4209b9f35f61740001a5d01768e9380000687bb0aacebcd8c274632c918251d5c63e57430c156c79710be482c06b1afe2703dc002e726cc04002ec, 0x4eac7d85000034c5180d5fa6e0000d2776086ccda32431f5d57bd5f214bb582b011835b56da7517ecaa8ea4061400179b184e947571ada648c11742411826405f30caf4b64d990a642b9022305480ca9832f4210bf0828a7, 0x610c200055cabab9cd990a5dec213a934084cbebb2e15ea10d840005b81091f2db5fa2f4210000349debf55f0bac29822750b86d2b6aedac02f86b2e45b242a9b8005ce1702e0000349dd821b36488f985179a6ec3ab68aa, 0xacec8d8198e62c7d97dd6c05c002acaec5b8b9d8202e5c15988e219b107d856ada082c8eb3add63841997ae90840b8005595d8c108e2ff65ecbc002ec5ceb718202e5c159abb8435eabf6bb0415d2b8c56b2f0000693b937, 0xafc7318d107000c91821902f4be06980023e41d820420015790dadb64841cc818c5fa1040001a6420babd0f81ac34d6dd6d316c616d02e000069909384ef4dd8a30eada34d6c9376100b8170005d8b9d82219acc0b987315, 0x5d4e1920bfa3a1106bb04632b7d6d32b3215f53ab25654900208000349dc17041af46ccd901461a0b80001a270104c59375c8b6d710ac0820000d0d66320b89c2775b55a1768411f0bc9748425c82b1710d326841c20800, 0x60962eaf8c0482c14d9af11ac2ad8897a00034c2101a4ee0ba9c32417f474221385b2c289bafd20c06187ae3082c12b210a1af5e0f9afc0227a8f5d1f20e002acd33ab00600c0000855e8698000343dc208d60840000d277, 0x51ca2e762dd00133144ccd5100029d53b48200289510a22b150d8002f47310c8003e818cc6378398002ad9d331800173d5b0c618c0055b5105e8002dc0a214400559a675600c819000b9eaf97a5fcc9421843001572aed7e, 0x9fa1f1599df70cc68002e70f81f0004b796747e902b89d93a17029f5e49f2664bc9909058453c4f0c558b000a274515c3150012f664aaf610002ada7c4f80026f4e9546bc8004ef9729e170000a3eadd5d21ba78905444b6, 0x65ea5dc5526124248002e7124248005353b8cbc002e47cc2fc6bd1d0884b98732b1544158fb2b00156d41a83000a7d4f4b964a0016e0620c4002acd33aacbb00b0160015649712e0014828f9eb4327d16ece051ca2e59b16, 0x5d884108000ab6b9c2f85f000594daba35460029ad5636a6d400557a6a594b2800a6b558dd1ba00155e9a96a2d4002aa53513a274002c49c12f8852e4a3a6d0bd197513325b2abe0c535592cde9d253956283546a1595ce8, 0x39935551b780bee2a593b05281c47dbe828454dc635213824800554a6b5684e09c001564a99530014cead14228400299d571f63ec002dc0e21c40055cabaec1d8000034c6179d5f3bd06dae210097261c50005b812c25800, 0x14ceab10b2160029ad5a3ad3b000535aad568dc1b800054ea254b398002add4a2a60000d2c49c07965f26c0a24b9821b336957d82b18a3a901908a75e87d0850be5c8bb592092979320a72ac656274b51ba65ec21438de, 0x5e6bf8bab0f0a27ad0c92e60a901908a75e87d17e8165c8c91621e59c14555c0929b8a314f0731c7378e64c3a20a265ea5e3bd198490009bd2fa643081bcd102fb7e3713b1de10b36af6ca1148656e304ed100014cca4148, 0x6a427049000abe779c541b24c8424c38a00156493126000cae3312565600299d5824a4940001a0169dd821b30ba9d6b6a6ca409ba5f2884834f00853ea8150aa1d1f62b3fc2e318a3a6d2afaed1acb640cb0aac02f8852fc, 0x62ab128ace0615580f2cff0b8c628e9b4abebb46b2d90322f8852fc5e6bf8bab0f0a27ad0c80b25cc152032114ebd0fa2fd5c8c904927c979321842871bccac4e96a374cbdc52a376130c7d94e7b650a593782a8e303885f, 0x98676c002dc0f61ec001b432ea253e4bd6caad42fcde64b3ad42860710180005353b65500001a0ba9dd821b34eb5b5365204dd47e5f2884834f18aa1b124998490000349dd821b30ba9d6b6a6ca409ba5f2884834f10dd1f, 0x480c1a90186a3e02d722884834f00681062ab10f2d15468181a93543b61ec3e99751330db28620c00007f1258780e1b6b8656ad4800533aae3f87f0005c855197860979320edab0290fa0300009793215a2b5610d714387b, 0xa80b10f2d42a2b50d5c2343b6d2c7f1486a4db597ab16ab324498914f1354300005b8244488006a8d704e96a56aac958cbc9926593e2786c0ec02f8db696d2c0055b32c6580007b0fb37261a8c39876c0055f3686cd82d1d, 0x32bf982b18a3a9018326ca4061ab00be214bf0bab0f0a29ba8f9eb4327d1920920c086e9e24199ca203000003557cda1b360ac628ea4060c9b290186a3e02c2892e5b24285f2e45e6bb53006099d32920d3ca7c03408315, 0x62930002e7ab60c4188000355b536520a3ea2120d3c436c55625155709818c51d2eac592629c85b2e448a891bd2a55197e8908780055b43c5f800557a69568bf0910000693bb043661753ad6d5e6c28da55f5da3582e2d9, 0x43202d82a4064229d7a1f460cb919218f634248304be9fea2120d3ca7c86c08315a80981621e5a853828ab2ba866984e96a3748794629e0e638ce624c5129f25ecde9d277941aa69eb2c94e0920012f2643081bca8da2448, 0x1614497318a3b4f29f21b01a0418ad404c0adcf2d42a2b50d5c2343b68799bb5413a878000fe6a4d044ea1e0000682e85c4eec10d9a75adac628e9b4abebb46b2d9032c2ab00be214bf179afe2eac3c28a6ca409ba8f9eb, 0x4c0adda5a1e0005d43d87d0712cd4628e9e352d5c2349c52b02634b00006ab6b186563f9b6b411d6cac0024c6a8cac0001aadac628e89d2d4cdc3d87d9670894604ca97389260005ce13026000ab6929250000349b28fd20, 0x32c2ab00be214bf179afe2eac3c28a6ca409ba8f9eb432c152032114ebd0fa2e46481810f0190000693ad6d4d947d908f2abec158c51d480c1a901864dc1449705c5da87920806999361251962a6cac3d87d966a32a5cdb, 0x3b6cadaa3861fc494a72b5860db4d31db00006ab6b185e6274b5349568ad661b5c6da498d3430656002672885da0015a2b5a12878003868a40e0300005cf5942e0000342482e85c4eec10d9a75adac628e9b4abebb46b2d9, 0x355b58c3546da494d34306920028fd209e2cad5bac45dac5520d3c6560010dceda7952d209539b0cac0001aada9b28fd2051802c2892e6314756cb2151ca78398e35da9069e53e43603408315a8098162542a2b50d5c1cc, 0x966cbd461db6569855c3497fe496184ac306c300003845ad71ea9486920029a22d45a0000a1b33694d8c7d1eada1443021e348d24300000355b53651fa40144972b456b2ce5ea8c3b6cad30ab89f6d243dcf99869e1a4800, 0x80d32650f2696001908bfa3aba092948844f55aa87d080d31f40f26920000d0143675b579b185b46d29b18f5f0c328e85c5fc5d57e8be5b2429722fc61e7d2b3b00480c8453af40c14793651fa401449700b568ad50f1a4, 0x2d42765e53817f475200a75e89b28fd200a24b8f987d3becdc792ed4834f10d81062a981621e54205528aab84f921cc1c0c4a91a5524e8518800703c2306002ac2544a80025e32117f475744bd7fea2492948844f55aa87d, 0x3745a84ecbc17f4757453864811187851432be16fad960959021a4064229d7a55f60c9b28fd203e8bf40b12e5fd225a5ab23072ce61a8c3b6800a9b2ba969313e4db1e4381082ed74d21c4897e8f2fb08598300006a7f1ba, 0x6423596c937214be17ed64af07cc9a10608757c2e8195f8c3c970514d8900fa0a7a4147d832f44dc865860609fd2f04e96a65e928cb3493068b5eac542084c0afc2703200299d582604c000533aae4108200003402e7f32f, 0x14828fa6d124002bd1793686ce8eae35d07396cb05214478e5ae45ea110300000349dc9c02ea702fd92304a3a35c208d6af4b640cb0a26e428492f8ac95e00c8000349dc05d3817ec2992304a3a63c6b9b4366ba0222df, 0x312002aa5341762ec00534ab4898c180059b486bd10a5b26cd90b9d66e6b46b4b4520a3c972419963749fb8f2be00005d3ca7c86c0854056d50a6fd430f47326212e000b703d07a0006ccbd06432ed906b0005cf56c32064, 0x434c180595f24a521eab553068b45d98932f2f1d017a0c86594482c12adde0b1b732e002b41b4366c150d306ae86b46b3417552d1482019091c83d1249884f9112877d665c0055927c4f800533ab15689212400155e9a189, 0x156d249db000b3690d7a2f21805fae4214b66b41b4366c150d30639602c4e96a374cbccb9157546b65e17a0c932dbb89954665c00554a6a2644c800ab2bb08a915000b3690d7a3666d03056860a72d7097917eb90852d9, 0x59b3fcdd16a13b2fa90d7a31ec89889b3368182b4305396c62b69055c28699657464c5e45fae4214b658319730c359a0baa9792d08aa9051e57c9712548332e6c9db2a688aa5ca04020dcaf8005ce0dc1b800a9b38aa7201, 0x5c8428c79b364202c6b3aa22a65e63cbb9969069e53e436042a02b6a8489aa1997000ab1134c83c137d4828a9715111300017eab2641ec70e1fe6fa905152e2a2226000d046e93f75ee38be9486aae403c8bb7e465c0001a, 0x31ec89889b3368182b4305396c62b69055c25e45fae4214b650d3066596200589d2d46e99795f3c065cd6a4c2f4190cb2896ef04cdb95f00132266241a7886d5b513a2892663cbb5589300055b4f4924002cd9ff2f8bc8bf, 0xa7c86c0854056d5091354332e00166d213666d182a1a64cc18e597a0c86586b289996ddcc324136f4f209a1b3003f95b47e7a9450bf1517fa358005592a25440017f3006068598000155e9a17f2fe0000d2cd9ff2fa90d7a, 0x3695a1829cb20ab857210a5b2cb2ba58864202c3f8241ac930cb9db1ba4fd1353c4833651128796a9354849d16460dc69427e6fc8f92d712ae2d26800aa94d2ad0b21640010dab6a2745124a26000b3405cc797732d20d3c, 0x5b8bb0110220000683d04d95a5fc5a3b05be002aa5341682d00001a59b4858c32c9792d14828f25c90665cd93b654d11287a972d50084d06f281300000355e80c98f6225e591060366c62b68920a62fd66b879ff2fa90a6d, 0x34066bd18f622c88301b36315b44905359b48536905ad06d182a1a6595d19317917eb90852d960c72e5f4ff2bee1d26a602f4190cb289996ddd20899a7886d5b513a28b1533cde64b3813ca395bf2d46b28a0452c8af800, 0x12f166d21968a3d4800ba794f90d810a80adaa14dfa86ac8e64c45be00166d215c2b6590d7a0165e83219698f2ee65b776c83a8a7a4136e264d6b9da793f88aa1b77aad8a8a0aa27451dfac51dce6d26800aac82905000, 0x3492ecbd2264994f0d6a416d933a6c87e50ec325aabc56ca41454ee19a002adcfb9f89e9860005ce1f83f000034b3690b18ada41570b22622c86bd24d9792d0d6a905be904034cb99d3646e93f4c0a1e5a8eb682e3c7f24d, 0xacec6d8e17719a0000d57a0326d06ab2431ec458497919a62d79ae465835c668000355e8d9b213680659218f622c88bc860ad02fd8c3055c8cb2b69cb43442aba32a60cb65930d220abd0492cd19b485368532be9355a2b5, 0x36810d20306088bf4830180ba6cc08ccc9b2b38d6d1f9770c966a5d99cc3143abc56d2d54828a9dc3340001919a3dc0c800034066bd0cd4e82a0d9b21ada3505e3116382a80a85b620634668000355e80c8cd028c1186d7e, 0x4cd2ce8acc3518ae03db6d34d0c0631254bad70a0b9413831471c6319a002aa558ab431462800aa9560630c600086d132b6976c547b80008406869a7705d4e1821a456aad05fd1d6484e16c9375c61058556421435ebc55f, 0xab6648af8005cf56c238470001086981a05d4e05fd1d4ee4e16c9375c6c1192041615590850d7af010d201f35f86cd908445fa4180c30f14ebd2af9b460c17408ab456a878d20cd4834f10d8f7a3f2f567315432b10f2a78, 0x6421117e906030c3c53af40bb2ce61a8c53c1cc71cb8688a70239929ca978ef4663240002101a1a69dc175386082fe8eb24270b649bae3082c2ab210a1af5e2af9b4086901830445fa4180c05d366974d1c2286057cc9000, 0x4aec34000d30840693b82ea70c905fd1d0884e16cb0a26ebf48301861eb8d82041ac84286bd783e610e331bc9332610824d00034c2101a5713801753817f4753b9385b24dd71b046481058556421435ebc0434807cd7e1b3, 0xa78a1c6f21b62ab10f2a66a2a648a724d61a31995be47cc544c900008406869a7705d4e1820bfa3ac909c2d926eb8c20b0aac84286bd78abe6d021a4060c7cd7e177088bf48301861e174de16a65ea8e2d37808ecac00558, 0x6960014828aa892e1a4800022b3a66241a7886d8aab6656000698420343341753817f4753b9385b24dd71b046481058556421435ebc0434807cd7e1b36421117e906030c3c53af402202e8face4333226631a6109067fcbe, 0xaf010d201f35f86cd908445fa4180c30f14ebd2af9b460c02e9e53e4360407ba26a80ad959d42a27452a1ac5692d2e6fce94bca3e341cc9cc6f0b509d3bcc94cf499964379081ff76105cafb49000bb0ff9ff0013aa6faa6, 0x65f2648ab4f21a48a0345a2fad4a37c8d45a80a2548255e5f400556ab480901000ab1569273520015649112200156ce91d39b474c0004203434c08b2b498b365f4ff05d4e05fd1d4ee4e16c9375c6c1192041615590850d7, 0x30174d9abb618974d1c325960026fa905673f15da499d2bca872cb576000210d30352f81706250f3fd3bd386082fe8eb24270b649bae3082c2ab210a1af5e2af9b4086901831f35f85dc222fd20c63c0880b4bd1a0b51ba, 0x20c06187ae3082c12b210a1af5e0f9afc022334c92cd97ccad26349483366659d350e5f565cb5578ad94828a9dc3340004203434d3b82ea70c105fd1d6484e16c9375c61058556421435ebc55f36810d2030635a1117e906, 0x97cad93b82ea70c105fd1d6484e16c9375c61058556421435ebc55f36810d203064f2732a24e0332a2838b6958a0017388610c001632c5a2a6480017a99d3694497d00034c2101a4ee0ba9c32417f474221385b2c289bafd, 0x4ee0ba9c30417f475921385b24dd71841615590850d7af157cda043480c18f9afc2ee1117e90631ed2e6fc534bc55165b2b0009d165d058d06b53651e596000d72cda3cb2c0053443e87c00554a682c0580001a61080d2cd, 0xf11a1f304b2a2d6c3c00003434d3b82ea70c10da0bfa3a5a8dd32f13ad8951b760f01e00004203434d3b82ea70c105fd1d6484e16c9375c61058556421435ebc55f36810d20306088bf4831f34bc77965acb0001080d0d3, 0x615590850d7af157cda043480c18669960ba928bd0445fa4180c30f3e6bf17f1b302202d6697d4834f29f21b01a0407bd4056cad0a72b3a84c5689d1497d50e63c25324218f328930c69a512c51600c4bf21f656a2a592cb, 0x270b649bae3082c2ab210a1af5e2af9b4086901830cd32c1752517a088bf48301861e7cd7e1b3022c68becff97c90544d3c97a86d8aa5e5887953346849a5aa1124d0001080d0d34ee0ba9c30417f475921385b24dd71841, 0x3e6bf0d9b21088bf48301861e29cf2a789861edae1412a2e51ef09c282000698420349dc175386082fe8eb24270b649bae3082c2ab210a1af5e0dd32f8b47484dcd8546b2c000421a60683c51f59c9dc175386082fe8eb24, 0x20c0602e9b302202c6697a4946583c51f49aad15aa1e3492ce62c22518c34631254bb3755c4fb5965050dd3c483360a9a010f000100d4b402000698420353165982e17f4753bd386484e16c9375c61058230aac84286bd78, 0x99731d5a24197d39a9e349512c950da7c9d2ad9a5a8550744d452c096f4994b8cd000b9c1e03c000b704508a000b9c4588b0001080d0d34ee0ba9c30417f475921385b24dd71841615590850d7af157cda043480c18222fd, 0x3e6bf0d9b21088bf48301861e29d7a55f368c18bb8112f418cc62264994f147a416e13384e0dd688504002e70ce19c0002e17f4743c08ba3e0450095319a5e9134d9a789046680040254e6e82e17f4743c08ba3e044454bb, 0x5689067fd3ca7cd250d810a80928cb2b610150a51425a27452a18b00625f90f9a6332648f332b58ace94509c96edf94e8cd000b704008000034c0d042a3e0ba9c0bfa3a9dc9c2d926eb8d82324082c2ab210a1af5e021a40]
private def sub_c_0_1 : List Nat := [0x3660443c08ba3e33559a5d3472ee1917a35a9303c0000840686982e17f4743c08ba3e044451385b24de9c30a4eec91718416095917f03c21435ebc55f36810d203063e6bf0bb8445fa4180c30f0ba6cc058cd0ce5065dccb, 0x480c18bb87c3bedd0a080003434c2102ea709dd820bfa3ac909c2d926eb8c20b0aac84286bd780ba3182634619a0002101a1a69dc175386082fe8eb24270b649bae3082c2ab210a1af5e2af9b4086901830445fa4180c05d, 0x4f2a7a754eb5509340001a1a61089c2d905d4e1851374eec905fd1d088bf4830186086ce574322fe87c000d30840693b82ea70c905fd1d0884e16cb0a26ebf48301861eb8c20b04ac84286bd783e6bf0c60632f557cda043, 0x270b649bae3608c9020b0aac84286bd78086900f9afc366c84222fd20c061878a75e957cda3065fc044bd0633192f25a2ce35aa3e8facd44ca429e24100d3666715350e376a5cb519a5050fc320785a9b94680f736e70ab6, 0x3bee19a480008406869a7705d4e1820bfa3ac909c2d926eb8c20b0aac84286bd78abe6d021a4060c7cd7e177088bf48301861e0468fcbb9961f0efa41a7886d5b513a28648f3086706cac0004203434c3c02ea702fe8ea77, 0x4953f8f9afc366c84222fd20c061878a75e85dc05b862d46e99789d844d31868f28b45f44caa36b80002101a1a69dc175386082fe8eb24270b649bae3082c2ab210a1af5e2af9b4086901831f35f85dc222fd20c0618787c, 0x6095917f03121435ebc1b40229045853c6d23dce93656ca002ae55d766da4002dc0aa15400554ab034068000aae680d000003434c2127705d4e1820bfa3ac909c2d926eb8c20b0aac84286bd78abe6d021a4060d2f0cb05d, 0x1af5e2af9b4086901831f35f85dc222fd20c0618785d5fc6ccc780b49acad6708b9fd2f125196692d701b84c93f0881896a34115e29186846d8c680556cb360e985500034c2101a270b649b82ea70c285fd1d4eec9171841, 0x344e0170bfa3a9de9c3245b24dd71841608c2ab210a1af5e0f9afc088bf48301861eb3845a190f12f02acb36b8a326ea014f854e6f4c353c1ee7324d0001080d0d30f09dc175386082fe8eb24270b649bae3082c2ab210a, 0x8434cb51385b20ba9c30a26e9dd920bfa3a1117e906030c10d9b2553c67965c1f6a4b2c000d30840693b82ea70c905fd1d0884e16cb0a26ebf48301861eb8c20b04ac84286bd783e6bf008b1a97d38144b2565600069842, 0x60c1e1674bc32c175251f35f81117e906030c3c45a199fc154d9b2114ebd0bb8110169069e21b62ab10f2a6656d4555c27c9bccac7507d698e18dd32f5973ad524e8518514703c27286e1001258c723da91b58b49980001a, 0x5b24dd71b046481058556421435ebc0434807cd7e1b36421117e906030c3c53af4022b3845cbc49a998be8f259ac687507d69822c000d303410926a7705d4e1820bfa3ac909c2d926eb8c20b0aac84286bd78abe6d021a40, 0x5b20ba9c30a26e9dd920bfa3a1117e9065c6c1020d6421435ebc1f30174f29f21b02089aa02b6a8544ea19929bca3d484e639937d92a8998812cef4684cc000becb49b2a3ca9a0149a0006981a0841e01753817f4753b938, 0xa2664a6f2909be02c0853ea8150aa1a8f3980b85fd1da282193bd386481109c2d96144dd7e906030c3d71841609590850d7af07cd7e1e6abe6d021a4060c5dd6fcc44cc779c18860000686984202222e8facd97c1543c138, 0x4cc0002101a1a604445d1f59a1543c27705d4e1820bfa3ac909c2d926eb8c20b0aac84286bd78abe6d021a4060c1117e906030174d99ad49a9069e22610c928cb42510c0006984203422e8f8110f015566a4d4834f10dab6, 0x9fd2f10ca4a32c5f612a4130d4f25121b0622c15b5133253793307d97ca2592ce653a6652941f0aa0002101a1a69dc175386082fe8eb24270b649bae3082c2ab210a1af5e2af9b4086901834bc32c7cd7e17770c5a84eb3b, 0xac84286bd78abe6d021a4060c7cd7e1777065a84eb3b4320016e2ec04e09c0004203434c0888ba3eb342a8784ee0ba9c32417f474221385b2c289bafd20c06187b045c6106b210a1af5e2af9b4086901831f35f81757f1b3, 0x60c65a12811a3eb34bea41a7886d5b51434cc3cf9afca26798c900b0214faa0542a873f80b2fe31e1541e0279440c4580804321f411c999123182597f760b142a80008406869a7705d4e1820bfa3ac909c2d926eb8c20b0a, 0xbb16e1f3ac07256daee0b2642c5859000044838190aa1540007811621a5e17a0ab2ec2a80003434c2108b0f021a5e17a270b64175386144dd3bb2417f474222fd20c061821b35c6106b210a1af5e02ea4aabe6d021a40, 0xad65897d0a95b0ba577897ae4304bb1745bd62d8398e394c459427602e00176555ab9576ac533ab27ceb01c923658581859ae6b983c56b3e82b18eae15b2bc40b8462f2ca5820304ecc880b800ab9574849625e2b607c078, 0x5e0017656064672023000aab572aeaecab2b984b8174e84c6c5ae35b47209b1f4156bc56c9772f0589832f505e11182ae43664718202f0015656e1f302e4c42c2e302e001762dcab9574f9d6039205d7182d12cc0c99570, 0x3605c000d30366cc0d800abb572ab5355b8bb173d555de29d781f43695f8c798d64ebfc0d90a60ab88168975cc06c002e702e05c002dc5d805eb356e05e0b42c3236063000b800ab2bb00bd6eacc0bc230c060646ce42e3, 0x1a60b40bb1c23b5e58d8bc3ec5e00a105627474c7d68644c14e582f0015a80b81b5f6c70c59f55f80b4001f402e06c5531c02e0000d05aacf5818081b000068699f462205d8e5674e8c6422b2431e05c0057e154c640b845, 0x5ec90c782d00034c16d7eabe0bcd99b460a05ec598f622c88e58170000686982dafc0bcda30936605d3a0bc1b15b5888150b6c40c681700034d820a805e000210d30340b417d675e6c613a31908ac90c7b1164418016800, 0x658bcc2c8001a65e4e782f0b0000698bc08c0006981705a0545e046364634bbd6d5ecc40999055c2054000d3624354c7b2408c0006982d08cc72bf02f36663d90d6d6483500a85b6206340a8006382a82300003434eb3a74, 0x14ceac1211580004caa37600885500013a2d06343d150000e654453aa2a5c897000b7044889000b9c180300000698c0960001096c88b0001083008600034c8507800034cda05b00034cd985a0001080d3226222fc6b860, 0x30d4f29f21b0215015b542a27452a19929bc25c540c06766007f16a87af5198b8761a454562ad9231ac6a0c00014d6ab1c41a8000698a831e2a8c00fe2d4301ea17e2a2ff0600000346007f16a87af50269157dd1c0560c0, 0x22a46c0004220e3c9ce909001564ac9070001096cae897804566d212fa30120d3c436c555b0f800010869ad90aa3559218f6225e57218b02347e8e8896446cd6681902e02e7f4bc2f4190cb17d97731dbbb64482750db899, 0x78b5c7b2d41852c13c1896d247000554ab0308610003a8a25bc91d00006a8fd209fc02d86d669785e80881997b33426a41a7886d8aac4a2a9f26f3259c0ac63591b1a809e4d11c00049405b0dacc0440cc6b1a8cbe4d354, 0x2380005d98947ada49080003410869d20a3f2f008b11644162b302f366c845e3130b2b90852d9060ca8c58606315b4692f49fc318929092fa9069e31543602d86d686595d193588368c18cb0646120648e1d45124766545b, 0x1a610a7f12518c02d86b11644162b302f178c4c2cae4316182b410a5b20c18c32cae8c99951b36435b4692f4b112f0da30632c19008819a4147c8497d4834f10db15239324ea28923a9e26545b07809c611219610fa3b9c7, 0x806f56011f2264000bd4b397602e9097d5189069e53e4360418ad4058950a8ad434f87326f4c353d381594c53a8a25bc93200034c212e4214b643217a317620da309366c844e8c61508f2340ea1d7314ea2896f24c40001a, 0x7165640001a6233b1979f23c92c1a92658bc5640004231762188cfe02206405a3c59a41e57d1f45a3c9ce948806f56011f226c000212e43176200bad95d0b865e0646225ea7f01103202e5d9324783c8adacd95ee7516948, 0x4f93788ecbd992c955f4eb9c0a9158ce89945655928c40ca14c32333992ca6aa2452d48d1d95c80044e429612e9054600005d8850ba000aac7ecb0800ab2bb089913001564ae15c0000697218b630cb2c44af45a5661f057, 0x1845d80055d842564003226232c21f47738e4c80004203434d888bc0b2c897218b0c0c61960110333fa5e131b115d0cb1b33695a18290a5b21917417a016c8499136a425f460241a794f90d81062b5015b2c4a85456a1ab8, 0xae96217a3261f14828f91c1800f0138a895e4d8bfa2d2fa9069e53e4360418ad4058950a8ad434f9378990d0260d48bb48c0ae63a1041d33c666701cc462564600001842b19998e0005fd0120a8130364c999462731d8159, 0x5e1657218b0c15a0da10a5b20c1831ad022b3a8f8896546cd8c56d5d005ced847996d91bb9651f00002101a1a72f27f01103202d88b2217816189d6605e6ccda059642b90c590a0c0b66b43180601918356d658ca8cb0d2, 0x99c3f86eb8f27e63800011a3f4744480b01a898d036408e19018c23940c34bb0002f4191b21360000468f905a3a225668553b689a1053c48333926a604b8db08e0005ce2344680003410869d1c0aa0559131117816189d66, 0x65835d722cd0326388e12e9973fd20adf25c00008d1fada4168e8890aacb06bacd03202e5a28f52047265b6448211d6f92e840e1d869ba65f1684caa325c000698425b205d7098f366c8408d1f59a600bb53c48201a6597d, 0x1aa05017b1bafc0500001a1a66ca8eb18ada0456751f1135a02a8175c26b4c6b112ee2f1910196426d06a97960ac918fa1a02c3488e2f4976d90970c708f0806a80008434cd9d6d20a0468fd1d112b64d69360aa63d88979, 0x2f83540001a08434e8e05502a3019131117816189d6605e1657218b0c15a0da10a5b20c1831ad59c0440c9b36315b5950175d0b8499b2cae8bf80a1802ec050000d35d0b38d688d0284d80a0001a6068c68556225de8eb18, 0x5c862c3008959a064d9b18ada4296c83065405d742e1266cb2ba2fead06d18300b4834f00681432c3547d9655be4ba2dc5a4c0cbdc38140014702a8150164c08e30d79f2811692e00156a9ad5849c758ee2578aa4700055b, 0x2347e8e05502ac89888bc0b0c4eb302f0b2b90c58601126ccda56860a4296cae802e02e524711a8860163892ec00299d5621e43c0004218c495c792e000068210d3a381540a8c01f00456751f644c445e05862759817859, 0x6222f02c313acc0bc2cae4316182b41b4214b641830635a0456751f112b340c9b36315b590b2a1a4bd196588ae805d742e101601a6597d99c4fc6ea2225d280bf8b445ae3c8794881afccbb3f222a15cf93552ec00069842, 0x1a4bd00bae85c24cd965745fd622b41b460c02c602cea3eb34449ad1f0050034cb2fb3389f8dd9b29811128725c5da5001c2fe2d116b3121e52206bf27e6454f90956aa050002dc5d80700e0001a61080d51c0aa05460322, 0x60c19741b359d330bd17d0c865a6d4d850e54c6028e5192d900ab43481f9b092e00004566cb3568acd6ecb69faa2d8b0c0000068210d30220668e05502ac4591058acc0bc5e3130b2b90852d90606ccc58606315b590b2a, 0x2e5d9c2b6c2d45d80004203434c08acd0294702a815622c882c56605e2f1898595c862c303186596215a2b370e804f028f96aaed452bc56d3b8bb00008434e8e05502ac89888bc0b0c4eb302f0b2b90c5860ad06d0852d9, 0x2ac4591058acc0bc5e3130b2b90c59b30c0c62b690a5b20c1950175d0b8499b2cae8bfab41b460c6007f3ee2f800069842a381540ab226222f02c313acc0bc2cae4316182b41b4214b641830602347c0a17a4986b5741b3, 0x1a4bd00bae85c24cd965745fd47e65acd2f5339264d9444a1c9f0dd2a65d83f0240fe8054797c31a2c848a2571a2a0873a62ec00299d56ab4438870001a605588b220b1598178bc6261657210a93afa89218d0001080d0d3, 0x68210d30294702a815622c882c5661780bd898595c84296c8306546ccc58606315b40892ea3f32c449db2ec5d80001a1a6108030140220668e05502ac4591058acc0bc5e3130b2b90852d90606ccc58606315b590b2a, 0xada4296c83065476c068140335a0da3065d002c3f2b3346da8d315f840c348dc23362640002dc1082100001a1a610a8e2ce0aa05588b220b1598178bc6261657210a5b20c0d998b0c0c62b6b216543497a01120e3c9c898e, 0xc0210bd2ce9906cd8c56d214b641832a3b60340cd68368c197400b6d4698afc2061a46e119b12360000d0421a7470089764834f11351f436c55625155701540ab226222f02c313acc0bc2cae43161804217a59d320d9b18, 0xa48a5a5c4e90e079dbf91b000b7038070000a794e4b836400069814a381540ab11644162b302f178c4c2c91b2d6691c391b000068210d3a38044bb241a7889a8fa1b62ab128aab80aa0559131117816189d6605e1657218b, 0x5c2a787194671a7100001a1a6108c851c0225d920d3c44d47d0db155894555c0142f4b3a643084f01540ab226222f02c313acc0bc2cae431618042318659620852d90173708d87f0f3394d94e09d6ac1412a750ce2e761f2, 0xb2b90852d906062c30318adaca8692f417a05d742e1266cb2ba2feb112e17914445479dc6bea1385fa271c8001564a21440000686984202ac4591058acc0bc5e3130b2b90852d90606ccc58606315b590b2a1a4bd00bae8, 0x6261657210a5b20c0c58606315b5950d25e83740bae85c24fc089764834f11351f436c5562515570050bd2ce990c213c32cb106408dab49c07214fce53c01fdc391b000068698423893a00ab11178c882c313acc0bcd9b21, 0x990c213c05502ac4591058acc0bc5e3130b2b90852d90606ccc58606315b590b2a1a4bd00bae85c24fc6e98e236a326e4e8568641414e0390a694c526236002ada813200000d0421a74702a815622c882c56605e6cd908bc, 0x32c84692f402eba1709336595d17f568368c198291b39241d1e0f215128c583912f60c486b45048e8cc016b1fcf508d800aaf4d0bd97b0012fa652b03920000d0d3085470089764834f11351f436c5562515570050bd2ce, 0x5894555c084028c84692f4ad06d18330520e3c8c710d748ef4d310f3748381236a7a8600868000341086997aa38044bb241a7889a8face9901540ab11644162b302f3662f1898595c862c30318ada4296c83065476c06814, 0x6cec0868005b80d81b000676cc47f1cb0001080d0d32ed4702a81502206588b220b1598179b3178c4c2cae43161818c56d214b641832a3b65e920d3c44d47d670175d0b8499b2cae8bf88d83c9462c0bd80d15009d0db15, 0x3434cbb241a780350d8140220668e05502ac4591058acc0bc5e3130b2b90c59b30c0c62b690a5b20c1950175d0b8499b2cae8bfab417a3b689a8face62b321842782360f0138a89465ec188b021a7249f9cb0481fe4517f, 0xb106d1848991603086f11b86f2f51e03b56a7803fb8739e0016e03b0760002101a1a6434bb241a7886c0a51c0aa05588b220b1598178bc6261657218b0c0c6196588214b65740170222247bab6568c55bb9970c846c00042, 0x316182b41b4022ad2701c43912dccf29f3ff060f2000a88a1e5ecb55147700000ba794f808540a87508eb00003434c211760280440cd1c0aa05588b220b1598178bc6261657210a5b20c0d998b0c0c62b6b216543497a32c, 0x62ab128aab859c4342a815622c882c56605e6cc5e3130b2b90c58606315b59090a5b20c1950d23695a18281122ae44f24b3518800703c21c0000210d32ec9069e21b58945486814a381540ab226222f02c313acc0bc2cae4, 0xacc0bc5e3130b2b90852d9028090bb0110329069e00d150a8cc58600fe4350d9b36315b41832a02eba1709336595d17f568062889d80363c922844ab66eec54fa80004e455a79e400006869842a385d95191ba3e9069e21b, 0x294702a815622c882c56605e2f1898595c84296c98b0c01fc1210d2ec9069e00d4360440c9b36420c18c56d6543497a0bd6595d2b4017150a8cfac4779cc548aab697b2293c0367607d40001a1a610a8e05502ac4591058, 0x644162b302f178c4c2cae4214b64c58600fe7701207e21b4f006819366c62b683065405d742e1266cb2ba2fead06d18300b54646e8fcbd59ca24c74c81c106cc31f59143551683688c4ca619dd61aad2341dd00006869842, 0xc01fcee02421b4f006a1b0326cd8c56d060ca80bae85c24cd965745fd5a0da3063ba2745a0c61508f0c32338d10355a11542130e62c888ea53522bd9840594ee800ab2534a680003434c210112ec904eb014a381540ab11, 0xaa0559131117816189d6605e1657218b0c0c619657462ab128ace0570710e44b753e511153f63f60028e0559772ce62a8c513398e21f500034c2101a0225d9209d60294702a815622c882c56605e2f1898595c84296c98b, 0x5fd5a0da3060221f81207f3b8774c016b3483f8fa9975132f444ab61acc546b0000840686990d0294702a815622c882c56605e2f1898595c862c30318659620852d90227ee8f88932e65c0001a1a6108869764834f10dd1c, 0xb1598178143485acbb241a7803408819178c4c2cae43161818c32c18c2a23423c32e0002101a1a6434bb241a780350d9d60294702a815622c882c56605e2f1898595c862cd98606315b4852d9060ca80bae85c24cd96574, 0x2ca776118d061aec45c8b90011a21e8b91720002101a1a74702a815622c882c56605e2f1898595c862cd98606315b4852d9060ca80bae85c24cd965745fc0c432047ad06d18318635b28cee80008406869d1c0aa05588b22, 0x771ac6a32f934d508a9f5000068210d32ec9069e00d0280440cd1c0aa05588b220b1598178bc6261657210a5b20c0d998b0c0c62b6b216543497a0175d0b8499b2cae8bfab41b460c02cc016b3483f8d019766211c18bcd, 0x83638070000084068698110327768e05502ac4591058acc0bc5e3130b2b90c59b30c0c62b690a5b20c1950175d0b8499b2cae8bf81886408e5d920d3c01a02e1030d84662650ca43ea6c4fa80024a02d86d666260440ca3c, 0x280440cd1c0aa05588b220b1598178bc6261657218b3661818c56d214b641832a02eba1709336595d17f588ad06d18330566211c320313ba7d4b291b86f47d1e03b59cc5664084588c228aa7857057db52b4566839c39e0, 0x840686990d2ec9069e00d43605008819a381540ab11644162b302f178c4c2cae43161818c32cb115d0852d9060ca87009d1683185423c0768ce34354568ad4a8cc57faf4ce8b728ae11c30000084068698b92ec9069e21b, 0xacc2f0058d61721808792529038085468932cbc4e9157b6a8c5c80021a5d920d3c43747008acd56f47e8ace059ca3945b162140006990d2ec904eb014a381540ab11644162b302f178c4c2cae4022ad15a94d3b930c70000, 0x15842c7dd1c0aa05588b220b1598178466261657213e022064c585a10c25ab68781160c1950175d0b8499b2cae8bf80583c04e23499491242352358d60005a8dd09d7462f0000d32ec9069e00d0220668e05502ac4591058, 0x5e119898595c84f920d3c01a0500881931616843096ada1e04583065405d742e1266cb2ba2fead016d8300b8d0c34630d670e091d19a0846382041863ba0a86a33d87c2ec6b0005b8bb01502a001576130e00005d8e78b9, 0x1723ec858ac1783588d92118c2a2101861720028e05502ac4591058acc0bc0a1764834f0069cf1723ec858bc1ac46c233130b2b903c08b746090fab3b242000699a42360008517639e2e45610b1f74702a815622c882c566, 0x266cb2ba2fead016d830c615065d1e186076726101311f13207c0001732f8850d60005d920d3c01a05008819a381540ab11644162b302f08cc4c2cae431616843096ada1e04583065405d742e1266cb2ba2fead016d831cf, 0x5e8044838f271c484000f80294702a815622c882c56605e119898595c81e045ba30487d59d90a0002e4bb241a780340a0110334702a815622c882c56605e119898595c81e0458300b462c43096adac85950d25e805d742e1, 0x6261657218b0b42184b56d0f022c1832a02eba1709336595d17f588ad03e08510b36aec0a6a310c0090909c98b73202391d3c80f2450600014702a815622c882c56605e119898595c81e0458300b462c43096adac85950d2, 0x5692ed670b92ec1540ab226221182c313acc0bc2cae431621ab405b0f022c183060c03e07d98e9907240a0001a66587c0002ec9069e21ba384340a0d65692ed8aab598a9e1670111ee1540ab11644162b302f2362e40c846, 0x64416189d6605e1657218b10c2599623c20f5d06028e96cad15acc329a8c5ff86000001806a41a780640051c0aa0559131108c16189d6605e1657218b10c259960110325d85c8141322c06145b86e8f00a000a384340a0d6, 0x47947d674a32f441eba00b7e29e0300b924a5224f3ef45a2e40051c022b368face0aa0558884664416189d6605e1657218b10c2599623c20e1e0458300b55b590b2a1a4bd084bec1682e40051c022b368face0aa05588846, 0xa3eb382a81562211991058627598178595c862c430966588f0838781160c02d56d642ca8692f4212ff85a1090003f88792580c3580051c0aa05588b220b15981785a08cc4c2cae43162184b56d0f022c1832a022b344932c, 0x7e242c6b10956b3814728b62c0340051c0aa0559131108c16189d6605e1657218b10d5a02d8781160c18305a12d5b59501159a2499623ca3eb3a518f82f49069e31501a86ceb0b9216358848c00c0a30e60b900147008acd, 0xc8494a44af45b00a019f25ae255bd80600147008acda3eb382a815622c882c56605e168233130b2b90c588612d5b43c08b060ca84932c47841d908d25e95d2b405b60cc25208b01854f251a1b01a5e87c2b7a2a2e46f4bd, 0x172f2578641f02d116b3b74700a0183636e7c96b895760deda813e01a0028e01159b47d6705502ac4591058acc0bc2d0466261657218b10c25ab68781160c1950926588f083d88ae816d8480b01a018974cd5113308489b, 0x5c81e0458303162184b56d6543497a01159b47c792ce6588f08380b1730085d8c0000109d00b900001a8e01159b47d6705502ac4591058acc0bc2d0466261657218b10c25ab68781160c1950926588f083d88ae95a02db06, 0x20f5d02dd6860a485990b418c09dffc7656a83a704b351c18000006022b368fd1c0163f88792529003497241a7886d8a8c06104293c18e2f4a243000d0003ec858ac1ac4280051c0aa05588b220b15981785a64211989859, 0x10d5a02d8781160c1830f80c85e82d3055d0838124b36c2a388dce01800028e05502ac4591058acc0bc233130b2b903c08b0c85e808acda3e0640690925c9069e21b56e0182d32106062c43096adaca8692f41e42499623c, 0x64416189d6605e1657218b10c2599623c20f5d2b405b0f022c183062f43e03010b180436702b5236ffdd18b40c000008acda3e0640690925c9069e21b56f4568e2ce51ca2d8b10d0000559131108c16189d6605e1657218b, 0x4566d1f0320348492e4834f10dd1c62ab38304c86109e00318e1f61540ab1108cc882c313acc0bc2cae43162184b32c47841eba2b5236ffc5a2317603000001159b47c0c80d2124b920d3c436adc0351c0aa05588846, 0x2888a94e3eb01a0000cd1c0aa0559131108c16189d6605e1657218b10c25808acda3eb380300d2124b920d3c436c555b86031d3207d8ac6109e0604e05172e08692126231403000ab9575d71310015760f12100034ccf10d, 0x4834f10db155893825f5153ac044bd27c5132f664b2557d3a541aa6180a725bd4551951a79547a93520600009733d5460c00012f0bd27c512c966f0600000559131108c16189d6605e1657218b10c2599657450e8889f544, 0x32c000dc09c2d2e88c7000aaf4d6ad1692d20000c8bca381540ab11644162b302f0b416c233130b2b90c5886ad0c1486a9e9668389dbd0370271d11760005fc5a3a32760025bcb853c4b80053327642400006a3947d672ed, 0xae8bf8bf8b475aa8dd809c1643141b33108e0c61a9760009069e0100334702a815622c882c56605e119898595c862c43096659622ba0170f022d742e12164249f8bc25c5111529c2ec639e81967f6f49fd1ef2120029a22b, 0xb1598178466261657218b0b42184b56d0f022c1832a02eba1709336595d17f4352420c4a233b7ec1fccf00013a31a1c9970000668e05502ac4591058acc0bc233130b2b90c585a10c25ab68781160c1950175d0b8499b2c, 0xacc11817b130b2b903c08b060ca82d18b10c25ab699733c5ade814496e484ed99e00034cb596b0000559131108c16189d6605e1657218b10c259965740f022c1832a0b55b55199e3b611c9733b2881fdfb19e00005588b22, 0x5da8e05502ac4591058acc0bc233130b2b90c585a10c25ab68781160c1950175d0b8499b2cae8bfac456833c6e0c748436a7803fbcd69c0c4bb0002ed4702a9c403267862924718f404e99e0000668e05502ac4591058, 0x53e435b40749ca7803fbcd7085fc5a0a2680424002e70e81d000006a3947d672ed4834f10db155893825f5155701540ab226221182c313acc0bc2cae43162184b32c0b416eb43052127126e20e390a7c869761648a898909, 0xd4728face5da9069e21b62ab12704bea2aae02a815644c4423058627598178595c862c430840321e0458300b425ab6b216543497a0175d0b8499b2cae8bfac45680b6c19848c0990c206f1091aa3ecb295f389371599c8, 0x124065908d25e95a02db0660aba18481197d380068602123007f10f24a42a64499610455080de2ed260e219e197372741c842a3c4869a4040da0d315f84030000409788314d200003432c65800034914cf000084e44bb000, 0x518732594c32f476e5e4c82b2ad5841c91aa57c6f4a36d47111207e9d663672a8250ca594cd241e20028e51f00cb3976a41a7886d8aac4a2aae02a815644c4423058627598178595c862c430843ac1684b56d0f022c1832a, 0xfc565b515f2120006051ca3e019672ed4834f10db155894555c05502ac89888460b0c4eb302f0b2b90c58861087582d096ada1e0458306542480cb211a4bd00bae85c24cd965745fd5a02db066120447f125214534a7cdc, 0x436c55625155713a1461cc1801555a2b554f2f4849c9995320bd4c3542aaa91909000ad55a4e802ac89888460b0c4eb302f0b2b90c58861095a02d8781160c18332a0b425ab6ae850ca2664296a48af94ccd5a45394edaa1, 0x6595d17f5680b6c1808ce851873084cbc1f09f0accaf30c8ce104ad3484240055b488690000c000d4728face5da0642a815644c4423058627598178595c862c430966582d118bb02b2308ac80000d4728face5da904eb53c, 0xf022c183061f01684b56d6542480bae85c24cd965745fc046579864670825699e3680028e51f00cb3976a41a7886d8aac4a2aae0eb05502ac4591058acc0bc2d0466261657218b10c25ab68781160c19509202eba170933, 0x5894555c4dc5187306005502ac89888460b0c4eb302f0b2b90c5886ad016c3c08b060c1a5e17a1f130cacab23692f4ac80000d4728face5da9069e21b62ab128acbc4f81540ab226221182c313acc0bc2cae431621ab405b, 0x1aa8cd124449066e84a000a381540ab11644162b304605ec4c2cae40f022c1832a5d0169b30473bb080e7800084e78e40001a66c0d80005ce2504a0002f4a26619c9994a8691aaa3680000351ca3eb3976a413ad4f10db15, 0xf022c1832a124065908d25e82f40bae85c24cd965745fd622b405b60cc1584811212a9164ad31e85766e28c40c730acab597a6d2641c952ca19414d59eb30d5f1da0eaa8692b7f9e4251611b03a2288e41132a273d18bff, 0x3b41d54cb7fa4a288f39b039044ca8bff46689241a0a21303e42959020002abd3430e5640055640e42400006a3947d672ed4834f10db155893ac788c0a2aae02a815644c4423058627598178595c862c430843ac1684b56d, 0x5894555c0c09d6a926e28c592a86792b297a1540ab1108cc882c313acc0bc2cae43162184b32c4621682dd6860a8180b878116ba17095d6420c2b6b2a1a4bd07a2d30200652a00b61a3c442588ae8c198481150ca267acc8, 0xfcec1b515f1440000351ca3eb3976a41a7886d8aac49d6040bd282979320e481000001a8e51f59cbb5209d6a7886d8aac4a2aae0604eb549371461cc5a730d50810994aaa6ad2352c0400051fa38019672ed4834f10db15, 0x9a13400006a3947d672ed48275a9e21b62ab128aab89d0a30e60c00aa0559131108c16189d6605e1657218b10c2103c08b0601684b56d642ca8692f4ad016d832e86132f2642b456ac20e4a9650c37a922be53348a72aa1, 0x5e119898595c862c430966596203c08b3b41d5b895d0000646300b61b4728f80659cbb520d3c62a86c2a815644c4423058627598178595c862c4309697b32426abe676264580c21c03c4c4c381e8002abd352e23c40001a, 0xb115a02d8781160c1832e80b4250630109d0a30e60a22f41907c0f45127526515d2e339426aa8562d86922ad0200000ab11644162b304605ec4c2cae40f022c1832a0b462c43096adaba02625c6c25c400015622c882c566, 0x14702a815644c4423058627598178595c862c435680b61e04583060cba02d28c0e8251af0a200034cce89400001a8e51f59cbb520d3c436c55624eb1814555c1d60321540ab11644162b302f08cc4c2cae43162184b32c]
private def sub_c_0_2 : List Nat := [0x166800bae85c24cd965745fc60049011986a907a4ca5133255f18795e6181da336c72b42b9a41c03800001a0ae15c00019a381540ab226221182c313acc0bc2cae43162184b00b61a134700c215872cc3800562ab6920f4, 0x57c0a8c32338392b47a19e8b0248002ec3803d0000c0550aca8e05502ac4591058acc0bc2db0908cc4c2cae40f022c1805a3162184b56d642ca8692f41d601a8face5da9069e21b62ab128a91b9789f2b43061f0190bd019, 0x6d23d40800000d4728face978a266505502ac4591058acc0bc233130b2b90c588612ccb2c41d45da9069e21b62ab128aa7cad016c3c08b060c187c0642f43002d56d6542480a0175d0b8499d745fc04556a5c9aad9a57aaa, 0x9d6300eb0190aa0558884664416189d6605e169908595c81e0458303162184b56d6543497a0bd02eba1709336595d17f588ad016d8300b0206008d96a3412f0bd0641f0288e60e097aa24ea4ca2bb394494c3888aa8584d5, 0xad016c3c08b060c187011b1080642d321adaca8692f417b5d174017022da83f0249ca1c1bf9b81385a5e141713a2d1084509148cc7a0001a66a8700009b93a1520a20012f26f27c1240000351ca3eb3976a41a7886d8aac4, 0x9aaa507a00018001a8e51f59cbb520d3c436c55625150202487a2b402000008006a3947d672ed48275a9e21b62ab128aab81813ac5128c39824953ce94f92e15a85502ac4591058acc0bc233130b2b90c588612ccb2c41e7, 0x5588b220b159817892236ad4233130b2b90c5886ad016c3c08b060c197405a9ca1f9b50e09d2a9d52cf5509321582aea4c61c000101814728f80659cbb520d3c436c5562515570ad25e0601245ea6529f53cab58b2e0, 0x8cc4c2cae43162184b32cb10040f60069985f46000000d4702a815644c4423058627598178595c862c4351f59cbb520d3c3ac86d8a8845894555c0c00203d26e28c53c730492b597a61cd929c2f4a26594ca554a5e6a810, 0xc018000c04834f008011436ada8a226a38c5663d135806487b9d600c1555a4be51203592ce9696a1541a8aa4d2dd4b806000044080c04834f11351c436ad98acc71ee01a5f4ca55a3d000014a381540ab11644162b302f, 0x60c0440801412ccb2c41ec1809069e21b56cc55260f80b4ba0449361eeacc032b49cc6643222653a1d1af00d0003d060241a7804008a1b56d4528e3150281540ab11644162b302f08cc4c2cae43162184b32cb107b03024c, 0x1809069e01002286d5b51444d4718acc7a26b00c90f70281540ab11644162b302f08cc4c2cae43162184b32cb107b15a24c9c0b0406ce950aa0e9300d0014702a815644c4423058627598178595c862c435680b61e045830, 0x9cc9725697f1680dcbeb4021e09606157000b717602504a0002139b2fa00008810180904eb014a381540ab11644162b302f08cc4c2cae43162184b32cb107b29e21b56d4500689244c3d25e28912f2de5ca8a0c0000030f4, 0xa381540ab11644162b302f08cc4c2cae43162184b32cb10040f60c04834f008a1b56d450068920c0a76b405b0f022c183069783e02d2e862a2249b1a600d44eb6b2a4ce6487b8196423497a0175c24ceba2fe9c055d1c8ef, 0xc30120d3c0200450dab6a274702a815622c882c56605e16990846626165720781160c0c588612d5b5950d25e83dc0bae85c255ca780d1d46480a32cb1016d848a43d861ca897d1df3ae6fcea5506640004273a61c00014, 0xae9620998d25fcbd00a019020224f60a41809069e1d64363dd132b662b44e8a4c73243d00300d9782487c1365126184b86052c55ca78ea30e454a897d1df3ad429995152c959231542ff291a362fcfb885c7c8fe82803000, 0xab2bb0860550000180a0190014d6ab1bf02800003010022002abd352dc0400000601603400535ab4754058000160468e05502e05588b2208c162b331305e1642d05b5c8c858498b0f021845d6812cba01832cadab8595306, 0xf04305200005cb900ab1164416086000148ba04582e1814e07a0f7088bf4858001a6c287b80017f4757408ba700bc2db241e83d0000d3ade3d00001a26e3000051d5c22fc0b82e1480002a90b0c025c004d89b25e830000, 0x218618000a4ad157e8e82d61cba0ab88b21858cb70001e835cab8002164549b8962a2c640d82d08ac45910866480b40001a4e85440001a5e64dc0001aace4540001a62842c000a45d022c85815622c8823058accc4c17859, 0x2dcc18ea8003686fe8e9cc17e0b8e7800390c88e600026a664e01c800034cc79c00006a8ce9861494d87a3242184d49a800364868df800364900da0002dc674d5305364000cc85a354000cc85b33a000c302f3320029c11f, 0x61e04c0980040e850098130015529a813026000d5321428000ceb0940e000b7326400000cc8be3fe0000d0be17c000521343f6000521063ea0006990620c000c30f73ce000d90a402c774000a42c4770000a42c67580019d, 0x44a898001865e8894001d502622d0aae8270860bbd1d08cc7c4b21944804c001aaada890002141a4864000d32ee5dc001992f2860000d32f25e4001c85ee854001d63b8774861cc17e4e0f39f53f63028eae33fe800baafc, 0x3fc0000324b4ca002ac55a49692c000064ae98000554ab03312b80039e93126a4e0006199524d00089922a4c00081c6c2450000686c0d800073ceaa440008ece7a004000011322b4760009aa071828ac001cf44c89800013, 0x1c9040700001c03d4254101c000032845080029fd3d50800062a8174466941000aaf568cd19a00001925b52846a040024e4000c423c6e80a2453b00049c800188474c0995d22668dd01448a74000018ff26600155aad1fe, 0x19522a50015529a0b85480012718e08e3585e0b452ca840024e4009994301906211dea2888dcf409229600001911a880014d2ad2234460000311450c00299d562284500000fa634c96a2850014be96d2e5aa03c00008, 0x576e515e0aa0004d4cc85c5780000d05c0b8002aec245760017384909200299d57ab43f47e80075eeb55bab80000186fab7001552ad0df1be000488b22fe2d1d6ab60009390003108f0dd442a5880ebcbfab000073c09aa6, 0x542000552bba17429590aa00142283507566aec0024e488800c70471ac2f0630aa4c0ebdd22b052c2a800135332601580004009395323b17811c6b18e0c00c60381950c999582962fead95c3af1551b87eab76a8d4413849, 0x18cc27400155ead1983300012718e08e9d203a664eca08072851ac2f14b17f840a8611a4f4b22a9009531540010024449c11d3a4074cc9d94100e5426386b0bc52c5fdd7aa5840a1462ba2062628cdca14b22a900953, 0xb21746c0001a61742e8001a75e1698001a64208400018a2c84e0b432eb2c0026656e385013bf58a002aa55a1c2384002a54c11c16080000c40960000a6755c81102000018c2aa100155e9a18530a000552744ece8862a76, 0x6980adb0015aabf02f0b557c2db052f242045ae8270b616dad800034ec62db0015aabf02f2f2ba09c01708cb858f9335b0002bf02f0f0360862f91a47002c85d2100017507821043175d3817e3d06b8d8a3a70169905, 0x2304648d52d230000521b2234468005595d84648c800a675588c118000b9c2b05600034cd69ad000b9c290520008985eadf0008509a8bd17a0016e9dc42ab7800207428b616e800ad55faaf82f0b416d6c56da6c1716dad8, 0x50a15807918416ce6980d15c00015324e50a15807a668fe46105bd5a6071468d6a672e702920c00081c688d1000068688d1000bb0e29c50004648d20340938505800364811020005d880d018005d882c8d0003648308c800, 0x5bc939002445be9d96280e154b00088bc54211c6b3d42feb2c18a66582ef63839c0a4cdc113b02a6804d6a851649953a20c314b81d28d15cd4c26427252a5e974a0c0006a974ae90012720f8d55d2002985315aab980024e, 0xb717601e03c001002de54cb7d1da4e08e0c53b266582b14072cb77a3594280f154a8638011580e7029337418b808c20b042d559cd3038a29816b1744805d3a8a600081c530a60009390024406211e3fc08314b80002a6, 0xa607156a02d61cba8abcca38e29800118218758171cc5da045773d55de71ce3800391009778003326b9770001a66b8d7000390c45768005d255c860fc27c485750003323f07e000354721062e9000c399656dafc9d42ea0c, 0x229d0532e001cbc10140874a340530001e2410c4bd55e00006b0bc7a85fc5a3ad5c000127200154a84238314ec99a382655824393a0115806396280e01ea146b0bc596f51c73bd2ff0745304c4b28bda8ae003c46105bd5, 0x5e6002aa0ec1d8002aa5341742e80053446a8d40000641ebc40055641e83c0000642684c0055642684c0020049c11c189838dc99516c9e8f2494dd3d44ec0012720006211d332025831fddf8bb154001270471549d950ac0, 0x30d2397d0000c44f8862f90009390003108e2ec684715ea0008c0d47aa9d80024e400911780aa14c3e01884717660e3726586f1c0b28604ec01c02cc0426bc51aa1e90b308ac8ba0c4eb1e210c230bcc9f390174000030ec, 0x624000b74826200016e0610c2000cc93510cc280024e4004401884705c430e63043ac22c148246a8c1c001c8946c100010f220aec88000ab2bb0881100002458083467cc0c001350680d000135070c04004c09848797f800, 0x6252f98b30717e0d28eb3e0c6c6011037634c1c004b397730ca9a0151940682acd59ea3a644b6610a1d8d00036408d8c0009792d148b160009390023b0631fc23b0305c43183aed398c10c5cb4614a7d488619952d5882b1, 0x620ce42b8ba00072240b1a000c4981b1a6240010009117e0d28eb3e0c6c6011037634c68002005be8ec8803105c4300baed39862ceb31761422c30824620d50f9029172c480024e488800488318fe2987c047150eee4f17f, 0x230fbc7d8605f2bfd053bb91a3185500049c8012224c4762a8530f806211c5d2765eb1c63fb522611b9eabef1f61817cafa5fec3597b0791a980883d42fe2d1894bc968c5a5f4ca606a681710c634bb4c59d661422c30829, 0x636001e6435248c68000060173b22d312000a1896a0a77723c63307000018a029a0014cead1402800012720006211c5512d50d1c05500000c2e896800a67560968ba000939002441542987c03108e2e80cc704cb1b8c1c7f, 0x49c8014d28625a2a9440a606211e37352922c1d8d80700a8e8ac2322a0fdd8380000c540a8000a66540a800000c8c919000a688c91900000c560ac000a66560ac00000c8e91d000a688e91d00049c800188472ca3ed8931a, 0x5102987c03108ec708c2021a91b932b526361818e80700abfd1d232424be642b9022c7045dbd66380029ad5638270400533aac4588b000aac84909000404829ddc8f18cc74002f577ec70000aa54aa1983a025eaefd83800, 0x4708e0005541ca394005592744e800266510bc5193f42024a9d3c3c140c9800554a6a28050000a675609512a0014ceab901202000c349364a001ddc79168c8c0026651001c02a13474bc51948563a00127200488c1c552a5, 0xaae67ccf800ab9575dcb2b000b792623d2bcba57e3280367cd94800332b4d94000ab2578af00026a8f51e800ab6598b300048873d5320063a181440c664c86c0493a426395fa3ac4706568abcb46ec9c0055b32a65400135, 0x14cca9152000911002a65bc8ecb3288248441f4b1d3741813301954aa850d80927484dfa238a2a8dcafa3473eca595827466841aa2e98320880d82d33e749ae3654a08400001a4a09400016e8f6d940055cabaed5ae000, 0x4208c9933f42a48e013b2b47aba44b01b05b474e90639b42a8002df476441aa3550800b8860175da730c59d662ec284584d0488d25a1da470000cc9aa3904d4b72e8a3a2590623e2701648618b7ed210882340004d420040, 0x9390003108e4b54347052c001220f81f618269af9471351280005acb5e98238000939002444982987c03108e2a950a8854ac1d8e0194cd1b8922656a4c6c3031d646440dd20a5eb1c4c4a2d52cfa4b4cec624be592b27, 0x9dea795400049c800530aa4a0038188472caa594431b638491919107d2e305a296000438dc3cc63800237435370c6c0020014c3ecb283152cf397a81960e2d1deb8e220a580047c7d84418380000cb597a800aa94d451ad6, 0x7162a8001c87e0da80004271aca4002dc1202400055b55152954aaf968a614cd4b9b6af93ccf09c09e94f4ef4f400143aa8968ab957ab496aa4d862be5873b954000ab6a1ea529853352e5aaa99b6af93ccea9e0aa13d4eb, 0x5ccb566a4d250e1893d02e96a9414c8a60007224ea50000939002445be8ec530f806211c5500f50a9414b0609a68e1732d59a9349438620c69e81710ca3b2f65a8175da7584829962e860f908b31aca54429a6d4238f62d0, 0x4009382383114c25c0e06036aa5855161328ea0670e5816491c61101fce98b0800aa9560670ce00155cca1940002705931a52c000b48911faf305500049c8012203108e2987c0aa1382c862c6e86ab14b280f50a18269a38, 0x36a2a8881ba79af64bf8b4580ae0b080049c800070a612e070301b5062c7023a96154584091f7322e9c5b0c9814491b69107d2e305a0b600120e0b97f6da002aa55819232400554a682d85b000aae644c8800aac7dcfb800, 0x14c25c0e06036a11d8d00d52c2a8070b62c2db5bc3ad6fe3185b00080c25dbf12d4caf3a0ea882d2c69bf80086f08150b7e0003f8b53cd6f00010024e08e0c453097038180daa961545fc5a3ad6da0010003114c25c0e060, 0x154e99c71106fe001272000622984b81c0c06d423b1a16d3b006b6d4c04b5e73db542410983b18702edb680049c800188a612e070301b508ec685b4ec01b0dd892a154a340983b179e625b68004cad498916100093900031, 0x25c7dba3714002aa0d91b200003102228ea9c4800390618b7199364c89c321a71000069d8a70c002ac94c29800103a1418ee0c000c7191424638000343206400026a2d45a80040093896a6008e0c453097038180daa96, 0x1ba4fda097630a6b9e73875467826038b0006649a9c8364850520062f43b19111e116c4443059218e2c6e93f2ec23814baa77a615e73f136aa1c3038d000720521b200c3b19111e96d30a5f0d9546e28bb3ce52288cc6b8b, 0x1d8e2c080147543b0000a43906c8ce96e00c3b1c482e6448698310c2c622e84b8b97e36551b8a79c615d534175e0a47c176716000e41b230c850520063323b1c482e644869c431108c5e58f8d25e8be0861632f476dc5b8d, 0x622c884339b18a491a43f97f01d5cd8003906c99149d86a8184e16974ce6c0038d546e440020713226e6d38d0012da5f28e716002ac9552aa000cc9c83646190a02e644869c431108c5e58f8d25e83b27c4f61de3b000006, 0x21858c45ae805ce21888462f2c7d1f2f802f4250dcf800b3d9622392aa64a8a4f74927825dcb37169e5c8b730c811c2fb9b122e75cd800390290ab90c2c622c17322164d21d30320412e1ce8005b80c8190003324d4e408b, 0x9e13c002e70740e800535aac6f8df0001c021da03a0000b9c43887000404893a973c00299d56224448001b233a5b90d3061162c848bb467ce988083321c081cbb981c0e7400042730e60002e70660cc001993902909a957, 0x74c438103f8690000b48fd7a2ee4001aa428290b188b5d017c27b61676eb9248dd9b92d94f146730ed40055734a69400557a6a5b0b6000aaf4d0c1182000ea5a01be07413dd73b42d23f5e8bb3000270590c5874eb8002e7, 0x754e80005584be97c0050fa1aa81c10000341402800030c81d0a1b233a5b8520062c622d0d306740b606939d5e8ba284bb33045b0d295f76aee5a409c18a37dd73d175e99cd210e7050d6081e01326de6034800072045b48, 0x68620c40000190a0df12e7de5f8081ba384a1390010002aec2c766000031b241e37dd518518a09684abb0a0e09d99db3211b9da9f97040028750c540ed4000064bee825fb914850ddd9800ab09092100000c0416b014, 0x93aa743a3670100025fb917220000320f3b72fdda9f777ae0800199354720d918600c851078df754661c48c504a830ab82e64486ab6b88622118bcb1f1a4bd08610e704ecca24b6010ef6370dd76a0200020718830a6d3b5, 0x2ec45913885b0bd82317963ee79a41631a4e750d306116ea5a01be04c021da1691fae61f109401000103a14332290031c835483cdf20c2ae430b188b5d00b9c431108c5e58fad8ada270628df754660043e27050d5c897a, 0x8c5e58f8d25e8430b188b5d0f448712474d0e86fbaa6820a5078261c6390a24b36cf218bd1db0a12765e0743c13b5c22c404c000cca1496d380c9baf1baed5c6c3504c000d919d2dc290cca07428720d556d41855c8602e, 0x984098000a426a81ccc9c84286aab6a0c2ae0b9c431108c5e58f8d25b0bd91f2f86442188616302f4247639b73ae79a40083045b1dc826370271d3008000290cc9b230c0190a2073545b8e416c304ee4d282e644869c4311, 0x57677a855093be3b00005024a31c001c81484d5039993645b8cea1430c6a95d91024d5b5060c724e55e8482e21853188b2208ce20b18865b05e50d08b09abd98fb065d03497a008062354133610a00010a0311aacec580dd, 0x36a0c44b8476342da7600d8b44b61c1616382a95822d576dfc5aa0f812441ec8ec376ba62e22e41e001761bb376001c1a2418e3b1eca0f000290c313533281d0a02d0367cc4b51d5d022c8455f5b61709bafe2eac3cb1afc, 0x2e7328ed0942cc5c3d1de70a778001b242c858000a424e49c00199236dfdbf8001fc68e85b7f00034cd19a3001564a4949000b7d5db487074251230f13c499e689e0008504f09e00081c643480009392220044c2980e060, 0x26a165c20003068091aa1290683c002004889396fa3b6da3e0238a6038180da83112ec685b1619d80358e2961550e22d0bb31298096bce7b6a848c14275683e4dbe92204955d89e24c525d3224657171bfa7520a49c13cbc, 0x534c714b0aa74ce30883980009398d4ec01a4c1eda861a0f3cc4ac025b0dd52bab5345858e29615526df4b0d220aec4f20f24ce99c8a244ea2780021b398e10df90c3aae15bfcf89eeb10c9513722000cc90070a000cc9c8, 0x116d08160b6000665038d81b00016fabb234d21c1d0961e465598179aa505f2000812d2284b9b766ace5e4b4520ee40019d2dd06dd980033a5ba0c39b0009390024408e0c453097038180da8b63bc2795831a9d8034983db, 0x10e1e79306da0008c0d479e77800244400899272a60622984b81c0c06d455047634c70068b69d8585b68f83bc340983cf7b662496ac050d0dd52bab13cac116abb7302d685bb9234cae6b3e48ae3b1122e94ea3601d9cc, 0x8e0c45301c0c06d44b8b67c8039f428852cfc092b8c7d8a69f80006f0fa21b49e3744b5d03ce7e0000630b413b0d9f400051060cef36d9d829478b987730dc96be4000f398d28877200008af5032eadcc000aa94d4528a5, 0x4888002383114c25c0e06036a2a94b0b67c8039f43f0560fec881257f8e99d012d370ee4530007410dd50a8881ac693309c2d2e99fe0004009382383114c070301b512e2d9f200e7d0a214b38c534f39c72f57f60010024e, 0x77e294774498000010a0ee1dc000304da50eff0000a424648c002865804b4880fe81afec000b625ab014329a7e0e30880fe81a2d80009c164f31f800016ce397aaa579c2d8000aa2203f9d03ce510c71d340918a2d80024e, 0x31c3ecdd12d01b15c3012244848e6d27502efed4d2864370009d278170e4e89bbf1763ba248cc000018518b80014d69a558aa828c5c0cc87a28c0024e5be86c4b8ac0c04891227524605e6d00a2749e10522d72744e3faa5, 0x7a03ba004078aa3ec0520a6a524600000534541ef3931403b8002443744b45b09701a63a2b8f81f618091224246ff0664d447134c660007f6a69430b612e82866150726bcc76bbf198002aa0ed1da001272df9d88285b097, 0x84841e6542647134e0c00056e385053bf84c002aec318480009aa318420010a0e383c0016028674906c0012d580a1a069ba7f62d84b8cc1dd001444021f6028c1a0a8ff060000b2122eb601000374fed4d2865804b45b097, 0x12ea194d3fb830ac0b54361702b1dec2c1983ba0000a51060d0547f1980004e0b27a10b00024449cb7d133fb534a196012d16c25e069ba830270590c556ef421ac1b1583e030122448ba53a9232ae05dfe44121907a5b421, 0x4788f0002265be2ec7ac498a00010a0f51ea00014a166ef138004d447134e188003648390700000c2e85d00087af505d0ba00091144443033001de8f88313511c4d385a001441834151fe0c000022bd5d2400000911000b6, 0x14c3f95816a86c2e05606024489174a7520a3609195702ebb4e651d116ff22221885b100dc00d31ceec5d0f841ca865e4314153b0d044e77e2ee284496f7329682cf479071bb89007945dce2ab8a6000ce96e83907000135, 0x4cc80952c7f8f88b62e000776ef533458000b79001573705a406ba62206ea2a022048d725e4b4a96a3df28371702e950bb80768f1bcc54001572aebb8770001b933e6e683a5e4b40d11500024e488b7d002de54c3305b097, 0x16c2b03012244841491a7502e7306c08b8c72d25e1ba220ff218aed430e217495719825e34c4e11a1a20c3e56dd1001bc7b000898533776f319967b459793203cb7668e296348004283ca33000374091073738c6001ddc58, 0x1291500004272ae54002a649cb7c5b0ac0c0489122755da86091bfc1b022dc41cc02e415749538a63304b8a68631522e1ba41518e5a47b022bd40cbbf8302945dc508831023fcca53c8f25b3b8843150002a649cb79000a6, 0x109a23440004d46bc810006ea1b20a45b1c5a9130238c6e2aa8801af563f00031ceb62aa744cb0823d80049ca99002448a62d84b8a6158180a99224489d46c1cc1171507c18e179009d6b3b7471007e82406e441caa01, 0x4e90c5dc46904e9cc000b612f150f83bb8b0999609f00009116f24c40093a2a4531982d84b8a63751ec7c0fb0c054e3f00f50b34e18ae627cff14390c4f52d640b84532ba5941384e72d1a201b3e0aba1c2014501258d9f0, 0x3560011c2d5a6514c001b242e85c002141c4388000a42c05800001989d138002a649cb7d132004882d8f809c18a2ca1a8ac0c0489121237f89d40bc4183d2d976a181b022d7495720aadc4bbbd03299a3cab0277086048f8, 0x50a85ceac538a83e26997b2ca3ede63905345ec0000f56e03965bbd4164648d1ba2203144e285836e91c82a10229d1ea17f76054e029221588917480c2468f4d5909966f5605a9538a952a5c5f8a8000031ab356002ab9ab, 0x8809d0bdab075a5ec000a43644787100071ca69f838c198001272a65be2985b0971987c04e0b218aade1a8ac0c0489122e94ea4146c1232ae05ce608b7f843220a7322118cc3c4e84d34a6a1601c4efcbd8b6000adc5909c, 0x9770392e1a0334805dc074044cf90b8005be911272de54cef5878b624a829df8a51771423fcca542b3dd24bb1f09725a201738a3cf8000488ef4dd3fc8625ec7c42d56c5ec00226488801fe4319a53507c1601ea639d23bf, 0x2f654cf817b0009104b92d4e63e07d8fc86282986c9185a00096ac080e9cc002df4889397451d12cba49c38421805d879cc16c2984b8ac77a181fe4632a65ee1320a61aefc528bb8a11fe652a1478e907c4bc9687c16792d, 0x4caad98da170002909f93f000b7922200270e10861cc1c4e200bae816c4946609777a6e8532178c70b4c397b1f6e92001f035af51f2ab02e25ec002a151101d32c6e86a6e0f80003983885b12530ee108601719825c303fc, 0x12e4b54d2738e03ed4400a01854119158474fde3d800414c3638bbf177150000ac244182168004282a4548005be9385b12519825dde9ba27005dc230f2185ecbd1db27f0b50b8fb86282986c7177e2ecbd8008007c2383d4, 0x116758ee8d8398891878a985b1523da171f03ede04318fcff0bd8005bc910bd2fc2ee6e84b92542e3ec3045401ea1618cd350eb995427a96b2f54cad04def9a3800d51110a3f00039110a210000349bd37800084f01e0000, 0x32c3e15698e75aad8b8c8290c251efc82000438924748767064300096937a71c822f49f261cfa2a7546a65509040025a17a98738ca9d4b9040009aa308fc001132df54b19a23a17000a996fa264882d8928cc12eef4dd17b, 0x4885ed52af54c10dd5b8971590b5121237f920a2e47c8624ec7c482000a9927200488b78bdaa55ea9821b8ac85a89091bfc4ea05d0bcca97c36045b883984157489756e2d8928a637518e21ab08fd0863fa0a0190c669254, 0x14c4e0459dd8f4949ca0cd926001270cd4ba334001c88f51e800244400a95442a131cebe202b091c001272a650d0b51227520a3609181739822e31c4e30f21c0038e79ca964100016c494bdaf554aade413ce718a68bd800, 0x448ba63ca7520a360919575604ec0baed116ff2208f84310c60f46996c09e10bb891c001222a55102d89297b032a1a410974cc29a2c1ba90f1b932c8e1f03ee49b842183f218a0a61ac4a38c4045b2380024e5bca9892125, 0x73880433c690009110024e5bc7307108b7112385b1252f60654348212e2985e4435604ed9d84c044091f2bb09792d14795340324c0024e54c8016fa4444c2d89297b032a1a410974cc29950a8854b2384e0c56362b216c87, 0x8d2eecdd20a8868b6389238c713a5e469000b7d1324e5bca985b1252f6065434821f6180a9b842183f2189cc1c422c0bb0f20abb50c48e12e9985309c18aadd8dc872471e623c4189d1a516b8b83c61e23371568cbdb984c, 0x891120002df49d2385b1252f60654348212e99853017398e11878e221841445c931f63f234c3116460d86bbb4ed1c491c6389d2f2348005be938e60e211605d87905708432470b624a5ec0ca8690425d330a61f63f218b0d, 0x19a5e87c18e17910d5813b56ccec2602276054d00a6e49405dc4447882f95460b60010de372654dc0016fa26488b795324e91c2d89297b032a1a410a68d24e13a8cd116891879d685a2a57e4372ee9822439c4dc334001c8, 0x79a0c8883fb2631d93285356d0a5f887a50edd6348002dd22a14800abb0a55b00003414c298001642459d26e0008507517b000851038960360b68e9f3210ba0458cd0009110024e5beb78530b624a5ec0ca864cd2084bc8e, 0x7d61e943b758d2000b74849140000d04a094000880c78132080055cabaec9d90004888996fa4e4762d9f424a02ec3c82d1d19aba5c210c316274bd0b48885ed76a181f03185c2cb14d10c0881901acf1d244012e24537378, 0x54c9385327520a360ed81739822cbb44e91c001222df49c8991d8b618c2d04e8b87d0b2c5317a1f09280baed708c3e222182183348297b316ba68ec69542a219e4400766e0b498e764ce84bb7879a442411244ca12a1248a, 0x39822dfe4448c65ee5e4b496d2f948c8e000b7d2622616c2d04ea88880034dc2a18d23185c3e814cde1e69107f71c9a7a6581b2391230f12c05e8e82e92726a190a98d05ee470003550ca1900026a0f64d0003640a249800, 0x9520d261c602f62d8001aa85530c001b203f2a40024e54c298873304ea360e608b6520825180012e2b216c7c830892189237f927c0024e54cb7d1346916c2745a3e8596299444403712384b8ac85ac8d1227520a36091817, 0x952f5e300fe2f730e6280018c65e391b8988000630a88ec0664f80000ccf19910291c001038ad8d20016fa4c44c2985b2cb7d03185a09d8d323a2181901b10048c9f6f0f34884764cb024873309468918789602e2a68e82e, 0x4cb31262a6e98a0016fc9f4cb310488cd61e05c1703498b314002df4988991d8c619ac3c0b93725a99662c0992a3f88d8eb978ffd37cc500081c758eb0006648d91b00061a4ac950009311309d18c06e34896a3a334871b8, 0x4009116fa4c44c8ec66b0f02e0b80dc6926e2d86a8a618c2745c48e98aa854449a98849132ccb1fcf4006c681d646dfb4b44a73140001a4a694c0024c44c06e34896a3a336068199271a21917b9960010024416c3545349f, 0x39081d0a006622b619121a70cbd9832cb1be3145909c872495e80fd21c501c70978dd0146acd80003f8b54cc718a69c73d95eb338002a154aebc7f38e998e314d4cd000019658df164271c7102228501e81ba2d4eaa66000, 0x664354d708e7d4f31f8a065472cc3014f50f2fa6c80033a6c8cc96e30c72103a1400cc456c322434e197b30659637c62cd82d53646abaf204661c741d24b3600000659637c628b2936495c73e92813640019d364664b7186, 0x36c1826e8005d86d8db0000349dd3b80000c851039aa33a618b7135332720d90a41beb2c5909c18b0e4b51ba8e47f9d510271c614872e827147588b220b211a6c0965b08688f10cada8318332a70c62d1f0f808e76d7b176, 0x3fccca3b0527901fa5382040cd7a6c00000cb2c6f8b2138e388114075ef40b54e2000290e413530c664d916e33a3145909c12f0e4dd47221d364459632c40588632217e35d3b8f718147569afe481375833cc1ab364001b5, 0x17e35d3b8f720c4d06051d5a6be17f0be4805d42ecdd5f8c3c238a7664d34e585203ef221507c9b20010a18600c720d91aa270c4423322434ca97451d12d5b66c1db08e349658df18a2c8e5ce21fc43c92baf8e461481198, 0x30c664d916e33a2c84e0972c65880b10c6442fc6ba771ee3028ead35fc9026eb067983567100000c7209a8a43326190a1b2354b2c6f8c51642704bccc1fc43c92c729b2438ff4d875e22cc290233058cb10168ed07486322]
private def sub_c_0_3 : List Nat := [0x75eea88a4e2116bdc9c2d8644869833861f0bd8bb0d5052f31992a30381817b80000c7226c97f59637c4e09721e6e9c7102280ebdebce22ca22d7b86027059c0e32271ecc412167000109c7b8f00034cb3967000290e4135, 0x148314cc4d92ff076049fe59637c4e09711658cb1016218c885f8d74ee3dc8313418147569af85fc2f9201750bb3757e30661e928238a769a72c0f837854f20a71ad9790a80000642881ce41b233a618b71991be2c84e097, 0x23c00003207364290e41aa30c5b8cca1418b364bf9988127f9658df13825e0ec2a5d04e28eb116441184b2d843447ab6a0c654e18690475eccc8e583606ead9e401e11ad34bb1b7854000031c826a664c316e33a850d91aa, 0xc81cce96e26a850cc9c83646a85218618a662049fe30a37c5909c12eba09c51d622c882c84612cb610d11e2195b506306654e18c5a3e1f03497b1761aa6b8d6bea798f20102065460ddb386029e0724ccbe66414d43bf1, 0x71c4088a3aa23c0026c97f18a4787e90e812478000069b25fd658df12ebdc8111e71c478000a43904d4c31993645b8cecd92feb2c5909c12f0a88f08b2c65880b10c6442fc6ba771ee3028ead35fc9026eb067983548f000, 0x5ee0010024444cb7d6f0b61aa2984b01b19b47634b0f5d022ceb2fc98b336673a0804e8c8f3ad1fa9d1c633075e495fd8b869e59d30167000938e7aa602f1d9334938e487c249df78459c0000659637c4bcd92fe59c8f125, 0x4c11d85c34f3c00a65e3670007205215721858c4582e644bdd7d90e040d357d8001486649a9c82dcbdcab82e622c888618b10c58c45a3e9091c83a92469abec0013539081d0a16e2ae430c582e710c456c2fb47c6e0ed484, 0x6533143a87497868c3fce59b2002154c52ec4b56028681b3340008b14ccc19486898a0007e9248130a80024e476b7d532004882d86a96744836045cd84ea05d8b9cc5daba4534cd99ce82013ad1fa9d1c632975e495fdafb, 0xcd52e70b6700022cbb1380d07325a0246ce0010024449ca996fa3b16c354531674489d4828d802ebb68e88b62f36251b6718c2745c48e99a3f9a74d91fa4914d33a988f64bb068510064f64b48521fcb380048822c53330, 0x9bd38d3e54faa33600001a49092000244400a996fa4c44c8ecb38a6374441a70229982d86a8fd248a699d3d9022bd406b3c71c65c63288066d9ceb1dd1b0430e622461e2fc1a0c00360b454d1d8c0c6075bff3d4eca80153, 0x91c4b62b9d81173149c4bc398090b380054cb7d262de44c8ed2211001a2e9442a12d2088eb1dd1b0430e622461e2fe4d0c00360b454d1d8d0bf18c0eb7ec76098cdb9c254d241d90cc806a6cbd86468e6c4bc520760004b4, 0x1aa2d15833b06eeb5c63304e844092bfb75ee81a7aa54c10353302778419c4a5016532d01b1dd29cba4e621f12d24cec21f0006a8ceae53b00005214e29c0010024416c354531672206e9a74cc6cee31983d718c0345c3d9, 0x746ef4d044e74acf66402c5ca00165ab712e2988848784c8880013544487c002444002d86a9675602d10f8fd534eb55b91e71ce8c8816700080122167168ac05b0d543e2708f3a3178441eba1f000800e7aa648859c530b6, 0x12e639728b2178d9c883d0560b2c5333b044ec05642d444ba618a1f444001658b21786389dba37a03f9b3800400911272a62ce25c5b0d514c3f48712480ae885642d56eb2c302245d287d3a9051b048e1881739822c70a22, 0x24605ce608b8c60825a4d9000e89334cc8009cd702e0000a8552ba4998001002de54c911728b61aa59c4b8bc31c298590c556eb2e0db67220f415833b75e0dd3a39c35b2f1114054ccf0071024116888002004882d86a967, 0x2ce25c5e18e14c4426c8914e8f41580b4676ebc1ba607282525a4e180e999de0e204822e6c800084ef1de00049ca9a16a244ea4146c12302e73045c639c20010024449ca991116712e2d86a8a6674e897042d4489d4828d8, 0x5d287e18ce6744999014009993c1e80ba7a860d8692d8ee59c0013b1784947f0b8746efc734f00004ec5e18e1229d0cd3d024a3f85c3a376239a73000aa8398730001786386b2e07a024672800400b7953244444b945b0d5, 0x2762f172acb18c3985c4d9744999013bf5ca0007ece69b20009d8bc74668172bbb56e3860dbbd76206550bd45ca001332028013320a3d4580b94000911faf41110004009105b0d52ce25cc70bc5ca88a6c93b9ca2b216860, 0x6eb2f83f2ee5ca24a76b6700152ea6cd85ca0004b93b178639110ee158b8062b6780a4387700031c2f09da225ca028060ee745040590c556eb2ccfc3977a95109c0b1dc0009d8bc31c43933367801331ea0ba1dc31877000, 0x2f42989d8ee24a3f8853fb1ac2e1d18607f90b5252cb2a68900baed398e10828d843043045b677449d26cba49a5352274531ea5805c8b9000a99002241b022c860b831c299334cc7491d93a2656750e40f020066ad90094d, 0x75e0dd7aa60728250b040750d362334e63ac3608630f6022a5f34f000044045b95270090e64e6000939531106cf2ed3a8d8398e55074d80006aa12b67000a988842d9c2891ca8d82c00010024449ca99130b61aa25c5e167, 0x59706e7f22280b21e004cc7a921c002005bc911530b61aa25e782b7836b2c628b9220299583af6769d01bc057390b6709ad44861c6c4fe0008016f24454cb7d130b92202d86a897178638b397a14ce887ea74444ac05a33b, 0x8c73c0002a62210b670a2430e362708004888016f2a649c2d86a89790e99a6640021c2e4880bc31c59cbd0a64450b1e84e5174ce819c2d494319ca22402e1312e1056e7394002004882e4880b61aa25c5e18e14d3c062ab7, 0x4033853a0947489815bc072c02e4002005bca99224e514c2d86a8b4560cec1b8b9044ec0a9a0190e4404b9672f4eb55c0c556eb15602857386b670cf09fca55464c79c2000d541f9fc001272a62209d4828d802e73045987, 0x172298e596775a5a47ea7469ae31d791024afed7aa60840d3e06a4a04e9980b9cc61e38866905116ba61251d06c1ea3923409521c002444002e5584ce2c00010024416c3545309717321c872669caac05a33b06e089d8153, 0x400911272df172298b009d220d38110b418cb2cb38b61aaf664380d494f5d11017248ce98799719aba55b03299c001ec80d8aaf5c92487000801220b916c354b048756e47a0dba371c440b00004009116fa4e16c354b0402, 0x76433482ae98494750f94d094dd64507a9fe001ecbd701b3940010e8550a80012d580a1a06ce10008012224e5be2d86a8b914c5806309d1682e247167220d38114ce25ab014d4207ae92806817174c3c66ae98480ee67000, 0x5dae1187a1821833482ae956d4750f94d0a6dd61487aa180005a0c693f03550d07000801222df49c8ec5c96013a31a674e1855395658a66602d05c16716c354dc16901b02532c9f8aea854424a81a05d76b843c8c3d0c10c, 0x494790cb8175dae11d930f430430669055d30928ea1f29a129bac8a0f5438000b418c65e04891a1a001002445be9391dcff1725804e8c699d386154e5596299980b61aa2d05c48e2ce9980f5074ca65e2a89151092898817, 0x1d61fc3d4be96d38dff2919fe000e43fe7fc000b00c699d3fe8650da1c9940881981b338004ff99c5805a50d4cb27e872a1a1c001002445be9391dcff1725804e8c699d386154e5596299980b417059c5b0d593f15e06a88, 0xa3a0ec253b291454d0f8eb0fe1eaa5cbe96d40a71a91a18001002445be9391da26172298b009d99c3f9a70b61aa3185a0b891cb2cb392d4caf6643ce5988065250fd5109b80b9cc61e38866905116ba68e8320a64c614a1f, 0x390fd6860002c02745a0c69ff27e862a151043a874ff0006e1333d081a3fa870004009116fa4e4768985c8a62c0276670fe69c2d86a8c61682e2472cb2cf27d50a88988491983d70920362ba4a02e731878e219a41445ae9, 0x5963185a09d17123a670fe69d3fc115021fa4914d33a7b321c06a4a32e05ce628861e3886688b5d2090193fe9c61a05b00049cb7c5334e044cc272bd725a0361ec575109280b9cc61e3886688b5d20901dd0ca041a281000, 0x7f8a1d732a84f52d65ea995272d1571674033b93cabe9fb38186249524bca82ce80ce711a21382ce00157aae584b0e7e167000a686309d1682e0731427205800010e1fa6d4b2ba21720012220049cb7c530b61aa59c5c960, 0x2483184e8b4170efd054c48f8a20e2000488b78b313e2cebf0b40003325a0b38004888985b2cb172a68870fd18c2745a0b814ccc8b000f2ce5e87c3fc9a4e8a6a4dd1ea0b5873902ae57886160000a14078602a629a18cd3, 0x2c025dd11661aa3e05ca9a2483184e8b41710c4731423880645d28898926e16a244ea360919cc1169e9aa02497885a5d97b97d2d98b1c4000801532de0320f1cfbe50532f2642ae4f4001002441cc439658fd2c025dd10d5, 0x1cce88e22c20009110011018c2745a0b81f0356188e63891e5540915500007f11016831a04c794caa224faa8000999013bf388000632cb16c3f4870b90c05804bba22d0710880fe854580002004889395322616c439658fd, 0x93f20d192a80003f8880c613a2d05c2cb744999d25074cab0c052f24bf0a26700000c97d2f80000c6957900018c2745a0b81cc7116180049cb7d1d91018c2745a0b85962d84baa81ad0b51227524605d76cda62e75218cd9, 0x1d03a0002df44c89187a4802eb08170eb0692da6700033a5ba09ac2000939530c67f63f88809d1682e1658b614cb09992a89ba0b5122751b0bb4e61b799b28d540002203184e8b4170aa2670914e9366623a4014995332f1, 0xa6133873cd2000850738e70006a9b0cce0009396fa3b16caa0da9651acb2c53160214cc06309d1682e1fdb321fc4413301e586e928380f4e899498cc499c3353a905946ad80baeda3a5258b8537207525ecc91d0ad800207, 0x85aba55b00054c319fd8fe2202745a0b85962d8532a82146d4b2b3231c3595b410a1a9d26ca6593f34a669d61b04311249a996aa0002df4769385333274809c079102f49280baed61ec5c669053a90928eac2292aa43d390, 0x6603184e8b4170fed990fe2202d84b01b19b47634b0f5d005c4582e3acbf0c616631d349d126695341e59a652f7312300349880016f8cd61e05c170fe2202745a0c61229d26226593f32e4d4d20004283013e2d04306b481, 0x170b2c5b0a656ccc9984c49a4ba47c30743f365d22747444c40f2b600099813c107649d26c80060e99a08479122c1c004cc60ec1c002a618cfecb009d1682e1658a6665311120d82ed316690005beb7922226498b2c53160, 0x5505806309d1682e1838d5840ec4d04c4000fa64f28860e001270607f887cedbe9510fb24f12d56c0015316018c2745a0b85962d8533fb550ad84b9b59bacc9fe02d2f48906c17698aaa000244550319fd8fe2205804e8b4, 0x36e3185a160550c395b4311cc180a98d8116b2c533306521d1009572182745c2c098876e690d57daace59cbb2b6a34e4cc89880005215b2b6000e43ed7da0019488b14ccc2473b198a412643330db34800244400b00968e6, 0x320363e418014540f0bde988000031e13c20029a9e13c2000c72227a0e89442661750026900049ca98b00c613a2d05c2cb16c29a6e82d4489d46c2ed3986de623322ed3166200054c9392220016c6d66e82d4489d5769cc, 0x78ce5a775152be0e91bbd62611c61fc2d3489a574c284661261235a0440e8000064d29a4005584d29a40013516f3b800557a6a5bcb78005102e80cc7c83136400244400aa0b009d168319658b69893486a9657d2a205d3ec, 0x3745a85e38a1f035430168863170592c58f2394002a639e8992220049c2d9658c61682745c1605513104bcd21f0354b28602d10c4732c39b2f419196901b3b1050ba77ea859321b0124e872a13474fd1d41952de3e8cfbcb, 0x2be581a92365d30b638b2517662508210000d491d20a5428cd1b8ce8f02ecc4a366568d80024454c73d2703a14cea0ca99f78cee0248226868dc0024e9371d0d20ce850ea0cf960000270590c58723e80024440025c1d0b6, 0x93627216a24247368b02f14651cc900c97a6e9cb6160000801222660c03550d8094f084d1d5142be580b00004008992224c16c5947c0602d10c44b8d59b299a3ca0a50c2e01d42c7a05a59321b0124e909a3a726fd277515, 0x94d0c9000003491cb6000a675609792f00034150a321da8421c9203704800043994a5a4903d337c5b1d392000049132bd07e9038b4901340ed108000ab24f49e8004009105b1651f0180b443112e3566ca664203f492439, 0x174035e84392484800020049c9111d8b62ca3e03016886225c6acd91700e8532a12c0ef61320a77e2ec6847185a891749052474766d13d24086c0493a4f04251d513a291e13395f4d24bcb640e9d5004d019a466ee214022, 0x2a65a1124314ea360a10e184c730458197a89e99b8240992f25a39c402a3c978004888007292024b0b0870b212e3ba3c8d51dc0004b83a1703ea2c11024063a6922221ce88900004009105b1651f0180b44311aa25e6c920, 0x1ca480928970742d84e0c556f0b11110e5343b897c051590b51227524605d76bfc9b4c5cea431414386133a5032681783af5423b8002004889396f2a61dc39490125858a68872b718a2c84b83a16c3e06a9652cd1b83042d, 0x40460e3f96c0009396fa265bcba08288b61e75854afc2c00010024e5bca99222df4763b87292024a25c1d0b614c639113ad744ce97010e1590b5e82240669d46c12372805d769cc117368d1b170407525a12f0009396fa3b, 0x97656dc5cca554aa0002de54c93896ae92ae431122a514ce52a584c4b8d71a2cb39760ecadb8b8d5329552470008ee7304d3b4fd91b8007a84b56028681d1dcc4a36000a220c01950cf511980021c6e0b63d042000133288, 0x816c8c0055b48c918002ec410820002c3a574b168ae000149e945295a4b0c002542128ea3a2a8000a850530d24a0e896c0e34091d542470009395312d5d255c862241b022d3a9cc54aa845334368a1d01dcb47711a9074b3, 0x41425c6aa337a00351b2a55433b0b4a102a63b81d0a68a90b5122e94ea4146c12302ebb68e88b9b4c5c9e9d246ed0da283c07691dce25c9672edc5b2377068e5e4b40d04f40023b48893892ab27ec129542c35c0820caa46, 0x2cc3b81d0a617e2581710c448ba40baed39862ceb31746e22da1b450780ec14b9c9793212e1a355cee28bbe72bcc9491b2348f2cdc593d0012ee63aac48e0016fa3b400b795324e4883949012516c4bcb28f80c05a218b0d, 0x14ca8552aa8586b814019548d4aa05a084132ed64b9c098d0da283b77068e5e4b40d0654001b2412824002df4768015324e488b792613d50c3949012516c4bcb28f80c05a218b0d41425c6aa337a00351b2a55433b0b4a10, 0x2d10c472c5c1ca0010024416c4bcb3160a3a259120971ca480928d52ca3e0301688628407720a4664f47e9245351b8919957a8bd40cc7f77e2ec728005bca992724416c5966d1662c14745f90c3ac22c4b2e90c03e09283a, 0x2c6b60bca1a116bd98fb065d00c46a8d26c2bd01302600005588b222ee3b8e71cd60c3b8000d32f03b8002e92ae0b9769cc21862d8550b576182612877f9304bd07a98002159808000911000970742d87712f1f0354b2860, 0x5761e81b120160e2951c025f729c62924496eb598198095036421fe25e002604c1984a24900003547209a99919a830ab82e644c455dd092980983d08604c000e40a440e664d916e33a850d51862af6201710c1dcc4591046, 0x40e674b71994286a8e41b230c4d466a0c2ae0b99121a6225e42338863e3497a3065b0bd82850b220099598311aa4bd9d8b0163308130003324d503a14364674e416e00c55c17322434c1988ad8710bd86a83121862c4323e, 0x90a42694ad12b90049e80002ac4591058acc0bc233130b24303c08b3162185909c6a2fdc3a8702b93cc9e8005b81782f000682ee04012f000b701c839000addc4aa377a25c8f4dd71caec16b0e44855c8614d01009828000, 0x76e5300000602ac4591058acc0bc233130b2430c588612ccb03c08b1be2c84e17d11020e6f9407a0d45188750e138c44000116cdcc3883106000879ba02ac4591058acc0bc233130b2430c588612ccb2ba0b254e8b09e90e, 0x19031a84b6ba141f002000680010020007530a011822098010019cd0080000d25e39a000778b7a26eb8500b700061080baea27450f31840015649592b0000682184300006ab2195000b70428850003f48740a2f0002ae55d, 0x3766ec00309680dac4fa090003144e40c8c06f0dd1bba0c6f00010ca702fe8e8f45d022c179c00b23017185b6123dcca8d74eeb4cf9afc0b4c84222fd268c3c53843480bd0720e321b3bd634de9d2d2ce700061347614004, 0xb4c847a0bfa3aba0459c00b23017185b6123dcca8d74eeb4cf9afc088bf49a30f14e10d202f416e314bc05d20cbf84e00439c6f0ddbe0250494935080080028ea09376318dd3a9376000628b213942c3e03709941a06439, 0xa702fc428f405f4746b9c00881682dae80b2c858488b4ee3007bae332abf5699062687cc2192b61ebf1200a7308bd0bc0b70084a0ddacb752d00878387a06e80200043d420dd800a700bc2d8bf5641edb59280004329c02f, 0x6eb19cd3df4f92d14e875128da094000596314bc0b21394e05f8f405f4746b9c00881682dae80b2c858488b4ee3007b8785c66557ead32687cc21b0f5f890053af416eea5a01ba21e0e1e8128000b10628b213844caa90c, 0x58cad15acfb0080004582406e5f5cd08710e001658c52f0011620b21384a01710c02e05588b2223e62c2302f6481682d87810cc8445d6812cba01832cadab859538660d5d11c9331a4bf9fcaf416eea5a002437443de817d, 0xa5f461050850531dc02000ab098c4280018a5e0022c41642716592810a0b88601702ac459111f31611817b240b41e043321116259740306595b570b2aae88e4998d25fd1cdfcaf416eea4dd10f7a08c443b5103c1d6554e3, 0x6c2010000065966e887b40110ad00ab11644162b302f08cc4c2c90c0f022c1805a3162184b56d642ca8692f46595d02db091be5301288407337e7dbfd1c84bcc290266e202804ba27b3ac022ba4f213c274ca3934515fa30, 0x204cdc404ba0bc010440839bc1d5a890e8e613c64d1400800003015622119910586275981785921862c4309665843eba3fd4626043c08b06016ab6b216543497a05b61337c7256860cba15a13d9f73ac7780434b4512495f, 0xb1037c4e1814624bc8133730e20c4008e9bd2ea5e87527417943b7166226c2f0002544b28984e0000180ab11644162b302f08cc4c2c90c316218424df21e6e84b32c0735d03c08b060ca812acb1be3145909c7fa6051892f, 0x642ca8692f402eba1708840b6c2412acb18a2c84e4df1c8010aaceb09d25c873d06a28b02f0750e0a9dfd4f32b80100000602ac4591058acc0bc233130b24303c08b060168c588612d5b590b2a1a4bd02db0910937c7232c, 0x59637c628b21386e88780456aac82f47309e13a8a0c92fa20c8114025ef40c000400005588b220b15981784662616486078116439a882003d38c2f00021e6e80ab11644162b302f08cc4c2c90c0f022c1805a3162184b56d, 0x6261648618b0b42184b56d0f022c1832a02eba1709336595d17f5680b6c185909c300400b54830bc1380000602ac4591058acc0bc233130b2430c585a10c25ab68781160c1950175d0b8499b2cae8bf81cd680b6c1842025, 0x4ab2c6f8c51642715aab209c4bc811980bd44e8a19249217c27cde75d1cd03020966d75b794f2c8cde060804b8e70270005ce2084000000c37c2f0a0192eb82f00000c09497ba934a178002b256a05588b220b159817846, 0x1175a04b084060cb195306ae80e40204e9106051892f0bd068cc513a28648af85f09f2a9aec730400100000600805588b220b15981785a08cc4c2c90c3162184b56d6421e0458306543480bae85c24cd960390b75a182884, 0x97609c14c1e7172f26442156a725dc27402a86d78af282e0940024c18a4e93c0049f6cd80aaba04a0c00a80030d25c18000428328128003648440a80000c095658df18a2c80ab116441182c5666260bc2c85b21862c3c086, 0x62e62ce62ed12c89014cbc99091cf94030d2e6d5ab8b966971ce2010ce0c000200488939130b62ca598b051d12c8907c0602d10c44b8d5075171628b218b1b891cda1caac0282b717e430eb08b05c731748a6098971a2cb3, 0xb0000274bb5692f25a28f09c0010b28c9792cd5a04e000939132b77122fc861d61160b8e60a6060cdda384c09a805cd8740732d25b0795693225da16060001038e40720016fa3b49cb7953389740f545f90c3ac22c17017, 0x82e20080be30be001002442cb368b3160a3a2fc171cc12cba4301531f0ac21084ea9736c9d278008c55a985f008000b21be140ea42f80054cb79ce39f55c1780024e5bca99132b77122fc171cc098135ce2017360e65b04e, 0x2cc5828e8964483e03016886225c6a83a8b8b14590c58dc48e6d0e5560addc48e10a0271d00bf2187584582e3988b4a98a61fa509eab2f060161a28299793212385e008e2e59a5c0be86d8aa78060001222de2cc17d78b7c, 0x12cba51222d2a6ac01d0a60bed14138290a4ee26443e84291d97b8b1012cc33a5c40220800351668270400004009112722656e2fc171cc12cba4a9ab00981341b20177013a5f4b65160e66dcdf4f017c002004889385b165, 0x4009112703016c5947c0602d10c5869662c14744b22412e3541d45c58a2c862c6e24736872ab00a0addd022d2a62984127435a1626434548e14a1f32f10001033b8b4032cd2e0040008012224e61aadc5f90c3ac22c171cc, 0x75171628b218b1b891cda1caac15bb890a0095ce0045420f02fb370080010024416c594b3160a3a259120f80c05a2188971aa0ea2e2c5164316371239b4395582b77121405f90c3ac22c171cc0092f0149ad66e17c02000, 0x402ee02709497d2da5a28b0721fe6dcdf4f0010002445bca990024e45aac01d0a668a09c14bb897932210a477172cd59b9c4020f029067100cbdeac3e260094002445bca99000b62ca598b051d12c8907c0602d10c44b8d5, 0x42d2ec12cbe96c8f145bd58becbc1800014853c12800400b795324444c2d8b29662c14744b2241f0180b443112e3541d45c58a2c862c6e24736872ab056ee24283a017e430eb08b05c731749530090aa04a7404a0dc1b39c, 0x247368e900424b0253a03068a09c14bb897932210a4796ce2c1c84e966acd00d4ea98160cf1d14f1188020009d4d2d404f30b0000cc90d09c001002444e8520929d6116ba516ab00742981b836402ee04a027968d1c3ccc8, 0x976d160f21671609e6442156a725dc0154e886d78af2814530648150008011dadf4888985b1662c14745f90c3ac22c1701762e7304b2e94485947c0602d10c4a98d51caac04b83a14d171d009c1643155b8501c2b1637389, 0x2187584582e3985947c0602d10c4a98e512e0e95bc2650c0565e4b4052cdc1bb9c402a3c0a800400911130970082d8b28f80c05a218c2658aadc62cda220598b051d17e430eb08b05c7304b2e94483955803a14c838124b3, 0x801222de54c4415802206eee10089451ed71ce553a995402c21b0be16000552aa217c0029a2a03b5c98580008016f160a3a2fc861d61160b8e601950c0a5aa037402f9547830000911002de54c010880b62cc5828e8bf, 0x492ce5db437170855a85f8fe0654326642cd5264027393199dc2746b80caa587053a9466fa5033c9e10daf15e50280a80014ca8552bb868a0ec2f8002205828e8bf218758458a69792d01847f542a95df858686d1434030, 0x3ac22c171cc14c065432668dc2c944030048d0daa0330528066430455c9802939f0600010024444c9385b1651f0180b4431008828dd1102cc5828e8bf2187584582e39825974a241ca8b4a98d556025c1d0a69b40541820e, 0x700de8593b046088018030012f1e0015060000120e211605400200488938728970742d87c0d52ca598301602a65a28ec3112c8b5120043748280a9db8e2340182c177e0100020049ca996f471260341a91102c14745f90c, 0x836e91ce27435aeb462c2650a0c0bd00302a7313a838518a56638300006a8118380009287c41f0460010024454d06d583a32202999d80330e8906c003000674d51863322909a896a3aba0459632180b6afadb0b84dd7f305, 0x3ba360861cc778c3d8097a4942a66c3e68cc17c00200488a98728a65600e80233b06e25dd182276054d008304c0addd68fd4e825203ce685a361120300008016f2a649c910728a65600e80233b06e25dd182276054d00910, 0x390fa802000400b795324449c0e8530971caac0020bc746cec88037060065432660beebdce27435aeb4018c502b014e642d4ea89001800400911532df49c898532b06760ddd182276054d009104c0addd68fd4e8252731d6, 0x6620117aaa556ee307ea9a7a8ac1d68f82cc5828e8bf05c430e61d602ae3c020004009116f003074298883313742d9c7286534e321609c16447a13037836a147c0d52ca59a18cd37be59d4c2fc0080c0020003321e018000, 0xbe001272b700728ceb26054a0101d38c6524947f3fb8ed279d336a3b61390b3fc9772d812882000800e7aa64883e0018b62cc5828e89644928c5f90c3ac0101d2b006ee99e10fd128ca42f8004009100183a16c298881ba, 0x8400b424a247849d4828d83b6bb4e608b36e1fa5e4c542c20c41800354d904180056ea957a8fd21ca69d30fe2d4f50410004009115baa500800c1d0b61f0354b29662c14745f89605c431121cc94617c410fd534e99f60fe, 0x2999917698a20c0020049ca99220040060e85b2b70be20d58037276eb551cdd1fa180169534488053a8d8128bb4e632936e17c001cf54c9382fab74c0a94020030742d853082718cc0928fe8eceb5d1c024cc9d26ec72, 0x23cef54326671ccc8928fe04f1c9d1c092cc9d0b03b8a3a0d84b2e90be001270040060e85b4589ba0b5122755da730dbca310c3f54d3a671c3f84300054c9385b0040751626e82d4489d5769cc36e36001b8c106495fd886, 0xea219d33eb4e813943c0d96c85812887006000d536c10e00059091686e98100860009105b03a14c00c2f9cb2cc5828e8bf2187584582e398cc492bfb1fc3e00234510c5d8280290a0001220040060e85b0a60be218590c5, 0x220a957a8036763e06abce54659a6016043d474040960740015dd0ba14ac8020004009111d8a616c0e8018040be72d988f81aa594b31251fcfec301608554745f89605c431121cc3167584585054a9815bb6a686ca651cc5, 0x1400012211056e00d5d85f2f43e0441b59baff016b0e98455ca690c0be0000180e10eaddddba54042200026054abd4528bb1a10f84380014cd0c01cc0968140dabbb0be0802f800084ef82f800084d182800040091053331, 0x14d10e0ca0009817aabb0c0ff26114d219205c22e916c3b05b80027022c1753805e1e05fd1d1e83dc208c05c66546ba775a67cd7e0445fa4d1879f40ba4180e0556e8d392545724a4995d8b600098152af55763b09343d, 0x8012224e00629998abb074ac0502e92ae430a6d0b4489d5c8af3220bd4072a55e0dfc2fbce1aa2215bb4310e9805b8ca3eef04dc26640407a3b25c9672edc5a1f262da448a74293039edb5210a37e1d0b70014d4f18df, 0x110cf4fbbc1404082074de1c81582ba7c9c135dcba9751946c728009693793f0e400000e604a3776f04fb8b70000689485f000801222a614ccc55bb4354abd40180e5e00e95837f0bed3c502241b022c5b97a9792d03403a, 0x57629850476448ba493a7520a362849cca3a22c2fab2a1631cd1b915e65405b97a1f12fe59cbb716a24728f1208624cd43e66615df9a1f262079ddbc13ee17c0024444c9396f2a6716a26330f82f4bcc0180e10eadd300a6, 0x334bc1591314e687c564c20be0012220007425d5bbbb4cc00c5338a6763e06acc058287a168080be0012220014cadda1803576cc48803a0beac2708c724d0857483a00093953244476a69432c022000c0708756e98152af5, 0x1ca0012220012eadd52af5006039dd90e4cd1f06a8885e09cc5600700a2dcac2f32a0e584400000c2dc5b800aa83c05b8004888001d09714cadda1a6054abd40180e576441dda6603c17d580a08ed1f1122e91aa49c44509, 0xe015798e57a83b11227507ebb47c16b9800fc002de54c801222f500603952af05e62dc43ab7576298c73a567a4610111a4ec8481fba2306f107e916382821d0bd21de6201f800ab9575dd0ef000b9c1f83f000a68a8393, 0x12eac04403f1583ec782864e60fc002004889395324c56025c0180e10eadd52af5576bc1ea3a51d88088d276448ba5d13693069d46c1571fa9d17690c5025ac9f2faa18138780004009392203a5602202f89756ea957a803, 0xbe1dc77808000b703b877001564a385f0014ceab90307e00127200488aec110f81ab3010f50b0980dcd18b80103b004000488801302a55ea00c5303a07ecec7c0d51f6bfc300fc2d04321bc8185aba41d0004888002f83a, 0x4c0a957a8055e60215808807ee307290e7a8f04762f14491d88284ca3b4283d008000801222b0576dfc504c05d25e8abbfc219308a683f00000c1d00800abcc038b75760880708756e299d1b9e75a25c7e99a718e599e83f, 0x3b04ac000ef26e4a40011f7fc4a0000302182fcec11f0004783d07a0007608f00021a5ac8780021a434001035da4340002e17e760818001de3b0808005d3204173882c03bc00200488ac01f800488801270035760e8112b7]
private def sub_c_0_4 : List Nat := [0x28000095b8527a000778a014000001abb0740881f888010add52af514ce314d0b97a8d3c8090f0f44a09793b1100008f13311c4ec0008b0604305f9d82660009492f25e0011dbff25e0009492c2520009598b258000860bf, 0x2ce000af87b2c8000173882c057c002a55eaaecaa8c704d385e715c00051c130260004aca695500000d5d83a044add52a6007e2205013d0f450285d095e653e3b2665e2f044400028e9392e14f0008904b1d828e00081b91, 0x6c0d8002e912c760be8002d627c4f80040e27c4f800252570b5800476be0ae0005760e82588800051dc184b0003bc2583a000adc01abb07402011088546e28ae38c1fa439d3008000aec1115c2c8282859672b800100037, 0x3106d4b298e74acf40ea767440d4c1a228e427c8084a34a0740023b9146940011e094128000030102215d82254a9817a8a69cad3c4f901a140d83f476250610c40003024cc14984000730170bf3b0604001330fc1f80017d, 0x2564f89f0004009106a9bc0009107c1bb00025d7a80301ca955d82201022270af010f019d28354ec0d9079a50003bc9103500000d5d822010222154e103a25c7d8ac80c074002f500603952af00102215d82210eadc53330, 0x418001049d3418000b0209000821040003c6b7d87a0800033574c8105ce20b01e30003bc169d10002215d8360f469684cc239c694002262f67380017d28ead8d2800006014302a54c0bd4d29bb378bfcb413e86e0d41a800, 0x4991a096000152620ae12c15200113469310001040a9152001130a9152001130eb1d60028550956673890088000180018a63a24050634e06a00004003576088444e185407430035310694e8a0c03a000b5a0c4180010420c, 0x3b68580019d2dd0550880044d198d2800010add52a605ea00c3000500ebcc5b8350962207589f9844b14395c1e66214d1582a0e585b800252620c4000476fc4c400044c3cc7980040e3cc798002fa87cae0001524b096000, 0x412630c600000603843ab754abd45321f5e0e959e9180588b0bd1d49a28c00011f4588b0000427248b0001812660b01600014ca1960273422d810b1d443933a5e2b343e0008fcc5438000b59d43a8000869d43a800127147, 0x7105812e00003a2985bab769c2e5ab16536a638042605ea00c75b48a164b0d28f3460744c62319a28cc38a3996e91c0016b3a48e40015f0e21c40015f0e68cc000a94628c4000307c08c400030116ba018000410630c6000, 0x51e51a4700000e8550956629a5ea1f3a8d5d0e4bc43e0000e8b7010add302f5006299a71b52ca2e4c735648f42a849ce47212c961a51e68c11c8003a263118a5e4661c51ccb74720012e25e4bc000ceb624bc0005f82e, 0x9382b0560004782b8570003cc9dcbe978a253a8006ad2f65aa630d2d816025e000299ab003a15425599b52ca87d2f1d496a98c34b6058087c0011e0d21a4003566ae1a43480023c1a53180014c91e5e3a24389d1b025e, 0x53103a0e0570ac0000180e10e2999e80839c0a88cb6998ea1cd2cbe5300014300301c21d52a605ea29878904312d421f0570ac9fa8d02a0582351651851241e5f0560004ac839070004cc4688d0008ed3f27e0005ba4627e, 0x53d37d512a7558000a9a7850152e73aa70013d27aaa25440009991e0ea1d40054b124b9676892000a8c485181200008f0901200009991e12aa8c004bc438a600000839c00c2580e10e980532865813861036042c9d42b33d, 0x5132da5f1a598eaad5faa226333d45aa700054d598920eaa7a6faa254ea88000670e946a6f06e4fb37d5f80023c1b8370002661d03a00081d0702bab6000acd3aaf53c86125e28996d2f8d2cc799eaaca9890a3419c49075, 0x3a2dc0423913e00c80a1f14cd5a85509566a957a80e4bc159abaf05305e93a9181a8f6c2b000006038438a667a4040409fa15425599ce4eaadd302ac56c9d153a1c5dca265f27500000c8080813f42a84ab339c9d55bcbc, 0x37891d564bc79c2aa1b87550cb010b4df96a85d6499e97ca3543a7f96f3e0192f3322f31d3c289d8849a943e81c6242b0002fa0c81900058cb25648005bf11d6480058c85d0b80058cb180010302eb180011f652ab0002b7, 0x34cd39a7000898bda1f00064a89cf658e5ee7c17b000604fd1fa0012f25a06842e000998680d00000180e10ea957aaf074a4606a3db33c0000400347227e849cea14acc8084b03a2dd5baa54c0bd4070a66ac87c2b1bb, 0x16ebfccf0002563f05b80003a0200180e10eadd52a605ea2985ba3913e40685509096acc2b29a1fa438921428542e5abaf079cccded9bc3726799d41d42c69d53cbd96a98c2b00042e6103413b9bcad8fd21f34f029211a7, 0x14c69e03c206c0a9c0e8005bed21c1d09a1489187ab312c05e8e941926d9d538001df0b51c80012e02130003096678d3c2015848c443fc1d7308dc80028e48c9180000603843ab754abd53a2c0744bc1013a534e000dd8fb, 0x473385e70560003bc932e10006f02599e9c2f39658003786ec882a54c0bd55d96554e180442ff2aa12ccf09f50e4b2708f3310158002a54c0bd42b1b9472074de2a786e07400209488599538000ac6e51c89703a02130003, 0x674078244096580016e048090000f1c326520019194e64c00045ae86460018731762e0018ab7462e00174315000c3987000412910bbb0e0005812724a596001c41602c0001130b516a000882a54c0bd55d9bc0ad0dd65ae1, 0x14c745709011413845aaf0258cf4d2b2631937663ba50560ac001b20560ac002600064055d81d5c2bd4040a016a4b0799a5a1659c2b11056e29a2bacb62ec9994a745dccb264248610c98000ef490920000ef658cb000131, 0x9c2aecaad0b37215952a60170cb01b1a51e68c0dab400c05714398846000086b40680000c0b40680000da9b79853010f34000040d9632c000bb50c0468d0c980cb2c00061a4cb2600000c0401d0ac4400708754a9817aabb, 0x460d005334f54abc15bc2a660aecaad0b0ac27e84ab342e5e93acbd96a98d3a800230351edb4000000c0708714c0200e8565eaa948802b0973857833d3728c04f88836ae956111805875116230000074880030100ac25c2a, 0x560ac001c895e0ac0000856e9817a8035762980e9100ac0acaa84b37342e70c2a460d3d3a8b865915c1b1a51e6859a3cd199ca2559a9803a00054b4768e001a337568e0005f9d868c0000180e5ea0acdc81d22002025ce1, 0x4c012c158b813eadd0b868277378dc92f4f887d181505e69d59600054cb79cba7500080019a3000047e861b9000b18780f000060499c4e1e00000180803a0fc5c09f1109800709715869e03a864cca0a469101e015800103, 0x17027e849ce54a9808782b5ea3c23b110658d2cd2cbe23aa1d562470eaa366fa3496e9fd1511d0005f51522a0004d51522a0012da7027f4fe00099a34468000b58a923a4740010d23a4740034623a474002c66eed2c002a5, 0x10eadd7a8a623aa687e9425e0d3da033a66685cc213b56ca25774be10e0000400303a0fc258b813f424e710f56ea95302f514ccc08e97a42cab123c370eb37d1a27f1228a98b13197c5708e80056e299980080060741f84b, 0x434e81a500040c8e91d0007225391d00000c0404b0aca940e83f4c02e08782b13eadd7a8a610f2f65a93b520d3e6f4b450ca693e21f8eccc1799502209d4dca3010e0000400303a0fc258b813f424e72a54c043c1580e, 0x34e694ea2ac48e1d5d12341221580008836a12c074bd96aa40254de9684753e21f34a245181d056c541781a50000195b1fe74430a02a4b6a508d5b00000d051013a218501e02a4b56c0016f1b97c47400038805c2fcec1b9, 0x681580015f0680d0001e36ce96c003232b4568000a42b45680030e3a0740001c88a47400016028269c00244346694000ef10e21c0001a4b621c0001d07e0215baa54c0bd4018a60962e04f90f1100ac2b0871726d59818e, 0x3766f05004b33c2e24f09f21e8584402b2b4594880f08ec0200011f7da568001bc202a9e218a00000741f80854a9817a8035762982b1011402e1ea03a10eb014d50aa12220d29ce34e740ad25b5968e58bb5636a63918bd0, 0xda1b40017d842ad8003ce25b0dd0b2c950c2aa218b82b643cdeb9b170000b59bd37a000869e037a0008695b2b6000c09bd2b60025e15a51a44259c760ac2e00014724e1580012b2b60740000314cbd5302a50100741f856, 0x14cf3896a9a86efc15633042c91c3aac903a2e01f83656d42e5f32c566ccda98b8000b19b9b5300056cdeb9b6660000199e3766f1f82ac14ccc03a80e978a6146cb950f2dc193cc9d8dd83686b9accb0002dc0d61ac00133, 0x69cdb88821775473863ce1664da00002206c1e9b23670008ee14b6400000d5d8a66a6d841b362000b19b0b61000b7e223610005adad35a000434f635a00000c5321ea161f959b535920018d3e45580000199e3782a8ddabb, 0x7de2cdb60003772d00180e3786795621614cfc1983cc0ea0ca6fa7f62c4ba5f28725c00008819006678de1bb010ea825c2a9c2fc041b6b00047c4188300000c071bc33c2e006aac42c0440c9bb010aec532c9978d69b1367, 0x686dc5b880018a2c84e1b53eed34bc10e3051cdb8800488dfdb600007ef34ad10f6d00005c00d006678de1bb010aedb436b22056cad0cc978ad84fb5a97a4b81129a6d84b8001bc37600ccf15a0100385333242ed58a1390, 0x51000ccf1bc01caec534401380367612e0f4dc94c29a284f6c970002fabdc97000006678de1bb01caec5c01901aab09703f6d0441b61408f93025e2423c2d69b3b646e212c4fc768bc9945c0000066ee6019e010299a2a17, 0x978a794ecb62bb52d5ac219bf36d3c0290004e0e61bf5d14744b2245da8602338863e865128bd6767547c2dd5ec354430e202ecc58e2f7634f30ed8fd248a6a20ba6812adc93976976a34938001385a5d32f70006ee5a0b8, 0x23f334430002660a41480027073093897052998103bd686adc1480067649c7d8602a64e1c210c1f825ce61bf5d14744b2245da8602338863e865128bd3aa3e16eaf61aaba4430175ef1e5dd8c556f1b9a2bbd3b60a66d441, 0x3ee8ca4182900047dc7927000878ded0ba12acc7e000006678de0b8510c705500e14c2190f2c9a16858d287e634585a748210c0000199e3782e14431c1546ec042bb14d2d09703f06cad9b582969cdc825c8210c31443000, 0x1543154b40a4845740021f9ee21800003053428430290006ec018861f92d0cf1bc170a218e0aa14d424a792e07ee6e150757e0cc0430002fabec9700037600c430fc969300cf1bc170a218e2bb14c1e84f82924e0fca0479, 0x74e3b464c28248cc1e6083530036762866ecefc369184581b40000333c6f004029220330532bb044d384fd0939c56c4404b376da05c2886382a8071913ee575d38c98509949235279820d4c31201a859a581d6592f8ed800, 0x576298dd9bc33c0a488022198d384f95ba12568431db0dabc5093bf166340528e78e22e10b029000b185c0b8000b7e248b800000ccf1bc0100a4880cc14caec1134e2b6218ed89f110644ddcb4096da05c2886382a80715d, 0x603870bf0720508c88000520205348e0060395d81950c790c23ce0daa841e17a1662945dbdb170574a4d18a2eb54bb00001000c663d913e39e8495d0000200180e762e40820b30008001e03c00047cbb06d0000200180e, 0x99487c663d713e39e848b8000554a54b69772cd4721f00000c070bb14adb50b0b879e2a8042bb79c575441102aa5298e5096c52084f83f28086641a322ba000a3a4e704864000a42945280011e0a614c002c68a076c00008, 0x5804b4663b11a02ee071de17000078904312f3c660000522e059811542f385c0002ec00c070d014a2ecef3cf2082e2074775422e00000832200c070a5176f3ca10836da8585c1db05229a472bb4ca14cae80d798a20c4289, 0x1a870ec1102aa76c2b0c70965010cbc11da7600024c64c76c00003718f5c4fd0997a73944cbe3b000081991322000e44b03220008f089112000be83b076000ae9762ec002aec332ec0004b1d82ba00014808006038bb0b8, 0x764f041d8654051dc98a654be2461d219000b703286500000d5d955a160205348e01c5e90b247106a047eb3a90485cd29de00000c070e11762946802901029a472bb50c4b54d40e846461013500540b0bb03b20e2261f191, 0x8ed3092f9f7928a340012b2885100012b28c518000a428c5180024c92a91c0000814d23841a171face90e000006aee8487a2aa44014808032e900680e1c22ec680b814d23a5dcb397f339a9b8b28027cae1f71da78465343, 0x206c99930003912b5930004005f97d800266b616c00040e6c8c31c84286a97451d12d5b49c31108cc890d32a1a4b61e2b97224b60001100220668594f90503532a98000aecaa91021c4921524707e500a31448e52dd4415c, 0x570ecc741fa0004401f9404be32a3ab260004ccc08200400015d955a1653d59910032038708d05300fca00ed64d1c932b2c50303a3b2d84248c9a5c75530001271a469600127049658001442308ecb612fa7c5f6c9993000, 0x51a7e9980915300fca02b84cb03a3b2024248ca419de0011c88e82057000006819741034432650a67852fbb38bc27d4c000006aecaad0b29eacc88008032e90070e11a02999d298040079014de263038fd15c0a730a0e326, 0x4ca14d2fc5e13e4825e8ca5130ea5f4b67169b81923059f2dd5121c00131e071180540b0bb4d50765710ccbe59ea340011f5de864002c66f47e800029010065d21d8006038708d017029a472bb220556859de432acca7a1c, 0x3c000009a25456be122a4d17a05d769cc61e7807130a20adcc4587f3c0000ec008006aec531de71c8728487a13ed38ef000006760041de71c12c0681901c3845d8a51a02e0148a691c73873d0b5668704317a3c27ea63a8d, 0x1700a6472bba132ee59cbf5641e8f038b99cd4cae09f764cc41d827112440a494087c9f9d24d51da548fb8521ecf04104de1c89f27027551ca568d8f60008987b0f600081c7b0f6000938290520004a4f01e000040ce79e0, 0xa697d0e3a48387dc743267665d8002665e32510e00081c5d8f217600000c071421c2340042bb718ebc881552925002b14a8b03b66a95c9847dd933c181c998f00000107600180e1c2294ef3db28420cbd0a6660d005d8d0, 0x390fe11580000742d5997a0112f544cbe96ce2d6786c5452ddd928b0d80025e86c57e1b0002e70d81b0000030522e0071d83bcd0052bdb010384a10832f43d8f01cea16acc430e70963405348e576440a4cd52b9308bb265, 0x2999d0087644c43292000000c070e1176294680b80520205348e3b0779a03db284cc04197a1ec780e70e7a167ea63ab310c548bb3d913e4806506c0a64ed3188987d37e5abb25109f53faa24561d07b00023e8ad15800, 0x1c23d8cd1202b8ce8361522f542a84a175661b0000a605200c070e11ec6699d0a5208d405c00891c570a95090d839e6386c00000e855095667390bcbe96c1b167a639bf2d53eaa29bc1d036000006aec532b20f427da3952, 0x3ee905e0a8421c0800f5443bc78172ac35c07e82fa834408c02f80023e88110000390fe9100002fa880fd000a8350aa19e0001572aebb63bc002ab9a93520000438e718a68ec00043c696859760002e01480814d2380180e, 0x7e5d84325f1ec4428110213e914001292044080023b2044080000630a409ff9020008713f3641d03d8000035923f036000006038708b80520205348e008aec7b19a674480a995c0d8ebcbb2173b0440aa9408b1308769a9, 0xca9fc001405772fa6121f3ef31d9338b0ad2cd3f00001017d6000301c384528117b65084197a0d80a45348e1a02ed50c3e0a612c432454ea914002654e8bc92fc284ea0000180e14a045603db2843405daa187c995a00e1, 0x440d83d245164a0c971d800047d41a83000721fab95164a0c0024e098914000b80520200180e576340528bb1c217c08aa14e8b021f3db28420cbd2453b09fcaa85f0002999d00891c00d5dbad3b0440a4c584fc57263131, 0x5100f2419a140487c002a639ef24d08004886842b00001000c072bb7202cc82149542da4ae4be5dc87c15cc70ace2e5982b0000200180e5764b5c838e230410aa94974a099b4a7e2b89f8000030080215d8a671ccc4ec29a, 0x2aa0ac158002f49f8040a691c00c0200e2200981f940056a196029a836541d88f13126682b21f7f8a24ae0ca7644801d8891642723b364992f452d1e187c0ac0001a4b4968002860060100400e97d3080e8ca3ef2eca7c76, 0x440d83d12e24e0000400301ca68a139005600001abb05649caa82604c000158b80520205348e0064401303f2ec5010bcbc9803293718477a7de419b821cd34130000060105333124e1f8938000be2e0148035765e8361d8, 0x4fc000534e16ba2cd3a27e0004400182609617c5c029008020072bb14c3f0d287e9c2d1dc815c208525b4a1f00017c1582901029a470036acd390b8fc3b00001480814d238018040fc85e5a26e24e49c0000304c12d5d8a6, 0x74a065430f1208f6d0f80001000c07274334ec4ec00014ccc1a689c25c00001abb24e760aa92e24e000018260960a4040a691caec8821f42f2d13727e06c1e89712e00029814a6e0060982585f4fc0fc9709f6dc3e8b4b3a, 0x97b2d531a980004400428d06407832c837640fd7941751a00001abb2aa44098cb718aa2e5b4e048e3910328d000605032060006c90320600089a0f28b001309fe27e0007600400301d06ce23907444610fa1f0003855bbbf, 0x2aa9f920a841703281485f3b00ac9704b01029a470043eea34ae15296d424f0280000a60f04df4fb3783a0685447800029f0e137aa227d3c0b0cfd1fc500afcf0000476afd5f8002dd22d5f8005d87f0fe00023c1c038000, 0x69c098001d8006218bd04b0094244429839c904651f7512a125b1e00d6a2d1a4b703c780000b218a0e51a47307e90a0ea340008981c8390007600180e14c48098811542b0032af098ccf43586b00000c131272f41b0432bb, 0xa40402612f06c0180401caec531d8388e88590c580a8585606c97e9f8a782539cad95905f8e43c0113a466e4089d8b800047cc385f0004ac128250000a40400357629a470b80be098159272f41b09721f5007803d09f, 0x4c25e0dabb195160c3910044cdc650000060385c0e105202013097836aec534582200882fb3b3084ec1fba420461c0000812f06c0180e1102185643819449dd20194ccbc62d3a250497c48c7319400008aa14ecbc204127, 0x14c3295907a30e54a2c34322085c2f97a3089f9d20ac24e0a40002919400d5d87a30e2e01309731c298a90e813e4fdb735342e39d44cd72a40009593f27e000040a6678d140889f6e461c0000301c2e0708bb14a34014808, 0x99c12cbd12327f2f814ba48401b19e02900061029053990abd5751a0d8002030115429d1772f083b321a90298100a40018141a0a4000030082981302943c3f03f06c68e4fc130000060385c0e11763401480804c25e0dabb, 0xda4ec5c00042c5e8148030081f8d28fc43c0205333b09620c08a7458107436a655dc4b0418000062980207e34acec25a162f40a40400e8404b5328b383a3847e883106000018045674243f1a543c020070a612e67a0db3b, 0x2f420cde00343c098b2cc20c0a1c5c00700a858022b3a121f8d280814ccc83698427662264a881941a09191027e31e0686d0008e9192884ca97d34ca827e000040a671cd587402b2460008198d194000040a6542b00c4332, 0x474fdc14800206c1091800276b41ad0b8170000548b8170001a3387170000148030081f8531a50da48c8833150c5e8419bc43c098b2cc20c0a1c5c2b3a12020073089923a116118208eac1480001000e70b8909648c00029, 0x36b06c148a69792d09db326782b13a35d83a08062ba22a400081971106000dd9659801b4000260060105321e34a1f9598294fd338b282900000c0207e1f88781317a42c20cde16500a01c3692d534540ac02917048d44232, 0x84004550a745e0d760ea636a461e0420231a000ce96e82261c0002636a5960311014ccec0441b6780453a3546bb0744f84a96a5c4000262a475053165676020dac1b2762e19933c13e2b13a4b56bb074250b8000098b2808, 0x91c4c8598e11ce2e5984d75303a05c00004c594040a631a2b2470530060a59d886484548ea1b501c04550a745e4d76142636a461d331c42642ec990002064c8990003904c89900004c548ea1650106d60d80301c298b8853, 0x676020dac1b05200c070b9022a853a2f06ba85cea4bd9923a0e233d30e1b85c80004c594041b58360a5d22663092f0ea4bd9923a0ec0b37442b062c1d1720000180414c0993f1651073399d80836b06c071523a82e0c68ac, 0x8fe750560534ff2f6648e82a40000441b006038533326782b008aa14e8bc05ca0238902068132000e8a028c5172000130034fc594041b58360a4020a61062e05cb326782b13a17183ad74ea0c5968e88100b800029813165, 0x31a000043a44cd06c0180e7442e4708ac1665c4000260069f8b280836b06c070115429d1781527442e4708ac74ae408c1520000440180e04c9f8b280836b06d50af04e84c8148a64cc809629c4674340528bb42f021eac3e, 0x2b8aadc5cbb1200016f1b97ce8b00023b6ca87c0000301c9f81316536a548b899a264021d2027308aec532a912145e8c21f5aa240001aa6cc87c0000301c3845d8260532f0ea0088364a13b11031b160741e00005b8cec16, 0x2ca6d45c03f264549d226604eec8b88911fa76070890660d0c5613e096a0a5b11d09c12c0000301c0993f16536a548b89d814a66848829264021d218497875013bb24cc0660d8045307801e0909926366ba632312e50fa2c, 0x14c9f8a90907485c5372661fa762390e1504cc0560900000a413008006aec5304b56cac8aad0939cd15988b833d06c2f93b308409d204b0004345c0b80006048f8b8170000da9b70c0e3c2a8b80000a4130080060385327e, 0xf53001300021a1e83d0003026dc3d0000060981486d0100385304b2f485a604bc9684c8c20687489d05cb3a58a12c0000357612c3d5090089141b022010240e73bd8b0998590c58e412c0000300812d22abb06c0880400e, 0x5fa419d133a09007c24cb9a9a94e6f4b49c69f2a7cedaa207c000263a33744b80301c4b8a102b14a2ec70bcf0966f04800004c7466e89714c4b99d0fd096000131d19ba25c019015762997083a69c0a40000304c0a4259b5, 0x1160ba9c02f0f03d06ba7717f4747b841180b8ccaad3abe16c21a4060c1117e93420cbf82d01f331096038286c0cf08a180146d509292657607c000c54ee0b85f93811630171841a3a3d29c0f705e6543c0d75a610c2e844, 0x65c28eb7313156c787c8c1af4b66b1d785c835c51800abf5f455d755fccb4ba8ab0015a2beada5c758455b0baf46cc55800abecbab457d5b4b8d741f615ab891fb24aeabf8bab2065abf58a016622c08c78a300001925938, 0x17f4757408b1803dc2db095f06557f031088bf4831341461698024060c3e03c0d74eeb4c2ea4a61e2f97e1df5665043e18544709603814050450ff3496a8b3c888d68b72fa3cabb3a4ac8c041314600174568afb57d71ada, 0xb22fe8eae81161e06ba771ee16d848c05f06556985d4941117e90617cbf02d321268c3c53aeb3bec017f2b32821f01886203828e514700280a08a1fe86ed25aa2cf2232f8751d3132eec5180000c070310f4a700bce0059, 0x32a35d3bad33e6bf0e989936c74aaf85b086901831662a6169908a75d677c3e2b303e188518289782ac5600059eb42688ab000019258c505e16990cca97d249568ea2287fa63bbb050445aa028000019258c51e94e0179c0, 0x27022c602e31e9474225381eebf49a30f05e1e0209951ae9dd699f35f874c4c9d2496169908a75d677c2e87c5662b1250479792d0280ab4a63aa5ac681902ac0002e17e4e0458c05c63d28e844a703dd7e93461e0bc3c041, 0x1e8701d20f81ab2f25a37488a11c311808e12481ea916832d8750140000189c08b05d4e0178781e835d3b8bfa3a3dc208c05c665569d5f0b610d203063e6bf0222fd268c3cb31b63a6264558105ac051d20ab000018170bf, 0xb610d203063be7d02e9065fc1f1598105ac02c0a01c0aadd1b724a1f012024c256795343308c158a1e5ca539bd38d3e54f9db544058000b4c86654be1d4ab59d9cb344aee13aaa6a54b45600000c0516b010a700bc2d321, 0x14ebaeaf85b086901831f40babf8e03746e49287c01f31ca25b70280d42301ecb684a3a8d733b8a46000800000c2aca9a4b27022c1753805e1e05fd1d1e83dc208c05c66546ba775a67cd7e05a6421117e93461e29d75d5f, 0x60c77cfa05d5fc1f0e02b30162d80804706218851c4586e0a25e4b43006155203d522d065b0ea016000032b305c2fe8e87c1e81109c08ba703dc602fd268c3c17878082b8cca8d74eeb4cf9afc3be92c5580b16c54c2d321, 0x1f5155a19b82d20367647202115d441830cc4b5eacc7294050001e32c091127038020000b000b016000030ab4964e04582ea700bc3c0bfa3a3d07b841180b8cca8d74eeb4cf9afc0b4c84222fd268c3c53aebabe16c21a40, 0x192120001e3082104001aa8601040015f0d40f40015f1180d4001244ca064068117af0348802f0003bc240280005812725d03e000300263a33744b8032020100400e576298bd1bb5972fd3f48e0f802ce70356764417083f, 0x6c8fc8780003be6585500000c020149806941301f43c180809d15762982440990408824848000154db34e092000018145feff0024c05666941301f43c014301d19ba25c80a650500bc9603507aca6702f24f69e4209de, 0x1029a47003028bfdfe004980accd282603e878e8cdd202120b4a741faebdeb9100ab38123a7b4cb37194866090000018145feff0024c05666941301f43c01480a3307b3702aa7b0f097c460550009304608c00061a4c08c, 0x1460005484b0960012646009600077a0006e0dc000c5164272858ec06f0e41b80012e0205348e0060517fbfc0093015982603e878029d19ba404258484cd2a42acdc2209ec3c4e01180f52f9db090000871b87ae15400097, 0xe41c8001993262ac000260060115da330e337051a4965953676d4faa21c40009704c00c070e10900ac24000647388240000060100a4c05666941301f43c7466e90101c2982409c18a3841b84b3b0db9198a306e000f1cc3, 0x4f61e27c08c484050000263a33744b803008298300050293017fa1e03e69559bfc06e6f0550480821c4971240e428c0a0006461c8390001485143900062ad10388002a609838ce01569ed3c8419b8324391dea96104002e7, 0x2c80884b80814d2381490101c5a4ec014090340528bb4cb0f8960370e20000c82904c7466e8970064055dd095640513282f3b60fc1bc76090000afc9a06e00001abba12ac814890028098e8cdd20315425a3307b2ce6e4be, 0x60115d8222c81f0b38711189945180d0901c40000304c4049643d06e28c0000357742559029120098259b881291c1fa330681e04600000609880abba12ac825a3306828c3c03f0960016f9e394c1e0000260060103e2bb, 0x62e69d6580b8aa1f00009701029a470263a33740190101caed4d0fd2840ac52bdb0224803e2e10741241580053425c0180e284098e8cdd056295ed80d2483f44810100829a2aacb0961f159b170f80004b80814d23814826, 0x7b6198a494aa2c02c000ef0a2144001e39fc2b00016016c2ac0009704c7466e8a6006405a711001123814890576064068112401f28484b564994179db07e0dc1a8a3146000f1adf95c28c0002904c7466e803202010532b3, 0x14c00c80b4e2200a4482bba12ac8332650966e24124707e8cc1a0780f000001abba12ac8148263a3374808042582ac1a9a56521980009704c7466e8a6006405a700891c2400200e576acc3e31734e2ae762cb0162b096851, 0x580195edcc629202c000a312e098e8cdd14c00c80b4e220022470291200395d80ba121e1592c0118994144572582ad6583507abba5dcb69c13213da7915a2da7b1de7203b40580064652c5b0003326a05680012e098e8cdd, 0x2580d4bb0500d60a0002261d21ac0015f0a014000135390664d918617e1643dd1d4ee4e12032a49411c280500002a41a8350009323583500057c4502800025c131d19ba2980190169c0224709001caec5180b0d6480988a5, 0xf94243312d4ca1481abdb8ab0e5439495960fe8bb1775eab8744c8992140140002c09bc28000646a981a8350003601aa240360d4001d63b843175c697b8f603503500000c070a51a00a4131d19ba4055d8270a20a206c57, 0x14d23838b4e0164404e0c58aa05165ab362e02c0002b12e0205348e052098e8cdd0064040200e69c440058912d29d0cd1d805012159b175971554080b00000c070a512e098e8cdd14c405a711001123814890008aec143b2, 0x166f0550290064040221e34aace7088c4ca0bc963ce06e02c000263a33744b803202aec53110044d38140000166f0dd8263a3374019010082998b8142ce0500030e028050001c888a0500002904c7466e89700640402008, 0x14c8e41441b67804550a745e02e5011c4810340148003763ee6002800002c01826202010040a603e69670b32473018de2a78de59db901901b23e2aa65028000018040102984b829028694144e1016cc80580012e098e8cdd, 0x5760501111004c404040a6053239a706d05200001abb028088880262020205348e69ca9c2880001600c1310100802053014053238dd9bc0dac5c28967028000158480a2000e447d0900007108b5d00ac0000b04c0200180e]
private def sub_c_0_5 : List Nat := [0x1adba2aa65248315a947046210648a8809c808218180000ae3d0430003bc0c0180002904b51d5d022cb116322a06d8c84517cbf09b9511dc42c218186484302230f39416eafb061f01752517a0b4accd1a5d84406000003, 0x8789f0bf0480520000d268082000698ff052000058198000600000b006098808085762980a1100440620db3c6a80440a00004c1451c8030080a5599a503e0610f2bb0280888800b202038531bc1f6a9c300054fd309b9019, 0x3fe1060301361ebf0612257465ee7ba1e29d3e27b2c4a28924f31a49771795d2658d00a4001860ba1040021b220aedc8a772700b8f388b17f204eb1dc3ba7d4148c0a3ab8d942fe24c3b27b9b432475689ab0082b1cf2d15, 0x820000c00b01106c1300301ca853a2f0172e891c8e174ae408c04300000d5d8265c24400580801ce913328291a104001600520a40002900a86c882bb4ee4e0171e71162fe409d63b87ecfa8c0a3ab8d942fe24c3b0da175, 0xb6001531cf78a168002441281440002b77812000026082b2c0181801663814abb5c24400400e4cc808e23a4998ef4220d01771dd32a754be1401f8f608a00015bc00880000c00b01106c0180e082a8421af0404712040d0, 0x7abb91884421cb2c5c8440002a4208410000c1f30410000600598e01106c0a00304c404072bb220b84148415968e4228437482cc13af11a02945d8e11daec8243a24901442d34b4389942dc3e96a0dd5912c052000b0253, 0x60988080e14c111330434722e4cd1d84443405d83f810ced3b0b506e104218000889982181404d24c0580883600c808a669ccc45998c97731c738430000600598e01106c0a00304c404533a49989d1ea03f676d745a841, 0x3782a81784b052000041bc01609801804576088b38185102823e019030000130035760e8041bc04402c021678de8e553b1c8f20600001401600c131010080215dc1b0300a4219642ce105ea0370100000c00b31c0220d814, 0x636c227618308a10c0030e08a114001c8894114000a90881100024c8b21100030e89010c000030080988080854e298dd81862e07cde00b03203414a398ab1c13283a0002980c026010a9c0190101adb8021bb62eaccd281f, 0x62e6940fa1e37802c9612d4ca1058da39154c724100b00000c02026202021538a63760618b9a503e6f01d04369cf38884e10740001300854e6ecde03a08600c0210114c0618b81f43c02c072391f70dc220604ca14143c55, 0x4151c40c00001002d0b00b00000c0580b0003bc0580b0003089106001600001bb501000001808074a200580d0523ec028074647851d01489a00c00006028050005353d00500001404c0e81ba880060108080854e298dd818, 0x6e10c22bfc0900000184508a0011304408a0010a0dd08800126043086000c34920860007d828082878140000061042080044c0e8208004293086ebfc074001271604a40a40030e884098000fb37602c4b99e16f0c5a922d, 0x10c422bfc0520002400b12e0457a80d03301e381bb1f60a1440607d11018d9537400601302940259c0fb4162e0dd7c84304c00005897022bd40681986d1541fa6584123e381bb1f6a203015303009814a012ce0a05a341, 0x1c9940680a0187852fa540291842e80009025c0881904c9942eba08243181402600002c4bb1b51024459019097014b600f01ca15f405b406469ae05d0000440cc148fe1682d800488800c505a00025cdd8fb0510601484b, 0xbafa02d86a4161ad0d86da604e95f3dea2692438cc76c21e0a787b04c001532de7381ec0024e28e9b43c0004101c438800412798388004374568a2c40da0010191a9641ac000660d4e4c35000a664e43500000636433000, 0x2d6e342e8000062642d8000160982d8287d05a8dd3a004c0001300b12e0440c9f080e9958d89180a5b00704837416c0047c8245fc2400001625d7a80d0321201303f8802c848a888e11f096a6522012e0290e2d803c07285, 0x32ef409209000000c4608c0005ac4508c00081c4d88a00000c3e07c0008203e07c0008504d07c0000982e97a0b61157f82901625c0c86a0d6e80630b48de1c40003f1fd1f1082888f21ac0016a13ae80350000061742e800, 0x4c16c2e97a0521157f8714146e88807c11802c4b8115ea0340c84b1202501fa2d0311fe3889a8dc280681300ae43810351044ee01d8a367210c9684b0005f51e0a300040d280a00008ed8809a000841e846e248250000b4, 0x8e020258450f81c5e6b4e14c2ac0015f602298000a90e21c4000307b41c40000309612c0014709612c0021418612c0024e08e11c0001103225c058260b6174bd045052bfc38a0a0970520398933468132c7183ac3413000, 0x3d62fc0017d44e2f80020045e2e4005592862e0001106b8089a701c9702d8390631582d80015d2422d8001ba220098568290b62cc5505580a2b4000031842cc0002602206505414312668d00cc0ba1f10b47183ac3456800, 0xa2d6a0ecbd09a2d80011e09a1340018102a054000ad374440132f501a03d428290b62cc553d779afa14b31a5340fd440b6170fbc5c8be0f6300228630e2d38530630002fc08af54b72ec293186823000020817e2fc00209, 0x3854c2e87c08a231051ba2200457a8191688b45b341170a610bab596c2fa0eb0d184c2157853187038820b60004a4618c30008edf98c300040c608c2000722520c1000244270ca17c001a8b5d1fa2e00016702a8065e4b4, 0x4c0355605b0c00702e87c118828dd110022bd45b22219056a0eb4802ac35a08b81aac22640c20d060c650b60001743e08c04c0440cb5a0a7322072af208624618d50004a4640c80008edf70c80002b43182601aab02d860, 0x8edf58ad00047c31863000721f90630006e88802615a18c238b301012c300453a21f03884979a298248000c68285691004c04406aac0b62302e8600f80705b03f340569cc0151a02ee118c225ac21ab8530c600056863, 0xd27511983942354001ba2200980880d032994923d70b623014a0a6a50388218918618e3ba881942b54c8b60006e88802602203424a65248f5c2d88c0ba1f01484b502d488218994230c31a881942b54c8490004a4568ad, 0x1a410d00d81ae30df7cca546a2051b59120ee029053a2f2f5548d9000910d80d8000308130115ea0340cc7781c3554410434035c480c3994a6451cb5770abd5931696c354001991ae35c000d336235c001031aa354001c8, 0x38354968d97303986ea88310389ad0d500047db50e200016c148e10c054c4611004c0457a80d194374a10ad7a01d5a88150b12f06e80025a0997a8c3546a65accb515a149578fd0f65690b96707ecf86e80025a09808af5, 0xba1144611004c0457a8191aa3409830d75630c319a01b035d519a19943646ea9a20ec1c740b4044d041e08d2463540015d8483a0000265eafbd9c83c1ba000968526723640005b0528282e8450c02305b1ba22009a388c2, 0x5ea0345b0d5154f5df4296634da14d2881c4d68c40e91d4511ae022682d399f0ee0d12e05b00023c184770001523a875000499158750000063a47480044c3747480040e3786e8000b60a5050d53122edcc0d500016c14a0a, 0x124dd11004c0457a80d16c74553bd779afa14b31a5340fd444871aa114749881dcee01108769d2d4314cf9a02fd4807b96807c248002be188310002d67a87700007ef5c920711d43546a8002bec0c6a80037444013011, 0x2f46ec2e8aa7aef35f4296634a681fc870c41c8418b60f6235670bf092000998bf17e000d513617e000a3cf016c000998640e40008817a0ba035eba9a90e0fc921bb5ea040600d50e41ecb381f67d378720344609f278862, 0x16c0002482601a11c598082f411425aff3181a8558fe24ae821502f16865da688d0680bc000a911a234000307b02340002601a4402480e0c4ab00404b1564042480057616c46041982ac83100022009808af501a6e855849, 0x7d84b46000016c16c2e97a052180a987c1181243502f04cbd4068197403f85f86b2b4070d287f1808046ab51534fb1ab83c0d600118074194354001cf54cf20600002664783f87f00040cbe0bf0000bc248267d0e801fb78, 0xaec5982f0833055904900000c1782f00081c6202f0000341302f092038312ac04c0002486b07e2d1d00490002d82d85d2f40a42482601a064358c61803f9fd948a0e994cba88306fbc358000d61243502601a2414449f, 0x5ac6a8d5000434ed0d500047dca8c40003bc600c00003b0dd0c0000aed5904101c18824aac2c2f90dc46e9d8a585502616c0fc4f49b8b4d204392d7b6509f49400cc7dde08b6000e9a04b4816c0003100e534509ed86b, 0x9aa071ab0ee6a01b8370002523b8770004b8d60770001523907200049916c720000c403824be404cab27606b15aa595d8b6220089f483f1c8f656012d8aec4a1bb4810e96952b34683325318b60004406015b13e3106a8e4, 0xdcf64808d50d21ca5a0690000105b0c82ce0fe84ab3982188070497c8099564ec0d62b5b68bb2c26e2372961982a9432c025ac4a1b93054aeac373a610c7dd1a8858e61b8004bda121ac248625764688cb2b59a39022cd7, 0xd2000348b697a188070497c8099564ec0d62b5b68bb2c26e2370cc576f39a03db542a9498149757169959e40dca280e0d50e52e0370001de1b8370000349b0370000082da84ab397a188070497c8099564ec0d62b464167, 0x10ccac13b4208055451cbe0dc000af8400800005488610c0012645d10c0008800e0c412556161370f905502625ac4a1b89e54a0fdc4c8216a1b80000e0c412556161370f90550260d24403712d6250dc4f2a507ee26410b5, 0xc1ee8ee000b005a9076562d40002601c18824aac9d81adf206e7d21a474b6d1763315dbce7b2a855290116aad995cbe1462d80017d45c2d4000691d2038310495593b1b68bb198aec1306e79cd01edaa154a4c0a4bab, 0x1e21880002601c188248690501ad32b5286f169508f15020a00006905025c2486201cc6c4896c80a1ac000490c40395d826198ab1f24ec6da2ec358691d21b9f48b625ac4a1b8e4260a945a9010e23ba3f0690002a4770ee, 0x1722d44f00054cb79ca0b50008011409e0000a01347c8866e8370000d24b53286b122f904b96c80a1a40002804cc6e1a8979d8db5eda2d290509f486b0000a013437510a843131b86a25e763126da27916869000d4940c5a, 0x43011a982d49a93284c8bd38eb3d684562f4845488619683a4241ba048dd412000568ad6818e90011fc8c15705c730df81344a2f45b10c316be0eb2ed02e4b5304c759ebbcf94497aae3408ba417a0009aa3e16c0005909e, 0x4c11fc748f44df1587b0dd1e8000b74801ec0009aa291e8000213ca1d2001120485784dd7f096a3a5d5878172a26d1269d540880a7f0381f734c1c00030c5b96d84800003c074704ca4b63f9572187584582e5da62ce630a, 0x44a3d4242bc2a2a14070911653522b4ca1f642a7f28e976aac73b941ce001120485784dd7f096a3a5d58781736804d12ae8116774ea9514cca2048a654c025d6a8388fe3a47a18a4deeac7b2ee1bb328748004cc6e144265, 0x710bd82328501e2444ba3d45089d754d464a3ed0212196654d55a010900004b96c8a6a15331b821ca2048a654484dc4b02d090af28e9f35fc6d0ea81344a3a41c47f3148a0738dd7f83ee0418d1a20e00022412d474da013, 0x710c7ceb2ef0489c86097a71a05c0b80012e5b14280f4cc6e1440914cb14c1c0cd5d255c1710c02ebb4e638808c7596ea1837ebd98f88b3aa415390481831fc7c06440880c90b6f96654c19aab40205c002e92ae0b976add, 0x3aa2d88618b5f0bb56eb885ecc28eb2053e52d0122af41a1856147c5600900008b270e117451d42a8604aad76f6090000975111c1328912ae0b97690c3167318509680b1fcb600f4064857528537046096a2416cbe10c046, 0x268945b10c316be14409112e05c0ca6680a9961bca171a265a917a08935269a38026000ab82e5da430c59cc6142594409112f1c23fa6580a5b007a85406ba890817470b996acd49942645e8242f405c002662ae0b8e61bf, 0x5c0020eb7e4ca0900006950a03c143e804c25c6b31b122a2202a6621c1b84f44602e05c0028812e04e3f9d138a05c0017d02604c002881222c84b813744998b62c174803a0d8111ac2f1ea17f168eb4098002ae0b8e61bf, 0x88120001292d61102200021a1102200023c47d1b844000824eb838000a1939833000098174375100a1f40aa634c71bc0245ee494dd3cd0480001426502e0b81fb7805c000968264ca05ddc9b81540a1f40245ee494dd3d9, 0x981743754aa854406950a03c143e804825c0b8d60667c0922668f26ea1b3d00901921185a0ac1b81200048a1919bc7104e469dc06e0009392c864000314920b50901862d04800093927861000a954407b16a0f01c337, 0x1721b8370000500b81302407edf892c37542a2034a857d0bdd8d43512e4906284882116a118560b41904a8991845e839083132001531cf7842640010d12a254000d32e6254002094885c83200048866c2b0000c81845a848, 0x53a1981c000354d783300058c1843080026660631861000048060661ca0480009c0500b81302407edf892c3754aa8434a8501efa1ec89702e7c09206e0f62d41e06166f1681c01513c17d4781700047e7309e0000a09283f, 0x49c51d288380000a0170260480fdbf12586ea854406950afa04e01750ca6a3d8125501222d4230701683209516a308b387269c05c001691380a0170260480fdbf12586ea8434a857d116a118380b42546117a0e418462074, 0x480001302e86ea200ba666387c04b8170000a04c9ba02e05c0002805c0981203f6fc4961baa5542a2034a8501efa00bb1a86a25c920c50900ccf845a8461b82d06412a2d41c0c20c25e80b80058c184308005bf10430800, 0x1d00900026604825c87028542a94308697d20fc5a3aa0c20007f1258401a4000170ba1f0bd26604825c6502021c2305685b0c0070dc0282206e9f4b5607e59c0ac2005d2f026a9051f41030800372b79ef82e00101e382a1, 0x168ea8dd0802ce0541707b978a3c170000ba5e83e08c3103894806e000438dc03f2d43f9e8061000439330170ba114bd05b0c01f04602804825c0e0ca15a0814fcb60c248d481889932f5602b15641a6653e96ac41c1f84d, 0x480000b8244c04b53282e12e16c2e97a0528093307c11809908c140a63c4821896ab1c44d0570e4000140610ba1f0bd0a021c998460ad0dca841711024aeaa4d8b405c0008708c15a1b9508280c21743e0204cc6e0bd3e9, 0x26014d680e67d8309ab83f392ea8620580b00002d85d2f40a43e08c050b01f79881c45209813b05cfb23bb57168980b387b0e4001221ad05c0000b85b0ba5e814a020500981226025a9943082e12e1c950a745e10760430d, 0x2f40a4c1a881220a250b5261b0764f03f0b00000b85b0ba5e8148600f80a13310e4040905909151060cb60130381c82c4a10d2d4986c1d60e0fc120000e416c2e97a052180a98450f8230140264c04b5783ef310389d5948, 0x5a0071f60c26ae7241f8b41890742304d0260000184608c000b584608c0008684608c0009984608c000cc9354286a8e41b230c81c9c322434ba28e896ada119950d25e8164bca905a07b0474b5136379bc84600005c2d85d, 0x2e1743e17a1404b42d82908a230371881c42b5680fd2852fa653ef0b11f9f60590004ac2c058000664a6900577074928580000900b85b0ba5e8148450c01f0460281642454418302616096a657de620714052904c0a1053, 0x4cb1b84b8170b6174bd0290f82301449b24afa46415a284abc61869000164098244cb1b84b8170ba1f0bd0a025a9802d82908a2301422d17726c928c67d2320ad14209aad59bcbe96c0f14885e9901780001304899637097, 0x11c2b54ccc918614d48104978d8c3cb600b2000998790f20003483f0bc05c2d86002609132c6e03825c2e87c2f4280968291180987e94283a30c392a3532d565a84d55ed750b88e0005ac39072000434f907200017809824, 0x7df2d97703b54aac8758587705681f8580001640b85b0ba5e81493020908e50aa10bc0000982402e16c2e97a0521f132c6e12e1782c8c20c64c02c8000bc165508170b6180098244cb1b80e0970ba1f0bd0a00522303483f, 0x52160c482845a16409a8184726d8685e00004c120170b6174bd0290501604b8338dcd4a38927414a04cd1a08201600005e0260900b85d08a5e82d8600f8230650c30c6a8d6ba999952d50f8ad55e0714d0fd248c5a5e359, 0x12260cb62768ff1c49835261af564691c65e4404605d0f85a26c89a02e0fc5a072454865ae184044d5012000498be80b8000500980b85b0ba5e8148240261642c22d0bca856049e24afb1ea0973751e40980002e16c2e97a, 0x580a85f786e2842b434800580a84140260bc9964d9257d8f504b9ba8dd1f13305e000b015082804d27892bec7a825cdd4708f29982f000580a841305b1f6f382c80004c9da3fc714ccd4a3705800004c7d86012e0a0130b2, 0x580098099bb0b20a42f1834ec180143e47de2302e87c2904c0c40e27d92863885305c2d13001c6ae1ecb382e0001795082845a1a532b52942178002a15800981405e45a9d8099bb0d61743e0a00d225e3747f4cc1a40008c, 0x8e009000097050099780240b08b45d8598f2440dd3d404800017266404b05d585900004cdd82804ca853a2c00b20a57805e3069d8170972d91fe388d06a4c3434c8d012424d5bac816338170004e8bc442af28141a4002a1, 0x4ca1896c378e016c4605d0f818022923038094c1ca1260c346186393cb5c1fcca5a041d840e862cada5b058000a689682e0266ec650ad0eaa414fcc997b2d9592b1994b3c83d0004afa5ab03f09a3a01280012e0914312d, 0xba1f03018808a388a993b5a01653005e7de520983ec1842d0e4cb40d2cdcb38240008043da8f0d20002ca650b00901422d306fb24d9250bc0002c02405016516bec93c4942c8000b0091f7ca12601640002405c04cdd828, 0x266ec1402605216c7dbe8154a598d31c0b0bdc881ba024f64090003760a4880122126502cba8024000018590b2002aa0dc0b20001403f6f016000013376098120290b63ede743725a090000133760a0130240b0f382d88c, 0x97d2d94885e0000a0dd1100266ec122880b21743e0ca08a16c3008c54a0b94312d534fa4568751aad441b0157712f0518250860701280002409152a8805c0a1f42ac198c702c4ec2c2bddb686b4142ed433ab0b200012288, 0x1905695a86e96c1c94f06e000b1839072000b7e260720006050706e000094880590b6180a98133760914405d0f83282288c024a941702845a17a5e4c839228ddc2b696ca7e5a8ad55e5086186b000a943496766e0eddc2b6, 0xfe6f47e94266ee98358e10dc000999b93029e8358000266ec122880b21743e0ca08a230092a504c4401286b190569f486e56a054a14ec97d2d99ba910793203da2c55c09400028374440099bb048a202c85d0f83282288c, 0x18618d6b8630000b8122a504aea9333890b216c301530266ed4405d0f83282288c0241b82f4bc99072451bb856c0da5b33717ca7dd30ad666384a106b0dc0001702454a095d52667121642e87c11804944013376320ad3e9, 0x4a001222de37218c3180034742df28fe0c6000099bb048a202c85d0f83282285b0c0230092a505c0a012baa4cc1b8929488542b54fcb62aaee051cca0c68b63c872038ad4e4cbd08d320128002061c83900039128039000, 0x500982c85b1181743e06008a3281289d18c2d24d8724ca491f48ad220a7e37cb69ba070aaab50c72f4230a39907240e0002bb19c318000b21743e08c048a95440133760a01302507e5a87f0bf2b4fa48d87f53418d9b83c, 0x30054504bc0bc1180028625a10c230000260707d86012e048122a55100b8dd82804c4407f1257f6522378b445aea93346e6a51c46a4380ba1f0b40c204a0b0aab557700ec128004980941280030d24012800048a20099bb, 0x990ab9a947123035116059000070098b7050049168b407e3ec3015312e09152a8805c6ec1d8a368259d0084675499a370c56a4e98610513932d02300003825c098b704828c23028168a941f82e076d04128fb0c054d441bb, 0x4cad4a38c5a1a8060000281680fc1281c12e09152a8805c04cdd8467700d82cbaa374062370a03704381035103000012028168a941f82e08cee01b34107804cdd81c16eada5f4b662c0491682512ea20132864cc6103dc6e, 0x176c9c0a880026001263250b6000090245100602301c12e0a01331b2c29962045a65e164000286a4c364d8460000600e097048a954402e0505a8dd09d7551e53302e00004c0e0fb0c025c090245100a01322d0307450631b, 0x1611c133ce026d3c1b8180002a4098130000c1ee0130000914401203825c1281805c84009c6e024000629244ca070098fb0c0164b405d0f8230090245100602302512e6ec142101291e50f969414354254710b72465a189, 0x30060000030300600022603006000135162060000280240200584b3182a82c018534fc00e0ab374275d302463804800012166020bd02905002c0e0ab65e12cc602651060e23024000060141257f60700001201012cc6045, 0x2f412c14c20624c3418000048061a70a60e20c40001c25a2d01f9ba9c2e241700a45acbd86c3e0600015baf31ca0b8000262a60a00001c0c0098000123780940001204809000200062090000120380700000316007000012, 0x9c811c002490b01b5c9b9e0b2000018580b00010a0da0b00000c0269b93edc5a7856d3e42380065f169a930d83b0813a0460006e17b8450000a01201c04a2d01fac025aa681805569cf5cb389c2d2bdd0083113c1d14e866, 0x5694125f0f30c00000c02808aadc628ea5172cc2f2010f619c2f00004809441ab383a17d3a1847541780001c04a0900c03f168f64dd04569e5e81484665e981328527b63a83d94269a0d50b85337aace81a9808e1641ca8b, 0x7e115a7bd969a0d42f0010c12ee6716706c8043a28c189404de889a08004000240300942f00108a18041ab31880814f3a61d49d132c200c0000144b30c0acc620740401d6a580174c13800800050061008740ce3103d9bd, 0x476fd823800048070182bb008104b3ab669c404180000380900c03f1680c1ecb4f374114008082f412c14b2f7b6509a68350600000c0250480fc5a3d9374115a78470023f48712474c3a9458ac0cc1780080003009412028, 0x2d46e84e84569a0d4339bd08e4bd31867000a0c940680ce0000e0250240615d84900a105590471101796012d2a0189fa0607262701c8ea0c6000018ae0c00000e0245761055921e7a8d3c979012764a02f00025211c23800, 0x1dc1e400018048094393d469ef6cb51ba13a4c21f2600a41ec3a2456ac1141a8830a65e897a1737a1d000024030995a7c72370999a683557014cdeb640e80014312d87cc361ec763741c8004ec65ef4037000048061ea34f, 0xf25a8dd04008ceaa70845010add8697a097038468894052d1d304e080000b01cd112000128180484b5602863125a8dd046755385d980861a3cc25c0e99446020350080000120180c61d05d3d061a8d989118010d4025840, 0x24902422ba64a83aa430235287e8ac863046000ae8630c6002aec2e0c6000b01e344c91127023046000d5023046001908c51c608c11800080a68a13d40bcf6d9784000018c3386e0801000002503018c3a18950cb00968a8, 0x48aec209012c8d38200000300480e04001e039428290153516a17aa600201192d534540543f40c0bedc9867138315558ea966a2c1180054cb79cd0670000700c0260241001497a0113500600e01ef503396a3742747e90e, 0xfa001038db0fa0001201806008c488b20801e4b51ba13a115d310e69a2341a0790000900c0280800c0118b27b22e9a7071534319228747ae8043ccb39b89242c06d1ca1e4002080f21e4002093b21e40015f0fa1d00001c, 0x132a158901d00051d2c099000b184a895000b7e28895000070bd04b052c4986894000094120261222c8b51ba13a115d310e69a8c0100b51886f43f2b34bd3382ccfb0fa9e04721b11c0008faa6400b78c0b9d11c0000187d, 0x94a21611c5a1e208c0003003a0740001203808c5901d5760142085e2a0aca608881ca1803e86603a000948660cc0011dbfd0cc000140250480603c830046244473d9174d3896a9a48af5d00a30128020330e403a25663a95, 0xfa2380024e4aa1f40002561b08e2d0f10f20002f0660bc00012c208ae5a8330004ca97e5285e0000202584b0000900c34f0260dc09800534541fa0300000701281d542a215d80e008124028070821011913f56418a8494f, 0xcc1e4000252d46e84e95408c11532a698762380001c0480941181d54aa8544232060f65a78132d42741e04b11c1ec2f0291065e82f0000480980901d46408d52aa151012c2f0c60f24b532a5f27ed3d61ae00787e83dca8, 0x7126e9a703106c12ddc0e41460040002303a0040984b0020000e01203aa201185e43602436a3a5f623825813534561fa1131286e02abd22a808c0048390a4244a0000380742f00947402811aa1510239ec92d0f223800079, 0x48b184950c97a619d7d86a0006e83505e0000700080d576014038410807840a21e56cac80e82325e4a1ad040000a68a81587c208c002884648ea2681d00007011801576104202b6002000120180460fc0eaa55422d00092d, 0x628b5d504b21282a43a5461b1e011800048060140010281002f34e022bd4068193c208e7292403a0c41f8362ce2d025baa1d4054a205f9c61a40e8000380743545e8ab0e52f8088ec5e81488530682a3b81d00004863254, 0x621ec473a033e6821186a8151844a9441322380002504c12e02c0b0c67f04c800488824b689500009484a0a92d02c351598471e0c488e0009393086a000bb0fc0310000700e80a0020342005e7aea6808af50320fc5a196, 0x69c0500ea1b0dabec1188e01012c4ca493a21c43a51313426d2a46103a000b59e5136000f1adf958268000ef486264000240380601302503a1b40521b002050068400bcf5c920fd534d382a8115eb21e028ea18c95122b0d, 0x69c0bc0404b11c640e88712c94a84d2d18c30ec4d89906936c5029c0100012e0a0140000ceb5f1400005489b13600126465136000b59ed1340012724611c001000230e8002ada210460001201204c0600080d080179eb924, 0x28402243c0518c915869fc0f60bc38c231e2624d01a96a0ea8108228eea211943a90a3241894c0020012726a0e20023a0b23071e10521292cf046482f0000480e01804c0941200103a024f0ae00e8b0c068400bcf5c920fd, 0x9e0e80011e042084002dc11e0840020703a0740001a19e074000030100200016b01002000226010020002bb1600e8452b2982020000260480940901c00206406af50221002f05569cf5d4d0fd24807561ae00120303a1e1, 0xf8b0c1097a0103183e867402bed2483a9d0cd99c29d0812d00a84f726fd11589c07e155e8ba937c13c002441c01540001c0240940c0265867e80484b1fa438a340590b2d8df031568f4e7c83609e002acaec22e1000024e, 0x2d67a447800034958470000240701285d2f40a43e04b0101545d1a002308c450000240701285d2f40a4048854be1f02580809e1541f9a087308c06aa117413c0002583b0813a055000070140120123249505d5c06429501d, 0x24070128090ba5e81487c0960212f8c910a13c590910740fc5a3b4352bca1183a0000480e02809ea205905d2f40a4048851924a92f87c586b80c852a0420204608a18c1f4470e540219e5ebd44600e84780d3c2df41d000, 0x46d0f86a0a00002e8069e18bc26c000120380a0120250ba5e814983510244592e03214a80e87c586084258081180fc5a41d61a1f44720197a8c16404f67ed741b50113308ddc0f15eb0f84d0004886b04c8000349ac27800, 0x2242a8001b95bcf8c550000240701d05d5c0642950092f40a40408c5102684db0d11c29a5e84f1340000901c04a174bd029306a203e04b010228630a002229a119a014c0000901c0ba5e8149835100200cba08ee82853000, 0x2f40a4040ac87c065d04774142b00001c04a174bd0290f812c788d48471dd3a2f24ccbc6050ac0000480e09a07417570190a54024bd0290f80204609b0fa23a5e84f1548d85020a41e2ac0001201a78625bd05f6608bc0aa, 0x25a1c42787b97a59d503577700ec27800024070120250020e82eae03214a804ac32f40a43e04b0102305583f1688b45626025a1c42787b97a59c3eaa06ae9d60ebb82d209c5c2110cb374568650005762f8ad0000480e05d, 0x208681aabb80ee088572c29ba0c00015d8d42b80001203809012aa55420042eae03214a96197a0521f0258081180fc5a04f0ab08c4719a97ab21dc036682d754c0ab000048120010102d01faa554217570190a54b0c3e08c, 0xf812c0403a1340c09830d0ca0fd1685583a4b4279698bc7846fbd50600004dca5464194000120380940089a07417570190a540256197a0521f02580811819550aa54642ac184a518c1f4470aa0f72f43883c59108daa0f1, 0xb19c004f0000700902605009012801010174bd02945a2d01fb5218a49132ae03214a804ac30f812c460114e8b017912787cbc13b3b43f8295798587593a04c8380f752cb3b5c4bca801d00002407012809002174bd029, 0x4ca0042eae0320024bd0290f812c0403f1680e950c205021f4cd1a9402ed01c0589d00e80001c02409414001010174bd02945a0fda92655c06429501d0f8b0c1084b1180ea102810fa23878a0197b0f99603801a23c2783a]
private def sub_c_0_6 : List Nat := [0x4921627e067694448278849f40881080054c73de38840004784204f0000480e02404a0c01d0c52489940085d5c0642950092f40a43e04b010231442a1464f41fa281370448d0483840318470444bc11000012038094140c5, 0x3f91e01d00002407012a650ba5e81487c09602140c203400c0000120380940085d2f40a43e04b0100c13283a0880845d011503080d00210000480e02818a4902eae03214a80e87c5860840480818c1f4472016580e0404e8, 0x248315a903a18c1114099a3406a5da0589d00e05ad4b48ad712f2a00740000e01204a0982e87c3f45e81484b01004550ac07a88b493a763f91e022000024070128260ba5e814b520f87e82580806004550ac01748b493a76, 0x3912c4338002d61943280021a7bc328000240701285d2f40a43e04b0104c18688509e0fd1685583a4b448969951179191e11bef542c0000ca26d4404f0000480e028048094108010bab80c852a012b0cbd0290f812c0408c, 0x48094040c60ba5e83e08c97ac2026cbc682d743406800040c4d09a0007225589a0000700905d0f85e8149891e30fc328671b0410460ed0c0bcc64ca85102b096af010823c6ccc954623c002de54ce7c4200020619c33800, 0x770cddb18360441dc22baa656889330e174c0880001c04c0480c02404a020632d10ba1f0fd17a052230789893346a61f8650ce35e6508f7682c84e2b71341a1642d07712f1504b55241d65b4eb170ad15ea456181a000012, 0xf66965e2173082010890e3f80bc3a800038048128260103182eae03214a83e2c33f4024bd029096230344234c008a5e84d540d05dc027754845051fc8f0eac5d8680000701202525a9802eae03214a96197a0521f164053, 0x103183403f34108c3a8536c6268201fc810461050d441e0b1eb0670ca0b000012038174bd0290100bc30a023071e04d0000380481202504c0042e87c096020bd0290420e8341a08464b5300c65867e80488c97a135ab852, 0x801560ea5f1225a4cd090950088c106797a1a15002200057434068001576178680005f50e8670000480e0250ba5e81487c0960201f9a084697c278400000700902404c0941d02100217570190a541f1619fa0125e81484b, 0x480e0250ba5e81487c0960202005583a4b52f93f1225a427c3b45a050e0a768f00880001c04c0480085d0f8b0c049fa0420e82c0440440840001c04a0481303a0420042eae03214a83e2c33f4024bd0290960204602c, 0xba5e81487c096020110c605897e118f13130fce082f8f0808110000380942e97a0521f02582c8463c4c499a3530fe1596f0580009693f07460c1643f9d837e3082c0004fc96ca846a0b21fc3b9d80e8000143829da3c02c, 0x7e8b60ea764a903e15a134bf1dc110000240942e87c096020112694a9080200220000480402232c8e81612d4bef50069e1029184110000240701285d2f40a43e04b01108c45189340318500197411dd0502c0000480e025, 0x1750f00c8117300e9052118ea0c41d0002d67881d00025a9803502c1080b00024e4c80b000012038174bd0290f812c0402261a2142783f32c1542c2690440000901c04a174bd0290f812c04022022a853a2c05e46ad783d4, 0x872250b483180a0e800012038174bd0290110f40cb988ec8282000004c070090080ba5e814b0d2603401106d49344c3e21b0ce9a41603a951294cb03a0000700902504c0202e97a052c346807c0ce12c460915110741f9a0, 0x83a154b499a4d30ece096f09f03d0104000099534c7409e0000902504c1743e02243619c258088726e0b480d8e50145d1090628ea428400000700902604a1743e02243619cbd0290960206830d0741541f9a0080a211d061, 0x37120e028310d00000e0250ba5e81487c0965a53a19a87708ce096f09f03d0104f0006e0873d00c20000901c0ba5e81480807e6591685821270422c3b0b00023a478404160000120380941d05d2f40a43e04b0101001f996, 0x9e001038cb0b00000189809e0000e0260240e82e87c04486c3397a05212c0404018c9502c06109e5643448321282a05c0f3341000002604a44c18bf480a3f43400009f1d03404f000048128260ba1f03384b010424e0c3b, 0x22c7f03a8a50c73a21f83240c00c403359682103b0030004cc3b07600047c42084000109cc88400000c578030006c8fe8750000941305d0f812e02868062f04350000240702e97a05202084a0a8171e0ac86800013c2c461, 0xf80203510e40400dd01098f01d0fd1590ec18d1822a1712da7589e144a74018009e552c3b000038094130120ba5e8148224360e8200b212260c532690da92689a8825af500681409e1a90110e0f812c0419f34103e04398, 0x11829896a697a8050018c61cd074d03984143510148d87f374189fa0d51d55f08099200c0001a4c42000015d8d81a80001c04c0481402404a0601105d0da9268984007429934a8825af500681409e5e8149831222c90dac4, 0x16865a0ea540d06e1332028ef1e13012d212705d504f356111da0630d40c83d8b848a00c0024434c1a8000250240202e87c0970752a06874c1a00001c04a0980905d2f40a4201835102441d0220da9268987c43619c25808, 0x960201f9a07a0a0406aa1580f50190000240702e97a05200da91240106e1010227a065916c78382459e9022000809333524caa20c1c770440000901c0480942e97a0521f0258080441b524d130741005909151060c0183f, 0x38174bd029006d4892265010111e806e01a2811d47887e7042780007e2d0cb4782127048b0457a4110000120743153280874c3185a49f060a84200000380942e97a0521f025a74334a041d000024070129240ba5e81487c, 0x6d493287c0960201103251060c2784007e6805028102208800012038174bd02906460d440036a4994041094151e23b99603228027800024070128220ba5e8148036a41f02580806410084a0a09e62540c0f3560c800012, 0x9d01d01c0760600000901c04a174bd0290f812c042694a815610352080a861f26645b1d8110000240700085d2f40a404021006995a90224a833818011542b00d5c3d5e08b61f27614b1ddd62130420000901c04a174bd029, 0x5ab53a805245940c0000a90d01a00024c8da1a00017d47a13c0015d0640c80055d8680c80002503809809028002174bd0293121f025c2335660c040212d46e99785e0445504e845248314200594cc80a48c0f22c7f03abd2, 0x7c0f8002dc07c0f80001c04c0481402404a0600085d2f40a4c1989010084b51ba65e1781115413a1143e04b11908d3a1ab0601561d8743f41d831832a9813e650685dd2f2641bd6112d566acc0e0a7149b5d96d49522ab4, 0x425a8dd05d2f40a59785e0445504e8450f8230c48bb3060c13012d4cb0ec3a1fa2b21d81904f07d328354bc9906f5844b5584b3429a929bacde5b06e0fcad2a607ba9c1e2800300005763206e000bb9d53423081a80017d, 0x2d46e82e97a052cbc2f0222a82742287c0962301843f32c8e83a1fa2b21ca1f3d55e09d93026506503e0403e4273743acca0d0ea8372ee979320deb0896ab3149d25a48b54180002565781f000038098090250300a000808, 0x801667403840c2d65a07e37a978190006a4c34428554ea871303aa0600000e01204a0040402113a5a8dd0450bc174bd02965e1f0259540440c1a930d0ab075300914e90edd51964cd1c8110000380980902503000404021, 0x425a8dd09d044024182e03214a9619fa11898096a654be0e13a2755e50ac4c87b48ad5daea175306f41c00004c09532a60754998179fc2e8b09dc2a00700000902404a0042e8225c06400402113a6e8b517a0f8230920c5, 0x3214a9619fa05ea8611baa35223d78ba90700000e01204a0981c0010101743e04b2f40a41096a37427411009060b0cfd05e65f0f97822d30683d1ac089507f09502f7e84381780004c0700902404a0040405d0f812cbd029, 0x240040405d0f812cbd0290425a8dd09d0440241805e65e98152ab75e70f9cf22d72620817800024070190220120040402113a0e15282e05e0b80002603804812801010084dd16a13ae241c05d0f812cbd029044024182e0, 0x42178dd16a13a0bdc485d2f40a5780225c06429502e03a0c83e04b0120c161b2f1181561f4230fa23916a0f0f6b084c9fc7580740001c024004040213745a84e82f7120b819022012b8038a5f0f61f53aa1c7540e00001c, 0x65e178112c35c0024c852a0600c81702f7120e02a87d11c0743dcbd584a841e2c89bb08d9bbb815c4103bb550020000e0120700040405d0f812cbd0290425a8dd09d0440241805e65f0f80e8bb03a0000e01204a09800808, 0x380901282800202d5089780ec753301954a0cc3c99a3402302e87c80a61e104102f44906284a18cd740a89e48b2f03481500007133288014031192f147484e4281d0000940e0120022302e8080f85e8258290425a8dd09d, 0xa41b03d82200007012b1d02a99400897017014b4aa50663409830d91a6e9054551181743e18d2f415c35b390420000e00500e4fc0e80003809550a8800202c4bc074ccc740e81550308e02b0d2d23f42a83f2d4f400a800, 0x4a0601203f02aa955080101625c1982f0a40ec3dbb848aad9a38300000940c02407ea955080101625c19b3705c0d851bb805e0005482e05c001a337905c0000e02563a3180aaa5542004058970673696117a9682243fb41, 0x76000d5427076000af86f070000af89306e0001281c0300640aa6500202c4bb1d0430210548d18d014b4a2202e1381f8221180c06a08654aa841985206e09c3dcbe77007d55032656384190000560c819000084f0c19000, 0x4ae3ca2d806000109a6037000094120370700ec1e17a0640000e01804a0918e8154ca004058970430210548d18c3500cc0502e138b4a2207e088460860600c9bb0370700ec1e17a0600018703c0780018ab70078000f183b, 0x1de01803000354720c313533281cce8a400c850bd02d0367cc4b51d5d022c8455f5b61709bafe2eac3cb1afc3bf2ed828166445452032a4943b0b53061f06ea0304c178e346b09d14ebae09a894fb3ed5c9566b62041bad6, 0x54a00405897066148c207b0be20c0b17a02c0001281902aa940080b12e0cc291840f68b2642ae02c0001281c0300900080b10cc74b50c60320553289780a05c2716954aa84198326ec1481387b77007c43cb49bc01803000, 0x7a00180001c04a060120154ca0044b80b80a05c270fd54aa8544033032c7410c082308286a48d18c0c0b50221182180301666edd81702f09a914150a308e1ed95a925361e00fd1900c001130f503e0000e02404ac7463015, 0x374184108094d21100300004a0480b0154caa954400101625c19a324be4fd700749501f43887b0420000e0c66902200b00004aa840089700c9990141400c0001281503a99550a8800202c4bc052d23f4034144150481f96a, 0x4700180080b12e0ce029b81d4a5c084b307c13d568214332f9680100004a4108210008ee0182100099978a1392c0540001c02a0180500c27e018000250380540ea65542a200080b12e018c499a3410160ea6621c80986c12, 0x34f08148c208800274356bca158210000700c2654c00040589701e03814cd45a85ea9805d03e040b4a741fa3a94b8219662441103f2d4f400f80004b049d5919044000cc99c0420000e0250300a4bd05d9a803d6a530, 0x180040589740482a02c121225a47e83f2d4f4013800ab24f0110000380940380c00c004058970660453a2f080a80a0430d83a0fcb53d404200012a5f4ca0180080b12e0cd3481503e084112f0828809092763068d63981f, 0x3860b8002ec3840a80001c04c048128185c01d000ac304401c0600b12e09e0a0f1208624cd1a0352f5a0ec2b61a0a81705b05e35c1380023e0bc1780039101017800488824b802e0009101502a00034cd782a00007012807, 0x60cb6c2e01b3e6ba0459635f85dc861375fc5d48444f70208c39c9c0460016e0540540000d2700340001301204a06010ae00e80056182201625c13a665e30140bc961225a47e84e8760a8e8a2005c09c0010d05c0b800181, 0x49c9c40d8001de0680d00033a6a85218626a66503a1405a06cf9896a3aba045908abeb6c2e1375fc5d5879635f854582a40654b0c0d02aa574a96919048c7b81181a00081d0a0a430c4d4cc9aa33a72016d5f12d47582a40, 0x12e0cd780f13400520ec3f61a0500001c04a9953000101625c19a5f03eb800600704209c388174cc80a0a19a3410740b07d0f6068000260240940c2e00e8b0c1100b12f0140b8912d23f42701a7a406d1052a0ca05c00147, 0x4547e83181b000070128050140180080b12e0cc089277a84c197bd503e0000901c04a0680526500225c05c054041b57d8094d20140303395060c0a414810044983d5238cbc0181b0000701281a0129a40280a4ca0180080b, 0x29075ef19602d0b1c9858a2607c11814000938a3a670460010401f03e0010a0a103e0000e0250300980901a014994008970170150110e3701b57d8094d286c9d00500c0cc0d9962b2fd21598303f0517805e006f7875095, 0x4a06836afb00286c9d00501425c0a0914e83f4cd3f48280fd054120280000e0250341b40526500202c4bc0540406c0a4081a04c016014000070130254ca0044b80b80a438dc01a4364e83680900a028030335e0624d005e, 0x2d2245330197a2059099960352141d1be0c40280b0004cc951099968e8068000260243f448ac35c00883a3f702c0000e0260240940080b12e9940d21b00a0243693a4d2bec0a266427014488fd7e91d0cb01400007013012, 0x34158302fb5b005800208034068002093e2068002660020680b82702e0000901c04a0513a0010160fe1001900c2a07e89112e0cc0b0605f6e4c368c55e26080d3a90188297830d810058000250380513a0010160fe100fd, 0x32050030011500591116a37405d0d86d274bedfa016000049332f1906180c13a902e0001301803809409019028018540fd4e8245330010160fe1001627486d7892a02e3141d06201ea14064d45a812109996a6108e2d485, 0x80a0640a006066038042f06a50222d0d402a0000c025038049330190280180080b12e0cc489694e80595d80e010014038415febc0310ea5e284d0f2b284613a6f4c110a9f6398159be1806703978801c000260243f4b4891, 0x4cc01e0292418a0545401650a0a40500c9a85e978a134701740b86609108e2d05a0c864478007000bc8d5c1902e000128154cc0044b80b00f0140c806066bc1a928181049d0522d820f50b501600004812a6600225c05807, 0x1916a4880e23013d0c80c0008200700e0006c8e300e0000940c01c0525e82ecd401eb52980010160504b80780e9d0080c52480440300e150a142400c91f15c6000c00051d272720180000c01c04a0900a00600202c4b819, 0x6a40840400361a5a82a803000060090250180500089701601c21c075dc9d008806067244938d44051682e8080f85e90522d979041ea10f01c000128180380500089701601c21c075dc0440303301e0a66a2d42f48e29805d, 0x37000c7500f7a915c1fb0d5760102096756cd51ae83d002000128180380500089701601c21c075dc0181980f576104808fc56c4a00780004a00c060010160504b80780e044b504601e0001281200202c0a09700f01c0600e, 0x3912240380003800401abb08255570ce100c01800012002070128030480615d841564220aaae12c81240440608b0a9d00976dcdc81a806000004880030000600e02404a0044b80b0660180a00780e10c08a74018039a9405, 0xe0000901c002aec0404900a104aaae100c0fc03a8803a8ca2b80d3c312c030000240700080300c0fd5d8412aab855921e00a1240400701915e3b01900e00001a654be1410e364018000019d000e0640380005601c03800, 0xe02132c5787a02c098070000040180624a3f8041b82d3024040000060040e026048060e8a0c00c4947f4e185515405b4f69a0d404000002070130250060900c1d1418018928fe854064068118250344ba6569a2361c834, 0x168e80229259c30a80584b3a2831a6b4f06a0300000104a018928fe00e12c062658400340880700000412807096018928fe8410f55080d00000412807096018928fe83a244b4c390180000180104c070031251fd384e8a0c, 0xe2d1d000d4ca020229258aa1ea6e88c83a9d13016706c805dc0ad0a32d03fcb597aa28070000020940181c00c3f8038b47404946b4200ab15d5085d0f81003d266052d4916a028ee034000010060980e0240300187f007, 0xbc0a5979487b70802aaa1080f553322d8ec020000010383f89e84100e0000080304a090030fe24a01c5a0457400306b00d4c09940441d8aa9d04607a754039b00533092f664cbc990abc030000060940082800c0306b0fe, 0x320340500501c0140000100c52197bdb01c00001a5f438034000180380041280600612d7f8292d4275979250bc358a44e112ef6c460084c099429c1d97a9d0debaa9786100600000c0600e00104a00d7f9252d53846b097, 0x700182804c0941205d0143166d04574cd341001e658129ae2010040d9514ce004000030030480a0629bd13e115d334d040cb1008920140001280300c12e030979c2030bd05d0ab075300534e8015d53b313e0140001c, 0x80000082404a01c0617a00449441804004000128180060700617a0ba12e1540612e015328c584004550a741c8bb8050024cce98440a80040000c02503800c2ec2a0970184ba658409d0088e45dc02950c7600422283802, 0x8004128970163580280000401880804000018120250060700902609601c010049c30184b80513a179a787a01098132c1d1229d1d526601b1c90d80906219ccb21390a0080001c002aec2095500a0000080724a31d5d955, 0x60180200206a004000050080041200a69e018000020380101320c008000011d100800002003010114018000080184e804000010038017f60040000400c1780500000e00c0442a012000020062d40200000400249403800, 0x8050480100180969a004000050120280c001]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6
private def subTree_s : CTree := (.leaf 11 11 2047 63 3227 103 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
