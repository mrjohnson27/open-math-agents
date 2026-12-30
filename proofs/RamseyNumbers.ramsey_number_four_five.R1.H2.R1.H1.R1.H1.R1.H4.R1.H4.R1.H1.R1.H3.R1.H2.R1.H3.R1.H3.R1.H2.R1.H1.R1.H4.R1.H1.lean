import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private def cube_s : List (Nat × Bool) := [(57, true), (176, true), (29, false), (30, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 707360) = true := by decide
private def sub_pt_0 : List Nat := [0x351630004d1630003a0630002e063, 0x6c163000561630002e16300069163, 0x1002b18b1002718b0003756300078163, 0xc02728b0c01728b1c02718b1002d18b, 0x1002b38b1001b38b1c05328b0c02b28b, 0x1402d48b1802d38b1802738b1800f38b, 0x496710005d4710005147101406a48b, 0x498710005d67100059671000516710, 0x51c7100059a710005d871000518710, 0x5de7100051e7100049e7100059c710, 0x5a4710005e071000520710004a0710, 0x568710005e67100056671000526710, 0x51481000494810005ea710005aa710, 0x516810004d681000496810005d4810, 0x518810004d881000498810005d6810, 0x59c8100049c810005da810005d8810, 0x5de8100051e8100049e810005dc810, 0x5a4810005a081000520810004a0810, 0x568810005e68100056681000526810, 0x5d491000494910005ea810005aa810, 0x59c9100049c9100059891000496910, 0x5a4910005a0910004a09100049e910, 0x5aa91000568910005e691000526910, 0x596a1000516a1000496a10005ea910, 0x5d8a1000598a1000518a1000498a10, 0x5aaa10005e6a1000526a10005a4a10, 0x5a4b100059cb100051cb100051ab10, 0x51ec10005aab10005e6b1000526b10, 0x5a4c10005a0c1000520c10004a0c10, 0x4a0d10005ded10005e6c1000526c10, 0x5aad10005e6d1000526d10005a4d10, 0x520e10004a0e100051ee100049ee10, 0x5aae10005e6e1000526e10005a4e10, 0x5aaf10005e6f1000526f10005a4f10, 0x5ab010005e701000527010005a5010, 0x51461800454618005eb31000569310, 0x596618005166180045661800594618, 0x598618005186180049861800458618, 0x59c6180049c6180045c6180051a618, 0x51e618004de6180049e6180045e618, 0x5a061800520618004606180059e618, 0x56661800526618005a4618005e2618, 0x5ea618005aa61800568618005e6618, 0x59481800514818004d481800454818, 0x4588180049681800456818005d4818, 0x45a81800598818004d881800498818, 0x45e8180049c8180045c8180059a818, 0x5a4818005e2818005a081800460818, 0x568818005e68180056681800526818, 0x4d491800454918005ea818005aa818, 0x458918004d69180049691800456918, 0x49c9180045c918004da9180045a918, 0x4609180051e918004de9180045e918, 0x526918005a4918005e2918004e0918, 0x5aa91800568918005e691800566918, 0x458a18005d6a1800596a18005ea918, 0x566a1800526a18005a4a18005e2a18, 0x51ab18005eaa18005aaa1800568a18, 0x51cb180049cb180045cb180059ab18, 0x568b1800526b18005a4b180059cb18, 0x460c180051ec180045ec18005aab18, 0x526c18005a4c1800520c18004a0c18, 0x51ed180045ed18005aac1800568c18, 0x526d18005a4d1800460d180059ed18, 0x45ee18005aad1800568d1800566d18, 0x520e1800460e180051ee180049ee18, 0x5aae1800568e1800526e18005a4e18, 0x566f1800526f18005a4f18005e2f18, 0x527018005a5018005aaf1800568f18, 0x569318005ab0180056901800567018, 0x5145200049452000454520005eb318, 0x516520004965200045652000554520, 0x45a520005185200045852000596520, 0x45e5200049c5200045c5200049a520, 0x5a4520005e2520004605200049e520, 0x568520005e65200056652000526520, 0x49472000454720005ea520005aa520, 0x458720005167200045672000514720, 0x5da7200059a7200049a72000518720, 0x49e7200045e7200051c7200045c720, 0x4a072000460720005de7200051e720, 0x526720005a4720005e272000520720, 0x5aa72000568720005e672000566720, 0x4d49200049492000454920005ea720, 0x458920005569200049692000456920, 0x55c9200045c9200049a9200045a920, 0x4609200055e9200049e9200045e920, 0x526920005a4920005e292000560920, 0x5aa92000568920005e692000566920, 0x596a2000496a2000456a20005ea920, 0x526a20005a4a20005e2a2000458a20, 0x5eaa20005aaa2000568a2000566a20, 0x59ab200055ab200051ab200049ab20, 0x59cb200055cb200049cb200045cb20, 0x568b2000526b20005a4b20005e2b20, 0x51ec200049ec200045ec20005aab20, 0x5e2c20004a0c2000460c200055ec20, 0x45ed2000568c2000526c20005a4c20, 0x5e2d20004a0d2000460d200049ed20, 0x5aad2000568d2000526d20005a4d20, 0x4a0e2000460e200049ee200045ee20, 0x568e2000526e20005a4e20005e2e20, 0x526f20005a4f20005e2f20005aae20, 0x5e3020005eaf20005aaf2000568f20, 0x5690200056702000527020005a5020, 0x454628005eb32000569320005ab020, 0x456628003566280059462800514628, 0x49a6280045a6280045862800516628, 0x4606280045e6280045c6280051a628, 0x56662800526628005a4628005e2628, 0x5ea628005aa62800568628005e6628, 0x514828004d48280049482800454828, 0x45882800516828004d682800456828, 0x45c8280049a8280045a82800518828, 0x49e8280045e8280051c8280049c828, 0x520828004608280051e828004de828, 0x56682800526828005a4828005e2828, 0x5ea828005aa82800568828005e6828, 0x516a28004d6a2800496a2800456a28, 0x5e2a28004d8a2800498a2800458a28, 0x5aaa2800568a2800526a28005a4a28, 0x49cb280045cb280049ab28005eaa28, 0x568b2800526b28005a4b28005e2b28, 0x4a0c2800460c280049ec280045ec28, 0x49ed2800526c28005a4c28005e2c28, 0x520d28004a0d2800460d280051ed28, 0x568d28005e6d2800526d28005a4d28, 0x460e28004dee280049ee280045ee28, 0x526e28005a4e28005e2e28004e0e28, 0x526f28005a4f28005e2f2800568e28, 0x527028005a5028005e302800568f28, 0x569328005ab0280056902800567028, 0x4d47300049473000454730005eb328, 0x516730004567300059473000514730, 0x51873000458730005d673000596730, 0x4da7300045a7300041a73000598730, 0x51c7300045c7300059a7300051a730, 0x49e7300045e730005dc7300059c730, 0x5de7300059e7300051e730004de730, 0x5a073000520730004e073000460730, 0x56673000526730005a4730005e2730, 0x5ea730005aa73000568730005e6730, 0x458a30005d6a3000596a3000516a30, 0x5a4a30005e2a3000598a3000518a30, 0x5aaa3000568a30005e6a3000526a30, 0x5dab300059ab300051ab30005eaa30, 0x5e2b300059cb300051cb300045cb30, 0x568b30005e6b3000526b30005a4b30, 0x4dec300045ec30005eab30005aab30, 0x5e2c3000520c3000460c300051ec30, 0x45ed30005aac3000526c30005a4c30, 0x460d30005ded300059ed300051ed30, 0x5a4d30005e2d3000520d30004a0d30, 0x59ee300051ee30005e6d3000526d30, 0x526e30005a4e30005e2e3000460e30, 0x526f30005a4f30005e2f3000568e30, 0x5a5030005e3030005aaf30005e6f30, 0x569330005ab0300056903000527030, 0x596a3800516a38004d6a38005eb330, 0x598a3800518a3800498a38005d6a38, 0x5e6a3800526a38005a4a38005e2a38, 0x49cb380045ab38005eaa38005aaa38, 0x526b38005a4b38005e2b380059cb38, 0x49ec380045ec38005eab38005e6b38, 0x520c38004a0c3800460c380059ec38, 0x526c38005a4c38005e2c38005a0c38, 0x460d380049ed3800568c38005e6c38, 0x5e2d38005e0d3800520d38004a0d38, 0x45ee38005e6d3800526d38005a4d38, 0x520e38004a0e380051ee38004dee38, 0x5a4e38005e2e38005a0e3800560e38, 0x5aae3800568e38005e6e3800526e38, 0x5e6f3800526f38005a4f38005e2f38, 0x527038005a5038005e3038005eaf38, 0x569338005eb038005ab038005e7038, 0x516a4000496a4000456a40005eb338, 0x518a4000498a4000458a4000596a40, 0x526a40005a4a40005e2a4000598a40, 0x4dab40005eaa40005aaa40005e6a40, 0x59cb400051cb400049cb400045cb40, 0x5e6b4000526b40005a4b40005e2b40, 0x51ec40004dec400049ec400045ec40, 0x5a4c40005e2c40004a0c4000460c40, 0x5ded400045ed40005e6c4000526c40, 0x5e0d40005a0d40004a0d4000460d40, 0x5e6d4000526d40005a4d40005e2d40, 0x59ee400051ee400045ee40005ead40, 0x5a4e40005e2e4000520e4000460e40, 0x5a4f40005e2f40005e6e4000526e40, 0x5e3040005eaf40005e6f4000526f40, 0x5ab040005e704000527040005a5040, 0x596a4800496a48005eb34000569340, 0x5a4a48005e2a4800458a48005d6a48, 0x568a48005e6a4800566a4800526a48, 0x55ab480049ab48005eaa48005aaa48, 0x5a4b48005e2b480049cb480045cb48, 0x5aab48005e6b4800566b4800526b48, 0x460c480049ec480045ec48005eab48, 0x526c48005a4c48005e2c48004a0c48, 0x460d480055ed480049ed48005e6c48, 0x526d48005a4d48005e2d48004a0d48, 0x45ee48005ead48005aad48005e6d48, 0x4a0e4800460e480055ee480049ee48, 0x526e48005a4e48005e2e4800560e48, 0x5eae48005aae4800568e48005e6e48, 0x5e6f4800526f48005a4f48005e2f48, 0x5e3048005eaf48005aaf4800568f48, 0x5ab0480056704800527048005a5048, 0x5e2b50005eb34800569348005eb048, 0x5e6b5000566b5000526b50005a4b50, 0x5e2c50005eab50005aab5000568b50, 0x5e6c5000566c5000526c50005a4c50, 0x569350005eac50005aac5000568c50, 0x526d58005a4d58005e2d58005eb350, 0x5ead58005aad5800568d58005e6d58, 0x5e6e5800526e58005a4e58005e2e58, 0x569358005eae58005aae5800568e58, 0x526f60005a4f60005e2f60005eb358, 0x5eaf60005aaf6000568f60005e6f60, 0x56706000527060005a5060005e3060, 0x5eb060005ab06000569060005e7060, 0x5a4f68005e2f68005eb36000569360, 0x5aaf6800568f68005e6f6800526f68, 0x527068005a5068005e3068005eaf68, 0x5ab06800569068005e706800567068, 0x5e2f70005eb36800569368005eb068, 0x568f70005e6f7000526f70005a4f70, 0x5a5070005e3070005eaf70005aaf70, 0x569070005e70700056707000527070, 0x5eb37000569370005eb070005ab070, 0x5eb38000569380005eb37800569378, 0xb1062010a9062010a10620109906201, 0xa14620109946201089462010b906201, 0x9c462010b9462010b1462010a946201, 0xbd062010b4462010ac462010a446201, 0xb1882010a9882010a18820109988201, 0x9c4a2010bd882010bd082010b988201, 0xbd0a2010b44a2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0xb4e22010bd8c2010bd0c2010b44c201, 0xbc883010a48830109c883010b522201, 0x91ca3010bd883010bd083010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0xbd0a3010b50a3010b4ca3010bc8a301, 0xac4e3010a44e30109c4e3010bd8a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xa4a230109ca23010bd8e3010b50e301, 0xbd243010b5223010b4e23010aca2301, 0xa20c40109a0c4010920c4010bda8301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb4cc4010bc8c4010ac8c4010a48c401, 0x9c904010bd8c4010bd0c4010b50c401, 0xb5104010b4d04010bc904010ac90401, 0xbda84010bd244010bd904010bd10401, 0xaa4e5010a24e50109a4e50108a4e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd0e5010b50e5010b4ce5010ac8e501, 0xac525010a45250109c525010bd8e501, 0xbc925010ac9250109c925010b452501, 0xbd925010bd125010b5125010b4d2501, 0xb4e25010aca25010a4a250109ca2501, 0x92506010bda85010bd245010b522501, 0xb2506010aa506010a25060109a50601, 0x9c906010ac5060109c506010ba50601, 0xb4d06010bc906010ac906010a490601, 0x9c526010bd906010bd106010b510601, 0xa49260109c926010b4526010ac52601, 0xb5126010b4d26010bc926010ac92601, 0xa4a260109ca26010bd926010bd12601, 0xbd246010b5226010b4e26010aca2601, 0xa25070109a50701092507010bda8601, 0xac507010ba507010b2507010aa50701, 0xb4d07010ac907010a49070109c90701, 0x9c527010bd907010bd107010b510701, 0xac927010a49270109c927010ac52701, 0x9ca27010bd927010b5127010b4d2701, 0xb5227010b4e27010aca27010a4a2701, 0xac5280109c528010bda87010bd24701, 0xbc928010ac928010a49280109c92801, 0xbd928010bd128010b5128010b4d2801, 0xb4e28010aca28010a4a280109ca2801, 0x9ca29010bda88010bd248010b522801, 0xbd249010b5229010b4e29010aca2901, 0x7a883110728831106a883110bda8901, 0x82c831107ac8311062c831108288311, 0x83c8311073483110730831106b08311, 0x828a31107a8a3110728a31106a8a311, 0x6b0a311082ca31107aca311062ca311, 0x8b5431107354311083ca3110734a311, 0x8bd4311083d43110ab543110a354311, 0x8b163110ac143110a4143110abd4311, 0xabd631108bd6311083d63110ab16311, 0x8b9a3110ab58311073583110ac16311, 0x728c41106a8c4110ab9a3110a39a311, 0x7acc411062cc4110828c41107a8c411, 0x734c4110730c41106b0c411082cc411, 0x83d44110ab5441107354411083cc411, 0x83d64110ac144110b3d44110abd4411, 0xb4164110ac164110b3d64110abd6411, 0xb39a4110a39a4110a35841107358411, 0x9b54511073545110b41e4110ac1e411, 0xbb945110ab9451109b945110ab54511, 0x9c145110b3d45110abd4511083d4511, 0x9b165110b4145110ac145110a414511, 0xabd65110bb165110b3165110ab16511, 0xbc165110b4165110ac165110b3d6511, 0xab9851109b985110b3585110ab58511, 0xac1e5110ac5a5110b39a5110ab9a511, 0x9b946110ab54611073546110b41e511, 0xa3d461109bd4611083d46110ab94611, 0x9b166110ac146110a4146110abd4611, 0xabd66110a3d6611083d66110ab16611, 0xa3586110ac166110a41661109c16611, 0xac1e6110ab9a61109b986110ab58611, 0x83d44190bb9441909b944190bb54419, 0x9c144190bbd44190abd441909bd4419, 0x83d64190bb1641909b164190bc14419, 0xbc1641909c164190bbd641909bd6419, 0x9c1e4190bb9841909b9841907358419, 0x7ace5190828e5190728e5190bc1e419, 0xbb945190bb54519083ce519082ce519, 0xbb165190bc145190bbd4519083d4519, 0xab9a5190bb985190bc165190bbd6519, 0xab5471909b54719073547190bc1e519, 0xa3d471909bd4719083d471909b94719, 0xac147190a41471909c147190abd4719, 0xabd671909bd6719083d671909b16719, 0x73587190ac167190a41671909c16719, 0xa39a71909b987190ab587190a358719, 0x7a906210a41e71909c1e7190ab9a719, 0x82d062107ad0621062d062108290621, 0x83d0621073506210731062106b10621, 0x9bd4621083d46210bb946210a354621, 0xa41462109c146210bbd46210a3d4621, 0x9bd6621083d66210bb1662109b16621, 0x73586210a41662109c166210a3d6621, 0xbb986210a39862109b9862109b58621, 0xbc1e6210a41e62109c1e62109b9a621, 0xbb948210a39482109b948210ab54821, 0x9c148210abd48210a3d4821083d4821, 0x9b168210bc148210ac148210a414821, 0xabd682109bd6821083d68210bb16821, 0xbc168210ac168210a41682109c16821, 0xbb988210ab588210a35882107358821, 0xbc1e8210ac1e8210bb9a8210ab9a821, 0x829272907a927290729272906a92729, 0x7312729082d272907ad2729062d2729, 0xab5472907354729083d272907352729, 0xabd472909bd4729083d472909b94729, 0x83d67290ab167290ac1472909c14729, 0xac1672909c167290abd672909bd6729, 0xb41e7290ac1e7290ab987290ab58729, 0xb3949290ab949290ab5492907354929, 0xabd492909bd4929083d49290bb94929, 0xab169290bc149290b41492909c14929, 0xac169290bbd6929083d69290bb16929, 0xab58929073589290bc169290b416929, 0xb39a9290bb989290b3989290b358929, 0x7a928310729283106a928310b41e929, 0x82d283107ad2831062d283108292831, 0x83d2831073528310731283106b12831, 0xa39483109b948310ab5483107354831, 0xabd48310a3d483109bd4831083d4831, 0x83d68310ab168310ac1483109c14831, 0xb4168310ac168310a4168310abd6831, 0xb51c8310a3988310ab5883109b58831, 0xab5493109b54931073549310a41e831, 0x83d49310bb949310ab9493109b94931, 0x9c149310abd49310a3d493109bd4931, 0x9bd6931083d693109b169310a414931, 0x735893109c9693109c169310abd6931, 0x9b9a93109b989310a35893109b58931, 0x7a928390729283906a9283909c1e931, 0x82d283907ad2839062d283908292839, 0x83d2839073528390731283906b12839, 0x9b948390ab5483909b5483907354839, 0x9bd4839083d48390b3948390ab94839, 0x9b168390ac1483909c148390abd4839, 0x9bd6839083d68390b3168390ab16839, 0x73588390ac1683909c168390abd6839, 0xab9a83909b9a83909b988390ab58839, 0xab5493909b54939073549390ac1e839, 0x83d49390ab949390a39493909b94939, 0xa4149390abd49390a3d493909bd4939, 0x9bd6939083d69390a3169390ac14939, 0xa41693909c169390abd69390a3d6939, 0xa3989390ab58939073589390ac16939, 0x9c1e9390ab9a9390a39a93909b9a939, 0xa3949410ab549410a35494107354941, 0xa3d494109bd4941083d49410ab94941, 0xa3169410ac149410a4149410abd4941, 0x9bd69410bb169410b3169410ab16941, 0xa4169410bbd69410abd69410a3d6941, 0xab58941073589410bc169410b416941, 0xa39a94109b9a9410bb989410a398941, 0x3a1820ac1e9410a41e9410ab9a941, 0x5a182000521820004a18200042182, 0x539820004b9820006a18200062182, 0x541820004c182000639820005b982, 0x6d18200065182000649820005c182, 0x5c202000542020004c2020006e182, 0x6d2020006520200064a020006c202, 0x532820004b282000432820006e202, 0x4ba820006b282000632820005b282, 0x4c28200063a820005ba8200053a82, 0x64a820006c2820005c28200054282, 0x4c3020006e2820006d28200065282, 0x64b020006c3020005c30200054302, 0x4c3820006e3020006d30200065302, 0x6538200064b820005c38200054382, 0x5390a0004b90a0006e5020006d402, 0x5410a0004c10a0006390a0005b90a, 0x6510a0006490a0006c10a0005c10a, 0x4b28a0004328a0006e10a0006d10a, 0x6b28a0006328a0005b28a0005328a, 0x63a8a0005ba8a00053a8a0004ba8a, 0x6c28a0005c28a0005428a0004c28a, 0x6e28a0006d28a0006528a00064a8a, 0x6c30a0005c30a0005430a0004c30a, 0x6e30a0006d30a0006530a00064b0a, 0x64b8a0005c38a0005438a0004c38a, 0x3a1920006e50a0006d40a0006538a, 0x5a192000521920004a19200042192, 0x539920004b9920006a19200062192, 0x541920004c192000639920005b992, 0x65192000649920006c1920005c192, 0x542120004c2120006e1920006d192, 0x6521200064a120006c2120005c212, 0x543920004c3920006e2120006d212, 0x6d4120006539200064b920005c392, 0x5ba1a00053a1a0004ba1a0006e512, 0x5c21a0005421a0004c21a00063a1a, 0x6d21a0006521a00064a1a0006c21a, 0x5c39a0005439a0004c39a0006e21a, 0x6e51a0006d41a0006539a00064b9a, 0x64ba20005c3a2000543a20004c3a2, 0x4c32a0006e5220006d422000653a2, 0x64b2a0006c32a0005c32a0005432a, 0x4c3aa0006e32a0006d32a0006532a, 0x653aa00064baa0005c3aa000543aa, 0x6e5320006d4320006e52a0006d42a, 0x3c00000034000000240000000c, 0x5c000000540000004c00000044, 0x94000000840000006c00000064, 0xcc000000c4000000b40000009c, 0x13c00000124000000f4000000e4, 0x174000001640000014c00000144, 0x1ac000001a4000001940000017c, 0x1f4000001dc000001d4000001c4, 0x24c0000023c0000023400000204, 0x5740000056c0000056400000254, 0x5a40000059c0000059400000584, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005ec000005e4, 0x6bc0000069c000006840000067c, 0x7a40000079400000784000006c4, 0x89c00000894000007bc000007ac, 0x9c4000009b4000009ac000009a4, 0xa0c000009fc000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xa8400000a7400000a6c00000a5c, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0x101400000ffc00000efc00000ef4, 0x1044000010340000102c00001024, 0x107c00001064000010540000104c, 0x11140000110c0000110400001084, 0x11340000112c000011240000111c, 0x115c00001154000011440000113c, 0x1194000011840000116c00001164, 0x122c000012240000121c00001214, 0x12640000125c0000124c00001234, 0x13340000132c0000132400001274, 0x135c000013540000134c00001344, 0x13940000138c0000137400001364, 0x13bc000013b4000013a40000139c, 0x13e4000013dc000013d4000013c4, 0x143c000013fc000013f4000013ec, 0x16640000165c000016540000144c, 0x169c0000168c000016740000166c, 0xf5000000ee00000585000001cd]
private def sub_c_0_0 : List Nat := [0x7717577580006ca3866cc6c076876976b76d76e39776f7707570007647676cc00079a7577586cb0006ca6cb6cc3866ca00079077d79100079179079000079279079000079179100079179100079d79e79179100079277c79e00079277b79d, 0x77a77c77e77f00100100000177a0010006b87a27a30006b96b73757a200076237e38f6a27a100076236d37e38f6a27a000079a37e37e00036d77079f00038238f6a277000079a38f38f00079a36d36d00075975a75c76f0006cd6ce75876e, 0x6a06e866734b79d39164b34935167979e0006386a035379d00036279464a7950003983976d779400035569635434566e69700035535466d69600069569669736469500077c79477c00079279479400077c77c00077c77c00079d79e79577c, 0x3bd7ad00079b3bc7ac0007a97aa08d7ab00079b3c17aa00079b3c07a900039c38065167d7a77a800038d6d738c7a70006d06cf3577a60006d76d635e7a50003576ca77135b69734a6647956c46a035e64a79e38f7a479e0007a137e35363a7a4, 0x4664153b71d241600041541641721041500079974574c46646600079b7467474660004654664672fd46500012e1b83e77b20007996e96ea7b10001311bb7af7b00007af1a63f027927843d7af0003fc3f11a72783f07af00079b3aa7ae00079b, 0xda1651a713274d46741b74e2101463fe02d44a0491d641d41f4412347450001313b01bb41f1d73f746b2fd46700079b3c03c108d6eb3bd3bc3b71bb41700046541641600079979c79b72874174872774374974a0a57440d674b4210c3468048, 0x3b24160000d60da46c74700079c4160bf05874674774600079979c6e96ea4214434640a50a90486eb43a43746a4151b64184194011d321002c3cb4452bd7470000d60da46e74600079b7994160bf6e96ea3c03c108d39f3a54170a54213eb0d6, 0x3e00003df3e03e11183df00079c0487b300079b74874700079b7417460007991d112b3eb74500079c79979b6e96ea4160bf7457467474214434704600a50a90486eb43a3ba43746b70e41570f1b61464184191d321041d3e73cb3b6059160032, 0x3cd41b7b77b841d7b70002790a73f243d1301bb41b7b80001a71a60d81617b77b70001ba3f241e2381d64417b70001bc7b57454687b60001b57454657467477b33e074374974a3e17b44667b500079974b7b40007997443e100079b3df3ab0c0, 0x7ae7b14167b73e727927843c43d1bb4186eb7b63cd3a741b3d513000b3f23e83e47b814d1d64564412327b916545716443502f3f70d87a97b37ba45d7b200079c0587ba0004144113437b90007991467b80007b21a61a73c63fc1314186eb7b6, 0x7b20493a34160c13cd3d53e43c61a714d3ad4412797b916543d7b77b200000b0d74327b70003a51ba39f1303e81d63ae2107b23c93a33d202d7b741d3e71611494417b200027923443c3f243d4410a61653db4022327b84587b70003a539f7b2, 0x7bd0007ae39f3a57b03f11bc2117bc4183f10007b17456eb6ec74773e6ef7497b26f173b7bb7bc00079b7397bb00079973d7b20003a539f7b03f141b3f100039f3a51301ba7b21311bb3f13f10003a51ba39f1303e81d63ae2107ae7b14186eb, 0x7c570345b7c600079915e7c500079912b1b53eb7c40007991462313eb7c30007996ff7c20007996fe6fc00079b6fb6fc6fb00079b3a27c10007ab3f13a03b00ab7c00007ab7ac7ad3f10ab3a67bd1bb7b17be6eb7bf00079b3b67be00079b3ab, 0x3f21bb1633e923400079b3a97cf00005b05d4717ce00008e7a90322bc7cc7cd00045945a7cb7cc00079c02c7cb0007c53b105d04e41f4412342340007c87c97ca0007b87c54027c900079912b7c800070345b7c70007c37c44020da41d0a93eb, 0x8d7a97cd7c744104c04e7ce7cd00079c46a46b0487ce00008d7a905c7ce7c70007cf3bb0a77c600079b3bb3bb00041d0a943f1194167c16fb6fc7c27ae7007017027c67c77ca2343b108e04e7a97cd3cb44105c7ce4614714367cf7b50a7414, 0x5c05b4337d31bb3e97d41313fa2340000c00a64267d40004124112107d300079b3ba3ba0007cf7ae3d83d70307d20000c30c17ce7d10001194167c17ae41d43f0a92347c608d7a97cd3b17c87d07ca7c53d84022bd23400046c46e7ba7d0000, 0x3ba0a90007ae08d7ab3cb3d844104c7ce04e1d84027b83b17d32313ba7d30003a73b10a97d30007d17a90d93423437ae47105c7d200079b3a87d10002340c31194163df7c17ae7d07d17ce3e37cf2fd08d7d27ca3eb0a93ba7c37cc0303cb441, 0x79b7117110007107d371000079b70e7d30002346fd7100007997106fd00079970f2340007996fd0da0001190a90a90004167ae7ab2340da0a97cf0d84714707ba0a90001194167ae7ab2340da08d7d27d303103045a4587b80323b10a9231, 0x3d41463c61a61303f77d74000dc0d94617d80002bd14c4487d70000c646b7117c344344b0dd7d53f73fa1a77d600014c4001311d641b7d500079b79970f73970070e6ff6fe6fb0a573a4210d671100071071171000071171271100079b712712, 0xdc0d741f0c63cd3a702f43f7da05a4707db00079b3c03c10597da00079c0c53df02f44843f02c05a3a90580dc4324500a614c3f33a900079b0c53df4204144710a60593ef3a97090c412c3f83f71a63a90002311b53cd7d90007991191183cd, 0x79b3df3ab3c07dd0a67dc4260c04617da05a4717dd00079979b3a26fb6fe6ff3bc7003aa4200c541f7dc7dd0dd4024362317dd0003cd7d902f43643f05a7dd00079b7993a73a26fb6fe6ff3aa3bc41f7000dd4021462313b17dc00079b3c0, 0xdc40014d7d73fa3a800079915e3fa7d74000dc3434613a800079c79b7993aa3af3a26fb6fe6ff3bc7000c57d83a83df4687017027037047057077083cd3a77d91463eb3a97dd3a200079b3aa3df3c03ab7db7dd0c50c64613a77da05a4717dd, 0x7e200040044121121041a41b1d74281b61bb4317e100079c79b0d70587df3c03c902f7e00001191183e47df00041941b1d17de0000dc4613423434717dd0003f71a61a73fc3a900079b0c57d63cd46b7c30c47393d473a1d63a83a80003a8464, 0x7db4614424144627da05a02c3a34567d83a200079c3a97d77dd4004681317de1303e82107e04507e314702c3fb7db1a77df3c27db00044940602f2337e27e300079b4413c07e22fe2fd7ce7e20004417e13a31191187df3e50c54280a60ab431, 0x41a41b1d270e00079b7993a741f7dd0dc2101307b91313fc1461651a770f7004713e770e6ff3420db6fe43f3e46fb02f2350c03a343642600b00b0003cd4020dd3a800079b79c3bc3af0c54687d63cd3a73a23a83a97d77dd4001317de1d6210, 0x70f45223343d1b60a63d17d80001650dd0db1633c670f00079941f0dc00b1190dd4144711313420db16343f41d39e3fc2bd2351461a744442139d0bf02d3d700b00041f7dd0dc00b3d470e41a41b0db4264713ff1b634343443f41d23300b000, 0x4874374974a3a03a674474b1314663b63a200079b3bc3af3a241f0dc7dd3a800b3b67d84713420db43f41d2bd2354214367d43df3e47b10bf6ec4446f16ef00b00079b79c41f3a87dd0dc0dd3433a743f41d02f2bd2353c004842644702c401, 0x41e44023374800079b79c00b3af41f3a87410dd16534370f3a73e53c743f41d1181642bd23502f4613c039d0481a64473f202c23345274400079c3af3a23e50db4714701640583a074100079c79979b3bc3af1193e20a54210bf465741748468, 0x3c73c51a700b0007d80c61197d60dd7113e27c30a53eb1a73e73c57e00c47d53dd4093dc1d72bc4007d500044a46a42a70e7db7e00002331b73c97db0003cd3d53e51180c474874b3c73c51a77d80001314002bd14c3dc74b00034370f43f41d, 0x3b60db7484717410dc3a20003b60c53a97d746b4001d83b60003c574b3cc3d214c2114003b600079c79b00b3af1a61a73a13fc3f91d83b61d14654680480c53c03a602f74b43f7413433a200079b3bc3af00b7447d54023a27413d53e511874b, 0x7e30003a94611647d80001a61493fb3fc16474441112c1314154051b51473f245a2337d50001b93f21b72333ff7440001183af3a241f0db3b61653433a143f02f41d2353a339d1a63f21b72333ff3a20007414710dc3b600011800b3af0c43a2, 0x3af41f7d87ac43f41d7d539d7e33e12332bc02d7aa7b342645d4477ba7cb4114343de1b60a63ce45b0007ac3af45945a3ff7cb1307be7c41d146574674746845b3e074374a3e17b44663e10003fb3fc16441112c4151b53f223345945a147, 0xb3af3a23e10c445b0c57437417483a20000c53de4667ce7b31d84657be1d17430003a03a614c13140046600046846b1d11d87be45b0003a211800b7ac3af41f0db3b616534343f41d7d539d7d845b2111b97447be3e174502d4657aa7b33e1, 0x3a245b7b57be3e12111323fc3b44181301d73ca3a441f02d16343f3b63433a200079b3b43b40007ac3af4683a93e11b574545b0007be2111314183e100000b7ac3a23e141f0c40c645b7c446a7ce0c54153a61d23a20003a20dd0db3b63e1000, 0x3b645b0a51b53a14153e13b44183fc04b1303fa3b51d204946a3e10007bc3eb3b13b404b45b0003a23a57ac3af45b2111327b53b44184153e11d21d73fc42641f1301b61633ff3b53b002d43f3434714707ba3b600079b3b53b50007ac3af00b, 0x7497bb7b273b7e40007ab3f10c60ac7a97bd7d50ab04b3bf7e30007ab3f17bd0ab3b03df7432787444284367483e00d745f7d50001640dc39f7ab05c7480007a93bf43d05a27841d74400043d43c0a67430007c13af7be3e17410007ac211132, 0x7a97e81b57c87ea3b17e80007c47b57e904b4687ea0007451b57e90007ab0da7107416fb7e37e77e80000a57134210d67e70007aa7a97e30bf7e54654157e61d24684690497e300079b3b77e60007e40bf7e50007b16eb6ec6ef7476f173e, 0x7c87c57d37c174d7553fd7b174f7566fd7507127517137527eb7537d07547ec7ba40c40d42e1bb7ed0003433424704717ba7ec00079c75475400079b7537530007ab4177be7eb00079975275200079975075000079b75575500079b74d74d, 0x3cd7d91bc7be7f50007a97aa02d7f40003c97f27f30007a92102117f143f7da05a4137f20007aa7a90497f004b46b7f10007a904b7ef46a3fe70e2107f00007aa7a904904b7ee7ef0007da05a4637ee0007ab7e87ac3f17e30ac3eb4217ed7e8, 0x2fd46b7fb0000dd0db0dc4717fa0000a97bf7ab3f17e30aa7117f57c30ab7f67f87f90007ab3a63a07bd7b17f74171310a539f3af0aa1bb43d7f80007b13cb4007be0dd7e46eb0bf0a54217f70002370ab45a3dc7f47f60003f143d43b2310ac, 0x7c17ae7fa80241f3a27fc8030001180aa8017f67ad43d0ac1b53cd8020007ff8007f52370ab3dc8010004544577cb8000002bd2bc7cc7ff0007ae7fa4417fc0c40c53a27fd7fe0000ab4284292787fd0002fe2fd7fb46a7ce3e07fc0002fe, 0x6eb6ec6ef7cb7cc4586f17c30bf71f0007217d371c41523471e71f7208047c98051313a980671e0003fc3f313070e41b1d71b642680600041b4182108050000a52313cd80400079971f71f00079b71c71c00079b7217210000a93e27fe803803, 0x4703a03b00d72323d14261d280d00079c73580c00079973380b00079b73180a00079972d80900079b7298080003a93fc1a61301633e741a4138063430a543f3cd2358070000dd00b4412371ba7f57210007ab3a50dd00b4002377447200007b1, 0x4020bf4161657e041f1d64160003a971e1d741f8071a71653e74027b814d8087bb45644472b73a80972e72f80a73280b80c80d4210bf80e80f3d173680d0001d21b642680f0003b043d7cb45745823380e00040241f0a523543f4573427cb471, 0x3f139f41680e81000041f3e91641317b980e00080d41b1303fc1a73e72103a971e7b16ec6ef4167bb74c73a7b47c574a40241442174714d0bf4563a73d580e7e07b73e40a74350d843f02f7a97b37ba45d4160003c93a302f7e00006f17b83cd, 0x41d4331190ab8133e53a10db7c547181400004b1d53a38130001181193e50ab0a84331190007a90a97f302f7f44597e84087bf7ab7f98033af71e8118120008107e58110007b16eb71f7c40a57117a97aa7ab4217c345a44a0497202101d6721, 0x44a8180004210dd4414001d746b42b8172fd1bb3a47d63af04c7d60004004411d68170006eb41742d8057ba1bb42e42e00027923681503039e3a47cf0a53ac7d908e3b43ad12d8160003f17f50ab0ac3e58150007ab1bc2794003cb05c7ec46e, 0x3d92bc3db3c83df7b142e0a50ac6eb7ac43942d3bd0dd05c7d047134242e00079b3b73bd1b63bd0003df7557563da3e40a93d92bc45674d74f7507517527537540bf3db7b14210dd40042e7d641b8177ce8183b942e00079b7ce3c13c002d02f, 0xa93d92bc3db3c87b17276eb7280bf4210ac2357ac4393ba43a7ab02d1b63a441874f7500002bc2104000dd0a905c47141405b34239e14816339d08e74f4213be1d51b741d74f0000a939d0ac1b93e93e704a74f00079b7277270003da3e40a9, 0x4563df42e0d67c94027500a57c33b10bf02f4657466f17a939d7b375114846846975275342e0003b44191d37530003e40a93d92bc4563c839e3c302d12c39d3a33fc7b812f4027c91627d07520007b17426ec6ef7510003df3e442e0d64023da, 0xac6eb7ac4397151b643a43b23342e0007ab41941874f7150007bc7147d36fd7127137157187167140000d67bc4217d30bf6fd74671274271471771671400079971671600079c71a71a0003e40a93d93da3c23c31487500003da3e40a93d92bc, 0x4188172100dc3cb3bd0001b623241b4193cc7de7170a67c47183df72272372500079972372300079b72272200079972571800079b72671700043843723371600043a43b2337150003e40a93df7b13da3d93c82bc3db45642e75071b71a7140a5, 0x3cc4017267bc40941b74f2103a37e002d3b13be39e7b814a0132331307113e73e92fe0130004003cb0dc74f0004194187e62104007be05c72600043c4322330d642f46d3437160002bc7b17276eb7284150bf7157162323bd1b67253cc4017ce, 0xdd7160000137f43df3e442e3bd0a50a91b643d23375014839e3c302d12c3a33fc14a12f4020d61627d00130003c23f012c75000042e7f47cb3df3e43bd0a52bc0a93cc40172674f7ba7bc41b2107163ce0130130003df3e442e3bd0a52bc0a9, 0xbf0484217c30dd45a44a4001d300b7442373ce0000bf71104800042e3e43df2bc3bd0a57f47167ba02c4650bf4217ce4270d60137d03cf34381701300079c02c04844202c0003df3e442e3bd0a52bc0a97160134153cf3ce7bc21041040f3cb, 0x42e0133ca3ce3d00bf7e47d32347467420a54650a97ff7cc3da02c7b874f3b12107e03da0003dd3da7cb3da0007b18107d32346fd7127e77eb7cb7ff7cc7b83eb23543a4371b64017263d00000a93df7b14153ce6eb2100a53d07bc71f7ab7e4, 0xab7443da0007ab3a54210dd4000a942a46b2363d03af3a03dc14c3da0003a50c50dd40041f2363d00003e40a90133c942e3df3ca2107be7e48100bf3ce00042e3e43df0133ca3ce3d00bf4657e43da7a97aa7e61d24684690490130003df3e4, 0x7126fd4270007aa04901604b3ab3a70bf46700079b3ab3c03c108d3aa2fe04b3a77dc0ac0ab3bf3ab00046a46b01601600021021141b7ab43f3431623e74671b83af4270007ab7aa7a90a97b17be3a56eb7e40a50bf7bc4213da04972000b3dc, 0x39d7427512313b14277be12e3af39f1bb0aa43d71600003244105b05c05d4714270003e40a90133c93df7a97aa7ab3ce3da2102113cf4270bf46570e4684690493ce0000a93c921021141b7b14170a57a97117e74213eb0d67557564274677d3, 0x3d47500007b83e97207d10c33a142739f0dc0ab4207200003e97b87427512313b14277be39f1bb0dc4207200000497b83e53e30c37427497513a339d3dc2310d61d31d57cb3b14134273427be44e12e7ba3af4201bb71f0000497b80c17d13a3, 0x3df0bf4657467477e46f102c7b37427494157ba4684690a50d64322fe1d51d340241b3ca3a40c31b644141f43d2364320000497b871671f7207507427512313b43b11d31d54273d47be0c312e39d0c30000497d10c33a14277ae0d93fe1d31d5, 0x3e92382363f343c1b675000015f7ba7a97aa3b304904b46a7200002bd4453f63fb3f51a614b4463ff3ca1630c141f39d23804b3b144600044b4427c37b83ba3eb2797ac41f05c71f0004657467b374244b7c37160000133ce8003e40a93c942e, 0xbf3e27550002bd46543e44544672075075234241f2383eb3b17de03212c3f13f37540ab0a90bf3e24460003c73f30ab7540002bd4517523e914c7543fc75200014c16341f7af2377540002bd45123823743d4332787520003ff41212c3fc14b, 0x1631643fc4460002383eb3b17de03212c3f17557560004464653f63fb3e63f57de1b61a61633f445f41f7ba2387a93bf04b7520004464657523427da41f7cb2384013b10323f175512c3fb3e63f51b614b43d3ca0aa4460003eb3f37540ab0a9, 0x3437eb0001641314714343cb3437524337560002782fe41f3e93430dd16570f1643a104b7a97504517cb14c4477520002bd2334474527cb7500004654463ff7503fb3f514b4460003ff7567503e941f14b1643fc7500004654467527563e941f, 0x4654267eb7257af0004657af7257207b03cb7550ab0ac3c775600041c46541b41941274572027942472000012c1644123f40007b84464414474653f63fb3e63f57de1a61631b63f47567af7eb3e60007b83f33f03b02352317cb7ac05c471451, 0x4194013cc7450dc1bc3cb4190003e67b84464474657563e97af12c41b4197de7207457c472527943a7200007b87af3f327923143a7af0004657257201bb3cb7550ab0ac3c77af0003e67b84464414473f47563fc7af1a67560007b8446441447, 0xa93c93df1d32fd3ca3a43cf04939d71f7b33e64430d67d034316244141f3eb0303f10ac3cf0007b84654464474413e67204193e91633fc12c1471644013e60007b84197563eb3f37557de3cb1bb41900027923143a43772575600012c14741b, 0x7cb0133cf4487b343f3df8004327163e40a97cc4430d634346d7ba46f44639d3e705a0593a47db3bb3be0a54460003df0d646f7b11621603eb3f63fc0a54196eb41544600012c1474014190003f63c40bf3f60003ce4327ce01380042e7cb3e4, 0x3ba3bb3e508d0ac3f13cf00043a4370a63ce0003df3e47b10a942e0133c93ce7cb8004327163cf43f4487b34467c37b86eb3eb3f641571f4607ba4714193423fc1603e72797ac41f04d0130007b16eb4150d634342d40c75621071f0003ce42e, 0x40c4324464483e771671f1603a17ba4717c54460007b304d45f71f0002791bc7be7ab08e04d7cc3b43ad1d541d7ec4412360303ae3b512d7160001d53c90c10d841e44600041d3fe1d543200005c7ec45142e0008163cf3f60000132792363ce, 0x2c7b34483fa7ff12c7266f80006f96f86f30006f16f26f36f20004213eb7c57b87d08003437ff44d44d0001d17bc4657b33e04460003cd2794461d11b57c84223ba3a104b4220003cd1bc2797d37be2347ab7cc8147ff0312363f603042e3ae, 0x6f66f76f36f86f972023527975643f0d634342d6f90007d32347b84152352794457ac7b30313fa46412c7267560004150133ba43a3e70a61b63d23d321012d7be39e08d7200003cc43a2353dc4484450c06f90000a61b63cc3cc0004157cb6fa, 0x6ed6f02313e780014a7ff3c64561487cb4586ed0002352314544577cb6f00006eb6ed7d34156f02346f27b86f46f53a16f66f76f30a66f843a2352794457ac7b30323fa42012c7266ed0007b10130a90a56eb6ed7d34156f02346f27b86f46f5, 0x5c0132346f94447d37b16eb0a57c43e53d441074f0dc0a60153f13ea80e0150007c16fb6fc7c26f87cf8003d723502d3ba6f90007ce0136ed7c16fb3e37cf6fc7c26f83ce23527943f7ac08d04c7d241f6ed0002317006f80000137b16f93e5, 0x7ce44d6ed2fd7ff4417ec2350130154644337b34477cb4013bd2317113e57d40ab1bb3cb0150000133ce3e53e33dd3bd3bd0007ce44d6ed2fd7ff4417ec2350137ba05c42f0157c33ce7ac3e53f10ac0150007ba4607b37ce44d6ed2fd441, 0x8002fd7ec3fe1d33a40493ba2791b97ac4393dd41a05c3e61b64207b33dd00041b1d33fe7b93423437ba4703dd0007ce44d6ed2fd0137ff2354417ec7d00153bd7c33ce3e53e30d60150007c52357ff6f94560d67cb3a13c645802f1483ad3bd, 0x2366ed04d3f17f50ab0ac3e546000044823742827827943d6ed0002fd7ff8003dd04d3a23b67ae8044600007ff0157cc7ce3cf7ac03142e3dd41f04d3cf00041f2fd4480313af14c3a93dd0007ce44d6ed2fd0158007c33dd44141f238015000, 0x3cf3eb7c57d034346041f3dd2fd7b304d4453a23b67cb3a54091d73cf00001323674343d3e52370a93dc4600007ff8000154437cc7ce3cf46081641f3e97ec16514b43f3c639e0a90a50497d13cf0003cf7ff8000154437cc7ce2fd43f343460, 0x7d041d7c53eb27972005c04d46140b0002fd3a23a51d66f97200007ce2fd3cf0154438174003a404c6f93f142b1bc2113eb7c57c87d040b3b405940b0003cd41b0ac1bb1d742b42b0007ac3af3a23b67ae41b13180d6f90000154437cc7ce7ff, 0x41d7b03e53cd3a13ce1bc05d7c47be3cf0000a90d67cf7d10497b00004437c53e97af7b00a90d67cf7d10497af0004433cd3a105d7ac7c47c17be3e17b00007c543f7563cd3a13b605d7af0000a90d67cf7d102d7560000154437ce2fd40b7ec, 0x3e540b7b00003cf0132fe1d504b3b43a31d14657e47b37cf46940b8007af44141f4603f640b0003df3c93fe0c13423433e34714700d77af0007e41487cd3ad7ae2330a87434231b540b0000137ce0157cc4433cf40b4417ec7d07c53eb7af279, 0x2363b57eb02d7ec3fe8100003e54004412fe1d80c53d47fd8177eb0004223cd2fe1d57b03b441804b3ac08d7be1bb3bf43d7cc23602d4414327ec7cd0007aa3be3b53ac7cc2361ba0aa3cb3ac0003cd1d14467c84693a104b8137a90c17cc3c6, 0x81a0003cd7be7ab08e04d7cc7b33b41d581643d2780aa23641d7eb7ec8190000ab3de2377cb4478160004157cd3e74223cd3a13ac12f3b441808d3f17be8101bb1d24288140004653cd1d14151d82111323b44183f51bb12c3b043d7cc1ba0aa, 0x7160007163a14653cd1d18107be7ab04d7cc81643d2780aa2363e57eb74f7ec4337160004653cd1d141571681a8191321d82113f53b441804b1bb12c3b043d7cc2780aa23641d7eb7ec7160003cd3a17544464158191d82114181d212c1313f5, 0x2117be7e67cc3a13ac12f03008d39d3cb0a83ac0003cd1d14467b04687b00004223cd7cd7161d14464687160007cd3e741d4223cd8147167ab08e04e7cc7ec3b444112f2360303f23b512d7160004157cd4223cd3f17be2114181bb4281d2716, 0x3de0000a93e20bf74746874904b0d63a34021d58140000ab2790ac3a13cd3e53de1bc1182374003e27b181044305d7be6eb1b581000081341d4687ec1d17ab7be8100003cb3a503103244845a2bc7cd0004227b03cd71627843c43d4151b6418, 0x1b64187e61d52117be3ac3de8193cb7ff03142e40171f7ba3ac00021108e7cd0a83de39d12f3de0000ab8103eb3b13de8147ab3a67bd3cd1bb7bc7be3de0000ab3eb3b18143cd3e53de0aa11823743c3e27bc4151b63d27261d52114614007ec, 0x3b43dd2114003de0007ab7ff03141f04d3dd4487ce2fe3dd0003cd3ac4437ed3a13eb2791bc3de1b56eb43a3ba4377b108e3df3f10a63e53e21183ac0007be7ab08e05d7cc3b43ad4002360303ae3b512d3de0003cd42271627843d43c7b0415, 0x7ab3de6fd08e04e3b441f3e91d505c7ec43f7d84537ff7b37cb4477120003ac3cd4433de7c84223eb6fd0001b57c87ac6eb3a17ab08e05d7b17ce7d13ba41f7c604c4220007d32346fd7127417ab3de3a17c57d07137ec42d3de00074108e05d, 0x46b7201d642b3de0003cd3ac6fd3de1d17c87b03a11b57ac42304e3ac0006fd3ac3cd7413de41f3dd1d84003de0007123a13cd3ac7417ab3de05c7164534713e903116305b1323cb39e0db3de00005c7ec04d4612fe2fd7ce7160003cd3ac741, 0x7ae7ac3af7203b671e7e40a540a41f42116542b0000bf0a53eb40a0000da71c7106fb71d7130a57c93b14080007e80a97ab7a97f37f402f40845940221005a8123de8110d640a3de00040245a4087ae3d73de7213de0003ac0a93e27ae0c50c6, 0x3de3a53a27e30ac7114217c30dd7447f64003de0007ab3de7127bd7ae3a20ac0ab3bf3de0007bf7e84083b97aa7a90a57e47e53bf0481bb7c34536fd7120007e80a946b46a44a3e070e7f43da2103c96fd00042b04908d3a245300008d0493a5, 0x8120000137aa7a97b03e581004b04946b46a0c08110007a93ac7b002f43f7da05a4714707cd8100000133e50d77cd0003ac3a73a17b87c87b07b00007b02347b00007d37b00007127e37210007aa7a93de0497bf7116fd7c37120000a97bf7ab, 0x44c72b1477b480974a72e74772f80a73280b80c8163d51d23d173674a00046a46b0c50c03e43c48147c50db46381600079b7ce3c03c108d3a540041f0aa23842a8140003a77a908e3cd02f43f00b05a7da47141341e4401ba0aa2363e54000dc, 0x47115f74a0003a77a908e3cd02f74a3a539f3c31313c941b2103c30007a908e3a539f13141b3a61302103e83fe05a7da7ef41447015f0d73fb3c31a70a73e73c30003a77a908e3cd02f81204b7ef46b46a7f03e07be7b16eb7c380845445774c, 0x14d8123af81b0ab81b0008191180aa43d0ac3ac81a2384414000c41d43e841e3e716081b0003ac7b07e081a00027927843d8190002bd7ab39f7b414d8120003a574c7b40007a97ab7ae39f3f13e17f143f6f97da1303fb3fc74a05a74c000470, 0x80900073080c73400079c7347300007b16eb7e47bb80873a72b80b72c73272e73072f72c00073080a73000079b73073000072c80972c00079972c72c0003af72016441f81c0007a97b03ac02f7aa04943f7da05a47047174a7ab0d77483c4817, 0x2f4131187ea7f37be7210007a97b03ac02f7ab7aa3c304943f7da05a74a47141381b3a67bd81c3f180a1187be81a7f241300041343f3ac3f11180aa0c481a3dc4352792387d93e781745472c12d1617343ed3f58092321d242880a0003d1736, 0x8e7df0ab3a204904b0c246b7d481c0007ab7c03af3b03a07aa7a90497203a980f7d43d181b0007217bf7ab7a93de71204b80a80c0007b080a7e580b7ae7dc0c680a0001b57c83b180b0007b040874180a0007bf7ab7a97c03f17213ac7b0811, 0x3b07a908e7aa3a57ae39f2107b141b4171bb81d80d3f87f081e0003a77a908e3cd02f7aa3a03b081c3a57ae39f7b141781d3fc3e83f81a77b87bb73a7c57f043f3e77da0a74714703e400e00e00013041b1bb80d04904b46a46b70e81d000, 0x3b03a07a97b03ac02f7ab81b00e81a81e3a27ef04b46b3d00c580f72b00079946b46a0c03df3fe70e2103d17294213eb42a0d63d044c44a1463d000079c79979b4150a57d93d144c72973945473672b73b73572d73d73372e73e73272f731729, 0x4644143e604d80f1b743b3e60007a97b37d32344157313e604d3e60002317ac3ba2797310003ac4430d672f00074d7d046f0d87d139d74e1603fc3fb72e41540d12c40d0007b16eb7d90a572e0007ab7213af7bf7e67be74172b13172d0007c0, 0x3dd71f72f40d2353e60007a97ba3eb7ce3ac3a17c37310323ba05c23571f40d7320004414502fd7cb44840d0003eb7a93cf7ce7d32347c140d72f7c37313ba2793e60d63a105d03241f81704c3b53e60007d32347c33ba2793b41b97314157a9, 0x12e3e939f1bb3ea43d43612c0aa7ba3fb3ca1482360c340d0c30003e67d32343b47c17b83ac0a90bf39d74712f7497c912f0007d32347c17a93e67b83ac44372f0a97d039d1623e60007a97ce7d32347c13eb3e67ba7320a53ba2797ac05c46d, 0x7be21080512e3d439f3af0aa1bb43d7320003ea04e4270323b544121012d05c3cb39e4710db40d00003205d04e4413ea00012f3e67d32343b44157c17a90a90bf39d4657467476f17b37427494684690a50d62fd1d37531d53b13b54024277be, 0x2101b83d46f90a70c11d43f241e7327350004153ea04e4270323b54411b705c43c43d4141b67350002111b97be3ea04e4270323b53cb1b70a83f243573273300041f3e916373200012f0c33a13ac3e67d32343b47a940d7317be73221140d000, 0x40a0004704717ba3e60000a93e22347fe3b40003f10aa1188012340000a90c37d139d7b17e46eb0480a540a4217ca1627d012f0007a97d37c13b42343e612f0c33ac3a140d3ad39d73373580473104e4273b53bb1b70c30003ac3a17337357be, 0x3c98007ae7d104b1d57337dc7cc8012367350007b83b13a12310ac7ac7330000c340d40d0000a97d17e40bf40d0007ce12f08d3f12343b40c47f74413d340a0000ac0a97ec0dd3e60db01340a43d7431bb3d33d22103d30002781ba41d3a4049, 0x40d0a90dd3a83e62110db3c902d7cf3a47e51ba41541843d43c1b673b00040d0a908d3f17be0c67e53e273574f73b4000dd7350000ac0ab43673b0007d108d7ae7ff8007353a243f8012360597cc3e673373973500002f04b05a43f7390007ff, 0x7b07c77f700008d04c7ce40d04e7b07d300040a40d75308d40a0003f10a940d7350ac73b05973d73380073e02d7530004584567cb73e0007ff2348014601ba3ca73d00073902f04b3e643f0590590000c60a97cc73b44180123673b0007cc0ac, 0x6fc81f00040a81b40a00081b7ce12f45381b0007f781b81b00070d8013a20bf7ae81b0004654687b38010002fe7ac40d04b0497fe0bf70a70c7dc7e970d00070d70c70c00079b79970d70d00079b70a70a0004654697b37fe00008d7d340d41f, 0x1d38260007b88263f23b17e008e12d39d8260007b82310ac3bb3a14278260001ba1bb43b43d2318250003ca3ff0db3cb8233e91bb43327827943d8240001631313fc8230003dd8218220007ff03142e8210000a93e27207ae41f7fa8200000da, 0x1b72353fe8280007cc73e7ec05c7167b88248263e97c72314394333ba1b608d08e3b21634521307cb40582700005c44d3b13ea7c747116382339e3cb0db7c70007b88253cb1198262780aa41d4333cf0ab3e23e50bf0ac4653b17b37e0469, 0x3b912b1b53eb12b00079b7ce3c08183fe7da05a47040400043b44104d4004424207cb1bb4391b64154043c86eb8170a67b146b3e21d804e0a93a73c80007cc73e7b87ec05c7168248263e97c723143982723582842e3fe43b7cb2101b640543b, 0x4e4070004074498174040007cc73e7b843b4413c844d3b104e3c800043b44104d4007cc73e7b82313c87ba45012b7cb44844923581704c41d3e73ba3ff16008e3b23c800079b7992fe1d42fd7ce46b3c01d704a3b73a60c53aa6e96ea417404, 0x3c808e04e3ba0157ce2790c44494550003cb4497ec05c41121121041b4490003cb7cc41f04d4047cb4554503db7ba42043b3ca3ff41b2111d84117c30d84393d20a64490007b881721046b1d804e3a73b10a92313c93d23ce23543b00044d3b1, 0x4477b34614070157ce1d33ff41b0db2113cb0150001d541b4142103ea3cb3a10dd4070003c87cc73e7b840044104d4047cb4553a14071d80c641b3db43b4040007cc73e7b84414074003c80157ce0c481744941b1bc4070007cc73e7b8407231, 0x41f3b87208173dd8240003e270a70c3df4494557150003bb4397db3c93b81b97c83b14550004397150a64390003df3e23ce4490004047fa40700041f0c47ce0c63c87b004e4040003a241f2fe3c80007cc73e7b83c84047ec05c7164114017cb, 0x13080e3fc82a0007ce7207ac41f7117ec7c37d072f82000012f7ce0a970a6fb70c3e281f7c282008e8220154073cb3d87157c47017c33b84027021d68178278243e905c7ca8297150001302103fc4111318290007d07038247fe8270007ec05a]
private def sub_c_0_1 : List Nat := [0x71582008e82c4040db0dd3e67150007b17ce8220153cb82c82e8173b56eb7c482c0007ec05c7167d03e90d682d3e682e00013221182341182d0000a93b81d68173e913082a3ae1657db42182b82c0007b10a56eb43743a4158051b682b000210, 0x70870800079c70770700071512f7ce82c44d42172f7d005a82f83082c0003eb44d4213be7cc7ed2363b83cb1ba8300000aa0ac3be82f0007b10a53bb6eb3b51ba82082c0000a92790ac3f13cb08d7ff2383c97cc1d32363e73ae12d82000012f, 0x8330003f13cb08e08d7ff0318218003c944b71f04d7ba8318320004424017b34650177ca7b87037cc2363bb7017028310007b34653b13b22382797cc14b2363f53bb7011b57023b870370412d7053e77070177084257090a612c3f001700079c, 0x6fb70c3e208e81f82f7c28302794497c46f83b88322103c97ff8178338360007ec7d00a98333e28347fa8353cb2101bb41183300083543327883500043343d2798350000dc05c7ae8340000a58333be3cb1ba8330000ac0d63e64210db0c6441, 0x7200c38381b580041f14a1a67ff3fb3fc83945616472c4197343d173683a0007d13d811883900039d3ad0c37a96f02796eb7ac7b17c604c83800042704e04c7ce04c0007b03ac08e02f7ac8007c38370000a97ce3cf12f40a71582c3b43df70a, 0x6ec6ef7e47e939d81a7d983c7c36f275583e83f12d1d33c63f284084100000b0aa8400007de41a12c83f00083d6f483e0007991462313eb3c40bf83d0007b87c83cd83c0003ba0a87e07d11b87b17be6eb83b0003af7ac7b03ac7ce83744d7c3, 0x14600079c79979b4428440581462313c03b13eb02f04b44814600044b0bf1d13cd8440002100130c37a97b38422bd0323d98003a502c72e7c30dc3f23c80aa8430002103cb74f4007dd0db8420007dd4621d37dd0000c33ac3f17b083b7d17b1, 0x8447e084534245f8461d721041b8450004003a52bd0c53dc84600047045e34345f1470c43a58450001180d83f13a547045e34314741f8440001d71d61d841b1470000c37e912c41b2100137a98422bd0323d98003a51474190dc14644845f7fb, 0x8480003ff84784802f14839d8480003d94517cb8480007a97aa02f43f04904b46246a70e8470000dd3d17df3a83438460dc3c58473c43c712c3c500014a7b87c544c8470003c23c512c3c50000dd0dc3d58460003f139f806131164401806000, 0xab3f23e514812d0db3ff3e40003cd4653e484545d2fe45f7de3a57df0db7e047045e3c51d34128483c50003d13e43cd8067df0db7e04702103c57de8487de0003c43e40db3a73a87df7e03d112c3c73fc84812d7dd39d1d202f43f1d304b46a, 0x2107e040e8443433c63e545f1300c539f3c500041041a3cd3a540f34345d40e1d345e70f3af3e47543e40003433e404b7a97d07c54120ab0dc43d4332783e40003d53e512c1180aa41a3a339d3f212d41200041d43f0a827802f3a339d43d14a, 0x3fc3fb1467367374197387ba3e40000c37e93d112c41b2103d53a73ac8431463e43cb74f0c54194471460003d10c33df7b16eb6ec6ef3a13ac7a92bd0323d980041972e7c36f27ba3c53e40003cd7b343e41c7cb6fa3c56f56f66f341a4103e4, 0x12c05c41b8176f30000c372e7c37d13ba3bb0a74120003ac44d3cf7ce83a40e3f12342791180c44413e47ec04941d4100007ce7b03ac3f11180aa3e43bb02f7c380040e0003ac3f17b083b0c381a7d139d7e484180072c7ff14a73073473e148, 0x7b06fa70f0006fa7b16eb0c305908e3bb3b57ac7be1ba6fa0006fa7d13ba7c604c7ac7ae83b6fa00005908e7cf3bb7ac7ae0aa6fa0007ce3cf8364103ac7b004c08e03201544d4120c383880083945614a14823572c3fc3fb3ba7341b5809419, 0x40d80a04b8010bf7ae3e23b440784300083640d04b08e8010bf7cf81b75380a0006f37b07de80a7538437de0007b03f182f0ac7cf3a439e3be7e58067be8430001301ba3af8060006f37277ac7c67537cf3b47de0000bf7287c60007bf6f33ac, 0x3cb03284c0007b03ac6fa02f05908e73904b80043f3e623184584b0008453af3a23a584a6f90d821081a8450003a439e13084a0007ec3f18458493ae11823416081a4003e71b88450000133e57438490002780aa3e739e1608450007de6f30a9, 0x80e3a31a70c184f3e88500007b03ac41b41a82313184e1a71b639d83884f43d8500000a70c13ad00e7ce04b84f0003ac0c37a97b87c88003a72bd14a73e3ad83823343c84e00003204e3ea4413e67ec05c0db83584c1bb41141421184d0003a5, 0x8260003ac7b00326f36fa84b8518392317b87c785200004c03204e3ea7cf4413e684d0db7ec05c3e984c7c782d82a41b7c70007b03ac3ea84b0c37e41d104e03244105c4143e66fa84d0db3e984c85013180d8510001637b02fe04b85021082a, 0xa97277ac7c63df70a70c3e24494550153dd8214550006f385208e40d8540006f33ac7b004c8520133e57cf3a439e8268538520008007ff02f4567cb4581483ad2332357438530007b13ea08e03204e3e60c34417327e46eb7ec05c7e9826414, 0x2f3df7ae85711804b3d67c385800080c7bf8117a972d7b07ea4133b03a07217ab3af3a23a93a57d48567208570007ab3af7ae3e17ac6f94162100a581a00e8560007ab8528550007277bf6f370f0a98437c640d85444908d4553bb27870f000, 0x8638640008047b87c33b104b8630004547aa7a985f7f11fa8618620008603548610001e20664b98600003fe4577ef7cb85f0003af00b4163a585e00070f72b85d00070f41385c00070f7ea85b00070f85985a0008557b03ac8118588590007a9, 0x71981705c02c42071b1b63ec71a00071971a71900079c7197190002317b83b18670007a97aa7ab72180c81172d85a06607a3ac7b085b02f85c85d41b86586686200b3a57f30e310048a86500070f7d986600070f8648650007a902f72185e862, 0x1ba2103f13be3ae3c90152791483e786a0003b58683b83cb7c88698690007b03b10ac8690003b83b51bc7c83b18680006f385240d08d08e0a97cf3a439e7e50bf7c671c4154657fe80172771d7b31d30a54088673c94183be7147cc7ff148233, 0x8557130a94903e282e0003df6950ee06c0740f749049000079b49049000079c07407400079c06c06c00071a6f385240d08d08e0a97e50bf7c67103b57fe8017277131d34080d63c93e67ff86a81782e0db3cb7130000a98698334414002fe0c6, 0x3a58702313c84602783ca12d3ad3e704b8710007ac3ce2788700000137432318157ac81500083c3c63e57b086e3d43ca7b640b86f0000131308063af74381586e0003e57b03ac80085314a3c686d0007d17ae11886c00080c84386b0007a3792, 0x1d60c57fd8750003ac7d923880073e14a1483e83c60aa8740003f16f384384b3ac0133e58720ab8193ad16086d3c67b88730003e501384b0c37b03ac6fa3f10ab8198353ad7ba0dc86d7e286f7ff8713fe8720003e50134007b83c63a1032815, 0x7318780007ff0c33ac1180aa81a7d139d3ae3bb12d7e41487e973e0158778047c38758770003ca3ff0db8770007b03ac04c3f10aa1182340590c33e483b39d7fe41e8741d10db8758760004004412fe00b8751bb1d743d42827887500041b3d5, 0x3ef87e0007203af7b03ac82a84c1183a281a1d387d0000c31d17b03ac8386f01a61a741d3fc3fb0c183f81a1d387c00087887a87b0003f18436f30aa11887987a0007b03ac3e641e7393e48790003f16f384384b3ac8738768772340db800875, 0x133a43e51b77438810001180a73cb3ae1b87328810007ac3af83a72041f7ec87c0c31d13ac87d41b41a8803fc3f31a680f39d7d80c188000041f7ec83f87e3fb87f7328800003f343d1644334207b37504517cb14c44787f00041a41b12c1b6, 0x7ac7e41d187c8807c51a73e639d8810db0c13a580e41687c0003ad3ac0c37a98811b944d7451d544646888100039d3ad3ac7a93a78388818820a71b73d488100043c43d8491183a521041a41b1b68820003ac44d03204c3ea04e44105c471881, 0x86c0c37e41d187b87c3af7b03ac6fa41b8822fe88388441f3e67ec8851658868870003fb3fc83f8860001631a64408813ad2333fe88500041e3e87328840002fe41f3af0db8503a58830003af3a23a513180d88200072041f7ec7d00c383a3af, 0x71f45f45e3f10c50c43e545f0007ff23846088b0007d17c16fb81f7c27ae3a283b0a87003ad41d7b816088988a0000a90d83c68890000c37b03ac83c84e14d1a74568383ad0a743d3e813041a7257250001a613039d3a51188880008526f384b, 0x3af7ac3cf3a57ae3e188c88d1303ac7b03c605988e88f0007b03ac7b814d1a780073e8383ad84923388e00040d0bf7e57fe71e04988d0003af84a3e13cf3d46f940d0bf0497fe88c0003ac3f17eb7ff6ed88b7b345f4457ba7cb45245f0007b3, 0x3e93cb3d880b8677ec05c4027d089489500016505d8297b03b140d0d608d70a70c3b88938940001d11b57ac4237ab2fe04d4688930008526f384b7b03ac86c7ae88a7cf3a28908918920008523f16f37ec87287a0db89100045f3a288f890000, 0x4d0a92790ac3ce3cb7007ff8210313c971f8317ba8980000a93e26f340d84308d08e71a8958224074557160153d88677db89689700041f4002fe1d83e741d3b84021622103b23c91488960000a98437133e270a70c71a6f382245540741f, 0x6f340d84308e08d8010bf70a70c1d13b871a89782f89b1ba3cb89c0006f384b84308e08d71370a70c8011d13b86fb81f7c20a93e23df71a7ff6ed3c989821089b00089874389a0aa3cb8980008992367cc89a0007ab7ff2380328003b17b8899, 0x7130bf84b89f3af87c3a23b672088e3d43a582a89e0006f380184b0c31d185289187889f89f00045f87a89f0008016f370a70c8921d10a940d84389d3e271a08e08d8224073b88953cb1d689e0006f340d84308d89c3bb08e71a89b86a89d000, 0x3ac7de3a52103a30e31000a772582a2fe8a141d2bd2840d85144402a28a200043f7ec80089e6f38433ac84b89f8926fa2313af3b63a28823a541b1304162108a03a34060d87cb14c4504457ba7b34628a10006f384b88e3c68a00008016f389e, 0x3dc12c7cb14c4058a50006f32fe41f7ec7d084384b0c31d13af8858a08833e64407c58863fc82a1643a54621187d47db4338a40003fc3c40133df2101463a511814600085589f00b8a300086586b8876f384b0c386c7e41d187b3af88887c3e8, 0x8788a70004413c80c67eb8a60008656f386b84b0c33ac7de88786c7e41d187b87c8a28a311888381a4402108a51fa1e22a22bd2845748a20007fe6f31d504b40d8813ac6fa8000c383c8522fe21012d3a53c63e83fc1463fb1180aa8a43e93d5, 0x3e57b03ac3cf83b0a81197007ba8347b87e23c67ff88b8ac3ca7e20003fe43f12d04b3ad8ac00070f2318ab00070f8a98aa0003e57b03d43ca7b57e940b4688a90006f384b0c385288e83c3af8008918a77ff8a80003f16f38a640044187a1d8, 0x1d13ac3f17b083b6fb7d181f1187c27e288a6f87ec41e4408752368ad0007c16fb81f7c27b03ac3cf88a2fe8ad7e27ac7327003c67b888a0007d17ae3cf7ec8a60c27ff0a88003ad7b81608898ad00041f3a20c20c20007d17c16fb81f7c27ae, 0x8a08061d38531631a63a53fe8b07316f23ad0dc87f83e6f57500a66f602c6f74058a40002bd3fe3c93423430a90d94704713a17ba1640327ef7ac3a57ae3b68078b00003df8ae8af0006f340d8527fe2fe86c3e38ad8a48848ae0007fe7ce0c3, 0x84b3ac7de2fe8a488487c0138a08158538a40006f32fe41f7ec7d084384b0c37e41d13af7de3ac6fa8a40133d187c8838853e67c58863fc3fb14616412c4118a40006f32fe41f7ec84384b0c37de3ac6fa7b16ec6ef7e41d13af8a487c88e3d4, 0x7ba8b40008656f37a379286b7de3ac84b0c38a20133e58a83c68aa8534908ab86e7bc3a58a32fe8b22c98a42e78918788726173e63078b30006f384384b0c37fe1d18af8a48b187b8b20008523ac3e58a48918788a744088b8b10003af6f3843, 0x3fe7da05a4633aa00066566e3943556388b60007a37928656f382e86b7de8a28b33ac84b0133e58a83c60c38534908aa8ab86e8157bc3a58a32fe8b28a42e78918782788b43ad1558b58b30001a63542c816c54d8b500079915515500046d46f, 0x7c33b744c46341e7c533533c1b73eb26e4175d56e900079a27341700079a33c33c00080c7a97bf7b072d7ea81141372b3ac02f7217aa7da43f3fe04981e3aa0db41f3b700079b79946b3c108d3b73a60c53aa3a56e96ea4177c43b941b818210, 0x8b78b80006ea8573df8b700080c7bf8117a972d7b07ea4133ac02f7217ab3af3a23a574c41619a1a016a26e41723f5376ea00079916a16a00079979a1a01a000079919a19a0007a97bf80c72d7b07ea81141372b41b3ac02f7aa7ef04b0493fe, 0x6f38433af3a284b8923a56f98ba13087c8a08bb0003af3e841e1307326f92fe8ba0006f38012f82f33df70a6fb70c89281f1d10a940d84389d89c7c23e208e08d45574370026e6f841770140270282733533c5a88b900079a2f82f80006e9, 0x8003e68b48be3358bf0002b633c2f85e08be00079a2b62b60008526f384b8a487c3e58bd0006f380189e8b92c62f37130bf7de3ac84b89f6fa3af8bb3b63a28823a541b2101303a38a07250a73fc3ad41d19e1618895523e68b415033561c8bc, 0xc16fa88a7003e62b62812b17017028c133533c3036006000007d07037ec45c8c10006f32fe7138bf7de8437fe04b2f30c31d18b187b41f8837ec3e67d033b30361c8c00006f37137de84304b3ac8bd0c38913f13e47e48a71182f37ff2b5873, 0x36736b6a98c200035b79e6383576413457953627946ca77138f7a07a137e7a564d0017a33507a636169e6ba3677a88b38b666c6517a76e539a8b86f382e8bc86b2c984b8c06007a800070a70c6fb81f7c23df6f32fe40d8ae7d13ac7b0852, 0xa741d7ec0d88b43e630333561c8c70006f386b84b0c37e42c61d13e53d587b8c587c8832fe3e641f7ec33b7d061c3038c600070f8828c50006f382e86b84b79286c4903e58c40007623773886a28c300035735b6a96e20006e16e26e03996e1, 0x8918788b43e63358c88cb0003cf3af3a23c81307be7e57e47b08c904b8ca0007ec7d03cf2f33e57b03ac01388e3c61638533e62b13358c88c90002812c63035d88c80006f386b84b0c37e42f32c61d188787b3af87c8a48883e800b3a52103a3, 0xe8d000080c8117a97b072d85b85c3ac02f85a7e47ab7213af04b2c62f300b8cc7b48cd8ce19f16a52c8cf00070f26e8ce00070f23f8cd00070f85e8cc0006f382e86b7de3ac84b0c38c47e41d12f38c68c70138a83c68aa85386e2b13a58ca, 0x3af04972087d43f3a94267c53423122d22dc4145da31b31200034334247034200045745802d02d00070f7c38d200080c7a97b072d85b81185c85d7217ab8d041f3aa7208d10007ab3af7ac41f3c87202fe3a57ae3b66f971e7e42100bf3c381a, 0x7a980c7b072d85b81185c85d41b3b035b6383576413457950673ac02f7ab7213af36279469e7aa07a85a6e26b38d27bb72c02d45473a73428b23229780931200e46344081a7f31651fa3eb3f94b98cd14b1de4d758122231200041b7b03ac02f, 0x63879464a7a53946518c26b66b33508d40003806e18cb36536367c7a53793946e565139a8d30007a06808c33668cb00035b63836279469e3806b33576413456ca66c64b3946518c238c36b6e16e56e28c339a34c67c8cb8cf3b73123120008d1, 0x80872a1b56f87c281f6fb72c7348097308557b06f30856f08007cb84b7ff45883814814a3c63fb3fc87b87c17a19b12c4193d57ba7488a47e143141d3a30d845e7b342826f8d58d600024d06c4a08d500079c0850850007c172a72a000641345, 0x24d8d98da00008519b4a026f8d90008d76f384b0c37b16ec6ef7bc7e408506c8557b03ac0133e58a88493c63d40ee10e8538066f23a583e8a38a475417a19b4778d800080c8436f371a71385440a70a70c80b3be3b889786a89a8d70003ac231, 0x8dc7cb4017ba45e7b342824d8d98d80008553a57b03db8db10e4778dc00021080e2fe04e3a23af3db1310ee3d58db00041d7ec4314247ba7b34624240008558876f384b87b3af88806c3ac2fe88341f3e67ec16587f3fc3fb17a1644627b3426, 0x7a972181172d7ea3af7e441385e04b3eb4213fd16542d0007c57b874d42d7bb3fd74e74073c73f7b23fd0008d78557b06f306c08584b0c37e47bc8d888787b87c3af8883e88da8a100b88285e7ff3a53d52103a30a772541d3fb0d817a19b424, 0x7400007cc3cf3e53c63cd3a140b7403b605d04e41f7400003cf01374074323627841d3434004411d87400002791bc41d3e73431484008003f67400003cf3ac7b03e50590ab88e8193c63ad1a673f00070f8d689242d73c0008d78557b03ac8d8, 0x3cd0301d53b64603f68d80001ea2074827b20007407c53cf0137563e53a13ea3f10ab88b7eb7ec0dc4332792787437560000a90d67567cf7d108d7ae0c60dd0ac4414607560007c53cf7cc7400a90d67567cf7d108d7ae0c60dd41f4410ac460, 0x4200dc2787fd2fe04b3ad4412bd2363ca44012d1603fe7fd0008007cb2370313f17f52782360aa43a7cc44f3ca2317c31d33b104b3c93ad0a91603c68d80003cf4007ff8004068717cc3cd8d81d539e44814b71f3af4603f63f60008003cf7cc, 0x3e63e58917eb0ab75473f7567ff43e40343e00040f4037ba7cb4524030003e50ee06c08510e7b23f67ba4207b33f517a19b47743e0004007ff80046d3cf3e53f67cb03143e44e7be3a57b37ca3c86ed3c63a10ab8d87f52367fd4593f60000ab, 0x3df85584b86c3e50ee7cf88a8922fe8ae06c7ae3ac08510e43e7fd3af3c88da7ec8348b042641102c7b24058dc0000133e50a68da0006f38922fe85284b7b03ac3af3c84597af7fd0007ff4413e61657ec87f8382351a64333fc164459000, 0x3e28df8e00006e10853df10e69506c0ee4938df00079b49349300078578678500079a78678600079a78578500038f3886808de00070f8557b03ac6f384b0c38d673c42d8af7fc3df6fb86c81f3e58a83c67c28538a986e7011d37028dc8c18dd, 0x3576e26a836b3726516a800035b6383627946b369e3576413457956ca7713128658b38d38d43678dd3637878de7858e08e13120007987967917977817847828e100079a78278200079a7977970007927937960007967937930000a980c843713, 0x39434e64b3120006e26bc3758e30006e18d38c33636e57a57a73946518e20007716a88de3508b363a37e8d300076265337738863a8b30008c37a16806a800035b6383627943576ca6b33126cf6a83676e13776e56803637a57a7394651312000, 0x66e66d3458e60007a16bd6ae6e834e35c64368038337d6518e50007718e38e40007637668e30006ca6cd3578e20003873867a67a80003763756bd79e00035735b6ca79e6386413623457957a86e86673123508e28d43636808e338e3676516bd, 0x8ea0007a83826386a06a263a3538e90006a135e3628e56ab6ba7a86c463876869734a8e46646ce8e76ae8e88e500064563e34c8e80003823806e88e70006a136235e79e6a07a88e28e47686353456426978e53508e66676bb7a08e500035034e, 0x3128ea8e535e3626d36387a88e28e47688eb3676e18ee6c537e8ec8ee0007a88e238f3886e88ec8ed7a637b3836518ee0006e66e53678ed00035c3776808ec00076869d8eb00069734a66479563964235e7a86d36c47688e46ce3806e838f8e9, 0x70f86a8fb00070f7028fa00070f7018f900070f6f88f800070f7008f700070f80b8f600070f26a8f500070f0a58f400070f8d78f300077f6827918f20000017a33888ed8f100065167e34a8f000066a66866935466900077138f37e6c98ef000, 0x8dd0858f386b40d8f48f58cd85408d70a6fb70c8f681f7c28f78f88f94028fa25289582771632e3035c22520008f38f470a70c6fb81f7c286b8546f340d08d8f63b80a93e23df71a6d78fb89d2527ff89a2f24e33c92722101d35bc898252000, 0x41b7a902f72100b3f743f3a581285605a1d68174144704263143362d22f45db8ff00070f8fd8fe0005c28fc8fd0001a68fc7ab7213af8fc0008007cb1484588fc0007ab7218114133af3fc1a75c200070f42d5bc0006d76387a88e27716f306c, 0x8fd1d62324269022d22f45f19030009013b741b7a902f72100b3f743f3a581285605a1d681741447042633a3102d22f45db9020007a902f72173904b8d041400b3f743f34233a3a58561473104262d22f45db9010007a902f43f8ff7da900000, 0x5bf5fb2215bf00044e23242f44e00090073c90300086b7b073c7a990373c00070f86b3ac02f8a17aa7218598573a242d8122313db02d90390300090328b90300070f7cb2b272180c8118593af3a23b63ac88242d3a581241341b2318563b03a9, 0x7718e539139b6d78f037b8f18f28b33888de6e52527a97aa7ab72180c81172d85a8d13ac7b085b5bc02f8ab08385c8f58cd02d4544d93b085d28b2b22328fe01b41b9039017ef04985f3b746b46a3aa4638844401b72d22f431505044e5db31e, 0x8e08599049050008e06f384b8558df86c3e59040003128ea6387a88e264234564835e8ef6e866935a5bf3835fb64f8f039939a6e58f176f6826cb5bf0006536803448f100075e64f5fb0003128ea63835a7a88e264234564835e8ef6e863f669, 0x90723241b9037ef04b0498283aa88490800070f9069070003ac23180872a7b03ad3e702f08e04b8003b77aa7ef04942c4637c53f99069060003ac7b002f23108e8007217b48113af1160f017c1a44fc90600079b44c7d93bc42c27942c00070f, 0x37990b00039b79f6e890a00076876976b9090003128ea6387a88e269e64234564835e8ef6e85bf6d06c735c39168064f37737d38a0016e177f8f08f27918e09053ac7b08558dd5bc8ab7a97aa72181172d72c02d85b73028b2b285c8fe3b085d, 0x76d8ea7953457a86419098e46d490a5fb64f76f90c6cb8e18e09056823ac7b08558dd5bc3618ab7a97aa72181172d6d772c02d85b38f36373028b2b285c6e88fe3b085d90723241b9037ef04b0498283aa88490d0006ca90b35790c0006ce6cd, 0x69590e35e90f00069869935890e00031236279463676d8ea7953457a86419098e46ce6d48e53677a378778590d8f090e38079f6e890d0003627946d45fb64f76f90c39a6cb8e16823616d738f36368090e0003128e53677877857a3362794636, 0x77067c35835991367d65a76175975a76075c75f91400069b69a34591300037a6a238b38876d6cc6d176976b9120006ce3863667926a66a590f91037636c6d76396c966f8f091135835939437469390f0006386a03529110006ce6cd90e910000, 0x80d72e2357b945402d3fe34028b2b72323424263109162d25dc80d0006e76e82f99160006589153547610006693456ca63e35776000035835969369300067c64f35835991367d76176075f76f65a91535475f00066d65a3559150003523736e8, 0x6ff41e6fe1636fb41f7293aa1d21b90007ab7a980d72046b3aa1d780d0007ab3af7ac7aa7a980d04946b46a3e03e170e82a21016580e4210a581a00e80d0007ab3af7ac7aa7a96e76e83a23b66f97ae82a21071e1651a780e4214433e73b03f7, 0x7ac7aa7a980d7be3a57c43a23a80497c346b46a7bb7113e073a7b03c37e402f7ef3a03fe3d00dc01641430a1653353eb1b91d23a800026e23f5c51d200079b7993a18187ce3c07ee3fe3eb3f93c108d46b46a2791b93af3bc70e3cd2317001b7, 0x7a97ae85604b7b03b30a90e110d19a16a1a74f10e10003a63a01313c00008d07ab3af7a91641313b904b3b66f97b92103bc0007e63b98937c83b13b90007ab3af7a93a841f7203aa46b1d73a54000c20c53a046674b3dc45a2bc3a80007ab3af, 0x7dc0e10007a904b7b00a919a16a1a77c84f13ab10d3c10007ab3af7ac7aa7a93bc0e10497203a23b66f982a7ae19a16a41671e23f26e7e42f32c652c0e10007ab3af3c07a90e13a20e604b7b03b30a919a16a1321a73ab4f110d0e10007ab3af, 0x7ab3f17a97be3a80ac0c67e57bd0ab7d53bf04b3a80007ab7be3f17a93ac7b002f73904b43f7da4714707cd0aa43527924523874f7bd7b17e46eb2f32c626e5ae3a80007ab7a93456967ac3af3a80e17be3a53a22fe04b7b00e73c13b10a5893, 0x66d6e76e843f7da05a7ee4714704213107cd33d2792452381180aa0c43e744181a1610dc3097f23a07bd3dc5c97be74a72e2773f545642828b2b79162d25dc3c10007ab3f17a93a87e33ac7b002f73904b43f7f27da3c94714701187cd3a8000, 0x497440ab3a67bd1bb74e4007b87f61fb0003eb4217c574d7ed46b46a42a3e070e74e1ba7b840044a2363c10007c07ab7aa7a93ac7b03c102f0497ef46b46a3c33fe3e01fb7f27b145a6eb7b51fb00079b4d345a0007a97b03ac02f7ab3f1345, 0x1bb04d7fb4687d34de1ba3b541b1bc7453c10008997cc2360304de3c10004007be3a58027ac41f3c80c47c47ce46a46b44a3cd3e07f43da3a800079c08908900034566d6967603867a97aa7ab07a0e13f13a81fb0a90ac3eb4210dd7c574d3c1, 0x4158051b63da0003df3e23d83ce7c33cd0003a844d0ac2383cb3a80003cf0a94433a83df70a6fb70c3e27d181f7c28320ac0aa7433a80007cc0a90d673a7d07bb7ec40c4003a872e7ff0312363dc43d2770ab3c13a80002443f10683c13cb441, 0x2340c440c4412bc0003ac4430dd40c0003a83da4437cc0a90682453eb7c57ed7d016239d08e08d3b83be1ba2bc0000a92792451bc82b7d108e08d3b81ba2104de3c92772bc8177ec05c8352450000a944d2790ac2381bc3cd7b10a56eb43743a, 0x8200a908e3b13be19a16a27889a3cb0154000e70aa7ec7cf39e41d10d1d34f13c914810d0002bc40d0a93a83f106808e08d8681ba2103be3c92457ff01524500040d0a90ac0c63d34417ff73d3c908e08d2102113b83a80003cf3a83da2bc3f1, 0x1d13b87cf6fb81f7c20a93e23df7b304d8981ba2104253c90a67ff4417ec05c8352bc0000a92bc40d24573510d3a43b57e53df3e23b408e3b87c83b12791b53ce24500040d0a910d3f17be7e57cf3e22343a810d00040074f0dd0db4713a8000, 0x2457ce40d7fe0bf70a6fb70c3e281f7c23a808d7353f173b0ab05981943a7337002450007ce7fe0bf7cf3a83b43a80007ce7fe0bf7cf70a70c1d140d06808e3b82bc3a81ba89a0aa3cb3a80004292442774de3a80007ce40d08e7fe0bf70a70c, 0x3da0000c37b03ac34566d1187df1150a83a83e53d43ad3d37d980085314a3c63d30007df1183e50ee3ac06c7431ba1197ff28646080051b83c6f21437556f447817a3d300079979a1431430004003cb0d90dc1191190000e70e63e53a80000a9, 0x51b3af4602382ba0001183e53cf0a81197eb1ba7ec3d44324250007ff1481193ca1ba40c0003ac7b004c3f17ce7fe0590c383b1d18ad7b16ec6ef3d381a39d8743da83c6f275583e83f12d3e83c60aa3da0003ac8007ff14a73e1483e83c60aa, 0x7b004c3f106c34566d0c383b3e41187df1150a83cf3a83e53ad0ee86d7d983c2818157543c640c4254602ba3ca51b12d1ba8ac1430d94061604784521217ba42a40f12100020b08948342a0002bd2383fe3c93b10d90323f10d90002bd2ba14c, 0x2814253cf3e539e73904b0ab3e643f8191603e742500002f8002b108e3f10aa7f53bb2442773da7c34de7cb04b0354455e87b32f34684250001180ab3dc3da0007b03ac08904c3f13da12105902f0493cf43f2340c47ec4411210000893da3ac, 0x3281943a4327c32314413ea05c43643600004d7fb4284320003ac8007b80c33d31180aa81a7d139d3ae72e7bc12d75443d87e3d30008000c33e57cf3a439e0ab7b172e7e47bc81943a6ec3ad6ef12d3d33c93d30002457b03ac08e02f3f1800, 0x8353c10007ff3f10157b03ac0133cf3e539e4277431488383d30007b03ac8003d33f10680324362442773c14de3cf4272440003f104e0324273cb3a41ba4270003f10682442773c14de7ec05c45a3c10008350aa3cb1ba1bb41b41121145a000, 0x3fc17a16483f4a14627db7b343342624d3d300081373941a39d1a63fb3fc3f43c10006f01d22450000c42fe7ce24400008934566d6962451214252441210002447ff3c18773cf3e57eb0ab7ec0dc8352440007ff3f13d33c18194324417ec05c, 0x3c187f3fc1b61a643c84f2450000891184047ec0db7d03e67c53353030dd3ac7b081a05d7ac3af3a224424587f3eb7393c139d12d1d33fc3d31642744624267b33f40003e605d3af7ec7d07c506c7ce41e4408137390c37d139d7e41a61a33fb, 0x3d51314250003a539f7ae3e17ac7ec7d02450bf40d0d67e440271c71e71d8632450007ec3a539f7ae3e17ac3ac2453e68507d841d7b36f045d4167ba1314142450007b03ac7ec7d030a1653357392450c37e42f32c661b2fe82a41b41a823131, 0x41f7202fe2cb6f971e2101307e43e80bf3ac7b081a0a741d3e70d81a31a73e64253fb3fc73917a16f1315550bd2fc4784627d74280947ba12b27442712b0004a14e51a34270004312784374004417261ba12b41b7b612b00079a0bd0bd0003c7, 0x4d7d304e4687b03b82f30a90bf2103c93df70a6fb3e270c3d881f4392457c24027017027033353037c93b123f26e5a02450004417ab04d0154007c16fb6fc7c23df7b843b3b18256f843924500034569666d3f408906c3a57ae39f7ac3e1245, 0x8943e605b1633ae23341d82d4024148508237b83d84440bf12b0007ec0683fe43f1d520d2101d441b3e61e405d4c17b008d40d1d400005b2113b808e1d43e916312e3ae3ad39d0a71d400005c7ec04d1d44611d40003dd41f4000152fe2cb1d8, 0xa90d670a70c7d108d3b82111e520658b0480008213cb05c7ec0687ce3e642146444305b16382d7b33ae41446582320f1e47b84c18083d821082872a7b141d6eb0c104881a04800034569666d3f408912b2457ec05c7167d03e98213cb0151d4, 0x1a61a712e3fc80e1e40003ac7b084c44d7ce0c383841280023514a3ba7c41e43af7201a612e3fc80e1e40007ce0483dd41f8174567cb4321d47ba41b41a4311b61e40004014421d71d40007ec05c7168217d03e93cb04830a16505d3358297b0, 0x1e57c47454c172242220f7230a93d23df3c94391e500041a71841a00079972441a0001e47117c320d7c40da7106fb7e720d0004437ce1e412f42b8247d072f7ae0483dd08e8173b820d0007ce3ac7b044d84c8370c38381e404c7ac3af7207c4, 0x7281130bf3e512b0003cf2457ec82105c7167d03cb3e98943e605b16339e05b00012108934566d6963f412b7ce1e40a912f42b20d7ac0680483dd08e01541f3cb8172fd04d3b53b84686eb2111e57457b13c94433cd2350480003b571741a211, 0x70a70c7dc7e90180003cf7f73c87ec3af01306c3ac7b03e50591170ee0dc88e8c93c64651a68537b302c8813ad8154204423fe8b04110183ca86e40542a1ea0180003cf0897277ac06805b3a812b08d7d340d41f3e94238c912b0000137cf48e, 0x180003457603826936e76e866d1fb1210483cf12b1e405b3a57ae3af3e184a88c13088d3ac7b03c605988e04800034566d12b3cf0130893a80187cf3a439e8ca06848e1133e50c641f7320dd3e61e40003cf7f73a22fe01840d04904b7fe0bf, 0x133e50ee06c40f3f61ea42a12100008906c17a1a147810500040074f7ec83505b0003cf0133946e76e87ac3af88f0183a23c82fe7ec70d3ac7b03e50591170e60ee0dc88e3c61a619816e1638538384f54ef2b187f1431057d451e51644227c, 0x6f71a62fe04b8814268b002c40512b0003c80ab0d90003cf01808d40d3ac7b004c0180003cf0133946e76e80183f17533ac7b03e573f05983b1170ab0ee0c38193ad86d83c2313c675486f05b88b3ca12d0d91051217ba4207b30c53f5018000, 0x12b0a940d0bf4657467477fe7b37427494680a50d62fe04b1d33be3e63c97327ff26d2431ba44110d3083325c30180007b13cf0133ac7b03e51130ee8537b882681586e87084c7be2317e46ec6ef6f283e6f51056f63f37550d90a63af3a20dc]
private def sub_c_0_2 : List Nat := [0x3af04a1e50003be3b17db7c83b81e400010d3bb0aa3f189a8693cb1ba10d0000a906c86a7ff2343c989a8998210313be3dc0a53df70a6fb70c1130ee81f1b57c23b84092108984427ba40f42a1ea10d0003456963946e76e83cf0187cf3a439e, 0x30800010d45570a70c6fb81f7c27008678038227cc0a93e23df0ee1131e48933b87db3ae1fb20d8423c91483f710520f8174004291300a63ee3080007ec05c46120f00004d41f7327d405c43420d00040d2fe1e541f13014b7fa3cb1fb0003e9, 0x3b47ae1d100b10d00040d0a910d4553080bf7e50a57477fe80171c3b53b17491d32fe1e571d7c90d63c941f1323e67ff3cb0db10d00010d4550a970a6fb70c3e281f7c27008677cc8038223088967ec05c7167fa7d03e93cb7ca8943b1402893, 0x4287b38447ba1d47cb14c3db8db11347812f0003ad08906c24d27442712f00010d40a10d0000a910d7ce12f71582c3df70a6fb70c3b43e281f08e7c282f8302794497c46f83b88322101d63c97ff44183310d00040d10d08e04b8010bf70a70c, 0x3456967ac3af83a05986c87c12f81a39d1a61a31a712e3fc84c16f0e53f44043a20db4f52fe0a23d313200079a0a20a20000c310d83a86c7e41d187c3af7b008906c1183a57254258ba0a73ad1a61a312e3fc3fb80e83f17a2fe41d88942412f, 0x4002fe0c41d82101b83e78753b58740c40007b03ac39744d27923840e06808e0154128383ba80026e1483ae26d2434d84db07d1e500079c07d07d00010d7b03ac04c1323f12341188767ce0c43e444102f0497ec43f13200010d7b03ac04c089, 0x73902f04b3e643f6f90d821081a1b80003af10d12f39d81a12e1e50003af7ac10d7b03ac0893456960e53f41184043a27ec0db2fe04b7d03e686c39d7c587c1a61a33d33fc0a216f4f51b80007b03ac1e584d3f12341180aa81a3bb8790db441, 0x72c23514a1487e47343ba3fc3fb7e980912c41941b3d530833274f01800005d4411d604e7ce33200041b81741405c30800013210d7b03ac1b803204e0153ea3e941f3e67ec05c1630db3ae84c82d85041d43f2331b800010d7b03ac1b83a51e5, 0x10b3a27ef04b7c33aa44c41f0dc4147c53fc1a619816e4ee1320007a97b03ac02f7ab7ac7ad3f11180aa0ab3da81a4383a62377f22321b64050c40003456963946e76e801810d3ac7b01320c41b87ce83744d83a0c3412838032015800456839, 0x7e641b13204972087d43f3a93a241f83c16514d7d47ae3a534233f7bb4141b83d12051e373a30981a58f5891001f70cf0534850e100079c0530530007ab3cb3f12102117f16f91b800041372b7ab7c03af3a07a97b03ac02f39700e81a81e0e5, 0x490e17fa41f7fb0c50e10007ab7f93af0a97bf7aa7a93a07bd7f83c014c7be02d3dc7e57c37f444a0e10007ab7a93ac7b002f0c40e17ea7be7417f23f181a1180c40007a97b03ac02f7aa07a7ab3456963946e73884133a03b07c00e13af72b, 0x46b1d71d70007bf7ab7aa7a93940c47e87f93af0e17ae3a50a53086f94162103bc13180e4533aa0c40007aa7a904930846b4690bf3080007bf0a57a930841f80d04b7e53b93bf41580f3080007aa7a90492fe1d73aa3080007f97ab7aa7a93a2, 0x7e87ab7e33ab3087e57be3080000137bf7ab3323a23b58100a97e87110ac7c34217440ab7f63a67d63320007a97e33ac7b002f73943f7da4714707cd3b50007ab3f13a539f3c01d73bc3b08563a97207d43320007ab3a53f17a980d41f7203aa, 0x72040628b2b72324269162d25dc0480006ce38890f6a26d73866b66399118f03946cb6ca91275f3826936e76e836e91434a6757603457610480187a97aa0c40133320493087b03e504b46b46a0c00180007aa7a90497bf3087116fd7c3308000, 0x7bf7ab3320487e87f90e13af7ae3a51d77e571e0c40007bf7ab7a93ac7b002f43f7da05a0483b67ea3f10aa7be4351bc0480007b07a93ac02f43f05a7da4716e86e747033d3107bf7ab4133a03b07c072b0d73af3a23a93a58128567f23db, 0x130dc0db10b41441e4407c51b73eb3fc44e26e1a619820007d0240533324dd4b91a83b90007a97b03ac02f7aa01a3320665fd3320007c57b014e0c74ef05033200079914e14e0003b03a04d24b41e80e117118950554009420000079a2000e1, 0x1d226e23f1a61980672004dd07d07d00063934565a7aa7a907a7bf7ab3886d78f03946e76e83973860493083ac7b002f7ef04b3fe1d746b46a7c37f23e002d45444c7be28b2b77c472c3c370e7343a03b07c072b1fa8091170c50c08163af41f, 0x7aa7a907a7bf7ab3886d76398f03946e76e834565a0c40493083b93ac7b066d02f7ef04b3fe1d746b46a7c37f23e002d45444c7be28b2b77c472c3c370e7343a07c072b1fa8091170c50c08163af41f0130dc0db41441e7c53353031b73eb3fc, 0x1bc2117c37b845b3fe3b57390c40c00007da7ef4357b43a20aa0c40007a97b03ac02f7aa07507a7bf7ab3860c08104137c03a23a57f281a1000f84970c00007a97b03ac02f7aa07507a7ab3860497ef04b7f13fe46b46a70e1fa1f34cd0c0000, 0x1fb86a7ff89a0313c94e64090171d32774290c40002fe40d04b0a93867e50bf71c4087fe71d1d52dd8673c97cc7ff2a22985f50c40007a97bf07d6730c07e83de71204b3ab7e540807d0007bf7ab7a93ac7b002f0c07ea0da71c7be7416fb71d, 0x7c27007017027037ca1d12f38673b140226e33574010d6956761bc1d700030f24c2d15a31bc00040d0a90896bc39404b2fe2e80c43df70a6fb70c3e281f7c27007018677027cc80b4028c17ca7403b110d80340a69567567606f3b83b236124c, 0xd63c941871d7143e67ff8677197328177cc1ba2787ec1487be05c83502c1b671b3ec3ab0000a940d0c47277c63e244930808d08e3bb4552780c40007ae7ac0ab81930800040d0c48010bf1d708e7ae3a27533b47cf0c40000bf70a70c6fb81f, 0x3ac84583873116080072c39e3ae7ff14a7340d88404003fb80981a39f00f00f00079900f00f0000a983640d0c467310d80a3ab7277c63e27cf44908d3080c400083640d0a91d74657477fe8012fe0497cf3a439e0a57e57491d33be71c415408, 0x3b50006956762d128a5f03b400084b0c37e41d13ac3867ff2a38754003f139f84a87c1e56f94406732102983a31000f85263ab0000c37e42f31d16fa83873126e7bb80073a7ff3bd33540073e1483ae8403f11e56956761bc3080007ec0c37b0, 0x6f900f0002101303a33b43b400039e3ae0a73b40003a28773ab0007b03ac0133e53a439e84985386e2783a53a230800084b0c37e42f31d17b03ac6bc7ec00f3e63083ab8002b13b43b53a439e12b00f00084b3b53a21e53a53b50003f1234875, 0x7b03ac3f139f30841f87c8508ba3e67c582a41b3c113184f3fc1a63080007b03ac0133cf3e57cf3a439e8537b17e486e2101307b86eb7e904e80e3083080003e93af04e7ab3fa04d30800084b7b03ac6fa00f41d43f6f03083ab3f13a539f3b4, 0x3ac0133e539e12b8536956762b181528a2d13083e67320ab27805b8ac7ff05b00033530f5db30800084b0c37e41d17b03ac3081bb2103a37df1183e539e86e8531bb0003d441b11881a39d12e3af8770aa1bb8007f51bb0002fe84b0c37e41d1, 0x8861a63af0aa87905b0007d01bb3a52fe84b0c37e42f31d17b03ac6fa08905b11881a39d1d312d3ae0aa1b73af4041a70db3fc1463e61644334627b37d44263d50142747363d373469567672c2d12b128a3080140003a57d084b0c37e42f37b0, 0x18e6734401862dd56301400084b3ac6bc38600f2fe2e80147ec44141f7ff2382344608493a439e27812b3ad6731601a618e1864405632dd00f0002fe84b0c37e41d17d01bb3a50143d405b0db44141f23401400084b0c31d13d411839d3e67c5, 0x41f87c3fd3a58ba4404252101e51303a36956736756763fb3fc1000f80a72d136117d1a142455e2fc7d742800c3db7cb4482a32985260aa0007ec84b0c37e41d13ac3862fe2e844141f7ff2388763f14608008493d473f7b82783c63ad12b160, 0x3a26f93a50140003943826e86e76bc6930147ec84b3ac0aa2fc3e53ab3f17eb0ab7ff8198003ad7b81603c60aa0003a288f3ab0008760d83a281a3a52102fc0003943826e86e76bc6930147ec84b0c37e41d17b03ac6fa3863e68908763af3a2, 0x7d084b0c37e42f31d17b03ac0133e53d48723af88e3c612b7328536956763e62b12d128a3082fc0007b03ac6fa41d6f00aa3ab8492780aa00084b8763a287c3a58ba6f91b70a73a30aa00084b0c37e41d13943826936bc6e76e80140aa3d4876, 0x46287f7d43b90003ac2b12fe41f3af2f384b0c31d11e58506956763e62d128a3081e50002fe41f3af84b0c31d18833e616544041e7b03ac0893867ff2a32333ad1a63fc88616482a4624333a57b311842681a2741fa3d36731f32985813b5000, 0x3826e86e76930c484b0c37e41d16bc00f0147d00aa2fe2fc8763af87c41f8833e61653b58001e53b93a53c71181643dc4627cb14c7b344700f0002fe41f3af7d084b7b03ac6fa7317b81e53a51180db3b981a39d05b1461a63b900041f0db0dc, 0x3e53a13ea3f10ab0dc4332792787432fc0003f10a825a0003df3863af41f1a67ec8348b03ad02c41126540501467306c0ee1ea42a1e50002783752dd25a5ba0140003943826e86e76930c47b03ac00f04c8510133e53a439e82685300f000394, 0xd61211057ba3f54207b339e0002f32b16956762d128a3082fc00086c3c680688a3e67cf3e57ae7d13ac3864657fe7b31d31e50ab25a73f0d64203ad7ba18e1216731862dd5630dd0007407c53cf7ec2fc0a90d60dd7cf7d13f108d0d6000013, 0x1157cf88a3e639e8013ab8907030d600f0007b03ac6fa84b0c36fb81f7c27006f87b87c786c3e58153c68a980688a3e67cf7ae7017023df6bc2fe2e88c10dd2fc0ee39e3af41f1a67ec83487f8813ad3fe7d47504621e539e0003e50ab73f755, 0x6bc69301863d07d0c43ac7b000f7ce3cf44d41004c08e0320154120c383880083945614a14823572c3fc3fb3ba7341b580941912c05c41b81700f0003943826e86e76930c47b03ac6fa84b0c300f7d16fb81f7c27007016f87b87027c77ae86c, 0x180006f385240d08e3823806e86e71d704c00032571a6f385240d08d38c38667c64f35835991367d69a66969639406c66210d6dc0884e323a5c030330566d0180006ce38638890f6b66399116d76ca9126a26cb8f039491475f3826e86e736e, 0x3ce4551e427901800001571370a70c6fb81f7c28520a93e23df71a6f340d08d08e38691180b70070186a8677024074023cb8272107ca3c93b23b11481fb13026e8013e73e92667db71604d1d641e4290a64317ba46101838238004c6e86e736e, 0x6e177f3a13a46e36e490b3b500008520747f3a40006e139e10e90b6e43a10006e06e310e39e0000e21e10650c40c40000791f90ff47d0c400079c07907900079c06506500043c42f27907d0008520a97133e270a70c3df6f340d08d08e015018, 0x3583599133de0006cd90b37a6e53da0006e86e73cd3d200020b0891134803cd0006cd6ce77a36d7703c06a267c90b37a6e53c100035891335d3596a23c00003bc38f3bf00035d3886803bc0006cc6c17683b910920347e3ba00079c0813b9000, 0x3806dc75e3ea00067f3456ce6cd38690b6dc3806e836d39c3823d28f06ae6a236a34d9116766753633de0006bd6bc34d3d20001e10650e277a77b77d3b53bf6ce6cd3863c13d23803de6a263a36634c6e563d90b35564f3c10006cd6ce3da67c, 0x3b53ba7628e37a03bf7683c16c93773566803b50003b910920347e3c10001e10650e20c477a77b77d3b56cb6ce6cd3ba3c17593ea3cd10e3de6e66dd3669123803c067c3ba0006cd6ce1e10650e277a77b77d3b56cb75975a3a43cd75c3de6dd, 0x3b56953456996980c40e20651e17628e37687693c176b3ba35f3de6d738f6803883a43f43f40006e168410e3f40000651e10016e177f3a43ea77b77d3a40006956843453ea00036035f6d73de0006c676d3ba0000c40e20651e177a77b77d, 0xc432566940e6bc04c7a267c64f35869667d3946621d76dc36b0521c41dd62c5863020180007ba40f3863f45980520520000741f23f467c3823808e76e736e40e00035835969a06c1ea4c73f40000c43b53f46ce6cd3fd0c400069590e3453fd, 0x7133df70a70c3e20183b87c880b3b13ce45527901800071370a70c6fb81f7c28520a93e23df71a6f340d08d08e38691138c0187ff8210318228003c989989a2101fa3bb3be89880b7018206ed4424294024097027fe2fe2e87ba0a670340f07d, 0x7ae3c883488a7cf3ab2fe3df3af3ac88e7de6fa0c36fb81f7c26f87ec87f7d44623c61a68813fe7008153ad75004c2e83823808e76e769336e1136bc1e50520007ec3cf3ac7b03e50590dc88e3c68293d43ca40b04c0006f38520a940d08e08d, 0x3af6f384384b0c37de3ac6fa3863df6fb86c7ae3e381f7cf88a3ab88e3c87c22fe2e804c3c67ec8347006f81a687f8158813ad7d43fe8b04112657504622a302c4050c405264f6960595aa5e32140520002c92c866d0590006f384384b86c3e3, 0x313f17ae3a539f41f7bc14c2fe4162140000a741d0d84403e61006f32f338600c4287b345e7ba46f1d43357cb14c4564452b12a38be1d76691e58c864f6638e736e1132fc1050ee00c0006696968c866d0e32835141e500034d3452fc1d7000, 0x8d96590e328351400c0000891a12744a13ab0006f384384b3823808e767d6936e736e0893612743a706c12f24d4e712f0006756733763756bc3a70003a30a93ac0c37e47e93a784c7a92bd0328003fe39f72e7c37ec1302143fc40612c214000, 0x44712f0006f384384b0c37e41d13af7de3ac6fa3869118a43a23a56f91302108a03a387c1007258ba3fc3fb82a0a713141d0d844042400c3d12143db7cb4194067ba2a345e7b342812f67c64f35835967d69a91339406c17a24d6966623ab6dc, 0x1fa2b18be12f1d73dc6698c866366d13164f6961e23b112f0007ff2a32835743b10006f32fe41f3af84384b41e7ec8853e61653fc1640c31d18864407db4334627b34267d03ac7de3808e767d36e0892743612fc3d306c24d4e71310007cb14c, 0x84384b0c37de3ac6fa38691138c0527e41d100c3e53d588212f88300c0006f37de8433ac6fa84b0c37e41d138691138c00c3d58822fe41f7ec7d03e587c2f33af3e644041e16533b8858863fc3fb42512c1643a53d17364621187347b381a72c, 0x8c866366d8b564f8e736e1132fc1050ee13100018e01386d6f32e82fe3e684b0c33ac3867b17e46ec2f36ef6f283e12c3f67ba46f3351d78be6698c866366d8b564f8e736e12b2fc12f0003fc3f32382793f043a23180073e1480520006f3018, 0x2fe2e886d16244086f3c60521d318e40312f6fb81f7c27017028c11317b34207ba3f60c46691d76968b505966d6173030520003e501364f6583823808e775967d69336e1133611213a71d700033518e1a66f32e82fe3864653f52f31d78be669, 0x7ec86f3ad3e642045c40c18e3257ba4033f60c46691d76968b505966d61730300c0000c37e44684697d10c10a93c612f00001800c3f16f384384b0c37de3ac6fa38691138c6cb8783e687a0133e58723d40ab7ec3258198a645f3ad7ff2b588b, 0x6960660e348a13100066966d16a23f5390c000034d3453fd3d23c06730180520000c037501800038691138c6cb6f30187de8433ac84b6fa0c300c3f10527c81d17b51b57fe8017e412f3e42fe2e81d53df86c3e37e285340b25a74388a0ab, 0x7b072d7ea41372b41b3ac02f7ab7213af7aa07a3866cb7f17f31303a21003fc7ae19a1a74163e726e0a70c013164f6588e70487593ce36e0186bc0480001621d767c6858e775936e3ce00035835969a1d7000676673359162000382380048048, 0x3866399116d719811881a72d7ea41372b41b12d3b002d44e3a081645446b46a3e01fa3d03aa10b66907a39764f6583823808e775967d6506939162b736e3611323a728b2d25f31172000240533324b90c01a853811a00079911a0c00007a97bf, 0x7b072d7ea41372b41b7aa7213a204904b3ac02f7c37ef44c7c53f912d3eb1fa1b766907a38611a69686066d65023f0673804d726254a5d515c11a00079979a15c15c0007ab7213af7aa7a93a53a20497b004b3ac02f7bf7c37ef44c7c53f914b, 0x8163eb3f926e19811a20064f6588e775918936e4b46bc7a203f17e5644ff0b711a00079917e17e00079c03f03f0006697217bf7ab7aa7a969686066d65965023f0677591893944d74b426207f4df20000079c07f07f0007ab3a511881a7a97bf, 0x7b081172d05211a02f7ea0487da4133a543f72b0db0498838143aa00c0007ab7213af7a97aa07a7bf3863886b66399116d76a26cb3ac7b002f72d7ea4133a072b41b0520483a53a211810b04b0497ef81a46346b46a7c344041e44c1fa3357c5, 0x81141372b41b7aa0497ef44041e00e4637db30f3357c53eb26e24c5cc04800035835969b00f0006ca38890f9126a26ce6cb00c35e1d767c6858e775939000c0006ca38890f9126a26ce3866d76b663991100f38c00c7a97aa7ab7bf72180c3ac, 0x11a2f32d155b05200079917911a00080c7bf8117a97b072d7ea4133b03ac02f7ab7213af7aa6e77c302d4542322b73b704843f3a905a7ee47147072033d4269162c72823045d90520003b780c3ac7bf7c37bb72d7007c281f6fb73a7a97b07ea, 0x71370a70c8011d13b871a17989b86a4003bb1ba1790006f32f384b84371370a70c1d16fb81f7c208d08e0a98224550157007018677024028967033351e426e1bc1790007a97ab72180c3af3ac7b072d02f05204b8d03a243f1617ae7b47e419a, 0x4417ff0318998003c91d58313b84097ba2100c440f20000084371a6f37ec82105c86a45a3bb1e40006f384b0a98437133e270a70c3df08d08e71a8011d11797ec8217fa20f7d043f41d0153d87c91e42333b227920d1790006f384b84308e08d, 0x3327ec87287a0db3320006f320040d8523f17b03ac6fa0c38a77ff23488b8000138733e545f3ff44086f2b128a3e60ab1d34030c43f67ba46f4207b34652f32d13083320006f384b0a984371308e08d3df70a6fb70c3e281f7c217904a8951e4, 0x6f340d8523af3ac0c308906586c87c7e41d12f32d13cf3e641e16530f3358853fc8863fb6241641a116b2fe4628297b33a542675243327424049e3d30006f30c340d85286c7e41d17ec3af0db8833a50aa6f941d3b43cf0006f320040d8523f1, 0xd874a1a116b4243dc7ba45e7b342827424049e3d300046f1d47cb14c4562b128a3083dc0006f320040d8523323af7b03ac6fa0c37ec3d30133e588e8a08538a91631a681586e8813ad8853a53fe8b07200dc75041102c0c44053d30007ec7d0, 0x3fc3fb0d874a19b4243dc7ba45e7b342826f3f41d80001a10892744a53f40003523736513f000065a7613e00006e70520656f30892000c340d3ac8523323af3d33c841f7ae3a52fe1d87207e48ba6f92f32d18062108a03a30a772541d3fc3fb, 0x8523af6f384b0c33ac08586c87c3cf7e43e641e1d12f32d116530f3358853fc8863fb62416419b2fe4628297b33a542675243326f3f43dc0008523af6f384b0c33ac0853c841f7ae3a52fe1d87207e48ba6f92f32d18062108a03a30a772541d, 0x4a41f2384024431d53dc0006f31d840d84381b17908e89504a1d80000850896f33ac7b084b8526fa0c33af1d87ec3dc0133e588e8a011310e8538a91631a681586e8813ad8853a58b03fe7200dc75041102c40520b2074861d80001d87ec7d0, 0x6f33f484b0c38523ac8a73fd3fd0006f37ff2348008737cf2b128a3e67e42f32d130846d46f7ba3fd0006f30a940d84317971308e08d04a70a6fb70c1e444181f7ff89a7c28003c93bb3be7011d53dc26e7023b88c11d33357fe2f31bc3f4000, 0x138733e58724408497b82b128a10e3e63252783c63ad8b445f0390390000392fd0390006f32e818e36e6bc7923866cb1863ce40e2d83080392d14104650b303900008911349241000062c5633ff40e0007991543ff0001862dd375563186000, 0x81172d02f7ea4133b072b0483a243f3a93a574c7da05a7f285683c47041440672045433633d2b22322b74269162f45e003900080c7b07a904b04804800067c3823806e78e76f30851d83f43ac7b084b8523f18918a73fd7ff23488b23873f800, 0x3a574c7da05a7f27f385683c47041440610072045433d2322b74269162d84126583e013138c65941a0003042822c75d94120003362b22f45e02d800038691100f67c3823806e78e768969b67d38c3d33e03f00397a97ab7bf72180c3af3ac7b0, 0x8116d77ab3a510b7a97bf72d7b07ea41372b7aa0e11ef4d250f4cd0240530cc02157005300079a1ef1ef0001ad1e75cc30b30d59c4230000930c95cc42200080c7a97bf72d7b07ea81141372b3b03ac02f7217ab3af7aa07a6e73863a243f3a9, 0x72180c01807a3af3ac7b081172d02f7ea4133b072b41b41a04b7ef7f10490487c33b744c3fe3a53aa81444088400e02d3d64633351b71fa10b84644e1653eb3f926e1a619842242305350e0f44fe50c12305300079a0f40f40006b663991180c, 0x38c8b565041a0006f304b40d8523fe1d51231d33d486c0c187c3e41230006f33fe1d504b40d8817d08000c383c8527fe8a58861a639f3af05b8781230003886a267c3823806e78e73906b636e6d73866399113613a73976bc7927a97aa7ab7bf, 0xeb0003e50131133906b61a112c3f67ba4200b74270ca0eb50f1261e84ff5903ff0b70007991261260004fc50c42342700011f11e69542300079911e11e0002f32b128a2d13083080001136f32fe08920b0c441a08520710e48641a0003e0658, 0x6cb6ca76242b43475943243600867b38834d3456a267236600800076277a77b77d77f6cb3bc4326a23664360006cb3774324340007596db43200076237e38f7a06a20010eb3716cb42775942b0006e16cb6d875b75e75d4270006ba6b734d, 0x3773666a23cd00077a35628a2d130f6a231a2db2965da4370001e10650e20083cd6ca76269534542b43737e38f7a06a20eb6713763cd0006996986ca8b369434843763690e3596cf43700035f3606d66d73b910920347e43700069869936442b, 0x3862f33080b73f57b34207ba3f63a46698c866d8b565808520710e4370b700069b69435867c3806e73cd20b4370006e86e70891134863cd0003a40c43a40000e26ca7623cd0016e17983a410e7973ea7933a40006ca7623cd77a7a03bc437680, 0x86f3c63e64408b40ab2788713253ad4031a618e40e41a3f67ba4207b37b54650b70b70003886a200f67c3823806e78e73906b636e6bc8526f32fe41f8a72343ac88b8734403ca1c583c3c618e1a68b43e63353f13e50ab0132b12e83a7689792, 0x7ba0a640f07d0c43083253e065838c6966501e23055860b700008520710e4373080008006f33886a22e82fe00f67c3823806e78e73906d73866b691103936168979204b0c340d3ac85283c6fa2311237ec41f8a73f175423488b0138733e5815, 0x3cf8a01630006f32fe40d84304b08d8951e43a40006f32fe3863886a200f67c3823806e78e73906b69116d76898000b77b07de0a940d71308d3c93df70a6fb70c3e28951d581f3f41e43b87c24411d31fa21003189989a8312bc40940241e429, 0x4403d53c73a588523316411805b3fb46243384881a1fa12c1a17b373642673427472c2b141a43706524016b49e05b0006f36696588c843766d4370006963b14370001e23b13b100008519b26f4a541a0008523e57cf8a43ca0008916f384b163, 0x898a43df0e21134754370006f32fe4413a48913e91633e616585284b7ec3c73fc8a41a63df86c7ae83488104c02c4114050c41bb0006f32fe7ff4417ec7d03a48913e91633e633516584b0c38523ac0893863ca86c7e487c8a41bb1d12f3884, 0x6f384b2fe0892742404384393c78a40a63df43a0001a116b49e4390003e93c43fb0a61a63e539d3ad0c10a78844380006f32fe4413a48913e91633e61657b03ac6fa85284b4267b31bb16402c4624562313ef1a116b4373e586c87c437000065, 0x83f3e542587d3a544011881a3b11fa0320007bc41512c4182117be03205d4000320006f384b0c37b03ac6fa8527ff7311b53bd45683972c4197343d17363bd0003df86c3e30a643b0006f32fe4413a48913e91633e616543743a437000065852, 0x7dd4054110110110007990110110006f32fe7ff4413a43ac7b084b8913e91634593e616585208927443843b8a43c71a141a3e065838c69665003205d0006f32fe7ff4417ec7d03a48913e91633e61643bd16584b0c38527b03ac3867e48a4032, 0x8813ad85381504c02c4624112654051d83e065838c3b165004c0002fe6960592415aa3b100067c3806e76891d83081d80006f32fe4413a48914267b33e91633e616584b0c37b03ac6fa8527ec16402c4624562313ef8bd86c7ae3e33c68a904c, 0x5b05d0650e216b47505d0001e565805d00008519b10e47c05b0006f33863886a200f67c3823806e78e73906b69116d76892fe2e80b77ff4417ec3a43ac7b084b8528913e91633e616505b45943705d4267b30113c73fc8a41a63df86c7ae834, 0x87c3e87250a782a3fc3fb3ad41d1a11618898b444042405d7ba45e7b34287d727445041a7cb4482a30b73e065838c6966502830e351405d0002740890652404390b70003e63354401a16f38012f30891d44627cb14c7b34563db4452b11132a3, 0x8423cb8173c913041e4292a21480a63ee4317ba46132514c3f70390001130891a105b14c0650e216b47514c0003e065838c6966503052835fc14c0008010896f33863ac7b084b8526fa0c31d189289f3af3a28823a541b3d52101303a38a0100, 0x67c6893823808e76e73906b663903936b3f000c0003886a200f67c3823806e78e73906d76b66390393869116890536f304c80105d0a940d8430bf71a08e08d3df70a6fb70c3e281f1d17c23b889c3bb3be3ae6f87cc40289d89582240720d716, 0x8ca2c68a38918788722e82fe3e630761732505d0006ce6cd3866ae6a29113883986cc6d176d76976b0530003128ea90836279579434563676d6467a86419098e490d6e165803990c6e504c0006c100c0390003886ca6ce90f6a291200c91000f, 0x7b085584b8a20c30133e58a83c68aa85386e2813a505d6fb89288a81f2c98ae7fc2e83e67c21d38f98fa8c13031d83af3c87af8b02a35e31e50008556f38918726173251d80008556f384b0c38a83c68aa3e53ac0137b085386e3a58ab7e47bc, 0x3df70a6fb70c3e28f681f3b87c23b18fb89d7ff89a3c94e32101d32518984291e50008f38f470a70c6fb81f7c28f78f98fa86b8548f68f84026f340d08d3b80a93e23df8cd8ce8978958273ae20d2fe2f73353034685a02c63b10008656f33ac, 0x3943be0003638de2510003128ea7a86383627946d43456e165a1e57a73638de1e50003128ea3457a864163836279476d9098e48e565a36b6a56e16ce6696596e586536603938e0536f306c6497a53611e50a98f386b40d8f48ce71a85408808d, 0x46a3aa4638844b92f43034184378f533459f03f1c84d24370007a536168225d7a75b04370001be1bf1bd6684180003128ea3457a864163836279476d9098e46ce6d46cb03976f2517a56c93618e73be68b75e67c3654150007a590c7a78f075f, 0x7a86386413627946d476d9098e46ce1e53677a37876af7854158e18e09053ac7b08558dd5bc8ab7a97aa72181172d8658d17bb72c02d02f07a85b7e466d73a73073428b2b285c8cd0678fe8093b085d4d723241b90304b7f185f0493b71fa46b, 0x4b7f185f0493b73a546b00e46a3aa4638844400f10dc8162d22f41657db3f944e4386d06c735c32720468037d8f01161a44fc4431531f65db59c32932900079a1f61f60004fc50e42344300035a3836828f037b43800034566904c3128ea8e5, 0x5bc0678cd8f543844500086b7b03980834d94380008e43128ea8e50016e177f7a03677916e88eb8e090535e3ac7b08558dd5bc7948ab7a97aa72181172d8d16387bb72c02d02f3af85b73a73073428b2b285c8fe8093a03b085d23241b9037ef, 0x8ec5bf7a625200004c4378e269e25204c00025244925200044839844900079439735e6d64480003296cb7713456693128ea63864835e8ef6e88b38ec7a66c935a3838de3888f036537b6e576f44525239167c75e2520007a97ab72180c85a7b0, 0x35004c0003128ea2528e27a86388ee6c163904c3458e52516c93291e53674156496b23501e50003122526ce8e28e78ea7a863890d64f3da3290003128ee6393458ea8e42524496c63ba7a89096412520003128ee8ef6398ea6387a86c6329252, 0x1138526f384b7b03ac06c8da84e3c685386e12b3a58928ae0d90ab2fe1d37ec0dc3af4268b041102c4051ea42a1e500084310d71a10d0003128e58ea8ee63934504c2528e26c16ce7a86381e50016e136790d7877858e18e08dd0188656bc66d, 0x8294623a57b33a224442675243324d3ab12b0006f310d84b0c37b03ac6fa8a83c61218a91210001e50133e50ee1137b06f33ac6fa85284b3c685386e12b2313a589288a7cf8ae3f32fe1d31057fd89173f1213f57ba7b34201210000133e50ee, 0x2fe3a58a12104257ff3a30a741d0d84241057cb1d47ba45e7b342824d3ab10500010d8523a51218876f384b0c386c7e41d187b7b03db8db1131051050003fc3fb17a10d8526f384b12186c0c37e41d187b87c3e88873af3ac06c7ec1631643e6, 0x7f17f343f3a900e7da1d647042633d3102d22f95dc10d0006f310d3ac84b8520c312186c7e41d187b3af87c8878883e810583c1a714d80073e3ad23310500010d1218878526f384b86c0c37e41d187b87c3af7b006c3e83fb3fc17a12b41f3c8, 0x79a2561e50007926713736ba79e12b00079c05605600079a0d40d40003fa7a97ab3b33af04b3a91210001057a97bf80c72d7b07ea81141372b41b3b03a03ac02f7ab7213af7aa83c14d7bb02d4547002b728b2327c281f6fb73a7c541474f, 0x12b1e524d2513121c46ca3573216cd6ce7a81fa7575992692523736a04e139579403b5d303b00077125225624d3123120007621e52602695d031200079a26926900079a26026000079a32025600079a32b25200052e5a23ff25100079a31824d, 0x31800010580c7b07ab7217a93ac02f10d7b43a27ef7bf81172d7ea4133b072b41b87d3fc3a01210c57324408847d47aa81c3d904b7c302d3eb0191b942f2b728b46a2d22f95dc0563df44c0d415c3af14b7e41308140dc81a4780f10945f34a1, 0x72b41b87d73244014b8843eb0191b942f1308140dc3d13200f15051f66ca3211f735759932936e0220216bc0220006cd6ce7a807a4cd3290007712561f62520e15971f600057b4c50220210206bc32000079c0200200001ef1ae1c45055a2094, 0x1b942f3af1308140dc6a16ab5993903957a83216c432b0001f66ca3573211f76cd6ce7572520e15971f600010580c7bf8117a972d7b07ea4133a07213ac02f7ab10d7b41210c53b07d43df3a27ef04b7c344c0d47aa81c3d902d28b2b73af3fc, 0x32b3573846ca7712562525971261b23ab6b32046d76b408318702121c4a321c0003903956c43ab00010580c7b07ab7217a93ac02f10d7b43a27ef7bf81172d7ea4133b072b41b87d3fc3a01210c57324408847d47aa81c3d904b7c302d3eb019, 0x72b41b87d3af3fc1308140dc3573846ca3ab7711241af1c625259a1261c81b25331c600079912412400037310580c7b07a93ac02f7ab72110d7b43a27ef7bf04b7c344c72d7ea81141372b41b87d3fc3a01210c57324408843b07aa81c81a3af, 0x37310580c7bf8117a972d7b07ea4133b03a07aa3ac02f7ab10d7b481c81a72b41b21c1c66a16ab3903957a81fa6c46ce7688e41c600010580c7b07a93ac02f7ab72110d7b43a27ef7bf04b7c344c72d8117ea4133a01210c53b07d43df7e4, 0x10d7bf8117a97b07ea4133a07213ac02f7ab7b41210c53b07d43c43d103b4233df3a27ef04b7c344c7aa81c3d902d2b728b72b41b87d46a2d22f95dc0d43af3fc73244014b8843eb0191b942f7e424d31856d0221f65050f15f33731c679e022]
private def sub_c_0_3 : List Nat := [0x7213ac02f7ab10d7b41210c53b07d43df3a27ef04b7c344c7aa81c3d902d2b728b72b41b87d46a2d22f95dc0d43af3fc73244014b8843eb0191b942f3c43d103b42302279221c17c0f16705057a21f03191f60220005f312b21c00010580c72d, 0x1a60017a336e3196ba6bb05f1f31f63190007e47b03ac50544311f06e4fb36f03b3181281401416e567d6500281dc05f4bd05f00079912812800055a4f80bc3180007e403b5ef03b0000bc1cb50603b00010580c7bf8117a972d7b07ea4133a0, 0x5f00024d1ef1f61f600002210580c7b07ab7217a93ac02f10d7b43a27ef7bf81172d7ea4133b072b41b87d3fc3a01210c57324408847d47aa81c3d904b7c302d3eb0191b942f2b728b46a2d22f95dc0563df44c0d415c46333c3c43d181a3af, 0x6a17a83956a03b30003573846a93b300015915a6e115a0007991591590000a10a06e43ab0002b22f45ef32b00050511f7e403b05f3181401416e53666bc6bd36e05f0007e47b03ac50544303b05f11f06e31812817e1401414f66e50f2028486, 0x4b7c344c0d47aa81c3d902d2b728b0f172b41b87d3fc7324408843eb0191b942f1f650511f15c46a2f92d253024d7e43af1a61c40b42d62d751d4f61c66e23b34156393452c523a66952d1691c60007991691690003903626b14150003b36ab, 0x3af1301a60f131924d1f650544311f06e05f6e132b6e46e339920808690c4d44863123ab5304a51ad15a1405db1c65da6201393680f34f61c600010580c10d7bf8117a972d7b07ea4133a07213ac02f7ab7b41210c53b07d43c43d13df3a27ef, 0x77f68377a77b77d2c500002210580c7b07ab7217a93ac02f10d7b43a27ef7bf81172d7ea4133b072b41b87d3fc3a01210c57324408847d47aa81c3d904b7c302d3eb0191b942f2b728b46a2d22f95dc0563df44c0d415c46333c3c43d181a, 0x191b942f44c3df7e44633c43d11a65dc33c15c0d40560221c621c1f631905f3b303b09442a4371cb4865110280220005a33351595684370000d10bc5a342a00009d1b326e5113b300028b2d26e132b2d66e46e390c3190006e46e32c53992d6, 0x12a5301c600079979a12a12a00079a1cf1b400079a1b405f00079c05105100010580c7bf8117a972d7b07ea4133a07213ac02f7ab10d7b41210c53b07d47aa81c3d93a204b7c302d28b2b73af3fc72b41b87d73244014b46a2f92d27ef8843eb, 0x56403b00079979a1931930002531520513af1303350288c34a04e44e26ca76014014139a07835723c6506cd6ce5c47a81fa2ff43743700065869686043700079c07807800079979a1821820004171e551152e5b33661873736bd1f600005f1b4, 0x3b07d43df7e40bc72b41b87d3a204b46a2d22f93af3fc73244014b7aa81c3d97c302d2b728b21c2d51cb5f31173c47ef8843eb0191b942f02215244c46313081481a1c603b1f65301a418215d52e2584375117a06ca3576cd6ce75738f2ea193, 0x9351e15d1f647748217e1401ad6e567d3668c339b5596ca5213576cd6ce3597576a238803b0000420286e51f600079c04204200002714147715d00009209309469909300010580c72d7bf8117a97b07ea4133a07213ac02f7ab10d7b41210c5, 0x79c02602600010580c7b07a93ac02f7ab10d7b47bf81172d7ea4133a07211210c53b07d47aa81c3d93a204b7c302d28b3af3fc72b41b87d73244014b2b746a2d22f95f311721c3c47ef8843eb0191b942f0221520513df7e41cb2d50bc03b, 0x72b41b87d3ac02f7b43a204b46a2d22f93a00c53b07d47aa81c3d97c302d28b2b703b5ef3af3fc73244014b21c5f31f63668c36ca3576cd6ce7a875738800c6b236e6bd6a13956a06383723516501f60006e66e52b21f60000260270286e5027, 0x18a0006ca35718b6cd6ce7570fc1041934fd0fc0005ef44015d4370260286e54370005ef3eb4774921591400566326e539b1a436626e8c35215a86ca4173575606cd6ce3597576a238843700010572180c7bf8117a972d7b07ea41310d1217ab, 0x87d3fc7324408847aa81c3d904b7c302d3eb0191b942f02215205128b2b73af14b46a2f92d244c3df7e45f321c11703b5ef0271f61410fc22a4a009403b0005ef4401414370f23181820fb0fc0000fc7710fb18a1041934fd0fb00079979a18a, 0x7b07ea4133a07213ac02f7ab7b41210c53b07d43df7e43a204b2d50bc55918217e5604fa6e938218b00036d3666801040000d13351594fa0fc00010580c10d7bf8117a972d7b07ea4133a07213ac02f7ab7b41210c53b07d43c43a27ef72b41b, 0xfb00080c7bf8117a972d7b07ea4133a07213ac02f7ab7b41210c53b07d47aa81c3d93a204b7c302d28b72b41b87d46a2d23fc7324403c43df8cb1046ca90c3576cd6ce7578de6a218b5ef14115d55a0f21820fb18b00010480c72d7bf8117a9, 0x1524633af1308143150fc05128b2b746a2f92d27e418b7a336e6ba6bb3680fb1cb0bc15d51e51f0d436457212a5601836ca6a63570fb0007a11831830003711838e664f18300036918318300077a67068b3681830005ef14115d55a0f31830fb, 0x56621c00064f5fb36976f6e51f60006ca6a635718b00077169c18300010580c7bf8117a972d7b07ea4133a07213ac02f7ab10d7b41210c53b07d43df03b0f13a27ef04b7c344c3c472b41b87d3fc7324408847aa81c3d902d3eb0191b942f022, 0xc53b07d43df03b0f13a27ef04b7c344c3c472b41b87d3fc7324408847aa81c3d902d3eb0191b942f0221524633af1308143150fc6cb46a2f92d27e41837a38de36e6ba6bb18b6a88d31f636f3715606de15c19318a37721c63221c0002ea2df, 0x32b6e503b0006bc6ca6e46e637a03935767635931868537f3713180003787596e36cb3710006e637a67c6ca6dd8e736f6ce6733573180006bd6b63626a01870f94f72df0000fb10580c7bf8117a972d7b07ea4133a07213ac02f7ab10d7b4121, 0x7ea4133a07213ac02f7ab7b41210c53b07d43c43a27ef72b41b87d3fc7324408847aa81c3d904b7c302d3eb0191b942f02215228b2b746a2f92d24633af13081403b3150f10fb21c8cb1046ca3576cd6ce7a87578de6a22df36e6b235e31800c, 0x223b07d47aa81c3d946a7c302d2f92b703b3193150012d228b6e132b6e46e390c7a06806e24156d743738a4150006c66c937a43700039a3996e62df00026a38b54626a00036d36968021c0004f75590b40fb00010580c10d7bf8117a972d7b0, 0x32b6e46e390c7a05601820fb25818a77119312a81a2080862df05114b4153733f065158335314122a63a64d4a026324b54424b0001057a980c7b07ab7213ac02f10d7b43a204b7bf72d7ea81141372b41b87d3fc3a01210c57324633af130814, 0x6d639041500036e10d1057a980c7b07ab7213ac02f7b43a204b3eb03b0017bf81172d7ea4133a01210c53b07d43df7e472b41b87d46a2d23c47ef3fc7324408847aa81c3d97c302d0191b942f0221524633af1308142f92b73193150f128b6e1, 0x7d47ef04b3d98147328843df3c47c33eb1b946a4634407e402d01942f2d22f92b728b02215203b0016e131932b3150f16e46e390c7718e47a05606801821930fb25821c26a24b41538a6b369e76d39044a9090190006ca76c8e376a44a0006d7, 0x6cb7594324276e502239c7856da38c8e98e27717a003b79277c77e10500078378078203b00067b78778878a78c00978e78f0220001057a97aa7ab7bf72180c3af3ac7b081172d02f7ea4133a03b072b41b10d7b43fc87d1213a281c1a61300c5, 0x34544d00066b66c35465645300079200166f6cb35875967d4276da39b44d0000196cb10510d75924b02279218377c78577e03b8e218b7a86a537336c6da26a0006cb36d36643224b0006cb7594276a28c36ca8e23573826ce6e738010d0007a5, 0x6a737545d0004276d939144d00039a44d3696a237a6368e28e48c37a12c56e745a45c35e6d743735b34f3946518f035564d4370006386a034f34f0006d144a6c276d45c00035776843735e45a00039a69e37a7a66a263a37944d24b34c669453, 0x938a37a3773456427982c56e47973677966ab68236935a6bd64334e00900043744839a45d35e6c56c437735b2c545d00039a6d738a44d7596cb2c545d35b37a6386a06a263a35345d0000016e12c56e435b6386a034a45364d34c6b63676bc, 0x7ff14a3c68863fc3fb12c4193d574f2103a30f810a4ff4640007b03ac39a83890608e0870672792714dd45f0000a980c0a53e28df45d00043745d00935e6d76c96396a138a37734544d6e400336700900045d77143744839a6d66c569d6356c4, 0x35f45d3ac6f823180872a7c281f6fb1b57e472c73073480945f8fc4645c26f306c6f008585280084b2e57ff14a3c68863fc3fb87b46619b12c4193af3d574f1a58a42101ec4ac5b90731c44c407300069569817a4660003ac8fc5c26f380084b, 0x7608e234c7a86a563835345f0000194374480738e27a837a6386a06a263a35307300001943744839a7718e400935776835e6d76c96396a138a37a26337737e3458f091144d0017982c56e46e766966339b79735c34a36734c23f6607966bc682, 0x47d77547d00047d47d00047d47d00047d47e76547d00077177347e00047c47d47c00077177247d00047c47c00047c47c00047c47d77447c00077176447d00077176347c00035335546646924b34c65446600079267146900035b34a642466000, 0x8e447e00146937747f35b6c948e35e6c577947c00048e4a348e00079a7784a300079a77748e00079a77647f0007a846624b34c6e16e366965465634535037d47e47f47e0003787686c938947f0006c53896396d737c6a96a03673976b347e000, 0x38034564f66e35447e00063863a8e43772c534a64d35e6c476847d0007a837d8e28e437737e6e16e32c56e766335b34563964266e35e35476865169d3833676ac6ab8e647c00001945f79d7a846647c36c3766513733846ab46600077147c47d, 0x37e2c53846e766335c38334567964364d37234e35e6b16ab36747f00064f47c35434566e47c00066d66035447c0003916e77a13828e246600001946663a47c6386a036c37647d6ca8e23576ce47e36d37438279266f67e64f3473470006e7663, 0x72c7348097307e43ac6a28fc5c26f385280084b2e57ff14a3c68863fc3fb87b12c4193d574f8a42105b93a30b410a4ff4a300077b77d7627a077f3bf6806a237748e0000197a54483476a24666d87596cb6e367c35f64f47c6387a837d8e2651, 0x9a4b416a7c514d4734140e374f7f34bd0003a08117ab7b07b487d1218840c54b400080872a72c7348097307bb73a7e47b03ac6a24a33ad5453e702f08e15518c85f8007b44677217ef3a63af5d10f11730cc4f717300079918c18c00080872a, 0x2796f02357a97aa7ab8114130670823af3a03b072b4d941b26c4b416a18c7c514d53541481d74f4c10003ac2317bb6f880872a7c281f6fb73a1b57b023f6a226377135563834e1732796f02357a97aa7ab8114130670823af3a072b4d941b26c, 0x7a837d8e265165626337e2c548e6e745d3833723ac7b06f823180872a1b57c281f6fb7e472c7307348094bd4c11734643ad3e702f08e85f8007f24677aa41b0820752041f34d01730003ac2317bb6f880872a7c281f6fb73a1b57b023f263355, 0x76d63869764f3826e73804d264a35e6c43579096ce8e44d30006383459114c76b635e4d20006466493554c700069e6368e234f8e437d68335b6c635e6c27684bd0000737a50194483476a24666d864f67c75935f6cb0016e347f355348638679, 0x34c6b63670036bc3576c63ba0189096ce8e44e500063a66337e36d6ca8e26b63573676ce6bc0184e50004db6e10017a563964d64a3573556ca7a06e739465138c37c68234665534c6b636736b6a94de00038d3626834db0000193476a24bd7a8, 0x2f3a072b41b8fd3e785f7f104981e00e10b4e569e6b34fe7a876d3670fa0034fd3579098f06c98e439407b6ce6e76611fa36d77086164f4fd0006a038d38e6d738c39768269e76d6d46b33583676af6a937876b6ce7697637664fd0006694e5, 0x6f87c281f6fb72c7348097307e47b06e14fd6f30858007cb84b7ff45883814814a3c68863fb3fc87b87c17a19b12c4193d57ba74f7488a421043141d3a30d845e7b342826f8d54fd0006e36814de3454db6d47b03ac6e10017a57a97aa811413, 0x8554fd2796f02353af7a97aa8114134e53a072b69e6b341b7a876d3670033579096c98e407b2666ce3586827a76838f03f034a3944e96e766136d7706bc64f0624d72414b47c514d41474f7f17f300b1001311730006e345d3ac23180872a1b5, 0x6ca8e23572357a86ce7827847857873676a14fd3476386a269764f3803826e717300038d39536267e4fd0003787627646c17673897682350000736e36e10011737a501968145d3ac7b06f82317bb80872a1b57c281f6fb73a4d34db6d44de345, 0x4670006e139169e63636f35034f6bc6bd6a235c3672d653500068334b63865135c3837a61730000190731736cb75964e02234578510d34724b79218377c77e03b6ca8e23577a86396a539536c6da0730000730190016e16e317379077d77f781, 0x41b09a1714c126c4b416a7c514d4734140e374f7f31710007aa7a93e75453ec04b0491713b741e53d24a1710003ac23180872a1b56f87c281f6fb72c7348097307e48557b06a234e4644c13ad3e702f85f8007f24677aa41b0820752041f34d0, 0x6e75356e136736b6b26bc35e6396c634566966000369734866267c38338a6824671716f36f084b4a383817100023f3ac23180872a6f87c281f6fb72c7307bb73a1b58557b02637717a97aa7218114138fd02f06708202d3af3a03b072b4d9232, 0x7348091716a16bd6ab35e37576845c63546434583864202f06769734e80066c7aa72181141323f08207572b4d941b1b209a47a0f881a7f31f34d01710007717987977966a235c2d645d3ac6f823180872a7c281f6fb1b57b037c2637a50017a0, 0x34566b65735037c6ab63936736b35e6b11710007a50017a06e75356e11716386a069734b6602d634536b6426b635724a17100038938d6c424a0006a27717987977968e47a535c2d645d37c3ac7b08556f823180872a1b57c281f6fb7e472c730, 0x39745c35e6e138c6e446434564a8c26b66b33504640006e100166900334c3676b64640007a837c6c63ec00068365134b26c0007717987977960017a06e78e46e11731717a86386a079d34b2d636b6b635e24a7681710006e100117134c79d669, 0x72c7301b58557b07a97aa7218114138fd02f07b06772b4d741b2663e785f7f11fa86146700038079f6e74640006e46e390b3ec0000190731050017a57718e47a07986806e765379779617139739426c38c6e44fd3ec4643579093ba1710007a5, 0x7b08556f823180872a1b57c281f6fb7e472c7307348094676f306c6f00858007cb84b2f82c628445883814814a3c63fb3fc87b17a19b4190323af41d1a552d4ac0c015002b0571cf05700079a56c5d91cf1cf0003ac23180872a6f87c281f6fb, 0x1b56f840280c8438540a97d108d6f323f8958272fe2cb3038014672cb00033c4172f85a14670000190018e26ca3576ce7574643ec7606e14fd6a16393673457877857847827816606976623946e766105745d79077d05700041769723f7a83ac, 0x14a3c63fb3fc87b12c8a43d54730006ca3573ec7606e10a980c0a56f306c0858433df70a6fb70c7d13e271a08d8540ee3a181f1b57c23b86f87002cb86a89d1e47ff0312fe3c94092108317b240f7ba2cb0000a570a70c6fb81f7c2700701702, 0x41b7a902f72100b3f743f3a581285605a1d681741447042633a3102d22f46274a30007217a904b2f82c600b7b416a1a055447a0003ac23180872a1b56f87c281f6fb72c7348097307e48557b041723f6f36f08007cb84b2f82c64588385b1148, 0x4ff0ec10751e51d29429400079a10710700069776023f6ca3573ec6e16804172cb3ac7b08556f82317bb80872a1b57c281f6fb7e472c73a7304737a97aa8114138fd02f02d3b072b23241b47a3b74a37ef04941e46382833c3035c84a30003b7, 0x3f743f34233a3a58561473104262d22f45db14700041b7b03ac7a902f7218557a53b729400b3f743f3a581285605a1d681741447042633a3102d22f45db2940003b73a07b03ac7a902f8117aa85536b6bd79e7f10493a500e4404630f91127c5, 0x6f30856f08007cb84b7ff45883814814a3c63fb3fc87b87c17a19b12c4193d57ba7488a47e143141d3a30d845e7b342826f8d529400080872a72c7307bb73a8557b03ac7a97aa7218114138fd02f02d3b072b28b2b223229473904b8d041400b, 0x8614ac00063966e35e4fd6b26386a03673516bd4580000190731050011718e26ca3576ce7574643ec7a87606e17a534c6a20576386a069736b64f6bd90c3516504a334435945d6823ac7b08556f823180872a1b57c281f6fb72c730734809147, 0x190731050011718e26ca3576ce7574643ec7a86e129465336d45834564966066d35e6a13677877857847827814ac8d645d79077d2940007a87a97aa7ab80c81172d07a3ac7b01b57d902f41302d4543b072b28b2b28fd23241b90285f7f11fa, 0x7ef04946341e30333c8285c80730000191050018e26ca3576ce7574643ec7a86e163a65336d45834564966066d35e6a136778778578478278179145d3ac7b08558d62317a97aa72181172d02f07b1b541372b41b86200b3a57f3100131131000, 0x8e23577a86ce3ec75746429413134c23f6a20576386a069766064f34590c63935e6b23676bd35165037267e34b6804172cb4733ac7b08557a97aa81172d6f823102f1b57c27bb02d45441381f8fd28b2b23b072b6fb23241b7e473a47a3b78ff, 0x6386a069766064f34590c63935e6b23676bd35165037217143f9027da67e8ff1710007a97aa07a7b03ac02f80872a72c7307bb73a7e404b85f0493b71fa46a4634ce7c503a4ff5640ba17100079c03a03a0007a50190731050016e11716ca760, 0x3803826e72940006ca3570191716e164e10534510d63945f4fd1710003ac23180872a6f87c281f6fb72c7301b58557b08e26ca3576ce7577a80737a50197598d66cb7a97aa8114138fd00102f02d3b072b2581ae46409528b2b223241b6a2057, 0x34537a66e3442cb68047c0006ca3576ce8e27a87600730193ac7b08556f823180872a1b57c281f6fb72c73017163a13137a2946d864f47c7598d66386cb7a97aa7218114138fd4fd00102f07b72b64d23c41b34566d8620663e74d7266171000, 0x80c0a53e247c4274647924900a50006956ca3576ce6cd3866a56a64906b86b73754900000a90a53e23df0ee80c06c8e26ca3576ce7577a876001975908510e6cb4930017912584647816a27827847857873676b66bd4fd6386a069735166064f, 0x3676b235e1716a06a939790976d18b00001936b3733f065169764f64a4661710007716e102210510d78525803b79277c77e10d0000730196ca8e23577a80a53ec6cb10510d75925818b6a536c3736da0a50008e26ca3576ce7570730191710a9, 0x7684bd0096c447f46668137d64f34869747c4ac65138347c0006387a86486b23453676436ab34e4ac0006d60016ca6c26c57a03976806c435b37d2c547c0006a20197596cb7a837a6e318b6b635e4fd6c476818b0000197596cb6e37a86a27a5, 0x3676b235e7217aa7a98557b06a20197596cb0017a56811714ac3974de69e3454e51710006a20017a50194bd6a047f46608237d64f6970676564d923c4ac0001b209a50f09a0008e418b0197596cb0017a06e76a277f7917a56b66bd35e4fd, 0x1716e46e338a00945a1710008e401910d7596cb00125818b6a277f7917a07717a545d3ac7b08558d66f87a97aa72181172d7c21b51ae81f4136fb3b009547c3676b235e09a17100945a39a3574484660822c563934a34523e6636604d9067171, 0x46341e1122d23227c53fc4ff1070cf0ba5a726c0ec32b6822e119d5010730000ec51e2e150112950451111f1ad1c60ec0001451446e72e100079a2e126c00017326c39423e0002d66e46e334b35c39965163839418b00001910d7596cb8e47a5, 0x7596cb00177f2587a07916a26e726317165368018b45d3ac7b08558d66f82317a97aa72181172d7c27bb02f02d3af1b51ae81f45428b2b24136fb8fd3a03b072b7e472c73a09523241b73409a80923e9019023b785f7f104981e46b46a440816, 0x11f0006ca3786cd6ce6a16c136778278478678769a67335810d0000017a539938c0a536d7a06a28e23827a864f6386970ec0000017a56e76536800a568179134477f7600a500000134864f65439134c6366a23590a50007a50190730a577110d, 0x3ac88787b87c8a48a100b8bb7ff2a33a52103a30a71000e341d5140d828344018b0006f384b8557b03e53d588787b8823af2fe88388841f3e67ec1651233fc3fb0321710008557b03ac7a981172d02f07b7ea41372b41b8643df85704b8627c3, 0x90c3823577a86e364f67c6ce6973593586516386794fd39463934566134e10d7817918e03ac7b085511f6f390484b7b10c36ec7e47bc6ef17118b0138a83d43c68490ee85386e6f23a583e8a38a426d75554817a0954f711f0006f384b8557b0, 0x8847ec3cf7d08853e67c53fc42517d3a50f90f04f73cf0006f38557b03ac8913f187887b7eb3e68b40133e58a83c628633c3038535d92b62e10000017a50190ec11f6e76536800a523e90c79177f11f0006e10010737a501936d7a06a26ca8e2, 0x1d02cf5a41200002b633c56f46600079915145a0007991361360006f384b0c38553447e47bc2f82c62e13af3cf89e00b8828bb85e3a541b17d2108063a38a072544809754853e2493cf0004ff4f70ea4480008553af6f384b2fe8a48bd41f3e5, 0xc36fb81f7c27007017028c13df8ae85586c8a83c68a91d388a3e67ae3e50f18491204f70960960003df6f384b85586c3e510e84988a8a88928ae7ae08547719b3ef8da0967fd53e25009600033c8553ac17d13645a1201723af46656525005f, 0x41385885e04b7ef8633eb42144c7c50960008553ac3443676bd6a27a86a06387a56f306c08584b0c33cf3df8927ae86c8ae2fe2e83e58a88490f110e3c68a98061d30963f37548da0d93af4267ec8348b041102c7b24050960006f38922fe84b, 0x12081185812000070a70c6fb81f7c27007017028d73ac7b87c38557ae3df06c08589284b8af2fe7d186c8c11103e588a7cf8493c60ee8a98061d343e3af3c87fd7ec8348b07d44424117cb7b24051200003ac7b08550967a972181172d02f7ea, 0x6f384b0c37bc7e488787c8883e814700b85e3a52103a37253fb17a44809754853e2490970008553af6f384b8878882fe88341f3e616582a3fc3fb3a517a0f94481470008d78557b03ac7a972181172d7ea41314785e8631360008d78557b03ac, 0x8d785501979177f7816ca7608e23572357a86ce7824647847857873676a14fd6386a069764f6603458f136d6bd45835134468b35865009637267e1201366f384b0c37e47bc2f82c62e10973e58a88493c63d48a480600b3a50960008d78553af, 0x1750960000738d78550196e109609742d3df70a6fb70c85981f6f389284b8ae7c22fe86c7007018a88493c67028a98068c11d38dc0730007a56e46e343738a0970006e10738d78557b03ac11f6e409642d90481185809600011f6e46e1001073, 0x2f7e473028b2b24138fd3b072b47a2323b78ff7f10493a500e0f90f04f613600070f26a00179177f7608e20196ca3576ce7574647a83ec6e17817827847857873676a14fd63869764f66034511f37a8f18d71312cb1200006a28e811f000799, 0x36d1206bd45885534413642d70a6fb70c85989281f6f384b8af2fe7c286c7007018a88493c67028a98068c11d38dc13600070f8e26ca3576ce69764f90c68b3583516503728557b03ac3ec7606e18d62314a37a97aa81172d85972c02d67e7ea, 0x3a57f19028ff6831720003b77217aa7a93a281c7ef04946344041e30333c7db5c815700079915714700070f26a0736e100101979177f7816ca7608e23577a86ce3ec7574640967827847857873676a14fd6386a069779e64f66034511f37a8f1, 0x68023e9019023b77ef7f185f0493a51fa00e46344041e8164d13037db0240825c15fd26913453b02400070f8e06e190542d8d672d7b07a97ea81141372b41b7aa3ac23102d72c7303b02323a08fd2b228b7bb73a7e402f23f85541747a3b7157, 0x17a50196ca7608e20023577a81936ce3ec4648e03ac7b085590542d8d613123f2317a97aa81172d34c7bb72c02d7ea07a02f1266a273a73028b2b24130571478fd3a03b072b6386a023241b69764f66090c34563935e6b23676bd351650172, 0x9023b77f185f0493a54638161127c53f91981727a837c53517569706717a34563935e76845c69d0823674bb6ab1df79e3504d06bd07502400064866219211750117a0006426603451750006a079d36b6b635e24a76817200070f13626a0736e1, 0x3b70494637c53f91983474d36a247f37d1720a500070f13626a0736e10017a50190247718e47a01936e76536800a523e2df8e09053ac7b085542d8d62317a97aa72181172d7bb72c02d7ea02f3af12673a73028b2b24138fd3a03b072b232901, 0x81172d7ea4133a08168e40a56830f17e407300147c0fb3671766b217600066945334517a00070f26a1360190240978e06e190542d8d67a97aa3ac23102d72d72c7308117b07ea4133b023272b8fd2b228b7bb73a8557213af0737a539a901902, 0x17d6637a835b3454bd6420826971e20664bb17600066366e34517d00026a8e40a517a0190017a06e71367a523e34c17617600070f26a1360190240979058e03ac6e142d2317bb73a8d67a97b08557213a53a204b3b77aa0494637c546b46a2d2, 0x73a8557213af02f0737a58e40a568390004b7f10493b71764631987c53fc0a500070f13626a8e40a56830730190240978e06e190542d8d672d7711260017a07b07a97ea81141372b41b3ac23172c73002f7217aa8557a53a53a285f17663a47d, 0x1266ce4641769029006830240007aa7a907a7a87213af7a504b7f185f0493b71fa4637c53f91986384d169708264f43717600070f26a1360190240978e06e190542d8d67a97aa3ac23102d72d72c7308117b07ea4133b023272b8fd2b228b7bb, 0x1220007ba3a60dc3a539f1651301643fc1220007991220a50006e46e32d690c07300070f26a6e10010190731360240978e09053ac7b085542d8d62317a97aa81172d7bb72c02d7ea02f73a73028b2b24138fd3b072b23241b0a56ca8e2002357, 0x6821761291813201ad1c65110a40be5300a400055a5010bd17600026a00102418215b33b1367a05015680be13600070f26a6e10017a56ca7608e213135731e7a834c6ce6a21fa0575996a036b13600041b34312246c7c58463a539f1301643fc, 0x7b07a972d7ea6e107373c02f7f104b7aa0493c33a085942d7ef42c3fe81e8167c302d4543b023246b46a70e3b741e00e4407db42f2f42b228b2d27213af0240a57e47290164633ff8113aa8147c51223f914b5f11121365db1520511820190ec, 0x7a501977f7a07916e70a439a6810be55a0bd50039139b08a4d30ec38c6820a40007a97bf80c72d7b07ea81141372b41b3ac02f7aa06d7ab7ef7f13fe1eb20c4ca0ec00014b86b7b03ac19d1816823201eb0be00070f26a00177f7917a086b3ac, 0x7a972d7ea26a6e107373c02f7f104b7aa0493c33a085942d7ef42c3fe81e8167c302d4543b023246b46a70e3b741e00e4407db42f2f42b228b2d27213af0010240a57e47290164633ff8113aa8147c51223f914b5f11121365db1520518fd182, 0x3b73c346b00e01646a3aa46344041e70e81e3ff02d4543a03b02d22f48147c57db28b2b22321223f942f14b5f11121365db0a46ca8e235723530b7a86ce46407a1fa59936b6a04fd6c96390573450be0a400066066d8610be00070f86b3ac7b0, 0x736e186b3ac7b073c0a46f38d604b2fe42d0c33df6fb86c8af81f3e58a83c67c28538a986e7011d37028dc8c10a400070f26a6e107373c86b7b03ac0240017a50197a97aa72181172d8597ef02f04b0493af7e40a57ea42d3fe42c7297f17c3, 0x6ca8e23572356ce7821fa78478578736759930b31e5db1360000017a56e46e30972df90c77f7a07916e765368023e09700070f26a0017a50198d712045d6e46e30972df90c7a06e765368023e12000026a0730a47ab8528e01200a400070f26a, 0x72b41b3ac02f85942d7d94548557aa02d28b2b28fd0a43b023290085f6ca3576ce1fa07a0010240a57bb73a3ff04b04946b46a2d22f47ef3b741e1b742f4637f13aa8141221367910024647a863a1310be37a34564f66e8620020006e177f781, 0x26a6e11200190978dd7a97b03ac85572d7ea02f85942d7d94547aa02d28b2b28114138fd72b0a43b023290004b0497bb73a3b74637c53f97213af0240017a534c6a26bc0571876a00be00070f8e226a6e11200190978dd7a97b072d7ea811413, 0x17a05700070f26a6e11200190978dd7a97b03ac85572d7ea02f85942d7d94547aa02d28b2b28114138fd72b0a43b023290004b0497bb73a3b74637c53f97213af0240017a57608e27a800234c0be6a23670576bd6a018700200070f8e27a8760, 0x70f26a0010190970241206e18dd72d0a57a97b07ea81141372b41b3ac02f85942d7d94547aa02d28b2b27bb73a3ff8558fd0a43b023290085f04b04946b46a2d22f47ef3b741e1b742f4637f13aa8141221367917a54fd3616b668234c7a7, 0x6e78e46e11200978dd7a97b03ac85572d7ea02f85942d7d94547aa02d28b2b28114138fd72b0a43b023290004b0497bb73a3b74637c53f97213af0247a50570be7a835b6ab6a135e76845c6c539135c17568035047c0570006a079d1876bd0be, 0x7a97b07ea81141372b41b3ac02f85942d7d94547aa02d28b2b27bb73a3ff8558fd0a43b023290085f04b04946b46a2d22f47ef3b741e1b742f4637f13aa81412213679105765366347c34564d35e4db76834700900900070f01926a0010027a0, 0x7c53f914b0028e47a06e70093678eb35e05734534a66966300366234c23f35790939b3943736bc3ba6601390822040674d95822240020006e136700164d6396e218736b6bc17a34c05700070f26a0010027a08e40190970241206e18dd72d0a5, 0x1fa46b00e46a3aa8844404b92f47db4189075b068225d00300070f0197a526a0016e10240a41203ac7b08550978dd7a97aa72181172d85902f3af0a57ea42d4137d93b072b7bb02d4548fd23241b73a28b2b290004b0497f185f3b746344041e, 0x8de38f68038e17a0196e76e10016a16396c636734534a8f07a878766339439b7856c76608e18e09053ac7b08558dd5bc8ab7a97aa72181172d8cd72c02d02f06707a85b7e473073428b2b24d785c8fe8093b085d23241b90304b7f185f0493b7, 0x2d912000070f2600a400070f2630970000026416383453984fd64a0570003576ca35b01900238f6e732e8f57c56976416383454fd36368038e17a6518cd3031a41163945be44364b0090e11e258502400070f1af00900004c0024fd4496d4363, 0x1934a34b30a63964266b68035e4fd7a88cd6c45c176838b8e464f6ce4640a40000197596cb00100232e38f8f535735b6ca02405734a34b30a66b68034c8cd5be5c10970a425e24738b6aa5b45c526c12013131762b02400079a2ed13100079a, 0x38f6e78f51226696628cd1a41161751766386487a835e6c617600038f7a97b072d85b81185c85d41b4fd3633944436c70e11f859c17600069706743817500001900238f6e70a413634566266039b0a40006396424fd7a863813600000238f8f5, 0x2400086b85a5bc7b03ac7a972d85b02f8664547aa02d28b2b281185c8fe85d3b02329037ef04b3b704946341e41b85f1b77f13aa8147bb73a00232e0197596cb0017213af7e472c7348093a546b46a2d22f43a081642f7c53f90f10240a4697, 0x28b2b281185c8fe85d3b023290304b3b704946300232e8f53a07f13a50f17c53f97ef41e41b85f1b742f8163aa81446b46a2f42d272c7348097e47213af0240a469717634563935e4fd6387a88e28e47688eb45c3671756ab8cd35066c6bd34e]
private def sub_c_0_4 : List Nat := [0x3b023290304b3b704946332e8f53a07f13a50f17c53f981641e41b85f1b77ef72c7348097213af1366381e20667a837d35c8e26510971a41165d44430830e14bb0a40000197596cb00186b85a72d5bc8667bb73a7a97b03ac85b02f4547aa02d, 0x69f6793674643766a713600000238f01902466334565363964535e4fd0a46976427a837a6c447e7686ce8e40a400000238f0190246633456394fd64517d6536e786b85a72d5bc8667bb73a7a97b03ac85b02f4547aa02d28b2b281185c8fe85d, 0x275938f32e6cb6e702465366317d3450a435735b1766380574fd36338e1e217a6511a41164434fc0e11675884f50c70240000020196971363984fd64a1760003496977596cb0016ca77f79138f6e76c46a035e35164a38b64f6813913656b4, 0x4438651531770a454924715300070f0a40a400005f1b45a40a400086b8117a97b072d85b85c3a03ac02f85a5bc8664547aa02d28b2b28fe85d3b02329037f13a50f104b0497bb73a3b74637c53f93aa81412281685f72c73480941b7213af019, 0x3a03b085d23241b90304b7f10493b73a546b00e46a3aa4638844408162d21653227db3f97a615305779534a0030008117a97b072d85b85c3a00f13b08557213af8d135b3570023634496d438f68038e0196e76976516413941171a434564b4fc, 0x6c435e34a64a38b13664f64b39113600068065334b05700004c0024fd4493636d48de0016e100335735b6ca77f7918e09053ac7b08558dd5bc8ab7a97aa72181172d8d10248f57bb72c02d02f3af85b7e473a73073428b2b285c2561558fe809, 0x2d22f43225db7a631f38365102400038f68065305736535d63868117335c3997a668235a1760006e164e34563935e6d338f3886db15300000304c00235735b6ca63877138f0573881366e113600004c0190023576ca77138f6e700335b638697, 0x6ce38064f37a38b8e86ae3676af6bc37502400004c01900238f6e70031361537596cb0016387a88e277f7918e09053ac7b08558dd5bc8ab7a97aa81172d8d10247bb72c02d85b30c73a73028b2b285c8fe3b085d23290304b0493b746b46a463, 0x4d12482620e11ff5b75110bd17300070f7291530008e86ae13600037336b67e04c0007716c08e27a802400004c0190020031361530247712356ca00300004c0190020031361537596cb00138f6e717602469734a63964235e7a86a06c47688e4, 0x166064f34566404c13637a6806538f11733538e09056bd3ac7b08558dd5bc3728ab73c7a97aa72172d8f58cd7bb7ef04b04902f07b85b7e473a3fe1533b73c346b00e01646a3aa4638844407f181e3a070e2d232e3037db1121fa5c10834eb, 0x6cb6a135e64638b6538f13538e09056ae6bd3ac7b08558dd5bc35173c7a97aa72172d8f56477ef04b04902f07b08385b7e43fe15346b01646a3aa8844eb7f170e1b12044d117300002438f8e27a86386976a06ca3576ce7600037596e76cb380, 0x8e27a86386970026ca3576ce8e76643459116a135e4c77a50033ac7b08558dd73c7a97aa72d7ef04b04902f07b08285b3fe46b46a7f170e1fa2044d117d0008e27a86386976a06ca3576ce76002400338f1730196e83805fb64f66476f345911, 0x38f66467e6e839b1810006e164563a34538865b17d00017317d6a263a45f1730001730028e27a86386976a06ca3576ce7608e75fb64f66476f37937a3459116cb6a135e6493536bd3516503728f017d8f38e018134417d00070f4a3181000173, 0x6c635e6c27681df00037b38367e1b10000036386a079d69718167e39b3726646bd9111af00036a36b6bd1810006ca8e23577a86ce6386971731813da64f8e72940191730001738e27a86386976a06ca35702400317d3536ae6a291136b04c, 0x2ef70332232e5a724900080c86b85471a40a8f38f470a70c8f63b86f340d0a97fe8012fd1d33a43c944102e24800064f67c23123e0008e41df1f838a23e3911f80001ff23167c23e0008b368034823100063664f38a1ff0006c735e7686c31f8, 0x7ec1232bd2ae2845e52560006f32c92fe2503e685589187b8723313076192560006f384b8558783af1633c841f3a52fe6f92101308bb3a38a00a70d841d25000080c8f386b6f38f48f509785470a6fb70c8f681f7c28f78f88f94028fa2482e5, 0x85b85c3ac02f85a7218552e52ef04b00b8cc7b48f509719518c53318c0007991951950008557b03ac6f384b2ef0c31d125025689e8a189f89200b8c58bb4402bd2843af3a541b8062b32108a03a30e310f51925e0006f37b03ac2fe2c925641f, 0x8537c23e62ab2a08f98fa8c132232e61217500072d85a7e425e00002438a7a52498557b03ac69725e7a97aa72181172d85a06708602f85b85c85d41b18c8d24548fe1757f185f1e22084be1750008cc3e78f52421751750002498117a97b072d, 0x4790a526300070f1b21b20003ff13860e2620007991381380007d08b47ec2600006f384b0c38552501d17e486c88a25600069702438a7a56372493ac7b085517546525e6f37fe8017b384b2fd2f20c32567e47c83df6fb86c12f81f3e588a40b, 0x8b37b317412447903e5df0bb2ce2ee52418828f5ef5e727d03e00079a2921880000c337e4345711261ca1b25df03e26348418a1880a51ae47653217426a3f316743b3ef1740002c32da5512d72d546826a00070f1ae1ae000799188188000484, 0x8ae7fc81f2c93e58a83c688a2f57c20f71038533e68f92ab2a08fa8c132232e03e4652e52ef5df1240003ac3df6f384b85586c3e57b08a83c68532a08927fc0c36fb81f7c28f98fa8c188a3e63222628f80ee8aa8ae06c37e4340196e8377680, 0x3e62607c58557b03ac69e3503687ec89162f3af8bd8a42fe2c91238b14403c72bd2848878882b31905e93fb2d71885622620006bc6bd1851880003e63273228b41740006f384b0c38557b03ac37e8b33503686bd6bc0743df6fb7ae89286c8c4, 0x1247e42e52ef1d12503e617426032e2622633076152c62c966c89e8a189f00b8c54402bd2843af3a541b2b326a2106038a03a30d20e35191240004413cb13081739f7ce04e26a0007b03ac6f362f2fe1234412bd2630006f384b0c37e41d1250, 0x1da1de4811ca0006156192e927d0006f384b8557b03ac2c980189e8a189f8923a23b68c52c64402bd2843af3a541b66c2b326a2106038a03a30d20e35192630006f384b0c38557b03ac7a869e36869f37e3774340196e81f835745c3456978b3, 0x8923a23b68c50aa41d3af3a541b3b40aa0008557b03ac6f334569702430726327d1ca2fe80189e8a11312ea4402bd2842b35ff5e72a81ca0007c56f384b0c385507406c41f44189f87a7567ff0133e53c68aa4408000ee0f786e1d31ca403587, 0x2c91232bd2844592623df86c8c48ae43b3e53c62f54260f78535e92a47ae10303e03e00037e8b33ac7b07ec0aa1232842bd6f32c92fe89184b0c37e48bd2e54402622b32ea5e92620007b03ac6f31ca0aa2fe1234412bd1ca0006f384b85589f, 0x6f384b85586c3ac3e53df7b02562607c53c68538158928ae0c38aa1d37d17ae7563af0c21a67af3ad2331ca0007c53226f384b8557b03ac37e8b37a817569e3503686bd6bc07469f3774340196e81f835745c6970241ca7ec8910aa3af2fe, 0x3ac6bc6bd3df6fb7ae89286c8c481f2c93e53c67c21030f78538f82a01ca52526221b1384ff5480d009b41c09b0007b33ac3e57b03c68536bd6bc0f725626014752521b1384ff5480bb0d022344f7cb27e5e626200070f22322300070f21b21b, 0x2fe2c92d70b681a8a52bd2842b35e90b60006f384b0c37b10d01387e41d18557b03ac6bc6bd0133e53c68aa0f785386e4ff8ab6f23a52628a31888a475426300070f83e26200070f6ef13800070f6ec0d00002562601477c56f384b0c38557b0, 0x26002437e8b31751246f384b0c38557b03ac3774340196e87a81f835745c35e69e35036834569703e7c514732809b7e40cf2e51d126388787b8803af4408883fc3fb1901885624ff0b68a10aa2bd2842b37ec30760303e0002564407b03ac6f3, 0x8f98fa70370470509b70886b6f340d08d8548f68f84027c53b27cc3b86bd6bc0a93e20f771a07489e89d89c40782220d4e83cb4298421ae2591303c94813ee1487093f742318847609b00009b70709b00079c70609b00025603e3e603e000256, 0x8f409771a85482e07c08d3df70a6fb70c3e28f60ee81f0f73b87c28f78f88f97cc4028fa7037c53b209b3a404a1fb4417ff03189a3c94094e82108311ae7ba48140f0b603e0006951ea6986991eb0b60008f38f43df24870a70c6fb81f7c28f7, 0x6977ef04b04907c7f144c3fe09b3b746344041e4574547c520828b3eb3f94be14b1e21da66c57e8cd22a4dd0b600070f3d009b00070f86307c00037e8b37a817569e3503686bc6bd3774340196e81f86803566f306c07403e0a98f386b24840d, 0x7aa7ab72180c81172d85a8d10863af3ac7b085b02f06785c0b63a28cc43f3a50977da1613427f31243e731b3262420a74dd5d225403e0004713431658478291240007a980c7b072d85b81185c85d41b3a00673ac02f7ab7213af7aa08685a345, 0x35639b17523e1f800067e68339b6cb75e43275c75a17500017337e0036e18b34343770196e56e81af7a81b11f837c35767e39b03e66463f34503e00037e6e13774340196e867e39b23e6e57a81b11f88b369765a17569e3683506bd6bc03e7a9, 0x18a0005685ef14514500017337e68035665300303e1f88e402490527d8dd2497a517227e7a837c1df17200037e6cb43476f0196e839123e75e27e00080c85a27d0007a346936779e6ba2630006e86e701925400037e67e2c54343770196806e8, 0x11628f1525111eb1c650409315200070f1c61c60001161a450112915b5115db27d1524fb54209428f00026c0931ad50427e00070f09309300026c51127d1b45b726c00070f05f27d0000a30bd5b726c00014526c1200bd13150118219318a561, 0x18a1521286cb76f27e39b20c14526c0008f43ac8ab7bb73a68065326c51123b0bd2921451591450000d45db30128f58a41829200070f28f28f0000bd28f28f0000a20d45a128f00023e75e27e0008553af25400118a19d12915b8f227e5db39b, 0x73028b17200000303e26317337e2541f80245bc8f43ac7b08558dd8ab73c7a97aa72181172d8d125e7bb72c02d7ef04b04902f85b73a7302b23fe1533b73c346b00e01646a3aa46344041e7f17c58fe81e3a03b03fc70e2f42d282881611244e, 0x263a36679d7924691723833746e81f800067e67137636b6ba17200017300337e03e1f825426317237739a37d77f6386a079169736c8e068164f1818558dd39b8f273c7a97aa0ec08a03e00003e1725bc26c8f43ac8dd8ab7a97aa72d72c02d, 0x7a025403e7a68e402477f79168126c7a81b137c3838f21df35f7a529264f69734665544564566d34526c0007aa7a908a0ec29200039a17377f7916817a02547aa7a90036386a069736c64f18139b08a8f20ec26c00003e7a61730240033888c3, 0x1731f800177f26c7918e01f80001f86e18dd26c26c00072d7b07a985b81185c85d8557213af3ac02f85a7aa17300326373c7ef04b04907c44c3b746b46a3aa46344002d4547c52f42d22b228b3f914b5f126c8c336626c00039a173003263, 0x63936736b35e6b12c30002488f38f470a70c6fb81f7c28f78f98fa70380c86b8548f68f84026f38cd3032c659f2a40001737a02541f803e7a68e400379d34c7a81b13836696e567e34537c63964235e3508eb6ab36729400000177f8e079126c, 0x2c346982e79e6ba2c300017326c2488f38f470a70c6fb81f7c28f78f98fa70380c86b8548f68f84026f31f803e7a60240037a02548b32946a22ef32e8f52a466934566b6976381b12c36e52c30002546cb1f803e17300376f27e39b67e37c6ae, 0x7c502d4543a03b03fc70e2f42d28288161122b28fe28b18a44e1521286cb14576f20c27e2ed0001f803e7a617302400379200177c46926377e6e503b7850220192cb36b67e2d92548b31b11af2e90007a13742d900079e6ba2cb00000380c86b, 0x1737a065329425403e7a63833721af6bd6bc8ed03e0001732e97a02542c38557b03ac1f803e7a60240031b13836e567e8dd73c7a97aa72181172d85a8d125e7ef04b04985b02f5bc3fe15342c8d23b73c346b00e01646a3aa46344041e7f381e, 0x3e67e1816e58dd73c7a97aa72181172d85a8d125e7ef04b04985b02f5bc3fe15342c8d23b73c346b00e01646a3aa46344041e7f381e7c502d4543a03b03fc70e2f42d28288161122b28fe28b18a44e1521286cb14576f20c27e03e0002e91f8, 0x6cb7a97aa72181172d85a8d125e7ef04b0492c585b02f5bc3fe15342c8d23b73c346b00e01646a3aa46344041e7f381e7c502d4543a03b03fc70e2f42d28288161122b28fe28b44e1520160002e91f81737a06532942542c38557b03ac024003, 0xaa4402bd2842b33af3a541b7ec3072101306033a38a00d20e35190d20008557b03ac6977a97aa7218110b602f0860673a23a57f310f0e348d0b600038d36b6b379e03e0000030241731f82c33ac7b08552e97a02ed6a003e0196db4328dd73c, 0x2c30001af6bc1f84811f22940006bc6bd0f71f80006bc6bd0741af0001308293fc16418a0008553af2563e62607c57ae3a58a43e14251730002563e62607c56f384b0c38873c68aa1450002563e66f384b8557b03ac89e8a189f8923a23b68c5, 0x2563e62607c584b8553ac2bd2844417ec8913af17318a2e986c1188bd81a4402081e22b35782ed0002563e62607c56f32fe3ac2bd4418558913af7ec14518a1737b084b45906c0133e58da0ee8b20dc4261d302c4114051ea2c32e90006bd294, 0x86b8546f340d08d8f38f470a70c8f63b80a93e271a4078228978953cb41e1d62ee0006973ac7b08550b66f325684b3e62607c50d22fe2c92ed8001237ec41f44187a88b3e53c68154402782f53ad1a619c16c5532ed0001456f36970d22fe, 0x8f470a70c86b8548f66fb81f7c28f840230771a40a2488f78f98fa7037c53b27cc3b80a93e26f340d79e04a2c91fb44161d89a2f52d72bc5bb42925b25b00086b8546f340d08d8f38f470a70c8f63b871a0a92ee8fb89d7ff89a3c941e1d32ee, 0x8437133df3e20a625b00080c86b71a40a8548f38f470a70c8f66fb81f7c28f84022488f78f98fa7037c53b27cc3b80a93e23df6f32ee30733716025b89e89d89c3e740782220d2424298425c759f3c90a12290b12835190b100080c2ee3378f3, 0x4410300007ff0318996ed3fe3ac7cc44b23603040d1d542908e1d33b80300008357ff23745123700080c86b71a40a8548f38f470a70c8f66fb81f7c28f84022488f78f98fa7037c53b20a93e23df89e89d89c20d42946125b7ba4312d70000a9, 0x7c28f78f98f88fa4027037c532e3b205c7161e473205c00080c86b71a40a8548f38f470a70c8f66fb81f7c28f84022488f78f98fa7037c53b27cc3b80a93e26f340d0b12d704a1fb4412792377ba03042f25b05c00081941d7ba05c71f0307fb, 0x68039b37205c76034c6bd6bc8ed90c67c64f3480b100025401600344903e67e39437269f7a539b6537718e42c523e3bf1756e537963669e1df69735035765a45c34535e64b2ed80c8f386b2ee2486f38f48f571a8542ef70a6fb70c40a8f681f, 0x2f42d23a54403aa5f110b0f92af29a52729a0008dd30c31f0006f38f386b2488f48cd8542c670a6fb70c8f681f7c28f78f98f88fa40270330330c30c00070f46730c0006a27876b278535e63975f6cb6838e130100000301644903e67e254653, 0x8a83c630333c8532812b62af7fe8017e42fd2e71d32c81d83af41f7af8b02a35e331f0002f82c65d92af00037501600344903e67e3967a531f7a97aa7ab80c81172d85a73c3ac7b085b07c04902f04b85c02d45446b00e46a7f13b785d2b228b, 0x3df71a2ee73289d1e48fb7ff03189a3c94098312101d31e21fa0177ba42925b07d30532558632600066566d34532000000301644903e67e39c64f6973967a53947a800229a3e03456658656f330c3ac7b085525614584b8a23e62600c30133e5, 0x3280008f38f470a70c86b8548f66fb81f7c28f84027cc6f340d08d3b80a93e271a2ee3267162fe04d89d2d78223053258423c92a22835fc32600086b6f340d08d8542488f38f470a70c6fb81f7c28f78f98fa7038f68f84027c53b23b80a93e2, 0x38264f27a0006f384b1458553e58b21d33a36a22e83a52562603e67c53c67b03587cf1ca0f57ff1237af3250c261727873f14e3ad54d18e0f50003c63e50138553ac6a23596794411197af3af2a31981875e34ff27a0f55220f500085589f3a2, 0x7bc18b0f500018b17118b00070f1711710003ac2b62562603e67c51458556f36977a87a50133e53c68150ee86e3a53282fe0f50f50003e564d8553a510c2562603e67c53c666e6f384b6a28b22e82c80f58bd2783ad18e27a0f500066e63a8b5, 0x31f3208653260f51710006f301600344903e67e3966a239c67c35935867931f64f6977a53947a83ac7b025684b8dd3e62600c34273e07c534566e0f58f77c281f6fb7e41d118b1710133c68530f500066e6f384b0c38556977a86a28660f586c, 0x39c6ca7608e27a50026a23577a83946ce7571713da90c75e76f6506cb6838e17857878ed6bd6b635129a35e6493456648658dd3260b10007a08e26ca3576ce75700301644903e67e3967a53947a836d6a200276039c67c64f359358697679301, 0x3010000030b12636e53792cb82e86b7a301644903e67e12b8e767c35968037e3747600f529a00000301644903e67e05c2d905c0007a627a37e6ca6ce35727a0000b100301644903e67e25405c3726a427a00000301644903e67e0b17a039636d, 0x5c8e290c29a3e034531f25465368039b66467c34805c0007a839639c7a56648b669786531f00027a0030b12636e501644903e29a3793453e029a0000030b12636e501644903e67e12b37929a30125465368039b67c66434829a0003963746a2, 0x5c7607573880016e16838e17857873676bd6b434c35e4fd66734566d6466978656f38dd8f386b2488f48f50b18542ef2db70a6fb70c8f681f7c28f78f98f88fa40270332e31a5a625800070f2580b100000301644903e67e0b112b2636e527a, 0x6398656f330c3ac7b08552561458a23e62600133e58a83c630333c0f78532812b686e3a510c2af7fe8012fd2e72c91d83af1981874ff27a00005c00301644903e67e2543947a52587712c538825800000301644903e67e25439437269f7a57a8, 0x69e2c53768c305c00005c00301644903e67e7a825839639c3742d93017a50026ca76037a39435717164f6ce0017a32cb6976cb27a75f32031f0f53260f500001600344903e67e3966a239c67c35935867964f6977a53947a80023673e0345665, 0x2b28fe28b81e4633a03b070e0c52f42d28288161127c544e3f915227a00076235635d6a22580000164498e28e41df35745c35e00305c4697a02546366970f56e12c538e37c0028d46416673451710008c33660f500001644900303e05c0f58e2, 0x18a1e220c4c23010006cb8c276f6bd27e36f29a0008e201644963669e00305c4697a01716533506802587716e126c9053ac7b08558dd5bc73c7a97aa72181172d8d125e72e7ef04b04902f85b45745444c3fe1533b73c346b00e46a44041e7f3, 0x80c7a97b072d85b81185c85d3b03ac02f7ab7213af85a7aa6978d23b77bb45745473a29723228b30146341447072004931031b4263a92d22dc5da3100007a980c7b072d85b81185c85d41b3ac02f7ab7213af7aa08a0668d139b05a7c53fe, 0x4401182b881a1e220c57a33100086b2562603e67c56f384b3ac7de39b8a18001232fe2c97ec41f44187a88b3e53c68154402782fa3ad1a61a216c55632000039b6977a97aa7ab72180c81106608a3ac7b002f31004b3a23a57f31140e348f310, 0x7162d730733e6053310006f339b69786b3ac25614584b3e63202bd28433189e89f3a20aa4403af3a57ec3072b82101306053a38a00d50e351c0d500086b3ac2bd2562603e67c56f384b0c314539b6972e92fe86c87a4417e43af8801737ec18a, 0x8f78f83313c921034789d1e48fb04a0314098317ba40f1ea2940d50008550a97133e271a4078223cb34700085571a40a85424871370a70c6fb81f7c28f78f98fa7038f68f38f84027c53b27cc3b80a93e26f340d2ee39b02e2832b88fb8951fb, 0x3c94098312107ba40f1ea29427a00001644963669e00305c4698e27a01716533508e41df35745c35e25469737c6a964134527a29a6e539938c23e64b36f6bd3106f306c0d585571a7138540a98f340d40a3df70a6fb70c3e28f60ee81f3b87c2, 0x6fb70c40a8f681f3b87c28f87cc40227a89d8228953477162102d73c93073372832b36030d500080c86b71a40a8542488f38f470a70c6fb81f7c28f78f98fa7038f68f84027c53b27cc3b80a93e23df0ee6f340d06c6bd3a404a1fb4417ff031, 0x7a62663255c02421757a026c8b31710006ca6ce3571750002a23245fc17100000305c4690164498e263669e8e47a06971df25435745c35e1716536803502583480d567e39439b67c1756e565a36834564b2ed0a980c8f386b2ee8f471a85470a, 0x177ba42925b42f3052947a617529a7a026c2c98b31710002e832561729a0002103241fa58629400071370a70c8548f68558f36fb81f7c28f84027cc71a40a3b82ee0a96f36970d57a800305c46989d8228953477162102d78963c9305283171, 0x63865138d31000066966c3452ed00066e66d34529400085571a40a85424871370a70c6fb81f7c28f78f98fa7038f68f38f84027c53b27cc3b80a93e23df6f340d2ee6970d57a800305c4691713a404a1fb4412797ff03189a3c94098311e21d3, 0x8f52ef32e59f3c30000164490d576d7a800305c4697718e47a026c0f52499092547a539433167e8d438c6e53b40000164490d576d7a800305c4697a66371757718e47a026c0f52499092548b339433167e8d438c6e53a6000638310394331000, 0x305c4690163b46ca76075735734c8cd2c630c2543803c37a539433167e6a13cf6e18e03678e17877853b40006ca3570d501638d6393453cf3d065967c7a73598de3cf00090c39a6e53d00006a16cb36776f75e67c3598de6806b20393cf000, 0x3fc3fb1643bd3a60002942ed3032ed0006978557138548f324870a6fb70c8f681f7c28f78f98f88fa4027031712942ed3a63031710002ed0d53a67582942488f36f300305c4693b43d43a600034c8cd2c66a23c33d40003a62488f36f30d57a8, 0x2fe1232c99092bd28445c44135e8916393af1734593a63b40133e53c68497d48b20dc1a63ef4423ad5e32412200234d70230002e82e77a63ef00086b3ac2842bd0c36977a886c8a27e47a62a32e55e33b40002562603e67c56f384b3ac8381a6, 0xaa2fe1232bd4418913af3a62e82208a03fc3fb86c0320320003af6f32fe86b84b1458881a63e58493ad8b22412652c85aa2200007a08b305000017186b2563e62602ed7c56f384b3ac7de6970164490d576d7a83033070506697600aa3458e4, 0x1453ac7de6970d57a800305c4692ed0230506ca17575735717d0327ec3078a189f8923a23b62bd18b26a3c602300086b2562603e67c56f384b3ac2fe2e844141f87a2383e53c68498b22783ad18e8b530700086b2562603e67c56f384b3ac7de, 0x7a800305c46980189e8a189f8923a23b68bb4402bd3af3a52a226a2108a03a310017d29434c2c62845fc51432508f6a22ef32e6185d759f22422400070f08f08f0006ca35717575786b6977a818b8a217d17d00017186b2562603e67c58dd6e1, 0x2562603e67c58dd6e16f384b3ac6977a800305c4697ec2242fe44141f87a2383e53c68498b22783ef3ad18e8b529434c2c929a6a238f3888de2546e534838090c67c2240007ec0d517575776002317186b2562603e66f384b1458dd3ac7de697, 0x18a1730d51757577608dd6e106c6977a800305c4698881a60133e58493ca8da3ad8810ee8b20dc4262653ef41102c2204052941ea34c2842c92c35e35aa0142a323c6a25ba8de1c503c3484c40ee00070f23c23c0000d517575776002317186b, 0x3a60ee8a03fc3fb86c1187e487c8a47bc81a39d4403d517d1ea2a201029473634c2842c97345e372c2e86a232e2ab2ef5d70ee00079901001000070f1461ea00017186b7de2240aa1236f32fe3ac2bd4418913af3a684b2564592603e67c5145, 0x6e517d7a63222248a10aa2bd2842a37ec5fc0230006f32fe2c92e86177ec1232bd2842a35e322400038037923e17d00002317186b2562603e67c56f384b0c31458dd3ac7de6970d57a800305c4697601757572240aa2fe1232bd4418913af173, 0x7217ab7aa6e12c573c5bc7ef04b7f104907c42c1533fe3b73a546b00e46a44041e3aa4574541b74638161122f42d244e8fe28b2b27c53fc15238e8d464d0ee0006970d57a800305c46917186b7de3ac8dd2566e13e62600230ee7a00f5050254, 0x7c53eb0974d78cd66c30123e27e0b676f6e50b600080c3990b60b60003af43f8cc1610973e74d72421520000d57a869701644976d8e490964134545c35e00305c4697a02547710237a980c7b072d85b81185c85d41b3b03a03ac02f25e8d185a, 0x76f0ee0000d500305c4697a02540ee6cb0f50b67a638017d27e6e576f0b60000d502380c7b07a907b7a869701644976d8e490964134500305c4697a025481172d85b85c3ac02f8d185a7217ab7aa6cb0f50500671527ef04b04907c44c3b7463, 0x5c4690b67600d57a869702317586529434c7570ee38f6a200279f6cb0167a73be67e31f1710006ca9128b81520006cb00305c4690b67600d57a869702317586529434c7570162543800ee3887a56a23943cf67e0ee00068034867c90c75e6e5, 0x5c4690b67600d57a869702317586529434c7a980c7b00677573ac02f72d85b85a7217ab7aa0160ee38f79f7a51521051716506e539473c5bc04b04907c2c38cd46b46a4574544df2d228b02b04532b0ee00079c04504500070f4172c3000003, 0x305c4696970237a97aa7ab72180c81172d85a3af3ac7b085b02f85c85d41b0b66ca76017535786507a29406734c0ee6e173c5bc7ef04b7f104907c42c8cd3fe3b744041e4544d71fa4632214b97c51dd3fc32914b5810200216bc020000003, 0x65810500000305c4690d502017575701644902364a3450b60196466ca3576a167e90a64f5fb90c0ee6e16e500c0ee00036776f7876cb7856838e10ee0006604640b60000200d500305c46901644935e4fd38d64667e34590a6640230000d57a8, 0x21d1394a21390005f14695ed2c21c45d857b32a31e1e859c1e80006ca3577600d57a800305c4695741dd3295810212940001750d507a6ca3577607a800305c4694b94d71dd2213295810211710000d517575700305c46938079f2541520003d0, 0x81e3a004b46b0c585a07c4574542b228b46a2f42d23b74407213af5bc42c4637c53fc14b5f138d6a136705c46976034c6bc3038cd44902064a3456460d517570e1fa8d10dc7f181641e00e7db3b044e85d15307a25e17101b29422113a1e8021, 0x6a136705c46976034c6bc3030d51757577877858e134564611270e1fa8d10dc41e00e7db3b044e85d7f115307a25e7a81e851702121d90c3294e96821c42465b31530006ca35701600380c8117a97b072d85b85c3ac02f7aa7ab73c0497ef3fe, 0x1c412058131922113a29e29d49b66116e13900080c8117a97b072d85b85c3ac02f7aa0036e17ab73c0497ef3fe81e0200164493a004b46b0c585a07c4574542b228b46a2f42d23b74407213af5bc42c4637c53fc14b5f138d64a1390e66ca357, 0x7a97b072d85b85c3ac02f7aa6e17ab73c0497ef3fe81e3a004b46b0c585a07c4574542b228b46a2f42d23b74407213af5bc42c4637c53fc14b5f138d64a3456ca3576a10d517570e1fa7f181641e07a25e7607a805c4698cd13915301b2805ed, 0x49e08f4751072165151e800016e11c4b91e800070f17117100079a27315317100023022f6e815300079c02b02902a6e702a0000200164490036e12b228b2f42d25f138d64a05c4693191200bd5ed51e2800de51613a00002001644900380c811, 0x42c3fe3b746b00e46a44041e4574547f13a03b081e46370e0c52f42d228b2b28167c51fa3fc14b5f138d11264a6a134564613966d0b613a02a1711442a71e801a2210c70b05fd5d832a13900002001644951551710b39a7a565338f2210001e8, 0x5c4690164496ca17575735702364a6a13450ee1053677877851525fb76f6cb1398e18dd8e00ee0006e16ca3570d51757577600207a800305c4690164497a97aa7ab72180c81172d85a8d125e07a73c3af3ac7b085b5bc7ef04b04907c02f85c, 0x46b46a41e46332e70e8283035c113a00000305c4690ee02064f1055fb0d53791391390000200164490ee77102364a34566905c0d57a876d8e49096a90034697a06e58ed65376f6b334c6cb6bd26c0188dd1390000f539a2c51050000200d5003, 0x5ed3f914b17100036836f64f1520001397a600305c4690200164490ee77102364a3456697a064f10565334c8f15fb0d57a876d8e49096a96e58ed76f6b66cb2499053ac7b08558dd5bc73c7a97aa72d25e18c72e8cd8f57ef04902f85b3b744c, 0x7a902f25e18c8d245745481172d85b85c3b023244902369f1526b30d57a876d8e49096a929728b85d8557213af7aa1056803591717200494262d22dc5ec1710003b78d17a905c0d57a801644976d0ee8e49096a900346a4404633aa2d22dc165, 0x2493ac2a02ab2815fa18c0001397a60ee77100305c4697a025401602064f13a39967e3947a52498557b07a97aa72181172d25e18c3af85b85c17146b3a90491710001397a60ee77100305c4697a025401602064f13a39967e3947a52497b03ac, 0x39913a0000200164490ee77102364a34566900305c4697a02540d564f1056531397a613a39967e3947a52493ac1716f325684b3e62600c332230332e18c8f78007c22bd81f6fb1e87e489e2ef2e56301390002fe2e84442ef2c66151e8000771, 0x13200000305c4690ee7a025413939b67e02001644977102364a3456690d57a876d8e49096a913a7a71710f56e126c8dd13a0006538ed34c6b617100000305c4690ee7a025413939b67e0d53807a602001644977102364a34524938e8dd6586e5, 0x67e13a38e65334c1718c28ed6583990030006b36bd36f17100013a7a980c7b072d85b8117ab7aa00305c4690ee7a025413939b67e02001644977102364a3450d576d8e49093806407a86416696a97a57a71321710490f573c6e113a00070f132, 0x38f7a500238c6523458f039c0236dc90c7a02d90014696cb34a76f65a0160006dc75e0230007716be7581750200000036df6800190024323636cb07301600000301644905c4690d57a876d0200ee7718e47a002390925464a6a934566913939b, 0x1602405c6df2540190024326cb0731760160000160240036e638f7a500265205c7a137e0d57a663a38a79d6dc37b39c8f005c00002438f7a137e63a79d7a863669e3500d500001602438f0020036e68e290c8e96dc05c0000036e6449016020, 0x6a22cb34c0d500000302400265201605c7a80196a04d29113663766ba05c0000160038e263669e8e434f1df35b0738b38c335005c0000240160033886e46e307338b90c8e401963669e1df34f35b0240000036e36e401637937a7a6019000003, 0x6523450167a07a137e63a79d0ee46934a35b6488ef35e1390007a12d97a436c6510ee0000030240026523457a501625405c3910236dc39a38a6e46cb76f65a34a0d58e20f58b38c346935305c0000030240026523456690167a837a6a091163a, 0x17505c00c4c71390236dc76f39a65a13900079f39c7706a565136c1390006ca05c36679269590e35705c0006ca6a291205c67c3823800d505c0006e86e737f0d50001d700f35705c00000302400205c1398e28e90d56dc02400005c003024002, 0x6e335b0f58c346936c0020000244490200160030193887a50026520ee2543948f02df6dc3807a617537701900000302444902001601938800265234576d7a81398e47a00ee90946964134a0ee0000030244490200160193880026523456cb7a8]
private def sub_c_0_5 : List Nat := [0x3a37ec41f87a25a3e53c63ad8b21a619c16c2c855313a0007b08551458a11391390008a51d31390006e46e339968368435b6953570ee3ea6410ee00068368434a0ee0000190244498e28e41df3576366970160037a50023946528f03452df641, 0x35e63669701600238e65139400302038800177f7910ee64b69e6e33696e43682fe2f627a3ac85525614584b3e62607c513a2bd2b42e944186c87a7ec3af1738bd18a11844081a2832081e25781750002562603e67c56f384b8557b02fe139123, 0x6f306c17580117686b40d89d0bf85408c08d34770a70c8f63b81ec20e4cc06c00089e6f33ac7b085525614584b89f8920aa3288a13e62604403af7ec3383a52bd2b42831302106038a03a30c710f5191760006f30244490198e28e41df35745c, 0x7f310f0e348d0020007a980c7b072d85b81185c85d41b3ac02f7aa0860667ab7ef7f13fe2081e24be0730000244490198e28e41df35745c35e25463669701600238e65139400302038800177f7910ee64b65269e6e33696e436807336367917a, 0x240020020004490020020000200198e263669e00238f7a137e35063a0020000244490198e28e41df35745c35e63669702001600325400238e3886510016e46e377f3947910ee64b06c7a97aa7ab72180c8110730660863a23ac7b03a502f, 0x2076e6ce6cd02438f06c08c79235936d6a217500069b69a00208c00069590e00206c0006ce6cd3580240007a07a101679269501900267167f2d917202000069542b0020190007717a07927a300177c6956cb77e00203b67278536e759022016, 0x6dc37824900039c67c6957927a06ca36d34e3466746bd6b569a39436568e68736e3786dc2210007716cc6ca9091e80006ce38676e7926e576f17a18c6de1df38017a00064f75e90b76f6e51df0006538f135563d18c00079f17575e67c17a000, 0xe348f27300080c7a97b072d85b81185c85d35426c41430127300046e46f7da26c00000264d36238d68f65237f2540000022498f065166e3542490006957927a06ca39c67c22164c39424936468737137837f6dc24900067c69a68e36537f687, 0x27a86b7de3ac25684b8910aa3e63af2fe8a48b22fb1237c586c1ca2c87ff2b93a63c63d75eb8491a62123ad5b227527a00070f2122120008557133a48b927a0003547a97aa7ab80c81172d8d106608a3ac7b085b02f85c3a02730dc3a57f3114, 0x26033c28028b89e89f3288a14403af3a57ff2b92832101306053a38a00c711451c2800008b28bf28b00027386b2562603e633c7c56f384b3543df8927fc7ae7d186c8ae2fb41f3c67cf2c825a73f61f3ad14e1a25562800002736f33547ec7d0, 0x7ec81a12320c1e27ff2b928357a27a0008557130a93e22800002736f327a28085571a7138548f324840a70a6fb70c8b97fc8f62c38ce2f82f389581f4417c28998f78f94028fa8c133c3355a827a00027a2736f335486b7de3ac25614584b3e6, 0x36d37838d6866b636434d67529400069579236d6a237d7a06ca34e3546b563d38c3d266237f27a37868568634628b0003546e36dd6dc2736f327a28086b7de3ac25614584b3e53e62600c386c87a87c7c57e43af4401d14253d53a58c5404118, 0x75e75975a75c29d00039c39b0d528b00000269579236d24925439c67c28b34e3466b539438c67d25400064c39438c65028b0002490026957927a06ca36d25428b66d64c3d238c37565036f67c2946e36dc6cb37f67b7592540006957927a06ca, 0x3d71a68152123ad5b02701760006f335439a28086b3ac25614584b1763e53e62600c32f613a86c87a87c7c57ff2b47e43af1734401d142511828381a2081e25782d900000267d36168729e3782d20006e66e439a6cb29d29e00067e35728b687, 0x7037c53b27cc3df0ff3b80a90796f32fe3a41fb4417ff0313c94092108317ba40f2e91f92ed0006bd6bc1af1f20f74842e90002d96f335439a86b3ac25614584b1763e62602f613a2fe8b27c57ff2b41d32c84413a35e98910c12833af8bd3c6, 0xb02f3a57f310f0e348d2d200035439a2d917685571a7138540a98f32ee40a70a6fb70c8f63b881f7c28f87cc2ed89d8223478952107163c92d72b328330533760330100085571a40a85471370a70c8f68f36fb81f7c28f84022488f78f98fa, 0x34436169a3290006e66e537831f00025439a2d266e31964c8f065039425400066d66e3683d237636965336d6bb6b934d31900039a00269579236d6a27a06ca34e3546b565139438563d2d23017a97aa7ab72180c81172d0730660863ac7b085b, 0x3543997a97aa7ab72180c81172d0730660863ac7b085b00b02f3a57f310f0e348d0730000026957927a06ca36d6e16876cb36232a32b00035b3576d76b632964d8f034a91128b39436175e68e67d3683d265a75a75c32a00069535563d638, 0x35439986b25614584b35e3b41d32f513a7ff3be3a33be00086b2563b435e3e626033c7c530f1453ac7de0c10133e53c685386e1192b628a8a460c1ca3be0003e626033c30f6f37fe2f82d16283b40003e626033c30f6f380189e2f82d162835e, 0x736f33543990a98f386b2ee40d8f48542802ed08d70a70c8f63b889d8223478950152107163c92d72b32833053376033cf0000736f36957927a06ca36d69a3be8552802ed8f324889e89c2c324c2f82d15b63be00070f24c24c0000736f3, 0x791f92032030002033b91094852030000736f33d02fe84b0c38557b03ac35439980013a1238ab2f57ec7fe8af41f4417458b123413a0000736f384b1452568557b035439989e89f3288a14403af3a57ff2b32831302108a03a310f0e35193d0, 0x7b03ac0797ff4417ec8913af1733a618a4591187df8498da3e53c63ca0ff8850114260dc1a61d302c3ad4114053ea3ca0006e10016f389e2fe1f93782036526e46e36d71bb3992f538a27066963669e6960593685b02e924134c66d3ea0000ff, 0x24938c6b564c34e2490000026957927a06ca6cd25431f36d3683193996b535465139c39475e32b37876f65f6cb3d26490733be34668d37f3cf2561453d013a7ff3ca81a2102081d31e24402b32835783be0006f32fe2563e62607c584b145855, 0x2fb61f7ec1237ff2842b95eb3ea00039c3956dc3cf0006957927a06ca65168739c3953786dc3be0003556957927a06ca38c65139c38532968737137837f6dc25400069579236d34e6b538c6512212210000026957927a06cd6ca36d25431f3be, 0x6b56373623be7a737b63d3cf68f37f6dc36f3ef7a97ab72180c81172d85a3ac7b085b02f06708b85c40b8cc7ef04b07c44c4213eb7c52210008cd2c34df40b0006f330c3ac7b02563e626030333c3ea80189e2c62f861e3ef0006f33552c92fe, 0x3ef2f87e486c1ca3d72812b66043ef00030c2563e626033c7c53036f384b1457b03ac61e1d33a30c10133e53c68532812b65d93ef00030c2563e626033c3036f339935580189e0d22c62f861e0d200035500269579236d6a27a06ca2212546d7, 0x2e40003e641e1652333ad1a63fc3fb16441941c0002563e62607c56f32fe4417ec1458558913af18a84b0c30793996513852f82e47fe7e45e31d32f53df86c5e93e529b0ff8344054112e91f92e400030c2563e626033c3036f384b0c38553ac, 0x7f144c3fe3b746a09b41e4637c533c2083033eb4be8cd2c34184dd28f5a10a01b404548642c0003556f330c3ac7b085525684b3e62600c330333c0d22c92fe3ef13a7ff2844418913af3a62e45d92b673e4564441ca7458bd72c41c7343d1736, 0x3af3ac7b085b66102f06785c3a03b042c00b43f8cc3a574c1618cd2c37f342d1701a03e753c00d43700070f00d00d00016a17065617000070f81d42d0007a980c7b072d85b81185c85d41b3a03ac02f7aa08625e85a7217ab3997ef04b04907c, 0x7b085b3d202f85c6523a03b037f68d43e00b43f8cc3a574c1618cd2c37f342d1701a03e753c00d1700007aa7a906d80c7b072d85b81185c85d41b3ac02f0867ab3997ef7f13fe2081eb4c843e0003993557a97aa7ab72180c81172d85a8d1073, 0x6513946d73623be29e0000026957927a06ca31f39a2d232b65165037839429e6d736222100035500269579236d6a27a06ca2213683996b532b65137839c38539475e32963d76f3446cb69a2e47a97aa7ab72180c81172d85a8d10734373af3ac, 0x2e40003556e36dc27a2e47a97aa7ab72180c8cf8b708a3ac7b08d23b77ef04902f06744c46340b7c53eb27a0006f330c3ac7b02563e626030333c3353ea80189e2f32c661c2e400000269579236d6d76b536238d36f3cf6dc68f4152d2000002, 0x26957927a06ca6cd69e24935517022127a65067d34668537137837f6dd1700003551702210026957927a06ca31f36d6a229e37d63d34469a2d239432968f37f27a3786e16853462e48b86f330c8bc84b2c96008c027a0003462e48b7292, 0x6e56e638924900069579236d6a27a06ca67c1d73596ce67669a34636463763c22131f65039467e68f37f6dc37838d03e6e165929464d8b86f330c8bc84b2c96008c022100069579236d6a27a06ca25438c66e66d67e68734d3786b63cf221, 0x65e35486503218b0003268551450327ec30789f8923288bb3b63af3a580618b8a00320006957927a06ca31f6ce6e636d6a238735563d3446768ed6b62493106d639465086530c3ac7b08551458a20320133e58a83c67ec85386e3073a5328254, 0x1e28318987ba42940f25b1f907d30532558627a0000736f335439980189e3d00bf0a98f386b2ee40d89d89c70a70c1b585408d8223478843b80152107163c92d72b328330533760325400070f1b51b500069579236d6a23877a06ca31f6ce254, 0x4418558913af3a62563e62607c584b3543993df86c8ae1ca3c68492f52c83d71a65e33ad2122705b02940006f32fe3543870a98f386b2ee40d3a48f471a85428008d41f4413df70a6fb70c8f63b87ff03189989a81f8003c94094027c22101d3, 0x3af41f82a1652d20006f33ef2c929e00039990b3876ca35407363d6f32542e82fe27a3ac7b085525614584b13a3e62600c37ff2a37c54417ec8913af1733a618a2948bd7bc8b14401182b328381a2081e25782940000737b06f32542fe13a7ff, 0x6f384b0c37e41d12563e62607c51458557b03ac2fe2e80793993873af17341f8bd8a42d27ec8b14403d53c71238881182b31647ff2a34593fb81a46284812c2087b373642673426472c2e428121266e66d4d70652e40005e35781bf2e4000, 0x8557b03ac2fe3996510797b17e40d01d11382e48913f187a7eb0133e53c68b18727562382bb7438532f57542786f23ad26219c18d1500592c966e06530716b2e40000ff0e24723070001a655316c0c015013356c6045d91d0150000799133133, 0x34d0656b636210c48706b07e4ad4a91660ae0007991661660007b06f33ac6fa70a70c85284b86c6fb81f7c270083c3c68a91d37cf88a3e56f88492fe3af41f1a67ec8347af87f8b03ad43b7500111bb3260002563e626033c7c56f384b0c3145, 0x39965139429e66d66e90b6ca0796f33ac85525684b2e43e62603df7ae7d186c8ae1ca33c3e57cf3263d70ff0ae2b60ae0002f52563e62607c53c63e56f384b0c31458552fe3796373996a200269525a87273f3ad19c1500592c90ae31966e162, 0x8528ae8b187b8a441f3e98833c73e616532b0007fe6f32fe84b04b0a98433a40bf08d41f44170a70c3e22bc7ff0318991d14423c94093b87ba2100c440f2e40006f37137de04b8438bd3e41500000026957927a036d6a237a18b29437963c637, 0x1d18433ac6fa81a39d1502e48b187b3af1a61a78861461460006f32fe0797fe2e40c340d8ae32b1d13ac7b08528b187b41f3e98848837ec1648853e61234621654597b33fb42618d3be2642e400006524016b49b3be0007fe6f32fe0c340d1d1, 0x7906516b3073d12143db4197ba45e7b34283be26429e00000269579236d6a237a18b3797a02946373996513946f363c90b6ca2fe29e66e66d0ae0a986b40d3a414685408d4413df70a70c8f63b87ff2e43c91d30ae0006f37137de04b0c37e4, 0x40d89d89c7c23e285408408d8223473ae88420d8f80ff0e23b80152057164294878964bc09c2661a84d60ae00070f1a81a80006f38010bf89f7138bb3af3b67b03ac6fa88241b3a23a51308a084b2103a30a789e72541d8894243fc3fb18d3d5, 0x8d8223473ae88420d8f80ff0e23b80152057164294878964bc09c2661a84d609c0000026957927a036d6a237a18b90b6ca0796f337929463c6373996513940ae80189e0d231966e66d16234d29e0656b63df70a6fb70c89281f1d10a98f386b, 0x32b25a73f7543ad19c4ad1781664ef07e00089e8bd64966e32632b0006f32fe0a986b24840d3a40bf85408d4413df70a70c8f63b87ff2e43c91d30d20000650796f380189e29e3df70a6fb70c89281f1d10a98f386b40d89d89c7c23e2854084, 0xd284b07e2e48af14632b07e0006f37137de04b0c37e41d18430137df0c187b3a539f8a442572532b00066e0d22563e62607c56f384b1458557b03ac0650796373990026951d33a30c10133e53c60ff0e285386e4898ab3a510c48706b07e3b9, 0x7bf72d7b07ea81141372b3ac02f7aa04b04986346b46a3aa02d4542e62c72822a15e33cf00035569631966e3d20e64ef1690c04fe50a0f30ae0000026957927a036d6a237a18b37929463c63790b6ca6f30ae35569631966e16234d34a6b609c, 0x85704b0493d07c300e3d63d000080c7a97bf72d7b07ea81141372b3b03ac02f7217ab3af3df3d03a23a93a58121b83db8564062a12327202824262c72e65e33ea00080c7b03ac7217ab3af7aa7a904b0493cf3b744014d14b3f93d000080c7a9, 0x81185c85d41b3a03ac02f7ab7213af85a7aa6957927a090b6ca36d7ef04b04907c7f144c3fe3b700e4634548fe3a57c520810b3f91980ae3d634432906769a42c43e68d0ae00066e66d3d03d60007a97aa7bf80c3ac7b081172d7ea02f4133ea, 0x69630666e07e0007a97bf80c72d7b07ea81141372b41b3b03ac02f7ab7213af8573a243f3a93a58121b87da05a8568173db4064704147203062a12822323234262c72e65d630600080c7b07217ab7a93d62420674d72420007a980c7b072d85b, 0x26957927a06ca07e38f6cc6be90976d07e00000269579236d6a217007e38207e00000269579236d6a21703877a06ca22137a18b90b37929463763c07e7a97ab72180c81172d85a8d13af3ac7b085b02f07b85c0ae43f8cc1613e7266242355, 0x2480bf8f50b18542ef2db70a6fb70c8f681f7c28f78f98f88fa40270331a32e5a618b0006ca3ec37f28b6528f01700006800026957927917816e16ca38737a6e33786ce1d767c3808e74fd6396a110d3f036767667535034a6668650320ae000, 0x68038e0ae69a7917816e16ca3786ce8e83863808f06e84fd6a110d36737335067566636134e2217e42ef2db62d89e2e72fd1508bd0c125a3c63ad18e8b529400018b2563e626032e31a6f384b8553ac86c1ca3d72962ab6102210006f38f386b, 0x6e16ca1703786ce3806e84fd6a13672946762940000026953bf35d69068038e1706e16ca3786ce3806e84fd6a136779279178110d3860ae2948e88f037335067566634a86529400000269579218b2563e62607c532e31a6f384b0c38553bf35d, 0xd537837f6e36e46523798f03946373540732546566f32fe1762d985571a7138540a92ee3a440a3df70a6fb70c8f63b841f44181f7ff03189a7c28003c98312102081d31e27ba89840f4293cc07d30533758c3cc00000269535d68038e6903bf, 0x8557b03ac8533e587a8883af40b0006f32db2ef18b2563e626032e31a3ac2962ab5de40a0003542563e62607c56f384b8553ac3863df8928ae7d186c1ca2fe2e73c63d78ab22025a3ad18e8b52200006763ea3ef0006e13ec6ae3673ea0006e1, 0xad1be4ed50712542c00018b2563e62607c56f384b0c31458553863542207e41d140a80072c7ff73073473e8092a228342c01387a8803af41c8884041ea3a30e31005142200002563e62607c573740b3fc3fb4197387ba42c0006f384b145256, 0x2fd3263df7ae86c1ca12f8913e586e4410d97ff4204037ba0c43f62200002563e62607c56f384b0c31458558f78007c27ff81f73e4566fb7cb7e472c1d12ef73480942c0133c487a8803af41c88841f4003fc1ea1d419916b3a37ba54f10045e, 0x49744300080c8117a97b072d85b85c3ac02f25e85a7217ab04b2ef2db00b8cc7b48f50b11951845324370007991841840008d22962ab07c2ef2db5f642c0006f318b85525614584b3e62600c37c522065564734c42c40a4657fe8017e47b31d3, 0x8f50b15d32200000026957924377a980c7b072d85b81185c85d41b3b03ac02f7ab7213af7aa07a25e85a3863bf6e100b43f3a98cc3e78123a57b47ee8f50b12717f342d1d61951841000a74265472f43724435322d05f15b52192d000003c0b4, 0x78169a69068038e0ae2943cc3ec6ce35867c90b3ef8e83698f010d3623953896e83942207a97aa7ab72180c81172d85a8d125e3af3ac7b085b02f85c3b085d41b42c7bb4574548fe73a2322b24373b72d07ef04985f46341e1b733416531a3eb, 0x33400039438c6512d000076d6957927918e477f9096cb0f58b38cb45c4322313562586cf3506732946b38ed36e17d6e82310006cb4323902496e817d29400000269579279122077177f3bf22000076d07e0026957927916ca9096cc3bf35d6e1, 0xae65363a37a6e33786ce1d703267c6663800ae0003863548650320320006e16ca0026957923553343cc42c63d37a34c3446e30ae67637838d3676a10ae0008f165363d35542c00063a6a234c35563d3cc0006e13873866c86d00d53782d06e4, 0x8552f32c61d15d82b173e4561ca2b805d72c87a8807343af41e80922a41c5a040460508f51c0d405d00027a3b189d4430006ca6957923863cc1d742c36691267c0328e705c00c4643806666504156b235538c36e6516b63953340006ca0026e1, 0x10986e13d7af4030d92034203f67ba2120003ac8ab2562603e67c57ff2a35e352821213313d22353613d00079913d13d0002736f36514433ac8553207ff2a328405d7fe8012fd2c82e85e305d0002563e62603353037c53ac2847ff6f384b0c3, 0x22312387213d8bd1ca13d0008551453e52562603e67c53c63ac0137b085386e3a56f384b7ec41f29a25a73f14e3ad5561a22230002562603e67c56f384b0c31458556376d66d74657fe8017e47b31d32fd2c82e83df7ae86c1ca12f3e53d70ff, 0x2fe01145922326444300026b3b91964a422300025685587a3e66f384b14500b0aa3a57ec3252105fc3a30c811451c0c80006372732562603e67c56f384b1458557b03ac6d66d73b907989e1d32fd2fa2c82e83a30c10133e53c60ff109853499, 0x2d72b828330533e60505d0006372736f36d66d77b085525684b3e60c32121d113d44041e1ca4438a11232fe8b17ec87a41f13d0006372732562603e67c56f384b8557b03ac3b90797ff2a32b82832333ad1483c63fc3fb87a18d1963af4b30c8, 0x6f30a986b40d89d3c985408d3472113b821021100035934669a13d0000022d06d763736205d39b67c35934669a05d0006376d731068f37f6dc2736f305d13d0a986b2ee24840d27a0bf85408d89d70a70c8f63b88223478950152107163c9, 0x28357a27a0008553af2732563e62607c56f384b2fe3e53c68498b21a62fa2c83ad2752415b244300028b2736f380021127a2fe3ac7b085525684b1397b81233a37ec41f87a25a3e53c63ad8b216c1a21a62fa2c85562120002117b08558a1211, 0xc800027389e7ff3ac7b08552561450aa32889f2a33e64407ec26a4453b62b82833c60c80c80007b87c57bb3d873a44500028b2732127ff6f327a2fe7b085525614584b4413e62607ec8917c53af1733a618a44386c11887c81a4401e220c2b8, 0x32889f8923e67ec3a539f3b644526a4253c68c766e66d29e13d0006f369579236640d89d1793b167666e66d34d09c6b613d00013d67c28b2736f32127ff27a8010c80a986b2ee40d0bf89d89c3e208d0153df3ae20d2b828320f2d730533e605, 0x6b642033110c7b36dc4873f51a208016b4ab2240003032242240006f37ff13d2fe4413a43ac8912a327a2842c94454450002e82fe5e34450001736f384b85566e66d2120133e52e48a432627a00086c11814621200013d3ac7b08552561450aa, 0x2240000740f71f24844480006f32112fe8000790d50c86373946957923663ac7b085525614584b1398ab7b81233e62603a37ec32541f3f187a25a7547df3e53c675686e3ad0ff0ab4031a622466e66d0653320e20c46906764893f637f34d7ba, 0xd50c86373946516957923666f30794458002112fe2240a98f386b24840d0bf3a43e23c98ab85408d3df70a6fb70c41f4411d54023b83fd0ff81f03189a1d32106767c24098312bc7ba42946d40f25b1f907d4486b633165d0d266d2c930329a, 0x3447ab7213af8d17aa7923660d504985f46b46346a3aa88444033b1652e63eb3f98ce8cd14b0a36dc38d03e6b62972dc5f503e0007a980c7b072d85b81185c85d41b1b73ac02f7f17ef85a7217ab7aa20c08a2924c24df4221d90a350e0a3000, 0x2203cc3346ce0d563d05d0c86373946512247a97ab72180c81172d85a3d68cf3ac7b085b3293448d206702f07b85c68f69a6764548fe37f03e8cc3e726624205d0007a980c3ac7b002f6518cf8d24574542a185a7bb73a72d85b81185c85d3b7, 0x6dc06b0801a24af1781684ef08000035435566e6963d264c0d57a97aa7ab72180c81172d8d13063af3ac7b085b7ef04904b02f85c3fe3b73a081e46310b0e61653f91984ef1690c04ff5080f60e150b0a300000207e2316ca69579242c366912, 0x5d35569635466e64c63c34a3948f038c0a308021113d7ff05d00066e0650796f300264c39468f37f8f06957923660d22fe3ac85525684b27a3e62608913f187a3327c54410133e53c66762380ff0e20ab34d7544898196b673f3ad10c38d487, 0xc800035434634e6866b52d00ae0006ca39a29d36232a0a300007e00276d2202316ca9090ae6cc05d05d00000207e2316ca2206957923346ce0d505d38763a6a26c83553662d031f05d00000207e2316ca2203346ce0d56957923cc42c366912, 0x2d730533e6050c80002732117ff89e6f37b085525614584b0aa3283e62604407ec3a57c52832b826a2103c63a30e311451c0c80000d500267b68537f0ae66766d0c83d26dc36f0ae0000020ae64c66d3943d28f03757a738d6866b636434d675, 0x2603e67c56f384b0c38553ac2fe4657fe7e47b32c82fa7ae86c7cf1ca12f3e53d786681544327873f3ad16c1a25560f60006f30a986b2480bf3e22ed0e30002736f38012117ff0c80a986b2ee40d0bf89d89c3e208d0153df3ae20d2832b820f, 0x3c68538668154432783ad16c1a61a25560ae0002732562603e68557b06f30c82fe13d7ff1237ec41f87a75613d0002732563e61ca6f30c80f684b0c31d11458557b02fe4417ec8911231738bd2d22832b88b111881a20c1e257a13d000273256, 0x2c90e33ac8552560f613d3203e62602f37ff28430333573e5d82b10f60006cb6ca0d50026957926533660a30ae37875937f6676dc28b36f3d269666d2736f30c82fe0e33ac7b085525614584b3e62600c37c513d4401d32c82fa3a30c10133e5, 0x85525684b3e62600c33033351681ca7e42f361c8c68bd8c775616c0002563e62607c53353036f384b1457b03ac4401d33a30c10133e53c68532812b16021680003506a23556ca69534e6b53942d065131f39a37d63d34469a34667c2730c86f3, 0x37f16c7a97aa7ab72180c81172d85a8cf08a3af3ac7b085b8d206702f85c4548fe03e85d8cc3e73a241b8ce8cd3a57b44df13019f16a27553916c00031f6f316c80189e2f32c617825689d3b116c0003e626030333561c1780006f331f2c90e3, 0x6cb0a38ce19a67c34869a69036437f6dc37819f68763d7a716a53920f00035b37c68719f0006ca0d58f168042c31f63c35c1b117800000205d69e6cd6ca07e0d50ae0f63506a23556cb69528b36f6516bc6b538c31f0a337d63d32934468f69a, 0xf61780a367c34869037f6dc37819f63d69a36468720f8f33ac7b87bb8088f772a7c281f6fb73a7c54214358cf25620f0000ae3556ca6cb3500026956a20d50f61780a367c34869037f6dc37819f63d8cd20f20f0000026ca0d50ae0f6350355, 0x6702f85c47103e3a074f3e77f30a720f0008ce19a6f32242562482f323123100070f23123100016a23f2c652c2310003e62607c52240008f33ac7b87bb8088f772a7c281f6fb73a7c54218cf2563e62200000ae3556ca6cb3500026956a20d5, 0x80c81172d25e85c22023100070f7e92200006ca07e05d6cd0d569e6cb0ae3500026956a20f61780a316c67c34869037f6dc69a36437868738d6d739435519f63d67620f2202317a97ab72180c81172d8d18cf3af3ac7b07c83b71a714d165, 0x70c8f67ff89a3b83c95af1d327a00005d69e6cd6cb07e0ae3500026956a26ca0d50f61780a316c67c34869037f6dc69a3643786877a735519f63d20f3fc2316f324286b40d85408d3b220f0003fc2316f385584b3c60c386c8c77e48c62f3242, 0x27a3ac85525614584b3e62600c330333528301340b2812b129a6027e41ca29a0006e16d764d6b636b6a079438c64a6e53553352f32b18c38c863d29a00088887a3af2830006f30a98f386b24840d3b18f48ce8cd71a8542f32c608d89d8fb70a, 0x3502d06b50a30006ca07e05d6cd0d569e0026956cb0ae3553506a20f616c1780a367c34869a69067636437f6dc37819f68763d38d7a76d76b665939434d20f29a7a97aa7ab72180c72d85a25e2313af7b02203b042d0673a503e00b03e0006f3, 0x2603e630332e6f384b1458553ac2830133e540b2ab28186e5fe3a51ca7563288a40f600007330107300036d68038b36969e0ae00069e6be3683bf6e40a30006ca07e05d6cd0d569e03e6e13786e36e43680a36533193693546b52d003e000355, 0x497f13fe3b746b46a41e3aa2082e64be1bf1a85aa4dd25d03e0003af43f8cc1618cd3e74dd2711780006f30f68f32480e38f58cd2ef2c689e89c5ac16c0006f385525684b3e62602240c332e3030f63c687a86c87c7e42ef2c66180f6000256, 0x69e03e77f8b38cb35025803e00005d69e07e0026957926ca6cd6be0d503e3bf35d6e169068037837f38e6e36e46520a30ae3d28f066969639469f38307331916c7a97aa7ab72180c72d85a8d125e2310863ac7b022085d06702f41b1787ef04b, 0x8e46ce0ae0006ca6cf3560a30006cb00269505d35d03e66b6696362586a23d26ca38735963d34a3a734d6b607307e36f6e86de9123d307300064f75e37a76f6e507e0001526e86e741539538c67e07300077163405d00000269579279107e05d, 0x8f78f98fa70380c86b8548f68f84026f325830f2d124c0b12db31a5a21f60006690026ca63d0d534a6a167534d1bf0000a39090d58e46ce17800003e63615216c64f3993798f069f39416c00038039b69f8f038c16c0001f66de3800a390931f, 0xe60dc1174cd7ef04b07c4511ef09b4542822b75031de25d00072d7b07a985b23185d41b3b08557213af3ac02f8d18117aa6e804972087d85743f3a23a914d16583c3db34233f41402d2322b742641291620f0002488f38f470a70c6fb81f7c2, 0x4593a643a43c4267b32c88bd2e786c1ca3d75f53c621f1a60143ad30100070f21f21f0008558913af7ec6f384b2568854623f81642c80008557b03ac3866e83767a97aa72172d85a8d123102f85b07607a3a085d41b20f00e81a7f381e1fa00b, 0x2db1ca6212fe2113287ff2992a23a526a60f2103c60cd3a35260f83290002562242606f384b14585538689e2dd2fd2e71d341f62c3a387a15525a3c63ad1a61861550002562243e66f384b8557b03ac3863767ec8910aa1233af2fe2de7ff299, 0x950950008557b03ac6e866b6697a97aa72181172d8d123102f85b3af3b085d13241b87d04972014d16583c43f3a945641402d34233f2322b742641291632a0007921f62562603e630f31a2246f384b1458557b03ac3863763011557fe4402d1, 0x4267b32c88bd2e77d186c1ca5f51153c63a873e28716e5ed6064751c312a3343cc00014315c56f3340007921f62562603e630f31a6f33ac38637680189e2110aa3288922d12db44041e7ff2997ec6205da2a260f2180cd5a252609533200070f, 0x3322de2fe3cc80013912329628a3a37ec5da41f2d187a25a7567fe3c63d63ad6062e71a618e1c35635900a532a00070f86f3d60006f32fe2de2562607923e631a84b0c32241450890658557b03ac3863767ff2994418913af1734593a643a43c, 0x7921f62562603e630f31a6f32fe8553ac41f4416213f187a7567ff2863e53a844080011751b2e729628a29c2a96065f42cf2a900079a29c29c0007921f68557b03ac38634405d35d6e841537666b66932a6f325614584b3e62602240c331a30f, 0x66b66925d32932a2a925d0007921f68557b03ac38634405d35d4153766696f325614584b3323e62602240c32de2fe31a30f2a97ec8911233af7ff2994593a618a43a43c4267b32c88bd2e786c1ca3d75f528a21f5da6065ba1c31ae57b2a9000, 0x8bd5f586c1ca3d721f2875ba6065da1ae1c357b21f0006f32fe2562603e630f79231a84b0c32241458553ac38641f4416213f187a7ff2382d13c68497568007fe7e480627829628a2e77cf3ad60673f18e1c35635900a52a90007921f66e8344, 0x7f381e1fa0db00b0dc4cd4407ef04b07c26c4514141ae09b4542827c54e91de3f922257414b25d0007921f68557b03ac3863766f325614584b3293e62602240c333231a30f2fe2de2a97ec8911233af7ff2994593a618a43a43c4267b32c82e7, 0x81e1fa0db00b0dc4cd4407ef04b07c26c4514141ae09b4542827c54e91de3f922257414b09b0006e839534405d35d3566c97921f68557b03ac38637666b66925d21f7a97aa72181172d85a8d123120f02f85b07607a3af3a03b085d00e41b81a, 0x7923e631a2246f384b8557b03ac3863767ec8913010aa1233af2fe2de7ff2994593a643a43c4267b32c82e78bd5f586c1ca3d72876061de0008557b03ac3863767a97aa72181172d85a8d123120f02f85b07607a3af3a03b085d00e41b81a7f3, 0x2227fe4402d12db1ca6202872113287ff2992a23a526a60f2103c60cd3a35260f80730002563e64401ca6f384b0c37fe2208552fe8b141f87a2870002562603e631a1458553ac37689e2fd81715541f7ff28e87a800756296606222000256260, 0x6367926cb07336d79f6a23d264f07e3680730006cb00269534405d35d03e66b66963676d79207336624b3760ae16c6e841538c8f039517838637964f1bf8e41f63569093ac7b08556c96a925d05736109b6f325614584b3e626022431a30f1de, 0x2562246f384b14585538709b89e2fd2e71d341f3a387a25a3c63ad1a618e18609b0002562242603e66f384b1458557b03753874402871ca2110aa3287ff2982a23253a526a60f2103c60cc3a352610009b00000269534405d35d03e66b669, 0x2a90002a980c0182a90006e166906508525d0a98f38f43e23df0e210e28e2a900079b48c28e0000856f33ac7b085525684b22409b7ec8910aa1233af2fe4590ae41e8852c83fc3fb7b319b42622226f25d00006524016b49d2220003268bd0ae, 0x35d07377f6546ca2a936d3763691786e46de31f2cf38763d34a67534d6a124938d6d68f039407300000269579279177f6ca6e46de31f6c924938d6d68f03942cf00003e63676d00269516c3791781780006ca6696a23d237a3686e431f6ce2a9, 0x269579279177f6ca6e103e63664f6e33783676ce6b68e74fd2cf00000269579279177f03e63676d6ca9096cc6e138f68038e37a8f064f6e390a39528b3676a12a900065421c37a2a968038f17800003e63600269579279134466905d66b, 0x3c68493d71d30ff8062b62812af4657b332a8917eb0ab7ff4204037ba3f62e91f92e90003df0ff7ae0793af0c27ec8348b041102c4052e91f932a00070f47332900063637a34c6ca3783676ce90b6bd6b624964630130c25d25d00080c018301]
private def sub_c_0_6 : List Nat := [0x1738bd1188b13cc0002562246f384b1458557b03ac07407981a39d1392101a67ff3a53fc3c63fb32824418d1854594b20112642593320002591854a225900030c2563e626033c3032246f384b1458553ac0793df8927ae7d186c1ca8ae3e5, 0x1884791b600007926414a14a00014a07425914a0006f325b84b0c37b03ac6fa85243b7b16ec6ef7e41d114a3d51b63d17366f47346f272c14a0006f325b84b0c385243b7e41d17b03ac6fa0a60133c483d87b8008a47ff14a8bb73e3ad23314a, 0x2563e685538787a1d81d80006f330c84b0c32562241458557b007934c3686bd7e47bc2f82c62e13af3323cc89e2110aa3288bb8c58cc4407ff7ec3a53d523326a41f4243c63fb18d14a4287b38447ba1d47cb3db0ff1b61b600036821c1af1f8, 0x2324262e62dc5dd1d800034c3686bd3793876f307930c3ac7b085532925684b3e62600c330333c2e97e47bc1b62f82c61d889e2110aa89f8bb44061e7ff2a37ec3252335fc42401b2154d75b12611b60008551d83af3cc3321d80006f32fe2e8, 0x72d85a25e2313ac7b022085d02f41b1d87ef04b04907c44c3fe3b741e46333c1b73037c53eb2c38cd5c817800080c72d25e22023185d41b7a93ac7b002f3b07ab7213af8d185743f3a23a93433428123a51b841432331b3db8561d64062972a1, 0x7a904b3ac02f72d25e22085a07c7ef44c3b77aa0494637c53eb8cd7ab7f13a523185d41b3b03a079f2c31571b600007303e63676d0026957927916e177f6ca9096cc17834c6762a92cf37a8f179f25d6e43ec16c3683d26bd6601b67a97aa80c, 0x7f100e02d4543a51d266963d3d234d2820e63016b663c10c1325156d62ac25900080c7b07a904b3ac02f72d25e22085a07c7ef44c3b77aa0494637c53eb23185d41b41e3fe1b78cb6ca1043031b66809123351d21d200070f1d21d200080c7b0, 0x85d07b02f25943f3a28cc3a91d83431613423a56bd6b679e4143e73237f30750f83332664974e90e90b91ae50c09a1e75a750f0ba09a00070f09a09a0007a980c3ac7b002f2313a072d25e22085a8117ab7aa8cb63676d6ca9096cc10404907c, 0x60f5260b93ff24d3160e94f711e50c1ef1ed5920cc00079977a0cc1510c90b90b900079977a15415e30f31a4f70b90001780026950737928cb03e63676d6ca9096cc3bf1046763877a97aa7ab72180c81172d85a8d125e2313af3ac7b02203a0, 0x10467638785486b3ac25614584b0aa32889f8922a33e626022444041e0c37ec3253a539f3b623341f26a4252104243fc3c63fb3a318d0cc6bd1af18814a4287b38447ba1d47cb3db1510ff4790cc0001f80f81510000026957921043750f8298, 0x70c3473ae20d4298f63b80ff13014825b3f73ee25918d25900015425915e3bf6d22590006d76d615e2590001961093b947b15e0006d56d78de1540006690656ca0793df0ff0e215115100079b4881510002117ff89e0026957928cb6ca0796f3, 0x79a22d22d0001ed1f44841f40006ca8557132800e315130c6800d591236f64f25d0000026957928cb6ca2117ff0cc7b07de8f38f489d28001515125930c6800d53b13948f00cc00089e8010796f30a986b40d0bf89d89c3e285408d3df70a, 0x46501e0003788b264f2fa28b86b2563e61ca6f384b1451d33a30c17cf2243c601340b86e3a53ac8150ff0c32fe0790026957927af40341f27873f3ad1a21f45771a911c1c01dd1d955652d48435227d22d1f94c557c58401e01e00070f22d22d, 0x36801e00003e6360730026957928cb10425d86b8b26f384b1451d33a30c10132562243c640b3ac1512812603e63031ca86e76d6ca9096cc3bf69a6906800d537f9122b133516c64f60236f3d26bd6b51af1f865836101e7ff8171193af32a8c9, 0xff40b86686e8153a501e7b17e48a40d07542781383ad6f21a626218d1861af1f818847901e00003e6360731780026957928cb10409a0cc25d86b6f384b0c38b21451d33a30c10132562243c640b86676d6ca9096cc6cb15101e79f2e964f07e, 0x7de3ac25614584b22401e3e53c787a86c2833af17341f8bd3fb3e82127ec2c818d6461237b345942626414a2236b601e00009a6f303e6360731780026957928cb1040cc25d86b84b0c32562241453ac2e82fe6ca0793878b21d33a30c10133c6, 0x3751f32985811880006ce63676d6ca9096cc7926696460b63032c628100c5d68f13212b62af1880006ce3d26bd0b609a36e64f8e70cc00090b37a8ed09a0001780026950737928cb03e63676d6ca9096cc3bf10467609a6f30790cc2fe25d86b, 0x3df86c1ca2dd7433c63d75f51a621b3ad5ba2651a90006f36ce63638728086b7de3ac25614584b3e53e62602240c387a86c2833c73af7e487c3fb3e82204403d54258c512c2e82873cc3d17367ec2c881a7341237b31fa72c7ff2a345e1883d2, 0x7c53b27cc3b871a2ee3753878221fb2112d72a229832531c60f1f800086b8546f340d08d8f38f470a70c8f63b871a7168211f48951f400070f8331f40006f33753873ac7b085525684b09b3e62247ec8910aa1233af8a42fe2e88b27ff2a33a6, 0x8d3df70a6fb70c81f8f67c23b88f78f98f88fa7cc4027037c51f41f889d2798fb2362fe7ff0313c94098312101d31fa1f30177ba42925b42f32531c5980170001f486b6f340d08d8542488f38f470a70c6fb81f7c28f78f98fa7038f68f8402, 0x79101e6e177f6ca1786a23ef38f3780d56e416c01700034c21c6541780007921043bf6a201e00007303e63676d0026957921788cb1046ca6769096cc01e6ce0cc0173010170003756ce6363877926f31881a90a98f386b2ee24840d8f471a854, 0x69a6ce35823676f5fb79f8e76804fd91265c25d00068568790b39a6e52360006ca03e64a7956366e121b3784fd6ce6648e722d0006e32df65267e39521b00069579248e6ca67601e6a23ea6e138f37869065237f18800001707303e002695792, 0x66b34c34448e18825d6ca22d6cb2dd67b68737f38d65207300003e63676d1e800269579207301779564a66b34c48e6ca18822d6cb25d2dd67b68737f38d65201700075937837f6522dd00000269579248e03e63676d1e818822d6cb6ca64a795, 0x6f384b85586c29e17321231c0002e12562246f384b85536489f89187a2fe2873c62d33e42fa25a3ad1a61a217b55f3160003647a97aa7ab72180c81129208a06d3ac7b03a202f3a57f30ef1144952e100003e63676d1e800269579279564a, 0x6df3f80000026953bf6cb6a23873a634435963d68534a29d2df3f800000269579269a68891264f65868579f28b0d58f02e132a8f386b3328f42801513a60000d23b189d33200028b2e18552561452243163af31c0133c61303a53280ae2e432a, 0x23185d8d17217ab3a243f8121b83427b932332f3045fa3f800003e63676d1e80026953bf9098e40733f819f3fd6a23a635934468563d91234a31f6877a73a600000219f69579236634c31f63d7a734a6873fd00000267b37f6957923f836636d, 0x87a31c3fd0000133e50ff1090e24873fd0007a97ab72180c72d85a25e2313ac2203f886607c8cc3f800080c3ac7a97b002f7aa02d4542822ac2a13f804b04946b46a2e62c72f05e13f80007a97aa02d80c3ac7b002f4542a12ac28225e72d220, 0x42c0006696f30790651517b171329e14686b32b3ac25684b2e42240c38bd0c17e40d08913f18a73e53c61380d923840b3f36f226218d16b3071510001513e32803e27ae1181510006693f83fd8f386b8f42801514210003b90650798552563fd, 0x2ac2f05df43c0003042c759e43500066963d63c34d6b64216d61517a97aa7ab72180c81172d8d125e2313af3ac7b02203b085d02f13241b04972087d8573a243f3a914d16583c3d13a53423db41402d1e33232322a13042825694261c72c75d6, 0x14a2236b64450003352f32b18c84430003666a263676d1e87a97aa7ab72180c72d85a8d125e2311d28cf3af3ac7b02203b085d1d88cc3a23a98d23b702f41b6b68cd3a57b402d45443f8561d61241a72322a13423333e74263232662e6435646, 0x70a6fb70c8f67ff89981f8004027c28f98fa7033033355a044b00044544944500089f89d4490002117ff89e8010796f33b13ac7b08552561458920aa3283b68bb3e62602244408c57ec26a2333fc3fb42418d4434567cb4017ba45e7b3428264, 0x86c3e50dc0ff41102c4051f92034486b645d0006f32fe07944b3ac8552561458913f13e626022487a2874410133e53c67561d37ff0ff0ab40b86e4434034657b34207ba3f61f92034486b64580006f38f386b2481f40bf8cd8ce8542c62f3441, 0x84b31c0ae41f3e98c97fe4450006f34452fe4583b117341f3e93ac7b085525614584b7ec3e62602240c312318a7ff45d4432208c988083945673e3cc28372c41c81a1ea7347361ea0007b07ec1237ff6f384b0c31458550794657fe7e41d33df, 0x37f5fb79f28b0d56df8f03803666a238716242c34443c1ea64633244533200044529e8924450002562242603e61458553ac6f32fe4458913f187a2874410133e53c67561d37ff2380ab74340b1ba4434034653b57b33f64207ba4450006f32fe, 0x44173e8098910ae3af41c43c0002562242603e61458557b03ac6f380189e2114498920aa3283b68bb4434407ff8c57ec26a4562333fc3fb7cb4244010b77ba42845e7b33a600003e63676d1e80026953bf6cb9098e40730177923a675976f378, 0x8f03a63b144944b2fe3a60006f33ac85525614584b3e62602243a643c3df8af1ca7ae7d186c1d30ae3d725a3e53c60d686e4438153ad0ab46540c7b34034200c47ba3f63a60006f32fe84b0c32562603e68553ac7e444322080072c7ff730734, 0x1e80026957921df79f4643806e86de41538c8f03956b31bf3f01bf0006cb03e63676d1e80026957923443a68f168879f76f64f75e3a600003e63676d1e80026953bf79234c6a26f39098e43326ce6cb07301791200c64f3ce6464648e76b6395, 0x3511e84648e70890653868913f187a8a62870133e53c68727567ff2382b52861d33e40ab74332575425a1ba26d2433ad4034d81a618e0c440e3f64062c47ba2b04207b30404653f55a95e12f312043921e5e72b000003e6366ce38607301776d, 0x8447ba1d47cb3db1130e24752b00002562246f384b8557b03ac63676d1e83669098e491264f4648e72fe2b00ae3af41f8842c87ec7b312342645943a2b00006f36362e82fe2562242603e684b1458553ac3663d276d9098e491264f38038c650, 0x70c8f63b865089e44989c3471e348027d1b45bd3d700063676d1e83669098e491264f4648e70890656f37b085525614584b2242b089e2114498920aa3283b68bb4407ff2333af8c57ec3a526a4243d541f2103fc3c63fb0b73a316f1a14287b3, 0x8e76b64643800893958f038c2b00a98f386b24840d1f40bf3e28ce71a8542f308d3df70a6fb70c8f61130e281f3b87c28f78f98f88fa7cc4027037c53b23d72fe1fb4417ff0313c94098312103b57ba40f2b000086b8546f340d08d2480bf70a, 0x2f3b07ab7213af8d18117aa13204972087d8573a23a943f14d16583c3db3a534241402d1e333d3042b72322821cf4262c71cf00003e63676d9098e43326ce3861e80026953bf6cb0730177926f33a666963d0651bf36691200c0533ce64f6d6, 0x3326ce3861e80026953bf6cb07301779236691200c0533ce64f6466d61d78e76b679f4643800523958f038c6501cf63d1d28cf3a23a943f8d23b73a53427ee02d4541d61242b723233d4262f941205200080c25e72d22023185d41b3ac7a97b0, 0x8e41e869579279f6908f10532a938e3ea17037817000003e6366a237a2cf05300003e63676d9098e41e80026957926cb3bf3320521df1bf79f8f10520002b080c25e72d22023185d41b3ac7a97b002f3b07ab7213af8d17aa03e63676d9098e4, 0x1d612402d3232a12324262e61d26463042822c75d61bf00032f2ac2f05df1d200080c25e72d22023185d41b3ac7a97b002f85a7aa63676d1e87ef04b04907c44c3fe3b746341e3031b732e7c53eb8f58cd5c11bf0000026766e103e63676d909, 0x2117ff6f38012ef4498f386b1f40bf8f571a85440470a6fb70c3d82a48f681f8ab7c24028f932e8fa7032b00007a97aa7ab72180c72d85a8d125e2313af3ac7b02203b085d02f41b1bf8571d83a28cc3a943f6b38123a572e7da3423db856, 0x3e973441c8093320001bf0796f363676d1e880189e2114492ef2c67ff2b03ac7b08552561458920aa3283b68bb3e626022444029e8c57ec26a23330332e6463fc3fb42418d32f4567cb4017ba45e7b342826414a2236b32b00002812ab5d732f, 0x86c7cf7ae7b30c36f30341c056a0e14c03d88a60d97ff4205797ba02944f03400079c0290290007ec83458d02c05644f3d80002ef2c65d73ce00070f8673a60006f32fe8088f780072a7c27ff81f44144445673e6fb3a489122072c25684b8bd, 0x7e47b31d33df1ca7ae7d186c12f3e586e0ff03432f04129b7ec8918347af0ae41102c7ff6464050bb1c91f94850340003e57b32563e61458546f341f8a60d93d87ff4203384037ba5d844f3f629b3b55286460bb29b00025a1198ac7ff3d8000, 0x39a3780d58f06e43943791bf6f32b03320343ac8f386b2480bf8f58542ef70a6fb70c2a48f681f4027c232e8f97038fa0340003326f363676d1e838f8f164f2f62fe0796378ab7b83a62812ab8f385404b2561450c33e626030332e3ce4657fe, 0x20e12a8f041a2df22f00068d6601d729e6ce1bf0002f82c62af5d65fc1c75691e31a861e5b122f0bb00030c2563e626030333c3ac6f32812b62af04100003e07305200269579234c34417064f6766e163676d9098e40171e838f2a96908f13ea, 0x26107f5ab4d85be03f0546466b334d03f0000c31a82134c064607107f4ea07f00070f26923c00070f1e51e500044989e4242100c363676d1e80026957925b121523c1a821361e64622f07107f4ea4ba1b222f00079c0710710002100c364f4c0, 0x34c34467676d9098e41e86f330c3292c62f83ac7b085525614584b3e62602240c333c3032200418003327ff2a389e4498920aa3288cc8bb45673e8c572c7ec3253a526a7cb2334017342103fb4247ba80945e7b34280bb01b1bf22f27d1e523c, 0x49b4d713c1251565691e31bd53c5a10461250006e110d6b33ec1d80bb0001202c20540af0001a016a64f6e101b28249e49b66002b0450561892d80545376e407f09f08647409f0000ad0b00af66c07f00016a1a052d054000636387002695792, 0x2902930e11fe5761fe0008d17a980c3ac7b002f43f3422317ab7213af3a96e12a72ac2d86b33ec1d81bf0001b41312e257929f2932a75f415600079c03303300043f34263676d1e85a113112054e5e415859f62e22531b6b313c0003af13049e, 0x1307a93ac7b002f2318cc72e4573b04542323a08117f374c1a73e700d3ed6a26362668561d64268d143f3428121b87b91a01652c38573d107b7aa3876e176d9098e41e812513c1bd2c20336466601561bf5751fe1c803300063676d1e85f6575, 0x2323e747a42626600d3ed09f0af0bb33303305462e00d00022034c63676d1e81311c80ba05459b07f1bd2c71ef5026466605792a705400080c85a72d2317ab7212208cc72e7bb73a24d30203303300080c72d2207ab72185a8c541b3af3a23a5, 0x79234c3446760340538f16a207317003e63676d9098e47917816e10171e803f7a97aa7ab72180c81172d85a8d12311b63af3ac7b02208c53a03b08cc3a23a907b02f41b72e8cd2c38123a574c1b843f4574547f38561d61301651a716a7b9342, 0x6f175163676d9098e47927917816e17ba83440f3f63b564605410d6b33ec0740f71f20790ff1f948409f00024825e7fe8016f37b004b1451d33a30c13e50132030330540006ce7573893ec6cb75975a75c5fb38079f3906e8033000002695052, 0x25e7fe8017b33ac7b08552561456f31d333204b2243a36f10c312f0c17513e586e7ae09f42002c0ab0d93af0ae7ec8b064641140545d0543ec10d00d00024825e1458557fe8016f37b004b1d33a30c13e53324657b325622412f86e0137460c3, 0x7b13a50d03281388a46f275426216b19b4740af0006e11513ec0856690656f32487fe80185525614584b1d30ae0c33a33f187a7e47df3e53a828e3a103400003e63676d9098e40026957927910527816e107301734c34467603400d465746248, 0x6f385525614584b22487a0c386c2838803af8a42203fc3fb3e844016f21132819b2337ff4240bb3d13db4197ba45e7b342822226f1250000e23a14740bb0006e13ec0856690656f301371a86b3ac14584b3e58a83c60c30e23a140b28e8ab86e, 0x14584b22487a0c386c2838803c73af2203fb3e816f4253d519b3a58c512c2440e54043323d14747ec2c88ab87f7b342609e22203400070f09e09e00009d09e6e109e0000af6e13ec0856690656f31250bf3df0e23a128e1250006e13ec085065, 0xe4633aa46a88413246b3a51b716530a2f42c70e542f3eb3f95d816e09e10c3895154ee6af6d622615831735d2a95d33ea0b109e0007927917816e16d710d35d09e0006696e16f31510656ce3ec90b38608565563d0340af12528086b3ac256, 0x1d61243364263042f42c75d809e0000526e103e63607376d9098e400d6540347a980c3ac7b002f8d24573ec4542b22313b023225e72d2208fe6692823b76ce38663d90b65585d41b3a07ab7213af8d18117aa0171e80026957927ef0497f185f, 0x3a23a943f30972e3a53424574548561d63362822322b24262f42c75d809e00005203e63676d9098e43ec07300d65403480c25e72d22023185d41b7a93ac7b002f3b07ab7213af8d16696e18d23b74574542822322b209e3a23a943f3a53427ee, 0x3a943f3d18123a572e7da3423db8561d61241e302d3232a13042322825694261c72c75d60af00003e63607376d9098e405200d65403480c25e72d22023185d41b7a93ac7b002f3b07ab7213af8d185a6696e16ce3ec38663d09e73904b4148cc, 0x9e3786e42df3796568f063c34a28b0af07c04b0497f14543b700e4631323a58fe16569f0e53f935116e67534d6b342110c3956d64ee38f1936e84f411600d00080c25e72d22023185d41b3ac7a97b002f3b07ab7213af8d185a7aa8573a28cc, 0x79279101707300d6ca45c7a077f0f56cb8cb3bf8f10a36693862946d76b334d0066a976f5fb3806e86de3f038c00600007301703e63676d1e80029098e40526e100d6696540347a97aa7ab72180c81172d85a8d125e2313af3ac7b02203a002f, 0x2fe0170500a98f386b40d1f40bf8ab85428008d2bc4413df3b87ff0313c94094422103b57ba40f0170002878910500006f32fe3323e988441f7ec3a47d03ac2562c87c98ab7b387f42643a01700079279177f05000d00003e63676d1e8002695, 0xaa8bb4402334240737ec0520002562244498553af3280aa6f384b1457b02117ff41f40026a2103fc3c63fb4253a31a116f0b74287b38447ba1d47cb3db0e21134f50730006f32f30890658f386b0bf8ce2803df0e21133d70520007fe6f3332, 0x2fd6f31d50733ac85525614584b0ae81a8ab7b83f13e626087a0c38917df4463e53c686e7564410ab7ff4204037ba0c43f609e0008f32480bf1b570a70c0730006f37fe0521d10da0c36fb84b0bf0520007fe65300d6ca017211449052855256, 0xae8ab7b82b187b3f18413e62601d38910da0133e53c681587275675425a4410ab24326d3253ad7ff4d81a618e40340e0c42c43f64067ba0252854207b30404653f55a95e12f312043921e5e70400002503e68552d287b1ba8490da00089e332, 0x26957926cb76f5fb79f6537593bf63a00d6ca05c1d73808e73a766641536e1cf6a16f33958f038c05289e2fd09e0400a986b40d1f485408d4413b87ff1d33c90400001cf09e89e3326362e72fd0890656f33663d23513873ac85525614584b, 0x4067ba0252854205127b313b3f530716b0250006f363a00d6ca86b40d0d220021109c7ff25901512500000269579200603e63676d1e86cb76f5fb79f6533663d23bf63a38700d6ca63d34a0406ce63c42c35167505200034a00603e63676d1e8, 0x492206d613213b00000d6ca6f312584b0250c309e2207fe0250000790656f363a3ac85525614584b3fd3e62602240c36d609c3322fe8660da3a52120133e53c68150e22e40ff10c0ae8411d34878911197547560ab2787ff3ad4031a60c43f6, 0x3a52664143043237202053334265892e64351a815600080c72d25e22023185d41b7a93ac7b002f7ab7213af8d185a81104b73943f3a28cc4141613a574c8ce3093333e77f320513019a5890a71a80c053913c0007a97aa80c81172d25e3f80af, 0x8d23b74574542828fe1560497f185f00e4404633a520c16510b0e63f951514b1982892a84ee5800c01e750804000080c72d25e2203ac8d27a97b002f4548fe2313b045723285d41b3f86d67ab7213af8d185a63a43f3a28cc3a93e73433427ee, 0x1626ce34d3d017109c36208008000005200269579200603e63676d1e86cb76f5fb79f6533663d23bf63a00d6ca34a0406ce0d528b36f8f016234d1710257a97aa7ab72180c81172d8d125e2313f813b3af3ac7b02203a085d6d602f41b38c13c, 0x8662fe2562242603e61458553ac0790653a52120133e53c68152e40ae8411d38911197547560ab2787ff3ad4031a60c43f67ba4207b33f516b18d4a713b00000269579200603e63676d1e879f6533663d200d6ca9123bf63a38766664c36f380, 0x3ad0c41a63f67ba4207b33f516b1a14f51250006f307309e84b7fe0c322009e00069579276d1e879f6533663d23bf63a38700d6ca0d53d036f6f316234d17112514584b3fd0c36d609c3322fe86613b0da09e2207fe09c0003d06f384b0c3332, 0x2050e211313025b3f74bc3ee11c1a147513b00000d6ca09e6f32fe01712584b04b0490a91f43b84411d37ff3c91250006f32fe33209e0c340d83c8668552561450ae0da3e62601d389187b3f17547568a78410133e53c67ff25a0e21130ab403, 0x12589e2114497ff13b7b08552561450aa3288bb3af2244407ec3a526a42523341f2103fc3c63fb42481a0b74287b38447ba1d47cb3db0e211348f13b00044989e8010890656f386b2ee1f40bf89c2d781b8542800843473df3ae20d4291603b8, 0x25e22023185d3a07217ab3af13c8d181100e81a3d981e0db00b0dc4407ef04b26c4514624143aa46a7c52822b72c79163f95eb14b15600080c25e72d22023185d3b03a07b07217aa7a985704b04946b3aa7d413c00039500d6ca6f306508909e, 0x3bf63a00d05204008009c6ce00c3808e76d66b236e6a139513b7a97aa7ab72180c81172d8d125e23113c3af3ac7b02203b085d02f41b15672004987d43f3a23a914d16583c3423db41445733d2b723242691641204000080c3ac7a97b002f72d, 0x23185d41b3ac7a97b002f3b07217ab3af13c8d18117aa00663a00269500d6ca03e63672004987d43f3a23a914d16583c3423db4144573232a12324262e61d26d76b638c1d831805200000269579200603e63676d1e86cb76f5fb79f653366759, 0x7b002f72d25e22023100e81a81e0db44000b04b85d3a00dc41426c7c53f914b3eb8ce6ca46246a2e613c3d97ef4512a185a07c8fe3aa41b41e7db91263a3876d76b638c10b1983182dc2975f50fa4ff16917e4ef53808f08000080c72d25e220, 0x3622ac2f010c13b1566bd04869a2e14221585f429027f6015150c70480002207921c40b450f50c1e71580000483590480002dc2975f41560006763a735913b0007217ab3af03e63676d1e80026953bf79236600600d00c0528d180c8113ac7a9, 0xd6ca63676d1e879279f65304064600c28b8f03780d566d6693669123bf63a7a97ab72180c81172d85a8d125e23113c3ac7b02203a085d02f41b05200e81a3d981e0db00b0dc44041e7ef04b26c4514624147db46a7c53352a12e63eb8ce080, 0x8550790133e50ff8a475418d15e1580002563e66f384b8553df1ca86c3e34520dc7ba40f3f62030800006f384b0c33ac7b81458556ca4657e47b302c86c3e383412f7ba86e3f640f0540540008f31f40ac41f05200003e6cb76f5fb002695006, 0x15828387a4041183fc8a47ec81a39d3d51230107ff4050100006f32fe05284b0c33323ac7b88ab1452568556ca0797cb0542200da0807b10d01386f226215828387a4043fc3e97ec87f16418d02c4262642230540003326f32fe0523ac7b88ab, 0x1ca86c7cf3e31d344f3c686e7ba16a41f1b545d2201b600041f3e97b98b02034051b50000ff3326f32fe0523ac7b88ab07975473f0ab4207b33f518d15e16a0006f32fe05284b0c33323ac7b88ab1452568557b07b17e47bc0d00da1386f2262, 0x73f0ab7ff4031bf3f57b34207ba3f61f94481ba00018d1854791bf0000ff0522563ac07941f3e97ec0dc8b04114527cb4051f94481ba0006f32fe05284b0c32563e63323ac7b814585500663a00269500d6ca03e63679236213b0540103df8af, 0x7bc0d01386f22621c741f3e98bd8a47ec87f8842c83c77b318d42614a1cf00007485507987b7540133e518d1850ff0f74791c70000746f32fe0522563e63323ac7b88ab84b1458550793df8af1ca86c7cf3e30ff0f71d33c686e1ba8917548a7, 0x1bf1f20008f72800ff8543b807941f4417ff0313c94092108317ba40f2031f96b64481cf00070f1bc1bc0006f31cf3280c60520c60006f300269500600d6ca37863a03e6363322fe0523ac85525684b8ab7b80c31b66d76b638c3181ba7b17e4, 0x7cb3db0ff0f71bf1fe0000796f36957923660a98f386b24840d1f40bf0738ce85428008d2f33df70a6fb70c3b80ff81f7c28f78f98f88fa7cc4027037c93353b21bc6761cf2fe04d89e21144989c42914834725b3f71303ee18d15e6b60f7074, 0x1850000f70ff10949621e0002562603e67c56f384b1458550793e53c787a3af8881993fb18518d4b12130000a98f38f43df3e20f70ff10949620000000269500600d6ca18d2117ff0796f363a03e6366d76b638c31814a0744287b38447ba1d4, 0xe949552306001f4a669a16f14e27b5fc0400000026950ea0e947b0e90000c37e463676d1e84b11820a51694f54cf0ad0901c81b25ab1af0006bd6bc6f31af0793b920085525614584b3e62607c521321e0133c487a3af8883fc18518d1964b1, 0x63a38700d6ca04066964666d00c0d537828b8f00486f30790c61f23ac7b085525614584b84c3f17ae39f3e62602242103e11732d272042513081a2118bb0aa4403fc3c63fb7ff2b82332a37ec32518d1144241fe3621853b919913b36f1af071, 0x79236691264f68565879f1d73596ce69a6760d537f28b2e166715109c34d0251710250006cb00269500600d6ca03e63676d1e879276f5fb79f65336691204064a66765c4fd04000000269579200603e63676d1e86cb76f5fb79f6533667593bf, 0xc60000600a909c0008550600003f104804800004017304800086b04000000269500600d6ca03e63676d1e87926cb3bf63a04067b02565365b6e536d79f64f1df39937f6876643623d26b636834d16202500067b63676d1e86953bf63a00d6ca, 0x4809c2803c91851af0006f32112fe8000c60e90ea42e1398548ab3df6fb17344141f08d3b840981f2102037c240f8310d71850001731851730007c170b18500070a17300006040d1390000e90ea0ea0000608f40ea0000608f30e9000040139, 0x3fe09c7ec1851b273104841f7b81187df0100c21c87cf0d716a0c20000403e51c80007a97ec4500a91180c20a83c64603ad44f1600c200004084b1b20000403ac1850006f32112fe0c61b22804411850310c60000603a41b20002116ca7cb054, 0x403d52260000408922250000408a321e00009c1af2242603e61fe6f31b21850c27ff6ca2fe3320484417311187df0540100d62001c84478341b57b37dd2130000400da2000000401451fe0000402561af0006ca6f38002112fe1af0c63c9, 0x2136ca6f31b21fe2437d12103a521e05401001000004081a2430000c27ff6ca07909c1af1fe22421321e89e4492258c539f3a544041e2261302333fc3fb42418d15e22f3db4197ba45e7b34282642232130000403d122f00018d0790ff15e15e, 0x902610000c26bc0c20003d234d0c22590006e46e336838a69e1620c20006ca6f30c27ff0100ea13985471a2802130153df08d3b824444140081725004a04d3ae4291301480a63f73ee15e0100000608972500000608fb2440000601f4213000, 0x3f73ee1bf1cf00036d6b66d77a97aa7ab72180c81172d85a25e23113c1d80493af3ac7b02203a085d7ef00e02f04b07c44c81a3d93b746b4633aa46a4578fe7c581e44041e2e62dc2a12973eb3f91b910b2c314b1985f50fa4ff1821694ef53b, 0x4244252103fc3c63fb81a18d14a4287b38447ba1d47cb3db0ff0f71bf2690000740796f30a98f386b2ee24840d1f40bf07385428008d3df70a6fb70c3b80ff0f781f7c28f78f98f88fa1cf7032fe04d7c989e44989c2d74293b234716025b130, 0x1ba7b18a47bc0d01c71386f46f20c20003ac2693328ab6f32fe25622484b1458550508b228741e3af3e53c77ec2c828387f7b33fb42618d14a14a0002562241458557b03ac0740796f389e2114493a28bb0aa3b64407ff2333af84c8067ec441, 0x6089c28e0000602ee26d0008f78f926100006018b18b00006024825900069579236d63676d1e838f6b66d76a238779f6e100d6ca37825966964666d0c22616f31cf3ac85525614584b2240c32693328ab14a1d381a0c10133e53c686e3a5, 0x3df6fb17308d3b86760ff81f7c28f72618f88fa7cc7037c93b229f2fe2a844103102e4093c92108310d740f1f94482a90000601fb2a80000742800ea3df0f70ff21326d07928e89e44929b20d3471604291303f70a61bf3ee29f0000602d729b, 0x2d70006f32a91b21853327310481af2240c369535d7b17e40d040a1386766f21c76f42d70000401c71c70002d713813800070f6ee2d70000408bd2c400004014a14a0006736753642b000069535d0796f309c0e92590ea13985471a28021318b, 0x30f0aa86c3327e428a2d12b02e20002b633c2f85dc2b000000269500600d6ca0256e100163676d1e83786e46e32df3798f00100c26530d537a39416c63a69f6b335d37269a2a92b02d726916c0000402692690002a914a0481ba2c415032b2d7, 0x6ce3ec90b09a6761626bc13b3013616f308567d3948f02e20a98f386b24840d0bf07324c71a85428008d06f3df70a6fb70c3b81f881f4498fb7c27ff89a3c94e32101d32728984290c20003016f37923ac85525684b09b1a93e62600c37ec3e5, 0x3e62602243a57ec31d2a232e21080660f62d7e03180ce0f852631b0000403c63180000400aa3010000407b02ee00069500d0017917816e110d67335d35963a27200002500269500600d03e63676d1e838f79236d6a222d79f64f6e16d76b60c2, 0x1d32773a64292770000608983a600044931b63a6d71d73a736167431d2801f832f0000601f81f800030109b7ec31d00004009b09b0002117ff44989e8013866956f335d2ef69a67635837618b40a2db3a71852ee1af1fe21e3018bb73e361299, 0x1fe1a909b0487317b81c87ec3ce2001181233d72437ff2a34401fa1f358129827700004087d3d70000408913ce0000401a91a900000269a6f32fe69509c0e90ea13985471a28021306f24c3df6fb17308d3b81f844181f02e89a7c23c94e6210, 0x2607512e77d186c2211153d80dd0dd0000400dd0dd0000408493d80003320026956f337a1d767c3808e70892776d735d67618b40a1b27466f10c375186c2211c81a92770000021d73a73326f32fe38636167467d37538c8f02771852ee1b21af, 0x35d38067664f3690c200002500100269563676d1e88e178500600d6ca6e16f316c6ce0333ec0c26a165336778978b78d78f27232f2fe33227763a35d38e69a6768f035837636918b40a3a767c1851b21af1fe0487317466f17fe36190a7b80c3, 0x8f78f98fa7037c93b28f38f87cc3b83df28071a1f40a904a1fb4417ff0313c94092108310c47ba40f1150000dd64600269563676d1e86af0c23626753a73763c00c20000dd6af00200764602500169500663676d1e80c232f65327712563a6e8]
private def sub_c_0_7 : List Nat := [0x38d6e18f386b24840d0bf71a85428008d0843df70a6fb70c3b83a10e281f7c28f78f98f88fa7cc7037c93b211589e21144989c14834740720d3f72051304294bc25b1e311c3ee4f219b0840006f340d86b08d85409e2480bf70a70c6fb81f7c2, 0x3c67ff3ad4031a60c43f67ba4207b33f519b16b0bb0bb0002562241458557b03ac6ca09e0653ec6e108589e2114493a28bb0aa4407ff3af84c2337ec26a4254243fc3fb19b16b0bb3d13db4197ba45e7b342826f2220aa0006ca09e0656f33ec, 0x3a50bb3e53c786c28387a10b1188bd3fb3f23af3c844019b16b7db1997ec2c81644ef4337b309042653a26f0840008556f30aa2fe6ca09e1453ac3328ab0da3a52562242603e684b0653ec6e10858b20ae1d389187b7547568a784125a0ab013, 0x4261e31c02f45e908400080c3ac7a97b002f72d25e22023185d7ab7213af85a8117aa7ef04904b07c44c1323b746b4633aa46a4574547c54402f42c72822b23f914b5e90900003ec6e16ca6f309e0843ac85525614584b2240aa3322fe8ab0da, 0x840000400bb0aa0000400aa09000063676d1e865379f64f38f6e13ec90b03338d65e6466d60847a97ab72180c72d8d125e23113c3af3ac7b02203b085d02f41b09043f3a23a93433428121b884c4143043db4068562053332b2232282720589, 0x22585426d28021328e29b0bb3473b83e820d4291601300a63f73ee18d16b3070bb00006081b0bb0000dd64602500100269500600d63676d1e86f36ce3ec0c234d6a136208438d4fd67e90a64f37a63a6ae18b1b20900aa0c33321c840a86c7e4, 0x3320c20481852ee1b21af1fe2128ab7b83e62600131c831886e2e41d30ae7e00a80d21197560d60ab3ad2bd1a64033b50da0d74207b33f518d16b3070840000403f60da0000407540d20000400ae0ae0000600d20c200007906589e44929e3df, 0x65237f6da0102dd6cb6e437912535d69b3493616371250006d636169b34463a65f37a12500028b3956640dd00038d65c2df0d600000200602569500d6e16ca08464a79522d21b64537808400000269500600d6ca6f30dd6460650840790bb2fe, 0x6ca12590e69842b6cf67e35937e3956940dd00079279100d77f3448cb12500064a0d60840dd67e12542b0dd00064a0dd0d666b08463676d1e87921253786da37f66479f66769434412500079264a0dd0d667e65163676d9098e466b0841e865c, 0x16c38e8c26b36b61991851af3e626032231a1f48012112e52db2a32995dd1fb0006f33322de2e82a02965dd1f40000e92590ea0970b12e52db6fb17381f7c28f72618f88fa40270332231a5a51990006e168438916c00008463664a66b0d60dd, 0x36b6e665d39a34665c3e40003733726e866539c3466643e300027742b3331046713e100033367e36c36b68c33300037437369433300067267a1042770006e168437821b00042b69890e76d1e86f36ca44a6cf38735937e6803770016e12c52d6, 0x7137f73df3bb74326e41723f5ad42c00040e37f67f3783e065836b3466597a76a041c00064e37140e00005c6ca3667926a46953573e169867269942b35967163a37636c3e43530eb3f065a67f40c3570006ca3786ce6cd90e40c0003e367e36a, 0x42e0006f338742c2fe2e82c941f7ec3a43ac7b01237ff2a32845e342c0006f38012f32c642c89c3ac7b084b8528926fa3af3a23b68823a541b8062108a03a387c7253fc3fb16b19e55242c0008018bb85271342c0a93e242c0006f32c62f82f3, 0x7ea81141372b3b03a07217ab7aa0ff0e248a3a204b04946b3aa7d41e40006f306542c42e0a940d84308d7130883df3e243989d04b04a1e489a4410880007433bb26e23f4dc4390003ac8528913f18a77ff23488b2b58000133e52810e2112518, 0x8b043b0114261bb0110003d03e63e50e28520650798911190ab73f7547567ff5184031330c44a73f618d7ba3f54207b31e40003870887a97aa7ab72180c3af3ac7b007b0671e43df6ea04b0493cf3b744014d14b3f908800080c7a97bf72d7b0, 0x3b68823d50ff0e248a1bb0003d06f32fe2e48bf0110a940d3a404b0494417ff3c91d51d33b801100070a70c6fb81f7c23d02e46f32fe3ac7b084b8526fa6f886c7d17ae7003e588a7cf83c2b17011123c67028a986e8c11d31e441f3e97ec87f, 0x5084060fd10828c4f05231440fd00069869b0ef08e0003d06f30118012f32f81bb70a6fb70c89281f1d10a940d84389d89c7c23e208e08d45574370026e6f841770140270282733533c5a80110003d08010656f30797130bf7de3ac89f6fa3a2, 0xfd2fe8a488341f3d53e61f91e11654b94250110003df7138430136f384b0c37e41d187b87c3af3d17de3ac6fa06538c65039442b69969800b8828bb3a541b3d52102058063a308e0a772541d3fc3c488919e16b2144405523db0ad1bd7cb48a, 0x7ff5184032850c44060e40006f32fe7138bf7de8437fe2e404b0130c31d187b3d13af8a488341f8843d53e67ec8851653fc3c412c08800038769835927736b6a038c6993460883d00796f30650113df01371384384b0c37e41d12f387b3d13af, 0x19e18d5524242ca4283be2640880006f32fe0883df2e40e40a940d3a404b0494417ff3c91d51d33b808800070a70c6fb81f7c23df6f32fe3ac7b084b8526fa86c7d17ae7003e588a1120e483c2b17013e63c67028a986e8c11d3326891119756, 0x80c3ac7b081172d02f7ea41372b41b3067ef04b0493fe7c33b744c46341e7c533533c1b73eb26e4175d50110000796f308880189e2f38b97130bf7de3ac84b89f6fa3af3b63a28bb8823a541b2108063a38a00a77253ad41d3fc3fb82a16d889, 0x36b6a038c38d01164d8b86f38bc2fe2c98c03df70a6fb70c81f7c260084b04b0a98433a43e208d41f4417ff03189a8003c98317433bb7ba3dc26e41723f46d33533c3035c401100038769835927736b6a038c69964f34641c0110887a97aa7bf, 0x8b486d3352b18be0e40006f33556383946650887137de84304b3ac0c37e42f31d114632b2e48bd0c189125a8783ad3e68b486d3352b18be0880006f32fe3df6002e484b04b0490a93a44417ff3c91d51d33b808800069869964f346359277387, 0x1d33b808800070a70c6fb81f7c23df6f340d7d13ac7b08523260c16fa7ae8913e588a7000d98a73e68b42b186f7ff88b3358714030c43f67ba4207b34652f38be0fd0006f37131467de84332b04b3ac2e40c38bd0c17e489125a8732f33ad3e6, 0x7aa7a96e775908a75b6d875e75d0880006ca3883579126a238769869935927741c42b05c67f69477064f6d834663c63701167e8b60883d03066e90110008b60888b929e0880006f32fe08866e0e43df2e40fd84b04b0490a93a44417ff3c91d5, 0x15f0d73a005800089e6f342b6996988548438a13ac84b89f8927ff6fa3af8bb3b63a28823a541b1302108a03a308e1140a741d0d84402b828c5230d800042b6996987a97aa7ab72180c08806d3ac7b081102f0ec3a23a57f308e1144950e4000, 0x2f30a607d31133e0bf0a600059405f1b45a80bf0006f342b69969880189e0d87b07de0a940d89d0bf89c71a08d3e24558224073df70a70c8843ae41e80b0153cb71604d3b82104291303c90a62b828c3ee43105846131133e60d05800079c058, 0x23488b3e58738153c64402782d30a93ad17b1a61a255f0bf0004276e72fa0a90006f32fe7b07de0a940d3a471308d3e241f4413df70a6fb70c7ff03189a81f8003c97433bb7c21d53dc26e7018313b87027ba1d32101eb8c171f7fe41e335429, 0x3e61650a97fe41e4408851d12b828c8a088682a3a511881a1eb20c5800110008543af6f304b40d3ac2fe2d38bd3df86c3e53c68531a68153ad24e0a90a90002786940d537f4270a92755b70a90006f304b40d3ac8542fe8001237b87ec41f441, 0x63676d1e865864f0a628b0d567e79f0a90a600042b67167236b0a900004032a0a60006cb6ca01140c75967f37f0110003883576a269835942b6996ca9126cb01137f6d828b3820d50e46f30582fe0a604b8540c340d0bf7ff4417ec8913af163, 0x408410d80000400500500001af2243e61fe6f31b22ee18589e44921121e8bb4403af7ff23328c3a51303ad2102d231804e7e00bf0bf00039910f2b35200bf00004004e04e0002fe04e3a23af3a51a612e3c67e00ef04e00037842b699698, 0x57e12c00004031c12c0000403cc1190000408b11080003af3326f32fe1af2241fe1b21852d33d70ae1c83188156581a63992f53ad27024e5b50fd0003990e40e40000483326f32fe1af2241b287a0500d80a83182f52d33ad1a619c17b55c0e4, 0x1463032c68cd3993c90d53c367e0c66d739415f00006030c14600037863676d1e89098e421b01131f42b6996980a60bf0e412c12e0006f32fe1fe1853328ab2000481af1b22ee3c87ec1237ff0fd8af44010811928c12c2436582081eb3992b3, 0xe90ea26d2136fb17381f7c28f87cc15f4492110bb29b3dd28c6583373113992b360a12e0000840dd6361fb12e2590ea1736fb81f7c28f72618fa7030e98f84022136f313909c37876d1e89098e421b01131f15142b2fe0c244164665b65802e, 0xa80d27560ab2bd3ad4031a60c40da0d74207b33f518d16b3070d700008463676d1e890e69842b1fb9098e421b6cb01131f12e67f68c37f35943275938f4276c828b38c67e12e0006360841fb76d1e89098e421b01131f42b6996980dd37812e, 0x65b0bb1150bb0000601151150000bf0e412c12c00064e4270bb28b0c267e38c6d76d61630c20000403fd1630003bf01e63a34415f0000796f30650bb2fe3320c20481852ee1b21af1fe2128ab7b83e62600131c831886e2e41d30ae7e03ce8a7, 0x2df28b79f78d8e167e65166378534b6907870c20bb00078878a0c20000dd0d763676d9098e415112e0841e86e13bf15f65864e37a37f8f131f65b3820bb34469169b3640bb0000c237f67f7a767e28b64f6910bb0bb00037a3598f169b12c146, 0x6f31b22ee12566906567767879e16d15517b44041e44921121e3af7ff23326a3ad3fc3fb1a319b16b4a81bb00004028717b0000401551550000401de16d0000601f616300012e7920dd08463676d1e80d76460bb37867f37f75940e66078f6cb, 0x76f5fb3806de6e838c1bb21f6b33f034d6a91bb0007926ca79177f0f57a08cb0a33806de38c3796e83861256690080573653616516891bb3673f06a91bb00079279177f0f57a03806de3796890856e80898cb1631af3e626030f25831a2241fe, 0x21e2252a22987ff3a526a60f2103180cd7e05260f80bb0007927a079177f0f56e517d6e88cb25876d1e803b78512566968721f7876b334d1de00063676d1e812e7927910bb6ca77f3bf7a044a0f58cb0a32946d73862580dd1256690086cb084, 0xf58cb3560a36c92940dd00008463676d1e80dd12e7927910bb6ca44a1257a077f03b6693bf0f58cb7850082581630a31852ee1af1fe3862943e62602246d731a30f1bb6e537917d38c6e81de36536168578734d67767879e16d15517b440211, 0x28e29b3dd3473e820d3241600151304293f72a216d14c3ee14c00006025b16d0006f32801b21af1fe1c822622487a86c8c53d70171550006ce1df4323806de6e841539538c67e12e00066b65403403400076d1e86ca44a1fb7927917a077f3bf, 0x1a147512e0001551a30170ae1a30003af1af2241fe6f31b22ee08906589e21121e2253018bb8c54407ff7ec23326a3ad4243fc3fb1a30b716f4287b345e7ba4017cb3db0e21134751a30003866f30ea13985426d2131153df08d3b889e449211, 0x6f38f165366966b63d06534b0346cb1df43212e3806d76c96de6e838c00f90b08967e68915514c1851b21af1fe3e62602241a33f187a3ce8a74490507560ab0e61170133182bd2382fe1d343d3f38198064033ad0c41a60da7ba4207b33f516b, 0x3df6fb17308d3b844110e81f03102e7c24093c92108317ba40f20720b14914c0001130894861490003753326f32fe3862801852ee1b21af1fe1c804809b8ab7b887a3d71187ec2003af44024339d1232a22981fa1f314958109b0006ce386910, 0x79263676d9098e41e83669123c064f3d33801bb00063676d1e80840bb0dd9098e491035d7926ce6f36696460b634400c63a6e18e13ec37a00f08538978564f6a16d78e736e7873a767336132f6742fe33209b1a909c0e90ea1398542131f88ab, 0x8e491035d7926ce1bb6e838064f69137a3c063a3663440341bb00079263676d9098e46ce1e81bb6e13ec1e446464f1f63440341bb0006ca23537835d6cd63a37a1f60003ec6e11550aa1de1e40000850890650ea2803df0e211310e48b1de000, 0xea1736fb81f7c28f72592618fa7037c93b20e98f87cc3b83df21371a09c2fe2a84411fb03102e6e13a14093c90852108317ba40f20720b1492050000603f41fb0006776af36e1f800079267836e6b26743667878e17851f600063676d1e8909, 0x89e2d12db62021f00000f67767831d2140007926ce2051a92120000896f30e92590ea1398543df6fb17308d3b811381f7c28f72618f88fa7cc7037c93b220589e44917921128e3476e114820d1303f742916d3ee1a105b2050006f313908d854, 0x402e212e00063676d1e80840bb0dd9098e491035d7926ce12e14c1bb64a66b11f0d634437a00f66764f65c39546467e3904153611f61f821228009b21409b0001af76d1e835d79221436e6af6b231d21f2140003e626030f79231a6f3801, 0x1e86f335d09b79f36d64f6a290b37a3da6e607e6cb8e178500f0e92590ea24c2d16fb17381f7c28f72618f88fa40270330f12e00f00070f12e12e00033c4172f85a412e00000f79236d14c3676bc78712e67300f00000f79236d6776bd12e14c, 0x7871f60006ca3786ce6cd38636c6a038d6a16c13677826757877847861bb00091079267a36e6b267600c7878e178514c00091079263676d1e838f79f36d64f6a267a90b09a07e6766cb7878e178509b0000840bb63676d0dd9098e49107926ce, 0x3801f63bf38e8e165478521267a36e67678721200034c66621236e6a139567e6513492120006f318b1b20c33587873a767336131b33240a7e486c2211c81a921200069b91079279141536114c3666e18e17811bb78567e3956396a13f036e675, 0x86c22112f1c88151863ad2650140140002e73861a618e18618600063676d9098e43ec6e19107926ce1e86a167738936964664f1e44641e40003ea3ef78721400008400f0bb63676d0dd9098e409b6946806ce69b3589107921e837a64f689464, 0x66966b09e07300006007301400063676d1e80840bb0dd9098e46ce91079200f69b35809b68069421201e6e18e13ec7852148e81e43677870146901f600f00018b1af2246f31b20c31853583867873a767336131b2fe33240a4657fe7e47b32e7, 0x1f64640dd00063606c79276d1e80841048e17850dd78735869a0dd00063676d1e82961f131a0bb36d0841046808e17857873a767336917864f63a8e769041569a3610dd00020232e2ab5700bb0001e930f28a08408400031a2961f156d084000, 0x3311f0006366ce06c7926ca76d1e809b67a68069436e46464f37a9123ea11f0006366ce06c7926ca6f300f0141b20c31d18013321af2603e618576d1e808429636d1f131a1046800bb6e13ec0dd3676a138964609e66b11f34c22d37a66764f, 0x76d1e811f35d1e930f28a6a21863590531e409a64f4648e736e05300006c7926f30141b20c31d17e486c1c86bd6771a91e400000602505365305300017846618600079a20a1780000dd6366ce06c7926ca00f11f02525d6e13ec09e3676466a1, 0x1b20c31d17e486c1c876d1e800c6e18e13ec03378578767635d3446a22721a91860006bc6ce06c7926f30141b20c31d17e486c1c876d1e86b26af3bf35d1a98e121478511f0000dd6366ce06c7926f300f0141b20c31d18013321af2603e6185, 0x9e3640e465b41f3031e07ec58d18600069142737f11f00070f7b50dd00000f6ca0736f30141b20c31d17e486c1c863676d1e86ce06c7920dd0536bc11f1868f138f79f6a21df1a96cb1628e17877850530006bc6366ce06c7926ca0736f3014, 0x64f1861ba6b66bd3681a902522d6e109e1b664618600067a6773591a900063676d1e87920738f179f5fb64f36d38f6a26f30141af3e626033c1b20c317831f1fe1d18017fe1d30dd7fb6bc3681620027877858e16cb76f42711f37f35966469b, 0x6e40023681886b309f09e10c42002c6460ab0d93b93af7ec4858b04111f94051700006bd7926ca63676d1e837a64f79f0d536f1a902522d2cf17035d17000079205300f6ca0736f30141b20c31d18010487e463676d1e88f131f38f79f36d6a2, 0x64f28b00f40e37109e6da64a0d60d600079215f6a28e135d7856767871880001866ca0530796f300f0141b20c31d17e486c1c83df0ff0731fe8013321af2240dd12f86e0487fe1d346518563676d1e81ba6bd17015f6a26e135d20237867a6e3, 0x1e879218617034c2961f131a3660bb6e163a37837a6e317000018679205300f6ca0736f30141b20c31d18013321af2603e618563676d1e81706bc18837a64f79f0d536f1620027877858e13352b12060d637f6941e930f28a56e1700000536ca, 0x69942b21b01131f18664f0d628b37f67e67f38d0a664a0530006f30141b20c31d18017fe2d33321857e486c1c88150dd7fb1af22412f3992f50e43af1a63ad27024e5b518600005300f6ca0736f30141b20c31d18013321af2603e618563676d, 0x538e490944a0d617069506c0026cf69842b3873773593220016e12c52d616c8c267a6b331a1f400f0007927910f577f1700000a67927a06802580840d600069506c0026cf69837e3596800a60006f300f01463676d1e86ca053170695002698, 0x64f28b6a069467a37f91137165c6da36b1b60001a979e0d60001e869506c0020539098e46ce21b01101100069500242b69806c6ca6cf3873773596a06e12c52d636c8c267a05300063676d1e86f300f0141851b21af0c33e62601d1801332, 0x6cb91165c36b1e46ce28b2dd67e68536536469a1e40003666a205c4648e700c36e6b21e40003666a23876a06ca91264f0d61b66ce00c4648e76b236e1b60003876a00d664f38228b1b635968937836b67e6da1e437f1b600063891134b6671e4, 0x3161f600006027a1f40000d709e0d700063676d00f0111706ca6cb7923669121e83bf1b66a23876386a01e46bd3516ce63c64f28b1e900279e16264666d1ea1ea00000267e8f066e2dd34468569a3641e90001b60023666a23876a06ca91264f, 0x3826cb6ce63c28b1e936a1ea0d766e2dd34416816800069037f69a0d564f28b6856581686670d71680006f31f41b21af1fe1f63e62243af2021308883a520a8ca1682121680000401ca21200004016816800004032820a000040242202000040, 0x6f30141851b21af0c33e62602061d11e03353038013322b128156b2060000856f30ea28021306f3df10e4100f11e91ea0002454491e92fe1e900006044b1e900000f63676d1e80113bf7923666a23876386a01701e46bd3511b60026ca91264f, 0x45e7b342827441a0610001af2603033356f31b20c31fe18567e2060850892fe3320488ab2b14432812007fe7e41d33df86c7cf1c80f110e41006b0690611f51fd4d10610000c356b4d41dd0c01a80e127d12a4cf49e06106100079c061061000, 0x2118bb8c51304434407ff3fc3fb4562331a57cb4244017ba45e7b342827441a06900063867e1ea1af0613e60610002060896f31852ee1af1fe26022406180189e44921121e2253018bb8c54434407ff7ec45623326a7cb4243fc3fb4011a17ba, 0x2fe3328ab4432004657fe7e47b31d33df21286c1c810e1493af3c88b00dc7b902c40520706b0690001c810e1af1850853ce8a70ab2bd4204037ba0da20706b14900020b14906b0001af2242603e61fe1852060896f304839f3a57ae3f180189e, 0x3661e81703bf1e46bd6a23876a06383516ca91264f16838065036a05c00c6461b60021d76853826668e746479e1626b66f366b65c34469a0610690e971a2131e90ac4040610000600ac0ac0002060856f31851b21af1fe0c33e626022406920a, 0x2243f187a3ce8a74490507560ab3a81170132bd2382862fe1d33f32002ba4034060c406100006509e0896f30ea13985426d2131153df08d3b889e44928e29b0e211334741f3ae16004d1303f742916d3ee16b1a147506900063676d00f011792, 0x5401044f0dd7ba4200540006ca0aa0d71680000403d61600000408720ac00063676d00f0111706ca7921e86f33bf3669126a264f3873826386a01b61e46bd35116805c4643808e700c66665064636a06109e8f01550691851af1fe1a33e6260, 0x6ad6b379d29631a01063a1f10bb0bb00006163676d00f0111706ca37f6ce0aa3866469113906a10aa0001a62fe6e16ca63676d1e80b66606ce79f28b0d53713782fa1a239a2f66e456719c0b60003f11af87a1c80ab3e62607564496f31b20c3, 0x6e46691fe1d31853ce8a72380c31e80bb35b1a26b31a834c63a35d40a69a7e40e41ba3a70aa0007926a21882d71ba45b1a80003691526ad1a20006360616e176d00f0111706ca6ce3786e337a1af2603e66f31b20c31857921e86a091137279e, 0x91179e6b30330540aa0000616e163676d00f0111706ca7921e86ce3786e337a0aa0d538f36d6a20aa00063676d00f0117921700616e11af87a1c81686466ce0546ca3786e32df6f34490502243181b23f13320d80a83ad0b60aa67f8f000237a, 0x2380d21fe1d32fe1c80133e62607560616e163676d00f0111707921e80b613637a64f4648e70891131497b33f51a105b1a80006ca3787921368e83671881360006e36e43790b60001af87a1c80616e163676d00f0111707921686460aa3866a0, 0x1311202e35610470007b34651af2603e62ee1856f365167e5670474b50288c864463a34935d08c0470003846a01d76a26ad38f3726e71e400079d40a63a1d70000aa66b1af22487a3186f31b23f14493320500d80a83ad1a60c31601853ce8a7, 0xd21600a84033ad1a60aa66b1a86ce0793780ff6e36e42df65237a2f633819c37f0474207ba0da1f913135d38f08c6906e70027871a24486773640e40470006a263a34c1310001706ce6ca37f1af2607927b34653f518d1e404719315c182633, 0x6e117079237a39a2f621c1366776e43642d324e2705b513600079235d40a67a6900020aa0001af2242603e66f31b20c31fe18563676d00f0117921e80618e17856e11706ca3f187a0ac3ce8a74490507560131c83182bd2382fe3321d30d80ab, 0xf0111706ca0616e17921e88e178538f35d6907870c278d78f6460020473af1af2246f31b20c31fe1850aa4657fe8017e47b32fd1d30480ae3df86c12f41f8b066b1c886e8151a67ec0dc3ad41102c4051366e33713086ce0aa0002fd67a08c, 0x27441a19c0000616e163676d00f0111706ca7921e80aa1363786ce46464f37a13163a0340aa0006ca3ec6e337a13166b15113600004763676d00f0117921e80618e17856e11706ca35d38f6907870aa3673ec14a2692c40481ba0aa00063676d, 0x27421b0000403c72060000402c81f50000408851f10000891858ab1af2246f31b20c31fe2ee3b689e21121e2253018bb8c58cc4407ff7b17ec22623326a0d04243fb1381a16f219c4281a87ba4017cb3db05b1131e40000403c51a80001a1089, 0x63a03421c00037a8e764f21b0000851858ab3af1af2241fe6f31b22ee1e42fe04841f7ec12318a87f7ff21b1d32c43df86c43b1c84260dc10e02c41140520706b1e40006f32fe41f7ec0893af1af2241b241e8b21f11f52063fb7b31a142641a, 0x6520d76460b66e36e437a1e879213638f6e81a21516f31b20c36e17fe1d140a0101886b314a1880000aa04763676d00f0117921e80618e17856e11706ca3786ce3866a01e421b21c35d21440a8e83767fe8010ae9116b364638921f0006ca131, 0x35b18889e2f51010aa0002ee6f32fe41f7ec1237ff1858ab1af2243af87f1fe18a0480791b21d32c47e03df86c43b1011c83188154260dc1a602c4113ad4052031f92706b34486732d324e5b510100006163676d00f01117021f3ec6ca0aa37f, 0x76d1e800f01135d08c0616e11706ca3786e36e40bb38f89e79269067337f14a6526b30d70106461010003640bf0bb00004706163676d00f0111706ca7921e80aa21f3ec6e36e42df0b613637f37a35d38f65267f08c6e80d78f00021a26460bb, 0xf0117921e80618e17856e117021c35d0bb6ce3ec2143868e89110906a164638909000063676d1e800f01179217006121c35d08c38f0aa33289e0473b68e17856e16ca3780d56e36e40b61a20bb10100278767714a0bb0000aa3320473b6636, 0x20d4291303f716d3ee1a105b0900000616e163676d00f0111706ca7921e81af1fe2240473af0aa8003327ff3b689e21e2258bb8c53cb45673e1307cb2333fc3fb4014247ba45e7b342809037a64f6e33786ce21b46419c0470000aa33263676d, 0x8fa7037c93b20e98f87cc3b821371a09c7921e837a21b64f4640902fe2a844103102e4093c92108317ba40f20706b0aa0000ea3df2801130896f313908d8540141736fb81f7c28f72592618fa7037c93b20e98f87cc3b889e44921128e347148, 0x1010000602a40bb0000470ea1736fb81f7c28f725963676d00f0117921e80618e17856e11706ca3786ce3860aa21c1d735d2140aa00063676d00f0111700616e16ca3786ce0470ea3df28010e0856f313908d8540141736fb81f7c28f7259261, 0x610aa6e32df63676d0111706ca3ec1e879213638f0d50b637a04718b6ad6f30140e90ea1736fb81f7c28f84022598f72618fa70332e2ef8f51011886a06e41a26e128b38466467f0d70026462a90106b31a100037235165118800064463c0bb, 0x3b82802ed6bc6bd29f0aa0008e49090a679200d7a06802580a379d38606100000f63676d1e86f30117921700610470e92590ea0146fb17381f7c28f72618f88fa4027030aa6e32df0b613637a35d32e2ef8f508c1011a165167e34904700000f, 0xea79212b49067f21f0002800ea04705710179249042b1a100063676d1e838f0ea1736fb81f7c28f72596ca00f36d79f6a264f38790b3796a00aa35163c04166e66d0d71010006f313908d8540140ea1736fb81f7c28f72592618fa7037c93b2, 0x63676d1e81a123439964f6e365c6cb23f38f10177038279267163a3531a10002806ca6df43237f0696ce66906c8f123f0000476e61a12806ca63667e21f1016536df2348f166966b0340696cb4322340006ca06c6836ce6cb37f432234000280, 0x4717b724200004032921f0006ca0476e600f63676d1e81a16383873866ce21f23423f8f113138f1a10006ca66b15123f0006952340026cb67f37f43224b38f6a22340006956847a62340002800ea7924906a442b67121f36a65121f0000476e6, 0x6a23876a063879f64f1af3e626033c2246f31b20c36ca0d735264679e0d66b36bd00234a29d3516871626cb66d05401003f30334421f3af0dd7bc1783b61e009f12f7fb3df7d186c1d54201a641f1c858d2423ad05400070f2422420003437d2, 0x7921a11af2603e66f31b20c31856ca0476e600f63676d1e838f33c36d79f6a264f38790b2df6386a023f05465265f37f30334468c08c00268d3641860bf67e3323732b62810416bd7e435137221260409f00023f00f63676d1e838f79236d, 0x2603e61fe1856ca0476e600f6366f309f6536df8f166966b03407323f6cb6ce1df4323863801556386a079d0dd0573d267e3511a33f187a3ce8a74490507560ab0e61170132bd2382862fe1d33f32002ba4034063b509f0009116a06bd36a0dd, 0x48b1a10001de1af2241fe6f31b201316287a2833af3fc19b1a516f1781780000650850894a81780000403c416200004763676d1e86ca09f69506c0026ce69869942b67f68c68437f3596cb2347597a36a467267164e3e434d09f0001a11af224, 0x34403417800000f6363866a063876d04706109f6ca6538f105779d66966b03407323f6a23d29116cb1df3510d64323808e765000218168767e0170170000890656f30851de1b21af1fe2241781a11c822687a86c8c53d70170170000e211310e, 0x87a86c3af1e47bc1683323a521e1780000404251680006f31461b20c363676d00f0470616ca16803f1c87e486c03f00000f6363866a063879204776d1e835d01736d79f6a264f37907e6cb17865e3516bc6bd8ed01700063676d00f0470616ca, 0x1e08060411e43a54657fe8017567b31d314901700004040b1e00001781af2243e66f31b20c31fe87a86c2831e41a58a47bc72c3fc3fb3f280044021e7302333a57cb4242d21d419c7ba42845e7b31d500004087c1a50001af2246f31b20c31c8, 0x79f38764f42763839937f10105466401700079263676d00f04706109f6ca1e83866386a001768008c38f36d79f3586a264f3796e531f07e09b6cb00268d6768ed6a179e6bd24935164665565e14621f1af1fe3e626022403f6641d50133183d8, 0x42b63676d00f04706106c6ce09f6ca1e803f28b79f67e0a903f00063676d00f04706101706c6ce23f6ca31f09f69500240c42b69969864f42718637f6640d712c65b14603f00063676d00f04706109f6ca1e87920176ce31f37823f6e18f115f, 0xf0470616ca09f01769506c0026ce69869942b40c31f23f03f6806530d56db35937f09b67e28b64f66418612c0e92590ea6fb17381f7c28f72618f88fa4027033033d46a467137200f00005437c34c6a018109b0007920a9054000017695002, 0x683df6fb17308d3b80ff10981f4877c203f0478f72618f88fa7cc7037c93b209f7ff2b328c2445202a80d329b60a31103f0003c90c609f0000600df0470000600e703f0003787926712cb04c36b67e28b6640d735265a0170006f363676d1e8, 0x5f10470001856f37ff2b428d60a7ec3012fe2f62d45f10680006f32111232fe2f62d47ec31362604700067e28b42737f6640d765a66968700211f00f69436064f0796f365331f8f138a6996d61863b912c09c0e92590ea13985471a26d280213, 0x6e16f303f04709c0e92590ea13985471a2802130148ce2f36fb17308d3b881f7c28f72618f88fa4027cc7037c93353b21bc69935f6d609f7ff2448962a824f29b5cd31303f0006f31852ee1af3e62603350477ff2b428d0683133012fe2f62d4, 0x36634c65306800039a39931f0470006e100f6f367e68728b00264f42711f37f69436003f6d73de38a6996e50470682131fb2fe41f03f0006f380189e1792f32d140d2563e626033530f62506800067e28b68700211f00f42737f69436064f, 0x1703f37c04764f65839128b0d766b0680a96e50f50c66b56d70df38d3101851b21af1fe6a00c33e626022435133564c2023032830131e02b14432817e46022120170006d738d3106a035164c1f40df0003983886c00c60001816a03987a70a9, 0x8003327ff80189e44922530120a8bb45673e1d17ec26a2337cb0108c53fc3fb4244011017ba45e7b342826422312c0006ca6cd18d1010003b90790ea2803df0ff1090df0e700079b4980df00001703f2df65c6580d703f0000d500f6f33786e1, 0xdf0001af4403af1fe0796f32fe17b1197ec1f51647db4337b34262642231640001856f31b20c37e47b10d01386f22628ab7bc1af2241fe0131c831886e15e3a50d28cc1581580003df86c1c80ff1090df0df0001af2246f31b20c31fe2ee079, 0x45d1790000400800800000601f20e700007900f6f33983880c66d56d36bf3863b90e71852ee1b21af1fe12c0c32248ab0df7b17bc1580d087a2831381a53fc3fb3f26f244010116421120a8c57ff23322642415e22f3db4197ba1a8428264223, 0xd00101386f226215887a2833d73fc3f244010116421121e8c57ff23322642415e22f3db4197ba1a84282642230100001af2243e66f31b20c31fe1853df2252127ae86c7cf8af2fe1c831886e1d30807cb44f7ba16a1b53c81d1179179000040, 0x3916f36d76d60e71851b21af1fe0c33e626022433512c2b10106763a72fc30f28a4657fe8017e47b31d32fe0483df21286c12f6091c886e1f60803af41f7cb8b07ec0dc4054112031790001af2246f31b20c31fe2ee1850798ab1797b17e47bc]
private def sub_c_0_8 : List Nat := [0x7ec3a526a0e72330d01683fb42413810115e6f222f3db4197ba1a84282642230e700070f4160e700003f0170d500f2df64f6e365c3713910d737f6696df67f0026957921700680df6d76d66b51790e736a12c6750100df00069517079228b00f, 0x1600131c81582bd7cf08016a8d87ba1010006f32fe1af2241fe1b22ee41f7ec1231798132437d139d1508a412d41e2063fb1011641010000403ca1790001858ab1af2246f31b20c31fe2ee07980189e44921122530120a8bb1d14403af7ff7b1, 0x7901031a29668d69028a30f2d412d5da4657e403d3df86c0b51c80ff1094960100002962db31a5da12d00028b5fb76f6cb0016d76d612c6b501037267501000078778900778b78f78d0070001af2246f31b20c318504810187a0ac3ce8a7050, 0x6838f138b6d66d700113612c0e71013954153846c078f8e178d7850070100c201000003f00f0df67e28b64f5fb76f6cb2c523f6838f138b0176e438a0011366d76d612c0e71014153843956c08e17850071af2603e66f31b20c32ee1853b90d5, 0x1703f0df67e28b64f5fb76f6cb2c56836e423f8f138a38b6d76d601009c0ea13985471a28021301409f3df08d3b87ff01524481740044125004a04d3ae42913014816d3f73ee15e0100000df67e28b64f00f01703f5fb76f6cb6e438a2c523f, 0x22304d0006f309c0ea13985471a28021301409f3df08d3b87ff01524481740044125004a04d3ae42913014816d3f73ee15e04a0000d539739164f5fb38a01744d37f66403d11f69436503f00035b34a63803d00037876f6e46cb01700000f6f3, 0x1856f38b21d37e07df11831886e1580802127cf7cb44f7ba16a3af3c88b07ec40541120308000004a1af2246f31b20c31fe2ee07980189e44921130120a8bb1d14403af7ff7ec3a526a2331683fc3fb42418d15e22f3db4197ba45e7b3428264, 0x4a04d08004a0001853328ab1af2246f31b20c31fe0801c820687a86c2837bc2c43fb3f218d1640800006f36d76d604a1851b21af1fe0c322404d3328ab0801c820687a86c2837bc2c43fb3f218d16409f00004a04d0483321af2243e61fe2ee, 0x3320bb8ab3304027d032e0b50006f303f09c0e92591398542130140908f58cd2ef2c608d3b82fe08044102e89a3c95ac1d30800000608950800000400f603f00000f01003f09f39804d0193bf35d6e168037838b6e30100006d56d304a04d000, 0xf39838b0c66a063864f6e36546e18e13493804647856e86663532140800b51af3e626032e0df89e2113014402ad7ff2a27ec3256130b50001af3e61853986f32fe3322f22e88ab1e41d50ac3ce3256310df0006f30e925926d0140908f52ef, 0x3188193ad18e1011090001a63971972f15651010001af2242603e61fe2ee18539738689e21122530120a4402ad7ff2a27ec3253a526a6132103180cf7e05291000cf00068965c34a0f600079221c01e0e70000196801706cd6ce75738608c792, 0x6e86660893536a214c34a66b63910909c0ea13985471a28021301409006f3df08d3b82fe11305244102e3c92042101fa0e81ea3a14920520000ed0e85100e80000600520520003866f31851b21af2240cf2fe3320482e88ab1e41781d50500ab, 0x6e16851b60020b50001706f328001420506f00001979200f68008c1703646cd6ce3867570b50e737a21b64f3804644153976a06383490f666605235368514c00205200008c0196801706ce6cd38600f3976383496a00850b57577926f3380464, 0x39b6910e800005201979279100f0b58f105705d35d0e838735663d0b50006536a26d06c938679d63d39777f6d62940e80000197921706ce75735d0b521c6a23660b50000191706ce75735d38636579200f37a21b64f4644153976380f606f109, 0x24963839039543267e3106cb3996e31360003866cd8e47682491b16e76e839012c0003600b58f135d05d0ed0006956980020b50000100190523650b56cd7718e417035643635d7680576d06c93902496e86df0e838337b651052000638310362, 0x3113370152b328c60a15e00000f6f31851b21af1fe0bf0e42242fe3320480fd3af3c88ab8af41e1088b28887ec1f52063fb87f7b315042615800066969869934835f66b6d76d606524016b08115000079c08126b19649c0810007870c20c2000, 0x6e86df3893107a76e178c68765a39b6cb00264f6641df69109e7710c278503b15e34d7a313179169915826d21311544921129b3dd3113370152b328c60a13600009e6d03796870026a26ab37615246967813179115826d21311544921129b3dd, 0x24b2d63ec12c00007366b05d66900f3976d62496530520106e178c6db6cb3906e86df7a767e68739b0020c264f1df69178503b79169915826d21311544921129b3dd3113370152b328c60a15e0000100526d06c912c65300f6383976d6249136, 0x7366b05d66900f0ed12c6530106f33566cd6ce0343866cb4321df8e74151550691852ee1b21af1fe0cf8b22242fe0482e81d30ae7e087a0a83183ad18e1011360000106d065305200f6a26c912c13679d3533974696d613115e3896df390, 0x2ee18589e21122530120a8bb4407ff28d7ec3132b823344160d3ad0d404e52304e00039b26d21311544921129b3dd31133e0152b828c60d1580006950026990b507366b66967e39b64f15826d21311544921129b3dd3113370152b328c60a155, 0x520106f366966b0731366950b50029106998e43de35f76824916c4344156e86df38915539964f39b1581851b21af1fe1f62243af04e2fe3320ae41f8848ab8af1088b27ec1f528320687f7b33fb1504260730001af2242603e639b1f66f31b2, 0x30332259e0730001866f31851af0bf3e62603320e40fd3033222812a07fe2c62e55d60fd0008e476800f3de3896f367e39910864f6581581851af1f604e3e62601743320ae3032812a07fe2c62e55d61360000a938d79d10800000f0ed12c653, 0x6716726d035336c06c67e64237334d67f65a3890fd00005201000f6f36530ed12c0738f16950b50023599106996428e43de35f76824916c4344156e86df38913639b64f1860fd0e92590ea8cd0972c62e56fb17381f7c28f72618f88fa402703, 0xb57923666bd15066634466966b3d31550006a06383511500006a221c36613600007305201000f12c13669569900212c00000f3607921706cd3596a221c3661360003603de35f6d60fd1706cd6ce35812c00069500291016c0f53778c38b37a3, 0x6e83cd20b07300005201000f07312c0b57921706cd6ce75738635d13637a21b64f4644153976a006f00268904c67779e06f00000f12c0b50100731706ce6cd75735d79213621b37a64f4644153973803860522363a736e1553ec10906f06f000, 0x85471a28021308d0696691e912c13606900006082f13600006040712c00068037a6f308510909c0e90ea1398542802130140903df6fb17308d3b82fe33210e81f41f4418ab7c203102e4093c92108317ba40f07320707300069a69035867c380, 0x2a312c1c886c7e47bc4431a36690690002ee6f30483c87ec1237ff3322fe1af3e61b21853976388a48b20e61170dc21286c2f10ae4525f86692aa28151b12c0003326f32fe1af2241b218538687a0501c83188152783ad18e1011010006f3139, 0xf3976386a006935204c65c06900001006f6801706ce6cd38600f3976a063875779237a64f46438021b08c3580526f36a179e67700223607365c0b63666bd1506666500dd67e0691852ee1b21af0cf0c33e62603320482e88ab1013c87ec123, 0x62d89e07300001006f6801706ce6cd38675779205200f37a21b64f3804640694153983bf6a06e13ec65404c07318b6bd1506660800690003981851af3e626032e0df2113017ff2ae2a37ec32561307300006f6800101706cd6ce21b37a386052, 0x34c6e81af6663e626015032e0730803321e40501012e70690001af2241fe2ee18539838689e21130120a4407ff2ae7ec3a526a2a22103186137e00ce08008000010a2ad39752908000018b1af3e626032e31a6f31b20c32217e41d72ef2db332, 0x52b7b31433f505b05b00039b1f60800003321850482ee1fe1d37e01181c88157b83186f31b22d32fe3af1e41a66e73ad39b2fa27524e5b707300006f68001000f7921706cd6ce75738606901e0e76e13ec8e139838b78564f65421438046418b, 0x40f46d20732e06b0bb66306b0000602bc0ce0006f32fe05b09c13985421301408d3b84411d302e3c905b0003326f32fe1852ee1b21af1fe0488ab7b83e62601d37e07df1181c831886e1120733ce8a77560d20a82b53ad1a60806e7089113149, 0x6f33322f205b06b1852ee1af1fe0480508b217b7b84403af1e41c87ec6e711812318a39b2b82437ff28c1eb20c58006b0003326f32fe08509c0e90ea1398542802130141158f58ab3df08d3b810e41f4414020ce03102e4094423c97ba210, 0xfd6397946a16d71546c791138b6e12d668337b64f65406b0586e70900100000ce0900900002117ff44989e2ee1af1fe30120a8bb3e62602244407ec26a2333fc3183fb4241d519c0ce4287ba7b345e0ce0000403bd0ce00069500239b058058, 0x38976f6d75fb3910580006950b500236069935f3de6d63890580000106ca00f6e77596cb00177f7916950b500269935f0523603de6d63890520000190106ca68005810564f05200000f01005206f68008c0696950b500235f9106947718e4768, 0x26d21329b01531133728c2b360a06f0006950020196e18b30f58c367167205417235337604c65a6e80eb39b66406b0006806a81706953e10020690000106ca00f0520906e80586806941700026950520006ca77105879279135635d77f6c56cb, 0x8164f6d738a01500016b0650b72406e80813916d70b700030f2d179228a12d06f0000106ca0526e10696cb2117ff00f6950190b500236069935f06b4326e54156e806f64f39b04e26d21329b01531133e28c2b860d0150002117ff3991860bf, 0x67e6510570520002117ff44989e8010106ca77100f6f30526e16cb06901579217035625812516335d4326e56c566966b1852ee1af1fe22530120a8bb3b60653e62602244407ec26a8c52333fc3fb42416b06f4567cb4017ba45e7b34282400b7, 0x77e0150000106ca00f4490150526950190b50022d669967f6cb8b306935f3604156e775943200542700839b04e66b67e0810050000603b10810006ca79279117000d12577f6800ed6e66df66966b3562580a30086c54153903976c979d37b384, 0xbf0000653326f32fe09c0e90ea1398542802138ab3df6fb17308d3b841f4410e281f03102e7c24093c92108317ba40f1e13c10b700063f10837c37b69f1526ab6a734d04e00064266439b67e10837c0220006cb7717594320220f578577c03b, 0x67e39b64f1860b71852ee1af1fe0480e43e63c82d27ec1237ff28d0bf2c41194402432b32081eb57e0150002ee6f36950026990b50190e40483c87ec1237ff2fe3e93321857b81b286c8af1c83188152f51a65f13ad0bf24e5b50bf00070f227, 0x33218b40a0807fe07304e0000196836ca2d66e10016950026990b533277116c24a6c369d6d637c37d1b13676ae05b40a7fe0220000b500f69500269935f0196f30052fe0106ca3602d43de6d616c8b30154156e867f05806b0a624963f02204e, 0x26946800b500f69935f0053320226e741508939805363f0651de1851af1e48ab87a1780131a10220000106ca01901568006900110564f2d66e16950026940b500f69935f0057710227946d704e05305b63f02200067a3d236736f6a705b000, 0x7e486c2123df1fe7fe1d34657b38ab2fe08420004879177f12566b66900800f0520586e81e41490220000106ca00f0190156800696e12d668302204e79438d01500069500205364237c8c26a067a36c04e0000190106ca0150692d66e1085695, 0x1af0e40ab2760735b808007300070f1ac08000056d6061c50730006e86803650570e806b0003831b137b65105705b0006800ed4153903976c979d37c38467e6510570530006f30106ca0157921706801631b20c31af3e625818500533226006f, 0x7b31d321286c12f1c88150226e50536e805b79d7947a706b67e68739b00278764f6912f52d45da2da0733e941f8b01a41a67af0dc5f13ad6290840890b700500070f3120b70002b422954c08900079913f0840005da39b6916f31b20c30481fe, 0x341df6cb0100000057a06ca36d00f3933916a209f3826cd00800000f6f30106ca7710052fe33201579279117000d12505277f03b6800ed66966b7853562581630a30086c51851b21af1fe0488ab7b828a2960c33e626030f06f31a4657fe7e4, 0x34a6380e87940220000057a06ca36d00f64f6640226cb6e10156cd6ce90b75865e38f21c35969100213b8ed0cc6a11500333976d60340005fb6ca1df76f0d765b02200000500f31f38a09f39838f04d0150000057927a06ca34405d23f63b79f, 0x35f06f7a07a16713741720220006950026ca91009f06f00000500f7927a036d6ca00864f66402238b39a6a237a6cd63b0d709f34464939704a6b691138535c67e02200079200866464f0057a06ca00f0100150226cd6ce6cb3860b6034365691, 0x7379200864f36d6ca39838f38b0896d301524990b0bf00025835d6ca05d6c16d56d434436008408900008439367c38b38a6e56e63780840000d565339138b67c0840006950b500236069906f35f07300000500f0226950190b500236069967f, 0x1500d66bc3670ce00000579236d0166ca00f6a20ce4156d76d609f4270330ce0000336cd0330005fb64f7926ca39738a0ce6cd6ce3da75838607e37a6a06cb6e60d68e13677857870ce00009f0ce38a0df00037f01744d0ce00000f005022016, 0x7946d603301600000500f0220166ca07379236d00864f5fb0bf6a20df6cd90b3da0ce38737a3596e600201068d65e4153971506bc6bd36700800002200f0050160737920080bf0ce36d6a264f6cd90b3da38737a3596e601068d65e4153976a0, 0x89c5b60e300000f07301023f3446ca00538f36004d0840ce00039739809f0bf00066e66d0d703400000500f07379236d0086cd6ce75738638f7706a264f3da37a90b01067d6506e60166380223490340100006386a01503496bd04c022000397, 0x840e300038535c67e0e40006a063801000500f07379236d6ca0081500c16bd34936b35267e66428b0e30000e33ac8552561453e626035e3b430f33c3321d328a2b681a60c0c11ca7563e58a40c10006f379236d8f32480e32c324c2f82d189e, 0x3d0d70ce6a264904a6b610e6756bc36a9110e40e300079236d04a6b66f30e71851b21af2690480c33e62603321ba10e7e410e00028a30f2d12b010e0000601cf0e70006ca01000f07323f34403400579236d3780e36e137c0e46a215f36004d, 0x35c6381503490c10080000106ca00f0bf0e337f0ce09f00507379236d6a223f34403410e0d711304737165c44d37c0a90e30000e467e6a01503736bd11300066040e39c04767e10e00000f07301023f34400579236d6ca0080e367f6526dd002, 0x6950b500235f91006f0bf38f04d06f00000502000808c00f7920011830b58de35f06f0730000050206ca00f39838f3936c064f38b0156cd6ce38601500036d7920016953e100201000000800500f6ca07379236d01023f3440340bf0ce6a20e3, 0x50200080100156a208c6ca00f6f36cc76876e0bf09f04a6c035f6b638567e04737c6890026760e71852ee1b21af1fe26914a0480c32243321d31ba0c17e07b145b2c47df0d01c71386f46f20ce0000408660c100000502000808c6ca00f, 0x4b856c27d1f710e3e941f5b78b01135f303500070f2171130001af1853ce8a74032bd10e00000502023f0150080106ca0c11460e76490e30006f31852ee1b21af1fe26914a0480c32243321d31ba0c17e07b145b2c47df0d01c71386f46f20c1, 0x2023f6ca0080100156a238567e04737c65c0d708c00f09f35f6890026760e36b604a6491461af3e626030333c2246f31b20c31fe2ee18568f64f39138707906f2b60412814657fe8017e47b31d32fe2fb21286c12f5d96041c886e1c00352c0, 0x20d76760e36b604a6496481461852ee1b21af1fe0c33e626022433c3030358003327ff2b980189e44922530120a8bb73e2af2f81d12c63af72c7ec3a526a23301b61e7342101e33fc4242151134b816f1901b049b01b000040809113000005, 0x22530120a8bb2f82c64407ff2b97ec61e2af21527b28f60d5230c90e300000502000808c00f6ca01509f35f64f5fb04738a0df01769168700203500000502000808c00f6ca01509f35f0bf23f0790106a26f338738567e04737c64f68965c391, 0x6bc6bd0c10350001af3e600526033c6f31b20c318500f0206ca01509f03539101b0bf23f0080103030e33328ab2b60412817e42122e96041500350001af3e600502023f26030333c18500f6ca01509f03539139c06f00808c6f380189e449211, 0x7e43af3c81d32f12127d186c8b07af1103a82a35185f82a501b0006cd6bc6bd09a0aa0006cd64f37a90b6e63871500226bc6640cc0350000050200080106ca00f23f0bf01b0351460aa03415001b00001b00f0050206ca0bf008010035034150, 0x50200080100156a207306f79108c00f6f30ce01b6cd6ce77038735864f90b3da37a6e607e0166cb6386a078103565065565e1461851b21af1fe0c33e62240aa37237567e10d36b03367a6d60020cf68d2fe3322e80481090412811016647fe, 0x6ca0330bf00808c01b36401564f5fb0df66469103d03500000502000808c01b3640100156a207306f79100f6cd6ce76e77038764f90b3da37a0aa6e607e0161506cb6386a065565e78137514610d0336d66b209a67a00234a68d664109033000, 0x156a201b0330bf03539c04106f34900500000f0050206ca00808c01b03301509f03539c39106f3640106a20bf0410f63786850026580d723f65003466509b37f6da06f00004738a65165034906f00065163837c37d35b68c04100000f005020, 0x2131fb41f06f00000535467d0c833208c1851af0332b128a3e626030f33560903500004013d03300035465163804735b37c68934636508c01b00003434466966c0d701500000535535403400f00036536408c00800000f0050206ca00808c010, 0x4701563835b37c68901500000f65101506f0080053610bf09f03e07301500004738e68968038d38f6d407300006f01900501501b36136309f0150000080190056f308c01535401b6513630bf04709f03e67c38c68967d31f3780c86e12fe035, 0x8c68c36109f07e2541762d92fe33209c0e90ea13985421301418b8ab3df6fb08d3b806041f44167a0ff81f03102e7c24093c92108317ba40f1f944807e00006009b06000070f40809b00064b6470d707e00000835b38469106f00000f008651, 0x1528b67c75e04706f6380bf03e69111f37f39576f68d6d46cb8e16567850c278d78f07e36334464d6490d701500001528b00800f06f6380050bf03e69137f11f68d0197923956d467c75e76f6cb8e17850c278d78f0070476560173780796f3, 0x197927910080156ca77102017000d77f03b6800576cb3bf7850a33562584326c535007e0c163835b6778ed36e05b6e801500005700809b3622493906e867f0e805b0c10007946d76b38ed36e2d06e809b00067378707e00000801979200500f, 0xb579279135036d34c07e68005d35d0c163863d77f35624b09b0cc6e86df2d03107a76d639b3896916870020ce00037f3906c50cc00079236d6800c138467e39937b37c0a36e337f24b0c10006806e86df1b137c0a337878c6870c20c1000005, 0x3322fb2812b65d91100000050150ce0b51010206ca0bf03e69167f39c37867e78c3990c26851090008f16806e86df2580e31010006ca37835534863d37c65139b69176035b6870e300078c0c26876853990df00079279177f6a82580cf000355, 0x76f6cb6563448f168c00268d37f1096526380d738564813104a38f6d404d38a0df0000b50050150ce0cf6ca0df37835567c37168937f0021011096523a70d715164804a1106b638f3936d41010001461af3e626030333c1850056f314a269059, 0x4023b821328071a2fe2f62a844161d2793382370307ba16d42f0300000b57927910050df6e631f6e56ca77102077f0cf3bf6806de6cb35035676f07e6c527e8ed3896b36d73910df0000053550b57920150ce0cf6ca0df37810104767e28b75e, 0x7ff2b47ec3386031010000053556f309c0e92590ea13985426d2130148cd2c66fb08d06081f7c28f72618f88fa4027cc70330303044929b3dd8963372715c70300006f313908d8540140600ea6fb81f7c28f72592618fa7037c93b20e98f87cc, 0x8100078c6850c210900004729d67e28b75e11f76f1010000053556f36e13786e36e40476560301852ee1af3e62603031012fe3322c92f62811097ec1237ff2b45e90300001af3e66f341f61d87a0ac3381090001af3e6185005355211301284, 0x6f31b286c1c833286e1d35d80482fe1af7ec3ce7af0dc3af1107ff41102c1a65eb4053ad22e1cc5b256b1aa1100000407fd1100006f30e92590ea13985471a0140818ce8cd2f32c66fb08d06024444981f2383327c24022618fa7033353035a0, 0x2af08f0002b811451c1130001af3e62603030303352246f31b20c31fe1856cb2dd28b0053552fe3322c90482812b14435d84657fe7e47b31d321286c7cf60012f1c886e0d52fa11061f41f15c11310e5561cc0c056b11000004073f1130001fe, 0x1706ca0306cb10167c28b67e1092dd15108108f0df0000306cb75937f28b0053556f31852ee1af1fe3e626022433530311080189e44921122530120a8bb2f32c64434402847ff7ec3a526a2335d84562103184242287e05a008f1136e833c2b9, 0x2121ba6026bc32034e7ff69e5e32a30730003e62603353030053556f380189e0c82f32c661c1100001af3e62603031850056f333c1098012112c62f82842b95d91090001af3e626033c3031850056f33322c92fb2812b65d91090000b50150df, 0x2dd63d68537c00268907300001528b67e0b50731468f10300810730000b579234c34401528b67e0470053556f31851b21af0c33e62603031098f10d503008f33568500268967a37c6380bf0731317a71102fe3322c90482812b14435d87e42e0, 0x1c80d00d20ff0f71381bf6f26f40740000b57927910df7850736ca77177f03b0730000df7850b579279101507367c75e1016cb6e177f8e10176cc76804a6d46d538a0730000df7850053550b579279101528b67e04707366905d0d78e16cb03b, 0x5f1d053405f00070f1b308f00079c0360360002f32d15db0810000150b507300d6ca6cb1017923782dd6890d71510026493a707436d06807900004a0796f36b60e707414a2691852ee1b21af1fe1d33320480c32247e08ab1ba7df1187b12c4, 0x6300070f2530f700012808f0df4c21dc11c3344a80e700027d12a4a50df0006f31b20c31fe0b57920361c30b356e1ed1284c44770630721664ca4a812a0b30000c30b57925db0361c356e1ed12808f4c405f0724ca0d000070f05f05f00012a, 0x7e07df1181c831886e8151120814657e47b37cf0d00440b306307208056e1fd1ed4c44cf06a0330000b57920722751e523c4e04ea06a0720005b85b70ab0720001af2606f31b20c31fe79206303c0720e756e0801dc11e4c225127d0f723d4da, 0x268937c63863d3100bf7a764d31f0d736640e6496b607437f6bc34e69e7700d56940c82fe0332131fb41f0330000050c83326f32fe0020b579236634e69e77069467e1852ee1b21af1fe0350330487b82b128a0c33e626044033530f1d32fa, 0x7c23c92102081d38311e23a67ba42916d07d30533758c02e0000b507300d6ca00f0156cb10167c28b67e0336cc76804a6d46d50bf08463863a07964d37d0d765b0330000150b507300d6ca6cb10167c28b67e03400f7920056f33bf09f079685, 0x4767e00f79236d03139638f64804d04a0846d40310000330b507300d6ca6e13786e46e379201509f64938a04a0746d43a78e17877850310000052543326f32fe2d917609c0ea13985471a26d2130143df6fb08d3b806041f44181f03102e89a, 0x3ad2702415b005900004013a0440006f30e92590ea8540148ab24c6fb06040281f7c22618fa70330f12e0350006956990020330000b507300d6ca00f0340336e13786e36e404765602e65365f0310d70310000150b507300d6ca0336e13786e3, 0x6280630001af3e626030f33c1856f33322d42fb28a2b65dc06300031f03100503434608c00f6f36e13786e365f0472540d70ee2fe3322d40351851b21af0447b828a0c33e62607ff30f4412b03ce4657fe7e43af7b30592f586c12f1c88151a6, 0x36d39638f0896d304a07200037c63838d7a70890630000596cb03100503434608c00f6f365f0d765b75976f37f67f02300228b6950632590ea8540142d16fb06003581f8f77c205900000534608c6f31af3e626033c30f06380189e0c82f82d1, 0x3502000f28b07209f63a38563863d39467d69217637f4273710350006f32590ea8540142d16fb06003581f8f77c203500005937865b0d731f03100503434608c00f01579236d06367e68700207209f63a64d38533128b69242737f059000792, 0x50bf03e06300003100503434603379236d05908c01503567e06338e38f0896d304a03500001503567e03100503434603379236d05908c00f09f63a37d3596380bf38c69e68a34e3106bc64d0740d764906300003100503434603305908c, 0x503434603300d00f01567e28b3846670d715165a3786dc02302e01701700003100503434603308c00f01503506363805967e0e407263a03500000f03506363803100503434603305907337d63a05900003379236d08c38e38f0896d304a073, 0x76d01700000f0176380630bf0350d565303100503434603379208c38e09f63a39438c35968a69e37831034e6e164d3660d76bc64907402e00003565303100503434603379208c01704737c37d6e363a3663603880896d104a017000035653031, 0x3437f4270353786cb68c03003400042775903500003100501734808c34600f67f6653780d765a0340000170bf0060050313486800d569403039439515402e00000f03101500503434608c03303500d0d50176380bf02e67e39409f35d1e86be, 0x5900001731f0306cb00f63803438e02e0bf00603100534808c34602001063d1461af10922403520237f67f37831065929a0d704a00003403100501734808c34602e39609f39438c65002e0000170bf00600503134801567e28b02e39609f394, 0x34808c34600f6380bf03402e38c09f63738e35868002038f6be00f00000f63802e0340470170bf00603100534808c34631f03038e04a69406937f63d40e3711f40d71af65d22431005420206329a02e0006ca36634c0591510630006e1657378, 0x6be76d07200037d6a236636c79267106300004700f37c6e36cb03100501734808c34631f68068c37b02000263c68814637176f10937f02304a00000f37c04703100501734808c3460bf00667f68c37f38e40e09f0d738c65d02e000031005017, 0x28b3840340476806940300026cb68729d3786dc00f0000103856a20470000340050310173488de38f03068003400002e03400503101734808c04d07235f03400000f00503101734808c01504737c6e302e04a06338807204d35f02e0001e8771, 0x11202e41f0dc02c62244f0ca05149302c00001500f6ca2c52d66f31b286c1c81127d11af3e62126e137c8c20856950020310ac3ce0ab6214200cb7ba49344f01c7cb5ee02e00079c01c01c00065368034801700003101500501734800f02e67e, 0x5527b32bf5ee02c00000f6ca1af3e626032200131a1856f32a029602c8012e52db5dd02c00018500129600f6ca2a01af3e626032231a6f31b20c30152c52d66e137c8c20856950020330312fe0482de5dd2e54657fe7e47b32d33df21286c1c8, 0x6a06b37a735063a02c01419902e00003100500f6ca17003334635066d66e0152c536c2d66e137c8c20016950026f31852ee1af1fe22402c8003327ff29980189e44930120a73e4562db3af7ec3a528c7cb44126a1d42f73fc3fb7ba19e16b45e, 0x8c224a36c6b367a36000f00000f6ca0200310150056f317003334602e3488b363a64c0016e12c52d637d35935f8c224a69e6b634f7a702c01419902c00000f6ca1706950020330200310150056f30690016e12c52d637c8c224a67a6d736c35f, 0x29490944a02c0008e400f0051700190b50333483468b36e12c52d601163a64c37d35935f6c669e38d34f0150000b536038e0116c63897686c201100076d01101100000501503100f6ca77102001717002c6953880026e12c52d638e37c6a034f, 0x76e38606c35d18c02c63a35937a03267c66638001500035534463d02c00000f0057718e40156530173550b57927910cf35635d77f24b3506c96d002c02e2493906df6e838905b0e831010839b6876910020150007686c502e0008e477169e76d, 0x35838676e00501038f79f6a267c03290b3da75e37a65076f65e6cb3558e16387850306a16d709a3613a77870300006e63312496d603000000f0050150206cd6ce76e38606c38f79202c79f63a35903267c90b37a65e01500000f0050156cd6ce, 0x1503068000f6cd6ce06c79238676e00535563863d34c0313883986e13ec8e100678567a36778767603100000f6cd6ce06c79238600535563d34c63801503068008c35876e13137a67c4648e714c41500639703100000f6cd6ce06c79201508c, 0x1c80d910e4203b57ba0da04d00000f6cd6ce06c79276e0150306803888e178500508c35803103421418b1af2246f31b21853ec6e13863804646666e80902fe3320488ab1e41d50500d80a83182e73ad8b518e04a00003237a66667c380034000, 0x3fb7ba19b45e7b342826f22204a00000500f6ce6cd38601503068008c35804a67c38b76e38806c7928e17850310342143693ec6e107e36767703e63869618b1af3e66f31b20c31fe6456ca40a4657fe8017e47b31d30ae0483df21286c3ce160, 0x3103404a63a03000000f0310056cd6ce01508c35803068003464506c79238676e3886e13ec8e108578521418b2ee1af1fe22404a67c38b36907e36767703e63869604d8003327ff89e44930120a8bb73e4567ec3a52337cb44126a1d44243fc, 0x696801700192d66830b56e18e408c00f03137d04a6a16d78c235f9093ba0310000300200150696801700192d66950026836e18e416c24a76804a0000300150206801706950020698e400f6c902e16c03100001508c00f0056cd6ce358030680, 0x2ee0300200150696e16801700192d60856838003327ff89e44930120a8bb73e4563af7ec3a52337cb44126a1d44243fc3fb7ba19e45e7b342826f22204d00003001502068017001906968303138e00f04a6386a06396a135204a000030020015, 0x7b319e3fb42626f22207400003001502068017000f01906968304a37d6d006c6c66f30312f218577163908c0050b534637b65535f03f66d04d2ab1af2603e632e2d66e16a13670010736aa2de31a2965de0730006ab6a734d0730001af2241fe, 0x7420087a3ce8a70507560d20d80a80131c83180d97ff2b51d33ad0e239e4035181a60c41330da4747ba19b4203f57b30130000486f32fe18504d8ab1af2241b20300200150696e16801700192d60856830ae3af3c88b241e7ec1f52061f187f, 0xad0480cd0b80505df52329c01300079a0fe05000004050704800018500f63901508c0050300206801700b534606901968304a37d6d037b65506c6c635f77103103f66d04d8ab0651af2242603e61fe6f31b26e12d60850011052fe04807309e, 0x4a37d6d006c6c635f63900534637b6503836550312d66950027716f31852ee1b21af1fe03f0c33e626022466d32e04d8ab2ab01380189e44921122530120a3b68cc2ef4403af7ff7ec3a528c19e1304412101fc3183fb2f77e016b55208e1bd, 0x3670130e92590ea13985428001418b8f52ef3df6fb08d3b80606aa39e81f7c28f72618f88fa4027cc70332e7c90bb3b266d0651150e289e44921128e34714820d4291303f716d3ee19b16b4740130000300150206801700b508c00f019069683]
private def sub_c_0_9 : List Nat := [0x34603104a37d6d006c37b65501316c76869d45c6353676ae6ab18b34c1851af66e3e626004d32e31a2ab29640a8012f22de5de00500003002001506908c0056801700b534601968304a00f37d6d037b6550316e12d60850011057716f36396a1, 0x501303f03f00004085a03f00001503022003100000501303003000004072d03000000501301501500004025e0150000057210140000057ab01300000523100f0006f300500f01508c0307718e40200696800016e11706950190b56830022d6, 0x2f08400001318508100007904d05002d07d00007303103f07407900070f80407400000f01301403103f04a04d0500050600658cc04b0493b74633eb1650730000058d10650000140133af0600000057a90500000057aa04d0000132ee04a000, 0x2324263fe3423a92f92b733d4120a800000509f09f0002313a009f00009003141b09e00000513c09c00000509a09a0002313b009a00003100f01300509009000004085d09000007324c08e00007d0852b708d00007908445408500004a050081, 0xbb03f73a0bb0000797bb0bb00006530a0b800005008104a7390b30000650601650ae00005004a05a0ad0000310904140ac00008507d2820ab00006009009a08109c09e01400f01308403104a06509f0050dc3a57f18561d68123db1b8406, 0x405010da0000404b40d900007d08409a44e0d800009f0e60d70000130300d00d20000401b90d00000140ca03101309e3d70cd0000050130ca0ca0000408110ca00000501400f1210c800001308400504a7b40c400008443f0c30000bb30f0bf, 0x7393b71653d74407b481c0d909d22a5170e700070f09d09d00009c09f04d0ca08109006506000503100f01409e09a05004a08403f01305a1650d93fe1b712245144e7393b73d74403fc1a67b481c26c1625171414f114f5d90d415c0da0e2000, 0xad0ae0b30b80bf0c30c40c80cd0d246a0d72c79160d80e20e75d90e90ea3210ee5cc2cc0fe6150ea0000152cd0fe0000bb2520ee00003f0150bb42a0ea0000bb03f0d10e900000f09a09f04d0650600140ca03101309e05008104a00503f084, 0x68968500210e00068c68800210900079276e6ce17a38690b0fe6e818c3801df0ff00079f17567c0fe0006cb6ca79237f76e17a90b0ea79f17567c0ea0006ca37f6cb17a90b6ce38676e08d6538f168018c66963e63d08e1df0a80ab3800ac, 0x81c26c16215a0d14f10da11b12a50311500003101309c22f11300009c00f06503109e08100504a05001401306009a09f03f0ca08404d64f7393b71653d74403fc1a67b481c1620d93eb2c339c08b67e4e711119d09324c5174f115d695167110, 0x19d1415b05170bc11800000f0650600140ca03101309e05008104a0050847393b71653d74400d905a3fe1b76015c522a11800009c09f04d09006506000503100f01409e08409a05004a03f01311303005a1650d93fe1b712245144e3fc1a67b4, 0x26c6cb6df6534322b711830a28f5c511511500009c04d09a0ca09e00500f08103109006501305004a09f06001408401503f05a1224517398d24546cb4322b70e71653fc3b73d744014b0d93fe1b744e1a67b481c3aa1625eb11711511814f538, 0x65c2821653fa3d746a2c73b74407b43eb6e66cb0e71106df6534322f92b711523b0e20bc1115e74e40271100000050140ca09e06000f08103109001308405004a06503f0156e605a1224517398d245465c2820e71653fa3d746a2c70d93fe1b7, 0xbc1115b011800000f0840810900650600ca03100504a05001401503001309e1653d77393aa0d93eb05a18a2c339c08b5b24e71b424c4ca0331ad11500000509e06000f03109006508405001503f0ca01301404d08104a05a1224517398d2454, 0x1cd6e012300009c0140ca09e05008104a00506506000f0310300131131653fc7393b73d744014b16205a18a11927d12a52d0da11b14157811c00004051111900008408104a05009006506003101309e00501503f0ca0141653d77393aa7b409d, 0x7b481c0d905a3fe1b712245146a3aa3fa6e66cb4f10e609153808f22a1156df4322f92b75eb1170da50612a12c00008409000505008104a0650600ca03101309e1130150300141181653d773946a3aa05a3fe43f11c12308f5b011c0001cb1cc, 0x6505004a08108409f09a03f0150137398d245405a1224511653d746a7b43fa0e609111528f6df4320da2f92b715c5d90da00009004d0840140ca03109e05008104a00506506000f09a09f01303065c64f1653fc7393b73d744014b8d24541a6, 0x5009a09f0601653fc7393b73d744014b05a0d93fe1b712245144e8d245426c46a3aa1627b43fa1096e66e16cb10e64f65c65800806e2c72821100e60911156df4322f92b75eb11711811c19d12c0da14f0da00000f0050600140ca09e031090, 0x2a12e637f5e367f06f29d12c00000f08400505008104a0650600140ca03101309e09f6511653d773946a7b43fa6e66cb6df4321172f911c12c00066b65f3441180000050190b503343e11500009c0900840140ca03101309e08100506500f04a, 0x504a09f2df1657b47393fa6e10e60b012c65a12c00009f09a09112c12c0000900840140ca03101309e05008104a00506506000f09f2df1653fc7393b73d744014b8d245405a12245146a3aa7b43fa6e66cb0e628265112c02039c6ca90b035, 0x6e16cb1258f16ca90b12e00812f6da37f8f067f13300008109005004a06506000503100f01408401309e1650d905a3fe1b712226c7393eb33c2c339c5ce12f0002df67e29d39c67f03537f12e00066965b34412d00005008100f065060013084, 0x51a37938176d0a363d9098e413600008109005004a06506000503100f01408401309e05d1650d905a3fe1b712226c7393eb02033c2c363b5ce79f13600006008105004a08403109006501300512226c1096e605a43f11530f7391653eb24c2df, 0x267f1386db42739c0da00041538a63637976d0a390937f8e46ce13800009a04d06008103109006501300505004a09f0846e605a43f11505d35d12226c30f7391653eb24c7922df8d24547b481c4510081366df4320572b741565138a117636, 0x9e01400f01308403104a06509f0050dc3a57f18561d68123db1b84062324263fe3423a96ca90b3232a12e65d612200004a0500130650900310810841096e66e16cb05a73912243f8d24514540da2df11511812c12d28213305d35d13667e687, 0xf01308404a03109006509f0050da4140dc3a57f18561d68123db1b84062324263fe3423a91096e66e16cb11812d3042c728212277102012c35d43213812c00076267f34569577a77b77d77f7a06df3bc3663776a212c00006009009a08109c, 0x4322f92b733d4120da00004a0500140132c308b4e713900000501339b39c13343213600004020f13300003109006509f08400504d04a0500ca0130da4140dc3a57f31096e62df08610f12c0190b503306e0ef49412c00006009a08109c09e014, 0xeb1360000eb12c3760eb00079246901912c00009f08109c00509e09008401303103f00f06006509a01404a0506e16cb1090da4140dc8123a57b43db1b87f18561d61a73fe4068cc3a93e734223242612c10e64f65c65800806e24f1361396df, 0x8800001406008403104a05001303f01500f00504d3a57f17b41a73e78cc85600806e24f49511a0b24ae52f04313b0006ca13a0d513b6ce6cd08c35813a0007921703666ca0d576e6ce6cd35d6936a213b0006950026ca9100d513a0000f58c3, 0x8104a08465865c64f10e0da6e16cb0dc8123a57b43db1b87f18561d619a4068cc3a92322828ce4262c70880a867f6e80022e169508c68624c11a06e4a00430285e813b00001304a0840050ca3a57f300868f6e70880022e111403368a13b08c, 0x13d08c13b00003100f08406506008104a00509e05004d03001401301506e7391653eb8ce0d905a43f7f233500829220c08a0334ca79224c30f1c211e3664e75a33d22572d525113d00009f06509c09e09001303103f00f06009a01400505004d, 0x7ef4958cc09213913f00070f09209200008404a0130ca09f0650052e108c7f23a50db0dc47126c13d13d0006e10da65c65813664f10e13a13b39b13b00003106509004a0500840056e10da10e65c65813613a00864f13b26c4147b905a43f292, 0x6950330021eb67f9104ca37f1b46d95a811119d1cb0df50402814300005004a00506506000f01301403103f06e39c0087ef1618cc3e713924f14100005008108409c0ca04a00500f01301403103f08b39c0082e108c03306e13d7e03fe7df114, 0x33533c44041e0932183eb8ce5a80bc1cb50448202702700003104d05000508406500f09a09f03f09e0130ca06001503008104a00839c67e08b6ca6e106e14143f3fe7f104b07c0493a53b746344c41e16533533c3eb3fc8ce2c313909324c21a, 0x3d73a54958cc3e719a1a01300a20bd8ce0a74a553454b04313600070f0a20a200004000e00e00009e03105009c08400501401306006509a09f0ca03f01503004d08104a06d0087f21eb3a54ca0db00b81c0dc27d1b447104b0493d926c4e7165, 0x6ca67f11f37f39c6da13f0000206ca2df6e16cb00868712e0026ce90b6cd68a35813b00005008108409c04a00506500f01301403109e06001503f0ca04d0da6e110e64f65c65800813613b39c08b13f14308c06d0277e03fe00e7df0ef7ef161, 0x12e1362df0da6e16cb0b57921703666ca9126cd6360d510113f67f11f37f39b6da14500000267b37f65214303d79413f0001362df0da6e16cb0206ca13b0b579236d9126cd63612e13f00267b37f65214303d79412e00036203d143000020, 0x213f67b03e37f03d65213600012e2df67f11f37f28b6da1360002df0da6e16cb00813b67e68701700267f12b3660f56ca13a91239b6cd03537f12e0006e16cb0da1362df12e14500867e68700267f12b3660f56ca13a91239b6cd03537f0da, 0x4a052f0431360000200698b334812e0000da6e16cb2df12e0b57927911367718e402006900d0f50cf35603b3bf02e3556df43235078539065107e6c938409b79d09b00012e0b57926e16ca13690b6cd6e691236613600012e0da6e16cb101136, 0x7e03fe00e7df7ef3d78cc19a8ce08808800005008108409c04a00509e0ca00f01301403103f01504d09b10e0da34806e6e112e01713a6ca00867f6dc65200228b08a6952e127368666d13d7e03fe00e7df1147ef3d74958cc19a11a0920b28ce, 0x12e6ca6cb01713a08808c0241360356dc37f08800000528b2e113600009b10e0da0176e112e34808876e6cd38835963a08800008108409c04a00509e0ca00f01301403103f09b10e0da3486e112e01713a6ca6cb13637f40e42728b27366e13d, 0x886e10da09b10e12e6ca6cb08c10934602413b0356dc37f10900005008108409c04a00509e0ca00f01301403101503f04d06d00839c08b1360276507e03fe00e7df0ef7ef3d74958cc19a1a00a20bd8ce4a553404313b0006e10da09b10e, 0x4631653fc7f13a544c13f33c46a46b3fe00839c67e08b34806e12e6ca14534666d13613b6501eb4ca1112c727d1b412a61e19d14f14652d09113b0000404f314600034834666e14500004081613f0006e10da09b10e12e6ca6cb0356dc37f13d, 0x8404a04d05000506006509b10e10906e0880080da6e113d39c14143f04b0493b74631653eb13b13903324c13b00006508103f04a08405004d03100500f09e0ca01503006001309f09a14143f04900e04b3b744041e7db07c02d45423242f, 0x35312c36d36624b0576e66df0cc41510e6d067e37b38c79d0cc0006a263a0cc3903956d002e79d3868e46cd10e00007d09a08523210900007908500503101309b0da0000408fe09b0006e10da09b10e12e08810934813b76e6cd38f35963a088, 0x8c0690240cc0001750080886cb75976f0cc7718e412e5fb13b6363600fd3563770336df35f4150cc0008e46c902e3906df1700fd0fd0001753596d006c3803bf6e86c902e39013b00076e6ce6cd38606c3593bf15f6a26c963d0cc0cc00063a, 0x2107f18561d64263fe3a92e63423231d213b00005008108409c04a09e0ca01301403101503f00f00504d0886cb76f7590cc37f0231366e808b6dd28b06d0080277e03fe00e7df0ef7ef3d74958cc19a1a00a20bd8ce4b65340430fd0001750cc, 0x9a04a03108406009e03011300f00501304d00867e37f06d6d76d66b536a13b7b41213fc3d700b81c7f019d2431eb4ca12a1f04b64c507013d00008105004d09009a09f04a03100509e01408400f0600657b816514d02d45441474f2322a10dc, 0xf01404d00508406004a05009e09a09f0ca03011303101303f08b01079200867e08c06d7b40d91213fc3d700b81c1117f019d04b2433eb1eb1394ca09312a1f01481491660e00f44f00e000004050c1490000404fa1480000ca01405009f, 0x6e80fd0e038f3930720e000008106009009f06503108404a00504d0500ca0136ca37f67f00208c1366e801067608b6dd00828b67e69506d6a238213d35f38c63669e0dd34637b63c0e016514d41474f0dc7f17f31d80ef6bd79e0750f84910e0, 0x1251700cf1180523bf0a36696e66df6363861384150a817d79d41440138c16573911067e7b41213d78d246a0e60b009111791645411c28205200002037f0d56df1361700331110000e00200690e000008c0cc0886cb75976f6ca2dd37f023136, 0x4ca16527d3eb4e724c0fd0000e00cc0886cb75976f12e5fb11105269503300267f1106363593586cf05200036035f41511000009006006505004a00f00509e0130310ca01408109a09f0840886cb7590cc76f12e5fb1110208b37710e006e008, 0x2d511800008404a04d05000506006506e00814143f04b0493b74631653eb13924c11100003108404a04d05009e0050600650300140130886cb7590cc0526ca37f67f00269576f02328b0e006e0080fd6df08b14143f3fe7f104b0491eb3b7463, 0x11434224c8ce0a74954a05410cb0b20550435a305200079c05505500000f0ca04d09a09f06503108404a05000509e01401303001508a79206e0087b41213d70db00b81c0dc7f047104b24326c3353eb20c30f24c8ce4ca4e71c211e1e55a3251, 0x55b1c60bc1cb0424860bc00005008109009f00504a09e06008400f0140310650ca01303f01504d0886cb75976f0080cc0e006e0526ca37f67f02300228b6950fd1110d56df08a11816514d1a719a11a4140dc74f1b87f18567f31303fe8cc3e7, 0x11a02d4544142320dc74f1b87f18567f31d68cc3e711442624c8ce0a70bc0b21c10cb47848312a0cb00006003f03101401300f01508104a04d09e0840300900050b51c17f18cc24c1302df08801f03854120957d0260df4d50cb00003f015030, 0x39b8f02df0cb7b40d93d70db00b81c0dc4404717ef04b26c7db3353eb30f24c8ce5cc0cb00008106005004d09009a06509f00508404a09e00f0130310140ca03f01503065267f0886cb76f0236e839b8f02df08a6df0520b57b816514d1a719a, 0x3eb0520b530f2c324c0cc6e619d7ef40181c0d93d74407db44e3d91a61622df08b7595cc5400554230df4b64e214401f56f0e00003358ce5cb0cc00008400f0ca03101401304d09a09f06504a05000509e0886cb76f02365267f0520b56df6e8, 0x3104a0817f107c7ef44c04b0493a513f4545515e714411c00000f0900050304b64d512a0fd00009c04d09e09009a0140310500ca01308406509f06011303000f00508104a3fc65267f0886cb76f0230cb39c8f07b40dc0db47126c33c00b04b, 0x6cb76f0230cb39c8f02df08b0520b57597b40d91213fc1623d70db00b81c0dc4404717ef04b26c4017db33c46a3eb30f44e2c324c0cc6e619d0e008f22a0fd05504259d6081b40a427c2c161a11c14f14e6690cc00001304d09f05003f084005, 0x1a73e70a73ed0dc8561d64261b865267f39c8f02df79208f0f70e017e14057d1c153052e1200e000000f0050840150300b50884b602604257d55b1c10e000000f09c0ca03101401304d09f06504a05000509e09a06009008403001565267f088, 0x24c0a74a13ed01f0e053f12814057d1c11c65f04d50420cb0000ca09a04d09e05006509006009f00503f03101401300f04a0810840300150520b50cc11a0cb1a014d16541474f7f18cc24c0886cb76f02308b2c34a101f1307b802d4542327f3, 0x6e80e000039c39b6e80cc00005004d09a06509f09e06000f01303103f0140ca08104a0300150840900050886cb76f02365267f0520b50cb39c08b8f02df0cc7b816514d1a71a011a02d4544142320dc74f1b87f18567f31d61308cc3e74262c3, 0x42260851f45a0f213d14a0000404f713d00003108101306509c00f04a09e06009a0140ca0300150840900050b508800b43f8123a51b81613db8567f31d61304063e72324260a73ed14057d0801c111e1c65f04d504211c00004a05004d08b08a, 0x15921901d1654225cc45a0fb13d1c10f448347812a14c0000400fb0fb00003004a04d05008109f00f00503109e0600650ca08403f0130520b579217e1280cb10408c08811c7ef7f104b07c0493fe44c3a53b713f45400e41e4631b7159140165, 0x1303011368008c65267f7920884a10381c65304d52f812004252e6271ae0953000c914956b5d81d91be66915100004a08103108400505009e09a04d0600650ca01301503f0300b579217e10408c7ef04b07c0493fe44c3b702d44041e4631b7, 0x9001409a03f0ca0301130310520b579217e1280cb10465267f08814a14c00b8cc43f8123a57b41b80743431613db8567f31d613019a4067b97bb3e723242668021927c73a0a72c31a01593ed14015142345a59307400004d09000501503f031, 0xb500e7f32433d93a520c0db00b0dc47144041e7ef04b07c26c3357db46a09b42204214a1ad14c0a20bd1521550005345a815c15200004050e14c0000b55cc54045a14a0000150300881cb0420fd04200008101309c00f00504a09e060084065, 0x5f08842345a15959605515c4b615900003009e03101303f01505f5a314c0b215900009f09a03003101309408014c15800000f09c08401409f06504a0810500050ca09e03101301503f6e80cb68065267f0886cb76f0230cc8f02df07408c052, 0x9a0ca01409e03f01503004d65267f0886cb76f0230cc8f02df0740cb08c0520b56e81550497203d700b43f7b81651a73a53427bb02d4543e77f313073a2320a71144263ed04205f1581590bc0b21c103848305f00009e03011303100f0056e8, 0x1404d03f01503005f65267f0886cb76f0230cc8f02df0740cb08c0520b500e7df0497203d78121b88cc43f7b81a03db4062c33427bb4b623253f73a05542611e45a0425a35cb1520b20380d41b44830bc00003108101306505000508404a060, 0x5f65267f0886cb76f0230cc8f02df0740cb08c0520b57590bc7f33d93a50db00b0dc4717ef04b07c04926c40116533c13f09b4403fc0d044e54014a11e45a1370550df4b656f1440bc00005009e0ca04a01303108109c09008406500f00509a, 0x230cc8f02df0520b57920cb1040df45a4f90fc0f259d1491ed0d00000400fc0fc00000f00508465267f0886cb76f0230cc8f02df05275956f1444b60550266080df00009c0ca01404a03f04d05009006006508109f03101309a08403000f005, 0x7f33a50db00b0dc47104b04926c40116533c46a2193eb0422c30d01b412a53404200008109c0ca06004d05006509f09a08401400504a03f0900310130307f33a500b7ef0dc40104b0490db4711650d044e3d907c09b26c13f65267f0886cb76f, 0x9408004200e7df0497203d78121b88cc1a03db4062c34b621923202657d4261ed1cc1495345f00f41b40384830420000840ca03101401309f04a04d05000509006006509a0150300520b50bc08067f09405f6520886cb76f0230cc8f02df074, 0x57d56e3390554303425cf1b70bc00004050d07400009f03007d09a00269509408021950405f00009f05009e0ca08104a09c09000f00509a01411303101308403f01503004d65267f0886cb76f0230cc8f02df0520b57920cb10408c07405f0bc, 0x7ef3fe1b700e5404f90a00a000008503f0bb08101304a00506008403106502605f68008c0026950740c90bc0d08127b41b81653fe5933420550550000650ca03101401309f05007304d0db00b0f104913944001d0d000008508406510909e026, 0x428ce6802c36e667f0026957920f709d08f6520cc8f02df0520fd02605f0551c111e0430c92511205a453015c02600000f0050130310da04d4f90a000e55b04304300000f04d04a09e08405008103f0050310130ca07c45409b04b3b704941e, 0x886cb0520cb76f1040230cc0e08f00422df08f8ce6e66802c302617e15b19d3fc16514d1a04140dc74f7f17f311c8563e727c2197200a74263ed1400430230000310bb03015111e45a59304300007308503003f0150bb0cb0886cb76f0230e0, 0xca0bb03101305004d03f0da08c79204256e10f45a0c94a114906d0f44fb04200001303103f0bb07456e0c90420000300151c111e1c602600003007308106009006509f03108404a00500f0da07d09a0130ca01410908567f002695792652, 0x3f0150650bb0310267921ef1b42c336d0c90b25a434124d59104300007301303f0150310bb08c2c379236d0420430740c90b25935a433c04200000508404a06503101401305004d09a09f0ca08610f7f33a50db00b04944041e01d3ab4e2043, 0xbb09a09f0ca0300150502c308610f7f33a50db00b0dc04941441e33c30f3ab0a412f4e20370550000150300310ca01309c0da0bb06510909e0267921ef12a1b479177f90b6ca28b04204307410f0d32433c215a43034242f1b7042000073030, 0x236e32df8f06e40860026954d50fd12a0420550373a57b47f17f313020e11a8563e70a75431c64a103804200001401309f0650900310bb03003f01505002600b0dc41433c30f0a412f0b203748203700007300508404a01401306504d090031, 0x1c148250401f05500007301303108404a06009e00500f0140da0ca03004d03f0152c312a0260373a57b47f17f313020e11a8563e70a75431c60380b248203700005007309001303108404a06009e00500f0140da0ca03001504d6df2c365267f, 0x4d0900310bb09a09f0ca04a05001301408609d10f7f33a50db00b0dc04941441e30f3ab12f00806e4e409d00007301503f0bb09003109f06504a0050840132c30375060bd0d40555a430f45a4145300dc1a07b409d00003f01503008104a0b2, 0xbb0da0300130ca03f01507d08508c2c379236d28b2a110f7f32433a50db00b0dc7dd7ef04b04941441e46a16533c1b72e644e0a012f45a0c90a454212a18257213d31e0f30b45dd6bd2970a40000400b90a400000500843e0a0000005084065, 0xca01409f00504d05004a08507909c09003106006509e03f09a08407d0da0130300bb08c2c30db00b81c0dc7ef04985f0a03c241441e12f16533c1b745a0c944e54214812a15a5720b900007301409f00504a04d05009003106006509e09a084, 0x6e490b6ca6522df8f028b08804202b09d6760a40b97b41a00bc0cb0d00740435060bd0d45a404200003001503f11e0265305060bd0d000003f0150300130310b21c10740cb0000bb01303103001503f45a0c90741c10265305060bd0bc000073, 0x4630dc7203a54267f30450ef68d04300004a05008400505a12f43f00843e05a0000730650bb0310150302c379236d5a434115c24d53011e5911c41ae5a20a400007308104a00508401303101503f0bb6df2c367f00269579236d0236e379177f, 0xdc6274633a57b42f57f31301a03e70a74f83ed14005a0000053b76234703170b900005004d03f0bb01509003109f06501310901400508404a0ca08c0236e367f00269579279177f6e490b6ca6522df8f028b0860c90434d50a42f83b705a414, 0x16516214814004300007309f06504a03108405004d00500f0131090142c30020dc3143a57b44947f11a006d85653068d7200454260b900003f01509003109f06501300508404a09e0600da0ca10908508c79236d0a405a2f80bd1204140b93b7, 0xfd0490a041402b44041e16512f22a1b745a0c94a054201d18252113d0f404300005004d03000509003106006509c01308567f0026957926df36d67608c0420236e379177f6e490b6ca6522df8f028b0860880cb04307411e0264d505a0b9414, 0x4d506e01f02b68d57f0451c153005a00007300509c0850ca01409f05009003108104a06006509e0bb0da04d08401303f0426df2c367f00269579236d0236e379177f6e490b6ca6522df8f028b08608808c04310f7f32433c23a51400db00b0dc, 0x1f0bd0d456f5dc1c103700004d0730bb09f06503100f0ca01310901409000505008104a0840150300436df2c30236e367f00269579279177f6e490b6ca6522df8f028b08630f45a4140dc3148123a57b41b87f17f31a085610f720037494426, 0xb0dc04941444041e12f22a00806e4e403700005004d01303108409e0600da0ca10909000508508104a03f0bb01503005a0430426df65267f0236e32df8f06e40860026950883a57b47f17f313011a1a03e710f0a70373ed4d514002b4774f8, 0x3ed0bd1404f050907403700011b0c011d66a07400006006508108400f09e0310ca00504a05001301416573912f0d93d73b700806e4404e422a05a0000ca09f06504d09003104a0500130140430426df65267f0236e32df8f06e408605a0370db, 0x6e09d4c802b0264d504200005004d0730bb09009f06501303100508404a09e0da0ca10901503f08506003011365267f0236e32df8f06e40860026950886df2c30420430370c90b20de05a4140dc3a57b47f17f313011a1a03e710f0a71c6530, 0x3007309000501503f04a0812c30370236e36e408667f0026953a57b47f17f311a1a03e710f1c65302714d50bd53f02b50614204300004d0310650bb08405001308104a09000565267f0236e32df8f06e40860026954147b930f12f05a7f2008, 0x2c25575e11350b900035d38b07207400014303d3943636d704300005004d09f06501303100508404a0da0ca0730810370236e36e408667f0026952c30420dc3a57b40437f17f311a1a03e710f27105553f14204200005004d0130310840da0ca, 0x3fc3d766d0db00b81c0dc0c51a44407ef41442614b7db30f2e62f044e0b95f40bc2935f860b1b132732c6300b90000850840bb0655f429360b24d32d32162b0bc00000f09e0ca06508400501301403105004a0157b400b04b0db3d74403fc120, 0xf0130603fc63a0d037a16e69e3190d30000404f50d000001308438a79234413137a1ff69e0443190bc00000f0ca01304d05009f04a00509003110901406009e0bb09a07d0850840656ca28b2a17926d76d62ac3f842113b3441317b40d9121, 0x3551ff0de0b616e63c0d300008400503104a0130ca7f13a51160de0de00000f01309f06503108103f09e08409a00504a05004d06004904b7ef3b741e3fe1b707c02d44e44c4637f13a513f0123f945409b00e39b1a44f40de000799012012000, 0x3428121b884c4143db4068563232322a17204262e61d26463042822c75d602f00003108404a04d0500130050ca06500f09f0600236e32df6566e438a6e867f00269579279177f90b6ca6528f028b7f104b0493a53b74631161653fc1a40e60d3, 0x4d550602a04200008105004a00567f6520236e300269579279177f6e490b2df8f06e804306e3a76ca28b68d01f0b938a0bc66965634d0d330602f6b36b63690b900080c3ac7a97b002f72d25e22023185d3b07ab7213af13c8d143f3a23a9343, 0x6e490b0bc1433946d70de00069403d6520bc0000140730da03108405001309a09f0ca09000504a04d08108503765267f0236e32df8f06e408600269579279177f90b0426e80430740b94e427122c3e77f104b0493a54c83b744041e1160263ab, 0x14045a56e0f10000140730da03108405001309a09f0ca09000504a04d08108503765267f0236e32df8f06e40860026954e427122c3e77f104b0493a54c83b744041e1160263ab4d550602a0df0006e865267f0236e32df8f000269579279177f, 0x7b40d91213fc1623d70db00b81c1160c51a44407ef4267db01d44e2e62f00f15210c960b3215df32c0f300005004a04d08109a07d0900050da0850bb0236e367f00269579279177f6e490b6ca6522df8f028b08608802a1534d50fd54202615a, 0x41e0d313137a1ff69e0443193558cd0674dd4d92670d300008500f09c0650310130500ca09f06004a00510901409e04d09a07d03f0bb08404208c6e80de0df06d67f0026900236e369579279177f6e490b6ca6522df8f028b2a16d76d613b2ac, 0x3e71d84261653a53422712e641420e5b54d52eb0450560294125f266913137a69e5f73692896b606a00004d00f0050650ca03108407304a0500130146e865267f0236e32df8f03946e438a00269579279177f90b6ca28b08600e7f33a50db00b, 0x69664802f0003693686bd0d30000500ca04d00f0da10906001306507303109e01409000508508407d67f0020426906e808c0370236e369579279177f6e490b6ca6522df8f028b2a10860de0df06d3a70f338a06a0d30497203d703800b3a943f, 0x4a09000508507d08409e06d0236e367f00269579279177f6e490b6ca6522df8f028b0860497203d703800b3a943f42616514d3a53424141b820e4d50450560294125f227c02f03e0065ea57966d1c002f00000500203d3a71d80d36b302f13b, 0x67f0020426906e808c69579279177f6e490b6ca6522df8f028b08608806d02f00e7f32433c23a50db00b0dc11644041e7ef41401d1b744e1653fc1a40f15210c960b0564d50fd02615a14056e02f0000500ca04d00f109014081060013065031, 0x269579279177f6ca6e490b6e806a38b02f0df0080bc0de14303e6360b637a1a26736b31d87ef04b0498283b741e02f0000409070de00005009c0da01401309f0ca04a03104d09e09a07d06500f06003f0840900050bb0850370236e306a38b, 0x8c0236e379177f6e490b6ca6522df8f028b0867f104b04985f0a03a513f3b746368d44041e16512f1b745a0c954212a1441824d50fb13d0711c10950f450549f01d01d0000da01304a04d05007308109e00504208c03765267f0236e32df8f0, 0x28b08606d68d06a1b40454d507100008404a05004d00f0130140310050da0bb08c00b3a585603806d7b41a00a455d45a06a00007303105008404a07908109f06006509e0bb0da08509000501301503003f04d67f00204269579202f36d6762c3, 0x236e32df8f000269579279177f6ca6e408690b03704202f36d67601d3e71d82710714e414303d6b639601d00000f03101301410905004d01503009000501d00b3a585672042602f04208c0236e367f00269579279177f6e490b6ca6522df8f0, 0x11a4770b253004504668d5430ef03700009c03100f0141090050130bb03f0150ca00269579236d00e7204267df8f028b08c6761d802f4940c90b20ef0a468d04503700000269579236d14303d6b639602f00005004d0da00507301301465267f, 0xd40561590370000500310140790850840da10908104a09c01306009e11307300f00503f01504d0ca01d0880236e46e32087e07df3a513085f3e70a73ed12900e7204263d710f67f00269579279177f90b6ca6522df8f028b0862c31a04b6037, 0xda0ca10908104a09c06011307309e01301406503003103f0bb01d0880236e46e32087e07df3a513085f3e70a73ed12900e1ce3fe3433427b967f00269579279177f90b6ca6522df8f028b0860376df6e827120e4e44a000804331411e68d596, 0x3e70a73ed12900e1ce3fe3433427b965267f2df8f00026956df6e827120e04208c0430380d452f15969005604200001304d01406509e03172008c0385b53141ec5960430006df0236e367f0026950740b904200005004d09000500f079085084, 0x54301d00005008104a08508401503069506e01f68d02957f5f21c102900005004d69508c06a06d04568d04300009006503100500f0790850840da0ca10908104a09c01306011307309e04d03f0bb03701d0880236e46e32087e07df3a513085f]
private def sub_c_0_10 : List Nat := [0x310130ca01406010911307300f00505008104a08409e04d0236e367f00269579279177f6e490b6ca6522df8f028b08608801d2087e085f00e7df3e77203d73a50a74261303ed1290370422c31a04b602b04311a06e01f68d0450295f220e038, 0x1f00007308409e0ca09000504a04d05009a09f03009c0da10901403101301503f67f00269501d24c6760236e379279177f6e490b2470800946ca0860882081b88424d50fd81c0c51ef3c242614918917f2e60b409553101f00008507909c0da, 0x7d07308106509008404a07909c09f0da01303101409e0600ca10900f00508567f00269501d24c79236d6762190946520236e32df8f079177f6ca6e408690b0882bb02b01f7e07b985f00e7df10f74f3e71d83d71300a702f1a03ed5204b6140, 0x1404d05009a09f04a00509003f0600650310840300bb01308c06d7920297f23a500b81c0dc7ef5214140f40d416514960b0a545a13d03700005008104a08507900f00501303101503004d08406d7e085f57f00e1b40385f202900005004d09a, 0x508404a09e01367f00269501d24c08c2190800940236e379279177f6e490b6ca6522df8f028b08636d67601f03702f7f22084c814303d3963616d701f00005004d08108404a08507909c0ca0050138f00867e085f7df10f1d849402f02f000, 0x6e808c2190800940236e379279177f6e490b6ca6522df8f028b0860887f22083a50db00b81c11602f0490a03c252144041e14402a1b74b60de14057e03700008100f09e0130310ca01406014d3fc3d714b44002f00005004d09f03009a07d073, 0x7b985f00e7df10f3423433233a93e77203a50a742613020e3ed2e61584350bd0d466959645a30031459e4942be06d02955d14401d00003007d06503101409f09a0ca05009c08404a04d08109e00f0050da01307308567f00269501d24c01f690, 0x64610a08249a01f0000850da04d0500150130650bb03103f10909e0600140ca00f09c00507904a08409008109a07d03009f07367f6520026957927910236e36e477f2df90b0866ca8f028b01d24c09408023a21924708c01f6e86900377e03fe, 0x30d2ea36e62e6bd3ff01855802300004001801800009006503108104a09c0ca04d0500136807e07df7b901d0886e36cb0520697590b567c6896ca37f79239b00276e6ce6cd1046768de07a38600c10036e4156b66bd39515063866635565c0a8, 0x34334208859645a0c90514ae4821290290000650790850840600ca09e08104a03100f0141090150bb0130050da6807e000e7204263d785f3a93fe34301d0886e36cb05219a1040697590b555b6896ca2f937f2f32d500262a76e6ce6cd3a78de, 0x72085f3e73fe3420882302b77596906e76cb00220e6e36e46842df10f0872710290801c11ec4e45b50511ce5a40bd0464860370000650790850840da0ca10908104a09c01306009e03103f0bb00f0051130027e07df3a513085f3e70a73ed3fe, 0x85f3e72712df00e1c303772008810f90b37f0d528b75969020e6cb6830804e45b501c06d1ce5f20bd04648601c0000790840da00500f08109c09006503109a08507d0ca04a05007303001301409e01503f04d01d7b934068008c7e07df3a500e, 0x1c34231ec12b02308701c01c00008104a09c01309e01d08c7e07df3a51ec12b6801056ca01c6e46cb0521041019126cd01c00003100500f0730790da08104a09c0ca03001301408505009e08401503f04d68001d08c7e07df3a51ec12b1056ca, 0x3406807e07df3a512b1056ca0236e46833ec10f37f0d569020e0290230001056ca6cb0521041019126cd02300000500f0790850840da0ca10908109c01306009006503103011309e04a05001d7b934068008c7e07df3a513085f3e70a73ed00e, 0x1c01c00068001d0880230197921706ca01c6cb10475991237f6cd01c00008104a09c0130900650310ca09e6800230191706ca01c01d7b93407e07df3a56e43ec10f37f0d569020e02901c00008104a09c0130900650310ca09e2df01c01d7b9, 0x4a00f0140ca03101309e00501c6807e000e3d785f01d0882df67e0190087921706ca01f6e43ec37f6900020238e17850071d86770d301f0006ca6cc07276838b38a13b6d70230006ca01d0886cb10475991237f6cd01f00004a05068001f087, 0x1e00039702501c00001d08808c01c01f6e36cb0520697590b567c6896ca37f79200276e6ce6cd1046768de01e38638036e4156bd02967e03765003215001602501600038c36a6a00370006e30523611506386660f6355029000079085084081, 0x35617066903b02e6e641278539066b6c90ce03800079267166f37603800001d01e01f2d60cf0520b50290006ca6cd37f01f00001300501d6b63906a26bd4153593870b50cf6ca37f3ec6ce01867701c15001e0a866964934401e00063e66e344, 0x85f3a97e000e72042601d2f97b93fe34233d2b70160290386ca37f3ec6a606866963e41202900009006508103100501301410907904a08406000f07d08585f3a97e000e72042601d2f97b93fe34233d2b70167718e42d60528b30b5038344791, 0x72042601d2f97b93fe34233d2b77718e40cf35612500d77f35d02e6694153904126c900a35b01c79d00a0000290387712d63bf0520b502900001d6ca01f37f3ec76e6ce3bf06c03800009006508103100501301410907904a08406000f07d085, 0x63e41201e00001f6ca37f6ce06c76e39000c6398f10a866901e0000900650310167b901d02901979200a6ca01f03837f01e3ec6ce36606838605763d00a00009006508103100501301410907904a08406000f07d08501979279185f3a97e000e, 0xe7204262f97b93fe34233d2b70160528b30b53447910cf66903b41278566b07e35002900009006508103100501301410907904a08406000f07d08501d00a36e7a385f3a97e000e7204262f97b93fe34233d2b76ca03837f3ec01e6b2068669, 0x37a1431310590420008f10576560420006d76d613b02900005d0238f10230000012d677f01979101e00001d00a36e7a301e0292d677f01979100a00009006508103100501301410907904a08406000f07d08501e77101d00a36e7a385f3a97e0, 0x1968300a00007908508408104a00f0140ca03101309e00508800a7596cb01e3ec6ca6e32df6e40016e70167e000e3d785f01d02335d8e17850071d802938a04267e3843946a079e37269e6bd79d65363a37a0160000010080420d367769e6b3, 0x8e178504300009c00500f01403109e0ca05004d01367e38428b36837f10f08600e3d77df0296a26b638a39569e6a00d637200268e68d0ef06d49404300002038f3966c00420000056bc6bd1d802300001968301600008800a7596cb6e32df016, 0x4638f8e10296a278538a00769e1d87701a968d0020430006ca6cc07276838a13b6d504600008100f0140ca03101309e07908504a08400585f00a0206ca3ec00136d0236e32df01601d37f6e47e000e3d708867e38404202904338a1d8072007, 0x1756cd90b0b56e679291236604300001d08800a0206ca0436cb05276f7590b501f37f79276e36d77067c75e00a00007908508408104a00f0140ca03101309e00500a0206ca7e000e3d785f01d0880016e36e43ec36d2df37f016023368043008, 0x555a404600009003108400506504d09e0730500bb01301409a09f0ca08104a00a0880206ca01d04337f7596cb6e42080862df0167f23a50db00b04941e0dc4140080a067e08c11724c06e30f4c84e405a0263ab09d48602b02b0000206ca3ec, 0x5ce05f00004d00f0730bb08400506503109004a05001401301509a09f0ca0600300166e400a7f23a50dc41433c2c31653fc0db00b04941e44039c08b67e4d44ec1b43ab22a04608c68c0cb17c05f05a05a00027d12a53005a0000730bb24c30f, 0x37a6a238f38b07205f0000730bb04a08400501306509f0310900887596cb01600a7f23a50dc41433c2c305a05f05a00009f09001403105004d04a0840050130ca06509e0730bb00a7f23a50db00b04941e1b70dc4147ef68d00268c24c30f, 0x6e400a7f23a50dc41433c2c300b0b605f06a38f79f6a207108c68c0020a068d05f00001309f06506003108103f04d09e08409a00505004a04b7ef3b704941e3fe1b707c02d44e44c4637f13a513f0123eb30f24c3595ce0710000726bf38a06a, 0x38f6e408600a20802b05a05f2a17f23a50db0dc7dd00b04904b46a2e60c502f68d0c278d78f6d638a1ff69e0440d33192972dc3556513843735f509d0000140730bb04a08400501306509f0310900880206ca01d04337f7596cb00136d2df016, 0x22c3ab04608c3496610a438a0a56d66376b56d73552f035a3682ac3f81565f867779505f00038b38a64c0a500069e6363193550a400001403109f04a0050ca06509e05004d01308407d0850206ca08801d04337f7596cb0012df0168e1785007, 0x4a05001401301503009e08107309a09f0ca00507d0852df0206ca01d04337f0887596cb6e408600a20802b05a05f00136d0162a17f23a50db0dc7dd00b04904b46a2e641433c2c341e0c502f38f8e178500709d39c08b67e6514d44ec1b420c, 0xbb04a05003007303101303f01509f09a01465167e36d6a207205d2c30207f23a50db0dc7dd0c500b04b3443558cd08c15735a08b6c04d44ec10c3621ef20125f09d67a0b40980980000980fa5ba09800004050f09d0000bb09003108406504d, 0x6d50463843956c002b00004d09e0840050650310900bb04a05001401301503008107309a09f0ca6d50160017f23a50dc41433c2c30db00b04941e1b77ef67e65109864c34908c24c30f5ce08b4d44ec1b422c3ab0460460000ca06508400509e, 0xdc7dd00b04904b46a2e60c502f6d66d72ac2f03955f804600038b6800ed04300009f0ca06504a08400501301403104d05009e2df00a7f23a500b04904b46a0db0dc7dd01d0880206ca04337f2e67596cb6e408620802b05a05f07206a38b38a, 0x2a138435d78508c6806900070a00020983732972dc5f501e0000d367709800001d0886cb3bf75941505f00002b01d08838a0434150467596cb05a00001403105004d09f09e04a0840050130ca06507d08501d01e3ec3846ca2a100a7f23a50db, 0x28b3847593941a46cb6386a03733720d36bd69e79d0b637a64404416e0e54f404600009e0ca06509f05004d04a08400501301403107d08505a07200a7f23a500b11579202b04904b46a0db0dc7dd0c502f01d08805f01e3ec0468e16ca37f2e6, 0x6b66b36e73501380b90006808f165379e69e6b337976d3950a306190b63c0d538418879d6bd09d00009a05004d09006500f01403109f04a0050130840600ca0da01e05a01d00a7f23a511700b11502b0dc4141653fc81c0881706ca90b37f0d5, 0x1403100a7f23a500b11502b2df01d05a07201e04668035d09d3730b93846a03946e70d536e6a901e00079279190b8e477f0cf35602e24b6c93900b900007268035d65379279109d0b96a038490b6a177f0cf35624b10e09d00007235d395394, 0xb04904b46a03605e0fb4aa18003600079c05e05e00001405004a08409f03106506009000f00503001303f01579200a7f23a50dc4141653fc00b04b4c94ae1c11800fb05a00004a08400509e05004d0137f220c08a4d404600004a084005013, 0x3fc17c0f000800b11502b05717090b01d6ca37f0862080d504668d0020887596cb79238a0a56d66d76373550b663b66034c3f86b505a05e0364bf0c003600001405004d04a08409f03109006506001303f01500f00500a7f23a50dc4141653fc, 0x6443038cd3555c103600004a0840050130140312df01e67e65108c34900a7f23a500b11502b0571707920360a437937a63c13103600009e05004d0140ca04a08401309f03106506000f0900050302df01e67e65108c34900a7f23a50dc414165, 0xb04904b46a0db0dc7dd34d64d66e04463638a6d62ac2f015605a00009f09005004d0ca06509e04a0840050130140310bb07300a7f23a500b1152df01e67e02b6510571700db04941e1b70dc4147ef08c34903638b0720a432e8f537937a63c, 0x887596cb2a10db0dc7dd04904b46a2e67924141653fc81c3c207434b63a66337a05a0077858e16cc0726c07680a579410c3f816e0e509d1921774ae4aa05e0460000404ef09d00009f09e0ca06504a00501403105004d01308407d0857f23a5, 0x3102b2df00a7f23a500b11501e67e65105703607434b04663a35c01e00009a0da09c09006507d08509e05004d04a08401403109f0ca01306000f0052df01e67e02b65105700800a7f23a500b11517090b01d6ca37f0862080d504668d002098, 0x44c4637f13a513f0123eb45409b3358ce5cc45a54017e02b53d09503600004a04d00f08405008100503101303f07c45409b04900e7ef44c45a0c94f602b00001d08801e6e66e46cb0527590b57921703666ca01f91201e00004a084005013014, 0x7f23a50dc4141653fc00b7ef81c01d3351703666ca03801f6a237f41538776e00c01c6b26a036e79e6bd0360f918709421951d02b60829002b00001309f06506003108104d09e08409a00505004a03f0b504b7ef3b704941e3fe1b707c02d44e, 0x1e6e30520b579268967c0886cb75901d6e61703666ca03801f6a237f41538776e00c6ce01c6b23806a063836e6503516bd04600005004d01404a00501303109006500f0bb0ca06009f07d09a08408501e6e30520b57926890886cb75900a, 0x68967c41e1b74147ef6ca03837f41576e6ce01c79f3866388f168018c66963e24c30f2822c70e60e20e70d15cc00a00002b04601e6e30520b57927916890886cb75901d7718e40200690cf35600d03b05f3bf02e78501c39079d6c935b0c105a, 0x50af02b00000a0e301e00000a37801d00008801d01e6e36cb75905a01f00a00a00009001403105004d09e04a0840050130ca06507307d08509f03f0bb02b04601e6e30520b579200a7f23a50db0dc7dd00b04904b46a01d0886cb7592f92b7, 0x9a00a07d22b08600009f09a00a0a106e0000140134e405f00005004a06e05e00005004d08605a0006ca31f37963c66b66968065363d05702b1010383596a26c879d0460520000050130ca03104604600004013204600005004d049038000, 0xa50260af0b606400003103f08405000504a04d08104b3b704944007c45450348002a0b60001131da0af0000ca1160a500004a0640640000134c80a40000133a50a10000130144e109800008400503104a7f10940000730b108f00003008f088, 0x1403106006500f03f0bc0bc00070f8070bc00004a0840057f30b900009e2100b600005f08867e0a10a40a50260af0af00003f0310300130730af0af0000400af0af00070f3b30af00001d68767e79208f0ab02b3530940980a10a40640d7, 0x860880640af0b60940b90bc0bd0c100b0c200e0ce0d130412251907f0640000ca09f01503f07f07f0000653420d100006008114d0ce00003101300500f00e00e00006000f3a90c200001301403100b00b0000900650317b90c10000843fe0bd, 0x6e86538f168005d01e35d66b0520cc06407f0b679d0dd05200000a37c0b600000a7a707f00067e6510570640008f166b05d68035d6696536ca31f01d6cb64f37963c0523876a26c806411f10101c03d05200005a3990ab08e6ca00805e05f06e, 0x6d06d00079236d6a20ce0d331f01d0290c400b0de0ac0df07108c6880026910a064f3583466370e20000bb33c0df00006509f0dc0de0000732c30d300038f07275806a6bf67c36035f08c06a00036d79f3820726a23930ce0006ca6cb0ff31f, 0xc000001309d0fd0000601980fa0000ca10b0f90000500900053aa0f700000f3fc0f60000053b70f30000ca09f09e8420f100007908504a08485f0ed00005004a04b0e70000ca0650db0db00063891135566e0e600007d0852a10e300004d050, 0xac0f146a0df2e60f90f10000f34630ae0f602f0f746b46a07f0f90fa67e3e03948b62c70ab34d5e36b23550d70fd0c010416910b61e10e1145640f90000151201140001131c910e00001303110b10b00004050810b0000bb14e1040000300c0, 0x86ca0e301d64f34663c0e607f67e3e08b60ab0f10f90a10940c20fa10e1161092e62c75e30f100001410942610900001401372011600001400f00585610e0000053060fa00004a0810058120f90000e636d0e301d0db00b0de02f0e70380ed, 0xff01d31f05236d0ce06a6a23870e20f135911f67c10101c03d63866434b35466e05200036d6ca31f0ce06a6a238701d08c68800269167a00835806d0f139905a0a000b0a10b910f0ef11b0f100001349411b0000ca0ef0ef0000ca10f10f000, 0x11d39406411e00000a38d11d00000a07d0852b211c00005004d07a07a0006ca01d6ce38606a7920fe64f18c0ff0006ca0526e106a0e201d6ce38679279f3808f168018c6e86de6541380ea00038f35d6800e200000a23506a0006ca7926cb0ea, 0xd12c70ac1223045d812900000a33612200000a2f412100000a3671200000050130180180006ca0526e101d6ce0ff3793866538f16806de18c66963e63d65511e3590a879d1503d20a80003970060466910cd0a80ae0ac0a80006536a26c979d, 0x9e00501304a1571370000da03100501301504a08447a1320000738cd12b0002496e111c39711d03e00622d64665e0ab12900e0460b90a10db00b0de02f4620e70c546a2c71215e900600009f0c50c50000ab11c0381160cd0c20c31090ae121, 0x12210912113d66408d33d2f95e000600063813d1295c64c714008214213d0000140134eb14200005004d08208200000a09a26814000006530913d00007326613c0000ca0a70a70000da3e713800006500506004a0810311241240000bb09a09f, 0x526e106a0e20ea0066d66d70a800600000a3890a80006ca0526e101d6ce0ff37938607a79206a8e178511c0a80d336d1756a20aa01807e1206b61a924900663815065e65512b3551320f31370a10c40940b91240ae0c213810e0a747013c116, 0x267a0710006ca6e101d6ce0ff37924979236d0aa01806a8e178517507e1201a90d338612203215039711d36222d64667e12900e0b90a100b0de0710ac13d07100006534113d00065e6553441220006d66d70a80ea0006db4270ce0520006ca, 0x70007926ca00605206a01d7590e26ce6cb3864648e10ea0ff7853790071200716538f168018c6de66963e63d65511e12935904668d6a079d0020d60060006ca79200605201d06a7596cb8e17850071206a10e20ea6ce46436d1756a268d071, 0x3a57f18561d68123db1b84062324263fe3423a94329162b733d4120dc00070f25c0ff0000300090090000130144e90aa00005004a0760710003910526e805300000a05305200079279100677f6cb0206808e427e23e76f6e537938a0a376d909, 0x13d1170e91431441190090000130311191190000301ed1440000301ef14300009f1171170000134cd13d00004a03100500f08481e13300004a0840057f212200001300513311e00006009009a08109c09e01400f01308403104a06509f0050dc, 0x6e800936e3736a900900000602079279177f6808e40cf00d24b3567710e202e00705376d9090a317d6e806107f06437929438607a01c08e12566908f6cb6b33760713500180aa64a6780090ff0dc11e3580ac0c10ad0ae0b30bf1221330d25cc, 0x7910067718e402077f0e268035602e0076d76c82940060000067710e28e402068035602e79279177f0cf24b00d00705376d9090a30093806de0070000060206808e40cf00d79279177f24b3567710e202e00705376d9090a338606107f17d064, 0x6808f16530060070090cf02c63b0070006e86e56e18f105d68035d08e65300679279108f79d07f0646870cc00269101705e63b64f03b05a78505f0af78706e0860880940bc05500b10e11a18452e11649f10903a00900000a06b007000792, 0xa0a90a900009e20c0a300009f10c0860006cd34401e63b01e00006009a04a03f03105000f04d42d06b0000e40b60610000053f805500008507d2ac03b0000066538f168005d35d0ea6d66d76e56db3906e800705b6c83566cd63b01e03a, 0x4c30e900004d05006606600009e1e20e50000c40860de0ac0df00b0ed0f679236d02063b63666439c0a30a90af67e0bc0c13620fd0d20dc0e410b0dc0000301d90e40000301260dc0000905950d200006016e0c10000ca0e50bc00000a3100af, 0xac0bf08e0df00b0ed0cd0db44002f0f606b6ca0e301d01e0dc3540e51880af12f0086870661430780e158157327f01e0000300e10e10001131f70780000020e50660e90d20780ff10c06600009e01304d05086110c0001131e60ff000090005, 0x12d05506115007f0036da42739c0030000206cd79236d6a206115007f0c40de0ac0bf08e6ca01d01f01e0036366643920af67e3623496920030003540af12f00834668769200300300000a00300300002001f6cd79236d6a206115007f0c40de, 0x63667e0a90dc0000b635a67e01e00003a0206ca0066cd31f01d6bf63769f0e26d66d70290c400b00308c68800201e39c0dc0b667e65134900300015007f0af67e3490dc00001d11f3460a064f01e00003b79236d0e26a20206ca0066cd31f01d, 0xc40f612b00b0de0f00ff0e70ac0fc0df0b85c406e08810c0cb17e0fb06e00001503f0130fb0fb00001314810c00001303f0bb0fc0fc00006017c0ff0000ca0f00f00000e10e50e900000a0e50e500038d37c6a00e500000a1810e1000354349, 0x38f0dc0004276da39c0cb0000896d70af00000303a0206ca0066cd01d6e131f79236d08c15401e0af0dc0e967e06e35569666e64c08838f06e0000057716cc6ca76e7683f808800008c03a0206ca0066cd01d6e179236d0d363b63639302964c, 0xe90cb67e65101f0e406e00034b0206cd6ca79236d0dc34935463b6363936d66a26b50290611500c40f609c36200b0de0bc0860c16920ed0ac0fd0a30df10c1190d210b0e40e400011312711900006531510c00009c01316209c00066e64c088, 0x206ca0066cd01d6e131f79236d06e0e41546880e900267e11f00806e00003a0200066ca6cd01d06e42701f31f79236d12d0af0e967e65100834b11f67c0dc34a0446640e400008401304404400003a0206ca0066cd31f01d79236d06e12d0af, 0x39c0066cd01d68800211f79236d67a31f6e11540e908c0d310b66965b76169612b0a013213710c0c400413b0040000051d810c00003a0200066ca6cd01d06e39c42701f0e46643553540dc10b00000603a0206cd6ca0880550e26d60e400003a, 0x1091221260df2e62f00d80210d230b5df30e00400014307858112702102100004d0210210000134c512700009e1eb12600009e7db12200000504a7ef11e00009a09f05004d04a81c11900009e00503100f0140840130d90d900003a0206ca06e, 0x2f0ed0ac0df0bf06602602102600003a0200066ca6cd01d06e39c42701f0036e10e331f79236d08c1546880e900267a11f00806d00465a0e46643466653830426d66b502903b3e30c40d90c80f60cd0db00b1190de0c506b44002f11e0ed0ac, 0x6cb00306e39c42701f00412d0af0e410b0e966402611f67c00210104406607866500300000a0e807800000a19f06600039c66479236d0af08e0206ca01d4270e300805e1453486870dc0026923830426b50293720c40f60cd0db00b0de06b440, 0x1b66566e3556382d004400035401b65138c01b00028b06f1ff67c8b604403a00001d6e16cb31f00379210167c0cc67e0b638c6a00e136d00902600001d6e131f0037926db24b0cb0e10b638c6a000400000679203a02036d6ca6cd01d31f6e1, 0x36d05739736169e6366926963d211f36f0440006a091167779e05700000379238c0dd63836d05704400001d03a0440b635b65111f06e39163601b35566e03a00066569234906e00003a01d0446361ff38a397391685638665002349692044000, 0x9d13e0af01b0000846110af0000bb14709d00009f06506003108104d05009e08409a00504a01301503f7ef04b3b704941e3fe1b707c02d44e44c4637f13a513f01209d5500ba07800006532706f00000600331f02603a01d7920440646518f0, 0x2e62c70d20ba0000845e20d20001190d70af0ba0ba0000845130ba00009f1030af0007920b606436d0206510e331f0030060726360e201b3556966a20fa06111e0940e703808c0a10f346a46346b44001e0d72e62c70ae06f63c6160f6104078, 0x41e0d20f00d70af2e62c70ae0df06f0d86160f62ff1040ff0fc0dc0e40e82a660701b0000852880e80000852a70e40000037925125e10dc2ce0e40fb17e0dc0000131460e40000ca1060dc00009e1b70d20000ab0e30ba0a109410e0c2116109, 0x1e00001d6e131f00300602603a01b28b11f01c03d01b00000600331f02603a01d6e10e37920440b635b0640cb65111f02036d01b39338a3916a26853e06920610ab01e34967a63c34d6b20ba3550fa11e0940e70380ed0a10f346a46346b440, 0x1f304400005004d07503a00000437f01b00831f01d00300679202636d0090090006386a000801d0e167e68728b0021ff34f69635469e8b635f3d269237202600000437f01b00831f0030067920b667e28b1ff01736d3856a238f07235f36008c, 0x900000a05800900000300679201d31f6e100437f01b00801e00939738c01c69e63667e01739436d69206d3468b69153d237503a06100b0a10b90ef0640750040000134910750000ca0f806400003a37506d0080940ed12604412706100009e, 0x2e6c92490a83906e800705b0030000030067927910046ca77102077f0cf00d0690e26cb24b3566c500912e35069e39705205379d27e69176f0020660030006ca7710e202079279177f0693566c50cf24b00d0030066360520536e81ff0096e5, 0x76d9090070000030b517501768003302435f3603de0ea6d62496e16db1106e800439923e0cc0060070000052e10060000b503306d01967e0cc64f0a005a00b0a10b910f0ef11b0040007927910060036cd7718e402077f0cf0690e224b3566d0, 0x30330b565368001700d63635f3603de0ea6d62496db1100040b601b00d00000a10801b0000030b501768000703306c3590096cf6e56db0d537f13600464f39900d00000a0090090006d06cf3780090000030330b51750240178e40076360a6, 0x201b0b607f36d6a00e101b00000700d0206ca31f00369500200401b39901e64f07263679f00400000700d0206ca31f00369500201b0b60a936d01e00000a05401b00000700d0206ca31f0036950020170cb00437f00400000a40c017000007, 0x700369500201707238f01b0cb37f0b503300434691501967e36d6a238502e69e0526b53d28b602e0000b503306d01937503a06100b0a10b90ef0640750520000030b503300434600d02000706c3596370f102e00000700d0206ca31f003695, 0x6ca0076d66d705502e0000030b503300434669500200d0200176ca00701907238f01b0cb67e91537f02e7a312c67234d3e33746656b505339401b00000d00301907238f01b67e6a23850b503300434669500234f0e669e1a905300000d0206ca, 0x1260df05302105405805a0455a100700011301503041805a0000050904cb05800009058e0540000bb3030530000030b503300434669500200d02001701b01e91535f02e38f6d508802e0000030b503300434669500200d02001701b01e91535f, 0x36d38f1830040000030b503300d00402e14500701000300000d0206ca00700369500201701b01e0cb37f01967e0b503300434635f6370e331f0d306d66e66566c12b1b10420296b50c40c80f60cd3720db00b0de0c506b44012c02f0ed0ac109, 0x13005300000338e39567e6513490420000181503980211f802e00000a4fd02100005004a07b01e0000738f501b00000543701000000a00d00d0006e10013786ca00d77f37c7912c501900d00045c6c439800d00005d1836d20680a86e1007000, 0x8800007325f0830000134d107b00004a05008306b00009e1fa0690000033880010100f308f01b11e0380ed41e4630d205b05d5d30680000bb32e05d0000bb31a05b00000338800108f01b00b1380a10c40b90531951840a754705400006009e, 0x1b6cd6ce06c01e38737a03235d64f08c46402402e6b036e0426386a034936c79e67e0540940380ed0680a146b0f741e46a06906b11712114207b0832462010880a00a60a902e00001503f0b20a900001303114c0a60000145b50a00000301e7, 0x6a00070000030040073886e10a800d04e05400700000363e66b66c1700b50333460540000030040073886e10a800d00134c64566766e02e8e41257680b503301645c36034604204e04e00000a04e04e0000030040073886e10a800d0010100f3, 0x1092f90dc0c500000a08507d2d80dc00005000504a7ee0cb00006533f0c500000a04c04c00000d04e0b204e0000036e101601d1706ca0b20000030b636c38e6a004e00000336638818300d0000030076d56393886e101d6ca1700160b636c38e, 0x66766e04200400000304236c38e37d6a004200000304e00d6e10010161706cd6ce76e01e38737a03201035d64f08c4640426386a034904c79e67e0c50940ed0680690e206b07b04200009e2040e200008d0f300b0c20c30a10d10c50cb124116, 0xe80e800004050b0e800003012a0e40000130d00d000008d00b0c20c30a10c50d110e12411633d1092f90dc0dc0000057da0c500000336c11d37d6a004c0001316c505405900d00079212c0192cb04c00700000400700d00104e63905434c645, 0x40016e136d0161700b245303234c0e400000311c6cd6ce76e38737a03264f46408d0dc0940e70380a10f346b0f746a02f1212f95f91170e43956380320000e70f30384630ae0f646a0940a10ed0bc0c10d00e41930e807805a0e4000031013, 0x6676e134c0ea05466b66c0594533543500b60e96380e43976b300400000a3310e90000030040073666e100d0ea63964d0b201d34c0b666b79d0e43503976b300d00000a8c20e40000030073666e10040a800d04c0e445366e34c00d00000304c, 0x300d3660160b217076e8e17856e112078700435237665167337202467405400000300479212c0eb0192cb36c35200d65a00d00000a26300d00000300d00479212c6950190b50332cb36c00267e3330cc14566400400000300d00436d3666e8, 0x2467e08c39435d0ea03e00000300d3666e10b236d6e80546a10a80161706cd6ce38076e00467c6913698f03940ea01039803e6460681290c30cb03e00000300d3660160b217076e8e17856cd6ce3806e112078705467500867c07e369054000, 0x6ce38004300000300d36d6e83666e10040160b21706cd6ce76e3863800546a10a803e6386a079d37605967c37a63a0100430680c30cb12969664603e00000317076e6cd02408c35d35963a05900000300d3660b201617076e36d6e86e103e008, 0x300d3666e136d6e803e39a0430e98e41706950330026940110ea35f0eb6366c634804c63a04c00006c3590090eb00000a01101100000300d3666e136d6e803e39a0430080240540337817910e900000a1bb0540000030b567c1706ca01d6cd, 0xb60e56ca6a90e46a07941706b369503307100206d0986940e90f11380940e70380ed0a10f341e1260f80930fb5040fc03e0001131ee0fc0000050904c60fb0000ca03f09f09a09309300000a09f1120f800007324f0f100008107321a0e9000, 0x9a00504a05004d0600ca01304904b7ef3b741e3fe1b707c02d44e44c4637f13a513f0123f918f1020400400000404ed0400000bb03f0c70c70000650bb04c04c00033533b68304c00000300d3666e111c08f36d6e803e39a36c04300804c01d, 0x401030d704000001401305043810300004d01a01a00007d09a2161020000ff1020c70ff0000846011020000845170ff00000300d3666e10090f300466d65512946b0cb46a4630c31212c704c61c1040c70400e900009f06503108103f09e084, 0x82c536c6e117003335f0ea3986a037d00937b77101003e36d0040e93460400c30dc0cb66312904000000300d1053666541707710102c536c3986a037d6e100937b0e90f301b11c00411e0940380a100e4634400f80ae04c0f60ff10213501a]
private def sub_c_0_11 : List Nat := [0xf80fb41e0fc0934820fb00004a0770770000132431060000730970970000e90a86a13ba6c612090906c6a900938710300045c7680e900000300d3660082c536c1700331056e135f0ea3986a037d00937b04034c65465534604000000300d366, 0x1702c510536c0400e91030a801d04e0b60e46b30710fb65463613101e0970aa04000000300800d08f3662c536c17003306d0406e18e40e90a810301d0b60e46b30710986a904e69500200434635066d63a12909700e0aa0b91060770a11260db, 0x4e0000030400b517000d3666e16ca01d6cd6ce3860040ea63a13179d66963d12935504665465537904600000303e00d3666e10080406ca06a01d0246cd6ce08c03335938635d7910596c978179d39505467e04000000300800d3666e108f8e4, 0x3690cb0680c30cb00009e0810738280e900000300d3660400b56e11706ca06a8e178579178103e07e09712002167702100000a10d09700000300d3666e10400b51706ca06a01001d6cd6ce38600434c79d66963d3981293550cb6540c3369068, 0x9a09f09107600009f06506008103f04d09e08409a00504a0500140ca03003101304b7ef3b704941e3fe1b707c02d44e44c4637f13a513f0123eb0b134c3760764e94cd0991dd04804800000300d3666e10400b51706ca06a010004669654129, 0x36d0213690436e76660dc04807904800008400501304a09e03107986207900000303e00d3666e136d0400b51706ca06a04635d0213690436e70dc11e0100f303841e0e946305d01d6ce6cd0ed06939801b38607a0040cb0480760c75c1048000, 0x404601b01035d0f308c0486a005736c3760028f06900dc11e0940380ed0680a146341e06938b06b11705b0e967c14207b2462010885ca0a60790100000bb03f0c907900000304604e00d3666e10400b51706ca06a35d01d6cd6ce38607a03e, 0x480040000145b004800009f0b00460000301dd04200000300d3666e10400b51706ca01d6cd01037a0436ce38603e36d0046a091179d36c6a166603202e02e00002e04202e0000030400b517000d3666e16ca01d6cd6ce38607a06a03e08f36d, 0x1836167402100000302e03e00d3666e136d0400b51706ca01d6cd01037a0436e70dc0e703846b46a2f91210f302f6ce0ed0690f70940a108d38607a06a11c08f00435d04e38e3980210345f90cb3760711170aa13d0831430420e80d7046076, 0x36d3666e111c03e0400b57911707816ca01d6cd01037a0436e708d0dc0e70380f346b0f746a02f1212f902e0040ea0215f905438c36167d00400000300d3666e10040ea02e0400b51706ca06a8e178501d6ce6cd03e3956a112037378707e675, 0xa36b0460000727586c06bf39704000000400300b0c40070f56ca6cd01f0b602302e0293880c607203e00003744d6d969e36f02e0007590dc02100000d10901000011600e0f70b90e70a100d00d0000140133a200d00000d004004000003, 0x33a0710000030040b51706ca39a67c0460e70540f336f02f6bc0680540001090e305b10c0e703846b2e62dc5f506800008507d29705b0000030b539a0940e70380360a10f300e44041e08e04e0f808c05421805400008451f05400003f09204e, 0xb00000145ba0990000030c30c500b0a11240710c419a07600709109207909100007d09a23009200000307600b0c31380a10c40c50d113c12419a3230710795e01e523c08f0ee5d00910000bb24d08f0000bb1520790000738ce07600000a065, 0x400d0070ce00b0f91380c20f56ca0e30d50b60232e604036f3886776a204613c0910b10995f50b00910000152d50b10000040030b51706ca39a67c7700d50e337d04600710905400b0c21380f92e613c0911140995f50b009100007d09a21d, 0xb60232e60d504036f3886776a20460b013c01e5f50b111403c0790aa1e501e00004d03c03c00007d00a2910b00000030040070f50916ce76e38646438800c6a20996b211d36e6a00d60910000030046b60070396ce6b246436e099000010003, 0x6cb02103e01e0ce13a39b3800066ce08c0b63590406a238801e0000030040070f539a68500203e09101e6ce76e38638800c4646a20996b211d36e6a00d601e00001000300400d0ce0c30c500b0a11240710c419a10e0f91380c20f56ca0760e3, 0x36a3516500270000040036ca6cd01f01d0b66d90e16a038e07f0270000030ed02113a03c39c02708c03311102100005004a08b03c0000030080e70f30384630ae39b02103c08c0331180210000050ec03c00004d05008a0210000040030070f5, 0x6a00e57941710540680b06bc5f536f03e07103608e04e07908004e00001303114908000003008007900001503f0b40710000300151c403e0000040d604603c0000030040070f56ca0270ce6e70d56ce76e38638800c0996b211d36e6a06386bd, 0x39a01e0e70f302f02102704368500204e6cd01f0b60546a002e38e01e00000d0040b66a00e57941716d706802e6bc02e00004679e67705400001000d0030040f502139a0436850020b50e70f302f03846b6ca3806ce0e30b62e60403886a203c, 0x79400900000400339a67c64f01f8e40cf69503306c0eb00234600967a63737d03c35f0e410301d0270006ca01d0246ce08c03338602c05901f00000339a0076cb0f56ca01e67c64f03537f01f0246ce08c03338602c05901e0000030070f56ca, 0x8a0000040030b51706ca6b612001d6bc6b20396ce0188e107e7850390000148840710006e06e32f405900006533b0430006e16ca01d6ce06c01f02405965408c34402e0000040038e40cf6950b506c0eb00200967a37d03c0e46a001d11d103, 0xd01000300439a01e6e100902e6ca06a02700701d6ce4640dc0e70f303846304311c46b2f908d0595e00ee11e0710e90d832108f0940a10de0ed06906c08e35d0bf6a20395cc0a80831406b25d036e08a08b09000009059908b0000301ae, 0xf346b00e4630710f84400592f90ae04c0e95e00f60ff0d809009105610213501a49e01a0000bb0b70910000bb15c09000000401e6e10070270096ca01d06a6ce06c3863808e17850900911207876760090000046a16bd11d1506a06500e1091, 0x1901e6e111c39a08d0dc0940e70380a10f346b00e4630f80592f909104c5e00aa0590000bb03f0d40aa00008452a0910000330b539b00600600000400d0100030cf0330b501902001e6e111c39a0076e765008d0dc34611e0940e70386540a1, 0xb40bd0c40d90cd0f31261190f802f44009109207d02a0aa0b721814357b02a0000134ca0b70000130144e70aa00008508104d04a02a02a00007d29507d0000b70910aa0910000846140b700001309e0310142d20b40006966620b0000010003, 0x40096cd0cf00e6bd6ab05200e0000040030096cd0cf0330b50198e401e6e139a0461201038eb35f0a87946396c76a037b01a00638364f0590b012900e0b90a10de0ac04c02a00e00000300d0460b503306d01901e6e111c39a0070ad0ae0b3, 0x36e13a6bd68501800267701e00000300e1706ca00901d37f4276da28b01700000300900769501901600267e0f56ca01791037f28b42700e00000401e6e100900e01d0b66ca0e401a0cf6bd6950b503305200269e67a3de00900000a24a01a000, 0xe1700176cd67c64f01f04c00000300400e17001776e6cd6ca00737a9126a28e135d78521402a00000300400e17001776e6cd6ca6e19123886a201e67c02435908c01e00000300400e17001776e6e13886cd00c6b20076ca9120fe6ce464380, 0x6ce6cd6a10971200186bc01800001000d00300e1700176cd02a02e01e76e6ce00704c4640dc0380e746b1210ed0690940fe07a38600903435505965606712b05a07d0480830340000130144d707d0000134b906700005004a06705900000301e, 0x2a04c4640dc0380e70f34630fe38008c0226660b80940a102f11c00908d46b1212f95f91170ed0710d206911e07a01b05d5c106b14207b0832462010880a60a90f00a001b0000600be04800000a02202200000300400e17000779178101e017, 0x8513406b0000da5380670000bb15a05d00001309f0bb08113f05a00008205900b0a10b905a05d06705900001349a0670000ca10a05d0000ca10005a0000820940ed0690e207b05900001000400300d00e1700176cd6ce38663801e76e007, 0x6666506bd07e0b812b04801b0ea05964605d1402555c106709d0180000da54606700000d00301e00e17001776e6ce6cd00702a04c4640dc11e0ed0380710d20d80940e70a105a0de06908d11c6ca5c505d31e31706708b0c006b1430fc57605d, 0x1835d6a203903465434466603201800000d01000300400700e17001776e8e17856cd02a02e01e6ce04c4640dc0380e70f34630ae0f602f11c00908d46b1212f95f90ed0710d211e3800fe07a38608c2140346540180a83956a0638022373370, 0x8d0dc11e0940e70380ed0a10f346b4630710690de02f2f91210d25f90d811701838800c13a01b6a20996b25e039512008f3216a079e08b0d603614308e1580070000bb33501b00000300400e1700176cd6ce02a04c38000776e0fe01e00902e, 0x13e00a00000a2ec00a00006018700e00000300764f00c35569463801c00c0000058b800c0000030040078c36ca6cd6ce76e9123886a28e767c02435908c00900001000d00400300700900e1706ca0176cd6ce76e38601e11c02a0fe04c464380, 0x1201800001309f06506003108104d09e08409a05004a03f00504b7ef3b704941e3fe1b707c02d44e44c4637f13a513f0123eb45409b1930964f00a253f54a24c2e108c0120007991910170000030100040f68c36ca0092e60e300a0b15645e1, 0xb0c20fa0f92e62c75e300c0000056e901e00000700401000308c34666d66e0ab3d23880088c36ca00901d0766e869400201c6956876a06380e67920dd3720fa6b60940e70380a10f346b4630f80d74402c70ae0430f600e00a61c104078017, 0x2200000400300708c0088c36ca00901d0726cc35f7686d513b0c400b02101e69400268706611d6c001800000300400708c0098c36ca38735804000c7701366e800c00000400301000d08c8c36ca0090e364f34663763c00c66d66e0ab01801e, 0x401000300700d8c36ca0090e301d6d615402903b0c40c80db00b2e62f002f01e69400268706611d5f802a00000400700306d0080098c36ca0760cc02113667e00b1380236e80b60a10c40d302205319a0291a024e03754b022000073139, 0x30098c36ca0760d301e00b1380230c40f119a1a053f11a03305235f69e0220000070030040080098c36ca08c06d00c01838802264f02a35f69e01c69401e00b0230a137503a0b90ef06407500c0000030048c36ca00901d00201c06634f01c, 0xf00000500f4b000f0001130304230320000030040108c36ca0090e300b0c20c30230a12e60c50d134e12466d3230ab2c73045d602d00000434805e00834666d3d206105237503a00b79208e0980a102a0b90750ef02a00003f09502a000004, 0x1c00000300401000d64f3486cb03505e0088c36ca0090e301d07601c02a03379208e02d11e0940e70380ed0a10f346b4630710d205a02f2e601b00f3d26bd6bc3e005b2dc0b60465f500f0000070d837503a0440981271e50325d509005600f, 0x6ca0090e301d06306f67e6875d60a503200214f0340d05570d70370450390581db0320000134bb0390000300151b403700079c04f0340000601a40320000030048c36ca00901d3d26bd3e09110b602d0000030048c36ca00901d6963e06380b6, 0x828c36a36e86cb03505e0080096ca07611e0940e70380ed0a10f346b4630710d20e205a4402e60ae01b0d80f62c70326a06389116c002615037200e0d76b667e00a0f861c14f07801701200a0000040030100070ae0f60a16670ab6e80088c3, 0x210c30231416e839136f69e00a00000300400701000c3598c36ca0090e364f34802266700f69e39701c0ab00a00b0c20c30a12e62c70c50d11243233045d600a00000d00301000700400c64f34835902266700f69e39701c0ab02d35f033360, 0xf00000808c03305e08e05f00e00005004a08700c0000040030078c36ca00901d00c35900a00e3606d60296d70c400b02101e64f3486670553e001c11d00a00000300407263669e3883486b564c34e00e00000300400700c3590098c36ca00a, 0x40070098c36ca0290c400b0ed00f0f60d96d76b56d600839a67e0cc00c01d07605e05f08e0330521151266a30a414401201766405565965a0c123935149d12701c01200004d06201c00034834664c01700003012801200009e01403106082a, 0x30070040106cb00839a67e0cc0350098c36ca29d00c0760296b50c40d900f00b0de0ed0ac01b01208c69406d0611260d30df05f6a30a40931440150805a801701c04549200f00003f0f401c00003f0f201700001503011312301500000d003, 0x69e6368c36ca00901d00202506634f00a0000030070048c36ca00901d0766cb00800a39a37a00c29d67e00e01207263669e38834600f91501569467a0470e68b63943d265036800800014502a01500000307639a00c00e38b35f00f01200000d, 0x64c36134f35a01263c0120000ab0e33550fa11e0940e70380ed0a10f346a46346b44041e0d20d70af2e62c70ae06f0d86160f610403407819313e47551201201200003f1070120000076916940cc0e00d300e00f0000130144ec00e000003004, 0x34e01c00000465065936f3d201700000300700400869138800967a0120b605434f07f01434e36f65001200000300400d0098c36ca0236bc0e70680f302f0140000040070030086910e00cc3888c36ca00901d07600f67e65100c76135535466e, 0x1d65963c3446670ab2c73045d601e00000769467e65134b34966764c05736101c00000300707238800863669e00a6910cc01201c67e65134b35c35434f64c3610120000030070046910b58c36ca00901d0b605434f02c0e507f64d6b6017014, 0x400701000d0723880080b57928c36ca0090e301d01291238705c67c6850cc7700026e869401c03c04e0e56a000b0c20c307f0f90a12e60c50d112401e00565864a0ab2c702b5e30120000052730050000030040070100098c36ca3232e60e3, 0x5cc37a63669e00501766e00500000308c08e07600b1380a10c40b905319a11a0a754101c0000070040030b508c08e7928c36ca00901d07639a0b667c6850026920540e56a06b607f01436f03600b1380a10c40b905319a11a0a7541014000003, 0xcc0b508e07611e0940e70380ed0f34630710a30d201b0bf5cc00c01701c0170000134d401c00009e20801700000400700d00301208c0080723880146910cc65167e34b6920b508e8c36ca00901d07601c11e0e70380ed0f34630710d201b0bf, 0x40030088c36ca00901d00500200a68591200500000300400701000807238801201408c8c36ca0090e301d6916920cc67e65134b00501700b0c20c30230a12e60c50d136f12469e3239127703e06670ab2c73045d600500000700d0030e0, 0xc00003f0a20120000040030070050088c36ca00901d6cb00268506610138b00a38a39768663803d01266e66535539166400a00034935b63801200000300401000d0098c36ca01d0020660e36d60296d70c40c836203b2f00db2e65f802f00a, 0x8e07908c00f05821801205101400b00008460801400004a08102801200000400300700800a6910e00cc0058c36ca00901d0766cb39a10100c38b6516da00f00e34b35c0d30126e86673910576d60296d764c0c40f609c0c10bc0860fd0d0194, 0x296d703b0c40c80db2e62f002f5f80b635c65108c34935a63700f0000040070038c36ca00901d00800c68500a6910e00cc0050b579207679439711d6d60296b56513e00c40d90cd0550db00b1190de06e44011e0ed0ac36f1220a301b0360d8, 0x3520fa11e0940e70380ed0f346b4630710d20e22e62c701b0df06f0d80135d603e14308a1440440422ff0340145a55920364b71ab00c0000bb3020140000134d001300004d07001200000300400701000d00b00800a6910cc8c36ca0090e36d6, 0x35c00b00000700800a6910cc00900b00c00d00b00004163835c00d00000700400d01000300800a6910b579200500f3916e80ce0d369208200b8c36ca00901d00c6850e00cc0e307606e34905702d6500b635c35a3e000e67a63c0ab0ba077012, 0x6a23880726cc0c638b7680b63e00080b567c6850cc39300267e65169408934b0556670050000040030056a238807238b36001800800000700900800500a6910cc00b67e0b60540e56a079400500000400300700800a6910058c300b3930c6694, 0x6ce00900900000400300600967c37a38b6a200900000800500700300401f02e21b38b6a20090000040070090200cf6e80060060000080040076ca01d06a6cd6ce7703806e80090000056e10080000050010010000030040078c36ca00901d005, 0x200cf6950190b503301600210502769464f69e0150020000050030060080040070090b201d39a0b66ca67c0e401a0200cf6b669536000269400900000902000a0090000040050070030088e40cf6950b503301600235f6940ea01100a0006cd, 0x600000600c00337a00300000700667c00600000a00800200500b00700c00d00300402401f02e08c21b0746a200700000b00c06c00d00000a0026cd00c00000a0026ce00b00000a00801d00a0000026ca00a000004005001003008007006009, 0x600100d00735d00100000300a00100400200521400100000178500100000d0070050018e10010000090720070000030046a2]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 12 12 4095 63 4752 95 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 946323 707360 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 946323 707360 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 946323 707360 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
