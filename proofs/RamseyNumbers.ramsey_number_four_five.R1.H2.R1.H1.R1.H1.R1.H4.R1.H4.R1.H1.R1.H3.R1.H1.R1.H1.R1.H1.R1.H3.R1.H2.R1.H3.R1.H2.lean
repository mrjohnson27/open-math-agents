import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (136, false), (141, true), (148, true), (155, true), (134, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0x7a14b0006e14b0005e14b0003e14b, 0x7c44b0007a44b0003e44b0007a34b, 0x1005918b1002d18b0007316300070063, 0xc02d28b0c05328b0c02728b0c01728b, 0x1803338b1802738b1005338b1401728b, 0x1402748b1805938b1802d38b1805338b, 0x55471000514710004947101402d48b, 0x4d671000496710005d471000594710, 0x5d6710005967100055671000516710, 0x55871000518710004d871000498710, 0x4da7100049a710005d871000598710, 0x49c7100059a7100055a7100051a710, 0x59c7100055c7100051c710004dc710, 0x526710005e4710005a4710005dc710, 0x494810005aa71000568710005e6710, 0x5d4810005948100055481000514810, 0x55681000516810004d681000496810, 0x4d881000498810005d681000596810, 0x5d8810005988100055881000518810, 0x55a8100051a810004da8100049a810, 0x4dc8100049c810005da8100059a810, 0x560810004a0810005dc8100051c810, 0x5e681000526810005e4810005a4810, 0x494910002d4910005aa81000568810, 0x358910005169100049691000514910, 0x49a910005189100049891000418910, 0x51c9100049c9100041c9100051a910, 0x526910005e4910005a4910004a0910, 0x556a1000516a1000496a1000568910, 0x5e4a10005a4a10005d6a1000596a10, 0x520b10004a0b10005aaa1000568a10, 0x5e6b1000526b10005e4b10005a4b10, 0x4dac100049ac10005aab1000568b10, 0x4a0c100059ac100055ac100051ac10, 0x526c10005e4c10005a4c10005a0c10, 0x5a4d10005aac1000568c10005e6c10, 0x568d10005e6d1000526d10005e4d10, 0x4e0e10004a0e100049ee10005aad10, 0x5e4e10005a4e10005e0e1000520e10, 0x5aae1000568e10005e6e1000526e10, 0x569310005ed21000569010005e5010, 0x45a618004586180045661800454618, 0x55c6180051c618004dc6180045c618, 0x5de6180059e618005dc6180059c618, 0x5e6618005666180052661800460618, 0x454818005ec618005aa61800568618, 0x45c8180045a8180045881800456818, 0x59c8180055c8180051c818004dc818, 0x5ec8180056681800460818005dc818, 0x5d4918005949180055491800514918, 0x5d6918005969180055691800516918, 0x4da9180055891800518918004d8918, 0x5da9180059a9180055a9180051a918, 0x51c918004dc9180049c918003dc918, 0x5a4918005dc9180059c9180055c918, 0x568918005e691800526918005e4918, 0x5dea180045ea1800456a18005aa918, 0x45ac1800460b18005eca1800568a18, 0x5e6c1800566c1800526c1800460c18, 0x5ecd18005e6d1800566d1800526d18, 0x520e1800460e180059ee180045ee18, 0x568e18005e6e1800566e1800526e18, 0x56931800569018005ece18005aae18, 0x45a520004585200045652000454520, 0x55c520004dc5200049c5200045c520, 0x5a4520004605200045e520005dc520, 0x5685200056652000526520005e4520, 0x45672000454720005ec520005aa520, 0x49c7200045c7200045a72000458720, 0x59c7200055c7200051c720004dc720, 0x566720005e472000460720005dc720, 0x5549200051492000494920005ec720, 0x4d692000496920005d492000594920, 0x5d6920005969200055692000516920, 0x55892000518920004d892000498920, 0x51a920004da9200049a92000598920, 0x49c920005da9200059a9200055a920, 0x59c9200055c9200051c920004dc920, 0x526920005e4920005a4920004a0920, 0x456a20005aa92000568920005e6920, 0x5eca2000568a20005e4a200045ea20, 0x5e6b2000566b20005e4b2000460b20, 0x5a4c2000460c200045ac20005ecb20, 0x5aac20005e6c2000566c20005e4c20, 0x5e4d20005a4d200045ed20005ecc20, 0x49ee20005ecd20005aad2000566d20, 0x520e20004e0e20004a0e2000460e20, 0x566e2000526e20005e4e20005a4e20, 0x569320005ed220005aae20005e6e20, 0x45a628004586280045662800454628, 0x4dc6280049c6280045c6280041c628, 0x4606280045e628005dc6280059c628, 0x568628005e6628005e4628005a4628, 0x45682800454828005ec628005aa628, 0x49c8280045c8280045a82800458828, 0x59c8280055c8280051c828004dc828, 0x4a0828004608280045e828005dc828, 0x566828005e4828005a4828005a0828, 0x5e4a2800456a28005ec828005aa828, 0x4a0b2800460b28005aaa2800568a28, 0x460c280045ac2800566b28005a4b28, 0x566c28005e4c28005a4c28004a0c28, 0x526d28005e4d28005a4d28005e6c28, 0x460e280045ee28005aad2800568d28, 0x5e4e28005a4e28004e0e28004a0e28, 0x568e28005e6e2800566e2800526e28, 0x5ed2280056702800526f28005aae28, 0x458730004567300045473000569328, 0x49c7300045c7300041c7300045a730, 0x59c7300055c7300051c730004dc730, 0x5a4730004a073000460730005dc730, 0x5687300056673000526730005e4730, 0x5e4a30005a4a3000456a30005ec730, 0x4e0b3000460b30005eca3000568a30, 0x568b3000566b3000526b30005e4b30, 0x5a4c3000460c300045ac30005aab30, 0x568c3000566c3000526c30005e4c30, 0x526d30005e4d30005a4d30005aac30, 0x4a0e3000460e3000568d3000566d30, 0x5a4e30005a0e3000520e30004e0e30, 0x568e30005e6e3000526e30005e4e30, 0x5e5030005a503000526f30005aae30, 0x45ea3800456a3800569330005ed230, 0x45ac38005aab3800460b38005aaa38, 0x566d3800526d380045ed3800460c38, 0x460e380055ee380049ee380045ee38, 0x5e0e3800520e38004e0e38004a0e38, 0x566e3800526e38005e4e38005a4e38, 0x5ed238005aae3800568e38005e6e38, 0x5eca40005a4a400045ea4000456a40, 0x5ecb4000568b40005a4b4000460b40, 0x45ed40005a4c4000460c400045ac40, 0x45ee40005ecd40005e4d40005a4d40, 0x5a4e4000520e40004a0e4000460e40, 0x568e40005e6e4000526e40005e4e40, 0x556a4800516a4800496a48005aae40, 0x5a4a48005dea48005d6a4800596a48, 0x4a0b48005aaa4800568a48005e4a48, 0x526b48005e4b48005a4b48005e0b48, 0x49ac48005aab4800568b48005e6b48, 0x59ac480055ac480051ac48004dac48, 0x5e4c48005a4c48004e0c48004a0c48, 0x5aac4800568c48005e6c4800526c48, 0x526d48005e4d48005a4d480059ed48, 0x49ee48005aad4800568d48005e6d48, 0x5a0e48004e0e48004a0e480051ee48, 0x5e6e4800526e48005e4e48005a4e48, 0x527048005e4f48005aae4800568e48, 0x5e4b50005a4b5000569348005ed248, 0x5a4f50005ecb50005aab5000568b50, 0x5ecf50005aaf5000568f50005e4f50, 0x527058005e5058005a5058005ed250, 0x5ed258005ab058005e705800567058, 0x526d60005e4d60005a4d6000569358, 0x5aad6000568d60005e6d6000566d60, 0x527060005e5060005a5060005ecd60, 0x5ab06000569060005e706000567060, 0x5e4f68005a4f6800569360005ed260, 0x5aaf6800568f68005e6f6800526f68, 0x5e4f70005a4f7000569368005ed268, 0x5aaf7000568f70005e6f7000526f70, 0x527070005e5070005a5070005ecf70, 0x5ab07000569070005e707000567070, 0x569378005ed27800569370005ed270, 0xa9062010990620100569380005ed280, 0xa946201099462010b9062010b106201, 0xa988201099882010b9462010b146201, 0xa4a220109ca22010b9882010b188201, 0xbd222010b5222010b4e22010aca2201, 0xac883010a48830109c883010bd62201, 0xa1ca301099ca301091ca3010bd08301, 0xb50a3010ac8a3010a48a30109c8a301, 0xac8e3010a48e30109c8e3010bd0a301, 0xbd4e3010bd0e3010b50e3010b4ce301, 0xba0c4010a20c40109a0c4010920c401, 0xb50c4010b4cc4010ac8c40109c8c401, 0xac904010a49040109c904010bd0c401, 0xbd504010bd104010b5104010b4d0401, 0xba4e5010b24e5010aa4e50109a4e501, 0x9a506010bd0e5010b50e5010b4ce501, 0x9c906010ba506010b2506010aa50601, 0x9a507010bd106010b5106010ac90601, 0xa4907010ba507010b2507010aa50701, 0x9ca29010bd107010b5107010ac90701, 0xb5229010b4e29010aca29010a4a2901, 0x6a88311062883110bd629010bd22901, 0x6ac8311062c83110828831107288311, 0x83483110734831107308311072c8311, 0x828a3110728a31106a8a3110628a311, 0x730a311072ca31106aca311062ca311, 0x9b14311073143110834a3110734a311, 0x9b9431109b54311073543110bb14311, 0xb3163110731631109c143110ab94311, 0xbb9631109b963110bb5631107356311, 0xab9a3110bb983110b3983110ab98311, 0x628c4110b41a3110ac1a3110b39a311, 0x6acc411062cc4110728c41106a8c411, 0x734c4110bb0c4110730c411072cc411, 0xb3144110ab1441109b144110834c411, 0xbb944110b39441109b9441107354411, 0x9b56411073564110731641109c14411, 0xb3984110ab984110bb964110b396411, 0xb39a4110bbd84110b3d84110bb98411, 0x7354511073145110bc1a4110bb9a411, 0xbb545110b35451109b5451108354511, 0x73165110bb945110b39451109b94511, 0xb3965110bb565110735651109b16511, 0xb39a5110bb985110b3985110ab98511, 0x73146110bc1a5110b41a5110bb9a511, 0x9b94611083546110735461109b14611, 0x7356611073166110b3946110ab94611, 0xab9661109b966110bb5661109b56611, 0xab9a6110bb986110b3986110ab98611, 0xbc1a6110b41a6110bb9a6110b39a611, 0xa31441909b144190931441907314419, 0x9b54419093544190835441907354419, 0x731641909c14419094144190ab54419, 0xab1641909b164190931641907b16419, 0x628e5190a41e4190935641907356419, 0x62ce5190828e5190728e51906a8e519, 0x730e51907ace519072ce51906ace519, 0x73145190834e5190734e51907b0e519, 0xbb145190ab1451909b1451909314519, 0x9b54519093545190835451907354519, 0x73165190bc14519093945190bb54519, 0x73565190bb1651909b1651909316519, 0x93965190bb565190b35651909356519, 0x735471909b14719073147190bc1e519, 0x94147190b3547190935471908354719, 0xa356719073567190bb1671907316719, 0xab987190a3987190b39671909396719, 0xbc1a7190b39a7190939a7190b398719, 0x729062106a90621062906210a49c719, 0x72d062106ad0621062d062108290621, 0xa390621083506210735062107310621, 0xa31462109b1462107314621083d0621, 0xa35462109b546210835462107354621, 0x73166210a4146210a39462109b94621, 0x9b56621073566210a31662107b16621, 0xab986210a3986210a3966210a356621, 0x9b14821073148210b39a6210ab9a621, 0x935482108354821073548210a314821, 0xab948210a39482109b948210a354821, 0x9c948210b414821094148210b394821, 0xa3968210735682109b1682107316821, 0xa3988210bd568210b3968210ab96821, 0x939a8210bb988210b3988210ab98821, 0xbb9a8210b39a8210ab9a8210a39a821, 0xbd1c8210b51c8210bc1a8210a41a821, 0x82927290729272906a9272906292729, 0x7312729072d272906ad2729062d2729, 0xa314729073147290735272907b12729, 0xb3547290a3547290835472907354729, 0xb396729073567290a31672907316729, 0x9b14929073149290bc1a7290b39a729, 0x73549290bb149290b3149290ab14929, 0x9b949290bb549290b35492908354929, 0x73169290bc149290bb949290ab94929, 0x9b96929073569290ab1692909b16929, 0xbb989290b3989290ab989290ab96929, 0xbb9a9290b39a9290ab9a9290abd8929, 0x729283106a92831062928310b41a929, 0x72d283106ad2831062d283108292831, 0x73148310735283107b1283107312831, 0x8354831073548310bb1483109314831, 0xab9483109b948310939483109354831, 0xbb1683109316831073168310b394831, 0xb39883109b968310935683107356831, 0x73149310bc1a8310ac1a8310bb98831, 0x73549310bb149310b31493109b14931, 0x9b949310ab5493109b5493108354931, 0x9c149310bb949310b3949310ab94931, 0x7356931073169310bc149310ac14931, 0xabd69310b3969310b3569310ab56931, 0xab9a9310bb989310b3989310ab98931, 0x6a92839062928390bb9a9310b39a931, 0x6ad2839062d28390829283907292839, 0x735283907b12839073128390b2d2839, 0x931483907314839083d283908352839, 0x73548390b3148390a31483909b14839, 0xb3548390a35483909b5483908354839, 0x73168390a4948390ac1483909414839, 0xa31683909b168390931683907b16839, 0xbb568390a35683909b5683907356839, 0xbc1a8390b41a8390ab9a8390ab96839, 0x735493909b14939073149390bd20839, 0xac1493909c1493909b949390b354939, 0xbb989390bbd69390b3569390bc14939, 0x73149410bb9a9390b39a9390ab9a939, 0xbb9494109b949410b35494109b14941, 0x73569410ab16941073169410bc14941, 0xab989410bb969410ab969410b356941, 0x421020bb9a9410ab9a9410bb98941, 0x621020005a102000521020004a102, 0x5c102000541020004c1020006a102, 0x421820006d1020006510200064902, 0x621820005a182000521820004a182, 0x531820004b182000431820006a182, 0x4c1820006b182000631820005b182, 0x65182000649820005c18200054182, 0x542020004c2020006d9820006d182, 0x6d2020006520200064a020005c202, 0x5c302000543020004c3020006da02, 0x4210a0006db020006530200064b02, 0x6a10a0006210a0005a10a0005210a, 0x6290a0005a90a0004a90a0004290a, 0x5c10a0005410a0004c10a0006a90a, 0x4218a0006d10a0006510a0006490a, 0x6a18a0006218a0005a18a0005218a, 0x6518a0005c18a0005418a0004c18a, 0x5c20a0005420a0004c20a0006d18a, 0x6da0a0006d20a0006520a00064a0a, 0x652120005c2120006528a0004c28a, 0x6529200064a920006da120006d212, 0x6da1a0006d21a0006521a0006da92, 0x4c3a20006db1a0006d31a0006531a, 0x653a200064ba20005c3a2000543a2, 0x5bb2a0004bb2a0006dba20006d3a2, 0x64b2a0005c32a0006bb2a00063b2a, 0x5c3aa000543aa0004c3aa0006db2a, 0x6dbaa0006d3aa000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x40006dbb20006d3b2000653b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0xde4000000f4000000e4000000cc, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0xf1c00000f0400000ef400000e94, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xffc00000fec00000fdc00000fd4, 0x1054000010440000102c00001014, 0x10740000106c000010640000105c, 0x10ac00001094000010840000107c, 0x113c000011240000110c000010b4, 0x11740000116c0000116400001154, 0x121c000011940000118c00001184, 0x1274000012640000124c00001234, 0x129c0000128c000012840000127c, 0x12ec000012e4000012c4000012b4, 0x134c000013440000133c00001334, 0x136c000013640000135c00001354, 0x144c000014440000143c00001434, 0x146c000014640000145c00001454, 0x154400001494000014840000147c, 0x158c0000157c0000156c0000154c, 0x23d0000031d000000ee0000015d, 0x4a50000046d00000446000003fe, 0x435000004dd]
private def sub_c_0_0 : List Nat := [0xb0400289577af66cec0800aef5d6be512af06d05596b6f160000577aeb5fa895783642a4b4b72afe002bc5122dc5b800575a242b689800a255dcdb9b70015e288d13a24002bad10a2344a88800aeb44288d110015d688510, 0xa254468a2a5000b9151872548002bb2a3548a94542a30015e5722e55cc95972000b0b61ac3b7ab10002bc512afa5b2c3800aeb44abe8acb0c00289577afa6d6c2800b0360ac1b76b08002bc512af65aac1800aeb44abd8aa, 0x27d454005795501d28aae80e800151ae4af35d92a8725d2a9c3a5150015d951aa755029d54000aeca9a8a0005c83828880054b465730005cb5dd52d1854a00172d7754b45d5280054b5de8b2e50015e2892a5a2aa9400578, 0xa714e69c000afd5ee9c538001462c4d16b1562ec60005d095ac5800af2b91742e94aaba0005795d5628002e61c3624002a31c2384002e40e64fc70a9a1c2001522e6a2345e8c000a28a643a515a2d45c005795cf458002e4, 0xaa943400504afb5faa9d04001412be57baa541000504af95eea8d040015fabed50a08002bd4ab956002bd4a5a0600281504a06a5281000a1543a86a95a140029c53ca720029c57daf94ee9c000a715f6be53aa70002bf57b, 0xa934f80053eaf95faa453e0014fabed7ba8f4f80057eaf951a9f000a714fa9d800a7340a855039574e94b28ca1f42e7e2959fa9ed49cb3a0e9712fcad4ff3b941a889729fc0057a9672cc0050da1d4e80057a96143800504, 0xa1551ea4549a98a5a86509aa2a552ecfeaa20029cd02aa1431392954c53fa66293aa2002bd4beaa000287d0b4e698e6454c00127654a6ba9200286ca4a9000282498989552aad47001312abcc40014faa65460014fabed7b, 0x5072a2845079dc97ec7a94505642504fb95a9d6c8800af527ac8000b1d5252dcc89b09aec78009af31d3558e00141a82a944fb4214227c9df63400504aad54c00539a049fe7dd0ca12a567f2934fd41a77a7daa40029cd02, 0xa12a55314fe508a4ea3ccc4e553000539a054294b50fa16a5531a769fb33549d940015ea4cd9300142a9cd519f6a594750fb2400143508a0ea52a8800a7351aa750aaa35494b54caaf53ea9d91a980013fd39a056353da93, 0x4c89900050aaa4a5a85d0fa994e69dd41a8550ea228bb23516c84fe4ed3a6a18004ff42a9ca744d93ee864ef4fca567f4fe0015329cd3ba8350a8150ca135494ad929fd651425520015ea5bd940014e68154cb2564eca50c, 0x992a45424baa889727325ea114f2a5d4d9cc0024dcc64b55100057a94b2664dca74db50c00508a0ea527f000a7342a9dd41a9940aa155252d43e85cfc52b3f549d0752950ea3cdfb289cd325929d33f932000a154e67dcca, 0x94b266644d84dd5140057a94b2664eca94dd39c0057aacb59a52c999cc9e936ca79ac966b456a99f5ae73000af5412b2d71acd55252c999373192cd68ad55ca7356bae69b2ba4e60015ea9c53eacb59a4dcc64b35a2a7ce7, 0x4c93ee82d0650b65400539a053ee7d8005273fa83d08a149927da875196567d800a875492fd94b24a0eca800af52eac9000a8739a73d45a99548005654b150a9e502a80976a6000a0f4212f5400014e29e53da814f00057a, 0xb3e00288577afc44ecf000a215fabd944b3a002bad7eaf639ace000aeab96bf0bcb36002cc5996f566800510aef5f48b599001442bc57d20966000504aa955a58d579413692cd5600164a63a5bb2e00282d064fb65800539, 0xb3f601bd38cb47699f9da7001682d25832f9695d55a6001442bc57b205694005785cb5ecbe17c0015e172d7c2fb69000577af95f4fa5a300167acfda0b42fced1000a215debe115b4200288578af840ed0000a215e2bf101, 0xa729fe7dd96b2b64e82cfe4fd429325065293f147d02aa5651424f04db3194b5509faa5657d4551565d39556b2496e70cd7b53452d5088b56c5c425ac0015d954dab000aa0545aa000a8c4a5a90015e172d7d2fd6a00059e, 0x9e09b663588b09602ceda2b4f6a1d597c6ed6b18c5aeb576bc240265bb6c0002a85d01d6d7800a733ee7ed95a1499282d065293f147d5252d542ca28a4ff3f93f29595f64a81284a8a96e70dad109452d700054629ed6800, 0x6f4e32d2db3b696a43a514b600028b2a4a280c0292dcb680018c315b641e2d5db300139ea287ab6400288578afb44abf2e5aea410bf16c1522f1d3db100166a85264a733ee82d065293f147a7fb2b64e7f27ea0554aca284, 0xb6e002baae5af62f45e8005cb5fabda09b6c002cfd9e6e56d40059aa729fe7dd96b2b64e82cfe4fd429325065293f147d02aa5651424f04db3194b5509faa5657d4551565d39556b2496e6bd43b11612bfd9bb396c2d8ba7, 0x9faa5657d4551565d39556b2496e6bd84b736a68a074b5545add58ab76eae0fda5b784a9bb29819d6f400510aef5ec8a5bc0016a2da37ab7600172255b7400151ae40d96e4005b617a5f1d3db7b50e32dc000aeab96be8bf, 0x6e5702e0dabb756bec55c20014583a5140860856f5c10016fc220225bf700002e45461cedf800af0b96bf17bb7c002cd57fb116c2dadb8a729fe7dd96b2b64e82cfe4fd429325065293f147d02aa5651424f04db3194b550, 0xa0554aca2849e09b663543b11612c057fb356c2dadbdb67696de5c274f70dd35a0b42fe6d80005cb5f2bea11b86002c45b0b6b5fecd5bd62b6569ccfb9fb42932505a0ca527e28faa4a5aa85945156493fcfe4fca5657dbe, 0x32e65c002e427171c0057fb8b676dad9c6db6f5b45a0b42de2e3000b896dedeba7b376f9aeb7cb4171400361b396c5b6b8cb4b710005a0b42de2e1000aeb5f2be8ecb7a00285264a733ee82d065293f147a7fb2b64e7f27e, 0x6bcdc9be5c7b4865df7bfb24f68e365c85eec542b82f8dd720002a305e0bc002a30ae15c00595a733ee7ed0a4c9416832949f8a3ea9296aa1651455924ff3f93f29595f702e0dabb756bec55c8000b90939270015e2be57d, 0xb3b6d5d5dac631670be5ae6ed6aed7826090b76d6000b19622e35b0b7b70adbd394ff3eecb595b274167f27ea14992832949f8a3e81552b28a127826d98ca5aa84fd52b2bea2a8ab2e9caab584aff6e1d3babb376fad2dbc, 0xb576b6d75145de24577800b556be8a58a5481fa8b31446213c16c598b2002bbd7eaf67bee4800b33662cfd9e7eb720005b0b7b70adbd0a4c94e67dd05a0ca527e28f4ff656c9cfe4fd40aa95945093c136cc6b11612c05c8, 0x5c84c899000af15fabd98f8b2002d65c8b33662d85bdb85429325399f7416832949f8a3e814feb2b54aca2844ff64d3f4f04db3aa7ea96aa0a294acafb255152dce1b2f50ec2580afefd6e4bfb2f9696d33aa6f8de2ce459, 0xb60002baae5af82fad6000b19602bfd39a149fd324fbb2b40a82d06b2d3f6c9cfe5289fa7e28f52d54aa859452aa11454afa8b3c2cba6d4e531aab5b0b7b70ad6598b3372177dbe8b2e9ad2388b38d79ae932b8efc977800, 0xb98e9adb59bb7cea9be149b7b736cd362b98002bad7c1db73400510af6524a48005df70ed65b0710de2ce5a33eadf2df5cb8cafeee4dcc001662d4587b956facfba7b96002bc512afc5a6e5000aef5f0fa9f5000b96be212, 0xba4002bed75af95fabc5101da3b1c1101b9f742e8800aeb5f6be5101da3b0a714f6c574000575af944abf2e5af02f8559692f6e9ae7800aeb5fa892e5af95e2880bc1525acbe90374d73800578af8660cc0005df612c057f, 0xa5400295577a214be95000a5544abc52ea5400295512af14b695000a555de8852ca5400172d75a554ae95000af35da9552a000a8c4d89b000a8d7206f0de002a3d4810f74c002a310e21c00575af63ac75800b7b745c659c, 0xb6ceaade1977f768e362ef6ec3aecc949b7d73ac42f762ac51775d30de15c4dbefa574b2dc82f10f01237535444d9a968005c888911000a1b2aa96000a554d295800546b9295532a5400295576af34c695000a555d572d30, 0xbae00152d1abac0029701e5c175400565a697500057a0034d0005af0840816ed32001702e0dabb756bec55310015969701e0834bd70530000aa00fd2f000aa020841000a8c0f01e000a8c2052e001632e65a4b01612bfba6, 0x52eb1863ddd000ba0a05dc0015d9518a75520e81fab8bb60015183aa6600295533a54002eb2bdbaf46e8a51c0e96a957516b576eaec5d95bf768002a30bd764002a3077760002e454aa8e8cd1aa361c95e85d5bd4701d2ae, 0xbb6b3d6f1b05a2acd591b1bbe00152d765c95e551aa8150ba9530725ce29d4d8e35345054f93fa32aad4f05d0c4b556eac83862dc1f03f5a2ac0d8110566b44002e81c57780052aa576aa8a2a40c54596f533bb74d563ddc, 0xb0d682d25e47550c09641f83c352f2d3a86000172234bca002bc512af85aef20005c84fef180054623af10000e9452d6dabb16b1eeeddc5ab782f08000e9452d6d8bb14a5d4fdde1c6a785bddfbc0001722a3aec29d54872, 0xb576bec55c7bc6fbd4d0d0bcc002c65abb5545152516b5f62ae75da6bd7853cde28601758dad63dac6c002a30ba17400589b754583a514b7f6aec5941bc0b54312dea66ab94b8e353c66ef1ddebbe31d6318bbaeb58f6db7, 0x400d15dea0016aa99514008a92e0de90015e8020040014b6e65a4b01612bfba6b6ceaade376b9c65edf381b6edc977998ba4d76c45c0a636aed7d32b1575020d2fbaac6ef1de653579c685e8001522a3c1e83f796f3800, 0xafc6caf78008c96dadf4717eb606c3c31bdc002baae51817b40016e36f44ee357f3bf7addb5ec001440aedeb001448ef9df0013d27c4f90013d67b2929f00027c4f99eaa467a800af35d951ae4af41c953a555d4ba432065, 0x16f6db96ea266dedad9cb3b7c1c43ab2f97c400583b05605bb3f9bdb44cfa5f00017bad45a33e8fecbe1f400168ef75c9bde7d2db17c84efeec3dee0015debe57d5cb5ee895783687d238a112fd0b9fd96a3e800289577, 0x19e3966ba98255381295f2000b911ddf10005b8dbd13b0971ac01dfbd77b2cedb5b3968af8da432eeaad3a0db6eebef60005cb5ed06a0d0005ba899b7bd96d6ce59bb3d67ef8bf3b4f68cfada88c91950cdf1000b950ca19, 0x484002c640480b71efa366bea0017224abe800298197b7ce06dbdb6b493e6f3decbe77cc0058ca8f52135279b7ce18cd5e9b576fed6d8ab1745af8dea8710eef929d19f76a6b9ed278a86f9800b576fec558ba2d6b493d17, 0xb190f202dc7be8d9afd000b18fbe2bdc7be2d7afc800b7f62ac5d16b5b6f0efdf69eb7dd48cf79af2a1495f8a8915d205f60016fec558ba2d6b46792b5337e0004f59cf3e9495f7001631210d795545cf05dabec00172242, 0xbf74bd66e009aea4700c9d814674ce8005c89370080048435d1c5fc5330e2fedffc00002dd2a4a2b629735af2877f94c5ff000ba2ff5fe000b90720e5556a649f5fe000ba09d5fd0014ea86cb19349b2fe0005500f2fd800, 0x85e0013cdbac037c642607000ba0a160600162e8b5af2877fd4c603c09814002e81c9810002a4b7562ad79435303954eaa0b5762e8aae6a28b416f9b00c1765592d458c2df012b1c06002885780298080058ab1745af5514, 0xa4149a90000a415dabcd25a40002905105cb49290000a415debad23a4000172d10a4148a90000a415debad21a40002bcd76a41480005abb7f62ac5d16b5ab82ec605532a84728cf1aea626be0652380563e0788649e179ed, 0xb7f62ac5d16b5b452de46c6ed612c057f85f7656badf07b7615b2cd55d48880177538a6087e06286b0d6529938a870c50cf7f8400000b8b5ea614e606362afcbb9770005dc5b2b52ee00290ab7a4400290527a4200151ae4, 0xb337cedfd8ab1745af55ada2968e360eb292e06fd19d200b0c20adcc000f66be055238054caa197939f03c388863945d85952527d5dbfc200001542e87f8ff0000750d63491fb0d7f8001540590b20015405f586002c65ab, 0xa255f2be9d2a4c002c1524a4a002f242fa47606c1b74a4800289577af86d291800aeb44abe0ab85e001542e80e0ff0002e81b8674005ccb49602c257f74d6d9d55bc6ed73adf372a5b4c2f4dabbf162177997331749aebfb, 0x2582000575a24b92bcaa8aeca8ebc51015b3d46e2b05ce954390e01bcba9532b79ee1d5288e55533e94c29c076508d8ad05beaed558601f62c96a2b13cc04d62e080015e172817c0e00174251c00002bad12afc2a6fd000, 0x58cac40a0140015d951ae49ea3703a24f54d3d01d0da56f82400575a255e5725765475e2880ad9ea371586080e895927aa65d53de7a07214e2c5270da552b5a7d2b70c4b447e83a5aa6c6efab359e7a14f0e352e50155ac4, 0x5529595803e5ba1896b061544a68f68e317775d4bab42800496505e0015d6895795515d952ae45475e2880ad9ea3715860857582573a550e4ba95329953a1d52893e5533da7d5195569355bcf7410b416fabb3601802f0fb, 0x5be8201dd1c55d820004fa9ec79504000aeb44abcd76550a8d7201415b3d46e0744ac93d532ea9ef3d0390a71b4aa41f2ce5ba1896b2de3c80eaebaae27ea6871a9b3621786d000550a8ebcd765c95e2882555ce1d153073, 0xaf35d954578a202b67a8dc02836973e084aa1c8702ea54c1d47283c552a614e2dc59a508a185f0c06c555aa15aeb2d590bb026ad40a000af2aa17257654aa8e7aae74aa1c9752a65321d52883c27caa56e519a341828dad7, 0xc0b5c9f519a3546d6f83b55d470f68be098dc18d0bc262ea1ab14849b39e5bce6c1400151ce60f939f04000a24b96be578a205acbe90375a5f400510af95de89115368c69d684c1b4001724f79e893456800aeb44951ae4, 0x26c002beae5af0faa2a17ec1600152aa8aed5e551d7a5c8a983a2e74aa2a1548605ae4fa8cd1aa36b7c1daaea387b70542475a10098cb786893705000546a9554579aed5f2bf2e5aeab92bd2a6932368be8745ce954542a9, 0x18eb31642a003e7249b60a000a8d52aa8aed5e6be512afcb96bad7daef442bd2e494b265530745ce954542a90c0b5c9f519a3546d6f83b55d470f697d1b4fa7051d2156dc05e3a884e520294e76393988b4b7c169349b359, 0x5475e5548735d45083592f47ecaf0700094727f0660d000a8cf68a74f275447b56c1800151aa5af55d97257955150d530745ce955750a85538225ba4d9748ac1e2dc0be1816b93ea3346a8dadf076aba8e1ed5b450d4c2b6, 0x5ce955751435304fa8cadf076ad863acc590b5e8d51b55d470f6e0896e9365d22bc14554111367d22a70737093e2ac3523b6ac4d8005765c95e5742a80e8b9d2aaea2862a154e0d4f42430754465700e639552aa002bb2e4, 0x152001542e4af21d173a555d450c54240262f759584c2aa002bbd7e5d0aa28957c5cb5d57217d3642a4e4be96e1838558be93f0d11d8a9000a96bcd76af55f9742a8af944abaaa35c8a983a03c5b92646d17da862a154860, 0x78b709f5195521816f83b56c31c9b0a915200151aa5aed5e5542e4af55fabbd10932368bed4394a17c3a2e74aa2a1548605ae4fa8cd1aa36b7c1daaea387b56d2ea286a825ba4d9748ac54b16226fa4aacc7a8896936cd6, 0xa20b9089b701cc2f0a2519aa9596aa851246c71f491629d82d1a5576d44d8002e8aed5e572d7554c1d17381415a300548a9001442bc57e5cb448549692f6405d40a9000a8d52ae4af35d95455254c2a03a2e74aaba8a1a98, 0xb5e50d4c0e553a6c2f2523b3f0becf370b3966d1db2bbe318ca44a393a3ed5a9a9667822693080eec20002a80ee1dc001b0bc90bd34195717820002a35c81a995800550ba30723b000a9572d75afd5ee822a35d15debed7c, 0x5496eac55af286a6072a9db57455735d6a37802c5d1433aff2f2523b3f0becf370b377ea935d807aab95bab65b8b34d851c18e181642cc5af81c909d515230613dc326cc21f4e0824a32a9a308000ba091e08000a92dd58a, 0x590b316be07242754548c184f70edb936c14fa6f8c63291274f64afc1b796874a46dc25f0095b6b2c200043ec1625eccb1cc1a002bd43e87c002bd2e451d2f9459ec9311111c9ec0016eac55af286a63041251954d305000, 0x530a716e2cd28450c2f860362aad50ad7596ac85d81356a3800019d7f979291d9f85f679b859cb377eaced26b74a928ad8aa28b9aeb58bb5f800a1d1bb56a814c0e553b80eec03d610ab95bab65b8b34d851c18e2dc30175, 0x15e9722a39747b652c9914f5965ba4e3c8239364b4962250ed2816b5844002a3aca29e4fca23a82393cb5711c0027bcf45223f67d610000a894d0bbc1e00151ae4af35d9742a8af144173a550e4381752a60ea3941e2a9, 0xc1e4feeb9ed94b2640a4e7c25576a18fd974986a2a5b9af38709d5f96585309000ac29b70a000abd57eaf80054629c4a1da502d6b098005c8a8ebb57a54c29d548625921c96b612644f3821612000b909fdd729051f08e12, 0x96f552b2d669cd5547ecba38e1ed8b147abb312b8d72ad337aaf26928e002bd4a59335ad3656cadb5c80057aa092964cd54acd5c6b456aae55aeb9a6cae95c4002e8aecb9151d755cb5eb080c052e31d5307214eaa4312d6, 0x556b249d1486455cc00579a08ba2bd2e44acba9274b7aa9596b34e6aaa3f6624baae35cab4cdea849a4e7230a7957a8155d4b9502835054a6978f544c38e001745765c941151d7a54c29c392a90c4b5b0793fbae0530924e, 0xafd5e288331208458a713368b5ccd2b9b80a45080dcf6d15d000512afab96ba8ac17f06eb9800aeca95722a3af21c9738744acba8a0a971c4a7c9fd1914eaa45bad50c431eb98e2000aa2bcae4af495573a4f0e81c09f941, 0x3ef0f6561e231e002bbd7d5cb5eebf5787367be2a60b2fc63dc718f000b92bcaa8aeca8ebdd775cb5fabc57daf944053aa90e4b9d2b03f5ba1844a0339629b1225737367bc8a454c16db50890129cf244a000afb5f2bdd77, 0x4a81b0c78942aecc44a0005c8a8c361336621b00057a5515dabcae45461c9738744acba853a9a1c6a5ca02a907eb7430abf374a6d671b10bc37127cb749d2964c8704955d04a18f0d8912589f70015f6bbd123755ccc79b5, 0xb620cdc71f70015f6be57baef5fabc51022c539cd9ef22982db4101b9e63c00510af0aa2bb2e45475e6bd0725ce1d12b2ea14ea6871a97280aa41fadd0c2afcdd29b024b38d885e1b893e5b93849d2964c8703ef2aa5f4bf, 0x52e5015483f5ba1855f9ba1983985e29b024b38d885e1b893d30cb727093a52c990e13612d8941d3574fba442661b198cb2c28266afcdc6175804286c000a8d72d75af15debdd7ea203985e0a7ae663d98b6d204450a239b, 0x38b75e942ae56cb396e938a526c43085e596afd650dc316049822d3178398661c26986e83626e48b322b9a5b31edb579902228511cddb1066e3809000a215e172d75afd5eebb2e45475e6bd2a80e4b9c3a2565d429d4d0e3, 0x5bc0ea938a75532964c8709749840925b0fd35e70d5dc2757e596140d8002bb579547481722a85cb5d6bd578aef5eebf5100e4b9c3a2565d429c7129a1c6a5ca029b49e9865ba4e5452964caa90e0b596f1ed3942ec1d03f, 0x282a7e4c8fd16350c3e842acb2dd274fa11c3013d23d3ac251e73c420244c931037d223800510af95de891153680ad8d0940015d9722a3a40ba0392de07549c53aa90241f8090005515da902e4546ba2bd5459ce1c96b1ed, 0x226498be8e247c8d468cea4da40cda1d26e0f145e116c1623800576552d5e1a84e206001722a3a215f2bbd120e4fa6011153680b58d0e2000a8ebcd765c8b96baaa8af55fabbd7caf14425d0a854c1d57513fbae7b4392e7, 0x5d15eabc57ca255f972d75afb5de880dc0e0050700744ac93d532ea933294390a75520f96e8610c4b596f03aa4eab95c0bac1e4fca0dd7556a5d4f9ed2ea4e8718c753cb18c5adbc20300a39c79ce1b07ed4302423991101, 0x5c95eabed78a2150c390a75521896f03aa4eab96b2e74acba83a1ed2eb845512b40fa6449f941362ce555a9753e414880c716ec89e2ac924c410adc06220002bcae84acba83a29a1c6a6cd885e174002bcd76550a8e902e4, 0x9e93e948910000a8d745795c95e8392e74acba92791049d39a5b910000aa2bb520af4b9151d795d01c973a4fa872964ca354acba91f0a75521896f03aa4eab85d13fbae1c273cea0249b67811022000174579aeca8e902a8, 0x5acb781d52755c5d4f6ae74acba83a5544c28a4c86136730182017e914500005045515e8d8cb7aa9596b35559895c6b95699bc9a6af55d0fa6459c938000b96bf578a215e8bd90179c450002e45475e5740725ce93c884f7, 0xc16c708b16b0015d9722a35d15e5540725ce959750a75538465707d514a426015b000b9151ae8af35debc512af95eabf2e5aea5ac559b40e4b9d2b2ea28252010bce6e02f0a38005d15e6905045c95e951d7d5cb5e273872, 0xd81b000578a255f2902e4af2a8ebb57a550ba2bf2e5aeb5f6bbd1014eaa4392e74ac0f96e8625d44feeb874282a5c71a9e5bc0ea93ab818eb19271409ce5ac559d2368b256b1ed67251f0895b0fa07c32e136e12c85e099, 0x1b829d54a5607cb74312d65bc0ea93aae5d4b385d13fbae5d55a2ab274ae00a1d222030c3606c001482bb2a85475e5742e40e4b9d27a565d450453aa907cb74312de07549d5c07452e31c8a2ce3624feeb8703584e12716b, 0x46a8f52b2ea47c37053aa90c4b781d52755c2e8a093f0e8a5c63ac61c6a78c59b15564e96b5d73da1c00a0c33584509c33949c501ab9030d527e5007d220002902a8aecb9151d795d15eabed7ca241c973a4f94b2651a88e, 0x14eaa41f2ce5ba1896f03aa4eab85d14127eae03a29718eb1871a9e3162396b5d72eaad0f6a4f9321c00a23e0d8440a04fa206300360009d440c818005c95e9274e696e50000576a415e57457a5c8a8d540725ce93e52c99, 0x5c8a8e902e85cb5d55457aafd5de880725bc0ea938dc5ce9597513f5564e96b2aebae5d4a0a4f0e829d5487002950ca04e79f4048606112fa4503eb22226498710120015ea90576550b9151ae8af2b96ba8725ce959750dc, 0xc4b781d5275701d14b8c72285f49fac65935940094804251de7209178441f4b7044c2fa2bc1e3665000057caef441542a3aca4544a31a75b27c259100015d9722a35d15e5540725ce959750a75521f43f611206002bb579, 0xbaeaad4b97527431d5a2c958c6c4360121866b0be914270ce5274e7a8a40ca001f0ca389f4a6129051c8abce634eb45e0be096d7809000a415d9542e4546ba2bcd7aafd5f172d75af75de890725ce9597514114eaa41f2dd, 0xaa030861000675845160e962eee514b14a5ed68121c6a694f2bb2424496783a0015dabcd205c8aa174577a215eabf57c5cb5d55188e1b81c00a07214eb9d548744ac93c1f2ea59cb74312d65bc0ea93aae5702e89f941, 0xb3f0becf370b360ea7adedbf549a13dc38bf4583a58bbb9452c529753f6b6ef0e31b76ad4d29eb2778c892e6baeb3eefd3307eab96e9760c218863ad658c750c5adb3ad26a74608070fa49b23eb293a4360e2000b912706c, 0xb56a928a58b07ab70305155cd7615b0c759848472a9d55cb3564607bad46e8e2d73aaa805b9b056e376f2523b3f0becf370b377ea9303a9eb7b613dc326c2a7053e94777c6744e98c7804f61489492bef2e0d20600291de4, 0xb3f0becf370b377ea9303a9eb7b613dc38be38add2a4a2b62a8a2e6bad62ed7943a376ad50298c083946ee0353b7601eaae56cb7166d1c2eab0c300c75aeb20eae075b440c1ccea9d27601d0001c56eac55af286a6302603, 0x9784d8002e819232400599b364c90b60b9523309b000a414a08a000a2c1d28a5adb5762ec55265cd75d5599dbbd3d54bded28309d5129ab86754f68df7beb586405d0c4b756403f240ae481800a215f2be94e1c4002f2523, 0x3aafa4910cc8552a437a6b632e341193f000a8c11823000b9091122000b911e1380017fe8b074b1762a8a5adbc6a6871a971be386ccdabb377e88a2aea524316783f59cb745d06133ab2e7aded84e4da86d0e26782c660c9, 0x77e38881de353438d4da971bea8870dab21eb381f92059eb795cab62181746413fbda5027a94727e0017424f28e00172d751803127b94000148ef259f85f679b859c6e978c70d26b3b491df8e2b3166efd427b876ddef938, 0xbdb09ee1db78be5ac11b8d26582c660c99784fc00526b3b79291d9f85f679b859ca48efecc3195f4be41a087a1b290b58005460d01a0005500f81f0000757fe8b074b1762a8a5adbc948ecfc2fb3cdc2fd59ba4d676ce524, 0x77e38881936a664fd6f17c0c4eb16eded07d3d4ce9475745001d00027f48ef259f85f679b859c6e80eaffd16b176283a514b5b7eacdd26b3b491df8e220778d4d0df1c3666cc5aba66b3d6f10c0c4b756603e190ae8cecf5, 0xaef4488b1b576a5ec005e485f48ef7dfa6e05a4005125cb5fabc5102d25ec80ba82020028b074a297b67a99d28e0489b2de5745009f8005d18249b000bc90be93523b3f67aceb70bf566ece03abff4583a58ba296b6d5d24, 0x7dd694e38002664ca86d0e384002f242fa46dd2925a57586d0005755cb5f8c7ba8178404be9906e06400057eaeb5f288512afab96bc3a81785ec808ab1d8ec9b894e2d85f9d7190001442be577a24454da3b231e0028857d, 0x2025a5d417b320ed6db59bb93660da582862eb2dbda538471df74c89b04a093a6b9a936686b834dc43167a4e0de93800515a2c1d28a1f762c8f010a4e0015ea50a3c0014568b074a296b4b39504f3789969f7001608683ac, 0x3a80656d9d69353a2978384a89500057a644950005785ca0640c8000e9452d6d8bb15498da58286370ecc5231c637d4b941544756640d038f15c99de5a1b4392780007549a8a967a2c1d2c5d14b156b470a9a1c637d4b93f, 0xc040892b316144ff274b080015e9dca5600148c1d1012d2ea2db190b93498da58286370e363b52f6939735160e962e8a58ab5b75ed5a4f534a78a091252ea7d67dde1b74cc1fddbb26ab95bace5ba5d8090610c431d6b2c6, 0xa215d6bed12af0404bed19a3546d5483b55d4712ab167502f02019003e08af530b156ec8a73b51585b1b19db952e147d81f000a9689575afb5f2885193a42aceabb56bc538558005d0aa201ca3c1cc2c00169bc90bd5ab80, 0x540a63020e51bb80d4edd807aab95badc59aad8d851c586180638b72eab5d643dd3ab81d6d1d86102aea90a9b281bc1d000b7562ad7dab549452c583d5b81816bdd85ccad87d81f9d2ff0558005c95d952d7e5caa8d5457c, 0xb5e38288dab56f7616fabb18a2ac0024e5cc0eaf693f9ea2b6dd2a4bfe674a3d8aa2980ed7dabbb00f56e2b61820e80024e5cd75a8d83aa4c404b4ba8320ed6db59bb92388da58286370d2a5ba5497fec5514b176bca1dab, 0x538ac0d8aa12025a6f242fa4d48d58d373a927263d443a5679b859b19709df4dc325af78e90005c84b4968002025a6f242fa4cea1dab16b36104710ac6c09e8e9000af4df856000bda4fe7a8adb74a90ce9475256294ccfa, 0x3a43ed273a876ac587104493a9513cb2c3a40015188f4a800080969bc90be93523b3d675b859bb3909e925c3758efd8c8e2094f7a6427949c00152299a236eac558b1c0aded78e553181955dabbb0b7eecd2ba6caec642ca, 0x2600080969bc90be935236116792737006b66e2fc27b86938001012d349a91ba8320ed6db5c91c46d2c1431b871b1ef0354f2c5a4e8446100001d2a45336eac558b1c16bed5d1156f7615dadf190378559012d3499fe600, 0x74a914c8e55318194e5ab1bd446c5aa1a282ac80969bc90be930e0556add585d8362b416fabb59a182ec8c8176b5295d363a49387dab10274dd629d49393a0eb0acb3632e13b08b864b5ef1d20015ea00308001442bc013, 0x240af127000b1581ad7dabb16404b4de485e2ed6b860190b716a2c9594938878a21f6751d4316b36104563ba934758ea00020379217d23b3d675b859ca48eb18c97c08edd262bc2048759c51d4000aa0238470016eac55af, 0xb3d675b859ca48eb1dfb192f838823b7498af08121d601edad910002d379217d26a4766db859e76ac5871041775268079d6616c880057a6bec2c00575a2403c07800b7562ad7aa45323954c606b5762e8a2ca586b716483d, 0x85f49a9183d5beaf0301205a8c895f80f65b6dacdb70b93678da3b5b0438a18b0bb86759ee1d6000afc80969bc90be9352375109ecf59db86dc2ce524758efd8c97c1c4dd1ee0243acdad968002025a6f242fa4d48d913a8, 0xa4d48ceb2dc59ab0c3010f57eb5d6facb3db761572b616cb0486b0bb37671d4524b3aefd8cbac1c45f1ba0287169513cb2c3ac000b4de485f49a91b70b3ced58b0e2044e012a279658c2c0058ab5ea63035abb16404b4de4, 0x2d379217d26a46ea213d9eb3b70db845fb380d6922dc59aefdd62c30c043d5fad75be7b6ec11456c2d960d2941d7c5f49221932e107000b33272638cb41d82e6a13241c002c55af5318194e5abb16a854cd142025a6f242f, 0x33a751271d60de83adb59b6e1726cf1b42f6ed6c1598862eb2e1da58d80d56e2cd58618087abf5aeb7cf6dd856c2d960b0b7dc4ca86ca43a4000938cd9bec2c002e819a334005bab156bc72a98c0ca72d5d11b16a928a101, 0xa0d4154a27d9973b93d26a9d075800592a0764c37bfcb29436b2d66ae35cab4cdea849a69e5024b941a82a944fb32e7727a4d53a0ea000b7562ad783a548a6472a98c0ca72d58dea2362d50d14156404b4de485f49a919d2, 0x4c35cab4ce7a854f28125c50941a82d08528b04005e485f48ed2dbc6e89f4002a4532404b4d25bc90be93523758efedb0e2751679b80cb7d2caef8b2c41c002c9503b2765286d65acd54ab8d72c015a66f5424d34f28125c]
private def sub_c_0_1 : List Nat := [0xbe2fb46792ab1d38655383abc9c985b226a0cf04b1a5962e087bd399fb40aa0293582002ba8f71ee0015409612c002dd58ab5f6ad525140ce1984200864400151ae40cc198002a85d019c33800af557585800a1b596b3571, 0xa4b79293523b74a92c55145336bc6f0e553074ac9d0315b648ea1d641d696de27d17b0c6dbac1656221f6b5019e4a9914e13a4000b4d26b3aed4715984fb672de5a5b24b0681dbab156bd522991caa6288d14a4b79291b2c, 0xb390c5d65b7b51696de59d2f6ed50725049f75e9a9c2a6c71e9bcc89b09ae86b8341c00281874a296b6c5d8a2824cd4d3ee1be342a2a0e0014583a514b5b6aec5adea660fe90add570185655dc52eb24639d60000e855901, 0x5ab780a0ddc544a69070df4faeb1dfdb62f9662cc8e275109c81b74b3d70edbd35384dc22f96b0474db058cc93b2a4eaa6ba6ee341d0003a54583a514b5b62ec503a3ac176955ab0c4b56f01415354ac559012d3496930bd, 0x8d893c005e4a476fa2cc5f7f372507000a4b792935238636d8be4273a5728f7800af75fabbbf37f27bce9000a215dc8b905001442bc10520600292de485f49a9183a156404b49d2a2c1d2c5d14b156b6d59d60ba18a9552b, 0xb931919c8007e674ae4d832f90bae1c318e36159c80065b6da1245fbdecb40042e8d9605968009eab06e3cf49eca496080007493e7aac1b8f3d27b2920740017319dbfaaad60800bc948ef690320a7bee1a0e7e674ae497c, 0x5b8ad8608ab0014568b074b17628b3d14b5aa6871a9b1be3867acfa33a51c092b09ee4d8d8acf5744307eab32ce00160ded206414fa339000ce6d1deeb876a0fa5c97eb72adf4243e800196dc3b48ce6e55be8b309dfcd85, 0x8e36f2c0bac6fc002ca565ae2962a64de6169a6af36b0015e17281a034002d0b5f634d80002a3052d7c0001211d4514c874a2b459ab8006564b58d13f0017b49f8ab9eb6e9520adbfe59cced8aa2851f01ae6b5f6aeec03d, 0x141151d77afb44abc57c5cb5502042442309cda96c3b719257ca9400a3a32bf642462284840000e2996dc3b58df9c50006fd666c2bae6fc000beb7eb6c2f4be4646e9725bf000b47685d6dc36fd6da3259ebde63dc5000, 0x7b2eb1c01d01a734da09cd0d533c5e0004012be54a12716002bd28e97ca2d39c98424002bcaa8aecb92bd2a6150aa43a2e74012c25226e49b27b062000015e554576546b90f6aa6150aa43a2e74d6255409db930d6526a00, 0x36050d4c0c7590b340b8a918207ca21132025f42fd1aa37470f6ada5402def504071700e4ee0e1f6ad4d89a93d92bc5e42442309cedcaa49502e469880800017223949526125000af75f972d755c8a8c8097d530a81048bc, 0x6dc144a7000af8b96bed77a24b921242d42293613c989486d51a454178002bbd78546a9572579aed442bf57b5d0aa2bed7c5ca0503801254c2a03a2e711ca649f5191b8aad2aaa9078b70302d75beba92893a076ad94eaae, 0xf805080ac83daa803a2e7c1c2f104bd97582a8b51d029d34d004d89ba3ec5fbd72084589a3ea154002bad7d5cb5e05f97e71e2fc002a5af144abdae4a215f6be575546eb0b50aa2fb4643d1cd99e1a98d2f929c3b193bd7, 0x36715f07131944100002a354b5e5722a8aecba2bd014182404beaa60be1d173a55150aa4302d7a3346a8dadf076aba8e1ed5b4a6063aa016e2a9f4c391b417c005795475d95457e5cb5d6bdd12af15f6bbd105d0a98542a9, 0x5cb5eebbd125d0aa00a070024a98540745ce2394c93ea3237155a555520f16e0605aeb7d752512740ed5b29d55c6c0a1a9818eb21668171523040f944226404beacc0801f0a405f0ca004880ca6e02fa123ad412f65d6224, 0xa8f2792684c2ab0d02f800aed5e5722a3afcb96be510aef5ee895785d15e9a4144226404beaa60e8b9d2aaea69c936a386a097091d6a0922af65d63e93665a891bedaca005120010015e152ae4af35da882a3af55f2bad7e, 0x1523040f9012fab328d51ba387b4203480025209285f15423c3540300200282554aab55ea14c9a789728350550a2a8002a55515dabcaa3af4b908097d54c1d173a55150aa4302d727d4668d51b5be0ed5751c3dae2e0186a, 0x1c405dd731c03e14a86d0e0780015185103e002fd5efb0b61db88170015e172aa5af35d9542e85c8a8c0a070024a98540745ce2394c93ea3237155a555520f16e0605aeb7d752512740ed5b29d55c6c0a1a9818eb2166817, 0xbb9452f05ad024b56d59360c4b78258005cd3d4ceaab7f80e99c8ab714404be94752545a7d4f6b74a92c5514b5f8194c0e553380d0120556eb715b00118f7befd2c8078dc2d0bad6341002580054612c200002036b2debad, 0x5ca6185f800a215f8a28be00140854a833f541a82bf135c2f0002e44902a4002e445223c00510af853c380006e167af7bb262c5481037f0d4002fd59b0a217c0057a8561440053901a034004f533ab995584b15b4583a58b, 0x1782f86d0bf22089c6cb6f51e44d441164f3789a186a0013327625b4e95408aa8a22c002bd4c122a00276d019fe9cc898005d09248800017efc60a9fb17e0006e0bf8442fc00578a245cc6e0001527ea2dbf117e36800578, 0x9659dfe03a6722adc51012fa1d2c594726d452c559315b3de7a2cf5bcaead68e1bc61b3085ab56ea6b07cfa9cf516ef8625a238c642d55ba6c54bacc566438d3acb588068f73600be1aad63ad25a54ae6870ba1679f488f, 0x2025f4c85fa6e174089800b7562880d9d24836870bbfb0c05c88000a255fabd9c61c2002dd58ab5f6ada6c2cbd41106d0002025f5d6dac17edc1f4dfab36eca161241b2002cf5ef7642fc005785ca06c0d8009ea6755800d, 0xb74a9056d8aa28a6550a92b5f44472cfab56add4c29cbb0d83031b15a0b7d5d8601763207dad4594b255881b21ab14f70d922cfa58459ebde549d43166aa1112a43b0d4000715bab156bed59102277bdd43160897a88b000, 0x1fa2f2a1d391ee1a891be9198899b8373b596f498bad72afb471585b79605df84b0015e2bd993262002cf5ef040c5891800aee7f0350009ea12cb386a0242394c84b0000e99ccf57f812c9f80d2ce674559012faac035516, 0x75cc70298550640bc9b4b127d2c8a20003dca928b074b5b6ac3f1c92744f80057a6984e800504af5552524aa9752b945136000aa02985300161ed43ae1780006fce7a8adacd883a672d809f84b156e288097d2187dd59d97, 0x96b102fbe917e48ca940109600152516b174cd6f5adb561896a9ee0be176955e05bb64ec517d11e898a25c917e48df695261760cbe561abf0cc2f80054945ac5d335bd6b6d58625bab548097d6e16b2debad1c42f1b8d85, 0xb14404bed93b2550d15be9b3d7bc5fba862c5482254487731d3c85f0000e99cbfc33ad5e913605604fc559012faa92d6d33a2d6ad67ade57562ca38625a2176c55935aab74d8d2abc77814d60f21c37c642cb9cf5156601a, 0x58a7b86c8da1c4458a95fa2202f190d0a158a32decab6e20c06c800a281d28b5bab156aad5924456f4591844bd451000516b757616f9012fb67af78bf750c580f0410897aa1d8036109e4a94c7a884380057a00600c005ba, 0x5ece0c179100017eacdc2429c001d63190945140017d75aef2d6581b0560dba116000404be990bf4dc2d65bd75a05c711136382f2853715180c2558da00126c8097d7d21d28b5bab1581ad55ab0c0b516e5ea97a3ed5890d, 0x59406c2f90e7d25106c8dab3a4888b0e222019422534196dc2d65bd84805c70bbf096001742a80ca1940036027e404bebe9245674d8dbab1581aec2df5a0388880bc2f0b14099515623ee64145b0360ac1b74b596f4a7371, 0xc0d4594c0e553380eec03d56eb715b00118f7befd2c8078dc2d0bad6341002f80033aff01d339156404be93f6aeac2913600974528b874b5545ad5dbaa2b4446f5d8b14a85682df577800728601763214c29c5b8b27031b1, 0x706438001012faeb48b5acb4b6f1b8374b383680059ebdeea18b3ba0823640051da3c17c0019d096b995585fb576aad7d1454804a8b522bb94cef02de5aa18825800096b98ceaab7f80e99c8ab2025f6dfdadb15452c5daf, 0xb0e554713bcb0360dba967000f91f01db2aa001b00d91b43888b14f29e0005e5fab38538c85c3b3aeb9ebbe4b0b618be1db6eadbac082363253c000da1c42f08097d6e16f48711022c000808da6e238ac282f6384400050d, 0x2a48f0aa0002e76aa8a2a4a2d4cd6f05da556bc312d5bc1772c51012faeb45f8da7876b2d1b5f5ea1943e841c172e653c9ba1a5e137cef2fc001722432f00015407d0fa002b2cb82e6002fd59bb38539d45c3b3b09ec2d86, 0x2fb75955dd7590b1e8d9ed24043d5c8c80beacc5cac429e1bc1b9672e65fad08e21785503e986311290d9d9ebdeed6c31553b6bd829cef29e001b85bd6e2bd8179b3001436a654931000271ce44b2618004b99372f530954, 0xfa3885e5a1b5f6aa8a2a4a66b78312ddb14e288097d367726f7923750ed4bd837b6d618c32f6b7221ce3af56eb6b2c1c2e2a8002d55afb15451525161c6a6c6fd335bc176950625ab780a0ddc5bb47c2583a6722adc5101, 0xa28a928b0e3a66b782ed2a0c4b56f0141bb8b75c51012fb6847112d1785565ca0406eae4643e82cf67af7ba862c104aa8007d2330329b32ce000710bcb43526d7d8a2025f43e954b3c6cdf48cc2aa000aa5fab36ea0aa000, 0xb076ddf6af630cf626a85336a0017422330c0005f8da2fc002d7daaa28a9299ade0c4b75c51012fa5ccaabad17e36ae1dacb46d7db00379721f57adfab37671d9427b3b61ac3bbcb0360dba955001292a4d942e76bec55aa, 0x7dac90c32269c6624001012fafa4bf0e27146d4e3424b58dc0665499547f4c49890005f8710bc2025f6125c3b58eb9b8585199195fb49db6062539d0aa1943d4b189000385dfd8602e71800065178404bedb6b36eb1ebd81, 0x2025f5f498994d26a5e0cc6e045ade90ca6edc4881edb0b2aa873ae638a082a889964f19451a795cccc3f189000aa044889000d808097d7d36aed551454945ad7d8aa66b782ed2a0c4b56f014153577167865313696de59d, 0x2aa1bdb017e1c42f0c4dc9b3d7bc91ba876ac58bddb6b37706c3534082ec1f40c8574ae45c9206ca779f0dc385d60ac1b752aa001b017e1c42f09fdabb5545152516b5f62a99ade0bb4a8312d5bc05054d155a574d9512cf, 0xb5f6aa8a2a4a66b78312dd5aae2acf5ef17e078aa3a81c4c5acdbb506f61a53c9b5d96a443cb33ba9b4c49540015e9a49890016aed551454945ad7d8aa66b782ed2a0c4b56f0141544a68a78df1c77716e83e0962ac1d339, 0x5049bd2c5a1787316701ee3bc1dce82696a27b0001012fa5f8b392d2ce0008097d178776fd59c29c642e1d9d75cf5ec2d862f8fa9bade5b02fa5de5a13ba000d9da36bedc57adbd3ba002cc599384fa8c4800a1b52530d65, 0x2a8002d5daaa28a928b5afb1412c1d339156e288097da66b782e862a54b556ede0bb85055129a1be53caad0dacb524479543122f0ee967b46d81f506f06e7b0a7800aca1f64dca7b5f62a86d4911f6a8bc5b9bcb3be6c3e9, 0x2ce002d5daaa28a928b5afb141b1280df2e76514d29ea1b59ab8de32826c2b95d752ea7ef02cfad25d96addb07f37aa106118eb3934d5e2a94f16330ba055000c955526b6e8350539c978f544c2aa001722532aa00174230, 0xb47614bf3e975c4e096dc39d2aaca70d26e02f0002e81a434800261a1b6aa8a2a4a2d6bec51789df360f525896750a9e5024ba9ee84507a0aa50f60005d0910f5000b55451525afbae7b56b05d0c4b75641203ba002cc0bc, 0xb5f628a0aa23bafa8c49eca1c7a922cef3d8001f55abb554501faa4a2d6bec5178b733bd989ea1aa1bc1c503956dc4b980b4967f874a8d9007b0002e81aa354005afb1440686d4911e7b05e598b32fa85e0002025f45e3ea, 0xb5545152516b5f62871a9728253e90aae228ad9511dda521756f03f59c2eaed83a6722ac25ddc178e28809ec3ee33064cbc3d80002583a6722ac8097d6e361adbdbd75c389d6840634bd4378652e67dc005abb5545152516, 0x7d062d69ddb174ec05c9d62182f08097d3d968eccd852fceb896dc3b6efa4a71fb0cabd80f8540660c65550e9492ca770099ab7d1452454b261a0ccdb892652c0bed178002c2d9994d2e01886f6387ec002a80620c4005ab, 0x24c917059940014858e3ae03f70edbd0d72c538f6000b55452c2b1c75c07c2a03306370c04c354dc650005abb554515214fa42452d7d8aa2c38d4bab6282a88eed290bab596f1c55360fd671b155c2ac2583a6737716e861, 0x962f14d29ebc6504d85d752f781679761b6b56ed83fb2740e73d456d631d6706f58c064ca0e275ac68200bc0016bed551454945a90d8a2837816a8615b778eeda9718eb1aef2b753e59c809943d96180b9dc6e264277d9b, 0xa527f02eade3f8002a4549b3d7bddad86b55451525af07eb396e8610c4b58d8acb38a62d69d2f5d8c5ad483895135cf61fc0009852dca4991361359ec00139ea2b6b328000a7d2155d6aed551454945ad7d8a074ce455967, 0x5445054bdde1b6adf08d2f1b6002d55145496be9492d0bb4b96f1d607e540862dd80410832d342a00001d33909653e90aae2aa2f2f78abb3cea2cd8bf1c4452d5daaa28a928b5afb14e28b99941b6a5d4dab6bb8505511dd, 0x10e5540050d6c654000582b06dd46d8000960e99c8ab2025f6d5daab5f4515251629f4848a2ae2aa2f2cf5ef17eea0fe06f62d704a85d71b6b582e8625aab75645e007c482912b6bbc2f000521b576aa8a2a4a2d6bec51ed, 0x5b81816b9db70a3ec5c256170002a4d86b7f62ac5d16b5f6b68a1fc5a00f56e2b60c0b5cf69db54301dc2943bca3ed4c403b2631ca9acc2a6001575bfb1562e8b5afb5b450d817653ab5c72860530ae16e1203f8001762f5, 0x76b6186dbac85d696d63751714a496d17a2b765f68de542b5c678bb98e939098b800167af78e276b61acdaaeb7f62ac5d16b5b452eb51ba38540aadc0bd5524a9aaa1705d96b860bb2b185c000b0d6fec558bb5b4516803d, 0x5906281e2da0de724b983c0000e99c8ab2cf7e880b71b323840bbbfb79694beda36e05f85e5ada2812e9492d078fa5f686f24e5ce6f9862a60008a0bcb7f62ac5d16b5a0e99c8ab2ce404bedc9b3d7bc5fba82f663c715b6, 0x590628fbada7d47249a4a62a6001741342680001d3391562e0c85fa1c22f2d6d14b7f62ac5adf07ab7161ab65aeab88a516b5e59c259012fadc40bda3b32eb9b85c385d6d8a9dd6a37470f6aa1286a814c0e51ba31d4ebd0, 0x862ebadb5991c4f1ca9d293ee101f531a2641be86ca40780005583a6720f2c35b775d6645c1901c30c6db5fa1796b68a5bfb1562d6f83d5b8b0d5b2d755d45ad7967096406eb51ba387b550943bfea814c0e51ba31d4ebd0, 0xb4238896be9248488da9fba687dc65955000404bebe92a66d464c246e16b0da8001780e99c8ab714eb4202136352726386f072554aa8003d9522a4955000384e33bc1c454c000b82280e99c8ab2ce404c80e1bf40f2c35b7, 0x2fb670a75c3b58101d73d77c5616c317c3bcdd57ccd504a6d4002a804a0940059d1796b68a5bfb1562d6f83d5b8b0d66ad7a2d6bc1d33915659c259012fb4a68bd151ca37950a985382ece2e0636293965e0721ab495a955, 0xb86102c0b1a1b61bec317384f822db3ea7b24d0e84d5078000b390136a7b1d68dab8768dd7371b0c368001012a659cbeda16e16b2dec246e36d9d63d9b0360ac19d09ab3141892f5ecbe9f4bed0c67b0002e825e4bc00167, 0xa284501e060bb2b7294abd58c0f4fe2d00780005c2ae2282f2dfd8ab1745ad7dada280e99c8ab2ce12c80ad75be0f56e2b65860f2ce9532ab75a8dd1c3daa84a1dff540a63020e51ba31d5ba9d5906296d0dab32389d6bbc, 0x9d2d2026951000aa02684d0005f87151f2cf7595eac6a3617c9010f556b1d5e2b116c3206c916bf5670a7190b87675d73d77c7616c317c3b4e35bad81046c646d000b1745837835328752ca2529cc2e0000bcb7f62ac5dad, 0x1cb6bd4c29cc0c3689f97e1c42ec642ca2a2556cf5ef750c59dadc00832f2530fb3b940ca88006c0404be9167d37e8a70cbb252ee4e0fb0ca9e674b4809a5540013f6c05f88097d58a364a89167d37e8a70cbb252ec7d865, 0x94c3ecee5032a2002ec5bf5bf6b68a060bb362ac5adc5a8d8302a9954345872daf530a73030da27f7eca8abb16c4595f916000404be8b61b2459f48cb1932ec8b000bb16fd6fdada28182ecd8ab16b716a360c0aa6550d16, 0x594545f49442aa194dad85b0c05db8b4829c32d2a04db253a47d9160005f871167202eb98e5c3b6e539b8910061436871b50005f8711672025f6b2ca6a6832db85bd6e2442c2d0e638258aa800b3d7bdd431676b70020cbc, 0x36a512c2d8602e555b89900ca538659226901364e4a867495274a6a351290a2000b7f7616fdd9a576b68a060b1562d6e2d46c18154caa1a2c396d7a985398186d53627e5f8715fb5a059c8097d22c04e9b9ed58a03d5d8c8, 0x6c18154caa1a2c396d7a985398186d17e1c4b40b39011763216490f56204d62944b3d7bdd43b562d66ec30412a3298ee1440015e9c21510016feec2d03604fec55afb1745ad6e055323954c360a28b7c302dc2ce404bebe9, 0x5b8b51b0605532a868b0e5b5ea614e6061b44fcbf0e2bf659c8097d288aed5e1201b2fa4dad85b0cdc4658c99763640059ebde365d43b562d66ec30412a3298ee0d90015e9b2151001762dfadfb5b450305d9b1562d6e2d4, 0x5a97ec5c3602fc38b02a995423946f2985398186d13f22c365d83e7190aed5e120289726cf5ef7505eddadb6b376186d95185c772e1be1078000b39012fafa4dad85b0cdc4658c9976510005d8b7eb7ed6d140c1766c558b, 0x84f70c5e00009659c80d85b0c05db8990b3853acedac6dada0710b800167af78bf75038acdbb56c3618258001796fed6d8ab174581e2e6a2345c1e0001796fec558ba2d6bed6d14074ce455967096e281e5d85be182ecadc, 0x17170c6d0e277eed6ce84b000369e3d9eb3adc1b459c1b4002db59b7aad76ce8da0010c613db6170000b39010962e05e0dab32389b8dbd6bb675de368b0412c000b8178ebadbb611b36746d00077f609b68d90017eacd94e, 0xb0e364001516c2556c35ca76a5440037c6c36f4aa800bf5672d8bb5b0cdb5c65a52a20029352522c389dfd9d76b728b4944001792178deb38df1aed9f22c00217a7d6d0378005785ca5fc6d0002fa40425d23a4d0be92969, 0xb7a36c6c8001b238acc1442ab6f5c0d9fb9e544001441b265ed05a62a2556deb6170367c6c8006bb675de368b04554005a032f672e738cb3b6f5b4151000546ce8d9b38db6c35bd77ee22c18d9000546ced9f6f96f46cb81, 0x7e7725cf1956dce740f86f5fa5540058055d67ecf59db4e65ecc3f3b46e8dcd99eb02e89b706f2ab685d51550005f022afb2aa0015184508a0002c1d42a2000258da1b2510001441b3662cc8e22a37eace3b2b3aef1b4581, 0x550240480005500ac15800a30ab95229da2f670aa97f334c3a743a1052554002a35500a415ab7052002c03785f8e22d0840b065f2d2baa2fe002d65bd2aa5540059cb37602bfaae2ab739d35b1b42389bd38cb0b166d2ba7, 0x548a768bd18bad46e8e175b34540cf3564d53b988ba30626780029d10ebf58899e33c0027a944206416c057fa2ca914ed17a3175a8dd1c2eaa668a197b40669ab49c9d0cac15890742656de92570373cda800af50e4ca800, 0x2877ff02aa05317601ee0455cb715b06016e31d642cc242546fee00096364a24f630054400516a30add572a45334501e4f52884f081905aff600fa1512aa6d6da99eb7adf1bc2fcb7d684203a62a20027a944206416dad80, 0x1602bfdccb48e9ae75be6e54b6985885df612db3aa29265ede3fbb32ed9bb0ebb46e04cc5d26bb7a2f4dabb7f62ac5d16bd57cefadf6bf37e0805904f37c64ec385225466b8d72aa002c5d16a30a928a5afb560f28ba99, 0x3dab14f6000a2d46152514b757601eaae5b9470301ed5ae7500058ba2ca928a5bab5f6ac258d92893d456e009f46141eadc59a604da8005a0b7cc298500133263a8352340afb99e36b1b4cf0005ca860da800aef5f8f819e, 0x7250eda55a4b81068398005515d9722a30542a03a2a95b81cc1d8605be0ec005b52a1668fd8004b55126b26d3ee00056cfa2ca7c000516a30a928a5ba2062b67d4f6b8f75955d1b3a8b416f9093566a0305d9562b515e8b6, 0xc0b1b03143542af4f6d18556b514e10fbad46e8f85f5622d9629f020a7b2c01f4afeb1edd1650b564e81d43aa565300d924567de63d8e9af7c53cc3b1d47ec788731af2c5a4573082168005bdb0d602bf83b65695044378, 0x3ee00263cd74f33aa4ea6d1d53c0fd8f4400002a21f74db29cff000b015fd4e29821eac6d5d48a923a930db570d2e4c92d23232e1fe0739d49507830d1500013d1527681cc0003c36b62e8b5af2a23954c13bb5776552514, 0x20ab72fd9ec1501bf009f7400548c40a80006224ecc84c296e8758e310002c057f4a89e4782fc69131ed218897a3a8225b574c6200025a9c86212dd0ea92620005449d531d3ca000007f8fbd8e3ee00286a00a887dd36cb2, 0xa754365557fb5f6aec5d16a316e96fdd9549450302c65a0af4fe4a993b2f44b8f34e68acfdafd88d6c4dfd9e9026200003c36b62e8b5af2a23954c13bb57765525140c0b1b03143542af4f6d18556b514e10f5622d9629f0, 0xb34ee04b2826206fc0058ba2d462d78e5538a62d5dba5bf765525140c0b1887abdbad46d681fca3e17d58adc240af0a1aa13da802c7d0d9552929d5f40de620751bf3f731e6b8f34e13c0c4000a743a92d9fb9b03ccdf800, 0x20b5fce05fb15164cc4601a9152475261b6ae1a5cdbe3248ad69191970ff0dfcab2bea32853bb9582d4fbd9a6c42a0005731aa7dc00575a242d45a800b115fed7a98c0d62e8b2a4a286fedb8f3ae6e9e7813537e002c457f, 0x8d06fc005659392a13ca6a9d54ea58a7012cc40c9000aca1bc2ccb8310002c5d16b74b7ed7daba31765525140c0b19682bd3f854472a985b84815e05a079818a1aa136a4ecf61ed556b514e10fbad46e8f85f5622d9629f0, 0x4547ec0003cb176bed5d162a23954c60654850d509b52767b2cd588b007d2bfd14aca00e9a188325806a41bf10f6e417b486f4112d43a7836490c9000b35622bfdafb5762e8b2fd6956a0cb84474f67ecf1247e706ed1a42, 0xb38326d3da832f06df9a42b471a10880012a0be784ef6f4258d0cb35a4688d10005462544a800a91622c057fb5f6acdfcb90f8d21a508737e0015187c0f8002c4580aff6bed59fb37e21edc82f690de8225a88366fc002e8, 0x36a4ecf629ca286487806fc03272542794d53aa9d2709e0c404b8f000166ac45803e95fec5d16549452d7dab0c0b72fdd48a926fc2c9a2422c542206574f70dd341ab41686f89306f08f2750f01e0002c457fb3f67adad9b, 0xafe9e5354c89672b8798f14989c93c4f09df42cacbfcbd6865d79923446f9a53500f46fc005b905f174df000a255ece59a200144abb9be3240024e4a84f23d2754f04e03d00015119162ed7daba2c3954c60654850d5083c, 0xaff62e8b2a4b5f6ada505942695135b209e13bedaa18b36326b9a23000ba1232180013a67527a42600022065ae68440026d9e03cce5800b17458a8daf1caa601e1b52763d300d48a936ded5e0654850d509ec20b622c01f4, 0xb42c36780593113bcfda183ee846cdb20b6a1680058ba2c546d78e55300f0da93b1e9806a454920b6af032a4286a84f65803e95fcdfa3c2a49ea511cb96690940a1144621da43200b36d677d9b1927dca9000479622c01f4, 0x150002c5dafb5745952514b74b7c302d45b9765681511caa63031435420f0da93b3d8a728c5d6556b195eac7a36480879fc3807b55e51f0beac45b2c53e0416bfd803e8168540f0b7a3d300d48a9254a4dcea7409513ca6b, 0xa8f6aef2b2b809015a78f0104d98075f24f6038002a3104208002e44723c000548a8f6b6e0514a922885b000b196fec558ba2d6f23619ebf0fbe2b86fc0371eed3666bccac541e0150002c65d6a376fec558bb5a168ea356, 0xb99691d35ceb7cdca96d30b10bbec25b6754524cbdbc7f7665db3761d768dc0db7331749aede9b576fed6d8ab1745af50a8a8f3e6f3d94bd97e05b4cc98e03a1c2522a24f072aa15304aa70127bac16a8d9d401c002c6548, 0xb19602bfdccb48e9ae75be6e54b698584b6ceaade37632ee0577998ba4d76c400eb814c6d5daab5f4ca8a58aba8a9020d161e979aed35ebc30c02eaa25ac7b407000b576bec55b7b4951ef3c301a0a687a000b18556c057f, 0xba094928001730cbaef33173ac057fb48e9adf5d26bb612db3aa2936f1bb0eb6e54b6985aba657a698dd40cb7d420daaa28a928b5afb14039c0c3053438c6c2979b0a443649cb24fbd8da7925049e66a8450d3947a000, 0xb9d6f9b952da6065ec25b67556f1fdda36ecbbccc5d26bb6aed55afa657a68a58aa62a92ea5160834bc7a5906bd282e3de34f4fbd4d4701c63349429b56eb2cce533252ae8640f40016eadfd165bd6ac3a58ba28b381f929, 0x99a84935caf1e8002c057fb99691d35ceb7cdca96d30b10bbec25b6754524cbdbc7f7665db3761d768dc0998ba4d747a5bfb816285458ba2d7aafcdf5bf17d8805904f37c64ec385225466b8d7150002c6580aff732d23a6, 0x4ee7aa64bd83dc9e3ae2a56dcaa800202ed6fd1c66c4524a900049e414fa13c0013d5325ec20636880101288ed4b3bae1ef7eadbb82276002bc1a42000029859432f6f9c0db7b6d692f3d48a8f702fc5f3a93332c7289, 0x338000b9d48a8f3d5325ec276556f68d920b7aec257f76cc545a988630d42d2dbc6ed671b15b774f6f820b72a5f756ca0b6b576a83ed14972a90525c19512713513b00137cb98773100009dcf54c97b0aa84b20a7d2c0155, 0x37f37e5c07737e0005059137e001518a0140002ced9f9bf3d5325ec339790fa5edb096d58c59c310200cf1b5001632a3997b4ce40ccb3533c00154080100002ced9eb3f3d5325ecbe0fced1d233eafd4fa5a8432eae32db6, 0x25c2f5ba2971a27dc00074b6f70cb397db0360ac1d251b6eb6d192e6e8a5c689f70006201a5b6b0760ad0581b42dd2d64f5b75462c55afb566fc7b86a3962804db980f94baa4c6e37e000711a20e0c74e5800a734eea0d42, 0x638ed57b59e3101bcdfd160e87de8a09f44f642f2d8e8781e432cbb37e002b28640ef0f262cd544689c002e846c88c002e45461903200054627c4f8000e8ebadbdc32ce404be9f777f696de59d76b7befd1696e2eb6175a3, 0x288efdd703ca4b70edbbad8426fcda800b3b522a3cf54c97b0da9051b2efef683ca4aebae1db775b084df9b50003867ada01c46fecebb52dc6def81bf00160ec15a0b03685ba5ac1c549470cf55e0db6899012cee285e424, 0x74aaad185abb7f6b452dd8b1545e3ce05576321650a5000a8c528a5001522a3daa10b452702a41488aac72300014583a51409209d6f22a000aa042885000a8d720710e2002bbd7b3e48a400548a8f3d5325ecb3a6d4818da, 0x4c97b09dd9d14b7b41e19e2064f0528009ea992f63ae77f70edbd2575b084df99e0016309d9b5b3b67acfcdf2e73d5325ec28841481da2339612c0372b4865ed31986307d2ce3aa310865bb04733ccd1148250e2fb3040c9, 0x2e86485aaf4b6f6f5d5db617a5f2dc388b3f67ad219766a1d832beb8ad069251b5000a8c3b0760015e2891742e80027aa64bd97b4aad9d33c40c9e19e000eb9dfdc3b6f60a92bad5e072c3f99e000a8c3f87f001522a3cf5, 0xb71670759740ca575b15b774f6f820b726f94bed2197bab652f386637ed42028b6bcb6ae1c5aab5f452c52a44585e28b4d84a0294002e445e8b0002e44586fc0057daeb5f2880ed1d8d85b115d2ba002c057fb08c603fb1d, 0x62a196c0548a8e2dadbda85fad897a59bb39069c65e58b30f20286e0dc002c657fb71602c23ab74f79ecddbe08249db9366a5f7545b0002e7522a3cf54c97b05299e28841481debb095fec01f44326d6d2dbcb3add9db315, 0x7ab416f99b0953205280055020c418009ea992f6144206416c01f4433612f58a52e61bacf59db44672dab18b4969acdd9c754dd8228234531a6b356808e095700a50015fddb17416a1bae1dacb48e9ecddbe6f81b80057f, 0x2ab67ece8b62064f0528002ceeb9df9c6b876de9294e842bdaf28658782d80058ca8f3d5325ec28841481d84b007d052cdf27767eceda23396d58c5a432f69ace188754e41bb3344616aedfdadb15452c58839bc160512dc, 0xbbec4584b015fee65a432e662e73a6ba56dadf35d754dc9c0dbc7f6ddaccd2da6003854547a916507a5abb556be995e9a2962a5cd315490c1495d4a2ca68528651c76e54bc04272038004f54c97b2a3d482e6296f683c, 0xb590bc540b66f4e32ce5b56e56fae7ba7b41741fcd39a149fd324fbb2b6f281505a0d65a7ed939fca513f4fc51ea5aa1d52aa16514aa845152bea2cf0b2e9b5394c6aad6cc1781f8c03d000197b967485b0008b3699f98a8, 0x12b62a8a58bb692accf1bf07a0896e3480b07f00058cb5b452df914a53769682df3f8181631bf0012a657a8e33c002deded1b4e6ecd59c2ba620005132dd622cd5ec276000075a0b43709fc8f4b92038005bdb35622c257f, 0x62a4ec0058cb933e6cadbd2770bcfa5edb3c576ce376b4b5fecdba7310512f5a1973a8bcda86e36a002a454710e7f117800b184500fd293f96aed55afa28a928b5e10c2b556eac8bc00f89052256d778fe00003f7bedfdad]
private def sub_c_0_2 : List Nat := [0xff2fc3706e000aa04e89d00040ef693c36a002c6548a8ebbee15d0b38038be588b4b610713abb516f5bd580b422a2e4d7facb5989dd72ae35a5ce81e05ec549d8009f3656de93b85e7d2f6d7facb522e4d9e3106d41781e, 0xb357b037000b293e2cac2fb3c1b8c438a3e840c37000b293e2cadac85f7becf5a32f6cb4da86e0dc002c65bd20766ac4594bdf67a17d48a8f734aedebb37672d8ba76ece76d286e10e7f037000b0966ac40a55e8bf58c09d, 0x7576a2e15bd6f5602d08a8b935fea413b0dd650bd82fb562957edad1434503700055028450800b5545152548b921baca15d05e2958aa920412e4bd800a2c1d2c5d145bb6b699dab5bc188ae800b7b652cacf80dd44cb7588, 0x5df70ae859b01c5f2c45a5b08389d5da8b7adeabfd032f745ada5ba62abf58c58ab5f6ac505b22f6002c9d80b422a2e4dc2b59698be57fb176289dc57834fc0364e7a8a898bd8000e84b868a972760000717cb11696c20e2, 0xafc39c738009ea992f65ed1ee556cfd9d27840c8016775cefee1db7a4a539c113c0016327aded2ab676cf59f4c83dc52dec278c70be96775cefce306f33970edbd82b074943503475a53a10afa396bd91389b7304f00006e, 0x5497c68ad17542cb8599fc000a8c4d09a000ba15406b0d600262b9f04a72c00264453596b3c9a94d2fe34caaaa020011d6e4e95aac856c100000c40650c729a23c0f4466d4004c59341dcc4000b39674738be6d239c00575, 0xbbcadd4f861bc775cf6ddf18eb18c5adb03aaaededb7b41692f2230b3c8d2d1a361a91509360884d594018029477e83f0296020a40057a0040080057a8cc8d80057a8c28d00057a7908c000512aee0740e8005d08f517800, 0xb04386c0dbeb376ac312dea66ab8cdde358c7588912153f6f6db997bc964d80a302904991e4067d49aad1d487341bc2ba319208c0003485fe2b918000b136ea8b074a296fed5d8b2837816a8625bd4cd572971c6a78cdad6, 0xaf4c791b000b754583a14152f452c5d89bbd6fc71a9ebbe3c86a029b6d0c070de3bc0b5463ac65576aec32300854ba1f926c100091a000b416ea8b141b17626f02d50e8a5e8a5deb7e38d4f5df18e0a6db5a4b3af5acf430, 0xa2d792d3197b487391cda3056fba69a3147a002c1581b75459cd4574628e4005baa2c1d0a0a97a2962ec4ddeb7e38d4f5df1e40a6db430b05606cdde05ab6aedede4b4d682c9a3446c10a53a921f53d5ae905206dd91a000, 0x47a00237c72b468d000029b6d0c2c4dbaa2c1d28a5bfb5762ca0de05aa1896f53355ca5c71a9e336186f1dd75ac7b6ef5df18eb18c5adb56e75890a9fb7b682d25931a88d2f132b47b32a68bd629b32266a8629a002c0dba, 0x54616c2d8000536da185baa2c1d0a0a9fb7f6aec5d89bc0b5430d14bc775c312d63daa5c71a9ebbd77c63ac65bd4cd5718b5b7692dbab703b604a6a3439d4ea5599b3ac486ded93bc4cad1e23d4725e2d182b33d1d26925b, 0x53f692dbd8bb137816aa97a2977adf8e353d77c63dab0c4b796b53356e186f1dd73dab195718b5b6076c0a343994eadf19b3ac486ded86b4065cbc5b9bca8e6d1c744ccd721b85b0b942ccc1f57ed6791b042a5d3002d800, 0x536dadf430b0253655d3a4687382d85c0854b985d5e4cb2b66019939819697bea80b68c7823903a002b3d68ad55aeb656dadc9be4da922e75bce60000b68f414d9bb7b68175a300b80011e829b6d0c0a6cabb754583a141, 0x5200035dbd134571b4bbd3f94583a58b45f452c501db5a4e15129a65e2d014800b754583a514b7f6aec5d892837816a8625bcb594bddea66add4f861bc775cf68e353d77c63ac655c62d6d81d3ac486dedb732f692c999b, 0x32f672d3dbd1cf40acfd9e7eb68ec05a66ed612ceda475566d321983e8866b7beb36acd19a857136203040c955648aa81cb05311cc30421394515209f45538814800a0764e6acc54d810800029b209e917ca0a2c7eedd58a, 0x9ea40c82d7f4460760d81d0001ac37dbd03b459525f1c02201870cb03a000b9cbbc0220000074b168be8a58ab26076d6939534a5c7181d001631b50450471802e0003101943bc1aae73551185b0016327a944206416dada2, 0xb37671d53f5b4eddad1dbd05371c37b3431016eb2ca60b80760d09a29a202c55bf0d9524661265340740058b2a3458658801000029d28296536c3c5abb7f628920ca53053400565ace11411d6808e0963589a00129adbd9b, 0x630eacc45c3b6f6a1d52fd6c4bfad05a1b841bc2bd9b136fc1138297a55428b12d5496428a2741392fc210770b6002c612f1a48bd55d9025a0a4004f54c97b09e144206416c057fb08296cfd9eb3b688ce5b5631690cbda6, 0xb516aedfdadb15452c588005e07c8a1bfa520f56e0a5586b2163e06100002d5dbfb1562ed6d140c0b7eec03d59aad8c60c75382940005b5fa284400004c84f27adec28840c82d7fbd6075db0b52e96e18ad803e8866c20a5, 0xb002a2e4c6cb11696c20e27576a2deb7a5df734385a6afe202d5514549458a685b62abf58c2f428e1644d89d7e12fc14d2f0ef1c014800b196aa8a2a4a2d6bc1781f2294a6f08615aab75645e007c482912b6bbc5340058c, 0x666cace7000a1b2c66d1b539600286cb29b6964da8000e9452d6dab54962ed086f0ae27df81990c214c2cadd9dc0fc2aade338002c6074a296b6d5d8bbc377496ad5b2178097199000bf57a09b318000375c2b596840717c, 0x3acb5a9983f5ba1510c831032484e2aa244e002c607455d48971dde032a6d699b10320025955396272c3ed57666cad0c8005481768b129b17628fe000b181d28a5adb5762ea98610a6b556ecb1bc00c89ccb2396fc03ed57, 0x1630375c2b596840717cb002a2e4c6c5df742ce588b4b610713abb516f5bd5cdb8c1c2d34590534ea5518cb761d2c5d14b156b4ce1ce44f15df806cb8e4e5b729745819871b0c0520003a514b5b6ad5258b3327f02eade, 0xb2b567ade03bf770a0933556a8a558c93da67a21261100002bdd12afb5e2881022d45b0823ab0dc000075a52f9622c2580aff684715c2150eaed65bdb936a1bd46c0dc5ec14d0daca200a685b62abf42c81ea5e15d70029, 0xb6169ad637cb370a2ce3780de15df91321016aedfdadb15452c58585b80f4df81e628131af904100002c836a20555c82000a09554810000541316e074098002c650d2657682b86facb6aad7d14b14a92d689f2f145af0861, 0xae748899139b556be8a58a5496b68b5de52ead8a09dd5442000058cbb419286dacb576fed687cb15452c5e040994594c1042877952a2a18767b49c800b194340717cb4b602c202975570ec43abb321ba2cbf5b931c6bfaef, 0xb861ba2cd88757665fab7cb38de14bde0bbcb555b861a5e0aef0c9f2fe5a8005aaa28a90aeb5f058082501390016300717cb4b602c202975570c37459b10eaeccbf5b4d6b1be59cb37669bc57fa1b594402fc6681900f52f, 0x5f9165be59c6d170c37588757665fab78b556be8a58a5496b68b1392d571ef1bf2384a694b8e3272002c65aaa28a928b5adb5f628b55dc282aad515de3baad8b5000b196aa8a2a4a2d6bec000eb4c5f2d2d84052eaad62fc, 0x2d4002bd3d42d4002c600e2f9696c0584052eaae186e8b3621d5d997eb69ad637cb38de2bfafc6684e6d5dbfb5b62a8a58b09945ac835f2fecad2a11455c6fe94822bb57aa01c3b2ec4e40058001d698be5a5b080a5d55ac, 0x572634642cc2f60028a2a4a2d6b6f19c2534a5c7196c00015e14599b576fed6d8aa2962c50858a2cb701ead05bf814dfa995423946ba98c0c4d4b51329550a44d9eb3811dda318e2d4002c616a5565906aca79ad35653259, 0x7e45aad55afa29629525162d9784308595aab75644f5bc05a2f5964240aade90d5bbc26e5317b66a1943ec09100000bd874b554596e5abb75460302b65bf760bd80055f4514baa4b5a43e8b58bb15624a0ab65354cd67ade, 0x1d69a2c97cb4b61014baab58df2cdd88b86eaecd5990dd5fe0fd737e4940a3d492e6898c34e32c8002c600e2f9696c0584052eaae1d88757664374597eb72638dacb4cdf2ce368b36bbdbc1f5b356c098d7f1004e437857, 0x2f05a9281479de4d06aaab2d4002c65dab5545152516b5b6bec53ff88e5a14bde0bbc3516aaab9561889a19e5ac898f6b529ba19cb5000b5545152516b5b6bec5141266a6a558cc33c5a0005aaa28a928b5afb15522a3d80, 0x7ab70528585905fc2c000b1975a8ddabb7f62ac5d16b5a5442d0e53a8a61509430b400177d7fb10038be5a5b0161014baab876c2d3459b58df2cdc281013e4efd48a8eeaecd1642645a8b2000b196aa8a2a4a2d6bec55e5, 0xb6169a2cdac6f966e143abbca4c9215d6bb546c2d3ff0b0a65508e51967514c4ae5bf818f5dd9556f4864d702a2002c65abb7f62ac5d16b5b4500717cb4b602c202975570ec43abb321ba2cbf5b931c6d35ac6f9670a1e05, 0xb0161014baab5969a2cb7cb38da2bfd88b86bbed859b850eaecd5996f01b840547a913e6f59df2c85460fd737e4168b535f0814d695880000c518b8632d4002c65abb7f62ac5d16b5b5fec400e2f9696c0584052eaae1aef, 0x202c9d8001d69a2c97cb4b61014baab58df2cdd88b86eaecd5996f01babfc1fae6fc8b504ca28a92d6d16b56546a386f6684e432139001632c5b5f08045294de10c2b556eac8bc00f8902b756d778a8800b18038be5a5, 0x83f5ccb5139001726dc86da1b2c6978779ab1cc2c939000aa17406d0da0000717cb11696c2580052eaae1babb3569ad6378afe202c9d03272592d504cb56c518bafcb64282a3d94acb5c43b880001451525161a84cd4b964, 0x1015fec0584b10038be5a5b4c0a5d55c375766a2cdac6f966c375997eb72638939ba7671b42ef6f07d6d841fae6fca2edc7be94b0439046d413111514aa0a928b58b4976291606ca8a5a8003aab86eaeccdac628c5d7e139, 0xb3d67dfac65b50160003aa75770c14800b19622c2580afe038be459b4b69814baab876b1d586e6f0df2ccd9ab36fd6e4c711004e4b55b9a1b4e8b2074b542228b5abb276415235f080450dfd29bac1628daa13a80380058c, 0xdb2c65553ab3767acfda432e661fb41a19382155880a28a92d6d16b1762922de353433254caf5164e40058c0e96a818516b56b72dd2a40c145d6f8e0bb0adc400005de03adad9cb01612c459db457201497c6ec8a506d9b, 0x198a686c000a1b4ea5505c3d423258b350ca5fc002a3118230002a445540948a849af31e7f5e2a0a1713dd0d2d40028159c2b978ddeb69544a686c0cc1692a657cfe522a2e82cd7a589ec6c000ba61a09c939001632dcd0d, 0x93964a86caaa752c65d97f4e56424fa6c3180008acc25185fc005140e94586592553249400074a2d6ead55aba04a4700a83a0b41942d93a8a244144842d400073d9cb37676cf59f5496b68b22ab176286c16a2fe5e254926, 0xb8f33df59b53f68de501c0000a91210d7a1b45c2e19c00003aced84b11722bfd805df6d6ce5a20525f1bb229b3e162d19d2272c602dd9e1e839c5b5a7331692e359b8343628a074a2c5a892d9295028521334318194b5000, 0x338700e136a0b955c8119c0016eac55af549620075c8b8d6d6cf59fb8f45df58e51964894c4a895d6409228a941302a82753840000759fb01612c459db457201497c0b168ce95a4b3c3d2dad9c6ed71acdd0daa61724fd57, 0xb396881497c6ec8a6cf858b467489cb1816d69ccc5a4b3c3d106dc6b365a99586b3394583a5141b1159f5869b8ecd5b505c0ec1a40058c01d6d6ce580b09622ceda2b900a4be058b462dad3d9f3a5692cf0f46ed66edd58a, 0x534a4c650cca8000c3480052697e840ca0016aedfd8a1944914c09d00151d95d9bb3d67c6c565135651494b99c02743187888e1682d000acacd19a89d1192fc4e800b18327042ab1b0002c600eb3b612c45c8aff60177db5, 0xbc578d154cc534a4c650cca8000c2d00001d68adad9e0b168c7a0e7a04bbecfd80b09622cedc80525f0e9198b482dace37645366ebf9390b6c6034d479f2caef641a0b448aca292972276d55afa29629525adbc578d154cc, 0x338002664c75065a8000e7a05672cdd9db3c276d55afa29629525ad4542d02e5e299931d4193900140ace15cbc6ef5b4aa25343305a4fea81414018ca1680028159da8f3e6e9d94bd816d4905a972276d55afa29629525ad, 0x1942000051424b6a84edd419236040535a740bc2d000b1839e8159d0536702d13933962ac5dafa2d6ad52125ba801064e081b17fcae517542ef5b48e0166ade82dd89fcaec740040016eadfd164556ac3a5142d578849ca0, 0x9594910d8008002c60e7a0568ece8292f9670023185f774c2bd2b0b4a92d689fa2d6aec5d8a1660bc740b41b063258880008000ae82f0652c874000b194ae8159bb3d1829ade210e3624e0809622cc0053aa1aa0acb4b2, 0xb19676cfd1424b45c3a5aaa2d6ac4edbaa2b750328c9c103815bdd85beaeeec8c8a56b282d05b6681642d00001d67adad9b0b168ecfd80b09622ceda2b900a4be1d2b4917ece0b6b4ebbccc0f46ed71abf869ae601002000, 0xbc6a6871a9bb560a5155022f967064869a6608c2dacf169502a3b9052666a6605b000c2c32d16b16574118e807c0982db34561578028a37f86c4c34110b6001540a3146002c62a4a2d62ec55e3b5a451575291747f034800, 0xbad46eed17cb394ccaeade04c174315e1a3eb542385fbc002002b902828c4b529a81e9e46606c93a020000e7a05676cf9220b4a92d6d16b1762af1a9a19816c018021942d282d06b285cd4285a001631525160e962ec55ad, 0x1b15942e008a28496d55d413a0200058cb3d66c6c09abb5691525ada2d6aec5d8a010ab82d85d5ac7b55114124caa871a9e33662e13008001632c5de10c2b556eac8bc00f8902b756d7782d800b18a928b58bb156b6d5a2a, 0xa92d6d1645562ec50481665a93c8b4a072ae9d58e2f0a444f99e61e3305980054945ac5d8a0e96b46a1ea48aa5e5a941198a685a000acb650b9ce05242cc002a4a2d62ed6dab0900996e84800039e815a4b3966eced9e, 0x2f8835bb2290b168ce90b61e9692d3c5f008c5c044568355cdf585ab8f51ea45e5008002c605aa1a40af2b6aaae1680005c4957969605a0016758b8e7a05692d1829b3966ecf05a1b0022b289a0b82ce8a125b557504e808, 0x5a462874000a281d28b2995429385d8b40016315c0b30016aad5874bb2180dfadc07a2680058c55c1700058c56e160002a806c0d8005aa01c000dbd132dc01004000aff602c25885de03acfd9eb3b6d6d15c8b37672e3029, 0xb576ea8b05ba6a7000058ca566700016e13e66c005142dc0009c8a32b8002d5dada284e40000e1d03d0005abb7f62ac5d16b5b4527acf91420d8500349ee1627d05c1358116badf538a605983d28681d6e2cd168b0cd8ae0, 0x1630529ce000414db94436e0003a516b756aad58da9eaa4a7d18507ab716698130a0027ccf51e8570cdcfa9ee7387a000272708e7000b5545152516b5f6281a036380160fe05dbbc5ed6f20507eb7430819384000ce5bf, 0xbfe8154c2a03db8116d5223d04686ca22001632ed2050001d28b5bab556acc280436f3d67ca929f477d6fdd90c02696e2d43723648c91858c7ac000040e945add58ab556ac1edd85b8268e72c35ae6f46c91d596b33031df, 0x6662211c800af50211b000b18aad1a00035a6b1692300006dc4d2224440027ca919f53d43a516b756aad5adf07ab70e72c3444b8170a064440003a5aab5745add2df07ab7161ad79f2a467d4f50b9629521804382d28a943, 0x543766fb8ad8b360c6c91b230af11a2c617643d1b239b641f032a3d6a161ac3afd4860027bcf95221d28b0ada0764edd5aab562584b888962d3edcd268a48f4005aa0e945add58a1caa6281d935ee32465dd42496c6e7334, 0xbb28716b8b42e20003a516b75629525aab566de7acf99ee88948dd84033e96fe05bb218150adcbf690cdc1e95b288110ae2486000dbcf59ef3e500a919f41d2d55aba2d6eaec2df0c0b72fdd8a5498154c8e55388c14c606, 0x40a9200058c22891800074a2d6eac52a4b556aca1e055317607285c53a69d220001b53e43a516b75629525aab565c550d15c0a816ec16f0b85c4000da9f2a467d074a2d6eac52a4b556acb89e43d2a75028e5a2aa70c1ad9, 0x538a6084319b64209245d85be1816e2494942584b88806121da45b9a4c72ddf93548600124d8349493125000694d403d24c001696c1d26b0cef1798e2494002d2c592d254d248001b53e43a516b749182e09a300b5e949ed, 0x14015d224fa532a8472a48538a62ec183c0cb7d5f8605b8b52fd9ee460b640e24300144abb81c038000f59b79f33dc1a222494002d2d830e945add58a5496aad5d93a0690c020da9f22b67ba91bef3eaa2971488a65508e5, 0xae16527dd8c0aa6472a98189819652500006703a516b7562ad55ab37f4d41ea4d5b9818e72c849e00102dbab156bed5aa4bdb3d6ffa34542308f6ac75af765268000e945add58a5496aad59eb486928020da9eb3e67b859, 0xbb2b7c1eadc4a230529800b18ad9288002f96a03706e0017b67ccf50e945add58a5496a8c2cf7488a454ccfa1ca5014e298359819650c21c0ac0c28000e9459525ed9ea285284f74a0002f6cf99eb4503a516b7562ad55ab, 0x5233e949503b262ac3a51612c220183f2b73436964b1514951fdc597ea8daf7865666d22f225400143658804156fcaf6cf5440036dd58ab928a5fadbe3232c923cf151e86e35254001442bb81502a0003a516b756aad5a4f, 0x9f33d455a911882c67d2ca592a4887815b275152a25667d6c841084669042e5067695499a403b12024667c8465631000593b556ac3a5838b28d99a064b64195a852669f6981d8907e127d95a560017ec025ed9ea309584f9, 0x8b2cd2c1874a2d6eac55aa6b091e244040c6390005ed9ea1c857875000a8ebb2e4af29557487254eba83a8e4184a615f9420e4002c60e055aadd5d91f23e00002074a2d6eac55aa1caa630324d5396aeec2df0c0b7302ded, 0x49caf0390c20ea638e1b44284d42c2d267e4fd5a7da648491c0f53aaa6772589cb0cb55dffb2b2840022cb342f81d2d55aba2d6eaec2df0c0b72fdad4b14392c2bf27ea90923dc903d4e8ee4b13961dc414739ba85ca1000, 0x2616424fb5512039000526b7562921247a1b4eaa99dc96272c32d577fe4fd0b800aef4408b9189ec45c00459b060103a516b7562ad52a4b5776302a991caa630324d5be1816a2dc542b42f6cf51563119a4f75253e86291f, 0x162a618ce062309352a0008b29419a5ed9f33d455da5b061d28b5bab14a92d55ab5253e948a53bb0509682dfc0a18062a995b8b51270e5bf66e4c7298578aeda26063861c926917632392935a677885e020640ca18e2392d, 0x5237ded925428493eecadf044fd6ccd85630390005ed9f2a467d4f54a1696c1874a2d6eac52a4b556ad2a24fbb28716b8b42877fd4c2a0c082c291319234950005ed9f2942d2d830e945add58a5496aad5dd8c0aa65508e5, 0x1cb4514c860c0ab701ea5500164e81a4330a1b872088bdb3e67ba914a11643a516b75629525aab56394a0298c0c50d26aa11682c56b89a1889508c5b2492ccda45e4284002d2c59b061d28b5bab556aef6a509f2cd0724f7, 0x486614370e412d6aad58971577b67ccf75221d28b5ba54850a8ba05b14a6702dd80b850d4c2552ed062dcd0d962a801ea5116f812914fa1617fe7aa504a846ad924962c95b042540015ea202560016296bd8bb5f45ad5aa4, 0xb465080024330a1b8725ed9f294055c590e945add58a5496aad5d93a073dd48cfa12c25c4414253345ca1e0540aa615003dbb0954582510b85d85bc18b7343658a544bd7bcb4bf515168c540004ac19599b48bc897800503, 0x4bc0003a516b75629525aa674d3515a740001d28b5bab156aadc86da1b2c52a3ff0ca7eda6a5e0001d28b5bab14a92d50686aad09202540001d2d55aba2d6eaec2df0c0b701802fa740c00006e8b37bcb4a49b4c461f9bf5, 0x54affd3a06515000036db9b7562952068684902f8cc6aaca94003f28091208c27463218d4400006050ad5074a2d6eac52a4b5776302a991caa60375a58b360ed325e7e50108c3197789d0320650c711c9f930b2127daa890, 0xdb2c4a10005496e5213441c80003a516b75629525aab5760e2cda54877b455a509eb3e4c286e1c82a129a92bb13e9682dfc0aa44300c5532b716a24e1cb7ecc7298578aef031c30ea934a10304bd49af2288b721b686cb1, 0x42e0003a516b7562ad533e4bcd6123c0f5117bee53eb66818d2f0006950f031a880001d2d55aba2d6eaec2df0c0b52c55857e4fed212470474e8e59dc4bc0003a516b75629522740c8194a134448e90a5398c45690c005b9, 0xb48aa80053aa2d6eac52a4088a9d23cd7951510ff2377feaa6d22a70015ea44aa900143658ca79ac72d2ccdd0f49a1a02a70001d2d55aba2d6eaec2df0c0b52c52a4688cd12f247484461ac52cb0b4990b9fdb40661fb0bf, 0x3e6b48c88000e9459524d76809781806d7f672c11aa70001d28b5bab556aeec2df5a06383029154890d0bdb90db4369d52c96225d45caf54ece9a6a0c555358e5a594b5375a00824860028b5bab1491e6bd443fc8ddffaa9, 0x5530e2e1d2674e7c40053ab3e1d2d55aba2d6eaec2df0c0b716a1c3b14d358b11832291cfc4d7950ff515d443e28de3d438a4664400074b556ae8b5babb0b7c302dc5a870ec52a4c0aa6472a9cbf735953a5a466631f7991, 0xc0b716a1c3b14a9302a991caa60c89f194f358f9cc79aed011c1f88708acfd98c322002935e46b1030368663967e0005bab1496919c9c9506311c065871032f21f30014ea86d16b756292393550535e544b1a887f832a37, 0x5323954c1205a063948a921c94ea9628b3237befd5ca2d285c1806d12efd6791185183e0a9d9d2927c472000af4d9cf88000e945948dbab556aeec2df5a0638720605b8b50e1a433226440059fb7c1d2d55aba2d6eaec2df, 0x7e52c657cf22307f47c3167488447c000a7543607c044e819431cb167c258f880081f72a02191668cf831991001728b4defa75434180967eb2c48c1862a7368939910003e43a5aab5745add5d85be1816e2d438762952605, 0x76418e1c13f26133daa86b32200207874b556ae8b5babb0b7c302dc5a9629526055323955e1c35a0938c7291a754b1459913e367c7c33e510198339dc9b43e00052ca75436d55abbb01d28b5ba5be1816e5fb5760c04b097, 0xc0aa6472a983220c1f91183e2d01198cf6a960692b75765618713b53220018b074a2d6eac55aa0cc19c31c3ca4ceca1c13f26133daa86b3e200207daa0e945add58a5496aeec6055323954c34467c979440660ce46293316, 0x81e3e0c88e1b945a6021f123054c951276a819c31b3a44a015910e40001d28b2a47e40bda225e3e200207daa0e945add58a5496aeec6055323954c191b3f0113a0650c6491a05d444a6440040fb541d28b5bab14a92d5dd8, 0x5b97ee1e3b54e967ace9240cb7a9dfca7937750221a21970a2338f818c68537b737e87d4c3800aeab94630c60015e1729871f00003a5aab5745add5d85be1816e2d4b14a9302a991caaf0e1dfb576a616824e31ca45490e4, 0xa7461c005cbb316a2c3dbab14a92d5dd8c0aa6472a98538b7c7096938d122de12a24f31a6b3540ce644d0cdd8e6840d080032e68537ccf7f4d80d08000ce0159119100172ecc197b5161ed5074a2d6eac50e5530a72d5860, 0x8cb7507c0c6196dcc658000e945add58a5496aaf78e17d7120f8863680d51199f30001d28b2a4674cccd083b6bf640f88005c88a0d0800b3161c3a516b756aad5dd85beb40c70605b97ed5258ac0aa658e03030e6844a897, 0xbf745add58a0ca192f5142088d610c3cd8cf678f98000e945add58ab54951ac24746f35e5454430e002e5d9832f6a2c3daa0e945add58a5496aeec6055323954c2df5a0638c391816d68cfa9f38789d032dea088e9ecf124, 0x31ca615e2bbc0c70c390c20ea93472587b5065ecc5cb19661c5b1186396e436aa5a1b2c5ffc0c3f661832cda69a49ce30720001d28b5bab156a9525abbb18154c8e55318196fda3a4661dff9f13e661c00074b556ac302dc, 0x9eea4465888b3161c3a516b75629525d8c0aa65508e5162a630324d076c705b1181c8002e5997678cced90cb0017b67c80d9ea615280ab1501d28b5bab14a92d55ab4a6a4aec4fa5a0b7f02a910c03154cadc5a893872dfb, 0x4a28154c2a05865d8f6e041610516d522638cac8d0b6b427c5a55efbf4720c3c9f393820779f31c8002c635e3e6002c84a01de3bc005aab560f43a0220f861e4f8653e2002bd47e30e00039593a076aad58a84a0616f6cf9, 0x67d6eac52a4b578194c2a0c0839458299694c5b02d85bb00a2913fb2343bc005ed9f21ca7ba919f57de81d939ea615280ab1501d28b5bab14a92d55abb0e65ecc0cb110240488e40b893c4d21c5aeb7c5a03da2a50effadc, 0x25ee5169666c6ad0097000d218b5e4b3eccc4b800b556ac4a897a74254000e40e57b67ccf75235167d4f530a94054074a2ca92dd5aab56cfad9334b9567c77dff49aa65509401622d18b2d7134460620ef000cd2cfdca, 0x678fe412872000958c3def3f0002d55ab07a1d01106530e7c400097b64cf2f25a063472000072b2740c778881c97b67ccf7522615280a80e9459525bab556aeffa4d532a84a00b1168b5c4d0c423025ed933cbc96818d0c4, 0x5496aad5ded156940c2cf59f21cac9d039eea46fbcfaa8a3907789511025862606530a83020e516030d4ca9da2eb2302dd907b76166251a444485bc18b73436964b15147208d1f13f1820fdcb248e9b65731f4b7682d0cdc, 0x1437032341927ece41c800167edf4b22b2f30c2db7390002c636330a0003a516b74d284adb98a43bc00526b0cd217e8881c8000391eb0e945add58a5496a86d4f99ee91148a999f43954e298210310000a80e945add58a, 0x6943bc338969b4310002fb67d6084433c69f790fc0000086de7ccf75237ded55ab3e36c83e0655f76091eb3e6a161cf88000e945add58ab543954c606468010dbcf99eea4456d03b268e6e55cb1c8d2877896a1a722589f1, 0x5b8396fda9c5308c3030d93707a56ca20442b28720000e47ae81d931501d28b5bab14a92d55ab188010dba4a9f22b67ba91445516ec1185bf81502dd90c0a65509b83dab1872a9c53043cf8a36b9572cfc5b210421072410, 0x1631c49f8000bb58159eb7ae48f88001bcbfd815bd1bc000440301bcbb57fd9eb7ae5077800bf5671a40de4fb49a928e277e378000c40e47ac3a516b75629525aab566de7acf99eea45112019f57616fe05bb21814caa1, 0x6123bede82a60e378003095e36f6de3991de002c159c1d6c65a859d293616935866c4e50710bf1bc002d55ab0e945add5d85bf764ce205a6d4dc778de1220ee4232b3e37eacdd9c62cd2ace946a4cbc612882b59690fc082, 0x388156c9c33dcaf15f8c817616564ac51056c86f09511025818487b723bcf8b1969f674a494aa4c840e58bdb383acacc326c56dc0e000a4b79217d266a0c64445a55f284000581b04e65cddbd3e2002d0d236343bc000de, 0x184609580a80000728a2a40ba6016f05ca66208005ed1b46dc020720001d2d5516b576e95258a1501c8f5d93a06310720041b53d406cf915b3dd489714897de7d545532a8472a48538a62ec183c0cb7eec8605b8b52fda30, 0x180002baae5aeca8c604f51f23095329714e58d4d2cb18a29c0001ca28a928b58bb156b6d58729f33d4410a8189776f1ad553437862ddc5963900058cbc03780058cbc23100001ca28a928b58bb5b6ac308a85ba0f854000, 0xa2d62ec55adb5778d5129a1c62c94ba9b638d2aee0a7bde384618696a00f88bab07e66c5af82c825318358262c6fbcb88000cc19e679630001d28a5adb5762ef6add180186eecfa596874618000e94515258b5ba574618b3, 0xb5b6ae7aade3acb5894d3307e60c8e1c05bb3dc3081940646928dde4681a4f580038a485511830000728a2a4a2d62ec55ad0e53d6ee141468a68610c5596608000e466865d9986eb3161c394f59f2a467ba921560728a2a4, 0x9f447508800a281d28b5bab156aad5cf9420b0d6e03d5bf814dfa99230394642c6530af0902110014503a516b7562ad55ab9f33d508118bb0b1f02e06532a6072a100006729aae058e469080003d6174f880054945ac5d8a, 0x8260ac13b2b2c6fbcb88003e34510b874b5545ad5dbabb37616f9f10013d68a2110e96a84d516b756296b8b42877fd4c11ac081610b800a281d28b5bab156aad5a11bb2b7c1edd85b8b342e2c3c0ea7472a981678188dacb, 0x908aa634d698f35d3822100161ec3585b0236d100000e53e548cf71c82ac0e51454945ac5d8ab5b6ad9a58732f660373332e26094ba9f1bd778718ae182b554f29a638d2963062bde384f8ac95bcd41f9912a660b6914c7, 0x7541c0b88002e372c7245967d67edf5ca0e53d67ca919eea480681ca286094ba9f15c305a531658d616935864407c5fddbc4528851122a7541c121800450decba0f87528a8000c616aea514000b9370ed82298ca888002a4, 0xb30c708c3eb49111e242352e20027adf79f489949545490002e51694860000e51454945ac5d8ab5a1ca7c80d9eaa44724f75245c6e55be8b367ee5b3e48778d5129a164d298b585a4d619100a70d245dfddbc4528851122a, 0x4940000e51454945ac5d8a0e53e4411c0a66b79679843080000e51454945ac5d8ab5b6ac394f99ea2acb8cfa524302c9d039ee0f81fade59e174311403087016aaba1bd778615dc5723115f9c33d04eaf78e1b9490d9a587]
private def sub_c_0_3 : List Nat := [0xa28a928b58bb156b6f1a4f53433071a4d49e0028a2a4a2d62ec55adbc6a6871a4db3966efd503b2692927da832e1ba0db8846b0bed641a49e0012551454945ac5d8a5facd2dbd73b3e5b1d3a4f0015e98224d00161ac3afd, 0x3945152516b1762ad6dab9ea814f29b854416ca0a1d53e378f32d55b618528000bf57297ba4f0005c4394f50397de7d2929ee6100224a49e871a55fab94bdd0e00040a0728a5adb56a928b0729f26e0f205b5ac8710e000, 0x2e20728a2a4a2d62ec55adb573d40224a49ed29285e3544794de9e753e94e9995d5bc0f82ead843e87971a530000728a2a4a2d62ec55ad53438d4d8729f2a467bdab9ea701289fc43a80c87ae3598185298000e53e548cf7, 0x54945ac5d8ab5b6ac394f99ea5c50e2919ee94c411c0a665756f03e0c4b546f141544a6871a9b356604d49075a67056c1e74a85c400254bf572921aed2a76752a000694c5a9358644167579bbc1c4950000729f287148cf7, 0x54945ac5d8ab5b6ae9d52c962a0a5907e31800d48a8a44c5fea2a74001122c0d837dc97800526b0c881798e2778ecacea54000872c3253438002e50174a6002e50e1bdf45152516b176298e3503125b031c484380000e514, 0x3e2701528002e20728a2a4a2d62ec55adb561ca7ccf51b2208c21c09ef4ccaea9228eb781f4fa0c4b546f5dc282a894d0e35366acc09a95a670502ad83867b95ce0f5888712a31cb31664b643c8a2978aba744a800032065, 0xd42c15835f6ab8004f952259a7d2aa0015d689010020002c62b3552002c651b54e002c65d654c0000e51454945ac5d8a0e53e552cf7308010f8918380a940001ca28a928b58bb156b4a0a9a1c6a6c394f552441c02117, 0x9ac9c15c0000dc4c6d35d16f8568002a4a2d62d572b69ac01608d8356f12cac95a0f32cc02800b065f2d286e756bf6dbab70016b6d5aa40c619833c420fc1e585805abc014005adb562183c4c79aeabd5b00093729d382af, 0x8014002542e20728a2a4a2d62ec55adb561c806cf5bb85055129a1c6a6d52aa640a8d0eeaa73da944bdad63f818a8fad559017d54810588aaa7ba9228e41d252ae00aadafd5ca48656a088638121fa4e4a8570014004c6, 0x9ee79d6c21f43cb8cad00003945152516b1762ad6dab0e53e67a8823087027bd33524b7a7d0625aa378a0aa2534794f38e35b0a6cc08100000728a2a4a2d62ec55adb561ca7ca5400aa5c6f0e35aaa6830862bc6310f5882, 0x1642c80001ca28a928b58bb5b6ac394f500a0400215a3f81756f1d65ad4cc1f983378b767b8615240667d2034a094434dde00a0000e51454945ac5d8ab5b6ac394f99ea7029995d370b781f2050c578d6aaa23773e948a02, 0x1606c1bef49400281d93a4749af25257e11211aa1f0000728a2a4a2d62ed6dab0e53d50f4fa5243001f03f5bc188a02d5574378f40c2bb8afd0f00003945152516b1762ad68729f2a467b8b2282a5d4f8ae43c0015129a, 0x4a8aaae4aae57a8d61c3ffbc8aa80043c80961d5e80054945ac5d8ab5b166e5b4567cfed22a88b0aab80025454945ac5d8ab5afae2cdcb68acf922a888f961555000bdf729f5a5400140ec9a1f49511d1ac48b0b61df921f, 0x88eb9c0013f45f27d73000878af69359f870ec8972e200145152516b1762ad696c48acc557000039451525adb57458028c007eb7967d8b0c4b546f5dc0e53d41f292280ae86158a282b2cc74f99eea4681d9343c2ad0fa48, 0xb2111dde12d55c002c3d98638aa80000543c2acb881ca28a928b58bb156b6d58729f33d5490c0b2740e7b83e07ea456f05d0c4500e02d557437861141188aa88c21c55cb8832864490b9ec1a2081ec72cc21c001122932e6, 0x598a6c87aae22f3e46183e56019032a919ee03574b3eb0f6a2cc1a016cd42565a33ea6894621b8bb541d793d27a0017213d27a002c186e6a0fcac2ae900019032d8b555058acb1ca4cab831b2767d6955700081f60ed2ae7, 0x43c2acb881ca28a928b58bb156b6d5cf5bc6a68718c552ea6eee2cb0c23096606921eab88b93d56c18e08a4a0dd121f958527a0010e01ca28014394f554945ac5d8abc73ead6a9a18a38d4bddc5963083497115687ad5861, 0x39452d6dab54945ac58050e48727d13d3043796a8619f2a467ba97182b190ea050c4b58f6adbb1438d4d29e3ac4494f9710c81950f0ab34103ec3aaa8907c5250c100160c3744882e770ed4b1340000394f94393e948805, 0x87818d61000b5b6aedc86da1b2c43e8779653684c8819b8ab8002a310220400512af874ce9800bda510a20009eb3dcd02923b80026bca8a8822a53cd64b4680002a4a2d62ec52de3acb589483382e444bc975218b0888800, 0x878194322ea005751135c1042ea56f2ef0c4a496acfa94e3784c5dc2832b14d21b18ab2c108005502604c0009f35167ba915de002f6cf9039452d6dab5494583f0205b630148cfa5d40025418cb52b6c00243a4b49957448, 0x1631592b20000728a2a4a2d62ec55adb576e4b653aa584cd0d0de188b5430afb0017b67cd98bc90bc0e3700436e686d3aa58591c12ea34a0840058c706ba8005ed01a74e7a8ab4874969301ca28a928b58bb156b6d5c48, 0xbda2ae7a80d9f274d61319b4a5253eb3cb383ac10dbe752bee2443c0ca1913a5a9490a467bcd7950a483f4a71312b14605e9567f81080052529ed2d1454945ac5d8ab20730aa0cd250cf51a1a9bc6ac82f05e000ba02f05e, 0xa1a9d659154001522a8a84a0b422a025f3189d4000670cca928b58bb156b6d5cd795021aa225f61757a650063fc89a5585e9869d4aa00095740d4727693a17800243a4b79217d2603945152516b1762ad6dab76ac58712f2, 0x54945ac5d8aa4d0bef2525486086cfd9eb3adc1dfb19b36389790e7bda2ac06cf93a6552dc86d2d8bee86d3aa592c46c3e983a8d4785900420027ccf5a04a928b58bb156b6d5c4887892148a849ef4227f292a0a552d4899, 0xb276409f9382a8a4931cfa9e52bd48a8c9af2a139a684c5336802862a80012da6099a9cc00504aa92aa5228b4e698e64263001631b71540000858d0e2b400728a34f77eabace89769036af7dfab94035b85d01b40000e514, 0xe03adb11540000840e5141b56191034f55cd22e50171b4002dcd0d0db2c410b1a1c56800e514b5b6ad525161b560470d82b06d21dab7455c1f6cfd9eb3b6f578cb2bda264aa3e90ca368004f5b1762a9d245a5952286a35, 0x4c4988000e203945152516b176b6d5bea6e219432063b38fb9b697c15716223a6233218429add9620fed4c829681e531000039452d6dab5494582e81f5bd2c41f8981812ca6b0784c4002c3d851c5696ceb75b38d86f680d, 0x4ea0010d8539589d8000ab9f33d40e51454945b05c38808208ce0a83323100f5354ea000068709f23880e514b5b6ad525166e2d88630b57534cae0d30ba819420c388086642e9805bc172998c600167075b624c6002cfd9e, 0x4c6db455a2ab376f8630c600094ec3d85288034380e22a89893aa638b2dd4aa00001a1c0712634eadb53a80001a388382636ea4c4be4f99ea0728a2a4a2c2ac6359b450decc93a9b609d4328640c71622ba763328680fd2c, 0x634510068701c5680633bfb4b6f2cebb54c77e9ba5d018c00010b4f1b4c687114401b616c3a53690552e4dbc45231acfb717d4fdace0640c64c5b68ab88f03ccc8c60013e67a81ca28a928b082150664cc800288034380e2, 0x54945ac5d8ab5b6adbada875e8362c0634e89219e5a9522208544d7951144ce0c4bba1faf1d355aab740129ac1f4cc6f1d144c38c62ab902af6caa000042c68715a018d61adebbfb4b6f2ceb7476b672f7dca6e031800021, 0x690dd2cedbd6da2ae1e0642a89899e082150664ce0c47db4d53a02f04200032da09f33d6d6dab54945831bed27764d494fa522b6c3f07993729e63cd74e0988000e14402ae1e0640ca034d13b6b3b60ec15819f33d40e514, 0x34488070db641b0a0630009f23851043c490a46c1cf5b476645431c5104699f0b6150002d1dbaa2c1d28a5bfb573d48889916c7708d021150000a24f901b3d40e51454945810b1ab403886d07018c68ac08e1b0560d103b6, 0xba6002ba1d5bc7596b03f3da5d56eaa20c250490a971bcb8eef0e38a08d14f0a81b4266544d73b905da41970f2cf0540001c28821e5baa2c1d28a5bfb56034635839f33d5a52880ca1913a33e33f1d1130020061f86d000, 0x1bc38d6aa9e5341896f1d65ad4cc890c10c69d05433e82f60ced35015000002a1e1560728a2a4a2d62ec5072b0f6a1a80a81500005458115000102cf59f23851043c490a467ba928476ea8b074a2962edfdaba4b60c2e05b, 0x9ea38c62a97bb8504c12cb2bc86df31210000728a2a4a2d62ec5245b5a1c806d86b0ecfa2cda52623057830a26638d4b8da00167075b82182000394f94393e94880543c2acb881ca28a928b58bb156b6d5cf527a814c1297, 0xf3272542b82880011ade5b204f4001710c81ca7ca1c9f4a467bcf50ca0728a2a4a2c2a0f54ac519542c5d8a48b2d402a1eb5a18d130da6a160ac1b3eb5166155121534c28a08d452e368000729f2a2c0e51454945ac5d8a, 0xa28a928b58bb144d0b62343057794b954000ada634d64df27ec70799392a15c0da0005c4320650e53e50e4fa5220150f0ab039451525161507aa588da27a510aa5836a111e930a80010319f1972a80015b4c69ac9b6c858e, 0xa753de7acab5192b06d4bfb5b6ac0688cbc4c764e1492be1f99430b94e73134d5e1180003900d2621bad2c59b068727d00543c2ac0e51454945ac5d8ab5b6ada8319b0c305781545d27c4f59c00c445d6a9821bc5500001c, 0x9f4a467b80543c2acb881ca28a928b58bb156b6d580d9ea194320a89574e94628e958368aa33eb0e65ecc2aa6a0cf2929a211927c4906b9371343f0de9392a0bf9412bea0446b32118001540921240000e5140e53e67d291, 0xb07166d286e262d42025864a630620af01bc5b0c10a8000230394f94393e948cf700a8785581ca28a928b4f5aca236c1c590dc551a84049592c69328cb4d2adff93d11a002b2b3e32f72dffb3c0d6cae4f88d0001ca7ca1c, 0x230394f94393e948cf700a8785597103945152516b1762ad6dab11a1f64d8a867d61ccbaaa6a0cf2c08e188237aee14130430c5382c0d2fe48b88c0000728a5adb565c44687d1181c90e4fa00a87855aa4a2d62ec500d, 0x207027bd33524b78312d51bc5054d0e353641c109dc11626663c9c94f3592d010000084778210001ca7a805118390c24fa9eea48028002e20728a5adb561ca7ca1c9f4a44462b611a1f83ccc79aeabc460009392a15c08d, 0x16b6d58991144da5008711400152516b176b6d5ade0c4b546f58a0ba7028688fb736a417ae28fb7bc46000039452d6dab0e53d67b9dc52426445ca79ad31e4e25a1040000281ca28a928b58bb156b6d58729f33d441184, 0x1516a0cbc231b5162db20d8502a0005baa2c1d28a5bfb5768c17bed6e89182e0d152e944a0aa23bb4a42e9805bc7581f9611803646d000b736fed5dbaa2cfba0782f29a9182e42330016e948a800022a594adb52a425708a, 0x9f22f1d7339b8f7f502a340b77782ea4d5ad244ada5b1c8000544f55253dec9db9b754583a5bfb56882c14f901b6a0cbd9818d162d182f1b4fb5ba3ae1a371d4ba513ba505510da0013d5494f7b276e4069a244160870cf9, 0xdd6042d85b0016e6dd5160e9452d4dbfb5760a7ccf5bef3e92408f5253dc540da7dd6641794d48c170720ab23816e9485b0014583a5140ba6016f1d66ec3648e11c000034634f5524bbe7bdbfb5628edd5160e945110525, 0x7caeaef2b938637aee0c257f40ec9df7156230451230b76a4458a89632893605b001452d6dab0fa7249d0a80000728a5ad54945ac5d8ab56b78312d51bc5054d05d3801ca7acfa5257dc9b5b905f1f5240cc72f6192f448, 0x203667d0c007eb78312d59eaa48a003e5757795c9c31bd770612bf0ba312c98abb141f89f13a284386e52435ceb99243ff80865c4500003945152516b176b6d58101b21ca7c80504220948cfa1800fd6f0625ab3d549140, 0xbb93d41f292280ae8612cb418986ef2b9386afe81d9301b6a44ccb20fc48c9f13a963729219531189b2cec627936846d000b5972af7da4bf4dc2d1dc3b607d63288c0001ca7c80504220948df74c20728a2a4a2d62ed6dab, 0x4c296c6d08a6162484c6149b957c429d06a62480030ba0764e8a5adb57590724b2abe21e50092127348429d06a624800561ac4390000729f2014108825237dc0e51454945ac5d8ab5b6ac080d99f43001fade0c4b546f141, 0xb6000028729f33d4108825233e949593a0616c4509261757ab00d90420030a0e4ac83640001ca28a928b58bb5b6ac080d90e53e402821104a467d0c007eb78312d59eaa48a003e5757795c9c31bd770612bf5df40ec9df7, 0x1c60f81faba560a6f079b18a3058720da00172ccbcf59f292148cf75256ea8b074a296fed5899b5329e6b27466622e63c9c4b43900025487836800585b0efc84900032f72c3733367816c45000b5b6ad5b4d611a2643ccd7, 0xe53d5494fa0420728a2a4a2d62ec55adb56248f89eb3801888bad530437849000039451525160e53d4a381012436925448124000394f99eaa4a7d2910394515251628e08408005b1762ad6dab1b51406f5dc282a68618a7, 0xb72a928b58bb156b6d5ace3f84a4191c00c4fc88bad540a378a0aa23da76e288da0000728a0050201ca7aa929f33e948882114a928b14704362ec55adb5624a0b0043e27ace00622ba45d6aac81bc4808797b5a377849000, 0x9f33d681caba74a48a3a8cb736a67d092522a384c0829e422a0b8da1c8fc8178320b87016e911030060005785ca0600c0000e53e67d29103945152516b1762ad6dab3e27ace006222eb55028de2f250628aa23b6390005a9, 0xa2d62ed6dab07eb78312d5041530541428f90f2c28200000728a2a4a2d62ed6dab1800fd6f0625aa3782e80454a46d640da0000728a2a4a2d62ed6dab0e4b74600620087ac600000420400281ca28a928b58bb156b6d5872, 0x4a88c41030bac02145443c1c9614100004a8af5f95cb1c8002dc86d9b42a00001ca296b6d588554945ac5d8a020084394f99eea467d0c007eb78312d51bc5054d0e3bb80fa7a940574ae4611c357ed4ce80850004ea8a2a4, 0x55029853000b5b6ac4ca6d95135ea20a800126e53a6d10a0001081000a0728a2a4a2d62ec55adb561ca7ccf59eebbd48df79f43001f03f5bc174311c05aa37aee141544a68718da1565015d2b918470ceeabf23087d2422c, 0x3e27ac601c0a3e1888bad554c8146f2a7bb817d1a2a9bbc3a47f8c2040002bd3061840013401ca28a928b58bb148b0394f99f4a46d6dab3e27ace0062a6645d6aacf40a378bc941896a88e68c000092a23d23bc8fc055800, 0x5253e67d2911042295251628f62ed6dab124fc8192dd2ba1882e1111500001081000a0728a2a4a2d62ec55adb561ca7ccf51b2081491479f4a44428a89ac24adc86d48a8d686d2c3972c54587d4b33ca79cdd518299160ab, 0x28252102a973da3521b9853a668afd0c0184002dd5160e9452dfdab1332a26b9dc690d3c3c8c00001ca7aa929f40728a2a4a2d62ec55adb574ccaeade07c1896a8de28229d582d13622ac0001ca28014080729ea06010593, 0x43a8696f1d65ac0fcc1add0a830a3c2297f71d0be0c20000140e514b5b6ad52516b161756f03f5ba1516b1d60e53e4545b9a5886a7a81804164d494fa43aa444cca8b1491545caf0db3ca8681000808406d99b0a4854d5e3, 0x98e9c88a8c352f778348ba468520b00da14c002bd3251b40000e51454945ac5d8a0e53e6ee14118630c000729f33d40c020b26a4a7d29100a0728a5adb56266542a4a2d62ec50a848b6e69628b95f35d2d8101042280685d, 0x380188ae9175aab206f12021e5ed68dde14c000394f99ea060105935253e9488210200140e51454945ac5d8ab5b6ac020a8b721b522d0da592c6c828b9e52bd460ab0b87002e8c25bc75a53cd63973cc1f87d4b229a6ea68, 0x54945ac5d8a3f87028faa654e17d54dadb564a4312d51bd7711a0729ea060105935253e8c10059f2a444101094e24adc86da1b2c43e8e949ebfda442f124000394f5030082c9a920420728a2a4a2d62ec55adb56298f89eb, 0xb26a4a7d29100a0728a5adb5608552516b17628531fc38045c490999504a4312c85aa378acace064260a0a9a07e38c8cab919060862202020208455b948b4369628b3fb3ca57a1b1d51e2dbb8130b67c5580014c8140e514, 0xb3c0140057a726308005efb94fd45d000b0236c55800039452d6aa4a2d62ec55ab14c4a4312d51bc505511fc3801ca7ccf5030082c9a929f4a44a382100a45d029ed12426455c51a4d61910253180248000729f33d40c020, 0xb1762ad6dab0e53e406cf5042060105935253e948882114299671fc2520f81f9c00c4b546f14153438c49004150608538c5b721b522933574b329601551657a794af2436dc2aca80123a8190ab17430291d2685e74c613b6, 0xae166ee8c45ab78c6f29abb8315658150013e67a8590ae0d01b2e00200000e51454945ac5dadb561ca7a81000a8780215a3f81756f1d65ad4cc1f983378b767b8615240667d2034a094434dde00a0000800503945152516, 0x8d8080000058b4060000057aa0400001c0e54527acf95496b68b5abb176280289f1461642b8109ef3e8625dd380056f1ad55ba0115129a1bc0f871ddc536afcd59813527b969ad838201400074a296b6d5d8bb157b67ccf5, 0xa8c3d87b0005b95b0c00015229609b1740005393b1500028b2a4a2829c00585b516facdcf99ea16450d459cf40c492f66301e8530000ae1e83d0001056d0490000e820800057140164005abb5415c000057ae08400005, 0x16dadf59b9eaff27c80db3a042d05a11c41c2d137003008010dbdb9b60514da8704e56c28a62b866c540c2187436962ea34a2980013929a30c005beb36bd97a3181743004687b0f3642c70c20005b83c8790005b83d87b, 0x2225927d4f72392ae9d28c51c486791360003fcbc1210003549a2342380007f96c222002c55afb576b68a0ff0000162e0e90016dadf59b01a2986d010b78082d18e4b6f6a1b88a6000016388e40016facdda0b43741b80da, 0x2805080016eb52500001393404f80016e14c4ec002a4b5b6ae995c194f26e4e4a84e0298005b6b7d66e7abfc9f229ad25acb86dc2d0d23b4639074d81b78086cc37126c16450d459cf64c263175ea1e83d0009f33d4ae19b, 0xb265217b314110550000080f5726f7d9eb6d6facdcf901b3d6c2d99b46082d25acb876c010da5292749ba3af1d65b4a105914339e81d93290c557a8882840002bdc0290002f7d9eb7d66e7ccf52b866c9daf862abd45d13e, 0x629694a493e6ea500758ba5dc508005b60101eae49421c8552d407a0001eae4defb3d6dadf59b9f20367a8e4b6f70c105a1a46042d29496ea3acaa15c3364ed7b2ee6282e89f1402a8002f7d9eb7d66e7ccf50b228673d03, 0x2b4002dedcd72a550005b6b7d66ecf5efb924eca1585b3368d8a820b496b17a93e2840009f15428056a4e4c7a1b2ca6b25a27c000b71391325680016e1165500013bb937becf5b6b7d66c725b7b5170c6daf604168691baa, 0x1c96ded43712c00000400d1e93d4ae4f933650adb5beb36ff2c0dbc452550addc3b603a4af3f66e2fd4b690bb0c4d9d7960001442bc10b216002c3d98756578005bcb036dadf59b2b4dc2d0d2375456c005bcb03792d03aa, 0x210508005b6b7d66c040f49eaff27c80d2b866ca1160b0b666d1961030080ad15bb036f114bf3b7b0bee6bab052dced407015030861d0da58ba8d28c20016facdda4b58dc0b08000100347a4f52b93e4cd942b6d6facd960, 0xb0b666d1b15040222d25ac5ea600005b6b7c5d4c05a32c2080ba8002eafd4725a8300002c0dbc2eafd6d415e2ea002d19717e65d400585b33682f25bcb020a4b880001c508b0000b576fec558ba2d6b68a2445323954e298, 0xb937becf020b4348dd3180001682d25e4b3d7bdd30c20000207a4f99eb66edf5b60f43082c8a19cf3ea81d939ee580bad9ebdf724a41801c96ded45c31b6fec10181b4b685d507a00001691de441cfcce95c92f91b0c0800, 0x300834c117c17a30ae4cf57f93e6d65c36e968691da31d2612143a72e82d6cc37b26c16450d93098c517c98526c0002bdb230a002c35876ea6100011e324ea4c1000a215dc8f11e001726f7d9e30170c72585b32e9cc0000, 0x2b866c541cc186c557d1da26c0002d8c05e82345d07b0f363ac81da0005b82d85b0000227cd0da59640f012d40a73000599b516de7ccf50b22868189262abe8c299f0010a1d39d31c4e98cc800b0a610c2000bde036cf0f4, 0x118780000058c87f4005b7b5170ced5a1a4768cf03a66e37e8f0000b9567dd31e00000162f9da0000162a99f0001e8040f49eaff27c80db3d7bee48c23002f4be20d26c610ccdb7b50dd6ccda36e806217dcd74c1c1db19f, 0x4629280058cbfc8c40021c2496490ea4443c87d16000418a650f80043486c72a1e0000394c21d000868921240008690da2b4380028b074436002c55bfb576a90d00041849507000b5b6aed520c000780fed85b3368dd39da, 0x7f867e7c9fdb0b666d19dab496b2d808c7e6dc21459c344eacbe3740b2570cda2c5f2c609f24d0005b910a2c0013e67a859142839164fa9ef7512260819287d2524d49eac0d60590000394e24f0002087024d0008690da0c, 0xb81e80000801b3d5fe0f40f44d8cf9e0b3f67526db7b5170ced5a1a4768cfa8ab6e2fd5fb3aabf56702c90b4a05702c8002f93e67a95c3368b18bafa27c570005a8b6e8aacfbf66e24c6ce3754a0000068f43c1676cfcf5, 0x5ba9a00007a40a3d0ae19b536934044f99eaa44de9729ee6a569a034a85ed341bd000989672680016bed5dada289880013907c95000136544934000ff14e38ccd80026ca68ae000b5b4509b0001ff78c7a0000113e4b79b8, 0x2b8b6c000ff198af4000ff24c498005a315748ed0cf59eea49163175f44f95b0000113d4decfa5253dd3b29054aaa8de2ae000a8d6f2aa000a8d6b2a5000a928a2a30005b89c862520001342753769d8002625aa9d400262, 0x3eb68ed0d9db3d3e55b1fd8cb6c1068103e2b88dc11840aad8000ff380b880000d3eb68e91da1b3b67acfcf99eb6ded45c3156dc5fb3aabf56709890b4a0ad948cfabeea4a81d935b6faa0d23556c00053a3546a000932bd, 0x2babf00016ea66bec0007a40a3d0ae19b5360227c85c5c469573d5054aaa8d31bc9eeba40016e0bab9c000089f27c5711b823081573000010036d1d9e3eaadacd954b6d686cecf902056c721f15c46e08c2055c60000400d, 0x490920000ff0d81b0002e3b4802006da3b3c7d55b59b2a96dad0d9db3e16573021b30fd83d2051e8445f51225d2bed7e2aa5cea40ce275a6c6ee9bcfa5fe2c980af2376000539392a2c04001361642c80058c6fabfc002a3, 0x25c4b8000a725c4b80059eb3f68d5b59b3776ded43713760015b5b6b3768eced9eb3e0227a9bb1c9604af371b0cead719112c847281caba74a49461219f53c9471bb001674725812bd67acfcf97d43a60f86c490b8c000ff, 0x6eeced9eb3e164044f99eb6dee1b71b37670ed2e60f48147a15c25c040be3755c6a44594f75e2a491612e00166e7acfabeea495ed03b2714df52355c6000ae19b52f66ced2e6b380227a8e26da2ca7d5f7524af6c9c53, 0x3fa392db07a00002006d9fb3c6ed74b71b7adc0cc3f6452478c95e4b4d682d258625d6757307a37a04102a0d75e445f53ee4901e80012e37767acf8089eb66cfe87a40a3d0ae1bd9f57dd71a9257b69281d937d4fa51aae9, 0x5228b17cb1827c6d8004f9a0764e7b9b652339cdb000b3d67efd2db7d306d1a9b6001676cf00801a1eac3da8b304badb20d3fb194db11e75e1e800021756b9ac08e425c000ddd9eb3e0200692e5d2dc6deb70330fd91487a, 0x52564e7b8a8523079f4a480520027ccfa0d8a440c07b1501ec000c011a1ec3cd90b1c1ec0050da58ba8d29bd001676cf1b6b6c585d5820b026d80059db3d67e7c80d9ea76ad25acb60231b8428b38689d597c6e86d9494fa, 0xb423883817c6ea611db3a70f42a0ad593186a497d3150f61e8000a8398568005ac85f3e5f68188341b12407a000ab8044f901b3d6cfd9eb3a6ec3d585b326dadbda8b8676acddb6041604ad15b85f744149bd186bd98c07b, 0x258570680001fe4b0960001fe34068000b9b6b2dedd1b0f6a2cc36223cdcef7dc974e1eedb5a30402a0000050f61ec0057b5cb5fabbd128e2825d3c643641ec005ac85f6f414aae0100367adfab37672e75b13c0e98c05c9, 0x5f6a48a3cfa2b4a4454000547218ad00014e51ca380001b742e6dac85f6f67ccf526242db1598b32bd8deb711577bee4ba6b6d4c1d513d5253e89da9127a002deb751576b217d035de3420f3ee2584f4000a727a4b0000d0, 0x9f43a48896423848655a8c51d3c89e8009f340e7b9645235cdf724815000014aae0100343d5d015173c3d00001b736d642fb7b3e67add01504c48593d6c5662cc9bd6e22aedc940bdf725f73a66eb6d8723aa03e341712ef, 0x2c26ec0015a01b3d4f0180bdf724610bd2f8834c2374a4768dd35c3850e9cba0b5b30e085414727a3a69d16416a00006cf5b956fa2cdcb3c0602e48c217a611ba523b46e99badc374e2a0a393d1d34e8b215a0013d549147, 0x1e8570cda971a1606de5c92b770caf371b0c4b8b218983e9205a80014e624c48001c96ded45c3156eaad29496ea98c681117dc340005b6376082d25c3398392c2d99757695ba0d07db07d1aa0900160ac1b74398002e495b, 0x6ba2c8ad0000f40a4044f99eb3dd48cfa16a814b79e40b8a957dae75203416427535a7a07a2a925c2c16235d2cc2d4000a7bb84b8000a71bc3d0002a359e340002ae0f4020148b5a0764d77a09b4748e7ccf75236d8ad00d, 0x52e3d15f19b3d09d463acf5a22d40016e4c4b4568800b1977d688000113e54babe3367a0b82cf5a26a15505c5f6af8001394c4b456880026ca796780014f778f40001fe29ca09ad000570cda975361e8148089eaa4883cfa, 0x9f4a449daf562a4f89e8003c0602e48bd2f8dd063800b37670f0180b925f1ba0b50001e814aae0100367a8b5bf566ece5ceb62780c05c92f8611ba523b46e99badc374e2a0a393d1d34e8b20a80000227a8b552456a7d1ad, 0x1513e89ea91b0c4ed7633327c4f4000089eaa493b4f7520a95551bc150000715a1b40748105a5b86eac725850f40000400d9eaab81487a151682d08e216a31edb0da376082e18e4b0a4f549503b26bbd048290017bedf4f9, 0x300fe4be13d0000a4044f95cc2a2e24fa164a44d6cf752ea7c5727600038ad0da00520227c80d27a31d730a82b53eadba91b893dc591ad52ea7c5713d000015e515a00038ad0da0052164044f901b66edf5b61b46ece607a, 0x6d02f54f800052164044f9b403889ed9fb3b689730a89f4a445908ab6f6f4108bd2f8e209e8006dabcece13e702228450002dc228450000113e548cf71646b54ba9f15c2c8000e2b436801480801a4f6dedd0b369d8f05c9, 0xb6c5d6e4820b46fec55da5754ab8000290100367ad86b6f6f54f8b29f4a4854503b26bbd572beb6c5d504dc9b463914f8003c0e9ef7abe001678db1753fb68d57000b7b6189e829008b994fd9db8ad76fd29f0016f6db821, 0x5202006cf50082ca7d292a0764d77a09b3f678baab63b4fced2209000b6d04a09000826c2d875d36d8ba8e4b92824001e0b92601fd97c5d20015f5b62eb724725a3412082d620900170cc0aae3c0e9af7adb00170cc0da8, 0xb9ee0504d9b0b600002bc7412001aed9cb9cda1c45a522c0008b59fb3a16edeb68b382f5be010b4816c0059db3ebf455b8127d6718bb8c0b76999985b0000a42c8089f2a7d04ae61509da7d59fb3aa445908a1140014f93d, 0x164001062a11500010dd15114001065170b60000400d9ea0a49e88ab316642d804b90050592e97e53eadb175525726818e42c8ab8148005d00500a000115666cc13d052164044f95cc2a27d29116416c2d8000b645adedac, 0x7ab7161acd0b94582c2e0c08a714c0b3363818a1a075a4b2b03ab60000a4044f91646e08c20553e00106217164000044f55253dc14cf9164814f20a827a9d85821d160000072a04ec0010d21b2864f4000290b6228588a8, 0x113d5494f75b62cd032060000227aa929ee0a67c9e43702a02e2db27b7ed031ba43ab997521e586c09822da5c381cdc000418a758200001c73981000104b7175000104b357300001cad96d800b576b68a5bfb1562c4d2df, 0x15eecb0f0000144130c61c002bd48b6180010d6006140002b860612000148b000881970b070113e67aa929eea46fb859b376f8222f75ee0002b844088001832df60e002dfdabb54c1800057bb0b84000293708142da1e, 0x3d293d755fb630ac94fcf952364c2c997b51662e586e2b48e465d9e0ca0a8483f41960002b8cb196002c652bbb4b669ad36036c61652bb190c600058c3634dd6cab103603d5fb18000c19683140002096a31100086b03310, 0x630b48bd19ca6d4dd592d931ab2487ab101eb167ca91bef40c2cd9fb3c490a32390cb4d1fba0e1e2e04c6800b18ac5588000522c0022065c2c1d848089eaa49852f761c6e102b0f3394da9b85b43c875883116293dc450a8, 0x5c2c1d848089eaa49852f761ca7c8b18d1c5710ad5b722c000148b000881970b07612a7c044f5614a498718d22c826d61160000a4580043708142da1e43ac40450a840cb858a0089eaa4a7b9bc60ec25755fb61ec44f4a4f]
private def sub_c_0_4 : List Nat := [0x5233dc148043bec1d84aea6226e4dc000418458c6800a281d28b5bab1495472a08a2e8148b000052164044f5524bbc5800453e81970b075ee32c8b585b320c17eab767d6dc2515a043674658000ae128250000522c002206, 0xa281d28b5bab14a46f6cf748491e9d52c9b535945a3395f31d38a388770e03aa083ce8156a195a2eb0d360e08e079c001d216cfadfa8632e2fbcb88003be782e48c2300fe4be1df00167ecf3f33b5690ef8000113e465cfa, 0x3a5692f20b6008cf99a171b937bc613fb8d8fbeccd85bda198338632793de0229214d4503a5aaa2d6aedd5c0b1479e6bca84675126b2378701d48b298c0c50d4caa166031402000b1831462800556589568bb18ab0062800, 0x3fb6783a8005d367ecf3f50ea002df5b62ea052e4da0b421e9fcd83028002db175b92392dbaae028000044f91973e948cf7052c2575311372268dc0140b2036c2d99b460c0efdbeb6c5d4025c9b07694103abb8601000291, 0x16c000148089f33d465cfa31aa450ecf76204f50f8a83700100a3073ca2ed7087540a1e9288f90080004111f0f40002b83d0ea001832d7028000044f91973e948cf705203584aea6226e4020140ea01000075b0f6a2cc2be, 0x362b48dd0bb0f42bc08a5118a4182c80db3d7bee48c23002f4be20d736612dbdbd0f6666140c71c474cb8af20981ec0057a7665c40017621a814b100043432c8b000596b33030cb000868bb8c5001442bc011022001060b4, 0x604458b11060b20343d9e03fb67ecedb7b5170db89dab39684fab9b6dabc4083f62e25f0d2b8fa585603d8000ae0a0b88000113d414b070eaba961cf9008b842e16f40a16d0f21d620afc0a08a1507145b2e648d4a703a4f, 0x20c16406b94b6f6f472392b036f11495bb42579fb5a46babc8d31a505d541c014605c0002b82e05c000044f5052c1c3aaea5873e4022e10b85bd0285b43c875882bf028228541c516cb9923529c0e93cd8ad23742ec3d0af, 0x6c2080ac0e228c0b8005a3a473e4068e4b6f6a2e18ab37aea860da56ea5180007bb6d6facd8089ea0a5838755d4b0e7c8045c2170b7a050b68790eb1057e050450a838a2d973246a5381d279b15a46e85d87a15ec088b162, 0x22c002ccd85010034b690b75e518000089ea0a5838755d4b0e7c8045c2170b7a050b68790eb1057e050450a838a2d973246a5381d279b15a46e85d87a15ec088b16220c1643dd9bb7d6d81759eb92bb472148b6f6a2e1b85, 0xb7d66c175a3b320227aa929f40a5838755d4b0e7c8045c2170b7a050b68790eb1057e050450a838a2d973246a5381d279b15a46e85d87a15ec088b16220c16406d9eb92bb5b08202914c2dbdbdb496c1c039928c84875b87, 0x2bc000175a3b33614044f5052c1c3aaea5873e4022e10b85bd0285b43c875882bf028228541c516cb9923529c0e93cd8ad23742ec3d0af20c16406d9bb7d6d88b3922c36f6e68205e7606de229756dced401f37a458005b6, 0xb47666c28089ea0a5838755d4b0e7c8045c2170b7a050b68790eb1057e050450a838a2d973246a5381d279b15a46e85d87a15e045288c520c164069e03b5676d65c3b60231c9021851670631e26dabc5b40460e0f01f28f1, 0x4362b4170000113d414b070eaba961cf9008b842e16f40a16d0f21d620afc0a08a1507145b2e648d4a703a4f362b48dd0bb0f42bc08a5118a4182c80d05d616cc9162bd67af796d57d6dc492f3022002bd3b72da0008b02e, 0xb58491c90c941d7501100010461c568000f7666c28089f20467ba91bef40e7a82960e1d5752c3008b842e16f40a16d0f21d620afc0a08a1507145b2e648d4a703a4f362b48dd00db3d7bc112be62a248110000ae08811000, 0x620050450a81761ea7a8755d4b0d5f8af20c166cc821b6e2497987b0000a40401105d3d5838755d4b0e7c8045c2170b7a050b68790eb1057e050450a838a2d973246a5381d279b15a46e85d87a15e0343dda3044780ed0ad, 0x60e1d5752c39f20117085c2de8142da1e43ac415f8141142a0e28b65cc91a94e0749e6c5691ba1761e8579060f6e52dbdbd1c8085c95812b65c471523098c5c3d8000456d808d030520227c80460eb842e16f40a16d0f21d, 0xb361eecf1485da04400022b360227a82960e1d5752c39f20117085c2de8142da1e43ac415f8141142a0e28b65cc91a94e0749e6c5691ba1761e85790601a1eece8da6bb6f5b0b94b321ec00022b6d66c040115df64e7a829, 0x58a798568000520444d2e104487d0f24f150c25755fb622010044f99ea6e67ba913788c27d07b00086b02822000010148590113e67a81460eb843a85c5d45bd61a050b62288321e1508745db100f4afc578119eea46fb822, 0x1e002b85672b60000291622c002bd3ce22c0010de0116000014811134b84110a843ec5184b110080227c8b01633ea7b9a82e02b9588af0000a40889a5c20890fa1e43ac4127b14612c44020089f33d4844fa5225c884cf7, 0x5d57ed8799c6220102ccf99eaa44580b13c93eafba055247a4d6108a6d40ec9aef22cc396cab0a6e3642512021ebc55e2b12929f45d8c801eea5652c53c6530a53d34389847530b5db58032a0f2b61ceb54a0ad75c9364b1, 0x2125c27c9a85622b83987b01a780c017c17a309750594136b05aaf2054d7ec81f816155c39800a1a408580000e638904b5db581cc003612b56dc398000100343d9e03008345edef0520444d2e104487d0f21d62093c54309, 0x5c20890fa1e43ac418a3096220102c8089f20367a9e0b92308c00bd01f3dd491703cd3e8b91a858aac4848ae0e7684710c7b7ae6d7983001e000044f501f3dd494fa0520444d2e16280101121f43c87588309622798b92c5, 0x5da0a40889a5c20890fa1e43ac4184b110113d67c844beea467b9e657e106b83140086a0b82b15d46e6db5beb0b666d1b61770082dbdbd1e2356d22ff398e669d41fb1c2b85700043633c570004377a8398000f60a40889a, 0xb937bc2cd9b5da0a40889a5c20890fa1e43ac4184b110113d67c844beea467b9e657e1058a0043505c158aea3721cedb5be01a2b8725b7b5170db0b9b04038860d236baed0cc0ee1a42c457000104c2058800b937bc2cd9b, 0x86a2db5be49f7ec06defb922b91a07a5603200dac92402d52d4d7185694a48ee22d616ccb6176d6dc951a283e0080021b1ae4a8000e4b6f6a1b090e7dc4c88b000b18438870004344a87700000af686100000b1d45a800, 0x1e000578ad01e0080100005204584b115d4164044f901b66d76844beea467b9b9004369aedbd6c2e52cc802000166cdaed0520444d2e104487d0f21d620c25888089eb3e4225f75233dcf32bf0835c0018025d46e549314, 0xb3a2b4078e20205842c8afb58bc81509a6bf642b8368b0548ecdae104487d0f21d620c44044f99eaa48f34fa57ea4426bbe1541044681b4b206c0000e60a06c005b6b3600aced9e15e2b43d8290222682c821b6ee5179830, 0x541299302a00003c0159db3d67c578ad0f60100400db5970ed83683fa5180dd9c1d6dcc0d800b33614c911e75e06c00002b3b678578ad05204584aea0b36d8078e20216b0b0af205406ec980f0000a408b095d400acf5b6, 0xb0a0c06336d5e30a0570473c24a9e0cabae6a08924a70420010633015c00007802b3b678578ad0f604414859010bbc155a11c476ad65c3724086ce04a5e20a8000085df64c07802b3b6785687b05204584aea0b206ced010, 0xafb5f2bad7eaf75dee88e61da3b1bdb753e43080021b4348cc5a800b18e34570000113e67a82a5253e9488290222697082243e8790eb10612c44f32bf01e00aced9e15e2b43d85901b684711dab5970ed808c7247f410d9c, 0x520444d2e104487d0f21d620c25888089ea0a8f32bf0b22bc5eaf108e1283d80fb3c76ad19fdb6ee6c11aea048018038b501b6a0be368184662918ab77c010b827a1b439803000105034730004343186d0005d08fc63000, 0x22c244d2ea622b858a02243e8790eb100f62b457802b3f67ace80f054a48f34fa57ea44d4021036768085a317a5f0feaf1b6f6a025047736090118ae00e01a4dd442492a3058c20040010da4218400010802b3a2b40d810, 0x2d92192f43c0aa01807a81022002d5514b5b6bec500f022ce17b0cc01e0003286497f541460110016aa8a5adb5f6294589b95ed1da5a2626218d9f80f0013e67aa746974b04d806000efddad9d008000044f59f216414804, 0xa4a90ce9b7e0096decc96c90a97a1e05400c03d0b006000016d55149f227e7bcf57f803552516b5b6bec503e07eb782e862380b541a0de282a894d0e35366acd49075a659c80b8a38348e9342fa4a90ce9a056fd6dc02599, 0xc70807806000014fa00f3df70c0780000a604fa00f000016d55149f227e7bcf57f93e806aa4a2d6b6d7d8a022b756715d0c21882e1c05bc7596b1a8306a780c8e306ca5d4da51bb850483acb54459c80b8a3bb48e9342f, 0x424960e03a05351c108001c56645e97c6e9679b859d0dec65109257d382e2b5f40b54b0990290005f05edad4436ad7cafa34022c4ccc794f3592d021000ea1d659d03600002d26a4a90c5c0110016aa8a4f59f33e84fcf7, 0x13a1642c800b3d67df4e0b47016400101b036f01d15307c0021242eb6c0e8005a8b6e5f05eca89388857cafa1160a800581b79666c2bbf05200004072b8709217d23bc94940d8bd2f8dd2933a8b3aefc80d9e6e012ed45b7, 0xb25655068bdb6d726de5814520a632a22b6e0aa17bbc07c3880e0726db4527d2a44434598c81502a002c0dc9b6d70c155140384041f523486dc02c82a000165d405900170e4e4a855f674bec24a4cefecc82aa281d2d5516, 0x75a5387102a75c5540edb7b3cdc4198319dc0f800005b0c8812983a0540000289f20259e93525486044025b7b32dec988f8216086e4d9e6eaea2ce0a65ecbb80f89ba580a400005b6e5f4809676e366c10a5003605410800, 0x316a7857000b47685fb0bf15a000029670b2ebac2a204a6dec4590bb6d66dd6362b3a298000080e509ec2d264400ead807b20a1a9d4465b3c22c000080e4e28fa1030f6000029012cf664710bf6e3196cd85900001480967, 0xa073bc57029000014b3dc30222bac2d8644094dbd88b2176dacdbac72b6745fb621c42b800005b86046d85aaa28a902ead620259e8b5adb5f62a11bae1796647116c2fc2fd028ad6e27b4ba1645452aca093751ca5e1b8e3, 0x198002ca8afb282bc00565acd522a3d39a77656a0d72ae350ab48af000014031b720b6aa8a2a4a2d6b6d7d8a0de27c1a05c3807f02eade3acb581f9835ba1840c8364c81a87b82907d70ed80a6b0ceba119642d94e8bc11c, 0xbca4c6cf59d80903db8bbf29b6097b2f00c63300000501e6dc1e10520259c350f71982987c5b07045386600000a5f480967b5545152516b0d6f5d70bc847664715e52fceb45fbff15a546d8465262bd6db40c0c70c57cd82, 0x22012dbd991c4dec988f821638ecdd9c75206dba59e0420e16f05d3805ac118489c0084000052fa404b3b70b3cea06f530a652e4718005ecbaee98de000014079b71ee0f0829012ce332e1db775a53a1082a1c41c1c1362, 0xc08481dfab360e1c514e05370c5788b07000002dfa00c08481d9b75167880967a4749a9281100970eccc5f0522bc351007ec0e00000500d6aa8a2a4b5f6280790536e59cbe829a8f5205786a1ee33291d2685f495219d3, 0xa074e8571789de08400547a903301080000a018109032025f41c0eba4749a17d25486045b8004b876dee4d9e1c4ea071db60531b00300000a0e00302120612c809677140a45786a1ee40056b822fd61adb8e275c3ac00005, 0x145ae08749774504f8380015eebc193348fec1480000a01851a649ea12c7b9012cf6aa8a0a454945ad6dafb14e281b86a5bab38ae8610c4170e02de3acb58c181907d70ed80a6b0ceb87117e15a4001086f8465b0b211c, 0xa2d6b6d7d8aa4749a17d25486045b8004b6f726cf5991c4e09d402906eb756715d0c2188e02de3acb58c181907c378b9d2f052001325b770442ecf0385ecbb80f89ba580f800038a5e0e000038b7562ad7dab1417025e038, 0xc47016f1d65ac60c0c8275f407c2a50daa60fa589cbaae1a41e41c042000648d80d21a40053aa04202cb03e07c002a450d526a0e844a8318a02a04b207c000138259c409c0000500c28d324f50963dcbe9012cf6aa8a2a4, 0x1422827bcfa28403d0b83404e0008290301e084000061473d41090520603c0300000b6aa8a00614828d52516b5b6bec51672fa12c10d23a4d0be92a430220a4025c3b6f66ece0e2036ea07397cb3cdd22f8375bab38ae861, 0x94d3bd374149d2240690695ea19697a56808dc0e55a37f0dc46b8690017e864a560d200002a642ce075bd9315f4dd41286200001532599b0a5480e81d000016c10bd19b0801b80012a25a7782900001ad5dada280867acf9, 0xaf14480b016000016d5dada2940c148420969907bdbfb1562d6f83d5b8b0d66ad72fa404b3d16532a845a0e51c07b4e2a982ee817035297d0628098370c561adb8f1278044348e22005f85686900162ac58e09cf40ec9d16, 0x15a13098af55f36c80b00000b6085ebac8404a03480000b6aed6d14a060a42104b4c83dedfd8ab16b7c1eacd5af458d8869a2a50effa05530a800b60456a2003158217aeb21012802c00002d86b6e3cc9e4239de47040000, 0x1c44c89aca69aa5f9d68bfa1b4b2a9cb236a2b6d83f83f755cba4367ff0287828d39420040000af51104000000a12d320f72fa404b3dabb7f62ac5d16b5b452c9d030840a40b29c4621a431586b6f6f49e0111c42f0bf3ad, 0x57eb294caa1388380f6ad940b81c0988013e07455b7b2620de7182817b671d62f66e3676f78387500e0002fa6ea0a01400006e1881b80012b3be0c06d13e000029ed40a990be9012cf62ac5d16b0d6dc08c2375c3546bd99, 0x532a84701ed40a04c4f81d06e2adbdcdf9c64c4a50287582f45180000a01ad5dbfb1562e8b2521d009c259012cf6b68a0a00689182e09a5aeb7c1eadc59a944e72c356c0d9320f70d40587d29c5302ccbb9aac0c50d03be8, 0x5329a6af2dc1ca3f985dfb5389395e1fb31c81d862d2b366c5c123620028c005473282900000500c3a01c0af0d409c258f7b576fec558ba2c948b3dada282881aadc59ab0c302d75bf7602e2b64a23e94e298355818a1be8, 0xb7f62ac5d164a409cbe9012ce5cc51d86b6e04611baebca3889917e2382b66a931200ffe06186146000028382e609c258061d02bc7bd48a8f6aedfd8ab17459291012cf6b68a0a3b28292b9042acc0e6b4ad05bf8166f060, 0x4565dce525614600002827096404035abb7f62ac5d16b5b45129038a8f520518a106d65052572acb59ab8839ad2b416fe059bca6534d5e1ca3f985a9c49caf0fd98e40e8c1692363620e00000500c3a01c0af0d5522a3dab, 0x20137aa12df4d357a9e06061740aa030c4f966e57b7313d4c17c0a300151ea4594342ffe025e515c000035abb5b45050d9206cff2dfd8ab1745850034a8b39c4d0584b6b5d6fe049c20f54c269abcb7166a51286c2d61aa1, 0xa8b39c4d0584b6b5d6fe049c20f54c55f5b8b3528943616b0d50a2b2ee7292b0a300151eca565ae23340000500d6aed6d14143649fe0e804e12cbe9012cf6fec558ba2c28ea3d4815f650520aeb1c3dc355654c26852b839, 0x502f467c20026002d5dada296fec558b134b7c1eadc58694566ad70b891a8b593a0764aa2ce702c3652d8589c3812afa982eec2ca1a2b542958e501600001ad5dbfb1562e8b5ada28285fe036b2740ec90d914633450034, 0x1d00e051a640d409c258f72cf6aedfd8ab1745ad6d140de2801a2460b82696badf07ab7166a5139cb0c0b0fa538a60599773546c7031437d0afd652995422ece29ed40b4a48f813c0e27d691c41000741b8ab6f738a71931, 0x4e12cbe9012cf6aedfd8ab1745ad6d1407028d320f70d404ea3d480796380b58f1440e6ca0ae5be984d0a57a844003053c61940acd81d6e69f2984af5f027809800a849729e506a0b4214a01d0012725426a02c00002806, 0xb576fec50139392a1579fb014280378e84c81a81384b1ee5f480dada2802d383ff9e04004aa810714b04d839000014259012cebfac35b7278044710ad2fc0e00058ba2c900634e8016002d6d1401402c5100a000014030e8, 0x9d02000000500d6aed6d14b7f62ac58a30260285000c06ab7161acd068268378e84c81a81384b1ee404b3d169772725408d55e7ed2ccd50733a938cf050491e55d3a92f010d309cb6e0e1bd81f062b801c80000a28e5d806, 0x4f827c0058aa8802c4f3ff13c00002d44b1562e8b2253428aec84bd4f496e744934805f20609e000014035ab1401bc1384b4c83dcbe901b7f62ac5d16b5b452c7d3aa580a44d838262400403ff81889440000b1745af88c6, 0x4d97f123cab92f010d309cb6e0e1bd81f062b804f00000a01ad5dada2804c5180a0682685000c0de3a13206a04e12c7b97d2036fea208013c4004fd903fd2ac4e03812b36254a5b10000286d654c295ea14a997b3269e540, 0xb5b45051a641ee1a80506f1400d0060355b8b356183910131e6bce2570abd15a5913c02d383ff9e04004aa810714b04d80a0000164d4a6aca01ad5dbfb1562e8b2af4576b68a09a0142800606f04e404b3cea4009c6c84f0, 0x260e41aadc0c0b7eec2c31d0990350270963de8b00a01659e77cf050486255c971396dc1c37b03e0c57008000140ec9a134dd3be78282072002ca5520180030083ca8e02c00005026018740270965f480dabb7f62ac5d16, 0xb7f62ac58355b81800551613d51d35d499d2984634b9aa125515871b8627c08def8701c40057a8fe27c00005b7eb7eec2465af62ac5d16b5b4512209b5422d2a81ed4c268502c8ca5282c4f00000a01ad5dbfb5b452c558b, 0xb576fec558ba2c09c2580a01604cbe9012cf52530cb94561c5ffc04bca1c400005a9151d32006b576fec558ba2c09c2580a01604c741001001c535cea0e200002827096018742641ee1aad5dada282548003817404c1c89c, 0xd6aed6d1402603051071a9151ea4a64b7f62ac5d1604e12c0500b1d059c4f4ef9e1360402184b04c4804e09bf03c4f89e000ba11909f001522a3d494d6a0509cc8966962704dfa849a69e4ca9fc9f84f00000b522a3806, 0x2036b68a547a905cc060a20e227a5c9fb14625535a814273a6754ae478319393ffaa04004e0380e20000297300d6aedfd8a02627a5c9fbb5b450060a2a90992c5d1604e12c0500b1d0404b3cef9e02010c10080828c00005, 0x99350941d3cb1a278000050e20d02e006b576fed6d14134b5ec558b0262801c8355b8739618cb2c4b368b027096028059679df3c1412189574ea0c1a61002000000500c3a13206a04e12c7bdabb7f62ac5d1601402c0997d, 0xa28256dfd494d69843e21366e8f05109c00001540806b576b68a0950e20d02e0131400e6dfd8ab174581384b01402c8096713826e55d5013d52535a610f884d9ba3c14426c0058ab1745af8a79360668d3c1414400081557, 0x1360741c1742162707115840a7b4edaa16b650effa8a530a81646041cb4894ee075b428808dc3b6ef74ec4c50d21880e80000a2fc5e0a2144002c63981440009e2f4b0c27000281204272ab89e9932cd3e01d03a00140dad, 0x23f4a46a98a624b48d783722b31515a237fe0dc0040f808189414a79ac8903480094d354c3062000014035abb7f62ad6d140e20d04d58b0262801c8355b8739618cb59ab5c2e0e84c81a81384b1ef4580500b20259c4aa81, 0x1340d56badf5b8b3528ac31002540ed3aa582e94503826242c8009c0d20dc9aa475303947931301400253cd606f29a6aa5906e0000284b4c80e08589c2fa406d5dbfb1562e8b5ad2688c6ffaca538a65509b138a7b45da05, 0x1ad5dbfb1562e8b5ada2804c050a106c0301a05c1341616badfc080f54e2985b8b34d8e06286b0d652a15c0714c52d201400002806b576fec558ba2c09c2580a01604c741012cf6b68a2641ee1a8388a00680e52305c, 0xdf53d8e5b4a744400fc600260028b5bab156bed5aa4a29461d75b7b8612cb397db02386c1d251b6ed45e42484368ecf59db6c0f1f6d470df8058e5b4a744400f9148dd4a43301365250f02ac807a2956e013000b9117013, 0x5b80dd61d912a145e9492d1ca116c8298c0c4c1e7cd00ef55a62a6c03a0003b54206e002a3d48079796240670cd50a6fd94142074003aeb6f70c2596720204ddfd9d76b7befd1696e2eb617421b4644edb03ca7351aa3d4e, 0xb3d17db8d9b00c00002b8a02370d21d23750642db5c98d80d400516b7562ad7dab5494528c01375d6dee184b2ce405dfda5b3aed6f7dfa2d2dc5c53ad85d68c89db617b4e69dd414ff6d17b2fa6380741a0a02296c850835, 0xc0b7eec11d5c0b2c8d0370016aad58745b80f48c9bf58c4601380001008410800a8f642b850d16155ea14c9a795014227c4bb2a4050000040180300000a01ad5dbfb1562c13967202029c5523a4d4940881db876decc835, 0x2fc2000000575a1d8000052fa1c4000020c00f0258690000142584b000008108399ea03efe8600c00001e8581501800021bbfe160000571047b01e8000420e0f88390000841b8380001d28b5bab556ae7ccf55253e813ac3, 0x14a26c000020e038ae1db0118f2c51d9fb3d61ac2d876e288ace18414a00002c2714600002bac144002ceda5b7898dba0a100000ad098f7796745000000aeb84e000004044710761016c0fa8591360000105902216400005, 0x18c0000290117400003002b276544ddc3140028150a10ec2b87123c6380750e0e11570f0495b9a742d00008200a0740e8004377c45700000b0845080000a59c500000041c40889b13888015253b5828040070142288be5b6, 0x9f403d489a82120f5588c619633c6c06b1b4380658000040186d8de85e3800000e61a3780000e6aa36c0000216372adf0d71b000002c1c1ae00066a1cae0632c801619e0010d1fb19a0007d8f957632c001ee386b155e0bb, 0x24838000005848394000021c676a17d9e18e31c0000565a38c000060040890fa1e43ac1c4d04b6343bd932090210bd2192417add06b82307933870000004b983a82243e8790eb1060ec25888a861ec52fdd930420e27acf9, 0x1c1684710a518e0e05d1c61cb49a92bbf1c00000300204487d0f593b2a382d65c3118378088a3635615103394443a0c20bd1c000002c201d00000102243e8790eb10150c1d87d93b2a3801083701e0f463d231cb7bcf019f, 0x5eadc01e01eb203ac0000260ec3ec9d951c1674a48ebb876c0463a9304f2d140a32e9662ccd866f638000006005654758381de824760edbde3ac000052263b4000057503b00000218e78291def1ca3ac0000260ec3ec9d95, 0x15c106c85701e60000283a1e400003002b7d66d7307504487d0f21d620c1d84b1115164ed65c31bc2b17a81108836c399ee386afd5e0411f62eeb80f1b200f05600060d10c7880000c0081121f43cc1c4d52585f48c740de, 0x6222a07306b1c166edf5b61d636cf71c35782ec642c55922b2f78e11e63a0b08fa1de380000211f43e80021b3e03e80000585c3cc002e60ea2b0798ac000018014c604487d0f21d620c1d84b111503c86db483a27ba68abf, 0x15c02945158000030025cc1d41121f43c87588307612c4454593b2a36cf71c35782ec642c55924085d0ef10054c588ac1ca294528000425967d1020008684f89f000869120fa000008032e60ea0890fa1e43ac4183b09, 0xb956f84f8ba1ae0dc1e80f00e0001080817427c000060053185acd113eb983a82243e8790e8ee60ec3ec98a5a4d49617d234860446f5c300e0841c4f99f4b0548c3c03135c8100700086d1c1020000080331915819803807, 0x4df2d01c00000401c6d0e60702e8588cd4383e91e4d65709be5a0070000097307504487d0f21d6202a183b0fb260841c4f99f403d4883d1b08707d08d070000012e60ea0890fa1e43ac405430761f64e630e01f401c358b1, 0x7db48db00b100001801581b780918c824000018010ba00eb983a82243e8790eb07612c441c4c61dc3e85886b1de36217dac1b654c791cf0700000300214ac645102417add06c000b02730528001b42c466a1c1f48f26b2b8, 0x98c01c0000200c2e83a82243e8790eb1060ec2588b0f0d6368778d8b7852d64ac61901e95e0d2386dd06dd9c17a3ac6c00000c008778ba0eac1d84b111b10bed60db2a63c8e78d8000018010ba5cc1d58389a162336b8590, 0x356c258780f04e09c0000200d64d73075628c1c1130961e87c5431143c87588007bc96901c0719f40dc0783d2122846306b1b436c038000420203883800032c0380700000803d83b4a5f05100700001d730380482c46d0d8, 0xb2601e7ccfa04eb842e0b201e4181b83d150162fe8755d4b0d8113d5908750f304c0eb69488cfbc96901506b1b436c588aeb215c0554a82047261e0b1000831ab0b100015c411d407a0001baa706e001530370000098a307, 0x3a36d1e0fa3bcae25a094000015f10db0002086c0d80015eabf577a250e63d9b21b0001540941280010d60419600001007b27792d20380e33d67ccfa04eb842e0b201e4181b83d150162fe8b11422c4000060041c41c4f5, 0x1bc3607ddefbf568dca47c1c03585b8004343586b00000b1d8700001046546f00060c9546d80000c00850dc3b582a0110755d4b0d7085c27a8750f30400e229812c8c0eb693b25116e32e910b11282006c0a51c43350e447, 0x22762e18181b008459094000008020b71c4360000057ba2dc000071280845bcf5128000010a1b862a09ea76044b850e8cba441d5752c30b88798208a604b2303ada3889445ba051b65dac98211653e67d00f34e6a467ab5, 0x85f496935959f33e9488cf1b0ffe1e59bb6c6ec6d8a21bc38060cd737a308730000af7e07000000a6d06f00000b2386d80000b2206c00000401c5408a27a0890ea765c21d50f05c5d4c1161b0259181d6d094a4d49691a43, 0x8183350e0fa47931a6b2b84df2d05300000ae287d8000042c6c9d95a4d49691a430236ded45c30300e45d04b009664730f70d4dec989007ff03066a1c1f48f2634d65709be5a0eb00000ac9d2302370c0c0391756a2dba43, 0x4eb841e85c06e418138000043ac50dc3b582c6c9d95174280534f99f4a4467c38bde386fd08c6e16dad19136e36185300000b0c4898000043ac7d84b1402eac9d951436c2e18b11ee1a85358613838acc8bf7ec4c4803ff, 0xa02450000eb1ed6547b89f14ca447f289a9142276de54d7010d5900228455c8a614243d80030680e454005783464500000e4764180002101012c75800042020500a60013e67d29112800001007b26250530210733e67d00f, 0xb96bea1423e0010da4123c002bb9f923a002964054473726d12a182be97f07f2340000309f14d36278084504cf26e10022b0148b0004368692391500015c4208400027c53549bca9ad30a60809360804051e154132a66, 0x401ac980a0d3654038b104e1ac6d0ae98c8f10e54498f33268a5f4d2250108a613e3ac7b9060b09290fa4f32c3da75114a755229616a1e14088b0952343e08590001f0119e06a23a88e6e4da2544783fc5e5e847c2c807, 0x13770c258a00e22e803d48a5809c730181ee1a9bd9007fe3350e0cf934a28bf8270000080354816949a9281d1c490e91c2fb276544ddc31401c45d00a6562b91e21c1af66edb1bb0203a06f5a51c0306691bd0cecf013800, 0xb26028348b4a4c90c1380715d7951e43c43801c00002b26028348b4a4d4940ed99a476544ddc3096280388ba00e3980c0f70d4dec989007ff03066a1c1f528a6b2b89672d14100700000ac980a0d22d29352503b66691d95, 0xac980a0d201c1083912833c1387fbde386e501733f6d879913b8601c00002b2602834839042250678278702b91e4c74b55126b059879614150e9b861fc0021a46e1640000285f48d218111af70edb1bb04009c00002, 0x96000030026341d84004c0800000104b02e0000300201401ec35b702205c4e0e26341d8400406be67034d350ea0dd7503d6042a16413d00e0002b9bf0d200001007b6f61ac980a0d20841c87f1297bc708cf33e44edb017, 0x15e1fe750690001a6cad934fe9b4348000fe2bc34cf00d2000570694fe9f83480015c2bc25d025082bc000690973f8570000989928528f0fe0002604b9f81300004c0d2a50260000973ee8286900012e7dd060980029f54a, 0x174280000021402480000203a07400006004246e1db7140100150e2638074558301249184d53a60e07c3ad295d4b0d812c7590c4020000004018088401c4272c32201361a43f89169e2440005712224400057b5c1fc00069, 0x780f0000bd2f8dd0140259a60a0000570500a0005264862be928ae85e1145a010b374bace9f3174000010b41680000281b168002178bd08a9f458845001631b50b10000080334a15e000030026a02b8000020e21c400002, 0xa740a0003070eaba98103707a2a09eac840a0529352503b6647152385e05c4907115c2e8ea8280783381400027a8769352503a388678100cc9f4730ce1d03380021b3223a00021a19c3380021b256398000021d033c00002, 0x22d2cd0e11600020a1f1160015c29d4b150445000065a5efa8830004344d47b000004018730e6000039ac0e60001480fd3a16e0004d3070eaba981040a4d4940e8e212370edb83707a2a09ea1d16eb2065a7aa440a02901f, 0x3b6652189102e248502460b82680a3070eab99752515860a02d88aa52878540b643a93c598c517671703b103621e9692bf3882dc578e61ec4188a21522ca0a534b41f22390e11a0280000111a2340004125623400121d26]
private def sub_c_0_5 : List Nat := [0x5fe7cc080de21b694633ee1dc49c700f91d00780000200c3e47c80001cd507c8000043786f0000050f07600019a870925700061e8470c529000c0000200cc58628000042384700000a640470000043b03d00000e10293525, 0x3daaf06300b1fc35c788441cc000010f11e2000010d71ae0000100b0160010d80b016002544d7a88318002e104487d0f21d620c1d84b115d42a18a526a4a076cc8e24870bc0b8920e2280763ea07967ae487a18b66edb01e, 0x2e246e1840a4d4952181d1c40517082243e8790e80303c3da6b0e6a754347890d07955ce5a6c93f33d2c80300035edb0cf0203b886800a1b54c7880004487d0f21d1ecc1d84b115d42a121d26b724c8610af1cc814eb9c3, 0x1840781382ab6f6a2e18ab1c768c6100000438c718000051201500000409c1380000b08c13800b0a05074dc303c0000102a028000018211293dc3003901b79292d2300e09ee1a1c18e236db0fa19e0440000202201c00007, 0x1e63cc000d733f7bc8a000b0b68c71dc31d23e8465b6226000011131f4000010e91d2000028b81d200070d81b0560c6bdb619b68c71da4b58dd073000b02392dbda8156334000110060844a4f70c00e466a1c11b2a0c60fa, 0x2200008da3b6c38c1042f376080005b6b7d66c66811b6f6a2e1b711e772691820022002db0cdb7d66c7d0e4b0d61ee4b710220000182101a2527b8390c0044610e6226452cddbeb6c3cee18fa1c961ac3dc96e200c00002, 0xa5387300000729e4d8070282841385919a000010a114200001d430c00448a02112965653c9bb86230038204400782c9151472a26b8c21840010da2518400001447146000010a3040002db011b0b68c105a4b5970c528fa, 0x19a000010bf17e000010801000000109c13800001d43b2a0443007118548c038c7b86180000021f63080001100750eca860184336dbda81c7792918c70c0000088e31cc396d1defb94dc4718000043947280000439873000, 0x55e410000070281d84e0e21f6000010760ec00001d430c00e40b89214165653dacb876c0038911376184e0e2b322005f9f58cb6d87d0e1b04336ce8d67d409c1e590a1a488730e6001630820e60003587b21d1ac0000118f, 0x6412a186007239871076a470bc490fbb6f664558711400413e8a22f96d9baa09b92055b83ea41c0400000202a05400002144288005991c400ea18600723987ddb7124282cad9c17a305b8810263724703ee0200026bcc7, 0x204547b21d43c9286585b43e3041b87507aba80ab0216eb20080000040180a815000831ac81500000ea186007205e5383c0160408a8151ed2a27721d1546750f24ab2016d0f8c1050b840580043780c608004348600a800, 0x15c0a0140000040194402800000ea1d9502025030039125664730fbb6e1a80b8f76f64009880b1c41d9218ab0e228253c9b0b23d9ffc0c43a879250cb0b687c608755d4c09640b715c2bc3181500000ea18600723987dca7, 0x1f23047700b00000803319182000030021762ec0000e69a2ec000bb1fc1642c80016eb0d812c7590c405b80040aba96307504487c5421e3da8742c9201fcaf05b8000041642c80060d1482c80061e2dd83aea0ea0f40002a, 0x43434c0a8004344c0098000040400800000a2080981000000ea18600723987ddb702e248505951c56643b0ab48602c080941ee1a9bd90002a0aa0202812a0f4ce0b70b622a9aa1e150b850eb07612ba98885957870c5d863, 0x9eea46c32534414980981530a0e40000200cd200a80000c009a78130000080780f0014980a5c3b0c26c20595b2602c000e60074980a00300000ea18600723987ddb71241c64d80b020076928ab0ed68c098a543a05401800, 0x3970c5c526b0e1802685011113d9596367d1659a0650c927c28000690d3c318600001d28b5bab14b0d635aab56072935e484e9302985611114adcd0d96272032b330ac001062100b6001062110b2000058219f200e7aa92, 0x9ee580078b25c20890fa1e43a1645b3073e216d619185237dd77d93a06c2806d864a6c380e03a0000080301c0380000e03aa4a88212427b860700001c0ac0eae1850171082c2d86b0e2f4be2226ea0e800074a2d6ead55ab, 0xa0602edf5b6074220285e4b48054798e10ac000033330a0002db5be15e0e470da81f40e8000066680e400003b0d61c058219eb3e549503b273dcb029101f7dc592e160e0e44403ab376f8222f6016000058219f200e7aa92, 0xb3a070000060042b014800a8a02c2b01c15e385218ae0fe128460f30380002b00f134b841121f43c87587b0914939ea2d93a0600c440290e8c28109180b2c380685b16c07070a4311804c7984a0380000100612e1d000593, 0x6f61a80e00000c0082504a000c598cd9d0940027ccf75220a4005930062900e3075c21d57502948610010cf71645800781c00164e8180b15e1484400702a0a400545b2600c4d2e104487d0f21d49e07084040a4a90c148c5, 0x41d7500700001c27407000b3a525153a9324228000eb14c3dc8006a6f61fc0001118e16c0050a4c81314785600164e8180b0380a4108a613e0e07584012349691a43b6f70c0e8af094316cc8880ff679b88741ef66c800c7, 0x94c25c000030ac29805821b261029281db32246db8eb1ee0e291dc30b61a9bd9310ff40c5705a110228000066781680000b03b664710030ac2d03d08a17b67860b756e00386bc53c170741e05aa8e4cafa52c01c0003280e, 0xf80000e593006158058290422984f8381d610048d2585f48d21db7b86076cc9d31ee16c3f86a6f63e09880eb376d8ddb70144378a45300e76514888a12ec28678ec7fe3826bcc720425c00593a061084b8970006203ba6c, 0xf70c290820b6ba96d875402c1c1104443e35d0f06549e269180b60b41642b822000008030570ae0002b8a80ae002d2c59b06c6524db2690ccef20a80000080323d1340004109a1040028b2a4a297ec292dc1340002b87c, 0x2c003c170b2110b8409b071c21107281c0000199f02e0000704b9851153dc524e7b2600c110e1b074942016001e1685903b5c229583dac0883941100003825cc288a9ee0ba7ace70f8292c9d03006158058ae11004e91a43, 0xb6c0ec7d5d3b6e1683f82200002c0181c5253d41081db3227c5359bb6c3eadbb712914c25499e95f5414583b00000c0e2929ea0842b2090f42301a8000040d41100000740ec981c12f39c521851153dc115e4b4865c38da6, 0x8024692d234876dee18ae03a3042d895b33676d287f0f42382d14811017a5785200000c0e2929ea0e0530560b4be4805d10880000103b076000028bc0760000181c5253d41c0210ac02c5701d18225471599b3b69411035, 0x156410eb0bae02c29831008355c474ceb3b5782f26910400002bd80bc0010d0dd0b200011582b0602e9283b08800c0e2929ea158108c20d43ac7b89f14c19439c9a94c52044b7305c4002b800006071494f50700842b00b, 0xae2083e08812acac4502eb21664805307ec11000022b0560c05d2507611070852006071494f514c084440ec6561a005590114be83e0d696c1f00000200cc70450000050e044000b6c08870852006071494f51d60841e059, 0x1603870a431180743b0e201c0000181c5253d47583813e29810856016082dbdc31cb49617d233a62d0be20d01c0380000b044386928441ca082e182200008ac15830174941d844006071494f50ac0846106a1c21484f8a6, 0x221a8111881d60e04f8a6b582943e08219a1ac26900b3a2441e059b20876b83100ee1782f0001110303189100000856882000018010ef0f8000290e9b8615c000021e4148000e14863e879dc30880000181c5253d410856, 0x2001ee180eb6c0880181c5253d47582143c1650f8ce0600000580eb6c1100181c524088c44f5070298108570bc3ec3b5b7b42388558a5114040180d207a4bd23234a520400000b01d6d822057b0600c0e2929ea08420056, 0x38a4a7a8eb0bc0f01080eb6c042928a2044198774d012a000030911220010632c1220010d21b4a41cc0000e006071494f507027c0842fb3748db81480e6086db5251449f40581d1c401ee184404433c868661c03a02f000, 0x7027c1118801d66edb01085f48c03b7037770e9803043ac402f05807915ec80954f403800003038a48111881b41ae7a82101d6d8085251456940581db3238a17d233762982c24a43a1783989112afb9119029dc16000003, 0xa74221b989620018a060220000380181c5253d4108e1a4a05420030b200285830baaf33aaf2690b00026acc51120c00000e006071494f504202c0e8c109438ace84406b6d81100001c02c578ae1c204000003038a4a7a8eb, 0xce0aa060680440001100e006071494f51d61587b83813e084058e1b07494578c502a0ec61058b3ccac1806a0cedce061000bc00007003038a4a7a8eb0ac3dc1c09f04202c080221c360e9285818a0541d8c210f6799586a, 0x9ea0840584415e316ce8a2a4a1000ad900602c041d5799c17800003038a4a7a8210ac02c2f01d1c4089218440ed6d84602200002c0181c5253d41085e03b6641100e070158578c50ae3a6ced23b6f70c5105b2f81fc3a030, 0xb3216c3f874060094418475c01001189099c090000057b810000003038a4a7a8eb07817aa3873042100615900142c185d5799d326af04610820c54aea9c73883aa04048a105a8b30d07e81200060d20c3400001c00c0e292, 0x6071494f51d6088058030001640580b0000380181c5253d4758210160f0120100b00746084a1c567422035b6c02c00003038a4a7a8eb0788758800e0700842b00b0bc2f4be024a4b0be91a4300e075ba0afb6f70c1e8e2, 0x1482bdc3b0c26c12800bdf7292181d04567412876b862304ddb6b0c1100e800b42090128000043b41200000454c11000004ce40e800042b040e0001fe37c080000040380700026c53c070002dc02c05800b1976c05800, 0x766471007b8748e178920e22813a8f435a57097268b376d8ddb701bd678180c506b4c2ea5903e7280209114f40f4205455240f40000207a0f4000051fe71c1e8005477041a80000c008180300004e49183000000802004, 0x1401c449025a4d0be9180700970c7159907a2d1048bd2f967ace8466e8dc02382645208d71bf69922c4fc4d02005a8861890a4765621220e876032c9f04c000b71391261480013904c0980016e09211c005254fa30423000, 0x835c24fdd44f49b2684b1968178a002e07a0009c8780bc000b7043086000010510a2000028510a20000300227416400136c1e1600058c07a0f4000c81fab315990f07a00001856a8eaa9482751e86b4ae12e4d0b9d710d0, 0x4e43e8680004e69905900029d1785100000d552e75c4039482751e86b4ae0100ac0740e026b0624aa399b536934972684a8670684f552467681d93a8b3dd1a2b05740f69b10c0b0320d3d37588b2ce69ee03416428843, 0x3a03642f042001582af05e00000ec800b55410edb071140a413a8f435a570cda9b0a29ea500590d0239b9d9d2001ac2f4d00ccfb439875b436b087b6c0b20013140e0ea0013148f0e6000018920e2168170899632d0a006b, 0x855c286864a601042c98913822adb8c3156108000a71881640000303802d552e75c4039482751e86b4ae0100ac074135251840f4350f74400eec1d82b0266c972684a96402cc9f0d010585abf5963215d2b933a81021503, 0x7dcfaadbaff37c6c2fa06baa01cc3ad4505e00053a4b0ea0007fa260e60000306b0d60009b33b0d6002ced9ea1a2c0d9db905f55ed09547d42c49105e00000c05aaa5ceb88072904ea3d0d695c0201580e81c04c880490a0, 0x5f4ea960f1be955e648a93f51783583e3969b6ab4d008400172d7e4141ac00003554b9d7100e038280388920aca413a8f435a5700801d04d60a92a200763081e86a15e3142f0f7b3cdcc800f8b07606a38d0b720bc55954, 0x973f42f00000607005aaa5209d47a1ad2b804173ae201c1580e826a4a880210201cb70c2100000607005aaa5ceb88072904ea3d0d695c0201580e826a4a3081e86a1ee8801dd821241c4505470842bc62d9e6e63e02f590, 0x106000b70480fa0000181c0e29d47a1ad2b8040cda9b4d095025cfb4c96542f04c0ea1a681506a0a676c9d459cea283c0a9528ac2cb9b135c9e03e84c00098a0a87d0003fc53a3e0f00003ad090ea0002650a52c1d4004fb, 0xaac9b9414f00f400001a904ea3d0d695c0213e80e071140b9d7100ea8e0744587ab6f70ecf59d1cb49a92c2fa460105a0c16e016c7159917a5f0238e70fedd28107d0465aa630b13b2ae02918922220c3a0630a400151c4a, 0x2806f9f74b31221cd374af10c0007fa2d12200151c3a1200000308b1160009b32a1160009c96e10c21800003b421f03b083108000b704f106002928920e22943edbd0fa000030020fa1f4000052201f40049b0153aa6353a, 0xa8ea41342e75c526c0503011cdcece8f8262400515820f41f4435a1b47408aa0be116da43d000aea3d445800007496c0a904d126c1808eb3b3a83c4c61249d47a1ad5ceb883eda1b462103b16ab8621aa21d11160b8485b9, 0xb603e23688206a00038149216da6e8840001442bc10a06a00001a680596dacd8711409d47a12e04a28a9342f00f67402370b863147103006b4c2a1dd4b2051c20a7a0800c0000030f80b0160002720b0160000073e87b8a0, 0x5209d47a1ad2b89a173ae201c042a381c0853e82601d0a566edb0110d41e81603006a1001f53aa1a3c6c85574da72c07000a4a1c4400a50fb742cf04000068a92d83b056040886ab6d66c490a00d647445b7706a370203b1, 0x28e1b102a349ef3e8f429735a934071ed2f6a94082904eab205c9665880380016e3f8040001393ba03800003016aa973a905c49d68f8f435a570cda9b01c3ac0bcf9b8e0dd028100be43d5480b0016315601000000c05aaa, 0x640c8000320a8b74190000069a00803d554b9d7100e07951c2601d0d80702959bb6c0443507a0580c01a84007d4ea868f1b2155d369cb0600000180e07951c3603d9f40f40016e2720fc0800000602c758179eb3e6fedc7, 0x5e10e4e0fd506ae95c8fc4096368180b0003c4215579a01080003eaac108000034d00400703ca8e1b02601d0380c0135254400ec1eaaa5ceb8849071080294400f1b7b6b0715571362ac7288a0640d4e583e08000131139, 0x98000b7012024000538190800009b18307a0007f929060001519d605e0009cddd0580009c86104c0000180e07951c3601c0169a13a84c4a80407a01d5546b4ae19b07a0c013525440308205a11080b03b5c30400d681042, 0x643c4e5d5705600001a20a4a038058265200bd52aaa07a0c0162fb0800493201d9ea0f2a381cb421f0158760980b67449a98b70c10035a0410941d06a0b6367f294a072ad3e4cb33c9652eca0056000b702d05a0009c84e, 0x54aaa81e830058bec200120794ea868f1b2155efe0314d8a0a629b508400078d57a1b6429d1cb4db55a6803100000c0700b04ca4017aa55540f41802c5f6100092640382483883ca4a880158a51016f47109b1562280f831, 0x2220380000e01602c00003078070500920160994802c54aaa8178305f60f4200124c807415825a4c01c025c31c56642101f15e2b85d18822255c8357094d6413627a9672802600b0004e4b707e0980000180e0160994802f, 0x7830ece8ab0840f00000277e108000052aa0f0005260280500000b00761adb81204e0846a80e03a0455f1b6b3d68cfe82b00000c1081c3e2a41712752303d11a12e03a000b71eb03800005d86b6e09c4e00e0240000191c, 0xa076547b83813e29810d26a4690c03804b6f70ecc85b0fe1a9ffb7b263030291401132cc3a04c0c6000578ae0c61480000b98b26a7a8a604238acc8761574992184eb720a87618609c000578ae310138000039ea2981088a, 0x1c5664270761561453d00ea4690c31d700b726c3fa8d7ff2b43286b15e038001391301ac0000301608681d950a29ea50063a4a88050dc313609c4e00e01c00005821a076543182514370c4609bb6d6182206300002c018eb, 0x6e8b885882304600005803a07656f25c3a4616c7100e5241453d06c936099480630580bc0e09403e3185d1570c6001310059281b000598b322ac1d857bdf729b881200002c01d03b2b2ae7a82114c27c1c01213770c0a03c, 0x11a6787506b001662cc8ab02401c3186300002c01dc3b336628180e525656f252348616c31823b725003581f0a611659ca75c4164b184c22e128318000049782280001600d21d2385f790710ae05058c888cf17a5f022a7d, 0x2c61e83d0004c50443d000af4c0c380000041b03600014e014fb86c00002c01dc3a0765655de4a4b0be91a433a616c020210387c44a2905c49d57d9181e8164971ad2be46429a342b8ed8578ae0507a2cfd9e1804855cb70, 0x18057d783b6b3a1e80000b00618e8180e52551ed45c30d638c5083b0a21b01081c3e2251482e24ea4607a05925c46429a343d0a6cbd87020e1e870d82b063957d5b618058c3e86b000015314920fa000058031e62b8be0c0, 0x2421b44a19e0f415c570fabdf72adb20d1182843e8795ec1c1761973361f8ae37024c7d62b06300029c6887e00000c6008d0981e48207900029d1d07d00000e81d951360844a4ab1c3608d102015e0440e2900869d4468f4, 0x1a9927dd95a0c4167ed055293f01a28f52cb78eb2d625354a84d3307e60eca28a380b7510861032c641b0190005f05eaa4a2d62ec505d09e702660495f4c66e983406800005803a060394959595618c3580713609c1d821, 0x2c01d03b2a094108949561e40a93e03233cb18514f40d0440c61e8a04d699e2b8af4cd870068000010340680013144d06800001019032000b7005032064002a4a2d62ec55adb5770edb0bd2f8dd6e4dbc8c888a9cd0a, 0x264f80c83607f66edf13b6e20380000b006086e1d471ae888328641c927cf884d5c41648c03f00000c10dc3a076541b59bb388897d0e48b20701c83f52041d3a8f406c002bd33607e00001af60e1164cd82e2b8b3c84836, 0x29cf503600003aa38b0aaf326a153cb2ca0d3da5c9500d00004b9f76580c800a8f40eca82b01c0380000eb202c2abd5899d566ae55a0320380057aab606400003a06039495950c76169358744094c0a0250433e84a034, 0x4860102480001624acc8121561152184a2c6124004f504226ee181409c0f01e00001ca0ab2547b200285830b94f2b6aba9299333aa109eabd57d34d3cac7316715964ee99d49a5c07e0fc0050895d3094027ba814365903f, 0x4d927c1e29210a1a02482109b4980a01eb8607027a900780013100592c13c0000301609c26da81e86b4ae19b53641c0784e2325ec268004c505827000004134268004c51402680000602c4909bb860502488a0d830c508ab, 0x93e0daa383c09e2804909b09370c328141d97bd21bea02430c4503400000c058219ee0a44a03f0224512401e04e0aad45c3a4a38c278000174980f01e00000c1081c3e2a417126823046d6403f00002c0183401c0d94103f, 0x11808110063001792918070b770c3080000626ee1814057495218040683888883cb722e87a0594ea0982e80014e4cc1e00001600c150ec0e60d00000b006050090a10d80ac0054701c0641583401c0000580306803ac826c, 0xa8c12c005390d61ac0053ea961ac0004b0c819000538a7a1900000ea8f40831a834f6a4e544eea1141d2e0ca50f6404286300000c05d02a8f63682d069fca154227cb273627385d04213e7d23507e0448a2480c228451dc3, 0x11626c02dc323f6642102b85f48ce98610d4475bdb791f042c6e3b10d60028857d2ac1080000313770c0a09211401461d9d156108028000040140280000a548028000975342580009612c0004b0960003584ba7e12c0004b, 0xda0505087a0e68d428ccf1c20a8338ae0ce000058030d8500368731c22b83302a1468d43d0000061b40905715f608d10705e1674a4bb60e6000b71440e0002935254862b8578790da0026bca83fc1b00002114c0e0758f7, 0xc3186409753ec806b1281b0a006d0cf70c4d873b0b61d102530f41f43f01c106054098700ce000089fd3001f80049c98e7f83e80017a5f2db3754441e800073088232db07300000c058630c812ea7d900d625036140, 0xc238c2e80001600c25caba0603aa389b0433d54928c9f4a3a7912104e0780e9f13d0b894b91835a815269db03c0000180ba8e18c3204ba9f64035cf50cea4814d459ce1742783f46a04430914142231245c304028d1004b, 0xb201266e27aa881140000301607ad45c30ba05025caba0603aa3cf5524a327d094958a3a791215032cc630631556413d064056125218651d819c0000303a7c4f42e252ebecd69190b0ae43200000418c3180054714431800, 0xa3e0982fa751e8126b805108235c0f0001fe23c2880000602ec82ff0a366c248d80920009c9680920000580303d70c0a0670423ac7b80502490ed405db321fc5589f0972ae8180e08b01014062280a49464b39582a832986, 0x44161ec358583808e100bd2f8dd6e4c6420a405d437113a4944c8485f408c002264496281180001600c25d0395607ad45c30281743382113e0e0758f700a38acc8121561fe17a4308a486dc91133c08c1c83740a2e82cae2, 0x3fc9b66bce198c9a439001010004005399f73f685506a0aa527e296a12a2806c27b0b49ac32200461bc00b8a3e840c00800a149929ccfba0d4154a4fc51e034829b775006cce801b3a2f5ce319b5c886d5d14b5400400427, 0x1280fc0888c04002000003a8e07806d950bc1d42b02114c27e81d935142143659228013036af60577eacddc300200400503b274e68500d4c93ee815069fb65a82a949fd3f13f28f52d50ea9509b28a294aa84b252be78545, 0x114a6d4b82120f3d407a923e22517151f2300dd028590be08c50a35258028554a7937272542700140000383bb4807adf03a082bfeb80230002301001e00029c6a01b00000c05db700f61813d03b265911a88a14208406cf7, 0x13e3ac3d8fb1381a80f0e2b32446db0231002fdfb0441f433498900b040d6ce82e1634081c96a1060b5550010005b8408390000080331a0460027aa925193ea7928e01e00005803a8e006dbd8604f6e40459500f6f4b201b, 0x4600001dc304207adb0110880705784301c00005803b2a006c35b7b7a09c03db9bca286d201eb6c044220fa15e2958087c0420727a8435240584a00a00002c01d4701c006c35b7b7a09c03921b72022ca80a95603c108a6, 0xb501740e0391c21105704701c000018e515e10c1c80044094c098150f20d40000b0060867aa921281b67cd9514370c07585b0e8812987a1462203f0230c80b4170230000081702e000a8e2702e0005baf102d00000803060, 0x5b14dc0d2a957e2e40b00000602c050219eaa484a00eb725000b023b8601c1383501c0000180b0433d5490949f36540a0270c76a03205d0460009c9dc02c000058030020867aa921296380b00ab2a1b411b2bbca0d41380e, 0x3e0587b86a0fedec0d07426208c2d01a000008118230005b9610230000080d01a0004e46601a00002c01ae25f6aa9482751e86b4ae19b536934972fc4a8340ce4f59f2a4a7d09440418cbc8583da5e95d2b940ab4ce1d36, 0xac9c80607d5140300000b0036540500e1401c44901713770c0a05d03422acc81215690c145e503f3d5490940da0280000b1563dc3507f6f6ffc9885281807c0000301602aca80e12426ee185d02805c38801b72500438c3, 0x1602a7c80807213c4908ab3204855a430500e40000301602a7b8940533e406d03002486f280e0342281f8110c2286e181e072000019110788147a1ed4eaa954801a0000080300e01c0009b35a01c00005593a060042f075, 0x3f6dcb202700a0000580c01008412805b323ac1c09f14c004558124861841401fbca07c00586a4c8812982504a000040eb0183dc1088a00b618028000140367ccf70102501cd85a4d61d102530281e812dc30fc0fc04000, 0x9f3e40080001600c02db901564c00827b6f6a2e18c31560227c8295de13ea482b06890c0080000602edb80cb5170c2e8051860044380ab260841c0eb1ee1a83f82b6f61d0988230b4020000030160300550301008402825, 0xbc1580cd935140c43e83505a0500000501402c0180c02970ec3d26b0b618068250f41f81f81c9f4250148350c820c3e82eb20cac0a000003434060000034e8050000034b0040000035200280001403002db900361812821, 0x241d81d82b14222ac9d9004b654168f7b3ce09b89000640b80305304a0000303500c0009ca1906a0000302e05c00053a2705c002c615005a0000100627e0940001400e2700901f0000140400101400ec352602808412d95, 0x140040601400a0200180ba4a90c020f06561d02d0230500d81703c0352c47a00e0d01943b8325160d66aa8f9e40380000206a0d4002628820d40026288a0c8000ff14e914170000160500080c0060840fdc31d60e04f8a6, 0xd474dbcb7b1b83e085bb10320000a00c01600412d2504290c02599a470bc0fdc31d60e04f8a6b27642ca8f70ba1a8e987f6f63e09890b01cffe0602307c47c8e88b084de5d88dc01c00006001962194c304a9b419811800, 0xba0640700002802c0080501002807025a4a08521804b3348c0fdc307027c0c0190620a03f85e0aca293907d03000005bff04636e0617c0500000a00101409692821486012ccd2385e07c7583814c0f80c91f23a22c210f7, 0x9ea062c0d25156396d1819b6d1b40c000aef5f4fb01900002805814006004028361d81c45003e0ae0a80242fa46060710c5b3c39db80180005b93a018000028018140160845301fb8609692a4301c0611a8781d80a834823, 0x2b8a6ccd8220001402d0790320000180a0160500280e01a0d941027b5170c2e81809e1341f81800000c050140160d813dc3b50038068a00317befd243044dc43b59db460900c0000060280a00b0020f81b02723f70ed400e, 0x21c0b6cf82400002c050030280041bae2a3e8142fa9059003a7d02912809c270162b20883683b21c0b6cf8230005b82a82200002c0a00a0073d4cbda8b961b813a35b26a4a7d0940320894b99b2b8b3c8481900000cd6907, 0xb376fadb01146abd42203f03964c328431281900100200000811802000a8e2102300003000805006028058189620380685d07e0740e1f19f47a171029536a5e8f91820e4641ba052f617c1183c0497eacd8c91ae07400001, 0x1a1c40fdc30300c59587c0b62827aaa55540bc182fb0200f42e2e24d00980c84000c80cd425159e66c0e0002721500c8000280384a08a0da048090000180040501400a02c01818062cae5880e01a0640eda4b5970c0f027, 0x10060074fa5173c80101201a1c40fdc3062cac3e05b1242827a8265200b00caa55540bc18006012bec1e8240b8100d41a53feff8030002dc0cc120001fe4e0118000060517382202c058000010180140180202403a7d029, 0x40180a01c0340107103f70c0c0316561f02dcfa1280a40901c0440583602e00c0180000100a00c0400202403a7d28b0522500f81806208c07caf00c9a0082aa04535e542734b7335434eba009c80300001800401805, 0x2c0a00a00603a7aa920537dd778020316a2e181d14228038817a4a90c020340500f00d2971e8934cd9e84eab3d482d105e0c308112358ad00200001400c0a00e9ea0080fdc300ca4ac98295de0ad1adf7a4a90c1a002, 0x60380209400d6a2e181d0244f8010a1a470bc388a0b36dc17a93b0100000600102802c018020300c65880e01a01c1d8a1b496b00f5beb6c1107d08814a19580af500c000058050280080700d00801c4d8a107e07808804, 0x180180a06c0380000901a03400008042024000080280104e0080000180100a006590040000080500582700c000015b70080000580301c0080209400d6a2e181d1421c692c2fa4690c040b417a5f0233744580080000b, 0x500200d0160280300f0060400900200e0581001e1c22851ab2bb2605c09a92030008000090f22500c000af4c000b8000133d40b0000056f40100000e0501d812000010038070000180180201406c0800001c0041880f, 0xa0fc01000002050010af00200000807004054030000040502200200000adb002000018008020820040000e01800658801000028030030b20180000a01001402118014000030035c402800004010024f880600000808804, 0x180080200800c9f0010000080489400800002008]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 2821 87 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 746529 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
