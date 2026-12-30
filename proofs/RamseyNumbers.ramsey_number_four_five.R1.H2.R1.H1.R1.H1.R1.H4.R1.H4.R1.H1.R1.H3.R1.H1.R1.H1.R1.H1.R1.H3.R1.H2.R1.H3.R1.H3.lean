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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (136, false), (141, true), (148, true), (155, true), (134, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7a14b0006e14b0005e14b0003e14b, 0x7a34b0003e34b0006e24b0005e24b, 0x51063000310630007a44b0003e44b, 0x1806918b1006518b1002d18b00061063, 0x1404728b0c02d28b0c05328b0c02728b, 0x1402748b1802d38b1802738b1406928b, 0x514710004947101402d48b1405348b, 0x516710004d67100049671000416710, 0x498710005d67100059671000556710, 0x5987100055871000518710004d8710, 0x51a710004da7100049a710005d8710, 0x49c710005da7100059a7100055a710, 0x59c7100055c7100051c710004dc710, 0x4e0710004a07100049e710005dc710, 0x5e671000526710005e4710005a4710, 0x494810002d4810005aa71000568710, 0x4d6810004968100041681000514810, 0x498810005d68100059681000516810, 0x5988100055881000518810004d8810, 0x51a810004da8100049a810005d8810, 0x41c810005da8100059a8100055a810, 0x55c8100051c810004dc8100049c810, 0x51e8100049e810005dc8100059c810, 0x5e681000526810005e4810005a4810, 0x51691000496910005aa81000568810, 0x518910004989100041891000358910, 0x49c9100041c9100051a9100049a910, 0x5e4910005a49100049e9100051c910, 0x516a1000496a100056891000526910, 0x568a10005a4a100051ea100049ea10, 0x526b10005e4b10005e0b1000520b10, 0x51ac10004dac100049ac10005e6b10, 0x4e0c10005dac100059ac100055ac10, 0x526c10005e4c10005a4c10005e0c10, 0x49ed10005aac1000568c10005e6c10, 0x5e4d10005a4d10005ded100051ed10, 0x5aad1000568d10005e6d1000526d10, 0x5dee100059ee100051ee100049ee10, 0x5e0e1000520e10004e0e10004a0e10, 0x5e6e1000526e10005e4e10005a4e10, 0x526f10005e4f10005aae1000568e10, 0x55461800569310005ed210005a5010, 0x45a618004586180045661800594618, 0x51c618004dc6180045c618003dc618, 0x4de6180045e618005dc6180059c618, 0x5de6180059e6180055e6180051e618, 0x5aa618005686180056661800526618, 0x5948180055481800514818005ec618, 0x3dc8180045a8180045881800456818, 0x55c8180051c818004dc8180045c818, 0x51e8180045e818005dc8180059c818, 0x5688180056681800460818005de818, 0x516918004d691800514918005ec818, 0x518918004d8918005d691800596918, 0x4da918005d89180059891800558918, 0x41c918005da9180059a9180051a918, 0x59c9180055c9180051c918004dc918, 0x5a49180051e918004de918005dc918, 0x568918005e691800526918005e4918, 0x596a1800556a1800516a18005aa918, 0x5aaa1800568a180055ea180051ea18, 0x5e6b1800566b1800526b1800460b18, 0x4e0c1800460c180045ac18005ecb18, 0x568c18005e6c1800566c1800526c18, 0x526d180045ed18005ecc18005aac18, 0x5ecd1800568d18005e6d1800566d18, 0x460e180059ee180051ee180045ee18, 0x566e1800526e18005e0e18004e0e18, 0x5ece18005aae1800568e18005e6e18, 0x569318005ecf1800566f1800526f18, 0x458520004565200055452000494520, 0x4dc5200049c5200045c5200045a520, 0x45e520005dc5200059c5200055c520, 0x566520005e4520005a45200055e520, 0x494720005ec520005aa52000568520, 0x458720004567200055472000514720, 0x4dc7200049c7200045c7200045a720, 0x45e720005dc7200055c7200051c720, 0x4e07200055e720004de7200049e720, 0x494920005ec720005aa72000566720, 0x516920004d69200049692000514920, 0x498920005d69200059692000556920, 0x5989200055892000518920004d8920, 0x51a920004da9200049a920005d8920, 0x41c920005da9200059a9200055a920, 0x55c9200051c920004dc9200049c920, 0x51e9200049e920005dc9200059c920, 0x526920005e4920005a492000520920, 0x496a20005aa92000568920005e6920, 0x49ea2000596a2000556a2000516a20, 0x5a4a200059ea200055ea200051ea20, 0x566b20005e4b20005aaa2000568a20, 0x460c200045ac20005ecb20005e6b20, 0x566c20005e4c20005a4c20004e0c20, 0x45ed20005ecc20005aac20005e6c20, 0x5e6d2000566d20005e4d20005a4d20, 0x49ee200045ee20005ecd20005aad20, 0x4e0e2000460e200059ee200055ee20, 0x5e4e20005a4e20005e0e20005a0e20, 0x5aae2000568e20005e6e2000566e20, 0x5ecf20005e6f2000566f20005ece20, 0x554628005ed220005ed020005e7020, 0x45c6280045a6280045862800456628, 0x55c6280051c628004dc6280049c628, 0x4de6280049e6280045e628005dc628, 0x526628005e4628005a462800560628, 0x5aa62800568628005e662800566628, 0x5948280055482800494828005ec628, 0x45c8280045a8280045882800456828, 0x59c8280051c828004dc8280049c828, 0x5de8280051e8280045e828005dc828, 0x5a4828005e0828004e082800460828, 0x5688280056682800526828005e4828, 0x516a2800496a28005ec828005aa828, 0x55ea280051ea280049ea2800596a28, 0x5aaa2800568a28005a4a280059ea28, 0x566b2800526b28005e4b2800460b28, 0x4e0c2800460c280045ac28005ecb28, 0x526c28005e4c28005a4c2800560c28, 0x5aac2800568c28005e6c2800566c28, 0x526d28005e4d28005a4d28005ecc28, 0x45ee28005aad2800568d2800566d28, 0x5e0e28004e0e2800460e28004dee28, 0x566e2800526e28005e4e28005a4e28, 0x5ece28005aae2800568e28005e6e28, 0x569328005ed228005a5028005e4f28, 0x458730004567300059473000554730, 0x4dc7300049c7300045c7300045a730, 0x45e730005dc7300055c7300051c730, 0x5e073000460730004de7300049e730, 0x56673000526730005e4730005a4730, 0x496a30005ec730005aa73000568730, 0x51ea3000596a3000556a3000516a30, 0x5aaa3000568a30005a4a300055ea30, 0x5ecb30005e6b3000526b30005e4b30, 0x5a4c30005a0c3000460c300045ac30, 0x5e6c3000566c3000526c30005e4c30, 0x45ed30005ecc30005aac3000568c30, 0x526d30005e4d30005a4d300049ed30, 0x5ecd3000568d30005e6d3000566d30, 0x59ee300055ee300049ee300045ee30, 0x5a4e30005e0e30004e0e3000460e30, 0x5e6e3000566e3000526e30005e4e30, 0x5e4f30005ece30005aae3000568e30, 0x496a3800569330005ed23000526f30, 0x51ea380049ea3800556a3800516a38, 0x5aaa3800568a38005a4a380055ea38, 0x5e6b3800566b3800526b38005e4b38, 0x5e0c38004e0c3800460c380045ac38, 0x568c38005e6c3800566c38005a4c38, 0x5e4d38004ded380045ed38005aac38, 0x568d38005e6d3800566d3800526d38, 0x55ee380049ee380045ee38005aad38, 0x5a4e38005e0e38004e0e3800460e38, 0x5e6e3800566e3800526e38005e4e38, 0x56703800566f38005aae3800568e38, 0x516a4000496a40005ed238005e7038, 0x59ea400049ea4000596a4000556a40, 0x460b40005aaa4000568a40005a4a40, 0x5ecb40005e6b4000526b40005e4b40, 0x5e0c40004e0c4000460c400045ac40, 0x5ecc4000568c4000526c40005a4c40, 0x5e6d4000526d40005e4d400045ed40, 0x45ee40005ecd40005aad4000568d40, 0x4e0e4000460e400055ee400051ee40, 0x526e40005e4e40005a4e40005e0e40, 0x5ece40005aae4000568e40005e6e40, 0x51ea4800516a4800496a48005ed240, 0x520b48004a0b4800568a48005a4a48, 0x5e6b4800526b48005e4b48005a0b48, 0x55ac480051ac48004dac480049ac48, 0x4e0c48004a0c48005dac480059ac48, 0x5a4c48005e0c48005a0c4800560c48, 0x568c48005e6c4800526c48005e4c48, 0x5e4d48005a4d48005ded48005aac48, 0x5aad4800568d48005e6d4800526d48, 0x4e0e48004a0e480055ee48004dee48, 0x5e4e48005a4e48005e0e4800520e48, 0x5aae4800568e48005e6e4800526e48, 0x5e7048005a504800526f48005e4f48, 0x5a4b5000569348005ed24800569048, 0x568f50005a4f50005aab5000568b50, 0x527058005e5058005ed250005aaf50, 0x5e4d60005a4d60005ed058005e7058, 0x568d60005e6d6000566d6000526d60, 0x56706000527060005ecd60005aad60, 0x5ed260005ed06000569060005e7060, 0x5e6f6800566f68005e4f6800569360, 0x5e4f7000569368005ed268005ecf68, 0x5ecf70005e6f7000566f7000526f70, 0x5e70700056707000527070005e5070, 0x9906201005ed28000569370005ed270, 0xb9062010b1062010a9062010a106201, 0xb9462010b1462010a94620109946201, 0xb9882010b1882010a98820109988201, 0xb4e22010aca22010a4a220109ca2201, 0x9c883010bd622010bd222010b522201, 0xbd083010b5083010ac883010a488301, 0x9c8a3010a9ca3010a1ca301091ca301, 0xbd0a3010b50a3010ac8a3010a48a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x920c4010bd4e3010bd0e3010b50e301, 0xac8c4010a48c4010aa0c4010a20c401, 0xa49040109c904010bd0c4010b50c401, 0xbd104010b5104010b4d04010ac90401, 0xb24e5010aa4e50109a4e5010bd50401, 0x9a506010bd0e5010b50e5010ba4e501, 0x9c906010ba506010b2506010aa50601, 0x9a507010bd106010b5106010ac90601, 0x9c907010ba507010b2507010aa50701, 0x9ca29010bd507010bd107010a490701, 0xb5229010b4e29010aca29010a4a2901, 0x6a88311062883110bd629010bd22901, 0x72c831106ac8311062c831107288311, 0x628a3110734831107b0831107308311, 0x9a8a3110828a3110728a31106a8a311, 0x7aca311072ca31106aca311062ca311, 0x9b14311073143110734a3110730a311, 0xbb5431109b54311073543110bb14311, 0xab16311073163110bb9431109b94311, 0xab983110abd63110ab963110ab56311, 0xb39a3110ab9a3110bbd83110abd8311, 0x62cc4110728c41106a8c4110628c411, 0x7b0c4110730c411072cc41106acc411, 0xbb1441109b14411073144110734c411, 0x9b944110bb5441109b5441107354411, 0x7b16411073164110bc144110bb94411, 0xbb164110b3164110ab1641109b16411, 0xb39641109b964110b3564110ab56411, 0xabd841109bd84110b3984110ab98411, 0x9b14511073145110b39a4110b3d8411, 0x9b5451108354511073545110bb14511, 0xbc145110bb9451109b945110bb54511, 0x73565110bb165110ab1651107316511, 0xb39651109b965110bb565110b356511, 0x9b14611073146110b39a5110b398511, 0x9b5461108354611073546110bb14611, 0x9c146110bb9461109b946110bb54611, 0xab1661109b1661107b1661107316611, 0x9b966110ab56611073566110b316611, 0xab986110abd66110b3966110ab96611, 0xab9a6110abd861109bd86110b398611, 0x9b14419073144190ac1a6110b39a611, 0x9b5441908354419073544190bb14419, 0x931641907b16419073164190bb94419, 0x9356419073564190b3164190ab16419, 0xab96419093964190b3564190ab56419, 0x93d84190ab984190a39841909398419, 0xa39a4190939a4190abd84190a3d8419, 0x6a8e5190628e5190b39a4190ab9a419, 0x6ace519062ce5190828e5190728e519, 0x7b0e5190730e51907ace519072ce519, 0x9b1451907314519083ce5190734e519, 0x9b9451908354519073545190bb14519, 0xab1651909316519073165190bb94519, 0x93965190ab565190935651907356519, 0x939851909c965190bb965190ab96519, 0xa39a5190939a5190b3985190a398519, 0xa41a5190941a5190b39a5190ab9a519, 0x73547190bb1471909b1471907314719, 0x9b947190bb5471909b5471908354719, 0x9b1671909316719073167190bb94719, 0x9356719073567190b3167190ab16719, 0xb3967190ab96719093967190ab56719, 0x93987190b3d67190abd67190bb96719, 0xb3d87190b3987190ab987190a398719, 0x62906210b39a7190a39a7190939a719, 0x6ad0621062d06210729062106a90621, 0x735062107b1062107310621072d0621, 0x8354621073546210731462108350621, 0x7b166210731662109b946210bb54621, 0xab56621073566210ab1662109b16621, 0xa3d86210a3986210ab966210b356621, 0xb41a6210a39a6210b5186210abd8621, 0xbb1482109b14821073148210b41e621, 0xbb5482109b548210835482107354821, 0x7b16821073168210bb9482109b94821, 0xb3168210ab1682109b1682109316821, 0x9b968210ab568210935682107356821, 0xb3d68210b3968210ab968210a396821, 0x93d88210b3988210ab988210a398821, 0xac988210b3d88210abd882109bd8821, 0xb39a8210ab9a8210a39a8210bd18821, 0x6a92729062927290b4dc8210ac1a821, 0x72d272906ad27290829272907292729, 0x7314729073527290731272907ad2729, 0x73167290bb947290835472907354729, 0xb3967290b3567290a35672907356729, 0xa3987290b3d67290a3d67290bb96729, 0xa41a7290a39a7290bd187290b3d8729, 0x73549290bb1492909b1492907314929, 0x9b949290bb5492909b5492908354929, 0x73169290bc1492909c149290bb94929, 0x9b56929073569290b3169290ab16929, 0xab9692909b969290b3569290ab56929, 0xab989290abd692909bd69290b396929, 0x62928310b39a9290ab9a9290b398929, 0xba92831082928310729283106a92831, 0x7ad2831072d283106ad2831062d2831, 0x73148310735283107b1283107312831, 0x8354831073548310bb1483109b14831, 0xbb9483109b948310bb5483109b54831, 0xab168310931683107b1683107316831, 0xab5683109356831073568310bb16831, 0x93988310abd68310ab9683109396831, 0xb5188310b3d88310b3988310ab98831, 0x941a8310b39a8310ab9a8310939a831, 0x73549310bb1493109b1493107314931, 0x9b949310bb5493109b5493108354931, 0xab16931073169310bc149310bb94931, 0xb3569310ab56931073569310b316931, 0xabd693109bd69310b3969310ab96931, 0xab9a9310b3d89310b3989310ab98931, 0x6a92839062928390ac1a9310b39a931, 0x72d283906ad2839062d283907292839, 0x9b14839073148390735283907312839, 0x9b5483908354839073548390bb14839, 0x73168390bb9483909b948390bb54839, 0x73568390b3168390ab1683907b16839, 0xa3968390b3568390ab568390a356839, 0xa3988390abd68390b3968390ab96839, 0xb3d883909bd88390b3988390ab98839, 0x73149390a41a8390b39a8390a39a839, 0x9b54939073549390bb1493909b14939, 0x9c149390bb9493909b949390bb54939, 0xb3569390ab56939073569390bc14939, 0x9bd69390bb969390b3969390ab96939, 0xb3989390ab989390b3d69390abd6939, 0x9b14941073149410bc1e9390b39a939, 0xbb5494109b54941073549410bb14941, 0xab16941073169410bb9494109b94941, 0xab5694109b56941073569410b316941, 0xab9694109b969410bb569410b356941, 0xb3d69410abd694109bd69410b396941, 0xb39a9410ab9a9410b3989410ab98941, 0x6a1820004a1820006a1020004a102, 0x6ba020004ba020006b1820004b182, 0x64b820004c3820006bb020004bb02, 0x5a10a0005210a0004210a0006db82, 0x5a90a0004a90a0004290a0006210a, 0x5410a0004c10a0006a90a0006290a, 0x4218a0006d90a0006490a0005c10a, 0x4c18a0006218a0005a18a0005218a, 0x6518a0006498a0005c18a0005418a, 0x5420a0004c20a0006d98a0006d18a, 0x6d20a0006520a00064a0a0005c20a, 0x5c28a0005428a0004c28a0006da0a, 0x6da8a0006d28a0006528a00064a8a, 0x4c292000652120005c21200054212, 0x6529200064a920005c29200054292, 0x5c21a0005421a0006da920006d292, 0x6531a0005c31a0005431a0006521a, 0x4c32a000653a20005c3a2000543a2, 0x6532a00064b2a0005c32a0005432a, 0x64baa0005c3aa0006db2a0006d32a, 0x4000653b20006dbaa000653aa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0xde4000000f4000000e4000000cc, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0xf1c00000f0400000ef400000e94, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0x143400000fec00000fdc00000fd4, 0x145c000014540000144c0000143c, 0x147c000014740000146c00001464, 0x154c000014940000148c00001484, 0x15740000156c000015640000155c, 0x15940000158c000015840000157c, 0xee0000015d000015a40000159c, 0x446000003fe0000023d0000031d, 0x436000004dd000004a50000046d]
private def sub_c_0_0 : List Nat := [0x69a58aee800ba6d4aee00069857aed800698c3437dda000d316935100174da7b50000c39a687169c002e9b4c6a0d456934d00174da634d69cb4da600061f7640030e14ec3c005d061ac45890a661c002e830d61cc3c53b0d, 0xbb9785a85da1db76d81de5001779a8de36a0c6075de400177aefddabc0d42f0de2bb8c02f18eb6097780034c2bf78c0034d2c17880034d5a77840030d14d780005d062177c0034e61ed41a8ddabb777181ddd1dac0aef000, 0x1656cdd96001646cd595001646ccd9400164ee8d91b3164400593ba3646cbd91001646e8d96b26002e9592b23656c8800ba564ac8d94b22002e9591b27648005cfb21646c959100173ec8591b22002e7d90b200008c5e4, 0x1762ea548a90002ec5d4a8f51c005d2bad75ceb5eb00165ef4dea001662f35e73337a217de9001642e95d52377a0005d2b25754cc99900174ac95d633579c005d2b27758d95e6001642e95d6239660005d2b27754d8d97, 0xb656a8005aaba174ed8daa0016aae7d93b616a8005aaba3642d7daa0016aac95d2b5d6a8005aab2574ad6daa0016aae8d90b596a800593b9f6aad5daa00174ee85aab54002e8313bdc0018734d0e57b40034ca8f52150dec, 0x61b741a65d3b2374ac834f2bd6658a86f622c4053b135a4c52d703b078c699c8133eec72d7800ba6d32e830d69e1bd88b1014ec4d693446421801d347b5c001a65d35a458da95ad0016aada5ac0016aad9dab000c35a65aa, 0xa9151d6d2da001712e35ef00151ed95c4b88002a3d485a96e4005b3b756e000547b656e6d9800a8f6e2d9000bdb776f7302b616c40030e61b74da6b4c0e0d4969b4f0e4298760ed606c1ed6daf2bcc29988ba19ecf2d8000, 0xab5531715fa00175249492001752a0df90017deba2f5bf0002ea53dbee0018703bbec0018685ebea002d95495b17d00034d1d97cc005cfb27754608c100151ea42d7be4001a6ab8be2002d95495ab7c0002dabb1526a4800, 0x78d1c2f5b427acbedadb60763459333938c58afdb3c616a895c2b9297722a6acc5374a57f26bae33a57e92c0369329f33a3f071194d0417230826b1c6a76dc54a3894d7f000548a936c93da7a6677ec005b2a9273ce7800, 0x161ac52dbbfc0018687b0f6001a22563bacf1063506a3772f62b13b2ba2fcc92bf473efe33a682062fe800b257440c0180016c9875d069974ed534dba951d86d495b575ac9dcfa90b4da786f2c6c0c74072626b4988344, 0x78d1efab3938d7daf9b066057aefc5fdc035c17c600ad2bfafe800be57d2c35b969cd41a8ddcbe776987dee0f77f96daf8bff80178afe13eea5b908e214dcf0080061c27c4f800ba8b6a9fd3da7d50171e00000b6aa15ff, 0xa369128d800a8e911220005b544e89800c074fadcd98bd6190a138f75220f02000698508a100069ac3832064000b6a9f53e000b6aa06030017616d544c04001a62c7c02002dcb4e6a0d46ee5f4aa0ae6a8df2a9ac3ef7344, 0x5b5455e8800b735357ee02c074fb00df4aa37cac5df06a3772f9b27bb576d81b0bbdd662f5de75e38128d87b75220c4738f6e65bc5b8f1216e01e898311c002c81833060016d3d17a2002d90f11e2003005ec6a35a535d13, 0x674f440030fbdc0f2fb34e6a0d46ee5dabd8ea4495f9abeb76c52b14e0bede8d1babb2399d1cf4e0002ea48e91c002a3d48495574005d3ba0d3186b4da936c969b4f0dec443486aa2ab56ad55055946c005b3abb6ea8a800, 0xbdc0f2f9b27becc1af65eb5fb804475700f77f8eca613f0ceaaea68a262380055069cd41a8ddc5635c15cd4d5fb80301e0161f7b81e5f6bd89c1e8d5a559234e7b3aaba9a130d0f4c200300350bd8d4535afba2724aae9cf, 0x60cc0985decb317aef35e7be9542f8ab9a9b7f6b8afdc0223b016003b246a89a004d64caad4325586d24608e00174ac99b4368002c85d12644c80054923446800547258764005b969cd41a8ddcbe17d2a82b9aa37caa6b0f, 0x4a2f44005472c85900034d1a8350005cfb25754550aa001662f35e74e07ee17ab100164ae8dd53f67ec00590ba375497a700016e060d9711c984005efb737c187dee69cd101e3506a3772f9ddabb6c0da38d164ece4e333c, 0x4508a00055a56379af3dfc980a265d4f940981400592ba281102000aeb7defc26bae33b23a2fd36980b02000bd2ac6f5de68e6f46fea5a9f32a944dfe00164eeba89512002e8dd74b496800592ba375cfedfd001746eb5d7, 0xb5ac2d835dfb3179af3db8b737bef8550be2ae6e4551a9b7cabad8b4c2ac6f488e15435217964bfcab2ad2ccc0895afe6056828a3034c32386c847000a909e0d9000b2775ae95903644721611c00151ea4216c0c002c95d7, 0x672719a25dcbd9662f5de6a9d52aaadf2be2ae6a8d78500986fa5705e94fb01e00ad2bb935afeabd5cd56601a275749733a4ec73cfc2e391c9e0005d48969d80054925c4b8005484ec98400351bb97b6f75b06044f597dda, 0x174ac919cc10002ea490920002ea5d8a8781c0034d597814003506a3772f65fc91cbf95655ac08002ea53fbf8002fbd775eb30c005e6bce468e7b3a030d065da7b42647225800a9084d09800a935213da7b000d41a8b47, 0xbcd79ea5278897812b9afdc03827003419769ed0991c3b344d0026b9ab5a50e21c00090b035ec6a2bf700a389ab824002da9ab354003506a3772f8ab9af17b2cc5ebbcd79e619ddc097e97f605c0f802481b924382219604, 0xc124ba463412426d13dc4a896001a8ddcbd9662f5de6bcf56ab2aac5fb8064660223c6d3044324f0002c85d223c478003506a37715cd51be2d1d4eddabbf7b6f7060b60ce4e33071a2c9d8134427acbed6b0b678831835ec, 0x59912d7ea9cb0356154c8c2438221944b000d3154aa9001752ec543b036097f581000d41a8ddc4f0b32ed5edbdcd1d4edb06056b585ddf0c0d119e33938cc1c68b27418c1af6598bd779a9f603c058017026babd56289aac, 0x6a0d46ee5ec5fd8154d29ba52002ea529536002aeb51bb97b6f734753b6c2ed33938cc1c68b27bd89bab2afdc029a289a6e0009ed4da6e9de9b8003506a37715cdf1bdb7b9a3a9db60c1981339bd9662f5de6bcf812b9a78, 0x616c1ad8d98bcd79ef8550ad97c55cdf2aa35e10e44b23473d9d018b6ed053da762387752b2136382e594a6eae74a6fd582bf83042289f21edc90e00061c11422800be17b6ad5fa5597f17a89f21f632ff0641a8dcac1000, 0x1751c1b83000d355b60a000c3ad95490f18100034d61c1a2c1000698c34385540016cede44b0016cedd5bcb7b551370006a0d45a3a9dbb577eee5edbdc181a25b0672719838d164ec999e20c11d6aed630227acbedb5ad, 0xbbf772ed5e06a178b05309600e0c7596d2cac218b0ba658cab0586219ecf9a332f4840e58c9c16878310d45671a10f06800b3179af3c2f6f810f0600061a10c2180061a0e41c80061c18705800b64594b2800b65524b696d, 0xbc2c0af9de06a03b583b03b5ec285d33c19f6c2dc5f0b31799c7457087844005b2a9285f0800061c17f0780061a0eb07000699742c8b0db3366acd86f622c4053b135a4ca2ce05e632d1c1d05e00160adc598bcd81187ded, 0x6338500030d0bb84c00598bcede48e612c22002dc598bcf60b06deeaa9782ee5dfbc3776f8b50614c082f5f31db6c181b07beb6bd9fb4717490b0733c63383ce0342c21844b2b7923984b0680061b51c206120017baaa5dc, 0x16c8b4969001656cddb9b3179f08e14bbed3987b50c2ad442f616bb8842eeab9604ef46c8a80e6d4c5400061b51c39873001524540a800151d08210001526a4218c2c002f730aaa9776ee61500176b09b3e68d8181cd9c, 0xb242cc59800c18ef58b5b8b3179af3b50bc2d3af15dcbbec2580554c2f84c758babdccf9a3308658ca81ca42c1633d8cbb1382adda1a1a8ace3421b8d000b69d8bb1000c36a3d480ef85c00595b37851085df0bcd39a83bd, 0x60857eccb10626cdc1f33868d1583133d8ac0018734dba6d3186ad36a41c038b096002e875b1e6107de2b000a9d836badf4b176e2f8550b3179af38a82da594b4b1671ad46ee0d97c02cc65c3377a002e7d9319632c005cf, 0x738e700030e11422800598bceef5945b1bb8d46aa350bdcd3af1604bbec022b32fc19860b69296f2c6b0361967cd14313bd000c381ee19000c59988cfc30001a68eac18002e830e69ac35a65d3b22d48382d269e1c5800eb, 0x5a8bd6a6d715fa2770d12962c2e99632a0c4cf90b242470edf0d800b6552586b4cba6d36e830ea9151d6d3525a4d3c38b1013abf4383130f0c698e83db38d14d386267c8591c3b7c34000fc1cfc08229769df739860005d4, 0xf14f70dad7aa35e2bbad45eb52ab9afd13b86894b16174cb19506267c8592123876e3a8005d4b65526e830eb22d32e9b4d61b522a3ada6a4b49a79608ac1c038b001d6c10afd99b3566d840ea612c4189878a7b53aba575, 0x4e6a9a9695c000d31532a600151d39a73001662f35e716632e19cae2b85700034d2b857000548a92b650b000ba96caa4dd061d645a65d369ac36a45475b4d496934f2c1158380716003ad8215fb3366acdb081d4c2588313, 0xc18c5494961612c585d32c6541899f60619ecc997db9c3022c7554daa23faf95752b8ade9f2fd323605ee8ae3290c8ae000b9f64c6299400173ec90ae15c002dcd5142d7cac5d98bcd79ef1d94b717c0ae3e02d26508e570, 0x646d17060eb2b835d5b8cf608c229f332c34646c0bdd15c6521915c001656cdb28b63771a8d546a17b9a75e260115997e0c2b8c698ee19b3ad16cf0cfb3ec8d6b800b3179af3dedbb8c3eefde03f0c16ed3501d6c12f1d94, 0x5fcb2e96800ba6d32a3d48b65525a6dd442ed3d50acb47b35165800b65525a6dd3a8f521a62da39cb4da7ad2544bf5639ed9232b8002d7c1b656cddb9b3179af3ddfbb578309b50bdcd1af0de21160e41f5dc60115aa68ea, 0xa92b59de800a9d6e2f85b9bcd79f06d75be9541dead72b8d3987b50bdd855a8dda0bd7d6ee33f68f7755ca42c1c0f18b54daa2c65a25ae1da69f078ba60f2b8e05719914b6fc089bf54fafe5f95f0ba17e58a5ae001a6ad3, 0x35c6b80034da9756555d4b000c342a855000c35a606c0d8001a6db2282504005b225b87000598bcd79cb4a41866e002da41000c342d85b00177adc38d2cb86c004c8b716e6f8551aa085a64000a9d556f93bdaa332000548, 0xbb4d42f0b3dc17772f13001d6c20d39c1686c26f954aaaaef6f856ebe890622d8cc3b114005dfc2f79ecc379c38506f05da6a1786ee5e26003ad841a77637991423275e1b02acd09610caa5aae35c4d701c713dd87400547, 0x1546650d3eeada45b0e800b2174892124001642e8938270002ef595b3777eed5e0bdcd42f0de2612c005d33d0c4d181cb19b39831910cf65f8530bad7be5662f3b79c3755622bbdbe05a6b744500177f0bde7b30de6f05ee, 0xbeef4c6b916001542a62f6c3e002cc5e6bce9c0b291c4ee9ce19cf9409878005f2be1542fa58db7377aefdda6a1789805e16122e99e8cf65f662f35e72718761f2702ca4713ba739f3874005474ee9dc005f4b1a4e0921fb, 0x85f874002da6d2da400549a903d222800bbf782f75da6a1786f13096002e99ee0bbb83ad845deb2b66c31346072c66ce1a719ecbce0b43c28b5ef9598bcf32222d820509baf8555aa16e6fa58dc3b87a1f0aa4355b70f916, 0x68c0e58cd9c34ecbce0b43c2985ecc5e6bce9b87508b202de4b2b8daa6f510d0c185ee34005dfbc1769a85e1bb9789800eb6097bb0bdde5af7cacc5e6bcebb55b8d74dd4f9b4df02b822ea5551af0bd2fa5702e4f50550c1, 0xc42002cc5e6bcef50550c185f880005dfc2f79ecc379bef769a85e2612594b3d6eace5a57aa3a72eebc4b61e000c384b096001520b396700177ef05eebb4d42f0de2612c005d33d0c433d99445c3b82eee0eb61177acad9b, 0xc344a895001886cc5ebbcd79dd78559610c8d71830183ecebbf7c4a002e95d63ae75c005cfbac3ec7d800bb003006000bef7aef319d4742bec1bf6c446b9f8e237a3890005d49e188c00592ba27fb11000b9f75aeb8fa, 0xc345070e61ec4188480d77483637123afc4a1b02ae269608a13b9ae9a1151f435dc4e307143d871a002c85d1bae4c71400061ad3034e27001662f3a3270189800598bce16c4ae2675e8c919000b2575ac9dcf15630a19e26, 0x17e2fc002da964570005dfbb5778ae0a8c362a000445bbf769a85e2601832f05eebc2c245d33d0c4d181cb22c1777075b08bbd656cdb19b3869c67b2f382d0d05e1466515b0bad7be5662f5de6bcf875c6d82c1a77dbcd4a, 0xc4154d19626434e31cb9a31690bc1024118365ec6bee4082d00030e0400800034d54ea9c005dfbc1769a85e1bb9789800eb611779848ba67a33d97dee0c4d181cb19383656cdd9c34f851995e6bceadf0e95c17e57000549, 0x404909c3ec7dd1d5e88cb1cd41c54000bbd77eed350bc4c02f0b09174cf467b2f22c2a2a5456bc177075b046117b831332257831c6b1f3be9bb05d95b36d181cb19b3869ce0b436458530bad7be5662f35e76f2ec4b2ab7, 0x6a17898060cbc17baf0b09174cf431346072c8b05ddc1d6c22ef595b36c66ce1a719ecbce0b43416c119912bc2915b0bad7be5662f5de6bce459c6b1f3be9b85415c1d554c45aa7434de45a1652d388217b7cb1b88460d97, 0x19ed1997b320738518cb22b3869ce0b434162a0b6e112396093b8bf4dd7c05a2b7c3b55eaad5054d6e539df4a715e4730a8000d31668e60009baf85da6a178af0de0bdd662f35f71d422c1461fb1919683938168002efdda, 0x5cd4fabcaf42b80016d48f22c002a3d4839c2d0005debbf76af0350bdd786f15dc60115b060eb6102a18b129634c770c9f7646ce01c8a800177ef05da6a1786ee5e26003ad8460c6137baef2d7be5656cdde7174cf705862, 0xbbd7758b0ed60f6c6f75f568f8398c9c00bccfd2103c68983da1610be6c0ed78cf34e2e96bdf2b317aef315cb0583708d5577b7c2b75f42d2e623305b0b6002640b46a3772f626ebe1556a854cb737d296d7195d56d56916, 0xbcf7796bdf2150d3987b50bdd855a8dda0bd772eedb162d7d6f98ed67ed1d81b074858381e5af632d10e060f19ed099ae100b77c55c8d94dd546bc5f0b737d3101652e4472b827748131c2d800150c3f0ab4e6a1769a8ddc, 0xb317aef35e78ce4ea843d1347157100c1b2e11710bfe6c4fb0461fb6e6df08a825aee68c0030d118230005f4bd09c2818c17d908881915b1868c005cfbae40c818002744e2c613a000d36d95495445700059db3c2a0005e6, 0x4c64eaa9b991120969f4f85faa46b9a40000c383e07c000306cb8456c88c80030e0b8170005f4be5546dcdf0bdd552ee5f360cc0af05dfbc2d402f5ad6169099f860beacbc94595b36d109eb23b3e2a18e303078c9c68a09, 0x6169099f860beacbc94595b36d109eb23b3e2a18e03c64ec0ecc5e6be5546bc5b9be9528d19bb19817119455bd09c1200f61f354eb82f4a7d80d71aeeab868c0026ebe55e02e232aa36e6a55f4be1782efd98bccd921107c, 0x12cd613b80061c29052000b3179a2c5034e0904005f4be17baaa5dcbe6c18e25e16a0c0ad6d98bd7798dd8cc0b8a2519458bd09c27dbd18ff3f9604730c8351b99bb0009baf85eeaa9772f9b06388c0af05dfbc2d402f5ad, 0x5b8a4400549b64bb574575b0cb614880069a39c738004dc116cb8c1aeb7d2c5924a9d6e6a6de0607552ee5e12b977ecc5eb4e0911c7a774643c481be86c40ac32c8e4ee002badf4b17782ef8a4ae82269f2fd229606b8983, 0x34753abadb9be9546c59bb8c84e09224118365d3bc221ce4548bc755235c151adb59ab5e9120722e002c95d140e81c005d85b55196b8005b535966800698a8d51800b6751ea4549b65612a7574b74b5148d765b2b62b6d85, 0xc4160892379238104b300061d6c820841001524b31240017baaa5dc0b6c56f9b06bc2d402f5e06056b585a4267f7d5985df0c0d12fb32f27ac8d04b3a38873c94595b3767c5431c6060f1938d1c0c572cc5e6be2ae5375f0, 0xb2575c5620500165c60deeaa9772f0b50bc0c0ad6b0399036985a09c0d662f3df0346116aad50238dc2dca16be85aac1575b1b111028b334520de9a70376002e9592344688005492d45a8005b24e868c00598bcf6e137555, 0xbc177da805ebe6c0ad6b0b484cfc3033c60d7d597928b2b66da213d64767c5431c1728241e327beccc3033032b97aef333a38845e640da2cd7c0ddd55b72ac67d3d1bd31fd56c731a8fb10290848245c002da9a6904005cf, 0xbcf3206d1e12cd7c2aad50aaf6e50b5f40f7634e80aa1ecef2b6d82c3e64802dfc8881fd77a2877e64800555bdd55c3dd54bb9785a85e06056b581cc81b577db8419b04094029d0001526a41d03760002db15bdd552ee5e1, 0x9d1375f0b723e6a754abe55e2fa5705e94fb01ae35dd57148800aa755adca740017baf0554bb9785a805b62b7cd815ad616c188b9acbbe1792133f0c0cf2fab2f251656cdb4427ac8ecf8a86382e41e33966181981d98, 0xbac94951800bb003406800be55e2fa26ebe1662f35e72070890213a8666e92013a00174ac99ba374002f8a6ebe1785a82b9bd2ac4dd8b9250572cc5ebbcd79c6a0f65235367dbd18e6ab2ad2cc3e72423eafe31a80221a91, 0x48e64c9d3ec4b5422110cc274002f9578be978181d54bb97ceefde10c0d101e3271a2ce6cc5e6b196388a9938ce6f1201930017cabc5f44dd7c2aa5dcbe77ade8bec274036c61d75464563d42248e91c0054748e91c005d1, 0x65cc0c1e3271a2825985ebbccac6f4992be2ae5375f05224eaa75b99f664de8e217d864c005e9563662f5de6aa33eef92167a362df6103844f809c1930009baf85e0607552ee5f3bbf78430344078c9c68debbcd7cabc5f4, 0xb1642f10903844f809c10b0017d0ddd54bb97cef095cbc177df63624b40ae1148e1e242e8dbf63e642c005eeaa97702db15be6c188b9bbbc2d402f5e06056b585a42bbecfc3033cbeacbc94595b36d109eb23b3e2a18e0b9, 0x6169099f860beacbda213d078c9d83128b3179abaa77be91906605c6e61700026ebe06ec2dd54bb9785a805ebc0c2d21315bbecfc3033cb2b66efadf364767c5431c172cb904b3065ed1181d98bd64eaa7575b737d2a8d4d, 0x484cfefaddf0c0cbda213d64767c54128661818ae598bd779ef8ab94dd7c02290b4e07edbe05cbe5546bc5b9be988310bfe6c4230480657869051485c000c34480900009b822df01837baf05dfaa9772f0b500bd7cd815ad, 0x616c0f0324267e182fab3c688cbd9813d250c8ecf8a86382e4c98c10b9320c90da4e059af81a308b541b811c42d7d0b5582b1b111e98b30b8000c9d971837baaa5dc0b6c56f9b0622e6eef05e16a0c0ad6b0b359656cd85e, 0xacf0c8648ad0001d84ab82270001875b20ec1d8005f469cd41a8ddcbe6c3de5b591e2255ba9170004cc6c4749d8478dce02216001a61551b0001a68d8118002f7554bb9785a85e0bbe16ecc5e7b2b66d8a85ebe6c09835ad, 0x17600580b000ac6f956eb317988b933308f4e2a10a198312800c4001662f35e78a6324ca567c0e27c63b7f6528e88b800bd2ac6f93bdadd7d187b4e6a0d46ee5f360576aedb03b3179af392428a42c8b9386eaf1c850ad, 0x2704ccc23d3214fb61092113cdd09c00061a2784f000be8f48853d36ea45c9c13800151cb411700159eb42fd188001deb4e6a176aedb03b3179af38ad85e310550ad0017a558d98bcc311e9133308fb5e9c5423c32c058c4, 0x15b65c9c2702485143ab750ecde5a98a90ea002a40a9152002fa5f2b3179c738f16a61d5e38b3b196388aa068ea690fab1c0ea00186d470ea1d4005971837cab75b869cd41a8b0fbdc0f1a3ddcbe6c198135608e00c0f8c4, 0xf11ba0b1274002fbdfc5c24e0003c76ea2dc5b800a2b70073800698ad05680069cd119e30fbdc0f1a8351bb97ceed05cbb6c0da38d164e832fadacb6ace6fb30261616ecc5e7b709baa754ab057c4465f2aaaef6b75f4, 0x6a3772f6dee68ea76d8302b5ac2eef860688cf19c9c660e34593a0c64d6aecc5e711c8713744b0eb60af888c15b6faa80e777b546a6df2ad62dc3b0a4ad44e09d5641898243eb4171e9ec9211c6a62a44700012cbf89d13a, 0xb577b2cc5ebb7112c3ad6eac952eac8b7ad62b6df3bdb8387eaf5775e64eafcd5c28abd051d3ead0e64ef28024a4e6472b1bd3208e78a3000c34518a30015bec4add28a002ea2e75c35049d000b676eae1d6416e001a85da, 0xdc555cc955000d30ad955000c35a606e0dc002f85b9aaaa76d5dea182a0022d5765276cef00e806514005cfb2403807000778dc05513a0017c0320d46e0494003506a3772f8d82be885af6dee53b6c1815ad60d76aef860, 0x216e5851800118d41a8ddcbe360afa216b1aa76ed5dfbdb7b8305b0604d109eb2fb5ac2d9e20cb6271983d98bce28ef861f24a4e83e56da9f6e6aad6a15a514aa95b2760d9cc836000c341b0360017a958d368ea6e8ad800, 0xbb97b6f7060b60c09a213d65ecf1065e7b057c446036bef7f09c559be04949d07c147546b68ad5df5543dd57ac4b8c1b000bb577c3e5f0c017dda8ddcbdb7b94edb06056b585db138cc1ef5598b72516aad635622b57e89e, 0x38cc1ef55ebbce0d937578be02b55c8daa995c6aad75b7242c3e13a2765169f6035cc20dd483600177ef5598bcd79c502fd75960c909b4c110c8a2800bef80044af4af24ec0056dc3f802b32fd2160010b29d6a176aefb51, 0x6056b585ddf0c0d119e30638d7b137578be02b55cd4caaa5157f605b72ceb000186829ed4d9b90b4a71d65660f856c001f839ed41a8ddcbd8bfb029f2920514005f442cd42ed5df6a3772f6dee0c0d119e20c53b6c183302, 0x6829ed4dd293286e42d292652d640718526cc72199de40955d402b19f31f5e883600085aed5df6a3772f6dee0c0a76d85abbce1d6f8125a984eaaaafe0f828c3ddf7bf95b6abaef5c75883a8006a1769a8ddcbdb7b94edb0, 0xc183ad930750017aacc5ebbcd79da8351bd976aee33968f77ef69c653b7b983dabb596c6d80601a2c098333c688c9d935ad27a83185b2fb6c2390b5f4b1a0d8add82be22303a8adaa2ef6a61455fd8159d5f7c0f8000c5b7, 0x64a7e079b1e326002d95491e63cc005e167ad16ee351670d3aefe17aa8c00b0b0466a36cb412a2d4c918f445324002ea3682d40009ea0c6125a0002da7085980008e146cc4ad800a8f520b60a3001526a416e11c002f0ddc, 0xbbf552f706267ad441cb38c2785ecc5e72b6de4b361056e64cd219300167ed5dac348cb4d3328b6f6d8d2000b2249acd59b657676cf1a4001786ee55469c1d580161608c16efdee0c584ed5b5167185cc90db38c344b533b, 0x3582f58f3251769000032965a6b5210bd676c910e20c6808a4005d2b2605d0e000b5777c1c9f5348cb50320600177f0b9acc2cc78de0ba1788319220600177f0be104866f0fa800ba8ec0de00006d786ee34e0eac00b0de2, 0x61c28450800be1662f0ddcaa8d3aefe172cd4f986351bd4b297f1efbf5272fcaa70c8bf2ffa77a955717ea39456bc93dce5522001a62bc4f6002aa2a62c8e413b80069951ca0140000c95920bb27ac799a9f838cced23800, 0x75ead15e2aabf97e57e5ff5b037cc6b2b6d156816b8400175209368001751b5b2b001662f35e7864f78ca2d800134287dfd57800186830568001a62c8524003085f0bc3772aa5ee69d77f0bde75237f2fd0a147aebd48800, 0x71a0030526eb917bef85e1bb8ade9f55469cc00b0b04bdd77f0baaa5537f2fcd5e5f97fc6fb2b6d00b5c6000bc3771a73002c3662aa5dfc2eadcb314060a4a097168c21829375f0a7cc11865e2bdd79d48d715faa491cd83, 0xbb8d3980161b31552efe1756e598a012e2d18430526ebe14f98230cbc57baf3b84b917bdc63971648e5b3d6571a285c7bde31ae10005e1bb9551a73002c2c12f75dfc2eebdc6abc594395c7b970017520a38f000ad019d65, 0x1829375f0bc37715bb4e60058582d54bdd77f0baaa718da195a91786f1c16d71b9d736af5cabdef800030e69a1a9e380061a0a9e1800a7d7aef30b2473607116087e2fa5e8b99760ef0002da9e2ec000548360e64005e1, 0x69d77eee554bdc1899e839c26d459c3450eac15805e22c2c318219345290f085e740d829375f0b3185d5b966a7d6ad202471a2d299a96825c4a18f445176c558d140438d01c2621778ebdf0397bdf72148d71524ad15e240, 0x7c0a455e0e5178002f0ddcaa8d3980161618c115bd98bbf85cb35ee0c4d159a92e77984ed5de262a5018292867a5a30853ec149baf338f820b29e8e28578ec15538c732cad48be978e481f22910004b8ecb3172e0001b5e1, 0x5b569ff8a11442a860d83972650da3e95220001b34e0eac16f0ddc6a377c1cb384807dd9d9f8aa97b83133dc26d15805e22c2c3182193453842cc617bce8195b966a7d6aed60bb62ac96db14017834622db766ae10b4621, 0xbdd77f0bdeb522815c21141caef303d835fc7bead5fa8f20b5da291001751da3b4001662f35e73292c2191a323cac638cec53eef00034db64a7d4f800b3179af3b8f7d2480f7c323706d2c1b8400185ef55ebbcd79daebe8, 0xb3179af39b423d0c9de000b0360d7eb840001b450c71bf47befe34a000c39a686d0da0029f55460977ef7062bd779af38d1694cd4b4291180ec2583d10b215e3cd83368a440030e0ae15c00548180300003053f17c180554, 0x3f02d121a06c149baf859856e59a9f5abbcc2f148b256484f58b335280d29c23e07782a8608ee7d32e4650bc0017616d5cfb2632862d44194002d90ee1dc0005a26ebe1552f75ea708ef238a921cb5c6009da1455cdf0000, 0x6767e1863044538430526ebe14faf55e675e2f15a03371b606fd5ef7784cafe5c8864b2ab8857938cc032277178002f383669d77f0bde1bb9552f706267a0e709b51670d143ab05601788b0b0c60864d14e1075e900fbb3b, 0xbf8aaafd4d147aac2b8bb8b901aef7b9eab0f0df0000ba8ee1dc0005b5762c9237a8c8d5a5000b576b1945b7b6ca440003669d77f09de1bb9552f706268a1d580161b3185ef3b51072ce19ede23268195b96672ec15201f7, 0xaa8d383ab002c2c11865e260b77ef706267ad1709d9fb56d441cb38c2f662f5de73268195bd3e2cc8a5200b472e2f1488a8473605a53e0281656cd8bc001607116088f37f521e10c149baf85e1bb8ade9f34ebbf85e38aca, 0x69e1c475b0027b0518831307cd19920d12c21e0618dfa851417e14fa82c48005d7ba3641a630d69b526d90788204c5e735431a1a43502dab54556a878000b6a262400007e09433b66a718c9800698c34338670000daf0ddc, 0xb31799f4b8f732901890db7c0fb80030e0d0f8000547a90c36e85d1b2175eeb5d2a936c9a6871620299898775a703528930796d4cab12031a09e3bd4c3acb565026e0d01a0005d3698c36e834dbaf64ee7adaba81c1892d2, 0xb56c56cfd95b362a182b31250c785db2d2b63cd8203968a5a1920d14dcd459c617bd579c59239b035c6a5622c10fb9ffa44238fb5cc8d46bd1d036bee001524fcbff000d3980305251786efddcaa97b83133d68a5a0b0b04, 0x4844a05431e1763cd9695b7dd4fb01e02c0036d57622c102b9e5be02ac635ffc033fb532ad37a102fb8005d1baf64ae91fd3371dcfe800ba575ee8d9023a4c63bc03000d3aefe13bc3772aa5ee0c4c02f1161618ca12133d, 0xc4cf5a2b51072ce30bde77fe7648e39982455964b89ae21b2108005b4e25c480069ab2564800bd57ae4bc8c53f048005824dd7c033de1bb9551a73002c2c11865e260b77ef706267ad1709d9fb5785ecc595650cc58ad9b, 0xaa8d383ab002c2c11865e260b77ef706267ad1709dab6a20e59c617b3055964bdeae21b1c48a34522ee261bb168c7a26000be17aaf5be98f2e787702d786d8df6d5e03d1300030d03c078006004dd786ee16169d77eaa5ee, 0xbcd037108db7faec06a0d164b190000f388ac962a000bfa815f8c500000d83a8bc7dd609375f00cf786ee55469cc00b0b04bdd77ef55eba7d80f0160056e36d57622c102ba10c4c92ea9d3a54f11787e26000c009baf0ddc, 0x57aaf4005dfc2f7f1da23c8ca002e7d93bae30c61800c118881b5e1bb9551a7075600585863048982c85e3eeb049baefdee0c4cf5a2e13b56d441cb38bd57aef3c978ef049e89bb168e658f4548c8ffcec91c8c8002f55eb, 0xc458222834abc4cf5a75dfc2f7a9f8c7d18637d58dff03b85b0832d2b61e6fe5f95f80740034dba6b6969b5257c53dc38790007ed385e1bb9550b0b0c69d77f0bbb38ca53d5eb7d08a0743c842a160740030e0f21e40034d, 0xba6c3437b4f5a6d4a338a6626c058bc7f3f0cdc1e83e64b2080031f63a49a3f8006981c0af8e960919c0034dba174d86b4c14e1c589b4f14c57985b031d02f6d703b078c981d8005b4e1dc3800bd7786ee5542c2c31820b2, 0xbb1752c9547ba575ee8d90472c41803050de2983bb4f626b4da92c88ce57d820b29042f59f05d0c4346da345668cd6dadb607c4a09edb763ace18f0171e8d01b5b6a4780c2a1c143384b1aa11d26253e3b830001741a634d, 0x601bc530779042b1a7b135a6d49644672bec10590bd67c174310d1b68cf5a2b3466b6d6db03d07c4f4945b7634ce18f0171e8d011e243a7f50d969fe3385b20a1f96f44749894f8ee0c0005d069b74da65aab27522a4b0d, 0xba9762a292c001786ee55469cc00b0b0c6082caf133db56d46ef83967185ef55ebc2d840d232d2b61e5c38df4f6ff595c071dc0c056000b9f741a6dd3698c36d5593bb164aa4547ba9526e95d7ba36411cb01076c4180305]
private def sub_c_0_1 : List Nat := [0xbf2bf17458a0cc002f5836bc3772aa34e0eac00b0b0c60913059622c11141a50bc7dd609375dfbdc189a2b51072ce309e178c81940ee28158ece32b7a0ccaa95f3972817deffc715f8e64964e994e57c0e800b26a4caf800, 0x3497e91e81d0000daf0ddcaa8d383ab002c2c318244c1642f2c1067bbf85ec0d7103a1b5650ac338002ea36d158002260bcb049baf806706d786ee554bdcd3aefafd52407703b845fd53045d4db7353af92f4af17d261dfa, 0x600585825e2b56d46ef83967185d492ca1cb5c4368ac8a8c78d2610486198ce000ba8ed83300006d786ee35169d77c1cb38aa97b831075600c14b0993179609375f00cf7899ee13b5713033581ae26700ec54594c7afbdfc, 0xc2f7aacc5ebbcd79efbdfc5557ea4bc1254e1905a31e8a87e57ed66b7355445ae23fd578508ac750651e1c328ee4c949800ae35cd7e9fe001151375f0bef7f2fd5dfc2f5c6a50a1b722b2b3112226c94fc800bc3772aa34e, 0x5fc7f845d50aab87d0b5f4b735b6baaa75e925ebcaaebfebf175d875900017ea6ebe1786ee554bdcd3aefd4c93822d53d4d4e96e6fd54ebf37c97a2fc5d15e2c55f4590001de5824dd7c033de1bb8d45a75df072ce2aa5ee, 0x4e8b20005820ced383ab05b5667149e07b02e11641f13dececce000b049baf8067bc3772aa5ee69d77ef53bc526b22b8d4a5fd6e6a649c116a9d5354daad5455baf8aa4a4c005824dd7c033de1bb9552f734ebbf7aaf5ac8, 0xb561899e875600c16f11616082f033d824dd7c0c981d3394fb01e02c00adc6daae778b2180aa792e55a21ad8176c78fb8b46d75c43601d000b69d1b6b0009d2a788bc3ec04005f0bc3772aa5ee69d77d7f2c9a9927045aa7, 0x4e57699c350c097aaf5c562c2c318220a1b6ca148b1e8a80db1160815d25e10be92ac1b206b99712f44a03f19d030c1b000bd5662f5de777925cab4435b02ec1b000bd5662f5de706d785a75dcbbed46aa61707384ef7338, 0xbb4d42f6ddc2c2c119a8eb250c145e00037780a9f5eebdac3eef86267b769a85dcc097aaf5e0892e1b1cf36b38c78664081ab48ed84961608cd47592860a1d400571a7c077075eebdb77301aaec04c3eefe13b5616c3133d, 0x54e0d964c97c10ef01b000b049b80ee0ebdcc3eefdda6a17c2f6ddca7cadd80aa7c06abb01613b5616c3133d4e4ce3025eab317aef3d7106c6ecd607577925c3636b38c7845e30960090f060eb88cc60958360017b987ddf, 0x6da001375f061f77d7f54c116672fd5f95f8ba164551af16e6fa54aa9d6297a2d80017c90b54eb156e57c54d5900003adf2aeb7e0ce000af130c3a800b049baf801dc1d7b987ddfbb4d42f6ddcbd57ae9f603c04add57301, 0x5949368d6220664c9bfba3000b9b01dff5f8baec3b6d0000753960ebdcc3eefdda670d42f6ddcb049baf8036594b62b89fe5fa9a445d50aab87d0b5f4b735b6bad5b5e820abc9e15ccdb553d1a06c003075eabd69340f3aa, 0x648c786926b3771c49100069b6c8690d20016ac2ddeebdacf5a2b0fbbf769a85dcc09662f3d3e5fb5c7052062b6e0cb3161754002dc60ebdcc3eefdda6a17c30fdb9aa085ab6aa7a98bfaf6ddc4e5662f3d5bb06db69f557, 0x1a315192b241e24f527be28464e491000a928490900006c077075ee61f77f09dab0b77b43133d68a9caed3386a177302598bcf6e2f854c5fce8c513aa56e784faa06610690ad8eb1b6de5c1b823245a9ff9562443462a325, 0xbbf769a85edbb83af022b71b65a89c80006c077075ee61f77f09dab0b77b43133d68a9caed3386a177302598bcd79c91555a9cef6f85f24dd5bb055f43ea81aa99a42b6de5c1a122c2c31821664143ac6db28976648b50c1, 0xc4cf5a2a72bb4ce1a85dcc09662f35e72447822b161618c11050eb522c158f4542734f8b315b72e81b0526e49ec95920bb27a8312b26c652cd5a02999de68d58cf8244002cc5e61a22f634b2d4862eda031a43893c0030f, 0xbbf769a8604754558901338e2ea800598bcce0a2506c5686da38baa0016c85f0be00132187ddfbb4d42f6ddcc14add3753ebe07f97f5fabf2bf1742c8aa35e2dcdf4a9553ac52f47460001b01dc1d7b987ddfc276ac2dded, 0xb569caed3386a177302598bd779c2d836244e8cfaa064e8ca4d215b6f2e0dff961618c10b320a1d636c9c992650c162a0d163cc95921bb3523485f34075552adc5b954e3b93f2b1834f46382aec06b29362999d80d80030f, 0x634c5000616c20cb5d5000bdcc3eefe13b57769a8062bdb7730215b56a598e35e32c2c218a0eb56a001a75dfc2f786ee55456b78cb092b628c2075ab5000cd4b308e56a001a62b52440000ee0ebdd7b587ddf0c4cf5a2e13, 0x27a83136335680a6674b99346ac67c3d17d13f061c1a0016ad8d3253f093d8f3ee0016aef730fbbf769a85edbb983075b04bc6cc58a96d76c002f75ed67b6ad87ddfbb4d42ee604b3179dbc96675578cb0b1466315b06129, 0x3b83af75ed61f77c3133d68b84ed5a72bb4ce1a85dcb3179c1b0672454f9652b5628e5ddb30060b788b0a06618c130520a4dcca148df0280fba0d31e3762f0ee8d1a98c91359f08e20d80026ea7d7aef345449e2ed92329, 0xbd77f52f4a5933578618641a8f0db142300183af76048e09792fd5e742f0e10800c1d7b987ddfc27769a85edbb8189db3002c2c3105328280c11a2b974e4ce3021bb1791c0e30d16489792fd5e742f0e0d0005b4e85d0800, 0xbdcc3eefe13bb4ce2f686267b6615ab1476cc15a8300bc5770b0b0c60882948bee650501d534572e9baf85abbd57ae0d31e49e2ed9232d6526b610b998473a061c468e6fb06a41a001662f3a703f6ac5be04588c002f85ea, 0x600585823050c4d1709dabb317998f0bc25077468c576483052f3d57b388610800c1d7b987ddfbb4d42f6ddc2c378939338bd5662f5de7720df1268aa8e6d5b146216c40b64c9ac250cb5ec8bb720000322774ee0013960e, 0xb1b5d6bca5a1cd478730004dd7c3075eebdac3eef86267ad15395da670d4309ddcbd5662f5ab5628ed980305bc458586304414ca148bee8345913bb9003d1ce10a4f176c9196a5e35926527800c517b987ddfbb4d42f6ddc, 0xbf97dd375f0bf58013960ebdcc3eefdda670d42f6e04bd57ac7308b5c49dcff49960a284dde0c628c68f90e6001751d13140017aaf59dd5c52653b8004dd7c3075ee61f77eed5edbb89caf55ebaaf542aaa4d42d7d2dcc73, 0x5549baf824f0ce398fcd57aaaa980e800c0e9df075ee61f77eed350bef829375edbb8adefe2aa0ce398322a7be17eb005abc089caf508b3fc285d59dd8ac585863044143ad48b1e8a87e456292164a4cfc8007798213b800, 0xbdb7bb0735168f7d6d8302b5ac2eef8606897d99c9f7522ce9048e60000741b5e1bdad42f7351bb5839a3ddf0c17d9a201d001771a8d546a17b9a7619bbed1431036000077075ee61f7b6efddcbb584da8036bef7f3052b7, 0x13e43dbbbab000c38280500017aaf5df088ce4092c198e6f45d10001822aaf80d4aa17f90b5f4b1ae4000350bb577ef55eb4e52603e0f66c4a4c005eabd61906a3624e4002fcdfcc077fd7e24f001752939f9001785a85da, 0x1662f311730b129e90ca30a00033ded60cc089431c2b9784fc8c3bf8d42ed5df6897d8e231a27b7aacc5ebbcd79ef888c7456e225dbe1ce14146bab16f705ff55cabc2a86097085ea3400350bb577da25f660c7118d529, 0x6a633000598bcd79de98cc8662d459b2eb1849c8ab1c16a002aa5dcbc3782efe0e68e181a2350bb6c0c6d2b9b309c1de5826ac0780f84508f55401bbd778000fda70b3179d375f0347542a6216be9636ba985878f4c59bbc, 0x2517d6d65b6666c2c5eb391983c6f80456e0330003066044a2f75e0bbf662f3db8a9d556f93bd2485c2b756dbe8291ba8f122ad4d8e041b6e473030f1001662f335608b6e2a754aaab7c9ded6e16a45cc23d2195128208be, 0x6723695cb02b317aecbbbc199609375f0346116aad50a99064e85b942d7d1e89e1b1b5d5f61036eb1cca11857a633000554bb9785a85e055a195d4b750017baaa5dcbc2d42f05db6063b583302bbec8f073470c0c9c68b32, 0x5deb8eb1185000f46aa5dcbc2d415cdf0aa085adcd4cbd2ac6edde0bbe181818d1664d106d598bd779812df7c3e636b687c6eb1cca13d28a6328c2800bdd552ee5e16a0172ed85bbc0c0c76b23c1cd1d938d166777c30344, 0xc1cce5a3b270c17d45e8d1b58ccd995b6250330c2db84dd53aa5555b057c9de8f1adc2d4c23d28a63285a8005637baaa5dcbc3782ef860688d42edb031b4ae476b02be1556a84193a16e50b1e130adc03e07badb87efbdfc, 0xb576b19e15cbd67e6470c3376ce80c3285236d98e24f0a6a4d375f151a33078800bb4c0ad6b03617662f35e79903685a8aa1830bdc826e1e360866000bdd552ee5e16a17802e5db6063695c8ed60cc0985ddf0b7662f3323, 0x6a2d1c30344bed7d6d830603b6c5815ad6667118d5fb6644f6d5dac0b96d8665f15729b8ff5f0a537e8e8000a7d80d71985001785a85dabbf7b6f760e6a2d1c30344bed7d6d830603b6c5815ad6667118d5fb6644a09eb0b, 0x89639edf1d0000616f0b50bb577ef6deec1cd45a38606897dafadb060c7118d5b16056b6fdb036176ad9e15cbd57ad375c8be17befd529ae6e11662fd2289de464973763519d400030a454680030b785a85dabbf7b6f760e, 0x2516ac7331c172cb999dac2b966102e2120c90701e06140444c73286b36d833d82198ae4ce1fe51a002f0b50bb577ef6deec1cd45a38606897dafadb060c076d8b02b5accce231a6644f5939d015a19d46df15c2231d15b8, 0x154305dec2faac310b89710017b6f760ebc2d41a8b47beb6c1815dabbe181a201db5acc89edb16676aed605c1996d866000bef7b6f760ebc2d41a8b47beb6c6ed5b06056b581b0bbbe181a201d6644f5938bdbecc699e306, 0xae03e52d800bdb7bb075e16a0d45a3df5b6376ad8302b5ac0d85ddf0c0d100eb3227ac9c5edf660cccce231a6784a2d5b1c172cb8789d0bef7eef5598bd779af3d82be2231d15b889633056dbe1cebcdd58b7ac9705ff55e, 0xbdd839a8b470c0d12fb5f5b60c180edb16056b5999c4634cc89eb27250c0ed5deabd6c70b8a6e4e496c662b94e81f07b3622e2001375f0bd57ac56867b9111af7c734b77c90b56c4b6001375f0aef546bc1154b6bc2fa422, 0x61c2452d8001e2742fbdedbdd83af0b506a2d1efadb1bb56c1815ad606c2eef8606880759913d64e2f6fb3066667118d33c2516ac7331c172cbafddeb2e380c5011131cd99ada772fee11d59710003c4e85e16a176aefded, 0xbecc19999c4634cf0945ab1ccc705cb2ebf6ce4ae598bcc3c4e85f751a5c4158924b6a4f0181baba2808898e6746edba9b93e912a319d915a170788006357aaf5bfd6bc304772b18fcdd40030da8e06c0d8005b544549800, 0x1dc742fbe07bf49de94c87af6ad0996226fe74000598bd779af38a02226397e37f6b24b1000fb3aefc5fb9b9235128e8000a99569561710017b6f760ebc2d41a8b47beb6c6ed5b06056b581b0bbbe181a201d6644f5938bd, 0x9def5598bd779dbf8ae400ff63e8eec50fd9e711a51a002ed303bbf662f58a0222639ac8da72cbf6c0c074ee7d00051588d7c1a85dabbf839a8b470c0d12fb1c46357d6d813d64ecf19cdeab317aef382b124fb301dff, 0xc4f786f6dee6a176aefe0e6a2d1c3001dbeb6c6d8302b5accefdd15be05c694d7b0cb11981b0b688cc89eb2717b7d9831c4634cf0945ab1ccc705cb2ebd57ace85fc3e98093b98d51a0c43647d8e98a2fe8d488eff4571d0, 0x6a176aefdedbdd839a8b470c0d12fb5f5b60c180edb16056b5999c4634cf199128b563998e0b9bf6c0ef506578f89e8adf088c5c694d7b3a0817108deafabf700e03c058004927731a01d5615124b11e3a2003a000078bc7, 0x1bc37710a05bbf7aacc44651a01d5485c29d11c57236476d65e509a51a001a614e29c002f8171bc2d406eddabdac0ad6b031bd5f56662140aab0a892588f1d10028d00028088afd6b219ec15713e8001a68dd1ba00078de1, 0xbbf839a8b470c0076fadb1b60c0ad6b33bf74a5a25f660c7118d0dd60637abeaccc427419e3322516ac7331c172c2cae598bcf80946867b04172218ae40144cec91c7962a5468004ef7c0b8df95f7785a85dabdac0ad6b03, 0x6ea002f58a0222e11b327751a002f0dedbdcd42ed5dfc1cd45a386003b7d6d8db06056b599dfb1e37c0b8d2960ccc8945ab3883998e344becc689eb27607663108dd1bd5f4fa60351a418fa0001e37c0b8de16a17b6f75da, 0x21ed64e80003a03c6f6deec1d785a835168f7d6d830660576aef86003b6b599128b576c5999c41ccc71a25f66357ec9eb27679662f35e7be05c6949f451b8093bb7515e652191d00017aaf5b667fa0c4773f17ed8a08d3ce, 0xbbe1800edad6644a2d5db16667107331c6897d98d1d031a5c6f826ea9760af888c13e43dba1d00003c6f6deec1d785a835168f7d6d830660576aef86003b6b599128b576c5999c41ccc71a25f6635660e826ea976084609f, 0xa9b57adcb75001802f0b50bb57b6f75f5b60c0ad6b03bbe180ae2cc22926d4d87c1ec169b1b75001785a826ea977c4fa529a99455deaabac0aec0034c576aac0034d5567d0000f1bdb7bb075e16a0d45a3df5b60c19815da, 0x60c4a2d8b33bed6aef55fb388c687331c1e274303e004eeaeef8171a52dd45aab95587fae42a9bdf5785a800be15410b5f4af02b45ad55ae23dadc90b16a002f8171bdb7bafadb0bc2d42c15f11187d092b75afaab5602ab, 0x886dd4005f02e3785a85dabdb7bad8302b5ac2ed8d98bcf7c55caacae6740ff571c01824c6b414868ee21abb0017c2e42a9bdf578e8000c2d819a08f10017b6f760ebc2d41a8b47beb6c1815dabbe181a201db5acc89eb27, 0xbce2b46d2adaab5f6dcacc720e117e9144ef5ef13bab9206edd487c0c926dd580031a281acbab0017c2a8216c0187eb687c274ea91dcd5720002a85f442d76ad6b0bb3179ebc0ad55b556b8db9ab6bf704e0068263521a3b, 0x708dd4005f0bc2d42ed5edbdd6c1815ad606c2c5edb16a2570b8abbaa0859bad823e8eae645515536e6bdd5e5815f5662fdc13801a0baa4773555d800be05c6f0b50bb57b5815ad606c2c5eb0625177da8dee2b97aacc5eb, 0x666c0efb5ab2b97aaf5d51744e113bbbc91925ce78641aac69b808c708002f0b50bdb7bafadb06056b6ed598bccb30ac3968c6169de0009917c1d5b06bd74f8c29db91cc70e78ff634e89d1000bef5430fa16aeeeac00602, 0xb5acc95ddf06884f6d8b336076aef55ebbcd60a2338415a3682e55574419022c739f4f45c2000aa085afa58db3179db80aa182df2ff142744002c15f0aa085aa65edbdd7d6d8306605785a85dabbe182d6b32250d109edb1, 0xc8ea1c20006ea9def6deec1d785a835168f7d6ed5df0c0cf00edb06056b59934427ac9c5aabbbe0c0d835f6b62ce4ae598bd7532a838442d7d2bc0ad1b43318d3de39e562460cc0017b6f75f5bc2d42ed5df0c0cf2d8302, 0xacab324649739ec68730d4800e88003754ef7b6f760ebc2d41a8b47beb76aef860678076d8302b5acc9a213d64e2d55ddf0b62ccef55ebbcc2bb110ccbe2ae6b99fe5fa19ee4446bdf1f5f6d65ab0f4460acc7873e24b85a, 0x708e88651148644c9de54c31a5614dc77346f4558cfa708002f0b50be2ae6b9bbc000dd53bdedbdd83af0b506a2d1efaddabbe1819e01db60c0ad6b326884f5938b55777c1835f6b56572f55eb1997c55cd733fcbf6e45ef, 0xc0d100edad6644f593b0360d7d8ae598bd779af38ca15d0c89918da98ef07248ca266ece7d5d674e88003754ef7b6f760ebc2d41a8b47beb76aef860678076d8302b5acc9a213d64e2d55ddf0b62ccd8195cb317aef35e7, 0x198001baa77be1785a83cac035c6b2dc8bdefb800600be17b6f760ebc2d41a8b47beb6c1835dabbe181a25f62b97aaf5c8c92e6ece7864634ce86a55d6e544c18bca001801baa77bdb7bb075e16a0d45a3df5b60c0aed5df, 0xaa3721b1df242c170550c1b170beff142576002f80b5bdb7bb075e16a0d45a3df5b60c0aed5df0c0d100edad6644f593b06beccf0ae5eabd6aedbaa77709801d10ccbe2ef1f72cc91925cdd9cf0c8c699d0d4abad8e89831, 0x6a0d45a3df5b60c0aed5df0c0d100edad6644f593b062516c599b03b577aaf5e03c058013b89f5fc5c6a655aad2f2af8ab957759700d4d1f2dc9fe87c0c811484498562248bfbed7344d15d800bdd7aacc5e6bcf6e6f787b, 0x39e9e0005eebeb6c1a85dabbe181a233cbd57add10aa182ac639dfd95430db305305693dd1000be0c19811286a176aefdeab317aef3b720f81164c2b1bf4fb53a13440019dbfba20017defe2e2708000665f0bdb7bb075e1, 0xb62ccd85b3cb3179af3d4cab4ae5c22783729dec0afd8c648c9a32e4868e9a0e0696068d58d014f0002f854c6a176af75f5b60c0ad6b0360d77c30344bed6aef5598bcd79c503a20c8d8c550c11aa35217d4d634c54a1278, 0x68f7d6d8302b5ac0d85ddf0c0d100eb3227ac9c5eb062517dad8dab678ce4ae5eabd69e0a2afec0ac68735fcc0ec713bc8c92e6ec6a33a7fa06102906682905d52780017c2f6deebeb6c1815e16a176aef8606896b59913d, 0x3b6b599128b62ccd85b44beccf0ae5eab3179d3c17128abfb02b1ac0e9de481bb234ce80c341754470d184117cac5bc8654e51d09962286c9c800277bd56606a2727db884993cb4e40015d8cc16b785a85dabdb7bb07351, 0x572e115dc329604d0d1ba219800158d01744002cc5e615c2c51d6028c6cb8c72bb001784ae5eab317aef35e75fd81703a9b4ee2b8d1c325624ca7c47d7a29e0000ccbe02d6f6deec1d785a835168f7d6d830660576aef860, 0x91c9dd2db9e576002dc5eb4e5592a5b750d92313ba78000d42ed5df13e1b703c904ee9c8005edbdd83af0b506a2d1efaddab60c0ad6b0b16a3c581ddf0c0d100eb3227ac9c5edb1666cf2cc5e6bcf7c0662721949e2a655a, 0x6884f6d8b33bed6ad9e15cb317aef35e7082de48d27875eaede500cc0f80ac09d75fc8017ed4ca0aef5e8aa3a9b1e8569d90b8f2800041bd77993b8aec44d785f31a62a514ecd058f2f45e50004f0d42ed5dfbd7566a5b75, 0x1e379de511c23579a580cc4dd7c6ef8606880759913db56cf2f580cc0f80ac09d75fc8017ed4ca0aef5e8aa3a9b1e8569d90b8fb8000cc4dd7c6c15edbdd83af0b506a2d1efaddab60c0ad6b0b16a3c5835df0c007599128, 0x6a0d45a3df5b60c19815dabbe1800edad6644a06630b16a3c6f3bca2384693c5e69609baf8d826884f5f727715d889ff2fec0aa6df7000bd779a82b747a3885f8bfe0017b6f760ebc2d41a8b47beb6c181306bb56b5858b5, 0x7dc105bcabb234aec005ebbce4725291a18614d3c3667dc000665edbdd83af0b506a2d1efaddab60c0ad6b0b16a3c5835df0c0075991282b97aef35e77952c08e11a7dcdd55da77c4406e3ccef7a2f280015cbc37b6f760e, 0x187294fa627a2a5c00013dbd5662f5de6bceff5f88aa182f4415bc35630be7d55c2e05c000350bb4c0ad6b0360d7aacc5ebbcd79c20b79234d785f31a28b531ba3bd2498846d4587fa305f70004dd609a8351b3179ea5a41, 0x6677d8ae5ebbcf1415d8577dc4708d17073cd980de218e2dd302970000076f0dedbdd839a835168f7d6d85dabbe181a25f6b62c0ad6b336162d4788cc4dd60af8b3227ac9de50ca2b8c189430317b7ae282bb0aefbadc170, 0xbc2d41a8b47beb76ad8302b5ac2c5a8f160d77c3001d6644a0ae598bce9dcb8132c44dfe1b2782342d4005edbdd83af0b506a2d1efadb060576aef860688076d6b3227ac9de50ca1989baf8d826162d478b0317ac18945b1, 0x174ee85a016a0000e8b5bb8d45a834669c0e6ef81d000076f0ded6a17b9a8ddac1cd1eef860bead12d8302b5ac0d9913d64e33137582be2f28650b5c0f80ac0b7513ebf97ed4c6e8ef46d54d16a0006626eb057b6f760e, 0xb2acbd8ad9bc298442d867576001a8b5069d550b0928608c1475a780002d6d41700002d6d38cc000c35a60b5b4c2d4000b5ba174ed28b50002d6c8593b482d4000b5ba373ed18b500164ec80b5b442d4000b5ba373ed08b5, 0x7fc001945a97dc001a8b50bc45859a3ca000d45a834ebbf552f760403a332f3b09601830758cf174c12f1d9565ec559659bc2816d21067244ec42d80003a332aa5ee6a2d41a75df68c0f991a78601830758cf608ccaf188e, 0xbe1552f70678349dda8b502c2d3aefe04bd57ae10d3ec06add5730154f25d64956ae2e24364220009baf83516a0d3aefd54bdcb296c1feae222d7ed55aa187edca16adb27553c2100181f013755b106800304bdd810b3139, 0x68c0f99bb4564782d5d85bbc4585e5329666c31822421d62f5f759c60b658930a39043cdff067b049baf8422bef7f15b9dd55555eaacc8aa09f5535b942d7d158c73935637145fd1057f9bd2110b6002d9211422002c126e, 0xbc2d402f5dabbed46f6dee199776d6b156177cd2132367e182fab4465e4f55d80003a330b85dc6a3551a85ee69d77c2d836c26189915a968acf7063316425a02d800bb8d45a834ebbf552f760403a3318c970bd5662f5b3e, 0x5fd562b9cae8460013701d19816ef685cb917bef82bb662c66f0b50bb4c0876b07380179a8deebeacfd215df68e0f1a260f684ca981df3b5e2e85a0adbef7f303e00bf49dd65d735fab32ac41255308800590ba404c09800, 0x68e0f1a260f68584308e1c6076bc5d1a7168572cc5ebbce9b8b2c2284645a38628bfa0be261066ba1d1be3571551600030eb641d03a000ba934a260004dc0746605bbda172e45efbe1785a85da576c0876b0715ac64b8aa9, 0xd41a8dee22d1c2fe82f898419aec648976f873ae1756ef6a8df242c5aeb5b980ed194005482d65ac005f02ca1d1c74640000746605bbdaaed815f362ac882e067662ca98cde16a176876b07380179a8deebeacfd215df, 0xba20540a80003a3302dded576c0af9b1564417033b31654c66f0b50bb43b5839c00bcd46f75f567e90aefb47078d1307b42c218470e303b5e2e8d38b415a572cc5eb8b17c706c653e8aa68ad58be12baa655e5815f696c58, 0x78d1307b42c218470e303b5e2e8d38b42b97aacc5ebbcd7c0b2d4c71d15e96864182dd53bc6522d1c24bdfd1c7131fe9068ca0000e8cc0b77b55db02be6c5706de16a176876b070b8c64fa2a9ab157a572c0afb19400590, 0x1682b4ae5eabd779af8e0d8cb12edf0e73e845a383d1bfa0be261065c2eadde8efaacd88222b19f63bc005491de3bc0005bbe2074665ed576c0af9b1564417033b31654c66f0b50bb43b5839c00bcd46f75f567e90aefb47, 0x5eaa34005e16a176876b03be6c1ed7ddfbdb7bafd185220280c735b8b00022c01d19816ef6abb6057cd8ab220b819d98b2a633785a85da1dac1ce005e6a37bafab3f48577da383c68983da1610c2387181daf174cd40a9a7, 0x68e0f1a260f68584308e1c6076bc5d33634ecd45a15cb317aef38136403bd37422be0596119168e18a2fe82f89841a2c28d6f8d5c55013000419375c8bdf7c03e064a9ebc146ae0abcf61778aa18363aff28d0014fabca8d, 0x5ea290b4bafb1cdd5c02312d2002c9231462002f0b50bb577ef6deebd77e8c2d2d140dd5cf2776ae002cc5e76f8d5c5528d0000746605bbdaaed815f362ac882e067662ca98cde16a176876b07380179a8deebeacfd215df, 0x66a2d05695cb317ad375c88457c0b2def84645a38628bfa0be2616918788482c5bab557860d2d220b82b9bd2a7c644098004dd722f7965be1842f0b50bb577ef6deeb3179d4687c0e8d5ea7c3d5e02a9ec2e0a7d5e4505f4, 0xa9b54625caebe4858b5dbeb03592b5b981ce9dc4f87611ae780980061c234468000260746605bbdaaed815f362ac882e067662ca98cde16a176876b07380179a8deebeacfd215df68e0f1a260f68584308e1c6076bc5d1a7, 0x576c0af98ed644c0d83daf0277d867b440260000e8cc63216ef0b50bb57b55db021dac1c5a303be6c542e06715a17aefb51bdd662f5b316557d59fb4748469c1e1c066cd1307b42c2184409df1c1a3bd901dcbeeeaddedf0, 0x5c3578b5a60496002ea5102d60003835152d8057e9622d20016d52a2c4002d95494963bc002fe13e43dba07200151ea42790e00018734c61b74da68706a4b4da787214cc0d998ed2c4c082e0000b7785a85dabbf7b40e8cc, 0x4c49800005bbdb785a85dabbe04eedb031da074665ee6a25c2d4df568e0f2d730b67e2f5833363f0c66ef344c1ecd093b20b057c44607264683c2e1c06743bcae5b88975645bd64a965a6b3bbdaa187eaaa1615b6fabbdc1, 0xbdb7b80e8cc2e16a6fab3f17a3b5835df68e0f19b1f8633779a260f66849d9008cbe360994b2341e170e033a41b6baf5598bd779c393754ee92ef81252755430f8200f885ac656db73556b50ad2ab4712d2608fa92c005d1, 0xbbf79ef6813bb6c0c76ddebdcd440e8cc2e16a6fab47078d1307b29646c199b1f867ec2d07b190b87019d20db057c45eb3424ec80465f02741f125e002b9662aad6315a5a44f18c72c9680005bbc2d42ed013bb6c0d85b51, 0xbf97dc2dde16a176809ddb606c2da8dedbdc07466170b537d59f8bd1dac1aefb47078cd8fc319bbcd1307b3424ec80465f1b04ca591a0f0b87019d20dbcf7c09d5500f88592d5b90f75b6abaef5c75892d0000b7785a85da, 0xc0a9b52d2620017528925a00016ef0b50bb404eedb03616d46f6dee03a330b85a9beacfc5e8ed60d77da383c66c7e18cdde68983d9a127640ca6cc5e7b0423125e0027096adc44b1cf566df54a13c631bfb5916092c0024b, 0xc8351b21ca00151ce51ca00092d375f00b77b6f0b50bb404eedb031dac1af75df6a207466170b537d5a383c66c7e19fb0b41ec65a260f0b87019d3234c55315c9dd3381d6e4279bdea34005f242d5b13c8001df784ae2fe, 0x51add53ba4b4dd7c02dde16a176809ddb606c2da8dedbdc07466170b537d59f8bd1dac1aefb47078cd8fc319bbcd1307b3424ec802e5ae2b97aaf5ab93baef0b4d71b917bd3cd65ab15e2bbacc5537d08a8a491925eb61ca, 0x16518addcaa97b81b6130c4c699892903a002f501d1985c18c85b2b9786f6b50bdcd46ed5df02776ed4df568e0f1a260f0b81c0e024b4dd7c146b754ee72aa8216be95e056d55ae36e4b490b0f8eb02a89e0d858809800, 0x93a71db2000a8e71ce3800a955557ea8d5e0001dedf0acea34005824dd7c033de1bb83aeaa5ee69d77e9f2b71d422ea605b2216e525a4b001782f76172527285124b000b69b71ca00180e9f54dab6b9894800aaaead7605b, 0x69d77d25ad86c95c4f724b0009baf81f7aa97b9a8ad88435c4ff199b2ebf445d4cc3f5417811042d6e5b21d2ab62adb74bd6dad90005cfb277586136e00173ec95d61562ac005f0aa085adcb50bc37717e90b5247b953bf3, 0x15c8ea12600730645eec220017dd375f0bf97eb00594bbe0e5911f78358118a91e3dd5c6a51f21436e58fb64c38e21cc0287bb53489c0f001642e8dd6260e60002da81ee20005d4710d9000067b0404ef0ddcaa83ad845ee, 0x1160a2abb883a587122c7c6c84ca11000b6491522800a956e6fbdf0bf97eaaa5ee143801a8b5069d78984b04c09786ca4c8a9b545c24225f06450b37bae1870b2aa6710f45cc423a2f0ecfdc2200164ae8dd63f908c00622, 0x17def85fcbf4d41a75dfbc587122b6426463cfec036f51002708f1546669e3ed32863c0030d11e23c0030d09c1380057587b1600053eaf2bd21e800bef7c2fe5faaa97b850b0427ed45a834ebbe0f81cb08c0978aa5422, 0x2e55c4ff4581177d2a81720017dd375f0bf97eb00594b2d672aa30834f7b9a8b50bc2cf7059c1686c11a313f67d819a75df83581050c225faa4a2c5f4aa0e104584ba9b6e6a755e5e95c0b918f710e6211bd415430617972, 0x5b54a207800b875c525800aa9782d85dcbbf7d6f0e0f68ed101e18f001652cb59c230c56c126ebe019c09b51aa8d42f75e169c3aef1456bbec118430903a69c5d34667a0e467b2265ecc8e093f4977defe6001aeadd5540f, 0x485839f71708ca00127de16a176aef87c6a37b6f715cbea1c1a3c0fc1c0f0618cc632cd9a25ae38183c27b071dac09833236e3776d6abb3f10887b33464049e07800bc0c0d85d54bb9786ef8bd67e18068b446644f611000, 0xbc2d42ed5df0f97b6f740fb60c0ad6b031b4dc0550c18ca18068b3c6897d81e32764c8309293a8d2efe6d4aa05788b0447e8ef20c005d2b2775cd9c7e00164aeb5d743b1a4005e16a176af6deeb60c0ad6b0bb56d459fb47, 0xb10b72c3e1f5de4eeb14839317d59fb47078d130785cbb617921219472f0a41800bdb7b84f55042d785a80adaab6e485ddabbed4409dabb61195813060c16b5a23326060f09e9281b4ce593b701f0c70f71d274b2600024f, 0x174ac95d73372c8005e16a176aefb51bdb7b99fb47c1c0f06631968983c2e5adbb6c082f0ed34ec1e5749b0016ceddc9a001542fa5e16a085abc0adaeb0f5375dabbf556dc90b0f8d46f6deeab6ab573603bfe93c4f2eb, 0xbb57b6f75f5b60c0ad6b03616c1ad8dabbbe1f2dc95ca986b0dd9f36837ece231d1ecdc041cbd986e4a63de81871f9b14c30016e5c95e82c8fea268ca98e002f6b0229c546e13711bb30c0048c9651fa52d26152329f9cbd, 0xb5780eef87c15b556dcb512b9542fa216a9820c490906e0e42fcdc21ed1a56e3c763b620e22b243e3c668a1f001785a85edbdd7d6d8302b5b7690b5f4b1b1f829a8975365ef44607245f263800b2175cbe17c001785a805e]
private def sub_c_0_2 : List Nat := [0x4f49e80026ebbe1f2dcb1d7257a1381427531d259622062e05e98004dd77c3e216be9635591732f8ea6cbde88c032df0bd31ecc7400590bad75cb9973001642e95d723aac8005e16a176af6deeb60c0ad6b031b4c2d835b1, 0x906bf701ae6c009baed5dfaab6e48587c9356fda8dedbdc572a6013936182fab3c6896aed8db0078c09835ad616c0d99b32c123689e92831a17991b275222f58e4c398e87d8ebd3725820da1649ab13478a7a43e002d9549, 0x2b953241a1f4f5194b4a1f000bf7005e16a176aefb51bdb7b8ae060beacf1a25abb636c2fb03c604c199cdad38cc2d81e091a2fb993b262e083135a9168344eaeb3a3887e194b1c01c9e800550be885abc5e16a02b6bac3d, 0x2775890c860bead12d8498bec0f181339b5a560e330372836868de84e0dc193b26758351379e88ea4ec005d23d07a000562c07785a85dabbe1f2dcb51bdb7b99fb478ca0f207b44c1e172ed85e4848e50cbc2432002f0b50, 0xbc2d40ae4659365a4b4800bc2d42c126ebe019efbdfcc017ea9693b3fcae50c800bc2d42ed5df6a37b6f755042d7d2c6d4c6ea9babc0adaab5c525d75b7242c3e43d43eb316106cab6ab573603bfe93d75d885b961f0faef, 0x168701913366858410ca4b5fd56aa6171572364ce089bf54f937df949f13088afc5d0beafea059648ad17bf35aeb20b59eb3df54522c0cb730707a97200173eea8f51ea0016d3f54de002c126ebe019c9dd717785a525800, 0x572b52a8bc2000462ca3152e4c658eb516a1785a75e28ad77c0e83968c5c8005dcbdb6c6f75f5c1cd1d8e800b284618ad96b049baf8067027670b95dc2b9786f6db16a17bb0adf5bb43b4c78ba67ed1eefb0748469f0703c, 0xbb8c76f0dedb62c65a85eec2b7d6ce5da31e2e99fa4bbbec1d211c068486696d4c57267044dfaa7d7e57e2e8590f0abc551be96e5e9d4e432002ad384bc2d42ed5dfbdb7b844dfaa7d7e57a2e85f9629e9800a9151eb954a, 0xaa155664216be96e62c2b7bef87db6d5b144bf51c3b77ea0016d3b776e000e79f8bbf812c126ebe019df088ba98bf8f90a1628c50001cf3f1811375f0338e8efe5fa3e42858a3e1001794b9445b049baf8067b284618ad96, 0x432002f2d94230c56cb5820ce5ca22a196a3551a85eebc2d3875de2c0915aefb086120745d33e68ccf41c8cf632cbece1f7c2869d8fb14ae2fd445d733fc2751c3b72e40018689d13a001a8b5069d77eaa5eec089baf854c, 0x8ac075a303963365ace1a76122e99e8cf65f850fbb04c2e5c809b1476eebd491ee156e6db29af39e6518fca688a505b4c0f29ac50003796a62ae07800a926bcd780015d821b2b9b20273d8fb140015c70bd733fc2751c3b7, 0x8471a6fa4a6966a7d502817609152451d628002d9248490002c9dd6baea054080069b6c9502a0001786ee554608d3aefe17bc515809c45202da5ae2b729a6bdc1ca6283070005e1bb955075b08bcb651a75df6a24618ade2, 0x7deec611c600015c5bade1bb8d448c34ebbf796ca315bc51580eb3eb2cd181cb19b38c245d33d19ecbf0a5541d6c20d3bf5432c50360554dd7c0e0b04664c880a9f7bdc0fb0b9720270718f9f839ee706bab76b8ec62c0bf, 0x67cdd6b8bf5432c505762280b8210c800bc3772aa0eb611796ca34ebbed448c315bc51580eb46072c66cb59c34ec245d33d19ecbf0a1f7c2e5c809c6080a7e0e7b9c80a0018fc052030140034ebbf85ef0ddcaa804c6bab7, 0x6868658a33e7ea7df0b813bee3a964c1c63e7e0e7b9c7ea00187032064002f0ddcaa83ad841a74028e8cedf7c0f18057314001786ee5541d6c22f2d9469d77da891862b78a2b01d68c0e58cd96b3869d848ba67a33d97e14, 0x432c51375f007d85c6bab7a7cec5b4c5852508c5fdf494d0154faa048a9228ea480013bd40cb39e57f6028002e4d3af2d94230c56f1309bbf786ee3518ac075a3039632c8acb59c174cf467b2fc2955075b0834f7bb059c1, 0x866f2d94230c56f15e169cc245d33d19ecbeefddc6a31580eb46072c88190558391d4003f54910700017269d796ca11862b78984ddfbc3771a8c5603ad181cb1964565ace0ba67a33d97e14aa83ad841a7bdd82ce0b43, 0x68606b0a1f760985cb9013736ebcd79cf8471a64db1f76511428b69968adca6a8270788f0e4c300164eeb282504002c95d643d26c00592ba20680d000be00c89abaf6f708c5596d2cb108fd8aa332fae4c000c0edd57f483, 0x64565ace0ba67a33d97e14aa83ad841a7bdd82ce0b43432c51375f0c2e04c06483ab52620e05575f30c55c1c001796ca11869d77ef0ddc6a2c56f145603ad181cb22612cfaaa0eb610c66cb59c34f7b85d33dc1633d979c1, 0xbb8d462b01d68c0e58cb22b2d6705d33d19ecbf0a5541d6c20d3deec16705a1a1962985cca3f51aeadd2453e6d24c81929217edee53141490001d7b6515731c0017269d796ca11862b78984ddfbc3771a8c5603ad181cb19, 0x88a145b4d5a56ebfafbb14000866f0ddcaa83ad845e5b28d3aefb51230c56f145603ad181cb19b2d670d3dee6122e99ee0b19ecbce0b43c28c8b0b972026c523abb73dd07263a48490000b934ebcb6508c315bc4c26efde1, 0xb3869d848ba67a33d97e143eec130b972026eddd7c23156c5091b7b2da594f94423f62a8ccbeb3e4001a75dfc2f786ee5545fc7cafbb1f56f115b49f2000d3aefe1775f1a5d90abbc3772aa5ee026e6e639af39e6518fcb3, 0xbe17b850d4c6440c8fb8ab1aeec47514d202e0d8fe1c28273e388d70015500991e368c51fa8ab6dcec61914d8380005f9af6b8fd4004a685c5058a000be1786ee5541d6c22f2d9469d77da891862b78a2b01d68c0e58cd96, 0xa956e6c0b4ebbf85ef0ddcbc56515b94d1d4e0d72e1c28356d5e4e955c65301bdd3223a8005e5b284618a972bc3772f145669d77f0bd541d6c11848ba67b65867b2fc28c21a881d68c0e58cd9c34e922c0a194dc7c836c1c, 0xb736050ca6ebe1786ee5541d6c22f2d9469d77da891862b78a2b01d68c0e58cd96b3869d848ba67a33d97e143eecc991304bdd85cb90133e40c8368a1ab55306bbf51d54f9d8b698471161231f328f858a2e532356c6b800, 0x1d4000098ea6ea2bb044601d40011d19fc0efbc570ea001786ee5541d6c22f2d9469d77da891862b78a2b01d68c0e58cd96b3869ef7309174cf7058cf65e705a1e146445c90ca48b0235d00a3a15d822fbc601ae0012454a, 0x67a33d97e14aa83ad84319b3869ef760b382d0f0b8d7244ec6118ab3eeda622b1f0267e0e7b9c1d4fd59f2208d34f93714d065260f948329a001375c8bdf85dbad73264bf41a37bab0ec8a0aa909d294a68001d588900b75, 0x6d31158f9f839ee710c94d6457bb059c168708c753043e41b450896839595f7af4b1cdd88489600173c8490900154303d81906bd2fd5f95f8ba2c52190005c9a75e5b284618ade261377ef0ddc6a31580eb46072c8acb0ba, 0x61c7c8f9000b647c80e12d6f67c800548a8ec8992a4a3e4001375f0bc37706b922a7cd448c34ebbf796ca315bc51580eb3eb2cd181cb19b3955075b0834f85cb9309174cf467b2fc28ec5105c8bde9e6bc5f4ad804cfb8ab, 0xbc51580eb46072c66cb59c34f7b9848ba67b82c67b2f382d0f0a1f7664c899f304c2e5c809a6ebe035ee4122bdf4f9d8a798462ad105787eada6fa445ad8c7cfc1cf7383a8a6a1912d5cd7e991aca288f939b80a6d04b000, 0x3eec10098ab6dc3a8a6e2283931e190581d4002fbddfc2e529ce4713e2534006216dc6bce7e2363ef4622c1029400310b6e2464ca389af39f88d8fbd188b0407500069a5286b800bc3772aa0eb611796ca34ebbed448c315, 0x65f852aa5ee026440753f5490160da3651d4002534e9c4492000096c157dc885e1bb8b2af2d94230c55a75dfc2e5caf10d7706505a8c5603ad181cb22c38c259f5541d6c218cd96b3869ef70ba67b82c67b2f382d0c0d614, 0xb2d670d3b09174cf467b2fc28c11990153eecfaf701376308c55a4a710f7622a2063eeaf0c3690004c88f3ef4940004b60abef786ee2cabcb6508c31569d77f0b972bc435dc19416a31580eb46072c8b0e5966122e99e8cf, 0x84673e87bb163eaba22a4f820371b4800bcb6508c31512c35da75dfbc3771a8de28ac075a30396444c8190347baa34913696d2002f2d94230c55a75dfbc3771a8de28ac075a303964585cb9096c1435dc1e1caa83ad84319, 0x202f84005f7bbf85d241af7387c638e222650c9bb000bcb6508c31569d77f0b97212d82af10d7706506f0ddc6a31580eb46072c8b0e5541d6c218cd96b3869d848ba67a33d97e143ee04dfaa483286d1b28556d2fbe38bd1, 0x12d82af10d7706506f0ddc6a31580eb46072c8b0e5f7612cfaaa0eb610c66cb59c34f7b85d33dc1633d979c168606b0a1f7026b2875369156db9d89226ec650da3e129b31f110ea00177cca05529b52ab9034b73862a6b1f, 0x82add8000eabcb6508c31569d77ef0ddc6a378a2b01d68c0e5916172e425b050d7707872fbb0967d55075b0863365ace1a7bdc2e99ee0b19ecbce0b43035850fb81376e2bf11608294e6ca6800bcb6508c31569d77f0b972, 0x55d796ca11862ad3aefe172e425b055e21aee0ca0b518ac075a3039645872fbb0967d55075b0863365ace1a7bdc2e99ee0b19ecbce0b430358518233202a7dc0994a15c3855e14a00177f0bb76295115ce31f350528002da, 0x6cac7c36058c315c8750005b53ddce000b29888993b77ba1b0a68001d5796ca11862a2586bde2bc2d39848ba67a33d97ddfbb8d462b01d68c0e591554bdc2adb714d295888990320690c82c055014528005e1bb83aa9f603, 0xab5341d95f03e989e8a94a001796ca11862ad3aefde1bb8d46f145603ad181cb22c2e5c84b60a1aee0f0e5f7aa83ad84319b2d670d3b09174cf467b2fc287058233202a7def70131d54f89114a7eada47094d738dd8da445, 0x6dcebc2a8329611c4d7896001786ee5541d6c22f2d9469d77da891862b78a2b01d68c0e58cd96b3869ef7309174cf7058cf65e705a1896c157dc7537547580ac09ee59520c066172e435dc1941c2804dfaca60aaebe61c69, 0x864534000d71b29b89ddf02940016d4911d4000b95e5b284618ad96bc2d3af15dc8ad77d84b51aa83ac0ee171757b98434667a0e467e0b632c8997d9c383850d3b4312c35f05383bef870a08eac05605baaca3dc8e8a50ab, 0xbb577da8ddcbc37b6f7347078d1307b36c1c3318cb3f8cac2d8185c41e3b4e03066467e077b3a82a001875b2038f84005e0bbf6e225a6e1402789c54a1cf6f9b48006dc2aeee5edbdd6c44f06c0ab80b000ea13e47b0414a, 0x645871f097373166099622868ded0283593180e2ca2bbd09c1f1beb2d21b055129956518a3000b2e305cc1737d6f5d3849800120da8ddcbc37b0570e32211d645800ba93523a800b317b1a894c2f7072300005b522e0e000, 0xe62768d74dd7c12293b9f036460c16986001b72812e6e62cc1467df8208f434bfa8164c4fc8b29c0a30006dca05a8ddcbdb056d6b0a67f76c2f242bb577ef0dee68e0f1a260fc1c3318cc656043b5839c0685842f9b15, 0x380d0b080b4be6c559161c7c269cb9d98bd930c9937b86e0d634a05c063a8a622b3daf8e698006a0d46ee5edbdd76aefdec6056c2f98edbeac0d83b3f68f76ed7e0e0796502f319688908d39c016833e633352985ee0e14c, 0x604c285d33fbb6179215e168983d8cc651dac1ce0342c2122ca352dbe6c559161c2e6e62cc4d3598532348ab86e4c88f3ef298000a3351bb97b60adad614cfeed85e48576aefde1bdcd1c1e344c1f838663198cac0876b07, 0x6a3772f6dee68f8386631967f76c2f1a7b5b786ed5df078d1190b0219ecd476b07169181850ba48583e329c068584245d2d27f7cd9131573120ca6146c4530e832cc28c00241b51bb97b6f7347c1c332ed5df078c860adad, 0xbc69ed6de1bb577c1e344642c0867b351dac1c5a4606142e92160f8ca701a16109174b6f9b227c2c55cc59866d7b1f78ab295070a64761fe2247f2cc640e6d46d4d3f01542b5b9ac75903e1d374ce98005d499c53000415, 0x9a17f65947074c002ed5df6a3772f0dedbdcd1c1e344c1f8386631967f19641c15b5b76d8130a0bd7cc76a4262ac8983be1c38701a161028ce98996226f61581ae0028c00241946369055a8ddcbdb7b9a3e0e198c659fddb, 0xb3139e37a8123513661800ba94365700028ce62cc5dabbed46ee5e1bdb7b9a383c68983f070cc642c659fc65bd97cc768cf606c1ed6ddb3807dc5a30a66a1798ac6f8c02e9210d76849ba96e10ae72b966571b917beac2a9, 0x368e6c2b6007de0d55c000ba6d32a3d48b65525a6dd442ed3d50aed570896672a1000e62cc351bb9786ed5dfbdb7b81e344c1c3318cc83bd939e37cae6dc1245a3071dac0983158986650da3ef6ca0d42b6009a6000b9b98, 0x632cfe32accc0aa3641dec9a7056d6ddb604c282f5f31da2e867a4234ec559130766af870e1c01684fda141cc205eeb9d4d5436e42dcc8112886522816dcae071c2789a4c95c000731661a8ddcbc376aefdedbdc0f1a2194, 0xc0ad6ddabbf5410b5f4b1b532aacc8b716e49290bab61f15693a6e0e5211c69154306f4270954eb140a893693e27ca64216000a5948aab3380034c29052000173731662ed5df6a3772f0dedbdcd1c1e344c1f83866321, 0x276232a65ed604562a82c2bc2d41665adb0576aefdee42c04c56948aa2e5adcd58ac8aa4929a20f958c5053ec06b8132000aa085afa58d274dc211c69154306552899582ccd12047e068800302b5b7683610b15a521cb10b, 0x24e2a2cb3ac0015410b56dacd87d32000a997b6f75f5b60c08ac550585785a82ccbb56b581b51bbe181a203c6737d99e13bb04859ba81338c34593b264184f44632f216992aacc8b716e492d5b55a6883e56dacd87c85800, 0x9586889d1428d2e522fa410b4b9a9f394001785a85dabdb7bafadb06056b585b03bbe181a203c27ac9c5eb06250d459cdb1b56cf0ae24365c49d8e0f8aaeb9927d624828b656000bdd6c1b859fb56494d10f6486c7197291, 0x4837f669800a903c078000bc2d40fa2a9afb579604ac001785a85dabdb7bafadb06056b585b03bbe181a203c6644f5938bdb56c8d83128b62ccda8b39beccf0ae013aab322dc5b91b556d56a640f8dc060bac62ac68e20f1, 0x6a2ce6fb5b1678572fa0139a6231d63709a83e5d6000ac95aeb7d685e93500055042d546dcb0b6062f599deebeb6c1835ab026c558d14838873dcb0f10d956154cd36dd18c2d53ec06b82698006e03c07cb5caae06d70293, 0xbc2d409dd82a98b31615edbdd7d6d83022b042dca0adaa36e6ed5dfbe8eb03e07d9a8eb00013ba99785a82ccb05541615edbdd7d6d83022b042dca21615b546dccacbb56b585b03bbe181a203c6644f5938bdb56c8d83128, 0xac61b1cb1480bd8191524193c0010b5f4b1abbcbfd36374a254849e8b37a0dd000b26a414800042cd4056d51b736b6ed5f4b1b562af55c0d8bbcbfb96a6c520dd2898b527af445a00112eac8b7b7cb86e0d5c9a8002a8216, 0xa5f87d44d3693c002a85e127760af6dee6a176aef860beb6c18154c598b08ac5ad216cc983128728eb056bab42d546dccd40c96c5998458b52b185b036880f09eb2717ad44ae5f46eab86beaf2bfe6eab12deb10b9ec3e1f, 0x216cc89e928646c9dca0ad757546dcbac9a927a6988c24adc0608f98b555d7024fac46e88580027760aa65e16a0b32a82c2bdb7bafadb060456085b9415aead0b551b72eb26a4acb5b6c599ddabbe182fa58d0c81164f5fc, 0x6a3772ed3031da4eec15ed6e004ea85f442d6e2a5d6ead75546a8ad290688aa9a200174ac981602c00146bbc2166e8005e16a176af6deebeb6c1815ad606c1aef8606880f2fb5b1b564eec13512b95410b54c6eab3161158, 0x98013c7780015404da8351bb97b6ed3031dac1aa8216be9636b6db91aa3c2aad6a7ce2b4a415539937e42a042aa002a49cc398002a85f442d532fe5f949ebfb0f93badb53d615b9ab95a9772ee000b9ec4ae95f94f961000, 0x4c80f03e0ef2aa001a8351bb97b6f75dabbed1030347c1c332d6b031dac8d9fb0b41ec6632b36c1e1700b3063f0ce877ddd652836a6262642aed9a12717ac805c9c3aa04eec108c6e04e8550c18471a4d10f65dc55577bbf, 0x570002a3919232002ed5ad607661a8ddc296522640da6cb6093713bbe073000351bb9196f6deebb577ef0b47078d1307dad0b81c3072bb570554d10006a3772f6ddabb6c0c76b0259981546deebc377dde4ce3756e2dcb47, 0xbb577efe04f70aeb137559271168005f00e83bdd60006a3772f6deec1caeef0ddabbe0f1a21943687302b035c00e5000351bb97b6f760e5765cecc5e1bb577c1e34466c3318cc83bd91d6531f0328158e648999a46634c37, 0x95d30db70493286d1b285606b8015c0006a377232dedbdd76aefde168e0f1a260fb5a17038303c1caec9917373166066319bd852ca44c81b4f9c8cb9489a5881ac5a5e16e2dcdf0aa03bf0fa160f95b5ca0006a3772f0b44, 0xe052ca43069d3320f81941b4fbcd100028ce62cc5dabbed46ee5e1bdb7b9a383c68983f070cc642cd98cb3f8cb20ef6132c44e9981306647776d6abb3f10899a329616c0c2e12741e1c0e03206742e5311a25702a5ca4e7, 0x6d22801adf04b5531f0e1c28cde4d10006a3772f6dee68f8386631990776acc39828cae0d13021dae9983e081691e0a3000570519cc598bb577da8ddcbc37b6f7347078d1307b36c1d19641decb5aaecd13030b896a860ed, 0xb70d46ee5edbdd76946d642d3826fab0bb616b581394000d41a8decbb577ca6d81bb836455df668868b000ea0acae15c0006dc2ada85dabbed46ee5ec23d8221947529427d5c0006a0d46ee5edbdd6c6fab47bb577efb5ec, 0x3ee2eaf6172026536c0ab80dae50a554c916b31d345a8538881ac85c00158a50006a3772d8ddd96131b090ad6f3556dc2732cb15e428006322d23c3d18f30ae149e2852001f0e1c6f31680036e156478da608864e98005f0, 0xbbb4b5ca95726b1c55c00069a55cab8006dc2add3607c05604db23975f2c30914d000259a8351bb836710b6e1577b6f75e5b284618adb1bead1eed0ed6077758eb22bbf7d9a20cf66a4ff0a85e632c1cd318f380d0b080b4, 0xbb97b70ae10bdd6c6fab3fbbb7b22d14d736ae0226122d30b2325b8ac811000351bb97b70ae108b56c6eeddabbf7b1cde12859191372b872959e429678aee3822044001532dc44baab6f8739385fd87e6a54f90a002f6e15, 0x6caf843a0c68f0e96cbde88bc4d4a500026a4c9ba9350017944b3500bd6508c3156a2c758cddabb83b5839a6bdb7b8c7db1380d09915dfbecd10678b4c2a2e99b303bea5c8098d9294110a30d7a989baf80d9000db855b51, 0x265295c1ef71d7eafca4f89915d7d1eb8d28165922b45ef8646c0cafcebc86aaf4026761210d000d3157aaf000d42f644c2d77f62b8004dd7c03a99c4f3722f7b8e0009baf85733db5c6b2dc8bdeae0005f0a99569c239b, 0xbde528003506a3772eededbdd6c6fab3563ac645a1f7bb577dcc1468c035d375f0a99569c210d13f5ccb4d71acb722f78d70009baf854cab4e11a8351bb85c6f6e15c20c758c8b4bdd6c6fab3f64576aefdf6688cdaeedec, 0x84703000622402dd5008006a0d46ee5edbdd76aefdec8eb3405022bc06ae0003656b2479578006a0d46ee5edc2b842f75b1beac75915dabbf7daa6171ab4a855cb8429427dc710dbf508e2bc5a21a001375732d35c6b2dc8, 0x8b515e382e13c55f64f0007df0a130464000d41a8ddcbdb7bad8df568f7b075035344fbe119a2001524790f200004e41aaf6a0d46ee5edc2b4b7085eeb637d59fdec4dc4edde1695995c6e45efab0aa55c6084031c5f7c5a, 0xaf6aac79000026abeca3506a2c758cdda60e7dc5a5dcbe2688365edbdd77e320adaaaf76dca4a252282fb93893d5ee3200055ed42ed3073ee2d0d106caa085afa58d757546dcc6493d56232000168d42ed5dfbed7b1e8c23, 0xa96595e943b154688000966a0d46ee5e5b284618a9720bcc75915edc2a2e98cdda1dac1c5a1a6bdc63ed89c068436581ddfbecd10678d721b84245c0cbe354009c8355f4b6fab47bbacd49f9f77e63c8d12cc0d9190fa57d, 0x7bb341549f4af63c800350bd9651a8b1d633769838b4345772f8dedbdd6c6fab478c93422606c7ba2b5d59855c20d6bdc2793d27800351bb97c6a82163e95f5602ab55b57aa8db98c8002349a28b4688005fd8d32ca38436, 0x21b455559a2000ef6f856021a0008c5e5b28c54b90966a017aed351bb83b581b07bdb8545d31d64577efb34419ec64d35ee31f6c4e03421b235efab47bbacd49fe101697b00990d9074b645aaf8183c88f608345278b4acc, 0xab64e0b489fb02abe698001687dd791e222d2b0005f04dd6e1de9f7bb9032ac515be45a49c551adc4a64f5f45e95ea06000add59eadaf56db278000b4bb9785a815c77b7c2dc54eab05a6a69da15abb20e40c0017c1371f4, 0xbd97682f5dc63b77ef6dddb623b58cb22bed7bb0adf5606c1da218f1746985a1c019ed086c8d71e4ef6f83944dd4b6f89a28192b086d5b9a64e0b48c613f605ca8ae23c4d4abcd412c000fec8c95f1fa6a000be09b9de90d, 0x728436ada6ea5a4e0b4aa113f606b90d71b2e56cc3988def84f939bc1035c005dcbdb7baf088810e5320e5e71b20018688710e00187088110002ee5edbdd6c6fa969b02478ab9911d435c005e5b284618a8132e4259a8351, 0xc240bdcf04400179c0991c9485046c8006a3772f6e15c217bad8df567f786ed5dfbecd119b5ec156db82214d8b5292f5c57c24e788b092088001a8ddcbdb8570831d633769838b43eec0ef75b1beac8aeede1bbf7b1dedf0, 0x8b51c08b48cc2515c1786c598d5ebe938af15c4ed14d00153241b51bb9786f641c1e4b315c489c105340055bafb6e6aa85b5c0bb127d735c23c800351bb97b70ae10bdd6c6fab47bd8111acaaf23d79ef35eb1b316a38116, 0x156929ee94d0002d0fbddcbdb7bad8de1bcf79af5a771b25308b6121122204853eaf0e784f1daae25c800550be8859a8ddcbdb856a652dbdd6c6fa9469077b2566101687dda3b3fbb577efb5e1088536f3de6bd69dc6c94c, 0xbc37b04b0ab1fc530b9000231796ca31512c179a8ddc1db7b70a8ba63ac66ed30734d7b8c7db1380d0aeedf5bc2c8aefdf668833d9adec95835f080b43eed1d81d4caa120ca352d91685afa14d2e5070448870523c8a6169, 0xbdb7bad8df511221c14df72995c6574691565a5f0e1c48b1312555bafa96edcaf36f505f140c19fca0461cea6f05102b4536ae001a6944288002f2d94230c55a8ddcbdb8542f31d63376876b0734d7b8c7db1380d0b080ba, 0x1b30488b612598242add7373d6e4ed06ca94ae000351bb97b6f75b1bea51a41dec63ac66ed3079582d0fbb4767f77efb5e1838d5d57ab8ae2b8110aecc0716ab98a006ab312d2b80001b15c489c10ae00026ebc377efb344, 0x792675bc000bb9786f3deb29845afd22b898d5c0014d2e4d46ee5e1bcb6508c315bdb8545d05e63ac66ed0ed60e69af718fb62701a12a14dc25aeedf564577efb34419ecd6f64ac1ae837080b43ef20e96c8b57179af5a77, 0x4dcae2ad3846af071bc603bfe93c8b0a05f97e979cb25644b0a65cb93708d10dca95d7bf0e5658708e4c51f21ae002ad26ebdb7bad8df5bbf7daf0a2b120b82265fa5e6532e5c23b952baf7be1c39595bd1695655f44fb9e, 0x29926e11cd195d8721c1962bb600ae80069a574ae800bb9786f840c4dca84a6800bcb6508c3156a3772f6e150bcc758cdda1dac1cd35ee31f6c4e0342c21776fade164577efb34419ecd45a1f767e2eaf609695835ca6aa1, 0x5a4a88fb9ce3ed24cfb000bdb7baf0c238d288637c4c7c2bcc492b813ee79d960833b605ab800ae35f4b4ab80017da5947e56513252dfa125848a637a8478725718a001532ad384bb978701dff49e4597e5fa5e72c95912c, 0x1131322bc697c2ebdcde0833b604ae800a99569c2351bb9786f6e155427def60b4839842f75b1beacfeed5dfbec574c53572997e844df989915d17c5a8c05297d57eb007d8ae800b65525a634dba7522a3ada5feb4da7acf, 0xc3f08c55a216db6e52555b7ba5a4fb0006a3772f0dedc2aa86f75dabbe220c2ae10895ec4f1f60017da264578d3168a6089314001a89f7bd82d20e5dcbdb857085eeb637d6ed5dfbed786a655a542e10aeae5294e384fdfa, 0x3147d967889088abcb90440017b6f75b1beb786fb94c8462ad10c6f4955c4b4d7359f80c94ae6b72ae2af2f359e000502393e4b3c005ecbb577da8ddcbc37b6f7615c21070c55b1beacfc2f5945435410b1f6bee531d585b, 0x83857641946a5b22cc51f64dcb3cc284413d562b8defb9011000351bcb6508c31563ac66ed5dc1dac1cfbdec16825a0e5dfbdb7b82f6151756c6fab3f34c63ce0342c2035ca6b22607776f0df668833d9a95d9074b645946, 0x3ec002ac5b8bded46ee5edbdd76aef86d1415eefe2e1ae3720c5000a7c614c515d000d46f2d94230c558eb19bb97b70adeeb637d6ed0ed60e2e82f1a631e701a10d729b842eede164577efb34419ecd45a1f767ec0ef6096, 0x99a221371f64ee6d5bac322ae110005f673c7d8492458ae7d8005e7026ebe6686c6ae001a8ddcb6379af6e15c20367095eabd77bafab47bc376aefdecb035613ba73918ac4c51f659e002fb39e1240be2bc7dc384d500b7b, 0x2ba0016d49322c002cc5e6bce9dcdab7586455c6b800bcb6508c3156a3772f6e150bcc758cdda1dac1cd35ee31f6c4e0342c202d0fbdf568ecfc5d322bc377ef60961ae112f3de6bd7662f50d929845b0915d59e2791cb57, 0x8c129237b7f502db9e89352aed96793753287d800351bb97b6f709eb637d4b4de1bb577ef65e7bcd7ac6c94c99b849ab8d773cf1f1387fbf97e4ec2fc22c576bf1f65875f6bfac01ae001a6ad1586001a6ac53ec001a62c3, 0x31f6c4e0342c21776fade164577efb34419ecd45a1f7174c0ef60969127da118ab8def84f919b26a55de3bef7295f645ac0ab47d8005d7b25749d939e33666c005ec912d460e5dcbdb7bad8de1bb577ca6089736f17093e1, 0x5861a4355155ab56aa62ac16a001a630d0dec2dc0bc92a4b0c005b2a9374da630dba0d36ea593ba575ee8d905a6cf1a786f620a8a694a509e6cdc0c702626cc00044bcb6508c3156a3772f6e150bcc758cdda1dac1cd35ee, 0xa7b502a148f5f2bf13391da8b4510f2c5afc78ac055b32cb7952c35a649f048800a9151c5add3ba0d3186b4da936c969b4f0dec45880a7626b499e06068e0ead3b0b2c6c08763220385781e32119ecc4203191dac1ce71b3, 0x23a65800591ba174da630da8f522d9549ba2b6aebdd2b21762ea5d6b24d36ead9343aec8fe2a2334b4da786f622c40539636043b58395eb32c4d6933c0c0d1c1d31939d1bc1e32119ecd4fbb9b8f0196694d00fe13c48892, 0x14ec2cb1b021dac1caf599626b499e06068e0e98c9ce8de0f1908cf6627dd0e8b5764244da9960d21aa8aad5ab5531560910016caa4dd3698c36e834dba8b6aebdd2b20b4d9e34f0dec45880a7626b49514d209e24a1a48f, 0x698c36d92d369e1bd88b1014ec2cb1b021dac1caf5991d8c55853135a4cf02f86068e0e81e319644c8467b31380d0a968910384b5bd81c00175ec8dd0ba751ea45d2b25746eb34c61ad36a4db23f8a88cd2d369e1bd88b10, 0x5aab0156d5ea9ab5034800ba7742c8b4d61b522a3d49b64d316d2d369e1bd88b1014ec4d692a2616578b1d99614c08760ed60f6bc5d33c0be18067b47662cd41d12b632738e034242e0717eac73db2440e000b23741a6dd3, 0x800008f1576ea100005edbdd6c6fa9693e51bc0e398052dfc0e000b65525a6dd3ba375eeb592ba551d86ad369ea88fe21d33407237869764b0c201b3038002e9dd0698c35a6d49b65522a3ad369e1bd889960d21aa8ad7d, 0x69a540348006a3772f6deebcb6508c315b637d4b4844c2a1798eb19bb43b5839a631e701a16101687dda3b3f175785915dfbeccdaf609613c8e46bc1c3ec6d40e11e26a10241ccd94d08e34e129daec940e279965356055a, 0xc202d05d322bc377ef6096039224361f64022b83514c112e6db2e126dd2900e0008462adf786a000d46ee5edbdd6c6fa96963ac66ed3071687dda3b0364577ef61b5c104780e06c13f33611c698df8721b8692a55f40e000, 0x380d0b080b43ef7d5a38ba645786efdec12c1029f603c04072f3de6bd76606ca77299848750890d8d5e2d39e4031e41781c00010300602a7cd46ee5edbdd796ca11862b6c6fa9690898542f31d63376876b0734c63ce0342, 0x1b384acc5e71697bafab3fbc37d99b0898b51e42039e122b8efe5f93b0269cf89100180effb4a138ecc4880068f772f6dee78f89c17d7b29a93e96dfa080002f2d94230c55a8ddcbdb8542f31d63376876b0734d7b8c7db1, 0x78f89c205158f31f52286b0016053bddcbdb857085ee6d2282f85fcbf54b435bc7c4f5ec35800bb97b6f7369b637986ce12bd57add989c5ae75c8b06b8e387122b7a8fb8a035800b029def5a0115d142ee5b1bcd7b70ae10, 0x38183c67cc6684cd4ed61027f52a585b94e6ac681116000d355f8d70015eebeaab16a002ed5df6a377166159a9956a193840ac244005dcb6379af6e15c20367095814ef7aaf58b43ef7bafab3f4022ba28091a7cd2835b9e, 0xaf71e4ab9f2080002cc5e6bcf605a8ddcbc376aef86d7282445a8d7ab44582b138ae35cced091000d41a8ddcbdb7baed5dfbcf79acc01395b0c9661322b0c09855b0be63b6fab0360ecfda3ddbb5f8381e5940bcc65a2242]
private def sub_c_0_3 : List Nat := [0x380d0b080b4175785915dfbecd1181df5bd825af3de6bd76606ca7729984835ccd122ebccd84011189c959354dc536ac52d8657bea6194b905c9ee840000f1f13d7b256002ee5edc2b8418eb191697bad8df5336f1f13840, 0x34d7b8c7db1380d0b085f568e2e981b22bc377c3589123d224ac9f60d6000f946f73108c14b7f1220030420115c1a8a6089736d970936e9481ac0001cb02112f2d94230c55a8ddcbdb8542f31d63376876b0734d7b8c7db1, 0x6261819f95eb3366acdb47074c66ce24219ecc4e0342b756f1372a1a99556df0b7a5a0e8005b369b6e85bd59b82afeaf0b70001b44fc75122001a8de5b284618ab1d63376aee0ed60e7def60b412c1020e01cb037b70a85e, 0x1744789ac892ae565ca12b16a0e86b869ab451a4586a2982262d46f852f4461e210bf7a1383fa9fc3045380072316c100c1b2efb42f800b22d36e9b4c61b742d9ad369e1bd883111dac0c76307b5e29cb1b0a174cf02fad2, 0x5990da2d0b52cb0a46b8690be30c76000bc3596a65ef543722b88b7000d46f2d94230c558eb19bb577076b073ef7b05a0960810700e5810897b6f75b1bead1d81dddbc2c8aefdf668833d9a93fc2a178d318f380d0906e10, 0xbc2c8aefdf668833efab4717522436b940742de45acc1d80d701929b7352aac2e01d8001a8b1d633769838b4bd9224fbc1cbb97b6f75e1bbe3b0350892983b00006a256d46ee5edbdd6c6fab47bb4c0eeeb3527ec1d8e946, 0x12c1020e01cb02112f6e150bc69af718fb62701a1610beacfc5d3940742dca33a67ba8861b165876f48550a700029c35b51bcb6508c31563ac66ed5dc1dac1cfbdec1682582041c038112f6e150bc69af718fb62701a1610, 0xd2f4461e210bf7a1383fa9fc3040e0000d6070225e5b284618ab51bb97b70a85e63ac66ed0ed60e69af718fb62701a1610175786efdec122e505383a9162dc538001d829da8de5b284618ab1d63376aee0ed60e7def60b4, 0xbcb6508c3156a37b2ed05ebb8c76efde1bdb776d88ed632c8afb5eec2b7d581b0768863c5d34734c7dc5a1c019ed099ae1041a4fc2201cb021020e06b14f821008ae9121a83694c7284ac4483a16e5196645a16b1be148d7, 0x257786ee554bdcd3aefe17bc51582c0a20881a6fe24f59454c35e1c8e33a4d786b001751c306b0004ada75dfc2f786ee55457caf42fd7bafa8a8348005b4ed42f800c064a53ddb9ab0110005b8ac8100004b28a00e800096, 0x633671848ba67a33d97e141d6c20d38a7bdd82ce0b4364585f01a4f45817c2707e94b4f05f9af594fa6fbe1c1fc3b07f0006a6d72cc0ec000c343f07e0017bb0baf35c893eb9ae0116881d88b700185c47a2a5e417c53800, 0x8ac0759f59668c0e58cd9c6122e99e8cf65f85075b0834f56053d7da94102f8322bdd82ce0b43402dd7041f716e3f9701e3a7d14251acaac6a9d0d4db16e0000e35069d77ef0ddcaa8462f2d9462b78a2b01d67d659a3039, 0x6122e99ee0b19ecbce0b43402dd7046143eecf982617acb52aac0581441ac53d7d16e3ca9f0fe9657acf185f0d41f9d886b0017c1a85e1bb914251acabf958d79aa743536c7f000038d41a75dfbc3772aa118bcb6518ade2, 0xbc377153aa625b548968005eebc6b692d0016e4fbb50bc3772aa5ee69d77f01a4f594bcead5621447495349d1fc002b8dc816e000205f0bcb6508c01c6a0d3aefde162b78a2b01d68c0e5915dcaa83ad84319b2d670d3dee, 0x67a33d97e143ef7bb0bd65a9956adc5ef16f8617231faf71153d94d0be814a68005b4db0a6800be07dda85e1bb9552f734ebbe4e07f13f145532ad2e41fc002dcb50bc377094aca25b276f51c79124fc005b9ab753573129, 0xbc51580eb46072c8aee5541d6c218cd96b3869ef7309174cf7058cf65e705a1a016eb8230a45081030c82ca5abe9cd53a1a9545400012b038d42f0ddcaa83ad845e5b28d3aef91862b78a2b01d68c0e58cd96b3869d848ba, 0xaa83ad845e5b28d3aef91862b78a2b01d68c0e58cd96b3869d848ba67a33d97e1467d7b84b040be01aef78b71fd5ec53d7d145532ad14dc30e10a84b28fd7acf1ca5c066bd654890d6002dcde5b284600e35069d77ef0b15, 0x32c002f70a7129578c780051ad42f0ddcaa97b9a75dfc2e93c2f95912823eaf172000d42beabd9474f23f159000d42f0ddcb716e47f2a754c992b315027f588a9000a9b56d729500014d64ed971fc001bae08038d42f0ddc, 0x8ac075a3039645772aa0eb610c66cb59c34f7b9848ba67b82c67b2f382d0d0083ac287dd9f304c2e25835a380aa1b1469522e4658d9e1c6f454e0186b0011c6749af36600146b3e6a1786ee55469d77cc7d7d78f28e9e47e, 0xacb56a8c8514e07ee1842d4e676800350bc3772aa5ee69d77cec09d14410095df053f00eb2d5a0a34ba16a733b4000cb5b939c3f8ec00069951d4f1ce0015502fb7a2a700cb90006eb822f2d94230071a834ebbf7858ade2, 0x69d77edcdef25356c5baca14e4e2bd9f60004ac205f06a1786ee554bdcd3aefe17acb532ad5b9bdee104a0511022dd65531c22bb69f59792ce0cbd9f2000d42f0ddcaa97b9a75df68c0fb0b9723b41542c0402577c14fc03, 0x48b36e3c90535e6c435800ba93d0d8800b21746ebdd5b277489891d9d71ccd891d0001b0205f06a1786ee554bdcd3aefb4607ccf59f12b3e4288fb18fafa0b049d179b67ecf900061c24c4980061c0b016000081786ee554, 0x7da87400375c11796ca118038d41a75dfbc2c56f145603ad181cb22bb955075b0863365ace1a7bdcc245d33dc1633d979c16868041d33e035850fbb3260985c4b06b28276836040be0a7cf905f6f4acb141537e230c8e9fb, 0x72c8984b3ebb955075b0863365ace1a7bdc2e99ee0b19ecbce0b43035851826170bede9596282a6fc5cf0c335e474fda459b66c482a21000071a85e169d796ca11862b789848ba67b77f0bc5617e6bdaf21e0007ec55199, 0x6a0d3aefde1bc51580eb46072c8aee5541d6c218cd96b3869ef7309174cf7058cf65e705a1a0143a1ac1d040be0a7d1092b04136e5505144200060d976c6fb4100200017c01d5e5b284600e35069d77ef0b15bc51580eb46, 0x3eecf9826172828851c29251b80ce512988a2fedcb1f53c0894fa6ead1861544850440019eddcaa97ba6da7c9550b460d9723ad8c11022001552f727b2a757a16a7c53c00061c7e0a2d993e000bcb6508c315282dd70401c, 0x5baa940034ebbf85ef0ddcaa8a496512bbf817d5f2a20000ea52a81948364352a1000dd7045e5b284600e35069d77ef0b15bc51580eb46072c8aee5541d6c218cd96b3869ef7309174cf7058cf65e705a1a0143a1ac1d614, 0xc28c11990153eecfb0b896044a8551603c007295f15388b7e58fa365887e0e7ca754a8e02012b040de95f9658fd0c011000ba8e815f800bf380ca9a7b43a0e9bad54bdca3494db953d57aae61c2ce9f1ce4302be0816bd68, 0x75786ee554bdcd3aefe1749e17ce52bd1b81442747e010fc4172a2000b6a5b1ca000dd70406b43d796ca118038d41a75dfbc2c56f145603ad181cb22bb955075b0863365ace1a7bdcc245d33dc1633d979c16868050e83a, 0x69d77f0bde2612af93d953bf97e51b16d470a349fdb8ab359d4f55e78e59d3e3b36fb2d218042084001a85e1bb8afafe1534f68741d554bdc0809fa9eabc5953e43027e0010e83a0804aef80206f45b4b2c308809f0b6800, 0x8500d50941442dea16a380a213946cdbabc738110006eb821a85e1bb955075b0834f7b99ee0b382d0d0083a3eec11a75dfc2ea895f27b2a6108a0b7a85a145e38c38fc01df882e084001bae0843a0e9a85e167b772aa5ee, 0x12cec90f3b7542505bd95a32300e6d28d85a7393e04eabc10800375038d42f0ddcaa83ad845e5b28d3aef91862b78a2b01d68c0e58cd96b3869ef7309174cf7058cf65e705a1e14664c899f61712d8210083a0d68750f022, 0xc287dd9130412c30e3f3f1058a845f9af7ec0b0006286a0d3aefe17282769bd06c09c0b2bd82c0008741d022038d42f0ddcaa83ad845e5b28d3aef91862b78a2b01d68c0e58cd96b3869d848ba67a33d97e14664c12f7617, 0xd8fa42061c48a1ad594376f4568f960328878e185584e61ac003197ed885f9de7b317aa1b47d2b4f469f4243b61ac00042074071a85e1bb955075b08bcb651a75df230c56f145603ad181cb19b2d670d3b09174cf467b2f, 0xd8102f829f3e536e5537a18365d5962823aff5229053631e4d782c0000b02121d0740880e350bc3772aa0eb611796ca34ebbe4618ade28ac075a303963365ace1a76122e99e8cf65f850fbb32644c130b8965433405f9af, 0xb38cfa1b97386c2aef3bcb88a2fe0342e440155ee842001796ca118038d41a75dfbc2c56f145603ad181cb22612cfaee5541d6c218cd96b3869ef70ba67b82c67b2f382d0c0d6143eecc98261712c0e90e8420581aca09da, 0x6440b09a822bb955075b0863365ace1a76122e99e8cf65f8519f5ee068a34211419a01b0fb040aca5942c3db1543061886b001796ca01c6a0d3aefd96230c56f15e16122e99e8cf65f852ee5541d6c222b01d68c0e58c9f7, 0xc2e2590f37bc38506744a4502414005e5b284618a81c6a0d3aefde1bc51580eb46072c8816135045659848ba67a33d97e14c2e25835a1e6f7870a0ca550339e524230d6002f2d94230c540e35069d77ef0de28ac075a3039, 0x584d435dfd8d28165910506847666ca328229e1b1737c6f382a8bf6280b0005e1bb9551a75df0d87daa555814f5f5165fc49eb297053e23a002f2d94038d41a75dfb2c4618ade2bc2c245d33d19ecbf0a45603ad181cb22, 0x60985c4b03423b334a0c36b305ce50bce2f62fdd8c2e0d622c2a858ae42180030d10c1ac00022038d42f0ddcaa83ad845e5b28d3aef91862b78a2b01d68c0e58cd96b3869ef7309174cf7058cf65e705a1e143eec899f096, 0x174cf467b2fc28c8b0b8968d28165903a26a219dbb7b6cc50495ccd524218005e5b284618a81c6a0d3aefde1bc51580eb46072c881d13540b1a4115dcaa83ad84319b2d670d3dee6122e99ee0b19ecbce0b43c287dd9933e, 0x804aef805f29aaf93d9530b028afe5586f41116515228211000617764edc95bc75fb5f54698fb735344110527e00263bafbce4140002c044071a85e1bb955075b08bcb651a75df230c56f145603ad181cb19b2d670d3b09, 0x60985c4b02c10c4fc2209d0aa1b0a685f2a6deb0e1414913345f9af15779df982c000a34ec1962a45340001c6a1786ee5541d6c22f2d9469d77c8c315bc51580eb46072c66cb59c34ec245d33d19ecbf0a1f76097bb0b896, 0xbcb6500e35069d77ecb11862b78af0b09174cf467b2fc290b85f8442e6f3a1ba0510c0008f3a6796110000226ea071a85e1bb955075b08bcb651a75df230c56f145603ad181cb19b2d670d3b09174cf467b2fc287dd9133e, 0xbc3772aa0eb611796ca34ebbe4618ade28ac075a303963365ace1a76122e99e8cf65f850e0b22608258f706cc064fc5f9af2da5042217379c8161b96d00133611c698df3430e15386e5b4002da9704fc00375058478da022, 0x7b62a860c312da002ea4f632c002f2d94230c5443141038d41a75dfbc378a2b01d68c0e59161c6ea0b08f1b44ee089848ba67a33d97e1712c6be37b98846e9a193dd7ea120c780061a120240006ea0b08f1b44ee0880e350, 0x870c62e21a044000550c1862658005e5b284618a886282071a834ebbf786f145603ad181cb22c38dd41611e36808984b3ebb955075b0863365ace1a7bdc2e99ee0b19ecbce0b43035850b68402ca63c9fa485946581a1f6, 0x862180031499a6be11de78de0b00001c6a1786ee5541d6c22f2d9469d77c8c315bc51580eb46072c66cb59c34f7b9848ba67b82c67b2f382d0f0a322c2edd41102c3684784361c2825b5db9ee08063cb2a48594659edb58, 0x85cc12dc16daca9c1de96583d3b07b9470063dc005494ea5940059469d77ecb5e265f852f0ddcaa915b0e141058b2436886ab029cb69652ce9bab013810c002ca1967b65b400309b70594cb0866b086821c3110c001c9c5c, 0x4e6510cb4313f68768c84453ee6266c16156218005f04e05128c944001796ca118038d41a75dfbc2c56f145603ad181cb2204585ecb309174cf467b2fc282599f332633672ee5541d6c20d3deec16705a18866f60c8368a1, 0xb2d670d3b09174cf467b2fc2985ddba1e3dc3dc00022038d42f0ddcaa83ad845e5b28d3aef91862b78a2b01d68c0e58cd96b3869ef7309174cf7058cf65e705a1e14664c881f33ec2e2584337b85c2843683217e3def8565, 0x9ba0b14f96d0002180e350bc3772aa0eb611796ca34ebbe4618ade28ac075a303963365ace1a76122e99e8cf65f8519161776edec7ba92c3850524167000071a85e1bb955075b08bcb651a75df230c56f145603ad181cb19, 0x644088193e9075870210420017c0115e5b28071a834ebbf6588c315bc5785848ba67a33d97e148ac075a3039645772aa5ee07c25aa655a708b258a16d1ee0c8a218f32c5b4005f0a32a7e66c23157058c7800be0cf4fda45, 0xbc5785848ba67a33d97e148ac075a35dcaa83ad82332072c880ab196117bb0b8862ce2843683213a5b58a26e17e6bc212773dc4a5bb3bdc395302208a2e6d71e7621084002f2d94230071a834ebbf7858ade28ac075a3039, 0x611796ca34ebbe4618ade28ac075a303963365ace1a76122e99e8cf65f850fbb22bdd85c4b05576edec7b905524bf70e14199b08e34de79ceeca684a1096121e388221b56eaadb910c000115e5b28071a834ebbf6588c315, 0x38d41a75dfb2c4618ade2bc2c245d33d19ecbf0a45603ad1aee5541d6c1199039644055843193ef7bb0b8966f687882e1c2823ddb75e6096121eecc87305ee37b8839f1158f96700139e524231ee0000e350bc3772aa0eb, 0xb67526d953fa7b5f2ac2e2b755316a96700008af2d94038d41a75dfb2c4618ade2bc2c245d33d19ecbf0a45603ad181cb2212c108da0862ce1b41903a31f0dcb9c36bce1a821000c38504b698f001336864232da002f2d94, 0xbc51580eb46072c66cb59c34f7b9848ba67b82c67b2f382d0f0a32267d85c4b04247582100dfc3b02850f364282a85512be084002fe5f73637e91c3bdbe156d370a7271454ec000bef7f0b3dfa14f7c086a6e2706c4005d4, 0x2cb2f8ec0001871f9fb1da0000eaf0ddcaa97bb05b4369d789849da3e50b4e514131ea851d2bebf8728002811871f86cbf18ecf44f9000bc3772aa0eb60900d511533b40001101c6a1786ee5541d6c22f2d9469d77c8c315, 0x3b08e86985595f2f8a262778e59539d5ca2b375538d3001786ca4af97c37313bc71829ce8abd82885100003a43b786ee5541d6c10f9430bd09c0a24747db6e0a38d3aca00dde8d300059539d653e4002fbdfc3b06c6fd055, 0x230c56f145603ad181cb19b2d670d3dee6122e99ee0b19ecbce0b43c28c881f33e60985c4b04223c4d4ab83a3942fcd7a1e7d3870b91da1a6aca019537ec93c6e042001786ee554bdc2841d21db28d3aefd96c28cf6f1309, 0x68c0e58c842b03772aa0eb611808f7022c0eb26cb59c34f7b9848ba67b82c67b2f382d0d1d6146440f99f304c2e2581905507463ce517217e6bced0d395eac8a9bf649e37069800044071a85e1bb955075b08bcb651a75df, 0x840000e350bc3772aa0eb611796ca34ebbe4618ade28ac075a303963365ace1a7bdcc245d33dc1633d979c16878519109604410b03e02b028e9649ee1a6878e513510cc5011000bcb6500e35069d77c8c5e162b78a2b01d, 0xbcf79acc4322a600266c89bce51c0047ebd6aca44c341c2653039440017f502cb27d034c005e2bc315aee0f75020b070dfcc0e65259dfd9d02195f02c000b6a7a8860003dd4082c99a6523480c50526e5a02c0002bc57607, 0x8ac075a303963365ace1a7bdcc245d33dc1633d979c1687851823326440570b89626a805bdbb7c38504160bf35e370f75813289de37b98846ebe1902809012e640bf00034ca21471c37f3039942a71bde8c707d03706e000, 0x6f60b0c79945256040a800bc3772aa5ee69d77f0bde28acdef0e1410586be37b98846ebe1902809012e6402c000d41a75dfc2f786ee19124656a50c7605108dd78dc0000880e350bc3772aa0eb611796ca34ebbe4618ade2, 0x62b789848ba67b1584b5df03ad181cb2219ecbd995dcaa83ad843193ee706cb6140442ff0bd9c34eedc0ade61b26bef3bafbdc65064607b02b28dace13362044555a4dd7c0160006a1786ee5541d6c100ab0869d77f0b8dc, 0x17e00009de6bce650574ad0580005f822038d42f0ddcaa83ad845e5b28d3aef91862b78a2b01d68c0e58cd96b3869d848ba67a33d97e143827dd9932260985c4b3b702b79ef302c2a72b4ad015000071a85e169d796ca118, 0x61f77eed350b576b06ce0b0c4d181cdb5660cbef10d90017baf6ddc524c3c09de6bced159e968418cc5a05e3618c119aa391952b46c800bdb77187a99530319e5300190001a8b5069d5505f961612c00578af000c31820b2, 0x8657e8719586042bc00598bcd79da8d546a02bd650e5c0ec10ca0ae2b50c8578006a2d41a75dfbc3552f7013bcd79c16607b02dd457cad0ae154640d96900e5a306267a370b0bca60832857800612cbd21dde652370005ee, 0x84054640e1058440ca5ee07d85e76d1f50212e59bf51b2000fbb5069d77f0bde1bb981f015816eab285789d3dc0c8c7ca18ece62118286f232000598bcd79c57ddcbc37b5a85eebb4da44f5dfbe16045019415c0b2fbdfc, 0x632c8acb309174cf467b2fc281080a8c81c20b088194bdd85c558d90644d41a28d629531fa88b0974e86c8001571a611822bcb6508c31512c071a85e1bb955075b0869d77ef145603ad181cb19645659848ba67a33d97e14, 0xaa83ad8434ebbf78a2b01d68c0e58cb22b2cc245d33d19ecbf0a04202a3207082c220651825eec2f33670cad282db825bf56f2c51cc1352471d86e000045796ca11862a2580e350bc3772aa0eb610d3aefde28ac075a3039, 0x94237000022bcb6508c31512c071a85e1bb955075b0869d77ef145603ad181cb19645659848ba67a33d97e1408405464194b3869ce0deec2e4407082c1b3386568dc6dc12c9fbf51b2000115e5b284618a896038d42f0ddc, 0x142289785b8b7273ab34d743437000096044071a834ebcb6508c315bc4c24215e1bb955075b08bbf1580eb46072c6591596174cf467b2fc280546419495adba669411b380057d9c34e7dd99304c2efd5bcbb16285ecc8923, 0x1455cd105713dd1d8a695926a17d5f1829a10dca085f00036700022bcb6508c31512c071a85e1bb955075b0869d77ef145603ad181cb19645659848ba67a33d97e1408405464194b3869ef760b382d0e66cad1b812c244e1, 0x434a9ebecdb5e605400022038d41a75e5b284618ade26121080a8d9c002befe5f712d786ee5541d6c22efc5603ad181cb196456585d33d19ecbf0a0c8329670d3deec16705a19f7664cf9826171b908e34a224dd7c2fd0a1, 0x67ed1c0e60e0796519081c000c381d81c000462f2d94b2cc540e350bc2d3af15dc8ad77d84d541d60745d5ee610cf9a333d07233f05b1965f670e0e1434ed0c1104202a366fe05f0d81b4201b1be0288349f623b562b18a7, 0x14e00094869b735284b000a7d80d700690001b43604061f77eed350bdb772ac57bb737bc948b75944e02f800bdb77187ddfbc0055805da6a058582022bc4c16228f362b2081d8006983a41100002b552f05b0bb977efadf3, 0x19e002f6ddc61f77ef0015601769a816160808921b3d0c4cf9a30c80720699081a0017699f346190320005e061890aed35069d786ee3041d6c1580022bdc0e41f20f2e0c659133768afb8681f8794cece08c800158eb35b9, 0x1b43630fbbf769a85edbb956ebedb9a955606e573270b2a9f6035c0384005e02ec1ad762b51b8000475e0bb9769a816161956c948d011eb299437aacc8295917f54ecee4c9d31b2002f008f5e45f5c38d0000c31820bd, 0xb7352834acaac63a468118650ced050d90016e6f05da6a05858202211ebc9bd6035645ccbf8e5742112b11108003e48c000b647208800061f77f0986d51a1b0205da6a17b6be8e15e6ca10533b3c838c7480054e74e4c8e3, 0x65382d9eb4535386419a0c07c32190b388a8c93098d134833d9ab2d11c3650283a23c111e717311c0004705fbdb77187ddfbb4d40b0de0c08367138791b20004730fbbf84c2f86d51a1b0205e0bdb772ed3502c2c33020d9, 0x68a0f99c33dc27789829283f06b198b1a1c22ed9691d000c3eef862c2656eed5ed68a0f99c05fc08384680e10005c190da96624f47480061f77eed350bdb7703605f12cb2afe5e002ac00b0b041cb20c1130cbc4c14d501a, 0x68a3a6cf86c0be2587295b26a386cb3286622a06c8d9000c3eefddabda189a283e671772f03006a058582022c263a43605f12cb2afe30527a365920d90008141d11e088f38b9935000c3eefddabdb7700ab006a058464062, 0x8178af0305c084f5920cf65a2ed8d13f11ebc88c1e2168e848c000bb4d42ee0965957f0b0de011e4603cb7aaccac8bf8e3230002fe28d08156ebedb95e6af4f25631c64fc0030fbbf84ef6ddcbc0c02ed3502c2c1011062, 0x60a4d48c3351a2c5c5db2965a909a01c228356ebedb95e6af545d6354e9fa981180004d587ddfc0823dbd2b2c505cc224872715c6b9adf28200187ddfbdb7700ab00bb4d40b08c80c4d141f454670cf43605f12cb2836a8d, 0x1b2001a7582c14230b51570015c6b9adf29a002fe28d080c3eefdda6a17b6add7db72bcd5ea8bac6a9d3f5302880000adedbb8c3d805dfbb4d40b08c80c4d141f4541b2cf70986c0be259655fcbc0c107286d51a101865e2, 0x23000187ddfbdb7700ab00bb4d40b08c80c4d141f45467178182022c263a59e86c0be259655f71ca1b5865e2c083648c39771e5a198b352803458b8bb652cb52134028823d7914d2aea187bb99742fa63f2b223c6d21a0d3, 0xc0956ebedb95e64e2a5563ae6a9c7a06b27f03cac9d5b31254ad00069d786ee5546083ad803fe2926f0b50ab2b2002abd625c04fc0030da8f526a40f42dc1dc4597a202d4c7a00008029d53df751a4fce994dc14bb4ee495, 0x1b20004730fbbf782f6ddc02ac02ed3502c2c103605f12c3956506d906089865e260a3203161367ad147483307cce22a11d1b26b4e333527ae3d92397230c68a08bb2b4cb46c800bf8a34205edbb805587b00bbf769a8161, 0x11622ab996500177ef0300bb4d40b0b04c002b07295a0017b6ee30fbbf7800ab00bb4d40b0b04044c32f16040d81b42028d0be259655fc14ea9c6ce1906cd159f346c169081cb33632c86ce24eb2c28c6857d4babcd5ed17, 0xd2bc93dd55afa5c9d7c691565a8c2aedbf35cd622fb5d289d6bb3e93618b09cd19cc56d96940176c546c80061f77c4008bae65c80030e1002000030fbbe24c4a57d2dc00094db9a7ca3587ddfc08eca34a0575ecacc285b, 0xc08c3ef6ddfbb9769a803b1b25c94697ba99569c22ca0145943600a000a34b755a2f6002efdda6a0b243695a2e40001ddedbb8c3eefde002ac02ed3502c2c101130cbc58106c95a592b28ab28da7d80c94b89b72594b755e, 0x6080898633e484d181cb19b39658518cf60a0f99b9f88fed1705bcac080ecb92ca2ad80dc486c144102f855aacb5a483db954c9f6bdaf24f6a2a989650000ed87e0402abcc4990765641c005edc320d9a2b33c1636400015, 0xbb80ecb95dfbef7f30015a524288205fabe0608000150397bb0230fbdb7701d972014c02efdda6a178b09b4607cd1705b29034596fbdfcc00199490a20817eaf817d000072f701561ec02efdda6a178af6ddc2c384c640d9, 0x660ca305a4267a56d968bb3220029f01cbdd7b6ee01561ec02efdda6a0585820226197898283bc08102f854cab5596b4db9bdea985baed114b90b5139af62ac80069378c56410cf2053653a21b31e0000a81cbdd81187ded, 0x3b20e5a33386481899eb452d0cd4e08d3732a32741c80018a2fe82d7027040001cbdd7b6ee01561ec02efdda6a0586f101a65382d9eb452b60f90632d64833cd88000397baf6ddc02ac3d805dfbb4d40b0b04044c32f1315, 0x594e270197d0765c9bab04045789d946940b2c9b532b328af8e45fd6bacf83133d68a56c1f0e965ace1cb8bb732c56581405033a0e40000397baf6ddc61f77eed35057c6c40ab002c2c10115ac6180ec67a42650d02da940, 0x14608ab2ca7125f582022c320f8e08c8670189cc8e9966e5d408c318b04462800bad64ee7dd14a431532cef18a002e790c2180000e5ee076c3f0201575e5a8559ca000072f75edbb805587b00bbf769a8161c08028c1156, 0x94ae64e40000397b80530fbbe057025edbb80ecb95da6a06096518f13b4f9bad4cab472040baf3951a455de730ad9dae5f9328ba56b8c568acdcd7851966314000150397bb0230fbdb7701d9726ea430ca300bbf769a8161, 0xb59810051822acb281d97231e275c4991b6a0e59c3463b250062df0ab29ba9f375390eca34a051a6ebdb5399094652580c5000c382504a000072f75edbb805587b00bbf769a81616080ef0208078e141d79396af08e34c6f, 0x609789e53291a22ed8b9c80000540e5ee61ec02efdda6a0028c1156bdb77165161608088bedacc080ecb95e231e275c4991b6a28c1cb460c4cf462bca6523445db1718a0000e5ee61f77eed5edbb8055803502c2c101117d, 0x59431451389362c10115ac3236d41cb460c4cf5a2b0cbc428c6cb056703458b8bb452065a03244d67670183b2e4dd5d95fd40a34db532b732651464f23aa002c95d10320640001cbdd7b587ddf0c4cf6ee015601769a8161, 0x3c8650f94a578e37e23c10c507c8000150397b987b00bbf769a85e207630c2841088f8a0f900096701540b988470c8f2000bfb1a5028d3820e64ca4b09e4a04ec0002fa072f75edbb805587b00bbf769a8161c08028c1156, 0xbb805587b00bbf769a81616080ed596287d11c06f9f6000072f703b02b81187dedbb85c9bab00bbf769a8161608088bedac014608ab2ca18a289c4991b6a7641cb46670189a28d16489acec1d567a28ef1317176720a0603, 0xc467600001cbdd7b6ee01561ec02efdda6a05870200a304559650c5144e24be991146c10115acb6a0e5a31c80c4d159eb383b25030183b2e4dd6f10d138cc5d920bb4d6754ec1f2732dacdc1f688f0d0281d5000072f75ed, 0x2acb29c497d32228d82022b596d41cb463917886c86267ad14eab3527ac9067b2d176c68e1113670764a06030765c8ec4b3868e64fb1d800180c0a81cbdcc3d805dfbb4d42f103b50230c283e4c505ccfb368864e64c2c23, 0x176c68e1113670764a01b1c074f81d9726eaec8ec1b420ad79cc9f650230c280f77c96086d9737bc7600030fbbf769a85edbb87ca52abe3ec002ea4b53e40000e5eec08c3eef80a18a289d901560b7b6ee300bb4d40b0982, 0x19ecb45db1a384762fec6940a34db439930aaf90d4e8502028005d4962868000150397b987b05bdb771805dfbb4d40b0e04014608ab2ca18a289c497d32228d82022b596d41cb463917886c86267ad14eab3527ac9067b2d, 0x68a0f99e836bb8055805da6a0585825e2794ca4688bb64a3140001cbdd7b6ee01561ec02efdda6a058582022bc4c141de040145f6d618259455b018c5144e24d8991b6a28ca01d9072365a33380c4cf5a29c83aacd49eb24, 0x984d1d604420002c857afa8780054948c760002812fb2c902c6918a072f730fbbf76af686268a0f99c03bc092c25cb994c268dae8520a1580ea80037673d9d1c80012c902dfd3f62a8ccbec2fa0000e5ee61f77ef6862, 0xb2f2c902dfd182fb0eaa818d23140e5eebdb7700ab0f60177eed3502c2c10116130c4d147480a07781069b5d72e761220520a0879d7b7b44291523067b050688f1946bc8840017d8d32926ba9f48c001375151141faaaa45, 0x9060ccca1b40ccebd2940792e19c13afd25abc115800bb4d41a75e0bdd85d7f0a1158948002058d2072f730fbbf84c055edbb8055805da6a058586305077810d8a2ebf8cac2905043cdedd79200cf608329fd8344c917000, 0x3920000546999a072f730fbbf76af686268a0f99c3999602d259205bfb7700ab006a058582022c263a59e8366197898283bc08869a02b7c145252120a4574f93742cbe056dcbb2d17691d8d0d1220cd5d813d6d0afafd2bc, 0x176a0634b4507cce1cccb0964816feddc60058582022c263a40530cbc4199d7a9836c19dbad71328fc5b51320a414032b7b8875f4ad9495facb514b0119e90953b2492e9ace4a75ad346126a7c000666cbcbb4ea002a41c9, 0x61f77eed5ed0c4d141f3387332c259205bfb7700ab006a058582022c263a41b3050778111722b384c68aba6ebe09f02bb753286d1f8b8d5697bc5ba2b000072f760461f77eed35002a0eef683660a7098d1574dd7c03133d, 0x2ac3d805dfbb4d40b0b040c4d141f03664a345828c563470a34b387332c0054cd964814116131d2c330221a680adf051495548293742cbe0441cbdfa578ec2418333286d1d7c977fa09c6b55745c0000546999aa040e5ee, 0xbdcc3eefddabda189a283e670e665800a99b7700ab006a058582022c263a6f160462a8b8d8c2c2e6525c3df70a41413ea1e45c0023480a02a072f730f60ac030237b75e9f0900653fa9f4001322676053e0000397baf6ddc, 0x397b987ddfbb57b43134507cce2ee015600d40b0b0404584c7483bc08e6515cb0c068b8aba7d75e19e0d194158da96c0520a15c6beafd456001375f0964816fe8576ea650da3f171aad2f78b74fa00062a2b49ea063481c]
private def sub_c_0_4 : List Nat := [0x8c9b93c8040035b9545f454135e4f957396c6800800b6472ce58005031a587ddfc081482810d43cebd175b848a8b8006048d2ebecbcb240b7f460bec4e05f422a4653edf833d820cb25e0d11e45c0000546999aa05028c5, 0xbbe189a28590ae0cd46b8da9956adc95008c0014097d8d28a144cba008000ea97d96481634dfd18a072f730fbbf76af686268a0f99c5dc02ac01a816160808b098e906c0281de0418365df6221390e6515a2e6c40842281e, 0xbb805587b00bbf769a816160808b0986268a3a40519172e502744cd0ca72c004b240b7f46281cbdd7b6ee01561ec02efdda6a058582022c26189a28e9077810ea80100802cca1b47e24c82335e6f68acc8940002002f6b0f, 0x3960000e5eec080ed02b6a8d2ebe595fd61f77eed5ed0c4d141f338bb8055803502c2c10116131d20d80530c6bcfc4e4399396471bd9324f980ac0c83650bf5211d5941388459cb00160833c1a3aa00000c69bfa072f75ed, 0xbc5811d79cb32832805e02b02dd6419d51788a17e8c799b35d8ab1a64aa7ce714036e33d3737b9c42293e06b94153acc5ea3090f23ea703960000e5eec091a5d7b0fbbf84c0501560ac001d8ac3966d0901d56f7334c8940, 0x76645cb9401a6921cca210012c902dfd18a072f75edbb805587b00bbf769a816160808b0986268a3a4e585708cdd4ca1b47e272c0017d9651a6fe8c50397b987ddfbda189a283ebb8055805da6a058582022c263a41b00a, 0x948ac0000a39688502c690397b81da2823cf3a1b173450000e5cb240b7f40e5ee61f77eed5ed0c4d141f338c260281dbf67e2e64994a685c644a0228000072f730fbbf76af686268a0f99c5dc02ac01a816160808b098e9, 0x2ac01a816160808b098e90148b93ea7d000072f75edbb805587b00bbf769a8161608c318283bc08524a454a5693b832939378918d527d000b69cea460016e0d1c3195650917000014072f703bc093366bcad53edb9370ec, 0x397b987ddfbb57b43134507cce309ddc02ac01a816160808af103bc090da173982e6e65aa22b2929f58ab312ae4f5371a39730c655b6e4e050c6a4184fa0000e5ee61f77eed5ed0c4d141f33873272c0097d8d37f462ddc, 0xbb805587b00bbf769a816107781195879512000bec69014072f703bc0935e3b29f7309ba0784a50c0000e5eebdb7700ab0f60177eed3502c2c1186305077811aea2b0ca4e4aca463548ac0000a4500b0e5a212fa816348c5, 0x2c2c10116131d20ecc8b972813a469b994fa000e597d96481634dfd18a072f730fbbf76af686268a0f99c00abb8055803502c2c101de044428a01627d23c4ca3ba2b7332c25336e50ca24329392cc5a8a4a28000072f75ed, 0x4faa2713bc7a2b7c2a655a1028ae66cd753e0040001cbdc0eef6ddc02ac3d805dfbb4d40b0b0427204ce597d964816348c50c4d141f338c088acb33992932c0b536e4560000e5ee61f77eed5ed0c4d141f338bb805580350, 0x28072c000c5014072f7604bfb1a502cb22fa72c00baf45075510b7b23c4ca3b865512004004cd9af2b54f84a4dc8a0001cb0025f502c69bfa072f75edbb805587b00bbf769a816160808b0986268a3a405228b0320d5a4ee, 0x44d1474e04362645cbbb4280af955248c077dcd1ad86035c553ab49d88a00001cbdd7b6ee01561ec02efdda6a0585826045121e46fa4f4420000081cbdcc3eefe1301534257a9f1871fa6d1fb154665f6497c5047a1b991, 0x456000008c50397baf6ddc02ac3d805dfbb4d40b0b0404584c313451d202b021d5b049b8e5865764884d899172e8a1da1404e07eca7a486fa68c324ab45000032d824dd7c03381cbdc756f6ddc02ac3d805dfbb4d40b0b04, 0x2ac01a816160808b098e9014c141de04362645cb94094ce65ae0ab6dc6f0a4aaa8657f13e1208e28a00001cbdc0eef6ddc02ac3d805dfbb4d40b0b044504e40986268a0f99c30c60b810acbfe3545252316a7322adb74b0, 0x8473b6f38abbb57b43134507cce2ee015600d40b0b040443a41de046f70b819ab47334e6c0b5c11472d371cb000644a022b0000040e5ee61f77f0980a456645141409a08a000228026072f730fbbf76af686268a0f99c5dc, 0x456001140010397baf6ddc02ac3d805dfbb4d40b0b0404584c313451d202986305c092bd40c7e95b08e769cb4f84c994331c0f80ac0c834849e0902b45fb289d94e512872c0001cbdcc3eefe130140066822b95ea05144ad, 0xc263a41de04322cc510e2778f456f8136502dbaf34b373268dae4be0987ec551997d609c124c8456001868240480000e5eebdad140560495b08c55ced4560cc9b37b26c0000a81cbdcc3d8003bbdb8129cd5a1025a9a9978, 0x23140e5ee61f77eed5ed0c4d141f338bb8055803502c2c10116131d20ef022816dd79a59b996b81282626e3472f8fd8aa332fac138249909f4001cb4500046281cbdcc3eefddabda189a283e6717700ab006a058582022, 0x15779d43221c4ef1c9b51526c0000e5eebdac3eef86268a9f51400a95b08e76e04bb8055805da6a058582022c263a515a7c0760f99c0abbcea19bd83385c72d108c5be04d9c69a38bd4d0a1136000e5ca00f77cee6543000, 0x6a058582022c26189a28e9015811d92216f415c233758066d11400026c3140a81cbdcc3d82b00c086d303b7524015dbd9cb000072f730fbbf76af686268a0f99c5dc02ac01a816160808b098e90140ed141cb4569f656c23, 0xae119ba9b44fb03d44d73a4153445024b735554500061f77c4106b11756eaadb9512002cc3988ec9f40001cbdd7b6ee01561ec02efdda6a0585822b2c5100df894f1be93d1580026c0046281cbdd7b6ee01561ec02efdda, 0xbda189a283e67a02aee015601769a81616080ef0206a43a8ae1ba8b2b2ff9d7a0c2921642bb24bee5ec6898d66aa30005820ca9ba6d29f5160006281cbdcc3eefded0c4d141f5dc02ac02ed3502c2c10116131d20ef02059, 0x60177eed3502c20edba9d50aeff8e514953c0000e5ee61f77f099913968a03133126c00462dedbb8055805da6a05858202268a3a4050590ae1194697b456a2a1ba8c31b342fbdfc5545ec002280264d8008c50397b987ddf, 0x4dc3140e5ee61f77eed5ed0c4d141f338077811508501003b1a9b992e70b551000b7112d3701cbdcc3eef83bc080568a8e711f6f886d5548abb4b52a100072d14001014a78329329a0a315000026c3140e5eebdb7700ab0f, 0xa995684097b0009badc1360023140e5ee61f77f022a2156a968ad5911e15c86baf48a914001360023140e5eebdb7700ab0f60177eed3502c2c10116130c4d147480a60a0ef0213810103dd7d987305cc234378ec48152800, 0x61f77eed5ed0c4d141f338077810ca1b46bd1d9ccde7238a800013618a072f75edbb805587b00bbf769a816160808af13152f665063b752f60000e5ee61f77f099913968a03133102ac001de042f6dec5610531aa8122df0, 0xc088a122df0514ded3e2a281ee613eaa024181d22800450916f813618a072f730fbbe188052a2730a9551000be17b5a2c2304f3361629f3474b152800514072f730fbbf7b43134507d76950602b02bf544d205440000e5ee, 0x528d012120a65a91dd80d15140000e5ee61f77eed5ed0c4d141f338bb8055803502c2c10116131d20281da4572e5007bccd73308c55de77ce914001360397baf6ddc02ac3d805dfbb4d40b0b0404584c313451d20298283b, 0xbbf769a816160808b0986268a3a41de04156a28ea865328eca068465140000e5ee61f77eed5ed0c4d141f3380260ec55be77322d2ee015600d40b0b0404584c74b3d06cc32f1305c084e4b553e5557f2fcab05f8b5e4dca7, 0x60177eed3502c2c10116130c4d147483bc08a89d785708cdd6069945440009b00118a072f75edbb805587b00bbf769a816160808b0986268a3a41de043aa194ca3b281a119510000140066813618a072f75edbb805587b00, 0x5555cc0288b3ec000050019a004c9b0c50397b987ddfbb57b43134507cce2ee015600d40b0b0404584c7483660a0ef023af37815c2360a554dd527bb43286d1e3be9908879cc9c20a47d8fb00026c3140e5eebdb7700ab0f, 0x3ec002f6b0fbbe189a2dda6a1812c10670ca09d373b2769322f8059554015452a20017dea805bc3e85adcb6dab6a280000a0033409b0c50397baf6ddc02ac3d805dfbb4d40b0b04c08a29510db3ed60833865764ed02c857, 0x68a3a40503b73108dff4363ab60832a7c3286d1374d043aa7e6d2a20009149b00118a072f75edbb805587b00bbf769a816160808b0986268a3a40503bc086c4adb97281340fb3d1846a89d79bc0ae1195537549e6506fc10, 0xbb8055803502c2c10116131d202986305077811228133ec8a1512a5396a78ca28c7de8ae680db0caf1cac90543c6a82924685ae64e5800c081193e37b54a00114136002072f75edbb805587b00bbf769a816160808b09862, 0x3e47280062778f4551400018a4d8ca3750397baf683618ec68dbb0fbbe1880ab00bb9769a81616083285e4832f672ef3022c26d147480a07781152a9e4fb1da5040f04e7d8001360023140e5ee61f77eed5ed0c4d141f338, 0x3e41faf855ea98204fb00061f77edc5f0bdf6e6e406b115546a82163e4000bd9cbbccdb9409360023140e5ee61f77eed5ed0c4d141f338c260281de0432981dbac830aea61d91f636250268228be1532ad081394d72fd399, 0xae61645603e67b78813a4a7deded3595b72ec91460cf1a2cb59a8bb2f0f7922800ba903946000bdac3eef86268b812a655a04e205f7bb208c914001ca2f672db71360023140e5ee07781303e026eb20c2bbb26ce1296c26e, 0x7a2e5ca04e88205b46faaa49e0040017b3963140e5ee61f77c2504c4dd7c122d5042d7d2bc245000072f730fc080ece501526d77cbd9cb18a128265edbb8c02ed3502c2c10116130c4d14748016dd798fb1b44dd7c122a52, 0x85b1a50297d75f335aa4d753e9b9142a15dab8670a4f0b02891853c26c0000501cbdd7b6ee01561ec02efdda6a0585820220778103161368a3a41f33818a0049b17b396a05b75e63947d8da3f37329148296a08c8adf7c2d, 0x661788e58002f73b617134394002ea4b72f60000e5ee07605587b00bbf769a85e2bdb770b080119036582022618cf921346072c66ce5961478120797307cd1705b29034564b83eec2233d82b373f11fc5d80a502db9fa96a, 0x26c072f703b02ac3d805dfbb4d42f15edbb8584008c81b2c101130c67c909a3039633672cb0a3c0903cb9b9807cd1705b29034564b83eec22f2982b37386c84053f5394328e5a4a86ef39029ca0016070160752ea66d4b2f, 0x114162709f600188455bce86c5cce50000397b80ab0f60177eed350bc57b400b4607cd1705b29035770b08c81b2c101130c67c9081cb19b3965851bca2e00281de042b303cb99363942af10cad19472de71b42649f49b000, 0x43a8ac9a9f66a819545cd0460000054cd0397baf6ddc02ac3d805dfbb4d40b0b04044005a30392e00f9a2e0b79472cda0ca26d789948c81b2cf867b0c484c66ce59660acdcfc47f17628c1de0443a9f66bc2c53e6bd3735e, 0x53e7ecccc7451600187ddf00c01445a9e000072f703bc08d51aeab248a003108ab26c072f701561ec02efdda6a178af6ddc2c2004640d96080898633e484d181cb19b396585183e68b82de51700140ef020ca3966d0e5132, 0x796fcd251ae8470b15100026c072f701561ec02efdda6a178af6ddc2c2004640d96080898633e484d181cb19b396585183e66ed14050abc428c256cb03ab608338db35e9154f149864e989928b460002c126e0cb350fea8b, 0xbdcd3aef9bb39ec7c799192ae9baf81590ceb62109fe38e22eaa8f3000072f75edbb8c3eefdda6a0ade9f5824dd7c0339d502ac02f103b23c112309125b17eafe2a5000072f75edbb805587b00bbf769a81616080ec651b4, 0x19036582022618cf921346072c66ce59614602879a4551671c0001cbdc05587b00bbf769a85e2bda005a303e68b82d9481abb858582022618cf921039633672cb30566e70cb83ee19f810d70f32f63cc005e1bb9551820eb, 0x3f11fda2e0bc08a94799328c2dec191c70003cc9b01cbdc05587b00bbf769a85e2bdb770b080119036582022618cf921346072c66ce596146028e3a8b40a30d10caf1e60009b01cbdc05587b00bbf769a85e2bdb770b0801, 0x7945c1f733764202982aa238f7dd80aa749ca968cab03e071c004ec8e965d580002649aa30aa5000072f75edbb8c3eefdda6a0ade9f136b047540ab00bc4584008c81b2c101130c67c909a3039633672cb0a319ec141f337, 0x2c23206cb3e19ec101130c4840e58cd9cb2cc159b9f88fe2ec5180a23c7c21bcdd2faa8800136b049baf80670397b8ea81346005587b00bbf769a85e2bdb770b080119036582022618cf921346072c66ce5961460f9a2e0b, 0x26c072f701561ec02efdda6a178af6ddc2c2004640d96080898633e484d181cb19b396585183e66ed159080ac08ac09926a6f70ba1b83435e816b9a45512a88000150397b987b00bbf769a85e2bda005a303e68b82d94ddc, 0x95af38652a20008c09b01cbdc05587b00bbf769a85e2bdb770b080119036582022618cf921346072c66ce5961460f9a2e0b794c841d8133ab60833a6ebe071dcc1732937dd80aa749ca886524a79d0dd029c70009baf82a2, 0x67c909a3039633672cb3210145cd5111f54a9f70393454a0008f9324faa940011e23f6048f80038e072f701561ec02efdda6a178af6ddc2c2004640d96080898633e484d181cb19b396585183e68b82de500a0770de34a05, 0xb396580511f57e4c961cad3ec7d800423bcf1d96180038e0540e5ee61ec02f6ddcbbf76800b4607cd1705bca6a058582022072c84b800ac0e72c9a4ad9db08d5f80038e072f75edbb805587b00bbf769a816160808986001, 0x7cd1705bca2e0fb99b80a077811181c754a7d9bdbcb86ca88654235650ba769af0640d230d3a51a22913a890d7556aba216ba9cd5352e18671c001c70397baf6ddc02ac3d805dfbb4d40b0b04044c3000b3e484d181cb19, 0x6080881c9707dc12264281bc43206cb19b396585180a0640d146a89a9955510858b716e657a643eca9c1a0008d25f66b9f60004d80e5ee02ac3d805dfbb4d42f15edbb8584008c81b2c101130c67c909a3039633672cb0a3, 0x67c909820220725c1f70489900a2f3281bc582d9481a1903658cd9cb2c28d82b373860281a476a3e7c02c0a11445ed46a8935e88522caf40a0d0001360397baf6b0fbbf76800b4607cd14e384bbb8055803502c2c319f242, 0x2d1af683e68a71c25ddc02ac01a8161618cf9213040440e4b83ee091320145e6bc582d9481a1903658cd9cb2c28d9080ac080d1bd86623e4d23b0340004d80e5ee61f77eed00168d7b41f34538e12eee015600d40b0b0c, 0xbbf76800b4607cd14e384bbb8055803502c2c319f2426080881c9707dc1201a5824dd7c2aadb9a9875664028bccdbaf10c81b233d8cd9cb2cc159b9f88ff82de511f264928651121e75c49498b1e60009b01cbdcc3eefdda, 0x67a3203100a000072f75edbb805587b00bbf769a8161608089865e2c0802800b3e68c3212103907c364b831968afbace5961464d8e384b0900d2c126ebe1532aadb91e6dec2c0a285c99139aa7a6a004001360397baf6b0f, 0x730525ff93d4157dcb53246dc041d839948c7c5cdc7871a040005cfb260400800061c0d01a000ba174da6d49b64d3cb0071620b4d9bb452501843132967c85d2132c0680000e5eebdb7700ab0f60177eed3502c3789d50d9, 0x280e5eebdb7700ab0f60177eed3502c20ec33810146521ff010000072f75edbb848a9f06702605587b00bbf769a8161608089865e260a0ef0259662a0d30a157c320f9943303229bae40c867182dff5f0bdecf5988e9, 0xb9c58045950272ffaaf4582e6526f797bbee5aae51f0157886e68fe6a823431bba11a00186b4c0c618c005b24285ec0026ebe0c3eefdda6a17b6ee550be91615ba8a2c00000e5ee61f77c1d8152249489b000a99568a80f3, 0x7333bc7f00025356c0e5eebdb7700ab0f60177eed3502c378982e041464986833807cd143133e19f2089b57111aa48468004dc0540e5ee61ec02efdda6a178af6b3807cd1705b294221899bdf0a9b770b0b0460a0ef02571, 0x2e002e834cba6d36a454961b64ee906f69eb4c533130c2cf5a2a1807a0f99f31a6701740bb4002e0000e5eebdac3eefdda68c189a2b380277700ab006a05858203bc0822c9cbfe730524bd5f72d4cd5b710138cc912326b, 0x78e4c8fea1d9b44b55356202e0000080a1469baf854d0397baf6ddc02ac3d805dfbb4d40b0b04044c318283bc082358c83968c18b098c567ad1478bff1fc992aa96054f5c4b92fe26d37afba1056e05eaba1b02e00187017, 0xbe03cc0bd9662b8509b3303235c70596066222cbd3fe02e001375f01e720c94d5ba9a0040501cbdd7b6ee01561ec02efdda6a05841de041463400b99436894ab8a92b9c580459507fd578b9949bdf7dcb55cac43735aa3ce, 0x2f608abe0a272c56415f72d428c67b6ec42ff99f3982e60d8310c51a2d518d32267ad159a8523840e5ff93d67188dcca461a67c5cdc7808c9f21a0170015340080a0397baf6ddc02ac3d805dfbb4d40b0b040457881da6e, 0xbc4c141de04b0455f0513962b20afb96aa7c28c67b6e7fccf9cc0360c431468b1a644cf5a2b353840e5ff93d67188dcca463e2e6e3c2b407a00009801014072f75edbb805587b00bbf769a816160808af1305077812ad929, 0x6a05858202267ad159ae167fe0f99f33864984d401c61d2919cc85d9de32a0802d7875782e8000397baf6b45bb805587b00bbf769a81616080ed3e26b79d4d06505d00004c0501cbdd7b6ee01561ec02efdda6a058582022, 0xbbf769a81616097881de04272ffa9f43d7305cca4af45257d2fb96aaa601aa90ab6dd885539012f41743160b67cca70b2130345ee7006e0c2f182e80069ab38308000397bb0200a1460edaa3bdb737b6ee01561ec02efdda, 0x2e4e395b9497474fafe3845e8aaafd55eaa44d9290d0904650678f967d3941b062bfb1a59133d68a0e5ffb38a4234c08a7c3930c9fdb6e0c2002c85d20220440000a1476e6a503d4dcef6aad4e026072f75edbb805587b00, 0x2c2c101130cbc4c140bdb977b52aaa83d0c36598a834c280f99860b6624f5920f4ae6e389b3a3bf57f00b80000205edcd4a07aef6aad4e0260280e5eebdb7700ab0f60177eed3502c2c10115e260a0ef020a30ba75445d73, 0x67afff0826ebe005587b00bbf769a85e20764f54642304f5317f18d886184005824dd7c00a81cbdcc3d805dfbb4d42f15edbb8c141dab7a7cbf6b8ad8bf97e89b25290444c1e8000020280e5eebdb7700ab0f60177eed350, 0x3395c4ff18b13ae24308000397b987ddf077322a604c4d7036779940de002fb8010397baf6b3dc20d15375f002ac3d805dfbb4d42f142304f542a661fbe81b97f5748895c6219840dc002a4a150dc002fb8010397baf6b45, 0xc582d9f3466538581ca112e16a4b2cdd5fc28ab8afd316e24308000397b987ddfbb57b5a283e6700059ee1667cffc1dddc02ac01a816101428dff5824dd7c0ea81002e04d82604beea786d86166a3459206e7cee643788b, 0x4dd7c03754c116670ff571316275c486f00028c0e5eebdb7700ab0f60177eed3502c38117f0a2ae2bf4c5b890dc0000080a1460400b81cbdd7b6ee01561ec02efdda6a058582022bc40ef023feb049baf803dbeec0430aa7, 0xc218641f33e652ce3099c61d33112320a420722434b93de44022c9c74ea9828800002072f730fbbf7681dded0c41459f34689b0d04683e1a6cdcd7851001520fd08d0017dc5181cbdd7b6ee01561ec02efdda6a058702582, 0x7fea719c4789dee647f0000c20040501cbdcc3eefdda6a0055801490200eef6ddc2c2c100b86f2720140317aa7cbf6a55b8be17dc3755aae3607020a32e65ab10b54594db855b98026089865e260af38ca05167ad159ae16, 0x61ec02efdda6a05858200a0c252437939a7cbf6a55b8be1606fbacac085a9b70ab73004ef13050dc0180297a0a2480990fe67b82d9481a42337431aa77761440001cbdd7b6ee01561ec02efdda6a05870b33e0c4d159a83e, 0x69b7509e95e69eb4da91970e2c40533041d70518293e67049a33b196261dc9516c0d03087d4104a24c5aa3ce0540b4ab12031b5f2ad3e994462d6b2d5360759375679df1d95b2989e00a80000102005c0e5ee0777b6ee015, 0x61c0a815000a8f74186b4cba6d36ea5d7b9eb6aeb5d1b21520af34f0e2b4da9197620299820eb60ac4c9f3382d84f60a02a0f03e86fc0da804c1893cb360481f482a00151ee834cba764ee7dd1b20c36a4db2a9175eeb5d2, 0x2c2c101dd4cab43d1c23a300c4e46d8275181840000102005c0501cbdd7b6ee01561ec02efdda6a0585825e260a0ef020a30c25cca486f2725aa9f6215fb6042895790433c8a33e79c188628d1264cf5a2b357fe0a828800, 0x14444daa8510000040501cbdd7b6ee01561ec02efdda6a0585820226197898283bc080400b851b2cc541a6142ae0f998191c16cf598bff27ac90308a232044daa8170000540e5ee61f77c1f30027ac91375f0bdb772ed350, 0x601769a81616080ed651145f15c153534b2f250f40444645cc81bce0d00000e5eebdb7700ab0f60177eed3502c2c101de046aae248a063000072f75edbb805587b00bbf769a8161c08bf44eb890c20000e5ee61f77c1de04, 0x27ac906880ac2656ef161065205c1de040a2186a5572b716e47a5f0aa356af921670818c2c9530d15a437aa63466ca9a5372e4b06b8d745da18c002da8a41bc0001cbdcc3eef86312e85af958bb717c030d810a37b6ee015, 0x8461c4000150397b987ddfbdb7699f06268a0f98013d649771a816160808b098e902e004051290d16e5deab40d95547a4e2a4108c378002536e44b5580d00000e5eebdb7700ab0f60177eed3502c2c1000e1667c189a283e, 0x2ac01a816160808b098e901456ef161065205c1de04524ad03bdf051a9b8508572a74e540b6e094d4dae1737331343c0006a1556dc5b94c8a9e6f51a3f61dc0030fbbf7b6ed33e0c4d141f5dca9b6e5ded4a71aa4a904e2, 0x4c8a9e6f4953321e00006302a072f730fbbf7b6ed001c2ccf83134507cc009eb247ff771a816160808b098e902e0281d86f0e23d03c54aae56e019df00eeb2872b8f0de0000e5ee61f77eed5ed0038599f06268a0f99c5dc, 0x1f35c031800c2cc3eefdda6a17b6ee4c80f0259dedf042556edc26e9bd53af92f4add7d2bd2e693d5989c2a8ac21e00030fbbf769a85edaab532dc5b9906990162a79bd254cc896000c3eefdda6a17b6c0d4a0596e2dcdf0, 0x156dba5686f000072f730fbbf76800e1667d84c0ab006a178b085edbb8585820220c4d147483e670691ff80a2b605c1de044f04f5920630ded55c48e50f03d2a6ce2b72ef6118abbce9e6a754a518f9d7a2ed3935e1fddf4, 0xab6308e48c17f62980001cbdcc3eefddabda189a283e6717700ab006a058582022077811ae399393135fda811a94ac61000a95539375f04f3388ff5788462ac8552085098c530000397b81db0fc08054452ed2005a84b000, 0x6b95c6e1973733709c2c4d0a0298000150397b987b05bbf76800e1667c18b09863662c01a85e2bdb770b0b0466a346410964dc05c0515b077811aa8ca71239437953c20089a28e907cce0d20a6116e08b9b856b8e6626852, 0x9901e0e40ec7ce13211cad14c0000b81cbdd7b6ee01561ec02efdda6a058582001c2ccf83106366a02b0995b077811aa8ca7123943795360acc6f10d1904d141f338c20ca44b26ebe029adcc9aa9b56c79dbf11634089382, 0xbdb7699f06268a0f86108b04e1c6900685681c4005ed61f77c3134599013256d398460ce768c2000072f730fbbf76800e1667c18af6ddc02ac01a81610c6cd5a2bff07c02b0995b06c05d8203bc08d55c48ca1ca54c378a6, 0x142987087108c15dbaa8d3681dd3eac312d10c388000397b987ddfbb57b59f06268a0f99c5dc02ac01a816160808b098e9002028ad817077810a986f0e2d4dae3982e6e6626a811873b5aa2b40a552aaddb90e200187ddf, 0x397b987ddf12c22eb8b8e26cb62fd5fc1f40000e5eebdb7700ab0f60177eed3502c2c101de040b2329aa8a60000540e5ee61ec16efdda0038599f062c2618d98b006a178af6ddc2c2c119a8d1904d141f0221d384194817, 0x65205c1de046aae247286f2152b611be7390e66919cea56306cb84592ad847d10a000072f75edbb805587b00bbf769a8161c08e243134507cce01da811fce09ae173733134850000397b987ddf1f4132640fe00152adc5f0, 0x11609e9f603ad3545c73e75c6a9af921612e44195d34b168c881897001520e6910000072f730fbbf76800e1667c02b098622b77b6ee015600d40b086366a1c4531530c352adc5f060acc6f13041a3209a283e670ffc1b610, 0x145532ad09670841eb8dca2e572c378976a65a9ae173bf4e6626df949ea3d7d175afd60052aff22018c002da7144400030d14a294000150397b81de0461f7b6ee54ab717c2ef8a2a9825ab8972ab56e6ed34507cce07d081, 0xded4dae173733135408c3a46d50282a153f4ac60d9708ad84388000397b987ddfbb57b400e1667c189a283e670ffc056132b605580350bc584194817bb85858230507781031b3166a346410710c352adc5efbe0298a990a, 0xe20000a81cbdc0ef0230fbdb770b95dfbb4189a283e670c01a8161608d4dae17373313461b5479c148280e5afa1a430d7b12e000a981cbdcc3eefddabda0070b33e0c4d141f33801584cad815600d42f161065205c1de04, 0x1d256c1de042e4dd4ca3550b21b0230e10d0cc56513d71e25c000630020280e5ee61f77eed61667d84c3115b02ac01a85e2c20ca6f6ddc2c2c101de042a61c4b9097156dbb10c322e6d51e70e50d2e242f86c1455eebe093, 0x6aae08650c7b30cd45e315634370dbce29402acbc16a0e20000e5eebdb7700ab0f60177eed3502c2c10116130c4d147483bc08650da35508c9f515bcb79d884528000397baf6ddc02ac3d805dfbb4d40b0b0404584c31345, 0x14b80ac0b75906bf42bd4d9c4d55dec69195532ad335102885c0ce530225c000630397b987ddfbb57b400e1667c189a283e670ffc056132b60d80ab006a178b0832902f770b0b040440ef0207112e297015816eb20d7e857, 0xc456ef6ddc02ac01a8161c081f8682219ca4280001cbdc0ed87e0402b532ad08a102e3910dfa95ecac618a6000072f730fbbe18c3886b0037b6ed61667c189a2bff01584cad815600d42f161065205eee1616080ef02097, 0x44d14748630e21ac1203e02e186902b46ab38a348972a6ffc37be7671534e4bbd7320d8e41f2bc4c14531125fcc56415fc1a2cd48555e708bccbfc95a2b0d14fa819ce2980001cbdcc3eefdda0d605e714690020299f613, 0xe20904b953076ffc0b86f7cee641b1c80d6028adde2c20ca702061a9b481de9c956829ab988a095256255232e6a7dc290a14c001372a110042800001014072f730fbbf76b0b33ec26188ad83bc097b6ee015600d40b0b04, 0x7321ac1b5e2c20ca70210a144145c2b252e64da252810952be21c690a200187ddfbdb7699f06268a0fa715208d20cdc0caf2e6a062510a000072f730fbbf76800e1667d7b43134507cce2ee015600d40b0b0404584c74863, 0x61f77eed001c2ccf831015600d42f161065205ef68a60a3596f826e11412a9c8510000040501cbdcc3eefddac2ccfb098622b61c4319f214d5603f221bdad141f338bb8055803502c2c10110e904825ca983b7fe05c37be7, 0xbb4d40b0b040440ef0261667c18b09b452b63a5ff8630e27c82897212e29aac069594394ad18271a385c7b312d01440001cbdd7b6ee01561ec02efdda6a0587022920d8e2453000be0a342006112e0004b8630397b8389f2, 0x61f8100a97214c25c3195a0e218c000150397b81de0461f7b6ee17208028d805dfbb4d40b0dfc30429c2faa749c342beaf357a9768b871000072f730fbbf769a85edbb8b28b28680c60000080a0397baf6ddc02ac3d805df, 0x60177eed3502c21459e862190d181f3040440e590b0c60a0d19f2422e0fb8318cfbc520851e0b65205efbdfcbf44d85104014e845539f69b48849593000159479db925a000fb4da2540011092b2140005181cbdd7b6ee03b, 0x4b4981300004c00080a0397baf6ddc02ac3d805dfbb4d40b085167a1886434607cc1011039642c318283467c908b83ee0c6c64088a366e05c1de043e0160a91530df52a5086b2ecd4c980000020280e5eebdb7700ab0f, 0x66e4a2f160b6524c050d65b70846214dd2844c000001014072f75edbb805587b00bbf769a81610a2cf4310c868c0f982022072c8586305068cf9211707dc18c51b3725178b05b2902e1010890a254a7c980a2acb108a1130, 0xc4321a303e6080881cb21618c141a33e4845c1f706319f78a410a302e4c2f80974dc28419096a3f386118320000040501cbdd7b6ee01561ec02efdda6a058428b3d0c4321a303e6080881cb21618c141a33e4845c1f7063, 0x2c2c318285167a189a303e06828c1de04064d54643040440e590b3e4845c1f706319f78a41017b709b898040a955604b112b93386e5c2327147d35112001712e39300000040501cbdd7b6ee01561ec02efdda6a058428b3d, 0x34f280b83bc09604193551940b037912be0844989362144a86a2a70c8f01bf1f0bd05088dba5a952b424032001642eadd1bad64ae912f2367f0cd3eb236002b2c429ba508988000020280e5eebdb7700ab0f60177eed350]
private def sub_c_0_5 : List Nat := [0x68c0f982022072c8586305068cf9211707dc18c51817077811aa8552a61bdfd1120000040501cbdd7b6ee01561ec02efdda6a058428b3d0c4321a303e6080881cb21618c141a33e4845c1f706319f78a410a366e4a305b29, 0xbdd7b6ee01561ec02efdda6a0585863050a2cf43134607c0d0518320c232182022072c859f2422e0fb831b1902382de50172243281606f7d7285b082822400019001014072f75edbb805587b00bbf769a81610a2cf4310c8, 0x900000a81cbdcc3d82dedbb8c02efdda6a058428b3d0c4cf867de2618005a303e0692089b48301428c19061190c1011039642908b83ee0c605ef42702249dcda06f6c2fac13028ae64a80030e04c09800270bd00040501c, 0x397b987b00bbf769a85e2bda1459ee0b65200508df006402aee1610c4321a303e6080881cb21618c141a33e4845c1f706319f2099b88d02e0ec6a29f0c84a9bf0552a61be18d976c212256d238466bdf392a00012025d55, 0x3ed36a9aa2118365c218826c210c000150397b987b05bdb771805dfbb4d40b085167a1899f0cfbc4c3000b4607c0d241136c16ca508df001428c19061190c1011039642908b83ee0c605c951f69b4884b7627abc4a800015, 0x2e0fb831b19022cdde50172556e494a97086a7d53952acc7c00880002e0040501cbdd7b6ee01561ec02efdda6a058428b3d0c4321a303e6080881cb21618c141a33e4845c1f7063c16f28190a30c36e494a970de54ea6d5b, 0xc16ca5e5017be0844088f3885376dc8d40c810ce59b5224044005e82a61bc8db6195a1202180002a072f730f60177eed350bc57b428b3dc16ca400a11be002aee161618c143134607c0d0518320c232182022072c859f242, 0x190c1011039642908b83ee0c605f0254c9c2ef44bc23ab747c6826aa2a4e0218000020280e5eebdb7700ab0f60177eed3502c2c318285167a189a303e06828c19061190c1011039642cf9211707dc18c67de2904cdc94319, 0x6a0585865e260a1459e86267cd186783e06828e410320236e13713012c10c9b097b9d566aa907b9357ae60110000540e5ee61ec16f6ddc60177eed3502c21459e86267c33ef130c002d181f0349040453709601428c19061, 0x14072f75edbb805587b00bbf769a816160808af1305076c56410cf67c188628d167ad159a8bc7fe0a8c818dbef8009c2ed1ca39c3c5be0860000a81cbdcc3d82b0023c483038320000040501cbdd7b6ee01561ec02efdda, 0x9457ac308004428a0288000220040501cbdd7b6ee01561ec02efdda6a058582022bc410c9b048080a34c818bb2d85198331c1610c005b82609b80e5ee12c4daaa840b9d566e4907b995782400002320c995b88969b80b801, 0xc456c28b3d7fec10110e918a0f99c0434dc04419017bc40ef0255a0c3289de896114bb63f2b262ac96fb96aa769f06891266a650150610016e31080cc056047dafd79f5343c2b593cbb2f954e224002c85d62e81e0004a0, 0xc2072f730fbbf7b6ee015601769a816166f864646130021887883eb7112d3701102e02982022bc40ef02096114bb57231564a5a8738ab2036fa7154a31644800001014072f730fbbf7b6ee015601769a816166f86464613, 0xa21848954c94179acc12a20f4547390d11ebcadf0d049ee1e3417f0c2002f581cbdd7b6ee01561ec02efdda6a058582022c32323098621d20f8195e260a0ef02315634c953e1dc1a300e3bb357a20b49eb5451988495000, 0xaf527b03d66264751542c39af1d0fd92a000072f75edbb805587b00bbf769a816160808af13156351fc1b0cf67c44800043b7112d3701106405c0080a0397baf6ddc02ac3d805dfbb4d40b0e0466f86464062c26cf4adbff, 0x67c18b09b451d22f1ffa7c7d232898d3b50210c004ad9db08c98800a92660980009c33923492f00010ea63bd0c36e225a6e0220c80b81cbdcc3eefdda6a17b6ee01560b4547390d5e56fb01d61a9553a642fdbe4bd2b75f4, 0x2ad5649c0430000040e5eebdb7700ab0f60177eed3502c2c10115e260a18494043b2d85198331c1610c0001cbdc0040501561ec14309f82249b84b12a20e10c0883202f7b6ee300bbf769a81616080881d8a30a24bf0b130, 0xc001b0990e50c2cf43133e68c3204683e71e0d03892a000072f75edbb805587b00bbf769a816160980072982c080ecad00ac2ccf8316131c2d1598bff27ae3c30800022072f730fbbf769a85edbb80558003bc089b821972, 0x25581c992c30877c2fbdfcbf40040a81cbdcc3d805dfbb4d42f15ed0c582d9f3466522341f01a422cde6ba9f54e190d9bc00b016000043be00440080a0397baf6ddc02ac3d805dfbb4d40b0b04618c141de042e4558ad375, 0x158cd4651130581bc98b258ecd4c120fe1fc0000080a146072f730fbbf76af685868a0f99c33dc2ccf9ff81106405c95607264b0d3edf70877c01de0402b3886e077116d4c37901328c910ea569af4314f92f00004419017, 0xc263a47f15b6624f4c832471f3887a1940581dc37c76048d4c2c0000397baf6ddc02ac3d805dfbb4d40b0b04044161a280167b8599f6131d20fb0c92a02e044196072649f421df0bef7f2fd6000140ef020a325e288c818b, 0x1e37b6ee5da6a05858202268a3a40515b18a0ef0206f262d4ef304c0951da7106e0481dc0012a0877c00883202e0040501cbdd7b6ee01561ec02efdda6a058582022077812fbdfcc0f7e89927d5861619eb45c2c0f9ffb3e, 0x5869f40081cbdd7b587ddf0c4cf5a2bffc263c40515b0b010ef85da02ac001de049066357f3310ee6510ecd753f431e8c10a1f8851090a6a662d44ce20ee0000e5ee61f77f098620220558005831acc419017254b0d3e801, 0x317606b299443a0aa6bb3554ca72b490100010ef8077ab55300883202e4a961a7d002072f75ed61f77c3133d68affc1f6131e2028ad8c506d7681de049c422d72b53c4240592907afa87863b6a8200b47f0000220c80b92a, 0xa9804419017254b0c0081cbdd7b587ddf0c4cf5a2bff07d84c0ab001fc16480b3127ac9064a1d9aea7c3250c77209c648001fc1dc0883202e4a9618010397baf6b0fbbe1899eb457fe31421df00157700ab00bb4d40b083b, 0xb02dd641b245fb5307a0f312d389c75b91565e064b530ee0013cb759075304538eaf17d2b62191920000080a0397b987ddfc26188added68a4a821df00220c80b83bc089f43bd4c1921bc98b53bcc09e3b07700010ef8077, 0x4fab0d08cd753f430d9bd119504287e214423746fe276a780c13297af75616c1f20020002c12a0877c0088170020280e5eebdb7700ab0f60177eed3502c2c10115e20778103161368a56c748f107c1dd3e132268c5598e02, 0x4020e582022b727caa6c2405005c000bf15d808088000397baf6ddc02ac3d805dfbb4d40b0b04044c32f13050778100080a02e044190432541603bb3e68c32067e164842341c83e67a5c190b3706982df7134147209e5329, 0x36045701cbdd7b6ee01561ec02efdda6a05858202268c0e58cde21903658633e485672cb12614633f02017a95560358d00fd01910deb94605c00001b022b80e5eebdb7700ab0f60177eed3502c2322f134607cd1705b29, 0xbb805587b00bbf769a8161190006f134607cd1705b29402c101130c67c9081cb19b396586cd8115c8740ba3fc000d2dc5b93e57c21202804d5466406ebe48591a1860975a6c5c33878a994827056005c0054aab01a41a000, 0x77a87421d4c9b016eaa84854e61434d5c08600094db977a9e400e0215c072f75edbb805587b00bbf769a8161608089a3039633788640d9618cf92159cb2c4998283e66e7e0890cf12c22eb9c060ea77421800064072f75ed, 0x6080881cb191b2c319f242b39658933ca2e0fb86783202e62c21a97164120144769db7982180080d4eaf3048000072f75edbb805587b00bbf769a8161190006f134607cd1705b2940236582b373f04485dd3ec044a4575b9, 0x814fc417048000072f75edbb805587b00bbf769a8161190006f134607cd1705b2940236582022618cf921039633672cb0a30220ede5832086b0c218000397baf6ddc02ac3d805dfbb4d40b08c8003789a303e68b82d94a01, 0x60ad181f3373f044982022618cf921039633672cb0961021baad058000072f760402ac3d805dfbb4d42f15edbb8584640d96080898633e484d181cb19b396585183b0020441f345c16ca500a2b6a84986792977aa2650deb, 0xbdb770b08c81b2c101130c67c909a3039633672cb0a307610f108010220f9a2e0b6528041922b6a887455b0566e7e0890bb2518002418b0696e0f95f00b13621f1420900000e5ee02ac3d805dfbb4d42f15edbb8584640d9, 0x77b56c240000397baf6ddc02ac3d805dfbb4d40b0b0c67c0051fe216dcc1011346072c66f10c81b290ace59624c28c1f345c16f28b83ee19e047024a1a9b4eaf5db952f02aac0d00b00000e5eec0805587b00bbf769a85e2, 0x146f28b801107610db7621090f3915e08c0472d1fceda740a0218000878840e5eebdb7700ab0f60177eed3502c232000de268c0f9a2e0b6528046cb04044c319f242072c66ce5961460441de040648adaa04847e16144882, 0xbdb7700ab0f60177eed3502c232000de268c0f9a2e0b652805e53040440e4b80437309f70448339747e7684b0860000e5eebdb7700ab0f60177eed3502c232000de268c0f9a2e0b6528046cb04044c319f242072c66ce596, 0x778108f84881ed4c46e21820f3b14048000072f75edbb805587b00bbf769a8161608089a30392e00f9a2e0b794007041cb632c319f242b396588f84319178994a011b228d9be04b30e60b9ced502dba26bf50900000e5ee, 0x909f561a1d45703da988d6dd885f4c1079cd50d7bd105d39e3b5ebbd5029fe98b47e3041a4a939c10c000430397baf6ddc02ac3d805dfbb4d40b08c8003789a303e68b82d94a011b2c101130c67c9081cb19b3965851811, 0x4840e58cd9cb2c0040883bc085649cbfe11a0429f39881a1751fe21ab6d520802e05c0000e5eebdb7700ab0f60177eed3502c232000de268c0f9a2e0b65280582022072c646cb0c67c90ace59624c28d9b8cf0220ef02043, 0xbdb77180161608c33108db6a94f94f23f513320ff3a37084daad04b00019c0981c0037baf6ddc02ac3d805dfbb4d40b0811608e60a4bef53c36c240000397b80ab0f60177eed350bc57b41f345c16ca40d5dc2c2c101130c, 0xbb4d42f15edbb8584640d960ad181f3373f044b0203b08655c0980168b82d94a016080881cb19618cf92159cb2c498518cf0228ac3502e09012de5bef02e0a0c5c0602e0003381cbdd81187ddfbb4d400a83b2ae9baf8001, 0x500000081cbdd7b6ee01561ec02efdda6a0585820226197898283bc08cf9a30c84840e41f0d9632d159bd9cc167e2cb32922428c0d0432ae9baf8017c1180a419d547e3ccac82802e0002e8100500000e5ee02ac3d805df, 0x72f703bbdb7700ab0f60177eed3502c2c109cd3e0c4d141f33804584c74b3d18a0d800811619810050107fe56d5ab982e6526fb96a478dbb10bce6a80c93e3e9055041ccb3505af0e778d1532c95a01574735c6be136, 0x2b66c69f03e6703141b001022c32f1305076c5d8d0d1384d0105239b0388a083e97a2e65d8043000072f703b61f8100a9bc2d42ac170000397b81ddedbb805587b00bbf769a81616084e69f001619811ff1592928f2fb82a, 0x68b84eee015601769a816160808874b972b66c69f03e670cf41b001022c32f130507781196a2919e908d6a03648d01234102d0e65e8b359dea6425800c42db80e5eebdac3eef86268b84eee015601769a816160808874b97, 0x5557f02d8004dd7c00e5eebdac3eef86268b84eee015601769a816160808874b972b66c69f03e670cf462836002045865e260a0ef10843176cb51484b48480efe3408217e8e13d126d2102c000c42db80e5eebdac3eef862, 0xc08161ae11973216c5db17634344e13356804f51cd81809889c640da1ef442c0000397b987ddfbb57b40b86268a0f99c33dc260d800ddc02ac01a8161022c11865e260a0ed96a2919e90901b24681036749687a2cd687a99, 0x618c17020280546c4adb972800b82c60834381dbaa463dee658d0bb09616c140000397b987ddfbb4d400b828c260a8d882ec14502f686268b7700ab002c2c10110e972e56c1d939a7c04c1f33867a3141b001022c32f1305, 0x68a0f99ee13bb8055805da6a0585820226197881de042720a18ab286626445d9574844f5ff02a65ac90a481000c0147a010000072f703bbdb7700ab0f60177eed3502c2c109cd3e02605c3134507cce0116131d2cf41b001, 0xc263a59ede20762ecd202856e36efbbcb7df01013d4caa187cc6df44675d198c443080b8005824dd7c03381cbdcc3eefd3e53c0a22c5f4aa022cff3a326ce12ad0280009baf80faae35309b028000072f730fbbf7b40b862, 0x608c14115e20200b98ac821a2cd41b31a3f1609375f00027571160809019c0883b56e36efbb01796a9ce998d938120005824dd7c00081cbdc75704013bdb7700ab0f60177eed3502c20471106a09019c3134507cce182022, 0xbb805587b00bbf769a8161022c10115e20760b98a848a7ca781e8304a55ceb888b2c00b80001cbdd7b6ee01561ec02efdda6a058582022bc4c5400b0c25b532ad0301020c00001cbdcc3eef8170c57b6ee015601769a8161, 0x7a209e87bab55ca2b01afd0200000e5ee61f77f09991002757116080777b6ee015601769a8161022189a2b040443a5cbbe92326c43381318a0d986305a7c0a18d043385011a0239050000085824dd7c033817038006f75ed, 0x2c2c10110e972e0401f3380020441de08c44b0df4d0c73209e524c80980a00001cbdd7b6ee01561ec02efdda6a05858202202e189a2e131d20040883b026040ead820cf8231126ebe00b8c8b97280fa48c82856e36df7c04, 0x6a0585820221d2e5cad9b10200f99c33d18a0d800b0cbc4c151cafd6807098d0bb65a8a467a03649430b40274aecd6645f7098a294ca8da724d8170000397baf6b0fbbe05c3133d02ac02ed350bc584cadbaa322501a2ddc, 0x2c381146af05136e5c3d5b5cc0c00001002e3140e5ee61f77f098620037b6ee015601769a816161981ec0b759070691e239114129a05395300b800028c0560417028000072f730fbbe05f099912817b431345bb8055805da, 0x47204417622c108ac1401002e317098620778126404c06094a9c83d0aed005623c0860000801718a072f730fbbe18800dedbb8055805da6a05840883bc095329ca8d0aea605603d0013200e5eebdb7700ab0f60177eed350, 0x878db4a14dc0600000e001bdd7b6ee01561ec02efdda6a05840883b116228ff2d84a4e12ad04800000417622020072f730fbbf7b40b86268a0faed2fd08609c45d200860017e81cbdd7b6ee01561ec02efdda6a058586001, 0xada28953d2c18365c22b63086000140100397baf6b0fbbe05c3133dc26006ee015601769a8161022c301de0405d823111354fab0d0ea2b08752adc5b9be0122b94c8aa09490b5f44660c08558d47e289aa8ac31a60f0fb31, 0x99013000dedbb8055805da6a058408e02c458211583b26b80309862c0894821df051a4344ba6e080200c6b7a662028c584300000701608c000400b8c50397b987ddf0c57b6ee015601769a81610235570fd50b716e50b129, 0xbdb7700ab0f60177eed3502c204418602c45821158280764d70060302005c3134507ccf462e1306cc17024c8098b9821d72a994e5dedf021a29494a6e0a22004eb7a6a8d78053ffc42720c5be066210c0001cbdcc3eef817, 0xabc205b53a818637c228649540c0000100397b987ddfbda05c3134507ccf400ddc02ac02ed3502c20441d82806180b046225868742182711622a3b5204dd79af5dea9da165503ffa190354fe21952ff46082800007000dee, 0xc43035cbbff5400c00001000380b116085878030181cbdd7b587ddf02e1899edda6a1772f854caa0ead3ca3ebe88ccc2ce3af17e6ae2c254eaea4b84300007000deebdb7700ab0f60177eed3502c20458203bc08229375f0, 0xb03563046220fcb8115b87322e5ca050c0860000e5ee3e4c3eef86bbdb7700ab00bb4d40b0b0404405c31345c263a41201007ccf4628010220ef02603c041a41a608c448741d476a4179af5dea13b3b4180434dd4544036a, 0xc4432418000020072f730fbbf7b40b86268a0faee015601769a816160808b098e90020a01206b3e40c021afda9b481dee221920a00001cbdc0a0f95edbb805587b00bbf769a81616080880b86268b84c7482402000408e04, 0x600d40b0b0404584c748010220ef020243e40c17ed81ab18231107e4fb1daf34ed0b2a71af36a7338852040d72e0c00001cbdc7c987ddf0d77b6ee015601769a81616080880b86268b84c748240514f80803e003536903bd, 0x54f4b28d0454e0df4240000020a29f03005d8200801718a072f730fbbe18af6ddc02ac02ed3502c20457ed4ab717c02454caaf320512a60994b060d9708ad8c218000514f80801cbdcc3eefddabda05c3134507cce2ee015, 0x514f81802ec4410c2404b04e22e900280014faa554e5e97caaad7a77b7c2fa56e0960002181c0037baf6ddc02ac3d805dfbb4d40b08110514f81802ec458211583a43a0400b86268a0f862db8b737c2add4d0909904104c, 0x2c20441de046a703f10bff82010c000100397baf6ddc02ac3d805dfbb4d40b0b0404405c31345c263a400811076645cb940821431e88300016e2f85b940588879e02b02bf417000020072f730fbbf7b40b86268a0f800dda, 0x38006f75edbb805587b00bbf769a816102205c3133d68a0badc5f0b723ce41e084560413ed5ba9a0a01f0c5077810183542cc10c4a2e67a358a3b2a688d46824000050072f75ed61f77c0b86268acf400ddc02ac02ed350, 0xc42e64183ce6a90b02180a05a62ead33131a120000010397baf6b0fbbe05c3133d68a0badc5f0b720a0080c5c277700ab00bb4d40b08116180ef022395faca079c83c109f561a1d0748ac240c3c42d4cb237c86011424000, 0x4fa0a01f33860808b098e9bc40ef020306a810e07bd17878423b1a4bd701c2c000002072f75ed61f77c0b86267ad14175b8be16e414010bb40f99c613bb8055803502c20441de0409180b00129c102753eac3456d9daf36e, 0xbdd7b587ddf02e189a2b3d18b84c00ddc02ac02ed3502c20441de04b700b824581c109f561a1d0748ac2c0c3c42d4cc89646f90c02282e00007000deebdb7700ab0f60177eed3502c20440b86267ad1417048b0382115810, 0x6a810de184800007000deebdb7700ab0f60177eed3502c2046c0e080740413eb0c05c0d1a555805005c3134507cce182022c263a59ede207781061e216a6d9cc895b72e501d53e97329225a4a50a989dd98480000a00801c, 0x2c2c10110170c4d17098e967a00408b0c077810c8b9728045c1850cc42e6211b6712ad69c010316c2e2c70580000b80801cbdd7b6ee01561ec02efdda6a05858202202e189a2e131d20040883bc09606ac6084fa8ac24030, 0x5af0eaf05d000072f730fbbf76af686268a0f99c5dc02ac01a816160808b098e967a3141b001022c32f13050778131138d3ff81f0132847880c99b406aa708adb1a4522ec2d8000500400e5eebdb7700ab0f60177eed350, 0x237881dcc8aa2ef42d85d13b481e8b9884610cc895b72e50018206a1ebb46fd7349e94afd06e0000a00801cbdd7b6ee01561ec02efdda6a05858202202e189a2e131d2cf400811077811b3e216d40c1aa8324fb03dffc10, 0x7fa1446087792eac5052391ad204370001543065d87700007000deebdb7700ab0f60177eed3502c20441de046a7035cc07500153af954a0500400e5ee61f77eed5ed02e189a283e6717700ab006a058582022c263a59e801, 0x81e5cd3e83279c81461e2185a3b1cc85800152aa70580dc0a00801cbdcc3eefddabda05c3134507cce2ee015600d40b0b0404584c74801022c301de040ea2adb7621820f47143ce6a80c816bc34fb1daaf166bd77a8f0df0, 0x68b84c74b3d18a00408b0c077812a50584058895a1ff0b781f013756ceef6f82fd479886adb406d41484a2984514ec2c000a9d528140100397b987ddfbb57b40b86268a0f99c33d0037700ab006a05840883bc08160373ff, 0xbdcc3eefddabda05c3134507cce309801bb8055803502c20441de042cc10da9c0f5d8f471436e01548276bce6a862c4e9b805acc42ec764f0642f85eb0a328821800050072f75edbb805587b00bbf769a81616080880b862, 0x13a65a295064000086211868141401cbdcc3eefddabda05c3134507cce19e83bc08d4c760752e6e65ffc2d0600000801c0037baf6ddc02ac3d805dfbb4d40b08110760c0219734faf38190100000c02402e0b00a00801c, 0x68a0f99c5dc02ac01a816160808b098e967a3141b001022c32f13050778102401040a30f10b672d4274181b132256dcb940755035e8d0f1bf80effa3946ed00e131a176cb467b242d09599a832732fa5ae608bcd20c1e810, 0x95255c0b800038006f75edbb805587b00bbf769a8161022c101130c60a0ef0201706c18b098c567ad147482805c04101622c0f80ac0a3c472bf42dab46817c1b39c24dcdb98d10007a040000280397b987ddfbb57b40b862, 0xc2238200a754ea36fbe13c10875865e2156db80bb40484cb4ad8e105503d98ca9b305e2cbc9502e001b70ab0397b987ddfbb4d400a83bc097b6ee0102e4100c10a754e005801610222b02f8c50c4dd71160843a5113f14d, 0x32f45ccb408205106188f9693c9d985402e000008150397b81de0461f7b6ee0102e4dd71160860177eed3502c2046cc3987de0a00001cbdd7b587ddf0c4cf45d810c080ec00ddc02ac02ed3502c2044561822e4025bae22, 0xafb6e49c54aae61ac0c8000397baf6b0fbbf7700ab00bb4d40b0e191901899e8105946098283bc085c8008111584754905f230c685d8096eb8883088e618d2982022c263a46283e6718201d5e202e0a1a995b72e8a606be9, 0xbb805587b00bbf769a816160808b0c8c80c584c74b3d18a0f99c001077810081726eb88b0401160ab29491821581842f91d23005c0c94d2836082519172e5007bbe973205c000103040540e5ee07781187dedbb85caefd5b, 0x1eed9db70190000540e5ee07781187dedbb8040b904002e0d2f78b70d0c02efdda6a1800ab16160808b0c8c80c584c74b3d18a0f99c0016eb82008de23e56084504aae4289af355732644adb97280ea87b819000072f75ed, 0x32d54850a231f532ad5690158584b2e454cc56bdcdc1a002800017a7c072f703bbdb7700ab0f60177eed3502c2c100c9390d008b0c8c80c584c74b3d07cce000e040205c9bae22c10046f11912b6e5ca03aa7d263dcc8a2, 0xc2605f0015614c56dd5191280c10110e972f4fb112811863de080131b6f45f78190000540e5ee61ec00085dfbb4d400be002ad7b6ee161c323203133d0020ef021726eb88808e0807487582022bc40d020068b737bef80b7, 0xc320f8643380c584d9e8e902f4fb01e002ac0285306c32256dcb9406bcea9cc81994aab86f8f7820db9e8c0d0140000e5eebdb7700ab0f60177eed3502c38646403e6700040883bc08040b9375c100283635e7321899ede2, 0x6a1788b0b0c608088008110205c80534566e18b059283f070d9f346190ca5999124840e40d0bb658c85a00632ac360c10ac51a1c4008000020540e5ee07781187dedbb8040b9375c44c02efdda6a058408e08074c10115e2, 0x6983a017000038c0c15000038c2c14000bc17b98781c0000400d01a0000640a963034001a834e0320000801702e0000addd02e002ee554bdcc3c0a800bb202808000002c080500002a072f760461f7b41dddf600c16ee5da, 0xec1e848000c3ef683dbbf771a2ddabc018982346bc60e6ca04307a00000b230860000083d07a00187dedbbf771a2dda04418991b460720f4005eebc177c1d80002a5701b000bb20c819000002c18190000320b818000, 0x11ace447000aa97b98788d0001c41e0750017b987871000160190620c670c370000c2cd8318000c2d103100069c1840003e0b01742c0000b6d182e800bb577c2d800076144310580001201f03e0001441d83e07c002ef851, 0x64042584a68462da7791a85c4cb03d81268361978b80002ae11be716c002f30131ee2c8001b9369808560000b01b83a896bec06815017064c69931c41a2ccc530000c2cf0528000e37d4518000e21804b80011ad1c4b000, 0xa05b70580dc1d44b08e15825c5281a0540c304607c05604f8a003dd3c98e3d10850345f8000b01b83a89611c2b04b8a50340a8180b8c1181f015813e2800f74ef638f44214109e430c5d8000b00d85906e0ea25851897, 0x5047c58e0c87ce3413e0d89d2364002816dc160375f60640408d1cf89ac68b990f796340003d15473cc640001985c0628000b01b83a89611c2b05189706c0c8080bb5022fe534b3bfa34e7911a85c4cb03d81268361978bb, 0xa7cfc97e10e2004049e844000005939010017522890000094d335f71fc001301e8212fc07d0005023a1414f31e8002e8a651d000140b6ebcc1600d0281778183707512c28df70c5522ca0470ac0540c01b00cc0f80ac0b75, 0x8642fc000580dc1d44b08e1580c8085e66dca045f8d923c1108d0d37cf0d1e8ab29e43d0962d71fd3ce3d1bf0880006c91e502dbaf30580dc1d44b08e15825c0844dc505ce790441e84b006ad74c07a0848fa1fd3cd421bf, 0xc056057e8fa000068150360640413be0823c2fe738d92e652083cc82153bc6d0c37ce469e70fa01a4303c3cf1b20000c8da1b40001901089b0d08d0d32140000a94b20e0030411e17e9dc19010894e988d3e71b200211b98, 0x204622511a2a70c85b1190000d81901098652083cc8a98ef6f811309753a4f5f2230002e25c52260002c01a0540c0140bbc0c1b83a896146fb862a9111c2b1940441b380b039f163825c52a000853bde8cf282030c89000, 0x9de360893d18473ca6247e1871e6081c817695496d4d77a2e0000152b0448000153743880034d1c4364000191c82ec000580dc1d44b0a311c068140361582ef033ee650314220d9c0f606418fa2244653e0d89d211000032, 0x2aaec9800003217897800502dbaf30580dc1d44b0a323b7d80d02a06c0c8085b54f93a6790d8224f45f7c7817673c96b1a51a36495000b576b08e8000881603707512c28efb01a0540a01b0320202e3033ee6503153e4e9, 0x1a24d42f5f5b3f6585431c61781aeeb15bbe1819e15c19410a534b31b2391409ba1ee4d800554bb9785a85edbc177d8185c1db83d813066644a09a800088160375f60340a019010170a049512f260827031c896634c5c000, 0x8031160726c0005c0440b01bafb0360653a4954ef7a33ca3f0c38f3040e78ae634dd46c92a0001603707512c28c4b810bccdb94092a9e4cbde8dfd27afbc9b12a0000f6f7554bb9785a85e00156b58182e08783880b47, 0xa7c5057e423bee094a235a6fe1d84c06caf22d49c00d0000645a8b50001c44c098000d71a991a288000469412820016d50e282001408580dc1d44b2845d33cefba6627c0005fce72540002c06e0ea2584b8a51704a89b0b8, 0x2a544a88005021603707512d08dbf898a7c425410c82a0000962d75f84240007109a260000615361d8000a60b01b83a8960340a81b0320202ec6cb751c4650570b82a730c9536e50242b144e89e43d09600d5ae424be13e, 0x502428b9950146068144a6c0cca29314e020545f70c552254c225f60540c0194893905044c37f8d33253415251055cac31c20234088a8d25357adc8d00000680b81066655f078636644f4ac0000e24d4ab800038e58a9000, 0x540c29f3882223458e1572ca000a983202112a1911a16c4f80005806c0343707512c25c3b4e9170a0485526c50340af1639063d0962d72124fa9f0d0000054b8963000064d115e0002e02c03601a1b83a89612e1da74831, 0x202e27487694c54c18e067dcca062a911a02fc9513e2e65208390a99030c6d3e7234720b29192cc427018535cce04b64694d131068000038e68b60000e214c298002e61e0863cf2cc002418fa232464000580dc1d44b01a, 0x204049eb2f0340a81b3989ce52083cc8a98369dedf071044e4f54ebe45c0000580641b83a9012b071422096bccdb940a82190e204c2882325940001c75a464000711402800000d0b01b83a89614625efb01a0540a01b032, 0x6ea068be152b0419cc099c304000388893020007d483c0e2b4bdd4c77b7c089c9ea9d7c8be00002a0655c97b000064568ad0001603707512c25c1b4e72ed08c12b7f2f4000309742ec002ea5242e80002c06e0ea25851897, 0x2325f273ac34ac640c8800bb2f10c800002a63cc78006343985cb1c31e00301058c0e2807d483b021b83a9702f4608c237fb0419d37458be17d2a60f32f76e40354e30c62c000157a6618000ab846e20c2000c0581c500fa, 0x322610cbe2133022012a6e9cf7c0b1dfa80666806800ba8f40cd0000b00c8ac1c50dc1d44b09714a8300d02a06c640eea5623339c6d198000b69e69970001601915838b80b038a00dc1d44b09714a8307d48311c0d8c09de, 0x308000190107d24686836e81af2dcc1840013be253981a00000684414c1603707512c25c528a3bec0681503002e0d8190101a0328ca10101981f015816eb20c7d13d14043c63b2f652d24b29703164ccc647123473d3b18f, 0x7d2769f9ca5156db87b88c3445c641d29c444c89dc432962e400001636644000a60b01b83a89612e2940b80d3082bb03b7547431d9480d0002e0220580dc1d44b09714b7d80b8360644da7498415d81dba8d9474c69949c4]
private def sub_c_0_6 : List Nat := [0x820f3b14171000054730e6000034220580dc1d44b0a312e041978b927a52c0019107b7baf05dfaa9772f0b500156b58182e087839a38606897d99e30b0bc060e40d32b981aeedfb164c54808d126b7d6cfd96150c705c85c, 0x204d91e23a7d2cb88d1713222e4c61982e2000cc62181af2dcc198001041e762833000038c223220002c0100641100686e0ea2584b8a526cfa48d017c0581d1e375474cb8500fa907604060a32025949e97065e631e5e21, 0xea2584b836797661cc1730f0461b2bce40a30dc0c4e52aa0affce720c194d1118000184fc9a2001642e901202400066043342000b8e020b181c500fa018594c598b000dd6c0e02c0e034220580dc1d44b09714a0680b832, 0x31ecb85c8000b00c80806e0ea2380900d3305c7016071400302209612e0681503006c344abb3263846055b6ec423ede76282e6aca08b7f2f4d9933065bf26bcc0118000235499af0005c701058c0e2807d4830180342206e, 0x362002ecbc1360000370580ea2584b8a541908d2b02532062c000580dc1d44b09714b7d80d02a0600a00b8bd1a2cb8ab98f230000068440b01b83a89612e296fb01a0540c014017064040c599117a344d08b966655c8c1c4, 0xb181c500fa9076040600d0881b83a8961464744b8a50340a81b0320216d4c60d82671c50e83a39e4608096527a830b82763170368662136236a0854dc50ef4cd5fa1720005305806d8847ec104dcf46f850c2c66c26d064, 0xdc1d44b0a323a52eda84401a040190b9234fa53e1da2e380b038a00340a81b6217ecac9ad93373139ca41071b5320998001578082c6071402983707512c25c0d02a06c5e9bf9821b42303286700c6883f9330002e4b8e02, 0x2ca0002c06e0ea2584c53e502dbaf30b901a2e125025bee424af8c8266000a580d0881601901017246899de66dcfcc5c8000b01b83a896146474a5db508803408032172469f4a7c2e380b038a0266fcecc0132f44cc00058, 0x2e0a05b75e61720342c06e0ea259cc173495034850310b5800b88000e21682d0000b0040195e601a111b73f3234a04a586e0ea2580d02a02e0d9b2898266f2dcc173710504850d120f608b2b334dca6af854c2e00000c9cc, 0xb43769f600c065e84f8d88095ed701330001603707512c28c8e94bb6a0caf300d088db9f99cf1cc0408d2811722980d02a0600d8b81717962e09924a0b4f469f600c065ea084e813e3606ec04af6b80b800011b44cbd000, 0x39e3985c8a60340a8180361704c92505a7a34fb006032f50404f8d8187012742e01bb5ecb80000b01b83a896146474a5db501a1105309714a0681503006c0c8085e66dca05f991a39e398b8136308662069337a2d96084e8, 0xea2584b8a506c661e59367305ce73bce40a30dc08659d0688159710001603707512c28c8e94bb6a0c8068447e673c730102344cc0d02a0600d8b8198796ad1cc4049ce520b80000b01b83a896146474a5db5064034223f3, 0x6f811e740740e607cb88dd00443401000032378b88000e211c238002662e4068440b01b83a89612e0d8190107e6468b83652e24c9253d1730096085f72ec9d86198d9d0578b1970000034221706ca160080327e64689986e, 0x2665c009ce77a21b83a89612e5daf58b901a110535f60642e09905a7d30430018539e30c4f9a290e3740f8000b01b81b1332e004e7387512c25cbb0257a37aacc5ebbce2e40684414c068153596ce4c90ec7d8209c1588c3, 0x27cfa4cc11a27c0002c06e0ea2584b8a506c0409b031c001680f8768644aaf813e20f5309f0000325549f0000e2da40f800266034220580dc1d44b09714a0c808170b300080fbcb234fa49b03127d8002d0020000082c036, 0x6a89783a170170002ecbbf2e00002c06e0ea2584b8362c77e9279a28fc14db315500000b10933172034220a60b01b83a896bec0d81913e1704c82d3e9821800e7bd113f39c0988c9084f8000021564cca580d08816019010, 0x12424800032020fa4cc11a316001b335b5646100013e005884998b901a110530580dc1d44b09714b7d80d02a02e0d8190101704c9f4a1d0750408d1cf7a38a2738131b423137484be0e38aaa9a5fcccd94dfc1a290c15901, 0x3082e43705830a0ac84c101d03ee088b900011006802c424f85c1841564cca58580dc1d44b09714a0681501706c042fe5f71241fc159af820669141361a37c1bfb33bf4e60d8ce72ca66800061a526c4002da82666800071, 0xce7f80360333400800071106668000023342e6fc9b21f611006e2127c2e0c205806c1b83a89612e93c299a24517c055933296294081364cd045e8ce70ca555bfafe2ca2e4002d7212ba69f1b20006682200d0058849f0b8, 0xbf60a8140021522c8530106ca2adb737f1ee41c6d08c7569baf80440001603707512c28c8e897268cbedaa7c01a000530580dc1d44b09714a068150360201100694b26600855e2127c2e0c218b26c2e4bb0da118e38b2b7f, 0x282e60a814b0017dec126ebe04f9c72fe2f75309f000b049baf85f70ce2e05c9332f6bf4036033344f8000157784cc000152762e4000151702e0005e16a15c57f19cae4ae45c0000dc162fb8310ea2584b8a526c0d80b81a, 0x40b1c1ad9512a000037058bee0c43a89612e2949b03602e06afd82a050008548b214c0402214b309885028c3703294b99512e237486d5a5fd564773fa7a57a0220000dc162fb8310ea2584b8a526c05c0d5fb06c4f8bb098, 0x36652cdb8ab846d64dc46f20e6dc005d93706e0000016e86e00005802e06afd836064041bf99098641cdb8002a0670d9a05366002ecbc8366002ec99c33800000b773380001b0102a0e07142b22a31c0a800006c042fecb2, 0x6252ce10672a09b85c5f0387568712fe2960000ce01386002c104a1ee708000ab6dd2c0df8000c26e8dd000ba9228dd0000b0040190170357ec3707512c25c529360540a0010a9bee034470441590b88d03106c2c90626b, 0x26c0c40684415929a1711a36e404689573746fca59c75fc724710440000540cacc3920000835937041ce38000b00d80803202e06afd86e0ea2584b8a526c0a8140021537dc0688e0882b21711a1646dc808d12ae6e999ca6, 0x2f7ec010a906cdb8a58f7296001b70abbeebf82c01a0540a00bdfb0042a45306e0ea258470360640406d08cae69b8e4df09d2eac561078e30b08d14b0017dc2c03602e06afd82a050008548b20dc1d44b09714a23819010, 0xbdb7bafadb06056b585ddf0c0cf1a895c1e2d066aa3b398002fb85802e06afd86e0ea2584b8362eca044c53e282424642823960002c03602e06afd82a050008548b20dc1d44b08e6cad6456608731014db8000b006815028, 0xb576b59913d646a44e75e87f6738005abb58739ea5b5b2efed489ce001156edb3227a63593bd28a6328e7000aa7785a85dabbe9b83e54ebe57b6f75b06056b5818ab205546bbbbd5ec1debc0a422adcce6800c01785a85da, 0xb86a4593b1c17a732fd9c42e8c6ac126ebe07350fdb95729d2a887c1ed7c90b575ae82908ab7309a001375f00277b6f75f5b60c09835e16a176aef860b5acc8945abb5817adaa91638d101e13d64f54ce68f699c738e6800, 0x2e8000225f70b01b83a896906bf8a59b739760833a6e1717c0268b92664540001509a134005e16a176af6deebeb6c1815ad606c2d835df0c0d101e5f6b636aed64832b8b317ee094f54fb0005e666cc84484d5fd6d49e928, 0x15930c8a80022a7342c03602e06afd82a050008548b214c0c8081c7156db86d08c71c9b9badf01dd530ba1070e8e9a1639b2347380005802e06afd80214c72ec10674dd7c07754c2e85ec3e27439a002ec9742e800000b72, 0xad22dead54c0f6b90e9d7b2ec72c482f26dcd86f43d23a85cc8a800038e48ea0000e22404800002b7c4e98000e21ec3d8002277bce70000b00d80b81abf60a8140021522c83707512c25c47032020454e69ce2ecdb9b2b59, 0x600405009fc054fb0197a23c4483603408073af80ee16f56aa65695c874c3dd7b2ec72d7036e6c3010e91d6000112fb85806c05c0d5fb0540a0010a91642983707512c25c8a8a013f80cbd06c0d00d0201c9b7273af80ee, 0x64041b291e242dd4dc1d32f6e38f08003ac1102c03602e06afd82a050008548b20dc1d44b09711c0c8081766dca05b28ac9e4f47145fd8df0b48d1de000454225f70b00d80b81abf60a8140021522c85306e0ea2584b88e, 0x39b6088926e3bd7c02200002a778ef0005fc634a5b323bc00033d822775c5de27a296000eb1150881601b0170357ec150280042a4590a6064040ef1e1156db86d08c2969b9c75f01dcdd6a617423c41c3a42c73646822000, 0x6c0408397b00ce38c11333282b85dca6304000e5d824dd7c033844bee160370750340a81b00d22b530bdb8e2667f85d97a39a002c126ebe01603707512c25c0d0102247788a800bee1603707512c25c0d01022a758221cb, 0x3ac0002c0170357ec3707512c0a81b3753282ba530bb1c47340005802e06afd86e0ea25815036906bf8ca0ae94c2ec711cb000112fb8580340a814017bf6008549cbb0419d375f039a60aa60b95fc6080005802e06afd82a, 0x2e06afd82a050008548b214c1b83a89611c0c8e59cd1b27587d1e115831d999c52325ec5697ca9812ef81133ec0002c01a0540a00bdfb0042a43707512c25c5283694d3a49b1e10001600d02a05005efd8021520d8ca248, 0x12e0d8190103ec5d9409196ea650574b3bfb1a67900d986dfc8c8000b00d80b81abf61b83a89612e7d8bb281304110150280042a4590a611c0c86c9d63c20307d0ac18ea0a44b331906eca0919510464001820897dc2c036, 0x224a0661c2e96646a3497d8df0ec12de86c24640007113c278000580dc1d40d02a06c2801897a1761b034119000160370750340a81b5f7088464500312f42ec36068088000c1044bee1600d02a05005efd8021521b83a896, 0x1642983707512c0c808607bf8650571d61763647128d1ef7e94091296730e17469234dfe378253040002205806c05c0d5fb0540a0010a91642983707512c0c808119c0f800ca0ae3ac2780f9bf176364538ee1c40243e0f7, 0x40e99a5a5f98d37ea6695e3f20001b16d578578b19f6000110c11b20b00681502802f7ec010a914c1b83a89606c650571d6176364710f7502a0a598c8bfb0147a1d60004b0d91b20004642205806c05c0d5fb0540a0010a9, 0x12e294eb37502e2986c9e118eca51d48323206815028bf60085483601a7e7145fd94ae065a2289377c2669633f200022182364a09408580dc1d44b09714a759ba81714c364f08c76528ea4181a0540a2fd8021520da744f3, 0x2f812c8c8000b005c0d5fb06c0a81400215275a418a66ea364c106e0ea2584b8a53c231d94a3a3ec7e47b832666714470ac1f4464225faab458d27cd03452c829a8e3f44640001c75c7e8000443046c9412810b01b83a896, 0x3ac0008c8440b00d80b81abf60a8140021522c853088118d94c10000b01b83a8960b40c70017c0001600d02a05005efd8021522983707512c25c52836304759bac831f4364f08c76528e8fb1f91ee465dedf0a9a44cbd8ad, 0x20a4683299b3f2001ac363bd07e8000580dc1d44b08e3c22b08c81a0540a00bdfb0042a41b4d0bfa816741af30814cfc8000b01b83a89611c784561190880681502802f7ec010a912e0d8fb17c3049baf85fa2c6554d10c3, 0x8cacff07b026143b45d30360eb2eed9c0684179210ba0004642205806c05c0d5fb0540a0010a91641b9b2bef04a7f0001d69061603707512c238f08ac2320681502802f7ec010a914c0c80817c264609370ee3f27e83a37b, 0xbea182d833c65ec0983128b5aaeca2c906160619d1bb174001a8351bb97b6f75dabbed1030347c1c3318cc6567f83d9b0bab5ac2d8185c41e3b40b3066467e13133a0b8001a8351bb97b6f75dabbed1030347c1c33190b19, 0x9902e8a40ba0001603707512c238f08ac2320d80b81abf60a8140021522cafb032020758fc97a0d51c42d11a39e608fe36e1b50b1cc1079093205d1483ac0000c8ba1740002f351bb97b6f75e1bb577ef62fe0b97d81e347, 0x357ec1b02a050008548ba1eedb83707512c238f08ac2f47f02d1d60001603707512c238f08ac2321101b0170357ec150280042a45909714b7d8190103ac4d8bd06a8e21688d1cf3047f13736ec4236af842c2aae6083c84, 0x3ad7f6592059d0d98329d60002e88c8580340a814017bf600854836021296181632e6449e91d60004642205806c05c0d5fb0540a0010a91641b83a89612e294471e11582e87bb6e3ac4d8be4cd6cb08cc09411740002c017, 0x2aa0005d1190881601b0170357ec150280042a45906e0ea259b2825302220a0a6ebe0758619553c2724711d6000057029e10004642c03602e06afd82a050008548b214c111b28884dc3b9fd5e833365ef806e04a1d4c0941, 0x3ac0002c06e0ea2584b8a526c2e88c83602e06afd82a050008548b214c5541897c0d81b7039bf0804c8773fab2e666f44313040005d1190881600d02a05005efd8021521b83a89606c759b76211ee609375f02aa784e48e2, 0xea2584b8a526c238c10ac37e4642239804ad64fc8000b005c0d5fb0540a0010a90dc1d44b09714a4d8471821586fc5d1190880d8590a60640401886c0db81efe0402657c07742ebf4468e48e214f1be6187c04af49b0de8, 0x1adecfc91a8de540b1853344540000580dc1d44b08e3042b04b8a526c2e82203602e06afd82a050008548b2064041ba93285c468fcc6f1c442ce49c35db5945b9ce3f80000a90b216000eb05802e06afd82a0500085486e, 0x881600d02a05005efd8021521b83a89612e294471363042b0df9d62a09b8442ed370784e49fc51a540001d60b01b83a89612e2949b0ba2321101b0170357ec150280042a4590a6064042f80ee3f8786fd55a2e97f127874, 0x9e4322fec059688d8db800174464220580340a814017bf6008548a606c9b8442ed3041b4f09b86dc2307b9820001602226e1105405d1190340a814017bf60085486e0ea258473750801b0aa8acc10478df9b73040005d119, 0xa985400d02a05005efd80215225c52836064041b71bf1ef3bf0423a1b441c12a56c043e994952342404e2123230758000443057c02c0ba3c37eafe1b2bf21b83a89611c1b4aa8ac2a00681502802f7ec010a912e29540a82, 0x174786fd5fc23205c0d5fb0042987706d2e81d03707512c238aa8aca985401502815225c1b03202058ce390734447a3f281c053bcf8c233f2de48d1d6000186471f9000110c15f00b02e8f0dfabf81b83a89611c1b4aa8ac, 0xea25847032020fbe37a4a1598208d42e304000aa982be02e8220580dc1d44b0e2216724e1aedaca2dce70ba0005405d0440b00681502802f7ec010a90dc1d44b08e06c1b4aa8ac36e3de779d604a554001d608860af8058, 0xb01b83a89614647408130b6a1100005802e06afd86e0ea2581502806c008548b2088464a81556ea2e87bb6e502609e8b9804b3c95785ac006c9410c80040002c0170357ec1b02a050008548ba1eedb8aab752a04645906e, 0x390043108fd1fefd93753e194108165f02230cafe112bf45540005802e06afd836bcf79a521500002e82c0320dd7d801044aba7200b81abf61d44b09706c5d8dd5e623200001044aba160375f60340c8fc1576747145d000, 0x6a376aefddcbdb7baf08606880f19cdf66063b5835ec36f2419d13538c0f0005e12b87e0e7c9036e0008898e796608002770b01b83a89611c0082255dbec0c80b89714a0681502814c039949c4674718ac101b317aef35e7, 0x2ab81f01111140639aa9550001603707512c23801044abb7d81901712e2940d02a05029807329388ce8e31582026b597332b317ace401b0209dcaa8ec3022229f26e3057c2fe135bf41fc8939e7962bcaa8000320f09a800, 0x50298180ba14781948b1c01cca4e233a38c560808a92aa464e401b1fe605ae1d60004645d00208806eae8a60b01b83a89612e2945188ebec0681503005005c19150153819942913b2c7007329388ce8e31ad2b0cc997101, 0x79c5cd000000b01b83a89611c0082255dbec0c80b89714a0681502814c0c05d0a3c0ca458e00e6527119d1c62b0404d6b2e664ca0ec8a903781f01111140639aa9fc0001603707512c23801044abb7d81901712e2940d02a, 0x424d7055b6ec430c8b3178258b5eabadd426001468a60b02203f94dafabcc82210424002eca1042000000b714200000c98a314000010440361600b81abf61b83a8966aa16900207000801e597379d13461a00000dbb10c4a, 0x32a3f1e78fc00075a9f0580dc1d44b08e004112aedf606405c4b8a50340a8140a60602e851e06522c7007329388ce8e31582022a5941d940e4501b111bf63283b0d951b7f0211fc6645548c9c80360400f89e14e6283e0f6, 0x674718ac10135acb9993283b22a4aa91939006efd83602081c650422224503b5fc1b2a35098fc6b80944407f70a5cd5917f30110dcf5ffac51a4f639f0f4ef8551993f6fac3d0000e21e83d000156dbb10c322cc5cc962d7, 0x600a00b8360202a703328522c7007329388ce8e31ad664cb8eb53e0f448cc618e9137f0895fabe01000f8d96bc1e8001d6a7c7f02c06e0ea25847002089576fb03202e25c5281a0540a05303017428f03291638039949c4, 0xb00d80b81abf708e525e60041b83a89612e294475f60540a0190251303f05e9aa2026e8b31c832a002a4d484985980008d1f83f0002da99e3f0001552322e82c0320dd7d801044aba7200d8a60ea2584b8a51462380d02a, 0x3ac27e66a074260014085802e06afd83694a0083707512c28efb0100d816834040068726f81cea995685b95150f0b5a4b303b281c0059246a758000580dc1d44b08e158008535f606c0c865194202dd4b30d9391224d5000, 0x1799b73ef40e0002c06e0ea258470ac02e06afd89714a0da11ca4bccdb9409953540e9b2a130b44b16bd3ec00a104fcb440e8da669950001601b0170357ee11ca450465540b6ebcc1b83a89611c2b01d36596816b01600, 0xb6a7e0e201b374ca40731c52269c7e1816f25ce16a1389b7f51611fa13225cd86d34e002ea44f4260000105802e06afd86e0ea258081951946a880de72384b8ca80032a1603707512c238560170357ec1b20794979c35195, 0x42684c0021361f7b6efddcbb4585a8213000c6ef7302aa84a19cb47beb6ad91b1cb3ea44090a8b2c84c0005806c05c0d5fb948a04ca9500042983707512c28c8e89714a23afb02a0600a0190102cc5609e92e39071597b3a, 0xc4ee6e059ec21c00046a4142a000ca9500041600b81abf61b83a89612e296fb02a0500d8194a450269cd0901aba06c5e8d13903f199957664260e21ba23084cbc8426f329a59baf3b22ec365fd25f4283418a45485000001, 0x85cca0ec9ec000a342c06e0ea2584b81a05440468b323420c80bb333884610980214c1a020571a9444576a4414e7b07b1ec0000060c9ec00030e3f0580340a8140bd0dc1d44b08e0600d8363b20a693f01dff42a1fc872f9, 0xb005c0d5fb0dd7d9bad0415ca0659a1700085234c23156654a80020b005c0d5fb14c1b83a89612e29451df60540a01b03202068480d5d036344e43332aecc8e21ba2303990984294d2cc5d8d9502a368310e25a7b089220, 0x11ab350b8000030990a000198c64660008d21600b81abf60da53523c10a04062829372d0f600032a5400105802e06afd8a60dc1d44b09714b7d81b03242908e349ec2cc560e41c56747e0e21ba6528890b8d9161298e2800, 0xbf61b83a89612e294475f606c0c80860801981f015816eb20e4d99e3dc2811e23a198ca59755d036710919c86746e8e3158664851769784dcd66f85faab57e5278845f8be9d9a170a6240aeca5afc35cae80002a35c6b800, 0x7f58208f1b4930f4a1911b42e000010a60b01b83a89612e294475f60340a81802802e0d819607c05606419f13dc2806631caba06c073b265214ce224f6757e8d6df042a8a0f600032a714a806a3d91a6118ab0041600b81a, 0xc10abe44bef0d81b5e88404323b9fd597bd13f1e92442255950d800032e510c800c0f8085018e6b2860001c532a5402c0170357ec3707512c25c1b0ab8471a43515d966a04bb1ec49485e7c2703f70c4ae800186a06cb8c1, 0x12c25efb02a0500d81919538a576521a76dca04d0901aba06c5e8d13903f1999576646e84c1c46b8460bcb793b24bd0c2af43729a5986c0db7f50283a080478773d28369c0ae80000406c2c0320dd7daae9c86b82981b010, 0xdc1d44b09714a5749b15000405c0d5fb14c28c1502806c0c8084a637f2ce175fd8d32c90297d25c46a521a120206cec8bd65ecc07e1c4130461ae3af2f2ad036c3b0817a1380ee7d8460001500041600b81abf629837075, 0x2645402c0320dd7d801044aba7200d87512c2388c1951585f1cd950000160c095d264460be06e0ea258470ac12e2949b00202e06afddf60540a01b0320215740d9c86f666c9707f2037f05e9b21f857e4dc6996865400058, 0xbec0082255d39006c0b81abf66fdae1a723069c000580641bafb002089574e401b0ea25a3f0c36ba14c3fa4f34e0003d1552321601906ebec0082255d39006c0b81abf60db03dfc2a11f861a816bb2903f8ab6b86540015d, 0x14c2385617c35466c8287f1117f127a6e01a24029df01dc540fd4831f41f079d5cb724140007a2ba5542c0320dd7d801044aba7200d87512c238ca9a70622b1af1aa32a0003d15d32a0342c06e0ea2584b8a526c5548c832, 0x4298150300201b036831b02102fe6002a04caf80ee314a06175fa948764e491bb2c4bd978a71501f18e2122f8d58bc1a7001764be17c000005b817c0006542c06e0ea2584b8a50f45749b1552320cafb002089574e401b, 0x2320cafb002089574e401b336e6c3f9c50004142c06e0ea2584b8a50f45749b1552320cafb002089574e401b062034cdb9b2301fc29a4f3540003d05802e06afd86e0ea2584b8a52ba4d81b10594c6fcca91917428c2259f, 0x12e294ae93606c416531bf32a4645d0a308967c010a60540c0081aac0f7f300150264a06174a43b365897b2f150c70e281f13c1b4c55f01dd7e88d9c914e1f10917c6ac5e0d50003557f02c06e0ea2584b8a50f45749b155, 0x26c0d882ca637e654aa9191740cafb002089574e401b14767c5302a0600a0084699667b1d91320a70b92792e3b296c80d9625ecc05e8a8388854c7a28be03bafd11b3c311c9597321cf48870000f41600b81abf61b83a896, 0x1a160af163230000068580dc1d44b1e1392388870000881603707512c28c4ba7c0f4cbc828002644d30387a0001600b81abf60d88c87a2ba414874a45025408c60701a034001a73541e82c0170357ec3707512c25c5295d, 0x93d7c8a800022712c9a00001a1100105802e06afd8a60dc1d44b09714a0d89b1bf94c416171d925e4388c11930b7eaf82194dc07c6c88838e414000ba0b00c8375f6004112ae9c802e06afd87512c25c1b1f93451f88c800, 0x4112ae9c803605c0d5fb0ea2584b83630a5424190e0ed298501cbc10e6c129150fefbcc262122a000c280d0b005c0d5fb14c1b83a89612e0dafd3bdbe044d3713403e2217688c5c26e073d59b7c366a504ba9d3203b2fd, 0x36a58582bc2e4aa9d0abd6fcae99500044e4d15d0000555615500170ebd950000034098580641bafb002089574e401b0ea259cd93b11019c26d712760000a93b27600009bbc7364eec113b000414068130b00c8375f6, 0x260082201b0b005c0d5fb14c1b83a89612e2941b10522b7f2fca4f2326c8af118906438e5afe94d52f041d64761a81d13b14026a9f3b3302241e3950b846557688c3444e83e1050017649d13a0000049d13a000055771a2, 0x1580cafb002089574e410e26abfa4199401a04c0d8280204ec2d031a7c6143518123352c8a8b920e55499b793a0766b892f2a045400019c125400000d0261601906ebec0082255d3902997688c344fcc3e0ee2f84540000d, 0x22a000068130b00c8375f6004112ae9c80361d44b08e20a2b08a918232616fd05abe0e6d3708820a0002c06e0ea25847105158034195f6004112ae9c80344389aafe22b7c0af26eab2465709150001600d06e0ea25847105, 0x176439072000004390720001603707512c2388a8acbe044dde8170357ec1b6022520d3041c394c4ec0000dbe09bac11130b057882df70260c8375f6004112ae9c803605c0d5fb06ce6c188a013e0d0e686c07523252c7e, 0xe4414068586eb20ea61d32f6e388a80020b7dc068440041600b81abf62983707512c2381b5f04dc74ec108c22a2b09d81f0e447b0442e94c7648712f3708646c8720002e8530580dc1d44701a0540c2c0b753dc1c98e072, 0x2304ece1c8c8fd2ca529950002deb29ce2760008a87220a0345d0440041600b81abf61b83a89612e2945188ebec0a8180360640405611ec110ba531d921ccbd98118ab5530e21195e674c8397b31e5fdc74478871a48a800, 0x32a0008711501a04c010440361600b81abf61b83a89612e2945182a0500d97e95034f4f9941583b24045e9aa26c1aa1637913069c0008d9aa6a8000154f469c0000d0b01c85c93322a0c8375f6004112ae9c802e06afd836, 0x71c1c8001150e4416fb80d0261601906ebec0082255d390298e69953a7608463abc3efcc56d4faaa44c7707c2f84540000d39a45439105bee04c2c0320dd7d801044aba7200d81017241c9999534e2deb89ce0ce0d1cd8a0, 0xdc1d44b09714a0681502814c0c05d0441461cb0329163803994dfb3624608c80d4dd7c2a65fa2f6e388a8000b0068150280e42a4068130641bafb002089574e401b14d6084635c20a0000685820b7dc391155fd530e997b, 0xc0ca458e00e6527119d1c66647208718d26a43800058020034829154dd7c05c9070e47f1d36211561b83a89612e2940d02a050298180ba08828f03291638038013283b22a4195f6aba7200bc43084f39fb2b232a0002c017, 0x6405c5282a050298180ba1461cb03291638039949c4674719993283b22a40d8102315688c97f124d50ca80032a1600800d20a455375f017241c391fc74c1b83a89612e06847002089576fb03202e2941502814c0c05d0a3, 0x153819942913b2c7007329388ce8e315820241537115be02e48397b266439a98673fd5c70184d2306548c9060040000685820a455375f01724cf1090e2766557ee0321c00082a6ebe01603707512c25c0d08e004112aedf6, 0xc1829800350bb577c390000b115837000bdb7baf05df0b00000101a0500a80695012e28da03410c4cc9060751a24042200002a5a4068000b0040190170340a0150300dd7d83a88e12c25c518a514c0082255d0362e806872, 0x8684382411510227413bb27ceffc8c00007609c138000a22744e800076204408000b0cf48a8002feac8190362a24a0fc90e0001101f3000dc1745310503a110000510b00740e80017579082800bb97b6f75e0bbe2e800072, 0x7658208c0002d2dacca800bc177cb48000b6ce0b08000e42e8b0919001532ad0c340a461f999415c4661a1322d20d8e1cd491258c8c0000041208a88113a09ccdbe77fe5a4002b221c2044eb9e232000010c340a6d08f608, 0xbec1d59d08e38c7140001a12c6c414be7388000388290520000cc153620000d02802e0d81917b44c6a5d514c34e0003094c2980001d85111622c00002a99569028442300419504807c2044e91904e174b0b357ce719ff995, 0x4946d3044343960000d03612c6c43abe72d6f44b58000c25acb58001aebcc1b0323f0798fc9a7000009375f0277531bad3e2315cc4597b0200c81b01a050604dd1f825055cd39c412e28ce2b2f23ad06daa092300004b862, 0x355f5798d734e5ac4b862396734d09fcaba55df39ba04a460000020340a8d09ec696404689fc0001c7071ec0005992cbe739a0004b8620ea23afb01a0540c05003602030d029c567455cac3323ee6e88090e63809488b5e, 0x39625c51b2f23ad06daa0935a0000d0282d6259079cb00022819036b04bb4dd1f803455c141c52d66c4e23e7396098d6b3a35a00046c1c39600046b3f2d60001d88a114001baa6ebe156aa613b7084617ed731165ed72836, 0x75408800169712884001691782f00000163c87c0003e2c22757e9f73da6550f000174088110000a384d0d8002d2c11090000e578907800b04040190361104a0dd1cd00000ac108a5da040190360340a0dd1282ae7f0d6a0e, 0xba8d80828000e42e8758eb0005a5860a60001203706e0000ef0c86e0000f82eb000dc2988281d03a000012056ea460d6d4cbe0a36ac8401001117e9cd07c4544e91941e174b0a124360890f21f178718ca91ec10885d915b, 0x53232b03bf33685c800058a7288800051098130000eb07c17468b242c27189a113b0430d028fa2e55281a5be048a70739381ba9b257c76c105c8000fa1868157e89dc066546f9b4c112bcb900017437c6f8001745c88c000, 0x1d25c90fa29522690fba0a4878419d9ef33f81c9c06636839c615be2e40001d8c21840002c4a04520000103e0ba86ed5848232848758e9044460828a635b532f83bdb045848a86e1787e0d4993634829a017225353426222, 0x1980499a60f3880000102240a1201f1150ba5850ddab03a465079724249b875df020a3a6ad54c10222c13b8e7cf7e9ffbb44866a4d221f2e4000011ada997c09a58207c1750ddab2c245437048044465078a64243ac82918, 0x2e641c3c0fc87126ccb800004e5d19000ba8fd1070000043c4788003f88ac0d02823a8b04b9c565e83adaa30412714000026828c0000158ca8b0000320204a09e8634560000d02802e0c80816b12c711210753d89bc97862]
private def sub_c_0_7 : List Nat := [0x64c2384b0971462959791d4196d51824232e03887b2e468095c71ba2f665c0035e7ce8c9aa9234958091a0000340a03187512c28c4b8a54188c12111d456cbeda8f111c040c882a0600d81920e638604d9025024f9d19197, 0x32055e12400000d9c71ba2f68dc000026968d4001720340d8190103f8644e20a338a7e11a5821106e91a0002e40c80d0103f8644e20a338a7e0112054dd7c2ad54c70865d1a00013e8ac0d0103220a81401706c18efb075, 0xbe96e4c356c30c001375f0a98916e41ce4f3596bc5f430d5b1228004dd7c2a655a7086069f5fabf2bf1742c8aa35e2dcdf4acb538c32450009baf854cab4e10c0d3ebf57e57e2e80ce5ed64551af0902dcdf4a9c61920000, 0x6641d4e6a352029b8518bdbe03c6ad54c7084384fa373020969f2401f888d1824544061ac092d228d792500ac110d01100007b7baaa5dcbc2d42f000ab5ac0c17043c1cce5a39b4373808050003034f9375f0a98bf62c0f3, 0xbf2212a655a7086c8c0d3e14093d22a4004a0681407512c28c7889714a0a81b01027a438808bd1f91a64da237668c029a2030d604969146bc928056088680f400205186088b901006c05c0d0280548d1999572b183c318a5, 0xce4f9370b86bb7c2592b2a9858dbd2372f64ccff0443865409ecd025e6849b1d92f40f40001a05018c3a8961463c44b8a506c220c0a4048a9baf855aa98e101eb323f8831182421f88823498632f5c41e8001109baf85fa, 0x6a8d7559172000009431720009baf854c116e3ab993b43c4f4000ba7944540000222a3a4000021782f0000021d210c000100640681e9573f07f0e299153a7101e8000340a01b01004418c3a89612e28c528f107b7dcdd582, 0x32f81d149b93685c8000024446e4000ba52465c0003d07c1750ddab0900748ca121d610c5e21f52367c545961d283cb09a4c20454115f727a6b42554c77b7c089972097322b954e43d7ca4f13d0004d2c15be04839cb9080, 0x964ac9ffa326f45c80003d03a465090eb0444f4b926ebe156aa65fa102cac9e80007a0f82ea1bb561200e9194243ac218bc43ea46cf8a8b2c3a5079613498408a822b046b42554c77b7c089972097322b954e43d7c894c9e, 0x4243ac1f05d1a2c90b42224376ac21a327cee60124c8a9c132f9117add7d11a235196336c70cb00000a33235000005f1234001651112220000058b2220000f41f05d4376ac2401d232848758431d208aad54c10209daebe7, 0x77a4a4e1a682f44f40055aa98b90658004dc0d914080a2a241e19af1680001f06e0ba584e421b1696ad0f83d0000881e93d2e4ef6f826e1963344010da2a23c110000a223c478006bad51590cd0009b8d69130903a40e919, 0x3428b04b862bec722ae8750340a0788102349b8445f71684f5aa37a40a4f40026e2260f40b81a06473ce29570540c11609714a560d0862bec63c140752022f5971c84124beae8e6638cc80811a06c5ccc16030685fa8a8cb, 0x7a05c0d03239e7159984ab044f6f854cab4e10ab82a0608b04b8a52b0684315f631e0a03a90117acb8e420925f5747331c0204681b12d1e76e4b914133580c50111318d54b90008460903ba757f65c80003d06473ce2958, 0x2b0685160970c57d8e42094600a83a90117a0c0ab8e6638c68528f1020468b90fa35a8d51a57b45a241279720000d87d1ad4684aebda151208d40001a0540c04f90f6aa9288f0248088d00055d06cbf4e1a682f46b400022, 0x35f7e70153ead25f843a4c49c6b479db91f3571fdadc5ba9d56bc9b3a2ece44038070002e95d53a274400234af6938004692fb0be5d96f4980003888710e001aa37a40a8d40002227b7c065d4cab4e101e81a0500c8e79c5, 0x4603cedc8f97f69d51338eae63e40002227b7c2a655a7080f40b81a06473ce29570540c11609714a560d0862bec63c140752022f5971c84124beae8e6638c69993331e20408d036094708659a32e48d714173564544bf982, 0xbec1d47318f202c705eb2e27b7c2ad54c7080e05011131cd541c0000700889edf0a99569c203d0340a0191cf38a560d0a2c12e18afb1c84120a8181571ccc703a9016340408d602a7d5a4c08871303e4d693b4680e00054c, 0x68150300ea5caa655a7081886303626e6327492d176608000154965fc00061b5c5c8000191f23e40035167f76aef5db668c2d8192717ac807c8000440f40d02a0600c8e78102340a00ba2c38a25cab958664294311a1, 0x1532ad384212d549b98c23f0341058125a875e8a3f8207446195f190744000029847440054cab4e108481712c1d43160f668068150302e40a0b5a4225e6c41b10f18cdd4bf8ae3044a94084950470864182000186571c2, 0x440001103d07028c4b0750346c41b54c3054f8c08293845fec117b71c6080054cab4e101103d06473cdd83814672d9d0963d86840b8750c583d94a0d0340a0b5a4225e3307cb3435c6c40811a140609aa9d131844eb2982, 0x6005ef5a7773cd784002c3282ba8a8d92a61f98a8d8a940e00001a06c0c8080753d8188318c51984c04b9573f16a4e59b10e07019d4e704c0980002207a0c81b01a37673c1c0a312c72cd887567460af826eb04220131c2, 0x25f334a98d8304001ded4dbe09b8445f722621e4f54ebe43800026e1117dc4fde60260984b0970c57d8898360657adcf35e4502024648da2a364700900fcc69afdff3be214258850001c4428850009b8445f713e44c0d02a, 0x59231af3f62e207c868341ba1118d22b3be8511a0000340a8e18bb080d784f9d10009dc9b13206254daf19435c0000d028bcc04ef826e04c258518f112e29447088beeef41b5e751a4a4849d7071604428ac1c03f12123c, 0x340a81403606408809deabd7799dedf04dc222fb82612c25c518a50c44f4c10fa4689dcd70387a27450cd590811f41648c460200622b17ec6b02397103811c0001c752070005f6be09b88981a0540d8195eb1f49dcd71d1, 0x11a0e01c0005b54941c00008f532ad3840340a81802802e0c808022027662f326e196098efd5911c2584f8971462943113d38b7d81c1572b0cc8066021f46848090e3ae63c5e88565c2b0c74633c0b959d16caba2d013000, 0x64c8c1210fc30221ea987c1ec5d09e80006d79809de70340a03a8961463c65209714a05d9995866468cb61360f454cb6000004e88b60004ef81cf8b1c22243d9313d0000681b0620c625cab8964586c4384e70700a442800, 0x4843f0c091d456cbedadf60543459309f73cd78cd10f1b293cc14cd0568c89b4793a2002ea3cc3040000d0280ea258518f112e294475f61e76e496d4cab4e101503006c04ef3a77159809ba8a03e27b98e13d2d87f068a0c, 0x277aaf35e70ea258518f19484f51a3332b05b0d1901194ac5af0310d892e3a0d54680000c8d51aa00000c1f4960003a896146e1019013b317aef39c53be69ce8d7dae6b951a00006c0681407512c28c7889714a7f106230, 0x6162f6aa5dcbc2d40ae37a10780d2624131c379e59141951b0418005b50e526000045798098854683e93b87512c28c23d4cab4e1019598bd779cfe1c53a28acef844276744000471e64b41354cab4e100d02a05005c1b022, 0x502143a8961463c65209714a09823d4cab4e101503002e042cc5eb4683e93b9ae3a2cccac3322d868cd090121c329588bd7ecfa50ea4b1f820cecca962a350418000e220c41800bc177f10b531137dc61a050c0c0c68b32, 0x8241b43613b112000b4ba11060000133508e00011013b3179af38100640d80b81a05011c13085bec1d44709612e28c78ca4106468e79c5634cccac3322d868c808ac194ac5e587a43a92e548d404c0001b022bcc04ef381a, 0x46affd208000e4558ab000be00f68a90d5e423c41a340009dc906073a2000648de194570000017be378000028c43240001d2328481edebab55304088a116d74418df1129df010fa1923cedc8890000ec648c90009baf5b9e, 0x1be421da55b5e63e90f277080931270220001c964a4e0001625124c0000981e81d2328487590507c5842e8e90dc12011013b317aef316844411c689c664a226f826e1145703d1d14682009c35d2ac374dcc03918328a03e9, 0x4dd7c2ad5fa49eed016be88e037cad8000760b41680000456c44800004098130002d2ed8130000457ac1304807c3a40e83d0ba5848ca0f43684ad58eb086905920d117887cfb9a411290f083bdbe08d137080270d7441a05, 0xb56414b504346456d0f9dc178775110d138d530ae1406497c11a07a3a29b89c4712ac098000ba4f07700003d0900f82ea1bb560741304346434ecf9051d283c44baabd6465090a62c21b9489f715069105596486ceca01dc, 0x370ebc6c9360842b8bd471639604f716a0001853915b0000401911a0340a81b0753d8188318c519868498097c1e55cfc0f925d6a4384e77a2fa2380dd2e2434828000441201f01d07a174b09196b83b10da12bcd7aecc026, 0x2520d10c9ae3864bcbd1d93b60000d0281e37c089bbd06c0c9488e63b6864efd72a9d320adb572a17c8dc0ae93d81ce880012c25c315f60340a0518f114a2380803223579c1503006c560c892e418715932303f077d0c95b, 0x3a2001b3baf0845a8000260200c8115986a646809debbcd79c0d02a0600a01b10511c2584b8a314a3c4b51a13f8404ab8bd1f87458e1db6ceebc2110500179af581320a2584b86214b7c089bbd0200c88d03603e56f01600, 0x3d89606633a38041400105a98bb4130323bf569c20cb02008acc35323404ef5de6bce0681503005005c1b063bec1d58d09612e28c529761e2715999583424047331c2d4280ad831c055653bc463465b2438ca7a292e750d4, 0xe04b8b58962ec0e273a420ea7b307bd125e5c8663e88e03e46e9713a227c87b673a2001375f0294745761d10000555c1d1000054a514a00008acc3530277981301a06c0c808105a9877ce89573f87154e87025c258e5ce7, 0x507443187512c28c4b8a54188c12122b65e3c4471054dd7c2a655a70979c1503002e089b3baf2d42b98e37524e8e99716a000415375f0a99569c20260200c8115986a646809debbcc068150300500d8ab9f83ba7f0e2a9d, 0x4dd7c2ad54c70874431df60ea2384b0a31e3290b51fc202cccb64463462b06535e2b60c63ea1d496f4654c251a8414000263a218c3a9054dd7c2a655a70804019022b30d4c8d03625c5a85015b0625e89d86c2d40001301a, 0xbec1d4731c86342598e209aba28c978f13a2d9c2137b0f47d86c8d81764b5469d10005aafe5f7c017e80fdf03a20003a81a0540d8500312f5034360bb0d05a8000260340a00b836064040115e7bcd7aecc5ea026d4c8d105, 0x4dcef42228d25243cc6607270e14ca51509c42827000be0068150302e40d8ed84451a43c6ca413b600030a5a482002c0840328366749db00009819010044414a23986b873c8d01a0540c01401766655cac60f0c668452b32, 0x540c0b91cb3906c4fe22b0e0040a21737304681b36709d56aa610770870a7390f18c6c940a826eb30cc3c4e09c002c818730e0000b862c1eca40d02a0605c8b9836064042f81133b680427581a9465099148986138005f0, 0x38aa743822b12c6c43a84e4a2ef6f811303e0d094844044000311737300d819010ab553083b8438539c50056364a054160298661e272510000981902220ad70e79d138aa740b8960ea18b07b340340a0b5a4225e7b0660f9, 0x2f8c707b1d10001d41b18104a504e60000ea0db000312f47243606820a0000d02a050ef6f811303e0d09486c01a5402209704c8ac310bd0ea404270000040981300002a7301300004409808032034415ae14423473ce89fc, 0x26c46a38a530001848b1160000888289e14029efb87512c1680f89714a28efb04e02120c891e11c4730e89534a24d9288004ee2bcc5a51000068190106b8510e7b1a3a2715991d10001f00d02a0600c80822b250684bc0e6, 0x14b7d82702a06005c1b03202029d28a533020943f9cc71004c3399117a345f3d4a34255d9911a39f6e4c7a35ab753597628300954d7a5100006556a550000681407512c28c7889714b7d81b03202008a419d1b309dc8b40f, 0x39ec68e2b3366468cbc25724a494005d924a4940000124a49400061a6695c0001a0501d44b0a31e20a81901004520cc08250fe731c4013228f9d2511a46af2cb9a55000088828a0bef7f04f07512c1680f81a05028c78897, 0x4024cb000bf0ac9640007106a0d40001928c518000154c494c0002209c0681403606404241df60ea2584b8a314a3c4828a003e1684f5fcbee944e4a554a6496cc27722d03c9b11a8e2944000360ed7dc0d017064041ae144, 0x6c0c8112510c418c4b9573f0259161cb3f87b0661c067494d2c97f10a126fb9c21400a69f251000944310973960c8319f8458068ab8963d8330e033a0e005f07b290445181b010906511a9de6bd604d3b91a9cef463c835, 0x7a2e612c9cf3f06eaf5dea4ef1f558a5a346ccd94b496607f0689d9456c98c100e4ba00089a6eaaa77d2d0000346c44b8620eb7d85182a0600d8191c563455cac1a120239aaeb1c3906eaf5a776bb21c830dd3f29640001a, 0x3f06eaf5d98bd49dd2d182346ac6754f88fa653143ed46a351913153b26080001a36225c31075bec2945182a05005d99b29692cc0fe0d13b28ad9318201c6080001a4a26c44b8620eb7d8528a30441381502802e0d819483, 0xeb7d8140a31e22941503002e0d8190109065d92e98238ac692c9572b0ccb145fd342404c6a351cc63c8d31c3757adae906bf27e44d0dd76711d1b09a0000d80d25136225cbb062bec0a0518f10441381503002e0ca419cf, 0xae352836945b721d8e2b1a66655cac1a334239aaea446387219d1353e647853c5f1ed7a1f5982000184a2945000069289b10441397f0a0a7d80cc08871306684d5821702e42693313400050603034944d88970c40c4112fe, 0xeb7d8140a31e20a81801706c0ca4186d28a1d8e2b1a66655cac1a33424047355d17ac70e433a1f856c9a9f323d820538f62370c4cc9fb7d656c0060013c068d885a03e25c315f704a222fb0a30540c00b83606520c09867, 0x154664fdbeb1340000d02806c909100fc3e60000d1b114647497906b6a4180001a0540a0d88970c41d4528a3460830808bd0646a497df61e20c01b55d390a44ecb1c46a334a720520c85483000c002780d1b10b407c4b862, 0xc002780d2513621680fdf713425c315f6146088271d114e494e49060000681425136228c788970c42941104e06c26afe5f7c001fc4418104a07c4f1822b62deb89ce4f358eac07c20c908f98fcaf179e34df4aa0e1111970, 0x2e04241d98bd49dc1635325c684eca4462b1d1f68d42cc000b355d34256c0009a0340a1289b11463c44b86214a05c1b01004520f0001f0b4278835e7bcd7aecc5ea4ee459bc93625c7f199c468fa04e521a39f0f4483000, 0x600a00b836064040114834a26c44b8a314a18878df60ea268832fe14180cad9c86b83b2f5a772cc4b8363573424064602c476765fb23062a4211c0ddafa2680002220c280341c9068bf82001a4a26c44b86206226815030, 0x2cc5c0d511130400030c902e00000d0281463c4f09c9ae238ab98873e6598000322b6068d88970c57d8e44834eed78650ae22c458000322b6068d88970c57d8e40281463c44d03604520db3b5c1942b9ab91620c0000d02a, 0x26a479bd9d9b2c4bc541666386a888dfcbee1fdd94b240ad749a8009062b80d1b114767c1915b12e18afb1c80503c4081823b2decc691226a4d40048315c0681502817a0c8ad9b112e18afb1c81463c418036b2c4bc5431c, 0x2e7721eea510000681502836225c310752022f4fe0a31e256c1b2051868826843497d560b8e283f76e67fa360000db1389042a880003b26d4814c100006456c0d1b112e18afb1c822c7341502817a28ecf8f10600da418ae, 0x2665980003627c6e89a8000346c44b8620ea404831fc66455c0bb333422381915bbec720140a31e22681503006c08a4191639a9b89ab5e15847b043553b24bcb34a63466091b2511201f927d710febfafb916001561f19ce, 0x2024181502817a7f1991573422381915bbec720518f11340d8114836bc9dc5611ec10735aa9823b24bca81353021fefe5f949ebf8420532cd4f8848fc3d48d9af8f51080023491b868f48b9a36001748f51ea0009baf80b9, 0x540a05e8322b625c315f639028c7883602060a668fc224604a99ba304002418ae0346c451d9f06456c4b862bec720140f10540c01b010bcf1a4dd3b23021fe9f5fc2226358e37b5222a0ecd963040008b01a36225c31075, 0x340a0518f112e0d8190106f64848910628e7788b00002a6dc8300006456c0d1b112e18afb1c80ea0a0518f113408a419a13f8404abb3220c458420ae3056083384d2ccbfafe5f70feeca592056ba2100048315c068d88ca, 0x6cefa4c5c0d39e449e8c1018645999957c1e18d9902531b7dc8b00006c7154e87012d3a43a8294834f88495f1904580009a0340c8080229066c4ad897146294315f6390210ac12e4187147623028a8648b0aec10d7842000, 0x600a00b836044cccab958c1e18cd08a56657d83a8e6390c68c7896202c71048a317a4bd180f165cdec3d11231aaf0d516dbf97dcc65822bc1952a8a74dcec83e0f640a8b5081b70002104d01a02e0c80802290788857608, 0x29652c0003602120ce65f73746b93b96d6bc448ca15335c0004b1c40eb7980988538800042036064088e79b73f87154e87012c72c3a9c80c494cbf885502126fb9c20534f8848c85046dc0003239e0408d1161082680d02a, 0x200b0a99122960008b084134068140170446dc6994b66655f0786314a1d44b0a31e2ec8d701327cf9c128840006dc8b08413406814032020088fe19138825c518a50c43c4e2a0c3f05151821935d608a596639252c00015, 0x9026819be90582bc360681440001d8330660001d85114426800022906040190360340a04d116108d9cca14b6b85108d1cf2e65184b8a30c43c4e2df675eded1ab328d21e89091231ab0e685f72bc8a0e892510800241994, 0x232848758430d817cab0a7080496548c14c2fb6add4d488b7ea51440001c9539250000ec2f85f000145291160002101f05d4376ac2401d2328487584341e0f474822906d70765e71128c9d50a26ceebc570ec00120d3b83d, 0xc442bb043e96bc459f9bff46426af3de6bd7662f5013238f2dfb1442dd04a01a6eab28d4401b7000a340e91942437d2787935c5bb13d4dabd6e4b70000765b8b7000076a24d70000e45a43c8790008741f05d4376ac2401d, 0xb309dc513ff4650d8e882c15e55b000a20000f82ea1bb561200e9194243ac21a32bce3a5ff91c0277aaf5de607afd8a216e82500d3755946a200e8800076284508001d82101f05d4376ac2401d2328487584307a3a411483, 0x2c08d40003b2c0580000510d61ac0028d07c1750ddab0900748ca121d610eb9d4d11560adcd553d4091168000b7480f500003a4650906c1ca1a0e8800174394728000900cc4d0a107c1750ddab03a465090eb0863a641de7, 0x42d7d2c69e80be1a1295f7bf8b86be88f07c1750ddab03a465090eb0870351924919afc08190300152524a490002e8392ca4a4002b8d730d69440003e0ba8b44586b18560ab89601840001f05d3287451688b0d630ac1571, 0x6aa8c9f382717f320261030006dc7608407c1750ddab0900748ca121d610c1e8229062844d0331448d5f99b423c3083625111440c5f82409932051000044210761b71440f6418a113412019a357e6a34da0c20d894445550, 0xba86d0783d1d2121e88279901305f91e2b44c545b9e3371f9593aa9dc224669e81be9240016970e7a00001d2328487595a2ac568000ba2b4568000a236e3b04203e0ba86ed584803a465090eb0860f4114836bc9dcda11e, 0x328924991534baf9c138bf990130818007fe8c9bda5d00008a41903328288db8ec1080f82ea1bb561200e9194243ac2183d1d29252a9537ceffd1937b492000ca03d1d21208f15a0591e23b3ff51666d2a80003a4650903e, 0x43684ad58eb0863b0db8a22060912493223c955af0220003b04203e0ba86ed584803a465090eb08640c120a236e0f474822906975f3a772a6d78ca249000288db8ec1080f82ea1bb561200e9194243ac2183d1d208a41903, 0x367d87600023c4c811084456068081910540d88ea2c12e2943132fbec1d5065b564c8c00dbe781b1c4a58d91763610c92d1d8000110840340d851870362f9ef30139ce2880003bc08210000229062102403e03a0f42e919, 0x884201a0540a00b836064040ac22b1d873ce28a30e05ac4b1b14841d4f612f0c433307b341f240c9940d3b6652748bb224360968ec00180ac098c206000110844565600d028144475160f11d825ec0c8365e362daa7c, 0x2b08ace2b2f39f6d40d8b27ce52c0002210825c310750340a0518f11d80d8190103424040d8b27ce46a170ca7965ce1bbce40a52c00022108068140171d8684fe1ec036cccab89620383c20863146cc83d0f181b014650ec, 0xbce04ca9ccd3666506cb752960001108412e18afb0a3296105a481b06405c0d33338a73df3de71d9661bf8133997dc3a88e2a62b052b294867f206a6b3662d2f80743f46c0551b30000884201a05028c7891d12e0d81914b, 0x2e18b07b2941a0a0b5a4225f848d88360204aa2514820e51a641b749289c8984b492000014c549200030bac36e00063194c0e6cc000ec0442100d02a05005c1b03212e28c310f1bec1d4a5841666d24689c5036c98e7be7, 0xc246c41b1b3492a052a90a21f8a1bacf21e93a0849b22c47085d9662bc980850000331913000011a588b1000c017df038750c4a04856289e43d0962d750699e79a550002111601a12c1d4319573d8330e01cb0647e19d1a1, 0x203b0a58964586c43a9ecc2418c66157144468853cb401660b994679c815c0a496ca6d0dad811d800031036492124444e7480924000363844f9248001080681416b4844bc4b0750c583c190633f07b0660f90540c0b922c, 0x340a81802802e0d8190971462948e8f10848e99484149206c593e739e71473157638988000102616d5248000442100814b12e28c5286223a4da0681b2616d4a58000442100d16b12c6c606e22407808a58000442100d032, 0x1f252c0d02a0605c8d99a12b01c1cc42306d4f8b1029176dfc340d84c4000570b06ea52c00022108068150300500c87614b15d81f013754c45ac4b2424781d4f612f14a18cb90ccc1e7e0878f91d8000a58ae6eb81c11084, 0x540c0b91b3362684ac0703b62fd2aa550017defe01a0540c0628102616a4518960ea5c8311b31980c8319f8c1e3e40bb34362684ac0704560d89b9db9d37e8891db00005c628102616a4518960ea18b07b291980c8319f8, 0x40980cc18b6a45183212c1d4319f80c583c7c817652068150302e46c4d09580e06cca5a624aa43c84b754c6988003d1546432088c39e44c87a0bf4c60000b8c50204c2d48a312c1d43160f652330190633f03e4a581a, 0x10831408130b5228c0b8960ea18b07b342d680c9b829052000110841d8988628102616a45181a342645cc423064dfde59c42340a400398846f470153e052d655791f2657aef521d8fa9c158b7c18208e010230001c411823, 0x6683e4092620460a531a4182071303dfcbee30cda1049d062cb891221b7e8118000442107626218a040985a914605c4b0750c583d9a0630346c4d09580e0f4484829820710619b619062caf9034c60027941018671000022, 0x442100d0280467b04b0a31e225c3108e0363b00b83606448df49cf38accd9904131c2cafbb6504a1e80007a4f8cbc148001d8f44110840340a81801706c0c8080c5198684981583236a4380a312c6c43a8620c65cb079f8, 0x467b04b0970c57d85288e0363b1e881a0540c0140170641e8079cf3f0fa48f0acb02710f7041638ccd948d101cc983d0003d82584b862bec2945181a0540c01401738a398ab95863863c8080f65c03c005cfb2403c07800, 0x7a20681503005005cc58ac38810599b291a2714d43266ec0398e20e3dc9dec09710000884201a05008cf60961463c44b8620363b1cc42305405c1b0320200a43d602a7cdd88f0d17d2ccc8d0411650b1b28980f400011084, 0x467b04b09714a188b89361d8e603d35904b7dc12010064f2c8d08e036f441b10954663df98ac3e22fcdd098b040180297b00a002f59d78f463c0002210808cf609612e188763980f4d6412810064f2c8d5f614a28c4701b, 0x17edfc4c03f000088420233d82584b862bec068140a31e22944701b1d8e61e882a02e0d8190100f4f2dac91a1a65c49b005a7d80c4c19a17ee04562b27e6769fb470bd42c9d404107e1d199ab19fa3446eb2600a00011084, 0x86ca0414cf22e2000421ec12c25c315f614606de881a0540a01b032c054f8ca0ae07e0a43d17a3902ed0486825e3603d000c04650421ec12c25c310a30360681501706c0a48f17a8f22ee3f0689e436020b300f4001cc423, 0x14a28c0d02a0600a00b836020ccd94b301a2715219a864c8c00731c23f1c45d9121b23610c92d4c60023f0c37d0988000840340a0f60961463c44b86214a06c1503002e0c80811a39e714733332ae5618e04120210a160ca, 0x12e18afb0a51462380d02a05005c1b2649e410599b291a2714d4326296039bf95341c09532800158328ca47164cdd46ca64000210f609612e18afb0a311c06c1b0294c6106790ac19465238b266ea3653180012c25c315f6, 0x19c338005d2b266f4d40001d8f441102303708dcc0052e21e8421ec12c25c312624c6295329366fe096fb90954663efb0a30340a814017666ca4689c5350c990700e31e000110ec7a208c02c237305c40da624c6210f6096, 0x7cef453107ac0f8001185a7e72cc5707a000988698a006380a79023328fa43d000c106d259823000088420ec7a308dcc0233d806c4b09714a1880287a2e298931a6526cdfc12df7212a8cc78411906a0673ea00a002e7d93, 0x3502801ae079e4fa4da0120000c808602c003b02b11ec107c21a18f2a26a00000299463c002da7f23b00001a0540c04b0752e4188d88363673c81a9620d82ec340ce000014110840340a01b0971461888e8f149206c698b2, 0xba8fe03d000bb20b817000bdd552ee5e16a0c94170ed644c0b075ad64d0881700000a0884201a0540a00b8360640403d16b12c8b0e59b14842f43a9ec1a64bc31063198687079573f070194b34144ce9068127a298a740ce, 0x45825c3111d49206cf601a05405c20b331a2014516006ec0c4510000442100961245825c5281a0540a00b841652cccfe11d492714191ab4608243120b05c038fc01b00a2800fe07bee1eaf80744eef9c5b0254ac4e851000, 0x23a8b078b336529244b9fc38a6ac5286246082d2120905c288a58b63541b05d8680240005102210804b0922c12e1888ea4903605c0d041666714193293567f0028a003e2befbdf00e8f9c5b0254ac4e85b00004421009612, 0xc0e2b8420963d8954ed90a1440000282210806815036c05800ca02e0c425d166122c41b05d86805c00011084064048e79bb00b7d83ab3a12c56c5196a23af4611b984925c41700000a0884201a0540a00b83606404b09041, 0x210505f7bf807ef85fac0e0681401706c0405185a23a3c4e2a4966606c20a00490448510000442101901239e0408d0050340a00b83605c2800fe07bf97def819415d7e8510a323a3c4e2a4966606c20a4885c44817000, 0x8080d02006939d7c2bd8b7196014000a2c0180817022108040190122340140d0964586c43ae120c41590013281a711e88b60000b811084064048e78102340140d03614007efe5f7be17e8510963625183a835482f2c890a2, 0xd00d04f856226738b15f016e726a62583a6bb4e10220008b01b06c13c154b1012000088420100640d80b81a0500a818005024468e782e14580b0009f16c25c5186223a3c4e28750629259981b1cc104829982f42c88f06c, 0x2d6258d8a420ea7b0978620c6333079573f03e4600b2025604110a003e0d6fe5f74837c0775fa28c448e4bd214f7a13807c7f4d85f59b4c101245f812000048190960ea18cfc1cb458068ab9ec1987019d1a10c46c41b600, 0x6c0140d0280542a48ea490360b85959f0600caa54040e6a44730a839f65a3cc718fcac836ce885a4acb237d16c0004b8360202800f85abf97dc3b5f0bf4448510000340a80b8c0082ccc1700000a0681402a1520d819010, 0x3625c3107500a0b81b0291445e8360340e78083980006c0140d0280542a48ea490360b85911e494f45cc0b60481cc398000d48741d00505c0681402a1520c00b9130e6df2f42707f51f47747e564c56169640e60010e83a, 0x35f296fe8b60016045191d49206c4b8620ea2380282e0340a0150a906d80082831a9832ce9d7b1ee1a5408b615808e795fd16c0001b0050340a0150a923a9240d82e164fbc5b3d116c0001b06c13cad0bd10a00028c8ea49, 0x7a37f5f78232d40005191d49206c4b8620ea0141701a0500a854836b022d92405ac005e8188b600044ef81ceb7228c8ea4903625c3107500a0b80d0280542a41b06d16e2d8505fcbee4e0c55fa5da724858b5ab63dd79281, 0x141701a0500a8548360640404b8a314a1888e87549206c590732156045b034ab02800f85abf97def80744917e8369c91c47307bcc35025a89b4b3bfb1a6592052fb3a1be12b2e37a1b155b1e01cc000195565c4004f2, 0xd00d04f856226738b15f016e726a62583a6bb4e10b6000068140732d6908978963d8330190750c67e03160f1f20d80282a1520b8d88b20202800f835bf97dd20df00e83bafd146224f4af42707f4d85f59b4c101245f8b6]
private def sub_c_0_8 : List Nat := [0x23a9244b8620eb7d80281a0500a854836064040fe0d1456c98800ee464730594c36c2d5af40730000d80282e0e68b05b06c13c154b10550000c8398960ea18cfc1cb458068ab9ec1987019d1a10c46c40282e06d6045b600, 0x500a85486a7dee6012b793300000d02a0600a00b836b2c4bd8a8a86384005ad7d5e48a90a9040017c12d9002000017987c1ec411081000000140d0280542a41b0b21eea04b51369677f6348f41f84b16bae916c002fb8a3, 0x2e6539ef215270bcabe9790000140d0280542a40b8360640407e1816f25e4bc32e2746ac9d00014e1f2fbdfcb0228c8ea49b3e25c3107514a0140d0280542a4399572b04045e8b620876617622c10662f391c16c0000281a, 0x640403698a224724710a70f82d8603332b0cc8d18be202c698a8bd39e5e4ec9a81f8b8cd5c6fbcc54d58e229f02d80001706cf45cc1af7bc2d49c1ab00179e11c6f3500000d02a06005d8adf700a0a0548362751a51037a, 0x3766f6bdaa9a955c5172ed1545f0e2000bf84e1799d0ae26f4004d0bfb2ca381bb00160833d71356002669a82f20003e0644ae1900001fbe0282fe5f7bf40482d581146475248970c41d6fb05500a0681402a1520c00b836, 0x39e418a291ec10190e21d937b3423497d2750d91720b16c0000acce4160000d02a06005d8a8050502a41b20b2706f5ef4cd2e71a61b9bd0015eca73e486e815058000340a81801700a301998be62b7c2fb8281520d8bc9ab, 0xaa187c85a16ada1f0be0ee64c2f4d51bdc101a8de80011b764de9bd000005c81bd001604090a323a9244b8620eb7d82a8050340a0150a906005c1b0320202800f85abf97def85fa16c1d8603332b0cc8d18be202c698a8bd, 0xbcc77e521c5634ccc5f0690002417907bb7225c3107511c28c8ea490340a1489a63a478c0e1a60017d81b03220a724ad9c8825225058000687385b913be16e70058112e1883adf614a0140d0280542a40b8360266ace9d4c, 0x4920140d0280542a41b0ee34c5d9408982d52cdb0a44bfb65e7e16a000068150171802f9999a60000485b60013e25c3103137a0d0e70b72277c034603bec28c0281a0500a85483002e0d81920ba9832eb4d7b0d269a025e7, 0x99a721121ba2d4000090b6c0027c4b8620626f41a1ce16e1a2c08050340a0150a906c1a70416a39334266c690d20013b913be14f84b862bec0d81954cad2bb43d96a63473cfc1ba2d40030427712e1883a88e15844c5191d, 0x2277c2fb01a0500a854836064414e495b488b0ce44cd9128faf35ea948fb4d30c1634748ef9e300000a5e1d20000485b60013e25c3103137a0d0e70b70d14fac0df614a0140d0280542a41b0324ef820b51053927c0ad9aa, 0x4862f597026ab55a52590e2de305bd4300a62d800012146475248970c41540281a0500a85483002e0405b6000d00d04f83122673af80b737a1a49596a43a0e8f1d5aad25443db7a6fb7a1381647dac547706900180018a1d, 0x9192fc7c5ebb2efe8490000340a8140970c41d51590117a05cfe333146040d390eab2de91005385b2fcd196a0000e90e83212e18afb15b39180c5191d4921d45281a0540a00b8102276e5225f0252110a822b25e8c0809d9, 0x14a0140d0280542a41801706c040221504564a097a305224058e1d935890c5eb3a65c5aaad3bdbe03104937ac50aca0197e300fc4af55c2112243e81cbd4070000710fa1f40001a0540a05e8a300a2a41b22045014c4955c, 0x8ef00e1847e1240000281a0500a85483602179ef3598bd404e523ed1809c1993d231a2480003212e18afb15b3900d80e28da9956899c89bd7230490d7afa07000015032b0049000074874190970c57d8ad9c814647524875, 0x159822531aa34c2f5930120000c8090970c57d83a8a323a9243490a2b67204f60013f80d5a06c0aa0140d0280542a45b01c09c24822150456098808bd0380001d21dc000681503600a4a4780927df225fd3d12cc982cbde8, 0x2ae5618c315c1e18cd0901028cc80a0000340a0150a906005c1b06c13d808ca0ae94c6a8601a617acccab958630c57078633424040a332038002c85d1028050000050340a0150a906c0484b862bec1d4470690d827b0101c, 0x9c712669d98d30de6814e16b5609c1ce16e138001ab0340a81801700a301998be62a68ef80281520d85387c266598be1384c02aabdd7d9a08ba60a2a09c002c08ae3280681402a1520c00b8360d02ee531aa1806985eb33, 0x6c30b8e61d90c80000d02a2562d4b894e5e756e360f01868402a80000a0480e01403f7c0505fcbef7eac08ae3280681402a1520c00b836065298601a666655cac315c1e68c319a10c97d83ab1a12c404e790628a28c8a11e, 0x340a85d8e200a0700a01f14029c3e5f0bee0dafec699651c09d1d90d20000281a0500a85487512c28c8ea49b3e0480e01403e282fe04e0db7dcc50bb14e2f46895720805d998e20f97c2fd0102242bec08ae328306cb9a3, 0x1464752484e0da0480d02a1763880281c02807c500a70f97c2fe5f7bf40408918ab022b8ca0281520d834a2042ab8d790fcafb56cd42f31e07648da1086f0c461e283f6248348000053f84900006473c5191d49213836812, 0x20448c558115c650140a90606445e8d12af1b8820550c81a58d0e61dc6998e42e200766be9cc29a5f17685500028c8ea4909c1b40901a0542ec71005038050578281520d8191cf0d20b80d8f78dea05e8ce80d2000191cf, 0x19ca040900000a0480e01403e2800d02a09c2ec5387cbe17f2fbdfa02044836d8132818afb07512c3882a90164c560d30730aa0003107512c28c8ea49b3e138368120340a85d8e2bec0140e01403e2805387cbe17f2fbdfa, 0x15a12c0e00009d0b86304e0017521d04e0001f07b3616de666f40ae6fc070000960ea1882497f10a050000050340a0150a902e0400901cb026505701414007efe5f7be17e8271120aa25f07896362ccc1a8c03c9016fe8bf, 0x6ca52c2737f23446dcdb8b0e8050005f006c0140d0280542a4d88960ea18cab8c01640c0b90170c583d9496b4844bc191f83d83307c80e0204a009607bf97dd245fa3c2724a30146b2070a914b09d599bf91ab726a113933, 0xa55c601b10242a41b01002956afd04e2c65446b8f7986a0424c6a6b243c0a0000c315c2700000a0681416b4844bc4b0750c583c190633f07b0660f91dc0d8150a936255c600b20605c80bb2901c040940125fc518f8014, 0x17c008055c3e1f2a7855000184778550000681503012c1d4b902802e18b07b292d6908978320c67e0f60cc1f2038d883629870a1184e000072f801a0540c04b0752e40a00b862c1eca4b5a4225e0c8319f83d83307c80e, 0xb04d64a5ca61b22ed46952aaa2b40e0000340a8028960ea18cab8c03620a054836038050270550c874cbd86971c921ba8140000140d0280542a4271d32f61a5c70690000480d02a2fe4cdac8bb0d20001b03202130c83864, 0x540144b0750c655c600170c583d948282d6908978323f07b0660f9362048548360383dc27281092d64a5b7f9671a40e0000289b88981a0540144b0750c655c600170c583d948282d6908978323f07b0660f90242a41b1d3, 0x7313ca3f2818f30b08d0140004c9254052960700001712c1d43160f6527b0d08320c67e0e5a2c03455c661c0674834150051800a0b5a4225e3e4d881206c0400a1134dc070a34c320e522c14c809671d1394b3200500001a, 0x73606c398001651e1e8cf28f31f83480023c157010550004788fe076384442a800bcf79809ca40380000281a0500a85481706c0c80816b12c6c5210753d84bc3106319983cab9f81f2ca59a0c01640508f903264071e8c23, 0xe673457a6e0cf7c05a9142cc5152054c46e2d40001a0540db010b515d2985a8000322d45a8001c836094d4ab722d4000363740681502817a475249cd3027313753e1f806cc15f022891496d4c44c619181f315e0000e069, 0x18825c518a51e26fc576076ea8e8630b500180881a3c65c3180001a0540c00bb150642583a9ec0c418c6660f3f03e4620000340a81801762a0a01b03200a0480a0a912e28c0e06223b7d83aa49634c993e1cf3f034599055, 0x11a3bc778005b52a07780016a0681401706c3386b897146294788c694c3900014b15c3186300018d81c6300003405c1b0963625883ace90c44df07b341ae0000d02a0204486c0d91764b5468ce0000681503005005d8a8b5, 0xc0c43c778f616a0000d02a0500d81901016a39097930485819049ec1de0704b8a31ec2943132f0857d814a2b251298df9c82023645d8126ea3888f0af0e61cc000a323a926cf8970340a818032021659978a8250c707b000, 0x206390623181941cc0007332960703b7516a36081e0214120c0d02a0600a00b83606431c87b33652cd0b914b1477d83a8f138ad244701c39e7e13e0ac4c851c0db9b3376083398626a3900001a0540c01401706c4bd8aa42, 0x31c2b8d50d81761a0778000643104b862becc68a281a0540c03ab263f0154651cf14647524a7c0503c452a3a4868c0720d81764b5dedf0a9a44ea50ad5d87cc7780006c51e6a0b51c8000b195e16a0000b87332981dba8b5, 0x64c68fc05502180083114224360048090000681503018825c315f60eac981931a3f0154a28efbf97df00106bf44506c3bdbe059eadd4d226b7ea50ef0003104b81a05418afb07564c3459902817a28c7881706c3bd97103, 0x6c0c8080b7ae27381a558212aa4c390c807351e791a0aa0000d02a0600a01901018825c5186223a3c6fb075492c699327c39e7e0688ca0aacc877b7515c024c68e41b02ec96a8d0120007781a0540c0620970c57d83ab26, 0x3d87404b1fd1473407880d0001cc049a600a2adba8ae19cdb8ca4ad1185988f1320340a0190100aa034a804412e28df723031a188788c5358392fb07535ace8e780d0001cc049a600a2adba8ae19cdb8ca4ad11847899621, 0x328478571ec95a4184b0da11803c4b8a34dc630310f138b7d9999572b068cb81019727208a17d413536684c4b72aa6ac0550001cc049a600adb8558ce0340a8140366ea6509911e15d2b46d08c4dd7c05c80dc0076dc21fe, 0x1fe2ec7157337432cb655901a0003981a0540c01401706c024d30ce00a2ac0685513ebf8879720ea2584b8a314a474788c64933353e0da1187d9c701b480ebc048000e6024d30056dc2ac6701a0540a00b83606581f001db, 0xbb97b6f75e1bb577d85b034843b59fb0260c1815db3c688062fb1c80780600001a05002497a422d6040981ec14625d97a2b202328fe03241218afb1c82502947b0420e60a81801762a69802e0606c43c8898d4334f8d5102, 0xbf57c089a6e2684e086d151ce5c5795bea9436097a42c0c854068000340a81802802e0d8080730124bc98315485818f61a62d60144b8a31ec2ad97a2b20203703df7c004787f9140303f06c8e20120000c8180300002f351, 0x600d80281234c071b285e0c0002c091e4950101205e0000c88301a0500d92116b12e28c3111d38b7d9249574125c0e4055000258808a32b07141e0000340d83124112e6c40c800c0e4c80491e0757defe01a0500d808112, 0x20c0680c132c017defe0090540c01401706c040b58971461888e9c54617d83aa4966655cac1ac63439807970202ce98e18c23456c300ab6dd8847f8fc1b41ce161a60830431402b6a80600001020e522640730000240d02a, 0xc42068140366bcfd84fdeb4326e8460152768e00a80002a1540a8007575cef885500025c3107514a28c0d02a0509085ea302028300c0000340a814032c0e4c88f00d20c0643a89607828c5e8f10300340060723c0342a832, 0x25c310a323a924148090741d6fb01a0503c40682a0600d81901038ac681e0e601e55d9918e6386369f1aa2f456c0db3a3906b11801500a6980e48997a2d42a8000340a81b0ab6dc3fc8101534d2905aca59191f80a800, 0x5c0d02a1a2ccc5191d4920da3881b0503c44b8620600140906034cc54ec8c64fb225618fc6f37aef548c73c6691424f3460ad58c7d0c00000903a0262d5b29988064f9bd0c6000068140a31e20a81b01c9132f45a860, 0x65d60833a3a3fc054000360340a0518f116b340150da1564752481b06005c7212f62a3d80a8150004752481b0340a0789d90e6de5bd19a1c800310b6e1560da3895b0340aa448fcbd77a8813f67e2ff5e88c11e13ed588ce, 0xc42db85581a05028c7889701a0a8080da1181cd3742c6f37c0d31de4803349f06000028c8ea4912e18814836064154e7c710367e00483a0340a0788a501a0a80b8101a2cc8c686019c04c6d0b58073410a815a7c280c739b, 0x1a024150360640402a9cf8e206c0a9012b04b8300050243000e3659136086326e3bd7c00a80012e28c3107502a40515b2f23a92414836064154e7c710204bafb326036068140f10122adb76210c1226525eb34cfd830000, 0x6ea280919f13dccb807b1c47490ce780e3ecc559301b3b264468b3366401266931bcf08e34c9b5026e8c790e87062037a145c57e40200006d2985acd0bfb1a6773af009608d1a6e0080004b862146475248290ea068140f1, 0x43a0e81b01094b0b45a95e2a2bf817d4b0400bc000029800bc000750c51f861b667e213c0aa4f02a0003882f02a000068090340a81802802e0d81901012e28c5286223a3c6fb0754922381481802a478908ac01603301581, 0x40156f42708f8010000ab6dd0bc2a80012c054080320346c41b4712340e80b8750c583d949ec34218cfc1cb45855c661c06748343801c05e1a82782f0008b00d0960ea18cab8703620d82716d9486c8eb2815052d027800, 0x9df39c2b0da1182d40a8734dd7c0105650ab2a8a10200000340481a0540a00b836064010b589645872cd88c44841d4f612f0c418c6660f2ae7e0e011f6681c19d1031ae4c82b21d05e2a402e21820f46860131b423039a6e, 0x500d81916b12c8b0e59b11889083a9ec25e18c660d82ae7e0e011fb021c19d1320740805481c0d40bc0aca516a13a521b240e321410200008b00d0960ea18cab8700442801780043a0e83a8620340a81b0056dd886083d1, 0x74068140f10200108900d06c070350600242884f86c6dc0d0204a439d7c0858b73a62880001a05028c7881806c1585aa1594a14e3f0c36cc180000360340a0518f1038062520fc6dc261b28560000400211201a0240d02a, 0xd82adb7621c0580c1a040b7273af80b7a9956ab4aed5c874c3dd7b5e4880635ebbd477dfeb1a182352548c60000d8190c685469a0815b0367212c9ba3f03180001a7a38a0ea5e84e11f06300004025c310a323a92414809, 0xab0e79100ed00004ecc5e6bce0681503002e44edcdf01e670c6be2100a300d333362a68e54c2f28435c00013bd5662f5de6bce47524d9f0340a07882a060d99fea2018301e54c2f5222a0a15961ae0010e83a0640485009f, 0x30068140a31e225c315f623a924148a218c8741d032bd635c76805c42d99fb220391561048d825e3b400009008040890201460604b86223a9241483a43a2880681a0503c6fb0c61af7ac1503002e0c8171a662ac686c1cf, 0x1b00e85282a02e0d2b2d4aab17c11026e268102df0e71f0300173327646391d32e1ce0000d01706401710b66338da8f304138accc7c00023a9240d02a0600a00b83225ec559820934c104e435e1de0000480d00804089020, 0x2e0c9af36a39e880e28e601eccd9940731c68e3f2b2ad30c0b78f9001530315f60340a81b0321800b8d3157664c68e7b9b39a4ed1ba403023f07c000008024100a312e18afb0a201a040890180340a07891d4920a4630ef, 0xbec068140f10300400211201a0240b8321443187686a1de36073913be03e07c841036ccdf49c539e0240001000844810097030068140a31e22880480d0c57d88ea490523187686a1de36073913be03e002e2143a0e815030, 0xf82ea1bb561200e9194243ac21d9f445659941dc15087c068000080748ca121d6c148f120c0e024000170340a0150300080804b81814a1883a88e01247b015812463619712f62a3d8070040000804b86214647524829, 0x41e58474b2d3486b10f8e70005a5230a80000101f05d4376ac2401d2328487584301a9f00483d3b2502388a20000f82ea1bb565840e9c63ee2f10f8290000f82ea1bb561200e9194243ac21b0541e58474a433526910f820, 0x1c8ac9030000ecea9000000101f05d03a465090eb60a1b8b0a1bb56120218a64143b70158147290b039561f520c06a7c0122113eac31f08a5bc88b1f20002dce21f0000011931da0001f05d4376ac2401d23284875843, 0xc384d89b0001c95e90c0002e9571080001c85d2b720c00002e211560100ee072ac3e81f05d4376ac241194243ac2180d4f80241e88419a40d3e8f86f24108180035c209ded5b208000288821040000e91910840081903, 0x14c8e5216072ac3e81f05d4376ac242121d610c06a7c0120f44211e4fa51d618f8280ebc2642c1f00000480407a21009900736478000e71d207507baa040464421063eb1a64dcd021093eff879218bf17ce277715f84d912, 0x7a3a4420f80af298a011c1f24005410623e7d4901134dd53912df2a98ef66449e1f00000201dc0e55a41809be0a7c90121b2e4800000224248400058a6848400058938480000ba24447c005e723847000602b020100e919, 0x522105400973639c7481d41eeab03956144dd6c0e020180808ca1214c0f82e86e4843e4819121a4c94688c022a3e07c0000080f8b085d4376ac0e9194243ad8286e09010c5320a1da87cfbe02b028e7039561f520dba80d, 0x414d00890000083a40ea0f75581cab0a21083e2f3d986f23e0000041d207507baac0e55851375b03808060290400241f05d4376ac241194243ac21b052c20f4370847362a07c29143e6b0fc103634348a39121f00000203d, 0x4887e641120984c47c0000080f82ea1bb561200e9194243ac2180d4f8027039565860f4a38a2040298375e62392b48921f522908818d2180c9481800c0581c1003e0ba86ed584803a465090eb086c14531610dc2f076a99, 0x1089f561b791f3799b748900a34881800008077039569060f82ea1bb561208ca121d610c06a7c3733b4138f90005a4088110000107481d41eeab039561440f82ea1bb561208ca121d610c06a7c0123e0801031f31d948827, 0x520801f05d4376ac2401d2328487584301a9f004a0f07a3a4423aa1f0044818132002a0351bc20c3e0000040dc0748ca121d6c141f05d4376ac24043c05604530f8472a450f9f863444874a0f75581cab0a201a9f00483d, 0x23284875b0507c1750ddab01a5847c12643e7e18d112c0e55851375b038080602904012021a7c0120f4748840264008f0a820c40c694717fe6f03549b0233508424fbfe1e4862fc5f389ddc57e1364780003b27240c00004, 0x1d21b8426072ac2887c12643e7e08931a23c9f5619207fede47cde66dd224028d21f00008f0040dc0748ca121d6c141f05d4376ac069611f04990f9f863444b0395609010d3e00907b1c4690057d21bc089200000103701d, 0x120f4420056dd88437ced19a2b8138246bc6e66409a208478000041080f82ea1bb561200e9194243ac2180d4f80253e8a2586de48e42c8ec130138249903e40000407c1750ddab0900748ca121d610c06a7c012c14b083d, 0x900748ca121d610c06a7c0129f4512c36f23e10783d1d21b88f0c0240c94a3c8917c2baf35eb6533b6463d104efc4dc8c31ba8f6848dd0000f82e86e1a4301929200002887c00407c1750ddab0900748ca121d610c06a7c, 0x7c1750ddab0900748ca121d610c06a7c012fc63ee214e0ac4ec12218248c000017aa488000090080f82ea1bb561200e9194243ac2180d4f80e814884c50deb13bc74500b51a0eeabcfb52211e0003e40208407c1750ddab, 0x2087a813824990374000510b2164000f81ba6507c8041080f82ea1bb561200e9194243ac2180d4f80253e8a2586de50783d1d21b86012064ac9238c8917c5a2f5dea6692308f3f124637c45827c067a94e0f90017aaf5804, 0x7a2100295a7d22af108593b2de46685f2081fa6411e0000101f05d4376ac2401d2328487584301a9f004de70d43e4000f80080f82ea1bb561200e9194243ac2180d4f80241e8841449f561b791ba6507c8056bd8842c8cd, 0x522690935f0990909051041043b44d4410cd7a0a123d2684ac410000b12649a0000767c8990000080f82ea1bb561200e9194243ac2180d4f8027142b27e24a00000403a46509156c003941f05d4376ac240eb0860353e009, 0xb561200e9194243ac2180d4f80e89437ac0083c370828fd0b46032517ccd14e1049904c83f5582680009400407c1750ddab0900748ca121d610c06a7c0128741d02060a299079611d21b8423f105af0ebe55880e44edc932, 0x1081ac8254a73c20edc85f5e556c358000082107cb791f00f82ea1bb561200e9194243ac21b0514c5847486e494178122919915290504c2263b6165f0180c95920ee2d04dc915e826e00000bfc26e000020840120f82ea1b, 0xab04fc9d1460d60005d072550518000022744e800058a584e80011e0080748ca122ad800728f901a3601f05d4376ac240eb0869f10786e108de49a62126f7ac8e0c064a2f99a29c0d7322138242720000200d1b00a40483d, 0x99152a3f2b209844cb24a4860306cb9a37dacd00f29c6fa410358000080346e9392800f82ea1bb561200e9194243ac219d923c55b005fc1b09f004a0f07a1baf35eb0391e4603256482f92f33453829c35cc8a9a4c9dea61, 0x5c6f4546dff8f23c89d2e98fcac8f112c43e61d5195f3b879c9fc7286a6949d0000051b49f800174b189d0000080346e9392800f82ea1bb561200e9194243ac219d92ad800728f94f80250e83a1b083c1e86b8f0f4412479, 0x23284875b0507c5842e83d0dc211cf0830da4fd2f84051a3b59d8580b0000390581c616000072174af89f8000120101f05d4376ac2401d2328487584301a9f0ab6001ca0eafbdfc1f00a4b083d1d2211cd8a88f01b42c85f, 0x1c6000020dd03a46509156c003947c83e0ba86ed58481d610c06a7c0128746c20f07a1b88f1393b25003593abd77a80e479180c95920be668a702c3c3ab044cb20ee6f8fb40f06b0000100e95601a36053848bf897814809, 0x80346c06d0800748ca122ad800728f907c1750ddab0903ac21a7c0128745394424b65e548a70000240203d108d79cd93423c0000201d232848ab6001ca0346c03e0ba86ed58481d610d3e00907a211f8882786e6c2c85f, 0x8704ac411548fd346169202680007c137494e608f0000da2682054cbe038c000090080f82ea1bb561200e9194243ac2180d4f8374ab6001ca0e86c0f807a21035d987305cd03c7849476710b7a1c71fa1691e14e16435800, 0x2a91fa1692026f346f82281040000201d2ad7dc7c1872585d48c8a6c008fd090e51f283c74d4caa085afa233b1a60d1eb2d31363e222e726e0000480407c1750ddab0900748ca121d610c06a7c2ad8007283a1b02109437a, 0x10838daf39b0cc208449d928039e3c0697a209060479a955c992c7e39c8f45f0b7a124e0410000080748c8a61f055b000201080346c0e30ccd280483d73684872b5e07c1750ddab0903ac21a7c07447b10928268dea1c082, 0x1811e592c7e17c4d036b9b0cc0911ed722680000200d1b0074ab02907c1750ddab090465090eb0869f01e86e1094249c5734a35c4542ec2680000201d232848ab6001ca0346c02007c1750ddab0903ac21a7c0120f47486e, 0x1e4de89462100a478410000080346c0290120f4421377362a03685f51a23c790f2000412641320fd5609b8001040100e91942455b000e501a3601003e0ba86ed58481d610d3e00907a3a437084112764a00e77d31e034bd1, 0x6f80788f0001ba1ac41598bd77980201d232848ab6001ca3e40483e0ba86ed58481d610c06a7c0743601e884238de49bb7a73d8a053c7923c0000480407c1750ddab0900748ca121d610c06a7c2ad8007283a1b021041134, 0x786302ac32564844cb2168be03b891128c424d0000017b24a0000dd0d620acc5eb0080748ca122ad800728f907c1750ddab0903ac2180d4f80250e8d807a1b88f1d9280fa63c869180c959205826ef0eac113b7259077420, 0x17c5a1949378f248c358000080748c8a61f055b0034a0120f82ea1bb56121090eb0860353e0e507436074e287870e0b395447b344959370000101f05d4376ac2401d2328487584301a9f00483d1d21b8ec9408f21a71402d, 0x3a46509156c003947cdf70120f82e83d0dca04ed42c9485e06904764a344410000083740e91942455b000e501a3601003e0ba86ed58481d610d3e00941e0f47486e1081ac415ebb3047871b5e0cce789a11c18048192b24, 0xc00394068d80400f82ea1bb561207584341e1b8423c3ab07385b9160da3009006664a4dc5f32923c000358041ba0748ca122ad800728f90120f82ea1bb561207584301a9f01d0841050b4b9b7985809d038820001ac020dd, 0xdc30192b241dc5a12b24ac424a20da7024600176a6e1f23e00203e0ba86ed584803a465090eb0860353e00907a1b8423f18f3884028c064ac907725682c92922598a95561bc87e0fc0000201d2ad7defe26ebe17e88ca12, 0x1355cc3f0000080746e956bef7f035aed4dd7c2fd38423284b000e501a3601f05d4376ac240eb0869f00483d1084783f5eb56448c0295a7d2db84d0a70fc00176a6ebe03e00203e0ba86ed584803a465090eb0860353e0e9, 0xc003943f1d97d25007c83abf8298688c01780725221f8f0a0548bd194a8289f8861040000201d1ba55afbdfc0d6bb5375f0bf4465096001ca3e40483e0ba86ed58481d610c06a7c0740f4420820fcde8b9ab26f2e784586d, 0x8f2fb5febc34e0ac710d584c2079eb3561161600000403a55afbdfc5da9baf85fa07c1750ddab090465090eb0860353e00907a2112b478bd6e7a3c89a0b01600000407a0241f05d4376ac2401d2328487584301a9f06e956, 0x7b1e2f302c7d23485f4e70580007c00403a4650902c1ca55b0002c0000101f05d4376ac2401d2328487584301a9f00483d0dc374ab0d8bef800728f90d6bb53707e112764a03e9104c95920ee4ac16103c789497aecc5ea, 0x7a0b1e8c798fd7ad07961c206910f8bc1a2c90373053f0c69d5089652210690be8e33a279156bf97df000794aca707902c0000103701d23284875b0507c1750ddab41e584240431d2163081a443e7e18d3297fe0353e009, 0x1503945128b19a1ac000ba1b61600000407c1750ddab0900748ca121d610c06a7c01283cb083d1d2163083ff34887c5e02c00afa5b70111944c4ab0e5c000b0000040903a42c3ff07c1750ddab03a465090eb0860353e009, 0x3a465090eb0860353e00907a0b009c787a31e65930541e5847486e1451c4900d20fcc6b081f834887c358008fcaca1687e0000b0098f80080a41f05d4376ac2401d2328487584301a9f00483d108015f4e210b0044ca53e, 0x900748ca121d610c06a7c0120f4424787a31e65947e0d65586c5fcbef8004108620c395370a843b7c01382435755eaa86d1452a860d977dad8c0f01e0002e9530a20001cb050860001c9550820001ac0203e0ba86ed5848, 0xb561200e9194243ac2180d03c76474bff05804c1482060a83cb083d0dc210ab0d8bf97df0008620c1ac72a6e1503e6f81abbf41b48c06647aca4d221f0bc7e1b731a8582f82f0000e45243580005804c0202907c1750ddab, 0x900748ca121d610c06a7c8060e80f1d91d2ffc7c02060a299079610dc210509160ccd291ec3834861d0f92c5ae7e06db1a9a23486d8001741c9680db0000ed6c0d80000b033d820086acff2fd116580538000080f82ea1b, 0x49e3c80007229e3740000407c1750ddab0900748ca121d610c0681e3b23a5ff82c0402107c8db6f26f0358db0000b0025820ce29c6c0dbbee36c0002c0cf608020a71b17f1375f01057e86d8db0000242f00407c1750ddab, 0x4243ac2180d4f80241e8841b6044ca0f2b0419c53a8b4dc360cddf0bf97dc50dfa14e0002f00407c1750ddab0900748ca121d610c0681e3b23a5ff82c0263e0148204f80241e88415041afb9bc2131a64d98787100c6e908, 0x24a3c9253d104f45aaaa441b60000203e0ba86ed584803a465090eb0860340f1d91083a5ff8090bc9f053d3e05980c844033fade87c03d022651458f20000ec28b011b60002f0040903a40f3ff0583e01f05d4376ac0e919, 0x6f436cde06a02265257cd08fc1486947764ac68168cf3f09307909a0080002dce51e4000b48cf19e000288520a4000020a7a7c0b30190823e4180e9194241630005e03c04c7c03e0ba86ed58481d610c06a7cb049baf80db, 0x1d21b992b1a1807e10f9a4c2129a17140058000b4b0803c0005d00901200186c67012000020840900f8370e903a0f42e91943684ad58eb60a10c0480d4f8080148f805804c0f3ff3b217853d3ec066542c106210016019fd, 0x9f09c07c00000908e3491b87e664fdbeb1e40006901d41e080748481086f0fabff6533a45f0db000075078e90903482f6107feca6748be14e000100843793423485e0000100680907c1750d84803a0a40f0eb086c1507961, 0x14e6f06dbff3691c4538000083e01e8130522105410603c1608181d8471a4351b414e421278dd1e50d0609965033e1380a70000101e8130522105410603c1608181d232044ca02c14e421278dd1b708e348f2868304cb281, 0x40cffc934711f234868b2514e000010f91f2000391921f20007c03d0260a4420a820c0788180d0120f82ea1b0900747584360a83cb08e90dc29d8d02c3f06d10f86a24c8185380007a04c148841504180f1030403a4240d2]
private def sub_c_0_9 : List Nat := [0x1a23005e4a643f840d20f80018880680907c1750d84803a0a40f0eb0860f43708464a0b0689b422ae6c2302c0000ec230460000f4098291082a08301e2060340483e0ba86c2401d1d610d079610403a4370f814f820351bc, 0x60a83c8c9610dce6d5a033a9444edcdf01dc3cc2c8f8648459949a417c87c76a6cc06422465268fc4600003d0260a4420a820c0782c01d1d3840fa85e1e44206ea4f22c0000680907c1750d84803a0a40f0eb08683cb08e9, 0x2063487c32420d7dc8f85801a0242ea1b0900742191914c83c74a0a4d980c8405ec20ea9ffb291122f910d265691f940d4a8e131089e281dc3c87c0000520781e8131082a0818d220d7dc8f80d0120f82ea1b09007475843, 0xbdb7717927b4b94601c8000763845380007a04c1488415041afb81e2060340483e0ba86c2401d1d610d82a0f2325847486e14f888160d22306d07c0ed67687cf79a4c204582f0eea960b0000040520787583e07a04c420a8, 0x1960001c8e90d828ab8a2514e000360681c628800004c060340483e0ba86c2401d0520787584360a83c8c9610dc210d20e743e22476a210d829ea5040ae226adcdf0ad232c5124daf60e41c8000760e41c80061f77c1cdda, 0x460000203901a0241f05d4361200e82903c3ac2183d1d2210690e11e446f14173564f4a3825d0d8746b88e344a38400469c060748c8a6052078748aa1dc44d3756844a32eaacc877ab99138d61c20002dcdc1ac0005d0d6, 0x5221054106bee47c0f0582063ad8281d2320f8b085d1d21b82402c4a493b01908073840fac238d229dcde081c2c958d0d118011c8a96843808c118000080340483e0ba86c2401d0520787584307a3a44225d73788c11a81, 0xa995e96b2eca9a38c00548a936c96caefab4b596ad6e1c2002a4db2b889babaad5b9156ae32efad80e40002903c0f40988415040c370236ea41afb8eb60ae6cf7b1a1a43a4fac69c21809293b20bc459140ee0580001e813, 0x43e6b00649b8d308ec0e02016bf17caeb073122f91176db124f4a04166fc0058005b5762ea543a896057ed835fd506c22f5b0a0e470d861c6baabb039000b6aea5d8a93522a1d44b02bf6c1afea836117a839b0abdec32ea, 0x86c148c8a60401b9cd9ef634cec6920a4d2a450f8bc1a2c90160116b309cb987887076405dff210b9a87d5b4b897ddedb9abced01680b0000f82ea1b1123a4b080d0121200e82903c3ac2191914c1b9bab053deced05291, 0x20c3a4fac69847842fbe024a43e82c02021017808c275cc0b2ada5c4beef6dcd5e7680b41c8000b74841600000808c0603d0260a4420a820c3a4fac9b8d308f085f7c049487d375b020782c10301a0241f05d4361200e8eb, 0x522d010f9b63b80e527dff5f816d7cbb89a226c6e90cafd89c41c7e3ca1781c8000051ac2f000174acc2d8000520787583e0ba074068094361202191914c1b99da0a52287c5e0d16480f40988415040d8d0d204760405ab4, 0x3c3ac219191d3840fac238d202d5a0390d51e0089d986f00c840dd49e02c0000401608c0603d0260a4420a820c3a4fac9b8d384241b75b0380afb81e2060340483e0ba86c2401d1d610d8291914c080371ef634cec6920a, 0x1d21b8420a8206160835f7046033015811f494805b2934839d0f8891f23b4fc1121a29a58d0db1a42fa11c699373a5ffc2e02309d4444a2e61e21c00b0000101e81305221054106bee08f01252b020340483e0ba86c2401d, 0x3c3ac1f05d03a03404a1b41e584240431d3840d221f1783459211960a1b876baa1122112fa5e3d0f0eaf5b92095342d800009136252810720001da9e0460000201301a0241f05d4361200e82903c3ac21b0541e464b083d, 0x414d005e3aa112ca5ff83d1086d14cc784421184d80001619ec162807c1750d82001a0242401d052078758432322998286e2c283c74e1034887c76a0a6802f1d5089a7c08c3583953816d4cdfc0b600005d824dd7c314029, 0x43e7e18d0bec50f445e0d1648464530ed414ea844bff10804c05900b0419d370ee0b6160835f7137135408d0c449b079221988ad02d8000080f82ea1b0400340484803a0a40f0eb086464533050dc585078e9c206910f8ed, 0x5a044654340a0148038084be01c003d10dc0a40f0eb60a0340483e0ba86c0ea0f2c2120218e9c206910f9f8634ca5ff83d1a42f82dc6f9cf7982d800008075078e9c20ca43702903c3ad8280d0120f82ea1b2c2120219a4, 0x414d005e0d16487e18d32907a020690be8e020afe2525329b27485b000015f46210100000202903c3ac1f05d03a03404a1b41e584240431d3840d221f1783459211960a1b876baa112ca41e884c517f42d805c42335e73c3, 0x9ce0e4000481d2ffc0383d0dc0a40f0eb60a0340483e0ba86c0ea0f2c210f081a443e7e18d0081a51c04200b0b6194840830b600005d820ce08e9f03e0ba86c1000d0121200e82903c3ac2191914cc143716141e6910f8ed, 0x100000205b0903a5ff80707a1b81481e1d6c140680907c1750d81d41e58421e1034887cfc31a01034a3832917c0808c8a61da829a00bc1a2c91d50890725cc6ec4abf379940c6f9e43fa3d4f337c16c0000489a0e540b98, 0x9e6b5d2a0460000100383e0ba86c1000d0121200e82903c3ac2191914cc143716141e3a7081a443e3b5053403f0c685e3aa112ca5ff83d108020690be8e016c890ca3691e42322173ca6534e27bf901c9f8c3bfea5533cf3, 0x178ffc4207927e79514627c077fef8295ac557a79adb4113302d8000080340483e0ba86c0ea0f2c21201481e1d610c74e1034887c042b27542263f44d2257ac038202322998286e1da829a00bc7ff7f2fc89b532a506453e, 0x60a0340483e0ba86c0ea0f2c2120218e9c206910f9f86342f1d50897ff134650460b73a06900579d884038000080215903e0ba86c7481d41eea844c7e89b2c80380d0121201481e1d610c8c8a660a1b8b0e1034887c76a0a, 0xa2370288000761444a0460010da1b9730100000200d0120f82ea1b0900741481e1d610d82a0f2325847486ec20ea9949a411287c5e1f86340225947e56401c5f005c42f38088ca86801c00004010aca3f0070dc0a40f0eb, 0xc1181f01581906401292b41933b4138510000101e88400b88466b6e1561207482903c3ac1f3242d001c068090ba86c0e8432c2dec04436bfb2c8be8d32e72e460d974c2fb1381d84884a13c846aa356ded05113b52828800, 0xba86c2401d0520787584360a464531611d21bb11602b028e501a910f22500000248e1e40000486d0d23485b000010240e90520787583e6485a00380d0121750d81d0864641e88400a2adb76210a2045e73552e6ac9bcbf6, 0x19a000024349651a40ea0f65201c148e910817917a348d553036ccd0161aec108b71c2cc0000403a83d948481d20a40f0eb07cc90b4007108251bdc340671a65905e45e8d23554c0db3340586bb0422dc709b0000340483e, 0xb7a5746e00000e0807488444abb4de0db0018a00380d0120f82ea1b0900741481e1d610c1006e108375da3c72574255a0d00000104200703a46408b7b0903a41481e1d60f99216886816e3489b16720c5089a3a28d66680b, 0x520787583e6481b99280d0121750d848086c141003d0163706ccaf28e374a75fcbf2ed0f7afa3d6f1d9dc88afc9c49e0371c20dc001692203840030d06e0dc0046903a46408a0f65201c1481e1a13407286c14429c1a0db, 0xc44fc4538000080f83732500e0a40f01d23221008b7b19a5ce1b46906e370684d01ca1b0538342640dc002b203a46408807052080420d91432bc6ebb478e8d2ad54c1023700000400e0748c81119a5ce1b4695658a04237b, 0x1167a866800008ac8b9e2801a0241f05d4361200e82903c3ac21b052322981e8840d8ad2773f11ba53b045fcbf2033012fc3d68e466a9113302c7d8f57a506d38099000c344c8990005a4668cd000b69d20cd000acb14608, 0x1bc8f5015001c2000020072e63721b0ab8d28d8550c197c370000042e61207482903c3ac1f3242d00340485d43607421b05232298b086e10829f03e02b0320c7d25247226548b820f2401360cd192379b70dc0000f824027, 0x4361200e82903c3ac218847af7a1380e31bc3d413b8582cad3115811c60000205e1bc2047a8001d212241a02c10fb471800008385eb91b1c20000246903a83d948481d20a40f0eb07cc90b406e64a2a8608ee8609b938225, 0x1c200000bdc1ea000020070b607507b291d221241a3dc111aa3083a100de87180000801c0ea0f6523702d8481d20a40f0eb07cc90b406e64a21070b791c6304774594dc9c0450de47a80a800e10000100385b01a0241f05d, 0x6523700380d0120f82ea1b0900a40f0eb086c148c8a62c23a43705b1c388b0158147280d488790b60000200710838455b796dc07507b291b81207482903c3ac1f3242d01b9928e30bc324450814dcdeaf80eebfa3d60da70, 0x8d41a9f7a07075411bd08c27020244a52378e6c512ed1660000201d41eca46e09b0903a41481e1d60f99216800e211bdc34bfb1a4598a11351aa158790173343605f0d0535291380f20006106c4a21a09c2520f20000ea0f, 0x71cde83583a19b8207d05b000e62cc03e0ba0a40f0d107a2105400b4fb3b70436e5103ea138e100001c14884468436590466f4308000071d2211178936f424c0003b12624c0000403a83d948070400f47486e10920d1ee08, 0x1082511e8de1149b8773d24e046e0b37904e26c000db114228000040108d8550c197c1e40000403a83d9483e0dc1741481e1a2c94690481d23ad9216800e2106e05bb30e604d87916617849c6a185531c224e1c222c4088a, 0x4e0370000047a57a1383ed1c600002173c5001c0ea0f6ea373116081c6f4af42707da370000041823ba7e45d4e038c000042a636c550c197c370000047a57a08dbfa0118206d8000081207482903c3ac1f3242d01b992807, 0x520787583e0ba345921680dcc940381d41e210288d217cca41b85bc428143c8941b9661cc173166fbdbd05ec1024c616076eb531270811c20dc0000403a83d9480707c1b9928d206e1e44a09b6ea373040e31823ba2cd00, 0x64b81dbac831f49382d88a4dd7c079a610bc485380d49f81e5e8b6e9f01e4004fc82cf443c8000051782f00000837864b6e0b6000069400120f82ea1b0900741481e1d610cec83db30e623c46fc1002c80051000010240e9, 0x7a23067e4594e024c0000403a83c1483d1d2210598c947b1aa309384a4654510b30000100ea0f1d222937461be08f52755a7082cc002b2c51823114791260000203707c1741481e1a286c448e7128144240e91d6c90b406e, 0x7af4af42707d6f460da05868aca380dd1be93c648000082a86099697c9c2fecfc184000020ab6dd0c8598000080f82ea1b06e2247380d2800242401d052078758433b23a468b242d00f44a0510f382049c71166db9038e3, 0x867641e8b3192371e95e84e0fade88f8868aca383ec1be375278c90012c902bec1f0000020b300a120749680dc2a8608ee32d2f937270bfa22a7e8de2709ac6e000008308a980d2800241f05d4361200e82903c3ac219d9, 0xf2000020b38685cc648000080341b9400120f82ea1b0900741481e1d610cec8d16481b99283d10824ca98c97305ce37c340161aca45fd96560811c7021019441893000010a983e0ba86c448e701a5000484803a0a40f0eb, 0x6481b99280760a0801e8841930d002e285642fa380ddbf97e5da3c71265e4728d9a12341331958f47ac680000161944980007c1750d83711239c068090900741481e1d610cec86e1a2c941e89317c014698c91281e5f4e08, 0x100680907c1750d84803a0a40f0eb0867641e9408e04640880760a210bcc6f1cae63006038764fc5d164bf35613306c8f4654f58ba0002e93d8ba0000100e9190f2044068372800241f05d4361201481e1d610cec8d1, 0xbd09c07c0370000100ea0f07c1741483d10802c33893b0420c9f908bf94f8118d83fc1ae3084c1060000680907c1750d84803a0a40f0eb0867641e9408e02105d00b0ce24ec10834dc4fc845f0bf94f9358d83fd530458ba, 0x4dc8a0ec0c21153b8510e51a00001db8d18400002e2103a4641e8117ed820cfb750f20000200d0120f82ea1b0900741481e1d610c8c83d0dc34592b2406e764a007902254c685fd8d32c8be8d38e02f85d0c21071bdcc43b, 0x414cec3cab279c7641e9ff33afa46c0000080f82e82903c3ac240e903a4641b8472d0c9060005c42db85586e01a0250d84314c2f10fa91414ced079613484540383d1097f65917d1a6d74ec8796f672a5c8c1b2e68c7c113, 0xba86c2401d052078758432322990796107a3a43703717811d0f9685226919220a180cec02e211a032408879564f38ec8d8b0388b043e906e0000200d0120f82ea1b0900741481e1d610c8c81100b885079613481b853291, 0x2c203404848052078758433482508cb050dc29948a0a1da49808a811871f80383d1d2211f8bd1c5011e3c1d96f40b5e1852192f991e89aa08e6c4021eaf620000001812324003f17a37a9fe8c19f0ac4238000080340483e, 0xdc584768070403a424084c1068303e024a49b0404ed372958139bc192000059001000001bc7e01a0241f05d4361200e82903c3ac2191914c83cb086e5226910533b0f2301928be101820cfb750f20000203e0ba86c0ea0f, 0x43e7e18d03e0ba0745e0d13b84640883750230e3f00743612021a0f07a3a4420ab192fd85f329128fc423bd1c511e0ecb7a05af0c6840747b210464ed0d865d108dc000005f28d00000a40f0eb07c1740e8bc1a2c908cb05, 0x2811bc058582901aec10230f20001ba811871f81481e1d6c140680903a83c8c83e0ba1b80887943e2f0fc0d1634370028be65225023e0819380ac088084665e76847000fc423bd17de11c000040dc0a40f0eb60a03404879, 0x6523e47f375a082290bbeb1ca9c0fd8a287edf8b98212440840003b042084000070402112706d0cc3f8000079a04c4418f90000105fcf84e07ee188dc000010a980701a0241f05d4361200e82903c3ac2183d1562cc041d9, 0x4dd7c0a980701a0241f05d4361200e82903c3ac2183d2e70dcecc6f0d620efbcd08e09ad2713bab41b06e0f90000ece08dc0000101ba8108e372cb8c117e54e3f02903c3ac0ea0f07c1747486e0900146012064ac905f168, 0x652cd07c88a206570b9c373b31bc05d820420000382009021019a6b0cc40c0000417e1e40295300e0340483e0ba86c2401d0520787584341e0f4748844dd7c0770f98651848d8fe8a7342cb8837d66a12ea441843e400004, 0x18048192b2417c40c5d3296f6ad02388a4dd7c0612448df1c0418470000341e848a995c8ec1488de11c0000406ea063f00701a0241f05d4361200e82903c3ac21a0f2320f47486e08e54c5f87900a0846012064ac905f168, 0x972306fed971f00340483e0ba86c2401d0520787584307a3a4420474c4975221d85680ceb284700001010c6906ea04becb918230e19173bfb65c7c2707ae2fca9c7e00e0340483e0ba86c2401d0520787584341e0f437084, 0x7ae11c3ca5d10720c5089a3a28d49880b08e0000200d0120f82ea1b0900741481e1d610c748844ba910ec0f3aca274418000080dd408bf2a6086fec7e07c1741e86e1a6300903258df1c05f0830f2000020218d20dd4097d, 0x8d211c08879074fd8603251282f9948210000340483e0ba86c2401d0520787584323229b040c9c056050fa395221e4000040425f634dfd06ea046180d0120f82ea1b0900741481e1d610c748848652e4b98c1b2e9847c270, 0x3c3ac2191914d80ac091247287d488790000a40f0eb60a0748c8a607c1750d82036981f0158136c8e5a00470000340483e0ba86c2401d05207875843c45604891ff43ea441b80003a83c8c83e0ba0f4370378fc30d40821, 0x421e40e91902229c3702903c3ad829f86347701b84707401c0680907c1750d84808683c1e8e91084805f471652765bd083bd6796448d00168f5169041060001ec8c45024c774897fb7a84180001a0241f05d4361200e829, 0x91826dbc96e1280000680907c1750d84803a0a40f0eb08665c1ec713b201592119023225f780b0d62192b024136580ff0860000101087908e0dc0e9190220340483e0ba86c2402903c3ac2183d14e20df4bce3b220c00004, 0x43e3b4618df97e9717902c0580003702903c3ad8280d0120f82ea1b09007421a9143e7e18d0bc1a2081a002108e0dd0783d53865d4cdfcbee20f108052402fa38b293b221af389410c0031080503a4640880707a212f5d98, 0x86c14b082007a1b84229143e2f0768d110d80cca8590d84a5dedb94c20b041bb412957a5f82d8fcfc41600001a0241f05d4361200e82903c3ac21a5c5e50ac4a00007c1740e91905207875b050dc5840680943612021a91, 0x43e7642c86c24c360948c0240ef6dca6108d884618df80723255430bd77a1383fa90232c160000080748c81100e21053b7a7cc11847d5e08c0016d47b1060001083703a4640884743a0e80380d0120f82ea1b0900a40f0eb, 0x220a40f0eb41e0f82e8e90dc120028c064ac905f168652118718ee4dc1004523d1bc20c00598730fbc230000421e41b81d23204423a1d0740340483e0ba86c2402903c3ac21b0514c5841e86e1080b1052391db80c41995, 0x6000608836dc2ac1602106e0748c81108e8741481e41e3a4770be2269b8203291142311eca9a9832c393bd00600c000722861c80000401a0241f05d4361200e82903c3ac2183d7d2f38ec8860000101602108e0dc0e919, 0x680ced0502c0000101081d2320441b8470f220f108a7006f5ef42707da00c0003e0dc1740e9190220841b8471078843c8a710c3019282c43a0e80380d01286c2402903c3ac2188418200c7705586044c28c7eab0de9f8bc3, 0xc422ac0182100e035f6c1b3698a2fee07c042021ba522813342b80000800c108070520780681d108328ca115c0f809ba8800ae949bdccd28011c0000d0120f82ea1b0900741481e1d610d8291914c080371b4c0edd4db1ef, 0xba86c2401d05207875843040210cba5208019af80c211e0000680907c1750d84803a0a40f0eb0860f442195068ad04180000801c0680907c1750d84803a0a40f0eb08621303e02b02201292b499adeca0072000011385e8, 0x8f884018577af8a0b9ab2876664fdbec0ae000020ab08f8840182100e0340483e0ba86c2401d052078758430400f4425e80ae1c8da3fd964020ec9402c820c47ccd37602c2c093b0419c11bb410415c000fe00e0340483e, 0xe0340483e0ba86c2401d0520787584307a1b8393f67e20e8601207a2021929d91dd1e2388131fd2a4200cb32f5a0390000ae2ac23e210060840383e0ba0f437072368fd86012064a3b889a6e10623047ccd0e4000020ab, 0x99b340058581276083382376820823800008034018071561ca590082800241f05d4361200e82903c3ac219d956415c23e210420b01e86e10821a388c01fcc94770400d865cca8470000102b8c11542ac23e216dc08416003, 0xbe03baa655a1ea229c25e87f41c8ee9e01dae3ab9a6c0b26542b8000030043900008e0149002105800c0383d2269b84188f28e02ec10570000101082c00601c1481e040034420ab0ae2a8394b25640221f9402c811c4188f, 0x17ccd0650481d23ad9216805815c233291c63b93708a1bc0e89000300e0f44260032abf85155928f340fa0720000101481e0420748ca0f08e0141f06e0ba301928be668329948481d23ad9216805800d8296107a21081857, 0xd86542380000601c0691c0385001080000e0a40f01d41e4641f05d07a1b81080305811c028c0240c945f33419415c230e31dc9b83908228e3f8cb84000600005d821040000202903c0840e91941e11c0283e0dc17460325, 0x3a0a40f0eb0860f442147280dee170570b2ad01992d0ae0000200300e0340483e0ba86c2401d0520787584307a2108984728e501bdc2e0b215d5a0c2ab1529ded5ba9ab7c238000089f561c360ae0001483d1083f820197, 0x1fcdd423df000601c0680907c1750d84803a0a40f0eb0860801e8840e4224ec9401ce3dc5908a8df531e88331e8198ca90910c0000200300e0f82e848108dee170590d80cc9687200001023df000601c0680907c1750d848, 0x85c164e886a07402023800008218410571fcdd423df000601c0680907c1750d84803a0a40f0eb0860f437084112764a00e71ee6a059069114dba37994aa00142321d1c685a1d8ee2c8c96aa8f0049544542ec08e00041057, 0xae3f9ba8474dc00c0380d0120f82ea1b0900741481e1d610d0783d10c764a00f71641a637b6e328e6002bde1c63b84300000800c0383e0ba211bd91c85c164e886a0740204300000800c0383e0ba2104105710c11dbd91c, 0x520f4420fe35665c361950e4000020474dd7c00180701a0241f05d4361200e82903c3ac21a0f07a15c7f37510c1c8ec9401ee6a05946f6dca05cc08f328396598832fa5921d85700001002a6e7bc3b9e93fabd023c00004, 0xba86c2401d0520787584307a3a4420470ae1c84183b6f6974cd94037624c2380001619d375f007c1742c886143532ad08b708e381d83b0000edd183b00002c339abae6580458860000100180701b0ba531401060002b80b, 0xd70b05f3f679cac82b8000081b81481e1d6c140680907c1750d81d41e5842404334887cfc31a1ce2259480bb049b8800132320145f0ee0ae5cc6d8113290b82b8000090de168aec1030dfd3d7bd015c0000400e0340483e, 0x5af0c29325abc33edc8d60a40000680907c1750d84803a0a40f0eb0860f4ec9408e21c8000040dc0a40f0eb60a0340483e0ba86c0ea0f2c2120219a443e7e18d0e7112ca405867b044001e857156dbb1085801008c57608, 0x748c8470220dc1d0070520f4748840162081d8574dc656f80524a465efe5f73577e91e83b000209375f003a4642381107a211af03a43a00c0380d0120f82ea1b0900a40f0eb0861b83907e73c24e01c8c8ef0b54f8d2, 0x7b81c40252912148000840420f5cd82932a11c0180701a0241f05d4361200e81e1d610cec94006e1a71160710094a44837000034a000907c1750d84803a0a40f0eb0867642382100601c1e8370771e07b82704813264037, 0xf05d4960370000dc4202107ae6c1499503a4642381100601c296220d415e520238581480008203a46423811052078068462901ac2c0230460000e91908e0440680907c1750d8480520787584340e1301382499015c00021, 0xc421b1f882d7875f02f89a046003112b4b021480001d23211c0882100601c0680907c1750d8480520787584360a298b082007a1b8421956bce6c1b8521a4c958d0d13f04550fa1c5228e6c0e226940e835057858868b9c38, 0x1a0241f05d4361201481e1d610c4203a0d41f81180b6f29f4b98460da1b1bd621080fc6f802d7875682f89a0460000180703a464238110741f81086a06e0340483e0ba86c2402903c3ac218840af0b1cc17308c08e3b37a, 0x1a548d40d2689a2646e8df49e0b40002100601c0680907c1750d84803a0a40f0eb0864645303d10811c088370a40e8350233b2500390690d81e41d85994817c342816952965a6270a8ecc1180006e0748c84702208401807, 0x1fc102f854c276228168000460b00180701a0241f05d4361200e82903c3ac219d92813a436b75c100dc1b800009015e88bf9e4a041b80000808c1600300e0a40f0eb60a0748c86e85c04704200c0f80ac0b75100948f7b1a, 0x35002c0000407c1750d82305800c03c2e11239c069401081200481d0520787584305a3a52e82107a2084512a3511bdd7824099320120000460b00180701a0241f05d4361200e82903c3ac2182d1125001b8e75680cc294a6, 0x85c2247388305a080420664a4034a00480120741481e1d610c74a5d1fc0f420034be16e4e70b7104228951a8aa0ebd0b04caa20cc0000401a08c1600300f0b8a00840900241f05d4360741481e1d610c168e94ba0f405baf, 0x1da7e0f80d1414c6ab4d5a648d013fa501b82042f3b2bd03b87c00b0000901982305820c1682010801c33252c074f81481e1d6c140680907b542a6216be87c2bc21f5d8b990f555ab76e41b8000080f82ea1b0460b001807, 0x280db87b8070000913700bbe002c000040489b8058330460b04182d040210038664a54f8019bf00a036171400900241f05d4360741481e1d610c74a5d1fc0858291914c5841e86e06e09c45c6fae619c831ed4e887cee0bc, 0x6ea3e8402523decee41a39406a450f9dc00e334dc85b5025cc28c4d0060000201d01a0241f05d4361201481e1d610c05823c118088c8a6b028e548a1f1781bb03b056ea7bd9da034a42000882d05800c038841c2e09ac9d9, 0xc0f20ea63bdbe153489c9e5d953af901a00000c0b81700000c1901100000c0482801a0000180905402c000030340240000306c01c000040900f83701d01a0a42e9190120790d8a61d6c14218030460b005811c1181f01581, 0xc42144b84909c0840000b01a0240881700800c038f115228c028963966c46236ec421d4f60620c6333079573f07019487067452d00c10316f47044e703c080000039063e80ed4c77b7c2a691315a12c0f0001f40680e800, 0x8e2e6ce19c9bd635dcf55844009c0000b01a01008807006086fb07512c08c1209810e3e8588f7c45820c59a663473e389c33935c8120000062584b86239808c70024048001453ab0480000380312c0607e14184608c00003, 0x15cd941500000625c31075bec2949b027035820140ae0520000200302262c141a639ec681400001200c0200b316e6cd359864c549ac9020500000580d0080440380312e18afb0a526c060518fa1638210e83a3166998d1cf, 0x782303e02b0320c7d19e3dc0698e0fc0842acdc02d00002c018300580000481700e00c1202912c8b0620750c418f079576521c0a581c1eedb8151b89060a40000300e0904b8620ea08c1481c1eedb8150fa0340a400608, 0x3179ef5dea0383f00d01dc10e79af03a33430127a156660ad1447d346ac40d000016034570b10340680001101201c020030526c44b8620ea238addf639028c8ea4914a06016b9bb30071c11d925e3d87784205a00016007, 0x14a18afb1c805a068186076eb20c0ea3aa983f194df01569b8029cd110129991761800680000b00e024018970c42949b018c102b9af06a1f8158c08c037455c1800002202c0381701200c168292b66c44b862bec72052936, 0x4a62e4bf88c054054000110160b00181e15d820098971461888edf64920a5375f0a995405ca16be8bf8a2d78bee3986d0ad8080aa2c18105200008e08027609cd82a39e2318d02900002c0180701205c088292b66c44b818, 0x817c0148009909bae45f039d5413cdf4af00680000d006048310972d63101788cc000651f86d2cc0640000300e0440480403404c0f60815c0a71103a12c8b0e59b11880543a9ec31618c661a134c55cfc1c094ace85a95e, 0x6049dedf022607f016002520d31160815c0bce184412e061158623427f2fb07535a404e40ce05a0000582c02e0440380302a0485581e1b588b044c80ce066fb07512c28c8ea490342318ab1a0e673dbc9d92151c43690b, 0xc43f03aae3bfe854192e9258759d9a20257560a2db9079544810320001c44e03200003401d4c9062bb1160843a049b70ab1400bc1a06812e28d1f06223a74882a4918365d223ed05e000048040066c46218b34c0c000011, 0x907888576080748740936e1572904f06cc0013c4b81814a0991da383a44a5309a3666098000070060540936e1560a65202da9920f1160815c0c2a821605f7f2fbe000640bc0000702200c05c83c442bb0403a0242ac4b818, 0x12c3103a9b70329bac108c05407c00003020040000150520b6a655090685afa622c102bac6a1d4620bc1326e03e05400003aa17d2a601215644c0fc85ad75569f60006825443afe7755a03e81f00001c0180d02e02416d4c, 0xc4476fb24903662c1702663473e38c787a31e63f4a516a578a290b03e0000200301607b1160815c0800a81f1464752481b3160986d08c0340980000315d823110130240a8230e3b043b93702600000c0801ec4404c10015, 0x460a4000070062adb70fc9480630922c04c000020030400571160815c0930902e23a62d2481b048000038030122bb0462203e0800e06a948db8090560546c412024000010038110060800a81303d88b040ae07407c4b8a3, 0x1880503a9b52e408487b6503e0000800401200f03e021403ea41b7520e5ece995271c9140e8000400540a80000601c0a81f04920c7d01da98ef6f854d22612cf992f04c0141702918a686d4958146a141c01500000cf601b, 0x8df430e7b1a1b2d95ac8ac0c807c0001001201c1600303f81f010a06eb604628cc2616a451e1212c6c46204e0381d47b9812e4db8878146ca6d41000002001c16003c0f80850375b020981480518a3309802eb5207051896, 0x520000481100655cfc1c504c0000380303a0843a89612e2940c0a39076057698148a6187e1f34468c01200002e01c0880300981f010a06ea0300a81f0407b00d88e12c25c5286226c8eafb3290820707bb6e502a084c0c8, 0x37579ef581c3ae3f0438e01e60a8781a6180c998d15866477d2d21371c4f4889021c76601200000b8847dbf705400008011058010038030421d44b0a304c47524897bec2808d1cf390c681e0e62b6c7011911130d54bb1a6, 0x80400880901600c31075bed81f010a01f4032f3debb30070eb8fc6f25488d02a34c3019315866440909a182220a40001700e024088030160540e81f1f520dbae02c0e03010df60ea2584b8a30302949b23a65c09013029]
private def sub_c_0_10 : List Nat := [0x2b60c000003188c684bdf60c40bc00017020044160070060101201503a07f03e02140dd4270971460605286223a0989b23abec1d524b2e0526e88d1cf390e08e2b1a078398adb982b0c7088b5534c3dc322070140a800007, 0x693e418fabe03cedce07c042800611a39ee08b987870a242ae07c05e0c0d3005c423ede78300000440800400646af8607c04282418306aa5d077030000040160170060440391a02a075bae0721e2c0b9329bec31ce4039, 0x4c4d91d5f60eaca4471a33dc2b18e03764c444c88d1004cc9381fb2f0155ac80200000a8080200000c0201000e0cc4b8620ea060d30051563f07f90f202d552b12e8de0dc00009006259160750e018cab83300004008804, 0x5801c0881000800d278155da9b85008e12c7b8561f112e28c6631c14a109acb6f2e65e26187c65e766ae3851200dc0001705800c0580902001303e021400540e81f0480a976a6e9077c2fd030736dd6c083312e28c52862, 0xe00c0b815c0edd40e81f0480080e03312e06052829474cb80100000601c0a81d03e090152ed4dd20ef85fa0603e879e07c04282c0b9b0040dc55b6e9480080000bb720147803706e000018370ea1883189736c0501b800, 0xc44056f3debb317a87e37923409c0902d14027f10bf67fa698600f0634c98949df19c724e193b05000001833146475248970c41d6fb00215d823110ef3b20a013827000010018331464752482e03662c12000bce1a80f800, 0x15d823110280d43f014827736d54e79a605e0a00000306625c310a00521b01506805200001833146475248970c57d80c0c63920a80000300e0443adf62f5224ad9c8052000038100160440183312e1883adf603000857608, 0x643f2f92164f2b8ec59cebff58918dc85d21ed6dbbaaeb6105202700001c01828bee0cc0c00215d8201539bbce0b47e02704e0001b5e7b303f1bc98105a0000801100800c8d1cf6aa0bcd302a00001c020110060cc0c002, 0x3026eaf5d98bd477d371a35630be54c7d7da509e88f00ef52a7d9503c1200168000080440380300a62c55e212b63f0e41817ec6eaf582800001c0183303000857622c108740a828bf97df003845da9baf85fa04e0484f0ab, 0x6625c5181814a1888e826bec924120270506986031a66673c7e02d10e260c095b4137dcdd47146077d1da6e18c35cd1cbb04e0001600902e01c0580301a044198970c57d80c0a304c0a0d331a39e30199b1543a3f043898, 0x588b040ae03e0eafbb8e00c2e09997f11e7f8e1a3814626310e0325f0b0538e42351c40300000e01001802c458205701f04f291b7207024119ac8560420942702700002c0b80901a01c0880300588b040ae03e0e90e815, 0x7d20647739b3f41d00c800006049b282500001c0200302a09ce997b02600857608c4419c032403034f8ff2fe3c37f01407f0ea0944b3ef12f8843b1840b4018000610b80a00001701a00c0801100e09c338153a65ec83813, 0x1460980c1d34dd7c0bd8282667f97edc8276738e4d582e088050184050000018a304c0a17f0a00c00a0000070077f0b85fa3c20a0000110200240180400588b040ae03e0541390702601812b6e858468e9a6e12c6c462075, 0x49207c1d0607367240dc7105a000080110060345182612e2940a8273a69b883802c458205701f074dba1611a051800c282d16a5557f23b3a04cd185714700a000007007294fcc7e05a0000881000e00c021076dd0b08d621, 0x1253acaa8190000400880301a054139d32f641c09802c458205701f07401812b6ec430b05391a03225c518280c4476fbb8e4924cc168a0a7d80c180e425e5401a0b739c018000030ea9baf810a20a4ec1800000601c5191d, 0x480604a2d3e3fc07c0001002201c018126dc0cc5191d49225c310753a69baf811a0331c48506d2764cce48280000440802c02e00c8d033146475249d34dd7c08381303e874ec92e62acc0d31a33b50bef42708f8fb5e88d4, 0x63409c09b9b0ce054e9a6ebe05ec1d21d2666acff04d3868e301d5a8e22d8b502d00004401b8e28a900140000200100880300c0cc4b862bec00b1160815c0900a8273a65ec8381f07404b108a7050f39bd37934c4f833b1a, 0x7a38227381d0040000801700601c0a802c458205702702641cbd9d300c0cc120970c57d80f82a6bce6cd331a0504ccd588f05a70db70198e20080000b0120340380300c0cc4b80215d8231102403e0a9af0c066418afb1a6, 0xa0505481800c4ccd59fe3866a80300001a02c018070042a6c138e050900179e134d298030000160340481102e0100180702a008788a91460144b1cb36231019b6ec421d4f60620c6333079573f005994b3a2968060818b, 0x3b2514dd8b50320000880b01a01c010034dc06af80daa98014a29e11520be531a602a0000581100e00ec126ebe00180f01a173530da0da28a7857f01400a0bc4b9a60ec018000100160340180200e19ec11072f6075d31b4, 0x1a00c038021b42b4028120282a44b8a30301888e875492064f0d4cae42d5dedf038644ead84b5cc856fec6935eebc0d81f0000340580405805c0801100401c01814146475248970c57d8028a9025298171a66f6c558d11a, 0x34c42e5302400000c058970c41d6fb01803e3885d81f0000340100705805c0580401200c54ca63546998ab26290450a901f0000100180b02a07e64024024064f0d4c38eef45dd4d02a0000102c02e2cc4614862a0900000b, 0x28060028a9025298d502e34cbc1bdbaf62a59079196064000018e23920b40000d00802c0180200e01454812a9871ef828d0802ed7e9aa04e0000580d0080b00b80300e0080acc8034090028120282a40fb592904bd8aa19, 0x3e0180000d0080b00b81002202c010070060180981e368054120da15a0140901415225c518180c447413df60ea92416ca63540c8171a65e05cdbdb1564c44d5791a3b2452f81bb2cc9801200001a02c0380305805c02002, 0x2202c0180902001c0100402828c8ea4912e1883adf604c54c028a9024c558d32639e344dd3322f0dfcd401b3b2dec0f8000200340200901600c01007026018121072f674c0eba636801409014152abca90181766a80c9fe, 0x1464752482603025ca98051520480f9a685c468dd2ed4dd7c077024036764973af65f1a4794b37658a0870c3440006af24400200000c1d0020000680b00e00c0200202825c310752a6014548120471bc1f82400003416017, 0x16008020051520480d9d96f609c0000b0040b00b80d022040038030080040a0a323a9244b8620eb7d8130182a60145481225ec5597a09456720809ba15e734c09784dc3f07711b7a407c0000d0160100880700404001814, 0x3022bc7e469046ec82987f49e08c000048d28d8550c197c08c0000d0160080200300a2a40937b85c0b80f80001a02c0801100e0080200302828c8ea4912e1883a8051520480081f04e08c120982344a9bd82e0020000180d, 0x2a60505181823a9240081f2340900d9d962acc0d302375f1a659bb250214110515be03b8be0f2236114b9c530020000680b0080440800700400c0a0970c41d40f91a0484b8808a323a924ecb2f036098a99ba03001454812, 0x6f73103600c0000340480b0200440100400601802812152004051b42b0644060c00460908d1cf6f60f0101ec0140000381c1ef1bd40a82190090000100040109737b04006c1180001a02c0801105805c0180200801454812, 0x3b2404978f61fe0800000300405c04df006628c8ea49c42db855dfd9645f65c8c1b2e68df63334889853cd4aaa2bb0078000200440681701200c020021660cc5191d49225c315f66dc2ac8d1cf39071407a096664bc20977, 0x6fe0d40500001a024018070080080300a6dc080788a312c6c4199ec254330da1b5b020180000700800808003014db85580699b290198971460603111d04c3f03aa4911c2b0a98bf0191bcdd01b302ebc3686c08003c0412e, 0x156310d8e16014368460734dc2cef821136662c760356bcdfc3a17f3609b40500001202c1601701a01c0300400400f0312f1e228c4b1ec1981d43160f66849cb916b17a2a402e216dc2ac199b125539c429b37a2e62080ec, 0x189818978da1181cd3701a166844d9c3b79d7a138628564fb06a47316a555299d02675c54b00a0000b00481102e0340580600800801e0625e3c4518963d83303a862c1ecd0939cb0c67e0ab816674ca4d09722d62f454805, 0x120b00380200c010018f115228c028963620cc55b6e0ea188b900a25539c429b3730dfcc58350440280002c02e0240681102002c010040060288d0f114672c4b0750c67e0ab8623d83300b33ac1eca4d0972152017108ab, 0x4e0a9d7b333367304c0b43357dc9a9a349f80eff909bd675d58a5b056bf23cc7a8e0081518e8c4f3aac08225f35f81000069aa90110000c32481000000e0b00180a00c25c4b0330ea07252172042db8d98250380000580d, 0x460000380a0220080200602000c16017016dba5262112c0607e5ebb317a9fec361543048d43b952fd8920d534cc55931642049e6a882200002c0b809004028030070061d44b0a323a9240c0fc04d7d8028120ac3bc170c0, 0x19581dbab2621e08c000070160340200201405c030030381883a896146475248181f809afb0a599a081b74a404408cdd0ff202c99159a601c3f5979ca65276420b5e0da16818023000040088040040280191a39e728179a6, 0x49208d8e0e652273c7b024040db8114a43746041502e75e16b000290620700002c02200c0200201401803b1c1cc73cdd6213941e8ec9b28de3ede8aa38220a80000312c6506537564c364120000060703107512d7d811994, 0x2e01c018210ea2584b8a534c038773294dc128441760460000100415779c7911b2e6f48110000580440180714647524826156c707329139e3d8d40270400001601100e008050060073340e062bec1d44b0a3030474130fc, 0x60b00e02132981dba82321e5c81007512c0700002c02e04403803156c546202f14673c8e9a849209c1180000c0280182c02e044038ab00b08ef38250437d83a8961464752482004408d8ab1a04e73e378210000280580d, 0x40f01d0180000080301400803d822fe6acb30185fa70cd500800001c020020140400181c2a60045986f37e2adcc03312e28c0c06223a0987e075492030dd46f30206dd786d0d8100078083b24b8979011ec3fc00800, 0x23441ccd9a227c1fc0e8000200440500201e0180200100e00c518260260140901f34c46a584a650206e59825964814c206527c1fcfc81c00002c018011763886c81b00002c010100060046d08c166068838130000040980f, 0x60280881000800883c362349baf801e040dfc3686c2760800000f00200c0f0a304c19d205f746e2e0711c30400000180105a7840f00001e010088100040280300100601409025b049baf80ee3f4fe83a07c3337a1bdc3b, 0x386ee388201402d536b7f2fe070000618ea0800008d1d407000003026050098000180700d1940340000581002200c02001004028030071460980c01dc423684601a20f0d88d0203545c0501846fe1966848c96406800001, 0x12c1d4319f845855c311ec1980599d1a12fe94dc724002c0000482c02e0300580d0220400300701401001001006068b5a4225e04cca01d1b41ce1b11a12c7b0660750c583d9a1272e4ca4071cb0c67e11615702cce8d09b1, 0x5e7e0e781862a6a8b80a06feebcb284132929807000006008050070080040580c01a05c1601a2d62592107525e188b960f6520380999403a368460734dd7c00e0166fe080a55733920340006112208000009022004019cb, 0x1c5145a81386cdfcec86d376038000100060040580c00c03c8387302a368ca0250260000080301a3100701e1c470c205f02164ece980e0000b00880b01205c0200300c0400080c00e0280100d18825c315f60eac9868b33, 0x1a0000700500a00006c6902c000068ab01c000008030140080380d1880600758202c6acb32fd3866a80680002200c0080eb049baf800d05e5141454c2f605800017058044008030080080380a01a3105191d4920bce7b15, 0x1c00c09011000060088102340400000c01c07c0c00001a030ca00c0000200780e00c09406800006006c126ebe0020069e1481531c717b010000070160040280380c0020340880300a022c126e033340ca0b50445147702f, 0xe3440780001c04007b2601e000078030ea03c0000f0077d80800001e00c3100f00001c0189701e0000300701a06c0700001800c0701400e0000280201403003ca600c0000300300a0b8028000200440300801ee6c03000, 0x80040197b002000028080180040a80400003c0480b0040100300c8c600800005010018098060000380b82c62a0180000b00c004038031c401400002502008000050180080b00a96600800006016034018bb0160000780b, 0x2]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 11 11 2047 63 3586 83 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
