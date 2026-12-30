import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true), (71, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 183072) = true := by decide
private def sub_pt_0 : List Nat := [0x630630004b0630002b0630001b063, 0x39063000650630004d0630002d063, 0x7c5630006d5630006906300059063, 0x1805a08b0007c663000766630006d663, 0x1805a18b1001b18b1002718b1001718b, 0xc02728b0c01728b0c00f28b1c01718b, 0x1c03528b1c02d28b0c02d28b0c01b28b, 0x1803638b1802b38b1802738b1000f38b, 0x496710005d4710004947101402748b, 0x5d87100051871000498710005d6710, 0x49c710005da7100049a7100041a710, 0x5de7100051e710005dc7100051c710, 0x5a4710005e071000520710004a0710, 0x568710005e67100056671000526710, 0x496810005d481000494810005aa710, 0x4d8810004988100041881000516810, 0x51a8100049a810005d881000518810, 0x4a08100049e8100051c810005da810, 0x5a4810005e081000520810004e0810, 0x568810005e68100056681000526810, 0x5d49100051491000494910005aa810, 0x5d6910005969100051691000496910, 0x4da910005d89100059891000498910, 0x49e9100059c9100051c9100049c910, 0x5e0910005a0910004a0910005de910, 0x5e69100056691000526910005a4910, 0x4daa100049aa10005aa91000568910, 0x526a10005a4a10005dea10005daa10, 0x55cb100051cb100049cb10005e6a10, 0x5a4b10005a0b1000520b10004a0b10, 0x5aab1000568b10005e6b1000526b10, 0x4a0c10005dec100051ec100049ec10, 0x526c10005a4c10005e0c1000520c10, 0x49cd10005aac1000568c10005e6c10, 0x526d10005a4d1000520d10004a0d10, 0x51ee100049ee10005e6d1000566d10, 0x5e6e1000526e10005a4e10005dee10, 0x5e6f1000526f10005a4f1000568e10, 0x5ab010005e701000527010005a5010, 0x554618005146180049461800569310, 0x516618004966180045661800594618, 0x4d8618004986180045861800596618, 0x45a618005986180055861800518618, 0x45c6180059a6180051a6180049a618, 0x45e6180059c6180051c6180049c618, 0x4606180059e6180051e6180049e618, 0x5e2618005a06180056061800520618, 0x5e66180056661800526618005a4618, 0x51481800494818005aa61800568618, 0x4588180059681800456818005d4818, 0x49a8180045a8180059881800498818, 0x51c8180049c8180045c818004da818, 0x5e0818004a0818004608180045e818, 0x56681800526818005a4818005e2818, 0x494918005aa81800568818005e6818, 0x4d6918004969180045691800594918, 0x4da9180045a918005d891800458918, 0x45e9180059c9180049c9180045c918, 0x5a4918005e2918004609180059e918, 0x568918005e69180056691800526918, 0x51aa180049aa180045aa18005aa918, 0x5a4a180059ea180055ea180051ea18, 0x5aaa18005e6a1800566a1800526a18, 0x59cb180051cb180049cb180045cb18, 0x5a4b18005a0b1800520b1800460b18, 0x568b18005e6b1800566b1800526b18, 0x51ec180049ec180045ec18005aab18, 0x5a0c1800520c1800460c18005dec18, 0x5e6c1800526c18005a4c18005e0c18, 0x49cd180045cd18005aac1800568c18, 0x526d18005a4d1800520d1800460d18, 0x49ee180045ee18005aad1800568d18, 0x568e18005a4e180059ee180051ee18, 0x568f1800526f18005a4f18005aae18, 0x5ab01800569018005a5018005aaf18, 0x456520004d45200049452000569318, 0x518520004985200045852000496520, 0x45c5200049a5200045a52000598520, 0x49e5200045e5200055c5200049c520, 0x5a052000520520004a052000460520, 0x56852000526520005a4520005e2520, 0x5d47200051472000494720005aa520, 0x516720004d67200049672000456720, 0x5187200049872000458720005d6720, 0x45c7200051a7200049a7200045a720, 0x49e7200059c7200051c7200049c720, 0x520720004a0720004607200051e720, 0x526720005a4720005e2720005a0720, 0x5aa72000568720005e672000566720, 0x456920005549200049492000454920, 0x45892000596920004d692000496920, 0x45a920005989200055892000498920, 0x45e9200049c9200045c9200049a920, 0x560920004a0920004609200049e920, 0x56692000526920005a4920005e2920, 0x45aa20005aa92000568920005e6920, 0x45ea200055aa200051aa200049aa20, 0x5dea200055ea200051ea200049ea20, 0x5e6a2000526a20005a4a20005e2a20, 0x49cb200045cb20005aaa2000568a20, 0x560b2000460b200055cb200051cb20, 0x5e6b2000526b20005a4b20005e2b20, 0x49ec200045ec20005aab2000568b20, 0x520c20004a0c2000460c200051ec20, 0x5a4c20005e2c20005a0c2000560c20, 0x45cd20005aac2000568c2000526c20, 0x4a0d2000460d200059cd200049cd20, 0x526d20005a4d20005e2d2000520d20, 0x49ee200045ee20005aad2000568d20, 0x5a4e20005e2e200059ee200051ee20, 0x5e2f20005aae2000568e2000526e20, 0x5a502000568f2000526f20005a4f20, 0x569320005ab0200056902000527020, 0x456628005146280049462800454628, 0x498628004586280051662800496628, 0x49c6280045c6280045a62800518628, 0x49e6280045e6280051c628004dc628, 0x5a4628005e26280052062800460628, 0x568628005e66280056662800526628, 0x5148280049482800454828005aa628, 0x45882800516828004d682800456828, 0x45a82800518828004d882800498828, 0x45e8280045c8280051a8280049a828, 0x4608280051e828004de8280049e828, 0x526828005a4828005e2828004e0828, 0x5aa82800568828005e682800566828, 0x51aa28004daa280049aa280045aa28, 0x51ea28004dea280049ea280045ea28, 0x568a2800526a28005a4a28005e2a28, 0x4dcb280049cb280045cb28005aaa28, 0x5e2b2800520b2800460b280051cb28, 0x5aab2800568b2800526b28005a4b28, 0x51ec28004dec280049ec280045ec28, 0x520c28004e0c28004a0c2800460c28, 0x526c28005a4c28005e2c28005a0c28, 0x49cd280045cd28005aac2800568c28, 0x520d28004a0d2800460d280051cd28, 0x526d28005a4d28005e2d28005a0d28, 0x5e2e280051ee280049ee280045ee28, 0x5aae2800568e2800526e28005a4e28, 0x5e302800526f28005a4f28005e2f28, 0x5693280056902800527028005a5028, 0x5d4730005547300051473000494730, 0x596730005167300049673000456730, 0x5d87300059873000518730005d6730, 0x45c730005da7300049a7300045a730, 0x51e7300049e7300051c7300049c730, 0x5e2730005a07300052073000460730, 0x5e67300056673000526730005a4730, 0x51aa300049aa30005aa73000568730, 0x55ea300049ea30005daa300055aa30, 0x526a30005a4a30005e2a30005dea30, 0x460b300045cb30005aaa30005e6a30, 0x526b30005a4b30005e2b3000520b30, 0x5aab3000568b30005e6b3000566b30, 0x460c300059ec300051ec300045ec30, 0x5e6c3000526c30005a4c30005e2c30, 0x460d300051cd300049cd3000568c30, 0x526d30005a4d30005e2d3000520d30, 0x5e2e300049ee300045ee30005e6d30, 0x5a4f30005e2f3000568e30005a4e30, 0x5e3030005aaf3000568f30005e6f30, 0x5ab0300056903000527030005a5030, 0x49ea38005daa380051aa3800569330, 0x566a3800526a38005a4a38005e2a38, 0x520b380059cb3800568a38005e6a38, 0x566b3800526b38005a4b38005e2b38, 0x45ec38005aab3800568b38005e6b38, 0x520c38004a0c38005dec380059ec38, 0x5a4c38005e2c38005a0c3800560c38, 0x5aac3800568c38005e6c3800526c38, 0x59cd380051cd380049cd380045cd38, 0x5a4d38005e2d38005e0d38005a0d38, 0x49ee3800568d38005e6d3800526d38, 0x5a4e38005e2e380059ee380051ee38, 0x5a4f38005e2f38005aae3800568e38, 0x5e3038005aaf3800568f38005e6f38, 0x569338005ab03800569038005a5038, 0x5dea400049ea40005daa400049aa40, 0x566a4000526a40005a4a40005e2a40, 0x4a0b4000460b400045cb40005e6a40, 0x5e6b4000526b40005a4b40005e2b40, 0x51ec400049ec400045ec4000568b40, 0x5e2c40004a0c4000460c40005dec40, 0x568c40005e6c4000526c40005a4c40, 0x5e2d4000460d40004dcd400045cd40, 0x568d40005e6d4000526d40005a4d40, 0x5a4e40005e2e400059ee400045ee40, 0x568e40005e6e4000566e4000526e40, 0x5e6f4000526f40005a4f40005e2f40, 0x527040005a5040005e304000568f40, 0x51aa480049aa480056934000569040, 0x5dea480049ea480045ea48005daa48, 0x5e6a4800566a48005a4a48005e2a48, 0x460b480049cb480045cb48005aaa48, 0x5a4b48005e2b4800560b48004a0b48, 0x5aab4800568b48005e6b4800566b48, 0x5e2c48004a0c4800460c480045ec48, 0x45cd48005aac48005e6c48005a4c48, 0x4a0d4800460d480055cd480049cd48, 0x526d48005a4d48005e2d4800560d48, 0x5e2e480055ee480049ee480045ee48, 0x5e2f48005aae48005e6e48005a4e48, 0x5a5048005e3048005aaf48005a4f48, 0x5a4d50005e2d5000569348005ab048, 0x568d50005e6d5000566d5000526d50, 0x526f50005a4f50005e2f50005aad50, 0x5aaf5000568f50005e6f5000566f50, 0x526e58005a4e58005e2e5800569350, 0x5aae5800568e58005e6e5800566e58, 0x56705800527058005a5058005e3058, 0x569358005ab05800569058005e7058, 0x566f6000526f60005a4f60005e2f60, 0x5e3060005aaf6000568f60005e6f60, 0x5e70600056706000527060005a5060, 0x5e2e6800569360005ab06000569060, 0x5e6e6800566e6800526e68005a4e68, 0x5a5068005e3068005aae6800568e68, 0x569068005e70680056706800527068, 0x5a4f70005e2f7000569368005ab068, 0x568f70005e6f7000566f7000526f70, 0x5693800056937800569370005aaf70, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010a94620109946201, 0xb4462010ac462010a44620109c46201, 0xa988201099882010bd862010bd46201, 0xbd482010bd082010b9882010b188201, 0xbd8a2010bd4a2010bd0a2010bd88201, 0xb44c2010ac4c2010a44c20109c4c201, 0xb4e22010bd8c2010bd4c2010bd0c201, 0xbd083010bc8830109c883010b522201, 0xa1ca301099ca3010bd883010bd48301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd4a3010bd0a3010b4ca3010bc8a301, 0x9c8e3010b44e3010ac4e3010bd8a301, 0xbd8e3010bd0e3010b4ce3010ac8e301, 0xb4e23010aca23010a4a230109ca2301, 0xbda83010bd643010bd243010b522301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd4c4010bd0c4010b4cc4010bc8c401, 0xbc904010ac9040109c904010bd8c401, 0xbd244010bd904010bd504010b4d0401, 0xa24e50109a4e5010bda84010bd64401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd0e5010b4ce5010bc8e5010ac8e501, 0xbc925010ac925010bd8e5010bd4e501, 0xbd525010bd125010b5125010b4d2501, 0xbda85010bd645010bd245010bd92501, 0xaa506010a25060109a5060109250601, 0x9c906010b4506010ba506010b250601, 0xbd106010b5106010b4d06010ac90601, 0xb4526010a4526010bd906010bd50601, 0xb4d26010bc926010ac9260109c92601, 0xbd926010bd526010bd126010b512601, 0xb4e26010aca26010a4a260109ca2601, 0xbda86010bd646010bd246010b522601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xbd107010b5107010b4d07010ac90701, 0x9c9270109c527010bd907010bd50701, 0xb5127010b4d27010ac927010a492701, 0xaca27010a4a270109ca27010bd92701, 0xbd647010bd247010b5227010b4e2701, 0xac9280109c928010b4528010bda8701, 0xbd528010bd128010b5128010b4d2801, 0xaca28010a4a280109ca28010bd92801, 0xbd648010bd248010b5228010b4e2801, 0xaca29010a4a290109ca29010bda8801, 0xbd649010bd249010b5229010b4e2901, 0x72883110628831105a883110bda8901, 0x7ac831106ac8311062c831108288311, 0x838831107b483110730831106b08311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x83ca3110838a3110730a31106b0a311, 0xaad431109ad431108ad4311062d4311, 0x839431108b14311073143110b2d4311, 0x8c143110b3943110a39431108b94311, 0xb31631106b163110b41431109c14311, 0x8bd63110b35631108b5631107b56311, 0x8bda31108b9831108b583110b3d6311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x83cc4110838c41107b4c4110730c411, 0xb2d44110aad441109ad4411062d4411, 0xb31441109b14411073144110bad4411, 0xac1441109c144110a39441108394411, 0xbb164110b31641106b164110b414411, 0xb3d64110b3564110ab5641107b56411, 0xb39841109b984110b3584110ab58411, 0xb41c4110b3da4110abda41109bda411, 0x73145110b2d45110aad4511062d4511, 0xab94511083945110b3145110ab14511, 0xb4145110ac1451109c145110b394511, 0x7b565110b3165110ab1651106b16511, 0xabd65110bb565110b3565110ab56511, 0xb3585110ab5851109b585110b3d6511, 0xabda5110b3985110ab9851109b98511, 0x9c1e5110b41c5110ac1c5110b3da511, 0x8ad4611062d46110b41e5110ac1e511, 0x8394611073146110b2d46110aad4611, 0x7b5661106b166110ac146110b394611, 0xabd661108bd66110ab566110a356611, 0xab9861109b986110ab586110b3d6611, 0xac1e6110ac1c61109c1c6110abda611, 0x73144190bad441909ad4419062d4419, 0x9c144190bb9441909b9441909b14419, 0xbb1641909b1641906b164190bc14419, 0x9bd64190bb5641909b5641907b56419, 0x9b984190bb5841909b584190bbd6419, 0x9c1c4190bbda41909bda4190bb98419, 0x5a8e5190bc1e41909c1e4190bc1c419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0xac0e519083ce5190838e51907b4e519, 0xbb94519083945190bad4519062d4519, 0x7b565190bb1651906b165190bc14519, 0xbb985190bb585190bbd65190bb56519, 0x62d47190bc1e5190bc1c5190bbda519, 0x9b14719073147190aad471909ad4719, 0xac1471909c1471909b9471908394719, 0x7b567190a31671909b1671906b16719, 0x9b587190a3d671909bd671909b56719, 0xabda71909bda71909b987190ab58719, 0x629062105a9062109c1e71909c1c719, 0x6ad0621062d06210829062107290621, 0x7b506210731062106b1062107ad0621, 0xa2d4621062d4621083d062108390621, 0xbc1462109c1462109b9462107314621, 0x7b566210bb1662109b1662106b16621, 0xa3d662109bd66210bb5662109356621, 0x9b9862109b58621093586210bd56621, 0xbc1c62109c1c62109bda6210bb98621, 0xaad48210a2d4821062d482109c1e621, 0x83948210ab14821073148210bad4821, 0x6b168210ac1482109c148210bb94821, 0xbb568210ab5682107b568210bb16821, 0x9b988210ab5882109b5882109bd6821, 0xabda82109bda8210bb988210ab98821, 0x9c1e8210bc1c82109c1c8210ac9a821, 0x72927290629272905a927290bc1e821, 0x7ad272906ad2729062d272908292729, 0x839272907b527290731272906b12729, 0xb2d47290aad4729062d4729083d2729, 0xac147290ab947290839472907314729, 0xbb5672907b5672909b1672906b16729, 0xb3587290ab5872909b5872909bd6729, 0xb3da7290abda72909bda7290ab98729, 0xaad4929062d49290bc1e7290ac1e729, 0x83949290b314929073149290b2d4929, 0xbb1692906b169290b4149290b394929, 0x9bd69290b3569290ab5692907b56929, 0xbb589290b3589290ab589290abd6929, 0xac1c9290bbda9290b3da9290bb98929, 0xbc1e9290b41e92909c1e9290bc1c929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0x73148310b2d48310aad4831062d4831, 0xb4148310b394831083948310ab14831, 0xb35683107b568310b31683106b16831, 0xab988310b3588310b3d68310abd6831, 0x9ad4931062d49310ac1e8310abda831, 0x73149310b2d49310aad49310a2d4931, 0xac1493109c14931083949310a314931, 0x7b5693109b169310931693106b16931, 0x9bd69310b3569310ab5693109b56931, 0xab5893109b589310b3d69310a3d6931, 0xb3da93109bda93109b9893109398931, 0x9c9e9310ac1e93109c1e93109c1c931, 0x8292839072928390629283905a92839, 0x6b1283907ad283906ad2839062d2839, 0x83d28390839283907b5283907312839, 0x73148390b2d48390aad4839062d4839, 0xb4148390ab94839083948390ab14839, 0xabd68390ab5683907b5683906b16839, 0x9b988390ab5883909b588390b516839, 0xac1e8390abda83909bda8390ab98839, 0x9b149390731493909ad4939062d4939, 0x9b1693906b169390ac1493908394939, 0xa3d693909bd693907b569390a316939, 0xa3da93909bda9390b3589390a358939, 0xaad4941062d494109c1e93909c1c939, 0xac149410a4149410a31494107314941, 0xab5694107b569410a31694106b16941, 0xa3589410abd69410a3d694109bd6941, 0xa41c9410bb989410bb589410ab58941, 0xbc1e9410a41e94109c1e9410bc1c941, 0x59082000510820004908200039082, 0x538820004b8820006908200061082, 0x6508200064882000638820005b882, 0x3a1020006e0820006d8820006d082, 0x621020005a102000521020004a102, 0x5b902000539020004b9020006a102, 0x6d102000651020006490200063902, 0x4b2020003b2020006e1020006d902, 0x6b202000632020005b20200053202, 0x63a020005ba0200053a020004ba02, 0x6e2020006da020006d20200064a02, 0x63b020005bb0200053b020004bb02, 0x6db020006d3020006530200064b02, 0x6e5020006538200064b820006e302, 0x5990a0005190a0004990a0004190a, 0x4c10a0004b90a0006990a0006190a, 0x6490a0006c10a0005c10a0005410a, 0x6e10a0006d90a0006d10a0006510a, 0x5a98a0005298a0004a98a0004298a, 0x5398a0004b98a0006a98a0006298a, 0x5418a0004c18a0006398a0005b98a, 0x6518a0006498a0006c18a0005c18a, 0x4ba8a0006e18a0006d98a0006d18a, 0x4c28a00063a8a0005ba8a00053a8a, 0x64a8a0006c28a0005c28a0005428a, 0x4c38a0006e28a0006da8a0006d28a, 0x6538a00064b8a0005c38a0005438a, 0x4b9920006e50a0006dc0a0006d40a, 0x4c192000639920005b99200053992, 0x649920006c1920005c19200054192, 0x6e1920006d9920006d19200065192, 0x5c2120004c21200063a120005ba12, 0x6d2120006521200064a120006c212, 0x543920004c3920006e2120006da12, 0x6d4120006539200064b920005c392, 0x5ba9a0004ba9a0006e5120006dc12, 0x5c29a0005429a0004c29a00063a9a, 0x6d29a0006529a00064a9a0006c29a, 0x5439a0004c39a0006e29a0006da9a, 0x6d41a0006539a00064b9a0005c39a, 0x5c3220004c3220006e51a0006dc1a, 0x6d3220006532200064b220006c322, 0x543a20004c3a20006e3220006db22, 0x6d422000653a200064ba20005c3a2, 0x53b2a0004bb2a0006e5220006dc22, 0x5432a0004c32a00063b2a0005bb2a, 0x6532a00064b2a0006c32a0005c32a, 0x4c3aa0006e32a0006db2a0006d32a, 0x653aa00064baa0005c3aa000543aa, 0x4c3b20006e52a0006dc2a0006d42a, 0x653b200064bb20005c3b2000543b2, 0xc0006e5320006dc320006d432, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x124000000c4000000b40000009c, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x78400000204000001f4000001dc, 0x7bc000007ac000007a400000794, 0x8b4000008ac000008a400000894, 0x8e4000008dc000008cc000008bc, 0x9cc000009c4000009b4000009a4, 0xa0c000009fc000009e4000009dc, 0xa5400000a4400000a2c00000a1c, 0xa8400000a7400000a6c00000a5c, 0xadc00000ac400000abc00000ab4, 0xde400000cdc00000cd400000aec, 0xe2400000e0c00000df400000dec, 0xe7c00000e6c00000e5c00000e3c, 0xf3400000f1c00000f0400000ef4, 0xf9c00000f7c00000f6400000f4c, 0xffc00000ff400000fbc00000fac, 0x101c000010140000100c00001004, 0x103c000010340000102c00001024, 0x105c000010540000104c00001044, 0x10a40000108c0000108400001074, 0x10d4000010c4000010bc000010b4, 0x111c0000110c000010e4000010dc, 0x114c0000113c0000113400001124, 0x43d000001cd0000116400001154, 0x23d000000f5000000ee]
private def sub_c_0_0 : List Nat := [0x3b13b23b312d3b100075a0926c100075a75806f6c000073773900173c73d0010006bf6c06c13766bf0006af6b36dc6de0006af6b26dc6dd0007583346dc0006b06af64b64a6443686b36b23356b10006dc6dd6de3786b00006af6b06b136e6af, 0x42b42c2fe3fe0003fd3940bd3940007593943940003fd3fe3ff28d3fd0007593843840006f375c09d75d00075939975c0007593986f300075b7576f36f200075b7576f26f10007596f16f00007596f03b30007593833830003b43b512d3b2000, 0x3946f375c3ff42b3d375e2503ea38a04f75f76000075939839903706640675f0004374390ec75e00015e1793d342c00075717917900075715e15e00014142a42b00075b1f21d73be42a00075b7571411410003fe0d642d42e04d3ff00042a, 0x3ff39442b76175d0354217653e62533881611643897660bd0db0d63ed7670003cb3c904f76600042141f76475c04f04d41076500075a03476400004d04f43142f0d67630000372504063be04f76200075d39038f38d76100075d38d38c14538d, 0x3837603aa3ab03976a0003fe76742d42e0d776900075a04c7670003b36f06f16f23b16f375c75d3843943ff3836f442b6f56f76f942c7607610687627634060357674213d841f3d976815f3893ce0c21443887600003cd3cc1447680006f375c, 0x6a3833b20f177000075b1f21f200040240328d76f0000d70d943142f76776e00076a3b53b476014142c76b43476c76d0000ed0ef43743943376c0003b14324350ec43338443400075a06543300043243343433243200014115e3a376b0003b2, 0x4594590007580f87730003b23837603b43b576976d76c76e3e60c00be3be3c376f4041f27713c47721443e33a11d80393a27710003e23e41d87720003b47603b576c76e3e60c00be4044063b22533a11da1dd3dd3a2433770764416771000760, 0x3ba0be39205077976403977a3a14081441450693de77b00043317f41677a00041240e2547790007593923920003b27777780003a877639d77700039e3a91457760003b16bf6c16c07731234597750006bf6c16c03b1771773123459774000759, 0x76d7783b43b53b239e37c76939d3831f242b77b77d3fd1b80be40177e2817740006c018a25f46b77e00075825f25f00075818a18a00039177c3e604e0d743043176777d0000680ed43743943377c0007593913910003be3cc3c81c47674310d7, 0x77577f7806e914142a71f00077577f7806e76e87217226e972072371d71f6e900075971d71d00075b75772072000075972272200075b72172100075b6e86e800075b6e76e700075b6e67800007576e577f0007576e47750006bf6c1774775, 0x7100001620372543877830003803a303778200075b70e70e00041a41d76478100075970d70d0006bf3a371f3b17606c06c13b07731234597230003a371f7601413b23b039d7223b00007207647214207220001641633ce72100042141f764720, 0x77f78071f6e976b3a338070d71d78170e71e78278316271038737971276f78471371571671771871976471a41e2524040bd1d83a978500075a71971900075a7187180007577177170007597157150003b73b612d78400075b712712000757710, 0x75775b6e46e56e60d50bc3ea78f00071f3a33d30eb78e0001427881d83cd3c11c478c37978d00003778b78c00075a25078a41a03478b00041e41d03778978a0002543871607890003ce3cc1427880003e33e223878700037d39f037786000775, 0x7926eb6ea79300077577f78071f6e970d71d78170e71e71078e71279071337c78271571671771876471971a71b7913cc78871c3d243379200041e78a16040438725279100077577f7806e90d578f0bc0eb3be72415e725790000759724724000, 0x43217d43343579800017943243379643538f17d0683797970003d90393ae4212c87960006e978f0eb0ef43243543379500077577f7806e90d50bc3be79400077477577f7806e76e871f6e97237853803b877739e3a912d78678714278d39b6ec, 0x79b41276403942079c00076705143079b00077477577f78071f6e97930d579079479578f0bc78e79779843243343543679906833239538e79a7930001dc3963e80511f743179a00043543606679900077577f7806e90d57950bc0eb3793be, 0x6f56f80006f46f66f86f60003b36f079f0006f94223fe76779e0004326f942243342200075972d72d00075b70870800077577f78071f6e90d579078f0bc78e79843243343543679906833239538e79d79a79d00071f6e938038f7900d579c79d, 0x73473400075a72b72b00075773273200075972a72a00075b73173100075772972900075b73073000075772f72f00075772772700075970570500043243343643579e3b179f6f16f26f66f83fd7a00bd3b43b50ed6f60004323f44337a00006f7, 0x377a378b39938909d0c23887a500075975a3983791c47a325078b78a16003441b7a40003c43c50c27a30004326ec72c0657a20007597360654354367a139839906606500075a03404c4097a100075a06517a0ec37b06500075a735735000759, 0xc27aa7060001640393887aa0003ce39e37c3797a41c439d7a40007244327254333e94364353320db7a83e80c17a90004044012507a800037c7881427a739e7a70001427a40377a51c47660db1f37a63893c578b7a70001d80c23ed7a6000759, 0x43142f7677ab00015e2503be7a200070872472d4324334354363326f67756e971f79470672572672e77f37c3a370572772f6e77287306e87297316ea72a7326eb72b7337347357a23b73b63a539b7847867a73e43d23e13a92380687a93d17a4, 0x17f7b13d23e37887af00014517f3d27b100039d3ca0da7b00003803be7ac39c3ce7a27810377ab3d14087af1f739d3e41457af0007ab7a20da7813ca7ae7af0003e84082531613877ae00042141e2507ad00025078b78a78c78976441b7ac000, 0x7187643d27917887910003e97672507a83c50c11427b33d27b40007647aa40d7b30000370687817627b20003e13e00f17b100079d78570671f38077577f7806e97a23be7ab70d7817ac70e3ce39c7107127137157167177187647ad2c87af7b0, 0x7847a73e437c7863a92387b17b23791437a43b67910c27aa3d141c0f02503c33c41d917c3e61f47b442676742600075a3d20347aa3d140d0f00db4267b400071f7943a37a937c77577f7806e93e90db7b470d78170e782710712713715716717, 0x7b50006c16c03cc3ce7881b818a3d242677312343c7b40003b179470678e78477577f78037c71f3b73a539b7a73a97863e42387b17b27a43b67643ac4264330f14167aa2c80c20c141b7a84260007643b171f79470678e77577f7803b73a539b, 0x7b90003806c16c03e33a80f17b47ac7b73cd7a33c41b818a0c13b67b877343c7b70003b63b81237b80003e33a80f17b43806c11c417e7b54397b237978412d0ee1233a71d93dd22d7b67b70006c02027734487b60007582022020003873ba04f, 0x1c43993793870be7ba0ed3d03e71630d73c904c1f840d03441d2503c54020bd0340000be3cf4061f51da0d73e83e717e7ba00075a0683cf4061f504f4303cb04c3990007593983990680377b939e37f1453980003cf4061f504f04d4304310d6, 0x3d27a77bc0007bc14417e3e43df0347bc0003cd7a33d01423e47bc0003e23a51443d07bb0003c41dc4044020bd3d000039d3b714417e3e43df03404c00077637c3981453ce1c41443a70340373793870be2543c54020bd03400075a1453ce144, 0x75833b7c00006d76d83777bf00075823923900078178237d2383d17aa2c841e7be00077312343c7bc0006c16c07b77bc3cc3ce1b818a7bd7b43a577312343c7b70000f117f39d7bd0003807ac04c7bb0f17bc7bc0003807ac7bc42678439b, 0x2a73185ed7c800064863163064735d7c800030f2995cd7c70000016bf3753747bf7c13512bf2f532c7c27c36523437c56616af3617c60002e83222b37c47c50002f52bf32c5d67c40006816823477c30002992d530f5d37c20006db6d97c07c1, 0x3ac17a3f64387be7066e962463300123909f63a3767c66397c87c96d534767a6d60007c93476607cb3663656d46b66b37c56d50006d46d56d63776d40006826607ca3667cb0003703436617ca0006836813437c90003492992d530f7c72d17c8, 0x7c27c20003757bf7c83516527c56af6dc6613433486827cc00067b3433486827c800077479d6bf6c06c17937853ce3cc1b818a7bc3b70fc63b71f3a57b40dd42677577f7807237af7b739c0c13e80db0da40f3807847867883e42383d12c840e, 0x75b1f01f000075a09909900063b3d177479d7237af7857066e96240016bf3757c67bf63a7cc2992d530f7c27c11282c22003486613613666af6b52e83222b35d220000077577f7805b20a21c84ea57820020000075b1c81c80002bf2f532c, 0x1c312c47d0630996e13782c65154ee3761d61f063a5285b759432a0630002d12cf7ab32a0006bf6c06c17bc4263b70db2c840e7840016da7c02f23497cb67b3482f20002c86d36d21c312c47d4e10630996e13782c64ee5151f02f232a5d72f2, 0x630006bf6c06c179377479d7853ce3cc1b818a7bc7844263b739c71f77577f7807237af7b70c13e80da0db40f3807863a57883e42383d12c83ac7b417a3f643c6d646b2491d00fc63b0dd40e7be2503c41d96e96330016da7c07c83496d36d2, 0x5280006d46d77c02f20006bf77471f77577f78079379d7237857af7b739c6c06c13ce3cc1b818a7bc3b70c13a57883e43807847862387be7b417a4384263e80da0db40f43c0fc0dd6d62003d12c83ac3f646b2491d063b2503c46e96332f2063, 0x63b23877479d7237af7857066e90012992d530f7c26d40082f27c06d82335285b71fc6606b53486dc6611fc00063b77577f78000136636511d66163a3480f55b27c60a21c81fc4f81fc0005b25781c87c60006b46b66dc5b70002e83222b35d2, 0x66165c6160f735f21c50c6a14fc1521a40a60c851e2760002e82eb6b27cd0002c82f23512bf6527c56af6dc6b236366029e34834510866150e0f77cc0005b22f235161a6527c53376af6b26dc7c600033c33e61a3516d46d87c05b20007930fc, 0xfc0dd63b6d646b1d02000631fc7c96d563a7c66397cc3732766d47c07cd6d80630006bf7c97cb34735063a33c6396163733533556987cd0006e97c66d57c977577f78071f3512bf6526987c56af6dc2767cd6b36b20f436366029e348345108, 0x6993531152ab5041fc0003493676521d00002a73185ef0dd00077479d7856bf6c06c17933ce3cc1b818a7bc4263b771f77577f7807237af7b739c0c13e80db0da40f3807847863a57883e42383d12c840e3ac7b417a3f64387be7066e962443c, 0x75b1321320001d01fc3732766d267a6d334f1fc0006d47c06d76d83712490007581c61c60006d47c06d87bf2f200863b6246330016bf2490b263a2963416390dd1d01fc3732766d267a6d334f0dd00020067b2760007c03406da2000002c8698, 0x6d50006d47c06d87bf2f200863b77577f7806e96246330016392491fc2a73582e03185571321cb21551f5ef2f36d56bc6bd10e2c64e72f30007575004c91496d500075775b6e46e56e60de0c60a25955ef00075b21521500075b1cb1cb000757, 0x63300161a6521d02e83222b32f32f833e3046395d62491fc2901fc0007582902900006d47c07bf2766d267a6d334f2f30006d47c07bf2f200863b6e96246330010dd46b2391c62f32d06d561a1d033e2766d267a6d334f0dd0002a72e03185ce, 0xc13e80db0da40f3807847867883e42383d12c840e3ac17a3f64387be7066e96246330012f20dd1fc2a73582f335529029e35010861650a33e10e4cb4d11930dd0007571931930006d47c07bf6826607ca3392900006d47c06d87bf2f200863b, 0x6dc6b233763950130429663a4d10007586af3346b26b336230400018a6c03513582002766d319a34f43a6e20771c047d1fc0006bf7c977479d6c06c17937853ce3cc1b818a7bc3b706312563b0fc71f3a57b40e742677577f7807237af7b739c, 0x7862383d14263e80da0db40f7b417a4387066e96247c90dd1fc6823432763516527c56af6dc6b36b266136e3406600dd00062463300129e3501081fc61a6524d17c51d06d51fc00018a6c02002766d319a34f43a6e20771c047d6d50002c86af, 0x7862383d12c83ac3f66d40087c05287bf5b766033933836e2b711d66163a1000b250d46b20e2391c64e41fc00077479d6bf6c06c17937853ce3cc1b818a7bc3b706312563b0fc39c0c172377577f78071f7847af7b73a57883e47be2503c4380, 0x63a50e0b220e46b2391c64e41fc0002006ae3613396b54d100077479d7857060016bf71f77577f7807937237af7b73ce3cc6c06c11b818a7bc3a57b417a4380dd30f6e92d578439c3b70c17883e47be29906312563b0fc4263e80da0db40f380, 0x77577f7807937237af7b73ce3cc6c06c11b818a7bc3a57b417a4380dd30f6e92d578439c3b70c17883e47be29906312563b0fc4263e80da0db40f3807862383d12c83ac3f61fc7c22007c14d15286af6dc6b36b266136e10066037733f1282c2, 0x3807862383d12c840e3ac3f61fc6d57c26d40082f27c05286d87bf5b766033933866163a1003710b263946b2d02391c653b4e41301fc00075775b1301300007c14d15286af6dc6b36b236e66065033f3566176d500077479d7857060016bf71f, 0x63334963b2c82963415016393462496bc6bd12b34c2c65076d500077479d7857060016bf71f77577f7807937237af7b73ce3cc6c06c11b818a7bc3a57b417a4380dd30f6e92d578439c3b70c17883e47be29906312563b0fc4263e80db0da40f, 0x3ac2503c43f67c26d40087c05282396613613396b50080006d47c06d82f200163334963b0fc3d10c13e80da71f10919a6d563a2d03710b263946b33e2391c66474e434e20a2094f558c0ea23900075b20a20a00063a53b3712d06392d0000001, 0x66110919a34f43a6e20771c047d0080001fc77479d7857060016bf71f77577f7807937237af7b73ce3cc6c06c11b818a7bc3a57b417a4380dd30f6e92d578439c3b70c17883e47be29906312563b0e74263e80db0da40f3807862383d12c840e, 0x3a839d3b77bb1441233e422d7b60630006bf77471f77577f78079379d7237857af7b77066e96c16c06330013cc3ce39c1b818a7bc3b73a57840c17887b43e417a7be4382503c406312563b0fc0dd3492992d530f1fc0082006d34d15286af6dc, 0x38078577577f7806e76e86e96c16c01c47b537976f0127923c56ea18e6eb7bc6ec1b84d10003cd7a31b818a7bc2d000075e1fc3c43fb17e2390000e71dc4024040bd1fc0003e03a80c20f13fc0e70007ac0c112d3c43fb1c47b23790dd0006c1, 0x7ac0634044020c20bd7723c43a57841c41441d83797b17b201200077479d7237af71f38078579377577f7806e76e86e96bf6c16c07b70087ac0630dd3b63a72397b22d01c44d17b537963b76f0127923c56ea1bb6eb7bc6ec18a00800071f79d, 0x3d80353cf40604d42f43101e3d800075b01e01e00043209d79938f3964333903971dd3970006bf6c06c177477571f77f78079379d7237853800080123cc3ce3c31b818a2507bc7814263b73a57847ad7887b47862c83e40f12383d1008000380, 0x75d75c4f503542141f76541053b76f28d0213f16d51f741000038f04d4063e60370353d942141f2537643883891646d50003ba3e617d53b00075d6f33cf4067872384111f476537e25542f4313f11f30db37f4f50003d94111f54110003e23e4, 0x12d39f6d500075d37e37a4f538371f6e975c6f378f3d33b738503775e7b906653b00037b37f1454f50007607943d841000075c6f377577f78071f6e90d579078f0bc78e7243977250683d84104043f040204d40603542141f2513d80006f3068, 0x4f04d3cf6e642f4317873e401e6e50003cf4067872381f43e042742f4310f01f33b87b16e600053b7946f371f4374393df6d67872383e00f137b6e417f3cd6e500037b37f1426e400071f7823a36d539f0ec12d3b86d600071f7903803b6037, 0x43975e3df0f16d52383e07b400053b76071f38075c6f37637933b67b400004d04f4314270db0f04287930007582922920006f376071f79078238077577f7806e53cc3ce06876241a41d15f7740006f371f7947823a376175c6e953b6e575f066, 0x7c675f0f004f3e04281f57c600076071f6f379038078277415e71d41a41d71e2922bc17953b7b437f3b812d7867877c675f0f004f3e04281f57cc0002024394373067bb7c600032922d5587bb00075830630600053b76071f7903806f37b475f, 0x7571761760005dc53e15014f16c6a05922447cf00075716c16c00075a05d05d0003a97cd7947ce0003b276d7717777cd0007582ce2ce00042f4312f02f00006f376071f41078238015e71d41a41d71e2922bc17953b7b437f3b812d786787, 0x6bf04f2f06e962463343c12563b0401f00d24e74490330320316e104000075a03103100004d4076e95de54019e17615c47a53e6030270400c834150404000075a0280260276a002700075719e19e0007cf2de5401765942885de15c24f6e37cf, 0x6246330017cf0a10405045de54019e15c15b19353e6e11e40c83493584cc4e54c90b302710047165c24304000075b1e41e40005cf4076e90016bf2d32de5dc53e15016c6025ff07016830f0de30b4ca7c968235050400075716816800004d407, 0x2442432426a21000006bf0084107237c676071f3806f375c7826e50684066e904f04d42f3cf78743101e7ce76339b77577f78076241a41d15f3892513e43b62383a80db0c23e80f03e71d93f52bc2f02ce2925cf17305d4077847cc1433be413, 0x78076241a41d39b15f3890c23e80f03e72922bc0b34e61d263a18d63b4136242511d93f52f02ce5cf05d1730c84071e44e50273be10015b16c14f7c92444f120768264d3486dc6512440000016bf1080de6825772072440004424710b315b000, 0x5cf05d1730c84071e44e50273be10015b16c14f00124430f57720764d6dc06b2204a822000075a75806b06b0006bf0084107237c676071f3806f37826e506840604f6e975c04d42f3cf78743101e7ce3e42383a80db3ca0407cc7633b677577f, 0x324441014f12072086555012982200000086f376071f41078238077577f7806bf7237c66e506876241a41d2922bc75c4066e904f04d42f3cf78743101e7ce76339b15f3890b34e64136242513e43b62383a80db0c23e80f03e71d93f52f02ce, 0x7c66e506876241a41d2926e91e40c84e575c40604d04f42f3cf78743101e7ce7633b63e42383a80db39b15f3890c23e80f04072513e71d93f52bc2f02ce5cf05d1730273be10015b15014f6a035819e7840010b34e61d263a0706392202a66e3, 0x2ce5de6e93cf78701e7ce76339b15f3892513e43b62383a80db0c23e80f03e71d93f55cf17305d4073be7cc6246331e40c84e502710015b15014f19e6a035822052124f24e6e315b0006336246bf0084107237cc6f376071f78238077577f780, 0x4446020006e36e12c55ff0003581d054e2446af6b26dc4cc0003646906dc6b46b536e24400047115014f19e6a052135824f24e6e32200000086f376071f41078238077577f7806bf7237c66e506876241a41d29240604f75c04d2f02bc43142f, 0xb34e61d263a07063960229813244210e4f15ff3584cc6a111615b00015c0324444f10002981502a44425ff1153586a129800071f7876e90016bf6a03583185ef5ff15c03244410e4f120720865550129829800014f2a844210e4cc5ff15c032, 0x76071f41078238077577f7806bf7237c66e506876241a41d29240604f75c04d2f02bc43142f2ce5de6e93cf78701e7ce76339b15f3892513e43b62383a80db0c23e80f03e71d93f55cf17305d4077843be4137cc62463300115b5dc027100220, 0x3cf78701e7ce76339b15f3892513e43b62383a80db0c23e80f03e71d93f55cf17305d4073ca4137cc62463315b22015c24e0325210b345810e4565030270400004076bf2bc6246335ff32f03360318d63b12545810e4565030272200000086f3, 0x1d93f52bc2f02ce2925cf17305d4073be4137cc6335de0400fc0a163b12515b5ff32f28859404000024e4f15940ea15b0000086f376071f41078238077577f7806bf7237c66e506876241a41d29240604f75c04d2f02bc43142f2ce5de0406e9, 0x6246330013493581d061a6526af6dc6b233763930436469854e15015b0006bf0084107237c676071f3806f375c7826e50684066e904f04d42f3cf78743101e7ce76339b77577f78076241a41d15f3892513e43b62383a80db0c23e80f03e7, 0x4d42f3cf78743101e7ce76339b15f3892513e43b62383a80db0c23e80f03e71d93f54072ce2f03be2bc2924137cc6246335cf05d1730401f00d22de5dc10015b2204e72980a13165920400005595d01f02980005ff15c24e0324f14730b3220, 0x5a156851859d15b1a14cc1c82662644917c946c0760486e115b00075a0480480001321333164cc00069b69c69d35f31600075816616600075a7580520520000086f376071f4103806bf7237c66e506878277577f78076241a41d75c4066e904f, 0x77577f7806bf7c66e506876241d40604f3be41a75c6e904d42f3cf78743101e7ce76339b15f3893b63e42383a80db0c23e80f03e74072922ce2f02bc6246332de5dc1000270012d30d21f02511d93f50401660523ca7217cc4e75660fc0a1139, 0x15f3892513e43b62383a80db0c23e80f03e71d93f50401660524073ca2ce2f03be2bc2927cc75d6246331f00d22de5dc10015b4f15ff2880334490fc0a15a149b51846c1a115b00015c24e03243d46c0a14f10000084107236f376071f782380, 0x4d45a10004073e76e94f161005d17354019e13e47a53e4490271e40c80f44eb1a100013d13e6b013e00075775b13d13d0006bf0084107237c676071f3806f375c7826e50684066e904f04d42f3cf78743101e7ce76339b77577f78076241a41d, 0x6e93cf78701e7ce76339b15f3892513e43b62383a80db0c23e80f03e71d93f50401660523be4137cc62463300134935832f2881d003361a6526af2b26dc6b36b222833763930463a1a110110e5a154051a1391730a159b4e60b303300019e193, 0x3e80f03e71d93f54072ce2f02bc2924137cc63304005216615b5de0335ff15c24e4f154051a0ea1391730a159b4e60b30330000086f376071f41078238077577f7806bf7237c66e506876241a41d29240604f75c04d2f02bc43142f2ce15b5de, 0x15c54051a1731c70a15cf59b63a0520b35030272a445145661707312e00075812e0400000086f376071f4103806bf7237c66e506878277577f78076241a41d75c4066e904f04d42f3cf78743101e7ce76339b15f3892513e43b62383a80db0c2, 0x876071f6f34107823806bf7237c66e50683cf78775c4066e904f04d42f43101e7ce76339b03304077577f78076241a41d15f3892513e43b62383a80db0c23e80f03e71d93f54072ce2f02bc2924137cc6246330010ea0b81010d210e5de5ff, 0x3e42383a80db0c23e80f03e74072922ce2f02bc6246337cc03304012e15b5de2de5dc1000270012d34131c70a163a43d5050480b31256e26e15ac35d6170ff34e07643a4511301681910e111659553e2664cc68249f3430480005ff4f115b000, 0x2ce2f03be2bc29262463300115b5de1f02d32de5dc1000485a059d0b32644ee46c1d204963a5272030480000084107236f376071f78238077577f7806bf7c66e506876241d40604f3be41a75c6e904d42f3cf78743101e7ce76339b15f3893b6, 0x2bc2924136246330480525cf1737cf5405040a104800012e00876071f6f34107823806bf7237c66e50683cf78775c4066e904f04d42f43101e7ce76339b0330403e43b62383a80db77577f78076241a41d15f3890c23e80f03e71d94077cc143, 0x2bc05d17322053e5de2de04900000876071f6f34107823806bf7237c66e50683cf78775c4066e904f04d42f43101e7ce76339b03304077577f78076241a41d15f3892513e43b62383a80db0c23e80f03e71d93f54077847cc1432ce2f03be, 0x7823806bf7237c66e50683cf78775c4066e904f04d42f43101e7ce76339b03304077577f78076241a41d15f3892513e43b62383a80db0c23e80f03e71d93f54072ce2f02bc2927cc62463300112e04819e1930495cf05215b5de2d32de53a048, 0x3e47ce2381437633a83b639b0db15f3890c22513e80f03e74071d93f503304004834935832f2881d061a6526af6dc6b236b33763930436463a1c752719e1930495de5a215c0b361017353e4dd0c80080002d32de53a04900000876071f6f3410, 0x75231612e0000497510b300075004804900067c67d67e35004800073773803300075874f01e0000016bf6336240086f375c7607756e971f77f7804107233807827cc7c66e50687623cf40641341a41d78704f04d2922bc3be42f4312f02ce01e, 0x3b21c71f242b39d38377b1d21a41d20003b17606c06c108347a1b81c777311243b1d200076d77139e1c70007600836c16c03b17731231124561a10006e93b17606c06c108315c7731231124561910006e97603b43b576915c00075a083083000, 0x7806e95270bc0d53be52700077577f7806e939d42a7763a852700071f6c06c108379d3a33807853b83a977712d78678720222d21b49450400075970049f0007577012b200075722070322000075b7597042200001917601a176d7cd7713b43b5, 0x75c4107823a33807c67b40687624065a041d04f04d2922a82bc42f4312f02e15dc5a20001912202b249f71f5046f341038637f7823a33b87c66e552706812d7623cf3ae5a07872922a82bc20222d21b56550400041b41c41a2c85a000077577f, 0x6103b77843a57a77863e42387b17b26397a447a1a463a0003b16394327064337854357980686390003b11790eb78e39b7847b21b87a463900071f61079d78539b6100004103a339b7c66100007731231124566020005041912202b249f71f6f3, 0x63a67c6f375c4107823a33807b406840604f04d42f4312ce1d20001912201d22b249f50471f6c06c108379d6023a33807856103b77843a57867a73e42387b17b26397a447a1a467c00019122071f2b25045a249f6c06c108379d6023a3380785, 0x39d38318a77b1910001d219122071f2b250449f5a26c06c108379d6023a33807856103b77843a518a7a77a43ce7a53e47b20197b150400075775b01901900050471f6f375c4105a27823a33807b406840604f04d42f4312ce5a20001d271f504, 0x14137c7600836c13b43b53b21c715c39d3831f242b77b77d3fd1a41b80be4012722814711d200075833b3523706281a10000016bf00801e0330490b373b34312e73d6af6dc6511910080001911d25047601a176d7cd7713b43b53b21c71f242b, 0x7aa3cb41400075938138100075b1d71d70003f20bd0c24033f20007607ab3b13fd0bd40140028d33b5a22fe0513e94337706023f27795a20007640394166020003fd0bd40040128d33b4303e839306a5a20000bd0d63e939300075939333b000, 0x6f23b15a26f46f56f77a279c3833f23f20003f27670db4303f200079c72040a7ab4127644202c83f24144221797213ca38c2fe0684063f20001d73a30bc3b13d36f33810ef12d0c03b53e60d80d943076741276441f2c84140ec3e9435256179, 0x920003f27603b10bd67c67d4030c267e0007607204024032553a14201dc1dd7643e43d21f27703fe6104087672fe42d67d00037c7ac3be40376f0c27b539d1c467c0003fd3eb0bd63a0003fe42e76761000071f1f23f25a20007603b36f06f1, 0x38176939c67e3e93c54047703e828d7b51c43cd1a409269d00014142c69c0002506f469b0007600833b114137c1d23f25a21123fe61076742d04f2fe38176939c63a1d767e3e93c54047703e828d7b51c43cd1a40921d200075a0921231b8442, 0x70300075714914900075714e14e0002f91c43771b61bb62733f6202d93501995491b600035133a7c261a7010007594674670003b11127600831a40927000007606f679f6f16f26f469c1d23a369b3b17cd1123f23800833fe61076742d04f2fe, 0x6c13b17cd1234673f23806d40013e97704334387b23817016d96da3576501b60be3871b600000837562733f62035037769c3cd00139c3a77681c43a83d13871641630bf40f3e80d82f91b61bf44214e13216c7032d95491b600013016814955a, 0x3fc74f3e87507b33d21453e378814217e7044180ee25241774f0007703f80ee06838175000028d0c13f80683813870ef1c439c74f0007604337704247230003cd1c43793c604f7040007606f679f6f16f26f469c3cc3cd1c43a369b4043c56bf, 0x1d27cd1123a379f6f16f27600836f66f469b69c1b60bd67e3c13ce1a40921b60006bf69d7606f679f6f16f26f469c1d23a369b3b17cd1123f23800831a13c54047003cd3cc1c41b67b57677040be3a77683a80db72374f1b600038a7604043c5, 0x3817d10007783f237c39d1c47b53a81453a37603b13c57ac4017cf28d75e3e817e7d000037c7603b13a839d0341457ce4003c53a72540be3993817cf0001441453ce7ce0007607233d276403940d7520003fd33b0bd40140028d7510003b16bf, 0x7d67cf1443e47d700004e3810d90d83a87d600004f0d83817d50007647aa77a7d40007d23803a37607670517237b37527d17d07d30003803a37603ce3bd3c57670517237527d07d176403940d7d20007607ac40140025428d41733b3e80ee067, 0x74f7d07d70003cc3cd1c47d27cd3f23807603e97707d43e83fb7cf7d57d83c640f0100da3827d900075938238200075a0100100003ee40e2527d80003a33a87cf1443e47cf0007d228d7cd3f23803a37602547d33e97704337d43e843840e7d5, 0x1b63fd7510bd40140028d7d715e1797d97817702543fb1b600014179f6f16f217969c3d36f47813fd41b0bd7833fc7d90007603b13fd0bd40140025272025438a15e41b41e76441b00028d1d27cd3f27607d27003cc3cd7d77d9767051723752, 0x7aa0102fe04e40f3810380be3820100007607673b13fd0bd3bd40140028d7aa3937703e833b3f240e7d841b03640f3810100be3820100001441453e47da0003fe3eb7673eb0007606f63b11797d97704334387d90007606f63b16bf1d27cd3a3, 0x1992d95497010003cc7041c40d93c67de0007604337707677dc7233830517dd0007670db4247dc0007d93f27603b17513eb4014005a228d3e80513bd7003cc3cd1c47da0107d63c67db0007607673b13fd0bd3934014003bd77028d3d133b3e8, 0x1a17704334387db7dd3bd7007015a21d742d38a04f0d93814670007717d93cc3cd1c479f6f16f26f43f27606f66d40080017da3d11641637207ad7a838a7de7b27b576738128d40f0d93e842d7016d96da3753773571bf2f965062733f620350, 0x76838f7d67e07e00007600836c109d75238e7683e322d21b44e7e00003e23e422d21b44e7df0007717607673fe5a27d93b11121233f20836c17003cc3cd7de7da38f3e305175222d21b44e7010001b67717d96bf7606c13b11230831124673f2, 0x7607670517527e50000ef0d90c03e67e40003883bc0517e30006c10837df3c53ce1c41443c23e30c07e13d27647225a07a82541d939f7e200022d21b44e7e10007606c10833b17711231123fe5a27df7d93c53ce3f23cd7de1c43c23c60c0381, 0x76c76e3cf3e62540be3c44041dd3dd43306a4167e80007603b13d02503fd0bd4011dc33b3bc0513e943341606a7e80007717607673fe5a23b11121233f20836c13e37e13e17e43817e538f04f7e60684067e70000373da3d97642c841f7e6000, 0x3a23830db7e80003d24091f87ce3bc1dc1dd4044012507ea0007607202383b17e81443ce7ea77a7eb39340c40d1f77e80003fd2503c34031dc7eb0007603b43b577676c76e3cf3e67e97ea0002540be3c37e90002387607e83b43b53b2383777, 0x6fd6fd0007607207e87ec7ea7ef7707e80007607203b17ed3e81dc7a81dd7ee3a20bd7ef0003fd4022507ee0007601f740f1f80513a23830db7ed0000397ec7aa3883ce1447ec0001dc2567a87ec0007607207e87647ea7704081f740f1f8051]
private def sub_c_0_1 : List Nat := [0x3830db7e07e70000bd0c23ed7e00001b67717d93b11126bf1233f279f6f16f27600836c16f64673e97673fe5a27013c57df7e07e27e37e72381dc4016f46f869b7e86fa3d36fb7e46fd39f6fe2c86ff4207e17643d246700075a6fe6fe00075a, 0x75e0680ef3817f10003b36f06f16f26f47606f56f779e69c25038a3e67620d93817f00003b10bd3fd7d979f6f16f27603830c240338869b7227ef00079f6f16f23b10bd3fd6f46f81121237600836c16f67673fe3b96fa6fb6fd6fe6ff7e17e5, 0x6fe7ef03942069b7ee4030c27f27f30003b36f06f16f26f47606f56f779e69c25038a3833f228d7b57f13cc6ff7883e41dc3a83a17f00393d24337704380ef0683817f20003b36f06f16f26f47606f56f779e69c25038a3f23b11c439d7f017b, 0x3810ef7f600079f6f16f23fd6f47717d93f27604097a10394203a169b7ee38a3c140376f7001dc7f07b53ce3de17b7f50003b10bd7603837ef0c24097704333f67f400079f6f16f23b10bd3fd6f46f87606f63fe3e55a26fa4336fb4096fd764, 0x101d77673937a14093e94033d52563d50007713b10bd3fd79f6f16f27607f50c24031d769b3da7640394207f50007717e77f33b10bd3fd79f6f16f27607f57704334386027f61d769b3da7f50007713b10bd3fd7d93f276038a76f67d7b27f0, 0x6f16f21b67711231127d94670bd3fd7e77f37f47f57e13d51dd4031d769b7df3d67687a17007f71b60004337707f77f83bd7677f70007603b14337703e54240bd1f83bd7f80000bd1dd3f67f70003e371f3d54337703db3d50003e371f5a23fe, 0x7804673a967c3ce3cc0923b74260c23d24330f13f64670001a408311209209200071f79d3803a378577577f7804673b839e52712d78d78678746700071f79d3a378508377577f78067c3ce3cc7881a43a51120924670006bf3b176079f6c1083, 0x6e86e939b6ec7927727f30006ea6eb77200071f79d3803a37854677721d83a57870bd7863b852712d46700046728127271f77279d3803a37850836c177577f7803a90bd3b778439b7862387b16397b24717a41a477200071f79d3a378577577f, 0x79d3803a37853b839e52777612d0377863797870187883cd1c47f900075775b0180180007943b871f77712d3a939e3a377577f7806e76e86e93ae7817642507a87f50c11423c43e37767760003ac41a6ec6ea6eb7f500079d78577577f7806e7, 0x3e94092567fe0003e87fc0c27fd00012d3a33e84080c17a83ef78178225337d3ee1f47fc0004677f379d7857f97fa3b77847fb7f900071f3803a377577f7807867a77877fb0004677f371f79d3a378577577f7807920922503c57fa00071f, 0x42141f7643847654063e62533881611647663890db0d60213ed0210003d338f06843417937e3d93e32c840604f8003da4127881f380142f8000001632c840604f2fe3ca8010003b17213883ca2562fe0d83ef42f3b40d68000002502547817ff, 0x3b16fa6026fb8006fd3e38016fe0210003e26ff7688010003da1424143cd8000003da1453e33d97881634140001d73a30c038128d0213831da39f2530354083820da0210001d73d93a30bc3b36f06f16f26f43b13d338f37e414068434179800, 0x62035029e50e0a65ef8040002c23772c812512262733f62035010829e50e80400033a7c26238030003b16e90c27fe0213ee4332fe4323ef0eb0c13b68020003e94334323bd28d3ef4044011d77ff72078e3d377079f1796f16f26f46f56f7021, 0x1b677577f78071f6e96bf1a16d40080016c108379d7853a33807067af4677f37f93a93e47fa3b73b67843a54267867912384330f17b13d17dc7fd6393bd8020da1a47be40f2c88036d96da3773572c265068680437512962744233f0c80e1, 0x2d52e053a1b600025e2662715238080007571a31a300075719519500075718918900006880740676204f4133be30530f31825e2662715af5af00017915e4138070006b26b364c62333534961f6386493468056346e136980600034a359651805, 0x73b73a0000086b36b21b664b64a3351b60006b36b236e6bf6611a16d400800101e03304973b73f7427431b67756e971f77f7808046f34107823a338080633a6d96da37535765068662733f62035061f33766268f5af6e51891951a38083ea2cd, 0x1413d315e5a06e90d57853806f353b7b404f7823b83a975f41d12d4394372a82bc78632931978722d21b55e80b0003f27cd7711d280a00076d7d97d900079479d3d879d0003353376b680900064863164935e80600064b64a63b34180400073a, 0x80b3fe61076763a42d69d0d91f42fe38139f80e7202c84204087a177080f00079f6f16f203780d41b6f480e00038038a79425041b80d0007603b180b1d21f27713fe76763a42d1d70d938a38104f80c0007d96e90d580b76b17972572480b000, 0x7d96f63b17c55a07816f476480e3fd41e3910bd25240181200079d79f6f16f24106c10837713b112380a80c1127df7d98103d33e17e13e37ce3d069b3fd0bd4014003e928d7e38110007607704334388100007606c10833b180c7cd1231127df, 0x3e44141423cd8180003222e881627a8170002f528332c59a8160003b13fd0bd7db8147703e981500078e7607673fe72040140025228d78133b69c79b0511f27233e83bc3a38137220c04173810678140007203c53c472241481300079f6f16f2, 0x77880f81281d00071f1d281c00079d4103b16f67d980a77180c80f81181281581781a7f60bd0c240381b0007203c540481381881981a0000c24043c52553d91dc3e23e41421453cd8190007208183c47224148180007202553a14201dc7643e2, 0x77f7807fa3b77846398201251164428200003797a41601a43cc8200007816f306804f40681f00070637c0016bf6e971f4677f978e7f33a93e47af7fa3b73b67843a57917864330f12387dc4387fc3d13bd7c28027be81e00080b81b81c3a3760, 0x6bf81b80b37c81c81d6f378204f06840681d0006bf81d6e980b81b81c3a300800173d73a03364b64a34180470681e7c57c982035061881d00071f6e90d53803a380b5a081f0376f37f976441e8203a982000071f3803a30376f30836c1775, 0x82380f8242bf2b32e82f56183506832d52995e281d0008107600836c13b17cd1231123e17e13e323021e44e82400079f6f16f21d23a37783b137c6f47813fd7510370bd3914017d782300081c7f93a93e17fa4333b74380f18220007606e5821, 0x32b55e82500077577f78071f3a37a25a071d71e6e970d70e7107127137157167177197af6f378275c3806e539b3c806871a1f340643104d3c80007571ae1ae0007571bc1bc0006bf81b81c3a300800173d73a03364b64a34180480b81d821822, 0x173d73a03364b64a3418043ea8217b428327a1bc1ae82561835068326619552c82600080a77577f78071f3a33b83a97af7a26f337b71d5a078271e41d2a82bc15f3c817953b12d39f78722d21b8251f342f4300da8250004314290da42831b, 0x80633e6bf81b81c3a381d38080a7af7756f375c77f7827807a271d5a041d71e82617906832c3223be4063cf28327a04d7875c742f4311f337f3e47631d93b73b639b3e70db15f0f03893e80c281b0006bf81d80a77577f78081b81c3a37af008, 0x40942d1d70391f60d938a4207868240006bf80b6e971f0d58206e57f93a93e17fa4333b74380f182000077577f78071f6e90d53803a36bf80b0018207c27066f306876282000035935e6cd81d00000800173d73a03364a64b3416243516331d0, 0x77028d3e97017e37e27db0002f52d57606f632c30f79f6f16f23b16f47c272082638a8273810d90ef3e640676f2520bd40482800004f0683e640676f2520bd4048270002662835978260007603b180b8108241d21f27713fe7677a163a3e97f4, 0x39b7a715f3e420349313020a47818148749c08a7d70007581811810000016bf80b8203b176079f6f66f16f282480c7cd80f7db3a33807c26f481f3fd7510370bd3914017d77d70006bf80f3b180c7cd11212376080b0018283fd0bd7db401400, 0x75a04304300075b1e11e100066f6b60080011b673d73a03364b64a3416246bf6611a16d48043756da3516331d080680966b81d6e37d780a77571f77f78079d3a33808257af7a26f375c7b45a078207a07106841d8074063cf7637873b7784, 0x37c80966b33e6f375c7606e507a0717756e971f06877f3a37824063cf78077404f04d7877623be42f4315a041341d1f32e130f32c37f3e47632031433b73b678439b49311d0db15f1301e13ca8261b10d14874de04319b5447e200075719b19b, 0x1484697e20000011b673d73a0336246bf6611a16d40088043756da3517d768f66f6b664b64a3416331d080637c7e26c108370681e3b180a1d277812311280f3a37df8237c28103e17e13e37877687e87ea7ce7007643d03ce3d47890371d2000, 0x66f6b664b64a3416331d080680966b1d21411957d980b78576b3a33807756f371d5a077f07a07178271e78041d1792a82bc3ea53b7b42663b83a912d11d78678722d21b7e25651fa2034fb3df0e10f055e58843831d1d20007581fa1fa00023c, 0x6611a10080011b673d73a0338043756da6d466f1d279d4103b179f7d980a7716c10831231126f180c7db7df6f28103d33e17e13e37ce3d069b3fd0bd4014003e928d7e31d20000011b673d73a0336246bf6611a16d40088043756da3517d768f, 0x3413486186823491d27d78097db6aa6db81e1b600064a64b33c81e00033e8096aa7db00064864935e7d70001a13756761d20000080016bf6611a16d41b673d73a03363362464b64a8043413756da3511d080633e80966b81b6a61d21b60006bf, 0x8243483666b564a33733e6d767881b81b0000016bf1b63616af73d73a0336330088043666b536764b64a3416186696607d73437bf3378206d333e81b67882400035935e6e28200006d76d881e1d20000080016bf1b634304901e63364b64a804, 0x3cf04d78742f4311f337f3e47632033b73b639b4931250db12b15f13020a2073ca4f34781c20f51864e38250000080016bf1b63616af73d73a0331d26338043666b536764b64a34162481b35180681b0000080016bf1b63616af73d73a033804, 0x7a26f375c71d5a007178207a71e41d2a82bc8253ea82153b7b42661953b83a97e212d78678722d21b5652033df75f0f004d4283e042f4310208250006f378275c3803a30016bf3616af73d73a0336330088043666b536764a64b179068774406, 0x6c10838223a33b17788238101231123e17df7e13e37877687ce7ea7e87003d07643ce3d47827898110000016bf1b63616af73d73a0336330088043666b536781b6d33596e16e28243486db81e6787c864a64b80a77571f79d77f3a33807807af, 0x3220836c162481c37c3a38227756e94677f977f2e82d57f37807b28233a97fa3b77846391257a44421a44670006e90c80e16058230006bf81c3a300180b81170630f1b63610086af73d73a0338043666b582380f2992d552882200081182181c, 0x70354613615155d7f300075715115100075775b1361360000012d579d77170630f73d73a03363938180e78129952863900079d7e40d90ef0fb38a40645929529d05403b5cd6390000016bf80b81170630f1b63610086af73d73a0338043666b5, 0x3610080016af73d73a0338043666b53221aa1515d223d59627a81a7f67e71927a31aa00038a7607203f23b172240977019242b8194144033bd0bd19200042d42e04f2fe38140812d0d916339c1920001921903cd19000013216c19b6052da14e, 0x82434881b6db81e6787c81d23666b564a6246c108370632230f46779d3b179f77180c80f1231126f12e82d56f26398156f47f34421901aa5447e72da1746071900007571741740005445462da7e700079d79f6f16f26bf7067718156f48111b6, 0x46732230f2e82d56398157f381a7f60bd0c240346700027a2665967f30006bf80b8116e971f0d53804676f378204f0684061aa0006bf82580b8111906f376041071f37c78204f0684061900006bf82580b8110080011b63616af73d73a033804, 0x2033b778439b49312512c0db15f1301e15153ca4787f32c71c21461862e75dd5552cb6390007582cb2cb0007581461460000080016bf1b63616af73d73a03380482434881b6db81e6787c83666b564a80b8111aa3b17606f680c80f7cd1236c1, 0x7807a25a07af6f378241d2bc2a871d71e0080011b63616af73d73a03380481b7c88243486db81e67838007a64a07175c6e96333666b53676d33596e234c3456e16ce82064b34117906832230f3be7744063cf04d78742f4311f32e137f3e4763, 0x82434881b6db81e6787c83666b564a19046780a77571f79d77f3a33807807af7a26f35a078207107a41d2a82bc6393ea82153b7b427a2661ae1953b83a937b7e212d15f78652d7871d822d21b4b65651c61900004676bf80a79d71f3a377577f, 0x6bf1b63616af73d73a03364b64a3416338043666b536719080681b7c862480a77571f79d77f3a37807af7a271d71e46717932230f3183be27127a2665b952d0003ea82127127a2661a31ae1955294670000080016bf1b63616af73d73a033804, 0x6af3616b36b23351aa0000080016bf1b63616af73d73a0338043661901a13756a81900000016bf1b63616af73d73a0336330088043666b536764b64a34162481b7c819080652d80b1aa8117606f680f32230f3182e82d52e0605190000008001, 0x38104f38a27a81c81b0002832665bc81c0002bf2b32995f681b00023122620c5817fa00075b20c20c00075b22622600075b2312310002e82f52d56077f90006f376041071f37c78252d63900004f06840652d0006a16a035f68b6883371b6000, 0x1fa14256482300075b1d31d30001ce24655b24600075b1ce1ce00037c40340276f7b51603ce39c81b0c18220003c14032553a11dc3e23e414281b00070632c32230f7f93fe76781b6e97f90007fa7f942d15c3b179f6f16f263a6f481b3a30d9, 0x77f7806e970d70e71071271371571671771971f79271a8241d83a98230006e96072461e12460005a070677577f7806e970d70e71071271371571671771976478e71f24659a1d358182379271a8241d83a92460007920bd8240007843a539b7a4, 0x15c1f282500063970632232c7f912e0b301e64a3163511b66a16a07756e971f0d578e77f2e82f537c7c57807b25a078181776429541e29b8222461680de8233b73b67841158254f74d413224600037d37978720e1607883e48250005a0706775, 0x2d72fe5da82c0002c88253b16397060bd82a82b1f281281781a82b0003b13fe61076739342d7702fe40882b00040140025282a00064a29529372029300064a64b29329300079f6f16f23b15a078176a6f47643fd41e0bd4014002528290007cd, 0x2b33fe61082b76780e80d63a42d38125032a2d72fe0d976939c67e3e97a87703e87ae28d7b518b19753c29b00023122655f82b00063929b2c882b82c1f282d29b0003fd8256397068128173a381a4037f681982d0003503413fe61076742d32a, 0x39f04f3ff1f438e6000006396103fe76742d2fe32a3b182563a82970632232c33e3412bf2b32505fb38a0683083810d976939c67e3e97a87703e860028d1687b51c418b53c32a0008256398293b135070632232c64b64a34129329b7207c52bf, 0x1f62fe32a39f7200d976939c67e4043e97704083e82552460008253b16397066008127203a382d0bd81a7e481738139f40140052d82b1d93e46000007873fd7511d809d40140038e1d982b0008253b13506393fe61076742d2d732a3a30d9381, 0x29b32a00077577f7806e92f52831bc52029b0002467d91796e90d572476b7252460003166bf3706d400800112e0b301e8043756da3516a16a035f64b64a1b636180964e6397f97c96573503432463b182529b6001f23fe61076763a42d1d72d7, 0x7b57887ba01700075775b0170170003b839c3a723923900037d7a43797870183a93e42383a87b17f900039b6ec6000001411ae7d93d37756e90d577f2e83807857806f375d53b7b478204f3b837b75f12d4393df39f2383e017f3880c13fa27a, 0x39d77704c1447ce3ce3e14337bd43804c00039d3a837c8213e23e41457887ac04c3c53fb1dd04c00077577f7806e76e832a6e90d537c2f52e882170678e71f7812bf2b32507725ea04f6007f978423912d3a839d77775e0ed3cf7872380173e4, 0x3e033282e0003d38258218298103b137c82c3817ba3fd7513910bd7a83e93fc0be28d39c7d382d00078204f5ea82c00032a8217067756e971f0d578e77f7800177827ba3797f93cd3cc1c401700004c37c82178412d39c2397ac7ba0008213a8, 0x63a42d4093e92fe7ef03940842006933225038238a76976238124600001779f6f16f282532a8218298103b11f22e82f53d33e12bf2b382d82e69b3fd0bd4000c02543815ea39f04f82b5ea0008103e13d34398253b13fc0bd3fd40376f1dd7f0, 0xdb0f015f3e83890c25720003be7608293f27cd7713b43b53b23b02312261d737c3832bf2b377d1db25457257200000800112e0b301e64b64a6bf3163706d48043756da3511b636180933e24632a8210173b18108298254395ea3fe6107677a1, 0x7d977577f78019526682d8300007d977577f7801301c882d82f0002831bc52c82d0003be57277571f79d77f37c3a37807af7a228327a6f375c82177471d5a078206878a71e4063cf32c32204d7875c742f4311f337f3e47631d93b73b639b3e7, 0x1e8043756da3516a16a035f64b64a1b636180964e33e2465721411ae7d977579d77f3803a378576b7806f375c75d71d07171e1793ea53b7b427a3b812d78682f8307c93500798312383df75f0f01f54282460003413e04920f02033df831000, 0x77f7806e93516521951bc8323ea2d52f504f54675f0cb1e84393df4fb2381321e41cb3e04d25ef31b83300075b1e81e80007d977577f78079d6e93516521951412668301ce0ac4fb1321e41cb4d251b0c68320003166bf3706d400800112e0b3, 0x3155c78340001417d979d3803a378576b71d71e17953b7b43b812d78637b6f378275d3ea04f75f4064393df3fa2381d90c13e07b538801c01c00075701c01c0007571701700001417d979d3803a378576b71d71e17953b7b43b812d7866f3775, 0x7806e96521906a100800112e0b301e80464a64b3160f04393df31b17f2385883888311321e41cb0c13485ef51b3e74552d50f460e44b04445500079d3803a353b7b43b812d7863a975d75c6f377577f7804f523821e3883df4fb5881da0660ac, 0x6b66a16a035f80964e33e1411bc7d91957756e979d77f3803a378576b7806f371d07107a71e17953b7b43b811583313617001c2832668343e00f04554391e131b51d5882da1321cb51b45500079d3803a353b7b43b812d78637b75d75c77577f, 0x3e123021e83337c78678778883478a5a07648330002503fd1d87a83e90c11f83e883400079d7713b182912525044e75108783300043943743360e0001903166bf3706d400800112e0b301e8043756da35164b64a3416331d08062466521b6361, 0x3fe6103ff76701442d04f38e38b23814439f3bc2c80c24083e97700140003fd7510bd09d82a39f52d23838e83500030f32c8343b18297cd2503f23fd7c20bd3eb8340007756e97af77f2d52f578082683400012d8213d36c160e0f04383e0433, 0x3890c23e80f04073e78361301001e151b8262da0140001cb1004ec51220810000075d49249334883600012d70683478e7203a33b17cd3813f20143d92c839f52d38f09d03938e3da82b8283fe6107671f442d0140007cd3f212d3813b1835828, 0x3756da35164b64a3416331d08062466526a16a035f1b636180964e12d1158330146f375c7604107616390707756e93a378278607a06877f77478740678004d7a226642f4315a041d4131f32bc32c30f37f3e41257630db23820339b3ca15f1a6, 0x2503e10873fd23021e0bd44e3eb4014003e90a90ca2d526126a59d0c503b4590c500010039d3b777704c3fd49f7510bd3eb2202b28107d23e114504c00075d41076182137a37e3a33b73981000004551903166bf3706d400800112e0b301e804, 0x2466520c53d378e7203a33b17cd3f27e438183504f82842d3fe7670c50004550141007066bf6c11903163706d400800112e0b301e8043756da35164b64a3416331d08062466526a16a035f1b636180964e83404c79d7713b18298103833f2123, 0x40a0003ca1411f237c40a0ef3ca0003803d30ef3ca00038079d7713f23b13d37207e438183509d82838e3fe6102381f739f2c84204087a17700ca0004550141007061903166bf3706d400800112e0b301e8043756da35164b64a3416331d0806, 0x6bf3706d400800112e0b301e8043756da35164b64a3416331d08062466520c538079d7713b18293830ca83480d2508103fd3e10bd3eb4003ca0c082b3810c50007603b178139f3cf3ca15e37c38a77176c40a0ef75e3820663ca0000c0250391, 0x38139f52d82b38e8283fe6107671f442d0140008293e383460e8103e03e13323ad4174120002542503f83fd1d83ad0003b16e93b70d577577f7800bc3be78f0eb72472515e0ca4120517674300ca0007640393ad0ca000455014100706190316, 0x3822500697510c50003d378e7203a33d97cd3f23822c87e403838138f52d0380004551903166bf3706d400800112e0b301e8043756da35164b64a3416331d08062466520141007060c53a83a137e79d7710390ca3f24123d37203da7e42c8038, 0x79d7713b182938225075109d38140a44e0006c137c04c3b83b639c7b83a71167ac21d3fd49f7510bd0873eb44e2202302b23e181044e00070603883460e3e00c537c3a83b83b639c0f17ac17e3fd0bd4014003e928d7e30c500079d7713b1829, 0x1e8043756da35164b64a3416331d08062466527060c544e3d378e7203a33b17cd3f23827e43818353ff82844e0000016bf3706d400819012e0b301e8043756da31635164b64a3416331d08062466524550140c57066a16a083444e44e00044e, 0x1d720c7606f682944e7713b43b53b282537c3b03837ab2bf29977d0d72544060ed60e32c30f55c0140003fd71f7603b15a20bd3eb44e00045501444e6f375c4107618217823b83b67630684060140000144551903166bf3706d400800112e0b3, 0x3b48330003be38a59d76912d7b83d382e04c7b800004c3a804c0007cd8297063be7c23a381a7f67b800071f1f23fe76976738142d04f59d0004551903166bf3706d400800112e0b301e8043756da35164b64a3416331d080624665201471f231, 0x38a59d7c27b25a078176441e8222c88233b77843a539b7867a48277a73e43d22387bd3d182700079071f3a96e47a77858270003be38a59d3b17cd7b838183352d82780e7207b80003be38a59d3d360e81082e04c3fc0f08333fb8330000c212d, 0x3ff76738142d0d983700078e82729d7818340006e978e7c28270003be7b879d82e7b80003b62397b800070638a3be59d7b877579d78e77f78082760e7ba04c0f07864383fb7874330c13e13fc4021d84020007b877577f78070678e79d6e93be, 0x3f23fe61076742d3e904f2fe7703813e80d976928d39c7b57f183b0007580dc0dc00037537034334867683a0002d52d842d8390004027b87063be8348298382993a38340004023827cd8293b17b87063be8377c282881a3fd0bd8380003b13fe, 0x3c51167703e84080bf2752557b54150532450008293b170600112e0b301e64a1b66a16a035f64b31601b3cf2935cd0533004595f60f31512454db5c316c0530007580f30f300075701b01b0003b36f06f16f26f47606f56f779e69c25038a7a8, 0x3166bf3706d400812e0b301e8043756da35164b64a3416331d08062466520144027b830f32c6c138a3be1b63616b680983a6a16a05cd5db0547644265a08277cd3828381233a339c3a74597c22bf0dc6103ff63a42d38167e1f42fe83b4043e9, 0x144027b830f32c6c138a3be1b63616b68096a16a024529378152d8273813b17cd3828381233a339c3a77c22bf61063a42d67e1f42fe83b4043e93c51167704333e84080bf1dc2752557b53e31c40533cd4151427643d7053000455706001190, 0x64b64a3416331d08062466520144027b830f32c3be0532cc2d15d342d22024579d78e8272b23b83b639c49f82379267c0530008298382bf3a32450004557060011903166bf3706d400812e0b301e8043756da35164b64a3416331d0806246652, 0x4027b87063be8298387c23a32450000016bf3706d400819012e0b301e8043756da3163516a16a035f64b64a3416331d08061b636180964e2466524550148343be8390530530004557060011903166bf3706d400812e0b301e8043756da351, 0x39c42d67e2fe4043e97708103e840832c30f2557202bf29955c0530000016bf3706d400819012e0b301e8043756da31635164b64a3416331d08062466524550144027063be7b80537673fe22024579d78e8272b23b83b639c49f82379267c053, 0x3673377d70530003353416618096b63483676187d70530004550143be0538216390140004550143be1903166bf3706d400800112e0b301e8043756da35164b64a3416331d080624665270640205371f23120c1f28298253823fe61044e837767, 0x76071f7823806e92e82e02d552d8211a31ae1955442460000536bf00800119012e0b301e64b64a1aa0143418046336aa66181e3433486db6186827db7d73492450006bf00800119012e0b301e64b64a1aa0143418046333350533613666b468a, 0x4590002a72b32995e145500024630071f79d7af3a33000002463f27cd77122621a20c3b08292a72b329956930000075b21a21a0006f376041077571f3803a377f7827802467a246771d06871e80731832230f3be27127a2665b92460006f3410, 0x78170e7642932aa29d7105d971203b7137157167177194593ce3cc1b81c047d46720a5643a571a4670000402074975640003cc46771a78804056446700079d3b77843a57fb0405644670005a076441e79d7817827853a3789160822379823784, 0x30f57f56400075b2222220000011903166bf00812e0b301e64b64a1aa2453618043666b568a05368835f6a00141d23517c83006333676d335e6e22460996c164d3436db81e6783417d77756e979d77f2e82e02d53803a378578070645570d5a0, 0x42022a2c257615a00075715a13a0008297d93b11393e33e27877e823013a3d08277643d43d680e7891390007d93da3d780e7898270003ce3cc1b81c044482300022d2303e382100021520a2225647d73d38060002a72b32995697d7000318322, 0x141d23517c83008251236333676d335e6e22460996c112a6f682980644f8217d98236d26db81e6a613944413a1c015a2b32992302503c567e82e32230f5761390003182a75f35760003b13fd7510bd7e53bd2300007203da15a76415a0003d6, 0x6333676d335e6e22460996c14673b16f67d982982512312a80644f8211393cd15a5763da7221390002468292992b36f632230f5765760008103e115a0006bf00800119012e0b301e8044673b131664b64a1aa2453613666b568a05368835f6a0, 0x532453613666886b568a35f6a03517c824630013914171f22621a20c1f27068298255647d73fe44e8104197671d73fc7a17f44200390140000011903166bf00812e0b301e64b64a1aa2453618043666b568a05368835f6a00141d23517c8300, 0x7d719000022671f7606f620c30021a1f28255643fe44e8104197671d73fc7a17f44200391900001d26aa68c81e35f6db6a23511390000080146196bf34304901e8043483613666690530000080016bf19012e3160b301e64b64a8041aa0141d2, 0x32230f6052450007ba7f94190000016bf00801461934304901e62464b64a1aa05380483a3413486181393356b668280963224600b63334968d64835d6e10996c11903b16f68297cd57680612312a15a44f82124500071f20c76082922619021a, 0x12a80644f8213da7647224202c82c70392be3833885158197e40080000016bf00801461934304901e62464b64a1aa05380483a3413486181393356b66828096322461903002457756e979d77f2e82e02d57857804557067814597823cc419318, 0x5b70530000086c20140000086c300b0006bf00100801461934304901e63362464b64a8043411aa34883a61868234905300b13933580968d6ab6b663264863835630035d3646601902466e136a6c10992453d37203a379d7713b16f67d9829123, 0x33763846756473a0336ab0003b17737606c036736b6b06df09912a45c56400075945c45c00073d73e36f7416387433674670006525b736265e64e3554190007376152c700065261a3372be0006c56c437624500036f05313900000b014364362, 0x3b13d53e27e87897ea7647890007d93b13e37873d41443d080e7897890006fc6fd6fc00075a6fc6fc0008046f08040003b380400075775b1381380007603b12456ab6c66c112322d7b67f90006c633763e3411aa62c46703373b7d7000304419, 0x1c38a83c0003b17603d58046f16f28296f67d93e28017686fe18a6fc3ce7f77897ea8066fb6f86fa8340003fd0bd3bd8148060003a379d7713f24107203fe61083776738242d7692fe38104f38e1f439f2c84204087a17707ea0007608297d9, 0x6c07d97f93d52054481387bc83483d5a244e18a3fe1d73c57f73931dd4037f90007d93cd76083d15c3b43b53b21c782542a77b38383d0007d93cc3cd1c47603b13f25a244e3fe6101d776783c3c142d7b50bd3932fe3c540417f3e828d83d000, 0x8272507643d68410003b17737606c083e18a8400003b17733f27606c07d983d5a244e1d783c59d38283739c67e3c583e18a83f0006c11231b843c83e0002be3511396ab6c624531619169e69f35f7d75b733563e33a62c3b11237606c100b773, 0x7648444202c88270007203d98442c88450003a379d7713f23d384338152d39f4103e43da2383d938f03984400079d7713f20d90ef4068430007d93ce3b13c50bd67e7f64030c284200083f7608297d93b13d53e27877e87688403ce2301443d0, 0x3f27608293b125083c3c17b27b50bd1c638140427327c0be52e3822632654b74b80814b70007571a81a800083d7d93cd7607207224148460003e415a7608297d92308422508457688278270002307d93ce3e47608293b10197e82383d0827250, 0x82b3ca3e50007783a37607883e53a839d1457f84091f87d01d83fd67c3e50007887783f237c7603b17a64337703e54247dc0bd7d53bd1423cd3c61c43e50007887783f23a337c4090db7a67d13c574f1423cd7a60007d93cc36e66e3cd1991c4, 0x69e69f35f7d75b736e33568663563e33a62c83f15a8413e48278403cd76884618e7bc1381a84484b70103e53fe4b70003b183d7cd7607d93cd3cc7da3d53f21c48296f63fd7510100bd3c64014007d628d7527237b33e53e90d97de81438180d, 0x2313b039d7787ab77d79b3fd2bf0d77790be7641647a877a2814296c632c3044192262b332255f4b70001b86c177e28128100001c3be7780001411f237c3f27716ab0007606c07d93b12be3512c73161392457737f96ab00b6c66c11237c9191, 0x6e952712d7fb39b3cc6ec3c87724596e56392b20002b222049f6e822000077e22049f6e72b20002202b222000022070222000075770270200077e77f77e00077577e0001392457607d96f68294b715c3b43b53b27cd7711c782542a6ab38383d, 0x6c671e09337630441917933727a08e1ae53b32a63863f46747212d36b36734173a07f7866b06df03335962b69e35f0203df23822e21c4aa49f00071f79d3803a353b12d78678775c6f375f0f004d3e042843142f02002000071f79d3a93b8220, 0x6df3597d00002383512c724569e69f08535f21c7d737609322e4aa7d00006f341076071f7827a600071f79d3a315e78571d7b471e1797020004b771f79d3a338077e7802be3512c73161392453b83a92b201c15e1bc7857c628371d75d6f375c, 0x75b20620600075b2292290004b749f70271f79d3802be35131613924575d6f375c7a61000683cf40676339b7847fb3e42387d05b741936e33522808c6c662650469e08535f21c4a77d000035131613924533763836b7d01916c63043676b0]
private def sub_c_0_2 : List Nat := [0x49d11708a45811a1193b66b012a08a00066e65171f79d3a81097f84a74aa08a2064f911745811a1193b66b012a7f800066e65171f79d3a810934e3e438005b0817d14ae20b4f90e35865870f17f800071f79d3a82292064f90e358a5860f17d1, 0xe358658706a08a00071f79d2383a80fc7876c13a37af6c070238077e78013020b43a49712f0407b539b3cc3cd7ff4d112f00071f7876c15b779d3a37af6c070238077e78008a20613049443a12f0407b539b3cc3cd7ff4d108a00079d71f4f9, 0x3a378678477e7806e908107d45810312a6b032f2fa1190b859c1d34b020b2224f912f00075a07d07d0005b736e66e6b56dc65134835f7c96c171f3e477e78070279d3803a37b27066c02be23822821c3a81090fc7f807c08a05b0817d112f4f9, 0x1433cc18a1b847e08a0006c16c078477312345a12d3a839d7681443ce18a83e12f0005b73697c06cf50436e6b56dc6517c96c171f3e477e78070279d3803a37b27067af6c008a78678477312312f45611339c7ac0634d12d008a00079d71f380, 0x6c67d750469e69f35f12f0004b771f3e449f7027d070632c6e979d3a37af2f577e7803807b26c02be3512c73161392455b741936e33500b6c666e6b563562663e6c17c950434e6dc33a33e69e65168735f34834362c6bd67408a12f7a4786379, 0x6e913924512f3048177c55a045978176478841e3a582282412f0004b749f7027d070671f79d3a37af77e7806e92be3511392453e408a12f3048177c55a04597817643ce39c3c33d241e82245a8243b708a00012d0c10f17be45a0002c7316139, 0x45977212f0004b749f70271f79d3a338077e7802be3513161392457d06c07af7b208a12f5b74193356c662663e6c150433a69e35f62c47e0127ac0637b70dd3b64d12d008a0003ce3cc78818a1b83a57bc47e00070270671f79d3a37af77e780, 0x13924508a22033749463e6c63417c962235008a00037634463f6213414940002455b736236e6c666e7c93502200004b777e71f79d7803803a349f70208a6e57ba04c78612f3e47b123808a00071f79d3803a37867877af2206e97fb788600, 0x5877cd1c783d18a1b81c047d7d00007600996c16c03b177312312a45858700061869835f49f6366bc35e4b06e06dc3676616b335736e6604b70006af68b68833336733736b6414b000062763635d49f00031649419149700062a69f62c35f494, 0x7c54593ce3cc18a1b81c047d7f90007d771f79d3a377e7807857ba04c12f7f800071f79d3a33a93e17027b443304c4380f17d700071f79d3a37857c67d10006c62457606c16c019169835f3503636603723576616dc4b06bc35d34b6e26cf099, 0x49735169865c35f1914b73637d066077e71f79d3723577803803a36616dc6af4b06bc35d34b6e26cf7d17f96f375c7a66e57cc6390687787a240678a5a004d2922bc2c543142f2f02ce2fb5de4b70007d171f79d3a36e96c07067f86c17af099, 0x40678a5a004d2922bc2c543142f2f02ce2fb5de84a0006bd6bc35d84900012e0b336b4b06416dc3676616b334036e66084800073701e0b30b300065c6513517ff69f35f69e8470006186503397ff0001392456c67c935068234308a61862233a, 0x1392456c67c908a3506823434b784719131635169861a6a135f8488497d084a4b70001396c62451913163516a169835f71f79d3a338077e7807d13503636603723576616dc6af4b06bc35d34b6e26cf7f96f375c7a66e57cc6390687787a2, 0x6161396c67d019184835f7c935135584b34304968201e34884c84d6bc6bd34e84e00036b36764184d0006af6876dc84c0002c76786516dc84a6af62c03333a73b46784b0007c06dc3393406a884a0006a269f3518480003163516986a135f7d0, 0x2fa18a1b87bc3b77840fc10943c4530ce0e50b007759b45d0b82d000077e7807d171f79d3803a37f87b27af6c16c02b27ac0120637b70dd3b62d04d12d00006bc6bd34e84e0001396c608a2454b76167d019184835f84e65c65b6993484b7000, 0x71f79d7d13802d075d6f375c7a66e506808c0853c83cf3e423822821c4a72d000071f79d3a33806f375c7a606852d8074063c82b21007637fb7843c80007d12b271f79d3a338077e7806e934304901e6416c07067f86c12d07af7b232f3ce3cc, 0xbd40084f0007d937c77183f3f283c7606f63b132c32f7e445d7ea2f52fa4d180628328859c84f0008408464d10003817d937c77183f83c7608293b14532507873fd82b0bd8273eb8403e545d0007d938139f80e45300061635c35f34862736e, 0x3a315a47e78922d7b658e0008107603b282538379b4298510007606f67d932c32f06885023183f23415c3b43b53b282558e42a38377877d1db58e00075b2342340007cd7823f252d8500007608297d93b183c37c77183f84f3d325045d3fd0c0, 0x32c32f0ef6121110003fe42d76710d0007606c16c08296f63b135c35535108558e7713f283f77312304f45711411110d45804b8523d37ea32c32f0682f561204b0002bf2c40375168520007594574570007606c16c07d93b158e81085183f123, 0x3b16c07bc61200083f7d97603b13fd7510bd7d23eb8403e558e00083f3a33b11237606c16c07d981015a47e78922d7b611100004b3817606c16c08296f63b135c3553517711143f283f7731230d94570824580d410d2f511182e3d340a0d4000, 0x770007608296f634304901e6412bf2c40777cd85123123432c32f5610770007606c08296f67d934f34304901e6413483f283f11132f58e2508428403cc3cd01218e19a1c47da7b761247617213807758c47f13d0770007571721720007606c1, 0x6f67cd3b08512312262bf2b332232c55f0d400073703333a73b46707700008a13924500b6c67c94b76525b722035136e61631666e6b53551916dc84865135f34334804967462701e7c084e35c6416cf2d084f04b0d407704b0000773a33b083f, 0x18a61284f00007810419643a61200075a07807800034358c68258c0007c934e6e36e158758c0003b17737606c03040773762456833446162d03513553164671120834574b700084884b35f4670006bd65c69935f35e6a06be1912d0000760829, 0x3b131611208345785500069969a1d06bd6be35e8540002023b17737606c010407820d4468530007d93b18533fd7510bd7d27d20003a37608297d93b12508428332398530003f27d937c76083d59d44e84f39c1d767e3c58520003b17737606c0, 0x3040772450d44b758c6be34f68207810485234a3a37d26b02bf2b384f3cc3cd7da3d585315a32232c8568578580000487600786c03b17377731044528570007594524520003b17737606c08296f685435185549418e43a1491685f6856000760, 0x6f67d984f3cc3cd8467da2bf2b33d585a15a32232c85685600085368168234485a65e85a00085304901e3043762023b17737606c03642458595646be6bd34f85a00022d85985900079d3b17714106c11234488590007608296f67d93b13766bd, 0x7713f27606f63b130485685b3d37ea7f68068178560003a379d7d93b17714103d381a0bd7f64030c27f60007d93ce85a81015a78985385b0003f27608293b18123fe76763a25084285a00030437677185785407735162a3553b1104760078829, 0x25f18a19626707846985c0007f86e58580004b73766bd2456833446162d035535158c3164677c05046be3596e16cb37885600068367834458c0003766bd2457608587713f24b758c6be34f68234a6b08561f244e8371d738283c59d4b7000, 0x3897a52510c21c23e817e3e74071d97213f55da0fc4d050704016703224e5cd30b55815524a47316700070277885d6e563985d00077870279d71f3a36e96c07067f87c55a04597817643ce3cc39c3c341e82282485c3b73a579178845a3e485d, 0x4b73766bd2451676be6e37c934334e68216700070285879d71f3803a377e7806e930434f68234a6e137885d25071d5a071e8177af6f375c7a67741003c806809341d12c3e44063cf29229a76304d78722e14339b78443142f15f2ce0db2d6, 0x6dc85600033e33c63e4b700035535369808a00013924508a04b3763043625b707784d6bd4b771f79d3a33808561673b83a92b201c15e7857837d15a03c841d6be32a53b29234f02012d68243943778630678747320204b00020d31029a556473, 0x5d48600006c179d71f3a37af6c07d12b25a04597643ce3cc39c47e3c31b818a3e43d27bc45a3b747e00079d71f3a377e78025027a27171d71e32231859885f00079d71f3806f375c7a63c80680970793e43cf23320e4a585e0006d47c06af6a5, 0x7ea76725063a86300083c7f62b32a78603fe10d2eb5d40420c94568620006c46c67d185879d71f3a36e97c96d47c06d87bf2f28566163506822907cb34361862233384d62a84969885e7af2e82e085f70632231847e2b32a78608610002e82e0, 0x7608293b182583f86281060e3d311182e2503fd7510bd4007a83e90c025428d05138145d3e804f3324068620003b182512377383f7606c16c08296f63223188628632e08644d180627a2715982e88620002b32a78608640007608293b13fe, 0x35819169e22000004b6d42f22497c03736d808a4b761686122004b0006c46c66d47c96163506827ca6dc7c07bf66036e2906226187cb8568617606f682933384d62a8496896988623f27cd7713b08512262b33228658610002a721a31855d865, 0x75b2112110006c67c97d019184835f86135065e35565c6993487d00006828473438610006c67c965222035131619169e35565e3506828473432200005b76526c67c96d42f27c03557bf64e35068229066e7cb7ca63636d6dc36c6ca6886bc, 0x83f1233a37d22508403cc3cd0631bb1a61164dd86700019131677e6e971f79d7d17803a38588627068668177c547e8620007af78e8660008582b279d37c71f35135075d6f375c7a61003c80680980791251163e43cf23820e4a42112294fc862, 0x8623b17606f68677713f283f7b63d37ea7f64d18068178210003b177112383f3f27606c18683fd0bd4003eb81215a82e8210c07b64537877b60007713f27608297d925083c82e7b281238110d0d98680007608297d93b11913163510d458e, 0x8177b60006b07f96e06df34b8620006c619131635169812e0b300b33e8218493676b06417f934b6e082100086277e71f79d7d17f978037c3a38586f375c7a66397a206841d5a04062922bc2c504d43142f2f02ce2fb5de7f90005877710d4862, 0x2e886485f47e85f0002206c67c97d064e3506828613431913166883516dc69861a65b6616b23578218623678497b67d00007b677e6e971f79d7d17803a38585726397068177c547e7b60003b17607d96f68675727717b683f3d37ea7f64d1806, 0x2715987b70000123a33b083f0120007608296f62b301283f2268518653220120007d937c7608296f67cd7d23f211158e8408503223182503cc3cd3818640120631c410d7b70d87b53e828d0120006e971f79d7d13a385885e7068663223182e0, 0x7608290127713f283f7b72b32a786182e2508633fd2e02e80bd4000c025438145d5e604f2900007713f27608296f67d93b13223188643fe10d8637670d983c63a3817b286100001277183f3f27606f63b13d37ea7f64d18063223182e02e827a, 0x8333826c300075873d6af73f3345e66c20007406b26b36c26c33625e600000b29037336f2f229000004b2456c67c92207d06d48562f27c07bf6d808a4b764e3506822907cb6603437ca61862263636d6dc3336ca68862a3671918496a285f3b1, 0x8585722508177257247cb0003b17607d96f65728256c37403d37ea7f68178063e584f7b70007608292bf2b33b17731040786c06f67d985b84f3cc3cd7da18e3d543a85314916815a32232c5f67400008257d976083d5a244e85284f1d7837842, 0x43b85f00029030437624904b37336f65e0010086c234473a68368103363b6243516527b785b0007b771f79d3803a37cb3b83a92b201c15e7857835a03c841d01753b29202012d4394377863067874732027b700071f79d3a377e7806e970285d, 0x2012d3df78623822e2364ae85f00071f79d38037663630424970285885f75d6f375c7a63c806809b0933e43cf23822e2364ae85f00070285871f79d3a377e7806e96c07068660837c58175a04597817643ce3cc41e1a418a8228243b70fc116, 0x1a708306f0f800006f64a64b34106f00075a75806f0f818e43b06f0006c07738673d520521e44721e0006c077320221b4478670001120834474470007710d486200030437624971f79d3803a385f3b83a92b278575d6f375c3c809b09332a53b, 0x23085a5a21d783c3c559d67e38283786b00086286a85a85a0008623f27606f685a2307ea7f681785a0007606c03b17737d98103d315a8673d53e28347897684473ce86a0000f88693cd0f80006c077344718a8690001120831a443b447000112, 0x3f27406c37400000770012c786c35173c69a69973e7417433676bd6be35e86d00073773986c00029030424907785b24537604b04868134465e64e35561a65769933e35f8481918546b064135935b6be6e063685f3b17607d98623f221e0f83ce, 0x71d71e8177af75d6f375c7a63c806809b0933e43cf23822e2364ae85d00071f79d3a33803b83a92b201c15e7857835a03c841d32a53b29202012d43943778630678747320286e0003b17606f68623f27406c33d37ea7f68178063e584f740000, 0x37624934386d1676367403676b034a6e06df3781670006366276be35e34a8486e149f74000085b29030424904b7b774086e85d63816733e1670003043676b034a6e06df37885d85d00030437624977e6e971f79d7803803a386e70285d858250, 0x830786c03b177310411245174000085b24529030437624904b07786b16768334465e64e35561a65c2d069933e36735f6b06416a035935b6e063685f3b17607d98623f221e0f83ce23085a5a21d783c3c559d67e38283716700085b245290304, 0x3c86390683e47a24063cf5a041d1f429229a2a843142f2ce2e12d65d985d00074071f79d3a33803b83a92b201c15e7857835a041d3c829229a2a853b12d78678720d20221b5627b70007607406c00780837cd1c783d1961a418a475740000760, 0x6a66b57c03396aa7b700074079d7b770285f85d39b74000074079d71f3a37b770285838077e78085d7b285f7847a40830786c01961a418a47585d00085d0830786c07b710477311245185f0007407b770285871f79d3a338077e7806f37a6, 0xa800075a08808800075775b13b13b00075b1fd1fd00083d7cd7d93cd7603b119a68210407844686f00075718f18f0006003cc39b37c77e6e971f85878086b3a36e877286e7af6f375c7a606876340660000085871f63945986e0007806e786b, 0x37684835f6277b785b2457c96922c75b71047736007606f682983d3f26c00783a37d27b52bf7da18e3d53a843a85313014916818f86f19a3e415a1fa66e85032c4f91b138155c1180bf1fd13b43c08848d07f45749d0a813446a1c63fd4037ac, 0x8520006c018a43a48d0006c018a7736121fd00037c7608296c01c68526c33b839e3b03b43b27a23833fd77d85c0be7a81c60007cd7d284f1c60000a82b283d7cd0a80003cc3cd1c439b37c04b16765229024935131641934468368174069e355, 0x7b76dc6aa3402c75b77068660787b232c2f51fd3b73b63a57844260fc7a737d3793d248d3e42381434330f10a20de0c61097dc3d160b59766e0da0b411d40f2b75317be8022b70003a32502bf3c30c153185251353100078237d3792381613d1, 0x3c80680850933e43cf22e21c4ab5310002901674193446836810a81c671f3a377e78085837c2b77746397787a278a5a015f2b70002901674193446816830a81961c671f3a377e7808582b26e937c37624965235131674069e84835f62735504b, 0x7e438152d80e85c0003b18423c53fd0bd60b00079d7713f26c381015a7898532b700029024916765235131641934468368174069e84885b2457c937c0a81c677e71f2b28587803a32b73ce5317b27ac7a43c578467c0bd0a800071f6f375c7a6, 0x44b8720003f26c37607207221633da3d98537ce3e287100079d8046f16f27713f26c37608296f63b184f8707ea8066f86fa6fb6fc6fe6ff82785384f0003ce79d7713f26c37608293b12b760b85c2507e423038145382b87000079d7713f260b, 0x5b70a879d7713b17606f68293f21047736c00786c384f3cc3cd8712bf2b787032c18e7da43a3d513014916819a55c66e13b1b18733e50103fe04b0003cc3cd1c479d7713f27608293b125083c7b27de3818720d910d54f2f58730001e90cc043, 0x68174084869e35f62704b1417d970279d3b83b078576b3803a96f37a65315a041d53b12d7867870a83e02383df75f02004f04b0002022920f04394373094730a800004b16765229024935131641934468368174069e35537684835f6277b72c7, 0x69a3090003433486c52b700061a6522be33e5726af6b26dc29000071f3a33803b82b23a901c78576b7833c85a041d53b29212d7867872020a84394373064731670006f33c875f02004f0a800029024937685b2451676524193513443166837c9, 0x3513186d42f27c030309833e5b27bf6d853d62123313116919955c4a42a20795f45f400075830330300031669e74087000004b61a4196d42f27c033e6d86253536a06a274085b00004b01436f29062530935f8486a07404190006a165b7402b7, 0x33d6d853d6211858740de1096728750004e44401ca0b646f87400075818518500005516977e7803550852f23513162c774030a0de8484e421c2061c857a16d43e46d0a987300075a0550550001660683cf4061f443142f2ce2d623804b625870, 0x8568757c08773606346255017bf30987835b8796c93675010006e36e134a87900035a34b65a87800050161b0de50100073773873b73d3333606298770000fc5cd05516904b01487362587535131669e7408760003410fc7026d42f27c009833e, 0x4b0143558732f235131674084884c35f62c33a0770f253d4d71800f200075718018000004b01465261a4196d48562f27c036033e6d82b762535369a6a07404190007028580683cf4061f443142f2ce2d65cd05516904b0140fc8766524196d4, 0x59246f0c81e41ca50a44a0280f20001677028586397a671f3806f30683cf3c83e44061f443142f2ce1000db77e7803a37a25a077477878a29229a60015f7a53890c23e817e4077212d641375c7633b67843e72511d93f55015da4191095cd169, 0x60015f3892516f30687a63cf3c83e44061f41007a54310db0c23e817e3e71d93f540772142f2ce2d675c7637843b629a2924136e904b5cd1690555015da1094190f26258703512713186d42f27c009833e5b26d853d6211853508744400a10b6, 0x3a37a25a077438077878a60015f3892516f30687a63cf3c83e44061f41007a54310db0c23e817e3e71d93f542f2ce2d629a29278741375c75d04b3556255f433e5cd0f216904053d0f200077e78071f3a31677028586397a25a077438077878a, 0x3365b78740f20005726af6b26dc8740005da34a6507ff5f43366aa8730007c03406da6cb33e5f400034a34f6e25da0006c46c67c934368284e34850a00032f2885ca5010006b06df34a41900035c35a87918000016770285863985b77e78071f, 0x16770285860071f3a338077e78004b0146f37a67741003c86390683e47787a24063cf41378a5a01f415f4313897a50db0c23e817e3e71d985b0f22f236f28332c35131687074084835f18063441950163850a33a62c8736be3432b76c5650365, 0x3432b76c56c465036587600004b63431674084c0142f236f63850a33a62c8736be3432b76c56503653365b77cb87500016770285877e78071f3803a37b27068666005a07814597643ce41e1fd2c83b73a57847a737d3e43d22380f13d185b000, 0x7c087a87b6b574c74a74874687c74173e73a03362c87d4593ce1fd1963b70fc10948d8750002bf2c45d887d00074474587c00074674774600075874774700075874674600075874874800036536e6276aa33987b0006506187ff3366aa87a000, 0x6d42f27c033e87e6383586b06ca34a8750002e03182ef32887e87e0002a72bb5d587e0000f207816770270686685860071f3a36e904b0143552f236f32c3512f53162c774084884c35f18063441987536732f2fa5b78766c66ba34a6b76cb74e, 0x50488100036f36085687500071f3a36e904b0141677028580f270686685b87565287f62588035f30936f3608560f20006a06a274088000061a6522be33e2f27c56af6b26dc87f0000f285b16770270686685871f3a36e904b014875625870351, 0x3b85a041d0a812d2922a843943778630631978720221b5578840006d48562f26738827c033e6986a07bf66163435b6c91d06bd8203476be6603668830006d42f27c03536d88820006d473761e6737c067300065b8818810006a16993476c46c6, 0x1003c80681251163e43cf2382364b12132294fc2b60001ae1bc4728870006e92e82f588671d71e2b685832a2b600081f32232c2b62c15d62b60006e915e8586397c570688600071f7027853a93c888500071f3a33807d77f885853b7b47a676b, 0x60c00075b21f21f00036b3696e388700004b01465287565c68388135f6a01916c561a88333e3546346603666617c081d2b66e36e03672b600035b35465c65271f3a338077e78087866b2b67787af28327a75d6f375c7a609809a08e8872b2858, 0x69861a33a88171f3a338077e7806e96f375c7a66393c87741000687787a28742903e478a1251164134063cf5a084d63415f32276304d7878206b96e33897a53cb3b642f8870c21ba0db2e13e84dd17e4cc16e19f4fc60c4e121f2090cb1024f6, 0x8693b73a57847a73e43d245a60c00065c68304b01465287588135f6a08848852b260061a88371f3a377e7806e91916c52b660c7068667c581786e3ce39c3c38691a43b71251160c14dd3c41bb2b600004b0146528756a01916c58848852b2600, 0x3b62b277e78088863686d0fc8895bc0a223f50023f0003b179471f78e77577f7803b73a539b7847a73a937c7863e42387b116830f0de4d48890001241ba4dd8880008848852b260071f3a377e7806e97068667c581786e5a03ce39c3c3764, 0x32c76304d78714335b3897a53cb3b678442f2510c20db2ce2e13e817e4073e71d93f523f4cc16e5ce05416688a1241ba4fc4ce1cf0a152623f00075b1cf1cf00035b35f6a06bd63686d85436b09b0fc6b087435919f3540986e043d4c80b988a, 0x1465287588123f6af6dc6616b26b335736e66023f00065c68304b01465287588135f6a08848852b260069861a88371f3a338077e7802b660c75d6f375c7a66393c87741000687787a22903e478a1164134063cf28327a5a06342922a815f322, 0x23f35034767f6c55042d02b665e66b33e3546dc6346af35b60c8546366f37a66393c87741006b00fc84a33906809b0987787a23e478a1163596a83cf5a02922a86e07872364b22131fe4e523f0007581fe1fe00033736b6342b600068365c04b, 0x88a0002f271f3a338077e7806e98852b287460088663986e5a081f7063ce39c76481741e3c38228243b73a57847a73e43d245a8740002f288460c8856398742d000068365c04b01465287588161a71f3a338077e78088335f6986a08848852b2, 0x4040bc3863a378315e41a41d29a2b42c056b38600020d2272324a088d00007808b0964a04a000075a09609600075a08b08b00074974a33474c6cb74e88c00075836833436163733400073700474388b0007376af6646b33506dc61d64a64b341, 0x7357337340650003a137e0396e971f3a83e378f88d0eb3d243243388e00071f6e978f3d33b83803a903788d3e33dc4a04333cf39f4390ed3dc00071f3862383e24a000077577f78020d2272324a06f375c37b6e409d14538837a3cd1dd0c1141, 0x3dc79577577f78071f6e93a688d4a039f7820d50eb0bc3be06588f0003a63e42383a60007953b812d88e3d67950003b771f5273b83a91793860653d600071f77577f7806e76e86e972472d43272572e15e6ea72f3d66eb7306ec731065732, 0x3dc79577577f78071f6e988f3e379688d3a90d50bc3be79600071f3e36e979638f88d3a978f17943243343517d06837979600089071f79615e71d71e1793e006a0f043979600071f6e93a13a837e78f17972472515e75d0393ae4212c8890, 0x6e423220d2277f529a2b42c056b3a600071f7963a43a53a988d3a40007963dc79577577f78071f6e90d57900eb0bc4323be4337974357993a606888d38e3a42383a40003dc79577577f78071f6e97963b80d57900eb0bc3be7970653a688d796, 0x17a6ea6eb17a00043279943332d32331037b3ae17a0356ec3dc40604d43142f2e92d62f660717a0000ef17d39a3dc00042141f29a2b42c05f63ae0003a471f3b87823a612d53b3d63a83a600038477577f7806e76e871f6e937f3ae39f4a03e3, 0x4327257264337274357280ef7290ca72a06572b88d72c3d27640650003b16e93b70d577577f7800bc3be78f0eb43271f43343643517d37906806638e3950ca37e3961dc0ca0007756e977f7806e76e83a475c3a60d579078f0eb0bc7243be725, 0x78f0656f37980650006e971f38078f0eb43277577f7800bc7900d539775c38e39506543343643533279a3e33963d988d0393da06500038f3e388d7b13e40687e64063cf04f1f443142f7673960007756e971f77f3807800d578f0bc0eb3be724, 0x39715e25038a3be06803704f40639700043277577f78071f6e96f33a30d50bc39639039706831043539700075c6f34323da3e439023806839f43503532d32341f29a2b42c05f63970001453891dd3f14031f81d84313e21f739600071f6e9380, 0x41f29a2b42c05f639800011b1267b903703542141f29a2b42c050c39700075d38371f6e937e75c6f339778f3d33b738503739f2383e43a73e23df3860667b938600075d38371f37a37e3971790eb3b73853a339839700077577f7806f3724725, 0x3e838500038637e37e00037e1041073b737e00075d37e38337a7756e971f77f7803983903850d50bc39637e00053b75d37e37a4f538377577f78071f6e975c6f30683973b70d50bc0eb3be3967244324353e472532d32331023815e3cf3da035, 0x7b106840604d04f43142f0d60d600020d2272324f839600039706806675e38600077577f78071f6e93d33a30eb0d50bc38538500043206843532d3233100f13ae0353cf40638541104d0d83f03f125538500039f40641104d7654313f02550db, 0x39700009608b07810411b12646138500077577f78071f6f375c17a06537e1093857900370d66d53b612d3ac39679375f4393df0f12383e037e00003706880740604d04f43142f3be2e92d62f625041d29a2b42c05e239600011b1263863e3396, 0x12d6d53ac88d7643e441d23815e2507b13be06804f40639700038509608b07871f3977983b63a33b73a512d88d37d3793e414339815e17916217d41317d00039b3ce1bd1961af4853980006e978f71f6f33853b73a53b688d12d7b13e437d238, 0x70e71e71a71071271371571671771871917d0006f317d88e7983d63970006f33b26e971f17d78f79817d0006f33b83a912d88d37d3e33e223817d0000656e917d39778f0eb0684324354330eb00017d38506577577f78071f3b63a37823b73a5, 0x4bc2670ad0000483fd3920be4002672843983a40007594bf3980003b104810412637e39700004807809637e37e00075946437e00037e0eb17d0000eb17a0eb00017d17a17a00017d6f37756e971f52777f7803973d378f15e3a93b770d71d88d, 0x6fe0ad3d33a615e88d3e33e26ff3cd3cc1440ad0003a23e176403943306a4163a60003b36f06f16f23843b53b47693b23b10ad3a60ad00042b6f43a33a93a815e03439d3a60003b109604807810776e0ef37e3e610c0c076f0be45f0b50ad404, 0x38a76e2500c03d33e60ef0ad0003b36f06f16f26f476942b6f56f76f942c73777c0717624523a31073ae0006326310873a60007376dc81e6d761e0483b33b16f03843b43b53b23836f107808b09676909d6f23a442b6f46f56f76f96fa6fb6fd, 0x38076e10737e76c4343e60c076f0be38a0b540442c2676f43983a400014142b37c38a3910c03a40007376dc61e64a64b34161d81e6d70486d417d3973b23833b43b50f97690960783b36f06f16f20ad09d3a46f442b6f56f76f942c3a63ae380, 0x76416200078316237e38716200076f0be40426727b2844bc37e0007376dc61e64a64b34161d0486d417d3973b53b409608b0783b176e10776c37e3e60c076f0be0b540426727b4bc0b50006d43973b53b47690960480783b36f06f16f23b13a4, 0x2b42c050c0350004323850ec75c7990b50007376dc61e64a64b34161d81e6d70486d417d0780963973b43b57690ad3a40b51621411f242b3be3fd3910be26a4013982840ad0003b23b53b409608b0783a33a93a888d3e223877716215e3d43ab, 0x73973c73e74188b6150483673586b46b668e6526dc34d61e64a64b34161d35065f81e88c74874787c6d76d417d3b33b16f06f16f20ad6f375c75d3843940b53ff3836f442b42c03539038f38d03500012611b1043860d60370353d942141f29f, 0x3433486c50d60000487376d86d77bf67235061c64f33c3536252453713436c60d600000188a0ad5b736003504873761d35068064f5da6e36be49f3480b500003504873761e64a64b34161d3505da64f6e363734862763635d0ad00000188a737, 0x7c038400037533d6cf37e00000188a0ad5b73600483436c53482450b573761c64f34116262535f1620006502456c56c462563436516237e35c34d65b1620006b96e334a37e00035a34b64f1620006d40350487370d67c064a64b34161d5da637, 0x46c2672654012650007594b438400075809e09e00004800188a73773973c73e74188b0ad5b73600d687c7477480b50356383436b92456c574934a34816234b63433737e6603393846a66cf7c01620006c56c43656b63676b963834a33e6d36da, 0x8573b43b576976a3b20480786c03b173710776b77742b3fd0a338425f4014000be1070007370b534161c03504800188a0ad5b73601626be34a6e27600786c03b16383b43b53b276910538345209c0fb76a76b77739e39d42b18e1c33fd09e384, 0x76c76e4344063e60c00be38a3c376f40409e2673846f56f76fa6fb6fd6fe08d3cd3c46ff2531d83a13a23e42041da76423742049a03708d00037818d1c41c246c47f27809d08d4bd08d0000487371f242b3be3fd09e38426726a400386000760, 0x34a08d0007377600ad6c004807803500188a5b73601626be5da6c634a6e237885726563434461c0b565f33f0d661537664f35d69935167a10745237165036d6cb7c06aa3b238309c3b43b576976a3b36f06f16f23b173973c73e74188b386777, 0x4082b325442542914506917c3f33de3228651072046513396506603403566db2312bf32c55f06900010709d1626a135f08621d1a747b46a33724356e2040002721a408346a1620006a06a22721a408346a1070000ad03504885776d08d6e16e3, 0x2370003222e827a8162006616db6d333965066033f3566263746bd35e6a22e03182715982040007606c03b43b53b276a76d76938377137c77739e39d2261f242b18e3be3fd77b77d0be1db40139225f7ab0d705043076777976403942077a3a1, 0x23776742269c2431d73a33d320442d0d938104f3ff38f38c38e38b1442370007607203f21923880c28194043e91f225577042d42e4082fe2430007203fe42b6f96fa3a33d31796fb6fd6fe20438a8194033880bd3c57de6ff1423da764721420, 0x3d33b36f06f16f26f46f56f76380693f27602437673fe6f92042430003d33a33b36f06f16f26f46f56f76380693f27604222043fe42d42e0d92fe38109d04f38e1f439f03640842006a7a12430003b36f06f16f26f46f56f76380693f27603b1, 0x6083396612002f532c6072650003b10487370550df4522530007603d140d7707643d22370007607206380693f22371f21d73fe76719242d42e3c42fe0c24043e92557704081920002377607206380693b12438194033c40bd7223c5414237000]
private def sub_c_0_3 : List Nat := [0xdb69c19225038a7736c00483cd3c47a318a6ff0c21424043e428d0c13d03827b13222372557504244333d23f876406840c3813870ef39c1972532651e32d703d3ec4520a346938466058234025c1361ce5c252c1742370003392595bf384000, 0x13600b508d6736803507606f56f779e69c1922506380693f23b17670db3fe42b2377e074f4337704242370003b17603b36f06f16f26f46f56f779e7673fe6fa6fb6fd6fe88a0ad5b77376150350013606380b508d6736803500693f22e842b, 0x6f56f779e69c25038a3f23b106f42d04f7d53813e812d0bf0d938739c1c42530005b73222b36737376152e87c42006db6616dc33965066035606f2e02a73185d406f0006896a21121a708306f06f0003b36f06f16f26f473761588a0350ad5b7, 0x6150350013606380b508d6736803500693f22e84337704383222b33b17736c00486603401e33120e067b4522f52bf02403d5e203d00075a0240240003505be1ce5821e35d229d67b2f532c6071e30007603e94337704383bd3b36f06f16f26f4, 0x7704383227376150350013600b508d67368035069c19225040438a2b36380693f23fe4054242e87647d53ee40e4237d826840f0da3823a01f77c428d20003d66133903d0003b36f06f16f26f47606f56f779e69c25038a03738188a0ad5b7737, 0x6c073973c73e74188b6616dc3396506606085471361a80e00582bf32c5d655f1ed1ef6a71ab0003b104873767b6db6d305833f3564526263746c56bd0fe12c4e10580007571ab0e00000ad5b788a7603b36f06f16f26f46f56f779e2373e9433, 0x7707604333db1973b104817b3f53cf1e30565d229d1ed0a31c94c95851322314f71e30005965172591ed0003b10487374520a34695a82591e30005b77603b36f06f16f26f46f56f779e32269c73761500136067319225038a2b33b1638069773, 0x7704333b10c13f238a7d54082553a03d03db04f3873810d939c1971433823bd3cd18a03d4383222b37736c01ab3402006603512bf32c3395d66512cc4476a06a12751161e35fc1ef2dc55f53a1ce16f59816f0006737376153516803506603e9, 0x6150010486516614472003512bf32c6956a06a135f1166880cc1e955f2312292114fc4eb0fe14e4c91ab00008d6802373b36f06f16f26f473761588a0350ad5b70013600b56733507606f56f779e69c1922504046380692533c428d3ee2d73e9, 0x77043832203d38a04f3810d93870c139c1977d54082553a03d03db1ab6dc3396501e34476603402d71433820483512bf32c65c6a23562756a75fc17b3f53cf29d5f60564520a34695a625c2db5aa1ed00068968835f1e300018a7736736c0737, 0x6a62a73185f917b3f53cf29d5f30564520a34695aa23b2db5d903d0003b17600ad6c073761588a5b70350013606380b508d6736803500697733b36f06f16f26f46f56f779e69c1922372533cd3bd18a3f22504043c428d3ee16f2eb2b33e9433, 0x6803507376155b70350013606386730691922532504043c40c13f238a28d3ee7d54082553a03d03db04f3873810d939c1971433823bd3cd18a03d4383222b37736c00482d716f2ca2eb1ab6dc3396506603401e34471ed67b6db3563772866a2, 0x88b4043e94337704383222533c428d0c13ee04f7d53813874080d925539c3a014319703d42e4072e817b7c43cf20067b29d6612d85d23396506605471a80e005803d0002373e97707604333b13b36f06f16f26f46f56f779e69c88a0ad0b508d, 0x79e69c73761588a0ad5b70350013606380b508d6736803500693b119225003d0bd0c240303d0002373b36f06f16f26f47606f56f779e69c73761588a0350ad5b70013600b508d67368035019225038a2b36380693f23b17736c073973c73e741, 0x4037b57f10563810587f00d90ef3ec3f776743342d7fe42b3a13e11dd05800069c3ce0bd25040339c39d76906f42b1fc0e73e41dd05800025040376f38a76204f0683ec3f776743342d7fe42b3a13e11dd0560003b36f06f16f26f47606f56f7, 0x7606f56f779e69c6380693f27200e74043c58181f23fe61076742d3e92fe7704083e82550e70001d72430e70003837376155b70013606386730693f23b10bd05867d1d72430580003b10bd3b36f06f16f26f47606f56f779e69c3f225038a76f, 0x3566263746bd35e6a22a731886005800073761588a0ad5b70350013606380b508d6736803500693f27603b36f06f16f23b16f46f56f779e69c03d0580e72507a83c583b42b6fa6fb6fd6fe7f23c406f3fc3fb77003d0003833b36f06f16f26f4, 0x693fd0bd40140028d33b3f276006f3f43933e90513e83bc05875e3fc17e3322543ce4177b30e70006380693f276043377043243860205841d41e25206f0003222e82b30587c46502003396610580002e82b33227c42006db6d366133966033f, 0x7817a069c8130c038139f09d1d938e04f06840603d0006380693f27603b13fd0bd3eb1f240140028d33b06f0e73f43933e916f0db3bc7812543fc17974f06f0007603aa03941d41e25216f0007603b16380693fd0bd3eb15e0e70e70003b1638, 0x583fc4334380f117f06a37a06a00003d77577f78078e7a26e90b500188a0ad5b73600357376156806733500580580000b503500188a0ad5b73606387376153b176008d6806733500693f203d3fd0bd40140028d33b3eb1f206f3a33d3720252, 0x7643d140f2c60e761c34129650706a0003440ff5154e108d0e700075715408d00003d77577f7806e979206a72d43272e43372f3e973076773173673273573373406a00003d6e977577f7806e76e86ea6eb6ec0ad7736c004878e2503c518a612, 0x3a30ad6c077577f7806e90b500188a5b736003504873706a3b73b63a539b0fc12d7a97914330f14383227dc3bd18a1423e47fc0da4313ef2e80c17be2502b30583c40780d619643a7c42006d334a1036b96e26e13431c33786c685239f3ac238, 0x79437c71f3a378677577f78006a78778d3e42383a93a87b17b23791433cc18a0c26c00487812504030bd25f3ac7643d24334320580781962674690d600003d79471f06a39e3a93b877712d77678237d3797871427883cd1c406a00003d71f794, 0x78706a77577f78078d3e43a92383a80c20587be0f13d27647aa41c0580000d60ad03d79437c71f3a378677577f78006a78778d3e42383a93a87b17b23791433cc18a0c26c00482504033c425f8520f117c4350580781962674690580000ad03d, 0x7647ab3bb41e3d281b43317f20443806a0001f70d74083e617c05800077c0373cf03700006a03d71f7943a337c77577f78078678705839e3ce7a40377b278c7813be0560c23fb4030f11d83e10560000ca0560bd05600003d71f79437c3a3786, 0x79a38e05600003d71f79405606a3b877712d05600003d79405678406a71f3a337c0ad6c077577f7806e90b500188a5b73600357376150480bd77367c3ce3cc39c18a12d61239d3a86806731453503e42387eb03771d78171e7e938716141c058, 0x3306e20ca0002006db6d327666126a33965066035633f6263746bd35e6a22711a35290bc00006d48633966120006e2831bc47206a00075b01f01f00003d77577f78071f6e90567850d579078f0bc79c78e79843243343579943606833239538f, 0x74188b61506a0bc35182d26a23e65c65b55631b0d50d66a069530b1544915890410e760f0d50007376150012151e458d60f0e715400075b1eb0e70000d621b0d60005624910260d600075a02602600030d0ca6b96be3292bc22d5580d5000331, 0x60f15400019816a27657735165c65b31b0d600005675c6f304803d71f3d878276b41a41d0ad29271d71e17943743930653b0f137f20247368007935067337b17f4275b788a77577f7803ea27a3801ae75d6e90b503500136063873773973c73e, 0x41a41d0ad29271d71e1790664374393063e353b3e00f137f2024736800793506733b86e40ee42775d6e90b500188a5b73607376150d639a15449e6a10590265570d600075a05905900000104831b5775570df2a86a069511530b44a5890410e7, 0x3d878276b41a41d0ad29271d71e17975c0664374393063e353b3e00f137f2024736735b788a77577f7803ea27a1ae6e90013607376150d61322111e41cb21b51e6a16951e82e531b60f31c32530b5810d600005675c6f304803d71f3d878276b, 0x71e1790664374393063e353b3e00f137f2024736800793506733b86e40ee3ea3a377577f7800b500188a5b73600d665165c6a269a6dc33926a14d19865066055639a1153403560df4606db6a72834c107d6952bc7bb16a0000480566f303d71f, 0x6733b875d37b17f3880c16e40ee42704d3ea3a377577f7800b57376152513ee0d516a3512712006db27666114d1986dc33955639a6506600df35633f4e468909e5b50e105931b46009e00005675c6f304803d71f3d878276b41a41d0ad29271d, 0xb50013600357376150483512711a32006db2760bc66114d6dc3395565326506600df35633f4e40a05b50e105931b4600d500005675c6f304803d71f3d878276b41a41d0ad29271d71e1790664374393063e353b3e00f137f202473680079350, 0x6a269a6dc33926a6506601153403566db6a782d14d5560df4e44600f646507d6952bc7bb07d00005675c6f368007935067303d3d876b71d71e17953b4390f13b875d37b17f3880c10ad4373065b788a77577f78027a71f78241d41a2923a31ae, 0x6e43b817f2020da3c738801f0c147368067335007920e09e3c01433bf39a0d507d0d606a0bc82d26a65b15431b1321e41cb21b51e5326952e50f616a60f5920e505d0a044801f0001cf13851f16a0007582c90f600029230637f20247365165c, 0x3a375c6e606643742701f2381f76d539f42801501f00003d0563d876b71d71e1796f375c71f78253b6e60664390ad4373064275b788a77577f7803ea27a41d41a2923803a31ae75d6e90b50350013606387376150483e33e00ee0f178637b37f, 0x6db6d36616dc33966065006a2711a32e051e01f00035606a6a206a00035e6e235606a06a0006896a235906a00005603d3d876b71d71e17953b71f3803a301f3a73df12d0f075f7863e04281f501f00005603d3d876b71d71e17953b6f371f782, 0x86d01f36503500005675d6f303d77577f78071f6e90b50ad5b703588a7376150481ae3d876b3a338078271d41a41d71e29217953b01f2e804f75f4374393df3066d67872383e00f137b37f3b817f2023884730c16806733fa35027a29b200, 0x6f375c7c601c76b1ae3b807927a71d0a812d11571e3df4394277862380da3e043031b03506a1321cb1e451e5ef0430cb46303500083082f7d979d76b71d71e17914106a58006a00082f7d979d76b71d71e77577f7801411680de82d4f726606a, 0x36e68635766081d8876346ba33733519163e6c534706a00004b23f6252be0356af6b26dc03500068323f04b6252be64e35061a33e2f265c01465287588171f3a338077e7806e92d03166956886a07d06dc6613576608747d77f885853b5ea7b4, 0x19162b6bd6c41241ba3753470a00bc04056849b24e06e4c80bc00077e7806e90144ce0a152624a2635dc59e2d20bc0000fc18d4ce0a00006e26e137809e00036736b6b06df35907d00068304b0146af8566dc36f35165166f6616b26b33167c0, 0x6d43510773162c788460c88575d6f375c7a66393c87741002b20687787a23e478a6004063cf2835a02382922a815f76304d7871433897a53cb3b678442f0c20db2ce2e13e817e4073e77211d907d63833763462509e3596e36be35a23609a378, 0x2f23513160d66bd1546c46c66bc19135a8480d60002f209e6833471546e36be34b36667866037515400035934a8471540003162f209e35b3787ff6e33503594670d60007546af0d500003506a68371f3a338077e78004b01465166f6618757c0, 0xf20350bc6dc0d65b76b536e1920006dc0d506a68304b0148750d633763836736b6df15435116f6d42f20b37c05b27bf6426c936d34e6600d600012e75316f00031607d69f69e35f8823557ff84b35015400004b01487568363462536b355, 0x3a338077e7806e97068667b232c32f2f52fa87d5a081f4597643ce41e8692c83b73a57847a737d3e43d22380f13d11f20003653666c61ed0006dc6a67c004b0142f236f6b53395b76cf36d3596366b73652201eb00035562564e33e3506221ab, 0x6251eb00035071f38075d6f375c7a63c81f50680710793e462b3cf23820e2034921f50008852b260071f3a338077e7806f375c7a66393c87741000687787a23e478a11e1164063cf5a015f7631437a57841a61b14da1f50008848852b260071f, 0x6383393676616b07c06d435107731664280534b6df0f20001eb1920f203506a6832f265e3513503168472d01f50001920f203568304b0145b766f6dc6b53391ab2f265e36f3513503168477ff62288433a1eb34b1ed63636d6e06e31f235b1f5, 0x62550a7c36996bd35b0bc0000f268168235004b01403506a1920bc6dc66a65d7c06783556251eb64d65833707d6380350000486af34236066a1eb00064e65e35519200004b0140f268303506a1921eb8751f53551ab62564e34133d33e350660, 0x6af8566dc3516b368700636e3358841f268662b8856f375c7a66393c87741002b20687787a23e478a1091166004063cf5a015f7631437a57841991a64d31f700036b35536707d6df69e34f3516436c933d1f500004b01465261a2be8752b6634, 0x35071f3a338077e78085636f35163868700662b6868841f28856f375c7a66393c87741002b20687787a23e478a1091166004063cf5a015f7631437a57841991a64d32200006b06423593696df1fc00033e35535071f3a338077e7808756381f5, 0x66a6dc22004871f3a338077e78075d6f375c7a66393c810006808c0987a23e41090fc4133cf23822832c2374ac4cb2291ff1814f44d71171ff00071f1301684f92370e323700077e78071f6e94f95810ac0cb1d31ec59a23700075b1ec1ec000, 0x7803ce23b7ac23e0002b271f3a377e7803ce7a43c578467c0bd23b0000f204901e68168235035565404b0140356251f75b73351fc8841ff1f21ff0008852b260004b35562533e0f201468168204901e0353506541f75b733563e7c363f33d36e, 0x57423b00008388488577e78071f3803a37b26c02b260025023b8691a418a3b64cb43b14913010c4ea23b0008848852b210977e78071f3803a37b260078125023b86918a3b67844cb23f19a3c33c40c123f00039f37914323f00071f3a338077e, 0x3503556548848852b260071f3a338077e7807b223e8693a578414237d3e423b23b0000f26816823503556548848857068662b204b01404901e0356251f766a6dc5b733e04871f3a37872332382283a81090fc23f2c123b5a045976441e2b5788, 0x33533e63e7c363f33d1ff69e3513586c964234e1ff00004b35562533e0f201468168204901e0353506541f75b733563e7c363f66a6dc71f3808841fc35862b1ff6d47c06d823b6f375c7a63c806808c0983e43cf2332284ad1ff0000f2681682, 0x8667b232f3282ef2fa23e8693b73b63a578442614237d3d23e42384330f17dc3d17fd8027be2bb2c45d71ff00071f6f375c7a63c806808c0983e43cf2332284ad2430006426c934e23f00004b3556250140f268168204901e0353506541f75b7, 0x2432b27068667b223b60023e62b86987e3a578442681f41e14237d2c12b53e423322857423b0000f204b01468168204901e0353556253506541f766a6dc5b733571f3a338077e7806e91ff36f6d47c06d87bf23f35869e8848852b2600243706, 0x7642c139c41e2c82b512737d37978724e0183e401800036e23323822857324e00036e12d11c12751412700004b01435562533e1ff63836f6d47c06d80f268268104901e0353506541f75b733564734e64866a6dc71f3a338077e7806e9884885, 0x38004b01435562565433e1f75b766a36e3356dc1ff63864736f34e6d46487c033d6d823b69e01875d6f375c24308c0987d753b7b43b80a812d3df7862332382284ac12700071f3a338077e7806e97857067f88667b22b287e23e6005a081f459, 0x78423b6c07857f87b20992b223e60077312a18a1c043d24e0003803a37866f37a63cf06853b7b412d3b823b00062b3166af6866dc35f2202200006827c33486c61ff00068268150a7c36bd34f34e6e31f70000350f268168235004901e71f3a3, 0x55925c00075c6f371f79d3a33804294391f375f42f04d25900071f7873a338077e7806e97857067f88667b22532b27c581723e3e45a04593c323876439c3a83d245a25300071f3a36e97857067f88667887c586e25300071f3a338077e780786, 0x8e08525c8853c806852d2b27741003e476277860078a1090fc23821c5a026515f13621f1fb7a54f44ab19911707343f1fb00075d6f308e0854a726500024e2537a671f7873a37d78587b423520276b32a3b85a041d2590202c5292437306330, 0x4d28323715f42f4cb0401851814f248f4d71e11c80470ac0cb5a728600075a04704700063462535c2680002f20142b636b6346cf1fb26500035131636f71f3a338077e7806c563f34133663e62b22036707d6b069e7f935f24e2536f375c7a6, 0x69e0a835f0853df23822821c4a728600071f23b78775c04b0f268168204901e0350bc1273506747c00142f236f1f71ff2655b76f308c7a666a6dc0483a338077e7806e98853c806852d2b27741003e476241340677860078a1090fc2285a032c, 0x81f4597642aa39c41e12d11c1132c82b55112960001423a53d53e27732057ce21039d4f210920500004b0140f268168204901e0350bc1272f23513506747c036f1f71ff2655b736e22062b31671f3a338075d6f375c23b08c2867d77b48843b8, 0x2655b736e35104871f3a338077e78062b2202867857067f87b22b232c23e60018a2053e42962382283a81090fc4cb2372200007852b26007f877e78071f3803a37b223e6e97068662f532c36e35131678624e7846b086932f2fa69e87d35f5a0, 0x3a81097063506e912d3791433c30c13884030bd7914330f17d40577dc3d18523e80da40f29e50e5f75d310b31a1e14f657f0e329b0005a081f7642aa41e5702b52860000f203504b0140bc1272f236f1ff68234f63668104901e3506747c01f7, 0x71f7852b26007f877e7803803a37b223e7871423e42286e92f27068662f532c35131686b6e88692862507722bf6ed6ee29b6ef39c0bd0167a87b51d928600075775b01601600007c7852b271f6007f877e7803803a37b223e7871423e4238, 0x4871f3a338077e7806e96c07857067f88667b22962b232c2f523e78760018a1423e423822821c3a81090fc23743a07c2863b67844263d24330f10577dc3d17fd8020da3887be40f8522bf29e40e5f75d32e32d130831a1e12d257f60131c220, 0x1f71ff2655b726833562b71f3a338022075d6f375c23b08c0852373e43a73c80a83df22000035f36e23822821c4a72370000f20350bc1272f235104b68168204901e3506747c001436f1f71ff2655b736e26833562b35f68622034f63666a6dc, 0x76304d3893cb7a57840c20db1993e817e4073e71631d950109b28608f4a756f07f2ae4ad57122908f00075d2121341cd4ad52a08f2634c708f00075a08f08f0001161a64d32860000f204901e0350bc1272f235104b6816823506747c001436f, 0x35104b6816823506747c001436f1f71ff2655b726833562b66a6dc36e6c531604871f3a338077e78034f22069e8841fc8851f22b263977410075d6f375c7a623b3c86007787a210908c0687873e428378a2885a04134062382280162a815f32c, 0x3c82b263977410008c0687873e46007787a210941340623822801628378a2885a032c32f76304d2a815f78443142f3897a50db0c21993e82860f117e4071631fc4ad58f0471f159c04700022921457156f2af1fc0000f204901e0350bc1272f2, 0x59a2922a843142f4ae2e52ce2e102c5dc03500075a02c02c0000350f268168235004901e71f3a338077e78004b0140bc1272f267436f3517c03161f71ff2655b766a36e6dc26833562b08f6cf35c36969e6426356d08841f28856f375c7a623b, 0x3a30f204868168235003504764e66765e1926dc65261a6576b287533e1f71ff6341d06c56996b035f35b3546a26c988460c35988575d6f375c7a623b3c86e063977409806809b3e42367787a24134062384b128327a78a5a032232c04d2291ee, 0x1078b83308f0007d937c76008f0f215c3b83b43b282542a38377877d1db08f0007603f25a21f610d0f20002387d937c7cd3a37873a83f20471d97b514339c78812d15a38185008f0007608293b17a87ee0bd04700004b01477e6e971f780380, 0x6831db1923553502f28473511623161ee00065c10716235f6a11db0003913920be1270007d937c76008f15c3b83b43b27cd82542a38377877d1db08f00008f7d937c7603f20f23a37877d23e43a70477881423cd1c41457b50be381704782850, 0x1926526578758691ff69a6c58401f10000357d937c7606c082915c3b839e3b03b43b27cd82542a03738339d83d7787ab3fd39112779b18a2540d77790be0503cf0397a840817c1ee1c668168235007b19a65e19247661a33e1ee00025f18a6c0, 0x44e59d1d739c67e3c51f11f665c8696a06a135f1fc0006833b17737606c006a1923553502f28473511f285566f66e33a3396221f60000773b17608627736c08551f20000357d944e1d737c7603f259d39c67e3c583d3b104b0141c6681682350, 0x8832960002202633552f23512658482200003163b17737606c085574001e04926500088065a6823502630007d97603b104b01465e19265261a8806a06a287533e0491ff63401e35b0f863622000065b6993472140000353f27d937c7603b183d, 0x39c78929b0003f27608296f604b0142966525b71923551f62f236f35132c2f526584829b3506812b71804196ba5da32f2fa87d29600035f6827ff1808766aa6ba7c034a6cb29b0003f26dd76004b0148758122f28823556986a261a65a214220, 0x65b6993476c47d02c90006a06a135f2c10000357d97601ee1fc3a345329b76939c3f237c04710d6102fe3fe7678633b163a67e3e97703e828d7b51c43cd1921f61c668168235029d0001ee0351fc7d23a34537d929681015a7ba04c3e512d142, 0x7bf33c6213501ab6826601c633966129000061a29033e2f21fc0000357d937c7603b11ee3f21fc3a34537d204729b3fe61010d8637697672fe39c63a67e3e97703e828d7b51c43cd29d2c18696a265c2c91c66811ee00004b01465287588235f, 0x35169e2658551f268366f33a35062266e33929000004b03508f1ee6257d937c7606c082915c3b839e3b03b47cd82542a03783d3fd39118a0be7a825f1fc29035131669e1621fc0000357d904b08f1ee6258251fc7cd83d64e6d42f27c033e6d8, 0x7885f3a34537d23cc3cd6886931c47da18e7b53d53a84cb0bf85314913016818f29b15a44687e1fa4cf29d4f911829d0007608296f67d915a32255b2b37223da29d0007d97603fe61010d8637670102fe67e3e83e977029b0003b17737606c0, 0x37c7608296f63b11c63cc3cd1c47da7b53d53a80bf85329b15a87f0bf0006816823502d00000353b11fc7733f208f1ee64e04b6256dd7d937c7606c08296f60142906d42f27c033e6d87bf33c6213501ab68267266033966168c6c31c6870104, 0x8296f63cc3cd83d1c43a37d27b50477da28d29b87f5ea2db0003f27d937c7608296f65a244e59d2312263fe61010d1d739c7672fe67e4043e97708104083e832c3222553af2bf2b355f1f10001fc0351f17d23a308f45329d3f204b1ee6257d9, 0x7214e2091ca4a94eb0411e91ce5a507200075a0720720001321e753a30b0008633a304708f4537d90be28d3a739c29b3c414429b00061a33e2f26526dd7608296f687f5ea2dc00004b03508f1ee62529d61a33e2f26521fc3f26dd7d937c760, 0x2f20148753f27d937c8296f63a34537d20472bf2b318a8696956886a07d02dc3fe61010d8637672d12fe2d729b76904f23963a7b53823a739c32c3227f11c41971163d03bc3d527530b0724fc21f22955f0720006523a32b31180fe43a4d44f7, 0x1ba1252144dd1a70fe00004b2be6250146528756a265c35f0bc3090bf00003508f04b6dd1ee62564e1fc29d65261a33e2f22d00bf1f165c0720720006dd29d6528770357606c03b11fc7738552db08f1ee64e2d00bf68335065b04b62561a33e, 0x6d47c07bf8565643585b723f36e6601180000353f20727d937c7603b104b01465261a2be8752b66346252c10bf0fe83d44e59d8691d739c3c567e0fe0007d97603b17d20fe0fe0002c109e3591128696be6e33cc3cd19135a7da6c56c465a3a8, 0x6d87bf5501be1e90000357d937c7603f259d5a261010d2fe3fe76744e1d739c67e3e97704084043e82553af8100fe0728296f604b01412e3160b33512a721a3186d42f27c03556d862533c33e6211186383282bb14e55e1ca00075b22c14e000, 0x7703e828d7b51c41ca8691e91ee35184869e84c35f2e21a51f15b736e2ea1b054b1ca00004b6d42f27c03556d87bf62569e69633c4b733e83f6216386c53587c33476b06ca6c966080536d1ee0001c42fe36f8756d42f25b77c02f836e2ea1b0, 0x1a57ba32c7501fc5b72eb2b332207754b60d5d65641a805b63847a3372cc63453e35a0466bc1fc0001c42fe2ea1b054b1fc00006a84c2651ee0000fe0353f20727d937c7603b104b01483d5a244e59d3fe61010d1d739c7672fe67e4043c53e9, 0x3f27d937c7608293b12fe1fc7b528d3e83bc77017e7da7893a80ee3cf3dd3ad2521423c14183937b31fc0003a308f4530d73822fe3f27d937c04f3513167608292bf0477d26c06f63b10141c43cd39d3bc18a8690c228d84869e84c39135f2e2, 0xc94e80cc0000fe3510356b56dc66f26569e31a0e40e40000351ca3a304728d0fe3517d208f4530727606f67d95b766e6b527c6dc66f26510919a84884c35f2735c41700e44d70e40007607700ee3dd4251427673c62090003a30477d208f453, 0x3b17da3d53a82093e03e83d10db0507aa16333b7f440940e7ad4337c55b766e6b527c6dc66f26510919a84869e2732aa0e405b42305b00035169e84835f7c56b533b37c0cc1701517c45c404305b4c205b0002c73164d752e0cc23d1c85ab1e7, 0xec00017b1c439d3c40ee0db0c24244084040ec2554180e40003bc3880500cc0000351ca3a304708f4533f27d937c7b50be28d38205b3bc38805005b0001ca0353a308f4530473f27d937c7b50be3a738228d76010d0fe3511ee7d20728296f6, 0x86912d84869e3823a735f3551a56500cc0c228d1dc4003e63ee3d569b7ba0ee31a7670e47c53d13ec7645b76b540b1b06dc2aa66f1091c629f6811f71ff2d026b26862767429450010b0a70ec1307034ea21205b00052e5230ec0ec000758257, 0x6f604b0140c21dc4007ba7507c53d15b76b52551b06dc40766f17b1091c63e61ff7d52e354b2e50cd54d4d718f0a70000350fe3511ee2c73167608291ca3a32bf0477d208f4533b17733f20728046f16f26f67d904b1fc10d05b1c43cd39d18a, 0x2543fd3cf40e0bd0ee6023e94330a70000351ca3a308f4537d91c439d12d3828046f16f20a73c438869b09d3910a70000fe3513160353b11ca7d27607d91c43cd86969e84835f6501a53a308f45339d12d3a705b6101ee2c70473f207237c829, 0x7e50e40100003e97703d17604336027d640e3ee2c803672040f3817a80500be3820e40007d937c76039d3bc7e33c47d53e925443377040e6020cd0000351ca3a304708f4533f28046f16f27d937c7603b11c439d0a728d3bc7e33c43887d569b, 0x5b0000351ca3a30477d208f4533f28046f16f27d937c76005b6100a77b528d01069b7ba67e3c47cf7da0cd3e97707d43d140f16305b0003f27d97607677dd0db74f0cd0003a304728d7d23f27608293b13fd7513e50bd0cd7da3d5010142752, 0x56435f63862c3373396346511801f705b0000350fe3511ee3161ca3a30477d208f4533f20727d937c7608296f63b105b3cc39c86912d7690be84869e38304c3a839d7b535f1137c51455b73e47e511c7e87eb1dc0bd3e97d43d71612aa2b5511, 0x6603476c50ec6b56dc66f0ee2651183580b36b06ca12e35905b0006252f26d47c06d833c69e69611834301e0490ee0006d47c08565643670b36b06ca12e5873596960ec00062263f3470a70000fe07203504b3511ee05b36e5b71f207784869e, 0x142650ec64736934e6e20ee6936547ca34a6ba0ee0007d23a33f27d937c7608296f63b186986a3cc3cd87e1c429b7b50ee0006d47c01183580b36b06ca12e3590ec0000fe07203504b05b6d42f27c03556d87bf62533c4b733e6216380a7336, 0x7c035536e6d87bf6256606b533c33e6dc62166f0ee69e10b1c604901e11864734e64820515a87e61010d76929b39c7b51e905b0003a308f4533f27d937c7608296f63cc3cd1c47b529b01087e7ba10b0006d47c07bf36e6603506252f26d833c, 0x79b7797643d48290be7a81d839d39e16477a3de25f3a183d18a1276c01c66816822d007b20f19a4692400ee3552f22312bf56d07b00069e2a721a56a0ee00007203508f7d937c7608296f604b0143f20fe1ca3a34537d205b36f8756d42f25b7, 0x7c06616dc64d0d65b76b536e0d40000720bf07b6516dc0d40d65b76b536e07b00007b6516dc0720bf06a05b0352d066a6580d43552f20d40000720bf03505b3b43b808f7607d937c3b00377cd15c42a3918257782543cf0ed3fd7ab0d73b2383, 0x2f235503500003505b7cd7d915c42a3fd3b07608293b43b808f37c0373910be7a825f39e83d18a0726c004b0d42be1db6250720000357607d905b39e7cd83d18a15c42a3fd3b08293b43b808f37c0373910be7a825f6c007b1623160723516d4, 0x3f27d97607b252d7203da2c876442007b00079d7713f204f0d938107200079d7713f27605a21d783783c38259d05b0000357607d98296c037c08f05b15c3b839e3b03b47cd42a03783d3fd39118a0be7a825f07b1623160721c66572d0351654, 0x3b10bd3fd05b8046f16f27608296f86f67d90d483c86369b6fa7206fb6fc6fe6ff8007647ef0394200d40003fd05b79d8046f16f27608296f87713f26f63b107210d6fa6fb6fc6fe6ff14215a07b3817e40ef7f676f7f00d400005b79d15a771, 0x4464a32ad0ff1030885154580290290001301e146951d18511800079d7713f27603bc7e37d63c911300038f38c1451633ce0fe0000d679d7713b10bd3fd05b7603d94207f71dd4097a11f83ed0ee00079d7607717647ef0394200d600079d771, 0x1e77104b01436f1f756466a5b71ff6c56826813b10bd3fd05b8046f16f27608296f88576c07733f26f683c86369b2832f56fa7203d36fb7e46fc3816fe6ff8272028596c60ee1632c829e0fe3ca09d07c38238e23822801611326226c11856c, 0x35126569f35f1ee04b01436f3f26f67d984f2d01f71ff65e67435c6277c06cf0d402907210d6fa6fb6fc6fe6ff8270fe82e84202900079d7713b10bd3fd05b8046f16f23f276069b7203d30ee7e42c838152d0fe00003579d7d90d43ce84f049, 0x7677dd1f827465e7687de40836e38e17e08c09d0843f928d27c4c20fe00003579d8046f16f27d97603b17710bd3fd05b0293cc3cd3c13b969b7677208460d64091633da7f73d902900003579d7713b10bd3fd05b8046f16f27608296f83552f2, 0x17e3c23f927425228d27c52d4171035c838e05c0844c20190007cd3f23d33a37608137e43817677200517233e83bc0677223f84144173ce25217e3f910300079d7713f23d37e438176072035f7d93cc3cd8461c48717221633bd3c22d03da3d9, 0x1da3f90e23135fa58431c0c722921257a0190007582ff0c70007e365e72038c07c09d06744638e4170c71dc2a92b53f931359760923d2e356c5e11e805c00079d7718273bd3d91f84087604207647dd7d93ce36e3f23d37e438172035f1c4019, 0x31a32458606600039f41739923806638e05c00079d7713bd7dd7607673b105b8636f68046f16f28296f86fa6fb6fc6fe6ff82765e3f269b3d37e438172069f3167d93d94202101f87644080197e305c07206852d0853e64232a92b5252457]
private def sub_c_0_4 : List Nat := [0x5b8046f16f269b5b70fe84f2d06747c065e36e66a6dc04901e6826813b18637606f68296f86fa6fb6fc6fe6ff3f23d37e438172035f2f28576c07733ce3bd8277dd2020191632c87e352d39f25538c3f909d03905c38e41721c228067066019, 0x6f27608296f80297713552f235126569f1ee3f26f67d93b104b01486369b2832f56fa7203d36fb32c7e48176fc3815b76fe0fe6ff01914280007b84476472238c0364200190007602c803903672041e38115e40a38a03600079d7d977126569f, 0x2d96810784518720425ab0e200079d3b17717603d519a6dc07210d2653162f26c07733f27d984f18a1420496812d03dd01e6744337707dd7d44574233e83d140f0421612d95ab5492e50f605c19c53e0660007571b305c00003505b79d8046f1, 0x66e6b576f28d25227327c0be6dc3c43a019a1d97e83d50663cc7de1c47673937707d43e83d140f0e43831090e20572d035029c1805006342953356210190002f279d7606c03b177177354960905743a18e0fe62c0570007571840fe0007671e1, 0x26569f40140027328d44e8297d98430ef1140be82a3a01d97e806605700002903579d7713552f235126569f35f1ee8577606c03b17733f28296f67d904b01405b01983c7f682e4043c50728687b232c10d5b73812f52968430ef11436e2aa7f0, 0x6fe0663887d44140660007cd3f23e97707604333bd7206020e480080106600002901940140028d3552f203579d7713f27603eb2f544e3511ee7d904b01483c7f682e3c53c48122965b736e27c66e6b505738152d80e05700079d7603eb3e5771, 0x46d4bb19c08852c43c1a80e200075825b0660007606f67e33bc3e904e43377002160225440e04e00078e76072042d3e93ee43377002106633b4016027d802100078e7603e94337704381793e83bd79f6f16f27203b142b6f46f56f76fa6fb6fd, 0xc038104e0e23bd8062300512544533e882b06707240601900079d3b17717510c038109d3823fd7737d97600143e584f0496816822d01f71ff67401e07c19a65e2685646c55b766a84027c6c60e20e200018a6c048d0a40ff469066261479085, 0xe22ef2805990fe0006bf6c53280e200079d0c03817717607673fe5a26f63b17518062300512544533e882b06707240605700044e1d702900003579d7606f63b177104b0143552f236f3513161ee26569f02901975144e3eb40040128d273057, 0x7673fe5a27dd7d93ce8291c43c20fe7a83f972072217e1633da4083d91f80fe0000c079d7717607673fe5a27d93ce8046f16f26c03b17733f26f601428d05769b7203d37228712523da6822d039f65478786720269e6962e02713183488596c5, 0x7e410338139f52d78701638c38e09d0fe0001602523c210300079d7717603bd7673fe5a28046f16f26c03b17733f28296f60147a84013d36f86fa6fb6fc6fe6ff82720286769e6962e02713183488596c50e22ef2805990ff00079d7717603bd, 0x8638046f16f23f27608296f67d93b16f869b6fa7208463d36fb7e46fc3816fe6ff80014276472207b84442038c03603600079d8046f16f27713f27d97603b13ce3bd7677dd3fe5a20fe3cd7e384f6822d06540ff28d3c23f840017b69b75e720, 0xc038109d38207c68118a6256c077382928d04e19a48d0a44692611034792bb2542a70725e804e0006c579d7607207713f26f67d93b18633d32e02ef7e43180e23810ff75140082a07c28d04e52d47919a1030002712805990ff00079d771029, 0x366fa7200d63d33ce6fb3da6fc0ee6fe1633cd84f6ff6822d020265486769e6962e03183488596c50e22ef0ff04e0000fe03604e40104e00079d7710298630143f27d90fe0363e584f6823b17602d06548696963488406c52ef69e2e0751400, 0x79d77101904e69e26501900003579d7713f204b01904e76083c07210d5a282e7f66258296f601435187e6d42f27c033e7bf6383586b06ca6c934a34f68204e00079d8046f16f27606c03b17717733f28296f67d901402986304e0bd3fd6f869b, 0x4b01401965287561a03579d7718577603b12c104e85f6816822d00bc1f71ff65e6dd2c91d069933e69822035409d63421e35b2306c905b85a04e00035034765e63633e35b63409d00004b0140196528750bf6a22c935f68130904e000035, 0x4e00061a33e2f22be6dd65203579d7713f27606f63b13fd44e0bd3eb2dc5ea7207f68147e482a02138184439f07282b04e00003579d7713f27d97603b104b01965261a04e6252be33e6dd64e2f22d06c384f3cc3cd8712dc8683fe63a767019, 0x1465287501965c61a68303579d7713f27608296f63b16dd2c969821488309d3fd44e0bd86a3eb7c58068468690bc00079d7713f27606f605b86886a7f67ea81709d00061a65203579d7713f27606f62be33e6dd2f204e05b8687f63d37ea817, 0x79d1f269e84784835535035f84b09d00001968303579d7713f27603b104b01465261a65c87504e6346252c10bc2b609e3598876be1916c42148836de09d3fd44e0bf0bd86a8123eb04e00079d7606f63b17718068468690bf00004b04e6252c1, 0x6d42f27c03556d87bf66162533c33e0bc8754b76380a733966035064e6581540ec04b00001909d6d47c06616dc2f204e68304b5b76b536e3391ab0bc00001904e06a03579d77109d5b766f6dc6b536e1921f629009d00004e35101906a683035, 0x6de6dc7c17c036b65109d6da64135737433561863534e0bf00027667b6516277c03576da09d0006b06af62364b64a64404e36804e00000a0066b06af35104b61a64b64a64404e36806a0008096b204e00004b01403579d77101968304e06a09d, 0xfe0006b07607d98296c00d615c7717cd1c73b83b40ec08f37c83d42a18a0373fd3910be7a80ee25f0d60002890991c046c0ee0007713b00ec0006b07600996c03b112a77345c0d600004e0bf04b0bf00004e2760bf0bf00064367b6836af6dd, 0xdb0c21993e84cb17e0401851813e74f24d948f1d91c80b409752f1180006f375c7a676306840611400001c77885863911300079d70260010300079d24e7873a33802b23a93b801c78576b7838850a82352025a041d4394372922c5306330559, 0x15e71215e00075b71115e00015171015100075770f15100085877e78079d23e7b211c00070285871f78710379d3803a377e7807c07c16dc6626f375c7a61131007741146393c806808e2501090fc7843ac3e440641d1f401615f4313897a5, 0x19c3d21423a571a15100079d78570677e7806e971f3a325070d70e15115e71316071671717b7815a07647ad2c82b26003807f87b223e4337bd71c3d118478678471a71b19c0007872381423e418400071871917b000160715160000759714160, 0x2a73a81090fc4cb13070318f2114cf4fa11f16000079d7852b26001513a37af5a078145976439c3c341e8228243b73a51423e43d245a15e00079d7852b260071f3803a377e7807f87b223e7066e925070d5a070e76415115e71316071671717b, 0x34a1600006dd06a66200a0030090066b06af0bf36b4196416df6826812d06773372be34f6430d671f79d0fe16038024e17b1180bf00079d3a36e97af7f878570611c87e15e17b00071f79d0fe3a338024e70210385811870611c31815e18418a, 0x2112174ff06a0003426623606b36b28873646ba1b00007c166219c6826771f77c01ab3646d333734f6346d264336933f6421ab00063861a6b07c06d334a0d66826812d071f79d0fe34f38024e64817b1181ab00041916019c00036b3698876e1, 0x64b3410bf00006a66200a0030090066b06af6dd6de6dc7c136e0bf1ab68367b27665109d7c06436776da3573743756186c61b035034e3648050d66356a171f79d0fe33538024e70261663417b85875d6f31003c808e08512912c3e42282384a7, 0x3a306a0007cc25078a5a02922bc15f2c53cb2ce2fb5de1da0007d179d2b260085871f3a338077e7806c00996c17b223e1c01b818a47d1ca0007cd58706a00006a04e04e00004e1b304e0000bf1ab64464368234f1b30006b064434a1ab00064a, 0x33e0148756386dc6af33d3416601db3510773161541f51db0006dc6af36736b6df0d56c923f34f0b315412e7531db0000538751da0006c46c606a1ca00006a77e79d24e1ca7d17803806f37a61132b285806852d6003c84063e41f442f2f01da, 0x1ee3510772c769e62a1f533e1db00063862934936b3516b06df3163591f50006d42497c07bf6d86604b73506161ee0003556dc6af01462587533e63836736b6b06df1db63f1e93516d47c07bf6d86604b73471db00031669e3591e9000355625, 0x35984846735a34f6bc6bd3471f500004b1db2f23511396dc6af0771ee33763835c3671546df4196691f586256415400033713935104b1ee2c71f584835f62c34163e34763862479d1fb1f50002c769e62a1f53371ee0006dc6af04b3551db364, 0x3511390773161ee15484d1f57ff66966035f8488207403576e36786cf34b1540003162f23501f56be6e334e6bd3483474676c41911f50003503166dc6af2f20771f56341f646767882084a62c1f500034f6bd3763486c61f60003503162f209e, 0x6f61f530f32232c8623f22f52e82d56071f80008623f27608291f50298633d32f52e82d52bf2b32995e21f50008108627d97604023fc7b81db1f11f500079d7d977176083c07210d5a27f63f282e85c3b10bd0d43c11db0006dc6af04b1db2f2, 0x71f79d3a377e7808867a22050006dc7c084a6a862c4943571fc0006dc6af84d6be6e31fb6346cf24584a4971fb00088735a64f1fb0007ff66035f84864f8203578876cf1f80007606f68291f532c32230f7fa1f87ea2bf2b32995f61f5000760, 0x77e78020985801c1951ae26627a82d20900071f79d3806e98483512c788553170686632c32230f2f52e82d560720900013924504b3510771ee3161f282019171f79d8846c638060c36275d6f375c23b3c864f0930853e422e23821c4aa1f2000, 0x35531615484d1f81fb1fc1f263409e25c24e88520f2537786391f200004b3512c71f52051390771ee3552451f66783451f22097d185820f77847e6391f20001f520571d71e30f32232c77e78027a81c20f0003512c71f56c62092090003512c7, 0x37d3793e43d20163c345a2995281fc00073704800168061c8752b733c1f86251fb0003713736c61f80006dc6af04b3511390772c71ee1f579d1f233763835c3676b06df25c24e88520f2537786391f200004b6dc6af3512c71f579d1390771ee, 0x2382331f44ac42f2281e86685968701e103c4a521000075a03c03c00079d6e92e82d51fc2e02467f878570631832230f6051fc0006e92d52e871f79d3a338077e78031669e8848852b26396007067b232230f23e7f38693b73b63a5784426142, 0x7d93b184384439f38152d38a82b2712665952170007608296f67713b08517cd2b329932230f20c22655b21200071f79d3a338077e7806e93556af04b1fc7787af3007a226627a75d6f37a623b31669e71d08e09888471e3c806832230f3e4406, 0x1dd2e82d52e04552170003a341072079d7d93b17712172c84203d97643da22081a0bd1dd4031dd0003a34107202172c83d979d7713f27ea2d53d36f630f2e03183b17e43818352712665952200003a379d7713f27ea2d53d34106f630f2e0318, 0x2f23f277335519031669e07d85503333373b63873d87507d0006dc6af04b1541f26d42f27c03557bf6d86601fb2103b17606c02123f277319031669e07d85503333373b63873d8751540008257608297d91901dd5762178638337b8190000190, 0x36b3633666b06ba36d6430b307712e7532f21e93552170007370012c70b587535167061b00433e3586380b500015433936e6dc6af7d907d0481f203d7717cd67f1c683d2100007371f21f200061d85768067f3501f20007606c03b104b1f5212, 0x7782100003370b51da04b6d48562f27c03333556616d86252451f834304807d22015400004b6dc6af15436e33921079d0b52173333372203552f235131649488460c88520f6397780b50001fc62a3002200001543396dc6af0d51da63863f367, 0x34936e6868206be88719163424515400004b1da15433a3511ee2c731633784d2101f584879d20963409e35a6e324e25c25388520f6397781ee00004b3512c71f52053162102452097d185820f77847e63920900004b1f579d88460c88520f639, 0x80507d0001da1546381ee36707d2c700435107d0001da15463836b1ee3676df6b004b07d2092f20073553001fc07d00079d24e04b25c25388520f63977820900004b8563512c70063491ee0000b51da04b33715435133a3162c71ee84c0066b3, 0x35a0b500004b1f520915400007707d6dd04b2f20073553001fc1900b500007d1926dd04b73701e0330b333307704973b12e2f273d35587563836734d6b06df8051e96dc7530d507700004b1da0b515463836b07d73701e0b334904912e6b06df, 0x3557bf6d86721fb35007700007707d6dd04b0b53671542f23551ee3001fc19007700062462a87533e6381ee00007d6dd04b3511f531677e79d21078069e35587485801c1951ae26627a82d15400007d6dd6b00b53511543166e06df21084869e, 0x26627a2e82d55961fb00030f25029983c07210d2d55281fb00062933e6256163713456988496991ee0001d064134d1540003738750140b50006d47c07bf0778568770480010046736728753672b75da6be07d00007d1920772c73516d42f27c0, 0xcd7b583929b5280c000021283f3f27608297d93b12108103d382e2500473fd0bd3934003e928d0c07e305745d7de8400c000021283f3f27608296f63b130f1fb3fd0bd3eb2d52092995282100007606f63b18064d120900030f3221fb7f67ea, 0x1630f04d15f4a476642f3891301e12ce2510c24c028525d3f55915171662170007d185871f79d3a377e7806e97067af32230f2e82d57f347e2995282100007607d96f68292123f283f0c03803a37d211158e29984030f2503cc3cd06367e1c4, 0x3f27608296f605b1fb86a22c0002f20770b562933e07d6d47c06d87bf85687704b6256161542451f81ee0c077e6e971f79d7d17803803a32b285860021075d6f375c7a623b6397741003c809806807a7877787a278a3e44134062665a0238233, 0x2570002127606f622c2405a225786a30f22c0002123f27608296f65a22d586a1fb3a32995282570007603fe76710d3f27d93b137c04f38176939c2398697d23bd1d767e2400007d97603f210d37c04f38176939c3cd83d1c429b7b5239000212, 0x32230f04d15f76642f3897a50db2e12ce2510c23e817e3e74071d93f525b2d22e57f325b0007786295dc24a15654e16c5ce3031665bc51925d25b0003b17d921222c3fd44e0bd40040128d2577d23c53bd05722c0007603b13fd0bd3eb3e5869, 0x3a578442614237d3793d23e40163c345a29952825b00079d0772178826a22c18848852b260071f3a338077e7806e96d47c06d82f20b508a24901407d85604b6f375c7a623b6397741003c80687877787a278a3e441340626627a5a02922a8016, 0x78442614237d3793d23e40163c345a29952807d00071f79d38037875d6f375c23b3c809809a3e42382332364b125c0000772178826a22c107d85604b77e6e971f79d8847803803a38852b260025b7067b27af32230f23e2e82d58697f33b73b6, 0x20f32c32230f7782f52e82d560720f00007704b6d48562f27c08777bf6d807d0b562933e2172c188208a6a224963422c77e6e971f79d88425b7803803a38850072b236760009e3596e325c7067b27af32230f23e2e82d57f38693b73b63a5, 0x1f00075775b01a01a00079d7856f371f38007a75c77e78001c2831bc3a314d19855639a0df21725b5200df0006e91e80cb04444b25b00071f79d3a33806e91ec0d14ea44c03021700020571d71e77e7806e920f85801c1951ae26627a82d20f, 0xcc00004b07d20f04820571d71e5a071f79d3a338077e78001c7027857831ae17927a3a937b3b816775c23b41d53b32a02012d67f68078729215f3df43943742701f20e2022383060da1f43e043017f1f30cc0c10df82d26a3ee3ba1d801a3c0, 0x3806e92410a421759a1e80cb4e944b02b0a40002e52ed59a14d00001f2b207704b07d20f00187562904887761b67f33733e7cb0df0008582b220571d71e5a071f79d3a338077e7806e923b7867b27af45976478423e81739c3c341e82412d81b, 0x1f71f1002b279d6002055a07a641d15f3890c238075c6f385806840676378477e7803a37747a56397782833c875d3678756292c704806d08e8740984c046f18734005c13b19b5534a547553e0e08800840c84da17900077e78028371f79d3a3, 0x75d3806e94bc46e4be06e0301361a81830e03395534a20d21f08794f14ef03000001f85863907d04b20f00107787786c73c73e7417433678756e92e52e717946e1a80e055317900007d04b20f00107787786c73c73e7417436e92e70cb2e561d, 0x60007d2055a041d15f7a538963977828371d71e32232c04b20f00107787786c73c73e7417433678756292c70486e907a35061d0a45bc16917959a1ec2da0d12ed03008e87409846f05c19b54e03000071f1002b20c28583c879d3a377463975c, 0x5bc0a521759a1e80cb44b0d20006e977e78077828314d2b20d21a846e0a521743f59a0cb0d20002b26e90a42da2de59a5531e80cb0e044b46e0a50d20005d954e1500a400079d71f38001f2b275c6f37a68580684067633b677e7803a3774100, 0x68088029a2d60d202b1795d259a1692da2170a40a51a851c03000007d2057a641d04b20f0485a029a6f371f79d3800df07a01f2b260015f38910071d71e8583226e91e80cb4e955b1090a516917917900077e78077828379d2b26006e90d2169, 0x2da0d15d90a424215002705c1a846d7e70a50cb4d50d200007d6e904b20f00120571d71e01f85832c32277e78063977828314d6f371f79d3800df07a2b26005a07a641d15f7662ce3892923a377407787786c73c73e7417433678752c7048030, 0x301311e220e68061c88087929a0d259a1e80cb2e71791090a561d5a951d0fc34118d34005c13b19b58a0a47ff0c835f4cd0300006e91500a45530c80e01a04d217900079d71f13805c1a84d510a11f4d24fc1321500002b271f79d3a33806e9, 0x85832232c79d2b260004b20f00107787786c73c73e7417433678752c70485a071f3a338077e7806e97872536f375c7a66397741003c806841d77814340629215f2837661f47633897a50db42f7842510c22ce3e80f117e3e74071d93f507a14d, 0xdf0001301e15175911660d200071f79d3a36e97f87857af7061517c240245939c0a50006af6dc0486660300a40006de6dd1606342453043436c603000077e78079d71f07d01f8580cc2536393c83e477803027a01f0000df07d20571d71e01f, 0x5a029215f22814332c1f47633c23cb7a542f3b62510c20db2ce3f53e80f117e3e70ae0df03004830f2660d21790c758155b1ec02582644b0c60df00071f79d3806e95b059107a0c644b1790006f30687a666630f2660d24a258302507a3015ee, 0x37b3b86e453b0a83df4392383e017f3880c13e70da1f43c73ba1f301a3ee3c01d801a00071f79d38001f6dd6f308e23b7a675c0771da6293376af6dc6de3a377e7806e907d04b2b28586397741006003c80687787a278a3e441340625a27d247, 0x3c806830f32c15f3e440681c3893cb7a51f43012510c20db42f3e82ce17e3e71d93f517924530431d6c62f02bc5cf01a0003376346252b609e8872c10df3596a21790000842370df00001f6dd71f79d3a338075d23b7870df01c70288527d3a9, 0x6dd6de1da6293370a40a575d6f375c23b08e01a7028853a93b80a83df1792453047d16c601a00071f79d3a377e78004b07d01f6dd1da0776293370a40a51132505a07a641d29271d71e3806f308e01a23b75c75d6de6af2b2858639774100600, 0x7896fb8066fa6f818300001a7cd3f21837608296f607d04b84115a8274d18407c245310d2390d918300001a7606c08296f67d93b107d04b08f7713f277383f78783886301f15a8277c24d118300020285901f00007d07704b71f79d3803a301f, 0x7d04b2453046c618320c23183f7713b08512bf29930f32c55c18300001a7608296f607d04b7cd3f21833a37d21118407c223918300018301a3b17cd7738046f16f27606c08296f67d907d04b83801f8633d53e283480176883e6fe3ce7f76fc, 0x1f285703d68036e3506606503401872453626986bc84934b35d3726e26cf5876c618300063462509e8872c135f3596a21870000771da6293376af6de0a46dc36e1836346252b609e8872c135969a6a265135f69965034818300001a7608296f6, 0x6f63b119b7207f63d37ea7e42043818068358463d584514219b0001836dd07d04b01a1f500107787786c73c73e74174336786285767f6803508751f22c786806f19b00086244e1f105b19800001a07d07704b1da62933a3371838621f584d61b, 0x6291f22453446c66986bc34b1da6bd6e27f91e21f16616513758217b61f100084a3396cf6603721f10006a17ff1916511e200036c35d6501da0001836dd07d04b01a1f500107787786c73c73e74174336786285767f6803508751f22c73f2760, 0x3676e36e17f923700007701a07d1836dd86204b1f585767f6803501e21f100187786c73c73e7417433678756291916a02c162533e7b66bd35d35e6e32050001836dd07d04b01a1f500107787786c73c73e74174336786285767f03d680350875, 0x6f7ba81223918a1c043d2050001f11836dd07d04b01a1f500107787786c73c73e74174336786285767f03d6803508756291f21e22056a265135f84a62533e23734b1da6cf6e27f91e20001836dd07d04b01a1f500107787786c73c73e741743, 0x87786c73c73e74174336786285767f03d6803508751f21e26c56c46b93656602056e334b63437e1e200001a76009907d1836dd8623b112a04b1f500107787786c73c73e74174336785767f6803508751f22c77733f26c07d919b08f3a37d2453, 0x35e8486d47bf7c007700004b07707d01a7607d91836dd8778621f53f20012c786c1f285787573c68067f73e35003d74174336719819b08f3803a378606f7ba1e281269a6be2402056a06e26e11da01a00007d01a1836dd1981f104b1f5001077, 0x7ca3436cd6613571e20005b768f6a16991ed3656906c46c619119b00001a5b76e26e109e36c6b56dc07734f34e6616516807c035e6d46cb68f35135568607d62462c62a36f5f463818300003333a73b63873d36f07d00001a5b736c1da660650, 0x87c7467481f269033936d1ed6361f200001a1836b004b3492c735819b5b735e1f23391ed6361f200001a5b736e19b6290487371e23656c563633861c1f16cd7c074e66188074035f68874a74c1f20003406aa35433e64e6253441f10006c46c6, 0x4061437a57631a618d7844cd1f100004b34904879d1677028586e96392f52fa85b7062bf2c423724100032c32f5d82370007cd2052050006256163043441d06808572050006b004b18334900136f73786c73c2c735804801a5b736e6dd73e741, 0x6295b76cd34066188035f3566cc1f13623696256cb33e1f100001a04b3492c735800136f19b04834066188035f6906297371f16aa61c33e20577e79d7803803a31677026008582417af7a26f375c7a623b7741003c85a041d0681160fc3e415f, 0x3e471e29215f29a40614332c32f3893cb7a51f47632510c20db1a642f7843e82ce2d617e3e74071d93f52475d92a602725a4cd43b0711f100004016629825a0002da2de59c2470007cd8572050006b004b34904800136f01a2c735819b6901e2, 0x1f47631d90c20db3b63e73e80f025b00001a1836b004b3492c735800136f19b1f26b56dc69035e6290481f17c066188035f20577e6e979d7803803a31672417026007787af7a28582882836f375c7a623b7741003c871d5a041d0687871160fc, 0x1a5b736f62919b1f26b56dc69035e1e21f161d63634737668061c88020535f62533e33525b64e34d1e200004b34904877e79d7803803a31672417026007787af7a28582836f375c7a623b1003c871d5a041d0683e471e15f40632c5013893cb, 0x88279d6723803a31f162533c26261c6dc3506b564e36e1e200004b34904879d1677028586e92c735800173701a5b733e33c62961c35064e24385b7af7062c42bb2fa2ef32f3285d72620003731f82b71f10001836b004b3492c7358001048737, 0x1a5b707764266136c6dc6b507700004b2f226c6d47c06d87bf33e33c6383496c964234f0770770002f23558822c16a235927300037334201426c00004867334a26b00001a5b704b6b01833497370482c73581e26d42f26737c08802057bf6d8, 0x7b827c0c50c50000478046f16f27d97603b11dc7ce3c47e369b3e93fd0bd27c0005b76dc6b536536d3396362740001e204b2f226b26c1ca2492731e962507701e0b304912e16f8050d56dc0770006d47c07bf04b2f226c33e6383496c96d833c, 0xc57cd3f27608296f67d93b18388637e47c28283817208068358463d584514227d0007cd7608296f67d93b18103d315a0470c58382503fd7510bd3934003e928d0513bc0577b31454120c500015a3d38107cd7d976008f38004c78612d3a7, 0x1d93493410fc5c03f564234d1ad29043b08143d0b95ca53932005c5bc5372770b90001811664db5d00ae32081c2900001ad1774db5d00ae0c781c1ad0000771e204b3b17606f68297cd77312a6c00993f20c527d3a37d27c223918a1c043d285, 0x5a01e27a641d2c529271d71e01436f6293806f307128326675c24e01a1ca2746903596a01b619b35e33e33a5b77026007b477410015f6393c832c30f0681163893cb7a53e44062510c20db1a61c41f47633e83ed3b617e2ce2fb8883e76bd636, 0x6f33807026007b477410015f0681167a54061b11a67634db3b611d2770000771e204b28577e79d24e0a57803803a37877a61132505a041d2922c50b92b23a93b88850a82352024394373063305590b900028577e78079d3a304b0770a5113250, 0x29c23918a1c043d29d0002f52fa87d29c0001e23596a007701a5b777e6e979d24e7803803a37870fe7026002778587b21517067af32c32f23e2f52fa18414287d3a83e45a045976439c3c33d245a2960007a677e78079d3a311325041d5a075c, 0x3f21e27600996c03b112a7738296f607732c32f29d29f29c7f62a98063e52aa29d00018a1c043d2aa0002f532c2882832a92a900032f2fa59c2a90007cd76010d86307283c29f0007606f632f07732c7cd3f21e20996c03b112a7738293a37d2, 0x3442960000771e201a5b701436f1ca62919b33a27469035e0b904886c34a73c66166668067f73e3573507416607433656bd2963b17607d97cd77312a6c009929d81060e3d315a2ad3ce7892352024490b90002aa3cc3cd14517e3e02ad0007cd, 0x1ad0001e201a1ca2746903596a019b0775b704b77e79d24e0a57803803a37877a61132505a041d2922c52772b23a93b88850a82352024394373063305592b50000771e228500185736f68067f1ca34429d0000771e204800134a36f68067f1ca, 0x4061f43ce1007a50c26393cb0db3e817e3e71d93f54302fb2ce2c529207732c1443b675c75d78760001a5b71ca62919b2452b527430437609322e33a07106a6b569085435e3591166436a03410fc1a66422901ad43b0814ae43d21822311a4fb, 0x7704b3ce11c6f37a61133891006393c80682502830c27a53cb3e44134060db32c1f43e817e3e71d926630f1ad3733465c01ad00004b0b929d70285877e78079d3a338011c1132507a66f306841329630f1147843ac38941d2511e224e3c83e4, 0x3510b96256162963461ca62919b27430437633a69015435e6bd0b90001e20b92961ad2850fe0b90000b929607704b29d77e79d7026007803803a38581ad0a57a61131142507843ac41d15f1ad0000b929d70285879d3a338077e7801e224e296, 0x77e79d24e0fe7026006f37a67611131007803a385806852d2502832667743c84134065a041d3e432c30f1f415f4313897a50db0c23e817e3e71d95c03461ca24553106a22300001a2c135984869035f27419b00b36f1ad0000771e201a04b1e9, 0x10f25a64225a00077e7806e90ea0b825a59c43c2ed02d5de25a0005054e124a02d19f4712960000fc70279d6006340a02684ce35a1666426031760ea4e10a00001ca06a6c53653486502900000771e20b91ad35131635984835504b2962850a5, 0x685c007a3890c27a652d4310db3e817e4073e784835f62c0fc42f2ce79d1147843b608575c60001436f31601a5b73651ba1246b56501090a034125a34d5016422965054e002d19f48c0a000010f11a45145f06b29600079d6380714510a9296, 0x2505a07a641d15f75c75d6e901484835131629d0ce11f1170b05de51602d2af2a24aa4c421f0a94eb29d00050529d15629d00075c5054e002d19f48c29d00065087b7c034067625a00004b3512c70a56f377e78011326670285830f35532c283, 0x1144134065a041d6518053e43b678432c30f1f42922c515f04923814321c43142f3897a501e0db2ce2fb0c225162c3e80fc17e3e74071d93f55c007a2900a025a34f1096bd26834d50134129d64210f11a29645145f7b706c06c00077e780113, 0x31830f15e2a72995d10b90007c16616517c02006da3743576270a000001a5b704b1e20770b91ad35135531635984884c35f2232c70142850a536f77e79d24e0fe7026006f37a67611131001ca7803a378785806808552d2502832662747743c8, 0x5a041d12801604d15f2c54313897a50db0c21bf3e817e4071e229611a07e4612230007a675c5164e202f1ac48f1e200071f79d38035075d6f375c7a66e506808e0793c83cf3e422820e2384a11ad00085871f79d3803a36e97af70611c2e02d5, 0x34a71f06c7c16da3776741ca3743350fe70236e33762963f0b91ad61735622365022300071f06c20034a7c16da3776743690fe70285879d24e7871033803a377e7806dc6f375c7a61131007741146393c806808e07a2501090fc3b67843e4406, 0x4f81fe10200064363f34f3746602850006b034a3356420d671f0fe70285806c7c179d24e3801ca36e6dc6da3773746742236ae25a2000b964349f75d6f375c3c834f61708c07a3e422823820e4a12230007c17c02006da6273563576a225a000, 0x5ec5ae02f2794c502f00075c6f375d3693771281bf1e211a14c6170df5bb07a29646107e1ad0003501994d814c00077e78071f79d3a31132505a07a641d15f3806f308e77410036936e6506603563771281bf6171e21ad10211a4d813014c4e4, 0x7a52ce0db2fb0c23e817e3e74071d91632850fc10234f1091ad02f2791e261714c18505c5414cf0ce02f00075c6f375d3690df1e25bb07a1e20007a675c2905161e21591e200011a29646107e2900002380972334ac27900077e7806e90b40d1, 0x1020003356420d671f6b00fe70285879d24e78706c7c11033803a33421ca77e7806e936e6dc2237c06ae3376290b975d6f375c7a61131007741146393c806808e2502712663b67843e44134065a041d22801631830f04d15f2922c543142f389, 0x900004b6620060006b16dd6de0036e06df3690030006b16dd6de36e6af6dc00300904e34200a0066b00d671f1ca06c3047c10a002f6256343696421026ae36b1ad6606d234f00300033f37464362735b1ad0007c17c02006da64337435b627, 0x6ca63834904e00079d0350a56d42f27c033e6ca63834902f0007372c73512f200433e35863801800062501401a5b779d03536f3426d42f26737370482c77c01677bf6d870267233c85861c35064e36e0182436b56dc00a00071f14183d84f1c6, 0x4e547d04013400079d2b260001477e7800ab10f4e113e19f4fe5341cf0ab0001a61154dc1e20006c51ad04e35131669e1911ad0000482c73433516731ad0001023496df10200034d64e3696e035810210200034934d6531020006d42f27c033e, 0x41d2a88842928850686393c82b21007744063e46001141f414315f3b678443142f3897a50db2ce2e10c23e817e3e74071d91631026e36be6381ad1910711ba1246b91e25dd0fc0ab51213402d08045601800075a0800800004dc5121341a002d]
private def sub_c_0_5 : List Nat := [0x1096d043e2a11311695d32170800000fc18d4cd0800006e36bd35d02f00001a5b706c79d03501824936235164e3162c769e3461022456be19101800001a5b706c79d0353a377e78062500a01802f04e6f375c7a623b11335178725031669e5a0, 0x61c16734324125b70260069a1f87787af7a233e8581007742832886f375c7a623b71d5a041d0683c811411607a78771e29229a15f4063e478432c32f3897a53cb1f41432470c22511a60db42f3e82ce2d617e5d93e74070271d93f508061d49f, 0x36e33964e61d35068061c2b736f2f267133c1a000006c6e379d0356e034904801416767367f36f34d6c56ba0ab1340007cd7d12b20ab00001801a5b706c79d0353a377e7806e924936237664e34634462919b24533a02f34d6df3490482c7680, 0x77e78079d3a311325041d5a06f35b77026002777b410077415f2171147a53501993b67841c428610822300073766061d3403566d02170006e36e034904873762568061c74033569364e34334d6ba1e200004873762501401a5b76906966dc6b5, 0x1e26e36e034904873734d3506ba61d21725b74034369328500032f1517af79d0353496e967325b32c29c47e25b00073773973c6150486bf61e3396616667c034073e6d46da74136f35174374424562974562574733633e7486a674925b0007a6, 0x69067304874022300008001401806c01a79d0356e36e03490481341a02236a119b74036f67313400070285806c6e379d0356e034908062501801a5b73a31e22237af70628564e67f36e2416b52176d42f26dc7c02626d822300079d03501a5b7, 0x3a373704861c2626df6ba29035029667336f6296c502f33e0ab7d16cf85834066027725b70629000074034369329600004867f28574029000069365434328500036934b64e26200034202f3496df36934d64e24100001a68f6a119b33936f342, 0x3471a000073762501401a5b735d1a061d34768061c3483356ba64e34d6be64836f33e2f21a000073736562534161c3472626606ba37e1a000008001401801a5b706c79d03513449f2232411a029013400079d03501449f22362534101a5b706c, 0x41d2176be2906958848852b210077460011411615f3b67a51a68880180007a677e78079d3a311325041d5a06f37cc0ab7d16007b410015f1141167a53b61a68882900001e23496df36934d64e2170006e36e03491e200001a5b73651a02171e2, 0x4dd17e18f05c1a93e74db52c0ae0ae00001a5b769e0806b51346dc3516900800006d404e7c06256167bf34566013400036e1ed68c08000001a5b706c79d0353a377e7800180800146251343656b568f6dc6901a034204e0a56f37a61132505a0, 0x7fd3c48021a000001800b79d0353426c46c619131606c01a6b51343510ae0ae0007d185879d0ab60003534201a5b73a377e7800a56f37a623b1137cc1003c81140682662502831161253e43b64065a041d1431f415f7663897a50db0c21a63e8, 0x7845a041d14311d15f7a51a61b14da0ae0007d18586e97af1517062e02d547e31830f2a72995d11a90007d185879d0ab6005b73a377e7802776c07b215111c6c118a1b87bc3b73b63a578442611612514237d3d24dd3e41844337bd1a73d17dc, 0x2a40ae00001800b79d0353426c66c401a5b706c0801910ae3166a13516d404e1346256161ed3457ca65604e00001800b79d0353426c66c47d18580ab60001a5b73a377e7801913160ae36e1a01a96f37a623b1137cc1003c81142501163e43b6, 0x36c6b56dc6c684919b1ad37849f6c47d18580ab6003a377e7803163511a96d46f37a623b1137cc1003c81147ca0682662502710fc3e43b67844064135a041d14312b1f431830f29215f7665073897a50db0c22511c23e85ba4d017e1664075f0, 0x6b533961d5b736e64e35061c6800482f26711f133c62504e00001800b01a5b706c79d0353a33421e22176c46c67d185804e8496bd19b36c6b56dc0ae19169e68c3511a96d42f27c02436d803500001a79d03506c1e25b701800b34221704e6bd, 0x34385868066666135073e35761d74166088b1a027784970625b1a000004867f3431340002c704801a6906513516d42f27c07bf6d800c6721f12b700a00c00004873700b01a5b76dc6b536e33964e61d35068004e36f6c62b70ae00073701a6dc, 0x3672b75da6370350003358096b636036763801800001a06c5b70180357370480ae00c1a06d42f26737c07bf6d86721f162529633c6bb6ba61c26200c00006c0350180ae00c73786c73c2c704800b01a5b779d3a335136f19b6c46c60ab7d1134, 0x1bd15e2c40ae3b71041264400ae00079d7852b26001bd09615137437677e7801094401263b63a578442612414237d3793e43d21841434337bd0e93c33d17dc7fd0c10b60da3c45cb40f1610b82bd5150ae0007370040020bf61d61e001048360, 0xae7a623b1137872505a041d2c029a0b67028853a93b80a820d23243943731032d55c0ae0007a677e78079d3a311325041d5a06f32b285810077460011411615f3b67a51a68880b600079d3a377e7807f878570611c07809632f2b27b2600196, 0x5216643a1f10004460f40f54ea51313c1534d51a000077e78079d3a31132505a07a641d29a2c023b7877028853a93b80a820d23243943731032d55c0e90003527370bf61d61e2c704879d3a377e7802b76376c65da34f3586366526a134d, 0x1a00007ca20757d1a000073764b64a75c6f30707a681e64e0ad6880481690551a009120820769309100073764b64a75c6f307075d0ad0bf61d09169334509449809100004805516973764b64a75c6f30707ca57d4991f10910880f40f5461091, 0x71d5a041d71e2c029a0e92b28581007746006393c811406832810915f3e43b67844063897a53cb2382031f40c22510db42f3e82d62f60f117e3e74071d93f50915d33031a055628e5e21e80cb4e90910007370bf61d0481a0693345094208498, 0x2c700104879d3a36e96d40020041d235201864e3506710350ae0917af7f878570611c2ef32815e87e2bb6523466937ca6375da32f2fa2c45d709100064e0ad7370bf61d64a64b61e00104879d3a377e7806e975d6f375c7a623b113070787250, 0x70611c2f52fa32f32c15e87d0ae00073700c0bf61d86c73c64a64b61e2c700104809135136f6292b733e8096376c66b264e34a5da34f73e0ad6b036763674165237636587c34d6b57466b76cb74874e74a74c09100073700c0bf61d64a64b61e, 0x71e28828323b7876f33516e92b41a08856393c832f06832c2b27740b63e44062476001436a11f415f7662a842f2d62e95e120700077e7801132505a07a641d2b429a79d7d77b420d2273b80a843943731032355b1a000079d3a36e97af7f8785, 0x352086d40910003520eb6886b433520800077e7800eb17a6f375c1137b42503965a00eb0007370bf61d61e2c700104836f2b76376c634a5da34f6b06362072070002076af3676b46b51ed20700077e78079d3a30ae1132505a07a641d29a71d, 0x6d40041d20358793586902077af7f878570611c2ef2fa32f0e215e2bb2c45d709100079d3a30eb6b56b477e7806f37a61130e92502b28581007745a041d60011411e15f3b67a51151a61b14db20700000c73764a64b61e04879d3a30912071d2, 0x6da3576273751b06c625b0006dd6de36e6af6dc0033698876e300634d34961b0482c767f66533535861c63568f88034735f0092086ae25a24700020579d09138020800000c79d3a36e97370480012c761e0bf61d0916283432b734836f49f627, 0x7c16ae6ad20037735662768f3483476c617b6f37a623b1131007741143c87872501291097843e45a041d01615f7a51bf14c2900006dd6de36e66504861b6253042620063462b76c628e0006dd0a43642620006af6dc6666616510a07c020000b, 0x1677028583a36e92c70017c136e33561c2903372963586293646ba34825a6cf29d7af70685b2ef2fa32832f2bb2c45d729000037779d38036e75d6f375c23b3c808e3e422827929d0006d36e320034e64829600070285810379d3803a377e780, 0x15f7a51bf1c24e22c90003423640062b500033562b6266172a23476d36e320034e6362a40002a13493586b22be2a20001d03582a10002476dd6de36e6af6dc0030482c766528e33529061c8806263583476d36e320034e63628e00020579d048, 0x1f3d53e227c2dc00031830f5d12db0001dd7608292992a70ab3f26f67d211184031830f2cc2e02d55d111100083d23929f2cc0000ab1dd37777e79d1a97d11037803806f37a623b1136e51007741143c87872501293b67843e45a041d12b016, 0x3491e26d349f2002ea00028e2476af6dc6de6dd0032a462a62561630434500b2b52dc2de0002dc6986d33582dc0006c57c17c020025a6da6276363583576e369750a1dd0ab2c93b17606f68293f27736c02a729911129f2e02d52db81015a, 0x2ff04973b30136073d2f80006dd68736b35841930100001e0b304912e7402ff0003b17737606c00062f83586b06333606dd36b6df09912a45c2f800004b67b7c100626584c69e69f5643536aa2f80006c63482b72ea0062d061633533763e2eb, 0x2b50063486343352be33763562129649f3502a220028584c6cf30d6e979d8843a338088529d7af70611c2ef2fa32832f15e2bb2c45d72eb0002f87cd30d00000604b67b8572f86dc6af36036773d63373a0332f800004b67b8570062f801e033, 0x29d00028e7c12476af6dc6de6dd0032de2eb3040146ba6343483352ea0062be3376213502962852a287084c6771917c06c56cf30d6e979d8843a338088529d7af70611c2ef2fa32832f15e2bb2c45d72850007c16af6dc6de6dd00b2eb3421b0, 0x7c12476dd6de36e6af6dc00328e2856506603773566cf2003576a26873586e329d1dd2de6be3756366c52c90ab3b17606f68293f21117736c02a729929f2e02d52db81015a01f3d53e227c2850003420532de0006dd006682622337625030364, 0x2ea00025b7c12476af6dc6de6dd0037c06da29d25a6366c56273573566872dc3583046e36be6343430ab2a46821dd2c93b17606f68293f21117736c02a729929f2e02d52db81015a01f3d53e227c2ea0003743756c629d0006ba6c630428e000, 0x2dc31684c1912dc00024728e25b2857c16af6dc6de6dd0032b70482ea2a42003536cf3120007c12476dd6de36e6656602ea3772006cf2eb00025b2857c12476af6dc6de6dd0032ea6ae6d36cf34937735367a2a46340303042451ff6c62dc497, 0x2eb7c06da20029061b6342623460062620002c70487c13352906266178803743586366e334e2900007c16ae6d36cf3642ea3536342a43352c76303582eb0002b63642ea00025b2857c124700328e2eb3482b73126c50486342ea3042006cf353, 0x8510ec31830f2992a755a2620007c12476dd6de36e2dc0531b06656602b52de3776340066cf3372006221b00006dd2dc05325b2857c12476af6dc6de0032eb7c02006da2621b02b53486346272a43561b00000036dd6de6af6dc24725b2852dc, 0x6de6dd3776cf7c02006772851e220c28e29d49f6c525a2a449783f21a8510ec31830f2992a755a26200067767434234601428500025b00904871f7608296f67c16dd6de36e6af6dc6506606823773492de20c6cf6be29d3576c525a68783f21a, 0x482626ad6da7c06d323434928105314e2ea61a2f88510ec32f3282c42bb5601b000071f76082900983d14128e1ff6c583f15c7711c73b83b40ec6ab42a08f0373fd3912810be7a82810000032471b026225b00904871f7608296f67c16af6dc, 0x7672fe3e94047703e84082552dc00071f7608292bf29920c6f623130f32c55c2a400071f76014181085144e02905b4023fc39c28129000067e1db2810006dd6de36e6af6dc0486666652b72620002476dd6de36e00325b1b071f0097606f6829, 0x36e68619b35129000079d27d27d00071f83d2902a40ec02144e0298420d40007606f62eb10d5a27f63a30360d48140210210003f23b12dc0298633a30720d903641b3ca38184482b2eb0007607203f27d983c7f60725a244e59d39c3fe610281, 0x3a31396c42456c569563434733561735f00c7606f68297cd0c57d23f22577c22400c500038004b1e20080ab1912c16a024100c06324100083f3b11237608297d91916a13a37d258e2508403cc3cd0631a71bb1164dd0630006dd85613901a6de, 0x6dc6de6dd8560032471b004b13928e2623490d463827d3802900c535184c2eb0c500031619124563433562b35f00c3b17607cd6c07738552eb00004b0d427d13901a36e6902412450c56342a433e6cf0c50006506603572a400004b0d427d380, 0x30f31855a2900007608296f68510ec30f3182992a755a29000071f7606c083d7c16bd6e26d20993746c66c45876c11c71c01b818a47d28e0006af6dc0486660092470006616517c03576da1b00006af6dc85604b06c0d40486660091390006af, 0x2eb0000066dd61a6572b61913046c63120006872a23586166a235f2f80002471397c16dd6de36e6af6dc34928e34f35e6606873562906a22eb00020c71f7608296f614121a2905a244e0293f23fe10d05b83c59d7672dc39c2992a72813e9810, 0x2f879d8843a33808852b231323b11811800079d8848852b210311c6c00830f818a1a43b71160fc43b3130007cd2652f800024771f7606c083d1416af6dc0092eb6821f72d01ff6c52f83123583162650837711c73b218a1a438339d07c19a475, 0x6de36e0036ad6d21182c70a43583376291180006dd0c51396de36e6ad35e6d236b6af6dc1b00033491182a23586340303122451180000c535e1396d20033496da6dd6de36e6606ad6af6dc1b02eb8563167402d06811ff6c56361916c63042b6, 0x2db81015a01f3d53e227c31d00063462535b31a0006c46c53742f80000030c56af6dc1391b02eb7c135e1183573566ae2f83123583162c762b74034933f1ff6361180006bd6e23741ca3120006dd6296986a03048202b62f80000c535e1396dd, 0x6652f83776383370301f71dd31a3041ca6c66bc09e0ab31d77e79d7d11a91037803808586f37a623b1131007741143c878725012c3b67843e45a041d12801615f7a51c21bf4e21a90000ab1dd3b17606f68291113f27736c02992a729f2e02d5, 0x43377025460240e32a0001dd7608292a72990996c07cd3b112a7733f26f67d908f7d24532aa2cc3e52e02d57ba2db32500036e79d0fe24e7023808580b975d6f375c3c808c07a3e422823820e4a13240006dd6de36e6af6dc1391b07c131234f, 0x6173243b17606f68297cd3f22992a732529f2e02d52db15a82e2500670720d938145382b1a900076010d5a20473f28297d93b125032a3fd7510bd05140028d2543e840633206775e3810be7e439c7d30670007608293b12503fd7510bd3e93ee, 0x6dd6de36e0031186871a96906296a269a33735f3562620306166256602d01f63491180006af6dc1391b02eb6dd6de36e3581a96606d234f1a90006af6dc1391b07c16dd6de36e35637731234f6651a90066ae1dd7c06ce34a1ca67430431a335, 0x28600010919928628600079d16770285863926270626200079d16770285832832f6e92ef6392fa85b2c42bb5d72620006ae6ad3571f60006af6dc1391b06dd6873586902446a236b35f6346962a204834334a6b71a90006af6dc0c51391b07c1, 0x30c51181a96dd0536af6dc1391b06de36e36436b2ea6343352a261c63004866524720579d1677023a33808582627af11478423b2862eb00078770285879d3803a377e78010335f3507af7a26f37a61007743c85a041d3e415f0167a5286, 0x32f3282c42bb5601a900035831674068168230d6e979d8843a33808853242ef6392fa70611c32f32815e2c42bb5d730d00079d8852b23803a37af23b10011428612d3b63240006dd1186af6dc6de36e0c51390031a91f62ea2eb61a2c72de2eb, 0x71f83d21a0ec02144e02984221a00071f7606f631832882921a14e2bb2a755e21a00031684c8202650006dd1180536af6dc0c51391b06de36e0031a91f636436b6343352eb3583162c762b7402de6777c030d71f14e2347606f68292658510ec, 0x2aa60b30d0002ad0fe8587022ad0003d33b17607d97cd81015a6c009960e77312a2ad3ce7892022354492ad00021a7cd3f27606f63183288293b187e2ef2e07f60ff8063e50212eb00071f14176021a81085144e02905b8333fc39c28121a000, 0x78717b6f37a61131007741143c82501093b67843e45a041d12801615f7a51bf14c3360006e209e6e134f12c1c26603771281bf4e233200005321a7d92057cd2de2eb2cc29f30d1c66e268234f32a0007600996c07cd3b112a7737d92ad2cc863, 0x3e227c27c00079d7f81677b433600005321a7c132a77e79d8857803a33802b217b1036f37a623b1131007741143c87872503b67843e45a041d01615f7a533234a0482de68268134f3366d232a00021a2ad37777e79d0fe24e8857803a3380103, 0x7852b26007f81513a377e7801423a53d53e23d00340340000c51396dd6de36e6af6dc1b01181a926527c1870486655da1180000532b52de0062be1871870006dd0531396de36e21a32a3d32ad6e234f6652de6823363b17607cd81015a8533d5, 0x2ad79d24e1a975d6f375c3c808c1793e41a90000fe10379d3803a377e78024e2ad88537715111c6c00997b20341843e43a81091873b67844261283793d21434337bd3c33d17dc0c17fd3c40da85240f29e2c250e1a900077312a2aa18700079d, 0x30d8296f67d93d58017686fe2aa6fc2306fb6f86fa2c20007cd3b177312a7606c00992658046f16f23f230d8296f67d92ad29e3d58017e87ce7686fe3d02aa6fc7d26fb7e46fa3818356f829e00020223544929e0003e43e2202235449265000, 0x993f226529e2c28272aa3cc3cd8463e576819a1c41bf04725083c3c12817b532a1d928d7673937d47703d73e825240f2fe2d92f95491a900083c7d93cc3cd1c483d7de3c63a87d572374f32a00029e7cd3b177312a7606c00992658046f16f2, 0x7ab0d703738339d39112779b07c19a0504762d91457793a10390500003b238377108f7603a20392aa3dd17c4082d90007604337706022aa00071f7600996c03b183d14144e0291873c53ce2812650003771a93b17607d98297cd30d77312a6c0, 0x15f7a51bf14c1a90007cd0fe07c0006dd6de36e6501397c134f6d205028e3120500006dd6de36e6505da04813934f6d26e26867c105327c2b52de68f2be61a2d06811a971f14183d7606c026515c7711c78253b83b43b20ec6ab42a08f18a778, 0xa40006dd6de36e6866501397c16af6dc0506666616510a07c020000b6da6ce62735929d6a12de21a6832ad1a930d2eb05000021a07c2ad37777e79d88524e1037803a338078717b6f37a61131007741143c82501293b67843e45a041d108016, 0xdf6342472a20a40006dd36b3586af6dc6de0533642ea6343352a263004866620534a74079d1677026b73a38583432626967af75d6f375c23b3c808c0df3e40df0006dd6de36e6863586a168f6506296992b63373042450a46c634919134865c, 0x21a6a213900049f35d61834834f6371a900071f7603b183d6af36811b6e235e36d68621a6a111211813900008b0831af1a44411180000a464a64b6b36b23350df00000863c0c50000036af6dd6de6dc36e0c511868605035868f6a136b0a4364, 0x71f7608296f61410a40c50035a244e0293f23fe10d05b83c59d7672dc39c2813e98101392342c432f24713900071f7608296f614e2bb32856024700014102944e71f05b83c7603f259d39c2813c56af0df3680a40c50bf6e26e113961962d1a9, 0x27247033b0002f97372f900004861e61d3435da6be2f90006af0df3680a40c50bf0031392476e26e12d935e61834f34e61e6833421390000c50bf61962d1a921a6a22d900014e71f2342472470007608296f68510ec32832f2bb2c4560247000, 0x1c77608295a27d237a37e85c78780d3ca37f0003b17cd11b11276008b08381015a78922721b44d37e0003b111211b76008308b82722721b44d37a00071f76008308b82983d14115c1c78253b43b53b20ec6ab42a1af1a43833fd77d0be7a827b, 0x59d39c2813c53b111b83d11211838400013971f7603b183d6af0df3680a40bf6e26e16b936d2f936162835e68661834f34e6832906a133b5a202911b11210d1182dc37f2f90007608297d93b11c73ce37f3fe76763a3bd25028137f0007d93ce, 0x3e828d7b53843163586a16952c135e3616366c638638a34965707819610443f38b0007600480786af08b3b110411b38a38a00075946238a0001c464a64b18b2fe2cf0bf61e3492be68364e3471972d753c38600014102944e71f05b83c7603f2, 0x373587792541276a16a06952c17640392aa3cf35e0863613d43a10ed6366c61423de09537622f21d4a90860002f913971f7606af0df08b3b183d1410a40bf0035a244e0293f211b3fe61010d05b83c59d7672dc2fe39c0472813c53e91af770, 0x6d86db0782310ed44e0293f211b10405b83c59d39c2813c51af19643f0860007608296f68510ec32f32c2c42bf5610ed0002f913971f76083d1410df0a40bf0036af38b15c1c78253b43b53b20ec77133b6ab42a7787ab0d738308f31679b77d, 0x21d0003f27606f63b17f63d32a98063e50211390000df6af76008b3b111b0a46d41d21260961271270007594681270000df0a464a64b0036af71f14183d3b176008b1392f923408661962862d1aa3586c56a2348366665650660349356375682, 0x8046f16f23f23b129f13921d15a03882e0720d922f38145382b03800002969b3d322f0003f229f13921d7d976003806783303800029f3f27606f63b122f7207f63d30387e42a93818350380003f27d921d0677b822f0007606f632c82929c32f, 0x33a308f7d213945361938a34834968207810422f2cc3e521d7ba1390001af19643f22f0003b17cd11b1123f27608296f67d93a37d22bf2c41182393cc2f52fa37e2371390003a308f4537d97603b17ba04c3fd12d0bd39c4003eb01004c000, 0x66e66033735765e6cf34b2540003688206e26e161834e2540007608296f67378032390000bf6272372370006370bf35e6362370000030380a40c536f64a64b1aa1393166953581390000a40c536f64b64a1aa6c50df6af76008b3b111b3f27d9, 0x37c08f0371af1a43910be7a827227b47025400076008308b8296f63b16dc82521d11b1122542aa0480497c21f736f00863c01e25400010407845f2aa0007608296f66dc2390bf64a61e7c262368333e2546376e300836136f6c46c5347366618, 0x2cc29b7697b539c1396282376c62393163582c138638a34965707810422f0380007603b111b37f1121182cc7d93cc83d37e3f208308b6dc25427201e2390492aa2390006b064435927200076008308b8297d92543f27a27711c73b83b43fd3e5, 0x3496572f900064a3663756ad66034861e61934935268362331635033735864e2c12540007603b10df0a40bf0036af62763635e61938a38534f3496821390000df6af76008b3b111b3f27d90a40c500336f0383a338008f7d245304c21d61010d, 0x3753586276a235613900035762c3586a11120832aa37e0000bf61e61934935768366261835036b65e2f90000861270380df0a464a0031392546283523163586a12c13572f961e34968367a2be35064e1390000033163587603b10df6af38a385, 0x76007808b11b2cc29f22f7d238e0006a02be38c65e2d038d0001120832aa38c0007603b131611208337e38b00075946637e00061e67b3492f90000861270380df6af76008b3b111b3680a40bf0031396da6d93776cb2f938a34967737e62862d, 0x32f3963980002ef2bb3285d73960007f63d328828032f32859b39500038e8046f16f27608296f67d93b13ce3923d53946fe6fc6fb6fa6f88062307897f73920007d97603b13d58013940003b110476007808b11b82722720d44b3920003b1104, 0x82722720d44b39b0003b110476007808b11b22f6ff82722720d44b3980003b175138310476007808b11b3f28296f67d92fa2ef39525039839922f3c53950000bd0c24033990007d93cd3cc3f22fa3b17513837608296f62c42502810cd3e9810, 0x2aa0873837516f86fa3956fb6c66fc6fe3983cc3cd1c41ba1a639439b8467da19a04725038f4d43c13990727de7b53930cd28d7707d40dd3e87d838240f39e2f454c0dd00077883c04104203f6a039e00075a03f03f0003b110476007808b11b, 0x6363450dd1101163832aa0872aa00038338e3b110476007808b11b3f28297d922f3cc3cd8463e51a67da19a2c42504843a84f03c128182e0727de1643937b276740e7700e47ae2aa00034835f38e3b11048046f16f276008b11b3f28296f67d9, 0x7b0000861270381396db0df0a40bf00338a3492aa62838f67a34834f6362aa0000bf62862d3586a235662761834838f0000030df38a3490a40861270381396db81e6af76008b3b111b0c564a0bf38b3582be38d65e2d038c3926a135635e67a, 0x861270381392f938a2aa20a3496db81e6af76008b3b111b3f28297d90c564a0bf34f63634862838b3582be38d65e2d034507810438c38e39244b6a122f2250dd3cc3cd8463e51167da2503833a83a183c2817e507203907b3e90e440e7707ae, 0x52b17213808d1cc55e05a0001cb1cc3161cc0003162a76a06a12ab13900070285810311411b10411c08b07822f0dd0000860df0a464a0bf0036af3b176011b08b1270381396db81e2f938a34907b61867a38f35638b38d35807b0000030df0a4, 0x5635b623c0a200079d3a33800dd3b71167847861037027fb3e42383a53b685877e7806e97af15170611c08b7b20784262fa32f15e1af1963793d22c41434337bd3963c37dc7fd3d10c10da4033c440f1a748208305a3161393584d40fd0a24dd, 0x77e78035e63611605a75d6f37a61137746390680713ac25028841340641d32f1f42b415f29a43142f3897a50db2e92d62510c23e80f117e3e74071d91633f55e336611e0a25d20550de4925091c820a2a64b556823c05a0000c731e57d2061cf, 0x78478670285877e7801036f37a61137746390683ac25001641340641d1f42b415f29a43142f3897a50db2e92d62510c21a63e888917e5d23e74071d91633f55e317111e4da0a200079d3a33806820dd7847861037023b77fb3e4238622618858, 0x6e90df0a40c564a64b0bf0036af61861d6820dd3b73a57847867fb3e420305a62862d1aa3586a22be0a27af70611c2fa32f15e2c43966c52253661d26600ae38f6db2aa0006c46c536637566034734868361e34922500079d0dd3b73b611535f, 0x11c08b7b22fa32f15e0341af2c43e43961ff6c60dd0781963763473b73b67844261247863793d21841434337bd3c37dc7fd3d10c10da3c440f1612bd31e31613935865a6a12c111551238d0000831a448231e00007b70285808679d3803a3103, 0x65765e81e33e6d96db3521710002e92b429a2d63953163582be0af0af0000af6a10af0006a01160af1a61714d45d21690af0002c16a01a64da4d40af1315334f71cd0af0002a82e15e139500034870285879d3803a377e7801036e97af151706, 0x6af2aa34f63634862838d6f37a623b1131007741146393c80687872501097843e44065a041d0161f415f43142f3897a50db2510c23e817e3e71d93f50af2d06811ff17135831600562c36f3246776853523356db65e81e0af0002d064a2be61a, 0x12416140f1392bd51223e00079d3b77847fb3e485877e7802aa6f323e08b0781af19631e31e0003a338078478678206852d3ac76240641d1f42b429a43142f2e92d63952aa00007b70285808679d3803a377e7801030df0a40c564a64b0bf003, 0x4313353897a50db64e0c234d3453e817e3e71d93243282805c90af00079d3806c60b632400079d3a33807847861037023b77fb3e42383b68586e96f323e3797af15170642615e1432fa32f3d22c43c34337bd3960c17dc7fd3d16c63c40da376, 0x703e420320e49328600007b70285808679d3803a377e7801030df0a40c564a64b0bf0036af0af3490482c761d0dd35834f3b77846367867fb3483e462831e6a12c16a011623e7827b206852d3ac11377476240628628841d4131f466415f32f, 0x8587b22c17863797871841436ef39c0131247913c44337bd7d48521a77dc7fd3d14dd0da08d40f5121390130003163582c16a179d3b723e11623e00035079d3a375d6f375c23b0700792863c853b7b43b80a83df23820e8312860006f375c079, 0x12d39c15139940437661977e7803d24337bd7dc38d40f39876f0113c43e81c41a71ba0d82f42e454c0110007b53ee3863980007d80d83e840825538d0001513994046a111610377e78086b6e86e970279d3803a311c15e7726ed6ee3760343e4, 0x39c0117640d87670db7b340540d28d2554330391647b540c3f838619718b01530840b60429303b1e055947720a05557901100076479d70212d39c1514043506e93e94337bd4161647aa28d7b53ee19718b2d10d854353c5a10c60d800079d702, 0x7ec7d40583933f83e940c7b340530817c0515f223a0235b84542640555b30130000c570279d38064b64a61e3496833163582c12be64e2867063a311c15e7af85832f6e92fa2c43960343e41510bf6363506a06a165762361911639940401312d, 0x7801036e90c564a64b0bf3163582be6576a12c164e35e3502866367af15170611c7b22fa32f15e0342c43e43966953616c623e0113a839d1847da1a77863c37eb39c1050f90be7b50133d716129350250814b10e4d40110000be0f90bd1dc764, 0x61e34962361964a03933e67835235781d0510006192f93523576da03900061901385879d3803a36e90c50bf7af70611c0ae2fa32f15e2f92c43523966da6d935729d6270150006d41d235201300061e34962368361970285879d3803a377e, 0x3a33808580af61e6193496836230110156f37a623b1131007741146393c82860680717872503b67843e44065a041d0161f42b415f2a843142f3897a50db2e92e10c23e817e40772105162c6185e735810819911e2be1714d650d181024478011, 0x23b5a041d0a87872b44394372273230581a004834968234f63634862802417131635801100079d23b78738064a64b61e6193496832860243163582be2c164e05800021b2a831955d0240000860df0a464a64b0bf0036af07b77e79d702103780, 0x16340710500007b05838e2eb0d800079d29f2eb0af0000583d37b47f808b0783b13f238e39204c11b10482e22f0363e507b0007cd2b279d7858853a338023b1a07870580000860df0a40bf0036af0117cd2b279d78576b8853a33803b83a97a6, 0x116e236d6e10860a40c564a64b0bf34f1a961861d35e62862d6a21aa6b934268205807b0af3a33800d877e70210317b0dd7806f37a623b1131007746393c87840682503e43ac40641d29a1f42b415f43142f3897a50db2d62e90c23e85e317e, 0x3d17dc0c17fd3c40da8525e52bd2c651517c00079d8852b21033803a377e7806f37a611310077411425012c3b65a041d12415f7a51c21ba4e116100062364034214b00062763635e10e0006bf6b96e26e134235e68361834e1080000df6af368, 0x7cd3a308f4530477d939129b0100be39c0100006833686e235e6e109e77e6e979d8857803a33802b210316111c7b27af1510b915e0342d56a129917c11b1121181dc0003e43803a33763b73b678442612c1247863793d21841434337bd3c3, 0x1a223e0740003513a37608292a77cd08f4530477d23803f26f67d93b137635e2e004229b7697b539c1c47f13c412c28b28223e1a219348948209c0744c607400053817213808d05c55e4e32151204fe23e0003166a131823a00011b1121181e0, 0x7707d40cf3e838d7d540f5522fd0740007cd3a308f4533808507608292990477d208b3f26f67d93b13613426c63686e235e61810e36d6e109e1af1e06a123a2a73516ce0742db2d561010d29b7692d12fe7b539c1c418b7f13c453f12c28b282, 0x1a20007608293e27877e809c2520cd0003d73d476409c0007608293a33808500102500740740007cd3a308f4533808500477d23f27d97603b110e3613426c63763686e109e6e20743cc3cd3c12817da1c41c21ba7cf32a38712c0cd39328d4e1]
private def sub_c_0_6 : List Nat := [0x1427e53e90cd7703e80cd00076010d5a23f28293b13fd7510bd0e43e93bd3ee4337703e509c6021427d83e47ed0cd00001c28d3c47788257603b183c3d51450cd0f259d1a209c3a025209c0008257d93b15a244e1d783c3d059d14438239c837, 0xcd7b23818430ef3e676f09c28d0be2523c43a01c301d1456a10831121e01a23cc7de3dd1c41ba7677707d440f3e82fd2f455201d00022721b44d1a20002992d52a72e02db14500075b01d01d00076010d7d93b13fd7510bd3c54003e528d09c, 0x6a101d0008046f16f27608296f67d93b10ec5a20cd8066f86fa6fb6fc6fe37a3d58010cd0003b10ec11211b7608461180cd0003f27608296f63b11452506a137f1e03e509c00029f76008b7cd3b111b3f28296f67d937635e83c7f660b072047, 0x2c45b0410002d52e051b0670003d33b17608297cd3f215a04c82e2500670720d938145382b04c0000df6af0a410561e3680bf6190111083610c56e16e235e61834e6833426c614b62c10e09e08664a64b0031dc7cd12707429f01d09c0cd1dd, 0x7873b812b71d5a041d22712d0a812471e2b43df4394372382033233e002417f3316a13882711a30c13e70da06704151b2d32d261116a17205d4fe44813d0c44e053f18c01100079d3b87a675c6f375d6e91e40c84950280850414eb51264f0f4, 0x43943732332d55f0410001d26d335101d0000df0a40c564a64b0bf0036af3680860116e209e6e110561e61910810e35e36162c61814b34e6833426c637601d3d304c77e6e979d7d77f885878038075d6f37a623b1137b453b37b76b195266071, 0x6d208609c7027850410860008580b963909c00037871f79d3803a377e7807af7a26f37a60415a041d7021037b411415f1007743b67847a512b1251c41c21ba4e008600077e78079d3a31132505a07a641d2b42c023b7873a93b83c82272320a8, 0xef00071f79d3803a36af2b23b83a901c78576b8857830a823b5a041d3df4394377872b42a80d932331921b55d0d90006af2276b36b22280d90000a40116370df64b64a1aa0c53426c53662456c41e200334971f79d3806af01d3756a43516da, 0xdf64b64a1aa61e0c53426c53660033496196af6a10130d90ef0a56d33753526da10500070285810371f79d3803a377e7806f375c7a61136391141007740682507843ac40641d04d2b415f2a843142f3897a50db2e12e90c23e85e717e163407, 0x6950130d970210385815a0a533e6f375c7a623b1136391141007743c80b60710682503b61163e464f4064135a041d23820333504d30f15f65e43142f3897a507a0db2e10c28888363e816c1e117e6061a20006d33573526da15a0000a4011637, 0x7a53e44060c20db04d3e817e3e71d923e6232be65e33e03915a28b00034926630f64915a33e28332c5c023e0006952c134264e2be1d70000a461961e71f79d3803a377e7806e964b64a0116371aa0df0c50bf0036833493426496c56c4086105, 0x6d23751050000a461961e71f79d38064b64a0116371aa0df0c50bf6af2861d70d928b6270ef36628b00077e78071f79d3a311325071d71e7a641d5a023b75c6f30a461961e3800110df64a0030130d97021037b410077415f6393c80683893cb, 0x3503666602a43563726cf6d034b2c600079d78561961e71f6370c564a0130156e364915a36f0a533e6c56c42be36634765e2a434b6cf01500079d28b7850a461971f64b64a0116371aa0c50bf0036276181056a13470130156c46e336f34e67b, 0x1c949357905528b0001301e11c951d1c90001c81c93fd1c90006606a434e3516d21050000a461961e71f79d3803a36e964b64a0116371aa0df0c50bf00328b7f878511c7af70615e1050156952c16a01d76932c649f6e332f2fa2c4396015000, 0x6c534e17b6822a467a6f37a623b11336f0717872502712806d471d5a041d0412c071e2b47021037b431810015f6393c80e23893cb3e42510c20db2035c53ed3e82e92f60f128b5d63210c757e2c620a0e20004935790552c60001753035b425d, 0x79d3800ae2860860000a40116370df0bf0031a201535801d6e30866273663751050150000110031a20153586e30a461e08601d61964b64a6371aa0df0c50bf6af3571053660e201315a3510860003586496e361971f79d3803a377e7806e9636, 0x4073e77211d923e07a83613020620a4784fe49c14712b0315680150006196370c564a03915a10536f6c50390006e363736610510500061964915a36f33e6c43472a46cf67834b10500061e0c564a64b34903962336f33e08622567803900071f, 0x3a377e7800a464b64a0116371aa0df0c50bf00361e61901531600562c0d97021038580396833491e234264915a6c56b90a56f375c7a623b1131141007746393c80710682503b61253e44064135a041d23820304d15f4313897a50db0c23e817e, 0x1d20bf61d71f79d3803a364a64b0036af31662d0d97021031053496810dd31e10500070285810371f79d3803a36e364915a33e6cf03911c0a51e068131e10500037871f79d38075d6f375c23b3c807109a3e423820323649b03900071f79d380, 0x5807b0dd7021030393b73b678411c42612f1251157861843d23e44337bd3d17dc7fd0da40f2ab2bd2c851212f00071f79d3803a334935868165a2be0580dd3567021033b73a57846797fb0ae3e40a20a20000a40116370df366015348660375, 0x71f79d3803a30a464b64a0116371aa0df0c50bf0036af34836661d6603751d21050a26e36496d301d36f33e6c42452f86cf65f37833565e12f0a575d6f375c23b03907109a7d77b43b80a83df23820323649b0a200071f79d3803a368165a878, 0x41d15f7a51c21bf4e312f0000a40bf0116e349f64b64a6371aa6c563601571f79d3803a377e7800df0c56af0482c70020580dd36f7021033b73b67846d312b0eb6da6d93571296a217b6f37a61137743ac25041d15f7a51c21bf4e3105000015, 0x64e35834c65a67a3561470000a464b64a0116371aa0a26c50bf6360150df0c56af6e349f10534265a12f1d26d336f10500079d71f6810583a33800dd3b63b712b78410370277e7800c50eb6d436f6796da12835762d17b6f37a61137743ac250, 0x33566334c1a26db6cf81e00200071f79d3803a30eb6d96da35738f1a20001050a464b64a0116371aa0a26c50bf63601571f79d3803a30df0c50036af6811470eb6d436f6796da35738f1470000110a40c50031d236f6626db81e6cf35b36b684, 0x65e35067a35638f1056820d90dd70210331e0a20003166a03581050000a401163764a64b0bf0032c761d35834835063666333536b36a68e6ad3560a20000150a464b64a0116371aa0df0c50bf0036af0a26366c510514734904800261d66436f, 0x79d3800a464b64a0116371aa0df0bf0036af1d20a26c56c434836661d6603492f86820a76db6d007b1470390ae0a20002b73436602456c563437533e6cf1470000a41d200201571f79d3803a30110df0c50036af36f6db81e6cf0a234266236b, 0x3b80a83df23820323649b2c800034834e6362c60000150a464b64a0116371aa0df0c50036af0a22251a20483422d028b17135831600535236f6770a200064a62d3586a235f2be64e28b00071f79d3803a30c50eb1a26d436f1a200000201571f, 0x3371d26d336f33e14765e34b3720000bf61d2c86496e36370c564a64b3426c53666603751d26d30a51470393210006496e371f79d3803a36370c564a64b0bf0486823426c53666603751d26d333e0a56cf75d6f375c23b03937807109a7d77b4, 0xbf6af0020a26e36492c62c805807b0dd7021033b77847867fb3e42382033213726c549f37a0eb6d436f67a6626d935733781e62d6a265e17b20e75d6f375c0710794920020000c51d26d336f37a0000bf6376e32c66490c564a36666066e375, 0x27d2393a301500076008b8296f67d93b13520966a12901dd7cd04c3f211b1261452cc8630a260b3860001af1bd4430a200034236f6836d234e0150000a40116370bf01500262761834800200001571f79d3803a30a464b64a0116371aa0df0c5, 0xa40bf62701163761834861961e62c00264b64a1aa0df6af0151d26d337a01d6c46953476830d47cd27d2393a30150000116e30a40bf62763761834861961e0df36662c00264b64a1aa0c56af3756a40156c43476833866da3510d46957cd, 0x3520963161d73426952901dd7cd04c3f211b1261452cc8630a260b1d700031668367a3501d73586e36d234e1d70000a464b64a0116371aa0df0c50bf00362762c61834861e6190153583496a16832be0133473506c465e36f81e2f92546d9015, 0x6c436634766038d0000a464b64a0116371aa0df0c56a365e36f3506c52a43662f90006af0030a464a0c50df01164b6371aa00261e6190153571d776008b3b13426c53666a40d47cd27d11b38b3a335123969525400076008b8296f67d93b16da, 0x61e6190051d21d73493426d30d47cd27d11b38b3a335123969500500063768362367b33e36f6cf67838d34b2f86d01d70000a461961e01500264b64a0116371aa0df0c50036af3571d725468362333e2f92be38d36f00512721a7cd0050006c5, 0x3491e26496d333e0d46cf7cd04c27d3783f23a338008f7c245361010d29b7692fe2cf2fc7b539c1c418b1c15432540000050020a40116370df0c50bf00304861d38a2b77cd37a2471d70000df6af00276008b3b10a464b64a0116371aa0c5003, 0x2813c53e98102fc6c51ff07810422f38f0000c537a14e3282bb23432f2c45602fc00083d76008b8297d915c1c78253b43b53b20ec6ab42a1af3833fd77d0be7a827b2676816822c63486e36c52472f900007819626746e2670007608296f67d9, 0x1f044f4ba05f0545935cf2480380003b103b0c31df4b50a30a30007608293b123d1c80a34e40a30007581df1df0007580c30c30002062214a122100076008b8296f67d93b16370c50bf83d2f95a244e0293f211b3fe10d05b83c59d7672dc39c, 0xc56c56c43663481ff66062238e0783921042f822f6db6d03cc3cd8463e51470387da1c40472503786b93723d583c3c128165f7b27b532a3810be26028d28a7673933827d47703e83d10e416338340f3a01257d52f440e2932210a35a40d304a, 0xa464b64a0116371aa0c50bf0031d21d725438f7cd04c3f211b03837a36f32f6db66281e6cf36b65e2d038e0783921042fa22f8462c43960380000023b16af0df0030a401164b64a6371aa0050bf1d21d725438f7cd11b3f204c76008b8297d9, 0x20df0057cd38a3b16af11b12703801576008b0a40116370c50bf00334236f0a36812d06822c66e328b38b17135801500004c7cd7603b10c538e3856da6d935735662d6a22eb0a300036637534866005f0000050df6af00276008b8296f63b1, 0x1583d0a344e0293f212711b38a0d305b83c59d36f34267739c0961262810a23c500200076007883d08b7d93b15a244e0293f211b1043fe05b83c59d22f76739c3bd2810d30006c50bf6366370c52f92473426e32c749f2d921a6a033b0a3000, 0x1e0497603b10037cd11b08b38c62800869f6a20d80050006af76008b8297d900201e04983d0d315c1c78253b43b53b20ec6ab42a1af3833fd77d0be7a827b2670030006af0030a464b64a0c50df0116371aa0023b17607d908b00503805f6c5, 0x1b20380d86322cd3052915cf00300068669e35f0380003d162801e04973714919a16b13044b01101503862e35f65065b36618064534a36d6b80150002940fa4e40380006225783050150000111fa6af01100075b1f90110006af6dc0020b312e, 0x5cf0050006af6dc0020b312e01e0497373b17607d96f682908b0780037cd04c38e3923f211b10438c22f6283cc3cd8463e50083611c47da0472503423282bb2ef3d583c3c12817b27b532a38128d7673937d47703e80e43837d540e00501543f, 0x3664aa01500079d6e90a357b0e116d4d40a40001e41325450a30006a210377e78079d71f0027370400115171c84e911e0380154f70a60e15b401500077e7806e91e41321cb51801500071f79d3803a36e911c7af70615e2ef2cd3283052bb291, 0x3a0a669e0d30a316913155601500057b4960590d300075c6f321c0844960a600075a75803a03a00075b1de0a40006a271f3e42380027376af6dc62800834210370279d3803a36e90b312e5935cd0e71680de01555802e0a469e03835f21c084, 0x14f16d65b55e34802e4aa01500002603f5e10de0001e54cc1cd5180d30006a26280080b312e7370a60d369e1321cb0a352518f0a300077e7806af6dc63200211325e62800828075c6f375d6a273734271f3e41037026e90b312e01e0490150a4, 0x3e42387376dc0b312e31e6280083423a507b77e7806e96a263200575d6f37a61136397740683ac25028025e40641341d1f43283052b415f29a43142f3897a50db2d62e92510c23e80f117e3e71d93f50151460230a30a45930e70d30de47c1a6, 0x371f00201e04905870279d3803a30dd0b312e10331e62836100807b73717b00569f69e03864c0a335f36662734164534a36d6b801500035c35a6386496e134234a6230a300000371f79d3a33806af00201e0490580dd7847861037023b77fb, 0x497376af47c03a06b0520225cd16805553a53d4821e525e1370a35171c802200049d5690260a300075a7580220220000b312e13314f16d0a30400110110007370a40d30115691301c851701100075b1c50d300049657b0520a30000156af6dc, 0x7a677471d5a041d06871e2b415f29a4063893cb7a51f42510c20db2d62e93e80de0f117e3e71d93f501102204005214618103a4961e554416913155601100000201e0497376af03a06b5cd16805548203a0007571650520007780020b312e01e, 0x1e0497376af6dc00371f79d05807b3a33807021030dd31e3b77846287867fb0083e43420156f37a663906801140642f1f400300071f79d6af00201e0490581037023803a30dd3b77847fb3e47863a50b312e31e07b77e7806e96dc7af7a26f3, 0x2e60de54815301500076071f79d3806f38580687a61133a377e78025041d5a02b210315f3892513c83e423b4061f47741007a50c23cb0db3e817e3e71d93f540742f6b36b222871d71e78775c08c6af4a84cc48a1811530220110000020b312e, 0x71d71e38023b0036b36f36b275c08c75d7376280083426870b312e2b28587741001033c806832815f3e44063893cb7a51f42510c20db42f3e82d617e4073e71d93f501102605903f5d116801563265236417901100003f2802710850ff5c6364, 0x34201e0493430036876b26b30117028853b83a90203df01502266236f6d46a50e901100036419c1606b735863434a33764902200076079d71f23b6f375c08c75d63265236417901500076011371f79d3a377e7802505a000201e0497a641d29a, 0x3b12eb7cd7d21042cc1261961bd44002200004c7f80150000027376280083420036876b26b37606f37a611377e6e971f79d7803a33802800112ef04f52d75f8583df03a0151a32e027151f0110007571b703a00076071f79d380002737628008, 0x7376870112de0190532b500619c1606342be3353372a262127c6d32962006220110000036876b26b300201e0497376280083433420110226522be36416063401100000201e0490787373420036b26b321a02266236f6d46a50960150af38017b, 0x6d935737701125b8050506cb36b01900062361f33701100000201e0497370036b36b20112ff01902203a34236f66200300000273703373b00873f5e603a0000020b312e6d46a535202200036416063433533764c0190000036b26b300201e049, 0x6e265036d08c0006236836193640113372ea63409e34b3596e305500065266236f6d43520506d73733556250520006d76d833e33c64c05000033b38404f0000030020b312e01e0497376b36b203a66165136e3423522a402268366f36f3506da, 0xd985e3a37b40df0006af0196dc0030027373426230b312e61904f0150d30de0d300079d7850050de0006af0196dc0030027373426236190b312e6f682932830532f0d30cd7ea0d30002c42bb2915f10d300035008c6456e334b0a3000359820, 0x30027373426836af0196dc61f3506190b312e63d62563434b0df67b67a35765b26809e6e33590df00000300273734268334b0196af3613500b312e6dc61905205504f36f6d46a33523557bf6d865b6a435b3666b86c93596e30d376079d, 0x77e79d0d97803a33807b425028025e28806841332830532f5b60940000020b312e0196af6dc00361973734268361f0a30df62304f64534b6e00d37606f37a611377e79d0d97803a33807b425028025e28809b0940684b841305432832f5b6094, 0x61904f0d37606f37a611377e79d0d97803a33807b425028025e28806841332830532f5b60d30006b03596df6e034b0df00033e67b3526da6d93770a30006af0196dc0030027373426236830b312e61904f61f0a30943596b00d37606f37a6113, 0x77e6e979d0d90797803a338023b7021037b41142500717871006393c80687845a041d12911e3e44062b42a815f20e1f45133cb49342f2c32ba0db0402e12e90e44782d214a3950d30003753575e90e40006af0196dc0030027373426230b312e, 0x6230520550940a365e6a335036f67a67b35765b0d308b0830150de3b17cd11211b37e0af7d210b1180940006af0196dc0020b312e0036197373426830520556230940a365e3500df0d308c6376a336f67b2a467a04f01e0497606f375c7a6113, 0x20b312e7376af0030196dc6190946bf00801400b3346373766b010e0d361f34164c62005534908c6e16e234e0030000d361f6190b312e0a365e58c0553526626d433a0550003463446830d30000190020b312e6af0036dc61904f737342683, 0x4f05838c11b0dd0006af00201e0490b312e04f07b0587607a63c870210339084431e0dd0a30006da0020b312e01937137600373735910e6b06ce6cb33f34966236b65e34461735669935835c6840940006b36b23620550006db6d9352019000, 0x6406376b00943520a358c3496e282036d6996860dd7600d90ef0550007371dd0150b96f682930531830f2912992a75ed0dd00079d7850b90b90000020b312e6af04f01e0490580a30dd3b179d78510331e0a30006af0a308b00201e0490b312e, 0x79d7803805af8581951a31898080940000020b312e01900301e0496af2450556c63611913437ca6b36b26616da36e2a435729d37768669962733f62063584e3693586cb6df3590550000032450020b312e0197376af30437637105504f361334, 0x35769962734033f64c6200dd6860110de3346b36b236e0110006b06ce3490de0000dd6af66201136133463d6ce6cb33735c6840110000026af0946620113346b06ce3580dd0006b36b236e0116503500110007372900dd1dd7606f37a611377e, 0x3613346376b00df3490e400008c6e16e234e0df0000020b312e01900301e0496af6c66c43611913437ca6b36b26616da36e2a435729d37768669962733f62063584e3693586cb6df3590dd0000550020b312e0190037376af3526da29d2f8377, 0x6af0116616dc67b0dd0550027370fa6201083613346376b036d3496e20fa0006af6dc0030020b312e7376c536663d6373413591086b03491080006af6dc0030020b312e7370e46c536634763708c3593496b00fa0006af6dc0020b312e737, 0x12e73710868610b6b03498206d31080000fa6af0116616dc67b0550020b312e0190037373593346376d32f826834938d6ad6df62036b34d33c65e10b0006af0116616dc67b0550020b312e01900309464c63826835833c6b067835934d6cf108, 0x73b01e0496af6bf00801400b73f03a3346c26403767426b062863710e10b37111833a87c74674888c74a09e74c34974e6626da36b33f65e34461735669969135803a0006d46d73521180000b312e01933a6d46d835210b0000fa01167b0020b3, 0x4f6dc67b0dd05501903a7376b03496b909e6d30e463482062069968634133c11812704c7cd3f207429f0cd13103a0007372d57608296f63052912cd7c71310000020b312e8206866af04f0037370d91dc0ef7f81270000030020b312e737033, 0x87963836963433700f1f60946860dd00001e0497376b041934a3691e203a0000550020b312e0190037376af01166167b6dc0fa10862903a3593346376d32f834938d6ad6df6202b634d65e61f33c0110000031086290fa0020b312e6af011661, 0xa363d36138d0550000036af2451f83610a300001100300201e0490a36b36b202233a64c64062963833534326824505500000201e0490550112ff0a36b36b20dd66216063433733564c0110000110a36b36b236e05500300201e04973703a349, 0x703c83e423620349c0a30000020b312e6af04f05501173727d3a32397cd0e40006b03596d46ca3520dd0006af6dc0110030020b312e10b33a11833e37763d6a43613666c50a30000110030020b312e6af04b05562368310b33a02211833e377, 0x550a36b36b202233a6383496b03591e26df3690110000110030020b312e6af6dc0a32453616406c610b33a3711180a30000020b312e6af04f6dc0550110037370a364c6296383492686b03591e26df0dd27d3a30e40a50d96f375c23b7b409a, 0x63802200001105562800369a0226516b200201e0490303013376380300000226b36b236e01165100300201e0493432b76c56602f83756db05500001100300201e0496af6dc6286193612b76c536605f6606db2f80220000030020b312e737011, 0x6193436c503836605f6a47bf00200000301102203085661900201e0496283436c46c56b36a53653756a40380000110030026af84833a62935184c6870386283663616c50300000110030027370226b36b265168705569a62803000603a094349, 0x6c669a23736503800000204800388b87c74674800173736f0110bf61d2b76c669a63723735934f6cd74e0226b56b436503000074974a74c02200004800988019b20835f01100073786c73c00173e74100300000201e049003011022030856628, 0x69664e3450fa00035f1151a64da0e400071f79d3a377e7807a61132505a041d15f0d900071f79d3803a36e97f878511c7af70615e2fa32f2c43960a30000487370387c07406ae69a03a2b761d0550006dc3396b503a0000487370bf61d2b7, 0x7c00092058807407c16ae77e79d0a303a7803a33801676f375c7a611323b61d3362627021030682882802507873c81147741000d94064133e43b678411e3897a53cb04d32832f0160c21b10db3e817e3e71d90e46270fa35365e34d3465c90fa, 0x388b32f0483b11041127d90013a37d22c412743e1a42cc2fa39613700019a1963cd12700000200388b00104871f83d2471083b17601961a411210407808343e11e0007d91c73ce02944e2813c510800000200388b36705536e652001048737, 0x7a53893cb4064133e40c20db04d32832f3e85c917e1d93e716500000211e00388b0010483b17606f682904c3f207808332832f13729f2ef2fa14a7f616080628828059b13700002184616000000200388b2fa32f0012c439614a0000027cd3f2, 0x6db61d33c65e34d34611e1657cd2b279d0a376b8853a338023b3b83a97a65a041d7870a829a2a821b20d43943731931055a16500000211e00388b00113777e79d0a37021037803a338023b6f375c7a61137b47741006390d90682502882803c8, 0x388b3676527370bf63761d3486270e46a235201981e65e6cf34d17100000200388b0010487377cd2b279d0a33801670e964a64b6db33c65e6cf34d16b00002274b74d16900000200388b36705536e6520010487373430fa1a162864a0bf64b, 0x781043f204c8296f67d93a37d214a1272cc1bd4401790006db6cf81e17100000200388b36765236e05516b00104877e79d0a37021037803a33806f37b47741000d91147a53b67841b11c411d1717c08800fa6ae0e403a3666270fa0000021c4, 0x44016b0007600ec5a202910d2dc14a00000200388b36705536e65200173716b0fa3b17606f682904c2053f232832f0bf63761d1373486a262735f64e34d17117929f2ef2fa14a7f616080628828059b0fa0007600963b11267372050bf61d048, 0x7480306ad6da0556b66b474902233474e03000000200388b36700104873705516516974e34a0fa71f14100924714a7606f68290290f25a244e83c7863fe76905b76739c2813e981016b2fc05500083d7600780967d93b110412602960b1961bd, 0x33e61d34a7db34774e88c65f6cc34d36964e0f200000200388b36704887c7467480010306a168b7490223430f236f0fa69a63734a35e6cd74e0300000480092c16a02080fa0003436da74e33434a6ae6377c00f200000200388b36704887c746, 0x7b13779d0a370210338011431e11e00000203000388b36704887c7467481056a168b3567493430f27c16db6283570f200000204800388b87c74674836768b7493430226a10301053562c165200173736f0fa6296c669a64a0bf64b637237357, 0x37465f0383356b568f65e35734d7db88c03000000200388b36711e6a96b56b405505500000200388b36765204874902234311e7406dc69011e00000200388b00104873764a0bf64b62863723761d35901937474e3776c66cb11e34d65e018058, 0x3b53b277118a1b87ab7b03831a708747a1370001f206c71f2312342650ed11e00081d1910550f20006c66ba3440550006c46c536503800000200388b36765204887c7467480017370300f205536f62901164a0bf64b33e61d2b76c669a237347, 0x61e68067f5b734d35061d03a6906612a47c020034036f2230380f21052c111e0551651690ab7d904c3f217921d2cc86384060b0300000ab3f204c7606f67f67ea2092a917900079d09138016900071f1371650007606c16c07d983d83f1c7825, 0x6fe39401f82711e00004c0ab3f27d960b7e485c45d0f200013729f0ab3f204c7d97603b136e4d18400473cc3cd3e51c41b11a703683c3c17b20727de7b538176739328d8437707d42523e840f2e42ec54a05500000200388b001737367652030, 0x1a19b0115b768067f35061d03a6906612a403811e1656be6c635e3656bd01100001a5b701173768067f35061d03a6616902a403819b06c6be6e31910ab36c6a02c16bd1690633b18047606f682929f0557736f16c00f26f22096f86fa6fb6fc, 0x7c025a6da37519c00000204800388b87c74674800173761e0bf87961d11e6373432b73487493601656366b536c17900036036f6b46b674974a33474c6ce74e16500003000104873736f01161e0bf61d11e2b76be01100004861e5da11e000737, 0x1b76601c568067f3501b70006d26d334f36d6601c50000482f83743436bc69868034e3567ff1b700034334a6b91b200000200119c6d31aa3607c10486c56bd6993431341b035e68036d6a23506603561340006ae03a6dc6b536636d6361aa000, 0x74013400035e0486dc1b77ff7403476801cd00036d35e68a1b70006d26bd3741aa00000200104819c6d31aa3601341b26611b736613400000204819c6d30011aa3601b268067f3506617c11b766028e3121b700000213400119c6d31aa3607c1, 0x4873703a6dc61d6a97c06d35da68067f3500300000020010487370300111791343601cd03a6dc61d6a97c06d35da68067f3500110000487376906ae7c02006da61d3576a174068067f3501cd0001347c10486be6c669a1aa35e6991cd6a10a0, 0x79d3a333638017b3c83e423b87923687c7467481653696f375c7a606840604d16770277477e7801030d91007a56393cb0db3890c23e817e3e71d97c17c06da1bf1431293774df0ac1195364ff1d31b100011d1b14de11d00068067f350134000, 0x1132504133283183b628027175d5da87c7467486a97493438796621653466ba5c634c18036909a08564863603937469735711d1b11811a80e05264902580884c20880000020110012c721a00388b3581797373513600306ae20061d134205048, 0x20110012c721a00388b3581797373513600306ae20061d13420579d38017b23b0483a33363c83e46f375c7a606840604d16770277477e7801030d91007a56393cb0db3890c23e817e3e71d97c17c06da1bf12914337711478410914c61c, 0x1343435da6be11d0000022c701135100388b3581797c104887c74674800173736016521a0306ae7c02006da61d37713420577e79d7803a338016733617b7021036f33c811423b7741000d93e47841297a51091431bf14c61c08861b65e335088, 0x7c17373121b168067f6611340307ff61d33735633f31a6263441b10002f86380487378793435da34a3786c661d6cb74e33f02261c1656b433761b6343441b100036e3626b565031a33716500004800920514c0007c10487377c02006da61d2f8, 0x5da1b21673363786ae61d6606c670210333736e61b6340563446f31147741000d961c7847a50fc12c18d1c24d018d00066113436d6601cd00011d6d36387c173714c67f66113403d6dc7ff61d36e6601b135633f28e62616516500011d6d3638, 0x7c10480563776d21cd8791c51b23786ae6c633737163405600011d6d363804873716571f79d18d1b13a36d21cd1c55da1673366ae66070233736e61b0563c823b7743e414305600011d6d363804873777e71f79d7803a33801b16d21cd8791c5, 0x38016733670210318d6f375c7a61133c823b7741006390d906827127a2503e47a53893cb4064130c20db04d3183223e817e3e71d95c335368d68974002200000279d1677020093a33366e97af85b70616518d00032231886416500011d6d3638, 0x4800934a14c31277e79d18d36d7803a33801676f37b41147021033b73b67847741b10d97a533214c00079d3a33c823b7743e41431b100000200388b2c73586d37c10486d26da1cd8790091c55da34a14c6ae6aa66074e77e79d36c0227803a3, 0x7d785853b2ad7b42027d16e13b869612b1280a80853df20e4912152114ff1cd00077e78079d3a31132505a07a641d29223b7876f33807c18852b27741001031140fc12c0d93b67a51281bf4e313e1c24ff5ff1fe4e71cd00000200388b2c7358, 0x306e979d3a33801cd7f878511c7af70615e1651cd00000279d3803a32c701135100388b35817908811d04887c7467480567c10223776aa6d303014c1347ff35673761d33f6261aa65e68034431a35e67b6dc6a62f86386f323b07a0717871cd, 0x16080620403d0000027606f604c3223183f28297d908f3a33807d28500127862a72b316569676961010d2cc29b2e339c3a72d72d118a3875d419753a1ea13255d1320000022c701135100388b35817908811d04887c7467480567c10223776aa, 0x5b8108333fc39c2810110000022b32263228651320000022c701135100388b35817908811d04887c7467480567c10223776aa6d303014c1347ff35673761d33f6261aa65e68034431a35e2f86381cd3b17606f603d06904c3f213229f8617f6, 0x2271f7608296f614a01129013235166203000071f76014181085102944e8333fc05b39c2810220000027370482c700388b87c7467480113513581797c108863811d6d30560223776aa03014c13461d03d71f14114a7606f682906906f132029, 0x7606f602201166230f14a82929920c3163b110883d86903d05634206962c03373b08811d63874334913400073d73e74111d00002271f7608296f614a06f30529155608800075b20106f00020003a6ae06900069f69e35f05600000869203d000, 0x6c51cd66e0383666b61d70003483476831cd00031602271f7608296f614a01166220c29930f13414c34217934963808862d15a0bf62c13400015a82015a00000231601174311d73a03362d27217900000200100873d63c73a03314c00000271f, 0x236735c6b06df2651de00000231614c17936036763833362d0bf15a62c1d700071f3f20227608296f614a0111340d423132c0061791d723432f1de1340002bf2c45611de0000020110d400614c36f31671f07d62d0bf62c82063780c6c4, 0x1c620100001400b3711f900000202271f7606f632214a8292b322620c29930f55b1de00000202271f7608296f63b110814a83d0110303161341982262b33221d786903d05669e3601de1f220c29930f55b13400000263833362c2760091f71f2]
private def sub_c_0_7 : List Nat := [0x7c100d1d06b074326511d6df6e073a3780336430691de36b2760092d065765e64e8693536a220100002271f7608296f614a20165200f00d06920c29930f34208801400b63b37600d0000027c171f83d1411de00e36001400b0531f965e2d00d3, 0x20114c2111de2010000021de65200e3601de0001de34200f1de0000020111d06b074311d73a0330bf6446432046192081b334f1de69036836d66921100000261962d1ab2a12080000bf64364427235e6a120400000213471f7603b110883d011, 0x25f16203d05669e3601f235c3676df6b00ee0ed00000271f8250110d419823104b6520301792010ed2340d400000231604b14c36f01107d62d0bf62c82063780a6c46c51cd66e0383666b620100000271f0111342010d4198652134000134011, 0x14137c08f78642a0373910be7a83fd10883d3496b017918a6c025f5b70ee2176df35c1f20000027608292996f630f2123f22d55281980000020303161340d471f14a7608293b514137c08f78615c42a0373910be7a83fd10883d6621d718a6c0, 0x373910be7a83fd0226f60110303160ed20c29919830f1f216214c34263808862d0bf62c15a02200071f7606f602230f14a82929920c31610883d18a6c025f06916203d05634262c63808816200001113415c71f14a0220ed1980307608293b5, 0x10814a83d14101108f37c78613415c3b542a0373fd3910be7a80d402200d1d02116b074318a6c025f0ee11d1076df6e073a37835a03364306921236b27664e0092d000d00000d1de14c00d0001340d471f14a7608293b514137c08f78615c42a, 0x6936b19803727603700079d7d97603b177184f1ff2d065769965e64e3536a286921e23003700000203066236036763303000034234963303000079d7713b13fd0bd40140028d7d960b3bd05702200071f00d77105b44e00d00000271f760829, 0x4c02216029f0111d06b074311d73a0330370bf6442046436192081b334f19869036836d6690370000020111d074311d73a03379d77100d04c0221603f27608296f629f0377c204b0370000021d079d0d66e06df3786430223e57711600307c1, 0x2767c16121f92d065e0ed00000279d7713f200d04c76029f0d465281236000e0d400000d79d04c29f01127d19834200f0d400073773873b73d8776523422d562908829108800073773873b73d8776523426293052cd7c708800000279d77100d, 0xd04c0221603f27608296f629f01127d19814506931625703d05634262c6381310d400000279d00d29f04c0223e57711603f27608296f60110370880d400801400b0c563337685463b0530ed27d19806903700018a79d3b17717737606c004b, 0x31662d0bf62c8206377006c46c51cd66e0383666b60ed00000203779d77100d04c0221606621d78610d400000203779d00d29f04c0223e57711607603b16c077318a0d404b00686131625703d05636063833362c2761f761203d00003779d771, 0x4c0221603f27608296f629f0111453491790ed00003779d77100d04c0221603f27608296f629f01103d14c0ed27d1453423166381310bf62d62c15a03d00000203d14c03779d00d29f04c0223e57711603f27608296f60110d47c536f35107d, 0xd40ed00627d14534906931674325711d05673a62c0330220000020d403d03779d77100d04c02216001186136731674325711d69e73a35c0336df0d60ed00003d03779d77100d04c0221603f229f0ed0d421d3511790d400003d03779d77100d, 0x636774311d73a0335640d66df6e035c37864e6432d027685387082716516003d00000202279d7713f200d04c7608296f601127d1fb34906974311d73a0330d66436df6e037803700000279d7713f200d04c7608296f629f01102216003703d, 0x7713f200d04c7606f629f0d417936766221d2a97f60ed00000202279d7713f200d04c7608296f629f3183512e06623222e81657f627a2715980d400000200d79d7713b129f7606f68046f16f28290226f86fa6fb6fc6fe3943f204c01103704b, 0x3426380ed0ee1071317f61340002cd30525e1071070002d526630f5911070003160bf62d62c15a0ee00079d7713f200d04c7608296f629f0111451dd0ed00079d7713f200d04c7608296f629f01103d0ed3491791451dd03d00000203d02279d, 0x40f2fd03b5035e02a508d00079d7600836c120120100079d3b17711121237e12010006c46c51cd66e0383666b61f200000202279d7713f200d04c7606f629f8688177f61de0006621d716200014c03d02279d7713f200d04c7606f629f01127d, 0x6fa6fb6fc6fe3943f204c7d901114c1340d431616236f07d63864a0bf62d62c1120838206e36371de1f21236c12017df82716003609270104783c1db3cc3cd7683e90727b21a71c47703ba3814423d128d0fb8431bb08d7aa1633e8457295636, 0x6e16b91c22fd1916c60fb6270691653338550d40001c43761ba2f45520fb0007c16be1916c56d329d7c06da0ed00079d7713f200d04c7608296f629f0117c204b0d40000d40ed09200000203d00d79d7713b129f7606f68046f16f28290226f8, 0x62c1311077f60ed00000203d63879d3b177108d7737606c000d29f6f68046f16f28290226f86fa6fb6fc6fe3943f204c7d986782716003686904783c3c13cc3cd0727b27de1c43ba38176739328d8437707d43e825240f0d415a0ed3596e209e, 0x2002766d350a1f784f1040788791800d61aa8538733cc3cd1c28271c418e87103643a2b383c14913016886f5d20727de1df2d354203600069f69e3530fb0000020923160d405603d63808d02279d7713f200d04c7608296f629f01127d1fb069, 0x65207200000201108d09203603d36034200603600000273d62473a03303d00000209231679d3b177108d7737606c003d00d29f6f68046f16f28290226f86fa6fb6fc6fe3943f204c7d90116380d469f69e0560ed04b0067c13222e83330fb62c, 0x35a64e68c2d03393092b766035609200000203602279d7713f200d04c7608296f63b101103d07208d8771fb1de16200e6c07737c11d05648550d669e0fb6e06df87865e08d00000201103603d07200d65227d00f1d003717908d000002360342, 0x1d00d42041b36190d400000200e87779d7d97603b17717c15640d66e06df3786432760920d465e64e2c135386765a6988272140f80d40002767c179d3b17717737606c07d92d026385384f3091040788273cd35618e67a43a1270d40006a269a, 0x3363b14c00d65206927d0d400000203600d0110d465227d00f1d00376b074311d73a0330bf20420864464361969034f36836d66903700000203600d79d7713b129f7606f68046f16f28290226f86fa6fb6fc6fe3943f204c0118771fb1de00e, 0x1c57ff35603600000200d01179d7717606f682904c3f202203608d03707201400b73d14c05337673a03363363b2a10d41fb1de2767c125a1f96d365e6aa0ed2631c57ff3560220003502d06835da0ed00000201103603707200b01437673d73a, 0xd40f87cd3f20f800037737800d0223803a331375d6f375c23b3c809a0973e42382362334b10f800000d0223803a36393133b17cd7d20f80d40007d988508d00034a1ff6576c535906a69a0370002002767c10720300531f96d365e6aa0ed263, 0x6c00781273cd43a18e09200002210708d00d3803a316710313407811c1961fd3b71090fc48d14900037802200d75d6f375c23b3c809a0973e42382362334b113400000d0223a304c33610700002200d2d065765e0f804c8840f800002200d08d, 0x3786e00f80006c66c419c7c809200000201a87700d01127603600e1d06b00376df36b0926993091ff0360000020110367c100e1d000d2766b00376e06df09220061a0220f888074035635f67a4b06dc6aa10708d1493b17607cd7d21c6773104, 0x20e4921bb00064a64b2031620001b320465c03700000287701101a03603707212703600063b09212700001400b37609200000200d01100e1d06b064309225a67b0370f86e068168234e0370007c10927c33740f86da67b7c00920006b041934a, 0x1db08d5726397060cc8297cd08f8507c578661010d29b7692fe2d72d138739c1c418b19753c1de0000020220cc2530cc00035000d0223a304c7f87b41bb1db00071f79d3803a30bf64a2b23b83a97858850a875d6f375c23b3df071079162238, 0x7cd08f7d28502bf7c50477860103fe61010d2cc86329b7692fe2d119638739c3a71c47f118b2813d03c453c7503d52752d454313e17613a1c119f60456152b3081d32645ca13a0002d068334a20100000264a33e65e64b0bf00d0223803a3350, 0x1f01c12182364805224f718c0d11014e200e00075b1d51c100075a07507500000201103614c07287761a64a2be0371d000e1de33e65e0bf68365a2d08791a96e22016377c969550a49f1cd61864b00d0223803a308d5726397060cc32c3b1829, 0x3a301161a03614c64a0bf0722be0371d000e33e65e2d01de68365a50a87949f1a96e22016371cd61813a04c7d77f885853b7b477e6e901775d6f311323b1bc1ae3b837b78007128327a78782f12d0a81152593df1622384923e007517f49b13d, 0x7a13a2de6291d533784d6166d32c107c8846b969a0ab1f50007c17c025a29d6da1d500000287714c64a07233762913a0003ba3ee1431d83c010100007201414c05303634665e03700014c1f97c10360000021f520f01700000287700d022380, 0x1120120f2022114922006aa6dc33966920100020e1e151c04404366821100046e00d01164b1db8311e151c04404366820f00000d78710720d64b83120100000277e7807f811327a00e0112668581951ae6f300d0223a37b401787738008e46e, 0x20f6d37c025a19c2856da3746c619c00007c34f6e220f00046e65e7f800d0223a37b437b0d97d73803b80a843923b3df2383e017f53b75d3880c13e70da3c778775c6e901120164a1672022114922006aa6dc33966920100046e65e23800d787, 0x53b75d4392383e017f3880c13e71f40da3c71f310165e87701100e0178581ae19577e78026627a6f307a46e06d20119c2613143504371673065b13411270721d56aa6dc64d88469a3487d16c519c00000201100e01787702200d64a1547c1167, 0x21400077e7801132505a07a641d2c52c079d23b7873802b23b83a98850a823223543943732d33056120f00000214c0720bf6db1716436361d03481aa6c617100034c34f1711710000027f811302200d23b7877d73a37b437b0d93803b80a83df, 0x6f365e07a46e01787706d20119c14c0bf07217121434869963621534c34f6da6df21835706d0001d06a26e335d2180007c06c51a137012e6280b323721500000201114c0727f800d0223a37b400e0178776286376c620434f1d06e21aa20f6d9, 0x1951ae75c6f36e97c116730623337709719c64e07a46e2114a43503142016c637162526133c5b119c0003487d16c52010002c13538846a219c00000e01165e06d62907234601406d00000277e7807f811327a00e0112668581ae19500d022380, 0x1900b921100000201100e01706d03607287719c81e6db6d921521434820100000201100e01706d03607262902200d7f823b7877d73a37b437b0d93803b80a83df53b75d4392383e017f3880c13e71f40da3c71f310143777e78011327a266858, 0x2010002c168819c0000027f800d0223a37b401100e01787706d03607219c0bf81e6db6d920161821e62863720435e20f1d06e206d00021537505f37021466021d03821e00061968d68c34835f61821d000370352695316211214000002300246, 0x6d90192146a163735e20f6e222800065e64e81e2c10192230001f501100e0177c12210720141f934665e2210000021f506d7f800d0223a37b485801100e0171d56616dc19c8846a269a7d12011d06b02ad6e06df35a34d6582210006d36b907c, 0x3e017f3880c13e71f40da3c71f31011f506d22114c64a64b1d761907207062926122307a4694b618c1d83c022881e18652c0b426d4de5290e30cb16c54f5982da06d0000020112218771f506d6192041d014c0727f800d0223a37b400e0176db, 0x1f50000020e01a82e52e75531f500000271f79d3803a36e911c7af70615e2d530f29952816c00000277e7806e901100e01787700d0223803a37d77f885853b7b475d6f375c11323b76b1ae1953b837b26627a78771d12d0a80d971e3df439238, 0x7f30cb2e52e715005c1741595535fb19302b46e09f00077e7805364de0b415000077e7806e90110c61e12d22d344609f0f515019319e46952918626d53609f0000020111d007202255318f05c1504e31191500000021a80e01f57f32d22d3553, 0x87781e00e00d02238001106d08d16c6f377e7801132663a32507a606841332227a23b3c83e475c40604d7741002b21030d97a56393cb0db3890c23e817e3e71d930f13a5bd07a64b64a07014c0721620171d74071147843b61b16e91d01f509f, 0x8d16c01787700d14c0bf13a07209f6db6d92151500192146a06a132409f00021561962834821e15000000201100e06d02208d16c6f387764b75c64a07013a00d23b3c83e41620bf09f2046446436196a234f0a661868c35636d66009f000002, 0x7a53890c23e817e40716309f2922ce21e8771270726c622363685410e6e06df37822800000201100e01709f7c13741d506d02208d16c00d3802210b61d034d6a06b06df3592230006d36d235e2210006a12a82e15dd21e00000201100e06d022, 0x721d521e22822f2236c46983562311d034d6b06df1ca21e0002211912302310003166a12112300006c52bc2f05df22f00000277e78000d0223a301100e06d08d16c1132505a07a641d6392b21030d93cb1000db6f375c38006840604d42f774, 0x5046a06a11151a65034dd02724218f46d0270000022d22e57f322800000206d02208d01100e16c6396f375c7a600d38006840604d42f2b21030d93cb09f2ce77e7803a311325041d5a02920177c17741007a50db3890c23e817e407163877127, 0x1143b62666e90922280276c62231241ba6a12a82e154e5dc16d02d5ce22f43c1660270000926292ce29202208d2b210300d3803a31250276c46951ba2a82e154e5dc16d02d5ce22f43c1660270000230545ce22f00029200d0223803a30112bc, 0x35934d6df15a0006d36bd35e22300000262902206d08d2b209f00d01100e16c10021e0fc3806f307a63975c7a606840604d42f1030d93cb2ce77e7803a311325041d5a029238925123b3c83e47747a50db0c23e817e3e71d93f540741330f322, 0x41332227a23b3c83e475c40604d7741030d97a56393cb0db3890c23e817e3e71d930f5bd0276991166c509f01721e2007c140741d5a01147843b61b12bc1556c68542b915a6a02c16881a66dc2ae4dd6aa11f1172330e44ed1360e40006b015a, 0x7a56393cb0db3890c23e817e3e71d930f5bd21e20042f2ce41d5a02927c16e98770276992231d06332280e415a0e40006b015a6a035622134d6df2fb2c55de15a00000202206d08d00d01100e16c1002b277e7801132663a32507a63806f3068, 0x77e7801002b21030d97a56393cb0db3890c23e817e3e71d911325041330f32227a2665bd0e40723460140e400000209f01100e01777e78006d02208d16c11326600d3a32507a63806f306841332227a23b3c83e475c40604d7741002b21030d9, 0x2ce77e7803a311325041d5a029241330f3226e90178770e42de6291d533784d6d315a0920272286162c12a82e13595dc6e26e16b92bc1616c602700069922315a00000202200d01100e06d08d16c23b3c83e46f375c7a638006840604d3a3774, 0x3e71d93f541330f32211478427a2666e95bd08e3376162c135f35308421c6996781253486187ff6500fc4a83631361e850648a7f329714f16d1e155a0e400000206d02208d01100e16c6396f375c7a600d38006840604d42f2b21030d93cb09f, 0x18f6994e112508e0006c42452f81aa63436a34c66015a00000202769a01100e01709f1d56296a206d02208d16c7a677e78000d3a311325041d5a02927c13806f30682b21030d938925123b3c83e475c40604d7741007a56393cb0db0c23e817e, 0x6341f50006aa68c35315a00000200e00d02238001106d08d16c6f30e407a02769a00801709f1d56296a27c177e7803a31132507a606841330f3227741002b21030d97a527a2666396e987708e33784d6d315a06a6b06e26e11f512c1c235d46e, 0x6df06a2fb1ca2c50fc3396c52f81241ba5de2b02b902d5ec43c1ec04057344821f2230007c16d36d231221e00000201100e01709f7c10276a21d508e15a0e469a87700d1546d31f53126d21f50001f535d31a6e124506a1f50006997ff34534c, 0xd3806291f507101709f7c10276a21d508e15a0e46e977e7801133a32507a606841332230f69a00822863975c40604d42f2b21030d93cb2ce41d5a02927741007a50db3890c23e817e40716323b3c83e42381143b678787721e1d034d6b0643, 0x5154e115b1721665cf15b0006c42456c56b91241ba4e019419f48354e03f19400000200d0223806f307a69a1003a37740111d034d6b06df06a1ca12c36d2456c52f81241ba4e066019419f34848354e03f22f00000201100e06d02208d16c6f3, 0x30f3221147843b61b16e96291d569a0082280e407a08e15a6dc19c1f507122322f6d312c15b1bf1282f84e306a1c26e10270001d56d336d00d10012c69a0086a23cb2ce2923890223a37747a675c1c566034c1942bc06a6e11c235d699125345, 0xdb3e817e3e71d909f0270722de0145bd3460270000020276a201100e01709f7c106d00d02238008d16c6f30687a677e7803a311325041d5a02b21030d938925123b3c83e475c40604d7741007a56393cb0db0c23e817e3e71d93f540742f413, 0x2b665e64e35306d0006d36b930d08e0000020371d57c187722c6a06a12c135664e22156406d00000200e00d0223803a301177e78006d08d16c2b26f375c7a611323b3c877410063910306826625027a3e40d94064133893cb7a504d32230f0c2, 0xd0223a302704c1988771d506d09f6d321e08e0d630d0c06e16c669a35e0e406d0000026a185422c71f79d88488516c1610e40000021d034d0d66df09f00001100e0170371d57c162902700d7cd0223a304c1982cc7d206d6a269a84024508e, 0x2fe2cc3fe7d26286c62370741aa19c36d35e11235908c0831a40df10653f1e515b2e250b64f2a01ea5f65863150450000023764a613621f4894a909515b00000200863309285409f0006db0bf6196a21c517135661808e00000201100e017037, 0x1100e0176d300d0223800277cd3f204c7606f630f3a38292b332229919810d06d13a8776db81e65e2d85d20456aa64a85029b3877d908f78676939c64b18b0376292d11d70bf09f8631c43c40473b13a73d00107f12817503d12553d5382610, 0x61920836d34f66904500000201106d13a87700e0176db81e6aa65e0376d308e0456956b935904500000206d87701100e01713a6db81e65e6aa08e2046d31d764b0bf64a03709f62900d02702204c3808500103a319807404519c69d045000002, 0x12a1264451500003b17cd12a1268046f16f27600990968296f67ea1608066f86fa6fb6fc6fe39482723223545013a00000213a8770bf0376a21506da6d929d35669908e00000201106d13a8770bf00e0176db81e6aa0451d06b0204644643368, 0x25083c7b576f28d1d43c47da1a71ba1714c849b24d27002356653524817100037608709548b1710000990961bd1c044515b00083c3b16e212a3f27600990967d913d1c11501bd3cc3cd3c11ba1c45387b52820b127f0be4c84443820950b1000, 0x7cd6be7c062835e6e213a0473522c16953b112a12604c7600990968297d90bf6433162376c60c563825083c60b7b23810b145015b3cd3cc7da3d522a1710b100004c7607d982925083c7b23817cd60b0473f21c47b51710be3821710001fe, 0x6d00009e6cb04500000200e6520110371d500f1d074320411d03373a02700001100e01703706d04508e0276a117101900e0006a169935229d6da17100000201106d87700e01704508e2041d003700d02702204c3808500103576da0b1214027, 0x2200d23b7a60bf38001108d3c82b21003e41141252381623b678483651220620a10f4fe10f00064b64a76075d6f375c79d0700843a338023b08e3e43a73c80a83df0840000bf16223821c49508e00000d0223a30117606f682904c80a7c280f, 0x2041d064a33e64b0bf09f00e65200d0223803a36a168f6996183520453596371e23663486b601866b03836534569806d77e0a57806f37a611323b08407107a2662507875a041d2bc2a810f7d78587b421b22d1957e23b85650a81623df084000, 0x56006200075a0620620000022b21036e900e02200d4fc0e51171714fb16d1364db16d0005d555e0e71710007a677e78000d0223a311325041d5a02bc2a823b7873807d78587b421b22d80b3b82590a843731932955e10f00000201102762933a, 0x30f2b27741003e440610311616204d0d943142f2f03897a50db2e10c22513e817e4073e71d93f506221f13820622954e58116e31c5d50620002b210377e78000d0223a311325071d71e23b78775c00e6520111e216d13321654e49c172032062, 0x3c82b27741000b63e410311411612568e2381620d93b63357a588865e4cc07a4fc8362060b600000277e78000d0223a301100e6520a51132505a07a641d2a871d71e62933a64a3806f307123b75c2041d082063709f2bc10f08d3c806852d32c, 0x626c46c50b67d785853b7b421b1bc1953b837b6e40a83df4394372383193e017f32b3885890c121f1cf0e73e75880da1700e331f3c752c4fb2780aa59b5992df06200000d02223b78764a3806296f307177e78064b0bf01109f00e6523a308d, 0x106c57c22cc29b7690aa1a438739c6b52a47f118b1e034812501866b4dd10618f1a84d24c90f313300069d3660386b60aa00000201162933a2041d082063764a33e09f00e65200d0223803a377e6e90a578075d11323b26628325078771d71e, 0x3a30110710236f30a50156f68297cd30f0542993f27c203b3fe5cd76783965e80936107463703b00000208401102762933a2041d064a33e64b09f00e65200d0223803a33528200456370623b17607d96f68297cd04c08f7d285006d1123f2786, 0x3a301100e6520a511325071d71e28326623b75c3807d785853b7b41bc1953b837b46f0a811507e3df4398322381361703e031b5881351cb46d16d00076000d0223803a33e43a73c80a83df07400010e02f02f00033a64a33e64b0bf00d022380, 0x276011300d0223a377e78025071d71e28300e6520112666e923b75d3804933c885853b7b416d1bc1953b837b0a81153df4398322381361a81703e049217f31b3453885880c11351e41cb3e753051b1f41432d254c16d00000277e78000d022, 0x16e08d81f32c30f0b62b25976bc1031251162ed35d4fc49b4cc0811710810001e41cb54e46d18f17100000d02223b0742383a876011377e78028300e6520112666e962933a09f3a38587b43e01bc3b80f051d4392f52ed2da31b32b60f16e000, 0x46f31b09007e58844213507e00000200d02223b0742383a802762933a1627601133a377e78025071d71e28300e6520112667876e97a675c75d0bf2041d00841336a002f69568b2c131664a33e64b09f38036183a01866b28616d1302061e120a, 0xc11355304dc14307e00000277e78000d0223a301100e6520a511325071d71e28326623b75c6f362933a2041d064a33e64b09f3806376c623732435e7028851bc1956e23b83a937b53b3340a81241150183df43983265e2381361a817007a3e0, 0x33e64b09f65200d0223803a376075d7a611323b77e78778026628325071d5a041d71e0742381623a80816376c632407e35e3767028851bc1957e26e23b83a937b3e03342c50a812d11512423501856843983265e16431b1361a81701db388588, 0x7c22502cc29b76938738239c3a71c47f118b3d03c41163d52750811231b883e4dd0f34cc4fc4fb21f07e0003570bf6376c60b135e3762820450991c04800950874c308100000202762933a0bf0112041d00841336a002f69500e68b2c131664a, 0x38239c3a73871c47f118b3d03c41163d52750811231b883e4dd0f34cc4fc4fb21f02f00000202762933a0bf0112041d00841336a002f69500e68b2c164a33e64b09f65200d0223803a307e0a50153b17d96f68297cd08f7d28503f2047786010, 0x963850787cd1c783d1961bd1af48508400071f79d17a0650eb3a308100000200e65202762901133a09f2041d013331668b69503b0bf0846a002f2c164a33e64b00d0223803a30a50153b17d96f68297cd7d28500103f20472507c24022cc29b, 0x3426b46626833353501920950000027c062835212e0b323763c3166373686b009061e2a16e26e136d35e6506a134e6833423862906c61dc79d0b91dd3800417b40900000023686b03523160840482a16e236d35e34f6500900000813b176008b, 0x2a46183570b63351ed3426830f32a109500021a7c06e26d21920f33b17607cd04c0960992eb0af2cc7d21bd1c01500f300021a79d38017b2860f30006b41e33370b60000956c60b63476b56832110950006c61ed3476b46832110b6000002360, 0x38064a64b20433e1d013331668b69503b07e02f6f307a65e80933436104509002f0000027c062863735212e3160b30bf09064d1b764309534a6e235836768b0900000027c062835212e0b30bf6370901b764323763c64a64b31661e14b1b6095, 0x2383a87876f375d00e65201106c1e25b733a3801d02176df2c134d09b3782363698842a864365e08d03a33e0981342b27741b166b4b11031141160fc85d2130d97846766754e57a51091990404ca03b00000201102762933a09f00e65200d022, 0xd06c1e219b5b762933a09f0223803a37606f323b07477e7872387803a803b6be2416c46c56956b988408d2b27741031141161250d93b67a51ba8884cc19f4fc4e121f11a4fb07e0000027a676011300d0223a377e78025041d5a029223b074, 0x34607e0000b50bc26c02f00000e65201102702f07226c01414c05334665e02700002700e65200d0223803a301102f5b77c019b06c35707e0a50156c03b16f68297cd7d28500107733f27c22cc24018a2c169583e2176be02f00000200e652011, 0x41d0fc2922a84e503b00000d0110a50157d97cd0d43f20b500001100e65207e62902700d06c1e209533e19b5b70222412456c50386256b53546dc66066134809f0005b76cf37836965e6aa34d6dc6be6bd6b536609500007203702f2de01465e, 0x68b6b56b01ed3596361e26df37803b00000200e01165207e19b6295b702700d0223803a306c33a1e209509f6be1d02176df2c13543786430b57606f375c7a611323b07403b77e88409a09878723823678008d3c84b23a82502b22131fe1165a0, 0x62909f1d000f07d64a0bf64b33e7db0b66bd6e20bc6372543666b568f33406269502700035936868b0bc0006520b535e36d68f0b60001e26cf3780b500000203b01174320411d03373a09f00000202700e6520115b707e03b6ae06900f6dc1d0, 0xe6520111e233e06264b07e0950620000020276a200e6520111e233e6cf35a33a69000d3416361276430721d069a0806e23666192546b53480a503933407b2c806200069065207e6dc03a69a6b563636603b00000200e65201102703b14c072, 0x37835d6df68f36d07200000200e0276906a201106207237835d68f36d36c6df5b71d061907d1a90bf0620000026521e236d6b53686b06e11d007200000200e02769001103b61962863233a64a0bf6366433661d06b56e236805f06206200033a, 0x41906200000e01134935800666203d61962862d36f1f201e34304903b00070803703700075b70903700075970a02700000d02238078077e04c85001000f00000201100e6520276a269006203700f1d074311d73a03307203b6430bf00e000072, 0x36e0383656aa83a6c609f0006516b66ae66220034262807283a6ad0380800006510110626ae66234207207e6ad07e0006516b600e0383656c634883a6186ae05635107e0003756287c129d07200000200e01135105669e62c01e07d04903b35c, 0x63635106908000065101107e6360806ae6622003426280bf6c534301e04908000000e00d35136f69e6bd03b35c1796df06c0800006516b600e00d01107e08035184836f05669e35509f6503486286c606c3760b66ba07e00035c35a6e30b6000, 0x5731e81ce21f1fa22459631c3200c757c0c70002d22ee5970f300000e35131600d0223803a30117606f68297cd04c8500103f22407c20d400000e0116c66be37621735c6ba0bc00000201103307d73b34911d7430b600000e08000814c092692, 0x2387872832666e93591e203d36f1911256c40386b50f35dc2ba02d2af0c70c61e106e5eb1e80cb0434e944b02502500000202200d0110a523b0742387876e900e35103d36f3803a31ec0d155c57302521f1fa44c4484f406e06e0000025971ec, 0xa588408d2b21000fc0430000020110d40a56f300d02238000e3513168840687a677e7803a311325041d5a008d2b210315f38925123b07475c40604d1143b610052d4310db0c23e80f03e71d93f57747a540716342f2ce2e12a829241330f32c, 0x4064135a041d10311411612504d32c30f29215f2a83b643142f3897a50db2ce0c22513e80f04073e71631d95cc06e0a10d249121649b56803106e00045650302d06e0006b601100e35103d36f0803163526cd3590bc0b602200d6431790d4025, 0x3890c23e80f03e71d941330f32c03d36f64334963833e5c03596be62c35f06e62b06e00033e01100e35103d36f3161916c400d0223803a377e6e90a588478075d6f375c7a611323b07408d06825026628308507107a52d7872382032b2774100, 0x2505a041d15f3890c23e80f04077842a841332c35233e06e00c51262b2ba2af3355fb5100e306e0000110d40a56f300d02238000e35131688406811377e78028326623b07475c7a640604d08d2b21143b610052d4310db1033a32505a041d15f, 0x63462a0db2ce0f32e10c236935535f5dc3e862b2ba0f00f45134072af06e00000201100e35103d36f3163596433496be0d402288408d2b20a500d10012562c1161912456c46386f375c7a638006840604d1143b652d4310db10377e7803a3113, 0x2a409f0006b601100e35103d36f0803163526cd3590bc1e20b600d0223803a30d419102577e6e90a58846c42457806f375c7a611308d06852d2662832502b21004064135a041d1037730f70fc04d32c30f2922a80d93b678462c06e43142f389, 0x7426628307107a25078720323871d0a13a871e2b23b83a98851bc1950a821b10f3e046f4396c432b07f12449120620a58d4fe0ea0a100002200d23b0742383a30111037b40d93c883613020a47849c1810894870a100075a08908900034809f, 0x6f68297cd04c7d285001006d3f21120832bf29925032c30f6c47c240261010d2cc29b38239c2cf2d81a43877f118b5d31252dd53a18f44253e0460430000b664b0bf64a01100e35103d36f34963831635900d0223803a377e0a57806f311323b, 0x6e6cd3596371f283a04300001100e35103d36f35737564033a0bf62c06e00000e3510800b604335762c0bf3400430000b600e35131608035201103d36f6b600d0223803a36cd3590bc04334963806e64a64b33e33509f6a61920a13b17607d9, 0x36f6b600d04309f0b60a106c1e209535562a10233e6380430000b601100e35103d36f17964a64b3497db6380a100066101100e35103d36f0061ff06e6c664037633a63d64b7db09f0001f234306e00001100e35103d36f31608035204300666f, 0x693496da6d90bf17933f09464c0c700014c0922006360950006b600e01135103d36f0436366bd0950060bf33a0a104300009f6400a10006c564c62363f34334104964a01e09f00000e00d0110b63490bf06c2176df35c09500001100e35103d, 0x11a0002901dd3b18047607d96f68297cd04c12a6f13f20471266f21450f369b2cc60b15b1020003b17cd12a12604c7d93fd7050bd7074000d228d7d260b3bd0570f300076015b3e50d200001935229d6da0cb00066201109534200e6366bd215]
private def sub_c_0_8 : List Nat := [0x31627175c6f33806c612e0b323737664b0bf64a6386e40d97027b41143893ce1006393c80390683b67840c27a51243cb3e44061c41ba0db04d4303e82f62fb17e4073e71d911a0ea0b85d83275fd5c924a0390005154e124a02c19e534471085, 0xbf61811e6c623734764a6a13166385da34f1f76556e26432901dd10279d0b938075d6f323b07120f1037b40393c80b83e408521c16223849511a0006932450b800077e7801132505a06be7a641d2c52c071d71e79d23b7877c06283523576a1, 0x1330007c06283523576a112e0b30bf6186c623734711a6833166be11e2901dd64a6386e264310277e79d0b978038075d6f311323b20f07107a2712667871037b40393c80b83e40851622384954934cc13046d0390007c062835212e0b36be357, 0x1e07d04966234a3433426d36c505f07d00000201174311d73a0336430bf03a08000000f0270370430800430000806b60116ae6620953420c70cb12e0b31337c17c029d6da08000009534264a0bf64b3356433496d237529d6d96d103911a66b, 0x6370c70000110923420430803496e26d20bc6b46ac3342f80bc0000110923421ed6b53686d30bc3750bc00001107d5b76dc03a0066b56360921ed34207d00008003b6e200e14c61962807d62d0bf3516366d237536601d6b536807d000002011, 0x4307d00d0223a300e7cd0c700666214c35136f3162396b46b51ed6360a10bf33a0c70000430800113490c76366bd03a34214c0c70000110430803496e200d7cd3f20227d204c7608296f63b107d3a300e0bc3517c23162cc3591e06b53660d4, 0x2aa11405100000d02238000e3513160bf62c8200ae07464b64a23b2037c334705a05108605100014c00d01105a05805a0006b46b51ed1350001f23663616b513400000614c66236f01e33a04962364006e13300014c36f6360a10bf33a0cb000, 0x5a07a641d2b423b0742383a87877d77b43e02273b80f04394370243230240006373483212c807b0580000c704307d08000f00d0223803a300e00666214c35136f3160cb1330bf62c1346c66377c38200ae6f323b0747871350516831a005808d, 0x3683160bf64b64a6f375c7a611323b07463762c07125020323871d5a03a871e05802408d3c806852d2b277440610311404d0d93b64313897a50db0c23e80f04073e71631d923e07a83613020a47849c14656803103100000f00d0223a3113250, 0x1e205800000200e01173d03d73a35103306912705100000e01134201414c03d3462de35165e0360430000110430510316dc03a6360921353420310000110430800513496e20c707d00f00d0223803a300e14c3426386bd0bc1353510b60a5334, 0x3e83ed04d0f02ce40716307b35b68c69636203b0006e95164e22b913e5df0e70ce4ee07b0000110310586ae05a0690437c129d6273572f800e02200d1e23786df03b6be1112c903b0005b76da6ad7c036c6ae1e236d05a0005b76dc6b536c36d, 0x5603b0000110310586ae05a0690437c129d6273577c00de3772f80515b700f00d0223803a300e03b1ca07c2ad06a32524e7021030b97877741006391b10d96f375c7a611412912c7a23893cb7a50683b67845a041d0c22510db1bf4062922c5, 0x3165b700f0223803a362a69e1ad0d45048840250a56c424508d6f32b27741001b11037731250d93b67847a512b1ba1c24e008000034006906265107d00034037535762706900035533e62a05a0000110310580437c106905a6ae29d62735703b, 0x6df34963805a0b57c06cb0586be07d3165b700f0223803a30d45048840a56c42456c508d6f30252b27741001b11037731250d93b67847a512b1ba1c24e002500000e03b3510b604301100d06c0311e23786df34963805a0b57c06cb0586be07d, 0x7108507a2503b67840fc1093893cb7a54065a041d12b4510c22510db1c204d10c3e83ed4e22f00f005c5533e74e12df0a90b05ac09200000d0ab0223a30117606f682904c7d23f27c28402cc08600000e03b3510b604301100d06c0311e2378, 0x4065a041d12b0c22510db1c204d2922bc5073ed4d02f02a32ce0405dc5652df13855302500000d04306c0111e23786df3496be6c50ab00e3510b663805a0b57c06cb31600f0223803a30a57d11036f375c7a61137cc7b41141006391b10d9068, 0xe0115b705105803b3510b606c3161e237836c6df3496386be05a0b57c007d6cb66034e08002565107e8480560621476c56746750ab0860a57d11030926f375c7a611323b0747cc7b41141006391b10d906825078721c3b67840fc3893cb7a5, 0x5d50593170585ca4930621c12061254fe03b00014c4931302064785671460620001c212b3786cb63734365d67636134e1096b66754510f50f405145f1860894810580003781c24e20510002b21030e51734e103b00004303100f00d0223803a3, 0x64b14c00f00d0223803a306d0a510f6f375c7a611323b07408d3c806807152d2502832032382b27741001b14064135a041d10311411604d32c2bc2a80d93b678443142f2f03897a512b0db2e10c22511c23e80f04073e71631d923e3f507a03b, 0x59b5b604a0dc45e04a00013815755e05900000d02223b0742383a86f337800f3803a308d2b27741b11031141250d93b67847a512b1c21ba4e005800000e3510b604301102517934963805a03131662d0bf62c8201e23780b53526cb35763764a, 0x31b32b3880c13e71f40da3c71f310126105904a18c46907a19280913502404a00000200d02223b0742383a83b812d7876e404301100e3511793496383800b664a6f307175c31662d0bf62c8201e214c00f39a4e013d1760e04fe8301cf0e7278, 0x3b6c52456c403101100e3513160250b662d0bf62c1793498201e237863763864a64b14c00f00d0223803a36e90a575d6f37a611323b07407125026678723871d5a041d3a871e2a80587d78587b43e021b1953b837b6e40f012b12443943717f, 0x5db29302300000e35131600d0223803a30113b17607d96f68297cd04c7d28503813f21120832bf29932c30f7c23fe61010d2cc29b2d81a43875d32dd0584572cf0230547c70230005d302200d0110f939c3a70c318b1ef53a55c130058000043, 0x63882005a1e26370b535d03b6c504a3b17607d96f68297cd04c08f7d28503813f20471122502bf2997c230f32c4023fe61010d29b0aa39c7672cf2fe3876b52a42811c47f123934e3487503e93c48094081922550238391065f850b01b2ac3cf, 0x15e2d51793496380ee3052912cd7c705800063f64c33f0540003616b46b536c36d1e204a00003b3666ad3751356db3612f803b0006b66ae3756da6ad37003803b00002504303100f00d0223803a300e0113510b631617962d0bf64b64a34962c, 0xe0111311450ee17934906200000200d0150230250430223a300e0118293f22a71793496380ee01e03313104973b2cc11d05987c7467487496b46b503805a00001e0b304912e34370061905900002200d01508d7060433a300e0116e90b97af, 0x1c43cd1b81c044405a00001100d0223a302502305882929905a3f201508d70604303b0316c504a6ae2156da6d93776b600e1e237836c6df64534963806210d2cc0590bf64b0ee6273351f665e68c2d82e32db05900082902200d01508d7063a3, 0x34f09467464a16207a0714924b520623c56705a00000d0223803a301508d05911c7d205900002200d01508d70601102304303b0316c504a6ae2150de0253803a300e0583b18293f205905a7b529b1450621796383490590001236c109912a823, 0x11323b0747b470210306852d2501147741001b10d94065a041d3b67841293893cb7a504d2bc0c20db1bf3e80f040716305a1e212b05105400005a0bf01e0b304912e80505a00023800f0112660436c514c00d0223803a300e62710e651056343, 0x14c1e237812b6df34905913b1ec1d351d2d52d22d305a52261127831f30c5bc05900013d17658d05a00000202200d4ff22258b4fd0e305900004302502303b0110316c504a6ae2156da6d90543770de00f00d0223803a305976075d6f375c7a6, 0x23b0745a041d4394377872382bc32922d3e00592c533123556003b00000202304303b0110316c504a6ae2156da02200d0547cd2b28853a93a37853803b80a843907423b2383e032e78722d4373296d953b12876b71d71e00f01c26619515c025, 0x6b01793592c50942711a35600bf64a16223761807126157c37612434752318c39a0dc45b02c69308508e4956551e404a05400046d51b03c04a00002304303100d0223803a301103b6c504a6ae2150de0547cd2b23b83a901c78576b8857830a8, 0x5939a18c14346c46951a0760c452405a0000dc0c35940590007f802503b6376280230430312372150b36ae12e02436d6b502400053b02200d3a37b43b812d7a676b41d5a007423b23800f0112661956f375d0436406376c662838000e58d349, 0xda3c71f310102503b63703133143785876b71d71e7a641d5a000f01111326619575c6e962835e0436406c60230541402352196b00de3491f01c16e16b902412405a04602c5d72a655e4ec3190e131604600012d75c6f337612463d07126145b, 0x1950436406376c662800d02238000e09305d63d07126105435912e3166930b32711a308508e0bf1624b34950731e465504a04a0006b06b934905400002200d7f823b7877d73a37b437b0d90743803b80a853b75d2383e043917f3880c13e71f4, 0x11326619575c6f36e962835e0436406c602314c0460e504a0546b00de3490246e112b4fe1401f01c105a02400002276b5a000d78700f3803a300e3592352c512e3160b32711a364a16207126144852318c14839a5590dc05400023800f011266, 0xe4b946b28c18918c4b80bf23739a62c1242711a345b16a47105903e03e00002200d7f823b7877d73a37b437b0d90743803b80a853b75d2383e043917f3880c13e71f40da3c71f310102503b63703133143785876b71d71e12d7a641d00f011, 0x76b71d71e12d6f301159b5b630762761834f34762020304617962c3491f030259005400000d0223800716e90e700f1cf13800e2711a316a5251e40c818c4954dc08504600000d0223806f307423b22e63d07114c00f1cf1383b812d63762835e, 0x1df05a1790940460bf03e00002285876b71d71e00f00d0113491c15904ff0e805a0007f811302200d23b7877d73a37b437b0d90743803b80a853b75d2383e043917f3880c13e71f40da3c71f310126122e14c6e90e722900f1cf7a6406331858, 0x22903e11f1174fd02400063762835e6e98587f875d6f375c11302200d23b0747d73a33807b43b80a843737b0d92383e043917f53b3880c13e70da3c77871f41f31010436c664033114c0e722e63d26103e04a22900f1cf12d00e05428c0ba5a3, 0x3491194ff4e113d04600000200f0ac02208d00d3803a300e0110b909c6f37a61137a206826627141330f0e33185b904a00000202514c22921f02302200d11f1174fd04600000d0223803a311c05803e00000203b02302514c03102200d02421f, 0x2b21143b62661006e903103b63762835e14c00e21f2061cf2290e70460b40d10e85815970e331c0c601931623a10a2714f65991e40190003590190de1283526ad6ae36d01900000204602514c22913821f02202408d02304300d0114fd04a179, 0x23a0b32710bf64a16223761807112434f34749902d03c5951e40c84954ec02802800002200d23b07412e0b31626f375d38000e0111e149307a03c5bb65508508e03c00000202401100f00d0223a302502308d03e1132507a63806f306841330f, 0x190283590de3526ae36d0ef6b501900002200d23b0746f375c7a638006840604d08d2b21143b61001030d93890c26393cb0db3e80f03e71d940700f3a311325041d5a02513ed01141330f2382663c875d6e963762835e0436406c600e12e316, 0x40814225502412e0b30bf64b64a2376182cf34f3470286b66ae80936566b6ad2d810637412950f2c33d75db29301900036d1b76ad3683740de6db0900280003590de3526ae36d1e06b502400003102503b63762835e02302201102408d2b203e, 0x29c02400000200614c66201866f19206e2d002300003100f00d0223803a301104302502303b6286c663764035e0193b17607d98297cd04c08f7d28503813f20472502990623fe61010d2cc29b7697672fe38739c3a72811c47f13d07503c43d5, 0x64b64a17962d62c35e6371f27c902336166a6b406e33519202402501900028676002500003101913300600e66235162d0bf62c35e63714c36f1f264b64a1790233616b46b536c6e331600f00d0223803a301508d70632c0ae32f8297cd3f269d, 0x171d701700000264b64c33302400000d02207423b2383a878775d7603803a30237028853b83a937b6e43e00a843917f3883c70c10da3e70230007a66f376085863906843042f4062fe02300000d02238000e03101900666213314c35136f0bf, 0x36736b41903c00023837809a23649b03b0000a102d03100062364062234802d00000214c3600491f701e3671b302800000201701914c36000d02238062368333333764b1de02567b66b65e81e6d909037021537538d02500001900e011211, 0x35133e1de31662d62c2a88206377c92b76b91476cf03835264f6a61a903e49b22220a21656956228f03800000207402200d23b23878700f01976011327a7a66f375d3800110890754921301c820d46e7d71ae52d57203e00000203c33763803c, 0x2433c02d67902d00000214c36034133c6db6d921502d3331b336750a34767a61807235702d00000275d6f375c02200d23b07401902434120307001702502814c3600313331b336787903b7a600f3a376011325041d5a029a03c23878700e011, 0x1702502814c3600243410313331b336787950a75c6f307003c76000f02703702d65e03b6db6d967903e34711a67a02d00079d71f23b75c6f33807c064b0bf64a2860790e98583c83e416223820e83603e00050a1aa37467a34f1cd63703b000, 0x3665e73a0d32d003333616703012708d1031142007741b10d93b67846d36aa7a534a33933202800000201901114c36002564a03333373b63811d36774302500000201902401714c36002502834103133303802d6c5343628237025000002019, 0x26874311d73a03384d64135c09b22064e2d002d6832763506220310002456b002507402200d23b75c6f376010734a3433c86e06c623622e0934af02d00000202501901a7c100d02207423b2383a86f376000f3803a301136004305301400b73d, 0x6e303133376000e01134a34f1f721122031635b3596507ff0fb36a6aa0460000020190313330256f376000d02238000e01136726884d6b064135c09b22064e2d002d68334b3446e01ca03800000201902501a6f376000d02238000e011638367, 0x29d21162710e67731a35b35687965865905404600034b3446bc05400031662c49482004a00000202501901a7c10386bc1aa6e16e303133376000e0110460a067b36d21122031635b3596500fb34c67804600000202501901a7c10386bc1aa6e1, 0x11406852d12c7741b10d93b67844063893cb7a504d0c20db42f3e82ce0f04070466345073763710fc12704a21105458c34a1f70460001631037c17c00f76da07b1bf05400000202501901a7c10386bc1aa6e303133300e0110467c02006da04a, 0x67a16710737170210312c1147741b10d93b67847a51281bf0510580007c121e6d26bd29d05400000203801903133302501a7c17a600f00d0223a376011325041d5a029207423b2383a878775c6f338000e0116e36e15ff6bc07c2ad1aa702103, 0x12c0fc11404d0d93b67844313897a55070db0c21c22c524f3e84d00de0f01853e74e21d90b453905d0003162452388588847d105669f21c6c637622e0934aa05a00001902501a6d37c100d02207423b2383a86f376000f3803a367b34f1f750a, 0x4603801903133302501a7c107402200d23b75c6f375d76038000e0116d305821122031604a08505a05d0fb3711916c60310007a600f00d0223a376011325041d5a002529201901a07423b2383a875c6f338001108d06852d7741b12b2406103, 0xf3803a30317c06da6ce37704a6be7c67cc0ab8581b11031141290d93b67847a512b1bf05103100002501901a7c17c06da37700d02207423b2383a86f376000f3803a307c2ad70210312c1141297741b10d97847a51bf05104a000002634245, 0x3805104a1bf66005100012c0511851584f104604a00034c12c51604600000276000f00d0223a311325071d71e01927a0b40e85bc03800001902501a00d03804605437803103100063424504603802501901a7c100d02207423b2383a86f3760, 0x6f375c7a600d02238006840604d76008d2b21143b607423b2383a852d4310db1030d93890c23e80f03e740700f3a37747a578402501901a0280546d312c1b111325071d71e3220316383376aa6dc6a636d65e0717c15a00116e133267b26630f, 0x1901a0280547a611325041d5a029271d71e1743034e35d017805a00000202200d23b0746f375c7a638006840604d76008d2b21143b62383a852d4310db1030d93890c23e80f03e71d901900f3a311325071d71e32227a0b40e85c7058000002, 0x75c6f338008d06852d3227742b240610311412c04d0d93b678443142f3897a50db2ce0c22513e80f04073e71d93f50512c52fb05805a5c71d324c4ff04613e6604e31bf04600000f00d0223a37746f307423b2383a83807602b21030d97a5025, 0x5215525581d10590004e04e622e05a0002985595162cb1f01c12b85f132659c24b3c014339a0590e65050510000020280310196383370256aa6dc6a600d01a0546d336d65e7c176000f0223a311325071d71e07423b2383a87a641d5a078727a, 0x596141743265545b605a27f05900078775c6f33b91f343104d75f3df1431d93c005a0000025942cb02200d23b0741f42383a812d02501901a7c17a600f3a376011325041d5a02926e96f33802e882c2b824b3c014339a54f0591b505a0d00e6, 0x5942cb59c52217405a00000276011302863803102200d23b7877d73a37b46e40743b82383a83e00f075d37b43917f3880c13e71f40da3c71f31012610254373060ab6c60198581ae20233701a00f25071d71e6e93801d34ff1f01c15942cb, 0x52005100000276011302863803102200d23b7877d73a37b46e40743b82383a83e00f075d37b43917f3880c13e71f40da3c71f31012610254373060ab6c60198581ae01a7c100f25071d71e27a6e905a1c14ff13b1ec22b52058d2e832661405d, 0xd23b7877d73a37b46e40743b82383a83e00f075d37b43917f3880c13e71f40da3c71f310126102543730601901a0543312ad6e112b12d09e6b96b08581ae2023376dc6a67a600f25041d5a029227a6e905115d2b105905d2e71f04ff13b1ec, 0x7423b2383a87876e97a675d01165e6aa36d0467d72ad7b43e02026e13b837b6e40f043943717f3063880c13e71f40da4063c71f31012610510b40d10e81281c566067b34e31126907a5b15970f50c61e1446046000002760113028638031022, 0x201976000f00d0223a311325071d71e3223c807423b02501a7c104623337703602827a6e90114ff0b40d10e811f59a4fe1e820658a5811c530f67b05100001902501a6d302803100d0223806f36380713370547c176000f3a311325071d71e, 0x2501a7c10463776da0366d300d02805402207423b2383a87877606e975c6f38586391b12b23ba10312c04d0d94313890db2ce0c23e80f105113e05905d18505c5404e10ce05100001902501a7606e90224e35550d105d0002fb1f06b0059000, 0x6b00223a900f3a311325071d71e6e91f01401c105a05a00001902501a76000f00d0223a311325071d71e4ff5900e806200000d02207423b2383a878775d7603803a30517028853b83a937b6e43e00a81f343917f3880c13e71011f4051000019, 0x201902501a7c10463776da07402200d23b2330366d302805476000f3a311325071d71e2383a83800110d91032b23b83a907c2018850a86b06e13e043912b33130606222220a1c105a27e5b632631c30a58105a00000d0257600d910307c, 0x360000020252ce01901a7c10463776da0366d376000f00d0223a311325071d71e23b78727a6e913e05905d18517405c54014d05900001902501a7c13776da07402200d23b2330360287877606e900f0b427e4ff13e4e318505c4e15190ce062, 0x3a94370a804600000207402200d23b02501901a7c10462333770366d302805476000f3a311325071d71e2383a827a6e901105a37b3897021037b412c0c26393c83223cb0db2ce3e80f10620594ff0d10e811f59a4fe1e820658a5811c530f67b, 0x65e6a66276dc3571b00562112d034a3436be03600002863803100d02207423b2383a87a600f3a376011325041d5a075c6f33800511d92610360468582b20681031144060d93b604d3893e70c22510f03f603600076000d0223803a37028853b8, 0x1901a7c100e0117c02006da37729d62763f3573370566a62116dc00300300004b7c06da6776d42007c100636774300311d73a0336336433600f809d3743756c600300002302803102501901a7c100e0116383370367c02006da6ce2f837729d, 0x3e85de0f015502c2b83e740748c5161d924a19f0bb53702c00000202500301901a7c13776aa6dc65e0282f80363676f376000d02238000e67b2d041916734335c09b10368802d85d69604b0007c16da3776aa6a66dc046000002036028031025, 0x230287c17a600f00d0223a376011325041d5a029271d71e07423b2383a86e975c6f338000e2f837765e04b21134d3166df3592c51ca07c2ad06a1e969f70210311406852d32205830f0855311b10d93b67844062283893cb04d0c20db2ce2fb, 0x3416df6422c51ca07c2ad70210311406852d32205830f7741b10d93b67844062283897a53cb04d0c20db2ce2fb3e85de0f03e740704a24a1632b91565ec5161ec0bb57552113e04a00000202501901a00304603636701174311d73a0336336b0, 0x31604a3596df35c34d64e04a00000200e01901121102803133702c02501a00304600d0223806f307103636774311d73a0336336b00237c17a600f3a376011325041d5a029271d71e07423b2383a87876e975c0fb05669e69f15a65e62c7ff35c, 0x4060fc3897a53cb04d0c21990db2ce2fb3e80f03e740716304b05111f0ce1174d94d618505c1ac5400460005151552b84e057513f0510007601030d938975c75d0bb1104510730764564c70b204b0000020280310193370363676b000e011211, 0x4600d0223806f307103636701174311d73a0336336b00237c107423b2383a87a600f3a376011325041d5a06e975c00e65e64e33c23308535c3536266426df4196173712c507c2ad34f7c366770210311410906852d6436c57741b10d93b6784, 0x6f300d02238000e35c09b64e2d02b702d69602d00000202803101933702c02501a04a67a00367b01103636774311d73a0336b07c176000e0462d00f834a4197406436e035c1496886aa6dc04600000202803101933702c02501a04a67a00367b, 0x3a87601030d93890c252d7023cb0db3e80f03e701174311d73a03302803100301a04a67b33702c67a34f6433416427c14192d065e23309710968175d00f4b11d620b4c84fa0b404600000204602803101933702c02501a04a67a00367b036367, 0x7c2ad34f68170210311410906852d6437740d93b64063410fc3897a53cb04d6420c22511990db2ce2fb3e80f03e71d93f50460640765d01f102d0000026f375c7a600d0223800250190363676b002d6df2ad06840604d07c1143b607423b238, 0x3601902501a00e36b35c02c64e67a35002c0006816210f834164304600000200301101903636774311d73a0336b00230280317a600f00d0223a376011325041d5a002529201a07423b2383a875c6f338033702c04a67b67a02d6df4192c5, 0x3676b000d02207423b2383a802c6df41904a07c68210904a00000200301902501a67b02d03636701174311d73a0336336b002800d02207423b2383a87877603a36df4191ca07c6776820a77021030fc7741994cb0401854f24d920611f4f404a, 0x110032113160363676b002576002200d2b207c8856df88435c69e02c00000202d00301101903636774311d73a0336b002803102501a00d02207423b2383a875d76067b04602c04a6df38807c0c21033890d900300000200301902501a67b036, 0x6393cb0db3e80f03e71d93f54070230252ce01100326601971d71e32230f0386e903636774311d73a03363322878477400e21131602d6b002801a7c12922c51ca1e93592fb35c0fb5de24a2b91565165410bb1665215d017702300000200e019, 0x64e11d34d2d034b73a6830331b387018d8297cd3f21c61652cc02300000201900e0363670030236df36b35c34d64e0030000026f300d0223803a302c7b40687a600f76011325041d5a01030d938925123b07475c40604d1143b62383a80c2702, 0x43e01d00000200307801933702200d01508d7063a337505f6d268c33e0cc5720833b18297cd7d21041127c52cc1961a443e0280000020236e337801900d01a6d305409536002500000200302200d01508d7060193a300e01136736b35c7436e0, 0x6d237502800000202302564901933364a33701d64e01d00000202302564901933364a3376e337814c3606bd63701700302200d01508d7063a300e34b2d06833430782456930286d301d33e0cc57262d3b18297cd7d20831041127c52cc1961a4, 0x7cd7d20830781041127c52cc1961a443e02300000200302200d01508d7060193a300e0236e337802514c0176376493603336bd64a33701d35a02835133e1de0cc5728483166836813b18297cd7d20830781041127c52cc1961a443e01d0006d3, 0x246376456493603410236d302502c6190286272153576da0280006d36e302837534e67a0280001f72c634367a6c537502c0006837c96796c503b02500000201933301700302200d01508d7063a300e35133e1de0cc57231662d6836813b1829, 0x6be2f83333370694940126e97af15116547e01200000201901d6df36700e01102801a7c16d37c02006da3776a66dc02c3606be29d0696270566512111f702d0280006be2f834302d00000273d12773a03302c00000201901d6df3676e314c017, 0x1d0006d267a6da0ed34f09066b02800002537567a6da3473706c402500010e2156196ce67734a01d00000201901d6df36702801264564933701200000202801901d6df36700302200d01508d7063a300e01101a7c16d37c02006da02c360638, 0x74311d73a0330bf64a1b364361968335e27210e6183470236c66c43611b701700062368380935066b02300000201914c3600170126383330bf64a33702301d01d00001d67b6db1f703b1b210e62801d00001d0256286c602829d357679618347, 0xe0113676b074309907c11d73a0330d66e97af15111c16c10324e03415e18418718a3e41653a83b67843161e937935935c1430fb0566413c362c0c12002760fc3c487a41919a1092d04cb65e33701d00000201201901114c01702436001d367, 0x34a33d6e287a02535e05602400000201700302200d01508d7060193a300e18d8297cd3f21c61652cc02500000201901701a27601d01200d0ed34f6d205433d36065e05302400000201701901a7c10036c001200d0150223803a300f08d7b2706, 0x4e34e105c02400000201901102503d36001701a7c137701d01234a0456e20030786c002200d01508d00f3a33b18297cd7d20471c67731042503c13cd3cc0bd7cf18e1c31bf12c43a4e318f1204e102800001901701a27620001d01202468267a, 0xed34f6d205437736065e05302400000202401901701a27601d7c10036c001200d0150223803a300f08d7b201168267a34a0780256e209e03d63436024550a02811c2b21030341fd18a1963e43b73b63a57840fc12c12837d43a22e0fd4fe13e, 0x1202401701901a7c101102c36002567b7c06da29d10e62705600d01d6ce07c00302201508d7063a300e8293f230d16502800000200d01701901a01d01102402c3600540121f734f02561835e05602500000201d01701901a7c101200d276024, 0x2cc18a10d6102e26383330d63fe8292992b33f23b103d70630f3225d22ca53a19318f4e153e0cf02500000201701901a7c101200302200d01508d7063803a300e01102402c36002567b7c06da29d10e6270560286e97af11c16515e024000002, 0x18a38739c0de09e6b91c41a57c083e6c602583967865e34f3376506343632f11b954d00300000200d00301102201508d01902416c7cd01201701a01d04305400f3a33807b219829b38738176939c7f112c00e21131622c69f69e1a530d6b97d2, 0x6b801100035235769400f0000d575500e0007566bf00d00000201100d02200e3a338000f01900301508d7b201201701a6c07c101d02421104316c3160546383b17cd7d23813f219822c7733fe61010d2cc29b76930d0fb69e05669f7672e22fe, 0x4901971f79d17a0650eb3a301900001e0493b17606f68293857cd8510ec14e06f3283052bb2915580190006190156e33786360bf01e0b304916f69f69e18001700000261901235c34269e16f2a10b31b30150007372c700435801200036834f, 0xe6c57c000816f21a3580b36e30bf64b6276362c63351920242d012f0d802500021a3420480d817d0240007c06191ab0813b17603857cd2472d98790220000026d47c06196c53606b500d00e65068f6270110170bf64501934164c01d00001e, 0x286600086d47c037061900d05f00e6c501d3600566ad6b516f0110b36440bf64a02563621802204802c0000020086d47bf7c037037500d6c500e3606b500f61901d05616f0b30bf64a63602204834266266e6521b302502800000237001100d, 0x42f2f00c22ce0db3e817e4077215df0fc45102603f5dc03d00000288269962561624915484903b00000229024631d0b90380006d43703611d20d50b316f0360000486732b70310000026d73606ad6b56dc1d205073762e34235565202d000002, 0x41d4062332bc29215f1f44a53cb7a542f2f01302ce1a648302603f5dc02600000233734364d6670c077e71f79d7d12107800ab3a33808587741006396f37a623b1033c81141097a207a0680713e43b65a041d4061152bc29215f1f43893cb7a5, 0x67b03b34333c1f723f3670260000027c967b3503436671f784d03b0000020d56d86d70fb16f0b36c50310386a262969988203b33703d1b664e0c077e71f79d7d12107800ab3a33808587741006396f375c7a623b1033c87a209707a0683e45a0, 0x77e71f79d7d12106257800ab3a33808587746396f375c7a623b1b61033c87a209707a0680713e45a041d40623315f1f44a53cb42f2f01302ce4881851b419d47553e03f0360000026d86d70fb00802d6606c53610d56b516f0360b301a0267c9, 0x7a641d5a075c6f309723b75d3806e97021037b477410063915f3c806832230f3893cb7a53e44060c20db2382331f43e84a517e1301e14074887f37211591e857327902b02b00000234861901a67b0316d86d70fb6d40386a26298826580c0345, 0x1a67b66075d6f375c7a611323b07a27a2502667875a041d02b2b23b83a937b6e48851951ae0a853b46e3df4394372383063e017f3880c13e71f40da0444065513111f35b12613ba3ee1432513c003800000277e78071f79d3a311325071d71e, 0x3f28297d93b10fb00808f85045301025029b7697b539c3a71be2817f11ea12555b1301c820630b51d4fc26e0c95a60100000026b501a67b6e971f79d3a33800387f878511c7af70615e2d530f29952803800000271f79d3803a377e78033c6b5, 0x2b329939c2813e981032230f55b0100000022123f27608296f63b104c0107ea3a31fb8063e50210100000027606f604c30f3222123f28297d96296192b329919810d2cc2d12d886329f60b18a83c0100100005d276061010d2f73fe76704704c, 0xdd36702100000202866000802c6d86d702d0fb0310263486196dc6b501a67b03624538d6598820b86586250103001fc1900100000026603486596196b501a67b6290387607d96f68292123f201022620c5a244e0293fe10d05b83c7672dc59d]
private def sub_c_0_9 : List Nat := [0x3893cb7a504d0c20db42f3e82e92f617e5eb40772103b0006600316d40383702146c538d3486830380000211d202d6dc0380000020211d201a02c68a2213676c96ca35e02d0000020211d201a0dd1913676d36b935902c0000020b333312e638, 0x7cd3f204c7608296f63b137f0881e02cc03d0003523166952901dd03b3b17607d96f68297cd04c11b12608b0963f21452cc8630a260b03b0002901dd77e79d0b97803806f375c7a61130412507021037b45a041d09c7741000682c02b415f406, 0x26625e75d6f375c23b25c07a7877d78587b42271951893b846902006b3df27903800077e7806e92cd2d503f11325c26625e85819518951703f00000279d3803a36e97f878511c70615e08803f0000b312e04f03d0cd7ea03d0000020b312e04f, 0x5f1b30250250006522c169364e34603d0000023606d70501d237362573735534265203b0006606d40310386ad6b56dc3616c524538d34868303b6d86d70501d261f6256340b335534d09e12e62935904f1e203d77e79d7803a338003f7787af, 0x6e33523583160250007c07370482c761e08121a0d80250007c00b312e16f35261905601962764c3380240000020086d40286600100383606ad6b56dc36103b35212e3160b364b64a33503d19202534202461e0100006dc64b64a335192350683, 0x36d6e30256e971f79d3a33802077f878511c7af70632f15e2fa2c43960280007370046d47603977cd2470250000026c536000d00e7c036e0240bf02563665203d34235204802202400000202534236e3606621922d07c00bf63636d36c022644, 0x2b285877410071d5a041d1033c863906871e15f3e44063053283893cb7a523821c0a604d0c20db0a40403e859347c17e0e714f4074aa16302e57102e00079d7f87850050050000021eb3606d47c068b6523523426196a27370040bf62763649f, 0x3050780968293b17cd3a33f21041267d22bb2910402cc1961bd4400430002ef2cd5cf0400007606f632830582914e06f16b0ec2bb29155803f0000b312e7c061977e6e971f79d7803a338000575d6f375c7a611323b0e907108525025e280787, 0x7c061900d00e6c56b863634a0bf3380176450b364c62f16f69e05602e7607d903f04c81085144e02905b8333fc39c2810400007608296f63b130532803f7cd0433f229f2ef2cd0407f616080625e28059303f0002bb2910400400007606f6328, 0x3b00000236003b1d26627373420280000103660086d47c03706c502402804435212e3160b30bf63610e36c6446e33580240000026c56d40240281eb00d00e7c004036d36c0176e36460430440006df64535834169f69e62735f0430000026d4, 0x36d6bd6c93490450006ca1e234936c6bd0440000316720310000020247bf6d76d801036e3660083600286dc3390061eb63634236d36c7376736726e334301268b88074088203b62564e33c35061c03b0006bf24524468c64e6dc3466af652360, 0x2fa8252cd80c0467f681528825e5940200002912c45d004600035071f79d38004670278588580b3b83a975d6f375c23b0200980793df23823320e4a402000071f79d3803a36e985885e11c7af70615e2fa2cd32f3052912c45d00460007bf044, 0x7c904636d36c6ca6e33672a11d000666266a3160fb1d209f19234302001000000201036603b6c50247bf0310457c93616d76d836e6bd6366c93672a11d033803a66266a3160fb64b64c1923430200460000207607d96f682980a80f81132f305, 0x1d22250bf0086d405f6276360243523162a10480251a20240000020220560482a10240000020103676b43615b70086d473701e0b334904912e66d38d0280526190813b17603857cd24702000000201036636e0246d86d77bf03b6c5361031045, 0x7a04a00071f0fe10370279d3803a32ad77e7806e915111c7af6c00997b215e0342d518729917c0460000026c96b000864436836d6b566036034f03861903b0000020106d43675b70201d202461e6192a13523160200000020103675b76b4361, 0x206c904a01e0b304912e0f80dd6196dc2f27c00d56d816f0fb0200000020206c96b00100086d400400703b2f27c05b76d86ca36001a36d0d603866071f79d02634f06a0fe1ca38067b24538d2116596298822b664e62534c33c6420466f302b, 0xdd6196dc2f27c00d56d816f0fb04a0000020200100086d86d71d26dc5b736001a0316d36d236d66002d02634f03667b38d6b965988265804a21226504c29e2c230d82719816002d00001a67b71f79d0fe2ad38070216c6f302b07a04a0006d4, 0x11b08b0961262eb0af2cc7d20a20380006c50383660360000020200100086d46b06c904a00403b6dc2f27c05b76d86ca36001a36d0d603866002671f34f0361ca2ad67b24538d65988265862534c33c6421610460260006d401e0b304912e0f8, 0x2601000861e6193523160363603426b466d65221a03877e79d7803a338017b6f375c7a61130417b406852d2507021034065a041d77410004d2c02b415f43142f3897a50db2f62e90c23e817e4071635eb36610e0e202600021a3b17607cd04c, 0x64936836d6b80190000020200100086d402d7c03700bf02605f6c56363606b403802204834266d6820112c66e302200000200837005f6c53606b47c00bf63662735210e3166e335d64f68e2c60382c80810380000026d402d7c064a64b0bf370, 0x4934201e66d1b36820240bf0112c66e301000000201000801901d3600285b70190000020196d76d80220b30200106383336b436100d03600e0fb16f01d0000020220b312e0200100086d47c037035200d61900e05f16f6c505636001d6b4019, 0x2101d00000273703373b73d0116d40100905b76b500634201901d0000451ed0190000026d40100906d76d86281d273703373b73d0286c60213716b46b563d1ed0500456620110000026d40080100197bf7c037037500f6c56193606b4084048, 0x2200000201101a0106c624901d6d40907bf6d76d83160073676be08c8206386d235962c36d34f09e0df2f363422c33c33771f79d61788438088288564e2b216c6f302b07a0200000020d56d40100906d76d87370330b373b16f73d0fb01d360, 0x88261723f2a16be5da0200006c624962502688202600064d6a02686be5da0260000020dd7402a11f70240000200110106c62492116290221b62c162502200000221101a0106c66d40907bf0dd22c2a185471f79d6be6d28843598856e116c161, 0x110106c624901d6d40907bf6d76d801a02069a0fb69621188267b67a02233c63426809e6be1f734a0200000020106c66d40907bf61723f3472a16bd6be34f02200000201101a01d6d40100907bf6d76d802002267b67a02464d02633c03c688, 0x20013605b76b536e00667304868b88074088269664e34602000000201d0116d40100907bf6c62490190486730046720203676be5da0190006c65b76b503a2741ed36e6276366ba35b34c64e0200000116d40100900205b76b5006019019000, 0x6d86d77bf00b6dc6286371d23687370336b073b73d0286c602137163d0506ad66236d3496e200b0006d40100907bf6d701101d01902002f0301c567b34201400b24900b0000190116d40100907bf6d70486736720200125da6d304e355020000, 0x33701000000200b6ae6383331d26616d26d334f67a6726606d76d82452496c66bc36c2310fb68d21188235d69968c36300a0000026d86d71f900b6613600286ae02f04800920579d38000a6900fa74000900037335500a00a0000026d4010090, 0x1fc3a33808847af88575d6f375c23b3c81002b209707a3e412c1142382333b64a420620a4fe4ff12101900000263833388262b2112c185422c71f79d88488516c1610190006e18793596560110000023331d26d76d800b0fb2116a288268c625, 0x63833e1f86be63d62518327301100000a01401100a00063800b6616d26d334f67a6726ae01022101137823063402c0dd0190110000196c601900000263800b6ae3376d86d733c2213331d26616d26d334f67a67201964e0e421131622c71f79d, 0x77369829f0550f22096f86fa6fb6fc6fe39401f82701f00007771f83d83f7601c76c06c109918a1b81c047d0200006d700963833e24936562563404409e27301d00000b6d42b77ca6606c46c536501900000900b6610486720315da6be014000, 0x96d86d700a01101904901e1d21f701463833e66036e01d6c408a6bc68c62a64e36c1916e26bd65602001f71f79d7d138024185800c0b965575d6f323b3c809807a3e423823320e4a401d0006c43b18047606f68296f16c06f21370ab31d063, 0x12e6b635261962801900c00000200b00963800a00c6b601a3331d200a0006d86d700900a01101463833e00b6610190491f701e1d201d3486c56bd34f6e337834e63437108a62a1ee2900ab31d7020b976185824300c68c65519100c00000b661, 0x6953166b66e971f79d3a33800117f878511c7af70615e16501100071f79d38000b6d47c00bf64a64b8093706c521d6f30110710110006d43706c57c00ad00b6b60bf3522140b82d003e66c64f34835f6180110000026d47c000b01e0b3333049, 0x7606f63b17cd04c3f232231801a7f67ea16080627a2712e02e859801a0000027cd3f204c7608296f67d986116508f61010d29b7862cf2d70d72fe7b539c1c418b19753c01a0002b735066c0140000026d437000b7c00bf64a64b8096c521d352, 0xb6b664a64b8090bf3706c521d3522143160b86952d00113b17607d96f601461835f64f01a83c37c7713f202904c8633223188612e02e816080627a2715980110007608296f67d901a14a1328108513f244e02959d05b3fc39c28101a000002, 0x4740140007d93b17c06286be0bf61835e6e235231664b64a7cd12612a01413a0470b13fd7050bd70740028d0d27d23c53bd0570140000027606f604c3227cd3f27d93b101a31883c37c8638612e02e816080627a2715980140000026d47c00ad, 0x3e46a02c13b73b678442611512437d3793d21841434337bd3c37dc7fd3d10c10da3c440f8521392bd51201a0007c06286be0bf61835e6e23b17607d982909609901483d14a1081bd1c015015c8253b43b53b26ab42a3833fd77d0be7a8289284, 0xbf61835e6e22373526c664a63801471f79d3a33801bb70285801a11c3893ce75d6f375c23b1003c80c23880710793e414416220e49201400000270285810371f79d3803a377e7806e93763161bd1c00d90961517af70609915e0347b2165150, 0x7c062835231621104c0b119870570701f00076083d10815b01d00071f79d3a338001a2b23b83a901c78576b8857830a823b5a041d4394377872c02c532d33023223556101a00071f79d3803a37c06283526c670201a32411c01a0007c06286be, 0x7c000b6b60ad0116be62835223731601435066c64f5da34f1f76e221123001a3b121212612a01d13a01f01400000200a6d47c06380116283523162376be0ad00b6b60bf61835e6e201466c64f34a1f721101a3b121212612a01d13a01f014000, 0xbe0991c07a828428947401d00010883d6d43523167603b112601d29068f35e6e212a15b01d0007606d47c061e39701d00000200a6d47c06283526be3b103523021235e1266e212a01d13a01a01a0007c062835223001f01a0000026386d400a, 0x1cc1e74c35f505e01b5c60200007cd0473b11263f204c7c06283523166be7608296f67d912a0f325060b15b2cc14568f0b101f0006d47c02a411e3523167600968297d983d14a10801d2901bd15c8253b43b53b268f6ab42a38335e3fd77d6e2, 0x61010d2cc86329f29b7077672cf2d82fe83c60b08f8507b57052db1bd7860422e32dd76938239c3a72811c47f17503e93d03c44084333d52822551420203f501b3084155cd7642933d701b0003e97608296f602055a7031c859f51d066020000, 0xa7c064a33e00b64b80965e0146c66be6283522373163652a40ed01a11e01d7cd01b1dd16080668f0b101a0007cd0473f204c6be7c06282a40ed3506c62373763523167608296f67d93b164b64a63829930f01f6e234f35e6a123a2a71453fe, 0xdb2511624303f54932f61301e159751d17501b0006386d400a7c064a33e00b64b80965e0147606f682901a0313706c46c53656603483506516833523160b86952901dd7cd04c2992a73f230f31814510d2d82e35d101a0007606f63b16386d4, 0x80965e3706c46c53656603483506516833523160b86950b96f311307107a0852662714b326125d01b2b21951a346d01d00077e78071f79d3a30b911325071d71e7a641d5a026623b6f33806e97c07021037b409c1000d930f3c80683cb3893e4, 0x1951a30a823253b46d0673df43943742707f23832d04d0da3e043017f0ca1f33880c11012614691880204b634f6e22c52355610200000023881d82563c018248e52901f1ce57302000075a02a01f00071f79d38077e7806d47c064a33e00b64b, 0x7a53893e44060db0c204d4303e82f617e4073e77211d902134f16134c12c01b5ff0b75160200006e22c52fb5ec0210000b97a677e78071f79d3a311325041d5a02c023b7872712663806f307175c75d2116b56606e97c02b23b83a937b6e4885, 0x78442612411637d3793d21841434337bd3c37dc7fd3d10c10da3c440f8522bd2ab5120210003656600ed71f79d3803a377e7806387c064a33e64b0b96f375c7a611323b07107a2505a041d2c00207021037b411409c7741000d93c80687843cb, 0x6be6283522373160206a135e6e20212b23b83a901c78576b8857830a823b5a041d4394377872c02c532d33023223556101c0007c06283522c16a16a06c637671f79d3803a377e7807021038583247b209615111c0990341bd1c03e41503b73b6, 0x6c501a3656b601121d66b21434867a0110006d43706c56c403100b6606ad34834765168321401a0006386d400a7c000b64a64b33e80965e01401a01c04861e6720315da6be01400071f79d3803a36386d400a7c064a33e00b64b80965e01d6c6, 0x67211e01400000200b6d400a7c062835212e0b30c53606b66376d26ad66236c3426e126b0110006d400a7c000b63800c0bf0146d20116c66be62835e35223761834711e34f66c6833652306ad00c0006d47c000c64a00b64b8090bf0313706c4, 0x36e66034834f5da6360490bf01e0140000ed2d066087934a36c6e20140000026d400a7c000b62863735212e0b30c564a0bf64b3606b633501101434201a6521920ed2d061834a35e6e201100034236066f01a00000a6d47c062835212e0b3637, 0x201e60200000023603426520ff6062e51685460200003b17607cd04c0960781261042eb0af2cc7d21bd19644001d0006d47c001e0b304912e16f35269f69e05601764502e3b176003f09607804c85183d1081261041bd19644001c000014192, 0x3426816d47c064a64b33565201a62d68c2d901d77e6e979d7803a338017b6f375c7a611323b0e90710852507872b285877410063971d5a041d1033c806871e15f3e44063283183897a53cb16204d0c20db49642f3e84cc2f62d617e47c181185, 0x3c806871e2c029a15f3b67843e44063283183897a53cb12b01604d0c22511c20db42f3e85c52f62d617e4073e71d90211851754815d303230c5fe0200000024e20b71c95392782645a753651d1e817015316855b02100000236000b6b636c6b5, 0x40772102100000200836034265266200b01a6d437000d00e6b67c034801c64a0bf64b1b333e63649f2c633537868102035231621a01d77e6e979d7803a338017b6f375c7a611323b0e90712802502717872b285877410063971d5a041d103114, 0x85183d1081261041bd19644002100000502102100031662d01301300021a01d79d02138017b02200071f79d3803a377e7806f375c7a61130e92502b28587741006395a041d1030682c029a15f4063897a53cb04d0c20db42f3e82f62d617e5e4, 0x4073e71d93f50221851754815d303230e5fe0220000020084e21220b70f55391c12784f35ad5361380e70f62e718154002200000200b0110083606b66d400a7c034201a6626520146e36490206820220130210140000213b176003f09607804c, 0x20083606b57c081e0bf34863637864b64a21a01d77e6e979d7803a338017b6f375c7a611323b0e90712507872b28587741006395a041d1031143c80682c029a15f3b67843e44063897a53cb12b01616204d0c22511c20db42f3e82f62d617e, 0x7a611323b0e92507872b28587741005a041d1031143c812915f3b67843e47a512b0161bf1c24e200a00000200b6d400a7c000c0110083703606b60147370482c761e00467264a0bf64b87934811e2c633563664967136c02269003d352008000, 0xa34201a6626521922d087900c6286373575da61800a00000b6b66d47bf7c037563636c66e34f02064900c0000026d47bf7c00130bf36000b04861e61d87911e6373703752c600d00f63667100e6902d901737701d77e79d7803a338017b6f3, 0x4d0da3e043017f3111f33880c11015c12612874b600c0000026d47bf7c000b3606b600a73701e0b334201a04912e6528793521a162800d37500e16f05669f00c5da02064900a0006501da04000c00000200b3606b66d47bf7c064a0bf64b335, 0x50f2c33d75db29500c0007c06283523576a112e0b30bf6186c62373476833166be11e2901dd29d64a63877e6e979d0b978038075d6f375c7a611323b16107107a2712667877d785853b7b41951a33b837b6e40670a82593df43742732d2386e6, 0x11e6c623734729d64a00b63864b8096a131611a66b6832901dd03900c3b17607d96f68297cd04c2993f20471261453fe61010d2cc86329f29b7077672d12d82fe83c60b08f85038770578676939c3a72817f11c47501063d03c44083d5255142, 0x5ff1293cb3897a53e44061240db0c22511c41ba04d4303e82f62fb17e3e71d93f500f1190ea51361301f15206117544300c00000277e78079d4e113e1931ac19e4ef52913c0ac4de00f0006d40087bf7c062835212e0b314c00a6be3570bf618, 0xb6c66be62835235712e3166a10b364a0bf64b23761880929d34711e65f36568a00c6e16d16c833e1920ed2901021dd77e79d0b97803806f375c7a611323b20f2502712667877021037b411471d5a041d7741006390d93c80683b678471e2c0, 0x3763523570bf0136a16180123583476b06436c837834f6832901021dd77e79d0b97803806f320f7021037b41147741000d93b678412c7a51241c41ba1c24e000a0006d40087bf7c014c00a00c3703756c50080000020086d47bf7c014c00a638, 0x62769e69f01e04961914c34164c02e3b176003f09607804c85183d1081261041961bd44001100000b64a0131b32a200f0000026d47bf7c014c00b35235712e3166a10b301235834201a1b300c0006d47bf7c000821537529d6c662863764010b, 0x16f41905662701164534a6b834f65033864c01477e71f79d0057803a33801130e928825e28025085871d71e30532f3285b600500001e0497c014c3b176003f09607804c85183d1081261041961bd4400140000027c062837000d00e0b316f056, 0xa00062704333834a6606b834f00c0000020096d40b312e1a100d00e7c035262814c36073734265201e04900b01a02134801c34a34f6b800a00000200800b6d47bf7c014c00a3606b600c69061962801237037534200d00e01500f01e0b3049, 0x7c014c3606b600c04800401202569071f79d0a33523800e91056a12c12b20912776ad00c0006d40097c014c34200f00c00000200b6d40097c014c3606b673701e0b334201a04912e6523521a162800d00e01516f05600a64c00c348660622338, 0x35e6a171d71e31812c27164b64a07075d6e90bf6186b666f33526630f66b34d35007a6c749301b81e1301e10b76c847859560a1c21851e400a44549508200a00075a06000a00000200b6d40097c014c00a00c61e01a00900000200a00b6d4009, 0x6180232306a10b900a00a0000026f371f79d3803a36d400b66165135212e0b37c06733162a16446b020f7b40687a677e78011325041d5a01030d938925123b3c83e475c40604d7027741007a56393cb0db0c23e817e3e71d93f54302f6238162, 0xc7c021564434f6603656c66c437000700000b6ca1d26ae07700c00000200500800b6d46736616517c035212e3160b32a164a0bf64b6b06c964435e6a161802300a10200a00000200b6616d465135212e0b37c06733162a164435e64a64b0bf, 0x1ca24901035935e6a100700000200900b6d400700d2a13673166b666200601301e04901962835211800e3550060006d76d80506253713731f86c434300e0006d46c90f81ff68221534f6ca00d00000900b6d43496c90f804901e0072112906b6, 0x15c8253b43b53b27716ab42a7787ab7b03831a777d0870be26a46d7a846f26f0010006d41697603977cd00700000200900b6d40066291d06c90f800d04901e0077c064464a0bf64b34f61880935e6a268c35f0060006b06296ca1d20d671f00c, 0x100000200b00800500900a00673704800403101236769a0011d26ae0fa74000100000200601273700436765200b6b600903169a6c60010486d47c021535264a64b3651056a12c10186ad64e00771f14183d14a1087608293971961bd078096, 0x20010037670010000037600030000013fe00100000100200400563a00200000115c0050000033b100400000300170c00100000100400100002700400400075970b00400000377e003000002780003000001027002000001037001000003001, 0x0]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 12 12 4095 63 3621 106 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 183072 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 183072 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 183072 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
