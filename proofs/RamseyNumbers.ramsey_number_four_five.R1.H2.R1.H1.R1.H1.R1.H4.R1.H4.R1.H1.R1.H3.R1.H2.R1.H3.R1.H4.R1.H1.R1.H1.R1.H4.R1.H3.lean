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
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true), (71, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 183072) = true := by decide
private def sub_pt_0 : List Nat := [0x630630004b0630002b0630001b063, 0x3c063000390630004d0630002d063, 0x3b563000561630006c0630005c063, 0x7c663000766630005e6630007c563, 0x1400f48b1c01b28b1400f28b1c05a08b, 0x4d671000496710004947101401b48b, 0x518710004d87100049871000516710, 0x5a4710004a07100049c7100049a710, 0x568710005e67100056671000526710, 0x5d4810004d481000494810005aa710, 0x5d8810005988100049881000596810, 0x5a0810005de8100059c810004dc810, 0x5e681000526810005a4810005e0810, 0x5d491000494910005aa81000568810, 0x498910005569100051691000496910, 0x51a910005d89100055891000518910, 0x49e9100055c9100051c9100049c910, 0x56691000526910005a4910004a0910, 0x49aa10005aa91000568910005e6910, 0x526a10005a4a10005dea100049ea10, 0x59cb100055cb100051cb10005e6a10, 0x5aab10005e6b1000526b10005a4b10, 0x5e6c1000526c10005a4c10005a0c10, 0x5a4d10005dcd10005aac1000568c10, 0x5a4e10005dee100049ee1000526d10, 0x5a4f10005aae1000568e10005e6e10, 0x569010005e7010005a501000526f10, 0x4946180045461800569310005ab010, 0x496618004566180059461800514618, 0x598618005586180049861800458618, 0x59c6180045c6180059a6180049a618, 0x4a0618004606180049e6180045e618, 0x56661800526618005a4618005e2618, 0x454818005aa61800568618005e6618, 0x598818004588180059681800456818, 0x4608180045e8180045c8180045a818, 0x56681800526818005e2818005a0818, 0x4949180045491800568818005e6818, 0x498918004589180045691800514918, 0x49c9180045c9180045a91800518918, 0x4609180049e9180045e9180051c918, 0x526918005a4918005e2918004a0918, 0x49aa18005aa9180056891800566918, 0x5a4a180059ea180059aa180051aa18, 0x51cb180045cb18005aaa1800568a18, 0x568b18005a4b1800460b180059cb18, 0x4a0c1800460c180059ec18005aab18, 0x5a4d18005aac1800568c18005a4c18, 0x5a4e180049ee18005aad1800568d18, 0x568f18005a4f18005aae1800568e18, 0x5ab01800569018005a5018005aaf18, 0x496520005d45200049452000569318, 0x518520004985200055652000516520, 0x49c520005da5200049a520005d8520, 0x5a452000520520004a05200051c520, 0x568520005e65200056652000526520, 0x4567200049472000454720005aa520, 0x458720005567200051672000496720, 0x49c7200045c7200049a72000498720, 0x5e2720004a0720004607200045e720, 0x5aa720005687200056672000526720, 0x456920005149200049492000454920, 0x49a920004989200045892000496920, 0x49e9200051c9200049c9200045c920, 0x5a4920005e2920004a092000460920, 0x5aa920005689200056692000526920, 0x5e2a20004dea200049ea200049aa20, 0x49cb200045cb2000568a2000526a20, 0x45ec2000568b20005e2b2000460b20, 0x5e2c20004a0c2000460c200049ec20, 0x568d20005e2d200049cd2000568c20, 0x568e2000526e20005e2e200045ee20, 0x527020005e302000568f20005e2f20, 0x5d4628004946280056932000569020, 0x598628004986280055662800496628, 0x4a0628005de628005da628005d8628, 0x56662800526628005a4628005e0628, 0x514828005aa62800568628005e6628, 0x5188280059682800556828005d4828, 0x55c8280049c828005d882800598828, 0x4a0828005de828005dc8280059c828, 0x5a4828005e0828005a082800560828, 0x568828005e68280056682800526828, 0x5a4a28005dea280049ea28005aa828, 0x5a4b280059cb280055cb28005e6a28, 0x5dec28005aab2800568b28005e6b28, 0x5a4c28005a0c2800560c2800520c28, 0x5a4d280055cd28005aac28005e6c28, 0x5e6e28005a4e28005dee28005aad28, 0x5a5028005aaf28005a4f28005aae28, 0x45473000569328005ab028005e7028, 0x458730004967300045673000494730, 0x4da7300045a7300059873000498730, 0x4607300045e7300049c7300045c730, 0x56673000526730005a4730005e2730, 0x5daa30005aa73000568730005e6730, 0x49cb300045cb30005e6a30005e2a30, 0x5e2b3000460b300059cb300055cb30, 0x5dec300059ec300045ec3000568b30, 0x566c30005e2c30004a0c3000460c30, 0x566d30005e2d3000568c30005e6c30, 0x5e6e30005e2e30005dee30005e6d30, 0x567030005e3030005e2f3000568e30, 0x49aa380056933000569030005e7030, 0x526a38005a4a380049ea380045ea38, 0x526b38005a4b3800460b380045cb38, 0x45ec38005aab3800568b3800566b38, 0x526c38005a4c38004a0c3800460c38, 0x45cd38005aac3800568c3800566c38, 0x45ee38005aad3800566d38005a4d38, 0x526e38005a4e38004dee380049ee38, 0x5a5038005aaf3800526f38005aae38, 0x5daa4000569338005ab03800527038, 0x45cb40005e6a4000566a40005e2a40, 0x460c40005e2b4000460b400059cb40, 0x5e6c4000566c40005e2c40005a0c40, 0x5dee400045ee40005e6d40005e2d40, 0x5e2f40005e6e4000566e40005e2e40, 0x49aa4800569340005e3040005e6f40, 0x5a4a48005e2a480049ea480059aa48, 0x49cb480045cb4800568a48005e6a48, 0x5a4b48005e2b4800460b480055cb48, 0x51ec480045ec4800568b4800566b48, 0x5a4c48005e2c48004a0c4800460c48, 0x5a4d48005e2d480045cd4800568c48, 0x5e6e48005a4e48005e2e48005dee48, 0x5e7048005e3048005e2f4800568e48, 0x5a4d50005e2d500056934800569048, 0x568d50005e6d5000566d5000526d50, 0x526f50005a4f50005e2f50005aad50, 0x569350005aaf5000568f50005e6f50, 0x566e5800526e58005a4e58005e2e58, 0x5e3058005aae5800568e58005e6e58, 0x5e70580056705800527058005a5058, 0x5e2f6000569358005ab05800569058, 0x5e6f6000566f6000526f60005a4f60, 0x5a5060005e3060005aaf6000568f60, 0x569060005e70600056706000527060, 0x5a4e68005e2e6800569360005ab060, 0x568e68005e6e6800566e6800526e68, 0x527068005a5068005e3068005aae68, 0x569368005ab06800569068005e7068, 0x5e6f7000526f70005a4f70005e2f70, 0x56937800569370005aaf7000568f70, 0xb1062010a9062010990620100569380, 0xbd062010b946201089462010b906201, 0xa188201099882010bd862010bd46201, 0xbd082010b9882010b1882010a988201, 0xb44a2010ac4a2010a44a20109c4a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xb5222010b4e22010bd8c2010bd4c201, 0xbd883010bd483010bc8830109c88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd8a3010bd4a3010bd0a3010b9ca301, 0xbd4e3010bd0e3010bc8e30109c8e301, 0xbda83010bd643010bd243010bd8e301, 0xaa0c4010a20c40109a0c4010920c401, 0xac8c40109c8c4010ba0c4010b20c401, 0xbd4c4010bd0c4010b50c4010b4cc401, 0xbc904010ac9040109c904010bd8c401, 0xbd904010bd504010b5104010b4d0401, 0x9a4e5010bda84010bd644010bd24401, 0xba4e5010b24e5010aa4e5010a24e501, 0xac525010a45250109c525010bd4e501, 0x9ca25010bd925010bd525010bd12501, 0xb5225010b4e25010aca25010a4a2501, 0xaa5060109a506010925060108a50601, 0xa49060109c906010ba506010b250601, 0xa4526010b5106010b4d06010ac90601, 0xac9260109c926010b4526010ac52601, 0xbd526010b5126010b4d26010bc92601, 0xaca26010a4a260109ca26010bd92601, 0xbd646010bd246010b5226010b4e2601, 0xb2507010aa5070109a507010bda8601, 0xb4d07010ac9070109c907010ba50701, 0xbc927010bd907010bd507010b510701, 0xbd927010bd527010bd127010b4d2701, 0x9c928010bda87010bd647010bd24701, 0xb4e28010aca28010b4d28010ac92801, 0xbda88010bd648010bd248010b522801, 0xbd249010b5229010b4e29010aca2901, 0x628831105a883110bda89010bd64901, 0x6b08311062c83110828831107288311, 0x628a31105a8a311083c831107308311, 0x6aca311062ca3110828a3110728a311, 0x7b4a3110730a31106b0a31107aca311, 0x73143110bad4311083ca3110838a311, 0x6b163110a41431109c1431108394311, 0x628c41105a8c4110bb5631109b16311, 0x6acc411062cc4110828c4110728c411, 0xaad4411062d4411083cc4110838c411, 0x62d45110b3d64110b35641107314411, 0x839451108b145110731451108ad4511, 0x7b5651106b1651108c1451108b94511, 0x62d461108b5851108bd651108b56511, 0xab9861109b98611073146110aad4611, 0xbad441909ad4419062d441909c1e611, 0x9b944190839441909b1441907314419, 0x9b1641906b1641909c144190bb94419, 0x9b5841909bd641909b564190bb16419, 0x9c1c41909bda4190bb9841909b98419, 0x628e51905a8e5190bc1e4190bc1c419, 0x6ace519062ce5190828e5190728e519, 0x83ce5190838e5190730e51906b0e519, 0x9b1651906b1651909ad4519062d4519, 0xbad4719062d471909b5851909b56519, 0xbb94719083947190bb1471907314719, 0xbb567190bb1671909b167190bc14719, 0xbc1c71909c1c7190bb987190bb58719, 0x72906210629062105a906210bc1e719, 0x7ad062106ad0621062d062108290621, 0x839062107b506210731062106b10621, 0xb2d462109ad4621062d4621083d0621, 0xb4146210b3946210b31462107314621, 0x939862109b566210931662106b16621, 0xb2d48210aad48210b41c62109bda621, 0xab948210b3148210ab1482107314821, 0xb3d68210b35682107b568210ac14821, 0x5a927290ac1e8210b51a8210b358821, 0x62d2729082927290729272906292729, 0xa2d4729062d47290731272906b12729, 0xab147290a314729073147290aad4729, 0x7b5672906b167290ac147290a414729, 0x62d49290ac1e7290ac1c7290a398729, 0x9b16929083949290731492909ad4929, 0x5a9283109c1e92909b9892909b58929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x62d4831083d28310839283107b52831, 0x62d493109c1e8310839483107314831, 0xab14931073149310b2d49310aad4931, 0xac149310b394931083949310b314931, 0x9b989310ab589310abd69310b356931, 0xb41e9310b41c9310abda9310ab98931, 0x8292839072928390629283905a92839, 0x83d28390839283907312839062d2839, 0xa314839073148390aad4839062d4839, 0xac148390ab94839083948390ab14839, 0x9c1c8390a3988390a35883906b16839, 0xb2d4939062d49390ac1e8390ac1c839, 0x83949390b314939073149390bad4939, 0xb41c9390b3569390b4149390b394939, 0x73149410b2d4941062d49410b41e939, 0xb3d69410b4149410b3949410b314941, 0x490820003908209c1e94109b98941, 0x69082000610820005908200051082, 0x638820005b882000538820004b882, 0x6d8820006d0820006508200064882, 0x5a1020004a1020003a1020006e082, 0x539020004b9020006a10200062102, 0x6510200064902000639020005b902, 0x3b2020006e1020006d9020006d102, 0x6b202000632020005b2020004b202, 0x63a020005ba0200053a020004ba02, 0x6da020006d2020006520200064a02, 0x5bb0200053b020004bb020006e202, 0x6e3020006db0200064b0200063b02, 0x3990a0006e5020006538200064b82, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6d10a0006490a0006c10a0005c10a, 0x4298a0003a98a0006e10a0006d90a, 0x6298a0005a98a0005298a0004a98a, 0x5b98a0005398a0004b98a0006a98a, 0x6498a0006c18a0005c18a0006398a, 0x6e18a0006d98a0006d18a0006518a, 0x63a8a0005ba8a00053a8a0004ba8a, 0x6c28a0005c28a0005428a0004c28a, 0x6da8a0006d28a0006528a00064a8a, 0x5c38a0005438a0004c38a0006e28a, 0x6dc0a0006d40a0006538a00064b8a, 0x639920005b9920004b9920006e50a, 0x649920006c1920005c1920004c192, 0x6e1920006d9920006d19200065192, 0x542120004c21200063a120005ba12, 0x6521200064a120006c2120005c212, 0x4c3920006e2120006da120006d212, 0x6539200064b920005c39200054392, 0x4ba9a0006e5120006dc120006d412, 0x5c29a0004c29a00063a9a0005ba9a, 0x6d29a0006529a00064a9a0006c29a, 0x5439a0004c39a0006e29a0006da9a, 0x6d41a0006539a00064b9a0005c39a, 0x63b220005bb220006e51a0006dc1a, 0x6c3220005c322000543220004c322, 0x6db220006d3220006532200064b22, 0x5c3a2000543a20004c3a20006e322, 0x6dc220006d422000653a200064ba2, 0x4c32a00063b2a0005bb2a0006e522, 0x6532a00064b2a0006c32a0005c32a, 0x4c3aa0006e32a0006db2a0006d32a, 0x653aa00064baa0005c3aa000543aa, 0x4c3b20006e52a0006dc2a0006d42a, 0x653b200064bb20005c3b2000543b2, 0xc0006e5320006dc320006d432, 0x6c0000005c0000004400000024, 0xbc000000a40000009400000084, 0x5940000057400000564000000c4, 0x5d4000005bc000005a40000059c, 0x61c00000604000005fc000005ec, 0x8940000067c000006740000062c, 0xff400000cdc00000cd40000089c, 0x101c000010140000100400000ffc, 0x103c000010340000102c00001024, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x10bc000010b4000010a40000108c, 0x111c0000110c000010e4000010d4, 0x114c0000113c0000113400001124, 0x43d000001cd0000116400001154, 0x23e000000f5000000ee]
private def sub_c_0_0 : List Nat := [0x529368191484a80c8004db528a554b16b528002534d99b72a25300096535e534a794c0026dcd994d298002469652ce590009b7366594b20013666da4648c0026da975305ae6f8009b6a626f0009b6a5e6e8009b73652a4dc, 0x2f64cd292890952a00028a5385f25380052a5353ea96000a526f8e11b8520a6a7f29a0014a4df2644dd5a295000a541b03600136e6c83629a96d2e2530dc0d8004d99b60d8a6a5306c0026ccdb4a937c1b25352a0026dcd9, 0x4af37c9bce2000b15631c39c20012303206cb3d658925764d4bea655760014a4d99b60d8192964a729e544e056aacd5d9324a812c12a8b576002542b5966ace700005293666d97a26412d2a4b30005e89928b2f40026ccdb, 0x9b6aed4cce34a693d3b09296cb35664b7293390ed8a64a4a465384a9ca0026ccdb2960d128ce400137d4a9344ea9f070ce3001369231352faa3132ce11022992c2990402495fa990013652da5c0dd3892c25800136e6ca53, 0x4a295671a539ce12d451c32f8af54e0359d00026dcd94aa9452925626739c004db9b33955da999c694d27a654ce08e7319f2f64ce5427c4c4a28790cd484988002949b6ad53dab3264a61340dd104909370cd9cc001234d9, 0x15298d310009b336e6d294576a653b24f4c539272ce34a6a2a539c32f80895a25b04aae163abd08d3a01acb195494a584ad266ad49926410497a55cac0012be574ab00129a594d79532aa564ab9540026ccdb4b0ae15e023, 0x4aca90252a4000a655dac49500026cabb4b6970372bb001368258465aaaec004d953296d2e06e5320026d02004ab194c8009b73654a2bb5329d927ce34a698a724ac9c12a270ab54f6acc119324b6a60258dd570b2921025, 0x51e0026bca69b32c9310f054937cb593451e95d26ca91c240d4613552aad556a4e2f72b163a62001368100465812b0004b29b335e534db4a43c254103952a954784a51e002594d794d36e6c8f04a72a14c90358f2a54817b, 0x49aa189b8dc4eab48004d99b694d4804b5a4b4cff2a40012ca6ccd794d36c7828f4a72a081ca952096025ad25a67f947800965366534d79b43c1314df2d64d147a5749b2a470903518ae49a94b52aab15b2ad49c7f8232d4, 0x9b691a5949e96927e5aca0943270002469af2724ec9c00091a6bc9c9380013b25848a996724af532ae163abc09670d4529556aac4bdce000136e6ca539be916722d21c32bd40caf00137c7092650f2bc004db9b2a5129cdf, 0x33ead13e4b320c9f53f0dc93a0014a2b55664c9598009b736523253532b1e5428f4c4961520a648a9949aa769c13901903656cae824ce7048adcbd2af56067cbd0009b4a524e25804012d4597a4fa3725125e2f40024e4d9, 0x9b33692a25356d274bfa8b57812c2303206cb24bf8009b736529a8a4c612054a4293a0026dca648d3666d25351e98a542992f52a4532454ca4d53b4e4578ad819036092ae92dc9d538b24cf846566a2cbd00052812d45ab3, 0x136e6ca9448c94d2c2af564a90990a6526aecbf8009b73665929448c5e92999f12a4d4bca5855eac9521322fe29949abb12a00133a6810e5fc004db33ea3d3127649ead53dab3530374bf8349c89084a8844ce254004db, 0xa5142a871b85fc004b29b2a526da532fe99d4997955eac92b1320dca61340824dc335212691bb2cd39a9c06a208002454ecace732c9526aed498000461241a2b65920026dcd994d2c9232532ff2a4bc8a6566a4d5d97f, 0x4f63764e825516af0258365382080029456c5fc991264fb2746e0f44fcaf01917a00136e6ca4612a5e929a8f4c420899a984a41b92daa42fe99c9324210699853292522128410005292c93a28606c3713aa7c2645e558267, 0x4a42549a9334ae1b92a2421bc9d133836294a655e082000a504a93526620a6f9345604c95916b106215332540012c92317910299499800104a3d4b4e312a0026ccdb51e989298951044d53b24f5689f2722b62f49514c133, 0x92a2d5d825000955310824a8525330344d09153480048c2493400059cb401926600091a5aa620013665a2550013652aa540004d0a54a84840026b9032940026bcb21e04d0004db9b294c4a8009b336d3128f10537cb5934, 0x5169914784b5772c545293550a68192982929cd5e97e4c8001512bc10e3c92fa98000918532930013682328f001368102870013694a4b04f60026d29495a940004df12aa91214dd1053792a06e4d2a6d390481baa2928025, 0x9b295e7119f564abc004db9b2945570004c8a2d4c000562ab939a8b000a509927300137012a640013766f4df1042555224204a99125a722929981a14b49e4cc1280004b2a9284df12aa91214dd1053786ea859572b93da87, 0x4ac67d5813259ca21308481062154e24806c125590830013654eab1564aeccfa57564000be97b532b1d67000104ab812aaf484a915eaa60904dd52abd00136e534d91049443725c952a992b04b33ea95530009b6a395e800, 0x46a2024049558298004db9b22092897b046a65638230013666d88252e20d5999f4a2abd52a8e5105ec53023532b1d2380048d2ca6ba4749e298784a814c0026b84854aab08184949ea94004db9b2a504125152e4cd5786e, 0x4ae9352cca91c29d53ea4e0640d881a9c59eab6720465a8b20ff0a6000a52534d99b735c41297106acccfab426491e548a64a693470a7d55840d4608300135e590f02f29f5560009b336e532479522094b88356667d288a6, 0x2f2298004d952935e534db1049454bab333ead0990a648e08c81ca951ca94118009b73644125114c1b92929756667d5a0832fe9d927a7c9c808c7017a0460015daad48e0014a4db9b329a6bcda104a5d5999f5684c841a53, 0x10a1b94ca612f4b1cbda8500093d22a5e4ce001230814bc001320484ae000412ae0464d0be8a6510abc2406e2f467d582675389cd2b0364ea1200029493837251285946978934a44bb29442932562958004d94ac5e8004b2, 0x938a9958aa60009914349f4e64dd3c2780000c81b27f4fe0004aa42938a912c49f000ad24e49e00129a54c9c000a614725754aad00008255c08d5786e9505e824ace510a9400258530af52ba8551c000412ae04699d22aaf, 0xa51234d99b6aed29cdf552b549927556a38526a439444d8cf8ab4a4a893814b1249456683394600126a4310d288004a69af3666dca9942ae55f903532a1129ad29be386508009af2c8781794ed284002af56328000242, 0x4e44dc6f24d9460026ccdb57328d4ca534b4a565629d56a0026dcd94b694e6fa5a068a553aab5544384cfa4d4b40026dcd94a737d2ca5a26e968004db9b53655ca8c58eb115da539bf28c2325b4b80855e0344b29689bca3, 0x5aa2acbc8009b736529a4e29b37c70a5c4b739019a4a54629e5126e544001234b252935e534db9b294d2714d4b12a66f8dc1c2a1881a4349a5e440a654b896e51aa21089841097c5849ad618aa2f80026dcd94a737c9aaa2, 0x56ea28818362fe915420f11c1391432811b8a10004d79b336d5cabf206a65422535a537c70a840013901a083496a88002941b85f0004db9b3299234b252935d2c17910299654a539be9386e0e150c90c81ab92f93915124a, 0x268529462b91be52d390df0004d01288257b2712124d4864dc4229d4c2a112180004a255522422fe915431265449c93f0820900c94cabc570a114b8009b73666d4d7529384102c74a2085292973869b136a6508c2ad68ad5, 0x9c8a8c0003206cb2d3f80050c9fc9a2784eaa75534a0939284a52b52f297921a78000094be29729a38543134486a2e4e14a1be9092693753b2b147a84150b51218009b336e6d251510984ff04715092024ad558811854000, 0x2fc3cd3d17d00091a6d4d99b6a74a6a4e06c0c965acf124a713a2a410408d289035105f67082058e084bda52498380490009ae7f969ad620612522903000a741b2745389e555106548001464ac51e9b56a2d51567f924ac8, 0x2fa5fc932754f20c84184850a9fa722d10009913c17d2fe499534a04ea9f533832266a013f4e457e0004a94d498a98004d99b694d694df1c29300026426927d530e19409d52749c0640d93f94a59e9a151ac4124a1d62ac6, 0x4c2abd6706e2f4214002644f05f47a2765000c93aca14ac3d00026457e9e0be97f5a23853f29d210aed452901e83cd49ac752e915512c91e80026ca5b5440026da90520001322782fe4981927f4fc9a1512454fc00132278, 0x4f89f53025f10e9f0002642fe9d8002984969c81a26694276c192cf4ac001322734860013217c2fa001320f44e69c4192782fe4993b8821062142428555ca9650caf9c81b9409084865e8004d94b84200008255c08c42a5e, 0x4c83d139a710649e0bd49f1c2a049328252a4dd5813393890a51aae4bcb29401034a4a70a628000136e6ca524a4001320f44e69c41917a93ea549bab0267271214a355c5296b2ca08ea000013414c9d8bd1262fa9f13f000, 0x55ea000006e50328c930f2510a0823ad614e9bd3709655e000372971569bd3624914e0d16a28108e3c9444a352e00081ad659441c19a8252e001320f44e69c41917a93ea549bab0267271214a32949789a284958af148000, 0x954941404ae2faa6d32c9c93e529210df520a555724d24c419412d5538b0ca60f24a4af157a874883c80026426ea40002642f43d139c9f26eac24e242294a552f1334e20ca50a781c24d251aae500a408424452eb5561a9c, 0x4bca4c8329e52aaa547a6893e9fcbd2b895ca1c79000544420370954b0a552714d942968830004aca613f2651e40c81b29f59f39079000531286552504ac9967228095c3c93b4af532b1d5e0121e40026bcb202404800298, 0xab942021210a60002802faa053b4af532b1d5e0124fc000412ae4ae0c8a625a534a40be89593ea643726010e42147887000b1d5c2c429812443ac14d870c438004c83d138a734b400019036542530002989392a9280f2, 0x95d28257000ad25525700090c438f20003c8410830462152baa510eaba4e4aa9420d1282802fb2b93f49f2949094824d552a1c842bf52eb554e2c355e21c0026420c9612f1334949127217c500afc002c7570af14c2a9, 0x588b1e4e14a4fa9d41903659e9fd342654ce5fc9aa6f4dcb2866aab10ca904117b4c2b440026f4dc2a9650009b336d4e2b72fc70d55ac109241528a4b26a4d4002645621215ea8554aac4004da9b336d4c8204a6938a6ac9, 0x4ce3c93a8329569ee58a9a91a0024648d91c902460004aead24f97a2fa99c7927d266979564ae4eab25638360642565424e4ecb4537a6e298a684328f5564d5654a0000991398f42f893958caa4a12ad3dcb151eab257287, 0x93e5e8bea671e49384a8670c91ea402398f80026d0640c80015a4a093e5e8bea671e49f52f26018c3124047a4731ec0047a8f71f11fc7a00095d5a17a2fa99c7927d4bcab257275592b1d3b26c4be3ce470004aead0bd17d, 0x2d694945c9c1be4dd4aa4d4bc37922a4b4e40d019a661bc0013217c1c29e2348008a910d0e4550011522ac564551500049e56927cbd17d4ce3c93a83206cb3d3f8955592a13e9f3326745c8c6800119e3446947119c002b4, 0x66a5d6aa9c586abc4b00012b1a53ace29549412188752a97924c9c4ce52a508a6266a41268965382a96a2d69442ad25096000a3d5c2879c2b15634ae1e6a014114b3b6ab94429c207288000822d65ac002641bc5ac00095, 0x9752f25e801002002034054192900028c572a1e512c0580001570211e6985442c315328c00469500a06570324e093921a90298a04002b950ea8d6227000025634a7548621e712954bc2592427093899ca54a114c4cd4824d, 0x42665cea91e7c8fca1c21a9368a22d98f39d295a74a600135c8c4a5000768cd9236a10e0004d724648c004d723c4780043600883909c8086e0021b43787086e1b000970f6c020009712ea5e00100601261cbe98200c004b8, 0x518ae6542b5564206579122300801000048d36e6ccda572a304098831f2b566acc2969441a03349097049a619c208136ac758870d362c3156080001ce396d2a56800565389590009ae44a548007d5291ebbe500200c02437, 0x7de72c409182362040044822480e3511b0003349322c8ce44a3646d40247060a317c88a88c8be640460001349385295c9933a224da591200135c8d8930003349347a41b2023f8c64268fc903d64544645f321102001234d7, 0x3aa479a72b2001291f0bd87c04608da234a200200c0043446c004038088688c00080b019f54a412b1a53ace252a9792188714d2713394a9549414824d2d6ab84b282492381294a358eb012526b59b285ebbe53112a41045b, 0x96829cf425d9ba7a0004b51c63ddb64dd001360718e3000a526c0ce96a001324b39680014a1549660023d4ad41d2c00047d8fcfdd1fcad000990b2965001294e718f948fddf92b290083a1e43b2368690ca23936d2c00197, 0x9367b4c3ce0741380000cd24c32c92a41649380003ea80288dae00041d38a4e09552090c7c0395b6c341e1866b8618004da0780f0004da0720e4004d71f03e00002330260a02cde0003dc71cdd6dc78e6e80048c26c4d800, 0x94892651a6b5842a961ad558eb01250cd58a4cdebbe531e73a52b631ee33da58c637a84cb2c3c41d2c25a1a75651fc9023f3d0f344dcdd4ee9766f0b730ce66702159291d1119860012524ac96483250003ea94927200b5c, 0x454498632134630f20da0e9608851f3639268e63f92047ec85cc80091f24120363000f91eb2133d00004ac694eb38a5525052a29a4e24310e99ca525e520934b5aae12ca089328180b285f52cd94c205289c780c38129050, 0x7eefc91437c2368690dc9b877258cb9d523d0e04080042683a4049600080e1e20e96869e4022b8cef34dab7c8688e504c5c6f800110c952ce6fdbe37c000990b3967000d8e49a3992a0013216079a0014a1602c0000f4119, 0x81ae64004d086cdf0004d899e618000958d29d67149c48621d3394a52a2992f29049a5ad57096504924702529469ad610aa5872a9282c758092866ac559b285ebbe5948faa02ca6102944c345b81c80cf422a17d11205399, 0x80e604863489c6001f2ca67ae619be20e900478cba2a450fadf91c641901cc090c691380004d7218430004d042b2524cc389ba0024dc98871340004588b663ce74a556533c000018f461a5cb7c976e665ec6794c0011620e, 0x804001f2ce07ae84e062317ac619be4a632e7548f4cf9bb38df5a25804fc50aa2e9291aa1c22b9351b91b402000f5df29866f883a5348032e7548f4cf9bb381f24e37d6896012158e686a0623746d1ae3722b9c0000e320c, 0x31e73a528209cd39df018138a431a3ce6000334933eb454fb0870b163139c0020c7c071cc090c68f398000cd24c8a88c8be643394003d77cb381099866f8838669267ad03118c028fe4811fa308d71b8ffc0741843858b18, 0x41a65cea91e99e8a9f5ce37c071cc090c690204000958d29d54ace248621d33a9049b2852f2492d6ab84b2cd5052a9280a6938528932811c094a51a6b5842a94e0817cab1d6024a9c031a013d74272e09023f9cafb22c45b, 0x22044002b493c2052117a4ce5f53aa4310e204003d77ca25634a7548621d482959c499d268a64bd272554a12949252816b55c25966a8224c38140a52946b1d35ac25802a92529c1032e0c34a66f883a700c642700a7347f, 0x2e0000b70e45e7388004d7964390720009645b8b7000569278408324b45f5212671e4ab25427d06cb3d3fbef7c063ce71cb31079dc64e000134a2a4d60012e0c337c9a3344004d68f533c004da0ab008004d702604c004da, 0x64968bea424ce3c92729a51e0d967a7f4d0ab132ce453e530cfaab95cb2563a769509f49a9f14c0b29eb9866f82de014b49700452908255ca80c09df0a3389ce9700ea63d95b3f27872cf3bad278001230750ea00259170, 0x9b03d87b0004af2795a4b848499c79081064968beaac95cb2563a769509f41b2cf4fe9a132a4e534a3c9ace453e530cfaab7aef94f41f145515e701813be4f1ce8e22e0f0e718009af2c8710e200095d5a49e454fae2b881, 0x41d299212671e45f5564ae592b1d3b4a84fa0d967a7f4d09952728f26b3914f94c33eaacc09c59cd03118ce73ff1b91847f32e754fb38a9d00023546b47139c002575682041925a2faab2572c93e28a9e1b9d8ae5c273000, 0x5589967229f29867d55cae592b1e5427d26a04d2fa6018cb28c337c16f00a68cd694d2e0410a855c3d8714e880efbd063eb0b86c1e18fb138b756d90f1c40026b90f21e0012bab493c388408324b4a687b3d77ca84cc337c, 0x38a77c9e40c46339cffc6e4611fccb9d53ece28710007aef95099866f883a534077de831f5a2a8188c5024e78dc8ae3fbf447e89df89b000095e4f2b47aef9509ce31020c92d17d48499c7924e0ce0d967a7f4d09d94d28f, 0x8370310521f47d23e49a1c1c400118ce79a80015a49e064968bea424ce3c9564a84fa0d967a7f302714efb893600026a4672780015a49e7aef95099866f883a53081064968bea424ce3c9564a84fa0d967a7f9c6388d8181, 0x9b00dc1b8005692781925a2fa909338f25592a13e83659e9fcc09c53bee28d8000569279ebbe530cdf1074cf9a335a5c081064968bea424ce3c9564a84fa0d967a7f426389f64588b734cc79ce3de4f26a9b09c0831f5cd4, 0x3de87de136400061a68b7c9ac05c0d0e95ee87c004da034068004da02e05c004b234a694004da9b00580b00048c2204400093c7bcf8c583c40024f4b806e25c7a9e25beb5c9c10f6c83d4004d71ea3d40024612e25c004da, 0x102f9653242064968bea671e49f5eb9866f88387148032e9fc1b2cf3aaab2541f6360fbe03cb841a9a1304ae592b1d3b26549ca69479359c8a7ca619f556b285bc02968045292a07142209c2df02d3999c4582dc390d298f, 0x33eaae572c958e9d93e9357cb299eb9866f88387148032e754fb1b07de78a5c20d4c0b285bc0202697db206f2d8ce1e18770ee0012bab4970390b74d19ad2b87481a43eb6c3b8770012c8b616c0009183786f00095d5a49e, 0x56901deb881064968bea4e30cdf2014b49a335a5c28f5592b96483659e9fd341386705b87221f5eef0c7d938000ad00b16c5bee289c13800095e4f2b41020c92d17d48499c792ac9509394d28f06cb3d3fa684cb3914f94c, 0x2fa3c9564a895cb2563a764fa0d967a7f4d09952729a51e4d67229f29867d558114a404d6508255ca81303d77cb2e0c34a66f883a5a40216e38a4020d32e754fb1b080efbc7a8777c8831f585c3224e04406f7141bc00257, 0x2fa909338f25592a1f79ef06cb3d3f9ce4fa63e523d7960388ea8f51c40015a49e32e7d9c80f50012795a3ea1020c92d17d48499c792ac950fbcf7ca47aef961bc969c03880040580c6903b8004af2795a2424ce2041925a, 0x3de7c62d96c00095e4f2b40defa9212671e42041925a2faab2572c958e9da5427d06cb3d3fa684ca9394d28f26b3914f94c33eaadf7a5131e738f78e286c4e0e5988718388004363cf0ee1e1ea2700024f2b47d42041925a, 0x720cddd90b97d8001320f42f893958a751c9389a30297200012308b1160015a03206cb3d3f9cb310e31b2000569291338f24fb0f21d91b426459f921a432d624d99b3c40026b91622c0026bcb21d03a0004d81302600049e, 0x99e2d59cb151d63b23d4d500135e590eb1d60019bb121c933c004b29ae981368f01e00015a4367d5290408324b45f5338f249ca3c1b2cf4fe9a1562654fa9813b3d77cae747b0986ac3a0f11cb310d90459ce8b635194139, 0x4ec9f49a86f7d4f95ebca43d05b20288255c38828cde1501dc09a5f386045292ca4c10d89c3ec2e01d4c7bc38b63d84c4d53c4350e59886504e5c83377642e4f10004c83d0be2750640d967a7f4d093958caa4a12b9438f0, 0x6acb5d6f8e81ca3e49cb37116eb4e4b957665d4378009645d4ba8004aead0408324b52b8b80757863d84c2d766e395f60004af2795a081064968bea424ce3c9564a849ca694783659e9fd342659c8a7ca619f5572b964ac7, 0x4a12b8b89708a83880025793cad1212671020c81b2cf4fe9a12d17d1e4ab132ce495cb2563ca84fa939302767aef94a629a53e67d478825564d5570a85941be523ea80a1dcf40e29bc144b61e29612d2010b77d8e747b098, 0x99168a731e85f13a83206cb3d3fa6849cac65525095ca1c7840216eb8e700004c849e5aa732f8e546992b6acfb0002942564ac002941a634c002942b8e54002949b049c938009b0a50a81e2000991398f42f893958caa, 0x32eb75fa3fd7f819109be04293a600a249d40024a2148e91e906ce90009183d87b00099168a731e85f13a83206cb3d3fa6849cac65525095ca1c7847a95a58c320c45cf3a0002942c658c004367b938e730004c938259ce3, 0x50e3c1689273c52d5ab0bd7d93aa1b3dc1a138270000528340680004c8789398f47d85f13a83206cb3d3fa6849cac65525095ca1c782d124f2d5ab0bd9493a255a7b962bd01b816938ab147ac42949f47c0e421ef01aa87b, 0x6cb3d3fa6849cac65525095ca1c782d124f2d5ab0bd9cd292744ab4f72c57a037938ab147ac42949f67035231060df0be06aa4608d8fd3f666dcf4e000135c7e8fd000991398f42f89d41903659e9fd3424e5632a9284ae, 0x5e80de570163c4a3d43b522dc1cde02db073398002460e61cc002644e63d25a9275e8788be24e563271564aa4a12b943cab4f72c547ac429499d3a83206cb3d3fa684cb016701510a2aba700004c8789398f47d85f13a832, 0x2a2145574e000099093a731e92d4f12d12f893958caa4a12ad3dcb151e9d41903659e9fd344ae50e3c24e3ec0343a4b8b565e82f40b0379c12e0c337c9c73987c0e47805c4002644e63d0be24e5632a9284ab4f72c65a927, 0x95ca1e55a7b962a3d6214a4faf71f0ce6310d4a750004c89cc7a17c49cac6552509569ee5883795c05947a879383e0723c09cc001322731e85f1272b1938ab25525095ca1e55a7b962a3d6214a4ce9d41903659e9fd34265, 0x1e85f1272b1938ab25525095ca1e55a7b962a3d6214a4fa9d41903659e9fe1b0010060108c4eb3f6768cd9973aa7d9c94ec000ff5072139013ac002643c45c66b4d180b381398f42f893958c542e03a093cb5938ab255250, 0x9a329202c549c13aa764ed7b0f808c11b4473a8002643c45c66b4d180b381398f42f893958caa4a12ad3dcb106e49e2a0e896a5c1ab4a4938ab25728751eb10a527d31079dcc1ef7cd16906bf042900e022299da00132273, 0x95494255a7b962a3d564ae50eb1163c9c2949f53a83206cb3d3fa684ca99cbf9352e335a2a4d11d05c1ab4ea5e80ada39394a33b0e59883cee301fc5a8b2178f881c12aaad2909226c5c4004a47b93b2760004c8788b8cd6, 0x9d53b62a3ea7c4835fa214929005124ec000991398f42f893958c9c5592a9284ae50f2ad3dcb151eb10a527d4ea0c81b2cf4fe63ce71ef7193b4004a47def99f720d7e085201c044533a80026424e9cc7a4b53c45f1272b1, 0x95ca1e55a7b962a3d6214a4fa9d41903659e9fe763e17c09448c11b7c47eced19b9dc65cea9f67253b0003fd7f884e770004c93b1398f42f893958c9c5592a9284ae50f2ad3dcb151eb10a527d4ea0c81b2cf4fe72cc41e7, 0x9e0b495c28f576a9d4984948aaec0003206cb2d4fa834d00d122cf000009545caa4a05fc9328695ca1e55a7b2f8ab93aaac4fa0c81b2c74bca0c78a45068a214f849962b1147cef000992522731e85f1272b1938ab255250, 0x4fe0c81b2cf4d008560847092b4d2294a48a001320f42f893958aac4ea0c81b2cf4fe9a1364aa4a12b9438f017e231daabb000ab812a8b5769c9338344cd284ed83259e76c000252feab945caa4a12709328695ca1e77a73, 0x4ce5fc9a95155c40d609a4386aed22a529c049e5aad113422439b46710390688987620ac9ead86e0b487d4545a60026b8fa1f4001322731e85f1272b195494255a7b9632b8748fb6e0b480024611222400246134268002b8, 0x2dcf019b89876a0013217124e9cc7a4b53c4b44be24e5632a9284ab4f72c547b547343904c33776a001322732e278a520f42f89d41903659e9fd3424e562ab132cec2732a9284ae50eb1e034059569ee58a8f589270a527d, 0x5826909c97124f2d5688ec220cb99cb5427a260b73aa67e7be778004c849d398f496a7896897c49cac6552509569ee58a8f938bd56c984130d51cd0f8308001321713c4b45398f42f893958caa4a12ad3dcb151f2b943bb5, 0x4d83c2568c68f4190b1be22e24e6031a47aeaedee4e024f2d4c21109ded5039cf0000990f13d77b89cc7a17c49cac5564aa4a12b943ac780d01655a7b962a3d6249c2949f53a83206cb3d3fa684ca99cbf9359d854557103, 0x24f2d568bdc7af0f55dad376a3e09c1ea6a8d7e78039306720f1ad7714261698004c878a523f74e63d0be24e562ab13a83206cb3d3fa689549425728758f2ad3dcb151eb124e14a4fa9953397f26b0167615155c40d609c3, 0x206b04d217166e2609cba977e4ecf7b2b8a8fb2780004c89cc7a17c49cac6552509569ee58a8f5592b943ac458f270a527d4ea0c81b2cf4fe9a132a672fe4d4f14059d8544edaae206b04bdaab20e70e031a49c04e652171, 0x2a2ab881ac13485c4b733713076cbdaab273290939389672c1959e33064f5c53b13913c4002644e63d0be24e5632a9284ab4f72c568aac95ca1d639e280d01547ac49385293ea750640d967a7f4d09953397f26b3b0a8aae, 0x4ea0c81b2cf4fe9a132a672fe4d67615155c40d609a42e2b44b733767e262784f17d4f0cf7cf1000991398f42f893958caa4a12ad3dcb15a2ab25728758e78a0340551eb124e14a4fa9d41903659e9fd342654ce5fc9acec, 0x58f2716214a3c50153a83206cb3d3fa684cb3b0a89db4fa99cbf93555c40d6097b5573809c97124f2d678b9067f3c07c1385e700a780004c8b4d398f42f893958aac9549425728758e78a034059569ee58a8f589270a527d, 0x3493809c97124f2d6784367a700a7896f1cabcd798004c8b45398f42f893958aac954942572879569ee58a8f5889d41903659e9fd3449c66ecfc4c1ce3deeaa788004c8b4d398f42f893958caa4a12ad3dcb151eab257287, 0x2725c493cb55a23c22a3d37d4f885e9973aa7d9a438a21e2619bad72dc0a5a34f000099169a731e85f1272b15592a9284ae50eb1cf140680b2ad3dcb151eb124e14a4fa9d41903659e9fd342654ce5fc9acec2a2ab881ac1, 0x2a2ab881ac13484e4b892796a65ceab481d6ecce63b672c5e1cb0009645e0bc0004c89cc7a17c49cac5564aa4a12b943ac73c501a02cab4f72c547ac49385293ea750640d967a7f4d09953397f26b3b0a8aae206b04d24e0, 0x962a3d6249c2949f532a672fe4d4f14059d85455710358270d364a41e046c5ccf072cfde56a1376c001322731e85f1272b15592a9284ae50eb1cf140680b2ad3dcb151eb124e14a4fa9d41903659e9fd342654ce5fc9acec, 0x766d509e96e0e64a595cf0000a5094929000990f14a45a29cc7a17c4ea0c81b2cf4fe9a1272b1954942572871e0eda1e0b79e12c1cb494802855cb0004c89cc7a17c49cac5562750640d967a7f4d12a9284ae50eb1e55a7b, 0x8f4f89fbcad2c6190631842213bdaf889308001321e27aef71398f42f893958aac9549425728758f01a02cab4f72c547ac49385293ea750640d967a7f4d09953397f26b3b0a8aae206b04d21392e249e5a9973aad207590f, 0x564f56c3705a43ea2a184000990f13967aef71398f42f893958caa4a12ad3dcb151eab257287588b1e4e14a4fa9d41903659e9fd342654ce5fc9ac059d8544edaae206b04bdaab20e70d364e02732925a8f07ad0f05fcf0, 0x49cac6552509569ee58a8f5592b943ac7938b10a51e280a9d41903659e9fd342659d8544eda7d4ce5fc9aaae206b04bdaab387018d22454a53809cca42e249e5aad172cf71ebc3d3087a95dbb51121cda33881c83444c3b1, 0x558996761399549425728758f01a02cab4f72c547ac49385293ea672fe4d4a8aae206b04d21c35e6aedf2c375a2fa84dbc313022ced97b55738093cb58052c1074e25af1fe403b121e7e4e434875c5d4c20004c89cc7a17c, 0x4fa9d41903659e9fd342654ce5fc9a9e280b3b0a8aae206b04e1c063484e65217124f2d579abb7cafa83a88b68e6121e43b23684c8b3f2434865ac49b336610002643c5290c22d34e65c47a17c4ea0c81b2cf4fe9a1272b1, 0x49cac5562750640d967a7f4d12a9284ae50eb1e55a7b962a3d6249c2949f532a672fe4d4f14059d85455710358270d362d11e0b4cc20b71730f0c20004c8b4d398f42f893958aac9549425728758f2ad3dcb151eb124e14a, 0x640d967a7f4d12a9284ae50eb1e55a7b962a3d6249c2949f532a672fe4d4f14059d85455710358270d361db2f6aae031a49c04e65217124f2d5688f086c4e0e5988720e21d8bb21302e59babb116fa8e40004c89cc7a17c, 0x962a3d564ae50eb1163c9c2949f53a83206cb3d3fa684ca99cbf9353c5016761513b6ab881ac12f6aac839c380c6909cca496a46ddb4967e68690ac9a3b4d95dc0ee5a60026bcb21dc3b8002643089cc7a17c49cac556275, 0x4e63d0be24e562ab25525095ca1d63cab4f72c547ac49385293ea750640d967a7f4d09953397f26a78a02cec2a2ab881ac1387018d24e027329093cb539100969bdb397389d91c8000990e42731e85f1272b195494255a7b, 0x51eab257287588b1e4e14a4fa9d41903659e9fd342654ce5fc9ac0680b292761392a338157103582690e1984390f71eb9cb31079d5db54710ed4720987620ac9ece816643d9caec2ead21ab82e05c001230b316600132184]
private def sub_c_0_1 : List Nat := [0x1e8fb1691866f849e5aad12f893958caa4a12ad3dcb151e9d41903659e9fd344ae50e3c24e370078271958b77340dc4bad8390001320f42f89395896e1c8d50c20004c85c493a731e92d4f12d12f893958caa4a12ad3dcb1, 0x3c49cc7a02e9a3359f61866f92e0b892796ab44be2750640d967a7f4d093958caa4a12b9438f07ae2f4c21c80e64a5959c8000991399e21e92d49382e970610c337c2e25f1272b1938d507c0d0390720002649a3358f1273, 0x4d0a1c780bd138f0d690004c89cc7a17c4ea0c81b2cf4fe9a1272b1954942572871e00b8c337c5a27205bcb33c53466b3ec2e249e5acab4f72c547c9c6562f43b09c73adc01b897576aec001866f92e01c8f85aeaec00264, 0x50e78a5a9272e20ba5c1869a2df26b3ec3910095dce202c0dd694e35a60f1e182e0013682d2d3000991398f42f893958caa4a12ad3dcb196a0ba5c1866f8722011275773881bcae02d3466b1713c4b4547a750640d967a7f, 0x6cb3d3fa684ca99cbf935948fa83b98f58316c819fe55caac412a4324f59f22132e20026c16d2da001322731e85f1272b195494255a7b962a3e5728702c0ddb6bc372a49c002644e63d0be24e5632a9284ab4f72c547cae, 0x9569ee58a8f4ea0c81b2cf4fe9a2572871e0f0c938e32dae749597130c721be4b316ecace40004c83d0be24e5632e0c34e26f9008e40004c8f95eba731e85f1272b195494255a7b962a3d564ae50eb1163c9c2949f53a832, 0x50ea3d6214a4ea0c81b2cf4fe9a106ce96447b8c709f73c27c0024613e27c004da03c078002644e63d0be24e5632a9284ab4f72c41e0fb7af2b80b0e32dabd0959719c6619be2bb000991eb82e5a29cc7a17c49cac655250, 0x4e63d0be24e5632a9284ab4f72c41e12b9c70d87d82e938ab25728751eb10a517f4ea0c81b2cf4fe9a0783732a6dd9811751d60782a2fb13ecfe1e43b17244d2f89f000991398f42f893958caa4a12ad3dcb11f7271564ae, 0x13e001322731e85f1272b1938ab25525095ca1e55a7b962a3d6214a4ea0c81b2cf4fe9a0f78fa67ec74722d20009921b1a51e85f1272b15592a9284ae50eb1d3a83206cb3d3fa681e02d5a120d8790ec5c9aa4d86a800264, 0x548638c93d67c884c4f8004f4aad3caaa20a638002644e63d0be24e563271564aa4a12b943cab4f72c547ac42949f4c783c25738e1b0fb05c9d41903659e9fd3409f9c46942a3765fa58c7e9aa5a483674b423dc6383db9e, 0x59e9fd3424e5632a9284ae50e3c259c0216ec9d6d8e53dc0026c0700e0001321c85769cc7a17c49cac6552509569ee5883c1f6f95ebc9c5592b943a8f5885293ea676ac4ae71b7c30d016524ec7d53a0c7c5b13e14557082, 0x390aed398f42f893958caa4a12ad3dcb10783edf2bd75a3271564ae50ea3d6214a4ce9d41903659e9fd340f013e1c16c1ee6f90d8c34cf9d8fa84509a16a0a0f7ba9672c54d50ec8f427c0026405cb45398f42f89d419036, 0x95494255a7b9632b8718f66d89e8002647caf5d398f42f893958caa4a12ad3dcb151eab257287588b1e4e14a4fa9d41903659e9fd342654ce5fc9ac0680b291f510d3de9e62d88255c40d6097b5567c5eb3e44266a800264, 0x6e0b93a83206cb3d3fa6895ca1c784b38042dd6f9c8000991eb82e5a29cc7a17c49cac6552509569ee58a750640d967a7f4d12b9438f09387207d83c13e6aa5c1866f92ce010b75b63e07227a13e001322731e85f1272b1, 0x95ca1c7808a0e73b4450004c8f5c172d14e63d0be24e563271564aa4a12b943cab4f72c547ac42949f56389f1ec260e437c30d01a02cec3c2aa960982348ca0958d36ac27c002644e63d0be24e5632a9284ab4f72c568898, 0x4f72c547aac95ca1d622c79385293ea750640d967a7f4d09953397f26a0dc7b0983907861b2aa582208c117b348ab955b2848a4e1294d51a916c453372dd38a76829114001322731e85f13a83206cb3d3fa6849cac655250, 0x2f727560afb000991398f42f893958caa4a12ad3dcb151f2ba4e0e32da5c5ab39d1f45c4002644e63d0be24e563271564aa4a12b943cab4f72c547ac42949f4f798f786e74b6af3000990172d14e63d0be24e5632a9284ab, 0x4ca99cbf9351e0f5df289f9ad15268c0680b3b0452f38b7168b8bc31f46a8f8aab5f6649ab0709ab0da598b764ec487288a000991398f42f893958c9c5592a9284ae50f2ad3dcb151eb10a517f58e9d41b0924e8a90930f3, 0x9bc0a13caf3624bf4459c9798d847eb90000c4845875694bf40040680a435798005a23884507613e0015a0760eb1503b0004c80b968a731e85f1272b195494255a7b962a3d564ae50eb1163c9c2949f53a83206cb3d3fa68, 0x5a229c9abe59486a9f51713d026c7d03e6ac7b83817100095d5a49e7aef950747a1020c81b2cf4fe9a12d17d48498037ad116e99c7924e8047225a4ab4f72c45382e5592b964a7673a1c0b6adf64ef0c7296f43efaa760e8, 0x4d0968bea424c01bd68bd716e99c7924e8047225a4ab4f72c4174ae7205c668cd61f60f04e2db5763947cb6c2e20012bab493ce41eb86f390909338f21020c92d17d5592b964ac74ed2a13e83659e9fd342659569ee58a60, 0x9569ee58a8f5885293ea750640d967a7f396620f3b8c72c002521e823684d0a3f24348a24db90000f95eb86f13e5c5be1869487a2764058790ed09a1b7e48690cc9b6b916e0722a4070295d8004aead24f0810640d967a7f, 0x4c8504a08009b336d83306001291fbbf241a8a2401630c8311db214929004353b5194ba5f60009b41a835000937264368cc76aba5db0004c85a1da8005285a0b40004c858cb18004c89cc7a17c49cac64e2ac95494257287, 0x50ee2798000d4ed4652e92c71e906b226883ae79000933269144f00012c8d69ad00095d5a49e064968bea671e49381b2cf4fe9a1304ae928fc20086a76a32906b065d2c880b037050506700eb7573bc000fd1fd1ea70000, 0x4d0981cb08b1143a0d926c7d831833cef428730d6cf09e526d144f39e8b85761630351ea2720d3640015a49e4ae1bc4f88106496a55a7b9620d967a7f4d05f5212605a229d338f21301c1cecf400095c1925a95c0d967816, 0x50499d4b5f1c81bc002644e63d0be24e5632a9284ae02c5b57a4ef00095e4f2b40de27cb8c364842041925a2fa99c7927d5766213f83659e72dbe1867d4ab2541e79db16df2bd79487a2764ab4f72c4172d195cb2563a4e, 0x9b013cb88004af2795a08106496a55a7b95c5f41b2cf4fe9a1ebbe54849d933a601e4ab164a7d9509956386f5a32c45393513e5c5be43630d291f54ec3d0aece59883cf3b62db9036426cd50fa07cd5a778709bcb613c837, 0x3349d41903659e9fcec0955592a0fd4a04bc9812706f2e26ca06cf29e6fc91b23793126ced19b3f6e4e798004628c23f4814733cc002bb40b1b6790009b08015d8004c86c8d90009b0a526d0b02a05502a8b75be6c8004da, 0x1360584f4000990f14f3000ad24f97a2fa99c7924e12ab4c2f4548b48722a80093cad24649f2f45f5338f24fb248cd2750640d967a7f3b0255564a83f493a33c188c11a2364559e6b4e0c00056927a4f97a2fa99c7927d, 0x7261fc00246148290002460fe1fc002461202400026472b3d80026427b3d4002b491924a4fc8e8f7280bd17d4ce3c93ea5e4c09384ac188aa1be79abb2e33d2069b285e161098b95be54d708648f52011cc18000990a9953, 0x4fa6693a83206cb3d3f9d85592a0fd25e8f458d73cf59ed35a2a4d1438fc03f8a41d93dc740fa6740e0143aa6740015a49f2f45f5338f249c2563dadd0ce1924047a4733dc003396766b4520001201fc3f8005692783f8a4, 0x6748e65747c91d1ed760161d73dc8a4547a63a4d2b371121cc4d38e9f00015a17a2fa99c792750640d967a7d4bc9fc8b11464a768cdb512280026b9142280012bab493c2564f97a2fa99c7924e8f923a3daec2e21be57016, 0x93e5e8bea671e493a3e48e8f6bb0b886f95c0593e99a4ea0c81b2cf4fe761564a83f49783fcf8672cf05203805115074cf69eeb9c7e9417560e00025756927a4f97a2fa99c792754fe255564a83f40c81b2cf3b09f4cd07f, 0x4bc939564ae12abb0b88160dece91c8389a281a6b33c9ec3ae7bb191d32d594038000ad04ac9f2f45f5338f249d1f24747b5d85c437838148ce62a45a4380e0004a480300114b3900125200a241480012bab493cce91c895, 0x640d967a7f12aab25427d3b466cfdb936740015a49e9252323d23990127cbd17d4ce3c93e99a4ea0c81b2cf4fe7604aaac9507ea5c4b940d2ee5f4d483684df09cb31079dc731900095d5a47c93f23a3d97a2fa99c7927d, 0x4a43b8bc01f35c1b97d34255c1390e151606138004d99b6c0d818009b407c0f8009ae4748e8005691f24fc8e8f6254bd17d4ce3c93ea5e4c12801c4f40df3d9739638f48e63a4f764a45c8b80056927a4f97a2fa99c79275, 0x2fa99c7927d4bcab1a234235a45c0025793cad04ac9f2f45f5338f24fa979304a091924a0c0389e81be3e48e8f66693a83206cb3d3f9d85592a0fd13395c9da7b2e72c71e91cc7f6330145207f674fd23a1171d64746cb44, 0x4ce3c9564a83f49d41903659e9fcec27d334979304a00713d037cd69a31510e45a672ce83fc8e8f72ba271172283b08a00093cad24f97a2fa99c792754fe255564a83f40c81b2cf3b09f4cd07f91d1ee7b9142280015a17a, 0x16c0026b911222000c449c3ce72e753f441af88c79ce3dee30d7000970f70a88004aead24fa672f45f4792750640d967a7d267391564ae592b1d2727612a49879a5656f2742590756caad6711700095e4f2b412b27cbd17d, 0x58879ca527f0640d967a681e0994e5ca480af5e7b0a45a62f50a1ae304145aa1847344444c2d85c03a47d93966eeb45b2ce7c4c64e618d692b380047a95a1918cb19000bb1870c40f71e98c80021e83459b2559c001230b6, 0x9185d8bb0003d0bea754fe0c81b2cf4d093958aac954942572c91e0a3e3d3f795a318322d9221024ee22c742f1cba1738d45cc004b22e65cc004d83b8770001511e85f5272b1046620412ae938ab147a75954942572c9, 0x3dee30b98001e85f5272b15589d65525095cb2563c0680a691674542a208cc408255d27147ac43ce9fc1903659e9a0784a44286b8c10516a8611cd1111305cc87a0d2e81ed7ab5718c19240173000c5c5b0bb66ec5474174, 0x3ce2081199f4ec6209aaab5942a009a5f2e63d9cd1829d46b90a0a48a8738c79ef71804c000f42fa93958aac4eb2a9284ae592b1e0340534854411988938a3d621e70640d967a7f397291ebace8a85ce00c00453168e718f, 0x7e8b380025b4fe970004d94b896d66acc06696c000f42fa9393aab1065272552ac4cea692814a51f2b9622c92e8002029517ae21c7a17d49c9d55883206c9fca649c954ab14d2cf39694147a6895c99564ce458eb114f94a, 0x8a88a5f949a740ed4c6b5a072c34d4a104e312ca91e4706790002642f44d0842781e89ce4f937561271212954bc9c4194a1266a027224929452c70aae066a0a51ac7488a5d6195e3662fd95a710013a8104547c429106a14, 0x8d2a415ca8c29890926a5e944a895f90852eb0d4e2af066a0879ac280c3dc932772969244a2612a2970e5c050a062254ca47af150104ea8b3168c10cf38e8a88c8bf7962698e339428798f249b79e8a0e63a0728634f2000, 0x5284fc9f8002c6310ddb2e4e20013216a2d40024e1e6428a72523f379e24138945560318b29bd65c240003f741a78e403832c6ac0003f2934e806316537a510bc32f4e20014a1442880024e0134ce5289a17493ea5655250, 0x24c9dd248944ba96879ac258e972031517ae3dcf20a4428242753f4040835f1090000545eb8a44282f49a49c294ae54614b53825130ce135f3d9619cb93f014c10cf38ef2cf309044926a7496a4e2fe0f1bce7064fc48000, 0x8f4fdcb19bb18ccb8f200041a78d38963376db9388008ff200629bd6849c4003f327f268b51c26de790003f37ca8909f80093804d33a422e927d4824d2991a6552502685295ca8c52a97a512a2210afd4ba9c586abc19a82, 0x19e0cd410f35850187ba6b58e52d248944c338493050120f2c7189a3c9150104598b48a88ca713662fd9cb1c6da850f303d5b6061d89cc79eeb1149c0934060002642bc9c4004a49ec290d7a143ccdb41e30304026cf2271, 0x80c5444d2db0740e6048906362b612c1a3e83083d2084427b1d335931462e4787a00136084890000f5ca88134ce4d24e14a2e927d4814c59ca3254c695732a92824249aa552f4a24b872e02aa257e4214ba9c586abce3b60, 0x52ea7161aaf7aeb38e3b602969244a2619c20cd4112603029d2e8e319e3cd614061ee9ad639888a80822cc5a2329c4d98bf672db5942143da1e9c43a90e24255036f758514a249a0e2002591a62120001ebd717f1524e405, 0x493289511084b8afd4b9cb538b0d5794b0662514126124c3ce70ac7584b38e3b601ee33c0c0a74ba38c38cf635e7c1b681800054409a6795327e349349385295ccaa4a05d14828c29890926a954bd2892e1cb80aa895f908, 0x9569ee58a8f72ab4c93ae01301c1cd30c072060000132e8a3a4e2670304d24f94a484b516aa953fc97953a491042a9572884d69201081300004cba40580c545ebc9c95499d2813493f2a4a52428d2a414aab951853126a5e, 0x9569ee58a8f95d270172d17ae61a688186f9358958175a6ca1b68701f6e696d89a030001321511c89cc7a17c49cac4b74aa4a12ad3dcb195cf5cc34d16f93580bad3030bdc7d8180009904502e5a29cc7a17c49cac655250, 0x6cb3d3fa684ca99cbf9351ed01a02cec5e69e44118255ce68819e75830f4bd9a85561c6051383d48050181785109e360603282417c07a00136830060000a5150a7426441d55871000990a88e44e63d0be24e5625ba55250, 0x4ce5fc9a8f61c6545eb96e031016524ec5e61e93c882304ab9cd05120679d60c3d2f6aac389383d405deb22a320c316985c8b2060002642a2391398f42f89395896e95494255a7b962a3d564ae50eb1163c9c2949f53a832, 0x9902f03f12adb4af03f000990c34d16f93581cb955a6db56d8fb264001322d14e63d0be24e5632a9284ae0e05b59b92b000991398f42f893958caa4a12ad3dcb151eab257287588b1e4e14a4fa9d41903659e9fd34265, 0x6db1515703c0a2c0c0c0004c89cc7a17c49cac6552509569ee58a8f5592b943ac458f270a527d4ea0c81b2cf4fe9a132a672fe4d47b0e305d016522f34f220957051206b04bd9c35564e0f50397ac0fd861296eadccaf03f, 0x206b04bd9c35569b05fbd63d4e69df96e030001322731e85f1272b1938ab25525095ca1e55a7b962a3d6214a4fa99cbf8f61c69d41903659e9fd3426505c545eb81878079c7c09a7c30f59f92b2650157983f4f24b4c7882, 0x5569b05fbd63d4e69e016e07e001322731e85f1272b195494255a7b962a3d564ae50eb1163c9c2949f53a83206cb3d3fa684ca99cbf9351ec3c071ad12a2f5c0c0bd11935a2a4d11361d602ca49d8bcdcb27987a208c12ae, 0x556c309c0390f4001320184e63d0be24e5632a9284ab4f72c547aac95ca1d622c79385293ea750640d967a7f4d09953397f26a3d8780e35a2545eb8bd11935a2a4d12e026e02ca49d8bcdcb27987a208c12ae206b04bd9c3, 0x51f2ba4e39a1341e8c34d16f93580b81a1d2b6c3d0004c8545398f42f893958aac954942572879569ee58a8f5892707b16e73479df081858e5293ea750640d967a7f4d09953397f26b0157987a4f220957051206b04bd81b, 0x92d3906e4a452534a6606852d27933264001321511c89cc7a17c49cac4b7018938ab25525095ca1e55a7b962a3d6214a4fa5fc3d21f80b3b1799824f21e8002642a2391398f42f89395896e07e062552509569ee588f6, 0x51eb58f79f371e0d4000252fe4c86e9264a4a183717c4a92725525095ca1c25035296a6c82a890483c55e03206cb2d5b9d139c9a025a7c5ac64cc79ef3e6e3c1a8004cca0c1a835001271291334faa553e293524a442504a, 0xd4ed93404aa2e4e14a57224e5283206cb2d4f9d139c9a13984a55b2b147a845a82a06f00032663da684a00009545caa4a12706f97f06a379532794ea9f49303206c4ccc998f50cb2d41cab3a2738a5a7b536a7c82cb1, 0x6a0001a9db26809545c9c294ae5570de06890849ca54bc924250df20a0006f83206cb2c6f80055cb3419a4819a98670a8450eae06f8003a27382504a0000d4ed93404aa2e4e14a57224e528de56ab30c998f3a2739a68de, 0x31e64e4e085104ab94cca80927bcf9a885080895c03657c744e738f0440001a82394a24d5ec9c0945295c8de00009545c9c06aab8ed9344845284aab91bc0d082ab34b2a555aaad26c0c81b4ac51e94965ac75a89a0108a8, 0x44001234b71060026ccb60460001a885104ab8418de50a08811a88092ae41a4af064ae943ac4150a3d6a0220000d4118de50aa94c7993938214414e1508a1d5c2c75880d8e19ef3e6af8e89ce71e08c0003504637942aa5, 0x8d808c000229b8a888425820c08c3725e2669384aa7326e970a64a195f2944984a0440012c10631e64d511080dc254a6ca14b6930e89ce94a24da68230000941a88255c214240224c408d2a8834ff2856603450a37d21249, 0x58f270a527d4ea0c81b2cf4fe9a132a672fe4d47182e5a335a2a4d11d101a02af363a9e4412ae206b04bdaab2700e56d85c04624012b1b2520d59382500136056035000991398f45a2241acb1b0f2094004548cf10411201, 0x6c9fe4e4aa558b3d342504cb2ba55a871c69ed63cb151e3d96214a2fe99d3e9350300fc7107a78079c7c09a04a06874adb072df09c186556bcd7da7933e060002641c49cc7a17c49cac6552509569ee58a8f5592b943ac4, 0x9d0ca1069a51d2c485b0b3688118000134863d0bea4e56327156275954942572c95a32ad3dcb104ab10a526758e9fc1903659e9a00c08255c125609c32e69b01f8009b4118820a7488094002642a29cc7a17c49c9d558832, 0x4ab10a527d31079d63a7f0640d967a681e072c174a48a93b62cc5a4e22fd9cb284284240e0e89d0c49069a516c2cda2048000391218f42fa9d53f83206cb3d3424e562ab25525095cb247802e5a32927b0a45a62f50a109, 0x1f4ca1cb4f507e00084a141c890c7a17d49cac64e2ac4eb2a9284ae592b4655a7b9620956214a4fa6213f83206cb3d341cb624d285b4f59d0834d28b3688128000e44863d0bea4e56327156275954942572c95a32ad3dcb1, 0x2a2f5c09a435a20b80c4ec1e85f5272755620c81b27f9392a9562cf396941344ae956b253d8f09620956214a3ce9d93e98807ea913caaa31c76c931e11ba97dcd2520e05b5e00468a8122768958b31682e8bf324ce4250e8, 0x5632715629d954942572c95885293b2c74fe0c81b2cf4d099533a7d26a9b41703f87af86524052a2f5c4db6d3c2aa96088230470c0a2ae3089b0232456e62fd290d17acde1aa12a0900013207108c0025901402800252405, 0x59e9a1564ae5929b64e02e2a2f5c244547c4291698bd606ca01bce60e0d50c218330ef00f19e673c120002431e85f5272b195494255a7b962ab14ecae5932701703f2a212194070130611b6bc05a4268240004863d0bea4e, 0x55c2093c8dd4a4128383120ba2244d2f77520642e8004c8b45398f42f8939588730e90d82e8001e85f5272b1558a765525095cb264e151308d51e018330e78cf339e094001218f42fa93958caa4a12ad3dcb153a9fc19036, 0x1e85f5272b19549425702e7af1527b2d30bac0c0b071000b44240e24863d0bea4e5632715629d954942572c958852933a769569ee58ac74fe0c81b2cf4d09b41703f87af86029517af151f10a45a62f474b0306f39814051, 0xe60fe1eca47ac1d0412a431c6243a000948fa5eb2431e85f5272b1938ab14ecaa4a12b964ac42949d963a7f0640d967a684ca99d3e9359569ee58ad107f0f602c0655c76c24ac1348051559ea780261893371d01d000243, 0x58e9fc1903659e9a132a674fa4d655a7b9620ba520160eeb04819fe55caac412fb3129e61e1262521e58e98f3df3bc2f0955f89c41cb800f40007a17d49cac5560e822ccfdac2f64468a43549a0f2000a8a431e85f5272b1, 0x7ae6103a33930e1ce4e2ac53b2a9284ae592b10a52670640d967a7f05c0fe1ebe19481e9e004a3cd1ea568642c620c144f1716388741cc68e128004d99b6c144180067290c7a17d49cac64e2ac53b2a9284ae592b10a5276, 0x53b2a9284ae592b10a52764fe0c81b2cf4d09b55227931c498c4a5f7ac2fc3a0004863d0bea4e562545aa3d73081d19c9870e72a9284ab4f72c54ea7f0640d967a685a20fc250371301e58904a00090c7a17d49cac4a8b54, 0x9569ee58a6d5a20fe1eca480b019eb8bd11826c3a874104ab824ac134870c0a26c5561185fbe40a6f584c1ea7801180002e5aec9c94c128781e89505c30a255870530a60021b40f72d0f21da1b0f40007a17d49cac64e2ac, 0x64e260250000e290c7a17d49cac64e2ac53b2a9284ae592b10a526707f0f5f0ca480af5daa04a0e81184105155c118001514863d0bea4e562d5039984938ab14ecaa4a12b964ac42949d963a7f0640d967a684ca99d3e935, 0x80b019eb88c1361d42539a718260f0889554b04411a455cc9d228d14a4128001514863d0bea4e5632707c2ac53b2a9284ae592b10a52674ed2ad3dcb158e0b96883f87b29202c067ae1cc3a08255c91424a52582344d23c0, 0x718eb4b80140000ae7aae00e800029c598b47c4298004c89cc7a17c49cac6552509569ee588fb078b60298002a290c7a17d49cac64e0f8558a765525095cb256214a4ed2ad3dcb158e9fc1903659e9a13682e5a20fe1ebe1, 0x4a414c00071486544c20460943d0bea4e5632707c4e6558a765525095cb256214a4ecb1d3f83206cb3d342654ce9f49acab4f72c4172d107f0f5f0c0580cf5dcd0983c2aa960882348051572ab48a94868b271133b429874, 0x938ab14ecaa4a12b964ac42949d963a7f0640d967a684ca99d3e935949016030533fcaad7d9897acce4c39110f2d617b2d80b214c002431e85f5272b1938ab14ecaa4a12b964ac42949d96382e554b04411a455cc9d228d1, 0x954942572c95885293b2c74fe0c81b2cf4d099533a7d26b2ad3dcb10301c56883f87b290a8bd73081180a4e61f012839853130f003bac13fcaad7d9897acce4c39110f2d617b0595e85c0c7b3f028001218f42fa93958873, 0x7f0f5f0ca480a545eb8703049e5551db24c374f0a5f4a4119e00f8134c499388c1362fdeb3e46c4794143825ae5481d8950760001903659e9fcb70e4032bdc15b4a112c496b8bf050d88230004863d0bea4e5632715629d, 0xe01207d2d23de2262cc5a694648240008a80c81b2cf4feea8142d71133b5c64598b4648240009640540a8005a21202e8e81c490c7a17d49cac64e2ac53b2a9284ae592b10a527658e9fc1903659e9a132a674fa4d53682e, 0x29499c1b2cf87a544240f8134b49d50280941c095ad70321200002e4860fe1eca42a2f5daa184312f5a1e271252dd4250007af3da2a2b89ea90c1925a2fa9155708231ca91272b193852933a7f87af84a8bc02dc390c2019, 0x49c0fe1ebe1949016033d79ed150240bf7ad1690d95d04702901c2883a181e68c0412870ac4319182e8252e80900026d068094001ebcf68a8ae27aa43064968bea4e5632a9284ae48aab8412a431c0560283f7c2aa8f0c9c, 0x6c9fd272cf5629a24e4aa558995284ae956b253da6d58eb125894a4ec99d3e8140e05b4c103b4f2aa8edcf59ec4986e9e14be948240e21d0119e00f8134c484d8bf8b4d88ae8280f4b5c1c814000915572b8064968bea43, 0x5a29cc7a17c49cac64e2ac954942572879569ee58a8f58852933a750640d967a7f4d03c19413d2bc2542f0181f4ea81407a9670085badf030001322739aa7ba1b0180000fe1ebe1949014a8bd7486b440c0711e8a74be832, 0x4a12ad3dcb151ebeccfaaa5592b943ac458f270a527d4ea0c81b2cf4fe9a132a672fe4d40aa6c15240c172d11e0db49e95e7121e84a8289670085b85e07738978bbf6ea7a4230000772e01d8009b336d8083b0009922a02e, 0x1f47bc2443681f048c41e72aad49b60e4030001324d69a29cc7a17c49cac64e2ac954942572879569ee58a8f588528edaaa05c9f53a83206cb3d3fa684ca83a5844b89c7e0cb9646aadb875848000991398f42f893958caa, 0x95ca1e55a7b962a3d621ef05c9d41903659e9fd3426586d03e091e72aa851b649a2125a1b78480009922a2731e85f1272b1938ab25525095ca1e55a7b962a3d6214a5f667ced82e5a29f53a83206cb3d3fa684ca06038046, 0x2f893958c9c5592a9284ae50f2ad3dcb151eb10a517f5f667d3c9263b6b1c0a82e5a299d3a83206cb3d3fa681e012259c0216e8564d1da0a60ec143657703b8240005a4850298004c9151398f42f893958c9c3daab255250, 0x1e85f1272b15592a9284ae50f2ad3dcb151eb126b4d180abeccfaaa9d878603279938528bf90d948228172d14ce9d41903659e9fd340f0030fcd148486da1189e8707541e8144b38042dd6f8180009926b4d1801151398f4, 0x5cb4655a7b962a3d56287588b1e4e14a4fa9d41903659e9fd342654ce5fc9a8f09670085bcb00773899595e12a17823183736c38fb041087200218009b4104208004c89cc7a17c49cac65525095c058b6b0c08c00132273, 0x8dcd05008488d41180024611a120004d8340118002644e63d0be24e5632a9284ae2db35a68c54938ab143cab4f72c547ac42949f53a83206cb3d3f84386c1e8e741231079dcc043000991398f42f893958caa4a12b8b6816, 0x9d8434f081802c5b4218fa3debd01583e68e254af0469670085b83b9c4cac0c0004c89cc7a17c49cac64e2ac954942572879569ee58a8f5885293ea750640d967a7f4d09961b40981f048231cb310555a50e46f6ee4b01c4, 0x6501c17a028056dcc9dbb27522e4f4b3e056000b70e46a40ac002644e63d0be24e563271564aa4a12b943cab4f72c547ac4294beccf9db5549e44502e5a2b1d3ea750640d967a7f4d09953397f26a3c26b4549a301a02ca4, 0x4f72c547ac458f270b74e2730064f3c3b0320024e073134e601f0004c938e1b2731e85f1272b195494255a7b962a3d7d99f554ab257287588b1e4e14a4fa9d41903659e9fd342654ce5fc9a8154d82a53c81205cb44784ef, 0x5592b943ac458f270a527d4ea0c81b2cf4fe9a132a672fe4d40aa6c1529e4091db67c10caa9ce878eb4f48150009907a17c4ea0c81b2cf4fe9a1272b15589959f33f2aa10c0026486c9cc7a17c49cac5564aa4a12b943cab, 0x938ab25525095ca1e55a7b962a3d6214a2febeccf9db4f2375292aa1140b93a81872ab4e71b7c86c61a034059493b0869e10563ec93b6d6065b41f0196560549d815000991398f42f893958caa4a12ad3dcb151ebeccfaaa, 0x9c8255564a89569ed4fa9b05d2c6761e11073800b36e0320012bab445527cbd17d4ce3c93a83622e9d0192cf4fa4ce722ac95cb2563a4e4ec254740d44a41b8122ae56e20825a9f31c050c9015030001322731e85f1272b1, 0xdece53a83622e9d24703259e4ce722ac95cb2563ca81d80644108433eab93086e09329d4c0774a4b21558989c07c5e11ad65e090acc9b0320013215b0480015a25793d1ea4f97a95c3b202a672fa3c93a83206cb3d3e933, 0x91924a3e41893f23a3d97a2fa99c7927d3349d41903659e9fcec0955592a0fd4a04bc9801c4f40de13a6b4549a28722cc5a6721fd9d1144731e8b1ae70300667b81900095d5a49e8f527cbd17d4ce3c93ea5e4c12827a095, 0x9646e02400052836823000569278bd17d4ce3c93a83206cb3d3ea5e5583f475b4475e0c4228009b4114218009291d19d03e0011e91cc5489c8701c00056927e474a02f45f5338f24fa979300bd17f1522d21c0560024f2b4, 0x194b88228004af2795a48c93e5e8bea671e49f64919a4ea0c81b2cf4fe7604aaac9507ea46c8e9409793024e95d1ee3e0190561be799719e8b84a09638f48e41c03e178bb40f84308ab6471b2a676118243257600c40c800, 0x3349d41903659e9fcec0955592a0fd4a04bc9812747a0708e640c8007c8fc9fcf32e33d025c798ea1385e85307c00169cf65c014c0045389e89c2700056927cbd17d4ce3c9271719e72813ea5e4c01a9da8450960026c0b0, 0x9ad15268a1c0d00522cc5a4546480a8150012c8d606800135e590ed0ba0012bab493e99c7917a2faab257275592b1d3b0959509f49983649d2354793522e9d0192cf9c870cbf2b65567f82c80093cad24f97a2fa99c7927d, 0x4ea0c81b2cf4fe7613e99a6752524691795c9d80f8430621add839355c174ce9326d6490188004aead24fa672f45f4792750640d967a7d2673904aaac9501255708253e93a46a8f95cb2563a7626a7f9559174e81bc9f82b, 0x9309063849493e5e8bea671e49f52f260940fce7a24e2e32348ba750640d9679339c8ab2572c958e2565404626251db5b9323a7f052b5e56cb68ba87b38238d9d86800095e4f2b44832484ac9f2f45f5338f25592a2461fa, 0x2a002591a10d00024f2b491927cbd17d4ce3c93ec923349d41903659e9fcec0955592a0fd4a04bc981273f38f33ccb8cf46752524c4970621a1832e29a21ae6b0bc06200268a069acf9829a1c44f15c358004aead19d497, 0x59e9f499aac95cb2563a398fb1f91f9bc6fcef4a106800095d5a49f2f411a4948c94099cbe8f24ea0c81b2cf4fa4ce7225e4c0255564a895c1255708253e0b8400159e812d950311c61a0b6a39002fc1f1187222458c6b52]
private def sub_c_0_2 : List Nat := [0xba0012bc9e5692324f97a2fa99c7927d9246693a83206cb3d3f9d812aab2541fa0b32348b9339c92b964ac790aef82eb6b204119c981556c1a01884b7fa81a52077770de89c81500095d5a05993e5e8bea671e49d419036, 0x2e33d1710db5b438c7b079412fc51e1ba0f4f103c8009023fcfcb259002803d0005685e8bea671e49f52f2ac3365e19e8790001c5fea394791f43a00041281a02871001250fdc9a9327f43400012a12c3793f4531522d21c, 0x936904febd20f20012bab493c2564fa671e45e8bea4e91aa3d5508255c1b92927506c45d3a19f5560c967a7d2673915b48c3349fcec2ac9507ea572c958e9d89ac8e9409793006d1981764a068674e4dd84993392103a4f3, 0x5592a0fd1174e84ce720314731f63823c67526d2099e72e2140025793cad00ac8c93e5e8bea671e49f64919a4ea0c81b2cf4fe7604aaac9507ea572c958e9d899a4e91aa3c9a9174e93915519f5561e418a398fb1c11e33a, 0x4ec4cd2748d51e4d48ba7491d2812f26002a1e4249fe153275572ab104214368cc0bb2519d49948267a423930e8230b8cf45b4d457710b02a0026b9011180024f2b491927cbd17d4ce3c93ec923349d41903659e9fcec095, 0x1e49f4cd2750640d967a7f3b0255564a83f523a5025e4c0938368cc0ba1e64a33a932906420749e65c67a2e20e8001321460f20012bab493d2324f97a2fa99c7927d9246693a83206cb3d3f9d812aab2541fa0b32b964ac7, 0x1c63d84288210867d57261556194de1fd5daf205004600095d5a49f2f4119f9cf34ce5f4792750640d967a7d2673904aaac95093a572764f2a7d4d9db23e214fc1646bcdb8bb085000a50980850012795a48c93e5e8bea67, 0xd894846882108ab930865378f207f0a05b2cec71846000ad0bd17d4ce3c9272764f276c6e88d00095d5a49f2f45f5338f24fa979304a07e73d1271719e6ab257275592b1d3b0959504cc1b48d51e4d48ba7491cb88232da, 0x140b659d8e314a000cb9988fa1b00025793cad00ac8c9240fa4f97a2fa99c7927d3349d41903659e9fcec0955592a0fd24e91aa3c8ba7491d2812f26095cb25638747e60c4b8cf44731f63f4704781fd9d49b48321023043, 0x95e4f2b493e5e8bea671e49d53f87f4fa979304a07e73d1271719e72354783622e9d2472ac95cb25638821081b1572610ca6f052bc811810cf32da71c38c7b1876dcd78538a5000a506c0a700095e4fc8d9405ea570fe, 0x51e4ce724ae592fcc18cf32e28e400c7d8fd1c0e507f14aa6ced9f82c82a1e401e1072e65dcbd97e2b00025756927a4f97a2fa99c7927d4bc982503f39e8938b8c8d95c230218a85b438c7b0851500026c2945c4b68670a8, 0xad11fa2a93e5e8bea671e493a46a8f4ea0d88ba74064b3d3e9339c8255564a8536638468493246652930f0cc2cc0025793cad00c84690a0564649207d27cbd17d4ce3c93e99a4ea0c81b2cf4fe7604aaac9507e92748d, 0x592b1d3b13349d2354793522e9d2474e44bc9800a84690a2b0488790961bc9fc5539b35a2a4d1438fe2524598b48e6003f2455205feb3a47e2cc4108433eab930aab0921dcf89f96f4f44a788e6fed10240150009184708e, 0x6c45d3a0844c2ab92748d51eab2572c958e07c25c059bc1dc28af61ecf15cf9750900004ac940961bc9fbfd8a88190e3398b41180025793cad00cc8c93e5e8bea671e49f64919a4ea0c81b2cf4fe7604aaac9507e82ccae, 0x95d5a49e9252304ac9f2f45f5338f25592a0fd2750640d967a7f3b09f4cd03108cce9fa2062f03b83fcae592b1d3b13349d2354793522e9d25025e33eaac3d04890a1a03a3930900012bab410527e4717a2fa99c79275, 0x90a7cc708d4a41e81807490b1e0259990cc4fc0a2f98a88548ea1c86d048879881220c0001cb3b0d30488005685e8bea671e49d53fb510f44744707b6a01e8002b493c5e8bea671e49d53f87f4fa979c988c6a2c948e87a, 0x3349d41903659e9fcec0955592a0fd4810621199d3f440c0c23ebe247e8723c4538a48a41800093cad24948c12b27cbd17d4ce3c9564a83f49d41903659e9fcec27d3340c42333a7e8818bc0ee90293a46a8f22e9d099ce4, 0x3b0255564a83f493a46a8f22e9d2474a04bc982572c958e9d81885d1de07df9c709e65c67a07f2f0b896d0e31ec2144108433e1b130aab6bc6f07f8a76dc0c400494908ce920c990620024f2b491927cbd17d4ce3c93ec92, 0x2f45f5338f249d23547a7506c45d3a48e9409f52f2605592b964ac74ecfce799719e8b896d0e31ec2144108433e1b130aab6bc6f07f8a76dc1200025793cad2462398fa8f23f03e93e5e8bea671e49f4cd2750640d967a7f, 0x1e49f52f26049c1a9da8ca5d40c0004d840e0640025793cad24f97a2fa99c792750640d967a7f12aab25427d95d232491fa3b06680c83e02a0c11cc7d8fc8fc18c858de3bc0f87f2f01202593f7f135a6881500095d5a49f, 0x88001320660cc0014a1660cc0026d0440880015a49e94127cbd17d4ce3c93ea5e4c09d41903659e4cd3f8955592a12719a32c4be4148f0321286386f43b35a68bf83aa7d81849a336768fdb920620015a4a093e5e8bea67, 0x90523c3fb3a09431c3349a0d4ed57506c0011f91fc6f6752682593f7f135a6886c0012795a49f91b280bd17d4ce3c93a83206cb3d3f8955592a13e8a30887e8fac8291e0643306f0608764d4d6336768fdcd17f065ceab92, 0xad24f23c94127cbd17d4ce3c93ea5e4c09d41903659e4cd3f8955592a0188440d8760179433a920a4781918e1bc1821d935358cd9da3f7345fc1973ece48178005688f25049f2f45f5338f24fa979302754fe93836239, 0x5920bdf99719e8066479fa3b06681f2390031fa3807f67526818978090230218a85b4294361ca6d60bc004d82141b0003f3032f24dc844790cec50048001360d1044000ad24f49f2f45f5338f249d23547ba811810c24031, 0x9a263cf79ce7f03d4ea8740012795a49f2f45f5338f24ea0c81b2cf4fe255564a84fafcc0cc8791e904fd1d83352624db3a0620012bab493c8f24f97a2fa99c7924e91aa3c8bca04fa979302750640d967a7f12aab2544ae, 0x49d23547935064b3e7207a5567f8343d20fe0015a24193e5e8bea671e49d41b1174e80c967a7d267390cf99e72e1e8002b40632824f97a2fa99c7927d4bc9812705d91e12863866060174002b493c06437a2943b35a2a45a, 0x4ce3c8bd17d5592b93aac958e9d84aca84fa4cc1b24e91aa3c9aca031caac411fe0d0ab9c38650cc58842c8f5d2c101f0a006ee0c328009b0a50a708500095d5a49e93e99c7917a2faab257275592b1d3b0959509f499836, 0xbb25026c996741340004d482134002b493e5e8bea671e49f52f26091c8f0188cc49c25436a7506c45d3a03259e4ce722ac9501fc3c86533e6794fa9b3b60b82496462213431b0409a0026d4d809a134002575692791e49f, 0x12795a09593e5e8bea671e4ab2541f64ea9fc1903659e7553e9979706c106c347c286831800002fe25ccbb97b2fc2680093cad24f97a2fa99c792750640d967a7f12aab25427d4780bc1887491e7e8ec04d3340bc0023c, 0x2fa99c7927d4bc9813a83206cb3d3f8955592a1270740ca5c43f9b24350f20da1146f0663322f0ca00218c354221fc002b412b27cbd17d4ce3c93eaac9509d53f83206cb3c0a87405e1bd1484d0c7291f23d642086a18865, 0x6505c8c9248e442800569279f981992722d1dc7e8ec65cfb24192e66cfdba70fe0015a01505f2824f97a2fa99c7927d4bc981270657e65c40cc8b90e1fd209b29310d90a43483a85d1ac190ca0015a01505f2824f97a, 0x640d967a7f12aab25427d0ca1fc3a4934771f8543fa0c682202865000ad24f97a2fa99c7924e2e32813ea5e4c0294d921a86d0f1068a80002361aa0d14a00000cb87b90e61d08c436f6c4680010b0715da058cf1b51588c, 0xad24f49f2f45f5338f24ea0c81b2cf4fe255564a84fa134cb9d53ec1fe4a13f9ad346524001580015a49e93e5e8bea671e49d41903659e9fc4aaac9509f4cd9da3f6e483f80056805417c9f2f45f5338f249d23547a75, 0x92f1a91a865000054178659142b05e02f0002f24a0030971c106c1d4568be33c6a5762f0000b60031f90a41d46519c5d2bb17800235c6a45a2e8002b493d27cbd17d4ce3c93a83206cb3d3f8955592a13e9973aa7d83f8b6, 0xc60015a49f2f45f5338f24ea0c81b2cf4fe255564a84fa1bdf98634521d2520a57ac868318005680be3e81593e5e8bea671e49d41903659e9fc4aaac9509f45b00341b0d20ea2b0cafcc56074434294560008cf25025abb, 0x7c6824674031186ca1b40f41a85a1d8bc000ad24f97a2fa99c7927d4bc982504f449c5c6798bd0a6338002b494127cbd17d4ce3c93ea5e4c093912a208b71645e8531780023cc754782b00002f8fa0545648a0c60645448b, 0x91f2405e04b93526520bf141282068c4f440879f68bc000ad24f49f2f45f5338f24ea9fc1903659e7544aaac9509f5148ce8b5150c79ef39c3d46880056927cbd17d4ce3c93ea5e4c12827a24e2e33ce3e8ac9369045e44f, 0x41a1745e01909720c178007f24fd04cd68a8946688bc000ad23ea3994127cbd17d4ce3c93ea5e4c09d41903659e9fc4aaac9509385e3f37f23464784a18e1983a0309341d0003f341301d062088072403a0d10011f51c819, 0x1a20023cc9a0961d00005d0961d1fa499412905f885d00017425c940c6825f322044713e2a0ce0e8001f8be309c89d130ce8b418c004758f2139208ce93115111be68b4825133e30ba0000a82f8fa18d1c87416d25001c82, 0x5c08722c8d460c07c21848750200cea9f0560015a49f2f45f5338f24fa4cc4a9592d29495706e1a80002e8741a91d5f884b413251f322044713e2a0ce0ba0002e87409c33a2a0d17c6825f32234392086a00044f16a2ca2a, 0x64b3e724f32e33d025ae29321e52087a5567f8343d207c0012bc9e5680fa4f97a2fa99c7927d3349d41903659e9fcec0955592a0fd0194bc982504f449c5c679c8d51e4ce724ae592cea4a0469311d4270ce8aa0ae2a06b, 0x2ee1a0002460fa1200049e5680664f97a2fa99c792750640d967a7f12aab25427d0bb23cfd1d83340ae3c87407c10c0025756927a4f97a2fa99c7927d4bc982470cc49c25436aac95c9d564ac74ed2a09983691aa3c9aca0, 0x4aead24f97a2fa99c7927549c25436a7d4bc982504f49e65c6470cc5c41e425c995592b964ac74ed2a09983691aa3c9a83e0f440051aab64c0446da520d60015a17a2fa99c7927d4bcab02406868a3b96d3260d81a0004b2, 0x2f45f5338f24ea9384a86d4fa979304a09e93ccb8c8e198b883c84b8e92500cc8d4feab25748f0d01ac3d1d30fa3b840345372d11d78a00d00026b901205250400005685e8bea671e49f52f2da64c1b03e80048c23c3d000, 0x2e33ce472755592b84ac790961b4664948e9265712410f21a0358c35da079a20ee5b4c94718a76521ac0025756899cbd17d1e49d41903659e9f499ce44bcab2572c958e9fc3e8ee68a6e4df344778238358004aead24f49f, 0x900015a2575b41b2570e32faab13aac958e0c861aed03c18994afa14e1f94f88210867d572615561b8788aa5dec912087d001368310620011c4270ce1a312c3c8004aead00cc938fb27cbd17d4ce3c93ea5e4c12827a24e, 0x676111d807a91e8200908233eab95586e154949778db0880012bab493e99c7917a2faab257275592b1d3b0959509f49983649d2354793591c0c967ce44f2a6ced8121525a5a1812000ad061aed0c4b683e86c410bea47848, 0xad24fc8d9405e8bea671e49d53f8a011c1ec3f84800095d5a49e12b27cbd17d4ce3c9564a83f69d41903659e9fced27d336979304a09e93cd271715c4066572c958e9d899c8d51e4d48ba7491d390518c35da078240ee, 0x9504cc1b48d51e4d48ba7491c12c368cc928b883c844090bb40f0620f43b80907b104210cfaae4c2aac3707d15404800257568948bd17d4ce3c9564ae4eab2563a761c66916d2ef1b61f4002ed6760783d8005b4b783607a, 0x4fa979304a09e8938b8c8d51f2384aaac9512b93aac90d604a3a84e48233a4c4541a27ed11c4b8b41205f85e5d807820b427906b4090004aead031c7d93e5e8bea671e49f52f2609413d1271719e6ab257275592b1d3b095, 0x4fa9793024e92812e3ac9809c33a6b0d19a3000312358830295da1643018e1d86b000990318630013626d29440e13c581508381545b9545be18c000449e51983100003282e4904400095d5a49e03324e3ec9f2f45f5338f2, 0x2fa99c7927d4bc982504f449c5c6472ac95c2542422335b1685f85e684bb00f07a001151e98ce42907519467880aec3c80056927cbd17d4ce3c9271719409f52f2609706190a37c86a6c83680056804a5049f2f45f5338f2, 0x972503d45389e88e2c22a0dafa4312328cf1015d81f00095d5a47d93e5e8bea671e4938b8cf34ea0c81b2cf4fa4ce722ac95cb25638959511d4270ce9ad3443d49493007ce0b0656c5a424aae03e0012bab419d1524f97a, 0x252283586d0f288e298ce89c07c0f01200095d5a49e93e5e8bea671e49f52f2609413d1271719e723547c8e12aab2544ae4eab24fd8480da1e511c5319d1685f85e5d8b800f0416843a16c3c81c63d81236f03c0023e81f, 0x12795a49f2f45f5338f24ea0c81b2cf4fe255564a84fa7e8ec19a8d010c000629e51b806a2d19d15068a1c8150390c0240000780ca320c53c831c6e86c8b50a46281d0f21da204370280f8008ce2e95d81e0000663e843, 0x7500c40006b4641b60ecad0f52fa5d4bc0da0023ca1492f2612087a00125025c97930904358005692040901e47e0664f97a2fa99c7924e2e32813ea5e4c01d1f901f92920825c970488d421c9347706507a1887b0ecd9024, 0x8cc8dc3680091f2411d831000ad035c8147f2824f97a2fa99c7927d4bc9812701f7c80c514c5344715e2c22a03e0024f2b493e5e8bea671e49393ea5e4c12824086b03e255564a83f666c0f01991aa3c36831477240fd19a, 0x3b47edc581f0000be408150248fc1201f8f20fa29c524520480049e5692040c8120631e41201e93e5e8bea671e49d41903659e9fc4aaac9509f436c5419d12a2b87b4407e8ec19a07c0f8000199261a11d87b0000890e465, 0x9400fd0a4369690085bae30da0024f2b493e5e8bea671e49d41903659e9fc4aaac9509f4e29df302e2c1f000569279febf312a1be4f97a2fa99c792750640d967a7f5592a13ec524531e1f94a49a2714ef9819ac4fe4a19b, 0x30c896e11a0fa0015a49e12a1be4f97a2fa99c7924e0bc9f52f26091c2fe502750640d967a7f5592a09fcf692866ced1fb07c1b6072324071aa33bcd0c03017307b000ad04a86f93e5e8bea671e49382f27d4bc982470bf, 0xbc1ee6b45489d166688b36722084204855c1243ec0e07e85036c360ae0605badb6444400c00086d00947c3955415c412ae0ae0015a0950dece51549f2f45f5338f249c1793ea5e4c12385fca046480e33c6a79a18060336, 0x336768fd83e948f590904887b0ec5c858968b8c0c00056927e4717a2fa99c7927d4bc9812709507e8505c85886cb8e5a048000ad24081f47efe5fe8950df27e4697a2fa99c7927506c45d3a48e9409f52f2605592a1270bf, 0x7fa8264793f9ad345f983f018039198438ce038002b494127cbd17d4ce3c93ea5e4c0938250c70cc0c0180005692780fbfd12a1be40c9f91d280bd17d4ce3c93ea5e4c09d41903659e9fd564a849c0622d13f17ab4e7b494, 0x4af2795a48103e8fdfcbfd7e625437c9f4ce3c8bd17d5592b93aac958e9da5427d2660d92748d51e4d48ba74064b3d3fc8a9348249fc598b41785999f5560c2479fa3b06680721586d0489c1cb310e380700090207d1fbf9, 0x9509f41f9cb31079ce29df302e202400093cad1febf312a1be40c9f2f45f5338f24ea0c81b2cf4feab25427d03e060072298b44fe4c848434864a8c3d396620f383f38a77cc0b8801c0020dbd646e8c273ca48dc7fc24000, 0x90212024c789152691f93f1780c22a48f43815c0043d7e68a4064a47c8f590904900054426bf39a32e424cbb0190d65f23740d174060009b081deba1d45315a690490012795a15193e5e8bea671e49d41903659e9fc4aaac, 0x640d967a7f12aab25427d41323c231fa3b06699d0460000541781209a039febf312a1be408570db1e24549a47e4fc183f98a88250e48f0ae00114a1a7ad06e522379cf2e25ccbe9761b40001505e0482680e7fafcc4a86f, 0x7a70185ead34288760287b07c0015a4a093e5e8bea671e49f52f26008d24e0ea3240719c3da088c43003d80056927e4717a2fa99c7927d4bc9812709583b0d21aa324062e42c46a5e01803d80093cad24f97a2fa99c79275, 0x9a2fc036c1c4668de2102f0000544a82f90204837bf37fa1340705707c1ec368480920480049427f35a68ca48001ec002b493cff5f98950df2824f97a2fa99c7927d4bc9813a83206cb3d3faac950938cd9da3f688c1f454, 0x2f45f5338f24fa9793024e80325e4c4d197335a5d8bd5a73d82b87d0ae0025f4bd0fa002338498d51ad1a057000ad25049f2f45f5338f24fa9793024e79a180602e609200017c9793090417800928254378154480c114cd6, 0x11e0025c3dc9490dc470002c6190622e71000026b4d10ae1fc1fa1441d0d82b8008a888e074124641fa33a2c0fe0011d20e8381f8004544471ea270b60ae0004a86f9280bc2ba249ad3465240005e0015a00312a1be5049f, 0x11f06d18cd44611b8ffc0680a80c5021d8c7189040a30011522702214000109a120910f44780056825437ca093e5e8bea671e49f52f26049c15c5ead39ec2023d0b69011fc4721411f06d09a1287a15c002319a88c11946e, 0x5692791d49f2f45f5338f24ea0c81b2cf4fe255564a84fa8c66a07e838df10998687901a029cb31079c53c6e8cc80504c621520024f2b493e5e8bea671e49d41903659e9fc4aaac9509f4f99933a2e345380012a1be4047f, 0x4bc981273b6482864582130910f45e0005688ea4f97a2fa99c7927d4bc982500c449c190b1bf411c25437c8e1531e1db24146c2a8584d13ff35a33ce717ab4e7b049166002524057c88a645c874122c00046e8d88b055000, 0x4742ce0d8bc30d34461b7c9ad1b43f0bd5a73d8248b3000ad25049f2f45f5338f24fa9793024e30d344ffb7c9ad19c3f0bd5a73d8248c3000fd2028bc8f122909a090910c61ea1b1780015a0950df27e4717a2fa99c7927d, 0x80c2aa02a0194830c6a22c46310c11bf2160f911302300118a332091a800236c65458826310c3000ad25049f2f45f5338f24fa9793024e17ab4e7b2e71780015a0950df2824f97a2fa99c7927d4bc981273f414658c320c4, 0x4ce3c93ea5e4c09386c4b830d34506b7c9acf865a40216e2f569cf65c63680040494900c36be107e360002b412a1be5049f2f45f5338f24fa9793024e2c61906223a17935a2a4d194808e022518068a41f9e80460026b4d1, 0x8f465cea9f61b46c2524051b60fd069e886d2e8020bf0bd2d2010b797884d7187d7e53d80106d07126e32a1946d07c11800569278eac0e83a8e504c8f43b150c79ef39c3d46d8005680540902f0ae2cc4a86f94127cbd17d, 0x8782e42c2f00b00015a4a093e5e8bea671e49f52f26049d2d2010b75c837c0003f41b0da5a4021ba378004d99b6c246e8005692780a81205e15c598950df27e474a02f45f5338f24fa979302750640d967a7f5592a127023, 0x2fa99c7927d4bc9813a83206cb3d3faac950938cb9d53ec369159b08cf292034054071a9e68601803782c43d0bd0d11ca098b81600021b8328250448a9128642f00056927e4717a2fa99c7927d4bc981270953d02fc2f0df, 0x258c320c44742f26b4d1948fdc59a0e42706e1e0a935c08c002b412a1bcb1c9f2f45f5338f249c1913ea5e4c1280620bc9ad34602c548380fe1aa2c4a282633c8f0862cc002b493c08c0a81205e15c598950df2824f97a, 0x93d1ea4f97a2fa99c792750640d967a7f12aab25427d396620f3a0d9011fd09c1b9a88c5180a78dc15c001630c83117082f000ad00901594127cbd17d4ce3c93ea5e4c09d41903659e9fc4aaac9509383782f0ae08c2c47a, 0x3650d82bc3c4272002c22b8ceaee2f46a8d68e5178a78e212e45c9716c29c0023546922e4c84b14e0015a49e8f527cbd17d4ce3c93aa7f0640d9679d512aab25427d81d0751cc8f4408f2258ce8ae63cf79ce1ea160002b4, 0x59e9825001502408e799719e8064178a7838aee338589011fd18c1b8da848549f33267461e9cb31079dc68120010e61d21b1520020e2bb8cf1e846a2b41a1602c00056927cbd17d4ce3c92727d4bc982504f32e33d017c7a, 0x5520d0118009b73654a2539beaa14d0ab29092568034068001270230b00015a25714d2a12f0f44eb2b8192700460024e4aa266299212502f499e574e44fc054002b493c2564f97a4ce5f4792ac4ea9393eca80640d93fa5e, 0x4b127250906266979511080dd2bca50958d229963ab80425e55e24310ea401994b492935414a30420015a469046a794aaad5589d5238324fea8d34023000ad12bc694bc4cc534a857208d21a902d653126aae944b004b2c4, 0x52a2f13e8da1bc0024f14a1b40015a46920ca794aaad046ab13acac4da9fd340bc0011a52e27f1569d4598005692792bc69486a414a8f229897853267942054a524d068b00558005689785326d8d216011a900425301a000, 0xb090d4816b1e45315726712d2a5669cb2243e00049e568528f99e74ce3c93aa7d0640d93f993310b3ce89cb71a3c4000ee9732ec778009712ea5e0ee000ad0998ed000ad0530ec00037c1903659e388002b494237c00469, 0x133001b62143cd1e5da9c06de42c0021a8f31d50a241930428002642ae424004d83464140001943a204820005692a4c448c924408cd0912060026b9212040022a44e0404040046d8d88c0800005691a4788bc14c622542b9, 0x49aab933a4920225966a8220638082252946b1d62a6b584b0083a4a58642c4083f80d015671102224040046e1a880488800466fcd18a138364400049e2003bc7723f9e64155dc6e8388c20d9094262e5091ab214dd1938b2, 0x3307247a132152090a3f48f2825123e38908808080093cad0fd19a3b0e388b0002000fc9f9104271ba0da302280015a49e8a9138c79ef39ce308900056895e4047f2003ba748ef8d22f12f0a60b12a15ca435205ac7914c, 0x9909d91d0004520da304631b88d00042484e1e9140009b965086556218002949be980708dc50c3840049e5683bc774808fe8fe34ce91f04008094a3ce99c792754fa0c81b27f310b3ce5912228aee372308371948b48c, 0x9d6f9504a1d91e154002b491899c7917a03213e47c4f4401540026409e13c002949b13686e1502a85712704f0aa1698004f000ad24f3e51de3b8fd19a3b00e09f8a48e8728cd9fb726484004f32e2aee7a4280524756f91f, 0x234168924540b40025240e7e6f949221287b0ec36a1523726911924000f95f9ca4836f59182296723724d2232480023646e466370004059490742ac1b7c08c104c6e91e8c50ebe50b40024641d81c8fd0943d87684c2ac05, 0x83712c2a85a000400b8abb8dd0a1181b28370ed0912100095d5a49e9011fc0907d2024688041d52652a472671e523634a4e51eab0bd4ae4eab2563a764fa9941b135124218192cf4fe384778ee8f42248f9219181688f800, 0x91e1540049e5692023f8120fa4048d41d8d2529338f24ea0c81b2cf4fe9f4778ee8f5291f9be5248fa514b398a861c9fc858e8168ed1fb3f4668ec39324e0024047f2000483e90183b03877a3f8f41695d8198dd23d18220, 0x4fa9941b135124218192cf4fe3843e9011de3ba3fc808f50748d11f243291f9be524849df4a296731502a93f3cd2163a05a336768fd19a3b0e4c2a80093d2023f90083a528891169181560da308dcaed18c057faf9504a1d, 0x1c22682d43c868f801c91241323c8fc8c0b40010e84a0cc31debae596847c0049e5687e8cd1d8722448002122290f61dbe52120e45ead39ecb8c2d0004af2795a293295239338f291a04a34a4e51eab0bd4ae4eab2563a76, 0x8e88c8938004fe22493a122290f5f282923a2f569cf65c64740003206cb3d3fc3c868f808920991923d0e91f7ae0a4938004aead24f293295239338f291b1a52728f5585ea57275592b1d3b27d4ca0d89a89210c0c967a7f, 0x4af2795a46929499c792754fe0c81b2cf3a29f4c99f3140a4e4748d49ca3d5617a95cb2563a764ca4d4490861c31fe404a480a1688eb8d0e649e1e4347c044904c8c91e8748fbd7804168004a41411fe402122290f49f91b, 0x47f1a54994a4ec5e9338e191d236570f25589d52727d4cab24190364fea3d63acf26a248430551407ccc99d10b53ccb8cf40a64750941b8790d0d911281b05a4623103313e47a200aa000b8c3d8766c88e80017a14c29800, 0x4544c40023f2524c50943d8762e4849a72604c00041b8784ac5bcb434e4c09880020a4bc980004c878a7a32725e00206c164628141144f7ad1611512b0013d082cf335e2f67b3282520012bc9e5680483e9011de3ba4047f, 0x9ec29963ac535e41679a5e4d6334930b27ad3945fb77132db47db2139eee9a693436e6d9a12203226323135d03240a461340012c8da13400041679a3f4244521ec3b172424d3b271644c4d7cf66e64c80045389e08a2c3e9, 0x6502fc3c4157ac089029377c6719062027d0275b68371ecb642138628057dc29dc270cf104c628be06421000568f8c5325e2ea695d23486e6608684b4670d9c44938000948e834d1f6db41b8f6606c602da0c6ee4dc002b4, 0x26339518c450840024f4f31262c902b2788a26a72b6c82a0dc114573a016db4b031aa16c002b446029963ac52650f082cf31e499c49a43520531669d13271a541107538979358cd4c2ab87025208e3149012647e6be7b134, 0x4d631562ac7486a40a647a14010840ca424e6be7b0a47ac8c85fc7427e594deb2e0840015a243520531669d14bc299358c519ab1563c695043812912024c3c933aae2668fc829304ba4ca0dc3c8688c02112b96869c2dbd6, 0x8d2160532b99505ad4824d4bc3c924a43298ab84b28224ca0470252946b0963ac049441d6aac308446a0eacd4cf1e840ca480aff5f9924413151f493f1488a642c7420848ccd9da91e408cd1d86a216c002b48ff2012f0a6, 0x5205ac7914c49aab924896504498702814a528d63ac54d6b0960107494b556184220016e799055771ba142308368485c9093570edba3271322b5b63400720757901d0013680e81d00095d5a4808fe0483e9011dc3bc2a8bc, 0x14c97a3484f95c9a93c0f42f49682aa901e45281924a58013c002640aa154004b372a78a7a0b717acc42a8009e669cd79056e613c002b42f499c278f20840015a2578ff200094690fa3b8779010aa2f12f0a60b12a15ca43, 0xb0978532435203ca542b906853126ac04ce970819070012795a14a3ce99c792754fa0c81b27f310b3ce59162020022044843816c0049e8ceaee73c6987b0ee071094390fe202710845285e05809e90c1a055000ad24f257, 0x10da0404f43914c2d8009011fe33abb9cf06d0945d8d71a91fc650701542d90742613e1b4e94491e63aa144692602a8002121082780093d1a67b0422942f02c04f4860d0210004aead233abb9cf17634c21838064808bc, 0x60c018002b48d22f02c0a6486a401014c22c002402138ceaec27c408a60350ac948e888c068008ceaec2d89187613e2045343816c002575691a4808bc0b09785319a31090d480f2950ae41a14c49ab0133a5c2052a448891, 0x4cf1d4793b549c5c435306016002274549291d11192400122e3aa3501a0024f2b490119d5dce783684c2ac7f425176354f347f1a42dc92032035be43687661a7490a9148511abfe00d1d501bb57cc458a52671e4938b886a, 0x430f7618a0801600233c7f900aee73c1b42401a1ec1c20e066490060001564047f8ceaee73c1b4251763523f4260181c4920320349221587602c0300093cad26b4d189d152402139e71fd1fc6986c02c851169145290a235, 0x7ac0345e0584bc298cd19b486a40794a85720d0a624d58099d2e102246760ed3510160024f2b49ecf3634a9329499c70c8e1e43085fa4e5a61817300d000f5ca8bde87a0fe74cd19ac4fd124d48ba2464921d92722d0a497, 0x538b0d96aaf17e71deb4a4218605a48bc000a888425820c1ba550a612a94162ac68d32b93c2801e60cd4105500095d5a0068cf2023fa3f8d2545eb80b42506e6a4e77f2ff5f9a374661ee42c749d24910ec3441323d034a4, 0x9cefe5febe52212523a124178528fd80d4cef58794a44ea9f4ef9810640d93f99b59e768e2b8b01a0012bab49ecf36348bc0b0978998a633690d480f2950ae41a14c49ab0133a495444212e24a0aa48d4b9da1846bcdaad5, 0x9d2428002b400d2000580d426f9484c7f42519e34a309cf07de69109d24921d8bc5444208324e4881b92f2435203c8a62490421545c8c236a69d961070013d9e6ad30c1009838bc0012795a00b00d19e4047f47f1a60dcd4, 0x7fb1fd1fbf942519c9fc748e242895c6a8d68051ac068ca818850002131a4938bc49c4ac002b493c95de6cf62131a521a9052a3c8a625e26629933ca102a528b5a4d068ab9601084881554b9af36ab0dbd9ab24e0021b43b, 0x340e9ce0b03c883ca5214428002b4564428002b44ce41c002b493c754c79ef39c3d40e80056863c0680056865c058000252000e80601603509bf34341ec83c5d215152270384472280300020f1740348001603509be5]
private def sub_c_0_3 : List Nat := [0x8a802c599d526efa9698db1b6002348de0b093a2a4f61b68ad01c678d4f34301381b60026ccdb6164e0000e21bc2ce0e8db4732306d8001c4378599c52644d1c5137001278ef934000ad0c0932001278fb1310012e1e9930, 0x3aa5024a00a42a8e64bc1d44e8d61f00a00038a348de0b04c62a00b1667546dc077c28308c14092846c9f986426df1f921592f261208db0003886f0b32767689eb922800024f1fb27a0015a19b276000714691bc16098a4e, 0x28e0020221a449268a30004aea04a280020c9605349c294ae49993e25a355a71440012792114300038a348de1664289820d0167542c1311b7014c30ef26edf03ebe10150110d215934508000e22631a46f0b32144c10680b, 0x69033c7bb037140f0a736d70038c9d25a7940a8150009b40a81500093c78ca70001c43785990c38a4c9a414d00038a2a0de166f84848b9356cac5f94628e290a49860fadf233c3f25739ca30000062925ccbb2920015a438, 0x584250a314d94901a02be90a071c5f82a25053d81a770783dca8152132cc45c8b887a0a8000e24c2e004d14e656f30d49d06685480049e134268004691a44e884b602a00007b8e36da3dc002b49bc53c0014d2611506f0ed, 0x1ee39c002b42dc3dc0020d0270d81d9ab072dc01c8005680540a8001c4378058b33aa3b076a688d242a2a13041a509218f25202ac8394c544421220da286478a20810421544b16b49a924d7a8224ca5e519455aaa7161a6b, 0x3aa3780591e29b016032431b40d20722b40719e351b579adecd4928148508a394200103915a038cf1a82f12787a508004598b5039152038144a00014f4ee3b49440507303915a0330119e351b579adc5bd8fc1ce6a60f35b, 0x95c53c000e21bc02c599d51d83b53446902b2bd3a8812d63688f2431e4a4055aae06853524a4d2109102a89680d0154ba820a0b554e2c324cabc4a1c74c2d20a80e728483409bd31726aca332b1ce0024f09b28c000710b3, 0x1c42ccea8de0171a42c13126e93876b486aebd49c95441a151b99092ad0f42a0002aa6102a054000ad2711550010d9ee4b48040ecaa0001e85d14e97d0640d93fa4e59eac5342ac9bc9954fce42a400121a9029854000257, 0x47284e453f37ca1b42a0001c43ac599d51bc02e348582624de028da91c834878db81c8ad01c678d4f346012a2ac2e599946116eb89500087ad510d95566a558002b40e65540046949c3782c0da91aa3c4912a212d5095000, 0x8143ac000e20242cd344691bd1e80302a1ce5402c0da91c93a46a8f1240d93b0ec064968a7ac91da41d6393510c7540593126f016524e44daa7ca9082108ab93085148a70c3ba520a83ac950031dcf70aa1400fa4e4013b7, 0x942d2c950009ad3465211b80b01a2a0068f48687587d4563b906c0e4a288e4d0dc42a8061d85e1d60026b4d1948fc88dc548ce3ae7391093488e2cc5a45512d172108143ac004548f51751cc6591488e2cc5a45512d0822f, 0x4b8938c7a435203c8a6267943294e72b22ae000333cd0c1008253082ac0015a25793d1523487d4563b906c0e2542ac7a2ac4eb2b8190364feb2567a684da08ca501d4fa4e4002b49ad3462a46920c971272435203c8a6267, 0x29e0c81b27f592b3d3426d3b4754118da27a4c53e93b016e486f800568ab0ac0008d24192e24e01690c7929020e5308f0df3aa5606f800569340ac00056919c84c548d288e4da1945104205a0146d1aa2ea3992522cab106, 0x4a4d4493d77ca5b1152ab7d667c9b2794a44980e1ee6f90d8c31aa1d70f21dc0e43680e0501c00127a521cb3cee41d4b5f1c83ac004d69a3016034a400d1e8094692363adf9a133d0fc89c9578b28a24d8df1563d0ac275, 0x5581bc1b2cf4fe9a1272709569ee58bd77ca26cf78fa039168f403c9487b8c337c0380012bc9e5682041903659e968bea435581bd3fa6895c9393814a4ce7bdf78288b626c450fa9569ee5883702cb2563a7612aa5932ad1, 0x4b45f521aac95cb2536a4e13f2ad3dcb105cb45eb9869a2df26b4b48042dc7d83c138b6dab0e51f29e8450004ae2041925a95c05a55a7b962b45eb81c8a8fa87d83c138618f737c0380015a25793c2041925a95c058bea43, 0x434569e33803cc2ec002575692781903659e9fd3425a2fa90d564ae5929b4172d19682de583271ca5bd892fd116725e63611fa2700049e13eb4521881064968be81c0e0229f51aa1f4d580e0004aead04083206cb3d3fa68, 0x2d2ad3dcb106e0716882548627dce870948fa8beaac592f0c7403659e1bd3fa6849c9c0a52679d80a13b40680b3793c90d1390d89309552c72cc41e71d73b62d8eb00127a1b4a43d00b845b9687846d099091766b5f932a, 0x48627c0e39d0e05f5564ae592059e186f06cb3d3fa6849c9c0a52674ecb1d3682e12af5df2ca47d501a02cec1d00a26f27924c4352f89c1763ae1e0e62120a00043c8762e5893271cc39800257569279f2bd71020c92d4ae, 0x50000174362a90080b2d317ab8c0e0004aead04083206cb3d3fa684b45f521aac95cb2536cab4f72c56882513e0b9eb81606e071e1b9d0e00a0c337c9682dd938e52de87c0b00093c95d5a2d11020c92d4ab4f72c412837, 0x12787d0540003880947a00c0a86f00b166754760ed4d11a47383206c968a795049c161648da262b1d36a7620f23a4693751f292034051244d4430540284246f8b92365000e20d81c8ad01c678d4179e68601810ed72402, 0x148150000e21bc02c599d51d83b5344691e89d52705829f2d47183650e36898ac74ec41e4748d26ebcd478f680a958491356da2084208655c144aa20d1b7038a305445680d944678d40d4483cd0c0b719b03c8b316915035, 0x80d0154b8505aab0c2a20d0270d9e990917269c1cb2b28c04c000e21bc2cd3415002a5ac7924952041c6d0ed1d91a455a44210a8926a975382594112628a25130ac380b0188f0810aa02ceac0e28480c84c3d43617894147, 0xc10ed83c02038000710de1d83b459a688d23c9480ab2a041d511084880842a815102369269af52f169619b302a000710128f4018150de1d83b459a688d20a01aa431e4a405595020ea88842440421540a8da19e43124a4d, 0x180e6d6e14606a0015a170050000710121669a2348de8f40181501302a1606d48e49d235478924ea0d93b0f429ea1c769071d8b1c9a8863aa02c9893780b01a5226d0284246f8b92360680e14041b03915a038cf1a82f3cd, 0x8d20542c13126e3d0a7a4e0343a41aa0d7a6550144b55e8068000e202a3d0a78e90342cd344691bc1606d48e49d235478924ea0d93b2871da41c762c726a218ea80b2624de02a6d1b70381422b406bd1874678d43d82f890, 0x9487a08dbf22808691449b0380000947a00c0a86fc5a7ae9c40d0001c404a3d006054378058b33aa3b63481302a9d5270580643689890791a4de7228f80a0714f952104ab82881a1be0fe1e92843604c000e21667546f00b, 0x3aa478a683500082501c5c0500025c3db948068000068f40481501380ef61f7a0d9710d8773dc80a1f46fc672571aa35a010260000947a00c0a86f46902606a7b3e57af16c0e0810b0540098001c484c6f00b16675498937, 0x7c2f825a20c0a8938a80810421567b1af36a69dbd8540012d2460bc2acfae47a200a8000710de0162cceac6906a41c790582624dc1a8001c48e46f00b16675634bd881c8ac1440506a41c790582624dc1c8001c4378058b3, 0x9142700005f83a8ad01c678d4aec2f8004728264648f03217c000e200d1e8090de1671a409c1b0348361a2399180e4854540a929202bea7c08250ec8f026000714691bc2cc0d20d07242a2a2398783bc3ec679cef341ac07, 0x47339e3541b8ca8bd01bf17b28d50bc8a0be0002f89c0be0004e40e45719d5dce78d506e2ea2f472fc64923503322a45c35434270000e2214f9c4e09c0002711ca2091923c0c89c00107515c6757739e3543f45efc513a26, 0x16675634cb80063b84687d8ce0095da399cf24a0d8191760ed270f220e478a38020010da0103b0760013203b0760001d9710760021b1e29660ec1d80091522d0d0bb00004c0347a02437859c6906a17d068ee0fb19c012bb, 0x20e925268210aa2586d11e52e4154114458728c67a3991806647a208ae6bc6dc3c96837c678009e6b1d6290534e6bdb98df000424d5b731b600082c549e70d20e9093568adb9c6735eaee200cf00038809c7a00c0486f00b, 0x26a21a7a1b20a6df21e45730c4245cadf0520b09f12d1a6d3887b1469438c7b92f052000710ed1b441e7248d8a8c0d9883c0583d43b19153e0b0000e28d23785990a8a93cc059d51d83b5342a22109392206e1e4a40a816b, 0x4ea160a78361b4b253b10791d23470ac751e2489a8869e814c2980081b1622babb45519df487d1de0b0000e28d237859a0d7b042a2a4f3016754760ed4d033cb88ab1e89d42c14f0640d86d2c94ec41e4748d1c2b1d47892, 0x2a0154109051e441c6d108544378760b330c3bc4b8886f81f5c53488ce538482bb7831aa358170c2bf84400093c25c4b8001c51527b0de1d82cd342eb670ca00b8bf6f8fa4c307600038a798de1d83b459a688d25c4558f4, 0x1c5150160535444203746949ca412695012ca08932440aa084948b34d03c924a6e19a974838da1bc3b0b5ca35850f5f00b822638076a975aa6bc82cf64373cc3b0887d2c0c5f83c6da265bba2a232c703b0008d293922072, 0x4360b27b053544421272440dc3c9481502d641d24a4d0421544b0da23ca5c829af252a096aa6e24c3825191319a2e12e87606edb41e0fb12e6184437c670ca07b8170f0bdc010008a93da7989c7d21405fb776388a84b800, 0x9e506c7c43d22686c5c3130be0007141c032112461033b040809c283a205c49b4f0520015a19302e0015a19a02600233c3f57739c030001c40486f0ec1da2cd344698f4018ea80b0273cc2f80241af60854540522321ebe0, 0x2c2220000067d21f4778760003880946949c5402a82120b3ce7b1af1e441c6d0de1da2cd340ec4884215106e5209354bad506edb498249538b0d578942d6259414a35849ac701266502fc4eb770a00183e8ef7d243814a05, 0x4d0378761088d2938791071b4a883729049a5ad2495012ca0a51a6b488aec570978371b4498f819f0f4678002262e18d8cf00038a34a4e1e441c6d0de1d83b459a682a0910842a20dca4126a97586084441b765a25c00264, 0x6edb41e0fb0be2c83b0bf19f19d5d84c9cf1aa0e1388ba06469c9220604cec1028507489734f0980014a0d61a60026d4d8098130000e28d2938791071bc2cc67c1c03323249103026760814283a205c49b4f19e000710b3, 0xbe0019412622686c5c31f0bedb44cb774544658e05f0000f07db03638819103d80be00071130544420370128d29394824d2a0259411261669a0792491bc41c6d0ed1d89114ba9c5aab0d5789404215494a5d35f3d882cf3, 0x20e368768ec488a5d4e2d5586abc4a0210aa4a52e9af9ec5ae51ac24d638082cf317eca02fabb8ce33c8c8fb6eedb44c85f00038a79b28260368762c24d09ae0e01915f232491030267608143d85017e0dce73a205c49b4f, 0x6061e20dc601f005c4983c0330f5d1b6d86a44d0d8b813c7747b0af862c7989ad73b280c1d3d87a08809d3840520026c1de15e0024f09e13c0012309e13c000711305444203746949ca412695012ca08930b34d03c9248de, 0x7939c26000836f590283c000389511080dc04a34a4e520934a809650449859a681e49246f1071b43b47624452ea716aac355e25010855252974d7cf62d728d610474d64167993009817c030760fa2c8148ef650aed02cf2, 0xf0000712a221086e120de8d2938791072a03b459a684881b94824d1b43b14bad5538b0d579d20bf1ac30a0312ca088996b49328d6104724cd3db32fe3006549d03a6e6e047b8f66a618400017126d3c2f8001dc2a43ec1b, 0x20e368768ec2a091126a97538b5561aaf1285ac4b2829469ac9305504241679c1c0332324910343804cec10287b0a1ec41522686c5c4243a480c2fc679ce1846b8fc1d4241b8b1328c1e03933f74c3dccab530f00024f1eb, 0x8d2938792491bc3b0838da520934b595012ca0a51a6b17086c89ac208e3b522297538b5561aaf128da17f93a074cc9c0899074000710de16604cec10269e2780049286a064480001c42cd342a22101ba34a4e1e4925480de, 0x1e441c498de02e2cce8a68544420372491d83694824d2d65404b2829469ac5c1131da9114ba9c5aab0d57894584380930550424167989e91806618c903b287834b770741b08ab1319e264a336d074000710b34d0a888406e, 0x49c3c924a901bc41c6d0ed1d85412224d52ea716aac355e250b589650528d3592687a44d0d8b80751b6360c24704718f03a0003884843d8d2938791071bc2cc111d102e24dec09e0752310481991e0e8000e2436f5234a4e, 0x42415940b20d841c6f0788380661410315e00279c6949c5402a82120aca1222bb15d1b44b8780002a40206c000048260785760f09e4679a73441d0f89e51b6363e44628c256c8141a1a4000e257719c59a6854442037469, 0x7a880c570001c4378599d10be17c000e28d2938791074882cd342a22101b924cf32a0154109056502c8360af1a62b81d0978360e8000e21bc2cc7c1038ce0655dc1c1a6000714694882cd342a22101b9270f24933cca8055, 0x586abc4a16b12ca0a51a6b1c04982a82120b3ce7b1af2529741486917eca05906c15e34e1e8900750700cc8c43804cec1027b017e33ce78d706c5706145435c7537765a2b4148001c50700cc8c92440d0e43d850f610dc24, 0x6502bc5905f0d939c5741b0c20022a0f220e368091501bc3b22d04c0402410e48c0330701d2bb88319e212380451b0260004408724783a000388090b34d0a888406e8d293879249520378838da1da3b0a824449aa5d4e2d5, 0x8d844d0d8b84704718f06100115234a4e2a0a888406e12ca082a82120aa4126cf36502bc678228b31688c86900038a2a46949c5402a82120a2cd342a22101b87924920e912798de8380664649243804cec1028b3169150bf, 0x4884215106e5209354bac30420a426271366184148001c40a62a0121669a1511080dd1a5270f2492a406f1071b43b4761504889354ba9c5aab0d578942d6259414a34d649830abb8ce1f47706917f16a2103c0400886143d, 0xea0020686982d16c4f22a462f90348008a72b50689e0000804821c0752300c8690011b6362380c20007140d57719c6f0b31f07440b8931210584f02291915c0ca2091e130000e20251a5270f220e3686f0ec1da2cd34150, 0x64086d0e3d67c12305f01991e825f1a3c41f14118bf246e8da41c77446158000e28270344404720e36859a680dc9246f0ec66c5184587570a1005682087a159790892aa269c60400010360b45b13c2f918be415a0015a075, 0x1bc3b0768b34d11a55110849c910370f2520540b5907492934108961b4a5d412d5538b0c934a355e9ad610940530355dc670fa3b87784c9e51b636061058308db91c0d21002b0ad640d047402900104e068da0403561e890, 0x57719e208220c22b4000756c822c0049e3ce1d40049e3de1a4000e21bc2ce34c0d8af04e27abb8ce1f4770ef0ac08a7946d8d92b48548146083df943d46e1e82b00082d14d088560003b85486c0fb06e10a0508000071012, 0xac14c568be19e0660e2bb8cf10c7c0560012324910119e0007143d121039ec0ae15e7440b91291806647a097a8f8d07a3c9022f80049e3e62bc0046757739e3541b40686dea0ae00038a2a06939c034458904392300cc1c, 0x29eb247690758e4d4431719e600a7a02f19e0660e2bb8ce1f47c0ef8db3ca56a0d902401f92370f4100000e20800a4090b34d11a46f0ab0b036870c8e91aa3c4927506c9d8760f429eb247690758e4d4431719e600a7a02f, 0x58814148008a88722cc5a4542f8000e28d2378558581670715dc6715a2bce881722524247a2043d05a2c85315a0020e40e9e40ea2a02c0a62b4000e20800a4090b34d11a46f0ab0b036870c8e91aa3c4927506c9d8760f4, 0x3d12b629a3915a0027b1af6e62b4003d881d19c572bb8771a9072037c607917c810ac000710b33b037809c690801607910720417c200001c4378598af3a205c8904000004814856080240568199182f829c0d82caed0e460, 0x15a9d8bd10791d2347094f1e49d52705806cb24b885351eb1c4913510d3d017c531388be3e89c000388848be9e6378760ed1669a2348da286161218f25202aca803449293551108488154828b952eb0cd5b271642b62da2a, 0x19e00240a1c8a919c0301e5768aa73c6a8d6fa20da010b6849f8a2744d1e02d8008fb1f9f101e1de1f4570008a861877b7c0fb2d233842577100568001c53cc6f0ec1da2cd3446981cf61030408ce1595d8be9cf1aa0da03, 0x96869d91b271445544d3a21440024f0a2144001230a2144000714540520486f0ec1da2cd344692e22ac298f44ea1622c14f06c369152c94ec41e4748d1c21d963a8f1244d4431b223a33e16a1b19e000b8c1b878814d940d, 0x4881b8792902a05ac83a4949a0842a8961b44094b905504b554e2c3946abd358944c217d151b18b13d86dc3c96837c2f8001b40486f0ec586414980299e60183b05f1653ca370a22122e4d5b270be0009341b8783051c11c, 0x38814cf3024378760ed1669a234a1c8a817e2b8539eca888424e4881b8792902a05ac83a4949a0842a8961b4a5c829af504b0c6dca38792d06f85f0003890e4540242ccec0de0260a6798ec1da9a234a2019ea888424e, 0x20e40891b511ac0006a93d7263540049e3f43540049476a1a9830d300038884cf31bc3b0768b34d11a42c4a84863c9480ab2a00d124a4d5444212205520a2e54b8b264eb0cd58cf00120513a348f32650d2158f10ed090a2, 0x47216c2048144017c0ccf31bc3b0768b34d11a63146e4708b60d8a27e31d500a1a7d08a83b0cf1b49d8bd10791d2347094f1e49d5270365925c547ac71a62489a8d610d1e09085f000388599d81bc04e3493b3b43542c0f2, 0x1649d5270365925c547ac705e2489a8860b6000b1cf38d214d27150042154829bb0be288001af9ecdd82f8000240a40109c4382b62a0ae4732042d8400beaee79423200f925a0424551602d8001c404814802138870568ae, 0x1669a23489c4391502dc570a73d95110849c910370f252054083a4d0421546d29720a6bd618db8792d02105b000388090020522710e4549e6378760ed1669a23485b41d0f0514584541d8678da4ec5e883c8e91a384a78f2, 0x10d3d0178db0008810f45b8b22706b80091806647c908a82722bc5843c2b4000e29e6378760ed1669a2348539eca888424e4881b8792902a041d268210aa3694b90535eb0c6dc3c9681084e0001c40a679802024378760ed, 0x4792046f8009180664848f1ae2b5be43c8766190dbd4410825ec0df89e0c51e3fb1be000710de1671a5098db19efddfe10a1be000714f31bc3b0768b34d11a46d2762f441e4748d1c253c7927549c0d96497151eb1c49135, 0x81cf602b4598b48c904cf07c68551e4790780007148c03239647a230791e51e10a8fa0f00048c03239511a159352650d2298360f11b45e8dc0881e00092920d0a8e50010f21dc0f43638c0048c033242478d71be83a27831, 0x91c384790b9164938b8c025be3a8004678d4aec7380046519d5dc6a46a16df8a037b088e2a440138398004675771a80f22f90216c000290040486f0b38d216e4601992123c568d71be27071a0e0780f00048c03323c7283c, 0x7e51010d22390e15a2da1e07800279c6992e86a000cf1b441c7924e2e234c6980046b02a0ca271a28784e45b1a2000710290790d24901917604884c1d9e600859a688d28387349442b25e4c23548239c3e8ef80033c6d107, 0x446939018f27cc41cea80b23c48da80ea00125069c9730c855be0d300106c2b0031f119e73abb0ac0010a232970f6e73a050ac000148020240f24943483a0645dc931d4df21d98643634469a321cd19d098db0feaec6789c, 0x82eaec6b4e78ca3ac000561d6158000eb46a860738ea1f000c758001a6851194b886d05c750e741c86c2dbda83e8046b0eb1d60025c3d97e28610bc8a1d6001192141d5078750001c437859c694284eced4b8002f4c1dbd9, 0xac0015da378d92611b0fa00119e73abb1f2000090020520f02b0031a63d6410f712261a688ef0c5195be4d60fb2fdf920e09e39d06a2e09c3d400003905000488621ee0010d2419303d4000120040a41e0564283b83ec67, 0x39c0348b0750d2e307e0005686207b8008371b91c2369372650ac2f0323ad122298223d4004628cd112242201d60001e0290040482b0eb9283d60d8f90fa3bc7b8fa8dc8e11b4987fe8550242f7ac06514c668c511224220, 0x5202aca816b492935511084882594b8bf504b554e2c323849a5191955e9ac4a0c1640304000e276b3cc6f0ec1da2cd344691b49d8bd10791d2347094f1e49d5270365925c54786a58e2489a84510c114000e216672c6f0f7, 0x8d31b91c0f591526848c8c033188758c120458d070db1450442c4a84e290d480ab2a09341a2a22109102aa9720a6ed61b763663040047941a8f23e9020003891c0de1d83b459a688d2855124548223f22ca2a08a162540f2, 0x7e433c890004348da4d90f000aee3387d1f03be7946d8d83d5f92132012b640a0d21a0002b03c0520080941b1f21f4770f8182aee7946c1eafc8802318fd205069030008d91bc9b1ea0007141b1f23e2798de1d83b459a68, 0xb12a067a431e4a40559502d692526bf295a0d1511084881544b29741aa0961c811c128d35ac221642c000120520f02b10321a0087c87d1f03be3723821f22a4d0919180663111220411467bf295a8c106c8122a001098db, 0x41c84c6d85819e90c559507c80d02aa2820a6ee0805f8b116c7e03c00126d2087a8ea83508c7e03c3e23746545a40a0c87a0003888a9030ac0f014802024378760ed1669a234c8a93444848c8c8ba0643e8f891e3bc81045, 0xb12a1218f21565400aa490689102a8b917e69d9583c000008148562060f21b0011dc8383ec170f522a4d23942b1e4148001f286a4dc794828e63ac650b61e8001030ac0f014cf30040486f46921a45485a1a9368643d163, 0x8d480d1ac057e20d45d4811ba000148020252e21b0010063b9ee3d380d0150707d7e6f9436a1593488c2b46b8d48043d0008cf2e1ee43696806a34bcd2571681e0da20e3c9274020c03742b0001c49c65a0de1d82cd34469, 0x4d11a6073d846519c6ebcd207014144342571693883c1b49d8bd10791d2347094f1e42e45fa7549cccc1b2c951e3016389226a2188180046435814028001039ec2321bb19df2cd106b35a4092b43b0d06b028062fe481800, 0x902ff51da097f2150000297ca135f986d42b2143d8120f485081a238a88760340500b0746b49091e82002800052f9426bf30da1ec0907a428856429034471511946700a35a1a12b0543767580500038a5a3e51bc3b0768b3, 0x81cf62094924068760cc934100140007a052f9426bf30da1ed0a01242b21481a238a80147787d8ce1521a41d2560a86eceb00a000028ef0fb19c14be509afcc36a1590a1ec0907a42840d11c5443a35a4848f8bb17895854, 0x52839be18680d0142a4a40f40490a43c426fc9fba1a46503a0e8aa84688c1535c1ac805164549dd2306a21d20600233a2c8d71a9008540001e8148127e6f942686d0f685002b7c8790ecc321b94901a02bf242520415039, 0x9a23be6b07d44919e4c4974591ae35234216001ebca480d0141fb39148151f4be48b408a1422c4631b4818000f40a40101200a839be18694901a029e80a840d9c91b803001f541b8790bd1b8fc9d43e11d11100a00001005, 0x9250d21aa1b43a4a22a22322a0020741d44635904c5491923d0e90d0000143d02900404885a147c2436034050a88ca0e8d641323247a3a2160000290b004048c30ef6f81f633a2c9ce1fa2ec921ac434000297ae00a4a103, 0x924818060008ce619be22c9ce1fa2ec92122819f090b0003883d02902437859c6900af5c85bf309a45a4a07b27e8a66b4548b53447e10a9490f640bd67c8848028007ae851f0c3d22b015eebf906a83e409160010f486828, 0xfb2fc0620e7e6f949f86d934030000e21de1f65f8050f40a4090de1671a4060f7396835fa1c526442c83c8d1e49382c28f0ea4d1cd00c0012a486346216000028299a3358090020f43bc3e90b27f269f080c0180000648c, 0x388333b51bc3b0768b34d11a4790f44ea9382c14f06cb243504a1b4b1d36a7691d2354789226a218650c75d41a80043b87886c908008a83e01141223a00100a038dc4640046b8d48048b00000a0a4011869a23bdbe4d6, 0x80d2900287a024378760ed1669a234bf37ca36036bf29152690493f42b1520491022c4663141923a37090a0d1223f240c8c8b48c138c1b2121a8838da28616124a435202aca801506893551108488a5c5c8bf586cacd586d, 0x23a30c368001870649092d47522e478911860002a4192428347c3f425a8e888c8f1862451bc8a186002464921224b4000544022a915a037e84740020e4103291d49285e8248c0d800124249a39412fd0650001c40a406405, 0x87a1503d05e8370d10492d08123247a3a25c002140aa4623d5f912d000805018aa0f40001480c80b01a5207a00404836bf87eef8a5805442706e17c3c4628e87c0fc2233a83680005203202c069480143d0020241b5070d8, 0x8008a40c8f8b28c11544125e24e4606a0bc000710b33a2378762688d241c6d14312616124a90156540b5a4d5444204b36a9464dd35893001151158229031651f92018b3949b8008cf39c9793600136119a00458fcc97800, 0x7e81f42443f1f8014000128d22cc6f002052014064a480d01436bd707ef861e92e09a17a1440e12706e3692f9352650c802000389f9a377e52689f8dc8a88c085481126001f9a030bd06deb434452825f949a27f1509b22b, 0xfcd0d2378500fc060009320151b46e8d8aed1bbf300a0024ca414320080280c4351e4092401592564881900a002424870320480046d57600a06c1c03282d1148c90c1da23a1c018001f9be545286a2395187a0fd068ef, 0x4491500900089111d1482900126e3ca194831d40941d41a8465c0ee7b4f643e9160240023c8ac47321e460190240000280226c1f4770ef01804a4dc794328d906c260180010d2371b90360e42846c8a505a0d8eef9118012, 0x47efc8314f24791ba0ca2d0520024636303204800002018004268ae8fb1f80f23f0fa3bdfb8629e482e373638388b50e21a8c50388100c0000140646d25e049f993f43535a144d107e0300000502412d0d029153036140fc, 0x47307506c3611a854560008fb1f91fbf28f13c86782985024c000020251e436c1d81c8e50e0ae0da0007147993400814a0d9703b846bd30761f55110820c97233c171f21b897a3912b22e3490a89111d1106d0011f63f211, 0x371008021592051ea302004bc8b0d40fa88877447439076488fc0604dc0000c9340080906d096114498ac9031e11ea122004bc8109300040a1ec3b42a4080004b20485454c1c122066489020010da1709103324c81000, 0x9ad3465245409af95f9802918d8c182227c91691182a00646e408fc4250f4498000040324d0937e6f942693f9ad15268ca480d015f940326f231b18304451a46f06a8b43b08382a1b52042c23d4245421502087b0ed0a80c, 0x4283b83e9160ac4e40040580d29026be57e6009fe8464283b9e987d4464580c0562740020ec0e21a88c233e9444118004b84290751ca067fa4e40004d7cafcc0613f9ad15268ca480d014498ac7fa4ddf93e44524dc0013f, 0x8908515d8ee8ce1f49e0000040489d22381c850770a90761f5511088ce3e4372bb88e255110d68cc4e8004542603390a0d683a4e80000c004f949bc94273231b1a1d4451522d22326e00026be527301a0293a4722da0e82a, 0x250750e4588ae89d154970ec12e790d38504f0000020244e89e2232611622ba1444e8aa0e8761ac8810584b90e4e8000020252509d13c4464c0574588ae85113a2a83a1d86b2394413c905c819091b875a2d0560ac0040e, 0x9689048cd68b418a68a298004f80002b27400c9f40e89114d5da0d8db1c014a370520001593a0060080913c27a8707e0620d612df94978e089d06c4f9028fc9f000006008094588ae89d154970ec12c3109127a0009d002, 0xc4834a14812840023849793000c010124388e62a48119c50848cf21390a0a30000520ac9d00300404a0713e93125e3821841b204a10629e4246370ce4682fa05145000904014007e43bd1ea120fb06873a3428400207003, 0x42b152142249e40b04f00092812c018020250743113727b1204f2bb1df19c3e89e00000e4a0fc27a4f40049409600d1213e8a83f09b8000040309b8120564e80182928a50825a248a88707e41d01800001c9892f1c0a341d, 0x83a18906bd67e52051fa3d09d24d1104e0008e49b93d26e0009ec0e1224f40009193e5e88397d1e44053e8581220010e2278a83384889c87b0a10b2bb8141849e8008a687113c5726e00001c940040482589e12303a1e21c, 0x20f2341297d1e4a753e8584fe034349ce116034000ee0fa3e61009e0000080904e00804c270001c435a4fca02f441e468252fa3c94ea7d0b09fc9d8133b47606a813001074312140080100000202400c4f49892f1c120937, 0x404a074278788722a06d42a8921402c9e422c0049a9328dd1b46e0da0000609e09c008090910c4f5834abb8cf1b23687d1ea3be4d06d7e52b4561009021a4000121231980ca2292312110c5801a1a4000e21f927e5017a]
private def sub_c_0_4 : List Nat := [0x7e4f91148fc00125036a141ac001f28d584e1182300081d075f2bf3472871fec5440c4fe524051481b423046001231b1a1d445359eb4d19483540000c0040482706983a22c6ac794721a400002024004570914390386a800, 0x122835fe8697ad032521ff26d39e4a2374292689b800902f95f9a294441ee49a1447b1e03480000403034bf37ca1340d0d508c24506c811ad03236a294441ee3321425f268060007cafcc6b13f1b9359184d11f92906b000, 0x80604d26ef95f993d9710d8018ee7b8f4c3ea1a42b39e4d2230ac0605b13d0004ddf9a0d27b2509f21427a0024d4994348dd0ca3684a4f8003e526c4f47c2220d210db193d0004fc9b4548b40889e8007cafcc0d0d5, 0x2168f483c321e48742c48c90c4048c00026e5182b3e57e64fe6b4549a32920283f1f88548c43681280d0680d25f2062d23d44432a31118000f950a232970f4e034054464582b01816c158003f39281ec9fa1a9ac0fe68946, 0x482049068919031e5fa48603324d200681f039c0f2037e24f4000ee13c1f45485b4351d49b8001c4030013f37ca1349b93d28c1588c49a93286914a192a20fd06cd11df205fecd60fa1221fc69166378069cb38a3dc99452, 0x7e29a0760584692a1218f25202aca84892d60d124a4d5444215f85512c8f4829c05051e0704a344c33135b797c8ca8588b100000a4d4994824dc9e9370004f63e85b1f04f4000f893e5e88397d1e43c53e8581f00024d499, 0x97000c4f23215319c7385b076aed1aaa2210fc43711612af687521b1d4000011371630d87709e0fa2a6338e70b68555dc9b8eb1ad1a0b1000388094f31223e2338e70b6aee3ec6b41b2063cbf4096ed501c6916637822be3, 0x5202aca816b06892526aa22101544b105380a08704a36f234e06c1c44882d114d67ad3450cc000ca0024a0d342b0f069800018460588ea0002c4752141f1252338e70b6aed1ac7d92efc506a037cc0362a4404482c4000b1, 0x1e4a405595041659c1a24949aa88842bf0ab000e029719233161b3037e34c000128ce39c7c85b5771d5f8a0322cf61ef86502688e2a44087e339110e686a194000e28ceaee79c940caed6348b31bc115340ec0b12a1218f2, 0x38a4a04b08a378760ed1669a2348582a02ad5f9085452a14824d52eb0c2aa430687007924976a82cb38c937f001980cc192000710020243a8060650fa8c877c9492e12ddac69166378228d30809a0768ec0b12a21aa43, 0x865e883c8d04b24cbe94f1e4a752015849c9f564c192e239936921364344002b44bc3980020b46a39c0904092690068a3d4151890b2bb7aa89510c418a4270114571a20011a8e74652500904b08032649c351a2854908c9, 0x210938792902a041d24a4d0aa368590cc52e415952c338434c000ab50e3d0a78d100124e48819192000010121d403069a351ce1f5190ef7e08ae408c99309060020b1a30d4200430001002184000082d1a8e70243464fca0, 0x4808ae4080f0d08f41146916637a2a2681da3b04e4589e1031f22371a6b1d3682115608c31a751b4b45378364ec41e4694c51e2189a8630011a5270212a0084000e21a2afc698d30003886f0ec5323b459a682d51a679aa2, 0x24030200c90fa3bc218ea0d10d505cad45720407a3d0443f01602c0001f4778431d40300106893412d0a84587833e56bf24568f64086800010c7500c00486a1e2150c62b8114154533c22d868000388090404350f10ac86, 0x8d2160792491564214824d2d65415109650528d358c81daafd4bac34860d02a9c076a064b39bf860cc10a8cc81afc91222247b1522d4812142b80049b8ea8d0340000860080900c0fa1007782c8f322d15a0b95a0b000002, 0x9e726425bb58d22cc6f0454d03b47605895090c79290156540b58344929355110857e1544b29720a701412d5538b0e519261c048957a6b6f22506420a15d0d50ac3c2430ec5c91363e320000e219212c59a681bc3b022ca8, 0x932892204534380b0000e70b719d5dc6b0d11f4642347e245901bdf15006505c8615c2a0000e27e8f6233abb1f30d47a1188790310ac9a1508a6348b31bd100850a80008664d04b08a33c8c000806f810d0f400038864a40, 0x9352651ba298188650d43d0b6000163e57e63a80604380afe6688ef45f3583ec8127e2ea4d49946e8a6062194350f42180040701df0a0c1e810c000ea0180080904305919c7385b5771f6358681508e5fa2037e2f8d1a0be, 0x1d4030010430b72905746a4562e89fc9a9328a5eb2194350f4218008a808807c5a080889b18ba000f95f986827e4be2a4418ce08a2d4594542b80049a9328a51bc0c43286a1e86800010c163e57e63aa688ef9ac1f49fc6a, 0x4368760cc91480320003e527e4be6b4548cf34519022673168570007cafcc2dc940f64fd14cd68a916a6882280d0163546b40216c002328d51ac2dc817fa8b501bf90b60011946a16c8bc6ebf980e4582d800058135f2bf3, 0x1e8001ec2328ce16c6e9866f83d05b0351ba0020ac5a7cb2040c4524244ae1e8f4001055ec2328ce16df2bf39490147e2031bb2040c23d4240a2198dd00038a0ac5a16d1a4598de072754058c824e160989401ba0021e8a5, 0x389194670b6f95f9bd81ba88914b6302724e1aa404431647a4810308f6348b31bcfc8ed13b948618e29326f92d05e24e1e441c9190c692374000e246519c5b4691663781a9d501701501c192432d05e24e1e441c8f147, 0x230a888406e20c9704ac6949c3c88390c0167548f147018001511080dc255f2bf3902ff48610c0011a5270f220e432524051f8fa41423d44524c860001c4378990b338a4eced123218d24860008a93da33bcd5a61809c118, 0x58001f280c8f4008160434470390a0ee0341f49cc170580022a13042907409c8c6c6874218001c4f942d8564643751191820c970860b601675634a4e1e441c8f147058000710020183a8163e509a10c2d8ae9288c86ea23, 0x51509fc749d32683422900a11a0622b9ce014003e57e60b22a13f9348a4064748f40149f22b87e014004b886cf700d21a42b268268007cafcc0647a0592500187b27e8a66b4548b534406ca47ac24c1c41d0b608919c67, 0xb7268342299cf0302b0008cf0f10aa3386b39d1140c0b6000163e57e60323d01d0ad1d09f8560011fe6b4d19483f10943b87a854920560003881549f9405e883c8d04a5f47929d4fa1613f81d03a001f982c09af940647a, 0x7e6f941604d00a158498ae27f3a64d4994348661e8050011ea2d45989c88910c9515c001f984d7ca3544993f07116a2ca2244324c498009d326a0aa29126001f982c09a158068560000b1f2bf30191e8010561aa1190e022, 0x1260007386546a1940014509c24c000050052502b0931620ac2b0000561381580081c8c87386546a24c0000200a0300902c1929023d4749352664324103321c52a1a13d3a6070a80c6158004948f404d1cc7405800006002, 0x40140900c8f4158498dd2190740820d1583ba4587d8ce3e55dc478908882b000018008028120ac24c6ec7a1623a85410c0008ac2000f1d40023d0384731e629a241ba000010050240323d093162195158409011fc64a3d, 0x472100164798ce8915dc401ba0002b00200a0480647a1590751c82c9011fe3c90047a22d5d90242422c000121582450e4b87a62b00047a19218849c808fe8f4560001c48365c3d30d80ed5110820c9703710a12b1a449800, 0x57718e0e23042627a138910180000100c00a0482b08b0ca0ac270ac0524ea0e94207089002800116008028120191e8588654561024047f1928f4328000ac008028120191e8458b11ba3245422b9011fd1e88b0011e81c21c, 0xad0f006000004048060291230390e45400a84d0737c876619f123909c15a3c21a43326c2b000004048060291230380993c928158000ce138138000ce1440ac0000586c27854a0e0520000101200b1e91cc808fe8f88023d, 0xc40a43b3d67c87a11f0a98cc03518c470180000606283a324028024420a51146657719e3687d4623b87e3f29163e90a0290000320e8028b116c5600d0520a400002024014060291230390e4540571622ba2a0ed3ca1420e, 0x4168f9f2076000388060059710d8008ee13c2a41dc960fa84d5110820c972338e70dc02ceaabb12b1ae34a4e1e441c6d11e19e0a5f9234432159ed06500083a3d2139008ad17c6b7e28042b0005693741480000a0080641d, 0x80900512232445a2113c28815c7a1508351ec7f1160023d48041a2a0004588b6034510008a91640689e0000307c4675763e4010121220140340c01a1da0e2138a48363d4bf1defc10a48b4352688904b11600002802, 0x22412e4a2230f20180048b90e8d481000080870030060012003288b018008090b10ecf92294358388150e04087e3740000c004048588408ceaee06c1c4442c400065116030028021930d5108194450c20b45873208a338b1, 0x82480c273d48b68a83f80000c016400dd41cdf0c30651164861e00c004326182404420660c902434fca3c11241412df44944461fe2d84e0f200002c801ba839be1860ca22c90c3c018008090768a401864a408324090d478, 0x4344080c876860885110560f31622dbd50d686511c9b0ac000710de1671a43c90a8a91602707900116e2c89c0f20008b0567c68982b0000ca22c06002024016400dd41c0183c8408ce39d5d87f4391522004e00c00090be6, 0x8190f11087993f280bd10791a094be94f1e4a74ac24e4fab24b88e64da6c82b0000040491c8c9480031158e700a159f920b2041fc890cf8e61142b0000972524d0b60fe0000622b1ce8be33abb0040491c8c948019445805, 0x404802a0e6f90f0909867c4fddf820b0f2325204192048bd0d3f522480c25bd893488c3f8007c41010e0e77b08bd01bf50f20003288b0180080923945719d5d85686b0343b2220ac0000622b1f20080923919219445856, 0xa0191f0651160302b0c986a9011ea1387883a3d22b8ce39d5da2f2051ad0ac718e48d02b0000ca22c060020241011c87997e3bc2b0000ca22c060020240182b47a0fe2c43b4358381015dc6700c000030568f41944580c, 0x7b0fd11385600125e43bf10263280600000a0080900c0ca22c0323e0ac1d8204671ceaee35c1c4270f1070380591fc2721547a8fe204884388d1f33f1406018000560040140323e0ca22c64c3547a84e3fc3c41c1d800002, 0x8d2379341580b0938768da1a30083027620f23a468e158e1fc4913510c3005bae40c0000bca8f0fe001e6cb49ec2f1511080dc2563482149c5402a9af34e6d5bd8790008d5fa2064070143b00080ef8106065001015f1a06, 0x7aef861ec1c40c1c518c0680b0c50dc270801501c02c8fe8911ec8890e858060000040151f36300c84e1e20e8f40e01647f42a8f51f80c0ac195034060c044613a31018000714b408119c3b46a79a1e43788112a0d93f950, 0xa2380100c123231b1a3e4742a00600000a00806480059231b1a3a0180000648000c0141620e6f8484c34a480d015fe07a0e30641600000c014013d77c281a521037c8fc87e0134442c24da41058000030050048f9b180c, 0x94901501bfc0c00001600c00a0091f05686a84d0743c0ac0000100547c0b00305607f07077a2c0fb19c2b0000040151f02c0180184721341cdf0c340680a1507c4664628b211056000030028029011fd1f23d9260b000006, 0x8190fd0500d80ef7a0ea1b406f7438800058014301861dedf03ea0e8cf07116060000180064930ac0b00300511c00a5240680af902a2210fa278511491f885245860000008064934801581600600b0761aa0e6f8484c3419, 0xa8ea4600247c030034a480d015fb8544721f5158ee83a8341600000c0140108e0180b02b06047524438ca47c888910bd714483a1800c0000300282c0c08ea4885600c238011861dedf03ea0e8cef5d162228d539df2452, 0x1f119918a2c8da1d80043541c84e1e07100083515c1d0c00000102c6c6030029861dedf03ecbf41c8e452856000030030050048ea4602c97061877b7c0fb2fd07467472835eba2c83af861ea228d539e06203436f7416000, 0x21455a20039000388010050591e8062396c68f8034a47c8888378817d42553fc691bc0e485056000030030050040b1b185680d0142a07d1dc1d91c891080f8a0721c058000028060ad01a028540fa3ba5202c018181fb871, 0x970f4c1647a034075ee0050de205f7c5b12a072348de2a01602b0000591e8060050048e5b1a3e0722a0774170fa0e4000e20040b23d00c472d8e460060ac61a688ef6f93583ea1d20919c37bd74fe2565a4691bc0e4a824e, 0x41b0743000600529203405148f907e11644525645a401e81d8000e206a2564fca02f441e468252fa3c94ea7d0b09fc059313aa6c01a8000591e8060060052e21b0ee7b8f4c0d40680a1f40e9168ce158570790ac00006006, 0x12a7a110a2a8d25424ac918149389087d0ec000ab4b40fa0001c80c0591e82b20d83af600303580a80c010ae0ec32052c154441d8000060180b23d03580c0e42b06080a45a33a0d00a1d9098798781d8000390180b23d056, 0x180e41647a0ac18233a0d00c1f5511080dc2563492a49c410a809c0001d80602c8f41590680600a009be43c30c076523ea3d0888458000180e41647a0ac18233a0d83a018028027b00d65240680a459018760de205ebc5b, 0xc119c0309c1480284a86f0f288a2680a0003883b00c0720b23d0560c001a348b31bc2ac85058230029f548606a8560200a0001d8060390591e82b0608ce83403005544420370958d24a9270792a0204520000040151f076, 0xec0301c82c8f4158300060de206200954ff1a46f10a116000710760180e41647a0ac1800300211602a7389c4441bc40c4012a9fe348de214028000760180e41647a0ac1800340c87e0744e0000040151f00c0720b23d056, 0x180e41647a0ac18233a0d00d1508c0795444221e06e054254458000040301647a92a9001c85641b0743046a9ce8bc8109c1168a42dc544491c64d2350b60003b00c0720b23d0560c08340300203a16e4a49a44616c000e2, 0x4000710760180b23d05641a0180100a92a0743788112a9fe348de054429f503580ef810500a0000282d80c0591e8014950ec0e42b0608ce834030051160761e0799ad346521e8442ce62622347b22c7e01d0000282d876, 0x10688c590378f0ca5b70a17ed1dd0610e24a90465b1a0180013212c0140027996300c7ddb7006001360f00060013ce3d1630c85c441cd19acb4e7b30200a0000100500c0301647a0721590680a7ae295f0a2247c0d5f24a4, 0x1fce704d83d5ba074004da9b0098130009e71e8b1a87376415511084b04183749c9424cc5325e12b2bd5fc692949d52188752092526a975aaa7161aaf066250169d65043cd35ac20193466b1af9ecdd80e80024d3cdf83f7, 0x4b1271511080dc25634a4e48621d3394a20c4cd2f0a652053250a4449aa5d6acf38f458c829bb0bf35a688411060de2a3764e316a52a5c39c02961a9c55e0cd410f34d60196b249128074063b318c8fc1332977696859072, 0x48621d3394a20c4cd2f0a652053250a4449aa5d6acf38f458c829bb0bf35a688411060de2a3764e316a52a5c39c02961a9c55e0cd410f300cb592481d3aeecc1325a1fc5103e3291641c9f239c47e26dddadd07a07400287, 0x4cf1e8b1cf320a6ec2fc546ec9c62d4a552053250a5c39d35a689064bc29a4e14a26691126a97586b554e2af066a0879a6b00cb582088306e075fa85004eed1fb3aa07a2847f89b5ba074002874b1271511080dc25634a4e, 0x6ec02938c5a39d2941001d04c0dc418276523183e0c47eee952e89b1ed33d6c03d1121cc5ab4a87a3905a3b177671816bf5014000590997c8f59fb2124270f4138009b06ecd1b6e04c00143a58544420370958d293921887, 0x1ecb600d83d62c831fb3d50a42d16fad71a034a1e01d0011e8b1cf320a6ec2fcd69a315143a5820c9785349c544420370958d2939218874ce52899a902992852224d52eb0d6aa9c55e0cd410f34d6498032d64922512e001, 0x9e6414dd85f8a8a1d511080dc25634a4e486a40a625893821d3394a002418531334bd2852224d52eb0c051b38b4080741729ad3456aa9c55e0cd410f34d649924894296984032d604c0dc138836523183e0c47eee952e89b, 0x217e6b4549a2028b91b31d1168e702003a10441837018ca67a0b20e4975f23d67383f90989b5bb0f40da1b17044d8e0060011e8208e812aa41269262c63183e0c4142031fbb104bafd80d8fe418f8da71d70180023d163, 0x11f63f3f803c02800005544420370958d2085270062a01540280050e9608325e14d271511080dc25634a4e48621d3394a266a40a64a14889354bac35aaa71578335043cd35926492250a5a618f46ec828065ac97279963, 0x40000014c28f40326b4d17e001e624c603a83a3ec7e7f0078060009b13200e80000519e3d00c0360ad0737c30d01a029160180026046a8d71f63f22d0360023d2bb4581e5fc37c30c030004678f40291600580d0148b00a, 0x83939e464c304cf74138207c22450a48680889010000918818104914448f9053e404000203bde04086d1140c04e000051866f919e3d22c0fd23273c6a01907268cd60560042a40740c08101a2283b11c0682600123249206, 0x97a0150746704009d160090108520e0910540b00045404d24a4322226d0fc150007c43be5e8088f5151f0a0686a09a494914451251f23d8fc09c004d840e8751d3e504c0000100a9a3358c337c01930a338018f40ad1607e, 0x6f92f633808984026624c606a0dc1c8271228501541c25f33a4300800133266839001362650370013626483500000898454980834303e14720d64640543a82647833001016032010f42a9288f805a00000c7a30c3be5337c, 0x57e085272680dc3c9481504929342a8962526bd4126e24c3340308c98083515c3d8501e15d8bf8d818636bd61844710d8b8226c78030008a833829c6949c5402a8217c401877c7d8fd2f40f006000008980338f4f88c30ef, 0x8328f11dc359220980480042283e1e80800000a2a0060111e9f11861dedf25ea0e8ce06c3c806000008031308a930106a2b0c013a0723991887647c90478881f1a0941101c040001c400a2a4f6260020670538d22cd51108, 0x41124c1980007e3e0104624588c63682a00084d0723a47d0bc100000040063d0068ce030054d19ac0823ec7e0368fc0f12f7e72507e0087ba831ef00942809a4d22946f030048009352650c8260000224a0060d088e0722f, 0x98807663007000005f100d8f501a02ca407f3a82a3f73d01e91502a8140f42080080b0190403d01b3a904c939228e81e80080b019041214a283904c359228e81e800002f8806c7a00a026034059480b41fcea7ee0a810209, 0x17629c6f8560000642248c438102070540000cdf147a83b0390e48c47524247b63478fd5044067ec469fbcf285029c6f852000f880080d06716c208071f1120284f27ee0cc00448462aee36850000009f847a8cf30803b99, 0x544850743d43617c3205f0008b118c5f8db06d1d36386a1003200041d0721407e47d2321a0400be00038a3e4752482d800066fc1f147a00e1481123282c83a1e43b426099fbca40a81582048b43412c8905200083a1e012, 0x58f8800c7a00a02a02ca405afdc152510b68260c85f00a00016005948fddf147a00202816c057e00cd0a00d1f00a9fa0104120a8000331df29a5e80906600000c7a7c40cc290050130165225105afdc2da0983217c19800, 0x441480002a0a4839ccc0d82c8c41146d0540021e12142704e0b2200a40001505287848616a138628e81500041ce660b0610441480041924283a1ec0d4361901500005801403be20031ea02ca405a94504bf783217c05000, 0x163f47d9180c40c807000004163e200a01c0500d1f028a240419e4141fb8050000b0028077e0f881980a83a0891900f0140001600500efc1f147a0140a9fb8540a419207232080158050004468702b0640010360b4f2, 0x8fd1f60e8c986a0891923b01f22c0402c8b706490a159353c10d41501000004cbd1de01a3ec7e7f12b41502c8328450780809c152312bb9e4816214410448aa0a0080008bd16cf28dc0b00023c476324150001f02443100a, 0x4531262900d002000010058fd1f40381e7ca025fe80c8cf1e80d92f928fcd1f8270d10f511a0f81c07e293dd0504561aa220100000280197a3bdf13f895a01c05008080872070070012f477be200afe25680100e0282a3f0, 0x262500050008b511d0ea2e9230650400a000f95f9c940f65189fa297ad35a524d1012000bec692f4254a18080000147c00309a8c80380000200a6000500000a3d00100b1f63f23f00f19c0d81e25efcdf2c940120210a49a, 0x3e0021b01e7dd1690ec619221e5041198320780043644524a32cce43b10e2ca2a81512d1c0398c80dd0400c85206c0f00000531a6201b000004028029820080001d06a030000e2002f951fa109022d8598de3aa02c0503c, 0x8871662d4cb4420e6494ce03c000008087cafcd0a4b89483f09822380b018a8c3642a0680380a03c8600fa1d8871691146504f2040c2300791b86d07d20e9387900a000388008b61663781e1d50164c4a002700124642208, 0x3c024004d99b6c280f0007e601df2a1486d2e09815142b01a02ca44463f0054938cc8224781b0180dc0f0792012040f80a0003880080816c2cc6f1d501607c2c0f220e478a381f000388008b61bc02c599d52625000f800, 0x52ecad619ab02a00000bf300ef9426a0d9020406b00d8cb1503493f81926a43026434876193de4148f47e00a000004040097ca0290a01f0270da5c1302a2069fec8c96901511a0903123d0e8668b40f06d1071e493a0104a, 0x7ca01c0484d01483448bfd9032306b01543a0c647bf941201c000e201013448c8c00f35a2a09e9a20341fc0588e8267848f060888598de0d49c60da681da3b0839091b450c2c2494862ad4815002a0d0842a24889345f8b9, 0x250ac2780a000388040ce0a6a888406e49ca412695012ca08932440421549480a0122cd340f24932063ca24935264698cc24a9047e23f24031592009000024050cd014002500de1cc9bc050009403787326e01200000bf3, 0x2008f55dc928cc0640f00000e0280ac798a60604880d91915c0ca2091e028004362608700942b1528690ac9a030000008081c401d06a392602341dc8c20c9700c90a91f2422da3c43d13c0a80000201c6700941a8e61b08d, 0x7b613c0500000a0040381e4568341343611a24e242bb8db186360191eb22e4d21503c0011582604c00042c665768163682600001403c818f314c0f4369704c0110627b61b10aa1a934078000051923e05100d0c515d153e4, 0x8a88564d229435169ed81804418813800002388044549e68361b08d0772d0842a220c971272440dc3b4760e62143c84ac5a20e085481504e23692685552e414d3ac36e66cc1300000a0040380a03c33804a0d04d0da5c08d, 0x4548a6464780328fe47be341209c000e20111e62a4f304e1b01445a8b28a67807408a2cc6f2710b09a0768ec4863c855a902a12a01a10854491126855492a5c828b217eb0d941b304e000028180441881400000b0da6b4d1, 0x91e13d04c597c68780f00045311e292374611b80c00000a0087c21492930e62c8c02531c0cc8203b20d0ac1c5768de3681500001c0545404e0780ac798a60600680a0000140545400e09a40bf48f209c7c00d13c0422d091, 0x8a72051901803c189f9024200aec0c00000a00c9822346409223c668ca8881200000a00d1946e9708e1180fc0c481009bda91804a15a1b032f646a024000028038150064c111be68a72061b01391804a158190482a648031, 0x807c0200001401c0a80326088e5c4818a6f980c00402607a4601285606418c8f8ea8250bbd90080000280326088d194361921880206c0764215106e12a13e2d4598868855dc928cc0640200000a028038150064c111be6, 0x9ad1500ec5a9a2854114a48503f119900014000008050040111581f92930e62cc703a01df987b42b0a119a378da01c00005004004040e29872300222b81d0740901990523c35a3c4402cc6f44f2140180380000e0280a803, 0x1f801c0000501401e40804465076070134472300901991e0c42ea2015af8e142095773c9fe10003000002807902011f2bfd0148ca0ec0e02688e464540868741f03121afe405000004015f2bf300925261cc50f64fe63a29, 0x98a12e4601298e378228199040742c0e54863ca1ec1c06841d5da371a71b60d84c4243f005000004020020079020280c49400730e62c8c02531c0cc8203b20c7286b87b0706f0455768dc2c46d83690c7921206841c6984c, 0x920403c790140240d81d030240204285771b4802378f00600000500e0110ac9a4350d20d8400da06000007009230090190130d61a0bb01200240c8c0320c647c9000efd104be344087a29c590120240000201125001cc3, 0x8f32040200a01206c0e81803c8564d21a04810036c270120000280100e0120e8c90c60900000100a060048078f2fd24080403c100751ff1930d41123d088fa47e2218b0078000078f3204024285771b4802378f007800005, 0x80d016520fc424f5914c9a27f150500ba0441787500e91803800005012f9403c797e80100543c42a0624d1ff453291eb00a00000403c7900802a1e21501211a0d86d03000003c799020110d4789348490ac3b01400002807, 0x20207100400e8ae0700993f280bd10791a0947929d4fa9fc85009000014008081c401003a2b81c2cc6f10a012000038049031e404be501403a140681b88ce369001eb1e00380000a0040200a87a025f28078f2fd2409ff, 0x4aead00b0810640d967a7f4d0968bea435592b964a6d9569ee58ad104a9384f82e7ae619be4b43910085badf0e0e744500900099003807000a50a40070000140080400e8ae0ec0e473230048067cb15c0ca2091e01000005, 0x53a9f53f90a014000008081c42cc6f10a014000028011c40222a1308ae1811023991f2300c9047ae1bdf503600e9fc4a98601296950a9a4d0378a837c29e1fc768ec49c160ba2c9804368782c74ed2389a88623e2dc04800, 0x1c2cc6f1d50160587915020e2048f0509e40a5f93e4450024000050100040222b0130390688d01c37a2da4e0b00edf781a0380580000812b27c379070763c92700e000024050090003880400101527e5017a20f234128f2, 0x19c038000050028ac048060150390688d86d2d02102601c000028040028ac048060150390680303e2365c04d035292022137c926df922848311a2c8b021e875114659188e40580000a004020e24560260745b8908361b08d, 0x20e3c93e8e612a5614c8f049d2827997119d3d22a02f8ff2005044e200aee372300164521380b00001a3fc80200aee3723001a2b01dc1b15202c00059514028000594c60240000100a8ac048060150380580e00c0001300e, 0x7ef9a21c5a89cfb1160202220380000600801405cd69a329202c5411c9440740e8b513a2c928406ce41e85f464fc87e49b4500380000500c0122a4d69a29460282283a87104c8c91e8e851c8047c0380000800a0180249f, 0xc010044a093e41c7927d1cc254ac2991e00385ecf649cb4c4047f9001600588e1e24002484811e15d1f0d58cc4040b0000100140300401623a4f9071e49f4730952b0a647805849c026504d68a93460340501c0347889e, 0x23c94e94100e0686ca520dc045572ab1046654f9b00280440049e1fa068000042a70085bae30300000200800c00a4f9071e49393e8e612a5614c8f001d3da500bd5a62000588e9d28900b3f442930e41c8c43a05800005, 0x1cc9d2720f058e02c074f617ab4c4047f90031833ae702c4521e0187c20456e8e91f6068ff900850124048000023c812a9d00f0140a29f2a4208cf88455caad308513f21dd760986daf0a5a81a5ea068002b42ea06800004, 0x1da2cd3416305636e2a05895008c112902a0421510218b49342a9053769c54bb765866cc058001c402059a681e09106880a000388040060080144ac9f22e166500090149d8bd10791a094a78f253a5612727d0b00d946a99, 0x23413809038022000030048ff2008a4278508c40700000c014710080093cc0480a1bc3b0768b34d002e400a02cb3d8299085449381086e1e4a40a810749a1546d29735e41561b7637a02c00005008388044f30120286f0ec, 0xb48f86ac350800600000600a0123fc802287fe0e91a40c3540b00000c01005c1d81c0464002b8a88724623a07438c3f2bb0c31040880000802e0741d0220ae2a21c9188e81d0e30fcaed18c6d022000030040170763f80e, 0xa17e0c81a0000187100800a010048de1561600c0da91aa3c769079c89d40388e5a735a2a4d180d0165201405a40d4f88255c06a074280b88b220814000014030040128c85d12e0340000300400a23804c7f9004500b00e, 0x30000710080080246f0ec1da2cd340ab1a29d42c0f058e0d86d27620f23a46a8f1244d443018028078404f64e33580e4d17c92900a00017a2fe6b01c9a2f925201e000014030048a823a6b4d105b0142da0903407000004, 0x8513d8d7a0645923030c6d4742206148f12e825103e3062df44eb7270a0680c00093c7c80d00000c0140208e01301a02ca42061e80c23225c0702d81a412060004a47c8fc87e2229362c12081c00001004c2821a8b096c6d, 0x20e1546d2975860623fc8002c0388a16537a31a520a07ad3d8d78bf65c038000e201001002801028a888424e1e441c6d0091bc3b14806e49a5ac59a684925404b282946b0823a6b1c015410a442c66ec0c4d13ff35a0ec0e]
private def sub_c_0_5 : List Nat := [0x10010049651bc3b0768b34d04215124e0421b8792902a0934838551b46bd4bb2e5866f40c0001c402059a681bd2386d1430b0924790140003880400400c014048de1d83b459a680284215124e488084370f252054124a4d, 0x83286504c9b83a8c80700000c0100708e8ff2000b1149490f1eb01723509d1ea3e4628c23181600001802c800120280a0a002e05c000e2008014048b33a23780ba719683185f818804b4c11ae315e268aa88971a05c000e2, 0x1cfd1f321401b25261c5444923241a1d0220000880e01c0000300401cf61fa3e102c84e1e06541d1fd1fbe37e289c0700000c012403fc41d291be18602c0000280401c0590737c8784861d98642701a02ca40f4fc87e11b, 0x47e61a0dc7f6f88c43f01e00000a4a4c344923241a1d0340000280400c2380701607f290f4339429014088f802024504c8c91e8751d44e02e00071008022038048b33963787b9c526442c838f20b04d03ab8802c00003002, 0x80180280e11c3e006c540348500f09103e0680000403e8751f49203e00003004917199122318e91b51601f0000140200611c03806c54034850088f8918875b1c8f03d22e454658cc8dc0f00000c011102097a8f8e02a10, 0x2205c07091413232478190220000301a01c05c0a80b02007c06c540200000200601c05c0ac808f00ae2a09e01b14914a28936068000060020100700911c0440b40680b2901f9e86728500b81a9000710711d1b030c0b800, 0x200000300402e03804815034040488119180480cc8f9200590f3d47c68411fc1b8fe8c460c1c01c0000200601c0580801112205e4601991e034048140140686300b13d146234f60a68c00c44717e0580000d440f9c06800, 0x8960580000602e02c074b8020f6e7946e0c400e1d41c87206505c8c83604dfa2097c683e3fc770228da3c016000020020090280286316501d0d80bcf31bc36d070580461b0a8021164154dd905652044000060090da4b0a9, 0x560462cc5a8f08a51449b0060000200602e02c074b8020f6c314f20070d80b2200130700cc8c0362f80602b06f1fe404cb2000580000400c03a1b01701283a5a44e0840240000400c03a1b017012059074b48ff2002123f, 0x41c0de3fc80996401190408e83250aa3d9172480c80900005c0180300002c074b8260041edcf20c405801c8f838870048030000100301602e02c074b8020f6e7946e0c44c001c3603282e4641b03604d0e23801917c1bccb, 0x4500c63b80d000010030099180640900e83b1943146686eaed188158d91e07a80e000018020050132300c81201d2585d81d4640440700000531e6281100001615c341f00380048c91e064058000040100280698606c0e80c, 0x605807009918064058120a084d1042b8ae05511c3c1ca05c0000600800c07009016049fa20901a14109a20836f8d18a2e888058000040060180480b01cfd104c8c033240090a79011e06fa0e6f90d8c30a201a87a293e3, 0x8014030099180480581914f2400701502cfd006a094270ae0d8f846235e223e345c0240000502a026460194640580881d02c00072a328cf1795d8160000180180401c0240948c03229c0b01790037d0701586c05400004, 0x103880200300c00402bf40122053fa680de2540a1501bc1606d48d0fe2481b2761d801d2d14f5923b483ac726a2192700a11c3e0ffbea80b290112033d116c078ea4548264640a91e4843304a18f2d2010b75ca00400003, 0x18020020020366181b03a031070378ff20265900002000030040020264600d91f241b180e900839be18680d0150400d00001001a138368c6370eb4700380000600800404a3a8ff2023a1004268fa0d9104611b806800, 0x1c400c06c8c00202440a7f4d01bc4a8142a03782c0da91a1fc490364ec3b003a5a29eb247690758e4d44324e0142390a40e83a88e2bbea44061a47b7c0cc12863cb48042dd7280e00001003002002024474c30268520e80d, 0x8018028091021bc1b0074fe2552d2681bc0500515029e3b47624e0b0b246d2c74ec41e4687f1244d4430010188ca61811918075070e58042dc5011f0020000300401a0380881d0188381bc7f90132c8000c00001003008, 0x1f04c00806c0448162dc1b818884010000040180080500e00c044c3464fd0ff84082d0d4110448af161f4a2a0040000080381a0240000700201401c8c016066160f882d0d4112208ae02000001006f5c0380000638804002, 0x8024030051ea0100000200b1b002800010004360010000100480700c0087d00a000010043f20080000100900f3c80400000c01004a31008000010058da0180000900eaec02800010008010000060240380500210064802, 0x300400402a200020000100701600800001008028098020000040141d002000030038ae00c00005014011118060000040140e00a0000500100885000800]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 2058 87 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
