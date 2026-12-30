import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true), (71, true), (43, true), (77, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 453408) = true := by decide
private def sub_pt_0 : List Nat := [0x1b0630007924b0006e14b0007904b, 0x4d0630002d063000630630004b063, 0x780630006c0630003c06300069063, 0x1001718b1000f18b000781630005a163, 0xc01b28b0c00f28b1c01718b1001b18b, 0x1400f48b1801738b1001738b1c03528b, 0x5d4710004d4710004947101401748b, 0x556710004d67100049671000416710, 0x4d871000498710005d671000596710, 0x4da710005d87100059871000558710, 0x55c710004dc7100049c710005da710, 0x560710004a07100049e710005dc710, 0x5e671000566710005a4710005e0710, 0x494810005aa710005e8710005a8710, 0x496810005d481000554810004d4810, 0x4988100059681000556810004d6810, 0x5d88100059881000558810004d8810, 0x5da8100055a810004da8100049a810, 0x49e8100055c810004dc8100049c810, 0x5e0810005a081000560810004a0810, 0x5a8810005e681000566810005a4810, 0x5d491000494910005aa810005e8810, 0x5d6910005969100049691000416910, 0x39a910005d89100059891000498910, 0x5dc9100059c9100049c910005da910, 0x5e0910004a0910005de9100049e910, 0x5a8910005e691000566910005a4910, 0x55aa100049aa10005aa910005e8910, 0x5dea100055ea100049ea10005daa10, 0x55cb100049cb10005e6a10005a4a10, 0x560b10004a0b10005dcb100059cb10, 0x5e6b10005a4b10005e0b10005a0b10, 0x5dec100059ec100055ec10005aab10, 0x5e0c10005a0c1000560c10004a0c10, 0x5aac10005e8c10005e6c10005a4c10, 0x5e0d10005dcd100055cd100049cd10, 0x49ee10005aad10005e6d10005a4d10, 0x5aae10005e8e10005e6e10005a4e10, 0x5a5010005aaf10005e6f10005a4f10, 0x5e931000569310005ab010005e7010, 0x5146180049461800454618005ab410, 0x458618005966180045661800554618, 0x45c6180049a6180045a61800498618, 0x5a4618005e2618004606180045e618, 0x5a8618005686180056661800526618, 0x594818004d481800454818005aa618, 0x558818004588180059681800456818, 0x45c8180059a8180045a81800598818, 0x5e2818004608180055e8180045e818, 0x5688180056681800526818005a4818, 0x49491800454918005aa818005a8818, 0x5d49180059491800554918004d4918, 0x458918005d69180059691800456918, 0x5d891800598918004d891800498918, 0x49c9180045c9180059a918004da918, 0x4de918005dc9180059c918004dc918, 0x5a0918004e0918004609180059e918, 0x56691800526918005a4918005e2918, 0x5e8918005a891800568918005e6918, 0x5daa180059aa18004daa18005aa918, 0x5e2a18005dea180059ea18004dea18, 0x5e6a1800566a1800526a18005a4a18, 0x5aaa18005e8a18005a8a1800568a18, 0x59cb180055cb18004dcb180045cb18, 0x5e2b18005a0b18004e0b1800460b18, 0x5a8b18005e6b1800566b18005a4b18, 0x5dec18004dec180045ec18005aab18, 0x5a4c18005e2c18005a0c1800460c18, 0x5a8c18005e6c1800566c1800526c18, 0x4dcd180045cd18005aac18005e8c18, 0x5e6d1800566d18005a4d18005e2d18, 0x45ee18005aad18005e8d18005a8d18, 0x5a4e18005e2e180055ee18004dee18, 0x5aae18005a8e18005e6e1800566e18, 0x5e6f1800566f18005a4f18005e2f18, 0x567018005a5018005e3018005aaf18, 0x569318005ab018005a9018005e7018, 0x49452000454520005ab418005e9318, 0x516520004965200045652000514520, 0x45a520005185200049852000458520, 0x51c5200049c5200045c5200049a520, 0x4a0520004605200045e5200055c520, 0x5685200056652000526520005a4520, 0x49472000454720005aa520005a8520, 0x4967200045672000594720004d4720, 0x4987200045872000596720004d6720, 0x4da7200045a72000598720004d8720, 0x49e7200049c7200045c7200059a720, 0x5e2720004a0720004607200059e720, 0x5e67200056672000526720005a4720, 0x5aa720005e8720005a872000568720, 0x594920004d49200049492000454920, 0x596920004d692000456920005d4920, 0x4d89200049892000458920005d6920, 0x4da9200045a920005d892000598920, 0x4dc9200049c9200045c9200059a920, 0x4609200059e920004de9200059c920, 0x5a4920005e2920005a0920004e0920, 0x568920005e69200056692000526920, 0x45aa20005aa920005e8920005a8920, 0x5daa200059aa20004daa200049aa20, 0x59ea20004dea200049ea200045ea20, 0x526a20005a4a20005e2a20005dea20, 0x5e8a20005a8a20005e6a2000566a20, 0x59cb200049cb200045cb20005aaa20, 0x5a0b20004e0b20004a0b2000460b20, 0x566b2000526b20005a4b20005e2b20, 0x5aab20005e8b20005a8b20005e6b20, 0x4a0c2000460c200049ec200045ec20, 0x5e2c20005a0c2000520c20004e0c20, 0x5e6c2000566c2000526c20005a4c20, 0x45cd20005aac20005e8c20005a8c20, 0x5e2d2000460d200059cd200049cd20, 0x5e6d2000566d2000526d20005a4d20, 0x5e2e200045ee20005aad20005a8d20, 0x5e6e2000566e2000526e20005a4e20, 0x5a4f20005e2f20005aae20005a8e20, 0x5a5020005e3020005aaf20005e6f20, 0x5a9020005e70200056702000527020, 0x5ab420005e932000569320005ab020, 0x456628005546280049462800454628, 0x45a628005586280049862800458628, 0x55c6280049c6280045c6280049a628, 0x5a4628004606280049e6280045e628, 0x5a8628005686280056662800526628, 0x5148280049482800454828005aa628, 0x498828004588280051682800456828, 0x45c8280049a8280045a82800518828, 0x4a0828004608280045e8280051c828, 0x5688280056682800526828005a4828, 0x49aa280045aa28005aa828005a8828, 0x49ea280045ea280055aa280051aa28, 0x55cb280049cb280045cb28005a4a28, 0x568b28005a4b28004a0b2800460b28, 0x460c280055ec280049ec280045ec28, 0x49cd280045cd2800520c28004a0c28, 0x5ab4280056932800568e2800520d28, 0x5d4730004d47300049473000454730, 0x458730005d67300049673000456730, 0x49a7300045a730004d873000498730, 0x49e7300045e7300049c7300045c730, 0x5a4730005e2730004a073000460730, 0x568730005e67300056673000526730, 0x45aa30005aa730005e8730005a8730, 0x49ea30005daa300055aa300049aa30, 0x566a30005a4a30005e2a30005dea30, 0x55cb300049cb300045cb3000568a30, 0x5a4b30005e2b30004a0b3000460b30, 0x5dec300049ec300045ec3000568b30, 0x5a4c30005e2c3000520c3000460c30, 0x5e2d3000460d300049cd300045cd30, 0x5a4e30005e2e300045ee30005a4d30, 0x5e3030005a4f30005e2f3000568e30, 0x5ab430005e933000569330005a5030, 0x5daa38004daa380049aa380045aa38, 0x5e2a380055ea38004dea380049ea38, 0x5e6a3800566a3800526a38005a4a38, 0x45cb38005aaa38005e8a38005a8a38, 0x59cb380055cb38004dcb380049cb38, 0x5a0b3800560b38004a0b3800460b38, 0x566b3800526b38005a4b38005e2b38, 0x45ec38005aab38005a8b38005e6b38, 0x4a0c3800460c380059ec380049ec38, 0x5a4c38005e2c38005e0c3800560c38, 0x5a8c38005e6c3800566c3800526c38, 0x55cd380049cd380045cd38005aac38, 0x560d3800520d38004e0d3800460d38, 0x566d3800526d38005a4d38005e2d38, 0x5aad38005e8d38005a8d38005e6d38, 0x5e2e380055ee380049ee380045ee38, 0x5a8e38005e6e3800566e38005a4e38, 0x5a4f38005e2f38005aae38005e8e38, 0x5aaf38005e6f3800566f3800526f38, 0x56703800527038005a5038005e3038, 0x569338005ab038005a9038005e7038, 0x49aa400045aa40005ab438005e9338, 0x49ea400045ea40005daa400055aa40, 0x5e2a40005dea400055ea40004dea40, 0x5e6a4000566a4000526a40005a4a40, 0x5aaa40005e8a40005a8a4000568a40, 0x59cb400055cb40004dcb400045cb40, 0x5a4b40005e2b40005a0b4000460b40, 0x5a8b4000568b4000566b4000526b40, 0x49ec400045ec40005aab40005e8b40, 0x4a0c4000460c40005dec400059ec40, 0x526c40005a4c40005e2c40005e0c40, 0x5e8c40005a8c4000568c4000566c40, 0x59cd400049cd400045cd40005aac40, 0x5e2d4000560d40004a0d4000460d40, 0x5a8d4000566d4000526d40005a4d40, 0x5e2e400045ee40005aad40005e8d40, 0x5a8e4000568e4000566e40005a4e40, 0x5a4f40005e2f40005aae40005e8e40, 0x5e3040005aaf4000568f4000526f40, 0x5e90400056904000567040005a5040, 0x5ab440005e934000569340005ab040, 0x59aa48004daa480049aa480045aa48, 0x5dea480059ea480049ea48005daa48, 0x45cb48005e6a48005a4a48005e2a48, 0x5a0b4800460b480059cb480049cb48, 0x49ec48005e6b48005a4b48005e2b48, 0x460c48005dec480059ec48004dec48, 0x5a4c48005e2c48005a0c48004a0c48, 0x5a0d480059cd48004dcd48005e6c48, 0x5e2e48005e6d48005a4d48005e2d48, 0x5a4f48005e2f48005e6e48005a4e48, 0x5a5048005e3048005aaf48005e6f48, 0x5ab448005e934800569348005e7048, 0x566d5000526d50005a4d50005e2d50, 0x5e8d50005a8d5000568d50005e6d50, 0x526f50005a4f50005e2f50005aad50, 0x5a8f5000568f50005e6f5000566f50, 0x5e935000569350005aaf50005e8f50, 0x526e58005a4e58005e2e58005ab450, 0x5a8e5800568e58005e6e5800566e58, 0x5a5058005e3058005aae58005e8e58, 0x569058005e70580056705800527058, 0x569358005ab058005e9058005a9058, 0x5a4f60005e2f60005ab458005e9358, 0x568f60005e6f6000566f6000526f60, 0x5e3060005aaf60005e8f60005a8f60, 0x5e70600056706000527060005a5060, 0x5ab060005e9060005a906000569060, 0x5e2e68005ab460005e936000569360, 0x5e6e6800566e6800526e68005a4e68, 0x5aae68005e8e68005a8e6800568e68, 0x56706800527068005a5068005e3068, 0x5e9068005a906800569068005e7068, 0x5ab468005e936800569368005ab068, 0x566f7000526f70005a4f70005e2f70, 0x5e8f70005a8f7000568f70005e6f70, 0x5ab470005e937000569370005aaf70, 0x569380005ab478005e937800569378, 0xa10620109906201005ab480005e9380, 0xa146201099462010b1062010a906201, 0x99882010b9462010b1462010a946201, 0xb9882010b1882010a9882010a188201, 0xbd8c2010bd4c2010bd8a2010bd4a201, 0xac883010a48830109c883010b4e2201, 0x91ca3010bd883010bd483010bc88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbc8a3010a48a30109c8a3010b9ca301, 0xa48e30109c8e3010bd8a3010bd4a301, 0x9a0c4010920c4010bd643010b4ce301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbc8c4010ac8c4010a48c40109c8c401, 0x9c904010bd8c4010bd4c4010b4cc401, 0xbd504010b4d04010ac904010a490401, 0x9a4e5010924e5010bd644010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010bc8e5010a48e50109c8e501, 0xbc925010a4925010bd8e5010bd4e501, 0xbd645010bd925010bd525010b4d2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd506010b4d06010bc906010ac90601, 0xac926010a49260109c926010bd90601, 0xbd926010bd526010b4d26010bc92601, 0x9a507010925070108a507010bd64601, 0x9c907010b2507010aa507010a250701, 0xb4d07010bc907010ac907010a490701, 0xa49270109c527010bd907010bd50701, 0xb4e27010a4a270109ca27010ac92701, 0xbc928010ac928010a4928010bd64701, 0x9ca29010bd648010bd928010bd52801, 0xbd649010b4e29010aca29010a4a2901, 0x8288311072883110628831105a88311, 0x6b0831107ac831106ac8311062c8311, 0x83c83110838831107b4831107308311, 0x828a3110728a3110628a31105a8a311, 0x730a31106b0a31107aca311062ca311, 0x73143110a2d4311062d43110838a311, 0xa394311083943110ab143110a314311, 0x6b163110ac143110a4143110ab94311, 0xa3583110a3d63110a3563110a316311, 0xa41c3110a3da3110ab983110a398311, 0x728c4110628c41105a8c4110a41e311, 0x7acc41106acc411062cc4110828c411, 0x62d44110838c4110730c41106b0c411, 0xa314411073144110aad44110a2d4411, 0xac144110a394411083944110ab14411, 0xa3d641107b564110a31641106b16411, 0xa41e4110a41c4110a3984110a358411, 0x9b145110b2d451109ad4511062d4511, 0xb39451109b94511083945110b314511, 0x6b165110b4145110a41451109c14511, 0xb35651109b565110b31651109b16511, 0xb35851109b585110b3d651109bd6511, 0x62d461109c1c5110b39851109b98511, 0xb2d46110aad46110a2d461109ad4611, 0x83946110b31461109b1461107314611, 0xb41461109c146110b39461109b94611, 0x7b566110b31661109b1661106b16611, 0x9bd66110b3566110ab5661109b56611, 0x9b986110b35861109b586110b3d6611, 0x9bda6110b3986110ab986110a398611, 0xbad4419062d441909c1e61109c1c611, 0xbb94419083944190bb1441907314419, 0xbb164190931641906b164190bc14419, 0x93d64190bb564190935641907b56419, 0xbb58419093584190bbd641909bd6419, 0x941c4190bbda4190bb9841909398419, 0x5a8e5190bc1e4190941e4190bc1c419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0x9b145190bad4519062d45190838e519, 0x9b565190bb1651906b165190bb94519, 0xbb5851909b585190bbd65190bb56519, 0xbc1c51909bda5190bb9851909b98519, 0x73147190aad47190a2d4719062d4719, 0xa394719083947190ab147190a314719, 0xa31671906b167190a4147190ab94719, 0xab567190a35671907b567190ab16719, 0xab587190a3587190abd67190a3d6719, 0xabda7190a3da7190ab987190a398719, 0x629062105a906210a41e7190a41c719, 0x6ad0621062d06210829062107290621, 0x83906210731062106b1062107ad0621, 0x73146210aad4621062d4621083d0621, 0xab94621083946210ab1462109b14621, 0xab1662109b1662106b166210ac14621, 0xab5662109b5662107b566210bb16621, 0x9b986210ab5862109b586210abd6621, 0xac1c62109bda6210bb986210ab98621, 0xa2d4821062d48210ac1e6210bc1c621, 0x73148210bad48210b2d48210aad4821, 0xa394821083948210ab148210a314821, 0xb4148210ac148210a4148210ab94821, 0xb3168210ab168210a31682106b16821, 0xabd68210a3d68210a35682107b56821, 0xab588210a3588210bbd68210b3d6821, 0xa3da8210bb988210ab988210a398821, 0xbd9c8210bc1c8210a41c8210abda821, 0x72927290629272905a927290a41e821, 0x7312729062d27290a29272908292729, 0x73147290b2d4729062d472908392729, 0xbb947290b394729083947290b314729, 0xbb167290b3167290bc147290b414729, 0xbbd67290b3d67290bb567290b356729, 0xbb987290b3987290bb587290b358729, 0x62d49290bc1c7290b41c7290b3da729, 0x73149290b2d49290aad49290a2d4929, 0x83949290b3149290ab149290a314929, 0xac149290a4149290b3949290ab94929, 0xab1692909b1692906b169290b414929, 0xab9892909b989290ab589290abd6929, 0x5a928310ac1e9290ac1c9290b398929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x62d4831083d28310839283107b52831, 0x9b14831073148310bad483109ad4831, 0x9c148310bb9483109b9483108394831, 0x7b568310bb1683109b1683106b16831, 0x9b588310bbd683109bd68310bb56831, 0x9bda8310bb9883109b988310bb58831, 0x9c1e8310bc1c83109c1c8310bbda831, 0xb2d49310aad49310a2d4931062d4931, 0xab149310a31493109b1493107314931, 0xab949310a394931083949310b314931, 0x6b169310b4149310ac149310b394931, 0xabd69310ab5693107b569310ab16931, 0xa39893109b989310ab589310a358931, 0xabda93109bda9310b3989310ab98931, 0x629283905a928390ac1e9310ac1c931, 0x6ad2839062d28390829283907292839, 0x7b528390731283906b1283907ad2839, 0xb2d4839062d4839083d283908392839, 0xbb148390b314839073148390bad4839, 0xb4148390bb948390b39483908394839, 0xb3168390931683906b168390bc14839, 0xbb568390b35683907b568390bb16839, 0xbb588390b3588390bbd68390b3d6839, 0x9c988390bb988390b39883909398839, 0xbc1c8390b41c8390bbda8390ac98839, 0xa2d4939062d493909ca08390bc1e839, 0xab149390a314939073149390aad4939, 0xa4149390ab949390a39493908394939, 0xab169390a31693906b169390ac14939, 0xa3d69390ab569390a35693907b56939, 0xab989390a3989390ab589390a358939, 0xac1e9390a41e9390a41c9390a3da939, 0x73149410aad49410a2d4941062d4941, 0xab949410a3949410ab149410a314941, 0xab169410a3169410ac149410a414941, 0xa3589410a3d69410ab569410a356941, 0x390820ab989410a3989410ab58941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x6e0820006d8820006488200063882, 0x5a102000521020004a1020003a102, 0x539020004b9020006a10200062102, 0x6d90200064902000639020005b902, 0x532020004b2020003b2020006e102, 0x4ba020006b202000632020005b202, 0x64a0200063a020005ba0200053a02, 0x53b020004bb020006e2020006da02, 0x6db0200064b0200063b020005bb02, 0x4990a0004190a00064b820006e302, 0x6990a0006190a0005990a0005190a, 0x6c10a0005c10a0005410a0004c10a, 0x4298a0006e10a0006d90a0006490a, 0x6298a0005a98a0005298a0004a98a, 0x5b98a0005398a0004b98a0006a98a, 0x5c18a0005418a0004c18a0006398a, 0x6e18a0006d98a0006498a0006c18a, 0x4c28a00063a8a0005ba8a0004ba8a, 0x64a8a0006c28a0005c28a0005428a, 0x5438a0004c38a0006e28a0006da8a, 0x4b9920006dc0a00064b8a0005c38a, 0x4c192000639920005b99200053992, 0x649920006c1920005c19200054192, 0x5ba1200053a120006e1920006d992, 0x6c2120005c212000542120004c212, 0x4c3920006e2120006da1200064a12, 0x6dc1200064b920005c39200054392, 0x63a9a0005ba9a00053a9a0004ba9a, 0x6c29a0005c29a0005429a0004c29a, 0x4c39a0006e29a0006da9a00064a9a, 0x6dc1a00064b9a0005c39a0005439a, 0x6c3220005c322000543220004c322, 0x4c3a20006e3220006db2200064b22, 0x6dc2200064ba20005c3a2000543a2, 0x4c32a00063b2a0005bb2a00053b2a, 0x64b2a0006c32a0005c32a0005432a, 0x543aa0004c3aa0006e32a0006db2a, 0x4c3b20006dc2a00064baa0005c3aa, 0x6dc3200064bb20005c3b2000543b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x9cc000009b4000009a4000000f4, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xabc00000ab400000a8400000a74, 0xcd400000aec00000adc00000ac4, 0xe0c00000df400000de400000cdc, 0xe6c00000e5c00000e3c00000e24, 0xef400000e9400000e8400000e7c, 0xf4c00000f3400000f1c00000f04, 0xfac00000f9c00000f7c00000f64, 0x100400000ffc00000ff400000fbc, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x108c00001084000010740000105c, 0x10d4000010bc000010b4000010a4, 0x11240000111c0000110c000010e4, 0x11540000114c0000113c00001134, 0xee0000043d000001cd00001164, 0x26e0000015d0000023d000000f5]
private def sub_c_0_0 : List Nat := [0x1ab782702e0dc1f596cfd9702b676cd81400357706d5bac756800d5dc1b56eb0d5a00356f06d5fab800707e05ab7576ad001c1f816add5a00315695c53a58003556a78db4a800d29a574b39ed28003736e8009bab75804, 0xdc2003836aedc1b8000706d5db7f6f800e05b7b6f000e0f02b6eedd001c136e6dc001c1365f0a001c1f667090010961242667d09800708e0efa1e28e5d620035740ae0e2bc626afd6000381704e0efe9ea16430fb2f666af, 0x8143138a000e10f1789800e0fc1356eccda3b2f686b3d69c4800705db1c4400704dafc4000702815b5b87800e0fb5787000e0502b6a70d001c1f69f0c001c136970b001c17726e4001c1371ee3001c1e056e2dc4003816e1, 0xe3e000a49657cfc78006b0d6309b8a3fae37004c4149e3909f8d7190d7c74007050a3c7000705766f4c28f1b001c21db71a001c11dcf19001c141905181fc60007050d2620733aae2e003843e8e2c00383eae15fc5400707, 0x7fd025ea3fad61c753471fe43c6791723e348fc5041576277cc73f761cc41eff21001c21f7723001ac38a2053eb059f6a3fe44003843ed7da00358c26e41c7207f1847f07790800e0a1a790000d63098c41497cfc791fc1d, 0xd5db2a136c9d63c9cb22377b7ca000705e4bc9b63f27001c0b83f06d5dc135f6cbd7fb3366ec5d81b3b60ecfd85b1361f2600106a0dabde4a0038ac09e427d791724001c21fa722001ac358f12d75c875aeb9d6fc8400714, 0x84bb576c6d6dafb4000704e0fc17813b3e5459365f25d980c8c3c1c8108ecb43d97b200357707e0bc21d9bd37b68dc57f2575e0c9f3c1c57a0d11dbb080dca59f33f7e48291240e78459c9b3bee54001f2c0d413ca400702, 0xd9fb0b8bec3d95b1364ec5d8faf8006aee0fc211b8af838ebddf8344765a1d86d4001c15d73c4065b4c001f0470f1369000161c6f6df28e2ef67686d9db5b4400708e0fc17817047d0f1472eccda3b4a13ecbda1b4d9fed4, 0xe11c1df43c5da03978bc2484acfe12000d7fb035f800e05c2392964188efde5149d80003576ade05c1c57eb22c8311ea0c4001b4b5f6bf001c1f83704d5dc0b82ed3292ecc196d47b65935f6cbd7fb3366ec030fb3b60c08, 0x7cb035878557fe058f03b17502c4f8bab02c003577067b4ef91d0b27cceac0b0160001b47598d751b0c000340a7053610001da63ddf424001c22123eedb2595f7000da2eab5fc24d6309613717d820036cedae31b6e12800, 0xe528295e41516200356f02d5db04a4beed7e2c36cf1e2cbb6b8bedbd9431764f27d645911b8c47a8ed2126c2851b0c0b3ec828c3e06bf706c05c9b3a8758528f8bb01620038470677cf24a5817760fe0f9017000ed1ea2bd, 0x7da329056d3d8a003843eb7d60038a715e487c39120a3eb00362000d6309b84f0adb9b776f6dfdc1b87716e3dc9c2f8670de1dc3f88711e25c4f8a715e2db975aed9e2fc6213f191d2cfc35f1a771c911c0b016303de6f22, 0xe4015a13bb51d262c35ba7d9c003843b576a00389f23e2905b620b1d6309b8af1641508f66f1ce37c65dc14e0d6ef213988d9a00389f15e2dc738cf2340bc89f5a0a449b16001f5770281d60ec26a4db94bcd579b3400415, 0x1c21e53aa29bb34002243eaffd333d62d4635f2eb4001ab7596b3d69acc00705065b10000b1d63c4b89f14e2bc8e0b6c4d9bc8b90a05d9d04f5ebb3d785275deb7d7305800713e29c8e0b6cde4481611f157a9ac613716, 0x57bb4359eb6d71ae9fa3ef3e7b440072583859768000e04f6202987d9e00382f04e05c2204eb1d5fac1d78e60d3c5de53b9755ad5e7bd81400d029eb330f07393ec840bad1e4bf2681b39eb3a8167ad0003aa2d5b35f2ece, 0x75fabe04eb480bb3cc3ed17b6efc5aa68daaf25df403dac53036bb1d68003846b075eeb1e1036dac000730eb7eb00f8d8b4daa003846b075fb460198d0daec768800e09c17843f5d60ebd332688041ad9fbb90a2ffd87c0d, 0xd91b27653f5e37b5d33a68804f55ebc04315b5c006aee05029faf1bd63ad11bf27d91b27656b0806f59a040485061d9fbe277f008ef0c516a8edefbe1da2f900bed7001c21d78a076214def9df3bcefb68800e05c2358eb0, 0x1abb81705e11c136c6b146fc97583af47c99e013d5db4f88c39df2d1b6e0e1f3064f25dc8b3140ea36c000850d0201be547db6c00704e0a63e1433f0d6f95dc9f3064f9a0e167db4001ebc0431fb60006aed63ad11bf27, 0x81bb7076c287e4399043ba842f48298b27a1b7400704e0fc0b843e278a59365ecc30eebc1a3bc792ea473223850f90356dc0005a91f3b1db4001d518dd9db60006aed63ad11bf27d91b27656d7db1b5c006d8806f58c6ed8, 0x79e315fc8eb1cdad7893c978babd1f26781af96013d5411b703581584205400708792f39038c5847b7c0070826c3ade4be5447b78003ac7505376eedd001c1782707e05c20193b978aebcb29e07c4590efecbd9861df998d, 0x1c1383eaee11c09d78a078a0d029eaf46f07392edadba4d8b2ecbd99b7b6fc227f261d1c3e202a7836e000e10ebc503a826cf39d88b478a0d1e78c57f23980a853818ffc35a6780a05400708e04ebc503a87622d09b3ce, 0xd74ec1d386d01eec770000e09c149b3c17c839df2c0d4483276e3b906506df4c18d6639b5aeb67f3ae0586ba1ce0038406b7e639a1418f0d4ea76e000e11ab9e2baf06828029eaf46f07392edadbbb71e0be418c39e068c6, 0xdb4056040b002a0038470278aebc9b3c979c39f6f6e018d0336e14e77c59392f272cbb2370bf94707d5eb8e7000815053dedc200382705e05c235770779288df2bce78aebddc832836fab59964d6bad9df149d70780a5bf3, 0x79cefb6e14e1ce003843af78a0d06340c0d6280b28151ce4d9e4bcedb8398a74287521a80a800751b74b50e7001c21d7bc506831a0606b140fcc0a936758ea0a6815001c21d7bc506831a0606b7e6281e4bce448eb07396a, 0xe09c22048af75e8df928322caee5e7bd7140054b61e0db4f29d43b129cf99fa18f1d4815f2bf93e831800702e10f15d78a006831a0606b02bc94b20e726ceb1d416a3c0535f13f33106360c015001c21e2baf06831a063c9, 0xd63ac1d7eb446fc9f646d71cc1a78bbca772ea9e7a051400d20e6d87acea073bc929c891f13d775261d346dbd6800384705e09ac1d7edb0d2ee450034839b69f298d680f59333ff0a614a10edb0002cc630e7001c1f57705, 0xd8700d331f3804f9835a3c772ec1e640d0a20c9ffb0f40cc39f63e02cfb5c006b079cef473bd63c077debbd57742c873800d60ef473bbb3c077debbd54cc39c00702d60ef4b23ce1ce4d20e3ba2d039c006aee0bc1384702, 0x8508dda0727807b251f268169b29e13d7299b780070826c3b45abac7e4fe1118ca410f05f20c77be62606bf747bb7400705767c6c34bf57ea00384702e09c1758eb0d68f39e43af1ce620a4bf57943b49b404851b585a987, 0x7c3b7b616e0001c178270875e0c9dc8a07668e20bbb17502d36f000e11abb813c575e0d0506de0d6f9206053d5e8de0b9877c3b7c9b0b5194eb1fc3d240c63206bf747b05c00708d5cf15d7834140fcf6ebc979c399f8405, 0x8502d4c3bbfdc000357702e0bb5dfaeb1d61ad1e72688128df92ee030fb7434832809b5076ee0001c23826b075eee5d50a00684d9d441cdbbb7400708d5dc17823f54d10251bf25d60ebddf8ed26db58fa4047f01a4653b9, 0xa661df0ed7000825033dfdae00384705e08ebf6f032448ee5d60a0d6800384705e09abb816b1d60ebf5a3cedaefd770069772ea81a0ed16afe2048ca46fb74c386b7c303029bf5001c0b706d77ebac7586b479d00da0404, 0xe4aebddc834839b78fa0a0750f92066d70a6f49f08cadc0003826aee10ecf58baa26db5b580b58128df92baf7720d20e6de3e9ad0503a80d6fc87406a782ecb6bedd001c23812247e9ac7583af3bdb5dfbbfc318815f93df, 0xe05c17583af2c9c941941c0685a1d3bb01648ee04ee0001c23826aee04fd758eb075eee5d53b31400d09b0b5dacea204a37e4b0736f1f4dbaf92066e0dae14cc3bd284432b6e800e09c23573b3d62ea89b6d6d602d604a37, 0x7ee7799fbb07e27cb720000aac3dd8bdf3bdb94000c57f9049886e4001c2357705d60f39e4c0946fc9793832d90f9e07ee2dc6001052057fbb88006aee0afd758eb0dbbb81dfbd916b0251bf25e300c9fec0f195b7400708, 0x80462b72800e05c235f3b3d63ac36ebc97ebb90fa9877e7b8c00702e11ac7586dd79cf25faee3dc8590c3f25e4efcf8c6c83eaf3decebed7c003846aed60f39e4baf77eef9eca683eaf9df9ede47fc951beafdc9b4772bd1, 0x64ee76e800e11c13573f5d63ac1d7edd792f3b5f3b9754ecc1a6e3813b951b8b4e4bc9e0e6c8dbdb8a116d1d7c003813e184461e11000e11abb82705d60f25d7c0946fc975a41c068af51dbb9784ec1121687ceef834c04, 0x18af3f71ed6193ca9f394e292efb64164e4fb74006ae79e59792c11d668dd5eeb6d5fca35c6bae54003843f4820fa587a078230495f728001ab9121f37cf024b2a37e4bb8c006aee0bc13580b44d1b5a04a2446ef9f92815, 0xd60ebf6eee3794f9df981530eee5df0323c1c95d8bd146e15757edd001c23816b079cf24a73be2c9c9f641497afb84fabf9dc600384702d60f39e4edd794539df164e4fb20a4bd7dc29a1fcedd001c23816b079cf276ebf9, 0xdc0144f93e07f6ff187bfc001c2382ee3d60fd0a4bcf1ce8175ac0f7f3acd1f8b54d1c95f33d6064537676d61d439c006aee09c17846b075f024632377cf03f92c1c068ee428bcf7fbc79053f4dc600384702e09c17576b1, 0x822c3e083fb47414400708dc7ac1d78e7448538faed67f24d859934414ff050034d9cec5e6ee02d4815f50e7001c0b5772546e591da3d406814e086e0001c23583af1400d1d8bcd782594f93e27aa77f67000e09c15dcbab, 0x750eb0a572a001af605ee3001c21d7ece001b1a041f0d8e003843f3d8c00381164d7c001fdec87f8003843c87f600382ec77ea00382ec61ce00384704e0bac7583f5d7db77718e7794f9c5a8157f2ee46505106508e092be, 0xd5bc0b576c1292fbb5f8b0e2fb2b64f27d645911beb3188ed35b424d710a35dec3d79b8c629f12cb0660c2be188001da3d4d8405c0b1f1001b09f6414e54c3c0bc0d7ee4d81b1f175805c006c2828ec187c0d83c0d80b936, 0x7641ab59000e322804fecee34ed78abb876e7d756800e09ab9dc8af069b0a0e40146eed800708d5dc1dd7bb615e7c1dc0af001c21e4c19001c21e5418001ac3670e685063c76ba90ddc641a0530d5031f7000da42c0f8800, 0xe32ecc50015751b3766800681ac758051753064376e1448edb6b3e5786afb5f800770ecf56f19e260541a6af83014e0606b811b61d8bc331e53b593c3001c21f96b2001c4df16bee4fac9330b37fef39e1ec8dc2f0c00407, 0x839b376c3c37625b059bf2db400382f04e05c23588c6d60ebde93b2dc7c9419165470ee5f10a006805429187795030353f280e829126da7f2ffdd63e54ce320c6bd17e4003816ae2c88dded6e3001ac76b6b0d9c14762238, 0xd5fb38621f17dd0635fc07d650a0a76e1e40edb8ceaddb014dd8bff4cdafc006b1d6106028ebee4bc9dfe1f1189b38c7ebfdb5b103741c7640d0b43a77600435f800e0fab80801000014758eb0e4eff392ed2d9dc6756834, 0x14784f0ae5702613712d75b3b89ebe7b1cb1e772d16a4db973db06c621e671e7b00005a9367b6ea0c41497cfc78b53cce5c0020c3bf293cb4006b8d6dcb000715e55c4f95800d5c8df950000a3ac7586bee4eff363f25, 0xd89c620e23b7605a1f03e12ce63e0741b001b3850719143c4c1b72c81ac41872080abc8a0ceaf7b1caa0dec481f0511dbff761b485a8ed764f98b3f2c001b38507190da1b363224e45ac9ec33e3e0fe60340862099de8f2c, 0xe580036f6c402bc65da800751cb38af2fe322804ff1a770ed5db9f513e003966b082c2c5d4035d88f3397800751b3b89836141b5b8cf2c837035e886d0d9b19121f4d650219f26780dcb0000a0e320d82a854d5f08f9541b, 0x83863c370342d0ec9d3bb0165b68006b1d60f3b93bfce4a1447693680f0a04fed6d9a2d79014d76dcbb97000e33c6b9672b141ac35f034d5efede73bd0a632a0606bd8c3b5fc428e5dcb80070ae4dc2473eb1d600d1dac1c, 0x810538fabda7dc003843f07e00036d6bfd63abf58051d8e311f73e2830538c7eb27dc0035feb1d60145debfbe5bb1e12188851b68006b1d601475f7277f9b1f5fedae5c5260c6bf001ac7583ced7dc976772edb5c8362428, 0x6803b55ec18e53cb8003eed63ac028ebfd7dc9793bfcd8fb04f8bb3e37c83623dc839080002bd84db68b4428840f71a030f81af700070230fb68006b1d60145edbbf161afc006b1d61aff6d3eee44ff1f8727d67ad78bec6, 0x57a8f5e5bf71d0c3e0618c001c0b8301402800358eb00a2fba103ce7f7b1f976be7b6efc5a8ed80efb800051d63ac2103fbd8ef39f7725e5c7c36923816bcbe03f2e001c8df3eb01daf3b97800e4bac1e9bb3e41b121441c, 0x1dbacb6d6c37c5034f0167750ec02aa3bd5ef700071984d0836d42831e3b4373a9840003674247c50a0b3ec3760f9606a3a410fe210000d61b381a71b7b8f89ed967476ec1ee0000a3ac7583fb3e0f389b09fe5e63366bcc, 0x7f032b61414772e9d879de7500d83640d7e000391eb0d9cf9c734260a22c1ee6b3d7dcab5aeaf7b6312127227e1b0df7a237d8af606a0861efe20fa3a18affdee0001cd098288b0d61b3b93c1cd900d15e8c47b90820c936, 0x2941add3bb0165080004260a3cab5f6b0d9c0d00b719e3832a0fc20001cab57ebed61b39ed8b57b4fe0656c282859dd3bdf18f050000ca26cfc20a0c7828003816aee11c13583af8385911bee37b7abe048b07907c1f38ed, 0xf9f91eb07b8f3876ebe77b050c401702e001f3f23d60f71e70ed851cab57ebe7f7b3b61c207ef0360f2bd47805dfc0ca02e0020501702e001f3f23d60f3876c28d9db0f956af26db59fd85561eea0f06e316b081f640c, 0x839cb38c816829078000cae3907e0a0002ca6311e00079c4d84fbcc2d4630006b1d60f39fdbeedb4ef796936dac27f57ece0a2f6cf80b57b4050ef18c7f0f98651697bfcb063ba72d200358eb079c4d84f8172d3b35e6169, 0x83c001f76dad63ac1fdbbde5a5a4a4a3c83dcbcb48007ddb6b58eb077a5a5fd949e5a8f1f398879c4d84f98d3c0f6b6b41e840fdc0b9f37cd078003eedb5ac7583bd2d2feca4f2d478f9cc43ce26c27cc69e07b42d767051, 0xd8e003857090a3c9873bf5d63ac1fe1693e2fbb6d6bfd9bb10b286ae32f0c0ac20786001dff2d7c4ef4b6167d6b07359c20000ee1d9eade3307b89815069abc29c0c7a01ae046d876299a0386a31eec835000d604d458bba, 0x7b7c5c58409dc82d76c80084bc4cc470d7ceed4c66d9318000a4f2244853b6b70c26dc3400713d9d061dff2d311c89fdc2544853b6cf19dadc30b2834268f361280077dc578a3d4e1800385f10e19c3f86f0ee16001deeb5, 0x8181af670afe2b024578003e1c8d1fa3883a630000e9316ee874000e260535f017001acf63f2be2709b85f1184a631eded979cfec9b0b57b07c04fed67b405074017e5ef980a00026c8e1e62bd57cf2df30ed1d109c74000, 0x82c7c36cc01d788175dc13dc9b10a4bb3db200058eb1e25adf5cee4001c535840140b04f5eed9001caf59eb5d6e5a75cc2602faeb8a6b07f4f520b0e884fc81d998c4710020eabe15ef31d941e26a59de5c25001c6419852, 0x7a9ac60b42675bc836242783b04c7498b06fc75d398c7d0edddb800e0fc1384702d5db3365c270d6fa1f996446e7c0a4bdb7d000358416163c51fd72175ceccc62388010755f0af7983b09b3e581aeb5043ad001c5358721, 0x7ddb68b4ebfd63ac3673e77b9093618e67cd0380b3ef446821f640d57a058003eed63ac3676da2d3afdf3ec3848144580c4d6af8b599e0e590704fabd02c32606816001ac058c16d88f0de0425db2edf65800e29ac390bfa, 0xda003863e226c2cded715e57c4f96f277f9c3c0070ae4dc2473bf5d63b4f581497f9c380072bd67b6789bd8d7c7c363bdb293c2c00713d98ff1fdf2716005c28ecc000f60f80b07b85a5e1817d98001f3816e41099ee000, 0x768f538a7130290639686de445951214edacfab878362d4ec40a000e57ac75f169d7efbb586b3d8e1b40b149e44890a76d6e184d836800d61b3a0c72de44890a76d6e18f6b879343eaf355e8347caeac36b3f3e4ec60318d, 0x163c578a3d47f5b2f6272078104e0ec27e380dcb60e8802ecb8ff11001b2f89f117b7afb857097ddb6b65800d99061da3bfe21c2b84beedb5c4400416d601b40bf10001b11e1eb3e16f01f5eb5d61af80a3bf7680038772b, 0x3c1b61ef6c6001c9873bf5e15c2758eb07f9c79fcbe2db5b1b70a05833ac9ef3107ba5aca6f29dac3a9ef000e23c7f89f2379dc97938513e2ff397000e1205f85723001c4789eb3e57afb65eccd8e0538f800d61ac613416, 0x7fed00298528430840070ae13ac7587261cfb37623f226db6059bb1db00019f3dee60001fc9e0e15c2758eb0d9dc98738a0068ec60e26747db10b601580ceb8a77297cccf99f000e33b3b89834839c97857090a28e1d9815, 0xd63ac028ec4471cc5d9bee7865976d6b3d8fcc80072be15c2428f13e4bb3b8ceadd8c0d1d8c1c4ce8f91c3b3e6005610c182d863ca73e6e6200389f25d9c0d20e015da6597857090a28e393bfc7c5b61d4eda83289370be5, 0xe27b3b65f0a787cd384c1c7dcaf41a6da7c47804fbdc29d0649a3a72cfcd5f318f7b8000f009f7cf03ca7729832f9875735001061ee3dc001c2b84beedb45a75ff261cefd758eb07f81446271ee6800385725e13ccb99800, 0x7862c758bc0db3ce1d771a83afa39c800e570980b988e42fa1f400082d074b62be778f309b41d001b65d6f38001c438981702baf8b4ebfe6e00388f1fe5db3b89f23e4bc9f99bdc0a2ff20e6d20688ec9b3b013e77b9b000, 0x57d05503a0a3e500604a38414003916b0163c52063f64747c93341578cfdc9aa0878e7c800709e15c4362017e57c69dc724471cec0071926c2d44ff3ae15b1b84eb0d63ce80072be21cde04a38e73ce800711e33c5758416, 0xe63c8de7419e7a1475f8b029cebb9f000e63c8df76dae7a0038cf3a75dcf367713e620d3578538181adf770902fc2b9d000d61ce758a0ae7800384f0ae21b138cf2b02fc51fd73b0d7ac058eaddb3c89123ac26a3b1e33e5, 0xe430579f0521d87cba0000e28f51fd09f31dab5d66b082cecf9c7227d68e39fc0982a9a1043f7e7c0039b719d5bcfb8af14d61ce5fd3d4d6305b9d86b471cfe04f2182a9a1d898e3e4fdd877360008fd1c409e7e0039b73a, 0x1c976871e57a63606ed000063f85709d63ac3677261cfc67627208390a15ea3b76059df340e29d06361be581a823a1800e83ceba1000e6dd03a0800e18ea797719e7bc578a6b0e72feb588b182dcec35bbc471cfcb2c09, 0x26cf38f8ec17a7c6c64bdde8a001e9f1b7b232876f2083f07c00715d9dc4f95f25d890701a23b760af7a23de2cfcd7a2000e2bc4f95f25d8907367034476ec0b47277f9c83a1be2e19c387693682827dffed061cc3df0744, 0x26d8ab4ae96c57a5fa48fc73fa4b4993374c27a2374a001c1781875e9200369f3c415c4c28f32e21d1f93ed27f9d2000710e15c9784f460a3d1c00710839ac367034e32f711dbb02d1c9dfe744da907fa2f0c3bdd180009f, 0xddbbbc066f00180037fe88d1200344689d14e4b44000dfb9e33c800cf19e73d37dcf0003306fccc20037de5fcc00032fe60cc2da32f800e07beb7d000ce1d2fa60006fadff3df4b001d0b9b741e23c4f8ff25e902d5d90a1, 0xc33d3c0036b733a97a7000e99a51bfb79c4ba29a168bc76d5f4befb6e9a4b56360dfedadccea5e9a00351ea6d49a9400703697a90006a3d49a95d0ea3001a8751352dfe0033be6e709bec00703684d0800619c18d5f45000, 0xe0e41082000e27abd6bb037b805d40aaf7dcc859bdb5ea800205303606002052d75ae00343f4f6a5a9fa9800d279d9ba752001a5345342d178edabe97df6dd3a8692d26e9ba8800709d3b43f4f6a5a9fa8000e06db1cb34b, 0xe52eb864bcc84c9c58d5b0e3600381b1a63400381a714e200358f1284c6235af13e2c634763bbeac00381ac9592003aa714d6041094bfa7a9ac4e99a984dc82138e93172c7aa800e046a4d4800e0474ce9800e0e4a494800, 0xe27c538af1662108e0071c47e8eb8cbb8eb01ad1f8007c903111a067db0355f758000c397471beae00389f14e2b05a0ac0047f00611ac9e37c6c000b182dc4f8a41557dc560023f80308f8deb1e39c678b3b80d709fab40d, 0x5a0f76d82e7164003586b184d05858f147a8feb568e926b09c4fbac65863b9f1883c05a9de3cc81aa43ab8af7ec820593d215e00389f15e45c85f6f147a9c58c71df82cf411fc017be630f04007640dc578af0010595f40d, 0x3a66a457cb13be62c4fbb1164ecdd50b415e003586b184fab5d8c26163c50c40b27810776cbae16400358c2784c6219631a13f05858a715202c859a684ccef200bf62d9d5e0abdd5a0b9ed80b2000a4138c098008e200b10, 0x4b0ef76c9b98a7d6400703337b640070348f2c40070511298800715d9dcaf8ceadd8c14dd8d864ce93c006ae49e630006ae4c42c8006a5eabc6457ecee27abc1a0538181adf770902fc2857800d4bd5756f142084a5fd3d4, 0x7f9c97676a51646316bb0349fd676241cda8af41a23be8aec2c31de2d0c3f8640d83e4d85aed67a5d6927800760778a518977ceadfb0c7eb40038af13e57c976241cd9c0d11dbb02d1c2b84851e4eff131749e89b48584b1, 0x15fc5795ecee27c2b92f090a293fadf19d5bb181a3b183899d1f238767cc00ac218305b0c794e7cc2bc0072be15c2428f15e27c9dfe725d9dd676241cda80d11df45760778b470c7c0f846575b001caf857090a3c5789f27, 0x7ddc240bf0aea600389ecee57c2b92f27e12ff028f31e9298bacec4e610736a034477d15d81de2d1c320fcb14b098244f50001c144af30000d5dc0e488420030c74c009a534bf52709d4336e3c688d6b04f537322bc57800, 0xdcfba77580ce99beb30e79dfda2730694685a2c57c21e9ed4b51ea7694daf06f53e2bc53583fad6305a13711e33ce538a90553d721386be34ee39223815e0018d32c66b77bae000009a5367713ea1d5357f1906814e0606b, 0x7f5cec35c27658cd7ae3b3827007ab75d846c4206bdd2d5d700032c520b9f8ef5d000bf59aaa9b6fc7400714d61058b2c137d7c7609800d61c511c73f813c860adf04d0d01fb9f261dd7000612c66e2db0e46ea60030c004, 0xb525d86bb2b8b59b4afb45bc5298b7f60001c08bb1760018a77d660009a522275f0749e6de0b95b735bb0000e0f0285c8b90011126e01aebe00382f03034068003ab74e52baf000e1309b8572be2005f62290553c5358719, 0xcc39e77f689d28e0745b44c75981abe24019d47ae6b10a3ac367732e21c9e0e3fc57a0d38ca627b9cc11dbb02d1d18f81f1da4961303e7e5ef39def2026c2d61441413fb5a4f3f8ebdd68508c781afd9043e61ee9cfb00de, 0x1d3002694c538937d6e7cc198774e79dfdbaf4480ce9b863a8b7a15f899c0b57843a2db8f53ec039f9cf26e27acf95f1002fafb63969d7e6e4e681402a44092719ec22bc0070512a22618f6100186314804dcfba775efa, 0xde0fa32d16001c178186f0de0038170626e4dc00706d5c784f0800e0d028fb1f6000ec02897627a6ead4c9c65d69ab31e9ea20038170627a4f4000e7e73c9b89eb3e57c400bebed8e5a75f9b939a0500a910249c67b0f4d, 0x3bdc65f3f20829beb303577038edbfa60e6127b0c344c743dd39f518b5458e69c12be7386f3e1a17272d4f536fc35e44e76cda0e980b45b63298b7c9e001c0d20f53001beb303578b450ce69a338257e5f1f63c24de44d16, 0xa2c0037d6606aee071db7f842e6e4f612a2d919ac3696d185b2137e93c001c938272785b36b7ea2c00399051d63d1b58710e4eff0f8ed23e1cbde70b57f04db6b41c57bb381a09f2d28edd8168eb5035043e6ebc31dfb3bd, 0x1924d893c0d528afa757510005a8f01d181ac4175b00a5dd44007023706e00070721e43c0074c009a537d6e7cc198774b57cf3bfb75e89703a2f1db7fe9bd7358851e65ac388746d9dc9e0e2587f80d0f8f192d298a4f750, 0xd6106073051161cab92bb5e5400028eb1d67afb956b57b6310b2be3e5400384f0ae57c400bf14d61c479cbfa7a9c6756f5ce768295486bcf8eba1390f371d451c73f813c860aa68762638f93f761c7c8003b3803d5ba889f, 0xd9cfbb57f60e320d035853819d80003eedb45a75feb1d5fac028bdcd67c4363ec439a053a68b0249c373e72a51eb99fc8c5ec1c309b0ca13e5a8dec11a5cc03b00003c05b04f8c926c45208cea559d800040a5ccb98006b1, 0xec200358eb0d9c14799710e8dc9e0e4b14c0ff01a1f1da5c64b4bcee93cc3a823b26c3f05ac89cf8ec04f88b3bcecbb0f62c90d09a4e6a116001cb762d46dafb100072cd4b53f620004d9abb5cc7e20484c3fec200358eb0, 0x28657ce74be9396289c76404ec06784d8d2589c1d90d9b710c18765001c1c8690d001c0cf1764001c0c9c1380006f4e8d0dec600358eb0117c9759f2be21afb63969d7e0500af61e3222c00703e0a1d47a99b39a4904ac2b, 0xe0fab85776a000c6ed85370764e3b2454ed2001cfb01b15da0002e66e9ac36703476050caf9ce93962813b019b1a4886cdb9a8ae018766943d9c00706d5c7bfb3000e113526a000e046ccd98005ccdd1d81de765ac36750d, 0x63729bb3800e6414758f463e3b48f872fd60f385abf826db595eece06827dd8168eb5035043e6ebc31dfb1de764ef5f3a606e8df995ae6b5237bb293d367d9fb4627973da7b50c321a09e7c43c403d940070781430c61800, 0x7cc9cfaf0c77ec3dcef3b277bcc5f3f2085098398765ced9f1cfb014c5270dd50d28657fb3938ec9dae299fb1760ea5343c63637ad8f67001c1e050bb1760038340a3f67ec00138ec914ebd83aed60025f0deb534e06b96f, 0xd9c22f1b760e57cc792f27e64ff3a341c3e1b49301f10688edf3f2f79cec39013616a5a20a09f3bdd8fb3be1116003b072bd63c979941c0a3ac393bfce8c7c7691f0e5ef385abf826db595eece06827d1dbb02d1d6a06a08, 0x2d478208ee3e18c3d880c982104b6b274475d7a030f767ec6e6c27cbb9d1868f60001c1c688d10009cc7bcd5e8c00383eae1502a0006ae4588b0001f2d62147b008be5695f92e7ce64963a308b001ab92ba57001ac428eb0, 0x2d3ac36705113e03dd8bd10abd8c00707d5c03c078006b9d1f99f2bd7cf6f586b3d8e0500b969e1bca9fc8c5e648b05476013e3249b41157cab675760001d1f99f2bd7cf6f586b3d8e0500b969e1bca9fc8c502bccb57bee, 0x82481c2b3ab7c9d8d8dbb033b1386a10db33d93b5d5b85729d0e01c30858a9caad001c08b1162001c08c2184001c190e21c001c1c6a0d40013aa27157ecf296ccf6b89c003818a3ed60038285dece003811572ae00358eaf, 0x55a5a8f0411dc7c3187b10193042096d64e88ebaf4061eecfd8dc4e502a1f31aad0017726b0d189c003a3eb0e6605f9972bd7cf6f59ec70285a786f2a7f231605815e3214757beed9c27c64936823067862bd57cab794410, 0xe67afb586b3d8e0500bf2b2d23140af32d5f04587b101930420909fdac5b139f5ee183deadcd6172346d9f60001ccd40a87cc756c0060c6b9d1f99f2bd7cf6f586b3d8e0500b969e1bca9fc8c502bccb57beeced9f310f60, 0x57c5a95641082427dd8b0f59632b87c199d481c5410d757d8dd819dedbdac6659955a003818cc198003586ce85729c2b9a53676c3b65140392916bf6d0002985ccf3ed800383eae14c2980070234a69400705e0615c2b800, 0x7665975689fd9aeb0f0709e24535f170ad6aeb9daebe779c5200ec576a0031162a009a53586cee8fccf59f2b02faf9f7169d5e147996c77b6050e6815249c378cf2ae61d85fce36c19a2862b5c816ab547b2b5cdd815e836, 0x8a7dbc00713e2bc878a5f83f6b8eec39fb4f59cf5df800102971ae3001c4f8af21e73c538b4f0bf15d3b6f641a07aee2d42edd7e00070681480fb7000e0689bb68004e2c6964db1ec0001160a89d5b34006ae030060006c4, 0xedb22fb3823081c76a3000e0a10020000e0a08c1180063434310df8001c4f8af21e2dc478c86b7c9c51ea416787ac61310f6e8df8dc4ea458a2efc05fedf6c6e08571a1dba29d46ec951800708a8d51800711e33ce40df6d, 0xbf0a2e6ddc11877e0004eab7c2eefc00082dc4f8abc3e72aa55f714803b1788eb1414eb9da927d9aee38b7190d7ab5d996a7624d458965778fb60f14b78dc85f20187ed055883dd5fb09a13b3533ab2ea367cbf16c40da71, 0x76659554eade29005e18b1116af8b53ed82aed762bb16204d493c1e778f74a598f5faf19f2721030fdb66f60c6c67565d46bf006fb6c8bee1833457716b806c0031052208f1fe3d358b7a8a7710013aaf8115ecf9f3b8000, 0x7ecee939b5c1ef5181cdf89ad0fd4381fc74d1327645c70e05b6b7ecdd91b3b38703600082109cc77e000546b7c2ed71cd8b824013ecd5a8c000aba8ba5d70571d46001ac613713e2bc45dc716e321ae13b35e72829d7416, 0x68b91b22b6d55a001c3381c9e0e400694e982be8b62ac4422c022ade2dc4f588b182dc578a711e73099e1bd4803c6756bb87668295486b2caeba13b35eac06e06be56203258075882b08c4ff602d88fcef9d1c6d833453bc]
private def sub_c_0_1 : List Nat := [0x6fccaf66e6cb52f85a20de3038ea868812135189e9b387f8f41d158b7f50571f642713ca53f6a55a00388f13477c8f98257ecbb34002bdc42ab58dd4689d98d42aad000da1421069ad51800676c439b9a2aadc70ab400387, 0xe93b6658c54eca0034a0afe9945b15622117a2b0635c0738d80df3ae23c8c28a60e27b3802725e4fccdee3fc8387c3691f157a0d11dbe7e5e4d85abb0e40fe04fbc27645a214414ebc285def5a18e3de06bf6410f9956a57, 0x2dfdc8541e545b2f7b8800e0dab8f29e5001226868232ec4f69bf72001c8f89ece4aedd1bf32b5cd22686da9ed009c9e9b31bd2e65e90dee200388f230a3c4f8ff25e4eff0f8f33839b381a3dc476ec0b43bd3a3d97b8000, 0xb35787b356a060ae241c83000437b90de9b710c1802f063ab3b9000e0a0bc17800176352dbf72001c8c288a83ca95516cd8a803789c53c2ecca25359a637500006ae4aa954003f6e461468b622e991509c771ced9f1cfe28, 0x1f8ec3903f813ef09d91682950a20a75eeb4ef463c0d7ec821f37707c3dc4a195f39d8a366e76cf8c06a0489047dca6c0deb52ca24196f63729956800e4783590ad73192985d8d4ae1298007239b12986f176b53298003e6, 0x3e2af41a23be5e4d85abb07f027de1168eb4ef606950411151f31ce4e78a156800e06540a80000362be8b622c55d3002694e75cc388ecee27c8c28a60e3fc9793f337b8ab5fe41c963d24f86d23e2af41a23b7cfcbc9b0b5, 0x76162900ca69380e813dbf94c0022a1382df6546f43794c001cfb82c4f919a2b72737a1e41800c439b9a2aad00006d56f360360000d8afa2d8ab4a740e74ab798711e3fb3b89f23e4bc9f99bdc0a206bb6bfc838980f86d2, 0x16afe36703413ef711dbb02d1d6a06a087ccbabaf0c777af9f90414850ec9307306fadfce6f70c6d833452731eed701ce6c55a95dba32b907272c54a604e807b2541b7e8701d47210dab017d40a8a80400705139500003f6, 0x938de443027b7e0ea2376a261285fe800e09c23583af1f98d87bbf0068af5dcba7756f091194a7e8ea050bb22cef9876bd97cf03f8c1f0194ff5f8000e6dd039d711e27c7f99f230a3c9793bfc3e3b48f872f838af49b3c2, 0xc779b33735c688d15c9e27c8ce71b839bd4591f50b67d9a0000269494cd7f4463cc1ae05a2e6cbc2001afb896e98f2530006fa95dba768913a49bc88688d233b5483000ba863b7d6ff8334535c0739b156a576e9da241e92, 0xc558880da017c24d85abf057af09fc09feb5035043e65d5d7863bb21430a1307306fadfc022737fbd2658c83bc3b35a1349d11a317a3314b9dc721b576b80e5fe800642b5cc6571ee20035725c4b8002052f45e8001beb7f, 0xc13d26589ce73ed6241c542a151bb935f50ba4a6b7731fd22a200a815e001bc88688d233b577300190f31b57ee40039b740e75c4789f1fe67073670347b88edd8168e4614792f277f9b48f89f0e5ef9f90414d29d3057d16, 0x7ce7c100800036df5bf8afa2d88b1574c009a539b740e75cc388f1fd9dc4f91f25e4fccdee0517f9071301f0da47c55e834476f9f9793616aec3903f813ef09d9168829d7bad0a177a31e06aea410f9900bf07c2ff71b628, 0x760fb91dd16000ff791f32e2107241800d61ac79cf3be2bc51fd711e321ae0b40c7c8ff4767587caaf9f6c1540eff4006b0d63ce79df15e28feb88f190d7ab60b3d413eeb0c77587fa00391851e27caf98f27e67c81fe747, 0xc55a574b694e942bfba60aee8003a1711e47c7dee201e27ccc28f25e4eff0f8f483e1cbe1432be830509b09f9074592ba60e60d73b9e3bc19a21a4f70d18f852e3315e8b9ab9f740018331db42ee600367713069c8cb46da, 0x84dac758051e67ccb59f2bd7cf8f63969816f8c0040b18902c006ca84db2758f27d67adb5c6bbd79c6205ec018a2c1fcc0b001af7bb718e300038c3e775c8e0b28c57a7c60001f0292815e9f7600105ba3f7500185711374, 0xd622c78af14e7304dea4014e23a213f56635de164f79ef4001f1b35552bf6d8f7900108d887777bbde00040d7ee5a91ebb3eee001d9f19d61d1c0af76001d09d9f61001c4789f23e8fccf59f2bd7db1cb4ecb029d878c000, 0x1c578a3fae33ac358f39e761af9e3ae82c2c5ea6ad6d44d44fbace7c780c77582ca5ab9d3bc76a42543f7beb00007ba739addec0073ae81ce800718ec3deba40e7e73c9b9eeb3029b1f8c000e31d878cf757c7dd80af16, 0x7f5ac79dbae0d7d63be136efaecf9b740eb00009b715e28fe8766b082cf0c58bd4e72da8b2bba77877ccef362d86c1d8c017db0546494b5bd035e33e4a29c840c2cb7eddf4006b082c2c78af147a9ce44ff3e3be595dd77c, 0xe26fc7bec0c57b0446489fdac529f8800e47cc987c1157d04865207833df40072bd67ac428969d61afb5feb5029cddd3bb0ec678371f0c02004000719eb1b3b89f23e63abc1a3ee0a61ae06758001ab78cf15e29ac39cf3c, 0xd97abdf7169d67c400871fd7db1f993f90283179bf0d7e2cfeadc1061fdf608abe2d50484fade597c3cd819da2956c003f77a2627be800eb1c4791f32e26dab2fabd822f9464b1013f048f075eab7c33bd909ab600391f32, 0x449b11de3c7d5b078761df7caec55f23dd8b0051e800ee9dd5f1e2ad2ba5b0ae94e3183345636efcd701ce0a6fc06f36344eff91fc00006e0d3723659726e5b43ea66d7dfc00758e23c8100d5befc003ac711e47c4db53dc, 0x3430568f30dda6003babc7e73d23580b1ec3c560989f76a78369bbcda60034babec578a9388fc6ab8a5cfe92d26e995d9339bdb4c00761e33c4f9e815e66eb80a70b47af1c006b3d6bcaf913fb781c53586d37f4f520b14e, 0xf08003818f5f06003babe3e23c8389f2340302399eaf656c8547a815ccb5ed9f82001c4762713e8fe0400696d2ee7f4969374d8afbae2ad2bd85e3ed3e2bc5358739827079fd3d48022c7a41df1d84d864f78778b24b61dd, 0x39f93710e73c8f95f13d7c5a75feb3d8e0500af19f086aa14f89001a2346787f10003babe3e23c8389f2340302399b31d5ecad47a9d5e8b9adb787001e17b9e636cfe18006d9f07d25a163b20be10d5429f0a0038287f, 0x36001beb7fc45a531b60cd15785ae039d9b78400677d2ee7fba000d2d8ab11615008dd3ba7757c7e0315e9773fa4b49ed3e23e0790749f05c4f91a01811cccb4ecbdb5acf63814db3e0fc3688f11e1da4e51c76417c4ed3, 0xc14f71ae5e1ee7a200d800e2bc4f95f25e91cc7c0f4126c27d00f33e4614793bfc3e27c397c1485120e8b004d29dd13073015f829ae773c7783321b49ee1a31f0a5c662bd3b8de1001a5b69f74c55a570ae0c6b982af081b, 0xe49c9e8cee8001bf9169b3dc000736e83ce89b0f7e2227f67713069b5baf6d3001b3b89834d9a003a1736e83c7f88f13e4bd205abb21424d9ee750e923f33e116119106f0800c55a574b694da7dd00df18e842bf88f1f, 0x6f58bb12354f18003096146a8d3b22e5c68b953463926899a5bfb71c3182f233886b789b1237af1600331679c6fbf37d678d11849bfe69ee98e329645728dbda768cc34e01c3e22c53299a9e35c68df3c5000cd19a7ba780, 0xf159f1b5f8bd47e280078bcc59e71befcdf584b3578cc91949c9344cd386305b7e6e4e0f236716b6e5bc6e2b6f4d5b1262e6a9e2c0070372cd2f1378d0019ab3ce37df9be9ca6696fcdcb1c64668986305b886b78af13356, 0x69c1d12e4a0f18001ae742e23c4f8ff33838af766f41e4bd209b09f785459ee23be6c2d5e975a81a80791851e4eff0f89f0e5f05367004d28da16df8bb78d74c6022c34d383a498f180030a63868b95324b81f15e2c00678, 0x882a4bc62582b12722d1cef180039b741e85c7f88f13e4bd205abd27640eb99c1ce4614793bfc3e27c39793657af0b6689fa2cf711df5a81a821f32736b9b3b4a7807021bf243966e7a8f538b2f1991da268bc70da70a63c, 0xbc38dbc667ccecd770a642c78da1a2e4569ad3b2f6a76d978400742e3fc4789f33839c8c28f25e4eff0f8f483e1cbfa093657af0b9b0b57a5b344fd167b88efad40d410f9939ed3d2978705260e60ec850bb077a45846770, 0x22c233c6636da69ce20f70074a4e4e39fd24df146dc4186c2e6f78e0004dba48fc883e3000742e6dd078ff11e27c97a40b57642849b01bc55a574b5e1c57a5fa48fc73f9d9bf916119106f08000378ab4ae96d282bf0535c, 0x367e3c003e64e76a70509f760af66ca9304f270e7358a1b8e09e958688cba1e66aacc88197000e85c7f88f13e67c8c28f25e4eff0f8f483e1cbfa0936838af5e173616af4b6689fa2cf711df5a81a821f33b21428060a695, 0x403c4f99f230a3c9793bfc3e3d20f872f850cad2bb74e824da0e2bd785cd85abd2d9a27e8b23beb5035043e6ebc31dfb3b077bb3b1b6d34e6cb886f8ff2177fc8b1b65c0030a6276bbe440029304f273c800073e73a5cd0d, 0xd61c8d00bee65c0000de2ad2ba5b11615d29d07a1711e3fc4f91f277b9ccf928517f8807a41f13e02d5f3f2f851785ba257657d2857f304c1829ae78eb5237997762ea1923c78af000d09a4e6af1e0034ae0ae85c478fbdc, 0xb8d6fa88517767a5000814b7d6f800e0e39472800eeaf8f88f81e41c4f91a017f3ccf6d32bd5fb2f8e6b3020a3d736c7029c35f8b3f6377858830f8250415f273bbf7e40040dbf2af566410bc20034ab7f11622c00716, 0x68b42b459c4ec4003811c4388003bab74c15c61ae791bf2f1f8af147a86e38cbb80edac058f618263a39caa9e91005e190f7fbab55f16ad8aed60abb1779078938c9472676753f68c009165f80703921cb6a3a32dafa5127, 0x7701db9cf4880243f56f5c24f037b10c90bfdf2208f824e001e3f14ef0bf79caa9e91c55ea3c37fbac3b0eade33829ae3e581ac4064c1513fdf0b623f4e677ce88f8a5d365eac415c68b145824bb1e01aeb9f70369f2a25a, 0x1623a03b1b884fd5bbc127ebbe3845780703921cb373f2449c006a3d4edafc9000e2bc51ea6adec5078ef99e8c1e38006adef91047c762001dd5f1b74c15c61ae791bf2f1c72eb0163c578a3d4ec304c7442766bd58dc719, 0xc79901c3b45cd2e0610e8b72cdcd4eb315e9a8f53aaf66ec0edc796000f8f90761311c4f9ef33d8facfca800c29e45aff940019f3a6f5ce65e4c00374c15c61ae791eeaf8efcf19ec2f1f8af14d61ce487c131caee1ea401, 0x20f1f8e3f1636cfcb4924dc07376779796c5d8ad1bfe183289b41213fb595f75e82377c7b8540391042a0007c6cb872bc704c10d9ff1c403b69ea732e9bac799e0a637e5a5b176bc2c4187c12820af93a5dff2e00358b5d, 0x76b055d8c1e19267a06d19472b2dfb796001dd5f1b2ed62397996dae66f1fcaa017b6f53598107f3b1f8e014e1afc59fb1b0a83505d916bc3c318816c824150003e365d82b58f33e65d3472a01db4f53cb795d67b1c0a70d, 0x57ca55398f89b215000711ec3ce4b2eb0163c578a3d47fb035fbf7757c8e44fec582afda0f3bc5dab2ccf1bfa33e5c00775e23c53b0f392cbc5600eb0eadde1dc3e365dc6435f48d5a2c5ea3fd17635c8b71d778a54ad1e0, 0xe73d21d9eb082c6fcb61e0342ed60a8c95db467cc000520b9d965b0f2c00057f757c6cb80de2ad2ba5b11615009a538c63611782893b5cf27e502a723e2bc5358711e72ff5dc401e33d87a406b84fd5bcb7976203260af7c, 0xe73d23584167fbb149b0fc578a1c84cd6f3800164b1a4e2b63cd79b000c89415aff3400352352d47a9db5f99000d5758416e73c47a13b32cbc578a401e902c5fef98779b149b0fc578a57b8798000dfdaaf15e29c47a1401, 0x4e3e61682c9847e60006b0d6309b88f3ce35c678af147f41ae13b1ae7305ba1401766597ab778f2d9e3a40b17a8d57cc67c37043fccf8fc91e6f1fb6af38ef0b61b076b056558c95bc34afb798000da9aaf15e29c47a1401, 0xf3d9dba9374d24e996841257c9dcb62bb823c30649339bc06c003a6194c416830de18780eed1e5a0001bff9e824329882d05dbc30f01bfa33e780037f57c9dd4a96ce1845bcef9e0004d9aa8fc9b3e7400775e2bc539cc01, 0xd7facf639b937b9e33e63e6c0373563742fe003546a9d54e906e000e0a188bf8dc8562bc00697c52e782a000c4585715696d2a06c57f757c6cb82a62bd2ee7fcc713e46f1fcaa01e67ccb6d3f9d965a759ec7e380536cf83, 0x13e5aa089096d4bad3be0af099837d6365a0d513b800c63877106346e8b4000739e2639f9372bd5fb3b88723d7c5a75feb3d8e0500af197c7c5c288b07f3c704f96a82215421aeb17b1253b800e73c8c73f26e57c4f5f169, 0x2d504587c101950481bbee021c35f8b3fd9c2db1b6315a00edaa2748c382aee0876f4c7e325e42c5aa0007078142d85b000c17861af6266cf86473f26e21ce791f2be27af8b4ebfd67b1c0a015e32f8f8b851160fe78e136, 0x893aa40070702404800739e4639f9372b2d3c4f5f6b3d8fafc0a783e20f8f8b851160fe7860caa342db546365a183daa6a8001ce7918e7e4dcacb4f107c633389ebed67b1f5f814f060578cf170a22c1fcf1cd5fc309b09f, 0xc6c544ce5e4bfc002053086100039cf231cfc9b95969e27afb59ec7d7e053c1a77e20f8c666afd9c0578cf170a22c1fcf1c26c27cb54110aa04386bf1dadd78090cac16425b560a3398db736fa16d98330dfaf099e46af67, 0xf3c00381f050ea3d4cd92f3b02721675200189b0cb75d540039cf231cfc9b95969e20f8c66713d7dacf63ebf029e0c0af19e2e144583f9e39abc9b09f2d504587c10021c35f8ed6ebc048653ee67e3735633b610ad6ff0b6, 0x5a26f68d79ff078b954334b6fe7c00739e2639f9372bd5fb3b88723d7c5a75feb3d8e0500af197c7c5c288b07f3c704f96a8221576b4c73f10fc00f49f3e003844c798e002052d15a20038340a3f27e40065fdcdd49b0611, 0x6576dfd00001cfc9b88739e47caf89ebe2d3aff59ec70280578cbe3e2e144583f9e39abf8613613e5aa08b0f82182f3e67851eb98655d550e425f732b021861af36acc197f1f5c7df4df8fcad707f8f5ace16d2f9d53a151, 0x2d3aff59ec70280578cbe3e2e144583f9e39c306541250e4d84fbeec30d79b576bf063330ce266ce5fd3bea8d52deaff6aa6c1e7b3c67ccc1e7d47b2bdf571eede2b5a2c73d059d4629dc006ae4628c4003eed63abd47ae6, 0xe2e144583f9e39abc9b09f2d504587c1019504943ed6ebc4240835e6d5b66ff636c59b9b7d13729eaa892e609792f909214e4484f4a6a8001c1909212001c08a794f00027ca899c9ad7f80060b1cfc9b88739e47caf89ebe, 0x2d504587c10195049439096bcdab0ce266ce5ffd0e365a0d513a4d62fe0039cf131cfc9b5f6b3d8fc8f95969d7e053736facc198754e79221e840010535528f548001cfc9b88739e47caf89ebe2d3aff59ec70280578cbe3, 0xe1832a09037c178613bea88c3abf6713613e5aa0885550e425b5089087469674d687fe7fc27a2001c14880898542240060bc31ce7898e7e4dafb86277d51c4391f2b2d3aff59ec70280578cbe3e2e144583f9e39abc9b09f, 0xd5fb38220bb3f79f33bea99461772f93a9805dd16356d282beb4daa3d87af911ec001c2265977001c0b8313a2740038285d2ee3561505d00039f93710e73c8f95f13d7c5a75feb3d8e0500af192ffd25f1f170a22c1fcf1c, 0xd67b1f91f2b2d3afc0a70c26c425b56afd9dc400af197c7c5c288b07f3c704f96a822157a4c3f1950481bf526ce1f46e6ac8c8dd1af9a53b92b22310d9960039cf230a239f9372b2d3c4f5f6b3d8fafc0a0b0e1bc41f1f17, 0x1ce7898e7e4dcaf57ecee21c8f5f169d7facf6381402bc65f1f170a22c1fcf1c13e5aa08855021c35f8bee152436231d99e788d26336b547640070510a214004a66e8d7f4463c685a2f7db8dc47aa400739e2639f936be, 0xd9d88147db32e41725224c001c08b917200039f93710e73c8f95f13d7c5a75feb3d8e0500af19e92f8c2ef170a22c1fcf1ce1832a090378c38775793613e5aa08b0f820fcb0c60bc62b413a6a9d27ab042c6434a766519d9, 0xd5e27cb541161f0413a60fc14fb9b13a4c13891bf39e6038a1543346ade8edbe3cd108b1362c270f5d271a4a15760455800d5c929250006ace031e6496dee57536a3d49e8c00630d56e9232000e73c8c73f26e56fbb89ebe, 0x160fe78e09f2d50442ac3ff09e7c2e83fc15e8987c1019504943b5ea34765262748c9aa7498abc46d65cf609c52df9ab7a3c79a21c2342d162ac00739e2639f93710e47caf5f169d7facf6381402bc65f1f170a22c1fcf1c, 0xe39c306541206f82f0c277d511870e909d5fb39af36ac1e2ac220bb3f79de5193a2eed5b14e9773c2ac0060b4ef8639cf131cfc9b5f70cd505ff0eb6ac1f32f88723e565a75feb3d8e0500af19e92f8c9b109d5fb3b8b851, 0x2d3aff59ec70280578c97fe9382f0c70c4efaa1f1f170a22c1fcf1c26c27cb54111950481ba87212fc9af36a8c3e88f651a59d358558ab001e8873f26e21ce791f2be27af8b4ebfd67b1c0a015e325ffa4be3e2e144583f9, 0x2d504587c10d9c1546541250e4240835e6d582b07cd687e6e81fe75498d653a60907e003c4e5f1cfc9b883e3e73c8f95969e27afb59ec7e2e1475f814160fe40af193f20fe9dc292e47640061d1cfc9b88739e47caf89ebe, 0xe56fbb883e32d3c4f5f6b3d8fc5c08051d7e050583f9e1babc0af19e38fc59fdefbcec7057e943d80039cf23c3a2acbb0e7e4dc4395f13d7c5a75feb3d8e0500af192ffd2705e18e189df543e3e2e144583f9e39abc9b09f, 0x9c179c5431cad36a8f51ec001c1b571ea3d400073f26e21ce791f2be27af8b4ebfd67b1c0a015e32f8f8b851160fe78e6af2d504587c10021c35f8bee6b2e79551ec3758271c2744d6c4ef3172643290f6000e73c8c73f26, 0x27a5d8ecf89cbe04386eaf7e24d84fed6ebc048b5411b8e6e41facebf56ecf6012001ce79197627a39f93157e20a1f95f13d7c5a75f89f2d4fb9f1eb3d8fc5c080510282c1fcf0dd5e0578cf1c7e2cfdaf36a3d9a5f3a9ba, 0x61f043058ca824a1c84810c30d79b561d15655c092e61779f3104d59c06e53a1baceb825ac81200182f9cf131cfc9b5f6b3d8fc8f95969d7e05386109e200578cbe3e2e144583f9e3832a092874ef8635417fe9387455957, 0xf13d270c9b9f420fc000e7e4dc439cf23e57c4f5f169d7facf6381402bc670c60be184253bea82ffd27c4e60025be8090004ee39f93710e73c8f95f13d7c5a75feb3d8e0500af197c7c5c288b07f3c7357f0c26c27cb5411, 0xc33898b717f0018930bb7a2dc0038196e15600073f26e21ce791f2be27af8b4ebfd67b1c0a015e33b9b7d660cc3e133c83fdb3865311b92210b41f800dcdbeb30e79cc039f93710e73c8f95f13d7c5a75feb3d8e0500af19, 0xe32f8f8b851160fe78e3ee021c3757bf167e048b64126210355ec10e51b381b60b5bc328f009f314f9b0c35e6d5b6455938c3389b1b62b6cf8c5682cc6a982b07df62fe4514a37a638c7e6d55ebfa0711176e09f1d855800, 0x1cfc9b88739e47caf89ebe2d3aff59ec70280578cbe3e2e144583f9e38fb80870dd5efc59f8122d90498840d57b04305ade3607830c35e6d589b1b3675a0b31aa5143b200073f26e21ce791f2be27af8b4ebfd67b1c0a015, 0x1cfc9b88739e47caf89ebe2d3aff59ec70280578cbe3e2e144583f9e396cee385d996001bf301c158e724b488ec001b5b6fd4ac0400616c12d653b800598d528a24c001c8f95beee27abf5f620948b9947b2b6436ccf6000, 0xd7dacf63f170201475f814160fe786eaf02bc678e3f17dd79a65ea8001c5d730bb3f79f251cc00ba6e50a677ad2cd99a697bcc0032f8e7e4dc439cf23e57c4f5f169d7facf6381402bc67a4beed5eb9947c76996c86e3800, 0x9d936514b8cb0bd080013f28c5d911a45e7c000e7e4dc439cf23e57c4f5f169d7facf6381402bc6614821f12fb9f1f17020144583f9e1babf8e3f167ed79b56a82af28c5d911bffaa0007391cfc9b883e3e47cacb4f13, 0x2d90498840d57b040c53e6296eaf05ade3c027cd86186bcda81fe1d156767a4f8985397c109ec4989dee3e7c0bbaa190f9f2af7988891100027f95eafc79e86ddcd55857194eaa3d118e5a1111f4444088800cd99d77dfa2, 0x14db39f73e3e2e040288b07f3c3757f1c7e2cfc0916c824c4206836c16b78651b03c0daa658218ba9d66d0d41515c0f60001cfc9b88739e47caf89ebe2d3aff59ec70280578cbe3e2e144583f9e38fb80870dd5efc59f812, 0x67e048b64126210341b056194629f360b3607830c35e6d47b1730bb3f79f3104429b417421a76cef17410d3b4295a59b334d2e084000e7e4dc439cf23e57c4f5f169d7facf6381402bc6488905cc1be8559d9e938772f8d1, 0xcc197f7d0a6c3a2acecf4904255d47a2ca0b9f3b605d1127ef3bb56d282beb4daa3d6084000e7e4dc439cf23e57c4f5f169d7facf6381402bc6488905cc1be8559d9e938772f8d1d9cfb9f1f17020144583f9e1babf8e3f1, 0x4c46e61685d001c8c28eb3e57c43639697c7afc6a8a9310050587832216642e8001cfc9b88739e47caf89ebe2d3aff59ec70280578cbe3e2e144583f9e39abdf7010e1afc59f8122d90498840d57bca3059b0c30d7888905, 0x67e048b61e03146c1f341213e52d882de7570355ef28820087b5f83199867133670bb8db159d95a0b307b138c1f7d98e55eb3a7a809000e47cacb4f107c633028f6be27afb5feb3d8e0500af19dcdbeb30661f084173c85d, 0xcc20873ce196582ac003e3e91b9b7d660cc2085413225b19e70cae75216cc548002cbe6e11b10194f75de1e004200305e186bcda873f39e4dc4f91eb3e57c40086be0a3b1f57bee2d2f8f8bebf029c340a8b0e32fe78e3f1, 0x10254084f23c3b8db188cd338332b021cab45d86a8f600035c2f42d1aa001b560ac4cd9d9db20d59773553605099f31eb7e19800384f0ae21c8f88f14ec25978af42803ac39df197f41ae13f56ef02c613748dcdbe854e60, 0x1b9ab0ecb3bb3c3d8006ae4c876400707d5c28888800e0e32c65800c17861af6266ce04bc0f36e83d205abb2d88f486540f0ddc4789936dad20d5eece06827e8b6cc477d6a06a087cc8061475e18efd9f171fe4eff09c3b0, 0xe73d22134010438f9bf63d6b39d4b2f56ef0b258d6787a86e13890f2d86c362bb582b2ac64ade1a5036fb2941f5368f6000e2204ba4781d988079b74116aecb623d219503c37428e4782f0c35ec4cd9c7b6fa19644730360, 0x7a9ac458c16e33d09d9f484e3c68359b884d004b2c27043d598d63eef0df964e3d6b39d4f63bcd8a4d865109578a1c4fcab81a5d175ddca3467cf6000c17861af67c6d5c47a13b3d602c60b6b1e79c6b8cf15e28fe835c27, 0xe4c39d3b41cd89b6356a76001c2b84eb1d60f3b930e77eaff3670510688ef8cbb0e93e139016877bc38d56d98484d93241413efff6830f61cf813b000962942292640019f33c60bc30d79b5715e29ac388f39e78ff487bfa, 0xe57c2b84afc66897eba320001ab92fa5f0010297e2fc001caf857090a3c5789f277f9c97672383e12c60e72c477c67a4f8490aa8c007022da5b4007261cefd785709d63ac1fe0514ecf791c1f07ce9d80070ae13ac7583ce, 0x908f84138447c13f93213d996f800013b2a94ecb9173dcc0130732063601a6580000bb9b0461ac4edd003000dcdba37500400a01b766f0ddc014000514a1d049b09f6bc5b4ce2a36b385b14623640d89bc6acd26d81f0000, 0xad20038288d11a00381a0c418000f6713d9d20c1a719e93d2391f32e8fd049b60b212dab9b0b576428440851e21c9dfe1f07cf2c73c67c7b895c5872f4030a195d9819f0fd1dbd213fb5baf0c77ecec0655167c586128276, 0x7c197f1be3ead2df8a863d9fd0a5aca842e64f49d671d2f4ee1a8274192123c24a11b271f0000068ec38ce0b7642073e678c30d79b565fc6f8f9bf63d6b2a130b671d2e5be7f42927a4e8b953b97809d064848f092846c9c, 0x90835528176cc18777d0f60007b391851e27b3b3e678c17861af36ae9120f99516068af788747e33c9f9b7419622d4583dce92ff1f1136212f49d920147695cf809fdadd6840bb07cfcbfaf40d85031d0432b7ecf9acc0cf, 0xdcdbe85b660cc2942d50d62f12b190ad7ad971c00619cf7e8b7f342d136a80032b65b9eecc800ab5660f3569000798f2e783cc00009781e6dd07a40b5765b11e90ca81e1bb05881213c47918511ecf83a48cf96296131598, 0x765c9d00a3b13fb586575a7f8ec3af40f81a4e06386e410fda140f6c32f836c8cf962f86b4d99c419dee3e1d2ec352565e6319aa07b000642b5dab56cd2eb3dcf629d500000260f4becd17e2cfadd79800723b321470ccb1, 0xb8f8282a356c78e0344342f45a2da2b93df791b11b6d71addb52e2472ae6b2dea1d48d9f515e60003e8cf89fb8e003838f41e800009483e9182f0c35e6d5c47c0ec4d9dc4f91d16e6dd045af1fd980d15e8517c44d884bd2, 0xb8f89b1b3676a8b43cf800c3b82f0c35e6d582b078546fc9df546d8002cb0f679f000dfb0ce756b2e7b1c6246f789fa7384c92d5b6c000e2bc51ea0f833ceeb54000e28f8c09748c17861af36acf9881960f4c339dc10e5f, 0x6ade8f1e688685a2f7db93c47919c6b76c48e71cd65bd43a91b3ea21700030c60bc41b63d0800c17861af626c6cd9f542d0f3e0038a3e3024597a460bc30d7af379fdcdbeb306610439e70cb2cbcc00009748c17861af79f, 0xf45a2f7db4572788f2338d6ed891ce39acb7a8752367d443d800012e9182f0c35e6d43db8cf42767dd7bb1657c7cc80af16163cef8af140d700613f56ef179854e1df3e7b0a90b819e086e3f96cbf8282a7a1d509ddbf677, 0xb7d27d197a500182c09732e47c5762742e29007584155bd861aa277e77c65fd06b84fc2785483e90dab1e348c72a47d24da4522ec54583f4800357229452002dddaf17634a6afa4000d7b3be5f6d58282a356c78e0344342, 0xeadde1649522e1e5b0ebd4e13c2b56c83c17861af6771ecd50cfa7713eec49b135193079de40d2d863d1cbed82afd8a5bc6e43e91ab694d2ee784b1d05fde94aba910491abd2000025b13a13e3c17861af4dabc02ec54767, 0x84fd21f18212e054b0eeb0eacf5305b6ac31e93d2e0a6fc9dccf41e13eed4b5287bb9358697a4000d513bb7e6038e5a3b48d0fa91a8659f4a00009165e65c4b5af23e2bb13a1714803cef8cbfa0d709fa43e304397cf66b0, 0x1c578a6b07f4f520a8ec31614a06bf77ec8e7d3000c16b41b3e20cbf861af36a6fc9df3ab59c71e85a1e46c9edc9a6350685a1f516a071be840061dc30153d0fa1000048b2f32e25ad791f15d89d0b8a401e77c65fd06b, 0x83cef0b6415f4d3696f0238cd10bd3b01f51a1dc991ed1647800715e28f50dc10fcbfac08f1c4f530c2de86f03f9388f0003886a4dc10f232412557a9001c1c8c919001a91a8659f500013be6c687e9c007a6d9dc4c1a7a6, 0xdd1afe3cf48003136aa6c05c233000cf92ac87970001874096c4e65c8f8a165e2bd0a00eb0e77c65fd06b84fd5bbc3d4e25ad756be317120fa460b6d5860f61522e008564f96f49880879b8f4382b1c99f68e27c9b0c9, 0xc30d79b561d23d867136366cf8c56819e6a907b0560f13eed4def772d478143aeb7784266b466d58dd2537a4cf9a23d532c5209abd591e000cc97adb6f5600381a6a4d40038af147a8651a2e8b712467564aad5443f3e7aa, 0x4b115a33000025d2305e186bcf8f996c42cbc4b91f3be33d0b5af15e29ac1fd4010d709fab77823db9b7d0a9cc198410e79c32cb08f000025b1399723e285978af42803ac39df197f41ae13f56ef0f53896b57c62e3a460b, 0xe4fcdba0f4216bb3367723a2cff09b1097a4ec900a3b068145f11f13e1c789c09fdadd6840bb02a1b6797ed0c3389a1430e410d9dfb3e68cd8771b6313385bf050cc37b5806aa1cab447800742dcdbeb306614a19e5311b9, 0xd79aa17f907d21b5416e21d1f582bd4e9c9f9b741e842d7666cee47459fe136212f49d923b068144f89f013fb5a6b0caeb428440f2f7c30361f83b410bfdf35c24f7ea800012907d2305e186bcda88f416e21d1f582bd, 0x6bcdabd67499630fe1a99cf5ad674be23f5cd8967ad0f58003d72003d55fbd7000e0d029002000011cc1604b97d5f8567ae001c1f570ac158003074853c9eb400706d5c790f2000025d876260bc30d7b136366cfea9687ac, 0x48d8b31062e556cd996a93bbdebc006ae48c9180001223dd87c0f36e83d205abb2d88f486540f0ddc4789936dad20d5eece06827e8b6cb477d6a06a087cdd7863be2e3fc9dfe1387c2ec0a560b102284a8109e461445c618, 0x16aecb623d219503c37428e2720d1d93613fb381a6d6ebc31dfb2bda2dd6a06a08e3fc9dfe60b102ec084e186bc9dfd7d69f605e3a48d5c323540060bc309ddf3483ad32146b28487d35411fb000182f0c27702520daf4b1, 0x4760d15e8517c44d884bd2765c9dd815013fb586575a142205fe75e81f0349c06e410f9bd66e6df45b7306614a19e46a99cc150fea3749c33ea931258c41249bf0b8001b9b7d661cf3c4791851025e0730250403cdba0f48, 0x81a7c09c19cbfc31c3720887e551fb4287cdd273016f4f7898bfefaa86d9d7f8542898c4f50cc1ab5808f000d5d02b837023de80ca3cf81aa00009483e9182f0c35e6d42e08f761e23e07626cbd9dc4f91d16e6dd045af1f, 0x6d5358a21392880004f8b8c17861af36a9ad2f0cf9a027589b733675a0510000b802520fa460bc30d79b5719e23e0762713e4745b9b74116bc7f662bd0a2f889b1097a4ecb93a014765404fed6195d68508817f8ec3af40f]
private def sub_c_0_2 : List Nat := [0xd709fab40d1950004f97484dcb1ea6186bc9c7b694fc3389b0ee2b6ceb41aa171c145ff079bd5d6e789d1a2406986864f76fcb473e592bfc00196290b676480022c3ca2a26026100092930d92406003811a23440004fe0b, 0xd9bc578a6b0e23cf1fd3d4d622c60b6ade85d878d06b2ca55a009b084eef3ab6c526c4255e3ac2888feff11e00004a4191ed9bc47b0eb082c59705b6ae902c45c1b07784249b156e2bc53a1401d8aaf2ff3d5d63cf38d3fa, 0x2febfdfb16f199772b027b1ab50cf515200182c5c1b002520fa46186bcdab996c42ca55b89723e77c67a13e2d6bc578a6b0802ef1fd6c526c32835abc13f08e1398ebcc5d054f9f2a433ee3ddc1520005c012907d230591e, 0xd61d0b66152476478000b8c166c00948323c2a60b6b0a2cf88d565fc30d7b6ce60df58acd16266cf8c791851e8fc4393bfc3e3d20f872fe824db6b0b57a427f682087ccc3ba16cc4030a38f1742a04e366abd6d4ec3ad19c, 0xc30d78aa27bcc197f7d13ac3a150d11527c1d2658d696565d86a6201ec9892c43990971d254f791212ca90003f67f70e5c700186305b5e0a8f9a06812907898bfd436cebfcf56311aa332b015200047809483e902a60b747, 0xd9bcdba08b5e4eaf51d8517c4ec09b3d27f82c0a809fdadd68f8138339d7b978c7850fd8b7952bb85cb7360f23c000096c4f03d2388f230a22c0f872fe27d049b6d6e6c2d5e948357b035043e619503f05bb21024268b3e2, 0x102541f3f5e29431dfb1522a85573065fdf44eb1b46ee92548001382a5b98b693a2e54d8a9000c6dd24a965fc1c4ecb9c35a6c33ca90002745ca1ad3619e548000b802520fa460b6d447bb0ecbe23e076272b403c4f91d16, 0x907d23058b823c54b996c4e13c8f56f42ec3c2b8af14d6104e009b0152559ea0b1779b149b109578eb0a227129f8d854800907d220b710e8fac393f36e83d085aecce4745b66bfc26c425e93b2476145f13b03e04e04fed6, 0x2add5bbc3d484c2a70c35e6d49df1b1ec4e20858d2c9f2d97eee5af353ea08f1a5d525128fb67d44c071063c6a2d23231520010296a9440018db11631c5ed9f4d8b86f19df1e7a371ba2345b4223c0035169372a2e000012, 0x7a909854b6ac307b138821634b27cb65fbb84e8d4b54a6d883d090f3718e68d347686834fdfa7d1732980919c92b540061d02520f91eb0e2bc5388f42803c2785710ec259458e0b360ef362abce9032b9df197f41ae13974, 0xc4d8adb39a8c62b41aa0f8c1547e6b1bd27468bb6a619f82b253ca521a548006e6c1f47c00152c3bc8f88ead025d2384f0ae21d84b2eb016382cd83bc26ceb241f15e29d0a00ec557832884f3be32fe835c272e855bab778, 0xd10d1745a9ef56b5400282644b61b06ac6e99f173d922ac00384f0ae2004b91f11ec259758715e29d0a008b1c166c1de6c5e77c65fd06b84fd5b56f4826ceb11fbd413e77deaf7c906af084956153861af36ac3a5496ae19, 0x172348848fd714ef0b61e076afb62e935193078a581f81b451e32945807dcae1fb9a25150a22294b5546814500171a9095c2b7a2cae000e0456cad800e067dcfb800e06b0160000e0e3f47e800c33aa973a90659ab2537a4, 0x6e9aa47b3542a400305e186bc04855952c3bc2785710e47c478a7612cbc57a1401d61cef8cbfa0d709fab778d5a2c5ea42615320fa436ac3389b1b62b6cf8c5683540ed82a8f97f73c5596ae7cc6edf8879b86e98f4b86ac, 0xaaa001b50f6f51a89a8e4668ed23375550010980973be47c478cf15e28fe835c2728ac6b84f0ae21d84b2f42803ac3ab7784e27b164f96163d2010e0bc30d7855e1d6cf8c568152d58c24ae170000cf15b5b22b80032fb5e, 0xe47c478cf15e28fe835c2728ac6b84f0ae21d84b2f42803ac3ab7784e27b164f96163d2010e0bc30d7855e1d6d5557107a16e982b1cfa868fa8bd3b01ad20032fb5e6d454b49d55f4b8282a37e6ac9df3ab59e9d8e324b45, 0x6a9e953be7723cd58a2800c17861af0121575a7111706d5c8f88f61d602c78af14e8500784f0ae21cef8cbfa0d709fa442628a08718c64f51a6c5c6ab634597ab7784e27b164f96c41e85bc639f4ed1ef30002e10980973b, 0x16aec840909153862aa9526cfab2a02658aa610d2d9e85233ca9000025d2305e186bcdab84c26e47cef85715e29ac388f107f42c78cf42ec21ae0096584fd5bbc0abc3a514f6271042c6964e5ff2c5c2b4e22c63193d45e6, 0x4ab3f8bb13e2b14ecb80001b98c5b0464d56d51b12a32a40030ee0bc30d79b565f2a58c5b3c64f50d53d2a77cee4788f000c44479ab11e00197f0e945d6204b997470a32c7a1749e902c358710e4eff0f872f7cf82f9b741, 0x152da88f2504c8550a91706a89d18dd1fbb85c88f00028bac409732e8fcda41eb0a2cf8b887277f9d0ba485115382fa0f4816aec840a64276551284b17c1b311dbd226c27f66ed6ebc31dfb3b0c30a8dac973c46d88d3d01, 0xebc31dfb201161c4393bfc3e1cbe143b0195459f16ce4a09da423e108932ca9000c3a51758812e65d1fa1749907d23586cc477cdba08b57a44d84fecddadd7863bf640214458710e4eff0f872f85182dd9081a2dd69f12bd, 0x3e1cbe143e7c16ec8408a1213459f10a96d58608f620b3295e7f59827c56067c2987e54b2ffa1f505c89d63986ad1d06fa7ac4c0743b93663a2c8f000d63ccba3851963d0ba4c83e91ac36623be6dd045abd226c27f66ed6, 0x23c9892c4849fc940bb13e2b197ecc1e431833e1ac2987e5ca9d9558f26eb1ca0dac51e030e3cc92c048f000c3a51758812e65d1c28cb1e85d25f0483e91ac36623be6dd045abd226c27f66ed6ebc31dfb201161c4393bfc, 0x761c4393bfca2cf889f158a765d8bc67b2e0003a12624b1210a900028bac409732e8e14658f42e92f8358748d9880458710e4eff0f872f851d049b09f907b351dbb0dac529f3e0be6c2d5d90811424268b3e2d9c2a5b561d, 0x7ec804288b0e21c9dfe1f0e5f0a305bb21024268b3e2153861af3e0e932c48f6e6df598330a504c85509d9722a45c27f1e645b4ee605991ad6a86b000d6320f99747e85d23586cc477cdba08b57a44d84fecddadd7863bf6, 0xe65c4393bfcec982f0c35e1ad899b3eac1b9d1fa1736e83d205abb2102427660a934f875af91148d31e1493a3d80037360834e0033c67c6e847800145d6204a41f32e8fd0ba46b0d988ef9b74116af489b09fd9bb5baf0c7, 0x6cfab08f262d61d23662010a22c3887277f87c397c2867694241a3be6dd045abd226c27f66ed6ebc31dfb2bda2dd6a06a08764205b5152ec87b1ba62048d8d9aa31ba3f58106a1c8da7b00070642a834001450a3ac758012, 0x1607c397c28c17861af0d6c4cd9db06ac1b8cef0cf4126db5b9b0b57a520d5eecd13f4591df5a81a821f3909d9cdab102460b18771b5606a88728fd5a6be8346b97742a00305e186bc35b0c945d6204b99747e85899b00dc, 0x5a069c65b5f34b29054800c17861af0d6c4cd9db06ac1b804ba4145d63ccba3f41213ac3887277f9d0b66483a2c14454f6442add0d3e1d6be445234c79484e90a80028a14758eb0025ccb887277f9d90f6747e85d2366201, 0x3d967bb2560438836ad05e1af0e4090003b2997561ec00182f0c35e1ad899b3e1928bac758012e65d1fa1748d98804288b0e21c9dfe1f0e5f0a3a090916bcda41d16d9c2a5b00dcd587659d91e4b07b10ad01b3d3f82c1b3, 0x2673b454800c3182daf012e9120ca2eb10a3ccb582bde21d1e8b6cde4fcdba0f4216bb30583fc26c425e93b24028ecf809fdadd6840be7e5fd7a06c2818e821fb3e61ad867133671539832fefac3b8db18ad06a89d18d8cc, 0xe67afb59ec7029c7391810d5fc35f8b3f28a5d8ad1bdbde51400461a3410ca28006bedd08f6433722246b000e23c4f99ebe7c68076596ce19c8cb4eb3d8e053c1ed9e92d57a90a95a1ab1aa11ed526e4448cc000af9d32bb, 0xd45d39cce43cb8d686b0006bedd354e0d6a83300009fe22f8d00ecb2d80dd5f7232d3c4f99ebed67b1c0a783db3d25aab9ec16049ac8cc1ada4ca2f73c76d1d0aea2cb8e641b800d48d4341215000f8d97711f2a80765f13, 0xe67afb59ec7029c73c0c1257d0446489fc5606c2a2ce2d9b67919696aba5f11615009a53498d60ea1ffd46a2e9ce6752f54c1b98eaa945000da96e1aea2a1fc00703e0ad5c829aa0ff8987a99b0eb0a43a800ee78eda3a15, 0x22d3a41b800e23c4fbaf33d7cf8d00ecbf03e55fcf1c8245b386697036cbb59ec7029c8c086afe1afc59fabe7cbb82088c913fd7892b0f820aa8b4b9e0a98af11615008330a2f52153ab0a2800e23dd7cabf97c680765f13, 0x781881bf6febb696945001dd5f1b2ee23e5500ecbe27ccf5f6b3d8e051fcf1ce4604357f0d7e2cff15ed9e93a50b4f8315fe077001bd2ee782a622c2a012092be2d9045f2f0c192b398789f821d795512506e515bfa95, 0xcc7556aa8006d4a18844d7210000f0310ea5ab1d330d3bb4ca65800e22f8d00ecbe27ccf5f6b3d8e0506570c3c027d97795e39c8c086afe1afc59fb1081a5a4a299b59d9f195ae6c0d184001b9112b38002be5284526d19b, 0x18ac0de9773dc47baf957f2f8d00ecbe465a789f33d67afb6381406e32b8601039fe078e32ed5fc35f8b3f6210355ec105fc0130ae220a8d57a4ed9f07a5057a758c2332659e013e5b33b8d60ea423d46a2733a97aa60d, 0x15e00388f23e278afa481b0a8d574bb9ec4585402694eebe05f1f95e66cb900bf9d67af8086afd965a78e6c7029c376cf837e22bd9f837194c438640d2d8780e7abd4ea27e082fe8c233265d55d2635ba7075211a8bd4037, 0x8a50a4535aa001ab2aad69001c8c28f13e57cc7a2727e4bcdba0cb14caff3a44833e22d68b3bddb276280d55001a4c6b2768c2e61ccea7d45a9265800d262bf2c645d489d75174e8c20037db84706d0b46275000d69ace63, 0xc57c441bf1fe27cce0e516e4614792f277f87c5deed9e83a5c0df4826db5b6689febc4979b0b5764285ee4b1e92151aab9ec458540269419932eb4ba626627a2842c34b6a83b878bcd7f8006639f6632f3000e0a1dc3b800, 0xe4eff0f8bbddb3a5c0df483e1cbfa0936dadcd85abd257bb344fa3beb5035043e6555d7892bb0294eca58f490a8d55cf615009a5305b7f22c23274c40854a489ef8086cd0846a0c8fee0f23b73c909daf363ec7a6af03000, 0xc440134a13a34a68e538c3203b8215ee000012c3c51b86a7e370000e0e404808006b2aa89b39ec6f8f5a1608c91a932c398f259f1bf9165253a768000024da9bfe3ec1000315f1106fc7dee5feeb3c4f99c1ca2dc8c28f25, 0x13ef711df5a81a821f32aaebc31dfb125764ec258ecee92151aae22c2a0134a5feeb381b686e0b541dc1f42b2866021b9f89de93525c8c0f81ee80eac30851c18d3da7a0038170628e51c007050f61ec006ae49a9340001b, 0x8a53e81f1e515095e77cd23f0cdaae6e0001c22694d2001a50a1980ab87e2ff4ef8a40fb03000009a5126a4bb357f80062be220df8ff13e670728b7230a3c9793bfc3e2ef76ce97037d20f872fe824db6b73616af495eecd, 0xf7407561d9e2400388f1306fc7f99f230a3c9dfe1f07cfc97a462ba7a33e0e5163e2ef76cbdc477d079b0b57a44db6b6cd13fd7863bf6d2e06c92abdeb503500f2f850ec9d84b1e9215311615d28610a39b3c0dd94f5a4b, 0xe4614793bfc3e2ef76ccb1765d262903e9de7e3af0c77eda5dd8180d2850cf83e7a7a33f11615ecc957034fa6504f6ac79f001c478ff13e670728b7230a3c9793bfc3e2ef76cf36e83d205abb27b92c7a4c62eca92e2907c, 0xbfc0034a622c5606c2a35506fb8389711e3fc4f99c1ca2dc8c28f25e4eff0f8bbddb3cdba0f4816aeca58f498a5e7e2ad010f9e7c0001b0a9c4789837e83c7f92f4826db5b99c1c57bb344fd167b88ef9b0b57a5d6a06e2b, 0x6fc7f99f230a3c9dfe1f07cfc97a462ba7a33e0e5163e2ef76cbdc477d079b0b57a44db6b6cd13fd7863bf657bd6a06bb27612c7a481b0a8d574be22c2a0134a6e0e2450cc079f49a92eff48ca02ca0275959e4794fc558, 0x403051d93b0963d242a355c4585402694bfc12c3c452318298f224d49775cc214736781b701e515095cbbdfe001c5791851e27caf92f31f03c9dfe1f1907459decb1db33f370000764f4a2ad0109c0c04f5d7bae00388f13, 0xad954a429f8438d5236d5410c17acce20aa40000269449a92e7fe06001c4789837e3fccf91851e4eff0f83e7e4bd2315d3d19f0728b1f177bb674b81be5fd049b6d6e6c2d5e92bdd9a27dee23beb5035043e6555d7863bf6, 0x7b88efad40d410f995575e18efd892a018290a1d94b1e92151aae22c2a0134a5fe2745c8d29a3c0d54bb376a3b29565cd9166c5d9946e08a73f8f5842ab93c0fc552000ec9e93e7e23c8c28dd78ab4067fad30602783e1eb, 0x723a934660670863313c856a932c0060cc8797980e06001c4789936dadb344ff5e24aaf7aced0bfc0034b81b6b3c4789837e3fccf91851e4eff0f83e7e4bd2315d3d19f0728b1f177bb6797f4126db5b9b0b57a4af76689f, 0x1c4789837e3fccf91851e4bc9dfe1f1e907c397f4126db5b9b0b57a50715eecd13f459ee23beb5035043e6d2e06faf12576428715cb1e92151aab9ec4585402359aa57f8664cbad24cc4f3a66cf143b9e3bc821e32264e, 0x57bb344fd167b88efad40d410f995575e18efd892a018290a1d93b077b2c5cf7121a82a05d916b2b748c004becbc48004e9980dfc9e9e5c87b8195980b2bc48002926fa44a74ed000164e7d972bfc002f36632e4632c9d52, 0xeb5035043e6555d7892bb27ceef715cb1e92151aab9ec2a0134a6d9a7a33e65e0baa49daff18c14c7911524bc26d536871204b228f28a84ae5de65800e3fc4789f33839c8c28f25e4eff0f8f483e1cbfa0936dadcd85abd2, 0x294f9ddee22d2998f09b549147952bc702713eeff13a34a68c6797794e406a9000318298f26136a9228f2a572ef4f400037e3fc4789f33839a5c0df230a3c9793bfc3e3d20f872fe824db6b73616af495eecd13f459ee23b, 0x9092283d354c4e1e8001e54ab0d89c4fbbae696eb8000098540d854c56d5788f49e461441bcb1e3ef7389f33839b351de9773dd055ef25e904db6b09febc49793bfc3e27c397f3616af4a8b75a81a821f32aac17b429ebb0, 0x6f4bb9e06fd078ff11e27cce0e2bde4bd209b6d6d9a27faf125e4614793bfc3e27c397f3616af4a8b3dc477d6a06a087ccaab158546ab82f682018290a1d93e777b2c767749c458540253daa4d7d90d9319f10025dd7, 0x6f4bb9e06fd078ff11e27cce0e2bde4bd209b6d6d9a27faf125e4614793bfc3e27c397f3616af4a8b3dc477d6a06a087ccaab158546ab82f6820182932df0c28963d270a8040f4350540bb914d530998c642b5eb807a, 0x16af495eecd13e8efad40d410f995575e24a31dd962b963d242a35573d88b0a804d2982f6807a118108128ccba412ea91e54ae956a7e77f449d4f5b429199a043085d581e80053dc2789cc62d76b560aa90006a8b3ebe53d, 0x81a821f32aada09dcce3546b38e0a53b21438ae58f49c2a0134a1e515095f06e1a3189d52c08c6ff8f6268778a51e49d5d7001c441bf1fe27cce0e516e4bd23a0bdc403c8c28f277f87c4f872f82932df0e970364db6b736, 0xc70e0dc268c6844d9cf37f22de7e26f4e0f18364918cf4200343e866e7e7c00627c34dd38900006fd0788f13e3fc97a413613e06c2a733839b35ee23b7601eb4bb9e57bb5baf125e4614793bfc3e27c397f3616af4a8b75a, 0x477d6a06a087ccaabaf125764287158546aae7b11615009b413be386a8e0da1dd7e24e13d0fa4d182331a342c83bedb5367e9d91b5168674775c00359c70e0dc27a4d198d1a17a1c83bedb5367e9d91b51686747e8400359, 0x6a8b3d31643318b5ebcfac000d5409359e23c8d3be38c82d502f712c40e117374ec92633d0fa7000c856bd70f420034b81b0f4d641bf1fe23c4f99c1ce4614792f277f87c7a41f0e5fd049b6d6e6c2d5e92bdd9a27e8b3dc, 0x13e8efad40d410f995575e18efd892c28760f9ddecb1e92e7b11615009a53d3fac6e8cadbf2935cdebecc4e9300cd86790dc4fa4e5cacf28e6ccd2cd49e07ac9c57b870b4c43d24f4e0015eb2b6fca4ef7faf00004b1067c, 0xd26dd75613313ce9a76c505701e247c8549bec4007a494c76584688b00d09c6e52f600031581b0a8d56eb812d2e1e9acf1106fc7f89f3383945b92f48e82f7100f230a3c9dfe1f13e1cbe0a4cb7c24db6b73616af495eecd, 0x907459de81a2a114fda0006aa049acaaae23c4c9b6d6d9a27faf12518eaf68b23beb5037a4b9ec419f1aa2cff61ec7d918cc79ecdc2652c8ad09cca15cbdec400347691953d98009095e41f7b20002849b711e26af766e77, 0xc2a0134a7a7f62cad737b5a7b8e389384e9d924c67a1f4e00389abdd9a27f6b516477d6a06bb0e46145cf3746fca4d737af9d26019b10dc4f2e567947367353da1ebb7d22425fb5001c5791851e27caf92f31f03c9dfe1f1, 0x4af8833e35459e9632198c5af5e41b800bafa5c0d87a6b3c441bf1fe27cce0e516e4bd23a0bdc403c8c28f277f87c4f872f82932df0936dadcd85abd257bb344fa3beb5035043e6555d7863bf624b0a1d962b963d242a622, 0x6fdd5c0967c6583333ba751ad91454b98733a843d000c5606c2a355d2f85402711e27c8c28837e6dd078fcb1e4ef7399f257f88060e7483e27c28b6cd57a8ec5a936e5ef484fed6829d6baf40d18f32df087a6b375c097a7, 0xe902c5ea3fd6aae7b628ca26caf8b62aa80027fbe40d47467c92bf69d21e9ace0b6fe33265821bae35b49f57001d209b3e3153ab0ae309bae001acf4826cf8dcf66315e6a749d151525135615c9960009b3e36aae7b04b7d, 0x7868b1aa8a84e23ea6d41e39e957bc2c973da511957d288b8edda7ac12df4ddd2df6a00391739e91ac058f7c774f189b14b779e9c000a8e85dd5e3f157868b38a401ec304f583e365c3978cbb80d709fab778592c6b9ca71, 0x81a8e5fb2fe28a333dacd8ec16f86fae3d27760b12baa65d5c00037e85dd5e3eb0e29d878ac131620130ae220378af4b854eaeef0b6415e32f8d973b80d7ab4f03b17fa39613f56803ce7a43b51930351cbf65fc4d7d3f21, 0xe2bc5200f61826c4064c15ef85b092bbcf6a00315837e85dd5e3f15e29007b0c13d60f8d970e5e32ee035c27eadde164f394e3d2058bc37fbab40d8546aba5dcf622c2a011160a8eaeef0b61e076b055d8c1e1f4324e7cda, 0xf6f4b7b757b5287ac66553f7000384553aa6003caf394e3c55f1f20e85c5200fb65c7edc003e3e41d84c4715e29ac1e1f56517de2e0ac9f6c0015f355b7c2ed71cdab82514b10cca65a4d5d2ba001d0bbabc7e73d23580b1, 0xf720038282a05400315837e85dd5e3f15e29007b0c13d60f8d970e5e32ee035c27eadde164f394e3d2058bc37fa06f4bb9e0a988b0a804d29035fbf7757c8e44fec582afd89ac1e1f4ef17f7a739fd83908df57455d45fb6, 0xd709fab778592c6b9ca71e902c5e1bfd036151aae9773d8574a7b581afdfbbfb857c8e44f82ad8b055fb13583c3e9de2fef4e73f90a32af75b85d8dff73368a2ae9cef27ecb05ff70000359578b40913bd96c1617ca2e77, 0x86365800742eeaf1f8af14803d8609eb07c6cb872f197701ae13f56ef0b25fb2feaf6c6858f3973c51574c9fb2d8242ffb9b2c003a43e3ceed6857e43043ee400757c560dfa177578fc578a401ec304f583e365c3978cbb8, 0x1ce538f15786a2fdb4db187ee800742eeaf1f8af14803d8609eb07c6cb872f197701ae13f56ef0b279ca71e902c5e1bfd6aa0a9556c576b055de13583c3e864fa739f035fbf214728c9fb2feaf62eecb60b9b49dcab841, 0xf4bad747b99fa6e03d000e904d84f99f57cb25f1b1a4e2d55cf56d9e06e0bce774ebee466638bafb406b012f76003587757c6cb872c27eadce538f48e2bc5200bfd2d8781dac157623e864c0d472fd97f7bab7d3605dfba, 0xd709fab778593ce538f48162f51e1bfdd5a06f4bb9e0a988b0a804d29d5fdc596f74ef3628ca26cafa0009fef90351d1df33efdbdd8bb5c61e8abfb69fa1297404189a1e80074826c27ccf9dfeadb155f40d162e785dce9, 0x954694aa92199826ebccbd260846b04a001d209b09f33e3b4652c97c6c6938b5573c2efdb84a9fa9df04e0b5a4a568adf71985d2eb8d6d26128002e80831367e800c560dfa177578fc578a401ec304f583e365c3978cbb8, 0x51612bdac0d7efdde65abe47227e0abf626abfbd3dc1e43d93b70c397e128003f7eee2904fccb001dd78abc32afc5200ac97c6cb872c27635ac3ab7394e3d2058bd4826ff5aab9ef74ef3628ca26cafa0009f81a8e8cfbf6, 0x803d8609eb07c6cb872f197701ae13f56ef0b279ca71162f0dfeb9ef6b035fbf77996af91c89fd8b055fb41e778bf8e7f6057437d5d000e85dd5e3f15e29007b0c13d60f8d970e5e32ee035c27eadde164f394e2f0dfeead, 0xd8a4d95f09fef867e65dd7d276586b0210242bf6860909400358756e73c5362abe81bd209b09f194f8fcb4fd9d243c8b67cb2c00175b7f37b46a7e800e904d964be36349c5ba6a9f2d9f1bf9169d332c00742eeaf1f8af14, 0x21e2a33e49fece9e80037d376ba696ccb001ce538eb0162ff78a27af7243e5eaba3f69e8005bb9aa2e55d000e85dd5e3f15e29007b0c13d60f8d970e5e32ee035c27eadde164b1ae729c7a40b17fbab5aab9e094aebdd3bc, 0x163b15de41e39fde164b1a4e2e793d79628b9f26d10f4f4003a177578fac38a3fd5550578cbe365dc55dc06bec239613f56803ce7a43b5192fde06a397ecbfa098b1d8aef20f1cf31e783bc2c96349c5cf27ac1332e6d5e0, 0xf4128152aad8aed5f6c157784d60f0fa19252fd39cf81afdf90f644728c9fb2fe4f48b0abc5a9ee090fd8bb99012800742eeaf1f587147faaaa0af197c6cbb8abb80d7d8472c27ead0079cf4876a325fbc0d472fd97f413, 0x5e5356e2a8b3300004537e8d51a8002fe73d88306945996d693ae384ea001acb5ac269e80035f6e98343d00006fd87a177578fac1f1b2e1cbc678abb80d709fab739e902c78a401826f0dfee2b036151aae97c4585402694, 0xc56d5600f39e90327580b126cef0b64157c6cb8358e584fd59fbbfd81a8e5fb2753711aba710f1f40103d7784e2f0f4a638709924821a933128ccc0006a9c4964b83686e10c968cd0cd09cc687d48d40cc307d3f96298279, 0xeeaf1f8af14803d8609eb07c6cb872f197701ae13f56ef0b279cf48162ff756936192ef206bf72d88e60abf65fc663dd7601be37c0001bd2ee781bf19d5bd0bbabc7e2aee30ae220a8129aa71212dc51ea761827078ef9d0, 0x94d538907ac6837c4ff7c76bddcf019f24caa9de0a91ad658aba8b3317141b800288b8e899533536f4cc000e0454ca980062067cf07487c6d546b0210ff187d4399d443580001bd2f8ac2a355094d530ae22e249e81bf42, 0x66c9eb04ed0f5f8802a000e31d0b88f1fe4c39e41d16e46147a40b077a983981cdeca1280001bc458540262bd2e151cf35506fc67a1761eeaf8de3b2ee2bc53587397fa395e1bb8826f52008b1e909c435c27eacc6bbc2c9, 0x7c3d7863bf64030a1d90a1251a5711615008cd86b3596b42bf05b57da037f21b744aeb9aa90af0002849b08c6fe45a268df00027f88ecde268edd8454338af606ed6ebdc8f04ed0f5feb2448a8863134dd0d6000aa95ef12, 0xc173a5acad321b5e6ddcdb886298f201d86a07400037d29c63a171fe4c39e41f11e27ccf91851e902c1fabfc3e1cbfa0936dadcd85abd257bb344fd167b88efad40d410f980dcb1e93cc1303a0c52ec22a19c91aaa86504a, 0xade33e6c44004a3580e800e0e38871000e27b3a5cb0806360276ba53300015509fe23b3789ed6ebc31d5ed16477d6a06c891adb402153d24c00305fac6b2358002cf55431d1dabd26ccad2bae69134f6bdd6d04fb41bf0cf, 0x194129f0f13e67c8c288b07eaff0f872f26db595eecd13ef711df5a81a821f375e18efd900c287ceec1d93bd0364a258a60d9dd27983a0c53a5711615009150a81383392355505415eb3c0e9261509565b48c366660618e2, 0x160fd5fe1f0e5e4db6b3d2906af76689fa2c8efad40d410f99de81d28657c2a489194129f0f5e18ee8314e950098806b354c502bc001e515095e1e4c445a0973e0540000df4a718e85c478ff261cf20e8b741e91cd85abd2, 0x3e1cbc9b6d67a520d5eecd13f4591df5a81a821f33bd03a50caf854912328253e1ebc31dd06290082bf68042a7b834c62d7af02bc00037d29c63a1749e23c8c28a60963cc30af1f7b9c987381be83d209473616aecb89f33, 0x912328253e1ebc31dfb201850f9dd86ce7418a7110af6e8cad73027ada33e1b9389e04f4d9cc4a78434c04a9c50d505780006fa538c742e93c47918514c12c798615e3ef73930e7037d07a4128e6c2d5d9713e662c1fabfc, 0x86e1eb1a0cf1ac21b105986560740048c8e5d986b00006fa538c742e93c47918514c12c798615e3ef73930e7037d07a4128e6c2d5d9713e662c1fabfc3e1cbc9b6d67a520d5eecd13f4591df5a81a821f33bd03a50caf854, 0x6c1bba0c53a5711615009a538c736e83d0b8ff11e61d27933dce27c8c73bf5403ccc28f48906ff1304b11602d494136a2db355ea3b3e0ef5e93b213fb59f3f2f195d6a1440d410f98253e103a50caf8549122bcfc2cf, 0x4eaaece800074027cb51e0be4ef0721289da9d40001d0360ddd0629c6cd5002615c441eb1ae95c69a5388f13e46ff393f2be3fabdf70af6f866310f823a00030668a6bd98ccc000d6204b0a620502c856ba8f656b9ad98af, 0x5fa9e9daa75576394003a074dd8458936192ef3bb96c3ba74a0ad3261a9e80001b06ee8314e950098571101dc6cd503d634c6ae9b4a1d0e33d0bb0f757c6f1d97715d61cf39c8e577104c58bae5521afd3c2726bd599abb5, 0x786fb857f1f6f866310f828c2003887757b9d0979000e23c4d69f75e67acf5f6c75a600388f13e6dc7df1733a2d0716980074dc67a1761eeaf8de3b2ee2bc53587391cbc85dc4138022c7727485521af5dc27d79d599aebd, 0x9a530ae220360ddd0629d2a0771b3540f58d31aba63a039788ad3e26f6230f2b403c9605f48f02f385af3626c4cc943b214227a287300360034a01b06ee8314e950098571101dc6cd503d634c6a74072f11e47c4f57af2, 0xd47cc0063a073a4a353b4ab2ce989989e8a18a000614c6ad7ecb0003a08eea90003a00d2640008d41464f800e471a8001d0e67184001d0e4f068001d0e4b02c007133a000241c1a1ca0000201bdd60741b800dcfba40e800, 0xce0dc5d1b9bc2fa9e2835374437b0969cad55a800004d296a4bb328657168a19a3eaed8ad6d6aecd5a800642a08633ab80000806f7d661cf3a500eeebd11981abf73e9be079b748e822d5d90a126dc4791f325e5d4210b96, 0xeae00314711e260100defacc39e74a01ddd7a2330357ee7d37a4781e824db6b73616af4a41abdd9a27e8b723e64bc91df5a81a82100851160fecf872f850f9dd90a1ea096130262842e5b982d3018e99bab7c26627b4ee18, 0x850c65236e69068efa0f3616af489b09fd9aaf5e175e18efd9d851677adb351b4ad4e4b66714641f2ca9f9720345413a4539144f8bc55441e0038320f41e0038170628c5180070899d338006e6df59873cb6c6e7a8f53b4a, 0xd46121061413d2d2a2cea727c5e1a955a99c0038af13e57c97a4731f03d049b09f907b355ebc2ebc83f2465e695a99a73a256784b3f3687293973f92b41e0038af314c5c8c28f13e57c97c0a58403ccf93bfc3e3d20f872f, 0xc90b6dc9e39c8cdc507800683a238af314c5c8c28f13e57c97c0a58403ccf93bfc3e3d20f872f850c6523483477d079b0b57a44d84fecd57af0baf0c77ed45bad40d411051d83bdd9dd25a175bd1792150b456d972ea4c8a, 0xe27caf99f230a3c9798f81e4eff0f8f483e1cbe143215af5b267000814b2164000df59837367ce2bc4f95f25906af766f48e63e07a093613ef0a8b23be6c2d5e975a81bc8c2898c14c79115643c858f1a0e8841ed0a6768b, 0x765459dea3b99d90f2163c683a23b281e07d5b0b94ef2a16f1a168bc90e4da2d796d18e723371f580038281e03c00344715e6298b91851e27caf92f814b1b38a97490e32452ee8bc90e4da2e126d18e723371eca0038aa01, 0x160fecf872f851d079b0b57a43292c26090745969976657437d61cd7c3ed80020f591eb3d6000e2bc8d00f13e57ccc28f25e63e0793bfc3e3d20f872f850c65236facc1b9b3e741e6c2d5e913613f20f66abd785d7863c14, 0x48dd5f53c89c319c00d03af6d5b6ca9fb176b8c6f43cb8850c182b846d8cf4e34d28600388f230a2b4cb1a368b68d8006280360100eeebd11beb30694842d5fb9f11cc39e791f4de64bcba800cad565babe70402147a4781, 0xd588d800711e460100defacc39e74a01ddd7a2330357ee7d3799051e91e04583fb3e1cbf89f4126db5b9b0b57a520d5eecd13f4597923beb5035043e64030a1f38ca765d412c260842e5b51a62e60b4c06628ad56598cb4a, 0xcc1b9b3e73616aec9e93bdc8790b1e2584c4d074476503c0fbad9b9f696f0fb53f2753e8c8d024bb921b66a3694b0ccad2a32a0038119532a002052c3586003819913220000201b03bbaf44773019beb30e79c29659afb75, 0x318c86675917c25d8e6d0d28600389a3b57bb3791ece32b92595b93708ccd50c9cf217b5bf2c30000100d81ddd6031afb7432a83c00715e27caf92c83a2dd2398f81e8280799f230a3c9dfe1f13e1cbe0a7ac7c283d236fa]
private def sub_c_0_3 : List Nat := [0x3607775e88df59873ce60d28d5dc0c21e61dcf45b964c5d3751f48907ccbc0d16d9abcb9b7414c02c12c201ea08ec9b0b57f627f6b3d27647c3af0caeb5cbc63c287ec50d1b31969491babea7912e7712e7007483f492c3, 0xe4be052c7419068ef66f484c5a2107fa4eaedfc8b648cbc97561891695a9b3fd2a6dd9fa4d39341e001d0ba3d4d4a80070512224400715e63c4f95f25f03cdba0f4816aec850936126e508fc4c58600388f230a3c4d69804, 0x59a2eeb6f65000af5aa274bbf8a00000403607775e70ccce45c1e8b41e000a1e9700806c0eeeb018d7d0780a69597bab995ce1999c1d6acc8df805000ccae51c968bad40000201b03bbac0635fe23c8c28efacc39e789f2b, 0xdd7a237d661cf27ec5dae67c26e7da53726e8322986f8763648dd66acc002b6fb659a0ea237b70004445b0cbadbed800711e26af76689fdad45bad40debdd0791851d11a2d2eb9112326b1d2936fd8a30936850841b054e0, 0xd11ee437fba2fed4f097bbc7446dc944cf72001b428420d126de03ef76001d90a113e50f4bf11e461440201b03bbaf4469473ce08e744ca1a3648da5ab4dee80074126d229aa6d3883ee4000b659a0ea237b80000100d81d, 0x16af49d90a1906af76689fdad4591df5a81a50f13004df59873ceaac3202b563a626627b918514b0919be733e4eff169a01d95b24f872f850c674ba0f657663dc262829d7863bf641007775be6ecbedeb3158f68a4c5dbb0, 0xdacf4a41abdd9a27e8b23beb5035043e6ebc31dfb0a18289613101ddd7a2195d98ecbedd735667c2563dce7ac90974489c58b3598003a6696dc74ee7a001c0da5e0c6d8df33d6fd6960000df11e27caf92f48f03d049b736, 0xacdeb1f09b9dfb921a5ea3d3ed2805000e23c8c28ad34ba244e2c59dfa000a1e97c4c0100defacc39e755619015ab1be20fe23c4f95f25f03cdba474116aec84f13374c91b91a01e67c9dfe2d3d95b24289f0e5f0a18c936, 0xc5d8511b33673eaadad18c74cdf09989e2ff84907b53c3182f10125f5f1424907801400388f13e57c97a4781e8280799f277f8b4f656c9e46144f872f82850f0c804037beb30e794b120e8b262d558980eeebd1002b5637c, 0x806c0eeeb018d7faa69feca0016991a122716185660000100defacc39e4a1e194c589b4bf11e4614789ad3e5680793f25e67b29fe748907e07649f0a2db351df36e829639793616b0a04fed67a4ecbaf75a14231dfb00a, 0x280fc8283f0000100defacc39e4a1e194c5aab88f23e26b4c0eeeb019a20056af5e5b2de1bee2d26e75f01422159b2436cecb8518cac84e1ebfdb80a001c8df72f2787c4f57ab5676c22d97b7001a8f4fb4af5e00351f11, 0xc5d8343d7baf73991bf7ba0000100d81ddd6031afe97c5c1e9c27b9ca7d31c1fba001a5f37b9ff720018cc66eca001232c8adf198006facc1e1388f230a2b4cd54660ba00388f23e26b4f7d6605e5b2de1969d886ab5f05d, 0xcf29611decdf0898b4b81ddd6031afb3b3b2c23dd765c5c1eb06fb96fdd3249359f7200388f1303650f0c80a07fcaf92c83a2dd23c0f41403ccf93bfc5a7b2b64f230a27c397c140baf861400403bbac0635f67676584765, 0x2ece46d0b21c85ee9b66f9d01be378ef7de5bd77a6ed001c0f7a6f4001c0f7aef5001a8f4fb6bf7400388f1303650f0c80a07fcaf92c83a2dd23c0f41403ccf93bfc5a7b2b64f230a27c397c140baf86146facc094002661, 0x923bbc05000d280100d81ddd7a204686f3227062feef001c440d943c320281fa01e27caf99f277f8b4f656c9e4bd23c0f230a27c397c28e822d77d6604a001330e794b1aab1369703bbaf76eef019a234a6ac6f8d9d07e3a, 0x806c0eeebd11beb30e79cc1a530ce26d549880578407fcad00f27e4bccf653fce9120fc0ec93e145b66f36e829612872f26c2d61409fdadd7bdceacddadf1b3c5641f8e8b91a372368745b2b1a8e0c8de76a1ae112d4b4, 0xd7dc4e3cdf20023533bdf0002353196320000201b03bbaf4400a685a2ca1e97def9bf32b82dee0000201b03bbaf4400a685a2ca1e97e99bbdc1ef7001d2f336ef000cba146ed0007436b03f00050f4bf11e4614789ad3, 0xdb3af80a78359d19800715037cae30c9f817d2398f81161069fe1f0e5fbb58cef700807775e88014d0b45f49287a5e588e5aa5b3a6400cdf59837e6793b2dd37c7a4df7d31c6f5b91e14233050001be7d268868ad0b45f4c, 0x7743a4004167f45a61371975dc6835c2783baf7cda388030740070be5bc65d771a7d1ac436eb002bcb4006d96858ecd572be93e139696902fc8609cb14a114b96800163e17586bee5bcb400749e23c8f89ad35e5b2de1969, 0x3bbaf446facc39e7302f27871983698b0003a795eb3e26fec0bebed6a1b75f81402be178c86d001caf858e984aeddec017d825a474800e17caf59b42c77cb75aeb72d3ae613017d75aef8a6b0d78fe9ea41de4109c7498b, 0x3607775e88df59834a4848ac906589a3923dd446be38be8076cecb34600381eae48290344241001c4789804037beb30e7901450f4b81ddd7a21a168bdf719b95f25f03c8c28e603189432160dc91d5ddb800015c440201b, 0x4b54089d172a6c68c0000ae93c4791851e26b4c0201bdf59873c889373b2f95f25f032c4a90890000100defacc39e53100ae93c4791851e26b4cd1a58eeaf8f99a01d7db2cb4814db3e0c4488900002ba4f11e4614569804, 0xe8bb24f8516d9a8ef9b7414b12c797bb026c2d644c28dacf49191ebebd4f063bf61bacd8c043c9724346e800d2806f7d6601121dc02661cf298805749e23c8c28f135a607775e88e57c97c081e4b12c7da4539125b49b991, 0x86b1e1060890000100d81ddd7a2005342d1650f4befacc39e730694df7199db8893461dc6eb360000100defacc39e53100ae9250f4bf11e4614789ad303bbac066943724f4bb1b3d97cad00f27e4bccf653fce9120fc0958, 0x6803f9a3e2e6a63df314e83005807800e33b39dbba77608e9ed1e013e03dd8bd10aa03c00167840f8bc2bb7001c4789f2be4eff12bf232ec4f40574900806c0eeebd11beb30e79cc1a51310ddeb61dc46ae6113ed8531e4, 0xe590711d968760cf80070ae12147930e77ebac7583fc3e203c0b33ee33b120e2bd477cd5d83b72d00580070ae13ac7586ce31fd0c1a41c2d9ca9f314e02c003930e77ebc2b84eb1d60ff3670517dc5a757edad7ef0e0e2bd, 0x225ad1f03676204400051188f8b6d1f1d628450b811dc2891f2b40851c818d32276c9c54153602200358eb0d9c1460ceb2680f960694d13e321e941b022ec408800e0fab808811001c0d08a11001c2b84eb1d61b3a0c72a, 0xc76045e72763c00544fc1c26c4d3873ba77a5a008800d5dc17827083c05b3583af46fc9419165470ee5dd8a002a4d1d8bca77499ca73e631e62a0301500003f930e77ebc2b84eb1d60ff3670516858ecf88167bc311f133e, 0xe4fc9799eca7f9d2241f812b1b24f86cd57a8ef9b741963cbc9b0b58510504fed67a4ecbad40d410f9844811ee6f85282e6f4205aa6a0c44153d5582a5548cb498d6d242780b000540a872981600003f85709d63ac028b42, 0x90745ba480403607775e88df598008f737c3e11282e6f6c2246243526e7da780c80004e8fccf3188000688b9ae022400711e465d89eb363700100d81ddd7a2005342d17d24a1e970a3c4d6980cdf59873ce60d29cad00a57, 0x5a7b2b64f25e91e07918513e1cbe1400a963d240201bdf59873ce6066c95c0b32b19098bad9a3f6914d730a63c88a89bfb697805800711e4662d00f13e57ccf93bfc5a7b2b64f25e91e04289f0e5f0a195a57e83050054b1, 0xc4fa4fd7b750a00038af31dee0100d81ddd7a20053422860337d660df99e74a7120a00586b693e9e323246ac6ce0580000403607775e88df59837e679d2789c647af1ac001bab607158ec64000e2262d00f13e57ccf93bfc, 0xa00038af31dee0100d81ddd60334400a685a2ca1e9702ce13d274993fcae05f81963beb306fccf3a50a91a30ee3746e800e23c4cc5f2be4be040201b03bbaf4400a685a2ca1e97e461477d661cf3980c6250ca9921c26a4, 0x7f850c0570c1607c34bb4226c2d797e8b13e0fdfc6ed829d7863bf6dee059c2050c779b86e8114a095fa73e1c92b98a69430011abd094d0011aacc8dd001c5798ef700806c0eeeb019a2005342d1650f4b816709e90280dd, 0x1c65d771ae59cdf580b1d63c51d6f217d1b920eebbd78cd80021184e85c006b1d608440074875c39de0726e1639c0016b16268c006b02d60000201b03bbaf446facc1caf8aa011cb02e0d46193fb3b98cc8aa545ba4781, 0xc5c359a575771ba9f4e398ce19d9ba3a7000f8d4f7ab67c001088ab156000b5f1b66c0034577301e03c00715e23cf007b36ec28f407800d61ac6133eb82c2c795f147a8fe8b2a3d1d109c10c014710245aa68778f58f023d, 0xe85d87babb87c6f1d97714347ce60986b80239dde21719508c07a90658b9faeb36d2e2af136aa67da2f2474f74f951af8d6d59ebdcfb5a6f883cbfe12f74d4f1000f001a500201bdf59837e679e9fa8f5569703bbac06384, 0xef0b60738211b8015dbb6003bbb3776f0d47a6d9c2b06096d5ec0001b98c9b03b7000846133b60005afab3ad0005af8b3a70005ae0b20f0008479d943001b9b7d6611ac0034a004037be80ee60df9baf3ce8801850cc5f19, 0xdddb3a7e2bc51ea1a3e23d8507f392ca3a10bb22505d0a00badef0b60738215e237002bb7612077766eede1a8f4db38560c12dabde00102978af10000dddb3a7e2bc51ea1a3e23d8507f392ca3a10bb22505d0a00bad, 0x2d70561280041fc478a761e725978af42802e9dea1a31d085dd6f785809aae0c200000ddf42965dce01fac1d0005adfabf5001ac784f0ae27c51c4af1533761fa800e0f0285f0be000845f47097d0003853e8001029772ee, 0x3463a10bbadef0ed820023ecf6cf5b800e23d8507f392cbc578a3d43479e0879b8967ac80066bcdd53f3800041fc478a761e725978af42802e9dea1a31d085dd6f7876cb9ec954f001c538af11e8500507afa5490962f800, 0x41fce4b28e842fd0a00bb61ce085d6f78e79aeee09f78e27ecf2a1c9ef508f56bc000f8c2b8385b1e6b5d800e0bc0c1c0380005af62eb9001c1c91923001c08e61cc0005aeec5d800083f88f14ec3ce4b2f15e85005d3bd4, 0xd602c78a3d47fbdb513f217abc88ef89f26c4d5de3c629689c0016b47faf400711ec2e9f8af147a868d07f392ca3a10bbade85007568e77fbae5dabbc1921a89a9e081be9f5e01a2a29ca306bc000e9f8af147a868f88f61, 0x81af949b6bdef8fdb726bbb822dd654412b6003889a31cfd8507f392ca5b1de136ef8e9f8af147a83a10bbad7faaf1f2c0dc33d0b9e3e803489d39c8b024954f2a2cda11c760b5cafb828fc6e40007a8564c4d820039cf48, 0x8be002052bf57e001f415b06ea59770be76ce9f8af147a868f88f6141fce4b28e842ec8941742802eb7bc2d81ce08756f197fb8d9dbaf15330761068c8bf9c3596b7a9f879ba10f371762181cc2460a33637ed785b15e3bc, 0x6096d4ad80006efa14b20fe23c53b0f392cbc57a140174ef50d18e842eeb7bc3b6532373782b6519a8f4ddbe62cac1705b551800381b1662c00358416e23c539cf427665978ac01d63cf38d7197f41ae13f56ef109bcd2d8, 0x34b46d72000d5c8951280014c79260a8c001c1a051fe3fc0001baee76ce9f8af147a868f88f6141fce4b28e842ec8941742802eb7bc2d87d0a58adee603a35934abfdd99e62feee519705788dcde0c25726a3d376ed44b16, 0xd312f8e91287795e800702e0c508a1000e295f6deb56d78000b5dbdb7a000b5dc3afa00373715e28f52becf23d46689bd44af4d5abd0002d7512a2000e11512a2000e04668cd000d5c8d738000dcdc47b0be844a53e779a4, 0xe2bc51ea3fd45c8b790bd5e4477c4f93626aef1e314b45c001d3f15e28f50d1f11ec283f9c9651d085fa140176c39c10e8ac32f78ad8375dc7f85f3d8504eb7bc2d87d1b995fa8c5c970738162af4444f0ebc33546ce6142, 0x287c679e0bb21e437108769171c513dc13efe9c7c4db15848ec5f0e0000df8a4c317643ee9efb701c2c0016ba9dbec00708a9d5380016bba774c006bc3ca2a261ee4001c47b0a0fe72595f422c45d9ef5e000e73d23580b1, 0x7d003dab1a9208d7e91ad45b851396a784fb7616a000ef6d4f968006d0dab3172a001ab92ca59001c52ec698712dd33768c711c980070508a114001fe17d0ef8d80041fc478a761e725978af42802e9dea1a31d085dd6f78, 0x84b83f9516c6d3840d7b446fb8e16a000e2204bac1a31cfd8507f392caef09b09fe29c57a140119508dea2d4cbf83d6c1afa466bc000127fbce78a715e23d0a009a3ec283cb2bbcd72af1d3bd41d085dd6c0d1ce4dbbe0ca, 0xe28f50d1a0fe725947421775bd0a00f191ceff5db3885f50960016c5788e9de52e81af95fb1365248182309face77d94d0af745f592289bd25f400636c33c538af11e850079c943ec283cb2f19c439bb1e0766a8be9ab78e, 0xd2bdef1b61d370d5310785001c44d18e7ec283f9c9657784d84ff14e2bd0a008ca847ae407e950258632a128740abb9aac933f46bbd800d2a04b0e9366498d9ab354e24b43190a9e6a00373611648001f4157e23d85d3f15, 0x81a52e68a91a5ad73055ffd2ad5194812c69a35bb97d0005adf6fab000fa30f157c33c47b0ba7e2bc51ea1a341fce4b28e842eeb7a1401d5bc6473bfd779ae49b0ca759af5fb046cd8a49bf52ef0b85dd079b001c578a3d4, 0xe9f9c94376dc578a3d4347c47b0a0f2ca3a10bb22e85005d6f785b0a0b5bbe8a9e39c10e1e2ae0dc919cc8621938c896e36115c068c17c7f8adee4c6da2b0caee7b0ff67b9ea4b2b51ba17df36780b609ff5632435135, 0x81baf5fb046cd8a49740126a69cc7bebb88334400711ec2e9f8af147a868d07f392ca3a10bbade85007568e77fafa0f016c13eec6128c90d44d606fa7473c85fb2f7cd8ba4092cb33ab53b7cd100170545dbe3f62ee61ad4, 0x3bfe6e861ea4b359e85329387a365c130d1e5f40070238670c002925d004b1cb536b985fcd8007d055d07f11e29d879c965e2bd0a00ba77a868c7421775bde16c28276cc8aa7ee4d6fab78c8e77fb345de6b926caf1d677c, 0x802e9dea1a31d085dd6f785b0a09db322a9e39c10d7ac3db931b68ac33addef0375dcf60a1f197fafa385a8b2afc3b8d845e4c73091b80863a304b064b725f668b885f4e5212c002d8af11d3bc81af95fb13640c1184ff7c, 0xc3cf60bea1c3f64f45f1fe2b7b931b619d6ef781baee287c64e61239ee7aa6290d25d0c4325b91c98d43b35491689ee0d423efe9c9a8f813f0a8b51719b9771ae329001c1c9712e0002f8ff15b41fc478a761e725978af42, 0x41fc478a761e725978af42802e9dea1a31d085dd6f785b0a09db322a9e39c10d7ac3da2b0cbde06ebb9ec329bb1c99c4b745eb9b99480041fc478a761e725978af42802e9dea1a31d085dd6f785b0a09db322a9e39c10d7a, 0xec283f9c965e85c540d2279175080020fe72a0b88f14ec25978af42802e9dea1a31d085dd6f785b0ed9913e85176cea7ee41ce08745619d6e50f8cf3ce2574c3b0d86e922e6fe9044e401b002f5a93623b8f83efe9e68800, 0xd6eff5dd7a7e42293b7951148001d3f15e28f50d1f11ec283f9c9651d1ab5dd1df762ff50bbade8500473f7c1930351cbf6579097d3f785b0a09db322a9e0870f6e4c6daddf46bb5a9362459f75962929c0011a029000711, 0x2cbc57a140174ef50d18e842eeb7bc2d8504ed99154f1ce0870f6b7c6db92a12d4287ab6188641484d5d63b5d7afda6c0b714800107f11e29d879c965e2bd0a00ba77a868c7421775bde16c28276cc8aa78e704387b72636, 0x7bc56c1baee3fc2f9ec73c7d15eb1b61edc85f49e9fb438ca4b128b9a273091b809ee7aaa16bb5a922d600a4d1843c868b7c439ba5c3566a8be9b002fc1f0023bb6a3ef843911e3148000b5dc916e001f420fe23c53b0f39, 0x7ca4db5e89fa1877e860002bc8c415c5a0560001bf15e2930c5d90fdf762dc04d10004f4fd97d652000af2319ee5f4007022bc578003a7e2bc51ea1a3e23d8507f392ca3a10bf42802ed87382175bde16c28264553f456b7, 0xef0ed9823385616d77d80041fc478a761e725978af42802e9dea1a31d085dd6f781ced53c737ea19ae5dabbc1921a89a9e081a67bd3aaca387debd000e23d85d3f15e28f50d1a0fe725947421775bd0a008e77fa5b15e3bc, 0x42fd0a00bb61ce085d6f78a85aedf40376531c4be8bb7fbc641595e463a2b0cbd8644a096c374af58d5b000ed1bab37df0ee24e0007000d18e45c6685d0f9b1b7f0e00083f88f14ec3ce4b2f15e85005d3bd43463a10bbad, 0xd31096003565788eb07c0d7ecda7cd846c700ac001fe17c0df88f6174fc578a3d434683f9c9651d085dd6f4280239dfeb8068ba61576b9f56ed5de0c90d44d60694b52333c15800e79c45d3f15e28f50d1f6141fce4b28e8, 0x505addf40375dc2905f1fe2b753f72329463344ab97d177c6c228e7043a2b9e542d7722e3880e3c20ac0700041fc478a761e725978af42802e9dea1a31d085dd6f78e361170c837e32ff710b54f1c0af4666ec78e51c42fa, 0x1488c507f11e29d879c965e2bd0a00ba77a868c7421775bde16c28276cc8aa7eb72b6bb8ff0be1ce087723299a255cbe8bbe3611744efe01c35b1b00e00083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed9912d8, 0x15d3c4cd57fb7ad58070007d00ac6a837e2bc50889e115d2fe7c12e20270cd29efb1ed05ab649c788d5b7ea3d4dbec57000e2bc51ea1d32532b51a8002d7714f7800e0dc1f571ef15c8d65f8ae0019c0b14f80560001bbe8, 0x70029335e6e5ea2b800678e23d8507f392cbc578a3d43466e087cb5148001ef15b06ebb8ff0be7b0ed9d3f15e28f50d1f11ec283f9c9651d085d91282e85005d6f785b039c10be8a9f864522312bc038d3e7bc3ca315fae4, 0xddf415e01c56c5f20fe72a09d3f15e28f50d1f11ec259474217e85005db0e7043867450aed319d1af3a055c293396b984a401bf4e45f59b338b832000001ba0fe23c53b0f392cbc57a140174ef50d18e842eeb7bc123, 0x6a9c64a187657fe3bb11b826c1ab3e3bc376b9000714e2bc47a140141fd879c96574e68dea0e842eeb7bc2e7287c65fe88a0839f1fb2ed84b0011d2bf001c47b0ba734683f9c965e2bc51ea0e842eeb7a14015d6a5206a91, 0x21f63d2ab292fb30d48ae4c2f82bc04d16b8b031357a6c089fdd45f54cc59895e92fa00381b1262400388f42e72fa11882a91d5e80067173ce7f4c4d1001c44d18e7e29c57a140117a83fb0f392cae9dea0e842eeb7bc2e7, 0xce8aa71357a6c0df113eac71275f35ac08bf46cb897d001c08eb9d7000e9f8af147a868f88f6141fce4b28e842fd0a00bb61ce084076791ad8d9ec678e24d538c9430ec4001bbe8462f78adaee3fc2f99128275bde0dc374, 0x6d8d7f176acd3ea9bd7ba6c6da75aa34e6e2e8f0e69cf24e3336b16001a4dbe375d58a980010006efa0af3a7e2bc51ea1a3e23d8507f392ca3a10bf42802ed87382101d9e46b636cf0f79773d875bde0a1f19e241d8bee7c, 0x22cdf3565c5d2ad0f1ce656d5e93085e90018d95e0014e63de6cdc5000373889a31ce4dbbe3fde73c538af42803ae55e3541f0ca5bfb7cee1873056ac4e7e9395610b7a000097586898e994800d17aa86e626c9b9232a356, 0x578d9d5dba66f982f4aa731ef37af48001b9c44d18e72664bb565bd000e9cd1f11ec283f9c965e2bc51ea0e842eed9962901cfd0a008ca846b9d9b6aac4c4dbbe6b97fba2d8b0abc6d6f6f4812653a558b000c6c3709b37f, 0xe23d0b9e48e8e87ab930000c4126dbf0e001c1424849001c14310620018db889a31ce4dbbe3fde73c538af42803ae55e0012dc9cc7bee49bcdeb72000e2268c73936ef9ce78a715e850075cbfdc3982ae2b5d21f8f372000, 0x47427cefbd57ecaf1d6c0d785b934aaca024dfc8b7bbb80dd0d3b56f7984d439099c1b9000613c28dabde0002d7702e0000e23d0b9cbb67d1db40d57ae1d23b931ea273ee662cf2eddeec0076af37ee400766ce1317cd800, 0xcc6c896c592f7a000ab4a6cbfeec00136d2ab28095bb6fe4585d2dc9c02e8003a7347c47b0a0fe725978af147a83a10bbb6658a4073f4280232a11ae766d8b891eaa39989ade8dc7fbae49b77c1578daf4eac3af2e076bf8, 0xc4d6f455e36bd3ab0eb8ed7f08e84f9df7aafd95e3ad81af09f462e39848e5c6e4ce0a014c8ba4e7db40d001af4b2b877262733c96b2f1b8c2e800280c6cb9d48136174007ac0f7f7bdc05d0001b8b9d5da80d59eecd3b56, 0xd582e9aa0f85add6139f70f7669dafe63504c896c5921740031b354d54370096256fea030e6105aab580060ac2ed6d40000e2bc51ea3a7347c47b0a0fe725947421776ccb1480e7e85004654235cecdb550dc7fbae49b77c, 0xc6cdc5a8ba3971873c9273ced82d400ba00037313711ef8ff55e20f6bed5b5662e576e987c4de970001d39a3e23d8507f392cbc578a3d41d085ddb32c52039fa140119508d73b36c4daaade8dc26ddf1feeb95782af1b5e9, 0xc1643cdc7ba500d6e55b384dadc61f81e0b97b18b000e069b536800e29c44d18e7e2bd0a008ca8464db9ceb974fd85079657a83a10bbfd76ca41962e766d89b550dc62d6f45d648ca8db19235f6adab15369fc5ce9bd7e9d, 0x21e6e14035b956dea1fc460f7b900016ecf1c47b0a0fe7259756f15e28f50d1ba66f911b3e618c1643cdc35b9570fc3dcf2001c578a3d4352410b77390359e388f6174e68d079651d085dd6943d5aed86e35fd58df33e618, 0x1921bfb73c14a01b4e47ca4e17876e4001920b771134639c9b77ce73c538af42803ae5fecf2c4bb91bf9166e782940369c8ee17876529e40015e2a023739f870009e5894b7678e23d8507f392cbab78af147a868f3e60b, 0xc4c5bb9c81ae23d8507965e29c57a1401d72ff4d18e774ef50742171da329fc23a26c27cefbd5eda2eb3c77c578eb4a1eadc9195192104352c5a7910e267895cf6e4cf982cdc2806b72ae51b7e87e5c7388770b92390190e, 0xe850075ca73c4c5b80d76141e594d18e774ef50742171da329fc23a26c27cefbd5eda2eb3c77c8460047c10e024dfc8b37cc158c5b51aec21e93562b6612d8331e37bf0d75354ab3719d18b57a5df762790002d77418b000, 0x2084072a5e9bf055bde800c6dc44d18e726ddf1fef39e29c57a1401d72af26cdc51f1eec00636e2268c73936ef83dc7c001e4c0031b71134639c9b77c7fbce78a715e850075cabc6fe45bb85c51f1740003fde73c538af11, 0xf7beffde800c4dc47b0ba734683f9c965e2bc51ea0e842eeb473be89aa9e3df4d8c5c48fdf8002a69f66f0e421a406f24a32e3ef8006791ad9e3889a31ce4dbbe714e2bd0a008ca847ce75cba7ec283cb2bd41d085dfebb6, 0x1e68f88f6141fce4b2bbc1759e46b636cf039c9b09fe29c57a140119508dea4f2ba19f0dc7bdcbf84707f2a5b06ba91cf20002eb3c8d6e4d89b3c5d0cf843fddb7ac61c578a3d43718d9fef39e23d0a00eb957868c73936, 0x347c47b0a0fe72595de0bacf235b1b6787fbc538af42803ae55e0e726d3cb4ab54c5defdab65fc2384141012e54425bf9169c13c8003fde73c538af11e850075cabc34639c9b20fca98f3de61302443d439096ff383df800, 0x2a9f07133a01318a6189a21fe000b73756b7ab00135ff820033c8d6cf1c44d18e726ddf38a715e8500465423e73ae5d3f6141e595ea0e842eff5db012eb18fdb00dcb7a55af4fc00018db4ab540258bb2a3246adefc0000f, 0x87a5b9bab5b740e797fe7cc15771bf27bce362aa19eb1fe003a4626a8ae809409805f8a619c3d2850f4006365a0d51f3012c238339b741e902d5d93e70a38770c60b438836ad53f2ec1786bb2b040a121ce7c1fe2992c456, 0x3d60018e31fab90f40062b7cd03409611c3b86305b2863f56aee1e527b71d3dd432847aa7b9eb000144f8f483e1cbf9b74116af4a06a087ccfdb1b012c23831d961dc3182d683546363feb033b650388c231fd59568f2dc7, 0x23d29bd23904c49634424368b91b45b71123a824d36df8400050812c224db0c3a6266278f5e146bf89dab694c57cc1d01288a07ac003a681a821f363602584706618c16d518d96e6b6e817fe2b3d77913fd3fbb884906c3d, 0xdadd6baf40d18e821fb3e61fe7af133a0251659aa31bc498a70bb64749f0be18204f69fef15452fc51d0e20d6692e6ad10d20217a1c9eb001c08bf17e0014feee21241b0f7e1800e2bc4f95a017c70711decde8fc8c28f31, 0xd21578bf0db0c50c7e2000e0e36c6d800d61b3aeddb30382ecfd84386df080061d02586305f15e57cc500f13e47c9df1f250a2ff20e747e91db4f89f0ec945b66abd477cdba08b5962f9f97be226cf49d960cc238da1409f, 0x97e671aa147c292a5affc700189acb3a055c4a1aa4dcf8c001aa71cd61b380e274820c3d665fd18613e1c04f001ac3674bd86c073e2800c6cd5358e11c18c85afad7aae837e11766563519467cac2989ba96e7418adab212, 0x67fccb0632b1a8ca33e262f8a7ed0e5616f413fe3aba57ab3208328000cff58f33021ccb6d6b0c6c04b08e0cc3182e088c962027e091dee19f1be3ad06a8c6cb735b89d8293eb7abc9378717c700027cef70c74c4cd5dcde, 0xc4b861bcfcb001867137c9f94000b73536a98970a367c27f24006b1d61b380e37a10e13e1c0e209e0031b61d02584758f3315ec6f997c7a6eaf4fdc10b60b33e4000c178631b61d02584758f3315ed51406b0021c71f8b1b, 0x7ddc4f57e17c49f2fe637ff93f2b903dce21ccba6e78cf8a3d95ae66fcdefe6e3570356f2a345d16a7598af4b6d56c00357cc756ead800cd59a1a27cd00183345663eb1c4790713e46146adf2be4fccdfe7477ce7c3e6000, 0x7be81c00714d61055f6f11e78eb89b7157f43b09af19d63ce79d8760d709c58bd4c4985fe5b0e40e14965bc67537ef9c18f1a05c6f842a0be81c0070781430060000d9dc4f91a01d5efbaadf1906814c35c0cab600391a01, 0x779005da8ed194bad39c23bc4bf4b8e0785417d03800e23cf1d7715e28fe87613640f03464c01e6dd0076000e23cf1d7136e2bc51fd0ec7fbac358f39e77c6435ead82cf530bb7f528afa750c040efd91cbb17ee77cb50c9, 0x2fc36d9a50d889a48d983a6172e6e276a06116c18000c4985fe5e36f958a7e67c96ff56f8af14d61c479cf3c7f4f53588b182dc679daa9eb8eb835e78cf909c879b86f6cd71a8767fa3b04ff3eef863bbb9652d47807c73a, 0x746d8006dad63ac3670512fc36d9a769d252e46bb0bed50f27c2009d400028eb1e21c97a3eb0e4eff0f8ed23e1cbf9b74016af489b6d6838af76703413fc65ee23bdb5d6a06a087ccec850e24c2ff2f3c67c4aecadbdda9, 0xd63ac367034e3298b0bb7f760f49d92bdc6d891bf37b9398d58d9b6a1a57cc05e23000031b617c48def1ab1bd63ac367034e3298b1937f57b0376d051f978a49f1b936c561f0aec9d56a6f10d75572f749764270c2e44d20, 0x8398db12617f9709828eb1e4bd1f587277f87c7691f0e5fcdba00b57a44db6b2bdd9c0d04ff197b88ee146daeb5035043e64e7d7863bf677a3de0a3e7f95cc130629f92dff190304b06031e60dcecd15c0688d16e0418000, 0xdb43dddef5a81a821f327306187b0668acc751840b6a2130fc1d1804aedf9bdb2bc718f4db6276696a5755bf64056012be18b47341800068b925a736bcb1a9ba79b60018f306b45c9d8e1c0b7dd179d9c018000081df1f10, 0xeedc5b89eb182dc578a426e76595dabd48021ae0f0c984e77faebdd3000031b629c2f893e57cb40f09b58851d61b39f1f10839d1f92f2757a0d39b2607f9c67a01f0da47c7983dc26c2d797a3b13fb59d93d28290a3af0a1, 0x82c82b58051e468280009f579d360b710e8fac393ec64c0963673fce60f7131034da48ee4e12855537105000e65b115720a9b8eb894207001d37a46d3f026038cbb3eec0cf89c161f05b3be3a926c6d80074de91e078cbb3, 0x4149cd3a180e27cdb88f3a36c003a6f48711a2d05180e6dd079d12826c2d788f30d98989d96cee27c8d1da5c1420d028c444b01c24d20a001d37a420ae83e078cbb3eec0ce0b3a92d88280074de908289b20a000af3a6a07, 0x3e05a3af72f77bd6863c287ecc6d051ba8b457cbf5e22be0038cf306bd271ace38706d172a68c70282800617330dfcb7624c1790b1d6636fcdedc4357c6b9232a39673ba8f53b6bcf1d34db3fde47ccb8841c36c001a21b6, 0x75c003a6f4890657f8af14d61c479e3fad6305b8cf1a0d709a13f42301005d996c067d75d4c2319457c0074d907d230becee27c8c1a2bd4e814799719e21d1f986cce5c98b93f364c0960582014764d85abfc76027de13d2, 0x370ee087f19c293a82fd744952203be37c7a9681ed78b02b0275000e2bc51ea4539d468a7ba4a9081df1bb8111a96b2a4593293a800715e28f53b64ea85a1de75000cf1ac058e4021e6e255cea001c4756f190ecd507c444, 0x7701dba473ce5900487bfdd5adfb0892826c32b6289fef8eb20042357877fbb8f875c8fd7eaeb9b8f41eaf6d9d48b0f2db7d8217e154362e35bacd9f73e7c89d7000e2bc5200afdd61ac6133fa162f51d9c131d109d9ae78, 0x553b078af21e28feb0a42a1a10ee9c4c4eda48e7fd532c53a80073cc2884a37877c6ee0446a20ca90ec7843b001ac1d9eb1e2bc51fd0b17a904c74427ead0999af3982caa70b830330dff14e3636cd7b0a15fcf99e0dc719]
private def sub_c_0_4 : List Nat := [0x66aaa73c35ee3a7ef60d3cb4e849acc6fc7a1de9e000d61ac613335e7305954e78e2bc51ea1b8e33d239e72c7f443f0a1e54abb046ac779d417f8ed3c5c684ac7d208de48c2cca5aa834275000b735db38520001ce758416, 0x2dd8cb8af14d61ce79e3fd21eee209bfa7a9007588b182dd203b0e837109954c2766bd59d73bc2d8780c79d27cced60abb126a3260f30281af74cf14b5288e631d1c78dc84fbceaa7817e1576f1a14e0f543b9ee7edd7000, 0x1c97959697f231757ebe0a3d1f08e36c5227cf016ae190346530f82504157274bbd3718e76bbb765114c3b000ecdd7713e7bddba3814e67b1f59bae000ecf56f19c2f890181986ff8a71b1b66bd850afe7c6f6dfb3c611, 0xd7ca3df1ec7d5fb2df7169e40050e6ae6656491fcf0d18afc59fb1b8764d864f0cefb0345996c57b756ea728604b32fdd1c6384e2fad573f22cc001df3bc626069661662cc000b3e182cc0013426c2cde6bda2d5c55df8b3, 0x1604d85a83457a9d0f83b041427f6b3d27cfcbcb405e04fd7bad0c7851035fb208636f9bc5d46509b4eedd98ec94de9fa1c4250f418000c2e0c0cc37fc538d8db35ec2857f3e37ecf1845d7711f03c4f91f25e8facf95810, 0x1832abfc23f22cc002620878d9aa71c3ca4f50e04fc4ce81811d2c520c27bdd146217800030c6d8a70b9982dcdff191b66bd8470a15fcf19f1bf0b3e6dd07a1711e3fb3b89f23e4bc9f99bdc0a3d2241bfc4028ed2ba60, 0x3f213c000d163f3190684fac213c0060bc318db0e812c23ac7998af6a8a0358010db5acf63814e1bc71f8b1b67fcc9f1ecec19f11947c80389d20830fefb0355f16a82427c65056229c3e2105e1663458fcc641a13eb08b3, 0x166a051495309e5d9958d4cf9415311e5f8a13c006b1e6604b088b350382f0c636c3a2bdaa280d600436d6b3d8e05386f1c7e2c6d9ff32d9d833e401c4e904187accefb0355f16a82427c65056229c3e210430bc13eabdf5, 0xc318db0e812c22fbb58eafd60bcb998af6a8a01f1969db5acf63f170201475f814160fe786f76e38fc79960c09ea5208fc761e9d20804f001874096117ddac757eb05e5ccc57be32d3b6b59ec7e2e1475f814160fe7bb60c, 0x6e817800636025847061ebc3b86305eb10a2fb8b4eb0d5fb6b5ff6b5e4f8f99733d6604363f17029c34587767f3c71f8b3f15ed518da8009fd93942bd4e904464b1013f048ef70cf8c5b9bd35b89c9f6f24de1c413c0060b, 0xc42cc0060bc30d5140714e23d0a00f39e91c4358012c181795f6c576a66c578006a8a0358711ec3d5b8a742803ce788165e902c5ea3fac1903464aeb13eed4f01bd779f18b737a6b7efa6b1041724066f28b576adae4eac, 0xf25e3738e9012c2cc007050ce19c006b01623e1dd1dfe73d2388f7c2284db54354d5aff55b82f18bab1b8b64c8ce394dce823a3c32a104352d5a2ecabd201dc71000d45a81a70c5000cb0b737a654e81cf671abe88a3a55c, 0x658f1b3e11ee43d91bf0b341a38a3781e03f8f4598004388369f0e20018d9aa280c18cb33e37ee23d84bceb07da2c79cf481f1df09b3bc77477f547190edd5b56f3cc222cf1347774074b126298c638a9c867d58e9062b9d, 0x6ada5315b355faaa53d3b54eaaec598003d78d827f23e23d879cf09e15c40b2a27d602c78a3d47f43a213f56e850079df48e32ff79e4260258470661dc3182c3b3545002bc7c0d0ef8ee89b0c9779034b618f528fb6f014b, 0x23a0038ce791ad8d9ab62e0ed898b767ce85ab70c60b73ca01adb7a6fd0ff186710ee17059c8e4063c0001eb0258630884fe1309b91f0ae29ac388f39e20fe9ea0b1e85d87a41651d100613f56ef02cf0a2d0b2cd7dd3627, 0xc5d2ae518762e23c13991d268da71d6526884d00023a579d0b8cd466b7a609a42d04817e81a4a4547925e15f91d65431134001d90f1f222be003a101e0ee0f279a4a3c923a5e7643c7c889a000e0a0f01e0005790ff9681e, 0xe29c57a1401d733c94afbff80c909a1340002eb3c8d6e73c538af11e850075ca0f52beff936262dd9e33e10f7d08b0abe36ec2595fe9a31cee9dea0e842e3b4653f84744d84f9df7abdf211bad287ab78cbb6ca8d58d4904, 0x1adc9b3c0bbc6d898738ed194fe11d13613e77deabf6287c65f467cf806e32a356352411b4e2e95728f29076ec45c42085f1e09cda27bdc748b281a2a3c89465e5972be3c00000f347c47b0a0fe72595de0bacf235b1b626, 0x75b03575e0a1759e46b726cf02ef1b6261ce3b4653f8474fd89b77ce323c1be295ee17140d27321dd8b18b6a083e9356360cc78f5b48f0000ff79cf14e2bc47a1401d72af3b0ba734683cb2bd41d085dd6c0d5d78285d679, 0xc238414172a213380780007fbce78a715e23d0a00eb9579d85d39a341e595ea0e842eeb606aeb1759e46b636c4c39c9b726c143c308f2af818414af704e63c0003fde73c538af11e850075cabcec2e9cd1a0f2caf5074217, 0xd4643b3e11e21e6e1b5ce0a344d09a0002d7d289a00026c4594ace021c000079a3e23d8507f392caef05d6791ad9e1fef14e2bd0a00eb9578e9dea0e842eeb6068e726d89b1b134176bac786956a9efdbe295c638d3d265f, 0x6d796f53904352dce55d1a5ce6240013d3f7468b3000e23d0878798ec3c538ac0134683f9c96577839c654235924d84fbfdd72af1d3bd41d085dd6c0d9fa03c5d6791ad9e3be3b67d00172fe10043cab24654cc5a9083a84, 0x6b6da7396526863ba75a9746080ebea0a5df634c4800d5c94905000a06928f2251ac76a18ea03000af31cce5686a13291b60001680f03cb5e660007050b416800714847ac20b739e23d09d9965e2b00458bd4d4797cdc10f, 0xe29c56008ca846b25feeb9578e9dea0e842eeb606cfd76cc693880f1759e1e10ed7f08e9fb2063bef57be143e339f1f0618c16598879b8c919528d6a46a0d58d49045c3a8cc4f92946daccc12d569a12168410be9ddaa1b6, 0xe91cb21693a2a680e6120640c0038321940c0021ccc003c80c00714e2bc47a1401846b279ca0f4e2e9cd1f612caf50742177d0cd8db17936c00289ad1a316f8af1b6001c47b09a31ce83f9c9657784d84f8f033e4d3a1798, 0x6e6d58d4904d47e4b53e1a25274daa4b0c12660db1fb08281a1caa5424889030002d686511000e115410c80074e68f88f6141fce4b2f15e28f5074217e327ec20c3940c7e50c1e42f3c8a77d37ec881800711e33cf38d739, 0xf246d887449c34a1020b54c126d800739e29c5788f4280268fb0a0f2caef35c98952a39c8b13613e3c0cf934f30e9dea0e842eed98d0ca846b253880f1759e1fe8ed7f08e8efbd57ecaf1d6c0d785c65f407f6d19232a6a4, 0x8bd868948748964d000739e29c5788f4280268fb0a0f2caef35c98952a39c8b13613e3c0cf934f3032a11ac97faaf1d3bd41d085dd6c0d9faed98d27101e2eb3c0ed7f08e9fb6ade3281b1f0213319232a6a46e6d58d4904, 0x40c4d00070e724818001b6313c47b09a31ce83f9c9657784d84f8f033e4d3a1798e29c56008ca846b25feeb9578e9dea0e842eeb606cfd76cc693880f1759e38c833287ab71f0213319232a6a46a0dcdab1a9209a8fc96a7, 0x1d085e008e776d84329e47352411b9cabc90084db000c3182d40189001c47a10f0f31c538ac01347d8507f392caef0738ca846b25feeb9578e9dea0e842eeb606936ef827ccfcfd3124594a9b62681ff246546e6da723e52, 0x40c94b08275042a6efc4ab36c0038af147a917db565fcc66a54d800ca9949b4a75000da9b46524a400305711e85e633c8d6cf06db952806d58972a37c6ada4e327a436c00388f42f319e46b3a7347d8507f392cbc578a3d4, 0x82dce788f4276659458f15e28f532fe5b2086a655ab7001c47a179834639cc49b622c6d800711ec2e9cd1a0fe725978af147a83a10bbad76cc6938bfde850075cabcf306254addf2f3828738ca846b245d6791ac4dbbe1b6, 0x578e9dea0e842eeb6068e726c27c654231da50ddb00f1759e33c8d61e09c564b1af304d0db1bd5d6dfefd67c7c182c6b85fc91953526a36d6adccc2d0c1fca85d000e2bc51ea1a92090b568000c6eadda16a4c90adc006b0, 0x7a83a10b8ede850046551abf45c5940006bed9b182e1000e9cd1f11ec283f9c965e2bc51ea0e842e50ddb32c0bf9f15b800e23d0b1837ac65193cc63136c00307e626d24d0003fde73c538af11e85004d1f6141e595de6b9, 0xe29c5788f4280268fb0a0f2caef35cabc74ef507421775b035758e726c27cdef7c19508c7694376cca3cc726c6d28d3997175ceb80037ff2dde73e6980bedf9d05fac1281c7bbae001c44d18e7ec283f9c965778e9f8af14, 0xe4cdfdfef39e29c5788f42803ae55e1a31ce32a1193674fd85079657a83a10bbb64e6d131d3cdebba61d02077c00031b62736cdfdd39a3e23d8507f392cbc578a3d41d085df46780bd9cc45e92c48d91e68006feaddfef39, 0x41fce4b2bbc26c27cdee54268b40db104e2bc51ea1a901ed59bf8ba74e3a10b8ede85004653f8846eb5db2756d2b8713bae070b27934a32e2f830c60b1664a1d04882dd8912525149ad92cdc90d58cd4c088596a60400636, 0xc4e411bfbfde73c538af11e85004d1f6141e595de6b9578e9dea0e842eeb606aeb1ce4d84f9bd287ab78cad056e605d7328f31c9b1b43f0ec60400714e2268c73f15e850046542326dab41c2c987fc99d7000e2268c73f61, 0x578e9dea0e842eeb606aeb1ce4d84f9bdef832a11bb603c0f2c9523cf19f1bf6091f0ca30c39d741e4903b384dac12dab2800189f889a31ce4dbbe0f87fbce78a715e850075cabcf31cb5e6a736500032a00f268d58db35f, 0xec283cb2bbcd72af1d3bd41d085dd6c0d5d639c9b09f37a2e865423287c65db00f268d58d490436cd7f139810b8201944ab520cb3aeb6c66da632c63673ad3b5398100189dbfbfde73c538af11e85004d1f6141e595de6b9, 0x650001fef39e29c5788f4280268fb0a0f2caef35cabc74ef507421775b035758ba1ce32a11bb601f9232a181dcc359ab679520cb3aeb6c66da6351b9d741a9cb76246958d70d37b3020032a6487fbce78a715e23d0a009a3, 0x29e3ba6a981000dfdfef39e29c5788f4280268fb0a0f2caef35cabc74ef507421775b035758e726c27cde8ba19508ddb181025e61941b6c6dd60d7e636aec896c282a47648d267396a4a0c0800df435b30679644b6141592, 0x7a83a10bbad81abac7393613e6f45d0ed194fe11d3f6ef908ddb3e801e607bdee6df435994660cf39232a290659d75b6356208cdb51e98250e815739dd4ed2b13e1a6bedec6e375d56d8c98e52c253b5a9aca4fca6a8d4df, 0x13e6f45d0ed194fe11d3f678508ddb3e801fdef730d66519e724654521d75b635666da8f4c2ae73ba9da56276be371baeab6c7849a9acaa344e4a7d44b7c800a78006feff79cf14e2bc47a1401347d8507965779ae55e3a7, 0x445e6d0e49079a0bdf00002d754de6800cf19f087bae001b986b328cf39232a75d6d8d5b51e98740e77126a769589f0d37b534001d39a3e23d8507f392cbc578a3d41d085c739811aedfdfef42802ef35cabc75b03575936, 0xca84d1ab35f7c1a61f00007405b9cef39e29c5788f42803ae507aae34639c9462774fd84b2bd41d085c6bbfd1da329fc23a26c27cefbd557908ca1f1976cfa14875d6d8cdb486a3d4fc9b1b4dc0eddb539e1d6d6436e9a00, 0x347d8507965779ae55e3a77a83a10bbad81a39c9b09f19508ddb00f37abadbf9811ae53d4d1b675ca419b3e0c6c048d7f58cc6c896c282b2453c00714e2268c73f15e8500465423e72ed907ba7ec2595ea0e842eebbaee48, 0xe23d8507f392caef073f15e850046542376ce9dea0e842fa63aee7872caa75c98152adcee9f923020038a1a3e23d8507f392caef073f15e850046542376ce9dea0e842fd773c793a5c6e0c0800174ff79cf14e2bc47a1401, 0x74ef507421775b0347393613e32a11bb601f85f051d1740c01ae275c91951aeb69d3198baef185539e33ce121acb874918135e627c9b4424f8eb183645340005d9fb41fc55f471452adf360e325c7762c7e7035e0038a1a3, 0x552cd57ee36c65b05aa2ca5c70ef1adfca407302b8681ab4763b9390d000316e2e7c10ec002be740ab8944e97c00033c8d6d2b86009128740abb2a672e6bc61d700029e2e9fef39e29c5788f4280268fb0a0f2caef35cabc, 0x600e7c91e7196addcdc179d5788f1e2e3366b29aeb56a378f8cfe11644a0af386800068f88f6141fce4b2bbce29c57a1401d7239c9b3e0d2a7edd3bd41d0ff50b8ed194fe11d3f6578eb606bc213f08ca1f3c76cfa007f18, 0xce52d4dc179c78cd9aeb56c238f991282bce2f40029a29e2e9d39a3e23d8507f392cbc578a3d41d1d0a00bbcd72ff473a171da329fc23a7ecaf1d6c0d26c27e11bb601eb9c5ee78cf235b4abae52af8312b7c0d19cb4c1d1, 0xe850075ca0f52a68c739167faaf3b0ba72caf507421775a329db695c4adf05eb2c66d8db19354594d5acb7bcc26a1c8490e17a0032fe10c22da991282bceb2800123e2bc51ea1cce23d85d39a341fce4b28e842eeb5db678, 0x26dce75cba7ec283cb2bd41d085ddb11652af805ef5de319e33c8d6d2b8db12b546f98d7197a4cbf845ab8bd001c53889a31cfc57a140119508dd3f6141fce4b2bd41d085ddb69817bb9994356ca82f400698e73c538af11, 0x1cfc57a140119508c9b6b974ef507421776c03c5d14f5341a05ebae520cb3aeb36f0bb980eb28c91951b6356d47a61f039dd4ed2b0d62721ed7c6e6f06ebaadb1e52c24d0f32eecddc1a000714e2268c73f15e8500465423, 0xd4544158006d6d3b5314f0019e107f11e29d879c965e2bd0a00ba77a868c7421775bde073bfd7d19f335b7f580bd4341e02d86fc4fc251921a976cf7a302f516151b804380035433d4645e800e2868f88f6141fce4b2bbc, 0x41fce4b28e842fd0a00bb61ce084076791ad8db3c3de06ebb9ec322504eb7bc2d8287c65febe8462578159002fa48dc010e370dd0878a45520ab134316c022bdd6acdf6df1b3812c75f35c8ac00d1a1cf01dd29e27e8d9ef, 0x2d86fc4fc250d4bb4a8d1821c001d3f15e28f50d1f11ec283f9c9651d085fa140176c39c10e791ad8db3c374148d5f13360d58df1d33670258e9a9b910d0780b61dd13f0946486a583478ce900000e9f8af147a868f88f61, 0x6af82b1336a6c0df356389f499af082f5f2e1a0649e013e5440002b74fc578a3d4347c47b0a0fe7259474217e85005db0e704203b3c8d6c6d9e1ef15b06ebb8ff0be7b0eb7bc3fd7d073091b802019f335ac05eab50341e0, 0xecd50a89b86e843eec67051763f858ac4b2794fddb30bfe39bfb7e025f3422c592bc71080100001c08e015e000e9f8af147a868f88f6141fce4b28e842fd0a00bb61ce084076791ad8d9ec67821dc49aa3adef19f33a37f, 0xef050f8cbe8e259d03b374bb1a433836005f63e480ac44e2916a15e581ac815800056e9f8af147a868f88f6141fce4b28e842fd0a00bb61ce084076791ad8db3c3de2b60dd771fe17cf619128275bde16c143e32fa087712, 0x53cccada02b0000ddd3f15e28f50d1f11ec283f9c9651d085fa140176c39c1080e201a28159cc15c038003a7e2bc51ea1a3e23d8507f392ca3a10bf42802ed873821201a281580ecf235b1b6787bc56c1baee3fc2f9ec3ad, 0xd2a6c30810e0018d9b535dc205fda9900001c47b0ba7e2bc51ea1a341fce4b28e842eeb7a14011ce2933e66bc780af370686fe780b61bfce427e12cb56ba325768d7bfe2b8003a7e2bc51ea1a3e23d8507f392ca3a10bbb6, 0x3ba27dd8c251921a986c0d33a8e68f3f65962b8003a7e2bc51ea1a3e23d8507f392ca3a10bf42802ed87382175bde16c2826440381b9cc246e005768a6af9e46b67ccd78f1bf82b6ac1a0f016c37e27e128c95da40307d22, 0x3c32f0ad800d5c8bca88002d77308700006ee0091f15e28f50e600e7b0ed9d39a3e23d8507f392ca3a10bb22505d0a00badef0b6073821d5aff73c6791ad8d857357d15899b010e6e9ab1be3a66ce04b1d3537221a0f016c, 0x7289a40063cc92dc917800c2f829ae1c000083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0b61413b66442baa7eb706ee00070e7042fa373356c92439ca9514d3a8ec2ebbdf6298f26a62b6dbe45e7b4c25f400111, 0xec283f9c9651d085d91282e85005d6f785b00af463447298e14d29a000701db3a7e2bc51ea1a3e23d8507f392ca3a10bb22505d0a00badef0b60738216b8da71222f6cad8741635df63154d000d2b83dab65345ed132366c, 0x75bde16c2826442baa7e8ac320ddc000e7b18db0f6956e8701bf2695359b1a268cca791f7b3566d2d377aacacaaebb766f2dddbc53480075dbd1d7000e07bcdd7000595b9b752ca001b9b742ca000ed9d3f15e28f50d1f11, 0x1ce0871b322504eb7bc2d86d4d7b12b67c6ad5307b56c92e54a7ea3df6a68003a7e2bc51ea1a3e23d8507f392ca3a10bf42802ed8738212fb8db4aa69eb09a4003a7e2bc51ea1a3e23d8507f392ca3a10bf42802ed873821, 0x744e8753a69000e9f8af147a868f88f6141fce4b28e842fd0a00bb61ce085d6f785b0a09910aea9f8641bb807b05f71b61e6e89a54d6106ad92709b9529fa8f7d97d000e9f8af147a868f88f6141fce4b28e842fd0a00bb6, 0xef0ed973b282fa0000703776ce9f8af147a868f88f6141fce4b28e842ec8941742802eb7bc2d81ce085c00aea9f864bee3ccdd885ab02bdcda331b3946a870307b6a6b8da708624688d99b2e38c8add9348c5df62b800682, 0x8bc0038af147a8410d4a358840005761a01ced9d3f15e28f50d1f11ec283f9c9651d085d91282e85005d6f785b02acbeb416aea6b4c3de0019b815b88d18a68000d6cf283f88f14ec3ce4b2f15e85005d3bd43463a10bbad, 0x3f62ed7052527518caba8886172830951ae318c0016b8c718c00708a9118c00714e2bc47a14017fbce507be846a4e930d428bcaf1516b99c917800711ec2e9f8af147a868d07f392ca3a10bbade8500473c0dbb8324684d6, 0x9200031b619534d148cf15e28f50e26957418935be1e7d00adc463ac8edf5b834d73b8e340ea0d45a99b09d3c1f91a2145e14d18c5bd8345924000119e2bc51ea1c4d6e83f88f61e72597a140174e68c7421775bde0a1be8, 0x52a9cdde5d092000388ba7e2bc51ea1a3ec283f9c9651d085fa140176c39c10e36d2bd605761a01cf619128275bde16c619d147034c6747418914d1c4232e25a2e906c12433637d6ed90862efb73ba8f53c4269d83f22b69, 0x712d1748638cd8d8015b88c8edc1ceea218ad39b0e81d4d918e9c428bc29a318b7b068b00700015d869db3a7e2bc51ea1a3e23d8507f392ca3a10bb22505d0a00badef0b60738217fb8db4ac90a9f9f1bff9719227dda9e0, 0xc6d241aa01201cdff051c06d589b083606f9be75600e000f7a4801215d869d3f15e28f50d1f11ec283f9c9651d085fa140176c39c10e366a8039ec322504eb7bc2d87d18674561e381a633a37d6bce814d6b7c21890e2119, 0x3463a10bbadef0b61413b664553f3c6ad1ceff4ab7c074cef0f016c3ba27dd8c251921a986c0d33a8e68f3f65965580037f381899b037cd58a68000ae7b0e9f8af147a868f88f6141fce4b28e842fd0a00bb61ce0870d3de, 0x7bda40a7b60d445580000e15cf61db3a7e2bc51ea1a3e23d8507f392ca3a10bb22505d0a00badef0b6073821a9f9e1ba7126a8a68ab6266afa61ef6a229e558006fb73be49ef00002483f88f14ec3ce4b2f15e85005d3bd4, 0x8552400020fe23c53b0f392cbc57a140174ef50d18e842eeb7bc01ad7718c00689e0117800701d291080000e15cf61db3a7e2bc51ea1a3e23d8507f392ca3a10bb22505d0a00badef0b6073821c6c55b0ce8ac3da61ba712, 0xe23c53b0f392cbc57a140174ef50d18e842eeb7bc6ad1cfcf1febe885436089bbaef9e9cef8c926dc85d8c0d7780615e18f3a4fda12b02a5b32cfe5e88e3af0f0c8b0300039c943e23c678af147a81d9aa1c06fd9ecdc10f, 0x75bde16c2821ad9e75b97d01c0de318e7043ab78cbfd7d03d0cd490c3edfb0b8182f46f0353ba13eed4899e02d40cd573bc7644a1f06d089baf00963a916d19c424244a78524c9b97d694f5060b500600037e74035b3ca0f, 0x42fd0a00bb61ce085ec0ae01c55b730d61565f73cb57885a61af3a08bdbf80c67bc4edf9c4b786bf85f09e536a6d1b19e396c0d974700e001ce4ab0ab15cd5f4c3a06bced9d3f15e28f50d1f11ec283cb28e842ec8ba1401, 0xd31a3dc335670ed9f45e537240ac003601b82af4763974ce3f566676e82b8003606cba3855800c6b8cdbc02b00083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0bd415818000e9f8af147a868f88f6141fce4b28e8, 0x6c03712168e6e8e9b56242001a51ae3a0d31a3db395644ad4e8fb56484d1323e536e0e1f23242000d9d94e3ad16e4521000c26d5b7361044a001ae1c0c72e19a1e8b2ac00310e8ad298671b61fdccdf815b6015cd71d0639, 0x2cbc57a140174ef50d18e842eeb7bc2d8504ed99168803199c73821d15a530ce8bc420ad216356e801755b8d7b1bedef6a3d30dadab649484001ec6876d6f6000680d4cf634dbd800129924e3569cf60006a2d0ee2524800, 0x76cc8b44018d16085fea422fb53c343b7cf0e4e4811e0f4dfc8b295c96819b564c920001d3f15e28f50d1f11ec283f9c9651d085fa140176c39c10a422fb8d8b63bc26ddf1fee356c1ab2dede99200000720fe23c53b0f39, 0xcddadc494719367967500055ad14344e4001c47b0ba7e2bc51ea1a341fce4b28e842eeb7a1401d5bc87d393513eeb1da9dfd7af5663000e2268c73f6141fce4b296c7784dbbe00ee29c57a140174ef507421775bde16c282, 0xe725978af42802e9dea1a31d085dd6f785b0a09db322d10063458e70433931b17d9d599e7900001da226375341fc478a761e725978af42802e9dea1a31d085dd6f785b0a09db322031a2e318e704250f8cf3c1ac5f4f0e79, 0xd46e5689800c1edab0864c6894140020fe23c53b0f392cbc57a140174ef50d18e842eeb7bc2d8504ed99100ed10062318d62fb9e733eb79ef40c00715e28f50dc10f8553dc00715e28f507a19a8550a80000e41fc478a761, 0x41fc478a761e725978af42802e9dea1a31d085dd6f785b0a09db322a9e9080768803199c73821d15a530ceb7d1718daa2ad68a6e087c2a76edd282bde6c1a43dd356df7924a7c2a001a51ec5137bda61ef0007b0d5b7de49, 0x6fdab268ba6c4944c004c6e73db7889a31cfd85079652d8ef09b77c7faaf007714e2bd0a00ba77a83a10bbadef0b61413b6645a200c68b0433ca81e3676ed51a2c2a1f141434678f49867453de6c1ab2deba657737a79000, 0x9c9addc989223987e45ebc3ca2a238c4c3ecba05bdbb2089aa6fc9000124107f11ec25b007714e725978af42802e9dea1a31d085dd6f785b0a09db322d10063458e70438d9dbb5468b0aa725050d19e1ba619d14f78e0360, 0xccfade81ceacdd22c491e59011c50617d00003907f11e29d879c965e2bd0a00ba77a868c7421775bde16c28276cc8b44018d1718c73821287ab78cf3c7fa5b15e3bc81af949b6bdef8fda484f2a27b986b17da079e733e6e, 0x75bde16c282645a200c68bc33a29212ad6a8d15ba505380f79bf3609a3ab3123a648400388f6141fce4b2f42e2b241da935f4e03b8a40174ef50d18e842eeb7bc2d8504ed991688031a2e318e704250f8cf3c1ac5f73ca42, 0x64403b44018d165f71b3b78559e1213de8c61eb1ab60d58df0093296a6038005056a6d0f0864b6d518c003b7c6cd51a2b29a0aa6bd23de000e9f8af147a868f88f6141fce4b28e842fd0a00bb61ce084bee368559e1db80e, 0xc3289716ba04845b1573bc26c4a0548a9001c47b0ba7e2bc51ea1a341fce4b28e842eeb7a14011ceed612a426049080016b4f490800665e965f40020fe23c53b0f392cbc57a140174ef50d18e842eeb7bc0e776c0856c282, 0x74ef50d18e842eeb7bc3b661257191000cc1be80de5fe241e9ab225c69835b5367f518e7236a26e4a080000ecc1be80de5f1529e93d000e241e912e35c68d9d3d00002403b306fa037c47b0a0fe72594d18e7c658c5be367, 0xc34da9c6b6bc2791fcfe876c6e7752675cb0e6141000024df5bfe60df58c755b8c7bd89f16e1a71adaf24e87d0cd8f5239dcb19d5cc42a0019837d01bcbed5912b956d5927d438dd44f780020fe23c53b0f392cbc57a1401, 0xef0b25388dcc62c8a32471001a21a16a3d01a9215000c39d2def000d1003b306fa41fc478a761e725978af42802e9dea1a31d085dd6f7876cd51a9b430245f53d271592c69a12821b802718b22d570a9c63777bd8e713e2d, 0xe30e774c4ea0019837d01bcbed59cae49920003306fa7bc06f2ff120f489645e346cf22c00660df406f2fb5644ae5706b6a901829ba74b9160035165bd49200003a7e2bc51ea1a3e23d8507f392ca3a10bbb6635d0a00bad, 0xe72595d3bd43463a10bbadef0b2407660df4ca5ef65f1cf1c645b45f492427536bcdc1a1bf9e02d86fc4fc251921a9768bd916001d3f15e28f50d1f11ec283f9c9651d085ddb31ae85005d6f785929c743ea4d3fa9d91693, 0xb7344c00660df406f2f801eb198dab62ee2589f0d1c0c60dee8280001d9837d282e22ca5ef68803797fa134285522fcc344eb191f31b526ad3c9a2f12c4f86b182e16f782a81800cdda1db5cf2001c538af11e8500507f61, 0x6acd367939dd31dffa7b69cb146c0068841fc478a761e725978af42802e9dea1a31d085dd6f7876c37319009678ad984eaa714dd689cf2d30e768c00041fc478a761e725978af42802e9dea1a31d085dd6f7876cbf59aaa9, 0x2099837d01b6acd1323b297bd40e82b45d11d8507f392ca68cdc10f957461afd1bc32a9a90000cbf9837d01b6acd35ef1c0a37a8f5374f73ba628d800cbf9837d01b6acdae8db81d31a41ceb8ad4546c0037fcbf9837d01b, 0xe23d8507f392cbd09fef1534627ddaf7c3c05a9398f877881e96800cc1beb2ff11ec2e9f8af147a868d07f392ca3a10bbade8500473e19c4cdfdbe60af2eb8464eac13ee28f04e4a4a0000765fe2bc51ea711505d63319a9, 0x1c0d622c4001c4407282cc1be994bdea074174401bcbfd85d3f15e28f50d1a0fe725947421775bd0a008e77fbd6331b56a41494e037f55ae074c3a0a5a3249b06a81afdfbbbbc33caf11c9d284afd9812cba39480003a0, 0x960e81db3a71d085d9929ee85005d6f7828639dfe8c926c1aa06f777786795e28631e74a12deb6041728e42f5881981753ca8400107f11e29d879c965e2bd0a00ba7346f507421775bde1db29e664bd6dc53c001c141702e, 0x6bfa41c56a218ad39c5ea6c8c74c94cb0a8427ddaf7c3c05abbb8f8778c416e0ed40f8093685cbe30bc32d18001c143286500003b2f904e2bc51ea1a9cc1be80db56703a61af388c8ee75a76a63a7c47b0a0fe72594d1929, 0x6d6dcb3f548000e21c564773a53f51544001c4541329380dfc0765fe2bc51ea1a92099837d01b6acf7a81d0568ba2107f61e72597a140174e68c7421775bde0a18e776cab5c0af553cccb3a6986bce81c4624c8edc28c39d, 0xcbfc578a3d4352413306fa036d5a90711504ca5ef503a0ad174476141fce4b29a3381460dc10f9575434c7cb703891ae553737d3f2cd1800053f43d53000701a2e886bce83123796f7ab2a254873a53f43d5000191f50b92, 0xcc1be994bdea074143b345d1197e6320fe29d84b2f15e85005d3bd43463a10bbadef1ab473bfd76c410d4d18c33899bfb7cc14b5970b69d598f5c52e41e0780df89f9563243510f1506785ec60580092c4b16460b580000e, 0xe8468c73f1513eed4f016a50eef27292da4000388f6141fce4b29a31ce4da8c3bc3614600036ae23d85d3f15e28f50d1a0fe725947421775bd0a008e77fa3249b40deeeef15e1d684b49d6f51800148388f19e7250c07282, 0xf2d40c00688cced096b00001d9837d65f41fc478a761e725978af42802e9dea1a31d085dd6f781cea0994bdea07415a2ad6cc78f324b6a6d653f056a345ec11586467259fe8c09fa40782fc3bc504001b5711ec283f9c965, 0x34227e128c95bd452ab800cc6dab306fac6cdaf24b93c72dfb04e164eee12a8625d24d55ba37bc61540006636ced8a406ab6e9540006785ad40e9380041fc478a761e725978af42802e9cd1bd41d085dd6f7876c9c564b1a, 0xac2002ab80ea07822af800e30d7b4c55c00003b306fac6dc47a16636d55431e64072740f1cd57024df70b277f44e138c698ab6001b5714e2bc47a140141fd879c96574ef50d18e842eeb7bc2c94e239daaf9c778780b61b0, 0xe2bc51ea4aa8987220f57d000e9f8af147a868f88f6141fce4b28e842eed98d742802eb7bc2c94e210011f67b6158c0000ecc1beb1b711e84daaab812ab957f3bd61c4b8c53bf126fde9705561000d9f49b74c5edddb1609, 0x6aae0f126236ed5f40065fe2bc51ea1a92099837d01b6ad8db9c943e23d8507965e3268cdc10f6d72aeb1ad0101825bf57d9d4dd1bc62fb020039c943e23d8507965d5bc678af147a868dc9892afa471dd1df3911a6be800, 0x937d4e781943411a4ca00001d9837d636e23d09be812ced8e9aaf987079df11ba06ed892c680001d97f8af147a86a482660df406dab636e7250f88f6141e597a17193472ae81d63cef9b968718afa2034c609740df40963a, 0xe85005d6f785929c6c6994f3140c09674e30681be377d27aadafc9b00197f306fa036d5b18b5fd27ab1911a0001869a1714e2bc47a140141fd879c96574ef50d18e842eeb7bc2c998c50f56f19cef9bb8c1c072624b3a563]
private def sub_c_0_5 : List Nat := [0xcc1be80db56ac38d9a1711e855f45d8a89378270b3693293c33be6ee30e4f4c6467078eb23b7032800388f42f30dfc094f0000038ca63ea066500000ecbf9837d01b6ace9f8af147a868f88f6141fce4b28e842eedb1b31a, 0x7279d34ae39ac6049b4e09afaeebbe1bb26cef2c6800e7250f88f19124e4fb0a0f2cbab4d193523827e261e0224ef2be80001d97f306fa036d5b1b711e8563678609c2d9df37369e30e4f4c6467078eb23b709360000765f, 0xe85005d3bd43463a10bbadef039ddb3e85058d938ac9634d0a15527ab6d5ab0d8132855e4dd8df3140cbc812c7d6c0dfb697781a30493657fdf2bea8200003b2fe60df406dab636e23d8507f392cbd08d18e7cef9bb8c1c0, 0x6858d95fe5f41fc478a761e725978af42802e9dea1a31d085dd6f7876d49f3e290658b9d9f527000d0b1b01b6ad869aa60a380b871337c715ab293800cc7835b5354c14afc0068801d9837d01bcbe83f88f14ec3ce4b2f15, 0x287c65ab104353a61af3a07118931d6476fae75b86386d22032ce4671f8c9afea269da98e992985e1303302ea78198007050981300000ecc1beb44282d16d0b1b01bcbeafdab61a6a870293e19a4e00007660df5a214168b, 0x6d4edb443a7e2bc51ea1a3e23d8507f392ca3a10ba82d16ccba140175bde17a80ecbe39dfe8b91a406300a84192ed6ad80001d9837d688505a2da16366a8e040de5f41fc478a761e725978af42802e9dea1a31d085dd6f78, 0xd5035fbf7733caf11cab184afd96f514b94b1562800d5bc668a45d07b45000711e33ce4a18766a9d85d3f15e28f50d1a0f2ca3a10bbade85007568e7b023243577733d176cd800e23c679c9430ecd5356f7c87e3e2c0800, 0x74ef50d18e842eeb7bc2f5d5bc65fed9b03eb144fbac76bdf0b5777d7a3e1fb4d660a0f5375ca07a001b5711e3203b306fad10a0b45b42c6dce4a18766a883d4f714e2bd0a00f612cae9dea1a31d085dd6f785ea39dfe8c9, 0x41fce4b28e842ecc94f65f75bd0a00bfd7d186710b540cd98db57586bc04b12fcb6fad9f1263870cd8b2339bd4156c1e9532e86c2f53bc579ae41e8006d403b306fad10a0b45b42c6cd539ca0f53dc538af11e85007b0965, 0x7a8df9bfe64c70049a9f58a0b98c821a96d2202cd974000a0b45e8841fc478a761e725978af42802e9dea1a31d085dd6f7876d49c1eb7fcf8a41962e767c0f40052701d9837d688505a2da163676ce9f8af147a868f88f61, 0xd1003b2ff11ec283f9c965e2bc51ea1a32e8b173c63e37043db56632086a65597400083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed94832c5cecf96280007a03b306fad10a0b45b42c6d97f9c943e23c678af14, 0x7a7001e800e2203b306fad10a0b45b42c6c5d30f514a0b8641eb7ec7149c3366307a001af36acc1beb1b505eb1897e5b676c58c31237470c3172339ba4e00007660df5a214168b6845d30f6366a8d4d3d5140000f54168b, 0xe725978af42802e9dea1a31d085dd6f7876c7030536acc6d59b4ae1d2619938ac9634d0991650d58e44ba00001d97f306fa03798dab693e238db0c866c6f939533290cc001c52c5d598fdbe066001a214168b6845d30cd14, 0xd2a06f2fa0fe23c53b0f392cbc57a140174ef50d18e842eeb7bc3b64e2b258d342504dab31e506acda727514e30e234c52700197f306fa036d58d0391719a4f55b5fa280030563968ea080000ecc1be80de5f41fc478a761, 0xcc7941a2394c9d93db4da800003b306fac6c5d00974b6fe9eb0cb54a4ff2f1235c70d93ed40006bce23285270000f407660df45d34a812a4f8d9aa27a1539e30f2c5ab78d71a37c2e80032fb896bf946ad80001d9837d174, 0xd318931c39d71ee2f5006600003b2fe60df406f88e366a7d6331b56b50da570e270cce0748698714e2296e47a84e77510660016a007660df58d8ba7116feb140963feb16dc00678c3cb16db00001d9837d636e236a1a9f58, 0xe7250f88f196d2202cddc00016a2dbe1970203b306fac6c06f2ff11eb019b31b886ada60330000cc03b2ff15e28f5388e60df58d9a9f58cc66a48201b6ad6a0ba739287c671d647e96df5bfb7069b4170ce46b36e05c3080, 0xe7259474217664a7ba140175bde17a83d03797ca18e7cc6d58821a9d30e81c4624c8ede5b839dc6329b4838a18ba89a76a63a64a6585c0c70e2f2354213eed7be1e02d5ddc7c3bc620b7076a07c049b42e5f185e19432800, 0xa4f8b43300001d9837d636b516d832e956a89e832800b505d01e80ecc1be80de5fb6f865c08660cada9af7cbd31891c035670c8bf230650005d0330126fb6a2dbe19703c4407660df58dadb50576ce9f8af147a868fb0a0f, 0xa84001b3b91ca150800342e3149f4c5140019837d01bcbee01ab65196000032b4274fc578a3d4347c47b0a0fe725947421776cc6ba140175bde164a712e803b306fa03797f4ab4702593dbeb6acc7941ab369c9d8268a354, 0xd4940d91677d27aaf4db78cf79b27938d0cc0001e80ecc1beb88f422e8195a14f00cd2c28a677a8556dbde300ca00388f4201c1941eb42961451d3f15e28f50d1f6141fce4b28e842eed98d40175bde164a71d27509916ac, 0x2100033de776fd5080006501d97f9c943e23c678af147a86e087d53602b43048809e000344711ec3ac20b7392ca2c78af147a87108ccae2e800107f11e29d879c965e2bd0a00ba77a868c7421775bde1db0dcd549c564b1a, 0x2e93aa78542cf7871b7e95d0a04bba64f211df2d4113b5000388f6141fce4b2f427fbc54d189f76bdf0f029240cef2d400001d9837d695e7283d38f11ec2e9f8af147a868cb28e842eeb7a14011ceff4649361f50355e108, 0xcd56f13e93b518db556196a9ab15336765398f271043537003300001c0f658065c898dc3355bd2789f306facbe83f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed938ac9635a9281d636459df56367cc7940821a9, 0x9618dc32e60df597f88f42e2bc51ea69538141681d5ccd998dbf1043539b8ba50500019807660df5a54e003d96197f8af147a9c471b758cc6410d4dc0a0b89f0f55b36d4140000e07b2c31be440cb9837d65fe2bc51ea711, 0x75bde1db5050256a31b5b7ebadfc069c06ead5319627ab60340000ecc1beb1b0120cb87b3627a6fad50e05b70001980703d9618df22065cbfc47a1715e28f5352503ab9a17366632086a4ba687cdcdbed400001d9383303d, 0x75bd0a008e7d72ed46486a81a679434a39cc3ce7300041fc478a761e725978af42802e9dea1a31d085dd6f7876dd74346982d874a12b0228a5140006601c0f658637cc1be907f11e29d879c965e2bd0a00ba77a868c74217, 0xec3ce4b2f42802e9cd18e842eeb7bc0e77fb8d9a201228b87b3727a37043daa55338189170b04561f2dbcb9dd43398b62bc779034657265b928e9419928a0000765fe2bc51ea36acc66a482711ec2e9cd1a0fe7259474217, 0x7a868fb0a0fe725947421776cc6a00badef0b253880dee993dae36a1ceff4b62bc55cef2069361943b56e09f0ff7dccfb1ebc41fc0000ecbe037ba64f6d598c82715e28f50d4974ca0199ae03d9618df22065cc1be907f11, 0x2e851681e6e0ffa55a21c0c12df80680001d97c06f74c9edab31904e2bc51ea1a92e81971b945a079bb226a4d0f58c1ecb0cc1beb88f42e7283c0907f76a42238bdee253c03f80001c0f658711e84198a2f18d30e9f8af14, 0x3a5470a2800e23d0bcc00ecbf9837d01b6d598dab6955c389db486507bc578a3d40cd3abd4e7bc38df83f800d2a199bf301c381980067bc13e64a786600019407660df597f8af147a98dc3300dee993db5663ca0410d4b69, 0x5974718f00001d97f306fa036dab31b56d2bc47b0a0fe72597a11a31ceff538f980ff9ddae718d30514b62bc7784d87e2070fe0038a715e23d0a00a0fec3ce4b2ba77a868c7421775bde1648e7d72ed612bbc192c08f01a1, 0xc71915bb34e69a31753b6c96000007660df41ff1b65f036dab31b56d2ab8713b690cbc47b0ba7e2bc51ea1a341fce4b28e842eeb7a14011ceff70caad380d731c37dced4b4649360d5035fbf777786795e2393a5095fb302, 0x34639dfeb7fcf8a43555052d8ef2d4726a0a0015e136d58a995d93374c04a6f273b50001bf80ecbedab31904e23d85d3f15e28f50d1a0fe725947421775bd0a008e7d72ed46491481b38543505000701ae37fc485bb3e329, 0x3463a10bbadef039dfebb65ab6a35cbb584aef06486a61a780ce9dd81afde8f239596fd96a800d55a4c07660df58db88f6141fce4b29a31ceff4b63bcb51c9ad400001d97f306fa036dab31b565c3a4f1b711ec283f9c965, 0x63c00007660df41ff1b65f036dab31b56d2ab8713b6901bc458f4b0d26b571fe3da4adf322b4e6dda856a80001d9837d6950fec7b88b6acc6da72fae1036d5b13e369614170e6936cb8c107f14ec3ce4b2f15e85005d3bd4, 0xcd8ca5a251bc8e1fc002d501d9837d07fc6d97c0db6acc6d5b4aae1c4eda78af147a86a48206507bc458f63f6538e322b7e69cd370e6a7f5354db64b000003b306fae23d8507f392cbc578a3d4346f79bf9b821e70255aa6, 0xcc1be80db56c4fa57ac344aa791fccd1bc33414004a66f78c25800001d9837d695e2355fac6365aa00007660df5a540686507b97f88f6141fce4b2f15e28f50d1b6acc6410d4ae10ff8d96acb0c33878e07a937043dbf4ab, 0xe2bc51ea2d5cc66a48201b6ac1941ef11ec283f9c9653479ef361b821fea6584ab9e18e994b92c6d91a753729e000007660df5a543fe0a6fc1973667b01a0f40de5fe2bc51ea7116adea713d05c6de66b1cea9e13c00065f, 0xf30dfcdb636c759d9afb29b8191682b4e69b91b50b8571d8928d800c71915b6d0500003b2ff15e28f516ae63352413306fa036d5b4a87fc15c47a137e9e1e61bf9b6c6cd7d94e27c717027800001d9837d6950ff829bf65f, 0xcef9d9d0624c7586b8af147a86a48207fc15c4594dc0c8b415a734dc8da85c7329000e8388f6141fce4b29a31ceff5389452d8af1de1361f881ca280001d97f306fa036b5731b569e186b8af147a86a4826950ff82b88f42, 0xcbfa543fe0a5ab98dab4f0c3546f373296fb9b24db450fe00278065a379b80765fcc1be80dad5cc6d5b3be1ae2bc51ea1a9209a543fe0acece8312145c6cab6e0329a0ae432332900003b306fad2b97c0dad5cc6d5a7851b, 0x287ab78c8e77fafa16ab7f3818295fb562086a5b4ae1c34a9b49876c7adf172329c8ad14341e037e27e558c90d42a0cf0bd8c0b0012316b125455f80069cdbb50b290019b9c061aceed14e066c6fab540006501d9837d01b, 0x24f7887f15e28f50dc76141e594e078ec3358e780000fe04807660df406f2ff15e28f51bfe0a6d598dab104352b858f31e00003b306fa0fe049ef00d0ca0f40de5f41fc478a761e725978af42802e9dea1a31d085dd6f78, 0x3532ac1efa963c197a140174e3a10bbadef039dfeb6a5c389ea9cf06fb9b245e196b9893e5b7973b96b50b04561398b62bc779034657265b928e941999cc0003f865917a9351c8b001c478cf392861d95fb1e01d9837d07f, 0x1d9837d07f024f783283dcbfc578a3d4f5339b0537d9619b313d53917866787cbd31891cb39bcb33980060a6bce81cee24c8ede5c96a1c8cdca7800001d97c82660df41fc093de57e43f88f6141fce4b2f15e28f50dc1a3, 0x1d085dd6f4280239c5c8d2b6b80d438c976b4600000ecbfc47b0a0fe72594d18e7a3027e901e0bf0ef27300057ec7807660df41fc093de0ca0f72fce6cc6dab0537d9619b313b45aa68be45e59c32e5a786989160015fb1e, 0xa313998f37dcd9919c9649246730879b8d5aff44fbac76bdf0f016aeefaf5438f8620fda6b4a55ec9acccdcaa627e4a051b1f0000b5d1ba360038454aa36003817062805000036a01d97f88f6174fc578a3d434683f9c965, 0x26c1aa0699e578a7e52c251e6b7a760aa17d616e52291f000383eae1542a80000ecbf9837d01b916d5b3183d700dab0522f41fc478a761e725978af42802e9dea1a31d085dd6f78921a8c3f8127bcafc32d53608ed99c2b0, 0x26d035de2bc55863ef1a6b000afd8f0650fe0480765fcc1be80dc8b6ad98db560a6fb9b01eb8045f919c9490d4792491f15e28f50e63de21e6e107f11ec3ce4b2f42802e9cd18e842eeb7bc0e77fafa2a9b045613987c0c9, 0xef050c73bb657e6e087b1e91673091b806ad92731b6ac14df6580f80038d138ac9635d39bce75c48d7b8c4d1ac70c43226b13e783bbbbc620c0076dfc1f000388f6174fc578a3d434683f9c9651d085dd6f4280239dfe8c9, 0x41e5978c9a3cd9825b4880c1526cdc10f85b2aeb1a8700003b306fa1f18d83f8127bc1941e81bcbf57eb0b806ade8f24e6ec2dd393580001d9837d07f024f781e81bcbe83f88f14ec3ce4b2f15e85005d3bd43463a10bbad, 0x6351c65326bcc6d5943b7f381a4cd037c1f00000765fcc1be80da6bcc6d583f8127bc0f47c6368e329832f15e28f5143b7d3819dfd4b019d4a1c0000ecbfc578a3d44d798cd4904cc1be87c6360fe049ef065e7250f88f61, 0x41fc478a761e725978af42802e9dea1a31d085dd6f7876c9c564b1aa0757f1f29b21027cf077733ec416e5154d60003f81207a03b306fa03797d07f11e29d879c965e2bd0a00ba77a868c7421775bde1db3de1f18d938ac9, 0xcc1be80da0fe23c53b0f392cbc57a140174ef50d18e842eeb7bc0e76fe9af1b3544f42a73c2e750eda94fb800d0780b61bf36027e128c95bd48854800c5b8b9af29f0019837d01bcbf98d12b5fc4ea1c0007f024dfc7c00e, 0xf468964866c6d5a95a1b4cc8c9ac003a7e2bc51ea1a3e23d8507f392ca3a10bbb6360c6ba140175bde164a711f01fdb529b21027cf077733ec416e515210000548f80fe03b306fac6d879aa27a3600007c07f0241941e80e, 0x686ab0007124f58c5b3aac0003e1aa00e07a1943f8a93609af0d627211ea1d3f15e28f50d1f11ec283f9c9651d085ddb31ae85005d6f785929c72fe6350e371916ab6f19efd4a7a50e0027969b4f4001aa660df406f2fb80, 0xf479bb43e7bc2dd39438003600387c108f50e9f8af147a868f88f6141fce4b28e842eed98d742802eb7bc2c94e22a43f86507b9837d3544d789f0d287558e246e322d56de1c6e6c4d6001aa61a025a1d5667be96dbf1ce85, 0x73cafc649360d5035fbf77778af11c9cf84afd97f4cb5bc001cf711ec2e9f8af147a868d07f392ca3a10bbade84ff44fbb5ef85abbba9255444fdace957e001358a907a03b306fa036e02b0e27c359edc4b78c5eab000380, 0x7ecbfa659cf000d9dbbea05bc001359b001c3e0847a81521941ee60df406f2faaccdda1d6f7a3cf785ba72ac0002a432aaccdc9ac3f812e23d85d3f15e28f50d1a0fe725947421775bd0a008e77fb58713e2dcf7d2dbc623, 0x76cc6ba140175bde164a710fe04956561ab99efa5e77c72d2343b6fd0ab7b12abfc46de349eac644ab00038239eafc00711ec2e9f8af147a868d07f392ca3a10bbade8500473bfd57e3249b06a81afdfbbbbc5788e4e7c25, 0x778f816f000741c47b0ba7e2bc51ea1a341fce4b28e842eeb7a14011ceff4649360d5035fbf77778af11c9d284afd9814cb57e0000765fcc1be80d83d0ca2a4d80f8211ea135a8774fc578a3d4347c47b0a0fe7259474217, 0x4fb4d6e0af64fa002052fb5ec0003f8126fa039566634d6e9f8af147a868f88f6141fce4b28e842eed8d831ae85005d6f785929c56f1a06ef88dcf1cf340001bef11ec283f9c965e8468c73bfde2aafc4fbb5ef878149113, 0x13eed7be1e02d5ddccfa9257644d885159c0b44a2278b82680003a601d97d56663209c538af11e8500507f61e72595d3bd43463a10bbadef06c164a711f01ff306fa03639dfebe81924d87d40deeeef15e1dd84b35d86a78, 0x3419bb0d34807a0008407f024df71c80ecbfc578a3d455998cd4904cc1be80d83d0ca2a4d80f8f509ad43f11e8500507f61e72595d39a31d085dd6f785929c5febe834189716e986eed238c62fd0ed7da8b6fd27a94e9a7d, 0x287c47b0a0f2cbc678af147a868c0765f1526c135aaccc6410d483dcf78244000d37043e55c2dac6034000a90ca0f73667b01cab331a6b01b26cca58d01a0000765fcc1be80d83d0ca2a4d80f8211ea135a870fe049bee39, 0x84fd5bbc2c984cc6938f48ef2f834c07f001c538af11e8500758416ec3ce4b2eb1e77c65fd06b84fd5bbc2c984cc6938b7ed10d1dca61cd18d0713b7871237355b092b8194001a7c2bbaf73ee907a00305e3a69203800739, 0x3c0ff419bb2e28fe835c27ead00756bac47ef50efe692cbde3062c984cc693897a114dbed844ccbc0a0309a9a0f938f22513310e6d29fc3cfc8854800e23d8758416e725945889f3c0ef3a171576bc5200eb1e77c65fd06b, 0xa1e8d1298f89273085307f001c1b571ed1f00031deb082dc47b089f2d539caee39e2bc51ea368cb8dbf2f1a92092a8548a90018e5b465cee7ac20b739e23d0b8abb5c77d844f96a9cea9346688e33ac79df48e79cb0a895d, 0xe23c53b0f392cbc57a1401d63cef8cbfa0d709fab7785930998d271c77d239e72cd5af51fe89f758ed4b51e03bfddccfa3f9cec41fb3d52ba5455207fcee22a26028153943239986dda9740e456d2b672f51525274c9d153, 0x1db251caa3262a40060cee7a23d1eb082dc478a761e725978af42803ac79df197f41ae13f56ef0b2538f48e79cb058bfd0fe4d8648fa779035fb96c473055fb2e95749e26c5be1801fc0060cee6855aae69c73a2358416, 0xe32fe835c27eadde3062c984cc6938e3be91cf3960b17a8ff41ee1c6aa8570e87f0488b9496c576b055de0c983c3e8ddc0d7ee8e5fb2e9152420d4953cbcdbf2e368cc735ccc0a69261fc00715e28f514de43352da731108, 0x92679114a4a4a256ecac9d0c1694a895c98218000706d5c7a0ae000d6105b88f6113e5ab9cf42e2aed744719d63cefa473ce59c5273a965493a7460c068370c54800ee79a71ce88d6105b88f14ec3ce4b2f15e8500758f3b, 0x52539c54a96549a31a0e2db86d6d68e13a2a6a430000e73ac20b60c4e3ac61373be23c678af147f41ae13b1aec2597a1401eadde164efacc06604f9e07faed419bb2d5b133b9e88f479a71ce3be91cf39600ec30d6c54a2e, 0x5930998d271c77d239e72cdf5980cc060bbe8b94949301c79114a512b765c19800e29c5788f42803ac20b761d63ce79df197f41ae13f5613fddd881e02d4ed706773d11e8f1c965ef0b2538e3be91cf3963d47fad54cf860, 0xec3ce4b2eb1e77c65fd06b84fd5bbc2c984cc68452717a8dfbb9e88c760f7d18650ffbeb3019885a6f0bd41e0660cc00711ec227cf07197fbac20b739e85c55da8337645abb9e69c73c50b2c01d63cedfd06b84fd5bbc60c, 0x4d1c69d886b3be63a13bf70fec39ef8a9000b258d271cc1bf37f6896858ed6c79a0fe00358416e23c53b0f392cbc57a1401d63cef8cbfa0d709fab778c18b261331a4e2f50841a960397830000c19c538af11e8500758416, 0x7f41ae13f56ef0b261331a4e3d239e72cf46d774a03dc2fde454b5542ba5f7d62acb8e61cce22c8f29b516a17223a400661cf3bfb44b42c77983958e90dbc53583fa7a9ac60b3eb84db138cead47aecd1c73f812ffb92415, 0x4f137c84000c72da720f73c77ac20b711e29d879c965e2bd0a00eb1e77c65fd06b84fd5bbc2c984cc693880e1d39dfbce98740e230be4742adbb2e0e9001dcf446396d39071deb082dc478a761e725978af42803ac79df19, 0x5930998d271e91cf3960b17fb86b3bf79d29a61c4280d183ec8c8038901c61f0fa13eed4f02927c0ef001800cef86b8af752ae4f61c9088bf97d0921955c9f1dacd51f63ec00677c77dcf21b88d10da7466622328490ca96, 0x82dc478a761e725978af42803ac79df197f41ae13f56ef0b261331a4e3d239e72c007e8daee9407b85fbc93d152d574bc39df58a84b48242884f91096001a2358416e23c53b0f392cbc57a1401d63cef8cbfa0d709fab778, 0xc77d239e72c162f50dc157006660ba4ae2ba502a7096001dcf446396d39071deb082dc478a761e725978af42803ac79df197f41ae13f56ef0b261331a4e23a401896f46d773064ed29bebbce96d2ee0dc268c006003446b0, 0xd5ab9e49e3bee6661a38efd1197f2264f899e8f522e0512da32765c1241181468cbace21b7e7708c00251caa3263a4001fbee79a758416e23c53b0f392cbc57a1401d63cef8cbfa0d709fab7780804134460c5930998d271, 0x5930998d271c77d21ea3fd0807ec4b0e99550b47d1c42ba500cc3b5d1930e6564e5248b8f200ec30119c4383d2e10000761d63c5858f13e2af53a14131d109fab77557d035f2a3f7ecba140719083ce7a40c9ef0ee1febe3, 0xd63cef8cbfa0d709fab778c18b271df48162ff65519338857746349394ef362936194afa73a9201d8628d28008010000639c19dcd0ae066d241030355cd3a2358416e23c53b0f392cbc57a1401d63cef8cbfa0d709fab778, 0xee79a7446b082dc478a761e725978af42803ac79df197f41ae13f56ef183164c266349c71df48e79cb058bd4352410201b82ae4f44b5b0ece00ccc4ae2ba502618030004138af147a86a7b9e88d6105b88f61e72597a1401, 0x9b5be970289051876eb30100600082715e28f50d4b7eee7a231d833007ea5ca68c0060031cf73c1800f21840c0cc05b46a4cbba09d18030018331de416fcc0724e5ed49a9da93a3d04d1dc9e17c15a05b700ec30d6c20000, 0x7a86a706711e8500758416ec3ce4b2eb1e77c65fd06b84fd5bbc2c984cc6845271e91ab458bfd6fddcf4463b0063bc5f919d18d25ca11fc739a5de3692d8780e53b582aec464c1e81a6f11cc6985b4adfb1985d39832264e, 0x9260cc006b0d63ce79df11e33c578a3fa0d7d8613f567eeff606a397ed058b641531f9e306742802597bc2c984cc6938f48e79dcf4463b17e2a86d119c09a30fe2e969272af061d45dbea816603c86623d0280004138af14, 0xeadde164c266349c7b9e88c096c0ff22e99924cf2046001ac358f39e77c478cf15e28fe835f6184fd59fbbfd81a8e5fb4162d9054c7e0ce85004b2f785930998d271163cf3b9e3b6927297d4aea56660fe2e98f5780f222e, 0xab278401800d61c520ac16e23d879c965e2bd0a00eb1e77c65fd06b84fd5bbc60c84cc6938f3c3f8ba63d5e03c88ba49860001c47b0eb082dce4b28b1e91df09b3bc7745b1f694be29c57a140119383358f3be32fe835c27, 0x63422938f48d5a2c5ea3fde78dfbb9e88c766a48200321e36089e7807bdf1dd7a326c324ef9bc0caef206bf7c725b0c7a396d2fb60abf6296f1814033d18710ba469330248308463f8ba43047a01cd54d09e43f28630e4ef, 0x371de0c74fc578a3d4347c47b0a0fe7259474217e85005be8035040841080034f97f73732e47c53a43e3042c07313686d39770865e6a40840060ce29c5788f42803ac20b761e7259758f3be32fe835c27eadde164c26, 0xdcd843cce5ecaedac1980001b8ef0600e0439ec19821001825b4828dcd8428fe9506600304e166b5c478cf3928620087f15e28f50dc00dee7a231de0ce84fa3d48a95a1a337d5636939a1c1e25d30e45c6718d278bf54828, 0x6643f8af147a86e388f4280283fb0f392cae9cd18e842eeb7bc2c976c9c58d6633318ec07773d11318a1f19693e6746647cbc7108cb6bd65a8f52d631341185349393294c3000001bcf388c2d2751fa1ca1a437c8823000, 0x42eed98d742802eb7bc2c94e3dcf4463bc8f977c936be9da9030b8812d29b49b22723ab03080074fc578a3d4347c47b0a0fe725947421776cc6ba140175bde164a711b9a6d910960018974c391e31a4f4dea90c200006e0c, 0x370037b9e88c778339c943e23d8507965e85c64d1b6be9c26b51e98e3011bc07cbd3329b49b91d187108ccb316200006e0cd4931b88f42ac61185349393294c2300004218006e0c066e9f8af147a868f88f6141fce4b28e8, 0xd4adaf2f6a4747a07417740c000006e0c7d02a77d773d100ddd3f15e28f50d1f11ec283f9c9651d085ddb31ae85005d6f785929c71db987422c724e5e701a934c682e30d1e38ca6d27ee9910b1000e6312ba121fc578a3d4, 0xc0cda352647d02db85f8006fd8331db47c2fdcdca68c70fdd1410030ca10303368d4803b23e816dc184000210c003706033e29c5788f4280283fb0f392cae9dea1a31d085dd6f78592ed938b1acc66631d80eee7858308b1, 0xe46145bf63b68f85fb9b94d18e1f44795849c43baf438502d658bd218efdacc8d8c38d0713b78712373559d8a809962a8e900018791f73d118edca68c4030a198a5c4af6985f98c6436806c000c76e53b9f74c18df941040, 0x4b88ec749367a5cbe0a745785d6a143e181acc57a30fee2fdacc8d807b87373b41dd389f76389dddbc351ea5d48dbf2f03d00120c30f1357bb368b723e90f39fd96977a4d91d89f785d7874f1e1d2003066d90c28078cf49, 0x386c2157bc3a4006a4d47a09d1e5dc8ed29a4e131b00001080dc19dcf9c8330c00f580e06cbba91d1e820c000241f486fddcf4463bc18d1dca617d18e1c30f13e4745b66abd0a3c67997815e42c1e73fbe6c2d4f8201, 0x1ce4a1f11ec283cb2eade33c578a3d434624abebba3be6f23495b000d432f3512100016f0fbc46d60e78fb000e9f8af147a868f88f6141fce4b28e842eed98d742802eb7bc2c94e2de1bbe93d58c887d800cb9979b78ef, 0x7781a9dd6b92664495d8469dc0b823000e2bc51ea00dee7a20e263bc18a081bba7347c47b0a0fe725947421776cc6938bade85004a1eade3239dfe89f8d23249b06a1f41c606bbc578a0cc7fa6bbb35d8e8fdbc71141515d, 0x2b6118de06a77427dd63b5226780b56bd524aedde4e72665467750f4681180000dee78ef12b91d18e9b44037c19e8f4c682ac7c538af11e8500507f61e72595d3bd43463a10bbadef0b25db271634660070e72ba780b51df, 0x7a3a72f36fd4a4a78af147a874c7780ee979e331bded2b84c8462508cddf23ea07221180000dee7ce41ee82c1958f1d80ed1131b88f6174fc578a3d434683cb28e842eeb7a1401d5a39dfebe8c4addf5039174da30e2119, 0x73ce8007613d22d7dc8ef0d35a95b7046000037b9e8806f8ef0673901c084301a7cf7d2c1efa35043a4778fb08c0746c6ecddc08400643ee7a231de0c1b1979b7ea5de0d2b13e13712d27460d8000037b9e0cc77ce73d9a7, 0xf33a930c644f2466058ba3d03a0bba0b100011806e3bc19dcdbf003504101b4060000037b9e8806f8ef0673934f9ec1efa36fc00d413681dfa910aea3d0585f0e3a303ba9f41eec69411b77046000d25bf282c4f8b5bc35b, 0xe28f50d1f6141e5947421776cc6ba140175bde164ead1ceff4ef9d513eec46493681aef15e23935877612bf68d11b186adabfb7d82c8fb000e9f8af147a868f88f6141fce4b28e842eed806e0c635d0a00badef0b2538f73, 0x135d8507965e8468f4c718d25a4dc78fb77416496059000da1d3f15e28f50d1f11ec283f9c9651d085ddb31a4e2eb7a16ad1ceff4353ba13eed4f016a508aedde5dcbc841899c4b8a21642c800e23c679c943134da1d3f15, 0x7d01a9dd09f76a41cf016a50938dde296bae16400715e28f50e211900869dc010f00d0c0388040000842300dee7a231de0c0c18270b277050da1410b1cbcdadb96a512d2982cf4e05000006e0cc76da323347e23c679c943, 0xc77895c8e8c233831a3f3941e9c788f6174fc578a3d43465947421775bd0a008e77fa164ef89f1924d87d40d880af0154dd0b200006f73d100ddd3f15e28f50d1f11ec283f9c9651d085ddb60c635d0a00badef0b2538bfd, 0x621475fb4e31f6c160ed310b2003811cb1f600006f73d118edc8e8c2320df8a715e23d0a00a0fec3ce4b2ba77a868c7421775bde3062c94e239dfebe81924da06abc5630967630d52ca66e08b1001c1c90060000037b9e88, 0x2ea546d7d0a5a494e8ed0f1f61800000dee7a231de25723a308cf15e28f50e235ad318630628268f919b8037e23d0a00a0fec3ce4b2ba73463a10bbadef0b2756bfd72e1646006016227dd63b5ef8780b577733faf542107, 0x5788e469c257ecc356d5afa4c9e4ff2ee83ab500200001b832b1e3b68fdcf4403774fc578a3d4347c47b0a0fe725947421776cc6ba140175bde164a7198dab5febe813eeb1daf7c3c05a8eff7733faf542107621171fb4e3, 0xc18c6ba140175bde164a71c7650f8c8e77fafa01084637043c146e600b97f3172a6e86614151f6fda55a3e164ef86312e4642adc1b9657f2597b5135a723a63461c4233acab18048602482c8601921a87d40d7efddcd6c3e, 0x635d0a00badef0b2538e3bcb997b51369644a0b5637e7239ef4602870147c03354050003baf73cbda234678778fc578a7a97a80a0006a4d4fa05d1f74d040840000dee7a201bba7e2bc51ea1a3e23d8507f392ca3a10bbb6, 0xd51a561c0b2001d3f15e28f50d1f11ec283f9c9651d085ddb00dc18c6ba140175bde164a71c77dcc10e5ccbc0a1b4b63505a81bf322cf6371ba02800001006f73d100ddd3f15e28f50d1f11ec283f9c9651d085ddb60c, 0xd47a932b896e24e01ab68c692e5309e466d01180000401bdcf4403774fc578a3d4347c47b0a0fe725947421776d8318d742802eb7bc2c94e38ef528286d6e54d3e7b08c195bf0031d216713e136f0d275068c644e246e028, 0x347c47b0a0fe725947421776d8318d742802eb7bc2c94e38ef2f649d48e00e2119d4e9a75935268e18032b8900b1c430efacf61fc23000d3fa4d91065001c61cee980c00001400401bdcf44037c77831a736f7459ef20b6b]
private def sub_c_0_6 : List Nat := [0xc77dcc4b68c729831a484605001344037e2bc51ea3e8006410d4b56cf7906e00a96d3c4b7d6468e2d300180008c01006f73d100df8af147a8e0030803f539ec4b000dcc0189a3540c20002302801bdcf4403774fc578a3d4, 0xa06e9f8af147a868fb0a0fe725947421776cc6a00badef0b25389a700add09a01bcc4185aa1cc246d6b1a0a46c5c6348b7c645eeb52648684e4735004000037b9e3b0080a023096d18e5001ee6cc44d1b4b4cc8c00c0000d, 0x74ef50d18e842eeb7bc143e32ed8d3ee600b847311b821e06dba271592c6bcc5036d384002028505923526a3f24dadb9e184eee744506539848e188a405419024f60008001bfb7ec309dc14000dcdc47a100301b847cc610, 0x41fc47b0f392cbd0a00ba73463a10bbadef050f8cbb64e2b258d798a079e0dc10f9566621688ac12da42309600011b05b7f50592352373f24118000284eea0b0c6486e7a93c904600000c06a0fe23c53b0f392cbc57a1401, 0x74e68c7421775bde0a1f1976c25b1b6121ac20054e79520cb1738380af89dab35ad29a5fae896001c578a3d41e866a1485700015c0d038b600e000636dcdbeb306fccf2d8dafe331b8dd454800e2bc51ea0043524100180d, 0xc64cf15b309a27a6338cd16b25bb396956ff82c6980016389dafb631b9aadba8b100083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed9ab35ad29a5fae8b1001c578a3d40086a48200301a83f88f61e72597a1401, 0x2dd9cb4ab7fc62908b60fb77841c006950258631b354c28d5b17128740abb9a8fb00025b8af147a8010d490400683f88f61e72597a140174e68c7421775bde0a1f1976c202e00b1cf19e4dc10f1ad0b40d88a6ad8bb890dc, 0xe2bc51ea1b81a6037b0a0f2ca3731963036c5b9d360af1d8c57088ad258e3c035b688e2b23e3ac90dcc89800cf23580de7841fc478a761e725978af42802e9dea1a31d085dd6f781ceedb177121b98c99e2b661344f4c3a0, 0x1ceff705120f1c22b1c4d1f00d1289b8a1e0780b609f7630946486a81be5ccf239c7528dfb2801a0b2f495fd6c83c000739287c47b0a0f2cbc643b3456a98e3c708a24000388f1912dce4a180300841c3b354cf235b3c10f, 0x1e0dfdbf37af9b8e1c53450d0780b609f7630946486a81a6791cca37ec34165dfd1e00038a715e23d0a00a0fec3ce4b2ba77a868c7421775bde184ab676ccf04b00300841daa16ecf044dba7192861d8879b81a66a4826ad, 0x1d085dd6f787d0dfdbf60bc302ce68ba06b75eacddd80ee0f00f20091cf3525a0d43898760cf352248000714e2bc47a140141fd879c96574ef50d18e842eeb7bc30976ccf04b00300841daa67821e6e0699a9209ab473bfd, 0x37003507f612cbd0a00ba73463a10bbadef0ed99e2b66123c09078e31222bc038ac90dcfc9304670ac2dd0f00019e089b74e23c644b73928600c021070ed9e46b01be2bc51ea1a920843fb0a0f2ca68cdc4ab98dd0a00ba7, 0xef0ed9c8e6ac74d6f0c120608ce15853c2400032e14f69ba189000001a83f88f14ec3ce4b2f15e85005d3bd43463a10bbadef050c2e03c03dbef243910319a80c00012c00c021076a85bb88f19e7250c3b67821fc578a3d4, 0x42eeb7a1401287ab78c8e77fa5b8786acf74df1d301885b66c4563868a480341e02d87744fbb184a3243530d81a6791cd1e7ecb2f05e186b6060000036f8d50b767801a83f88f14ec3ce4b2f15e85005d3bd43463a10bbad, 0x6a843cdc00376cb2c7869866aaa47612024e3b00016bea248000714e2bc47a140134639fb09e013e3250796c84ae80e9302a383c000678226dd04b00300841daa715e28f50d490421fc47b0a0fe72594d19b895634dd38e8, 0x6a9c578a3d40086a48220fe23d879c965e85005d39a31d085dd6f7828782f0c3a073b893c9364b361701e01edf656c003a7e2bc51ea1a3e23d8507f392ca3a3569e0762ff50bbade850047389f1930351cbf60d4678b6425, 0x35241087f6141e594d19b895634c06f42802e9c7421775bde3568e7e78edb2465268a1a0f016c13eec61286a26a67bd3ca31a03b30c0b331256dd039d3a4c08786acc49e48fbf8d96a2b06f0d59f91dd2b067b3419c00096, 0x5e0c02e35ef4f056c00711ec2e9f8af147a868d07f392ca3a10bbade85004739e02d863c4fdee192a52068de001ce4a1ba75a01700f03cb6834000018c4d9e089b74e23c644b73928600c021070ecd533c8d6037c578a3d4, 0x2b7aab130dc723ab1afef9c299247a34a2185d4bfea36d9a99a762cc24d6086000d1035b3cefacc1b9ba13546a384b414eb5b2da1b626d4680bb0005a9328a8531e49832f0ae975001c190595d000e52f6c0d710cbf03ad1, 0xe73848bd64645ed58820a931d89c7a17a00138e1f81e31c001b495bc79859bf17a000d60b7624c66d84ad800e7283c6b679521c538af11e85005d39a3ec2595ea0e842f08ddb32c67da31ca68866cca3733ad81afa31cce7, 0x1ce4d84f8ca7107458052e3400039ca0f52068f88f612caef073f14e2bd0a008ca74ef507421776ccb19b3fdd72af2119367d003cbfa07ebba60e6123a5d37168af04f1718ca000c3182dc435b2fe64c006facc1b9b88ead, 0x1ad9e54832c66c1a19f68c23ee51520ed7f08e9fb09f3bef54860382f46f77377c3263dd39994341aab130dcb7be525c64945ed29a7682d4cdb0bd0007fbce78a715e23d0a009a3ec283cb2bbcd72af1d3bd41d085dd6c0d, 0xd72af1fc23a7ec27cefbd50d0cfb4611f548431ca336651b99f417ac8c651179042f40037d660dcdd0b56ce331c8a40f1119106500000fe2268c73f6141fce4b2bbc26cff78a715e850075cabc76ce9dea0e842e32a11b28, 0x1ad9e5483a7347c47b0965e2bc51ea0e842eed996336e8500611b2875b037be614c928bc7a34ad05918bab6c259a98ba80076dce78a1a3e23d850796577839f8af4280232a118d6cf2a41d3bd41d085d9603801e4d876bfd, 0x13e77deabf657908ca1f1976cfa007ee61acca33ca90658cd99f68c23ee515210c37a0e0bd175352410ca36910138d14a8491148c889e13f30d486000c24d51a9994c418e1bf194000d130c388707a5f173563280039ca0f, 0x1f63ec003fde73c538af11e85004d1f6141e595de6b9578e9dea0e842eeb6068e726c27c6542376cd0938ac963467da3cfdf2d9a4ba8000d1c47b0a0fe725978a715e85004d1bbcd72ff473ba77a83a10b8ed194fe11d136, 0x2183ecc49bdc178630e8ed326d6f36e05a585fc87b2c3844a1c0cb52f4000c4bfde73c538af11e850075cabc34639c9b6add1847cc9e46c9e8bcc71042ea0039cf14e2bc47a1401347d8507965779ae47380fd2a048bab24, 0x7f08e9fb2bc75b036119362eabd4bd64645e410c70af001c478cf392861db56bfde2991a1fb71101971a73054dc638c70002d7758c7000e2868f88f6141fce4b2bbc1cfc57a140119508c342f576ce9dea0e842ecc89b09f, 0xe23d0a009a3ec283cb2bbcd72af1d3bd41d085dd6c0d1ce4d84f8ca3126f4579c95f0e52960af000430340fb002fa38ae1dc6c68f88f6141fce4b2bbce4ce9f8a3d41d085cc49b615fc64a1876025d0a00eb97fa39c768ca, 0x75aedb4666dc74cc9bf758a8d815960d756f9e31e8d0c2992517b6b29ec9ef8ea35605e8003fde73c538af11e85004d1f6141e595de6b9578e9dea0e842eeb6068e726c27c651c95f0e52961750001a0860fb7fbce78a715, 0x347c47b0a0fe725978af147a83a3a1401779ae5fe8e742e3b4653f8474fd95e3ad81afa31e22f6fd91b1c2d96d043a9195321c003889a31ce4d84ff6137aff79cf14e2bd0a00eb94e7df15e0ca846e9d079657a83a10b8ed, 0x208d7f138761018e322b7e69cd3534e7cd42db1c8ea21000003471134639fb0a0fe72595de13613e6f4ba90c1f66d857f26c6c50f56f19e2803cbd34421cd588235fc4e1d8406386fd9f18b29021c001b488087e200003a7, 0x41fce4b2bbc2181a07df26c6ce9f8af147a83a3a1401d72ff473a171da329fc23a7ecaf1d6c0d26cf084fc237d003cde9b62ea4397ae88d187f9a2080c788bdbf646c70b65b45232a64f28d880000d139c943e23ab78cb56, 0xd305c59aaa9bc448093867000259aa715e28f50021a92099e087f11ec283f9c9653466e2558d3007d0a00ba71d085dd6f78286ff5db618312e21bf66ac70bd54f33268a3402f8de7782035caeb5790344000015e68f88f61, 0x20ed503b018c4c19dbfe17f1ce8045698f01085b9b96f2406000018c4c44c4b00300841daa6791ac06f3c10fe2bc51ea1b835241388f6174e68d07f392ca3a10bbade8500473bfd76c19c400ec779ae49b7265789ce96ca3, 0x54ce9b0c0806fd8e1a2b44d18b172436c6e3a7457800008371af8966a800c06f15e28f5033b6cc90b15c8e88d19ea5a0e1c10000351fbad3e1643380012dc578a3d40086a482003e7250f88f6141e5978c9a3cf06e087cab, 0xd44d386f00003034c4b00400603755626c5c371afeac74c201bf63868a343242c5723a30400006d8dc74e8d00000606989600800c06a0fe23c53b0f392cbc57a140174ef50d18e842eeb7bc3b6d31d7755626c5c371afe92, 0xd7309464b0281a9c8cd91116d5fedf2311f600001b7f74003788f6174fc578a3d434683f9c9651d085dd6f4280239dfeb542dd891bd8de6d8e7751f92d4ed2b0ed2d1924d83540d7eeef0cf2bc4723c212bf65963ec0065c, 0x81a76fd3d324e48123b9e13ed5fedf23120e00107f11e29d879c965e2bd0a00ba77a868c7421775bde1db003030203aee9415ee8173a901a6258020e77fafa1bfb7ec703ef13b5f6f6373123756a78cb55b8d218780b609f, 0x702bc4075d741a507de176a6d5313b5f1b8dd7196ab6f18e1c69077784335c93622d0ec0c0006a989f88f19e7250c4eba574083f8a7612cbc57a140174ef50d18e842eeb7bc0e7e78ff5f41e02d87484fc251921a89ab02, 0x7ecc283280000800c06f11ec3d09078186ada500d80f06e3580e96cd100333c98058ad7f55626d2f9235639f6d99eb37fba0300006989600800d07f11e29d879c965e2bd0a00ba77a868c7421775bde073bb6030a41962e7, 0xcf043cdc20f4e2ed9d39a3ec259474217635d0a00badef0b265599885a22b3c8d6036d5bcc00dd5a39dfee48d49a8fc936b6e6e8c30065c16d7c6e631645aadd2b62c70e34341e02d87584fbb184a3243530781a76d1cd35, 0x75bde0a1f1976c010821a90309c564b1af3140f3c67937043c6b4ab3310b445065685a23c0668f52dff46618706e20343227223735635f0080000db56d27a45afb8cc621a000739287c478cf15e28f50021a920800c0c503, 0x1d085dd6f78592783bb99f6213f43280000740f3c3a7e2bc51ea1a3e23d8507f392ca3a10bbb6635d0a00badef0b253880d644371ba7bad59a91be648684e473501800000d07f11e29d879c965e2bd0a00ba77a868c74217, 0xef050f8cbb6d49e49b9b9dc1619749a776b67309188ace50c415064093d8040000e23d0bcc73941e9c7b0ba7e2bc51ea1a32ca3a10bbad80239c3289f1924d87d40d33619400711e85e638a71580283fb0f392cae9dea1a3, 0xc2c2bc00688e23d8507f392cbc578a3d43467108ccb312c00388f42007e631a625a0601006b54f6642323080c90d0b34b7f0ca1940001800740f3c8d60379e087f15e28f50dc711e85e6107f61e7259600ba73463a10bbad, 0xc30e0f48e547102bc0001800740f3c8d60379e388f42f3001006e25c6819457e48ca9a93c937373b82cc4e93050e01a2e8b0ca00388f42007e631a62503140f3c10fe2bc51ea1b8008d084b649d18dad80b88d4ba4dccb4e, 0xcf1c47a1798e7283d38f6174fc578a3d43465947421775b00473bfd7d03249b0fa81afdd5e23984b369fb307516a29850d31f4000b5dd91a60000c003a079e087f15e28f50dc711e85e600200d12d92746301f019a1bfb8c, 0xe0a1342680003000e81e791ac06f3c10fe23d0bcc00401bd8507f392ca68c73bfde2a2bda1648ca9a9351f926d6dcdd1e18c16e7749b80d16e11c9e91c8ce91ade241f427ddaf7c3c05a95a2b87784b4984ee1f4001b9d03, 0xe8500507f61e72595d3bd43463a10bbadef0b2538ead1ceff47d96c570ef0f793609bdf22813009a001d220fe23c53b0f392cbc57a140174ef50d18e842eeb7bc6ad1cfae5dac25778324353073c0758ed5358d61347d800, 0x3463a10bbadef0194578fa68437238eabc9195352350f24dcf0c60b73ad8b49e5239848dc98a4c8c201adb4509a1243204d00083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef050ddb02a0c9d8032000749c538af11, 0x9ae2745b8d68b8cc26800c65aada0b8dd161340000400603788f42f3140f3c6791ac06026b74c63aac57b42c919535238df25949b9b62c160600001800740f3c8d60379e388f42f3001006a0fe29d879c965e2b005d3bd4, 0x42eeb7bc3b6c4c1904064915edd33c75d58ba5346388d30e5751b6cd4cdbdccb4ec2c200006321acd2b3cea3d36db05780001a0100c064c2800c32e321acd073ce8858a200000036e8e273c68858a19400614ca813432000, 0x21800381a4420e00107f11e29d879c965e2bd0a00ba77a868c7421775bde38cbfd76c07c2d03ca9e3ec00711ec283f9c965e2bc51ea1a3d4674c94cba1f40000680403185001a0fe23c53b0f392cbc57a140174ef50d18e8, 0xe29d84b2f15e85005d3bd43463a10bbadef000d962905ce0e00680403185192143e33cf1b789a69d8271b0f43343ec861a227529e378ac180784fb4f11e8000068040318538af147a86687a32498dc47a1057b5429883c99, 0xe7283f88f14ec25978af42802e9dea1a31d085dd6f78658a4173838030c926373c7d054c9d46f21843bb247e9100b8534c222600381a1021c00006e54e23d8507f392cbd0b8af22f4e8389ad1b76aa908600076dce507f11, 0x98dcf1febe88de43141a2981b2218815f80043000711e780340c3b6e7283f8a7612cbc57a140174ef50d18e842eeb7bc003658a41738388de0132a2c5d18c926310c21dd923f48805c29a6110c00003402654006b17463b6, 0x3463a10bbadef0cb1482e70719240c6146493187a6a6cb874c94b4a1f78d9aa0597bc8bf0ee46226430fc9e491041e4ccf5098130003b6e7283f88f14ec25978af42802e9dea1a31d085dd6f78006cb1482e70700340c324, 0xc28c9001e54098371bab8acf19e74468c1ace531b6696a92c02600001a0132a64910000f8af147a8dd0eb92ecf0b15bae88ab63e9b604c09800006804ca800f3c2c5d18e534403776dce507f11e29d84b2f15e85005d3bd4, 0x3f24e8f258791082ba9d0224000107f11e29d879c965e2bd0a00ba77a868c7421775bde38cbfd03e0f0861130005aee710c00083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed9823385616e87a00010003402018, 0x64801263711e85cf1f41208de57e4422949c5ae7c8f81f0000b597a2d60038454c2f400263711ec2e9f8af147a868d07f392ca3a10bbade85004aff647f1e9d88135eee27caf8006d7c578a3d43700340c32400931b88f42, 0xe28f50d1f11ec283f9c9651d085d9e2b6e85005d6f786123d3c93a3d46dae89f190080630a143006dd73c8d6c6c1d80db241cfcf1f45ba3063859d1132403e2379dc2be27e4457a1928a4535309c4bba100e1000dac06818, 0xe29d879c965e2bd0a00ba7346f507421775bde17ae36036d147c68b7003e00020fe23c53b0f392cbc57a140174e68dea0e842eeb7bc2f5c6c06df4345d162f8ff4c352c9a9fa8dcc64ad984dc11f000006b8ac90ed9d3f15, 0x42ecf15b742802eb7bc3091e9e49d1ea30080630a6791ad8d9a2e526a9a2d924b0c14da33196e287c643b78e115347183a6c62e408c9c403639df40e15105855a6b976aef06486a3c14c0cf2ee5803e28c9fb1c200107f11, 0x68ad5345cb0c607108cba67218c47a6a3f24e8c70adf60ebd860c252d8af139ab47784dbddceb458a58a8c209ec304007078143046080001add06e08021fc578a3d437013001b7512ce2b243b674e68f88f6141fce4b28e8, 0x7481940000301a200260c1cf0dd46e3890cba2f24393ccade86804c0001304000d0080630a32400683f88f14ec3ce4b2f15e85005d3bd43463a10bbadef039dfebb67d06e087b741b8dd59e2b66139e44b0d671406f1b648, 0x67da201be5ed5839daa34ed4d971a53950b2f7b48372ebb899c8e8cc74465b4646100780b609fd723248ac0d9d0a8840000e23d8507f392ca68c73f15e28f51de17526c6f84f880001ab33c36cd47ebf4fe3669c1674e0d0, 0x1d085dd6f78cf0b9ddb32c5201300680403185356065c919799f6881018d9a0b4ad19a99c8b6fc4d85baeb99d20200003a7e2bc51ea1a3e23d8507f392ca3a10bbb60079e196742802eb7bc2e75200340c004c2813032e48, 0x73ae134c0c10000631b20fe23c53b0f392cbc57a140174ef50d18e842eeb7bc3b60079e0406aaebab9d9629001a0130a6a36d99232f6a667cdbf44616682e674669871030400714e2bc47a140100683fb0f392cae9dea1a3, 0x75bde33c2e776ccb14800d0080630a34ac92d15a0e8bd10cf87080041fc478a761e725978af42802e9dea1a31d085dd6f7876c00f3c018101aabaeb7509803402614c6c305a56a2c92db3abb41ccda22b52c56fda2f53e16, 0x76c00f3c080d55d774a37509839dfe8e17bd8730eb7e1f0e574c52d1924d83540d7eeef0cf2bc4723c212bf659620000694cf1a8b24b6c68ba9f3239d701a607c000183c538af11e8500401a0fec3ce4b2ba77a868c74217, 0xb7438400711e3203402018c29ce4a18766a820087f15e28f50dc76141e595bf08af1c3040000d0080630a003cf0304406a36d997b5334e1000000680403185060b5441fc478a761e725978af42802e9dea1a31d085dd6f78, 0x91029925261a183b40008001a0100c61429e83f9cb6bd46ac1db3a7e2bc51ea1a3e23d84b28e842ece3a140175bde1820036d9e2b1c53c68b9508980041fc478a761e725978af42802e9dea1a31d085dd6f7876ccf15b309, 0xcc60340c6146a8200a7b6bd46db33c8d636cde88981be23c679c9430edc578a3d4370c93b0ba734683cb28e842eeb7a1401d5a39f9e3fd76cfa1de6b926c32876f265789cdd640df7daf575bf65b348f7d9a227416a3795f, 0x41fce5b5ea3560ed9d3f15e28f50d1f11ec259474217671d0a00badef0c11b67192861d887b2498c39dfee63c178ebe6b85a79918769e02d827f5c8c981aa5141ce117229b7d85a911d4c83c97b0811422800006dff05804, 0x2747fa608450004678af147a871001b7f10043cdc00d030c9388f6174e68d07f392ca3a10bbade8500473be83c05b04feb91921aa069ac5292aa740b914c5460ecf41da001b90036fe03402018c28d50bfb9e2278984014f, 0x10053db5ea36d99e46b20fe72ac1db3a7e2bc51ea1a3e23d84b28e842ece3a140175bde18234e21e6e1920e77fafa1bf9b66e4115ade4670b9aa9e65468b9f4e21191daef35c936195c995e284ef90342f1065d69aa5552c, 0x43e454003a7e7250c06804031851aa711e321db8af147a8200dc76141e59487f8e0bf318d18e842eeb7a1401d5a39dfebb67d1ae49b7265789cc4fbac9b277f5ea2ca1496ba9c8eb4e1882f00022603402018c28d50bf803, 0xe9f9c94301a0100c6146a9c478c876e2bc51ea080371d850796521fe382f81b3463a10bbade85007568e7e78ff5db05e778780b609f763eae128c90d44d4a5c0d33de9d1cbf6597464fdccf22a8323a5670c417800706, 0xd5034cf239a3cfd96586200003402018c28d50bf80310053db5ea36d93471304c41fc478a761e725978af42802e9dea1a31d085dd6f78608ed99c2b01c3ab1be6791acd39cf045f00a00c4d3cc75951a267d3884642f045, 0x1d085dd6f7810003402018c2853db5ea3608ed99c2b01c3ab1d30036d99e46b3541ceff47a0e430c189de6b926dc995e2739bc3d000354e23d85d3f15e28f50d1a0fe725947421775bd0a00ead1ceff4f016c13eec6128c9, 0x57772a972964003026284500013107f11e29d879c965e2bd0a00ba77a868c7421775bde04000d0080630a14f6d7a8d823b6670ac070eac74c371f40f42c4aec316b97783d00004c41fc478a761e725978af42802e9dea1a3, 0xc0c62609883f88f14ec3ce4b2f15e85005d3bd43463a10bbadef020006804c2853db5ea3608ed99c2b01c3ab1be0dc6d99e46b01b69c6e1923e808b863e6d3cca8d173e9c41e8bc4a276e186b8d86d2184a54cd116c, 0x3044000d0080630a003e2bc51ea36b29fa8db66791ac06c22b961d8730918a408a0000188001a0100c61429edaf51b6ccf23580db54e23d8507f392ca68c73b96d30e80b761715edfdbf671226d6705d2d1d84d9de0ec, 0xce2e75ace5d148000526791ac01006845cbc0630a35410013001f11e84e9dcb030f24e81b9e92c303b093e32c60e98760004227c876000cf23580d88021fc578a3d437001022e4912c0340c61468a73091b80149a2dc08a4, 0x266af139cde1e8001b66aaf743b00000d0080630a045c92d172f08000683f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed85236cebbe4b4a39dd30e034468b58a290000c101a0100c61408b925a2e38cbc29076698, 0x10001006845cbc290766791ac06f24e1468a43f8af147a86e04b626f74e2b45b80e23d0a00a0fec3ce4b2ba73463a10bbadef0c255b7926e6d534961874c3d1de1dd0c444c003a6e29c5788f4280268c73bfde73ae49b726, 0xe28f50dc096c4dee9c568b2327102f1b66f5c47a140141fd879c96574e68c7421775bde184ab6f25a8d923e82d8188eb42534ac1e550d31722988acf52400035723322a00006804031851aa17fc14179ac05e00000c0c04c, 0x41fd879c96574e68c7421775bde184ab6f25a8c60b542ff3471c0e77fafa02f37a36c481de6b926dc995e2b44e737869f6a5ed63eec2310bc00006804031851aa00309820022e5e1483b33c8d61825fe68e4968b8e087f15, 0x42eeb7bc6a3f25ee9b9ba356cc25c568b70044c2f60b312d6cdb646166e16bd0edbb0ef17b6b91a6ad02f0000081172480d031851a288021fc578a3d437000c2665e1483b04b626f74e2b459193899e46b01b701c47a1401, 0x6a85fc60e38648ff70c60b312d6db8e4670a3b5de6b9576a106990c288258000030301304000401a1172f0a41d99e46b01b183851aa17f9a243f8af147a86e324896c4cd171c711e33ce4a187641fd84b2f42802e9cd18e8, 0x7785b0eec250c4c3422800e29c5788f42803ce507eb91e8aec608000060605262609883f88f14ec3ce4b2f15e85005d3bd43463a10bbadef001006845cbc179823b6670ac070eac6f83730a64968a200879b81d825a9e68b, 0xdfca41962e7d120e19f4f7c919504536c1d8d070b792ebba2dceb84d3000c0008009803402018c2800d07f11e29d879c965e2bd0a00ba77a868c7421775bde1db35408b978526261d99e46b05e608ce1580e1d58e984b0c1, 0xef0ed86b679ebba5001f576d9a8da56a7746e773b356c858f1b4341c8da21c9ac5d160600000d6498330a0b100800006a0fe23c53b0f392cbc57a140174ef50d18e842eeb7bc143e32ed8018040318502608008b8d86b679, 0x6f8db32433e723a2336b41070001db73941fc478a7612cbc57a140174ef50d18e842eeb7bc0d6cf2cb1482e7071beb300fb0060340c64867da21a0e3c2086a42b81800083f88f14ec3ce4b2f15e85005d3bd43463a10bbad, 0x802e9dea1a31d085dd6f7876db9b7d0d6cf340c3ff73c76b5b3d837f4789f3bb41e31a334c38808a0000180d41fc478a761e725978af42802e9dea1a31d085dd6f7876d83192636c2435b3ca90658b9c02018c4daab567af, 0xc0e63516a546a1fc003a0e23d8507f392cbd08d18e77fbc573de1d57e27ddaf7c3c05a9573bc251b40310006aa5142f000e23d0b8c003f3140f3e6746ff9c9d039f9a389711b770980000180d41fc478a761e725978af42, 0x55ddf0964ad333170b31578f48890908a000e8388f6141fce4b2f4234639dfef1557e27ddaf7c3c05a9573bc251b4040000e29c5788f4280283fb0f392cae9dea1a31d085dd6f78070b2538bb6635c6348322d318593be47, 0x75bde164b1a2e866217071ce958d1aea5114780b609f84a1a9811d595a3ce1f0bb15124ec5a4a11400006f73c76e234673928600f21904e2bc51ea688388464d4c2e0e2d5b88f42803d850796534639f9e3e8779ae49b0ca, 0x2ca3a10bbb6635005d6f785929c4821a96ada434c322711a30e21190bc1883f880115a8b52060d061fc00711e85c6006803c86d5b4c05eee78edc468ce7250c82715e28f53441c42326a507a7176d007b096574e68c74217, 0xe301140dba7e2bc51ea1a3ec283f9c9651d085ddb31a802eb7bc2c94e200c06f73c878ef4407fcc44d1b4b47c8c855a8ea2645ab348391701a303f80001bdcf4463b00790f88f42071c602281b74fc578a3d4347d8507f39, 0xe23d8507f392ca3a10bbb6635d0a00badef0b253880301bdcf21e3b6ad9889a35a6aad1f11e1042ad8b2beac170c88450000701140d80301a133b9e43c761ff4461a700d5b46662692da5ad620505859be87f001c47a1038, 0x41fc478a761e725978af42802e9dea1a31d085dd6f7876c0e138ac96341fc22e77d2740d9167cd58df01c0000701140d80301a22a81e7c12d921a166b701a2022800d48dcf51ea772a2580007f0701140dba7e2bc51ea1a3, 0x13eeb3be4e73bfaf4989518a33b84d115a1e1140038ce23c679c94313ae9494f15e28f50e9b7fe85007b0a0f2cbab4d18e73c05b0df89ff570946486a26a52d769dba571b0ff2f313534e9a84508a0038340a40411400003, 0x7121fc0000dc91a9351803a079f1b9ea7253c578a3d43a6df1bfe791ac0e388f6174e68d07f392ca3a10bbade85004a1eade3239dfebe8d57191d289d6eed4704b626c791f1e7b3719a2ce211908aef35c93622caf14aab8, 0x3c05b0df89f7630946486a5db034e452b472bddfb09a000dfc0180de23d85d3f15e28f50d1a0fe725947421775bd0a00ead1ceff653389cc58431e0bae54780b61bf13eec6128c90d4bb6069ad473489fb2da1140034466b, 0x26c4595e295759df35ed7d238fd820ce7460a5e4bdd3452b46dd841000dff8a715e23d0a00f6141fce4b29a31ceff44d3bcd724d88b295ef88184d000726dff88f6174fc578a3d434683f9c9651d085dd6f42803ab473bfd, 0x6d182420bbc3c05b0df89f84a324351355da723d3d2b8d27fd778248f96f8fca7816e10400739287c478c89272740f3c8d603600f3e37fce9c538af4280283fb096574ef50d18e842eeb7bc2c94e2036636ad1ceff5f46b9, 0x140c01e1a0701143f84108a00001d03cf803724373cf23580db7fce99e026711e85e61d3f15e28f50d1f6141fce4b28e842eed98d40175bde164a7107050f56f191cfcf1febe811593745fa46bee4c49640c726604d647, 0x7630946486a605034eda39a64fd985041000e95d0714e2bc47a140134639dfef3941fae49b128578ab95c77c9da4c42280007000f88f42f3140f3c8d608b8c43fb4208210400003a079f1bf8386f8115a17800feddf55845, 0xc18c931b6121ac2a40c679c798b1a0e8858b923abe76c84d64208000078681c00de23d85d3f15e28f50d1a0fe725947421775bd0a00ead1ceff420f73c779df44718d30e802f388d18e25a0e2fc62e9422bbc3c05b0e909f, 0xc4ae45b16a00300000180d07010402773c87a201bb56cc4d69b1e230080002080301a0100de36a079f04b648685a2335b8000800020838006037730d6cf340f090a90080631e62c682e134468b58a010000380060370d041, 0xc341873bb542086a78c5c0d31905d005e7102031268cc74d15a0974c8a18a3899869dd32cde906c8c8b50ea20c00600000dee7a201be3b00790f06004700d5b466e6cc44d1a4b946b4da5aa61042aa0b23620698df73ab88, 0xe2bc51ea1a9b80d500c711e85e6281c71cf19f33a66be98dff8c345071e0334a80c8ae5323b6e082003496936f80e00000400603507f11e29d879c965e2bd0a00ba77a868c7421775bde1db773c1990f1de884e2b258d018, 0xcec133136aa2fe371afeac7238e9add9b0b80f00f54f0bc001d016ec64d7f5136c73ba9c260000078680200d0c24138af147a86a6e064569d8e1aa0186fedbb056a75c2ca5be626d44201cb69808a000068040c241001e1a, 0x2cbc57a140174ef50d18e842eeb7bc3b608217b35e8c0c5d75c4698082003136aa7223735635f0c40002080d00818482003c35c578a3d4353701aa01841fc47b0f392cbd0a00ba73463a10bbadef050da2974c8ad3822e7c, 0x74ef50d18e842eeb7bc0612086a420efa1ac15f306790b80f00f54f082000068040c241001e1ae2bc51ea1a9b80d500c041c9194bba345cd7a31b6344d04dc4c4e0ac2eb85cdaa6082000068040c206001a0fe23c53b0f39, 0x1bc65febe80b99132736c03f9785bb4e172b47535d3252a5952ce203e0038a715e23d0a0081841fd879c96574ef50d18e842eeb7bc2e776c0f00f05ab2417000711e320139c9430078683b01801a83f8a7612cbc57a1401, 0x42eeb7bc2e7521a2001841c787130d34106e011aa4c67d02dd3c2292a774ec1a005dc88a909e53cd873d39bd26a27c2f000e29c5788f4280206107f61e72595d3bd43463a10bbadef0b9d486880061071e119c34011a2837, 0x6820dc0235403083f88f14ec3ce4b2f15e85005d3bd43463a10bbadef039df4503520b9c0f85e172b44fcdd34629e14b58b9be985ef61cc3b9db21114a5b604bfb5b03e0038a715e23d0a0081841fd879c96574ef50d18e8]
private def sub_c_0_7 : List Nat := [0x481785ba7845374ec1a003ca8880f800007c55f4714172b44fcdd34629e2c5a610bc0000c37fe23c64027392861d9aa714e2bd0a00f6141e59756bd47fa68cad295049ae5dabbc0d4780cf460048003440030838f08ce1a, 0xce9923a67186e7a9349b226f9a784000003003788f42dcd8473151ff30da30804100001001e1a6a806006f11e85a2020e3c68207f08e62a3fe61b461003e00001e1a0081071e345d100dc0c7157d1c500fe78cf99a1bfae4, 0x2d86fe12b105db46445000030dcdd3f15e28f50d1f11ec283f9c9651d085fa140152aa2b5cdf477863c4500000800f0d3547bc1040f81801a83f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed938ac963540da1471, 0x47263cdfc25bcabb589318a577d0e3915b5622800018e23d8507f392cbd0b8a9a313eed4f029577974049000e7283c0c37c6e7a795b3b674fc578a3d4347c47b09651d085d9e6a76fe011aa742802c88b8b18115741de1e0, 0xf73238a389a9f2124006ae4bc2680073941e061be373d3cad9db3a7e2bc51ea1a3e23d84b28e842ecf001e1a009a9da76a3c4ad51bfe1770a2000fcc6e85005d6f781ceff5f476dea6229600921924d83540d7efdddde2bc, 0x361040fa0fe23c53b0f392cbc57a140174ef50d18e842eeb7bc6a3d4fa78e9b8a56cc2445049df3e9345b4509200388f19009ce4a1803c341d907f14ec25978af42802e9dea1a31d085dd6f787d15eaec2001801257b3cd, 0x45374ec1a003ca8884500003182c406266f98c402003c34d51ef04103e83f88f14ec3ce4b2f15e85005d3bd43463a10bbadef0ed9b9e47092c119c2b0a78387566f9f49a2da2849000061b9880c4cdf318804007869aa3de, 0x1ceff5f408a2b4a575cbb5778324351353c10345efa7506b10fb83c5117281e000008d5020f11e33ce4a187601a83f8a7612cbc57a140174ef50d18e842eeb7bc73c3f20f23783c00001001e1a6a81078abe8e281785ba78, 0x939214f2f5715ab0eb92e6bfe9331e5e68ad387d645d4c0f176adf84b000b62bc52a065de40d7ed7416ca274db7291481e910064006ae032064000186fe00f0d00441fc478a761e725978af42802e9dea1a31d085dd6f78, 0x4b412400004007869aa0186ff85dd03de037c47b0f42e7283f8a89f76a780e89af3020f00060b10001001e1a6a8f780d84103fc478cf392861d80c00d98c83f8a7612cbc57a140174ef50d18e842eeb7bc3fd7d1899be631, 0x5dafda95af70320000c37c01a07dc0e4841fc478a761e725978af42802e9dea1a31d085dd6f785faaa402003c34d51ef37f03731873bfd7d18f032345d167101e0c926c1aa06f777786795e1bf84abb445519458b02c5cf6, 0xd30a4173ba0114a997081900182c40004007869aa0186ff85c2081f01a83f88f14ec3ce4b2f15e85005d3bd43463a10bbadef039dfe819702e8154afdc91895b9e47092b842283c7253906486a3c05b0dfc0d7ee71e12a39, 0x58ada5a265203200388f42031e6002354ec2e9f8af147a868d07f392ca3a10bbad80239dfeb7ff2e325da8924e61140001b00800f0d35408206107f11e29d879c965e2bd0a00ba77a868c7421775bde305b7f7bd85c0ce74, 0xd1794b7c865d554b4649360d5dddde19e35917449000008d5020f15e28f50821a9b3624800004007869aa04103e06006f15e28f500ce0a6ff9f32160bc74b14821a96897032901900007c01e1a0300100681908b9f32163a, 0x7c0c003cf8b140ce1a008249293456899b44900003201001e1a6a99d94001801a07f3e2c5c90dc5b61b6e29c5788f4280283fb0f392cae9dea1a31d085dd6f785cea428181b083c64a1876d5a39f2c85c1258f045345, 0x3003507f11e29d879c965e2bd0a00ba77a868c7421775bde1f467cced40d482e758aa03241b66e224b0e8b30bc228821a9b81949a2ce4cda780b639213f0972306a6b6678e397f1e0749812c0ba7485189b3b173fd2a85e, 0xe29d879c965e2bd0a00ba77a868c7421775bde073be8032179bfbde08b82940080d31895be464c4ce0554afd0939212935f68b3901e1e02d86fc6486a84a67976d19ba6b0116589b169680c80003206c02003c34d502081f, 0xcf3beb3005c008d5020f11e33ce4a1876e2bc51ea10435215c0f8000300100180dc34d500f84103235b3cd0358b923abb6cceda8da56a773ae8f136aa1b9a774fb7a6bea032101900001001e1a6a81040f81801b31907f11, 0x32105ab63c701a21a2e8b58b9f1bfe0a08ad0adb123e2bc51ea1cc41fc47b0f392cbd0a00ba73463a10bbadef039d40368c4b8e1be0245c98999f3812f235e5a824000060020031ad9e40fe3c68ad074468b58a07c000d6, 0xdcc3580e96ccf2030c0503b2da5d1b39f6f85ff103530080000c804006d502081f036d5b1e345700091a7395cfa07c0002400607c0d819008d5020b56c78e034401868ba2d62e7c01b97b2eb730480000235403000c0f81b, 0xdf1bc78c280569a62f0801006ecb354050829103730b40c0008d45a4068003a1af802000e23d08068030300640fe0d008d5b73611cc5e61b4e206fe259416480060000f8190300100180de23d87a120fd2806c07837, 0xe3084900197f31b5608a0001b824082143447730820001e18b08200001f4278fdd41e000d2806c07efa1adcdb30679eead5c0c01fc32090000037c6f1c0cc61402b4fa480401bb2c0a78320bb67c481f0011ab99019, 0x5722e8007108382e00003c5a62dc00003d9c2c40000393e2a400003079d220c40be57c41da0a400000c4909d0011abd009200000c4008a0007435788000000c350760011a99a06a00000c2e05e0007415405c00000d00857, 0x1a6000e82bd182000548b1006de31b6facc006388775170bca05c1ae6dd07a12584a01766451617491aa97487f9e10a90b026c2d4f87450380fde93b2e5fd78650c7075bb5f0bf6af8c659eae5b642f4001d0038070001d0, 0x6a98c1ef3741ce001d28bd6a8387babe3031dfb30663df4d7f180bd0002c4548036a8e979b741e84b4f8ff341cb02e0d461aa4306645161a62eba43fc1604d85a9f013e0fde972febdd6863eed7ecc6d9ede41c2000e8274, 0x6e835b186366a82f4000a916200dbc3a517a04873efacc006388775170bca05c1ae6dd07a12581c2175284c8a2c2eaa9246e90ff09b0b5f09d14a90b03e00fde975e039cbc650c7ddaf85fb319590cf6be5b25ca2f400636, 0xf08548798001522c401b78c12d8dd2e1b6e98c1aa812c62d8b3181fe21dd45c2f2817d07a14b14a13212bd52e902d7a4f8491521c460f0000e95aa0e1eea3a33c6796e835b180ed00000df1bc74031987400074a2f73c679, 0x6aa3b4000b115200c0ff10eea2e17940be6dd06588c19914592bd52e904d85a8b013e0fde9276ebc32bad0c77c30357357ca7ab23180ed0002f4768f017a000786fa1ad9833c8f31e0000798e8eea3cc000a9e852c528749, 0xe85d209b0b522c425313b21f4206248fb001ab4508fa000de1d28bdcf6dd076e1f6a9893180f0df5a633068a1e8001cf3a0cea3c00037474a3b5aa0e1c61dd77d01fcc03b4003746f0e9704b631db98331efa4eed8b18625, 0x78f1878ff82226003168126f0da94fb5e2198e1c690f6ffd2f6c675686e0f2368c6e4d41a16872180030563968643c0035e024d89ace752099e33c87a1ad8c4860000063edf1bc740319882000006dfdb5710eeb02f9b741, 0xc27bb48abf629b609f0ad13f26bac54fb3d5d908e55619a47000708992470000a9c7043fa167b024d0f2334c6e1e4b23b837199d718e9a711bea796604a098fc2099930464007051322640046a6424540046a65645000003, 0x318f09d80b03e027de972febdd6863eed81afd87811422a8219ee247cc464ce11c24aaaa76df226048318ca819a446c89110011a8bf1200018b4783b21f4f48638ca26c27f3d812cea4a04c11c1761097544d23800054803, 0x23800001f755e5d0bada4f23800001e8c226daf88775f3f02f9b741e84d0ba40b5c5cec8940981be464000b115200dbc10cc26d8f1c38d6bf8b5d2e7b227c43ba8b85e502e0d736e83d0860cc8aa54585d257e90ff09b0b5, 0xc65a980eef02325f7776ec25c00352ef024e4a743b42d11a337738cdd98c40e92c000dcf526a725200352b6b2399e0938001b8e79c1e8cc8ee61b9ea6de04673c17d6ebbbb7601dc64d0b4391c2460000191c7c6f1d00c66, 0x7cfcbc2deedae44d4a18008d4cdc9a8000258b709e382463709662e6b84b8989356e7a9b7836bcf05f5baeeec65bb00e92e00191dc6631d340777836b2fbbbb76135001a1db9ea772cdb3389310018b86e388d1991dc5373, 0x28ad09bae88d19bb9c4068dd807434000024dff1c679f019c71e8d6684d81abf9f0d051400131d0f8b8949310002a401ef01b8daf3c17d6ebbbb7601dc643a3887755e502e0d7429626305975be90ff3a49525aec0c581f0, 0x2220033c6790f435b1810c000e940910cc26d7c88b7f0d18c0e06fa1ad8bb306791e61a00037821984db1e38024445bf90f71ad7c6e62d74ad0c9192e699a67781432621a31735c711a308cb8a2fb8cb7701ddd81a000638, 0x2122062d40d87e4fd0401a7cd51a494793c846400702e0c04c97000006d4c740f3e21dd45c660817cdba0f42223beba413616bd27183b22323eb31b6a2122061f9230019837d01bcbed59afe2723200388f13e3fb4f92f48, 0xd15a27ccb42cd89e9c68680002c4548036a789091e2e380d71d0698e9ad5fa448303398060cc8a2dc43baaf2df5c660d736e8296088a6016154b182d34c5cc1fe13616aec08cc9c3e027c1fbd276598ce772febc4bbad0fa, 0x170bcba1258963322a9262e93228a28006f0e970fe7b0f4d54a190c2860006e378cf6e95aaf99c61be86b660dfcd8344b42cd89e9c69430018b709a77262001bc3a50d0d4f1210c2339ec7807ad30373186fa1ad9837f360, 0x4c5b2c72c0b835186a90c19914585d7487f82c09b0b52507c3a283f7a4ec9f3f2febdd68638fa131bb606bf61be8219ebe65553b6f9102240546d08d7863134ac13f407311091530011a98e1510002a4588036aa43074775, 0xc0b2f2316f1c0b000006de1d2868c2d825b19312865171b62edf435b306796afa613b953eeaf8de3c61402b4d31784008037659aa028414881b985a1a0000b115200dcf0d6cf3beb303a5e6dd07a12584a017569f1f, 0x5e5dd52be78cf6960a9800006091f1c6165c8042e06a100bf049678cf606074660df44c46e6326ea248000037c6804402fc8c2171970f4262c20988008d44c498800676cd2dc9310007415a8f40003d0340680001a00b068, 0x4be17eba0420256a4b08f0287891a9961001d082ea62d2a430b08000062c4355524bebf0ad05f088c80ad0000062c460c0d99056af915f05b270ad0003a0aacaf8000062c5cff68938b9416db92b4000e802d05a000018a9, 0xceb6a4e02ea2c4000a1b532860007d13604804912aea6d442440c492c400054803162de03409217145bbaf41e2102fa473616af48653a5048bc85d4c826c27c1fd52eb5d78638b0834ff0f872fddafd99e9532b4f84353b2, 0xc60e7fad9d9c2c006bb0f74e630e6f0010002c4548032c2de0340922a6093baf10817d205841a7f87c397eed0d42e179552e824d81fcc813fd7b9b0b57a431dfb0c1a2dd6a06bb24bfd09d2e7b1bb5d05d962287891cf8f0, 0xe83c4205f48e6c2d5e90ca74a091790ba9904d84f83faa5d6baf0c7161069fe1f0e5fbb5fb33d2a6569f08c181a821f306a7643e92ff422c25882e801d2a04912b7f22cda884881892004000b10060fe6409febc3071210c, 0x16af489b03f1833204fd16aa5d6a06a087cdbb7af0c77eccf41206a76497c5d74274a174b0e95c498c1cfaff3b385ad68f74e64c26f1620003e89b024024895bf916118da884881892584000a916200dbc0681242e28b775, 0xdf5980d5276c3e6728bca416c5ac000a90079ec3d024dda1ab9b748e822d5e97425a6d5b1210cc60e7c786fac2d9d6d4e603806a9282ea9e6224b315827b290b795026f4dcb30008d5ed8b30008d42244480016200f9b741, 0xa2ddd7a0f10817d239b0b57a4329d28245e42ea6413613e0fea975aebc31c5841a7f87c397eed7eccf4a995a7c230606bb0e84b4d2fb56002b44b167b1ba1e8b314344ada88496bc62d8b04e3871a43da1a2fc8c00400003, 0xcd0d8db1375c278c85e8bd000e35c668c286001bc3a5ee78333de41d12dd1b18681ad8c34a8bdc278c5b10ed000423d9a15d33979b58bd0019e77f068000de034092eea004708bdc3f9ec768010002a4588036f01a0490b8, 0x227e4b88775170bc8a9c0be6dd07a14c8aa4633a413616a4b44f83f765d787d09b2611444407e9245880037474b8c34ae3117a3b5b1b62c2782c73b422119234c9296d639c003741b83b5bc3a5d121a06b630d2b8c4a1e38, 0x16bd16c103f7a5d78639620000045eb741b83b5bc3a50378c34ae311cf8271c35471ae30b1614c64d59bab8ac5b8bb243a073ba1bc936b72da67393711ce000018b16f000473e3871add1d2e30d2b8c45eb42c9195352350, 0x74ad4daa614227c43ba8b85e454e05f36e83d0a64050aa4633a42626ac4d85ac92c5a27c1fbb20f6e809475e1f4260984502cc000588a9006d0874654e21dd45c2f22a702e0d736e83d0a64552319d6fa43fceb2b996b936, 0x1ad9e5bae2674a59b123a0df59805eb78227c43ba8b85e454e05f36e83d0a64050aa4633a42626ac4d85ac92d3027c1fbb20f7087a7f5e1f4e6fc913025a26e2887b0002c4018011dadd06e0e71ad9e5bae266f18277d660, 0x1f5d78638ca2a635b3cf424c524b1c6096d9e49b9b9db438974c03eda6d4d39d82c496f05d966075104b30008d5278b30003a0088110006f18e1c68011dadd06e0e71ad9e5ba87bc299245787b0002c4018011dadd06e0e7, 0xe5e08baf0c7ddafd88a1152cd9232e69b84297448b6bd31681c40d92f9a1a2c92b2d72dcb3000e046c4b58001622a401f75e2102fa40b0834ff0f872fe6dd045abd226c0fc5c0c199027e8b2f2aa5d6a06a087cdbb48a3b2, 0x2c4000008ed6e8370738d6cf2dd45eb7874b8e1c69620f659b0a64915e1ec000b115200c6e0d6cf2dd4b1626c71beb30113e21dd45c2f22a702e0d736e83d0a645160a1548c67487f8989ab3b01604d85a9f092427c1fbd2, 0xd47a2f786ecddc190000a916200c76b741b835b3cb7517ade3136140c82bdc0e49cbda51c6b6cf24e774c171eea2e179153e84976645524c42464d06400000df1c6165c170b11660d44518cdde2e2000e82702cc000e828f, 0xdd837377375de1a8f4dea42e8000018c1ca9925a168c692e5316e130f6da1ade2442b9719cba217b7cc738003a0acc5e800685a31ca282c8c8bc3d80000600476b7417a39c6b01dcf21edb18646843a3246545e5a91c6850, 0xf3e3c45ecee1e2000588031539e074775e2102fa40b0834ff0f872fdda2e179552e824d81fcc8e85d67a2f5ee6c2d5e90c77eccf68b75a174e9473b8d2e98e33201d7138c34ae31c26d88ba0000079e0742f20a0e3732389, 0x4c42e179552963320a9f49914385d2f41e2102fa413607f069fe759e8bd7b9b0b57a431c280baa2dd68581f0e5fbb7adbf667a568ba3633192483f63871ad7c6e3b05a63071869533987718c5325850dc6130368d31a142c, 0x16a7c24574507ef4b978e1ebdd6863eed81afd99e95a2e8d7db198c5ae3731c5826eae35760f103a4b378143d115a9a1666f3e93c9aba217b7cc78800dd9bb8a1800d47a6f5212c0002c4548036f000476864cf03a3baf42, 0x3d47f6409750002a5d2b636ad825a1e24704e834c260e61270ba800c29924579740000dc0615a0002c4548030c99e0008ed6f0e9474710eea2e17915381706b9b741e852c460cc8a2c2e828552eb7d21fe7494c5d6458136, 0x8d5b68bd0008d4fb8bc80016200dbc363c12d5832664cf000476f2be6239605c1a8c2b4d310c199145aa9748f02ff0a9bb0e6dd049b0b513e0fde93b2ebc4bbad0c781a630bac92cca5f470eef6898b7058987060fa4e582, 0x2fc00078864cf0004768dc6eb8c80e95a2eba8f4db6c2ea00001ef01e200476864cf0371bae3203baa9bc143d11991c69746ac5d4bc80d5e45e8bf3c7032b4d31754e9a050dce9822159b2436c73ba9cba8008d5afcbf000, 0x79a8db665ed4c604c18001622a401ba274ab4cc072b40239605c1a8c3b2860cc8a2c2eaa90bde91e05fe6c9e6dd04f813616bcbc4f83f7a5bb7af75a18fbe1fb5f3672604000032f2201ee31959059bdb980000e35c4e64, 0x186b06b560c80005b83c006de0008641e25d476e786be98b0a17eca9924c1e1b1c2d51a7775c38f8e30a2f65c804020f4df0034406cb028c20dc910acda31ca6826d9a98c59356076e8008003a0abcc5800306d28c1800, 0x6a986c76800c60d570ee316ee63800688d16d08ba8000780077b8641dae95afb63c60d55aa61dc63825bb8f100000c5b83ccf187931636002e9470b54eeb8c1ef3e38c3be70ee664020134434401bb2c0a68b372442b30ed, 0x6d9a6cc98000783b40e801dee191d28f1df2638788001b9beb30341287bc351ea5d324b3523a2742d8324686d34e44c7000079beb30678d10b59a14661e7923adf57f583c40003c003bdc323a51da3c71e38d2ebbe71818e, 0xe5e27de96ed8287188ab198af64c1d1aa99cf84cc80007800cbc8807b84558cad7590650b35af330000e82813280001e6781b9aab7d66003bbdc323412878f378356d334ab4d193cdd9ef45377d319b5c4193001a8c6e375, 0x1520f0018b71dbbeb300f1c19e133dba500264f44091cf037355381dee19005b4ac78d8dab698740e21af624cdba19aa17d6dd914cc72b402918c60e581706a30eca99145aa9748f02ff364c85761cdba0a5d3e04d85ac96, 0xd30d58cdf4bddf908cf179100f718c86a590bf02e166b6266400003078dab9599e817d23c0909e8267800715e63c4f95f25f03cdba0f4816aec850936122e508fc4a33c000e066569066c003a071189377b48cca668000b1, 0xf09dd52c25d9221700003c007a21c0efacc1bdc32678ad4e21bfe986ad908cf1952f2201ee3190d4b217e05c2cd6c42e00007800c0c7845e4678cf00007800dd28011da3c4c9e88cf037355381df59837b864c19e10cc99a, 0xb341700003c1e23b77d660003bdc3267874a37355193d1002c6434a0b813733e87c78db3abb56d4f9d9ce80b0000f054ba50023b478993d119e06e6aadf59837b8641226653105cddf995c36246a8d231e363331848c6018, 0x79bdcc01d948dcae30c1a7f8807656c9817d23c09f0e5fbb77c3190b83871e38dd165fb44678d319d9c0b7d2fb8b1a460a2b7917091816dc3ef2e9810002a41e0b7007cae30c1a7f8807656c9817d23c09f0e5fbb52f86a, 0xd3002c000b11522dc1e003301cae30c1a7f8807656c9817d23c09f0e5fcdba08b57a44d81f8e51833204fd16aa5d6a06a087cdd7870e3c71ba2cbf688df59833c3a530266b1639e24aaab68666c84654cf17e0002a45b803, 0xb835b3cefacc1a633b68aeae9892c0edcbc60c788000782a7c22509223b4000b70782a40180174bbdc320eddf59807880b6bfbe4c063ce56804eca4671b02e0d461d95a2fa47817f9b24f872fddbbe18c85c2fd9df4519a, 0xc48df5bb912524d22cf44dc72b34211abb7e604788000345422918100000c1e0a9301cae05f811ad9e77d6604c496076995307d5f2f17e0002dc0183c152028c01d948dcae30c1a7f8807656c9817d23c09f0e5fbb77c319, 0x1520f05b891014e35d2efa30198395a013b291872c0b835187650c199145aa9748f02ff364bb0e6dd0470a5d3e04d85af2f13e0fde93b2ddb053af75a1f5be18cc0d0b8821f30f12fd8333be1ff08941af3a02502624ae42, 0x1e20001e0b700602c00ba56bfbe7d207ad10e34bae8b1e38d870b54eebe05f1c61f2acb9008042fc3d1fcef8101b2c0a71c61060df8b3f63664e080c11a77903d0006a8c3d665fd326000e870d306002350102fc00058803, 0x4c46e62c9a00002a41e0b74a1e10d545733e0000183c16fb2cbc97a0280340080a0c802f7d0d63319833c868c79a25c6b41d16244e2999235830cd19e0000f05bf843544161719a0002dc1e1104c46e6b31990018db18354, 0xcc0961310df1da654d7800702e834c1ad000632671a9001c5500f13e57ccf91851e4bcc7c0f277f87c7a41f0e5f0a19a25f5f95b8d18000783846b679df5980d004dc799b9b185dc24684000a90782dc489c54ba67f06258, 0x765bb60a75eeb43e98cc0d410f98d0be159068cd4e3c09a245c0a5d35ba61c41281306bf0661f4a1e11af642c8edf489292da0e7626aaad36108415bf9280684d48d104000018a9079cae05f81e6dd23a08b576435b3cefa, 0xd130a8bab42694e3743e3ccddd5ccc0f3eb7eb0ad00016e2c4018a90781e86e00b002e94050641e3be86b19ecc19e43472b40291b556891cb02e0d461d9432060cc8a2d54ba47817f9b279b7411c27c09b0b5e5e27c1fbd2, 0xc62d51b1e096ef82c0db560039db3e749e5663072c0b1833228b552e91e079b7419624d85ac8513e0fde93b20fc1e01f75eeb431c7d57926103567f5bceee809445031c0001e0820f402c00ba5df43580ee60cf21a0ad18e, 0xc879dc0fd5ccc66bc0003c0065683d08274b8c1aae316a806c00b636ad825bbe7ccec048c7179101199ee1155af8ef3bf73328e234468c33cbd0d0db431c000e829d3420023533133c000548b10060f04107a74a56b18355, 0xea1d4000bb1a82a2b98750002dc1e003c78370bc80d100bc9ee6cb2f46797a1a1029d48961af1d19f33a6406feddc0bf806859209498b26ac0edc0170007400b817001acf586be02fb1cb4ebf0ea05c00003078f738faf2, 0xc13229b41ab3cb3ec531e42ee4b00003c15200f1e348211918cf4b1700d53a4af459e1d4962624b1229bbe42cecda3d90a63c8928bbc893f612ebd92c0000f001f49cf8dfdbb88cf01229a120ac904a49ab03aea4b00046a, 0x8e0943c21388a44b0000a91622dc1e003c78e000bf2b1ca3066440be91e07a093613e0fe8b552e6c2d5e975a81bd7863a018c3069fe6cad927c397c14ddaeca58bb04b8d21aa355e924234ce46258f87aded9cf8ddc8b08c, 0xeb44c206a087cc4b321e77024ddf04e166c5dcb4c0f024aaaa7680b00000c588a90782df1e38002fcac72cc8aa4ec205f48f03d049b09f834ff01f92ee6c2d5d94b1690d51aaf49258049bfb771198e704c8a6d46acf2e63, 0x360dc0601d0160000087a0161900d8370180740080016e2c41e0a90062083d00b002e94ad01bc60d55aa63131d8f1c697570005f95a011cb02e0d461d943066451617554ba47817f9b279b7413e04d85af2f13e0fde975e, 0x6101eb458bac924b351e806d82e80000326ac0c59577258001c9e652fbbbc09344c46e0dc2698c5cd5c5d0000782a448a5d9221e8006882ead096b0f3c91951c9e656f63400b8001ad9e77d6601b9aac6400c0018343235f, 0xdf01a9842fcaec2b800688018dd06b679df598064017c282eb3de19057a29bf0ae2ac05c0003c15200f7d660c29e134400c1ad9e531018e21dd45c2f281706b9b7414b09402ed163b3d21fe0b51607c1e972f195bb5f0ef8, 0xd4ee740b800cc9999a21560007436a0ba001a20063741ad9e77d66015c3cc5d0ae0000f0548036e9bdf4467bcceb5b0c82b6fc701a9e1353e4c788775170bca05c1ae6dd04d05163b297fa43fc16a2c0f83d2e5e32b76be1, 0x2fadfb77e1dc36d10570000782c454803d1002c008d6cf2031afb7402e2bb0a773e930a8bab421d119931759c9195388775170767ad8bad48e4e0d4b14b1322a9308161994bebfc6fdbbcf848ae5e55b76e18df0e0c96691, 0xa818bc05b7e6f78c34a99cc6204b169335d43c0a6be13b056b0cf49963154b48000783e89b128131140ad000cc7925b3b6a7278c71ce956f78c05d000d10007b98ae1b9aadba8ae00005f4400b6bedd30a175685951c9e65, 0x7ef49d972febdd6863eed81afd88a1152d243d70b6a6cda54ce631c5a4ccc76aa6b8568040000782a45b803e6dd2658d91bcd154669a23692a27e0ac31c000018b70782a7a0f3616af48653b226c27c00eab1b89940db56, 0xc38559bf1b000006f0ee131f6a7c989b0000b5b0f18e0000f0588a90062b80b81bd1002c008dcc5faac04009715500643756d7a2c5d1136ade0b880b85e5cdba0a6581706860cc8a2d5492b98ce90ff1d80b026c2d4f809f, 0xe21dd605f36e83d209b0b52664b5d90fa137144a2800d1000405808cf0dd3558dc715a2c0be2fd2be64866486cadec878ae00005c058ae010d7dba18e3605d479e632098773356a688df9bd945010001ba18ec6c6c34abde, 0x6372a001bc62e99be012c3185089b56f05c4317736e8302dd074816a4cdd915a31c0000183c16e00405808cf0dd3558dca81a21c501715d8c5d337cc6004b246a46a1e48a2be38c28040200dd96053a90ae00000c1e3a6, 0x5c2d99b4b6ad2ad0f1eda1c638b4d811226681b23b6ecb056b0ccb1d4964e793133637b4040003a0a84d8800740568ad0003a0a4cd8000d1000405808cf0dd3558dc715a2c0be2f15c63b4a90c6f643d70b65c282b80003c, 0x782c454803016007440170360233c3741b98bf55809715501b5e8b15d8edb00ba226d5bc1710170bcb9b74181706860cc8a2d5492b98ce90ff1d80b026c2d4f809f07ef49d972febdd6863eed81afd88a1154105a5f310f, 0xee25200003c16e00c1fd406ac5bc66c5588c760a43e1870b5cfc4ef3452a0560c09e22e800003036450570000782dc019153195012bd912df154ec3e15cc5340d8000060f05bf757c7e550080901bd480b8003a0f6404800, 0x75001bb56c5bd279b741e3fb3132cb11604d85a9331cb184c63fb13e0fde93b22b430664516aa47c3af0caeb431c7d48f761cbe06bf6dda3748a81ba842eac9b67501dcf1d99c723157461d84b8679f09485e806c0046a, 0x78293a4817d9899658f1f1cb45ba0f3616af4865540aa532247bb026c0fc4ff5e18efda308b07f67c397eed15d9e1ba9330362e80d8000782939b74116aec87d71f1ca4dba4b55da71185d00002e06c0d8000782c4548b7, 0x7edbb4576786eb9edbf01b74cd994160ac76d4db0631cc1be80d80016200c1e0a41523700ba65e932c6a06cce3e396a94c891e0dc0d9696ab8c00e943de1a974d34d0360001be3103a50f786a5d33a69d09690002c454803, 0xd4adbcdb00006f8c77d0d603a03330679287a25b0375de01a33dea3d4ba91b7e5e2d20001e0b10062a45274901002c00b5f1b95000bf36e83c7f662659622c09b0b51cb185fd89f07ef4a64516aa47c3af0ca18f23dd872f, 0xc39e65b5e5e36c00352e9a69a6ec00654684d27461b80002c4548a407800dd3017e3f184583fb3e1cbf768e5183323a093613e0fe8b6ccaa5cd85abd2eb50346526503602005801aaaf85861696e8e277c678c92dd49667b, 0x91fd040d808016d545d10c266dd4de3747139ecdc37e6c182b31b6a174001aa8373778c37801d2866f0000b10060f0520a902e997a48019635036671f1cb54a6448f0360201b80b6f6e98db355c14d94dc389377bc0a181d, 0x13fd7b9b0b57a431dfb3b04cbd2400cb1a8123e8b75a76502c04037016dd1c4ef8cf1925bae7b6fde8db7e2dd4aa005919c9451544216334a6d22e0e710239c000b10060f0548a436c05d32f490032c6a06cce3e396a94c8, 0xe926722a9d87c2bd0da6786eb9ef1d83d378857b99bc0019e1bae7ba843bd4136837800001a57228b9ab99b4001951a1391d1858c000a914800c588b707806c5d61336c05f8fc61160fecf872fddbb3072d52e824d81fcc8, 0xd98996588b51caeca6455291e6d85d6131ce5a499b672c6e031695a378433122806ea3c1bf0ba0002c4548a407800c5b817e3f184583fb3e1cbf7699ed989701bb801cb322a93b0e83cd85abd21954589b09f8172c532d40, 0x99145aa93fc26c2d4f874507ef49f3f2febdd6863eed81afdb7c208b3cf998a1b6218000018c11df9731c3a26722f5505f136c00134e9c218003ba68c4eae50738000782a45880314806fa480806e02c00d4002fcdba0f1f, 0xe6dd04585163b29db52bfc16a7c1e972f195bb5f0ef8258c20de0006841ef4636a69384cdb0000782c4548a40079246e374cf06e0b1e54c26d083de8c1ceda0866a41df9ec74466e21dd45c1d9eb302e0d736e832c4580c1, 0x37c394e11c20002a4520030782c66437e6d5d2605bdcf02766a9736e832c49b0b521323c4f83f7641f44475e1f5124891c200000f958f43165e4406f826ac2181dba37c000548a4006dd33c0f303f9ef88775170bc9b7c1a, 0x6d42e9bf36fc39a83d40ba000dab3c67bc364130eb55247829bd8ba000020058010362e86e3747139e32490c36c6f330663df4da8e167bc364130eb55247829bd81b000da8de660df4dd1bf36fc398e752b55f5004b42b43, 0xeea2e0ecf59eb754a05c1ae6dd06588b01833228b3087f84d85a9f0e8a0fde972febdd6863eed81afdb7c208258f9b52aa07442f59cdf162617316b88707a440d800c260ddbf7a31df8b50aa8021800355b7437998331efa, 0x16a4cdd915a246003181c06f64300001b01002c00e14c18d7c6e6ab6eb9e33c8d6c5e639a9cb05c38285d0000782c4548a40060201b80b00206f55b5f6e8e273c6491746e32a6136841ef460e76d04333de38c123a233710, 0x38e00054dadb5cbfcf7576ad7db8e20003a00c4188003a0a38db0001b9aadb0660cc7be9b3b6ac5f8c5a9e30c14decc70000782905d01b0100dc058016bed586e6abc5d501b0660df44334a812c5b8c5d337cc3de0b9b741]
private def sub_c_0_8 : List Nat := [0x764db31226206edd746f3038f98f1d133538e462303a0e170876a002b950ea890e38e000548b10062901e0b8183323baf4126c27c1fd165e554b9b0b57a5d6a068ca161c420d3fc3e1cbdd93676d442440dad87ebfc1d5c2, 0xdf01a99ca08be6f98db0314e6710e3e26740d703cf30b53a346bcd81fa45f96c3f8909f837d5b1240038391722e000588031520f052775161c420d3fc3e1cbf9b74116af489b03f1703066409fa2cbcaa975a81a821f30ca, 0x10004058ba31ce2724b74cf006c1be36c3d871ef2626fcded17919c48249cfb95e21dd45c2f22a7a8e05c1ae6dd04586d31833228b1d9aa497db63fc26c2d64e6a63e027c1fbd205a25da68bd7cfcbfaf75a18fbb606bf6, 0xeea2e39b7410bb4585abd2194f84db624c2edec490002338b9d0357d306d80039f22e464000b114800c98f75e824d81f8b899027faf73616af4863af24bf548ecb085f96388b800cf7865bf1c012e000548031620f052123, 0x7502d09b3c979db71f240c44614f57edf47cfe5f28eb1d400384703e04780c78ce7cf03ca73f4292815e7bdd146898f120977aeecb20f91d50729d2bd19c0001e00314802c008ba246639ba6780360201b892df59804b818, 0x75e3ac670f946f0701a23b2ceec067000e07c0b846b1d60ebf57c0980e28cc3bc877bc78a4bca26db0dd40360ab0347c800e11c10f00a575e339fc3e629cf9de50ea26cee5d40360d8f0a06a081d6003843c575e0d0503b1, 0x19cf49d96e38380d15ebb914215a0786e0d30a202187146f69f13c8476525d83ca26c3f1d43c2c6c5287bbab19c00384702d5dc0c52eb1d60ebcf00cee4a5911bc09146f01deec026cea1e603619c003846ae3c029758eb0, 0xc6cf307babd7960d400703e11c0b820a5d63ac0670c6146f21f91e002bc94b23bd293b0075136772ea1e603502a00381f02d6231851bf202a783581654703e5de98f30f0200a800e0fabb82705e05c0f840a5145ac7583af, 0x811ca5a0035001c1f57705e09c238370202a294516b1d60ebc1af25064ee5d53b31400d09b0fcdbc8e1d43acc6c890fa0f77e8f076bbd7026f49d90ca0a4f7c09800e0fc0b5770314a28b5816446ef6ddfc094702c123936, 0x77cf9ca606975100c36015001c1f816aee0628b58eb014a05409f252c88dddfc0926c3f051bccc6caf47bbcb02600383eae026054528a2d620d49b3f002600381703e11ac7583c477fb50b2187813072038a357af23693d3, 0xd60f3851bc9144ebc7ae36dca9200aeb4e4a5911bbbed5ef6d3414c750f442a815001c23816aedcbac1e73c975e0560e16446eef9ed9f57cefb07314b805015d806b02a00384704e0bac1e4baf068af5dcbb07845a1121f3, 0x79cf25123cadaaf65f3bf3169b78c3f2577c8dca63b106a0d400708d60ebf57c090aa7cde8835001c2381705d63ac1e53aa77e590c3f25065b501ac053ea1a604034001c23583c9dac055123ca02a00383f08e07c0b576d6, 0x7b20d4fac0946fc9793ec8dc508b68c0f7720c81a800e0fc0f84702d5dac75801379c28c0aed57b22887ae3606af25d7be77e7b78c3f2577dacd1beb5d6d0275c248d74fa95e8367d2ec4a5c177600d400708e05abb58eb0, 0x4cf009eaedc7720ca0e168849012141f3d86f9419000e11ab8736b075facd1beb5d6d02602eb8d87aea01bef3e60d000708e07ac75801379c28de4815069b541abd916805400708e07abb82705d6204c0aeb079c28de4ed5, 0x64539123be752590c3f27d9052770bd73ebb6f57c050d2ee7610537fe999eb16a31af9409800e11b7758eb079cf25e50e6069c9f646c9d95b3c194037ac63419000e11c1382eb079cf28733c9069c9f646c9d95c95d7a3e, 0x6a0023516d0aa002350d10a6000018b798e4ea5203506541829000e046401a80014800c5be8cca64266393a94864419506068003819960640035724002a0023501302600384703e05c17826b1d60ebc09bc979c28c0aedd, 0x7a4ecb76c14ebdd6863ef87c3035842cd25960351813edbd900a9070681485c8531fa40c1a8550d211e2b95e38729c098008d41a4348009e95c434869001c08bd869000688d2ca70aa000018b7df59802a8350656be83154, 0xc33a29bf015c72d1b29b676bda3c1a0006b82ac0a80016e2c41e0a914800c5d092d2bbeb30784036005a9e332460200598e7139241becbe56804ec8e581706a30eca1833228b552f02ff364f36e82940f874526c2d79783f, 0x24a7fa593172bdd45c2f21f7a8f9b741991548ece7b26c2d484b6f13e0fdd96a6ebc3e8408994c644a514491100200003c0160045d12331cdd33c00871206c496956a7beb19e600260d00c05deea04c00695df5981b067b, 0x68266c0980015200c1e0a4e3f184583fb3e1cbf76f36e822d5d96ccc32090c73743b3be30f097df49198cb54cc0172cf633d15a6099ba613c5680580014800c1e0a91620040580806e06c5d12331cdd1c4e78c9204f09fbc, 0x782a45200301004809f1f8c22c1fd9f0e5fbb7a08b5d99cdb0c824003be9a0a4663398344250d14030ecef80b9a61af12803764c9b951b347a81aa1cab13482900c0011a86a0520011aa1e8350011aaff01b0018670f74b, 0xc780331b345025865aa1c06fb9b1c0a5d1238e072d52e824d84fcc807fd7b9b0b57a431dfb31b1a604c60d16eb5035043b0817a60d6e746bce2312663c8ede5c87844a0dc2cf646ec86aeb045741a870a0d418f008c35800, 0xdf01ad2f86a0b9d9036092cc6d7be5e25abb7910028db15504f28130000f0018a4e83cd85abd2195c7c72d16ce245cd03e1124000018c173e57ef106c0002c4520030782a45bf1f8c22c1fd9f0e5fbb77c6cc3b20200080b, 0x25865aa1c06fb9b0098dcd56e28098001482c41e0031520200080bc780331b345025865aa1c06fb9b1c0f1f1ca3066474126c27c1fd16d9954b9b0b57a5d6a06aea8c22c1fd9f0e5fbb7af0c77ecc6c69813410f98121d9, 0x16e2930c82401000405f757c7e550080901a030c0131c6d87bd24a668ba23458917027148d698334d7b3180b00037355b60cc198f7d367c620300000800202f1e00c027a237ceab1e38c5d300b0000200080bc780331b345, 0xcc1beb1b0246ad867babe38c3e55972013280248a80d10004d6be980d6e2a9381300000f372add166797a1a1b681ac007052487344a89c02604c0012f3b10cc0980001000405b5f1b9aadb0660df43c718ba60160000183c, 0x1b9aadb0660df58db4a8f1380b8486013e6dd078fecc1604d85a8e58c2fec4f83f7a430664516aa434cf875eeb431f97bf6ddac6c8addc12a271c566e55ae4282e461400032764fee8270001d050a254000030782905bb60, 0xd2b864120ba94ce006e0f176ed95c8663c9ed79c56765aa2e80063c381a2345b8a703a34518a5c48e9b47b5e71190b31e476e02af230ba000e7cd68a5000e41c3624146000c73741440001e0b11522900180bc3202000b5f, 0x3800932350518d909b865dc8ed39c467dd30e54518001622a452003048d7b4c131e21dd45c2f2835cdba08b0da6306645161a7549fe13616a424f809f07ef4a6b72feb4a1206be641031800008c6c28000e1e1458f1a280b, 0xd561365368870228db535cc8598dbe8c6c48de4490920002a452003d304c788775170bca0d741161b4c490c11a67652fbfc26c2d4af9f09b9cbc676edb5bbe0490008d436c6700071191da6b9dd40318006887038f051b45, 0x690d3f19e4602a36c00619380d79d0388c4994f23e3a720dc1bee46c3ed94630db0000f0548a400660098f2b3b291bbac1a160ff0f872fddbbe18c85c1a20006e6ab6c02e8000a0017864120080038db0f69538028b1e0ba, 0x7642607d75e250941d035e48c7645000bd1ba39550e6381d7dbded3c8587f680e60002c45200326c27e6403febc31dfb0c1a2dd6a06808002d5166e1fb01b40a2642ad8375bd9b02a37bc73000c32d7b453881b794f23b54, 0xd142e868e9874036c73360c66135aa63c381891bd80b0002c4548b707800c520920100077d66017460395c61403b2a0d3fcd9302fc09f0e5fcdba08b57a44d81f8e51833204fd16aa5d6a06a087cdbb58ce8a0483474c619, 0xeeaf8fca8184020273c00d145e925307f68ba2c489c52346686880016e2a45203c006358c0679e56804ec8181cb06b65775a2cff364f410ba7c397eed829be1f0b081242800046aeca248000240100070c80b14024b7d660, 0x300d833cf2b402767470181cb02e0d6caeea30664516aa4ff364f36e82174f813616bd179783f7a5bb60a75adf0f8606b0c12436c000dbc4c5fdb039ed1a36c0035e7407031237f6f79086d8000060f05b8a40022e9af808, 0x63632869bb23b302dabe2604897cf50ac46550ee17642703981d012b3cdf0730000782a452003e3e3968b250e820045d35ff08090a9452cf0478d10a222d2da6913d1cc0005b8b11522901e00317436daa623c6d8cdcf0d6, 0x1cd639843e13543ab3c2624b06e62b0db0000f0548b70022e8047a494cd174468b122974e299f1d4000588a407800c548b70022eb8fc61160fecf872fddbbe00400b1418db660e5aa5d049b09f9900ffaf73616af4863bf6, 0x25cec9bf916119828e02c30f4da8d5e263cb421be141c4b1ff69a92ee0398000b114800c1e0a916e0040400b174d7c6db571418d9aa17f73de139b741e3fb312813616a394ec89f07ef4860cc8a2d54baf0caeb431e06aff, 0xe6c2d5e90c77ecc6e8b75a19434c6da506a8d7fc2024145e92530ea68ba21f0e8b1cd9d88b86c0d4288000a90062c41e0b7149c7c72cc8123b32a925d92b184583fb3e1cbf9b74116af489b03f13f45bad0c181a821f33b0, 0x26c0fc4f8b07f7c7c72cc8d99549d812ee6c2d5d935f0f5a237cb896fc8bf46492688e5049e469226acae4568fe4f86d8001622905483c00602c040011742831b0d1e3f184583fb3e1cbf76ecc1cb54ba093613f3201ff5e, 0x1b7c7c72ed38c22c1fd9f0e5fbb77c736e822d5e913607f3204fd16d9954bad0c181a821f375e18efd98d8d3816d7f1e6496f6df9a7624bc924aa3653689a14686aa4fcd70730ea0011aa270e60002c4548a40060f05bf41, 0x6361d2f24a2062344006366a9aac78b7a6cb828510000782a405808003e105d0a0c6cd5068a501459e1ef61c4c4960090db1d4e25a2e8b140000588a41520f001f840022e80400b1418d868a501459e1aa61c4c4961ef012, 0x62c45000101002f306fa144d7f31b6ac6cd53d263cc939e1ef61c6f6d39b9012cb3df9b63e3d4dc43ba8b85e42ca0d736e822c060cc8a2d54869ed33b2ff09b0b52127c04f83f7a4ecb97f5eeb431c7d081ddafda1fef8, 0xcc6da868b89c14d1426e886fe2440911eefc989f1f10eea2e17940be6dd052c25d99145aa96d326c2d64d3b013ef48dd37e195bf451be1f55f288ce76016003306fac6cd1426e8b71237078b756f4d971f04d0002a45203c, 0x7802dbf8126abd24040016bee248f1754c43cc7446668ae4f31f75170765b5736e832c52c4c8aa59189b0b51f842647c8a09aec83e8fa87e134003716dba80268001522c4018a407809004001016283306fac6cd505135f, 0x81706b9b7419622c1280c199145aa91d94ecff09b0b5547d141fbd26b1d786575a18f85df0c0d610b3ec004d000373558ba6eb9831f6fa6cb8bf18354140000058016fe049aa84dd562e9bd660c61be8268001522c4018a4, 0xe92d7c8f0f31d198fbab6ae6dd049b0b52123f1d90fa1030fc5000009a02c04001140d7fd263cc939e0de0e8cc198f7d0fbc38049aa84d0002c4548a400602c0400109a281afb892ead15c9e23c72dab3181fe21dd45c2f2, 0xc60fdb76ba66cac6f18e0a1f8dec730a0cc62544e0a2684df73766c68a2880037b01d8eb37344a0ae43230a20002901e0fa26c42440c3f1400000580109adfc09355141aac5d37acc18c37d04d0002901e00b09adfc09355, 0xe6c2d5d90d1000289afe636d58282680b049dd5f1931efd57354d421460001e0b11522900184d017d24040011b9aac5d017cc1cdba0f1fd982c37d13616a39630bfbc5e27c1fbd276430664516aa47c1aa0d3ebdd6863f2f, 0x63378a81810aa3a8000030782905135f09a02fa4808002d970537bdf38f16b175721d3323623d52e10d7f2b817e079b74116a3f1d90a0c85dc9b8698c8ee0c6d8000782905135f017d2731b6a147d04688fc14028c000a4, 0x636f120a209a02fa48240100040ff84e21dd45c2f281706b9b7419622c1280c1a2c7653b3fc26c2d47e1f07a4ecb978ca1f5bb5f0ef8610464490ea87ed733bb74c395086d800078290018b116e28805f490483f481c46, 0xa2c7653b3fc1f8f48f80cae5ef8776b08df0248500eac383ac5180014413405ad6cf7be5bf0eb00000c516f8610765af84d01602000fa494cdd3a642a2eb88f5492c709dcb2ee986a4e63500ea000da8500a00000f0548a4, 0x7a4f9f9789f07fd6b76f5e81bbe063a087ecf99998dbd31dc93036a140a1067deab345446d8000782907d136e92e8092898c49111bc8cfb3c36c0003c152290018a2017d24040a303e36f88775170bca0d736e822c05a8d1, 0xe5ef8776b08233be0496777bcdd04900016e2c41e0a914800c51812144d7c2680be92090040011d6df7d24a66e9d3304975c47aa5c9b8435fcad009d91cb02e0d461d9430664516aa46c7c0bfcd93cdba0cb116a344f8136, 0x70791dceb98d4036c00092144d7c2680b002b5b3db89df3924de36fcc756db5342f5070b500a30002a452003144d7c2680b048020008a302436f051c0c2edab3181fe21dd45c2f2835cdba08b016b458eca767f8f48f80ca, 0xe6dd06588b51a24da47bd213e0fc6575aebd034638ea740d79c1e63ee591dceb7073191b500ab016001aab54d318942504e7c3601678ea000004040926a988c5135f09a02c667a494cdd1a4175c72e11b535ccc7dc855e98, 0x6fe4a5b99bec8e39605bdc99154bc09d9e832c46893622d23c7d08c13e0fc4875e89846c268001620f0548a40060200080be921345135f124d51aae2302428c667a494cdd06db482eae10d7f2b3b2396058c199145aa9781, 0x4b1d6fd884d0002a45b8b11480f001f2b817e07a0f3616af489b09f1cb3201ff5e18e3068b552eb50360d3fc7604ba30a01d95b24f872fddad52478d1d4ed2859135b5c1383e580f5a7e2370920002a45203c0062c7a4e0b, 0x1520f05200b010d7fd9908c8c005aa355f4929a151756e990f44342c90135b46a4e9388f95a013b239605c1a8c3b2860cc8a2d54bc0bfcd93cdba0cb116a344f81367a5cbc4f83feb5bb606ef8410f9849373c319f1cea62, 0x586448268000782c4520a9006d5074466eb3d6f887751707658440b835cdba0cb116a30664516aa4ff09b3d2e8a0ffad75e81a31d67d801240000183c6be02e53374d110ab21b42c90135ee46637c4789484d0002dc58803, 0x9a373558174cb5038fecc9623966455291e1340003c152290018b16abd2404354016005affb321191826e7812590fb9e3b5ad9edbf21571397877e8c6deda352e0b37c39605bdc99154bc09d9e832c49b48f13e0fc4475e, 0x16fcae05f81e83cd85abd226c27c72cc807fd78638d6cf2dd46e461834ff100ecad927c397eeddf03068b552eb5034652581a27653148f06227acf2cdb00c23b73e1373ed229d3926e220000a40782a458803010d5000f49, 0x2d500584dc198db198d6cf2dd46e18048dcae30c1a7f8807656c9817e04f872fddac644401ce83cd85abd226c27c72cc807fd78638ca4b154a8b1d94c5beb30580610511f0dbc372078aa22a8ac220000a914800c5883c, 0x1522900180b010005aa62309b8331b612c6635b3cb751b860395a013b291872c0b835187650c199145aa97817f9b279b74116a7c09b3d2e5e27c1ff5addb0377c319110b36cf37cc17861ac84d0002901e0031622dc54808, 0x30056cb7679e568070539e6ea98872c0b8351876537f6f434060cc8a2de05fe6c932b8632465ee6dd045a8d14b07c1bf37226cf4b97c8ac8c27c1f8caeb5bb40e058074e5206ef8adf8e9041447cd6f1420580002dc5883c, 0xcc7beaa302014692acd12019d3f22d13818e18e5fd0dc4c9ffe08a3000290019167bd2d9ba0c700000eb645614428c0046a2e4288000b7152078aa22a8ac220000b70782a4520b1006d7c05e0c09a02000e23c6d84b198d6, 0x86e0b06d80007800c5880a2401bb76ef891218c2597f1aae7a9cd8e06230e1c0db0002909b37f22d10466000162290018b707903c376eddf04d84fcc807fd7a8b0c10178313135f014136b7b08289db861be1b786e444660, 0xe824d84ff1f1cb3201ff5e160fecf86d301034c60c618162d79b35f09a02f3b374c38df8ab389ca9bf6ade8c110d129fe38274792a35041d60001e0030ddbb77c00a1b7668f50ac97d0dc160db0000f00180a19c36cf54be, 0xc189898830e7ffd04688fa0b1c7c72ed3e6c2d52c40b8c22c1fd8081a703c3713607e821f33f6ddac6c056ccdf01705183a1987c0009b98a64e06de981d7beb30088a7e849069e4a72548188778e428c000a90062c45203c, 0x61cfd9fff41e3fb30689361cb1844f83f1833228b0d3da703faf2080dcf9b76ef863617051be161036f2f6496d8e25a2ea7d11a2da6e9cc8add75554618ce074c0a3000d38966a3d4cdb06d8001480f05b8a90062c42680b, 0x8823d4001d08363ac0003c006160040a318ddd7c0be3f2acb900bf980dbe19fb1b101c7206b081835be082cc1460001e0a416200fa0f1f26c3944f83f1833228b40deb4318000b11480f0018586be02f0600a09a02000b10, 0xb002f0604d010004518f5146000520f5e6dd045abd21ea0001e0a416200d31775f02f8e30f9565c804027371e8fe404c06df0cfd8d80d101c72cf910611049bad6f2d8af96603be19045f2dda26c3ac6989fbc9d79bd0f7, 0x620c2206d6f182b32081070000f0018a40b002f0604d0100047af75f02f8e30f9565c8047a3f901301b7c33f63603440180e3967d844126eb5bd5f2ccbb434ef237ac39e9253345d11a2ccc8f90002939b74116af487a800, 0x313268dd4538b26446d8001522dc1e2584c4d7c058080026e486654f498f324efd69da31ca39122e165b9682d40db086000d47a99b61170000f1c4b45d11a2f7e90c0000f001f75f02f8fcab2e402fe6036f867ec6c4071c, 0x6161af80bc18134040a31f241fa0f1f16a344630ca1cb1858751681efd9e806eddbbe18dd9e218f85840dbade28c000a40062c41e0a916fbe38f8e5991d049b09f4b1b31310db07797b24b6c712d1753e88d16dcc48a5d, 0xc18479bfe17c14d7dba64001441fa0f1fd982d4688c64ba4d8650e58171847d08c61c27c1f8c1a2c34e07bf67a0820373e6ddbbe18d85c35b899be59eda6333b803a5255bf1c3082886adf0dbc38a079154570b80005203c, 0x57ca556670c7cb7689b0d313fdc2f275e1eee4312ce7500a9323b7373597b3f1be0b00005b83c006dff8e0146a82ec291161b7c30649e013e3e4001d0bc236c0003c0062905b8a91479e2530080b1e91a2e8bd102442680b, 0x1460005203c007c7f660e5aa41700003c006291af80bc180282680800216051e7823de925337f68ba230be8b0b83d7baf817c7187ca93165c804027371e8fe404c0635bbe19fb1b01a2038e0f9c4c46984412714df2b796c, 0x4038d8c00580000f05b8a40063d7baf817c7187cab2e402010bf3f9013be04071c306c21f8c126365b2b79075988ea081070007437190700029001f757c7187caa010085fb9bbf901232b864193c052c51bab14600235763, 0x9e478082622214e620c3643c040001d0020040006b07c7ccf5f6b3d8e62100eafe460400a70d7e3cc828f64e45ca0f1abd7b5044b618a621038080008d413c278001484d95f295ee041c000030780202c05ceea28df1907, 0x10ee98994470a20001e0b7148781882ce23cdfd769bfa32144000b71522c40183c1483d7baf817c7187cab2e402010bf0f47f20277c00d1006038e183ed78d9f8c1267ec6cb62bee19045f29361d6c3e080d3bc9edc1d907, 0x1522c40183c1480202680bc1804005775f0228df1c61f2a4c60332e402010bf3f9012cff7c00d1006038e0ca0acc43b5b08c6dc3208b1b3c03044fc1059864fdb81c0a267427b7f7bc3e4dfe17f49299a2e88d166b6b3626, 0x61cfd98dc0b6be02800b7c715896b028073cbffb721c1c598f46d8e4f3b045180016200c520b70782a448f4126c27c1f8b07f61738f8e5990ec0971f08c302f1c49a6b07952c6718fee05105439020a8438003a08a02b000, 0xd5a35f0d5d21874500212c803569fd394fc28c000a90062901e0580a3d046880809a02f06010195c7e30c0f0dc1706313607e821f30e5d98918f5856160fefb23de118dff05617c6de91a2a4394da234588752445b76ef8, 0x10e000548a407800c2c051e823440404d017830080cae3f1860786eddbbe366246c6c1706330e7ecc6c9b03f4102c1fdf643e03968b09f0ad02daf80a0027adbfbdec2fe925337468ba23458a3c4ce80d6b8114b8948ca5f, 0x385f0e374c84a033b1194be1a9f0dad2181a8000a90060f0520580a3c7c72808d9891b1b0a3da7d046884d017830080ca8c303c3705c18c4d81fa087cc2c1fdf64182159bfbde119dc305617f4929949345487a2043e8b, 0xbc8e2418e54c928bdca09348b91a4d4a26b09752ce81938db04a6a0d1add44a000e0a2504a00069cd372f6a76d8294000a407800c4391e0b0147a08d101013405e0c02032b8fc6181e1bb76ef8d9891b1b0e5a2c2d5af80a, 0xca98f324e3ad18dedcad4635b973550d0128000520031620f054e0cd9891b1b11e14a9613171f1cbb4fa08d102032a30c0f0ddbb77c05c18cc39fb31b26c0fd043e699027e8b75aebc3042b00ac8b51b2163a6e8df9bd956, 0xac3184f83f18332207e36ebc820373e6147b4c4391e0d42944a6246f78f321345a8d9140800016200c1e0a4c1847b66246c6c2948bf1f1cbb4fa08d102032a30c0f0dc1706313607e821f34c813fd7860856014251a2b44, 0xd16244e29992341632005a020000018a9eebe561705314d6522bf530b0000520b7006478881b9958dd30ee1c14adf88b95637ce27248560002c40183c148d7c05e0c09a02000858020147a0f1fd983442e13619439630a46, 0x8821d02c00007800cbc8807b86789aaf4606684c5db80ac001c538fcd2144000030782dc5200bc181340435f0207652697901a201793dcd97b30c017a7c7e54bf1830a38d9fcf1c7e2c6eca0a20a6159ef7a494cdd1a2e88, 0xeb5cbdfb6ed6366788a5df04e6c24d06f08f1043a8100007401382700000c548a40782c755b7ac14371bae791ace9b18d4068ae4334b8ac9094b45b73cbba69a7056e562c872c0b99154bc0f411a29976993622c3e8464a2, 0xcf19f3c905a0000f0548a416200c2680b010007060101b9aadbae78cf235b1b0f174cdeb18e0a5c21472a3457201612968bcd39f31d787e83c7f660b01a23d42e1361cb1852e2577f63e86309f07e306645161a7b4cf830e, 0xc39e65b5e5e0b0000018b11482a41e05ad56372a074902f2c42e265e3e3966448f68a5d5a0e3074d8c5ba858f1e160000031622905483cd56372a074902f2c42e265e3e3966448f68a5d5a0e3074d8c71de486ea16352352, 0x13f4581ff5a195b30576786ea3773db7e360168350003a18a02d000003aac6e01009a02c04058371950b1e3c6845a74405800000c588a41520f3558dca81d240bcb10b89978f8e599123da29756838c1d363137616321b7b, 0x1000001e0fa6eb9f0460cc10e0006e06e6eb9e73e0d66f98c440000ee78ef3be8c710e471286e0002c4548a407800c2c0101b800755817e3f184583fb3e1cbf76d40e932c42e2651cb322478081ea319873f6636ec3a0936, 0x1b9aaea0017e6dd078fcb11603d42e26501e4d872c617f63184f83f1833228b1f061dd6a47f2f7ec34f76b1b0b0d588a86a100d14bab41c60b85c860abb99184ad0501e0001e0a41b805fa08d1e922007e087ee78ef46349, 0xf61ab0e18069491b95ea51cb185b7b4e991548a9e7b9149882c0006f7d2f1200ec30d6c350000782a4588036e99e3a4b895ac5d47426268ae4fba8b8ccb2c42e258990dfa450580000f0588a914800c0874909a02c04001, 0xcec4a7ab9be1cb02e0d4617b830664516aa46c7c0bfc3b2ec3a0cb11603447a9f026c45a478fa11831b9789f07e2418775e39c823ad44c7ecf986c91852431ef686a100002351760d400058803079d25ba6780b06e32a649, 0xced90874466eb3d6d313836b29df887751707658466681706ba0cb11603d42e2589906c5fe0ca18cec0f874561cb6f979baf61bb5616f8b964b04465b0020005483c1482c40197568b88dc2393855d2705617ccad61cf609, 0x100000549f00b000001bfb09a000520b5020000520a916003c000030782936600b0000f38f80a0000f00500800000c520a91620f0008080161340800f6be1637ce3cc87a2215175684d15c9e48c47a91c20806e2dff2311e, 0xc5e8bd00000c6e8dd00000fad10c00000c1f907000290650f40002909b0e200000c608d500000c58cc818e00001d1615c000043e3092061970570bc25c3b08a13abf051800dda95c485a9128000019141200005272f, 0x2d5b210a3eea2e0881140002b8638d56fd9cf0c008e820280580f1ea170080e209297c268f418c27c839530b103d87208218201fb3e6dda1dad48dd120559c064945ee559391769c2f5cce356f4dd5956acd1b7cd5c110, 0x68846491da9d54cab560d0d3b27096132723a1416cde88c2f55c07038e3b49b937001ab92d9370002c40182d05a0001e09e2640005213325800054a582460001e262232003a08d12300001e1112220033980808b8634ae36, 0xe820280580f0201252f84d0b02037687612869f0f61c002451bf3572ac4df3c114000021c022fc93a54bfb9fc4cde80504901e1342c080dda1d872e361ebd04711070b8319043e64e63d20791118e3548c0fa01697c083b7, 0x680adc014b0004dca22c8b62524000032cc510000036324dc00678c8582f1b69522987b0e61414adf88b95672ae032491400182f4ae420101148a7757c612451b2e0ae17b3c0761142757e11400182f4ae36c858e804045, 0x6e324380d48d4a156a772a56c000037f856800003834538000035e45300064208af8c24b2e0ae1783b08a5f82773c14b01c07c7463b2960002485ec84f8d970760ae2297e09d34e0073c60b08a450a4e14c6a28c0c353, 0x6a64453982d5d870220dc207459c000a41ae5a00003c0ba1740009434e007768971ba0d166da9c6a5989ba46ad15b9001670002a4f3166000e02b537e2c9990b2800688e130b16400069f3c60b08a038ad8f3cf6b5bd195e, 0x1299e0af1142cb924b3b95c198508bb4e6dee670b114000533baf4102097c07f1029c5682c080dda1d84a6781ea3888385c18c821f330e7ec3d2079181f42e0570c7c92e54b39192461748bda97c2dbdcc9685f985a4e58a, 0x2b43d1f08585cc203768906405a40060c297953243802cba2da2383c6d8b06b39dcf3e49b6167000c9000e0c710e5313391d58dd5c5679cd2359bf636f9a52c00642c7582ca5f10eea530a774101e0412f95a0b020376876, 0x6fc5c70bf10eea2e0a616d29dd04078f50b8460639764be918ad0e21e8318bc85813e41d042cd91a203af3e603481adf8bb2e20001e0982f2000019b02ec00001c0b2da0006b679031c43ba8b829853ba080f1ea48c2e8ae, 0x2906918700000c58980300000e879030000054a502f6001f184965c15c2f0761142757e09d000e00b2971c6cedda2374d16e2313360723ab0b88002cae00b4e19711a2cb8b442e2001c01652d3865c468b706e830f82b, 0x8aeddba360d58e9b05e952fee7f1b710eea2e0a616d29dd04078f50b84600817b1aa31c88a5f4ae5687112c1e83187d1320b027c83c4681e8217f880ebc0681d3e6ddb37ae1076120ae0165a1ae9a34c01871769e7a302c, 0x938388633b00962384f90761d6287694ab8e5723f80700182f1d636689a542289de21dd45c14c0585b7a085c230354639114be95dabba0710700711881f45e5bf75fcd857e4e6712320b0000032be57c000a425062000626, 0xcf2e54163534e625c8c9170ba48db7b997c32717e02d2f223ae10ed074628c598a0002a4a918b0002a52098a0000f3c202c000e571d60b08b8db4ab440599e003e1ec3828c8c9176fddd45c14c73254fa08f50b846063a5f, 0x68c0d166b9d1326394c639bdb8d64c1ab31e91a849a3320f84c500016e750c800000663cc78008d4c44c780015298cc70000782644c800eea03f8814e2b4160400f5e823888385c18c821f30f429897c5c0ae18e5ec8c0d6, 0x2ed7bcc500008b82f1d64222859cb8e4900e62bba80fe20538ad058101bb43b0f5e823888385c18c821f330e7ec2e06389f15c431d80f41aa5ec0873629835b3cee6002e575182cc2d8b1bf36f2eccb5d01c0ad445f535ef, 0xe35b3cee6002629f1849146061970570bc0d03b08ac6abf0a48a30019088a60bc7459c22971c9201c6b67972bc43ba8b829dd04078f50b8354638ae2b43886305813e41d87080218fdb76876314e7cafb9922f9ec6eb7e, 0x4ae5693b0f4908161f0844101bb44832000e0005884408800054cb12280001e7491460008a642c7582c229672e3925ca8071ac28cb4868c33a29c44428bda2da2392c3e0af3f37e6a270003800c8445305e3a2ce114b8e49, 0x908f84213202e200003845cf069fa595eca659eb5225f466e33d8f32ce00003f4b34f94f24d6a72be8f52b9969d858b38007005d4beb932bc00022e0bc8401c5180e2bc56c4e82ce21dd45c14c29dcdba080f1ea5ec8a0ae]
private def sub_c_0_9 : List Nat := [0x121654b898a44a65b24b956030a81b8370000ddc0649e9ce570b6a569c0dc000d570063d8a9756fc5d9c9993bda6580000336264c003802ead15c261631e000dc15b700d0b4418a001d047a8f422846007f361460b0bda76, 0x27b2f69b8cf3600005b99133e0005b9383360005b98133400054a6432c0005888f11e00054803149d14b8800d5856f7fb602b60000384513bc43ba8b829853ba080f1ea1708a0c715c97d2b95a1c41604f90710043376876, 0x6fae4f1cc2a72ba205182c03ed83887751705335116d29dcdba080f1ea1708c1142f631d2f92973a5693b0e21e831a42bb091a160b890781e820d582d11e12c4075e7cc658cd11252466ccf9b0ba51942108f00000c5206a, 0x6e66d80068b72b9f5d136ecfd91dca167001831c03457278dbabe5e72ba9b3f3a22b60037361011e000038452ce0df06e3c70063f4442a2ead09cab4570997711b7771a56f1288fc879204b037000e00bab84c46e35bbeac, 0x38400304e3868a6fc002257000dc038456fa6d8dde3937ee54b3e7e68ae11a8e2c38059c0037d11e0072e9bcc33a28e00156a98cf5137773b894df8006e7a89be360d586f00034870f85cdd8007000dc03e0c2b659f2ee5e, 0x122f8c249c40ae028049c73547148291a85c720000a4234468000a420a414000b738a714000b73546a80000301a71c000a400602404800007e54e2000078244488000598db0f8d6cf20608cf752f648c3d1c3000d15c2616, 0x391c43ba8b82985b4a7736e8203c7a85c0205ec638ae39497cad0e21e83197505813e41d87080218fdb76b1b0ec1b3389a07c2bf2c5166397504e619b03673c0000303606c000a9ec8730000a945a72c000031a67280002c, 0xeea2e0a614ee6dd042e11802074c6395a1c4750eabb013e41e4d2c33565292b9663ad1fe841413ae0005b941282000018a63c85dceb000078230ea800148458ea000152974e980011e0051283700e114e1b54535867451c0, 0x6fe6657e149d2b85e68b81c4cdf1c56ac39e001c068806e01d1288f00259cdf9c2d17990e7e0c6fe6ef1c9d77c6124e232e0ae0282f0090ec71c451995f85271b354c2f345c0e266f8e2b56167000290cc999000dfc48f10, 0x346f84ed000d1074c8c741122dfcea1d51dab0c91e4ccf20046b29ad2a3b4001cf701a201b8076498330a15b36cdff1c66437675f1c9b600059dc068806e01c22be3092710e432e0ae0282f0096498330a1b60ec71c45001, 0x701a20d03e15f876f069bf6361b2c5166397506df9cc3360ee29173356772ee1730002dcaa1dc0002c41d83b000277ba80fe20538ad058101bb44814c4aeb99901db0001707a8c6e823d3446956a6b346b02bcf29189b9a0, 0x36c0b0bd8edc33a28ed1c06fbd2d751c32229ccb9cd1ce2e10af86cc713718d96f1fd834ee9db354f847f000007290ee800eea03f8814e2b4160406ed0ec1707a8c661cfd85c0c7e823884f8ae20e431d80f429897c6a96d, 0x35461cb796400000e5616f001a2b0cb936fa590e164cc8e005b8635c8c054b2000c2856cad8002cee034403700e114e7f10eea2e0a614ee8203c7a85c1aa31c5715a1c43d0633b00b027c83b0e410203af10c7ecf9b76876, 0x117ba97b01fc40a715a0b020376b801fda2c2e0f518cc39fb333e8238883a087cc2e06389f15c433af0f481eec0a625f326355c23932ce0dc03e192c87034ab5359bb9b0f82b224a4923137bdb5f8d18dd2f0b45f0d6c, 0x10400003b801fda2dc997d2ce0dc22964105834b4e9576ea69ba08200001fbaf412c8751bf80fe20538ad0581003d4711070b8319043e617031c4ff5e7003fb45b8406e114e13455258db11a06dcdd5c41647d006f1ca882, 0x72ba8d231372b6f84d505d1bb6552a1642a7a99b7967000264c84582c8001232c834656c003e3092275970570bd9e03b08a030bf30f1491fc0001b8077003fb45b932fa56c413e3092275970570bd8343b08a68abf31b149, 0x2c8001b7b99c2cd4da234dcac0071aa9a6c19b3563912e600016395d463fbba8b8e823d4bd8ae1e859f1b35469cf7b531db31cf84b21aa1fc003ba80fe20538ad058101bb43b05c1ea319873f6e823d0a625f1702b8bd82c, 0xc3e055bee39380d187f000105925ca84500e0df1e6531fc894b9ea66a6d13229a3534dcc00e563460001664972ba8f1e61912e7004e9db6fa8bfba8b8cd9d047a85c2f631c573941c43d1d864613ef84d5964346000c7164, 0x286d377b655debbc5d76f206e000038371058f329e4972a3fb06614ca85cc4ee7822edbdccb4ec2c01c0037feea533a09183a87556197300020b24b95d4794f1e03700e1147f2252e7a98d1e36dcc35800e79c6a45fa7e19, 0x2b8528dd10a8f64a8fd13c3fa59a7984500000c9512a001c226812a001c1c8510a0000f0498930002908f91f000264163e30927102b80a01271cd519020a20a178fe00029095082001b9b07610594014dfe3868918f23e8c, 0xed5b73610d2b47daee246cc4d1b2e176d38382282c34e4031ab5706edf5bf376c759f062b44c8b92a82b4e69ae032b6a1d4ee384cb6ccdc3fb8877517053ba08f50b8460bd98e18e5687111f18c3e849c9476027c83c4f, 0x2a5301c20000f3981bc001a948be0c36c00001d52346000019152b80001e7812540005beca214003736106484d1aa84500001dab6e6c21a568f9346d2d77076246cad982290072ba972b34d00e003516a46a5a9c80000, 0x331cac2494e2b415c856c92da4a82c080dda4dcc6741020918ae5931ea388838e5346319043e618e27faf1181aa35b3ce9369a6d9a56a2200e7706698232dcc919bc3858ea44b44075916b63693862e7969cf00000c4a9c3, 0x3ba77ed21e000000c9a9df00000c299dd00000c1e7543b4000208070c2007138d633091b3cf2b0ae630b694e0924289515ad93d0408058101bb4ae137b2673ced34a69c6d8e7800d4440353e0c6d87680004100e18400e27, 0x3c244dbf3a0e8203c7a85c1719c47118809a3186a9ca22241e6e058410aa8403e63c00001e7823c20002080700389da7647689915b4b543b5cac2b98c164394b694e0924286a9ca3864a8ad6c9e82040888581c42026b6ed, 0xe18400e93c4ed51a71e0c16788ed72b0ae6305916d29c1248512a2b5b27a08100b02037695c3bf690f0000d47a975378dc19a61bfba0c2e7880004100e18400e2769d91f49b54689915b4e0a3c1a8f531b6f1b9e33a698, 0xc8adf5a6e0b3d000020807c2f893e5b79c759d9c73446fd91b1c3693ce001a2e84ee6dcf05e3a68878c0004100e18400e93c4ed53239e0d45a8753ea4f1b8334c36c710e833a617c48df9b8b8ece3919c1b69ca478000041, 0xe18400e273c1a8b49b9dd30e58f1b54747a48f39cf8c87a1b4e4670d8edb9e0b1179e3a6c830324a86a8c715c728e1f4101e3d42e1111c41346309f20e1618710c100fd8f6eed6367bc000031cc7b40000303206400638, 0xc35d2720e7b12ada4342821acba8f7805268d569ee10c4a955b148c1d43a8000a9007dcf446435af72012c8945b9ad2e19e5e8520f780008278003861003a4f13b54d44e774c3963c67bf05369c71915a6b6ec1678c00041, 0x6d2b7731001319a48f7e173e23f067d9c352480672c88a92db0e1502706c075000162290018b726c0fc4fcc8ebc304892926ef36469950c47150e71f1000d5167d793de0001e003a2da633b84a7c3dcf44f30c7790f3b30e, 0x7d3bcf90000782907d1361304a2221f10002c41e0a914800c5be98cedc7e308b07f67c397eed1ea4d81f85c18c821f309f1cb323af3b061c32a07d168164605acb1d9805b0d749c879df1df30094981f08ea6fa44949282, 0x26c27c1f85ce3e396643b0295184583fb3e1cbc7a8c6410f9baf30ea2c3046540b16b2c79b016c35d24f8b546aa7cb6c950270f861bad759e7a9091eff5c2555535924d82cf36d0a7d1c0129260010aca11a286f3ee291f8, 0x7c2bd0a414800000cfa3de3e6148545a03e600001e1d3e6148545983e8000018163e71525b1ea27b348f9800006058a11a29a5148fd9e527a0fa799f30002907e0cfb267c8000b11482dc0183c152e83a09282302636618c, 0x3e69892c1520d435e448223d54da690c43f635c0055ab30794f98001520f0520b7007c7e308b07f67c397eed22bb30c67411ea32a078e5a2c4605acb1c35d273bf73c76260943a0d10e20f8e8c1f833cf93414b8678f9ed9, 0x6fa449496d05051353dadb0857206b80016e0f0548a416200f8fc61160fecf872fdda4576618ce832c45a8f519503cf935e19e3f1d01282302609b03f0b8319040e5a2d02c0b61ae93b64a81387c26a567e17290dff3e61d, 0xcc19e6673e1eb60471de88710d07460d70002c454803078291d07412504604c71f8c22c1fd9f0e5fbb48aecc3183d49b03f0b8319043e613e3966475e19503e8b0c11f42d658e1ae923f0679f26bc35cfa0dfc76521aa277, 0x1ea1726475a19503c609181f431a058b596205ba4c893d42b26a4438a1d98a38cf3e5154d4b5b2a0b3eee1260002a4018a4079c7e308b07f67c397eed22bb30c67411ea32a078e5a2c2d658e1a24c33cf90d76bdbe86b0b6, 0x319d047a8ca81e4605acb1c35d25533754b0988a90dcd58089d313313c4983c1f2c1621daa89e0002901e0fa26c21f5613374c27a230870002c45483c0062905bf1f8c22c1fd9f0e5fbb48aecc318007a093607e27c72d16, 0xd58499401333e42780003c1f4230661330002a45203c006dfc7a85c18cc3b8fc61e8232a07cb1d98b3cf7d6c6d38f941360c91a9094b17d462c981d7224c000548031622901e0d7cee00749f1f8c22c1fd9f0e5fbb48aecc, 0x7035c000031480f000f1f1cb4588c0fae823d4656cc1afa4f3b89e7c3d6f3e37c6fe458465696abe304f0001482a41e0031af9dc00e93e3f184583fb3e1cbf76915d98633a08f519503c8c0b596386ba4ad713d9f1be37f, 0x271152779a22a40005203c15200c5bbde003a4b4c71f8c22c1fd9f0e5fbb48aecc319d047a8ca81e4607d0b596205ba4b7f22c230998386f9e30679f2e609823259c912480671e54ab1521e48c2708483e46d2900033b677, 0xc4852000003182b3cf7b48ad8255b4b15c7d7a9be9b1cd87cc0003c0062a4520b7e3e3968b7411ea32b4c04a7c2b5d307308c22c1fd9f0e5fbb48aecc31903c2e0c62312c40b74922c233a8489cf27986b14859f5b067c36, 0x235fa0e1acec54875357cc1beb8f8e5a2c3d46504a7c2b5e308b07f67c397eed22bb30c605c18cc39fb13607e27e6475a1832c71bb42cdc7cce01486fa6ff360957266c599dea3e600000f41ceda48a46771d4701ae379, 0x290000588a41520f00189ed300046bf41c359d8a90ea6af9837d692e3f184583fb3e1cbf769150b83d46330e7ec4d81f89f1cb45a6475a182700a437d6f38901ce6ecd86fdc99b1666256f51150002c4548a407800c4f698, 0x6a39188a8001480f05480316e0047a85c18cc3b8f8e5a2dd046540b963b300b61ae926304f676d3035f9804a4c0f856b9523e6455aa2cf3de255b49482a07d31ca826919b84f000152c39beaeaaf96ed169f4001152779a2, 0x834ff0f872f1ea1706374126c0fd043e6171321d814a1a2da16da5268ae4cd8c8ad046ea29938090083d6c6e0900005200316e2c454c53323dd47a85c18cc3b8841a7f87c3a08ca1a372d61048f65164f21e9a9212000348, 0x16b2c7069954c5d6f21749c91a91b8848c8ce4d7c975ca4970cf28420c1d4b90d3637cb6cc5dc0d428a5604800029001bb09146ebda4ac2e45c80046a2e45c8004d6a3e5caee0cf1978d8b90001622905480316fdd458710, 0x783469936a2c3072128420d773968a2b312b0351f300000c5c85314d5c4c88000782c4520a900790dbfe7c1d1dd458710834ff0f872f1ea1706374126c0fd043e6ddac39fb0b899102e33759e8b45bad75e19503c60a58, 0x90d0b442f41d1dd458710834ff0f872fdda6792e0751ea1706374126c0fd043e661cfd85c4c8817d67a2d16eb5d79d80c14b02d658a62c1bd25a28d36367cc4e638c8a6e9a7453111978cb8e6bb83c85105396434c000a4, 0x6ff9f233048685a212e0e8eea2c38841a7f87c397eed33dd6d7a1910ea3d42e0c6e824d81fa087cc2e26440beb3d168b75a19503dd80c14b12c531642e9234e451ba2e422142002004000588a907829001e436ff9f23375b, 0x1480f001f4900390dbfe7cc843a23375b4c5c43ba8b80a106ba0cb11602d4688f50b89628b3fc18c7c397eed090d0b443804b86797a6760ea644012db6b65bb49b8813169a4486a4952b2b88a2004000588031482a41e643, 0x96302d281811607c3978f50b831ba093607e821f36ed19503c5c5165e5cd93b3e1c84ba8688fa6fe09242025090149906776b9dcb126986f2260944441f833ec8d370a0872b00d30011a98f85000000cd876c958120000a9, 0x26c9d8650c67607c3a283f81ec3b9794a410fdb76be637e6ad3218127034cf28a80a6096384368dac6c7e21241b64c1a8d100029001cbd3603f067cacb2614c298001522dc1e0a4006dab3181fe21069fe775e93e1132138, 0x782901274902590869b80854e5480367d5805fa09181f828073000cf99d9af693ceedd5b3eac1a60001e0b11522dc5200300409306f496d598f2101ff08df788775170bca05c1ae6dd06588b016a345280f50b93228b3fc, 0x13e52b76be72303c8650b5049837a48a78a46043493804a120d81e595814c848480000f05b803e9314a426d9270795f0c708dad158d9f9424834ba8354b8bd034869000290018a73c92b0bb93d14e0001e081f0998c79000, 0xd25a60437309180d40003c16e290018a80a5e048c0fae824dba4c523022249c43f19f4dec8a1c2a20d6ca9ea06a000588a90782dc018a4e571860d3fc403b2b64c0bf027c3978f51cb5486374126c0fd043e661cfda643b0, 0x991e05fe6c9761d047a8b43e1d14650c607fcbca530edda1a5fb0530002905b8031520f0d7f2b8c3069fe201d95b2605f813e1cbc7a8e5aa431ba093607e821f33e72303cb3b824c1bd240082506a9412524dcc198f7d0f6, 0x60f30682431e6bf958e5aa502fc08f518cc39fb461834ff100ecad927c397eed7ce46264677e92120290a806a14e4524a637226ca86306a0005b8b10782a4018a4049d247d0f28a521b6cecbe56805338e581706a30eca, 0xeb4123b9674d3014c944b6972434010008d45c0298001480f0548b7f0246258f41e92d785069819fcc1305dc8a85402400007800c548d100409306b7f6fa63cd7f2b1cb02ea97811ea319755169620d41a8001622a4520b7, 0xd31d0475357cc197f7d00113da4b1e7726d4d9e40115380f7a320020480005883c15229001801c1a008120d11ccdfdbe83537e63c511a22746973b9afe5639605c1a8c230664516aa5e05fe3b0e823d4f815526cf9c4f83f, 0x18cc38243e1095831b9e0bc74d1031800606b5ec304800018400e93c4ed5305617c38da5d00ded30e5b519da6d7caf3b16d6e64a812035001a630d024c19a2b3065fdf40071b6926a8701beb79c48d701caadcd80900061a, 0xcf076ba6f2b9060649514e1aa31c571ca38668fa080f1ea444ad0e218d3582c09f20ec38ee880218fdaee6ed6361a40004100e73cf01e306a18400e2769da4c6f1e873ba61cb6a33b5cacc60b21ca5b4571a3255d047a8f4, 0x39e780f1b4e06a18def1e26fedaced60ce56278b692a06a000208636d201ce79e03c60d430801d2782f1d069c90e21ca676c8cdc83180008218db480739e780f18350c200749e276a8e8dceb52d31a4b0663272c79c45ea3, 0x1683447b0001499dc0089ed2605dbe6ac1a2000348a7d202d0000a402e29c000a4ef41a4003696a9d040500f1ea170710e50921346309f20e354638ae39470c2c30e218201fb6ed636572ee0630001040386100389daa693, 0xd5852dbae7c1ec00030801c4ed50b70f6c91949b8b690c791bbab85cec44f3c0656ea5c00004106a01c7b10d6f582f1d3440c20071380ec9194b523710c7a74539550018331d80e21a00030801c4fd2dbfb7dc19904319e1, 0xae024e398132e4bf5189932020a1a12f0002909792f0002dcec1970000f3aa9810019a7c0774653914b9000079500b800008201f13e0bc74d1322e5269cd35c8ea12aa0002083500e184008f6c178e9a210d2aa5c1c8e92, 0xd25ab1ba9702e4e2b246526e791f50b44724d3897f4101402c078f50b8460710103a83942498c09a3187d1d513e41c6385861c823af0807ecf988dee4ddac6e262922b81bc4763db26732ab21242d1c8470002e1dd5f19c4, 0x1dcf1df74723a0b23ba306a000208070c200713b5406a3db053692aa23bb9e3bc82085c8e47d18db9a2e4504200320f73c1989daa617d24ca5d06a5cb99dc10b010b20840004100e18400835c4ed507b60a6d25570bb7c, 0xcf2d2dbafaf1ec001c8e48746d4b2363668c35b05679cf4dd4470000438241a88e6f8dbb1de477220d400041c1384803e0bc7403b24652d48d49c66a7c46dbdc1e7611c00010e12c8b973520356f982da96a723849f3e035, 0x1e8319750fa26431c5709f88c16207b0e7603f08e080b107380daf45dd4d0938350002df6c9270002906791c0002907e0fc000105d3007c4f82f1d10d723920470f6c6da5752624c14dc72369d70add73b678f24238000d6, 0x6d24bd4163b6ea4989300061cdf575153a7a4bc00003aaa2380004174c084038356d2239be60cee78ec51e88504e45bef4bc8fa330b370c8cd1dc9e2470d9dcf0913e6dd040580f1ea1708c11417054c710102586312e04d, 0x2b87c82e0c661cfd8728ae00e2788c0a3c4f82c47593266f849b8dd7bc95d7314d3020000194d29a000208450020d7560a70141240784d0b02037695c1ea1706330e1ca2bba08f40166308a00713d89daae0b11cf856b9ef, 0xe820280580f1ea4604f114020124c604d1e816207880dda570f9126302695ba933cf1e3fcce4824c00376f73c77a21a4e8c4b867ad19a500000ccf19e00010400eac14e02cc67412280400504901e1342c0801ea3d207eed, 0x290969cf0001042280700389c10e36331cacb692a231d046b679c180d749e9224d8e9c464873adb350ea36946040003c148260943a01be498000450020841aeac24d8db060d66eb9e41a80008211400835d5801c518a7, 0x92538ad057215b242c0801ea68c632087ccae1d23e7c18631236ed2b835b3c92326f644b4010b262b8866123863548cb69d278e8ec648d44e2161b94ced919b91810003886b6796d9a8da56a739ee8e776464ded1aee1d8, 0xf3ad9e000000fa81d80001042280100e0d749e270438db06612330da79596d0924aba0918303d5c9337fc91a8b4c60a2e6e048ae8c302000208350438cc2280700389f1b198e565b4957411c441c728c713fd78c0930, 0x3c60002098106a1140082100f82c071006ab923526a33b5cacb692a13de670e61b6fc0840004114601c00e271ac661236791d0760f0775d30b23a0918740498c41793523887d60b196d56220cb00000c658cb0011a8658cb, 0x62e4fc9773ce0005203c1522dc019e3e3f184583fb3e1cbfa08f519503c72d162302307d11616b2c76637f02dd2499e17f1833dd06984c1cc3a859c9139e09015119c79a2a4b69a44e035212aa8794000a4eebde874674, 0x3cc3aa4488c130000588030782930d13613e0fe643b02940584c12874037f21b5eee59d02a2aa91b1ccf50540002c4018a407837c9b09f07f321d814aebcc3860ed0cf6150211fb8e0150000a959f4f516854b7c8002a000, 0xe5fd047a8ca81e4605acb1e92d61b477222c2306fc8919c79ace43619e338000b114800c5483cd300046ba60e619db1e6276a9d049b09f07e1738f8e5990ec0a575e1ea319870b07f646258f4937e7bc890a63c91b8bb8f2, 0x4c1cc0254897c2799679e73ac520a81380a82600b0000062c41e0a900389f1e3486aad538f8e599017258816e939db4c6921afcc13048d13033b23639210d45a8370d45975b38980000f0018a91489839871f8c22c1fd9f0, 0x13d83b0810612ada53bce0524254000a4079b982a60af19cab08098001b99aab48c218e7950540002900183c1522df0d1e56a878c4f71f8c22c1fd9f0e5e3d7a093607e170632087cc3968b11811832a05916963b300b749, 0x16200c5483cdcd839b4e1000a69dbff49e83c7e5885c2304d88b0e51f42304f83f12b323af698c4a419307306c51264487c4ab23c3e0001622905483c007c7e308b07f67c3978f5e824d81f85c18c821f309f1cb323af0c1, 0xcd089800000cca07c000104c084500201c1ae931960840b07ceea7847467804200000e27e82460a91260f80005203cc34dfcf1f412304587d08c24da600b6e6cbe261abe3c268185aa87c02c000f189e0f81f0000a4, 0x9a3d0630ae0b103d870807edbb46e95c34b64d8a0ce711a60253e15ae33c9b8df042003a5bde5047bdb48df0006312bae629a33c00688d1968d2e0ce001a23ba8697c61274c32e0ae1f1c415c115a316b99e5e8262da0cb, 0xe8394c8f84519c5006f80000633867000e11334670000072bc22800082d0b44e8800e007138211ac075a08682861ec73e7b1b00d40004100e11400e2706ba4cc0821ee78ec868cbe820280580f1ea1704f1140203942498c, 0x1d40000504901e1342c080dda02d2e19e5e86d0940003f22e41a821c86d0b4400e0141240784d0b02037685c1ca31dd87411c427cb680be979edef28207a8572f0ef6de6af529df6062c86fa5c33cbd2ba8ea000028728ae, 0x915a8e948270657222901e2700005b8320640005880304e09c0000a1ca2bba0ea4d47e49b596b39e4e09c0000072c89c000006288510000062244480004390da16880b8028728c7761d047109f1727e4750402501ec6f9ab, 0x13e3d0b6810229cd803801c4fd2f3dbde5040f5aa90842a7bf4165e356dbe7dea5064c0e949480000282480f09a160406ed0b83d46330e7ed90c6e8e518fd047a16d22802c51a575cd5e2b80891454909c65ec0c53db5ac7, 0x2c04e000021c86d0b4405c01439463bb0e823884f87b1ce37cd5e410803bc748df0002a5150d800010410e43685a200516d00e00713e632719eca403d1b0074a181d00010410e4301cd082e00a1ca31dd80f518cc3ba08e2, 0x2d679e9494300046005f4154c7609369827000020b42d100382e00a1ca31dd87411c427c7a8f40925b403801c4e08731e4306a3a80e8a63c83606f928e979edef28207a5d884215b91a0b2f0ef5c46ae94dcd270074000b7, 0x75a4a4000078293c6143000105a168801c0282480f09a160406ed0b839463bb0e823884f80b0020840381d3a85cdbfe47ca6a09b9a5c33cbd32f1912719e3c01286dda972e3032866ac0e800014394577411ea3d0b793d, 0x5e95d40e8000420040e952c8649da16880b8028728c7761d047109f0204539b1280806e03d9ab9f6298f20df2c000020b42d100388c0fa01412405f4100f89c109d43aa5cdbf938ca79e334928f66058a1e93290df0a9000, 0x740148290002dc9f0ea000105a168801c0282480f09a160406ed0b839463bb0e823884f8f518c5b48a00b00e0071382103a49ca964306a3a8b074bcf6f794103d42ab3f2f0ef6de6af52cef3bec0c590a63c837d2e19e, 0x15c075f0927685a20070c77603884f907ebc4306a96d02045005f3614798f3c74bcf6f794103d2ec449aaa15cbc3bdb79abd4b3ec590a63c83606fcc04b8678b30eabdb14cc9829109280148001622104200016200c14829, 0xa96868b000005208721f411ea3d0050e515c075f09270925b408114e6c28f319f93c93be7dc52693e640f647cbcb19b5dcdd4a2f4a90003ba29ad013e0000282480f09a160406ed0b83d46330e7ec087218dd06bd047a0e5, 0x2a25440000324048000342c86100b07b317f85dac386cea2fc006430819a4b06176b060752792d04e8cb0000c8797b0314fc2c6040064301695c0784d0b0028728c70924502e0a3210d510ae82cbd819b5c8ad4a09c5ed47, 0x14798c5fcfb9f514bcc93d03d978a7e06a8f228138bf000105a16880141240784d0b02037699e01697321a570b83d46330e7ec374b68e54943605fb7d5d55cc5f1fe5dd306ba193240547346e00a62fc000030a614c00003, 0x240547346e00a60780000a1ca354b6f410203888a7361473ee293551f807a6b4c12c0078000032c0580001d04d85800004104390c058294afd047a8f40143945701d7c249c0700f09a160638492da0408a05ce6c01c00e27, 0x5d492ab9ee03fc4f6b101e0002dc9d853000104a9342d100282480f09a160406ed33c02d2e021c860a52b85c1ea319873f61bbd047a0e515c075f092701c5b403801c4f98c5fc76504baab98be3fcbb80f24a1b0a32ba193, 0x7603884f810229cd810e430521000f1b80f66aca94fb1be2980f000082d0810e4305210005a570141240784d0b02037685c1ea319873f61bbd047a0e515c075f0e8801c31dd80e213f98d2e19e27c078299ab144689415a0, 0x2679772134a6d79e30e1e0246bb1bf61b2acd152e2f4b1007800041014394571181f5d047a8f401601c00e27042d080701d7c2078ea1d56fe4e334fb328785dc36936f85200e800e823d47a00a1ca2b80ebe124ed082e0c7, 0x6e6dfda463922cd537693607e821f330e7ec27e6475ee549ddb42db4a4a48f79b1666818f222aa936b0f4853000d51aaaa6003b9802e5fc1d840490f3e54d8fd9908c8c0a4006a4d463d42e0c661c46005f41146d547e352, 0x782a401b7f052d2334b42cf2359aaf1f8c22c1fd9f0e5fbb47af4126c0fc2e0c641102c728b5963b339b648d484a5b9ea31644d429e10003a4dbe6313d96b85f850a25690a31e4aca14c0046a3082fc000b114800c54e48, 0x14800f0d6770539e46b355c7990058610003a4c6bb7cd5805db0741e3fb307a8531cb5a4655167c205c0003c14800f3bb7fc358f1a4639053901aaf2a6d4007498d76f9ab00bf41e3fb307a8531cb5a4655167c22c0000a4, 0x1ac05c68805c1d841b4a82029dd45c2f2e832c42e1189904d88b0fa11827c1f895ebc35c831d96c71264787e02800001e5f00b1840fe48d484a7519bed26035be6ac02800001be378f18500ad3d9601006814f3c0340003c, 0xc77923526a303d82c9c757252dcf3c1df165e480b014d264cdbe11cd598c40bdae07e142809f20a666cf20d8a6c074000b72a014c000030a01400000317e0fc000a94ca05c000a91480f0018b1c34d51aaf49ceedfc14e79, 0xd10dfd41780cd239dca056c8fa95b701e000107ba8e8cf001c0f60bc85e640f000d49a8fba8e8cf04a5b59e3d26df053eac03c0002080700389c51821cc7cdba080a01603c7a918228040b684909a3d02c40f101bb40ee54, 0x6840780004104201c00e2703bdd5f185703c6bfb9e3b21a0d74408cc8f94c4ae7b7bcdbbd9ea51d215b2f01d0000f3c4095001dd4e20090fda4dc404ad302300039114fab03f00003bdd5f18570020847401ec91979a100e, 0x410f98638d51e85b5921112660d41d07152570a4d2792cd6f0f38b00002c438871000293b80350002dc9703300010410807146074d3ee600b8401981e6aa6e32164302ce2749b7cd5829fa09181f84cc0e800dcd8474464d, 0x101bb58df413a838883a087cc39463bb013e2b8860f481e04331b295259142d1ab6545e2cf16f398776ab56042c2fc000030b4168006146838d9a280a1ca729aa00b4b98308c1d5e827502480f09a160400f51c441c2e0c6, 0xc8e11cc896f27b2046fa12160000019771be00005a5ce823884f80f09a41c2e00a1ca31dd803337fe024d1ab2cc758f3f1b8ff3d0a08ca00007592001c180872137cd5805dbfe146a98282e0f518cc39fb00a09203c26858, 0xc8e11c5f80008207706021c84dff0a341c6cd530be0a68a0282480f09a160406ed33c02d2e1183abd04ea0e213e41c2e0e518eec0198ae1ea31992001cc601f130d754cdf17fb9ece9ab0580bf37fe00651ab71423724373, 0xb442c00034e6dd9746500008201c10e42e820770611824da60e11bc6ff851a0e366a985f053450141240784d0b02037699e016970ea9d41c427c8385c1ca31dd80331eac93319bf6b1270b3123903e006521284237db9991, 0xc18087211d46fe0282480f09a160406ed1ea3888385c18c821f330e7ec39463bb013e2b8860f481e46005b2400385003b414b867b1b354636d17050b024da49be0bf524329bb85ac8a7886297864c6adb996fcba774530b2, 0x6e67ab23c8108e7eeb988d001a205fe2654cdf33ceac1ace2b1b68b68a2fc0004103ac9000821c2983331807c842c3440bfc4ca99be679d58359c5636d16d1458000d10463a0926d30e0610e8beaed171b0bf000107a081d, 0x636d142d60ac2ea48df9ab6b0235530ca24d0b74c0773846004680016e6e465000082d600ee0c230754050e518e02d2b85c09203c268581003d7a08e220e319043e6525269bfeed12027dd8033648087c04d13ae23724180, 0x36dcb4d5b6ba099772f24a73b4344a1201ce0002080b16095c0504901e1342c080dda2407af411c441c2e0c6410f99873f61ca31dd809f15c4307a11803ac9000821c29833318076fe750ea8bf682970cf128c6c4f9f0b54, 0x1203d7a08e220e17063208021cd803e981283a4a8d0db404f4f256421a0005b9cd1d200020e0b01695c0504901e1342c0801ebd04711070b8319043e61ca31dd809febc354b6810e6c0840ee14c18c933191919429444645, 0x6fc5d82d10d00182c050e503b8d888821c287299204901e1342c080dda24005a5727da547af411c441c2e0c6410f986a8e721ae80c4030c2f371bf2aace239c0004100fa60869c221a0002080b4ae0282480f09a160406ed]
private def sub_c_0_10 : List Nat := [0x22c0000504901e1342c080dda24086b450b83d46330e7ecc6c05a571ca31fa08e213e2b88390c2303e82d0279341c423c410ea1d4000030ea1d40005c1ea319873f60141240784d0b020376b1b1ca31fa08e213e2b88390c, 0x72311b240716e25164d65df2420da718e9401d40003c10620c00041c7582c05a570b8028728c77603d46330e01e1342c7411c427c2496d021cd80ee0c64808731aff73c52dc2e486e3918d5d043c89286c53fb1466c5dca3, 0x297a6349381723898418000822371d60b0162c12b80a09203c26858101bb4480e515c31fa08e213e4607d0f51e81700eb240020870a60c00ed052e19e2518db4a93e7c2729a29111cf898bf95521a1d4deb7a22da4896132, 0x4b867b1b6950604470e37e935270388476b06448e8c8000d15c66331600005fb41c6cf79aa08d0001040eb240020870a60ccc601c5808dc178e83ae8810792345b45c6c35b3c8ec6d9e4bdd39d191a4b19b8c0ea00192001, 0x61cfd8728c723002d92001c29a63490c812620dc8e88160d052e49ac6ccb4868b0000708de60ccf048c8c80a09203c26858101bb47af411c441c2e0c6410f984f8e518fd788c0fa2da02d92001c2992032b75161a2f29341, 0xc902c000041c7582c0ee0c0eb9e09191901439405821c2998c038b0711921b639dd47975a5636d2ad1488e8b19097058000014394639180b9d05d06173e2df838c9a190003066782464640504901e1342c080dda1707a8c6, 0x9c485ac4500e8000588740e8003066782326f32a394c938f30a354688297229b66941641837e45f2732335811a0002081d64800410e14c1998c0387511b908580750001d73c01d64800410e14c198e858626d55ab032b91, 0xd4635bc6e3629e1d0001c2379951c8f4123ee508c093c938f00504901e1342c0801ea3888385c18c821f309f1ca31faf0fa1e85b405e14c199e08c92311b8db0963348cd29d22b8261224db01a0741d1d136fb8913f23616, 0xd24e4749974e9b9e33ce691ada541808b1ce000520037e22c00003ce3824c000032fc234000b714800cc187500000c020040001040eb240020870a60c00e02824875c7994f24e542e782ca5883d31a4b44b91d261d1b5868, 0x1ce000450905cc4588ee3626e5116411f25c0000191f23e00391bee5e4f0f89eaf51ecad735b023e0019fb546361686dc1061e474000031b636c000032c44580004104394f2a394c781d09501d64800706007c1652c41e98, 0x35babb41cf39234419927c001bfe7854dd374c3a0c2ed51a46362fad049d8000062939b9350001043a775388fe4248040121d446be30ae228498b065c4a80eb240020870a60c00f8f329e541cedfc9767854ce23a6e98, 0x620bb46d8db000dfdf1857114af94ac110b4c3e08124000105bfe366a985c023a0d31a48920e96f85071906a2ae4f4d991d28c541719ea401daa7c11d00000e5c95000000e6914600000c3506a00000e5b14100029092124, 0x920103a88d0ae228498b067f8d98d8db0d471dbf92e1f24771337cd5865daa77d8223555f16ae510420909f598bb787d19336677189242825485612400143a88a552a400020920285578920006a8dfc49be30ae22892412, 0x38530637f2764b89f6366a8c6c7c91dc4cdf3561971b61a892310192c3e0909f20f040b62be52bd78e570c06a5547be312a4480d159d2de928eed94240000209412a42b0a9000153dacaa80014832464800082f8d971c4, 0xc2daa9c1f4dd3007400120eeaf8c2b92a6480070a60cc6da55a293b2af9e30e0a56fc6d82b65e0cadd7550f8e9a3e00003cf0e55c00688d1620c9d800083dd5f1b2e388fe4248040121d44685711424c5833f38e4d495324, 0xeea2e0a6153e823d42e1182f6174572461e8318c5be161cbb01d57c042000036270020180004100e0840eb24c1985000874eea4a9f184965c15c450e724182f1d6421f0359a0937288b233ce8827647c41b45ad5921bf065, 0x37f9e08cb4534e077a080a01603c7a85c23048c710e50921347a0c61f427c638ae222161873b0101bb52e19e93418c38847cc63cac41912f70fd761ab7c3158650710015a8ab37e0e80033c636df4d073056a058dfb0f818, 0x2b81f05861c67ec6dbf6386d21c608df61aab320807100024df1857114c4187c12820af939ddc0e2000d3e78c7582c0e8216a825c3a071eeaf8c2481865c15c4c66333c2296b95c0f8bd2da021000d5305e3a0e8d070e37e, 0xe1246240aa1f0000520d21a4000690b9ae43480000a09203c26858101bb42e0f518cc39fb74102002f1d60b68818cc615cc71685968e7000d50d3e7803bdd4953e30927100c32e0ae01046bf90139833188a1261d77d2d7, 0x2460407296d0921347a0c615c7288885881ec38403f6ddac6c73e631e5924bdb4e22e2c82c8d27c26a8654560e2003769dfcf0464d3e3ac1607581aec1a43e0b45a11451587513ba6f6c0e603b908348000b72b04ec0043e, 0x1ca2b8086facc0074bd91805869f3c63ac164649185d31645df083a0e0dbebe4915d95a8552590e85a05cc481a40005c9ddad82e400041b43654a8874000084d3e78c7582c0eb546881d04b9190e3d040500b01e3d42e118, 0xcc0074bd918e6c0b0d3e78c7582da56a31a587c4bb7e2ecdbd66b46ad5a9b1c89931d260d599a8b0592df958064f84225048b93bcb30703f35063c15d1a40005b9b22b00002080a09203c268581003d42e0c661dd047a40f, 0x1ba174c5be1075338690000141240784d0b02037685c1ea319873f6e8238883a0834f9e30581d2465986e897ac8b34fcd6c2ba00038e360141240784d0b0203769370b839463bb015dd047109f1ea3187a00b48c5b4086fa, 0x59047c3880003b9e0d38210e38db7d6601a5dd5f18180af87ccc649694dbf51ea61fc0840001d0e38db7d660058084d3e78c17d040500b01e3d42e1182f60407284948c1347a0c615c161870807edbb49b8d2c92570aeda1, 0x20a6a8161c40920103a88d11424c5832e63782c38e955cc2408b11f3940720830fefb0441b2be2d50484f8f4e1e677c4c5d2aaa1ab6ce11500d8000031620d81b0003a00d81b0000062c40e01c000f8c2b88a65c124a2137, 0xae711fc8930080243a88d1142c09737e67eb98e393503a01c161aa20a0d96603b82035608be562034864c1213e5b3af70c1ef0fd6e52337b867450ebd300d8000126bd8e9c4344cd83ac000031623ac690007c615ce381d, 0x841b00a09203c26858101bb44805c1ea319873f601695fa0810c7582c0e83b2f76859195cdcd839a210dc700ec0002106c02d2be60cbfbe873e3607600010836cbf98cf083600010705821eea1c74ae36254125f1b2e, 0xc33a2875e9823e0001393b9231ffe691622c000549e922c002d856d04e4ee48fcd1a44140013d6890a4cdd3704e4ee4243ef9a3485dc9ab1011c2380027ad101d2c185266e9b8272772121f7cd1a42eec40e70002a7a98d2, 0x14127a08f51e903c0e82101e1342c080dda2400800b4ae0ef3197bb4261c8c0f21c427c8385c1ca31dd803318cc39fb0ae2185b79b63ac1601f73636d2ad1086b1b3944468fe383574109e8e708e1c082ae67c24582d1bd, 0xdda242d091f1454109e9511ea3d2079872303c87109f20e170728c77600cc6330e7ec2b8862082db8eb05b4421ac6ce51111ce11c38105288459730740b4f84f51bdad1864758330007329b827277247e68d228800020836, 0xddaf984803bcc63c8bdda123e5445150427a0cf1b0d626e91b3c8683341d09d9eaa6f77ab41f608eaaab6c42c598585dc5e710df90368b04200054a3208e0002082106dcd805a57e820400e83bcc65ec0504901e1342c080, 0xd11a2d06193a9a0ec0005c1ea319873f60141240784d0b0200728c7761d0408736b43410bc036001b98c624699cb20198000838e80e82106dcdba080a01603c7a85c230388080e52da1252b84d18c27c838c70b0823af080, 0x1c441d04010e6c598385a464a60ab25092741c0000a94a61c0000410141240784d0b0203768e515dd047a8f42da02c03821ced9f32163a03b8db736fa26e918c615ccc00b019be10ba6ab0ce1f334e201b66e396599a0d41, 0xe80003513b37416838000c7582da200a09203c26858101bb42e0f518cc39fb7411c441d040102b818f1c64569cd3753870b420d99293ab495943a0360002a4f70740001707a8c661cfd80504901e1342c0801ca31dd8741, 0x81e5b408118e6c01c10e76cf99081b1a7cbf47db4e38c8b929a734dd4e1c0119232cc2a30c98828c504a102300008e820230000741663ac167709e07430f2f0870232170ea6102e0460026a8f804608c005a1a6cc9487565, 0xc6da540c344a3f86745369740e20e00abc8b928f434ed4e9247f02e0000872101d01608cc617bcbe08c00041c160287283b2227282e0f518cc39fb04901e1342c080ddac6f1d3446a831dd87411c427c57107219d79040f4, 0x838eb0580704390b3e676047dd5f184965c15c4502e0025703e1985af8db4ab440761c026062d55a2f4869fe9fa1c4c19e5e96d0108003b4d388b87000186435b8807600020823eea01c10e76cf990b1d60b03bb9802e5f, 0x7119b1a2aad68954cf091373bd040580f1ea170318b82a7e4b508103181347a0c618e7284c98e69c16207b0e5d5260403f6b04088176ed6367e69b5933980ec0003c0b60b8000b10060881100008207403b7f54c70011800, 0x15c68c9515ad92ec39b7411ea18c2c0e20203d06363837e2004fb0ed19bb5fb15c0b79b9c51d3d44316d1b4e7165f353646a102c8d70487c216c0004100e01aa9d440b60002080700c085aa01dc32701d06246f3d2dbe801, 0xd24d5dbce246b80e73634555b54dcdf4fcb208c0004100e01810b5403b864e074b6fa005d06246f3ab01de476e0e742d94c01644c09ea23b4d3b5301300010723b9d00e019aa3a0c480040ef2b0ae6307296d29c124850c7, 0x6370484f9078203e46dabe52bd78e51789b25487703b0b60ec0000396816c000b73820ec000410479e0038066a80840ee190267034c37d6af8df1eb810c79b0f0aad0260002080700cd500082103a08f0c9c06fbd2c09e98, 0x13e41c6a8c715c7282c30e411d78863b0100fdb76be6636571494d90b48183a0ee2f164c2d8d22f968c1d800149b4c3a00000cd15be6ac6fed53ba92a7c6124e232e0ae010469357f2024450932481d4cb8b062032587b3f, 0x3ad5011e78026a69bfe0a6d38f41d9e12264340789009bbb42c0800260002080700cd50108136ff829b48010460754d63d381899be329c8ad173c8d66cb8c31be78ce80efa080a01603c7a85c1c4040ea0e5092630268c6, 0x33091b3072b0ae630160e52da5382490a18e2b8d192a2b5b27a08f5230160710101e83187d08013e41d046ed7cdd78ae137b260cdf085d3558670fe8a334df549112d30701d01882f2b3626dbf08404c0004100201c03021, 0x92918268f418c3e8bc89f20e31c2c208ebc200893e689aa48210850460682999a3440ee310230002dcd303b00010403806dda4de0781d6c035b3cdbf3ec2d966d41b26874c3d459aa9f81180008201c0302103a04f1b6fa, 0x7c6cb8e20490081d44685711424c5833f26adf46ac117cac4064c1213e5b14975ee180ec8903b000291f003b0001070c80702798f45698740074030216fa70000e901ad9e41674101402c078f50b8460bd8e20206207296d, 0x8204f3180100e0181081dc6c35b3c823030a9bbab57e824634c12604600020e3602798c038060438670fe8ad30e8011f75254f8c249c40ae01046bf9012228498751600ee0830fefb0455f16a82427d8170f99674811800, 0x10a00020f411c427c08013cc6074bd80be6c0040380604208daa29ac33a2b4c6906c00edd0624381d2dbe82c35416f1e67468a6ff3638834191f4437073a97062d086c27272305b000daca7ea32c816c0065dd44e741d800, 0xb6f8442e3cca654c6eb6b29ee2044ea373a264c766ca91261c191b9e19c4d5d0908a560a00c419c16c000411ea1706330e01601c0334e6a8e831201d380df5a29bfcd8e2323b7073a31753361164c0f232f9b1874d2e688, 0xd4c04c0004100e0180eb6b29fa8c7f0ab000104038060460040981dcc6085aa29ac33a2b4c6906c00eda71c0741891bcf4b6fa0b39b74101403c7a85c2f6388080e50921347a0c613e41c638ae0b0c397575e760201fb6ed, 0x391a21c4a9ad45867450150b600020813dcd8d80380668af8c2be5f03ad3b42ea639015b440230001040380604207400813cc608daa29ac33a28e0698d20df7a5b60076d382df757c615c55e3c68b9b1c41c8c8fa21ce856, 0xcbe01c0302103a3f85b647d4ed11a764518800020be30ae04f73636cbe01c0302103b8f1a285b1fda8c5b65d69c15b40e8b39016c00373c33a29cee9816c00020813dcd8d80380668b8434ad1fcbe0141081d047975a6e85, 0x534061c487fd0e7201180008208c09ee6c21a568f85b6d23131b65f00e0180eb45689a1f461c819c00020813dcd8434ad1f0b6da462049c6d97c0280700c0840eb4e0479175334437da314d1c8cdc08c00041027b9b1b610, 0x6200001ef80fe00020813dcd8434ad1fc6d97c029a700e0181081deeaf8d970230b62adba37d6ff8674569806e055b483b0460001e5f90b600020813dcd8434ad1fcbe014038060420742db6918808c6764ac70df4e0619, 0x9a160406ed0b83d46330e7ecc6fa08e220e821f30e518e27c5710cc20444e50d5cbe074bd918017a568f82c00a69c10a9a6fe754998353b21fc709c052589b1c4926cad12f2647062d345b073945a99050310002c401831, 0x1041180a09203c26858101bb409ee6c21a568fe36cbe014d380700c0840e8906e84354d619d15a601b8156d20ec1a80008204f73610d2b97c0380604207418e19d147001bb7d06200020813dcd8d8038060460282480f, 0xe01809ee6c6c0c41ab4ec21a568fe5f0420770ce8a06e7034c0b66fb91da2388cd80d40004106a08c05813dcd8434ad1fc6d97c0280700c0840eb69c79975a2b4d16da141ba9a1dae241a800c33a29ae015c49a81b0837, 0x205ec8a02c14601c79b7f3a87573c4844ae5980b014267828a191c3e4da4d588f03661ca88df3370b5095580d40840004100e0180e82102669f73005cbf8431b695a3e08c058316d20d54d374c78d15c4e8b1da04c00041, 0x29c5682c080dda3d7a08e220e170632087ccc39fb0b818e5b79b14c4ec5c45710c1aa01c033decf7d2c9ba9238177f3b8dd0460002081303a07fba80fe20538ad058101d047a8f481e5b79b14c4ec5c42e0b818eec08c0fa, 0x17031dd816de6c9d8b89ab32c66ccd3691ebd047110718c8207a40f02046003b57380d734c6243e2de5b091c3e40329b85043d58006000082da40981d00f9dfb963c380d700a802c49aadb08150001040981d03fdd407f10, 0x3340842c080dda2b87af411c441c860f481e4607d0d514601c0aa571212101380cd26d81b2eacc484b04335888d9d48e37dbbe0300004104223c0a81303a07fba9141465ec1614c4af2101380fe20538ad058101bb44805c, 0x1e5313b1713566681180ce8238883f5e1aa28c03e774af210138156fb9d5ac6246cadef4981500185c0ab582259d40a800149e740a80008223c0081303a07fba9142f60b38816d0b82e063bb029c56b9b00f2989d8b89ab, 0x14601dabe987407c40a8000820840981d03fc40b694e2b5dd79b00f2989d8b885c17031dd817b228463a082c14601cd599a0460307e0156aed734c1f1018000208210260740ff752285ec167102da1705c0c7760538ad736, 0x1fc40a715a0b02037697b2285b4a602c14601f3be934ae241b0484b2ba4013847bbc0d400041a3e04c0e81feea03f8814e2b4160406ed2303eba08e22f6530160a300f0fc0ae774ae240448310001040981d03fdd48c741, 0xe823888385c18c821f330e7ec2e06396de6c5313b17115c4307a40f7c20406a97b22801c0300ca3f82800b7de96ba8188fc2387c80db232a214c1ab57d31a41d0360bc40ed5561610ad3b1e6a56d6030000410260740ff75, 0x1003d47a40f23806c9c8533e42885c0ae7c201c0305c18cb3cd48b96a9bb58737d5d44bebe0312df9d0e59b006e00001831062002350310620006a0a8a7b84cc67a1062000208210260740ff7501fc40a715a0b0203768f5, 0x1fc40a62767c20182e0c659ed50a715a0b0203768e220e821f330e1aa450b6e16af80c5551cb9d20c4001181f5d04710f50842f2268470001040981d03fc40b694e2b5dd79b00f2989d8b8f411c441daa88f020450bd858, 0x18cb3c8a40f2386a41d96d29c568b88e220e040bd85810006c9c8533e42885c9182f2621d02087cc31faf03708e0c580850062000571125246c0b78500001040eb5700fa61d067202607fbaf41310d54478f51e82e057736, 0x2b4160406ed1c441d043e661cfd86396d2e3d7a07bb00205ec8a11c3e406c5c9a914414c18e7be9644949047b60374bc16f062000208136aa23c0081d00ed5f48360d3007fbaf411ea3d05c0aee6c03f8814c4ecf840305c, 0x620dc2993986feb9092aa86a0ee21cdb05e0bc001022022e81d80008204c0e81feea0b0519968566881b80008204c0e81feea46003b57d305e7a0988740031aa88f1ea3d05c0aee6c03f8814c4ecf840305c18cb3c1094e, 0x32c1541500018fd98a3c8f8aaae029cdb06200020813018d544780103a07fbaf411ea3d05c0aee6c03f8814c4ecf84038060b831967b5429c5682c0801c441d043e618e5b4b8f5e760529871142300b051b57d31a40c4179, 0xebcc388a02c1460a8560c01fb5f8928312730e21aa0d0540002088f0260740ff75e820408a73605828ccb5003440c4000410260740ff7501fc40a715a0b02007af411c441c2e0c6410f988a16d1700b051c430540c61c19b, 0x23028c03806042031aab5411e00417e936c0373486ac2584c81511c3e406ca88532720d73db7791f1d7b300c00010409b5511e0740ff75e823d47a0b815dcd807f102989d9f080700c170632cf6a8388838c72da538ad171, 0x1fc40a715a0b02037697b05828c5c0c722803242b1b394d53a08f481e0408c14c3e44cc0a823cee3752bd910360002081303a07fba80fe20538ad0581005b79b14c4ec5c7a08e220e1705c0c77605287a8f481e040bd914, 0x2b854451021380df4dfe38ca646cc90450420002081303a07fba85c1ea319873f600e01807f1029c5682c080dda5ec160a317031c8a00c90ac6ce5354d26d835637c0460d41080008204c0e81feea1707a8c661cfd803806, 0xcee1986ea575cc434dfd82c92b740600003604c0e81feea0b0518211446580d8000820040380603a04c0ff752f60b0518b818e4502e00c90ad5007f1029c5682c080ddbd04711072dbcd8a62762e3d787a8f481eec057187, 0x3a07fbaf411f80548c0fa1c428c03e936c0d975612c2651180d80008204c0e81feea03f8814e2b4160406ed0b83d46330e7edd047a0b815dcd8a62767c231cbd9142300b05180700c03242b5403669f73610a3e3f099815, 0x7060540004102628c0e80705807fbaf412303887d00cc16d547e0150420074981b6c10ff56023264e9a2300c000290818230001040980cc16d540e81feebd047e01500e69c02d1f036479ba0f3cee0840004102603305b55, 0xfa06c0004101997c00807d2604c51e0bc7e0540df412303f0108150003e87112c264e9a2302100010406663cbe04c03f751d19dea11e10360002080cc7e04c0763acbe0073180700da4b560a76ea02c4f18c6fc0db0b66c, 0x3d80a80004101997c00807d279837d66302628c0ee0a02af7868b7d6fe78489953e8202c078f50b84608a010170388c604d1e83187d0ae0b103d872ea100fdb7695c1ba7c867889042f861feac24e65c0d8178aa08c0003c, 0x6c16207b0ed59214403f66ea0bb768ddb4208c000410199837d65f00201f4981d046d971866302628def0d13c244fa080b01e3d48a010170630268f415c16207880dda570481f219e085f0eac05449ccb9708aa0a8000a9, 0x1d18733b9e102a0002080ccc1beb31e5f02601c1563f02b87011f753c23a33b82300010406660df40a80ae1cc7f82f318236d397c00807d2604c5180603bd040500b01e3d42e11413c0407e0e50926312b84d1e8318108c7, 0x3e208c0004103a054e037f6fa033306fa7bd98f2f81300e01a8a0693c39b34c66e7266fda2b69c2d919c1b70c8e08c000410199837d663cbe04c03823230055ef0d13c205400041046463ba80ccc1beb31e5f02601f1f815, 0x9a319bf15318e0d82c30e914201fb119dda5706eda10540002081d02a70006660df598f2f81314601def37f047d040500b01e3d42e118228278080e5092630268f418c2b82c40f61c201fb6ed2b8374f90cf7c212b4c3a0, 0xeea2d1f18491d0401970570f8768ae08a854b5c1766e33cbd04c5b401c0000980c0478fc157751d00740a9c0cc797cf0b7ecf60b80004101808f1f81d02a70331e5f02628c03806e820280580f1ea1708a09e0203942498c, 0x2403331ea4f51969b4b6ecb00a80004101997f31f757c615c452d765c5702487c03a04c0735502400403814a282d00b66e02b0a8ed6a2d481832d0230006797a098b680540004101997c00e6302601c0a823c1603b1f82a, 0x540002080700c039aa00ccbe007306facc604fbabe3092cb82b87c2b82296b8233c39e30d8e85ac0541502ed0ed08466500460002080700c039aa00ccc1beb2fe630467870df757c615c099da6dfa941700003a04c07355, 0x18e0332fe63016630099140b801c0300e6a828c111c390a0b8000410463d42e0c661c028728aee823d00665fcc602cc6013228038038066d20a9f0ad73de0a800023e823884f81002645005f3601cd540665f03a49cd75e6, 0x27fb80f50ac86e0c7499480366a09642c00e0001e0790620002082e0540332fe630460282480f09a160406ed2b81707a8c661cfd8728c7e823884f90715c4306a81300e2780e80e6aa049beb2d2ed79c1780008208c050e5, 0x199832fe63df4004073556a804811f36e820280580f1ea1708c11413c040710e5092630268f418c27c838d518e2b82c40f61c430406ed2b87c81502e05f86ca989019f229f082708449ef3d7cb66226f31f83f268a1ad3b, 0x24d54098000838f3babe338815c049c701d90cd781f701a221539590029c09eac01c0005b8a4079e1809800083dd71e0e8cf99000f80c12ce032468868403800007eea3a33e37f3c60501c2800180002080703a018098a3, 0x12da2324342046000038413a8dff768a3500330a191c03a1d92fd9c03a0000b0d703a0002080700203b1e064c86da80981bc14df4c7e77048d780d80000e1071e001c8604db500e0c8d51a46396fa9dcc78d704806c000e6, 0x20e821f330e1ca4508c0a36aad51679efc3a92a44979097a4ebf375054370150001480f3d882a0001040381b0020380504901e1342c080e823d47a40f2303e88a0100178f03237f3aa075a46396d408c0b01403a00020b80, 0xd560a800002c7800800041cf028c32001c7839b218e805ddd4caf412318747e18a10f9db49ba03e20bc0003c8cc0b80004100e004070f50b83196db6803b9d83200bc7804cca81bcf848cf01190141240784d0b0203a08e2, 0x1071e00103a04c3202a004d20846460040002082a03b9d83200101c02f1e01332b9f00d9181f5d04710a3c140bc010dc6eb19349e312f2e80c40fc8880080004100e0773b01bc78191b435b37e0a94002fc485b801376, 0xc7803ba080a0163d42e118228394b68491e83198701b03b9f0099193c048c0125f314e017e489c31a22151750f0d09cab8468a64cc5e48afc29b522c2cb7a9c6c3a305f72d6d8020002901e02a05e0005093625a26e2582a, 0x98a03130d3d54de86864833218b4466d02a0300004100ecfc32002c6cc6daa093008005bfbde1f2a008e8d701800020801004d58070130180080004100e039ab677ab9dcf1d8cb02600020b5613c0380004100e28c32001, 0x143946385c15c3d7a08e220e27c860c661cf406a96dc4c5ff5537a6b6342ee6480452483d1ba1382200700008201dab0020c8007ba92a7c6124e232e0ae0104687c7f2024ae1c7114660498755af8d8583540199f33b070, 0x13e4306330e7ec355aa1ca6377700d8000065e80e80007800dee01b0001040380201802cc600a09203c26858101bb4ae67c002d5869e760c8d502e0f518cc39fb31b0c6394e500ef58131a71b60902c80980000ea0091919, 0x1aa3d00598c2da0439b0020c8d518d863394a00073a0c485b86f36c73a04f51ea77c2d2857b4e37b9172c3451119b40db446c82ce7f01d33604c000b70060f00e81d0011a87f81d0003946381b346074b692a1ebd0471107, 0xc80073e0d3cec464918134ef8db0913748c419acd91c585a0bc17974062218c4d28468a1e42d3fa0fa798130001040380ccf848c8cb56cec0046980a09203c26858101bb4ae0e518e170570f5e823888389f218319873f6, 0x13e4306a8f42da02f1b6fa1ac4dd23033eaf9833cbe11f648c65612c91ed044368586682ee639d18d200e80008201c0600a09203c26858101bb4ae7411c441c728c713fd782e0f518cc39fb3d01e903c8c0fa016631ab002, 0xdda57009b7f03ad5031a80c1585f496981aeda96db7c3846f06f7576e6e5b193ded4fa8da70b2091619f0adf5ec7469786a3675c299a5509d16c0600000e460eaf413a8dfc0504901e1342c080dda3946385c15c3d471107, 0xc64f8f8877517053ba080f1ea1708c1111aa728ad0e20263d0630a00b041e6b208074201f327fb8830d85cde03a00052109026000038416ac00832001019d040500b01e3d42e1181c43942498c09a3d06330e13e2b82c080, 0x18f2601b00000fa875136706a00003b6a3818e5a4031000104038020c8005ab00cc19865b50d36bc0934c775d14f8c24e6065c15c3e6fa2b822b1b01d5aed5035e0a073f2f1200c001a55b560f0038db4c627d24d5db3f7e, 0x1e3d42e01018e2b92f95a1c404c7a3b00b027c401badda1d89b95b7c26a8d016fcce0dc545a90760000185206e00003e19062da9aa34822b8db0fe46df4df5b6e600240b1a7ea1d4e0d5b38991fd8cfba8b86c4170bd98e, 0x18c16083cd6100821423e608e00003be3391df82280000e1040080cc861931e002c320c5be8d3076f8c24b2e0ae1783b08a5f85241d80000e1077d6600198f000e430c800b0c8316fa34dc0688cf8d7b88775170530a7741, 0x29dd04078f50b8460889d31aa31ce5645a0a5687101318c1326b495760d39a6e460b027c839e4d42e1c4014a4111edb3e247cc8850627fa8a0ec0003c102130000076a8dab88775170444a774101e3d42e0d539456871013, 0xc32d79b535468b829be9bfcd813b127cb6f211f493e3701dfb441c809c00003e196bcda9c36466e0e6c1ab9cd31a281c84e000104038010c80080663cc860db0c8316d4df469812701a201de3668ba2c48845e21dd45c047, 0x8a667446810acdb32f0450001073e0360198f001001c91a2db63800ada9f4fe7673baa82280000ef8db560a6ff9f009018efc0ec000070820331e0020c8007218360766ff0fb4509d9b06981270011f4404506c00020807, 0x37f914cc84e69cca5b704304d979be6a7ba3e34130000780981300007810c218001480f2b304e0001041b0646a80ec2480a388025f18570198f1a28020039f022b4e14b97b0c36cd4fa7dceeaa08a0033e1c706c0331e1b6, 0xcbcdf353b25c4cdb0c7386cd2244e9c4cb580dc1b8001483681b80008201c0663c0c8d15aa036004005f181909271197057008234053f901271c450930ea2c19fb1b076115bf93e1b6483053de0d40ddc005e5f8da129688, 0x3d610ecc19b0d53f82180000610c218008d5f0c2180069c2972f6186d9a9f4fb9dd540ec000070b83d46330e7edbb58df411c441d043e618e2b84f90c2303e8083456a8dfcea1d5c1585db425237f91561a9269cca5b705a, 0xb020376b1be8238883a087cc2e06389febc3d2079ca1aa5300663c68ad501b0020020df3e1952460ef22b68a8ca103a0431b98c9ba8370001070e8b818fdd42e0ae1ebd047110713e43007f1029c5682c0801aa0439b14c, 0xb84606a8c72b43886305813e41c4075e410f981bb6a0261330537fcf804891847e5b91421b4e69a0d41300016e2a41e043086001b8bb04c4db32ca2a2a924a2b1ba086000208070c809bba85c1ea319873f601fc40a715a, 0x860000384106c008136361ad9e48c80cc78191a0e88df59800082c03034fba8b829897fa08f50b81749197b15c9187a0c661cf843d2fc591a2ebf38406e0002080706c0331e064002d51a2826e21dd45c16d29dd04078f5, 0xdcd47f4a80c00001c208640040331e03604d8db7d0d6cc19e41bb7feae1140c0fb00400003e12cbcda08ae0a08a000208070198f03200204d8d9a0e881ad9e41b037c24654e384333392345b936d18e72337106e0001e6cb, 0x6d8479560f6fea0b240960280580b00000fcab7360f01997c160126fe0d9aa63603fdd7a09181c404cea0fa3ab1241b00000e1079500c02597c0280604ddd40f931c698d5be03600001ba091804c0980003c14858413000, 0xeea2e0a614ee8203c7a85c2304506a8c715c568710c661cec02c09f20efd84014a21882376be650878091acf06e114bcc8d3d51cccdc530d46e8ace39bcfecd9184e001ab349b7508a00020a5f5f95f81b80000e104016e6, 0x1052f8765f95d82900000e0580172adcd83f1b6216a813800007005cab7360f0180141b61102d9f30c0e8c401384905002c0000101ecc4015b1b89c78140000070820db3172adcd83daa359c46d893b919c2228cd3f10]
private def sub_c_0_11 : List Nat := [0x6999d5c4625722d8b5005500001c0166202d90c2772adcd83c063596b58634c0140d20902980000e00b9500c02405b7360fcbe0140ff10eea2e0a614ee6dd04078f515c764ad2761e8161f0880611bb43f852028d7812052, 0xbd4268c9d8c0a40000384102d90c0172adcd83daa0610aa148000070821380b002e55b9b07852c8614029e236a81842a850000079c0662dcd847069346b4da5aae10c401571de4812c15400355684d1d4168c42b919bfb7d, 0xdcd83c06643ee78ef3101e0a6a09a3a15c8d95c29623c2cd89b6e34c4bab1a8ea2d42034538b8299d04078f50b84608a0d518e2b8e188e1c41347a0c661cf844f9070b0b3d833f62182001beedcee1b99197933c9717a48d, 0x4ecf842e0c661c4502872adcd83c0660e6b588c1bb6259f8d01200000e1040a002e540302901209db9b07e0dc7863c2a37d04800003802cbe1382901feebca80601202db9b078146bc0900a00000e1042804e1460580172a, 0xe0dc29002e54030286e6c1e091aa6346ce139a834cd400300000708200b9500c0a1b9b078246a98d00a0520241380b3626ef8e231b8c7019bb4634206e0000382402800b2f84e0a407fbaf411ea3d05c0ae299cdb8800f, 0xde5a45d76f5dec03788775170bca05f36e83d09328c19915492ff4826c2d6a03c294227dd9077ebc0a88300d000d41a66a00280000100134e015ba00c00001c20802dcdcab0781609c0501200cc8cd1da1e6e2eae0001000, 0x259b34890404d9c43481600000820807d48d43d46a372b92753b5634e0344e82ceebd048c01305e034000a916200c029a76e9b9b0881e7019249a355c21989b4b5a595bb37765fc779204b6a46a186351fbaf25a1378b9d, 0x6d0da9aa816d4885751b42ee6e552965412da9dc2618d22e7412000004107506a2c903bdccb9568590748c2a701a31c46186fe5cf348e802c0000a016c8c0500004100401f55b5400cd55a3b432eae0006a49d0b921b7b99, 0xc68d9c00e4800200020b540280040335001b919c03432ea0040000700410403355e54da800b56c68d90b1b80d110a9a177372b92352350d3ba9dba970cf05144e80100001daa006028091a3b434a405000007083ca9ab001, 0x6d4da1ab01601a00020e88701a8f4239502800006007082009a1688701a31a487e723d040500b1eb897560e511c3d1400ae7c2df8ede78cf6dd406800018105aab5402801b1a001684e474468c7000040000c00e051aab54, 0xc93a1350833c620fe808320484ac61122d4a54013142b200abb702400000e6a02a001c1f570ad04c00001cbb0480000134e29fa97a5e1d694058000a41c805000007082031a1688701a31a4b9401a053526a0d44e8b2372a, 0x1a019a168c728093526a3d09a09a536b6e58701200000e1040600101a019a168c1181707a8c661cfd80504901e1342c080ddac6fa08e220e3946389febc3d2078ae22804005f36692315c8948c4bab1f0a8002f6780a016, 0x9a2b42d11a9340b4ed4e099bf1bfcd00cbba9571d19ec1300000eda1d1f4101403c7a85c1c473c7284909a3184f9071aa31c2c75e410200833e6564a127283200001f526a76a4625411296dcda9b464104c00001001, 0xa3f82b2338fc48139bff4b1e055f128636cf9781f800004d040961dcbc55c3184e000009bf36e3120fc0000200cd05a2e5e0c20df1c37ec3855c8980f21a13448058dda2001b80000e009b4063c15dd4abb7ecf19ec74037, 0x1800451b42d10034030246820986283f69c53f52e78c38159bf016e579ec7296d6ea4ab567412304441080d0000080600700c099a2b42d100ddb536706b82b4903f6fcd7b22e6808ad673a83f00000803b4d7420fcdfb68, 0x25d2dbf84e00ce5752b99c68de73a89d3b7891d07751705339b7411ea0408a0ae4be3887a09f7c249ce8d0009c00001007018314a7b67cf19ef5637509c000038a3048f8c0ff7e07e00003f75171d048c11114009000002, 0xc14800041005a9351b7f252259b58060b21400000200fa91b503fc1404ba5f927479641601feebd048c01305e0bc0000701803400e486d58281f8126ff9b0276a2d0ed9da2e3409c0000380c0041040080dc90dab0503f, 0x28a16207bf68a22000a6edb3cc6c0a00007826c2a8000820084e9dbeea2e0a9f36e823d40811415c3887a09f7c249cdecfe0a80000604100f8631dea3cf069f0e852d3fa9dbab9dd27a45ab359ca9949c2053000105cab4a, 0xcf1a9c7402e72bdd45c006e8246088b4ed38dd7499d8d3014c0a0003e2e80298000040302700d0020bf1d850d486270c3710a7e4bdd39d0a801b49b7a2e029c0bf4101403c7a85c2300408a0e239e124268f418cc387d055, 0xc92d58cc698e57d347294e0924a86a97639456ba090d222160713e79b25a00a0000058304b80d0000080380101a051bf60a6d59231dea40a1a8cc4f996a58735385200200001041018034008a309da935182fc76053ccb52, 0x10401007cf18308c9a7c15871b4341c92d58cc698e56918c61bce9a3942492a18e68ce5153e823d48c1c29243d0632db9120881d5bc09c0000380c08200b066a334f9e1bf60a50185f0e368f2214833ea7d54d3722b45, 0x1c441c4fe7823269f4c692379d3641819254354638ae395c40a6153e6c03c7a85c230040889c2761d78268f418cc390449c0b020376be6a8c6ff2498c2b92481103e037609b22ecc48f84e70caa1a06c00041700d5b24850, 0x72ba63a6c830324a86a8c715c728a6153e6dd04078f50b8040889c2164388268f418cc384f9070b1d79040807cd51b1c1bf689a31c0e54318121f08ca1d3434298002ad830d3e7809c1434c01be9bd049501b00003003802, 0x324a86a8c715c728a6153e6c03c7a85c020444e175e1641347a0c661c8202c0807cd51b1c1bf689a31c0e54318121f08ca1d343424000c4daa9bd0d00aa0000604100401c00814c19a8cd3e7869adcf4e6aa6eae771a81b, 0xb4000e841f0b4000039887403888389f01403c7a85c230394b684909a3d06330e4103e8bc8d518e2b8e51110b0fdbafc442182001d6ed7ccc6d3ddbc3dab6c2c800082008038e220e27dca80669c149ef1a7cf1a63a6c83, 0x91d0431775254f8ce274d0ae0274c0560e1950a5999d061200000379c1880004100405351ea70a4f78ab39500d830d3e78090167ba85a0c01842b070ca852ccce830900005b8a40068f030800079d10300001480f00185a, 0x6fedc42ae596bc14c24000380dfb0c3570599cc8c818e21dd45c1532da53ba080f1ea1708c1112f63546395a1c4318504920b027c83a08034203af3e6a8c14c00041005a8cd3e780038300a053d4ee54290067bd870ab055, 0x140ec02c09f20f03d0401a294203af3e6ddb5183b09cc7b8e2d486f2325a048492891bbcf20aa17ce023ca2f3fa4ff234f638c19c0000cc4daab5669cd3ee99d169d0c800006001c6a3142a80000401f3c001090da84be0a, 0x3a14fbf0677c6d13887751718e0b694ee8203c7a85c2304446a8c72b4388630a00b027c83a08034203af3e6a8c020003566d4dfb0c77e7c7c43ba8b829854cb694ee8203c7a85c230040888d518e97cad0e20263d06304c, 0xc9005029e0ac2f873c8b860a59942701400003001001010050246a334f9e1bf95603a01b490c503614dbab72d3a14c003a67498cc62853000105ca85003a00001007380dfc04053df598004000c31a54e037ec6c021b560f, 0xa6028078f50b83942484d18c8206a8c73944442c75e101519f304e00013bba85a0c0184cc856d1814c007410c5dd5f19c40ae0242b199d181380004100d851ab0480001202a801cf01900a16e7400500000c091a8c00808, 0x1a69f3c0146d8155baeac6cedf324391ccc12027056cbcdf80ae1c0c6d072e68669a0500064809d9780a863cb86fda6e860ac003babe3092711970570f8024ae1c71146656be8c02a05400007c90d38db65c09c3884f907, 0xc318742d0520b400353e9f73baa82d00001869c246786ebab032b7cc91875c8e6609c0ef2f1b60a415400007090d07466facc04640a998e820287a918246680c60e50923d03d0ae3940881f3e1b78b202700001801c01001, 0xc14a030bb6af23895be0c56e7e49b678dd313444e9dbeea2e3a08f521a2b87a0907c303f768140b4000018a4848050000070020340a05a6d404b0537f01a00006014002034d3e7809015462b6c0b4f7bab85a00003351e78, 0xc485b9b26ab18ae77c96a16d8267c56791ac13c307753c2f8ce26540ae024489c73207148d08286413c00002e820280580f1ea170080494ae1346330e0b0fd8406ed120c6ecc06000000c2784f00001c0604100403400b7f, 0x401fbabe30ae71ce200900216809324090034389e109e625bf618c4c315d006173a0c3c936c132208c86716b38e0dff74ca87148d0918641880060a6e39183080000e0300105a312df8008126481230c00d6d0d6cdf97f, 0xc643c5bd04f000008278010b404992048c30034f08620c81a8a7e5e09e000060022dce83babe30ae71ce20090c23b1c2e6a715ee84c88232019c35000eeaf8c2b9c7388024489c52350c833800005951a2957d161900000c, 0x4fe0eade06a000104063241e8d58c66929240841103ab781a800007018105bd3a6501ab34938a6ad9503100000401c0636ac14df8046266cfab1bab60c7a16800007010d780400001a0042d012312c902404f016181231eb, 0x1801d9204837fa3031638dda24071107410f984f90c61cfd9e80f481e95ce60d2b4c5f28593da6e09c351bd7c233f2a38a661ab2f20214fe0ea9fdbc3f21a80000c00ec90241bf1e903f052805b61ab2a38a661ab2f2021, 0x7cc356a31bfd19bb4480ae01695c08118e6c1883506bca8630ae5910c4000060076481707a8c6e8238883a080141240784d0b0201f30e518e2b84f90c1e903c6a81023074dc55a6d58cc010de40749fede1ed5b61ac00002, 0x1ca31c4ff5e0b83d46330e7ecf40570f401695c087366ac33cc615cd30f86c8f8d1d2708696a3f25436d336b2d673cbe0d90dc1b80000396e1b80000200ec90247411c441c050e518e27faf05c1ea3190404901e1342c080, 0x1c441c050e518e27faf04f2221707a8c64101240784d0b0201f30d54e751806eed120c39fb0016481218d90dc706fda268c0c5898628590dd95324b816d6d3b399b60dc00020802d180282480f09a160406ed121d0471107, 0x1e3d42e1181c4394b68494ae1347a0c61f427c838d518e4442c75e41020376be61209cea305a6481203710d37edfcea8ccc140e96ddbc041248398d8c938f5b594f6d9a8c370000061cc398003a08ac3980000e03001741, 0x6d653f518821326403387900001c49be30ae2282488d008da039f0c3bc5b0ce9ac13f04864c111ab0416d24c0e6000038937c615c4504926a3887a09f20f04baf16a1ef04587c103955183980000e0082780d003d040500b, 0x213f0636aa3f865af00deea7844e806d25a6038b67d140c062f8d737964180000820080680109e1bbba92a7c67104eb2e7f20240305b6fc1cc2d3243c21903c84f000104017757c615ce389d00c71004e3837ed1324895, 0x1ca31c5709f2183d005a570204600084fc19865af36a0b7a4b4c367d14317c6f92cb2e8c3700000e104016ed61cfd98d9ca18f8330c9c06fcd792f876b2b6a4361cc5d56290055da700901683a3016fc2d8000820080380c, 0x9a3d06309f20e354638ae0b0820406ed7cc24037006c6a76d2f8766cef86d4e34d58ba8888244e605ccbd74075440605bf3a33701295f05b2700680000e0300100d0600282480f09a160406ed1201707a8c6e8238883a08, 0xf00d0b2a64804664f5235062f862f8f926b6a9ef902d000dfc2a02d00000e5480d00001c0600101ad4daa634c6ad9d92048002000010070181040080d09f8330c9c06bcdf818736e820280580f1ea1708c0101c439424a57, 0x6ee6d67f02d0000302080200e005aa00613bdd42e0f518cc39fb0b818eec3a0b53c683888389febc4c057362cc41207a1db7c249c8a14c4be95e07814dda2403b59519a034c2a087ccae0c69e01aad59d2638686c4c1690f, 0x3c813c00002082df9bbfa3ccd5a81e000079d641800000e0082080c6a8005a9e346c59882400613a76fba8b8299cdba08f50b80408a0c715c95d2f8e21e8319873b07c227c83c0f7ec05093f5edda4c048076b2a3340682d, 0xcc412016e41ee7e8f4402d000030038416a8005a9e346c5988240a300c0b73c1191d00bb887751700c0d1a5f2da53ba091822848c63c892b4389d817120e670a54531d40f31c38c09e1e30c0962bd9234634205a00249479, 0x41041680100d8d04e9db749dd45c14cc49cdba08f50204505725f1e0e7c710f47c39d44f9273a34001800000e008060016a6d531a36205ada8093676ef8d71c34321f919b9350d440b40000c00e10400b546a78d1b1006, 0x2a653ba08f50b8460080ae2b43887a0c67c227c83c0f31a051046ed0b62400a00000e04b12b7f6bd8641a8000040300382d6d5829bf00105e0fc0937fe960c00b6a206ad9db8625c8cd7878675c48e61acb8bc8a0bc0000c, 0xc15ab01a8140b402023e267c6d83bf00800001c2080c00405016b6ac140bc1ab7ea3f8644bb5ed24d584ef7517011c881bfd1592517e5929ee580a00000e0302080205e0b5b560a6fcdffa5e196bda484e9dbe21dd45c14c, 0x2031c5715a1c43d06305813e41c4010c411bb44805bd306b7453d872ce6f2c80800001c2080205adab0537e002021b11bfc70e334602f0b4e93120f012ed9f1351f13a44f4c1ad45fa29ec65972c0500000c00e0bc16b6a, 0xebc82376be60eca102d09cc7b8644b86f6bc76c4a5ad7c2ba871986b7e0368802527667cd24650100000380205e0b5b560a6fd47c008086c4e91b3e3837e16b1262671825c7868c029c43ba8b829854ca774101e3d42e118, 0xd42e740a00048c7af1900d00001c208020180b400b6ac14df81780800d8d5b3e34d58d83bf3e3e21dd45c14c0485b4a7736e8203c7a85c2300400b8d518e2b888a5f0340e8ad0e20263d06330e0993582c09f20f03dfb080, 0xec31c577411c441c4f90c0d8021a7395d466d9cb678ce22408682500001fa08e220e31c4ff5e1aa0b400b62a8d8943a024001dd48c74129802192048c180b4009260b2e83123a401a1833c61d028d38291b601a000066a2, 0x6e7d5f0e7926d8e5a6880d00010406008648123ba8b83941707a8c6e8238883a0801fc40a715a0b0201f300d04837b12e926ac09750e4969ad1722825000104017750b83d46330e7ec03f8814e2b4160406ed6362e0e502d, 0x6ad9e04810df1734406800e823886a82d002e90962b86f937b0c07404a00006002eea1707a8c6e8238883a0801fc40a715a0b0201f30b818e27faf008648120e50d5c180b40080d04837812ba4260ae3124de0e9861bbb7f, 0x5a5b9d00246f8005b10196481233c375e9a1974c65c6ac0ec1780001800820eacd24dd44ee780480000604100402192048c180b78877517053ba080f1ea170e515a1c43182c10710082376be601a5b9d0025049ab349375, 0x160cb80c8086481230600113a44c97692d30df9b174df160bc00041004034e2049014fe4020090ea235f185711424c5832e03202192048c180b40096e740091d237cc300bc4e87125da607888b048000038410180230600d, 0xe06d82961d0e655b1c1bf6899502982f0000300104101af8c2b88a65c1240c8086481230602d05f9e3a6e986ac1d82f2fc292f7b0e618076df8db01b72a06c000410180080380d388124053f90080243a88d7c615c45093, 0x918301680101af8c249c40ae028049c704806d403a06ff891d201469c0bc8994f6d6193519b67102084c990cd419c0680000401c043240900900d80105ae83123a4028d3b062806fedf80684901471004bf97c615c0ce78, 0x40300380dc4c02192048002d3b2f649028f8c0c849388cb82b80411a029fc809114190ab8930eba205812e714dfb561bf6c40500000200e031a7001e21dd4a700f2b4160406ed120434dfb62065a840a00000e00804324, 0x1b898168011e2067e6911714244359d3d59281c601b000021920481661800c80000401c0432409053db5ea313383016be3032124e232e0ae0104680a7f2024e388a0c824c3a9901042c0970676fde2b347746d018402000, 0xe21dd45c14c29dd04078f50b86386a8c739495cad0e218cc382c09f20efd84075e411bb5f30906364340de5437ed8aa3074c62180f580400003006e260118300db7a74c1475601b00000806008648120869ca18e1733c8d6, 0xcf23581680d2ff8980432409183000804cbd925a2e456d0d8b05061d58df9bd387cd03c74938a70a1900500f1ea1700c8e50921346330e2227282c3f60c42018deed00800001007cf2358043240900b40094f6d7a8c4c804, 0xddaf984815c636436c8e3802806d4037a1e206488b440d40100000c010c90241ca01b89b0669204a06c0000c00edfc1c2800280000380c01b8980432409183016814008dfdbe60ad58da32297268ae2b2a00400001c0100c, 0x1e3d42e0b81c4630268c661c728838587ec820406ed7cc5718d81b01c0100004100401c06e26010c902460c05b9e46b0046ac78489863e6dd040580f1ea1708c0101703892b98c09a319870d518e2b8e51070b0fd904080, 0xc396097600e00001f9551f01a0000380c00402016801c18c902400dc4c0133c0556ebab032b626f99232e3910779982b04e6fd8700200001801c2080201b8980432409183016801008dd4766ac29ed8b2f3563c244fa080b, 0x2800020802008d580300e3c244c0580f1ea1708a2573181346330e0b0fd8406ed1205718dd9101c000208026ac0180202dcf03a0171e0e21dd45c1a3318b5ca700f1ea450918632b4319870587ec2037695c63764419b2d, 0x2800001008ee78ec0700405b9042037e1df87352026d47924290140001040380c0040b406804010005ab00e00d8efb9e88028dfb052806d1a49bb989693a301334106e198070000820081680d6ac01807008c839ec319e1, 0x1c018c56346c405016e3871806411b803139982a01b00003802008ca9a31a10190001040702d01a01004773d100500318af460640a0000619ec0c80000e10401008ee7a231d80e0080b40a368c141edbf18f04d9ec1b94f, 0x2c0000380208206c070040100b4c5023c4aa01bf18fc92d39caea50480000381b002d88119bfc70065c6023000008168016fcddcc48230001040600201c0100402d002018c5634036df9bb9890360000600708200402008, 0xd24a01bf016370d14ba819cf04647402e08bdd45c1534b8444640160000080201b010038dc3452ea09016f9906e53c0c800004051bf81b008059a2975683874ab8602280580001b01c01004654c9206517b4202ce53416a4, 0x6d401344175684e4f24665f32010000070021040100c6ab829b460950003451fa3683a4b0e157603d048c1000423f00200000e0040400401c0500d8166c408cdc01968b9e3228a50020000380c0040900d81401c0100402d, 0x10020000b10be020000070820040100c6aa28c0237e4ee63f49698010d070d957251d04050f52303f0728f40422bb49be10940100000100403003b7ec12da1aae882ead09c9e466e4401b3f73c901840400000e009aae0a, 0x4060070049ddaa80dd25a60046936ce58c077753c39e33d8e8010001aa8a3e824607e02101c00003801004d54068a30d212ba080a01603c7a85c2304507e0e50921347a0a018e2b8a9858370f86450803181137694d, 0x314dab0537ec2c0200a3842ea010000070820300135501a0100437ec14a01b51b86ada480b10001ddd4f0be3c3815ccc004000009bf3016df8735285202c000008416aa0370b0086ac05324c2a72a0200005073207752814, 0xed5d98f50ac0540200000701800401277c2ce7f4c006009863a5828c4b825b40a36cfa4c3484a6afd040500b1ea1708a0391ca1252b8f418cc397566c18e2b8c9c8aaf8f8413ac2b9e0200000100401c20b5501a01003356, 0x40331df73d18e51c8e46d26dc9cdea201c000038020021040661673e01802277c31d2c14609c4ad8851808ee7a21a09572518bf9b74101402c7a85c2300408a0e21ca95c7a0c661c27c638ae914f41f088639c49e47d00, 0x7c20380000100585b04b5ae9d9240680000201c060020089df0c74bf960a312e096d185806e2473fa600400e6cfa4c3484a6afd040500b01e3d42e0391ca124268f418cc3b360ae0b0fd9c13e110191b76a2f1ba33c04000, 0x8ea020001e100600c000056e997fba86909207f49803c761f84a80300000c36803000008008070100113be18e960a31280d01cd9f1df73723a300a0000180080261800da6349869095d04050f50b8450728491e83185712f, 0x7005d4070000021070b014010e01c217501000003802002050040044ef863a5828c13895b136814601b4c00e690d9f23773211a2001b41e82028058f50b84608a62f1c43952b8c661cba89909f20e31de857c91e528fc766, 0xa7a0200000c004004038144ee0374c00800986304b68070119ab904c7c0580000100e9dc06e9800d825b4008c140130c678cf60b8149d802800000807c12da004282c720113be18c2cd680700dca99e33d90401a00020b93, 0xdcd97cd3805c20c05ba72ac158e541348d0fa93c96846e7dcdb3b57d2601400007018008008041478253bb68c4b8600460a5040340369802805b1db67d261a42574101402c7a85c23045072a571e8319870c715d229f0842, 0xdda1086e95c587647463144b96800180000e0080437e0d212ba080a01603c7a85c1ca124268f418cc38570587ecf84406ed1ba0171df73505ca9b40cf08001400007004018040046d4d7a3b00519e0140062dd318970c37e, 0xa0000600200e0180437e00ba4c01b6a6cf82b566926c1e940180000e004010086fc28f1df73505a239536808000c89f4101603c7a85c2304505c0e24ae630268f418cc396d8c72ec27c83c850b103dfb75e044200895c8, 0xb90520fdb642584caa3c504244963980300001c0100c00202180b7e14600f4c6905000171df73504d1f9536842a1032e6a2226785b717002e2e02e114d4231dbbc8f00600001007018021bf698501a400336a6bde9749b60, 0xf743bf52005000008060070820040430100cdf8020a3006048c4e18c77dcd41347e54da1ada15081a88899e1170533a080f1ea1708c11418e2b8bb18c1c41347a0c661cb6c7d3b090a7bc4f9070b15e4110787c252baf1f8, 0xa00003802010df8021896d1cab9b74101402c078f50b84600811425839424a5709a3d06330e2642b82c40f7ec20376b2db3047006be119e42077ea428be480680000828c93cfe8586dc0680000e03001368e54020539e1, 0x2539735136e6f9a8402800018008018086020180261800ba4f516a473be480280000e030010410098600437e312da3950a300bd040500b1ea1708c11401a3952b8f418cc396deac2902b8b80177c2b98f7acf4955ee4604b, 0x6fc01002c76c158e541348d0fa91a8129f25eeb0c39dd265c053f4101402c078f50b83887284909a3d06330e13e41c6a8c715c5d8a28587ec43104148100f8776be665a33f3128464779c0280000401c06003010c05b4005, 0x3de521f080400003001003cf00180400405c3a395f7529dd04078f50b80408a1382465686330ec3a161fb080ddacb49bd9800a0000100700c021bf00460200c02b6a02582b1ca82252d23438030000300100700602180806, 0x2245d87a16d22846005b7e1478efb9a82d18da16dac3085720100d890a0340000200e030018055ac69c030086fc01009189c318771df73682a09a3e8c6d0854463881dfd040500b1ea1708a6933183947a0c661cb6dc88ae, 0x4100282480f09a160403e6010010728c713fd78891761aa02dbf6facc0035b50132f73800a28401a000522a302800001007003beb300060060156b3410b83d4637411c441d0400a09203c26858100f98040041ca31c4ff5e, 0x1b8702e0f518dd04711074100282480f09a160403e60083946389febc449873d02945d86a9181f4450059a700c28db50130998e670449690a1242fad3185ee376496de2132c47d21c04c0000200201c2e0f518dd0471107, 0xd5802c000070040300080400a00cd38086fc28fa080a0163d42e1182283887296d18cc384f90718ef40a500dc3804f1df7307aa090ab685b797077b6f6dc633516a1af2ddc991f8c5f23e3af6600800003801004021bf003, 0x5de8d6b004000008060086fc018018055ac01005e3bee60344661cd18d040180001801c01004eeaf8c2b88a65c124018055ac69c0437ec77dcd41347118da10ae8c1debd0cf0982b81f16bdb401a00006007ab9a4db38a7, 0x1e82e057710006020029db7c202dab7a3d105d6157730235400280000410403804eebd047a8f41702b8018053b6f8407f36299c400437ecbfca93b282c7602c00041006020d3ad6f460140000208200c043e313a15f3c1a7, 0x6d83941654508c8ef3803000104028032eb0a9ca80bc92d581b01e01600001004eea1707a8c661cfd80400fe20538ad058101bb5968b818e2bba08e220e27c861761aa00dbf00e326ccef680b00010400802009dd7a08f5, 0xcc003400004df403400008cf202c000041ac02000004dcc014000030038d80200000410400807010df801804e21dd45c14ee8203c7a85c1aa31c571762b43886330e0b027c83bf6100431046ed7cccb40280bf46e037372a, 0x6004208020080340439501da8cdb117d4c0ac7f16701c0000280b0021040200d0180200180200ed59c005003ba8c071b622fa99b5619c3fa287f35e6fd108b3e0a8bd8d4340346cf89404000004005b7b99c2c0380000d, 0x2784b2f0486d0db353ba3c8c6edc9b7ed179904889deea2e0a985c3a631e4d0080000140200d00e02c20802022d5807649010060b48fb025998b28130000142080d0060040135601d9240460cc3387c158316fc0440000b, 0x50831c4ff5e20cc387a14c48c460b6c8a0340eabe5bc3f62ecfc83e87205000006c158e5a401300000c068070118330ce8a6bda60088000080180299801c0000400600c0000080500601c05841004d580468801d92408919, 0x170530b694ee8203c7a85c23048c5f8c748c568710f418c3e82c09f20e203af2087cc4194248a0280681d06fccd992de3922360fa2501600001003001006014038b8c25dd42e0f518dd047110741003f8814e2b4160403e6, 0x1ed86324083ccc1c40500a0000080a1530140000100800e00c0080601801005e126d1a2009b7e4efa49b1016c66f8c249c41ec15c05009c9071ccc8090000080580c0100340300400200c03e126d004c1437e233a2388775, 0x12029bf014c92663958571ca5b4a7049214354638ae3465d8e192a2b5b27a08f50b03886330e10027c83bf6dda4319695cbce0240000400402c2936f22e0500000b00e0040600301001802002c2446744277d24d8b19b7c, 0x400402006016034038096d406016710eea2e0a60fb29dd04078f50b84609197b0ba2b9230122b43d06330e316f842c03a101bb49b8330155f1732ecccd5a804800004df80a013c920280000300201c0300400401709368, 0x1e0070481400004806008d2404c0000f00201d3b8120000280581100801801005029924cc72b0ae918c60e52da5382490a3464a8ad6c91ea48c2c0c661c201fb6ed26ecb4ae59101e0000480400cd040500002202404800, 0x3a0000880b24606c000053180680000400c9180a8000320240c00b00a0440a809000060098167220640001802f9200c00002c04c020110180180b8f60300000b01300ed9c0b80002c00401e3302c00009807028d880b000, 0x2f6f00b80000208007c8a04c0000383e04a00002024027ee01200002c04dd301300008c096180480000b013022df01180002870c1100003e0800c07a0420000880b23208000019015a300f8000260589901e00004c0b12c, 0x2804ba201c0000500e0140000581122e03800009014028000040a4028000090140240000ac920280000e013cac0a81ae823d42e118036394248e203a3d0630fa03c08463822048094130170380240000603807000003, 0x30078209340580001f0302440600000801803000e0bc0c390060000580300c009ebc0200002c02c08b7502c0000681801607c019a00060000f8183a606c0000f00454c0100001c0680d00002f9180d00002801db4017, 0x1001c0600d00a0040000514401400017bd80340000c8ce03000007028a10038000100343b80800004804698010000058042b0010000138a004c0002303342c0c80000248400800002e080780001e0070b00100004e2881c, 0x421801000004e38020000240d00a01dcac2b8151ca5b4a7049214354638ae3462f49515a005b25d8026e6dd047a91803600c0805800c3880e8c661c3e80f0162e22000e1077ec03ce375e2180047020803204df3004, 0x8008030020000881f03002ccc803]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 11 11 2047 63 4052 98 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 453408 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 453408 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 453408 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
