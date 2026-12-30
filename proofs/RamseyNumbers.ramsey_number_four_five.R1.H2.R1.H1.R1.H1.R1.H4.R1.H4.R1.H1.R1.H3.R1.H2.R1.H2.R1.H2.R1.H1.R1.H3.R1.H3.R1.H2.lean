import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (148, true), (162, true), (141, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x1401728b0c06528b0c04b28b1002d18b, 0x1806938b1801738b1003338b1405328b, 0x59671000516710004d67101401b48b, 0x5de710004d871000498710005d6710, 0x5e4710005a471000520710004a0710, 0x5aa71000568710005e671000526710, 0x4968100051481000314810002d4810, 0x498810005d681000556810004d6810, 0x4a0810004de8100049e810005d8810, 0x5e681000526810005e4810005a4810, 0x39691000356910005aa81000568810, 0x5a4910004a09100051e9100049e910, 0x4a0c10005a4a1000526910005e4910, 0x5dee1000520d10004a0d10005ded10, 0x5a5010005e4f1000520e10004a0e10, 0x569310005ed210005e7010005e5010, 0x514618004d461800454618005eb310, 0x45861800456618005d461800594618, 0x4606180045e6180045c6180045a618, 0x568618005e66180056661800526618, 0x454818005ec618005ea618005aa618, 0x4568180059481800514818004d4818, 0x4608180045e8180045c81800458818, 0x5e68180056681800526818005e4818, 0x5ec818005ea818005aa81800568818, 0x4d8918005d691800556918004d6918, 0x5e691800526918005a491800558918, 0x4d6a1800456a18005aa91800568918, 0x518a18004d8a1800596a1800516a18, 0x566b180045cb180045ab1800598a18, 0x460d180045ed1800460c180045ec18, 0x567018005aaf1800460e180045ee18, 0x5ed518005eb31800569318005ed218, 0x514520004d45200049452000454520, 0x45c5200045a5200045852000456520, 0x5e4520005a4520004605200045e520, 0x568520005e65200056652000526520, 0x454720005ec520005ea520005aa520, 0x45672000594720004d472000494720, 0x4607200045e7200045a72000458720, 0x56672000526720005e4720005a4720, 0x5ea720005aa72000568720005e6720, 0x4d69200049692000494920005ec720, 0x498920005d69200059692000516920, 0x5a4920005de9200059892000518920, 0x568920005e692000526920005e4920, 0x4d6a2000496a2000456a20005aa920, 0x4d8a2000498a2000458a2000556a20, 0x45ec200045cb200045ab20005a4a20, 0x460d200045ed2000566c2000460c20, 0x567020005ecf2000460e200045ee20, 0x5ed520005eb32000569320005ed220, 0x45a628004586280045662800494628, 0x5e4628004606280045e6280045c628, 0x5ea628005aa6280056862800566628, 0x456828005948280051482800494828, 0x45e8280045c8280045a82800458828, 0x566828005e4828005a482800460828, 0x5ea828005aa82800568828005e6828, 0x45ab2800526a28005a4a28005ec828, 0x45ed2800460c280045ec280045cb28, 0x5e4f2800460e280045ee2800460d28, 0x5ed228005e5028005a5028005eaf28, 0x494730005ed528005eb32800569328, 0x4607300045e7300045873000456730, 0x56673000526730005e4730005a4730, 0x5ea730005aa73000568730005e6730, 0x5a4a3000458a3000456a30005ec730, 0x45ec300045cb300045ab3000526a30, 0x460d300045ed30005e4c3000460c30, 0x526f30005e4f3000460e300045ee30, 0x527030005e5030005a5030005eaf30, 0x5eb33000569330005ed23000569030, 0x516a38004d6a3800496a38005ed530, 0x4d8a3800498a3800458a3800596a38, 0x45cb380045ab3800598a3800518a38, 0x460d380045ed3800460c380045ec38, 0x569338005ed23800460e380045ee38, 0x596a4000516a40005ed538005eb338, 0x518a4000498a4000458a40005d6a40, 0x45ab4000526a40005d8a4000598a40, 0x45ed4000460c400045ec400045cb40, 0x5ed24000460e400045ee4000460d40, 0x526a48005ed540005eb34000569340, 0x5e4f48004a0c480049ec4800568b48, 0x5e5048005a5048005aaf48005e6f48, 0x5ed54800569348005ed24800569048, 0x569350005ed25000526c5000526b50, 0x5eb3580056935800568d5800526d58, 0x5e5060005aaf60005e6f60005e4f60, 0x5ed280005ab06000569060005e7060, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010a94620109946201, 0xb9882010b1882010a98820109988201, 0xb4e22010aca220109ca22010bd08201, 0xa48830109c883010bd222010b522201, 0x91ca3010bd083010b5083010ac88301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb50a3010ac8a3010a48a30109c8a301, 0xac8e3010a48e30109c8e3010bd0a301, 0x920c4010bd0e3010b50e3010b4ce301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb50c4010ac8c4010a48c40109c8c401, 0xac904010a49040109c904010bd0c401, 0x9a4e5010bd104010b5104010b4d0401, 0xb50e5010ba4e5010b24e5010aa4e501, 0xb2506010aa5060109a506010bd0e501, 0xb5106010ac9060109c906010ba50601, 0xb2507010aa5070109a507010bd10601, 0xbd107010b5107010a4907010ba50701, 0xb4e29010aca29010a4a290109ca2901, 0x7ac8311062c83110bd229010b522901, 0x62ca311083c83110730831106b08311, 0x83ca3110730a31106b0a311082ca311, 0x828c41107a8c4110728c41106a8c411, 0xbc145110bc144110730c41106b0c411, 0x9316419083d4419073544190ac14611, 0xbb164190b3164190a31641909b16419, 0xbbd641909bd6419093d6419083d6419, 0x7a8e5190a41e4190941e41907358419, 0x82ce51907ace519062ce5190828e519, 0x83ce5190734e5190730e51906b0e519, 0x9b1651909316519083d451907354519, 0x9c165190bbd6519083d65190bb16519, 0xbc1e519073585190bc165190b416519, 0x7358719083d6719083d471907354719, 0x7a9062106a906210bc1e7190941e719, 0x7350621082d062107ad0621062d0621, 0xbb946210bb5462107354621083d0621, 0x9b166210bc146210bbd4621083d4621, 0xabd6621083d66210bb166210b316621, 0x7354821073586210ac166210bbd6621, 0x9c1e82107358821083d6821083d4821, 0x62d27290829272907a927290b41e821, 0x735472907352729082d272907ad2729, 0xbc147290b4147290bbd4729083d4729, 0x83d67290bb167290ab1672909b16729, 0xb41672909c167290abd672909bd6729, 0x73589290b4169290b3d692907358729, 0x82d283107ad2831062d283108292831, 0x9b1683109316831083d483107354831, 0xb3d6831083d68310b3168310ab16831, 0x73588310b4168310ac1683109c16831, 0x7ad28390829283907a928390bc1e831, 0xabd4839083d483907354839083d2839, 0xb316839093168390bc148390b414839, 0xabd683909bd6839083d68390bb16839, 0xbc168390b4168390ac168390bbd6839, 0x4c3820b4149390ac1e83907358839, 0x6538200064b820005c38200054382, 0x6510a0005410a0004c10a0006d382, 0x6b28a0006328a0005328a0004328a, 0x6530a0005c28a0005428a0004c28a, 0x5c192000541920004c1920006d30a, 0xc000000040004c32a0005421a, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xcc000000c4000000bc000000a4, 0xdf400000de4000000f4000000e4, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e8400000e7c00000e6c, 0xf1c00000f0400000ef400000e94, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xffc00000fec00000fdc00000fd4, 0x10340000102c0000102400001014, 0x132c000010540000104c00001044, 0x13740000135c0000135400001344, 0x13c4000013b4000013a40000138c, 0x15640000154c000013e4000013dc, 0x177c0000176c0000176400001574, 0xee0000015d000017940000178c, 0x4a5000003fe0000023d0000031d, 0x4dd0000046d00000515]
private def sub_c_0_0 : List Nat := [0x5e800ac0411017e104009b2759c0009b2749bc009bab19b2739b0009bab19b2729b0009b2b19c66e002b29b66c9c26c002b29b66c9be6c002b29b26e9b400abe6b9b26d9b000abe6b9b26c002af9ae6b, 0x5e9b9ac19a9d1801ac82135bc605aa6643033dba5f028181706ec0033cce68dba002b36e9b96e400acdb96ed5b6e400acdbd6f95a57000acd5a571bb568005ea719c400ac17d5f83f9c400ac17a5ec41, 0x9cc006e57a0c013095b46ec009b15c9d180669bb9c9bd1786b135aa668005706d140616ae720026c5717a66a74601946ed7f6f46d1419b6accf6e863099706ec009b2746257f6058b249bd0026c572b3, 0x6a8305f0410544e66eb9252ba001b9ac17b0c15a5d972ae1ab695396d5b753ab9002b06e5725ec305dab86ada553c634e4a464da1184a76ddb70006e2e56fae0009b2746058b252750026c9d17f62491, 0xc005d17024ebb00271572b35e8326f15a0a0146d6ba0026cac15c9c674611946ed7c0c99a62a739d6ba20c5faed9613999245a405593058a55c2730015c2e0ce6ad9913abb002b35e9b9ac2716f1b2, 0x5edbc0c17d569be5d815ae4fe249a705974af1ab2e0b95dd6f14dad191a168827af000acdbc568fe69c923a1aa425ad5e14f341a1af000ac271572b3aca6b5f0326f15aaec841496f5cd915e0034dda7, 0x572739d184651bb5f0326f19a1b4825fd893399b00db26aabd365a500c00ac271572b35f0326f15aaeabb00c52af5ad6cd4e00c006e57aac271570305f03256abc4e50869db56a8e9af400acdb9ac041, 0x2b3ac27b5f800ac15a5f9b52897b66c145e5a309d79002b06e4b4538285f84009d7b66c306897753122495af5f800acdb9ac17b0c0b45bd77569be494535d8b86ad4e6d4142897066c009b2b09c6b3, 0x5bd5a6f99b5c016099a4639a32e1ab17c075c807001842a090641741b8166ad8e17d9b000301a8b45bc6a0017eac2b3a017e0017e9ae6e9fd7e0017eac6af9f97e0026e9ad7e9f57e0017eac6af9f17e, 0x241a462415181932096e5c8965e4006e6b3ac1bc1057b0c17d09cb45bd775e52514c0701c005fab3ac1b95edbc1a95aa06846128501da76d4e701c00aceb06e57e9bab25ee816f06aa1285611760c0b4, 0x6019f655a25dd6f0054c665ad488e8001b9aceb06f0415ec305f4075e407002b36e6b01017b6f0302d16f1a95a6b4285e179289842417418084639904e579002b06e6b36f15a6b4285e0405ec6a69ce9, 0x6ad793b14f099a7685093417866c00acdbc3a15a6b5b542579002b36e6b09b0415edbc0c17d56976691b201c279d0e85cab86ada55385f6d57f2a0ce68ce8002b39b26dabe74569be248e85fdab2e0b9, 0x181749f400aceb06e57b0c0ff5cd5a6b4ec6f90848db31b96e9ecb86767c0016e5c8969ec009b2b35717a6a9bc5699a652746058b2e0ce66d246b54c099a15e0d09cc00acdb9ac17a6a9b26f0305f15a, 0x9d57d0026cac2715727461194669bb5f0410c8036058b6f6732e0ceae9999f4e86ad4e00c00acdb9ac26c1057b6f0305f55a01c2753a746b5b5425396e97f6645f4199053800acdbc568d9491a46b67c, 0x1b95e8309d5749f400ac17c10576568ff259735e170424536d5773b0b96ae75002b36e57aac1bc0c17c679aa5e59b530b96859b002b05f273001b95e83066800acdbc664005706b650009b2746018a, 0x26c572b36e57aac1bd5f46b6f0305f0e89d18b6059b5394e0026cacdb95e95c6f57d1adbc0c15a9d18b604036105e9f575539ab2e4b85dda267d22531ad53800acd7a6e6b06f0305f2ba5e67d1827d, 0x2e4009b15cacdb95eab06f57d1adbc0c17c56a7462d8100d84538ce33c5e6aa7d5e59d489065dda72e4ec6ac5e00271570326c9aa48c4daf1899f400572b36e57aac0cf1adbc0c17c17aba6e9701805e, 0x6cc6e6f4009c415054006d5ad4197d00271570322e40000e6f6118162dbd5f5946655a66a731045e2e6ba538606d5ad4185e001705d27b538006659a9cc41569b26a9246b67c69c165e0a53419e6854c, 0x9cc3f9fdbbaed9f2114d645b3680a4a00005e8139fc005e83f0fc00178039bd842085f601bd9cd9a6655b9f9ab5d44e6f400570b69f8005715b56c0017c83208b9ae9995d15a5f4e96901564d374e592, 0xaceb06e66c569ad5ec306f9726dd0848c4e6946e1b56f5cd8525cb43f19d9d1895fc9125c00178039bd846f57f626806655a6697d9cc283a6bb69c844dd0664578294030026f6f5895fc5e610b956e7e, 0x6ed9e9f98067d9418672625a06aebb33c52674030000317a6f6119a9cc412e5b26a815365892084e60176ae59b338d90019a9ccb96c8156a84156abdaf0d9491a525c6d1b9a764937364005706d1b400, 0x6655a5f4e7530d969d744197866d8133cd05fda11805e0026f9c27600e7717a7a6ee732e5995697d364e769d065e1375d0832117f644a566c005e826364009e279178009bd8417803365992e55b9cc3f, 0x66d3a4e5a83a0062557701800aca6d018060026f9c27600e776d5a7360e75e19e0a19b000a8100d00015a669a79ce7b1004000271100400005e9bd906058063ca6180009be709d8039dc5e9e9bb9ccb9, 0x180066517f638a40180017a6f641816655a66a7310572340063a1a766cfe291a4018006659a9cd396c8e809d0c67da35e0d93a0009c42709c009bd8117990664d066a731057256a709d8039dcce29894, 0x5fcce6006d6cda51859f6e8ec364635d0600006001a6f9c27600e7720883600ce2e1b36945f2519e63496360e7660d00015c2e0b80000617a6f180826018f298600005e9bd7f638a41800017a6f60590, 0x140163b0d918d74058006c5b8370520597405800018619bd7f182709d8039dd9567c505d8419cd716683f2dabb665ac18d2268dad2dcb70017a094b60015c9c46b1ac000c86b2d96d1ac0001a6f180d0, 0x63428361ad244003405e9bd7f638a33700018006178039bd8f2086b6381666539569b569ce7681b6184d00005e9bd7f638166018f28c160005e9bd8e5fc600186d6cda5184b71aca3665b666a7310576, 0xaa4e8002b6ad0e8aa0e8002b6ad2a73a0009c41705c0020d38056735d59a0fc4e41d995d1766595b36029695b13b0a3002710a4290005e9bc062098f600839c27600e779f8a3665a46c95a66891aee73, 0x51dba6e80066d496d9b784dba0026bad4e8329b70026bad0e8315b60026eadce8525490026ead4e852d9b0026ead0e851d470026badce8321810026bad2b73a2b59b4ca320c54551846a0f41c00adce8, 0x9bab2224f13c0e03484b16c791ec7d7f9f3310d3385fd9e000ada6d9b9beaca6b224e0348d63908d7fa72002b76f69e6f800adab46f69d6f400adab4a71bd0026bac8e82388e0026bac4e8280a000181, 0xadce8ad66b9c8893c4f0380d27a1314cd3527d038a5fe764e122948528c832a139e400adab7ad6af3a26b9b6b49bab2224f13c0e03484c1707a1f07e7fdf3314d3385fd34c00adab7ad6af6fa6b9b6b4, 0x79000abce8ad2b76fab5ac87e1f07a3c8f43d9f3a0000abe6ead8589e8009bab6ad5459e4009bab6add449c800acab6abeb76fab5ac4f03c6729e0d39e5e81d8774cd3579cd3002b6ac66dad2b26fa6e, 0x272a7001b7605b61f29d7769e002afad4e81fa9d002afadce81f07c002b1adab54c130002b1adab74bd2f002b29bab4384e1002af9bab41669c002b1ad5beadeb4abce87907a1f07ea02244c5334d5f8, 0xad901a5400a52969765d001be3a294a5694001be3a294a50005e81c070005e820080009be9f752a0001bda8e9f001bdad4e8a89bd001bd6fab7a85bd000e8ad5bda81bd002b76f9bda7dbd0026bac6b6, 0x8b1c7001b954952001b9561580026bac9be2348d002b2addbe3d0f40026dac6b440aa8002afaddbe1ec7b002b29b6b5354d5002af9b6b51284a002b76fab59b51746600a88009bab46f946a84009b6b1, 0x2af9b6b7126a9001b69c9816de7984e9c238a034e7a792a79bdd4974606597607a954c0e1a86a26e8039c2769dcd83b1ad3f200128d5775e671c7baa1e8734f42360c768f97e96c5622b9042c0ad52, 0x9da770fd7436060658ec6b59a3f1a65d9c50301c07a5d7502071ea9351dd795c612ab8aa1ce7a0f62360c768f97e96c5622b9042c0ad528b152002b2ad5be3d8f6002afad5be1f6b8002b29b6b7350d4, 0x301c991d40d1c6738360dc390ea6902c009c43a0e8005e8390e4009c4370dc005e8360d8005e8340d0009c40b02c005e83c0f000238a034e7a79295a9d2f6da72605b79e6133869ca86a26e8039be70, 0xac6b46f9310d0006d88e280d39e9e4a9e72605b79e613a72a0081bf0725d668030fd743f1a60329e4bce1549c7aa4d402de5aa00b0003c9ca79605b76da13a71dd12a003508e280d39e9e4a9ce19bc0b, 0x238d3a543c79152002af9b6b611c3c001b7605b6a84370e6130e8009bab56f94a0e4009bab76f9480dc002808e34db7605b69ca799ea137929c3852f4c29e02c340d9ee1eeb87740b000f43da290d800, 0xaca6d6f8d69a400abe6d6f84b9040041dba02c3a54a2b8de2c02c009b6b16f9038b00041db7605b62824aa5637719c77520f8ac009b6b76f917750009b6b46f91471c006f8e8ad66d4651a8ddc6000a0, 0x26bacab422abf002b1ad0e84cabe002afadab51debd002afadab71d8760026badab530cc30026badab7308c20026bacab6224890026dad5be466bc000e8ac6af6fa6dac8d71310440c4b359e8ae800, 0x6e57a0bc2f00271048120026f38dde77800a529638c00abeb43a07a388009aeb49b5be9bab23a2b5ac5dd2748a40ce2a894a38e4a79936228006fa6eac8e8adeb1520e2929e54d0e20026bad1be312c0, 0xa9a12a40b905c7af2ba7fcc2750c383ec0a9e2c2266978ebd1d88a389de928120bd1c8c0120022c904899a6a778cdc01860244b95d44e6585f00e6f9c2769dcd028cad1965e92d1c47000570ad2b400, 0x70c2da98120017a6e42d0b400a7e5b99e6658561001bda924b001b954d530015c2c4b1002a7224652be4b88649935664700034006370832e673245751395b1817605da56585f6799a00c3f5d0fc69970, 0x20cb99cc915d44e56c605d8176959617d9e668030fd743f1a65c02a684a902e6f9c2769dcd83b1ad3f8a37fc89a9cc230de392a0f1dabdafabfb008aa70e277812472408ba302c46854e21a7e4ba9561, 0x8ddc684a5e45666b02a483ec10026baddbe31ea40026dadce8462660026dad0e845515001be3a2b59acc932a12978008b2419a412a543c935e304800aca6dad8d293400aea69906bc751c78b0d0018dc, 0x78e4a3cabeb16c60dac7002b1ad4e84dac6002b1adce84d2c5002b2ad1be3c8f20009fb0a01792c3b10009b6b13a104b0c00ac8e8ad2b76fab5ac4f73d4f34c5334d629b08009aeb16f89f27c0093489, 0x48000b229c0f0658be1a8b82f54cb11a1c3a7e4ba95610b6a619400ac6b56f9354d400ac6b76f9334cc00aca6d3a0d7b2800abe6d3a04cb2400b124ab1ebeb16c6b207bae1f8b1000abeb46f879b2000, 0x56c605d8176959617d9e668030fd743f1a65c02a684a902e6f9c2769dcd83b1ad3f8a3b103c1dabd8ddc6b0d1599ac9b2a4a0d1334d49f7e212a72c8308c377a0fafc6589e2148068860ad2be6592569, 0xad09d48000aca6e3a0e53940034006370832e673245751395b1817605da56585f6799a00c3f5d0fc699700a9a12a40b04ac1482a7a56127fe5e71ac0a911599a0f04800048d0018dc20cb99cc915d44e, 0x19b525474cd35945c7002273959b52547925fdaa1c74d1fe34c8d27e244d800adce8ad6b14d136945340019b52547308c384e49002af9b8e81722f0019b525474bd30a9e9594520aa1fd89c009aeb1, 0x5d44e56c605d8176959617d9e668030fd743f1a65c02a684a902e6f9c2769dcd83b1ad3f8a34dabf482c04d0d379076af5c789269995feb06c8471de8b8651a22119400abe6dad048b04003d0f67ce65, 0x9ad4a52146310c73261331000aca6e6f8e439000abe6e6f85b19400049475259b396271951244c3c9363c792a84d0120026dadab544d130026dadab744912002273962f66d4951cd0018dc20cb99cc91, 0x1a1538969f92ea5586a61a0006e55455000acab53a0f752000acab73a0f551800acab43a0f33cc009348934eca395ff470000d11344c000e437a85334d65144c000e437a86be4d1120026ead2b76fab5, 0x18dc20cb99cc915d44e56c605d8176959617d9e668030fd743f1a65c02a684a902e6f9c2769dcd83b1ad3f8a3891e3b28e53cd465203c1dabd7fdf3308c3b04e284dde3ee507e8af8662e8c155550b1, 0xad5be324af002b29bab638068000d0018dc20cb99cc915d44e56c605d8176959617d9e668030fd743f1a65c02a684a902c12a84370e465390c44491347068048001a12f4c2a7a5651482a87f468000d0, 0x8963c82c009b6b53a11a8940078d2f4c2a7a5651766a8b260b752bc8f22100269390f2a9de4b28e580619002803c954766c81ee653c800ad9be3a2b5abc771f47e76554002799cac0a90af84ce00026b, 0x551e67e1481ec7c7a250000e1a7147a84344cd358b1e2806a7b2554765f81ee3c000689ea799c8e08660b3800082c344cd359460b0022190465b207bae20b892ca3960182c004bd30a9e957e20baa266, 0xa540c2024112e01832ca479f197c7f130003a26d6fa6eabc5c1304b16e0112c0097547a84061819617c919bdd976ac9a5e9983880a6e1420000a5296a5e970021978e24906ca806cb002197892f4c2a7, 0x351483ee3d2cccb8a82b0b21b16c001eeb87744c000e03869c51ea11a27a244061819617d9e5da3c94120b2ea7a80206fc1c0784c0780097547a859a181965d82a6b003018830fd743f1a69be709da77, 0x4bd300302baa02c802a9351e5030003869c128d57982c002c0a90af132a2235ad3f05baa47c801cd7ba25128d5518fb70a3d2cccb8a82b0b21b0ac00b02a42bc4ca888d6b4fc775c112a9d801ce7ba66, 0x16c009aeb2ad48c0ac00aa4d47941e000689ea799c891018606585f679760a9a100e6f9c2769dc830fd74361703829c0788d27ec0a90af131e3a9ea0081bf0700c9740c000afa90e1a7147a859a3f1a6, 0xe77340602e55b9cd756683f139745c176658fc360170a85f699a56859e3b0a96c40b04a729e67a1a00cafac5b19340b29c385e2a9c1e16e00172a47947b1f1d902c009aeb2adc8b170000acaf79954, 0xa85746226f1701230aa46055484a7a1a23c1fde57cebe48148b2ea0081bf0725d035ed5a1f29804b595da200001ec7c7647f0026bac6b7278120026f9c27600e77360e96b40c000dc2440620e6f9c276, 0x4581d7fdc699a0f07400a56a70701d822615981d00147a866f849da0709e0029c385eda9d304bc8e281b6a7aa07b9f20d9680d08c2300017a6f38df923000a9d304bd20b01b65507f7e08b000e1a7147, 0x8ad1c07400acab6ad4f127800acab6adcf023000a9d304bce1a71746200d7b48c0749ea8120b01541fdf80740038d655a26027800a70e162174035eda56a720147a866f9c27600e772788db00af7bea0, 0x804cb000e1a71470748c279e22a4892cc1d00068471ffb0cb30008e280d32a400ac6b69b6b2404d27889e00147a8434afa4a7dc68a01e3230003869c51ea14bd30a9c8ba80206fc1d1a08c27a290d2be, 0x74004bd30a9df8979207741c000803869c51ea15d1889be709d8039dc1d9047bae27832ea722ea0130200acaf6de5e6fdf312e010341c519f29751f034001eeb899678905e20d2be48224132ca238af, 0x4544b002bd1da7a07420774c2a9181848200027a076bd1d83c482c06da12a9cc222a37b0e4a4cd357e020000fe3f58d07000a8547a70800343c9e876af41c075dd229208dec3929334d5f80340030e5e, 0x70e9f1e02308a61088005e822088006dac04812f4c2a7848370e65134800af4769e8203903a4491347080afd2022a244bd307e080002bd1d946521f3228000803aaf47612cc230ddd200009e83c7f5ff, 0x84889b043c6cc6e5cce66c177929334d62cb08368dd1f7d0107202f868ad198ae88a4e8d9215ae6404000200e2b22c19e83c6685f6cc6e5cce65de733911244d1c7a2ca3e9ff8ecae8ba301a42f54e22, 0x9022e8c0b11a42f54e2270e9f92ea50b65ba9a679a16208c00b01b69e803018dc02d991826f9c2769dcd0244a36c85f6808220da40715a66a73031740a1ad489886590c1380dafd20200e2b21de34822, 0x2081cafd20b01b6778d208a1222410b16c6b0c36804232ba3b1e0fa040008b27a34920afc8038ac8b043c669776210c8da3b2c96c861f41991d89878002c06da018b27a8488934920afc8038ac8b043c, 0x6b40d202c1041fd308c3088370e613040009e83c71a0f752668dc220000637083244031826f9c2769dcd028c0b6c99966a7317da06584e6915a031740a1ad0348038ac89e83c6210c6cc6e5cce648977, 0x88a5ba9a679a16204000482bf9e83c669776ce368e0b28606688a4c59c660017a09024000e4449134722408c009e83c018dc20c9100c609be709da77340a302db26659a9cc5f68196139a45680c5d028, 0x6659a9cc5f68196139a45680c5d0286b40d6210c6cc6e5cce6489772081c0f27a1dabd0414966e2f395ba89c234dabf482c071d34472249a6657fac1b21de091c3198ae9021a8b82d54cb11a69f92ea5, 0xb16c6b0d120da018b241199e3934892cc1c001b6b02a722dd9388660001c6d920afce0470d2789e4b20e2b09f7090006dac04814966ce54d0d38660b07000018dc20c9100c609be709da77340a302db2, 0x907884a952349fb11e3904ae000690702438078a55e4b0a4a0dc39194e4312212b4007f5ff454780001c090e5198e0792271a40066d49af9341980093468224a9470b34493609000afd20b01b607024, 0x6b40d0401c02c0007069605b70ea729e613070005483a6e9078ae378b03a0001c090692b6a7308c32b8b10dc3984c69002c48b241b1cb1000c330a729e6132b8002b6be2ba729e5342b4002b5121a41c, 0x368703400aceb0a180d001b92d40b0026f9c00301860340dc9da77244a302c0c5d44e5d9960a403000b909db20300000c061826f9c2769dcd03709128c8302d99691b25699a17e73681961380c5d028, 0x5d8b653c96041b569584014050026bac405014000368f040005e9b90368e03400036b0ace8d03400036af9ba8c03400036b19ae8b034000366daca8a034000366daca8903400036b19ae88034009baaf, 0x5fa08690017a6e57ea045f00273669999f9751ad5b0fc036cdab29924615780080b2a1a7008009aeb2008020014d0a54e1b04f6b57853ccd684280019a6655b0fc83139745c1ab02c903345f0a5a1, 0x669999f96d5d4051ad5b0fc916cdab29924615782500b2a18b6b5930405d244000a572538ea1b04f629ad0405d2440000e730fd9a6667e5d55b5b4050a1ab4917802db31ac022416e69c172886963c02, 0x13923491b15e00b0156e9eca869c080003f66817061a66d1923b4645d00500273669999f9755b46b56c3f00c050a1b36ad245e00b6b4022456e05c18615a66d192020645d002002b29b8080200000e73, 0x9fda66d02a3ac5d5c97613828002736699956c031ae7e5b575008080a27f699b43ada50a85d188a66485d00273669999f9755b46b0fd72538941b04f629ad0405d174001a5840a0006699956c3f6cdab, 0x10508490519f1860a0006e4b40200000e736683f6667e1ad6d5d402020281767f1a58f24483640a605d6e008005d170240910003f669a66d0fc0a8eb5d17220c5d000039cd9a6646b9f96d5d40202028, 0xc0000c02104b96659a0216f5dc5d5b97614402000022e40301db26a9990215a338b86845d4e5096cdad53c5d0000200cb901d99020ce684b8669775bdb26a95a6d5a753c286ac5d001b95eab00c17c, 0x2506b2586551e2f39466784650027a0e8960f0037fc65b0c650027a0e83c00c5d250781969c08065002a119513201f638865002afad86f258009aeb1260940026bac8851ac009aeb42f85d0026bad8ba, 0x9b4422b4000729c51ea190c9fb0a3c7869e2a000070e1a709e51ca0b0ca37fca6002a74c12f9e672070e1a701e0b05b8005ca91e51fca3002be0d147a84782624326000ac6b44a8980026ead13e1e000, 0x280782a1e2298a60001c3869c51ea1a9cc2788cb230a80024d224b31e00019656951601ac00aaa551940000c5d1ac9409065072a151e9c384981e1e229a432a09f2b63c2b90700c008ca438b0ae002af, 0x1c2b9300b12f3869c0788b09295a9d4728c5b941ffa911583c2c000ae238a9790ae0001c51ea11e09f2b4ae002cb232a42b400070e1a7147a85e232c8c23000071471e09f8f09f0001c3869c51ebe, 0x5d90b1419c2d4002e4276a8b2000606805b000029bc5e019801b4822dc16639ab4202c0001ca70ae22c244c12f384360b2c227d816de9e131ee090002b92f4c01c38436a708b0b08e605b7a79e81302c, 0x250b5000992506b25000008a6090340729c2b88ba9d47a84031ae6f178066002ca806d2097f638b716dab4fc5090d95268b295e73668b6095b426c009b17a9d01326d8e2d5b31859f688250940029018, 0x69cdc0014c040cb53e91360ed69c14289375d17820c8442591360005e8140500033a732e599360083600033a732e59934177145ab1b8d80016f61e7f3400066a7f698ce0000da40cb0005fa10b80005e, 0xd17d7aac15c9c6b3a3e85a10a104d7c5dc410c9056f0076bdae6c92425e7c034005301032d4f16e9169c14289375d1781904f42591380000094f5305b3601032e915b9961052349273674ce288ed, 0x583004006f8e8ad6af0c8427487d1f9d3108009b6af108451125810800addbead66d0ca0545d1980832002b73a2b59b51846a020c8009e83aa9e2704ea13484b04c009ea27a9c3a08212a72c012c13, 0xac4e89b6b2410d747a1f1f800008139e83aaf4760f19d60ea10dc3931023202ca519487fcc230c4284c5d004657a46f1f400adaaf1bc711d06baaeacab65bab86f002b29ae6dabc851946b218886259d, 0x664085dc076c8156a1221f42038ac8b067a0743a1d9836767d08ac01085d004651ac6f264852220121400ac5be9b6b240cd678088002b1aca6d3a1bd35d04264862fea39747e784721d4711d25c21400, 0x6c8156a1835cc3c9e876af43a04c7d51ce51982347136afd20b01c7892693d0f6995fe308c31085d004657a46f108009e83a33a732e59902177488076c8156a1731f48530aa48487d00002339739ccb9, 0x2b4ad66eadab16f8e8ade6b4c9315154a52e4a2704931cc884849002b49aeb13a1be9bab6ad6b79b6af5154a52d324c64a2725e405c64089d7f45916a0f7744912400008ce9ccb9664085dd2267407, 0x356018c88d2bc85065dd0f47c004997a21c5183e002077301a0f400a517a0f83da5a9806a9a06800a6e6a06800070e1a7019069c4064004f5428288500147a841d719ff83e661f40019511952574405a, 0x871480f4009c81c2604951c78231304bca88002b2bd541fcf279c4a5187c000029c849aa2be0d01ca708ba55471e0a84899d1ac5a8c4850643d004998744a0001ca71471e08c22e954c12f2a2a1af04a, 0x72e03819c90d435002a42bc4c0f8001241c51c782a2720f666896c9801d92bc3d000024899d070981686baa2be0d29c51c782308ba55304bca8a843e1f1d4aa4d480632234af214197743da7401265e8, 0x9b4c831d17462010f400071471e0a8a708ca548b0d4a37fc7d45435000020729c51c782308ba54a8386a14899d0d2beaa0492606b1687d9c83d9047bae03e9960199a25b2a31214190d4012661d0d400, 0x6fc0a76dec5981200002070e1a7147a8522674782a03517012a903d8f1541fcf2849f3796729e4d55202baf920aa0988904a1ac5aa56ba8c4850640172e04819ca0e001000012661d004009adbe3a2b7, 0x6d9816dc4c7b8360d08d2a03a050fe0481f711c503c0e069c07569f7e819590f998c0f0017a0ec190017a0380e0008e2a4a07912f4c01c3869ca79b7605b6131ee0daa82343a9ca79a8aa754a0d82821, 0x130a84bd307b88d0d83403c0a771fa07c1a71401000a4238a9281e44bd30070e1a729e6d9816dc4c7b8360d0a851ea13f8f83e652331f0029c40840e7629f5926302800238a9281e44bd30070e1a729e, 0x2d995e15b491ab004006e57a0c40a000025301032d4f16e91360dc380ed33a735cc412e4645ca7b66407538fe60c086c8145dc150a00d6bda84899d1367d1081ca70e10048e281b6605b72a43aa79e4, 0xa16732d80100002005a3661240295b6ac290357601060034002e55b9cd6d5c5ab2d829040cb5da9124a7f5c9a518804644040026bac404010000099413d83034006657966a730280053d4c16c015680a, 0x729c22ea71ae736683f665b4245946396d26a57305294b9d721190060a45b819000651aeab4a12dab00fab4120025bab80f000012d80d9cc0e000b901daa034000b0010340b6b5b5490a2028692e0b9, 0x684a508400665b456d3a6ad9018c1f0002c029ad6600b028000082c6100a2e6730fc910059a6d15b6ac1a4344f6d58e5b57102da30a576248a46940a001b96b1972d01a000b51a4b8a140e00c1263d84, 0xa140a364e72441f13d8e425a7569996d0b956e735b5ab18d90290185b80a000020b1842e285028d9244e70057802ccd69da207d9a9cc0c09c2107c005e821084006e57e6b681a1184a142639d4c5e1a7, 0x519480a4ad084004bd30870290008d3c8260001ca708e6d9816dca9a79e41312f4c1ee3d0f687021000022d4692e285038192e41f665a202019000692e40c09c0d6640a568084902107c000042c2e184, 0x6642b040df56c0195d7521d716518a379950c48362cda3adab040006682b3383f5d1703b40b289b50c400665b42e67f9cc2b0000200c6b1a584218dd0198016d9f184290001c51ea1084782a02627e1d, 0xa9e9522c34aa09b0642190c290400d004355000f4ec38040000e03a0e00051ea18487da9038002ac03ead03c000085e0ada20203500002298ae0909b0642107147a843490c2900c6b218659cd9a6ecce, 0xa1a40a0027a0e8130f03bb003d849ff08eca0ec000eec0480199e83a04c3c3946671c2334e247fa690f4000667a0e8130f04b3953608c3b002a151e9c08019000031946baac1ca8547a70a62b824, 0xb20139e8032e4070341f03199004945699a0201a7d9a15bc3d95c721d6484ddb569c420a04a000020042b66a731042c021a203015ae55a069054dda73b2756bcd9108000403b00c6b2ecbf2f0c09683d, 0xa46f7a44d0002c0044b0d42b1299a9cc4b000020b001068109e8130e82352146af47600c6b194696100a21923491e96559d1bc4a336736099a145b46410b12c00040190ecc20dcc30e61348113448e2, 0x251f6170576084f002b73a2b2ad6b6abdf67a1e31c4f53dc7796df31d05c0000252146042bd1d8031941a0adb41a5840a4917a46f6088414d905e13a02c9069c4f0000252146042bd1d8031966f17980]
private def sub_c_0_1 : List Nat := [0x643b3083730c3984ebd1d8031ac652fcbb12a736684f95d5d0f65a5d56d004730ade90a460000020fd9a0403b00c6b2ec193083730c3984cbf4827a04c3a08cf344d12390e2b20891d8653044f2da47, 0x643b3083730c3984c03035759cc3d13e57128000403b00c6b9e8130e823134bb064c20dcc30e6132fd4851abd1d865128609ce5b6684f95c3d579755b65a004700ade90a429000109e8130e82352146, 0x84d13448e438ac8b04891d83c00c6b1945e2504a2fcbb0345c8fe5d9cd756683f6ec310f42b8ce5757cc1608645f40b56178919060a4006e4aa12800008296544a005230d40a0a4000427a04c3a08c4d, 0x4003194066006d2086f5fd8e2ddf66ac9a14257654b29cd9a095b409400008692e04d0198020816638b74e13916cb6532736e0b213c00a140e13400008100648012c299e8130e8233cc3b3083730c39, 0x60cf5d82500002040192003b30cc29e83a04ebd1d8031ac650dc394491308e135194812c291a58413c250348606a735d5e96683f0f46f6d09195cc16088414d905e10b060cf5d8230000213c6938ac8, 0xa40a48d246559d07c0b9cdad6683f665b42455b42d906cc630a4000081a1a58400c6b036735d59a0fc3d665b42465756cc1688256099463829641b3184290010b060a45d8290003f1a48414d905e10b, 0xa4525e0a212c290000b24da712c0017801036730c4836699956c046ac1618c29000021797d68c0b058000180113c06000021a429019800b06d208162ddab141952ca73669b46b10b01800008696101a, 0x188ed609a91bcfd62c8622201b0eca78462000ed191741880030cc2af476b00c4089ddb04600005e2884b17c003f0ff62c5c0005fa0c5b0002a3ad720a800619b33ac500005e0040d9cc310fd7520d71, 0x1b4009c55c0b82e0017a044110023f919581c00022201b0eca7846d0000204019202c10ec031acc33082308806178bb2fe7a0f00e8cc01036730fd7517d78418290f657304ce1345b250e2b20600e865, 0x185e2ecbf9e83c03a331897d0040d9cc3f5d45f5e1060a43d95cc157d9a6644d16e5d12894482bf38ac81803a195a93f58b2186d1bd8215c70b16c6b0c110da3770e2c87a1646d1d5542e98a6398563, 0x2fe7a0f00e8cc291403105c046506c0157d0100004019202c10ecc3308230880617801035711345b9ccce00c6b2ecbf9e83c03a330a45c669991886d05804010000081006480b043b00c6b30cc208c22, 0x2ecbf9e83c0040e036339cd75668ce0f59995d5b304291402a011725b8925c594015ab01000008db6700536985014009b6b1024050001006480b043b30cc208c220185e0040d9ccce6699956c031acbb, 0x9adbe3a2b49b6b69baaf2e8be551dd120591e47a76447161fd0c000ac1b92d17b0c16f5dc6a568a269c90025a153e7b1446e6ac09000cf24d765b98913809000100ec031ac19202c130cc208c220185e, 0x160470002c180c330a7a0e8760c06b2ee5d1299a0216f0041a09ec3478480c000008606899a9cc0c09da12916f9e83a04e2d11c4844a328562c8f956932442f427000139ea4f91472120006e55711c00, 0x6899a9cc0c055a85bc1a11c32174651acde2ec997aa5d4787e8a07211c0030cc29e83aaf4760b0010685a11c4874847002af9b854120009ae6d6f8e8ad2b69baaf168ba2f90e43d54774591e47a7f5d9, 0x9cc0d069222e4071055a5f409675235e01469c3503015ae4ec6acff5d90500c6b021a10f65744094482bf38ac81827a0eabd1d9334d62c0d9f58043011c3000002b2ac330cc22267a0e8130042c0ac08, 0x2644a9764ba9616045c30b42ea9a6277c478ea353196a9696108000308c31827a0e8320f17611cbd8c1d1138470015c5644e0015c544470027106c1b0000204019202c10ecc33082308806178040ad9a, 0x675235e01469c3503015ae4ec6ad053fda85d8031ac086843d95d102ee5d12894af476b16c6b0df50802708000008139e83c8de2c92a6930cc2082c1088e2b229c1803a6ad760c85d1946b3781b2ecbf, 0xb9105765e4cf365705e05309c0004019202c10ecc330823088061789404ebd1da7a00c650c24ab16c6081f51bc200000204019202c10ecc33082308806178040ad9a9cc0d069222e4071055a5f409, 0x31a10243d95c721d64801c001799a9cc0d0216f5693769db50a04202400008100ecc3308199e83c00c6b202c108c220185e2fcbb0102b0695a668089cd6f104b901c0d684208cc2748d246b59d02404, 0x6683f338310f5991702a95d5b57cc1025ab6cd820146462d7d21a170bd58740030017a0cc09000100ec049240617894481c78bc1919abfaf47604c8939624996c87da7a00c350ac1a668089cd6f2e407, 0xe613014000eaa151e9c06478298a82c424a548baa03801000008031946b0403c9e876af4130643b224048bce519a49afd20019c7178948904a2fcbb9965db06c87d86f01c011340e0345b8ce735d429, 0x6099223c1762d6e25417001a56cceb0640000a6f600100000215844654090000330cc201e110dc39840070000330cc25259b8400700003070050eec0308c30c8060001c0ecc330abd1da49776c108837, 0x9ccce6699956c19178319fc3f1345b0e8040703b016c001c76af4c3309d21200605d945c59117d384e578081ab14925171a93f58b23d9c11844964170000253c2a185a308000648174e0836441700002, 0x463973d69044006e4ab09c0000c1c1dabd0ecc3309d225865666570645e02c3c0ea2e08a9f97423b0c660463073d580880000c23881cf3e82f94c23001585b25308c006e4b008800571500640000c02, 0x748961ac650eabf482c00c9003444601c5706c11b048022a65199c7874110000307076af43b30cc2748961945e036736699995c19482bf02c8904c3c0c4ce9fc3f5d43a088ac09c678d25d88c23b0c66, 0x68d712884b04c0000c1c1dabd0ecc3309d22583a016c001c5795c4f1780d9cc31190651345b038cba4a930441650c110000313c5e039ae036730c4645f40b661060584d16cce2105c07076af43b30cc2, 0xfc2b6d06961025244130000413c5e0357505c110440000c3a0703b016c001c76af4c3309d22586513c5e03673669990c44d16d75038642105795c1162c136b8165f4561b18a5c4fd044000085e50c55, 0xac0a48d246740a000030083a0100607076af43b30cc274805b000712065024100440d068139cd826683f335990adb45c17856c696112523d8c05990694833f5710440029c185d8160000d06a735d59a, 0x803028110043a0101c0ec05b00071dabd30cc274848195a2018090401a6084595d43684436642b6d0b99cd710fc25aec1700003008110043a0100607076af43b30cc274805b00071206502410020cd, 0x30dd201c4819409040110041a029a26084595d1150da105d9a9cc410548414d6e674cf0100000c0204401029a205d9a9cc0c0543a0100607076af43b30cc274805b0007120650241007d8364ca205400, 0x700c0984418000110540384017000049e415000049c811000070240302810001be3a2b79acc73221102800019470240001aa101c000141c018000127a0140000c020e8040700501876af43bb00c2, 0x5c052b8220001003c1f0001f0880f03c000900f03c0008c1baac24000191ac230000606d400880006c044ec1f000191941b00018018980640005c050901800005298170001005c10000172bdb706017, 0x224c02d000021780b334a2609b5210641002b0a800060340a40007c100a42a0b410000230193f0b4000099f0a8000940509028a802900027014a80a0000106809c00088050908b0940001a9c09000, 0x29fc8451445d19314ca83c3300002070e1a7147a842c0041a238a06d9816dd070ea9e7904c9ca794bd307baa20d8981945a8c9404edd60c8000081c260654829c5013b75830000063842f000224bc2e, 0x729c51ea1069201249816833a90af0f826232caa55ff9c830a8a3209800126a8482be0981c51ea1792951f5ee9c830b26a28c8260001c2606baf83451ea18483090c3326433002b76fa6dad0e8ad66b, 0x6757890a7307123364121040cae5af614ea07000070892a01c0001c51c1d934a92cc1c00002070e1a7147a84010b02b021a20c8267889e28d2f22c1d719ff8481e456a483c1d000020042c0ac0868832, 0xbc270902a178810700e190cb68e920c00a909264012ba4deb07000ada6eade6d6f8e8ad66b02944515fb84117460c932a0102800010280082d054110b805064220602a1781a04c350ac530c15a669ad, 0x2249c1d000170142105c0006cef06c00008190882905c0702404014280605e0a81c60808285990ad9256c12076430c01c00002655a353dab6cd0a074000082800c09010070b4150442e0882306005, 0x100900c0a00c000a406094060002a0a02c0960909400062a80b00008a950a80001941018000113c0a40008cee07800066570740006c170741e084269681b0001808d2b0980008c2249821000184b01e, 0x542d9080900002674070005e0182b668085bc060001c178011340e0345b32e73a499a0fe7f339995e02056d946cdab645714e45249538171a93f58b23e9306c1d0780605c0301006000234000400007, 0x2a9203c030242101026a4c0500c00090270bc057ac050000268c0a000061781a04c350ac5303d5a669ad01d7800c099cd23050d9028111040cae5a76bcec01c000602206412044000645a028000b811, 0x140004002334040000107c0200800009a20080000c0113c010001f178030d43100673034030005e00c0b334a269db50116f3419a3b42b00c001780302ca26d484190400ac040005e0188101c0e190cb, 0x28b902000020016d0010000902dab02c000295b02c0002199028000400202008000090292502400040010680a00007011780240001407364070001001e8501c0000c062e007000031a4060000407c0a, 0xb00405008630040001c045c0020000100c0664001000090040202016004000227302000]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1
private def sub_pt_1 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0x68063000290630007e14b0007a04b, 0x1002d18b000573630005716300037163, 0x1401728b0c02d28b0c02728b0c01728b, 0x1402748b1802d38b1805338b1801738b, 0x4d4710004947101405948b1401b48b, 0x5d4710005947100055471000514710, 0x498710005967100051671000496710, 0x5987100055871000518710004d8710, 0x49c7100051a7100049a710005d8710, 0x49e710005dc7100059c7100051c710, 0x4a07100059e7100051e710004de710, 0x5a4710005a071000520710004e0710, 0x568710005e671000526710005e4710, 0x514810004d481000494810005aa710, 0x496810005d48100059481000554810, 0x5d68100059681000556810004d6810, 0x55881000518810004d881000498810, 0x49c8100051a8100049a810005d8810, 0x59c8100055c8100051c810004dc810, 0x55e810004de8100049e810005dc810, 0x5a481000560810004a0810005de810, 0x568810005e681000526810005e4810, 0x494910002d4910005ea810005aa810, 0x516910004969100039691000514910, 0x49a9100051891000498910003d8910, 0x51c9100049c9100041c910003dc910, 0x5a4910004a09100051e9100049e910, 0x496a100056891000526910005e4910, 0x518a10004d8a1000596a1000516a10, 0x5e4a10005a4a10005d8a1000598a10, 0x5aaa1000568a10005e6a1000526a10, 0x4dcb100049cb100051ab100049ab10, 0x5a4b10005dcb100059cb100051cb10, 0x568b10005e6b1000526b10005e4b10, 0x4a0c100055ec100051ec10005aab10, 0x5a4c1000560c1000520c10004e0c10, 0x568c10005e6c1000526c10005e4c10, 0x4a0d100051ed100049ed10005aac10, 0x526d10005e4d10005a4d1000520d10, 0x55ee100051ee100049ee1000568d10, 0x4e0e10004a0e10005dee100059ee10, 0x526e10005e4e10005a4e1000560e10, 0x5a4f10005aae1000568e10005e6e10, 0x568f10005e6f1000526f10005e4f10, 0x527010005e5010005a5010005aaf10, 0x5ed210005ab01000569010005e7010, 0x456618005d46180045461800569310, 0x45e6180045c6180051a61800458618, 0x56661800526618005e461800460618, 0x5ea618005aa61800568618005e6618, 0x554818004d481800454818005ec618, 0x55a818004da8180045881800456818, 0x4de8180045e8180045c8180059a818, 0x5de8180059e8180055e8180051e818, 0x5e6818005668180052681800460818, 0x5ec818005ea818005aa81800568818, 0x5d49180059491800554918004d4918, 0x5969180055691800516918004d6918, 0x51a918004d8918003d8918005d6918, 0x51e918004de9180055c918004dc918, 0x520918004e09180059e9180055e918, 0x5a4918005e0918005a091800560918, 0x568918005e691800526918005e4918, 0x4d8a1800458a1800456a18005aa918, 0x5eca18005aaa18005e6a1800566a18, 0x566b180045cb180051ab18004dab18, 0x460c180051ec180045ec18005aab18, 0x59ed180051ed18004ded1800566c18, 0x520d18004e0d18004a0d18005ded18, 0x5aad18005e6d18005a0d1800560d18, 0x5ece1800566e1800460e180045ee18, 0x567018005ecf18005aaf1800566f18, 0x5ed218005ed018005ab018005e7018, 0x454520005ed518005eb31800569318, 0x55452000514520004d452000494520, 0x45852000456520005d452000594520, 0x51a520004da5200049a520003da520, 0x51e5200049e5200045e5200045c520, 0x5e4520005a452000460520005de520, 0x568520005e65200056652000526520, 0x454720005ec520005ea520005aa520, 0x456720005947200051472000494720, 0x45c7200051a7200049a72000458720, 0x51e720004de7200049e7200045e720, 0x5e4720005a4720004607200059e720, 0x5aa72000568720005e672000566720, 0x4d492000494920005ec720005ea720, 0x5d4920005949200055492000514920, 0x55692000516920004d692000496920, 0x51892000498920005d692000596920, 0x49a920005d89200059892000558920, 0x51c920004dc9200049c9200051a920, 0x4de9200049e920005dc9200055c920, 0x4a0920005de9200055e9200051e920, 0x5a09200056092000520920004e0920, 0x526920005e4920005a4920005e0920, 0x456a20005aa92000568920005e6920, 0x5d8a2000458a20005d6a2000516a20, 0x4dab200049ab20005eca2000566a20, 0x566b200045cb200059ab200051ab20, 0x51ec200049ec200045ec20005ecb20, 0x49ed20005ecc2000460c200059ec20, 0x4a0d20005ded200059ed200051ed20, 0x45ee20005a0d2000520d20004e0d20, 0x460e20005dee200059ee200051ee20, 0x5ecf2000566f20005a4f20005ece20, 0x569320005ed02000567020005e5020, 0x49462800454628005ed520005eb320, 0x49a628004586280045662800514628, 0x49e6280045e6280045c6280051a628, 0x526628005e4628005a462800460628, 0x454828005ea628005aa62800568628, 0x59482800554828004d482800494828, 0x49a8280045882800456828005d4828, 0x45c828005da8280055a8280051a828, 0x51e828004de8280049e8280045e828, 0x460828005de8280059e8280055e828, 0x56682800526828005e4828005a4828, 0x5ea828005aa82800568828005e6828, 0x596a2800496a2800456a28005ec828, 0x5e4a28005a4a28004d8a2800458a28, 0x5eaa28005aaa2800568a2800526a28, 0x45cb280055ab280051ab280049ab28, 0x568b2800526b28005e4b28005a4b28, 0x460c280055ec280051ec280045ec28, 0x5eac2800526c28005e4c28005a4c28, 0x4a0d280059ed280051ed280049ed28, 0x5e4d28005a4d2800560d2800520d28, 0x45ee28005aad2800568d2800526d28, 0x5e4e28005a4e2800460e280049ee28, 0x5a4f28005eae2800568e2800526e28, 0x5eaf2800568f2800526f28005e4f28, 0x56702800527028005e5028005a5028, 0x569328005ed228005eb02800569028, 0x4d473000454730005ed528005eb328, 0x45873000456730005d473000514730, 0x45e7300045c7300051a7300049a730, 0x4607300059e7300051e7300049e730, 0x56673000526730005e4730005a4730, 0x5ea730005aa73000568730005e6730, 0x516a3000496a3000456a30005ec730, 0x518a30004d8a3000458a3000596a30, 0x526a30005e4a30005a4a3000598a30, 0x51ab30005eaa30005aaa3000568a30, 0x5e4b30005a4b300045cb300055ab30, 0x45ec30005eab3000568b3000526b30, 0x526c30005e4c30005a4c3000460c30, 0x51ed300049ed30005eac3000568c30, 0x5a4d3000520d30004a0d300059ed30, 0x45ee3000568d3000526d30005e4d30, 0x59ee300055ee300051ee300049ee30, 0x526e30005e4e30005a4e3000460e30, 0x5e4f30005a4f30005eae3000568e30, 0x5a5030005eaf3000568f3000526f30, 0x5ab0300056903000527030005e5030, 0x5eb33000569330005ed230005eb030, 0x5d6a3800516a3800456a38005ed530, 0x51ab38005eca3800518a3800458a38, 0x4dec380049ec380045ec380045cb38, 0x460c380059ec380055ec380051ec38, 0x51ed380049ed38005ecc3800566c38, 0x4e0d38004a0d38005ded380059ed38, 0x49ee380045ee38005a4d3800520d38, 0x59ee380055ee380051ee38004dee38, 0x526f38005a4f3800460e38005dee38, 0x5eb33800569338005ed238005ecf38, 0x556a4000496a4000456a40005ed538, 0x49ab4000558a4000498a4000458a40, 0x49ec400045ec400045cb400051ab40, 0x59ec400055ec400051ec40004dec40, 0x4ded400049ed4000460c40005dec40, 0x4a0d400059ed400055ed400051ed40, 0x4dee400049ee400045ee4000520d40, 0x5a4f4000460e400055ee400051ee40, 0x569340005ed240005ecf4000526f40, 0x4d6a4800496a48005ed540005eb340, 0x5d6a4800596a4800556a4800516a48, 0x5d8a4800558a4800518a48004d8a48, 0x5e6a4800526a48005e4a48005a4a48, 0x51ab480049ab48005aaa4800568a48, 0x55cb480051cb48004dcb480049cb48, 0x526b48005e4b48005a4b480059cb48, 0x49ec48005aab4800568b48005e6b48, 0x59ec480055ec480051ec48004dec48, 0x520c48004e0c48004a0c48005dec48, 0x5e4c48005a4c48005e0c4800560c48, 0x5aac4800568c48005e6c4800526c48, 0x520d48004a0d480051ed480049ed48, 0x49ee4800526d48005e4d48005a4d48, 0x4a0e48005dee480055ee480051ee48, 0x5a4e4800560e4800520e48004e0e48, 0x568e48005e6e4800526e48005e4e48, 0x526f48005e4f48005a4f48005aae48, 0x5a5048005aaf4800568f48005e6f48, 0x569048005e704800527048005e5048, 0x5ed54800569348005ed248005ab048, 0x566b5000526b50005e4b50005a4b50, 0x5eab50005aab5000568b50005e6b50, 0x526c50005e4c50005a4c50005ecb50, 0x5aac5000568c50005e6c5000566c50, 0x569350005ed250005ecc50005eac50, 0x5e4d58005a4d58005ed550005eb350, 0x5aad5800568d58005e6d5800526d58, 0x566e5800526e58005e4e58005a4e58, 0x5eae58005aae5800568e58005e6e58, 0x5eb35800569358005ed258005ece58, 0x526f60005e4f60005a4f60005ed558, 0x5aaf6000568f60005e6f6000566f60, 0x5e5060005a5060005ecf60005eaf60, 0x569060005e70600056706000527060, 0x5ed260005ed060005eb060005ab060, 0x5a4f68005ed560005eb36000569360, 0x568f68005e6f6800526f68005e4f68, 0x527068005e5068005a5068005aaf68, 0x5ed268005ab06800569068005e7068, 0x526f70005e4f70005a4f7000569368, 0x5aaf7000568f70005e6f7000566f70, 0x5e5070005a5070005ecf70005eaf70, 0x569070005e70700056707000527070, 0x5ed270005ed070005eb070005ab070, 0x5ed278005ed570005eb37000569370, 0x5ed280005ed578005eb37800569378, 0x9906201005ed580005eb38000569380, 0x99462010b9062010b1062010a906201, 0x99882010b9462010b1462010a946201, 0x9ca22010b9882010b1882010a988201, 0xb5222010b4e22010aca22010a4a2201, 0xac883010a48830109c883010bd22201, 0xa1ca301091ca3010bd083010b508301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b50a3010ac8a3010a48a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x9a0c4010920c4010bd0e3010b50e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4cc4010ac8c4010a48c40109c8c401, 0xa49040109c904010bd0c4010b50c401, 0xbd104010b5104010b4d04010ac90401, 0xba4e5010b24e5010aa4e50109a4e501, 0xaa5060109a506010bd0e5010b50e501, 0xac9060109c906010ba506010b250601, 0x9a507010bd106010b5106010b4d0601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xaca29010a4a290109ca29010bd10701, 0x72883110bd229010b5229010b4e2901, 0x7ac8311062c83110828831107a88311, 0x728a31106a8a311083c831107308311, 0x62ca31109a8a3110828a31107a8a311, 0x734a3110730a311082ca31107aca311, 0x9b943110bb543110ab54311083ca311, 0xabd43110bb943110b3943110ab94311, 0xb4143110ac1431109c143110bbd4311, 0x9c163110bbd631109b163110bc14311, 0xbb583110bc163110b4163110ac16311, 0xb41e3110bb9a3110bb9831109b98311, 0x828c41107a8c4110728c41106a8c411, 0x6b0c411082cc41107acc411062cc411, 0x7354411083cc4110734c4110730c411, 0x9b944110bb544110ab5441109b54411, 0x83d44110bb944110b3944110ab94411, 0x9c144110bbd44110abd441109bd4411, 0x83d64110bc144110b4144110ac14411, 0xbbd64110b3d64110abd641109bd6411, 0x9b58411073584110b4164110ac16411, 0xb39841109b984110bb584110ab58411, 0xbb9a4110b39a4110ab9a41109b9a411, 0x73545110bc1e4110b41e41109c1e411, 0xbb545110b3545110ab5451109b54511, 0xbb945110b3945110ab9451109b94511, 0xb3d45110abd451109bd4511083d4511, 0xb4145110ac1451109c145110bbd4511, 0x83d65110bb165110ab165110bc14511, 0xbbd65110b3d65110abd651109bd6511, 0xbc165110b4165110ac1651109c16511, 0xb3585110ab5851109b5851107358511, 0xbb985110b3985110ab985110bb58511, 0x9c1e5110bb9a5110ab9a51109b9a511, 0x73546110bc1e5110b41e5110ac1e511, 0xbb546110b3546110ab5461109b54611, 0xbb946110b3946110ab9461109b94611, 0xb3d46110abd461109bd4611083d4611, 0xb4146110ac1461109c146110bbd4611, 0xbb166110ab1661109b166110bc14611, 0xb3d66110abd661109bd6611083d6611, 0xb4166110ac1661109c166110bbd6611, 0xab5861109b58611073586110bc16611, 0xbb986110b3986110bb586110b358611, 0xbb9a6110b39a6110ab9a61109b9a611, 0xbc1e6110b41e6110ac1e61109c1e611, 0xbb94419093944190bb5441907354419, 0xabd441909bd4419093d4419083d4419, 0x83d641909316419094144190bbd4419, 0x7358419094164190bbd6419093d6419, 0xbb98419093984190bb5841909b58419, 0x728e51906a8e5190a41e4190941e419, 0x7ace519062ce5190828e51907a8e519, 0x734e5190730e51906b0e519082ce519, 0xbb545190ab5451907354519083ce519, 0x83d45190b39451909b9451909394519, 0xbbd45190abd451909bd4519093d4519, 0xbc145190ac145190a41451909c14519, 0x83d65190b3165190a31651909316519, 0xa4165190a3d651909bd6519093d6519, 0xb3985190a39851909b585190bc16519, 0x73547190bc1e5190941e5190ab9a519, 0xb3947190a39471909b9471909394719, 0x94147190bbd4719093d4719083d4719, 0xbb16719093167190bc147190ac14719, 0x73587190bc167190bbd6719093d6719, 0xab9a7190bb987190a39871909398719, 0x6a906210bc1e7190941e7190bb9a719, 0x62d06210829062107a9062107290621, 0x731062106b10621082d062107ad0621, 0x9b5462107354621083d062107350621, 0x9b946210bb546210b3546210ab54621, 0x9bd4621083d46210b3946210ab94621, 0xac146210bbd46210b3d46210abd4621, 0xab1662109b166210bc146210b414621, 0xabd662109bd6621083d66210bb16621, 0xac1662109c166210bbd66210b3d6621, 0xab5862109b58621073586210bc16621, 0x9b9a6210bb986210ab986210bb58621, 0xb41e6210ac1e6210bb9a6210ab9a621, 0x9b948210ab54821073548210bc1e621, 0x9bd4821083d48210ab948210a394821, 0xb41482109c148210bbd48210abd4821, 0x9bd6821083d682109b168210bc14821, 0x73588210b4168210bbd68210abd6821, 0xab9882109b988210ab5882109b58821, 0x729272906a927290b41e82109b9a821, 0x7ad2729062d27290829272907a92729, 0x83d27290735272906b12729082d2729, 0xbb547290ab5472909b5472907354729, 0x83d47290b3947290ab9472909b94729, 0xa41472909c147290abd472909bd4729, 0x83d67290bc147290b4147290ac14729, 0xb4167290ac1672909c1672909bd6729, 0xab5872909b58729073587290bc16729, 0xab9872909b987290bb587290b358729, 0xab9a72909b9a7290b5187290b398729, 0x73549290b41e72909c1e7290bb9a729, 0xbb549290b3549290ab5492909b54929, 0xbb949290b3949290ab9492909b94929, 0xb3d49290abd492909bd4929083d4929, 0xb4149290ac1492909c149290bbd4929, 0xb3169290ab1692909b169290bc14929, 0xabd692909bd6929083d69290bb16929, 0xac1692909c169290bbd69290b3d6929, 0x9b58929073589290bc169290b416929, 0xab9892909b989290bb589290ab58929, 0xab9a92909b9a9290bb989290b398929, 0xac1e92909c1e9290bb9a9290b39a929, 0x729283106a928310bc1e9290b41e929, 0x7ad2831062d28310829283107a92831, 0x73528310731283106b12831082d2831, 0xbb548310ab5483107354831083d2831, 0xabd4831083d48310bb948310b394831, 0xab168310bc148310b4148310bbd4831, 0xb3d6831083d68310bb168310b316831, 0xbc168310b4168310ac168310bbd6831, 0xbb588310ab5883109b5883107358831, 0xac1e83109c1e8310bb9a8310ab9a831, 0x9b54931073549310bc1e8310b41e831, 0x9b949310bb549310b3549310ab54931, 0x83d49310bb949310b3949310ab94931, 0xbbd49310b3d49310abd493109bd4931, 0xbc149310b4149310ac1493109c14931, 0x9bd6931083d69310bb169310ab16931, 0x9c169310bbd69310b3d69310abd6931, 0x73589310bc169310b4169310ac16931, 0xbb589310b3589310ab5893109b58931, 0xbb989310b3989310ab9893109b98931, 0xbb9a9310b39a9310ab9a93109b9a931, 0xbc1e9310b41e9310ac1e93109c1e931, 0x829283907a928390729283906a92839, 0x6b12839082d283907ad2839062d2839, 0x7354839083d28390735283907312839, 0x9b948390b3548390ab5483909b54839, 0x9bd4839083d48390bb948390b394839, 0xac148390a41483909c148390abd4839, 0xab1683909b168390bc148390b414839, 0xabd683909bd6839083d68390bb16839, 0xac168390a41683909c168390bbd6839, 0x9b58839073588390bc168390b416839, 0xbb988390b398839093988390bb58839, 0xbc1e8390ac1e83909c1e8390ab9a839, 0xb3549390ab5493909b5493907354939, 0xb3949390ab9493909b949390bb54939, 0xabd493909bd4939083d49390bb94939, 0xb4149390ac1493909c149390bbd4939, 0x9bd6939083d69390ab169390bc14939, 0xb4169390ac169390bbd69390abd6939, 0xbb589390ab5893909b5893907358939, 0x9b9a9390b3989390ab9893909b98939, 0xac1e9390bb9a9390b39a9390ab9a939, 0xb3549410ab5494109b549410b41e939, 0xbb949410b39494109b949410bb54941, 0xac1494109c149410bbd49410abd4941, 0xb3d69410abd694109bd69410bc14941, 0x9b589410bc169410b41694109c16941, 0x9b989410bb589410b3589410ab58941, 0xbb9a9410b39a94109b9a9410b398941, 0x621820005a1820004a1820b41e941, 0x639820005b9820004b9820006a182, 0x5c202000542020004c2020006b982, 0x432820006d2020006520200064a02, 0x632820005b282000532820004b282, 0x5c282000542820004c2820006b282, 0x4c3020006d2820006528200064a82, 0x6530200064b020005c30200054302, 0x5c382000543820004c3820006d302, 0x4c10a0006d3820006538200064b82, 0x6510a0006490a0005c10a0005410a, 0x5328a0004b28a0004328a0006d10a, 0x4c28a0006b28a0006328a0005b28a, 0x6528a00064a8a0005c28a0005428a, 0x5c30a0005430a0004c30a0006d28a, 0x4a1920006d30a0006530a00064b0a, 0x4c2120006a192000621920005a192, 0x6521200064a120005c21200054212, 0x5c39a0005439a0004c39a0006d212, 0x4c32a0006d39a0006539a00064b9a, 0x6532a00064b2a0005c32a0005432a, 0x5c3aa000543aa0004c3aa0006d32a, 0x40006d3aa000653aa00064baa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0xde4000000f4000000e4000000cc, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0xf1c00000f0400000ef400000e94, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xff400000fec00000fdc00000fd4, 0x102c000010240000101400000ffc, 0x10540000104c0000104400001034, 0x109400001084000010740000105c, 0x13440000132c000010b4000010ac, 0x13a4000013940000137400001364, 0x13d4000013c4000013bc000013b4, 0x13fc000013ec000013e4000013dc, 0x177c000017740000176c00001764, 0x179c000017940000178c00001784, 0x17d4000017c4000017b4000017a4, 0x15d000017f4000017ec000017e4, 0x3fe0000023d0000031d000000ee, 0x4de0000046d00000515000004a5]
private def sub_c_1_0 : List Nat := [0x7181c1e9800e00f4de93d2001c01e93d4626f480039017bc1c003d7625c1800705722f5c003906281c9c8800e00f59ebb1262800380312628f5189000718e35c8000dfae41c88bc71a0037eb8c71ae385eb8c001c01eaf05, 0xdfdbf35deac001aaf546acd75ab0006acdfdbf35ceac001c037eeb8d5800354efed5daac006ffd55aa756ea9001bff556a9d59aa4006ffd53aaf55000df9aa354eaad520037e6a8d53aa4006fcd51aa0006fd71ef50003d2, 0x1aaf7f6a9d5faa4003d4e0ee475cf05d75aec003d2305ae80038a705ab75c800712e0465ead001ab5cbb97001afdcbb97001ab7606b8001ab75feae000e31e96acd7dab4006acdfbc035eeac001ab3546abd79ab0006ac, 0x1bfc200031430db00003bf7908c5188007a4e3038871000e305e6bd000f535deb3d78001c8f05625ab9ca397d5fad0dfbc23b5ac1daeb2744f3470eb3000e401b6b2000ee5e41ddd6000354eb2d67abc006abdfdaa7586a9, 0x1bdc15d1bcd624f4dea70770a045dca9c778f2ced011001b0008a1d780ef0aea34e18eb15f811000e4385f0c000c503915b53aa71e83c80b5c2c006ffd5604408800628e4384f0a0001c87f184701c24006aed8056de4ba3, 0xdffb1761000d85bfb546c4d8400355efcd85b0f61000e01bf7616c2000e302c058000e301a70c00004760144731c286f705624f4dea708534f41de9df28af01c51c21bc001de3cb28c16c70383e1000357397e10e8b85129, 0x717b15d3bb537c6c5c039e71032363000d9a563623bc796787628007a460f62000d85b3361000d85b2f61800718f4b616cad84003616fde01b2761000d85bf355ec8d84003616fed51b1f61000d85aab7fec6d84003616aa, 0xd6dad4006c3722ec13a3883086c5c9bb4728ed470bb0000c50c2184000e45ea3b00ba77d61385784615c4380190ec000391d8ced4d91b12baec1c03b34e63f9d895b74c3807fbc27600018a0fe1fc00361ec27a9af4e1275, 0x361b006f3bad6ce149512974c0d4aeb831bc001c603506a00383bd4710f4f5ef0ce0aeede50580bbb0f613c04e8ec1c5ec5d6c00361b917a9af757ba7760e2dc1a74198e21ca1842b2e4c7f38474250b5bb9ed6aec0006b5, 0xf48c18ff70660c003c17948cf648007a9af408ac1580ee0d91b176ee202c6c8768e1f620c9784b000005d1bee05c2946d900018a3131bc003600111bc56de4bba3b9b1dea3d3e18eede51df022001c8eb2773b1c00011, 0x705c378770770a51b8415d7460d5c3f08000f487e70e00038066bc2e1a00365bb80b6381c1ecc000e402d6cb000045ea3d3d7bc146f0fe580f01e4ec90b1b0f61393d9a60f863bbd8ae0dc58e0d94f2d60000792f011a6ca, 0xe1eeeb88000d52a70aceb1725c3c0012a252e9b58800d53ac7548007181642c800d7af51c8871796f081ba3174204766000022b01c8f057a7b30d938a705c206ff0d022000808cb781c34002c0723c15893d3023b30d938a, 0x746a71dcbc83b9c54003d3705c39ea707d72e281af12e2656008b92e28001e9bd4722f21891b2362519db3bc4620dde13871c9c4c003837163378900076cedf65f11001abb5c6bdd98f502d859e0ee45e46c170bc1759101, 0x794e0dc3f0906851b5fba277456c1a0007a6f5383eb9704e2b889b1e25c59c292b1c4e59db8e1e22001e9bd4722c4b8a94206eee78b000778f2cf0715000f4dc13d4625c45610e2797c57888007a6e0b873d4723c1dc2f14, 0xe00e34c303471e1c9eab12784f2f85a317740d81a000e00c50c30727aac49e13cbd940d8ee3ab7726c81bb8306c0018a70030c1c82d3d5624f09e5a7546af01e80362b6ee5dd1dc06c003563d2e00c50c338dd7c1c05e3d5, 0x798e4dc2858256f29c18bc30c001cbeaed88501de38753a4a9d18bc000e401c038001ab9c03a12b2168003d37a9c1dc292b7066c9c5034e1a3881b0007a6f5383b8ad5a4af86f113600d1db2c1068001c60340680037eb14, 0xc48a31b1779ab35f0007a6f5383b85705c3b5cb91e28e8d4e3c874204756000e24e2dc19282567711a8003b8e45c0388192770007057a6e2b5d392e10325df9dc001abb88036e0ae446f3d4774169600fe744a6cad838, 0x285c49c5b832504af84f05772c49e9959714e8f5d187d5ef278aa2e463ad38439c25000095928722f51c23d3e103f87f8c9782e4c2c0e4d84f0de5ecd45dc2400235364519c392bd7dc15c8b80711c207f8c976cf08726bf, 0x79ae8f8a710000874a338b759af42cbd4723b2ddcbb32b3c50003d3d78619ea391d5c4ac80f10d9816f581e077fc4788000780f2518711000e5f85b83d66518c3710000e1dc1940e1600357186251b302cebf001afcd89b0, 0xd5dc15893d3778f5383f14e2ea701beb270ee88958e3200e09c33c2774330a2b89e300018a100200003573c874237f8b800d5ce8f83b91703c15893bc538f21d0811e28001e9bd4d5dae1cbebc30dafd0eec174fb1cdff10, 0xd7bc6f82b8170a16b840fe744a6cadbcc726160c1bcae2aa778e0007a61741cbcae36001cbf057a6f51c138630e86f8c0e0e34001e9bd4723c438a7182023838c800723c15893bcd5cf276529c784f21d085b1c0e1c70000, 0x742568c2943779c78003917a8f4c6f6aed70e5f60f0b0b0f29e0a33254e01c205a01aeeb8e800d51bfc0680d001ab9d1f1c466f0119800e38e478a71de3800382bd37a9c1d896ae746e150ef15772a738e800d5ce8dea3d3, 0xe3e0038d391e3af535ef1a001ab9c8bd4e3bc7c2c720707c856012a798ecdd1959e3a0006f391700e10a105a775c8400391363c79d9ac0e40001cbeaee3babf5a3917a8f4de0a727166c8d8f1e76cb038f800d5ce45c0384, 0x723c9c00725d79c98003d3e0ae47928007afc8f920007a7c678ff22d79c8c0071a624f4f90bbc7a80df9100072fab9893d37a8e09c370727e86dc0b8970eef0950cc742e49c595ae420038ff05723c75ea6bde400038cf1a, 0x704e1b8394570a770003911bcf51e9ebde18eede5058d87b09d3eced8bb3dc5b83e5477d0f3c0d94708663bc3b860ca1384384001ea3d379416361bba73c4a9c03a42b3ca800707e41c9393381e5038394800e4fc5f94000, 0x70c51f97000723c1480bc9e1bacb88a9c78bac4eeb9ce5a001c138628fcb000071d7a0d5ea3cbe0ee442ceb9e0ae9f5d1c200070b82bd37a8771c138630fae8a2bba2b9cac08929790e975915c001aa5c93a42b3cac003d4, 0x1bceedd2a1e774ec01c15b713cc00015c385c314d3d4705c1dc8957703c1754eaf74ec4b5a3bc797cb3968e3707cbc0072e723c15e985957fac396b8270c51dc18cc780ea8c3f2d000e4782bd3624f082cabf717ac396b82, 0x70efb99800e62e0783bd47a7c3382f321fcf25d2838e6200382b917a9c31ddbca0ba77dc2f320004a49538370fcb1e9f0c777cc50f3bae62001cd3a528e0e1c13897a7b2782858e61b0f616c5e62001c8bd40b1aa5c9bd3, 0xe6c87b9b800534a71d2bba201cd800391e0ac4b54bbc06aa69c392b25438dd239278456917231199b2dd7bb8361cd4001c27a7c15e53910b0e1361ec274fb3b62ecf716e0f998cc780e242ef34000e079939e793b290f21c, 0x17a001c0b89190eb8003147201cc398002b870b98b9a749cd1ea382e0ee4759381713c15d2b12d7432b54eaf74ee49d76b47385079c3c9e22a71dfbbe79677465000704f51c8f05d75ac9d2f351c3cdde83d157fce000386, 0xe0ae45ea70c776f282c6c3d84e9f676c5d9ee0dcf12b2b8000ae72f19437839f05702f4c803d4704e975d6b2d8faa757ba4791ad1d76cb73aeb45e8ca000e337eb907a41c1c78bd282871c9b85304e29c13b7196404713c0, 0x75a32b9c73900070b82b127a7c39ea707702e2756eb92024af5d387d5ee9f97bc5796f091a1c3775ce0007057a6f5396eb057eb04f03c57748c1e2800d69ad4dfeb778476b9780006a8b86538f75a000ae12871e000c3036, 0x4e5ad5d939c18fcf800391d61acb83b81713ac53a39c77e7779e800624f4dea391e72f2c65738e7416c2cbbf74e9d02f3c4e7800038ebd06af2f8abd4584179c8b85e0baeb9d8340bc001e9eba705cec00036251ce80022e, 0xe81ae5c0bb52024002cb8674ae89c5947534ef0a38001bceff82bd330fb01c5382e7e32f89b99e8000139a75765cfc006a9d5ef246f3bf791c15e9bd46241cdc4987d80e29c1393e1ae65d1f13e240ddde3cb43a165e26b7, 0x715aeb54f3d30fd05c31dc43dc3ddd739000f4f9e272715ae9ea391625ce5de3cbd61ce8c3f3e0b6165dd3b32b3d0400391e0ac481af15778f2f5805b0b251dd9959e7c001e48dee0af4dea3c8d64efd89073d53cf93a3c2, 0xe77aa5c3312784e479b230779ac5dfa1b738774ee800e73cf1893c27a6f51c8eb0790ef02da9ae62e939e8007a6e09c373b624f09ea39136461cee145716ee82dbc8d65c3f9e0007a6f51c8b12e72f2dde6b0d65cf1391bf, 0x7484a8078007a6f5383f39e78e079dea9704e19891dd200e95c9b98534ef358a1b724e700780f001aa37f80f01e001e9bd4e0fce79e38170dced8973d3ba879de735538f24ee800e7aee8ee9dd000f4dea707e73cf1c4b81, 0x785cdb873d37a8e4783b89d77ab757f2f78aed4f02c1774efd183c5000f4dea391e0fac1e405be74e1dc092be6c00007bd37a9c1d893bc06bce9c3b8125677400312e72f09e9bd4723c1f9e38101facb583c877816d4d387, 0xe60001e9f0ce0bcc9ddbcae86163a20001bcf01e4bb0e86001e9f0c777d08003d3e18161e5741000f1782bca723c31ea73d000775e9bd4625ce5e100fe6dac9c890178bce82dbbfe22178f070f774f140000f20277589739, 0xe7dd1c003c5e7bc1795b911bcf535ef0ce85d0761ec2d8ae2dc1f46e7a00095f45e8c001ea12a198e01d23c00ba77dc4bba2b3d1400705722f53863cae83d0b5e8dee89d0c2e8e23bfcc1dd72b760e27958002524ab98387, 0xe9ee07a83c20b7d44003d7e75d40003d7e73d3c003d701fd3800707e7bd31c2a1de9a001eb9dde98003a473de9217b5d74ae96001e9bd4705c1f9d6ad715d280071ce65d24006a9e57d1fa40007a6f5383f3d01ee51c2f3a, 0xd2c003aa74aeabd5ba4759eb2003abf58eb2001ebf19eb0001ebf21eae001eb987eac001ebebaeaa001ebf4ae9400383f29e7bd2fa6f51702f03a9753e81d5000230e80f27a0000e4eeffa9800e4eee7a9000e0fc1b9ef4e, 0x64bb40006d3d4fa9c006d5dafa9c006d9db5a90006a1db8dfb6eeded460034bb5c6b8000046d1da5a8800704da002004000d35a9f53378d36003516a3d48de74d000d2ed874c000e09a5b4d69b6c1a5c00704d2da5f4c361, 0x7948cfad000dabb69c4ed5000379c892adaae038f3c030817071bb8db4001c805c0b8003576b87a7af42c705d83b5dda85ddb200357394722e276ab83e3c3f9d73937106136b8002543338f38bdaa001b2b6fc9fa3728e8f, 0x72eefaf000eb8f51c3391e21c17ae800eb8f4f5ef05777c75c38dedb3b55e0a33eb8001ea386723c5382f18202383ae000eb4c49e9f19778f538d722e0ee4790b897908d02dbc2eb600382b911bcf535ef1d70fb676abc1, 0x7a8f4f5ef42777c77573a3072e07b1800ec3c17ad72be64e446f3c07a8f2764f42e820e1196c627ee05d895bec4001e99dd7a9c53b0800e7bd7fb0000ebee5faf800eb686faef5e7a7af782f1ddafb5785f5f001c1dea3d3, 0x1c5d98006cde7bb0fb139e7a6775ea21dd8fd94006c3d84e5f906cdec4ed5d3f23723d91c03b31bfb3400391308f51c9bd3d7a3fb95b97eb5c78dfb8bec800382f17e47c8c00762437d8f82bd37a9c1f63b8543bd8800391, 0xd9bcf7a476273dd9782b911bdda7b1bd4738e03b5733285b34006bded0e2f6276a000e45ea6bde91da0c1f69001cf7a0f66e85b0dde767ed00010da1e73dd9c006bd7a7c31e572be85d0761ec2d8ae2f828de45db2865732, 0xc4b82b0f61ba73b8000d4fb4f4e6d8d38001e930d61a003b2f6eede001e9f05d7bd69c3f681ffdb80076c1bddb4007057a6f53b6000ecbdafb58007a6161e570c72fabb5ebc23b4ef1c3a9d254e8fb58007a9d94006c3, 0x780e6000771e9260800398ec4e5dceea9d861c3a0f057a8e447e000718f48380700001c07e1827041c00037ce7bd8357397e40e89c4ecde0fdafb6f6fee0b39dd21e42c7a3b9773001dc6b4772000f4dea771000f49672ce, 0x88039092bb6ec3dd3ba9ab93c3106bcea3800037e6ab1ae35c006fcd5431062000dffaac041d8eea0037feaa0106f7ba000d51bfc0413eec200392c40880001c607c0f8001c60b716e003929dce92001ebf6173a003b6982, 0xecbaf7bc000654df1cc70773ae05c2a1ee924a10e9eceec2dc3e39c88085bbb8007afc3bbb0004e6ca9bcb7ad43a6f516a3d49a9dbe0c7ee63f0e0398e0dc1dcef52784e05c2a1ee49d2494011288518f674816e1f1cb755, 0x193dece0000ef7da7a7f7b001db3b4f69000e5f90389e0fde3b7f0b37eebfbd800eefcf757720743c93bc779ef4e0fbb800ed9b57bd0004e6de74dea26f5a8f526a7d42703bbf3dd5ce8792778ef2e2ce0000ed9c7bbc800, 0x73af09d73853c1e07a0011f0400393eb0f02003b7f69efee5d0df80001db3b1f7f001df864f7befc003be77d731dcfbf000ed83fbbe800e0ee279073de97d31c2bc028db01d977c000de74dea26f5a8f526a7d429cce0777, 0x6f3a6f5137ad47a9353ea1381dfbbba74f07de1c038bf09de7b41c0001d97b4768001db0c2f84001e0f9eeae743c93c18004e9c19e170773ae05c29e0f03d039e05bea1e0c003d7e79cf00077ef05df8000c84e9e0383707, 0x43c77dde3c978060c1c0cc700e11c0942f1c003b8bcaf1a003b2f6aed4003b2f66f18003b2f41f16003b2f42f14003b2f0cf12003b6f20f0be190ef87775e2000771d93e1c00765db3e1800771eb5e140076c309df80032a, 0x1db3c7f8f000e6fc776e77de3c0021c383e3dea3847a7af7828feedc878e1f42777d8dc5eae1902f1c4393309db80021c723c15dcbd3f1ee5faef19437c8bc7800723c1783f3d3bbce5c094428cecbc7800722f535e8de, 0xf26003bbb2a6f8e11c077ef11cf7a4789f15e2fb478cf21dabc6ec3ee0b3920a75f25d9edff8f4dae7b67f88001dc6dfdbf001d97c8f92001cf7a0f44d9db0bc8800e7bd23c4f8af17e33b578dd869d7b3bb1f1e4fdcf790, 0x380003c9f96f26003cb778efbda7c0388d5ce5c9577ee16e4fcb000654df383707ea6047a8b89f29ab9cbf58f2babfabeb416e1f02d9be78490d36c6cf2c00392c6c8d800392f5df2a00392ebbf28003c4753ea3ab9d0f24, 0xf340018a2d15a20006f705614c2f50799000c518530a001c69cbed97a8e09c339127e86cecf1876be6000727e31e5c00778efbda7c0388d5ce5c9577ee16e4fcb0006f39799469bd44deb51ea4d4fa8592e8f6d9958e0793, 0xd68ed7ccad17402dc2d9bef34f09e326d48214cf3d5cacabccdddb80a60037feaa3766ec003d2d2cbcd79800ea3d63cc7068d80eb1d59a3a214fcdf757d214c006fcd560206ef9b001bff559d13a2001c603a0740034ba05, 0xf3be7800381e7bb55cbed7e17e7400753ea3ab9d0f24f380034c3796f4d7350b5dda197b27b28d37a8b51ea4d4fa34e06516d9959be796e0dc1fa9ecb023d47ca726702e2757397eb1e57926aff2e38090929255d5fcc752, 0x8cbe8c0038cd2c2704e000ed9e8bd1000722f535ef6372fd07b3744d86e7bb3a1c778e10c1fa2000e403f87f001d945afa1001d811a7a070a70fd0000eb6efb9ef6e70be800076def0e5f90785437e790ef5e775e7c0076c, 0xd70e67af38170a874a37a47a8e4765f05772c494e15979676b60bb3732001e9ebde0ae2c6f1c3781e90003c97323790f7057a6f51c36cbe1c51dd1952732003546fe2a2544006a8dfe4e89d000ed85e0bc0008690f44e1bb, 0xf4f5ef0570e378953c0e3c331c5b99001abb5c3a3e38e678a3d47a7af782b871bcf0364858d82ed5d805a7763fd4ebbc53a003573a372e86dccf5e702e150e946f48f51c8ec7e0aee5e6b12538769e5b99000e5d0deae, 0xe3c4a5d13932a816800391d5da689592a1c6e01d0f1e30854ddc6a51c2e55c99aa354001ea3d3e0a37b5eeaed70e5dccbc0793b242c6c174eed4df85a716b00d8bb30b4003573997a8e47828e0202401c13a2d74551c9b99, 0x7a6555cca1b70c40495f0d715aeb57eb437ef08ed3b5364e0c2dbc877fc442d0000b4e4782bd3d34a75cbeaee31c5d0deb270ce8871034252385e86ba2aae4b529532aa0034d29d72fabb4dbd47a7af78285a354e1dc1940, 0xe4782bd3624555d3bb5354f0b586b2e1ef248098770455400391e0af4d896a945c9c9e5b8ad6061f593c9d62565c91aa001aa757b91e0ac4b97f2ee5af2d4d6ca202401d2b932a85540069bd35ab9cba9d0b4e4782b12, 0x16b4d152d365579ab91e0af4f590e3534a739b9011c4ee9e821e3bcef471800d65a6c2d69a2a4555c8f05625aa5e5eb158438dc93a62a638752bd052e38c00391e0ac48aabbc06aa69c392b254e935929c74af2480155, 0x625c1dc29dc43c515de38ad580d7891b12860034d05a2a438dea3d3d7bc3382bbb7943782c7430ba388efbba761cc1c4b8074856471800d34168a96a9d36e4782b122abcd471bb9791ac06fbcb7240d54d143748e0c958e3, 0xb454b548e3729d11ea1dce0ee45c2f05e7c515c970877fc4dc5b831923240005ad3454b548e3729d11ea70770bcf8a1b91e0ac48ee1b136050b8938bd8eee5c51532b261f52bc952fc55dea313bcb05dc145000f51c8f05, 0xd4014fce778edae11c077ef3fcf7a474bf15e2fb478c731dab623c9d87b37b87904ebe4bb3fa077c907d087ff45e689fecf4dbe8c969e782e5e09d4f91c654829800ec25169a152001aa37f0082ac5140015119238c0069a, 0x7ef180411aa000e434b8821040034ba5a30e0037e6aa17c2f8006fce0640881000e09954aa800d2ecb4a9800ef09d1cc73de41e7fbd384ef64b4006986f2de9ae6a16bbb432f64f651a6f516a3d49a9f469c0ca2db32b37c, 0xa7de096b8b355e09c0779f09da0d5000ef014c96b8bedade5ae67c2a7a6346b416f5a874dea2d47a9353b7cd40d133bb5dda1a4f279c0ca2ce4aae5e730f039ef60e41e17bcbbaf3dde8f0121f421fc2e3f178e4085f187, 0xea0165e222d5385556023647ce66205420ea8b23bbb0001aab7f0084588b0003900ea1d4006aadfc87dcc800d55c0d1b2360016cede2f3377585600007afcd94e800e4aa714e000287cf54e000e4ae2918800f05e0cee000, 0xe7ae150ef51539c19aeed0651a34e06516d995b3e31a6fcf0bbe187e79d43bb29d16e0d42ceb27888b5de9ea761d850b39c18ee98928e476c6ae4f0c41aefdce0000ee9dd7b0cea7ee00383b89e41d23aaa31e97c19e173c, 0xe4ef224f00030e6ab4c328380a74007074801f62f1c0000e403e87d000e434b8a0354000299aae0e771c4f20381d3c29800d3193dbcb5ccbc14cd51dce0ee279074b780b45bd6a1d37a8b51ea4d4edf3ccec0e91d5518f4c, 0x4628b5def4ce0fcf5c2a1de9db27a7f065a2ca8f5155ca2db107e56aba8f8badb3b785c277f08317c3c006a8e0262cc580049897283708001aab8125c4b800355701498930003d2d2c5c0b8000e4f576ae8007afc4f64800, 0xb6165e46c106eecf8a95979dc70006bd7a8e478287106bcf914f15778f2f5d146d6016c2cb8a77ef1388f3fd81c70003d759bc4c003d259ab34003d7d59ab0003d3704e29ea6ac06e6c7896ac001c83a8c9ed64a73a4755, 0x7a7c31ddbca0b1b0f613a7d9db1767b8b7064adcf73270287b653c9070ef1df0ff438e10e1000e386191495c0e3af41abd4778f2f83b910b616758385e0aefdd3901e23ae8710342b800094071d7af51c8f05e1dc735c6cc, 0x74e161e53c1d5bc481cf1e774f25d18fe178170958cb744e1dd7a2a37e049e3812001bff55812024001c8bd47a7a68e16aed705734dec1728ed4958e2706f29e0f1e4563f86fea5744f314c3a7000571149c2e70e446f3d4, 0xb2f09e59bfd95c6009000d7af51c8f05e0fae75d38176bc5c1beb274cf34708bc001a68e1397d5c57009705624f4dea707703ae495eba70fabf5a1bf78476b583b5d64e89e68e10240034d1c272fab8ae69b722379ea3d3, 0x70686f8f3bbebc3f8af3c97261746f98476c57000397d5c1c75ebd4704e1b83b9127e86dc0eafe30ef35a3b51c00dcdf1d9200f21d16cb454f181b800d34570e16ae72e04838ebd7a9c1dc8b81d73c148092bd75abf5a0bc, 0x1a6f4d01206e8a4650120000df8d037001abb5c39706fc8782b917a870b60858795c2f6aba37020e41b800e0a379cbeaed5ee535a6d7db4e1dc195c4366ff8f75ed62ee9e4a2a3c0171e39c2001c15c8bd41bce5f57387, 0xf32164c3a9d78996787a2864f959b668f452d2f49a2a00194747b2645200383b89e41d2f8374f785d3ba8059789cf7a8c9ee91d5756231ca2db32b23ee276f22f1c202f8651400071805c0b8000240dce1000d55bf914037, 0x3cf596191d10758e9d1800e0e7a43ec32798001d1e5974edb193e5674600347a29697a4dd3800e0e7a43f432746000d5707e0cde5ae37ad43a6f516a3d49a9dbe6a00a6da34c35dda1978ee389e41d2fa774f781d41e177c, 0xcbdc1b839aa455d4fce6cbea204757397eb1e5792794e4ce05c4f57f31d4b946af1c04a49505b179ad3ccba07846f936f6ef34f19d1b285a29072cba7654db32b1e7ab9595799bbb708a800707e0ce8f28b6c7999672b713, 0x73ce03bf790ef0ca32ce56e5aca9209e7f47cb8007650f7cb40038c0f61ec00760f0fdff8bf67d87c70007650b1c5c00782f2dc3c0076c79b86400314d2ebdde68006f2d71bd6a1d37a8b51ea4d4edf3500536d1a61aeed0, 0xe5bde3c2f6f70fcf7a4789f15e2fb478c7083f7b578dd9be3ddf39ef3479e1a738000f487e8fd001db79a9e9ab5cdc0076c59fcd40031459eb3c00704ca7cc00070f709e7f9ef48ed5e2bb6f4b793c73c6789f1be3fc5ec3, 0xf15e2fc676a793e3761ecde39e3fc939ef40efb67fa1f349b797730e6f9679e656e5c00193f3ce7800387b84edbe7fa5bc9e39e33c5ecd77de6b9ef48ed5e2bc4f8df1fb0dcf778e5a79f9c43df462084e1bb46d1c79e000, 0xf07e8c00704d33e0c006964b0960006a9d5fd21cbeb477eea3b2779001db3a275e0003792032859f6c7a2000ee2f07a1800455867b6b796b8deb50e9bd45a8f526a76f9a8029b68d30d776865ecf9c3dc279fe7bd23a5f89, 0x107e0fc000dffc080420a41400355f03e04a9953000447e97ba7619cde98006fee07c093ea7d001aab7f70344688c006a8dfdc0ca67a5001aa3811a43480035470132c658003142f25e40012972637cc23b6f480012c187, 0x7ca97021488a082ebd50007202e85d000d57c0553aa7001aab7f701448890006fee0202142284001bf355f031a3ea4006ffd57c0ce57a8001a5900200000e31e906d0da0039ef417a9c1dc8ec770bc150e9ddf4e0037ff01, 0xe0bd8b6af0bd5fad0dfb91ec0379dd21d708f246ff791904a5c9f9d2b876b6986d40085b50faaa9453d46e0c55ea9e927ab001a5957aaf001a5d46a8d001a5ca794f001dd7d37a8f52a9bb0f74447e9542224c18a9c6bce8, 0x639eb4006a154da6f82b917a9af7a0b970b0f046f3ca467c83ceedae17ab9c1f1e252e4cae6b1eb47693e14f51ba07062a454f493d6000d2ca9152000d2e9f13e000eebe995320a3f09f74dea2d9be9fad397d5dc835e6bd, 0x3f1dd111fa54fba6f82b917a9d075e858782379e5233e41e776d383e3ce5f8583979237fbc8c8eb5abb57eb437e5735892977476900216d439ff30faca94a13d560c0a835fd6a191752fe0381e432001c801e03c0033ee5f, 0x722f502c3c11bdd05e5233d7bc83ceeda707c79cbf0b2b9ac7bafa6f56a990ce5ccf52fd4faa4de09f3385e84320013b277cdfbb738000cdf9bb37800ce19b99466e001bfb81a764ec00376eee97e003bafa6f51ea7b0a0a, 0x94c0034b1cc3980037feaae026dcdb800df9aab808c118200355f02010aed5d800d57c04042ae55c002c6ce658a516975e038beac0031458ab14002a653ea92f47aa0019ff30b16ddc0018a30e61c00331eedcc60013ef05, 0xb0f046f7417948cf5ef20f3bb69c1f1e72fc2cae6b1072f246ff790b9d68ed6aed5fad0dfbc745eee90ee5cd399eb4ecbf6b8c3b7726ede09f3387aaf56ab95dce4448304dbe0339952ea54a66963530420f6df93f27328, 0xd447154fd35401b4f3d7a7001c10038070017be9e1c438b9bfd7800dffaace21c4001ea3d48d70a8f97d7000cc9a098d7ac001a595a2b4001aaf81a9e53c00331a764ef9bf40ef097f52c00663447e953ee9bd45c15c8bd4, 0xe3ce5f8595cd620e5e4e6f53d7a15a2a4d0207bd67aef4e517d8a2c80fe9c007a8f53a6c19033d402d5f290e7b7ec0487b1000e3048090001aa649fb0001bf38090e21c001c8032064002f7a7df4ee5fd7a0af4ca7803e6f, 0x979ed4887b080e0037e70101044088000f68d2347fb5001a59adfb4001a5d97fb300088fd2945459ec603fb1001ea3d4f9b0acf9bd90007181582b00054d98d11fa54fba6f82b917a8161e08dee82f2919ebde41e776d383, 0x78237ba0bca467af79079ddb4e0f8f397e1657358839793d68ed7a7f55a040f7b280febe9e7ae38a7a341661bddecd8d65fc9edca03800d0207bd47a9cc688fd2b917a8515167b180fa08197b3676c6b50e80cbf93c79b72, 0xf4a9f5572bb56939301a2497800382b917a8161e08dee82f2919ebde41e776d383e3ce5f8595cd6352d0cca6d37ab894b9354d01d3e14fcf9a0546840549eca927af54f01c0038c080100002a694d98d3ee9be0ae45ea058, 0x65a000e212c367387dc000dffaa8d99b3001aa37f92c258000db8c1449ebbd8fb694fedc006ffd55c08dd7b6001bf355702187ec4006aadfdc0913fae001aaf812b656c0011624df5f39153fa7001aab8080849a93400223, 0xd683f9d73ca7286fdd1393072f25dd05c1be874f03c77668bfb85341e65e6ab26ecf99793bdefa78710e2e6f2b6001c8bd4d7ae1f54b801fce4c6f058767b21dabc92ba56dd315b001bf35500818bee400697e08cb58be52, 0x7948cf5ef20f3bb69c1f1e72fc2cae6b1ce1ab894b932f20e5dd3c9e2a5ef4d9963484e8a8a19447e97516eeee1ead167b92b72a4ad8001afdd116151275a8989071e0ae1dc1b911bdb10c2bd4d53d2357b8071056dcbf20, 0x6b656c00696cdd9e8aeb5a65ed6c00696e09a5f37360caac9f38e6065194d3bb59d04cbc0033065e9ddac65f6bcd7f45277000cbd9867cd08d79ace5f4ee00382696d3395193e556aed6f3095d001c15c8bd40b0f046f741, 0xb1a5f8ad8006285f8bf0007a4b6d6d800e0ae45ea6bde82e5c2c3c11bcf2919f20f3bb6b85eae707c7894b932f398c1cbba7925738a97bd36658d213a2a286511fa5d639c3d3ce628bebe9e2a756d393dbfb8cdecb4ade80, 0x56939ac697e2b60035570201098530800d2e89913000e0ae45ea6bde82e5c2c3c11bcf2919f20f3bb6b85eae707c7894b932f20e5dd3c92b9c54bde9b32c6909d15143329911fa597856f3e685d03bc16dcbfcde9dbd3ce6, 0x722f535ef4172e161e08de7948cf9079ddb5c2f57383e3c4a5c9979072ee9e495ce2a5ef4d9963484e8a8a19447e942e75a3b5abf5a1bf78fac65354b80e56d1327c29f9f342e81de0a356dcbfa799bcd99c42593ae70261, 0x72e161e08de7948cf9079ddb5c2f57383e3c4a5c9eafd69d6a9e653cddb20d99b4cdfb20004e0b0e4b099161ce7b20003142c2584001c53899bf37000568abfd7e53000e434b82704e001e96965e2bc4006d4dad01c00705, 0x9bb6c22caadee800705722f535ef41e41e746f0587940e5e485c72fd68ed6ae7828cf6d70bd5fad0dfbc7707c7894b932b9ac413a2629ea3764276cdfbb510ed4dac000a5019803b500039003206400705722f535ef41, 0xb0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd195cd628bc94b937748776b4bcf75398a29a2d91ef13b6edcdfb200014a032887ddfbc0010067589c4c297232fbb001a5cd11a2, 0x3d9c3d93e5f5e35f64000d37a8b69a23f4bc15c8bd40b0f046f7417948cf5ef20f3bb69c1f1e72fc2cae6b1072ee9e4f15d919f32f6a14f99c3b84bcf4f636737ab58a51737d2ebc07125e000d45b4e03a23f4bc15c8bd4, 0xef2173ad1da37ef1fd195cd628bc64129726ee90eec8cf9b5bdd6534ed9bf76fbc294065109a28081585d4e39f1411502a00014f329e6ebd194c007a8f53c15c8bd40b0f046f7417948cf5ef20f3bb69c1f1e72fc2cae6b1, 0xf53ea150653cf9a840f37c7cba8079ec888be0ca995b001a59aa6c80008b0a2fa8065110215046fb1636c653000a9b4dea2da701d11fa54fbc15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0df, 0xe07c053f6e04fc00381f01dbe9f8006fee029f90c800e0ae45ea6bde82e5c2c3c11bcf2919f20f3bb6b85eae707c7894b932f3a6ca893a34865b51039774f24ae7152f637fbc8c8d63d690efa5446864aded380e1b578cbc, 0x375280dd000d51c0f811933260035470331062000653f51b5a72edf001aa37ff03267b58006ffd55c0cdb6530004b0d99c49c52f0006a8dfdc04a694d001bfb80a794f200381008dc8a800027ee08023816e1dc7b893f000, 0x43201cc40121929e5424e2dc02f8d98dddc00037e008d57bfc6e9d89443740021900e620c98c94f2890a6a849c48d85f1b344e3167459f54db80006fc011aab7f8c537b28862800e05bfb5522737489c006fce05aab7f8c3]
private def sub_c_1_1 : List Nat := [0x2f8001c63d20c01800039062818430800df9aab818c0dc80010ce9a5209ff4da81525a477180023c44354c9bdc4001c602c0580037e702d57bfc6b1d0940740006ffd57c08e86e1001bf38100823c478006fcd5633867000, 0x4329f9506e5dc9a6d423a57a3c287f0f8584ea5c05ff792f00be875495a19f2e765b83d14163f1e80018a2dc5b80018a0f81f0001c803c078002cfee40c2180056572f8a4af1d9174a17c7a3e5f4e0018a0f41e8001e917c, 0x794766ff80043201d3cee019ca10e20dd53c04862d9f46c890a699344f3a0e80c99d5288c427e541a6f4d27f058a40656e5807b8b9df05722f535eee3e18e6bd3bcaa5c160be6c3d8402b62eed7160f1170f41e80006f391, 0x7266f940e753234192263f794f19e9f227a8f3f65bb4000e5d0deae3b2ed78c1df722378c23ba7a8e49c471b75d8fc00697488910006973226440039773486f8d6ae7284a5d0f22e0af2b851d9768ed470bb4000e6b9dec1, 0xe0af05c10de467af5c3ed579e001cba1b4329f9506e5e35ab8c9e9b44853757b94d686f9e0bd3e44f51d0b91252f21d1393d96a05e3675488646833cf0008653f2a0dcbc6b576b872e64f4da2429ae690ddffd5eed35a3a2, 0x12a254006976acd580039005c0b8003b44329f9506e5e34e5f57193d36890a6bcf70cf4f5ef0578237919ed5706e1f85f1ed5fb5c94eb4072e89c9b9f4e4ee9e4a813c077b3abc7322912831de000ed38d397436f3f9d93f, 0x37cf05893d3e43c89ea3a1e0ee45d7129254ee5e43a27262f1d01415020b9494030760ea784f4916135ab409f06254333b45ea80f47d7a6e87e74a3cf001a5901a03000f4b4b2f55ea0034b360768001c63d20cc1980038c, 0x806e21d983a07a32245cf5098de604ea5049b214a68e1e8001c604c098003cc71ad5dae1cba1b79fcec9fdffe0af05c10de467af5c3ed579e001cba1bf31c6b5721900e9e4671c43a089cc41930243274da2429babdca6b4, 0x98de604ea5049b214a68e30a0010c8074f3b80672843883754f01218b67d1b22429a64d13ce83a12888f188193a6f4d0f4d5ce5f8d7983bcf3dc339a7a7af782bc172237919ed5707c2f8f6d72520e5d13937920b8c20df, 0x722f21d9f052b3c59e7185001ab9ca1857a8e4782901d67c6070185001ab9ca12b43201d3c8ce3887411398832604864e9bd34890a6bd3d7bc15e53c170637b6b8cbe3c5701cbc0d62ee86ff1505c61601bb30740f645cf5, 0x73461b5f928d7bb31ea05b584e45e43b328e564a38003bdab9ca6d91c4f51c8eb3e0a38080b9a001abb5c6c10b1aff5d9de001abb5c39730bb075febb7a7af782bca783c2c6f233256614006ae30a618946bdd98f502d859, 0x3887414827f44e64d1214de1ae175f12806aef1e5eb00b61647203f77e1ca466c00a3cfe04bc40429cb484f7522de352985001bf58a38e71a1c8c2bc0792efde42300e400356ac10b6f01c1b87196519c2985001ab8c29de, 0x2500d5e5f150b61641fbbf76c6c1dbf3f078f1376a720153dcc3378a0c6812c78330a0034dea56ac6800069634061800391e0ac4b8394730a389613857964a01a985000e4782b12e0e864039880243274d14705900d3c8ce, 0xe12ee39938573c0381e3c04373da796ed6f0140054092f808ef1d2ecec17d25c4830a003546ff01c0380021900e620090c9d3451c164034fca813fee54f2338e21d052089cc9a2429af5383b91e0ac4b5d38a30a0d1c2ebe, 0xa5cde01185fced1212580e000e402704e000534c9a1900e9e46728438928b4d11e46c51d3f9d0521b88c40121920b201a7e541b95138dd53c890c2bd3d7bc3382928776f286f3ba07c16361ec2d8bc491ab8b7066c0958e4, 0x19c7106ea2718b28a744eab3e47b709d046c3d0a3a7f058a4371ee5807b88c2ebb7a7af786705776f29c88de07c16361ec2d8bc49c5b83256391c0f32755b29e4bd1797ad81e183ddae1256e570140390d84e2f93da04de3, 0xe6cf4dea5340de7c1d1976880d21d3850e0037feab02604c006aadfc0540a800d2ca1d18000d2dbacef000df9aaf808d230a0037feabe0272c7a000d57c055084e0008640398832604864a7e5409e74d22429aa137029e, 0x46ca105f279366316cfaa6a2fa6ca692b1c9cc9dc3aa7920553a3be43804d43ec86f1e0e8d6986acf37cd243b574ae8c97d342a0a98d915435e5642e254ab333cbcf001a5d52aa5000c51712e200144a9204e542001d521b, 0xd8ae2d1721b77860dc0184762e106f2194fca834d27fdca8c003812310326710be4f26cd13993448535d53c950e057643bef07e6a4f8c2a0c684c3190d0ca1c00697184308007053088b90dbbc1bc8674d23000e04864ce2, 0x310326712365082f93c9b318b67fd4d17327aede9ebde19c15ddbca72216361ec2973b3b62ecfe1686c9f9be7168b9de183700e10c23b179ee5543f32584385dc0e1001aede9f0c79416361ec2d9db3ddd9be27fc15c8ebd, 0x71e9c8dfcb9d861c063732782e0c71058e58e6c000ca71ee3c0039b778c48388fde0ae44c1b84972a1d43800736ef189071e0bcc9c88de3064adea380e18035d23ba020a1c006a8dfc040080004329f95069a4ffb9403812, 0xb5793cd7293cbea4c0038f796ef143abfd872e4df940716a1c00287782eaf5d287000e3d3922d716f28a373b06ca1c002870bce2cd91b12b1b11e5ac2582ed8d880075aa1dcd87179616761ec2973b38dfecf50e001d6a87, 0xa56f928d35c2fa10f43d31d14b21be54901a001c804708e0034b9cd39a000dfa7e541b974d23000e04864ce236745f4da90527a94d02bff07645da2032f94e00523f5260018a30857e0013a4e2a2fb21bc783a35a61ab243, 0x9c48d85f1b318b67fd4a7e541b94d8e9a460a9a5111ea2fa6d43b12d89c15c5b83722378c1a7218cf51c23c0792e01e0cb9e183313a00d0206fdddb857480e0723be7a204d49cc8bd07346aaa5f079d4d035679a11dbc5ab, 0xd9daeb60140437b3dc573f02811ef0531b225a1850c68e7a94d005f500f633a68c108050003d260c3180017c08fbb023800e765f07d00aa848f823800d55bf80a014000e3c0695845ce2c0680071e6147a2ae00e0486484e, 0x7a8e19de70706ae1c95b8170a4a070800433a693f2a04ffb9773ee93bc0b1570070246206484e9c48d9420be4f26cc62d9ff532888f5171e8614c9e9b1c26c406871d7a0d5e5bbc7a816c2cf07722f21dfec3d85c1788cb9, 0xab90c8070246206484e9c48d9420be4f26cc62d9ff523d0c2a7e541a693fee5029aa757cb9d69ad75b8e1436764df3c1756c49de0355348b9c3b8b364e509592a748e48ad01400038782bbb723c31ea0e1000c49e9f2f, 0xc746e00038c08a11400101e77abf5a100726478c9a7e54001d3ce9a448535426e5dcf26f3aee92b0644ef531a0dbb17995a1f259e95df5be8b48d9000d2c6e0b38007a4c30ad00062859cac000d2ea2070800d55bf80b016, 0xe34e279dbb5727e61cbaae00e048c40c909d3891b28417c9e4d98c5b3fea651227a2e3d0c2e9a365bcc22be437178298d912b017d851d98772ff77a41364003786f23b2001893c27a6405c11801f37d6d6df46f031921ad2, 0x7848700b1b22bc21cc00f9b5b7d1bc243a3421c0015e7a686403a7902462064ce217ca10d9ca223c3151b193d34536f0531b225a4ac0c68e99e02fa867b12733c88710e0010ce9b01c053571007440b870a817a6f5383901, 0x70fb676abc17948cc4380001c051cba1bd5c86403a790246206484e9c42f9421b39443155751730ba6f4d3127a6ef1ea707723c538c0e02024039df22705c6bcc3a2727abdd0bb9791c85c4a8105dad0956cb0b66f9d03c6, 0x78eea1d9a2f4e66caf0531b22560b515e57f1d752d180841002fec8506b10033d8d1c218030001bda6f4d17e1ee606a35f2b5d7d98cb782bda2f52958676de6e29b2000f498395e0000380a39743621f82b911bcf535ef1d, 0x7a8e19c8f10e29c60808e000c001cbeae43201d3c812310326710be5086ce5111e46c316cfd17327a6f4d705776e446f3d4d7bc776cbc1467b5785b8370fabf6bf1ed685701c929d629c9dd3c97260b90ef153c01706f984, 0x91a95eeec86f0a0ed768e30221af05313712ecdc000d3601ecbd9146c2f8d9abf9cb01b528420bf401f0922370003cdfb917c33acb9b2001aa3810083506a0006e4f533944380043201c072ae09c0504380601c000033d3, 0x3d0c280e4323240900750821e52fb9b2e8da72cea351d71cbeae23c9e74de9a448535e9ebde0aeef8e8dedb2f0519ed5e16e0f57ed7e3dad0ae039253ac5393ba792e4c177153c01706f98478eea139c060854027e379, 0x340afdbcf83b22ed04f2582fc3dcc0d06a8d4ff011a3492c673000b8c020167dba370001c669613c27800219d35b2141a94d1ca180075d5088646481201c21e52fb900e9e51214d9d565cd423617c6ce72a2754d3a0dc1b8, 0x2403843ca5f37ee6751a800e9e74da2429bd73aebd3d7bc15ddf1d37037b6ca9e09c338e23c1b3e89d19a369d1b54e870b707abf6bf1ed685701c929d629c9dd3c9726a054921de2a7802e0df308f1dd43b645e9cd436a5, 0x94be6fdccead34a98e859f48ade063286b226007ce01c0092d6fd7202c0014221919204843ca5f37ee6cfbd37a9c1dc4cea35001d3ce9b448537529a0b5ade7c198034748501d2ea6341922d3758c91400397d5c86464a84, 0x2c001c80b8170001c83140c8190006966b49140021900e9e513b9737086fad3d37a9c1f8a391e3038080f1a712c49de721e44f202dbc2d5c401d1798e77abf5a1bed96f180b3b97424a9d021cd36385c10c950804807087, 0xd5ce84953a0791b2c5ef3bd5fad0df71ae0eeb90ce9b7440b870bb5f30e0864a8402403843ca5f37ee6751a800e9e74d22429a89c0b4e809d65d1b4e580c104204ff6ade0d7aec84074aed698048b4c74305f0c90e7438b8, 0x4f289cd469b4485364fd2b18446089d067c261830860cd2a200069722644c00697230460003d3d75cef5d80d0bce28a1f0d50e000db8f42693a0dc000d51bff80934268001cb9b8437d69e9bd4723c538c0e0203c89dc900, 0xb2e8da72aa6370890a6ce8d34058164062209fd3f2a0dcbec118287e0ae45ea6bde18035e5058087b0f614b9d9db150d93fe17b3dc59be45d405de6c8307e0dc038479a611d8bcf72aa209b167a0c59c0069626c4d800007, 0xe0a1c25c87106af2c2cec2d9db3c16406088ef0a02249d1b9f749de23da6d16a7208f40a7ed31b22de02486450e681eee75f0618971258b9811c00314d2ebc9438004323254201201c21e52f9bf733a8d40079789e4d9227, 0x1c21e529b244fe6fdccea35165d1b4e554d3a08869a02c9fd3f2a0dcbec0b3f427a9aedc880de0a11f5d38a01a0010ca7e541a693fee5192a100908794be6fdccea35001e5e27936489d1b4e554c6e08814df61d09ea391, 0x717e0d1735677860dc01847622d832153a639ecbe8b6000f4f82b91d7aef0c1b84700f350ce9b6ac9f9506e500e9e73aa8177de6a95a882c0e972eb5cd0fa28311278b62d80038c16c1880022429a864038c90252f13ca84, 0x24fd05ea6bb704e44a19b1e0bc34b3800d87b0a5cece37db3c9380035086403a7944ea98dc0c9d340b00940629aa12529104fe9f9506e5f608c34db8a756f4f5ef0ce8416021f05d87b0a80b91973b3b62ec86f086f85ecf, 0x35165d1b4e554c6e006eba2afc15e53bb7224fdea4b90b1b0c0680001a86464a8402403843ca5f37ee6751a800f2f13c9b244f65d1b4e554c6e0a6910d340593fa7e541b97d80b62cfd0823bd470daec9439106dc1406800, 0xd36e97850fe700e11d203679a11c9bf9aa0d260898c2230f85d4d4007811c0049fa5644fd3be108e0010ce9af07b2352a80523a301b00029a0390c8c902421d424a5221a6803cbc3640593fa7e541b97d827944fe6fdccea, 0x541b9464cead37a68d03566f148925e765054873e94235ce7ad5a1b3b6ef85b0007a7c15c8a1900e324094bc50803843ca536405b8627944853513f9bf733a8d400d09d3a0e86e3d34a414f1104fe9f9506e5f608c01611e, 0x7a7af786741e0af2b61ec272237b62b8b70611c7212be65b29e03c97969d0c1b887082dbc191a73dccc9404700086d3f2a0dca01cd979bf73a6f4d3b4d9080e9c6a593eafc8d591cc05f19380a2340013a3d143204acfa7e, 0x19204843a8494a4434d0079786c80b27f4fca8372fb008ef535db91287c175d73b7140d07170d0680010c80719204a5e28401c21e529b202c9e51214d44fe6fdccea350034274e83a1b8f4d29053c4413fa7e541b97d8230, 0x69d08a6910d349fd3f2a0dcbec1ea391e0bae9c5312e0faedc327944889fcdfb99d46a00684e9d074371e9be1ae1494035796ef3580e443a0d8393a6340d594b8c6b225f07d17f1f1a1ea46882a6b7eb784700053407219, 0xf600354f04eb3f3a11b1d05200d3a13d470daef83b91e0ac4b5d38ae740d42f3cb779c342385b0b3ac1c2bb677e0db5f1b0341cfd4bb7818cf12c8a722f83e80554264eb36de00d000864038c90252f14200e10f294d9016, 0x253ab4de9adc60d42f3cb77816f5821e28cefc1b711341b014b8c6e7eef6c8a132ff6b01a000d55c0f8124602c00252ca22040380021900e324094bc4fca813ce9a4485354200e10f297dc910f373a8d41b202c89d3fee5, 0xe85d05e56c3d85b15c5b8325639399381754f27656b679660dc20b6e67e0c8d04700086464f9b025ee6751a8d34535e9f194fea4371034d760d0003d3d74e2b8cbd4e0fce81a05e70bc341a0007a7ae9c53d4722c490c8c9, 0xd68845e515c0726fd433ba793a978a9e057f6bac89810bc00382b917a9af423b97735d6b85940782335c5847001c15c8bd4d7a3790c8074f2048d90c9978890a6ce502de6fdccea3508dacb84e9d07434d27f460a4371f0c, 0x256390c273273dc25e011a16de0c2380043201d3c8123643265e22429b3940b79bf733a8d4236b2e13a741d00684788869a08faa42f27f52126c23800e0ae45ea6bdd52e5095b8370fabc6f21919204a7569bd34e5dcd6d7, 0x722f506f71adc7c31d28fe700e11d21422b2ee83900043201d3c8123643265e22429b3940b79bf733a8d4236b2e13a741d0d340d382b911bcf535e847e3a4a13fa30521b8f86742e82eeb713cad87b0b62b8b707c491abad, 0x16dab9cbf5adb2845e0bca50c8cf52ed557fc2dc1d91d5fb5f5a15c0726fddd3c9e2a780c0dae0e400382872722f535e8de433a68a6a7f521c33a1741e63b89e56c3d84e11d26c506ce2dc19a0421ccc663c07121745b000, 0xf364408f1b2b2f3a8271a89d074023872e762db8d0cd08e0039dea9728f4dea39170da6f4d397d67c89083a1773a949492a424e8066800d528674d14d4fea424d8b600086464f9b025ee6751a8d37a6b82b911bcf535e872, 0x4f2890a6f9b3641c8032273a013a7411a00086464812dbe0379d8b6e343347100032686464812dbe01e5e27944853542014dc033a5122722047a740b63a02d80021919204b6f80d00f2f13ca2429aa1043ce594a0591b7b9, 0x806e446f3d4d7bc33a1741795b0f6103ed8ae2dc1f12256393996ca7a20f376cad27e8427b03400064d0c80719204a5e279509b7c071b244e0351214d1c41c88d1d00293a03900072e38bad21b32686464812dbe03403cbc, 0xb21110894077f4093a272788050007a9e0ae45ea70ce85d05e56c324e10e5c93f4214042180043201c648129789e5426df01c6c91391ef37ee406e9a4485342399331167d1b072b2e13a746e13a051d486e30680b05b705, 0x5c607714c980d4c779cbf0c87640300043201d4227919204a5e6df01de6fdc83453d65d1b4ea3506c913aa6370890a6ce8f5244006a7e541a693f82c029b96037b0086c49e9f0ed74f535dcb9714e479d1b106af2dde05b, 0x3834000a00043201d4227919204a5e6df01de6fdc83453d65d1b4ea3506c88f00dd37a68a6814d5ce5f8cf5ae0a86d088deebaeec036bde3ae69e0eade248cf6d039281c7865bba792178ae3afe2a782506b137f6b904a81, 0xf36440d94ea44e0d0d42a6f52a78dc59746c018390144fe0b372c06f61cec2180600004864e9bd5ce5f8d79819af05e5705eb43790debc467af76af0b707abf6b95ce3dad01ceb12526fddd3c905ce7c2e1e080c84de3842, 0xe83b0fa16bd1bdccdcf12802800382b917a9af7863cae85d0761ec2d8ae0dc58de1948b806a1b43dca9cf0cc780e242e80d000e45ea6bd77860dc23a4424a61df00d000864090c94fca8003a79d34535424bcdbe034077b9, 0x2b3f80a80079be6944015001caf82b917a9c31e5742d3675806ea501a00382b917a9d0761ec2e18f2ba16bd1bdb15c5b8301bc48958e4e65b29e03c97969d0c1b88708610e9a127860510d93f77cec40a80d001c15c8bd4, 0x50a0d000284a63ea037de355c1c8006d60de1bc0022429b94fd44e40de000be30d08f0bc2f000718f4837847001bb005044000e45c44038cc58021800722b3c30c660680010ce9a4600b0090c900e9e54223617c6cc62ca2, 0xbd7815779b1972940a800448537727a99c832c006ffe067885b000e0ae45ea6bde18f2ba1741d87b0b95ec5716379e02747928674d6a56f09f95027fdcbb9f749de05804864834087bb42205e0e417e03420496b773b674, 0xd7bc31e5742e83b0f6172bd8ae2c6f383e8bcc9e0274710611e48ca45c9c90ce9ad4bb23c1bcd6f001806a7e5409ff72ee7dd27791802c19201d3ca84708e914d81074bccd0d93f778ef9d8f9a02a0d30852b3882d8f3844, 0xbe0008d1270be10df08be086000d98b624f019f2ee424e000961c48077742f927001019ee6e423400295ddd388388006975620d000705722f535ef0c795d0ba0ec3d85caf62b8b1948b80a983796ef0f0815001c15c8bd4, 0xd87b0b95ec5706e2c6f69a4fca813fee5dcfba4ef230058048648074f3a6f52ec86f1e0de6815e244ac720dbe65b29e03c97969d0c1b887086100a3b84364fc1a3b1464efbcd0e20861c82f0440c0b382fc1702a001e915f, 0xdcbb9f749de4600b0090c900e9e4220431c449cb868725023125406250001c808c1180010e14dced5c0119f384d9d1a9128000c534baf424e000300430860016705fa7100cd98430008640300de0ae45ea6bde18f2ba1741, 0x2563906f38be65b29e59837080510dbc07929d1c4184e244fdd8a3277c871c2a19d36019dc03402ad5bc1a03d35b204f3b46f2afc0682c19201c3912848a5f023e60cfd07046876ae10e45b1280008c9df219d349f95027f, 0x508914a3e750c901b7265394b113dc847bb651c00219d36d5bc1a4500c0d15ee9ad91c155fa7e541b9409224508aa9a006f1979d2d34a55ba4dea4ddb1f651c006964ac4dc00705722f535ef0c795d0ba0ec3d85caf62b83, 0x2be6cedc128001a5d2b95f000c534bad42ae00094705722f53a0ec3d85caf676bde18f2ba16c5716e0c958e41bdccb653cb306e100a6cf436f013a388308ee389219d35a6c0ab56f07b215f80601a9f95027fdca0b0090c9, 0x722f535ef0c795d0ba0ec3d85caf62b8371637b4d27e5409ff72ee7dd27791802c00c048648074f2890a6a84e244ac72732d94f01e5a74306e21c2184028ee101a1b27e0d1d892828e110218e22ae5c33ae8755449e73d2e, 0x722f535ef0c795d0ba0ec3d85caf62b8b1bce0fa2f327809d1c4184792329172726ade0dda37957eef0c1b84748a60083bee668710193f086ec4a3d63a7090593dbb2ce000961b33cf3d8a3800433a6c0ab56f06ed382abf, 0x195d153922ee64f01e4a74710613b3bbc2ce60c223847489154c280020e95df674e668709fbb12fa6c02f1b11b8365dc015000914be047a20fa7dc9b1001c146f072b0976d6eadc4dfa2cd80004e49b586ddb2fa00376f05, 0xd24cd06e000628bbc6c8005eaf4d3ca8448b9833f45a08e1c963d2ebba71065000433a693f2a04ffb9773ee93bc8c01600602432403a79d37c15c88de7a9af786742e82f2b61ec2e57b15c5b8301a0555fb796ade0f64128, 0xc8674d80fe1c775e2f677a6f5189739785cdb59707703ce9c2f3ed74e282c9e028ce442dbbfe23b039fbc445aef4ea034d349f95027fdcbb9f749de4600b003a24d4a68140783ce9a317aa586c832b766915556386ce76, 0xc01d3ce9b448535423b70687506e6c818de0f4c1aa6ac61c946752a79d33d8218f9021a5170360ab8275f4bbb7ad691b10005354206f1975be52864220f6cd8000068890a6aaa25139cb81280000d15558eb4e36494000, 0x431f20434a26c6c8378cb3612964b2131f59f6a433d1f40007a2ac8a06c80001501fc38eebc5ecef4dea312e72f0b9b6b2e0ee079d385e7dae9c50593c0519c885b77fc476073f7888b5debb243a8653f2a0d349ff72a30, 0x192680c3b781b64687d6753659d045d0292db907d000355a63838216a26c0d9000d2e6c0d80004a096939c7c3600000321934036f4d0c66f1b234db567a6f50d5698d64ef5c8f074fca83728c9448535421530c99d33d872, 0xa053f5569db00022d9ac06235b932991394b3748f1d3000054eebd37a9c1de2b8543a03f87391625ce5e1381e7416ddf946e6c78388ec0765ac81a8e474c31dce73ed74e282cf3f7888b7b3a194fca834d27fdca0b003012, 0x2a0003546ffe044e49c800d2e81903bbd3c40010ce9ad91a95da3d37a8c4b9cbc201fcdb5970778ae079d0351c8e9b871ddece9f95027fdca8c01600600ea10ebb66d1eab437ca523d3746a918195a1cf0800448537720cb, 0x50876cf0d0292c05b29a3622643e52fb923d375bb4dc3c53088c2071e9b867422e00086403a7919204b4d230f7281c8f27e5409ff72a2429b4d65412c23030a79e87a0c6188c000272540d45359e64b103800d51bfb81150, 0x72022845000433a693fa7e541b973a9b11f40558973978403f9b783d91a954068c7680d9e9bd4723c1de2b81e7416ddf9dd70a518f0711d80ecb590351c8e9863f3ed74e282cf3f7888b50ea3000c048648074f3a6d1214d, 0xdc33a00a8001149260322e000055e9bd4e0ef15c09dd70a51b9cb1278403f9b1e0723ce82dbbfe23b01d9035d648653f2a0d349ff72a3005804864e9b5086c4723a61f5e0c1b3b4d91a9540674d1874d1708a493018d8800, 0x2ac49e9bd4e0ee479cbc201fc3b9b6b23baf15c0b85e75cf90e9463c00d42deba77fc47603b2362041db0e41f4e9bc183618eed36439cd4aa033a68c3a676d176753c340a4b016ca68d88990f94b267dc936984461038f4, 0x1f4003cdfb9723c15893c28073de7983f0f81f82265d2f8d72dc5f30c243c00219d34681bc69b6ac01cc41931929e51214d17c6cdecc9144e1fa8348f3203e8002194fca834d27fdca8c01600602432403a79d36890a6a84, 0xe72f082c9dd3c05182dbbfe6dc476073f7888b5d9035433a6d4080702a6236b69a4fca813fee5dcfba4ef02c00c04864a79509a60d035630ede0631287a03906dba618e3ea01cf721e1f8074a5cba7b08148d91e564d74d1, 0x8073dc3e04448b9833f31d6559ff2f8b785c5f0c3118a125a1a767625000381eff011bfb5414c2664f8ab5312300013ca2429aa105f1b301c89ce811e9d1320270d5bd043c00391e0af4c07f0778ae079d385e7dae9c5312, 0xe7c518f005b0b3ae9dfb8ae23b039fbc445a3ebc1836d18ed364258d4a371e810f8064a0ebb663c3944859020f9320220d51940d8006fce07c088590b0008674de9ad91a95bcbb400e6213f2a0dcbb9f749de0243251214d, 0x2432403a79508e97a28feecee01c23bc77c59cb321c0881cab830d67952465000433a693fa7e541b973a69bceaa040381531064f6b6e7dd27791802c00c04864a79e0ee4782b127a7ce4079dd78af0b87736ecee05c2f3a, 0x2432403a7950832872712256f2fb398377ce01c221c2cc052b807227ecf2a4b0d1f6110071471940010ce9bd4ade5ea3d3e0aaff5ef0c795cafa1741d87b0b62b837163780300d02bb5b4d27e5409ff72ee7dd27791802c, 0x1c84ade5bd1e65d9cc1834554f01df3807089d0099902cde69e1ce70e43886e05e08611009800d2c9646e000433a6f52b797a8f4f82abfd7bc31e572be85d0761ec2d8ae0dc58de00c0340aed6d349f95027fdcbb9f749de, 0x26e97a28feecee01c23bc77c5983905e089a1f76b5c1f1974071e9026001ea3d3e0a8674d69b503d98656c8f06f35bc6bde18f2b95f42e83b0f616c5706e2c6f0154fca813fee5dcfba4ef230058018090c900e9e51214d, 0x79a0d86f391d30d45d2f451fdd9dc23bef34870fdd791f00018a2ed06c0010ce9bd349fd3f2a0dcb9d540815dadb9f749de05832403a795099d01b3d47a7af786742e83c1795bcad87b086f6c5716e0fb30cad90de3c1b56, 0x784f5387767e6dc1dc8bbd702e179d14428c16dd93bf36404c00705e56f29ddb91578f5361ec2d7bb15c58fa001b23c1e986a3ce782f2b794eedc88de06cf355e3d4d87b0b5ef66d8ae0c7c0e4256f47990345559147c000, 0x6b80576b02c00c04864e9b1b6391d30c71d484f3ee5f1f0c68396edcd25f023c0b7bdee46d800628b787c000adf2f8750ea000c50750ea0008653f2a0d349ff72806d379d540813681a954bec8f063e07d3127a603ceebc5, 0x448085406a5d90de063783d3054cd51b230f9ee3e34a1b6edc1a1d41d55bcb4064cfb111a204716fa3aee3626d098748da9572084001aad30e4783a242a79d33d8218f8d2b441f41f15bc75000433a6b52ec8f0604ca9e7b, 0x715c47603b2e7e0873a1531149259df838e7b21bcea504200007f0e3baf17b3bd37a8c49e1736d65c1dc0f3a70bcfb5d38a0b2780a33910b6eff88ec0e7ef1116bbd7640d50e81302bb590ca7e541a693fee50580180969b, 0xf07a30396c866632940e91dd8914be047cc19fa224140ec36c00021e0bcadc8bd4d7bc33a1741716f2b61ec2d8a084000134329f95069a4ffb9416012d36c49e980f3baf15e13d4e6dc1dc8b8170bceb9f1463c016f5d3bf, 0xd7bc31e572be85d0761ec2d8ae0fb30de00c03409815dacced6e0caae0878efbbc792f00c1838198e01c238128432800021e73c15c8bd4ecc8640300de5604c03815311b5b4d27e5409ff72ee7dd2778160c9d379d0a9adc, 0x57ede540783768329d20141c84ff67a03770ec41a23277c871c28ea2ae1907144458a10c2224508e5f6c2549174b233680d000ef3828de5081cab808c495112e304767ba1aa4b0f1d40010ce9bd4ade410f39e0aafdc8bd4, 0x46c912834a5343ee6798140000879cf05722379ea70ce84f2b5ef2be83b0f616c5707d1b993c04e8e20c2766eceef0c1b844eaf246dece4320180681302bb5b4d27e5409ff72ee7dd27791802c02432403a79d36a13529a0, 0x5409ff7282c024325cf38527eec40a4721181933b07269417b4400d0008674de9a01bb23c1b5602654f3d821e73c15c88de7a9c33a13cad7bcafa0ec3d85b15c1f46e64f013a38800e054c4193dac04864a2429aa100b6e4, 0xe56e446f3d4d7bc33a1741eccf2b61ec2d8ae0fa376777860dc200df1c871df00d0008674de9a01bb23c1b5602654f3db78043ce782b911bcf5386742795af795f41d87b0b62b83e8dcc9e02747106113af66eceef06da7e, 0x777b65e0a33dabc2f6b88c433a6803383e3c0e5e48dfd5c4a5c9984766abf57eb44e4171dd1e078eea13f2a0448535426a5cf7b207bf8379a61c09aa80df39e5299119604c006e5ce99d973b4ab1d9f5558130000879cf05, 0xd7bc746f397eb486ddded97828cf6ab83e3dc2f571297266136b83979237dd40c82b9ac757eb44e4171dd1e078e8bd0ea19025a6d4208c0c81c809abf6f371772653a8d2947b8130001903900d7a7c175ef1d72e37bad21b, 0x7508bf4d82e43a04864a8402605622c1ddac05400705308ea0642bf6f2d5bc1ec802be6c10d46bfdea00a800f723787b924bb4084007051bc05203015dac56252d7121a05400406b8a5600a800dc994e52814000f4f8280d, 0xd5fad13905c774781e3a19025a6f4d0152a6ced6e249f07b2352abf6f37140a80001ae5c03219d34f51e9f051bdd690dbbbd7bc776cbc1467b55c1f1ee17b5c1cbc91bfab894b93308ecce915cd63abf5a2720b8ee8f03c7, 0x766abdd40c876c57358a810243251214d509716800e9dad294881269759f87a1929ce36c006ffe0279465000dcb9d4218007a8f4f8280dd7bc746f397eb486ddded97828cf6ab83e3dc2f571297266136b83979237dd40c8, 0x774781392245099f46dee4ca6050881269759f87a0eab519d4fd0db001a59958ea0008674db79cfa035cbeaed7af4f82f1d1bdd690dbbbdb2f0519ed5e17abf5a356f069634d6c857ee0f8f12973e01b6b83979237dc9984, 0x1cea0646afd689c82e3ba3c0f1d17a1d024afdbc821a8c36d9e0db000035cbeaed7af4f82f1d1bdd690dbbbdb2f0519ed5e17abf5a219d36d5bc1a58d35b21da379707c7894b9f00db5c1cbc91bee4cc23b355e57358a81, 0x23c36f52ec8507e0f4767879a61d9c995b1c32c333db7fc2186d800433a6c06bd3e0a379cbf5a436eef5ef1ddb2f0519ed5707c7b85ed72b9ac540a7e54010cfd67950801d3ce9a072f246feae252e4cc23b300caa0378ca, 0x12965d1101f40010ce9a01af4f828de72fd690dbbbd7bc776cbc1467b55c1f1ee17b5c1cbc91bfab894b93308ecc0327e541a6cae6b150210d5406f55eedb57eb44e4171dd1e078eea003a79448535420ca3f403b3c910, 0xc035ea3d3e0a379cbf5a436eef5ef1ddb2f0519ed5707c7b85ed7072f246feae252e4cc23b355fa6cae6b11c2a053f2a000e9e51214d508e7c0a843de6aa0ec86f97e36c7d10b20432cc9988916ade747ae44f7a0e2015]
private def sub_c_1_2 : List Nat := [0x94a4787f6a5d90a1941f83d1cf34c3b629cf324868be1c4184b0c031fc0034b93821a000642bf6f2d58108fba7f7a4e20fe000379202cf6516e87d80055e9e51214d2164086599331122d5bce8f5c89ef41c41b60010ce9a, 0x433a680300d7a8f4f828de72fd690dbbbd7bc776cbc1467b55c1f1ee17b5c1cbc91bfab894b93308ecd5795cd63abf5a2720b8ee8f03c77508bf4d82e1c2a050e8121929f9500074f2890a6a84087bcd541d90df2ff778db, 0x32124814a8c08493000ca7b58fa50021e0007f00d72e0190ce9a7a8f4f828deeb486dddebde3bb65e0a33daae0f8f70bdae0e5e48dfd5c4a5c998476674b4d95cd620b9dd21d193a97647832a604e22c1ddac04c00015, 0x7a7af782f5ae3a3790ded9776f0519ed5e16e0f57ed7e3dad01c95c2529c9e4bbad62e4c2e0df43a78017184750f1dd9a2f190abc0a8fe026afdbcb56f062792c10f24c4a0ac191b8b39e047b309142009800a0101846128, 0xd5fad0df722791b2de3393e0ee251214d326620ac1910e4a85532b8d18aa673a4421f62e932e959797c93000d2e96c87800086767798fe000184b0ad182c1480038c0a40540000d72fab8032190243274de9a448535423d4, 0x55e048648075084988d08a0c81c895a4a02951c7c9330009e51214d9f6aa6722a653d7a0a87ae9d04ac0021900e9e74d80dd5c04dc8f05e33c6b9db9472ef4faea1be30380803a21c3a68033b555ed5bc1af5406389bcf98, 0x6ade0d7aa031c414b76eef1fc49899e533e64ac93000026e4406f05e32e5de9f5d437c89e46ae7420186c3b9e35cedca7181c0400953a0439c1dc4b12779c85da8597848d10ce9b744387658bdf31abf5a1be78cebb4d015, 0xae43e59ed47266000a9e7b2577127f95825600329a4a02951c9212b0008674d80dd5c04dc8f05e33c6b9db9472ef4faea1be30380803a21c2a07913b97424a9d03c8d962f5c9f0775da68033b502aabc64a7e54001d3cb79, 0xe76e5de9f5d437c61da8064fca834deae728380803a2502a1064812e0ee27913a175ce4fcc6afd686f9e46cb78cee4953a017ac49de7210b2f091a21c24da94636c8f064ac21aa80de01c708fe97e36e52b3ecf0de066872, 0xe35e610deaf729c85c4f18779c8b5a0e076ae85dcbc837c4002cbae255b2dd1393784e81e30bd5023851a21c24da97640c6f064ac218fe550cfa5f86f1b79e252fb9266b7ea39241f376403000433a6806813723c178cf1a, 0xddad1d8f32f1b649800704ca836c002844f32f0070c9001bff809f50260037ff024100480071a00ca13d406f55d7e95380719a9e45b53c01a0014221900fa693f69b5403240900601bab9cb813e0ee4782b127a7c67aef3b, 0xe0af1480f1a19a744ddfb9f363e6c8933000019425441bdc15e2901e34334e893a376e5de9f5dd5dcef57eb437c86f8c100727e61c1224029297d4887bf4560b4aaeb41675080c9cdf2ff781261d77f1a267624c0033d66f, 0xd2e28050000dfae39c68966a2d845013e140000fda0543913c9f000720088110005089e54f5ef270001dd1001bdc15e2eae203cedc9f1a7a6e0803284a88334dd93a3a249bdcf9b2673aac8d472fc6007c2dfd144cc000de, 0x82001c83140dc1a800138cdfbb5533d37a9b1d1214d5097bd4f9c5074105514e8f5c89c6793ece3a60d579a59bcc21852ea58904350698ca1040066fddbea76394df605633a8227c81073a3201404f820800e099489f000, 0x508ee86f70578a40406d44e34334e893a37604809f9872ef4faeeaee77abf5a1be7a8401d16b2791b2de321b7424a9d071876a1cdc4b9324c4cfdcf9b2213aafd1a82719bf7684129406510ce2806a7c3686a6b7a074032d, 0xc165f8c05ad420c2c375efb2e88437000cdfbb5dd0dee0af4dea10078bab9d16c772fd750deb27424a9d03c8d962f480f98e77abf5a1be78dc6839baee30ed5c4b9353e7141d32fcf4d6fc18db08e4ae1fe8a6361b800006, 0xe0ac2d7265fb3aca18de7117a003505a0cc08498ae800e60002087200ca11dd0dee0af148080da89c68669d12746efcc3977a7d775773bd5fad0df3d4200e8b593c8d96f190df18726e0afd7a927129737fb91f3bb675547, 0xbf81cd0806dda721c2b07300037b82bd3202e08c010078babb9db932fd9bf76f1a19a4e8dd9d110e64fd4b97eba86dea3a2d64e84953a0d5fad0df718d8fe611214d2181cd720bdb3aba694337d1ccbc750730019bf768de, 0xcc049895800cdec9d8d955e60ed34c78324c001dd0dee0b51efe0bd623e647c800628c405e8004485355daae1bdc15e2901e343349d1bb3a221cc9ce84c3ea7513977a7d775773bd5fad0df21be30ed4803937045f8c0799, 0x8200003224508ee86f7057a6f1480f5dd5ce5f9df1af3086f57f18d686f806d4419ba88dd93a3a21043906e55de6c0a4a5193ea6f158b0e63e49315a623b4e4ee9e1ea0340066fdda4ad082e4b3a4986d8ea65e498005a0, 0x4f24090893d99ba68648c41da00003e6f377bb65fef0b42d6d088f500089142006bf4ab8a6f9b02939037ca5722f535eb091e77f66f87361e1c8768001da5a9c187300001942041a881bd538074f22da9e06e000744e969a, 0xf37a88dd93a1939bf76cbf65bbc07c86dda615986c8824c003416814263e400006508ab837d44f3601f4d69b4f26f09e00e9783d40022450801afd2ae29be6c0a4e40df51252b917a9af5c1b84a8d7ec76de22b01cc7adfd, 0x1bcf24f03d4d7bc75cb92ae17b5c2e6afd686fde3b93308e21178df7665738a806448535425fa55caefcd86f029296a24e43273a1308ed1d2430395e21ea6ec9d126192850af66fd05bb65fb2dde032400006508ab837d44, 0x308e20643a21bcf24f071ddae17357eb437ef1d17ed91beed9c1a1b65b5187b9240e4b147ae7d4296b8d79263d4ca2b413e64ed74aa9260016fb0da2124c00337eed635ecf980f5001cf757705723d7c06f5a43ae1094ba2, 0x266ec9d4bf9d449821211da76bbda18135e554f432759d5a021000f51ea7781d91f2109f2022cebbcc21000193ea1427a994bee7cd806a884e0039bb2753ab37eede0ae479ef5f01bd690eb84253ab9ea6bd72e4ab85b93, 0x65aa7d51546f603dcac0721f2001427a80df7e9570c9001c15c8bd4e7baf78eed9ebe037ad21d708379e48df253ab9cb92ae16e4cc23b6dae5738aeafd686fdc1ba23c086c03284193ea7d44a5a89ee7cd91027001f37ea2, 0x275ee4c2391bdea7c1d1266b782b400f765b79e976812c2b3c3541524c000039bb2753ab5166f423b4ed77b4302556972ce24c000032ae5097e89c66fdda326a2007377ea652fb91e8615c89847108bdc214d4f48847d597, 0x45e6fdc27a994bee7cd93800f9bc099bb275bb4959264f45280ca211f565e01b2d53f5187bde70dad6f400fa000714da59725600003284308ecc370c9a88e45c422f708abafd7a9271297378f9bde498e28f90019bf76807, 0x510a667c2ac0018a2f92980018a2fe28800171133cf85080066fddb2fd96ef03b24ad71133cf84e0003145d04cc00675de64ac003917a9af5c1abf6123cf4dcdfd444e8c0b0dda72749300000ca10370c9a88e44c2388, 0xdaee4f5a15c0b8610dff15710ecde3a2f0dc10864d441f23eafd0ed577e6c0a4a59c842c749930e578ac5ce824c4e13c98820403a669c41943baf814262e64776aa19a0ad003000f6deb9c8b8828530d325272acb26ef142, 0x55ea9d5b524c0653c37000dfdc08042960840039eeae72fd7c068067a7c65ea75d72286f8c7221c0e85dc900254871d0006001cf7af80d72fab80322429aa1382f5a7223790ebd4792e135e8df3c04a49571d745c2dc1eaf, 0x48bb9329a49d099825244463a1d91c8c48d23e4000de5b8ced24dc91dc0033e6a12a6df3c1ea0d903b400072bf6324007a9f51292a28f30e400382b917a9af7a0b970b0f046f3ca467c83ceedae17ab9c1f1e252e4cae6b1, 0xcfd290caee49cc4e00022c1bc3b41937d61cfa47779bd0a3e96eb3c94972772126001b5bd465328a8b2730fa0008b036a2f722324768328b0df5870eed0ab747c8f9000cf11669b722f535e8de065161ae37d61de0ee4ec8, 0x80faf79079ddb4e0f8f397e165735883979237fbc85ceb476b576afd686fde3a2f190eeb8afa443a108370f91e7b63521260e57f49c67ccbda876e37edba50b6f06e0019f72fb1a28400116145064d71f4f83f37b21228fa, 0x3b46fde3fa3252e4cae6b1f377e957ab6a49640a79382adb88ac966000f4970159001792991cc2ac001e92f82700036b7a8ca66dc9a4e424c001577a854f7e8a8837dbe3e400705722f502c3c11bdd05e523300c1b74dea2, 0xb9d68ed6aed5fad0dfbc745eeeb8aa1d00c1baa2653f51b587c9269c9edcb34a91ae3cefed56192cf076add6fac3b1186e000bc782b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a, 0x37ef1fd192972657358e0c55ea9d5b0d7a4937ca78ed449edc9c1661da000db8c1449ea7d44a327000178ce8b1deb8acde6dc44e076800d37c15c8bd40b0f046f7417948cf5ef20f3bb69c1f1e72fc2cae6b1072f246ff79, 0x1da0034df05722f502c3c11bdd05e5233d7bc83ceeda707c79cbf0b2b9ac7ad06eeea7e10520042da8476a84084a36a506e001c15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da, 0xa5ebccb518130b365061809b6b3306daf4426100016a5e7b87db042508e5f574e818336506180c10b3306daf442604003d25f8600003d25cc5a8004a42ce438b400000d28cb3800dffc0f811f02cc000212843f08290054a, 0xd2c810d0800e0ae45ea74172e3b4212840b0f07576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f4657358bbae2bb84b3168308ab95a603308000b37b64585142128472fabb727a921739839d8d, 0x28a10942058782379e5233d7bc83ceeda707c7b8595cd620e5e48dfef2173ad1dad5dabf5a1bf78e8bddd71543a612a51cc3426c47d168dc9ea485ce694e1ccc2d2f1df53efbe0466a4266e968000109422ae57780cd8800, 0x707c786ff790b9d68ed1bf78fe8cae6b145e32094b93775c54e61a1c0739ed42a61acad8b89fcb5d7912e0c45dd42a525f7c0813c84c099b0194883e90ca0018a6972e25c4006fcd57c086b0d6001c15c8bd4e82e5c76a2c, 0xe2a194c0ca41ae312d7065000a3516145084a13727a921739839d8d308bcc9996a3034ccc0144d22604007a5dad786978f43080007a12636e8b021284e0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9, 0x78237ba0bca467af79079ddb4e0f8f397e1657358ea151a1955a1b10ca0033fe61e0ae45ea05878237ba0bca467af79079ddb4e0f8f397e1657358a8d2d03d0930ed0648b3576afd680e5e48dfef2173ad1da37ef1fd1bba, 0x54cadafe873948438624d3b3e91d6dd75364003724e6b1a1cc3980030a3d1538d230259efece6b1a1ccc2000df9c0f556ff1806da51981001c077e703d57bfce58d21a272a518d2000ad0d89680001bb31e9be0ae45ea058, 0xe41e741cbba792f0519eda72fc2cae715ee198dc1f1ed6237fbc85ceb476b576afd686fde3a2f190875537a92701c9524e8948b759e68102c3cee4b176fd974db0006f9ed1cbf5a42da8bb821bd5dc15c8bd4d7b81701b48, 0xe41e741cbba792f0519eda72fc2cae715ee0e0f8f6b11bfde42e75a3b5abb57eb437ef1d17a1d4366d8399c594835cdb000d37c15c8bd4d7a1ce520c41e767c64a495bba06baa4738a0034dea2e0a379c8bd40b0f2b5ef41, 0xd443782c3cad7bc83ce839774f25e0a33db5c2cae715ee08b0a28425081bb57383e3c4a5c9eafd68768b40fa3086c8db68538b2906b90ebfb351523489a6610006e4f5339ac695838a0034dea2e0a379c8bd40b0f2b5ef41, 0xe3ce5f8595cd620e5e48dfef2173ad1dad5dabf5a1bf78e8bc64129726eeb8aa1d28a8b032f7030853d46e7c3646d87d1c5948194002ae576ad2921b600035c798c91dcc5dbf65d36400032b7ce0ae45ea74172fd690b69b, 0x722f535eb97e17de5c1f1ed5c858d95449ad354f91d3001a6dcbe85d03bc0c21f297e35c79d44cc43250b1ca3960033fe6163272800397d5d2926a9f230800037663d37a8b82b917a8161e08dee82f2919ebde41e776d383, 0x1e66c864d56d423b9be8c9001ea77224dee95136b0f99c874c0069b722f535eb83e3c72ce9a4d4c3ee7ba506029510c8fa81f3390e5800cc7a6dc8bd4d7ae5f85f79707c78e9ea1cfe6106b8f3c18327ba8eeaacdf4e9800, 0x46601b31b97d5daf79079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa32b9ac5178c8252e4ddd71543a32654f9bbf578d6e2c5bef7f8921423a855c2a15629fef29e5e0cdc324002e15dda02fc9f23a80034d8d7, 0x467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd195cd628bc64129726eeb8aa1d397ea4e98c9eebd850b073cfe1cc00705722f53a0f5a72f51064e85d027c864800d375107c926e0ae45ea05878237ba0bca, 0x1bdd05e5233d7bc83ceeda707c79cbf0b2b9ac41cbc91bfde42e75a3b5abb57eb437ef1d17f64bf539aff0d731472a8dc1807406737cce2043cc0079beeb2a6ab0f31920003286ed37c15c8bd40b0f07a0b97d5daf46f3ca, 0xe0ae45ea05878237ba0bca467af79079ddb4e0f8f397e165735883979237fbc85ceb476b576afd686fde3a2f252e4ddd71543a1bb318650e6c3423ea1cfec38bf0c9c1835cc21d31e6194007a9dc99873ff05722f502c3c1, 0xd45b4f3d65c97fbc37769c61ce45ea6bde41e7772073508514191c555de6fbadf77d2d2c2a5f9bf6b6d70de1192003516d3cf59725fef0d5d37bcdde3bf4560322db54e152724754981cc0069bd45b4f4e69d6fa1b80069b, 0x1bdd05e5233d7bc83ceeda707c79cbf0b2b9ac41cbc91bfde42e75a3b5abb57eb437ef1d178c8252e4ddd71543a5e4bde9bd44658d213a2a256c32e9cda79e83769dd3c9bb31e5c61d2ff776f03643b8390c930935832800, 0x243a92ed06e6fbb6cbd8005b8926e195b0008b3ba5341f20025fef0ddba89c8bd4d7bc83ceeda707c7b58b97e17de5178c8ddddc1bf1420e435c908c95b83bb0fa2c1e6002fdd45f50324001849ac1c800705722f502c3c1, 0x13c3cc006ed7a8c5ca9e658621ece5800ddbc1741b15ccb591679b2001b4f53e9cd48deb4f06e6fbb6cc5000d2c7b4c2000d45b4f3d65c97fbc353e9c1ae310bdb0ed3bb6f520c95b8926c6530f505ec000c81bc3e4ad8c9, 0xf06279da6ed62f938dfebda7a72cda1e8be1946302b6606182ef1cb000cb58bd3d38872c006a2da79eb2e4bfde1a70a893ae0ae45ea6bde41e776d383e3ce5f8595cd63de517f5a4363ccd617b948610f198a36454ce5f83, 0x2b9ac53e670f5474c0f223f4bbb74e039774f278af5a43bbba537706fc3e69a142f56a10d8b79168ab8e644524c59aa51d3000e405a0b4001dd7d31d3001a8b69e7acb92ff7869c39662b777706fc3e4771cb000e45ea153, 0x37ef1fd195cd628bc643bae2be910eea232c4e8a8ed3cb99eb76cbfde03cd3ea7cce072ce99ac315a0d8a8eaccbe0d942cfd30f37078f3001b4f2e67a4fb2ff78705722f502c3c11bdd05e5233d7bc83ceeda707c79cbf0b, 0xd1a75c0069bd34d59bcf83285b207537fcfc76c0069bd346b0ea33fd4a68347b406cda30eb800d2cd54ea000d2e674ce8000cbc15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da, 0xde2d9379e8c680794003796ad939b21db3c20643f861c30784003d4f0627a0694a25858618d2d3be784006963fa77c006edcae76c0027e541b974de9addb2ff786f1de675f771dbd4bb219f783d1da60a9e7b6fc509b4343, 0x6d0ca03f9ecd1b4372b43a223ec7db2642787de61911000d2b46b686dc3ef2b1f5000d7334e986badf8a166a6d0ca346d0dcacc8d3236fca3a54f69f000193f46b253da001c60b01600006f3914d2d59bc9e11f7bbcedef0, 0x1a635eb5c6fda285db7191143530a04000df9bee8b3fa0034c19d191c15c8bd4d7be74a9e7b6b99a4f867fcc2ceb3b9f5284445a19f72220034b9f73ee003803d67aac4d7baed4a096939dce3ee000ce8c8252874a166a, 0x67de0f4769879a69888ef0ddfd132ee564088173c33a48e2223a911000e30440880019ab786efd3081591e8d6d0cd33ea05001bc377e98e0b9ed029fd3eaceb3ba05001a63353233efa373bb6866f9f5028003fa8119d204, 0x6fd9474437763593cf2800d7ac9c3da3e8d275c0069b33a9f95069a00e320dff051bcee90eb917a9af7ceee5dcdba0ef6ec3ae797529116f04440069a4fca8372ee6dd077b7669b33be8c64705722f535ef9dd4a2c364267, 0x6e193d02800e0be0de6e98722f502c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f46321dd15ce2a8750deede89974ebe503ca7a16755b39877f1a43a0748100035cd0fa6330b5d, 0xcd2d7103e86652414401538d23f8d9b9945c66113d0640e003557014748b8006edcb9b4f5127e541a6f34eeff079434c35c340d5b2eb62cf676ca9ef01fc81d8c6886e0d3346a0800193d02b6840e0034ba0540a0032fb5e, 0x160de0ce8c8d7be740533ed1c69903e5dcacd7343e692a67c33fe614648d327e8d3dac6991e88d2a7d59ce773e0001b436e2848d0003cdd30379183754c975919000628c0918000f06f374c19d190e45ea6bde89bbd041db, 0x722f53a0b97e41d682c3c11bcf2919ebdf3a0e76d383e3cf2785eaef49abf5a15cd624a5c98dfef3d902e1da37ef1c3285a2229f95069bd3401fd1ea56f02c3642674087c1b16ecd1c7799f6e9dce7c0006c8f07a61c8bd4, 0x769a3d03f5a419abb57eb437ee0f8f0dfef2170ed3c7f468104f21d8fc114335a8c927306b04c8aafa1b23761a9a5346898468001c8098130001e930140e0004f3b4d7a939a80948fc8100038c128250006e9dce7d400705, 0x448304dbfb7afa199fe235814132749cc1a88e51a8007a8d5bc189e33b13a26b40d286945750d472001c80ae15c000a819335129e4b91e46a003828de722f502c3cad7bd079079d072ee9e4bc1467b69cbf0b2b9c55ab783, 0x1c15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a75a37e0e5e4b83e3c37fbc85c3b4f1fd18f3d367c1ab7834fca83d215cd624a5c9f640ca16888e9add8778faa0413ced0ce8c8775c550ea1bd1e83103a34, 0x72fd686f058795af79079d072ee9e4bc1467b6b8595ce2babb57eb437ee0f8f0dfef2170ed3c7f47e0d0224b13ced10ec840981aed564939811627257000e31e906b0d60034664e6449580021b41881ebea4b000f4976246, 0xe3cf2785eaef49abf5a15cd624a5c98dfef3d902e1da37ef1c3285a2226753f2a0d35e8c643bae2a86f761de3ea8111a9fa48c92f28a566c9a50cc3404af093d8fb6f6e1144c57da4b420359cc1a8fa11a800e0ae45ea741, 0x13ced02c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f468d5313741552111a8007182a855000e0ae45ea0f3d367c1ab78313ced3a0b97e41d682c3c11bcf2919ebdf3a0e76d383, 0xfa693f69b0b4a80ce9113e09a5bca353c296c7deed1e6001c8bd46ade0c4f3794d26746f1e11f7bbcede696c869502e8c852c845768d4b296b4425b001a5daf25a000d01908fed1becd2c800e0ae45ea0f3d367c1ab783, 0xeeb7ddf4b4b16a152fce405b6444001546f24475169cda662b2e69eddcdf8888000cbc15c8bd4d7bd079079d1bc161e5039792171cbf5a3b5ab9e0a33db5c2f57eb437ef1dc1f1e1bfde464764252e4cae6b1f48ee90e8f3, 0xe82f2919ebde41e776d383e3ce5f8595cd620e5e48dfef2173ad1dad5dabf5a1bf78e8bc64764252e4ddd715f484474d86ed446589d151d39b4cc565cd3da765feee242d718726ede1e0c770ea3a61cd421450647155779b, 0xf3bb69c1f1e72fc2cae6b1072f246ff790b9d68ed6aed5fad0dfbc745e32094b93775c57d221d0dda774f35c61c9bbc18ee1d5a0cd61d3a8a5ec648732cc61153a84084a36a51262a800079fa9dc819782b917a8161e08de, 0x3e4a9d4251ebf2d2c3980097fbc376f05722f535e9c562e54f32f8364e1ed1f3b413d180e2800e0ae45ea1b2d0678c4444538a000889f0d45b4f2e4bfde1a70a893a32c3cfd4ee40cbc15c8bd40b0f046f7417948cf5ef20, 0x4362d0e29acddc1cdbf073001a8b69e5c97fbc34e705722f502c3c11bdd05e5233d7bc83ceeda707c79cbf0b2b9ac41cbc91bfde42e75a3b5abb57eb437ef1d178c8ec84a5c9bbae2a877777701f23b8e9d452f632439ed6, 0xe6001178c81bcf246fbba43a3a4866214fb9c0e58c9000550889f0d45b4f2e69c2a24e8cb0f3f53b9032f05722f502c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f47e91dd21d, 0x72fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa31904a5c995cd62eeb8afa4436444f86a22745474e6d3cb9bb65fef02a867439e9e6fdbb8d60c9365a0cda3151d436f32f83258ca34c4ed, 0xcbc15c8bd4d7bd079079d1bc161e5039792171cbf5a3b5ab9e0a33db5c2f57eb437ef1dc1f1e1bfde464764252e4cae6b17748773d6d3d4401d3f69b0b47c15019d4d2de4f0a5b1f7bb4648001e619782b917a8161e0f41, 0x72fabb5e8de7948cf9079ddb5c2f57eb4eb46fc1cbc9707c786ff790b8769e3fa3193bb0ef27e5407d5021297266747990b190ee8ae71543a86f47a0c6e88d1120c136fede6224b94e198a83fc7ce470262399d273088800, 0x467c83ceedae17ab9c1f1e252e4cce8f3f525735883979237fbc85ceb476b57eb437ef1d17f64330d021204504547afbfa53640035ea62155210bd8006e892caa000e0ae45ea073cf5b4f511f0d36d5bc189e768161e0f41, 0x7745738a8f3dc81cf3d0c9da7bb3511de4fda6cf82a04d2d59bc9f5f06811da09e2227e923154ca2959b217bd286c87490cb8a1cc00705722f5039e7ada7a88f869b6ade0c4f0c9dd87793f2a03ebaf7a0b970b0f046f3ca, 0xb985c47980071829c53800769a3f28e6f193bb65fb271d5bc338b176459dc74800cdfbb593b2fcc1b20648000cbc15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd18c8, 0xe41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c94b937745738aa1b9081305386bb555f724ab42cc8289c84ef703cf4d6c81448273f6608731103b076000e30510a20006589d151a794b4a2a2c2c938d17506, 0x2b9ac5dd21b0edebbd8fb6f6f5f435bff14461481ca0cdc6ccf61322227306a44d9da260b8dce0ec002c74e02e2444006fce0240c8180094ef9c110a2001a39da6510e691782b917a827832858783d05cbeaed7a379e5233, 0x397617129800ec000211c5bf472c006fee04a3ce2800803b500de5a364003546fe2902880068e76994782b917a82782c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f4632094b93, 0x62819c33800d281cf47245e0ae45ea09e0ca161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa3252e4cae6b1f4886c3b2764f2289cc9b22e253cce99e2ad4cb4daae1a48009aaa7, 0x252e4cae6b1775c57d221b0ec5bd770675984d73032a31c558a799dd37a809d1513444cc7cd8541480076c4dc2c29dcc81b8081d8004088488bb4c4ed2ac001c8bd413db20cf69a811090d27b745cf3611daf0d64d400390, 0x2de001c8bd413c3ab72e7e5406793f408848693dba2e79b08ed786b2de0034707348a3a5da68fca3a5382b917a827832858783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c64764, 0x191d9094b937745738afa4ca3a3c7487636e3d09a0ca3f47f0b79b2a1139c6a1cc3a79fb6469a34941bd8fb69312a8818760003a9986763a6000b899eb9d9f9980eacec6c80068e5dc19d666932de4d73a676cfccc19a1ed, 0x2a8bb833acc26a4d4001b73f47f284676364c70f1800d2e9dcd90002685b0aa16f000c50b616c001a5039e8e48aed382b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa3, 0xcfd980f193d6c6824aa1b73f07e8fe5853a6bcee7135001a3b3f0ea722f504f2ee48c19f49e746ccddb4f9f033ba83409334dcdf477209000379c8c08849edf4c3cdbac7c00067fcc2c74f1800e0a6b0cf661cfecc8649e3, 0xe82e5fad0de0b0f2b5ef20f3a0e5dd3c97828cf6d70b2b9c5757383e3c4a5c996f40e8334709e769abf5a0dfef2170ed1bf78fe8c6415436e3d23f5a8c92260e60d6098fa06a5cea105c4aa00040edb347245437c146f135, 0x72fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa3191d9094b937745738afa443a86c3b2072de4d4aa06706d1fb499b7f6edd8f817133a67aeb69bd41a609d13389d61500076001c15c8bd4, 0x6076bcf81714720018a2ca46a001c8bd4d7bc83ceb971bc01f4d69b0b4824cea696f27847d85a001a6b52ec8412000cb198d365bc00693266d474c1f726a0034664e6404cc006940e7a3922f05722f504f3b40ca161e0f41, 0x1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f46323b2129726ee90d8c136fedd2857ddc283f24a4b7f87c0b8dd6b203512580008a2634924b001a39da68f722f504f6bd0ce0d91ac7ed27edd1e376, 0x7828cf6d397e165738aeae707c7894b93d5fad3b275a37e37fbc8c80b8769e3fa3473a39da68f13dac525c7e0442612dd08d304cdbb5d2c55eb91c8002e253ee6625f5c96c0068e769a3f82b917a82782c3c1e82e5f576bd, 0x4b6000d268e37fc15c8bd4795af7ce839436f046f24bd247e92357df6db8685649448ab953e2a4fa72c9c24b000e45ea09e769af44c3526467c32c19ecc0c9c3da3e8c092c007051bce45ea058795af7a0f20f3a0e5dd3c9, 0xf4886cd224b6ec47f288e91e691833c9b18240e0419ecc0c9cc748b496000d20f34e405930fb64b95f47a64954caed5b59f1e6002e65062e29c8001a436fedebeee1415927dc2ae4e4138798f300096c27272000e64514e1, 0xeb4379dd21d7828cf6d383e3ce5f8595cd63ab894b9379237fbceafd69d906405c3b46fde3865d1c1d8ed85ad285bc9a87348be8f8aa3949692c001297265bf82b917a9a384f3b41bcf2b5ef9d072f246ff79191abf5a764, 0x44f4193f800da900696861500000d99ec8036e830a7f000674d216f722f535ef9d6f22d13a343f794213bfb74784ca75a7a0004e8a8d3da5ab413b800d2ed613a0001445849952d4e400382b917a9d042c3cad7bc83ce839, 0x4e49e93f99ecfd9807532765596245903937ed4f1b3fd03991b2e62d00c5c3b0004ffedd1e4eb4fe002040980f142200e984810353f8007201e03c000274545391a42de8746f19d4f49fd2625ca0c9e80027f5008845f22e, 0x26a00039e8e48bc15c8bd413ced032858783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8cae6b145e323b2129726eeb8afa443ba503b1db26a5bc2d1a427454525b031e3947478e9, 0xd2795991240d1f3e1b48f9cfec34b78000e691432f05722f53a0eaed7ae5c2c3c11bcf2919f20f3bb6b85eafd69d91c1f1e252e4c1cbba7925738a8dfeb41049e93ad35a6d04ec833a695ab364cfd980f1b0dc9aaed5a529, 0x555c8bd4d7be746f144cac9c9183754c8db43fb1bbad1820c25a4428d8d98be065410629440019632b3754e40019424059fd112d4f84c23e6d79442880004f3b4d7a8f83dc60496003473b464eca8c731dcb0815b8375, 0xf464a5c995cd629e93fe6e36738e75a615020013d2804422f917227a0c9fc000a22c24b296a7a0019bcaab273d0b3b38d2d481b50b7800d1c915c8bd413ced3d197133a67b3f660d40648d116f2aa92ca20a22c24b296944, 0x2b9ac5dd715f488742d1963484e8a894436dc20b7a7a4fea07371b3ec2516706d48034d3d78610febced8dba56451000705722f502c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7, 0x40154e2a829504001c802905200004696cc6d53536d1da5b4e03b5adb1a7ca88000edc15c8bd4d1c279da0730ca161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa3191d9094b93, 0x722f53a0b97cdc161e0eaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c641b6e1138275a61f62992cbc8bcacabc82e63cc93b53a28300091782b917a8278a799d33d978a8b0e6b8db6c2a0a, 0xa48a14001a432dbb73787348a19782b917a9af7a0f20f3a3782c3ca072f242e397eb476b573c1467b6b85eafd686fde3b83e3c37fbc929727e910de6e3664b14199d33d978a89a261c9bac2ce3eeaa0c006edcde4b0d9f05, 0x78fe8f846edcde279da0c81f364553ab61af49157a86cc8a233632a101181cc8be942a1800664bb4969b850dd1a99349e56642a20003794e8d9f3150dd1b96190a64d26a1800705722f502c65ecc65476430ec9aa9d5b2af, 0x6539ad48000d7b986301ac101981480007322f917227a0ca3c006edcde37b3666d6549cb2c2d06cf4b6dd39951000347285e0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf]
private def sub_c_1_3 : List Nat := [0x1bc161e56bde41e741cbba43af25e0a33db5c2f57383e3de90ae6b1252e4c6ff790b876b57eb437ef1d178650e7a383b144505bb737a4513ced3d18c8e2a658d228336dc2142a8661aa218728f5208172c3675060014832a, 0xdb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa32b9ac517f64252e4fd23ba43a86d41283d35a6d04ec834ad58f0b64cc10a74982915d96194905100c85f5c60d1a6cdcc8d437474274944001c15c8bd4e82e5fad21b, 0x707c7894b93072ee9e495ce2a37f4d69b413b20ce9a56acd933f660c9d0a74984ca52ad157e4d61a784f1e8f6c678400342645984f0800289bb7378760e7a3922f05722f504f3b40ca161e0f4172fabb5e8de7948cf9079d, 0xdb5c2f57eb4ec80e5e4b83e3c37e14d29098a200050dd1bede044e7090a18000ae6eb08e05429f6fa62844e7090a0c0068e0ec4d4719440e691782b917a8279da065e83abb5eb970b0f046f3ca467c83ceedae17abf5a764, 0x51000075274661a0943000e0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c64764506a1b4c2884c902a7484c50600382b917a9d07576bd72e161e08de7948cf9079d, 0x436abf26b0d30078db1a90ca3a3c74b2a31c3cd776932ad9d033b33cea3cc0036367fa3d48000d1d9f8753d413ca20573676eb0a74135666cc6d9ee9fcbe7f544000d1ca18757a3a1ba3727a64636cab49e82496c85bce62, 0x707c786ff79191d91440f31e60034707348b9f8751e1348658db07626a38ca2705722f504f3b40ca161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa3191d9094b937745738afa4, 0xc923bc00708a0d029268c114e28e4449842c4788ebe92ac0037e70223a4740039014628c00705722f534709e0ec4d4719443c2658d22830e69175ef41e41e746f0587940e5e485c72fd68ed6ae7828cf6d70bd5fad0dfbc7, 0x522001ea68e13da4f2742915da3727b21510001baa64a1a55800705722f53a0b97d1c279419cc0b0f07576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f4655bd8fb64c8fa24c6930981acc28ef, 0x348a0dda0730b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd18c8ec9e90799acd903bc6a156d26a21ab29115cd9e057b7a10d4b47b6ccc2c9d956641e600346e4f654c8525e62, 0xe82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f46323b27a41e7980d60ef1a855b49a88cb2f35ab744ddbbbf3635ccf654f781d9256d44fb8ef001c15c8bd4d1c2783b1351c6510f0996, 0xf3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f464a5c995cd62eeb8a9b61dea14b7a814f49ffb0945cdc2d8d9d34a890076a1804fa186efdde56c3bc00705722f534709e0ec4d4719443c2658d22830e69142c3c1, 0x6b8db6a9c550520a4006a0cc19f902e30636513414072ac0035037ddb1a7ca2000cc19f986b0e3c7a7dbd6d840b01d8de821e6000f09a432da383b1351c651039a45e0ae45ea09e7681942c3c1e82e5f576bd1bcf2919f20, 0xe0ae45ea05878237ba0bca467af79079ddb4e0f8f397e165735883979237fbc85ceb476b576afd686fde3a2f252e4ddd715f488750de8e13c9143b1353c3a887794f33a67b3f660d403a879d854148010b0ed3c6559bd69f, 0xcc1a807519234407d86b0e3c65474fed86f501f40fac0481bc0024b64e0900067e795c15c8bd41f3617ba9f841480326aa756c35c3b54a448090378cb9d12900b01f80a07c0027df5d3a1120c12706067307600038c39865, 0x32c38f82b917a9af776a3e0f6c9fa20763599850b7b461b180aa8f9a682713d1458081d800705722f503deedf07a6f5167ed40c54d135cd3fb60aec074f5a060c19108e07c3b000d364e8d2196d4438de0f05722f50cf67e, 0x43f009ec0c3186000670be9c656c000d7189644ab0001f3a6e024184428d8d98be6b94b650e7c58a312e1938001a6f5165ecc799dae26780e3bf6c15bcbba158c8f30019ef6c0ef00086cdfbc1f461bfc1e982e3a6c9d1a4, 0xe41e776d70bd5ce0f8f1297261974d93a1c79bd3d0f9072f27d21ac3481cc2e75a3b5abf5a1bf78fd90ae6b1270158ab15b0e59b8d9ce30e400337ebd72fc2f574a17c29d8618b014e1ca4590b0e4003546fee05aab7e148, 0x1e61cbb0945a681c800698e0ae45ea05878237ba0bca467af79079ddb4e0f8f397e1657358eae252e4ca7971d5fad01cbc91bfde42e75a3b46fde3fa3191d10390190c21ff07872001c15c8bd4d7bd05cb858782379e5233, 0x774f278afa43581c9868473c798750b2a31c689ae6893959760c6d803701f07e630c23cc00705722f535e85878237ba0bca467c83ceeda7060e5e4b97e17abb8f7a4359a6c9d0e30e61942e75a3b5abf5a1bf78e37fbc8f9, 0xcfda80d135cd3fb6203e63e889e8a458503fdd50b0edf4a6568de0253c07c0030d08e78e0c37a0ff990a4000d31c15c8bd40b0f046f7417948cf5ef20f3bb69c1f1e72fc2cae6b1d5c4a5c994f2e3a6f51073d5fad3b2039, 0x47c1ed93c6d0de00382b917a8161e08dee82f2919ebde41e776d383e3ce5f8595cd63ab894b9329e5c74d93a34865b510291c61cc32eafd680e5e48dfef2173ad1da37ef1fd18c8ec8eeb8afa44361bfc1e50d301db378f3, 0xe460c4041ee2f9ed1e10000e43f81b0c383cca8002a43cc79800d30e45ea0391bdd113d1380fe06c30e0f1e60034c69bd45bbf2f6636b901c77ed82a7977781ca0ec75327a296d2d8d029db0ec00192318cec1d8006bd, 0xe41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c64764252e4cae6b12e253c0fb7c4d818922b47f079434c06fcde1d879a7ae88654f0f6128a68b5099f45287d9546d4426ce9e01f00193dbb369cad991b1a1f, 0xcc66b203a81f06d736c69f6f8d1c3b076001a6cd21960e66d832a4550aa04004ebf6e92c50c018101e525800721a5c508a10013b592508496000d9a8f1e60034d93a05238c39865e0ae45ea058783d05cbeaed7a379e5233, 0x2969e8b0e98e6055696b24f699ba8424db361d80069b274690cb6a21c61cc32f05722f502c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f4632094b93f499bc79a4b31c9eb33e5e, 0x1e69e93fed48039b83f8619c177e76e1856407c0069b348658399b627438c32f05722f502c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f4632094b93f481db76a3e048c9d25f83, 0xcc89681edda9c65f8a58000fe186dd0760000a471865e0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c6412972657358bbae2ba6ccb1a427407c3b6507682794096f, 0x6c6db0f1a81001c15c8bd4d7bd05cb858782379e5233e41e776d70bd5ce0f8f12972607cce8290e619757eb4072f246ff790b9d68ed1bf78fe8c641b61e692e75e504c3edc4f24581100730099d914234d274e101db76e6c, 0x27267414873d5fad01cbc91bfde42e75a3b46fde3fa3191e932d1db503e0f4c1a03582c133b3e507b94d9b9917c8b9139d094142085899f61020c284ab4aa140038cd2c12825000d7b3b5950808d2a0c003b448bb2114e7e, 0x341e0d4085a51000071fa345fc15c8bd4d7be74d66c816099fc1e9879ad5ba22834426cc5f539a7b280789dfb02a200014b3489f95069a03fc15c8bd4d7bd05cb858782379e5233e41e776d70bd5ce0f8f129726694c9950, 0xe619782b917a9af7a0f20f3a3782c3ca072f242e397eb476b573c1467b6b85eafd686fde3b83e3c37fbc8c8ec84a5c995cd63e90a59392a06934d28551194122ec8cc052c0069a33bd69cb9bfe0bc786f3ba43a86f90288, 0x310288718730cbc15c8bd4d7bd05cb858782379e5233e41e776d70bd5ce0f8f1297260e5dd3c92b9c5757eb4f49d693d1610824f49d5dfd341394f1bc50a63b30b0dc2c8b2dc23645d39144000ca09176466050a0000f829, 0xf68df186a296d876cd29b652393549a67522002f3d91458a4c00705722f502c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85ceb4768dfbc7f463cc71865082abe9a594084138671d0a48a440014b, 0xc905089ca108f526a3d001af59232a10142236a3d47a0032c2056cea5000705722f502c0de795af7a0f20f3a0e5e4b977828cf6d70bd5ce0f8f7a42966394412c1444a5c981f33a0a4718730caee8ae715d5fad3ad216, 0x47a0035e88047b1811e800e0ae45ea0581bcf2b5ef41e41e741cbc972ef0519edae17ab9c1f1ef4852cc7288dda4a5c981f33a0a439eafd6837fbc85ceb4768dfbc7f4632148e61cda75114b6334e76c79a941008f6301a7, 0x1f2a4cab2a756d33a920e509400a3008034e0034d1a41e7c2376eef1c6e5f576afd69c79c8bd4d7bc83cee61cda6b11ebb4f06d59ae662d3f9ec72a6c68e54e6759bde035c8729eb3fec37223d00198514a3dcc89d1b4e4f, 0x99c4d400288dda52c96188145c15c8bd4d7bd05cb858782379e5233e41e776d70bd5ce0f8f12972607cce8291c61cc32eafd680e5e48dfef2173ad1da37ef1fd18c87745738afa431c69f4d1a4275c20db0f3a5a8f7da30d, 0xdda554b7b2713d940a5800e0ae45ea6bde82e5c2c3c11bcf2919f20f3bb6b85eae707c7894b9303e674718730ca0e5dd3c92b9c57d214b1444b1446ed34f9432d28548a4d4d2e9acc14b4db1ac2c99840280361a4147c956, 0x707c7894b9303e674148e30e619757eb4072f246ff790b9d68ed1bf78fe8cae6b145e321dd71543a4d403e6f3484eb769b6296ed0b7fb4f07940aee9847cc9fa2730496c90a5508a7a9373759b26a001e96965ec5bc0066f, 0xe41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8fb2129727e901481f33a4d4cb198333a68d06a550be0c4f204048a07489a56c90a457658d24c900f800e0ae45ea6bde82e5c2c3c11bcf2919f20f3bb6b85eae, 0x1bfde7d18c8ec9b20d00290b476c9a9a5296001ea09ecde4d72c0af6eb0a49a80013ced35eb2a10194600c0c6ee6cdcc8be05489df59d0a1b3a46a135000279da3742f60a400073e0ae45ea058783d05cbeaed7a379e5233, 0x72f246ff790b9d68ed1bf78fe8c6415cd63e91dd21d297e0f4c1a0358d885826734ca0cd9b9917c89e45d0d1ac2be74c0a09452c003917a9af5cb8de467c83ceedae17ab9c1f1e252e4ccb69b33ba6b3798bd5fad01cbc9, 0xf46ee8ae715f486b1b10b04ce698cc2b455ea4d86847911831161990019bcb7c8bf6235a749980003385f4e02de00382b917a9af7a0b970b0f046f3ca467c83ceedae17ab9c1f1e252e4ccb69b33ba6b3798b03e19757eb4, 0x3b6695b20f326b0a4c70af8c19604005a0001cccb14b3326833078348a52c00705722f535ef4172e161e08de7948cf9079ddb5c2f57383e3c4a5c9996d366774d66f31607c718730cbabf5a03979237fbc85ceb4768dfbc7, 0x1bfde42e75a3b46fde3fa3191e907993565463b2c4ed3313ac579cc1a9ec7db3e83320035ee518c0ddc4065826a001c8bd4f06279da66fd7bc83ceeda707c79cbf0b1bc0e5e48dfef2323576afd69d9094b93d37a942d19d, 0xd7be74d2935366e645f48b942474d2800722f53c189e769af7ce8de655961bb8af66fa3e4225602c985bad043b6db92d0bae886560c1a50019bf82b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e, 0x72fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa32b9ac5178c8ec84a5c9fa47748750df8376827922829cfd9802d1a4274664b894f33a64b501a234a9e8eda820b4001c8bd4f06279da66f, 0x1ca89e50d061ae47526d97992a793e9cb34a00382b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa31906627684a101004c90002979bc0f8e30e619782b917a8161e0f41, 0x9d2685536e156d4d53e9cb34a00382b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa32979bc2d1a03483cc399b6e104eb4c0e30ca32094b933242889627aa5a76d19656, 0x831614190ba42d8c0f1b7a2900002d1a034852f3781f0e7c15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd195cd63e90db0f334a989ba0aa9d70285112c31c12813e51, 0x4f463a96eef3b797b33e63464d70cfc07cad944778e56ee54d13ca1d1bbc0ecdd621c4749586c7ba260ca800720c503606c0019f8d013ad45c15e6e98cde38dc8bd407286c6f14f33ba80d135cd3fb6203e634f5d10ca948, 0x49783f371b35a13e32b76128a549b2d56be19887b8d702afa52580027438e96b2a4eeb432c6566e2d972fa4b001af5c1e6134e67d1e800cdfaf728b77cb0202368be916fd48f1a70006749d1a4d44f374c66f1c63785112c, 0x7a9d07576bde41e742c3c11bcf2919eda72fc2fad6afd686fc0f85a340690d2873072ee9e495ce2ae0f8f6b1252e4c6ff79ec83202e1da78fe8c329486f89b03136bf4852ccaa3d655961b8e5f29e4e9e6e98cde38d17a1d, 0x467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd18c8ec84a5c995cd62eeb8afa434a521be26c0c4daccaa3d65596057b714969d93cb9903630e7c402207d84a2faef63ed9eec9ba8929c2292629000382b91, 0xc9ec8d1e800cc0f374c37134aca732e566acd973367d284cdf421a500037a76db1cbf3e0cead034599750b7a34a003379b37322fa45ca123a6540005a3404e8d214bcde07c718730cbc15c8bd40b0f07a0b97d5daf46f3ca, 0x6d6654316afd689b3ad1bf4360e5dd3c92b9c55c1f1e252e4c6ff79190170ed3c7f46194d2c6d2979980299d07a6dacda4b0006809d6981c7c14d2e583daca4f6665cad591ab232ccc1851ec04d2a548bf366d426940068d, 0x4d8df02d1a0274691e6e981c61941cbc9707c786ff790b9d68ed1bf78fe8c64129726ee8ae715436654d2c6d497d103f80400800039948cc0df382b917a9d07576bd72e161e08de7948cf9079ddb5c2c7185a3406909d01f, 0x707c786ff790b9d68ed1bf78fe8c94b937745738a85a3406909d148cc0df1360620082889627aa5b998b219d00a6d879d9b8da0f40200003e1cca46606d7c15c8bd40c4161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4, 0xb9d68ed1bf78fe8c64129726ee8ae7154379850b7b46f8c36b46512c2ddf3380333a394db22799f41a86a4dd3055bc1e9ad901680014bcde38c39865e0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9, 0xf3a0e5dd3c97828cf6d397e165738ab83eb486c5112c0b45929693ad35b20eff83ab6f342d000cde4b05101fe0ae45ea0581bcf2b5ef41e41e741cbc972ef0519edae17ab9c1f1ef48010d31ac29638c39865d5fad06ff79, 0xe17ab9c1f1ef48010d314bcde38c39865d5fad06ff790b9d68ed1bf78fe8c641297262792299ed900a4db0f39d7a68cc4014c3ec49d48b20656e4c1522fc353364ed0fe52000004cde38c32f051bce45ea058795af7a0f20, 0x792e5de0a33db5c2f57383e3de90021a62979bc39eafd6837fbc85ceb4768dfbc7f4632094b93d35a6db126733a6d8799989db3ac252af4c3006cb83d2fc0002d01fe0ae45ea0581bcf2b5ef41e41e741cbc972ef0519eda, 0x726ee8ae71534a6743930d08f220d2800e0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c641b63313b7ddaaf07b65cd280003fc15c8bd40b0379e56bde83c83ce839, 0x37ef1fd195cd628bc94b93775c550ec0734a93530f741f341bdd30d33ba84d2800e0ae45ea741d5daf5cb858782379e5233e41e776d70b1c7a60bf01f072f25c1f1ef48010d313a6c465757eb44ce2c0d614b0e7d68df929, 0x86b039f64252e4cae6b1775c54a787261a11f50b0e3450603f86103383d25800d305f89d6a203fc15c8bd40b0379e56bde83c83ce839792e5de0a33db5c2f57383e3de90021a635852c718730cbabf5a0dfef2173ad1da, 0xd6837fbc85ceb4768dfbc7f4632094b932b9ac5dd6634963ce76ceb3d89893f9980949dc00705722f535ef4172e161e08de7948cf9079ddb5c2c1cbc9707c786ff79190173ad1dad5dabf5a1bf78fe8de6e9834b98fa27a4, 0x707c7bd200434c52f37eafd6837fbc85ceb4768dfbc7f4632094b93d306953b99d6ac3ce76e626529dc001a5d305f89d01fe0ae45ea0581bcf2b5ef41e41e741cbc972ef0519edae17ab9c1f1ef48010d314bcde38c32eaf, 0xd7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8cdb4eb2b7ec645a8200038fd1a4d4c29b07cd0661a67750e6361dd1335a7f00007f82b917a81606f3cad7bd079079d072f25cbbc1467b6b85eae, 0x72f25cbbc1467b6b85eae707c7bd200434c6b0a58e30e61942e75a3b5abf5a1bf78e37fbc8c8252e4ddd15ce2a168a4783d30f34d2a772fd9849d7b461a9ff289526e86554119d0e41680066fe0ae45ea058783d05cbeae, 0xd5fad06ff790b9d68ed1bf78fe8ca40f39d7ec53148b330648818d493052000004e0ae45ea6bde82e5c2c3c11bcf2919f20f3bb6b85eae707c7894b93072f27d219d33c92fc194800007f82b917a81606f3cad7bd079079d, 0x783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c640f33322842550db2889c6717e0001680ff05722f502c0de795af7a0f20f3a0e5e4b977828cf6d70bd5ce0f8f7a4008698a5e6f, 0xa5a4c8aa99ff699842d00003e1cf82b917a9af7a0b970b0f046f3ca467c83ceedae17ab9c1f1e252e4c1cbba7925738afa4cde52c021ac34c168a40a225863b30fb461a5f8ce99e0e5e0c02000ca2dddba66fe0ae45ea058, 0x61b945499a936c16800705722f53a0f5ad7a161e08de7948cf9079ddb4e0dcbf0bd5dc7894b930ca1cc026ed2b9ac4a505a2c238f57eb437e768039963484e8db52dcdc4c8da155f697dacda2c0e4000b08e333ba6c9d27a, 0x4581680079beea159f114b00086d0b37c61b5a0a4000e0ae45ea74172fabb5e858782379e5233e41e776d70bd5fad1c1f1e252e4c32804dda38c3927a275a68de75a27a104c58732b9ac4a505a03e0e5dd3c9e2be9330fb4, 0x59d590bf000b5d83116072000013768e30e619782b917a9d07ad397d5daf42c3c11bcf2919f20f3bb6b85eafd686fdc1f1e252e4cae6b1072ee9e4f153b4528b08722589e82093d27577f4d0ce0746f02d32729052ed760c, 0x526c34238723584f4bf19232a8b3ba5f64ed512fd7a80e400376f05722f52cd86f732902b25f60c0514f0995001c15c8bd4e83d69cbeaed7a161e08de7948cf9079ddb5c2f57eb437e3394f03a7ebee636d9f46c64800327, 0x1c7af44e062cc08f83dc6050067cc9000459ee7ba26c9539806b824341e0c9e8000b4010718730cbc15c8bd4d7bd079079d1bc161e5039792171cbf5a3b5ab9e0a33db5c2f57eb437ef1fb2383e3c37fbcbba2b9c57d221b, 0xe0ae449e9accc285bda30dca35869a3770c0b3c7d56e324b14ec92b47ba6050f8381a678cc0007a4b0cc900037e86c9ea166f8c36c293d001c15c8bd41c64f75ee613241beb26600c091636f837322f8d04a11ae4f4006ed, 0xe41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c64764252e4cae6b1775c57d221b0e4104cc32759c5fa96948358e640ce7fddc664d2f749116e0238720015861c84734a000580b5d056e98e1990012ff768e3, 0x32dc212617133a678cc0a5cc285986d61bce3e8c956e14a0037699258ba04c9000ddbc15c8bd464eb3a96d5b7320650040234a2945280054eada74198000168026ed03e38c39865e0ae45ea058783d05cbeaed7a379e5233, 0x4b9c15c8bd4d7be749c32848100a788af27000382b917a9a6c621a5b0a54831245271e0c9c00072211e1f30e1efa8254cb04d8514ad9a5001c15c8bd40f6182b219900067534ea532c6938419200038d0d9ac34c99d3069a, 0x27a64b4d996349c20a7999271dd3b0a161da656f38a5000168026ed0e619782b917a9af7a0f20f3a3782c3ca072f242e397eb476b573c1467b6b85eafd686fde3f64707c786ff792b886c2386f32b5901d2cf3c26540069b, 0xe41e776d70bd5fad0390a52746f34d0720001c82d004dda07c718730cbc15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd18c8ec84a5c995cd62eeb8afa443a86c5297e, 0xf36168026ed1c619782b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa3252e4cae6b10824eb4d99d2def881d06003377c52800e0ae45ea74172fabb5e858782379e5233, 0xcbc15c8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd19297265735887255caed5a0a527052c670be2df648a7faec077a13c872001bb430019a5a4e0000730e4ad02b775, 0xb297a0d0ee1a944f400004ddbc15c8bd40b0f046f7417948cf5ef20f3bb69c1f1e72fc2cae6b1032183ad0723d06cf370e30e6197576afd680e5e48dfef2170ed1bf78fe8ddd715c2cc3579df6b0ead0528000b401071873, 0x322954204228a8b09ece39c0ad052800e0ae45ea74172fd68020723d06cc6566e0b0f07576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85c3b46fde3fa3252e4cae6b129e6774d9a427a732a57b6dc3ee09e800, 0xe17abf5a039792e0f8f0dfef2173ad1da37ef1fd19cc343650ca8009c1004251920001c8d9f05722f53a0b97cdc168026ed0e6161e0eaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8cae6b1, 0xe3c4a5c995cd620e5dd3c9e2a7694222434a699309b45686daf414f368002fb4e361a548da000f706615ddef34c0015dab6bde694007b6dc3ee0cc800f5c0aa0102a001c15c8bd40b0f07a0b97d5daf46f3ca467c83ceeda, 0xdb5c2f57eb4072f25c1f1e1bfde42e1da37ef1fd19297265735899229e6774d9a40546649ed4a4f207c001b427a4f4001a432dc15c8bd4e82e5fad0040e47a0d9e6e0b438c39865d7a161e08de7948cf9079ddb5c2f57383, 0xb0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1fd19297261cb371b314a6480f99d275a6c0f800e0ae45ea74172e1cb371b3eb4010f41951941680f858783abb5e8de7948cf9079d, 0x1bfde42e75a3b46fde3fa303e01ccb1a4f48ee8ae7150ca1cc0202ae1016b768e3191ac6701920c01fc0c876bbfcc159076001bb51f240ce21c80000727486c153273d05f86d99e054000aa99ff69984150000b5c15c8bd4, 0x1bfde42e75a3b46fde3fa31904a5c995cd62eeb8afa40ca1cc71804dda1680f80732c6909d02a0e53ac3b7b7cdca005084ae6142273aa300800382b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e, 0x722f500f89e143e0c6df30e88c9c68155055a7369b5cd3a169ab41503e001c869713616800327d7a273da3f50dfee415000718f4b4b06803e00382b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e, 0x1a1b69cbeaee17abf5a383e3c37fbcf64eb46fc6405c3b4f1c0201fcddbb59467164e554d0bdf27c1cbd1c0197e01f5112972657358e9cda6d708be7ad3bbc14fb56322cb60ad2005c35e6f48d28a1940066fdda01f517a3, 0x1af2c246f610ca00002705722f502c3c11bdd05e5233d7bc83ceeda707c79cbf0b2b9ac43502e0d179d4994518923434000009c15c8bd4e82e5c208d72a523434000cde0eb82b917a8161e08dee82f2919ebde41e741cbc9, 0xe41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78f9bc397a3075d906400403f007376ed00e4a5c9b281a04fb3882464e554d0bdf0ca574a5fb4cbb05730b5c22e751fa8470c41a35067c6f63d4c8b2dd04a7e90041, 0x48a523300c96b2c5b7829fcbf3d4c8b2d456310dd8732481da4a6e4137dd3bada41360003b4a9ad08b023c04136003b09459521d8007040d1a272a3150e60034b35a657a2434000e0ae45ea058783d05cbeaed7a379e5233, 0x1ae312904f524228400065e61a63c1bb42ab9bf76f0527cb3dc8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a75a37e0e5e4b83e3c37fbc85c3b4f1fd18240e40ebb20c800807e00e6e97e01c94b937745738aa1b, 0x467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1c39004f46323b2129727e900fc010cbcc34c78327c0916789bd39b4f3d6f053e645968a114bee47b924b7c07c006a2da7aba4e94534737b3003705f00c52800, 0x72607cb083acdd2fc03ea2d5fad01cbc91bfde42e75a3b46fde3872008323b23ba43ba73698f72499eb4f5bede0a7d9432d3124f9ae69d6ac2d29043a0821940066f0752ff76807d45c15c8bd40b0f07a0b97d5daf46f3ca, 0xeb4768dfbc7f461944df30d31e0dda02448a557300c96b3bc32fb2d2481cc32800cdfbb4dfb281a04fb3882464e574aae5d3420a88bbdf136003dce6fddbc15c8bd4d7bd05cb858782379e5233e41e776d70bd5ce0f8f129, 0xcc03258b6ee6b3bc14fb2d31226e903091f7861158a5000a9c6b89b447b924a4d728a26c0050049967a7218c1360033783ae0ae45ea74172f9ba5feed0b0f07576bd1bcf2919f20f3bb6b85eafd680e5e4b83e3c37fbc85c, 0x9d41a420c3a0d200032e6fddbc15c8bd4d7bd05cb858782379e5233e41e776d70bd5ce0f8f12972607cb095cd6252b374bf00e01357eb4072f246ff790b9d68ed1bf78fe8c64764775c5798698f064f9da024364914aa948, 0xd625281d66ed5fad01cbc91bfde42e75a3b46fde387200fe8c52b281a04fb3894b44ef3412327b5e574aae5d054d762e3f59a411ca2a2c0d20dc621bb9420a800004e0ae45ea741eb43782c3cad7bc83ce839774875cbdb8, 0xd38584ae6b12959b80203979237fbc85ceb476b57eb437ef1d17f647748749f67179ad7193e9d2aad58d0d20a5610470d3d0d200032e6fddbc15c8bd4d7bd05cb858782379e5233e41e776d70bd5ce0f8f12972607cb095c, 0xe61a63c1bb42aac585298acfec3dbf5bec368b00f800d45b4f3d698f063ab4e683a40d674f09b6fc2940066fdda07f82b917a9af7a0b970b0f046f3ca467c83ceedae17ab9c1f1e252e4e5f82a00fa8b69e7ade062596a9f, 0x4e89bb4e82a0019be5feed00fa8b82b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3872008323b212972657358bbae2a07ca51610ca0ab4e6d3cf5bc14f8f565a62434b28, 0x326644c4ceb1b60000b25c9eb400c48690019bf76f0559e07dc8bd40b0f07a0b97d5daf46f3ca467c83ceedae17abf5a039792e0f8f0dfef2173ad1da37ef1c39007f46321532a4b0f64943a5c1f6194000de61edfb4f5be, 0xe3c37fbc85ceb4768dfbc70e4013d18c8ec84a5c9bba2b9c574e6d3cf5bc07531665a0ab7718ad06d674f06e248194348db1ea294a28a193a0a8006a2d39b4f4c783cf43ab41b59d3c490d9720d5c29450cf59bc0dc7a800, 0xca00382696d32d83466776ccd1b478a10019bdda155192c5803aa756d67a725889c266cbb0e90ca00398698f06ed0aae6fddbc149f2cf3652fc03ea2722f502c3c1e82e5f576bd1bcf2919f20f3bb6b85eafd680e5e4b83, 0xd2cb46d873248194a50a561226d532a4b240a80009ba4026c0066fddbcc34c13e59e01c6f0fbc300dc52800cdfbb65ff30d31e0dda155193bc196b161d4d649f0079ea0dd260c43761da4a6e4f521969051f142ab99159e, 0x97fbb782b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde387200e013d18c8ec84a5c995cd62eeb8afa4e61a63c193e768090d92cf2aa7a01524529198064eee6b3bc18b65f, 0x2b9ac4a567164e5543fcbf00e01117f64775c550ea1bcbad77309d4136aefcdab4d3d9e82bef0548fd437b2d31241d30d2073f6becb04125ec0e9edec38a294005f6b368b04d80000fa8b3795d6adb4f4f06e0ca0000fe6f, 0x64e555ae9c505e86417603d40ad13659b27a0034f69d2480ba4e8761ea00382e6fdda0a99413e79ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78e1cbd181f252e4cb0d87, 0x95257400705722f53a0eae0b0f046f3ca467af5cbf20f3bb6b85b83e3c57358804cdfbb41532827dabf5a75a37e0e5e48dfef2170ed3c7f479c412065cbad73b207f14b0540fd1808201c6b8151ea4a5c987232453d5b2a7, 0x7948cf5eb97e41e776d70b707c78ae6b10099bf7682a6504fb57eb4eb46fc1cbc91bfde42e1da78fe8f388240cb975ae7640fe2960a81fa30104038d702a3d494b930e4648a7b272aad74aed9b459dd2548a5001dd55a1b1, 0xf68d774e13d0019bf7682a6519c593955e0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad3ad1bf072f25c1f1e1bfde42e1da78fe8c1213e03e1c832e5d6ba4f452fb9f3766c52800e0ae45ea741d5c161e08de, 0x7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa3ec84a5c995cd6201f37872d45bb65f81f054ca03f93ece2f359395514a4f730b7a3a8decae94a2c226ec3ab4cf5bc18ab2dd0607c0051882a150ae800]
private def sub_c_1_4 : List Nat := [0x6d1a61aeed0cbdcb9cc3c0e7bd81cbf20f0be7ddd786f3dde8f0384e87e842e383e17dede17961be485e3baff0861dd9f5e0559672b72d64e8f9f8c6019c12aca0a5001dc40f82a00001382b917a8161e0f4172fabb5e8de, 0x2edc3dc279fe7bd23a5f89f15e2fc676a793e3761ecde39e3dcf3be407cdc29800c33db7bc698730f039ef60e41e17cfbbaf3dde8f03840b9defcb3c7ebc61cbb000455867b6f786f2d71bd6a1d37a8b51ea4d4edf350053, 0x48a18b9eec373de4b67b80efde4139ec6ed0b3b7723fd02624a9a4426f1da35075314003b8db2312003b28620c40019473714a001bce9bd44deb4c35cd47a872f6a46bba9dbe6a0da014db422aedb86452b6c74f96728328, 0xd86e7bc96cfef1da362383f40e03bf7904e7b19bd66b0c4df122e61315941b5e566cb93c3fa418d5ee49bbf23123a0c5000d37a8b4e698cc786787b84f3fd23b578aedbd2de4f1cf19e27c6f8ff17b35df79a14b9adbe661, 0x73de4b67fa0701dfbc8273ed1de1bd365c9e1fd20b2acc3ed136955ca31a8c609cb010d09c99933c003b63033180034c3790a7b634dea2d3901f31e19e1ee13cff48ed5e2bb6f4b793c73c6789f1be3fc5ecd77de6852f3d, 0xf19e27c6f8ff17b0dcf792d9e9b7da6cd77de69c077ef209ccaae516d995b969e7e702701346aa70e64cf800719a5813026000de76c69bd45a7203e63e1ee13cff48ed5e2bb6f4b793c73c6789f1be3fc5ecd77c2979eec3, 0xf1be3fb41b37322f91755a44eb30d8bec23cfc81809c9450c1051b4000e3018030001c3dc279fe91dabb6f4b793e2f66fa0f15e27c6ec615e1acd19b1001dc6e99a3001d94578af001c3dc279fe91dab9ef8aedbd2de4f1c, 0x162bbaf9bf19de1bce9bf5ded92e555b70098bc4579c429c521d11aefa4bc000eca0f81f000d1fdb787b84f3fd2de4f1c701dfbc8273ef06d2350a71391862bfb63680039864fe1ee13cff48ed5e2bb6f4b793c73c6789, 0xe1ee13b6f9fe96f278e78cf17b35df79a314679bced8d37a8b4e407cc7d23b578af13e37c78a5e7bb0dcf792d9fe83b4380f69dc13699f654c9f27f30cacdb1149b40c20faad12c3676295d978f71620b919f000f48b9172, 0x4cc5e125b2ed03a243a8628ec9800069665892c007b64c3ebbc6768ef1a3d14d552f0098c0457aee2bd156932f0003b62ee454000d992c368aecdb26f26f8f2d79803c2002c54e32f86d8001b3f71620b91b4001a6029e19, 0xb949dc006980a786787b84edbe7fa5bc9e39e33c5ecd77de68c519e6f3b634dea2d3901f31f48ed5e2bc4f8df1e295bd19fcc2c9f2b32ae6193cf1e7fd43cf761b9ef25b3fd0380efde413986107d5686512c3667840b261, 0xd45a7203e63e91dabc5789f1be3c52b27cad93cf1e7fd43cf761b9ef25b3fd0380efde41399e14c299a351780c4cbb44978001de1c279fe91da3623831d0b213ffb94c2fca308a74fe0023504714e1893bc6102c9fc00771, 0xf34628cf379db1a6f5169c80f98fa476af15e27c6f8f14ade8cfe6164f959951e3cfee03bf7904e7b193fd5a2f05e000698314de8cfe61655cc0960ca38898029e19e1ee13b6f9fe96f278e78cf17b35df79a33cde76c69b, 0xf40efbcd0a5314678cfe61cfe78d95327c9fcc32b2602f08d8d9b9917d569640c53c2fc88f3ec0502925020a0250e4520007180a01400008e1893b9e10008b0628c50009834c053c33c3dc276df3fd2de4f1cf19e2f66bbe, 0x4c070a9fa3e28b23a7f1884fe003b89484c0000b0c8e47cb3b35e616f867c007710086780076cf48628007712b85e000619edade429ed8d37a8b4e407cc6deb4c70f709e7fa474bf13e2bc5f68f19da9e4f8dd9bb1b8e78f, 0x5000010db2a3d99ac3124587ca090027f001de385b84efae4dc1a1bedb98f4dea2d386cdcc8be33e9fd4066b4c018922ea15048029fc3e51a1ff0799f001dc6ada820006391f48e500000d9b9917c3151b778e1798667a16, 0x8206a14a0002064093b279946a440016f80212944000055de330fb442d1804e04a87d650e2283001db5e0398e7be7dc20df72fde39077ae16e0fbdf60775e14f03c2f08ecc1579eb621fd3fe61f6885a3009c0950faca1c4, 0xcf89d8a9d46bfdea02b000ec3dd68da96001cf5cbf78e41deb85bb3055e7dc2121db0de74dea2d3901f5719e91c40c810ceedbd81dd7851942d8f6291c9ed972b29494659d42775be4a500019e4fbe96f62a6576ad82651f, 0xd3901f31b7ad31de3b6e19148e61e0176e7bd8357397e41e17cfbbaf0de7bbd1e0709d0c2e383e17dede1796efa37c90bc72f0ebcc5784726e88c3bb345e6781519f50058430a8359d23867288528a5a1f056a36514d153f, 0x474001138c553c13a737a53273a0cc1d0396a500019f18b446750b73a235e1cca105aa200079b1baf8818280000f5c38070000708dd8c494267c000a4334668001b33506194799a001aa380808334290003790a7b634dea2, 0xa36e72571d052e83ccb00017c6cdcca273708bb83b89e41d2f8374f785d3ba8059789d23aaa31e7ae17a8ec953862c2fa8f9d142f2b1362e01251d47c0d6d4d4b29752e00392c5052e001da258bb0a5800701d551ea2e23a, 0x22447657288000de74dea20a7a702b707713c83a4751ea7d3fbe187d31b6203e63e96f0168f300c26aa2f19ae7a2f9f522e7326cd1b64f6caa77a638543bd3b64c9eea01c1bd28051038cd593a34865a50d3c5284488e842, 0x28aa5c000e3385389440006f214f6c69bd45a7203e630c2158d5707d30e279073de91d2fa674fea2e15e077c93dd4d0ead130ea7727f308bcd94d9b9917c315f519a33e65bbaa0a510a5250be105a6580013a3a33a94a000, 0x744e8327f302c2507b779a6cb039e64322e253c651b352e9e69954c682a6349a9a53666678533f5c658001392a14cd4d8007aec154d0007aebc14c000d31cc0d98ca3897a95a2b0510a5ef79a4508108ccd4a52e0028bdef, 0x389529422194f2696f42b45617bd5080029e89a706d4568ac1445ef28a8b271a9f0004e4cca97000158d57076f214f6c69bd45a7203e63d30184cb1dcea7e73a8811d5dd6392794e4ce07abf52e51d6c701292542f168b93, 0x1c9f1daa3000a5c961c40ac6ab83b790a7b634dea2d3901f31e98d97d4757397e41d63caf24f29c99c0b89eafe63a93a1d5e4a4951dc179ad1c9ba27406f8a0f6ef347a5e329f542543d74f0f70d9426c565440014b8ca, 0xe49ac8ee73de91d2fa774ce9ee25c2f550e0f03a8767ef8f091885953af1116bbd3d593db2aa454a5d57d514f706ad30a5cb713ccbe2a2001c9f1b2a5001c1fa99dc71327b927486f3a6f5169c576ad95197ca3745cd5aa4, 0xd38de9552f32b59ad55b2765593db2aa5cac60156000cc36cfda2ab000f5cad15a00127b9274ce0fcf5c2a1d546aa3baaaa001d84be2a855200393d66550000cb056e0fc19bc853db1a6f5169c80f98f4c1c4258a8a4f753, 0xf68df10b1707393bc638a2310e98cfce61c96e14a6e4ca748d5c17a48f4aa5e8d7572001ebb0b57000383b7ac9f179b283fabb9857d29af69965142b1001c19e17075e656955e6b6540fe2f2ad00127b9274fe0cde74dea2, 0xe91d2fa774ce9ee25c2f550e0f03a86c9ecfdf1e121d463ab02c98753af1116bbd552ab14f0ce55aaa1052b1572ca81fe6b6f891750abc402ab00069740280400725866af000775ee9d5518f06784773be070e0ee2730aab, 0x6f3b634dea2d3901f3195acd6ca993e4f864d940ce5644e60161ac4001c9eda2c3001c1b30fb44db57160af358400393dbd582001943cc57a001511960ac6ab83f066f214f6c69bd45a7203e636f5a624f753e49ac8ee73d, 0x7024a79312a740e27b779a57bc1bac7570b6f09d1794726e5f57eb43b8485511966f4b13dcf744da315634b0d429e53b6d455c139538d2274689638d200145e8f98858e00126a6118b6940c8d37beb18002c4582b1000707, 0xcd6ad15832ab2f93e191c24be066efd885f42f0000ced45a73dcf744589b6638133764e8e8edfb12a455c2c458c56965000cc19f8f1ac6001c9f0d2c4001a61bc853db1a6f5169c80f98c2b1aa559d4792752d5ce8783f20, 0x44cb057995aa579ac0cb2a8642f0006986f214f6c69bd45a7203e630ac6a956751e49d4b573a1e0fc81c0929e4c4a9d0389edde695ef06eb1d5c2dbc2744e5fca6afd682f0ee121e50381511966f4348672ca582bccad587, 0xd45a717995aab19acc032a64f95b27b651a4001511960ac6ab83f066f214f6c69bd45a7203e636f5a61566cbea3ab9cbf20eb1e5792794e4ce05c4f57f31d49d0eaf2524a8ee05bd68e89d03c237ddbbcd3c657ab085e137, 0xe97d3ba674fea2e17aabc0ea1b27be3c293c877561870b3ac954aa8788ae55600032c158d5707e0cde74dea20a7a734c0d2583628ee389e40a739ef4be9dd33a7b85781d43be3c243a61c1fab16559ad5e2454be001bce9b, 0x5580005e6e1576a88cb056e0cde74dea20a7a71bd25fcc3ed1562f3ab8ac3a9f9cea20479325f001c1f831dc713c83a7f7c55661d58000178aed532a232c15b83f060a7b61bce9bd45a7203b7a583628ee0ce713c839ef48, 0x955d3757397e41d63caf24f29c99c0acaf30e87946afeb638075969213ad3005f8d126f9a6d9d028001eb9692d200392eb959400330fb4e0d57158753f39d4408f26572001167745e74b93b5e355855f40ab1000f4b4b2d3, 0xee8806026a116e3ac00707d5dc8392726703d49d0929255e69d00d2000de74d8bc56db846b2bb54ca88cb056e0e14f6c6a2d3901dbd6984bfee7ba22c49aac55c8d25514b93c8a24ec052fd5e31c6709446df9ca138674a5, 0x1a5cf7a474be9dd33a7f51e9ae15c0f550e1d4364f6778527ba9ec7553d0118859e23df1e26c030e8b5de8eb1c8e5863b9c400aa156aa458e2887197abbe05000379db1a6f5169c80f98dbd3b676e6ad63d1f55a0f0c42a8, 0x158d57076f214f6c69bd45a7203e63d30a880a3280fa2f357720e4834b93381712e8619129255db9d0014001c1f9ef4be9fd45c0c9eea7d03be29d178001bce9b178ad95daa65446582b1aae0fc1b51053d38deb4c014, 0xa6ed9475909588108a2a8d2d33fb3e2fa2b170c84800e4927b90758eae16f83b81e51c987079476bc197990938a5a4791805f52832b0120f959484800e4f848b4800d5d286670123a21f01d558c74be8848001c64ea508eb, 0xf36a50ac000df9aa80600c000050d9b9917c315bce9b33e8d8cb056355c1c29ed8d45a7203e636f5a6357397e41d63caf241a5e5393381713e624f752743ca357f5b1c04849492ad97ad1d13937406fbb73c657a90727c32, 0xef9d23aaeac46214dbce9bd45a70cb014367b6203e63179d3554ec7e0cf09c2f4ed93d41cc8be18a67d1b37a018e98723b63574467f0b73266220582d2b04486b91d9d52246e94e08532006000d2c538a700018a67e46ca1, 0xd37a8b4e407cc6de80a1b37322f8cf8c5213cf7a474be9dd3fa8f4d178e15c0f50d9327ba9aa9e22030895112b02dce88d78172841680c000fde754b5f36560000e32f44ea9691200015884f4fea327ba9f4be0fcf5c0f40, 0xd161580000cd319bf986ed6519c72eb276b8555aee616f67501695365da2c29800d01a0d8a82d000de74dea20a7b634e407cc603337b5b0292ff78153018003820680e7a672a37c64f95730b57028000cb056e0ede429ed8, 0xe165735883979237fbc85ceb476b576afd686fde3a2f774876f853d0826580076c06c0d800651f6ac9f3b65966e5e800376669ed73b1580012ff7868b6799d839b2763f99747b6866b96484800ca3985b4873000d71aeb2e, 0x7efb7d2faa6577b86904e558f4b29cad64465157ed3153a002f75ecbbcc0d2f800e0ae45ea741eb43782c3cad7bc83ce839774875e4b970821521d1ab00007c960a2e0ae45ea05878237ba0bca467af79079ddb4e0f8f397, 0x28a8b2752a90004b0515e061e3ded700e9449853e8beb117b17eaa900021f6fbf79cb47d11a3628b65e52fb9548000960a2cc2c3ef004245897ec51d017ca880012c31028b2ef1543ae45bda14d4b9961d53d31c1501b9c5, 0x87502c20a2bbe0ab400705722f53a0f5ad7bc83ceb973b43782c3ca072f25dd3c1467b69c1f0b2b9c786feaef49abf5a764d63de42e1bf78e8bc0201f53a4b0c40a2cbbc550eaa26559945ac3a0837c115bf7dbea91532a9, 0x245b7dee00e98007807000553dd55d81f25828b2e804e0ae45ea05878237ba0bca467af79079ddb4e0f8f397e165735883979237fbc85ceb476b576afd686fde3a2f775c550ea1b0845151625fbd9779952fdccb5a05a833, 0x7a9d07ad6bde41e75cb9da1bc161e5039792ee9e0a33db4e0f8595ce3c37f577a4d5fad3b26b1ef2170dfbc745e0100fa9d2586205165de2a4a50ea1b553e6fbaaad1bb4b88130f61d98750b2a1699961d0414277c1cfa2b, 0x722f53a0f5ad7bc83ceb973b43782c3ca072f25dd3c1467b69c1f0b2b9c786feaef49abf5a764d63de42e1bf78e8bc0201f53a4b05165df463238aa1d16a8ae1d0417ef4b987b0e1efa865127417d6c6c4a8755200382b91, 0x1c00352e6506e63a7525f576a8800705722f53a0f5ad7bc83ceb973b43782c3ca072f25dd3c1467b69c1f0b2b9c786feaef49abf5a764d63de42e1bf78e8bc0201f53a28b2ef15553a97329c531ca892fabb53a00007705, 0x4560000f92c356658c40a2cba01382b917a8161e08dee82f2919ebde41e776d383e3ce5f8595cd620e5e48dfef2173ad1dad5dabf5a1bf78e8bc643bae2be900729d084515162a216a8ae7540b9fcaec2ba36bd977adf2fd, 0xe3ce5f8595cd620e5e48dfef2173ad1dad5dabf5a1bf78e8bc94b93775c550ea1b356038b0964ddb98915c3a16a2d036ea5cbda881bb5c61db4dfbf83b0a9140700037e875089bc3bf99dfbd991c284c5f49fa6c45dae4b6, 0x660013e84294b4b87b87b000a995daa40da000960a2722f505aea5cca0dce287b31c203310020da586c4a5f17c7401b8002c2180b20020062011580032c07c960a2cba01382b917a8161e08dee82f2919ebde41e776d383, 0x7a8161e08dee82f2919ebde41e776d383e3ce5f8595cd63a6d048e1f06f374d5dd55e0dc00705722f506f039774f278aa2b3859741b83306600096188145c15c8bd47efb7c4386d0f697ef65de31cbf69756828a8b019c0b, 0x726eeb8afa4436288c419601c709158330a83688d03738a86553ab60db7b2ef18e6079970407bcc5bb58f8740eb9d740e8092ad0c8667601c001c60740e800382b917a816157ec8f078d1e687b0007155b25f0da00382b91, 0x78fe8c94b932b9ac557833d4a0dc3d81b06e000e2a1954eadb0194f9c05bcd9b9945c89ed283300007c02705722f502c3c11bdd05e5233d7bc83ceeda707c79cbf0b2b9ac41cbc91bfde42e75a3b5abb57eb437ef1d17929, 0x467af79079ddb4e0f8f397e165735883979237fbc85ceb476b576afd686fde3a2f7748753a0e1c0783ce63cda6c1500001fe0ae45ea058783d05cbeaed7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf, 0xddac9cf407f033995bd854234d7350e9d29015000705722f502c3c11bdd05e5233d7bc83ceeda707c79cbf0b2b9ac41cbc91bfde42e75a3b5abb57eb437ef1d17bba43be0d44e03a6c7308d000e0ae45ea05878237ba0bca, 0x707c786feae72fc2f57eb4ec80100715da3057358f790b9d68ed1bf78e8bddd71506fa6b31054dda1b40c83700197782b917a8161e08dee82f2919ebde41e776d383e3ce5f8595cd620e5dd3c9e2bd6b4d66238a86553ab6, 0x7748741b854a7a6cc36ab255f98b7687fb633b4b883700161e701710da00382b917a8161e08dee82f2919ebde41e776d383e3ce5f8595cd620640deedccb9883d854001c15c8bd4d7bd079079d1bc161e5039792f0519eda, 0x3b46fde3fa32b9ac5178c8bd21515be563b68c82a000b257a3d7054001c15c8bd4e82e5c026aed7a161e08de7948cf9079ddb5c2f57eb4ec80e5e4b83e3c37c075180825740ff790b9d68ed1bf78fe8cae6b145e32094b93, 0xd7a379e5233e41e776d70bd5fad01cbc9707c786ff790b9d68ed1bf78fe8c94b932b9ac5dd1b39c053c2a01b006004f606d000abf82b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a, 0xe2a874075182ba1041b8600c39895786d0f606c4053d0040cf4dea54129d070f83c9e151e6b67574da05f22e3b7a3b25a270f2c9835a0790000800662ccbb23c1e506c5958eda320f60015781fe0ae45ea058783d05cbeae, 0xe7bda7c578c730e13b3bbeedc7efcd57901c003cfba2709df402000ee20080100003e01382b917a8161e0f4172fabb5e8de7948cf9079ddb5c2f57eb4072f25c1f1e1bfde42e75a3b46fde3fa32b9ac5178c8ec84a5c9bba, 0xef1a6357397e41e17cf804f3ce1366838f2c769e492d072171e3839001dc4fb83900014ce200e066e5fca9e706e0000f9aae0fa639ef4be9bd3fa8b81ea5d4fa01b0ef80cc0039012c07c0000cd31db70c836005b0f66804, 0x2341e400727b7246800706e9bd3c4b5bc37632000727ac4258002b956034ba9f510f20032cb27d1da4c1b858e0dc4c1986d72fe546921bab8160003d75ea1b400327eda0e42a73de96e61e4f38e381600076513c1500076d, 0x4327148b4fe447b9329c9422047a51ca03704e48b0000192c993853326622478c83206508811e91245a6cf3de9bdfdc0f78e5bd9c5a43d22c0034b11622c0025848dec232000327e0dc1f8987950e32390726713594ee1bb, 0xf012ddcea0f2b8001119812900024698810f2504380033e315bbe596d20332e85322cfde7579b29042c8ec9491a6208b0001ba109422ae577e6dbbe5999528146168c0dcf5404b7e5a83fa614800067c62a273a2ad86bca1, 0x6fc14c8b15c3a2ad86bca1432714644fedc92508811e291280dc13919000113ed6f4a64cc41b81904408f1259472825a10c41fe01c2f07190000cf8c544fb7dfbceaf36aec6ea8408421c8711d9404e4dc1489fde965190c, 0x6d9a401bb690a603383f130f20cdcc8bee41c9064726703ca0718e022cc2864000e4f85c8b0006ef96593b696d9bb46476128a290d44a2dc4618d697ca5c1878985fef103e0b85a190000cf8c544eddf2cb276d2db00665d, 0x19975ae056212df3451582f4ddf2c85863d9d80731b01c00376e9847addf2cb6c68614f48037191db70cf2d06c03867039e7bd23a5f69f13e2bc5f8ced4e61e4be3f1bb378e3bef1e7efcd57901c001a1eedd308f5bbe59, 0x1a6806698ddb2ff78680cf5a0407056e0e6a85e6ae72fc83caf241a486dc0f527424a4953a0438af464000d31db70c976e1ee13cff48e97e27c578bf19da9e4f8dd9bc71df78ff342942b000ddba625fef03b24ad1eb43, 0x37c871e317a0fc604004321944b0d9c4f81c5d8110672e34c8bd00029e89a00976000db1b49ca2ba0034b697dec570001dbdee424006eddde2f0006980adc1cd50bcd5ce5f90795e483490db81ea4e849492a7408715e856, 0xfc167be3c430e8b62f3bd366e645f22e426faa3e08e7c235c8e913996108e29902260006ed3cbdea7afd7a6320001c808e11c000d5707d31ab9cbf20eb1e57920d2f3086fca381eaf27ba93a1d5e4a4956cbd68e89c9ba0, 0x303c73bf3bef1fe43cd55a4d4650e20ca2586cebcae2b12ad81a1b4a2a984d41a49e60d000633ab4710ca000ed8b40c0800d30d0f46b670ac14f837073546079ef48e97d37a774fea2e05c2f55d8fd4ba83c2ea6a73a0231, 0xf0be7fc3004f3ce13a1ecdec40e0ca796efbc3ced3c9e164b5c985c75ef09e3fa33036c5cca2ec1f738a796ca103200076cdb465000113c33db74c343d1ad9c2b053e7bd23a5f69f13e2bc5f68f19da9cc3c9708e03c6ecd, 0x329c2dd7fa3785df5c9b293036c5cca2ec1f738a796ca106b4006f5de6658006edcaf9a736e5b6d85740069a0a60334c0c8cc59702b0bccc7bc0ece80256d0f46b67cae424ae6f4cecc60aee5b227de3b6e19069ab9cbf20, 0x2b8425b3e4f652c8736b5dca2dbdb6690068000060c82a7a002b0bcde398f76e7b6b9a6829e98d1ad9f2b9092b85759499606844cd6e19068003bc720f3ddb757004070f242e397f0bb34ed79f709e5896bc7f0dd0f87f62, 0x1fd942418cc6c00076def1ab9cbf20f3e013cf384d9bd881c1941681ffbe99e004f2785b9353c7106ff7e22705690188356003b89ab2260033166505a0b40000c19054f3db5cd01a602b6ed17998f34ef1068d0ccb6f3, 0x3b9b2f5a2d16146f9e32414d446870000e0fc1b9ef48e97d37a774fea2e05c2f55d8fd4ba83c2ea6a73a02310b3c45e22d16148b5de9ea426258fb800eda6af9ef48e97da7c5f6a730f25c06cd25be83bf0b4f206c1351ab, 0xf01c3fb9a80000c9f76f07ea8ae0ee389e40a73ab73de9bd33a53851721f12fa5f001d50f62d112d100dd93a3a2fdd2f8006eada32ca2b000381b3e4f356000d5f073efab9cbf20eb1e5792798f29c99c0b8993dca3578e0, 0xf5dee1532bb56c72d4e800e0fc1b76b1a2a79edbf37c6bbcf7a474be9bd3ba674fea2e05c2870eabb1fa9750ecef0ba9f404622e42cf7c78861d16bbd3d4259d81bb274745fba8c000df376ea264e8af27f934be4b7c477d, 0x2a79edae03405adef50e9dcc5bb74d0535a2ae1466ae72fc83ac795e4834bcc794e4ce05c4f5793ce87579290b7b2f5a3a2726f08df3c64829e9510003b9c188d1c23769ac8b27aaca9e40c976194a5d4ed4a4f40013e950, 0xcf6d7016b7bd42d7728b6fd35cf7a474bed3e27c578bf19da9cc3c9708e03c6ecd25bc73d077e77de3fd087ff21e69209b03769721ec6152e1b2c02a4001c1d51729e7bd2fa6f51702f03a9753e80a88001aae0fc18060c8, 0x77471107c355520034c00c0a6320a9834cc5bb4d582dc9ea8bbc76d549ab9cbf20f3e013cf384d9bd881c194f421ffbe99e004f2785b9353c7106ff7e227056901885480034c00c0a6320a9834cc5bb4d5e4f545867b6f78, 0xf45cf367a6d5520001a00c19054c16e98d359ef3135c0a7bb4d5e9d6f7a85402a4456d7728b6f545db796aa9e7bd23a5f69f16e63b53c9701b3496a66f41df8577908c290551000edbde357720f0be7c0279ed9a0e057002, 0xe4834bca726713d5cf3c9ed5e7702dd5cacbad1e12f35586ed36dc32348d9568000680306415305ba634d67bcc4d7029eed357a75bdea1500a9115b5dca2dbfb6f2d553cf7a474bf17e31cc76a793b0f66f1cf41e49df7a1, 0x2a60d016b7bcc5bb73db5cd3414f4c1abd3ba85aea80ca2a91b7a2b544aa7839aae27d515c2ade7bd2fa6f4fea2e07a9753e81df11418735600383f06018320a9e7b6b80d016b7bd42d774ee62d01a6829eae72fc83ac795, 0x1d5389f07e0cc9ca9e7bddcd75ceb8170bc814e6c0eac5190ef4be9fd45d9231e94eb363f52ea7d00c38597888b51f3bdb796ccdda4c5588ad51000e4e8ad158007815bf29fa8dac7d31f2a79c9672c596d456000060c8, 0xe87b37d0f0bf2dc3c013af25a710ebc3a376ac4007653ae75c0000c069989938c82a79ef4002d6f7bb9aee9a0a7c1b89f54570a8b9eaa472fc83ca8d275479f931dcab9595561bb234aa51b2ad001c9ee22a9001c9f91aa4, 0xcf7a001a66205adef7735dd3414d93aadef1db796ab1f00609cc77f708e01e4f9fefde1f8e748f17e33c8738ed5b0f66a7304de3ddf7a073de6bd09e787b4e0ddb998ccab40072def0def9eeae72fc83cff86009e7bbd384, 0x74ae4cdd1e82a620cd800ed9d915c800edbe00c1398efee11c03c9f3fe1f8e748f13e2fb478cd8ddab61aceee1e3fc939ed9e4fd1fdbf458985592b71445ce79173001db0b9973001dc6db2b7001dc70e2b200003064153, 0xd5e2e43e3c2d689d51fc6cf7298563ad019c136caad3001c9631ad0001c95fa2c7000f5f9daba000f5c80901000d3f3db4bcb3de3b6973e7bd8357397e41e7fc3004793e7bbd384d9a37fd0b83e17c3ccf00275e6294f04e, 0x6979dda799be0e6abaa2d373ae05c2f20539b03ab74928c877a5f4fea3d29d9752ea7d005c87c30e97e2f1b37322fa2019f7d4fcc62f61eea4508ba9496445c00754e0dcf7b02a4203ab9cbf20e49e61e73aa575d5e4f059, 0x20016f659b3d68e89c9bc237c9e9e3117000f5c630c80000334c0c82a7a001a662ddb2ff789ab22e8f4cb6f355a5701a000d23bdd5680055a03064153cf7a001a66205adef7737e6bba6b51053d30da32ce506ec3ab28e8f, 0xf0be7c023ba793debcf384d9bc2c3ff7de1e6780117875ee4ce27155729820a961356003b28b01600001a37801814ca9eed1c1a6f516d3e0dc1cd5754190b45466ae72fc83ac795e4834bcc210f29c99c0b89eaf27ab2eaf, 0xda7bc51eef332c57156e5dccade37735d501945b7917ef1db70c8b0357e00c1398efee11c03c9f3fdfbc3f1ce91e2fc6790ed5b0f66a73483e3ddf7a073de683f9b04209721ec6152e1b2c027a001db7bc73dec1ab9cbf20, 0xf24e7b67a800012ff78153dda0332e8340a7a63278e0d37a8b69a7a64ec5741b78ddcd748bf6d5622c3c0182731dfdc23c9e79e7fc3f1ce91e2fc676ad87e3d36f9273db3d3d00006803029cbfde054f76e98c9e3834dea2, 0x6d19413d0004f52ff7815306803193b15d07b21bc368ddda398f6e55409f940706e263215173d72fe54f3a1b42159546000069a8b6980ccbad75bc053edaac458780304e63bfb84793cf3cff87e39d23c5f8ced5b0fc7a6d, 0xf20dbf6376ad87b3539a41f1fe4bd039ed9e1fcd821027e9b52e43d8c2710960509f3384d4050001d94280500000332eb5c069995bc053d31b2328368c9fbb4a98e0d43a6f516d36f845fc9a5f5180001a00c4f4a3332ec8, 0x6efa4349b1e3040013d4bfdda0d006698ccbb232836847a140ec92b0a00034c00ccca0d3646506d193dbc6edcbad70299531c1a6f50ea26bbb4dbe28cef1db4581abf00609cc77f708e03c43c9f3fdfb28f87e39d23c5f8c, 0xaca6ac0005064e0d1bc661019975aee516de9ea5feed6b9a633e1d9d0e4ada1a3d3040dcd5f06e2632019b97f2a86d08565518001bc327ef1db7968b0073cf7a5f8af17e31cc3c9d9bc71df43df44840d580064f94439b6c, 0x22e3814069b22e0014605064e0332e8346f1985aee51d909e9b468e63cd133b336357a45b66d3dd9a88ef27e3eaa80d5800544778ef000d2dba95100051854d3d05063d9d1a20346f0c9c1b9abe0dc4c6403372fe550da10, 0xe97da7c5b98ed4f25c06cd25a9af8e77ef41ce3c809a3606ac0038cd2c2684d0000c5de1be6ae72fc83cff86009e79c2743ec4653cb70fe164b5d786f4d81bc007650de1bc0005064fbb41a053019a61bc66151854cd5e4f, 0x341a8b6985064fbb72eb5c0a63835037c3c66af837132b4a01cbf20f2a854f3f26ad26ac0015ae27c1f8337c64fcf7a474be9bd3ba7f51703d57a9750785d4fa02310b2f111f26cb80a00000343a8c9f7680ceda1bf9ef48, 0x70bd4ba9ec9d81d01d922830e8a00000ccbad701a117341a8b6985064e54f41e9835793d4637cea9e6789f07e0cd7728b69d4014dcbf20f2a348f3f267121e6ae5653b88d8ab9bb552a88000733c67514600022e03341834, 0x8746f0eb9ab001db41a6a2da614f9ef48e97e2fc6398ed4f2761ecde39e49df7a0f442d367f3c4daa88000340a0c9c8b80c2a7a0f4c1abc9ea332eb5dca2dbdb49a0d45b4dbe35ce0e6abaa799545cf7a5f4de9dd3fa8b81, 0xf13e2bc5f8c731da9e4b84f1bb378e3bef1fe68fdd790720001a117341a8b6985064e0332eb5c0a7a60a9e8335793d4635d6f994750369451de396aa2d5ce5f9079ff0c013cf384e87b37b1194169e5b87802e164b4e23af, 0xcbad701a053d31bb65fa7a0a0c9c8b9a0d45b4cd5e7c3b203895e836868f54635d6f9945b4b6f6ee6082c03763d9d81cf07ea80cc3cf99379c811b39917ce24cf9dc552038003d75be6f000698edb8641b039e7bd23a5f69, 0xd14915a3b6bd1c1e40036cf6a1600000e019975ae0340a7a6369e69d449fb4d9a0412a81bc05065438328e612a6dbf43e56dcacfb473740a0001bc66ac9edf9b7037cff95914b4467cce1996760a000364368d1c0dc0000c, 0xcbad733e754e0fc81c0900f2ae5d0deaee48e84953a0ea40381a6560f245f3ab431406083c800ce99d99e68b6f8db3453a766e608001176f8db3453a766245c0068b22ecc922b6b453a388b800d15a2d9d117000a402c1e3, 0xa7a60c11d7de02f0fb17a0c20648d1163663869b982001a474a6786627d800754e0fc81c0900f2ae5d0deaee48e84953a0ea59d4d58a03ae0033b6746686ac0067ce0fc1bdab3f12a78e27e8acf07e0fb15ab0c6080000c, 0x3040000665d6b99f1b38796ed94747a29654609a1b45cf078da46753ec1e400376019975ae67c6cfc1f90389e4927b65f58f31e55cbeaef29abf5a1be78c9abaa30aea4e048021b7424a9d021c726e88ee75beae348d5034, 0xdb1b7e5622c0039249ed97d63cc79572fabb90794d5fad0df3c6ea9c1dc0900744e84953893b886fadf281a40332eb5c0a7a633e30a4d41e727e8d654609a191a366e645f241958458058d31c2a4b049d00f2001ebad2, 0x4f400383e93d1c28075228d289e800675ceccd914000cbada5bb37722d95b3f9e3664ce341ec8d1cd119f6763ae0032887322c7400021bea9c1f8365dc9eca8c165122d98736b7b6c63832b6a015a5690ac56ad24e4cc999, 0x90ea88003d7518a30003d25b4a30001530180d01be834386ab8380e0a7a61a2a7a67edd54668ed283a8501ab4f400383b37ceccc4751f1cafa44bd0190ea1e2211b7194a329ba2651800392c7d5180032b2904f4cdd98e76]
private def sub_c_1_5 : List Nat := [0xe41d63caf241a5e610df94702e27abc9eea4e87adeaf2007702decb255ad1d1393784e80df21c78c1e4a99993a0ca8ebe8f4520df41b1d4f59fdbe0b94dbed5a5ea0f339d13528c544aa4172235621e400727c40ac400725, 0xd31a0f3f1536f8914ad26ccf99e345e8e61484da1b3c116dc4cca7aca7ea36b477b44ac418f751c74d018800e4b07d58800e4b11d3d00016223aee47c4986640038c1622c400754355c1f8300e019975ae0340a7a6357397, 0x77ae1764f4c019a2cf195368acfd0a199ce99d819b3666fa50cc800d17d5518f54e0ca3123999f32569365cb332003a9753e81c1845a2bdac93682dcb2f866400727ade22c0003406e683833c20b2f1118f54355c1dae00c, 0xcf17ace1b37322f953227b1e19c0075449bedd262b1b86bcd5c8007aeac558800624ddd82dd8562003dae756865633b3a766e9e80003406e683a6ec7e0fcf5c0a9ce91d5518f4bea5d47a9f40e9dd438374f784165e222d, 0xf502d94d331aaeae44b657d22a10212b654e8d6f282c001c9f1f2b9001c962d1f6001a6328e8f3da0d1148376b8df350367ea9e67da9a0655c19e10597886ab838532a69e9460ea48fbc0fb68e178d0d4d3375731f03c049, 0x599d1ce28c1d431c45e8e74c2d99890824a25b2bbf30c20b000037d07d3763f07e7ae054e748eaa8c7a5f52ea3d4fa074eea1c1ba7bc20b2f1116bbd70bd33aa65d6f82e7dab4b42da83cce746ce84d460ea3ec22f4702c, 0x5e2b8ee80670001e7a6ec7e0fcf5c0a9ce91d5518f4bea5d47a9f40e9dd438374f784165e222d77bd5360385d92ec8c3eac0e00380665d6b80d029e98ca3a3d14b2a3da0dcd003163a665bf37c173ed5a5ea0f32d9d09867, 0xe9dd33a7f51702e17aaec7ea5d41e1753d92a7360740462165d93c430e8b5de82c22c19f30e7fd4278d9564f3ae0c5bb3382a795b4511768f9d73b343058003aa707e0c87db4b63428ca8c168dcad9b5a28ad3d52084b7b7, 0xec46501c0b4f2ddf78799e004e0f85bc925ae4c671c475e62bbf24731d1d60a99f0321e40076511019c0037c6b80d114e98ca3a3cf6837d419f9a5fb5ce854d3d031001d50d5707e0c0380665d6b80d34c079e7bd23a5f4d, 0x5819d8e9a0c33db7bc0530f3cf7a474bed3e27c578bed1e31cc76a792e11c078dd87b378e77ef24efbd078ff21e8bcd0b44d47c767c4811004d715790f2003b897d11000033b1dedbde357397e41e7fc3004f3ce13a1ecd, 0x3b44b5e11252bc5f43c800ee3614be800ed8c3c928006f9db79ef48e97e2fb478c731da9e4ec3d9a57935f1cf24ef8447a2d9e420000506f80332eb5c0680388b229d31947479ed06fa81b3fb5cfc0c47568e663a45a1e57, 0x67ed1747337cec19d23c7954e003b6838793b340165d1690e80d83da7b93d0f8e143274347e0f68ab3313999001d940d81b0001401600e0199741a6986f845b28e8f4527b41b879211ab9cbf85f3e01108a1b42ce1366f96, 0x6814f4c6ae72fc83c2f9ff0c01108f9e709e37a1ecdec46501c796e1e7680170b7924b54f0ce388ebc2e3c278e8bccce7ccbda80a9a450c49b341aa7c9fa359507f6499463694bd1c8d99cda4332003bc1d06d2c7747a29, 0x3a0da59568f452d174736b15e9cb2baa7ab4184742cc7c55e48f3e0dc24e7db1b811e0014ba9d8af554132a7001de327e8d654201a2e6d8826c06509a11f14447800eca200400006f66803c850059867b6f7801c0332eb5c, 0x6ceca98ee8f453a2d9fb452a63a075067d1d1c857b3146ca9f2bc66ab418474000ce99d81cb37d283a00073d731db7a5bc9e39e33c5ecd77de8bb4b80efde43a476af15e27c6f8fef1da362383f409ac96e5d48a8543108f, 0x708e036692d4d7c73bf3bef41e43cd08fd402d07464f6546c33688f0001401676d333d2de4f48ed5cf5cc78bd9be81bd80ccbad734c05306803b0c879341da5c271cf18efbcd08fd402d33f78af13e37c7a6b25bde0e8369, 0xd43a6330b2ac9ed9cf1e7f0a00381a6571d00dd14b4467cce1996761d00005e67fd420316368348adaca9b3cd1dbc005b47cecd0c740000f214016619eda0380665d6b80d029e986f6680ccf3de91d2fb4f8bf18e63b53c9, 0x3a24eb6fc2f0bc5148c531a0288c2f000ed8b74e8000f3dc839ef48ed3e27c578c730e17b5384f1a877c7999001a603c88fcc2cab27e7f0a00380665d6b80d01ba29688cf8ebb766719d8a9e5622e45c0000ccbad703c88f, 0x7c206416000e7bda5cc3804d5dfbc8118000b18317780bdab9cbf20f3fe1802384e87d8bcb70f2544b785c8875e9b02f00058c18b3ff6def1cf7a474bf15e2fb478c731da9e4ecd3a09d78e3bef444fd0ac5b0bc178006c4, 0xcfe78d9524b65d93f41b6706ec99a233eced9d19c6950660b000039e0fd5019eaee41c9393381ea4e84800a0254e8019800019975ae0530a00b3bc07911fa84f18e822fa0cd0199168178dd8c4231ab8026cd004338e219f, 0xb002800076c46023c00698e0fd50d50500bdcf7a774fea2e15c0f53d93b00ee3b230e99241079000568647066f0e5f90795421c990ad860bc001c80ac0a00034c35d6df947479ed0720000665d6b80d34c02c6ba75350e61, 0xcca0d3646506d0039b1656072d7334e57cd81e7bc76d33228357397f0be7c02384d9a0e3cb70f3b4f249685c78e61c3d879001db03d87b00023f0cf6dd31cf7a474bed3e27c578bf18e63b53c9709e3766f1c77de3fcd20d, 0x254678ed105774f2496f0b7e2f09d78da24449533edf978e7e34a1346ce66228c50c97243c800de07649582c0000d02980cd31975ae00e05999764378ca0da1b164fcac0e750e61cfe7b43c8e065ccd74780e0000332e82c, 0xe7bd23a5f8af17da3c6118731da9e4ec3d9bb138e79277de89086cf87a9b4960b636705e2446515865c4109084c1e4006963382b0000b0ef0667b6b296f19873db7ed5ce5f90785f3fe180221b709d0f66f62071e5bbef0f, 0xe48843ca726703d5e4f728acaed42d9c416d8eab92af2af8d43c800191c1f83378cc2dfb9ef48e97d3ba7f51703d57a83c2ea68c45c8593b8f1133dbc46c6cdcc8beb8e314324771c000194b78cc2d23bc76d3322c040079, 0x20a16c5cecbd68f09369be78c9a951015c756b4e203b2963800000ed31a3727b216521585e6ed06814c066c86f0d1330e67d1cd0db102c2a79ef3bb5c6ba0e734e51d20df19ce6c6361e783707ea8320c10e072fc83ac795, 0x30e8b5dea131d02d8d988b56055c70000784d2194e516d83a3b0f74eea8290b39c18ee987212076d2b4c695b1d0002b0ac05e65a9175d01d0003aa30ae0fc19be329d5ce5f90758f2bc93cc794702e27abc9e743ca357bb5, 0x3b4c68dc9ec8406056178d0c16153cf6ca5ae66d0720d03c9a0d45b4dbe66c649a4c9ee516d9a4376853e0dc1faa30a3043839ef48e97d37a774ce9fd45c2b810e1d5763f52ea1d9de1753d93b0118eac0b2771d93c4, 0xc9a3a00000e0ac0305e698d1ad0c16153cf6d701a079341a8b69e4f6539b5be66c1c1de0cc880169867b695d0a7cf7a474bed3e27c578bed1e308c398ed4f25c278dd87b378e79277de3fd179ad9e220a6580024a5e1e888, 0xd1ad0c16153cf6d701a079341a8b69e4f6539b5be66c2ba14c70778edb864cc8b410022357397e41e17cff86008e1366f62071e5b8792a33c76882bc925afc42e3c278e3686212530f2f23494b7323a11394cbac22000771, 0x349c2079db3b70bcc44000e4b0b8900001c1c1f8337cd5ce5f90758f2bc93ca389eaf27b5785b1722c75a3c24da6f935aa222e001be108d5ce5fc2f9f0088450b21b709b37cb1da25af089295e2fa3800000e0ac0305e698, 0x60380000340f2683516d301da6346e4f642ca42b0bc0a6031a182c2a79edae66d27adf01ce51cd8db3480881c1c1b83f546146088bf3de91d3ba674fea2e15c0f55ea0853a9ec943db005c8b17647d8c3f61ee848056197, 0x568899289111c00034c64f0f20382b088ccdd50c100ccbcd734f834341a8b6995ae0fc19be329cce14f9ef48e97d37a774fea2e15c0f55ea5d41e1753d93b0118eac162164ee3b278861d365c0366e645f19a33e44b0ec0b, 0x182232f35ccf654c160340f2683516d3d3edf333698c9eca746853e0dc1faa15a304364706ae72fc83ac795e4834bcc215f29c99c0b89eaf27b946af76bd6eb49000b7b2f5a1c42586cd4b9eb53ae89c99bec7b551e32ae, 0x6c795f423242a3a399cb7c64214f57397e41e17cff86008e1366f62071e5b8792a3b4415e492d707c2dfa85c784f1cc57b9f0861cd4c6d2224491b18b8f309c43112001d9443086001d94d3912001db1191110000382b0bc, 0x2451046512c16c6ce28c43836268431a890b00930853001a6f51663da701d0aa17db19774fb296f799c91000d31a34070561780304465e6b99eca982c1c1de0cc8980f399b27880068683516d3d3e18bb6eed65399cea651, 0xcc27503c80001c1585e0340a60334c64fd1aca43c9a0d45b4c4465eccf999ae1d468ac934fe7b2a3945be153d1da10163391c1de3b69990c42004c112e7bd23a5f69f15e2fb478c731da9e4b84d9bb1096a6be38efbd179a, 0x452d119f3386659d889000ddb95f34e6ccb4dac700000a60382b6ed068030ea1cacf6d732f6696cf95c4466ccb4dac440000a60382b00c068750e567b6b9979b3e7f4961e4f1e8306ec99a233eced9d19c033d2a22000073, 0x6d61e400034224decd06a2da622029b69d1ed159f80e0f2c882b0bc0184aca9b19d17bc1ae1abd3fa4db5997001a0f3a0ea663a3895800ddb95f483752440004405301c15b7683401872b3fe7b6b9979b3e571c078f41837, 0x67db94fa8443bc448007b46d9a3cce0000f20d36993d6d9a3ccb80064cd3f306c86d1940890000f214c1a0883419835137cda6220006c86d1940440000a60382b0340f22208937b6d268347ea2644cff6992232e8a542e60, 0x180003c8530680c4446d3dd9a88ef27e340a801bb3edca7d418800f68db3288880002203c85301c1585e0340184481b9a0d45b4c9e9976f8161b6322d3e4ac18953de00c4000790a60382b6ed068448cbea24fc6815019c, 0x6e000061532843bdbf034000033768bccae4881882c2a6cd877e7d6fc0cc003510660c40037cf6acf9b9660cfd9f72fb1b01c0000603401c15b768bc0a61e418e576cfa6f2f6a26b9b4f3db7c2a7a7c16037688cf819922, 0x4fca8372879d1ed4c89031d228a007000d206ac8900001803829c07d449f9506e56ecdddb969050b97c18b24d228a03c800f68df0060330ac0d01bcbfcacdd914a85cd6d71bf68acfacdc29800059bc018e906ec6af47b53, 0x80e14dbf65ddb00cc0067dcbecd19567750acdc298000189fb4daa06adb972ee746fccd33e83400003bda031d220ce03ea24fc681506c8dcba39143776a5a3c19800d22dd419856069958164bf066003da00c01c14e03ea2, 0x660d0298566301e45e356de1a003c800cc7a05946f0cc92fc3c800cad9658f053000cd98d1db06800349831d299e59b033000df00600e067ed5bbb7250ba3b3ee5f637b233f00e00003bda00c06648b480566ed9441a6a2, 0xcc4ca9ab66bcf8d7118000d219d08933469d9f4eb800d200c5a9322d228a32b336de12fcd3800018dd9b9690cbe0c41a02c97e2f32b05632e0000668f6ecdc99c690cbe0c41a67927a0000700cf6ad21bb3776e59f72fb38, 0x6fd9b0a17ad47b9e49e800ca3a3cf6879001ed1be00c01c1e49ee7d6fcdcb28e8f32f9ac2b3222440380032a64f990cb8000f203bda37c0184f4cbe5134edd4ede910ac0c4eba3063450b3237e64f9ac9e800019bc25fe64, 0xefcefbc7f90f34906c046a52e2721a2d2001a073ce78674b000067d284c6f3c2b9001a63da079c9e031bf116cfbbb65fa3d6340b119000d31ed03cb7c0199adae37e22d9b0a14bf47a0b0eb800d3193c061ed654ca735b5c, 0x784f1cc6187bad1fbdbad2000e5fc2f9f42d1261f0b65a8003bc199d3193ceb880c33db40668d6488cb2eb56db1a6f51407cc68f55cfb46f84f4aa879e7bd23a5f69f13e2bc5f68f18e63b53c9708e03c6ecd3184b538f1c, 0xd964ab5a3c27406f90e3c68ac9054bac258400006232cbbb61ab69bd4501f31e98c9fa34ebb2447ab018d6826f854f44ab9f684f4aa879ef1db70c9990ce201696ae72fe17cf8045a8e136683813824fcb70f3b4f249685c, 0x70ae07a9ec95e6ba7603b256061d175d046400383f3de9bd31c2a1a550b505b2da001c9eb9ad40006abaa707e0d975b3356db1a6f51407cc7a6327eae72fc83ac795e4834bcc794e4ce05c4f5793dd49d0eaf2007702d8ad, 0xcef9b1922c0000031ae37ecd99f58dac00003bf3db56d3798f51407560003da37c01c4f4aae980f3a372780c3aec911965d6adb634dea280f98d1eab958054d8d689d04c572b3665a5c1b83f545186096173de9dd3fa8ada, 0xeabd37a96ac70bd3ba8ec9e9fd53835b359658ae84ef44853b14162001d5383155f6e6e969170b6774165ad2000554dd7b7a133bcc5ad2001eb8d9b9917c6e8dd0003b9c1c28264904b0800698c9fa35908566f8ac16035c, 0xa3873592182a9b781458f0001a5945a8b000e5a450f01e000393e485b4001e916b2d6003aa707e7ae0760385e9dd4764f06e9ef0ba47552aa588b84ef31663684bb61823924d3961e058800314d2e3c078000e0fcf5c0f48, 0x585a41694820d8146d49627322f91719a1e1730b6acba13844a70f0001d3763f480e1cf7a6767eaa8c7a5f51ea677383b81e9dd438374f784165e222d77bd5360385d92554369705e7424a69343165ad6d2ae09c3c0723b7, 0x6285d0ba000ab8b2ebd6471e8b2c00050355d5383e98d5dc83920d2e4ce07a93a12004a9d021c41b158b1000355d5383f060ac76f4c64fd1ac84aa879e7bd23a5f4de9dd3fa8b85703d57a9750785d4f64ec0d58771d9187, 0x30497adc2d9000f5d6cacb001c1dc092a712770d5754e0c2f3da37c27a5574c68dc9e0311b1b345c6ea560d3596bccb8add5bc3654c02c2a655f3badf6b8dfb3667d63634c00727b90b7c00727ba2b780006c2e90a96e800, 0xe41d63caf241a5e60b1794e4ce05c4f5793ce875790520016f65eb4726f09369be78c34c6c982d26da99c8c8421594650b6af55b579acb5b234c001dcea81585e698c9fa359080c2a6c60166f0cfba0928b4c5e2b7b3665e, 0x333db5bc398781cf4ca05d72fc83cff43e16e11d7905ef699e349b373328878000eca1742e8006f80334c00ec9e8c960318cfadf82b0bc2a60b346b4ccbcd5b4fe6c649a2b786823b6c87da13d2aa1e783707ea83c357397, 0x5b3e8bcd2544212161e89c1951456c800d2e9512a000ee373d6c8000b9c3dc2380f3fdfbc805c001de0ccf6d730f039ef60328173c2f9f774781c23c7ef6170007781e1c3d38b84700e2fcff84ed03c00022cee9ee458778, 0x781cf4ca05dd5ce5f9079f008e0fa1f0b709b35d798af2ddeccf26735261e34a3645c6ea385008fc218c409c813050522d9001de0cc898161867b6b78d90d58aaf0f4a29cdc279fe7bd23a5f8af17e33b53c9d9a9d78e3be, 0x315df7bda67352e4e3496c46c8b8dd4098e021843000161db7bc3782abc3dc279fe7bd23a5f8af17da3c63c9d9bb138e3bef45e690843d1944b0d9c5182e27071c042a4b74007783322636468e6722c3b6b782aa0316cb98, 0x59bc33ee826fcd333665ed14c91ab69f1a7de0cc8801e0219869a910c003b46ae72fe7c02384d9bd8b8792aef7dacd48000b9de0cc898d91a399c8b0edade0aaad95c4b75cc3c0e7a6502eeae72fc83cfb83e87c2dc23af, 0x5600b0a98d300003335e5d32ed5b6c69b80fa8843000f68df00669801d93f4687927a219a434e6a6d4b4867d07234c2b23d3aeae407000560c632eb566cd99c69800f68df00713d2aba603ce8dc9e03119056178b00a9b18, 0x1c003302856c475c0032a6539ac9e8001a60c74c7b401cdb03c888338161be00c6b8dfb3ee5f654ca592e6c285a299ba85cb28c0d58f0000038440586f803069b5c6fd97d95329cd850b3ae8a6628c1428d30002182b0bc, 0x5400380665f6fd9773d8562a7bb45e669de07647f2053b64277615c3bdbd0fa8f0001a6b4f6a26fda7069800019a61be7b401c161b619c1101e4698311e04f44365f0acd3b768bc561990a9ef03579d8eba29d26d899be7e, 0x687a6f5137bd11a0603ec8f07a3b4c35c6d1b6327e5d646ca733a30000158f2e5d3ca000076d3d44680ebe9b6ac9f95000cdca02b76856cbad71bf687284028006c8da7a893f2a0dd8d88ef68e67db94fa9d7001a6dab27e, 0x97ecdf2b0390720000700cda7a893f69b340a81ab6c86f03c1951d7014cfb471e5460d71bf67d637a298d6edcd27940065dcf6158a98bcde08c00000cd30797768bccd276dae65dcf654d8c0fecfa8c1b868d3ca001a667d, 0xda7a8b4d8f06ac0e5bfe7d0159773db180140001c80e01834f69ea2d36d590480a340cfb473736ff9f4eb8f0d30d743ce51d1ecdd94b4b63f9df2b3340140000600e1a6797306c83ae82328056cd6d71bf67d285a1f7868a, 0x6d68c0000796e99658d9d73ca00346a3d6499e0eb800668d983c8f0000028066980adbb407153394c619e64fcbf99345b703a8de0ed9a06c7a8b69c07db1a7d22b6b50ba3914839000ac33de9c6ada8b4d80e000030070d3, 0x10081d607b949a984afa6fb98e611af3d3296bdfa8be5b2003bc199ca02002e32a5609cd20c6a580003bc199edae639ef60328e5fc2f9f77483d0db84465ded0046d87c6cd58000ee360519000cbad5b4dea2d38ca843659, 0x482909e3758f30b80002dd3b89bd38753d97d45e3758f309c000754e0fc19c4f20eadd2fa7a31e94f0936059788b7400698cbad5b4dea2d389174734dd1bb620380cd03bc25fe64ca0cab37e7ccc602bbc6193321882e1a9, 0x6ada6f5169c48bb620380c2a7a07784bfcc99bc0533ccfed5f3e663d319434732a636d3514e84d1ad99a3656cf2b6783707ea856968a705c0e279073de9bd33a7b8541f7011b1b3b975756c270001d51689dcea6b0765f51, 0xea2aa0e22a3368aed51800ea8b4783f06cff975b32e0713c839ef4de99d3dc2a0fb808d8d9dcbabab616c000d299e5a32e100054c1ce5d6adb634dea2d3901f40ef097e0299e67f6afa613836b6e39583cb664e00001ce5d, 0xf504f3b4d7a1fd95460366e669fc3e064b980076c1fe3fc007783322e82e7b949a984afa6fb98e611af3d3296bdfa8be5c80019e706e0fd51688bd5b1ee7ba261547abb90724e4ce05d0d692544305b4c15c6003a474d, 0xcfd959b51d76e0b8571f78c326642e1a91002e903ae45801039eb984e690635270000153bc1991006a42e65d0159fdabb56db1a6f5169c80f98f57397f0be7c02384d9be5b878ffef6768c3a2f8c0b991b7758f369020040, 0x11823689d5c6001c869713a274007783321fc2e65de7bd21cc76a4e69063506227b9af28b1b6cc75f2b26614f185708000739776c356d37a8b4e40701854f40ef097f9933780a6799fdabe7ccc7a613813dcd79458db66, 0xd1d94192229655a3503ab05c20002e698073975ab69bd45a736c407cc654c0533ccfed5f40ef097e033322e1f3ee13cb1873523ff87f7bf0ae5fbc1990ff86737e7c27b9af28b1b6ccdd103a0c3aeb8cd9c3514e101582e3, 0xc32170d4ae149a984afae35c89c00037440f966e631bd096bd1ae79572d1972000366e645f0c55c60034c039cbad5b4dea2d39b6203e632a60299e67f6afa07784bf01999170f9f709c3fbc1990fe6a70ce6f5c69143136b, 0xb66ba000707ee898571ae1586771c4f20e9ea8fbe2f32bf6bd738004c3dd3832d5300a8f90726ad35d85b2e1000f496aad50000e72e80a6799fdabed86ada6f5169c80e030a9e81de12ff326981e1959186514e19bf3e663, 0x2a6cf33e681cffbc1abcbfcdf990786563ca8c328b74cb29c383707ea8b4573ad85e660174720eb1c9069726713d5e4f55c3b816cd9ac378499938000ea9c1f83651e7bd37a774ce9fd45c2b81ea7b2507ec0765574c39b3, 0xcc21a1ab8653cb9459c374cb3a398de89d08a8da36190b86a43167940eb656024d4c2b8cafae43ca003aa2d1e0cdd32c95a5b1dd130ae35baa8cee720587c996ad69aec2d951800073975ab6d8d37a8b4e407cc602806698, 0xd3193d9c7304e1ee571ad825a9ccc3b988c1cf4ca09c7eafec812d9000b8d30fb9f2d18453bf27f04096c000cbad5b4dea2d38c9c436596d6a8c00681de08c000270073975ab6d8d37a8b4e407cc6028066986348c33e681, 0xd53abdcbf43d6861e3023e5b2000d4f78711e5bc2384707e7c7ef3df14e63b3f385d8003bc2e425b1da352365c800236c7946cb9000039cbbb61ab69bd45a720380c3cb9915180acc2d5f28b74cb3cb7bc19997e8c04605c, 0xf31c98f3f9471327aae6af3b9b2d79eb4ad26fbba3c65be9296f8000739776c356d37a8b4e407018797322a3015985abe516e99674c64f6712fd187304e1de3b69990b86a44672d5b2b904e2ec25a9cdc5b98781b139e85d, 0xe0dd3de1070e7bd33b3f4dd8fc1dc2f4bea83e3898597888b51f3bd59a7d179ad4b81dd16a000d7af51c8f050e2b3593db359a0001ce5d6adb634dea2d3901e5fa30ea83e389f07e0c02b30b574e1ab9cbf20eb1e57920d2, 0x80e030f2aa332e21922b6bca07940000acc2d5db365154600138039cbbb61ab69bd45a720380a018797324bf460a8f30b57ca2dd32cad9e0fd516ff3de9dd3fa8b85703d4f64ec076461d6a7503ca003a8f533b9d23aaa31, 0x460c6b2780c28465c436596e2b5000270073975ab6d8d37a8b4e407cc6028062a332e21922e505a99fdabad94e0001ab00cd30d983ce8f6e2cdda1142d099dda32d90000334c7ad638dc727ad40000e72eed86ada6f5169c, 0xdc0382b00a6e2ddf44e6b10d944f1b573ca00005698073975ab6d8d37a8b4e407cc67953865697e8c18d64f66cb5330b57ca2ddd6c853d27a5018839001a47480315b20034c039cbad5b6c69bd45a7203e633ca9c32b4bf, 0xf0be7fc300441886dc2743d9a8cbcb70f306768e62003084b4c3baf5a912523aa6576272d24605c68c800771c96b500076c30660c001a940fde0cce591001739ef48731da939a414ccb6230ac014e9c00000c0739f73db56, 0xd5e77055ecb0b7ad1e11be4ccf193824126eb0d60aff5a800392c834e0001c60ab156000070560180e477e7b6ada6f5167d0dd01f411e5cb2c572b66467465c056616af94434065ef1864cc85c35220033a074e1ab9cbf20, 0x6af947410680cace98ae64cac8cb83707ea86a9462d15a9cf7a474be9bd3ba674fea2e15c0870eabb1fa8767785d4d07a310b2771e222d48eef4f555d5feb86e5a32001d5168f07e0dab9cbf20eb1e5792798f28e27abc9e, 0x2ca003837133cf5a56c0002b5d5383f0601865c2b00ae7bd23a774fea2a01c2b81ea7b2732656d80771d92d1664b74c3dc046c66ae5d052ca594003d22ca5940000c1df9edab69bd440e73e86e80e0382b1e5cb265c05661, 0x1c158f2e5932e02b30b57ca3a0834065e41e7fc306f709d0f32656e1e60d03baf5809b032800465a24060efcf6d5b4dea20739f43740701c158f2e5932e02b30b57ca3a0834065354568b2b97e41e57932155b19932b2d4, 0xe7bd23a5f8af17e31cc76a793b0f66a754cdc73c93bef4485767ad4cc879f96c410ca0002e273353de0cce594822023544126e79d6065640eb5000771baeb000000c0739f73db560dc8cb449650c46a70cf781dfa6f51407, 0x4612ff322411011a8b28002a60e40500c0ac7285e6f0059a08189d46f1a4cd06a2d3901d42ed8453a7db1b47d203bc0000c0739f40500e1df9ec2b356d361bb51407d041a0f2e5932f985abe51465a24b2f78edb86431065, 0x5461c40207081ee571bf58c033825594080003bc199100e639eeae009b341500c0739f45d619cbbb61ab06ed37a8a03997015985abe51d04ac02004000017139f783320301ce7dcbb965ab6d8d361bb3e6a280e9bc5d663, 0xe99d3dc2dc041e8d8d9dcbabab54200000ca3bf2eb562a7b6006039cfa1bb4dea280e8c25fe56d05964cb80acc2d5f28b32cc99f3bc76d332170d4965730f039ef603282eb57397e41e17cf804775c2dd79e0709b34dff96, 0xde1a09bc1a0d3fa8b6c69c80e1000000c0739f40565d6ac1b843661ca2d5c5d0000ca54c06039cfa02877e5dcb2d5b6c69b0dd9f351407cc7a091819797f9872b6646af94599040cdfc1b83f5417ab4573ae0713c839ef4d, 0x1de00195778eda6642e0800c41bf9ef4bf15e2fc6398793b3539a41e38efa357a2ee879e208ef0019af44b1517a0034c68dc9e0301ce7d014159948bc01d9b4a9b4c0581940000c0739f4050652a6101b8b77174158e50bc, 0x3d4aa155775414a7aaea325603bc003145aeac000727c828c8007545a3c1f57397e41d63caf24f31e51c0b8993dabc801dcd97ad1d11be78c90560a2c26eb10b28193ca00392c5f2ca001950ef500569cbf20f2bc996c215, 0x10a003b63094640000569808193c3280c0739f72eb560ddb634dea280f98f2b68297e8c0a98bd1de8f778ef35b205034706e0fd50d515a5a27979ef48e97d37a774ce9fd45c2b81eabb1fa83c2ea6879188593b8f1116bbd, 0xb86a5190620feb0757397e41e17cff86008e13a1838f2dc3cc18ffef6ee8c3baf4d8b1236a36366e645f1ba33f75ae2ab0028000d4ace4feb10007783321fc2e73ded2e6139a418d5ee530bf28c240842bf8582001c8085, 0xcbad5b6c69b0dda8a03e63d040505d659649a38340ea2a675c0a0000180e73ee5d6ac1b9b5b741742e800040d301972eb56db00301ce7d0dda6f51407cc68f74164f01595a5feee461bc4a9ef3028b645e8efef1db70c999, 0x28a8c4324532f941b8a3d3db93c05778c326642e0620fe1039e8a0731a5539a416cd1ab50a6f080000d4f78333db757397f0be7c02384071df4c18ff774e4dc1a7f3d9df8b243e831d84200000180e73ee9808193f46865, 0x32f941b8e4f3da8f420706e0fd50d515a5a27979ef48e97d37a774ce9fd45c2b81eabb1fa83c2ea7b250f1ecd808c42c9dc764aa1553c430e0fd16ac2578ef74aa016cda8420000cbad5b6c00c0739f43769bd4501f31e98, 0x3c675148040001a0f3bb3e0720000735c01415b36953633a2c0a0000140301ce7d0281002b065178039bb3752a64272def03b20b0ae319063bd3459ab698038000140180e73e80ad31975ab6d8547a6c37086d4491603e63, 0x18039ae00acdaca73265fd3193f2f35617876c848e02b810018b2269402ccb695de2d8dba67f3c7a519c683ceccf8058000819d032b636659fc200000819d031683ceede114e7f496194000ea66278f471d445218800039, 0x354a6832eaee41d63920d2e4ce07abf527424003f12a740872190ca52f13ebf0660ca000d5754e0fc180735c01415b36b29ddb9bf4c73de9dd3fa8b85703d43a9ec9d801f8ee3b230f179171ba8f9750330650000502b6ed, 0x716e61e4f8dd9bc71df78ff3556865297af315033065001a600735c01415b36b29c9e197bc19915e6a4c085cc33db5bbeedcdfe5b878ffef661ed8a2e37573a4006610c0034c00e6b80282b66d65393dbbeedcdfc1b83f54, 0xadbb40600e6b802b36b29cc997dda1d410da399f0ba001e0f4c67fcc3a85ab68363b99730650652dc727886001a600735c01415b36b29c9fbb737b770cbde3b6e193326a4c08af10ce11c079ff09cf7a474bf13e2bc5f8c, 0x8bc8ba3e5d00cc75c0069801cd7005056cdaca72780bea82f4d5707ddb9bfa9f9cd97d4408eae72fd63caf241a5e6393794703d5fa96af2004a83f6b4744e4dd01be438f1a1912c366a5d4e976a663bc003146082f400014, 0x195146bc8663ae000d495eef0667b6b98781cf7b01940bbab9cbf20f0a013a1a11e16ebd2c5b1366e6696e0f1c27940000e6b815b2f3564121945d00acdaca776e6fd31c1b83f543541b4779dc713c83ab74fe95df03f187, 0xd9bc71df78ff45e6aad1f916d14621882402003b2894128000328ba0adbb40600e6b802b36b29cc99a737e5ed31b2122ac63afde3b6e19352150c09e5e1ee11c079ff09d23a5f89f15e2fc638b793e3766f1c77de3fcd55a, 0xcdaca73233ecd2d1d6366fcbda63b6e190b86a4c095e402e13cb76fed3e0387987d5ce5c02760b62844d9b99a5b83c70a01000250d480e6b80282b66d303867b6f78653bb737e98f3fcf7a474bf13e2bc5f8c731da9e4f8d, 0x552804002015506abaa707e0c039ae00a0ad9b594eedcd39bf4c73de91d2fa774fea2e15c0f55ea0f0ba9ec9d808c43f0593b8ec9e218749d17ae82365c6bccabdcb554001eba7f550001e92eb4fe0002b6ed018039ae00a, 0xcbfa63278bc062c89a502c4501945d1d7ca1a39008650000502b6ed018039ae00acdaca73265e6ad9a59f347d06b198ea01e0dc1d542aad5ce5f90758f2bc90697263f3e51c4f5793d5eb579dc0b6bc4abeb47855b534653, 0xd30039ae00a0ad9b594e4f01997db76edcc9979ab6690cb9d01c9d7d26a145d326402c7745865000039ae056cbcd5b7680c0159b594e640281973a039cbfa6327b716ef9b0f19d467fa3ceb8000160300735c01415b36b29, 0xf1bb0f66f1cf24efbc7fa2f3556b679f13886cd345893a2adab8588560804001d44979fceb8000ac2f032ef0de20534c00e6b802b36b29c9e0332fb6eddb9932f356cd3bcc188396759fcea33fd1eddf49a854022e800014, 0x402e639ef60d5ce5fc2f9f008845c279630f6c4d9b99a5b83c708e100015b7680c01cd700566d653990d495e3021730cf6def01945d6e55409fb4c64f0162f378336cdfc3d32b84701e7fc273de91d2fc4f8af17e31c5bc9]
private def sub_c_1_6 : List Nat := [0xcdee2790756e7bd23a5f4ee9fd4518f4a70af0bbe753d921f85885930ef122f247366e645f2e3335414cf99331f1cd0088531e00392c2b4020034b18f31e0002b6ed018039ae00acdaca73266fcbda63b6e190b86a4c095e, 0xea7e7077f51022bcf57397eb1e57920d2e4de53ab9f1ea5abc5885baedad1e11f8ee8860df26889e2450aaa21c200005056dda0300735ccdaca73266950a78c709aaea9c1f830651d4ce85d6e55409fb4c64f0162f378336, 0x248224fc21801113c6009101000392bfa1800037e703d5402355eff1a2300de9d8b1a0200038c11222400056dda0300735c0159b594e64cd2a14328badcaa813f698c9f97db733a3c6de1b1e9069438783707354a30c79dc, 0x112164c3bc48bc99d1b2e3335446398ac34828d008080000500735c0ad979ab683dda0300566d653990641aae0fc1b2fb4a6f19fc328badcaa813f669d31d4fce0efea204579aac72fd63caf241a417b93381421d5fa9586, 0x25183cc999104f0282f000d30039ae00a0ad9b594e4f01997db70ba0cbbb732014cbcd5870e836f19fd99690d91b955027e0162f378336cd39bf83707ea86a8041dc713c83ab73de91d2fa774fea28c7a5385785df36487e, 0x3c2b009b808001dd3ba9b61460034c00e6b80282b66d65393c05f783322bb7680ccc82c0d49810b9867b68bc0cbbc337b98781cf7b01940bbab9cbf20f3e011c1f43e16ebdc26cd4cfe5bbe98a33c61dc998e9ea8d9cc9ba, 0x50ba632780b17819778336029979ab66f1c3a0f64378cfe023bc76dc32170d4981160b6c2f70f4cae11c079ff09cf7a474bf13e2bc5f8c716f27c6ec3d9a9d78e79277de3fd179aab4843679c42582d8d9a481475c22d94c, 0x160000735c0140334c056ddb9b72f3296ad93f2fe640281945d1d7010dc5bbe6cd1ec889104001000005056dda0300735ccdaca7320653afa6327e5f6dd9a542808d1e8a5916930100002b6ed018039ae00acdaca732669, 0x30e2b000698e0fd50d5162e7bd3ba7f5170ae07a9ec9d80ec9611870ca0000400e6b9bb72f6626ac1780000801cd733e0146ad2ff3105600002c0735ccf9bc1ab6800280000400e6b802806153d179f19e356d0598b784bf, 0xcad9ddba324cb22e80000801cd700500cd302b331356cbd9f350fac6ae1e599366cac2b000698d1b93c0700cddb2fd1e82c284c69a5682497bc43cef366428056000d23a40328a00001942e0a0f3ee13cb70f15819400111, 0x1a2773a9f9cea2045cbf95e4c82eb057e194384000c0ea9c1f83374713c83ab74be9e8c7a53c20b2f11315b7ba88b8688007ae300600007a4c006000001cd70050acd179ff4c68dc9e02c0400ccc4d59abe5e0f2509b334a, 0x436a0894000649965ba6716a6387bc76d3323bc4c87f222e61e073d328175cbf20f0bd0f85baf37e98a4046445c384007783321fc2e70f4e690630fb17d8ff481911001d944c899001d94550ef000dd1a9f06ea83014c2d1, 0xe99d3fa5385785df03e1ec30f5755e6e1f6c73ed48ac001c19da753f39d4408eae72fd63caf94eafabc2d87cd68f08df0dc47e594b1000011bb470b24cb39c7bc6193323bc4c928223cf5cc14c0006a5673b472fe14d09e8, 0x6dc63c0000e6b80280667df5ba2ca13361c02e80000b010039ae00a019a6327e8d159a2c5d6ed97e8f4a131a695a0b3bef1649bcccb0a02b8ab432e596e81e5da0e1299c1b83f54354301689623b8e279029ceadcf7a5f4d, 0x3125300000bceed4c5600801cd700500c646c907098f174dddb8e95d1fa299b6824979fdabe62299c1b83f54354a69689623b8e279029ceadcf7a5f4de99d3d18f4a70bb1de11ec0b3575e220e45aef47080001003b2c8ba, 0xe94f0bbe07c0b261de245e4c48baea1bd000ed30c9a959c531cc73d72fe14d09e8436a08db000353867b6f780119c5da698e1ee11c079ff09cf7a474bf13e2bc5f8c716f27c6ec3d9a9d78e79277de3fd179aab5b3cd98dc, 0xe4ce0505d7e2544907a1f819449a60cb8204344001aaea9c1f83698e60e2468f20eac183a5f4fea28c7a53c2ef9d4c2c9877891793122eba8344003536efa3f4c73064e6db83707ea86a94d2982c4771c4f20eadd2fa7a31, 0x45d6c6320601a2000779a9c33db7bc698e61c3dc2380f3fe139ef48e97e27c578bf18e2de4f8dd9bc71df78ff45e6905c5419556a1c06024c000deb7701997f4c7306a603805706e0fd514d2981a2773a9f9cea2045cbf95, 0x709b351f796efa490cf1877276c4b0cf59da708dd8c43221da4a48d2044980000ccc9a6398353016029bbe8f37b985abe80496347bc76dc326642e0ef132499cc3c0e7a6502eb97e41e17cff43e16ebdc21bf4c5e5a40187, 0x2051b9f64ab4489445702821536885000d2e42885000e5a209761d81b8760000831046f51d1ba3b000041083861173db1bd000e3041883000173bc199c33db40665fd31cc007398781cf4ca05dd5ce5f9079f009d0f85baf, 0x716f27c6ec3d9bc73c93bef1fe8bcd1e7d9f5682f9d8214440871032172ccd71d63764e84388700043881cb39204e885800ef06a787b80f08e2dc279fe91e2bc4f8df19db7a5bc9e39e3fc5ecde7a17139999e60fdb7210b, 0xec7b57aff0b706f27d271e21c001893d37a8e09c5707e1dc6756f3de73ce9c2bc2e7c167676c221600392b862140018f67401997f4c73001003bbc76dc326642e1a9133cb49370f4e6e11c079ff09cf7a474bf13e2bc5f8c, 0x462ecb561dc30fb3d1f45e02e4397f9d8194a5cf090a001c9ebd9e1001d47a6d5d3adb84272da3b0003a8f4d54b577709d60017030ea2c21c00085f05722f50876aed87d0485800217c15c8bd4d7a37bc8b97eb5c776ca1b, 0x742e882c9dc2484a9d021c8640e80cd374f842e5c2d801a2f97f940587eb806800e4f8a4a00003f1dd50563d89abfc55d7e216003899aaea9c1f8300ccbfa639800801442bca901e91d37a674fea2e07aa940ea5d4f6010b, 0xeb7abb90758e4834bcc797200f39c4f5793dd49d08593b9b2c953c27409d50e3c68641e0cb15c55a9945eade5868b806800e266abaa707e0c0332fe98e600200700a43679fa639deb7abb90758e4834bcb90079ce27abf52, 0xe0dc1faa1aa531c4c06b97e7bd23a5f4de9dd3fa8b857021c3aaec7ea4e71e1753d93b03a8231d59e082cbb278831cc3a3e74d1787201776e4381e2ff3ac3294b9e101a003899aaea9c1f83698e600208521b3ce037a639d, 0x156f10c3a2d77a7aaaeaff5aa5c81e5b346cb8ee583c001d54369704020f00000801cd700600d062d28a167c058d5a5fe6201a0005600bd340200735c0140334c6776a63879865fcc8d365fe7ed143472c99763d9d378887, 0x482b0d7fad50ea8983c569eeb8f721a9e0780014eaa10f000383f064e11706d86d0eb07aae13a16d1183a800ea8b44d5707e0cdd199008015cf7a474be9bd3ba674fea2e15c0f55d8ef0ba9ec943c83f60750462164ee3b2, 0x20421c001c4367182ca04a0ea001ba33201cd7005356d42d5f3e31a01850804706e0fd50d52d1079ab9cbf20eb1e57920d2f31c9bcbf14f28e27abc9eea4e85da900d5e7702d8b3157b2c953a2727ad1e13a037c98d0e3c6, 0xed3e2fc6398ed5b11e4b84d9a9cd20a66e38efa30f9a1520a0418d18691041320aa660f00012c16d06e267611a2000d485cef06659900801c02b57397f0be7c0220c709b37b1796e1e3ffbd9243b461c3ac3515220dfabfb, 0x482996308d10002b00580801cd700500ccc5991ab67cd42509ab83cd1f945a132acee63da3371cfc20c00008cc4039ae00a6ada85ab80ccf9eb0a1664cb99bf4d3326e9964cb83cef1db70c9990b86a44020710fcf7a474b, 0x3d8164c3c7cabaf11121b741c8b6a910b000c9cc7b77011de3b69990b83bc3f8d1730f039ef6032817757397e41e17cf804775d0f85baf3c0e13669bf4c5e58c38e10947a21adaadc2428007652f6384007783321fc2e273, 0x55a42b83707ea86a94d2d1216773a9f9cea204757397eb1e57920d2e4dc53ca757417d488012a12f609c9ba02e287212c4f268428001aaea9c1f83031011a61c4f20539d5b9ef4be9bd33a7f51463d29c2ec7785df3a9897, 0x4829d78e79277c627d10dcd9e428003b464e63c04706e0fd50d529a5a2588ee389e40a73ab73de91d37a674fe94e15e177c0f87b0c3abcaba73f70939f6d64274970280001938ba31edc73f377d31a3d8fb46cee0c4cb15c, 0xc33db7bc698e1ee11c079ff09d23a5f89f15e2fc638b793e3766f1c77de3fcd55a54e5ec0000e6b82b041b2717463db8e8a97e0340580a018c6b416eede2429da140edb8642e1a9250b3b9ef48e97e2fc6398ed4f2761ecd, 0xf07a60c391be61179f50be13e001c669613e27c0031f12f9df3a346ddc7840000864f9c74c778edb864cc85c3523bcdb2ce2f6e61e073dec06502eeae72fc83c2f9f009d0f85baf7086ffcb1871c36c413b99c1e384001a9, 0xd5ce5fac7951a5c9b8a794eae82c8007c3c3609c997181d094c58e10006abaa707010c9f3880ad30e279029ceadcf7a474de99d3fa8f4a0e1b1fbe75306a1f0c3c5e3668ba3e1e1d1eed15e1a173827c63ba6236001da09f, 0xea9c9b8a100254e810e706eae16de13a2eb6348d5707011a6328b7415698f2cf133cf0caae0190db4dd382262140004180d15802f4d008015a6193e7131e2e9bbb71cfc42870f06e0fd50d529a236773a9f9c2c5d4408e8f, 0xf2fc53ca757ea5d6dde3b52004ab5785b744e835a3c24386f8853b41b87c4d99e753b964b2a9a0c0064b490a0006ab8380cd310c81d019a6ea2a9f5f10827c400753d97d47ac798f2ae5f5779c023e5357eb437cf1b92752, 0xe41d2faa756e95c1ba7bc20b2f101af3d70bd3ba8ec9463d33a6f30e268fa2f01721cbfcbfa01aba710962a59f4aed5b22cbdea2108000f6c83edba010006abaa706d31cc005661011d4fce751023ab9cbf58f2bc9069726, 0xef861d0865913eddf2890a000ed3aa7073b8e27ab231e41d2fa5706e9ef082cbc445a0d7be74dd8fd203874ce7aa73986596eedc54d2188bc6cd5e1a173831c4fba613e003a6f060c005f0a84253b50aaea0a43000383b89, 0x2586cecb51856c9c0006517683bcd4e19edbde34c730e7bd23a5f69f15e2fc6398ed5b11e4b84d87b34a6275e39e49df0600bfe8bcd41327fb3d059725363721c14e3673b91d00001997c0400ad31c1cd510a3b8e279074f, 0xee38b9450000d65ca09a7c000428d4f78333867b6e98e6002b30808cb2ddc77e51768d5d1d6ae72fc83c2f9ff0c010d0a1b709d0f66f62071df7879831ffdeccf1da792e4dd78dfefc989382820c0586084352728e8001c4, 0x40e0982a28a5374e0144027324280078bd87e4b9ef8cd9aefbd16cfef0e2cd4bb41b89f1ba2075429f000778717e2f61f92e7be3366bbef45b3c6e3b4f15d213e2a11de82e1c27c001e27a42c0f5c6e94514e04d00550800, 0xf1be31cc767f1ee7b67e190119479c3744c681c130548c2a281423a001a639810aef1db70c9a9475cb49370f708e03cff84e7bd23a5f89f15e2fc638b793e3761ecd4ebc73c93bef1fe8bcd1e7d9f5682fa7cca3ce1ba263, 0xef0e23c23831fbd9e1c461f6ca840012df2ce13cf9a9ef0e23c23831fbe4b9ef48f15e27c6f8c731d9fc7b9ed9e9d5ba26340e9f13e000ee29f13e000768372eba7c0004b7cb384f3e6a7bc388f08e0c7ef92e7bd23c5789, 0x1de0cc87f3521730c80825ae23cb784708e0fcf8fde7bd23c4f8af17e33c9767731e3766f8f4829d5df39ef3479f67a3a7683713e2a115e1ad4523a001e27a42c0f5ded94555829c0982fc01514003cb384f3fe2b9e9a9, 0x10d5f418a93884b0f551882ae7ce88d737a41c3b48d152003b282f37a001259a9ef0e2f62748f0ae5cd0f6d333aa402038775b341500ef08e4bc01240b8e20c38fff3e020051bd4f82a61afb641f190548007eafec8127c, 0x4c42a40010aef06643f9a90185091d38bd89aa7a46af72fc83c3004d69d0f66a3e0542a72888710e000d4f78717b1354f84725e03b6f0f78037cccf480080e1dd6cd0546780700c28449390786f1ae5fc2a1befa1fc05661, 0x41758054800214023bc1990b81fc43e71cb2ddc778a93662f920b98e7a653cfbef86a4788ea0a0252c0438001de6a7bc0a925ae2150c61f084b130a5c8266a0d24f3152000779a9ef0e2e326c4d53d2357b97e41e1b5a743, 0x5fe1ad6c43041441c007545a3c1c548efe41d639279871327920a42d96f1854800eb3c1ba474be9fd47aabc2ea68c42c9dc47cf1077800ea99c72ca363668b9bba9a153d2fa89d6ea6a78271dcb382a40070672fc83caf26, 0x37a003ac9aae0c02357397e41e579279493dabc2deb47846f883e596ef945da0dc2ca41c00706eb3c924f05b785c1f903893b9c986979572e6a80400a3ce41d619bd4cc41c00707e40e24ee726e0cb0eb07b637a000f3f54, 0xeabb1fb3bc2ea6439188593b8bfde21bd45a7a9dea01001d67aa2d1355c1f8300801441f9ef48e97d37a774ce9fd45c2b810e1d5763f67785d4f64ec0462164ee3b278861d16bbd3d46f57f86bb8117130907001c1aaea01, 0x28428a131ad0421f83707ea8b47ac8a920e80757397e41e5792726f2fc53ca38993ced4801dc0b60e9d1019474bfd4d63dcb3dd56c00d000b0cb4fae474003acf545a3c1f83008015cf7a474be9bd33a7f5106a05dc2870, 0xf3eeea1aa0f152000aa808e0dd538986d17aba1cbf20f2a34b931e7ab821c00693d2014c4180001cd7005356d42d5c0465664e63dbbe8f63ed0b480140002b02b00e018034a136e01a0005600bd340200500c01a20e5f8e1, 0xe27d6783f062aa02b57397e41d63caf241a5e639379471327b579dc0b7ad1e11be4cc79eae2f35b1dd3baa15c7ab0d4f237b4638400155010dd9bbe59d1da5043f78eda6642e72d0a82b97612d4e661dcc460e7bd80d9f85, 0xca2ddf2cf2d2abcf7a5f69f17e31cc3c9709b3539a65e38ef976461f34098dab99a7080400008ca2ddf2c955015c1b83f54eb3c4c5e8e15d0ab39ef4de99d3c1a8ef5e6e16e010e37bdd11627616d4c483800011945bbe59, 0x77461d0787586a8040000801cdbb2b35c014d58376a16ae053289556ef964418316942a58f2d945041f96f78eda6642e1a915c80757397f0be7c02384d9a0e3cb70f1ffdeced3ba30e83c3ac3546e003bc19915c173b6808, 0x18509b7008d5ce5f90758f2bc9069798e4dc53ca3893cf27aae100d5e7736585b2aea1dd16b47846f9333c65868851c0be55267d1d0002ab94404778eda6642e1a9403cb4576ae72fe17cf804709b341c796e1e3ffbd9da, 0x4740000405e01a2b00700c0ac509b765697e02d1be80de3a69ae6512aaddc41831de6b6500f07ea841f898bdd3a8eb9ef48e9bd3ba674fea23bd74385703d4f6497037bb01d912c30f3bc83800e27d67aa707e0c5572880e, 0xe7bd23a5f4de9dd3fa8b85703d5763ec9784a2ba9a1ed808c5d90593b861de221045a7a9dea10001c4f83f06785e079273de9a3bdc29bd514003907264f8003aa008cac2f54d2d9d1cc7921000de68e818a3a000c558f677, 0x921234d7115000ed00400e6dd95b83707ea9d6789a42421d31cef5b779ab9cbf20eb1e57920d2f31e5c803ce71279e4f752742e882c9dcd964a9e13a04ea871e31f14ca90561a8a001d64d5754e0fc180736e01002b4c27c, 0x1ed907c6454a000d4f78711e5bc2384707e7c7ef3df15d9d50800ef06645705cc33db40736e0100334c785edee1f9ef48f13e2bc5f8c708e01cc76af1bb3539a651a3e3ddf461e61e68dab9917d56a55bec0be4548f0eb, 0xac509b765697e02d1be80de202b7769a20e8e96ca8aef1db70c9990b86a7968ae22aa8496a7330ee2dcc3c024db13c273dec017754eaf724e5fcf804775d0f5a77d343b351f393054a961a9c7258a74c941029e5d299907, 0x12893a4047002c230001a9ef0e2f626a9f08e4bbeb93731cf4026cdedaf006ff9fe40e5f28bb4ce2649414352c24e6081920006cf3712c4e06480b25c323400c9000ef0667b68600fea0ad89b324c0000405e01a2b00700c, 0x1287e488c542984e42fc1338e0000400e018509b7659ef0664579a90b9867b6b77ca2ed338a37d0795b4c2a125a9ccc3b8b730f0362784e7bd802eea9d5ee49cbbbae87ad0c51a1436780d6126324cd8462d9de60c73bb50, 0x740671c16954caed5b27d3965a40000801c030a136ecb2ddf28e56ef066446785e7ae60e38600fe53046000f0bcf4d4f7870e3f7a478af13e37b5398f19e3dcf6c4010039b76593322bdbbe51ce39588aad9de60c73bb50, 0x39f69446000eb26abaa707e0d945da008e98e77adbbcd5ce5f90758e4834bcc797200f3bca38993dd49d0ba20b3abf6592a785ad1d02751b8871e31692ca904da9f12d2003acf4cf2fd6de7059d5dd51ce900745c9383060, 0xcad2fc05a37d01bc4056eed35a6083e71cb2dddb8e5176892c46706e0fd50d57595345a53e73de91d2fa6f4ee9fd441ab85703d5763ec9785d4d0f6c0462ec82c9dc30ef104fa2d5a2861de9eaaba6f4eb2bcdc3ed91704e, 0xea6879188593b8f1116bbd20eb44a01ecabba3d0731f5b241c00754e0fcf5c0ec0e9ee17a8f4ed92ecba99873b80232b7590f86ab83327ce203b4c45e2368b8dd34acefa41a82a8ba841c000080bc0345600e018158a136e, 0xeb1c9069798f2e401e779471327ba93a10b3abcee6cb254f0b5a1627409d51fe8f438f198f9e1d20b65a526589eb0c652d186441c0000801cdbb2b32731fd514d759e0fc19bba37d069f39ef48e97d37a7f5170bd5763bc2, 0xe91e27c578c1fae63b578df1fe493ab9ed9e8fc8dbb41b86248d800011958d4ace64e63fbc19915eddf38e8f2f6c7c68ad92360000400e6dd9599398f6ef9c51be83015a6383707ea86abaca9a0f841fa639deb7ab9cbf20, 0x46fa0f406ee118c9f3898f6ee41fbc76dc326642e1a9236a8496a7330ee2dcc3c0d89e139e85dd52e4b90128efa62b47b93358c7f481a76948aae722436e307dba2e4985206dd0001a00004656352b3b0cf7864fe15c3f3d, 0x28402f4d00e014db8c7814236ddf4002d5423ab7712d4e6e2dcc3c0d89cf42eea972e0109421b3d1b3747a8263ed18e66901188a8270ac118003b8e46158003b8e34118000060560bc50805e9a01003805698158035b7656, 0x31ecdc460006623ab280ac0000302b05e2840200735c015a6046662cacd59b7065d428f4f6e956cc2300000c0ac178a100ed312fc4664fd1a8f58d34a141a0b79ef1118000d4ace010030cbe710b9de0cce19eda0342b05e, 0x5468f748e80de7bc4850000780233165654641c0000acc20342f008019a6083b311d42b347315cc599151b576499474683c0780002f056017a6806698d01a0bd62a363593c851070000342f056019a60cb88c159a098d64f, 0xd9a780df98733c6488d8000ddbeb7d915001de0cc87f0159840400c284039b76596ef945ab8af0b9867b69151a2a85cc3c025a61f9ef60d5ce5c023ba34286f669e033c6486880020f2fc1e00c0ac178a100b01da61b7065, 0x6dd965bbe516afde0cc8af01acdf3883ccac17005e9a6b81fc68ad9de7bd01895cdf04548da734824463088e02c9723908e00002b30e516ae173bc199c33db40400c730f039ef60329ab9cbf20f0a011dd70b34286dd7aa1, 0x15f944470d173046f9eb97f0a6850daa124c61c33800ca2023389a90b9de387a73298e11c02a10c1e7fc2387e7bd23c4f8af18e2c7e85ff1be3d3ac1373c6a09c93f8706ce30cf94c23440000a1199840400c0ac178a100e, 0xcfa034135767ac6b28e4f6eecdb2c8835b2c79a10330ce0004610797e0f0060560bc508076980cfbc746a3dde6d2850067000034338ea1180f02e778333864060560bc50b4d00801da61b765697ec5778e71cb2dddb8b37, 0x6cdbcf2b6f197e0500000e6b8029ab6a16ae021b7656028c5728e596ee0500000e6b8029ab6a101a0302b05e2840234c682f58cf58d64f6dccdd9b659106b658f3420660cc0000d0bc158058080140334c08ccc20f08390a, 0x7846f86e23f2ca238001aaea9c1f83698713c83ab74fea3d2bbe7530f861e2f22e3751f2ea06611c00328e8f63e2300000ed31a351eb4a141bcc1980001a0302b05e2840200735c015a61ab6a16ae0cc0a68d47a1e5a50a0, 0xe41d5ba5f4f462f0bbe05930ef122f24745d7086880001cdb8d5754e0e0234c1694f9cf7a774fea2e15c0ec9ea7b01d918713e27c00008ce3a3dda1b6e0dd50d529a11c773a9f9cea204757397eb1e57ca757d5e16c3e6b4, 0xe9dd3fa8b85703d5763ec9785d4d0f6c0462ec82c9dc30ef1116bbd3d46f4ec22e0cd1f047000118039b70ea62b943aa31f280238688d911c00075315ca1d514d008ce2a30056ee675d64d5707e0da604f87c63e588ee389, 0x39b7759ea9c1f830082d227d3e2d1e7bd23a5f4de9fd45c2f55d8ef0ba9a1e462164ee3c445aef4f520eaba27c000ea62b943aa29a01cdb804671015bbbac9aae0fc1b4c6f30622304716913e9f168b23e7bd23a5f4d, 0x1b80000734a1d4c5728754534dc5b7008ce2a30056ee675d64d5707e0da604f87c280588ee389e40a73ab73de91d2fa6f4f462e1763bc2ef8164c3bc48bc8b5239b345cb8ddec7cb968384897faba3442f89f001c960d0d1, 0x1b8b44859dcea7b2fa885beb1e61e1275486f1961a65016003ac9aaea9c1f836981b9d4fce6cbea216c08f581a5e61e13817129d46610078c41e1944f194370001c1386e8083800355c1f4c1dc713c83a7f7c30f17a3e22e, 0x6aca4345e762a6d28200670000334c0560bc034058ea079a08cbb1ac9ecdcc781400019facf54e0c034060560bc50805e9a01003805014cc5a0016cbf62a3ab776f1ce3941b50336dca68476905b2d284fe51d1e1f1a3097, 0xcada4cd0031695a8b4a6d348b9f96306267e8a03100001003805067174db9b888ecc0d29bc362cadbb98fe7634e19c0000801cdb9b8e606c595b4831f11c0000400e6b80280632a64f97db7371cacd8b3f6a058ccc58eb37, 0x77a238006973fc19c0000801cd700500cd30189da1d43af9873f9edf5acb9b706713f95993b1f11cb6418b4a450188003b46c47504309f001a60f698fd1cc98338000100380500cd301e72886731eca993a29cbfa39b76c8, 0xef1864cc85c3522c167128e7bd21cc76a4e66c120a754a862447000768028ea67f65c039ae00ccc3eb4436a16ac02383707ea86a8642d12c4771c4f20539d5b9ef4be9bd33a7a31e94e1763bc20f87b02cabc12cf1033a2d, 0x2fe2586885f17400327ebd7a8e4782f07d90de063783ca0820d535630ed89b465f381975ae37e6dd9873fe560f8c5a2f6872a66ce198b00cf5beb12c51740034b9ee160001da00a3a99fd9700e6b803330fad10da85ab08e, 0x11c0037688e11c00004671018028ea661cffeb40735c65c27dda086d42d5b4c36e6e395b3608e36dc1b83f54354320b11dc713c814e756e91d2fa6f4f463d2b63bc2ef81f02c98778917916a67366b8ddeabcbb82e833847, 0x3a875f30e7ff5acb84308ed1d9419f32ace993c18b4ad2a8a0310000c5a3c051d4cfecb806661f5a0200735cd3027c4732a64f93f2b36e11c0000600a0c5a3cea661cffeb40735c65c27c0469817593c476560ca76f4aa3d, 0xd15a1d22e8e68ed373b09f000039ae00a0c40234c3766ef9659532743fa85ab67f671959991e301997f41840d90d2b4767667c27c0000ad3018b641a0d45b4d22ac66c6b64ede916ec8f44700001cd700500cd3018b47bb4, 0x70ee2f9ef48f13e2bc60fd731e37c7b9e40679e1a0c60006a42e778333db496a73716e61e06c4e7a17754eaf72fd0f5a258174318007650482e8000080c4dd9bbe5901cd700500cd30ca993e5f43f95b3f9e3664ce04f953, 0xea7b24569875a52084700002818b6400a341a8b69a4558cd8f3f66001c0334c08e10fa4832e4fd20c6da567d10e0000a062d90028d06a2da691563363cc0ed00409f6ed9586308710e001da778352153968c6710a87c2785, 0xc9e18804706e0fd50d52d111c773a9f9cd97d4408eae72fd63caf241a5e6393794703d5fa96af2004a85685bd68e81e11be4d0871e3456482a5c8d55c5e2238001aaea9c1f4c68dc9ee2790756e7bd23a774fea3d29c2f7c, 0x72fc83c2f9f009c2dd7b8437fe58c3dd6f5c6eb168dc04e3700076526a370001a9c33db7bc155015a6387b84701e7fc2748e97e27c578bf18e2de4f8dd9bc71df78ff35601052978830d04e0c8000750aa80e6b802b36e98, 0x1593d9566d47a189b19d4d1ac9032e9411dde3b6e19332170d498c100321cc3c01b9cf7b01940bbab9cbf20f0be7c02743e16ebdc21bf47de58c3dd68c1eb813e2d11c0002e778333867b6e98c9eca8aab98e7bd80ca6ae, 0x4e6905c23805d9e7fc209af13e29c5c664d0e3c6e0c8001d979a0dc001cb42e778333db4ea155010e61e073dec06502eeae72fc83c2f9f008eeba1a11e16ebcf0384d9a6fd1f79630f1804d04a875650e20c8001a600735c, 0x713c83a7f511dfdf3a9acd30e428000c8e27c18ea00e6b80299566d010773a9f9cd97d4408eae72fd63ca8d2f31c9bca1e7eafabeae05bd68bc5e11be4d0f188d2411b8000ea00e6b80299566d011de3b685c353cb46470f, 0xf2a9f1019e7ab842c007130dbd67aa707e0ced39ef48e97d3ba7f511dee15c0f55d92f0ad9ec0462ec82ca5821ef108580010e0536400a341a8b69a4558ccfc3136301cd7350356cc0ed00469811d93f2b0dc191c1fac86d, 0x3afa3b30e7fd42c9fd6b2e670d5b2b086080cf9a56760800000400a768050316c8341a8b69a4558cd8c4390a13edd9bbe560a644454814001bb5da6c848a2333031e18c42d1eb766ef93b49831222001da7060dbc4c85b97, 0xcffa87d6b566959dc1cb4dce99b19923d1400e400062028039ae0080140304f8406ecddf30e6dca1a39bc3630a66832b0835b3a8a5fa01da60dd2114266c841a574ccec3858a837000020313766ef9640735c014031da1d4, 0xea9c1f8300ad5ce5f90758f2bc90697984f9e51c0a1593dca357900ad3b2ddaeb4744e4cd99c42581e0df29f78c1e00032469b98043000d300df76a3d97e0b0a98620159873fb276720e429800d31a343100e6b802806661, 0x16cb149d570152003b8dbb140003b28bb10e001bc660011994d06a2da7a601be4fdda8f65f82c63402806706e0fd53ac95a5a22c43c73de9dd3fa8b85703b27a9ec07647716edc04706cdcc8beb9667c324730f0000ad1aa, 0xec44b5399831fe491d7bf54d82fa368780006a4af6edd300df27f783321fc0623d97e0b0a1378cc021c2e76d341a8b69b1a015cf7a474bf13e2bc5f8c731da9e4f8dd87b3520a75e39e49df78ff45b3c9fa154d110450147, 0x500e5fcaa7c42ab6037800ef1db4ccf2d0de21f9ef4bf15e2fc6398793b378e3bef4479d0ac410de001bc1a0d45b4c066edd300dd1ecbf05850b2780e0159803c778332170d48870fe2a757397e41e17cff86008a85c2743, 0x46c566dc087001c9eb5087001c961e078000de0d06a2da603376e9806e8f65f82c28593c0735c0145543c06fd40d586e0c8e0dc1facf13713c839ef48e9dd3fa88351dee1764f7cea661d66af32e043a779490de0003795a, 0xea9d656887c16221f57397e41e579279493dabc2deb47846f91fa6815221c007258d02a400660341a8b6995ae0fc18046710c4ce74c037c9e02b9ef4de99d3fa8b85ea6878f61dc0f0b74dd8133a20489d6dfabab2ee5887, 0x6721bd93887eda170d495e59c3239ef48e97e2fc6398ed4f2761ecd4829d78e79277c283d1268d9e1bc001a92bcde1cbf853d08450d8bb190003b897e1760019380ed300df4680cdda8f65f82c284d28a9e4f6f021b3bf06, 0x6cccfcd066511da8b69833001a601be4f0c405005661cfeca99ae50072ce41c800d300df4680801c0332b6ed97e8f4161532840cda56f1ce820c299d40de0cc0000ed300df4680cdda8f65f82c284d28a9e4f0c4de043677, 0xe489f1d53a1edc4a9d0033000031da0140000303680d00002fc180c001a60060140661582f00d0160f0cbe50159a098d337c9e02c00014015a6031037c9e0cdb1b74cc3941950330000dc31008d300cc329db47ba441cb78, 0x792e1366f1c3d2ef829800ed8c381e000e0fd505c037e7bd3ba7f5170ae0764f53d80ec8ee26e0720dc007076501f52046b0720005c07dea9c1f57720e489f1c0f527424001992a7407a50bc3f06e003aa73d54840357720, 0x764164ee240072f13dc9377e6aac2f06f000f5c7385e0000dfb685ce6a0f02b7855429cd2026eb7c0dc00037079cd7b6f3de91d2fb4f89f15e2fc6053731da9e4b84f1bb378e3bef1e85eb3856001db79ef4bed3e2fc6398, 0x4591830d8191580000601465198783707ea9d64368b90fa1bf57397e41e579227c702b2901f527424001992a7407a6ae43f10fd860c88e000f5cb18870000303e86deb3d5383f06651cf7a5f4ee9fd45c2b81d92f0ba9ec0, 0x191e3c1f567c79dd447000011e0c2a1a9ef0ed3c2f6f70fcf7a4789f15e2fc63841fae63b578dd9be3ddf39e3d280e1a0c80000300a7350a86a42e778333db5946aee41e17cf804f0ca85c2038e864b539a40306ebedf258, 0x1c200392c371b80000601448aca0aaf6d353cd5868ace7bd23a5f89f15e2fc6053731da9e4f8dd9a9d78e3bef1fe8ab3a03ee96fdccd38564a2c690006519844776d353cd5868ace7bd23a5f89f15e3029b98ed4f27c6f1c, 0xe99d3fa88e770ae07aaec9785d4c28a1ed80ec8ee039ee89862012cf70344d410a0001f7acf54e0fc1922f3de91d2fa774ce9fd45c2b81eabb25e175343c83f60231764164ee0dc7884b12c0e13806a04e0d11ce00392c12]
private def sub_c_1_7 : List Nat := [0xc9eddc69706e0fd53ac8b90faae0856ae72fc83caf244f880fca38193dd49d0f28eb7abc8003325416ddaeb4744e81e13a337c9b4f48278d94ddcc88e0000500607deb3d5383f06ca2ca32fa45cc0d6727b772abcf7a474e, 0xca2df9b7e5f06e4cc4766a97e0b0876a2da79eb4eef14e845727b6711c0037999655a5708a800019a6d04b7921c0000a00c650df81be5fca2914473696f793f5027411c0000601448aca1bf65fca2dbcaa88ecc1b21ace9a, 0x2500000664fcb0d648de6024c001938ef2360000a00c18dc1836f131dee5fcaa7c3ce80eae0ef0000300a0c6e261b7acf54e0fc1b9ef48e97d3ba7f511dee15c0f55d92f0ad9f53d808c5d9059f46771e20ef00005005b28, 0x5501b7833b472fe553e2033f35e8a0000018053bc05c3521504a128e1e9cdc2380543e7fc2387e7bd23c4f8af18e2c7ef8df1ee78fca038a24d400778333db5cc3c0e7a6502eb97e41e17a1f0b75e6fd2c128250003b2a04, 0x26bc1b83f54eb25039ef48e97d3ba7f5170ae07aaec9785d4f6000f462ec82c9dcf46f109a8007ae03c078005eaed38f80fe74c4b9cbc20b2775e9bd4e0fcf5c29e00b6e47583bfe80f1387747d74e29a827f49d74007800, 0xe6ac345673de91d2fc4f8af1814dcc76a793e378e0c8f1e0fab3e3ceea1bc0000c028ca383707ea9d643687d16e1bf57397e41e579227c406e05657527424001992a7407a6ae43f10fd860c86f001a474a34826a51c0000c, 0xe49e63ca38993dabcee6cb0b7ad1e11be4ccf18ad10f2c400393dd52b4003c186deb3c1f8373de91d2fa6f4ce9fd45c2f55d8ef0ba9a0f462164ee14c78878916953001c9ebf94c0007a5942bd04f4dc560006501bfb69a9, 0x21da8b4e08848b944aab696eedd8999470de34b83707ea9d643e8b7215ab9cbf20f2bc913e203f28e064f752743d6f579000664a82deb4744e81e11be4db1b1cc8ac2c41bc00783e0dc1faa7590da2f4a9eae72fc83ac795, 0xac6378001470b89cc7da692c6003b60fb1f6003b62bf28e0000a00c65194437e5f6e593cd937f11c2232c4bf23634b30682d904280000cde01a18b8d20000500608e651944876a2d38914441266e41bc378000280300588e, 0x2d20003ef54e0fd31ceeaee41d639210019bd49d092a740870f4c3b2ca001eb8cd19a001c80b2164003bc1a928e58dc4796543e11c2785717cf7a4789f15e2fc6398f1bb37c7bbe1bc848b1800ed83786f0001bc7a567b28, 0x4f880d05d8211c0000632811c1bf2fb7f21434f4e06ed91a8b4f97b0de001941652f6000b1f591645953e7512d3d4cee165001af5ea0b26f3c1dc4b91e0a1f438b28e7a7779c83570af0b8a9460b6f01dfec076490134c67, 0x11c003b28290520000a00c11ddb7bc73de97e2bc5f8c730f2766f1c77c2abd10aa001d94550aa00080c4f0aa41715c55000019c1bac86d18023ba474be9fd47aabc2ea68c42c9dc7889894b08e0000300a0c00dbc19cbf95, 0x353e7dc21830b9e1550a7375e963b6999d5c0101c3ba0a8ca4f64310ffbb731e5a0f6d903d800ddb98f2d0aa6c8ca7310c00000332e66448ad67300aa000030477780b86a455720f0be7fc32a1709d0c96a73306ebd2c029, 0x70860c2e7855429cdd7a5825bab8026cd0a81e64217e0981300000c2fd973322456b3980bf00001802c2e7855429cf57004d9bc83c379f72e150d4f6dddab38f45b52149001d4312fc003b8e372140000600be41e1ba1f78, 0x2994747a5611c1ef90786e87de0d4f9f70860c2e7855429cdd7a58d5ddf5c9804d9a0a8cc8380a9db4267aef6c990dd533cb453f6a613e6ab38bf17f00198b3237a2fc0000600b02994747a5611c1ef90786e87de0d4f9f, 0x9f8120240000160500665172fe143ce8f4ac2383d8aa3d06a567720f0dd0fbc79f70860c2e2a14e6ebd2c76d333ab802038793b34150ff25bd890d8542fe1ac78c847ffed8dd11c1a961e578ce2fe003b60f11e20000600b, 0x59c7a0bf9710901306a7b6090003b8d5f1a800005814019c83c3743ef06a7cfb84306173c2aa14e6ebd2c76d333ab802038793b34150ff25ae5fb121b0a823b28e8f4ac1ac78c847fe05bdb7b72383525796f316622044e7, 0xd63c5ff848000030d48d459cb332e245cc0d18c39b71e84d2c74e72e262400771afa61c00014dc3edad517f0007a0f60aa2de0034ba0609800005814019de0d4f9f70860f5777d726e5fc2a1b11d94747a560f21ecd90aa, 0xa889db37a3f02f170d000031e6034e192001db17e98f00002c060140a86a42e778333db447651d1e9583ceae72fc83c2f9ff0c01150a1b709d0f66f620704b539f7d3063fced3ba792ebdc9a580907382639f2385bcbf989, 0xf25cf5cc76de96f278e78cd9aefbd16cff1480fb4b84353d236276a0a9de047651d1e95b5108f0d65cb2d457859b84b320af6c048b814e370648d02973d39c4d0000029a3f289a0a64b3172d61340001422193406800053c, 0x792e13c6ec3d9a9cc87a75e39e49df78ff45b3cd01a7154b391fab7f6d57bd71e936d17424000f13de0cc87f0c22a8d501736c003b8e1435400005b2934269c007783321ffc18540b89cd2090f8ba6840000b018053c5ec3, 0xe4f6c0e08000160319486deb3d538383373ae053e21d3d9b03ab146e97d3fa8ec73408c5d67533c5cfc2ca2d7886f400727ab26800001401802f28879d1e958470c0d35db42e1a90a81239ef48e97da7c4f8af17e31cc76a, 0xf28ed783b810dbc1b28e8f4ac1e6c129bdc28294bc11c99458250ce7be70c540a7d3871c0043f7c4464e180001802c36f59ea9c1f833295a26f5c2f3dec0a9080f20e49e61e73aa93c164ee6cb7849d521bc638243cde800, 0x1802c9f651eb21f036f54e0fc1847079d44773a9f9cd97d442d811d5ce5fac795e49e613e3c2f28e0501f52e503313aeaf200e81e36b4744e4c8394121e8fce09619d853ce386b5a104530a5c3506927990700002c06014, 0x20ee279029ceadcf7a474be9bd3c1aa3170bb1de177c0b2f1116a583c4ef4e39b50501af17a9629c098dd40120e00006014eb20d7a406de0c238709502725cb178dc29c098dac0136a0000600b27c1b49605f34071c00014, 0xe0fc184773de91d2fa774ce9fd441a82870ae07aaec9785d4f17a1ed808c5d90593b8900a702636af112c29680205930fb64b85242fd3b393779532bb56d67c0b000d2ca38da80001605006651eb21f036f54e0fc183c93e, 0xf81b7aa707e0c23b47a56d441ac0b6ae72fc83ac795e49e613e79470327ba93a1e51abc8012a0b6135daeb4740f0b261be47e870f484a36a80ec120af6d65467bdf386058000a814fa70da80002803035e51eb21f036f54, 0x28dd27a7f5106bb1d18bb2eedd4f9fa408c5ec7db3ed1b87a1ce0c720ce980b000eb21f3aa707e0ce179ef60548404806ae72fc839227c79cea95d7527421675792a785ad1d027547e7a568436f6c6d40000b01805328f59, 0x1c24e439000eb21f055f54e0cdd39ef6054840757397e40f39d52ba0b3abde16b44ea98d1fad01800000a00bd359443ce8f4ac2386004837a2a80b04800005328f590f9d538388e0f241c0b1b5066e75c0a7c43a87b60756, 0x19d6455f54e0edd34d64f1541f06039d70ae053e21d43db03ab146e93d23a5f4fea20d763a31764eb3bb753e7e165e222d3c41ca31261f63ed92e3ed1b87a1ce0c774c418e38e1350692799070008c776a400e46cce38dc, 0x382f188790700002c06048eb22ac36f54e0edd083b29c9cd9b316ed0f8300dead173ae15c0a7c43a878f66c0eac51ba4f4be9fd441aec734037118bb2759ddba9ee1f6c8339f859738f1063a581f8e9ad48e439aedc7e000, 0xe9fd441ab85eabb1de175343c8c42c9dc7888b52c3bd3487a8da800e4e690d2000769cf5c2db37322f913e1104d20b4c1e2ab2690007830dbd67833b4e99d6fcbb97e41d63caf24f30f39d520393c164ee55cd96f08d9a75, 0x3d473c0064e6ede0dda23d36bde3b69990a81fcd0b98781cf7b01940bbab9cbf20f0be7c023bae8686f85baf709b34f01bf4b1df43ac608622f8263eb73e470e7000c9cddbc1f06e0fd53ac86d15ab4483a7ce7bd23a5f4d, 0x36a739b368d05997732b1a6f79f74134a1d5bc7799962b8ab599e7768ca60e79dcea7d45cbf954f880ebd55c19465800014018ca3aa2d12aa1b7acf07e0ce279029ceadcf7a5f4de9e0d518b85d8ef082cbc445a961de9a4, 0x3dc003cdf7597079c00751eb1e61532bb1acad8f083bb348d9ccd9f33e358007257dc784007b9ee92e0ec0003b7969ba1d70019b8d992cb2aa995dab6b34a21165fa34a9d8eb0000160300a1550dbd53836ed97eb459464e, 0x3a3339f082e3dc00006758f31c935765c48b981ba69a3dc7c6670d73dc0000619f48a7c42114551b3a8bc8eb402474f880001802fa9245cc01b6504cc41aa64ff29330080400727c587f800660bdf7d54c9f1000a554cded, 0x3b9d4fce7510b604757397eb1e57927984f8f0bca381407ca066275d5e401daba0d68e89c9a633ad571688e6cc600f369d73b0358f39ee5a16681d83b001c1bac85b797d47ac6ae156dd34d23673267cf703b53c786cf91d, 0x84376fa9cb53c48c000dc0314ed3e9c53967446bca13960034d012418e72588c7246e98918000180512295517c33a779869f547126a61576ab86b5a51cc0034bab51ac00006014cb8db122955eb22ac36f54e0fc19ba69a, 0x713d5918f20e97d678374f784165e225845bd47a9f7ce7ae17a76c9e901c01af4ce9bb014e65c6d8914aabb776c63473123366712779869f547126a61576ab86b5a51ac00006752d8f97122e60eb22adba69a2463700c53b, 0x462e1438752d92f0bbe7530b2f1116a581ac3915f39618ee71060e61b80629da7d084716a1775bf57bd4f003000053907482aa6cd4e93038832a77a8829c6189b4faa954cd1624d4c25353c97234c3980000c029d538383b, 0x28033a4755463d2fa8f533b9d678374f784165e225845bd3763835dda55436f070c01f4d2018000050060fc2aa123ac8ab0dbd5383f066e9a68cb65c48adb33003b71273f9029cd81d5801e6de7bd23a5f4de9dd33a7f51, 0x180537686dea9c1f83018e98e7757397e41e5480033407e51c9d5c0c25861b4112720600000cc9fd67aa707e0c9f39ef48e97d37a774fea2e15c0f55d8fb25e175343db0118bb20b2771e222d3c4060390dc8c5ed80c000, 0xe9dd3fa8b85703d5763ec9785d4d188593b8f1116a583c56ce7786129c386999720060000a00b2aa6cf76f59157d5383374e98e77adf97d5ce5f90724200f39d5794ea4e842ceaf254f0b5a3a04ea98cf4ad020e1801d800, 0xeb6501d8d6cb8915b62b4cc166c4dfb9ee88b13ca76523296a548ef52a246bdfa1cc003768600fe067098d6001dc4ca83b0000300a0486e9a6b83707eb21b4558fc2aa00f278aadda0614b9b353a4b01da7ce7bd23a5f4d, 0x6cc48c00672ce27a47e0000b9db550a73731cf7b0397774398f616fc9e398000140186a7bc2a125ae2f626a90b89cdcc73d009b34150ca16c4b34d29d366e5f3719e333db5e005de87abf5a258ec0ee8f020cf1a650bc207, 0xf13e37c7b9ed9e98d5b92327e4b2791a8194a5c2e76dcb8915b66609f2def3213065061b36a6fcfac60c6e8c642656be195001db164995000d99b6e7b31a001943293af96cc300001793b31366260000059a9302b3b27662, 0x70fcf7a4789f15e2fc63841fae63b56c4f1bb37c7f9273c9d5df203d9e3f131a97366a74962b72466543040f2e053a998e600003005848006dd07376f709e17c678bd9aef87e1b3e7ae63a476a4ea6a503f7870e3f7c978a, 0xef0667b6860e6a657c6f43f128cdcbf20f0a65150f0b25a9ce303af4b06540000c0160502a05cef0667b6f170bbb0f66bc079201139f1cf191761a3be1f8654006973723f00000c028120019a940e153bc374d3439bc2f6f, 0xf13e2bc6398ed4f27c69aa483c70d378fabc6e4000124145993e84238b510d300035281dba195349cf7a4789f15e2fc6398ed5e3761a75ecfe3fc92b773db3d319950006a503b7472fe150621b1a869000014019bb42a05c, 0x5424b539b8b730f0362784e7a6502eea9d5ee49cbf9f7d7d0f5a77d4370c52c3932c3034b890dbace7c8e10d00005006054353de3c2b87869cf7a4789f15e307ea03731dabc6f8f73c72c001a940e173b6b74349cf7a474b, 0x37467c17caf23cfd66903205e0000614bef0667b6bc00bbe35cc73d72e4708a5d605ebcd43841b220bc0076505e0bc004a17c20bc17800ed83947280002802c0615535281c2a05cef0667b6eed32ae645f1ba3721839a9cb, 0x836515a09b1452386b8c49c40bc000142aae65718321bb7d82080033fb342114551a5a076ca05284788ecb006400006014ef0667b6bc00bbd0dcc73d72e6a5c5ec4d53abf5a258009b34ca17848b980aa8547d7181ccae3, 0xd2c8944d800ed85801e8000180502469a00639886e5c6d84c122e606f79919466dcc6554d4a070b9de0ccf6d6e8a8496a73716e61e06c4f09cf7b01940bbaa757978724e5c023bae87ad0c50e541886f669e04b06b01783d, 0x2aa6a7bc199eda0bfc2f6f70e72f9ef48e97e27c578c7003f5cc76ad88f27c6f8f07be493a81a73db3d0193f4c74e0a709b51750fb0f74eeb3e4ada3633ea5072a9ea3aafa8b9901c60bc0000c9cd67cc9ab356d3a472800, 0x283982400335281c2a778333db5ba69a21b97122e606f7990179a4e7bd23a5f89f15e2fc6398ed4f2761ecde39e49df1cbf4406901ecf3554e1319500505384dc0a05e00006014d34120018e621b97122e606f7991b6130, 0x681a0024000006dedb482fccc23b2d36707a0000637b6f598332a45cb99ea5f8eade1a0d8b82f000121ba003eda6a5038e605e48cd273de91d2fc5f8c731da9e4ec3d9a9d78e79277de8b67a6356e90d1fe4f15400c0000c, 0x407d23b5275f126a503b740a8addcc9aaa705401414e13702886800246ca55be6447e3b40069ad45a7b4e36e1cc0000583d007bb42464e260dd44765a1ca0000600bcb891732186650dd45e663cd9a31b867d630cd8166f0, 0x6ddb271a940edd1b48540b9de0ccf6de7bd23a5f8af17e31cc76a793b0f66a734ea99b8e79277de8901ecf1da72c868600c3990eb81a15d4e24089b034000060142abe2f61f92e7ae63b6f4b793c73c66cd77de8b67f8a, 0x6eb9682a76dd35a8b9aace0c398a18e5c6f48c8e62452fe6240d06b32521130a5cbb44340064ecd6db80d00001603001b696ed93b4601a34848f9aeed17998c029d7cb891736370cfac619b02cde0d03400050000300a00b, 0x5429cdd7a58d5ddf5c9b97009b34ed12d43601728e8f4ac23b4d6a2cb99912287b398800bf989ee46483d80001802c0a720f0dd0fbc1a9f3ee10c185cf0aa8539baf4b1abbbeb9372e013669da25a86c0288e00794747a56, 0x6ebbdcae08ecb41ee5f88c1cc914b032964597db70d2d059d19a07b00002e5fa566eb96b4d6a2cc006b35b46cfba78a17add28cd3b9e8b692434b0000de07673a6f421a0000581401843790786e87de0d4f9f70860c2e785, 0x352607b6f7848ae23cb2a1f08e13c2b87717cf7a4789f15e2fc60fd731e3766f8ff249d5df39e3d3b3d01a3fab45c179dbf4584dd5914902f004b00000160500679f709df42e7855429cc96b97d5c013b100300b94747a56, 0xcee618c48eadc282bdb012ce86e2c2246af2bcc028008af554141890004e4a855530c0000600b0b8e61398e648add72d69ad452fcb99600359af3e942f5acd34590d6925800000c97e39994960cbe6c9b76821a458000054, 0x1605006054352173bc199eda00f4d005ca3a3c472566ebbdf2d15c05e3983da45e7bd23a5f89f15e2fc6660731da9e4f8dd87b35a3273e39e49df0e9d29e3fd1203d9e5833232934e1fd21b2503598a2ee7d6848c84db34, 0xc9c4c00d66bcc4dd728e8fcfbeb5a1232cb4d198d334cee1fc75674d021634583c0f69cd34a6ebb43a40000c0160f02a1a90b9db7bc388f2ca862ef84709e14afa54717d23c4f8af17e32ed78dd9be3ddf21242f6103d800, 0xcbf2ff28e8f118959910e66dc34b416746683480001401802c01e4e6ecdd47368f11dbdd2295ccc0069a367d285a519a6f021ba01a116000000c241301d2238748000160500665c48b98002e6f367990d485cef0667b6803, 0x40e14dba6ae72fc8002186f0db341c189cdcf242790a00a00006014016150d485cef05554b9b353a710c4aa125a9cdc5b98d89cf754f9f0091576683b31200376f35f0a323c481735462400397f0a7a0c300002802f76b28, 0x66813f3b8eace9a042c68b1d3cf7a774fea2e15c0ec9ea7b01d91dc4d29ba4310a001d5383eaee41c913e381ea4e8480033254e81092178b23a4006bd7a82e05ce8b09e000029a9ef0667b6803d343a776cbf2c1cd469376, 0x788710962582c0386779bb1886a0b94fa2a6533dcf741ce4da63153001d6783c67b30154b00001ca0f40190a97e348b010a0000500580cd1e00c1ee514ac39922e6068c39402f59ea9c1f3204827b9880d0b36859f7d6942, 0x37c98cf4bc65a1571108be2c27848f11d9703afb0c8d23a0000a00b0185548500307a395bb64e65197db90050fbd645586dea9c1f8369ae7bd23a5f4de9dd33a7f5170ae0438755d92f0ba9a0f43db0118bb20b27706e240, 0xf39d442d811d5ce5de17947129d5336af5a1ad11f95300002c0601421400c1e8e56ed9399465f6e40143ef591561b7aa707e0da68aa953d5ce5f90758f2bc913e794703e6101c9eea4e8757900d9616c956b4744e4de13a0, 0x57747001800721a5c2584b00002c06376c9cca03ef59157d53838c02a6e75c2b813b89f107a1d43db03ab146e93d2fa7835d8e37118bb2759dd8f42400b2725ce3c42c031d2c25c188e9a2e1060b4fc0c4800eb3c1f83753, 0xa1f7ac8abea9c1f4d11d18054cc4b9d70ae04ee06e4f883d0ea1ed81d58a374948bd23a5f4fea20d763f521b88c5d93aceed980f41c9480e70b00c73849706225574d170830e47e0ed9db8b30aa04025e7bbe3648d7149, 0x2abab9cbf20eb1e579227cf28e056579840727ba9728d5e402ae6cb0b6ed75a3a27264c54b9c63cc6cd4ee3537c1295a3c689b8f43b9802ed4cc0280021400dba00300002c06003214ddb270e52660f4244bf058c5d9465f, 0x40703cb814ea660400000b018051bb64e6d855783707ea9d64369821560179ef48e97d37a674fea20d5c2f55ea4f0ba9a0f462164ee3c44b16ccd99ba441844a7026814540b952c00a0000580c0281b7acf54e0fc1b4664e, 0x35215040207021ab9cbf20f0be7c0220cf0ca85c26cdec5d0c96a733063fc829da75e5e12c0758c052d1b2e3082a7ad2332671a08028000180502a1a9edbde0aaf3de91d2fc578bf18e63623c9d9bc71df1cbf44a5d4e92c, 0xa820103810d5ce5f90785f3e01106786542e1366f62e864b5399831fe414ed3af2f09603ac602968d9ccae308267c1929e9a567c8f1d11af282509c507a0000580c02865c77e5c6d9990aae9a6ed9399466d00bde0cc85c, 0x2a04e4b952c00a00006014eb22ac36f07e0cdb0aaeae72fc83ac795e489f3ca381713e6101c9eea5ca357833ab9b2c2dbb5d68a5ce31b37858d4df263094ad1e3456c7a43cc05af08200006014650db336955ef06642e1a9, 0x31bd37b654c9f2797ecb89d122e7e1d5a002585500198f40b1709600006014007a68cb9551df973320052600f783754eb21b4c10ab083d23a5f4de9fd441af55ea4f0ba9a310b2771e2258b666ccdd220c225381340a, 0x1d49d34004b00a00006759157d5002b696f4dec018efcb84c122e7e1d5a0025a74c9e6083b84108200006014e91d5518f4bea3d4cee759e0dd3de1059788963a6f5206a55436f54e0eca0c1663b669d0dd22090584413077, 0xe91e27c6f6af1fde179a87b71dd130d67362a9c6b800af3568650c000002cd4a46302173b6b22d5ce5fc280435a7e950ecd5e69cc20a613756f83b800ee295c2080001800f4d0056f6de9b48551de1072e13048a0f73f64f, 0x4acc8922e7e1d46ac47375d29db4d498148c1df9ef48e97e27c578bf18461cc76a793e3761ecd4ebc73c93bef1fe8901ecf49e30179a871ae39571877001dc6ed8e50000300a78ae7ae63b6f4b793c73c678bd9aefbd1203, 0xe0c9d122b7be7bd23a5f4ce9fd45c2f55785d4d0f214462164ee3c44b041a2f05a1387da35f74214003a8f533b9d5383f3d703b03a7b85e9db25d924046c8b86bc6f114418000bc212764ae6f41ae000058140189d328e8f, 0xcfda7c7536ed006ac25b344e81df83707ea9d643687e12a42b57397e41d63caf244f880fca381713e624f6af2000cf6585bd68e89c9bc237c93d35bc62f41684e2a2ee89861f91d52e1aec1003001c963f91d000033acf07, 0x2802dbd37b00794747a5668a017310550aa00006329cb996122b75cc19fb4f9db1d4c75b76802b0c5f458370aa00376b2705e0140000b0180534d00300b94514e8f11c65d953270aa959a2b7b6f45fb37e5c6eac8922e94, 0xe864b53998375e9623047e45c0bc000552144c0028050000141780500002c2ab696f4dec0190a05f9608eb28d1998d90a74d1a4280000ccb996122b28d3e76db7b6dcda474006ed1de0bc178000aada40180565396085000, 0x1805036f0672fe553e203af41540000b019939b30efccb975bb13e97fbb402803d347381631a285a08756f1de7a4b48b4a6679dda302f0a0658178000160300a64e27dde0cc85c352150c60990fe04390785f3fe1950b84, 0x1dfbb74d73de91d2fc4f8af18041cc76a793e34301b6e38a74d378fabc1800000b019939bb64f1de4fb83707ea9d6436a9815a06065055e7bd23a5f4de9fd45c2f55d8e429e17534627882c9dc45af108e800e4f5e085000, 0x292003b8a39290003b62dc23a0000580c0292ff27376c9e6cb416f027dbb74d11def06642e1a90a86304c860d5dc83c2f9f009e1950b84d9bd0c96a73efa60ccf3af7269623f22436e307dba2e4985206dd001b6003b6e4f, 0x2a7c1b83f54eb21b46c8ad0303282af3de91d2fa6f4fea2e17aaec7214f0ba9a313c4164ee22d78836c0000bc9cccf4a37627dbb7bc1a9318474306ae72fe17cf804436e1366f7d306521c99342d861ca49662a6003b8d6c, 0x37c949e317821e5c800727b9a5e00000b0181b7acf07e0dcf7a474be9bd33a7f5170bd5763bc2ea67f1188593b8429e21e245a5c80000b019939b365d00a0bf2fb4a97eddb279b2d05bc0750efccada89f0031b79dd99e94, 0xf3e0110df86542e101c74325a9cd24f7d306ee9c5baf7267f3c225889c610a496c5ca5fae299138493202e2103c36c0076c3e05f80000c017c1b83f54eb21b46c972d5ce5f90758f2bc93ca389f3127b579dcd9616f5a3c2, 0x332170d498c48c18357397f0a0110d9fa5420e0c3a73f6c69ae962a4486240000c0172fc0282fc9cddb279b2d05bc07565f6cc3bf32b6acba4fb4d34a1b6d1b3bb33d285cbbc76d332170d48543184744c060d5ce5f90785, 0x3b9d678374f784165e222d324082a8992000e301002000002c9f74c20e1551a99500002c01e4e6ec36f4902f6cc3bf32b6a27cd18c4f07eb22b44a81852e328c9452066879ce989001c962999200002f2737627da6bbc76d, 0x436a85c26cd4e7df4c192872654ca46772685b128187ba5ed80c00001603327376c9e3bc9f6ede0dc1fac8ad030a5d4e8ca32a9f39ef48e97d3fa8b85703d55e175343c8c42c9dc788960c900f030003a4755463d2fa8f53, 0xd53abdc9397f3e010c3743d69df50decd1a8961c9ee1273ed8d30d686273274d902e20bc0000b019939b337627d2ff76805007a6877e656d40bf279b2d043ab786f11b7a4b79989031de3b685c352630306ae72fe17cf804, 0x24663017f8570fcf7a4789f15e2fc60fd731dabc6ecdf1fe4939a7573db3d01a3f56febbd8fb635405d3cc5d21e26cf6cc5a943087a3a51c83570281700003005854352173bc199edaa8496a73716e61e06c4f09cf7b005d, 0x407e53cc49e742e89c9859d5fb2c953c2d68e813aa3f78cb43d7261f63ed8f08ce2040beaa1bd36597e1b682248d7c5b31698366bba82f00009cbb43025e0bc0000b0180532736600a060cbe656d4dd89f69aef0170d4854, 0x47b6a4161cd634f43410e4de2e9b798c7d232c99990297c048003d71ec3540027cea3d4cee706e9ef0b83f3d70bd2cf61b3389188b025c0c0000067590f9d5383f0632fbb7a639deb7e5f57397e41d63caf242000cde73aa, 0x199389f4bfdda01401e9a6ecd9b2eb6f03065f32b6a02fc1b83f54eb21f05682f4f9cf7a474be9bd3ba7f5106ae15c0f55d8fb25e175343db0118bb20b2771e222d4b0ef4300dcdc25989cfb60243842f9c712c7886ae4f, 0x1605006012d1e00c46017d24d4da9079ca393a5feed00a060de9b2059a47413331d59dc17800029a3c3ce926a45c80c00002803005805025944cb88cd1f93a5feed0063992281acfb97ca133464bbc34011268405c0000b, 0x3846ec62138c430e80f0f55e636e02812001edcede914788d6d78db000474d485cedbde096a73492e2dcc5c5d89cf7b01c24d3aa402621c3152c6b000ee35d43000001802fbc1991301502e2a1f0bcf5cc10f4a31ec2f800, 0x64bde3b69990b86a42a65f364b392d35fd05983358eade19dd9991dd222602f92d4e6925c5b98781b13c273dec017754eaf724e5fc2f9f008619dd743d69df4c521b3f8961c99ac89c6110106029263cb62e52fc35ae2991, 0xa7a45cc78dd9be3ddf55e41a0780000c029cd42a1a90b9de0ccf6d6504b539a40716e61e05b5d89cf42efb7d53abdcbf438fdad3d181e000dd8690170000500600b97e01401e9ac9c04b28e8f11865c0b879d24d49a982f, 0x179df466ede6a150d485cef0d7f3f68968cdbb4798c6d407b4931ede64a04a70f4e643dc047bf09edd1e38b56e9d40f00002802cd4e8cd1e6339af78333db59409903ce23cb2a10bfe11c2785de6e2f9ef48f13e2bc5f8c, 0x17de0cc8ae0a81713990f4cb2044c80001804b76cbf6400b18b80565197c01e4f364d7f410eade3a2779b4ad240bc0000b0180177681265197e5f803d1805f279b2d0407b7801e000030754bfddac5f7881e03c0000a00c, 0x2f2ff76b20059cd42a05cef0667b6b28007a68d9682de3bcf488ae132e61e073dec06502eeae72fc83c2f9f008eeba1a1be16ebd50a0f709b34dfa581749022af7d33c731c98698b80e81dd8730c5c46a40a2e80e80000c, 0xe6a46c76ab7a70e6434800018cdbbc19915cca3987350a8173b6b98781cf7b01940bbab9cbf20f0be7c023bae87c2dd7aa141ee1366a58481df4cf75e7265c434c0ada93b4a81742594b01d80001802c0f02f00a04869377, 0xd2bec6f1bb3a38e6c629e0740000600b0281734d005dda04a5f81e6400b0178d20740ed39817ef0664570544cb20787b84f3fcf4d4aa170e3f7a478af13e35c0784717e33c7b9ef25b3c4df8bd9aef87e2750a6ca398377, 0xcc1d23c4f8af1814dc5f8df1f58cff8138a204c0000c017bb409328075cc00281e05e05c694bf6400b39a854352173bc199edba685703be1e9cd32b84700a8640f9ff08913a474bf13e2bc5f8c717e3766f8f77c3f052957, 0xe7bd23a5f4ee9fd45c2b81eabb25e1753d8003d18bb20b2773d1bc403c00006014237bb40932897e01401e9aef1db42e1a90a9cd40f320058c5c178d26ee0eb48e94de64a1a8094de3c3d39e7ad00e11c02a148a8cbcff84, 0x6bfa0b300eade0c5f3bb46281cf7a474be9dd3fa8b85703d5764bc2ea7b0007a31764164ee7a37880780001401603046013eb3d5383f06237bb40932897e014166f362fbc73d682d00914d9366cc193f4636a66cd0b4a140, 0xe41d6392055713e624f1b73b89d76597878c43c1d0000180503e86deb3c1f8332878416c2cc9eea7c90ee748e97df1e27554808c631258f6f7401d00001603009f59ea9c1f8311b00bbb409328cbf2fc0f13364005f279b2, 0x2b4898ff5370568856803b00002c09f4fe49d48096edea9c1f903812009f1c48cc7407a41980303c0eb4887d6500bf4605041b0d81d80001802c0f0130dbd67aa707dda049940050064cd9001703193f490ad1b25c81d74f, 0x1b839ce206e2c0168338c47cafc0810690000300580303c0eb48812dda04c3e86deb3d5383f06236ca002f4fd5ce5f90758f2bc913e203702e27cc49eea5d6dde100066330ee275d96e89d03c63d20ec690176ee2f533162, 0xe0ee17a680303c0eb48cbf0581f436f54236ca002e9a1a405c5ea0f2c4533981c0160208348a68ce6ec623e57e04080b800018ca398707eb216e4f724e7ae17a620f6ee16766ec3ecfd2fa99dc789d23aaa3145aef43ee5f, 0x2619443c9bd02600005803dda04994013e0dc1fac87d03c0eb4883b78416fa99dcef89000b82fd18141324620240000600b027d678303b78416766ec30b727b9273de99d9fa5f533b8f13a47554628b5dea58dda04bbe240, 0xcbe0e8003406b19ef2ee7d6300e80002cde7ecf78e8205e0000a0050259900b930cc59443cb6437b98c0f00002801409664650ca731e516c805cc6e7bcdadbc0b80000a04b32328178ccd8c6f0d0405c0001400a04b32328, 0xd18ca590e8dd24a181783a03f9b336e8a305ecf3ee826fc1a04503b3b9d4fce751022e5fcaa7c70280eae03316c32a210130002280ff07713c83a7f51ef9d4d282498de0ec006970740e8003490745441d0006bcd25ac03a, 0x2600006012cb891402e64006ca0241db0a19f434b7014c0000a3286539b728b720d200005b283b62f01a318637a281668903c1400036d693a300f0000160300a06dea9c1f83012cb891402e64cde00c098bccc676c0f64e]
private def sub_c_1_8 : List Nat := [0xb9db5cc73df0aa8534a6ebb42cc000140160300965c48a01732003e0fd53ac81314d938986626eb947478b33b665c9eb42cc006b3efad284cd0278a11d402740fb5d163a79ef4ee9fd45c2b81d93d4f603b23b89a537486, 0x4367e8b7aa18629b8f7dda292971260ccba43300076c5ac330000140160300965c48a0149865132f9833168f6859909e8133528cb2705cef066401b7503476f3efad2841fd9a0a11d402740fb5d162cd39a410f62e80003c, 0x1adeb0751841425248e8a10000334567c50c3580001401802c099a90244c347803ca201732325175a4923079cb8914cbe6068d989a113d4659382a05cef0667b6e9a078969b6e7d3b6cc03f9a1142e639ef6072fe17cfbba, 0x397e285b0ca3d75ac0180023a0d82e76d731cf7c2aa14a0926e08ba0000500600b026150d4f78333db40965c48a0173200326198b28e8f32ec95a166068c2e83ce9248c3333607f342e639ef6072fe17cfbba4367e8b7c31, 0x1800d94005da797f5106e4125ec0900001800dbd6d3413a880280001802c018050259bf2e66448a04fbc76d33217050b286522985e1db02fa3190e8dd240bc1d036cdb9b06b080f679f74137e0d04745d70f4e6e1150f9f, 0x74000060140df98401f591621f436f54e0fc1b28b286c7b2009245cc046f2c369027cf7a474be9dd3fa8b85703d5764bc2ea7b0118bb20b2771203c48ce960625b37e01781d000db0df7526db02e0000669b4125ec09800, 0xed4f25c278dd9bc71df0c8f1e3781f1d1c722840000c0281bf3081248aca3288036c7b233011bcb0da72f813d4501ca2706e0fd53ac86d0fa2c41d6ae72fc83caf244f880fca381ea4e8480033254e4dd01e9ab90ec2913c, 0xb9de0ccf6d0249159465fd9004f51407289abbc2f9f008a85c20384e63ed2077d306794e12547265c70c6d414c000060140df9840183a35257b9af6dca2ca1b1ec80249173011bcb0da409f3de91d2fb4f89f15e2fc6398, 0x77d8e46f1d107c0000580c0299459406fcc200db1ec80249173011bcb0dd9b4962ef1db4cc85c3521504cf352bce61e073dec06502eeae72fc83c2804e17d0dd7aa137e9607da403851830c0190320000600335257b9a854, 0x80e5100be9f6940e8508a63a60641f6940320019f83ee0dc1fac940e7bd23a5f4fea2e07aabc2ea603d188593b8961e203e000ca3bc76d0b86a79a95e251c3d39b84700a87cff84191d23a5f89f15e2fc638bf1bb37c783e, 0x862fac2611c73e1bc0000b02803328e4e6ed93f2fb5f075985b7e6b2379633436c07c0000580cc9cdd801b636cdb232c6652360e800014016033289556501bf308036c7b2009245cc19f88de586d2dddbb65fd184cc09ea2, 0xf0ca850b384d9bd0c96a73306769d7a588c01d51743e8fc24c4980001605006019ca393b30b6f2379a0aa9b5ef1db4cc854342201cc3c0e7bd80ca05dd5ce5f90785f3e011dd70be86ebd0db84d9a780dfa58efaa0c3a8be, 0x4e2329700555d21bc0001401802c0ce51c9cdbc8de6848b977bc1990b86a42a080318c3449f3de90041cc76ad35a6d39a414ea9c7641478ba3952a09300002c060140a86a42e778332d3b28e4e6de55757397e41e17cf804, 0xcc19fb4fb1b6fb9f449800016050061550339441f1cec9d985b786fcd6915bfe682852fc1606f00002c06014ca2067276616de5541f1ce6ec1bf46b24572d3849f06ea9d643698215a73cee753ea216dcbf954f8f0901d5c, 0xeb1821d22105d4f41700002802c0c83eca2554da8a11420000580c028067276510ded9801ec8cca8241f3762abc1b83f54eb21b4c10ad39e773a9f9cea204757397f2a9f1c0a03eb75708003352ea75d1456aa809c50800, 0x53d67c1f00002802c06019c9d944aa83e0de00db36c8413997516d348a24f500a1ef0664d48803180401778505c0002a1a90b9de0ccf6d768a8496a73716e61e06c4e7bd802eea9d5ee5fcf804775d0f5a211d9a8bcf0258, 0xf07939da6c848b9833f0ea3c6dbf28e8ff6ac75a5e85ce83b83780001802c0a15505c4380ce4eca26a4c6010f0aa8496854ef1c83c3743f3ee10c185c4e6ebd2c460733ab8026cd72e7683a8be33eb8d1b36600a0088994b, 0xd1fa519ab39cee2840067acb9bb866000f06ed1b7e51d1e7b5a5b591439eb2e3161d5a173f0ee14c28400704d2da65b068cceedbda7e8f14c00122fb5cfc3ab40e741dc28400379d37a89bd6d380fb63526a36b89b98737d, 0x13d9f8752e6cb193db6651d1fed4c71d391c7f08110392bb5bd29670480004f3b4d7a2d5ace4f0feca9f8c6017c2780066158cca9ace4f1b6001b2f83768de731b7a4dcc39beb6d1439873f8cc48ab19ace8d3da8f5a2341, 0x7c003b6024048001bc86fcc6de9c8bd4d7bc2f57eb4f466ffc1e4e768d94126a1d3a9175035913d9adb7e51d1e7b412000c9cd97c1bb46f21bf31e9bd44de9c8bd4d7bc2f57eb4f468bcdfa1d7062874e245cd60906da16, 0xea7e73a8811d5ce5fcaa7c70280fadd5c2000cd4ba9d74515aaa02707c0000a00b05c4380ce4eca2557bc76d332170d487f31804357397e41e17cf804f0ca85c26cdec40e3a1a733063fccf3ba7926281f6616df97490824, 0x13c0000ceedc9f96017274cbe96b36888cd20f80001403394731e676c60b80001401603328819c9cdd81710ed440f81d6616dfa712288824c0640000b0180501710eca2067273762aa0fb83707ea9d64369b515ab44e79dc, 0x69e4d4fa8b5000de776eef6eeddb2d68c6e0d033e8fe66c28400014033bb72887321cda7516676ce76db66d3cb827800014033bb72883e13c1cdb4b72ccf9a9b38883b60f80001407c06776e51cbf991b966dcc2815b19db, 0x322d4ed89eca2ddb4664e07c2f1b867d068c601601e2a39eda0034000053288b5cc200db18b50000500600b05c27b28b76d18ddc1f019179bb5b936ccfa34f34eecd91b4cef6a24fc825503401423f98db36cfc4574a6f1, 0xf662780000b0a00d01f019178db40f68c058c87d9e8d13c0000a00c0680f80ceedca39b734a45cd8c6f457b3677a3744b2422d9dd908500000500580c07c06776e516ed9384f0b50699a434a45cfa143360340000500580c, 0xad62e80000c1d5bb7773176fda246f000018d933de9f667b23786821b80000580cc9d974a8b6416a0000cb7e6fb9b44f0000160300c85013d939b6e5d2a2d902800001802c1a03e0322f18c09e2a39edb268c642d034682c, 0xe0dc1faa06d05e6084501f076773a9f9cea2045cbf954f8e0501d5c0662d8654420760000600b0b9de0ccf6df67a0b3eb28653bb45e6732bb9b73665c05edf8400686664774632106c2eb87a73708a87cf9cbf142d8651eb, 0x3a52f07414b1740001d8d60d20000603b6b29d35003b00003005fb30079f7410decb9991943290d257736b7e0d0ccf463210762234903b00002c06014007ecf3ee821bd99194b282bb97336b7e0d0ccf46321cd82f3378ba, 0x3326a4a388061a2eb9ef48e97da7c4f8bf18e63b53c9709b353aa71e38ef8729cb424708d992c1bc54818404174003b8e311bc0000a00c352c34a385cd900f8aaeae72fc83c2f9f00885bc32a1436e1366f622fa9a4cf105, 0x4f8e0466a03ab80ce230b61c2000060141641b7acf54e0fc18aaf3de91d2fa774fea2e15c0f55d92f0ba9ec0462ec82c9dc4d2f112c5b33748d9172e38e3740410850cd1e86f000028031bf89ed91a7c0c95107c557bc76d, 0x3276c2867d13c2d4a883407c2f376955cdb9a5bfe6c1b9a3190e8dd24d2034ec8d3e05da0407059a885d706ea9d64368b23042dc6f397f2a9f070a03ab820842a971951342a866174000060140dbc1f8315572fc83ac795, 0x162e80c9db0680f85e2746f3a35a182c1b837b2768c64237000014033945b6b6fcda3780000b07c0645ae7b642ccf460dc000030058193b61401a03e1799f44f15116a2e92d68d698c841668c666d933d8ba00002c06014, 0xaa001e91771da0000580c029d501f0dc03398f646663041b7acf07e0d99c1a1db2a3979b6e4ed18c874933f174438aab97e41e579227c407e51c0c9ee51d6eae0330b6ed54b9c4194a771a855aa0abcaca194f377c2a800, 0x731da83627321e9d535c811ca984080000180505d10ed440646e663da691764666cce5472f03e2abc1b83f54eb21b4c10b81621579ef48e97d33a7f5170bd55e175343c851188593b87d9e27614b0482d98e31da6cdccd2d, 0xe41e17cf804423e1950a1b709b37b117de864b539a6e30676882f7575e3a0ab25802af843a810000030058191b999f318553525781f6c8ccdde0cc8802a39781e0540b80d0edb6dc9da3190e8d17443b516d348bcf7a4010, 0xd3f9fb3009e1d4c6d92688d280f46f64e07a00006010033bb76437bcb99844405500005008651006d8c0a8000160300a03e032554ed8ba21da886e663cbc54733ec8da6db733245c9c157bc1990b86a41e0802bc04357397, 0xca255522e69cb8d8f69e61d44dfcd7a7e412a8134855a1e20171c600ea001bceeddde284ebb6440ba33273214b3a373eb5f0aa00006019dda43b5105507a9172e6d307a0000a00c016040170344e9a35a1b7921d945ba03e, 0x6c7b4cef093cfd98330ea21d4c6c4027ed111815025a45c7d7468a169c1d4007714682840000c01605390786e87de0d4f9f70860c2e7855429cdd7a5872fab802762eda6641c3c93144b5c5ecd33c0f42a01005c0f80ceed, 0x1a7b2103854ef06640ceedcd20d01f155cfd9807531b101a20e5a5a52e4b2c040f2e02840000c0281d790786e87de0d4f9f70860c2e7855429cdd7a5825bab8026cd07a150cc81005d945ba03407c06776955cd3973766c8, 0xf17e3351398ed5b11e4ec3d9a9f904f1cf24ef9507a2407b3d318a10aa200e5a973664b20797029ca6e99c020500f40000c02804328815cc2db03af8ae7ae63b6f4b793c73c678bd9aefbd1203e91e27c6f6af1e6a76203d, 0xea78442c9dc732f12d9a5804c0000601407a1b7acf07e0c557a4397e41e579227c406e064f728ab816dda9c40958d43a80001802c0a019dda04328815cc2db33482e07c557bc76d3326a42a20707a34c3aed3e7bd23a5f8a, 0xaa6088737fcfa2cbac8ab0dbc1f83034178557ca755e41b0118f4be9fd45e13b2ea6164ee269788962d99ba45cb8e3d48290decc3a82c0ea001c80920ea0000a00c07a1b7acf062aa1d7ca755e408c7a5f4fea20d4133c2, 0x2c0601407bd501f6510200b80c815cc2db376e5cda7a8904a7e5419a42a98204c1d440075001d5383f94eaaae880b85100200003d7d7c2000000b0180501ef5407d9440802e03205730b6cddb97369ea24129f950669, 0x76477134a498e60b80000c02802c0865102b985b6019ddb97369ea24fca808720907bd645586dea9c1f8366905c0d01f0bc2aadfc2ae7d3041408495c04c1d7a4397e41e553e20370357019a978adecc8382c63096486826, 0x339f44f15105ddb42e14723a0f7c2aa14e69a524dc505c0008e947edbcf7a474bed3e27c578bf18e63b53c9709e3766f1c77de3d091f3ae00f40000c0339f44f15107dc1faa0b230422870f3de9dd3fa8b85703b27a9ec0, 0xe48e84953a0067d4bcab974079bc9f0c9ddb2fc8db291d5bc15ee6062fb21ace890d397dbe81500005006651033bb45e03e0680400ae616d99a72e6c8da7a890490e04d9fb300ea637a204f25ad0da341734c0580400000c, 0xe40e04803a20dbc1bac85b784e25219dc6527051332acc1b234d0194f20993e3bc03843f2713d8615605684d1501e63629af7298563d9519c0b800297194a76a5026001c9f0701900002c0800cea9c1fa47207024013e6a9, 0xe0fc81c0900745b2fac79872fe5757eb437cf19c49dc0669f1de75b4061b594a43c9c70487a260320705127905db849cfb637100aa60ad64ba3c1700001604006014e91e55cba03e4927b65f58f31aa757eb437cf1baa707, 0x726e8a4f6cbeb1e61cbf95d5fad0df3c671277019f06779d6fa92030dbd6727c320fc1f00e64ea6e8345691f29e89b479c10f42f91728f89e62da93539165e10596cd280d00000c0160400a706eb3d239249e0b6f0b54f54, 0x7120d087fb6272e4dd11dce0cef16506deb21f83e01c0f47040c8be45c53e0418b07c1ad05dcc2d81434a050000f5cb7050001aa72c48b23e0f80000c02804005fb6dc24e4dc297ea9c1fa47207024013e6a9e48e84953a0, 0x21ea5c9ca0ae0dd642dbc2ea8e04803937440cd3e3bc74280c36a3f4442fa95bdf29e70d478a43160f853e6a9244643a80001804005f54e0fd23903812009f354f247424a9d07524ac8364f6cbeb1e61cbf95d5fad0df3c6, 0xe0fc81c490f3b8705917547024013e3a1254e83a925641a6c94bfb6273b85c9ba2eb7ca1019769c34ac67a9e09c9e53b03ebf0230b969107c0000600b0201412b748e4927b65f58f30e5fcaea9d5fad0df3c6e0fc81c4834, 0x200e4fa927c7424a9d0141e0dd642dbc27447710186dd1e959068500ea706d7b220d676c1f14a3174aca789218293d2949bd2447c1f000d3043e8389200002c06010029a3c36f48e4927b65f58f30e5fcaea9d5fad0df3c6, 0xd5fad0df3c6e0fc81c49dc4069f036f59e0c0d08783e15a2acad2560d95e8ed933d22aa34a377cb049a5f91b05f9836402f0000300a00b021d239249ed97d63cc397f2baa757eb437cf1b83f207120d087a97f6c4e7aa381, 0x29e89a0502f00003008706eb3d239249e0b6f0b54f54e0fc81c0900726e8b65f58f30e5fcaeafd686f9e30334f8ef1c4a030db0c887c5c814888a7d2b06800008014016033db6e12726e017748e4927b65f58f30e5fcaea9, 0x744e24ee033e0c9f1de75be48e8436f590fc0732701938253cd98be8145425053a23e0d00000c02002c176a9ea9c1fa4720702401c9ba2e4927b65f58f30e5fcaeafd686f9e37064f8ef036f59273ed94b82f0681f80e019, 0x89a540d4193537528ba29a29a0953c8225a1a3ebd01922ba508db760cc7a54c68c178118166f11969133b493676440823da9242449bd0304400006748f2ae5d01834861170d98340000300800bd53d5383f48e40e0480393, 0x72fe5757eb437cf1b8327c778e2436f5906843d1364f0441f80e01904400006014017d239249ed97d63cc397f2baa757eb437cf1baa707e40e04803a244ce4fa927c7424a9d0141712773833bc4061b7acc303664b065402, 0x785aa7aa707e40e04803a2d97d63cc397f2babf5a1be78c9f1de38940643d1364f4cda3c1a430195136a502507c00006010017c193e3bce481b7ac87e0380641a00001804005f48d53d5383f20702401d172493db2fac798, 0xeb3d239249e0b6f0baa707e40e048027cd52e84953a0726e8b65f58f30e5fcaeafd686f9e33893b8ef3a92030da08bd71ba07c7043f430258328f497689b52b76825d1e99931e5804400006014045ebb83759e91c924f05b, 0x779d4bac798f2ae5d0186df5c6ea999c10d81aced9e97994ad3cd4a1e80f93329ad1e958268460a08a53de070ea00006660155b202800001846f306c86b2348230000199609311bcbf9812d6c80d20f80000c0160400a706, 0xe91aa7aa707e40e04803a2e4927b65f58f30e5fcaeafd686f9e33893b81b40c9c14422840006c0d676c4f000b5f560d9891000030058140200b817822e0dd67a472493c16de1754e0fc81c09004f9aa5d092a740e24ee033, 0x2002f837484f8ef13da79145aa7923a193dd63cc79572e80f47a294ac134551504b722c678aa00152b038f41540000600be0c9f1de79572e80fac8ad0564cea5691d2829c538007ae29c538003bbd71cb9f914e0000600b, 0xe40e048027cd53c91d092a7400cfa979572e80c368751221ac4f0a108cf301f0460000301702f045d5383f48e40e048027cd53c91d092a7400cfa979572e80c369e97995629586c0d63c94d27914e1185505008c00006014, 0x21d21cbea9d5fad11fa223662fa50150916a3cc58a70000300a79572e80d3e06dea9c19bba9ab042440000c02002f83759e91c924f05b785c1f903893b8e5f54eafd681b727e5807c8fce08750000301702f045d5383f48, 0x7424a9d0141e0dd664f05b784e24ee397d5fad2865069362b527e8f12e001121b794e248006a9ea9c1fa4720702401c9f24ea49f1d092a7405064f6cbeb1e61cbf95d5fad0df3c6712773acc0812425c0fe91d284d40f800, 0x726118a782e05e08b83759e492782dbc24f8e84953a0d97d63cc397f2babf5a1be78ce24ee033779d490186d0d81ac4f0751223c8539c12ecf30c581f18224bdb8972a007c0000b029aa7aa707e91c81c0900727c93a927c, 0x7127713e3bcf2ae5d0186d08c53c0f87ec9c70456d820d61d4538f203e0000604605faa7aa707e91c81c0900726e8b9249ed97d63cc397f2babf5a1be78c80c3681fab06cc9617603e0000600be91aa7aa707e40e04803a2, 0x72e80c368194f211aa50460002d8652912a1eb86184608c003a8f20f29abb923a1e0ee0494b93ea5c98953a0282e24ee12c3893c12d84d08c000060100160501702f045c1bacf48e492782dbc2d53d5383f20702401c9ba2, 0xd90d6434e5f4b40880000c029d5383f48e40e048027cd53c91d092a740e8a4f6cbeb1e61cbf95d5fad0df3c6067c19de75271280c36f5905c0bc1101f21e8981a43208c7a44f533b040ac0f80001802c651b3069c924f795, 0x254e81c9833ea47a4b082b05c96b50274027a8b69c0702fa7dbf2c616305a1d93a05e0001166023797f3510e4e9a8b5040706fb634f82e000040116602379f98ef590fdc1dc08330061a72e67f4b42de1fc19ec20ac0000c, 0x63bd64588b2cffa7dbf04d000033a472493db2fac79872fe5754eafd686f9e3707e40e2487f547024013e3a1254e81c9833ea597d3a65e2a22e10bc1987e688d9c0108c00008022eb21fbaa707e91c81c09004f9aa7923a1, 0xe0fd23902ca0459801788708c9684906908c00383f48e40b280a81fcc021f9249ed97d63cc397f2baa757eb437cf19c490fea8e048027c7424a9d039306696b2f27409b0583a99d3670044900082d0ec9e0750000433067e, 0x12e0000612c3886cd4beedc9faa7aa707e91c81c0900727c924f6cbeb1e61cbf95d5fad0df3c6e50ed53e75b71280c36e9acc997331a9d04cc293536733b4cd3ca193b738af51803a2ad07c9529c624800010eb21f80a81f, 0xeb21f8233cc8646cc9617681c24b64097cbe29f4d99d09b058230003880993ca19bd57c5578a7000030e2297c9fd2390707703c93943b54f9d6fcab974061b7aa10ed44a74136d3a66a113ca1917abeaf51db568abcc05e7, 0xf2babf5a1be78c0cf8327c77880c36f59865038bd29719453da90d9b0425c4f02589a25c00727c4c25c00010018057aa707e91c81c09004f9aa7923a1254e81c9ba293db2fac79872fe5757eb437cf1b943b5067d6fa9203, 0x78ce24ee033e0cef3ada030dbd64ed88ed2825c0e07a1554dca7a269d86e91747a810278b65cc0f400006014f2ae5d01a7c0dbc194b8cab051344f0aa0000300a00bd1faa7aa707e91c81c0900726e8b9249ed97d63cc397, 0x3667106514f123a511a97aa64d49292844f25e2f509755ea225e5ef33aad33506e0f40034b25312e0000601402002f2764f6eda3dbaea9ea9c1fa4720702401c9f24ea49f1d092a740505d149ed97d63cc397f2babf5a1be, 0x160432711b32f989b289e0000300a00b08d93b27b76d1edd40a81fe0dd67a472493c16de16a9ea9c1f90381200e4dd16cbeb1e61cbf95d5fad0df3c6e50ed5c49dc0669f3adaca4061b76466023621d1487a0c30ca07297, 0x13c097768010020000600b02811b2787a13d9af4d64e6eda3c0a81fd53d5383f48e40e0480393745c93943b5066e5fcaeafd686fb8327c779d63cc203eb2184b0c3281ca5cd98ca53a53c48d4a04b134eb0a84c31b012800, 0xd28ccc54000cbbb6048800016290d41a21e73b03d0000160400a00c04a46f2700313c65f2e6581b69d1acb6c0b06733f22911c74c75352d025cb3a6946661400000c3659af30050d90d6401e5fd04dfb7702500011b2787a, 0x72fe5754eafd686f9e338921f93baa381200e4fa927c7424a9d01413b84393a6a2d41b4e03a5a0f4245b68b8832184ed8a8074a43479d368a1e80000c021b233f31d58da14540a8000030752816d8160ce08e3a6d48b9674, 0x3fab1b2c03a520a074788e3a6d48b9674d28ccc30800017aa7aa707e91c81c0900727c93a927c7424a9d0141712770198610a41d4ce9b39d81480000b028030230010a1b233f707e91c816501503e09443f2493db2fac798, 0x10e1436467e0f597d2d6a009a14b34861cba2d4551db58c2b400800018160ce1d369c2b4000140180eb47a29122d08e9972d23a50470aa000917643b4d1fed59fac61220000581002803012850d919f98e8ea237939bf36e, 0x48798364662dda1f1688a18d857c0a800020033a475402a07c00b296544f568e60ddb9b36437d17198b318b208c004000e96f21180000c02a07fa472493db2fac79872fe5754eafd686f9e3707e40e256504600243c1291b, 0xd9082783759e91c924f05b785c8383b81e50ed419b97f2baa757eb437dd63cc09ecc48fc3e43f8d87593081f0000300800113bd2354f54e0fc81c090074409f83759e492782dbc2d97d63cc397f2babf5a1be78ce2594b2a, 0xcc0a887511bcd49b5630036d3a3d148914acd14d5e76692cdf4a01500003008015e6193fa4724ea5d5383f207024013e6a97424a9d0217002275d1027e50ed425033eb3b200f87e06f0fc491c425944c3d0000180432fb68, 0x779d6dc4a0313a0549ee5f21c9d1bca6ad45cc32ee9fcf7a703f37b3949b632a223674dc0a8000280300800b0022742d706eb3d239249e0b6f0b65f58f30e5fcaea9d5fad0df3c6e0fc81c484602b97d3a26ac9ed9c3d67e, 0xf2babf5a1be78c0cd3e3bceb6e250193dcbe4393a3794d5a8b9865dd3f9ef4e07e6f67284e26d8ca888d9d370f40000601000216ba46a9ea9c1f90381200e8813f06eb3c924f05b785b2fac79872fe5757eb437cf1819a7c, 0x93c16de1393d97d63cc397f2babf5a1be78ce24ee06d652ca92193ecc19b3642d1142064e08a24a900c8d179032000087590fc1f3310a1000030080010b5d2354f54e0fc81c090074409f83759e492782dbc2d97d63cc397, 0xe0cef383f207020cfacf2493c16de16a9ea8401d100104e2ab9864fe50ed4253a1254e83a96c8143197ba43f03e710961e9a262480f800021cc1111b3a6e2a80001001802c0085ae91aa7aa707e40e04803a204fc1bacf24, 0x180400581500216b83759e91c924f05b785b2fac79872fe5754eafd686f9e3707e40e24ee754cbe9d18526ac9e07f3f6605443a88db1dcd49b56368b006da7478914acd173b3343789295481f000033a479572e80d3e75b, 0xea9c1f90381200e8800827e0dd679249e0b6f09cbf95d5fad0df38902a1e802b79cbfeb595243cc19b3642d12840674f03409e9b636005001eb4a168b0320000607a02a007aca09d440672f81f1382e76980519801400014, 0xeb393f98365c9da303f1e9158d061fa79a987e00f80001804005e63e91aa7aa707e40e04803a200209f83759e492782dbc2d97d63cc397f2babf5a1be78ce24ee06d652ca921ad10687063615f26fa740a800018043a46a9, 0x3807c007258000ac0000c00bd2354f54e0fc81c090074400413a7ce48e84953a0727d4bcab974061b73181503e140f482f0574aca501f00003005810cbfd5383f48e40e048027cd53c91d092a740e8819f5bea5e55cba03, 0xeb20713cc3f04c1e80000c0200174dea2003d5383f48e40e048027cd53c91d092a7400cdcbf95d5fad0df706779d6fa9758eb207f6409ada701f3f660d41b618eb2a42f97c90b7a057a17dcf9b104a88ddc443c83ea1fd41, 0xe49ca1da84a4f8e84953a0066e5fcaeafd686fbadf5259480c36ec8135b4f3f660d3fa807532a42e3243d0e210e24aa09454585a0adaa233e21c001c453a09af42844326944900001804383f207020cf8327c779e55cba03, 0xe40e04803a200209f9272876a1293e3a1254e83a979572e80c178923d24f817800019d2354f54e0fc81c0900744004138334f9d6fcab974061b69bd2b0a00bc178000180400f805d37a8ba46a9ea9c1f90381200e8800827, 0x3e003ace9a007a886669c1720540000100ba6f5101513827769e9d00a00005805d37d2354f54e0fc81c090074400413a7ce48e84953a07260cfa901f10f98c5081505e52a0cf6187e1e8f493e02a0000600be91aa7aa707, 0x740e5fcaeafd686fba937d6fc7f734e7f1049a03d2a2d1fdd1a133f8899d0f987a001e0d0497b6cd9383d00001804005814eb22704e815d91b4f3f660d443a98e91b6549f88766954004f27668172dbb3fe58521bb0fa9de, 0xe0ee079272876a12b54f54200e4c19acaf2ae5fac87acd01f8bdc3bcd39b898a5a82d44cce87a0000400600b029d239075819a43904e9bd919808de7e63a3a80089a00a07f83759e492782dbc2ea9c1dc09004f9aa5d092a, 0x3fc1bacf48e492782dbc2d97d63cc397f2baa757eb437cf1b83f2071221d2d26fc9ea89342c66e5a3d148914acd38d5e76680cdf4a092000de5b2205c9cca443800018043a4720eb033487209d37b233032a2360044d005, 0xeb3c924f05b7840cdcbf95d5fad0df27c779d6d01e4f13b9ff45a68104a8bba4443c90e69b81c1740000a00c02002c75372d1e8a448a5669cd90d5e76680cdf4a09d000050060100161e904e9bd919819567e1d40044d005, 0xe0dd679249e0b6f0b83b81066e5fcaea9d5fad0df27c778e85c4aa2f73dd116271057a2c6c08288c7936fc391c60729e01c000030080920f5d239075819a8274dec8cc0cab3f31d0022680281fd53d5383b81200e8813f06, 0x520d8ce9e8f11cd48b9256ce9a519982b000040066c8cc0ca88de7e00bc1bacf48e492782dbc272faa757eb4d368243d0ba0389a1630ad13b9600e000018043646606542e8d9092e91c83ac0cd21c8273f31d0022680281f, 0x39a8b69c0728805f4fb7ecfe9a15126126e1eb27b6ec9c958ad07ed1e2f5b1b693b629c560752940700001001802d8eb7ecfe7f59511b0dbd5015e586dda312b15a694a685e9d33b64d499e940f40000601402002c75281, 0x160516337ed3ede75025ac9ed95b9256d1e1d40000c0160400a00100a07fa46a9ea9c1f90381200e8813f06eb3c924f05b7849f1d092a740e4f943b571277019b97f2babf5a1beeb7d490186dd9026b3f6601d4c75950c9, 0xf309d757900066f1b5a3a27269a93697a1341691b46502200392c781340000601407600d63660cfda808d8ea6f39734069f62ecec3d64f6ce76c2c36ccec23914b43d2824800014016ca72895d6ded9f4668d6421e800010, 0x31c5c6768ad001db0770ac000031bf33bc9ed9d8b9db0b0d0f3b0eae61c1fac88a1721f808b89e41cf7a7f51ef9d4d24c77f72fcdfc90214e00006759ea9c1f83343e60773a9f9cd97d442d811d5ce5fac795785e51c0a03, 0x4e69a9c2380543e7fc2387e7bd23c4f8af17e31c58fdf1bb37c7a75f24ef9cf6cf3e69b6ba2773f08dab5db85c429c0000c0b9de0ccf6de60e61e073d32817757397e41e17cf9ad707d0f85baf542e112c0acefa62971b93, 0xb182e8001a961a173bc379e1e9cd35384700a87cff8470fcf7a4789f15e31c58fdf1be3d3af9273db3d36a7790a88c180ad15a003b8e2415a0000633bc9ed9d8b9db0b0d0f3b0eae60df853f78eda170d491d61a60456f0f, 0x785df3a9859492f1116bbd42630fba21a8ee29c000c1187b58be0cb18600392c2219600393d8318600392c4b182001a1f78eda6642e1a923be858698115ae61e073dec0e5fc29ad77486d0b2a150e18124fa816d584ea9bb, 0xe0cdf81cc6b3b66e91736cbb08ad6a8ba0000500609207793db4367e60de401e9a62ecece56ed1c076caee5c0b0db114e946879d8750a7175c1b83f54eb22295c0b70fc045c4f20539d5b9ef48e97d37a674fea28c5c2ec7, 0x744e4c411be2f4f1865800018de73df59173d5383f066fdcf7a474be9bd3ba674fea2e15c0870eabb1f64f67785d4f60231764164ee3c44b08b5dea13175ee526bf34564087c0647f22e80000c029d4cee67beb22e436f07, 0xd5ce5fc2f9f0086b50da16542e1366f6207055d4386025a679dd3c9f51b585b38b1bf587c25203aa0e00000c6863a9bce7bc9ed9f98707ea9d645cab80fc2eb57397e41d63caf24407e51c0b89f3127b5790006604765eb4, 0x71944aeb6f2660e00000c6863ab980cbeda6a586981071cf7a474bf13e2bc5f8c230e63b53c9f1bb0f66a75e39e49df78ff4480f67a6d19f6e143ae21800e00076de606cd1b55a4ee55c6780035260586f78333db5a1b79, 0x3f080e28894000031bce7bc9ed9f98706e0fd53ac8b90faae05d6ae72fc83ac795e489f101f94702e27cc49eea4e87adeaf2000cc956cb0b7ad1d13a07846f936abd3d2f181385a4d54de32a210b40000a00b6f39ef27b67, 0x19f6fc2d0000186a586f350b9de075397e41e17cfa16f0ca850da60709d0d398b6306ebc30258559d785d000018051a4778eda170d4854e6a2509430de1e9cdc2380543e7fc2387e7bd23c4f8af1814dc58fdf1be3eb3b9e, 0x54286fb9273481dd2df05a00005327b686ce0e34a05a1c076d14b6c07000006014c9ed9db46946f39edbf0eae6016bb69a9e6a25186e916d88a45d73de91d2fc4f8af17e3029b98ed4f27c6ecd4ebc71df78ff4559d00774, 0xddb2fc8def122a4cdbb6510b5c1faa7591721f569b9d70ae053e21e28db03ab74be9fd45d93ac463d4c2c9dc4800e5e27b9ee8961f9c408bc4085b0817cc0e00038cd2c20440800237bb7b685c353cd4b9f70e7ae5fc2986]
private def sub_c_1_9 : List Nat := [0x57a7a44e43f135dd02d0000181f7acf54e0fc1b9873de91d2fa774ce9fd45c2b81eabb25e175343db0118bb20b2771203c44b11784e039ee9100608b60b400005814018de453e7bd002481de4f6d0d9f9869ad44df81c65c, 0xf4480f678a5490bcd3bd67ee81f40000c352b6f9a85ceda3ab98397f0a6b50d9f2542bcc30273481dd2df07d00003075706e0fd53ac87d11216b57397e41e579227cf28e0501c9eea4e87579000664a82deb4740f08df248, 0x731da9e4b84f1bb0f66a75e39e49df78ff4480f678a5490bcd3bd67ee82240000b02803075379cf793da1b202679ddbb36e45216bb69a9e6ab6c3ef3de91d2fb4f89f15e2fc6053731da9e4b84f1bb0f66a75e39e49df78f, 0xc9ed9c3ee940b495b47b32d224d43e8000280307564f6ecdb91485aef1db42e1a9e6ab6c44b97e41e17cf9f2f0ca850db84e869cd2018375e963af2f30c16fbba05a000030d4adbe6bdb47573de91d2fb4f89f15e2fc6053, 0x20ca8cb8030ead672789e3c672b44b7dd43a281c03b00002c1db79070ca194e6d0f45773db67667a3746321070000060146f22481d803c9ed9db40a7d003a81c0731999fc3e8e03b6ccb47a296459dc1c000016051bce7b, 0x8d9ee5162614e29bd638cccff9b06713705f648a527854caed5b5fa5100bc000140160300800303fd648db2a32f9703ab59c9eda04f07e076df9b968f453ed52b34e644d95ba9abcf7a507508163204731e8562e0440000c, 0xcd8330282435a20d0e0c6c26e00400050c9e1400000c021c1fa47207120040281c02398001e9a03faa7aa381200e8813f24e50ed425706eb32782dbc2727b2fac79872fe5757eb437cf1819a7c779d6d01b290fc08b980aa, 0xf2d3da59bdcee05999e910300580000c1d407c000100f80700001047e0440000c48a0140000c02002f83759e91c924f05b785aa7aa707e40e04803a2712771cbf95d5fad0df06d00209c0281f03800c0882fcd6069beb7e, 0xd35a8b4e01fdda0601bb17d3a09db3b2022a0bc0000b14c09c000106520600000c01604122803198dfc69e9ad45a732e6ed02d93994837c9fa753a0160000300a01048b9eb2e4bfde1a6b5169c1d446f76803198dbf4788c, 0xd52e84953a0067d49cbeafd69a6801815cb99eb510cc97e0440e01fd38dff7801605e1cc3d3760fad2c13b341147ce25761ee9012109881120000a68f0fa00005e4e0f40000593e0e600002e5c97f9eb786f1006331bf8d3, 0xda7a8b4d892165d239075819a43803ea9ea9c1dc0900727c93943b5066e5fac8180fd97e1d894cdc4b20b19d81d44c25033000031af8940000403f07e0000310489200000402f06eb3d239249e0b6f0baa707e40e048027c, 0xa22769ea24fca80870926dd97c4d67d14ccd02367f684cff729ab08c00000805113b4f5110ecbe29f4d892165d23ac8b9696118138e003e50b43846000041950a7000041928a6000043d689a0000336404a00000402889, 0xc9e2502300000201444ed3d45a6c490b221c01c25706eb3d239249e0b6f0b54f54e0fc81c0900727b2fac79872fe5757eb437cf19c49dc01a1e823668dda46c0881c152950552d12c214803800016704550006ec1f5ba801, 0x3b61572d08e0020000580c0aa15400706eb3d239249e0b6f0b83f2071200402889da7a888703300e118290a7d362485904ad53d51c0900745b2fac79872fe5757eb437cf18ee00d1548984b8341520d0000104861480065f, 0x95a8b32e9b6c82a4000140f21e40000b34025c0001037a2240007adda0d05ab6dcd99a40285500076f2d1d711c0d0000103d80cc0000c4b001c0075400201444ed3d449fb4d89221ca801987a00ed90230a7068b4776e69, 0x39aedc723a618e2e91e8e66dc3004d67f0d4000087771800008a82cde2c6b410ba00002c5a8b5001c9f190b500029c2a8890f4dd43c8a9155981b6b6f09400f3fea166ad9331680ddc2a40001027a2a80007a6ea0140b6d3, 0xf6ad2e431ab4dc07f45096000007ca720e9bb1d4e755463d2fa8f533b9d678374f784165e222d77a037a6707ea8ae880b8506629c2aad112e19f3004a0062a8548890f41cf600807640d450e623ee25a5f8d50d4f84670b5, 0xea7d5360080e9eec8350b24d2de44b23d0f22d746b6fcfe2e99a89ad04d280fb32cefa449a86a0000418e0ba000040f68b500029f3004a0062a800f94e41d47a99dcea9b004074f765d67838e66ecdb83e89a28429b3f84f, 0xf29c83a8f536ecdb83e8c0cfa29865e76ddc32c000104be32c000141183000004a006259b2b6e13450b4289600012801a3d0f3a35b7e7fd42cd5be89a682d134a677672258000a7cc0128018aa1521544487a003e5390751, 0xcb80573d0cc6ecdb8734bf03e1f4fba30697a758d0274dc92445477196000548a70aa2243d0aacc01280186a12d98a5fa301968f43c9156dfbc73fe8066a1a8000a70ab9802506a0f4224548aa12d98a5fa3063400f4d001, 0xe72f0b9b05b77fc4568d59099939da146d80ecb9f70ed1f944f687c07f9a31936e39b9f7d6bd0634391cb0c77384d827c864c37628717507e0003500514e1543d001f29c83a8f533b9d5360080e9eecb83e5dcca12801816, 0x70a0cc538555a225c3d6c7539d5518f4bea3d4cee759e0dd3de10597888b5de807d80201d93656ec398256d3d45a6c338b24d21e01f83f00002c1f83f001af5ea391e0bc64eef07e7ae150eec7286ef7c1af53d41c41af15, 0xe0dd3de10597888b5def07ea8ae880b85e98034538330aab44448971521a8028cb07e8f43ce8d02cd98256d3d45a6c870671641e00e6686df9fd9a89a10cd2b4a6776720fc000cb0d401406801f29c83a6f4ce0fd515d101, 0xda61f00003fc9e0e82d90e6f3a883502500a05b698710000fc8d86a0dd9a83500007e46f2c64f0f4014540500d40001d65f08d9816311b6fd9633436c0b6000061b209e0003d001f29c83a6ec7539d5518f4bea3d4cee759, 0x7e1c4250160a00580003fc9e13c3d0710fa2193a364cbe11828660cfc46c4481fcb023b4a3402e59d84b8a958d9a1bf071000030488a900005148097000051148890000ff27e9bd441f3306a00d4969bd65f10c00002816, 0x21a068c6c835d94165d4501f6c6a46fbb6c66800da7a1f5125a6fad300768df06dc1da209681a31bb6511199a194965178424ec95cde832c00001f29c83a8f533b9d5360080e9eecb83a491151cc4300002065c38800, 0x13e8f420000dda447c1e980140383103147b985b70406eea4041831000023c1bb4d909173067e19ba7dbeb7e3fbbed6331ddf2a4336e516504cd9037666b93f2c4bf21a5737c10beda1739af2d11e32150a73480992da88f, 0xcba24dbf66d1260034c00a01d985ae1d45219b72b23d6dc32000031191e0f4c09f0c4103278d765419542e566e8194006c848b9833f32a63a7f40769fc9c245bb366cb0b182c0c8001bb418b27081e0f64245cc00c400698, 0x110d932c1db6501940034c0cba6005062cc39b50fb230ca00337f83c9ced364245ca2dd99a9fdd17a7c44364cb076ce706500032c1883100023c18e6f0ca323c1e4e769b21228916ec24f2c2900b198418800c9c7386bb64, 0x6a2d303288811fa600509f0c5a2f27b3565595942b740ca003c1e4e769b2122e60cfcca98ee8b69c67347e586ec23c00008632ca7c1e8cd16ed1a719cd1f961bb088000d45a6065011e0f463b4d9091728b7666a7f745e9f, 0xcfda880fa7ed36a805926913ab19a1674668218040430140033e831cecd31a8e87ce819776b230802234c00a0101891ee616ecdddb1883010003c1e8c769b2122e51cc0dd86364f216220006ed64e103c1ec848b98020000, 0x100ecb838166caddb2fb6edb002802b71d4f9a0370e6d4446c0e0c01649a42527e8cea80d9a36dca1e3430676681ca398840140000b07a07ed972fb6edb0dd83e801f29c83a8f53ea9b004074f7659ac8d871cd012854c07, 0xeb3c1ba7bc20b2f1116bbdea9b00403b2e0eae880b85426c29a1e76356cd0de34b69294115e8b0620034a69111c0700001063a0580003f0f41cc00f94e41d3763a9ceaa8c7a5f51ea6773acf06e9ef082cbc445aef7aa6c0, 0xea9b004074f765c1c256d3cca01454889cfc07c0b01c063a805c26e6926af3a345669a152488a8ee0c40007a6ecdd405092d45b4c5484acca2240e005cfc0580f83fcbadbb2f87d003e539074dd8ea73aaa31e97d47a99dc, 0x61cc00f55463e539074bea3d4cee759e0dd3de105978801c1af071040743145ec448d8e15c703a001e938c0c61880038c03a0740000c6b210c0001062c1000003f0159743d36ecbedd83eb75125a8800f94e41d47a99dc, 0x18222fb0f74eea6ed4a01d000028188a1cba1e9b703f0e6007ca720ea3d4cee7070c5ee635c7746c1880000a0622872e87a6dc0fc39f54002ae880f077e6fe48106200002818e620800ff2e87a6dd97faa09eccaae0218a1, 0xb27ea571da209200393e440c40000590a04e0001f80acba1e9b765fea80c44f66557198801b760fa24800f94e41d3763a9ceaa8c7a5f51ea6773acf06e9ef082cbc445aef783aba202e140feee6962e40e8626683e0fa027, 0x4e2c01fe5d0f4dbb2f89ecca10c508036ec1f439807ea9b00403b206bd315d070cf5a0002b34492228249cd76e391d30c7738800274401702df50827000040f404e00002c24849001d4cee7830dbd64312ae30a13824be4, 0x7e1cc00f94e41d47a99dcea9b004074f765c1d5d10170bd33acb526a67f06c82703fbbb3b8b966892445477f72fcdfc90204e0001880acc52fd18001f29c83a6ec7539d5518f4bea3d4cee759e0dd3de10597888b5de80d, 0x159741f87a6ecdd5b765f06398860027092077406766680740000a06398a5fef003a0740007d6a6d0c0e0490001e9bb00a063988604bf0fadd51801dd00cd33b35304e0701380006202b314bf4602840187a6ec1f72eb6e, 0xc2000060db0a000005018045a812d65fcc046f3567e03e07418b45ce82a02583f0000419103100002c0825603a0001f80a1259775101dc9e1f028025095b4c8de7e0c39632fa740d40e84b87d04ed140500001874c13800, 0xc9e1853a65f08c9681103e0d39833f01f0c41f44488e03a0c4b9674d299d5998610019808d80a003e5390751ea6773acb6358cdf9b669fcd25a43100001406327e9bd441f01103ecc1a808da5acd597c1f87d33814001b63, 0x2600005018c9fa6f5107c0440fb306a023696b3565f0b0140018970c600005018c9e18431e9bd441f01103ecc1a808da5acd597c2c05000625c308000c20280c64f4e997c2325a0440f8348970c4b183eb4e0c600005018, 0x6a21f432867531a50338000165883380002974032800017a3031800028ac431000018544308000140632784f0c204c13e76dcaa813f6a20f808b3f0130000280c64f0c69d32f8464b40881f069cc01888d8a9da79a751013, 0x2379bf3f027027d643f001eaa8c7ca720e97d47a99dce0dd3de105978801faa6c0100ec806f070c22e13746b3748b8310676ecdd43e9db07e0fc00013003d5518f94e41d2fa8f533b9d678374f784165e200701bd503181d, 0xd449684917b4d39a63389d3748b96368b0c40ac339db6ea05c0000a03008b3f0134e80ff2fed380e05f4fb4a6dc18c0b800018a181f8000140601167e04e07f5025acbe0fc1b82ed3e12da0e7405c00005018045a812d660, 0xea8007ca6c0101c83a7bb2ea3d4f4d8924d22c887013014dd83e831ce8cd04302b00004fac80a0fc06000f55463e539074bea3d4cee706e9ef082cbc400fd536008076403783822cc19f88d81604f9bc1727407e05f2f84d, 0x8ce058ef23645cb8c2209d58c0af4582c6980ac0000a03043b2ff54003e5360080e41d3dd9751ea7a6c492691645ef4d013eaa8c7a59dceb3c19e105978801c06f070560743e8656c6ba4eddcb66c1923982b0009f9506e5, 0xce0000980a03197dbe82ecc83481fb720c400001e7fddcce34103f001a7025407d3fb60170000140600bf30027d643f001f29c83a8f533b9d5360080e9eecb83e9a4fda6c4910e2f6129500b24d397f768bccc19fb729f5, 0xe9eecb83aba202e17a60030d22e13737d0731af319b317cd0db3bf3093a448f20f156f803500002602834b766ee18c0eb416a3a7f3db440cfa533cb6762e184348000260283e81d6ead9424e7b0c219d8be850d200008319, 0xc91dc21000018a5836800026007aaa31f29c83a5f51ea6773acf06e9ef082cbc400fc1faa2ba202e17a600d6ec83c0eca00ca108a81c52da640cc0420000af510620140600bf30027d643f001f29c83a8f533b9d5360080, 0x3d5518f94e41d2fa8f533b9c1ba7bc20b2f1003f54d80201d92ba202037838620d412b6982ecc19f85c26e6fa0581cc6b3666e91b39917c8b8cd19f7e7e6c8f2940841f43688903a0c5a28bd5f4d949112b09371d9a685, 0xcc80fc35000057a880980a0301f40e862cbedb8176641a41880002bd441083e81d6a604dba81c0c402818b65093a833e04a62fa033b81f0c400009b750140632f0e06861c72f82e6dc1880002bd440280c017e6004fac87e, 0x539d5518f4bea3d4cee759e0dd3de10597888b5de807ea9b00403b201bbb65f91b3800b330082070c5da26a1d01a505c81f17a0e4397741603043c00001653039000d42b19b3b44d281b4000136ec18c05018cbedc9a502e, 0x57a88353690d21e32e063694d4405018e9bb1d4e755463d2fa8f533b9d678374f784165e222d77a01f600807640345cb6c013a440f8bd6cfa28396631607001c882ee8304348000c6d29a0b510260280c001f29c83a6ec7, 0x692cdb48862000db00980a030d9c211db08400005a74c9edddbb367267a474a34826a10800013057a88210626ecddc31b510d4da436869095b4f5036c6cfa441580002e108098626ecddc00f94e41d3383f54574405c2a0f, 0xd019d8be850d4000060680d00033aa2862ed073d86d0001ab769dbcb8db035000026dc9bb00a030007ca7200d215b48e9c6d81a80000b2661a40010ed4404db4b760c6ddc1584ada60b942e7e58cdb00f816cec10b50685, 0x6ec0ac0b80a031d3763a9ceaa8c7a5f51ea6773acf06e9ef082cbc445aef403ec0100ec8068bd6ce1cb31e7cd3a700348821602dd1403903fdd06087800004db910ed44da5bb06301406000f94e401a9b3e630d215836e9c, 0xd400009b760c60ac050186d21883567f3943319c6760d0cc83e367cc7a85be8370c4000310136ec18c050186e41a83c07c6d99ab3d69d97fbc01c06a001a44edb200f80003106a026dc800f94e41d3383f54574405c2a0f, 0x819df44e5c1121681a05a00007f3f04a0061f41881d0303333f9cacee1a04485a0681e00002b0260280c3760c618b2fb720d412b3f2c603f9db300166c61e03e06200004c0501840acdb4587800004c05018cbedcb3203f, 0xea6773acf06e9ef082cbc400fd53600807640d0e00811062700a81500002800f94e41d47a99dcea9b004074f765c1d5d10170bd3041f744340e441800eb20283f001f29c814e0c18802d84180003f9f82507d0620740c067, 0xeaa8c7a5f51ea67738374f784165e222d77bb00403b2e0eae880b8562fa2b42a131061581c8c3ee82100075916e04f83f54002ae880b85f29c83a674d539d55b721a18620c0001fcfc12805018e60007aaa31f29c83a5f51, 0x3f9fbaa2b86ca12805001f29c83a6ec7539d5518f4bea3d4cee706e9ef082cbc445aef760080765c1d5d10170a2105e663de084c1c2491071dfba26e18620c0075916f9fbaa2b8026d942500301406000f94e41d3763a9c, 0x21c5ed506eddca7d4221de02a0000980a030007aaa31f29c83a5f51ea6773acf06e9ef082cbc400fd536008076405c158620fa07418b7535607f3f04a0f01680a91b0e22272e677106204451c0de02f00a800026cd3ac8b7, 0xd28cd08302b000007ca755463c83a5f51ea6773acf06e9ef082cbc400e054078130140600282fda7a8b4d89221c5ef2feed6fedc734b703b60d34a0973c6d00e567702e0000600f01e0000980a02a01417ed3d449fb4d892, 0x240034d89221c5ec2200002e007ca755463c83a5f51ea6773acf06e9ef082cbc400e054078130141f80c754d80201d9707ddb9bf2e66acd212b6986e6e0df73f6a209a76f4f81f21c25d34e8658d19db907d11c0744ab4e, 0xe00348d8c0cc0dd9bba0f0861a7981c0057a504e06c0a21c8311cd76e391d30c77388002744009c000058620c400393e4a0c4000060e70560000b80a030007ca720056048226a2da7a732e0cccf4dfa5f8d3de01581c69d, 0x1c8e9863b9c26c8022012c194a7468d511488904082b00005284881000030f106c0000480b801f29d5518f20e97d47a99dceb3c1ba7bc20b2f100381501e04c0507e031d3763a9c45aef7aa6c0100ecb83aba202e141af4c, 0x73ee530bf3b5e1781a8000240280c754003e5360080e41d3dd9755463d2fa8f533b9d67833c20b2f1003f07574405c2a2de9bb1c09b7501aa71dea0e17a1c8361c01380743eb7708805c0a80f0fc0d43802b0a2188e6bb7, 0xea3d4cee759e0dd3de10597888b5de807ea9b00403b2e0eae880b8501add5070bd03a1c83e86c380270158356e40ec15800003e5390751ea602baa6c0101d3dd9240eb21f80c755463d2cee706784165e200757440406f07, 0xac0e40004ecde0480b8150260280182b06a1f7da81d58d9fce536508616b4002b000007ca755463c83a5f51ea6773acf06e9ef082cbc400e054078136ecddc34e9406a000090170260280c001f29c83a6ec7539d5518f4b, 0xea9b004074f7649000901702a04fac87eeaa8c7a59dce0cf082cbc400eae88080de0e12854839cc00d4268bd8ce970625af7e01781a8000240540982b1520e41ab670560000b80a089a881701280e1280c001f29c8350144, 0x5c1605b8423b797b42a6e66d1acdd23645d1dc3288210a19a3d0390000af7681202e0540980a03000f31e644e8d9dbc9db0b19fce56800f0cc81a80002a0280c02b06a1ab320c00560000501805797c22001f29c83a8f53, 0x8572c2888509b3a0dc1857c803c003d71d8134007258501080001302a0481a8a96ec0740b84acc19f80b02bddb9bfac80a0fc06000f55463e539074bea3d4cee706e9ef082cbc400fd53600807640378390e6d3a883aac6, 0x2a0485480a0300e72fb72056b184b9db40ba2c00f94e41d3763a9ceaa8c7a5f51ea6773acf06e9ef082cbc445aef5bb00de99c1faa2ba202e15078bd0e42c00eb77ddb9bc0380f1006e91b22e5c666832d052d6198b5193, 0xe0dc1faa75901a007ca755574203906c0462407a5f4fea2f09d97530b2771e20070140603f01302a05c0902b06a12854e6007397db92c616225ced8bd40b97807c674d2978495af188179f800100005c1a84acc19f80b013, 0x14e06d32a5eb7406c0000d01e0280980114f1700ba73730f02dd7600ba70bc6e1803606c0000b90205c0001030205400001eda04c00001352048000010b803c0000101a0340000c0a80340000100e66405000003de003800, 0x203dcc3c0e7a6502eb97e41e17a1f0b75ea87d182b0000480500d01e00403813cfe00c4b8050959805391bcb081745b36d402bb3795e0366e91b39945cb8c0bc7a25a9cc483988f3d8032618b8a7080d80001403c098ae, 0x4a80af87a73132e11c02a1f3fe11c3f3de91e27c578bf18e2c7ef8dd9be3d3af9277ce7b678fc27e26c1a937b705f179847a215689d9c82582dab80a38981900d8000020173011bcde6cdccae31cabce9583500004c05007, 0x13c14f3183900003c03812003c3dc279fe7a9cd50b871fbd23c5789f1ae03c238bf19e3dcf792d9e9d40195e4d01285067e02c0d40001200203c0980700b9fc0195e12e12b3011b14f9bf2c03a6ecda40aa05d17a819b01b, 0x2594ac2100002401c0080f0260ad39aa1e1ee13cff8cf17b35df0fce91e2bc4f8d701e11c5f8f21e0609755a0840000900701e04c0082b4e6a8787b84f3fe33c5ecd77c3f3a478af13e35c0784717e3c878a70e393ead367, 0x26e9d48780506ab1825042b7e29c3881607793db389ecc7a8433856d120d40000f00e0480082be1ee13cff3d4e6a85c38fde91e2bc4f8d701e11c5f8cf1ee7bc96cf26e26c9ff8bd9aef87e27500a5f1798399f2108398a2, 0x184bcdd284d02ca17302b2091a680184e28a0c3d08eb85e0c00000c2281380000119fa274567803c1340000b03c0780001017e1080000f00e0480082be1ee13cff3d4e6a85c38fde91e2bc4f8d701e11c5f8cf1ee7bc96cf, 0x9400f316a16c80c00001059c0d40001202603c0500100e0af87b84f3fcf539aa170e3f7a478af13e35c0784717e33c7b9ef25b3c9b89bf17b35df0fc4ea43c0d80506a14808842c9fcc1bb377366e643d01d93f56833935, 0x14e05b3f04a0061c41d85013cd9c33e63d43a241b83b0000040901506a1e9bb04214e05b27e7e08612b32042000004090150f40d73066b094db401e62d42d902100001e0040900505643c1801506a1e9bb64f14e2ab3036d, 0x940601164f15cdd81fb67cc613539a6502e1380000a02601c0780d00206002e6004593dbb730731cf7b0194d5ce5f90785f3eeeb85aa1436e1107a40ebddf4242f3726800b8f729da4b02680001715424000cc80fc1f800, 0xe91e2bc4f8d701e11c5f8cf1ee7bc96cf137e2f66bbe1f8108270200400000a54e09c0000a4510840003d36f1559ad3911b0600000281b0601081de6009400c2707acd6cd5b6ea16c998b406ee0360000500f00203402e60, 0xb4114228000296a02d0000291f82c80001403c0080d15c9cd328170a80000781200e004098150300af87a73708e0150f9ff09d23c4f8af18e2fc6f8f0407e0f35670a2000078120020340382be1ee13cff3d4e6a85c38fd, 0x140d8580600602283e0360001f64f07c0000900a00e0340081300a06c2c03002a061a430d15cdd9b90630a2151cc3c0e7bd80ca6ae72fc83c2f9f008eeb85baf543b34f020f37e120e604549a8eedf04500003403859, 0x6721640010e0301132fe4fdda96b3485100024b4d81b0f418c0e8446804d4ede946e81200001b061a8b4d89208ad903d01b001a6c4904408bbb73484500002c0808708a00369e9c0079706667addb2ff786f1de6dbc34830, 0x2069c2f000061a88243760a21673405c26b2ff4d04a21c16c53e60124d980def3d280b378b73d0d9fd9a85c0000418f85c0000c35169a094438243760a216c53e6003675c493666df9fd9a89a1282d746a3d26ad2b4a677, 0x6001455376cd60e88de580b19fcf1b35d121200000a01a0040901b061a8b4d69b12443825147090dd82885b14e75c3f859cd01711e85e731cf5cbf85f3e1890d8640ca77c180000202ec328000170c43200002061831000, 0x436173669e01342e8df864d047310101f5b66103016a2927e82d0480006dc7a05a0b40000816f0b8000061280b60001d02558c1408d84acc81400001807c0896300312e164003760600145504807c0882c69f58cd9824000, 0x9193c5ae8d47a060538aa26ba533036f6d412b3fb35174ce73bb4acfad0731680ddc1200000a02601c06812002dd818005090dbc2c85014e1fc2f660730f002d82b09410f9ef6032800f57397e41e17cf8047759ff85baf, 0x6c76c2d207d87b340273de91da7c4f8af18e63b5384ece9cd3aa6677c68cfda2404016c0b82802e003b8e2b0b6003b89540b40000c00507d93c2c0590b200018005036dd8241d73b629c2c64f0a0164240006ec0c00281b, 0x2e18c1007c00a061631ca0940fdb3e630501a4368680500000c003cc7a85b80370500000287a03018c0bb6c03600c1fe7f394ce199676d00d0410000094d8d6301b0000340080f02406c180480f418c0e9350b2ddf4a069, 0x7316eb6273dec06cd1b399d52011dd5c5c3083d58292a580a00001200203c0980d00e0283d015030077c2f6f70fcf7a474bf13e2bc5f8c7083f5cc76a793e3766f8ff24151df39e4243f367d63136328270420460c00007a, 0xcbe4380aaa125a9cd3738b7316fb6273dec06cdcc8bed52e5c023bac3683c1903000003c0381200204c3d0170c60803e0056ee0540c028006579b484a50a8172fe7e2360ef5001fcdfa2d9b676695a7c182a125a9cd34b8b, 0x6e597c876a202e18c1007c6cec3402b7702a0742528505d9fb5011b03e07b37a28061e17b7b87e7bd23a5f89f15e2fc63841fae63b53c9f1bb37c7f920a8ef9cf0fc42fb3eb389b1940982102303c0000780702400409818, 0x727e1550a40e40063af1719da0c00001202603c0087a03197db3e6302be179ef48f13e2bc6053731dabc6f8face1513af74072910aba7704c0033067e23607c0480900019d8be850460000900101e04c068070141e80c028, 0xf1be3eb3a7573ddd1005bf19e024000010240541584d06c00007807026048050010f40632fb67cc60995092d4e6e2dcc3c00560c3627840ba0cb54b923140980001031c0c80000701400407b98e7a651cbf0bd5de7dc277d, 0xf80a1b965f6d2d9c0f6630d208c04e80450d040480001403c038120260043d018050dcb2fb6902e18c1007c6ce07b3182300a0241130d15c0540f86806f9f013036e1e9cdc2380543e7fc2387e7bd23c4f8af1814dc58fd, 0x7c0896336c04c0000487a0300780283e6d806c100000a3b4f5101e00018c3d01701207b69ea24fc1155007cdcbbb0fa9de0120000487a031a6801e5c1980bc69ea2ddb2fdb969c0d20b01be9d0700780007a03018c0b820, 0x360240183a6cc12853e6503c00004b7603193c0f00507c089b601b58c00c0d800012dd82881ecb99eb51003ddda71b781e0001e80c009c9e0834d003d4409b2e0ccd39bb469b7e4e80df4e8090000800187a03002727805, 0x36025bb005040db1b78aacd79608d82800006c04b760400a0100000a193c1400003cb18250200139fd9a81b6ec05c538aa17415413332d24c8f48b646dba8410000ce9a0b3b34104c0000481ecfecd40de62d01bb810000, 0x184700e80002e0740d8000121f40b80002e025bb01e05006c66020cffb4d9aea24fc43950046135b945d676d0d9d1a50090000a00d8096ec05db7e68d39bb48dea2cd69f88737f540118a16e5cea7d5919ded25bb00d800, 0x2060538550f2179cc73df0ae5d0df9f709df7b03ba0fe0cc3204c73e074ca70be40ebcdfbc03c00af57004d9a730bf85de8629860035d24078100d403a0000081b00e0240686b1e208010000028ffc100000180a40f000, 0x8e0a1f10d017d61c14000ed83dc140000120040e81814e1543c85ecb807825094cc00800000f002e639ef8554206053855cb812b69e65d4407b4d81928e2cf3401e0000400c819001db03781e00005c0380d01404c04812, 0xcc59fc140ba1340a4178364b40e7508d63229a680223c3c018030000170341c800020b301b00002059017800020b20148000260340500100a2a80c0a70aa1ff9ef9ff0bd81dd0330c8e5d006ae009b34e63844361cfb92f3, 0x9400f3f8ba134d97310c0ddd9d8100000160680d000012028038170240340080f026060538550fe2983c85e730f0015f3dec065357397e41e17cf804774e0f85aa1709b3419f84efa6783239303a08002a00cc012821803, 0x4e69043d80600005c0481b040014146d3d449f95000614c30014ee56dd9db433340520000481b02e3025f80603029c1000505012b32b650aa26b3e942cfecd378342ce80a4000031980a000017036024030a614e0633001a, 0xd5ce5fc2f9f008e0d08ecdf09114cf6d683a0780000a01e0045a2734d492a39020001d944681e00002403003cc4729636800441e00c80001406c0780103029c2a87f00c08002828095b4f32ea26cba6ca3829cd0db80f019, 0xd440174e02000006c87365d459773de9c394015bde9f03c0000db7500d97f3510e6ca0175101905c0780c80002e0240d80a00e048008056cadd4250a9cc19f96308903e059a281ccec6ad9a01e693a83458b4040e639e994, 0xd379d00e3340100f48ef855429cd34a49b8a0640001b02e004048196dc0180f664094081ba8056e22533406ed380c4b1ea20699a53f089541a51a6029d0d9dc0f82900006c0b9ca052cff3b6e50520000a0f00520004969f, 0x6cb97db701e00a0a03769c28fa893f2a0dcba18fab343bdbb34880807a477c2aa14e69a524dc50100000491bcc19ac250d203c0000901701206c0080f026dd4030196dc07b3204a0400a417660cfcb1b5108903e5799fb42, 0xe7bd23c4f8af18e2c7ef8df1e9d7c939eb7fb3c0880800002e3d82f0000040783c731cf7c2aa14dc2b0160000160a414800d03a09bcf8376993b3137697e230166766860a400028da60780000903600407813032301ba806, 0x240407900c00d630220860943881900006c0b80901403407807024005ba8192363001a808125a880f005cc012801e7fddda0033b34cba06b41676052125a9353d420701e098059c3d39a51708e015082ff3fe11c395f, 0x20180407909e06425660cfcb188d88903e058af33fcdf9d9a9345ce997d2d6a0d16ccc8e81c0be4b539a49716e61e05c5d89e139ef600ba70934ea9724e5fc2804c422481012431484766fa51881d81919e91b25081019, 0xec06502eb40d5ce5f90785f3e011dd383e179dd50b84d9a0cd9a269efa430c519e0c8074d784c3df9a2878b3033dd260008001db010819000031980080000180401900a118146d321da880300002e06c0480702402807813, 0x280481b02e018078016fe43b3e8080f2cd32f81814e154a107f125a6ca3b4f00ad2f3b81fd0e2cd39a410f60640001701404c0381b01e0340300121cdff2f81814e154a107fcfa24b4d94769e0142f008730f033c73d]
private def sub_c_1_10 : List Nat := [0xe00409805011a8b69e7acb92ff7834fd38d2c0fe77676477b837f059c3d39b84700a87cff84e91e27c578bf18e2fc6ecdf1eef90b9f3ae80640000601206dbf80521d97f3e81814e154a10080f2cd00ce68d0d2ff78008, 0xda634f2e11bddad3f4e34bcf407f3bcbfde0c5f32fa1033a759d91d08000fb837fe1e9cd35384700a87cff8470fcf7a4789f15e2fc638b1fbe3766f8ff24ef9cf6cf3e6046ba466ec3dd3ba8745291200d00000c05c07812, 0xcb9bb73d4bfde0d3f4e34b03f9dd96b1708034c01f706fe069cc3c0e7bd80ca05dd5ce5f90785f3e011dd383e16ebd50b84d9a780dfa49158628cf002f726be4ea9e1b4312d081a00005c0300a01e0480980100e014046a2, 0x260040500f731cf757004d9a0a8cf3c00bae5cca70bf3ee10c5785543d0fb03ba2420640c8000160900c8000240040981802b86c0400000c014046a2da634c0ce9d034de40280002405c0501300e03c0080600a023516d3, 0x5643b5169c05ded401e760ea07c21fa10c01e7d46d66ca0695dab40ae07a16fb71493f00d0000296a80f000ee39080d00001e04c00b3b23ae639eeae009b3415785543d805667d45988d3b008032008e20ce18a00800007, 0xf0ae5cca70be40ebcdfe9a1a799038ea204409000010ee60880000515597410317095bb7320210000480381302e0180d80501402400b7e154d39cc760775cf7c2a1ad5c0136699e72e65385f2075e6fdc1f847807810d85d, 0x9ea748d99ba7322f8740ddf36aeca281e924ad007000d361bb3e6a26fb01c07783d90914a200e0000180280101e04dcc73df0aa848ea49676009bf0aa0340841202ed45a6ca3a69b8a0080000a00e00403398e7be7dc277d, 0xf2561b2ef0cba2f00a8300340c93000e0000409901a00001c0501300c03c02801012df855398ec0eeb9ef85435ab8026cd054679e005d72e65385f9f70862b903af37e78150a1b7060ac1204a01d980101474d246c1917d, 0x3398c1181e0000140300921da882502eda79833f11703e05b42a740341e40d0000289e80d00000e04c0501700a0240d812002018013c00bae639eb97329c2f5779f708629c1f85056df9a70aa01c43b5169c05c00c3a843, 0x3c083314bf23608b7867a0400000481b00c00c070020cfa153a0796eacd0046ed17876f2e6f00b008010000d05a073ae766860800000102403c09815731cf757004d9a0abc2aa1ec00ac182401456f80422c01000001b79, 0x154cd33007903a1286b662007a14a38b30040000500700201801398e7be7dc277df0ae5cca70be40ebcdf90ed440680f02003029f314bf045bc33d01a0000280380100c43b51002731cf7cfb84efbe15cb994e17c81d79bf, 0xd37a184efb50f209c0700001401c0b80900c01400b98e7be7dc277df0ae5cca70be40ebcdf81814e2a82ae606fcd2ca104a135a68018d3d45a17da822ce99880f947d142cc070000020140481b0040380d65f1359f40c0a7, 0x536802000001403009cc19f88d81fcb99d3da81e0000140300902e038876a2cf7a274e01903fed418e7403a0000281700c0242502eda79f9a5fb503f9d00d0000120180281701d97c1237e69c12b3d82ed139835101f, 0xe7bab8026cd0540080710ed440680eb4b0100780c0a708606731079d00da00f821cee0080001b01205c00806004038876a2034e639eeae009b341537e69607821879040dd5b468003f9dc44e5a01198810808000040cd821, 0x12005cc3c0e7a6502eeae72fc83c2f9f008e0f85aa1709b34c519e05400bb830d24abab510aad35a6c4910ecbe12934b6469d9833f11b06407f344f5062144221ba35676cfd08e0100080000b0820200000902e00403398, 0x25e101200001c005c002400007400f8c0440000581d003e4810800032007cf81d00003800b8403200001001e1e0380000b0243f40580001001dc380b00001000aa10100000100f4e60100001301401c0900f00c0140d817, 0x77c0880002fd9a0bc0001d003e2c1780004202f678210000ac0582c73c02c0001de7a0b000022004090140290540040478f0560000ef480540000e801f140a400028003e341400003a007c482800009003b8b04800012001, 0x366976c51b45760a0000240049d4180000320880280602e0480081305602f4d04acc046c5510ecbed3b4d89242451d86aeacd005422563cd23292d127af20bc00010018324060000160a41780b0000310182f0000bc11008, 0xcc81c41a811b7e0440000502e06c030090182ab4d10e09597f3067e69c46c17828cd1ed4ac0270f20300001b0320880282400c008180120020ac098280520841510ecbe9c74d04a125a6ca38e5cc0849b201508958ced9c8, 0xd3800fdaa6d0220a044829d0218411b336762780e6760f2d442f80c00006c03009f6a9d03cb752b01241480004808409005036018048aa019a8bb802ed389b408fb5cc19ac2184b0f2dd4ac0490500000902404200418005, 0x3f9f82569ad45dc34e26d02210fd08796cb9740e0ad23aab3780a517803000009036090108060240145500c03f9f82569ad45dc34e26d02210c3cb65cba00c308230380000900500c0841201b012004020aa019a8bb802e, 0x38c5c2b68a03e0a74401c0000480d8060120040982b00a064112740f2cd1ba818e60438061256fdbb45e1db0699a844fb50521277807723a7cc2557407085c0e0000240841200a01206c0280200c0640082b04402c5500c, 0x13c2bf3102300e000081730460000a4570280000901d00c004110190260ac061256fc0603381c047bb731e5ecd412884217d0a4759d9f3ae80700000603a0600637e62e15b3e0230000180481b03a0140c00c6fc9d03cb34, 0xd028c00fcbf4ef971368140000740300100a43b5104ada64233067ed0a058068000240180082203204c1580c24adf88eb3b3e75d0040000320880680b01001c0480a00a0040d82c00c1cc876a241485c0a6a009410c3c820, 0x6681543c85e00e0000480500206c1600621da880e07300e9d1bc8790119884f660046da00380000a01c876a2095b4f3f02903e02000006024004120210380309280701003401e81d0a7412401400e0000080506001810824, 0xcb46c398023cc40dc1c68a00800009009042090010170140380300700a0040269ad45dc069871f6a9b4088181541482ab7e6965083f808ce99880f947d141ec06000021e200400000c06c04802002031bf007cbf9f40c0a7, 0x2b5100a0000134d80a0000140b80700c0240204a0359833f6a214e07c4910ecbedf9a7686f6a274138790080000b8070120100100f0140040d82c00c0174d6a20189d1bc8b44d41e73de806eadb9a581f03d9ddb4089, 0x12d943c85e08609427e7e0ea46c0fe6a04ded40100001800c018000420900680501c028030020020300480f00806c698714db980088181540202f6620f2259ba8080000300266301e00005006025dc00680001401c0d00c, 0x2003e7b01c0000701b010d94040000140243c80e000028040430140000180c00e0780500000405c18803000030038050020280d82c00c020048730059881691b04610db40790040000d80f0040040180501003003806, 0x140ac028cf0080000301f00c00004007019a0003000005dd00100000c04c0700d056008085670040000100f03a004298020000080081202a0380000e0099f00200001c0080300f0200dc070000040600800001c019bf006, 0x100100e00a0c0068010076fc008000060244480300001803803cee00c000040160080680e00c00418010]
private def sub_ch_1 : List Nat := sub_c_1_0 ++ sub_c_1_1 ++ sub_c_1_2 ++ sub_c_1_3 ++ sub_c_1_4 ++ sub_c_1_5 ++ sub_c_1_6 ++ sub_c_1_7 ++ sub_c_1_8 ++ sub_c_1_9 ++ sub_c_1_10
private def subTree_s : CTree := (.node 155 (.leaf 10 10 1023 63 774 84 sub_pt_0 sub_ch_0) (.leaf 11 11 2047 63 3701 94 sub_pt_1 sub_ch_1))
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 946323 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 946323 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 946323 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
