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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (148, true), (162, true), (141, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x7a04b0006e04b0005e04b0003e04b, 0x2a06300043063000230630000b063, 0x1401728b0c02728b0c01728b00062063, 0x1802738b1001b38b1000f38b1406928b, 0x4947101402d48b1402748b1802d38b, 0x5947100055471000514710004d4710, 0x49a7100051671000496710005d4710, 0x49e7100055c710004dc7100051a710, 0x59e7100055e7100051e710004de710, 0x520710004e0710004a0710005de710, 0x5a4710005e0710005a071000560710, 0x568710005e671000526710005e4710, 0x49481000314810002d4810005aa710, 0x5948100055481000514810004d4810, 0x5168100049681000396810005d4810, 0x5d881000558810004d881000498810, 0x49c8100055a8100051a8100049a810, 0x4de8100049e810005dc8100055c810, 0x5de8100059e8100055e8100051e810, 0x56081000520810004e0810004a0810, 0x5e4810005a4810005e0810005a0810, 0x5aa81000568810005e681000526810, 0x516910004969100051491000494910, 0x5189100049891000418910003d8910, 0x49c9100041c910003dc9100051a910, 0x520910004a09100051e9100049e910, 0x5e691000526910005e4910005a4910, 0x498a1000516a1000496a1000568910, 0x5e4a10005a4a10005d8a1000598a10, 0x5aaa1000568a10005e6a1000526a10, 0x5a4b100049cb100051ab100049ab10, 0x51ec1000568b1000526b10005e4b10, 0x4a0c10005dec100059ec100055ec10, 0x568c10005a0c1000560c10004e0c10, 0x5ded100051ed100049ed10005aac10, 0x5a4d10005a0d1000560d10004a0d10, 0x51ee10004dee100049ee1000526d10, 0x4a0e10005dee100059ee100055ee10, 0x5e6e10005a0e1000560e10004e0e10, 0x5e6f1000526f10005e4f10005a4f10, 0x5e5010005a5010005aaf1000568f10, 0x5ab01000569010005e701000527010, 0x2d4618005eb31000569310005ed210, 0x59461800514618004d461800454618, 0x458618005d661800516618005d4618, 0x45e6180045c618004da6180045a618, 0x526618004606180059e6180055e618, 0x5ea618005aa618005e661800566618, 0x4d481800454818002d4818005ec618, 0x356818005d48180059481800554818, 0x5968180055681800516818004d6818, 0x4da8180045a81800458818005d6818, 0x45e8180045c8180059a8180051a818, 0x460818005de8180059e818004de818, 0x568818005e681800566818005e4818, 0x2d4918005ec818005ea818005aa818, 0x5949180055491800514918004d4918, 0x4d89180051691800396918005d4918, 0x4dc918003da918005d891800558918, 0x55e9180051e918004de9180055c918, 0x520918004e0918005de9180059e918, 0x5e4918005a4918005a091800560918, 0x5aa91800568918005e691800526918, 0x596a1800556a1800516a18004d6a18, 0x526a18005d8a1800458a18005d6a18, 0x59ab180051ab18005eca1800566a18, 0x4dec180045ec18005aab18005e6b18, 0x51ed18004ded180045ed1800460c18, 0x4e0d1800460d180059ed180055ed18, 0x566f1800460e180045ee1800520d18, 0x567018005ecf18005aaf18005e6f18, 0x569318005ed018005ab018005e7018, 0x454520002d4520005ed518005eb318, 0x5d4520005945200051452000494520, 0x458520005565200051652000496520, 0x59a5200051a5200049a5200045a520, 0x49e5200045e5200045c520005da520, 0x5a4520004605200059e520004de520, 0x5e65200056652000526520005e4520, 0x5ec520005ea520005aa52000568520, 0x594720005147200049472000454720, 0x4587200051672000496720005d4720, 0x45c7200051a7200049a7200045a720, 0x51e720004de7200049e7200045e720, 0x5a472000460720005de7200059e720, 0x568720005e672000566720005e4720, 0x494920005ec720005ea720005aa720, 0x5949200055492000514920004d4920, 0x5989200051692000496920005d4920, 0x5da9200051a9200049a920005d8920, 0x55c9200051c920004dc9200049c920, 0x55e9200051e920004de9200049e920, 0x4e0920004a0920005de9200059e920, 0x5e0920005a09200056092000520920, 0x5e692000526920005e4920005a4920, 0x4d6a2000496a20005aa92000568920, 0x5d6a2000596a2000556a2000516a20, 0x49ab20005eca2000566a2000458a20, 0x49cb200055ab200051ab20004dab20, 0x5a4b200059cb200051cb20004dcb20, 0x45ed20005ecc2000460c200045ec20, 0x59ed200051ed20004ded200049ed20, 0x4e0d20004a0d2000460d20005ded20, 0x5a4d20005a0d2000560d2000520d20, 0x49ee200045ee20005ecd2000566d20, 0x566e2000460e20005dee200051ee20, 0x5ecf2000566f2000526f20005e4f20, 0x569320005ed220005ed02000567020, 0x49462800454628005ed520005eb320, 0x45a628004586280049662800514628, 0x4606280045e6280045c6280049a628, 0x56662800526628005e4628005a4628, 0x2d4828005ea62800568628005e6628, 0x594828005148280049482800454828, 0x5568280051682800496828005d4828, 0x49a8280045a82800458828005d6828, 0x45e8280045c8280055a8280051a828, 0x5de8280051e828004de8280049e828, 0x526828005e4828005a482800460828, 0x5ea828005aa828005e682800566828, 0x5d6a2800516a2800496a28005ec828, 0x526a28005e4a28005a4a2800458a28, 0x51ab280049ab28005eaa2800568a28, 0x5a4b280055cb280051cb280049cb28, 0x45ec2800568b2800526b28005e4b28, 0x51ed280045ed28005eac2800460c28, 0x526d28005a4d28004a0d2800460d28, 0x460e280045ee28005ead2800568d28, 0x5a4f28005eae28005e4e28005a4e28, 0x5eaf2800568f2800526f28005e4f28, 0x56902800527028005e5028005a5028, 0x5eb32800569328005ed228005eb028, 0x5147300049473000454730005ed528, 0x516730004967300059473000554730, 0x51a7300049a7300045a73000458730, 0x55e7300049e7300045e7300045c730, 0x5e4730005a473000460730005de730, 0x568730005e67300056673000526730, 0x516a3000496a30005ec730005ea730, 0x526a30005e4a30005a4a3000458a30, 0x51ab300049ab30005eaa3000568a30, 0x5e4b30005a4b300051cb300049cb30, 0x460c300045ec3000568b3000526b30, 0x51ed30004ded300049ed300045ed30, 0x520d30004a0d3000460d300059ed30, 0x568d3000526d30005e4d30005a4d30, 0x5e4e30005a4e3000460e300045ee30, 0x5a4f30005eae30005e6e3000526e30, 0x5eaf3000568f3000526f30005e4f30, 0x56903000527030005e5030005a5030, 0x5eb33000569330005ed230005eb030, 0x516a38004d6a3800496a38005ed530, 0x458a38005d6a3800596a3800556a38, 0x4dab380049ab38005eca3800498a38, 0x4dcb380049cb380055ab380051ab38, 0x45ed3800460c380045ec380051cb38, 0x4a0d3800460d38004ded380049ed38, 0x49ee380045ee3800520d38004e0d38, 0x567038005ecf3800566f3800460e38, 0x5eb33800569338005ed238005ed038, 0x516a40004d6a4000496a40005ed538, 0x458a40005d6a4000596a4000556a40, 0x51ab400049ab40005eca40005d8a40, 0x460c400045ec40004dcb400049cb40, 0x51ed40004ded400049ed400045ed40, 0x4a0d4000460d40005ded400059ed40, 0x45ee40005a0d4000520d40004e0d40, 0x5ed040005ecf4000460e400049ee40, 0x5ed540005eb34000569340005ed240, 0x5d8a4800598a4800516a4800496a48, 0x5e6a4800526a48005e4a48005a4a48, 0x51ab480049ab48005aaa4800568a48, 0x5e4b48005a4b480051cb480049cb48, 0x55ec48004dec4800568b4800526b48, 0x560c48004e0c48004a0c48005dec48, 0x568c48005e6c48005e0c48005a0c48, 0x4a0d48005ded480051ed48005aac48, 0x5a4d48005a0d4800560d4800520d48, 0x55ee48004dee4800526d48005e4d48, 0x4e0e48004a0e48005dee480059ee48, 0x526e48005e4e48005a0e4800560e48, 0x5e4f48005a4f48005aae48005e6e48, 0x5aaf4800568f48005e6f4800526f48, 0x5e704800527048005e5048005a5048, 0x569348005ed248005ab04800569048, 0x526b50005e4b50005a4b50005ed548, 0x5e4c50005aab5000568b50005e6b50, 0x5ecc50005aac5000568c5000566c50, 0x5ed550005eb35000569350005ed250, 0x5e6d5800526d58005e4d58005a4d58, 0x5e4e58005a4e58005aad5800568d58, 0x5aae5800568e58005e6e5800526e58, 0x568f60005e6f6000569358005ed258, 0x5e5060005ecf60005eaf60005aaf60, 0x5ed060005eb060005ab060005e7060, 0x5e6f6800526f68005e4f68005a4f68, 0x5a5068005eaf68005aaf6800568f68, 0x5e70680056706800527068005e5068, 0x5ed068005eb068005ab06800569068, 0x5a4f70005ed56800569368005ed268, 0x5e6f7000566f7000526f70005e4f70, 0x5ecf70005eaf70005aaf7000568f70, 0x5e707000567070005e5070005a5070, 0x569370005ed270005eb07000569070, 0x569378005ed278005ed570005eb370, 0x569380005ed280005ed578005eb378, 0xa90620109906201005ed580005eb380, 0xa946201099462010b9062010b106201, 0xa988201099882010b9462010b146201, 0xa4a220109ca22010b9882010b188201, 0xbd222010b5222010b4e22010aca2201, 0xb5083010ac883010a48830109c88301, 0x9c8a3010a1ca301091ca3010bd08301, 0xbd0a3010b50a3010ac8a3010a48a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x9a0c4010920c4010bd0e3010b50e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd0c4010b50c4010a48c40109c8c401, 0xb4d04010ac904010a49040109c90401, 0xaa4e50109a4e5010bd104010b510401, 0xbd0e5010b50e5010ba4e5010b24e501, 0xba506010b2506010aa5060109a50601, 0xb5106010ac906010a49060109c90601, 0xb2507010aa5070109a507010bd10601, 0xac907010a49070109c907010ba50701, 0xb4d28010bd107010b5107010b4d0701, 0xb4e29010aca29010a4a290109ca2901, 0x728831106a883110bd229010b522901, 0x7ac8311062c83110828831107a88311, 0x728a31106a8a311083c8311082c8311, 0x7aca311062ca3110828a31107a8a311, 0x9bd4311083ca31106b0a311082ca311, 0xabd631109bd63110ac143110abd4311, 0x9c1e3110ab983110bc163110ac16311, 0x728c41106a8c4110bc1e3110b41e311, 0x7acc411062cc4110828c41107a8c411, 0x83cc4110734c41106b0c411082cc411, 0xbb544110b354411073544110b40c411, 0xb3d44110abd441109bd4411083d4411, 0xb4144110ac1441109c144110bbd4411, 0xbb164110b3164110ab164110bc14411, 0xbbd64110abd641109bd6411083d6411, 0xbc164110b4164110ac1641109c16411, 0xbb9a4110ab9a4110bb584110b358411, 0x73545110bc1e4110b41e4110ac1e411, 0xbb545110b3545110ab5451109b54511, 0xabd451109bd4511083d45110b394511, 0xac1451109c145110bbd45110b3d4511, 0x83d65110ab165110bc145110b414511, 0xbbd65110b3d65110abd651109bd6511, 0xbc165110b4165110ac1651109c16511, 0xbc1e5110b41e5110ac1e51109c1e511, 0xb3546110ab5461109b5461107354611, 0x83d46110b39461109b946110bb54611, 0xbbd46110b3d46110abd461109bd4611, 0xbc146110b4146110ac1461109c14611, 0xb3d66110abd661109bd6611083d6611, 0xb4166110ac1661109c166110bbd6611, 0xac1e61109c1e6110ab9a6110bc16611, 0x9b54419073544190bc1e6110b41e611, 0xa39441909b94419093944190bb54419, 0x83d44190bb944190b3944190ab94419, 0xb3d44190abd441909bd4419093d4419, 0xbc144190b414419094144190bbd4419, 0x83d64190bb164190b3164190ab16419, 0x9c164190bbd64190b3d641909bd6419, 0xb358419073584190bc164190b416419, 0xb41e4190a41e4190941e41909398419, 0x7a8e5190728e51906a8e5190bc1e419, 0x82ce51907ace519062ce5190828e519, 0x83ce5190734e5190730e51906b0e519, 0xab9451909b945190939451907354519, 0xabd451909bd4519093d4519083d4519, 0xa41451909c14519094145190b3d4519, 0xab165190bc145190b4145190ac14519, 0x9c165190abd651909bd6519083d6519, 0xab98519073585190bc165190ac16519, 0x73547190bc1e5190a41e5190941e519, 0x83d47190bb947190ab9471909394719, 0xbbd47190abd471909bd4719093d4719, 0xbc147190b4147190ac1471909414719, 0xabd6719083d67190bb167190ab16719, 0xbc167190ac167190bbd67190b3d6719, 0xb41e7190941e7190a39a71907358719, 0x829062107a906210729062106a90621, 0x6b10621082d062107ad0621062d0621, 0x7354621083d06210735062107310621, 0xbb546210b3546210ab5462109b54621, 0x83d46210bb946210ab9462109b94621, 0xbbd46210b3d46210abd462109bd4621, 0xbc146210b4146210ac1462109c14621, 0xbb166210b3166210ab1662109b16621, 0xb3d66210abd662109bd6621083d6621, 0xb4166210ac1662109c166210bbd6621, 0xbb586210b358621073586210bc16621, 0x9c1e6210bb9a6210bb986210ab98621, 0xab54821073548210bc1e6210b41e621, 0x83d48210ab9482109b948210bb54821, 0x9c148210bbd48210abd482109bd4821, 0xab168210bc148210b4148210ac14821, 0xabd682109bd6821083d68210bb16821, 0xbc168210b4168210ac168210bbd6821, 0xa41e82109c1e8210b39882107358821, 0xbd208210b51e8210b41e8210ac1e821, 0x829272907a927290729272906a92729, 0x6b12729082d272907ad2729062d2729, 0x9b5472907354729083d272907352729, 0x9b947290bb547290b3547290ab54729, 0x83d47290bb947290b3947290ab94729, 0xbbd47290b3d47290abd472909bd4729, 0xbc147290b4147290ac1472909c14729, 0xbb167290b3167290ab1672909b16729, 0xb3d67290abd672909bd6729083d6729, 0xb4167290ac1672909c167290bbd6729, 0xb3587290ab58729073587290bc16729, 0xac1e72909c1e7290bb9a7290bb98729, 0x9b54929073549290bc1e7290b41e729, 0x9b949290bb549290b3549290ab54929, 0xabd492909bd4929083d49290bb94929, 0xac1492909c149290bbd49290b3d4929, 0x83d69290bb169290bc149290b414929, 0xbbd69290b3d69290abd692909bd6929, 0xbc169290b4169290ac1692909c16929, 0xbb589290b3589290ab5892907358929, 0x9c1e9290bb9a9290ab9a9290b398929, 0x729283106a928310b41e9290ac1e929, 0x7ad2831062d28310829283107a92831, 0x83d28310735283106b12831082d2831, 0x9b948310b35483109b5483107354831, 0x9bd4831083d48310b3948310ab94831, 0x9c148310bbd48310b3d48310abd4831, 0xab168310bc148310b4148310ac14831, 0xabd683109bd6831083d68310bb16831, 0xb4168310ac1683109c168310bbd6831, 0xbb588310b358831073588310bc16831, 0xa41e83109c1e8310941e8310b398831, 0x73549310b5208310bc1e8310b41e831, 0xbb549310b3549310ab5493109b54931, 0x9bd4931083d49310bb949310b394931, 0x9c149310bbd49310b3d49310abd4931, 0xbb169310bc149310b4149310ac14931, 0xb3d69310abd693109bd6931083d6931, 0xb4169310ac1693109c169310bbd6931, 0x9c1e9310bb9a9310ab9a9310bc16931, 0x6a928390bc1e9310b41e9310ac1e931, 0x62d28390829283907a9283907292839, 0x735283907312839082d283907ad2839, 0xab5483909b5483907354839083d2839, 0xab948390a39483909b948390bb54839, 0xabd483909bd4839083d48390bb94839, 0xa41483909c148390bbd48390b3d4839, 0x9b168390bc148390b4148390ac14839, 0x83d68390bb168390b3168390ab16839, 0xbbd68390b3d68390abd683909bd6839, 0xbc168390b4168390ac1683909c16839, 0x9c1e8390bb988390ab9883907358839, 0xbc1e8390b41e8390ac1e8390a41e839, 0xb3949390b35493909b5493907354939, 0xb3d49390abd493909bd4939083d4939, 0xbc149390b4149390ac1493909c14939, 0xbbd693909bd6939083d69390b316939, 0xbc169390b4169390ac1693909c16939, 0x73549410bc1e9390b41e9390b358939, 0x83d49410bb9494109b949410b354941, 0xac149410bbd49410abd494109bd4941, 0xac169410b3d694109bd69410bb16941, 0xb358941073589410bc169410b416941, 0x421820bc1e9410b41e9410bb9a941, 0x621820005a182000521820004a182, 0x5c182000541820004c1820006a182, 0x542020004c2020006d18200064982, 0x6d2020006520200064a020005c202, 0x5b282000532820004b28200043282, 0x542820004c2820006b28200063282, 0x6d2820006528200064a820005c282, 0x64b020005c302000543020004c302, 0x543820004c3820006d30200065302, 0x6d3820006538200064b820005c382, 0x6b28a0006328a0005b28a0004b28a, 0x6ba8a00063a8a0005ba8a0004ba8a, 0x64b8a0005c38a0005438a0004c38a, 0x4a192000421920006d38a0006538a, 0x4c2120006a192000621920005a192, 0x4c21a000652120005c21200054212, 0x6521a00064a1a0005c21a0005421a, 0x5c39a0005439a0004c39a0006d21a, 0x4c32a0006d39a0006539a00064b9a, 0x6532a00064b2a0005c32a0005432a, 0x5c3aa000543aa0004c3aa0006d32a, 0x40006d3aa000653aa00064baa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xbc000000ac000000a400000094, 0xf4000000e4000000cc000000c4, 0xe2400000e0c00000df400000de4, 0xe7c00000e6c00000e5c00000e3c, 0xef400000e9400000e8c00000e84, 0xf4c00000f3400000f1c00000f04, 0xfac00000f9c00000f7c00000f64, 0xfdc00000fd400000fcc00000fbc, 0x101400000ffc00000ff400000fec, 0x103c000010340000102c00001024, 0x105c000010540000104c00001044, 0x107c000010740000106c00001064, 0x10bc000010ac0000109400001084, 0x11240000110c000010e4000010d4, 0x1154000011440000113c00001134, 0x176c00001764000011640000115c, 0x17a4000017940000178400001774, 0xee0000015d000017c4000017b4, 0x4a5000003fe0000023d0000031d, 0x46e00000515]
private def sub_c_0_0 : List Nat := [0xd2054e740019a1a3b486922a9a4000ce59cc006686959c8006707179c4002e55c8e2c0066b71ae3971ae50019ad71ae5716b8c0066f7159c000668712d29a386971400335b8a712e240066b712e2d723890019adc666f, 0x187334e67c598700061bc3187315e1c00187334e67c558700066bcd18a70e000c339a70f61b0019ab0d619c3b8640066ac358670e6190019ab0ce1bc3400333e18c3386b0c800ccf8630ce1900199f0c6180019cf3a675, 0x68cd902a677000d202a02d7039d800668cd6d2da538c71a1af17000c558af16380c5a001a402cc58001a4053c56001c4b480d38a80061e6a58a40061dc618780034871387317e1d0018733466bc5d8700061cc3186f16e1c, 0xcd79a1a638e6a58805f1216ea36dc0e78cf200335b8c714d6d14a806dedfb3c6780002a82ab3c680568eeb6e6ec5f73c000c32d099f1be27389711624c40001a2b3d18387c0061bcd38671061900186f34e19c3f86400348, 0x6808409db42c3e5e710b4dcf80033466b712e31c534c154d2434ae3cf39e85f1216eacf1a00db276e05123652f2d159e8c1cf6001a133e278705b01de702890aab65cf400335e68c38e25c638a6982a9a4e2fcf38c33c800, 0x6938bf1802e6b4d49c725a37cd15b92802ae0bdadb3e1f630091370688d049f67d0019af34389c32d31c50aa6921a70f979c42b8dc706bcf79f1a68c06885f8d91b06ecd386e0de6dd9f000668713865c534c154d2434b3c, 0xc499f33f3727039fdaa62537d9f0000be1b6dd73f8007139a335ae371cd31c506bcf8dbc553490d387cbca276ea1573f67924236d1233c6ca6c8d836ecfc0030ce21c45891aa34dc4a8933ee7e0019af34389c38d2da50aa, 0x5c79eb3e67a0019cb4068105cdbf410005ca1af40800cd0d2f40000cfe3dc7b800690e247b8f70001a47b97967a3dc00619c439fc0062dc5cb8f3b33ecef9f33f000cd79a1c4e19698b8dc538e0d62a9a4869c3e5e710e22, 0x6882f74480017c9719f344365a200037870289f43800cf8d791215544e55db2e86000d50903566784ff42800c5b8b971e76ce5a0055681d040b9bf67aceede0ef3426e43646d95569ba0c9127e6b9a10003406784ef41800, 0x6e5a2c00629c5b8b87bb545c79db39680d02dbc55684d0ba19bc2a1d14d786d921d12cf0d8e860018b740672d089f8abb86d1215745000cd0b95a4389c32d81a534bc5c1ac552e36fda1d508546d85e710b4dd119dcd934f, 0xd17a3400629c5b8b971e76cfda19a168ccf9a1800629c5b8b971b78cef9cb40681d16dbf3b3426e4364abb54d1236f46000d098b7172e3ceda033967aceede150e8b0aa779c33724fda2c0062e5c79cb40681d12df8ab93c, 0x501a500068ed278ab15a2ad26001bbb804548a80068dce5a03176811efa3d9ee1fc41a433b381d220bc7e3596fda486d693000dd9bfa29d2400335b8e7039e348800690153480007125e747800d1adc9c09dbd1c00314e86, 0xc54dc9bc38ed2ad64d7a8067ad6c9169600186734389c38d2da50aa6938bf18352c4589312b4d6b39f5bc0543b6d19b9157d2a00335e68713871a5b4a154d2717e306a58b971b8e0d676db96940a8d09c70001b6485bf35b, 0xd1da4f3bb7827255748696685a400061ed2d9bf17698d325f07d34dd2c001c497ad320031562b7018b30f352ce8d1b37e97d02e2dbc1db684dc940b5b6ffa634c000cd6e29c61211bccedbc17cd300033434cd2e0030f2e3, 0xd339bf17697cef9f99f38bd278af408fa182975c033f676ddb4d69b1bcdb82b8dc688d40ac80a6e002800618cd402805000c3da0dad831d360017297bd34001c4b480d214dbbe930019adc4e685c6e303506c68e1b00068d, 0xc7c56400159c7b8d0003487123071e1590003073466bc76304000c1ccf86f1d0c100030734e18c72304000c1c359ab1c0c10003070d66ac6e304000c1cd38631b0c100186f338c1c6a3040066bcd18d060800d1ba417186c, 0xc518b313371422d585e8da6ed89c00626c4f8980063469cd6b1c6391b58e8003846d65631c800c33885adb4f2b18e000619c45888002e51f38dc0067468c02b4ce342b2de31ae360018ab1fe2c2aadc5c03723c38d400159, 0x2aadc5b91e12f4001bb37f44da40006342b38ab37e74d2fa059de37686e2c6daa3684dd85ee3b2738fdab62c422dc71d800c6988b1d36bc498a09fe266ad8ec00634c559bf3a697d02cef1bb43717a647d6226d2d0b1263a, 0x69cd409de3f2a8dc1ae35d4fe55000673d37a7000636cff9d1a362acded7dc169a362d39b563bd360031a34f6d63731d800ce8d1b13b78c76da4bd3820019ad72b896901a5c62e4152d19b017a35ede1b62a40a7a41c102c, 0xd2fa05a1b3b17cd08e0b8b4b8ddb3fe20c53a1b163696e2e006d1df6ada78006342b38ab37e9ace9a5f40b8bc44d39afb6ac498dd2d33f6ef8ecd893b67cdc0aa1566ecd64606286ad89b4e800548161b76832443006e344, 0xc5da6b4fe2dd45a8c0061ed1b889a7624c4ba83509be4b4dcb49e72d01a574092071d9e3510005cb9e33c0006f1a61c7695d4200346e22c4989571e6fc5d8df49b4d4b45f33bea0001a6f4fe9f001a774f69f0018ab37e74, 0xd4e6c4bf6a8d53aa8ab6a7001a903567405b9c9c0e810acdfb550006900b416800712d203506a000dfdb81e0d52001a333ecf9aa0003446d697151b75d4e00352b5fd4c0034680ac4b9ff11624d4a00340697ce9a900066f, 0x6b39e5a4800cd79a1c4e1c718e2855b49c5f8c3190690a815b19b5f6fcda73e8ab001a9351ae36f0e2b40e2acff88b12629d23894df67d6b2dbc90920d56d609d6ac0019fda76ab001a93536a37142ab40ae3449a39b9381, 0x1a9171b817142ab4797e6d6cf06f0fb6bdab4002e51f63ec006a4c38e2855681cfed11b5aa4546dd5bf25bc5edf1ad63bc60001c562a05da0317800c54b8f4ab8ec38003526a3715a07152e3d4d9fd2d345d4fab33e8ab, 0xd5e00352349d46e2855681c54b8f5367fc53a87579bd683ac0d836ad56155bf1566b6e106e384000cf1a20bfd60003526a35c6d2750b78715a0715345c606c0d8b6ad50da02ab756fc894ab02fd5dabc002e36e5aa756eae, 0xc58dfdb837170077f59000d49a9b3fe22c48e1351ae3692de33f628c4ce28556813606c4ab36ad57aa1b405505add5b90bcd52d507de83d620033f68ed14a873f000d48e1351ae3692de1c5681d54dbdbf6a8d16a8cd8b6b, 0xd51ab8006a4c53ac9c50aa5c7a371a6b36e455416b5f684891bc0de362d35b48db1bc0019e36b1bc37800629d658ab46e34d66dc1ab0fc67ad04a06b3001a91c50aac54b8c9fa11678d11a09c31f8de354eb30019bf1738b, 0xc3d8cb58800c3b8cb19000ce4cef1b349d5e00351ae3c54d25bc384d5f9fb58eb3d5cd15a4800d48e1351ae3692de1c50aac559fb58eaed60cf759800d48e2855344d4da073fe22c498a31336b546dd5bf226c5e37b5702f, 0x718b91b89df6e0d01401226b81600033b6862fb5c800d27a952d6b8000e25a466b5ca1a41638c700b9152376d6e001c0b723c3ad80063fc559bcbe155c6ae075a800d63ad35a000ce78b75a000d63acf588000158cf59800, 0xc7f90320e2ac58e01b8e6fd35a5f40b8b67e160aa37f6ec97060379d06d5808830420dd0ef800cd586c08811000d202c0580019adc48c1c78e35c62e4c5da4915053c7b8f82c27e5038fdadb4e6d43702c000cd78b82c38d, 0x158cf1b6342b38cb5aeb2c58cf9b8b801f5ad914a24d6ea0140800d718d0acb5fc7ea034c955702a00006b8c559bf3a697d02cfb5ce9a3bedb940000c559bdc5e7467c77c7d0be6f236d51381d2477c0067467da771a159, 0xc54cf5a2eb06dae18d817d2b1af9bfaa3d7e003156896d8da747ebe000b94be97d000e27173452f25e4006a4155af4006a40abaf0003496d3aec0068bcfcdbf5d0006f0e051263e001a9340aa2000e2b37e9ace59d31beab, 0x6d66cb5d000714a887bae3d7815951ea8d81b046db423bcdbf6167ed80001c56bdc54da9b597d364dd9a293f17ed0361000692d376080071415b546bcd7a3df152e3d1e5e4aaa236e5afc9c9de1bfa0b42b5ed80001c56bd, 0x6eada52e179d1e969b637b5499e80062e5c6dc87be72d7baa33e620c539eb416856bd9e80062ace9ae34f66fc685655163fd738b19f371701a675b6c3001aeb1769fc5bb080038a5458a971ea6c7daeb5dec00aca8d9eea8, 0xd89b1b480005c6dcb476a92acdb1b4e8fd8c003523490158d0ace3f2aa0b59f6a868d9bf40e9a50216362800d48e2b1568f1545e59eeb0d880031566f545b080569bce99eb5c95567db0c006c3ce58b9512e3703a3b3d056, 0xd92001c56bd6886c8d8ae36803f1bb3701ba569b63815463740013f2aadcb64000d85b0f3962e544b8f47ec4d50cf416eaa7039eb178566ebafb630df2fad79b40bcd8e001c52e3d0fa402b6c6000b8f43e90549af9a4ec5, 0xc4788c0061dc458c40067fc3bacf0e800c3d8770e800c3b8c70e800ce1b2b65800716a8b1be725039d34de36d31b1da36a2cfe3e9ad3422b04fdb86ca001b0f63e2ed93b1c0062ad75a3d9e979d88e2b5eae3d90d006e8bf, 0x602e200066ebe37caf9b026960030ce685cad21b4b60c42d3749b4a6978b9a286b154b8dbf6870a9a233b9b269ed105e854000d21c4e89ceea842a1db0d2e01c436c68456cd78d96e4d347d1af0018c711e23001a9b52e34, 0xc1668924800cd99b70c61a34664524a3b3288f64d23b001863369a3c240030c66c3237d80061acda926fa800c359b11ddf400184f096146697cc0023946f7c6f9000cdd7d2f88006968dd1b8007108e51c800cdcd2efadf6, 0xc9592000645c9392400642c8791000643c8990c0034b6901f03e000696c0580800710bdd7b800710628c5000cd5868dde3100199f0d0b8c280033700500a0011de12bed7d6fa6139349030560748b84c0024932f84c0060a, 0x8f3b340061bcda0254f64200186f36009520a400066ec840240480062ac201ed31a78a2f66000696a2d458006900f41e8005f6caae25fab8b7ed78688000d2d7dafb0017cf22647c1b9218b649c9400325e0cc9200324e48, 0x4f3b4769477adca2f69800c359a70c2122831d369000c359a404a22da200334e6d0129e53c800c379b1446d00019a804e69c304dca98b8d9e00334e1acce8785c43c17000333e6d01245c8b800ccf86f368d3d9c00148642, 0xbe2c043e5ec75f9298aa0ad11b3369c2d21bb53678b8883b476aed6d980030d61bcd46cce2a9edac00004e6dc371d23929e53c0030c66a249b5400667cd840b6a000ccf9b00490d21a002fa5f5d9b8c7671178f3b3c5c6d0, 0x5cdb4c0061acd28790f000c359a40981300185b0aa52d98002f967468c942f9df4beb7db0923bc27b324d241c1382923a410017cd1d805c257dafadf4c298c73a3463599ff1562b7018b1a9198493824a598a63cbdd23e08, 0x8e82b76c000cd0e25a40a96841a429b8069997f6982a7240581a059869598f39728c1180002e52bc578005662e5b5ebd3373cf91723c34c902b724d1a5c1b6000667c342b456800697b5f6b800bad7b173ed7000d2eeadeb, 0x186a0a1a5844c1b68003884c09800034b504a080066ac34024de6d9001b4f1562b70056c156d806871861b9286979f6c000cd3860a214328379ef3800ccf86c618c3000d201a034001b4769e5fce8d0b1566fda5b60af460, 0xcdb86f33b485ca88b108690a6e0016352152d31c6460bc7b5a20c343b3b49444791a70482239002c0601b801bb60115616f9fa110005e5bc778c005e4bcabcaf28008795db6ced2db60036c43cdb3b6b69576db00032f9c6, 0xc559bcaf181acd594b90ecaf5340c3a00bab7c41507c46eec476000710ba100000710604c0800cd59b404a003ea0033566c0127d469800cd39b004a6f15200366edbda3b4822434daa1a40066bcd0e270ce1acd20273566c, 0xe203786f000b956fa6f000d21c486547e0036623b43c88ab30e1aee9491fdd8c0c8f9110004f22a4ade2acde34cfac3ad9c3b1115661c2586bbd72af55d5920ec0005bcb95dcbb661d110005ca5bcb7800d9db453c95b, 0x243b332263143d8511d805be97d6fb612d9bb3f6c013ce8d09c58bd6880c5b82106ec6f4ade97d03b6f68ed20d22b76a474daa3b11115e30359a8d16f2e55e8c3dd5054e7d1fdd166f846f626f6037c51ca00762f7c37869, 0x7108610c00071051ca3800696a34e2800d988ec02e12bed7d6fa61443d8c71566fc6f9ff15b80c58d69a749a0d3b40760c38f30d3675e781e2db0360948a1a40066ac3671476000cff8ab37e3769d8adc062c6a4d68d934f, 0xc559bdc5b762438adc062c6a46f71bb5a69d9d34becfdb01a4226dbda2924cb98a4440a0156100880023bbb1076888003486960ec1d800d9b8ab15b802b79ff680ec1871e61a441d9d79f6cc12088716c21474311dc22000, 0xbe23cd8087c9df0259a953150a2146800c8b8394400069028ca9800c319a40495326e0030c66a0124dc5d8009350ac5b606c129145b000ccf868048bb0d2003665f4beb7db096cd4760170a21ec63912f91b2cfed3c5eb44, 0x716ddb3fb4f701b4eeadebc20d31808a70d02124bdbe85a32cb91c58d51e5316d0aed18000348108210002e50d01a000645ba2d3000674d2e0a0156105d00033a3464921a5bc62acde2ec9b99dc206b8cfd94c125c97bcca, 0x6fb7cb15b80c6f8b1ad013242d0818b70420de0adb4ed9991318a1ec297d2fadf6c248ec02ecd0881a486917c262d924a8d31518022000d9a88a3be2ac56e033a6975d1180a9b4c505b4abb460001b363b83b75e889a266f, 0xcd8a3d20800da3b661e0693460031566f7179ff3a346364d3c5eb76d2ed102bb7d242d0b1be2b7018b1ad34e483b30225f4bea64422000c319b336e1b34664547a9c8f26440062acdee2f3fe7468c6c9a78bd6eda5da2057, 0x1b0360001b34242b61a49700186b34a124240033561a3666cc00618cd8614c2800c319b0049923240030360863c91c00247c0d82522a45000a3520df5be88f54e53a8c00030da915380030d23d47a0030de6d538a340061b, 0x8ef4e4c7b0cbf4c300067f5eb7c6f5ab56290bb238691b19228ee491e7794002e5710ad55a800696bd57a800c319b4049a734e0023ccef9de000c95f2cfe014c2c978e430e0cc185041a46c2458ef1f0c54ef00199f0d809, 0x69e2f5bb69768815dbedf2c6ed3922d3a48ea2d494ef34f79704af7be2c0698b0cda6d314c606618001bc477a7258d6f51dc0c001c4ade5bc00172b882c658c0007c60269f3fe746190b99b9534ab0258600060269c348d8, 0x18633566c2584b0002e5594b280060748e9169d28bbe59ff1bb4e5eb7ad8a6459df794d3e08000740e96083a4002fadf4c2887b18e44482a363030c6180018660761800305607c16c77038003478ab37b8bcff9d1a31b2, 0xbe17c002e50c0180003788eb4c4a3963ad36228dab93a60033561bcda74cc9800c0e91523df2cdee2f3f9b269e2f5bb37837b8dda753a3a4a2f04609594bdef8b01a625963a9472c75a6c451b5725940012c2ca64e87965, 0x6f18ab37e37cff8adc062c6b4d3b3a346d2ec79652f7be2c043e1d35167163c51e296629d78600bf7f56a5fc1d0afe16d3c2985ac98cc91d00017296b2d60030c669cda530a6000716cc16a55e5a800172ad45a8001a4389, 0xc6ed3b3a0e8c12c74482f5be37ad5ab14c8b91da6648cbf925005c12d6aaaa21679351e0d3a8bbca3a0002e52ce59c00059262fd555000690e242c859000b55685c5a3a4c54151a2d6001c4aaa262001a4090120000c9ece, 0x68c6c9a78bd6eda5da20576fb81d2280592e68ef962b7000c5b81216858df1635a6a456da7165c85b38c98e8258520c91858e830e0c10d8749e4a66da8f9048c51c59643a000618cd39b0a414800190b03a476f19ff1566f, 0x966cc000388604c080038803606c00290da05946767f076a2e90ece39c716bb5e7da51c4d398a85aebc1ead400064f6716b19c2a53cc3a39c0033561bcd8738b5800ccf86f360ce19c000c91858e85940062acdee2f3fe74, 0x1d0a43682d466143c9bb4c8e91df2f9811d000368290c6287b0a497346d102bb7d6f0cc09bc748ef818b1984a3b4bd6f50f0018c50f61434725d486d02cb7d6fa3446c15dac26d203651d301a775f2681f99d91d74d81252, 0xc3633eaf000cd202539a73000648d399a9354f000618012668cd0006c18ab37e74d2fa059d97a6d215315b6ccfee031635235e1118663143d850d1df5be9911c5b46364d3c5eb7668815dbedf2c6ed69a7005c0f25d23a45, 0xc319ab369322640023cc9ad9c64c96ccb877b549455ebc77a2b89b42bc5a28b9680018633512d25a0031562b701b54945e3bd1b4cc082a4458200016b19c2a53c9374e673a545e7add57ac4439bca0033561b39f62000667, 0x2a60a9a66dac14001a262acdee2dbb01806f75622c8a23d114001a3bcf822f1ed51870d304000cbea08c0c77c100029e62ac56e00adca8bcf5d93ca73bcb820b4185bc797f6998105488af40002d04ca65d8825b1e0b4000, 0xc558adc062c6a46f4d95e8c11116f1e5fda60d14147728f610153ae45c8c2f344500068f3fb4fc558adc062c6a525c760c38310d222baec15b4da6419c271140062a722eb91f953c176fb09800690e2433e0b0018ab15b80, 0xa74c30005f5be98510f631c88d831566fce9a5f40b3b2f4da42a62b6d99fdc062c6a46bc2238b68c6c9a78bd6ecd102bb7d242d09bc6376b4d39860e847b1147400088aa4321297a751140061b012a5d4b800a7868ef967f, 0x8317a0001a3be59ff1bb4ec117a0760c38310d20c90d2269936d2794e71b705000cd39b13226400199c04913226002f967fc6ed3af18345051dcb1d1d88aebb05e4785d92079e49bd0002f1e5f45c8c2f3445000a4321297, 0xbca002fadf4c2887b18e44be59ff1bb4e47b1829e30cbd179f04168aed794b40006194f0d1df22b79ff1bb4ebcf822bb2794e65a2f1c45cbe578c0d1a44582f23c2ec903cf24968001b54c29682d0000d1ca8bd182861917, 0x6a46bdc5b6068c6c9a78bd6ecd102bb7da1f7a32fdd869894a5ddd720a386ecd1a14582c79b96a1e000af181964a2e3c5172cf7a00063143d8524b9a3beb7d3221b26d2b523bd0f302d332fd0f0019fc6c290c850ba9d298, 0x51b4ea77a8b0831dcb198131463a8de5fcc2ecae66660c017ef4665cc81800034b71198af4000710638c70006901042080043d8c4bd369c56db315380cdf9d34be816778df3fe2c6b4d3af3e14dab0d06198592e68efa644, 0x504eb9c8c772c662a8ebab0d182c45e0d0c0001b062acdf9d1a3697d02cecbd3690a98adc036ccff8b1a96376b46bdbc1b269e485a138b17add9a20576fa110742502d0014c2e0748a91f18a1ec2868efadf4be4d3a87a41, 0x17d23a98e31c0019824131c001b017a0a8da73fe2ac56e031635235f9bdc5e74d2fa059db466d86c9a78bd6ecd102bb7dc6ed69bc121684110742502d181d22a47c6287b0a00592e68efadf4be4d3af28608e830e0c834, 0x6a46bc2238b68c6c9a78bd6ecd102bb7dbe4485a1378c6ed69a763143d852fa5f53463a12816800b81e4ba4748a1809b99234fb3e4d10d22e628c728b5a94ea90ed00880024d18a076ebd45967cfea34e2ad485b4782fad4, 0xc46181a18e817a369bb060001875a78e80019cc220600005e9b4e7fc558adc062c6a46bf37b8b6c19d34be81676d19b61b269e2f5bb3440aedf42a044be7b3128044000d831566fce9a5f40b3b2f4da42a62b6d99fdc062c, 0xc8263b37e2ed65a074d674d6a77d4028167cd875bb3f4503016a35631c0010820f6e8b50003490158d0ace3fc8190571e2ad1fb11b93812f387cd81b14bad45bdaa43c0db5ab0dc31c00337aa22d000338e9cd5fad140ecb, 0xce6a0287800d633be778002d0cc277800c55b0b64979d5096816e7a31ccc0006a469202b1a159c7e63b1b672c5da04552e3d1fb11b938167a6c0d8ea86d1aa82b1566ebaa52d8fc6f6d00f018e001a91a480ac685671fe40, 0xc6856713800c32ddf1080071586400673c1584c006b8bcb8d0ace9f501a671ae0a001ae31a159bcbad74ede5001ae31a159d3d89f1fe35702556f2800ce7ae28f0004b497711cefa1f47a87800d6347a8f000ce7ade8f000, 0x2b399733632d6b8ab3a6b2c599bd9f6d84fea8940b3f6b9a0c916da001a90186d8001ac75a6b40019cf166b40018d0ace65d87a7b1fe660018d0ace72c5ccc31fec1cc9994006bbc75af0903836d58e332000ce7a7f31000, 0xbad7b174ee00019baf7def0008e11d5f0bdcccd9ae15dbe003375eebdc003375f0be0001c423a474001a5a3847000102615c2c81b6f0003e47c2f8edd000d2cf81f0000e20f91f20019b8040080019b8036dc00002b59e34, 0x5e1b8c005f36677c180df1dc2be2eb008caf96186e59640bf2e25fabf6bc371000696bf17e000be6ccef8301be20232be58badb5f705c6b82c372caf65fd725905fb5e17eb70800696bd97b000cdb9632c000cdb95f2b800, 0xc685671fa5a2f38ab166e26eedc580eb6be0b6128d4bdc8001c4ad85b000337df1bdead770d5c66fb88005f36677c180df16057baeb6d7dc1b857baf8dc5701902fcbf7b8f02b125fb722e72f4dc2001c42fd5fa002e25fa, 0x6e2e2f40e9ad6ca059f9546ec303418305a8d58df1386e8d9f6eededbfb90b9e0b5bdb9770b010f9856f83cc5b4944a3162803318106e4000d2010020000e25a59622c4001a594628c002f7ee1dca001c49732e6002f980a, 0xdd37c199eea00185b0ab34dd2001a59f1dd0001c41f33e600305b49c6d8bb621b1d50293736e5dce00171b0156757773000712d2d59ab3000d20520a4001a92f9ec531cd24056342b38fd2d179c559d35ae2ccdfac9bbb3e, 0xbdaccd0289ed98ed0a796d98dbb8003892da5b40066ebdb7b4003880fc1f80034b6901f43e800690e25a585b0b6003765f0603b95f5a0adda002f9b3313db3200eec000d204f09e000e256eadd0007cf746eadd6002f9dee, 0xc7faa8ab6a91f8d031798e2f288d08b73dd7a042b375be4b7776eee035bb8003486960680d000d498b96eb492e7b1571b72ce42ab47b3d703b10056342b38ff55156d523f1a021131c5e7408566eb7caf9eed0b61f43f5f0, 0xc5fb14c7179446b8db9672155a3d9eb812adaa47e340422dccd8368d02159badf2dcf7cf75eeedda16c3edf0abaccd0289e66e829f7eed001bb376df066ec0772eed001a9362e2e5c6dcb390aa693a3d9eb81d8802b1a159, 0x6d1740005f36677c180df16057bb0b808caf9610065fcb4c82e065964000180df140197d74b205f9742e2afd64abdafc60363f722fcaed6400017bdc7b859672d2fdcb997b2d000d48d271b62e0158d0ace3fd886c5a36aa, 0x29e5b6635693ae75c003880780f0006ecbe185d80df1bdfb95813204737bae933447200352339c53ac9c50aad038a971e8dc69aa016eaa6e4e0717ea90acdd756b3d1f8d599e1e02fa29ae84076f68e11cb68472000e1a5b, 0xbe602b1a159c7e16c0d07d0fc0f2f85ed66627b0b6cc3aeed09b973d5bbb8004c7ad597356800cd586c049d9cb800352349c6d8b8056342b38ff621b168daab17ec531c5e511ae36e59c85568f67ae04ab6a91f8d0108b73, 0xdc98db3962e2f3a04552e3d1fb1111b72702cf4d81b16d0d1b550562ad8bdbaea9be43f373e83680845b9eed6a82f11c87ddd47cda8eee1bee1b72000d49b14c7349c6d8bb621b1360da0bce72d02b8dc0b460acdd6f96e7, 0xbe37bf72b02641bcaf75d2669bc4006a4154ce453407de40035225b155a06f985b0fa1faf86ef66627b663f88181bf783385c283284ef1000b9570ae100197eef6f00017c6f6b0166b7c377800d49b14c73490158d0ace3f, 0xbe0b627e6f40017cef8def60427599dee80385d29ef3000d204e89d001a936298e69202b1a159c7f8db3962e2f3a04552e3d1fb1111b72702cf4d81b16d0d1b550562ad8bdbaea94b77c87e683680845b9ef1dd97c30bb01, 0xd8a63af9b494b45e71566f71602b1a159d6b9d19f681502ddf4d33f2a8ddb1fe2c6e230359683060b51ab1386cfb7cdf3744b9adb6e6f36037c3752d84a2ccd8154ea97019759745c1bd1f60ecdab9723a6f30017cf77ede, 0x69202b1a159c7fbc52d179c559d35ae2ccdfac9bbb3e6e2e2f40e9ad6ca059f9546ec303418305a8d58df1386e8d9f7985b0f81fef7ee5bdcc804eb33c2e94d9a3f8ba41bd70339de142905ef1000e203f87f001a93726f1, 0x67a6c0d8b6868daa82b156c5edd754df21f8d0108b73dd67cd1ceea0fa8e4006a4d8a639a480ac685671fa5a2f38ab3a6b5c599bf5937767cdc5c5e81d34a059f9546ec303418305a8d58df6dd6e9bcc006a4dc97cf6298e, 0x197f69ef5675bd8005d4bd4bab7a800710ba9750005cae215b2b6000b8ef9eeabdcc0774adcdcac8199a50a9e29973dddde2001a5ae75ce003526c531cd24056342b38ff78ef3c6d9cb17179d022a971e8fd8888db9381, 0xd523f1a02116e67cd5b683360da3408566eb7c92def9dcdbdf7aaea5c4feb69875bbbbe4006a4605a05a4ef6bbbbe37add4dee61aa5d092da2ee426f9001a91815f1155a059d20dbab42575ef77f41d77c000c161a3786f7, 0xdb9970fa9f9df7bf37e800df8b46e1b1758d3d37e0009e73e16332bb87bf0006d5df5bec001b31d91d37d000cd4024fc9f9001a91815f16938db1700ac685671fec4362d1b5562fd8a638bca235c6dcb390aad1ecf5c0956, 0x186334941df80028c5255a33e00066ac359b4dd1ba000c0af8b01be17cc046fc3707f968b2b9f07f800302be370ee6afa58c7f97db21bf7523719fe0019ab0d1b8370002f9edc6923b36ad29908760a796d98c53c00008, 0x680844f0373de2c095b1f3be3bbef6b01be0ccc4f6ccdf229852827dcdbc37aaea5c46b5fd6d39321d4a36fd29e7f8dd1932653e061836072e1a460dfdf8616326fe21a53c0043522e44e1592d2930cb7f000c319a4a4949, 0xda77c16d2519f9284766d53d1bef212973fc6925199632b71b7c800b81964ff000d488e7725f3011b736298e69202b1a159c7f8db3962e2f3a04552e3d1fb1111b72702cf4d81b16d0d1b550562ad8bdbaea94b77c87e683, 0xd2f82c345ddde1b4d750a8ba9c00005eebe0cd77f800d48d24056342b3b14c725a2f3ad73a33ec559bdc5e81502ddf4d33f2a8dd86063fd65a0c182d46ad7cf1637137cdd36f138d6c0232be58db8b80ba6e5dc2c070aee9, 0xc685675ae7467ce2dbbe9a2a8dd86068314fbc05463fd640c16a356be78b1b89be6e9b7b7cf0164027599dddbc17c1738733ccf7b7c8006901cc39800c559bdc5defc2bba70b301dffc016c9e89f9c04002e55b2b6400674, 0xc58dc4606b2d060c16a356270d9f6feb6473b90546f9aa5c06f7e15c2cc056cdf0a969451c800be7b8590333673776f82e656957380800696e255a2b4000d2d732e6001a9372239693b14c714f4b45e71566fd02a059f80a, 0xdd585d80b344a7749706f9a965b6424912fe8e40034b2fe5fc0066fbe2ad58125d26e2edc5cc7a1485d2cb3aab9be40034b42e85c006a429fb14c75f3692968bce2acdee2c056342b3ad73a33ed02a05bbe9a67e551bb63f, 0xbe2c0af73344a7749fcae06721de856f0417c04006a429fb14c75f3692968bce2acdee2c056342b3ad73a33ed02a05bbe9a67e551bb63fc58dc4606b2d060c16a356270d9f6feb6de7b911cdd4bbfbbf74e5f60480370b33, 0x158d0ace3fdc853d2d6f32f38ab3a6b5c599bf5937767cdc5c5e81d35ad940b3f2a8dd92e0c0d060c16a35637c4e1ba367473c06f7e15c2cc077fad9be0bad28d4e29e0035262acdfa05c5df3dc2c804eb33be185d80ab4, 0x6ef7399f38bd03a6a00a81150cff41954180ddae7000c5d8b11f82013b672e70006968ad158003fcbeee22f55f57217f8005d4baf2f9fe5f7712e7af55f48e5915c7bf373987aedbf08e4003885fe8e4006a4be7b14c7349, 0x674b8b736e4001ba404657cb17bf0ae16603bfd1cdd4be1b70a7a12be7b14c73490158d0ace3fbaace97fa2bb9d8db172e3d89b99b9381362b89a36a9d5455ae7000d49b14c73490158d0ace3f4b4944bce2ace9ad43e66f, 0x1a9340e6f5c6de3543680ac8c1baeed001a91a4e36ce42ab1768f67bb1571b72703b10056342b38fcd8b46d5455b548fcd07a042b375c5e6c1b418e2f288f73eeddd8d53770bc70cd446fee7000acf7320d67342780800, 0x87d168c9ad16576ba1f0000158d0ace3f8670f93c43e000d2cc618c000d24056342b38ff785ddc3fbb8006a4d039bc7be2a5c62a80568f2f25659ee40d606c7546ed05baa92d61f4badc9c0956c82d45bdea93c03edab61f, 0x2ad8bf548fcd06d0108b733e7b93809765c3b9f786eec3ece77ec993190f902bef04f11a6a10d22e44d3c6fe8b0614a4c0f87c000d98ad86b118006a4ba8b87783750158d0ace3f6a91185e1176a237c8cb6d8bee841b278, 0x67e551bb0c0d060c16a35637dbd1ba43e001a9004657cb17bee72e63fdba70ae16603bfd1cdd46057c36e14f4246cc56df3d8a639a480ac685671fe36ce58b8bce8115427d71e8fd8888d1bb72702cf4d81b16d0d1b55056, 0x1de3bc003486961b837000710a11420008ef474b15ce0007e4fa8d31529e539cea8b4003526dc29e6cc04657cb1b14c73490158d0ace3fbdf8570b301dfec091cc3e4b45e715674d6b8b337eb26eecf9b8b8bd03a6b5b281, 0x69202b1a159c7e96b79a382f38ab3a6b5c5827737eb26eecf9b8b8bd03a695aeb6502b819fee2ab6303418305a8d5a856f937c4e10265c8b4dd1b3dceace82d29ef0aaa8c5425df6dcb9c6f8cd7bcd74370ef73853c002e5]
private def sub_c_0_1 : List Nat := [0x128f11e000d497cf6298e6930fb70b206677c30bb01be2c0af7334ba453f1b672c5c5e74087e5c7b11c09b0362da1a30566ea96ef96f229e0035243edc2c82f9b33c2f7c180df16057b99a5d2673b70a7a123660236298e, 0x14c55b17b75d53c087e54fd06d0173a116e681e7d9e43d4faeefa553c8000349b3425bf77ff02001b476cc35dfe002228addfa001c4ad75ae0014be425208f125242a750f80061a01290921000c359b404a4a4940030d66c, 0x6e2e2f40e9a56bad940ae067f428aa2d46ec0c0606833c8003526e5bdec82f9b33c2f7c5815ee6697499ceea29fb676e6c531cd24056342b38ff1b672c5c5e7408aa0fcb8f47ec45ae88d28372702cf4d81b16d0d1b55056, 0x92ec0d247c32c656e31e8e0a0036298e69202b1a159c7fc0c1070400002b1a159c7e87ca73b0e060035214fdb37cf6298e69202b1a159c7f7c6f7ee5604c8199deec2ecd2e93393c896b79979c559d35ae2ccdfac9bbb3e, 0x60453d216d9495b476e6c531cd24056342b38fd2d6f34a25e715674d6b8b03e66fd64ddd9f371717a074d2d9d6ca059f9546ec3012ce83060b51ab1be6e93a5f66f440c5190b8a83663b36aed3b647fb821a3b5435f7bb87, 0xe0d64c37ef7de0fbd679d8a954a41cd4a000e2567acf000cceeaec531cd2781bb09e25b4ec51ca5364d43593000630c5c7c9346178300031062ee418b000d2cc4188001a92f99e46037c199ee901195f2c615dd58591cdd4, 0xc5cb8db9381ce42ab47b3dd8802b1a159c7e6c5a36aa2adaa47e3403c0844d8368d02159baa5bbe679180df0667ba70b61513e0232be58dd48e76617931c53f6e7027f48dd11ab3ba90f9216d94948f368ae25c3b4cff321, 0xc685671f94fda3b661f1e46037c375333c2b85b82e36ce58b8bce8115427d71e8fd88acd11a376e4e059e9b0362da1a36aa0ac55b17b75d53b307e340422dccf9d4a98e068a37037605b68256d3b053c006a4d8ad2782e36, 0x5ca1682d000d48e2b40f01da30faa556d3b164c006d1db332aa5000d49b14c73490158d0ace3f46e5e715674c6dad71666fd64ddd9f371717a074d28167e551bb0c0475a0db3830270b51ab1e4001a92f9808d8a639a480a, 0x2ecb8769dd51c9c17833fa0b5bdf763e4db3bb0006c531c969b45f36037c199ee901195f2c615dd58591cdd4db9c0b73c99ddcce783000d482a9a01e0d02159baa5b40a761aa0bc6a24662fba14240542d5290040e782800, 0xac42a383800d48d276298ebe7c0d80df0667ba404657cb1857756164737518114fdb802b1a159c7eb8dc562ad1fb11b9381d022a8bcb3d3606c52d2236d0d1b550562ad8bdbaea94b7b307e3b0d06d00b6a116e67cec9ae2, 0xd2e27599e17be0c055a5f16057b99a6e1641749703392a356d21151001b86f9b33be0c06f8b02569ba30b808716b819cd5bda28f1256d9e10c33849512df412b69d52a20000d947761c240037098f69906f080018baa5401, 0x54ca9800674d2f8ab68a3c495b652130ca2d328540222a0f93849f1e14001a59ca3e3630f8800cdee2eb0dd4db295d75516cbe956ef5de0019bdc5ae0673586ea6d94aebaa8b65f66f778ea800be60231562b7019bdc5e74, 0xbe0814ea87c011b7009b7042056eef11c671c2aaac092c62a0285d5a2d4e45d9f53f232e489508b51b13159954d788c3efa4db340004d04db70987a699989b4003884da9b4004cb9a09a5915c29a0001c42694d200172b88, 0xe160033fc1e1862b63a41e000d2ce570a0019ff2e0bbdb34e769409186a0b05c1ebbc0021f409c16143785d45d57080062a37a2f5bc66f716ddb3a69768c6c9a20576fa485a162b7000c6f9151c2d8559a2d9bdd7cef7b01, 0x8d832c850ffb18d5eea050254f93868007104a895000044541d870c0009e539ccbe1600180e7f68c6c9a795bbcf77b85dde000c0785d39da363131260babbc12af0b001c2865b9dc17bc13046c26fb4785f0b001b4a0f282, 0x18ab37ad96681f180e74684e2f15b80062dc10862c6b5a5f85f0dcb9b669c8cb8d851d36aeae1dc2c005d4c558adc0031c599bdc5e5c177b662d491444543058a8b37b4caf4611862b63a70e000c066a43504454386709, 0x86000cc99734a69b02999000d20238470003b0d99e5daadd9a9697813bea97e0b26e69ccd1e73d5bc230d4dda8168218b58a7c3b674728c200333e1acda2df87000ccf8685a8b5000d1238c7e75610c21800cd59b0f29e5, 0x1529e539d8d865578cc800ce98ab37b8b6ecd118087c669709a162b7018b1a92055b20c5b835a68da5f85ed53663b230ed149490abf9eaa9b218a857608e10c2d6f0c16e9885357db2f90f9843000d10219998e5209d6045, 0xbdd7cef7b01be0814ea87c011b702a0136e0840ad84337464cfa9323326976af0d4f29ceb94cc648c898830fc0a66400334333298d2b225d4baf2fdccb9ebecd2800ba929a3932b36770f86b174e7330d2800da03b061f0d, 0xce84df68c09c160aa0f6d334c00180e97dabc3768c09c17bc1751812bdc32cd9a50018ab37a6fce9a5f40b3b1e6d80bd67f68cda715b6c364d3c5eb80c58d48d7b78716dd9a20576fb8dda735a242d0818951c2d8559a2d9, 0x6765eb3fb466d38adb61b269e485a1380c58d4b1bb4e6b4d805e9af6f0d1018854716dd82bb7dbe4110a8def6037c102e16c2acd2f72d90f80236e1bd2b6756680f34df70aef199371620fc92d34a69b869b31d91c4cc800, 0x716dd9a7b5a69da5cd357b1d9c34fa9f908610c002debbbbc369aea675751920006058ab37e74d2fa05a365c87c69780409802fa4bc047e14ec68e1633d400337b8b6ed9721f516ac2ce82840934a002f9e74c559bf4be81, 0xcb90f9f4c01e1408823d6934c001729752ea0019a07c602d131566f716dd9bc67464810ee1043000de19a3240f8c071562b7019d0218698134e705dddda6a081557b0860033a342cff8ab15b80c58d4902b340f8c05a266f, 0x6778dda762b6d8e03163526b4d81a31b269e2f4d7b78242d09a20312a385b0ab34bdcc0af9def6037c102ad90f80236e054716dd82bb7d026dc10815b0865d4343be79251cb19a69583b01a5dd5bd02768869db3c3421800, 0xbdcb643e008db8151c5b760aedf409b7042056c219a534d556b0d202c611f86401151b4eead16bbabac5d8d33ea7e50545ac0d66f7d0cb54c9b63610d22e44e29843001b476cd7b9b23b0d30002f4da73fe2acdf9d34be81, 0xbba2a2ead160309885d8d341516ac49f19bbb4b7d0cb186e661b10c218001c4b4b54a9b4005f3ce98ab37e97d02cecbd67f68cda715b6c364d3c90b427018b1a963769cd69b00bd35ede1a20312a37bd80df040b85b0ab34, 0x6a58dda735a6c02f4d7b786880c4a8def6037c102e16c2acd2f72d90f80236e054716dd82bb7d02656c867008125e16f6d277d7741a043000849323020f99d090b42c559bdc5e2b7000c5b82106ed556b0d20a9611d36c01, 0x625470b6156697b9815f3bdec06f82055b21f004054716dd82bb7d026dc108043da28f1256d94854f086147e18f2665700086001a5d899cc728860000877cf3a62acdfa5f40b3b2f59fda3369c56db0d934f242d09c062c, 0x37a664f5043bcfb54d32a5aab5869016308fc3200cc3150578b0a6dbaa009758430019d1a37008125e16f222bba6072faa50005e9b4e7fc559bf3a697d02cef1bb4ec56db1c062c6a4d69b0346364d3c5e9af6f0485a1344, 0xe2cccaea461534f50005caaaccc800be79d31566fd2fa059d97acfed19b4e2b6d86c9a7921684e0316352c6ed39ad36017a6bdbc344062151c5b760aedf6f90442a37bd80df040b85b0ab34bdcb643e008db804db8210, 0x86a7540010c28fc31e4ccadef0780007c6039d1a3697649bde04c012f008823a22a6451cb1f0a98cc900007cc559bdc5e2b7000c5b8674d2f556b0d202c611f8640114e2a2ead165d683552d9ba9684992000558a9af12a5, 0x364d3c5eb80c58d48d7b8b6ecd102bb7d0898dda735a6f0485a10310a97c8a8e16c2acd16cdee0867a9815f3bdec06f82050f80236e0136e0840deb24da28f125069db290a9e41e4ae757785e24aabcd56516a9b778d98ad, 0x364d3c5eb7668815dbedf2242d0818b70420de0dee376b4d38045f32a385af7e156021f19a2d9be17b902b020867a8eae5c87c6977bc09802b80bc0477d2f2785163a3810c00360c559bf3a697d02cecbd67f68cda715b6c, 0x995078d2c768c20030c66a26707800645c8cc9000555d2f024280a7a40a946a1a5a9725cea800cd586cea1a500199f0d8d41a80034bef75bd024a8800088d80bd0546d39ff1562b7018b1a91afcdee2f3a697d02ceda336c, 0x479b446a1a532268c1170ce1258ce54d0000d2eb54c73947280024a478a432143ec0e91d22a98a7533000644cbed31815f16037934b87f716ddb40951aab584b1f0c3aace59ba0abd392f24324bb2baef08a7792fa49bf0a, 0x6ec15dbe9eacbed31815f16021fef9121684dc10837837b8de30ed10d3b652accc9a1bdd6f3a619642ac635728e7cf863e94df78af0af355898acdc61001b6768cd0ada088a6f0ce1258ce54d00018633494d29a0036ca4a, 0xad02ddf2716ddb4bb38672a9630e5fbc9bc2e99d5999340ea80071666630ce6000bc91854d8c20032238bd2fa059d8bd6ec15dbeb023d597e30dd8ba6c93244dd4dece12bd613d4002f4e4b9ba00322697d02cec5eb8b, 0x3ab18453bc91764de651d50019126ee4864991f3a62acdfa5f40b3b242d0b1be7fc56e031635a6a4d3b2fde4bb241579de266e82af0cca0f04df68bc954b4806a45dbcfbea209177210484c461000d204c098000d2026aa5, 0x56858e49c1ebed848a6ce6cbf986f41d56985451e24a347239d79912164584403f3a798e3cc2d38a75400667cda4588b000ccf9b08590b0018ab37e74d2fa059de7f68c6c9a78bd9cd8dda716356a16da262b7018b1ad352, 0xcc71d63cc2d38a22000644cbed316f697deeddaabb02be2c04a8869346e986a0cba391840005b0ff55cf5000c898ab37b8bce9a5f40b3bcfed18d934f17add9a20576fb7cb15b80062de31be2c6b4d48adb4e3d57aaab85b, 0xcbed31bc2ded2fbddc5b7668c6c9a20576fb7cb3fb4f56aad2f8951da28f1250694ab330d1ba61a842c8b4e69271d865ce60017b32fe61bd1790d9344cfed3caddf6358ebeea88891c32ec61d34c5b42bb4e60019fc4403f, 0x19132fb4c6f0b7b4bef7716dd9a31b268815dbedf2cfed3e7341e34b24e3b3021977c58095174c1a673000d2fbdf2265f698e2dbb346364d102bb7dbe4de33fb4f8c2ad27315134f848349a372b24c6a0cb8ed39800644, 0x29a54786493ba6c08baa6f792544003785bda5f7bdf26ec51cb1d576057c580951da21a6663a6b1832ca8800c8997da63785bda5f7bb8b6ecd18d93440aedf6f967f69f398a3963aaf185811a5be35a5808cb2a2e9834c61, 0xaeac89955ccbbc0033fde7da5be861c4122f049c8098b840032fde492f8ab15b805e861eecefa8e811c61b99868062730001764de65461001a5f7be44cbed31c5e816779fda31b269e2f5bb3440aedf6f91212b78dda7461, 0x8c3586900a71a9786732eb00539800644cbed32f2674d2f8ab37b8b364d10f567fc56e03163522b77aaabab52c724e0f61229b52a30bb154a54c53d20ba77846a28d9cd7880120a6721e2655e99ba9e724324b8517461d72, 0xc56e01529539cc98aaad612c629f865d39cc002f8e5fbc87ab68ed99a174eec257c0b780862624c4000d3561a4029c23c01c0a0032265f698a96731a5adb48368ce60019132fb4c2a6a95815f1364d131566f7179d34bd4a, 0x688151c062c6a46bdbb0576fb7c8221ea086757226376b404c90b42062dc10834ecbed30a8dde60539b02a55998988a88006057c580b4cac30259bb39bc137575e48bb2c93028006059132fb4cce9a5f1566f7166c9a21ea, 0xda6b9af0338673845d31ac197630a3f098ec090d2ccabbc001926489bace19ce10c22cce730006057c61f4ccc0e91da62625eab9ae1dc4600be4003885f298800674d2f8ab37b8b6c1a059d97acfed19b4e2b6d86c9a78bd, 0x76352d06b3926e85222cd936777800674d2f8ab37b8b364d12f91ea6ed77aab963927078a6d4abbc003225f2ce9a5d752f99a17792ae45c8f83724257c9377800302be2c06ea6d90d3b472262ac56e00ade74d2f342735d9, 0x6cc7654db60ba8c8c93b6000152850c8b83b02800be4ddaaad612c6a982854ba411146a1a536725e7d14d177246b0800ce9a5f1566f716d18d93446ec15dbedf23d58adc00136840c5b82106f177aaad6156858d53409, 0x5d4982f8dd49b30d580e0614e2a19c8adc217b2431acb600012523cbe4e2ed815e54d55d812eabe3818d98ec90c4cca6d4a3a80030d61bcd5860dd9d42671cc99800be4e2ed8445c0d536f8aea56b55ed8000bc779973606, 0x68c6c9a20316e0841bb6970aedf6ef561da3b67029d428e58ce51d40019d34bdf2c559bdc59b26887aab0b76c89816686d90d3b4715b80026752d84fa9890790a493a9aba8ea000364d131566f7179d34b95e54d55ce5302, 0x68815dbe921c6ed68ade0b0d02a322e47699b4f06e48ca3926b08f3673932f61ac90c850d98addff4e465a828d92a49b8d485d6c00054dc97942b0800c9d93ea68005c0b799d5e0698b9a68000c899d1a162acdee2f15b80, 0x7018b1a91af6f1911815f15d575268301716d833a697d02ceda336c364d3c5eb7624256ed8409da21a63658c1976c000302be381980aeaba9910bd369cff8ab15b80c58d48d7e6f716d833a697d02ceda336c364d3c5eb76, 0x605778003602f4da42a67fc559bf3a697d02cef1bb4ec56db1c062c6a4d69a31b269e6bc908bd08810cea9513a8e2da23760aedf6f91eac88de0a396330355d812eabe375180cd0b601417cc09b600031566f2f4da73fe2b, 0xc9c0032267468c6c9a262acdee2dbb3782438df15b80c58d68ade97c8d82c34605c8b91da660ec1b9205470cca392769d611e6ce7265eca726b14149392232c9bc6c8de9806a577c8c001a33b18125e323000602ad2f8d57, 0x75f238859161120fc444758f37a0e2e60b810b5a62f5588a2c2fdbcaae001c4ac4588003221b26898ab37b8b6ed8adc015bc599d34be0b0d181722e4769983b06e48151c3324ed38dece46a5ec35924e3b0cb5051b2bb260, 0x5f36330326034c9bede59b4ab91723b4cc1b92173651ac376b2659b001b4f085d9e18816cd9a354c3528e59b0006b1d8476048350d29a3b780012523cce9a5f1566f716d10f56446ed8af3fd57926ad60f5f6c24536f89a3, 0x35f9bdc5e74d2fa059db466d86c9a78bd6ecd102bb7dbe58ddad013062485a137869c754f51513a96c2ef646da21a727557604baaf8dd49a0e9acd9510017b368e44be58ab15b800279bdc5b7042056f3a697604ba865df1, 0x1a842c8b5f6c25c28f9d1c75e74dab96b07e0f48549d85ae99801ef3ab82c2f1aca2221c1e800c89915a660dda7c30d646f8ec350d6000712d2d589d50018412ae45c1a75000043c88111b017a0a8da73fe2ac56e0316352, 0xcbf98137de83a9c30509a376042c8b5f6c24ebe470880bc002f6335ce98ab37e97d02cef3fb46364d3c90b427178adc0344062dc1043360d29291e6d1c88841bb62c6a46f71bb5a2b6d39815f1bd29bcea70c14268de33e5, 0x7e002f6335ce98ab37e97d02cef3fb46364d3c90b427178adc0344062dc104336db28f322376c6f8b1ad3522b6d381e85e4ab82f07a6f3a9c30509a3760f906a5f6e14ebe471d307e0f40024a479911a238b6ed915a660c, 0x37b8ddad15b69c0f4a396307f915a660c4de7505085ee142228e19107a003226450d29291e6d1cffc28f8d1c5219086a08785c2200019234f1e443800cbf41df2ae64017682f000db3b452acccc1783cf8a6f9c2f90ea022, 0xc88dd82bb7dbe48431635237b8ddad15b69c0f66551629a95722b4cc1895cea70c14251cb185e1100f4005ec66b9d31566fd2fa059de7f68c6c9a7921684e2f15b8017ad1018b70410cd92523cc88dd82bb7dbe484316352, 0x6779fda31b269e2f5bb3440aedf6f962b7000c5b81216858b1a91bdc6ed68addec66c8201e85b0361f01ddebb6f41d2a9911100f4005ec66b9d31566fd2fa059de7f68c6c9a7921684e2f15b8017ad1018b70410cdb6ced1, 0xcd59b4ff9ac0019ab361f42140036ce44c5541283b36145b5c4434cc16220006d90d2e7df20d4e1547044000db21a52523cda39133f81b07731e8e0d434a90546991094e7c43e0b85d9141f8004948f31566f7179d34be81, 0xce9a5f40b3bcfed18d934f17add9a20576fb7cb15b80062dc090b426f18b1a91bdc6ed68ad83d603ba15a03f110694851ac411b5da625599942ef5d94c16288e99ea75442c8b43a07a00334e6d4ee7a800669cd89b8e9800, 0xd2fa04442b5569014510a13a895e6ebe9c901a1926474ab332df1ef001b6768df2ce9a5f1566f11191723e48c9295d7060d98e28784888001b6768df2c579d34be2a4ab3316f5be98e28b84888001b6434ed1c898ab37b8b, 0xe15ba0ff8d4482644251a3a63015d87093a6cd8b1d6857cafe8b580674c0ad31ff000de28e53556a58d9acb3bd25357054a3fe003225f2c559bdc5e2b7000c5b82106f1078d2a083dfc2b745353e80036cdf2c578ab37e74, 0x3fe9b8445f6c2453766d4a346b808c590110002f9674d2f8ab378883dead4b1b3666b7a5d825714275044000db21a52523cda39133f8d4482a34c884a73e21dd87092c731f05e4585c9b8006d94948f3689af6f19bdc5e97, 0xfe0fe8e6e81a86952084a73f4c68dabe3956982803d000d80bd3690a98adb667fc54e031635235e1102195107a9291e6d1c899bdc5e74d2fa059db46364d3c5eb7668815dbedf2c6ed68099216840c5b82106f06f5a71f4, 0xb79d3150d409501600bb066c53630c771b19721e5160540fc00151086111b017a0a8da73fe2ac56e031635235f9bdc5e74d2fa059db466d86c9a78bd6ecd102bb7dbe40c490b426f18ddad6d14781a76c83d11016c0d83b, 0x69878b6982a8de534e9f09ad160d5fd80401769ed8730540034be6f0b6ad604df1deea955334c3c4b9a7e9ef000d2cf11e2000b816f645c8f927240880018aaaa85b2c60fe3b520a6a5372e3368c332a8b3b10540fc00555, 0x3de1a305e456998376bb34142cd82f5070f817800674c540fe83b36145038f7800ce8c043e40907e0032262acdee2f15b80062dc108378c58d4b3a697d03c2b7403f1114e6f60d8cb8a419b3353df4706a04a73fbdd52e45, 0x7cb7a4250a1a40a9722b4cc1b97d731efbb41780066b71ae3155ae45bebc99c2304ae96ea89ef0018ab37e74d2fa042f05b56aad2f640966af96f48a10ce178003485ca19c33800712b7c33e45c1a19c0062acdf9d34be81, 0x1766ba8b02a0015542de7468da5f151f480a288250a1a40ba32e4caa2c534d74913e80031566faaaad42de74d2fa059b3357ca12850d205d19726551629a6ba489f40018ab37e74d2fa042f5550b6ad55a5f1bd90259b335, 0xda7756f1b4c54ae75f4b390bd7717a1873e8380ff8ec3671cc2f00086ae680c1ff00152ecf2163e80015354b4286ce6205e0019131566f7178adc00316e08433a6970aedf5bc3462b60a82f088aaa16d5a1633e9005d88a2, 0x2a20f41541e34a8202f542bd975b6b8d8602ad2f1b4cbe35568e2a5dc00ee008a1c229bcbadd2762460c24848302b415000c558adc00316f19bf3a697d02e2da3088aab4802dab556858c6c65c80b4d6488a2143c289b9ae, 0x6acdd0e10650009291e242a78178003485ca0f41e80071397c32866bb00f400043c88111b017a0a8da73fe2ac56e031635235f9bdc5e74d2fa059db466d86c9a78bd6ecd102bb7dbe58ddad013242d0818b70420de0deb4e, 0xd2fa0432b3b6862f99f69e0158cf4ce342b38cb1ab812aa1940062acdfa683280ac5ba8832800c559bf4d05ec0e91d2523c34e649c5e74c685674ee3fc59901b8b8033726921e41d6acf8efb7a6dc785526b7d24dfc60228, 0xce5a00550ecbc797f3bb78543a3342b5538ee193f35e1b648744b3c3627d0001c61d978ce10000d29291e1a73244dc5d96f83c536e9c3c2164588760716c674a880022c42cd399217c66a1590e00199c870be0018ab37e74, 0x1b6768cd934d5eef19c638c0036ced13944315aa16001b6434ed12ae0581a435bc630cfa0003858a716e72d018bb408aa5c79db4268b6de3dcfa67c684cfb42b5e448555139576ca55c001c2c53a2f16e2e1eed53422e3, 0xdb21a571e6f716dd84460b73430c62de3da7b5d9b17290c314006d9da3a074315738582ce310c401365ef8163840036c8694948f368e862ae06ca3a6038d0d5000c37920169e24238c0036ced142c980e319998959ce11c2, 0x56858ef8d0138cb991f8663a828b7add9672baaf64932e489c002e50cc19800346761014b91c6000b8f176934abb6434e6f0d9a5f4097c6877c8d9344c8855c4460b735bf4618c5bc6605416d3daecd8b95bc9261fc62800, 0x2ae956661c218a89d3043598830d53199bc7819415b918a000ed939cff88b1262537cde171e6f0d9a5f4097c686e2da6e3769d8bb16b5ac702f5bb62b1b4db0d93440aedf52bed9da3a4ef9043c880a82220e39416d5aaa6, 0xd0dd6bba46089c00647c1a70b24257c967080060dc1895ce1000d0c76c9ce7fc45893129be6f01b34bae3c5d8b73797c69b8ddad1f4db21a768e81686e2da763817addb158da6d86c9a20576fa8942182a089a4d07371, 0xceb64fa000d0c4e73fe22c49894ed9be6f0b8f3786cd2fa04be343c5da4dc5b4dc6ed3b16b5ac702f5bb62b1b4db0d93440aedf6f9043c880a82223c4941a4fa0c5c8ad30e12822de1996ca273031d86a24151b0b8438c5, 0x48212a3ac935d521a22a6e4ee0030d66c45a9b800344c88b8f37b8b6ec1b34be81c5c55ef39812bd2445d937988220ba9f447e19b08e0d5b582c1fdf160480249dd7094a0a3b1f4001911d807c0777c63b20034b365ed3db, 0x8e52990eacbacaac40061acd39b50ea1d00124642181556001a340e7685c93f0005c79bc36697d025f1a1df2c5c2ec9b97898e5d706e0b07f7c5003dfbae3cdcd6fd187002f32f12f00005d97898e5e0005f26892463b192, 0xd02cecbd67f68cda715b6c364d3c90b42716e01b00bd6880c5b8210c58d48d7b78c6ed69a703fbe2c093f03d0cc80155972daf846f18c357c9bd9c55b57c0032165cd02ac76a9817beec437abe00174b40c8477d8480b05a, 0x401781589817621f037d0b7be78b6ade35620031566fce9a5f40bbe5621cc61de35620014865c1b18ab37e74d2fa06f8de96021f0773b17d30f0a3f0a1535a2c1d8057eafc00344ab61fd753b19146056f800ce98ab37e97, 0x6d86c9a78bd6ecd102bb7d9999706c02a087910225f2c6ed68099216840c5b82106f06f4adb4edfaaf8443375620f600bb40f80ee0f172a16e7f740d4a6aac40062acdf91044642cb99d34be81676e2d55c1e29ab7d9cabf, 0xce9a5f1507c0df42dc904d3c5b56f1abe000d2004e1bcd4134ecb9a09a0032e0d8c88de33a346c559be00bb44fc1f01dc1e2e42219bd0b73fba06a5354fc001b017a6d21533fe2ac56e031635235f9bdc5e74d2fa059db46, 0x6ca3bb07ba657c002ebdd83dee980067f833174a6b650019d34b83d0b41df1566fc882232e62b700b9b69834a02288121b4ba84cd9cabfbc08015f800ce9a5c3be2acdee2ef8deb6048005155bbb2ce439de06aa0032e0d8, 0xdae1cd6d5da250001b2dd71dcd54003920ef7676b8342e4b6a0c4a91a8afc000d8303245d89720df758269282500033a6970cc0f51f8d8c898ab37e37cff8adc062c6b4d49a708866eaf9d89817240583bb5557f76451610, 0x7f56ef8b024fc0006c02a086111b017a0a8da73fe2ac56e031635235f9bdc5e74d2fa059db466d86c9a78bd6ecd102bb7dbe58ddad013242d0818b70420de0de95b69d33158a7e47e0f55f03fbe28009439257e05851355, 0xc58d48d7e6f7179d34be81676d19b61b269e2f5bb3440aedf6f93782438ddad15b69db5cb92da85c3513f60d0cced368a3c4950fb03a4748b4e945c76a366055cbb9a620581a2e78e72a6320ae5620031566f71695d37b38, 0xc1cafaadadf0ff114d9a1245dbf5184017350d45105a0689e6ed572acab2c94000c8b91f2464969997ef96d14af834b7866e136997caea57c00094043c8991723e48c92d332fe42520360150446c05e82a369cff8ab15b80, 0xce9a5c330a25d1834f7dda1dd0ba3794d3de0032165c1b00a821e44088d80bd0546d39ff1562b7018b1a91afcdee2f3a697d02ceda336c364d3c5eb7668815dbedf2c6ed68098316f0d3894645c8ed332465fc92ac444339, 0xc0e91558b11a8caf8002e5584ac40064454ad332fe2acdee2dbb050c0a362f962b7000c71be7fc58d69a767468da5d5f55b6041fef8b015cc7be029725b4cd955dda46014000644c8b91f2464969997f1566fc6f9ff1635a, 0x6a46bf37b8bce9a5f40b3b68cdb0d934f17add9a20576fb7c890b42062dc108378c6ed389460554b91723b4cc9197f2485011019f6bb342de1999b20857d76917073556eb5edc3edaa014280002df7c9c5af246066555c3e, 0xbd228980ba614784204b3725000334347695843068a314600171e6f2f98b81506cd2e1991fe816877c821844716dd93b9472c64a8bc0505571ee8eefd460352e94181e64a00002a087910223602f4151b4e7fc558adc062c, 0x2500033fde383230cd7800d0c4e73fe22c49894ed9be6f0b8f3797cc5cd371bb4ec5ad6b1c38b0d9a5f40b4317add86d02a0cc8fd07371c56db022043365a4da20576fb7c9128c53e9910ab928076a09a65d75e4802ecdf1, 0x1dce4494000d0c4e73fe22c49894df1db6f083971b71c5d8b73797c69b8ddad34e0d9a5f40b43c702f715b8b6ec369b604405410cd969368815dbedf244a314fa64447e4a16d0ee35ea0b6ba7711051cb192aa3bab428137, 0x4ee000fa28d3e80033661b51ea465c9f4001860ca194000317431db2739ff11624c4a6f9bc2e3cde1b34be812f8d0f1762d69b8ddad38b69d8e05eb76c56369b61b268815dbea25d277c82182a088839b89f4250eb513efd, 0x4c14c8bc0502f0001bc2e3cdee2ef6535110a0aebaf246066500551bd2ce54780083cde171e2ed277cb3786cd2fa04aba777323b9eda00be2c043e4054ee003095f66f0b8f17693be41b37e8c37f8016f1ae7328a0a9a9f4, 0xc559bdc5df160556c5420da16a3c000c5d0c76c9ce7fc45893129be6f0b8f3786cd2fa04be343c5d8b5a6e376b4e2da763817addb158da6d86c9a20576fa89749df2087910150442ae3507728f603ba15a5f140175e6aa82, 0xd0c839b8957603ba15a5f160480148de369830e4bc34bceafb08abfab65d705bae5220019c0a7418f7d5f8005c79bd07088414cde85abe0017c5812e3cde1b34be817178bb4320e2aea0b6b888a3aa3eade5c7bece548800, 0xab68359cabf7bf83552d1de14a0af18c3868982e170826eafc005ecd0c76dbc2e3cdee2dbb06cd2e15dbee81c5c83979230332802a8df141ace59d07ca02b9aec8a20958429a8a7e14fa5610005c79bdc586cd2e0c1b8681, 0x94c277ade0674afc006863b79ff11624c4a6f9bc2e3cdee2c36697060dc1bb62ec5b8e0ababf6047cef8e06da030e1a2604c938a1b8cbad16015bab7001a18ede7fc45893129be6f0b8f37b8b0d9a5c18370d02839b8957, 0x2b60a8221572505be0f61229a5c93ba3f2f0a46f6088584add5a963be381b680c3868981322bf698b7d0570a883602c18d86136263b9372500021a5e792ed31054419c23609bbaeb84b7c005f1c0db42f62825cd4d6c0583, 0x47f765aa8a2302ba1d8ab7000b8f1706c41d01600b01dd0ad147a91000317431db2739ff11624c4a6f9bc2e3cde1b34be812f8d0f1762d69b8ddad38b69d8e05eb76c56369b61b268815dbea25d277c81837008791107371, 0xaedf6f902a088221054c426eb08b92d85b4aaeeba305be003431dbcff88b1262537cde171e6fc88223176937178dda762d6b58e05eb760d9a5c2bb7dbe40c1b820e6e2a451f86656e801615f1602b0800137cff8dda735a, 0xc22604babb15f200171e6f0d9a5f4097c6878b8b92d85b575d182005577c45d93707f31305ae8001a189ce7fc45893129db37cde171e6f2f98b9a6e3769d8b5ad6387161b34be816862f5bb0da087911a6693c56db0d9344, 0x5697c5812005f356d5b96f0ccb6600bb0ba4a94a998123950a858d4177060940007177b180df16059ff1bb4e6b58e05eaf9ab6801128306e184453a7e4190066cab756e002f6301be28032234ccff8dda760b8028fc33355, 0x29a7aa0c43322eadc006862739ff11624c4a76cdf3785c79bc36697d025f1a1e2ed26e2da6e3769d8b5ad63817addb158da6d86c9a20576fb7c821e44054111073712ae3149406f02c1dc2d034bc6d3061adf5d17b180ee8, 0x540f749e2b6d86c9a20576fb7c818370088839b895706e00401187030adc2d83b5f30384420aa3a3602843526ed1c0003b0b6a9705d1d5f2000edb785c78b83620e80301552e0b2a6c07742b452342ea10bb3ea350d2c34, 0x60dc02215768ed2a00aa5c16a46a10d434ae65a38003b6de171e6f0d816c1daf981c2210551d734361a5000cbf79061939cff88b126253b66f9bc2e3cde5f31734dc6ed3b16b5ac70e2c36697d02d0c5eb761b410f2234c, 0x898adb66936e255da3869db29577fc4abce8480c3ad83d105ed8ee6940032fde41864e73fe22c49894ed9be6f0b8f3797cc5cd371bb4ec5ad6b1c38b0d9a5f40b4317add86d043c88d301503dd278adb61b268815dbedf2]
private def sub_c_0_2 : List Nat := [0xbe3b81b00006888f125069db29577fc4abce8480c3ad7f97db092f38f2eb24104508a0034320e3b64e73fe22c49894df3785c79bcbe34dc6ed5c9465fbc830f1734ec5ad6b1c38b0d9a5f40b4317add86d043c88d301503d, 0x2f8d371bb5725197ef20c3da18b9a762d6b58e1c586cd2fa05a18bd6ec36821e446980a81ee93c56db0d93440aedf6f90306e0111b8957694115b005b076be607088414cde8e8d80a11289b9ff08a0003640180b82d80a91, 0xb61f01d87f5f37c5da0bb26ed29d32087da9faf12e9b183621aa64ad160d5cb4a0004df2fc93bb24a979eadbc45d5d30006881b34b87f5c78b83e05b66eafaf592a66d24da5000d0c838ed939cff88b1262537cde171e6f, 0x5c78bb49e6f716dd9a20576fb7c8abb4a802ec152e0b2a658c9551d74d1ec6a1a535ee71cc8cb06f56eec8a766d786f59836940005d937394e980065fd0c76dbc2d85c79bd6d5d76981b34b83dbc8e2dbb3440aedf740e2e, 0x69d8b5ad63817addb158da6d86c9a20576fb7c818370087911073712b60a8221576ae4a32fde407ad30618452e5c25a5069db29577fc4abce8480c3ad08a003431dbcff88b1262537cde16c65fbc830f686446981b34b83d, 0xc702f5bb62b1b4db0d93440aedf512e93be40a82220e6e255c348c54ab3332fde407a30f84effbce849d683703121af0dd54ae4690b4182ea468006862739ff11624c4a76cdf3785c79bc36697d025f1a1e2ed26e2da6e37, 0xdd9da49154b82c53963a3b56d42a85001756f0e5f3b6de0366975c79bd07001008ab1abbb45f229db05d466c010000bb2eb405ab80008ba18ed939cff88b1262537cde171e6f0d9a5f4097c6878bb16b4dc6ed69c5b4e, 0x197c366975c78bb379ff111bdcbac0ebc40fd6c2f4bd77659b1ff0004dc5dbaa8027fc2d8d874c7fc0065fbc830cedb785c79bdc5b760d9a5cabde10080dd428bb26e5d5d540173416c6c3a600800152af9394ec0b1baa, 0xd26e2f1c0bd6ed8ac6d36c364d102bb7dbe4113848306e010f2202a41cdc4ab8043feed248aa5c16be4b1c7ba3a350d2f0a732e700c0cbab629d429873077895f00400197ef20c33b79ff11624c4a6f9bc15735eadd6c285, 0x2b610c15157cbf790618042a6cde00bb481c16c1d8bb5b0b69a5018a6436026c4806e9faecbed410010000d434afb5cf8d81e74740c000cbf790619db2739ff11624c4a6f9bc06cd2eb8f3797c69b8dda762ec5ad6b40b43, 0x56eb6002000be5005da03b0de2ec9bbf87b5115096fd34b0d6990d806e003431db2739ff11624c4a6f9bc06cd2eb8f3797c69b8dda762ec5ad6b40b43d26e2f1c0bd6ed8ac6d36c364d102bb7dbe41138491a060dc107371, 0x92e0dc0011ad0c4e73fe22c49894ed9be6f0b8f3786cd2fa04be343c5da4dc5b4dc6ed3b16b5ac702f5bb62b1b4db0d93440aedf6f90306e010c150442afc240203754b82d7cbb02c6605d351d9091ed41445425bf46a365, 0xc5ad6b1c15754b82cffc7ba642ec9b9a750578c61a7e35e3b88b5d78246644c4c4720058ff800bce57a6227e00089749df27162f5bb0dac6fa07430d434a12b7a8a71460901baab1764de6a4564c0471d310c56a7fc00445, 0x5e46656fae8a8443000137176b8f37b8b6ec36836697d03a18aba60428059cd0d850b4c8440f3077026003df218ba48600026e2edc58d8a64729412b554d75ef4af2239545428000cc0f51fe86cff88b12625d277cb1bb4e, 0x4dc5de8627276f3fe22c49894df3785c79bf1720e6e21b34be812f8d0da6e2bc6ed3b16b5ac70e2c5eb761b4db02202a0866c9a20576fa4680203d2507fd1fa25d277cb221571a83b8870051864321a8d8a640ed415d7, 0xaedf512e93be410f2204441cdc4abc3550a69425434dea0908f11cda7366ecaf208a000abc351b0de171e6f7161b34be812f8d0f3fb4dc6ed3b1762d6b58e05eb76c56369b61b268815dbed32505064af27e11150974285, 0x7a4a0ffa3fd277c8ab845bce8500b1af734a086c532095bd64311c5e4f7c228002184dc5de863b64e73fe22c49894df3780d9a5d71e6f2f98b9a6e3769d8b5ad638717a05a18bd6ec3681500407a8fc8d045c56db0d9344, 0x68815dbedf2086110c91a708a30c02de3334a08fa5325219094bcb908a000860bbd0c4e4ede7fc45893129be6f0b8f37e2e41cdc436697d025f1a1b4dc578dda762d6b58e1c58bd6ec369b604405410cd93440aedf48d004, 0xbe410c1504441cdc48d00447e0f4941ff08b24555963303115096fd460141aac7b068129c93bedea47002000235a189ce7fc45893129db37cde171e6f0d9a5f4097c6878bb49b8b69b8dda762d6b58e05eb76c56369b61b2, 0xc88d11a6057062955beb70be5c09087090091cef384574c16cb1bb008a0009b8882eb5fef098708a00343139cff88b126253b66f9bc2e3cde1b34be812f8d0f17693716d371bb4ec5ad6b1c0bd6ed8ac6d36c364d102bb7d, 0xd2fa059de37686e2dc100ad278b73fb4e6b58e05eb761b40a82195108811422800c559bf3a697d02cef1bb4368c8f0d3992495b372fde4717a3405693c578b74c67f69ce01ad0fac70d085e9db6ec369b602a0866c8ad83d, 0x3e836c0065f4789282f008c88d3032845482a34438450018ab37e7468c114be1b1d34de34c6342b38d5a734f6d6da86e0450019d1a362acdfa5f40b3b08ba971a1596bfa64bd63f6f036f163426e2e00f08450018ab37e74, 0xd60034dea5c559bf3a346d305f34be816778db16ea2cffa81ad638716d0c5eb761b410c6de071f4d0b15b806d86c9a20316e084349e8d3b615dbedf20540f422045176674c55d332eb65d805b076be40c0dc00069cc919a, 0x1f3bde0085b0774c80c0180019d34b80ac5ba8b3fe2acde1adad68dc4589312e9ad02d0f49a5ad30d347d3423b6e2f1c0bd6ed9df158da6d86c9a20576fb7c82270926e2edd53a680216c7c8005ca1ac358000d63e4bdb3b, 0x881172f9a7324905468dbc0e91c6e4b9530a4aec16f5b20600c000ce9a5f4680acff88b12625c559bf16ea2d35a4d2d34d0d6d6b1c38bd02d0c5eb761b40a81e9216858adc06776d86c9a20316e0840ed8576fb7c8218bb, 0xd27a359d8fa68476dc5e36c5ba8b3fea06b58e05eb76c56369b61b268815dbedf27000c5b802a0894c81dc01c163e4b95425223700069bd4b8ab37e7468da60be697d02cef1b62dd459ff5035ac70e2da18bd6ec3682182a, 0xd1acec7d3423b6e2f1b62dd459ff5035ac702f5bb62b1b4db0d93440aedf6f902a07a110228181b8a947cc01334924ce98a07774e3b197030000d399252190a5ca9753181d238f9001a6f52e2acdf9d34be8168da60be343, 0x26e2eca716d995bdd37ddd64185af7e153e01f19a4e1bdc85d814062180032fe2acdf9d34be81716d1b1b67fd378b74c6a5d45a80be35a676d0f1c0bd6ec36821e44030d300c000d37a971566fce9a5f40b46d305f1a1e93, 0x13b32b0b26f14301af730223c001a664426e2ef1566f0b60683e5f1bde7c9904c7bba9bc8d000c559bf3a697d02062f2b3e4b4ddf5c6342b3a771fa24c58dc75b0fa67f97ee8b4cc88e2f4d1546ec30107b56dbc97378045, 0x6ce4336f91a23c946f861760294ef8dee60443000018d718d0ace3fcbed33226f0ba21149b8bbce9a5c8f0682500f5d81462c44a66391e000d2c949290004dc5dccaaaa080b13b02500009b8bbc559bf3a697d030051f820, 0x2b39bf4be81717a6b4ee3fc58891b8eb61f4cfcaa37f6ec30341830218dd0e19be6ac4300062acdf9d34be810317959f25a6efae31a159d3b8fd1262c6e3ad87d33f717a68aa376181a0d2e65f699913785d141ed589c6de, 0xc7f8b1b8b8b6ee8935b0fa67e551bb0c06ffa0c182d46ac4e1b39be6e8430b984526e2eef9ededbe46b71301be0b626514e0f84a08d000be68912d1371769450fdf09e4c055a337ab8468006740317959f62a4b4ddf5c634, 0x14e332f0b5d6b8a186525faf870c00388194328001371765ea6512843c5ec001371773289414e2500034b83d5b0fa0bd00026e2eca316298e544006742a6cddf611e0018ab37e74d2fa040c5e567dae74d25ad71a771a159, 0xd718ab37e74d2fa06f2b3ed73a7486173c685671fe2c6e2e2d2d377449ad87d69a67e551bb0c06ffa0c182d46ac7c0a88bb37cc043e11e23497022e5f26f005d841e29a5edf44619c2b6879402baf0f1ce30256a3628551d, 0x6485d8df1992ae26efc2175d5c9b2a65c210435fe4920005da1f6ba3308dc4d43e0003e19217639e2690b21c46dc9e0748e208882f53370b10f8005cae20738e70004dc5dc1e29b328ff800c359aaaad043766ec00018, 0xd060c16a3563e0544e18451766f98087c23c0f6b104b2347fe3b520c843604ee5f145766ec1bb56a4e12e137995454f521f4937b20333943e0001865fbc86485d8a7bc2a197a2ebbc4925aeb5c1ce55a2690b72708443249, 0xbd4ce59c5e23860006c62acdfa6b3a33ecbf7934baebbc298427d9f6dc5746fc6315a30c99a8500039c6635d4920000c6b8c559bf3a697d037959f6b9d3a430b9e342b38ff16371716969bba24d6c3eb4d33f2a8dd86037f, 0xd2fa06f2b3ed73a7486173c685671fe2c6e2e2d2d377449ad87d69a67e551bb0c06ffa0c182d46ac7c0a88bb37cc043e11e234dd022e5f26e70c1e9bbac4ad44e84b145762905d91b07fe3b21f40d7a6ebaf34930e1cea85, 0xbc84dc5db013e01f08f1c3c638510f6cfbe97d4bdc619c236043dd807a94d6cbe4739766ebaf343f7a930d769a83b0bd800ce9a5f1566f14f786f1339bd2ad68e8cc50cd72bb25f43e00120a8d10e21c00018d718ab37e74, 0x5a8d58df3742185cc229371765eef8ab53e46eeae4c707a54c0d4017c98c4bd8002358ab37e74d2fa040c5e567dae74d25ad71a771a159c7f8b1b8b8b6ee8935b0fa67e551bb0c06ffa0c182d46ac4e1b39be2185cc22e5f, 0x1b045eda15d55905192dc3626c46e5285000e65c8ed543e001c40b21640009b8bbc6287a709c3000d2cdb1b600046b1566f7160633a5e567c969bbeb8c685674be81d73a771fa24c58dc75b0fad34cfcaa37f6ec30341830, 0x98ead6f8a3837d3a59b85b2a24e1b3a3a6e997ef21a73245e9f44e1bb0b687914d3a775ef4ba36722c924dea6bacd86fdd56dc40008a1f0f00e142c49daa794d9ce08e6c1984a419616000617a0018633480c0180034d38b, 0xcbeb62ebdd8bc869dc883850a4ce249b350a0009b8bbdf9b54aecc45580033a69707a4680c6b8c685671566fd037959f6b9d3b8fcbda17716969bba24c58dc75b0fad34cfcaa376180dff418305a8d58db1c3176430b9937, 0x319d2f2b3e4b4ddf5c6342b3a5f40eb9d3b8fd1262c6e3ad87d69a67e551bfb76181a0c182d46ac4e1b397b07a6d85d90c2e64dd0bcc756a5442da382345ea0f3c81e4b69d18b26bb7c4df4e966e8eaf4b39bd4cdaea900, 0xc7e89316371d6c3eb4d33f2a8dd86037fd060c16a3562f66d85d90c2e64dd0bcc756b7c51c1be9d2cdc2d951270d9d1d11acbf7901e97a83cf216c2da1e575ef4ba36722caf535d66d754802ac722a143c17a0018ab37b8b, 0x2e66d8a88bb26e85e6385b23470c229be9d2cdcbd5623fea16f565fbc8f9053de10f0eb50a9b315b0d50f8d81a94810a800cbe811035d856e0033a0a266cf2142800c559bc0c674bcacf9c5a5a6efae31a159d2fa075ce9d, 0xbd37c5ba1929c274d0a84ba4036148438164925aecb41be031b74b196a04581d800180031566f7160633a5e567c969bbeb8c685674be81d73a771fa24c58dc75b0fad34cfcaa376180dff418305a8d589c3672f68e91c10c, 0x8710d4702150018ab37818ce97959f38b4b4ddf5c6342b3a5f40eb9d3b8fd1262c6e3ad87d69a67e551bb0c06ffa0c182d46ac5ecdb0bb2185cc9ba1798ead51c1be9d24e1b3a3a2a216c8d1c308acdcbd5623fea16f5339, 0xd6c3e99fb8bd34551bb0c06ffa0c182d46ac6f9ba11a2f685cdb1c308a430b99371768e274b372f558a63ab5270d9d1d1510b67fd42dea6737a55be5fbc80337e6d5559312f007842a362900d4096e710f8e00180009b8bb, 0xc7f8b112371d6c3e99f9546fedd860683060b51ab1be270d9c8d6442f68e10b9b647531e749510b6ad59b9c32f5588ffa85bd4ce66ee48648032ec80c0018a80c6b8c6856737e74d2fa06f2b3ed73a771fe2c6e2969bba24, 0xd240600062acdf9d34be817160635c6342b2031afe3fc59901b8b80c82a00f0aa4d6ed0b4937f181ae75b356d6a77c7d37a67e8a16a00c0000635c6342b21172f9371778ab37e74d2fa05c5a5a6ef7959f6b9d35a7486173, 0x2f4001a5a5e2340012a251deb744546d32180033a346d718ab37e97d02cfb5ce9dc685671fe40d6e301c5e2c700a9349371d6c3e99fb7f1bed713fad46ad9052e9e126e2ec3291eac56a928a1ebe611400137176785524e9, 0xd02cfb5ce9dc7e51b206b7180e2f16380549a49b8eb61f4cfdbf8df6b89fd6a356c8285c0d1383c2dd341a5d0181148617ac8b910046de0bc4a0bd0000340309be2acdf7cee89ffda646a4a3b0150b9b0733504776acc999, 0x7160600d3ecc81adc602a4d25ad87d33f6fe37dae27f5a8d5b20a17bd8dd341a5c0184dcbd2d85b477eebaf2332800f45d9a0095053c02146198bd0002345ee624dc26277c001e83cd768bd800ce8d1b5c6342b38ab37e97, 0x7160600d3ecbd9adc602a4d25ad87d33f6fe37dae27f5a8d59ba6830185e8b99743beb6322e44dbd8559adee5d5c00cc9e89f85e8005f3c93913246473be0031567468dae31a159cdfa5f40b3ed73a771fe2c6e2e00f08bb, 0x184dc5ddd13bf91f0691ac91946a6e4c4bc7a0929b53cd79acf8ec0b4a9871133a083c8333a05be001728e21c40009b8bb98937098a5e0005ccba1df42a0031567468dae31a159cdfa5f40b3ed73a771fe2c6e2e00f08bb, 0x8c6360a0ae8000506bb21e28200239d7629a5040066acd3861c4924282572621240018ab37e74d2fa05a333ed73ae34ea15c89a6b1a159c7fadd2ee2c6e2301c5b80549a4b5b0fa67edfc6fb5c4feb51ab1386ce785ba35d, 0xdc2ccd9b6f515029d0aadf0ca721745d9606b68ddaa69f48c6a5e31030002ebdd95e4c0c0011a4bcba0003806e39bcf41b55d1548f31c8bc775e8d6d55b436099d4b17072000371cdea98711bbab8b6b035d72483b08d1e6, 0x6678559aef5bdcce9756d3bba664f44fc2f4002f662acdf9d34be8168ccfb5ce9ad718d0ace9dc7fadd2ee2c6e2301c5b80549a4b5b0fa67edfc6fb5c4feb51ab1386cf903209e16e8d774180c26e2ec0c01a42efb0bd29f, 0xc58dc5c038b549a4b5b0fa67e785bf8df6b89fdba2d4d6e301ab6dd0305eb206413901f16c333c8a1156f8000117cf6f05e4a2b60941280019bef8b02401be444174c8974af85ee66a7200038b2e6220ba215c89b7af82d8, 0xd2fa05a333ed73ae34ee342b38ff16371700e2d52692d6c3e99f9e16fe37dae27f6e8b535b8c06adb740c17ac81904e407c176116e89df5ccce7073352f776a801996940031566f0199d34be8168ccfb5ceb8d3b8d0ace3f, 0xd2fa059f6b9d3b8d0ace3fc58dc5c038b549a4b5b0fa67e785bf8df6b89fdba6b7180b51ab640c820336e8183901f0bd69a4ba4e1b3a3a2519116faea26e2eda5336deb7652cb3a5cc6ed53552b3e84dbd000c559bc06674, 0x67dae74ee3fd6fa692ee2c6e2301c5b80549a4b5b0fa67edfc6fb5c4feb51ab1386ce8e9811e16e9b740c17ac81904e407c1764a3222df6f4b6af4b39deacd9c150033376aebae66f4000f417bbaee080067468dae31566f, 0x68dae31a159cdfa5f40b3ed73a771fe2c6e2e01c5aa4d25ad87d33f3c2dfc6fb5c4fedd35b8c05a8d5b6ee8350a28a0f3e87740012ee6fdeb7652cb3a672b9af0199aa567d09baa0000317567468dae31a159c559bf4be81, 0x7210544a89500045c8b470792002f807cce8d1b5c62acdfa5f40b3ed73a771a159c7f8b1b8eb7180e2dc02a4d25ad87d33f6fe37dae27f5a8d589c156d06b98ae5da2dcf220e1167210544abbe000e24ae15c0017c315674, 0xd3497716371180e2dc02a4d25ad87d33f6fe37dae27f5a8d589c367474785ba6dd0305e8a8e40c827203e35d2ada0cd3937176169531991c5819df34cbae1948f16e4f5755e43c912bbf36ac499a8360d2d1daeca184a800, 0x1bed713fb745a9adc60356dba060bd640c827234d25d270d9c9b8bb12b401df1e8705818b727a1d9b5499db41b0a82380b81a91cc4a8004626d6803be000deaf8644018bab3a346d718d0ace2acdfa5f40b3ed73a771feb7, 0x549a4b5b0fa67edfc6fb5c4feb51ab1386ce8e98100cc81904f0b74dba060e407cd069704aa596737a60333414e28c4a8006f57c0062eac559bf3a697d02d199f6b9d71a771a159c7f8b1b8b80716a93496b61f4cfcf0b7f, 0x18bab1567468dae31a159cdfa5f40b3ed73a771fe2c6e2e01c5aa4d25ad87d33f3c2dfc6fb5c4fedd35b8c05a8d5b6e81812bbd6ecb3ada62540067468dae31a159c559bf4be8167dae74ee3fd6fa692ee2c6e2301c5b80, 0xac56a90f3aa000deaf800c5d59d1a36b8c559bf4be8167dae74ee342b38ff16371700e2d52692d6c3e99f9e16fe37dae27f6e9adc602d46adb740c17a2a3903209c80f9a0c9bbaa774254ffbc8047186d51a55415b44a800, 0xce8d1b5c62acdfa5f40b3ed73a771a159c7f8b1b8b80716a93496b61f4cfcf0b7f1bed713fb74d6e3016a356dba0300c17a2a3903209c80f89749b8bb604deaf864412b9159206523d9226eb39deaee9d516d47ef204a800, 0x11b728e286a4f9094bbe99a95bb6a949946fb40000852f90b6e6fc4c928df29497d20014864252f635f28006969ad35800d49b45256d987c68df20d7dee169530e2a38a1abb6fc8e4eb36709a82af7c003cc762965bd000, 0x53bde6a2a6cb9472bb2867f8003525f36037c199ee901195f2c615dd58591cdd4db8f7e00829deea98714c64d6fb72e6fb8ef111430d7a4ef7c00008caf962f9b01be0ccf0aeeac2c8e774edc7da35e2243cdf6361f6800, 0xcb185775616473751a4ec531dc0f7666f5b38bb1b25a4a3a0540b3f7604d4056342b3ad73a33e7178ff16380d34551bb0c0d07c1f590305a9bcca7edc12a37dae35d2acde8546d3baa7f8d23df36684a4bbfc1aef7c006a4, 0xc84a5e51c15000a7a3e24282a001a499632b71a0a0006030037e2124c8f965c286da52bd250e58e4eb367193135102048009a87d4fcccb80000133a6ab909a80034b4ce99c003e4803b65fe000d497cd80df0667ba404657, 0xe0ef7dfe0a8813755ef800d497cda4808caf961731fe349a0540b3fd8ba0c182d46037c199e1526b8596cee9dd48e6ea14fdb802b1a159c7e0a77be0b0b4a98ccddd98cce4ba26b4d5024d98ecdab0520ac0900105525474, 0xc7e51b39281c6ccff7993598c4d40034b320640006a4be6c06f8333dd20232be58c2bbab0b239ba9b14c73490158d0ace3fe07bb337e2ed64e2f40e9a5b39d31b6b5c58a059f25ade6945b8b8067eec35b15426add860683, 0xc685671f946be6c06f8333dd20232be58c2bbab0b239ba8c08a7edcd8a638d494e3545b49ae811559bd71e2ad89aa1b93812f2cf7550564b4559bab68d53b307e6836804ae635935c5b4eeaf051c84d4003492c402b1a159, 0x88c760006a43219bf1533d6677547238a1543f1a06a80acdd5b46c4ba802b1a2053b0d505e35123237dd085a3545db7bbd2354003379900158d0ace3fe025461f4be35400171b01674b8b725a8da26a4006a4692640b100a, 0x6d17cd80df0667b312d8aadd385775616473750a7edc69202b1a159c7e5d970ef7c16169fd3a136684b8161fddc09cec47b1aed4477cc64f1054fa9f99969c5395c64e2000046dc86a4348b913dfd03cc2c150008486c65c, 0xdd20232be58c2bbab0b239ba8c08a7ec531d9bd71b8ac55b11b93811545e59e9b036296b54368d54158ab375d53b307e6836804acd4ed3baa7f8c58e43186a9fe271e03b476ccc735400352008caf960ff1b1361b14c725a, 0xde731e74ef74b25ea50853000d201602c000e2460e3c6e4e05081c13bc0b31eb790a60b00066b71ae317225a37cdddab2a4180dd829800c5c14ced8d9700d481602c001a91ef935692640b100ac685671f946be6c06f8333, 0xc59ac99fb3e4b5bcd28b802a8d9dbb0c0451a0d6a35637cdd1033fc15014c5ded994214c006a4d02a059fb49ce58d8056342b3ad73a33e716e2b1fe2c701a68aa376181a0f59029151b14c725a6ce8a16a35637cdd016371, 0x3490506fb5d1c4fb4d9a1282a36400008db99736c8d33ea7e77dccb9d49906080069024849000d497cd80df0667ba404657cb1857756164737536298e69202b1a159c7ef7ca31623204d4d538bd03a6b3938a5039d31b6b5, 0x1500a769daa3fdbdc4905a54c666637004d69a8ba0c11b292834a4211c84a2308e000fd9f8b2b11d70c47000d480232be58be6c06f8333da67f9a480ac685671f94fdeea9a6326bdd58570b2394d4304a3199babb7250c09, 0x9712cb3980c248006a4be6c06f8333c2d8544fa8167ed24056342b38fdc56b2ce58d84f6b567d9bdc5e2c701a68aa376181a0c186c531cb51ab1be6e8819b89384b80b128ef34b4198106e901195f2c6ea473750a7edc, 0xdcfbc047000d497cd80df0667ba404657cb185775616473751816c531cd24056342b38fc2989e0401984fe72714a071b6b5c599bf5933fde6cf9c038bd34551bb0c0d060c16a35637cdd10308e124fb05db7a28c58a63053, 0x667ba404657cb18570b239ba8c0b73f01de0b8460800d48c07751e40a61fc3e62e693a3d9eec55c6dc9c0ec40158d0ace3f363aa355156d523f1a062f31c5e511a116e67cd2d5f3be0ccf74808caf9630ae164737536ca0c, 0x667ba404657cb18570b239ba80682da5a3539c84f88e183b442f4c77a5bdc47000d48c07751e40a61fc3e62e693a3d9eec55c6dc9c0ec40158d0ace3f363aa355156d523f1a062f31c5e511a116e67cf41a5ace5a06f9df0, 0x6ebb312d89f605b706fb6d07875c4706f7f4e87811191afc05aa4762ec814c598c7a49c447000d48c07751e40a61fc3e62e693a3d9eec55c6dc9c0ec40158d0ace3f363aa355156d523f1a062f31c5e511a116e67cef9df0, 0x7a49c460800d48c07751e40a61fc3e62e693a3d9eec55c6dc9c0ec40158d0ace3f363aa355156d523f1a062f31c5e511a116e67cca7df3be0ccf74808caf9630ae164737500d05b4b46a6ea8e4da67fb419b06d19cb40856, 0xd1ecf5c0ec42b38fcd8ea8d5455b548fcd079cb408566ea6c0c71794b4da047351178d5102b40c5e88d08b733e653d99ee901195f2c615c2c8e6ea01a0b66a6ea8e4da67fb6625b13ec0b808c12ecb8437bfae0c4d4c598c, 0xce58b8bce8113eb8f47ec44b488db938167a6c0d8b68d51aa82b156c5edd754a5bd983f0d4e83680845b99f311cd445e35440a30768ed9e0531df7bfadee16829800d49b1580eea3c814c3e62e5c6dcaf9df069202b1a07f, 0x74adcd038c1dd6d505e1096a2304006a4be39c83f0aa7d6ff19b820de13842d08e74577c6191aafa304002e555a238006a429e0232be58be7b736298e69202b1a159c7ec06f86ea66785774e16473750f20530b60683e07f, 0xd4814f72def6417cd99e17be2c0af7334ba4ce77514f011b736298e69202b1a159c7f8db3962e2f3a045507e5c7a3f622234a0dc9c0b3d3606c5b46a8d5415853156c5edd754a5bbe43f203e83681b4434ed987c95d089e0, 0xbdfb9581320667baaf76176697499c8c14b5bcd1c179c559d35ae2c13b9bf5937767cdc5c5e81d34ad75b2815c0cfcaa3764b8303418305a8d5a856f937c4e10265cdb2dd1b3efbdc482d29ef00b4fe5ef23145f77c29800, 0xc32e00f2000ce7794eb800d62890e0800d626a8d5000ce7b0cd5000ce78d8c580026b875a914f001b089a800c3a3646c800ce65506c800c32dc46b800693a68d866fd88304006a4d8a639a480ac685671fedcbe653c29df1, 0x13532e532aeca11720001764de624dc110ab4006d1db33126e08800e0033700600f90c03000d6284d39000cea53d3518b67c75d38800ce253c0518bd686a8e0edac4e75cf20c1502b506ca286ec30135000c3ad5914000, 0x1995aac608871a0013ca73b1ae300000600b9714864252ede454a794e7635bd0009893a44437900001803edc83c535a94c39b03c9a9000be378f2fedc00b7db0941e29a6511dcc33e85b9725338b43322690d22e44e15b52, 0x53612048000158d319e3260201b6e005922518b137a8f669520a8d538e3454bf63a6de661cd83f333e60ac371a001ef948292fb63c3f600186b34a1a7da0030d669cd8865ef800602de86f80600ae31bc8d398b38075436, 0x6ba37db701100eab5a938d8138c50f5f4beb1811e97f9b0c31d8c774a8a137ad760522c40000600ecfaf8c0971b024006a40158d319e32bc797f6e005c6287afa5f58c08f661cd8618b692a4a8bd3bd5420366732c9e0946, 0xbc797d006727159bf4d199502cfc58e9fc5ba8858800d499bf4d38bbe21f33a0adbc797c036dc00a02b19e36c6856719640d6bacb1633e6e2e002c0b12a9ad9bb25c4ba303418305a8d5b209be2707c115a13368dd1b38af, 0x1542b6f1e5f6a587f116abc482bc823666c2155bab7ed0f9fb1463bc4c559aa6832763edb8055001a9058e81cde3df193520158cda9000d482c740e6f1ef8a9718adbc797f55ea215e411afb6a6b38ef3e9b16d0d48000ad, 0xd48154d80b1d039bc7b8aec38dad51b7ec5ee0dad63b15c003520b1d039bd718aed179f9b78ae001a9058e81cde3df11624154154d83446798a1b5e26546dd5bf0ae44d8bdaa13a380d4db80fb15c003520b1d039bc7bae3, 0xb1a2c4006694e02c00062ad1e5e59e8b015c003520b1d022ab37e2a0aa6c05768f2f2cf7580550002bb52b5f15c003520b1154154d8344679a07378f7c54b8c56de3cbe2b9bc38118089314e7d37cd65b7904274d6057000, 0x83c22263ef928d244e0000c622e09d800c5d8db37b8b6ec974056342b38ff16371701adaf8ab5bc601b6e0051b6350d2a4151aa70589043473532e57f11159eae15c6752b49d000152e3082000db80154e28d48274cf50b0, 0x716dd860356c826f92ee2c6e2e035b57a3802a53c937da29cdf2a702b9599a9588ae359161a7000130667ac36a4002f8e6f56b2be5688867557138000c5c02b1a159c7f8b1b8b80d6d8daf8e6f56b5d86c65c87c4ee6a4dc, 0xc6d9d19f66f716dd860356c838b1b8b80d6d78c036dc00a4e9381d33d4534583e56cd5fc446f9acf2a0ae13a001b70a6937da2b0db3000db80150f1d33d42c1f2c7b482a354e58d586000056342b38ff2062ec6d9d19f66f, 0x9a93632e57bafece4446f5ace571b5949947294a6313ae570cd41a80015c6b7b186d60031762c6e2e035b606be39bd5ab8b60578ef32f100db70029d33d4534583e5af75fd9c888a15be76cac34e0000056342b38ff2062e, 0x950160006dc00a90546a9c208700006a40158d0ace3fd6581af1de65e38bb5ae6fd02a074d636ce8cf82c33f7178b1c01546ec303418305a8dc5ab1e6be3903209be6e87c89d1566dc0475b65f00db7002a7038069546a9c, 0xc6856737e2ec7fad5c5e81d34ad73a636d658b32028167cdc5c033f0b05535b3764ba303418305a8d58f364137c4e115a136e8d9cf90af462d40630df6dc0449d1563502a53c9374e6d99f29c0aef5e96d335acd418ae41e, 0xb1a8d71b8ad03a991713ad598c0d88aed502ac2c000d4816351e2a15b78c2ade6d4c8b9a2b8ad02b8f53b7815dabb45e7e6de4e80005815b78f2f9b0363aadb40af15c003520ad0ab81af8b02bc779978e5fdb8014050ae, 0x3df150bdd83a3cbcb3d17e2fc000bb26e6a36e13b00c9c02f6a5d4c5cf22d3e626000cd1a7324a43212979729c00019a34e648869172270acd4000cbe798761e8bcc4e8006c531c6d5390588682b8006a415b78c2ade6, 0x6fcd646d366000e2b5eb441ee565719dd4205f5b936a05b8fdb3000714a89bb6c66dedf8ee9dd000e2b5eaa21eed005fb446cdb04906ab2fadd86d37ed202fc0038ad7ad005f8f7c5402b19e8fc64cf46e8fcd51b1b55366, 0x2aa0017925b460ff89f000d481d46f000715af47be2a6883759eb41d1e5f89f34969ada5bb3401b43740038ad7ad107bae36cdaa06e93f6e4d08ad1221bcd6f14155d4d88b136241ba001c56bd5443ddb33401f8ddb636aa, 0xc5db13392a20158d319e321764dcb99766997ab2f9e266ccd66a0147baaa5734fbbe2801b3000712aa5548006900500a000c359a409012001a903686d000b943686d001a937bb5b000b956dadb000298521df2b400352068, 0x82a0019b333bb378d4faae50d056b321282a0019b29fa334d143415000e20e59cb0014d23bc091b1050000d434ae7e04800c5c839c634cc16b75053ef71a003391e2da6cdf229dfde41f8375f17bab99c6000d481f83f000, 0x37d8db176725444e5a33640acdd45fa0ed558bcbca236e7baf226e82527cf626902fada2f91e0ba00b56a68fd7ad9a4cb8d666cdaf54035c4b859ca0d0fc77ef8e0b82872db6c153c41b9ed366000cd999dd982b786f02f2, 0xae716d955cdbb0c95d380071078cf1800d7b0543b01586842c8b4238b620d8309764ee9dd380027ce69ff1174250ccc99eeae7054003883dc7b800519acc84a0a0002ecce4efde9c161f9d8b8d00002b1a633c6456720641, 0xbb4e340020ec5edcc5f9f3bd4cd8506ebc89af60387ebe2e9da665f0dcb989f5da74e0006620ec5edcc5f9f3bd4cd8e589e141ba3758fcd7ab75056d39e3756f1dd74f2a1a0a0e455ce9cf19b3dabbeb6b3fec85c383b015]
private def sub_c_0_3 : List Nat := [0xe207f0fe0004e405634c678c8ace40c826f9b220ec6cd071768fd88d1b55672544159bae902fb8bcbca236e672db68df6cc1304f0a017fbaf221293e6da2f95d0d7a0b5c6dea66c56a03ba70fc5cef8b4ccbe1b97313e, 0x6c8159ba8bf41daab17979446dcf75e44dd04a4f9ec4d205f5b45f2d1e0b5a0d556cc2782651c396db46fb5e71b2645d9372e65d8efb4cbd597cf13369a93c4a10141ed0f23611621c3f866390c0ee6af88995ee802e0b66, 0x34e668583a758f33ae21eb3d8bed696019847b9638007107b0f60006967acf5800b2b305691b8b11348dd1938f4e9c0066f9f776954b8d001ba0f14d42351b1b30e76cc00005634c678c8ace40c826fb1b62ece4a889cb46, 0x2b38a9c52e30da83b743411f83d9a033c4204fd0417d2fda09b7ea868a0bc13b810aca906fb756bd741bd9be932da05d99234fb3c5e6c1c7e049b9b6671a8c06f200be23317346c2350d4712c77ba014260c3a321b4001ea, 0x34e4dc5dc5c86a74cf512558f1f3871ba874d98003ed16a6e21cac70000b403645bc797f7aebd18c30af30de4004faf89552b4c0706ed78d8cd16da0728d1383686d000cdb05ee9c88d33699e2c8a77d9ab5b7179bc7bf0a, 0x5bad9b98df2fad45b917300d914efde3cbe5db7a8f721c2ec9b9a82765ac672700bc668d3b61be496e22d321ba2f1aa06d6cc5088d3a787919d040ccdaf7c4533020fd01c6e8003a67a963c7ce1c6ea1d3a7000438cd1a8, 0x1b436e0db626e2b5eaa2c54b8ef1e5f1764dcd413b4e017b603756fc2ff3f6901f8cf0bf17d68a96b5dec86d17ca992846da3746e800714a8b686dc1b6c4f6037ec5f8a9bae90d7a3f19e17e68a88d718bfcfdaef646a8, 0x98acd959cb5b1656d070007108b116000452561a2158001a9348b61000e29510f7d28159a1140001b436e0db626e2b5e8f7c54b8f1f0dd67ad0747ec16c20b7541b2280cf1a11211ba00347b8a5c7a39b96bb28015b54361, 0x1b6c4dc56bd5458a971de3cbe2ec9b9a82765ac672700bc668d3b3d6825dd071bdda61535e1406f0d873c92124036817eab6b0d6b1d6926de5f4ba95850476907edd68950e9923a4588611c58ab0874ca6ba79bc6055e4b4, 0xd7677b5e682706778000f7c54e29718ddc65acd0768e6e4e075d9ded79a09c18dd000377686dc1b6c4dc520e6cd8735debc546e0db563941c0007bec1d8ae29512e36f0d852d0fc0a9a486d3660003df60ec51bb8a7686dc, 0x1bae29510f7c54b8f685e3cbfb706d8bb26e6a09d96b19c9c02f19a34f8a7196b3693a9b609decc9a8b50b8ed12a08aba5a6c2d9b5e532240d0515b5a3b4df10c584394e9d53143988838000f7c65acf1538a5c7a39b9381, 0x1b706d8bb26e6a09d85e4e14c9b95e3cbe439b546719839ef8cc76041f9001e339b11ed46f26f600233d84184da800137176508ae125988c4c006bad88029c52a25c7aa0168566e4639bae90d7c2fcbeaa4ba0ded51800, 0x5443dd71ed0bc797f6e0db21c2ec9b9a82765ac672700bc668d39924b488f603756fc2ff17e90d905f75436805b7c92dc456e4b5299211508dcf5f8df6a22f1aa31374edec8d01a28d170630c2bcce4d00040be308d808dd, 0x34a90546c605382c4d1c3742e51a48df6c246525cc150004dc5dc6798e39dc18006e44dc5d9422b84961aaad18edec0065f26e2ec579b44270d5070005c683b64ea805baa9c0aa31ba3740062a41daeb47b3d2f3b106eb8a, 0xbe2ad58165f0158d0ace3f03485ca311a55aec64c153151914efef58470b10f4408580001194d761100004c39b10b07942c001a9340b8b987361ce3360cc28c33a0ba150b00063183d24611800db8014056342b38fc6d8d4, 0x8ac000056342b38fc0342cda21a76c80787046a1600082a0161644e1764dcd443885800002c48db8b0e2547bbed84a0f19486e42c8b0be85713800631c290de25000db853561ac30003632e290c84a5e1c104890000036dc, 0x2e8b83693e2dca34e4143615274ebb43734a5d0006141a949e410001b197228c384f80a5fec6f001b10056342b38ff1762c7000690b9468b6648b2bb19301462d800be2c09c9c228422262d800da21a76cc388a24692ccdc, 0xcdfb4a3a2e02fe0a611421deac16f7c8284d1a4a6ae00009fdba4dc988b78442e0c89748efdeedbc9ea6a2e0000596f8b0217634f694748990d8bfc229157baf7b0589800054c823a75da1b9a59140035262ece99bf40bfd, 0x67eb51ab138c81904f0b74dbba0f5b25d44c161732f10e679af8b024010b061ed48ad16e37d1a2e982e262e026e8561c6453519100417400002b1a159c7fb135927f5a98bb163716acdd36e9388985972fdf1400c09c06b6, 0x84791627b9cc1a28513000d49b75812eade991241423c8ae73068661433f0ec8000126f0de000c3586f351bc3b3468de000d48d24056342b38ff6262ec59ac93fe74d6acf9c00df6bb97c7f0e26e38db5b8c04539bf40a81, 0x48e41ccdc2b22a001c410720e000d399221a6a303a4722a66e159150006485dd0a1cf14486c2172620440800be7b7ef81282500035265f0158d1ab6ddcb82ecde474762497058683b289af9deedd37c199ae0001a9322482, 0xc89b4da6095ce8d1b5c62acdfa5f40b3ed73a771a159c7f8b1b8b80716a93496b61f4cfcf0b7f1bed713fb74d6e3016a356dba0300c17a2a3903209c80f8d74ab68334e6489b8bb0cc08f083c910229c8ac7073a42c87607, 0xcdf9d34be8156a39dd1ba3000f21f441e7260004ae7468dae31566fd2fa059f6b9d3b8d0ace3fc58dc5c038b549a4b5b0fa67e785bf8df6b89fdba6b7180b51ab6dd018060bd151c81904e407c6ba55b4188122ace88a800, 0x8ad2ae8af25cd7682280012b9d1a36b8c559bf4be8167dae74ee342b38ff16371700e2d52692d6c3e99f9e16fe37dae27f6e9adc602d46adb74060182f4547206413901f1ae8bb22ae4d9a8f27474299d339c1e4540062a, 0x12a545ae956d064dc8a84572608c40daa6741140067468dae31566fd2fa059f6b9d3b8d0ace3fc58dc75bb80716a93496b61f4cfcf0b7f1bed713fb74180b51ab640c83a692e9386ce0336e8183901f0bd12822b9119aadf, 0x6e9adc602d46adb74060182f4547206413901f022b367741140067468dae31566fd2fa059f6b9d3b8d0ace3fc58dc75bb80716a93496b61f4cfcf0b7f1bed713fb74180b51ab640c83a692e9386ce0336e8183901f0bd128, 0xc1b8506a0efa325e8006a4dd59131766f08aec4409151101a36ba2666c147699280018ba8d5520a24540062ec1647aa90810019d1a36b8c559bf4be8167dae74ee342b38ff16371700e2d52692d6c3e99f9e16fe37dae27f, 0xc1bb5e11e48ca35372617a14294e011c8000ec72faeac6c02b1a159c7fadc602e06ac4e36ea5ddea2a369c8b53e496d91d91e43622697a00197f1766fdd5910946f52f40604433aaa44a0006a4dd5911d8c2310229e27e45, 0x6037c5005e6da916c34000d4802b1a159c7f8bb16371c6dadf3a33e180d5b6eb803c3ac914eb64bb9bdc5ae0250c084abb1102454341c8c897cf6f5f0dde5e834000d48ec4343020158d0ace3fd6fa05c5e451117ccefe47, 0x3c3ac914eb64bb9bdc586818631f6e006bccbc9001e855aec561c239873616d0f25b17a5ce0660cf548a98a8c1b4010586800002b1a159c7e51b206c4c5d8db5be7467c301ab64142e06b2f8fe1c58b1b893870037d2e868, 0x4fe559aead46e8d589c36741cdedd38812e68572288100178f2fedc1b64393805e3504ddc191a8b82bc40881000da8ba0681020035200ac685671f91a28d9036262ec6dadf3a33e180d5b20a1703597c7f0e2c58dc76eb80, 0x5085529937642e8ad1c0c0b0963341ba7111b6189ad46ac20400224cf4254000ddc5d8b1c0371c5ba6f4fe342b3acb3a66f545b42f1806db85ac6719a35069f5baa43c29752e229684d0c600df31dbcf4d281d6acfdae683, 0xc6fa869935a1f57cb1c34217a76dbb37d0ae369a236c364204006a40ae15c000ddc5d9d337aa2717b42f1e5fdb836c5d9373504ec0316b19c9c02f19a34f8b75962cc685674fe9b7002054063ebca8904ab3ed34a05b733f, 0x17b4c9bb5f21b4df5b6057364d106e800c3d8cb59ec112b9c9c766412a0030f632d678a73a69f68476c4a8004e0178d4137177b436e5e327636c6ee6fc5ce2d5167410387b14e32d66d275369fd83a79a1e93c57a8b3ba82, 0x390eb41297a0009c0d41371771062b8c435d81ac59c80009c0d4137176578a1cc486a5dc6258bc0c5e800618cd2034068002146b08acea250003351f722a0030f632d67b07533496f0d9171e6fc5ce2d5169f687a4f15a82, 0xd783685f95850455c1a1dad254c9be17e4568e10c344b088e8e99ea29a2c2c5581251104618c4c0d798bd2a95e2720eced34f7b5e5ab3961658ea85b55785e8000bb2eecea811d900162ec130a390000d40bb88230c0697a, 0x8564085b800c3799f3566ccd386a5c9cf19f1e50c8b436e8b61cc7c43473c0061ec65acf6092112a481ad6abd4cd2714e5f1029c02f1a826e2ec9d90e1b6374df620d3d9e92d3580d59cb176826ccd142a20f545af732341, 0x71da85b097a00187b196b3d8397c4099a35069cc913717648355b5a2f5b70618ec86a50d0926416fb38c9c0f16b57a3e47843a2d067c3a2040033561acd86dc67800ccf86b360b41680030de6dc359b333cb919e73c5bc0f, 0x10285d15a38b182237cd6a5cd819535525e54019d1b7000204cd1a834e6489b8bb1870d5096fc4c82df6719381e2d6af47c8f08745a0cf8742040061ec65acf609022f58df55b5ac704080061ec65acf60e6f5c6e2b15664, 0x1ce062638883b20036100ad37b0f79ec531c4dc5da171650e0e7800205b0f62e2acdea8940b3f5a9b080569b31c968298db1764dcd413bc898b1b8b80d6d8d0aceb5d35bcdc5e5f4e0179a89546ecd75a98df6dca10e3d32, 0xd6b8ab37b8b544a0716380d359d19f33f2a9b14c725a0a636c5d9373504ef22371d6dbcf5965f4e017b41ed85a8d58df1386ce6ddba1bf41c73e9928470e37dae1563b24689d4352e81a0db800ce8cfb1566f26e2ee1c0cd, 0xd93aa016b81d54a8f392a20acdd52d6c4d8c5f5b45f2d1f97d3805e3504dc5db6dd7ca102993b1b74c8df800205b08056342b38ab3a69bc599bdc038b545b0f4d281d6acfd9f1546ec6dc601b700040b6100ad378d0acec3, 0x2765e551e72544159baa5ad89b18beb68be4179380dba644380563417eb51aa2236e4845b9cdb989b90b986d0da002f8b011764dc2993bd5455b611422350e2339293e65364ac6b75a280d6de939e000816c236e5e7172e3, 0x4b5b136317d6d17c82f2701b74c88700ac698bc5fad46a9a3d9e9bf1bed79072236e4845b98fccbf7986f200be2330e7c350da1b40065f36f8b8816c9d51aab1782d5c6e076168f67a6fc6fb5e1c4206f3200be22ec9b9a8, 0xd845e52d6c4ce4a882b375d8c5f5b400ac698bc5fad46a9a3d9e9bf1bed7907372cbe1b5732f118d7c61ac4140050a0f4479106b5046f50da000408bb26e6a02993b205b08db979c5cb8f64ea805ae07552a3ce4a882b375, 0x702a8d510566ea96b626c62fada2f937217f74108e5f0bc668d41371764680a4381cf31cb9976c8a77f7aef2dae8219b3e739e2d5c7c1111876400480756230e78000a64385d9373504ec811b7c5cb8f64ea805ae07552a3, 0x5c640b64ea805ae076168f67a6fc6f979d54a8f392a20acdd52d6c4d8c5f5b45f26e42fee80fccbe179730c6be2c083f2003b31922e462de4534bb5d2910544503b03c2003395f10fcc0b176c9d51aab1782d6bdb08bcae3, 0xacdd76317d6d002b1a62f17eb51aa68f67a6fc6fb5e41d7c911b72422dcf2fa700bc4dc5d8532ac4ec870dba641b4f48ec392710929e1bcc802f8b011990e226c5028d078d6c95dea8203680021c2ec9b9a8277910dbe2e, 0x24bb700313b21c36e991f7be2c083f200bcc318f09d98c91737914dba52205027a806764000bb26fb709dec2603818662008711340d14683d255ca4251407dc001a82046df172e3d93aa016b81d54a8f611794b5b13392a2, 0x5e231a1ac412840520f391911068501e10001b4d410236f8b971ec9d500b5c0eaa547b08bca5ad899c9510566ebb18beb680158d3178bf5a8d5347b3d37e37daf20ebe4dcae8223422dcf5ee5f4e01789b8bb3d23b0e49e2, 0xacdd52d6c4d8c5f5b45f26e42fee82d40158d32fa700bc6a09b8bb6a8838369d9103b709d90e1b74c8f0af21bc802f8b011987dc94a1984b2550d06d001af4503357f486800137177078a6c3c4320005d937db84ef615e6, 0x4dc5da1288c2040006dbc63b04086d00040b611b7ce58b8bcaa25c7b2747ec4d50cf416eaa7038bd518564b4dd76317d6d06fc6fb5e0da2f03680036f8b8816c9d51aab1782d5c6e076168f67a6fc6fb5e2f2a8f392a2, 0x14d9daa2cdf8a87bec12f3acf192e3d93aa016b81d54a8c2b375cf5b136317d6d17cb178bf5a8d51b9223d7dad9b9eebbe795f2c05e6057c777ded6037c199e16473750bb70136e00036a700bc6a09b8bb27636e93902, 0xd4d8ab4fe9ecdfa8821b8b5458dda1b5ac703685eb760860002985e676a8b37ae3c543df60eb3d885e7196c9d500b75567a6e4e05518566ea2ff6317d6d1742f91b7dd57b98087ddd26ff72b20de5748db80066acd30b9bf, 0x26f350d3df1ddec0559deebe03fca93dc9b47de63b5b0de169d81818e529d0ead1aca548006a40b4168006a40de1bc006a4e127dc005edc2a1fb70b2080229ae91e100076c9cb78cff888df624c4a76400053d8f87b196b3, 0x1764de1a9020a7b1f0f632d679cb325f30da9c02f52708faf7176a63bce39b333d364d1171ea14b5a275e629682769be6df5445e8909203b2d61ad682dbc83f6eea22b036b4944d73e549810c9dd4c0772d3835c548000bb, 0xa7b1f0f632d67a98ef66471cd999e9b26897cd71ea14b5a275e629682769be6df5445e8909203b2d61ad682dbd9e72be583fc1b53805e33469cc90bba4ea74239e11ab104a96d4df8992390b743bc38dd16b874548001a8, 0x1a900b0160017cd28df0c2ec0529df1bdcc08d900035178c409020a7b1f0f632d67a9b14df3ce58bb5ee645c6779c7689d42d9b5e25a67ad04d91da688df0a9251be185d80a53be37b9811520019cb5ee2e35178c40902, 0xceed981792124036b5e25a37ccf5a0b6f6b5a49ac1dadba83f6f17e6f8d136f9b2a4ea74239e11ab0f220c4d73e6fef730256c3fef8bdcba8c06f8333c2c540fbcc76b60583785a3b2606394a743ab46b2952001a93861d9, 0x3bda9b3217a71da27508da6cdaf12d69267ad04bf1da688df0d952753b1c85bca3e1c33aaf42b16e000d45e310240829df3caf960ff06d4e0178d3937177b1f0f629c65acf53043ce58b8a92a2d7b990ef6a82f5a89c7689, 0x6cdaf12d67937cd6b4933d682d634117e3b5b75a237c365b7e938473c26fef76f5604adaf8b015cd4b8bbb3aa183380006dcaf9613805e3346a0d3992bc67f840902be614cdbec708654b0f629c659cb176d5d66a8b5eae3, 0x2bc6dcc9cd1984b4408000ae9595689b7000e2b5eae3177b5e860252eef7369b362a40033561b020040000b7cbe1b53805e3502ef6e5f30a66dc40ec708787b14e32ce58bb59aa2d7ab8cef6a6cc85e9c7689d42484900da, 0xd88a8b5eb49d4db0b3234fcf2d133d22b4b48bf148abd45a24909201b40bd2e229a64d14da1be6cdaf1ad6926dfc29ac34102083dbe2144635da6d1d33d42c09444d1937c580ab35cd8186f152672ceaad6d3afc56d3dcab, 0x5459c9c533b67f9d35c349d8a6382c69ac685652d5e5c7eddd9f154427ac9bb4351806d341b56db0b502f0000219bf172a2d70a071a159d3fb1f1f8100006a0671021024390c8db1764dc9d8b7cbe1b53805e5c6e2b150f7, 0xd3d8d319e320da00337b8ac541b5a4ec2cc99e8bd6a2d12368bee920da0007be2ad665e71925ad8fb14c706d00017b37e2a1efb0759979c6496b64ea805b9e8c705e0000402f66f1efb1360810000338810b73504dc5db8b, 0xc5ca8b4de36d30a0752e93c5b9fda78fa6862f44ac45688d89be8571b60036205e21c0032fecacdee2b150f70bdaccbce32d8fb27629b0dda63af322e1b6001c52e3d859935085e0000402f06d02000036aa2ce4a075c6c7, 0xd51aab6268fc54848d980826e2ed6e170779768108939a90fcd60ce00087b0a63192e2dc001a816e3388108102036c080001b7abd5166f5c78a87bb78d83acf62179c65b27546aa0aca8dbaec688a5f5b40db00036c8766f, 0x1efb0759e32d93aa02b37505adc85fec4d55b18bedd0cbfbb49b81000a6cf151795468b9092231768466da2bd7a2043480816fb90d6b3abe374b6bb020fc2819ac03204000d381000a2048b8ad720a8b378f7d83acf196c9, 0x102dcd3937177abd5166f5c78a87bb78d83acf47ec42f38c99eec9d500b7550566e58bd51b7545688d170bfd8cb510897d6a936f768f66273102caa6721554676f567440aaeebe826b9c6f89c82e338006af5459bd71b78, 0xc0e91cd3937176a8b37ae3c543dc2f10e6f1acf47979c64cf763ec9d8a6c0c761fd50dc9b422b4468bb6037517e2f108b519b647c7b6e6249312f885954cbddc855db82b9d7b09cb8a4080065f020014409170d2848d98ad, 0xce4e2940e74d378db4c66fd8ed0da368dd4ba4f15ea2cffa807d38bd94d6915b8012ad09a78bd688d882b8311b4df5b836c0268c10800d9b23ce6213154ce9a8ea69504a2db5d7f19c0006765f020014409170d2848d98ad, 0xc57a8b3fea01f4e2f6535a700255a134f17ad11b1057062369beb70054db2f90134608426c8f34fd311aaaa647ee986e1f71a85486e00083c5361a152000874dd433204000080051021a5091b326e76303a4717797c67102, 0x10245c81008c88339a610d4dd81d239a73243715166f5c78a87b85e6f1acf479793378c99eec7d8a63b600b66ea2d8000100119106734c00a20434a123662b45b9373b02ef3938a5039d00669bc6da6337ec7687a3752e93, 0xd89a40beb68be581d23b1563bb9b04df15ee3380001001191303a4700a69cc908115a6cd0926e22e339a610216dabd5166f5c78a87bb78d83acf621793378ca4d6c9d51aa82b2a36eba412297d6d02d80001000a2b4d9a12, 0x6ebb134817d6d17c9d805b0fa0caaebf8148078002a2cde3df60eb3c65b275402dd558bc2b37517eb521f81e7300e42d002004000a892935000101203b9a370006af5459bf150f7d825e759e325c6de364ea8d54a8c2b375, 0x5c6de02b37517eb51aa1733504dc5dcc4c545e551ec4d205f5b45f26e42d8080088667aa6a41e34b49e995200040781ea3f401766f8a0860325401000d480f41e800d5ea8b37e2a1efb04bceb3c64b8dbc6c9d51aa951856, 0xa2da3e6d5df80b7178bf5a8d51b95d042278111e8f67a91c9b8bb2e64926215f19d27c6e43a3d5350d28021b190a1a8c31c94966db326297100100016c04002802a4e30c01000d5ea8b378f7d83acf196c9d500b75562f, 0xdaa3b099c3c1a95db215658e48750100088c4ecf514d03db5476473acaa346e00086b30861993aca0780001001064b57aa2cdeb8dbc0f7d83acf196c9d50159baeaa5478a8bce07d89a40beb6848a69e4d5f447833c5a3df, 0x2485db7aa03be2c083f200de501f6ba0e41183513002000cd16dcfb44c003520a541c00008137176b9a6da034060031517767a3d8d393717602002e0748f1197adc45a4371014d486a078d28c343b5da8c6424060006e446, 0xe24b3166000668cde0748e8b4006af5459bf150f7d825e759e325c6de364ea8d54a8c2b375d89a40beb68be404303a4505adc85fdd04238bd6a223d7a2d80464400a69cc91371771f24d6fcdaa8f0016453bed332f95c, 0x4460b5b90bf422dcd6a354ba1af45b24734e6485db020fc8017bdc1c12bf58ea702b8165d609c13320eafa7a80e79c3223c3857f5d7a07100f6840000d4820040000690e2432064001716fdaec4f400337ae39e9520f3a70, 0x6ea2fd08b735a9a4303a47dea202f8ab35ccbd704891c9481d9a2dba0a78debcce028200006a412224400010011911a665fdeb914efeaf5459bf150f7d825e759e325c6de364ea8d54a8c2b375d89a40beb68be581d22e2f, 0x6f1b27546aa546159baec4d205f5b45f205adc85fa114462db03a4701069cc9301566b997aee6b508f08d6cd10f338a08ec4f400008008c88d332fe45d5ea8b378f7d83acf196c9d51aab17e2a2f2b8dbc2a34460b5b9056, 0xacdd7552a3c545e703ec4d205f5b424505b8bc5fad46a8dc85b008c8891c0122d310598a512ec8a77da665f1005d99c99e4f57c5002f7b8382595b1db869c047002001abd5166f1efb045d9370200149262a2f3acf192e3, 0x48f8258eeaf5459bd3fae36f03df60eb3c65b27540566ebaa951e2a2f3b134817d6d091416e2f17eb51aa372ba02d8972705521644721abb4cdb7a99e65770ccf000712b213f800021abd5166f5c6de07bec1d678cb64ea8, 0x1a9033066000cd59b5da53a0036be5f020022faa4ad5ea8b37e2a1efb04bceb3c64b8dbc6c9d51aa9518566ebb134817d6d17cb03a4505adc85fdd016caa4ae0594da23a4021a5cf76aaeb362edbd538000b8397c08607, 0xe81d00065f40004303a475ef8258eeaf5459bd3f87e604022faa4ac543df60979d678c971b78d93aa3552a30acdd7626902fada2f924505adc85fdd0d7a2db226453bfbcb6b99e4e152178a9ddeb00cbb338a978343319e, 0x177bf36acdb4e00000860748ebdf04b1dd5ea8b37ae36f03df60eb3c65b27540566ebaa951e2a2f3b134817d6d091416e2f17eb51aa3724222d802937176678b999b628492402f10e879dd5be111a6780034811a23400348, 0xbea929510566eb7cb37e90d7a4dc5d8390ec4ceebdc149a92c2d54ba34b70788d88070f010a4b00197ee65cf49692c002a4756a9000010011911a65f549581d238bb11b005f0beb11678eec2a4001a904588b00004002937, 0x5ea0232219e698c52f5b0dd5ea8b378f7d8266cb9b1d0fcc0b15179d678c971b78d93aa3552a30acdd7626902fada2f9245c5e88c16b7217e845b9dd0d1ecf45b27054892e4024b00004304e0748ebd404644698c52f5b0d, 0x6ebb134817d6d17cb03a4505b8bc5fad46a8dc908e8f67a2db2224700a2ec3f2f7c12bd53fb1d33cd30b999b6286a2f5b0d496a917a5d966cb70ffd6392a293743eb33c00171c80a91bf36a8e4204a9000010c0ebdf04a47, 0x3366a0676e6aaacdc5224b900ead5683947eb5c99bef55a0015166fd51af57a5d97e65c03b495baecd5568000200149b8bbdf9b56624331c892c0001001000afaa4ad5ea8b37e2a1efb04bceb3c64b8dbc6c9d51aa951856, 0x66eceb22e4a510b6d6400002181d2399ebe2bd704b1ed5e2455166f566c0404002bea6e92521dc543df60979d678c971b78d93aa3552a30acdd7626902fada2f924505b8bc5fad46a8dcae8211d1ecf45b644176b99a6173, 0xc543df60979d678c971b78d93aa3552a30acdd7626902fada2f924505b8bc5fad46a8dc908a2316db9aaaac8baab49669662944ba64adf000043038915459beeaa705b8b5dd58740ed75ef030f6737637aad200002322607, 0x5663df60eb3c65b27546aac5f8a8bcae36f0a8d1182d6e4159ba8bf422dcd6a354d21b10046445be5ccbb645699929440743cecd103adb7af414f5adf00004303a4733d7c57aaadb8982757aa2cdeacc04002bea6e92521d, 0x566c0404002beb8a87bec12f3acf192e36f1b27546aa546159baec4d205f5b45f2c5e88c16b7217e845b9ad4c885ccbb6456999294465f66881d6dd05ab278cf629d7ae3797000055a04303eaf48e67af8af5c122455166f, 0xd93aa3552a30acdd7626902fada2f9010c0e91416b7217e845118b6011911238024957d4cf5f1566bd704aad5beb8373555591755382dc5aebf4cd8ce900008001df510ce57e80055a04303eaf48e67af8af5c122455166f, 0xd83acf196c9d50159baeaa5478a8bce07d89a40beb6848a0b5b90bfba0844f0223d1ecf45b24700a69cc913717666e3e49adf9b551e4c486a338af8c31c927e92a70664c52e20ce001abd5166fc543df60979d678c971b78, 0xd50159baeaa5478a8bce07d89a40beb6848a0b7178bf5a8d505b64448e014d39371766a0676453bed332f9248f91c8b314a25c30c7608086a6b59c814dae9e9c8df11408020d0ce0000088becee1c04357aa2cdeb8dbc0f7, 0x97f9294de094f4001c428c33c00357aa2cdeb8dbc0f7d83acf196c9d50159baeaad21b10671762e600b8702dc5e2fd6a35402181d239882cc52897080100000080080044588ba19d9dc3b57aa2cdeb8dbc0f7d83acf196c9, 0xd500b7550566e4a8dbae904462fcbea11ba0da122df2005c3b6711722c4ed0c8ce2e65db229df698a204047c9351eb7e6d52fe5711e43540630ef8b020fdbc9d86d709949d3d0020000232234cc8b81e8cc765b8b6ccf6d3, 0x11913229df35aa2111ea869997c5b24700a69cc91371771f24d6fcdaa490ae23c4077c58107e5ee80379609dae9fd8ea9da90bc44000016c04004644c0e014d399226e2ef57aa2cdeb8f150f76f1b0759e8fd885e7196c9, 0x3c67b14ebd71bc2000070e495aa00464469997f229dfc0e91c02b020fcbdd006f2c13b5d3fb1d53aa91788ce0018db172e300402b1a6b3c65b1f62b72ce4a8b47b3dd92d90c76c06ea2fd0897921c6c1b45f24b604303a45, 0xc6d8b805634d678cb64ea8d558bc0110ed8e6c1b4672545a3d9eb64d8a63b60375178d4d71b7217e8456a179be496c0860748ba4004644c8a77cd6a8869997c5b2471017d4675f1602acd7aae6c122472530f40eb6e82d59, 0x31c6b75436467ada360288d54dd74824517896ef90fc6a237db6880310598ce6095eac76f8b020fc802e08ce53bb5cad6f223acb1d2a3c4947089ddfb21221dd7adb92a102ac94d8eaa9a0a28408000171af155352067000, 0xd481dc3b8005440400464469997f22e0700a674c560d5b25bc333b00f80ec375f18eceb5001a5daaf6c400000200232234ccbf914ef80216d81d238053244dc5d80ad678db1a632ce58b8bcec7d92a8b5eae321da3f629b0, 0x2de198bb3b03031f1d5a4a0e61dd01dda90ccd8bb0005c79bdc5dd2bafb5c44339ab680c0065f00a0201d86e757b54c0bdb8ec694bb0006880232234ccbf91703a47be21f17ae0963d9298796f0ccf18c0a278fc1dc8e800, 0xce9a6f4c343d56d3f49e2b1f42f5c0095684d11b1057062369beb700880a922df24202008ea002ec1000008071604004644699914efb0256a5d8e160d2eace2ad97600004303a475ef824482b5604d115165f011910d3ad9, 0x48b8ddad62b70004c6d00c0802d92380501069c9b8bb06805abdd671e6b4162544404874dd4c223a001c5e0748e66579200be2bd704b1e595518400000042d808008c8981da665f0819fda4ea6d8417b37e2e716a8b1beca, 0x421a9b49ec212ad882bb7d48b8ddad0131b4db3149bd68c2d802937176aa88ebab7ebbf36a9877ab4066c9d0c16b1079b9aa2e30c8e800020d240105ecdea89a1ea6c5da6f49e07d85a607d095d959fda78bd6c4d102bb7d, 0x48b8ac6d36cc526f73a346c6faac060b6011910028bb756fd76a95e30f405ab888c22808003335b575cbb00002181d23840c12c500105ec5c2418edc1d363e73a66fd303e9a138bc56e0365349544d0f3fb4f17ad1018b70, 0xc5cd273fe6fd94d3d5134317ad886d02a689a6f4c00c08004303a47c137057ab1d120c52f5b0d23b75cbb2d94041deecb1264770c8e800020d240105ecdea89a1ea6c5da6f49e07d85a607d095d959fda78bd6c4d102bb7d, 0x21a9b4de93c0fb0b4c0fa12ad882bb7d48a4758f2ca404bdef887c0803e6f90da0541131bb5ad560232224700a69caf47c7569282088d8e20fe008c31108fdaaa0344e00346a6054ce99018000ee16aa3202001a980105e, 0x7178b806349544d0f3feca69e2f5a2010d4da6f49e07d85a607d0956c415dbea4563cb29012475ef7c57adf2080014d3c7c75692b8704111b1c41f8c362b04b4427a0002d80105ecdee2f1700c692a89a1e7fd94d3c5eb44, 0xb5a3141f80000417b17010c0e4757bdf10f8c074de93d4cd2737aa2687b0b4c0fa12bb2b3fb4f17ad89a20576fb7c86d02a0898df5580cce80232200526e2ed13a7adf9b54c0cc438c2211fdecbaeb691380016c0082f66f, 0x831c7680dd972a341f80002181d23af500417b17674cdfa6f4c0fa684e2f15b80d94d2551343cfed3c5eb44062dc108693d4db084ab620aedf6f962937ad1b1beab0181000464400a4dc5defcdaa57a624f611182ce803f, 0xa0209b8bb1d80127b41e29a7ae70cd44c03740004000417b1769b1f2041a4e6f544d0f53693c0fb0b4c0fa12bb2b3fb4f17ad89a20576fa9146d044018e2c5b24700a020d399223abdd8f2cabe280913ae607f1f1d5a4a, 0xd319d31beab16c03349ec21f4255a20576fa9144003f3157c9809c60cc91d7ab8b2cec790119d6858adc00316e0841b662937ad19ad040011911730dda2ea2ce90415313d8f3bf562bb5e9c9d4b783740062e01804303a47, 0x700d19c5840011910029a7a8cba86edd75b43baf608835cc5708688144092e5ef5926b2d9cc1e433512f01a31b045d0ed1ab2a30ca24121ba003530020bd8b9a4e7fcdfb29a7aa26862f5b10da054110086075ef7c43e69b, 0x67324d0c8d822e80e0957b186474006a600417b17349cff9bf6534f544d0c5eb621b40a822010c0ebdef887cd37a633a637d562d806693d843e84ab440aedf52288007e62af930138c1991fa475eac79ad14b2ce67715b6c]
private def sub_c_0_4 : List Nat := [0x6939ff6534f544d0c5eb621b40a822010c0ebdef887cd37a633a0b6d27b087d09568815dbea451000fcc55f26027183323f48ebd4ceb5ac56e0009b6c68c1000464400a69c9bdd75b43baf608835cc57086881457677aaea, 0xf9a6f4c674c6faac5b00cd27b087d09568815dbea451000fcc55f2602719a362b700d69b600d684e2c18b7042004c200050106489b8bb1d9b40022828ea5ca0f14d7bf3515fa6001a0000105ecdf8df55e2e018374af6a6, 0xcff9bf6534f544d0c5eb621b40a82207cce98df558b6019a4f610fa12ad102bb7d48a2001f98abe4c04e362b6d8d1b6bd2b35c12af06f56720340011dd4c0082f62e6939ff37eca69ea89a18bd6c43681504402181d7bdf1, 0xd56043038b6c5c031a4aa26879ff6534f17ba9b4de93d85a607d0956c4d102bb7d48a2001f98abe436815044ce8d197bdf11ba5788eae601a5c94ec86926ba80680001a3740105ec5da6f4c11d26204303af7be2b9b53349, 0x716a8b1becace80334de98687aadad34f68da4f158fa17ae004ab42688d882b8311b4df5b80446d804d22df24202001f98a2ce52c06e095ea67ef8deb60466002493144c49013addf9b54af4c1ade7400680000417b37e37, 0xacdd52284048e66c041a73257d2fac9a0620000800dc6d8b805634d678cb6480221db1cd8368d8a638bce07ce4a89b26a80acdd52284048e66cd399247892a4d013000100010b602181d23805cfed27536c20bd8a737e2e, 0x158d359e32d8fb14c76c921c6c1b4672544d93540566eb7c922eaad20b8cb98b64000fd6e6f535b780675d911cbd2a404400152eaaaa607e0000800dc6d8b805634d678cb6480221db1cd8368d8a638bce07ce4a89b26a8, 0xbe496f55690d7a5cc04044cbf760671ffaaa589d8049a411d94864233c0240480032469e5c99a45a021a600901200004e43012003520490920016e03d80633800010c0e91d7a8406297ad86df163a0371b62e4fe04cbc802, 0x48a88ccd8b600a69c9b8bb8f927dd9efcdaa9c0234c41c91ea1a99e1b14742200002181d23af5080c52f5b0d01b8db395f10fcc0809e2ed1e0088700ac69acf196c7360cf764b646d0a8b540566ea2f1a88df6da5e76298e, 0x5c6dc85fa1148baab482233362d9382d29001180004002181d2380dc6d8b8bc8020158d359e32d8fb14c76c921c6c1b4672544d93540566eb7c8b981306202704af7be3b998ab3756624747b3d178d446fb6d5c6dc85fa11, 0x63d7c773315d101110ef0e3741197324b900eac3b2f4b9770d98dfb5e01c9e68020001000860748e0371b62e2f200805634d678cb63ec531db24871b06d19c951364d50159badf22e604c18809c12bdef8ee662acdd59d55, 0xe1c875ef8b419f0e809800020020d3992be97d64d00d00069cc923c4952680480002181d2399216c0082000d015acf1b1733378d319672c5c5e763ec954443b47ec536063b5436467ada02b37548b7c80983101382448af7, 0xb86100002f45e39d3391a78f804f87010c0e64848af763ceaef8dc30ecc0418dec7641cafdb3164f72eecb210620000860748ebd73a6720ec023222f16998b87b9a7325a22e5b31bf6bc184072764f345a68f85a0c4001ba, 0x1f8488eeea86844fc200001ef8ab60921241aac9eb586a6843410400019d33901001069e3e5f549591303a475e2bd1a6031c12bd58a5f1bd6c34205d9756c4846dc37f022eec200b8375d91831000bd03b5d9baf70589323, 0xd41581ab818e20b417841c64d67326b30e40033a6725441aae0a4e6eb1f42b6c5702118006a4cf011000674c5c3df396bd5441a9bab7e17e9702062fd0e0bd6a3442f4dc836aa337cd5020000715af5a20bfc5410347b3d, 0x6b236b5986d6c41cb5324f756930450465eec7af8bcf5cc272e584600037b2fdcd82441445000ce99c80800834f1f2faa4a00591303a471238257adf108c8032f872698235fc08a1177603900069022845000ce98b87be72, 0xc685674fe3f0199bcd3c7c026040045f549591303a47324eadd90730b41c5a649b2e6bd58a54b351be6f597691f7b11c06a0018633500b016000d3c7ce1c008086070d59d33962e545af47b831b8a1002b38105a0bc22632, 0x400bc8f45f15eb8258f2ca3f93d4230000046fb176b8c685674fe3fcde69e3e1ba43a04303a470d41844801cc12bdcfe5f19933b9730b65ab72c35000712b4c5b0006900700e000d48184308005ca1843080000496b176b8, 0xbb577e0020119109b8bb5459c8066b84006674fdf1988b98b9b4c0d400001010c0e91c236a867d9bf1738b5440335c6b9c685674fec5503bcf4d18ec7ecfd2d6b2c580b1bbb712a8dd860683db0b51ab00b37cdd035199, 0x7158a87bea8d7a1002b38105a0bc22629c64d65b79201b5acc90e92d4c3f0df33d682d60b020fdbb3105b5f16041f90035b7d43d5cec351fa2d80020fd7a0232260748ebd5736096982458f1fc5893dd7a0767ac2d800010, 0xace05b702d05e11314e326b2dbc900dad661b490b5ad24d8b531581f8970df33d6b058107cc41babdd8f1fcbe2b99a62c49eebd26d5c35a3512799ba23a00337e0748f826a2a7f1ba00008005dabbf0011371761ab37ae3, 0x1451006c4949a9474d2a86a4e0340060748e7ecfe60927e0000800826e2ed1f96de08ec26a63127a00151672005ae34f810011910b9a15c8a488000b60200176aefc0040232260748e4dc5de6f5c6e2b150f7d51af4206bc, 0x26e2ec236fcdaa2d88eb8b5459c9c5674019ae19f6342b3a7f5ce3fd8aa0779e9a31dacb1633f4b4dc5c002c2a8dd860683db0b51ab00b37cdd0911a89884915334c98e1950b81a4ce6ec9edd72dcec09fccf5e8396ecc35, 0x13972c0680002000b056725458bb649de5c63df196b3d839e417b6f2f448490629d4c6f9ac66471cd99a093f4b4d1404644c0e91c02937177bf36a9872c13de622c44fed3304ae65ef7c42300001a00808008c8981d23805, 0xcf2481a2b5805edbd079fc062eaf6a9877ad789790720001d86f5e206200001010c0e69c06e0ace58b9516bd5c63df64e323bc5eb59ec5d4db073206dcf3a25a225c08d1f018f0eb8a1c927a4c75622a3eaf763d7c5e7ae6, 0x41e7f1eb04000000b5c045c685674fa807038fd1208a000bc979de20ec0000860748e0358ee095eebd804644be2b99a6315bd8c42f4b1661d75d8f00200b82b3962e545af448ae31efb2714e323bc5eb59ea6d82968df121, 0x62c1daec8721159cb17091d50100188400000340860748e0232231dc12bdef8ae6698c557b5ec61cc42ebde962c1d83931e004015d5ed50d59bdc562a1efaa35e8407e61592eb812f20b42202fd4db07148c06de6f890358, 0x100664ace9fd8ba689133f0269746063f6dc27341eb2c591e36c371084b51d5bb26ac1c405c9b01a00352042084001486d0a3559d0909c000e247c08a00004303a4701ac7704af7be2b997b008c88d318adec61cc42ebde9, 0xc0e91c5daf75957c57a87ca8f1fccc95c53ad31c991e1457542000000404004644c0e91c029a73244dc06af663b8257bdf15ccd318adec61cc42f4dd762c1c83b5d9080b8c3666fc5ccf95106a019ae032845d722287d47c, 0x181a0f6c2d431c48b7980c01a04303a470818257adf1df2802f629d080000012e3cdea883662ec14cfb5cec531ce2c7d33fd35ae31a159d3f8ff163802a8dd8606b2d07b616a35637cdc405a5ade6488a880c01a04004644, 0x717a6b163802a8dd860683db0b512e18e4b448b7980c01a04004644c0e91c20301be3be57ba00c12a74486d77e4d302d065629548200005c79bd510020d98bb0533ed73b147d33fd718d0ace9fc7fac9c5e9ac58e00aa376, 0xc0e91c0413717754aea99954d78263b3942f7b0ddd5c2ecbd4ae47f0d400004644c0e91d80af6be2bdd00609b822417f3f2b8a1dd73dd9698c358a5d50ca00171e6f5440083662ec14cfb5cec51f4cff5c6342b3a7f1feb2, 0x181bd741ed80cab51ab1be0d42a19d3ec0d8068200001764de7486c0018b8016b8d3f8d0ace3fc58dc737aa2ce98299f6b9502cfdc5e9a700551bb0c0d8bacb41ed85a8d580581001a0312e6b60801977a98e4b448b79809, 0x232260748eacc355f1cbebdda66096281c40038a544acd53065be2bdd005450d400172b885601940000d0040405de6fc5ce2d51674019ae3056342b3a7d9f63fd73acb166c5503bcf4d3717006399f954d6cdd82025c, 0x43dd98632d67a992d3452eee28ef6c5d8399344ebcc52e39b33413b4df15117a1b5a4971e7905edbc909be240d6107b5ad7a04004644c0e91c9b8bba1931d9bb3a036863229bb2b4b21f5609604bd6f8872001a900d81b, 0x506270006075ee8023e8dd2bc228000026618a5c52a23bcb8c7be32d67b073c82f6de5e890ea637c481ac62acc8e39b3341dbbaf436b444b804004644c0e91c38872602bdaf8af7c12c51a665f5ce802e2dc15fc2000062a, 0x26e0d541bffa702910c5ecb16cd93dce3b086947c000012100400f7004cc3196b3d82e2b32629c5477b5338e6ccd04ed6bd0dad112e6c5d13a8971aa2cf29680681001191180a380fb7c60408acbf785a620e1f37829c52e, 0x6b18ab3238e6ccd076ea5ad8ba275e1da6f883f5e86d6888a52e35ad4404004644c0e91c9b8bbcbf785a61751f23e17aab3c1331d7bb164315687c000d7a2eef8b020fc3e2f020e670fa87c000be2c0a975d5d78df008008, 0xcc896836920d44e3b44b446b4d992e3413b42004e0f81157c57ae09122fd06f016bc04f4a20c31d90d404800a474b94c94400069cc910d22e4521593d00000998629714a88ef2e31ef8cb59ec1cf20bdb797a243a98df120, 0xcffb076125a37d9cb176bc2801b5516bd6cc111a234123876b7ab7c64c8c6e180d000040029a7324024408ad36684937117934408048000120080860748e0149b8bb01a101c562a1eea8b5eb30c538c8ef17ad67b17536c1, 0xc5da0571b6fced9f1bc2a13b7a29b908a001a340567fc4589312a5ad279cb4062ed02b8f48e95242200005d502001440802c0e91d7bb1e338c5af8de15eb710068400000371a159ccbb0f4f63f01a0033d68d015a975c689, 0xcfe2033bb78d2c2297193ccded347d080001a184561e13876c9ce22c49894df3785c79bcbe0fa69a2280008ad2c2704e000138b8dc562acf8dcb4002fd02dbc4e000cdf8bb3a62bd2e8ab40b7267e3e84e000d0d8b739680, 0x1f000008040c1375402a1236620401607cf599b4680ad4bae344e7fd83b092d1bece58bb5e1400dba89a2aa2d7ab8db3044100d133cb412384811482f260769ad3586dedf0a5a0f33a22af089c001bd518ccd6242280000a, 0x6e3adaf8ab5de6c0829e44c8a3e28560b5bcfc07c000d4814f22645693b14c725a2f38a8056342b38ff16371ce9ad59f66f717a0540b77d34cfcaa376181acb418305a8d589c5f156bbcc5da09ab926305946768534b6cc6, 0xd65a0c182d46ac6fa6c3de0284f4000536927a8a6ac39231ecbf8d49082b50941886645c9e000df679af3139001a936298e692968bce740158d0aceb567d8ab37b8bd02a05bbe9a67e551bb0c0c7facb418305a8d58df62c, 0x28ce4c9e800d49b14c73494b45e73a00ac685675ab3ec559bdc5e81502ddf4d33f2a8dd86063fd65a0c182d46ac6fb79ce527ab9ca2000d49b14c73494b45e73a00ac685675ab3ec559bdc5e81502ddf4d33f2a8dd86063f, 0xab8668006d7dc175cbe000d483e36298e692968bce740158d0aceb567d8ab37b8bd02a05bbe9a67e551bb0c0c7facb418305a8d58df62c6e3adaf8ab5de6c0829e44111be68555ccb87d59bdd1cbe8009c93c27a5117381a, 0x60003526c531c969a49793358a8056342b38ff16371ce9ad59f66f717a0540b77d34cfcaa376181acb418305a8d589c5f156bbcc299a8768534b74c6350000bc80ac685671f81a28cff24c153350002f8e2acdead4a9e0b, 0x11051b706117a73190596eba44f40038ba14fc04413d0002ecb9d0a1f0003526c531cd252d179ce802b1a159d6acfb1566f717a0540b77d34cfcaa3761818ff59683060b51ab1bebe214f220f827bb5cbe34c334fc0d40bb, 0xa79101825327b914efe0d4169be850300017c5815ead8a6392d3492f38ab37e9a0158d0ace3fc58dc73a6b567ce2d512816eecfcaa376181acb41ed85a8d589c36706094d101be6e9ad95aef30a7910cd0f827a826ae498, 0x716ddf4d1546ec30341ed85a98b1b8eb6be2ad779b020a7910446f9a151ef2e13d0017c5815ead8a6392d3492f38ab37e9a0158d0ace3fc58dc73a6b567ce2d512816eecfcaa376181acb41ed85a8d589c36737cdd15aef3, 0x31c968bce2acdea8940b3f0158d0ace3fd659d35ab3e716ddf4d1546ec30341ed85a97c55aef360414f225ea144cd81863183c6949eed76986687c3b4060001a4ec531c968bce2acdea8940b3f0158d0ace3fd659d35ab3e, 0xcdee2d512816efa699f9546ec30359683db0b51ab2040a707b1883037cdd2f8ab5de79136bee0bac5f1a620656e66b08b38351764514017680685d9372e731cd68004b88c83bbfd350002f8e6f56a2219d55c1f0001a4ec5, 0xa78c60f1ae34b8ab37e9a0158d0ace3fc58dc73a6b567ce2d512816eecfcaa376181acb41ed85a8d589c36776908e3d8662fe36217c848302bc578000180f5da1ae000d276298e4b45e71500ac685671fe2c6e39d35ab3e, 0xd8a6392d3492f38a9bb80ac685671fe2c6e3ad87c674d6acfb37b8b544a074d33f2a8dd8606b2d07b616a35637d7c55aef3ab9554542da1e46b900303ba4ce0578bb26f31d741b424a79a39de61d82bc00349d8a6392d179, 0x909b55cd3e21863968c9d2001b14c725a6925e71566fd3402b1a159c7f8b1b8e74d6acf9c5aa2502ddd9f9546ec30359683db0b51ab1386ce6f9ba053cbe5fe4205836a84e0c43521645854a798747400005334b07b18e44, 0xc58dc73a6b567d9bdc5aa2502ddf4d33f2a8dd8606b2d07b616a35640814f18c1e2146b0d2c7b1b1970e85d9bc64e1b39be6e9ad8e92b7baebccc03c190805c2a9b33b10613c91686676c005d9bc71ef2e0d86068c43bada, 0x31c969a4979c54ddc056342b38ff16371d6c0c07c674d6acfb37b8b544a074d33f2a8dd8606b2d07b616a356be38c60f1a52146b1021ad66c2bd0ac238f63632e1d069876ccd0af000cd9a4ec531c968bce2a0158d0ace3f, 0xdb0b51ab1386ce6f92e6b656bbcd8105335a534e90a266d004be01a2dd318d6800544e2e835d92dcc0eeb83d5e702ef13383a40031566f56aa89c5e74604ed05104ba0d764d70664008c43b9d2c22ff59c1ad00014f226c5, 0x544a05bbb3f2a8dd8606b2d07b616a356270d9ef8ab5de77db0923bc0e91d7be09629260a318898d268b7240baf761001d2001b14c725a6925e71566fd3402b1a159c7f8b1b8e74d6acf9c5aa2502ddd9f9546ec30359683, 0x2f975d9b200bb20f579b96bc43607a3501bee1ced98078b1dc1e1dd001a901e03c000e586c6fb92eee63a0171870d0ed8005ca3d07a0000a77d50f5f4c88d336298e4b4d24bce2acdfa68056342b38ff16371ce9ad59f38b, 0x2b3ad59f38b6efa68aa376181a0f1fe2c6e3ad8eeada5b3b82eb3d3c2376051338bb26a0ee80069214f2234c2e778f6298e4b45e71500ac685671fe2c6e39d35ab3ecdee2d512816efa699f9546ec30359683db0b51ab138, 0x4b45e4cd0afc54ddc056342b38ff16371d6c0c07c66f544a059feb2ce9ad59f38bd34551bb0c0d07b616a5f156bbcd811ad3a4776830a266cf4cee8000a6d272234c2e66b70a21ed8a6392d179c559bd5128167f9d005634, 0x15e14f226c531c969a4979c54ddc056342b38ff16371d6c0c07c674d6acfb37b8b544a074d33f2a8dd8606b2d07b616a3562706faf8ab5de6d30cd1733baccc4ebd37e0534b6a0998d260a31dd000d2429e446985cf6298e, 0xd8a6392d179c5402b1a159c7f8b1b8e74d6acfb37b8b544a05bbe9a67e551bb0c0d65a0f6c2d46ac4e09c9eb3f81dc39c44bcc16061c743fe001e0bae45e7f00065f0158d0ace3f2fe509d8c778680f07f36e6a037cf5800, 0x181a0f6c2d456ac0a832daba4ce07944f42ad589c1ff1b1971486424050f0330a94f29f306b5c40637d4bb87c0e91c212f7c137058a31d5a1262b59880baae5e72200009e6c6a734e981d23a030003632e39f4040032fb49, 0x158d0ace3f5c8a1109d27426000bf979ce801703a4792ebdcc448bc12bc439b1d120ee1120000a6536fb5f1cbe803226c531c969a4979c54ddc056342b38ff16371d6c3e36be6fde6a8940b3fd659d35ab3e717a68aa376, 0xd6acf9c5b77d34551bb0c0d07b616a5f1605bcf16371d6c14f220f8daead6830f289f97d002daba4855ab138bed848a6a201500a433c980cc51a70e5c272890ca23b3e884db70df6ba3fa223a00ee84c00532cbfb14c7349, 0xd07b616a3562701dc39c449161611200069202b1a159c7fb14c725a2f38ab5966f544a059fe74d6acf9c5b77d34551bb0c0d07b631635c6ba5587f41b7221dd10000693b14c725a2f38ab37aa2502cfc056342b38ff59674, 0x4b45e71500ac685671fe2c6e39d35ab3ecdee2d512816efa699f9546ec30359683db0b51ab138272891cc8589171d06322700197da4ec531c968bce2a0158d0ace3fc58dc73a6b567d9bdc5aa2502ddf4d33f2a8dd8606b2, 0x31c968bce2acdea8940b3f0158d0ace3fd659d35ab3e716ddf4d1546ec30341ed85a97c5816f3c58dc75b053c883e36bab5a0c3ca27e5f400b6ae93562702a014867930198bfa2044e3632e41827616242220000d276298e, 0x1b08087f42f0cc774006c531c969a4979c54ddc056342b38ff16371d6d9d35ab3edae3cb2fe6f716a8940e9a67e551bb0c0d65a0f6c2d46ac7f03b873bcc8aa22418272361150000b03f861c741b080a17866454001a4ec5, 0x2bc29e44d8a6392d3492f38a9bb80ac685671fe2c6e3ad8180f8ce9ad59f66f716a8940e9a67e551bb0c0d65a0f6c2d46ad7c55aef36047772fed7400ccd9b215a0cb68795d289ece109a204545fca1125922878ffc34, 0x181a0f6c2d46ac6f9ba1384b9bcc298581fcd406fb87022855100bb26f31c0d11a5d0f90e384ba50507678d842a001d89fc0dc880006d7d8ad24056342b38fca11254bcec40d06e079ab6e70a9cb8a42b43e2572b9ec1a15, 0x6ec3031feb2d07b616a35637d8b1b8eb6de614d100bb26f31c0d11a5d0f90da1e6097798761411b1b3e2e47329a880006d7693b14c725a2f38ab37b770158d0ace3fc58dc75b2dacbfac95128167f9d35ab3e717a68aa376, 0x4b4d24bce2a6ee02b1a159c7f8b1b8eb6ce9ad59f6d71e59bdc5aa2503a699f9546ec30359683db0b51ab1be0a68551014224a97a1a21e29b2450a800d8a639a4a5a2f39d0056342b3ad59f62acdee2d512816efa699f954, 0xd659bd5128167f9d35ab3e716ddf4d1546ec30341ed85a8d58df374c58dc75b2b5de6c0829e5fdae8019b5065b43cae944f670854a897f3f88a80a07329b798ff8d8cb880a1e04b4f8d722f0df186e1ebb81142a0036298e, 0x3a476c1800042b78da4ec531c968bce2acdfbf36aaac2ba2761a497a3430cd6800693b14c725a2f214d0f14d35aed04e89d0018ab37aa2ce9b82eb3f047e2883303dbb3844d4338350001a480ac685671fec531c968bce2a, 0x692968bce740158d0aceb567d8ab37b8b544a05bbe9a67e551bb0c0c7facb41ed85a8d58df25cc58dc75b5f156bbcc29e440603e0579ddab82a10ade3698824dd9a8666cd96d0f22ed76581af307b7890133835a0320589d, 0x123af0905e1689501ac2f21bc03c97bd60800033561a01e03c005e0baa0080860748ebd586df13be8011680cbc3b0b3299dd44270005d5020014408690040232260748e10304af5138d276283033663915b4c0800036298e, 0xce5a25a79be33a2035eebc240d12a035a6b08a407a312964be6680f000040028810d26cc040b726e76001644c0e102f009cc12bdd8f5e99bac3f24324c8e8b73fb49d4db076169eccc1b714ea271d9cb44b4f37c674406bd, 0x2ced98406bd1b4481a0b44d24d69ac130453a08a5a0f865304b02a955cd9666dd922203c0001000a20434a123660205b9373b000b226075eec7af8de99bab9987e48698c9116dd8cfed27536c1d85a7b3d6660db8a75138e, 0xd257a9ad35826076914adcd0452d07edd6f8100453ea6b610000520ada87820000020015370083668484091720421c20002c0e91c07e095eb7ad869df45b9fda4ea6d83b0b4f67accc96836e29d44e3b3962ed12d15a79be, 0xc0e91d7adeb61a1000519bcccd3045030456100006a5a7c22800010c0e91d7adf1604014408694246cc9b9d80040205de7f693a9b60ec2d3d9eb3325a0db8a75138ece58bb44b4569e6f9b3080d7a1fb5e0da238481a0b44, 0xd83b0b17140566d98393413e01000001000a9b8041b34242048b90210e00b0380f081824ce67accda34056a5d71a24df67fd83b0b3962e280453512a20882009035a6b052c97c3201e000080051021a4040b726e76001644, 0x26e76001644c0e91c206095eac74cfb14be3915a608acbe8bd15a5a401715a2dc15fccb315674d7182b4fdeccdecfb33188245b1779830a400624a3812a43c80c00000404303af73397c73d666603a34056a5d71a24df67f, 0xe3826862f76037c40c00000404004644c0e91c0293717676007818080c519ba2dc139fda4ea6d83b097be66d3d8a5c75f1c5c6f980ae3566b76865bae1403c006453be1000000f020015370083668484091720421c348b7, 0xd2459d2d24700a0209b89d1d9b5457a9353050488800a4745eb82ae15e00260ccd11c2740000945bb0b14802693a7b3fec10dad3c9035ad058bb3d6a6ccce39b33411006f9ac6ddce5af5a225c5c604303a47176c519badd, 0x223bf130016386fd17311483235087c7372e3b0878002e3078a6cc622800004810c0e00916b49ccdb0b5119dc12c3ee9b1ed3d9ff6086d69e481ad68271c2035362937cd610792f2979eb396bd6888a71736668276b448da, 0x22d0650c9a800181d7be5f5528006e930000024078100119102001845bb0b14802693a7b3fec10dad3c9035ad058bb3d6a6ccce39b33411006f9ac6ddd4581c9799d4b4d1739005c12bdc48df1bd337559b0fc9174f08324, 0xd444bf448dad25af4b398a34e6a20cc12c28352398ec35b760eedd75060d63b4b475ae40f8312116192a23d655c1900034b46a7c00020fd7a8199a09f7cc774006a413e27c0020002d706e93ad72024cd6800cfe04004117, 0x181d7be7fd828006edd211c57aecc192306b40001000bbf0048020119102022d693a7b5325a68a43c07818c0e91d7adeb330c37395f10fcbdd8109cd858a73fec10dad3c9035ad058bb3d66671cd99a088037cd636ea0f, 0x68ad3cdf1676cc2035e2a2d7a36890341689a49ad3583b497114e822964bd07b7c03043d7a89cbe37ad86998260190d6dd842b304766d5a2f0654c0d42821900060748ec373f805010ab8b05d983294d890d499b1cc76215, 0x682769be06d69e481ad0da5c66f8028083250670a0d48e63b3682839833de58476968991333054316088780016c1185b00001203c0101001191303a4700a4dc2022dcfed27536c1d859eb3369e4b41b714ea271da273962e, 0xdba83f448dad259cb5e810c0e91c02808604bdc3f6093babd58edeb61b75c5b41921f8506a2ae8e776476035624eb5eb08b16c000086075ef82523b0d63abd581002d4c969a4e9ece599b44ebcd858a71767acffb05c7366, 0xd4c969a4e9ece599b44ebcd858a71767acffb05c7366682769be06dd7ad1114b4f1b4040041a73244defa21ebeb8c767a53d9a21c8e59221e00361629004d274f67fd821b5a79206b5a0b1767ad4d999c7366682200df358, 0x11911a600534e6a20cc12c28353444730623b1eb220001af4760357ac85400137176bac3b0a4672faa7381b35a000010090200232234c45b9ff6086d693a7b396bd6889715160748f75e42b0e08c4740011d08c11800002, 0xba600b536c2c526f9a4e66cffb074f38e100d0b39008c88d32e1a204557b018a5113ceb510000673a22ea5cc64a8a800010c0e009a4e9ece491d7ae09122c7b6167fd821b5a79206b5a0b3338e101a9b149be6b083da16bd, 0x7ac2d800010c0e009a4e9ece491d7ae09122c7980ec2c539ff6086d69e481ad682c5d9eb5366671cd99a088037cd636ea0fd7ad1114b42d120232234c00a6b50aa2062b7b187419c28352399ad00004303a475eb8258f301, 0xd858a71767acffb05c7366682769be06d69e481ad6821006f9ac6dd41fa8b0392f297af5a22294b8d08b398a33a03c0c06448e0149b8bbbc374ccb8b6be2c057ae0963c2458790f9248e90c4e76737b2f12f423a6b418ed5, 0x2383509db6543211dd6a1900004303a4734f9094c472adc8751000026e2ed0acc186a2388e4da42a0009b8bb4c005a63e0b734471f04e75d4854006fcdaa57a609ad00000804810011911a622dd4c969a4e9ece599b44ebc, 0xd821b5a79206b5a0b1767ad4d999c7366682200df358dbb9cb5eb444b9a246d69226e2ec4705a432980e1ce129aeb639c85090864000026939eb3fec10dba7b396bd6888a73368969e36b61010011911a6137176882be941, 0xd139cb1734f37c59db3080545af46d120682d134935a6b097114e822964bd07edd16c1a8d6a151d8794f4219a2e3754caf763c342f8af545450488a92bae2d8002644c131675c391d28a8000100104cf61629004d274f67f, 0x6ed4292e0c0656fcb418730ef70c2d31ab3e68000666089a3422000cf5998056a5d71a273fec1d846fb3962e280d69510442401100006401203c0101001191303a4700a4dda622dcfed27536c1d859eb3369e0db8a75138e, 0x1d8020d38d451ae4639048beb2150c80016d97c3200901e0080860748e4dc5d844693b177999c18202b5998ec138d0ace65c649697a9a0121ad715674c58d8ef8e6f67cdc75b302400ad5c5aa22443eae0cc767e468aa2d4, 0x2662db03a4726f8246eaf533e166f59984331cca0ecf1b086400002db4d274f682d8599b3fec171c2035362937da8b1c1206b07a00800800bb54761330dba246d3624b99c89b8bb4c0058e1ce129a86639a2a00004002ed5, 0xdb8a5c7638d139cb1768268a6f9b30801b44835eb41d24d89ac1583b4970f42195eec791adf115ebd45780069200b4f666d139ff6081000bb547600834e4dc68299282a363921de1d1611a8005440400400901e0176a8ec, 0x21f537264851bc801d6df1116bd5733f401e0000860701200b6d6c269399b5114bc522db2f80f3c48a8578af0000085780accb99b1569acde2bc0000902181cb38051d82db2f86401e00923e7f693a9b60ec2cf599b4f25a, 0x1004bc9035801e0005b65f0c8024078020200232260748e0176d67f693a9b60ec2cf599b4f25a0db8a75138ec71a273962ed046f8ce9676cc2006d120d7ad07493626b05612e20f0d452c57edd35a85722e47c1b920cbe51, 0x26696b39689d798bb3d366682769be682dbbaf5a225c314a8b6a2473244dc5d85a02d45c6ecc1082a2c682f73cb0e5cf3df3a73850c47591a0f81f00001200808607341b6807e7f693a9b60ec2d3d99836e2971da89a79be, 0x2b4fa83200069200b4f666d139ff6086d69e3680800834fbd65532b51b29c32000ce581d23af55cd825fa0910820000800800a03c568c3005b6b61349ccda8b0380929659f3fec1d3ce38406a6c526f836b4f240d60979ad, 0x69399b5160701252cb3e7fd83a79c7080d4d8a4df06d69e481ac12f35ba0b1767a6ccd076ea0fce5af5a225cd1236b492a2cf6969a280f15a30d238bb07c106f8b025ee1f8986091bb704cf8e3da6271869980c8a776bb39, 0x682200df06d69e481ac6dd020014568c301069cc9137be97d4e1887d9a980a08af00083f5ee0748e7a1790de4017c57ae0963c245eb09c00000b6d349d3d9cb5325a020014078ad0c837900041be21900001000a00b6d6c2, 0xc526f836b4f240d60979ad15f9cb4109c15a0232206469806061933c5daf5a225c0d496b44ebccf4d99a09da6f9b74ceaa226e2eeebc8529a65e70e10430b5eab0b600000b6d6c2c52d274f682c5d9eb53666cffb05c7366, 0x69e481ac12f35a2bf396821380f856808c88191a6018c5daf5a225c0d59e9b3341dba6752d345d1230d23df15eb8245b30f223841301148e6eb4240b600003c08005005b6b61349ccda8b0380929659f3fec1d3ce38406a6, 0xd4d8a4df06d69e481ac12f29659d2d345d13a0b3900501e2b461808c8891cd68646980604e03e15e2d97be095eb7ad86998baf1cdd684807c0000781000a00b6d6c269399b5160701252cb3e7fd83a79c7080d4d8a4df06d, 0xd82e39b33413b4df34108037c1b5a79206b1b775eb445459ec61a4701069d7ab1dbe37ac233020fcc34eedd720b765893364a770f7047364a5692b28db99022391f008c00004802db5b09a4e66d4404303e7fd83a79c7080, 0x5eec7848b0fbe37a580ab321f2491d21898f39d9cde2bd8bd08e8317ac7976a86426674e7081800132275abc0c80001f00902181c016dad84d27336a233a014078adde0062f0dd332f97f5325ad3d9cb44ebcc538bb3d67f, 0x400280f15a30c04802c0e0209b8bbdb59fda4ea6d83b0b4f67accc96836e2971d9cb17682d13a89a79be6cc201516bdcf7af0ce98a2ce52c6d120682561a26926b07692e12f41fb75be03ecbfbc2e981832f78423609, 0x30111a4ec5de6304056b333663b1a159ccb8cb22b4c08096b5ae2ace80331619c6ef9bd9f371c13ad9c5aa2244bd4480fa2497c59f9336048015aad42a931e8250a6ec0688d3384b830306bf2d061983985a7c967c54009]
private def sub_c_0_5 : List Nat := [0x5eb7c55acc7034031005c1d8aa88aceb5ce8cfb1637131c969bbeb61f4cfd6a38b605428609546edbe46035637da0c04a460119118a0a8698fb17f2e7b8a0600034b46603c000020200232260748e0149b8bb01203c618ad, 0x67e551bb00902181d6a0c06ac4e1b3a48d07bcc9115101891c0799226e2ef04af5be2c09002b5a157066381a0317aeae30d47890cefc8f75ecac44df90300000104469202b1a6b3c65bcc9b8bbccb8ab3792202181d23e09, 0x716551bb0c06ac4e1b3e834b802407a46011910d3e45698103256d35cc6712030fb890081f096116bf5e85ec650118006a41420f800002088d2405665c559bdc5e342b3ad73a33ed8bacf1962c6e26392d377d6c3e860aa2, 0x2b3ad73a33e6efad87d33f5a8e2caa376180d589c3674b84880780826eeab082d90cc902010640000082234901599408607030bdef887c48ebd580ec531c96860e2ac69acf1962c6e39bd51159d6b9d19f377d6c3e99fad4, 0xc658b1b8a5a6efad87d33f5a8e2c609546ec301ab1be01286d236f326e2eef64e965046ae2d9726224000674144cd9c98890000240860748e008226c531c11921b490159940c2f7be21f12d0c1c558d359e32c58dc737aa2, 0x6efad87d33f5a8e2caa376180d589c36737da0f799222a20312380901e02044ef56737b048303bb2b691883f43d8c6308a100004303a47030bdef8af55cd71180802088d2405665c559bd656c531ca8b1a159d6b9d19f6b3, 0xd6b9d19f6b3c658b1b8a5a6efad87d33f5a8e2c609546ec301ab1bed07bcc911510180218b0641122877ab336737b032000004111a480acca043038185ef7c43e301d8a6392d0c1c558d359e32c58dc737aa22b3ad73a33e, 0x67e551bb25c030bdef887c01203d2186480c23516b015a8301ab1386ce92341ef3244545231a732426afc886616f1043000134cb9e809a0000240860748e008226c531c11921b490159940c2f7be21f180e2acdea8b1a159, 0xce8cf9bbeb61f4cfd6a38b2a8dd860356270d9cdf683de6488a880c01e2277a886bd82416d5d94620fd0f6318c221800010c0e91c23002088d2405665c559bdc5e342b3ad73a33ed8bacf1962c6e26392d377d6c3e860aa2, 0x50826ae1db4646666e58110008c57952c1340035204f09e00027851c2013c006a414e24000010011913038185ee1926ee486497a404a470041136298e08c90da480accb7c43e3014b430715634d678cb16371cdea88aceb5, 0xf891d7ab01c559bdc5e342b3ad73a33ed8bacf1962c6e26392d377d6c3e860aa267e551bb0095a8301ab1386ce920df374d069709100c01e9180413708c90c325e980cc3c436d37558416d090bd9bd7440456dc04427d36, 0xde6304056b331d8d0ace65c6496807eb5c559d00662c6ef9bd9f371d6ce2d510fa67eb50aa3764b830341b5637c4e1b38185ef7c58087c02247b22e4a480c3e0103edeabf4543ec0180000104469202b32810c0e0617bdf1, 0xd4c91980ae7be37157bafeb820b800002019b6b61629693a7b4162ecf5a9b3367fd82e39b33411006f836b4f240d636e80902181d23b144878257bdf1602acc39018001a90170110000240101001191303a47176111a4ec5, 0x3bafa82291c102118000100040336d349d3d9cb416c2ccd9ff60b8e101a9b149be0dad3c90358c0e91c049b913896b44ebcc5d9e9b33413b4df10e6bd688971516a200a195531ada99214b784500002401010c0e91c066da, 0x683b7507ebd688973448dad24b8d5100f26e2ec8784698f4300db3a5fafa96db34605558230000040336d10fd858a5a4e9ed058bb3d6a6ccd9ff60b8e6ccd04401be0dad3c90358dba83f448dad259cb5e81000a2ec2dab6, 0x6ccd04ed37cdba83c6d692d7a023220bbc8ad302002e08d8359c2440e416d5b3ea08c00008002019b69a4e9ece5a0b61666cffb05c7080d4d8a4df06d69e481ac60748e024dc89c011911a602e0819171725a68a5df3d366, 0xcf6b8c08b45011910028bb2ee06322b4c0801181720e2b54330685b566ad832aa621f7c4eeaf708b659090460000400100cdb4d274f672d05b0b3367fd82e38406a6c526f836b4f240d6303a470126e44e25ad13af31767a, 0x438045512a60ca91cdc89c5677c57bd964c070c02a121b5a495b05b3ba11422800020008066da693a7b39682d8599b3fec171c2035362937c1b5a79206b181d238093722712d689d798bb3d366682769be21cdba36b492a2, 0xcaa9af8deb5ef826cb30d4249827384509e90e040a4c16a96a85382383262904500010306b3809e0000100cdb5b0b14b49d3da0b1767ad4d99b3fec171cd99a088037c1b5a79206b1b740800801381d2d672d13af0ed37c, 0x17629305d0c0c8000230100040336d349d3d9cb416c2ccd9ff60b8e101a9b149be0dad3c90358c0e91c049b913896b44ebcc5d9e9b33413b4df10e6dd41faf5a225c1b5a4b511585459ec0880f0119100293717616d59ab6, 0x41faf5a225c5459ed71b45d4403c0280826e2ee043ea5eace48e338c13432f613b1038417bac48026b450485aac5c4390000040336d6c2c52d274f682c5d9eb53666cffb05c7366682200df06d69e481ac6ddce4a8b3dae3, 0x26e2ec3903b0361bf569c39ce5d5620f5673840d6881bd8451fc4851401c8000450c80240860748e008066dad4c90c23349d3d9cb416c2ccd9ff60b8e1018a4df06d69e481ac1b913896b44ebcc5d9e9b33413b4df10e6dd, 0x102451fc0488ed4c8c50f910c0002286401204303a470040336d6a6486119a4e9ece5a0b61666cffb05c7080c526f836b4f240d60dc89c4b5a275e62ecf4d99a09da6f88736ea0fd7ad112e0dad25a88ac2a2cf6d1402808, 0x4b4d14080088e64ccb8d0813400004810c0e91c0100cdb5a9921846d858a5a4e9ed058bb3d666cffb05c7366682200df06d69e481ac6dd41fa246d692d459cb5e9584b4d14078050104dc5d83b0361bf569c39ce5d47ae10, 0x1761caf05d210d021f52f55cd8257bd5a2eab107ae1035a4ec40c01140122f6688135398618a10e40000100cdb59fcd39a882428400002019b6b61629693a7b4162ecf5a9b3367fd82e39b33411006f836b4f240d636eae3, 0xd44560dc89d7ac0584300008a19004810c0e91c0100cdb5a9921846693a7b39682d8599b3fec171c203149be0dad3c903583722712d689d798bb3d366682769be21cdba83f5eb444b836b492a2cf7a8807a4601191002937, 0xd7ad11246a22b03680464426e882b857d28339949dd7134000086070040336d349d3d9c923b02be2bd7048915d40275325accda275e6c2c538bb3d67fd82e39b33413b4df10e06dd7ad11246821006f9a79206b083c6d692, 0x1006f9a79206b083c6d692d44560dc80535a218d98ec3ca269324c89d6b044300002181d23df15eb82423002019b69a4e9ece5a0b61666cffb05c7080d4d8a4df06d69e481ac0093722712d689d798bb3d366682769be21c, 0x4c0ce666d7d1d81c8005f1602040046440800089b8bb98f4310c256ab426800302be204303a475ea008066dacffb0436b49d3d9cb5eb44013a992d666d13af361629c5d9e9c7366682769be2485d570d805c45cd7e90e682, 0x5626ec4300008a03004810c0e00b6d6a64b4d274f672ccda275e6c2c538bb3d67fd82e39b33413b4df10e06dd7ad11246821006f9a79206b1b7507a5cd445606d2e354491cdc80526e2ec393025d42196216798e26a860f9, 0xc538bb3d67fd82e39b33413b4df1206821006f836b4f240d636ea4701e0209b8bb98e6ec0d8668022680000902181d23802019b6b53243d858a5a4e9ed058bb3d666cffb05c7366682200df06d69e481ac6dd01e0205dac4, 0x366e645380001204303802019b6b5325a693a7b39666d13af361629c5d9eb3fec171cd99a09da6f890036b4f1b5a4b5124701e0143316f5b70077a86f1eaeb44089d000024086070040336d6a64b4d274f672ccda275e6c2, 0x13a29c4fd565ee1fb04c085ea1c8000460040336d6c2c52d274f682c5d9eb53666cffb05c7366682200df06d69e481ac6ddce5af5a225c544969a2e8902181d2380901e0140440d8020ec3f01b0df472ab11475a7586a0ad, 0x490971516a201e016f8d565eab995896fb886b64288101a0340004508c03004810c0e00b6d6a64b4d274f672ccda275e6c2c538bb3d67fd82e39b33413b4df10e06dd7ad112e2a248e6e75100f00a90c32072480218d689a, 0x176bdc3f6095eb020ad04ebd94e19b0c9deb1487a886000024086070040336d6a64b4d274f672ccda275e6c2c538bb3d67fd82e39b33413b4df1200460119103934cda610022e821006f836b4f240d61239b91388735eb44, 0xd9a204d6c8529a450b889aa380340065f5049823957651a2680004602002322072699b4c206450040336d6c2c52d274f682c5d9eb53666cffb05c7366682200df06d69e481ac6dd3b5a246d692ce4a8b3de0748e02407a5a, 0x693a7b39666d13af361629c5d9eb3fec171cd99a09da6f890023008c881c9a66d3c8b91f2404008ba08401be0dad3c9035848e6e44e21cdbbaf5a225c68ba880780534e6489b975ca35372600d5ee21b04a3c4941a53f887, 0x4b4d274f672ccda275e6c2c538bb3d67fd82e39b33413b4df34108037c1b5a79206b1b7507ebd6889706d6925459ed71e0748e0240793717690006cc7a1806d7e95a672b6d9a3eaaacc080680001204303802019b6b5325a, 0xd4c969a4e9ece599b44ebcd858a71767acffb05c7366682769be6821006f836b4f240d636e8dad25a880860748e02407808c882ec22872c8ad336980d09f83544175488b70dd80d000040046440e4103228450040336d6a6, 0xccd9ff60b8e101a9b149be0dad3c90358c0e91c049b91380341734c08c03d5167b0fac052d24381182ef5df15ef82586e2e4ffa275e67a6ccd04ed37c439b746d6920224dc5dcc73769816e596bb22382280008c008066da, 0x1006f836b4f240d6151682cf6b8c08a47373a8807a460119100289c08c0358087d05d7c6f5b4c5ee90f04dc18109fd86afec16a94d6d38516a3ade84554c756cb0a142430e8d00d000040046440040336d349d3d9cb416c2, 0x240d636eebd6889706d6925459ef5100f0b6acd5b1638117c6f58a45ef82586dd8480776eb97c66d7643b20eac00f4b7bb00220000600902181c016dad4c969a4e9ece599b44ebcd858a71767acffb05c7366682769be21c, 0x1006f836b4f240d636e8113760f75113798e51c0da5ace5a275e1da6f8900b7bb005c00008008c880372fb4c03002703a470040336d6a6486969a4e9ece599b44ebcd858a71767acffb05c7366682769be6821006f836b4f, 0xc52d274f682c5d9eb3367fd82e39b33411006f836b4f240d636e80f4b42ec089bb07a0baec2d747d7ae06b010c80440000d01204303a470040336d6a60119132fb4c4862ec07ec2c52d274f682c5d9eb3367fd82e39b3341, 0x1204303802019b6b5325a693a7b39666d13af361629c5d9eb3fec171cd99a09da6f8037510112eb74d2035b0119132fb4c03091d2183d5af03422800c97934170000200232200dcbed300c009c0e91c0100cdb5a9921ec2, 0x5d93022846810bd559e09aacbdc2280008a040046446499200100cdb5b09a4e66d44044ba80dba7946b082ec9802703ea64b5a7b39689d798a71767acffb05c7366682769be2400dbaf5a225c54491c0785b0fd55823000, 0x40336d6a6486d274f62e01e9682dab381011800002019b6b61349ccda880897501b74f2880902181f5325ad3d9cb44ebcc538bb3d67fd82e39b33413b4df12035b0119132fb4c03091d2186dd7ad112e2a201ec9324561, 0xc0e008066dad4c969a4e9ece599b44ebcd858a71767acffb05c7366682769be00dd44044badd3480d6c04644cbed300c2474861b75eb444b8a8807c08802bd44fe09aacbdc3200001a045ad8100119132fb4c03002703a47, 0x55d7c67baeb3663b36ace72671cc7ab9f1a80080000902181c0100cdb5a992d349d3d9cb33689d79b0b14e2ecf59ff60b8e6ccd04ed37c01ba8808975ba690036ebd6889715124701e1903f5f1aacbd587e090c800004810, 0x4024066dacfed27536c1d85a7b3d6664b49180786dc52e3b3962ed05a275134f37c6e5b3080d7ab8f5e0da240d04ac6926b076907edd6f80372fb4c486060089756b6b12e9de14801142306407a5bd6dc013ef7643f2f4, 0x2d05f839000030114230510c8000013b10a20035894608c0035881a08a00358a1703000001011022001c93ae15a044005f6c25b3408000ce614407800004a78068000051d00600000522c048001764dc0800800b81d23e44, 0x23a0031566f5444440061d69c43c0061d26ad687c80026b990680002d03f05b00026a2bc578002d077857800c3bb045380026ae105080026a2744e8002d18c04e8002d0b5c4d0002d1a3c438002d0b8c430002d0b7040800, 0x452488ed6dd41edf0981370a251cc0ce35d5765731512ea0d00600dc8463e9309d000009d71750006d50a4d62a200088c0826e0009120f0de1f80ddf19c6baaecae625e6d50a4d626000088bff25e00088e8224400088b41, 0xf863c00673d265e80008714229c2a0af26017b490da2ee000b405e0bc0009a9302600008797a2600015110f0019c439081d7a2184389a1d0d104ee2314229ca785415f7cc9092016cde0681bed798c50f5f56b03e48791d, 0xd8a14c60ef3060a046beb631d85318a1e6cec04c7b3f1b21456a37608c301141be6e93952a251324c0d7317f0126d518858888274006705b4648001113206400000276a6400009d2ee5eb4e662ccc0c0c79900a227400673, 0x3377499c99d0019cc398730005eb4e6660a791310e62d6835f62eb6c279d40495c2fe65ccd88833800338088110000013cc3360030cd5232e003589903200030ceb23200004e9906c79c73a97ad3984d9f627cc5b6b336b4, 0x4a2649160b2deac0dae8df70e770ce86f31e0f0badf1284494ae17f4010d2e933933e3632e1a04042e0619a74f95dcce800ce612cd3800ce0de8d00000052e0cf800d62508a10002f598b4e613cea67039ae62eb7c4bfa00, 0x6b0475149223b483dbe23a43138c4e8002225e4dc80033a6a0bb99d000445a29a80002773a97ad3984f10b3ec4f98b6d666d6864362853183bcd408d7d6c63b0a63143ccfc6ca38030b51bb4371808a0df00b6e9395b3a54, 0x4003110ad1a4f390aba5655988640010fb4a8540010faa0778001682c058000168c5e6ec001685666d800135d446740009d33b9c440ebd3726a04d62314229ca785415e4c0395f336c178681bed78484900b66898c50f044, 0xbaa8e90c4e35b78410ca2d0de0ecba98130a8cc6c65c5202e2580a95715a05c0000052d91980041faf5f522acb882cc180c2ea8801aa2d000009e522a000b859c2192ea8806f21900000a44a200006ec9316028677a1a2f2, 0x47c120619c3386000911751bc881058160b41c8db21945abaa70a7938790a8c57459870c005278e870ce1800c3a4d62ea3e0001bc1d975302615114755208d400002444888006d3bc62dd0f631c2848907ebd0e4d12f59b6, 0xc6287afa5f516e2e11a8513065d46f22028e70f7ab382398410c86617000088ba943200053930d7a1c9a20bd1425d46f2200bc1100b14f244487119be240d605b11ddba2bd148d033a36b69de3bab7ad6de10416f911fdd7, 0x50235f5b18ec628799f8d95a8dd86022837c70e7281808c1444e8004a8944c93033860004eed3bc7756f5ebd3726a3118a114e53c2a0af2605dc3905e1a06fb5e1212403685b344088675ac11d17a8a4911dadbadf0d9614, 0x3a48b52017548000006e7567c9001b0df6dc900006a406c0d80041c01a8f920000ce60e11f000df9b561a22d000630c6dcb3a4000011d21700004edebda6c045c671cea5eb4e613c4263d9f627cc5b6b336b4d8a14c60ef3, 0x4a26483bef5dece0aed3ec8888032e406018ce01b0c74889100000298091000053c6287b79e14d8a63832437d6835d40b3fdb4b5309e7567c3011400b37d7d7226b618378da61c316ecdd04bf09cb7591fb012037c45c200, 0xde635f5b18e0a785318a1e502cfd6a613ceacf86022837cdd1224376813952a251325bd9c13ec4979703b9ff8881547f00c6ba0d86fb6e0aa000011ff3fe000013c149600309e7567c301141be68097173af145f394baa54, 0xdb4a059fad4c279d59f0c04506f9ba05343d8c70a644d6835f5b6f3182144b12402fe9102ab01be2c090024e2ea6d539058868154006710281ceed5e6325b5e6c0886747fe8565c49c000016fa3fe00358814028003628c1, 0x69870c5bb379ca5d6eb10145a15400053c6287b79e14d8a63832437db4a059fad4c279d59f0c04506f9ba6b41ae02f5b0c115c5d4a11253d70d32e240202bc672dda3247ac004d84a8f8b7b240000008f59eb001b14c7064, 0x9cad752a25132470c6fef6704e1cf586f31e0f0badf12fe800cfddacb8bc5f105500066df617fcb85d4060363d600029e3143dbcf0a6c531c1921beda502cfd6a613ceacf86022837d9135a0d7d6c1543798fbe2800f5de3, 0x470ff672a54325bd59d19fcb8808d04e134e30d3e5774880010f631c8984f3a851471394cd8894a2cdd7ea400019cc4488900014f18a1ede78536298e0c90df6d28167eb5309e7567c301141be6e9ad06beb60aa8b11c0b2, 0x19cc510a200000a0c24400014f18a1ede78536298e0c90df6d28167eb5309e7567c301141be6e8d035a0d7d6c640a11252b85fe1a0fe6ba37dc39dc4801bd2224000014f18e1443d0d12e6c531dbcf0998f0797c418200, 0x1822b9201750de050b536e1bed74590fe0610d1809e8273971503ec2d400001139272000ba85a502cfc608533b80d80600d1b190901612489460330a21fc5a9276f5a48ce99c200daf7a4c916a00000a17a4e0019c0b516a, 0x67d89f316daccdad362853183bcd408d7d6c63b0a63143ccfc6cad46ec301141be016d9c324370aa5a8e1ce56022cc1805500015429e3143dbcf0a6c531c1921beda502cfd6a613ceacf86022837cdd1a025cbebad06beb6, 0xbc6d305b9c366e8252023a47138ef6254480002f192110daf51abe40a28fcb1981a185d58085a1bd7c4ef5d7604281f5457238900001685ba70c0021803651c2896a0004d4598b300043f3c8b300027738e752f5a7309e21, 0x5a89120f453af51d22c9c6b6c40a54daece99be453bf835058759c2fa93e86f0fc5d6f8926286b9b034347b576861848af2294006a40ea1d4000a50ea93c3a8005e4ce0f420b41ef81278003657d10f631c299105e9be, 0xab4978001685c4974002e6be887b18e44245af59d337deb914efadb103835058759c381aed27d16e8d5f2051090604ba83402d5e51a800be887b18e4441faf671adb4a9b5d9d337c8a77f06a0b0eafa83f5f1c0c2dd1aa4f, 0x29e150579302ee1c82f0d037daf09092016cd10220b333ad608e8bd452488ed6dd41edf0d9644c298c50f16a48029527b0256d7c580a35dae95128ef54ba97a8611c6708253360d2de1540061d4cc9980000285c9980010f, 0x73ef683f03bbe34747abee5b62052a5dbbb860c0c80c86830d200003868268ebe40768d400002df68a400135280500001686cc500001351002000013514a2940016828029400673d3c2740009d0abaf4431b935188c508a7, 0x69883f6eebd0dad105ea222c68d5202709c69e8b7a7b5003d58111c4bc8d4000027a2a000000272c9ec0065fba77610589a64893f2427a00197d6d881c2176105b2449f92138000c9783d2780007a8091165fbc88a75ebe4, 0x14baf4431a82606749134410050059977240368ac11d6b076b6ea0f6f86c8b5644c298c50f0b769880914a354748e271adb102952ec5dcbb77b192337c909c2f5a1949ef91ed11c07606519c3430630c062190000f50165f, 0x7d4698a94f30e920000ce60e01c0000040e01c000c54dde3a3ae9160e01c0004048a429e447c8f68c783c02f7c61a0c3018600ae99fa342211a800ce0574ae8000ab97ef203dc462845394f0a82773d6660881b4df6bc, 0xc279d59f671c4202b138d96ec3011400b6ce638df3400a78c50f6f3c281921b85507a80b2fe446997905beb63208e91c0b29cad752a25132437ef55d9baee1d79a354120e37e22d2ba30f6a51a1101dabfb38480ea08ba35, 0xd6d97eeb95da3422140b3f07b7654c8df6ba1d9058f4750a640065fbc9bf140b3f0a79136283dbb1765465d75e65768d0880ed5fd05a4075045d4c800ce0b65460009cb36080a70000864dc9aa182a059feb41afb176d2d4, 0x476ced8004326e4d56c5db463940b3f5a984f3ab3ece38846080ac4e365bb0c04506f9ba6b41ae02c2ae5fbc814f0a03dc6280914a1ede61921be446982df5b209071bf1168c3da89c1289925329514f0000a79106bec5, 0xc278846bec50a630779a8167dad8c7644c298c50f0b767e365a62025a8dd9148c06808a0df23553cf91cfbda31f7c4185eb66efc12a2513257645c5d702e76cae87686860061aa4a340f07a36e6ba37c2a8000051dd52000, 0x546a8c0010f6eaa78006b1d548d4006b105a0b40011167a864006b13b676c00168d9276c00168d883d0000a70bc17800055170154000b814e178bd69c170000dc98b1700002ae5fbc80f50c80a373ad0c81aadb589f38e75, 0x46a6ec4302d6e4de02b29e17e845b9aa30c821c4d23fc8a5b5569c366eac15f9cb9c8b2c00168dccafc00002b9cac00011155aab4000027a4ab4006b1d8eab00016817e2fc006b102404800168d20aa8006b1546a8c00168, 0x17843378386cdd5851a19a382aead90010de341f35ae001a334c5fa5fd69ad500000969ad3001265d887d5a60010f6315b62066b8e4a34b30f99cba6e97570e105a40010f631895390802cc0005a0720e4000178edb46, 0x2d0a596e8005bbb14c7349c545e429a1ec28e29512e3703b10d8ea80acdd4d825a6d18c41bdf50158d319e324475dabf46051abd303a4748ab1290d4852ca58002b0548b70bf982bb2b70005eab0ca9120962b0346d5e2dc, 0x3c01916f03c0a25feec95fa34b7454ae08b490303a45d9c67a90add0003d16fadc078f91700a05c0001f205107a5fd81ae00007cce5d37561619522412c56068dabc5be00029df443c3d1582a45b85fc54dd92beb756f000, 0x10e8641e1cb19a146f617fbb2608c35eade4836f02de200618001117d6b78000600bc76c2a8866f0d191aaa30aca787a2aa2fada2f92ac0a79116a9bb02421d0c82d178d786fb86c298c50f037beb7d0ab37217e845b9dd0, 0xaca782aaa302421d0c82d1e8aa8beb68178d786fb8655814f0a63143c0defa6442ad7c9b90bf422dcee81e016c1937e22d187b51692d55aeb656e9865b82a6bf58b200b480005653c21816b723b63d11aaaa2fa2fee8211, 0x6cb2c0065f078a102880c2feb64002290c0178edb4646a6ec433780aca782aaa302421d0c82d1e8aa8beb68178d786fb8655814f0a63143c0dd6917501830c1b434cbf7600aa52baeb48002290c0178edb4646a6ec43378, 0x596361486424041991ee0748b4e94d24ebed84b66acb0017d6fa23d6188f4000600bc76da3235376219bc05653c1555181210e864168f45545f5b40bc6bc37dc32ac0a785318a1e06f912f92cb5a578f2fad95485fcba80c, 0x4b0c2c39489b5171000d629d1700000c0178ed8f410cde1a305653c8d55517d6d17cf6609a5ba0030eb545a40003005e3b63d04337868c1594f2355545f5b4055546048dd82d10e865560bc0a6d7b0a631be97d46fb86, 0x9c84a572000c84a432e0d8be585318a1ebe97d51e93b40401703a4507a91e9d0101a2db46fb5e5c83f916a441a20021bae2252b9000002848b880006647e2a5480d8084678e8a9ac1ab81270d15c51d4b1188a36ec82e8d1, 0x5265860000c01795821ec63910431db68c0b5b93780aca785fa1146aa8c321bb10e866254e4198afdc33375b2d31740002d03d87b00010c178edb4605adc9bc05653c2fd08a355461904389a47f914b6aad386cdd5fad3, 0x997a5743396257aaeba9d5ccc4c002f26708c12ba5b7fcc4800002978ba000631c299103005e3b6d191a9bb10c0b5b93780aca785fa116e63d15517dba021d0caad4f63d9741f3253ba186337624d307b000222e3189000, 0x598000016d264e002f1a1945a5d4060de06c0e6ebb6d14037e0eb260005fd7317502837a6be063fec680005e3b63d04337868c1594f2355545f5b42a30c82fc43a19d7a145522d30fc1f41e06fbe2db4660df86f09cf98a0, 0x62acdeecdd555cbd2a42cc0005a1572ae000180433780bc76da305653c1551aaa30243d15517d6d17c816b7217e84165ad25bb91318a1e5c98501b8874326ec322116e63447b03d0ccc4c94ce463578d14b26186b3193cd7, 0xbe3241b6af51be33235307bf4b359455f2cc000b42cd59a000300866f0178edb460aca782aa355460487a2aa2fada2f902d6e42fd082cb5a4b772263143cb930a037beb7d1665f6c248ecb860748a91e4d1882ccb4d7eef6, 0x6340003706fbb0c4c0006010cde02f1db68c1594f235554b30408555460487a17d6d17c816b7217e84165ad25bb91318a1e5c821d0c9bb0c8845b98d1beb7d30a5f6c248ef03a4548f268c41660a2a916987e0fa0f17eb15, 0x660000b46e4664000babda30482af55e2670cc00006010c178edb4605adc9bc05653c2fd082d21e88d55517d6d021d0c8b654619028aa45a61f83e83c5fb7c5b6a0a1be3321bc275ae55a12a52140c4cbabda3c7b54f15e4, 0x6645d5ed3994a4d077e20a48030c80611aed5f94fb3000043d9db41000ce170a0c9fecec005e3453766f88600bc76c7a0866f0d182b29e46aaa8beb6805adc843a19bb094af4dd75e6cc00ac3418640006182bd4cc99c5e1, 0x5c8b30409666344a6255e36988a59803ddea1bd933036644005034abd882998000222f85a5000bc68a6ec8600fd7c42f1db68c8d4dd88605adc9bc05653c2fd08b731e8aa8beb6842021d0ca7b21a45d986f50dec0d7908e, 0xbe4b2d6ee44c298c50f087432191082d21a20dd722cc1025998d3302fe1b8bab300001803f5f10bc76da307d10cde11aaa30c8b750f02d6e41594f0bf420b2d691bb0aa04908b731e8aa8beb68be59130a63110e86468837, 0x7c80f593326000178948863b6d1816b726f01594f0bf42397cbfef52ead346f2fd66e8299cadebc0b99a7800004d35a6800918eba3a03969a0003005e3b6d191a9bb10cde02b29e0aaa8c0902d6e42fd08b731e8aa8beb68, 0xd1ecf5c0856544dd7480fc680845b99e95d423b7aa1ebe8780d825a6d17c92d9566daa59203da0def15f21462c472ec3241a6146d5e1460005a35f35000178c2f0f410cde0edb460aca791aaaa2fa0b5b9087018d3461a0a, 0x2f288d71b72715af747b3d70215951375d203f1a02116e67a70a4345d4238d825a6d00dcab0a0405468a30df6bc3f9d246803406800053c28e588be31404d2405634c678cb621b1d51aab17ec531d8a8bca235c6dc9c56bd, 0x158d319e32d886c7546aac5fb14c762a2f288d71b72715af747b3d70215951375d203f1a02116e67a429e31c2887a1a0c3da80680d0002d0518a3000004068a30000a78c50f3490158d319e32d886c7546aac5fb14c762a, 0x3400029e31c28d27621b1d50e28d86c531d8a8bca5a6d0a8971b810acdd52900ac698cf196aad21af747b3d1f8d0341e2f446dc908b73dea239791e96778445020243c0dc0d6fc918ee4b98390340036951a2e65cc00349, 0x386b840d03dbc2f917a20abc4068005e3c298c50f22dda830f7e5d9c88d30eda35546192255f437621816b720aca785fa116e6781550874323d1818fe6bc37dc33502ac5180d186414b72708a9034000b401a0340000101a, 0x1cc0340005503543c0d0000aa1835e8866f0178438f43b6865a305605a8d54f372376a8d5501217e190bea10423741b4373be4b2d692ddc8985318a1e1a20dd722cc1025998d129660d3ef1b4cbb2c98c122d2bf01c61d1a, 0x1b54dd132dac15400060a1f47b330c1cc5ad06bec531ca059fa71270d9f6d1be6e814f0a63143c68efadf4de78872f8ae24a4e8f31e801203006de61b19732100f0204c8a61e50231361e0640349102c8a998db528c43a, 0xb800172b880b8170006b104c1540034804c09800060a3d99b62e62db463940b3f4e26f9ba053c298c50f1a3beb9135a0d701b78da66d53fe7942a8d11b19711e94c87981c9f8a948f3a97000d00000b6b0d10000082a855, 0xc0e4fd23cea5c0518001a3879106268551861900d32798d30c700fc0000343051eccdb14c728167e9c4df053c298c50f1a3c8998b5a0d7a1f8875b6f3cea3632e44d8791042a8640353182e2b41c0fb27d0881a20035205c, 0xceb84d9f671a1f88460e271b2dd86034027068efadf43210d116b270120e12223ec16234c8b997a95b51f83d13007cb75cdbaebc8d8000ce05b8b700043d8c70a46047659861a2d48861800002db6598001f51a62a53cc5a, 0x4e3b68df3740a7911a66f3c298c50f00dbc63447e14616e68efadf42986c0619652cc90546c792cc0003051eccc14ef1e44698347316b41aea059fec531c9c76d1be6e9bcf0a63143c0347e14630d81d2393f4127d45bad4, 0x1bb14c728167e9c4df614c6268f316b41af43f10eb6ceb84d9f0c3018c9d38251436068c960bbae6f0aea4000131a618e04360035881c03800358a1b3fe0035894a29400358a673600003051ecc5ad06be66502cff6298e, 0x4806c07e0000c147b33053c88d336298e502cfd38e62d6835d049f51a6346f18b701bb68df37427185318a1e34743f10e0727e91e751b02947fc0e2408688b5938097568f9338000c147b336f30a687a25644698346f18b7]
private def sub_c_0_6 : List Nat := [0xcc5b68c728167e9c4df374beb7d35a0d73ea51920576482a3630479c0e4fca62479966c0b28000c147b33053c88d3068de301bb17316da31ca059fa7137cdd10f631c29ad06bef31f87d4a3186c0e4fd239664ce9921a4cb, 0x2706f8d1d0fc43adb79e750c80681c4c666e1715a3ec2cc0003051eccc14f2234c1a378c06e14c62878d1ef3d8a63b310c364e5966a0550c806a2521b2ca002f1860a3d99829e446983470a63143c68c5b8c32cac9c06ec5, 0xc62878d180d2cb0d193a2d16f98b5a0d7d8a63940b3f4e24e379d0fc42598a9855c160267081808c619582862cc0000149830c003399532a60003051eccc14d0f5e3c298c4b2a2dc88d30688b7cc5ad06bec531ca059fa71, 0x4810e804e0b47ce65cc09803f700ff5cd8a87e846a675e8bbf03bd852cc7704dfa63c25a892c90c407c00619b54b240067312c25800389592a5800267cb099c006574ce0032e209070900005e30c147b33053c88d3068e14, 0x2cc0030cda72ca003382b51f800006860a3d99b62e62db4a059fad4ceb84d9f671a1f88460e271b2dd86034031c9c4df374d6835c9c053c298c50f1a3c89ad8c85e36982dc688fc21a45cb2c3445ac9d321661a67d504946, 0x11182c3201a481318bf85c56866cfd00003f97c3051ecc599829e14a1e3075a0d7d8a63940b3f4e24e1b3eda37cdd10f63115c68cb32e632e024ae16600007f69860a3d99829e14c62878d1ec531d98b5a5f10603f00c165, 0x6ba9246f99f56a0036298e6028e0182960019cc8610c0019cc540a80001900d4c60b8ad0b119b47c0000fe5f0c147b316660a7852878c1d6835f6298e502cfd389386cfb68df37443d8c4571a3c898875b6f3c279d504966, 0x6ec970d1df55937c418200164d746fa276dc67ca115c3b8a12bb28da31491659660019c1682cb00000913a2700197cd1ae601250a1a0fe6ba37c6619f5920028f662d6835e87e21ccdb175b6daceb84d9f0fc56858873df1, 0x1b2dd92981fcbfb68df37415c03779c4a56b318331662fe03004a247323f86335d2cc00001224448000b301fcbe1828f662ccc14f0a50f183ad06bec531ca059fa71270d9f6d1be6e887b188ae01b9c709e21ceacfb138d9, 0x68068f226b6de67eb2284041783529afdc1db5d1f0a8218a58b301808a1188d1865ccb2404b9c2b819a61966001ac48d11a0001828f6660a785318a1e346a5a878c1cc5ad06bec531ca059fa71270d9f38e13c439d59f627, 0x31c9c49c36737cdd029e14c62878d1e44d6dbccc816628d9142020bc1a94d7ee0e47c0a4b300003f97c3051ecc599829e14a1e3075a0d7d8a63940b3f4e24e1b3eda37cdd10f63115c0356a675c26cfb38e21c4e365bb0c0, 0xceb84d9f671a1f88460e271b2dd86034031c9c4df614c62878d1eb41afadb79990dae8f92a10cc1ca5814ce99a8468860009a93848d1860001828f666d8b98b6d28167eb533ae1367d9c687e2118389c6cb76180d035a0d7, 0xdb46f9ba21ec622b806e71c278873ab3ec4e365bb2d4c89adb79e45080430443395fa950fd4e5602ad2f8d0a6047e80065f3460608d2b086936098d1a50831db71fa0001828f6660a79132281fcbe03762e62db4a059fad4, 0x1bf835b729ab1b484ff80d00007c06860a3d99829e14c62878d1e44cc5ad06bd0fc43b175b6f331d84f3a96630c7e82a8640348fa630884db3e8b30002cc07f2f860a3d98b33053c2943c60eb41afb14c728167e9c49c367, 0x19cc2181f0019d738860a1f47b09e21c4f98b3333ed69b6b6285318263940ef31af9130a63143d7d59f8d94e2dd8df1386e8d9c0681fcbe2b8b30d8cb8a432123d1a30f220c4d00b81f2290c1529e47f0c348ebf5aea53, 0x6ecd106d057054141be85c1f8ad0b1df2be27191f86621814702aa52ccd31730500019ccb3166000008f796600070a6610c0019cc28050000008280500019cc1502a0004d44a8950019c07d0fa0019cf158d10004d750843, 0xbe2800f780021981d23a7915390948166535c38dd013b1b0e8ff94a2591e0b30004f22a721290c0e91d4d58da427fcb30004f22a5f2a732180006c00dceb9c7118a114f9884eb43d9607cbd19d086344746441f47905e895, 0xc89914c5ef3cb861886005da397f62eda502cfd6a675c26cfb38eb43c8304056271b2dd860340a1e35cc7271270d9cdf3744b836006c4d15d1047f35d1bedb861ed42cd8341f3344047bc07997012570fd000cbe1cd733f9, 0x5c60030cd585b8003381993320020f1a5598b40000028f6b3000069dfe8f80065c1b030c1b39a44e000d56c5317b6940b3f5a99d709b3ece3ad0f20c101589c6cb76180d00c727137dbcd4b0a266d395f40453fe000d5053, 0xd65a0f6c2d46ac6f91c2170d98b1b8853c63078d290a3591ef2e290c84fb27487c1529e6f8a0352f81d23af74e9826751fb3f6000013b464c000014915c8000012c35860035a0d7c43adb2f8ae9b03ca61a6d332b714eae6, 0x16640bfeda6e45350f0d96ceb916a3266ec8e91c1fb1809d1a005c31e1b811df17c5419002f13257699800023c8253a000ce64788f000d8bbccc73494b45e73a00ac685675ab3ec559bdc5aa2502ddf4d33f2a8dd86063f, 0x33ecf40017a17199829e44c8a878a6e623219d738b2633608c2e06ec1c13c3350667669578acc7c59719e800c335399d800cd58680700e001b4d9bed72a79d5a12c3dab97f389bd4122e31097accc75f13e62d8a14c60a81, 0x6ec8e916238180d019e888dec08d9300f599468d28d4186e6437036738db8590df6ba0380065f2f42e33305343c5357222ccc5b68c86b4c439d5a16d3daecf4078a8599bd4d28d4046cd4f7a9d4017c4c7b9c164d74660df, 0x892351c887383837c8fb6e4d40d9980000052bd350000a687b2e1f52784f0000022784f0002c3dabb4f2fe75ce2d09351bd6602e31097accc75f13e62d8a14c60a81017ad0c817f2b9b69b9374c885350f0d96ceb50072e4, 0x40064aed13c0019c003b4f0019d439af1496cf40051ecc49cb33058502cfd389b447d97f389d7a1f88460e7567d89c6cb76d6835c9c3674627076d2d4180d00df374de614cc822f457b4c078a8deab417194d01c4f011acc, 0xcea75d9f671a1f88460e271b2dd860340d6835d3893837dbccc800e64c4f01193c001b4f2f97a17199829a1e29a305b3e44cc5b6b62b746e475f79e75dedbd76b8a867b21d3922f36a92c3705969eb90b113c7d8c06f8adc, 0xa6d692241b1b008d660ae34ad68000f21a9b5d662a06b40036be7567ccf5258596ae3c9a9a446b20030cd9c6ae0011f17f2b8b91a8cc36a6d540041e29a54a6c0f26a6000014236a20028f6660a6537311c1db4a059fad4, 0x6b4db9350364960032f80accd43cdc990d68a0710e13ceacf86fb5c2ac3059f8d7d8bb696a671c4e365bb0c045002db398e37cdd1a06b60a69c8da05845e8ad18b536b5b4c181a75ccb31b08d86b40000141f6c20002c65f, 0x182a042c0d767e36538ad46ec6d0df138180dd1b3a3147ccc12593cdecce971ad01b19722493c00147b31272ccc16140b3f4e26d11f1bed6835e87e21383ad860853cea75d9f22f45797c9e35567a92dac86e0b236200b57, 0x6883682bed8054df5b8230bb4648776d72a42237b337674b9322a662c6362adad0a3ab30e60cb0fe129ce13c001a903f87f0019c0770ee0019c31b9c10008af69e5fceb9c6879d7a3c8bf10b3ec4f98b336b4383b6939053, 0x2cd8341f3343de4f29400f33265cb30007c8f683713c0004f03051ecc5999390535021630a63143ccfe1a2713681800022bda797f3893c17062f4e6af1b68b85099d087b2ce081f15a848d9b431f43a07ce4447c2f44ab76, 0xd8bad84418bde7970c310c00bb472f98e18384f22afd3f4350859ffda603d5036e44e180b31660006a829e44c8bb472fec5317b6940b3f5a99d709b3ece3ad0f20c101589c6cb76180d00c727137cdd12e6f3a1f970069dc, 0x6ec301a018e4e26f8b305566e1909e6d352c28a72ef5672732f898f3382491589200062cd56d352dad06bec531ca059fa7127143cc7ae6338670006b41ae790d56c5d6c62f798fc40131ae9192398000d5053c89ad06b9e4, 0xe211a1d7001a903d07a000e203d07a00197cd56c5317b6940b3f5a99d709b3ece3ad0f20c101589c6cb76180d00c800f053b4f7ab362cc000c59aade7970c36d1cbfb176d28167eb533ae1367d9c75a1e418202b138d9, 0xc81e980ab45cea5af8cc67c4800c9073bb41e8006d73166ab79986da397e878c1d6835f6298e502cfd389386cf9c7099e4ceacf8056271b2dd92e1bed6c191f605c31e1b83d4c6be2f88c92005eebc517dda7e40c0eb87a, 0x18647c0f8000c06f8b02d6835cf21aad8bad95a28167f97cc5eda31c9c4df3743d07996a675c26cfb79e7153b418c90f22f668d4b09200197cc59aad8a63940b3f4e26fb5a0d73c9adb79e5ccea61b6890cc0e24b6b966, 0x1f0002fb61229a64766d763f40035a0d7355b14c728167e9c49c1e431743c0486401e3e00067131784f5a1e4354a059f8c1ceacf8056271b2ddb62eda5a814f220d7d6dbccc750f602ad11c5f160424b6b888a149647c092, 0x4e26f9ba6b41ae4e379d0fcb99d72f87a24a6d0f31e81243e270a279ca024b329d2ebbd43733a7d81e8006d1db338513800d6835cd56c531ca059fa710f4798c5eda37cdd09d1b424a14c0691a1f1b451e24a3467e86a473, 0x98c171f639d11041d25b5d236a6c00619ac492c0018b355b14c728167e9c4df6f3d687906ba7440663ef8a340002a5486421f0a5d4de07c12bdd01800d6280c7c000cb83602ae0b879328790920006ab6298bdb463940b3f, 0x1ae790d56c5d6c03704dfa540ca1655c5572aa2a5aa8001866d4aca0019c1652a00006a829e440f4d332e18bde7b14c7675c26cfb5a0d73c9ad8490649c243303a475c08d13c8a9502cfd389bea1fb686c00d2164587946d, 0x672ce308aca0001eaf1a9b92e3632e18b355bce26853c88d336298eceb84d9f6b41ae7935b0920c93848660748eb811a0a9502cfd389bea1fb694800d98c1707e0e77d97c5ae88862abd5248df496aa2c1aa8000c1f03eb4, 0x12578f6d28167eb53388c101589c6cb76180d00c727137cdd12e6f3cb819270a3453725d012a85948fc3303d3247feebe0fc20e09791995c6a6c00671416ce137d005c60033826f4de0003303d47f7677ab030eebc8c93fd, 0xc8fa1720559948fc3303d2dd75d81a005e4664f41ffbd3841718920006a829e440f4d30c5ec531ca059fa7137dad06b9e4d6d9d709b3ede79704929b44e95822bec1240033a98bc26cfb5a0d73c86ab62eb60a79103d34c, 0xa0c1e8000926037c4c59aad8a6391c053c881e9a66f3d6879287e5c52c66af58644073854d800ce6668cd00035414f2207a699b14c5eda31ca059fa7137cdd16a6b41ae7935b6f3cb80373a892bd9394443374ac06022846, 0x536aa1980004e484af1aa800000a4229b00050b7e5e31240032e00dceb9c4c5eb4355b6a87e131ae7936285331ca0779b3ed6d9119fa715a86f89c07a69824980ab44717c58129bda28f1251a344e958080469e525079336, 0xacc22061ed72ccfb1cd06e0c400033062c1af51718770c4000281aad8a62f6d28167eb533ae1367d9c75a1e418202b138d96ec301a018e4e26fb79853320035930292cdb5dc993d31e4f4006706f2cf4000023a074000092, 0x355b14c5eda502cfd6a675c26cfb38eb43c8304056271b2dd86034031c9c4df3740a79106beb60f46b0851a583dbcf2e0d801ad3322840cbe741a88184708ad4d925284570d033d1529e4864c2c0e4fd23cea0384f43154b, 0x34bbce1a8c382857472dd79b8818445d807ea980c4c707e000c59aad8a63940b3f4e26f829e44d6835cf26b635842a0f6f301a741a88184708ad4d9252845719ed4b0aa220fd9a00002a53c90cc0e4fd23cea5c01dc00050, 0xceb84d9f1a583d43f2e0d801a682f19d8537bf36ac3507e30d024146aa3959bcdc07e000014a16aa0006c65c0a01e8311a0bc6034d505383dad06b90a358a059fec531c9c4c5eda37cdd03b9d8537bf3221e4d6d9d709b3e, 0x4e262f6d1be6e81883bc35bc630c06c1e0b0a6c1f9383c9adb3ae1367c6968795d1cb3719bb552ec812bd5d71beaddae8e207e003381762ec000286b41ae6a82987a2146b140b3fd8a6393898bdb46f9ba0620ee4e0f26b6, 0x270d9cdf6b60a7911a66f3bd885d1d1fb0d8ed0bb3eccb88263dca10961b00005b2ecb60104c62ec0003e5f10b65d81f335bb175d001760018ab37b8ba0cb68d73032ec0006c65c0a1ad06b9aa0a61e8851ac502cff6298e, 0x6ec30341ed85a8d58df1380d812c2d87cbe20c2ac2da35cb62eba0009600315377ce8fb200e5c1768263dca109612c0018e4b4d24bce2acdfa68056342b38ff16371ce9ad59f38b544a05bbb3f2a8dd8606b2d07b616a356, 0x67fb14c7271317b68df3740c41de1ae443c9adb3ae1367d07b7980d07f3104460b097370321018700fc0004bcf412c005ec69214cc76f30159112d6342b2d30bce3fc559d35ae2ccdfac9bbb3e6e2e2d5169ad6ca059f954, 0x5361881f80024bb56f18620006d0d9de30b6000286b41ae6a82987a2146b140b3fd8a6393898bdb46f9ba0620ef910f26b683dbcf2e0d801b0d42c29b07e740ae3510308e19e83f0003632e050d6835cd50530f4428d6281, 0x4e24e0c59beceb84d9f6f318279321290cb83612b243a751f0c40770301163b0c833ce75b700f1bed843e2860ee000014290f800274c384703223b077000188764730d8000281aad8a63940b3f4e214c3d41e01acc01f85b, 0x3c8304056271b2dd8603400a791379e5c1b11cc61eff488990859168750f4a60776999148d0148702edd690701ed776991b145b5d7e877000009c90bb0010f80280dda2762398c3c0e91d2523c0a1ad06b9aad8a63940b3f, 0xb81c9f9d848e1b03b89230bbfe3c94c9966c21c0c89b93a48083f001b44d5053c89ad06b9e4d8bad8c718b1109589234c19000006850355b14c728167e9c61f005da2760366b41ae62f6d1be6e84ff03ad4ceb84d9f671, 0x235bfe620e22480036c86987131c73907000322bb092202000014a8190002c207708c1e8000029641dc0000dcea3632e290c84140c5eb4355b683d6131afb142998e503bce0f1a52146b19f33f4e26f9ba03fda28f12543e, 0x184564001aa502cff6298e4e3ad06b98bdb46f9ba13acbe14f221e4d6d9d709b3ede63066e0e518eb9db733d508118cf959001b6434862125bfebb4dc18631ef1b6ecbe5fd73a8433e5500065fdb21a49d2846dc37dae907, 0x6dd650650f26bab708d97900197c8d5848713a5420cd6dc5d80003f31784cd56c51839d59f18e502cfd389be01ab30aa0c8db21a76d374de614f5a0d7bc60149d18622a5652211617d0f4ac8003166ab7983f2b246ac2438, 0x2f206022846760681809b4be2e758160b8a35b4480f20cd844bc8006023364a36eb2846c6535d368002f63ec1e582eb69a000062cd56c531ca059fa7137dad06b9e4d6d9d709b3ede630687eda07e0361c4e956a33580a38, 0x1ab336c8693166ab6298e502cfd389be0a79133ae1367dbcc609542b2320618ecdfe910bb1796985640003f01ab336c869355b14c5eda502cfd6a675c26cfb38eb43c8304056271b2dd8603401ae6393893837dadb79d0f, 0x31ca059fa7137c14f22675c26cf86083f01ab303487a202566f1b4c186958bc9544885500003f2021e806accdb26ab6298bdb463940b3f4e26f9ba053c89ad06b9e4d6d9d709b3ede63049213a110618ac9ac2b20001f87a, 0x346cc0c5eda502cfd389be6e99c709eb43c83073ab3e01589c6cb764b835c9c644d6d43c1fde36988a64bcd4868a6d048c36aa69cffb26c166f0ae8e59b0a7d99b6eaff764ee52c6737ab7ab020077c57595900062cd56c5, 0x270d9c571a351b9c4056271b2dd92e644d6c0fe8d088afe67d788ccbe2800e65e6da85d90e9799846d165e07b82bdcbb0003ea904fca9c996fd8da0003ea34d0ef0e8745e400524a30b2cbb00001a6ab6298e0a6550d28d4, 0x2f20014e1f51a6a35209a5985000da0e67db0ea9d0b41cc000fa8d343bc3a611b459d0ea704d320640c001aad8a62f6d18e502cfd389be6e830709e7567dad0f265f0a6350d2c34de70dc7f35d1bedb8ee4e530c7d6878d7, 0x6ec14f226b6de66401f80d2a86946a24151a68d98159cbe2b94d8622fe570c34345c930c69a3a0308e272c373243f9ae8df6dc770bb0c350831802de6b18800445e9ad4ce519956206398a6179290f7e3c8e6001382c0309, 0x7fb45682cc3808a76298e6603521a437437ad06b9e4d6ca059fa7137d9d709b3e4e0b60c95d727143d819ff400d56f8b3760212c8180031743cd50c1d6835f6298e502cfd389386cfb68df374ce384cf267567c02b138d9, 0xacb469aea3859c2206fd75b1ead4cfaf1572330acdf160e802ed103001866d095900062cd56f301a14c1f8e6da2b41661c0453b14c73301a90d21ba1bc88d302a9032a840c0067335c550000e635414f2234c0aa62f7980d, 0xc24650fa1030006ab6298e01a39b68903030119720e60003981f80dda2b30e01aad8a639980531a8b4114c3418725d4da8d4829e45498b502cfd389bec89ad06b9e4d6d9d709b3ede7b6a1ba7043664881e5f2fe5707f2e4, 0x7c000d56c531c14f220640aad307341e32062f6d28167eb533ae1367d9c75a1e418202b138d96ec301a00295107fc3011a0809c4df3741ae0fc06d2701840c3115cc0e4fe61d1a48e19cd82b1982564006700ce19c005f6, 0xd0000d50e62dc6435a281cea62f09b3e3c830429e44d8a6383205569997c1f846030a90aca846dc37dae156db4d759fa711ae6f9ba13a83cb533880ac4e365bb0c06800a5441ff0c046a879386ce9700683e1de7be1a068, 0xcbe0fc230185485654236e1bed7540b3f4e235cdf3742744687341e320b533880ac4e365bb0c06800a5441ff0819175b16e07d83433a0b0d0b8c988e26a60f80065f355b14c5eda502cfd6a6f3ce2bc9755daa14b987e5f1, 0x83c62f6d28167eb533ae1367d9c75a1e418202b138d96ec301a027137cdd3220d7d6d43cc800d0521554434c3ff97c8d1592740fa61a6d2626656e4d853ab981f000d6862f6d675c26cf8f21aa18214f226c531c1902ab4c, 0x4e24e0df644d6dbce8780d9869b4ae1310b2666aacd8c1655722840c8f83724651a9b930ac9ff06183a832e6c0c2a1810098041624b916237059c809612c00006adcbb4b98ac800cbe4e4f41390006ab6298e0c8060298e6, 0x1839d59f00ac4e365bb25c5a814f220d701a80179199be300af4ae35cc19b06867412564bc800c3367cac80023597cd56c531c190228180a639b0941e317b6940b3f5a99d709b3ece3ad0f20c101589c6cb76180d012e0d7, 0xbb4a58ff830deace4546d72b23c8338ae0ccb25ce1b400062f38e13d68790d528167e3073ab3e01589c6cb764b9b14c750f01ab98cd030c1a180331ef35c0008d65f08a6ab6298e03062f6d28167e9c4df374ce384f5a1e4, 0xba482cd75da3687fcae131dead4c54058012258001aa1cc0ff5a0d7502cff6298e4e262f6d1be6e84e44b16e0c80f88d05383d350b6979ba597c23045030b533ae1367d9c4f20c101589c6cb76180d02879386cf9135b6f3, 0x50c6b8001aad8a63b5a1e431743cbca8632e5655417900159d939790000f8d56c531c1900c0531cd078c5eda502cfd6a675c26cfb38eb43c8304056271b2dd8603404e26f9ba0d7271ada8783fcbe4689ccd412c5b8b6979, 0x69982ca999a2f26b8da56daaa350d3a497380f8006197546d000096354398b716dbae62e87ec531c06032053c88d30cd3012a778c1f8465481160f6b41aea059fa712706f8f26b6ceb84d9f6f32ba6641eb931e525c0480c, 0x478928c88966981180c5f608aebcd19383c9adb3ae1367d43c06d4a11182cd03e4602ad247adc104208006731042080011a30d5d89d096000118229aad8a6380c0531cd07b2218bde7ad0f250fdb40fc068645480f84b5e3, 0x602a5af58820006a8298e683db14c5eda31ca059fa7137cdd3226b41ae7935b675c26cfb7983f07db451e24adb268cc88966982092b0f29e40f8001aa0a79101feb41ae62f79a8167fb14c7271db46f9ba0e683c0fb68ed9, 0xd6c63940b3f4e26f913ce141220a728f286e5b4b703fb0943c609386cfb69ba67101589c6cb764b991006df1bd63f0ff8302ca2c84460b6ba37db71dc0794fccda0b12c5fc9ca24334668000023f8668005d7bb21d84b000, 0x1cd07b79a279c3ad06ba091053976d3742707935b675c26cfa8780d1e50dccd0cc6ba682f1c97a4e30d4322d0126680005383c3049c367cbe4e5730ae1fc024a90923400001f1aa0a639a0f18bde79d709b3ed6835cf26c5, 0x320036632b51106d2a59ff66669d368e0bb2e64a901702e000c59aa0a639a0f6f307c89e70ec531ca059fa71d6835d04882c887935b61307f9d4cd4c6ada170b1088c1666ccd00007e0fac218b355b14c728167e9c4df053, 0xcb7c6f4b5d492bd59c8df5612c704a3a572c7af550e60c194001aa0a66686a0e683c40c02c97317bcc1f22707e8a61bec531ca059fa7137d3875a0d741220a72eda5a99d709b3ece27906080ac4e365bb0c06819135b50f, 0x1589c6cb764b99135b03f01a22032ead2ca330bc98f5ead77048b2340bde015d707a664d700035414f226b41ae79362eb611181d23a8167e62f6d18e4e26f9ba13fa1e3049c367ce384f3ab3e01589c6cb765a83f0b10e7, 0x6ec97006ead2ca330bc98f5ead77048b2340bde015d707a664bc8001cc05cb69aa2dc14ccd103c0e91c0283e83c62f798d486e9076298e502cfd389be44f3875a0d741220a728d3bed43c609386cfb69ba671c267933ab3e, 0x6ce638df064d6dbcc2981a802c991c0b283c53672c371e46800018b07e0f8d50531cd07b7999a1a90dcd72b502e5b4b7103c0e91c02ce1d8a63940b3f4e3ad06ba0944f43c609386cfb68df374ce384cf267567c02b138d9, 0x3738875a0d7d6cd5504ce123cc06f8a00bae64901acc1a90d21ba70368000dceb41af8860f1a56aab31048d823ce75808febe30d5019ae00143c056661826e540b3fd6835f62eda5a984f3ab3ece3887138d96ec3011400b, 0x8820e06c1a000178f6aefc0a7911a61b9502cff5a0d7017b14c7064c43ad8c801a47e0f5650a235c08cda1ae00178f6aefc372a059feb41ae02f10ec5d6c14cda16ebae802f8b019ca3ca1a4371fc6d0005e3dabbf32234c, 0x200d74739a098c6800000accc14f2234cd8bb68c750f372a059fad4c279d59f671c42307138d96ec301141be6e9ad06b80b680970326b6de66400d1a047e0f5651ae14408d4dc1e2dce0aeba00be2c06728f286e3f92011e, 0x3aedb94aa00a447700b80035414c7310300a3520f22dda830cb696e92e62f7983e44fb176d18e502cfd389be6e99d709b3ed687901f99c341754ffb03532680001aa0a66946a5e392e68cc7ec531c02b4e6f3db5ad032437, 0x2ec5d80003e35414c7341e317bce70a27a1e3075a0d7d8a63940b3f4e24e1b3eda37cdd338e133c99d59f00ac4e365bb25c07e824414e533435081805c0f25c0b96e2da5e705a4045a30f6a1a0be37ad7b9ff060a7f04a99, 0x698034c5e71c27ad0f228167e3073ab3e01589c6cb764b99141f0e683dbce70ec5db4639389be6e810105e0d0cd91f24651a9b9332fd0f1ae4e1b3eb607e89c9c9441e42b8f7c371040244915c2ff0d164df140179861d27, 0x2fe030cd00035414f226b41ae79362eb6110d300698bce384d40b3f1839d59f00ac4e365bb25c3df97f22c1edb4b5060340a1e639389386ce6fb79df1400a75fcddac1c84c372961502c8f5b5d6dc37cbc80035414f22017, 0xc8991723e4808138540b3fd8bb68c727137cdd105e0dca35372606607fad06bb4c2725133ae1367c7935b0f286f97e878c1270d9c570882ec5e4c7b0101b9c4056271b2dd92e1ef5a8301a060653afe7070141510d0cd8c3, 0x4e24e1b3eda37cdd07341eceb84d9f1e4d6c0f81fef344e4e722ce108082f068662883c857437c8f92328d4dc999c4056271b2dd92e00d1105d8bcb0131e66900402164d746f8ccb185d8000e635414e0f18bde60f913817, 0x1ae79362eb607ea059f98e4e3b68df37444f9100bb4c27391670840417834331441e50df23e48ca3537260d3bec37c66584b195a9209030ca1940041e2a4e640a1790006a829e4402ed332f98ba1e3075a0d7d8a63940b3f, 0x4e26f9ba20bc1b946a6e4c07fad06ba276984e72fd0f1824e1b3e71c267933ab3e01589c6cb764b9ad8068662883ca1b8ae2ec5e47f35d0cb7c47e200d5afe461059a34194003012ec0f8d50531cd078c5ef3ceb84d9f6b4, 0xceb84d9f671d687906080ac4e365bb0c0680639389be6e835c9c644a1e0fc068176999149c86598c3f136df1986b98492a8028cec049753fe2a3070170006a829e4402f91723e480800f87341e317bce70a8167fb176d18e, 0xa639a0f03ede7ad06b9e4d6d3195a4e51f97c42e227db4b533ae1367d9c46080ac4e365bb0c0680dd09c50f07e0349ca6d5cd30c492a80280259d9754e87fd998a8c1c024001aa0a639a0f18bde60f913ec5db4a059fad4, 0xb83f15a3e47d97a41e888672a99795000ca0000b9aa0a639a0f18bde60f913ec5db463940b3f4e26f9ba644d6835cf26b6a1e0fc06e7598c1715a0096985182aa747c8fb04452049669c048003166ab6298e502cfd389be, 0x2bb304bb0004e69e45490d22e44e3691300178cd50531cd07b3a98bc26cf804eb41ae79362eb631ca059fa7137c0fb79ce51e525c0be446981576d37428c5b4b75d744e4e28783f23cfb01c08845a5768d0c32ec0033ae71, 0xce2ce137d0a3340000b9aa0a7911a6055d6835d40b3fd8a6393898bdb46f9ba1461cd07b7983e44e0fef1a290125b4b75d72707935b675c26cfa87ce51e525cbb18fbe28001edd873e44f0393f48eac57bae0c12c501c092, 0x4001ceed0820003980496d3545b80b85383c62f7983e44fb176d18e502cfd389be6e99c709eb43c83073ab3e01589c6cb764b8b53220d7d6c0fc06de369975d149460aa194bb3011057c59bb02400ba41ede281666832800, 0xd8a63940b3f4e24e1b3eda37cdd0298e683d9d709b3e0127935b03ede689cb703f27205ca3055105394790ae2780353a3370dc5d5f10925e30d2ed5e618669e9397600197f6298e502cfd389beceac054b0825cf7c59bbe2, 0x31743c60eb41afb14c728167e9c49c367db46f9ba0531cd07b3ae1367c024f26b607dbcd1396e07e4e40b9460aa20a728f215d0dc9e00d2edb4cce03806069c490b2a4f0d1ae8c61877981c0000cb97cd518ba1e3075a0d7, 0xc3351c8f000d8a63829aa80b08bda98820000ff5a0d7354a059fec531c9c4c5eda37cdd0298e683dbcc1f2270ca4e72f8092dc05e878c1270d9cf26b6ceb84d9f1460aa20a728f215c0e1005f131e6708f0380001972f9aa, 0xd6835d40b3fd8a6393898bdb46f9ba0e683dbcc1f2270ca4e72f8092da5b80bd0f1824e1b3e71c267933ab3e01589c6cb764b8b535b00d332801795f15c6c04c7ae6c1b394330f22790085745ac0e91d589d75ea47857000, 0x5fa2c8f5b5d6dc37ccd0001f8c090599a2ec000571aa0a79101c0400cb97c730092da05e0f18bde60f913ec531ca059fa7137d9d709b3e183ad0f219060263d734e553b8397ea7c3d6d71b70df28c000d5053c880e02003f, 0x67fb14c7271317b68df3741cd07b7983e44e1949c8092da5ba878c1270d9f38e133c99d59f00ac4e365bb25c180b535b00d28d7c581176c1a198a23f93de1baed29d52c3ca2799a15c0032f853c88cfb798c1db57694e830, 0xbc797d1d994a4e4ea208fe184d76990df18c8e2f3200332bcaf89088fe5fccf88832f4019d0b50006a829e44d6835cf26c5d6c62f09d1a018220bf99f28c0020f1526a63c973ce5288000571aa0a79101c04007fad06ba81, 0x7108d8cd8000c626ccd19a001866cc19a0019cc4d89b000ac4eb90875623c84000ce623c47800c3365c8400001599b62eda31d3bd40b3f5a984f3ab3ece343f108c1c4e365bb0c04506f9ba6b41ae02f5b00516bb705f644, 0x180d00410ae052a20ffed308197cb696e4f384a879386ce970068e55cebc672dda1e480179437be2b8c7f18fc1ad74330df199009b723a3b85186183600a7022d273226652c2d0016a5591997f210669d670e3371b884000, 0x18c30eed0055e516939994a00d48cd1b876d1fc4799a000035001767f38343319b0006ab62853317bcf3ae1367dad06b9e4d6c63940b3f4e26f87303e0121941feda6e9079139392899101c19002eb53388c101589c6cb76, 0x120fe0f227272510844d81e50dc7f35d1bedb8ee6440706400bad4ce202b138d96ec301a008215c0a5441ffda65ba879386cf7c5808cc28c68061956381614a3000ce2dd8078a85488cd1d1a00009e7090d73c9adb3880c, 0x9b03ca1b8fe6bb9101c19002eb53388c101589c6cb76180d00410ae052a20ffed30805b4b725c27143ccddf15cd768cc99a28c5fccd000355b14c5eda31ca059fa7137cdd060e13ceacfb5a1e40cb97c29ef31afad87303e, 0x4e26f80486507edd09c88215c0a5441ffcbe5b8a21089b03ca1b8fe6ba37db719a0e61641b5da018800bf9462100035a18bdb41972f9aad8a14f79e75c26cf86b9e4d6c63940b3f4e26f87303e0120fdba41e44e4e4a2108, 0x226652800b50c6eb1db70e37423e1dc7f37002400063137710a208fe1c6e9d5c3b37018c00619a92510001aa0a639a0f18bde60f913e440706400bec5db4a059fad4ceb84d9f671d687906080ac4e365bb0c068035f5b18e]
private def sub_c_0_7 : List Nat := [0xd8a14c6098e503bcd9f6b6c88cfc6ca715a8dd8df138180971ba3401cd07b0903e44e05d3c8092dc5b432e5f2720e02008215c0a5441ffda64204901401866ef8b015cd396ed0f2332bca1bae3c1a199cc8c300a7022d273, 0xdb0dc10817ac46255bb0576fb7c86d02a1a2db0f201fc886773b94f07e036f3a6002e0e006172505b5d520882c74741f000004aac1c000da2314999a344e3538558402e0001fe75ce2028c5eb43206ab6d627a1f84c6b9e4, 0xcc45eb118a168629c4e8431f425738ecb1d02f5bb3440aedf6f90da05407f2219dcee0fc068382e5b5c4451a504a928e9630ca003688c5aec6946a1a30c60032fe7501229c5089dcc410c7d342ce27047cecb6863a05eb44, 0xb636f81214dfa8c1684349aa3b81f000cbf9d4048a7142277310431f4d0b389c11f3b2da18e817ad136c3704205eb118956ec15dbedf21b40a80fe4433b9dc1f80d07c18c1c0652e457936ed70182214151d07c0032f809, 0x1f4d0b389c11f3b2da18e817ad136c370420255bb0576fa897118da0545e90a23006f354770650019d4048a7142277310431f4d0b389c11f3b2da18e817ad136c370420255bb0576fa897118da0545e80f94f07e0372f83e, 0x1f4255a20576fb7c8328382e40faf183f45207d686446999d5a11c11f3b61b821044a53c6a0ee9054caa14d51860ec4420a332bc9614c411e000061812bc88a8d60b1040001f5e307e8a40680914e07d6867514227731043, 0x426c4d800b8578c4d80007d78c1f809cc4674bd623142d0c5389d0863e84ae71d963a05eb7668815dbedf203f911a606510430d1480d5a023e1a08f0000245089dcc410f3be2314fb2c746716862f5bb0da0546740697a, 0x7cd333a8a113b988218fa6859c4e08f9d96d0c740bd689b61b82102f588c4ab760aedf6f90da054345b61e433b9dc1f80d5a01941c16fc245c84108f02c9dd1f97809579cba84a000058a789b41550b0884a121bd425000, 0x3ef640b7a57ba6128006d134689c6a70ab081280003ebc79d4048a7142277310431f4d0b389c11f3b2da18e817ad136c370420255bb0576fa3446d36c3c8674bd67703e53f1183f095c0831de74c005c0b80001229c0fe44, 0xdb0dc1080956ec15dbe97acef88c1fed1e0412a0f1a50c6012bb6fc0940020f13300818c006d10122844ee2314fb2c746716862f5bb0da05405c1e9c11f3988218fa12ad102bb7d44a5eaf919d03e53c1f80d3461286a0ee, 0x17ad136c3704205eb118956ec15dbedf21b40a868b6c33b9dca7acc5c8010aa0d42c6d6e1a51da35c28b0863a5e00d5f183006003380e10c6000048a703f9101f34cbc79d45089dcc410c7d342ce27047cecb6863a05eb44, 0x29e00cb7972bb174eee1610c74caa103b110a4401800be435081863c0e9168d2470cb45d49063000b956286500000b040630000faf1efc07e1291480d01229c0fad002f911a6675142277310431f4d0b389c11f3b2da18e8, 0x4202542bb7d44a5eaf967729fbf0018371a83b9665329aa5c81db600060000680914e07c1f84a5a02844ee23d963a338b4317add86d02a02e0f41f6622f410c7d09568815dbedf23823e76c3701a2db33ab423c9910cee77, 0x863e9a11c11f2d136c3704202542bb7d44a5eaf967729e8481b8d41dcb32994d52e40edb00630000faf183f0948a40680914e07d680a113b88f658e8ce2d0c5eb761b40a80b83dc88d333ae620863e9a11c11f2d136c370, 0x863a07ce441f42f5a10956ecd106d057db00a9beb70be40f9a601707a12801863018a6cb93476c01701daf9a3b038440030000faf183f0948a40680914e07d680a113b88f658e8ce2d0c5eb761b40a80b83dc88d333ae62, 0x5983516864468c53cde83853797c1e954698d6ca9af90094768d70a2c2e72978cb02fc20c1828bc20f8006a40500a00067351e05c00670012024006a40d60240000dceb9c41f809c462845394fcc4275a1ecb38207f3b97a, 0x30661c0bde202e0005381fc4600c1203d47e180c083f07e0009ab6507e003398240480000519d01a00c5381f29a5eb118a1687478218fa12b9c7658e817add9a20576fb7c9721630123e4a3e75685b61b82101b40a868b6c, 0x982ca9d5b12005d2211c0948c1b065f5b018c04800c3b064318000052b0250000146740680314e07ca697ac46285a1d1e0863e84ae71d963a05eb7668815dbedf25c858c048f9db0dc0688da6d99d5a134629e6f4c0de1, 0x5a1911ce0cb0139142026602e472ad8090019c0798170019c4050a7142d0e8f6cb1d02f5bb00d03eb40a7f0a006535660d4076e7065b26c465e8218fa12ad102bb7d07dbf4cedf25c858f3ab420123e76c37042036815346, 0xd9607c4a8e8c885345eacc6ecd106a0da0ae0a9bedf25c858c1f6fd4240fd93009a3ad6f059810809100b809000028a7f0a0766740680314e07ca697ac46285a1d1e0863e84ae71d963a05eb7668815dbedf25c858d660d4, 0x1ae79362eb611143c6098e502cfd389386cf9d71381767d9c46cb761800340194d5983536d2d45a0b0d14b5bc16d30bfed753616118860888cd81f000ce7ad40b800006b0c06e710145ea8f19d086347118a114e3e8f2343, 0x27316b43c803401e9cccc14ca6acc5c80f9931a7d8bb6940b3f5a99d71381767d9c4608d96ec301a01900479106beb611058a8798e4e24e1b38d45a0b0d148580c111025a316020f56e03f0000274e6660a7913316b4, 0x5b97656515446202c006b1040080006446988259bde3ce3b4434eff9b9118728dc988b3ee01fe588c5121a67c1247b0393f63cbd27a86500143f09e7567d7adaab0131fb4434ed9dfe959f64dcc163966204a0018641602c, 0x502cff316b43c80f9931a707ea6cbf80b058000d505343c5340569ca1e3075a0d7d8bb696a613ceacfb389e4c4ea046cb761808a005b6731c6f9ba3404b9910166f332178da66fcdaa1299b9530ca12d933015688e010023, 0x67eb533ae2702ecfb38eb43c83046cb76180d012e0d731c9c49c2cc51a904e9e44de743cc802004669c1e8666abbd45404f41331c7c29cc0e91ccf3146dd8246faf76b97c53e18f80c0fc0000d0060274e6660a6535722cc, 0xdb589c0be755c80b15803f64c1294b03031ee71f40cc53ed75b70ca058003316b41afa73336c531ca059fa7127000c2994dc8943c06b552a6d30bf86053612800009cc403401e9cccc14ca6ae42c40b2aaab008db176d281, 0x7f6e2b502907c0006b9e4d6d9d59f6710600fef550a66c34df44c59c00f07536e86c37c5935d07e000540292ca0fc001e431ee70660b26ba0c000009d3999b6298e502cfd389be0a60340194d59835168662d68793798c1, 0x9606154d85845887e225e10ca128006730f01940067350a1280000d0060274e6660a6535936c531c0b11c6620319c713817d6879140b3f1839d59f0d96ed43c6ba71270d9d1d6da5a8301a01be598351681d3de6640b103e, 0x60274e6660a6535936c531c0b11c6620319c713817d6879140b3f1839d59f0d96ed43c6ba71270d9d1d6da5a8301a01be6e8b31208d45a074f799905868a42e0fc790e702529f56b7a9b75836722a0480293b8c2ec4956, 0x470222702b55733142500007c03401809d399982994d64db14c702c4719880c671c4e05f5a1e4502cfc60e7567c365bb50f1ae9c49c367475b696a0c0680b33226b63201283288833f7b14f83e0016e2b50290ca0001f00d, 0x475b696a0c06806f9660d4660b40e9e44d6dbccc82c34520f8185f11f80fc4435bc177b11634c53ecd94db6ea0d7aa2795c5080a59e84a1a60c00000d53662cd56c531ca059fa7137c14f226b41ae7935b6f32fe5717251a, 0x53602400009cc5ad06be9cccdb14c728167e9c49c1be00614ca6e44de743c06b26060d54a9b4c0c00394d83000003401809d399982994d64db14c702c4719880c671c4e05f5a1e4502cfc60e7567c365bb50f1ae9c49c367, 0x1a62e87b55c88791619d80c0d3101a34be2c040b8000060373ae7101389f3169cccc05f5a190db543f6285318263940ef367c35cf214d67e365662715a8dd8df138180d9da002c4748e01802334f7a9aa8a867412c3000e, 0x1ae7935b6f3cb8361619d89d2a6c440629890d41602c0010e2638e00580000c0465c805c000090a062cd56c531ca059fa7137c00c2994dde7ad06b80d02ea6c0700b01c000018090a06a82994dd6835f6298e502cfd38938, 0x6e89700685329acc0f56441afadb79e5c1b0d31655d9096222a595d06131e1ac381c00c000337cb84330393f48eb818accb99e6b17a515bc0ce41800001a024281aad8a6380185329a05cc580e52ca059fa7137ccc3226b4, 0xc0e91f6d37427f97f38e131839d59f00ac4e365bb25ca1e8d17019c9837c5622a00c2800cbbf20e60f8000090a06ab6298e502cfd388620c862f6d2d4ceb84d9f671d687906080ac4e365bb0c0680640018230400394b1be, 0x52d43c6b9386ce6f80685329acc3226b6de79706c2c306197cbf95cdeab919e90cc0e75c1f2fd09efb03306fa32e686183000002406850355b14c70030a6535986b41ae7935b644cb862f79a8167e9c4df06401ca599e90c, 0x4e26f9ba00d0a6535986441aeb0c310303b04330393f48e0f9a65d9096b811931599e0c00022b2feb901f000012140d56c531ca059fa710c41935a1e401c69cc5eda5a99d709b3ece2304056271b2dd86034032000c11820, 0x661913798d7cb8361618305360442d9d821981c9fa4707e8bc373ec5fac55704cf060001a65d9096b811931599e0fc000090a06ab6298bdb4a059fad4ceb84d9f671d687906080ac4e365bb0c0680640018230400394b18e, 0x77ca6ccb8622fe1cd7893d7bc694048002b816498bbd07e000018090a06a82994d01ac9818030000024281aad8a62f6d28167eb533ae1367d9c75a1e418202b138d96ec301a019000608c1000e52c639389be6e80342994d, 0x520036298e0d2aa02c05bdfe0380000301b9d738809cb81400518bd68640d56dac4f43f098d73c9b14298c131ca059f6b6c885359f8d94e2b51bb1be270301ba3676800394b02c06003c14855698a232f9661440fef6088, 0xd203414bad0281cc370dc2b2b2c4402c9d2c06f8a005ef70414800030119d802c0000261f60748fad06b9aa502cff6298bdb4639389be6e84fc028030a67ab221e4d6dbcf6ca4a479b443109230ad3f66ae7264cf6659b0, 0x98e170b126d7262259a8687054001600008a0b01480035414f2234c0065375a1e4013b4406c3e01e014ec0292b8165d680f00002768c3e00a763039aa0a7911a665f08062f6298e502cfd389be0065375a0d73c9adb79ed9, 0x2ec22033ed7ca3537263f93de0502d5e6bb4d3c3113a0d89a94f80f000034d56c531c00c2994d053911a665fc8a62f6d28167eb533ae1367d9c75a1e418202b138d96ec301a027137cdd06beb6de60276ced19d22217ea59, 0x8c0fc006d10d3b661c03000077142528058000d5053c8991723e4869997c20009d8a63940b3f4e2038c5eda37cdd338e13d6879060e7567c02b138d96ec9716a00329a35f5b6f3db3b440680f0520b180ab45cf7c663a00, 0xc0180067000c018000c318e01af30073d001800069da3bfe319e6094000049aad8a63940b3f4e2038c5eda37cdd338e13d6879060e7567c02b138d96ec9706b938d6dbcc3480d602ad11c5f1a388001636e1be3341807c, 0x1ad3322840c8f97f2400f046bf77aa5809e2a033651da7534d3e4c07f3a40c0462351d80336e5080b28c99900c0032f809355b14c728167e9c40718bdb46f9ba6b41ae7935b675c26cf8c800d1bed75ae156094388ba519, 0x3c835f6ced101a0602311a05269e3b1248e6188ae4c401e0036ced19d331d5a007000024d56c531ca059fa7101c62f6d2d4ceb84d9f671d687906080ac4e365bb0c068143c6b9386ce6f9ba25c00614ca6e44de66436ced1, 0x6dc3342500050ebd1b75e1508128006d90d3b477fcc49b83941f8000126ab6298bde7ad06b9e4d6c63940b3f4e26f803256c1601ca9ed301e03c00009355b14c728167e9c40718bdb46f9ba0030a65373ae1367dbcc60eb4, 0x31784d9f6b41ae7935b18e502cfd389be00c95b0580d01f78c076f300e0a4d386c07e24a398c34881180c47608bc136d2d4ce2304056271b2dd860340321102ec953a1e4e1b3ed9602ad2f8b02a14960255d6bc446d4207c, 0x31c00c2994d01262f79eb41ae7935b28167e9c4df0064ad82c0382908c060a980e2707a8e9e75c26cfb6c86934f1d83603f1251cc61a44216458255ec1e446db0a86be23f28210a3590e81f8000066a82994d0121a762e75, 0x180d02878d7270d9cdf37400614ca6eb6de66436c86901a0192b60b2a601c0c04508c0a78244001f78eec83fbab7ac05af45d77a92c0a312d78833206a0ca9a7d06c1a8b892204a200018000028601280000fbc6034d56c5, 0x3d474ca6e441afadb79d0f013b6434ed101a9ec1480b7c8170c787f98e2227480f4703c96e50666c03c000027a603c00116216428d643a016000049aad8a63940b3f4e2038c5eda5a99d709b3ece3ad0f20c101589c6cb76, 0x7a198796f5c229602c800602ad2f8d0660412c000063166ab6298e502cfd389bede60276ced1ceb3a5f60450940012b2fd07e000031aad8a62f6d28167eb533ae1367d9c75a1e418202b138d96ec301a018e4e26f801853, 0x49c19825a0612d97d0002c0ca0036c869060e7422861000c08be6110cc81a830600006a8298033a67a805ec5317b6940b3f5a99d709b3ece3ad0f20c101589c6cb76180d00c800f04743c6b98e4e24e1b3eb6de60242504b, 0x4000b00700001262cd56f300c186878c1d6835f6298e502cfd389386cf9c7099e4ceacf8056271b2ddb6d2d4180d00c800301e08c29e440400fc25301be2c0af5258470164071be6e8970a6eb60d20364a1a78ec335b70ca, 0x24c59aade601830d0f183ad06bec531ca059fa71270d9f38e133c99d59f00ac4e365bb6da5a8301a019000603c11853c880801f84a6037c5815ea4b0164071be6e8970a6eb60d203466b6e194938330490968184b65f, 0x1e0836d2d4ceb84d9f67118202b138d96ec301a01900460fc3284600edd0252b46037c6879386cec0af52580c08e0f51d301a694851aca393141e866324ae50004f9db748162fc5fc19efe0070019c15d867000e255d02c, 0x31ca0779b3ed6d910a6b3f1b29c56a37637c4e0603746ced000300f04008c1f84a0b2c055a5f16057a92c0600c21940384b07a198c924e12c3f8bfa4400c00007009355b14c5ef3d6835cf26b631ca059fa7137c14f22003, 0x52ec0780000c29c5089dcc410c7d095ce2d0f658e817add9a20576fb88c6d02a1a27900fe443823e4bd00900601c1223f3857ad2a80e001a901100700002434803ceb9c40518bd68640d56dac4f43f098d73c9b14298c1, 0xc46d0c7d095ce3b2c740bd6ecd102bb7dbe47047c80d0065358080e3ef31c445f1cead0b6c370420344f23461b4db0ad82a3d474c2814f0d270802255c177ad3dc091dc02c6400f2f8f92f3a5766cc4ebf8967b479c07800, 0x6059d47d342ce27047cecb6863a05eb44db0dc10817ac46255bb0576fb7c8689e468c369b615b006534ce850013b6434ed101a0112ae0bbd70259b0c892779cc257f044000030a703f9105089dcc410d5a009da3b64ce97a, 0x6863e84ae71d963a05eb7668815dbedf23823e40680329ac04071f798e222f8e75685b61b82101a2791a30da6d856c150500d203d4617c044d313365f5ce35062d7f19179c0780000c29c0fe4414227731043110c04075f1, 0x689b61b82102f588c4ab760aedf6f90da05400c0f9ea3a65372234633a14004ed90d3b4406b01568038fbcc711003d6c645bac01305a7b81202c643e43080ec3b80e0000185381fc882844ee62086ad004ed1db2674bd623, 0xda20373a9f780a7282e022000038036622f588c50b4314e274218fa12b9c7658e817add9a20576fb7c86d02acead080fe4429e0351fad8c8b016f605c31eaf807800cea018538a113b988218fa6859c4e08f9d96d0c740bd, 0x6fa8946d02a1a27932205029fb46f608804401c1203dc21b4d2bde3046982b39a63320100067042c08c0000614e07f220a113b98821dec1105eb11b431f425738ecb1d02f5bb3440aedf6f900329a7047c99d0a053c04ed9, 0x46000030a7142277310431f425738b43d963a05eb7668815dbe8d13c87047c80900601c12610c1e95c1100000d988bd6230129573a8a113ad18018a703e534218fa6859c4e08f9d96d0c740bd689b61b8210008255bb057, 0x447dc119ca0b858ce300e00001b3119d2f588c50b4314e274218fa12b9c7658e817add9a20576fb7c8e08f901a00c0f94d0129546d02a01c010c90223ee344f267568cdb0ad9ea3a791028069da222305d8c4f60ec05bfc, 0x3e5372234633a1400486901a03c0734c38499b2f8071a8314641817601dc1d80e000038036622f588c50b4314e274218fa12b9c7658e817add9a20576fb7c86d02a00607ca69c11f26742814f013b676880dcea95402192, 0xd96d0c740bd689b61b82102f588c4ab760aedf6f900303e5372234633a1400486901ad3322a66cbe350628c88ec60407800cea018538a113b988218fa6859c4e08f9d96d0c740bd689b61b82102f588c4ab760aedf6f9003, 0x14229ca7e620a0275a1ecb38207cbd19d086345a30e81f3910a68fa3c82f5a10956ecd106d0576d80a9be95bbe403b7400f4aa010c90223ee7c4441ca0b858ce300300001b3114f01dc2b3a8a7142274218fa6859c4e08f9, 0x44e734f1da403e0880010f03e07c0066f566a9af8cfb40007c006d9da35da6a0ec01e000b46c601c0014f0bf01a00001ebd0120000200300c76c5385e16601800168d500180000310c01000671cea03401809da3b6403623, 0xaca787a00e2fada2f91bb02403416b72422dcf6ca4a4781a768f0201e2488d014b0889c110bb758734f18c37b51c81183a044001d7c9010608c000040073bcedb4646a6edbc05653c6e55181201a0b5b92116e684368d84, 0x8f810c006b14d60fc006b129c0a80000400676e778f468c8d5bc05653c038beb68674cdd2523cc88040a6df6c25078c8b4cc8aa20e115a2e0cd01100548409011000bed848ca49a04800002003cbe6e677b783b6d191aaa3, 0xbdd6493084a00000c04267dd26ff77b20b8c12f2d08e0a000087cfb0960000104a0940036e6d53ca3b0d98084c8fa77da4a4851ca3e19325b3a82500000800d1e24a934178ed8f468c8d5bc05653c038beb685462e381185, 0x558db1691343461286b616dd3856f7deeba88e411000006012f9cef3b6d1816b726f015806a100a6ab169134055b6768a35376a78dcaa3024845b9eeb9c20212143e4ce5b76e1e001c03c8d5df3fc0fcd204332a52425050, 0x2a17cf0b617666164000040060282508026029c9005ec4653cdf358167a38178502804760f5f3dbc15c0010f6de1400013509412800168c3812800003008ce99bcef10e76dbc21968c1581680d6e4840115f301014c15267, 0x6b0560d181b41f3c08c065c8819da6260cbe0880041e9a87e8ab86700002401ee9ddec81815d24542983280000800c0514f0bc29c59e8e05e14025623280474401302406f9ac6dd0ae1667086000000c0505e142110ce94d, 0x14e53c579300bc2cc220d00da480df1214ac488ce8570b2181a23582b068c0da5941f3c08c065c8819da6260cbe194000040060276ca4a479b459bb3a04588c508a729e2bc9805e1661106806d2406f89092233a15c2c860, 0x223a2444000006010dccef6f076da32355461594f0f401c5f5b45f26026daac87f00000c3c5f10fc1f0001110f01e0000027961e00000314856b2287300000ea51a30d01ac001681e21a0000040060276ca4a479b47118a1, 0x13d5b41e8f060698141576112000048030080282f50f1422235e14f09588f4714023a769be2192ee29c36b4426036adf8661e184447a5811e000014bd11e0000200900629c9805e0dad105e8b31437c6493011417b044800, 0x280474401302406f9ac6dd34a3521e45704aec20485c0fb82e8608f0000100180a0bd88d72256db21a76894f14e2cf4702f0a0128a011d1004c0901be6b1b7687a192ee284440448ec0edd80891920c1ceae2c1623c128a0, 0x9dc88f00000c0200a29e178538b3d1c0bc2804ac465008e880260480df358dba284442e40d3b652b08911f7cf6f6e5dc211d809b6c2b4306ae0b73e224000030080282f6235c895b6c869da253c538b3d1c0bc2804a, 0x2c55c1a6ffbc630c4a80000800c048694f7b640505ea1e284446bc29e12b11e8e280474ed37c14e2cc178501004c0901be6b1b750786d688866f9edcdbdb9770be4dd3856eabee1aa60d2c08f1901bcab8c3bc5bfc0c890, 0x21f5585180000800c048694f60282f50f1422235e14f09588f4714023a769be0a70dad10981185009604dde2bc22757a0a200197eec5d966827400324c9192f2654dca384708333136000018690141785084433a604478c8, 0x1a8254510a81e0a00572581200000200301417a8784ac47a38a02192ee4c034a7b1e0243220d412a28b2fde414e2cef15e112c26af598311e3200c957187bfc5700001200c050a726017836b4417a284440a3a3832454000, 0xbe2c0686209bc2bd0c1dd453647056a4416a000014a016400002003012028ce8892c61785084428f43c446bc29e12b11e8e280474ed37c14e2cc178501004c0901be6b1b750c9770dad1368869db20c2639c3c169ec48644, 0xbc4cd504de15e860eea29b2382b5220b500002401804cbf7900519d11258c48326c175568eaf959853c2f0a7167a381785009588ca011d1004c0901be6b1b7436b4417b43d0c977142220f08b21a8b410739cbc574c64adb, 0x738326f8a5e6037b19aef52a247058a4415a300000090060104800a33a224b1b26c174757cacc29e178538b3d1c0bc2804ac465008e880260480df358dba1b5a20bd4322844465fbc82d4eb0d5738326f8a5e60283af650c, 0x23a769be0a70dad11188b305e140401302406f9ac20f33a110ac6f52a247058a4415a3040000900800c0505ea1e284446bc29e12b11e8e280474ed37c14e1b5a22311660bc28080260480df358dba83c5e99d088560eb0d5, 0x167a381785009588ca011d1004c0901be6b1b7436b4417b43d0c977142220482cc64cbe705d1daaa2d41c181180784590d45a0839ce0c9be2c0686209182b6c40e10120000048040060282f50f1422235e14f09588f47140, 0x4882b6f18b1381b5e1e336413b4c6000000800c0514f0bc29c59e8e05e14025623280474401302406f9ac6dd1421132f83dbb1318038b50000100180a0bc29c59e231202912b32612000004804006028ce8892c653c2f0a7, 0x18a32f059af5054746000000800c04accbe63500505ea1e284446bc29e12b11e8e280474ed37c14e1b5a21301b46741c1814623146583435e3140000295a32c0000277e3140000400602825623d1c5008e93029e29c8e339, 0x7b643480a0bd88ca79be094200538b3d1c11ef98d434a68e2b8251a2000048040062400519d11258c2f0a108851e87888d7853c25623d1c5008e9da6f829c9806d6882f46d2cc08e122f98b21a8b405a8383028c4608c0, 0x1120000200301417a8784ac47a38a02192ee4c0d7b031e0364000040060276c80a0bd43c50888d7853c25623d1c5008e9da6f829c5982f0a02009812037cd636ea0f0dad102200704b7b308b010fa962f8bea60435c00004, 0xcd840408965055d86414318000087da31200000200301453c2f0a7167a381785009588ca011d1004c0901be6b1b7450888088674449472c6240606d1db2958184c7c163446bd841937c580dec1402a01e981190a086c89e, 0x3868266251a38030c6c8000120100180a0bc29c5989e141a38128a108943c446bc29e12b1194023a769be0894301b5a223a05e140401302406f9ac6dd41e864bb99d2b0b3368ed94ac0c2c24e7192962f89b698e240e183d, 0x1422235e14f09588f4714023a769be089474674221581660bc28080260480df358dba83d0c025471ba8601a59c6cd8500bd44e2c86a09e458e094d9432bd0d2618661b3b4f085d70ea36c0000400602825623d1c5008e94f, 0x1200c0505ec462251c0a70dad12878a1111af0a784ad1c5008e9da6f88eb750444302cc178501004c0901be6b1b74128a013c3006a1a586e89c6de5fbc82d6ebc9736ca6ef8a2d1fa300000040060240505e14e1b5a250f, 0x68943c50888d7853c2568e280474ed37c475ba8222181660bc28080260480df358dba2f50c9771817b05225666eb31680470902c99cdea1b62d68406610384369875bae300000030120282f0a70da6742e16345436c00004, 0x76a6df315e66acdaa5adb165841070e60000100180a29e178538b3d1c0bc2804ac465008e880260480df358dbac9834ed9812f904a83b0ee39400004006178538b3c462912b3261c2000020030120282f6231128e05386d, 0x36ca99f35f166acd9005eb704a76eba095e3408728000080240180a0bd88c44a3814e1b5a250f1422235e14f095a38a011d3b4df11d6ea18039705a2c1c37b05982f0a02009812037cd636ea0f17a864bb99da196eb6ca09, 0x12a3a83b83b12a000013c51d40000180a1422205399d36c58ef88771923a0000030120100505ec462251c0c01c37b05386d68943c50888d7853c2568e280474ed37c475ba85982f0a02009812037cd636ea0f1cb82c7305c, 0x4f628aeb8960623c047efcdaa5837fc46a3230c47800008024018c001417b1188947029c36b44a1e284446bc29e12b4714023a769be23add41110c0b305e140401302406f9ac6dd1ca695686d1db20c0741cac1625472800, 0xbe375c7e83143e23c0000900800c0505ea1e284446bc29e12b11e8e280474ed37c14e1b5a20b305e140401302406f9ac6dd0882250c19d2b1b6507a3ada339d2c0300d23972fde41803851c6eac88864bb8e839470f05de1, 0x41c87c188a2000024020031cb97eec5e40143007085ec462251c0a70dad12878a1111af0a784ad1c5008e9da6f88eb750444302cc178501004c0901be6b1b750799d2b1b4434ed906139d2c08f1a869604e0ba18170db1dd, 0xcbf792ec08f598c99680d4c1628a865ba4120edf31dd66cb6eeb8b2baa83818a1f15aa6ea596011e00004804006c980514f0bc29c59e8e05e14025623280474401302406f9ac6dd0dad105e8a10b86d8eeb9cbe375c590fd, 0x3a67aa62cde1d30e88b8a2158849224d12c03b6610a200000d4dd4b2c02880000401200c0505ec462251c0c01c37b05386d68943c50888d7853c2568e280474ed37c475ba85982f0a02009812037cd636ea0f17a864bb8e5, 0x47029c36b44a1e284446bc29e12b4714023a769be23add4b306a2d0c8823d926481c37b1998444302cc178501004c0901be6b1b7507a192ee674ac0d33ea826f5ed3baa93cdb5e341c39add229bc574c1daf47cce716dcc6, 0x280474ed37c475ba85982f0a02009812037cd636ea0f17a368ceacc64cb406a60b1454302e1b62c6f99ce5f1bd6cd4648b233e8cc8e0e58822b0700d9537408a28a20004e514de31ca000020090063019360b01417b11889, 0xa012b1194023a2009812037cd636e99d142110ac6d941fb4673830dd4768440da4326d8b18e8be2351209a519268ccf9d32b7604e40ac00000c0480401417b1188947030070dec11eccc5386d68943c50888d7853c2568e, 0xdba1b5a20bd432285f23da0760641887788d214c18e000074cf500b1b20000200301453c2f0a7167a381785009588ca011d1004c0901be6b1b74186d1142222c203b1923a8480ae15c00004804006028a785e14e2cf4702f, 0xdad10ce8442b086444a3a4308e375644180386f608f66628b68869db339d2c0aca1870f05debda77544da7b81378c4ade215c3647015724e320448000120100180a29e178538b3d1c0bc2804ac465008e880260480df358, 0x9588f4714023a769be0a70dad10d9631c28878d18b305e140401302406f9ac6dd33ac051c07dbe2e7064aa4a3a58c478000120100180a0bd43c50888d7853c25623d1c5008e9da6f829c5982f0a02009812037cd636ea0f, 0x6f88e8449b2c638510f1a333a2dc31e5f504208318000064c2ec8ff0c68b43180000800c0480a29e178538b3d1c0bc2804ac465008e880260480df358dba83e87a192ee1715b3e612a000048040060282f50f1422235e14f, 0x37cd6044d0f1422235e1da6f81b5a21b2c638510f1a31cbb75078bd14982c47dec4a29504adba076e71f30c94757c52f20e0c778f0365f1bc1d9ee063000010018090141785386d68943c50888d7853c25623d1c5008e9da, 0x120100188901417a878a1111af0a784ac47a38a011d3b4df05386d6886cb18e1443c68c5982f0a02009812037cd636e84433a18c0d16a98c170b18ea0c60000200301202825623d1c5008e85e14e2cc1785029e20098120, 0x120100180a33a58c2f50f09588f471404325dd5b0a1111af0a791d3b4df05386d6886cb18e1443c68c5982f0a02009812037cd636ea0f17a110ac16a44512a718e84a718023805c0e2dceb86acbf760478002d01a835000, 0x8682b1104d418658104d2e15800087d9d158000048040066daf880a0bd43c25623d1c5010c97756c284446bc29e474ed37c14e1b5a21b243d8c45982f0a02009812037cd636ea0f33a110ac44a9c63a12a0470905f051000, 0xbd9b5eeb6e0bc698c5bc349ac778718ae00002402003c160282f0a716629025623d1c5008e82f0a053c401302406f9ac50f1422235e1da6f81b5a21b2c638510f1a31ca2f50c8444a894ef66d7badb8308de34c6838140b7]
private def sub_c_0_8 : List Nat := [0x14982c51218548325710acbd44705725114174900283cbf79193dd9868414478000120100180a0bd43c50888d7853c25623d1c5008e9da6f829c36b443658c70a21e3462cc178501004c0901be6b083c5ea192ee67422158, 0xdad10d9631c28878d18e541e674ac65f504980414d64622880000900800c3180a09588f4714023a178538b305e140a7880260480df35811343c50888d78769be06d6886cb18e1443c68c72a192ee110ce9b656c58ef888f, 0xd1c5008e9da6f829c36b443642dc5982f0a02009812037cd6318e1443c68c72a0f4325dcce8442b10d26b0c31c7468570000120100180a0bc2842250f111af0a784ac47a38a011d3b4df10c0a71660bc28080260480df358, 0xbd97c580847000024018041120282f50f1422235e14f09588f4714023a769be0a70dad10d9631c28878d188fc161110c51d166290318a2bc62b930327df80f4d7a5108f6fc238000120100180a0bd43c50888d7853c25623, 0x43c68c5982f0a02009812037cd636ea0f33a110ac0a4c1611e254c647e0f4515ecb74950504e36068e9752822a220823800006028508880bc29f11b014717c68e8c9144000048040060282f0a71662904486d68811d2a0ac, 0x1422235e14f09588f4714023a769be0a71660bc28080260480df358dba1b5a204433a224d9614c62878d188f08e068b54c608e0000480400623c3188901417a878a1111af0a784ac47a38a011d3b4df05386d6886cb18e14, 0xd7853c25623d1c5008e9da6f829c36b443648ec028b7c638510f1a3c0f84afb5f5be82cc178501004c0901be6b1b745ea190886740d16a98c6d8b1df1444bdcebe090c726af59980e2000b40710c6000048040060282f50f, 0x22823c0000900800c0514f0bc29c59e8e05e14025623280474401302406f9ac6dda1e284446bc3b4df036b4436487a25631c2868d07a192ee6742215836cad8b1df19c63252a2a4bd88e0448000120100180a0bd43c50888, 0x51c2b00000900601023871c160282f0a7166292878a1111af0a784ac47a38a011d3b4df036b443658c70a21e3460bc28080260480df358dba83cce8442b08662508911e28a865ec4129452a5ebda775671dd95d622400168, 0x629c9805e0dad105e8a14bd23442885000024020030141785084433a224a3d0f111af0a784ac47a38a011d3b4df05386d6886cb18e1443c68d0c2a408e1c705a3b00a2df095f6beb7d0980bd1582b993efcda0a0e3cc81, 0x3220170393f43a6e923a6951732ec6a64112000a6950dc3858428000120100184701417a878a1111af0a784ac47a38a011d3b4df05386d688110ce9b2c298c50f5f4bec68c38e0b1128600d94775e2b2f888536c1c400009, 0x88674a3d0f111af0a784ac47a38a011d3b4df10c2a414e2cc178501004c0901be6b03969052707aa09305e32a430c570002d05c45600000800c0504a1004c0539200bd88ca79be6b02cf4702f0a05008e8a108840d20a8d, 0x1876168e1000446020e000000c0252036db960f00a1422205385e088674a3d0fd7853c25623d1c5008e9da6f8861525f11922145982f0a02009812037cd607281bdbae705703d92ea9af1d0245e300000040060282f0a1, 0x6f8110ce96a1486db72e12bed07af8885c1651d0c2a405e140401302406f9ac0e50361c507a192ee1b5a215875e21044d20159505048c01e0380859160ba0f470a6054c800ea9c59ad352812321529e57a527ad779b68089, 0xbed07842e0b1ca1c507a192ee1b5a21581a845a900e11e02b04c1d538a256a085d07a82594a6054d35a6a5024649e57a5271c75ac19833000445fb8e30000240180408e0282f0a716743c50888d7853c25623d1c5008e9da, 0x28086481a4151b81d23af75178265cb143317ac420000120100180a0bd43c50888d7853c25623d1c5008e9da6f8110ce96a14e51d0c2a436d7c4648b305e140401302406f9ac6dd11233c0d8b473621009bdf08e29372e12, 0x413431808a21c11341e8ae4c125e6a005226224000040060282f50f1422235e14f09588f4714023a769be04433a5ab058a7166290a3a185481c423a1936db9419884a4030056209a820cc0000400784afb5f101412b11e8e, 0x37cd6072edd11240c4200560325e862094f4980411521862080000400611c0519d0bc2842250f111af0a784ac47a38a011d3b4df10c16ac161c419d552de8645661683c29c598a410a0bc28080260480df3581ca06f6ed41, 0x10435078541413431808e047e0f5304d49ac0a118e11a4e281413030660000200308e028ce85e14211287888d7853c25623d1c5008e9da6f8860b560b0e20ceaa96f4322b30b41ec8829c598a410a51d5202f0a020098120, 0x9943c0b7d924b174d304d43f455c410000120100180a0bc2842219d28e06e87888d7853c25623d1c5008e9da6f88603884714e2cc178501004c0901be6b1b7507a192ee1b5a21581ca5a9520a4c1621419d552de2b30b41e, 0x8867442ed9da21284013014e4831194f37cd6059e8e05e140a011d1057cf6f6e1995858b788200002402003db29291e069da20282f50f1422235e14f09588f4714023a769be2192ee29c36b44260368ce8442b1078c8c3c, 0x29e12b11e8e280474ed37c14e2cc178501004c0901be6b1b750786d688c0531df1bc4c092c3ea1300000200301453c2f0a7167a381785009588ca011d1004c0901be6b1b76f9ededcaff18089ebe0224000040060282f0a1, 0x1660bc28080260480df358dba864bb86d688110cea180360cf6886947892b6ca5610a208e1e0b73a2260f1917f819d3065f07a262f609e1402a0db2b61b77ad2c33612c0cc000040060240505e142111306d903743c446bc, 0x37cd636e99d13cccf0b6e92de25663085000010018470ae0cc0514f0bc29c59e8e05e14025623280474401302406f9ac6dd142110cea5644e214338000120100187108e0282f50f1422235e14f09588f4714023a769be0a7, 0xce15c1980a0bd43c50888d7853c25623d1c5008e9da6f829c5982f0a02009812037cd636e86d688676f9edf10b85ef816f60331b729631488884480000800ef98590ae028a785e14e2cf4702f0a012b1194023a20098120, 0x54982c42520130000048040060282508026029c9005ec4653cdf358167a38178502804776e83308e1642b99d2df3182e50f4325dd5b1dd0ce1c436b4417a2906db3912a0b970e50ca22600010fac02540000900800c23859, 0x167a381785009588ca011d1004c0901be6b1b742bcc62c66d8448670e28895260b1094804200000800c448470b219c2b8330e2028a785e14e2cf4702f0a012b1194023a2009812037cd636e99d2df318db1631317b11c222, 0xe2028a785e14e2cf4702f0a012b1194023a2009812037cd636ea0f0dad105ed0f4325dcce8a1088562631b656d38c42238bd82919b8dbbd6ce72b64b05d9544ae50ca8b872965305c00002003014674198470b253c2f0a7, 0x2808642f50f14e2cc170ac47e260525ec6028e03e8e005c000020030ce11c2b87101453c2f0a7167a381785009588ca011d1004c0901be6b1b768789566e826f63e40fa2600011181a2540000900800c4c0470b219c2b833, 0xc0200a0e2178538b305c279998980ce11c2b94fd1c0bc2804ac465008e880260480df358dbb43c4ab37386825f250c0b82b80000400617a878a716788d80a380fa3804c00000800c44e446499203884701412b11e8e, 0xd1c5008e82f0a053c401302406f9ac0671ca15c19d0f1422235e1da6f9b7507a192ee368221580db7c6f58e060482671ce1a183c19a8282c70dee98c9400a9916233ba576a8151a238bc620de31860a00000349f841070c0, 0x50000020030146742396f0e2178538b305c279998981139119264829fa381785009588ca011d1004c0901be6b1b745260b1808268605c36c0a01400001200c0260b014178538b31486742396f0e20b84f33313016425623, 0x9c240c6a1c0c0f25ceb86305c00004804006224238590ce15c1987101417a878a1111af0a784ac47a38a011d3b4df0538b305e140401302406f9ac6dd0dad105e82e6662bb05828a41318421031a86d802e07bd725ceb863, 0x36cad8b1df19c63c21b8c95488cd1c19f2b761d20cb0b04c28318000120100188908e164338570661c40505ea1e284446bc29e12b11e8e280474ed37c14e2cc178501004c0901be6b1b7436b4417b318421b6bd670d04d20, 0x23a2009812037cd636ea0fa1e864bb99d142110ac337386826708a90c74305130186f7c4783029c618c0000900800c0514f0bc29c59e8e05e14025623280474401302406f9ac6dd41e76a87a192ee284440da33a110ac06d, 0x100480df3581660bc2850f1422202219d05c5bc31deba83b4f081031a890546de3bb181c9fc9748e2717add7c12a4d8b4b944052cb39ad050000048030080b823889bec16433857066028a785e14e2cf4702f0a012b11940, 0xbc69b41a4fe25ebc43180000800d9b5ec01453c25623d1c5008e9da26029c508881b48642f06d960c1585cb12b762ec10a905c000020090060a023889c257d82c8670ae1c4050a726017836b4417a53c25623d1c5008e9da, 0xc47a38a02192eead86d99d142110ac14f14e2cc1785023a2009812037cd636ea0f9c6cd8db5f147058c444371920b92086345725ef18980000100180a09588f4714023a178538b305e140a7880260480df3581cb43e93ed0, 0x4717c671b36bd82919b8db6722606a10b22c462905d21eab85000a2cbf792e9de11923f4175842d618f680a94f2739094149bd0e8572ae60ac1100d74bfec9414000c3a4d62c8ae000009ca8a20000240200301417a8784a, 0x660001464252002b11a3c4950fb03a47486a629d02e0000240200301453c2f0a7167a381785009588ca011d1004c0901be6b1b7507d0f4325dc508881b46742215808e1c4198570ce16444df60502b0478840b86d95b163, 0xd7853c25623d1c5008e9da6f829c5982f0a02009812037cd636ea0f1b48643684433a164199472c623c238000137c5811589600cd0c16a8ea8f01980001200ef887e604faa87ce344f3859b30526e2a6c12382b77b258b0b, 0x7a4df03a2c40075d7ba9b0e25783880021e374388000120100180a29e178538b3d1c0bc2804ac465008e880260480df358dba83e87a192ee674508442b138e630810ce0010c1472d51d51e0630000100180a0bd43c50888, 0x1417b11a561ae2100000900800c050a111029ef88d829e17859e8e05e14025623280474401302406f9ac6ddcb81f9ce8c97c883d813ea52143f5e1da6f81b5a20bd4325dc6d19d08856033a1e3a7606b42bc98f4136890c, 0x29e17859e8e05e14025623280474401302406f9ac6ddcb8a943f39d192f9107b027d4a4287ebc3b4df036b4417a3690c84433a11c318712c72c019a1e04a74c421374717b19cb0b1652c42415b9696098283300000c142a5, 0x2b66165a8d4090912e90fd0c6000048040060282f6234717db2250f1422235e14f095a38a011d3b4df0539300dad105e844166878038255877b0c2b395362cb25a2b459922ec32408e000048040060285088814f7c4140d8, 0x8ec0cc0000900800efb148014284440a7be2360a785e167a381785009588ca011d1004c0901be6b1b772e07e73a325f220f604fa94850fd78769be0da33a110ac2192d44dc38d8147058c23ce39c2cd98290cbd960802b39, 0x23a769be0a70dad12f887e0677cc046df87c4dc1980000800c050a111029ef88281b053c2f0b3d1c0bc2804ac465008e880260480df358dbb9715287e73a325f250fd78769be04433a0cefb063da29586888427689d0c147, 0xdad106d19d088561720383028c4a8caabb2b0c1a011108002f9df06661c400003008028a785e14e2cf4702f0a012b1194023a2009812037cd636e89a667420318000120100182854a0282f50f1422235e14f09588f47140, 0x5cc0a32129001417a8784ac47a38a02192ee4c0538a1110368ce8442b0b3568acfb1d70177af5bf426000003bc04bc6f0890000240200301417a878a1111af0a784ac47a38a011d3b4df0538b305e140401302406f9ac20f, 0x2406f9ac6dd050a96878a1111af0ed37c088674b53010e223c31e4252036036b4417a5dc6d5eca1006840b2616bbd59c8b20902111d22c0cea6ce99ea08e604af4b4076225735d95e47784c56b578175e104700002402003, 0x240200301417a878a1111af0a784ac47a38a011d3b4df05386d6886cb18e1443c68c5982f0a02009812037cd636e84433a068b53e498c1702400000800c0483336c02825623d1c5010c94f0bc29c5982f0a047440130, 0x29611c0000900800c19b0136c18c3882854b9700505ea1e284446bc29e12b11e8e280474ed37c14e2cc178501004c0901be6b1b750786d688674221584325a84784766c1741286798c8e80d0b55d40e0a8833000c982405d, 0xa1e284446bc3b4df02219d08e87031a79298874ec6cd5366143380000800c0504ac47a38a011d0bc29c5982f0a02009812029e6f9ac13f00b635324cbadc55c31800a748778704753616d090ad20411c006fcdaa61665c78, 0x30257b08cc54748aa6f3395787781a80000800f0380a0bd43c50888d7853c25623d1c5008e9da6f8110cea1c3ae18d7214c3152e43180000800c0504ac47a38a011d0bc29c5982f0a02009812029e6f9ac13fc0e01721290, 0xbe66b085631cb88649b05d0bd43c50888d78769be04433a5ab212901b029c5982f0a02009812037cd636ea0f0dad105e9772b0017038677be04d3729bdf9b54c2863a4230dcd4350680d53cdd7b1a818502b74ecc4c35038, 0x11e000b4164108001ef948c84a40a621d8f219c000040060a15280a0bd43c50888d7853c25623d1c5008e9da6f8110ce82e2d5970538b305e140401302406f9ac6dd3aab3e638630000100480301412b11e8e280474a7a04, 0x6b1b750ca9806a99c8a90ccb218c422c411f31c1a800712d2d5788f00001001a67cb39094850fa1a23e8fa1d02693264dbd292c763c53b1082100000400743533e59c84a4287bed48d5b28994c43a19d97ac7169b369e884, 0x15c000020030141284013014e4802f62329e6f9ac0b3d1c0bc2814023a4549f8ad00181d238980000100180a09588f4714023a53d025f3358428142a50bd43c50888d78769be04433a0b8b565c14e2cc178501004c0901be, 0xc042d00000900800c0504ac47a38a011d29e812f99a5c628649b05ea1e284446bc3b4df02219d2d429c5982f0a02009812037cd636e86d6882f4bb8da98e170db2b62c636ef89371928e25a336bd8ce4592b754c801161de, 0x1b4170db2b62c636ef89371928e25a3361037b25ab39164add53200459465105e02ae50cc3c351860148a8b43aab445ae02c02920350b2000b95c42b216a0000180401417a8784ac47a38a02192ee53cdf4f99e6ca9972c6, 0x2ae16c934731ae00001d0f6028e03e937180000048040060a32e2a505c0cc0505ea1e284446bc29e12b11e8e280474ed37c088674b50a71660bc28080260480df358dba3621c0ae06a812f99ac34b8c50c9360dad105e977, 0x37c22567ad1bef8081630858cc6e8808900001001b390502614b82e54b9080505ea1e12b11e8e280864bb8dd58c2d0708895e2bd2e408900076117de31c200279dac2ae374000030141284013014e4802f62329e6f9ac19d, 0xc67c28c070000010018091bb7a00514f0bc29c59e8e05e14025623280474401302406f9ac6dd41f98c382ee7c61c0003480e01c00065fcc037400009688b901c1814632a85a0000060100505ea1e12b11e8e280864bb94f, 0xbe78c4d28d70519715285ea1e284446bc3b4df02219d2d429c5982f0a02009812037cd636e8d88702b8600ad06a6b08505dc8483cbb8da2b01b673ae11137b19b0251416184b03b504326f8ae61688b14d92f2875e0385f7, 0x1422235e1da6f8110ce96a14e2cc178501004c0901be6b1b746c43815c300568353584290786d688368ac0706048e9755f10707610a6069b50d4448c4bd82d19b0700000240200301412b11e8e2804750c82e0664d8a7a04, 0x34438c26800012d114dca446238c00003008028a785e14e2cf4702f0a012b1194023a2009812037cd636e82c61140c6e8002d0aa4448000120100180a09588f4714023a8641703326c53d025f3c626946b828cb8a942f50f, 0xd7853c25623d1c5008e9da6f8110ce96a14e2cc178501004c0901be6b1b746c43815c3001a89852e812f990a34b8c50c9361b41b46b8700b45782681153778d160e1113799000c4be22d19b5ec956376fbb2a5f7716e231f, 0x26c1742f50f1422235e1da6f8110ce96a1b029c5982f0a02009812037cd636ec381641372f83dbc8adee38a83ae11c23800c84a432e0d83b011d4d813df9b5690c3518611c000040062c81465c54a0b81980a0bd43c50888, 0x1928e2f633606b385f202506a000020030144c0538a111036825623d1c5008ea190bc1b49b1a59680d40002e0500cc1a89808e4301980000800c1402e0660d44c29701412b11e8e280474a7a04be62b4d61a5c6397152a19, 0x23a2009812037cd636e83366e70c1ae07130c5304af7be2c04db50c06600002003dc20282f50f1422235e14f09588f4714023a769be04433a5ab2e0a71660bc28080260480df358dba864bbc4821931c2e1b656c58ef8851, 0x14e2cc178501004c0901be6b1b740460727e0d4268570ba27850090bae0f44e04d001386630a94f206823d8dc209d8268000cc5bd9304700000d0f02512a0d4000030080b8142a5cb8028a785e14e2cf4702f0a012b11940, 0x2406f9ac6dd051972f8b01a1870f69de3bab7b0172a5c84a406c2985eab1026a6721996431afbb777e8385ac2ae30dcd435896064268002d0a9c3800000800f6980a0bd43c50888d7853c25623d1c5008e9da6f8110ce96a, 0xb8f7213131e9cf719708310320000251843a932b2daf03206400003df8582b2d1843a2a0000040060282f62329e6f82508014e2cf47157186e6a1ac4b0321c0000040060cc0514f0bc29c59e8e05e1402562328047440130, 0x180c502680001201001833050a940505ea1e284446bc29e12b11e8e280474ed37c0886741716ac859706c0a71660bc28080260480df358dba83d0c9772b17c580d0c387b4eeade309a262e010c0c6760380a82ea0642d2ae, 0x6a11e709a5ad206400009006010050a111029c0c8281b053c2f0b3d1c0bc2804ac465008e880260480df358dbb9715287e73a32507b027d543f5e1da6f8110ce82e2d4a410c9771b45605490cb035a303898578bde86609, 0x8e0000180a0bd43c2409506a000020090060cc142a501417a878a1111af0a784ac47a38a011d3b4df02219d05c5ab2e0d814e2cc178501004c0901be6b1b7507a192ee0658107e73afa86484d98e70d708c0c217b37513b, 0xbd743c50888d7853c2568e280474ed37c088674b50d805e140401302406f9ac6dd41e864bb86d688562639d808ec091d048c2c1802693b08e0014dae43061340000313e01c3309009000001eea9ce4ed9cae112b83f0809f, 0x1001833050a940505ea1e284446bc29e12b11e8e280474ed37c0886741716ac84a432e0a71660bc0cb37bd60d4238a94f243303898530bd6c6e094ecbdf08048032000048040079701aed3bc602b1185e14e2cc605d5, 0xbd43c50888d7853c25623d1c5008e9da6f8110ce82e2d429c5982f0a02009812037cd636e8352197ad9b85c2c61451c5ec0c017412ce115a6b0852974ce86447e5910818c238000060cc0c9b6bd77c7038985eec5304835, 0x660642e1b62c6e76f8defbd614464b373868e2f60352188f43005d04a282709a5b0e11c26863bc61c0ec52a5362a00c800cbe5ed15a7e53618c000033aa2d6e0601cbe8aceb86a09a00002003066064db5ef0519715280a, 0x92e2c01703300074cf558d05c002fb6123285488591617d0ac14000223994128000080240180a33a12b4762314229ca79300bc2cc4014005e1104406d2406fa87a1923a1435e3446b07685eedd6f80a06c65cc84a941716a, 0x5217db09194972160006b1c5013400051078a914864252e8f5725f6c246525c847000010018530bc76c7a34646ade02b29e01c5f5b42a3170aa02c4453660a0198350000cc861d80660005bad05980cc198001a890546a9c, 0x1b19714864252e4311e858536cc02ede33fdb54c298c86b2e461ed42935b90e867d9b48467ac70c6000b405d0ba0035238ad02dd72f8aa1ef8a8c097fc44d3b120fb6785f9a2b5f6d38992d683362da1aa0bc0ba0014be42, 0x1a0b5b921110e86426ad0a64c994db301a81302ed59bc67f81ea295f61a96786f9a9001169f543a30c385181c81ec001117b21c0003486961ec350005980690f5690ce000020034ce0942f1db68c8d5bc05653c0395184d, 0x2fada2f916213018e8e86409a4103d8b0292fd83d5688c00b14ddf70ba632f1cb930a0b000003208064318250bc0b83d87a8c01ec00004006064128b80bcde0edb4646aa8c2b29e1e8038beb68be458831d1d0fd7c43ea67, 0x6f0178edb460acd40298b846aa8d4f0f401c5f5b45f2376049c30470c60f0161034774c81600000800c0c8980c60942f1626f076da323554619033a415380b14682c0000100181904a2e02f3783b6d191aaa30aca787a00e, 0x41a30e03d2d30423c000029442100001a43d8c6630800000100185e170de0edb4646aa8c2b29e1e8038beb68be46ec093866a014c239620c803416b72422dcca6c1e2068ee9952780272d424c607a1ec000040060644c025, 0xa314b4af82c000010018090f61785c3783b6d191aaa30aca787a00e2fada2f91bb024e19a805308e5883226705adc806dd0422dccf02d939778cff229318201682cc64ca6d980d4482a354e04c30a4125c8842920ba6a434, 0xbc2e1bc1db68c8d55185653c3d00717d6d17c84c1bb024e19a805308e5883226705adc806dd03c01343182c0f623e8e8678c035120a8d34aa719329b6604102605d10978cff22930a631679f42920ba004d4868875068c3, 0x68c8d55185653c3d00717d6d17c826ae453618c2e98530149ce95c63e86244a8000060105c05e6f076da32355461594f0f401c5f5b45f257f7c6f1e5f40179844af1aa623c004ef3b6d191a8270aa1003d80000800c0c825, 0x630dbc05e3b6d182b35006a14d1a9bb53c2e15181270c3d00717d6d17c8493301508f70a21ec631801cab0ada87d4203d1540000148c150000018531300942f09547a87a3010112a0000200304a2601a853170179bc1db, 0x53c3d00717d6d17c95fdf16a02604a8c31543b05a095000010018251300d4298b80bcde0edb4646aa8c2b29e1e8038beb68be4134570b25c8a6d6605d30a600e95c63e86245a000c2887b18c341640006c65c86a2b800004, 0x60240c8256f0178edb460acd4029e4446a6ed4f0b8546049c30981e8038beb68be40b5b900dba00d4160a40f782d5fdf16041f84789529a40d1d858a655b69397050900c1e82c00001001825170179bc1db68c8d551856, 0x4abb65256d13761594f01270c3d00717d6d003416b72422dcc26843bc71172fc7c124174ae035be2b9a6dd7e38e1e00000300978f2f81904a179bc1db68c8d5518b84abb44168870fc803035e60f0bc45260bb400d400004, 0x16a000888b4168000013c0168000014ae15400002003bc797c0c8250bcde0edb4646aa8c5c255db3b44dd85653c049c300d05adc908b7301c1344905d2b80d6f8ae69b75f8e38950000100181904a179bc1db68c8d5518b8, 0x6d17c816b7201b742f1c45cbfb4c4a8b5be2c083f200bccbc64433680673c260361903000000300978f2f81904a178edb4646a6edbc05653c2e15181270c03416b72422dcc43b0136d819730de1542d0e38a4c1736ed411a, 0x49b6768869276313680c31d9bfd222642164585f43d8db6206e8c4000525f6c0f2645321d0cf2591e06e8008e71c54e0c400001001809db3b440c8256f0178edb460acd40298692768d5518b84aa6ed4f01270c3d00717d, 0x13006412b780bc76da30566a014c1623c494908122355462e12ac3edb21a7688f453c038beb6801a0b5b921102421d0c84d0f04c8a60c0e04310496d5dff36c724c498582c6edc00bab983e078000e24b48dd0008f125242, 0x9b7310720e300000a5b8e10000100185e3b6d191a9bb6f01594f0b8546049c300d05adc908b739d162ce58dd00001001df10fc178edb4646a6edbc05653c2e15181270c03416b72422dcc4387c5bc118e5d8b18000002003, 0x27621d0c8e61d91cc555671a8391220e800001001ed90d3b45bc05e3b6d182b00d05adc908a9e1708d55181210e8666dcc4dfe3907300000800f6c869da2de02f1db68c1580682d6e48454f0b846aa8c0908743224b6aeff, 0xacd40298692768d551898478929210240530f8dda9e170049c32671e8038beb6810fc08718e84be46ae365a342a12e4473154bd026488154000020031c62e02f3783b6d191aaa30aca787a00e2fada3816d9da2d4029869, 0x100187813006412b780bc76da30566a014c1623c494908126d9da21a49da355462e12ac3e376a78093861e8038beb6810f7c4600a4c16374230291c22aaf1c4512b97f6ba840991cc6000000800f6ced16f0178edb46, 0x68c159a805347892921024db3b443493b46aa8c5c2551e8a780717d6d00b4438a4c177b2d4046052278260a01d21dd9b0e815446af48964ae2a80000297c3a4000040060641285e6f076da32355462e12aed9da22545a8b5, 0x7f3841f80000800dbc05e3b6d182b3500a68f1252421da0921f069da221c718e81dc99074000006864748c81869108591617c1a236d6d3d43b80024151aa729d0ed0000100182c1310f8600b536cc043c01904ade02f1db, 0x5cc30c721fe202b3c6e02c00001001a3c49490876824db3b443493b87c99c5c05e6f076da32355461594f0f401c5f5b45f23760480682d6e4845b9887432320618ec488e6b7f90b22c2f8340144c90e636d1c3fc428f51cb, 0x2da0a89a227a953c422e0b0e2b798083f000010018984ce06412b780bc76da305601a0b5b921146a6ed4f0b854604843a1970cd402982cda21a51e24adb30f9212550481e0969491806d85a8aa1da3a47403f125b566deff, 0x1ac53c0aa000010018250bc76da32356f01594f00e10e1342eae60f81e000004006261216d94948f36881904a178edb4605adc9bc05601a8407a23553c038beb6837621d0c82c1bed785e2d2170a8c092116e6092f9eeb, 0x4cedc806a100280541c9feb8d11c3c3186557140a8000050803c00000800c4c43edb21a76882c4ce06412b780bc76da305601a0b5b921153c2e11aaa302421d0c892daa38e6deffc16318721010f07f96781e1b82aaf981e, 0xd3b440c8256f017843a1905837cedb4603c320618ec489bfd3201573429305878515754346e1ada7a85810b22c2fa3681500001001869dffb640c8250bc76c7a34646ade02b29e01c5f5b41bb05a21d0c82c1bed785e098, 0x6e605476eeb03c2a838b010fab780a800006ab70b61513e2a8000040060641285e3b6d1816b726f015806a101e88d54f00e2fada05e2d23762e151812422dcf75ed114982f70907d9985b0a82913e078000040062621f6d9, 0x778f2f8250bc76da32353760b5bc08743237daf0fe0aca780704d1998183b8de0ba2ec0f00000800c4c242db29291e01904a178edb4605adc9bc05601a8407a23553c038beb6837621d0c82c1bed785e2d2170a8c09211, 0x8541840000400778f2fed904a178edb4605adc9bc05601a8407a23553c038beb6837621d0c8df6bc2f16921103c7889487c5cd819a50de03c00002003db21a412b780bc76da305601a0b5b92110c207af8ade0fc07800004, 0x1bed785e2d2131b4434a3c4950f92103f02b78f6e65f1da0785260b18041c8d0e63cf192d00e202a000018040d3b442f1db68c0b5b93780ac035080f446aa780717d6d06edaf0bc5a5ba0f11291cc1848d0e7b5030000002, 0x100185e3b63d1a32356f01594f00e2fada1518b888a23c1f8000060105c05e6f076da32355461594f0f401c5f5b45f2619574b101e00000c0201904a178edb4605adc9bc05601a8407a23553c038beb6837621d0c82c, 0x1bed7806b72422048b10460c74767422950ec9cde0e20502c96608453e3a00001e1b8b9c6e0000060102f1db15154cae0dc0019711e85811e23c000040062e02f3783b6d191aaa30aca787a00e2fada2f92e402e58a6388f, 0x5461594f0f401c5f5b45f257fb9447a2956007af89bb05a21d0c8df6bc99d74dc6cb43a143b27ace3b8710e80000a0592e41dc0000200304a0781f8b80bcde0edb4646aa8c2b29e1e8038beb68be4afef5ee53760b443a19, 0x68c8d55185653c3d00717d6d17c95fee513023d148e8551bf4198281d00000180404a2e02f3783b6d191aaa30aca787a00e2fada2f92bfbd6370740a8aa7758afb3366d7647400000800c128dc07e2605c05e6f076da3235, 0xbd83c455000d623c4788001e37ce0f14d98c3c40020529d318788000060100a81904a178edb4605adc9bc05601a8407a23553c038beb6837621d0c82c1bed785e2d21481570581e1d1ba07400000800c1283f170179bc1db, 0x9a2002d86369a2482ede31e349d660c30503c400004006178edb466f040d930840983c400004006178ed8f468c8d5bc05653c038beb685462e154445dfa16c198280b6000018040bc76da302d6e421ef9ee1dca2a98096d, 0x52e3d40016821fc04798000077c56f07e1e40000200304a179bc1db68c8d5518641701594f0f401c5f5b45f25a6588948aa0b63c43186269a2a8000040060942f1db170de1a32355461594f0f401c5f5b45f25a64a4b1064]
private def sub_c_0_9 : List Nat := [0x46037816b7217f74113ce11ea1ec13e44bd2b76f821a1ea00054e5f4017c5734ef10cde0edb460aca787a2355545f5b42301bc6e551df205adc85fa11421af40d1757f04f8bf86647ecc879aa4694b8548642dab834028f8, 0x6e42fee80874322db5ea271eb971522b02fe030bae0b2aa3dec20f9c8835322e0d5b6199d0bfa187180028f50017cd6e96d5363e40045a0f6023220f700197d005f136d31980af29de219bc1db68c1594f0f446aaa8beb68, 0x6f076da30566a014f2265f46a6ed4f1b9546049c32844017c5732f21e8aa8beb684617c816b7217f740f02d9a5a0303db322855f87b800cbe802f89b698cbca778866f076da305653c3d11aaaa2fada1180de372a8ef902d, 0xcbe89d18200be26da630f51ef0dc346d3665bd777970894b914d97f1ea0032fa00be33bc433783b6d182b29e1e88d55517d6d08c06f1b95477c8091bb10e865138cc70cd401e053c883df2e4e10f65d42897f1ee00277886, 0x17c43f211134204ad1dfdeacdd06ade1f2002779db68c8d4dd8866f01594f1b954604816b7217e845b98f45545f5b408743397d391b506e1a2634c354c3dc001b99de219bc1db68c8d55185653c3d15517d6d17c843a19, 0x5cebc77a9756197983d9629c331ad465c0d182c0622909e30dcc8661f4002f887e60421a779db68c0b5b93780aca785fa113728d5518129c83d15517d6d17cae8227de43e6632a62c4144ad0a4c8a3eb220f90005a3788fa, 0x10d3bcedb4605adc9bc05653c2fd089b946aa8c090874330dc7d868dab3926bae61f8000010fb1f60001841589c3ec000f71ea6e6778866f076da32355461594f0f45545f5b45f205a21d0ce5f44fb876b8a8c88cd999874, 0x2b81443dce1cb883106aa4619b5d73b33b4182c2064709f92328d4dc983f025cc6daa3ec668e76bc3ec001429de76c7a0866f0d182b29e46aaa8beb6805adc85fa1037621d0ce5f1f81a066b5e1783f96943424a3f000142, 0xbc0ce47c80010d3bcedb4605adc9bc05653c2fd089b946aa8c0965f9c83dc7ced71f4cd87d8f70017c5815eec8997f7a87e10d3bcedb4605adc9bc05653c2fd089b946aa8c094e41ea3d15517d6d17c8ddb7342089cbf942, 0x6643ec002271ea3dcdb4c61f2b9a778866f076da305653c8d55565f1023eb7ab3a6737807d000c0cb98dccef10cde0edb4646aa8c2b29e1e8aa8beb68be40b5b90bf42204b2f97f285b547ccd7dea2047c800602b999930c, 0x61894d85829b07914886bc62fc0065f44e218dccef1e876dbc3460ac0b51aa9e6e46ed51aaa0242fcbea116d0dcef90f51ee6d9734c61f23eb698fbbb5bd77497066b9136bb37c8a5680d29b4e46d66b88600089e726d3, 0x51aa70824e11600b817000006b40a690305021a938c3bc63dc00004006179bc1db68c8d55186436c2016802d6e415806a101e8a780717d6d06ec43a191bed785e2d20b62e2f9175536030a69039c34c8898cc064e747a800, 0x1e88d54f00e2fada0dd88743237daf0bc5a416d518641717c9088f236c200170580c6b901700000800c2f1db68c0b5b93780ac035080f446aa780717d6d06ec43a191bed785e2d25461902d9b61002fd680f51243dd66241, 0x5c4a43e05117ea90660329043d481a3ba4e0b8000040062e02f3783b6d191aaa30aca787a00e2fada2f90bf5c8b890f4602264047a8000060c8e22866940c80023d0b0b905f80000800c1285e3b6d1816b726f015806a10, 0x1d02a90502ebe7bac7adf00e28144f0f702a00088bef1ee000020036f0178edb460ac03416b72422c043eade1ea0000180404a178edb4605adc9bc05601a8407a23553c038beb6837621d0c8df6bc2f1690b85477c90885b, 0x1a600318ad01d00000200304a16c5c05e6f076da32355461594f0f401c5f5b45f25a63c431a2905c000020030320942f1db68c0b5b93780ac035080f446aa780717d6d06ec43a1905837daf0bc5a42605c2a3024845b9815, 0x57fb94b102d6e4035081bb10e864160df6bc2f16903f05c1540f6e808d31c6988f5608a53385b1b87f97e5f160404908b739c9318340811350def55d94181dae32f8cb57147f08e50f0d0b98f10007e4fa8d33a67a8584ea, 0x4c0000102604c0036902604c001d8826aec878a6c9104c00002003170179bc1db68c8d55185653c3d00717d6d17c861a871dc2a0490ee0000100189802acdc0c8250bcde0edb4646aa8c5c2550aca787a00e2fada2f91c3, 0x17db0949a058000020030320945c05e6f076da32355461594f0f401c5f5b45f205adc806a1037621d0c89805837daf0bc5a40552ab37386afc1f81edca1f77405b05c15447a295603a0788ee04c40e302e402a00358826, 0x6e4845081bb02421d0c822db29291e069da39109d81029b7da0f1919e268c358680e61f18087f920cd88db3360ed797e8bc02ab498aa43588bd41202cc137e802e072944b98f32801f57d3202e9d97e4fb02e0005a16b02e, 0x3733bc439db6f0865a305605a8d54f00d6e4a8c091bb420845b982ebe7b70040530550f95636c5a5bac9a4e19e268d900711ac3d4078a414c46aee822000010018653733bdbc1db68c8d55185653c3d00717d6d17c80682d, 0x376039082112fab49b9b6817872daf36d1be088000039de0945099d0c0110a385b00000c2982e9de0942219d0c051c1700000601029df30bcde0ed846054ab1a305605a035b92105a44a49a4e105c00002003db3b4411065, 0x5461594f0f401c5f5b45f205adc806dd037604908b733c084043a192524ad6953717872daf36d1be19400004007b451e24adb20881701029b078c885b170179bc0871e876c2321968c89ec205605a8d494a9e01adc951812, 0x6c0b800586ad25c07880000800dbc05e3b6d182b29e05adc8068f446a038bedd0420118b1022cb88343288fbe614cb682a559319691341dc00004822c885360f073101318b86f58180f44780000800c5c05e6f076da3235, 0x46aa8c2b29e1e8038beb68be46ec0900d05adc908b733c084043a1908c5881102ec88536fb61283c1ce70929256b49560bc2acd786fb863963c4818d4482a3402e071310f01b9881b12e6c551d452a5170cd4ba624993975, 0xba0845080874320887ae4429b0784787310d3199cb3a6985c0b68f202ac56ecaf5d1196533e0748b8257bde91e6c3d70ac4bb1840472f20d17801baf4a903cc005f30a65b4152ac98cb489a0f5000010018b80bcde0edb46, 0x97410980af55f63ec2fdfd3dc3f032dea4045c0265a405c00001a79152178edb396161018aae09393a8678fc000445e68fb0005a1608fa000b95600f500000c020b80bcde0edb4646aa8c2b29e1e8038beb68be40b5b900d, 0x442e02f37810e3d0ed96208c865a305605a8d54f00d6e4a8c091bb01c840f02112fadcdb40ee05c2a479929256b49560bc0a6559af64429b7db0941e1be1cdc31cb1e240c6a24151b81d22898ad1604f61881ea3ea5cd82, 0x3b53185616fc2d91039b4cc8a1032fed3ded8343a9811e082e1b85b4fa17c8990c206396208c9c0d25c6180c05c002f8d871923240000300b81c4c2c892e9db049750840582d05f0be00087d960be000b427f08400001804, 0x4540ec2d8003fcd300ab155eba202c80000614ef82ac10a340250000065342cdf304a0a82f02a000010018090440ba87cef04a6a3118a114e53c57930166674250190ae16444177088480df14005e484b192228ed608e92a, 0x1140b842b856a06ec50b863733bceda3768c11c3984700001001ebc045b4f7b337675ba72223b0b19144505b10e17c428850005a35f885001ac71f05f00001001809d780b8111300bc2cc680daa1e1b439b626f88891d233, 0x3b617da30560b60000194f15e178681be14a768a011d0b600001e444ce16769b37c8ace82c23b044228238c90b66e477047001ac5118ee00000d4f0856a0284dc81219200087b7e10a000018220b08ef222670b3b4d9be45, 0xba25699ce5fdecb98289700dd6909f29d09400002003012c05338220959111d8580b397f69ef65cccdd9d6452062282385b53c21555687542094680a53b6ab0d597d68d769b40731bc4f8238002d0438528000060102dcef, 0x60113384714f3bcedb7868c1581680d6e48416908502ac572caf5d1011c0000400676e778f46f0d182b23553caa8beb683766e55181201a0b5b92116e68dcdb04ac8a5b49a64498dbac42800006010049b66020b8111df, 0x43c558850000100180905c08823df1bdf7ad8107ec888ec2c10366eceb2288a0be29c2f0b30da1cd150470000100182e0446e6778871e876c2fa1968c2151a87353c145555f22fada02f800d62214428002d1b0042800, 0x1200c17022c462845394f15e4c02f0b31a06f890920a1e1b42208533a0642b8886b06a1a21222805635e05b2ee2b10791d6f9b766305c56d38c45645c88c836f9bf0a3748530a500000c0c9df2b4ce46d88a0004d442885, 0x68c8d55185653c3d15517d6d17c8170221577ccad6444761457e85c0fa2059b559156000020033733bdbc1db68c8d55185653c3d15517d6d17c816b7201b7404d6454a0ccf2207fbe0c82f887d605bcaf75d237e2ac00004, 0x14a340df12124143c3684410a1cc0cb58350488a034c0805dc8eed3673b7455df16041f9150a500000c4c1b65eb31b04ac815600001a6705c11c52cef10e76da30ab02acdd8a8a4cb21f3442f508e000018043733bdbc1db, 0xbe40a823808c8817c3f5f105b9142504a000010018a59de76da33780aca7816b7201a3d11aaaa2fb740150470119115185f0b83cc47a0d11e001a434b0f21e4000040060241504701107b2202ec462845394f15e4c02f0b3, 0x3b6d191a9bb6f01594f1b95460480682d6e4845b99f31e8aa8beb68be478043a1983c0a9560bc2acd786fb6d396a90788d8cb8a43214099e212454e101f0a685580000800c529b99dede0edb4646aa8c2b29e1e8aa8beb68, 0x159690505d7c1ece58b5eac202cee61ee64b3aafc8cf3ed240560000121bc9f0b300001001cef3b6d191a9bb6f01594f1b95460480682d6e4845b99f3babb4d082aa1e85c01e866bd5764f1e1055cbc9a08ac00001001cef, 0xb483dc4f04a0000100182a08e2600464414b3bdbc1db68c8d55185f0fd7c57a84a62ba219bed3c0f8258f1b90aca787a2aa2fada2f907d0b86ec0900d05adc908b734201ce0f5f605c088f99ec156b49054f11ee2a53cae0, 0xc3f336bd48359cde9140c3d89bda367b54ba8ac00000c024ef3b6d181682a2dacced20ab0000100188f14b3bcedb4605411c046446f08d55185f0fa1702b00d05adc9082110e707b0382e0441299b8ab158b48b6a0a, 0x68c15816a350e6a7806b725466ec092aa4228402f97d6e61703f07d0f2da2e85f148abd704b1e11e7ccf604a1562b2d21700d00697edea06e8359cde961ec4dfc1757e60f4496d52bebca6a0b35c0b126084700043e7f8b3, 0xa4b079001ba4dfb20ba4190000470441cc2505f00000c2562314229c2f0d0a1e110ce8882d5af02db7c094000020039de76c322356f0a8c250000080240182a04411c04005c0e2632241e14a6e6778871e876dbc219, 0xbdcc0af8ded6021c70b6f64737517f8799de21ced82d46aab1bc2196e4a8c2b052030035b62a4452835080cc50cb4847b2726844e6a01800000a1408f00002401e2314e4c02f0d0a1e1b422088689af02d8bd6f81e50c079, 0xbdcc0af6df101099d80871c2c8e6ea15abe02782981804429c2f0d00da110ceb4428e9643c82e000010030039de3d0eda356f0a8c2b02953db31553682fa0880000300c0101102e05411c2505f14c56b226dc01014d33864, 0x43e8484700000cdc8ee05c000030030120b8530a40e7910325ee6057c580871ded776f68084cf8591c95abe0278db62314e53c579300bc6f81782b242481ac05042a83d0335b1bc7a1ee02b0000180180914c1cf22064, 0x6677c32264864811c0000300c010520a62b41cf220080a619133dee6057c6f6b0136c1c6f8616dec2791cdddba80ae778f43b60b51aaac6f0dc9519bb0ac0b94f00d55483508a102fadcd69368ba1baf666f808fbb5ad82b, 0x800558aaf5d1196533e07c12c3c2f80060202375267472148000040060181581864c1a53dde9be33bdbc05653c0b5b91db01a3d11aaaa2fb74043a19ba8ce95686808e1fd99dd95cd783768de43411c005f16037a66e89d, 0x10e0af2204066eab416b729dede02b00d420b49051db1e88d54f2aa2fada151a19372c9834f024f70243606888f4646188f00197eec0790001c70b07300001003003bd37c4edcef1e8de02b23553caa8beb684a411c29644, 0x942018d12911e00003003009376f882d6e53bdbc05601a841691db1e88d54f2aa2fada0ddaa305c845b99b9c881032401566ec55053245eba232ca6700b81d228795e423af02f411e7a4598b75895204780000c01001818, 0xbd2c04db08fddecd72204066eab44087fc2887b18da43461284780000800c035f136cc066e82d6e53bdbc05601a841691b93b68d551a9e1e8aa8beb68be46ec172116e60ac0c05f0e791047e4808ec930a21ec628081b9a3, 0xc97b84780000c0100480305adca77b780ac035082d20300ac4787e1d44a5811b93b68d551a9e1e8aa8beb68be574108887c881019ba0a1e4ab5f26318062059b07f13a0000180400d3bdbc05646aa795502d10e0ac0c5f1, 0x1a0b5b95ea41a23d56053c881019b8151e88d54f2aa2fa21d0c9bb3b6da05e35e1bedb4ab1b95477cae802e422dccf002b0301f87540308c58afa61443d8c5011a37c8b7ce58a90cf62e302f5c0f8257b89d00023d8109d, 0x64d00c3483c8134d04e80000800c030f49dede02b23553caa8be8874326ec169db6d02f1af0df6daab0ab053372a8ef937201b740172116e6782fa61443d8c5011a309420114adf1529926a0a4000010030030133bdbc056, 0x5eb92344324cb21e533ef55d40150684714811c0000400c00c0488f55814f2204002ac547a4ef6f01591aa9e5545f443a193760b4edb68178d786fb6d372a8ef937201b740f002b0317a90689dbe26d97ae88cb299c028a4, 0x4321184e8dd5a437c5e35e148000020036f0178edb460ac03416b72422a785c235546048231299d027400003008c04db5a40be0000200600623d56053c881000ab159dede02b23553caa80682d6e40ac4eb0256d7c66e85f, 0x3b63d0beb68178d786f956372a8ef937201b7405b02ec2887b18a7b40468c8684a0bf7c43e3020fc58a03da498c834e690914819c54a41b05195828670000100185e3b63d1a32356f01594f00e2fada016b7201a840dd887, 0x3760b816b7201a845b98874320ac0c08f5582f029b5ec8837c2036d66eab42388166c19d9307f0d3b643e4091e458a8e1cb08e000030030120100c08705623d56053c881019baad08ecda77b780ac8d54f2aa102864dd82d, 0x252b485e35e1bedb4e5d1c0d0b6cea06700001003003be21f8edcef1e8de02b23553caa8beb6808e95f6c9bb5460b816b7201a845b982b5bcf919ba07c8b8343380000c010019b99dede0eda355461594f0f45545f5b45f2, 0x6e403508b734200ac0c5f10fc3a833df30a7ba599aacc2eb49039297f819c0000400c00c0c02bbe21f87516264c1a53d9db9de3d1bc05646aa795517d6d011d2bed9372a8ef91bb05c0b5b900d422dcd0808743391204867, 0x3a8cdd6db3440ed33782e6bb48006f0a67b478c3380021f4145300000c00c021b99dede0eda355461594f0f45545f5b45f2102cdaac8a5001ba43888f000018020033733bdbc1db46aa8c2b29e1e8aa8beb68be46ec1702d, 0x37621d0c82b030c04db08fc2887b18a7b4040dcd184a0356919b2ad1ec47d6935e1782ac0000400c00c239db9de3d1bc05646aa795517d6d06ed5182e05adc806a116e6840439b9056061936d94ae19d809b611f91052aad, 0x1560000200300c11cdccef6f076d1aaa30aca787a2aa2fada2f902d6e4036e80874320ac0c0671577c58107ede5b4434ed92769ef748ba0ce0000300400619cdccef6f076d1aaa30aca787a2aa2fada2f902d6e40350802e, 0x8018018099dede02b29e05adc8ed80d1e88d55517dba1765735e0dda379f987300001af9df013c19c0004767219ef55d46057c5808abc881cef685208e0019cdeaba8c0af8aebdeb97d4405902acdd33af5bc381f04b16, 0x1a3d11aaaa2fb741b41bb5460b908b734206e580867c882ac2001566ec557ae88cb299f03e0948ac7848af7bd33744fe486481e77aa0d0e6bc8f488ebc02cd732f458972ee2d48126cc5546fd8142b033800205c3856000, 0x1802003be2c0a77b7805adc82b00d3c08d54f2aa3b6a8c17582ad16047d0ab00001802003bdc6e677b783b68d55185653c3d15517d6d17c816b7201b740f0534b0c8783980000c0100180908f3bdbc05653c0b5b91db, 0x56cdd9d64580e70839800008018019db9de3d1bc05646aa795517d6d06ed5182e05adc806a116e684043a1905619ef8b02bd57b99d20d0f83c823162252b49560bc2acd786fb6d3961cc6a24134a2ac549d31490f06c067, 0x5545f5b45f205adc806dd03c0351209a515668c54bdf80f4c28dab85796886480000801801df10cf3bdbc05646aa79550815b77ac398b3000018020030121f9811b99dede0eda355461594f0f45545f5b45f205adc806dd0, 0x3c48205006640033c6480021ee3467800008018019db9de3d1bc05646aa795517d6d06ed5182e05adc806a116e621d0caac178559af0df6da72c64d69b0e2046480000c01001809be21f9811b99dede0eda355461594f0f4, 0x1e43776c8c90004446e8dd000845809cdbe2fad8120d80e3740000400c00f225f10fc19c239b99dede0eda355461594f0f45545f5b45f205adc806a1010e0ac0c0c95a44a7740510f9b4434ed966e4ef22b4c14b254e165f, 0x16037daf0bc5a41892210b22c2fa368dd00043ed88ea0005a06e8dd0013166fabd1ba0000300400602464e44be21f8339b99dede0eda355461594f0f45545f5b45f205adc806dd03760b908b73057318d2a074115a6d2073, 0x6d06ed5182e05adc806a116e66d4314881dc000020060077c72fa0046a0850f1ea3a66e677b783b6a8c2b29e1e8aa8beb68be46ec1702d6e403508b7342021d0cdda19e22578a2e3c753e8204c1bb470751e550830802b6d, 0x1bacd852ae71dcd786f8cd6db470248dd0000100300346a6ee77b783b6a8c1702d6e415806a116e619d038f453caa8beb684200ac0c0bc1fcb48770f07341687700021e89878000008018019db9de3d1bc05646aa795517d, 0x3175ee917f5cfbca440f01e6003814451e000003004006027220b319287af887e60419c239b99dede0eda355461594f0f45545f5b45f205adc806dd03760b908b7310e8645b02b030cdd9d07369901d03e5f0d3b65003a5, 0x1801e441677c43384746a21c158c943c080108ddbd61f19b0a51e680174e5f0f2d300ab15b8b729952fe5eec46e65f864b7e6e1aed1920000200300c1f9811b99dede0eda355461594f0f45545f5b45f205adc806dd0, 0x8db4434ed91e01f09d8a266ece839b4c66881f2f91a400296ed0cf112bc4f4d4f099470750ec18401631156558b483124422c2f86e8f38b0294001494d1040798002989b2098dd00000c021db9decd852ae7a9f220ae0a5, 0x57910598a52c41443e06966e1cc5134c66881c73e5f4dad790001f1bedb4249c71d41cc0000400c00f220b3be21f8338473733bdbc1db46aa8c2b29e1e8aa8beb68be46ec1702d6e403508b7310e8645b2100560606484a, 0xdd5ba44d3334a00815636cde495d906175a437f68869db30f903ee86bce74d18f21ce3599bd1c203bc1438ee0c8000030040077c43f06708e6e677b783b68d55185653c3d15517d6d17c8dd82e05adc806a116e684043a19, 0xbe40ac0c34c384b9b6981a5c8cc0bfa9bdfa6cc39898590bd6e48730000cc14073000010018060ce11cdccef6f076d1aaa30aca787a2aa2fada2f902d6e4036e81bb05c845b9a1010e86415818be2c083f073be602029864, 0x2fada2f902d6e4036e823f1021cc0ab3762abd769e880b375ee5a6764624f03a45c137358f091bf30295c2ee026936aa5fd61004c0000400c00e77b780ac8d54f2aa0ceb6c4084747e1930330111f910dc9db5463d0beb68, 0xe624eebae653b7683f8ba43d8c42f9a309404c0000300cc0447a3505acd41087f0bf8531884a34624c0000605a2781007f0bf8531884a3461cc00006006024020670c8c0447e4436c11cdccef6f076d1aaa30aca787a2aa, 0xfe90af19f374a0c822df71442972ec66166bb1961cfb8a4b58e08c1740c8001117ae2e80065ec002cc006b14ca2940065bcb2288006595eabeee207f00074cf50b08da17c0000300c19c3230111e11c43a1905a6e415813, 0x37276d1aaa353c3d15517d6d17c847813dda0ac6f2f2ba080023893bd2ce5ff6d9da21a49dd594106ec172116e6840531e310e8645b3a2099470e5b6d1bed78715191860140c0cc178b4894ae22164585f05f9a824863267, 0x6e4036e81bb05c845b98874322d90802b1277a59cbfeda21a76c93b7455650404c14d470f99e3396db46f8cc6bce945e0e25a5464630325f623035070064001a59ed1180000480400c00c16b720cf3bdbc05601a191809b6, 0x9dede02b23553caa8338325b6204098de1e85f4edeed5e41918088fc880b5b900dba0da1519b9056ce5893fe3a81a80000400c024018131bc3d277b780ac8d54f2aa2fa76f76af240019c3230111e6d8239b9546da2f902d, 0x1281c000304622c96fc86a00197f308320000100300301219c3230111f91277b780aca7816b723b60347a2355545f6e83685466e409af2dda378190810d41000ab375ebb4c2ca67c0e91704b1e122fcc0980000801801809, 0x7d40c80000400c00c0482b3733bc7a1db05a8d5bc3725461594f00d5545f5b45d008e19c3230111f91009e5f0640f42cb4cbd01cc49a6702ac543cdd7c0e9157ab11117a22e606a64a1c331dcdbf302976a4dbf804c006a4, 0xdad100c82b03197da66443640cb0b6e9c2a11c4fdd464c96419000c2d856f785208e0000200300c024098a71a00672fb4cc89bc0a78af05e1409812124017b119be6b0214a011ddba83c15871640c043edddbe2ce505b02, 0x365b7829071640ccc4d3010fb85ef8bfc60401c4fdd26728a86d94798c1480000900604c5385e0dad1311d0f142340446bc0b6df0d90320560630b6e9c2bbd44fa5964c1480000900604c2f50f14229c68088d7988c2db7c, 0x2604849005ec466f9ac0852804776ea0f33a2842206d056c083f08a7d48ab6ce5c28eb42630590000100300301204c2f50f14229c68088d7988c2db7c29e2bc17850260484901be6b0214a011ddba1b5a219d0880aef9edf, 0xdad102202b03094c2c80764c1a76ca7b8123646b93c0b20000300900604c2f50f14229c68088d7988c2db7c2601b5a20bd0882bc17859be26d8480a3430164000040060180481314e3400c852c881019ce4529e2bc17850, 0x15e0bc2820f056f802d0749fc19c0000302629c680190a591322afd0bd43cd41775b6cd02c8640000240200600604c538d003214b226455fad301905ea1e284446bcc4616dbe14f15e0bc28130242480df35810a5008eedd, 0xc899157eb360bd43cd41771021019cb4c0644c090920c4653cdf35815e0bc2820f10a0adf00670681683a1a5b6619c000030120180201314e3400c852c899157eb360bd43cd41771021019cb4c0644c090920c4653cdf358, 0x15e0bc2812124188ca79be6b06740c059c1a1d5058672ae498350cb172361330590000240183202617a878a114e340446bcc4616dbe1300dad105e92124053cdf35833a060da92690a1a8000030120180201314e3400c852, 0xc0100181314e3400c852c899157e84015f88c2f085280474178502604849014f37cd600c05966846306a664161a46c0671ca164000060060240985ea1e6a0bb8a71a006429644c8abf4408406720c8980a111036836b44, 0xdc37a6d3eada2c095b23a0957c4288805cc316ed0d82309982880000c0100185902629c680190a591020339c8abf4191301422206d0afc461784294023a0bc2812124053cdf35833a1b40c15724ce08659181b099833800, 0x706051990cc0e104eb813000444208410000100180900c19c2c81314e3400c852c881019ce455fad301905ea1e284446bcc4616dbe14f15e0bc28130242480df35810a5008eedd3505dd0784433a56036b44056061f0016, 0x300000200601200c0c02b02788c508a729e2bc9805e10a340df02f2424828786d088500ce819110d602834423a5635e05b1b483f6eb7c06414b226456981019c864c1a82c28a315d4229f507e07606d89df19cfb4440175, 0x366e6778f43b68d5bc17d546159b429ebe496d2bc07036000030030121f99c20ec4629ca78af260178df02f242481ac05041683cf93ea0360000181814229c579300bc343490881b40600000400c00e77a356f00382b29e, 0x566e6778f43b60b51ab782fadc9519bb0acda01729e01b7c92ba115a6dccbf9b52ea2a03a02b00001801e5fc4629ca78af260178df02f2424805b3580a0474bd82b00004c020060060259c20edaf97d792ea53ab9af887e, 0x41db5f2f832c4629ca78af260178df02f2424805b3580a04743aa0b41fb754ebe05cc1baf8bea6040c8000130080180180941db5d9b65f9de3d0ed82d6f05f5b90566d0a7806a1041033c6f312064000020030260190765f, 0x8188c5394f15e4c02f1be05e484900b66b01408e87541683f6ea9d7c0b98375f17d4c080d80000804c0300341db5f2f9b99de3d0eda356f05f4b82a30acda14f5f24aeb4c0d17f537bb51729d080000098060060240db38, 0x8000088bfb0820000300902600c2f50f14229c68088d7988c2db7cdae1b5a22542602f4220af05ecdb2fa9d5cc226f882b0fc8b10a0e006401c2000021f6681900021f5301580002601801809daecdb2fa0e67006c15832, 0x5a44a5860510d210400004006c042f08743276dbc0df1981842880021f6d824000222f742080002601804803daecdb2fe2314229c579300bc34017d0f0da11044344d7816c5ea546f8101000debe26d9730a34308ac24041, 0xc41643c069036000018040bc76da302d6e4188f38a80b200088be70a40000200600604d1a9bb9dede0edaa305c0b5b905601a845b9a10372a79b45f210e8676be5f40037af8b0136cb98531e3082130241cb6da37daf0bc, 0x33a561f30079c60c930040000010030030277476bb36cbf8300de0d5b6100dccef10e3d0ed82d46ade10c97d6e4a8cdd8566d00b94f00d42284104373082a7467ae6112bc5171e3be21f82904c1d471db68df18cd785e2d2, 0xbd43c508a71a02235e6230b6df09806d6882f4220af05f832f9e44036a208e04fba397d73089be2c083f0400af8c53302b1b2850190640000600300900653c5782f0a029c9812124017b119be6b02d88eedd41e284220d0, 0x111af31185b6f84c036b4417a368cee0cbe79100da882397472f857c62695330d90ce5793688e90b2a916282a3815c0000601200c2f50f14229c68088d7988c2db7c2601b5a20bd0882bc1782b0648503380003001804803, 0x2af7d2fae14af06453304e0000180481802600ca78af05e140539302424802f62337cd605b11ddba83c508d01103682219d2b0c083f3e608001caf05a11d38d304d62af5e0688e50221382000001200c0c05ea1e284538d0, 0x51013ee8e5f2bc1684704e05401ddd84e000018048180078300ddd1cbf7cf2228809e4c05391c0c97982b840be26d82f50f142340446bcc4616dbe06d6882f49092029e6f9ac0af05e141078da088674ac0904c08626b0a3, 0x2606003003142178220af05f830985f3c8806d440a723813ee8ed7cbe192f30570817c4db04e056884480324c00ac000090077c4db0a726017836b4417b88c5182b4560ac00003030024538d033a2842f0440db7cf2201b, 0xc197cf2201b5104719c04fba397c15876400378f403205474cf50074cc02dee00700001804803be26d82f50f14229c68088d7988c2db7c2601b5a20bd242480a79be6b02bc1785041e110ce9581209810c4d61478c419000, 0xc2997c6a0d7688365ee0340dd2a9f31814747641d800012d117523190a605e3cb40760c80001301200c8b10b41e1d86f3dc2146b056c531382f8158000300180980301229c9812124017b1194f37cd605782f0a083c50844, 0x4cd8506a0d70560c81d84002c2b403800c2997c6a0d70801385f0eb00b81c0b01600197c0e83402d5e00b00001397ddd94335b5e13481d504f5ac326203a0035201d03a0008b10b2146b22984e0000266b3dc02c10000009, 0x9dede0eda355462180bed1db26180e8003f0457038160000180c009007832f9e44036a219c04fba397f118a114e53c579300bc3408e1be05e484900b6a1e1b42219d110d602811d6885635e05b1b483f6e8bd6f801c3316f, 0x3773bdbc1db5460b816b720ac03508b733c08414f0f42fada12d9b9be421d0ced7cbe074f99eca6981ce59f925a6e1b68df6bc2f1691295c9b4434a4a1e1350288920297c5d69cf8f8801789322997986202b00001802003, 0x1e85f5b45f2cbe5280e032660b31720d8cb85fd4deed88d7053a83200001003003012062e1cef6f01594f1db1e85f5b425b46aa8cdce5f1e010df99322d81680a4c20640008b10b17c17c178000300100181300c3530a235, 0x220d786f91b6dbb4ce88171e14a41b3f37f422c0b8000080180c00346a3d277b780acd40ab17d10edb416b7201a780dc9db546a79b45f2660b31720176655c1481625082ac0b800030018020033733bdbc1db46aa8c2b29e]
private def sub_c_0_10 : List Nat := [0x28fe85d866116fcdcbbf163c266e0e0908244815800026060020060060246a1162178511a9bb9dede0edaa305c0b5b905601a845b99e053c3d0beb684b621d0c9b9daf97c0b02b3a67a817805c0e261229fdb86cac1946d, 0x546a787a17d6d17c843a19cbe36417805056cc1662e41b1970bfa9bdfbbb517446bb409c340bb09616815800030018020090073bdbc1db46aa8c2b29e3723d0beb6848a01416b7201a7812d8874321a5250f0a5230d1f092, 0x6e53bdbc05601a840dc9db46aa8d4f0f42fada2f908743397d982cc5c83632e17f5371177eeed45d11aed0a94f209d3e0320162ec2585a0640005b0810d117c19000030018020031a985016b729dede02b00d4206e4eda35, 0x9a8a10611cd234db6360df0560000c00400c00c048d49dede02b29e3b63d0beb684b785016b7201a7811aaa33723c294df237621d0ce5f47c051fd08b72e2f8882456bcfcc6fa626db4d142034000018020180063530a02d, 0x1e10fa6a5290f4469421cd6da37daf46c1783f96943d1187bb2ce0102e0000c006006010098171a985277b7805adc82b00d3c0a78ed8f42fada12da3554621d0c9b9cbe0ac196d10d3b647852906830c028be87c1383d01d, 0x3470f8d29010f40777f8c26d4b882301d0004044911a488da80e800030010030030268d4ddcef6f076d5182e05adc82b00d422dccf021053c3d0beb684b621d0c9b9cbf8508b0d402e0af03a6717c0bc2703203bb4434ed9, 0xaca7b7e82d6e4035081bb08c5fc430a825231d6935e1780d00001800c010019b99dede0eda355461594f0f42fada2f900a17e18c19000030018020033733bdbc1db46aa8c2b29e1e85f5b45f20143a1a886305600368869, 0x373bf415832076406bc27c0760000c00400c04c01cef6f076d1aaa33723d0beb680aca7b7e82d6e4035085f2cbe0d1860776021f5738c239b7c5ce0a8400198ae04b0760000c00600800c09cef6f076d1aaa33723d0beb68, 0x10e8672f83b124aa08d0141500ac190862eab9c640276181e894a845a4db45e0df6bc0c80000603000c0b81d10e8645b23507717e1a27c1d02b81d8000300180180402e07677b7805adc82b00d3c0a78ed8f42fada11aaa3, 0xaca787a17d6d17c961ae40665fd4d8320000600300400605cdccef6f076d1aaa30aca787a17d6d17c80e83234b1801bae45365fc0e8000300180200302605c0e82d6e53bdbc05601a840dc9db46aa8d4f0f42fada2f91bb, 0x1db4a4184765c43080e8000080180c0090073bdbc05653c76c7a17d6d096d1aaa33723c016b7201a782948c3da37c8231622520c2638c24bb47052066c0cfe86f0300018762a83b00006003004006878dccef6f076d1aaa3, 0x1fd4a5af24151a37e9d36d5281000006947c91049032000018018040317cf065d10379114404f00e05e77b7805adc82b00d3c0a78ed8f42fada12d9b946aa8ef965f03a74cf521e1a62c0943e50641a51e24a1e09081dc41, 0xbb43616624151aa7e9d36d5281000001800c00c024ef6f00b5b905601a7814f1db1e85f5b425b46a6ed518873737cf2228809f7472f86947892b6c8f006430c205295c46941dc4d25210000006006011b905601a7810c8c3, 0x7b6434ed10bc76c7a34646ade02b29e01c5f5b413bdc3b30208000260600300400601e77b783b68d55185653c6e40ee071e85f5b424500b7cf065d10379114404f02f7c843ed7cbe101982e42fea6f7eeed45c9b856244, 0x16e87b188501860ed863015cebdaf8dc5400bdd7f5c102e00001dd108c5fc4300c2523632e03b0760000c00600800c048133733bdbc1db46aa8c2b29e1e85f5b45f210e8645b43445a050543a15ce22d863ab31014000004, 0x54621d0c9b9daf97d54445dfbbb5170374dc0a0565da23781c4c2456bc440160bc294b4a1912e03a0000c00600800c098073733bdbc1db46aa8c2b29e1e85f5b45f2be79100da8809f7472fe0c02e07402e0713091420041, 0x800000c00402601801c1ec257d8151b99dede0eda355461594f0f42fada2f95f4beb8511d991d9a0170389848a140160c3310c9d69d7604e0a0000130300180200383c0a816b729dede02b00d420a78ed8f42fada11a9bb, 0x3b68d55185653c3d0beb68be421d0ce5f1860d002b0c17ec05525f1508801b6de618c14000018006010098060137ce0f02a9dede016b720ac034f029e3b63d0beb684b66e51aaa3be57476bd29076131863010fb7c601b02, 0xba206f2228809e01c0b82883c0a816b729dede02b00d4206e4eda35546a787a17d6d17c8dd887433b5f2f8400a05e61a0660982488d01fa382a0432845cedb5860df252d79690bc03e0000c00600800c09c1e0546e677b78, 0x77cc0bc1e05401c16b729dede02b00d4206e4eda35546a787a17d6d17c8dd8874339100da88ba3b5f2f8dc4bbb4c0f868236d785e2d2050c3180ae7be22a10015c09607c0000308c4a4430280000100c00600604ef9e0c, 0xbe79100da8809f7476b8170557db0941e03a07f6886947892b6c841d9a6466a186a522488d014b08fe9d61cd3961984bb6da9520e4f0df4ba20d44b5e8d9b4e3c8bc198c1c1d2d213a1000b800222f0c2000000c0100c013, 0x6e66d4f021053c96c43a19c63078d2816a523b0e39c900adb4158df0d3b661f35e178b48310781fc0c17104e17c07c000040120600301300601d1a9bb9dede0edaa305c0b5b905601a845b99e0420a787a17d6d096c43a19, 0x1a845b9e5f3c6218230f42fada0da9e053c96cdcdf210e864311e70b21a51e24a08268c6a5291d871c02b6d48437c120788ec31828de6be2800180000080180c00302676e778f42fada11a9bb6f0a8c1702d6e415806a11, 0x3773bdbc1db5460b816b720ac03508b73cbe78cf0210372a787a17d6d17c843a19dae218230452340c1692ac178559af0df6da71ebc0d409868dce30c602426f88300000600200600604d1a9bb9dede0edaa305c0b5b9056, 0x5c0b5b905601a845b9e5f3c63d0beb6836a7814f25b10e8659c6d70c416434a4adb20bd2244d1fcd786fb6d38f4a54684ca4b1c9fd32b2d81681883a05e00087dae0740010f02a1a80bc3600505e0000c00400601809a35, 0xbe421d0cdf3c8806d4404fba3b5f2fe0c02e6d4f181f0600a8f521e05eb49560bc2acd786fb6d38f4a54684c1620a5fd6d50dc1680a074150ec0dbed1db258a63817000010048180260180183043c0a91a9bb9dede0edaa3, 0x5477c81708743202826e5f09619814c030b81f837df15cd8180fdda0d087f7ebad124175726d1db336c0f8002d06a40f80000800c0480602606003a353773bdbc1db5460b816b720ac03508b733c08414f0f42fada12d9b9, 0x640bd716d41863fa1d35ed9c37e90b6d33c0e8000040060945c05e6f076da32355461594f0f401c5f5b47020d21342e9337563b061814dfe0bc000060080240181805adca77b780ac0350821153c76c7a17d6d096cdca35, 0x2146b06c816a693a858005c0e2612294a0380e9540f0dfa0fa19a4422e0580001800c010019b99dede0eda355461594f0f42fada2f903a6a2a6cbf83a0000100c0060066b0852353763d0be8874333bdbc02d01597c34a4a, 0x2fe0e80001800801801c1ec633bdbc05653c76c7a17d6d08d5519b95503c37e83e1d02b86c0a94f29100581c000060020060068d4ddcef6f076d5182e05adc82b00d422dccf029e1e85f5b425b3737c8151d33d48780f9a5, 0x3000f6c869da20b5b94ef6f015806a1137276d1aaa353c3d0beb68be40b843a190141372f8920bbbfe6225d9b6b9af887e76019a8ca8418cdb41f0000300180200383d8c4dccef6f076d1aaa30aca787a17d6d17c9a8a9b, 0x1783be2183e000060030040073bdbc02d6e4158069e0420a78ed8f42fada12d9b946aa8ef91bb10e8672fe3183c694d65340380e83483e266a11b68df6bc2f02023e0640508b3981770fc4c83200030c635e608000003004, 0x1fcd780500000c00c020666e4158069e04323bc2035e6da37c22800030018018040cd3bdbc02d6e4158069e0420a78ed8f42fada12d9b946aa8ef91bb10e8641f35e1bedb4204347320501f0000138506a403a680f020000, 0x604cdccef6f076d1aaa30aca787a17d6d17cae89a3150b9d8603407609c0000403000c0980601268cdccef6f076d1aaa30aca787a17d6d17c843a1916c6ec1680a09b7472fdf3c88b544905d04f3518665c0faa91d20cd, 0xb8aa1c131038c0b9005000008018098180077cf2260cba206f2fa8809ece0039b99de21c7a1db05a8d5bc17d6e4a8cdd8566d00b94f00dbe496d08a106e605c3b1e911cba80b0320961981f045015bf41380700006003004, 0x1c5f5b45f2618b4f0583f01581d7be096297ad148553760481688743209993d671a90d072497afc370060df53e57daf6e00023880080000800c0aaf60320945c05e6f076da32355461594f0f401c5f5b45f254899f2cafc, 0x46aa8c2b29e1e8038beb68be4c3169e0b07e02b03af7c12c52f5af6548c0816b7201b7417214d002a1eeb5c566cbfa01dc10988029000c014000b40ce0180000200302bb96f887e0320945c05e6f076da32355461594f0f4, 0x4017af2fdccbc4c359b5eabb2c6596aedbf202800004007b940c825170179bc1db68c8d55185653c3d00717d6d17c969b0c54982c1f80ac288785b801186a1d168a80020000200301205772df10fc064128b80bcde0edb46, 0x6178ed8f468c8d5bc05653c038beb685462e00ba50bb175d29017000010018090fcc085c05e6f076da32355461594f0f401c5f5b45f205adc806dd0aaa0300b80002abdaf8b02bad7157e2fecb299f03af7c13706fc314, 0x8c58af887e605b945c3783b6d191aaa30aca787a00e2fada2f902d6e4036e81bb024845b9a1002e06eaa8811357aaecb038062385009f6838440b8000060102f1db68c0b5b937839a8d4dda1e8942c8668fe6bc06c00004, 0x7f806eeb8a013f8440d8000060804d4c6036000020030320942f00108d7c43f0b86f076da32355461594f0f401c5f5b45f201a0b5b92110240fc0f2b0452734052e75d2a1d938179c814810021bae05c0000401200c0f05e, 0xa390042481b00001001809be21f9816e5170179bc1db68c8d55185653c3d00717d6d17c843a1916c09a00e144a4e9308b3604e000018a013f8441300000800ef887edca2e02f3783b6d191aaa30aca787a00e2fada2f9080, 0x59812ca906804e000048040060641285e3b6d191ab780aca780701705adc8068f42fb7405c2a36d17caf8b020fd82e03ae13877ac008462c4840dd81210e864052e75d206f741cd5a42f1af1091bee1813dd766626928611, 0x4e09a00e1443c2000d25206f74da69e312417661dd92be004000040077ad9b333be21fb72825170179bc1db68c8d55185653c3d00717d6d17c816b7201a84043a1909a25b2f85d400d3554445dfa6cc5ba2e8022d02605a, 0x80300f05b35ac6210b801700000f2e0d8c898509da020f605c0000401200ef887e605b940c825170179bc1db68c8d55185653c3d00717d6d17c816b7201b740dd812422dcc268012c41180b9c3c177ae03ae10377b199b36, 0x6297ad8681b5a701cb12e1671556f00815e97641380000800f2e0d80320942f1db68c0b443a190ab82ed5c3c0d006c0000301201000df10fcc0b7281904a2e02f3783b6d191aaa30aca787a00e2fada2f902d6e4036e8017, 0x17005c5002604e8f70a5f4beb81d22d3a020a680136d1be008000028620080000401200ef881904a178edb4602e283706d7bac0991a8210021f9816e502a2e1bc2a30aca787a00e2fada2f902d6e4036e80840b181d7be09, 0x2a0641285e3b65f00b8840b05b703d635ee70f04deb61a05c000040077c40a81904a179bc1db68c8d5518b847a94303deb5eec530481700001001801c84a406c6e50320942f1db1e8d191ab780aca780717d6d0a8c43a19, 0x66c0980f00a5ceba6eb80a00001001df16057a97b87e0320945c05e6f076da32355461594f0f401c5f5b45f23760480682d6e4845b9a1009b82d70ad35bc258f665f0ba800f181104c1681300021f3d01300000800f72df1, 0x1a4d785e2d20d82743e60b11a38e398c30f00e5d5b9725c00800004007b940c825170179bc1db68c8d55185653c3d00717d6d17c8008d8cb80080b80a2182fc31c453b000400003be20540c82500b81d7be0962810af5b33, 0xf80840d8170000100180987d7c703af7c12064128b80bcde0edb4646aa8c2b29e1e8038beb6800bc092523cc8405521a90a75b9408255bd61a76ced12761f9815f205adc806dd03c0840dd887432cda0184ca68679b68df, 0xda37c416b720ac0350843e00b81d7b802dc17040b98813a10d6918d55805c000040060540c8250bcde0edb4646aa8c5c0014ab7ae1f5f1c0ebdf04b0d0045f12523cdca04034ed9da24ec3f05653c3d00717d6d17c843bb0, 0x1a471a4419030c1300000800c2f1db68c8d4ddb780aca785c2a302403416b72422dcc43a191bee18e5ed90d37b2eb6d719aa1ef1c4d1c6350340c8a945340d80000800c0a81904a179bc1db68c8d5518014862e12aed9, 0x2342241a827000010018090320942f3783b6d191aaa31700052a887da3b640b8a40f982ef5869dca4eef887e6041594f0f401c5f5b45f205adc806dd03760490c8df70c3840db3623700cd184c29a09af1895cbe3214201b, 0x43e8a03500000c2f1db68c8d4dd82d6bdb446011a20e0d00000400638c5c05e6f076da32355461594f0f401c5f5b4702da2398a08ec064000020030320942f1db68c8d4dd82d6bcde1518b84abb46f1e5f18080083de6, 0xc1606c138320d6534103b00020000185e3b6d191a8200425f01000000802401deb0d3b6772ed12777c43f302170179bc1db68c8d55185653c3d00717d6d17c816b7201b7410833366d00c5004c0640d04b3034ae0f41a832, 0x6f076da32355461594f0f401c5f5b45f205adc806dd06a23a0420d8cb8822018a001443031c453b0028000040077c43f6e50320945c05e6f076da32355461594f0f401c5f5b45f210e86400ed10d3b652a93bbd605c5207c, 0xbe40b5b900dba06eeb690101819900284ba56452b80c00000c02069da30782f1db1e8d191ab780aca780717d6d0a8c168874322e36bde3e0438c998c34881a06cdab02e00002009007b9400c1ec637c43f3020320945c05e, 0xdca004d2c1ec637c43f3020320945c05e6f076da32355461594f0f401c5f5b45f205adc806dd03c005d040028074d05000c3a67a86c82600a4a05800100001001809da21f9810b80bcde0edb4646aa8c2b29e1e8038beb68, 0x10eccc4f2ad004000020030320942f3783b6d191aaa31700292a80100200001804be20540c8250bc76da302d6e4de02b00d4208d551887da3b6521801c161f0c409d148b4a1f0025580176bee03a410c0080000802401deb, 0xbc1197b8910d3b44edb4646a6edbc05653c2e15181201a0b5b92116e621d0ca0805f764050a061eab53ddd801646cf4a646bd1b37f8fe016000020030bc76c7a34646ade02b29e01c5f5b45e912c95c05000006178edb46, 0x5461594f0f401c5f5b47020d21342ec737563b061814dfe05c000040061a76ced1276c06f61b6170179bc1db68c8d55185653c3d00717d6d17c816887432e7d56c090d046e8e46c33c331b680c00001001825bd80082194c, 0x122064128b80bcde0edb4646aa8c2b29e1e8038beb6800bc092523c01004034ed9da24ef212435214e980dec36c0b5b900dba0118c45a8c160080580c140132f4a5702f75c188767e602c000040060945c05e6f076da3235, 0xbd86d85c05653c3d00717d6d17c816a90c850fa9d008c0e4ec0800b0191d86a1a5098e7c14e0bb5002c00004006c042f0f43b6d191ab780aca780717d10e864cf36d1be3303080c0000100180987d81c0a8015eb8258f2f7, 0x170a8c0900d05adc908b73be7ba84f0023e60a705cc702000001804db21a7688016037b0db01904a179bc1db68c8d55182d0980a6d460b005026f980c00000c020150320942f3783b6d191aaa3487b652523c0d3b4400b01, 0xbd8064128b80bcde0edb4646aa8c2b29e1e8038beb68be46ec090874320323b05170c3a45a83c666cd9d8023140614640c35089132f91bbb375c3c2f302e00002003db3b4400b01bd86d80c8250bc76da3235376de02b29e, 0x6049ec5003d0cc02af485d5cc95c640b45d00d81000000800d80dec00410434ed136c2e02f3783b6d191aaa30aca787a00e2fada2f902d10e86769aad1d22806fe0f8d895c660963a94716d81b0000100180b4781a400b01, 0x8d6a1bc05601adc908a3553c0385c2a302421c26e5f0bab9b7a8c8168b8418814c0d36c7602100001001b01bd8cd8128020821a4db0b80bcde0edb4646aa8c2b29e1e8038beb68be40b5b900dba078043a1909b4729a068, 0x36c178edb4646a6edbc05653c2e15181205a21d0c80c02005f22046b5182c0101b66c0801080e1409ec8db5e8d833065386018000020030bc76da32356f01594f00e12c02970b02bd403800004006c041285e3b6d18169b6, 0x604c04dea0320942f0f42fa0b5b91db6f015806a9eba00045c2355468dcdb301670b86f4d5d0fc10601810000018020030260641285e6f076d1aaa31709540602a83c68c0700000800c0c82508202f6c869da200580dec, 0x5eb71166deabe605aa21a343a6e86e0f998582c0a1750360000c0090b4239f98170000600300400604c0380102ab983fa6700a064128b80bcde0eda355468dc7a17d6d01594f5f31e06cc5b81d57ec9b058120000180c004, 0xba0da05c015002bd6f9dd7ba581b2fae6bb41fee25c94ceb358be0748aac448817a8806d255f53d20c36aa9b05405c0001800c0100980300e0040add75cc1fd33e075620641285e6f076d1aaa30aca785c0f42fada122dda, 0x83c0e8062550200000201800c00c0481300e198080960320942f0f42fa0b5b91db6f015806a9eba005c3b0317f41040d0dcc1605c0001303001003003bd401c0c8250bc8d4ddb783b6a8c1702d6e415806a116e63d0bea9e, 0x98168188741d42a0760b703a0700f810000445db8170000100181300c01c0c8250bc005808b86f076d1aaa346f7cc0730c2fe0486e03ac16809a68120000180200302601c0c8250bcde0eda355462e2f986602025809017, 0x606009dea00e0040c825170179bc1db46aa8d1bdf301cafc082e112c0400000400c00c098070320942f015002c045c3783b68d551a37be6039861880217a82b087bd8bd72fae60fe99c02e07c122457bde96705fc09017, 0x277cc0381904a1784382d6f03d0bea353760045c1db5468ddb905601aa7ae801008a352f52106d086580dec02acc95fb0cc16b844b65f5cdb4cbf87f2362d133b5e0b40c43a0051783a8542d21d80701401602400003004, 0x800f01181000000c0200c02a0641285e6f076da323554690f6ca4a479b4400b01bd86d816b720ac035080463116a30582c0a6059562d202c000020036f0178edb460ac03416b724237cf7089e40a3dc0b00000806003003, 0x1a845b99f360484043a19170004db5f34aa0380500cda7078340a60140000c00300804c03007032095bc05e05adc82b00d3c03d0be9db53d740008b846aa8d1b8876037b2f9810c283529a0120d28f12a816018146fb36d, 0x1201c009b60320942f301170de0eda355468dc0800a618118dd82e05adc82b00d422dccf9df357f82c40302bd23d0bea9eba00aa0f08698c258333388180480000400c04c018070320942f235376de0edaa305c0b5b9056, 0x6e415806a116e6840008b846e3d0beb6853c6d980df3020c08f980a57ec33058461000499306614c05c15c45066028000136057a403815002bd703e094c4c580b896cbe05c002eabb370d73300b8805c0001800c01001813, 0x53c2e07a17d6d09140282d6e4035085d046e21d0cb01bd97cd5fb0c66582cc417fc202d03705a0620503a0a8dfa6cc5ba6e1580720182c096130342cc488360028000300100301300601c0c8250bc8d4ddb783b6a8c1702d, 0xbe791005079deac0d7307f4cf81f048175ef7a59c005da2104ea25501c02c060d40d00aa0f53414d644e58050000100c0130120180180a0f3bd40380102ac0d7307f4cf81d7ae095ef7a59c0170320942f3783b68d551856, 0x604c038016037b002b360320942f1db1e85f5b43780aca791aaa31717cf221d44aa95f0780a0000600200602600c0381904a1791a9bb6f076d5182e05adc82b00d422dccf02101e85f54f5d00022e11b8874320557a9b6, 0xac036f602d6e4821080155ea6d8948aa14d81f04af70200000300402600c0c007002c06f600566c064128b80bcde0eda355468dc7a17d6d01594f079014aff059c3c21b4d70dd7016028000030124f86f00b00001003018, 0x4203d0bea9eba0da043a1936d7cf76a005e4378058a63c64a5690bc6bc37db69cb0903514684c024fe0618e4beb3e005800c3b108090000300180201300601c0c8250022e02f3783b68d551a3757e70f05b01618014052db, 0x1b002c001b3daa5d40b80000611843a1916f8510f0802ea8b4491231c930c0a00000804c0300303001c00b01bd80159b01904a2e02f3783b68d551a3757e70f69dd7bc775705b0c014b6c2b00d05adc9041bb05c845b99e0, 0xbc3d0be8876f08651a9bb05a76db405653cdc806a10020b485e35e1bedb55600b002c06f600566c2e151a3757e70f69dd7bc775586046c160296da0805c845b99b6be60c6f101402e418090d4a3872c534c63000a808acc, 0x804c0c00301201c0c8250022e02f3783b68d551a3757e02d708f42fa21d0c9bb05ada02b29e6e4035080105a42f1af0df6db82c0280a5b6c06f620805c845b9dd036c72c1e0a680ec08080000080600301300601c0c825, 0xac03400b01bd817816b724108405c1db46aa8d1b9b6be6afd8660b016b840801114c120328d409880805000030018020130060240c8250022e02f3783b68d551a3757f82c7a17d05adc82b00d53d7418107e80e04400006, 0xacccdb92a301a0b92aa110193c41500a00004f70e1500e0000980300801803819002095808b80bcde2f61db05a8d42b3725460341721100acd90400ada3b652acf10180a80280000804c0c00300c014052db00e06412b78, 0x1ef31b2e1f30ca4a59c2d2c20ab05e1566bc37db69cb1e29054690397381d4a0050000180200302601403e44c8a0641285e6f076d1aaa31700292ac1e0180280000600800c09ed9da2064008256022e02f378bd876c16a35, 0x83c5b570b7398d7a8f98020000180201300606002807c899140c815002095809b6170179bc5ec10e3d0ed82d46a1599989e4325f5b92a3376a7806b6805c8dd08a103c0dcc052bf61982ce184631000b0782abed84a0f16d, 0x178d788ca0206ed34491230bb30eec95f014000098053bf74723ed7c90cd726288a9a13d9c65100e0000200300c01409818c899140c80104ac04db05e6f17b00f1db05a8d42b335c1670db92a3376034250021360b90882a, 0x10e8645b04a3864a5692ac178559af1194040dd6bb4d7f02489186f2a57848000b0000100281300c00c0c01904a178ed8016022e1bc2355468dd8602d6e415806a101e85f5b401ec161294f1bbbd8cd45004d36d31894ad2, 0x46aa8d1bc016d021d0c9c34040de1bb4d7f08b437900bc20400000900800c0c0050260180c825002c040f5ec66a1787a17d05adc8edb780ac0354f5d0c162800102a01406a062e11708d551a378026ec172116e6c3108368, 0x46aa8d1bb0103d82c251bb10e864e1dec66a2800102a01406a062e101621aec8100d1757082eb08a02c000090080140c0030260180c8250bc0058081ec16128435e3bd8cd47a17d05adc8edb780ac0354f5d0141031708b8, 0x4c0280600791001007032004050256038c60f5ec03c28305b260040000980500c00c0101900209580dec03c2830580b64c8780d00a0140000281300c010048180060641285e1e85f416b723b6de02b00d53d740008b8, 0x47892b6c93b00e0640a80101c028129b65ea3501541e170179bc0873b60b51a856432dc95180d05c8dd2aa43422058160249e382434196a38db02880100004c0200600606406025170179bc2553b68d55180a00191403807, 0xe04008af50ff965872fb6437eae2dfb5e00480000a0277b0088000037cc080000180042380e00000409ee1018000042670160000080801000003b0101400000813dca01c000010a60080000600800c02813c8800b68869, 0x340000380336c01c000190060600725d03200007014ba80380000b019b4c0c8000160380901002c01c0b8050227fae42fb6429897d60464580d885c5bf7b8c058000020330b01700005000dee02c0000080cdd20500000b, 0x4c1bc0040000200180200e03000c0602adb3b442f3783b60b51a96d0acdc951d4a01a0b92ea119e20540001202a04800001db8070000080060180500403204c03c3edb33bc12e2329e214df5baa19c280d80002e0140189f, 0x18000030130140640f0080000080300a026064020070060300081a021b440d85e6f00b5560566e56a0068224200216913400c000040030040140981c0300380943edb3b44151a302b43e77825088150538601aa20807ae1, 0x70019220380000400208807000015036071ac01b0000340d1210380000681a24006c0000c14e0680000f024020df01500003311812000030a780f0000380191d01c000068180062d80700001800c9800d00002001cef, 0x3000c3900e000038019a801c0000781101cdf00780000400f5e0110000080d0120b603c0000e0180082a0020000228780e00004804010022944050000099700200001c01c098190080280ad0c0080000701b03803f6e80e, 0x3c0580c30203c0000bcbe02c0000e002018052e401e0000200a01c01966004000038060172de038000080186740600001000c128080000040381901401aaa80e00003c04009002040096df002000070096880240000e, 0x100780801600c00802028038028c10020000d80502e07103005000010010050343540100001c0180500b0180041c00100000403007012034018194bc00c000166040340000901a0685e809]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 11 11 2047 63 3500 101 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
