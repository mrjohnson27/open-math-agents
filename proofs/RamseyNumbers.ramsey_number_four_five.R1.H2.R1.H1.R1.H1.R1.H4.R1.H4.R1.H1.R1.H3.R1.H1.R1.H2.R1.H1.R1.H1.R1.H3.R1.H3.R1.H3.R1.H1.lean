import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x7a04b0006e04b0005e04b0003e04b, 0xd0630000b063000070630003e14b, 0x7c163000731630004506300025063, 0xc02d28b0c02728b1002d18b0007c363, 0x1402d48b1801b38b1804738b1001b38b, 0x496710005947100051471000494710, 0x5967100055671000516710004d6710, 0x55871000518710004d871000498710, 0x51a710004da7100049a710005d8710, 0x4dc7100049c7100059a7100055a710, 0x49e710005dc7100055c7100051c710, 0x5a4710005207100051e710004de710, 0x568710005e671000526710005e4710, 0x5548100051481000494810005aa710, 0x5568100051681000496810005d4810, 0x518810004d881000498810005d6810, 0x4da8100049a810005d881000558810, 0x3dc810005da8100059a8100055a810, 0x59c8100055c810004dc8100049c810, 0x520810004e08100049e810005dc810, 0x5e681000526810005e4810005a4810, 0x51491000494910005aa81000568810, 0x518910004989100051691000496910, 0x49e9100051c9100049c9100049a910, 0x526910005e4910005a4910004a0910, 0x49ea10005d6a1000516a1000568910, 0x5e4a10005a4a100051ea10004dea10, 0x5aaa1000568a10005e6a1000526a10, 0x5e4b10005a4b1000520b10004a0b10, 0x5aab1000568b10005e6b1000526b10, 0x55ac100051ac10004dac100049ac10, 0x5e0c1000520c10004a0c100059ac10, 0x5e6c1000526c10005e4c10005a4c10, 0x4ded100049ed10005aac1000568c10, 0x526d10005e4d10005a4d100051ed10, 0x49ee10005aad1000568d10005e6d10, 0x560e10004e0e100051ee10004dee10, 0x5e6e1000526e10005e4e10005a4e10, 0x526f10005a4f10005aae1000568e10, 0x5a5010005aaf1000568f10005e6f10, 0x5ab010005e701000527010005e5010, 0x4d46180045461800569310005ed210, 0x596618004d66180045661800514618, 0x59a618004da6180045a61800458618, 0x4606180059c618004dc6180045c618, 0x568618005e66180056661800526618, 0x454818005ec618005ea618005aa618, 0x4d6818004568180059481800554818, 0x45a818005588180045881800556818, 0x55c818004dc8180045c818005da818, 0x5aa81800568818005e681800566818, 0x5d491800594918005ec818005ea818, 0x5d6918005969180055691800516918, 0x4da9180055891800518918004d8918, 0x55c918004dc9180059a9180055a918, 0x59e918004de918005dc9180059c918, 0x568918005e691800526918005a4918, 0x596a1800556a1800456a18005aa918, 0x5aaa18005e6a1800566a18005d6a18, 0x5aab1800566b1800460b18005eca18, 0x5e6c1800566c180045ac18005ecb18, 0x526d180045ed18005ecc18005aac18, 0x45ee18005aad18005e6d1800566d18, 0x5e6e1800566e1800526e18004dee18, 0x5eb3180056931800567018005aae18, 0x4d45200049452000454520005ed518, 0x5d6520005965200045652000514520, 0x45a520005985200055852000458520, 0x49c5200045c5200059a5200055a520, 0x59c5200055c5200051c520004dc520, 0x5e4520005a452000460520005dc520, 0x568520005e65200056652000526520, 0x454720005ec520005ea520005aa520, 0x59472000514720004d472000494720, 0x458720005167200049672000456720, 0x5da7200049a7200045a72000518720, 0x59c7200051c7200049c7200045c720, 0x566720005e4720004607200045e720, 0x5ea720005aa72000568720005e6720, 0x5549200051492000494920005ec720, 0x5569200051692000496920005d4920, 0x5589200051892000498920005d6920, 0x55a9200051a9200049a920005d8920, 0x55c9200051c920004dc9200049c920, 0x51e920004de9200049e920005dc920, 0x56092000520920004a09200055e920, 0x5e692000526920005e4920005a4920, 0x496a2000456a20005aa92000568920, 0x49ea200045ea2000596a2000516a20, 0x566b20004a0b20005eca200051ea20, 0x59ac200049ac200045ac20005ecb20, 0x526d200045ed20005ecc20005dac20, 0x51ee200049ee200045ee20005ecd20, 0x4e0e2000460e20005dee200059ee20, 0x5ed220005ece2000526e20005a0e20, 0x454628005ed520005eb32000569320, 0x496628004566280051462800494628, 0x45a628005186280049862800458628, 0x49c6280045c6280051a6280049a628, 0x520628004606280049e6280051c628, 0x56862800566628005e4628005a4628, 0x454828005ec628005ea628005aa628, 0x594828005548280051482800494828, 0x4d68280049682800456828005d4828, 0x498828004588280059682800556828, 0x45a8280059882800558828004d8828, 0x59a8280055a828004da8280049a828, 0x4dc8280049c8280045c828005da828, 0x49e8280045e828005dc8280055c828, 0x5e4828005a4828004a082800460828, 0x5aa828005e68280056682800526828, 0x496a2800456a28005ec828005ea828, 0x49ea28005d6a2800516a28004d6a28, 0x5e4a28005a4a280051ea28004dea28, 0x460b28005eaa2800568a2800526a28, 0x5a4b2800520b28004e0b28004a0b28, 0x5eab2800568b2800526b28005e4b28, 0x51ac28004dac280049ac280045ac28, 0x5a4c28004a0c2800460c280055ac28, 0x5eac2800568c2800526c28005e4c28, 0x5a4d280051ed280049ed280045ed28, 0x5ead2800568d2800526d28005e4d28, 0x51ee28004dee280049ee280045ee28, 0x4e0e2800460e28005dee280059ee28, 0x5e4e28005a4e28005a0e2800520e28, 0x5a4f28005eae2800568e2800526e28, 0x5e5028005a502800526f28005e4f28, 0x5eb32800569328005ed22800527028, 0x4d47300049473000454730005ed528, 0x456730005d47300059473000514730, 0x59673000516730004d673000496730, 0x4d87300049873000458730005d6730, 0x4da7300049a7300045a73000518730, 0x49c7300045c7300059a7300051a730, 0x4607300051e7300049e7300051c730, 0x5e673000566730005e4730005a4730, 0x5ec730005ea730005aa73000568730, 0x516a30004d6a3000496a3000456a30, 0x4dea300049ea300045ea3000596a30, 0x526a30005e4a30005a4a300051ea30, 0x520b3000460b30005eaa3000568a30, 0x526b30005e4b30005a4b30005a0b30, 0x49ac300045ac30005eab3000568b30, 0x460c300059ac300051ac30004dac30, 0x5a4c3000520c30004e0c30004a0c30, 0x5eac3000568c3000526c30005e4c30, 0x5a4d30004ded300049ed300045ed30, 0x5ead3000568d3000526d30005e4d30, 0x59ee30004dee300049ee300045ee30, 0x5a4e30005a0e3000560e3000460e30, 0x568e3000566e3000526e30005e4e30, 0x526f30005e4f30005a4f30005eae30, 0x569330005ed23000527030005a5030, 0x516a3800456a38005ed530005eb330, 0x59ea380051ea380049ea380045ea38, 0x45ac3800560b3800460b38005a4a38, 0x4a0c380059ac38004dac380049ac38, 0x51ed380049ed380045ed3800566c38, 0x460e38004dee380049ee380045ee38, 0x5eb33800569338005ed23800560e38, 0x460b4000496a4000456a40005ed538, 0x460c40004dac400049ac400045ac40, 0x45ee400059ed400049ed400045ed40, 0x460e40005dee400055ee400049ee40, 0x5e0e40005a0e4000520e40004a0e40, 0x5ed540005eb340005ed24000526e40, 0x49ea48005d6a4800596a4800516a48, 0x5e4a48005a4a480059ea480051ea48, 0x5aaa4800568a48005e6a4800526a48, 0x5e4b48005a4b48005a0b4800520b48, 0x5aab4800568b48005e6b4800526b48, 0x55ac480051ac48004dac480049ac48, 0x520c48004a0c48005dac480059ac48, 0x5e4c48005a4c48005e0c4800560c48, 0x5aac4800568c48005e6c4800526c48, 0x5a4d480051ed48004ded480049ed48, 0x568d48005e6d4800526d48005e4d48, 0x51ee48004dee480049ee48005aad48, 0x5a4e48005a0e4800560e4800520e48, 0x568e48005e6e4800526e48005e4e48, 0x526f48005e4f48005a4f48005aae48, 0x5a5048005aaf4800568f48005e6f48, 0x569048005e704800527048005e5048, 0x5e4b50005a4b5000569348005ed248, 0x568b50005e6b5000566b5000526b50, 0x5a4f50005ecb50005eab50005aab50, 0x5e6f5000566f5000526f50005e4f50, 0x5ecf50005eaf50005aaf5000568f50, 0x5ed550005eb35000569350005ed250, 0x56705800527058005e5058005a5058, 0x5eb058005ab05800569058005e7058, 0x5eb35800569358005ed258005ed058, 0x526d60005e4d60005a4d60005ed558, 0x5aad6000568d60005e6d6000566d60, 0x5e5060005a5060005ecd60005ead60, 0x569060005e70600056706000527060, 0x5ed260005ed060005eb060005ab060, 0x5a4f68005ed560005eb36000569360, 0x5e6f6800566f6800526f68005e4f68, 0x5ecf68005eaf68005aaf6800568f68, 0x5ed568005eb36800569368005ed268, 0x566f7000526f70005e4f70005a4f70, 0x5eaf70005aaf7000568f70005e6f70, 0x527070005e5070005a5070005ecf70, 0x5ab07000569070005e707000567070, 0x569370005ed270005ed070005eb070, 0x569378005ed278005ed570005eb370, 0x569380005ed280005ed578005eb378, 0xa90620109906201005ed580005eb380, 0xa946201099462010b9062010b106201, 0xa988201099882010b9462010b146201, 0x9c883010b4e22010b9882010b188201, 0xbd083010b5083010ac883010a488301, 0xa9ca3010a1ca301099ca301091ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0xa48e30109c8e3010bd0a3010b50a301, 0xbd0e3010b50e3010b4ce3010ac8e301, 0xaa0c4010a20c40109a0c4010920c401, 0xb50c4010ac8c40109c8c4010ba0c401, 0xac904010a49040109c904010bd0c401, 0x9a4e5010bd104010b5104010b4d0401, 0xb50e5010ba4e5010b24e5010aa4e501, 0xb2506010aa5060109a506010bd0e501, 0xb5106010b4d06010ac906010ba50601, 0xb2507010aa5070109a507010bd10601, 0xb5107010ac907010a4907010ba50701, 0xbd229010b5229010b4e29010bd10701, 0x734831107308311062c831106288311, 0x62ca3110728a31106a8a3110628a311, 0x734a3110730a311072ca31106aca311, 0x9b543110bb143110ab1431109b14311, 0xab9431109b943110bb543110ab54311, 0x9b163110bc1431109c143110bb94311, 0x9b563110bb163110b3163110ab16311, 0x9b963110bb563110b3563110ab56311, 0xbbd63110abd63110bb963110ab96311, 0xb3d83110bb983110b3983110ab98311, 0xbb9a3110b39a3110ab9a31109b9a311, 0x6a8c4110628c4110bc1e3110b41a311, 0x72cc41106acc411062cc4110728c411, 0x9b144110834c4110734c4110730c411, 0x73544110bb144110b3144110ab14411, 0xbb544110b3544110ab5441109b54411, 0x9c144110b3944110ab9441109b94411, 0xbb164110b3164110ab1641109b16411, 0xbb564110b3564110ab5641109b56411, 0xbb964110b3964110ab9641109b96411, 0xab9841109b984110bbd641109bd6411, 0xbbd84110abd84110bb984110b398411, 0xbb9a4110b39a4110ab9a41109b9a411, 0x9b14511073145110b41a4110ac1a411, 0x73545110bb145110b3145110ab14511, 0xb3545110ab5451109b5451108354511, 0xb3945110ab9451109b945110bb54511, 0xbc145110ac1451109c145110bb94511, 0xb3165110ab1651109b1651107316511, 0xab5651109b56511073565110bb16511, 0xab9651109b965110bb565110b356511, 0xbbd65110abd65110bb965110b396511, 0xbb985110b3985110ab9851109b98511, 0x9b9a5110bbd85110abd851109bd8511, 0xac1a5110bb9a5110b39a5110ab9a511, 0xac1e51109c1e5110bc1a5110b41a511, 0xab1461109b14611073146110bc1e511, 0x9b54611073546110bb146110b314611, 0x9b946110bb546110b3546110ab54611, 0x9c146110bb946110b3946110ab94611, 0x9b16611073166110bc146110ac14611, 0x73566110bb166110b3166110ab16611, 0xbb566110b3566110ab5661109b56611, 0xbb966110b3966110ab9661109b96611, 0x9b986110bbd66110abd661109bd6611, 0x9bd86110bb986110b3986110ab98611, 0x9b9a6110bbd86110b3d86110abd8611, 0xac1a6110bb9a6110b39a6110ab9a611, 0xbc1e6110ac1e6110bc1a6110b41a611, 0x9394419093544190835441909314419, 0x9356419073564190b31641909316419, 0x6a8e5190628e5190a39a41909396419, 0x72ce51906ace519062ce5190728e519, 0x73145190834e5190734e5190730e519, 0xb316519073165190ac145190bb54519, 0xbb965190a396519093965190bb16519, 0xbb9a5190a3985190bbd6519093d6519, 0x83547190bb147190ab1471909314719, 0x9316719073167190ab9471909354719, 0xab96719093967190ab567190a356719, 0xbb9a7190a39a7190939a7190bb98719, 0x729062106a90621062906210941a719, 0x7310621072d062106ad0621062d0621, 0x7314621083506210735062107b10621, 0x73546210bb146210b3146210ab14621, 0x9b946210bb546210ab5462109b54621, 0x73166210ac146210bb946210ab94621, 0x9b56621073566210ab1662109b16621, 0xab9662109b966210bb566210b356621, 0xb3986210ab986210abd66210b396621, 0xbb9a6210b39a6210bbd86210abd8621, 0x7b16821083548210ac1e6210bc1a621, 0xab5682109b568210735682109b16821, 0xabd88210b39882109bd68210bb96821, 0x62d27290729272906a9272906292729, 0x731272907ad2729072d272906ad2729, 0x7314729083527290735272907b12729, 0xab5472909b547290bb147290ab14729, 0xab9472909b947290bb547290b354729, 0x9b1672907b167290bc147290ac14729, 0x9b56729073567290bb167290b316729, 0x9bd67290ab9672909b967290b356729, 0xabd87290b3987290ab9872909b98729, 0xb39a7290ab9a7290bbd87290b3d8729, 0x9b14929073149290bc1a7290bb9a729, 0x73549290bb149290b3149290ab14929, 0xb3549290ab5492909b5492908354929, 0xb3949290ab9492909b949290bb54929, 0xb4149290ac1492909c149290bb94929, 0xab1692909b16929073169290bc14929, 0x9b56929073569290bb169290b316929, 0x9b969290bb569290b3569290ab56929, 0x9bd69290bb969290b3969290ab96929, 0x9b989290bbd69290b3d69290abd6929, 0x9bd89290bb989290b3989290ab98929, 0x9b9a9290bbd89290b3d89290abd8929, 0x9c1a9290bb9a9290b39a9290ab9a929, 0xb41e9290ac1e9290bc1a9290b41a929, 0x729283106a92831062928310bc1e929, 0x7312831072d283106ad2831062d2831, 0xab14831073148310835283107352831, 0xbb548310ab54831083548310bb14831, 0x73168310ac148310bb948310ab94831, 0xb3568310ab5683109b568310bb16831, 0xabd68310bb968310ab968310bb56831, 0xbb988310b3988310ab988310bbd6831, 0xbb9a8310ab9a8310bbd88310abd8831, 0x73149310bc1a8310b41a8310ac1a831, 0xbb149310b3149310ab1493109b14931, 0xb3549310ab5493109b5493107354931, 0xb3949310ab9493109b949310bb54931, 0xbc149310ac1493109c149310bb94931, 0xab1693109b1693107b1693107316931, 0x9b56931073569310bb169310b316931, 0x9b969310bb569310b3569310ab56931, 0x9bd69310bb969310b3969310ab96931, 0x9b989310bbd69310b3d69310abd6931, 0xabd89310bb989310b3989310ab98931, 0xab9a93109b9a9310bbd89310b3d8931, 0xbc1a9310b41a9310bb9a9310b39a931, 0x6a92839062928390bc1e9310ac1e931, 0x7312839072d2839062d283908292839, 0x8354839073548390bb1483907352839, 0x731683909c1483909b948390bb54839, 0xb35683909b568390b31683909b16839, 0x9b9883909bd683909b968390bb56839, 0xb3d88390abd883909bd88390b398839, 0x73149390bd1a8390b41a8390b39a839, 0xbb149390b3149390ab1493909b14939, 0xb3549390ab5493909b5493907354939, 0xb3949390ab9493909b949390bb54939, 0x9b169390ac1493909c149390bb94939, 0x9b569390bb169390b3169390ab16939, 0x9b969390bb569390b3569390ab56939, 0x9bd69390bb969390b3969390ab96939, 0xbb989390b3989390ab989390bbd6939, 0x9b9a9390bbd89390b3d89390abd8939, 0xb41a9390ac1a9390bb9a9390b39a939, 0xb3149410ab1494109b149410bc1a939, 0xb3549410ab5494109b549410bb14941, 0xb3949410ab9494109b949410bb54941, 0x7b169410ac1494109c149410bb94941, 0xbb169410b3169410ab1694109b16941, 0xbb569410b3569410ab5694109b56941, 0xbb969410b3969410ab9694109b96941, 0xb3989410ab989410bbd69410abd6941, 0xab9a94109b9a9410b3d89410bb98941, 0xb41a94109c1a9410bb9a9410b39a941, 0x5a102000521020004a10200042102, 0x5b9020004b9020006a10200062102, 0x541020004c1020006b90200063902, 0x6d10200065102000649020005c102, 0x5a182000521820004a18200042182, 0x4b182000431820006a18200062182, 0x6b182000631820005b18200053182, 0x639820005b9820004b98200043982, 0x5c182000541820004c1820006b982, 0x5ba020006d1820006518200064982, 0x542020004c2020006ba0200063a02, 0x6d2020006520200064a020005c202, 0x4c3020006bb020005bb020004bb02, 0x6530200064b020005c30200054302, 0x5c382000543820004c3820006d302, 0x4210a0006d3820006538200064b82, 0x6210a0005a10a0005210a0004a10a, 0x5290a0004a90a0004290a0006a10a, 0x4c10a0006a90a0006290a0005a90a, 0x6510a0006490a0005c10a0005410a, 0x5218a0004a18a0004218a0006d10a, 0x4c18a0006a18a0006218a0005a18a, 0x6518a0006498a0005c18a0005418a, 0x5c20a0005420a0004c20a0006d18a, 0x4c28a0006d20a0006520a00064a0a, 0x6528a00064a8a0005c28a0005428a, 0x5c38a0005438a0004c38a0006d28a, 0x4c2120006d38a0006538a00064b8a, 0x6521200064a120005c21200054212, 0x5c292000542920004c2920006d212, 0x4c3920006d2920006529200064a92, 0x6d3920006539200064b920005c392, 0x64a1a0005c21a0005421a0004c21a, 0x5431a0004c31a0006d21a0006521a, 0x6d31a0006531a00064b1a0005c31a, 0x64b9a0005c39a0005439a0004c39a, 0x543a20004c3a20006d39a0006539a, 0x6d3a2000653a200064ba20005c3a2, 0x64b2a0005c32a0005432a0004c32a, 0x543aa0004c3aa0006d32a0006532a, 0x6d3aa000653aa00064baa0005c3aa, 0x653b200064bb20005c3b20004c3b2, 0x3c000000240000000c0006d3b2, 0x94000000840000006c00000054, 0xcc000000c4000000bc000000a4, 0xdf400000de4000000f4000000e4, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xf1c00000f0400000ef400000e94, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xfec00000fe400000fdc00000fd4, 0x10140000100400000ffc00000ff4, 0x1054000010440000102c0000101c, 0x108c00001084000010740000105c, 0x10b4000010ac000010a400001094, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x1154000011440000113c00001124, 0x1194000011840000116c00001164, 0x11b4000011ac000011a40000119c, 0x11e4000011d4000011cc000011bc, 0x121c00001214000011f4000011ec, 0x124c000012440000123400001224, 0x12740000126c000012640000125c, 0x12940000128c000012840000127c, 0x12bc000012b4000012ac0000129c, 0x12dc000012d4000012cc000012c4, 0x132c00001324000012ec000012e4, 0x134c000013440000133c00001334, 0x136c000013640000135c00001354, 0x138c000013840000137c00001374, 0xf5000000ee000001cd0000139c, 0x2ad0000015d0000023d00000105, 0x3fe0000031d0000038d]
private def sub_c_0_0 : List Nat := [0xd27a6b49800e001474c000e0ee2b4b800e002974b000e01a5031695001a4f80699d2800349effe0fa6349800d27c177f697d2600349f06e07a5b49800d27c177f695d2600349f06e07a5349800e0fbff49e93001bfda7f08, 0xd0c00383e94716e316ee9a001a6780694d4da6400699dffc1f52e99001a6782f03d49a6400699e0dbfb51e99001a6782702d45a6400699e09c0b50e99001a67836fed41a6400699e0bc0f4fe99001c1f7fe9ed320034a700, 0xc438400707d35c077ff00714191a78300a2e1028800dffc074d707d0da51a7864715a307095968a38400686e0bc1b45e86001a1b82f06d15a1800686e09c0b44e86001a1b82702d11a1800703dfda1b43e86001c0f7f686, 0xd1cdc1b70c9d3200070b50d1c001bdb4c0ada340069a5bda30006866cba2b48e90d1600070e8ed1400070e86d1ba1800700061a2400707d35c07806ff714dd83203069fa20000e1d33aa343800d27a674a700d37a9c70851, 0xd2fa980069a1c9a94003757066f752000d3ee09bd033272881a76a3001bff80e9ae0fa51a786471456750b45173a8800700d28188acb4dd42003808530a6003808a6d4000380e9a0c9a7c0069a2b7a780034669c2eb4d800, 0xdddc29bde200014b8546e0d38bff0f001a50acf0e001a9f4af08d3faa1c137ae122d932b57e17a39be91d6efc30dc70d000385ad70c0003878570b000d81b1a7ee1400380832e120034a2ddd5000070b51d4e003460e5, 0xd3fc48af36d6ced35a297e0a62e5b7382e26d238b122e2e0038a7156efc58007000624dda7715001c034a0632b4d3b8a000d0ed87549386ddc4c000e16c2d840069a2bbc4800695e11a7f543826f4db90fea3706dd788711, 0x23da38acf164fc00070f1ce380038003168cd288f9376a1c7000718d3fa5f5069b68cd39a61592fba3b8d800e01a5031159d42d145d959001c6419b5fe3400070b5f6be00380031e3200384343d2ba7b4bf18001a57846a0, 0xaa0034b346695c7b8f000d2a5688e71dd11a249bb8470a6fb8f0001c2d578e800d28568ad00020a413546956efc21a2b49d3fa838727ed1dc2540033273c2da76a5174dd5a6121e160034bea86eedd1afa7e6c4415a2348, 0x174d9db68cb2b8e0dbba80502d8b85800e17a5f4f904687a7b8ff08d18dec658cd6e6570bf377d1a4e5c235fd13c8000708d4fc7b4ae97d19a588210568ed0da997c69c2e9bd8cd6e6155a611e6ea4e09db62e3e00380855, 0xa86eda4367694ddc827213260038c69fd2fa575071ae37c834770ed44d15a6105e43c8b9080068cd2891722001bff80b4f14cd209e17f6ead1472f210004e5ba35f23fc7385f2000041082f0bd2fa334fb43d3dc7f900b8, 0xd442db476a36efa9352ea668bc3787f0d001c3b5437dd2bc235069fe1ee09bd36ee23c24c9ea36e0d1066ea56c9c3c006a86fba5784264e2e64d0fb75706a614bf10d46db9b8f0e32600132695e11a834fea86e8e08c9853, 0xd2ba5f46383e49c9400695d2fa31bab61d11a24de384e480034af08d3fa8029b826f487d32b7de1ad61a2193e23c5dbbb4e245c8c007000a5c5c00708d3ee0b51833e44d38bfb456e233b88800d2bc234fb7a4cadf5c121f, 0x1c21a3e95d2da5f46726e51ca5baa00695c2f94000e11a574be8ce4dca38c71f196a05407296c433394800d2fa7f8437c708dc933035276d3394800e4bc9d4035fe500034ae88d12e102b1bc691c9c003836f688f93000, 0x6e7cac00695e55c3b47708d41aa1bdb4c1965fc9c36f68cd7c2972c001c001885270a1480069f170d9c29b826f487f9580069ad145cb7b19832db972a001a7f4be95d41a9f876a26a6d3082ea66a8decbf0cc6e2dc829f29, 0x385aab55001c074d707d29c003238a5ba299ad3556b9cb1000316eed54006945bad71a220023cd29bbb502b3c5796000d3fa5f4af29d4bcaf95383e1c32f476a3e40a5db9f20001a57846a0e55cadbdb4ce583346597f, 0xe59a5f90e95e5ad11a317d2b3a3b94000e11a81a43442ffc89a6b45177cb40069fd41c6b4bf20690d11aaf226b4564c9686d1fa2b96000d3fa5f54377d409f819a806aad85a235ad0da3b4517ed1ed390f35a0005678b35a, 0xe5edf5a70ce278d89a972ce61cc40015a6ee4ddb03610684f1a2730001c041a034001a5792a81709a6343e97d19ca39372ce4fcbb978006c1aa5b0ea76a44eb970001c2d49a90001c2d81b0000d3438b96000e51a7f5071a, 0x69cd8001fe403cd39a8001c2d739a000d3fc234b731e3cd1b9934bd3c47cbf6a768ed4881f33001a7f84731d18995be9bed49c750f9b86bfa1f960b6e5dcc800695d11a24df38437c0034b34ae17c974ae976eea0540384, 0x7082eb9ce8de7400070f39e720034d17e23cd19a735c174391bd8cd196dcf9c800d3fc234b34768647da768c400dd74af1d6be7f89c37606ad21a60bae700034ae97d1841071f2ce6bc9393b766c0a079b710e6e001bab48, 0xd2baa35073c20a335a2b4970a48f90ea36e614f9e000688d20be97e4006f5ab73be780034be95e11aa1b9b7d70a14d1037ae7600384695d2fa7b9bf3ae71c7f93f37001a334ff0868ed0f4ae96d3c47da7738d11a279a9fe, 0x697cc74f737e78e0f4c687e7bc7c8273ae460034be9fe11cd5bb73d06bcfb9e800690d108f73e001a5f4469fe5cd1f9673d001a5f4637b706e11be222e780039be9fd41cf0823446905f4bf20037bcedba737001cdf4fe97, 0xe65ce78c103209cff9173900041384695d2da5da368cd3cdd5a58b66f7cf5a60350ace139f8002784e9b273d001c234ae97d2dc7f96347687ce79c800d2ba5f46696d1ba674de9e2b8dbf91f32001c8f4be8cd3fccb99f08, 0x1aa34be9fe11d01a570b1c7c95a3b433fe5739f11e068d5f9f000d2ba5f4f68cd2cd3ba0f426bfa25b1105e4eded11b79e6c0d08f34423c0014027f6f3d0800695d2fa3392b83196335b9f41001c034a063e8000384696, 0x193d0c00695e11a81a66a86fa578bff4169dd08006a8d2bc234f8547040cdbbf17d40d33526a3271c39b7741001a57846a0699a7f5437b530a5db8b82271a8dbaf10d4600384695d13a2028b84d25a2f9cf35e69cc79f739, 0x6884f1bef111941539113c001a81a2348d3fd138c8336c2dd1c113c375d1429f266e7c489e0000a86eda50cae16d6ba2800d40d11a469fd2fa579172d16e565bd053194dcf8917de4cdaba1a1e6e8d85407440006e9a4721, 0xe920034af08d40d335437d69c5ff51ea669048b913776b5d1fa400027840c8269fd2fd1dc1709066a03a334ad49d1c0013c207a7f4ba97e8add384a80e8ce0fa38001c3d13a3000208395b270ae880034fe97d2baa350348, 0x43dc75b5000e95a5f4ff08e3dcc4821bee97d3400695e1dc2351345d3fd275374a6f6e17a6220e94001c137a440880000c952fd2fa60006fae179474b001a57876a2d47d2800708d3fa5fa174968bd24006a86fbd2353741, 0x2fc5fda6e95e3da5f4768ce58dd753f3de9e0039c72c209cbba7000e11a5744739e6bcdfa6800e9baa3a07142b5a5f4db46d18def85b6ae6e001b57376d4001b53436962ddb5000d3fa834bea82b3a38820b7690dab88192, 0xd38649a4b4d6fa6e34ef50e462e5b7b86ea3d48003526c24eba8800e11a7f4bea86fba83a4f48698151c1713ea0003541926fbd08dc70fd3800070e93d39a4c00708d2ba5b4bb7cd31a1fa6ea9e9dd3da9732e64001a3722, 0x70cd5800718d3fa5f5472170ba575034c2fbc48bfb7b68aa5c66371eac003aae9fd2fa81a674f2bcda9bdf4f001d51a570beaa0034fe97d50ddf8d13cea80038d34ae16d6b8d000e3bd4b47f53001c234fe97d51a4f8e9fe, 0xe42dddc2b56e36151c137ae12d5f52ea443ed31bd97d70c32d0f800d2baa34770ed42d1466371710a5d12386000df5c2a244480038c69fd2faa390b856efa57ab6a2d0da3b4517d23ed5b86709d1fa40dc357d22dc3490cb, 0xeadd5dba74f000e15bb9bbeae0013fa806c9d580069b69448fa3800d3fa5f54103d4bd2dab71be57a93908006efc6ba3f1b00087f54695e10d59bbea0d1c5f48eb4ce19c34dc2976e0d5800721e40d5800718d3fa834bea8, 0xe11a7f4bea8d409985db4ce5bd2b90f5817600394e9f2fbc4b47104eb0dd5c1920192d5dc1709eb00009d73d6c0d91a3719eb0001a73461762ec00708eaba7f4bea8d40d3750f4f4ca659bd348e99c845d747693a99baf26, 0xe9e65bac8ca70bd2fad103209d61a3708d2dd6c0013ce5fc23ad00032c800de9b8e2edef86722d183285bb7a194001b436b37bc41bea1e325c77ac8006fad3b8bf4f001a5798851371c7796800e11d57a7997176d245d800, 0x206394728001c239472800e01a537ff010c4d3c1935c208d914070a6ea39472800e11a80df122d44d314b000403d6c91352eb3d70cb7236fa6e14b71d7006f85cb4937c001a9759170650cb35b6fa6e3ae0001c2d6dad800, 0xd2faa3503486886f86570f70a32800695e11aa09e7286abc55aff0ae1e00349b61d3aa01bbb85371c280070fe84d7000052176d1872a96000df796f081cba838db48688488728006fbc234ff1bd2e6e14b749e1bd15ba70c, 0x43dc85c2b640a9c25c129600057b9413c32c00350348d3fa5f5471070bd51a20ca32dd65bdb7a2bdd70af000d2bc2350345d4cd23890530a8dbdb9722eb7d70006a82b2339bef5b001a5532b7b6fc57931b4deb2003aa69f, 0x6b8659b521e1740c9bdf44001a334be95e10195bbb85e95c8753758d4ed25a6356403c3419757064000708320640034d707e021905338a6e8d1019104e88d91baa8006400380e9a0ca1940069fd2fa57542966cad705d996, 0xeaad2b846abe17a5798f25e7dd65a46ac3220d5bb75d001c779a739e6fd6400753e73aaf55800d53aaba9800e65d1000732d3fa5f54695d42d374368aea7d10290bbe9fcc80074f1cbd3c0069fd2fa574368aea6a5b54365, 0x37a489bf34e326151bd37e001d7743f5eeaad2b8470bd2bcc74c725e7ce11a4035eba003a0696e9fc23878caebc0034fe97d51d2b8795ee1e003aef40d2cddf84719e37aa5be8caeba0035026669898db28cae43d6065000, 0xec1d840075dd3fa5f54695e9432ba7f49ebfd800037e4c7a1cc9b4eebfa5f4ff33e9bd3baf800d2ad7384345d402e5a4344245d7c0037dd2dc234fea00a9a5dbd70d326d10c9800d0ed9754f4de6fa7f5070f690d134bb7d, 0x6edccd1217c2fe0034be9fe11a31bda98709d9cbe13d2fed49a6035d48335ac97c001a31bda9852edc4bf69e698dc82af67001d8b46766001d934b765001c23b2000ec5ce3b1800d3fd3482738e700034be95e11d8800744, 0x6f7c439e800d51a5f4669fe10a639c71e68cb74ae6a7696d0f998b6698a600073de44dd7998001c2b756e800d29c1d6eb8a716388ae3505ba00354697d3ed21a2200e44d1c71a98001d8384696ebba574bf3868dd378e9fe, 0xed0d97b6000e6499931b656d4d94006a8e81a5c288bbd19c75bde8f6d5c7b4368a6d4003b5e8aed60034376b001d938f76a001da14c769001d9f84768001cc79917fe7bd9c0075de6ba574b725d2edd940835445a31a4298, 0x1c1dc538beece2c007015e4ce0adaa159cb783234b46096932547eec003b1774eea0034d2ceee8003b42ddee6003b8b76ee40034af08ee2003b2056ee0003b2768edddbc00696d2a7f94c37606bdb800768ec4573b6800, 0x6b3c6f43721e320cdbee8ad4fd638eb74705a3fa1b4ce4c995242bb88d5812977a001a695dabb001a51662cc001c044e09c000cdd9ce4fef200184b07c73de000627c42c9bbb800c2fddf0b800c3185979777001dc5c5f76, 0xef40018be4fef5c234ae96e63def4bb7c695cfb46698e1638facb75690d0f8c0350ac573be3766f6d388da65490db22025cef4001b868b271a49aff7c001c004af7b000c5f27b25caba7f50754eaa2734bf0be81a5b50acc, 0x29e5d2baa8551561244a0e5140038270641c8380070550aa1400575a3a84aba800e09c1909212001a68a794f001c13830140280034d14728e0034fe8ce6dc7f8c73fefa001b0751ea20034d2d45a80034a2c1582003bd732, 0xe96e151275a6eda57a57081952240032562f9576bec2e9faa3a02c1e29a5c28b4ed0da7d6a71d5ba573457083fda3cdc6a76c0d2da1f7bd30dd92c751efa2db9e20024478064c0d698dc4d79ea0ab429c0947028981ef934, 0xd51d034be8cd3fd37a76a968cb74ae6a7e5dccf4ca8a000df931b7debedab4b708ea5d274fea00a8875a4735d2ee09001e0599d0784abb6f1410fb748000d38be6956b9d21a2b6a000a293326332edaa44f17e5a2ed45000, 0x6e8e0b4bf4aeb1225beb5e23a14fa62cc699a6793265491a9ab03494b86ddc072d001ca481c89001d74cbf40ebdd20cb800ebaa63a474f32e2ee44f2d32e00380e9a0b81700070110a2140077a515d7545000ef4a2b43f48, 0x49046e2036c4b9d68005f2bc4c27a7000eeec5fbc631ef38fd9c748c9fd2000337c7f88719b09c638d98ce45515d200028a10a170cbf32e5bd55a5708e17cc5a473e51400399740d2cddf8471ae320cf4ff54e3641081f1d, 0xe09c1904208001c1938270001c044c899000c5f27f32eb5d034b377e100cf4fea0ea9c6dc172d6fbd315df26eb400399317c9fd55a5708e17a5798f7be4ba5dbe73e1c7a334c759690d0f8c03510a158ae3766f7df1a7265, 0xb0830c5642faaa071095a1158001060ac8f02b00064f64b61099bc128f42a8e2c6b080034a2c658c0036bec24762b6aaa0c1591e3bf0001c31e23c000e07c10568ad001c111da3b001b5f616ad4e083ad0a080390bfbd000, 0x6219e856000c54c5f1164f64b89b1b628dafd6bae9970cba8042899e11d374ae96e3ba5cff37606bc95bab83d49ce1001e00aa8938f34668f03560aaad0cb74ae0c93ec6c4f568ad4ed81a5b5dd1e2d931a58702053bd77e, 0x542a84002123102ba31674001c0f820ae15c0038170431062000703e082c458800e05c10c598b001c138321742e00061e74ce6cdec2000ce39c19c0c300188b142e3c54c5fbcdf2e9d8d98ce4f64b9545660c5e4baafb312, 0xe7bc234fea032dd6b4bb48689aa09174f69dd7c4587684b0d912a5b001c004588b001c0436f5a001b5d9c58442e2c4c5e74ebabcb56f602ffaa3a02c1531a5c32aa1e70aa9a315c69696eaad4344a96c0070444a8940069a, 0x3fcddb46317caa26d92de16438cb61375707a91001e0e44891a3c11582a61552dd2b83247f9ea0abde9b034bd32e5dc09b4184052c326c4f164d36000e07c14610c2001c004d89b001d7579338b09b5f56a173162c73a25b, 0x7ce5a88b800dfc5a8b5000eba5f34fe97d51a57a50cae93d3faf97c001d7571b17ef2ce3062ea5e5d3af9708e9ba574b71dd2e7f950f386ecd1936035444a60be2242f8003aef4de3bc234ae97e71c7b4368ad1e98f4b346, 0xd28b48be000e0024048000e01a502f05e001d758bae3ef2ce3062eacaac96f917ce6a45f84695d2dc974bb765020d51168c690a61bdf1022e0039ab2162fb5f6169fd4065b4bb48689aa34a9e0245d3e07b4e6b845c45be1, 0xbecc498867a5d59579af3de10d274fea032dd6b4bb48689aa0be2003c0489bef4f6e8d382a1bd6fdd7fa870906622dbd37b43ade1362bb461422a4c2538c78c678ae7249e00068cd2fa5784065690d10af122e24db536000, 0xf61ec0075d62eb8fbcb38c197c98cf4e5e57d989310cf4bab2ab25bc3a1598d84643b5c8b85e1209e3b0708e9ba574b71dd2e7f8f2e8c6ec5fd60a98a1c2501a9ef3d4dd60da0022e003811ef3de003aeb17be4c67a72f2, 0x690d11a4f080bcb19001e0245a7ccb75a6e9421a7369d2fc2419f40ebc64c2a37e6b9d43a0b7a4bda490ef124d8b28a83785a48c2b73e73c708cc794a49d440a8000d28528a5000e05c10c798f001a9f458b56aab4800701, 0xd42d78ff9c9eb0fcc883d6794540af800dfc57ca8000dfdc0888110000b8d8bf79e9cce3062f2beccc6f96d7eba96c8b8850b81eca817fe80a608b800ebac5fbcdf2633d39795f6624c433d2eacaac96f0e85643cd79ea78, 0x68ed0c428350adaacae77c6ecdef5634ed5296c07a48446936223794a4726b4ce729c442538ac001bfb8100f01e0034ae97d19a2393f356f7c5932a5b001cc9796d7d5bc2da5359d2c22f8469fd41d683b71a067a5c81b74, 0x5e4c4b090ac0017cafc32f4f000318df05c445c0062a62f8a314e22e90b8f6bf79be5d3b1b3216322b19c60cc60bcafb3126219e97565564a45f9915fea9c234ae96e6226f92e976f8d2b9f2c1d18a874c0e3eb2d239b687, 0xea9c234ae96e63a5da573e59fa31508e3e6cd1da1c1b2b8479abc44000bc99c1c93ea7fe75c1b000c9191e606d2002fc278c24d0988667630c232ae79c9ec9d65000c5179f0bdddc5388b157485c62b08bb0960f80efc278, 0x69e1503206d14cde91825a4c90a431800e64cdfb017fe9baa160acde3a7f8fa1e5a1dd240069459ab3400444e16d29ace9694fc234fea0eb5c68199036e8d7ac3444001618ffd86000bc99c1c93eafdec3000e0025a53800, 0xbc831e31bedde59ab106237e333b210c600179337594da592444e65d279af3d693c234fea032da5da4344d508009137de9edd1a775fea00cfa08314d818c0070006218c18800d29c0383effe02bc99c06312c295c6385, 0x6f8d2b9f2c159ba334c0e3eb2d2343b430adaacae37bd58d392ea4dad2b4000339642cdf6bec2ebbd279af3de11a7f50196d2ed21a26a84007dc9137de9ed3baf88b94fd060b06d57675682264001c08ea9d5001a696806d, 0xd3fc6819f1bd2e40dc137dd43d3343758d14da347a504b3129c6000642cdd327325a1c2da5359e81a5845ca7e33c238ee9fe340cf8de97206e09beea1e99a1bac68a6d1a3d2ea4d89499000732642cdfaa708d2ba5b98e97, 0x75a403bf000e07c10550aa001c0f8200e01c00380897ef400190b37e64e33aa708d2ba5b98e976f8d2b9f2c159ba334c0e3eb2d2343b430adaacae37bd58d3928259ad2e3000732642cdf85b4a6b3d034b08b94fc678471d, 0xc5179f0be29c458aba42e31597899beadc6b8c031e036429908bb69719d77a4f35e7ad278469fd41de8cb697690d13542003d0489bef4f6e8d382a37eebfd43848331161d9bd74143b05b8926c6f07d0c6b5587403855354, 0x6d1a3d2ea4d895e0000337672c87306d7d85d77a4f35e7ad278469fd4065bbfe97690d13542003ee489bef4f6e8d382a75fea0d7019ca76f5d0749416e249b15d9103aab49f3d0429be000069429a53400701119dfc005dd, 0xe81a5a53f08d3fa83bf876e340cf8de972063a9ba3826fba85af1ffe99d60f3368808974dfc4a8ca2ba32800e046fcdf80066ec87c07325a1c2da5359e81a5845ca7e33c238ee9fe340cf8de97206e09beea1e99a1bac68a, 0x673983c07328cbd5384695d2dcc792e976f8d2b9f2cdd19e074c0e3eb2d2343b47687c60428350adaacae77c6ecdef5634ed5296c07a5d6d95a523a138816c41502a001a6961781001cc99be3167398171ed7d5bc2da5359, 0x81ba66ec84905400380049092003817053506a00075d66ece7306d7d85cd79eb49e11a7f50196effa5da4344d50800fb9226fbd3dba34e0a9d7fa835c06729dbd741d2505b8926c576440eaad27cf410a6c65000cdd83e31, 0xe05c14d19a3001c0b8218530a0036bec2736e7879465001c0c790f2001c004508a000c1f18b3966fb5f61660055d7632f602ffc23a6ea8e80b378ee975307f8fa68ce71e0442b76a1cd1b8f035350754ae37570680391056, 0x580003aeae3bc40a983e31f00ce59bed7d85ab7b017fe11d3754740115c774ba983fc7d346738554215bb346e3c0d4ae6866eae0f5234b687a29000b61d5a3d31a4c8ca1c01c60b133034ea98534705290f8144b557c1000, 0xe6bcf5a4f08d3fa80cb697690d13542c04007dc9137de9edd1a70546fdd7fa87096f4933a0a1d576de0efd040dab1b1f60b5faa933c545458808c0566f07e080020e30b2d7c1800e05c10c0180001c13832024040034a2c0, 0xd2edf1a573ed19a6071f59691a1da3b43e302141a8562b9df1bb37b69daa52d9e401e975b62478802404ce3ec16bf4386787ea420e2bc7826437c2000dfdc088690d000b8ef102a630c1f18f80bf0be59cb2666fb0baef82, 0xdab1b1f60b5faa933c4e938a600cc50ba2c68ce2800e05c14cc198001c234fea0e13a5dba382d51d17abb7de964f3a1904e4da9b89345692d33871e4e8edc38e852e8a00399318bf17899cb2666fd5384695d2dcc445725, 0x66b848e28ac000715791c5000b8ef102a630c1f18f80bf0be59cb2666fb0bc1732f09c2da5359e81a5b8cf08e3ba7f8d033e37a5c81c896e8e09beea1580d79b011d0a7d33ac745e4cda34cea65769952eb4936ee0123d60, 0x62ec0ce2e20c56cdd8063338a0018bb01ef18cd9bf79bc37c1729c500185eeede7c518a7110ac600b8bbbde962fde2f8600ef38ff19b3863393f22a8a15800311629c5179eeee17c55d21718acbc5df983e31c6de02fc278, 0x590b200069a53aa740069456eadc005f4bdcccbc2800de5bd37a000debbd983ef8f0800132780c61e08001c56018859be27c72c1d45302c657c572df0becce59aaf8623982fc31a5e19e3bf00066fde7105e1be0b9545000, 0xe120cc45f4143b059362ac6f0634f70313bf7d3c2b305f1e1bc3abba1199f0929d5b09867054c3047b8006945b0b60002f15e98259be205cf89d78329cabe1c0075dd2faa3a7b7ed5aadd22552a108954eac8a79e180069a, 0x6058df196386359072232538a00313e21653df8000ac38b85d80777c4f88720b37efcc87195f15cbe0af83076d2c8dc6784c60ca7aeef4e93bc79af3d693c234fea0ef465b4bb48689aa1001e8244df7a7b7469cdfbaff50, 0x670ca2f16fbc84b9f7cef6de9bc7c42ea6357ab00b02f12003c3302631786f52f3becc419a679f100030bec2dafab7576b0d65acef8df764acbb3fec13ddaff5cebdd77e18006b4d6dad4f7000158714f761dc47df980e2b, 0x32da5f542cc581d3dbf2584995a84b800e01c077f89512ed3c4a800bc37c58478b0018759c631c46c9f0bec2dafab7576b0d65acef1063653a00f76b9d77af75fec165e9e33d3236617d3c5000c4671402e1d158c1f18b39, 0xca7fb9c37668dc781aaddd0ce0f526a7d14155c5e8f70298ec3000e16d29ace96e11a7f5075ae340cc81b746bd61ac300012fd5384695d2dcc74bb4ae7da33ba2a11c7cd9a3b438365708f357f1800190b37e65cf78469f, 0xb8759c327c6390583f84de9bc57958612b785652e7594002f52e7be57e13c332c21e280062338a0170e8acf138c37c33864fbdb18e41de9bc7c52e7f17e184ab02bd5e32c378900161b997602ffc23a6ea8e80a638ee97, 0xef622b92f3eeb2d201ab763c87ce0baca00184989310cf58457578c0017cafc278672c4b18e1260ebcb01f880002b3c4b03c4671402e1d595bef186f960fbdb18ef4672ca378df2c84ba973f8859400056789606c5f119c5, 0xd508009137de9edd1a775fea00cfa08314d818c002ca5c6716f95f84f0ce57ce3160f8c3c4063c859073ab3c0c600301e395c7e20001c515987402e23f12c5d81f8a595e2173af35d97859bf8c65d7dc4bf54e11a574b731, 0xc2eb8c31f82be57e13c337c9ec0b192fdf138499ab10c6399d83863000b8ef92f205580fc48006077899bf826d38c7c1000594b8ce28ac0c6c0d90de26738c583f847198c37a75dde3d279af3d693c234fea032da5da4344, 0x6437899bb39c62c1dc6630ebbd279af3d693c234fea0ef465b4bb48689aa1001e8244df7a7b7469c151bf75fea1c241988b0ecdeba0a1d82dc49363783e8635aac3a01c2a9aa3ad201e24005f84f0be708782000b28e28ac, 0xcdfc7f54e11a574b731103def92f3eeb2d201ab763b87ce0878f001c0040881000cdf9973de11a7f50196d2ed21a26a8598489bef4f69cdfbafa58e83e3bc7800d50c5d5e244ac7e3800632be2b9fc6800c2fab7c1303, 0x643e37c7dea5cf8e31330764b8c72132bf220019bf8ff21ccbb017fe11d3754740103def8ee97e71c7b4368ad1e98d2c244887e3c00337e16d29acf40d2dc678471dd3e0cf8de97704df5662b7e99c9b533493b87ce83f90, 0xc600165314c4f8859663160ec7f1caca0019559f627607de319e31ef2b28001c5158b2831ddef13e47c9b02f1589b10325f2590b18b1e0c6002ef0acf1be3fc5626c71e4983e31f2600192b2bc85e4800314f1fe3c00303, 0xd0da2b47e90d22b2ba8851d24b2800708d2ba5f4f343d2c411a5192594b2800708d2cd3b4ae97d3cd2da1f74f03a3191338e7e2d89137b6986f42ab814b493ab42ca001bcb7a629dea714000acc2e71431f48c859059e2ca, 0xe11a574be9e6864738eb5b0c9cd39f8b7001c074d6ffe01a503234f0c4144183846ec294adb4b240804de34a6e038c5bb77e2a19000708d2ba5f4f34b687a5965690208d19a511c2380012db606c24e81a344d2000384695, 0x4fedd34f8e3e10ddf4ae98502e10ad80023856c8e000ef5c234ae97f03a302fb226707fcf31f5a1a56c00701d3417c2f800e0fa53806ffe02c899c1e63ea7fc8e38a0c4d3c460a682a4700069a644ce1612ce5bd4348e000, 0xd1f84695d2fa334b698d0fcbb447350c887b9a38337819000708d2ba5f4669668e56d0f3756c21903200069438c673776fa88d0f000d4fcc1aa15be2c5674b8511c7a1d0f6aad5856c0019243cddd0f000d26d81b0e9d, 0xd2ba5f4637be788874c687e5da20909956d86540070816fc7f92e95d2fa334b3606afa2344f27239cd5c23636f6d1d0f15b001c205bf1fe4ba574be8c0680d5b03576c7c9c8e0646f619000708d2a191c237cd12889b0864, 0x6c8dddc2b532b24886734e6e21505b8000c9a81a4344d3fa5f8493a6e8e0b5391c40014f8735ee60dcda9b7219c2dc00708d2ba5c5bea7e3dc7f92864688d20ada7f32bc9f49b5fd3a38f4c3846f8a051237737a19000725, 0x2ddb0864d40d21a269fd2ed5c906a7e1cd4cadf5b6a8d909b95b0001934fe97d40d11a4120d4fc3bbd77f644ce1b90536f4dc4bf3542b2db4ca25a49d124ad8000c9a81a4344d3fa5f540b76ae47090374d4ea009c70e, 0xd2e5c00069fd41dff4bea8d2a56f8917d6eba389d70ed43a89a2b7b198dc429a97710890b80001c256cad800644ce1a66a26a05e8b83e62b60003269fd2fa81a234816ed84adf096e8e088e200374d79c1f12d4fc58ac8b7, 0xd41a7f4be95ef456da60b66f4325b8104d0da2b5411c6b6d7b47812324df409000e05c14090120001905bf29d3fa5f4aea8ef5a83876a1d44d15a66a62fadec663710a63254b9704486e9c4374e125e800170e10d0f4ae9e, 0xef4193bfea06f6e0f5172bd1c56cbe88c001a6b83e94e01bff80b226703e0818e21fce283134f118299db0640001934fea0effdeb4be9516fca4bd75869856c5b1046f432409374eadc25c1f46024000320b72f5d63bff29, 0x222e1a401100004b4af08ef4193506a511832dc30a6e54d9f870b71c4d19b9f1714c000708e21c4000818b86a0d30bf0e2001a68708b716e001b7b511c82e065b7b16e00009708ef4193bfea02b65f453000025a974af08, 0x66dddc28546f4045aa8a6001cd74af08d40d21a2709025de8321b8d0e04754b61d1c4e008800d0e48b4968bd43aa808eac240875bc011001a578477aeffa8009322671a87556ac324875b6b780229692744902200382702, 0xe1823082a00196335a2b492e0dcc918b70001939677ad2fc234a8640000485369fe59c21a3b43d2cd19a511f14c00009697d51a578477a0c8299ba3826bfc71bbb8537629800012d2fa578477a0c9a835470914cd11a4722, 0x6c3c289c68e022000090a6e75a5f4af08d402dcff34920ad210037468848b9d811370339bd6920a7a2db970e0220034af08d40d2482b48689aa0be920d1cde3876a12b3d6d1234e6e21505c00002429b9d697d2bc23bd355, 0xd41a5f546956ee9f94035ad4a23082b7519ad15a4b7d2422e9a60110000483201114dc21a3b43d2a4734b91e2b85f9bb9396bfa249bb626a44145b80014c04b9d697d51a57846a016e7f9a4905688d21001226e9c245c011, 0xebbc2da5359e81a5a538a6e33c238ee9fe340cf8de97206e09beea1e99a1bac68a6d1a3d240b81960019ba598842e00070010429800337e65d80bff4dd50b340971d3ba7f8fa5060c80034a2b8024000090a60c80445be9f, 0x1db7c1d00963ce1601cce6a4a60871000e03a682c058001a6962096001c019b88212c2960788200032d9bb17ebbd5384695d2dcc74bb7c695cf966812d19a6071f59691a1da1856d56571bdeac69c9212cd6219a0018b864, 0x67d0418a6c0620030f62d62ec0f1ce3366fde727de102232c66f32e6bcf5a4f08d3fa83bd196d2ed21a26a84007809137de9edd1a71bd0a8dfbaff50e120cc4137ae82874fa1b2e249b1bc3554b4039aa100063e16fc2f4, 0x4b4d561d00e154d51d69001c80022273206361bb017f94fc23a6ea8531c774b8653fdce1bb346e3c0d56ee86707a9353e8a0aae2f47b814c60c400444e65cd79eb49e11a7f50196d2ed21a26a8400489bef4f6e8d3baff50, 0x5c778af93031f000180b3864f8c711f4e5c6b9ef50f8000c070bead66fde727de1c62c9d73e23063e0990b8cebbd279af3d693c234fea0ef465b4bb48689aa1001e8244df7a7b7469c153af8331161d9bd74182dc49361f4, 0x5e58758a302f1fe36f1632602da718df6666c47338fee9257fae91c000c0b306d7d84b439ef5de11cd74fea032ddff4bb48689aa15ba003ee489bef4f69dd7e53f4182c1b4ead041fc000e2ef11c587b1262c1c83e30edde]
private def sub_c_0_1 : List Nat := [0x64cc508ff32ec05ff8474dd51d004089be3ba5f9c71ed0da2b47a6348897a2391f000c9979314e16d29acf40d2d29f8cf08e3ba7f5075ae340cf8de97206dd1c137d56e5f1af1ffe98727933f7d4c7a9a4d0b3b847c005de, 0x154d51d69000c60018a302f1fe36f1632c2f876ef2f25d4472fc2785f2bf709675cf0cd59311f243d5384695d2dcc440f25137cfbacb4806add8ee1f882647000314e65cf78469f32da5f542b72f9d3dbf2444bd59890800, 0xd5a18f1261e38bbc4710f8628c0bc7e32f1ac06f111c672c9c18e31c47e09c675de93cd79eb49e11a7f5077a32da5da4344d50800f41226fbd3dba34e0a8dfbaff50e120cc458766f5d050ec16e249b1bc1f431ad561d00e, 0xbeccd57c3335f79e30aaf023e0019cb1466ec0b190f8c2fb0b6beadd5dac3596b3f1ac0712b2a6599077ee80df87bb5cebbd7baff60b2f4f19e9b4b33becbcb78ef4dedbe37c91c0018930f62d60387f12b2a1f000056617, 0x239ddf13e416598957291f5d43fb1cb69becccd7de671fc0019bb02be38c972b39cc177b0eb22beccd57c2fbcf0bc2fc0fee93c2da5359d2c22f8469fd41d6b8d033206dd1af1ff392799f98fe000b9778ef4dedbe19131a, 0xd4065bad77fd2ed21a26a84007dc9137de9edd1a7054ebe0ce53b7ae83059361884610948e0005e4c8ba4f0b694d674b08be11a7f5075ae340cc81b746bc7fce49e67e6470000ac604cdd9ce60bbd87431b14c643e2f8e17, 0x1fc0019b863158c0af8e321fd87ef02e51fc000318ac628cdd816321f17c70bed7673876ef6601fdbef18322df3bdb7a6f15e57d99a91cbf0b8f13b2c5e0bb312af85f79e07f0005e4cdd9ce606444716873debbc239ae9f, 0x5cec06f57925c79570e9702f4002f06256505c00062bc4cc03c915b00188719b032b20008e1235e97809be4fc40ce173e3f2720008e314605887c6937001786f8b02246002f15f26064700006366e3fbbce20bc387ef02e5, 0x65ccd3091950002b0318fe2384e4ac97a604c530bec2dafab7576b0d65acd7a2f35cd7deef61fc4be49973386505fb3f6fbc607bb7ceb9dedaef7a6bdde3afd76ec1c8265000339671944bf0002f4bd179dea2f4002f015b, 0xc6cc773f99400188f1a31a27200320e80cfecec7f00015818c7f11c272564bd302329780cadf75cf8e0dc1ba37788f3c3005c7896ef31d6637d831800634cf31be256006ec0079264ac03206376346e800641c88c94dc000, 0xe302381a8562b9df1bb37b69daa52d80f4a0db22425c43c0038088e11c00191338e65cd79eb49e11a7f50196d2ed21a26a8598800f41226fbd3dba34e6fdd7fa8709e828744b378a187d90f000c839fd929bc00187f12f92, 0x6bc7fcfd1fd8388880070114428800325644c53997602ffc23a6ea8e800494c77be3ba5c3288e3ba7f96a50a6ec7a81ab754007a20a221000c899c21eebbd5384695d2dcc7bdf25d2edf1a573ed19a6071f59691a1da3b43, 0xcaa887aef0b444d29acf40d2c29b8cf08e3ba7f5009ce340cf8de97206dd1c137dd42b31af1ffe99a1bac1fae4da29b44124fda3d32a5030b59e232524fe0004b2c5cce9f80070b694d674b708d3fa805109ce340cc81b74, 0xd5babb586b2d662b35e6bbd727b8ca5f365ccdd3fe00500ce31fae660378940b144fe0031595b60187d40800c3b779712800006f31a99466ec898ee34cfac03bbe3fc66c913fe665f09fc0021e644c9333338628cab3eb25, 0xc6b87ef02804fe0471f3015cb7858a777efd9ed40800c697f97127f00185f616d7d5babb586b2d662b031ebcd77ae4f763566e650de27fbc0a0140e3f64e04711dfe5c46f0003375ccc06f1281628a0400063c6b85f616d7, 0xd5dac3596b315818f5e6bbd727b8de2815858956261dc9ec018a777cfa6f0003396718ff1f3015880007f63563acab1b63e570c0561000c7fde58a777c4f9f5962b80006f30bec2dafab7576b0d65acc56063d79aef5c9ee, 0xeef8cd84ac200193f3030857000031e35c2fb0b6beadd5dac3596b3159af35deb93dc3f89c9bc5038d983b22c3c716ff338de2bab3f792c9f98184281000a0580281000ae3bbb3862ea03bce00c66c2540800c2fb0b6bead, 0xd85b5f56eaed61acb59863d79aef5c9ee1fc6f33ee7b67818c00063c6b85f616d7d5babb586b2d662b35e6bbd727b87f139378a0561631c00c014027feee0458be3f5146f000307645878e2dfede2bab3f3255700c7a72e3, 0x546a8c005ea59cb97102de000ca596e5559c00181b14bf17a97a2ca00018f1de413797b45632ac138f1402ed5c4c03789595037d3c2b30c2abd177deac4ec5161000de5bd31def5023bdb7c2810018eb2032737800056617, 0x488e06110144b4808c0568986849a8000e021bc37800dafb0b85b4a6b3d034b08be11a7f5077ae340cf8de97206dd1c137d56ed78fff4c3ebc9a0aaa3220620d41d59c6601a7b500006608348369e0037f70220c4180069a, 0xdeddb8f035d0cdd745200d1efc931a44301089a8800f0b7d198302c02bd30adf8673b5da8732ec05ff8474dd51d0160a98103c774b8650de7f8f2f3859edd9a371e06ab74ae6866eae0f52360696d0f452000aa2db47a63, 0xbe8cc1816015e9856fc6676a0d47aef0b694d67a0696e33c238ee9fe340cf8de97206e09beea156fd33ac7266d1a993f2a34ca941a4d423b860271b5a000c0b00af4e65d80bff08e9baa3a0081e3ba5d4c1fe3cba339c08e, 0x66de9227414d8a8d2d5408828080ed906b60038001d03a0019cf5dea9c234ae96e6220792e976f8d2b9f68c59fa6071f59691cd9a3b430de0d42b15cef8dd9bdb4e3b888df7b7920c7d5e3d0528cd6c0069428c51800785, 0x6d860123c1f6b400399735e7ad278469fd4065b4bb48689aa15ba00244df7a7b7469cdfbaff50e13d050eaa36f077ce54e06c40019cb5be65cd79eb49e11a7f5077a32da5da4344d50add001226fbd3dba34e0a8dfbaff50, 0x6ce00056063bdb8ef209bc5859098015901785d9ce095c57d3c2b305958b713ade604c2f00af4c2ad69adb62ebbd5384695d2dcc440f25d2edf1a573ed19a6071f59691a1da3b43e301bc1a856ef8dd9bdea94b677007bef, 0xa0877dc3000671d77aa708d2ba5b98881e4ba5dbe34ae7da334c0e3eb2d2343b47687c604c8350ac573be3766f6d3b54a5b01e975b644048ee18000ac0c77b71de41378b0b213002b2d6940367c9f9818135a000ce99be09, 0xe65d80bff08e9baa3a0081e3ba5d4c1fed19ce04c8786ecd1b8f0355ba571bab434007dc77c0d74e77c7ab5d7140019c386e65cd79eb49e11a7f50196d2ed21a26a856e800fb9226fbd3dba34e6fdd7fa8709e8287436b78, 0x7c003543015597227b19e341918d0000e05c14cf19e000ce1c338aebbc2da5359e81a5b8cf08e3ba7f8d033e37a5c81c896e8e09beea156ed788e853e99d6393368d33a9836a654bad26b01b748ee01c500070cce18a300, 0x48875486c337be60ca7c02a1c174d0000e01a502e85d001c0b821833060018a75de16d29acf40d2dc678471dd3fa83ad71a067c6f4b903912dd1c137dd42addaf11d3ffd33ac1c9e4da67533493b8fb4d003e3400038003e, 0x244df7a7b7469c151bf75fea00cdbd244e829b156230aa50810401db3f07000338bbcc0b193142b3b5f616ad341ccbb017fe11d3754740103c774ba983fda339c0990f0dd9a371e06ab74ae6866eba9f452003efa3e06a63, 0xc12d9d9c632bbc47dc51a0839d77aa708d2ba5b98881e4ba5dbe34ae7da3150e981c7d65a43430f00d42b15cef8dd8ee4012146fdea4e128c47c006fee0442885000629ccb9af3d693c234fea032dd6b4bb48689aa15ba00, 0xc84c00acb5a23ee2b04b6767193c8f800600565402e2022b7b1ce27606e280035a5859083180bbda2b18130bbee47d402e534047c00638c76044d000015818ef6b02016c2efbe3bc826f161642600c5313e2d6b45670bead, 0xefc04711ae2f0b806fc2f48880008f863c777b4561bcc138f1402c26b4f5311e555c4e299df85c4eb29c500064eca722bd4000c058062b6b40008e1595ccb0800338c3b77b27b3a238565719bc00018f1dded159904de2c2, 0x3aa436873df29f11000386671d7785b4a6b3d034b719e11c774ff1a067c6f4b903912dd1c137dd42addaf11d0a7d33ac7266d1a675306d4ca975a4d6036e91dc05c800177b0ea80beccd57daf8bf19e17659f0018271e280, 0x3ee3aa06b9b3be3d5aed9f0002b031ded714c098a11fc7785f6bec22b38b713b196778e622338674cb33063264567f12b86b91ccbb017fe11d3754740103c774ba983fda339c781132dd9a371e06ab74ae375d4e800fbc0d, 0xe65d80bff08e9baa3a0081137c774bf38e3da1b4568f4c69112f447d220019c5deb3f89575aeecf1a4000314671779795ecbc4e1ae4732ec05ff8474dd51d0040f1dd2ea60ff68ce702643837668dc781aadd2b8dd5a1a00, 0xea9c234ae96e622079289be7dd65a40356ec770fc413dfe0018a691e16d29acf40d2c2878cf08e3ba7f5071a067c6fad697206dd1c137d56e5f1af1ffe98727933fbd4c769a4d0b3f1aa8007023b47680070014228400314, 0x4007dc2a8b6d1f03531a443aa435c0d117be8c15694fa974f12aad9001c112aa55001a5156aad001a516cad9000c519deaa243d5384695d2dcc440f25137cfbacb4806add8ee1f8827aa800335beda0d8a32c6379e355121, 0xc3b77971de26758cb301236019bc8fe17dafb0afc2f95facd741e90bed84991788dff897556785d5891c35c8e65d80bff08e9baa3a02d9103c774ba983fc7f346738542265bb346e3c0d56e95cd0cdd5c1ea4d4ed2da1e8a, 0x674da580302d8457faef602ffc23a6ea8e80b0440f1dd2ea60ff1e5d19ce04cb7668dc781aadd2b8dd753a003ef0368710d29ef7def800670c52f133acc19e3485f666accf3d667634e18000ac0c77b5c53026291131db38, 0xea9c234ae96e63c974bb7c695cf960e8c54238da473668ed0c2b15c6f6d3911b793cc72673eaa001ccb9ef08d3fa80cb77feb5a5da4344d508009137de9edd1a7054ebe0cdbd7414d893918425b900019c314c3b77971de2, 0xebbd5384695d2dcc440f25d2edf1a573e583a316d6981c7d65a46876862642b6ab2b9df1bdeac69daa52da5d49b102b5a40dfe003822404800034d2da5b40019c61d5f2c52ef2e3bc4ce9b4b02cc17d9a0667c2af7ee475d, 0xec05ff8474dd51d0160881e3ba5d4c1fe3cba316d0996ed4441a9ef3b4dd606a00e0e00199b38674da581660dffccb9ef08d3fa80cb77f145a5da4344d508009137de9edd1a7054ebe0cdbd7414d89393144cdfe0019c302, 0x158e298a444c3b77971de2674da581660246c0337e17d5bb5f616c3d8bb1b643865f3aa97959fde3856f6625de8ccd956f61fdbe364effe0fc2da5359d2c22f8469fd4028b8d033206dd1af1ff3cc7f60c386000ce181732, 0xeb2d201ab763b87e20991f00167d77625d5400031e3b6702b2f6b8a604c522261dbbcb8ef133acc047f0bec2dafab7576b0d65acdc330bd83aff5eebbd727b87f67e634bab7c6f1bd9bdb7a38600047c31ded5b2c671db38, 0xe81d0006add85b636f6dadb82b0000ac0c77b5c530288847f04e3c500c05801a0c6e18c00444158e298a11f0c78eef6e17671876ef3005c77899d1235b2da58cb86d557d99ab33c2af7c90f54e11a574b731103c944df3e, 0xe9d050ec05546de0ea9ca9c0aa0002fe23fccbb017fe9baa0d02c1e3a7f8f29d19f447c00694550680002feebbc2da5359e81a5845874e33c238ee9fe340cf8de97206e09beea1e99a1bac68a6d1a3d1d24d86e47c00700, 0x60447d5475dea9c234ae96e63a5dbe34ae7c68160e8cd3038facb48d0ed0c2b6ab2b8def5634e474936ab2a8000bc97f300c6fb5f61732e6bcf5a4f08d3fa80cb77fd2ed21a26a856e800ea1226fbd3dba34e6fdd7fa8709, 0x5e98076bec2ebbd5384695d2dcc440f25d2edf1a573ed19e074c0e3eb2d2343b430de158ae77c6f6d3b54a5b46507d1d8ada88e64682d9000c0831ef2de385d7f300c718771bb22be0b99792c25517e17b332c20aa0002fe, 0xd19ce3c086f6ecd1b8f0355ba571baea740072df61d521b3a1e213f70c0034d13f27e001792f4c03b5f612d9e65cd79ef08d3fa80cb77fd2ed21a26a856e800e59226fbd3da7054ebfd0551ce03aa68dfa5b6072b64002f2, 0x5e5b5f612f4c02b65c375de16d29acf40d2dc678469feffc6819f1bd2e40dc137dd42addb0758e98da393265464a8e9ea3b41d09ac68165b20038081602c0016caf25e98076bec2e65d80bff08e9baa3a0081e3ba5d4c1fe, 0x644c5385b4a6b3d034b08be33c238ee9fd402638d033e37a5c81b74704df55bb5e3ffd30f372682ba99519ae31644da49dc9c6418c0198908f7c006fee0444c89800e05c14d71ae0017e1c3332cf0e28005f8be4cd9c3000, 0x14f1122e80016685cc5c5d888001913147bfccbb017fe11d37547405822078ee975307fb4673859e1bdbb346e3c0d4ae686707a91a5b43d141545b68f4c6911c0c2249c80853980ad062c592178baf7c00703e0829c53800, 0x2b8dd9bdb4e3b888df790637ef1e0092c037339ef800dfdc189612c000c899be71629ccb9af3d693c234fea032ddff4bb48689aa15ba00244df7a7b7469c151bf75fea1c24198986f4913a0a1d4d8a8dbc24ea8072a24a02, 0xd2dcc440f25d2edf1a573ed1838facb486861bc1a8562b8dd9bdb4e3b888df790637ef1e0092c03733a2e8002b2c5313b2defce299be71d85ab5efc5debbd5384695d2dcc440f25d2edf1a573ed1838facb486861bc1a856, 0x986003808240480018a6ad8bbccb9af3d693c234fea032da5da4344d50add001226fbd3dba34e6fdd7fa87090662612274143aa8dbc540394895010a7aa56422205903b0bc2c800e01a502c859000c53616adebbd5384695, 0x4cba9951b493b86de71b8037f33a348add54001792a34634f6670005e4c53997602ffc23a6ea8e802078ee975307f8f2e8ce701bdbb346e3c0d56e95cd0cdd5c1ea46c0d2f452000aba3d31a447030880a20230130df9024, 0x7bec6718677660bb73b3df000c51546272b2c0831ef2de385f616adc718c99bb6765b9c54077ec46b65c53df0b330faef0b694d67a0696e33c238ee9fe340cf8de971de40e44b74704df750ab76bdd608e853e98da34cf26, 0x7be001813140c7bcb78aa82b38b7553dfc13782f836760f8c31cb69647df818df4c46be198612ccebd554000d54c515462760418f796f1c2ebc9402e5247806fbaf55f7841efaef5b39df1cb197be000acb14c4ecb7bf38a, 0xe11a7f50196d2ed21a26a84007a09137de9ed3baf88b0e9d0602aa312c6fe736ff000bfb16e2760f8c31cb19646c7efa330ccebd588e77d5400181314de5bc704f8fc644dd7f62d60f8c31cb696460c6fa330ccebd588e12, 0x1161d38469fd41deb8d033e37a5c81b74704df750b5e3ffd33ac1f56d10212818386eaa0006ffebbd5384695d2dcc74bb7c695cf8d02c1d19a6071f59691a1da1856d56571bdeac69c9411bd56dfe001912f2d5bccb9af3d, 0xdcdba9efdf36177b58a5f7d557830078f644c8f196395fdaa8002f4bc49e19bb23c658c572eaa001baeff3df000c5031ef2de385f56b0255187f18bdf5e577b556385b2c8983de2f0b87b16df8dff30faef0b694d67a0696, 0x867c54007000e7c5c00314e16d29acf40d2dc678471dd3e0cf8de97704df55bf4ce4da99a49dc9edc54004f65fd3d8001fe54e7427b4f6001a5153aa7000c8991b08c729e30fae6e14002f0600611c1c00617dae2b3716e4, 0xc7dc5795754e11a574b731103c5f92f3eeb2d201ab763b874200f30000c539973de11a7ccb697d50adfa7b7ee3891395000d50bf91b2a7aa5c7000314e2bccbb017fe11d3754740103c5f8ee97e71c7b4368ad1e98d22236, 0xe9baa3a02cd103c774ba983fc7d3467380dedd9a371e06ab74ae375d4e800e5bec9d84349fbc4e7400310de25cdca8003145fdc5795754e11a574b731103c5f92f3eeb2d201ab763b874200f15000c513c2e6c438e59b811, 0xdafb0b9d75de16d29acf40d2d29f8cf08d3fa8046f1a067c6f4b903912dd1c137dd42addaf3603ffd33ac1f5e4cda20aaa34ca8c888188351cf29eb4ff07ce80001624fcef9e000310441de73b000bd19baf2e65d80bff08, 0xd48d2da1e8a0aa2db47a63488e061125a40429eb421615d1d63a8001c31d63a800629b5f6170b694d67a069694fc234fea011bc6819f1bd2e40dba3826faaddaf1ffe987d793415546440c41a83ab38cc034fe8c001795de, 0x4b2bd068548e900018a5e26b6cdf1f73a00018f8aaa8bdb7cf0bed7159b8b726e6dd4f7f55707de5bc5795dee158c79831466f8fb9d746e65d80bff08e9baa3a02cd103c774ba983fda339c2c30dedd9a371e06a57343383, 0x103c974bb7c695cfb466981c7d65a46876861bc2b15cef8e65bdb4ed5296c56a3283fd2000754e11a574be8cebadf398f3e690159bde9669438f8c347eb3c974c343ef80d5bb00f6d88c4ae34ed0faaf56314c431759bacd, 0x5cd88713f7eeeecdd77e7bc7dd239973de11a7f5077a32da5da4344d50add001cb244df7a7b7469c6f42a37eebe0cc46b7a489d05362a34b5382249a34934ca9aa8f51e00382249492001732f2d85d77aa748e11a574b731, 0xbbdc2b18f30e2bcaa3aa8fa658b5b17488baa3c00715629ca99be3e5e57798062364f891b175dea9c234ae96e63a5dbe34ae7cb34d068cd3038facb48d0ed0c2b6ab2b8def5634e474966ad5320018c5795de629b5f6173a, 0x576a8dbc4e0394aa0002f2ebbd5384695d2dcc792e976f8d2b9f68cd3038facb48d0ed1da1f1810a1bc1a8562b9df1bb37b69daa52d80f490db20fa3155000031ef2de385f6b8ac628aa2f6df3dc5b93736ea7bfaab83af2, 0xee9d65a40356ec7ce86d053ab1d400323dafb0b9973de11a7f50196d2ed21a26a8245d3da737eebe29846a588931051dc75000bc954732e6bcf5a4f08d3fa80cb697690d13542003c0489bef4f6e8d39bf75fea1c27a0a1d, 0x691a1da3b43e30214378350addf1bb37bd5296c07b6c46291e0fd320017796530c6658416500051e18f796f15e57a97a5dec2fb5f615edbe77f93c323c62b954562cc418871f8955511d7aa708d2bcc792e97e7c04b462c3, 0xa6a00147863de5bc5795de8ea5656562dc4eb7b0fd32e65cd79eb49e11a7f50196d2ed21a26a8400489bef4f6e8d39bf75fea1c27a0a1d576a8dbc1ca3bf3823a8005e5d77aa708d2ba5b98f25d2edf1a573ed19a6071f59, 0xc4fdf9b3b07c4795710630c72c8d905febe8e319875de7b99f9af085ead274fea0ef465b09697690d117dea854e800f41226fbd3dba34e37adfbaff50e120cc45a36e828760b26c576de0c69b2e3877e1d52e41c064cf4b8, 0x82e7563a80051e18f796f18eb826f05f01c54d710e2d6cec1f27e3006238800063de5bc584f78c738cf0f3226ce0c55c5350011d6f85e0c12a3c31ef2de34d584f78c72389915fe1c4002ef5f0bc182431e17d85ab710e2d, 0x689aa0f0122e9ed39bf75f14c1d12c40087460f55000649b5f61475e65cf78469fd4065b4bb48689aa1661226fbd3da737eebe963a0abb58b58eb523b8ea001926d7d85d5384695d2dcc792f3eeb2d204288f06add8f9c10, 0xbe598668d54001ad631c3ebfb15e20c2fab704b67e9cb8eef0958ebaabaef54e11a574b731d2edf1a573e024683466981c7d65a468768615b5595c6f7ab1a724846f5463a800c3ebfb10732e6bcf78469fd4065b4bb48, 0x11edd9a371e2b9a19a5b43d142d87ce8f4c6962acc4b1548210b1888bfd2000063de5bc5795ea5e97e2f9785664c8b086395ed1d40028f0c7bcb788e25fcd6b1662bc3f8c583e30c70c923aaf2bbd7ab552f4c217e17b0e2, 0x12ac1f19d86d54d6afa748e16d29acf40d2c1d38469fd41c6819f1bd2e40dba3826fab31af1ffe987d79340858a60ccf10aa1e440c41a890dd2000324c662576beade65d80bff08e9baa3a01a0e3ba5d4c1fe3a3a339c774, 0x67c6f4b903912dd1c137dd42d788e853e99d6393368d33a995da656926de7b38030b33ba880051f8b31062be918e191307c3f781ad2e28eb7f8acb0359d89fa400051f8af1062c1c418f796f1c2fb5f56b248eb826f0367, 0x5e8b96ff5f4c3e56581b32660f5316e27d0b95583b3b67d99d7ae77ea3ccbb017fe11d3754740e2fc774ba98e70214378a468dc78ae686687a288168f74698d1b0a785d0cd203a3001d7785b4a6b3d034b719e11c774ff1a, 0xc7f7f96f303c4ee8c000e251e18fa42fe746c923ae39c67826f03071978b5d18000c7d217f0e2de5bc5d1e09bc1e231ce3360e32f16ba3000c8d84e210637f9c6749ebbe2000063e90bf87128fde5bc70bec25e51d6f5323, 0xe16d29acf40d2dc234ff1a067c6f4b9036e8e09beea1598d7ba67583ebc99b42bb546995244eda7a6023a80051e18f796f1747876ef64f5e4d9f04de0e9cb8f10d3574600147863de5bc5d1e1ec60c8983e1fbc0d6979475, 0xe11d3754740025c774be8ce70b0fba346e3c5734334b687a285b68f4b1586b423bad00004ade25e51d7997602ffc23a6ea8e81c774ba983fc7774673810a1bdbb71e06ba19bae8a401a3df62634b060215c750017897975d, 0x5cb880712de66f89ef6aca1c400147ba3be18c431ef2de2bcaf52e5c418b17a2806b438b0bed7d8578af911cc7f7b6ff0958eb5a385b4a6b3a5853708d3fa838d03311a40dba35e3fe7d6074153aa388006d7d85ccbb017f, 0xbd37c14028f6ce0c727ab86d2c2191639c64bf8710000c7bcb788e2bcebcaf85e9e9ca3d7f2e3c56c231be38644a3c00063de5bc4715e75e57c2f4ddda6b88547800c3d8c183a8000018f796f151ee8f18df06b4bc9405ea, 0x8ea56719ee2647b9375ee6dd54d4002fe60189b12b2b8ea00310de25c6e8c00063de5bc6ef2f2c3bbbb0bed715993d47de9e2b8c9816e2dc9b9b753dfdd8a3c00369c9eae184322c658e57f28f00018f796f11c5776f3af2, 0xe000e81d0001c418f0bed7158a3d9cb38c618fd403225fd8fa9ae256b4c031bb24be4b9af4b02dc4f7f726eadcca3c0032b63b9129a8001c418f796f1c3b7797928f674e8e9ab09e9d8cd71a8f000ce9d1e17dae2b2f4b14, 0xe37a5c81b826fba855bf4cd0dd639368a6d1a9b47a654750dd1e0aea9eea8696ec000bfb6bec2e65d80bff08e9baa3a01a0103c774ba983fc74746738f02dda7d346e3c0d4d41d52b8dd5c1a00e44159ff699b960eab4000, 0xe6bcf5a4f08d3fa80cb77fd2ed21a26a856e800ea1226fbd3dba34e0a9d7fa835c0661d1bd741d250178926c220755693d79e650ba4000d28508a10006b4c09802fedaf5a3aef0b694d67a06960e9c678471dd3fdff8d033, 0x669a0d7e2fe675d77aa708d2ba5b98881e4ba5dbe34ae7c68346781d3038facb48e6da1da3b431340d42b6ab2b9df1bb37bd58d3b549dc4468ea08379aac7bcf32139bd68937a6f001a0f42340d060018035a5fdb5f61732, 0xc7bcb78b5a6018759c6304debcb955e762937800300c3ace2c235a5fd85efb600bd2cd198b02ccdbb3a475dea89bf84695d2dcc74bb7c695cf9609a0d19a6071f59691a1da1856d56571bdeac69c8e926d564de00181314, 0x1c6d239b347686158ae37b69c88dbc9c93cd39fc8800ccd7d1812e3c57e2400626c899e18131accdd200061dbbcb8f420000c6bf87133a51fbcb78cdec4acaf222ed6797db005e9c46cd08e6785c6cc6ef4de0003899d28f, 0x3402078ee975307f8e8e8ce71e05bb4fa68dc781a9a83aa571bab83401c882b3fed3372c1d794001c2da5359d2dc234fea0effd6b8d033206dd1af1ff392799f9f93001723aef54e11a574b731e4ba5dbe34ae7da3151781, 0x6a620ea9e12b8dd5c1b4b6868002b0c916d045b8d550d4224b3225e7704400701112224007010d41a8007023c27840032b6519e3cb000bbd84198f95000bf971e2b605e53ca0005fdb5f61791f27ccbb017fe11d3754740, 0x6b3d034b074e33c234fea0effc6819f1bd2e40dba3826fba85af3603ffd33ac1e66d10111198337f0ddf9a1202d31208800634bc17f6d7d85ab799691ec05ff3ef08e9baa3a01a0103c774ba983fc74746738f02dda7d346, 0xc098bafe675d77aa708d2ba5b98881e4ba5dbe34ae7c68346781d3038facb48d0ed1da1f181340d42b6ab2b9df1bb37bd58d3b549dc01e8de0836caac62d23a1385f6880c797001c000c018000bfb6bead823d7785b4a, 0x86c60d0440099a07608800becce88e684662cd17f789f2984fcb338b09ab581411f2fccb9af3d693c234fea032ddff4bb48689aa1001226fbd3dba34e0a8dfbaf8330e8deba0a6c5a293bc74363162cd0b983154822300b3, 0xd56573be3766f7ab1a76a901e88d1bb6c6f3559239e64262bad14620310be6680016262d0bc628c40017f732e6bcf5a4f08d3fa80cb77fd2ed21a26a8400489bef4f6e8d382a37eebfd43848330e8deba0a1d4d8de1271df, 0xe9c678469fd41dff8d033e37a5c81b74704df750b5e6c07ffa67583ccda2022233066fe1bbf342405a62797000bfb6bead823d77aa708d2ba5b98f25d2edf1a573e341a33c0e981c7d65a4736d0ed1da1f1810a2681a856, 0x897555d998b15478233c670017d99a6835fdb5f616ad99be5f997602ffc23a6ea8e806838ee975307f8e8e8cf02dda7d035350755c1cf50acacee5ddc508a1000705508a1000694566acc002fedafab7aef0b694d67a0696, 0x6fab01af1ffe9879b93404d4cb44c199e214d268791835c62e43c67000c859c584675b5f616ade65d80bff08e9baa3a01a0115c774ba983fc74746738f022144d37668dc781a95cd0cdd5a5b43d142d87fe8f77098d260f2, 0xe11a574b731e4a22b4bb7c695cf8d068cf03a6071f59691a1da3b431340d75595c6edab1a71e446f3e60b99e214454d718b90e2cc003216716119d6ad8cfd7785b4a6b3d034b074e10d374fea0effc6819f1bd2e40dba382, 0x8ce00199b10c3d044000e251f7d99a6009bc18d7f33ade5bc70b91cd08ce198e1ec60c43a4789f29e5709af65e19e98d623166c0142000becc417b33a239a1198b345fde27ca6135e19e99c584d5a2cd423218cf047aef54, 0x9f5e5c00797f2999af9321f280017f794bc57c98bb12c4cc97297896399ebcb8005fcb8f11f895d99133d3255ed9dbca0005d4c6afa7890018c31c338643a12f9748000d6980317bc519e66800c3b88d9caec5d58873d2fc, 0x4d88c212d4915c33dcea8400185f6b8ac116237713dfdd5b8f72ee7f3200190afee65d5384695d2dcc74bb7c695cf8d02c1d3038face87687aacae6ac69c8dd26d56f3000190afe2bfd77b017fe9baa0d02c1e3a7f8e89e5, 0x25c74ff1d13bb3d6668009bc18d7f0e2674a3f796f1c2fb5efb600668a12eede7823337a4794663877425f26437dfcbf98ebbcf79af08693a7f50196eb5a5da4344d50b31001226fbd3dba34e0a8dfbaf833f32de92c741, 0xbbcce30f630f29e3d8bdedbc4c096ca84000bcaf52f4bc4aa266f5de16d29acf40d2c29b8cf08e3ba7f8d033e37a5c81b826fba87a6686eb1a29b468f491d23ca0000e9d23a400046ebfa19748000bfb997602ffd37541a0, 0xe99c9b96800f29ccbaa708d2ba5b98f25ef7a5dbe34ae7da334c0e3eb2d2343b47687c60428350ac573be3766f6d3b54a5b01e921b64404b9e500073d32fc235079400194b2ab259bc0007133a0c7bcb78e179bca11795e7, 0xc8b89176794e5bccbb017f32fc23a6ea8e80b043289ae3ba5cff738542dd9a371e06ab74ae686707a91b034b687a282a8b6d1e98d2c38146150e15a1202d64d42000671d7785b4a6b3d034b708d3fa8019f1be5ae09beabb, 0xc65e7000339bbde6f1863ef01c56fc6525d9e7000779c4193d7f338c7fe6c002841c418ef6dddf2ebfb8ae4f378ce71ff9a0018cb10302f2e001478e20c7bcb78e17daece942633c438fd9c5de5e5800acdddbd2c5e6f2ea, 0xc7de5f002f267177831800bcf7a57979d000a11478e20c7bcb78f9b62fe717f63ec64ce30edded08bc9d1df6c00cd590df8f38000318e2509e6d8ba8fde5bc70be21c5b89fbbb39bbcbcafb60066be71325f85d994b8ab02, 0x6fba855bb5e3bdd33ac7266d01b551a654bb51a719805080018a5e2671ccbb017fe11d3754740103c774ba983fc7d3467380de265bb71e06ba19bae8a401a3dfb263488602110e200018f796f11c4a3d4279af37e73cef15, 0x5080018a5e267018f0be2dc4ecb312a848bbccb9af3d693c234fea032da5da4344d50800fb9226fbd3dba34e6fdd7fa8709e8287436aa36f13a8e5284000c52f13381c5d7785b4a6b3d034b708d3fc6819f1bd2e40dba382, 0x42e808c04c7f3400354697574ae716c5d001a695cab9000c530ff2adafb0a2ef32e7bc234fea010665b4bb48689aa09174f69cdfbafca711a912208b176cec47928f001c04418830018f99c60ac7abd142300c4abb995644, 0x6bdd63cd9167ccf80b616c0007ff503153bc20e0779b000c530ff2a0c785f997602ffc23a6ea8e8117566881e3ba5d4c1fe3e9a339c06f6ecd1b8f0355ba57343375707a91b034b687a290005516da3d31a4470358611014, 0x68dc781a95cd0ce0f5234b687a282a8b6d1e98d2238184496853d6173635547800628a130ff2af2f7fb195f3e158f831e17c158f7392f46009e316a8ff35d7785b4a6b3a5a53f0869ba7f5008311bc6819e97207225ba6a1, 0xf367d79d000e65d80bff08e9baa3a02cd8bbc774ba983fda339c37668dc781a95cd0ce0f5234b687a282a8b6d1e98d22381ac296b9d00062987f95063c2fceba3732ec05ff8474dd51d0166881e3ba5d4c1fed19ce037b76]
private def sub_c_0_2 : List Nat := [0xe9edd1a70546fdd7c19b7a489d0620a6c4b45b00073aebbd5384695d2dcc792e976f8d2b9f2cd8bba3071f59691cd9a3b4306a158ae3766f6d38ee223a0ade4faf9a000c5316f3ae16d29ace9694fc234ff1a06640dba35e, 0xe65cf78469f32da5f542b7599d3dbf2444b158d42000629bcb7896c66fcab0fe25656bb72216c000c53796f10c78fb19797be77f94261fe15ca8b673051eb9b16f3af35ccb9ef08d3fa83bd08332da5da4344d508009137d, 0xc7d8cbcbb38c017fb1eb246458e58062563ccab2216c000c51b3a84f21ccbb017fe11d3754740103def8ee97e71c7b4368ad1e98d22258886a3c00314509d5384695d2dcc440f25ef7cfbacb4806add8ee1f3820a1000314, 0x9d5cc00075dea9c234ae96e63a5dbe34ae7cb34d068cd3038facb48d0ed0c2b6ab2b8def5634e4ba8dead70a001bcb78e17dae2b0b62f2bc0a3f1f632f2ece2f9ee2c018f772324dcc9e3752e37bf8e59116c0005b2f028f, 0xc14bd2f17301c5d7785b4a6b3d034b07494fc678471dd3fc6819f1bd2e40dc137dd43d3343758d14da347a5d46f0ef980005e5ab785732e6bcf78469fd4065b4bb48689aa1001f7244df7a7b4eebe1d253f418121b5519bf, 0xd2ed21a26a856e800ea1226fbd3dba34e0a8dfbaff50e120cc3a08d6f4913a0a1d8129b151b7831b500e544940429d0a18815d173a3000c62c031eae6629caba3732ec05ffa6ea859a6838e9fe3e87467f73a000bc98a17e, 0x2d8c57c7e1ec5b8cbcbb08be7801795fee618c7952e64f1ceba375dea9c234ae96e63a5dbe34ae7cb34d068cd3038facb48d0ed0c2b6ab2b8def5634e474966ad16c0018c58063d5ccc536bf32e6bcf5a4f08d3fa83bd196, 0x5ba571baea740072df94ec2204fde4f9c00189fbbaefca9e6800063c157bb1eaf44f17e3c1610c72c3d8262de8c0031906362ac598462de618c4bf60ac7abd3c173a001ca9802e6c7a9e2fc610665cc0006f2de218f0bb14, 0xe16d29acf40d2d29f8cf08e3ba7f8d033e37a5c81b826fba8560360e99a1bac726d14da151e8f4ca8c92cd428548480b592f3800190af2f0b7e17a732ec05ff8474dd51d016688ae3ba5d4c1fe3e9a339c06f6ecd1b8f035, 0x15b6e85e039723e6800703e0a2f05e000f38c8579785bf0bd3aef54e11a574b731e4a22b4bb7c695cf966e8cd3038facb48d0ed0c37856d56573be37bd58d3b54a5b464966a44241a02b9ce79e000c8579785bf0bd3ce75d, 0x5e58fb19321e75d199c61ff34b9af9278bf18419973a000ce190af20c785f6bec2c678e408f85bf1e6bce79ee65cf78469fd41de8cb697690d13542c040072c9137de9edd1a7054ebe0cc4237ae829b151a5a9cd104d41d5, 0x10c1bdbb346e3c0d56e95c6ead0d001cb1e7e89d9b5d203e8c006a0670264fb3f6f440019b897f43d53bdf08f420004bf54e11a574b731115c979f7596900d5bb1e43e705fd0800656bb7227a000187f18b05611807cf800, 0x635a0b3bed6da9b4f68325d9d9fb65ecaf460019bdf2f43e8f85b4a6b3d034b719e11c774ff1a067c6f4b903912e09beac0598d83a6745e4d43f531f3693e8c0031666ebcb997602ffc23a6ea8e81def8ee975307fb46738, 0xd8bb1b6431562d892f172a5dabd3cfdf7c02cb99a31ad059dd92ed6cfdb53656d3d97b43677a4001bcb7896cc2fb5c566e3dc5ce99baf20c7ab7616c3d8bb1b645f25ccbd3cffa0c4ac558b624c3c5faf77a3bef8e197334, 0x690d1da1f180de0d42b77c6ecdec079f36d9415fca3121a614d190633120bd2000de5bc4b6617dae2b371ee2e74cdc31fa36438e3d27a5c3f897d07a3001ca980306c6fe9400337de5bc579617dae2b371ee20c7ab7616c3, 0x690d13542cc400489bef4f6e8d39bf75fea1c2442258e8287620aa36f1524e520214fe9bd200041c61456c5bf4c0019be3f5e418f19e2160d7b84ab3862d85f6175dea9c234ae96e63c974bb7c695cfa2ee8cee9a6071f59, 0xc2fb0b997602ffc23a6ea8e811778ee97531a339c7740ded1b8f15cd0cd2da1e8a16da3d31a58ac30ad070ad40429e38fa700038638c71000cdf1faf20c78cf10b06bdc2559c316c2fb0bd2732e6bcf5a4f08d3fa80cb697, 0x5e5ce99bfa3c678871fb2162cc1af76016702557a7a4f4fc2da5359e81a5b8469fd402138d033e37a5c81b74704df56635e3ffd30faf2681ca8c869853473b48318033120bd1800f48cdf1faf20c78cf10b06bdc2559c316, 0xd142d879e8f4c696221d5941c614552088bc98c00095be1b5f616ade16d29acf40d2c1d38469fd41c6819f1bd2e40dba3826fab31af1ffe987d793408578258dfd077ee7542c4e4f4e0030bed71585b371ee2de5bc431ec2, 0xe6bcf5a4f08d3fa80cb697690d1354200245d3dba34e6fdd7fa87090e89610ec3a6f060d041e79a3014117a7001c00110220002558b6c2d5be9f997602ffc23a6ea8e806838ee9753074746738ee8219a371e2b9a19a5b43, 0x3abe9e0b9320453766e80021a615e0fa7001e8db38632d97a58ab16c5b87b0bed7159b8f716f2de3b0b56df060ac231be38746c02f70954c7e9faef54f31c234ae96e63c979f759690218470356ec7ce0bc103aa98c00732, 0x578b4ab1a3b41d6b099027f510d1e11832210166e8000ba22eb57a8001c0013827001b5f6175dea9e6384695d2dcc792f7bd2edf1a573ed19a6071f59691a1da3b43e302181a8562b9df1bb37b69daa4079f3446db20825c, 0xba22e87fa900067885485f500034af08d41aa1a6ea1d38ddf8df54e34df481f58446d334e000dafb0b56cdde65cd44bf3d693c234fea032da5da4344d50b31001226fbd3dba34e0a8dfbaff500661d1bd258e83a4b8926c, 0x5833e9318008974e021fac001c0021843000620d41e5a71eac0070b695ea8006d7d85ab74ff60d2fccb54695d42b33aab77e37a183a719066df74571d705a3f4e74c46ee0dc3ea6578d24f9d073aa434c29a3baa127d4402, 0x7662c66e8000c65b3d1de962ac5b16e1ec2fb5c566e3dc5b09b3a639bbea784695d2ddef4be8cf55ccba6f382ffc75a371e340a61b29fe3a2b74ae68610cddb53b43d140d7998f3d1ee0f5269976696064443f568efd6321, 0x699a679368fd4caf036a376926ddc025c87729c14849aeb75542cdd001c0414829000ce339632642c5bd5732ec05ff8474dd506814c08ae3ba5c430993fc7479c346e3c57343365687a2879e8f499375669f49fd3740044b, 0xe12875bc1f6f52cd653df8812b8cc1df486deb78880011bdff347ad001b5f6156a4316b2d9270f52003193169bbd034b0742ffc239969fd41c2dbbf1bd2fc678d0336fba856071d207225ba382d0cd7bac36023a14fa668a, 0xf03aadbb37b69dab0079e446edb27cc174b84288a4a12d8003aef3de102ef5034e690d1091750000ce31eb00c64c2190eade81a583a708d3fa83aa196d2ed21a2732e6adf7a7993580801a48546fdd05ba750e229315e06d, 0xc5a98c00063c2fb5c566c2d5a5b371ee2f477a58ab16c3d8b531e32642c22f85f6670c3a08e3d60137788f50e65d538534ae10e8f4af25115cc6fa610d2edf39f1a01c6bdb46698eb2d21a3b43e319a34389906a158ae77c, 0xde8c788e1f5cbe8d9bdf1642228f2406e2200395633642c1b00fa300098e6ef11c678fd83338bddc4400732ea9c2398f3eeb3a55be698d0faaf56348672965685ee8518e44cb04c3dc4400627eef885966549ba0018ab16, 0x60d9173032c6718ffd7800bd38cd9bdf15e8b953c5f8c3f8426eb0ff5c00190ac049955fd18005e4bf931f50e65d51a5708d2bc978bf31d2edf39f0e3d19a63acb4868ed0f8c68706a158ae77c6ecdeda76a94b603ce836c, 0x9babb583645bdccb19c63ff60002f8e0166ec1b10faf001bcb788635fc98ef4af2c2fb5c566e3dc5c47a0696e11a7faa196d2fccba7aa76fc8dbd1faef5f7c700b3760d887888000c698ef4af2f5cbd172fa4c3f8966eaed, 0xc4fddf10e2266e48fd932cc84b96fb3335f799fd9800c3f78172fb20018a47c314f6200031e17dae2b3796f12d8bfb8aee3dc498ef4af2e23ec319e39f5ccdfce304c4987976f9ac4b8297296c000bc931b21f5eb970fe25, 0xe9baa3a045d531c774b8653fdce3ba37668dc781a95cd0cd95c1ea4696d0f4505516da3dc0a5848d587db000671c2fd5359d2dc234ff1a06640dba35ef367d7da8002b2c099be60be2ce7d97b400098d82630c72c8583323, 0x86a60fdc00066f8fd9c095c6618d31e17dafb0bdbf32ea9c234af25e63a5f9f45d583a33ba7596900d5bb1f3a1b414eafb7001d779ef50e11d0045f5ed40211bf75f4b110624a3bf6e0019be3f67025531fb5e65d80bff08, 0x12ace3db7b7f71d779ef50e11d03af69fd406584237eebfa5dbef524b0153a0f19882de93624612a0019be33e65d5384695d2dc9798e976f8d2b9f6981c7d65a46876861e01a85611daacae77c6edab1a76a94b67cd26c0a, 0xc66cdf0bed7d5abcbce79ebddcc96279ae7bd4339f08e8129faf69fd406584237eebfa5dbef52499d0560054e329b1565576f460c5520848d104c5fb7f340010b8b18c1edc002e50c698f0beadbe38059baf25c58ff0162f, 0xe7bc234fea0ef420ccb697690d1354200244df7a7b7469c153af8336f5d05362464b5107dc000671d77aa708d2ba5b98f25d2edf1a573e59b177460e3691cd9a3b430ac571bdb4e446de4fa9dea0bee0006390c6c1131de9, 0x7a800319b37c178e431b044c77bafa785589ee198614c2313b9970bf54d674b4a7e11a7f8d033206dd1af79b3ebee00075dec05ff8474dd51d005008ae3ba5f9c71ed0cd974568f4989862744e001c00500a0000ce3dc732, 0x608f7f756e5629af3bbebbc83b9f5c9ee7a80033ee7b679b9c006e7dcbb940016c0c698fd8fb3f6988b155e9eee25590bd47a800319b37c7218d3196c6058a71162abd2c13bbb185cbe6b05fb85e6b8afc62f626c3dea678, 0xc785f6b8acbe7b8b1ae366458d2ff3df5c7ba93c6e5648c5185fb4bc59999be60673ee70fe155000c7dc800660bdd86e1ef7200197b0cbc5ed000629c54c57cd0002d818f0bec2dafab7576b0d65acc56263f62f5371635, 0x603ab7303390638c7c2df8719d77a4f3dea1cd78474011729faf349d3fa80cb37eebfa5da43446fa913a92b73d0488de854e83c660b37ae249b0fa1b24b4d54073541e2401d683da5c896a005854633dd07ba000f518096c, 0xe32dd20b37ae249b0369103106a0ea9e55a4f9daa93201d2f1aa2754e03c47d47a7528201ed2b4ea003a4f5de17ea9acf40d2c22e53f19e11c774fea0e37c6b4bb7d207a8743758d14d3347a5d49b12bdd80026ec0af8f8d, 0x6f49b13026289f1e800314243d5384695d2dcc440f25137cfbacb4806add8ee1f88264840030160b8c7c7937605eed6873dea1d778474011729faf735d3fa80cb37eebed274bb48688df7a92b76b8800fb92237a153a0e92, 0x66aca99c921cfcc6b33c7ae65d5384695d2c20792f31d2edf1a573ed19a6071f59691a1da186f1320d42b15cef8dd9bdb4ed5296cee25d7df0a0c047a001d779ef50e11d03af69fd406585189c6fdd7f4bb7dea4153a0f19, 0x38be349bef1f74c1718b39655909932754f17e360afd66bafefb6bd5e5aef086b93dd1e87175de17ea9acf40d2dc678471dd3fa838df1a067a5dbe903705a855bf4ceb1c99a66a60daa8d32a5d693518ee1809c6388002f2, 0xbef805972fd6098431830d6559ebde0006049d49b91c51ebd179df7c02cb97eb04c219a186c7a000cdd9cf8dcc09e2fc3045facd733e03c24c35796104ea003dcb027a8c04b6063c2fb0b6beadd5dac3596b362be3f1261e, 0x3dcaddae2003ee4882a741d248778ceb96e9059bd7124d81b75df092206a0ea9e55a5af5f3b55d7e4c8bb80ed832f1aa30b4e89c3ade677d4e22c50500a0003808500a00037f1772ee003dcb027a818c9b91c51ebd177af3, 0xc6f5180f9a62814028000f72f518096c0c785f616d7d5babb586b2d67b0f62ec6d90c08717b1c3f8963d7bc66ece7dde72cc0b418275de7bd4318735e11d0045ca7ebcca9a4e9fd40659bf75fc823fb4bb48688df7a96c9, 0xc7b8d008a74000c519ba8fe54388000502d8017121c5de238b1978f51f87f12fa000a00181635c6cc75846251c40002816c00a18d8ae251c4c0b1ae3663ac7b22005000c5028063c658e19ba8f609789d1af4c023880016c, 0xf0b628006f138ac558261fbff8e180321c73ee40063ec7af52c5000c8990d93bd400018f1aa7f6089d0000502d818f0bec2dafab7576b0d65acd8a0051c5e5f1aebc4e8c135de34d72c00f77771fdb9c02800c6b87b16b00, 0x62a98f163010a00003196c0a001714f9a62b7a53a58a66fcab9d32160de971bae2f5f7bafa2f4f6cc3d86fa4c2a01400633be4b9b9d0002d801714863f34c56f4a74c441431973a642c62c53005c58cfa37b8588bd2fc7b9, 0xc3f8959596c000cdc0286312a56580b00c598e31bb0412a000318050a0256f4895000cdc31f3a12ac07d289500018d9bf2a62dce802895de5bc5797b0f5f89977325ca82540006366fcab9d30600b8a71109564b8984a800, 0xac573be3766f6d3b54a5b01e8c9b64284b9e9000617d85b5f56eaed61acb59aed6798498767564bb073f6bf3ddaf75cebbe8c0030fe25655628005f765c18d8ae1fc4a65577af3c038418230dc619e99527400189b16315, 0x4ca8cb532a3693518dba5c701e94007a4ebbcf7a8735e11d03af69fd40659bf75fd2ed21bef52598800e5f4143add151f099d4de0fb7a4001ccbaa708d2ba5b92f31ef7a5dbe34ae7da334c0e3eb2d2343b47687c6037835, 0x4668cc0071dd27a5e7468cd3e644ff7086f9cc74b7b6d30d29bae9de1638da93436be4e0c8800403cc79f7b6001e939970bf54d67a0696e33c238ee9fd41c6f8d033d2edf481c896e8e0b50acc6bdd608e853e98d334cf26, 0x4c55b53a000beecbb413275d5d77b017fe11d3754740530b07bdf1dd2e194379fe3cbce16a37668dc781aadd2b9a19b2b83d48dd753b4b687a282b05519272f910b6d1edc5c09914c04fd4dd5d79a8ccba1799545e400704, 0x2b24717f2e7beecb97ea74c4987af5d8ae8d90992ec1d7faf75deb93dd9f975327c0384182b1a61d8c7097a4f4bd77b017f2f3c23a6ea8e80a633471dd2e194ff7385b4b51bb346e3c0d4ae365707a91a5b430aa2d9c0a60, 0x9540036bec2ebbcf7a8735e1129f5077f6907dc414163ab2a80027460cc8c7c5f6608ccd7de676be0030f6306089d0000050c6cdc4a96c4e9e6b792fede298f19fb0bd22540006300a254b6337c2fb0b6beadd5dac3596b3, 0x6bf8e58262d9552a8004aa0c92a800064ebbc2fd5359e81a58534a7e33c238ee9fe37a5dbeea1d0da2b47a45170190004aae65d5384695d2dcc74bb7c695cf8092cdd19a6071f59691a1da1856d56571bdeac69c97522d62, 0xe249b0881d55a4f9e0793203b35fde000c6418f0fe25672cb330274b158913ab23becccd9ae7af7200131959c3f8959cb2ccc1916c561ec60c13dc0000c7e6af4afe4c7d1800095be38c802863c2e14180de9f6456562660, 0xe249b3849f4364b492d35501cd53ad9001e2e21d683da5c89614d2506e0dc0070106e0dc0011cdafb0b18df666b7e3ddad0ebbcf7a8735e11d0045ca7ebda7f501966fdd7f4bb48688df7a935c3ee153a0e9243bc660b37a, 0x6fee378f8d38a4718afb906e0004ae3200a18f0beade8dee3c691cf72c570f7bc60b9819c031f0b7e1c675de93cd79ef50693c23a008b94fd7b4fea032cdfbafe97690d11bef524007a0911bd0a9d074921de32dd20b37a, 0xd40659bf75fd2ed21bef524007dfa0a1d6e81b551f099d4de0e57b9000256f88375e847031e325cbee002e17dafb0b0fb39cc09d2c56244ebeed6875de7bd439af0811729f500836907de0b40f3ab2a800095c6418e55746, 0x68ed0f8c06f1320d42b15cef8dd9bdb4ed5296c07a5d6d90a118fbd000ce57975de7bd439af08e81d7b4fea032cdfbafe97690df7a92003efd050eb740daa8f84cea6f072bde800672bcbddad0ebbcf7a8735e11d03af69f, 0xf7ace579732e17ea9acf40d2dc678471dd3fa838df1a067a5dbe903912dd1c16a16bc47429f4ceb1c99a6699d4c1b551a654bad26a31b7462e03df000672bcbdef32ea9c234ae96e4bcc74bb7c695cfb466981c7d65a4687, 0x6e2eb49913807b1f2972088f8001795f15e98cb0bead673ee7c17bdf7dd77b017fe11d3754740531c774b8650de264ff1f4e70dd9a371e06ab74ae365707a91baea76c0d2c2aa00702fd80a10637ef36039330393480e000, 0x62d87af62f20398c582e60f0b7e1c675de93cd79ef50693c23a008b94fd7b4fea032cdfbafe97690d11bef526b8800f412237a153a0e9243bc65ba4166f5c49362a3e127d0d92d24b4de1aa9ca01d399aa14aeb640078be7, 0x12b8823e74612a00031f9ade5bc41bb2100b85f6be205fdc4531e33c73897ce3045db8923e00066e5b319afe12a00031895c657c41bae58f9e6b792fede298fd82f2f5c0dc00095c657c41bae55e818f0beadf7047255315, 0xe37c6819e976fa40e44b82598b01b074ce8bc9a87ea63e6d263e000643e859bf5dec05ff8474dd51d03bd88ae3ba5f9c71ed0cd974568f4b093225c7c0000dd908050c6254285e9e74cdf105e15ca2540003764201431f9a, 0x6bc7fcef1c97dbd1800321e23ccbaa708d2ba5b92f31115c5f9f7596900d5bb1e43a101b88800ebbcf7a8708e81d7b4f9966fda5d1b2a7f47c440073a66fe5ef0ae595400190b37f431f39970bf54d67a0696e33c238ee9f, 0x12be5d80e392b218c0285095578162617dafb0b796f1e221907c304bddd1b997602ffc23a6ea8e811754c2cd115c74329fe3e8dda830353aa68dc1b750ac802ea414097ec00070bf54d674b708d3fa8041f5ae340cc81b74, 0x67bdb4bb7d206e0b7cea1581d337de86eb1c9b4534c0dba3d32a5d17159d1dfb0000254ac83700a18f0bed7d85d77b017fe11d37547408baa616688ae3a194ff1f46ed4181a9d5346e0dba8564017520a04bf7e0001bb21, 0x691a1da187806a158ae77c6ecdeda76a93c8976035623068ed07434b5609fd9800f600dd90895f2ec071c9590c6014284aabc0b130bed7d841907c7b3bddeff9970bf55d19acf40d2d29f78f19e11bd38ee9fd4020f8df1a, 0x690d11bef52498b00fb854e83a4b8cb7ae249b1562d2f4660c55208b47edc97822784534994ba0a0003d8095f2ec04ac86300a1401bb219557830bed7d85ab799754e11a574b725e6222b4bb7c695cfa2eacdd19a6071f59, 0xd85ab68ea86a66838c28adf66a6aa99831548222f7bf00150674980f6600131e27c3f895967b00005648e2e7588000318050a00dd908959557830beadf2eb1180e722b3ec3d9f5de7bd438474094fd7b4fea032cdfbafe97, 0xd0da2b47f32e36df7cbde15889676bfbf35e31d4d23c15c2e1cc07918e003800790f200356fb353554e7b983534000638c6ce431c00703e0a31863000e65c238db7df2f78562259d3fa5fdfa3c1714cc1f7bf001ccaf0f97, 0x6bcdd08ef58d33c6dbef4ce4da99a49b7f2f785624a718f7e34368ad1e19028063d84a685c3b230a3730fe31f36c16f6785eb4725f5a9a0002e1d90ad7640003c883c3d7b07c06dc62c17c2f5a392fc14d000e11a7f4bea1, 0x6b3c6a44f19206d83a2e9fd2fa87ac35e5800cdba6a0e8019028063c2fb5f0fe3162ac15405ecf0be708b75a392f3a7493f5340030b80506ec844ac7ce65eaba0696e16d678cf1de11c6b4f833705a5d60489206d83a2ea1, 0x58929f4b708d3fa5f50f0b6b3c6a449036bc0cdba11deb1a678cf1de81c6dbeb82e99c9b5334936fa1b4568f6c1d15603210c785f610c75341b46e61e76420c638005340dd90df8e65ea84ac7cf2e016f0ac494fa5b8470b, 0xc62c5582a80bd9e1550f9c46151d4d21902d65c638000cadd81ab830ac22990df8f2f78562617dafb099ae120e0a68539808ca16c1f506ba875425bf0f66003806940b616c0008a49909d4d000e65ea84a8378f9e5c02de1, 0x5e4bab09341ceb9e18c3410002541bc7cf2e016f0ac40a0c8431e17dae193d82e74f17e063f5dec05ff8474dd51d014c2cde3ba5c329fe3e9ce1bb346e3c0d56e95cd0cd95c1ea46c0d2da1e8a0aa3245b68f702dbbd9e1f, 0x4f17e1a0afd68498f1ce12c3f897d9b2cde39177a1c5b15bdb7def968200190df80c6d059ae12f67bc701e11f7e715a080062b8957730461be173c2ebf7e0019cfbd5e49d2f77b3000c86fc063c3f8c58ab1660b892f6785, 0x6f8d2b9f45d59ba334c0e3eb2d2343b430adaacae37bd58d392ea45ac40dc0075de7bd439af08e81d785369fd4065bad37eebfa5da437dea47dc2a741e32209bd26c30a8c2107c000031c4a8378f9e5c02de158814190863, 0x66e0c5b489500185f6b8acdc418f71e29dcb8d5826ea0a0140006e87be140000050c785f610376422563e797bc2141620c7682b9d7a263c73ec30fe25672cb322d8ac3dbed3a6f9bddbdb7a6f1f81ccbaa708d2ba5b98e97, 0xea9c234ae96e63a5dbe34ae7d17566e8cd3038facb48d0ed0c2b6ab2b8def5634e4ba916b1341001b9b720c70000def9863c2fb0b6beadd5dac3596b3602bfb1b635d76c8b5cdfec687b9718fe4f0c7712b1562dd39405ec, 0xdc401431ec2d5babb586b2d66da71cb227bf983750c7d77ae4f70fedcfddda0f5de7bd439af08e81d7a538a6d3fa80cb37eebfa5da43446fbd49ae2003ee153a0e92e32209bd7124d8b14ea90d5a5431f094d6820019bf32, 0x6faf30bed7159b8831ec2d5babb586b2d6698da0e33c7f885835fe7bfba863e35d778d35c9ee1fd62971600bc0879a080043cda59c21e00018d3183700acdef0fb268380172fb3c6dbc779341000ce59b837d7985f6b8ac, 0x44200031a6306faf30bed7159b8802ec2d5babb586b2d66c8eff3dfdd431f1aebbc69ae4f70fedcec77bbe250c8b8b1fde0670da592e7e5d488778f0bf54715ace9614dc234fea0139c68199036e8d78ff9de3f504910800, 0x12ad0510e00dc9b9b10b067bfba863e364fe254003370c9787d82e5dcc0013c6335e8cdef0ee40000df5e09568218d31e17dae2b371005d85ab7576b0d65acd10e33c72cdc32322bc3ddf13bdff64cb37567d18e7bb5deb9, 0xebbc2fd5359e81a5853719e11c774ff1bd2edf750e86d15a3d22f4899a0039573a60cd040000506e1404ae20d7985f616d7d5babb586b2d668875d9eed72884001b8c4cc973ee7b67888400617dae2b01bee2be601431ebc, 0x2b8deda723a48b54774000c40cdd91e33d3fa83aa196107a5da4344e65cd754695598800ea7506fbd3dba07437a151bf75f6b80ce0037ae26961bd9d521ba4b8926c58af4d6956a2525090a4b9dcc0037f7062524a4004cd, 0x6f9ccb462b9d31cc5a5687e7c68071f59690d1da1f1806a158ae77c6ecdeda76a94b603d1d36caa297107439b3c06373000c40cdd91e3399bb9b84695d2dcf74bb7ce65a315ce98e62d2b43f3e34038f55f59690d0f56056, 0xa003103376478cf84695d2ddef4bfaad19ce15cf32e9ad1b8f17fe3ab74ae6866caa60d01fe3a2d81a1e8a11f3d41a0f9d1e614d1b83d48ee12c534191c4c0062066ec8f19b0062ad06f0338dcdc234ae96e4bcf7bde97, 0xc58cdcb631544231f753df4e8c131c341c0178191b38c66c03746e6e27a7f50760107a5f996a8d2ba856670bf55c6dbbb4dd0dc854b7580e8df74571d69888347e9ce469951d74ce90e1dc18add4cd25d31b71a4e02ac25c, 0x1cc3b89ac5c8e92d0831362d514862000dfdc189b136001bfb8313526a003832761dc003832691cc003818ee18800382a8917e003818e612a00381f0518814000703e0a2fc1b8000c785f6b8acd85ab402837dc41404ae20, 0x188cad8f5e0e54b989b5f81880032fdf0c63be1792e41cd8c31cb006023b981626c58c637b6f4de181d996105ed90320b2726c002eee1cde1bc8770005c98e31cb011cc0036b850d5a257616c3d8bb1b6467dd922fc62587, 0xc2fb5f6169fd41d8041e97e65aa34aea1e17eab8db7769ba1b90a96eb01d1bee8ad4ed838eb4c441a3f4e265475d33a43877068ed070add4ce98690c46098deaa2c01880030bead06fa5402dddbdb8e190b18581d168d286, 0x972808539804e0e35348584d20025ad6f3469a40045f72a2281263804800180005bbb7b43187903f00ebb2745ccce304a21001c040f81f00120a8b13f26c00382a821a400002ddd99a18d7f6202d8c0316315c4dbcb78ded, 0x573ccba6b46e3c5ff8eadd2b8d954c1a03fc74753b60696d0dbb4f5e7fccc1a0b63aa434c29a3401a91c1e8d0aa325b8dc77024f41e0c11a44d912a0246181d10bbe252090792690ba36201824001b5f616ad71c54094c82, 0x5808840034469048110800ea9c239cb47d2bcc78f6971c64d80003cea9c234af31d2fcfbbe8c4001ccb9ef08d3fa8384b486e88001e0000c6bfb1016c6018b3796f100b776f6e17dafb0b56ccd189c234ae96d2feab46738, 0x6c0bfb160636ae7789b74dd3fccba874032cdf42a37ad40d21a2122442db753f5ee6ba21ae083e7ad270bec234661486ed73abab46919ec405b1806f2de2016f6bd32a050a4122540429cc0230c0e30e2242fef49d31bcf8, 0xde2016f6f5de7bd439af08e81d783a349d3fa80cb083ebfa5dba3446fbd0819854e82f4dbd26c2a05124122540429cc0230c0e30e2242fef49d31bcf85809a4000245fd8b0318c46c0d5cef136e65d4110874442000120c4, 0x25c000122fec5818d10a693bc4791080023dcc90073d691c235011e001d5384695d2dcc74bb4ae58d0cae11e23c001108244d3ccbaa70868fa57966974d20030bec234661486ed73abab46919e04818d7f6202d8c03166f2, 0xd0edecd015cef9aada76a94b603f5672f4755451da0e15a916cf12a036e503cbbf86a4b88816b2949d1823958ac1406758b4d21013b000e0210020000c2fab65ca67ae15d950ae6c0f8259c269001c1933a67001bfb8312e, 0x6c1cb81a687688d2009e98274e11b913b0260038170502604c00221c2fab46919e06e09031afec405b18062cde5bc402dddbdbb5f6111e3fed239a3580cba801a708d2ba5b9e835d2edf3997986ecae7966980adcc5a5343, 0x3fed239a3580cba838474de73a574b73d0260d798b4ae2c96f4b8516f66809d72f474ae743b89aa3aad1da0e15bab2cf24525406dca079080efe1a92e2205293a3954d214009800d2a0d01ab637083389d000d2bc9393f1d, 0x27604c0013b1889a799754e10d1f4af2cd2e4ec0075de7bd43a9740ebcdf934800188d80620005fc4db99735e9bcf7a80830e90009d80044385f568d233c0dc120635fd880b6300c59bcb78805bbb7b76bec24ec311b0357, 0x6a80386b70c51277467000c2e80853a308e781d73338c12a240069a1ac358007406faeee41493072a08004d1972b013b0004424dba69d4d40d2110800e3a310e8f54e10d1f4af2cd2e884000245fd8b031e17d5a67910813, 0x4424ecd198521bb5cea813601bcb78805bbb7b756936e65cd7a6f3dea0d274469fd4065841f40ebc1d38cb5c690d11be9937a6dfb496a3244150a81292888778926c6f4b493b21225e9c411572afd015568ce6433e13a282, 0xa34c6142a8bb892b0a993bcf606c006fe2de4ec0049d77e2288f000d27c75b08c44d247b991ffea8d2384035d2ae134be980adcb34eb43ef83100002419c31134f32ea9c21a3e95e59a5c67000c2fb097f62c04818f1016c, 0xd42d354b024000016eeded0c785f6bec25fd8831616c04804c670c4036803a6b48d4004c000c45fd89baef54e11ce74af25d13c9f98f164b7a5dbe688e7c681a5e8c572d239a37b01e8eaa8a3b41d6789501b23c5aca5556, 0xc0381c0891e001787d92e567381f301442a6002e432228800350005bbb7b4099590c698f796f1106918675e1f64b959ce07eb48c21011e00018d23083d400159d367f64bcb00e074e82612d44119c0034fe97d2bd77aa70b, 0x5e472b22e27c0ebb4ee89888262d2a3eb88a1a8a9800e65d8002dddbda04cac8634c7c448f7b8c3ece88f00000b7b409f32ec1c474ff50d2faa0cb37d0a8debaf193bba56431a63de5bc48f61ec5ac0f1c953674d9fd92f2, 0x6fa64da4b7ee20151bda1d6f49b1bc11ec4189b16153674d9d968836aabcb1380ec0ed904c1001e8ec407000d3fccbb0750d2faa0cb37d0a8debaf193d40d2002dddbda04cac8634c7bcb78e20c4d8b19d36765a20d23671, 0x6f604c31c5d00b776f69594c7bcb78e20c4d8b19d36765a77979231c8b89f03aed48ab3e8291e3db4f284a9d01e000c698b3199c08f00000b776f68132b218d31ef2de3a7f50697d51a5412732ec1d40cb348e6a0f3af719, 0x9c38e4eaf8164539c07000d1818e2e805bbb7b4aca63674d9f0ffb25e580703a74022b3cfa8e6a0ac0cef62d23c0000774debbc2398e95d2fce78f0e3e31cdc9b6884b6d2f9f73401edb028e87d57ab38b72fd19cd9bcf27, 0x41c6152358ea0d8930f26b590caad6953001a7f84696f54d28620e368e03c00005bbb7b4099590c698f796f1c2fb5f6100ee11d379ce95e63c5b9be97e7d17797936d19cd9bc80fe2247af0fb8f64b959ce07cc072550b5f, 0x6fbd2d1072619254c007604d25ac0069fe1054fb3953001a7f84696d2bbcb78805bbb7b40995967381d50af201dc7431a63c2fb0a2e80fe647f94c76ee7ba91c1b75e70155001f768dc79a395c6cab75a5b816c02d91853e, 0x2a7a3032e97d51a578475a2d7ccb50f54eabc6dbbf0bd0dc87ac7466fa0cf457296998930f62d4badd347b2a14c916210922cad78e49ff21afb4a980078af8cb2965001c0449092000038a9e97d51a578416be65d538db77]
private def sub_c_0_3 : List Nat := [0xc7a7f5016bd2fccb50ea8d2aa9faa755e36ddf90f58130df794b6069888111f4c707a99a49d02d98053a011f6a39b16b032de0034aea8643d15604fb2d80000771d00b776f68132b218d31ef2de385f615e1f64ce703af2, 0xecfa5e2e80fd18b3f99298edce0dbaf3dd481550073868ed1b8f0c92b9a19b2b66d14e045b68f46c63590a4c1150e0a980000abcb038634c787eeededc029d008a5a1cd58581a46c5a63400005de5bc579607e3b776f6959, 0x8241a807000e047a4b78005e4bd300f1dd19a7d5cf08d2ba5bb388a01fcc8ff298edc7779e86f6ebce1001cb68cfca7115c220505e494100003b8e805bbb7b4099590c698f796f12a6ce9b3e1ff64bcb0396fe11a574b717, 0xc2fb5f796f102698cac80ee3a54f10626c58ce9b3b2dce2bcb22e27c0ebb581e39609e16fc2f4c02c6373941d2faa34af08d405ac41f32d43d53aaf1b6efc2f43721eb0261be833d14d79a62326e9a3cef1fff36914b7c21, 0xc698d9c61fbbb7b70bec2d5bd83a5732d0dc87ac755e36ddc1270bf6ba2b94b606bcd31be833e3b8b316e8fe1a88dba7b2606917a6013c72e0c869a3118ab30096c307ea0098003ff87b169f514d0380980000b776f6863, 0xe329b02a37a689c496925a6fc48bbd5e01865670bead6422316024cf478e504011b477d097822660f0b429774672a446000642cdf1db3666584efa2e502389b1cb186019072032711800002e0701d8ef4be95e11deb506a8, 0x6fa6f7a7f5f6f69b02a37a0c698c0280ec7781d9c5e0c3f776f6959f6448c46601502047788e619cc0f1688c000016eeded01d8ef03b380c698fd9123d2fa5784013ea9a81a46a832cdf4def32e9fd7dbde1f5589a749750, 0xc0efc2f4d3fc239974de7a506276141180000280ec7781d9c0634c7a5f54695e11a83bd013ea8659a47326fbd3d34f5037a153aff196f4ded3625a1198b041a4688204c00013d2fa5784754e649a7a8719d40d2354196, 0x20c2dc00063027a7f847678bba5802e0701d8efba68c4c6ce2f05ddbda5670bed7c4189b1632dc4ec0f1c8b7f0b7d2fc3305e98058c00b119eab9f00f19dcd89b739e2dc99bc9f53bd41446000d3fc23b3e96f5403f938ce, 0x16eeded01d8ef03b380c698c467b224604f4ff08ecf1774b695ee9a32f0617dafb0ba6f39d13a23aefaa695cf867136e2ce139b0e3e68d21bdf26e3046dbcb6c3eb414ea90d30a68cef5d3bd61303791e46222a473f0, 0xc2fb5f616adc0ece30fde0027a334ff74e11a5bb3c5d119ec85bf1d01fdb94c725d48e0dba8780abce100346e3cd1cae3655bad2dc0b6016c9688f561c5b7ad1da0e60663437daa1140a611c3844a04c0033848c96ab091e, 0xe73eab9f0ce26dc5b9b7266f27d4ef5052820034ff08ece03f4671dedcdd500347e4ba5b9c3462b8d2c5b71e5bbc7f52383530155b2b81d2a18dc5f74de2478e28b70018ef1e625b14cb32288c00018d3180501d8eeeeded, 0xa0c53cf4800d3fc219ce60115d9f4b695d19cf79937c695cf8078ced3038f9a348e72def43899e2c96f55a5dd5854d1e0aeac4ed46f18d001c233044811454c0069fe11d9f4b68c00b8ec31af25c5bc71d1c5671dd05bf4d, 0x16f6ddd2b2d9fcbe090c698d82639642d7d44800c12ce5b3e9fe11d9f4b68cbbb7b70bed731beab9c74d68dc7b8e95c5ba7fbb771f6ea7a4f4800401c234b767531a56f6e17dafb0b04b671327df3008a828440eabe5, 0x140763b0c698c09e9fe11d9e2e8b7c7403f4671dedcdd500347e4ba5b9c3462b8d2c5b71e5bad8352383530155b2b813fda56eeded2b385f6162438b8b6c56f13bab8950a30c12d9e9f1f765483a8358e5909aed68b7, 0xd15ca5af34c108df419f1dd1e975ba2458847fce48927da59486892000c8afb335bf1e47b0793e645040000501c18d31dddbda56446013c77a7f84696ecf174a0e093d2a24e2e2d16fbc581f4dc73ea9915f6f22cd6fc0b7, 0xc72507302c0125d50cb348e649adbef4f3ee9a7a81bd0a8dfbaff19108de9bda6c0daab11850cf47080ea983154821070ad8bc248006a0e64803b03484d60034be95e11d69956a0d51d83a5732d0dc87ac755e36ddc1270b, 0x5624800339d2fa57846a0d51b5f6175432cd239926be6adf7a79f7ea06f42a75f6f61b6861a83ab75e0784d51600002dedbba565b3f97c12ce45be97d2bc23506a801c18d3188c0278ef0bed7d85ab7121c5c5bbc581f5a, 0x88204c0077aec1ed7992960002df4be95e11a835400501c18d31dddbda5644663bc2fb5f04b6767224841a89cc0b0145f60e95ccb43721eb1d578db77049a29a637de960cf8ee8f16dc352ea23e98e0c36d6747884a215b0, 0xe33a81a469fd2faa0cb37d37bd3fafb7b4d8151bd338ef496a2088c0000140763bbbb7b431a632b204c460b7d2faa34af08d40249792e2de38e8e2b38ef420d4b75432cd239937de9e9a7a81bd0a9d7f8cb7a6f69b12325a, 0xd85ab58a88348c23303e3acde249802e38638f08e1831548950433a3ee1b5d2fb71843c85b84da3f470692ad28c35945c886084c63cd7c4e2230006fee0c4c4988007fa7560145f0442dc000760e98e849000ea9cc934f50, 0xd7bae75da9d001d539969fd2faa0cb74febfd4350063c2fb5f56b05beccd608fad84a2b9d4b9d12a2dc0069fd2faa0cb74fea9cc934e92ea1c67503486fa6f7afb7b4d8151bd344e24b481e01300a03b1ddddbda18f0bed7, 0xbbb7b431f5432cd239937de9e9a7a81bd0a9d7f8cb7a6f69b04662438b8b378b01c796299c32a62d81f1d092c84e8d792eaeb48c171b3a16f98190b1853b7e19faf9cf023000617d85b5f56eaed61acb59b18d839fb5f9ee, 0x5d6cd527df616e003a32f22be0000280e0278e98063cbdb77703ae3238ce846760e658ec31e1762ac5b125ec654bc97564212598182df6f2657d9ac11cd02dc00321630a76fc33f5f39e049000d3fa5f546a00260140763b, 0x11800046760d3fa5f546a0e95c87ac34ce47c37a6732048ddf8db7d446e1f8ee95707a99a49b7701d2c5b01300a03b1ddddbda18f03e3a600b8f1e11c0da9759d0b7b15897126412bfbc77a6f6df0c133032158024afc567, 0x6ea7f80980501d8eeeeded0c785f6beadc48717166f16038f2c5338654c5b03e3ac84e8d792a15d48c171aaa6747dc4966060b7d99adf8586796a1d0e424929645a1aba8205b8000260140763b0c62305bb3852d8f316301, 0xc759bdabb005c6aab78e3c2395437a0996747dcc18aa44a8237b5e1f6f6777c01f609078f48706b0003462f25428c29f35700023384695d2fa334b7aaecfd378ef6ed49ce38f365530e0c2ab81d0da2b47b462b8d0da58b6, 0x531ce38eb46e3ddb8ae365d48e0da5b430aa2d9c08b762aae5ac77423c2dc0008ce11a574be8cd2deabb3f4de3bdbb52738e3cd954c3830aae05a315c69618c5ba46572c55a18b65bad81ba81300a03b1ddddbdb85f56e07, 0xe65cfb9b00fe73c5b97b7926c04c0280ec77776f6863c2fb5f56b15572779ac607c74c0171aaac784727a33a37e635826f8dedbd378af2543385af800d18ce3ba1f5a0ad600008ce11a574be8cecfa580280ec7618fd574d, 0xc7604c46708d2bd9f4be8c16fcf79973e01e3389b736e73c5b97b796bf890e2e2cde2c071e58a670ca98b607c75909d19c95e4a85752e3554ce84966060b7d99adf858739cd45bbb9434807000119c234ae97d182dfb3f3d, 0x600ceb1791c645e4446000c49878029c5de381d79609654baaee80e6298b6f6b020c62338ae32c70ce88e3a3c5ec17c888c000c531d3007479099d66060b7d988b0ecf004c46000242cec0980000b776f6863c2fb5f5680e, 0x26ee8f8adf4f414d598df616e00002dedbba03981314c2f878e2e2dde22319c6095e424b1c011be98df00af9600bd31e631bf1bfc460005fcc071e09200071778805bba0398a62dc3d892f6b02c0ebcb0488c1f162b19638, 0x16eeded16e5659c80e629dfb1386362ac0940b04de38e1aff15633901b0800bc187c7335f00018d8a805bdb7740730216e3e31c6376082dc002fe1258ed9c0f8000016ee80e6297b431b00c3f8959c339c7782318274, 0x16e016ee80e6297b4acfb0673825b0ae2186c5581617be9807c2b0df64bd30ae320b2d6f1d859000016eeded16e5659ce090c60398a7b0604d871bf155ca48f00df76c6d8400634c5f89f10b2966d9018cdf85d2bcdb3b63, 0x5e582461b01c4b62b208fe0267bb5cebbd7baff60b0bcf2c3599e78becc6d4480000b774073140c7ec1448c300018c4631500b7b6ee80e604c505b959c4fec19ce090b2a05826f1c70d7f8aae56337dc05b0b0b20003188c, 0xcc0a2400005bbb7b4ac91c16f81d71e2f11800002dedbba039813140c62318a859c0ea2717e60746d9d9d2e2c3e164000050b381c3188c62b7b6ee80e604c530bec2dafab7576b0d65acd3a304c71be38aef6c75bd1d1ef1, 0xc70d7e61b1965beab85e7dc89d034b359e11c678d033d3fa8041f1b13040dba6976fad81af1ff3bdd2bcdf5831644cb7b4c6cd0491182e9b02300070105c0b80012c41cf05b30005dcbb72235f00181f17ae26b60019cb3a, 0x5f37e1a8f5df55c2fa06961161d1acf08e340cf4fea0ef5c6c81b74d2edf5af1ff3ebd2a04758306d321ba5016e0002c805bdb7740730262818f0bec262a23144e71c1387dad8b76c389d715f4c03e1586fb25e97e30ae32, 0x2de00046005bba0398a5ed0c6bc979ef1bd9bd1826f6df02dc00005bdb77407302628230e2ef116f81f17e605e4e8db388c000230e2ef100b77407314c5b8782cded60418f0bead2fc3e304e38c6ebc98079fbe98c71e2f4, 0xdf0c037b625b15bd1966411fdbc4f715fd73a475debdd7fb0585e7961accf3c5f663630c0000e00b776f6b14746d9fcbf15c1218c462740b2c0b121c5c5bec5956f15c6c0182e425d57d988b3561d04733df8cf1e4d8ce91, 0xf27ccbb017fe11d3754740340a638ee970ca7fbb71d1543e079c6a47073e9a371e0ac154c41a82b8d95c0dcb696349185170b200002ddd01cc51d18631189d02cdedc2fb0b6beadd5dac3596b3c12d9fcbf152dec55820c3, 0x5e603acbd470b218c0074440c16400762ed0a88070000c6016f6ddd01cc518108c4e81659c011c138e38a8f8c7989f1cae56337dc05b0b00a0004605900b7b6ee80e60585f6beadc0e2dc61e3ade5c5778e32c70d9d91159, 0xc2fb0b56805e9bc74ff772ecbda7b32f301c18ea3829266894541800b3e98465e816ef02178c30b753446000d3450c618000b41deac8b7001c043b877001c074d05a0b400042fa76ccf065a947118003a6f1d3fddcbb7f66, 0xd42e340075d7160034be9f6c2001adb776be00354697d3ed6c00768582a88006efc077fd927494e800377805bd97a18bb161965bf04aff5cb8ad03000c3fbbc7c1432de002eededc638f3c26f2de650c006efde23e0006ef, 0x7ca003b26987c6003b10ce782003b476201eeec00768e7ced400771716df1d8800ec4aa554800d34aa5548005ffa81afb8d0ebdebaa755067c8785b9d6bc7d4e91ff810e980038e6e8e740069f71c003808750ea001b0b8b, 0xebf1e40035be9f1d00035b6fb17400744ea1158007442d65ac002ff648e9bb2f66553dd5d8bb5776f05a57aa7c7cd39b7396f6f949b687ea7111286ace51149bc9843eb3f4c2000717dc6ab452001da38a444001d8bb40e3, 0xbfcc249decbd9954f75e9b2b3b4f1dec7dbfb5346707a93b676d0aad2f4738116c9691c559308003b2744e7b2b0002ffd401d7bd7612d6d20cb4568bb1d38c85437b1e64737b4d89691c43a93a001c737a91c001adf44, 0xc6387d71784ddfbc37a6f35c400304e075e4bcf789435c58758b315bd8b880065dbdb8bb2feefde1bca9ab05bbd87570d560017830fae4a6a002eee4e969bbe618ee9b0002f86315c930c005dddde3bb26305bdd8bd70cb4, 0x49a5784587000bfd9263293b5bfb2f66553dd7a6cace3bd8cff76a68d3ebb5f6d307a3da5e8eae42daacd7e001d112c572001dc67d4fa001cc8f41e5e69d67b056f000c931baffc3ec2719184bdcb89d1b373080026c556, 0x3099231e337bc4e8f00dee5e37fabf10574d61fb32a9eeaeede0f59e72decf9c444a13f629183308003b27b6b0e002c3d8be10d274fea0ea9d5753105e80d678df1a066df644b74705c9ba1905001a57b3e9701f62c00688, 0xef722ebdec736c5711e2befc3d4ea35d7fc77c4600062ec5b15dd7000216e25ecc56c5ae4000ec821ae2000ec81c2d6800be18c572d8b001bbc02f61e9c81983e03bfe9d191aa22df824c22e5afc00192637c64bff0fb09, 0x68ddb74734b16d87f1896f66fe2c31a7460f7b2f40cb0c6003b32ff5528e2acdc8001d87b374de3bdbf52763ed5db3b2f69706155c0b46ee7c7fbb6ef00bdb5a5a5a6ea803470b66c07fbbab381195faf863122f62ed68ea, 0xecc2b4610f5a42d7512a023be2debb3fe259ea2bb000bd8c56f16efc2fb0b56805ec3d9ba6f1dededd500763ed5d95a376dd1cd2c5b7736c07fbb67697362b47ac226ba894ef8b785eff8149d30c618c006efec3d8fb5765, 0x64eca7bf6800c60e2bb62c0901df1896f60e9d002000c47b5f616adecad1bb6b4b7fc614d352144a8091642f8e711e9b0294e02fc24577090003b374de3bdbdba9d13a98c70a78bc580019bb39c7985000315c2fb0b56805, 0x61380d838630017b3bf315c46120006312dfd3bc5b37070003b0f63ed5d95a376dd1dd9ba6f1dedfa93b6769706155c0f73e3fddb7788c0083a802e17696968ff772ee0325b893d6ea8005b360eeace2ebdecbc4c5711e2b, 0x4b5dcf8ff76dde016e4617d85ab7b80c96e2dd5003600080e03bb01090c5d8b1e0bd6ff831de1306678853d12589d0a3d2f8780a639cbcce26b802000ec9dee398005145ef38ddd78121c0902935d2f13a000ed004809000, 0xd49d8fb576cecbda5c1855702d1bb9f1feedbbf0bec2d5a017b6b4b4b5a385b7756700117980ec137c2a3f8b44a2a0c02028e62dfd342f00800046338ec3dd7b2f6368ddb5a5f6ad1c2dbb374de3bdbf5276ced2e0c2ab81, 0xdafb0a38a021192405416a24800070c511500037f706248230006efbd17ac31881001d9040863001d100a038001d87b374de3bdbf52763ed5db3b2f69706155c0b46ee7c7fbb08c008216e25eb00800046761ecdd378ef6f, 0xaae05a3773e3fddb778056700130f877edba3af00eaeead2c5b25ab9185f6bec2d5a7fbb9360070325b73754002042e01fac247ad523b30a2b41493324818c1f62b4e883095bc0418003a220c4180026657d33c9d000617, 0x706155c0b46ee7c7fbb6ef00ace00261f0efdd7b6b4bd1c2d92d5c8c2fb5f616ad6ea801b076bd1e8ed0718548c911ff6236b460c8577e7a2048b55aa9364cd3a000e8891122000ec3d97b4f66e9bc77b7ea4ec7dabb6383, 0xe9bc77b7ea4ec7dabb63830aae05a3773e3fddb778056700130f877bc0bcfbaf6d697a385b25ab9185f56f336c09d2b081228eae6f14a37a24649990a1864ae5d119001d895cab9001d87b2f69ecdd378ef6fd49d8fb576c, 0xed5a385b766e9bc77b7ea4ed8e0c2ab81b9185f6b8acd85ab464b6e6ea803b9f1fe66d82b094757328de8e282664286192b2a1b8dff4ba151b88ea9af3e83cab9de2be43053a395aea10c60800ed0ac93a000ec3d97b4f66, 0xaae05a3773e3fddb778056700130f877edba3af00ea5e7dd5a58b64b57230bed7d85ab5baa006c046460a3b41c61456a467fc49311e283a242899f7e7a36a8a48c1001da0a4949001777b0f65ed20170f877ec6d1bb6b4b, 0x4b42d9b07751837a2f61dd025585070adb54e4414933300419de8c1000ce0025e05e7d87b374de3bdbf52763ed5db3b2f69706155c0b46ee7c7fbb6ef418306f45ebbd8c508c800ec3d97b4f66e9bc77b7ea4ec7dabb6383, 0xddf85c025e01d4466d68c124816c2e5e80080036156141d6a8149330b2ef483128f4c490006c2300167d3059001d87b2f69670012f0119b5bd8fb5346edba38752f3ecdd378ef6fd49db1c1855703dcf8ff76ddf85f6134b, 0xed4d1bb6e8ee9bc77b5e8fed97a0095ec5e8b9af5f7e48988e198d5154e9c8c800ec43546a8000b6172f40c1001d87b2f6368ddb5a5f66e9bc77b7ea4ed5db3b4b830aae052d770d1c325b88b63fddcbb9f1f6c1dd59c776, 0x4897afd95ad2483b073b5d3a71a073800bce525221af0018aef52e5292003b0f65ed20143be17ec7da9a3773e3fdb4609195724a2f3e23b5a04bbf0035cc464006ad28eae5e8bc42a04a0000c1ec3d97b48050ef85f56f63, 0xed5daf47f6c5c97b17a2e6bd6205223a78662a840800671d87baf65ec6d1bb6b4bed5a385b766e9bc77b7ea4ed9da5c185570296802dc8c2fb0802770192dc5ba9feee5dcf8fb60ed7a3e9ade0c3e466b098515a6bd235e8, 0xc2fb5f616adecdd378ef6f6ea801c19feecbda7bf621eeed9cfa640f2e6bd0610d3aa69a19fa80f900d1b000e888d906000ee3418d7800c418de3e124000a3fcbb01e2bdfbbbe40232003b0f65ed20143be17d5bd378ef63, 0x400e0cff124603dfb10f776ce7d3201af418434c29d534d0cfd44030f81f0004c3a6ac151b000ec3d97b48050efd8fb5346edba3879b16c2fb0ba6f1ded7a3cff76c103826f8305bfc46492301c428d9b39f430a6bc8c800, 0x671dd5a58b6ecdd378ef6fd49db3b4b830aae052d005b9185f6bec2d5a013b5e8f0ee466eede846d30d725f4bfccc03e5c46118dd80e2174fe23c28aacd10cc4723b8701f000765ed20143be17dafb0b56f66e9bc77b7b75, 0xec3dd7b2f6368ddb5a5f6ad1c2dbb374de3bdbf5276ced2e0c2ab814b4016e40e76118dee2004be8cc30bed7d85daf47f7ec43ddfc4785c819a08ca0c11d0ce1c23b4e8003b271723200073f61ec7dabb2b46edba3879b16, 0x4e8002342e7bc51a000367f16b9d3c4518d0003a4b218a2002f0e018f8ac8000041cece318b05bfcc5bb0f75ecbd8da376d697dab470b6ecdd378ef6fd49db3b4b830aae052d005b91e7d846374e8b9ef1278e929d000338, 0x6718c582df461ccc2ff316ec3dd7b2f6368ddb5a5f6ad1c2dbb374de3bdbf5276ced2e0c2ab814b4016e4617dafb0b56b75401daf479fec249d0922b28d1dfb10f776ce7d3c2c51c806bf34119418434c29d534c23bd4403, 0x697dab470b6ecdd378ef6fd49db3b4b830aae052d005b911a24daf44e83e379ca35cf8dc923024e8003bf777c8128c0079f56526c000041cece03e63160b7f98b5ddbd09d2342f4f3eaca38800bc5e1628df88d000073804, 0xa0c01777ef038bbcb706356080459166bc6c2b0dc301c7ece6f82f25cb864dc00000bbbf786f2c6b8f8dc3372738fd801b800001777ef0de587317281a0c00193b29cf526c000041cece318b05bfcc5bb0f75ecbd8da376d, 0xd6f866f56d7d5cc5f585e2d65accf70fe6359f992b18f1b5cc00005ddebcb781c5de9418dc536decc132c322023bcb11647d6f8fd9bb3964d8fb18e455cac6b0cdf1dafab98c6b0cfdac8f76b3ac20037c6f9023bee9b000, 0xde07155475df55c2fa06966b3c238cf1a067a7f5071be3a40e44b74705a5dbeb5e23a14fa674ae4dd63532bb699a65a48b64906de67380aec00191005ddfbc3791c5de9418dc536decc13145616018c59ce2a5e596311647, 0xae6bc6f15f25515db997602ffc23a6ea8e80a6160870e3ba5c328853fddb955738d48e0dbab46e3c155007223c0573433655bae05a3e997d8d2f450ff3327285b24ed1ed76aaa2e1d860c553a18d6124c652658200002eef, 0xded889820116458a160df0becce598e3f6018aa08c6bbc4e8d78deac26c456080062ec4a35df25e2b8ef546b000c858ce7a6359566f2e8be31ac00005ddfbc3791c5de9418dc536decc131432202391d795616018ab18b39, 0x15b1e316800e001ac3580067001777ef0de58a180631c5596323af15c7867c5c6b1595cebbdaa001b8370d77001b8eb0eb7c447b992e7fcfcc9eb9800c39b8eb0800dafabb59eb0d651ac00005ddfbc3791c5de9418dc536, 0x4464cce3cc87ee05b3800000bbbf786f2c5188bbbb00c54ce318de266fe2f2c647e65d80bff08e9baa3a02cd5301af8ee970ca21bb72aae71a91c1b7568dc782aa002b9a19b2b8168ed2f450b64b5a3eaca2e1548221120e, 0x7dede4869f578f3ac9f086001a509f13e00001777ef0de58a3117776018a99c631bc4cdfc5e47c5beab85f40d2d29dacf08e33c6819e9fd401db8df1d207225ba382d2edf5b035e3fe7d7a674a811c9bac10ad4cd31ed349, 0xebd29f4fea032c1d9c2b7eebed202a21de82de9bc2bc4d8968efe7b874838569831548222f086001aa178a9f45d5033d800d28a7d4f800bc4ce3aa708d2ba5bb386bd2eb379f00fd19cd1a4736e73a209b086e2c568e3f2f, 0xd2600002eefde071699732e6a0f39ea69ea1c2344719e81d7b4fea04d6a7dc2b7eebed210ef416f0af0ef9ca9c19c000005ddfbc379628c45ddd8062a6718c6f1337f17963239c5ce021b99735079cf534f50e11a238cf40, 0xddfbc379628c45ddd8062a6718c6f1337f160c72c086ce18b7aefaae17d034b359e11c678d033d3fa838df1d207225ba382d2edf5af11d0a7d33a5726eb0af35334cd32d245b1b7d26e00c2cce10c000ff6a853ebc4e3ce3, 0x697a285b25ad1f565170aa411089070ad8f0474003386018c59bf8b00bbbf786f2c8e717d570be81a5a53b59e11c678d033d3fa803b71be3a40dba382d2edf5af1ffe987d793408d4caecc1b49d26434c29a3f5047400005, 0xe82de9bc26c576968efe7b874838569831548222f47800001777ef0de58a3117776018a99c631bc4cdfc5e58c8e7148ef32ec05ff8474dd51d0166a980d7c774b86510bdb955738d48e0dbab46e3c1550015cd0cd95c0b47, 0x26cdef43f1810bc5ba991b38fcbf5636c7dede52ca473aa434fabf59481741293204a00286cbe04a094003386018c59bf8b00bbbf786f2c8e71799735079cf534f50e11a238cf40ebd29f4fea032c1d9c2b7eebed202a21d, 0xc331e000005ddfbc3790fecfcc9c8e80000bbbf786f238bbd2831b8a6dbdb146585838c19c622eeec03156316479bad55e266fe2c4311d8f1d77aa708d2ba5bb3f250d7a5dbe34a59bcf807e8c19da6071f34691cdb9ce88, 0xbbbf786f2c8e7177a5063714db7b658d6e474f746b04b8a19c62262eaa32adf0c093ad8df78538c01554fd33d73ae8a8c51800382a8c5180034a29c53800002eefde1bca3c62ac70c0190e39c5a0030beefbc187d792e5, 0xd0ebdd68fc518003818fc1f8003800680d0000dc005ddfbc0e2ef4a0d4db7b2c1c60ce379628c8f9635be225d0474f746bc5ba334ff08d2bd9f9ef3219dcf807f34e6dce744136e2c71f97a8c6f27d5460005838c3ba68c, 0xe04730e600000bbbf786f238bbd2831b8a6dbdb112e804ab0718338c5191f2c6b723a7ba35e2d62f955545f0c08c6fbc300519a5f54695e11a83aa196ef49af9937de9edd3a80546fdd7c198766f48bba0a6c4b50ea148aa, 0x8d78b58baf1d2faa34af4a53e5ff84686e43d63996a0ef5d578d824d14d81a670b6ef5dac337de3ba3f84f0d6bd7c111a486e9d30fab23ef1d39c18b83ffaaafc3000eda995d82110183589408693634e61c702cfec40000, 0xe9bc23b3add6c001777ef038ba594c085e3ba3379628cb191d802aa2d38c6acf4e3062a9041f49753c81494783d154569690003862ac55000a30129b800bbbf781c5de941a9b6f65838c19c6f2c5191f2c6b7c44ba08e9ee, 0xc5196160e3067188b23eb75e2ba08e9ee8d78b58be26caac9d46080d19a7fba708d2dd9c35faae65ce3a6a9868dc7b8e95cd0cb75b2f6e696d0f4571fd48e0dba8b6d1e1582a8c93c08b9c0b714b45a71ce456321580069f, 0x4a000406190ac00160e3067001777ef038bbd2831b8a6dbdb79658c500942b080c338b48b831647de3a766eb5409400005ddfbc379622c8fadf6bc6b1587babb91dae6c62f888000009402eefde1bc8e2ef4a0c6e29b6f6, 0x1e4f997602ffc23a6ea8e80a638ee970cbdbbc0aa1e71a91c1b7568dc782aa002b8d95c0b476968c1270b6a865a400005ddfbc379647d6e7177a5063714db7b6225838c19c02562b966f02f20acba3d93d423b8b4f746b, 0xbeccd56080000bbbf786f238bbd31aef8ded88b0e025f34aa980301c718f63e2aa0018e7bbb0655400012805ddfbc0e2b04645779791b8518000b4944ea9c234af67d2fcf807e8cf02a879b73926dc5b97b7939279a739b8, 0xbbbc12a8c5557797961da6cc8c8bdf6b55418005f1beecd2d5000a0d7def8825518aaaef61dc72e1971d3600001777825518aaaef2f2de1bc8e2ef4c6bbe37b61cc3ac871cb005c78a960d06000c863e5f2bf193d845f0, 0x78df7a79f74d3d41bf75f43bd05bc2bc0da77e825ce001a334ff08d2ba5bb3f3de64339a573e01edec71f34691ce7447181322178b25b236975b644048f73800005ddfbc379635c7189990b08be57e2f85f666b4d800506, 0xedc7d345375d1e8011740d844616e700062f77978eefd2faa34af4a53e5ff84721eb1ccb5071b048d81a670b6eedf7a5f0916dc35af2234badd3a61c9706af036d609c6616e8800b9da5f54695e11a83aa1964d6d2399735, 0xe71d354c346e3dc744295cd0cb75b29feedc7d1a5b43d14d81bb6a4706dd45b68f0aa8011738184551c0a20e30a8666a814000cdf27b1700abc777ef038b73ae8e8cd3fc234b7670d7eab99738e9aa638f71d13221743365, 0x7403a074000b9cc0002eefbbcbc80a697d51a57a517fe11c87ac73269ba83aa824eb5ca5b070b94e1db84b5e6e8724ffbf722cf39ed162028002e7337c9ec5c02eefbbcbc978ef038ba334faa1e11a574b7670d7ea966f32, 0xd3ea8784696ecfcf435acde64df06734ae7c03f4c37b1c7cd1a4739d11a1f8c085e2dd4c8d9c7d58db275bef4b291cd711421a68e44014000c0377af2d51a57846a0ea865bad732e6bd3fa83496fdd7e5387645d0a458bad, 0xcaabed8be2a19c00002eefbbcbcb786f238bbd31aef8ded8a32c6225d187178b00c554d80a74ebc57caf85f662ec65890ce0280019c333c9f9eb0ab255d59546700000bbbeef2f25e3bc0e2b37c9f9c98bdce0283a34be8c, 0x4a01777ef038a33982322bbcbc8b4944ea9c234af67d2fcf807e8cf02a879a736e73a209b71638fcbe73b793cc03c0002500bbbf781c5de5bd31aef8ded873112e855577979014c73ddd90b236338e2f85f6c8accd75667, 0xea065b5429f599d79bf22e4b1524a200019dc7474024e11d67db0ce001ccb9af4dec03a0002f13fc71cf98cee11a7faae97e80a7d664ed19c00178e960d7dedfc8ce00045efb33866798333b3404a00146506c6003c07800, 0xc6bbe37b61c5e203c12962bc1d3818b37cc0094000055e203f77a8967198067105e645138474dd2ba5bb3f3d0d7def8ee97531dbb46738707a91a371e0aa57343365702d2f45230d1f0ad2c16200033882f325e3a7fb0697, 0xbbbf786f238bbd31aef8ded889746287a8c57d902500001777ef038bbd379635df1bd807af20298a317b156717800a00000bbbf786f238bbd31aef8ded871788256438e6f9300063e680a01400001777af2de1bc8e2ef4, 0x1fbbf786f2d6e7177a635df1bdb0e6225d0052f75f4670475981ee04a0c58a962cab89993d8be9de159367a02800002eefde07158aef2c382198b96200001777ef038bbd379635df1bdb23e59c5b1ac1880001e052f7338, 0x3fe7d4e94082d200192765ecddd5d8bb5776f07d53e3e69ce5bde87ea7111286ac51896555000717dc6b4a8c000c924ef66eebd378e9fe3e9dbc8eb753d05a400771a1c47400005028095839c506200377ef004a00002af1, 0x43a003a222e9cc001b0f419aa001adb7e6fc001c74e682c0016ec167a8001ad993326001b0a9f53e0016eb497180034ae97d3eb74007444d29a40038b718aa8002ffc79850b4aaad40d7dc6875ef5d53aa833e43c2dceb5e, 0x5be5a71a64063389d80892c28aaba4d6fe6b2b0cb4560789a5c66a053fde935c5d8e864f8c88b690d11ea4160a86f74937e9aa488d91f491d3990ef124d8d55bc2d24b42d4e55256a866a83388a1c001b0f5ba0c003a221d, 0xa86f63c9223647d2474d56abc49360b54b4d5080569b9c000cb474327177500f175a1681ecf8a5c60eb480071d3e27c0005fec915574995865a2b269d402603ac5d8e9c65a405437b1e64737b4d89691c43aa6c001925ee, 0x689c482a48e6fcd20def3571848935b377a86c8fa35516ad5080569eef90953a0c9f14b8cf5d1000d8553aa700185f56b2463f9eb13aed602249b3d36555d27dd56fe6b2b0cb4564d3e65c66a0ef49ae2ec74e32d21a23d4, 0xc28002f7169c68c928764063389d80892555d26b7cacc298b400617d5b7faf76a0ef5d853596b691cd4cb4560791763a193e3222c2a37e9ab2390ea6c6f096ae8e09394a8e0b6140005afb0c56e3265a2ec74327355366a0, 0x704e080035be3796400105ecbd99dabbb782d2bd5348e69ce5bdbe511d6b48dc444b69438c36c8488c72c000716db1b6000ec896d2d800c2fab6ff324adf853b2f66e9b2b3b4f1de9223bb7e09c78dd6d6919400fca019bf, 0xc815bf9acac32c0f134ea04d6a9e3a3489f0df8e9a1d6f185000617d5b7fb0a2aac138f32c6a06bee37aa755cb209153f1a067daf90c5de3ae0b47f58192935a672616ca8eaa54244b8500038ea855080038eaa95500038e, 0xed3c77b1f6fed4d19c1ea4ed7db3b6855d1ed2f473814182d92d559d180029ab07c637c1726700000c6f75f4660cca4dd0ebfcc92e762d5fdc5713dddbcec669b30ec299df33af5b9c002875fe64985172b01c13ddd55749]
private def sub_c_0_4 : List Nat := [0x4b4d50805692d2002fa5ee5fcb7d7ae27efd7f98cb1fcab9dd8769d0017bb3865664ec76875fec28bfcb4d36c13a3082e58d40d7dc6875ef5d53aa824067c8785f1d73ad78e81f53ff0234c0005ff277b2f66553dd7a6cac, 0xc4785187667ceebd70a0000637bafa33066526e87324d3199f4e969c6991b2ae40c5ac558ce56c4ebb5808926ceaaba4d6fe6b2b0cb4564d2e335077a4d71763a719116d21a23d40a86f63c9223647d2474d56abc49360b5, 0x638b70a2ffd184174c765eccaa7babb5776d2bd5734e6dce5f29363a11127ef283eade70a000d184157fea06bee343af7aea9d5412033e43c2f8eb9d6bc740fa9ff811a6000031bdd7d19833293743aff62d5fd89d8cb24, 0x17bafa33066526c18b24a1d7fae7169c28c7d7767ac4f8258e8e45fd4d955749ccec3b204ac32d848be2d88e8dfb16a5eadc3900035badd5b8007444bc978007444c38b4003615b0b60003612f85f0005eebe8cc19949b, 0xd49db3b4b830aae052d005b9185f6bec2008dd500773e3e7f98b07cc62c16ff471dea9d0b7e090de5a4e5af4c03e7c453f2220755e4ce227e1f0007719c538800764114228005e2f0b7e190aa2c6e390b4800649804720e4, 0xbdb82638af4238ca5656578e2003a6f1d3fd7a98bb02efd95efb892652cf53a30b623cab3be3c3f2cece89a05ab1c400771a04b540076834068000768ec4b553a0001cece3b0f75ecbd8da376d697dab470b6ecdd378ef6f, 0xec6d1bb6b4bed5a385b766e9bc77b7ea4ed9da5c185570296802dc80081f2f3e2364f1c6875ea62fe3f2bf8b6537c318f2a0f8002f3d0262f75c65d8b613e2b19d0e00188fbf6576537897a2e7be18ad8428fc65408005e7, 0xc47df8020e7a1cc9ef3e17d5bb0a35f8fa6cc231978de2ac06f1329d007bb5cebbd79af634451d7ec6d3c642d837380000567130ec5f97bfd7fc08d3600179c02dea62fe3fbf78b9877c3188035cd438000e7671d87baf65, 0x67001073f61eebd97b1b46edad2fb568e16dd9ba6f1dedfa93b6769706155c0a5a00b72311d0eefd73b15f8ab16b9d91d7ebfc5a6bf000671d87baf65ec6d1bb6b4bed5a385b766e9bc77b7ea4ed9da5c185570296802dc8, 0x5e96b48e32959589c4962bf2e910bdc2244a602a6bec28a4364c145001da0a2945000ce3b0f75ecbd8da376d697dab470b6ecdd378ef6fd49db3b4b830aae052d005b9188c025e71cf43abf5d719762fa73095cf8cebf000, 0x6c1daf4787c62a216f3e23afd7b704945bd4c5d22302efd806fb811616c4701610930b91985cec799a0d0332ab310d04029b4a0a400321647806e7000bed8c572498001826f6e23bcf85f616adecdd378ef6f6ea803b2f69, 0x192dbbb8773e3e7fb11dea64fdf98147112580408e025c81bf1e1283a26801d4fa0f86a0a2800ee372c3e0001cece3b0f75ecbd8da376d697dab470b6ecdd378ef6fd49db3b4b830aae052d005b9185f56804ee0325b8f73, 0x28a3cd8a881c625bd8286fc025a52608a396fc8d41103aaf25c893f14e2f28b945001d112624c0000a6eeded55bd840905b67182473f75ecbd8da376d697dab470b6ecdd378ef6fd49db3b4b830aae052d005b9185f6b804, 0x488896110b7000017b0f63ed5d95a376dd1c3cd8a881bd98c51b16972200014dddbdaab7b08120b6ce3048e7eebd97b1b46edad2fb568e16dd9ba6f1dedfa93b6769706155c0a5a00b7230bed7d84011baa00ee7c7fb5e8f, 0xc59c8af428a00002b38bfc8d808dff250000148e7671d87baf65ec6d1bb6b4bed5a385b766e9bc77b7ea4ed9da5c185570296802dc8c2fab402773e3fdaf47dddbdb8242d81228abd2d6b91c46c9fbf4711244a3158b7, 0x610514000290b639c5bd7e62cce3b0f75ecbd8da376d697dab470b6ecdd378ef6fd49db3b4b830aae052d005b9185f6bec2009daf47945be0c16fa468660e45622e78a3e1651e68232830474338708ec14800249e5fc7b91, 0xec3dd7b2f6368ddb5a5f6ad1c2dbb374de3bdbf5276ced2e0c2ab814b4016e4617dafb0b56b75401daf47829bd08da61969be8cc0a2ae7c4328e28c71232830474383108ee01c3333c10694829001147c2e688e200092637, 0x986c58b4af1c03e2e3e0b7001dd7b33155724784080001e8d814800009d87b1f6aecad1bb6e8e670014738b7afcc5879b152500a638a3660a006f463110200400005c02ac981308bd130e388000082debf1281cec558b338, 0xf1e39f145cb00126fa72f1c037a9845a50017d19878593726c006c2bc75f800025dde96bbab38052204e2dc8a6b30c5bb16cd3b831a0ac1cf8659bf855e247afc32416e002f8e325be478005e2c42b8073800dde0a6e4535, 0xe9bc77b7ea4ed9da5c18557020045bd7edde96864b6e6ea803b5e8feeace2e453598788d93da5022c8f375cb5e21ae7374e65378f2b8858448ecc2c277d8114ccd24c28002eb8cb5bf8a2f1800ec81ac35800f177a99bb17, 0x9cd62cb16205151ce15962001d87b2f69002094e2885e9bc77b1f6aed7a3fb63172c508922162000ce346631be003ebf619bd5b5c56317dc1ca82b3506a000007831c037a98468c000013b0f65ec6d1bb6b4bed5a385b766, 0x4b5daf47af1f6539945620c64d43c2df861421922063844218005f2e54c29a8000ecb1cd9bc2b5140030a761ecbd8da376d697dab470b6ecdd378ef6fd49db3b4b830aae040200116fbbd2d76bd1ece3465f0c621bda82f1, 0xec3d9ba6f1dedfa93b1f6aed9d97b4b830aae05a376dd1cd2c5b0b7afd85007886c33806f56d7159b802b3020ac00000eefec3d97b4b382c578037e1fc2803fb1b46edad2fb568e16dd9ba6f1dedfa93b63830aae04020b7, 0x631a033f3275020030ceadd851ad9c6d715821b5b9eedc15deb0923dde96bbae01bee03c5b829647721c36232c4c9d74e805020032067dcf8cf0b1000ddfbc261a8116e00377ef0dc15df79561de74d661f8410c00000804, 0x139835af1ddfd9ba6f1dedfa93b2f69706155c0dc8a6b30d9274ebf0a6bc2e2e052b7f15e14001d93a229a53400012eef4b5dd59c619d5bb0b6b8ac8d75df70086ac3adcf72816057a81488138b7229acc32c4c58b4ae9, 0x1d133ee7d001782f874e2f725517619d5bb0b6bed8db5b736f6e0b9d7e199336c279f40033801fbc8e28eebe98f04091c664d6afc2a260789d672dec41782f80e41020027306b5e2097b2e14de58b94d614000a6990a9a, 0xd1c2dbb374de3bdbf5276ced2e0c2ab8100815940af1ddece012881a6b30fa77754b5723b5e8f9cd9c7b80c96e3dcf8ff336ea7fb0e63c5c951c9fe7d92b88089892d317e3c2829c47df8f001235f25400323544c0c72698, 0xed7a3fbab38c28207176f25bf7231be2b05220400338ec3dd7b1f6aed9d378ef6bd1fd95a376d697a385b766edfa93b4b830aae052d00400215940e145e209777881b912556fe37c560a440800003d87b2f6368ddb5a5f6a, 0x5bf7229ac95baf71184422c6e61408829646fb33719947749213845c280036100a00c02362009c2fb1763ec8d95b2f666cd92a003b0f65ec6d1bb6b4bed5a385b766e9bc77b7ea4ed9da5c18557020100085650209777a5a, 0x400db9c0804003bbc2b2815e21ae73081c299f4772440c6c5211001001bbc2ab814b5dd7b2b38b914d661b17b885a611011052c8f3757e47661613bec08a6669267d000155c0a810d6bc412eef4b5dd7b2b38c5d97f796cf, 0xddece30ceadd85b5c5646baee21ab0e3cd6ec08919eec037dc078b7052c8d7fb86c4658993ae9d00204006a0eb4bc9184290ac001b0b5c008003b0f63ecbd9ba6f69ed4d1b8ef6bed9db7b7e8f697a39c1ea46ea2d864855, 0xef51e62b45d0a923934f199aa9b12d6ef0ac0f39aa1d6f1a81a426b01e0a69acc393b5f98bf4e16f88d9496264f95cc3a0e502af0e5015852d700070002a0540035bb20af00038e9c0a04007446c39ecb10006c2af05b800, 0x959de8cb4748f315a2e85491c9a78ccd54d896b778566fc206700ee56e9118a1629c0001b0ab756e001ae6ef0032b0cb45d8ad1d23ccd56fcce29acc393ac5d840b7c6e5896fa44c3938000001958a7ccb4746fd39978b38, 0x11b2c0300000c02004eca00c0036100a012003610090100033d80800db2003000cf7b0b63e7b0019ec03008d8b9ec006c2010020006c200c018006c2d899ec0074e613e16fc61400162fd9031b200019b9442880019c001, 0x288d714f9968e8dfa732f1671dea3cc568ba15247269e333553625adde15b496a0689c496926b73b9b31958bf656430a74e16f274b178593788d08244bf0af00308b1c84940aa3b298ef00400000db0b0becc00c00003009, 0x9c00230ceadd85b5c5646baee20300df101ecdd60573a6ab3004000e88d87c72cc000d85662c0001b099c3021014d661b0810000000cac32d1d1bf2f19cca7c0400964293005008000d6ea280a000d8560009000006564e0, 0x5c990aca8006b7656bb8008e8df804b2149802ab9800ddece30cdead5bb0b6b8ac8d60a55960110dadcf74e063151443000dcf9f2a2800cfd9fd93ce0000ce000cacef465a3a4798ad1742a48e4d3c666aa6c4b5bbc2b37e, 0xcf872a0b1e8311126ca800cf7782f874e06385072184cf800007b239879ec00001958ce3bd1968e91e62b45d0a923934f199aa9b12d6ef0ac0204329f6fd39978ea0be57e00578542603c14d7798727715815c46b7e14b1b, 0xbc1058e567d00017412eef8e8dfa3cea0987127791c50298891f2af60658b3e000d34abd578000032b0cb338ef51d23cc568ba15247269e333553625adde158040865e2dfa7329fae60f39aa1d6f1a81a426bb2a22f3de6c, 0x3a6c0679e273c16540038e9e73cc0069a556aac005950032b0cb338ef51d23cc568ba15247269e333553625adde158040865e2dfa7329fae60f39aa1d6f1a81a426bcf79f33ed3593bd3b1bc9b5bf9033e0000280c44b1e7, 0x75eeb47e068000d84698d3001c0433066001a515eabd000ce000cacef465a3a4798ad1742a48e4d3c666aa6c4b5bbc2b00810cbc41e7356fc875bc6a06909aecae7cbe57e3c280f0534d661c9dc46ac315b1b652b7f212ab, 0x937852fc6232c4c65082bc1a69a9080006b76bc698006700065649d9c189bbd1968e91e62b45d0a923934f199aa9b12d6ef0ac0f39ab7e43ade3503484d6e3014d7ec471ad93b1bcac77d409ca3850a7024f30d0199558d3, 0xd6f274f76464209a814868c46aed93e56010003a7785c28392fc26a000ce000cacef465a3a4798ad1742a48e4d3c666aa6c4b5bbc2b00810d655746265bf6424ee469c1adcf72f1b17ecba729f6fd39935b9d57aac034785, 0xb2a001c75c5b2a0038083b0760016ebe17c20017a0ed7400e63b5254051d8005f866584186278efc249080000032b22b1968ba15247269e331d23ccd54d8969bf77a671bbc2b00810cbc67329fb2aba3134e0b17ec96fd90, 0x4d3a4a2b7198bb1e66aa6c0a923b50344e24b49bf21d690488021bd4d6e779ab8c0798ad622105e9e1f04b6714c780411f4364d545ab5420141876b886e2e809c0398ed49499225300809b33e1f4d16ca342f1841681dd95, 0x22c8ecad35bc180d7a595000c8c08b380032b00400593b158cb45d0a923934f198e91e66aa6c4b5de982de7c46c9ecab0862fdfad7e03be4ca508657c64d89b3d95000bd3c6e0951f6bc00623bcf85f616ad00b2b0cb474, 0x6600065600593b85f6bead079cd5349968e8df90eb788f3a81a445d37b1582a26bc67e164de68c4679d8b30ec4f28fbbe125e0bd5062a7a8b9e67c55763a678e9a49b8b4c05f8bf000e3ae4dc5000d6eabd5700002002b38, 0x1ec93574ec2be1535000b2ace000cac0100164ee17d5b158cb45d0a923934f198e91e66aa6c4b40f39ab7e43ade3503484d7de97a609bc0515738bf64222cf4309c4f28f10b1f54f7467c1d317e00173b385e978304df4, 0xbd97a37ae1162ec58f0082625bccf8e233e86cb0951064ebad94b5554b95b210b59f0978be3543074c080569abe001add5fa600034d2a554a001c7510a20001559d39f09a80000800ace2cadf46602fd35184be57e3c28bf, 0xba2f518ab07c477d575b106607c709666a20b62b48006700065677a32d1d23cc568ba15247269e333553625a0ac3e00400593b85f5683ce6adf90eb78d40d13893482446f535b8cbe57e301b3202279d3561f2de51583a78, 0xc093e0f4188aaf8100019eb8aa168cfa8291810002ab0b50eae48006700065677a32d1d23cc568ba15247269e333553625a17e1580400593b85f5683ce6adf90eb78d40d2135d5f64222d919e83089abd916fe9cc259bdec, 0xb2770bed7d85ab62b1968ba15247269e331d23ccd54d8969bf26b73ba81a2348ef42feb4af30dd826f042944a810c00a7f4d7270232360b85573d574266205745c17e00315b0816f8caa6ac0c2a000a2e045cf8100026b, 0x60b88d93a04bbb826b4e7cbd4c218b8b7c057dd51b62616c472be82652a04ed2cc3ab39565acb000d8565acb00157d79e7c000728e5e03ad20022b269e332b0cb45d8e91e66aa6c0a92384bd0ec041590200067000656008, 0x1001400cac32d1d1bf338022c8d65d35bc180afae7c498cc309e1067f8b56c4e5596001add6c9ca0019181117ece000cac0100164ee17dafb0a2b1968ba15247269e331d23ccd54d89681e7356fc875bc6a06909afbd78b, 0x82c79c889a8cd16e9990bce9d5aa540391ba44dc9b93000d846e8dd000d6eb556a000e3add5ba000b2d9c00195802002c9d079cd5349968e8df90eb788bb15a3ccd5d40d2135d35bc187d351e83cf9f2fadf46615b0000bf, 0x5810a70156a300808f3ca812e0010ea134993165400017f5b3c5acb01185f6b801959158cb45d0a923934f198e91e66aa6c4b40f39ab7e43ade35034868848935f7a718ce2e75f4c02cc126308f437ab38e0962b7ad519ca, 0x79cd5bf21d6f1a81a426bef42fd65d6cf16e4c2b0976427a30126a60e5bef45eb66ea104b8006700065677a32d1d23cc568ba15247269e333553625a7261585fd6cf160230b83ce6adf90eb78d40d233e55fc12d9c37097, 0x9872770bed7d5a152477194d896935f7a718c8445c49426620574b94d4ed933811c0562c5fe3296c374c01985493de8c1b2596001add49548001b0aa417e0019c00195802002c9d8ac65a2e85491c9a78cc748f33553625a, 0x35044224d37b8a0894a0d2727314a04ab926560ab202a73a06bc21c2b000382706438870006942ac5580000aaee80a6280071d76dc98000020f39aa6995865a3a37e43ade004005d40d219c097c6274e2ec568f335555df0, 0x726001adda35960036bead4266225cca84cea500000195865a2ec568e91e66a80800ace04be315577c261c9dc2fb5f5685491c9a78ca6c4b5a4b50344e24b481e7356fc875bc3482446f535f7a59780f9d5f8022cc935188, 0x7b3ce8d983726003015ce0aca50002f35e9738ac00001185f568050032b22b1968ba15247269e331d23ccd54d89681e7356fc875bc6a0691de99c097be18c5559d32b0bd0e5ae6529125c988b12e00350449aae089042cb, 0x95660ccf52e3d8001c75009560018cb1fc819dd7aca8000d853f27e0012b0cb4744d3a4a2b7198bb1e66aa6c0a923b50344e24b481e7356fc875bc3482449adc616fbd81219b94d3bec55ea1f4364d545ab542003c5d685a, 0x43ade1a41bdef5125e10966467a31b9585282fd72fb2e9cc25583930ad7d3c2c9b66188d3f31561d2a3139ecb92a9912a35a007b00035ba994000074446a8d40036154ca980005d0129ac492fe66f901ea32657a6cb2b9ec, 0x2df8dd80d406c600c00361e89c72a00006b75029c800670bcd7a158c0330c08e02726000c020214f1711a80012e17400cac32d1d134e928adc662ec799aa9b02a48ed40d13892d22940259c00800b2770bead4b40f39ab7e, 0x55e4cb1be31556c06a6b634105000035bb4ed8c0000195825c0480832d1762b4748f33559c5e2006ab6eeb37be38cbd958b56000c005e20032b04b80967002002c9d32d1762b4748f3355bf5395462fc01df7be38099b811, 0x125991b09c6feca4b000c6362ce9e379a301583018c51258002dd80b01400008bba00656097012ce002c9dc2fab62b1968ba15247269e331d23ccd54d896b496a0689c49693482457c59bac0548a8ca0602bd125808896, 0x9cd5c63673d8f509914d3e86c9aa8b56a941ac4a85a395d107393000b75f39ec00178b10ae72800004b85d0032b004b380100164ee17dafb081e7354d265a3a37e43ade3503483d884cc40ae4768d5c98036065024b003, 0x6e24e23b3ad091dfb13ca3eee15b11b1fa80832fa30ecee90a1a1780e2f0c01800e001c438800c2fab402b011e31ddd6a080774b9d6800c2fb5f614ac32d1d134e928adc662ec799aa9b02a48ed40d13892d26fc875a4122, 0x8adc662ec799aa9b02a48ed40d13892d22940259c00800b2770bed7d84969bf21d690488021bd4d6e77bd7357180f001e09bc17c1580966467a184a94c6e501b3b933d8f5109270264534fa1b2ae8d54610b56a840283388, 0xe26c8bc603bf09e02b332c205e0006c295865a3a269d2515b8cc5d8f33553605491da81a27125a4d209100437a9adcef357195d0d1cbc3e8d545ab5420141a3b3712705e0003d49787543880012e17400cac32d1d134e92, 0xbd4a500000195865a2ec568e91e66a89712c00c2a48e4d3c653625aef4ce17a60348415acaa4200180efc056f0a908004ac32d1762b4748f33544b617dafb0934e92e329b02a48ed40d13892d2e6a4c8a6b37be38cbd92b0, 0x2df8f182aa30e8a061d1d5307015c98000032b0cb45d8ad1d23ccd512e177bd6a00a923934f194d89699c008c2fb5d0944912da49a27125a4529e16c24e000c048052f177704a42bef7c7013360ad9a300b30c20c2e9ab05, 0x4b40f39ab7e43ade1a477a4249c224bc212ca52f96337264c8a6be7c04bd173de0baeac1d6a9400015a9aab075b75d8bb165cf7a9f38006b76b1d6800c677c84b05d01385f6bec2d5a9af505ddc1224956ac2ad2bcf1be1f, 0x6fc875bc34812ce4d60477c0415a9ae0160b88d02204000bd173de0baeac1f3a0e476eb5e11328ee001add637ce000018970ba006561968e89a749456e331763ccd54d8152476a0689c496914a012ce00400593b85f6bec2, 0xd85ab402ea06918c624aab3a66205723b76ce4d9b8ddbbaab6a6a0815517c6e800be38cac5b93000812f8631e74810004ac0137cb19f8d0ba65a3a269d2515b8cc5d8f33553605491da81a27125a452b0bed7d840141e735, 0x5283744b595be9e15986688be00000cac32d1762b4748f33544bb38e6ae33bd03c4d2df90eb780a923b8ca6c4b40214a00593a00d020dd12c026eee094857def8e0266c15a9ae68c02cc182e10bd4c2ddb0000ba0270bed7, 0xd852744b80929417401a944083744b3b666f7c7191ec485ec8a697856083a2f856c061ba14a25a9b724018000032b04b809671dea2b1968ba15247269e331d23ccd54d89680400593a00d023b666f7c79ab8c078df90eb78, 0xb7b69ab37f16374000030032b19c6efbff85c028080222b24edfedd7b8b1a6eadc631c4b800daf7e4040000032b22b1968ba15247269e331d23ccd54d896b496a0689c496903ce6adf90eb78009de9c633801185c02ead, 0x32d1d1bf4e6c46c6fbd4798ad1742a48e4d3c666aa6c4b415abf535d25a81a27125a49adcea045609094a2bc6259dd74068484001b301d5280009914db194f10724200002abba14408002ff7855e37e0bc000c33b5c566e0, 0x636c9e9a811007158cb45d0a923934f198e91e66aa6c4b4dfbbd6a09cca7dae62b5bfadf231ee48405614bb6c84ba32b0685761a0006efde0b937963576c0017880367025c1480195803e4eb5cc56b7f17278c8d8a2fc29f, 0x4d89684b856afd1af5a535d40d20dea6be6b0a41cd25364d72079a3510a062f9bf54ab26792c9001a6964ac9000e3ae145f001c1544288000e3adb40f000adc2df87484781ae0005bb03d210006700065600f93a25c14e23, 0xa923934f199aa9b12d0970ad5fa9a83ce6adf90eb78d40d2135ac944a601010a7b93e9b0aae7efcc5cf00825027c559b5c3e2001c74ee6b8001982f46700065649dc46ca593e80d5bde8cb4748f315a2e85491c9a78ccd5, 0x37a9adceb8ccac77c411f4364d545ab5420141876b717404e01cc76a4a4c93d980404d9a6cc5b36630ac427b001c0b829b33660038222a454001b08cf19e0034d29953200198337d5ace000cac93b88fbd1968e91e62b45d, 0xd001a30bdedbe779f56a7865ebd3341f10b0a6467c2944a6010122af4d85573f7ea60c5d3da9e0d0001b0a9e53c0022b0a65e8ca7406c295865a3a269d25c662ec799aa9b02a48ed40d13892d2079cd5bf21d6f0d2091004, 0x8ba15247269e333553625a12e1580183ce6adf90eb78d40d21358dd0d0c9191dfe53f9f64ee34c6eb7c340006700065677a32d1d23cc568ba15247269e333553625a12e15801ea0e6ae30bc00f0220a64ed35afd88d93b29, 0x8e91e62b45d0a923934f199aa9b12d0970ac00dbf0689877c318e5fcd601407aa366e09770393de42b31a61919ec02c5af42f188185777c44add225390d0003a20cf19e00377a3045d864678006700065677a32d1d23cc56, 0x625c2b0683e2016f6dfe25179e4ed359879ef11f4ec6743973e2b6116bc00800dc07c70ced71587c4004746fc9ad78ce653f78af92a43e34d661b093e2002f967bcfb642f8631cbeb01c9e206a07c4003380032b3bd196, 0xbcf8afcbf9045400002b38a6b30fa75fe2519eef3e335cf8ad845af3e2001c5b8012e001b0b8bd381a0006fee04040080005bae2da6803000ce000f3595865a2b03c4d3a83bd45d8e9c65a40548f2dfa474d543a9b1bc25a, 0xb248e5f05e8b24002c95e97cba7321647ecb1bac9001826f029e28b75d82de7c57e5fc82c900050162316bcea7800001ea979ef42964f6000028016714d661f4e5e9824f8a2a280b118b5e73e200002cc3a6a516eb829, 0x64eca5c02104558aeebe0956f95dd0247700001c74ce74000002d355e9825150cd5cfdf9c000000a0059c5edbe77f89433765e04711de7a6d7fd91d35bf0337c3f7e6116bd6480067000402ba6ea87c53dac9bfd7fc089f1, 0x9f703c005f493788d873166600072cc5d6bfd538d755066e0864f26670c855563712439313a7e950390000056714d400ba63e2b27aab5f066e0829905049c77aa71a192e3790f586e06dc4bea06982db2cc5de4c0a73de23, 0x67000402ba63e2b270bed7d85ab7aab5f066e0829905049c77aa71a192e3790f586e06dc4bea06982db2cc5de4dc2e9acc37017d3c2c9b66188d8b0f31c97e3342f412c93f04a2a5cf28ce82a781f550ea8aa8d2e000035b, 0x700ce002ba63e2b247c45b0042ff0bead0a64141271d71bc87ac37036e25f5034c16dde9037b548eaef11c7693689408c77c06aad91e3192c001c754f8ee001c753d8ec00002af4c13782f836719be13cbef35cf28e2d800, 0x8d6e7785b5e3fe7d7b5e8fcb3177bd00364f26d94811d017d701eb45f4c8445a4d82b0dc890727ccfa4bb977001c04390720004408966d2240016eb8b86f0dc00603bf0047c2c9d0000072cc5d6bfd538d755066e0864f26, 0x2ee0019c00100ae98f8ac9ea9de9c00f88b725bd949d642c0f1bdec647ed4bbe232ee0019c1f1002015d32c992decbcbb37ce3a83aa38de43d61a67556be0cdc105320a0938ef1a192dc0db897c3e8e5c00f88b785f56ec2, 0xf167c400338002015d3617dafb0b56f556be0cdc105320a0938ef54e34325c6f21eb0dc0db897d40d305b6598bbc9b859f15925deeede74f68a814d359877d3c2b161e6391985f8cd0b9c4b24f94674153c0faa875455469, 0x16d9662ef26a6b30fc58dd6ce8c551a2a05388d655ea64eca55be578ec91d15000b9c007aab5f066e0829905049c77aa71a192e3790f586e06dc4bea06982dafa785c02cc004e68a8493d150002ee0159c5dd4f6cde9acc3, 0xbda4a2876234f6000bba7b592b29815febfe045150002ee7c5152c9594c0aff5ff0227c400601c0404565000003d52f55eb52cb24001f12eece00080574dd55af83370414c82824e3bd538d0c971bc87ac37036e25f5034c, 0xcd0bd8bb8006c2b15628003e20159c22a9865dc00ba6a6a9eee7633c2fab7aab5f066e77aa70b71bc85af1ff3ebd638d489049c77bd6a020b88ef3deaa1cc515b9dcc13ca964e3c29e1d1ed408214e000035ba0eb2400338, 0x74d4d661dcb3e200000f556be0cdc105320a0938ef54e34325c6f21eb0dc0db897d40d305b6598bbc999c61700ae98bb9f14554d661a7bb9d8cdc02960537d300c71660c38402c5c1224918aa35c989aa163c63cc6127e77, 0xed7a3ef1e5748eaee3b0b840a07df4c15000e3ac6be9000e2d6e8b81700014faf138fbbf500b762e8a8c29a3740e01fb8367cc0038003606c001addb9700001b0e93454000bbeef002ce30ced7159b804308010380407829, 0x12e5dcf8d7e7ccbc4e3eefed7a3c34360c46c9f15d8b5bf643a76286530571e671124b911cf7e7ee299240160cd32217a1782a0014feefeaad7c19b820a64141271dea9c6864b8de43d61b81b712fa81a60b6cb317793360, 0xeaad7c19b820a64141271dea9c6864b8de43d61b81b712fa81a60b6cb31779333882ae9b461c5be091d5dba082a0019c00120bdeb2c824e3bd55af83373bd5385b8de42d78fa9ffd41d61a671a704325b845de4c2d8299b7, 0x192e3790f586e06dc4bea06982d9cef0b6bc7fcfaf6bd1e1a001c89020d83bd338afd0569ade001e7140a2313151d91f783a8449ca5c913140034d14b2960035034c55e51c2e5427c093d0a98a26736cc50002ee09777801, 0x1bbc028f8bd1bd779b16bd8bcf04df0946c171a3915cf7ac91a8f2ee00000f546705df778253e2bc4c5296052715d3535987d3bc2df86483931be345be390001773e2a7c00824e3a414e3825ddfd55af83370414faa71a, 0xeaad7c19b820a64141271de34325c6f21eb0dc0db897cb3177936a0698e7785b5e3fe7d5b076bd1f2254b5e82ef7830faf35568e6f6245108c52075eb21a697d93e0f50628a79330352e8d2800e020680d0005bae2e1918a, 0xd40d32f061f5e6aad1c9f152c844c2cd681c8649985c7224ac0d3c0256001c759c72200377e17d5a0175047718251df049929e4cc8512b974a58006efbd17b18a5ebc57ec8f8800670007bd7541c961b7780574d85f616ad, 0x60438ef6bd1e1a0fa9ffcb3175c10c9e4da81a60b60a6dc0db8971c961b7780574c69495e17d5a91d5da11c625bd83a965e61b9fb9bf20d021e701a26734e07000ddf7ffa7603554a58002ab4731dd08800ddf85f61005, 0x3fed31b872616c6dc4b8e4b0dbbc02ba634b88d9392b81c81979e09be105472000ddf7a176657baec5d848cdbd78cd73c150017b2ebb17bd681ac5f4e40c0019c77a003d55af833ea9c6a4482471bc85b075873a41785b5e, 0x34b7b2ebb17bd6b96c5e09e9c334ad000ddebcf04df082a694006efbd18c4b7c15bd9d386695a001da0ad12b00000482b38d40d7c01b8def5d53aae59049c6819f6be43c2e2ef1d912e75c168f6c0d7bac0100a6324341f5, 0xc12bd1d3000c46c9f1233898656ba749b6539ed8de57bf175d8bb12bd59590330c4219dd742a100179f142df40c001938e4ecc007b2faa76bcd9a53e5777ce6227286f24dbbab382b506cd295a001d89509a5001bbef415a, 0x762f8f43bbbe73d4f56444ecbeab0bde774d03bbf65782acf53a27bbd5438405cec1224afbad91ccc2d88e3ccee6811b8134bf0c840000717dc6af432000bd28160982a002ebb176137ab19ae781c002f3b29caec5c66dea, 0x101bbef40e64e975ec5b094f7d390808000188dd340e4f600377de8bd90553a000ddf7a1655eb4f6c0873000c4656993e2467130d50880b4abc408e7bc3372ef566e15820770080000a8711b27c48ce26195a1c8005daf59, 0x100393b3001ecbea9daf36694f95ddf39889ca1bc936eeace002eefa657c34641b34a840000011c9d97d53bb26dd99daf36694f979cc44e50de4faf75670200ad00538a09440000ecc7497faa99fa5680000167188d9395a, 0x1ba001e3bef21aa80006ef4e88419c4c31c9dd400bb5ecbea9dd936ecdcd9a53e5e73113943793ea56ae5dea1ba2046e800ed09ed3d800d28a813d8001c9d9800f65f54ed79b34a7caeef9cc44e50de49b7758366953a000, 0xbd42b040ee010200377a74afc8419c4c31c9dd400bb5ecbea9dd936ecdcd9a53e5e73113943793ea569a408010bc63ac905236db1e0b7b48eec5f1e87ea7ab12d92b0b04f93dc1fe9c8a0c0c300ee375505d75be81b1e0cd, 0x28d464ce000d85ab7b34eb3386088341f0cd0c0553a418545a411463380011c877860374003381c9dd400bb5ecbea9dd936ecdcd9a53e5e73113943793ea840ad623101d6482eef9874cb38274b4b9ef370dd9d671f0cdcb, 0x60ea58010001f179ef800260f7fe2dac4c57e5d4780200179f0bec2d5aed7b2faa7764dbb3736694f979cc44e50de4ad6236902178c75920a46db63c16f691d2dbb1a658268719c0b0a660fa2814f0c1cc8771853f7d419e, 0x274001e0f666f7d97d53b5690eef9ca5b694f978c75920a46db624710a4db9b444e50de4ad0ddc46670b7d0e00400800617d5bd97d53b5690215a53e5e31d6482bbbe7246db63c1eccded23a5b0056b57a41f44b0c03be31, 0xe50de4faf18eb24148db6c4b64ada43c1706defbab3810091c42a102b588d93881c2fab76146b1bb8c5838024e85befaa9662003979aec9d7a00c01bf331ad27edbf0b4a96185c3154a49443a46e74589d0d6100003b213a]
private def sub_c_0_5 : List Nat := [0x7cbc63ac905777ce48db6c473dd49b736889ca1bc9f52b496ca481111d0d4c2000dde01472338bff80d51324646613017b2292003b13581ac00311af35cd79ca4f7e628204000011c9d97d53bb26dd99daf36694f979cc44, 0xad6a200069a568840003381c9dd400bb5ecbea9dd936ecdcd9a53e5e73113943793ea56b8c25b256d21e0b83022abe869a8bb14aa8d2951a2dcc9d19c001a68688d100000472765f54ed5a4338c3fbbc02877783d99bdb4a, 0xecbea9dab486702030feef00a1dde0f666f6d29f2f18eb2415ddf39236db11cf7526dcda227286f27d4ad617dafb0b56a5b76237456985476e906b037308672ffdf5c0690d082a2642a2286b933517628f293308001c5f71, 0x26dcda227286f27d4ad617dafb0b569840b941486985346754ce149487434ce000ddf7ff01aa2486003d40011c9d97d53bb26dd99daf36694f979cc44e50de4faa5b0221ee1ac024242b813b9599e0dc94c85338000008e4, 0x20a46db6348782defbaeefc2e01756ec2dae5691c877c46204f8984338172eededa0a18c3c90d30a68ceab5af51dfa03303308000008e4ecbea9dab486702030feef00a1dde0f666f6d29f2f18eb2415ddf39236db11cf75, 0x100ce0c253500a0977900f4e987ef0623c518d24dac23e2000403383094d402825de5adf2380f4e95fb6bc6b1587bb705459c0ba18c6013380019c080c3f780008e4ecbea9dd936ecced79b34a7cbce6227286f27d78c759, 0x1fd97d53480dea4f11292c40b7af90ce2399632fa93000ed7ac90500a71c07f65f54d2037ae8caaa4877326be4339a8658726a4c003b5eb3d9482863628771f7a9200001412ef2d6f91f20e451fccecf76448d71e07f000, 0xc331e0e381452789d4a8eeca4ba32a8cec64d4185178f3c050000ce66e3380057e76bd65d8be3d0eeef9cf53d59d97d525b888f07b329248a04b1041fa0a1ecd19d57e174c26295001d902604c000ed7ac90500a71c12ef2, 0x6714d4e29de57235840000670200c2274a6a014ce619028bc40a000670200c25354e95fb0f9f16003f99380504a71407de0002393b2faa76ad2037b4a7cbc63ac905777ce48db6c783d99bda3126dcda227286f27d7badfa, 0xdc021840000670393ba80176bd97d53bb26dd9b9b34a7cbce6227286f27d412814100c54e295adde9d014df461d2618b2f1bc5e14b4df8c68c916fe371fc00012eef028393b3001ecbea9daf36694f95ddf39889ca1bc936, 0xeb2415ddf39236db3d525b690f07b337b76380638f8bb9c218f2671c128c437c2449e848576688c4e719908f17905e8c04c098003b40d011e003b208f10c0000a338dde0953a029be82018ab0e38b2607f619c03b5c56308, 0x690f05bda740534d661928be8c598ab0e2d2cc0262f4c13848a29405cfe15b3a5955589e51e685e0464e87115ea93c47406cf30d5461103c6c751c8bc7b1404a104c001a695f8bc0017d002cc3a6b85f6bf65694f978c3b5, 0xe6cd29f2f39889ca1bc9f5100014ad01462cc54bbde81cd7b09445b5e8a7b04df028ac1468000670393ba80176bd97d53bb26dd9b9b34a7cbce6227286f27d4400052b585f6b814eb2ec5f1e87ea7ab38c105236db12d92b, 0x2b4343d95e05e80471b84c0284a190df293a398000d00982030bed7d84050008e4ecbea9dd936ecced79b34a7cbce6227286f27d7bab3802380ca4a4360d436f61d5572358088000983e19c0e4eea005daf65f54eec9b766, 0x7cbce6227286f2014ad6031fd7b6f9a78210003b2b4a7cbc61daf5920aeef9c91b6d8d0fd525b2564d9e0f666f6228f24357ea93c8450d7985287f000670393ba80176bd97d53bb26dd9b9b34a7cbce6227286f27d440005, 0x1cc000008e4ecbea9dab481000159c0d0c3e1dde0f666f6d29f2f18eb2415ddf39236db11cde0099dd49b736889ca1bc9f52b585f6b8ac5e9ecad6811c6e39b759086429ff716eadc631c0880076bd97d53bb26dd9b9b34a, 0x98002c5fb260e05000338002393b2f66eeaed5ddb4af55cdb9c9367cb113943793ea0504004c1a1780089085e64a1651493bcae46b0110017a2f5b02292003b3108a0a77af45ecbd6c50840001ccae6f6108001d8bb42ba, 0xd25c64cb45d8f33553605491da81a27125a4df90e8046904884c7357180f19b811ca07d0d935516ad5080506710390b53e1966100720008b5228280e4000d6c290d6000860c5a429ae07468000e89d7840000c3d8c31f014, 0x9860473d8296449e330af4e0fe1c806e3bcf8a170908000046c20cd1972b22b7354d3a80cb080131c6453348689174c9b7e008780910549aa8746808291dc49361f4226d55f08e416a5a857b548b440080000ec3158b58d6, 0x5a482faaeca0915bf1d3b88a8bb8005e25a482f540d6ed54975938e5a4004ac8ac6595b8806fc910b11690004796fb08c40524006170102b371108bfcf7d70eeac684a08400018fb8c9400001185c566e2d857cef6b39, 0x3ea001adb61e948600019cec3d97b37635527c7b4b46ed40d3b6f6cd48e0da5e8e0aa2d9c0a384c1574fa800ec4b50f8800ec3d97b1f4d68dda9b0773338001789692efd87a6f63eca18c35f1ded5dafb668f9cc91211184, 0x7d521a7400090c82f54b0fd97b33bb5527c79b34ae724d9f2c44e50de4e91faa0290c004ac8ac9a7501960ea270407198bb1e42a4d591c9b11c26087c90c001f5f55c2fb2b59d408603a89c067c85ceb5e3fe748fd40b, 0x3a4d32042503d4a5a05889112001c5add894a58000116499858eaff673613b2f66552a4fd5769339d37b1834e3ad1bb56a4706dd4ff1f4edbdb02a9e8697a39c091d16c8e2e40bcaba9454a800e0894528800ec5da167a93, 0x5febc59c811b09a83aa16b32c1d54fc568bb1d04c7190a91e5bf48e9ab399360b74714e61d18515a83858a173171854a800022c9330b1d5fece54aea0ec2861afe590ebd5785824ed7c8419c5d131c7747b5eeb0e752c9ff, 0xeccaa6562930d6d2882bb176aeede0e587caf8facb48e72def8c68738f7104711bea64ae2225b4a0db1f7aa0d59ca12cc2434e614869da24a4f8b228c451ea2654eb7c82f1371ea0592ec44800e000b016000e0c9b937000, 0x8bb1d0c9b7e9ab3995dac50154e51d8bc000bc7b2cac0d6415daf5969071c428867defd4ea8bc000ce6619082938b978ee00239a4566345feb8724178f0b8519260fbcd8cb30814ca0613112e864d95d8ea74cfc2254af65, 0xce869c002f117869fb286bf55da7a6f6310a21b8ef6aed7db347ce684f0891d8bc0002f178f61430d7faaa9f20a093b5833e3ba3dc11c70d0591c1abb58a8a8bc1d534e001adce92f0001adf4c2c8001788bcea86594fc56, 0x3fe749a66990a6dd6040b64906dd5d9eb2271d84bc0b7b48ad14060187538d3800e01a5030060000bc59c811b09d97b32930d7eabb499ce9bd8c43034e3ad1bb56a47067d3b6f6bed8155a5e8ed1ee045b4e6b9109c58a17, 0x8e864c4c719718e742a37e9ab23a7326c58a0291c2143102c21d462542003a20b01600017fb39986c2174655cb42f008d8434fa83b0a186be00f2cf5553e1d482f0b049daf90f1a0671744c71dd1fca5af75873ae0834010, 0x694415d8bb5776f05f2be3eb3cd9a47396f7a1ce3886ea64ae222487ebab394259220de55d3cc2b4ad89f1ef9de69c0076856cad80038bee35895d0009584d9ddab4000bfd78b39023613507542d66594f8758adcd535c5d, 0xddf8205e000672046619085e252717089cf60a591278cc39ab32308cb5941880bc20069f142e11120019ccc3052045916616105272d67bca02f0806225d19558de205e29e2fc332d03611031a7550a87b2f66958a4c35ab4, 0xeef948dc444b68eb8c4306d891d1080095915b9a83c4d3a8135996100d2110c5d8f2dfa6aa1d576aadbc4f33be88400628d73af35d9a7000f7c638c700185f6b8ac4ffb8b756e318e31c006c28d64200061fc62c1c80000, 0x5e8121948c7635a00f71a7442a8424000543d850c659eaa093b5c5d1301d38ee8f4b28dd5b2a1000b75c5c3b56c003b2a93341eaba6f1d3fc7d0e8a7f542003b8cfe4fe00110905ea961fb2f66776f07acb48695ce5bd885, 0x8888eb562595941200077171756965000644ce408d84d41d50b5996efed222b7358bb1d0c99d4131c643a0549aa2264726c31693a24abf000b76048890000459c84c113bbc5e5ffbbf85c8031560e053569085ff802ebe23, 0xeded2f476a47062d82ab8147093aaaacf001d8bc09a70000459c84c0914d70ffb2bc1bbc5e5ffbbebff19620c92bd063e17be6c1311a7863442194b0ad0189cf71a7542affb34ac526681d8bb5776f05f1f59e72def43f53, 0x3a479a7cacf000b3d912ffd401d7aa196eff15934c5d8e9c642a47991d3553623849d0d96a000644bfd67ea00ebd850c77f6bfeab85f21066d79ce9ff3a479a022cf000c897ff65eccaa4d3faaec7d37b4b46ed5c77b6f6c, 0x67053498cdf9781600ebeb6a00016ebdb670003616ad30a434d1fa866000317dee5c2c9c005dec3ab856f000ddf7ff0b805010b3c563dfdc5ba8942d4000bfd912cf5a9d97b32a995869ddabbb695cdb9c9367cb11394379, 0x5fec5750075107d850c35ff55c2f908336bce74ff9de3a4ffdac000c7ab5310672c2e014046ad5bcc9c56029dc5c2b71cac8adcd534ea032c1d55b88094fc65a43448ba64c026923ee1526a88991dc49361832146fd982d2, 0xe3ad1bb576fedbdb352383697a382a8b67028e12355074c001d32a9573d9bb2aff62b2b1dabbb695cdb9c9367cb113943793bc74a7a3da000bfd8aea00ea20dac75432d15934c5d8e9c642a47991d3553623848d0c5d3000, 0x7b4709ed8000918f56a35004bbcb79ade64eb85d302959fbd7856f795915b9a83c4d29af7d6a032ca7c3a88094fbeda445d326df8fbcd543a22436b78384f69a800071d3a9ed00062abfdd3765eccae554bdaf55d37b4f63, 0x52b3f7aef7df5bededf66958b3435aa9762ed5ddbc17c7d65a47396f7a1c4cf5388896d2eeac850b29133db001da166acd000b7993829c7ab87507542d66594f87569115b9a83c4d71763a1933ef29dbf4d511287436b78, 0x7b4ce0a6b50000b7993829c7ab87b2f66958b3554b4a20aec5dabbb782f95f1f59690f939cb7be31a1c3791bea71112da5d6d9ab1652314130a20482781c003b8da6812003b26897c80002463d5a8097796f35bcc9d70ba6, 0x56c8dc556278d2cb079e257b60002463d5a9883193507b785c02808d5abfd6f3275c22b014ee2dc6c5313b2cc4ac230040ed41d50b59960ead21a2456e6a9ae2ec74326010fbca7e32153494d511323b8926c5466fc852d2, 0xf55da4ce74dec60d38eb46ed5a91c1b753fc7d3b6922ed7db3b827fd33a3ce898333c9119852981c3086304972ef6c00771b9f03800620628bffb0a186bf967aa87520bc2c1276be43c6819c5d94fc7747b5e73a964ee1d2, 0x6a000377ae10eb8294fadf82aad91441b000e3aa34150000977963decbd996686b553eabb499ce9a2641a71d6ea7f8fa2004fefd8e040e0018f56a620d9f2573961700a02356ade64e2b014ee2dc6c51edf65eccb3554863, 0x5bae2e1540e000e3aac3db0001231ead46a0f6c12ef2de6b7993ae174c0a567ef5defbeb7dc0ed41d850c35f007967aa905e16093b5f21e340ce2eca7e3ba3f94b5eeb0e75c12590d0040ffb4cd3214dba8b636e1b60d897, 0xda79d76a6d66ce002f96335c712400321dde0147c603df0bcef4ef6247bcdb3c7cc678e971b67001b0b61c3e001bbef7607c14c12ffe028f90ec005dfbdec1219000bdb8bb2eeef01f06f1eadf54f829edf5a45103a15000, 0x512cadd1c49cfec0f5a6cabbb8aaf4ecb65cbaf67611da0c3769e75da9b59b38000230ed8aeefc2fab76bec287db17636c88d601590b676098bd7fe1fc4b62a24b3a65848f405ddc557a75a6ca5e6baf65a78d9d8476830d, 0x62bbbf0bed7159ab76146b00a0461db67bdb7ceffee2609baf17eea5ff896c545a2518ab1b6bc63daef3feb93dcd9c005f7be2cba2d0000230ed8aeefc2fab76bec287db17636c88d6015b3df7c057c58262f5ff87f12d8a, 0x3c87ee0d227001d905045b000c5402affc4b87d962e3c4e19179e17d85a83aa16b0ea20ccb348e6b1586b45d3ee208374790a86161043191c89d13800605b5cc6883012a2cc680071ca2d45800572634c6800ec4634c6800, 0x3f706a3880062a0157fe1fc4b62913aee63ccfafb636666c873d44965e89c0031500abfec5625c3f85f56ec28d79fcf76b9d77af1813218f91253c32c65ebcd71e7ac4ec3599864bec6358de7844fd96563b511516c82f59, 0x62bb0b56ea0ea85ac4180932cd239ac561ad174fb8820dd1e5bf1859ab081262ac44b55e428006c2ab15600065ec858132c63cc6f13e780c91c7aa16b0126596c4561acdf92662d9cb20800321ecb2b1da88a8b6417ac9e4, 0xdde04513e2f6097fefab218f9e5d86a78f64b1179ae76677da4162590b89fbbaecc8089c0032160585f5680502219242f65ecd2b1dabbb782229bd905eb2d239c9e41321de2225b80c9761c98390a001810645e71f3cbb21, 0x55825deda3992200190e17d5a017b288a90beabb1f4ded2d1bb571d0efdb7b5f6cd1da3c7ca4c7570e05548500022bb376500abfd90e17d5a0465610576aeede0f59691ce5bd9e41321de2225b80c9761c98390a001b3b15, 0x90ba8041809923d50cb348e6b1581e2698bb1d0fbca78f2df9214d543a75436aac6f13dce9a27001a817f811ec286082b5f007eab85e59049daf90f1a0671778ee8fe52d7bac39d704964340103fed334c8536ea2d8db86d, 0x62b89579aeebf180d9fe79f7f2140000bd832080036762bbbd13df3c22c0990c7cf2ec37d961066784a556255d6a773aa27000d9d8aeefc2fb5f6100502289ef7304bff7d5813218f9e5d86a78f64b117a2e76677da41625, 0xd7f20a4298d608d62fab0d6677d98f31bcf06340032167f1c404ad86b1d50cb4746fc93316ce56b00019fb21ecb1c7d544e8e2003a244e89c0018a8055ff87c08e07bdac8624b3a60585cc6b585727a4c6800ec47a4f4800, 0x7dc89ac42399c97a32b51f899ac0006ea8030fec2d5a046a8208306896ce92c03e89e691f7238bd0b348d44e0010c9336cc89c0036762bbbf0beadd851ac0281144f8eb03ded5fec870fe25b15125966803ddae75debd, 0x5898f595a84c4c89c002b9ecdd958ae25c3e015d3617d85ab408faae9bda7b1f1d132d1bb51feedfdb7b9f6cee5a91c1b75697a39b071f0abdc064a00e442d9c0b71070919138c30b4f64a79336b101cc1c9a2584365e14f, 0x6598f53ae27628192428005884731eaf4656a3f13358000c5712e1f00ae9808f65eccae4a7cac20aec5dabbb782d29f1f59e72dedf2e87237d4e227186d9ab12e227674cb166ad0c7a9d713b1448aae8a7800716b4168000, 0xea865913b48689cd62b2698bb1d0c9804674cb0fbca7e321534937e9ab8f64721de249b16924692cc515be275cf1e99188bbecf505f9d5a7337cc0227001b5f6124221a755f0bd426408a6e496000c5712e1f00ae999d7bb, 0x6f11e8e9c98000e3a7e47a000047b2f66958415dabbb782d2bacb48e72dedf28990ee46e2225b4bbc621cb6c47289c0000574cc5408e1fc4accca7b5890bd50cb2278ad1763a1930db354a7800107a8002ba6c5f85f6bec2, 0x695d65a47396f6f943b91b88896f8c36c4749721cc9b0000475075432cb01a47358ac0f134a6b3a91763a1936fd3550eaab6f11e8fb49a0000459be3df6489f5075432cd239ac560789a535c5d8e864cfbb7e9aa87436aac, 0xd49db0ff005ed21df1d62fc2fb5f1eb371c55c9a091c2b2d63135f63a8c95918f980f900d8facf5684925a35ac94f95f29b9f492c00768536a6c0076257caf800011c5f261623412b38f6f049aecbd9a5647320aed5ddbc1, 0x1321dda376a3fddbfb6f73ed7db3523836ead2f4768f0aa801c0a46496b1172b0166feed669f4bed01c7c98334274dae8f07561142ed2d23a6264e800ecbeabb1f6a68ddb747766e9bc77b7b83192db9a58b66ea803b5e8f, 0x66e53c0000562ae9808e3a93727750761430415af803f55c2c1276be43c6819f1dd1fca5af75873ae08340103fed334c8536ea2d8db86d55625d2e2397b72740000562ae9808e3a9378bf0beadecbd995cfaae9bda7b1f1d, 0x43bc49364965a4634006ef00a0458ab6774d8bd825ff29f776f4af4c06c8d83321bc4cdf1eb935cb377152fe29e0037781100ae9b17b04bffbe2fab671f1bdb7998d29e53c0001100ae9b1d62f62a53d7d49dbc1ec9a0e3d, 0x1f17a37aef3c2eb10c6dec5cf89fbbb2cc84d9c00337628190c6f661cd2b166bb176aeede0be3eb3ce5bde87ea71112eeac48aae8c68006281919bea0ea8659a4344e6b15934c5d8e87dc534a7e32153494796fc012474d5, 0x2b3bbf0bed7d84017b2f668e7eaba6f69ec7c743bb46ed5dbfb6f6bed9a91c1b75d1da3c64a003a95c9b7407363eb11da4b88630460800666cd333c9d001bbc028f8bd1bd779e3a6cf8f59bf922398997a28f92c00377805, 0x1c589992e4066e47178159c5ed072bb1a93b7d982c9b183a83b0a18580415af803f55c2f2c824ed7c878d0338bbc7747f296bdd61ceb820d0040ffb4cd3214dba8b64746dd55bdb12e97060800c5f8eb1eb376837d991b05, 0xf59ead0923b15e8d69f0af001dc67acb300004750761430b0082b5f007eab85e59049daf90f1a0671778ee8fe52d7bac39d7041a0081ff699a6429b7516c8e8dbaab7b625d2e24b001bbc028f829f7a37aef30238f71d496, 0x1d900b817000044a7c96dde0147c5e8debbcf1d62fc2fb5f6163d66e389a091c2b2306ebb0693692fb2f661cd1cfd574ded3d8f8e87768dda8ff76f3bbdb7b5f6cd48e0dbab4bd1da3c64a003a82dab936e80f2ccd8a9b, 0x15eb1172b0131b89fbbdec5e190176017930c16fb3335f77d73cb1a15e0030bead00a04648f65ecdeaba6f69ec7c744c87768dda8ff76f3e9db7b9f6cee5a91c1b75696d838f855400e060383837e429fb3d902e4ce63817, 0xeeebc176678ceac2e6880074712584ccf000c5982deecc0e8d9bcce001bbc028f8c5f876190af29f25b7ae3ade73200061dc5e3071eb37238bd2f05f060b258007b2b16c1460800023bbc028f829f7a37aef3c758bf0bc96, 0xc240a8005efbeb80d99af4bed38000627eeecb3214db00177b778055fe3e267f84513de779b23644c5f01e84c4fddd966429ac001d1c4960734c006ef00abfc7c61fc6250e675de99ecdf3064f6d2c898bdf5c06bdf42627, 0xdaec8fddad0e6b2b22b269d401d4cb08011729f8cb488bb1e4fb8549aaf524726c3108e21b26400132268cd6bbdbbc02affc2ecdfbce3262fc566dae3bd80a932780bde0a80077962eb8ef66ef00abff0bce04f18458802a, 0x5c780efc32266abf57cdf6d213a400617d5bb0a35af4d2167d85e25b1520996680d7e7bb5eeb9d77358004c8bbd34e68eef00abfd9bf790558cb8ab14c4b36d71a644f17e19aafd5f3849772ebcf00a8003375120157fe17, 0x5ff85f616adecbd99548e6958039dabbb782d2b9b73926cf96227286f274a7a1a3b8d6dc694d600132268eef00abfeef4d35120a99d608c9f8cb8ab1459f7d57bb339ad7db093236173a701e275e0bb33c02a001bbc02aff, 0xb3b63933ba50000157fe17d85ab750075ec2861affaae17c84198a60dcd7bac39d3fe749ff90d7a4f14a83d20000157fe17d85ab66b6a00ebd50cb4564d31763a19314c1bb8c8549ab239362388622b5d2b9a12ae9400005, 0x9900a9d35df9a2bfd44b3a59f8cafab6766781dd2ce0becc197a5ec7a40037780559ebff0bec2d5ac8d82e03c4abd171b2cc4ee95e9765eccaa47300ef55d8fa6f6968ddab8ef6ded9dbda5e8ed48e0c5b0557028e2a820e, 0x2f400015011bdf77f778055fe4019c91c2f45e8002f4dde01415011bbee997f8f8bdf8237def9dedbcd62159c64a3cbd15b60f8c4bd000dde0147c4c85ff344153a6debbcde92c423934f192f4c0fe4947e2605400377805, 0x21506c007682a25440063d54ef6de920b7fe001c75a47a4002151d283781eeeae1247e5c152fe54e5b0bd0006c25b0b6000dde0a808e08bbf7bcbd33966f8c9c9fb260e0a80017adde0a808e085884731be325e90c947e2b, 0x80e1dc3301a2339231b4d2c7506d0c9338a3347053cd7ec5988313f24e9e2fc61719ecd4cce82a309f148571af6b6e6b000ec5da16dadb001c1548290001c193e27c000bc8dc5f6666cd7344d1001db566951c7446603bd9, 0x72ce46189d400008e2f01fab4c01bf20d01c3301a9a486499bbd9d200008e2fc3a0a59d672c7bd97d5766339da41a3753ee26407f4de3a7fbb976368ddb5a5ea4ed5db1c18557020e3470c96dddc1b8a00ed7a3fb9f1f, 0x4d82fdebad282c529008005baf5deb800717e627a8000ebd850c659049eabb5c5de3a22f47a4d46f0de7a000552a8a7756fe9bc74ff1d19f53b800324ecbd9954bb176aeede0faa7c7cd39cb7bd0fd4e226ac4a08de294ee, 0x642c8f00ea0ea8659a456fe6b1581e2694d71763a4796fd3550e89617ede20b1ca9f600190b23c038c900e26c4ecb67a000d5b3bb500759e8d21a24f532c805001e88ac9a62ec74117c642a6928f201202c8e9aa6fc85712, 0x207fda66990a6dd45b1b712c2fea10974633f0002ffc62b867dead642c8f00b27ecbd9949aa9545962b7f63e9bda5a376ae3a23837f6ded7dbda5e8ed1edd45b20c401565f918b37f3de7e000642c8f00cfb9599627d800, 0xc3f8c4b7e3cf08c8d93ae1de77d008e0104abdf0be095e84727a092c4ec658fcfccc399d672f561d9de7a000642bff18b235c38067dcfcd41d850c105f55c2daf803cb2093b5f21e340ce2ef1dd1fca5af75873ae0926868, 0xa233f0007625b4b68003216478df502a7ec2860517aae16d7f2c824ed7c8445f1a0671778ee8f6bdd61cea4d0d07fda644d6ea2d9198b4d4d551dc8d97720016ebb977200381f041682d00038b5bb13626800ce2c0d90aff, 0x690f939cb7be31a1c3791bea71112db6cd5893518a88848870114fe510003b8db49fc00190b23c6eee7b2f66232a896d7aaadfd37b4f1d3fddbe7e3836ea730daf704013f601845772003b8ddc9fa0038170536a6d400771, 0x772a23502a7ea865851344adfcd62b2694d71763a00432622f8c854d253560cc8ee249b0e611a5a53e1f514a7720016ebea7d40037f702234468002dd833064002f2be8c87b2f66958a896d105694ec5dabbb782f95f1f59, 0xcb15bfa6f69e3a23837f6f6ea80201bf237efa8002f29f6c8591e01d41d850c105f55c2daf803cb2093b5f21e340ce2ef1dd1fca5af75873ae09268680207fda66990a6dd45b1b712c2fea1097462fa8003235e57d190e37, 0xdde0aaf5e0802253f0ebea000c8591e2fc6e24bbf6276339020cdf75f72a20c8005cab7f04c19000c0d90e1fc625bf1e784646c9f79e3704a24b0be09efd89f56ec28d6bcb11b19c037d187545951ad1dce677d5d97b3119, 0x32c2004c08be331763cbd40a9354c5c8e4d815a7d800022cdf30b22c65613c2df85551a39acac8ad5bccb08013022e2ec797a9354c5896ba2c758fe579e800181b212b3ca980b5abc17c31bb0595000181b219e8faa0ccc3, 0xf0abfec25f85551a2b7f3595915934ea00ea65840098117c662ec797a81526a98b91c9b21d2388d000002cc3022cdf30b22ce18cb0bead946b9d80cf45e53ed3c5f8c24cc9a16666840019b811b08aaa28d6fe6b2b22b269, 0xcc3940156709fc00008e21efccdf11e5062b2a0003ea606c857fca866f8c891b936d2c059f4a323ce4c0002a00b30c08b37c6598738322ca1c558a3425feb86fa2f78d1e37bbe27c84cf98ee79cecc2d9f000022cdf30b22, 0x4822fb5c5de3ba3d26a2f84d41c002dd71709a13000b9dd69606a064316b4115866f5bfb096b32cd239ac561adc662e88b8f2dfa81054a0b356b948e33a9b15dbe74614952052752141c002dd7e94140035be2140800123, 0xbef16ae715860ec557edefc47969762eacf4c430950754403a8756fe9bc74ff1c89d0038007719d13a0002a2642ec5dabbb7c7d679ce87ea71135624d45f43687000717dc6a250d00056190c5ac2573bad507ea9ea9c6e59, 0x306678857707741f2500f71f811489b9813e003818f71ee003b20a4148003b209f13e00356e49c9585d7feefde192318e1fde7e1288800bc5885d1ae7c0341c00393c62c8f0fbea606c84a2e2f023612544fe66eb108e651, 0x5531ce7764213e417d534a76aeedf2f59691ce5a19f310a4ae0800221a3f1f1002001d88a70fc0011cd51766ecac96a2b21c62c8f3656f959d8fa6f6968ddab8e89f149db7b9f6b3fddbda5e8ee3fa3e7d38316c40b99d72, 0x87483813bad00400160075d4187c82f54e17d55af80371b9641271a067c862ef1d912e75c135eeb07cc080c93fe74b4cf26810aec24ac913e68c810006b77544f800c2fb0b18b23bdc04728ba6b097d17cb2564341f0ff65, 0x7278c401337554da67f00100200007393c62c8f0fbea606c848e159a0f34cac78da2389af7601be8bc00882a5e2bdf28e70c2f99f6132ec2400b5007558040ab7f612d665b9ac561adc662e993116dfa6ac05ae4aecc1be7, 0x74c3058b327bdc3e2f62e3de7ddf13e425d8bc32b31dbeabdf3ae7865f1c404ad801c4141271d3c87ec8114e000d6e891020011c56c00989c5accb4561acdf92662d9ca03800123f2f62fd94fe02325b27cce00400190bea, 0xca0c1ef7d84d41d53aab5f006e372c824e162638d033ed7c862ef1d912e75c168f6bdd612c9e402014da669936e25d238b807c1e4ac1b018ce607cf85eb4725f81b0000e2e99958000cdc01123f2f62fd978400325b27aff, 0xbdec54828cdf0e9e2fc332361d97b3293114ec5dabbb783ea9a53e3eb3cdb9c9366f74c9f2e873c846fa9c44687c61b66ace5096523b79574519c9915775840e386b7ea3340076639269675bba000e2e5239300041408b37, 0xb09d97b3293959d8fa6f69196d1bb571df0fdb7b9f6bed9dbd3c5f8697a39b068fd48e0d990b60aae04d86105e46951829aa8e0590bd97196003a6f1d959d8fb576bd1fdb3b2ce60d6a68d8000022cdc91f97b17ecb28307, 0xae6008003372d7d879ac561acdf90e8d0d25c64cb45d8f33553605491da81a27125a4011a41227180f1c99f436444daaa9416ad5283388b0a10142be19145a82000048535c0eb9300033408b37247e5ec5fb2ca0c1ef7b15, 0x19600091f975881000000166e48fcbfb2b16008a7011b0994183b15bdf9bb2d0cd197a83b096b32dcd62b03c690d106b7198ba263494796fc1526aa1d49923b8926c6f0b48ef8d00ac100990e4105e1d3c5f86658414fce6, 0x4d32b040719d40b00cb4796fc01066b449ab5c86826c91ce4c68000d4053991096c6f5a97f87547084a1d1b204ee4c0035bb646c8006d7bfa3930baf129c0036bdfc1c8001b0f5c1a0001adb8519a0017a5f0bc125a67684, 0x7d0ee87e0fc0017c318caa1a0000010408f85648e001588bd015626be0c95780cb02398b38322ca38dd7fae1be8bdd7ce7a63b90a668d0ea8ec5dabbb024aa5f1f59e73a1fa9c44d589151bb93196001c5f71aa2e4c00456, 0xd40b03aa7556bee372c824eb5c2f8d033e431778eb9d704d7bac1f31927fce4b70e4cfdc4b0497d5138d40fc000d6eed44e000d6e87bea000417b2f668e6ed5ddfaa695d679b348e724d9f29f311c4ae2234382fca088379, 0xecbd9a39cacec7d37b481234ad1bb571d11ddb7b5f6c3fddbceeb4bd1da3dbace216d5ca7544b3002baa3bb81b636c007621b636c002c0ec25accb4561adc662e9936fc1526ad7291c9b04b056ad409d091b2940000828fc, 0x1b6000ac91cd0832d615f01a034000609bc1bbd82b271a00031e2e2196000008022385642047c1963406d811d083f2f030599d8bc010001a12a979e1fbdcc147e000cc41023e14e238c89594d35e78bef0307bbf9447e4a0, 0xea9d55afb8dcb20938d033e431778eb82eb014c64b4c6e1c985b23236ea8ea109749eac80000200247068011cc43f39d2f45e787c805eaca2c58680001a0044ac892c13782f80db60f8f328affbae3f0000e76077cb19ae0, 0xed2d1bb571d0dfdb7b9f6fd1dc7dc1b75e66325001cbd32fc8d5910792585eacaf0746ac002f2644bd300905565d97b308a76aeede0faa695d65a47396f6f943791b88896d197186d909127ab2000415793225e980750009, 0xed5c7437f6dee7db3b7b4bd1da91c1b7516c3cc2aa00396e05f95c83ce754c58b18def24002f2644bd3009abd40027b0a6b2d6659a47358ac0f06b45d3971e5bf4d543aa8dbc4163ceb88002f25e9807b2f661152b3b1f4d, 0x82d394d42a5b75714691ab00198b343325c400179631c3e40191785bf0bd2f5601564b89e4ea0013d853596b32cd239ac5607835a2e9cb8f2dfa6aa1d546de20b1e7564001592f2644bd300f65ecca4c454acec7d37b4b46, 0xe340cf90c5de3ae75c13606bdd60f20c93fad339310216c8c951aa5a84849e4bf24d0a940038eb40fc80038eb24f24002f2be8bdd7a601dafab4d5ea0013d853596b32cd222b0d6e33174e5c796fc1526aa4c91c9b151a62, 0x534254006d7d5abc97a5ea60b7d3c2e015c4bdcd590554bd97b308a76aeede0faa695d679b348e724d9bdbe53c81be2225b465ca21237915c7f5ce41a12a1c9d4095000415795f45eebd300ea0013d53aab5f71b9641270b, 0x356003b8dae54a003b8b8baca6ac00002178255720950003400167100387f1896fc7832fc22f2de60970bec2daeac84adf8665e17080295ecc3313acef2f3fb28711ea3d87b288aec7d37b4f6ae3a21437f6bed9197478a7]
private def sub_c_0_6 : List Nat := [0x1386a0eaa1a54aac9158fd06d079cb98b1ae001addbd5640016ebb454a0016eb8b88c868001055ff88fb2f66762ed5ddbc1025ea9a53e3eb2dd5a43e4e72dedf2e87237d4e2225be30db3562451ba214106563e26ad52a1a, 0x9aa8767348e556de0e9cf356002902212476620570158c5078d58005d0d697fe23efd968829abd41d53aab5f71b9641229f14c2638d033ed7c862ef1d705a3fac24538e14c64b4c6e1c985b1b7d4c25d088d7576ac32b178, 0x3e28686f9b41ae003b8dd61be003b576568ddb747773bd41ad742ffc478adad3fe7d874ce235d4343c06f860760180007621be37c00771a14868002ffd41d853596b32ca7da47358ac0f1ce8d6e33174c99e014c261bf054, 0x1bea6a138aa06f3f822b86a5b999ad02935600070c7b1be002fc2ff9874d7c2829cb57a9ad623653df98db126199dd740d7357d97b34acec7d37b481268ddab8e877edbdccff76f3bbc7dc1b75e67dc1006990c021420e56, 0xca0e1b335730124f9354932206d0000010059c4680bc12b82661d35f0809779e3c5ff8e86bdf866591bb2f665272b3b1f4ded2695a376ae3bdb7b9f6bed9dbda5e8e6c1a3f5238316c155c0a30a8e62c58a17ce965d34016, 0x91c9b155b78460158e998b16285f3a1b46b588d7577e624c30f00a6d053cdfea555768ac0687201a003502f2eb50b515800ec3158b58d6d25c64cb45d8f33553605491da81a27125a40f39ab7e43ade1a41224d6bfd82b15, 0x60ac5728386ccc6d0049781fa0016ef45368001ad6236527ac7ec6e1fa00070c5935600000802ce23405e095c1330e9af8404bbcf1e2ffc759b86bdf86646af507614d65accb348e6b1581e0d6e331744c4796fc1526aa1d, 0x62b941c36661147921abf5424056632a50004171e2ffc757e19964617930e9ae71d41d53aab5f71a093ad70b131c6819f21e3b225ceb826c0d7bac0531927fce4b4c6e0fdcdb9ae31644c4bbce4724fcb0c8733c0dcd58fd, 0x776f04d2faa694f8facb75e6cd239c9366f6f9743877237d4e2225be30db356728472de4e4bba35c62d52e5a6b588fbf01248b4f28e0dd40668c104b501a00101a02c2e80c00765694f95ddf39889ca3d525b76bd6482b05, 0x54ae70007717174fd528005e391b1d6b762cc158ae5b1ae24b1363765ac632bd45c80ba8f76198d63f40077ec4f901748d70000073700217930e9af8412b82412ef3c78bff1d0d0ce37e1990d701a4147ef65ecca4dd8bb5, 0x43b239362ab390de02b1d33162c50bcf37699d1580aaaaeac0000e18d4ed0002dd7dcec0002f1739d55c6e59049d685376b8bbc7747a4545eea1ce000716b7610ba8000bc5d8bb57769ec093e3eb3ce743f53889ab122a2f, 0xa6be104ae0904bbcf1e2ffc7434000e6e01abc4918fdbd4d686bb9c561d353d812e3a7f8e41dd9c4034002f1bd58f17fe3a6b435dce6469874d738ea0ec29acb5996eb4d239ac5607835b8cc5d3267804c0a66fc1526abb0, 0x560000010bca6b30c06b07ca0c8bc2095c1209779e3c5ff8e8680015e23f6f535a1aee71e4ea0ec29acb5996560d239ac5607835a2ee6c8f2df804cd543ade0f3a6a1fa00178f4d4f604b8e9fe390776713c90000085e4c3, 0x204465affc758bf0e8291f053f79ef5002000680020022f29acc3f0825704825de78f17fe3a01ac1d916501fb7e1c3332f0b999583ce12589996b18caf903c4801001dfb13b8a65af3800316624c3311aeacacc798c677, 0x76aeecf8ada695cdb9c9367cb113943793fa7ea89a2200004f48a221fa00188b0bcee340003325ed8404a800002c0865e3ae2a00801000002c08b78bc0238eb8a80201a0017fe37c3a8db77ef1de7bd77b304df000800002, 0x629df994f151fa88958761ecbd9bb1f4ded2680f8adac58d1bb571dedbdafb61feeded2f4768f5aba91c18b631c156aed6d7028d07e80044515934cac101c675009c1451e4668549ab239362604c513d58000445d53b2f66, 0xe17d95acea056ee372c824e340cf90c5de3ae0bac053192d31b872616c8c8dbaa312f1d9238fd000bc9b1761ecbd9831f63e9bda5a376ae3a1bfb6f73edfa3b8fb836ebccc64a00397a65f610d34cf10b0bd195a0e8c7000, 0x3b814c64b4c6e08ab930b636e48efbaab12ee191c8d71258dc14b22c471df3132948f95d1100002330e9ab14e2bbcf1b825cf60a591617c1388f316c25e4b9194f7e636256fc668b5f7dd88b0b1a18407ee5731c416997aa, 0x4b7c61b66ac4728d18aa471ba88800011ca395d94e23c800a574b3b4bee2a1ee6110e93e1aa34001c00438870004140680160530e9af840043f71e2e4c12c520c811f55c2fb2b59d40addc6e59049c6819f218bbc75c1758, 0x4d665a3cb7e19ad210ea449aade0b12ab3a648efbb861ae24b1b82964588e79e6265277f2ba3400003400b029874d7c20021fb8f17260962906482a22ea9d97b3063762ed5ddbc1694f8facb48e72dedf2e870ee46fa9c44, 0x25a0034734b72a1767d0c37a26aca38b218d47059000ecd8f1720aa450e542ecfa186a64d5d47164ac0000291e78dc493a78662a92f80044403400b029874d7c20021fb8f17260962906408f358ac0f134cac101c67502b7, 0x6c1c7f47ea4706dd45b2440abdc064a00702dc52fe23efc248ea632c6eff9910f93b269b312936525ef2bab01640dc96cfaa32ab459000ecdd378ef6f7074d5ba9a63fddc9a5838186a65e892d21b5f76126819f65ea3a17, 0x706dd52205540097dc0e234c0babbf57e1247531bbfe644437313d165258623bc40d44b40000d002c0a61d35f080087ee3c5c98258a419c8c04738a22469d87b2f660c7d8fa6f6968ddab8e877edbdcfb5f6c3fddbda5e8e, 0xe249b155c8e3a648efbad270c35c49637052c8b11cf3cc4cf13010e652340bdca62a4438006942a45480035bacc5ec00361d4651c000119874d58a761ecbd9831f63e9bda5a376ae3a1dfb6f73ed7db3b7b4bd1dc7f47ea4, 0x3f4ca507d7e8273685686a058e65d20d01d37dd491c7058003310fc1f80005900d002c0a61d35f080087ee3c5c98258a419c8c04496f358ac0f134cac101c67502b74d665b494796fc01066b48688875221470a8489bc162, 0x1fb8f1a407720bd64ee063164b9304b148320b06bc0179c70891a920d60b000754ecced79b765694f95ddf39889ca1bcf59762f8f43f53d59c608291b6d896da40773b8f05bd9360c6b9304d3562824b1b829c463757533c, 0xe3ae75c13606bdd60ee053192d31b822ae4c2d8db923beeaac4bb861ae24b1b829c468457533c3f4ca6bf0d01d28394e3e97229a0010006b742c7480021dd53b33b5e6dd95a53e5777ce6227286f20058100d9874d7c2002, 0xc3e00800002002c5181535987e3c91f9726f25b8ab4202391a51af1cc2c04803229e93eefc3325fb99806800002c518100da6b30fc20020223f71e2e48338245910e20a3f0167aae17d95acea056ee372c824e340cf90c5d, 0x1240017909295996049000d5a1d7aa1964d75bf9ac568bb1d045c7980b354df89617f05849000bf0f384a82c0000097fe31c3e0058a302f1e48c9b82a5c20359f4685e2034004cebbc0340000160400806eef05448fc78e2, 0xc2e00581715c645bd708cb628bd08e02c1259ec16000054bcafa2f7e2a24b33a01c4ec658f8d0124000152f2d5a249a8faae1796045b59d401d50c659049c6819f6be431778eb82d1fd61268c96990df930b644a2585fd42, 0xdedbe37c8020238bef700d0020000080504bbd3779175e5e12f000d00001412ef2df78ec01000002c08012ffc3f8c7c200d2df8f065ae1de60441282cbef73b00b0b59f841712f7002000068025ff8c70ff84c79bcc12e09, 0x4a7177a6f6df1be401011c5f7ba69a89674c849182c004000162f105800006905059d94453b50d7d64f21c77ea0b00000d20a0241229fe3a790e3978058000d87612d66594fc561ad5cdbf4e601a0000080501e094e2ef4, 0xa8aba74058a60a24afb32a6319fb37895f55c2fb28766b3a81c689c067c85ceb5e3fe748fd40b12a00190eefec3d97b3763e9bda44576ae3a26437f6bed9dbce468f6ea9310044b7ec62c4a800668c3b098920000040280f, 0x43b354e5b78196a8cfb3da124001b0ad119600190905ea9d97b33b5776f0445759691ce5bd9e41321be2225b46505e1418b16400000b2105848d9d11c2b3a10016ef64e36e3e63a5feb3f316b7c90c09d365b5c3866359ee, 0xd6dad590e6cdbbacf576b0d642c8006d7db0254000016420b091b3a1b7adcac91c8f8c0b7780264f9bf1d68459ebfd70ba6cc59230ce5b8d67baa2ae9d0162982892bec254597358ac0f134cac101c675026b8f2df866b48, 0xc4ac598a97e16400000b2105848d9d0920239886deb72b2c0b778025feb8567e48bd57d30cba65f2bdf610958d65fb42eda3dcc5b6e545c4a2c994095001b6c59601c32c63576b0daf9fb596b6d6bacc590005d0bc73f5f8, 0xddc67500838f23342a4d591c9b118246840334006c2bc84380031d5db7d87e800668cc7cb0fc000bc99d32102398868623650bab21318cacc1efb3106699e46b80062cc54bf0d00017ab0cec28d67baa2b18c4d9f980b28, 0x5e435f128fcbec5c311811cc56108e0cd20bd53b2f66762ed5ddbc11146955cb4a7c7d65a43e4e72dedf2e873c82688df53889c620bb6cd588bcc591349ea521192d02a51c00771b1e4b400764134268002f28ac9a656080, 0x604c84161236745646deb7125918592f21ae5c31191c28e57fb0f65ecdd8fa6f6934aae5a376ae3bdb7b61feede721a5e8ed48e0e710b60aa615c095228e003b13572a400377801604c84161236745646deb7124257230b2, 0x28ed69820d01b7adc4ae46164473778022bfd87b2f66e9bda4451a5573c743b9feede721bace2400750eb4032de00377801604c84161236745646deb7124257230b25e4047310d7c4acac7e0fd21d958a394700025777801, 0x12400000892604c8416123674564a3b5a1a036f5b895c8c2c808e62239bbc013042de33482f54b0fd99d8bbb782228d2ab9eb2d21f1f396f61df43f5388896d1d6ac45f0d552a3c2de00000b2105848d9d09202398981159, 0xe3bdafb668fae491221895001bbc00b026420b091b3a2385646deb7124046c2095c8c2c9791476b43408716f2fce71e4ea0ec25accb009eb51586b7198ba64c5337e0a93552648e4d832d1856a84062c58a1741e61456c61, 0x97f892002c504aaf1238ce544b3a23d8e8590950000097f801238cebcbb01eef89f2032c6397e13c335cee2c800314dde009722ff12400491daa6757d8ac8db6038dd91b22cc40471d284497e43b2c730c7d8fa6f6a, 0xc7d8fa6f6ae3bdafb668fae49122196f00000812ef5de7bbd722ff124004a3af1238ce59d63af2f9424c301f76193bbdf84f189d9ab2ccee5bc000025fe00491daa6757d8acb01c4d8dd95b2364598808e3a8b4c973b947, 0xaa615c09522de000496ef004005720952debc49194767436c4a80012a5bc012ff1240048e339512ceb0e92323cc131d6611652603216f0000097f825dde0077aef32dec50bf327c742c97892367456728a84497e43b2c73, 0x43978e25ddec9f0eb1b646c8b3f6623dd62a35e56c325bc66f5476aeefb2f664f6ae79b73926cd2a223e5e50de4e49de9c2698002f1dde57fb0f63e9bd97b327b572d1bb571ded3db7b61feede721a5e8ed48e0e710b6, 0x8d79f8f716f000004492f1b557d887095246ce86de48d6f8959580234c044b8623cfc7ba35e193605bcec96f001bbc66f5476aeefb2f664f6ae79b73926cd2a223e5e50de4e49de9c276400001656ceb28e56606c77311b0, 0xc97e26db355fa83efb30d6379e111000cf59e57ea0f001987283044020004ae25dde0057892367436f5be482debc977aedc33a036146b3dc5bc00095002bc491b3a1b79235be2565624ad56ef00443afb16f5c38070cb1b, 0x74d8e887123959cd62b03c4d3a813599653e20c404a7e32d21cec5d8f2df8fb8549aa8767308291c9b1bc1873ab081ea0150ba810c380041eccd86df66d2c6efc6785fa8d000001238ce40133ac9f959d363af2ecb144fbb, 0x6377d999b35cf4888000012de4719cb3ac9e2488f79712b89596289005959d3304c75985112349b661faa3b176aeede0f6659a399f1f59e72def43f538889775624557461c00303124004b791c512ce59d64f6099b48f002, 0x133db7b9f6bed87fbb79f4e3fa3f523836ea6bf99ce640061b4cbf634866e90986000e2fdf25f000004b791c672ceb2789223c48c4ae25658a24011875d088b2bb03bf0cd58630fbed9d58d987000cb19d28974cc1320661, 0xec3d943186bec7d37b571ded7db347a449cd088c380012b894496ef004004b791c672a259d123c9e806c51875e4618b7800672ceb2791e513bbd76aeecace998263acc297fde864ec3d97b32cd0d6ae7b1f4ded2d1bb571d, 0xe3a7f8e44e8528000b7b1412b894496ef0040059ca8967448fcb91e5e2b78d232acc23f567b35c757e3ddad09591595b996100df92216252400196314caebc713b3a23ca259cb04cc261d112345d0690002f1629bbd2ffbd, 0x5619032bae95a200377af23b257fb0f65eccae7b1f4ded2d1bb571dedbdafb676f697a3b47ea47062d9220552a4e05580000022494911c5e36a8b7b1412b89777b2a678bb47ee62ca37dae74d3c46764afd6fec29efa6aa2, 0x49a8be1306e000bc7b0a7be9aa8b8e9fe3ca72274294000c8d916625240006830564e5bc00092dde00800895c4a5bd8a2922381006daf1657adf245aa5299fcf7108c32bcafb4d35a2ca0bf62356025400314ddec9d6f31b, 0x6f08c05a9df6a83c5662bb9e77942d29972a2b8628f21ef45dca3af57a074168d305a003c7acc3162c5da2cc000b75712e2000720362f17e8b88007000d81b0007544f743958000529eabb288b0dce372c824ed71778ee8f, 0x248d9d4d3005bbc4a892b54bcafb16fc3b88d940db2b2c07212ea238bb340011b08390bf307cc41b9584ace6b1581e269adfa8135996eb4e304008be3341571348688e762ec796fc674e1b552441526aa1d91dc49360cb, 0x1256a9795f62df88d762eac3aca0088db2b37df1bb015fb90b3d02d62ec0dce662792c1f507614d65accb75acacd239ac5607835b8cc5d2f8780534796fc151d84d543a97a471c34d8259bc1e79f0a9ab71904c544016800, 0x1a17a96cb14cc45f862a94f55d944586c71b9641276b8bbc7747a4d45f09869800a64d886280000248d9d0dbd6e470495aa12bbbc014d35e591afb16fc3b88c08aea5d9a00f72922100b41680000248d9d11c9a600b77895, 0x1b036000011dde417d570becad675038dcb20938d033ed7c862ef1d705a3fac22f0a6325a6370e4c2d8db8cb5470544ba5c1b600000923674257778021a6b798b315ca234c000011256a891b3a05b805495f6c324704aeef, 0x546de1ed1f61ee00000892b540b700895005bbc698115bcc16fb316c33b0891b3a2383906da94ec3d97b327bec7d37b4b46ed5c744c86fedbdccff76f391a39ba8f3401e89ae9017677102d8799c4ee0ea8d89d036c00762, 0x59034c00095125bbc010012476a99d11c05b804698115bcc16fb0db1ee417aa587ecbd99ddbc1eb2d21a57396f626437be52371112da32e310a1b625c05a00008cace6b1581e269d409accb0806911763cb7e3973550e8cb, 0x1b63dc0021215d18c6d800ddece56f31662b9719d11e5e2b912ffbd30fd84c3765ecc1afb1f4dc85da5a376ae3aba04cf6dee7dafb61feedf95b4768fd48e0dba8f39cc800fbbf6336728e235d1d8e6c2085ba426150d1af, 0x8bbc7644b9d705a3daf75849a14c649ff3a4d31b87268082d92e9b70da448ebc1512ef5915228186ab6a98f7000bfd78df8ec3d97b306bec7d35512a9ed2d1bb571d149db7b5f6c3cad2f4768f16d39a1723343863c5a555, 0x38e2645275388896d2ec287f9ab3942033b5309f781d14800016af10024704928912a00b77b395bcc1469df666b7e199e8562cce88f7bbc74bfd67e48cdb99c7b905f55c2fb2fad6b3a8001b8dcb20903aa9fe340cfb5f21, 0x60ac599d11e3ca41dea4a7c74bfc3aa3886c8f0b148f290520000f705abc40091c124a244a802ddece56f3051a77d99adf8667a158b315cb8ce88f1055a1d531d765ecc1add8bb5776f0567b4a7c7d65a47396f799df2e87, 0xe32d21a245d327a49bf5023ee4882a4d543b39a477124d81b5bc2d27b4521aa8b56a9419c419a30c135483d48be6b55ad232c48f05200071d6f8c30008ba1524702d100dfa731939aba80490015e247144895005bbd9cade, 0x3717db1d66d666cd6fc7bb5a12b39ac56d4065bad080f5b29da41936fc7de733d484a6205200012400416af1238a244a802ddece56f30562cceb390d3becccd87335d0b7e07b8a4959cd62b03c4d3a813599653ee30407ad, 0xb881069098547a6beaa89212a003b12ae12400001001dde2484a82d5e24719ca89674b798b0a44025a4bbf61eca1afb1f4d0c7dab8ef6bed9a3e732448440b4000920020b57891c512254016ef672b7982b3a23c291792e1, 0xecbeabb319ced20d1ba9f713203fa6f1d3fddcbb1b46edad2f5276aed8e0c2ab81071a3864b6e16c803b5e8fee7c7c2d0770cc46724636c7506cc1c519a3829fb4e938585c67cea6ba66416df800d8a99ab161e77d87639b, 0x34abca68dfb14950cc40ae425392314b62a2ef493857001d378e9feee5d97b4834ecc04717e1d052ce82b86b0de05af8e0a9a2292a1d931a615c0074442c34c00762ed0b0c52000e01a502b85700135808e2fc3a0a59d63d, 0x706dd5a5e8ee3fa3fb90554007dc5b38107015f56ed7836429ec9331a68c07b857001d9808e2fc3a0a4d2af29a2292a1ce43103dc003f698e058698000238bf0e829ecdd97b48346ea7dd0076d6962659d672c2e33c2bbf6, 0xed7c862ef1d912e75c168f6c0d7bac1d0020324ffb4cc7591b930b64bb29e489830db27dede3626644c2d2998692dcc48167e615c00011c5f87414b3ac7a673b0f65ecc257b1f4ded2d1bb571d068267b6f73ed7db0ff6a4, 0x9a38284a800f558d816c51c558898b31564d95d9517494492a924270863dc0002901eb9180df666b7e183777c4f9018e0d300004717e1d052ceb3963d01e15c82a5ff55c2efb7656b2ccd9aea0006e372c824e340cfd690b, 0x431c2daf7210ae0004acd60238bf0e8296758f7b2faaecc673b48346ea7dc4cf4de3a7fbb976368ddb5a5ea4ed5db1c18557020e3470c96dc2db91200ed7a3fb9f1f9d385c67cea3327031d646306429ec8d3c6c3de2886b, 0x1f054b4a28266f6e4f8c32e8001c75962d20035020524e05a0abf37946e07b910290000ff85827efcde51e61ee44085800cd59b4f20f7000e7408e2f01e7248498292905499a997a4f6d058950000471780f0ae7084af61, 0xec286082a5ff55c2daf803cb2093b5f21bedc6819c5de3ba3db07296bdd6199b3573ae08340103fed334cfad0a6dd45b25d36e1b44b895216520ba1b8eb4fcc7b9aa220620bbcb735c45a450570000ac99bc22ee00008e2f, 0x20a0938eb9d6bc00e44810d326dc4b8b66c18771ebff5fc7415396c7b77c45791e4168e42be07bba5bcaff15c4b6299631bcada004a8f72162540038eb5042c007064f23dc003615ae25400011c5f87414b3ace415e6b6a0, 0x29000008faaecbc2dacf1ad4086390f586982d819b820a64141271d73ad7801c89021a64db8976759662ea5d193c9836c2a6c05eb1789522c00008b3ace5eabb2e598bbc2dacf1a066e0864f260dba810c721eb0d312e853, 0x70414c82824e3ae75af0039120434c9b712eceb2cc5d4ba3279306d8559c88b63ac381d4e902d24785f03ec2daeb84151e4642025811bc2905d11d97707e1e4ac40235c0fc002dd717108bb80071d59cba0005c2b3dd2ce0, 0xd3214c5b25d36f0544ba0522c003d5765cb317785b59e340cdc10c9e4c1b750218e43d61a625d67414c82824e3ae75af0039120434c9b712e2d808c2a07e014016ef1dc0fc00011f55d9785b59e35a810c721eb0d305b033, 0xee5d97b483401ef000d03a90e318ac4233102c1cc158001d98430260fb685b37a71252e0ac000ec81f43e800ec809813000d41d850c35f007967aaa9f20bc2c1203fe43c6819c5de3a0ac2fb60e52d7bac39d7045a40834c, 0xed5a91c1b753fddb7b9922ed7db02aa003efdc9a5e8ee3fa6747b817ec2da732383806653f95179a4fcb09096ba56058a17ce85dc43026aaa5e86c0260003863f17a001d94b4c27a2e290bb800350141cc169001d378e9fe, 0x256f05d8f66eca2183e846beccd6fc30a148a82dd93e08c003b204608c003b40de1bc003b272521200024350cba03f1eacfcd59796a2e15bcbfef6af1aad883196cf92b9c88b765ecc1ad54faaed2673a6f631320d38eb46, 0x4badb356728850de5131d2594379cf8a96a64e85f37308c1f4b01163580ec1d800ecdd94079882210d1e603b648292e503b000ed7b37657eac90524f922c0003e913262fc0b4e742210d24303b0fa001c5ca10fa001ddf39, 0x9eeb143ec3647a852a6c620fa001b0ab10fa003500ae08c02a1b32408c001b08da08c003dee3d01eb857faf1c418cb39765ecd2b08486b568aa5a5105762ed5ddbc17caf8facf36691ce5bdf18d0e71c4c91bea64ae2225b, 0xe6a0f135c5d8e864c021f7245c65c639d0a9a49bf4d591c876737124d81b5bc2d2470f68e108909a618cd372a0cd905ab5520e1184687abf0cd6fb4b458b0c40523d04c003500460fa6208849386cc9023000d4003dca8d1, 0x8e864c021f794fc6446854d24dfa6aa42dc9239067124d875486b30c00b49f0ac529b3dc1d800d9f25424672c658831ead46a155af6e5d04abc407acfde6bfd6f2e1cbd9a9d36f504def41dea0ea85accb29f0ead21a2456, 0xc9d850c105f55c2c1235fcb3daf90ca711bc7419c5dd1ed7b721d073ae085c0683ff8002218515add562c6908c0dc1d8006b77302300054fa830b808159b88946ea7bfb8f8adf3bdabfb67c95ea8659a43448adcd534c5d, 0xe2b7b57f6cf92a1ebbfdff0779842275432cd222b7354d29ae3a1f794ee75bf00448408d0e9d521b371f0931076002f68050c9d8648e274becb3006252de110002a7c2e020566e2251ba9efee3e2bab6f9ded5fdb3e4a83b, 0x102b371128dd4f7f71f15bda0157f6cf92a8043e8441f053f79ef507600100ea0ea8659a4456e6a9ae2ec743267de53b9d009355ea06d3aa0792107d0000783d05b0e2f50989103d8078006a0c2e020566e2251ba9efee3, 0x48d7c01e59ed7c85964a7e3bc6819c5dd1fca5af75873ae092c8680207fda66990a6dd45b1b7d4c25c2265062ae9841e251528e46e3db0880016eb8b7642a4006170102b3716e3e2a0157f0441f053f79ef50880001de17, 0xd24df8024d591c8338926c5a42e3286f50dbbcc7c7bdc00da562d57428620582cb97d18894818262f001d800c9ee9841a4221acc1f0c7a29a2e0002a7d4185c040acdc5b8f8ae4fbda0157f6cf92a193b0a18c4e417d570b, 0xc00bd3dedec17000312aff9302c0003b5eb2ec5f1e87777ce7a9eac88839922aba0880030b808159b88946ea7bfb8f8ae4fd5b7b402afed9f257396a054e0ec2275432cd21a2456e6a9a535c5d8e864cfbca7e32e31ce854, 0xdc7c5727928dd4f7c6083b2337b566f66eca0157f4ac568415dabbb782d2bacf367c9ce5bdbe53a046e2225b4bbc639436c6f211313b2c1719418aba63bcae712c014720761c8be04e2e000771b562f8005ed00a2c182b15, 0xed5db1c18557020e1baa00ee7c7cfa32c59b93f0bead00a15e74c076d25bd9810a4f1894d7bd95e005c2d976cacbb1f5bdd0d41a800765c9ee99232b98666bc1f33017d01c248be001dc6ea0be000098242dfc2e020566e2, 0x659c75a376a0687f8fa76ded7db3523836ead2f4768f0abdc064a0016c831c0b6e17d9437a899de63e0352ff5c2aa712b05c01b90378a47ed554df9889ee09800765f55da728099e9bc74ff772ec6d1bb6b4b339d981a6a4, 0x777cc02e2e091de70eade5ff7ff1b2cf6d2ae13c62ad08c53bb86a00185f56908a8b888f76bcd73aec1d8000900997f2dfc2e016f6df3011ab4566e2dc64a38aeeac9ef7c6083becbd9966919170193d5627339d37b1f69, 0x1b445800026c5c0ed935f300a12068e32c418f57fba6c6cda58462ac4ac5185e5763d36d8eb3ccf0368688005f2bdf340da0000981ddf3c5c1205c77762c2f98a0641a2002f4e2a5ca2f80062e5cec053c6366d22e000026, 0xe322082a6926fd354ea90d91c8778926c556b15f0b785a4534e9cf72b00018a76659b2b1ddbc1089ce5bdc444ba4e800636c4b6298eb3ccc39f98f1290018bbbb8b8c658831eaff74d8db2bb696118ab12813616c759e678, 0x76c9af98050901a86891662c5605f62ac7abfc350000d412013005be60ef173261a24598b617d5a42361008d78c535de20d727bb401295feb964c62fc019410093ad41d50cb083690d122b7350789a62ec74326010fbca7, 0x30937468800c5cc5583f79c6cc5d80184eef8882600017003c2662fbdcbc88bde00620c4002de64e8d85c00004d8b824005be60ec350d122c2e3bbb1662f93c35000c658831eb085ff8c48b000c3fec97fe3d1a20001362e, 0x1a393f102fb22c560b06225d0c9b3c6455d4344002f221c4e8b07542c0003a27c02c0000aff61e9bd8fb2f6634a39b8eb46ed5da7b7f6ded7db352383697a3b4785516d399c0d3e48c56000777c4f905902eacf04580030a, 0x23463cda98835844245960000bc6fc6ef5e5a814ff5432dd69a4456e6a0f134c5d8e864c51b7e9aa876732c56f002a169e743863c5a0db2c00001306a091bbc1882538b8d407e2f0997b9796605e38bafb63666abe1805f8, 0xecc1acd2adbf54673a6f63ed3c75a376a06821bb6f6bed9a91c1b4bd1da3c2a8b69cce06a5c274382d0bb0ae2ee5dc000e19025dc002154259b8bb0005e37e377af22c1d97b306b9586956d905762ed7acb4838e21a77bf5, 0x9843868b694f17e331b35c1c580bbea053fd850c75a20beab858246be00fb5f21147c7419e8fe52d7bac1c773ae08340103fed334cbfb0a6dd4db9da23463d628977da5e12787b220f0c26000dc02b377af2c1cbc6fc765, 0x68e0c64b6e6962d9baf22ee7c7f5276ce9bc74fa1fe59a18c2d83e0c86be9e521bcc4349f8bd91a2f40006adde120263275bcbc41362ec6cbff1e8d31a20002406adde0c578ee004a09b1700f38b8d734e2fcc17b8562f2, 0xf55d8fb5346edba39a58b6ecc673b48346ebc8bb9f1fe9bc74ff6efc5c01b153b66021de6ebab1cc3c29e35d27ea64e9c8d9e4434b0000ecbeabb1f6aed82f61106417a000323140c8003b2faaec7da9a376dd1dd98ce769, 0x9ba5800006adc1bbc2404c64e09b172f14f00c6fc335ccac8b350ac5bc5bf39765eccb3435faa339d37b1f69e3ad1bb503410c7d3b6f6bed9a91c1b4bd1da3c2a8f99cce05cf42747a620bb46217b8a8b02ffc7a2f400765, 0x7967b5f2194fc7419c5dd1fca5af75838ee75c10684b2040ffb4cd3214dba9b7d4cb144b97831075cd42b206c580325e62ee6102dbed1528c46e541152001adce32ee003506ef64ec896f16fc5d8a97fbb6c7afb580884, 0x8ac9a535c5d8e929f8cb9d0a9a4a3cb7e91d356737124d8b14052d24088f50a18815c4940ac6277b078a685ba782f40006adc1bbc2404c64e09b172f14f00c6fc335ccac8b350ac5bc5bc5eea053fd850c105f55c2c1235f, 0x2b080548005e3d97b306b958ad07310576aeefacb48e7271c4312b7ea75c884e17984f8b00005e22f7b286b958ad09d10576aeeda5759691ce5f29c710c4ae223f5e5075c883ef79807492cc217a00178ea053fd50cb344, 0x17b609475839644d42d0004323de8dd8351c2f40006adde120263275bc0c578826c5d9c93c5f866b994b7b22cd42a45ee2a5feedb1eb019ba5835029fea865a2b2694d71763a193e32211ce8546fd356474e658a0290223d, 0x27a155c0f7338070b1d6466bab34c199e214169ec84e6023c1d5845a5a84ac0d794d0138000116759cb17e25b14cb18de80c802f5eecb209c1380070009c138006fe2e42f4000116759cb1780f0b41dc0d625b14cb18de80, 0xd49dabb63830aae041c37540185e7504e80e1688c85a0000459d6721338bc07c070ee06b12d8a9a4cb18de80c803dce24d40b4003b576568ddb747766068e0c64b6e33204717b22c3a0a59d369cdc3e40796f133dcbb8371, 0xed40d03b8993fc7d3b6f73d48e0dbaf720b5a3bb80c94003e5b8bf680e4f4d299e21474decb5d2623c25b8bd7569a097045b02168000e18b02f400011c5f8741480f2dfd97b4899e9bc74ff772959d8da376d696673b3034, 0x5d1b5b2b6d561bb4b3c6d15fb2566d864275a83aa1960fa20da4456e6a9a535c743ef29dceb7e00820811a1d3aa4366e3e126208c006e0ddec9d9166a158b78b7e2e5fec064c646923d97b32cd0d7ea8ce74dec7da78eb46, 0x3dc0c4006efbfe09800048ce409b1706addebc41884c5bcc9c68b692dec893c0a9cc98cb3085ac4ac6c11e40ceabdc118000d5bbc2404c64e3456f0312df9c8133691538c9916610b58958dd8ac54693172f14f1993355f8, 0x3901a83e800ee33b0350006738282476659b2b0d2bb176aeede0be3eb3ce5bde87ea71112eeac45e1302d000717dc6a404c000d01796a0ea865bad0a28ac9a62ec74e321523cb7e91d355360cf4c50b424000c2faec846b9, 0xaa6045b381a96988688005e5a83b0a18eb428bd570b6bfc8419b5e73a7fce49fd7f62f400339c1578597a786179a33c05a0fa2a40007dec2863ad7aa049967b5ca7e3b17747a2f4b30383e800ecab34d2faae9bc74ff1f4]
private def sub_c_0_7 : List Nat := [0xecd2b15a06334ab6c82bb5776d2bacf36691ce5f29dc13d11209f28388de6779fd13c0038089e13c0019ce0a5e41f6fc3355fb9e05ef65eccb34d2adbf54673a6f63ed3c75a376a0687f8fa76ded7db3523830d4d2f4768f, 0x56f15934c5d8e864e53f190a8dfa6ac8e4889b0b00cf2f7081292490f508c3d000d34b58b000067382bb32cd958695d8bb5776f05f1f59e72def43f538889775622f0984d400339c14bc9965e1628d018685a09195efc765, 0x648c8b0fe2ac4b9ab5e31b63d9f813031dc02b054e640f42783d00013d4d59ce0ac7ab844f000f1730d9ce0ac7ab844f00063603d9ce0a5c3901792debe2c7b3f32cbc2c5313b24f163444f6785fb7e168935d41d50cb75a, 0x9a3bdf7defa0b4003356e015808d9ce0abc3c557f4dd2e57e03e85a2ef9e17a85a0019ab700ac046ce7052f23b216b7be75df5bef7e58adfa5dc0030f6279e0b9000c2fb88560d10014d661f8b15200007823be38db2478b, 0xbecc45876782f400011b39c14bc807ade0f57844f715dc79a868825de77c42d177c4ac7a68df6df6cd77d5f8dee1f4ec85a00003d9cade04782bc5b159a3bdf7defa2ee0000787a04bbcd9cade04782af089ee2a16bc5b15, 0xc4e5e99005a00003c3d023bc227b8aee3cd434412ef35fcce7052de5e4168c1177c4ac6e68df6df6cd77d5f8dee1f4ec85a000c198e62730400011b39c14bc807adebc21e84f7155fd7c42d3062f589d9005a000c19b4cdd, 0x29ebcd8a5ec0f4002f45ff6081e800023bc21e82d6efc16b5004011c7a3478aee30b400007823152ce42d60a6445dc2d000370bc8bb80001e08c54b395bc1eaf089ee2bb8d7f5f1cd4347700acc32bc82d66465f9a183182, 0x2820016ebf830e002f080f5fe27854b016738296f1845c97c66ee27eefe2d8ab2cbec5df2997a5f4c45872eacd19e190186001c558a627eeecb32017a304bb2fc184000cd597e772f4002f0eefc1609808b22c158770007a, 0x81fea11c990000168078235fe1e9725e113c2a580b39c14b78c218662d7a7705f16140183e935d41d50cb75a282d21a2456e6a9a62ec743279a8fb92294fc64420546fd3545618791dc49361c819ed56100b515ad51cd0eb, 0xbc37c4c330a2837e19adf664427980b39c14b78c2316bd2094036a0ec2863ad49120beab858246be00caff6be43bec4271d067a3f94b5eeb1be9ceb820d0040ff9c9699a677b8536eafb4dbef3556b14879d730a68c4be46, 0x153786f8986614506fc335bec27980b39c14b78c2316bd2018c8765eccb34731a5f54673a6f63ed3c75a376a068218ff1f4edbdafb606a697a3b4798116d4f8cda0e84f6380b190001d111f99b000168078235fe1e9720a9, 0x91c8753637819e74e10185480ff5158720b400054b39c14bffb2f6659b2b0d2905762ed5ddbc1694f8facb487c9ce5bdbe5d0e1dc8df5388896d2ef18d58131b62034726921c827354003b8d983480002d00f046bfc3d2e4, 0xe0fbc81287a0019a6ff619dc02b0390000477c6f080f0b4bfc3d09e152b9180b39c14b78c200630cc59855e9dc05053c5f866b7db41322cd599056190355a83aa196eb4d222b7350789a62ec743267de53f19108151bf4d5, 0x410064283c08c4064007544d6e775034432d1d0024568ba15134e92e3264e6aa6c91dc4969735718d20910b56a9419b893821c8493800a8e43acc80005baf3cc300071d430c200022f783c594100008ef8de1c5f8d19c8a9, 0xc96017ad754e6a61e2b1968ba15247269e331d0c9cd54d88c3496a0689c496903c6fc875bc26b73ae31a4122008bc8a0df1bc3e2d922c53ce610a686d30d8f89293e20eab20e3559ba2d5aa5061ece21b899a2d064165d70, 0xeb4bc8870429bb0715ba446178fa101160da20efc07b33a68e90042000e3a8207b001d5134c56e3265a2ec74327355366a0689c482a48e6906f79ab8c244c2afc1c833ad545ab541ec3adcd07b0850969019b0840017fb00, 0x576c47bb87b22d88b2086dbf0911751c6c7c7233c0eb558d54700f63062ac8381900038636907000d6ea90f6000d84700e0000e3a840eb000014129c5de592faa45632d1742a48e4d3c663a1939aa9b11837ed40d20dea6b, 0x29ab8cc353927c0640032c63b91421000ea915a53f5ae6a08f503485e41683d1413ee61c1e26932d1d1bf21d6f11742a48e327355c626b6739a6f8de15fec0002e4b04bb83791c51598d702819beccd57c663084c558b9df, 0x614458fd81900021927c481560002d2f20f4b8402825de58d4119416737c6f0ea0ea865bad34868915b9a83c4d29ae2ec7400864e53f190a9a49bf4d591c8778926c6f0b49181f70338dbc5ac53cf8ab12984628add22042, 0xeeec2f110e00001697907a5c201412ef2c6a08ca0b39be37840cf65eccb365610934a4d482bb176aeede0b4a7c7d65a43e4e72dedf2e87237d4e2225b4bbc6356728098db10198134809c55e36becc019aaf84fb7e331cca, 0xbc3d97b32cd34ab6fd519ce9bd8fb4f1d68dda81a1fe3e9db7b9f6b706dd43534bd1dc7f47f70193c88c08b66e352cb7240439236cd9271d60001185a5e41e9708050321f412ef22837c6f0e36becc019aaf8bf198d85116, 0x38b8d40c87d1c1e2d9210e4f17e331b355f3a082117aeee3af50761431d6882faae16091af803cb3daf90ca7147c7419c5dd1ed8394b5eeb0e75c10684b2040ff9c9d3214e073fb36e7bced0977d68140fcc10320017910e, 0x44fa83aa19654ed222b7350789a535c5d8e87de3cb7e9aa87436b788f474c2100004616b34872dd606777e0bc3401468eea023ab4946e5c5e0ef5e2ff64c0c71b680f176280c8000b408ef8af20f45059cae1ce401412ef2, 0xecbd988cfaa339d37b1f69e3ad1bb503410c264ff76dee6dd7472003ee3e603bab3a63c1ae85a000067175ed04bbcb77823152ce7052e15e4c9ef089ee2b9317f5f1bec5df2f4d10aeccd83182cc989d7ab20cf19e58758a, 0x44fa83aa19654ed222b7350789a535c5d8e87de3cb7e9aa87436b788f474c2d00067216b50761430417d570b0480fdaf803cb3c878e82b0bfc6819c5d6c1ca5af75873ae080834cd3214c5b25d36effc4b85a000c919cafe, 0x7b617c003245e4bf83d6a0ea865bad2a78ac9a62ec74327c64420546fd3564720c4d8b16aba3047b0803d000648bc97f765ecd2b15a1a51cc46482bb5776d2bacf36691ce5f29d010d112037283aede6709c90f40019c85a, 0x3ee7360387a001dc6780eb001ab7578e0000097796ef152ce7052e113c17fb2f6634bea8ce74dec7da78eb46068264ff1c86ea800fbc1b0d41f400339d41d850c2a7f540fdafe59e420ac2ff1a067177ac3d26988205b25d, 0xdde08c54b3964ec8b2f5f1649e2f700acc14b86f089ee2b9317f6cf92b896c532c636c7b406272e57e3343330f41f4706b1d65accf76b8d75afb606c15eb9e05ef65ecc6956d119f54673a6f69e3a0d04c9fe390dd475a00, 0xc9bbd40c800046066f6e2edde097790a9672c9c213220199a8060000338baf6825de5bbc118a967382970b27bc227b8ae4c5fd7c7c5b246459782d625b141e99631b63c03329e272e4bd73467861a03000019c5d7b412ef2, 0x3fed31d437516c94113096aa81e800025de5bbd70b14ecbd98d2812233eabb499ce9a2381a71d6ea7f8eea003d138a019c00f40016f32760c108005f2c66b8011800018ce99b819018002ab5edc5c04777825cbdbcb386f3, 0x6f7a1c4775388896d286ac48b0d552a261c00035075432cd222b7350789a535c5d8e87a23cb7e9aa8744b3784d41f400025de5bbd70b140f5a83b0a18eb4a9fd570b048d7f2cf6be4229b8ef1a06717747b5eeb0e7522868, 0xc6f8ad920e0be41e8006ef738f2466f611c0003175ed04bbcb778725c2bcb79ef560e03073afec66c92fbaf5cc61e8706252e0c7d8ee2361ec373d07a000097796ef5c2c503ef6695869409119762ed5ddbc17c7d65a4739, 0xe17d95acea04319641271a067c862ef1d705d60298c9698dc3930b64906dd5d8977403800062ebda097796f3dea03073b14032c1c3d2f15bf7cb133246578df12aff0f4003175ed04bbcb79ef560e03073b14dde1c97087a, 0xecbd9a562b434a04882bb5776d2bacf36e72f94e3c449c3ca0ef3791ec00012ef2de7bd58a6ef5feb85d35eabe8b7d98e26beccaf12aa81c1d87a6f65ecc1ad54812e3bda4ff76f3ba215bacb3400701f60eb000c5882faa, 0xbcb5075432dd6841c564d31763a193e321526ac8e4d88c12342020e00075825de5bcf7ab14ddeb7f135d7c56caf12ae4beccc6fa1581eda83aa196eb420e2b2698bb1d0c9f190a8dfa6ac8e9cc9b2102461ec00377958, 0xa7ce0523141001bbd79314baf8ac8b15fec3d37b1f65ecc6940971d68ddabb49feede777b6f6bed938b52383697a3b479810aa2da9f38148c4d4002f220fd97b34ac568694093b5776d2b9b7397cb1139437939277a70916, 0xe4bcafb3341f8cc6d56636184d57f6332d0341886235d59e73d3200f400377e255f450711aeacf39e990168001bbd7931422c57fb0f4dec7d97b31a5025c75a376aed27fbb79ddedbdafb64e2d48e0da5e8ed1e6042a8b6, 0xc5d7b412ef201839f706ef032c8967b04cd65df118acc32ca18d2dfbaf8972a2e45d17d99a2facf23ac0062ebda097796f301839f77b14dea1e9912cf6085df15dea5be1e80062ebda097796f3dea03073eef0321e8758f6, 0x3f6280380006b73c4500005e3ccbb017fe11d37547405301c05071dd2fce38f6866cba2b47a2e4c30b838000c6f8ac9a990000c859230abfd8c473b3926a00183b24c6ebfd7be25656c7d8ee26cf39e9898f60000443d64d, 0xed5da4ff76fedbdcc4d0856eba39001e01fefb1d09ca1d8d74bf8005e3bbd8be256563f73cb130e05ffb286b95916dda905eb271cfdbfc0e000178a9fea86596c4746fd39b16d002fe0017887020beabb2a9f5b00938e9c7, 0x5e37cb172df1d60443d64d04bbc873eef0337d1988f6bed994bfae462cc3712870657898380000323aefa3310197b578df2c5cb7c0887ac9a097790e7ddf7db32ae4320bdc38626657895540e0ec3d37b1f65ecc1af8eb46, 0x380de6709de2fe003b209b136000aff61e9bd8fb2f66573c75a376aed3dbfb6f6cd48e0da5e8e0aa2d9c0a462a43d8000eb0f58baf6825de403073eef032bc56fdf20e0bc970dd7c6ec91855f6c4c3f1746540e0000065ed, 0x81864000025de5bbd70af2c563d88397fecbd9a562b434aae5dabbb782681a5736e72dedf2c44475ca1c9b7930a7267097f000cef77af204bbc883f65ecd2b15a1a557226ddabbb20ad2bacf36691ce5f29f80ef11206728, 0x6765fd7f190337d948c89bf55d37b1f1ded5dafb668f41897a1f97f0006417f33bec2a9c1217c20bc74e81f833466c0035ba06668002fe676643aa19654e5f23a37e41897a98190000bf99df659584644dbb520bd64e81f8, 0x3360003ef65ecd2b08c905694ed5ddbc17cbd65a47396f7c604711b88896d2836c86a8e43e80004bbcb77b341f8cc6d5190cf0bab3cafa621894c800004bbcb77ae11ce5fc68310baec4b11afe5d58cf3d32032000312e54, 0x54e091afe5920beab85f6be43c778d0338bba3daf75873ae08341ff69814cb23876ea2d9281b712c25eaa2393360017f6330fbd97b3119f55da4ce74dec62384d034e3ad1bb53753fddb7b9a003d1a3a018ff3a6eb9ae8f0, 0xbdbbbc758700e4bc80887ac9b8bb67c95032030c85f660e6ab1332b2fe1e8000110f593583e2ebda097796ef1d61c0392e15e4030738195fd8cd925f75eb98ccde252e0c7d8ee2361ec373d1aa000bfb1987d337a83b0a18, 0xecbd988cf1ded3dbceedad10add5003ec7fc6fc3d00023cc2af0e205be1c00000cbdb8bb778251cfbc8118420239780c91e615787102df032000065edc5c08c12ef21cfbbc0c8eb0e01c9792e10f4c2ad5637bec6a80c800, 0x60c5df35e36c504e7118ac5c8c518e619bed88178afb5f59e73d2e8f699d89c8001d6c8b006365c85fc005fec68b84758000221c30b8081a3ab771928629baaf0e20ca0f7c0a32259ec10bbe00c46b9594625550383b0f4d, 0x1a2bd356e00524c25ef939dd5af094031c68bff1292963fa003d0005e8bc6f49390000440c80c0f45ff70139cd38d0562ff5c38671b5f45e3d397be1fc558958a32863ec772867a74ded32ae765d01e80017fdc0065912cf, 0x5e8c2c80135c1784d67b0466388d9431a6398973d18e18beab85f6511ad67502181440cf90b9d6bc798ff9fd8301e80066b019886f1636601cab1a600bed7c1826efdc0bc57d467159864948000220303d6efc178330b808, 0x5666a800600c6cb94948000220303d00501f8ff1f61eddebf980e34c6c40192307be341f12e2a650c7d8eb14c82ba32aa0f61b7d07b1160f40000880c0f578b10e51f1ac9335929d9e39d7f495be6347006205edb8f952f3, 0xeb3cd9a47397cba1ce391bea71112df18d59ca122b6c6f2374fd07ea12ff0ed87e001c003f07e000bff11af1d40a7faa196138d222b7350789a535c5d8e829b8c8548f2dfa474d543b399362ab6f0980e9c4530a90279d00, 0x60d96992765ecc048521f1f55da4ce74dec60d38eb46ed5a91c1b75edbdcc9176bed8157b834bd1dc7f47b8116c326732606e3590b8a3b92550c9f9aa000bff11af1355d97b306b958ad0091f1762ed5ddbc16f6415a53e3, 0x57625d088a0000c92fb2fa5fec1b11b1ccf4c2b2d2f10fc6ab5029fec28601235f0079644e105f55c2fb5f21e3bc6819c5d14da3f94b5eeb071dceb8248a1a0081ff3f4d334c8536eb0485b1b73b625c502115661f80030a, 0x69c75a376ad48e0dba9fe3bbdb7b6055400181ff34b703514d098321498298bd187e6cc9602e97a0b8002ffd41d850c0246be00f2c905f55c2fb5f21e3bc6819c5dd1fca5af75873ae09228680207fda66990a6dd45b1b7, 0x5c1835075432cd222b7350789a535c5d8e87823cb7e9aa87555abb6f13cce982e000bffb2f66958415a53b5776f05f2f59691ce5bdf1810a46e2225b490db06e8600019697fe23141d97b30123e3eabb499ce9bd8c3b885, 0x1c314c3f0005e5ab711b28c4aaa070761e9bd97b3119e3bda7b79ddb5a215baa007d8ff8df8600000443d661615943105e104d8c1924c3cd40671b1295fec0572af1c6991afb3065f6beb41e28c479919431cf699e97507e, 0x5c8bcaff3060c01fb12b285dd95417000649801795fe60cb9068ee3c2eaa070761e9bd8fb2f665522938eb46ed5da4ff76f3bbdb7b9f6bb5a215c1b75697a3b47f704002d864a0c7d8dc6aa9ca20c5c45735d0fc3b03f000, 0xe3ad1bb56a4706dd4ff76dee7db02aa00397dc9a5e8ee3ee05f60b647075486d557881c09f92796c1c0007440e01c00021242db5efe070000bb577e7a0c00003d0260238c330b249879a9855e1c4194017070c2e347006e3, 0x5e4e997b860c4a314386a0ec28615b875048d7c01e5920beab85f6be43c778d0338ba23747b60e52d7bac39d0d07fce934c6eb0105b232546620891a8e791d9a7f830e00017a2f2ecbd9954863149eabb499ce9bd8c37834, 0xbe6347006205edb8f952f25e8c2c9ae130e01fb12b280c188d8688d000bc86818e18a417d570becad675021856e09001e59e340cfb5f21e3b17644b9d705a3daf75802014cb2068699a65c18b64646dd51c7612e91c3f000, 0xbc594578e198ce340ec8f611a00333e61cbd9919707a0000440607ac619a81366164930c175e2ca22371b2ffe55802fb6e05e2be8566198ce340ec8f605c0000601105d94710de20f409b1866164930f356cf1cebfa4ae17, 0x1485dc5661918a0000880cc68a4b1b66b05c0641367b5c9802fb6e0668be85607acc823583628c46c30502eac322904680019c511789051481ae56763e3bdabb5f6cd1f39ab928a148003b8e881480033ce7a64028000011, 0x200c27c962a2e05058a6550e40001701103203046affc6ca49920cedde2917087211a000062ffc6ca4b24019be63aeff45ac197be679942720c75e0ce0000b80880cc68a4b1b08d18a5ff0060c86420446800cd606777ee0, 0x22464094aea9bd9e18b325ca831400656ca6c9494800b54cc777ae1619bd4b40d062188c5078922400012ef2de6338c86f61d60037aef719c0036b8ac11a000170110320304680501f8ff0f630dde2931a072600e8d79636, 0xe6dd8e81fe3e7028180005e42f7b2f6634ab6bd5769339d8c1a346ed5a91c1f6ded8155a5e8e7022d918262a962f4006ef05c064526e011b8657907204bbcb7980c1cfb3e4a811df730efb3341f8cc6d530a1d7be862e63, 0xe40b808819019bbc12ee01ce2937908dc32bc9708c5524c9184e378b57def06636681883d19bc4a5c18fb1dc479e987862000064526e011b8677780c17a122563b57771cfac8300c4003b20300600034a7005fc0c0310a5, 0xc000141707a5c99ec39ee30337cd9761310389595b285db9e452af714a00321e235fcc1b108a5000343c7dea10200006011010344946ea7bea4b00073dc6067064325a8bd040e23bd58c59478fc4a1e8002f25e783039800, 0x8e8df90657226a5100035bab64d4002fe03203075f6154eb0012105e3a740f99121d6001adcff2240017f019019d948cc73f55d37b1f1ded5dafb668f4195ca1e0eb000cad9465518a000310110181c8040d1251ba9efa92, 0x2120018a765eccaa4094ac212415a53b176aeede0be57c7d65a43e4e72def8c687b5a46fa9c444b6921b66ac7268c504c1f28808010000ee3678a2000032030759448e72b1dabbbeb20c0758001d6bf80c80cea865953ac0, 0x2e20034af08d503ff906a56efcaf52171001a57846a870bd2c9e0ff2e00018a6ad041a83aa1960ead21a2456e6a9a535c5d8e864c021e014dc642a6929aa426477124d8a8cdf90a5a4a04b41460400016ebd32d00016ec00, 0x4301d4ae8246bf96482faae17daf90f1d0671745368f6bc7cdcea453a462a360aa2e0001b095d2ba000b8695e11a807f97143ed5b876a268a574ae800d34574ae800698480be95d690dec662976e257400170d2bc2394971, 0x5258003d67b5c82957a5e2628c1862e251d6082eb8200003ad7200c5e97898a0c5c4a04439ead041334b8765eccaa4097aaed3d34ce5ade3a0d0ff1dd706dd659f704006fccf3ec2e210410000ee371cb880062806406761, 0x6578958ae5105de93b0f4dec7d97b31a08e7c75a376aed27fbb79d1edbdcfb5f6c0dfa91c1b75d1da3d001cb1e75c9fb7a2362d7480bb308216e9a4b330a1880038bf4a0b80000c0220b839062c2e014040d1dc64a3753df, 0xde40943900004003c3961d5bcb50390006479ac07820018c1af10e71a380371b415e8bcf188621f10ef79ef50e40000c80c1cf7cd975e25e6bd309e215ec18bc7e255dabbc3065761a1880000cbc4bcf10ecf92a3ac0ce26, 0x55f4f91f783846058b8000ee26448b80043da83b0a18580091af803cb2417d570bed7c878ef1a06717747f296bdd61ceb820d0040ffb4cd3214dba8b64a06dc4b0972e89705280022f7826787a0000803962fbdcb5170805, 0x1808317dee5e41e9d184200a094e28191481cb1ab2499f8a98063f43c297b2f6634b1cfd5769339d37b188e069c75a376ad48e0dbaf6d245dafb60554007a1a5e8ed33a3dc0c1416d5c9181b12e0720ccd262e0003b3117, 0x148bc9ce3c92d7a83b0996eb43a1a41718ad1763a0a6e32150dec7991d355362308406151f3b084a67423d2308e003a21972e200006020c5f7b97907a74610839019c44c94b8636becc019a2f8c7f9e199aeacf25c000006, 0x3a4b474000dc02340c8a4bdc03317ba3629795796a0ea865bad2c04d6d21a216b8adcd41e45d8e829b8c854d251e5bf00491d3550ed72e249b1bc2d24607da102a430a4f83d8e828c3a0002dd78c3a000314084014129c5, 0xee1389a5e8ed33a3dc09813322dab9152a4c4b51f241522a169112d001dc6dc12d0017b80662f746c500c8a41d1d97b31a50251ce56105694ec5dabbb782f95f1f597c9ce5bdf18d0e46fa9c444b6db3562454b8a9620203, 0x1d04b750761431d69600246be417d570be43c74198a6e52d7bac1f373a7fce497d7da4fc86bc51d0001adced2fa0037008d0322918a5e5019d97b31a5025eabb499ce9bd8c1a71d68ddab523836ea7f8eef6d245dafb6055, 0x4a714396355e58dafb3005f18ff31847c0c3a3ca72dec2673a6f632e3d97b31a50251cc1a71d68dda842b836eba90ff1ddeda48bb5f6c40138a06e99d1e604cc9b131749823800dc02340c8a4bdc03317ba362979579669, 0xd33a3e0a1813335c8d8d261d00000c805148c92d56e011a1cb1aaf201887b1fb5a2b7e4b12b1f63a83c24765ecc696562b45b4d29dabbb7cbcdb9cc44e50de4e49fd9de12000020bdc03317ba30840177008d0322918a5e5, 0xeb4b001235f20beab85f21e3a0cc537296bdd60f9b9d3fe724bebed27e435e28e8000082f700cc5ee8d8a01908401452072c6bd97b31a50251cfd5769339d37b188e069c75a376ad48e0dba9fe3bbdb49176bed8800f44e2, 0x82f700cc5ee8c0caf2084014128a438a1e8b804709011c0014162c12000020bdc03317ba36280642100514811d924cf8b598c240e8738f27b0847000082f762f01933dd184200bb8046819148c52f2af21d1a83b0a18, 0x1cf8f71b301090000100190181c82380f6478d97fe1d60cd06f1621c017daf82f1603bbf703345f8bead508d14186575640c86c94238000e40800c80ccd38bef76eb08fbbc1361700a347756ad5ffb971b6bc99e0c4ca047, 0xbc40983930659f8742400004011db4848c00bcb178c75a98d83900004011db480cdde095795f6be012007ef238b98317e36746c017c30ac7f93ef0e20666c58ac2fb22d88974679cf0ba824000dde08023b6901810970e21, 0x62812031000c557a79d048000030105f2c67a10040d100b8039d2f4c6d8c7050ebdc611c313166298971332b08e0007c43bde7bd42380001808023b6909182af75de60d78978af4c000800002008eda40604800b80179af2, 0x762ed5ddbc17c7d679cb7bd0fd4e2223ad58915c987200185f5680c0418cc0c83b062c973fe26b14c041d80000b7f823b2204c030105f2c67a1182d355257cc0cf3a5e962b12e0a656c6d77b2ecf39e17bb0dc8795f2b2fe, 0xc14b9f1063d616bfc6d625636c7b3c0e80017cb19f8d18e00006020be58cf425fe08ec14315e900ac8813535524c505060ac40b9c50000629af00280c0418cc0c83b1d73371332bc4a1ca3ac9a1400018a4cdecd2b0091a0, 0x697a3b47c07d323e6b91b13ecd7480bb808b4e11ec43a680f82380001808319819935d97b3473958415a53b5776f05f2f59691ce5bdf180ee46e2225b474db21ca5c22c00006020be58cf425fe08ec14315e96457cc028c7, 0xc478959404700020712b2b65190c31000bfc01406020c677c80ce8408ea499130504d4d4315e9d782807428f0763ae3ae266578948b24becbd9a39faaed2673a6f630ee0d38eb46ed5a91c1b753fc747b6f73ed7db100722, 0x478d031011d0803d78de1c7ac071b305c4b62b152d1140001796625246e031000018082f9047dc0bc446e1908e00006020c677c80ce1700a02068dfed8411c08e62524b3f0073a5e98db18ee35fc18af0e0b6299458207e, 0x1808023c490478d007eef0c40445c5f25e78cefb177666bf33412d0002800602008f12411e3401fbbc3101117191b5bdf25e60671b792c4b62b151a65a23ac000e8dbfb6b6e0e8001b5f6c8e8000030105f2c67bbc23c49, 0xbe58cf42646dc023578af3032438740eb22c92fb2f6634b1cfd5769339d37b1877069c75a376ad48e0dba9fe391db7b9f6bed8155001d4697a3b47b8180e2dab91b13ecd748092d1f2ee043045a708f4c415222e24850000, 0x80e2d87cd723627d9ae90177021822d3847a620a94fa124020000a00103440602008f1271a6eb251ba86880001808023c49c677cb77823c6803c31011d082e05016fc6c4b4500001400301004789208f1a00fdde188088b8, 0xc4ac6e24e3dc86cac1d80001808319b01be411d798a0c0002002c490320474262fc7ac8982826a6b7a48b6bc1c492c1df65ecd1ccd07aaed2673a6f630ee0d38eb46ed5a91c1b753fc747b6f73ed7db02aa00697a3b47b81, 0x674c8d49305be4ca8242e7f0c0300000c032082f963308ebcc5061700b7cf006ad1a2a499101101009b420b82df7a712ebc6360ed73afe8b40c58f67e0100006880c0417c823af314180149008c66047420056440985c16f, 0xd6e293151eeb54c58b7908bed78b0caf301800004640c74c07c947c6758771780c032caa192ed32b7dafbe785882f98700c0000231d47c6758740ce2a62ac5af1657280bbefb9950320000463a8f8ce9ac7860320000447c, 0xed8b6b52383697a382a8b67029893056d04c003a21790400000463a603e4a3e33ac3a0319e33d41e0671502d238d622d5f732abcf0830dcad95d8a00c000c558b6570320000463a603e4a3e33ac5e03f0ee46cfc0337782d, 0xe3ad1bb57693fddbfb6f73ed7db037ea4706dd5a5e8ed1e800e5f221e75c9fb7a2d326c5aefac2028f5d9d34082080000085e71f2d545ac8589416f8ff0d842f5b1a05de93b0f4dec6083b2f663e3c75a376acd1da7b7f6d, 0xbecbcd8ae51c85e481302003395974de805de93b0f4dec7d97b3473e3ad1bb57693fddbfb6f730df711bae8e40072c79fa2766d74808260000219d62562d78982c7cb557d979b15ca2c6b0102ef49d87a6f63041d97b3473, 0x397c88798c9ae4fdbd16996e26c41db5df56405d9841a688391dc7df584d1513cd22e4fc1d80020840daf1fe6bba99c18c91980eda66a0e11a574b6976ecd1b4f13d6e20ec000b6172dfc1d800010ceb12b16bc4c163e5aa, 0x603e480662562ac5982de22817ded52fdbecbcf0c90804d9f8f76b70777a2f5f8f0180000433a62d78979c7c1c8c5728e5c05de93b0f4dec7d97b3473e3ad1bb57693fddbfb6f73ed7db037f72d48e0dbae8ee3fa3fb8200, 0x2321792674c5af13058f96a8105f6032099748200000219d316bc4bcd8ae518f995bc35e805de93b0f4dec7d97b3473e3ad1bb57693fddbfb6f730df711bae8e40072c79fa2766d74808260000231d47c67587717e46, 0xccf9e8dd0410000200663a8f8ceb0ee2f62ac5982de2ca2081a0df6668cce4edaa61c2bc131ba5e006410000c879e7c48260000219d61d62ac5b28de2c5ec140663a8f991bc96430402917a0af32b7d999c9d61d9e7c4820, 0xcc2ce4fbb2259e69d272de402c5031a44e2b8ebddacd23a6a0eb11008e32025b971e6218b378d5e924a6d8a00ef0cc57800e888a450000002ce4012cfc74b79820b2bf18959a8fd65995c43000ee3764238000111f17d2fc, 0xccec6b3d6795e02e400001668ce81502d004c11d32b948d99ca92fa681897cb358c0e2e40002aec3d97b1b46edbdab47766e9bc77b7b83193da7b8371d49db02ab81ee7c7f99b4b16cdd7b5e8f3fc0b70bed7004007cb840, 0x2ce94911c5e97d99a2c42b3d87b374de3bdbf52763ed5db3b2f69706155c0b46edba39a58b605b85c010b962ac43426671f8b3f11e2b6355a33caf0cf5a457e64219800000b346745648e002173a107e6255febf17d623, 0xed8155c0b4b16cdd7b9f1f3fc0b70b8020022bd9d11c2b2b11491665e97d866651606c52668123bb98b132cf34e93995af0baf8957e1d40eebeb3d4b36346e861a99c818eaa189b1fe29dee8d12ea2bc000e18a8344000af, 0x6e24f7b9f1fe67a65baa00d49daf47b60ed80b70bed7004c0d8a4cd0247758b6266578957f9d40ef8ea59c07ae430cd89f67b3eb1ae93315c84880c8019800015761ecbd8da376ded5a3bb374de3bdbdc18c9ed3dc1b8ea4, 0xbaee03280006a62c1a800698da032ea00abc234ae96d1ba5dc237cd120d78eb75d48801123471c7c79a336b2b8649a5b814b59bf3925806a00000b3a2b3d87b2f69132047a6f1d3fddcbb1b46edbdab47766edee0c64f70, 0x5e9a93b6055703db78ff33d33a39a58b6ed7a3f1d5721737d9918f9f58ee11e0798862e400001674471782c42b32745c9bacae2e400761e9bc77b1f6aed9d9bb7ea4f56dd4ea76568ddb7b9f1fe67a64ff1a023feb27d0ae, 0xee7c7f99f6dd1cd2c5b3833fc0b70bed7004bfcea07780e6c4fb35d2020d432e3a17238b130b9000007b0f4de3a7fbb1f6aecad1bb98afecddbdbaf691320450033a2b2750012ff0ef01cfb35d202e0cd882a5bcb106611c, 0x2ce9620cc238bd3b0f65ed2267b374de3bdbf52763ed5db1c1855702d1bb6e8e6962dbb5e8f05a2e712b2bc4c18d2228f8879bf038b12a4ecc6a8b90000059d2c42b3d87b2f6915e26408f66e9bc77b7b75401d8da376a, 0xed5db1c1855703daf47b46edad2cff02dc2fb5d9d11c2b2b117a0cc172c5582df693a69d271b8c0fe3eb96265e195cdd1d13413e8f2fab896320688b9001dabb2b46edba382e8799f4ecceb0d5966344000af0040a808ade, 0xe44751a5e8ed1fa66038b6ae46c7d5fac22e8f52509257b5904900001187717b3a041895a080cc751f0078a432b7a48e0e2c4cbc020df652526d258b9ecbea8208000040a8578115bdd87b2f69002267b374de3bdbf52763, 0x8e72b082b4a76aeede0be5eb2d239cb7be301dc8dc444b68e9b64394b8080000086758bf0ee256831f2d55f66477c94945acef7dcca8e401e92fb2f668e69efd5769339d37b1877069c75a376ad48e0dba9c8edbdafb6200, 0xdaf7ec100000118eb0ee2f6751f00602065789b21b3c67a064208a46b18aaf4b410180000433c67a0658dc5ab557d9a0aebc540b58a786c2195f3b30d0820000463a8f8ceb1780fc3a08312b410836aafb29212526bb2f66]
private def sub_c_0_8 : List Nat := [0x976b2d3b820001d11b0b5bf46104001228ba03ef7005ddfd6935e2f892c9af0af204bbcb5be47040b8fbbe39c8ac5d755e0cfc7dcf7187308420f399dbf748cd402000003ef7005ddfd69796720144f8c349322661088111, 0xbdd8bf30321892c98165e1630bcb23cac8adcd41e269d409accb75a01220253f19690d11cec5dd251e5bf004a041526aa1d49923b8926c6f0b491802029ab18c313eae6b8fbbe4562f783151f70da61f1f1c6558104c1a0a, 0x49f8ab1cb0009800007deec5f98190c4900a0b0016ef1dc08082f54b0fd97b33b1776b34451a5eb3cd9a53e37c9ce49b1e47cba1fa9c444b7ab3942596f2130e4a0345e692630274271201000000401412ef2c45bbc7700f, 0x6dd050cc9a9a481300000501ea259082c04bbc808deeddebcb17802674417d570becb29dacea043000f2c824eb40278d033ed7c862ef1d912e75c168f6bdd612c8100a6325a669981dc985b1b745e1b4ba097bf0cd6fb78b, 0xc44c9af0b185e57831504c66ac031f777c8aab189aea2d99e0e70a37f61300000501ea259082c0237bb77b3a098673b0f65ecdd8fa6acd114697b4b46ed5c741a099edbdafb61fe3e9a91c1b75d1da3c350c9400930e4181, 0x1ddeabb2ca74319641275aed71778ee8f4b30391784c62ab042600001f98190805041eabb2824e3a863b5e8fcb3174016ef1dd7bb17c4994e0b3ad25981c8befc70b6b3c6819b82193c99cef216bc724ffb60913a8012ef2, 0xcc0c8416449040130ce761ecbd9bb1f4d59a228d2f6968ddab8e834edbdafb61fe3e9a91c1b75d1da3c35770192801261c8302db8ccd241246a424c14040003b8dc01240001000fbdd8bf30321892014166ef5e4094e2802, 0x3180340000504a71408e3060240377c1166283fc486a00008008e3ec60014129c5672132c5fb260e1300000200bbbc77025de588810011c7c71718339200c07bb80fbc37c58bde08f1e736b84c00000802eef1dc03f17dee, 0x998fd80e2a501d87b2f6938a217b1f6a68ddb7476302003ffcd7663380d1c18c96dcdd50074de3bdaf47ea43fddb3b9e22dde3b835af15d0502735f201ac5cf02a26327972a86abecbc9f61ca332d74763a109617a9311d, 0xd42480000504bbc8010200238fb1fb01f358a37762a01f7858bba3c33bb76b8acdd3b877284c00008008e3e00a0977900201e1331fb01f358ab146ee01b7858bba3c33bb76b8acdd3b877280d0000800880504bbc80163e, 0x6911763cb7e9aa875bc09264cce480301559ddf22814bc37c58bb0a012106f0478306821792a3395b5d65c164ee9c0ec1e3996034000200238f80100504bbcb111c5ddf8fd80f9ac54a00262f15d0502f92a862ec66fb655, 0xe9d7cabb3176337db2a86a01a000068200238fb1800200a0977962238bbbc7700f6724000a301bc37c7bbb17bc11e3cf6d712400010011c7d8c00100504bbcb1164738bbbc7700601e03656456e6a0f134ea04d665840719, 0x400001019cec3d97b37635527c7b4b46ed40d3b6f6cd48e0da5e8e0aa2d9c0a384c157410000f55c2fb28766b3a810c09c067c85ceb5e3fe748fd40b0400000280204bbcb110200238f806892c7e13180af15d0503cd62a, 0xd1f8b52f4500d4000264ac8ac6596c17c100dfb16a5eadc13000105ea961fb2c5b137d64fd9f883a1300014062ec5b27811ca010006afe602b9f11628c19d3af92e1986c858cde7cc2ba167e55be8ca198af7bec83d54020, 0x5e8bb2fb78c662bd73307600050184d8b6420458bb16cab88f292cf632ba14f2e1c18bd2fb310662c4b08e660981a80004c0d4417d5765048b60be71d3f67e03b04c000d6e8a876000133b0f65ec7d362d89bed5c77b5f6c, 0x5b7da5a376a069db7b66a4706d2f4705516ce051c55542b686d9a6e146000a0309b160458b62840c24afb2f45e58304d800642c4198b12cf4c658e676cccbd449000b165018b317c9eca008e61ca0c68fae2840c4797560c, 0x624c404967ac44c6449000280c598be4f02208319b21cc2c26c5e500800343b09b1477d9883121259eb113190ec0016794061362c08b165e983170de7be8b7d98af7c459218cae8cf59e59fe821c0673b0f65ecdd8d54aa2, 0x80034a031662f93c08e500418cd84b21b17984350765feb944ddf6634bed98e66040000a031662f93c08820c66c8730b09b179402000d0ec24afb2f45518303b000650c858b3106622498d789ccdbbf08af5c5090c49000, 0xc518c990df2c67a1008d84c40c5c030c40d4417aa765ecced5e088a340145f2739695d65a437bd0e46fa992b88896df2885d59c611bb6c48f0c00c076812b290b851000178a6be87c45a83b000ee2144288009589ac35000, 0x36eaed55d5412e8451f05e000103146d7d5b8c990e33c40c5c28ab4d41d50b5996012e75a43448adcd41e45d8e8010c98330e81534937e9ab2390ea4ce249b15db785a41d8ef85e29ace0851429e61440035bf521d800040, 0xafe6a0490003aa68e6857d4e6248003fe8067543b000442178ce761ecbd9ba688aed3c741a0850ee745baa007fd00cea85e00088482faae17d95acea043196412009e340cfb5f218bbc75c168feb014c64a37698dc3930b6, 0x1928dda6370e4c2d8dbabb12e91e3b8c39325a9eb49c0862ba5847006e44e2b85e000673b0f65ecdd8fa688aed2d1bb571d068217b6f6c3fc747523836ead2f477720aa325003816dc0e03b01a0742483b000125331384d0, 0xbbac8719df262e01806e84bce044bf3a35d9989886280a2178dc31ac239e97b051000c8719b17be5a10bf011cc417ac23080ec417d570beca1d1acea043057401e59049c6819f6be431778ec8973ae0b47b5eeb079008053, 0x1a008000321c67126f38d062ac3af7651cf184167b336319a3112f60bc003106326117d988df06438cd8b84001a1446831561d8f6f46515ff12593b33c20b3f342f6c44c633cb3c4e814400617dafab7196206117daf8040, 0xea85accb2a7144d222b7350789ae2ec7432622f8c8546fd3564721d4189b151a626f1130e518849505a982bd124003366696421d800321be40b17a5e90bc0002000d0418cb1032162ec22f902c5e97c2fb3110a217b1ee23, 0xed4e0dba9fe3cbdb4917704013f34c9cc36d00e7e8431240018cafed41d850c35fcb3d55538a220bc2c1276be43c6819c5d117c7747b5eeb0e75269d03fed30fec4d16d061199e2aa86695e89b000c657f2f2be81d9446a0, 0x136003b20780f000317876f6401b0bde9d5b0f8842e45e5b1715625be9b1976aee663b233feb4d95b2f676d0da7b50492f5dad94f3b30d124001795f4cf2c35dce53dac2484df65ecca888cadaf55da4ce74dec60d38eb46, 0xd1d00c7f90a3a6f55ae93b1e0f75d70901200004dea0ea85accb3488adcd41e26badf1763a1936fd3550e8966f09a851800ecbd9a5634a20aec5dabbb782f95f1f59691ce5bdf18d0e1e04711bea71112db6cd589361aa39, 0x14624350761430d7c01e59eaa41785824ed7c878d0338bbc7747f296bdd61ceb8249a1a0081ff372d334cb7516c6dd5589612f5511c89000028d80e2f0edd97b37aaed2673a6f63ade1e047034e3ad1bb53753fddb7b9a00, 0x450330002e560c5604dea0ea85accb083eb515a2ec74327c642a37e9ab23a7326c8409184d800662bef330c4000100101390bc31f197b228003711b06c5e04730e0c124b7f0e622c55919742e5cfc242fb3315f79e048000, 0x706dd7b6f73245dafb6055400d2f4771fd1ee06018b69cc9188553e7aa4fcb6c8d13600350761430d7c01e59eaaa7c82f0b049daf90f1a0671778ee8fe52d7bac39d704934340103fe6e5a66996ea2d8dbaab12d5084bd54, 0xec00350761430d7c01e59eaa41785824ed7c878d0338bbc7747f296bdd61ceb8249a1a0081ff372d334cb7516c6dd5589612f5511c8cc000c1851ae55bf9184d8ccecbd98737aaed2673a6f63ade1e047034e3ad1bb56a4, 0x1a1db17811b08ca330e0cc4ac0572de95bf8a3230c4bec28c4de50199d97b37aaed2673a6f63ade1e047034e3ad1bb56a4706dd4ff76dee7db3b8200d1d00c7f8c9306678851d36e2f55ae96e25c3c1d74550963ca97c62, 0xc5447b0beaddae01a1f6c5d8db20845e9c4b8c967b06cc3e76f3d8abeabaf3faf7ca5ad365678d96bd7676d6da1b5369890000100101390bc31f191400ecc1b0ee2802247b0679d0ec000480400404e42f0c7c65ec8a0006, 0xcc582d67df45f2bdc2f78b62f8c4686eebcfbb473ee1dd3b943b000c5587f12ae06637a47eaefcf41780004001a0802f63228031c9c8765ff8ab1291ebd2bb84866002383170f9d5db7d1d32f761f94f3d31904000006aff, 0x556de27c1e71200029ae2f5fcb82f4f9d5c8bcf12df4650bb721b18ca6c342f6765ec1780002002382c3b5f16438cef904001be2e618d0c478a17f2e00a379d79851000082f8b21c677caf084001abfe24e0ac320476b8ac, 0xf55da4ce763068d1bb56a4707db7b6055697a39c08b648c982b209b000243b2f66958229a510576aeede0be5eb2d239cb7be301dc8dc444b68e9b643549e240006a0ea85accb00969115b9a83c4d71763a1933a8dfa6aa1d, 0x69c75a376a6ea7fbb6f734007538fc033c44416abd51861b0006a0ec2861aff55139c2f908330d821394b5eeb0e74b29ff3f44360906c00026f50761430d7faa883139c2f908336bce74ff9de3f50484d800ecbd995c9f1, 0x68ddab523836ebdb7b9922ed7db02aa003a8d2f8fe99d1ee0601a4c19e6a4883d52c3cee418361460029ae2f6438cd80b18c86ca39d011cc57cb0cdf4dae421989eebed9fc4809bca21b3b2f661147c7d5769339d37b1877, 0x147a83b0a186be00f2cf55013d6882f0b04857fb5f21e340ce2ef1dca3a3db07296bdd61ceb823c8210340103fe6e4e4b4cd32fb5ba8b64746dc87aab12ef16aa1272ec93e620a3001d97b308af55da4ce74dec61dc1a71d, 0x6038abc5b1762b7db2bb0e622bab3c06c0001d8105f16438cef95e108001806e2f02398b058510bd88b1462ac8cc639d301c877a75bae90d9bad756e9d01b94f76e12103a051890becbe97e67a0bc00190f3ac5e04731633, 0x5c9895942edc8794d8c0200001783b020be2c86f0840c458a18c06c091e2d8b85162b82af46515e40a6fb30e666c473ce785d412000646d6e1b305619022423311eecff9f98d06c0017cb112e9ddf8a319de15e418808e3d, 0x64cc0890e91ebbc2fd5359e81a5845ca7e33c238ee9fd41c6f8d6976fa40f50e86eb1a29a668f4ba936250510000201032c038bb730e576081200000d080082f8b21be58cc3b05e090bf97063d0221473160ba6b7a7ceb04, 0x678cab20201cc221bdd8515a19fa56456e6a9a75019656fdfc404a7e32d222e9936fc7de6aa447a89b0b017b3108b528d398461602400001008180e2a05b85cc69235cf8959600fcae9d582222647987de2340a217800137, 0x5db7d988b0ecf0178000080198f580820c7587712e2a05a48d73848642c0afc27866abf7092ee0a2cf175e79cad8418684800002016e4053a144000080198f580e2a05b85f6b9235ce08312b2cce58eb0ee2f9906342405e, 0x8ad1763a193e32dfa6aa4c5462dc054c54069c15e0860000219082cc2fb5fb288a958415dabbbeb2d239c9e4b5b71095bf520cf1de616a0ec00004020bc394173dec0afef436000010c158a8206580659e32ac810cb28318, 0x147d94457aaed3d37b1dadb89c77b5465ed7db053e8f5342180000862cc56f6321013d850c0246bf96482faae17daf90f1d067a3daf1e473ae08341ff6eaa8c5b978330e01592871460000432105985f6b876013d50cb16b, 0xc5f874243050198f580820c74c842f642630c980c886beccd451df8634b9f3460a666baa1905e0000201033561d7e33c2e762378451800c5f87582b1662b8f4360865cebcf0508600002190b1662b972f62f2c140b30b886, 0x29af68430000afef4330000117c58082001feed684ac8adcd534ea032c2025388be32e31a43448ba64e811f72441526abd491dc49361e535ad545ab541f43c5d483d0cc21a9598314082211fb707a00127188cda21800008, 0x7c7d65a43e4e72def8c687b5a46fa9c444b6975b66ac5188c509c2814009c43000ee36c450000010bc8106a0ea86593596befed21a2456e6a0f22ec743267de53f190a9a49bf0049aaf524721de249b1519106f0b48f61ca, 0x4623720a80c000b75db8a00000218b315cb8083b2f6659a69fd5769339d37b1dc4069c75a376a706dd4ff1f4eda48bb811dd1da64d49d51e611c6304972e124000085e57c410086ecbd9966cac34e415a53b176aeede0be5, 0x199cb1e8206021218ab1660a17af8f8d6ce0f4a75f866b7d8362f20cd98443049d41d850c0246be00f2cf7f20beab85f6be43c778d0338bb29f47f296bdd61ceb820d0964081ff699a6429a966ea2d8db8aed4ca8c4b8a0, 0x8643432cc5d6be0cd9c820c8cc0712e2a1f8ca19582d238b12fb640cfd85c18af34657dd51aed5de4235ef8641fad35fc82616b632b30461b9882408b49a8721304902c1200038eb341240038ea9412000008c8d8bf0ee3a, 0x5e617800008cb3175af83301e0319c82002234219048093895a0a3a5577d99a3315f56a97e66704cc10bf3061097c89caf06289173d18a37606b2017c0bc42d0d848000e3aae05e0000219c820650caf2184900002006011, 0x178128489eb13e0fa09247422e83215f6668cc6d5310cceb10132f02f83a41f0000100b70bed7d859662e824e3a41401820628adcee2c935c460c589f50c0f86138f2d5229268aecc4e43bf86c0000208e62b5896aaf55f6, 0xae58945e0f50ded75f61df0900000400f018ce410011b09a83b0a182ba091af803cb2417d570bed7c878ef1a067a3db07296bdd61ceb820d0040ffb4cd3214dba8b636e32c4b848c5188c8e3280bcc515b9dcf201b0bf2c9, 0xc218958cb0d656bb424a0f01600004020c398a9a0df6bd36a85206c000023b2faaec7da9a376dd1c3ffa6f1ded7a3fb37693380d1baa00ed9dccff33904026808e28c464705785e6516a98a2440c77d8bf3b3887ca8399cb, 0xe672c37e25650cad76aef0939f907e56d68c3582610cc516cf2aa27f53a08d13f7a002c000080180441f048864343b2faae9bc77b1f6aed7a3fb6339041da44d02d15ec5122063bef6a8bf4436177d9820f6ae402da0e62, 0xdf896fbb28656bb577849cfc83f2b6b461ac13086628b69355142ca1a2d047ba207c0000400c67208008e4607dd97b37aaed2673a6f63069c75a376a6ea7fbb6f73401c7c240d08641b01691c15e02f0bdf7b54422fb341, 0x762f8f43bbbe73d4f56444eccf05bd80f0400fafb3341f96ab12ac4474beb33b043cc69cbf0e648ae4d4dce73316eedba8507c00004011864341daf59762f8f43bbbe73d4f56444eccf05bdf65694f959c8206821cd7a232, 0xd2faa35008cea8d4824348245cd70b6194006f936b74d25c2745b786aa4809e36f2bc14db6b7a5a41200069fd2faa350754688d209120037cdd3849266dda382993c7125782a34e0900000402dc2fb5f61339238341daf59, 0xc65fa083045726b8c5915cc4d99f124d2d5229e10503500891ac9009041a2e4b511e0f80008c0904970b848001ce74fea0d2faa34a848e43d61a670de98dc02969b1ca9985d34de8ed2753383e4dd5babb740900039ce9f, 0x4743743b84857c2b51dd5374814824000ed035029000ec4b1c2400001002e5676676bcdbb2b4a7caeef9cc44e50de7acbb17c7a1fa9eac4b64ac06339040d204d34320aad008d84c8c3403602d23985f616d72100f8ee314, 0xecd2b15a105694ed5ddbc17cbd65a47396f6d0f8c09a2364ae2225b6d80fb1462305a179946175087718a063d85b5c5e17e82062c8a9eb7c451824247a64376fb642668cc6d5310026b133382607c00311be5ecc03f12d09, 0x2d715b8cb3904065a2ec7432735465b1456e046c237e488f9d0bbad4e2152472533165f9420bc23804c296623cac725f17b57a1bc0000805b85d6cb1abeccd1886790a4001559d49e41200000801603c06339040046c2765, 0x5f4bf33d013000023aa16b8adc659c82032d1763a1939aa32d8a2b7023611bf2447ce85dd6a713162c4bf284178ca08e03ce6a875bc26cd40d138905491cd209100f3be123210130de149aae6216b1fdaa0fa02600004754, 0x1f8ca195df6cfcbbd2897b94c5542900001003c10341beccd17d6670900000400c6720801f00b32d177aa4568e864e6a8cb0a9239bf16be33a8007811b098a31185e650add8a2447ce85d29bad03a04f12c45e542744e5f6, 0x160000402dc2fb099c91c0a89ac100111f8ca195849bed9f96207354672d76aefd697df2b20f106c37082d86b86d4ed45f7600e42f0000100b70bec2672470680201971d1bf011b08add8a2447ce5f90bb0475a4b024625, 0xea86593596b690d122b7350791763a193245c642a37e9ab2390ea6c6f004c684320d80b48e617d85b5c840520bd89580b41556750a3848c4d7d98277f49cbc17d2fc2fd9e8421bbc805f2559c63c701433c2514ee69c90f2, 0x5df7d107b0d07c0000400c6720823e61c6040445e321be58ac62ae7c4b7a86b813000020063390178dd808131a18a08e2c4b55806fb2f30160000433904004712e2a1f8b12fb6010e604c00008018ce408e4601e02c1f6a0, 0x668cc57d2fcc8184fc4e7a5e0148000080160319c8208f9871810111798ed90e62be40f980ae6c4d7d98c3315f4bf3205f4f139e97603e0000200580c6720823e61c6040445e321cc57c8098d0c4a3f1958491fb7db2b073, 0xcf2c3407000010c8638afd5b002407105049c74f21fb20403800008018ce410011016c863e662c382f18103e0a404c68304c4a3f1958fdcac02c00008018ce40880b6439881047c1780f8bbe1c6058eef93015cd89afb318, 0x5a471625f7c03e19798bcc24c2cd80f619a41ddabbbecbd995a2b934bcdb9cb4a888f979437939277a7083e000021622e7c55d380980001002c0633904004590c7c02798b0e0bc1a0c0b129b01f8ca1958491fa14407796, 0xa961782f000d3455c2f000010a8afbc5becdd9482bb176aeede0faa7c7d65f27396f7a1cfdf538889435650d406600538529df1981112f2ac2d1e1852001dc6ca0520000200601167202d4900ec6e0807e328c479006862a, 0x32d159a4344e6b1763a08ba0a6f63cb7e008600831989ab8b616867a4e288a61b5a2019c002dd79619c00008befd97b31a554414ab7cac339d37b1f69e3ad1bb50343fddb7b9f6b6eb3a1a5e8ee3fa3f9118020c2db16c97, 0xc46b9c16df7b55807c36175e6bb05e108c2483f5a30bcacc1f3105ed41d6833905ea9d541235f71b9678588be3a0cfb5f218ba7edcee8f6c0d79268683fe726133fb40e0be6482f001c041782f000022fbad8d415bfb0a6b, 0x5e4bab0962305a3431505200002006339040cd017811016a4807637c8ccbb0e0bc05a4716230bc2f804842f35d588f3f0d0d698947e9b0cc43d8838cd34a1481f00001003008b39016a4807637c8d9fc1f625c84343a7628, 0x681dcff76dee6dd7472003a83fe01bb83ce3edae8130000200601167202d4902001d8dc09e010e77ded52fd05ecafc9642c38cec1684cc240380000805e0319c81101c02d49637027804398206680f829612dde0bc00008, 0xc7624009ea0013d850c105eaa091af803cb3c2fb5f21e3bc6819c5dd1fca5af75873ae08340103fed334c8536ea2d91d1b755625eaa24f01600004011672a4980e3764398848020ecbd98457aa339d37b1f69e3ad1bb509a, 0x6e372cf0b94fc778d033ed7c862e9e4912e75c168f6bdd60080532c81a12cb4cd32e0c5b1b755625e07a3933c429ed84693e37021969226038000080178eb0e3392b2030000080180459c820016a4807301c6ec863e662, 0x10c8719b3a01ace7396a001203bb0a6b2d665a2b735078d21a245d8e929f8c9f70a9a4a3cb7e91d3550ea4ce249b155b785a4104e98aa4111e965fb729a08897bc201c00004009d40c8719b3a01ace739105ea9d541235f, 0xc5ec8b3700eecbd996688a05e415d8bb5776f07d5759e72deda41e42571112da5d0ef018d11832150e5ec02725c52a5f1ae22921c1380001022bb2b21959d37b1f69e3ad1bb5077edbdafb668ed1e3e5263ab8702a817800, 0x41101dd5fb713212c6c432a3ab90286d7bf60bc00008115d9bb2b21c66ce806b39c7b8771790576aeede0faaeb3ce5bdb4844e7922225b4ba1de194065c860efb43966abec4a68383473017800010c8719b3a01ace71ee72, 0x3d8b48e994d8f41180000801791990e33672ceb1d00d04e0bc076d7c2f7ef77ae407c000040276438cd9d00d6739cb0ee2fecbd996688a05f2b0ce74dec7da78eb46ed40d03b9f4edbdafb63836eba3b47a004990e0c18aa, 0xe340cfb5f218bb225ceb82d1ed7bac0100a65912cb4cd33c994b0b636fa99558ae12e2811c8dc7b6118000086740359cea0ec29acb59968adcd41e3486891763a4a7e327dc2a6928f2df8023d491d3550e910e249b155b78, 0x33d550292bd51a178338006b77482f0006b774029000c5f87583182eef900258000118cca7339674a270ee3d01b7c572846eff98648c9860b7d99aafacd0118000086740359cea008c417aa755048d7c01b8dcb3c2e53f1d, 0x556de1691353a6821b18282649e9b37a70d932d5e9e14d40a00035bb521b000008632081606a0ec286082f55048d7c01e59e17daf90f1de340ce2ee8fe52d7bac1f373ae0926868020d334c8532c8e0c5b1b755625c89239, 0x789a5a40288bb1d38c884cfda002a4796fcca04e48e9aa876b926c556de09aa603a62a90444530a2b50745e0500000415900c081606a0ea865a2b7350789a4353486891763a719108e742a6928f2dfa474d543b5cb8926c, 0x8e7d9656105762ed5ddbe3eb2d239ce873e61dfa992b88896e056ac49a60c854357b821cb9bde08c0000403e0179182304b022ce651959c458a18366c0518fc14000010c18683196720819295900cb0350067ea865a2b735, 0x3fc7d3b6f6cd48e0dbaf72697a382aa0016ce060383809cfd8d29529be614270000100a3b280bc8c12c08b399478fc101598e788b1430608deaba6f63ed3c75a376a0efdb7b5f6cd1da3c7fd7275d0f0550460000218c820, 0x644c6afb2fb5f59e436000f1abc31386700002c236336738759d02809c1909d04e00002005846c66ce59d63d07d7c572e1d62c438140e601ab3544f66eca2f89ceef0d634d9166144fea8ce74dec7da78eb46ed40d03b899, 0x4e54187a3712700e6fc27866ac3c28e10c24bac058005e83b5cd47207280a900390000200602801656710e28c54c581f0000100f80582808d8cd9cb3a5138f406df15ca13bbbe27c45900168b20cebb03666144e05c14000, 0x180a01f33967536f17e1d0979c98b625c540b43231424785c9d6c2dae63750009ea8659a43444d65ae2b7358bb1d0021933ee489ceca7e322104138c0a86f7494d53aa614869a33bb23b8926c7c2d556914d2622d65f354, 0x1002c00e28c38cdc06d35ddf7a04194f8657830fe0b5cb8dc04ea06424e739e17dae01baa1966909acb5c56e6a0f22ec7432729f8c8546fd3564721d4989b05fa466f1314054414d49c10198042e62ceacc00180000400b, 0x38719b80da6b8a377de829f82d72e228658dd8c643272c86fc7855d79cf0bed700da8004883019d850c105eaa091aff0bed7c8653f1d067a3daf7583c8e74341fff36779ba9133d42fdf04122f05a84386920cf2006000, 0x2d44511dc8c0500000408aecdd9575b2162c4e70bed700c26fd567f339d37b1f69e3ad1bb5034b5a7fbb6f6bed8e0dbaf72697a3b47f70193c885b0ea534dc5cf0594585b8794a51500a014000dfc58c1400001002ef061f, 0x1b8a31100662d4d70fde0ddf85ef46d729f0cb05def5ca4e71b924642c62fc643f0a033b2f66114b34144ac20aec5dabbb782d29f1f59691ce5bdbe5d0e7903bdad237d4c95c444b7c61faeac6d860083259472f307f435, 0xddf8c990f30c517a0a7def8640304563d0736130bacdecdd95734ac20aec5dabbb782f8facb48e72def439e40ef6b7a9c44474fd7560fe300418cc25935c4524203e0000800681167382e9acc3f160e4000080160070e337, 0x1002c00e1cc440a3bbb3701b8a29ae1f019bbd80f65eccb370bde8c65b5ca788a8640fbd519ce9bd8fb4f1d68dda81a0773fc7d3b6f736ebc7d001d48069fc880c37aa0300000801787c00e1cc440a3bbb01bc0cdc06d35, 0x160000400162ac5b1483eca22e00882800002005801c518731164666ec9806828eee0318a81907c2e0148a9986044a2846602b9da14f45d0ba825cfbbf0030003325fb9e025800010037285df61130c23000ddf7a01f000, 0x37e12c00008115d9590faae9bd8fb4f1ded41ded6f6bed9a3d2629a87089425800010007275e0c3e0839573a0e71f00667b60dbbef380c0018df00fb20180000400b0038731400c0411f01461fbc0d0717e37023ec839e01, 0x12107b0a1820bd541235fe17daf90f1d067a3db07296bc791ce8683fedd5558bf2d85e0df84100002025809643d50cb4568bb1d0c9b7e9aa931558bf0820291284100002190f6511412e5610576bd65a41e40ef6b6033f5, 0xf644e6f7e49c6586f6b84154212d5f890d40027aa1966909ae2b7358bb1d0c99d494e1d0deb7e9aa225262ab35c62e9bcf835003000337ecc68166cac762ed5ddbc17c7d679cb7bd0fd4e2223ad58b292c84b0000219084b, 0xf5c1380000801802d9084b6751f011ddd09600004321c3a03005820c7abfb888f6c144e4165f8bbacbe6ee1061e12c0003e29e1040000800203317e1d01e8da1903e29e0300000800393af061f016046c200c66e0341cd35, 0x10c133684100c03d9d051c2f776f4c3e210b91796c5b158976332bd919ff5a069d9db4369ed40d91689cde2be4c1837800c21b5986e760d8003656cb0d2000118e760c14400008c3a1040600b0418f48f2febbb7a7dcaf2, 0x4ebcac5625c14bb98d939cac5cafc04e0000202080601e08028e17bbb7a756ed787c4223e2e4d8b62b12ec6ca6caf6467fd681a7676d0da7b536b45a27378af930610c0030e841c5e0300584b09cce837851d5b85c37800, 0x1002d9d797e2a0b70beadc5e03f0e8950bfd37b1f65ecc39b8eb46ed27fbb79dd132dd5001f78366bc460001f053f79ef50de0000462f01f8740600b0821bc4333ac7a1397f321e2215d916f819dbcc12e17bbb7a756cdd, 0x1011763c8049aa1b42681e7d6754c2bd484022d82cd103c0002a4a709b8e953c7a11e6782680071d7344780001002d9d797e2a0b70beadc3bd97b3119958ed5ddbc1694d239cb7b7ca2662225b4bb0e4220aa1bceb022000, 0x1d87b374de3bdbdba8010807dfcba003fdd97b1b46eda0b70bead005eed511e5c0e47570951c7446603bd921423c00762e5813400002002ce89182a5c2bc99cade5139cbcb82dc2fb5f616ad959cd62b6a04d665bad39d, 0x5bca259d79705b85f616ad079d87b2f66ec7d34d2b47ed2d1bb571d09a2641a76ded7db0ff71f11fa91c1b4bd1f3442a8b62dee060d89155a54a6f98509a0008e891312866a08910000b70bed723b2dceb016e78fac3c891, 0x3eedfa6aa1d0dade23d1d309a0000402dc0ecebcbe17d5a02c46044d40a9faa1966909acb5c568bb1d0c99f7e321526ac8e4d81b51847a03c6fc22000002ce89182a03dd84ce765ecc137b4a00068dd40f000004b8400b39, 0xa3937cd1859000047616ad1286fc83198a312114c9339755e933894000fd82c016f074f04a000023b5cb4b98312441c8133118d3f9e4c7122000c020598e2300062f01e02d13ea054fd50cb3484d65ae2b7350791763a193, 0x12260053bf68c81606acdf122002a0b4f0b0fd848800ec3d97b4801132047a6f1d3fddcbb1b46edad2fb57736c1d9bb7ea4ed8e0c2ab81070dd50068e193daf47f1f05b85f610021b0175568911902c44a18014efd82c858, 0xededd4008b90807dc57811ce5d97b48990547fbb976368ddb5a5f6aee6d835276c706155c0838401dc3b5e8fd1c0b70bed7c0eb342c91d3126a0880471902450b88c69efda6381608e000012de05b85f6b91d3126a0eb110, 0xec7d97b371d68ddabb4f6fedbdb3523836ead2c2a9f770211d1801e03c00008f66958673b2f69068dd5000010040b59d289132b7b0b923f2e11c47ead37eb8668c072de1dc8ce25b158e99618d90b95c23800ec3d9ba6f1d, 0xc5e03f0e81e31bddf13b2cc4a5e8580175c9eec0e057bf0c89766685f42f7096785ea05c000670800a816801f777e13c335c2407177777cee070000080161380633af2ebf816e17d5b8bc07e0708989d9662509a2542ff4d, 0x1002c2700c675e5d7f02dc3b8bc0bf1103c15c7b01cc0e05c000080160319d797e2abf807f110ae0702d58ac4b9598f01e0000200580c675e5d7f71105b85f568270c989713b2c0380000400b09c0319d7975fc48c16e17, 0xee7dafb6200e44d2f4768f80fa645b1b13ec0d5ae9010cac85267ac0380031780f017a83b0a1820bd541235f00796785f6be43c778d0338bba3f94b5eeb0e75c12370d0040ffb4cd3214dba8b636e32d55bdb12e9700e000, 0x7ca2683b91b88896d1d718872db12e01c0018bc07ea0ea8659a426b2d715b9a83c8bb1d0c99d46fd3550e8cb556de23d1f603c0000400b5fc0831780f039d97b37aaed2673a6f631340d03bf1d68ddab523836ea7f8e8f6d, 0x2b24717f01cc4a07995b04c4d90d81314637276fb2f2c0fe9017761e9bd8fb28638e7c77b576bed9a3d2257288605c0000cb1589595e56c86c519ee5703c00004020c5e03c0e01eecbd9a5610576aeede0b4aeb2d239cb7b]
private def sub_c_0_9 : List Nat := [0x9033712e07656a1313027000020acafe5240800f62699acaf28e256081233132103c000041595fc14410432604c5328b041ed98b03f90ec3d34d02a2e3a7f8e89e59f407800008c5e03f0e80c01613816e17dae1bc0b820, 0xbc4078000080411f328e5360db5af945a27209c000080a385f6bec20410c8acafe03c09f28b0362818b31626c0ecae3e6250e5a83aa77f69115b9a9d40e829884c053aa0780000803c5657f11c0a2a481043260998990cf5, 0x4f0c3f08040000bfa1966123deb99117706a0000600bc5f8740b81e6750c98204bcc20b80000886403c10051c2fab7616d787c42362ec6d9007aeede98f8b9179625656bb73feb40d3b3b686d3da809d8206ccc516983139, 0x200600bc5f8740bc3203cceb1eafe05c0b78ae1740394356ed7e223db03864c4ecb31282f01c0380000801603317e1d02e0799d63d5fd0c80782ec9bbee6eb0606a101795e904bbcc676f8df20b800008c144e4165f8, 0x6f0d5ca8ae0260000400c01cce408b21cc456405afe0938958135a6080b70bed7d8400809890d4002441f61431d541235fcb3c2fb5f21e3bc6819c5dd1ed7bac39d46e05c341ff6988edba8b655755009800716b77a4017, 0x4004409e375257d99a2faccec11378130000200600e67202cacafe0938956102dc2fb5f616ad23800810011642c0a3e6626b582182013beccc6fa0f619a41c82bb5776f07b32b4115d65a47396f606cf207788896d1d19e, 0xe6b1763a0043267509139de321d05338c2121534937e9aa754c290d3467764721de249b1559686aab48a812a16a05daa21325e9c2830f4504dc5018a72711c8098006c29d80b800010030073390165657f049c4ab080102d, 0x26030073390161271be25682146f482e0000223e0200000201001e00005c0d81b0000237c81b0000237c0170000200600e67202c168022b385d7f6add85b5c24e2558404cbf3036293343935ad41d50cb3486889acb5c56, 0x10c6424000010c8423800011b8422000bd379c3983700004c070110160fb26e1edf606c676f304a0d7ce83500004c1f00e02387805e4ddf606c676f304b7a57900c6720781017e05cbfb19b0605f8041a80001024817800, 0x4bbc97202308eb7ed55f6524bfb2a04803da8153f61431d6882f55048d7f2cf0bed7c8424f1de340ce2ee8f6bdd60e839d0961a0ffb4c84cdd45b2261975508904e3d66682c800010af4270000109342580001022c24800, 0x8eb7ed55f6524167b2f66232168d2faaed2673a6f630be0d38eb46ed4e0dba9feeda48bb82009d1a64cc9c00c500c2185900002021843001dc6de062000022b785f0000215105a0000380880c67388d946250260df7780b, 0x16097792e404611d6fdaabeca497f65409007bb2f662332b15a34a20aed5ddbc17cbd65a47396f7c60e809a2371112da506d90291c9eb86b03031062000020438620000380880c67388d946250260df7780b04bbc972023, 0x1d88d9465467202c0883704612377aead0189412ef25c811c0f5845fcb7ed55f6524164316a054fd50cb3484d65ae2b73507817e2ec74326dfa6aa1d41832dbc1354d4944275300b200007011018ce711b28c4a04c1beef, 0x1604f7180c01cce40f011c46ca312e5406fbbc12823089bc82388d5c81670cadf5d18dd495f6668cc57d66704c0dc0000c01d88d94625022ce409837dde02c12ef25c808c2381e0b38dd495f62eecd17d6670b20000980c, 0xe63d883df6ecbd995ccac568168d2b4a762ed5ddbc17caf8facf36e72def43f5388894356728a1ade4c09de9c2030000370180399c80b026164172fec438cd83011c7f7a439e012720bf0602f000078238200477742c800, 0x5deaba6f63e3bdabb5f6cd1e83017c3801c0000424c05e0000408a05c0017f00e54fd850c105049c878eb60e5274009813000020b60130000238880e00002c0600e022ce40983506e164172fec678858302fddeb7ed5601, 0xd5a0445c36906a1341bcac4d65ae2b735d40a9ccb080e3212653b488ba64dbf5023ef355063d40da6b4c447aa5667831000010b401b800011eec1a800dde04c8f33a66e2e32681105a0000402d0260017f04701c04fb2919, 0xc42c553182dbbacdc31661ca19cf0bed7cb8a241a8379585ae2b735d4065bbf880e3329da43448ba010c9e926fc7dc2a4d57a923b8926c16e441695403d8838a69310e20d40000b5fc0318b62162a98c16ddd66e0fb0bed7, 0x201502a0000200080100002c063155fc98d8b62105b85f56e2707d7759bdf10c59cf3083518362c5c31f06e18c2f87d95915b9a99610026024c5d326f526a98b12d7441a80001114431800010aa81b800016bf806316, 0x402c14150579a219826e07bedddcbd062666c3833e68c219598d2f5cf01340000b018c557f26362d88416e17c4e1201a801e2a3419d289bc2805b498205415c3304dbecccd876755eb9e3338672ee18b03835000023de062, 0xca00187311ccc1880000b5fc0318b62162a98c1684dbbacdef8f77ca60f81ae27658a24b797abf0bd033df661c15f30e6866615c001776358433c2f50ae0001a80b018c557f26362d88416e17c4e0078a8d0674cb144de1, 0x9b7741af7766f7c42bd8bca60f85c011cc2c7460ca80c59dd3c617dafab72e065eca4665610576bd65a41d0b8823a034013aa1940000b5fc033502a7ea8659a43448ad1763a1930a8dfa6aa0c12c196aba3b0ca00004604, 0x6ea2585bc0f0ce7541a8006c2d6e7b06700019405afe018c5b10b154c60b426ddd66e0f82b8b8023986545f1b160d70bed7cb9d948cfaaed3d37b1dc411dc77b576bed9a3d064338708ec330000160318aafe4c6c5b1082d, 0xbd4bc8d2a30a8e15c0004d66f7c72801402800000e4d1799c07704d00002d7f00c62d8858ae5c4c60b70bed706a1341f5dd66f7c42bd8b170046546610ca19953f61430417aa8246bfc2fb5f21e3a0cf47b5e3a0e74341ff, 0x3ca9faa1965811d1bf20cae44d433000010c0c328000aae0405919eca0317f00e06b87711f7e62e046c263329cce5498010298c330def0aecde618b142e62f26e7410b0e1ff04533f4b42b800003d9807661bdecdeeeadf, 0xed8800f034bd1da67478b641815c32b090cd62ef85ea0e6bc8318bc0ae0000880e67219aeeadfb557aafb0730cc000182fe03dd948cc73f55d37b1f1ded5dafb668f4195ca1e066000078334ac8e6ed5ddf590600c0002fe, 0xefc0335034c491c685b76bd1e1a0ffb756c0a9d8b81167205000e30cc37bd9bdddc9ab7d5ddea8efd691320b750e440f81f00003005afe01c0d70ee23efcc5c08f65ecdeabb499ce9bd8c1a71d68ddab523836ebdb49176b, 0x5804480f80001802d7f00e06b87711f7e03f8cd84811c7e1982bf61bbb9345e2df1c130ed55f60d8000041590cc0002bf61eaad7c19b820a64141271d430e7785f216bc00f94810eb1a64db897cb317405afe01c0d70ee23, 0xcd0c42f52a820bd51d8bb5776f07b2f66232ad1499a57c7d679b348e72deda568710bd4e2225b490f96186ace50899bcaa5392ee9081f29de15c0000e060cdfbc814cc20c00000b5fc15d53f6120a0938e9d003e078361f3, 0x4d21ab502a732dd6840719130d222e9936fc7802a4d543b239362bb6f08c02b4f33841b1d822b0e2050007010fe1c4007444ae1b00000b01c0d70e811018bfb11f7e62e07c183390039345e014c6130d84e61bbab7efbb36, 0x7c1bc0f80001802d7f00e06b87711811efcc5c0f83017805319866c7ec26eee4d986b7d545aabec0500000b01c0d70e811018bfb11f7e62e07c180bc67205000e30cc377726cc35bec26fbdea66d9a18805795915b9a83c, 0x4c000040b30d80030e8110298ac065d701639c2b8350d96a82b800018052ebe1d2fc0471580b1cf85f61005bc40d43f637beca483600003c166eede7bee1ccca8570001641a856000021810350003417a2f207781c18000, 0xc56044bf2210ad8dd490261797bfc7b1abce1cd765f66218473d2f60ae0030e81102802f15856c6ea48065d7bc415d7a026bec0980000c02975f0e97e620cc40f334bc415d7a01101639f0be21c6f99d490262ef79f0806c, 0xac572881fc5ec14bbe07c4207882f54762ed5ddbc1ecbd98d047334ef8facbe4e72deda5687237d4e2225b7cbab11bf188a4db037a5c0e30e40c018001dc6d10710000210986f0000300a5d701639c02de2c4207b0ee23, 0xa15d8ae5103e34317b05c4385f6b81c03d9264e977c0e06256456e6a0f13486ad406596077f101c643a34868917402193d24df82a4d543b23b8926c6f0939691f686c60e3d405284441eb8180000300a5d701639c2b8d0, 0x1639c02de203c15d8a8d0ca38bd8281f0617d80c06f0b20600000b018052eb8e700a15d8ae5103e34317b05c420798733303011c37835c0f898bb872cd0bdb3ae765d41bc000086301c800008f421bc0000b018052eb8e7, 0x100d222e9936fd3550e8b76f0728efa810ee00000818018052eb80b00b7759be3dc6411b1030862b8c711a21efc1bc0000c02975c05e211ce0140c0010b38dc2be51524c5510e3103000000811c3a2e0208570000300a5d7, 0x5a4588efa0e476a055e00a3844940a85d80bcec2e8000101742e800018052eb905ea8ed5ddf650d7d65a473969471ee212b888f95503efe50494eacc67ea1f43f0000100883e800ddf4c9794ac8adcd41e2690d5a80cb29f, 0xeb42004c3488ba64dbf4d543b3985bb78852588ef8b142e62c56a0e8c20b40000b5c005319386bee06012ef205b8af7780cbaf2b22b7350789a4356a032ca7c407190e8d21a245d327a49bf0549aa8767348ee249b05bb78, 0xc5e03c168000020500600b0dfbbc12ef29860b58aa36c9a174168000105142e8000dfbbc05825de42e2c24c302992400ee3088234030e8030032ebe23c57df9842e0c6f8c816e7b70d7dc3b87e95915b9a83c4d217750196, 0xb3276eee17daf8840c761e9bd8fb2f663411ccd3f1d68ddabb49feede747b6f6bed9a91c1b759f5a3fb8200e440b4c41a8ae5a643787c3620ea0383a000023d606f000020f282d0000500c02d672ceb1e8180000b408857, 0xdae0700c6490b37764e977c20bd81d105f55c2fb2874f5ad67502185800932cf1a067daf90f1d8bb225cee8f6bdd60f9a373fe79a1bc04096429f53d62960e800014c7a03317e1d60b75c05b3a1ce03d8ae5103f788185f6, 0x93a1bc82faae17d943a359d408616077f04996419f6be43c762eb9dd1ed78f9a373fe79a1bc04096cc1f52c90ee0700000855a1dc000081721bc00014c7ace8065d7c3ac5728e2f60a02c7380f03f788185f6666c3b10e17, 0x7400006014bae02f17e1dc7a03d8ab056759440fe211cf788185f6668c399983a03981cbbe6708e0d7346265ec1cb3ae765d40700003a018052ebe3d6758870eb15ca202c73e17dae07317b0501e07ef1030bec060105aa, 0x18052eb80b0380446817e67388f1581ec4239ef1056c6ea48135ddbce1cd765f632ac43339776358473d2f60380000a00b038ce4060d0c5615b1bdd71cf85f1081e022063c78bc04c0e837e6204c0000411f0de000046ec, 0x16b800a62b0380040301801975fb099ce9bd8fb2f660d7c75a376aed27fbb79d1edbdafb65c4ee5a91c1b75697a3c2aa009cce061103830a83a663fe0340e00001c0020300a5d701639c2c805c6e15d495f0c63ca813000, 0x300300a5d70178c99b8bcbbb9366c6710539ef11e2befcb81c35f7070417d570beca261acea043009001e59e340cf90f1d8bb225ceb826bdd60080532c87fda6699e4c2d8db8b712e8a923be621a68cd71183172201c000, 0x38004063080bb8af26b150180001c62f0220980c00c02975c058bcbbecdd50b15efd88c0c00004c0700c00c02975c0580f0ae0e05e43266f87711aa1efc0e00003801e0700a00c05330f15b080700000e00f0ae09800806, 0x3fc744fa27f0380019bfaaeca1d253a18049967b5f1d8bba3d1ba5956c0700000b5ff89fbbb2cca65e93a5f8cd0bd1782f7bed9e18881800002016014000023cb80c00002c0e01801930c02ef204a02c00038c5e0440a637, 0xd5a803a99601220253f19690d122ee928f2df8021f70a93550e82f11323b8926c16e099bc1c3306cc0e790a5a5395ae3384aaa64160260005349954d97883816000d34b701300001002404800016cdc0e761e9aaa566f1d, 0x16c558b65cc3d9457fae166f8cb2800cce6278238466100506832759e063c10da5e9842fb32f6239a01362264c1c80ce786789d016000016cdf1930813cb8423814f04bd2fb311d0784197e17d5a073854ac8adcd41e269, 0x5ff8969aae1df606c67006c55bcc12e17bd3ab76bc3e210bb762e53d8db201c03a03ccaf3feb40d3b38216d30ac09f6b5f465cbdf3c8060000236a0560000236804200002e9aae166ece7190400840e800651caecb01c000, 0x4e00005806022e980280f01a292f73370411247b2f2c701ead521ebec06c0000b058019d300500403412b37de58ff1530000c0000400d01a000040020040000582cc3cbfe9ae2500c0319d32bca38998a00600002c1661e, 0x64ec15678b862c07af1020061276fb01c00002c0301103609d7fd3564f62b12acf02e33816057c557a4437bd6580e80e627036000063376560e31331451f95d778570000208e03800002d7f825027bcf1502c000014e2825, 0x3601808b1504ec9d82acf170c581301e0b378a4e830bec0980000b04ec9d678b85c39719be32c4027b3904703036b0802665f9a01300001611d8a8275fec5bbbb260321c9950daf049d17a678becc441d0000160458a827, 0x4a04f0e0eede6e986764d02e04567b270360000580602206d8a82764e2e167b0504c0c00f0201492741ddf600c0019be3213c11c0a03000002c0d806022c5413b2760ab3c5c2e1038cdf1962013c0e80662204c0980000b, 0x600000581174cbfc008d02fcce712b140ca079958fccc59587e82700002c02ba65c2bfeeee070020446817e6738958a06503ccac7e662cac3f4130000160180d805bbabfd70ba6002033038d02fd8958a32bc4c0180000b, 0x160799c839b16046c22ff06e18c2fcac8adcd75007510026024c796fcf510618b8740dc000088d00e8000080720e40000b00a09c0882674cb857f80666f9458b5e9a6b897152ed656ca17f6532525cb19b060917d33d2f7, 0x47609c006d7d84417d570becad6553824cb20cf8ec5d704740b272616e9f833c0f3aa174006d7d8415c82f54b0fd948cf59690742e208e803018ea857001b5f614ac8aca9ccb0808bb1e5bf4d54182dd3f540aae8ec2b800, 0xf040dc0000b08e0c0180000109901800001609802ba65c2bff0bed7d840180882706007b2803967362c60e1f08c18afa316cc2bdc1d78d5e9ddf096225ea0dc2b85dec3d948cf4dec7da78ef6ab8823bb5f6cd1e8321c433, 0x800000580504e2e0132e100c07b0503006e0618b040f5c0600000b00c0157082604f8285c01e0600dd93acf74d374b78180ae06000037c4fddd9617acd17e199af4bec15c0000b03c0172866108e063c12e703000005ae7, 0x216204000002c0282764eb3c5c02674cbfc23b066460c328de203c0724ee25b157db2baef0380000580504ec9c133a65fe0180c337080c1b28e21038bfb1501800002c1301866e01413b2759ebfc03633cc4bf80e62a, 0x300702eb37c140dc2b80e06b36f283160c9896c57bdcacc7afb3356679a00c00001601802ae104c07013b2759e0602eb37c140dc5c2ffc2e18b30857c4e5bd966250ae0000418d0c40000580503c198200201b516b0805d, 0x2e00005818036cdc06ae102eb3d93f850737e17881700002c0c01b66e035d32e15fe04c1280602e338166f362d88bbbb261b4066fa0291a1829788145d17e330afd6559e13a01700002c030055feb85d302604ec9c5c2cf, 0xe72f94f987888902b941c16f3384ef01900002c0c01b03c2900b8470260180ce01f5e03c1485160cc05d317eb558a81ddf6032000045ce0320000581803604c0301703d8cc11c4904029180e2abef8041433460a342fb03b, 0x5120f73900600002c0c01b032cdc06aff02605c2391ec54c5af8af174cb840e0b8074070000019860f80e0000160600d81304a0180f0195e4e8d70b1638bbcbcd0f660041fb2f66958ad07347334aed5ddb4a20bd679b348, 0x3c08000cc3bcea485260102e0000580666e03570ade022ce41c80198779d78817ce19842381401a00005b3701abfd9ce1f0239402331707405c0000b00c0600981b02e11c0cb3701a4797fba6c918ab11316eee070bf16f, 0xcce0640000b03c081495f4c02bdc525e70cc0e0202f432aa3f3395b60f1d40c8000160457f81e04004f660a41c916b0ce01b55a0b56c3e11ab3f62844cc5b1b71ec8c45e4834848cfda0194274030000058065bc0457080d, 0x38660c852d2ad479cb423b82c5194cd4d0360000581700cb7970aff01a078105e70cc0e00cc5abee20708195c4abdd7c8600320000580d00cb86f38380cd85d6f01102e0657f81e0401017a19551f7d8ade26f2b1d436310, 0xcb856f57e02e062f383802206728b14bd4bd032e6259f7d198df65ee1980f78a2b7334caaff18b8970bed7d5b2b22b7350789a4356a00ea6596008014dc65a43448ba013494796fc7802a4d543b5c884c8ee249b13f378, 0x706dd4ff76d245dafb62009d1a6747c14332606b91b1a4c064000080dc0600000b01a078032e15bd5f80881703179c0c866ca2c5032f8a2b73340d905ea961d54812762eefacbe3e73a1fa9c44d588dd22b9302e0000580d, 0xedfdb7b5f6c0f13a3523836eba3b47981e443beb969975c664645260360000581701a01412ef20040781000f1498057907ab557da67e2a6018fc08c4943c2940c765ecd1ccd285af55da4ce05fe9bd8c47034e3ad1bb56a4, 0x430b0012659067c878ec5d73ae09af7583e6590e4b70e4c5f55629c2246782905e51a0600000b01a0781001701e014526018920600ce3804bbc8012f20f56aafb4cfc54c03b085fe9bd8fb2f668e66942d71d68ddabb49fe, 0x88902b5604b30642a86bdc04480ca6931b2206c000080440880012f044efc11000010ac00e000011ba40d80001605c0681e0400671c00504bbc80100f1498057907ab557da67e2a60112711048c8e0600d905f55c2fb2b59, 0x91cab1bc1353ec718c1a0a308d8c2727a9760340000b03005c0681e0400671c00504bbc80100f1498057907ab557da67e2a601bac0dee508823624e4720bd500e7658e66942d3b176aeef033e3eb2d239ce873e61e3a992b, 0x226980f000034010ee0040000580d03c0800b80501e008128a4de580711647892bc82407ab557da67e2a6018ff228110338e00c01b95915b9a83c4d21a82fea032cb03ad080093c65ceb488bb1e5bf5050a93550ed72, 0xd5a01c0380001605c06dddac211046e1953e0083aea0c38b7c1185900d5f80f2ff1d006e0290a384f5c0e4169c99ec65822000020a501c00017cc4436036001add99032000058025ff87e61f4e0300000580d01eb8477017, 0xac211046e195e20630e2df046164035de0236100f00295915b9a83c4d21ab5007532ca7c40049e32d122e804d251e5bf0549aa8767348ee249b1bc2d247032d520b142e62c0c82224a05403f3bce9015de1c203939003800, 0x9cc1f215843316fc00a800016036ee817ac211046e195e20630e2df046164035de0236100f00200e417aa7655521ac2d3b176aeedf1f59690f939ce8738e26ba9c447f3ab02598b8a489904c230e21f403800016036ee817, 0x84614861cb127a08812d8095c4c0038000106a412800d4004602292be824cf83f1044001addc103200005af15be08c0f765eccaa43585af55da4ce74dec62681a71d68dda9c1b753fc0b7b6922ed7db3b84fad33a3ccf9c0, 0x3c0097f80dc39586ee85904611046e195bebc40c00702a1d7b0a1853fd541235f00796482f0bed7c8424f1d06717747b60e52d7bac1c773ae08258680207fce96990a70ddba9b744c8dc658972fa82cd71183160641b283, 0x451763a6598f2daa6a822001c3ccb0186be06793164044001c7220032003a20ca0300000580702785f6b8380cc00403017bbc046bf0025ff7a98a035ca37df00daa616b3d49610c259897c87002a0000580602f77808d84, 0x2785f6bead0cc00403017bbc046c22ff01bd53d570b048d7dc6e592ba1278ef1a067daf90c5d912e75c168f6bc12cb20683fe74a1bb8346e835128aad4c37c11a172626ac6196192044097404972364118005baea811800, 0x32c5ac6b004d5bcd57fea03271742a48ee3335536238037014853d72d5a49a27125a40719806607070c0081e196df935dde022197288274888ecb45530b8a6540827000f9ddf05b04e0000412f04c000058470041d750007, 0xd4001c09e17dafab40080602f77808d8403cbfc23823ec25accb3448adcd46b7198ba64c24e920081526ac8ee249b065ad247006e0290a7ae0701302742e62e5f00400002c03813c2fb5c03017afc11c01075047d862b049, 0x73a591119d2706dc04b3ea04c09c12c3789c0a0253fd03600004079050000041d604e000041e404c0016e8bb0460035045d8e99663cf612d6d31b54d5691c67491220a9c493609691cb48d94e504c55a5481b00002c01075, 0x2c9138e93700946ddcb0c015409c0c8007174b0138006b60c812800002078110cb02785f6bead02361058a173169573a01b3062a90446003600005811cc41d75001b047c3ccb018e42417858246bf965af758e3a0cc0cb4c, 0xe1e063b5824cb240b8eab3d1e27e8e2450460036bead4248ed1ac88a3e4b06957ca508201300003c0886581931084a5f02300002c0f0221961d6b5023e1e6580c7212ba09482f0b049965f535eeb1c6819819e3a098d439d, 0x85b964138180011e413c7404e003a226604e003806940c20980000103c08865813c2fb5eb551de1e060d4285ed60932c902e3aacf4789fa389140c000002078110cb02785f6bead023610119ae2267beba9a850a1401356a, 0x5668e29e54d5320100035bb6a0980000b00405c035de02201c20004cc4b3efa2f70ccbe742d84afc0e17a013002cc7095f60442580d8234f807865ea0c2fb5cd71ef0306205721247636d1acbf168acc1351ca78a142c44e, 0x9806c000089dc06400795c240600000b00e0040f02219604f0bed7d5a0e03300602f77808d84afc008202f400998967df4662bdd7cdf6c25a144b01b0469f00c0193102b90923b7d48d7b096b32d15b8cc5d0a80993648e, 0xca206efb3341f8cc712df4620b3f3381b00002c03017bbc04403865ca211c0a8040801980081e004bfd49019be8bdd7c81bccec1f12b2b63b9e40d8000160180b8070260041c0155e8060205de03c0097fb0b18b89b212f0, 0xc4c04bb376502785f56cac339d37b1f69069c75a376a6ea7f8eef6dee648bb5cb3697a3b8fe8f21860c5b25e94557413026001a68aa02600000462b2b63b9e58582300002c0383802abd00080602f7780881e004bfc23865, 0x8acec5dabbb782f8facf396f7a1fa9c44d589211bb9304c00005b14c4c0497fe25553d9bb2813c2fab413105f54ed5ddbc1694ad3acf367c9ce5bdbe53f1113942486f2e4ce9208a02510270280e2098000084e20a000314, 0x2a1017a004ecbd995481803798967df4662bdd7cdf60478941330706b947130120e590a66c56762ed5ddbc17c7d679cb7bd0fd4e226ac4908ddc980400002d54f66eca1001c0665ff89583e5162804b132f0cf409b214cd, 0x4b799c801bbabff1e2e1ac211046e195bf30f0f84761206713f7e09194809000016008020065bcce66180d0037757fe1fc78b86b084411b864a4af10221340a386cce01c0000b004bfc0301e02f7780880702600433038, 0xe00005a746780540000b0260080907508e034020065bcce400ddd5ff8f170d610882370cadfec2863d5024cb3dac24f1d8bba3c25a3786e04c0000b004010032de67330d7fe1f61200713f7e0919480980001603402006, 0xe1609001e59ed7ca5af7580662638ec5dd1ee75152373fe040e9185347a660438035c62d41d28024000058020080196f33998603400ddd5ff87f1e2e1ac211046e19292b7ebf007cf6c2409785026a5567626cf4ba329015, 0xedbdafb66a4706d2f4768f0aa2da73381b9108858a1731661456a0e8c204c0000b00c0096f00467330c06801bbabff0fe3c5c35842208dc3252403af7be99ed78bce023936c257ed401d41129f52aaefb0a18d4a09482faa, 0x25d9435813958415dabbbeb2d239c9c710a4ae223ef54005cea9257eb3183e812001d939781700002c02006004b794980d672006eeae1ac211046e190d7d9bb2af10239357fe1fb095fbd519ce9bd8fb4f1d68dda842834, 0xe6cd239cb7bd0e71c42f5388896f56017490de60f9d22b480d131eda02afa291884253180980001603402006004b799c801bbab86b084411b865788075ef7d33ddf8bfa04726affc3ec4261e3c292b7ebf3ce5ed9dd74626, 0x4007805b4e6702db9f65c83322c50b98bce909e920450260000580400c0096f29301ace400ddd5c35842208dc321ad54f665ff8f16fe1f98601d7bdf46360498be265e39eefe81429204726cac568415d8bb5776f05f1f59, 0x810898f798a7f60840b3e9028000058020080196f339986b8403af7be8c6c0900d003776b084411b86578e7bbfa04726affc3f613b2f660d6a4c09faa339d37b1f69e3ad1bb5085069db7b5f6cd48e0dbab4bd1da3c2a8c9, 0x8ce400e4d5ff87c09822576b86eed610882370ca9f0eba82618075ef7d18db10c78b7c09317c4cba33baf1cf77e306d84ec28635282520beab85824cb2383b5b606bdd6019898143c762ee8f698e74e3a654907fce9476, 0xc785256fd846360498be265d19dd7b013d401d41129f029d50cb3486885ac13c568bb1d091712d242602a0a16fcdb6474e6470b4a1d0b142e62d2a816ce913c05088038f0e4f167014003a225402c00005806004b780880d, 0xa000016ef0080000580601a0097f8045c2b799c801c3f30f1e561bba11046e195e252403af7be99ec05652714ba00100001603402006004b799c801bbab86b084411b865788075ef7d33ddf8bfb83408e4d5ff87d884c3, 0x9bc04c00002022ce45e01e04137815013000010030070040071894307d37983e4fbde0440900000d87d8b3170140340000600e010058020038c4a1de707cc1e67def66e0472780a0000087c00700001405aff00c00002005, 0x26000010050160118b31702404c08b3917977ef7e0c03c08167b075e8656fb6666620480000500c02c0200202ac5d8b5dec9ece807ccfbba0fbca073c197d9763126219e80980002404c0900000802c09ddec9ece807ddd, 0x4a0cdce810d326dce91ffd40d332cc5d490995c176bd1ec598b80a0eb77b27b3a19733c07c49bba0f823849097cb55dc04bde1cc0a9a859e656fb25602d99a2684f02c001c5d3a02c001c756002a00009ed702800002617, 0x3200009ead03000003002c3e0459c8bcc180781013905405c0000200a02c0231662e02809016022ce45e5dfbdf8300f02059ec1d7a195bed9999880a0000180101400a02c0276120a0938ea18045a97ac729e16d7801faa, 0x360100280bc4b87d95b3a02e0801503ebd38a89cba6c19779952ebcff94b5a069d9c10b69856daccbb3ce785ee0840001b0280636401b00006c0e013d8c06c00013d840700001b0300536281b00004e1f01b00004c0c108, 0xe242102a0826db238c2a3886208c000020300140580403ccb05e5dd65403015314d0003b2783174c08f2b02663cbba415f6618ccf3d0180000235f8260000235e8230000180200b02f87d9d021bbb81c0782100001801019, 0x5ee0980000824608c0000b00a0100100601587f128170420780c0300460faf493974cbbafc278bbd93d89e115d79e17b80a0000700280b00c02b0fe2502e0840c01e0441d7503140c993faa196690d1013c56e6b174fb922, 0x67409eeee0701e098000050160080301b00989595b3a04116afbdaac05a08caacfc021cc07aeb0838ab3f6520d3b5b67056085b4c1380000c0080200501789705823c15786f8841bbb7a5758475e794afc2780e4c4f08e78, 0x339d37b1f69e3ad1bb5085069db7b5f6cd48e0da5e8ed1e1545b5727028e2aaa124776861781a02c0000100b0080281331662f7aaf0deb67403e24ddd08f7dcca873023e500b00a000008130110722f01382600001005826, 0x706155c0a38d1c2dba6f1ded7a3d8bb1655377b27b3a13533c07c49bba0f82d57210b5550923bb430bc0d00f0000080200b0380500300562ec580680a553d9bb2deabc37ad9d4cf01f126ee8470b51cefb9950e6047ca72d, 0x6177b27b14bd24e5772ebbf09e189e11cf0bdc090000040140580401a058078116722f2efdefc18078102cf60ebd0cadf6ccccc4078000160100101c0280180280d015d940b012f55d8da376d697d98ce769069a93b576c, 0x66ba0b3061206abaf156520e5b5b3f0560d3b4f6704201e000030020158970fddfcaeca80680001a0280500000402c0280601403f1282602e0840f018024e981f064274028000060040100280b01e0341302103d8940b818, 0x587c0681102e0e45e02701a0000300b0140130f80d67408413ba3c0e0340000600a02c02002c4b87c0f32c01ae9b2780fbba08c1503501a0000500200a02c0301b0098970f81e65989c06ba6d0993eef030c077e13c2cf, 0x4760540001c029a8007b39ea8d21359f73081ecea81600002c052e3c4fddd766520240000500400a02c0101ec43789d180fd097bb03ba659e0801f02ac0403c0000a01601006802746078088d017979c1008105403c00006]
private def sub_c_0_10 : List Nat := [0xe9bda78edc4068264fa3754010360a1d502a0000681c029d9807b3a6732b1dabbb782d239cb7bb882662225b4ba05a2023b02c0000415302c0000681c02803d9cea00440255d86d02dd850c6a5cb3d622eb4c4ca974ba015, 0x7006813015d9417076f55d8fb4b46ed5712d6f6d8cba387501700002c0300a01ece59d64fbbcb8c094db019c540b0000080080280b01a0700a00f060ce99cde1c1608f055f107c1040960359e057b2f6605c05bd519c, 0x17eaec01f5432c5ae2b010e3280abbabc4e000c00008ae60400000d0040280280b026018048220eba82f660360fd850c6a504a417d570b04800f2cb60e52d7bac033030e74bc1ff020748cc699808ac821803000020da018, 0x8e87dc0eb7e308874ea9e19af3647b8130000214e81000002c0280200c02807b3a02a00dd35df07d7b00f80c5cf36c018000080080280b01a04c0501403805407830674ce6ef64f02d7b301df859ec1d9ae60bec05c11009, 0xec286352825f559641ff5806717415b4c4ca9740a9744240240038eb600540000b00a028020020260700a0031780883680f6757741182a013a819c835c9ee9af600c5cf89d786075d99f823948ce5d50cb3485169acb5f35, 0xec7da78ef6a068264ff1f9ed7db35237502ba3d001f73f863cda82f8294ecd4013001dc68a015001da009813001a5169813000022388080000080200501605007b3900781d9d5dd0460a823835c9e5205e6a004402436813, 0x776f05a5759691ce5bdbe513246e2225be30975b60ab0060000c8060160140500200805007b3a0077741182a6720d727ba6bd981c062e7c4ebb00732cc840417a0472902f0049e95660200982eecdd957867ed69ea8ce74d, 0x200580574c014000010040f8040000060040080001e00c01800004034058050080180533967400c5e5ddc0e0301182a01c11c1ae4f74c522f62f45cf89d962ec5e190808009ecbd98046785eec3afadf60272b082bb5, 0x2010010036d200400002022008000050057bc0100000c0119b8040000240500b746018000010040170180100000c0680860e0140000300d8c40180000a024008040240040000300e0180680428601000005008006f3809, 0x0]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 11 11 2047 63 3691 100 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 746529 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
