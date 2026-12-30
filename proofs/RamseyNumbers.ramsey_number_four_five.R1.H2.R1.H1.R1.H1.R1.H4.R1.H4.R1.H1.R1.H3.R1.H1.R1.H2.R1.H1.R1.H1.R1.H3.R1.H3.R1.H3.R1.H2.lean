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
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x3e44b0006e14b0005e14b01de9923, 0xb063000070630006e44b0005e44b, 0xd063000430630002306300013063, 0x19063000450630002506300015063, 0x51063000310630004906300029063, 0x70063000580630003806300061063, 0x1004d38b1406928b1c06918b1006918b, 0x4947101402d48b1401b48b1401748b, 0x596710005167100049671000514710, 0x5d87100051871000498710005d6710, 0x49c710005da7100051a7100049a710, 0x49e710005dc7100059c7100051c710, 0x5e4710005a4710004a07100051e710, 0x5aa71000568710005e671000526710, 0x5d48100051481000494810002d4810, 0x55681000516810004d681000496810, 0x518810004d881000498810005d6810, 0x4da8100049a810005d881000558810, 0x4dc8100049c810005da8100051a810, 0x49e810005dc8100055c8100051c810, 0x5e4810005a4810005de8100051e810, 0x5aa81000568810005e681000526810, 0x496910004d491000494910002d4910, 0x4d89100049891000516910004d6910, 0x4dc9100049c910004da9100049a910, 0x5a4910004a0910004de9100049e910, 0x568910005e691000526910005e4910, 0x5a4a1000516a1000496a10005aa910, 0x5e0b1000568a1000526a10005e4a10, 0x4dac100049ac10005e6b1000526b10, 0x526c10005e4c10004a0c100051ac10, 0x5a4d10005ded100049ed10005e6c10, 0x5dee10005e6d1000526d10005e4d10, 0x5a4e1000560e10004e0e10004a0e10, 0x52701000526f1000526e10005e4e10, 0x45461800569310005ed210005e7010, 0x516618004566180055461800514618, 0x55c6180045c6180045a61800458618, 0x56661800526618004606180045e618, 0x5ea618005aa61800568618005e6618, 0x4d481800454818003d4818005ec618, 0x516818004568180059481800514818, 0x45a818005988180051881800458818, 0x3dc8180055a8180051a818004da818, 0x59c8180051c818004dc8180045c818, 0x4608180051e818004de8180045e818, 0x568818005e68180056681800526818, 0x3d4918005ec818005ea818005aa818, 0x456918005549180051491800454918, 0x45a918005989180045891800516918, 0x55c9180045c918003dc9180051a918, 0x59e9180051e9180045e9180059c918, 0x5e6918005669180052691800460918, 0x5ec918005ea918005aa91800568918, 0x51ea18004dea1800516a1800456a18, 0x568b1800460b18005aaa1800568a18, 0x460c180051ac180045ac18005aab18, 0x51ed18004ded180045ed1800526c18, 0x51ee180045ee18005aad1800568d18, 0x526e18005a0e1800560e1800460e18, 0x5aaf1800568f18005aae1800568e18, 0x5ed518005eb3180056931800569018, 0x514520004d452000454520002d4520, 0x458520004d65200045652000594520, 0x51a520004da5200045a520004d8520, 0x59c5200051c520004dc5200045c520, 0x4605200051e520004de5200045e520, 0x568520005e65200056652000526520, 0x454720005ec520005ea520005aa520, 0x516720004567200055472000514720, 0x558720005187200045872000556720, 0x51c7200045c7200051a7200045a720, 0x4607200051e7200045e7200059c720, 0x568720005e67200056672000526720, 0x2d4920005ec720005ea720005aa720, 0x45692000514920004d492000454920, 0x4d89200045892000516920004d6920, 0x51a920004da9200045a92000598920, 0x59c9200051c920004dc9200045c920, 0x59e9200051e920004de9200045e920, 0x5e6920005669200052692000460920, 0x5ec920005ea920005aa92000568920, 0x596a2000556a2000516a2000456a20, 0x566b2000460b20005aaa2000566a20, 0x460c200051ac200045ac20005aab20, 0x45ed2000566c2000526c20004e0c20, 0x460e200051ee200045ee20005aad20, 0x5aae2000566e2000526e2000520e20, 0x454628005ed520005eb32000569320, 0x456628005d46280051462800494628, 0x5d8628004986280045862800496628, 0x45c628005da6280049a6280045a628, 0x49e6280045e628005dc6280049c628, 0x5e4628005a462800460628005de628, 0x568628005e66280056662800526628, 0x2d4828005ec628005ea628005aa628, 0x5d4828005148280049482800454828, 0x5d6828005168280049682800456828, 0x45a828005d88280049882800458828, 0x3dc828005da8280051a8280049a828, 0x45e828005dc8280049c8280045c828, 0x460828005de8280051e8280049e828, 0x56682800526828005e4828005a4828, 0x5ea828005aa82800568828005e6828, 0x45ea2800496a2800456a28005ec828, 0x5e4a28005a4a28004dea280049ea28, 0x5e0b2800460b28005e6a2800526a28, 0x4dac280049ac280045ac2800526b28, 0x5e6c2800526c28005e4c2800460c28, 0x526d28005e4d28005a4d280045ed28, 0x49ee280045ee2800568d28005e6d28, 0x5a4e28004a0e2800460e280051ee28, 0x5a4f28005e6e2800526e28005e4e28, 0x5ed228005e7028005e6f2800526f28, 0x454730005ed528005eb32800569328, 0x496730004567300051473000494730, 0x498730004587300059673000516730, 0x51a7300049a7300045a73000518730, 0x45e7300051c7300049c7300045c730, 0x5a4730004607300051e7300049e730, 0x5e67300056673000526730005e4730, 0x456a30005ea730005aa73000568730, 0x49ea3000556a3000516a3000496a30, 0x526a30005e4a30005a4a300055ea30, 0x4a0b3000460b30005eaa3000568a30, 0x49ac300045ac30005eab30005e0b30, 0x5e4c30004a0c3000460c30005dac30, 0x45ed30005eac3000568c3000526c30, 0x526d30005e4d30005a4d300049ed30, 0x49ee300045ee30005ead3000568d30, 0x5a4e30005e0e30004a0e3000460e30, 0x5eae3000568e3000526e30005e4e30, 0x568f3000526f30005e4f30005a4f30, 0x5ed230005eb030005e5030005eaf30, 0x456a38005ed530005eb33000569330, 0x45ea3800596a3800516a3800496a38, 0x460b3800568a380051ea380049ea38, 0x45ac38005ecb3800568b3800520b38, 0x5dac380059ac380051ac380049ac38, 0x45ed3800568c38004a0c3800460c38, 0x45ee3800568d380051ed380049ed38, 0x4a0e3800460e380051ee380049ee38, 0x568e38005e4e38005a4e38005e0e38, 0x5eb33800569338005ed23800569038, 0x4d6a4000496a4000456a40005ed538, 0x5d6a4000596a4000556a4000516a40, 0x5a4a400051ea400049ea400045ea40, 0x45ac40005ecb4000520b4000460b40, 0x5dac400051ac40004dac400049ac40, 0x45ed40005ecc4000520c4000460c40, 0x49ee400045ee400051ed400049ed40, 0x5e4e40004a0e4000460e400051ee40, 0x569340005ed24000526f40005ece40, 0x496a4800456a48005ed540005eb340, 0x4dea480049ea480045ea4800516a48, 0x568a4800526a48005e4a48005a4a48, 0x5a4b48004e0b48004a0b4800460b48, 0x568b48005e6b4800526b48005e4b48, 0x51ac480049ac480045ac48005aab48, 0x526c48005a4c48004a0c4800460c48, 0x49ed480045ed48005aac4800568c48, 0x526d48005e4d48005a4d480051ed48, 0x51ee480049ee480045ee4800568d48, 0x5a4e48004e0e48004a0e4800460e48, 0x5aae4800568e4800526e48005e4e48, 0x5a5048005e4f48005a4f48005eae48, 0x569348005ed248005eb048005e7048, 0x5e4b50005a4b50005ed548005eb348, 0x568b50005e6b5000566b5000526b50, 0x5a4f50005ecb50005eab50005aab50, 0x5ed250005aaf5000526f50005e4f50, 0x5e5058005ed550005eb35000569350, 0x5ed258005ab058005e705800527058, 0x5e4d60005a4d60005ed55800569358, 0x568d60005e6d6000566d6000526d60, 0x5e5060005ecd60005ead60005aad60, 0x569360005ed260005e706000527060, 0x569368005ed268005e4f68005eb360, 0x5e4f70005a4f70005ed568005eb368, 0x527070005e5070005a507000526f70, 0x5ed070005ab07000569070005e7070, 0x5ed570005eb37000569370005ed270, 0x5eb3800056938000569378005ed278, 0xa946201099462010b9062010b106201, 0xa988201099882010b9462010b146201, 0x9c883010b4e22010b9882010b188201, 0x99ca301091ca3010ac883010a488301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb4ca3010ac8a3010a48a30109c8a301, 0xa48e30109c8e3010bd0a3010b50a301, 0xbd0e3010b50e3010b4ce3010ac8e301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd0c4010b50c4010b4cc4010ac8c401, 0xb4d04010ac904010a49040109c90401, 0xa24e50109a4e5010bd104010b510401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0xa49250109c925010bd0e5010b50e501, 0xbd125010b5125010b4d25010ac92501, 0xaa506010a25060109a5060109250601, 0xb5106010b4d06010ba506010b250601, 0xac926010a49260109c926010bd10601, 0x92507010bd126010b5126010b4d2601, 0xb2507010aa507010a25070109a50701, 0xac907010a49070109c907010ba50701, 0x9c927010bd107010b5107010b4d0701, 0xb5127010b4d27010ac927010a492701, 0xb4d28010ac9280109c928010bd12701, 0x6a88311062883110bd128010b512801, 0x7ac8311072c831106ac831107288311, 0x83483110734831107b0831107308311, 0x728a31106a8a3110628a311083c8311, 0x7aca311072ca31106aca311062ca311, 0x8354311073543110734a31107b0a311, 0x728c41106a8c4110628c4110ab98311, 0x72cc41106acc411062cc4110828c411, 0x734c41107b0c4110730c41107acc411, 0x731641107354411073144110834c411, 0x7354511073145110ab9841107b16411, 0x7b165110ac145110b3545110ab54511, 0xab9a5110ab985110ab9651107356511, 0x835461107354611073146110ac1a511, 0x73166110b4146110b3946110b354611, 0xb3966110b3566110b31661107b16611, 0xbbd86110b3d86110b3986110ab98611, 0x9314419073144190bc1a6110bb9a611, 0x935441908354419073544190bb14419, 0xbc14419094144190bb944190bb54419, 0xbb164190931641907b1641907316419, 0x93964190bb564190935641907356419, 0x93984190bbd6419093d64190bb96419, 0x939a4190bbd8419093d84190bb98419, 0xbc1e4190941e4190941a4190bb9a419, 0x828e5190728e51906a8e5190628e519, 0x7ace519072ce51906ace519062ce519, 0x834e5190734e51907b0e5190730e519, 0x7354519073145190a40e519083ce519, 0x7b16519073165190935451908354519, 0x9356519073565190bb1651909316519, 0x93d6519093965190bb565190b356519, 0x941a5190939a519093985190bbd6519, 0xbb1471909b14719073147190941e519, 0xbb5471909b547190835471907354719, 0xbc1471909c147190bb9471909b94719, 0x73567190931671907b1671907316719, 0x9bd671909b967190bb5671909b56719, 0x9bd87190bb9871909b9871909398719, 0x9c1a7190941a7190bb9a7190bbd8719, 0xbc1e71909c1e7190941e7190bc1a719, 0x82906210729062106a9062106290621, 0x7ad0621072d062106ad0621062d0621, 0x83506210735062107b1062107310621, 0x735462109b1462107314621083d0621, 0x9b1662107b166210731662108354621, 0xab566210a35662109b5662107356621, 0xa39862109b986210a3d662109bd6621, 0xa39a62109b9a6210a3d862109bd8621, 0x73148210a41e6210a41a62109c1a621, 0x7b16821073168210835482107354821, 0xabd6821093d68210935682107356821, 0x939a8210bbd88210abd8821093d8821, 0x729272906a92729062927290941e821, 0x72d272906ad2729062d272908292729, 0x735272907b127290731272907ad2729, 0x735472907314729083d272908352729, 0x735672907b167290731672908354729, 0xab987290abd67290ab967290b356729, 0xb314929073149290ac1e7290abd8729, 0xbb949290ab949290835492907354929, 0xab1692907b16929073169290ac14929, 0xb3569290ab569290a35692907356929, 0xbbd69290bb969290ab969290a396929, 0xa41e9290ac1a9290bb9a9290bb98929, 0x729283106a92831062928310bc1e929, 0x72d283106ad2831062d283108292831, 0x735283107b128310731283107ad2831, 0x735483107314831083d283108352831, 0x7b168310731683109b5483108354831, 0x9bd683109b568310735683109b16831, 0xab1493109b14931073149310bc1a831, 0x731693109b949310835493107354931, 0xa35693109b569310735693107b16931, 0xa39893109b989310a3d69310ab56931, 0xa39a93109b9a93109bd89310ab98931, 0x9c1e9310ac1a9310a41a93109c1a931, 0x729283906a92839062928390a41e931, 0x72d283906ad2839062d283908292839, 0x735283907b128390731283907ad2839, 0x735483907314839083d283908352839, 0x73168390ac1483909b5483908354839, 0x9b568390735683909b1683907b16839, 0x9c1a8390b3d883909bd883909bd6839, 0x73549390bb149390731493909c1e839, 0xbc149390bb949390bb5493908354939, 0x9b569390735693907b1693907316939, 0xbb989390bbd69390bb969390ab96939, 0x7354941073149410bc1e9390bc1a939, 0x7b16941073169410ac1494108354941, 0x4a1020ab989410abd694107356941, 0x4b9020006a102000621020005a102, 0x649020006b902000639020005b902, 0x5a182000521820004a18200042182, 0x4b182000431820006a18200062182, 0x4b9820006b182000631820005b182, 0x4c1820006b982000639820005b982, 0x5ba020004ba020006498200054182, 0x6d3020006bb020006ba0200063a02, 0x64b820005c382000543820004c382, 0x5210a0004a10a0004210a0006d382, 0x4290a0006a10a0006210a0005a10a, 0x6290a0005a90a0005290a0004a90a, 0x6d10a0005410a0004c10a0006a90a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x5428a0005c20a0005420a0006498a, 0x5438a0004c38a0006d28a0006528a, 0x6d38a0006538a00064b8a0005c38a, 0x6d2920006d2120005c2120005ba12, 0x64b920005c392000543920004c392, 0x64b1a0005421a0006d39200065392, 0x6539a00064b9a0005c39a0004c39a, 0x5c3a2000543a20004c3a20006d39a, 0x4c32a0006d3a2000653a200064ba2, 0x5c3aa000543aa0004c3aa0005432a, 0x4c3b20006d3aa000653aa00064baa, 0xc0006d3b20005c3b2000543b2, 0x6c000000540000003c00000024, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x10140000100400000ffc00000ff4, 0x1054000010440000102c0000101c, 0x108c00001084000010740000105c, 0x110c00001104000010b4000010a4, 0x11440000113c0000112400001114, 0x11840000116c0000116400001154, 0x121c00001214000011ac0000119c, 0x12640000124c0000123400001224, 0x12840000127c000012740000126c, 0x12ac0000129c000012940000128c, 0x12d4000012cc000012c4000012b4, 0x13440000133c0000132c00001324, 0x136c0000135c000013540000134c, 0xee000001cd0000138400001374, 0x15d0000023d00000105000000f5, 0x3fd0000031d0000038d000002ad, 0x1d6]
private def sub_c_0_0 : List Nat := [0x157eb1194328002afd612e65cc005250120240055fac25a8b5000ab757c8010000157eb11893120029980d01a002b44cd99eab667800aa333ab40009e33bd5acef0014940580b0014940456700149403d660014940500a, 0xac645c8b800ac358ce79cf001582b20ce19c002add63244488000b5132fba9a000ac15844c899001582b10b516a002af9b13620000680902805e9d534a734dc0b800a4b4fe9a536a68000b9994212fbab4800ab757c84909, 0xac4604c0800abf584b216400156eaf8fa1f4002add5f2184300055f3566ac0055fac4660cc000abf584bb176001586b19dc3b8002b1a30460002b1a1c438002b1a2444800293528a4c002b1242484000e79177d34dc0055b, 0xa4a8708a3aa1b237dc5d6c0015806f8df0015806c8d900156eb1914228002b227a4f4002add6426c4d800525a755a90e56b000e9a0b8c1ad4002b05641823040041b7543129d000ac1590620c40003e8b21817d14a00055f, 0x3ac7580055bac64748e800ac68a114000a7f4ce92d6b26c9eab63a61823660b3aa3a75b6b7250ad8002b12504a0000480a318311ab7000ac1584480900014950e22490a60451ba6ada002b056214628c00561ac674ce9800, 0xac832064000a514fe99d6c450474eb56fae09e86327d74a24060c62ad8002b227d4fa002b056418c3180053382c4b460b8b74a392b8000ac039072000ab75909692d0014fceb11d228731fad6f001586b19cc398002b0d63, 0xa7f4ce929763306acd890cad85b4c61027e15c40055babe40881000abf588c618c00157eb096d2da0029fd25ad83204b0ac8a2fc13891d836871121cf90b12d2156c00159138a71001582b10ac158002b056112c25800560, 0xae34feb9575760630814857d4936ba800a4b5c50e224ae89c69fd7239e32056485896936ba800ac493526800a7f5cab98fa2c8606ba421318409f35740015c89b0c87ccec0c6574001065d40c1ae6000b69d612cec2b9000, 0xac158449893001582b10a714e002b12554aa002b05621522a4005254488729fa303b95d44d0b81a32163ca584d514abb000ac89a935000ac49612c000ac1590688d1001582b10b8170002b05611342680052544873c8ba1c, 0x8455e4efd7a001586b19df3be0004c8b519d14abc800ab757c7f0fe00157eb09682d00029fd33a4a29c62093aee942bc27a50726abb800ac8a0d418008f712ceb578001494498c414f4fe99c7a9129e92c47b89675abb800, 0x16a651d657c00157eb118530a002bbd71a67496bd489af62d4633d2af600292c7a18899e99c894922d63b3d23982562357b001582b089512a002b1249492002b22674ce000c48a94aaea5e91681fc2645a8ce7d913484a71, 0xafa002b1a2044000299d25aef5ecc2d7d3122a5d4d7b0015de92d7b30b5f126d33afa33a3fa7daf3208efd7d001496bd985aef5c69fd337a4eb04a8c61c4390d21b5adced6be800abe6d4da800abe690d2000ac038871000, 0xadd6080055bac84cc99800ac27dcfb800a7e2b299a50ae2e9ab54251463053d22d8ed6040056345a8b400102aff6000016d318fc2bf800ab758c921240015fa42d7e0014fe99981147095d29aeafc002af9ae35c002bda20, 0x3bf6069458026ce960b8c1b040029f9243bf60294220461606c13f0b020029f8963ad5c699d82312956943a6ad509460a7a45b05ac1000a7e25a999f73ad609d356ead49eac1000a7e25a999f71f4590c0d287ca2e099b8b, 0x4a02a52ad8243845ce7a24afc474eb2307d490ac2a7a50761a0f9a4b0400299989153059d28c1b0c002c1d8488ef9896d850015c6998902c8ea1d2a2db080004d0b81a3146c1800a6695454d3f4a0626b8d7daf68c2bf124, 0xa7f4cc4a8c61c4392b73cab180011211743960ab8d33b0e4cd3ed89b1562c5c58700108ab99a4b160006713d49a9545c40c762652c5000ab75909e93d0011e6c426ab1200211482329620004768fe9aac3800ae34fe99989, 0x1828a23b41631363c000ce27b62ac73b12e6651f89f33f4fdec5000ac27e8fd000ac27ccf98001be391c958e00156eb2141282002b88b81a3626c4800ab758c8d11a0008910e571a7f60ac3d8c4b02d4ca57e7622e2c6800, 0x550a7941845620ca10949a9560659000156ca794f00156caa1540015c451981750346c6c194d563c000b81a3622c680044873c8ba1cae34cec691a3a7626ba1414fa9c6c558f8caec44cd890014fe999a436aea2128a3, 0x4fb20ac78004855dac4800a7f4ce92d26a554ae96576aec0029fd33a4b5dac4a28b0f5d8002244395c69f9d646163ec3a5816a652c8bb1b0761c001cf22f4fceb11d7d493521230448872c1571a669e941c76b204b605591, 0x2005aab49b144963c9113d763636c780001a6c4c49002d55a404bf7b1c771d8d8f00163c0696a2006269a1221322d46744fad2024d8a7d84477d16d799129369a00001a5a880189a684884c8b519d13c04d37b120511224d, 0xb28002b00e61cc000b40fe7d364c0000d35c05e9a58f312400b556901261453bac0288c0910c81c506dc9130b24002add642604c00000d35c6248016aad2026c8d37b1e05121576028001d53ac4616440000922e73c06989, 0x7595ec6fa2d7636580000d312488b51003b8fb92c230b246b80bd34b1e0240a09318906e2527a028002c9017a6963c0698901205064595028000710e6b285a8805697588c09147b7244c2ca800752ee0e991a2e665084bee, 0x312400b5009ad205cd8d34b1f658081aeb2564c0a3ac1263106fc4a7629e916c1bb300500011d3ac8c244a5816b65e3d130188faabe168b300013d0c67a431049d78b2e0000bd34b1e034d89892005aab4809a7f64ac9814, 0xa0cb5e83000a1742285800a174196b50b0000240696a200626c9d37028058d701802624c620df1b2fa62514f2929ea0dd7823a2b1c5d0a00156ca494900142e855075ab41c0050ea274496cd0f00143e8850e5b54380000d, 0xa1600285d61abf46e85800a17586afd1aa16002b055ba1746685800ac156e8c50b001584f41e80014280480d2d4400c4d93a6e0500b1ae03004df494f260526250c64f506ebc11d4502b1e9489716288483e514400285d08, 0xaba14ec7800acac269a000abc15e8f000a274628d838a39474005105f34700055d06746c00565a20baa8d000aba23a8c800ab8b9e8c000abc23e89800acb44174d1200142eb2d1ea2000285d62ac747685800a1758ab1d1c, 0x144d71d1da35462cb59961ec5ecd3300b0cbd9001d03a002ae868b3400289ae3a31464e517a5c4c804e858338b9986163b32002882f3b2c00289ae31ed4768c0b9a3d4d2c7b3066a1b597b2003b64800561ac60740e800, 0xaba0cc298686616480050ba4348c005655fabf4005135c626c7b51aa31466c92ff63e5146901da3f492c7b24a4086197ae664a58d32b0ca44002af03806ecda90000a1748a91d1f001442b2d0ba4142c00510acb42e8fd0b, 0xa30bce8e037a4563e9a5995e6002883335f02e6cc8001ecbce8e5135c74768c330a401b45cd1e66ac80f1d220015781b83700144d7189b1ed4768c5225fb48ec7d92660c9c368d25e6c5d79800a1744290b285e65e979800, 0x61d67c001430daca6cf000acb4417459b00144e8c5191ed46a8eaf32c25896f2e6a442758f1431a566d91b30b3b6697980043086ece59d000c9994143b3800289d180b163d97b3f06f6699e59b0002e45db0ea440007b513, 0x21ccc1732ee0db66a9008ea3c8699008e00142eae88e2c4b797359db3f6798cb11a4347cbc03824c79d962fa62614c6c32111c00196524658002ae88e2c4b98b0d9db3d67ecf800b3ec802c59f00157990b230dac802ba65, 0xb422f18032f2fa78d8cb262ef67c0033661a496d0800a21594a20d45d1680002f311d66e89d18a32b79730f8140be98051eb3ccd892d9f0002f05f30eb3c002cd96221cb79888f824cbe977000a26b7ecdd18a3346a8e962, 0xa20bdecf8005e623a89adfb374628cd9f660c868d838b42c4597d233946710c2e2680b985f144644238005105d768400513a3166acfd1b070ceacf800a27462cd2f311cb7ecdd195dd67c87ae21f0bbd7d127627680a4301, 0xb4858574da51eccd17b926b4c00288565614ba45e5a5001596882ea5f25849330a5d2cc97b8b9b48002b2b0bb4600289af35bf66e8c51911c1b598321a37686cfd23430b98879275c4c4ed108e001442b29471aebaad1000, 0xa202e87b3345d2be0942f300144e8c5195e766d6f88e0b163d7eda3b4e588875a6a3eb797351b3c3658502eeb5235cbdb1311c000b0da6b4b490f0b20a3e50c6bda863cc4d9899db52002882f1b50002d3524b4e002b2d10, 0x5e4442cb0f71396656f2e264051c3606d1a6c499d9a13c4c89952180b0002af06c0d8002892f95f80d11f2de5f64a9889451accf2cc800aba0d01a000a20be17c800a20bc979000acb44179af9b324a1852e9172bcc00565, 0x5e4c644e110a356b000513a301619859a0da23a8cd965bcb8ad490fb54c52d580039072d8cdaa001596882e924a49d7e5a9001448b0d1a1ee3e17d2fb24b6580008ea2544e8c5190b163d7eda32c366d71d345e746e9251f, 0xb594642bae21ee2768d3222c62ed8605700015e8f978a48c88cd05700144e8c05866166836daa5deb8ecd88ea24bc98c9103954698a09c0aec00f151e340c9192a180ae002b2d10abcba9723000ae2f59b05700144a91b28, 0x5cc2740e800a26b8ecdd180b0cc036857290c300edaca342705d30003a00289d18a32b88471126220dc952fcb580002c3300ae5218088ea2746036d9ab36b8ed60f7b403600eaef2ee0740008ea274602c3300db66acdae3, 0xb562ecb1b0e4302747b928b5b470f0b311a8c3d9499c28ccbed7000abc0d6d6800a21595752e02216b00055e0ab6ac00565606c0c0001da3a15c0005811d44e8c3300db66ad581d5f2ce81b81d00144e8c519b36b8c0eade, 0xb661ad8e5b4001578355b30014668c2f06627283586962f48cbc5b2001574348690014668c5b00ad4d2d8800aba152d80005bcb88895af00166c7b89d5c0c0d71afe4302eed5b062c6445875acb5cc559b92947d472d7000, 0xa243decc928622cbc880ba5e4bda9a5232f044adb5b7001575812e60a96d8005125db6648859900166ed7db1b640d2d0d232f16d28e0f6a24bd8885b50014641a5a1a46861729112f14601b1e7482c498a146392c80ce32d, 0x250c6971a9e3c4caede000abc0d49430f62234c9400061ebb069dbb0016e8cd99d604d08a3dba000bfa9a179b6ccaca3dba001466d8834a316b596b38b561a5a15b9000bc97b2f53903598ddb8000bc97a9c85ea002cd8f6, 0xb7034eccdb95c56f2deda10388f9895be0005fd94b2a03878add81c00157eb081c038002de5a1b363dc7b5b7a24516dc0d328c3596ed1bb34bbd8bdba2f65fd835bd00166c7b5121ef6dca2db822034eccd232f0722dd5bb, 0x6440d8358696716e8005aeb6ab82d7912b62c0add000b363da890f7b6e516dc110b336eadd928a30b8e8c9e25bccaca3db500166ed75b55c03dadbd12b3234ca2db8b7cbc2de81c6345ed81b294316b80059b1ed6de89145, 0x619704003226276c4892e6b7c002cd8f7b7cb98b192aa388fae03221774d186263254000b1d9b1a851d97dbf33ec3180b303385f54db176505dee0000624bbc6c5bf0016c41a302a384aadf000b5d6e9712f0a336c41a518, 0x3ccc80ce26461ecdd1fdc20016eacd8f75c16b8955be1a9705811472c6c3180dc2a367828c5236076ac5cb0d5e56b2e180013a26c5c8b90002e45db25172002dfb302faa6d903283385dd8bdc200166c5ddb1a68b9931963, 0x5e7700005c03c1700000d41ef6868e2f333279ac7b205ba6706c31ab80002cd8f7a46c0c5cd125e56b05c80028e58ecd8d4b816fccfb202fac18bd1e361e67c005aeb376e87bae02556fae0b0228e58c6a30c60370ae1d1c, 0x34058c0051a5c043895000b376badd0f75c04aadf0d4b82c08b191228e2e59699fa30b7572dad1b0c599b9c933cc699017d1720029a30cb1e67c005bab363dd705ae2556fae0b02b8467ca39631737005c800b80b968dd8f, 0x1360014ea9e6356b8001122fcb9adb302a3258d7e9a0b63460b0da60acc210cb1eb661aca1b3d65ecd0b1800ac358c0f334000728e5d190694601b16362844895d1a61858c002dd5ca27d86000396728bf314b6cc0920b34, 0x448e51cbb5ccc44dae6b5f702e0000b8166c5c8f703b476e00002c250e8908eb7c2745db1eb80002dd2f41f16f80051a5c0588e52e6b5148cbc5ba001466d85b1a30bf4b0da728615a8951f634c7ad4146136b9584218, 0x628bbd8959aa316b58adaf1f16b0cf30eb5800291978b7e000b191239472ee0320340cc5815bfa336ca8c2e10d63618d5b2000448b1dc06406818133139472ed7dbfb825868930e11c992df09d1a8c7adf8001736de8edc1, 0x5e0286da51c2240016f2f0068284001ca39644ad60a15ccc084d89b0016b2d916339472edfda1b500d0f0a3eb5e07577b1213b70050946b38b96cd0a10002e5725c00016c8b191239472d901a06056fed08343c28f99401d, 0x22370800162a32b9a91d1f43169ec7b2160251ae08005bf6a2d5d2361d6c90c2654c6c8190a9eb68002b2b0ab6400187aec1a96bc00512b3c35d905ac00144a9109d1a8c78b18000aeb804d8b92c444850db6b4c448002de, 0x14647b0f7a24b78b0da921eb918794428570ed0d1b6296a8e5d9ab24c459833c5fa6859a3226548619a000a323dd6f0f6b5243d87944a2458691978b86c8a8d99ab46cc85d5c3000b79715a9390c52e180021d706d72e5, 0x5c82819a000b7548e8f9c82f0b98b110f5c8b7d7a2ec1f16b6d4dc433568e92333178ccc00127b5ac899b9441796ad8f32f3c771000519669469701612c472e892de5cd4884e97e63cc80691a061c6798dd9a631670bc334, 0xa48bbd7d58f2ee49d98301626522e3800a32cd1710f8b436a28daeeb2cbe9725c5140b9893b132897185e0be64abb80032fb468fcf1d8f62ccd98f19bb8c002885655d4b904f5c50014659a5ba667686d451b21ebb96f2e6, 0x47eb7d7a5ab2eec911f800a32cd1712e4140b99899443c6c791fb16b8c7999219b47e0028cb345c4b90502e6626512cb5c6b8a2f05f325b8c0005f0bc64b724005125f2496e4000a21594939625eeba87baf700148e8fd1b, 0xa328fe8d2e02c4439732df5d96a2d6926a4747e8e32f5dd46cf0d8f66cc58cf23f001692922ee0014659a2e247e584b1512b3cb99900a047e00177523a32cd1710f85c8281735c75ef67d89944b91716e4b2fb4678ec7b1e, 0x61ccb970a63b66069a001a001582b201a0340028cb345c48fc7bd1a5c0584b1512a44b984eb1e1a43518e3135d6cbd901e71a80028c9625cc584cf30eb6499834323b3abac0055da2142c345920a6bad90d214301a000334, 0xc4d78161a24238b11630342810da1a5c043ad7adfb5049ad6a3fb84c5ad9b2f65c6780d00063cca6d5a9e61ccbd32a3f000588b0af062658e8908eb58b80875af5bf6a2da126b5b48e8fb1643169ee10d465eb94cf111, 0x5bccf800565a2058974b2165298ca1b0e6402f19a000b80b90b0d121ec58a8c8d45c4b987c0d7627706d0d1b3c2be97e9e40d167175800a24284f0d9e140c4d900d747e000b0962626069735b6a321a6d9518b561ad9f01a, 0x47eb80872183c34709324162942cccb01a160008711162942c00162b6c586890f647f67e85ade5e14641b51847e000b0d121ec58adb23fb3e23acf0a0640bad9f0d73c8c4e858002c258adb2185cacd0a3320178c3ad80be, 0xa44b98b19e113abf58231e2863498e17c640ca0cf0190a8002b2d10ab9576af561ac164973b1e0d56d974b0e65c98c2a035646c35a0ade66a0654da3e252b8589b1139606400565608c1000161a2423a91d1fb4e58adb5bf, 0xa343dae28d563e2f2d1d8f650cac6b94453cb89a010fb56b7d940002c54685021b434b899190fb56b7d94000a314647bae2b877017189c2c60002b8f62240028d0540ae0002b8b95c0588b092a1374488901aa17686d4034, 0x5d635e90b13650bdd1f596b5e002ce08eb3767ee45a400144c0ed18a37670000573c879000518a3346ed0d23a3e58ecdd9f1a9721942de5cd4846ba18b7eb9189da72c2792c7b34602518f20005bcb9850521001464b12e4, 0x28d679902650016a0870bb63c50d8c819032002d0961a24278b13201796940c88f032000b088fb576c85d800acb57a881615d25884785561c9942b2635bcc345daf121cb804f3201aa519a088f00015e8cae21ef66ed20d4, 0x1423e2cf2dd6405186a8bb668cf800304610ca90c33400058689162610b9adb09ea32bf6d3da5a3147d900bb5d2000a1961a243547b5a84ca2ecbcb2d6216b45d80013c3d8b096203348e8fda7b6ccf90c519b1ecd16f301, 0x21eb9290aeb000150b0d121ecba4b10f8b3c282d63201aa50c0d5bfb436a05d97ba36c797799d2fed099499bb34c602a000a30586891621aa2ed82334430519728bb0005868908e0a806975d0b67c068005182c3448b15a1, 0xb3cbbe8ddc1000680e51cbb5cc88bf2e40d9479a15b400166ed410fb580002b89f61368c878bdb502e84e323b4e002885655d0c2585aea174c240030c5c244ecf000a3144e8d2e461942c00162172cf8000571ef66ed4054, 0x64b462d5afe63c512e500013ec8591b241ad6ae8c2e31a97180024124e902cdb2f1ec27069dc2b82b8d7cdad6280018a5bb482cbd20800137468e51cbb5d6d191300b476d8cd5a1b517044e0d3b856d00009f1acca6e1000, 0x1397117f0ba65ec52e5ae3b56bd00032566e796e58002896a587dc4000c0acdadf5e8bb2e20f8b52bd0005b4137468e51cb340c02d1b2fb6c6698a5a81383d87bafcb940dc1b8002fc72ed0af22f9706e30bdb4698ec7b22, 0x5fd4685d1cb000c268d0f6b7f6857959c5c827d0d17e606bf9719e1b56bf0e5b11632c52da324b6698d94b315365f80031f65c796da0002f879588b1400034ee11cb00026e8d1cb3945f81bdb45e80dc00322604bd07b0f7, 0x1acc64bf5a9b8cc8c87b0f0d41a800510acb572af2ea174c2ec92e70aa1a835000abc1a869b2e640c44f286a000c24bf5b6a343d97209f138bf8e5ae360d6ad97a40b696cd87b2933a5219117e0016b5202fc480002cd8b9, 0x5ce00196b1e3c678c00057b7e7217333321f6fad75bbb5249ed68d567a904000575c969ed60f6a24bc83529b2fd6a486a6317a9059886a001468698d6536c004e5c25360005d0bd680a6c000575c96b04e0f6b4227c1bb21, 0x656b92d1a1913e2f5918bd0016d9815240accc9738000af6fd74ae406f48e8fa415d56da9232cb3e1a41b5adb90b9d208000ae7228cae11f16fd74d0b06e43d765a906d6b57386b290c69750000aec899e856b66354f1b11, 0x482c2435000b7e6699124100015edf9c85d2b901ba411ec3dee1ae1536c45202e75cc43ee22f461e66ad9da317a2e85e8000ae9047b8f6b7eba57203739170d70a9b62290291d1f5ce43ee22f461e15ad85b317ab9c002e9, 0xb3966d7612a6260d11f2e25f43e17a000a3144c352de5ccbaedfaea00146289b3e5c81a8350000af678350f80d40002bd18a26cfa859135c9678351485ce43ca231a0d4002cda9b2fcb9c00057a3144d7250bb3c44c350bd, 0xae2805f19cb96c44ce0000af48cbbd1f1403decd854b4052194b21432666925a3b3f726e417700015c7bd9b62649d7ba3e6660017659b5e843ece12a1f0bea8da3e5c2cc4d099d17cc2edb2e9b468f80017b2fec8d85800, 0xb40520bb869b50c64bd17d6525dc00057a3144d752e21ee3e2cdae15ba1517252166635ed01482ef6a095927b5ac58869c9a24c46e29e35ff6ac958000af44c7bd9b0a8b905033b65a4aed599cb46cbcf35cb64298c95800, 0x33a66ad0b17b2479800519b60c3170b2522686d78324068666d09e600015ed790f6516eed4dc8b2d46cce0005d65e8be8000af6be8c5131ee5decd8545c8281815b617d68cbd0000af46289b3ea16b90958f71f0ccd708d7, 0xb80c241ba41633686c901e00015ed799cb362e6e00f71a6a6c4e309606bf971aea483686c901e62e784ceb2203c002af563ac23dc5d09e5e0bf19883503c67587b2f1a6078005ab63e79ad9aea0007997159eb1ec910c325, 0x1460f22eb1a8bbd893333c80002b8d66660028cdaf391686ce51b2fab780f035b2563ed533053cbac0005706a352dbb0906a0002b8d728ec2487b28b880d400057b5e07ace5a4b4370d20dbc61207800057b5e0786a5b7, 0x16ebed9e5cc278ccee6d0b33e350cf8000af666e68000ae3e2e6000b3772571afeb5772c000571397240016117371000120a24238890b7b36c7cf25c5ab96b6d05a7034bb0bddbe00015d32da700015d74da000015c4f55c, 0xb2743c0b1ae0275c687506a0e67e54c391609712eb917a36c89015d20ecb9d90cf2ba0028500901a5a880189a6e05287d0ea0d41d458ca518e45e8dbe672cbace0b7a25711725cb2bd4256599fa2267c0033965d6711d262, 0x11c4485bbb2b376c97f8d43c8656e292bb6623c2a5cd65a23c00057b9b73400519a3144c5cae924c0d97809bb7ec445ddcd00015c6abb2001035c88b067200254c3932098800014030024a792401a5a880189a6f1e86350a, 0x3ac57538a678c45740000d312024b5100a6e0500b2289127588e8131447a00c1f3a1564e879aeae341e3d0c64faf4a310c125af95fa98129eed45615d83a9899c88fb9d6f99731032c574004887a22c2e7000a1f4389dd12, 0x3e65da10c4b23a4c1f515d0000340a01635c06009d71312400b50091447a0aea7a1915b9da9811f4f9451000012050098a23d0060f980d2d4400c4d93a6e058d715d8374e938a6712d188ae800012050098a23d0060f9816, 0xb88e30cfae450913ae5b272bd424cf800a0d41ee78b7a244817cb10b388e8ed2fb67948d93b33633741938002205f1725d0000cb98f9dbb9e00288565718e30000ec16ef45975be672001cac0b160988000ac19025a289df, 0x5d0bc486ae8001441db32700159582b050000500c016a140240696a2006269b9aeb26288688b82baea8eb11d0268a13d47a260fa4f409a7ea49133c49add224723d2b9d43eb8d0ea0ece597310a24be52ea4b32d672a8c22, 0x1442b2b88710002564b676d356725d176c0025b4ac57574400326666aeddb0009753995333300135e57aa664c0002b8f75e20002b89813000067d125f2bb6ce1dab88bf691b05494c9d74284b92c0d93142284002b2d10, 0x7763b2892f9b3876ae252360aba04c2f1b92bf181a3b2bcae84c00076d2e256dd1ba574e6baa39a73895d2ba00174a5c4adba2af962ce69a6a8ee980095f2e95f5d20012e256abe57c001db2ae55b2be5d551710e315c3b6, 0x7ea49133c493035ba448e47a573a87d71a1d41a839428442617688e2243b05bbb2b36eec6a1bc2576841a1da66ebf6d8098000034c48092d44029bd0a028058d7593030288688b82baea9144891c8f4ae711da1f41a839bd, 0x3134dcd75931443445c15d7547588e8134509ea3d1307d27a04d3f524899c723d291343eb8d0733e2622f28c11f0884c00033e0500c016a140240696a2006269b9aeb26288688b82baea8eb11d0268a13d47a260fa4f409a, 0xa7f500678000280600b50a012034b51003134dcd75931443445c15d7547588e8134509ea3d1307d27a04d3f5249224723d2b9d43eb8d07130482df5121d82dc67bbb5ff088c81db11f1384c0000280600b50a012034b5100, 0xabcbe2920330a6bed9b09f0aac8c19800672c42891073780000a50f0260580480d19f50aa1d44a1c5aa835071d9448902f94705092cafd320768af45ea124ed1d2fb678334cf800b36c269a0b95e7670c8000977518a1000, 0xa12484843150aa0028c513a162e4b096261ac3ad92630a60028908e2242ddd959bb64bfcf224a4b3716ae3270340cc0d0000af44c5e8b961266adfdc0b362717f5ab64a0dc7b8f639148e8f97e622b84f28330660028855d, 0x2416f80d01a0000240696a200626c981402c060510d135c2e0aed0aa6eea9144891c8f4ae727a0271e9339307d27a08ea62ae226a249811304520c9d6248fc0cfbbbadd43e8750737806883aed11c4485bbb2b36350af053, 0xb376c97f8d4b8a4ad9f5b061c260001304cefa6311e80aa000069890125a880537a140500b1aeb26060510d1170575d5228912391e95ce3ac4744d50f0275c6875074f55ba3d1304cefa4f44493029884c114832491f8055, 0x1a22e0aebaa451224723d22fd41ee709811c448760b776566ddd8d42bc41c29d092424218a8530014484711216eecacddb25fe352e292b67d6c18717e00143e1cbbb1943b20eaed11e6599708f000482df51211c4485bbb2, 0x15c5d108000bf691a59494c9c47800012034b5100312050098181443444d016a154dcd7593170575d51d6034155144891c8f4ae750fa0e260479bc2fc14c83aed0a60000a50f01a6240496a2014dc0b50a35d64c0c0a2, 0x14280480d2d4400c4d93a6e0528781635c06009d0ea0d41c510b81a23904d15d754474eb228912f4ae701ab0615429a6229e526943f5120e1c760b0a25021f688f3b56857c97187232a0e99532169892da3b3ecc88401a, 0xb3e7905e97a0a6b881b0ca0015c4982714cefa6191e83023e9f28b00000240696a200626c9d37028058d70180275c51422d837085388a200143e87506a0e8d91ada15f22388959bb3e7905e97a0a6b881b08f0005e978053, 0x6446f0869e737ac451d0000af6ecde8000ae5f0de0005c54641a51806d67c7b2f62f872587dbbb661ad8fb2b33c79d9797c0016be8c12b2f4bc01b0340d61a59c19f0016be8c12b2f4bc01b0340ad6c1991210002388959b, 0x646c2d74b2b5c8864950000ae27d810000ae34d7c000b424ac1a05306e1a998b020d21ad0d21b632ca54f2f300064291d1fa488e931000195722cfaf147544e8c5af4768e800057b868ec005122c2791720bd24267c29af6, 0x5c8790958340a60dd798564cc8f9889e3b696cd1f0002c3686ce2e447d7250cae863ebc9d923e000586ce2e463cc8d7c29d538c089532e24a8f8002ecb36bd087a3e5bd4668c03466267596db3b60bf6ce12a5f4b84f01a1, 0x5d2001902e4b80c2cb09621a9449822ff178861322e05cac784d99e2236cd8e31b5c21ac6c2de4c80005c9612c4c2185800a1f43a835074b8974c85b24c4586d0da3b38b911f5191a8a70ce2f400015e90a9c000586d0d9c, 0x6160d689b0d000641859e4b43671858000af6be8cdbf5cc078a3835613692e1b0b00015d74947b6e51c00161a242384dae02c4ba68c5191a8b786bae90005868908e136b81748f6b7f6a0bd9624cabfed5b1e2861ad32521, 0x6421b6cd33a6720028981d0714619b800256a71752ea000baa89d9cb496851d5c95c6ba80030db5e078a3aeb66566c892f1b9344973b035fcb8d9b2ea5f277891bee5d40002baea5d40002bdc166c0006a19c6640000f5af, 0x1760002b819032001755a10694668c513224bc6892fcb8848d723ee5e6776d82fd60a00095daf5d4b996f5bf5e25f6d22ea000ba895daf03c51d86b05600b904759c67347a895a15f2860cd12364afb8ef2ea000162ce337, 0x628bf988dab3cec94be0005d546582d9b6796dad05a3764ba11f2f2166c1400057b4aec8005a106814e8cd18b376a0bda645e615ad830d4cd68cb0d12b642cd9e00043486d91b0d00166e8c5135c80645da644c80002b8bb, 0xa3144d82d234c56dadf97a0a62841b0ca474be6cfd12b802e491a1ab965f1f72fe5f077a5db0500015ddb4bb001708f32deb6d466d821b5c2ca59229e332cc6d083476c0028d0f65e0b897b519b620d28c2f9a26b904e17c, 0xa140240696a2006269bd0f02c6b80c013a1d41c510b08f4319e8c885e8baa8cd18a26c143533e2ee484cf8535c8c881a0365e6868f38ca474be6cfd234c4bf8e5b2fa2572c91af8536fb8f31de1440002b9e63cc00175519, 0x228731f28a20000528780d02c6b80c013ae3438c49002d541c04d37b274280d08f1449e86456e7548a24447a5e84c133aea7d30328c9e8a3111a8998176a391e8b050d4cf8908535c80d1798ca5f34489181a0000500d08f, 0xb360d05e85347c0028cd18a26b92d0af306815ad85b15fb68e853b24cc8fa9a2f25f8ba2d6d4066a780f00000ae2e84e323a800002b8bca680002b8bea14002b8a2845a2c182800a6674c8d53f90a632128fa2c8f9458000, 0x3bc5dc0005714079800262b6148e8cd18a26b903517733e14d9103406c6f0f3a1a474be6cfb115fd72c91af8536fb8f31de2ee0017459b39772574000b39692d0908b928e97f2e8000988355bfb6c99800519a3144c890ca, 0x27e79868a714fb0763fd7545042c000140300240d24d30a0340b1ae0275c4c4c8224877d1222da510763fa674f50c8f300047d44931523a3346289ae42ef6dadf9e643414c5083637879d1d2f9b3ec46e5afe246be1f74bb, 0x2d542635cd3a149e81f420884dc41582b000b616ad08a14001668b29b2d4c1f3350015742584b0000240a0130349080681635c6248016aa0efb62992020e730b24838488a17e0000120500981a4846168781802c034c490b, 0x47566ee4d234c56c0cfb22430bc4be2f8652bfae5cbb47cbd9742f9a2542c0481a14e6140a50fa1c034c49002d541a83bee4248210a413824b157e192096cd684bff2784801582b00014ccfd19a300240d18501a0500b1ae, 0x58b3759ac6426099dfb446240730b241866a000e79f6856cd40000902804c0d24230b43c0681635c060c496aa0e34538a7d66aa321cc640027a223001001590008010010763fd75450cd40055bac606c0d800a3346289ae4]
private def sub_c_0_1 : List Nat := [0xa4742c0b1ae03004eb8d0ea0d41ccf8535ec5f19134237879d7c29b4312ed94b385c266485bee0565d10920842806d7e412324004f328c52d44566b354f4a0a47a2845b084008000120500981a484614069892005aa83c6b, 0x20028982d07a3346289ae43c148d3123e4cd6c28917a33e14d7b3220680d8de1e74348e97c801b3ec457f5cb5e8be241afc97676c008004754668c5135c966ee4afe5e28f97cdad5d172c0696a2006240a50f2ef449315b0, 0x29006c000572c766d6f90f0560019cd195cd6868d81b624cc0d0d8f6440d40d8000af6868dd195cc06ecd3191aca7977b2234244d8081b00026e8d1cab436a07b59c5c97284e01b000034c48140260580c0090349352116a, 0x5de2e6e62e73cc002b8c25448ea86441783699ca40001f4591f290b000baece51b5c8bbd8103500015e8cae667206d710f7b36351945a2b2cc4e8daf70360002bb39a32b980d82b17a0cecd8b9b8034d8489c334c1994b22, 0x3cc4fd0980089e9f6294823be7980050fa1c84509d1128e00289858b3947a8c341a416699d02b00067e8c519616799735a105651ccd08e03b6917ca3b5c77258051e210c959681f03e002b0d6303e07c002ebb5f6728d9e4, 0x2804c0b01801206926a422d440051305a0f20d7e1db476002cd8012576bedf81b4c4904cd52301a6240a01302c0600481a49a908b5100144c1687d075c8c0289d1e03eb8d92af805651d09af4906480edbed428001753ee, 0x35c068c28a72d4400c4a4214442ca41d623a93687d0ea0d41d1d2f9b36851815cbb92bd592b14476a797a192096d0509a08423445668782404ee0c2678730713d1cf8c81e0003620f01e0002e37fed92018780f000006989, 0x6788500005761884c000e21c8ed43c0008ec9f53d43206a0000092bb5ebac1ada1b3946d7217d5dea7173b320020000092bb5f6fc0d8351941e01a8000f14483c0000024aed7dbf03698ac7a4133548c0a01601204c0c00d, 0xa8cf850adeb9a4481a1e45d2cc42b5a05d85ed8f21411e8ec76387b616c85bdb3032cd09526730b43a832cb1a14263f93a20c9ea1c8d0000bb2873d222e891c93a81a28ee88bdc5b26d1eea3b0004f88542247600241bc6, 0x136bb05db312f6c442b5b04c8c780cafd4276cd9a33d42823ced23c4763b1c38d0a22b3684d0a278aea330c80280000681402c06009d7135c5a8801890120692110b144935828351821e096d07a1e006d0d9cb89448538b9, 0xaf6f00d0004c548ed0019b7e0640005747e0640000d0280580c013ae26b8b51003120240d24221628926b0506a3043c12d7ca7a13380130a29ca41d623b43e83507b436705cb3eb887902a5a0a24b7850dcd2254641a2e9, 0x290284001c84ccbbe8d94800014d710341a0002cdaf10322857c33a2f8cdc1981a142000892f94c4ce2d6d180356bd9ca41b7e07c508000ae58c0d000a7e0400a0000020500c8010000640d0190000685cdafa274600d000, 0x5bcbad9b0b90016846859c2c76a2d61ca6322ecbeade2c60028c9e01762ec000bbb402ec005a1b3844a892f2b88434f0317256be06a1630005e8680d00002845e8a10008eace1e417a5e8680bd000066cdaf1143670682e7, 0xb436709597d5bc350ce17d000ba4508a100098a91a3f5389a0f4c625d200288565734a700028b4d6971254a347e0000a00939e45d1d23b0005b4813ea4740005097a2f4000b18b92f4002d08d0b3966c5cdc05e27817392b, 0x2c60000a2305063389e81700203683009328962408b83309352ad728428ee3d9301888e8b41f377031850ccf4415d0508001436845c9632fa0d034b31b60bf574c6292a7345080017258d35a68338ba400510780670000b9, 0xb96b918051e5f8000bd56899f54a83da11725f6ce0d0442790f00341761a54e5c40a826ee6b31aa6876893110ac44996db367a88e642d61e28f263bd7542bdc000571e23c40016830afb1778004d69a14e2e900088135495, 0xaa61705ed9b5e24480cd2300341a83d19b621a68c266662c8a898d02f8bd81b2185c8be57c29b37b724de5b95c2ca53c30ba1331d481c03530bd8a000a262298330b000b58e137260c002af08a114002ae85c0b80005e819, 0x622861929a017cb885f0002f49d6b44cfaa554c2e0bdb36bc489019a0eb900d2e7b960dc19af56836b93c1ad61742669ce2a14cc01b80060d3995db300012be6baa060c00289d68a0e6b550cc7114c18d68002f55a267d52, 0xaa405006d07aa6c5095ade5c4bac3458fb256680f01b5f29d41bd135c607ee4af86002f8159ce4ec6b54920e8c3178fb82b00142669ce2a14cc0d6800a260745f51865e0e05f000a261600ed1db3947a8c5a1a40c928cd23, 0x24173dae2a800015edc27800166ee05c9b6872d979cb0005ea89858a30d06cd2760015782f05e00157811823001578108210015743286500133e832cc5533293a800a0cb2e67cc95500dc0017a17b66d7891203298ab44cf, 0xa300768dda1a474668ed9b1eeb88bc2e31380e02c2c45acc4597b3aa3c2e8d059a682c95a02805247f50746d500002724b854aaa4002235ac2f6cd912a2445410afc5e208c2f2a463e7393b01a3976b44527837a70ae842a, 0x588b58780e56b21b40055e0f816000513a314644751203b46c1c51db42be69185824b67c7bade5c443cbc5bb61ec4597944340c881c000a274600ed1bb434742c519b363dd711c85001b0368d3682c6da031a33616000513, 0xf80e06a518114586890bc11cbfc4f00013cb116b0584ca7f50738111c0001c0d4a302282c51a5c0584b110ea241b5765a824d6b691d1fa38cbd775b62f0860f0ae55e0c4d8b11133cb85870d817ec843e0000da3d836800, 0xf80e06a51817f68e895c55fec12d58d81ca78ca25b36563940021843479d8f32328898d988e5000bfed5b08140868f3ade63d6c035b311b00003e0381a94604f0bfa257145e2ff13c00045058070b116b15e2acda85f800, 0x12b66aaa4340001c12bf98d3955295e000abcf94c66ecb1c38cc42ac002ae8710e2002a82ad54554667525a674fc678f0a8550ea214410280db21520015744088100153e73d48a93532a514400156ca90f00002799032f, 0x3fa0016b4d595accc502de1152f16815695eb0a661a01ba7ad63881406ae281b649f63c0f5800989406a91eba8d54e685449e14cc67d43a847ac00551aa554e782de558a94a726d71d1785a1eb6f91909805d7d600c209eb, 0x2c86052a4542bc002b00ed1da000ab2a59ad3955f95600131a572bf2ac0016b4d595accd932bba30228502de2a52f1682c2a2f6cc35b3d662861729569983751195e3d6a3d480cda10f39c71fd29d2626812d19a002b1a37, 0x5d84050c2e5252bea8c5b3b3e784b1320140b7835b3d662228a94bc5a0555610cd3f27f27b4fb234254ab2902bd31a682c7a4b4fc67cc4a8551aa1d4419a0028bcd595ac9999b2f55e5386f4cc720e39118ed168e96654ab, 0x4695d9262c34487b2ec2024a57d162978b40aaac2a2e5795794e1bd332653904462685c0e474a590c0be82e0002634d058f4969f8cf98950aa3543a885780055fac25c0a90005ad35656b3364caec9a32f24c586890f6, 0x5892b66a901268dcce1b3364caec66952a113d4ed170aa0ab5512ae29b54667525a7e33c78542a87510a22c710280e74b6754aad8a88e10b72fa5cb99566b3877a9016945a4bcab2a87312a1eb7cc28c66800a21595c79eb, 0x1469d01144893c7682d800aba08811000a21595c99700002a4634ab1de0004f32f1ca4983e161a243d81c0d4a30228473042c4c210c2e5252be9902ffb5678ed9b2ab3e784502de0d6cf598a1a646bc06c33f5d84382c2d6, 0x1bd331b338e4460ec5a4084a90264311d168002af03b076001979262c34487b1295f45896f06bb3f2b66ad5055aa88a6d5199cd9a92d33a7e33c2dd42a87510a22c75713a67b2a556c54470cb9732da1480b41dee20b8090, 0x11423982162610861729295f4c817fdab3c76cd9559f3c22816f06b67acc50d3235e03619faec21c1616b2c495b354da37338616e5e1565a0b0a8b8b49a13355794e1bd5466538e4463b5c83d024816c00533a7e5795794e, 0xa674fcb51ae6c483684097692388a235610216c0051078651000560ac225c4b8001ec2d268cb355a3751195e3133026694e4dae25b303b18c38a3b3cb450384002af55d3405a00019a279978e524c1f0b0d121ec0e06a518, 0x5d84396b2c495b3542d9b9592aec41b266e870c2d80019a394b087c0703528c08aa24239821626108604f32f640bfed59e3b66ca8930f6b3e784502de0d6cf5728d8a4947d7833f5d84382c2d65892b66a85b64c70db98e1, 0x3d616c0014475e0a4f5800aba0a4148002d4d8906d0812ed25ab0e23b20029fcc3168558000e21c7414a8800ac358cec94d0014ce598b41c2000729620f8279901610703528c08aa24239840a05bcc11979261ed67cf0af0, 0x1b2f95ca14b3860005a4d155a3766838929c334000e52c21f01c0d4a3022a8908e608279979261ed67d901621b14928fb08140785782ec21c1616b2c495b3546685b66670db99b41c25a9b120da1025ca6b492a2558d71d9, 0x1693266894e1bc88dc6bcc23a70c0056e7683e8b21817ca52c000a05bc3341e1c3296764fb3e96bc1041e00071224051be53860016f2a63e470cecb437ca0f01e000a4a384a58fa25ae52188a718824d3d44a3b2002928a3, 0x9aac987b32f252be9905ab3c76cc502de0d6cf59883c18c3bc7115116652dab0b4107345568dd44734266bcb4da8a24983c000cbe568c62a23bd308b32962d0e1cd123eab511baf9a13351426d9245440055bac647c8f800, 0x1ca584b1126a243d84759f5d8bfd820d8610784875ab67e2810c21a5e078d72b23b66ca82d93a20cdccda1011c20f0d71b02ad40681ac7078001b9cad1c2624b5320140b781e53f2ac2d268aad980b2441b74078002568e1, 0x106000b0d120702284707c0000f0b0d121aa3d8a18380b6cd03e2df1142382d8000f8cb58f1793c4c403e0003376ad8dd18a32b79730d76385ecbfb290f8001875b268298c2d800070b59624ad1a94602c08a0f827997b20, 0xb60001e161a243547b0380f8b7c41d8f602862ced232f2c603e00063acb28f88321c239703192f23558c0830015958eb2ca3e5858510e5c0c64a18d563cc60cd88e0015958eb2ca3e585852df62e3d8691435c0c619f99e, 0xa3ebbadb1e12f086189ae553c4458d06d0000f01c05b5c94868cd1817f4483e5c50b6002890d5a434668c2ff608c205e5ab4308699a5a3646a786b2635c2cc4cc9e1b421f00003c2c216ca30d65bb466cd2e60f8c1183a18, 0x5dabc87c125b8f67c368000780e02dd1a2c250e8906da32b797307ca442758f05b0014668d1435c043987926a396a2dd523a3e7850c2ee62763d4f3210f80002dd1a07850c1c2e021cc3c9351c2c344a8c0581141b6d4523, 0x384dcc2d8000700f02d962a34b9036d186182fe890f6b8a3543e2e122620d712f024e0d2cf83c0016885032b1060006b09f6541f00005b2c54681e038a32ca2890bf0da3ded4ae2b7643c36800a25464b151a5be43c86ae2, 0x5f2bee8d86d0000f2cd89c1a77097188a0b03da890f7071466cf2f05ec0dae85bb0b61f00003cb363dd848385c827181afe5c76ac69bb61141607b5125bd6dad821b652a799883406d686dd9785ed7402d86d000b116b1b3, 0x7966c7b0f7070b904e3035c6bf82c08a1756ac36b2f4816d2d9b0f0f8bd8e485b0da0001c1ca33a16d76af23ca5e19287c0000f2cd8385c827171afeb562282c3036123da890f71a7709db06d0f8b8acf2f5ba016edddad, 0x5f82f6cd8194ecc7d7201a39d724ff05d8be0e0000570380700003cb363dc7b5120db666db8d328b6e01c518a32b8ade5bdb6b6840e51b6240700003cb363dc7b06db6f448a2db8b320e0450580700008805825016c2c000, 0x70000bd0bdb36bc40ca62ad133ea95075ad32111aad9a0aa2aaced9b53b95b2a90393555e4e8ab155e6f03807944c365182f81a19ca4103e9dc0e0005f82f6cdaf103298a91ae4034ba2e485d65ebfa5d9ce3fd17c1e000, 0xa4733d74d6802803683507056a701ba7551619510b485f28880e509a140e01e2e40357257f0585f12ece720f8c3178fb83c0002f6cdaf10325f01985800005006d06a269d83651817cce4e720c8c3178fb83c001322650b4, 0x7e3084bb08e000488ee3ec1060000493d3b828577814460a0c67017002035dc39236a55210976330fc43e000266319c906d0005ea6780d0124c0622e992abbc1e13318ce482d8002f4024980c45eebf05ed9b5e24480ca62, 0x1427709e8090f824c53bec0f80000493d3b8285778ce028a0d181630b605c0080d0da1f04a8a97dc468aa41a39e239f61b549b085f89760f8000ee0ce27a0248b9cf02e0040688314f62526bb802025541a307ef204aa18c, 0xb310692859711c0000a28301a0248b9301fc1f0498a7af0940c641b4509624487c0000247f13022e051418ce002035d61b58368a1e941a18c1f0000145063389e817012771180a12c616c3e1171fd06cc64818f69342d800, 0x82a2740017a99e0aed097d39a0d034afd6636c01580099e034048c40db48c159ec5380ac0000101a0246f8e47702700001401a8a0eb07c5063389e801012238e7c4b4a0962063ec2665ce253ae12a2380001401a8a000809, 0x5e80693d19c16c3e00911c310368144507588ea8302e004e7d877d533d282585d3031f61542e6271d897633118815c1613d48cb289e0005ea67d06b422e4be8d006878034da066259ed84ca930bf5679ec13a27800565, 0x92b188158a0001585000a10012051d198842280000140125a0d5c213188e84f8000b61f06713d02e0500080d012474eb22811c5a0d5bea13c960b9aef11c001d8bae1c82780001401a8a02d8ce0122386209eb30f485488e, 0x43d54c4f8002f533d74c958c40ac158000b61f00a28319c05c0488e13e280499cf7586d610d3a330574470002f405c0a2830b61f04709f19c4f40080d0122812818c4b103210bec2344ceb89762e628667bae12b128622e9, 0x2fb67068034044790f0069690d4ae2054b9acc68905609444996be1b50198e3c91174002885657462cc0017aaa427e3126b53954d0ea1eb423297c8a00005e84fda12fa7341a0695facc6d809f00154a919cd3d83297ca9c, 0x17cd80ed82b0002f6cd8195c8068490589902fc660000ae24849000aba18c31800aba0f41e80099f5a0048a730b419310bd5f86fd21d9b872eedf4112a244bd3b1cb1782fe640c300015c660bf00015c618bc0005ead08b9, 0xb0f5ec618002f405c0488e49a29cc285b0f8051418ce27b41a83c813182b12c421a755c4bb10c39f5a267bf12e62844e02b141255e526b5382cc5d5234c42f57e1bf1865941ed9b872eee121120c74486659c4ec1b17c93b, 0xc63517201ab921617f2f89762fcf8cc81400005ed9b2254497e59c4ec1b17c93b17cd80ed8d4001442b2ba21a6002ae84708e0000a00d0568a00488e14e16c3e0ce27a05c00954218e484f095ad23480016d31914466000, 0x4b0349f88a02e705ac889f13e000bd01450605c0488e49a0aceb4514c429c560cc30a16c3e13d19d33d35a9c07ad482380d0da005142e983473d2c5232cb5a05ed9b5e2bf00c91da0d41df89731402704f0d337f0e5ddc23, 0x341a83d6899f548b289f3e6268bb1fa13c6d4b9c327eeba535954834a7059d53415191fc93b65c9d8e5a7843c48083c2313e00291ccf2cb5a00a00d0568a0eb13d19c16c3e00911c29c3681749a61541801199145280ac, 0xb656cce69ef64132aae30da14cd284cc95ac9b66447993124c502ad48e91568cd6aa6f3d618e417e27c005107722fc000571ba2800017a17b66c895125e2bf29181401a0ad141d623a4f46705b0f8024470a70da61541817, 0x7f6f426502a416225bb8d2001574448890015781502a0005e8048170b60ac0a00d45030eb44cfaa44f46707c11c29c36a4d30a0068389fb422e4bed9c1a00d0f25193c02ec3486ab88152d05cd6634482b5b0224cb57ebb2, 0x1875a0eb08e49a1f1418ce00341e311f31345d84f1b586434911cc85ad42663d0a355328690002f5686ce17d3c1712890b91760d034b31b60ec99055c3c8152e685665b6cd9edb2b40342b40143ac4768347948a2941d984, 0xb9acc6893110ad6c196bb2b66c819ed5c66834974a6b4db0694e4c99a154e8526c542899834d9870b14690002f45f6d08340d36705c9e43c0152e6b310accb6d9b3db89448895a81763404db1113e0240b85b05605006a28, 0x5f01b13812f65ab92643e60917256b4b67f4a84240002f498a67801a0c905374ca5227061b0d40005e8048170b60ac0a00d45030eb44cfaa44f46707c11c29c369850036845c97db383401a1e4a327805d8690d57102a09b, 0xf82385386d056474eb22818733c4f8d24c4122311763f4278dac3230511a23a50056000bd0bdb3644a892f15f80653156899f5480680914e1b4c2801a0eba535c1a53873ea983d486d7c6a5af24267c29ae22f9461a1036, 0x894fb0418952e6eb86a00001a9f404a7100341a0d07c39e27e330d200148cb889f0005e8049aba0ca38df87c11c0000080d0129c53ec360f80000080922e3fa0d05b0005e945a8e166120000145063389e8170020340485b, 0x1aa2cd458d68341f0691cf13e7de320d200005c0482b4e20353e85b1a20514196830a6ac6a5728963580017a02e02415a7101a9f42d8d1028a0e8328e11d5c86916830b12c6a0d500005c06a7d0129c46713d02800528258, 0x99e2cd35a8b3d88222f08e000034e9a62a0c4f4670172823442427d0129c40a2831aa1f0c909f8a1139280d500005006a2823474d4193d0125b450c1b39e45dfb8d50005e80b80d0569f404a711a25040a28319c4f400d06, 0x3dedec33800aba19c3380002e02415a712820514180d2d06147f1ab1ac4686958a1aa000911dc106fdd2c1f78963480002b0123486a9681fc238470002f40346911a3a748c0b82b4fa344a08ce27b41804bf73b962ab888e, 0x280351411a3a623ad0d9c172790be9e00a97341a06966215996db31a1464355c4a242eed83b26415719a5a05fa8628313d19c0ac0b9411a21213e8094e2a0e321da41b26c8bbf73b8822c50b3ae25d833a9899f32838aac, 0x1a21200a1763f55ca3220a16635853d891ae3600017a0ca9d5a6b48736e903a0d70000240b80d0569f400a711aa19e0d1cf0b6051418d4896358000d502e02415a712820514180d45019ce79f3836632c047b49a19c0017a, 0xa83428c86a1a25046713d02829d26d89b015a2678d753839456258760fc45d1dc0d4002a955343a916428e50005e80481701a0ad3e8014e235433c1a39e16c4717db420d034b31b60bf45c9e00a83428c86aa0c4f467141, 0xd2cc6d83b2641572d92fd2256802a0d0028a0e8386a1a92a625b3c3267dc4b0a1ae5191f65713b49741c4ca7bd01c5a2065a52f4350002f405c0682b4fa00404a711aa19e0d05b11d686ce17d3c17101a0696636c2d90b9, 0xb8968198d12b60bf50c2e51aa19c2dc1a39e3603511d3ac8c061c661ac83453a4d070fc16b0f1159425ca960056000bd00902e03415a7d0029c46a86783473c2dd0627a338a08d10901f0475a1b385f4f05c4a242e45d834, 0xa835c338002f41a57ed23b61685988340b60000b80d0568b404a243be4906713d028004c28a749aea6c00e2b225ccca3f1090000bd0145063389e817002036835070120aca08d14e29f42408eb422e4bed9c069464f0069, 0x1523920d5982609c69d16d3186d46623a7586601e2204d419c1e0008ec19cc08670014fe99c163125a8d756e864ed4640670005e80493000333c1e2e98ef05a310672fa988c103c00133e8cd18a2616cb29e91727814e33e, 0x2803628bea4aa3c1c959312a350000091fc5a02401701a0ad16a240289412c08391230c0018c4742e80001701a0ad168094480053506aafb05847000abe6883500009005c0682b45a025121df248051418ce27a005d48c6, 0x1761a6e2054b4026ee68b81c8cc68931194af482b5b0308bdd96bb2b6525ad9b204968199ed5c80f10d1e8d500141a83da11725f4f059c67d7102a5a0a2435c890b347122dea33c1aa00004968896351388d40000247f168, 0x120ad121df028a0c6713d01b4181e1681fc6ac3688e99e2e8618d4af028538ae95df0c86a8d61af2952a83c0005e9311a347ea706b8004c46086b0002f50c80a1d6ad00351680944877c925a11725f4f00d5b383401a1e4, 0x1263125444d18c9f4ee173132eb81e22d090002114823300f00001702803404a830568911684807824c625784a0630560c3b314e81580009005c0682b45a025121df028a0c6713d0020f04b0ac1c4351d483c0005e824017, 0x2a91fc911dc89efc4fd08e0000512c00d4a00ac0b809090238619cf22e89041c7f2669f60603c2121200004811c0505618c01a94004baab3030c0001415863006a5001274c8d228a6eea84700002896006a5005605c00809, 0x75412000017012121268a70289605618c01a9401580111c355d53a946031a3f8d700005c04a2422e73c2424d02896006a5005630ca08d42e6426b4bf13f43540000101a02538a7d86e35000482244771fbc523f430c00133, 0x2e024d598544845ce782b10635cb99095de3600000101b07e1127d1ae0001581702803404a504b0120b41851fc20c6ac7f9124cd3ea248180f084848000024c280d3a646ac98d50000505618c01a024240a71ae469140d5, 0x1ee0000b80944845ce7848056050069853568ec779d34503552a8f6b1b622b93b04e2322258ef000488ee3f71ec0002400930a8ec0b9ab44845ce78140020346c0b5328278911dc461639fbbb0ae42546439289631077800, 0x1205c6a0f802045ce780101a31053c372663193d0d28445d8cc5799044352c10f0000040680975cee1140c49030dd3d10d0000f061d694aa41c0011739f5c50e576b1292441d8bb1a3e00002b02e03404a714fa35232973, 0x15784588b0005e80a13601a005dc0e299f5a004917b422e4be9e0b380d03485b67d7102a5a06636c2d90e53384453aa030c2f91cbb466981d03a000aba18430800a21595cb1110000040680918c25454c1fa6e46888000, 0x5f0cb45b03467141a84a90a14484cfb223ce4497b1bd392be40080d0130b48993318ca0a6e48f24a87113cd73feb169bcac48436c85ba51b60000080991309cc29250014268512133ec890d001a0f07a209db3feb1635913, 0x2c8a08d013ae343c04926146605d44251703444d102aff088a793f81849c0022d450468e9d71216c145c5747509f6b71260000348d1d30300580980949a9085130524a002b8a1ca6e935210b0160002d7d185e2b8829836, 0x68ce28350fa0eb3684a90a1cb2c892f637a7156d0180275c40b5ab648be68900d01236ce991a4508b458125b2649c8a1cc2864fe1141d4e236c00506a0e026063ee250820903f22860007f1172610709400024a06006a2d, 0x98a0a010b5a2860000c00d45a05914013ae200404c221a29c53ec7d86c872ba86a75028c93800ae321451981750ece128d11343b8810cc83232096aba1dc0002b8ee1dc002d7d185e2b88298365f0cb45b12133ec890c321, 0x23a75ac2927001426850180275c40b00101a0248d22845b0b87712730a1f2114812863b8000090268700c00d45a059141272871ee40a7124e000099cc2280348d1d302c02467d42a8751287d0e0a667c00a7a50aa1220d46, 0x3ce420e4af9a240040680916c36c54a504aa3ba169134fa9e9414dc24e50cb40fe0d48ea18a671835e1d2a1c1b60000c013ae343c0b00101309ce79174488ea1143927e9e6081430000600b013002024c2a4284e8910e481, 0x1c8ee07f0d1b1d0889f8db00014c9099f64479c0080d75d0b4631131dc002d7819536b868350fa0eb36849c0a46484cfb22430988ccb21a30bc57105306c0d17c338521439659125ec6f4e2ada03005809b2db56c9289ae4, 0x3d00a20e4280f91053396d4f518814000b5e0654dae1a0d43e83acda127029192133ec890c262332c868c2f15c414c1b0345f0ce1481125ec6f4e2ada03004eb8b2db56c90e4d135c8be68900101a0246d8ee2348b5d88df, 0x4f43b8b41850d4fddf64233ee7e97a1cc43918a3e2671160000b00d0020a20f27a0309f49980925004c2999f84c73d0e3f76c308cfb9fa04a5923143f4ce3b8000092500600b0130a667c0080d3a6469143f76c673cb41f3, 0x3fe1d83ace01b6002af0750ea002af0310620028781802c04e9192133ec890c262b5e0654dae1332c868c2f15c414c1b2f865b6ad92112068be59c51200203683507012b3445d09a14a40e00db11e48cef12805107899a7d, 0x57c49c004e59ac49c9380095b2e15e9270012ba5cabd2260000080d75b08c5956f911201280ee00141e87506a22b2e84ad6a1f66c895120020340488f06248cef12883d0b0998c650236c499cf2d0ea46d800434fddb0bfd, 0x83e4cc6327d4f508a229243be8921396830a3f8350ee24076d1cbf62267de1a4664ce36c0012755f2e4a1aa69ab39089913000abd574e6286514a180055eab8af14500139a6babb57f2d0a18009712b6e911324ea9e734d7, 0xae2006830092d06147f06ab269411d0ee85e99e3246541044c0022d4509f53d4211dc00283d9b5e24497b5afa30b882983637b43a83511597424e12d65b206009d7102c484cfb223cebe01a2f9b7272596d12002034048db, 0x2da63245a4d4851543e000a0f66d789125ed6be8c2e20a60d8ded0ea0d44565d09384b640c013ae343c0b12133ec890d0345f2be28900d01236ce991a45a44c3e42288a23c189233bc4a0143f75a27ce3a0280000348d1d3, 0x860000c00d45a0591411a3a743a8351159742409d71a1f66c895120121f06a42211e0c4919de6c7005fb84322efb892c285e922cc604300006006a2d02c8a009d7101273c3e08f8450753887c0007a0f99cf126eae140b2, 0x123f8b4507a1d41a88acba12b596cd0f43566c895120020344783124677a163617fa1da6e9ff58afde371330f80000c013ae343c0b50eb3644a8900da0c024e991a45a10cb41851fd64dfb2504108e9fb8ee24719611271, 0x2c3503e1cf22e8910e0d711e0c4919de846d85fe98104a0fa203ec4cebd23cc834aa0580000184f0984787c00006009d7102c004068092d06147f06a0f907c6b9334fa9e9120db4a122605af402c0011d57886499c6d800, 0x4a10c0055b2b00a00052324267d912184c56becd8195e25f14dae1332c868c2e20a60d97c32db56c9289ae43ce868890345f36e57b1bd392ce28900101b41a83809a1c04c0c50fae222e88ad9596a58e25093840a09d843, 0x22e73c0080d18c25454c377ef13c8d0b55389a2a9c1643c1f00055d0740e80000902e3507c01099e45c9099f644b8829a62a4600406c222ec66086579b012092c10d18c3888841f14e90d1429c9020a1f81110c280da93be, 0x4f4961fbc4b3ee10c0000902e3507c010460770914cf0755a08b9cfb3600406d070f8ee05a8e610693521d799b0268bb1fa7615c9fb98c2044ce4091189e1842135f69c08c1f0a49d8ff663acd116002ae842084002a9009, 0x2e3500080d8445d8cc10caf3209dc25818d07d1448522a739f408b0000240b0171a83e0084cf22e73c9099f644066d7d18a26b910d59b22414d78ae2068be41b17c5f0ce196a62002034c1043244770458c414f0dc41933, 0x6cbe196dab6484481a2f9670bda8900101a10c459223b8435dc11318c10c0000186e0248b80d770a704a8a90f89a0b3446226001181dc2440248b9cf02e0345a8e6106936bc89a2ec7e9d83f7318408aa48581445486800, 0x7eeee0fd0b5af220d269250000240b8d41f09d487ae20a600406bb87823184a8a904ad502844f3b908a41198226002ae8500a00000b10f01205c6a0f802133eb4262b5f66c0caf12f8a6d70999a46484cfb2243146171053, 0x5f34601b2f8670cb6890010123507c56899e040878432262d41e12524f0dc080004600248b9cf02e2d47310d10693521d791345d9d857231840a409110c2d7c1182507c00c0127924e000ee12201245ce7817002034998c6, 0xc26fdb634c10a0d80055d10a214005107c410c0017a01205d1202b1f133eb4048a469885eafc1ac596cd81081512489266a2566ac792f6820d80001602f48c9099f644861315afb360657897c536b84ccb2122414d71034, 0x8a2350b99947e21d00017a1de05c04a2422e73c2402b02800406d061ee3e2b44cf20e2d4ca09c21eec5dc176330430631101c56020fa289024d9f80744c42f57e036b36040892663356fe8959264abe445a4307492888843, 0x39e45c1b0f60e8050069f74607709101744812015a3b7d4fb09b1948423503a0001de05c04a2422e73c1580d06c74cfd074b216346b88b2e6425f63f149a0d8000b5328ec44580002e034fd0143ee12015998218fc09b028, 0xb422e4be9e0b380d0f20bb0d37102a5cd6634482b5b065aecad95b36403959ed5c222185af8237fc8d86e2221d8f186b8003b85ce0f8740000248b9cf02e0341b1223b83d84a9fa0e829d26b9216b5e5f894106c00077809, 0x28320048a799f5a0068361e04680ba2422e73c15a6217b66c0811239099a8959ab24c497c90d48644430b5f04609077ced9d80dc778002f42f6cd9124c499ac92f948333eb4001a0d41d1b22283308d371c19943bc0017a, 0x1de35c0002b02e424910d40783bc0017a01205c068362340ac4758299f5a0548d80283c0aa22422e73c24001a0efc5f609a2ec7e853d721ef20918481190ec0dabb81ae9885e8ef30566c081124cd44ac910d5f235c0017a]
private def sub_c_0_2 : List Nat := [0x5635cca0d41f133eb40140020341b11a26707d180f02a8121310bd1ad66c0840a90a44933512b244557c8f70005eab45a12fa7817bd9c0681a6e2485794cc6890a5b616c86c0000020ac068362344cc3a0170128906c0d7, 0x15491111543d02aa9cec4941f00017a0280041580d06c468998d732907d1812216a1d0780172a8025121170902706a10f1f1205dc56899e3206c26217a3decd81022499a895925f21f12540a90a454080002f40240ba24, 0xb38340f20bb0d20d2e2054b4173598d120ad6c0c232d7656ca655b3640294c1a4ba15112ae3cc7fd4247aa065ac3dc0800097b391520f700015c7a8f500133eb400922ebdd3101917b66c892f1a241f17cd9c1a05217387c, 0x6c00024017028034049cf22e8901b0f00202e0cc24dae4fa8080002f40041580d06c468998740283c00b9540128908b9cf09141c6b8b532907c91230020614d5a3b7d425ab956d1a237eb44cf0f9216128d6b422e4be9e0, 0x1ea000bd5a12fa0d034d9c172790f0054b9acc42b32db66cf45d8d0136c46e25121e28f1ea09b0006605c574afa35c0003602e0352a80949a0402402b028004980fe8f69ea544373281f00001701a95404a4d02005114598, 0xb30ea60d07412a38938c4f16b5f0910d71ea9885ed9b2254487bc8b81a43487af92576486b800a328f9335120a64801a2f921e00245c0d2404340025f4b82cc7b800ad141c4d8f51ea002d0d9c2fa782e25125ef321e50a0, 0x12a38a1ba5c226a702e3460c215667a683d318892800a20f7c898002f4988685924cc440000b92fa780b090f00005c06a55012936060ef1de000bd00902e2e0cc014ae412126bea2d024c06a550200ac00d06a0e46899954, 0x7d45a049a550200046b8ef16b6507157c2440acca0d424b4488959b17a3d6ba2201a8000bd50621e98a8384802005c04a4d17b66c891105f24352fd231ae2e0cc014ae4fa8f99681260352a82b0022d4ca57cb28350910c6, 0x201200a1362043c01447b8183105a99472425471593b2235c0007c06c05c04a4d330040240141a84d88147b8429c46a00002e2e0cc014ae402526810090fa8499681ae3bebe0d44603500001401a0240b8b83315c82424d, 0x16707c910db00141c890f5b3626c5e8f500044acd8bd2fb4642d9e0b4086172d6899028156b8b9a05387a8000125a0068171a83bc3e24d330040240140d436c6d8004fa9c516a2449a9563d0ef0001f01b01701a95404a4d, 0x9141a83d1221e988880f75f24347b80006c05c06a55012934080480294eaca92500035c0b80d1a88b49207c06c95404a4d1700402402b028006835072d0fa8fb89614364c998db1eb44887a62220be486c584be9705a994, 0x99ebda200ce4940000918835c0b80d1a88b4920364aa9345c0100900ac0a0011b6ea6ca92518c254b69b50e907e279221ee3d533a20ae049c6d800a7f4ccb218188f119281270002d46b8171a84903e0360129345c010, 0xf80000804802e0500680949a9541b0d445a1f23dc7a4f40d80001701a3511682b0280046da7a0f84249141f0f8000080171700d86a1241ae024620141b6320cc00d4aa8b477a7a24a3d40082b0e81f07baef89eea44a87c, 0x3be8b43a41f8a46506d8004e2312c44823575f06b80006c0402402b02e0500680918c9f53d07c3be8b46a57926031036bd22443500001401a9e80ba7d06c0402400924877ec04513ad1ee0d9851a8002409d6461146c4176, 0x1ee000bd01402e0ac240360129c43e00101a8b46a1df0e9148ca41f8a275808124b0025a9d1682607dc7b0f0b0333c911ab30b5e462506a0f44887a62220be486a5c53868d344321de0000b8094e23501b010056004068d7, 0x1a80d8080480560500080da0e1f0921df45b602bcc510e8758fb8968a54e8ca16883e4887b0f0b035a0779121eb66c5eda12fa7804daf7068152e6cc816828156bcc7963dc720ef00166c5e97d3c0152e6da1068f21e3abb, 0x129c46213006c1206c571ae88806c00022566c5e97d3c0152e6da106941c08009188050778c81364d80ba712603501b02b002034921df45a1d22919483f606b40f55ef320720b4140ab5e63cb1ee3d4000170129c462130, 0x249801701a3607258e24a4686c0001eb41c08009188050778c822566c5e89b2600d824017002ea4d5925afc8809280022566c5e97d3c0152e6da10695a17bcc816828156bcc7963dc928001ea44acd8bd0283bc64017, 0x24877ec0d808a55a267baa2d0614869920969714e05c3469a2178f55ad3201c2ad523429304d0482c894fdaf430835c004b0015a267d52aa742663d0a543328d6aa01ea0000b8094e23101b0100563d46c5889046aebe0d8, 0x4444541081c7ccd105e1ce1242f97201c0015a156cd099f54aa9a9f340a9272cd69c8af4a18004e35c533a20833214c09250005e86c51221e4417ca62a4636cee0141de3209b0170129c4621301a80d80804805600683507, 0x5f29886d9dc0283bc9b0091884c008048a0d41e64038a1450d4e01c30abbc86a5c038000bd0091884c00a0ef1904d88886168c9d41bd6855b31e6790f0329886d9dc1a80d80804805600406baa2da6d5dc09515313d25485, 0xae88804e00052683e270f50005e85e0bdb36bc57e0194c548d92dbf0d0860be324536665708be0009889099a17800087a621b67700a0ef26c0249801009141a839855de4352e03800141c0e0f55ac0dc0004b1b144887910, 0xa14ea9335bf36e5b68c81b110e150601c001574440880003628910f032bf05e19f6842f6cdaf12f81b1720be0964417ca621b67700a0ef19005c04a711883500802b00203683507070ea8dabb813825454c4f4b83d40e571, 0x244070000141b68c0ee0170129c4621301a80d80802b0020340e0b5af2bbcef9f33f430e2791a152ea40e0002f436c0a0ef1904d8048c42600d80804802f41a838d8a2443e919105f212c9281c06eb5888a9ca121841c09c, 0x203404c1a86e74cdac6583624c643aa06c000048361fc05c0b80002e034158d40200724d22d0288a0240092d0614d5d78475634643b002e0000a00d0563500801c9348a0e980983a6d4b9c1b8ca32049baa06c0006d81c, 0xb0d0951403700148c2d97d06c0000b81cae20ac000100300700053f0220440053301c0380001002605c0000906c3f80801000005cee01c1a80402402b0280340496830b196bc1f726cfa80800002805d181dc0383500802b, 0x2e8120000360280340496830b129285780704d9f50380005ea328100260500480d19f50aa1d44a1f43a83208403190a128e070776d08ca17cbe4ef0380000400c013ae20364d42245a0e00001003004eb881401a0251221c, 0x261a806c4a4a00debc0380900e00017a0126140a1362d00353d44a4a0faa3281002633ea1543a88062875060916845c97d3c03403485b069680baa0840277598c9f8c850ad849a51c8b65104b5601200056581c12c00523, 0x2143e83af491102c47bd20b62200009809616c0004bb42be46504b0005e88817d21e1a41a17e67a12c0000902004c351852d00500080d070254e99f70909423d21c74b0586083800112df51360900000a0092d06145d010, 0x1303193eba58323044c0000120400986a30a5a00080d8950584a8c174a26000036028024b41851740400986a0315c687d0e0020341c13318c9f53d0ee864305d2a1caf0940563b51be22244c4d3bb684650be5f27781c000, 0xa8d1908a1da7196846089f85e30c0017a06d4180850e070a2c049852d005006a08139225285780909e8fbc641720001b50fa1c776d08ca17cbe4ef09c0000500496830a2e8080130d4062b880101a8910e4253ac8a024250, 0x125a0c28ba0261a80c571a1e0345cbec1871ea44a7d4f423e1957893630496a6b158475c6231b4232a892f92462e40017a06d4180850e070a2c048130d4614b401401a33ea1543a88005285780909e89b0c85087de4cd86, 0x70a2c4c0b95e91f2261dab423285f2f93b60e00017a0700500496830a2e8080130d403467d42a875100c571a1c2e51422d1ab09528255228732bc04826c32142572a8ce306889a146306248b90005ea83010a1c0e145814, 0x1b11f86a8d80000400880a02e1a80e0fe0709c4b41851740ad33c3226c0393d25006efaa458d41b00001b0c33ae3500003618676868000b422f6cd8c30002601b17117200087d122242600017a06c024c296802143a83507, 0x2243d40001001c0440e00a2d03f8c28ba05605c350384cebd06d8787d69c61927a18943c00d071ab05a3f21c11e16de90ef00024051c481b60000081001405c3501101c0707f0384e25a0c28ba05699e1927a85f4185c8d0, 0x85ebd0641361b036c77a5006efa84f8d43eee9a2f1cc1940007a89f13e000049852d004009d06a0f6846509fa24be5f591024027c0053fa665a0c291091094245c5a3ac4400053fa668a08d1d3916fa52811000044087d12, 0xa0d0bc6501317227c778370260006c0130260001b01402006009d7186432006a7a01233ea1543a8941aa314264e240518db9468292ac490260005ed9b1b00000081001405c3501101c0707f0384e25a0c28ba05699e1927a, 0x17a43e891120b80006182604c002ae82604c000bd063028000bd05c01a0000481402f5100480013e03404d430120000b8cf012036a109f0005e9458180000417a01101c0280b86a0383f81c2712d06145d02b4cf0c93d001, 0x7d60440b86a0380e1388ba05699e190c81884d888809a8d522a480da0c04c0a00e4f543e838a94a00ddf51103ee23c2db7c7a4108130ca19e36c000985f833c000631943280009fb643280010f17b66c4f8000b864031800, 0x1535b89280006c82877800020044050170d40707f0384e25a0c28ba05699e190c81884d888809a8d522a49425e80393d0011b715c6a8ef3ee2560b121438550440db000450e63f52420001b1fb1de0000800a30a5a17a0fe, 0x1a03bc9000900048490120001448891210002207aaf91de00089088000024a15061b63bea30100220280b86a0383f81c2712d06145d02b4cf0c86413601c9e8620011ab0588a21c718496b70883ee550908090014cc63095, 0x29642885000b3652c000d828c780a4000256518001431b05f4a2800a3250c000d8b50508001212b636c0017a0c2184000105e8044050170d40707f0384e25a0c28ba05699e1913601c9ea835071b6025280377d5034eb48b, 0xa1f41c54a5006efaa069d691623c2dbd22348b5c94221b6508a2948215460a88542b056dec15e0ece5c0480028c1d83b00006c80caf000297680ad80028d734ac0002961502a000032544a8800296588a88001300640c800, 0x82c8724408f83e36c683eb8ae16c4abd20120003b0db0c636c0006321418c000c3a484280009832a36c0009806d47c3b0000200287f0381880440b86a0389c4b41851740ad33c321904d80486168d41a87013030bd00727a, 0x17b66c8780028c1582b00028c5e83490e0005148510a000518618342140001b218176000a590e0b6000a314b1b02ec098000200440700a02e1a80e0fe0709c4b41851740ad33c324f431287d0e00341a83af4026060048d5, 0x2524282990e6634602b17b646685890542b0cb40481101405c3501c1fc0e13896830a2e815a678643209b00e4f431287801a0f058e621c9122a5283d27d43b0fbb958bc4e89e509278000a593a274000878ec1d80028910f, 0x4f431283a281aa9401bc8b7a8584b180028c3619e1610000240801101c0280b86a0383f81c2712d06145d02b4cf0c93d50ea0c23c6813c3a68b46ac194aa7324145e0304f0005061a00404794529004ca105b62256c5dae5, 0x30c1b1dd2ce0000800a02e0440706a0383f81c2712d06145d02b4cf0c93d0012c70590e13c28a520ad93618941c54a507a2fa8b09d69165980013c28a520ad8100220280b86a0383f81c2712d06145d02b4cf0c86400e, 0x2c000678be1de77891bec2c6000909232460005f16317c0004faff2c60004c0be17c00004810022038050170d40707f0384e25a0c28ba05699e1927a18943800d0728a520ad93c2c70590e166913220b39618b0f444a93c, 0xa1e028b40fe30a0249e1630ec18c088170d40701c2711740ad33c3226c0393d50e00341a0b21c9129412abea3ad22cb8c2f03120a0f9df2e9148bc0001300d8ba174000260c91710005eacd167000261331660001704c016, 0x303563fa55905148ef8090000d9008d50015781682d0000428780a2d03f8c280927858c0b1662ce33c3b063b1ed040880e02e1a80e0384e22e815a678649e800d06a0e5e11422d1aa9412a837917208b8a8c85e0dc00010, 0x1f4590c091d3acf981c000012040050017530686203700004005011a1e03a8702b03805c00d06a0e5a0350fe30a0e05d2671889c61927a26c3200493c1de1d86786317c58c1b82d24076dfcbeb6c07dcb880d7ed0bc8891a, 0x7524f0000090200280880e03805c008a94a09541c27a4fa4f2289f33bf2048e97814e909d4d854380e00044b260fa8bc0000120400501103805ceb16d12d4eab693c0000700800e4aa045280a90140ac0b837438892c357e, 0x4849d93b000262df97e0000700800e4fa318998114f40280b8012fd144f99df902474bc242b0a288510000200440701c3ee7ea2897e0000700800e4fa0453d0090140aceb16d12d0869d2242fa00004810014004499cf, 0x18c9e80b1662ce33c3b063b1ed04bf01b17c3bc0480a05605c00d06a0e29d213a939e871124798424b460a6723ae94b217f17276cc13ad907424c80b23245fc0005c5fc64800507a12838c800006c830c10007e91989d97f, 0x400880e4f4058b316719e1d831d8f68341ccabf98cc4ecca800020038631330229e81c0162cc59c678760c763da097e0362f87780900341a838b93b6609d6c39a126409d9928162c8ca8000200441c0a23180700727d, 0x2fe0000800e18c4f00e27d0229e81c0090140ac5118c1585fcca91d8434e9120a2000040070c60120280e017002665d48d918837cca94929ee2cca8000380400727d2660453d0380140ac0b917a6e7e8caa678c50c8b2199, 0x1c4390928672287322318176a408bf8b93b7098338007e91789d97f0000240800a0220380e0014f43189e17d144934bfba918912cc60ac8366548e8a20000700800a2fa2892680e18c4f13e8114f40ac8ba24175084cc91d, 0x24aed47d164302e2df29543320001c0100140440702b03805c009023182e92124d8ec4b460c0a7cc504b23a5ae6390ca8001440e0080162cc59c678760c763da08be1de0240501101c0ac0e01700341a83c1a06e99d38895, 0x39e45c0ba1c038890ca99902c598b38cf0ec18ec7b411de02400d06a0f1d9338b27f24ec904368fc5c4590000700400b17e2cc06c678be1de0068350717276cc13ad907424c80b23242c8000100220381581c02e254710e4, 0x240801101c05c9b0f0ad62c85c80021660459000144040050110560700b86739e45d0e22432a2c88e93684b084c08d1aea19c000a2020028339cf22e05d0e01c4486541c0013322c8c08a374a2c80003814404005067, 0x1f4590c08b24a095642a1c0cef98811361dc49e0da671440000e01001c8b408a280120281596d12d5c9d50df0ce000048100140440702b03805c0083814419ceb1f72da25ab70b93320dd0e22484af285909a170552b6037, 0x4500240502b02e4089b42584287138c1b2160005101c020039168114500240502b02f0950e0b9190ec1d50df1720000800a02e2881581c01c8b408a2884a87004c218369c45c8000380400722d3a646808a2801202815817, 0xa0d41c4d0d1171600a790d4b85c493a6786c062414523bc4ec000173984500801106e2e4b690b144038e98162cc59c678760c763da0d0e00341a8397f85e4800c45224e0001b2082400009090d21a0005101c02003916811, 0x1469089db8b28253d1d10d3e6970b89824ce5fe179272400612ac4f02c0000481001d4380e001a0d0d80c4a886e954ba4523040000800a02e4501b90b0222e4c616d398f992101c01c8b5140cf17c1d8318ef01343e87001, 0x1543815817a0d41eba09a1716024294f4844352e171304434000a20380400722d0140ac0ba674e3064938000200446400e4f40dc5c98c2da42c511d3450058b316719e1d831d8f6823bc0550e03805c00d06a0e450e63e6, 0xaa058000100222e4c610b03803916a2801405ca0a718f690926c85814450868000200441b8b93182880e00e45a74d1402b02e9e80b10d1a2ea051d6e90a9540b00006e058938100220393d0b931842c0e22d4501d8318ef, 0x28c3610a0b00000700800a44805d0e02b90a605214254760dc000100140440701c02e0dd1411a3a68b45c98c02c8705823b4aa90a4281600004008837172630b690b038039169d32348a00501702c43640a5549a5e23d9f3, 0x2c86044d0d1ad91261095418299d3d1361642c0fb8d0478fe493c3620caea84ad506e000a590620c0000b10a0a65148733129056c5d9422f74602b32334204c2db115ca4a5890542b0cb683127275424938002f4a4093800, 0x86d5b083154a124ed6a93b0004b460aba2760001c01700305a3b1812740000e0100148900ba1c22e73c0b10a28a43a8c1480a85619885665b6cd9e81328416d8895b0120440702b00341a8383731894056425173631d80fa, 0x1825fc0001700260451ba52e20000801101c0dd140383ac4740e00a44805d0e11739e0588514521d460a40542b0cc42b32db66cf4099420b6c44ad80900341a839953324e8968c174a590c0be61602b06823c7f249e321fa, 0x146ea09d8000380400522402e870158374ce9c60cc793020dc000100220dceb11d01c8a00501743845ce7816a0c4ed3d0c62e25fc683f98cc49c1b8000380400727d18c0441ba2807002912017438058a29482b741e3c8b0, 0x380dc5c01122e73d268ba01c9549dd7523a666c20b94480aeb913a4f44cd3ec62a6e7e8bf8000200440511739e0701ba4d1740392a8b802e4eeba91d3322e50e02b0020d5d28c106a0000e0371700400522402e87015981, 0xaccb6d9b3d0265082db112b614c048100140440702b03805c00d06a0e73c8ba1c4480dd2a8b849b5c85d0b92775d48ebea3322b01a8fa2fe305338b07163411e1547f249e3344c4f50d8831935740d4000010200280ba1c, 0x574b541b80002c514a415ba0f035ca9611600006c09b1360000800a02e99c9683502c514a415b01204407001a0d41c1c41a4f4318be93c2e2e95d48b02c829c478d09131997a1277ce0dc0001621451487518290150ac331, 0x4fa5f5d2964165188fd0370000dc0800e056071168a2832ea06889b0000d40b1420120400501101c0ac0e01700341a8392d4ce0dd1411a45a288858b97506304d0e41be3445c48190b6013d0c848453c4d8b024f0d883509, 0xaa1540001706e450e60350ce42c08011172631f30a30385046890d7163208680028d6c04d80006a0240800a0220380e0170020dc518d924aea51422d172498c625590a0dc000100220380e0170020dc4d8382749e8998c6, 0x85f178831725742880001001405c1b9143980d43390b0222e4c63e648428c0711a450058a29482b741a83b877e85846848b21a0008681001405c1b9143980d43390b0222e4c63e64840700722d3a6469144812f11ed2a9f3, 0x24c000080111900393d10d24e05c1b9143980d43390b172631f30a3234058a1009014006830a24cf0d883509574b54510000200446400e4f405c1b9143980d43390b172631f30a314474c8d01628a520ad90a0a650800927, 0x4bb0323e9262814442a8002964f893000020028088b902e0dc8a1cc06a19c8598c7cc9080e0a30aa320070a21c8e2ca78ba1268a00b14529056e83bd4916584868000aa434511261440000b14529056c5dae5a0eb58b0509, 0x3984501a81621414ca290e662520ad8bb2845ee8c0566466840985b622b9494b121363282a15865a04005011a1e0380e506a0e468e990b17219cc63e61469082aa7a190288548e471653c5d09316049c8688f1a117a27267, 0x83499c984463021e08138b16055093c2f8bc418900d0a1322165a5da23032279260560002a8350120400501101c004498c4af10693d08f0001541c01706e7301a8090200280700114e909d48c612b06a232670ce0000b837, 0x1586302a83806a02400ba97546648e8780001541a8090200440700111eea4158e20560002a83802e0dce611406a058a290a21ccc44d8ca290150ac5180accb4a100902002808d0f01d4381581c00341a83ba918c25472125, 0x562b06f8093180d4070550023120d27aa74475c594f26624c1c01621414ca290e662520ad8bb2845ee8c0566466840985b622b9494b121363282a15865b43e87506a0e480684884bb032269262814440b0000200443382b, 0x2f49d00e0002964c40b8001de0580b0002424600b00000202408000ac8a28048000020400b80e0220280483506e450e60550ce0acc60ac0f024c6241a4f45f69d11d02d199fa1270020000e01001405c1b9140f036408867, 0x7d219c000c343a1940017a4d01540017a0ca0e00053f0240480053301e0dc000230bc3bca290a21ccf41a80022e058a11452145202dd1821c04c298542b056d98b111765ec2b1195cacb591cf125205cd0b129e407015800, 0x7242a48580006e1b64910520c42c0000129a418000370241e0368b01723420f1050000048f8d0000004588b900156eaf90516200000beb11e288783f67222545800072afe44b0a2001582b10b111e000c48670f00008016a, 0xca42cc291824124a3b0d04a04ee5210b0000049388f2744ec00131776e548113a000389dbb912004c40055fac464493800450468e9c941a0419fb120000436a9d5148691465118001546a910d00002ce7837216468e9d37, 0x1605800029c28a42887331136328a40542a214828b9b5412615850da18aca6cac25833e0a0000abc1442880028c148290002309363c93e0003613213c0003389e81006e04805d2c5074ac621cfa54d2036d2607133d4e055, 0x18c2dccb27ab2ed25ee98c4b4180ffc3a9153555a97d00043c5b8b7001582b20cb1960000097146d43cb9000ac68d0b88000020280880e3122a5283a930a5a0b03d111e25e2d48b3ac584000010143f8b41850220388f94d, 0xc0000a29480a85628c10a21ccc42b32d2843f87fd669144cc630606921800014b1fe3fc000011965f60ec270125a80717d001224a2d18290150ac10a21ccc42b32db6626c6515b28414cbd93c8f4650cb80ea1e04405133, 0x124a2b30c62d4eb4c88000026080717d107224c800000223c938c60f0eb4c10000025f52ed0f2fe002b125b2fa0000090a28a43a8c1480a85619885665b6cd9e81328416d88c7a91047c16a3c2e4535f5c5789832cbe860, 0x8b0d8d2e05f2fe5fc000f52fe5fc005107b25fc0017a0be17c0055d0be17c000018f451485148a304382a1586621584db2d1956cd9e86024e23cbfc892e46440709c18d161d696a0c000000c7a32023c9397d9127722c44d, 0x220292e13318c9eabc18c158964ca91f05a659a485f2fe002885657386580000111e49cc812875e4e48e99332a0028856574064c0055bac84e49c80000223c938600ec18c77c7a2e46468700ea1e270998c606248dd696a, 0xb4e5fc000018f45c404c893282d60e8feacc318b53ae2e400000c7a0c03bcbfc8823e534b93eb8af132449990126505ac1d1fd5986316a75c1800050e01c0286d96a1fd09ccc8000021803b0631df1e84797f9125f68700e, 0x330300000981ac678000c34626740001123a038b500a1fcea4fbd0fa1c66c7787633218d194b79c6529c3c081b292a67999000484a514a000508a290a291460870532b6cc4bd89b2fe328cd25a3360004fc043340008794b, 0x29efc4d1000ac4978cc8000021823d48823e535f5c5789832cb950e01d43c0880a266318b527a1fd5e1d498c1594e88e99991227226818070658c985f33a3bc91a326952de7194a70f0206c8c099e054cf27d3f453e193f1, 0x89b160b51f775a47ca6c660306582fb4934458ca290a290438a88542b6cc4d684f73a58c0014609e13c000363f86b40000111e49c0716a75a47c4e00a02343e870fe7534e88e99333a3bc91a3296f38ca53871b2054cc9fa, 0x4b29725ace1aa268d1156a02a9f4fe9ab8426c00009834668c0000101c31899d0e11e51485148344438a88542b6659989ad0bee75a484f36000061a35344000008118f40393d57815863063133a1f4386008f24e1824489c, 0x28a428a419b33a438a88542b651198814380d2dd084a094000a304a0940001b20d3800006c1442880007787646418d2ca5c9fe6fc000012c60463d00e4f55e05618c26602a87d0e180fa4c11f729afe48ec1b3603bc3b063, 0x4fa66e0dbaf3567f61099b0000048e9d6336534d83c68c46fccd8001860d8e69bf001585049b00005e93694400052c7d8fb00043c6d0da000004b18118f40393d5781586300550fa1c300479270c06c07f439a74474eb1bf, 0x96b384ca99323b06c7f1a3722ed06c8151be7f4d5bb0094000008111586300727a18c4cc0550f284514851480b7460870130a656d88b312f62ec2b09b5cac8c651293429685bb1296f38de90da70eed07d8fa9a133c0a944, 0x2c6000998c67dceb4b50c0000004b8c1c2d159ab3a7a46126c300000023002517d3225c64484a000004601278f40282511f2726409404a000004b18118f40393d578158630631330154386008f24e1802519b0ec18d2ca5c, 0x23b22e109fd32000138963897140b4127872640000010951e8c848823e534b8c8932359ab39334f496205bed9525c8b90001265a2be1910000042547a24e23cbec892e2488ee0600123001bd6633258cf9c52320002b228d, 0x7563184a8e22d164c3c0f083ce549c9720000063d04a2e40380880a266318499687525a8d7195910f444784a000004051681260448f94d7da49c47bbb7226400a9493d0fc8ca8001583204b1902ba664cc45a8a073c9cbef, 0x2000260f1c0000004b911f29a5c64497d3282d4cabae18c2562741f01266c0016a200fb4ca800002128070110144c06217223e5345816827702c801331e0ea44a8e289ce54659720000042500a1884c00880e91049c47bd1, 0x29cc2d7c2e40000084a2e466eb313038047ca69719125f4c8beb0940000084a337598621302e52209388f2faeae4496810670000001337220e008f3360000097291049cbec89244770601c02d4255d69c0000005f744f, 0x17c70c0010f1502a00010f1282500009806c5a4b4800abe6ecdd8000025c4a691f7da4ce2747f0127080000118c2562747f0127040052da5870000525a4e66c000012e25348f84a3282d4b956632aeb86309589d07c04972, 0x284514851481ff460870542b13c998a9f0ad3419692e386000a592e25c002b00eb1d600000bae7a46ece1c393880000084a2311fc048ce50728dd73d20aa6ecdac363006000010daa670e3305586328cc01800005a44a0a8, 0x29a47c670ebaf20f05c198376ec21911d38afe4a290a1f2439ddb3115026c651c90002601b16538a0001b1e938800000d2599e43405d67acc66e94d2aa567029752faa67f4b894d23e156331c419c3ac1e1bb87270cb4b91, 0x2436a99718c50c8e21c5392514853d221c2a1988ca13672400001a4b33c8680bacf598cdd29a554ace052ea5f54cb894d8a0630561c38c2710e4bae7a46ee189c5284514851481514602995b17c5ecbf9c3000004fe971, 0xa656ce6b91752cc4bd8f91365fdda0ca18437127475300000878dc1b8000878c2184001e8bd22e27340014228a428a40a8a3014cad8be2f65fc540000ec33c5e1ca0c6d0887167b1ed04e50002424bce50001302f05e000, 0x3766d5dd9c30014cc061c2000004b917129a47c25525acd59c0599b99e654fed29aa24369552b3814ba97d53382708fb9fa23060099a7a4fb020e18cb0120f2411733766d4cc42123afbc561c9394508a290a2902a28c10e, 0x3ba000008ce1d635dddc1d37676c0000129a47c8116d318fbced0000027f4a691f12c320563ef8a0474b1c813b200299d353ae0027ccfb9f4b10e4800002128c018514e5c4a691f7a4ea4670eb32a7081b8e649a7f46bc1d, 0x57077800146082104000363de78c0017a5d27840053e3c0780000013fa1292698514e5c4a691f754474eb1db7586eddd8cb3bca0e1c855261185fc9c43c00000084a30a29d269db7586eddd8cb8fe35ceec393bc000bd27b, 0x7586eddd8cb1da780ef11126053e1c8d35071fe411e42e4000bd27e3c80000084a30a29c1ba4d3b6eb0ddbbb196424e13aa3ac47699ccf39277941c39260a70f08388c30c5a41c528a428a410e2a2150adb313c610659b97, 0x292e1df9090386001d4c1a18c6000000129a47c2517201c0440519514e615d48c612a38a0d3ed89c4c0780cb72a5c80000129a128b897230029cc29c33834cce49c206e75e67a4d3fb4da9c539a774f29e9d93b4ea8ed91d, 0x1760bd0d32d652130028065280140014605e0bc0005cb807ac000980b0160000193d65dcbb80028c260bb97700050d751eb000360f49e9001441df9e90000048f814030d264105f344780f38001ea780f0000a20f4cf0000, 0xd006c0f1b23de7c8fb147a227e4c90e70987ec738000b900cfd8000b8b8cfc80006c51ca380006c844fb000286e10f90002f4a5cf78001306c8d9000286b78340002f41a0178001de0b45e51821d44ed6858644cc4f5af8, 0xb42bad9b03300144c35ae4b80b98b1162000260199e70000040517211e128c291f01c49c088a72744c0c01ae7763221c9633fa9360d91d1c42588016aa1f438a69e732c7a42f8765e233db106317c5dde9482070016d782f]
private def sub_c_0_3 : List Nat := [0x8723888016aa1c534778765e2064679e00c62f82f8504b8d88168052cf6bd7582f0d006c0f31205c010fc80643251d8037d08013a7581a0002600d0060003bed69e7066cb426006008a540200053a67c359620664ad73302, 0x65a32ad9a5d16ecf4cd3d24640cc000010145c84784a30a47c0712702229c9d14f260600d73bb1583220d91d12c935f81f31c543e870e70347a4d125c7a43285b81a0000040508f30a47c0712702229c9d1303006b9dd8c8, 0x20440700a14e6144791f24e4e89818035ceec6441b23b0e4710962005aa87d0e29a0cc3b0cf1b618c5f0504b80f4cb3536a817c02b7d05e06cfb147a226485b033000508a290a291460870530a8560adb312f61584d97f, 0x7e0fc0010a28a43a8c1480a85619885665b6cd9e805464f480280021e3a002800002028c28a7a1f4384792723e3bc3b2f119e5dc318be9040f40c0386a6658168050be59ed7aeb05e1a00d81e6fac48a382e3f201002000, 0x20440704a01429cc297211e47c9393a260600d73bb19106c8ec391583884b1002d543ca6a4d3fa58ca7bf03e60681980428451485148a30438298542b056d9897b0ac26cbfb2d1956cd9e8058d06681f82d6a60100055e, 0x2a53c560c88364744b24d7e07ce8794228a428a4005a30438298542b056d9897b0ac26cbfb2d19466ad984d8d0d4c1f8050015782684d00000493c3911e06a328180672961911838a7a4260002f49ac1980006c7b00d000, 0xa1c0380880a14e6149d1303005a8801ae776258710c81590e60d91d38733c0ad5149a7f4d896329e011f81f3098fd0028ef09c72a3cc3233c0100012122a1380000111e028c280e24e0445393a260600b510035ceec711c3, 0x2006ba2741c2510a06327a23a759e904c1d82b2380496a403420970222e51cbab80d6002af049092002283ef2721300000101458425185008044073d1756388a9127162f50ca91d300e5498005000004b908f24e5348f84a, 0x94010c286b24e23dd586b0000040504a30a0440706b2a42c4caba93003184a8e2261139f68cb1e0e5435800002028251850085168c1480a85608510e66215996db3136328299422b65ecbf95102343c073ab84c25c6596a, 0x1d88a2124843182d80048384662476000a7f4cc744834a1152421d61d00029fd33450468e9c847ca9407400016d060c08b60014fe99928221071338b648439d144289166307380084d220c48e70011223c1cc16c0000080a, 0x86cf94801150004411449278c31888000793250641100003a07d06a302592998d91823b2491d3adc62454bb71d8000998c676e624b53e51d80020c3a71823a00053fa664e48f8b112e23c73a1c39e2d896a6789890874164, 0x1d85a0c286a0ce28c6c8c124af45143d412c320564470ce002999150ceecc630958950bd3386700062454bb322a0020e3ab1883b00053fa663a0b21810d43e8761104ce455e3228792258640ac872f98810e80003184a8a9, 0x4b086b0ec18c0504a30a0100880ea1c23c4b8cb8fc31899a7a752654b51ae16219c944cf02b545268b62306792503a2e10c42f9ca066d68f301a0d6000678be1df20e299ce16c0009c8b123e4a299d3f16c3a0e621c, 0x752654b51ae16219e1012899e474eb5510982b0b119a7dc12c18a226c720c2f9182e0014000017a223c253d272448cce92528f20c8c19a00048cce92528f20c8c162000360a3947001441de14700030d109250003bc91923, 0x212cb90042fa5c4250e218c254095678fe934f993d19ceb0b9d697e2550358000025c80217d2e223c253a939a264670e638404ab396a49a798258000034380750f022028b084a0086140288f12e32c35c7e13831899a7a, 0x25c4a6961385598cd0c83340000094d384258564662c40dccd000002025269fd2c61f0b10003005a8631612c200000c9a8c8024b08000025c80217d2e2128359c206f5984b0c8158399269f38a2eb0a0973212fc435800, 0x141282ac739a0029fd41010032a2d42a86030000010965c80217d2e249ca691f094668cf8e218c2569fd678ff33c9800927a339fb1e120117a179c53440000094d23e7081bd6612c3205624d3fa9c4984817f2474cf800, 0xac26d7297faa2734f0cc265a328748e38bd6ce609bf8d853a3c84d68a0ec2580021e38c7180021e3a4748000ae3a4748000af33c0654658e3a8ab4c11d40006192a254000878dd1ba0002bccf019518e6d681d2376608dd, 0x85e714a1145290134add033c6b1e6184d00052c8184d000004b90042fa5c44794d23e1282586b334688cf94228a428a40e218c2568c10e0a6150ac15ba7e030095671bb1fc953311765ee67d4649a7f5389300124f4670ea, 0x35c6d61386b000004b908f24e12ddd91f09a4ecd7130300134000012e4010be971094049269fd09a33a3fc824fa13400001a7f33c065462e423c9384b776010be97129a47de93ac18c254b0909ad31fc98100012e54f0c5e, 0x382f4826800002012be3d17567049384d000004b900409649c47d677761ac020000025c80217d2e223c9384a14e6142684b7761ac0924d3e640c020002065a880569758264671e6206001d4c2712a5cc84d697e255081800, 0x17c6894e259495212299ce344000678be1df5448c0558ed14ce71a2000129ea3952c26754e1180ab1da299bf3340007a8882c2584005125f2478b08000025c5180e27a840c00001008134a909775601000001af8134478eb, 0x2145207485ba30438098530a8560adcc1254cc5888bb2f6558e0aad1d41584dae59a130196b231944a4dc9a115cc4a14bef28891c9bca5344000a593726e000878ae15c0001b1c1382000ab502406704005511de1d867863, 0xa8e4c0869cd33404926954344780f30ef19e584f98be7f2760c000021a7807787619e584318be3b0fc1fca59538460e24533cc0007199d53954ea4d54aac7800000189c048b184aace9369fccf019518e6d51260688a1145, 0x7dc5f45b0977a240cc00009075445b45337e2d8000010085c49118011e25c658eb8fc31836ba932a2c4945674609e8d7420008000008043b8488b884a7a2eac630952a449c58c4e32afb40498089e2d481d3f01959e67d46, 0x2585f4cd1278fe68804a839321564945e8626fce292c001585039a200113df713d33400000d5100b20e3f139013021cac9a25852a231bf2580000098909401402185a4b33c05d673374a69552b3814ba979182005a8911dc, 0x7a231881c7e0131fe0f994300000008053125a82500430b496b380b33733e94d2aa567029752f2304b04789716c4b0000013006242500500861692ccf21a02eb399ba534aa959c0a5d4bea991835c400b53d118c389ea11d, 0x2faf446310383d1fc048040000042500500861692ccf01759ccdd29a554ace052ea5e460c00971963ac5b47e3ee25499a7a4faf4a2812246063036c209362c4df0558110c87c98000157cdf1be00000425005008616b392c, 0x152ea5e888f12e32c75bd2244602b39852d03f9f586d163078020000029411848b9006153d136a4a02ccdc1e93333e948b1aa34a9f7d2b3ee7029752f230156424098bc6fc7784e3000000092c00a12802185ace6009388f, 0x49a4d8643aa2dafbcae3f03be7808c1115386bca290a24a439e533114a26c651e600043c528a5000260d79af001546424548146fc7784e3c0002ad95c2b8000c60ac754600002303b8488c2aef9169609600000201496004, 0x3c077c8c1115386bca290a24a439e533114a26c651e0000004028eb19625c02566384f49181e61fc4c0941809362c4dd936190fbec896d3cc0000080500870875bd24604881b8ed19625e99ccfaa3598e492c75260245c80, 0x2145228c10e0a6150ac15b254cc45d97b0ac26d918ca1562aa7e8aa00043c550aa000012b31c200a7807f12c258000008050087091812206e3b4758cb12f4ce67d51acc724c048b9009349b0c87545b5f78b12b909894580, 0x3be7980000100872699ccf00a0dce15663af4da9c539a774f29e897196798960aa0ec18c5598a84d09cdd9e0000004c29681fcfac5d0b13206288e9d67d494488d3e31400245c2026c94488d3e3140004c18a156000a1145, 0x3cc614b40fe314688f391d3ac7b1f515a4b0fb0f0000ab6568ad00081ae54561ec000f52458ac3ce000008fe2d0614c53eb272628000010095981b9c200aeaca90b13766fa13a307a86004b0c8916fbe2824d20458e10c51, 0x99e0141b9c2acc75e9b538a734ee9e53d3c049c47999756f44c29681fc2a85d0760c6799ea0c82bb080b19e0000474eb3ea15894488d3e3cc000008043934ce6780506e70ab31d7a6d4e29cd3ba794f4f03d11541d8318ab, 0x3e5140049630f9144ef9f60006c098a4db00330a09f2000534a918512e29dd5917776258640ac01e6c126c514e258e1c9310007c898d3301e03c0006701e0547115a1cceddc91003e40000092711eeacf7800002010e4d33, 0x2587588ed663c0128c29ef3934ce6780506e75e9b538a734ee9e53d3f6eaca90b17de7ec0000112e32c263ef8fc77458d3e250444fd800002012b31e0094614f7837384014c01f67a8ea87592c36aeb0960000029344b0c8, 0x38a6fe419183bc444960000020101bd663c0128c28053844b08ea3016232c75bac377071389282125ccfd98c2635f0eb24da6733cf9c527e2a0cf09248c2710ef1113f800000bab1626edcabac26033a0e8b1000004021c2, 0x3202e89600000812825985096000028043840deb31e0094614f792c1587d802000002014025663c0128c29c22588c2be1d623a7bc1ba4da6733cfd98c2622c4658eb7585cc849bb8384a0fe3f92b8fc4ef8d750678630c31, 0x4c284a00a010b89c20255e8d5962000004028042e212cb11c20242a4c4a553faf49d48b519c6163e8d7096000008050085c4a68961902b0733d21c40dc963ac3766d4c824d2c50e53899f8a27ccb1000002614b40fe, 0x3f600000d7c8fa02467439b226ecf0000002724028042e25348fb9511e3adf7bd21541d831a51a7c444ef00009a67c26800152625d499f0000042580429a47cc29681fcfac47b952c42c05d11d26c0dcfe9ab76108468962, 0x2c4128cf9c23f667c00001094014021712c55f025d333920dcebccfa6d4e29cd3ba794f4fd9b52045b5d61de19c4c23e9fb000004e4d3399e0141b9d7a6d4e29cd3ba794f4250042e258abe04b754474eb1de2611f4f0283, 0x11e778b904b0000040214d23e12cb10052e20dcfe99f49a76dd61b57547588e9bb77623df78ed196f48e4d3399e75e9b538a734ee9e53daf82a83b0631567792893029e34e1b4393c8a0e411de000338ed8d736b074ed800, 0x5712ea732a03f60006c1de3bc002883c23bc0006182c058002ae82c058000618290520006c19f33e002883c433e000bd2722c4000008050085c4a696209a7082584b000004cf9620960140217106e7f5269db7586ecdabbb, 0x974966780b00b59eb319ba534aa959c0a5d4bc021fd2e25342691f152625282557a42d44c8ce1d639a4127d28258c68c9a83e154b11093766d617bf13465d8a290a33eec2b910e05247598b647de0b0279de3f647c00306, 0x28a428a43e80b7460870130a6150ac15b662c445d97b0acb9596b232524b8d0b129a0510ef000002a0c6713d0125ceb4bf12005dab91de0aa0ce330b33e87f0000363e87d00042f88d1d8d19bf3bc0023fc824fa67c00001, 0x260c30050000040280429a5c425d25acd59c0599b99e134fed29a554ace052ea5e47c2517223049cbe99933e339e90e418c254ef10c2a8ec6b4804000004cfa8319c4f404ccf3f8ec4d89763bcfc42a8a18cc5a4e2142, 0x3be68a294262e66c60e855865124e286b000004fe9a20001342581027aa0e1c85586271493c46266fb85097d8c2618000013445f40008f0965a8fb89575b184831270000044788f000004cc91f000004be84d0000049384b, 0xa5f54c8c0a81de1d86786317c01435972906138e718620109e131bb0d6000009bb376000b94087ca2e4b542630c0000204a14f59ebbccf01666e94d2aa567029752f21b54c540760c6014359180961348f9868fe67d3d27d, 0xf877cfe00030c5ccca06b0091f64d0a7ace02d2827a4aa9f43e4523be7780006b3122a4023ae16a33a0f97214e3123e98600033ab380b4a09e92aa7d0f95e4ef972000012bbccf21b544250a7ace02ccdd29a554ace052e, 0x283206289d63fc00100976135142b9203000618dd9092e66503598900877862567016940daa553f87fa41141400345f8c1e4025d8681d97615c88ebef3b2000009b040200000963400000921df7e27f8001733289e93ec52, 0x34453d3ebf13f45da50a177e44ba1aa080002601b16e2dc000bd20740e0014227b40c81c00510acae790300000829d285973fc000c31092e6650358043b2040ff0a718824e2647c20c76400010ace02d282834aa7f901bf1, 0x75a41884973328012bbccf14e31049c7d7d8040670fe8344ccff00ca8c81e1cc662dc350a11452145202995b2de55a61aac3c7340d52080245bc00145290150ac5182144399885665a56c299422f64f00985b26641868255, 0x860007a8430860004c1a534a0026790daa70e5040a80ec01431a0800133c86d53aa31eebc11d3ac5a4e20947e8508a29481b51845f5182a2150ac3b3b563ed96cd0b66510ff20800027d9a1fe000618dd86b152624ec88f, 0x2125ccca01019ca0d0405586210d0494228a428a40c5a30438299510a8560adb312f6158bfb2d3fc072790177d8712309273ad17a40a7d086000878c518a000cf1c594a49d3ec5e4120002a90daa6460544a534a344b1043, 0x85e7ea2f1c438a6fca114521452062d1821c14ca895b6622ecbd9e30ac5fe49b233fc95c2301c6fc10c0014608c11800004aef33c8696f01759ccdd29a554ace052ea5f54cc31bb0d62a4c49d911eeb4d125536a940830d0, 0x10938a80ec18c02c268506b8b78000942a4c4a5075b22c47927000004b886b000012bbccf21a1ac5498930c650b990937676447bad20c5beb380b3369412a9a2a534aa959c0a5d4bea98433bc7f24100d0aa505003f1, 0x861ac02525ace02ccdccf4614a486d2aa567029752faa65bc2597130c2a0ec96f000436a996f17212ea88ef19e2f8eca509164624204e39cf9cec80019e2f877d510944624184e39cf9cec800002548c300009522d28171, 0x290150ac3310accb6d9b3d0a6508ad97b2fe16c09b11a7f33c0654639b545192338d53046d22378c820000ef0ec33c318be3bd22e2d1d83f800128a5940c778000042de29c2186b4605c4ec80000232c658000024e49c800, 0x2145202dd1821c04c298542b056d98b112f61584d97f65a32ad9b3d41122c5725a09294e3520a1b47e9e347524a085118b36b13041908c590f8019000abc230460001860c819000aba0c81900013f0090500021451487518, 0x3260600017a508230001272e212c2180000810c3596f14e1285498906412c47bad0640000216f14e128c48a9126310219dc2441ae3e139196041d6c4d30c2d5f58fe8344ccecd3f01804a67d461be800a7d5139a7f0a1145, 0x21074218003441ac830d00131f4082838cc5b6b941b35610c000013ac475fc9308fa02541c6601200002032a1c044050a718824c251894a15e13d1361910687f0483ac7dc218d020d0363208f03126a3289c0640000c08c, 0x18824c2180400010c250430001282584d2de0409ea83250fb05097d8cc1280047d89a770b78008f84e40804a8fa49d2c0feaf10349b04a0011f60e99424e0023e0103b88c226c8b4b0128001060d66882184d32822e261ab, 0x2e826a580907584b57237cebcec8cb8988200000112e7640000137c6f8001711a041835beb09a47e26c82142801fcc6626c64c0001027aa0c193ec09a96254971000a0c080a12fb198190000080c8071c206f5986f8a7, 0x22e5c45d208107134be9731326401e3b1282800df1ab8990e49b1e486f190b594228a428a451821c14cadb312d82ecbd85696728191aac0e278d3084f6f482c001460e21c40009806c5acb58003c8774699e4000004c8190, 0x8ca31899a7a75c3486900000873c8b971174890c9a0b4183445c15d41a1352c0480f87589b3af81a2e505800107209068000023b50600000873c8ba243265c50420b1071343c173132eb83a0c641600299ccf392011121cf, 0x3841e041a0b0204f4673ec2fa5ce2609e75c12cd58c686c82c0000439e45c418d23841e2269731321d1d70c64160000211739e5c5058370f034841c4d2e62643a3ae18c3480000439e45d058370f05c4ca0b54b0120509f7, 0x9b599070cb02107c3a06b8ca7dc4ac5a75a619078003a03bc679d117c82c00036186740e800000873c8b8d23841e10584d41c4e465beb30c419d68a918c256250d2001130c31063b2eb60f0c641c000020d2024890e7917, 0x32813692ccf21a02eb319ba534aa959c0a5d4bea9d5100883c6327a95312c9c8cb3ac5b44b1f7422fae2b98975c1ac0b145214194873c6908cc4528ca13683c0018620cebd088001a5599079892d5129078001a559d2c194, 0xacf598cdd29a554ace052ea5e5ccdd9b589a04141c391ff3ca2e29f9a09b0d343134c0004c8ce89a860000041a54966780bacf598cdd29a554ace052ea5e436a9a0b41e1e0b888389a5cc4c87475c3190a0001a559d2c0b5, 0x35d162250a12fa0c93d27d897199104aa0782b09c8cb42a77cd12257baebe391b423a0a9ed3640c8190000b9096624caa2000027dd921d0002a46309589486c00145290150ac5182144399885665a14ca115b2f74966780b, 0xc81acee23089a04141c94289341362a18b8190000d20094966780bacf598cdd29a554ace052ea5e436a9a0b41e8500b1a6436428a290ea305202a15866215996db367a26d0e95b0a6508bd93c2fe16c09b11232eb8c496a, 0x1060409ebec1425f4b9bae1523184abe99243c0683f91a4000020d2a4b59ab380b33733e94d5121b4aa959c0a5d4bea9a0b41e8500b14228a428a40650b7460870130a6150ac15b662c445d97b0acb9596b2325268589218, 0x1d63981439541e0000206405620e92d66ace02e67878aa2154328d2132338758e67d85681410972b07c6d0c64faf181e1a234c0000095a2b4000008eb1d60003c0831a4465f610975d07c630d20005cc3a3ae18c46400078, 0x13c390548957c74de471c72aef926da152ae000a59572ae00113bec2e6010322141068841b8782328c4000040c88504190927a8841b87883eeb8632270008913883c44200062083132339f610941e049122710788500015a, 0x2b0cc58885665b6cd9ea2634c3110a2277d8d20be973462040331054489c4abd33392708ebccf17464141d360aa1964ad3823b4e5a353b0534f29f53d2ae0000222428a520ad90a0a6508bd93ca30439988560a85603c3ae, 0x78608d109e00020c3200418885113a317d8040be97320a891389a60f01b5d709e12a6fab8ccf0ab17a179c513c000be810a6670a678ba142a0c2ac6138b0ca189be34c0003200d0080ac4194228a428a405ba3043809854, 0x3036383d87b000514a415b176726599ad0f6b0dbf07b0005183d87b0015743d87b00052caa905000360690d2001441e28d20000103202b10655c7789ea4b59ab380b99e1e2a885543c3484c8ce7d856884c1f2665c93ec0b, 0x6243101593d19c0d5a40385380702a15865a19885a714496cd9ea26278544868550cb5509f14013cfb0b987b7368566da2f239559c940c3922a43d80028a4288733113614ca12a0930ac2861c756434a0ccd91702763c905, 0x52000a307d0fa000681067f22740002b06a42c672244e21ee67d3f4ce8704ea830f6002b8d3f92a2760c9d6460591d8c621342740053f3486d61909d0004282994521ccc4a415b176508bdd180acc8cd085b026c4572929, 0x27a0403dd25acd59ccdcf199ea0e9481caa215432920a553ca95aa1381342972aca614c414c94345254a08d12c49cc59bcf070369a4029000514a40542b14608511d3acd7c14d3213b248631330da8186d03878ef21b487d, 0x688834613ac7de4ac5e4fa1ec0014228a428a405ba30438098542b0cc58885665b6cd9ea2605273ce84f105200015835216514a41420b604d8890a21d4602a15866215996db367a8982995b1765ed919a15ca4a5890ce, 0x2045b44e9570008710f4cfaa2554000291de33c5f1d105604292d66ace02e77ccf5075442aa1e2401f4e290534442e4ac174fa6ba0b140000474eb09d2160024a41823a758c30b97f24140007b9252513e9d68c31890087d, 0x3389e81006e04836a83924480b900020c340620ce27a040b953f38404a6786d4489c49f0787d612c8fc2f8f26789f00020c0414190b2af05cb146112c5ca679a333d1202588f7765c8005763025c80016438b33cb1000, 0x2fa500000ce27a190b89c2436469c913e0003389e82b06a0a4778cf17c744a00c46900e14e15527c0a40013e4d41566793e0003100813e2e4891389a434c604cf4cf27c0020cc1837c69800478348690002244e247e3c9a4, 0x4e0000813e30a5c8e1037506890d34663ac5b44b35238b624e280038475e9b03749a72667918a714e642d3b08f4f29f53d38a000009f234c0006713d0201b4a010086c618ddc64770254b900019c4f436810724256323f7, 0x30a5c8f9000a7f33c065463843389e8100c886c8d1d37ef4ddaf17d0851926c2070340cc6ac613e4000778cf17c7443b063046058149c514e190b8d3f01870a67d46a8e7c886d49aa9558e280023474c13b5e3e4002af027, 0x19e058318be3a2716b35679de5c54183200a7c90abf72d47dc4ac6630c418ecbad38a0008013386c61a324663ee8540011a3a6fdcf90001de33c5f1d10ec18c118160523389e9c53e45c4190a76c2a701c1c5000708f90a7, 0xa6c616a890d8cd4e2aa1d62da25a9cd561cad4a9dd570934f2ac53da7c124000c31ca3940013d064d854197119c040f906d2805c8800f0310e6ce889668ce5c3f87f0005183f87f0011984e98683c7440002927a04077876, 0x21e334668000ae3346680099e032609cda8eb22a5cc0a9b542a71400002a0c29720fe0008514521d460a40542b0cc42b32db66cf41189b1945442982919c4f4081715060c854361070a703fd333920dcebd6699e890d324d, 0x66511034d0aad4c9362a145e7ee2e4d509a842261720012524a9064fb1903f80021451487518290150ac3310accb6d9b3d04656c5dae52a20a424d3f01870ab3ccfa8d51c3f864436468e9d376bc0982354928033424800, 0x2b62eca117b6466840985b622b9494b12136328e9a2845a1fc199443a3190c3106840632400e523e3940011a18c81aab5323108bcfdcae9aab60e88002f49fcc400099e436aa551064a0c6713d0201910d91a3a68a11687f, 0x18c4cd3e9d62da7ec359a2842430bb198362fc5d71943a20021004b172fb6402503f60009e81030c418ec9d118ceb4c48c0906134e880020c61a0f18920066a4184d3a2002a890a28a43a8c1480a85619885665b6cd9e853, 0x66215996db367a8982995b1765ed919a15ca4a58909b1944f0148ce27a04024917a4b59ab380b3373be67a83a5354486d2aaa94ace052ea614c4b92451ca744b51f712b198c31063b2eb414800064a0c6713d02074632466, 0x1de74cea9552e4000e4cfe9fab0caa80019e2f8779cc39d33ea88e50001388a55199c124000290ca73c8b9550923bc14800a4b3be67d510ca87877865000714149cf3a13bc1480038a5140994828416d8890a21d4602a158, 0x346000678be1de09c8d9d56b446c000760c60109e81030c418ec97d1d87c8029a33842e8252830ab0c402800a6619c8a1cc23474cf93f22fa714000b91a04a0e000000219c338001de4688d9553360009091b236000678be, 0x2fafd85c8d008536019c5e0da3120e0320248b4d59d0b14014000012b8740003f61a01082fbe989c29cc29ef084000678be1de0a40213daa24341084e39d5500291baac726a49f2346032a354700a000082830642842ac61, 0x9c3b00296800a000c3106250138000e5052010b919b1de3389e8107e42e46806738133c02d511265a010b9283846cf09558bc3182100019e2f83b0631de0a4020ce27a040e2ccfaa20141084e39c46caa91a3a67c9ad0f6, 0x65b6cd9e81328416d88ccfaa26fd119ce23474df91d1000428a290ea305202a15866215996db367a04ca105b62255658a2f39c0000218620c764be84e1d85a0f91c52ab33d17d5196288c2100005204077849084618831d9, 0x19c4f4e2ccfaa26fc1022339c468e99f26b4099093e97ca914e28002145148733129056c2a151152119cfa063aa84800036424754000c30400800055d040080001d1a667308d1d37e47440010a28a43a8c1480a856198856, 0x204f41480528a04ca41420b6c448510ea30150ac3310accb6d9b3d084010671d1172340339c099e716a89bf1265a111c1c39c784e986d8bc7140000521451487518290150ac3310accb6d9b3d136328099420b6c4414804, 0x34204c2db115ca4a5890542b0cb4a212e9a04b8000043a64686713d0202e4681c03a27c87b1734246150a8125068a05d42042a0008d1d045a6aec5215001071d60c4424000e00d000874c8d0932d07bc36b9289c2a4e8800, 0x21451487518290150ac3310accb6d9b3d0a6508ad97b2fe04c2db1102024d1a1288661811e3ac7b08d4b986604ed8c3000013f0011a800376881dc234000fd83689344c0026790a0a65148733129056c5d9422f74602b323, 0x89812c47bb36a045427c5973a6d0300001fc854021d3234428a290ea305202a15866215996db367a14ca115b2f65fc0985b6223389e8104684a21986b478eb1ec2352e619813b6346c0009e8ce008468e9a1544c4c07f0c6, 0x32d234c40756fc0800010f1c0380000571c03800013d19c0401480528a04ca41420b6c448510ea30150ac3310accb6d9b3d084010e291422c7388d1d342b33cdf92e8bc898980c60415442995b2f6545508fb0c08d86d0a8, 0x28a04ca41420b6c448510ea30150ac3310accb6d9b3d084010e291422c7388d1d342b33cdf92e8bc898ad8bb5ca1826814c2603f8630200a65ed919a1252c48bf8931c02a22604b11e1349443e0d68f11a8276ecd2816066, 0x18c8987f1300408d09406baf8eb0b9d69312edc47c4848a5424686638cd8dcf84600a0008514521d460a40542b0cc42b32db66cf4299422b65ecbf8130b6c443a8606a30f813a3c46a5400014b2a01800013d19c04014805, 0x252c482a15865a4689a8429f81080014b268108001d30407241000006c30cea0200000a4020ce27a0400294228a428a405ba30438098532a2150ac3116621584db2d1956cd9e84238a4508b4cf39d544df91a3a68549745e, 0x21414ca290e662520ad8bb2845ee8c0566466840985b622b9494b120a85609515118c31e999c939c2aa59026168fb46f14e6c423dc704f2680002b8de1bc0008505328a439989482b62eca117ba30159919a102616d88ae5, 0x26a000081c02603f8148ce27b5f1d61733764d494135000eb0a29482b62ed7290a21ccc42a1582a214c023ee26af60a81893174cce70cd26a000a29480a85628c10a21ccc42b32d2a214ca106638cd8dcf84626a00021020, 0x3804d09a8931c02a22604b11e1349443e3861ad1e4cf46b544138da6c4d29c382c0cc65a469880eaa85bf4d0298198000103803f8a29482b62ed7290a21ccc42a1510a60a4020ce26a1ac941ef3768d1f6bb8a66738c58cd, 0x340ab64a2d73ac8a9e6c701e21080010f1e23c40006605201021020126310543f62e2854e10750000a402042040428a290ea305202a15866215996db367a14cad8bb2845ed919a102616d88ae5252c48bf8ce27a0407f130, 0xea000a595f0ea000878a00cc0008514521d460a40542b0cc42b32db66cf42995b176508bdb2334204c2db115ca4a58917f2540141480419c4f4080420cc1d436b92a66708aa9ce18e4d267a8345e2d2590d0aa25106f497, 0x1402a4550750000a40202019c4f5c90757ec5a0500a91541d4005697daeb0f786b140000210290080808514521d460a40542b0cc42b32db66cf4099420b6c44028101a019d0accf2aa7385555145f138d006655a23c3abcd, 0x404282994521ccc4a415b176508bdd180acc8cd08130b6c45729296244f06713d0201d48d11ca66724e74cf04c386a8ac35493f2594db36851155c5e9b87b54fb83070a707f1308701d400029008080670100ea3f8e0135, 0x30c418ec97d09c3b1fb9680ea000028290084f40814228a428a405b02614c2a15b6225ec9e020084618831d92fa138740ec99e5a2a89f27ee7388e0b40cc681e721008400014804040040210751263123204200010814804, 0x17c014673921bc340358a07582a4ddd333840de67a8336a68aa8c393d49c4f0c6192a7580280027a3380219b126e48b40102e41d4f78c783839e679e18311e0cf0de0007bc670101726edf6bac15270941a3030120063800, 0x40e01301fc4f40219b2e41d43b06319c12cddbed89829dd606b18eee11a0ab39231c0001027a0a4020423365c83a8cf17c014e00e77e47a0f54cfaa20140014929533ea88e70005a04981027a0a4020423365c83a8cf, 0x42533ce103730aa0c190a13562e8622713c31861916200a0000281027a0a4020423365c83a8fe26070073c647e4588638f199f4fd35283863198b68c70003389e8101d0a0e1cc662da3c40000c38551863207873198b70e8, 0x3a646821055936340833f225c72863800450108c31064030808116d31918a4014123f5fc2100045a8a0e9c5e8c29f45096d1dc430bb1987e32052c0420000a4020ce27a0402119b2e41d4028c77ee3d9fb17317234033a15]
private def sub_c_0_4 : List Nat := [0x2b62eca117ba30159919a102616d88ae5252c482a15865a05e7901c268000b10e582f2564a1ae3b49f425c2f238000e22833a64689e8107ee0c82a9201e23947880050674c8d13d020fdc9017d37e68c7880099f54402228, 0x2da9f4771763311483e2581e20000813d05201002d25acd59c05cef99e74d1428345a31ce20f10fe1564d83220d19a3216d4fa3b886176330fc640a5800a00292ccf38802eb3d662386fc9a07f0fe0008505328a43998948, 0x75a8c0c49b1ad3088af800acf598b69ae8cc618ecc1e75a318a80008cb190be94c00159eb316a12a7de3318620c765d693500002eb3d663a68a1168f130c418bec208ca6313e87c90047c78800017599169d3acf19a320a1, 0x1e2000059a23bf598c31d92faeb4c4c8331013629188000004c41880007f4ccc8331000005d67acc5313e95f20c1ae331d62db084cc4820f8960af8001e2542b3d6626657e331fb3ac57c0056626602d3e8c6ace618ecc20, 0x93641a30c5e2da9f47703c3309603e0f100149667cef01759eb30050aa3c5059c400831c8d1d345056884922937074831697e44b89a800a4b33e7780bacf598028f10081903291826a530af8c64fa4ccd1150311198fd9d6, 0x4d692ccf9de02eb3d6600a82ce200418e8a0849221dc618832018405b4c64629005048fd802a000005d6645a74eb3c618bc5b53e8ee0786612c07c1dc0009ad2599f3bc05d67acc01478a0b388010639d34508b484922, 0xacc014c31d92be0103282b92401c6327d2306223cc7823e01c0052501001c3c1a034707863007001494040070f0681d69a3000468e9be94509411d42075e320d0000016804c3567acc8a116c202046324011f0f95fca095f, 0x99e02eb3d660081941587d20a588a11452145202dd1821c04c2995b622cc45d97b3c615972c976464a4d0b120380213084f7000200056726a01032c943ac01ca852599f3be284784b04604f00800054078935a4b33e7780b, 0x5429cde78a58ef1d92800700159eb31d34504803f87f00001c3590626b49667cef01759eb30050ca414020c71dc4240400026b49667d67acc01c0411a3a68a24a1fb2db184828070006fc7290500001ca84ef1e20349ad25, 0x4a09564287b0001ac830d009a6520f98932a0200052599f5467780bacf5989a8f12a001cd10080f61fc0202b2172548e27d1a2508a290a29016e8c10e02614c2a1582b6c45988bb2f61584dae565ac8c65129342c480e4f2, 0x18e002b3d6600e9e89b52599f3bc0287b924154a616a3ef078c304b1731f9f7a500fe00002567acc9e89b00b00a1acd10088fe1ecc4a504aa758858749040aca0c657e07e83d80001668835d2599f3beb3d6600a27a3f918, 0x9df4966785501631c8c47890a47c638009df496679c47d231c6380000b59eb30074f53be92ccf3881fce994c0168b51411a1904d92825590a460638ba7d4284f915a81afd847a111dc00277d2599e1541593491658825c18, 0x99f3bc029c40fe468e994c18e340833f62681d8678bc1dc18d3b3421e24394f58f68231c0005c3963c4001212643b800005acf59803a7a9df496679c40fe74ca600b45a8a08d0c81dc31d2c18c89e5f62704b11eebc63800, 0x5148510e66226c6544e7ca23c52bc926a00267d5125c728990009de0103fa0b0fe000638079df5988e1d30081ed0592000041868567acc01d3d52599f546778058bc154a620b008469f912e39447000567acc01d3d525, 0xacc82c9a8558bc618eca01830ebde4bd42da6306d19e88d1552a9350013bd05d2599f54405d67acc4d4c31d9838f25ea1691b44d4004cfaa3178993f21727420e16928a428873311363289aa504ab0288c0a58f8f2447935, 0x2302a1f31503944800000bace1348fc52afe50463800acf59803a7a1904da92ccf9de02c028c72401fc8d1d34504d4a60558bc618eca01830ebcb698c2a0460cf3ea2681fc0000bacd11a2aa552a000292ccfaa33bc05d67, 0x2da4d5d7a5511f02a459180c40005096d334136271d94224d40032d7ccd6c8c0629181880017a0b41680055d0b41680052599e1fc82d660ca010e991cace8a003a7a1904daa8cef016014c31d92fa805d7bd42da63063c8b, 0xa01c6427a0fe1948280423474d1411c2411782d055264531f90b93a1070b494228a428a405ba30438098530a8560adb116622ecbd8565cac8c949a1624512682a10c4631283af89c23c038000088a0e991a4f43209b062, 0x23e2a0b540876e4b87cc320fe002b38acacc940c625801601d000cb27349667cef00a188020654162788c07f0d66883d99f8426603100075f20c2587f0008448d1d345b5a5f683c0961add786200149667d519de02eb3d66, 0xa6150ac15b776cc4bd8ff0ac26cbfcf265a3294fdb330f3419ea258e5110152aa6c8f70279b47b6188004efa4b33eb3a58acc189140044162788c25000a8c23fa7a266318c600b00e8006593934442c1e48202c6eeb4998, 0x1fe000020647d40ac5400030c12df787f00002c03a001964e692ccfaa33beb3d6600a960c62501581891411d3ac8c00247f0ca82c631334f42788c07f90612c8fbad33e5a8d89df3115a5fb57902c508a290a2902a28c10e, 0xf847c7f80000e4e43156723a7583fd6645032c7f989152eb47f8009df49667862acd59d1411d3ac011058a82301947fc8309a3fc004efacd59d14004416195181d60c402c03a00a4b33c02c7f13c9e88c48323e1f2289df, 0xacf5988e1361909e908baf096880df07f9081d2129f723067a32beb268480004818426608e0009de011058651fe188058074006883dc219026603d8000c402c03a002733beb3d6600a8a08e9d6008195058ff20c6883dbef, 0x12c1ec0007b9de011058651fe188038cb27349667d67acd2108c0640561e1f5986422eb4711690001ee778044161947f86200e32c9cd2599f59eb300526c3213d21175e12d1007f9081d0fb9188cafac1595f0014966780b, 0x40018ab307b45a470642114f44d8e991a27349667cef00aebc259be0fefb6b90a14aa268901189090248293289257c0048b81a82c15c652400007f86201601d000cb2733beb38050081950587b24077caf96909647dd7c51, 0x7defb450989152956415883286f8bb1692310347cbf23891949a07619e2f0770634ecd087890e53d63da08ee00149667d519de528a290a26843a1bb311f226dd98ca14a3e4004cf90b024829328925a4000ff00e32eb380b, 0x2945280010fa68528000ef33c1260c934001496679c420afda32855269064b10ee00002c03a00acc0143da2d2be1ac7704d23f2083d8002be1ac7f80719759c05a000c55983da2d23832108a7a26c74c8d139a4b33e77805, 0x6464a47e81c954c554f8c51e682a6e0274aed89ce84f0380002b8f41e6000878c518a0002b8f318a00292ccf24a428a290e6625202a1510a650ab311aaa33bc62b3d3fc8880e20aa1b3c813ab16c52f0279b97bc070000cf, 0x94d2fd0b84f001496b356735c02cfd44f152eb48d2019de5d8773f22642681e10299f5448c0f9174e54fa134284514851481b43804a05ba30438098532a2150ac15b7944545f311254cc45d97b24a3eca55ab306b94694d0, 0x36a3fd000cb9df4940283c9021ac911dc1909e8639fa4025da278a975a468773f203921432bd409e0700004f1de1242780026533ea894228a428a40da0b7460870130a656c8ab116625ec7d9160ac26c9e4d08ac875561b9, 0x3a613e0493200e002b3d6688e9e8a804f00018803939ace1ecb6902038fbcbe9da1ff3beb30059170350582b02c2a2258204f44800b000ace1ec8100b23e070921dfafe0700000b23e134039390c559c3d9022da1feb31ae, 0x2c94054c77182e1c479d97ce058001811f402c350670240dc5940812a23c9db871b20580000a02c0280000702c058004f39e13d15a016001496b35670173be678072721887f87b2045b40e1da7de8040b11890819482804, 0x22e13c0903730c418ec81c72a1e0623ad4361880000b024258563ea7f2070278000024c40e0000160110e11739e19c0903723a4d87801682f5a86092d1c4e95c396a3b2fd80b00006e0487813623a02d0e1170ce3e8b2181, 0x1619c0903700873c8ba1c02c13c313f93eefd89986514e6152107b12913ac32501f50240b00027232dca89400012c47bbb0f60001b80b00845ce7867024fe4fbbf6200871f58b011e3106ca1b74ae287d06500002c021cf, 0x12c320560b218efd8ec81c7223102401600002c090371265a06093b18a31c004509004186280027232dc88c100045c7f1308362c80006709e195fb1171fc525d53f21b2730b23a6150000eca110ca000e78932d0ea827800, 0x1dd0246900009623ddb8ee000048640371c4058c61022da31cd700b0ce348e78932d00109dbb7450314658d20000480b18c2045b46380b0ce0dcbc3f914e614ec93a1a40005c87f18e000058670240dc0b11a3a68a0540e2, 0x2609ea1b89000002c0906702c408b698c18e348798902283e8a4b951b224dd389d02c0007989071428c480007cd0244808f7142400008f3b2fbc798000240dc0b1ae318408058671c4320691171fc4c0a48044511ec53a42, 0x160481b9cf1265a00211a450349d50d91a0418710c8260e449d8cb8a03d0003aa8363206c8000160481b9b52046b8481cf1265a0022281464c0690d03b44ec518003df22c6900006e0480222886f1ed3d0a3000fa8bc0fe, 0x28c7a00b0240dc7c8c40c912c241d34f445e329273b83e4000a31e802c090371f245df511d0503c07d23109a2d62d3923b2844710f90001e0e99f27d25cc4c8a97703e80000b0240dc022281a4364681062602c07c800, 0x77623c8a8000160108b81206e6d4811ae1f255c4a0c783c319d6bb81d63fc000e61c46b8dabb81f20000581206e28c7a0f91fc121f50c40503c07d2313282d5c90fd12a3d8518000f01b60f8fd00074cf93e91322a5c90fa, 0x38454b50951dc4809c8c17f23c07f8000160108b81206f1409b27a13a31e0f12000002c021170240dc0e1151e04cc8009d7f22e49cc1e22a000058120380108b98514e0dc7b3f61723409c95a7ee2648cb920da6247147e, 0x22e4c081c1d25a000659390166145381206efd89d1862620006583700a3fce991a01628cc28a7024304981202046b863bb725a0000381c30a29d1411a00a3648bbf61724e4a64394f44800000b1466145381206e0108b8ff, 0x302cc44d8260015960898100001c539851f26b8811b500af98994474f50de23130152ee075bb772a2e4b48000240dc4ca0f3e457c0000b0240dc9804e8cc5313d1500000dc028ff3a6468058a330a29c090cb25a2a6b4931, 0xaafda3b8b91a0322423af11e6040000730a29c029b52046b8b48260ab0dc633b81d6edc5c87f04c000829c435c6d40398514e8a08d0058ee9ea1b93001a55daf48409623c2693b76e4e4ad0a9830fdcb101a28a4281310e, 0x2ec268f9905306408b4be622801c0000749a8b5143b02403213885594a60c0022d49b2162a9053020000398514e8a29652ba554981301c3031502588f7763200791726106c1300000203c0780000e0711411a38841490130, 0x7ece54ec9140003d9fb9737580d5afb540fc450001115381f83f000aba1f83f00006e049141d301661453805240530d715718c9e87748004c0001b9d300a28c05812a594ae9552699e460038070008a00382645a934c0c85, 0x164089b028a743887339204c000028a30160481b8ff23474d1412d2a001c81136038fd8fd8d000e0000580514629c7f8373a64b4a815f00e098092282346144e8c72285a4038000166145381206e3207cc202d20008a15a, 0x3de4500380006e048059cf0088a0c28a704c31c968f9128540b4bef3b4568e8bab1d60980001206e4ecf78d02d2000831d97a8540000c706e048022280166145381c7543200791411e4b400001098450000370240111411a, 0x2a0cc44d82c0015960a1500000480396d0160708b896128758278373ef4b295d2aa4d33c02c804f45301ab460c24442a9188bd2108292d0000140581206e28c5398500e73c0222804c4c06c9b52046b87cc1d86e54035a7a, 0x22e13c508371280b03c40d172340ad4203e49ea0f02c0000480396d0160708b896128758278373ef4b295d2aa4d33c0292d1a01adfb0a22344cc800eb29907c1a909376d19b03480fc1548c45e85f290b106128a4281610e, 0x583f8c28a21284b4ad0b072a764160000f0fdcf93ec2661340440d83c2e496800016048eb16d12c13c1b9f71420a0783f71440000581200e758b689609e0dcfb8a175445c160281e0fdc1600002401cb68960f602ceb3aa, 0x11eeb4a80000160481bc4f8b04cc0e3f77ec568968000242b0c600b06e73c278044500b0000050160481b8073ac284b68963ee13c160c414f19626a7a09b5e25491727228a0680700002c090073ac5b44b04f06e7dc50805, 0x260010b79d32403000001206e300be8a17f22745c9392324548d2283f6ebd3d08f89c3000000b4624548a800132770e996a2324640000b0240dc969d32d4254fba3113a29c0e150128fe63f0b92b44cc603921d63000004b, 0x14efa8600000160481b80500e960c62501580b06011d26c0a0781203a62548c80422f031778a77243adc8bbb17201c0000b7dc5f48ad3a22f4ddfb13117234210120000616c9915000048038ac06e940c625800a02c60117, 0x7ec2c941a7a8ca4b40001602a02c0903718e3cc601171fc4c0022282410a06cc1b0d629d419272400006381602a0481b9b535c465d5bb70d631a0ec360204800001206e6b80b01536a02c498a72f0241419190003cdca893, 0x28a428a410e0a65442a15b6625784d984194e345298100005a6790d02a01ea99698bc4160b16228a428a40bf21c56cf1c93996b00b48001b02fc5f800a2d4528aadb2d20008b8fe7544c40001602a02c0903718829c3211a, 0x40460c000bc5e2438b332266257812bbe17e000a302504a001a33480fc1f80003715202cc281699e4340a807aa6048eb16d262446aa9452145205f90e2a2150add566625784db9719410422351088002af044088002a89a5, 0xca4b498b95128445fb0b011e3ac8d1332006140244e152ee11a1095385a60f1320b5024c08440ecbc40c8630fc2fcb3daf5d60bc0db1230609272bbd05c3c981184536dad8046d08a0b80005c5ce610000571e43c800036, 0xf6fb4228000580dc0925002c0552c00b18829c3211a3a74de2c16f0641100001602a02c0903705c474811360503c027865164fd8511d312a3fc080ce8cce486202e00005a6790d02a01ea980b0240dc901d61425b4fb84f, 0x3180b0220453a6254fb80422e188140f0724e447582c00002c021170c4fe43100005c11016037024940c600b08a0108b8a21e04cc313951291384784500002c8b812a6efd80e0a20000b822037024940c600b2348a08a865, 0x132284220ff5060c8621e15391840d0320000b01700b2727000b0152b40481b98c4a01108a86d0f7138220000164e4e001602a568680b90240dce996a12a7de0f15075a4cd3d1d91d7141c904405c0000b0150160481b82e, 0xa3014cad97f2f601c0009f7f61dc0055e0f21880055d0ee114000370644681602e0164e4e001602a568be8753e473c220000584e4680b906e0c89990083c0c80000b00873c1602e2727000b0152b533c86807aa6049fb97d, 0xe0002202c05c0580a95a27202c1b8078c873ce88070000580a8120584e41b8322348a01715a016701c90a926a4566790d00f54d4e0d089c134f787b7dc73c8101a2221fa2f059264d69ad8459be46c3114228a428a4077, 0x14f12c1600002c0540581206e0b05c8d0272568e0032450110038c64f50808116d3186b88a11909a3b836aef13201c000440580b89c80b00e24c6246400e0001902c0164e4e001602a568680b900e2d44c8eb2bebbc761cf, 0x6e3883c3ea1dc474628320000b0090071582580b0150160dcb40261f23d01300005801c0b0150160481b82e39e5a0020f945036417000058048038ac19025805c66896618ec84e30a03c1700002401c560c812c02c498c4, 0x1eedc8b96a200624500070000b00901602a01c730ac12c0dc7100b05c4c01303230afa8140f07240980000b05c4c01601202c054038e61583204b0371c43e41901c8a08d04780f0640000582e2600981601200e2b064096, 0x6461052781525268469b120c2059bf8120005e9430160000d90b01500001d000cb0088b4085882060480010235c31ddb80f00002803a2d4480100580006e0480581602a01c710961583981602627232c080a330a3e40e234, 0x260364811aeafe31d009f30250da3327a0240000500722e011141301b2408a7a4dafe7cc4d17635c8b4e993919680007c8118c3880950e0311961b89c2e8508a290a29016e8c10e02614cadb116625d45d97b0ad27e512e5, 0x45b43a8788c05d2084e1f22465148512521cf29988a513632819000a1f43aa8a4a4963281700099f02a4293220b1781600036aa0c7b4220500000082604c000d824d2b96001300018e3cc9d01500001c0524d22e53c02228, 0xe0492690235c31c0a8d00ce740134cfafe7e8ef9761347cc220ee4063213d43683c9c48d2280500b08c0322221100000a00e40926d7f3e6268bb1df3f533cd70c61c50da0f2712348a2408280584601911108800003d51, 0x1667e2789c14400230c9220a244000e62b4e483f00000e23ea8c6186329482a09220294310be0f2000878910c4000050070881649b11c18a9c425c390b200005007088049268c702a340e84207e0320bb09a7601640000a, 0x49a0480a9d07e07e833ccf1a031d1404403880e1c87b4e2388771003121e43f0911441e400007a1f43a67d51016154990330b45c20505f05cd0dad19f2ee294310be14400003d0e7e07ea678912640ce050a205c24400007, 0x23e86df81f301e00005007016474811361644709da004e32a42200001401c05a4d0241109ca0002a4749b48102400005007024934058440381651411d18e054681d07e07e83c8c84f41ee2741e3121100000a00e02c2c91d, 0x24002a8bf571641641c2333c294310be02a0000542009e9ea2bc7e3a60480000a00e02c0900f1a04e4e001539e1205d3ea4e24749b11c01e000020d245005400007014048220c702a3cc8b93029e011d5a2820c365f780f, 0x880000500701e6305607b4a002c5c8d027219ce83bb38133ceca0c0248a08e8048fc73c6327d4f41e22b9fa02a4ca30c3120a58a4194228a428a40fba30438298542b056e6812a6622ecbd9e30ad261918a678ef21e7ac2, 0xfc1d8318919a0288a224c64228c000363dc2880007e19e2f8f80a4324244000a50c42f83f0008c3254828790000042c85900037c720ed7221640000a01e2b0c60120884c43284f1600480000a450474021cf22e2c1ca9d9, 0x2e102051b5c6ba1e8a290a290438a88542b6cc4d689b728329240a5712164000077615c66790d1de1d81686310a0d5a935108e1e85207a0015743d07a0015566a4e39d555c42d5aab2290428001ea44c5200099f54482bca, 0x28a4288733113632aa8b8b14a2d8b51fa02a1e80000a01e6300901c0b28a08e80439e45dfc8590000280380f4a06300901c1581ecca80b26260027bf926c3c02cbed760254fd1be2195c460c2099f0e6a8a710f21549905a, 0xb5a161a10a437abe02f17965b5541f55614c6cc530000b8fe053000110bd8520008c30c4b108500001e3f27d18d33ea880b2845148514821c150ac15b66226c6507a265186189053c63ee41c9814af1de43cf5841e800007, 0x1416433ccf21b544078ac3182e5dda0c272700e80d00240703da504504740247e39e31899a7a8721e83b06310a1549905a2225c1c584768cd6c8296290708c4896a9a02985102f0362980000d19e2f85e2f11df46087166, 0x3ee02c8d3f61502e4681393a133dddc20aa28309b27aae513a321763306c5280a94e20b0090322221562f42f20a589e507e024002bc95a7240480000a01e631280ac0f60480e0591723409c8a68409ea2747e3a603c00007, 0x83c2fd4187401114804000a1c0b8460d58a42fc000b91a10785b00001401c079f72da258eb06509e0c83d93101647210a5037ceec65c4e8404cc683f60b2000050074fa80138c640640000500701e5b44b07b3ac13c32931, 0xb11208092580b20000390c2ecfc00900000e028079d62da258fb9317541943d8120b24d93d09489c62528255ada0200780001401e6796d12c758278652627dc059364f42523227116cfd8583952a8830165722306f8bb111, 0x1ce100e3ac28469d728423447680000e430bb3f11a6000038748cc758b6c218726f86080001401c5398501e039268cb0201f12c18c159209dda3037d0845f80001401d002711a21d03a00000f198b6d728726f83a000, 0x384038e489318829c6f97117410c3222404064d04218107134be973320ec41e1be2186ad004392984d8f20f20005c8100200000280390c49a5dac00a730a03c0757937c4c05f9a6a6733e40c204b01ae4113d3c23b43c879, 0xe0288f99817093427865760fac059243be68912067392038eb955008eaa45ccf2b54d8102585df4e22b8a1a734ee9e53d31418c65076294959299451ea04c7cb201ea00087d5c1f20004fc061ea00088d3e1e800005007, 0x4634e010539a774f29e8f41fe1d8cd863a6e7988000001401c9b0940091f114533392038eb95599f4d886d38a734ee9e53d1e81847fb461de1d8678bc01a8a831d58aaf5542f2766843c48729eb1ed04788001868a47f800, 0xe4d84a24d23e3d4eb0f11a04188584418073e999c901c75c024cfa6c0829c539a774f29e8f43ba3fe270764a218c8000001401c8fa4d26c250789004f49551447e1e20000380a3ac4d8e7beaa66724071d799ea0d2c536, 0x99e75e9b538a734ee9e53d26c4c47a06109f19138baa448a0c5c9d02b4eec163f74183ac1dd728a45d81d800a6733ea8b4601aa71250ca1f60ec1d800a6733ea88631941d85294269ed107d9019603ec0014b2024040000a, 0x8a41acca41f1560000500701e0385084f8c89c5d52240f713898a8326d4cc1db954183aeb910c2ec0b2290ab076000071940f74ce679c97ecfac8c1110c2d181c8fb4942ac818ab000360ce1030000280380f01c284e4d33, 0x760000500701e0385084f8c89c5d52240f713898a830762ac7d8b92b4eedfba0c1d666eb90aa2ecee2291940760000380f01c285419367ece54cda0c1d62aab93b82ec652290fb00001c50a8326c2d9caa0cae46f8bb41e, 0xa6d4e29cd3ba794f47a15521a185a31cf128a0cee8202980d406d55aaf56138a242003bccda2a1ec196c403b3560ec0000a00e4d83d93175413d1203b18e3022d3bb3a0935063f07605d81d80001401dd52240762e0cc572, 0x448250d6ac35705327e3974e21755c9b408316c5585d00030c11022000028039363934ce6780e3af4da9c539a774f29e8f4aa20eca294839c5442a15b168384332ad176ae2682e571a5381d80000e0289b1c9a6733c071d7, 0x6622ecbd8562fecb591db33427f80b05d966ab038cd06dc6a87d80001401c9b1c9a6733c071d7a6d4e29cd3ba794f47a15521a185a302221451487518290150ac3310accb6d9b3d047556abd580a6508ad97b2a2775419cf, 0x662d08521eb37aa24de0252072ccd6ac35705327e3be4e26ccc28ab7d42ac00518a2733ea8aac1681c66836d35240c0000a00e0ec9b1c9a6733c071d7a6d4e29cd3ba794f47a061200508a290a291460870532a2150ac15b, 0xa672ce5d4bf364b0c5b4fc9ac301612b95a860e801110005e94391000001c051363934ce6780e3af4da9c539a774f29e8f42aa43430b461f63bc11d53aab55eac0bc19ebc41d9dd50673d1210012946087166a276b42c322, 0xaa75541d80001401c9b1c9a6733c071d7a6d4e29cd3ba794f47a06168c774869551280ec7d8ef0ecbc411863aa7556abd5815659ed7aeb05e1a00f312036440121115582d2594b156eaf272cbe9712f569824000028aa9c9, 0xa794f47a06168c7744a28321a554800244b02ac10036462274c281c0f6fe63f0b64a25ac650224a60feaad58aae090000363f00d80000a00e038e12584494ce6790d2aa724a627106b2081d9dcaaf13eac2514a632855800, 0x2b7249e53112f630852db42784440000799f5444d1df3367389286679444400007014740a78c01f60000518c26c5b4638fe22e4c00780e5066d60e86b250eac658ab00001c051c226c320791c9a6733c071d7a6d4e29cd3b, 0xaab3b2abd58ab2228cd94228a5206e1ce0b604de4b8b622458068000140387586799f544e48b635e508a29483d237055101a30150ac55a6aef684508a00001c0506799f544e489a3be4445b1af2845148514824a16c09853, 0x832cdcbaac3c61c563b7901a0000380a26c5b4c60fb7e07cc5d18501e7246006799e038ebd36a714e69dd3ca7a3d030b463ba5694190daa25544e894134804ef81218f1901627101a0e4145883b84454e0b51d713c76035, 0x5184482800001c051362da630558c001a3412691f7d522ce780d000028039362da6307dbf03e62505d0c030a19c07ccf392038ebd36a714e69dd3ca7a3d0309dd68c034100b62d65148514821c14ca88542b6cc4b60bb, 0x1e472699ccf01c708ebd36a714e69dd3ca7aa0c9b0c81283d0309dd68c090b698c01a6d45d1571f631c602301e26141357f02426ac43b14e23aca64370405aca290a2900882e9e921c56e59ca00502ed561e30e2b55bd024, 0x20a214479a428a428a41e90fc438a88542b6cc4f184179ce6d6602c00002803826048890e100e2e25e1389d62380a00000a00e091121c201c408b698c36a2eac1a4d34c049fc9398cc9c43e48119c8c1d882600002803a24, 0x28a428a410e2a2150adb313c610659b975700b00000a00e0a12682c0500000500701c4f4790cea6733c86829aa6a701c34806604013024448708c281c05875a40a711a30e6b91be0580000500730aa72a889d8c231e28466, 0x907953399e434e100e0204f467029aa6a70198284b00b1f617d14206a3082800001c051c9a6733c071c23af4da9c539a774f29e8f20502b07a25827a33886829aa6a701c348066040130244489340e0ed8c2fe45c885, 0x3180b0000070140a4c29a60e82fc6093014e03e99ccf01c7252691d3ac8c1fcd88172568670283c2011d60ff36a2141600001401cc29a60e82fc6093014e03c0724d2ed5e43c91d3ac8c0093f94b056a410d30505cdd6029, 0x5074ce679d7a6d4e29cd3ba794f41614c1e80808b8040ba0000380a14e6140780e392934162833ba4d81c9d646016500271298080021170480b00000a19029cc280f01a4c5d50240720000500749a614d30740520b240c21, 0x90250538d801b20e40000a14e3202e80d07213c0680000e0289b0a730a03c0728349a759180592829c42e9cf3e61c4c8c1d7e24242e8000145a0499cf3b85cc4cbac0e20000380a26c344a08a730a03ce48c83c89c50000e, 0x3af4da9c539a774f29ea4d0ba504a78bf0b35e62893d7582b0dd8791e87847f8850720000828336b0e43c80001401ce78a730a03c07039460644eb11d0e27cd26bf07e22b0849dbb221740000a00e7cce780d49a61453980, 0x46042c7a0591587d8141ef01a0000380a30a034d30390e82fc6093014e03c8116d318098ab9143de09800007014035269f30721741c80000e332c01410ba0000380a14e6140780e0728c0eb11d39e010f980d34c72699ccf, 0x1e038fb3aa23a7588a01c00001c0500d448688ef92414e6140780e49a9605618023a8c0588eb7585cc84bf104c0000500714e614079c9a6733c071d7a6d4e29cd3ba794f52680d34c0e4160290e82fc6093004d0848e9d6, 0x28a520ad959176b941480028a4288709b662098001452145228c10e662150ac5b30accb40e00001401d2698514e03c0700d24877cd1224b007bc131f6038ea89b1d67e00340000a00e034efa4d2496000e1a214e615121ef, 0x42a4a07b5880ac0029fccf019518e6d51073304ab2ad2213002b02c0e80e4000cf178d083a00028a428a4137a30cc42a15865a1582b000a7f33c0654639ab22818160521d8678bc05818da134121d63c1c8002424e016000, 0xa7f33c0654639a350778cf3b02f84480000e028069c20084681000ba7f33c06546022934090fb7e07cc2b2010d627419130b100409e8ce8c881c6305600001c050c749a048069c20084681000b02261453bab3b232c79832, 0x1340029fccf019518e69452903a4adcc13822280000a01b4fe6780ca8c61453856112ea8b714228a428a40260b7460870130a6150ac15b43b44c95331622c80bd95e1f284c454c3252685563129840582b0000af71845000, 0x162a26684c20b03a8fc8061107c19bb113750a2128d020c125f90bf0002217a888000260d40b10014fe6780ca8c2283b2f10c62681786803c06c88183987309560ab0002f067d3f99e032a31cda304382c322684a26609c1, 0x17f46087166a276b42c3421487ad4d9bd512b8660aad3e3342600c03710a2128d020c125f90bf000260d38c0000028678be0ec18d788ef01a7080211a0414fe6780ca8c736a880b30a59ed7868b1e079a09102ad30e60aac, 0x2845148514804c3047485ba30438098530a8560ad8ca67b3058892a6622ecbddab2acab5118ea5cac8e684c090a4a4d09b948f0a45f80021e32460800014034e10042340829fccf019518e6d5101661477af103233c5e0be, 0x99e032a31cdaa270805d47022508a290a2903fc6e8c11d216c870130a856ea4cd867b3058899d1182d0ab2231af622c6d9058c9f5003d07e127ca61f517e0000500701a158558c749a04a9fccf019518e6d5138402cc28bf]
private def sub_c_0_5 : List Nat := [0x1de0369fccf019518309cdaa270805d1821d44c2c3226847ad7c29b5122ed0d3295c33040b2703e3308600c183212410b5b19200005007008080069c230a9f5002718bd070830c1000028038bf49a0342b0ab0240101053f, 0x21c59ec7b410ac0000500701b4fe6780ca8c184e6d5138402d26856156048638bf1de1d9788cf0c62f864967b5e1a2c781e682440ab4c3982ab0660b15133402c1f93e03060c849042d6c108002f49b86600019e2f85e019, 0x720840253f99e032a306139b544c28a70ac508a290a29009a8c10e0a6cc59e9512b63285d97b15cb94bf9fe02d40e612c85593066186629c63da23aa6a41b87fa2a0df37c37000abc1bc37800aba1b8370000ec33c3a063, 0x3d632660979206559569f14e130056baa6a48a91603d95e0e8698e7548252722105af18c1d00007737eab0d30001d831b5b1a60e9293e50740002e3f31a600090dd01920002e17c1820004c24117e0004c18d0e80000500d, 0xad3389ad9b283a2687386b93a250108005acb5e7b89a00015c57857000028068390421b80e53f99e032a30760c61d0678be178065788ef3840108d0200c273486d5130a29d9133117e0bc520c1a302697c06c5136b596b0f, 0xc273486d51022708c28a70080808d0210dc0707787603233c318be0e80e8871102cf6bd7582f2ad30c58b12037305560cc590a26684c20b060cfc8064327c19bb000aeea9a922b4540f4201401a6775288050bca8437c30, 0xa30be144dad65b3041f2ad00600a682a50040002b53f99e032a31cd4f833c5f55122055a61cc155833144abc9a0160fca193e1180200000140848b9cf01a0e69fccf019518308a768cd7c5583a00002806839a7f33c06546, 0x4254b553f99e434108261de08c69856178bc40654639b544c28a72acab4884c0644cc45fa885720bc12d187756b4d6b2d9bc0f80180004c1585e0195e23bc1080da7f33c0654639a436a88231a61019133117e0bc128c1, 0x1c6f41e78945a325c0180007408406d3f99e032a31cd21a708130ef5e20645e0560460f4698024f85a801cc1280b2144d031820940b2ca56e2fe61aac1982c618002000bac959c8b55684348346620940000a01a7081d03d, 0x2345c1c4ab80040000500704245ce780d0720083187628a520add3f99e032a31cd0385446514a026c807c9fe02d40d644c13822748683a0440fc69ab9aa2ab65610e214cf4a105b62288c334c2288ab02a15838402c538e4, 0x712ae15dd499bc5c00b86087600c0000a01b4fe6780ca8c73486d5138429c10917074008318ca0ec5281f94228a428a401c04434c2d90e026cf4a88542b0c45900f94267f80b503984b215caac98330d5686644653801bc7, 0x8ad45bf16a00600005145290150a890a7ace5c8b816000028a282643a04d90213290150ac0caa316ad969420b6c44a881c21c4299e8530040369fccf019518e6d51a8e708c28a79a1301562c8987304dc8664465387b91a, 0x42000a308d02e002af07202c000050261945168c5ab29056d0e813640c345d90a21ccc4a105b622150ac01c67a0369fccf019518e6d513846145380355b305640e946740d6502998605820aa049ea8ca03d556e73c8bb46, 0xa2600c720219822d0ab2ad0cc88c14cc07a0f3cdc9c75b805dba803000518408290005168c513026520a105b622150ac01c21c4299e853a7f33c0654639b544e100b5903a519d03980f81652ad02d30df09aa38eb700bb6f, 0xb09c00ca9b1df6b4de8bc5e20080654639a438b32e1644290601c13700a41a00000e0a5004628645d8148008c30c4c30290015784101700001c06d3f99f544e100b019518a11452145200e05ba304380985367a150ac311, 0x282801f42013f5178200002423f01f80001401c0100d30a0a444c1707c9c61e41b43e0f80000a00e00c0100d38402d2698514f0ca409be15b0c5dd8cb07c0004c1b707a002ae87007400006d3f99f54660aad98134001856, 0x68000050070060640305853633c5f1eb4326482b5b31df6b40100da7f33c0654639b544e100b49b304ab2ad3e29c163cd098005c1a167b5ebac1d33b1100f41f19e07e1022497684258444b5b02e0000500701a70926a7d, 0x198064030585360e81a551980058678be3d6814011c201693414c620e80fcbb4a56b64d0200002424101f800aba2001f0005e22904403a0000369f81799e032a31cd59140d654c398000c030581df6b4deaf1aa22c4d48a4, 0x7cb2a618760c62fc6603400d5466001619e2f8f5a05432648011c20169342010592b0663c96137c430bb012488105b28749c4db043040000172028410000280380da7f33c0654639a05d645030065981f2ca9861d8318bf, 0x59530c018760c62fc660060b0a782f034559546602ad01646048940750adcd8c300bc0004c1c80bc000678be1decdcf29eb0b80002e2e80ae0000380a4e2801009f38cc1140000a00e0369fccf019518e681759140c01966, 0xaa2032a31cd02eb22602ad20a1702f487534800a0d032cc0f9654c31985f81a0cf17c8142b5b34322f0010608ba1d20bc312c26185c8418ded904303e00050dc306000001c06d3f99e414200d13849f40b80ca8c73564503, 0x23c0fc0009836c0f80000a00e00c0c8060b0a6c1d03401b4fc0bccf019518e6ac8a06b2a618cf17c7ad028760c6009268bf198100a084507c0a43a03f7e00e80000a00e100018060b01d8318bf01a70805a4d3d615e9fccf, 0x8426f88636c7d0219224e20800000380a01b4fe6780ca8c7340bac8a0600c0c8060b0a6c1d5af5c20f81a0cf17c7ad0280259530c5e10e64478c14932980864c9056b663bed6a4d2829c5fabe807e9124e46739e10000121, 0x264100bb0458425841535b00c0000500701b4fe6780ca8c7340bac8a0600c0c8060b0a6c1d5af5c20f81a0cf17c7ad0280259530c5e10e64478c14932aa33000b21932415ad98760c63bce100b49a10228c7108ed6dbc03f, 0xa8c93610c810e805c00006a274619c8033f233c5f00da7f33c0654639a60d0250302c0000380319e2f85e0191de00806d3f99e032a31cdaa2708059eb00c1614d81759081681cc059405a618340756bc872e16440f8f1829, 0xa2746017b3903e3bc0153f99f5440580ca8d40e602c74df30e308b1273065fa049074000050073e6804069c23f40c8bb0031de02e9fccf49a4c8249348f20d00000a00e7cd0080d3847e8191760061d8318020174fe6780c, 0x1c050343e6804018cf17c01a899f94321702b06c65e1d83181901b4fe6780ca8c736a883a7e8b209c9c0982ff01f2466b6f98238340015783983e000028039f3402034e11fa0645d8018760c60657885600c1b0608bf, 0x2e00c7780201b4fca0a007ea4c824c619284181500001401c0b8030ec18c7780201b4fe6780ca8c735269851120a81a46228280138c6130cfc21c874054002679320b4d6c1a0000060369fccf019518e68172c22241a017, 0x2e1d8318195e21580306c1822fe89d1805ece40f85c65e420678be3f27885e002aa270805a4da0730163a6f987188588290e91764829903e0000500702e00c3b0630040369fccf0195192682a8c51441a0470540000382a, 0x9c821c010000140369fccfaa2032a31cd03eb2260aad9a000c0caf10ac018360c12ac0f5638ef02c0a81f8cf17d44cfca19a30ce4b38bc04a0740118587906d529d28d20740000a00e0369fccf019518e68031de0581503f, 0xa307e59c8021447c2680020000280381600633c5f006a267e50c85c0ac1b1978195e23043b0631de00806d3f99e032a31cdaa270805a4d02e0a81f81f591304ab03e07a07538c628a31ce1093208e6f8863e86ba6792336c, 0xe02a99d714ce730b200b8320580000a00cc80a50ca04c394b100d82e99c0300000cc80a50ca04c7ac0caf11825999c8583f22fa678a2aa3340f800d00000c2b1eb0d80180014502600c0000da7f33ea880319e2f803513, 0x4a000050021641ec27865776fac658d084007c00007014008059a23840642588f23eebcae81d00001c05002016709121a216479e459d91962b21004f172fac0c80001400803c95016689121c292832dea1e72ba47c0b800, 0x67a08daf05f08d524a00cd05200128a59a933600b80000e0286200602d33ea890d20a05c2d05503b0848e1be35607c5600ca8c734128ef0ec33c2b1620c62f934c2408e7c41d8d36d8502ab82dab33aaad006000098570ca, 0x1c050021654fc061c202333ea35470161921091c040468df1983570e60d81039f4dd06829054000050b53289600b9c239a18c650781521d8a52534b4ee0a290a2913686251821c04ca88542b10ded5b31640cb509db3, 0x320eb4c303d0000280701101e3f83c0ba2c00f5d78651722c01e8000140380880f2c03f88e8441282e45b3ad18c0f4000070140380880f1fc1e05d16009623c8f95d75e475140441286085b03b0000080380a2391ed1203a, 0x2a0811411a22b08528136191035d80b9418ebc0a80001401c0701101e3f83c0ba2c06ac0583d3b232d0612c1615c9d80b90ce7405b45a23b33c99a7a4a04543d1fa10a054990150000280380e02203c7f0781745801e8e2, 0x28039f30e273e3ea718a447cb40937580f07580b344eace10b93ce7b08e83d0000280380e016044078fe3565805d07802a801388d1ae41201d8ac450ec00a800436838a803b0000280381101c03c7f0ba2c06ac0583b, 0x88110001990985484b94d7561100000a00e5a0499cf756eec83190082000038204aa46ab4840000028039bb39e010b40931d6eac6803e3844681f83e0000041f83f0009352a9998160fc0000a1d66ecb40931cc6d5dd83e, 0x460348c003e0000280387139e010f99681275f23e9304e20f6291bb07c102999c938475e679b5a6d4e29cd3ba794f4209d9320ea88011d3ac3d0220471fe66c1e800014724849cf00808049b92ad22a83b0634a211c00001, 0x7a000051cf008080b40930e20f4359223de0f8e111a08e2d42647c0ea744983ed7242a41e80001473c0211a2d024cf782027232dd5986468fb45484c000028039cf008468101f37dc955f8c5228211c0000a0d65a0499cf, 0x92a4c8198470a01321b8db0980000388f70e436a891fa1f438173e80983bc3b0db0c69642825c9c265aa985f046dc0280000143106d0c20c51a05f25a0980000503d02a3100700b89b2084e0470000284996807a0380880f, 0x1951aa3d51a92818a02590cc32867850000028010b200c0a81d0ac09813c3284b172fac2600001401c010060542c85604f0cb1989c8cb7d6fe5d791f345084c990c2ec6aeb8d0e01d43c0ac1b99e1e10d8f01bf54482bca, 0x203f88bd882de2d42e3b80bc0000380a99e1689903d1be10c0654639a7090d96f09b544320200d6488ee47c8ca32dc38500bed682bc083bc18c650764a69686d4da0b800267d510fc2443b4d00c62892614464215c004cf, 0xbc0000500217212cc304c3194fce101199e02c82c950bc310983eb07a4f4671e10bc000010070146ecc32200162e425864040469f68a94aa178499683e6182bc85e00062454bb80c00000380a0046ecdf0b909661a333eb, 0x40280384c0ae408bc1cf1265a0f98440ba1100000700402a9f9c202333c059059032548f9320b43149c8cb0200f625c5a1884c02a9060c52100a05768a15c00510acae6031000004130c304b0bc31e2d4502040f408810, 0x756174000020084680585d0d3198938cb0d6eac2e80000e0280202026035c7b0690000080511a0204f6330fa2601740000200e028e78932d07cc1e8713880100813d19c0cc1011a5381d4a79c025028035a55322fc42b800, 0x3c21b80000201445c3c00baf21b04a8a94374de2b91a09a835139e10d8000010071dcee1f59942e6424e83f10d80000380a00533c2b9170f0414059063b25f5db8951523929bc5823413641c2314658812869000174831d9, 0xf8d48a386105600061830060002ae8300600000206405627a778694620e036000acb03c3480001401c0105e098110c61c20234fe6780b20b2542b80ca8c7342e9170d21b0fd06e41a134ca0b58ae1802e8000044f46713e, 0xa8c7340685d1fc6ac3c06e41b6205a86b244770f9064846154b10261f20ac650304b40ac0009f7fc0c000145290544020640561501ab482144399889b0d8149cd9940a6a701c0301fa7081b8ba4b089138ca28446b0cc15d, 0x560000380a0046605c00b11645c98004430101d883700002a678570d6488ee0301fc45c943ab1960c0000070049548f8b899e414058783e508e419621460941800000e0080505e098110c61c20234fe6780b20b2542b80c, 0x28011171881ac94139020170b78b506e0000380a0043103211a04047d2ac57a6efa4be84e06f1609c8100b82d4180000040280385e098110c61c20234fe6780b20b2542b80ca8c734158b83300c0458370dc8c41e040, 0xb6652809b201f33b23517d1ab16837800214514873310a6624c59ce1c21b0000a91541740000716a651d8d8d0b8000010640204f6331f22fa148000070040286f8c422e0dc200108cc1381b80000e0281e96f11649cd5840, 0xa20880000741064c288000c61d8a28ca29404d90213214439989480a85442f846a925006684600018c3b10a28a43a8c1480a8560655ab65b6cd9e8b5328135af355046088378510440003187628b460a40542b032ad5b2d, 0x164164a857056310320202340c01bbe90a483411017056000050070c80807b05cae333cd5be916a650318760ba088365477700306f851044000320207d218c3b06c0ba3d893822044000050070522d4ca3b886e37c11046, 0x28c21026000a7f33c06546a8e3fcced499b01180000a8cc1382200000e0083211a01608225be90a49550682202e0dc000f20600c00000a00e4c08b9c201c24c538df0860c0000020141302f0443194fc061c202333ea3547, 0x99e032a31cd20b51c320202de100268b50d6488ee1288ca4e4658461de1d8b123245418dd3cda02e0c473c080620026780ca8c736a88200a01f84885f1de1da683636920c515063558289264c3642ae0b3caf9f013018800, 0x6e000050020563101821b0620451400422e1e0859500764e465beb75a6181880000e028010c40c8082258df05602d1421b2354fc064cfa8d51ce683722e1100816f0800c4268b50d6488231868ae7f0188000040288bd3f, 0x4e45b05d0000080500402a1347708344e85177bae2e615c000070040282600421a0544a8a98aefa48f84d11d16113a1400a06aa9a9c0a0000010150404687d3e92b42a5c8bf63b2130000020c88a29f80c99f51aa3837, 0x2fa15dd68a6460254548e4356178458160005a0c2c580bc00003ccf20b5440680b30c418ecc2375a58872145214520108542b056e609e3124ab5e73d079af3d688570000082607802a1402bbeb172340ad05d75a1b475850, 0x8cc8002f800004054ec97d72afb0ad05e000028010fe22e4c0f00370000280103102a0587f117260110021391960401011a2de49c2699416a1ac303ab7da6180b00000401c0500b0620541587806e05a6784c0a0618831d9, 0x3934ce6780e3af4da9c539a774f29e8ba7d88c44197d2e6264101900be5bec8a71078688360091730808ebea1e83fc3b19b0c64552886f00001c050ba32020c04beb7a823c048000144e4658097a81b00000a00e8911083c, 0xe008dd83d0207a2679c439e010b409314c6d4e4841862764b119028e3fc1b8000145a04980e02203c188000140081583102a05a999c299e4751810d2f06305625806e179fc95a0defb06700503554d4e01600001c050f2, 0x27a3381b84e3804c0a7870384468502550c0fc4ca016000339183ac3761e438000004028f44cf20a73c0203d06e1ac1f0461bc0dc0000a0040f4f44cf38824c6713d5380cce78042d0645d603738446a063921520dc0000a, 0xe6000051170080809801027a338272078c81c80000201473c4996807a7a01880450733c0813d19c080061c23895188d08c0eb3614e2153ba4c0501891530d91a02b00001c05002056058e78932d07cc1e8040400c438810, 0x1951aa3939020fe4be8573e40808d04c212489f48c407805c110170000280153f99e032a306139b546a380d072708158fe22e4c00221b0404683916f24e134359dc8f91949c8cb3bb526691400287c5a58be19e2b82348b, 0x401c050b53281e00585c37c6ad0907b2344ce0f07b000009f48290f600005002056469f48a9098310f917d13206a322063ba1e8000020147083c53f99e1902b8c40a015c0000a00e0080b0390561cdf51c20f002e9fccf, 0x3be804f98d78c81f00000a0080812c251ad313c8ad911321f00000a00401d1882010602c8d1070f6000010160574fc061c207333ea35470e6fa84e8170ae1ec0b8000f60803d80000e46805ccf0563d83d13d0f641c3d800, 0x1068c43dd333920c0124cf2001f02f1050b2f51fc9243be830758b92b4fc61201a2c42cc3f05900030d1707e00001c051d62004d84a004450082999c901c75e67a834614da9c539a774f29e8f43ba3fc3b19b0c61f07dbf0, 0x1405c070160560546221b0223209b27aa1c3f88b94f0080808d44a312955280c77e10d90093919670c0c4cf8ca0682c8000040280b02b02ea0c2c8fe22e4c09384a0d605c0000201401c0b0171904d94182b7d42745d258, 0x32e5ec4d9169444f10ea1794c04c0000a00f0a0c81be7602040000730c8061458031847e4588000001c0501518803805811174fa5282552385753d0657ed1909c87e00001c050200220390003230c764271a00bc00001007, 0x10204c8116d3184a0e007f026000050071964e41e82001c0451411a0bc1f8a79171fc0546221b1be02e871c399e2048116d3186b9f7c4b12047d3d5808ca2700d1748fafc8a1145214520171320b6438098532b721598b11, 0x80501605605e8700e0220553d1361903102cbea13a1e12801389474c1d85d1960600b0000140381e81518886c0980422e1e0a803b27232df5bad30c04c000070140f40a8df01c02c088204504682f07e1fc45ca7880, 0x401d38a008cc4180b8640405f53e8528ca1480000a00e05938a000561669f80c3840442bccf4fa082a314c0f44f42d80001401c010d14e28009b09d02e19021971040090a627a0b20000380a0049c50000e0bc1e01d817, 0xe05938a0028216c2281739e5a01e83106e4f438c1b8f726cc606b38464400bf106e00000852002000b1a7d4e29352a99994e1480000701400938a00897198830170a4708182580fe05c0000202a4fa3344d2fa1fc0000a, 0x3006a3281600001c0500202c801388d106e45c270040400041583201c7082180100001c05002400700271171fc9c4228441260f41893d19c1c4009c20e11ecc0001000028038040405040091a7e2280ca0600020000100a, 0x8360580000a004058981171fc0069f80c11333ea341b8f65b8a290a29043829b312b663cf1cc306e0000b0110e60580000700402815917008080980fe0024d8641d62daea8328df06010c05a7a23543840c6415034065ccf, 0x140081b8012da7584b04f0ca058071f70640e83f2502671282d80000e028278650094e8228203560382905200002c194210a40000500200e128d119308a000050070025b4eb27100c0dc0000a0023f88b93002c0dceb16d, 0x2dc514a415b2bc78e618060000280380106e224151cf2d106d3880600c000050070020dc448113840582b84c04031015200064618834200540000500200e058009d62da258278370a48902d9711431352c0512383441b800, 0x560593d1f78ca310280500000a80302b02c0069f80c384044448ab0af33ea3065040469fb1392b41e81b80001401c0302b02c004b6d3f0187080885799f5182616e1be514a40212b7304e082a0000041bd3f01933ea3006, 0x1c0540d08c4f47dc6246501a0026790501a0041b9d600c320158160a072412036008148cd945214520e70542b62485a15e79803400037002284151d600c3203282b02cfd9fb95a0a4000050370022840328305475864065, 0xae2730b200b84a0040000a00e0181b8c826c05a6780d056140e49d70614d87a538a7b4e69e53b00c0000100a0540041b9d600c32032936057438070150349e8fb8c48c91949c8cb0300ac0000201533c1b80605600406d0e, 0xca0c0813d4d41080207d4380180000201419e9fd3307a018078fe0d42c03c04c30c41802423438018000070040281ed330175c69f8c41be10eb900622e05c2c8060000280383da7e3e02180600001c0082a06e75803533, 0x4020580000a004035418fe2601c23d98001e000010070143389ea8300d33d121cf22e2e8b88c44e27840682823b0848e1be3562b00f80d000028010070022e83c00f0981b4d585d8422c0eb2018c40340000700202a99d3f, 0x1ea700e83301e00003802014034034cf21a016a98ce27a04141a9c03a5a01f3ac3761e4da8418629c4ec9a502c640a38d409e0740000200e0280693d020a0c9f0ba4e2058eb0961420748e3aa5de9600e80000201e30c62, 0x3a960288481a27581d01d0000280111701a0f43200f09809041c4d2fa5cc5085f03a0000380a0040341e8c41be0c0320430160808b8510f71341917d01e0000380a0040340789318837c2180d00001a6790d00b54c6713d, 0xe0749800d07a0a0418d020c689f58d723e0a80000a0040749800d07a1352c01f916340833eb050000011d623afa80f8000040280780d07a074b78450946505a8fe0d6eb00e8000140080386401e0341ea2422e2e826024, 0x10603c0204c39201a679d7a6d4e29cd3ba794f4100ba4e25762917d1420243615a0de4d9fa8f42647762f009000028010070020a81400d07a074980ba4e203c0308f23e57506bd40f8490ef9d623b189fa9320560000100a, 0x3a9c49800d07a0a0418090785cc84bec0120000500200e0ac0683d03a4c05d27101e018921df012064151d612c3d4048000040045d3f57d44c8564622000a80011d26c0640c80000e028010013be4901501d2600341e828, 0xaa61550f49501a0000100a39e020e11170981e0ad05d0da0240000a00e0080300d07a03c0e9304e22e804a240329600f91c26c320123ea2001303c008010000050070040240e93001a0f441a212e6425f601900002803802, 0x30c130ecbad1c89c40580699e032a308901e0e64080d0ca5b8a294804256e609c101a0000500209a73c8b8b5188025f59d981a035ca80f00001c050081129c4620b522e7080580699e032a310daa22ac450ef0ec18d2ca9c, 0x7ea0947781d09308c068001300740e80017b66c895125e2bf2918d62cafd6230fc25e9d8e5a7803a0000500118933ea89320b4155f429c0c49280a063194d143b0a50320000100a00e020e104d39e45c5a8c4012fac83078, 0x4004041c222e73df495400d33c0654639a02c1c8617d4e55fa83404b1189a01900002803802002020e104d39e45c5a8c4012fac8307830c130ecbad12a2a5f495418d07900a7100d33c0654639b544068198c40e5f5395, 0x18c3920f92283c034cc01411203c1cc212dc514a40212b7304e080f00002801007002020e111739efa4aa27118801a6780ca8c73486d510331889905a0aafd43101468ed141a8d303a084334c10280009095303a00005007, 0x6847ac0a4c15128162581400001e8c5133d633c5e10e684c882c0be2ed4fe6780ca8c736a89563e29c0af4620240b00a000014008038b5328134041c239e45c3c00b00d33c065461889c4260097d6618831d9402eb44a8a9, 0xe650320510414fc061c21ecfa667d46a8e1e12a85c080088e682986e9f4130ef5e233c5f0142ce0bc3458f03c06da08123b060e40cc2220ab26181200001cbb0128a20b00900019e2f85e53f99e032a31cda3043a89858, 0x16032a306427c86c1011a3e437c7b17d2e6ec62646437c6ac26a071d1198130d50d20480000201401c8b9cf01070807a310f6081002714fa5300780000401c0511739e020e100b01e1901004c23437c7b0121166ac07800, 0x7a0409e8ce0ea78436c5e01a0000500200e01a67808019518e110d39e45c0781027a33802d530243113886e09802436a9c1180586abec09a035f5a5520d1f80480000e0280100699e43407805aa63389e81022e73c041c2, 0x31cd261e82d00a00003802014034041c20120108d02001603c260f61be1000813d0ea855fb00f000008050083840240211a04024cb403d0204f467075724744500a901e0000100a002020e10090084681000699e3109804c, 0x99e032a31cd8ae7f01300308c874653209169687ca534140480000a004034041c243603c7f0090084681000699e032a31cd21a0409e8ce00a1c8271c0aa634c2244c8c82242588f1d02ca3dc9b28a4281301c21ccf465027, 0x2de2d42699424e1ae3e0cb02837c0200628a4281300308c87410d180a6c8245c28982058c79560280006c2f302c000010040401822b9867560500000a00403c7f00901a014939dc2441acb78b509a020e121b00846810006, 0x1fc0340480401001a6780ca8c734029270248040a0ef02c224b0a2a464fd66d0e700a000050020281d83181230c03c7f00901a0149386b2de134034cf010032a348b8501d00b00000e0280101230c03c7f00838402406805, 0x200000400b01e0000281101a0000480a1880300000600a0080a80900001407008000014188060000080500701070804804040468078fe29e014499f307a1c40813d19c138e00a04aa181f899400a000010070020280794f, 0x13848cf90194f51940c04e8c80640000d0283209b1391960600c0000100300300201403402228af02c8c6019000016878160000168701400001c0500f0200200680c0040188d0201fc6ac8ad724a01200900001201c050df, 0xaa20ba3cc4944685e53019000020030020180340222803206ebc41b318064000080180180100d4500806427a0311900d86517406c0000a018018274640360000100c0280663ec1d1b60640000502c0200680a01801802020, 0x1445c090000100180100c01a011140120335e20d98c00800006807028020030020180280280f002010090190060990eb2f640514a415b0384388533d2340813d01b89404e32a551a04184e1d5064fd9f947d944524974cf, 0x3e120fb896ae4196b883299e1f80591c0664cc0c45e0160000500707a0546f81117404c8580e016418c83b0ae333cbb10c1a0fac8f8c4a1c1208e1f726c9ea3289c0352081740a8924c8058000240340100617406400004, 0x40200321b03a00006812010008030050404691407e0641788301b000048030020101e00d000022034041f702a0000600202401807008894fa49981100002c068084a00380000c020034030050040480380f03205004001, 0x6c807c81c2b62ed95021a2249a060b75b40e0a890e214cf4700239b6d84ff9d573e0100017a52c0840001100e020fd02000002c068ac03e000068020100300a8060240680d81d1e04cc4e85d076fe46598675a0780000c, 0x60000a005004078070160160300900602a0341321d006c807c81c28a520ad8bb65432a8c5ab0a856196821a2249a0625a0091a03b9360060000280e0040580480400c0480881403a078130ca28b462d59480a856196a1d, 0x40100a00104004c6810b13a0fdd81362195c40bc6299e4c823a4a7d0014000040c6010000030ec0100001e0100280f81902003c0680700c0480a80200a004100030263408589d07eec09b10cae205e314cf25c11c173e8, 0xa0501980300001c0501400800c0701203c00a67cb50ce9720580300000c05804028964038000060380f0120050300180000a00c0381601200c0012127e024000030ac01c0001e0100280f81902003c0680700c0480a805, 0xc0081a01806c040060040ec008000020140c00100000c03015024274018000020349b0030000180900302a004100178c400400003]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 2845 100 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
